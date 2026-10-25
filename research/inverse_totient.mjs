import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

// This is deliberately a bounded experiment.  It uses only Number values that
// are checked to remain safe integers; it does not import Lean or any project
// dependency.
const MAX_M = 1000;
const MAX_N = 2 * MAX_M * MAX_M;
const RUN_LIMIT_MS = 180_000;
const experimentStartedAt = Date.now();

function safeInteger(value, label) {
  assert(Number.isSafeInteger(value), `${label} is not a safe integer: ${value}`);
  return value;
}

function safeMultiply(left, right, label) {
  safeInteger(left, `${label}:left`);
  safeInteger(right, `${label}:right`);
  return safeInteger(left * right, label);
}

function exactDivide(numerator, denominator, label) {
  safeInteger(numerator, `${label}:numerator`);
  safeInteger(denominator, `${label}:denominator`);
  assert(denominator > 0, `${label}: denominator must be positive`);
  assert(numerator % denominator === 0, `${label}: non-exact division`);
  return safeInteger(numerator / denominator, label);
}

safeInteger(MAX_M, 'MAX_M');
safeInteger(MAX_N, 'MAX_N');
assert(MAX_N === 2 * MAX_M * MAX_M, 'the stated completeness bound changed');

function primesUpTo(limit) {
  safeInteger(limit, 'prime limit');
  const primes = [];
  for (let candidate = 2; candidate <= limit; candidate += 1) {
    let isPrime = true;
    for (const p of primes) {
      if (safeMultiply(p, p, 'prime trial square') > candidate) break;
      if (candidate % p === 0) {
        isPrime = false;
        break;
      }
    }
    if (isPrime) primes.push(candidate);
  }
  return primes;
}

const candidatePrimes = primesUpTo(MAX_M + 1);
const factorPrimeLimit = Math.floor(Math.sqrt(MAX_N)) + 1;
const factorPrimes = primesUpTo(factorPrimeLimit);
assert(candidatePrimes.at(-1) <= MAX_M + 1, 'candidate prime bound failed');
assert(factorPrimeLimit > Math.sqrt(MAX_N), 'factor prime bound failed');

function factorization(value) {
  safeInteger(value, 'factorization input');
  assert(value >= 1, 'factorization input must be positive');
  let rest = value;
  const factors = [];
  for (const p of factorPrimes) {
    if (safeMultiply(p, p, 'factor trial square') > rest) break;
    if (rest % p !== 0) continue;
    let exponent = 0;
    while (rest % p === 0) {
      rest = exactDivide(rest, p, 'factor quotient');
      exponent += 1;
    }
    factors.push({ p, exponent });
  }
  if (rest > 1) factors.push({ p: rest, exponent: 1 });
  for (let i = 1; i < factors.length; i += 1) {
    assert(factors[i - 1].p < factors[i].p, 'factorization is not sorted');
  }
  return factors;
}

function primeFactors(value) {
  return factorization(value).map(({ p }) => p);
}

function phiFromFactorization(value, factors = factorization(value)) {
  safeInteger(value, 'phi input');
  let result = value;
  for (const { p } of factors) {
    result = safeMultiply(
      exactDivide(result, p, 'phi exact quotient'),
      p - 1,
      'phi multiplication',
    );
  }
  return result;
}

function phiDirect(value) {
  return phiFromFactorization(value);
}

// Independent inverse-phi recursion.  Primes are selected in increasing
// order.  If p^a is selected, its contribution p^(a-1)(p-1) must divide the
// current remainder.  The base contribution for p=2 is 1, so the loop below
// intentionally still selects 2 when rem === 1; this is the delicate corner
// producing phi(1)=phi(2)=1.
function inverseTotientRecursive(target) {
  safeInteger(target, 'inverse target');
  assert(target > 0 && target <= MAX_M, 'inverse target out of experiment range');
  const values = [];

  function visit(rem, nextPrimeIndex, n) {
    safeInteger(rem, 'recursive remainder');
    safeInteger(n, 'recursive n');
    assert(rem > 0, 'recursive remainder must be positive');
    assert(n <= MAX_N, `recursive partial n exceeded bound: ${n}`);

    if (rem === 1) values.push(n);

    for (let index = nextPrimeIndex; index < candidatePrimes.length; index += 1) {
      const p = candidatePrimes[index];
      const base = p - 1;
      if (base > rem) break;
      if (rem % base !== 0) continue;

      let contribution = base;
      let primePower = p;
      while (rem % contribution === 0) {
        const nextRem = exactDivide(rem, contribution, 'recursive contribution');
        const nextN = safeMultiply(n, primePower, 'recursive n product');
        assert(nextN <= MAX_N, `recursive emitted partial n exceeded bound: ${nextN}`);
        visit(nextRem, index + 1, nextN);

        // Avoid multiplying past rem; this also keeps every intermediate
        // Number value within the checked range.
        if (contribution > Math.floor(rem / p)) break;
        contribution = safeMultiply(contribution, p, 'recursive contribution power');
        primePower = safeMultiply(primePower, p, 'recursive prime power');
      }
    }
  }

  visit(target, 0, 1);
  values.sort((a, b) => a - b);
  for (let i = 1; i < values.length; i += 1) {
    assert(values[i - 1] < values[i], `recursive duplicate for m=${target}`);
  }
  return values;
}

function newFiberArray() {
  return Array.from({ length: MAX_M + 1 }, () => []);
}

const recursiveFibers = newFiberArray();
let recursiveTotal = 0;
for (let m = 1; m <= MAX_M; m += 1) {
  recursiveFibers[m] = inverseTotientRecursive(m);
  recursiveTotal += recursiveFibers[m].length;
  safeInteger(recursiveTotal, 'recursive total');
}
assert.deepEqual(recursiveFibers[1], [1, 2], 'the rem=1 / p=2 corner was lost');

// Independent totient sieve: initialize phi[n]=n, then apply every prime
// factor p with phi[j] <- phi[j] - phi[j]/p.  It never calls the recursion.
const phiTable = new Uint32Array(MAX_N + 1);
for (let n = 0; n <= MAX_N; n += 1) phiTable[n] = n;
for (let p = 2; p <= MAX_N; p += 1) {
  if (phiTable[p] !== p) continue;
  for (let multiple = p; multiple <= MAX_N; multiple += p) {
    const before = phiTable[multiple];
    const after = before - before / p;
    assert(Number.isSafeInteger(before), 'sieve input left safe-integer range');
    assert(Number.isSafeInteger(after) && Number.isInteger(after), 'sieve update was not integral');
    phiTable[multiple] = after;
  }
}
assert(phiTable[1] === 1, 'phi(1) sieve value is wrong');

const sieveFibers = newFiberArray();
for (let n = 1; n <= MAX_N; n += 1) {
  const value = phiTable[n];
  safeInteger(value, 'sieve phi value');
  if (value >= 1 && value <= MAX_M) sieveFibers[value].push(n);
}

const recursiveVsSieveMismatches = [];
const directPhiMismatches = [];
let sieveTotal = 0;
for (let m = 1; m <= MAX_M; m += 1) {
  sieveTotal += sieveFibers[m].length;
  safeInteger(sieveTotal, 'sieve total');
  if (JSON.stringify(recursiveFibers[m]) !== JSON.stringify(sieveFibers[m])) {
    recursiveVsSieveMismatches.push({
      m,
      recursive: recursiveFibers[m],
      sieve: sieveFibers[m],
    });
  }
  for (const n of sieveFibers[m]) {
    const direct = phiDirect(n);
    if (direct !== m) directPhiMismatches.push({ m, n, direct });
    assert(n <= 2 * m * m, `a sieve preimage exceeded the proof bound: m=${m}, n=${n}`);
  }
}
assert.equal(recursiveTotal, sieveTotal, 'recursive and sieve totals differ');
assert.equal(recursiveVsSieveMismatches.length, 0, 'recursive and sieve fibers differ');
assert.equal(directPhiMismatches.length, 0, 'direct factorization disagrees with sieve');

function canonicalSupport(factors) {
  return factors.map(({ p }) => p);
}

// Directly enumerate finite support sets S satisfying the stated conditions.
// This is separate from the exponent recursion: only subsets of primes with
// p-1 | m are considered, then D, R, and the quotient condition are checked.
function supportsForM(m) {
  const candidates = candidatePrimes.filter((p) => m % (p - 1) === 0);
  const outputs = [];
  const selected = [];
  const selectedSet = new Set();

  function walk(index, D, R) {
    safeInteger(D, 'support D');
    safeInteger(R, 'support R');
    if (index === candidates.length) {
      assert(m % D === 0, 'support subset did not preserve D|m');
      const quotient = exactDivide(m, D, 'support quotient');
      const quotientFactors = primeFactors(quotient);
      if (!quotientFactors.every((p) => selectedSet.has(p))) return;
      const n = safeMultiply(R, quotient, 'support reconstruction');
      outputs.push({ n, support: selected.slice() });
      return;
    }

    walk(index + 1, D, R);
    const p = candidates[index];
    const factor = p - 1;
    const nextD = safeMultiply(D, factor, 'support D product');
    if (nextD > m || m % nextD !== 0) return;
    const nextR = safeMultiply(R, p, 'support R product');
    selected.push(p);
    selectedSet.add(p);
    walk(index + 1, nextD, nextR);
    selected.pop();
    selectedSet.delete(p);
  }

  walk(0, 1, 1);
  outputs.sort((left, right) => left.n - right.n);
  const seen = new Set();
  for (const output of outputs) {
    assert(!seen.has(output.n), `support enumeration duplicate for m=${m}`);
    seen.add(output.n);
    assert(output.n <= 2 * m * m, `support reconstruction exceeded bound for m=${m}`);
    assert(phiDirect(output.n) === m, `support reconstruction has wrong phi for m=${m}`);
  }
  return outputs;
}

const supportFibers = newFiberArray();
const supportEnumerationMismatches = [];
let supportSetTotal = 0;
for (let m = 1; m <= MAX_M; m += 1) {
  const outputs = supportsForM(m);
  supportFibers[m] = outputs.map(({ n }) => n);
  supportSetTotal += outputs.length;
  safeInteger(supportSetTotal, 'support set total');
  if (JSON.stringify(supportFibers[m]) !== JSON.stringify(sieveFibers[m])) {
    supportEnumerationMismatches.push({
      m,
      supportEnumeration: supportFibers[m],
      sieve: sieveFibers[m],
    });
  }
}
assert.equal(supportSetTotal, sieveTotal, 'support enumeration total differs from sieve');
assert.equal(supportEnumerationMismatches.length, 0, 'support enumeration differs from sieve');

// Check the formula for every actual preimage, not only the generated ones.
const supportFormulaFailures = [];
for (let m = 1; m <= MAX_M; m += 1) {
  for (const n of sieveFibers[m]) {
    const factors = factorization(n);
    const support = canonicalSupport(factors);
    let D = 1;
    let R = 1;
    for (const p of support) {
      D = safeMultiply(D, p - 1, 'actual support D');
      R = safeMultiply(R, p, 'actual support R');
    }
    const failure = { m, n, support, D, R };
    if (m % D !== 0) {
      failure.reason = 'D does not divide m';
      supportFormulaFailures.push(failure);
      continue;
    }
    const quotient = exactDivide(m, D, 'actual support quotient');
    failure.quotient = quotient;
    const outside = primeFactors(quotient).filter((p) => !support.includes(p));
    if (outside.length > 0) {
      failure.reason = 'm/D has a prime outside S';
      failure.outsideQuotientPrimes = outside;
      supportFormulaFailures.push(failure);
      continue;
    }
    const reconstructed = safeMultiply(R, quotient, 'actual support reconstruction');
    failure.reconstructed = reconstructed;
    if (reconstructed !== n) {
      failure.reason = 'R*m/D does not reconstruct n';
      supportFormulaFailures.push(failure);
    }
  }
}

// A finite-range obstruction to the naive converse p-1 | m => p occurs in
// some preimage.  Empty fibers are excluded so that this is not vacuous.
const supportObstructionPairs = [];
for (let m = 1; m <= MAX_M; m += 1) {
  if (sieveFibers[m].length === 0) continue;
  for (const p of candidatePrimes) {
    if (m % (p - 1) !== 0) continue;
    const appears = sieveFibers[m].some((n) => n % p === 0);
    if (!appears) supportObstructionPairs.push({ m, p, fiberSize: sieveFibers[m].length });
  }
}
supportObstructionPairs.sort((left, right) => left.m - right.m || left.p - right.p);
const highlightedSupportObstruction = supportObstructionPairs.find(
  ({ m, p }) => m === 48 && p === 17,
);
assert(highlightedSupportObstruction, 'the requested (m=48,p=17) obstruction was not found');
highlightedSupportObstruction.fiber = sieveFibers[48].slice();
highlightedSupportObstruction.pMinusOne = 16;
highlightedSupportObstruction.pMinusOneDividesM = true;
highlightedSupportObstruction.pAppearsInFiber = false;

function oddPartAndTwoAdic(value) {
  let odd = value;
  let exponent = 0;
  while (odd % 2 === 0) {
    odd = exactDivide(odd, 2, 'odd part');
    exponent += 1;
  }
  return { odd, exponent };
}

const oddCounts = Array(MAX_M + 1).fill(0);
for (let m = 1; m <= MAX_M; m += 1) {
  oddCounts[m] = sieveFibers[m].filter((n) => n % 2 === 1).length;
  safeInteger(oddCounts[m], 'odd preimage count');
}

const dyadicFailures = [];
const initialSingletons = [];
const adjacentSingletonDrops = [];
const layerSequences = [];
let dyadicFormulaChecks = 0;
let dyadicAdjacentPairs = 0;
let oddUCount = 0;

for (let u = 1; u <= MAX_M; u += 2) {
  oddUCount += 1;
  const sequence = [];
  let powerOfTwo = 1;
  let t = 0;
  while (safeMultiply(powerOfTwo, u, 'dyadic range product') <= MAX_M) {
    const m = safeMultiply(powerOfTwo, u, 'dyadic m');
    sequence.push({ t, m, B: oddCounts[m], A: sieveFibers[m].length });
    powerOfTwo = safeMultiply(powerOfTwo, 2, 'dyadic power of two');
    t += 1;
  }
  layerSequences.push({ u, sequence });

  for (let current = 0; current < sequence.length; current += 1) {
    const item = sequence[current];
    let sumBefore = 0;
    for (let j = 0; j < item.t; j += 1) sumBefore += sequence[j].B;
    const predicted = 2 * item.B + sumBefore;
    safeInteger(sumBefore, 'dyadic prefix sum');
    safeInteger(predicted, 'dyadic prediction');
    dyadicFormulaChecks += 1;
    if (predicted !== item.A) {
      dyadicFailures.push({
        u,
        t: item.t,
        m: item.m,
        A: item.A,
        B_t: item.B,
        sumBefore,
        predicted,
      });
    }
  }

  const firstNonzero = sequence.findIndex(({ B }) => B > 0);
  if (firstNonzero >= 0 && sequence[firstNonzero].B === 1) {
    const next = firstNonzero + 1;
    if (next < sequence.length) {
      initialSingletons.push({
        u,
        s: sequence[firstNonzero].t,
        m_s: sequence[firstNonzero].m,
        B_s: 1,
        m_s_plus_1: sequence[next].m,
        B_s_plus_1: sequence[next].B,
      });
    }
  }

  for (let current = 0; current + 1 < sequence.length; current += 1) {
    const here = sequence[current];
    const next = sequence[current + 1];
    dyadicAdjacentPairs += 1;
    if (here.B === 1 && next.B === 0) {
      adjacentSingletonDrops.push({
        u,
        j: here.t,
        m_j: here.m,
        B_j: here.B,
        m_j_plus_1: next.m,
        B_j_plus_1: next.B,
      });
    }
  }
}

initialSingletons.sort((left, right) => left.m_s - right.m_s || left.u - right.u);
adjacentSingletonDrops.sort((left, right) => left.m_j - right.m_j || left.u - right.u);
assert.equal(dyadicFailures.length, 0, 'a dyadic layer identity failed');

function isSquarefull(n) {
  return n > 0 && factorization(n).every(({ exponent }) => exponent >= 2);
}

function supportOf(n) {
  return new Set(factorization(n).map(({ p }) => p));
}

function isSubset(subset, superset) {
  for (const p of subset) if (!superset.has(p)) return false;
  return true;
}

function isPowerOfTwoRatio(numerator, denominator) {
  safeInteger(numerator, 'power-of-two numerator');
  safeInteger(denominator, 'power-of-two denominator');
  assert(numerator > 0 && denominator > 0, 'power-of-two ratio must be positive');
  if (numerator === denominator) return true;
  if (numerator > denominator) {
    if (numerator % denominator !== 0) return false;
    let quotient = exactDivide(numerator, denominator, 'power-of-two quotient');
    while (quotient % 2 === 0) quotient = exactDivide(quotient, 2, 'power-of-two reduction');
    return quotient === 1;
  }
  return isPowerOfTwoRatio(denominator, numerator);
}

// Reuse the complete m<=1000 fibers.  This does not launch another search.
const squarefullRecords = [];
const squarefullFailures = [];
const squarefullNewPrimeExamples = [];
const oddSquarefullPowerOfTwoFailures = [];
const oddSquarefullPowerOfTwoPairCount = { checked: 0, nontrivial: 0 };
const allBoundedOddPreimages = [];

for (let m = 1; m <= MAX_M; m += 1) {
  for (const n of sieveFibers[m]) {
    if (n % 2 === 1) allBoundedOddPreimages.push({ n, phi: m, support: supportOf(n) });
    if (n <= 1 || !isSquarefull(n)) continue;

    const nSupport = supportOf(n);
    const confined = sieveFibers[m].filter((k) => isSubset(supportOf(k), nSupport));
    const badConfined = confined.filter((k) => k !== n);
    const otherPreimages = sieveFibers[m].filter((k) => k !== n);
    const newPrimeWitnesses = otherPreimages.map((k) => ({
      k,
      newPrimes: [...supportOf(k)].filter((p) => !nSupport.has(p)),
    }));
    const record = {
      n,
      phi: m,
      support: [...nSupport],
      fiberSize: sieveFibers[m].length,
      confinedSameSupportCount: confined.length,
      otherPreimages,
      newPrimeWitnesses,
    };
    squarefullRecords.push(record);
    if (badConfined.length > 0) {
      squarefullFailures.push({ n, phi: m, support: [...nSupport], badConfined });
    }
    if (newPrimeWitnesses.length > 0 && squarefullNewPrimeExamples.length < 12) {
      squarefullNewPrimeExamples.push(record);
    }
  }
}

// The odd strengthening is checked only against already enumerated odd
// preimages with phi <= 1000.  It is recorded as a bounded check, not a proof.
for (const a of allBoundedOddPreimages) {
  if (a.n <= 1 || !isSquarefull(a.n)) continue;
  for (const b of allBoundedOddPreimages) {
    if (!isSubset(b.support, a.support)) continue;
    if (!isPowerOfTwoRatio(b.phi, a.phi)) continue;
    oddSquarefullPowerOfTwoPairCount.checked += 1;
    if (b.n !== a.n) {
      oddSquarefullPowerOfTwoPairCount.nontrivial += 1;
      oddSquarefullPowerOfTwoFailures.push({ a: a.n, phi_a: a.phi, b: b.n, phi_b: b.phi });
    }
  }
}

assert.equal(squarefullFailures.length, 0, 'squarefull support-rigidity check failed');
assert.equal(oddSquarefullPowerOfTwoFailures.length, 0, 'odd squarefull power-of-two check failed');

const maxFiber = { m: 1, size: sieveFibers[1].length };
let nonemptyFiberCount = 0;
let emptyFiberCount = 0;
for (let m = 1; m <= MAX_M; m += 1) {
  const size = sieveFibers[m].length;
  if (size > 0) nonemptyFiberCount += 1;
  else emptyFiberCount += 1;
  if (size > maxFiber.size) {
    maxFiber.m = m;
    maxFiber.size = size;
  }
}

const firstDrop = adjacentSingletonDrops.length > 0 ? adjacentSingletonDrops[0] : null;
const initialSingletonNextDistribution = {};
for (const record of initialSingletons) {
  const key = String(record.B_s_plus_1);
  initialSingletonNextDistribution[key] = (initialSingletonNextDistribution[key] ?? 0) + 1;
}

const result = {
  metadata: {
    experiment: 'bounded inverse Euler-totient fiber experiment',
    generatedBy: 'research/inverse_totient.mjs',
    scope: 'pure arithmetic computation; no Lean dependency and no CTC proof',
    maxM: MAX_M,
    maxN: MAX_N,
    mValues: '1..1000 inclusive',
    nValuesSieved: '1..2,000,000 inclusive',
    completenessBound: 'For phi(n)=m, n/phi(n)^2 = product p^(2-a)/(p-1)^2 <= 2, hence n <= 2m^2. Therefore m<=1000 is covered by n<=2,000,000.',
    numberSafety: 'All arithmetic values are asserted to be safe integers; divisions used in integer formulas are checked for exactness; no BigInt is used.',
    leanCertified: false,
    leanFilesTouched: false,
  },
  algorithms: {
    recursiveInversePhi: 'Choose distinct primes in increasing order; for each p choose every legal exponent a with p^(a-1)(p-1) dividing the current remainder. The p=2 contribution 1 is allowed even when the remainder is 1.',
    independentTotientSieve: 'Classical array sieve initialized by phi[n]=n and updated at prime multiples.',
    independentSupportEnumeration: 'Enumerate subsets S of primes p with p-1 dividing m, test D|m and primeFactors(m/D) subset S, then reconstruct R*m/D.',
    crossChecks: [
      'recursive fibers equal sieve fibers for every m<=1000',
      'direct factorization phi agrees with the sieve for every reported preimage',
      'support-set enumeration equals the sieve fibers for every m<=1000',
      'dyadic odd-preimage identity checked for every u odd and every t with 2^t*u<=1000',
    ],
  },
  fiberStatistics: {
    mCount: MAX_M,
    nonemptyFiberCount,
    emptyFiberCount,
    recursiveTotalPreimages: recursiveTotal,
    sieveTotalPreimages: sieveTotal,
    maxFiber,
  },
  crossCheck: {
    recursiveVsSieveMismatches,
    directPhiMismatches,
    supportEnumerationMismatches,
    supportFormulaFailures,
    allPassed: recursiveVsSieveMismatches.length === 0
      && directPhiMismatches.length === 0
      && supportEnumerationMismatches.length === 0
      && supportFormulaFailures.length === 0,
  },
  supportObstruction: {
    interpretation: 'Only nonempty fibers are considered; p-1|m but p divides no n with phi(n)=m.',
    totalPairs: supportObstructionPairs.length,
    smallestPairs: supportObstructionPairs.slice(0, 25),
    requestedExample: highlightedSupportObstruction,
  },
  dyadicOddLayers: {
    definition: 'For odd u, B_j counts odd positive n with phi(n)=2^j*u.',
    formula: 'A(2^t*u)=2*B_t+sum_{j<t} B_j.',
    oddUCount,
    dyadicFormulaChecks,
    dyadicAdjacentPairs,
    failures: dyadicFailures,
    allPassed: dyadicFailures.length === 0,
    initialNonzeroSingletonsWithNextLevel: initialSingletons,
    initialSingletonNextDistribution,
    earliestB1ThenB0: firstDrop ?? '没有（在全部 500 个两级均不超出 1000 的相邻层级中）',
    adjacentB1ThenB0AllWithinRange: adjacentSingletonDrops,
    completeLayerSequences: layerSequences,
  },
  squarefullRigidity: {
    scope: 'All squarefull n>1 occurring in the complete m<=1000 fibers; no additional search range.',
    checkedSquarefullCount: squarefullRecords.length,
    failures: squarefullFailures,
    allPassed: squarefullFailures.length === 0,
    examplesShowingOtherPreimagesNeedNewPrime: squarefullNewPrimeExamples,
    oddStrengthening: {
      scope: 'Existing odd preimages in the same bounded result set; a,b odd, support(b) subset support(a), and phi(b)/phi(a) is an integral power of 2.',
      checkedPairs: oddSquarefullPowerOfTwoPairCount.checked,
      nontrivialCounterexamples: oddSquarefullPowerOfTwoPairCount.nontrivial,
      failures: oddSquarefullPowerOfTwoFailures,
      allPassed: oddSquarefullPowerOfTwoFailures.length === 0,
    },
    mathematicalStatus: 'This is a bounded computation plus the supplied mathematical derivation, not a program proof or a new theorem.',
    knownProofIdea: 'The maximum-missing-prime valuation comparison is a known auxiliary proof idea appearing in Pomerance (1974), On Carmichael\'s conjecture; the paper\'s stronger hypothesis is (p-1)|phi(n) => p^2|n for every prime p, which yields a unique preimage. The auxiliary rigidity observation must not be treated as a sufficient condition for a CTC counterexample.',
    source: 'https://math.dartmouth.edu/~carlp/PDF/carmichaelconjecture.pdf',
  },
  run: {
    runtimeMs: null,
    withinFewMinutes: null,
    executedOnceAsBoundedRun: true,
  },
};

const normalizedOutputPath = path.join(path.dirname(fileURLToPath(import.meta.url)), 'inverse-totient-results.json');
const elapsedMs = safeInteger(Date.now() - experimentStartedAt, 'runtime');
result.run.runtimeMs = elapsedMs;
result.run.withinFewMinutes = elapsedMs <= RUN_LIMIT_MS;
assert(result.run.withinFewMinutes, `bounded run exceeded ${RUN_LIMIT_MS} ms`);
fs.writeFileSync(normalizedOutputPath, `${JSON.stringify(result, null, 2)}\n`, 'utf8');

console.log(JSON.stringify({
  output: normalizedOutputPath,
  maxM: MAX_M,
  maxN: MAX_N,
  recursiveTotal,
  sieveTotal,
  maxFiber,
  supportObstructionPairs: supportObstructionPairs.length,
  dyadicFormulaChecks,
  initialSingletons: initialSingletons.length,
  earliestB1ThenB0: firstDrop ?? '没有（在全部 500 个两级均不超出 1000 的相邻层级中）',
  squarefullCount: squarefullRecords.length,
  squarefullOddPairs: oddSquarefullPowerOfTwoPairCount.checked,
  runtimeMs: elapsedMs,
}, null, 2));
