"""按替换表构造与正整数 x 同欧拉函数值的伙伴。"""

import argparse


def _mate_from_rows(x: int, rows: tuple[tuple[int, int, int], ...]) -> int | None:
    for prime, numerator, denominator in rows:
        quotient, remainder = divmod(x, prime)
        if remainder:
            return x * numerator // denominator
        if quotient % prime:
            return quotient * (prime - 1)
    return None


def nearby_totient_mate(x: int) -> int | None:
    """返回一个不同的同值整数，替换表未覆盖时返回 None。"""
    if x <= 0:
        raise ValueError("x 必须为正整数")
    if x % 2:
        return 2 * x
    if x % 4:
        return x // 2

    mate = _mate_from_rows(x, ((3, 6, 4), (7, 7, 6)))
    if mate is not None:
        return mate

    if x % 7**3:
        rows = ((127, 127, 147), (3557, 6 * 3557, 196 * 127))
    elif x % 3**3:
        rows = ((13, 26, 36), (3823, 3823, 3822))
    else:
        rows = ((127, 127, 126), (37339, 37339, 37338))
    return _mate_from_rows(x, rows)


def _reference_totient(value: int) -> int:
    """仅在测试中用试除计算欧拉函数。"""
    result = value
    divisor = 2
    while divisor * divisor <= value:
        if value % divisor == 0:
            result -= result // divisor
            while value % divisor == 0:
                value //= divisor
        divisor += 1
    if value > 1:
        result -= result // value
    return result


def _self_test() -> None:
    three_squared = 4 * 3**2
    seven_squared = three_squared * 7**2
    seven_cubed = three_squared * 7**3
    both_cubed = seven_cubed * 3
    rows = (
        (4, 3, 6, 4),
        (three_squared, 7, 7, 6),
        (seven_squared, 127, 127, 147),
        (seven_squared * 127**2, 3557, 6 * 3557, 196 * 127),
        (both_cubed, 127, 127, 126),
        (both_cubed * 127**2, 37339, 37339, 37338),
        (seven_cubed, 13, 26, 36),
        (seven_cubed * 13**2, 3823, 3823, 3822),
    )
    cases: list[tuple[int, int | None]] = [(1, 2), (2, 1), (9, 18), (18, 9)]
    for base, prime, numerator, denominator in rows:
        for scale in (1, 2**6):
            x = base * scale
            cases.append((x, x * numerator // denominator))
            cases.append((x * prime, x * (prime - 1)))
    cases.extend(
        (
            (seven_squared * 127**2 * 3557**2, None),
            (both_cubed * 127**2 * 37339**2, None),
            (seven_cubed * 13**2 * 3823**2, None),
        )
    )
    for x, expected in cases:
        mate = nearby_totient_mate(x)
        if mate != expected:
            raise AssertionError(f"x={x} 时应得到 {expected}，实际得到 {mate}")
        if mate is None:
            continue
        if mate <= 0 or mate == x or _reference_totient(x) != _reference_totient(mate):
            raise AssertionError(f"x={x} 与 y={mate} 应为不同的正整数且欧拉函数值相同")
        if x % 4 == 0 and (mate % 2 or not (2 * x <= 3 * mate and 2 * mate <= 3 * x)):
            raise AssertionError(f"x={x} 的偶数伙伴 y={mate} 应在 [2x/3, 3x/2] 内")
    print(f"{len(cases)} 项测试通过")


def main() -> None:
    parser = argparse.ArgumentParser(description="按替换表构造欧拉函数同值伙伴")
    parser.add_argument("x", type=int, nargs="?", help="正整数")
    parser.add_argument("--self-test", action="store_true", help="核对替换表的全部分支")
    args = parser.parse_args()

    if args.self_test:
        _self_test()
        return
    if args.x is None or args.x <= 0:
        parser.error("请输入正整数 x，或使用 --self-test")
    print(nearby_totient_mate(args.x))


if __name__ == "__main__":
    main()
