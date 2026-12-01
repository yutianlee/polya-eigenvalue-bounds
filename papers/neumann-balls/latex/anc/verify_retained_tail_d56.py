#!/usr/bin/env python3
"""Exact self-contained audit of the retained-tail bridge for d=5,6.

The active retained-node profiles have weights

    M=2: (1, 1),
    M=3: (1, 1, 1/2),
    M=4: (1, 1, 1/2, 2).

This checker reconstructs the six correlated curvature majorants, all
endpoint substitutions, the four inherited joins, and the exceptional
d=5 left endpoint.  Every acceptance decision uses Fraction arithmetic.
"""

from __future__ import annotations

from fractions import Fraction as F
from math import comb


if not __debug__:
    raise SystemExit("Refusing optimized Python: exact assertions must remain enabled.")


Polynomial = list[F]

PI_LOWER = F(333, 106)
PI_UPPER = F(355, 113)
PI_SHARP_LOWER = F(3141592, 10**6)

WEIGHTS = {
    2: (F(1), F(1)),
    3: (F(1), F(1), F(1, 2)),
    4: (F(1), F(1), F(1, 2), F(2)),
}

ALPHA = {
    1: (F(8853, 10**4), F(8854, 10**4)),
    2: (F(25887, 10**4), F(25888, 10**4)),
    3: (F(38305, 10**4), F(38307, 10**4)),
    4: (F(48947, 10**4), F(48949, 10**4)),
}
ALPHA_ENDPOINT_UPPER = {
    1: F(885342, 10**6),
    2: F(2588755, 10**6),
    3: F(3830650, 10**6),
    4: F(4894854, 10**6),
}
E = {
    5: (F(4472, 10**5), F(4473, 10**5)),
    6: (F(3402, 10**5), F(3403, 10**5)),
}
E_ENDPOINT_UPPER = {
    5: F(4472136, 10**8),
    6: F(3402070, 10**8),
}
BETA = {5: F(1, 125), 6: F(5, 432)}
D_ENDPOINT_LOWER = {
    5: F(26342, 10000),
    6: F(26127, 10000),
}

# (dimension, retained profile, t-left, t-right).  The t-intervals contain
# the physical images of the corresponding a-intervals below.
BANDS = (
    (5, 2, F(121, 125), F(1069, 1000)),
    (5, 3, F(837, 1000), F(970, 1000)),
    (5, 4, F(736, 1000), F(839, 1000)),
    (6, 2, F(121, 125), F(1078, 1000)),
    (6, 3, F(837, 1000), F(970, 1000)),
    (6, 4, F(736, 1000), F(839, 1000)),
)
A_BANDS = {
    (5, 2): (F(41, 50), F(11, 10)),
    (5, 3): (F(11, 10), F(17, 10)),
    (5, 4): (F(17, 10), F(5, 2)),
    (6, 2): (F(4, 5), F(11, 10)),
    (6, 3): (F(11, 10), F(17, 10)),
    (6, 4): (F(17, 10), F(5, 2)),
}
TAU = {
    F(4, 5): F(1077218, 10**6),
    F(41, 50): F(1068388, 10**6),
    F(11, 10): F(968730, 10**6),
    F(17, 10): F(837884, 10**6),
    F(5, 2): F(736807, 10**6),
}

INDEPENDENT_ENDPOINT_TARGETS = {
    (5, 2, F(41, 50)): F(201, 200),
    (5, 2, F(11, 10)): F(21, 20),
    (5, 3, F(17, 10)): F(26, 25),
    (5, 4, F(5, 2)): F(26, 25),
    (6, 2, F(4, 5)): F(101, 100),
    (6, 2, F(11, 10)): F(21, 20),
    (6, 3, F(17, 10)): F(103, 100),
    (6, 4, F(5, 2)): F(26, 25),
}


def centered_coefficients(
    polynomial: Polynomial, left: F, right: F
) -> Polynomial:
    """Return q_j in U(m+h*xi)=sum q_j*xi^j for |xi|<=1."""

    midpoint = (left + right) / 2
    half_width = (right - left) / 2
    return [
        half_width**power
        * sum(
            F(comb(exponent, power))
            * midpoint ** (exponent - power)
            * polynomial[exponent]
            for exponent in range(power, len(polynomial))
        )
        for power in range(len(polynomial))
    ]


def weighted_curvature_majorant(dimension: int, layers: int) -> Polynomial:
    """Coefficientwise majorant after forming the complete weighted sum."""

    upper = [F(0) for _ in range(3 * dimension + 1)]

    def power_sum(power: int, endpoint: int) -> F:
        return sum(
            WEIGHTS[layers][layer - 1]
            * (ALPHA[layer][endpoint] / dimension) ** power
            for layer in range(1, layers + 1)
        )

    def add_family(radial_power: int, shift: int, prefactor: F) -> None:
        for total_power in range(radial_power + 1):
            for alpha_power in range(total_power + 1):
                scalar = (
                    prefactor
                    * (-1) ** total_power
                    * comb(radial_power, total_power)
                    * comb(total_power, alpha_power)
                )
                e_power = total_power - alpha_power
                lower = E[dimension][0] ** e_power * power_sum(alpha_power, 0)
                upper_monomial = (
                    E[dimension][1] ** e_power * power_sum(alpha_power, 1)
                )
                exponent = shift + 3 * total_power - alpha_power
                upper[exponent] += scalar * (
                    upper_monomial if scalar > 0 else lower
                )

    add_family(dimension - 1, 3, F(1))
    add_family(dimension - 3, 9, -BETA[dimension])
    return [
        coefficient * F(exponent * exponent, 9)
        for exponent, coefficient in enumerate(upper)
    ]


def radius_lower(dimension: int, layer: int, endpoint: F) -> F:
    return (
        1
        - ALPHA_ENDPOINT_UPPER[layer] * TAU[endpoint] ** 2 / dimension
        - E_ENDPOINT_UPPER[dimension] / endpoint
    )


def endpoint_lower(dimension: int, layers: int, endpoint: F) -> F:
    q_value = BETA[dimension] / endpoint**2
    return (
        D_ENDPOINT_LOWER[dimension]
        / endpoint
        * sum(
            WEIGHTS[layers][layer - 1]
            * radius_lower(dimension, layer, endpoint) ** (dimension - 3)
            * (radius_lower(dimension, layer, endpoint) ** 2 - q_value)
            for layer in range(1, layers + 1)
        )
    )


def verify_input_boxes_and_activation() -> None:
    for layer, (lower, upper) in ALPHA.items():
        scale = F(9 * (4 * layer - 3) ** 2, 128)
        assert lower**3 < scale * PI_LOWER**2
        assert scale * PI_UPPER**2 < upper**3
    for dimension, (lower, upper) in E.items():
        exact_square = F(1, 4 * dimension**3)
        assert lower**2 < exact_square < upper**2
    for dimension, layers, left, right in BANDS:
        a_left, a_right = A_BANDS[(dimension, layers)]
        assert a_right * left**3 < 1
        assert a_left * right**3 > 1

    for layer, alpha_upper in ALPHA_ENDPOINT_UPPER.items():
        scale = F(9 * (4 * layer - 3) ** 2, 128)
        assert scale * PI_UPPER**2 < alpha_upper**3
    for dimension, e_upper in E_ENDPOINT_UPPER.items():
        assert F(1, 4 * dimension**3) < e_upper**2
    for endpoint, tau in TAU.items():
        assert 1 < endpoint * tau**3

    # The three activation comparisons use the largest retained layer at
    # the left endpoint.  All smaller layers and larger a are easier.
    for layers, endpoint in (
        (2, F(4, 5)),
        (3, F(11, 10)),
        (4, F(17, 10)),
    ):
        assert ALPHA_ENDPOINT_UPPER[layers] * TAU[endpoint] ** 2 < F(18, 5)
    assert F(1) / (4 * F(4, 5) ** 2 * 5) < F(7, 25) ** 2
    for dimension in (5, 6):
        smallest_a = A_BANDS[(dimension, 2)][0]
        assert BETA[dimension] / smallest_a**2 < F(7, 50) ** 2

    sqrt_upper = {5: F(223607, 100000), 6: F(244949, 100000)}
    assert F(15, 8) * PI_LOWER / sqrt_upper[5] > D_ENDPOINT_LOWER[5]
    assert F(32, 5) / sqrt_upper[6] > D_ENDPOINT_LOWER[6]

    for (dimension, layers), endpoints in A_BANDS.items():
        for endpoint in endpoints:
            q_value = BETA[dimension] / endpoint**2
            for layer in range(1, layers + 1):
                radius = radius_lower(dimension, layer, endpoint)
                assert radius > F(6, 25)
                assert q_value < F(1, 50)
                assert radius**2 > q_value


def verify_curvature() -> tuple[F, F, F]:
    records: list[tuple[F, F, F, int, int]] = []
    for dimension, layers, left, right in BANDS:
        coefficients = centered_coefficients(
            weighted_curvature_majorant(dimension, layers), left, right
        )
        center = coefficients[0]
        tail = sum(abs(value) for value in coefficients[1:])
        cap = center + tail
        assert cap < 0
        records.append((center, tail, cap, dimension, layers))

    assert len(records) == 6
    center_record = max(records, key=lambda row: row[0])
    tail_record = max(records, key=lambda row: row[1])
    cap_record = max(records, key=lambda row: row[2])
    assert center_record[0] < -F(69, 1000)
    assert tail_record[1] < F(51, 1000)
    assert cap_record[2] < -F(9, 500)
    assert center_record[3:] == (5, 4)
    assert tail_record[3:] == (5, 4)
    assert cap_record[3:] == (5, 4)
    return center_record[0], tail_record[1], cap_record[2]


def verify_endpoints() -> F:
    values: dict[tuple[int, int, F], F] = {}
    for (dimension, layers), endpoints in A_BANDS.items():
        for endpoint in endpoints:
            value = endpoint_lower(dimension, layers, endpoint)
            values[(dimension, layers, endpoint)] = value
            assert value > 1

    assert len(values) == 12
    for key, target in INDEPENDENT_ENDPOINT_TARGETS.items():
        assert values[key] > target

    # At each join the new retained term is active and strictly positive.
    for dimension in (5, 6):
        for layer, endpoint in ((3, F(11, 10)), (4, F(17, 10))):
            q_value = BETA[dimension] / endpoint**2
            radius = radius_lower(dimension, layer, endpoint)
            assert radius ** (dimension - 3) * (radius**2 - q_value) > 0

    smallest_key = min(values, key=values.__getitem__)
    assert smallest_key == (5, 2, F(41, 50))
    assert values[smallest_key] > F(201, 200)

    # Reproduce the coarser binding substitution printed in the appendix.
    displayed_radii = (F(7433, 10000), F(443, 1250))
    assert radius_lower(5, 1, F(41, 50)) > displayed_radii[0]
    assert radius_lower(5, 2, F(41, 50)) > displayed_radii[1]
    displayed_q = F(20, 1681)
    displayed_value = (
        F(26342, 10000)
        * F(50, 41)
        * sum(
            radius**2 * (radius**2 - displayed_q)
            for radius in displayed_radii
        )
    )
    assert displayed_value > F(201, 200)
    return values[smallest_key] - 1


def verify_exceptional_left_endpoint() -> F:
    t_lower = F(1077217, 10**6)
    e_lower = F(4472135, 10**8)
    alpha_lower = (
        F(885341, 10**6),
        F(2588753, 10**6),
        F(3830649, 10**6),
    )
    assert t_lower**3 < F(5, 4)
    assert e_lower**2 < F(1, 4 * 5**3)
    for layer, lower in enumerate(alpha_lower, start=1):
        scale = F(9 * (4 * layer - 3) ** 2, 128)
        assert lower**3 < scale * PI_SHARP_LOWER**2

    dimension_upper = F(32929, 12500)
    assert (15 * PI_UPPER * 12500) ** 2 < 5 * (8 * 32929) ** 2
    radial_upper = tuple(
        1 - lower * t_lower**2 / 5 - e_lower * t_lower**3
        for lower in alpha_lower
    )
    assert radial_upper[0] < F(73863, 10**5)
    assert radial_upper[1] < F(34331, 10**5)
    assert radial_upper[2] < F(1, 10)
    assert F(1, 10) ** 2 < F(1, 80)

    phase_upper = (
        dimension_upper
        * F(5, 4)
        * sum(
            radius**2 * (radius**2 - F(1, 80))
            for radius in (F(73863, 10**5), F(34331, 10**5))
        )
    )
    assert phase_upper == F(
        499285525784791015502089,
        500000000000000000000000,
    )
    assert phase_upper < F(999, 1000)
    return phase_upper


def main() -> None:
    verify_input_boxes_and_activation()
    center, tail, cap = verify_curvature()
    endpoint_excess = verify_endpoints()
    exceptional_upper = verify_exceptional_left_endpoint()
    print(
        "PASS d=5,6 weighted curvature: "
        f"q0 max={center}, R max={tail}, cap max={cap}."
    )
    print(
        "PASS d=5,6 endpoints: twelve endpoint values, eight independent "
        f"targets, four inherited joins; minimum excess={endpoint_excess}."
    )
    print(
        "PASS exceptional d=5,a=4/5 upper bound: "
        f"{exceptional_upper} < 999/1000."
    )
    print("PASS: exact retained-tail bridge in dimensions d=5,6.")


if __name__ == "__main__":
    main()
