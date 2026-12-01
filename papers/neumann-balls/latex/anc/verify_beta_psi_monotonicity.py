"""Exact audit of the analytic monotonicity lemma for the beta curvature.

For m=d-1, write Psi=3 Phi_m(u,v)-Phi_m(u,0) and

    G_m = u Psi_u + (2/3) v Psi_v.

On the displayed rational rectangles, every adverse positive monomial of
G_m is absorbed by one of its negative linear terms.  Hence G_m<0 and
Psi_d(a) is increasing in a.  The former eighteen interval cells then
reduce to seven directed rational point substitutions.

All acceptance decisions use exact rational or symbolic arithmetic.
"""

from fractions import Fraction as F

import sympy as sp


if not __debug__:
    raise RuntimeError("exact audit assertions require Python without -O")


u, v = sp.symbols("u v", nonnegative=True)


def phi(n: int, second_variable: sp.Expr) -> sp.Expr:
    rho = 1 - u - second_variable
    return sp.expand(
        rho ** (n - 2)
        * (
            2 * rho**2
            - n * rho * (4 * u + sp.Rational(22, 9) * second_variable)
            + n
            * (n - 1)
            * (u + sp.Rational(2, 3) * second_variable) ** 2
        )
    )


# For m=4,5 these boxes cover a>=5/2; for m=6,7,8 they cover a>=3.
UV_BOXES = {
    4: (F(9, 500), F(1, 10)),
    5: (F(7, 500), F(81, 1000)),
    6: (F(1, 100), F(31, 500)),
    7: (F(3, 400), F(27, 500)),
    8: (F(1, 160), F(6, 125)),
}

MONOTONICITY_RESERVES = {
    4: (F(42), F(6)),
    5: (F(53), F(4)),
    6: (F(64), F(8)),
    7: (F(76), F(10)),
    8: (F(87), F(10)),
}

CHARGE_GAP_FLOORS = {
    4: (F(4, 5), F(1, 100)),
    5: (F(1, 4), F(7, 10)),
    6: (F(3, 4), F(2, 3)),
    7: (F(2, 5), F(1, 20)),
    8: (F(1, 2), F(1, 10)),
}

# Exact containment of the physical ranges in the five rectangles.  Here
# u=1/(2ad sqrt(d)) and v=alpha_1/(d a^(2/3)).
PHYSICAL_LOWER_DATA = {
    4: (F(5, 2), F(559, 250), F(921, 500)),
    5: (F(5, 2), F(120, 49), F(921, 500)),
    6: (F(3), F(37, 14), F(52, 25)),
    7: (F(3), F(280, 99), F(52, 25)),
    8: (F(3), F(3), F(52, 25)),
}

for n, (a_lower, sqrt_lower, power_lower) in PHYSICAL_LOWER_DATA.items():
    dimension = n + 1
    u_max, v_max = UV_BOXES[n]
    assert 1 / (2 * a_lower * dimension * sqrt_lower) < u_max
    assert F(887, 1000) / (dimension * power_lower) < v_max


charge_residuals: dict[int, tuple[F, F]] = {}

for n, (u_max, v_max) in UV_BOXES.items():
    psi = sp.expand(3 * phi(n, v) - phi(n, 0))
    generator = sp.Poly(
        sp.expand(
            u * sp.diff(psi, u)
            + sp.Rational(2, 3) * v * sp.diff(psi, v)
        ),
        u,
        v,
    )

    linear_u = -F(generator.coeff_monomial(u))
    linear_v = -F(generator.coeff_monomial(v))
    assert linear_u == 12 * n
    assert linear_v == F(80 * n, 9)

    # Charge pure-u positive monomials to u and every positive monomial
    # containing v to v:
    #   u^i <= U^(i-1)u,
    #   u^i v^j <= U^i V^(j-1)v.
    cost_u = F(0)
    cost_v = F(0)
    for (u_degree, v_degree), coefficient in generator.terms():
        coefficient = F(coefficient)
        if u_degree + v_degree == 1 or coefficient <= 0:
            continue
        if v_degree == 0:
            cost_u += coefficient * u_max ** (u_degree - 1)
        else:
            cost_v += (
                coefficient
                * u_max**u_degree
                * v_max ** (v_degree - 1)
            )

    displayed_u, displayed_v = MONOTONICITY_RESERVES[n]
    residual_u = linear_u - cost_u - displayed_u
    residual_v = linear_v - cost_v - displayed_v
    floor_u, floor_v = CHARGE_GAP_FLOORS[n]
    assert residual_u > floor_u
    assert residual_v > floor_v
    charge_residuals[n] = (residual_u, residual_v)
    print(
        f"m={n}: G_m <= -{displayed_u}u-{displayed_v}v < 0; "
        f"charge residuals=({residual_u},{residual_v}); PASS"
    )

assert set(charge_residuals) == set(UV_BOXES)
assert min(value[0] for value in charge_residuals.values()) > F(1, 4)
assert min(value[1] for value in charge_residuals.values()) > F(1, 1000)


SQRT_BOUNDS = {
    5: (F(38, 17), F(161, 72)),
    6: (F(120, 49), F(49, 20)),
    7: (F(37, 14), F(127, 48)),
    8: (F(280, 99), F(99, 35)),
    9: (F(3), F(3)),
}
POWER_BOUNDS = {
    F(3): (F(52, 25), F(2081, 1000)),
    F(5): (F(731, 250), F(117, 40)),
}


def point_psi_upper(dimension: int, endpoint: F) -> tuple[F, F]:
    """Return directed rational upper bounds for (Psi,Q) at one point."""

    n = dimension - 1
    sqrt_lower, sqrt_upper = SQRT_BOUNDS[dimension]
    power_lower, power_upper = POWER_BOUNDS[endpoint]
    u_minus = 1 / (2 * endpoint * dimension * sqrt_upper)
    u_plus = 1 / (2 * endpoint * dimension * sqrt_lower)
    v_minus = F(22, 25) / (dimension * power_upper)
    v_plus = F(887, 1000) / (dimension * power_lower)
    rho_minus = 1 - u_plus - v_plus
    rho_plus = 1 - u_minus - v_minus
    combined_plus = u_plus + F(2, 3) * v_plus
    q_plus = (
        2 * rho_plus**2
        - n * rho_minus * (4 * u_minus + F(22, 9) * v_minus)
        + n * (n - 1) * combined_plus**2
    )
    p_minus = (1 - u_plus) ** (n - 2) * (
        2
        - 4 * dimension * u_plus
        + dimension * (dimension + 1) * u_plus**2
    )
    return 3 * rho_plus ** (n - 2) * q_plus - p_minus, q_plus


for dimension, (sqrt_lower, sqrt_upper) in SQRT_BOUNDS.items():
    assert sqrt_lower**2 <= dimension <= sqrt_upper**2
for endpoint, (power_lower, power_upper) in POWER_BOUNDS.items():
    assert power_lower**3 < endpoint**2 < power_upper**3

POINT_TARGETS = {
    (5, F(3)): (F(11, 100), F(7, 10)),
    (6, F(3)): (F(1, 12), F(3, 4)),
    **{
        (dimension, F(5)): (F(103, 100), F(1))
        for dimension in range(5, 10)
    },
}

for (dimension, endpoint), (psi_target, q_target) in POINT_TARGETS.items():
    psi_upper, q_upper = point_psi_upper(dimension, endpoint)
    assert q_upper > q_target
    assert psi_upper < psi_target
    print(
        f"d={dimension}, a={endpoint}: "
        f"Q>{q_target}, Psi<{psi_target}; PASS"
    )


print(
    "PASS: beta-curvature monotonicity and all 7 endpoint substitutions "
    "are valid."
)
