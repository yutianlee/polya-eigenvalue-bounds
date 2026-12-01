"""Independent exact audit of the analytic finite beta-bridge proof.

After the displayed monotonicity lemma, the curvature calculation reduces
to seven directed rational point substitutions.  This script checks those
points, the endpoint tables (L.5.25)--(L.5.26) and
(L.5.44)--(L.5.46), and the displayed exceptional residual (L.5.47).
Acceptance uses Fraction arithmetic only.
"""

from fractions import Fraction as F

if not __debug__:
    raise SystemExit("Refusing optimized Python: exact assertions must remain enabled.")


SQRT_51 = {
    5: (F(38, 17), F(161, 72)),
    6: (F(120, 49), F(49, 20)),
    7: (F(37, 14), F(127, 48)),
    8: (F(280, 99), F(99, 35)),
    9: (F(3), F(3)),
}

POW_51 = {
    F(3): (F(52, 25), F(2081, 1000)),
    F(17, 4): (F(2623, 1000), F(328, 125)),
    F(19, 4): (F(113, 40), F(1413, 500)),
    F(5): (F(731, 250), F(117, 40)),
}

POW_52 = {
    F(5, 2): (F(921, 500), F(1843, 1000)),
    F(11, 4): (F(981, 500), F(1963, 1000)),
    F(3): (F(52, 25), F(2081, 1000)),
}


def verify_sqrt_bounds(bounds):
    assert set(bounds) == set(range(5, 10))
    for dimension, (lower, upper) in bounds.items():
        assert lower > 0
        assert lower <= upper
        assert lower**2 <= dimension <= upper**2, (
            f"d={dimension}: invalid rational square-root enclosure"
        )


def verify_power_bounds(bounds):
    for value, (lower, upper) in bounds.items():
        assert value > 0
        assert lower > 0
        assert lower < upper
        assert lower**3 < value**2 < upper**3, (
            f"a={value}: invalid rational two-thirds-power enclosure"
        )


def psi_box(d, left, right, sqrt_bounds, power_bounds):
    n = d - 1
    ell, upper = sqrt_bounds[d]

    def values(endpoint):
        low_power, upper_power = power_bounds[endpoint]
        u_minus = F(1, 1) / (2 * endpoint * d * upper)
        u_plus = F(1, 1) / (2 * endpoint * d * ell)
        v_minus = F(22, 25) / (d * upper_power)
        v_plus = F(887, 1000) / (d * low_power)
        return u_minus, u_plus, v_minus, v_plus

    u_left_minus, u_left_plus, v_left_minus, v_left_plus = values(left)
    u_right_minus, _, v_right_minus, _ = values(right)

    rho_left_minus = 1 - u_left_plus - v_left_plus
    rho_right_plus = 1 - u_right_minus - v_right_minus
    U_left_plus = u_left_plus + F(2, 3) * v_left_plus
    Q_plus = (
        2 * rho_right_plus**2
        - n
        * rho_left_minus
        * (4 * u_right_minus + F(22, 9) * v_right_minus)
        + n * (n - 1) * U_left_plus**2
    )
    P_minus = (1 - u_left_plus) ** (n - 2) * (
        2 - 4 * d * u_left_plus + d * (d + 1) * u_left_plus**2
    )
    psi_upper = 3 * rho_right_plus ** (n - 2) * Q_plus - P_minus
    return psi_upper, Q_plus


# Seven point substitutions left after analytic monotonicity:
# (dimension, endpoint, displayed Q lower bound, displayed Psi upper bound).
PSI_POINTS = (
    (5, F(3), F(7, 10), F(11, 100)),
    (6, F(3), F(3, 4), F(1, 12)),
    *((d, F(5), F(1), F(103, 100)) for d in range(5, 10)),
)


def beta(d):
    return F((d - 1) * (d - 2) * (d - 3), 24 * d**3)


def K(d):
    return F((d - 3) * (4 * d * d - 1), 96 * d**3)


HLOW_51 = {
    5: F(979, 1000),
    6: F(251, 256),
    7: F(637, 648),
    8: F(197, 200),
    9: F(955, 968),
}
DLOW_51 = {
    5: F(263, 100),
    6: F(5, 2),
    7: F(5, 2),
    8: F(5, 2),
    9: F(5, 2),
}

# Primitive rational lower bounds obtained from the closed Gamma formulas,
# using 707/500 < sqrt(2), 333/106 < pi < 355/113 and the displayed
# rational square-root bounds.  These comparisons make the table inputs
# HLOW_51, HLOW_52, and DLOW_51 fail closed instead of treating them as
# unaudited constants.
H_RATIONAL_LOWER = {
    5: F(160, 231) * F(707, 500),
    6: F(32768, 15015) * F(707, 500) / F(355, 113),
    7: F(896, 1287) * F(707, 500),
    8: F(8388608, 3828825) * F(707, 500) / F(355, 113),
    9: F(32256, 46189) * F(707, 500),
}
D_RATIONAL_LOWER = {
    5: F(3, 8) * F(333, 106) * F(38, 17),
    6: F(16, 15) * F(120, 49),
    7: F(5, 16) * F(333, 106) * F(37, 14),
    8: F(64, 35) * F(707, 500),
    9: F(105, 128) * F(333, 106),
}

BRACKET_LOWER_51 = {
    (5, F(3)): F(1),
    (5, F(5)): F(32, 25),
    (6, F(3)): F(1),
    (6, F(5)): F(63, 50),
    (7, F(3)): F(49, 50),
    (7, F(5)): F(5, 4),
    (8, F(3)): F(49, 50),
    (8, F(5)): F(31, 25),
    (9, F(3)): F(97, 100),
    (9, F(5)): F(123, 100),
}

E_LOWER_51 = {
    (5, F(3)): F(1007, 1000),
    (5, F(5)): F(1013, 1000),
    (6, F(3)): F(126, 125),
    (6, F(5)): F(507, 500),
    (7, F(3)): F(203, 200),
    (7, F(5)): F(1019, 1000),
    (8, F(3)): F(1021, 1000),
    (8, F(5)): F(128, 125),
    (9, F(3)): F(513, 500),
    (9, F(5)): F(1027, 1000),
}


def endpoint_E_51(d, endpoint):
    ell, upper = SQRT_51[d]
    c_minus = F(1, 2 * d) / upper
    c_plus = F(1, 2 * d) / ell
    power_lower = F(52, 25) if endpoint == 3 else F(73, 25)
    n = d - 1
    sigma_d = F(2 * d + 1, 2)
    rho = 1 - c_plus / endpoint - F(887, 1000 * d) / power_lower
    sigma = 1 - c_minus / endpoint
    bracket = (
        3 * rho**n
        - sigma**n
        - 3 * beta(d) / endpoint**2
    )
    evaluator = (
        HLOW_51[d]
        - sigma_d * c_plus / endpoint
        - K(d) / (endpoint - c_plus) ** 2
        + DLOW_51[d] / (8 * endpoint) * bracket
    )
    return evaluator, bracket


SQRT_52 = {
    5: (F(559, 250), F(2237, 1000)),
    6: (F(120, 49), F(49, 20)),
    7: (F(37, 14), F(127, 48)),
    8: (F(280, 99), F(99, 35)),
    9: (F(3), F(3)),
}
HLOW_52 = {
    5: F(489, 500),
    6: F(251, 256),
    7: F(637, 648),
    8: F(197, 200),
    9: F(955, 968),
}

SPECIAL_52 = {(5, F(5, 2))}
E_LOWER_52 = {
    (5, F(3)): F(1),
    (6, F(5, 2)): F(1),
    (6, F(3)): F(1),
    (7, F(5, 2)): F(126, 125),
    (7, F(3)): F(1),
    (8, F(5, 2)): F(507, 500),
    (8, F(3)): F(1),
    (9, F(5, 2)): F(1019, 1000),
    (9, F(3)): F(1),
}

L547_RESIDUAL_NUMERATOR = (
    83987077439762220307260301007029172477429775686869
)
L547_RESIDUAL_DENOMINATOR = (
    128153104764150034444053378142712998800000000000000000
)


def endpoint_E_52(d, endpoint):
    ell, upper = SQRT_52[d]
    c_minus = F(1, 2 * d) / upper
    c_plus = F(1, 2 * d) / ell
    power_lower = F(921, 500) if endpoint == F(5, 2) else F(52, 25)
    n = d - 1
    sigma_d = F(2 * d + 1, 2)
    rho = 1 - c_plus / endpoint - F(887, 1000 * d) / power_lower
    sigma = 1 - c_minus / endpoint
    bracket = (
        3 * rho**n
        - sigma**n
        - 3 * beta(d) / endpoint**2
    )
    evaluator = (
        HLOW_52[d]
        - sigma_d * c_plus / endpoint
        - K(d) / (endpoint - c_plus) ** 2
        + F(5, 16 * endpoint) * bracket
    )
    return evaluator, bracket


def exact_text(value):
    return (
        str(value.numerator)
        if value.denominator == 1
        else f"{value.numerator}/{value.denominator}"
    )


def verify():
    assert F(707, 500) ** 2 < 2
    assert F(333, 106) < F(355, 113)
    assert F(22, 25) ** 3 < F(9, 128) * F(333, 106) ** 2
    assert F(9, 128) * F(355, 113) ** 2 < F(887, 1000) ** 3
    verify_sqrt_bounds(SQRT_51)
    verify_sqrt_bounds(SQRT_52)
    verify_power_bounds(POW_51)
    verify_power_bounds(POW_52)

    assert set(H_RATIONAL_LOWER) == set(range(5, 10))
    assert set(D_RATIONAL_LOWER) == set(range(5, 10))
    for d in range(5, 10):
        assert H_RATIONAL_LOWER[d] > HLOW_51[d], (
            f"(L.5.25), d={d}: primitive h_d lower bound failed"
        )
        assert H_RATIONAL_LOWER[d] > HLOW_52[d], (
            f"(L.5.44), d={d}: primitive h_d lower bound failed"
        )
        assert D_RATIONAL_LOWER[d] > DLOW_51[d], (
            f"(L.5.25), d={d}: primitive D_d lower bound failed"
        )

    exact_margins = []

    assert len(PSI_POINTS) == 7
    assert {(d, endpoint) for d, endpoint, _, _ in PSI_POINTS} == {
        (5, F(3)),
        (6, F(3)),
        *((d, F(5)) for d in range(5, 10)),
    }
    for d, endpoint, q_threshold, psi_threshold in PSI_POINTS:
        power_bounds = POW_52 if endpoint == F(3) else POW_51
        psi_upper, q_upper = psi_box(
            d, endpoint, endpoint, SQRT_51, power_bounds
        )
        assert q_upper > q_threshold, (
            f"beta Psi point, d={d}, a={endpoint}: Q sign bound failed"
        )
        assert psi_upper < psi_threshold, (
            f"beta Psi point, d={d}, a={endpoint}: Psi bound failed"
        )
        exact_margins.extend(
            (q_upper - q_threshold, psi_threshold - psi_upper)
        )
        print(
            f"PSI-POINT d={d} a={endpoint} PASS "
            f"Q={exact_text(q_upper)} Psi={exact_text(psi_upper)}"
        )

    expected_51_keys = {
        (d, endpoint) for d in range(5, 10) for endpoint in (F(3), F(5))
    }
    assert set(BRACKET_LOWER_51) == expected_51_keys
    assert set(E_LOWER_51) == expected_51_keys
    for d, endpoint in sorted(expected_51_keys):
        evaluator, bracket = endpoint_E_51(d, endpoint)
        bracket_threshold = BRACKET_LOWER_51[(d, endpoint)]
        evaluator_threshold = E_LOWER_51[(d, endpoint)]
        assert bracket > bracket_threshold, (
            f"(L.5.25b), d={d}, A={endpoint}: bracket bound failed"
        )
        assert bracket > F(4, 5)
        assert evaluator > evaluator_threshold, (
            f"(L.5.26), d={d}, A={endpoint}: endpoint bound failed"
        )
        assert evaluator > 1 + F(1, 4000)
        exact_margins.extend(
            (
                bracket - bracket_threshold,
                evaluator - evaluator_threshold,
            )
        )
        print(
            f"ENDPOINT51 d={d} A={endpoint} PASS "
            f"bracket={exact_text(bracket)} E={exact_text(evaluator)}"
        )

    all_52_keys = {
        (d, endpoint)
        for d in range(5, 10)
        for endpoint in (F(5, 2), F(3))
    }
    assert all_52_keys - set(E_LOWER_52) == SPECIAL_52
    assert set(E_LOWER_52).isdisjoint(SPECIAL_52)
    for d, endpoint in sorted(E_LOWER_52):
        evaluator, bracket = endpoint_E_52(d, endpoint)
        evaluator_threshold = E_LOWER_52[(d, endpoint)]
        assert bracket > 0, (
            f"(L.5.45), d={d}, A={endpoint}: nonpositive bracket"
        )
        assert bracket > F(4, 5)
        assert evaluator > evaluator_threshold, (
            f"(L.5.46), d={d}, A={endpoint}: endpoint bound failed"
        )
        assert evaluator > 1 + F(1, 4000)
        exact_margins.extend(
            (
                bracket,
                evaluator - evaluator_threshold,
            )
        )
        print(
            f"ENDPOINT52 d={d} A={endpoint} PASS "
            f"bracket={exact_text(bracket)} E={exact_text(evaluator)}"
        )

    # Reconstruct the exceptional d=5, a=5/2 substitution in (L.5.47)
    # from the primitive directed rational bounds printed in the supplement.
    # The first exact inequality is the cubed form of
    # alpha_1/a^(2/3) < 4807/10000, using
    # alpha_1=(3*pi/(8*sqrt(2)))^(2/3), pi<355/113,
    # sqrt(2)>707/500, and a=5/2.
    assert (
        F(3) * F(355, 113) / (F(20) * F(707, 500))
    ) ** 2 < F(4807, 10000) ** 3
    special_a = F(5, 2)
    special_h_lower = F(160, 231) * F(707, 500)
    special_ca_upper = F(10, 559)
    assert 1 - F(11, 2) * special_ca_upper > 0
    special_ca_lower = F(40, 2237)
    special_c_upper = F(25, 559)
    special_d_lower = F(15, 8) * F(333, 106) * F(1000, 2237)
    special_alpha_over_power_upper = F(4807, 10000)
    special_rho_lower = (
        1 - special_ca_upper - special_alpha_over_power_upper / 5
    )
    special_rho_zero_upper = 1 - special_ca_lower
    special_q = F(4, 3125)
    special_bracket = (
        3 * special_rho_lower**4
        - special_rho_zero_upper**4
        - 3 * special_q
    )
    assert special_bracket > F(4, 5)
    special_lower = (
        special_h_lower * (1 - F(11, 2) * special_ca_upper)
        - K(5) / (special_a - special_c_upper) ** 2
        + special_d_lower
        / (8 * special_a)
        * special_bracket
    )
    l547_residual = special_lower - 1
    assert l547_residual.numerator == L547_RESIDUAL_NUMERATOR
    assert l547_residual.denominator == L547_RESIDUAL_DENOMINATOR
    assert l547_residual > 0, "(L.5.47): displayed residual is nonpositive"
    assert l547_residual > F(3, 5000), (
        "(L.5.47): displayed residual does not exceed 3/5000"
    )
    assert l547_residual > F(1, 4000)
    exact_margins.extend(
        (
            l547_residual,
            l547_residual - F(3, 5000),
        )
    )
    print(
        "SPECIAL52 d=5 A=5/2 (L.5.47) PASS "
        f"residual={exact_text(l547_residual)} "
        f"margin_over_3/5000={exact_text(l547_residual - F(3, 5000))}"
    )

    assert exact_margins
    assert all(margin > 0 for margin in exact_margins)
    minimum_margin = min(exact_margins)
    assert minimum_margin > F(1, 20000)
    print(
        "PASS analytic beta tables: all finite rational comparisons and the displayed "
        "(L.5.47) residual are valid; "
        f"minimum_exact_margin={exact_text(minimum_margin)}"
    )


if __name__ == "__main__":
    verify()
