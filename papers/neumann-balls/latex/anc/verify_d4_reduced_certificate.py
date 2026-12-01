"""Fail-closed exact audit of the reduced d=4 certificate.

This checker verifies the finite arithmetic in the A1 replacement of the
36-row frequency-cell certificate:

* the four power-trial rows, their cube-root bounds, and the resulting
  low-frequency staircase through x = 38/5;
* three normalized-phase bands, using coarse exact enclosures and the
  rational fourth-derivative/tangent argument displayed in the supplement;
* the d=4 beta lower envelope, including its two endpoints and a direct
  analytic concavity proof on a rational rectangle; and
* the exact joins with the existing low- and high-frequency arguments.

Every theorem decision below uses only integers and ``fractions.Fraction``.
Decimal strings are produced only for human-readable diagnostics.  The
standard rational enclosures for pi used here are analytic premises proved
in the manuscript; this script checks every subsequent rational implication.
The older Bernstein helper remains as a noncritical cross-check, but the
main ``verify()`` path audits the analytic calculus proof.
"""

from decimal import Decimal, localcontext
from fractions import Fraction as F
from math import comb


if not __debug__:
    raise SystemExit("Refusing optimized Python: exact assertions must remain enabled.")


ZERO = F(0)
ONE = F(1)


def require(condition: bool, message: str) -> None:
    if not condition:
        raise AssertionError(message)


def decimal_string(value: F, digits: int = 9) -> str:
    """Return a deterministic decimal diagnostic; never used for acceptance."""
    with localcontext() as context:
        context.prec = digits + 20
        result = Decimal(value.numerator) / Decimal(value.denominator)
        return format(result, f".{digits}f")


def iadd(x: tuple[F, F], y: tuple[F, F]) -> tuple[F, F]:
    return (x[0] + y[0], x[1] + y[1])


def ineg(x: tuple[F, F]) -> tuple[F, F]:
    return (-x[1], -x[0])


def imul(x: tuple[F, F], y: tuple[F, F]) -> tuple[F, F]:
    products = (
        x[0] * y[0],
        x[0] * y[1],
        x[1] * y[0],
        x[1] * y[1],
    )
    return (min(products), max(products))


def ipow_positive(x: tuple[F, F], exponent: int) -> tuple[F, F]:
    require(exponent >= 0, "interval exponent must be nonnegative")
    require(x[0] >= 0, "positive interval power received a negative endpoint")
    return (x[0] ** exponent, x[1] ** exponent)


def bernstein_coefficients(
    power_coefficients: list[F],
    left: F,
    right: F,
) -> list[F]:
    """Convert an exact power polynomial to Bernstein form on [left,right]."""
    degree = len(power_coefficients) - 1
    require(degree >= 0, "empty polynomial")
    require(left < right, "degenerate Bernstein interval")

    delta = right - left
    shifted = [ZERO for _ in range(degree + 1)]
    for power, coefficient in enumerate(power_coefficients):
        for index in range(power + 1):
            shifted[index] += (
                coefficient
                * comb(power, index)
                * left ** (power - index)
                * delta**index
            )

    result = []
    for index in range(degree + 1):
        result.append(
            sum(
                shifted[power]
                * F(comb(index, power), comb(degree, power))
                for power in range(index + 1)
            )
        )
    return result


# Rational source enclosures.
PI_LOWER = F(3141592, 10**6)
PI_UPPER = F(3141593, 10**6)
SQRT2_LOWER = F(1414213, 10**6)
SQRT2_UPPER = F(1414214, 10**6)

# alpha_n = (((n-3/4) 3*pi/(2*sqrt(2))) ** (2/3)).
# Cubing eliminates sqrt(2):
# alpha_n^3 = 9*pi^2*(4*n-3)^2/128.
ALPHA = {
    1: (F(44267, 50000), F(17707, 20000)),
    2: (F(2071, 800), F(64719, 25000)),
    3: (F(47883, 12500), F(76613, 20000)),
    4: (F(97897, 20000), F(244743, 50000)),
}


def verify_constant_enclosures() -> None:
    require(PI_LOWER < PI_UPPER, "reversed pi enclosure")
    require(SQRT2_LOWER**2 < 2 < SQRT2_UPPER**2, "sqrt(2) enclosure")

    for layer, (lower, upper) in ALPHA.items():
        cube_factor = F(9 * (4 * layer - 3) ** 2, 128)
        source_lower = cube_factor * PI_LOWER**2
        source_upper = cube_factor * PI_UPPER**2
        require(
            lower**3 < source_lower,
            f"alpha_{layer} lower enclosure",
        )
        require(
            upper**3 > source_upper,
            f"alpha_{layer} upper enclosure",
        )

    print(
        "PASS constants: pi/sqrt(2) source boxes imply all four coarse "
        "alpha enclosures."
    )


def q4_at_s(s: F) -> F:
    """The d=4 power-trial quotient after L=2*s^3."""
    require(s > 0, "Q4 received a nonpositive power")
    return s**2 * (2 * s + 1) * (2 * s + 4) / (2 * s + 2)


def verify_low_power_trials() -> None:
    # Each row is (ell, L_ell, rational upper bound for (L_ell/2)^(1/3),
    # exact Q4 value at that upper bound, rational squared-frequency wall).
    rows = (
        (1, 3, F(23, 20), F(1099791, 172000), F(7)),
        (2, 8, F(8, 5), F(24192, 1625), F(15)),
        (3, 15, F(197, 100), F(3805571731, 148500000), F(26)),
        (4, 24, F(23, 10), F(159229, 4125), F(39)),
    )

    for ell, angular_value, s_upper, quotient_upper, wall in rows:
        require(
            angular_value == ell * (ell + 2),
            f"degree {ell}: angular eigenvalue",
        )
        require(
            s_upper**3 > F(angular_value, 2),
            f"degree {ell}: cube-root upper bound",
        )
        require(
            q4_at_s(s_upper) == quotient_upper,
            f"degree {ell}: exact Q4 substitution",
        )
        require(
            quotient_upper < wall,
            f"degree {ell}: power-trial threshold wall",
        )

    multiplicities = tuple((ell + 1) ** 2 for ell in range(5))
    staircase = tuple(
        sum(multiplicities[: ell + 1]) for ell in range(len(multiplicities))
    )
    require(multiplicities == (1, 4, 9, 16, 25), "d=4 multiplicities")
    require(staircase == (1, 5, 14, 30, 55), "d=4 staircase counts")

    # Before each successive wall, the preceding staircase count dominates
    # W4(x)=(x^2)^2/64.  Strict sectorwise trial inequalities supply the next
    # count at the wall itself.
    walls = tuple(row[-1] for row in rows)
    for wall, count in zip(walls, staircase[:-1]):
        require(
            wall**2 / 64 < count,
            f"W4 below squared-frequency wall {wall}",
        )

    low_endpoint = F(38, 5)
    low_endpoint_squared = low_endpoint**2
    require(walls[-1] < low_endpoint_squared, "final power-trial interval")
    weyl_at_endpoint = low_endpoint**4 / 64
    require(weyl_at_endpoint == F(130321, 2500), "W4(38/5)")
    require(weyl_at_endpoint < staircase[-1], "low-range Weyl comparison")

    print(
        "PASS low power trials: four exact cube-root boxes give "
        "Q4(L_ell)<(7,15,26,39); staircase (1,5,14,30,55) covers "
        f"[0,38/5], with 55>W4(38/5)={weyl_at_endpoint} "
        f"({decimal_string(weyl_at_endpoint)})."
    )


# Each phase band is (M, a_left, a_right, t_lower, t_upper,
# curvature upper margin, uniform positive-r margin).
#
# Since t=a^(-1/3), [t_lower,t_upper] encloses the image of the a-band.
PHASE_BANDS = (
    (
        2,
        F(19, 20),
        F(11, 10),
        F(9687293, 10**7),
        F(10172448, 10**7),
        F(-3, 5),
        F(1, 4),
    ),
    (
        3,
        F(11, 10),
        F(17, 10),
        F(8378836, 10**7),
        F(9687294, 10**7),
        F(-6, 25),
        F(1, 25),
    ),
    (
        4,
        F(17, 10),
        F(13, 4),
        F(6751063, 10**7),
        F(8378837, 10**7),
        F(-13, 100),
        F(1, 10),
    ),
)

PHASE_BERNSTEIN_UPPERS = {
    2: (
        -6837, -6797, -6753, -6704, -6652, -6596,
        -6538, -6478, -6417, -6354, -6292, -6231,
    ),
    3: (
        -4239, -4008, -3743, -3453, -3157, -2878,
        -2645, -2500, -2491, -2682, -3150, -3992,
    ),
    4: (
        -4164, -4268, -4278, -4184, -3979, -3665,
        -3251, -2762, -2241, -1757, -1412, -1349,
    ),
}

ENDPOINT_T = {
    F(19, 20): (F(10172447, 10**7), F(10172448, 10**7)),
    F(11, 10): (F(9687293, 10**7), F(9687294, 10**7)),
    F(17, 10): (F(8378836, 10**7), F(8378837, 10**7)),
    F(13, 4): (F(6751063, 10**7), F(6751064, 10**7)),
}


def verify_cube_root_box(a: F, box: tuple[F, F], label: str) -> None:
    lower, upper = box
    require(lower > 0, f"{label}: nonpositive lower endpoint")
    require(lower**3 * a < 1, f"{label}: lower cube-root enclosure")
    require(upper**3 * a > 1, f"{label}: upper cube-root enclosure")


def theta2_upper_polynomial(layers: int) -> list[F]:
    """Coefficientwise upper bound for (a d/da)^2 P_{4,M}."""
    sum_bounds = {}
    for exponent in (1, 2, 3):
        sum_bounds[exponent] = (
            sum((ALPHA[n][0] / 4) ** exponent for n in range(1, layers + 1)),
            sum((ALPHA[n][1] / 4) ** exponent for n in range(1, layers + 1)),
        )

    coefficients = [ZERO for _ in range(12)]
    coefficients[3] = F(8 * layers, 3)
    coefficients[5] = -F(200, 9) * sum_bounds[1][0]
    coefficients[6] = -2 * layers
    coefficients[7] = F(392, 9) * sum_bounds[2][1]
    coefficients[8] = F(64, 9) * sum_bounds[1][1]
    coefficients[9] = F(3 * layers, 16) - 24 * sum_bounds[3][0]
    coefficients[10] = -F(50, 9) * sum_bounds[2][0]
    coefficients[11] = -F(121, 432) * sum_bounds[1][0]
    return coefficients


def phase_endpoint_interval(layers: int, a: F) -> tuple[F, F]:
    """Interval enclosure for P_{4,M}(a), using rational t/alpha boxes."""
    t = ENDPOINT_T[a]
    verify_cube_root_box(a, t, f"a={a}")
    t2 = ipow_positive(t, 2)
    t3 = ipow_positive(t, 3)
    t6 = ipow_positive(t, 6)
    total = (ZERO, ZERO)

    for layer in range(1, layers + 1):
        alpha_over_four = (ALPHA[layer][0] / 4, ALPHA[layer][1] / 4)
        radial = iadd(
            (ONE, ONE),
            ineg(
                iadd(
                    imul(alpha_over_four, t2),
                    (t3[0] / 16, t3[1] / 16),
                )
            ),
        )
        require(radial[0] > 0, f"P_4,{layers} endpoint radial positivity")
        summand = iadd(
            ipow_positive(radial, 3),
            ineg(imul((t6[0] / 256, t6[1] / 256), radial)),
        )
        total = iadd(total, summand)

    return imul((F(8, 3), F(8, 3)), imul(t3, total))


def verify_phase_bands() -> None:
    endpoint_reserve = F(1, 60)

    for (
        layers,
        a_left,
        a_right,
        t_lower,
        t_upper,
        curvature_margin,
        radial_margin,
    ) in PHASE_BANDS:
        require(t_lower**3 * a_right < 1, f"M={layers}: left t enclosure")
        require(t_upper**3 * a_left > 1, f"M={layers}: right t enclosure")

        # The worst radial value uses the largest layer and largest t.
        worst_radial = (
            1
            - (ALPHA[layers][1] / 4) * t_upper**2
            - t_upper**3 / 16
        )
        require(
            worst_radial > radial_margin,
            f"M={layers}: positive-r condition for wall-safe truncation",
        )

        upper_polynomial = theta2_upper_polynomial(layers)
        bernstein = bernstein_coefficients(
            upper_polynomial,
            t_lower,
            t_upper,
        )
        displayed_uppers = PHASE_BERNSTEIN_UPPERS[layers]
        require(
            len(bernstein) == len(displayed_uppers) == 12,
            f"M={layers}: displayed Bernstein vector length",
        )
        for coefficient, displayed_integer in zip(
            bernstein,
            displayed_uppers,
        ):
            require(displayed_integer < 0, "displayed curvature sign")
            require(
                10**4 * coefficient <= displayed_integer,
                f"M={layers}: displayed Bernstein upper integer",
            )
        require(
            max(bernstein) < curvature_margin,
            f"M={layers}: logarithmic-curvature Bernstein certificate",
        )

        left_value = phase_endpoint_interval(layers, a_left)
        right_value = phase_endpoint_interval(layers, a_right)
        require(
            left_value[0] > 1 + endpoint_reserve,
            f"M={layers}: left endpoint",
        )
        require(
            right_value[0] > 1 + endpoint_reserve,
            f"M={layers}: right endpoint",
        )

        print(
            f"PASS phase M={layers}, a=[{a_left},{a_right}]: "
            f"all degree-11 Bernstein coefficients < {curvature_margin}; "
            f"both endpoints > 1+{endpoint_reserve}; r>{radial_margin}."
        )

    for first, second in zip(PHASE_BANDS, PHASE_BANDS[1:]):
        require(first[2] == second[1], "gap between normalized phase bands")


def polynomial_value(coefficients: list[F], x: F) -> F:
    return sum(value * x**power for power, value in enumerate(coefficients))


def polynomial_derivative(coefficients: list[F]) -> list[F]:
    return [
        (power + 1) * coefficients[power + 1]
        for power in range(len(coefficients) - 1)
    ]


def repeated_derivative(coefficients: list[F], order: int) -> list[F]:
    result = coefficients
    for _ in range(order):
        result = polynomial_derivative(result)
    return result


def verify_analytic_phase_bands() -> None:
    endpoint_reserve = F(1, 60)

    for (
        layers,
        a_left,
        a_right,
        t_lower,
        t_upper,
        _legacy_curvature_margin,
        radial_margin,
    ) in PHASE_BANDS:
        require(t_lower**3 * a_right < 1, f"M={layers}: left t enclosure")
        require(t_upper**3 * a_left > 1, f"M={layers}: right t enclosure")

        worst_radial = (
            1
            - (ALPHA[layers][1] / 4) * t_upper**2
            - t_upper**3 / 16
        )
        require(
            worst_radial > radial_margin,
            f"M={layers}: positive-r condition",
        )

        # U_M bounds the logarithmic curvature above.  Divide by t^3>0
        # to obtain the displayed degree-eight polynomial J_M.
        upper_polynomial = theta2_upper_polynomial(layers)
        require(upper_polynomial[:3] == [ZERO, ZERO, ZERO], "t^3 factor")
        j = upper_polynomial[3:]
        require(len(j) == 9, "degree-eight J polynomial")
        require(j[4] > 0 and j[5] > 0, "positive J degree 4,5 terms")
        require(j[6] < 0 and j[7] < 0 and j[8] < 0, "negative J tail")

        k_upper = (
            24 * j[4]
            + 120 * j[5] * t_upper
            + 360 * j[6] * t_lower**2
            + 840 * j[7] * t_lower**3
            + 1680 * j[8] * t_lower**4
        )
        j_prime = polynomial_derivative(j)
        j_second = repeated_derivative(j, 2)
        j_third = repeated_derivative(j, 3)

        if layers == 2:
            require(k_upper < -3260, "M=2 fourth derivative")
            require(polynomial_value(j_third, t_lower) < -450, "M=2 J'''")
            require(polynomial_value(j_prime, t_lower) > 3, "M=2 J'(L)")
            require(polynomial_value(j_prime, t_upper) > 3, "M=2 J'(U)")
            require(polynomial_value(j, t_upper) < -F(1, 2), "M=2 J(U)")
        elif layers == 4:
            require(k_upper < -10904, "M=4 fourth derivative")
            require(polynomial_value(j_third, t_lower) < -783, "M=4 J'''")
            require(polynomial_value(j_prime, t_lower) > 3, "M=4 J'(L)")
            require(polynomial_value(j_prime, t_upper) > 1, "M=4 J'(U)")
            require(polynomial_value(j, t_upper) < -F(1, 5), "M=4 J(U)")
        else:
            split = F(9, 10)
            tangent_point = F(933, 1000)
            require(t_lower < split < tangent_point < t_upper, "M=3 split")
            require(k_upper < -8163, "M=3 fourth derivative")
            require(polynomial_value(j_third, t_lower) < -1069, "M=3 J'''")
            require(polynomial_value(j_prime, t_lower) > 5, "M=3 J'(L)")
            require(polynomial_value(j_prime, split) > 3, "M=3 J'(9/10)")
            require(polynomial_value(j, split) < -F(39, 100), "M=3 J(9/10)")
            require(
                polynomial_value(j_second, split) < -80,
                "M=3 J''(9/10)",
            )
            tangent_value = polynomial_value(j, tangent_point)
            tangent_slope = polynomial_value(j_prime, tangent_point)
            require(
                tangent_value + tangent_slope * (split - tangent_point)
                < -F(33, 100),
                "M=3 tangent at split",
            )
            require(
                tangent_value + tangent_slope * (t_upper - tangent_point)
                < -F(33, 100),
                "M=3 tangent at U",
            )

        left_value = phase_endpoint_interval(layers, a_left)[0]
        right_value = phase_endpoint_interval(layers, a_right)[0]
        require(left_value > 1 + endpoint_reserve, f"M={layers}: left endpoint")
        require(
            right_value > 1 + endpoint_reserve,
            f"M={layers}: right endpoint",
        )

        print(
            f"PASS analytic d=4 phase M={layers}: fourth-derivative/tangent "
            "ledger, positive radial factors, and endpoint chord."
        )

    for first, second in zip(PHASE_BANDS, PHASE_BANDS[1:]):
        require(first[2] == second[1], "gap between normalized phase bands")


# d=4 specialization of the beta lower envelope.
D4 = F(8, 3)
BETA4 = F(1, 256)
C4 = F(1, 16)
SIGMA4 = F(9, 2)
K4 = F(21, 2048)
H4_LOWER = F(2048) * SQRT2_LOWER / (945 * PI_UPPER)
H4_UPPER = F(2048) * SQRT2_UPPER / (945 * PI_LOWER)

BETA_LEFT = F(13, 4)
BETA_RIGHT = F(21, 4)
BETA_T = (F(5753695, 10**7), F(6751064, 10**7))
BETA_ENDPOINT_T = {
    BETA_LEFT: (F(6751063, 10**7), F(6751064, 10**7)),
    BETA_RIGHT: (F(5753695, 10**7), F(5753696, 10**7)),
}


def beta_endpoint_lower(a: F) -> F:
    t = BETA_ENDPOINT_T[a]
    verify_cube_root_box(a, t, f"beta a={a}")
    alpha_over_four_upper = ALPHA[1][1] / 4
    rho_zero = 1 - C4 / a
    rho_lower = 1 - C4 / a - alpha_over_four_upper * t[1] ** 2
    require(rho_lower > 0, f"beta a={a}: rho positivity")
    q = BETA4 / a**2
    bracket_lower = 3 * rho_lower**3 - rho_zero**3 - 3 * q
    h_factor = 1 - SIGMA4 * C4 / a
    require(h_factor > 0, f"beta a={a}: h factor")
    return (
        H4_LOWER * h_factor
        - K4 / (a - C4) ** 2
        + D4 / (8 * a) * bracket_lower
    )


def verify_beta_bridge() -> None:
    h_simple_lower = F(2048) * F(707, 500) / (945 * PI_UPPER)
    h_simple_upper = F(2048) * F(99, 70) / (945 * F(333, 106))
    require(h_simple_lower > F(39, 40), "d=4 simple h lower bound")
    require(h_simple_upper < 1, "d=4 simple h upper bound")
    require(0 < H4_LOWER < H4_UPPER < 1, "d=4 tight h enclosure")
    require(
        K4 / (BETA_LEFT - C4) ** 2 < F(1, 96),
        "d=4 beta theta bound",
    )

    # Uniform activation on the full band.
    rho_lower = (
        1
        - C4 / BETA_LEFT
        - (ALPHA[1][1] / 4) * BETA_T[1] ** 2
    )
    q_upper = BETA4 / BETA_LEFT**2
    require(rho_lower > F(4, 5), "d=4 beta rho lower bound")
    require(rho_lower**2 > q_upper, "d=4 beta activation")

    # Rational rectangle for the direct analytic curvature proof.
    require(F(1, 16) / BETA_RIGHT > F(1, 85), "beta u lower")
    require(F(1, 16) / BETA_LEFT < F(1, 50), "beta u upper")
    require(
        F(22, 25) / (4 * F(303, 100)) > F(9, 125),
        "beta v lower",
    )
    require(
        F(887, 1000) / (4 * F(219, 100)) < F(11, 100),
        "beta v upper",
    )

    u0 = F(1, 85)
    v0 = F(9, 125)
    psi_corner = (
        4
        - 36 * u0
        - 40 * v0
        + 72 * u0**2
        + 176 * u0 * v0
        + 70 * v0**2
        - 40 * u0**3
        - 154 * u0**2 * v0
        - 130 * u0 * v0**2
        - 36 * v0**3
    )
    require(
        psi_corner == F(11471021478, 9595703125),
        "beta Psi corner identity",
    )
    require(psi_corner < F(6, 5), "beta Psi corner upper bound")
    require(
        -2 * F(39, 40) * SIGMA4 * C4 + D4 / 8 * F(6, 5)
        == -F(19, 128),
        "beta analytic curvature reserve",
    )

    # Coarse endpoint substitutions displayed in the supplement.
    coarse_endpoint_data = (
        (BETA_LEFT, F(219, 100), F(
            2882654261236981,
            1387150488515376000,
        )),
        (BETA_RIGHT, F(3), F(
            426510952970594557,
            64309421232000000000,
        )),
    )
    for a, a_two_thirds_lower, displayed_reserve in coarse_endpoint_data:
        rho_zero = 1 - C4 / a
        rho_coarse = (
            1
            - C4 / a
            - F(887, 1000) / (4 * a_two_thirds_lower)
        )
        q = BETA4 / a**2
        coarse_lower = (
            F(39, 40) * (1 - SIGMA4 * C4 / a)
            - K4 / (a - C4) ** 2
            + D4 / (8 * a) * (
                3 * rho_coarse**3 - rho_zero**3 - 3 * q
            )
        )
        require(
            coarse_lower - 1 == displayed_reserve,
            f"d=4 beta displayed endpoint a={a}",
        )
        require(displayed_reserve > 0, "positive beta endpoint reserve")

    endpoint_reserve = F(1, 400)
    left_lower = beta_endpoint_lower(BETA_LEFT)
    right_lower = beta_endpoint_lower(BETA_RIGHT)
    require(
        left_lower > 1 + endpoint_reserve,
        "d=4 beta left endpoint",
    )
    require(
        right_lower > 1 + endpoint_reserve,
        "d=4 beta right endpoint",
    )

    print(
        "PASS beta d=4: activation and envelope hypotheses hold; the "
        "rational-rectangle Psi argument proves strict concavity; endpoints "
        f"> 1+{endpoint_reserve} (tight lower diagnostics "
        f"{decimal_string(left_lower)}, {decimal_string(right_lower)})."
    )


def verify_handoffs() -> None:
    low_end = F(38, 5)
    phase_end = F(26)
    beta_end = F(42)

    require(8 * PHASE_BANDS[0][1] == low_end, "low/phase scale handoff")
    require(8 * PHASE_BANDS[-1][2] == phase_end, "phase/beta scale handoff")
    require(8 * BETA_LEFT == phase_end, "beta left scale handoff")
    require(8 * BETA_RIGHT == beta_end, "beta/tail scale handoff")
    require(low_end < phase_end < beta_end, "ordered d=4 coverage")

    print(
        "PASS coverage: [0,38/5] power trials, [38/5,26] normalized phase, "
        "[26,42] beta, and [42,infinity) scalar tail have exact joins."
    )


def verify() -> None:
    verify_constant_enclosures()
    verify_low_power_trials()
    verify_analytic_phase_bands()
    verify_beta_bridge()
    verify_handoffs()
    print("PASS: complete analytic d=4 reduction audit.")


if __name__ == "__main__":
    verify()
