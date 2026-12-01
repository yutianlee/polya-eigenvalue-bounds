"""Exact audit of the analytic complete-square proof for the beta polynomial.

This checker audits the short analytic complete-square proof that

    V''(s) > 0,             0 <= s <= 19/50,

by completing a square and bounding the elementary factors on four rational
subintervals.  It also checks the two hand-sized endpoint estimates used by
the chord argument.

Every acceptance decision uses exact SymPy rational arithmetic.  Decimal
output, if added later, must remain diagnostic only.
"""

import sympy as sp


if not __debug__:
    raise SystemExit("Refusing optimized Python: exact assertions must remain enabled.")


R = sp.Rational
s = sp.symbols("s")
z = sp.symbols("z")


def require(condition: bool, message: str) -> None:
    if not condition:
        raise AssertionError(message)


def positive(value: sp.Expr, message: str) -> None:
    require(bool(sp.factor(value) > 0), message)


def negative(value: sp.Expr, message: str) -> None:
    require(bool(sp.factor(value) < 0), message)


kappa_A = R(887, 1842)
kappa_C = R(880, 2081)

rho_A = 1 - s**3 / 5 - kappa_A * s**2
rho_C = 1 - s**3 / 6 - kappa_C * s**2
X_A = (1 - s**2) * s / 5
X_C = (1 - s**2) * s / 6
Y_A = (1 - s**2) * kappa_A
Y_C = (1 - s**2) * kappa_C

Q = sp.expand(
    2 * rho_C**2
    - rho_A * (4 * X_C + R(22, 9) * Y_C)
    + (X_A + R(2, 3) * Y_A) ** 2
)
Z = sp.expand(
    (1 - 3 * s**2) * (s / 6 + kappa_C)
    + R(1, 2) * (1 - 3 * s**2) * s**2 * (s / 6 + kappa_C) ** 2
)
P0 = sp.expand(
    (1 - (1 - 3 * s**2) * s / 5)
    * (2 - 4 * s / 5 + (s**2 + s**4) / 25)
)

E4_z = 1 - z + z**2 / 2 - z**3 / 6 + z**4 / 24
U_z = 1 - z + z**2 / 2 - z**3 / 6
R_z = 1 - z + z**2 / 2

E4 = sp.expand(E4_z.subs(z, Z))
U = sp.expand(U_z.subs(z, Z))
R2 = sp.expand(R_z.subs(z, Z))
V = sp.expand(3 * Q * E4 - P0)

Q1 = sp.diff(Q, s)
Q2 = sp.diff(Q, s, 2)
Q3 = sp.diff(Q, s, 3)
Z1 = sp.diff(Z, s)
Z2 = sp.diff(Z, s, 2)
Z3 = sp.diff(Z, s, 3)
P2 = sp.diff(P0, s, 2)
P3 = sp.diff(P0, s, 3)
V2 = sp.diff(V, s, 2)

S_MAX = R(19, 50)


def verify_structural_signs() -> dict[str, sp.Expr]:
    """Audit the derivative signs that make every interval bound endpoint-only."""

    # The exact Q' expansion used in the manuscript.
    expected_Q1 = (
        -R(7436, 13815)
        - R(259077005522, 397167642225) * s
        + R(23368101, 28749015) * s**2
        + R(53792176118548, 826505863470225) * s**3
        - R(16881305, 28749015) * s**4
        - R(17, 75) * s**5
    )
    require(sp.expand(Q1 - expected_Q1) == 0, "Q' expansion mismatch")

    linear_size = R(259077005522, 397167642225)
    quadratic_size = R(23368101, 28749015)
    cubic_size = R(53792176118548, 826505863470225)
    quartic_size = R(16881305, 28749015)

    # Q'<-53/100+(82/100)s^2+(7/100)s^3<0.
    positive(R(7436, 13815) - R(53, 100), "Q' constant comparison failed")
    positive(R(82, 100) - quadratic_size, "Q' quadratic comparison failed")
    positive(R(7, 100) - cubic_size, "Q' cubic comparison failed")
    q1_majorant_at_right = (
        -R(53, 100)
        + R(82, 100) * S_MAX**2
        + R(7, 100) * S_MAX**3
    )
    negative(q1_majorant_at_right, "Q'<0 majorant failed")

    # Q''<0.  Drop its negative cubic and quartic terms.
    positive(linear_size - R(13, 20), "Q'' linear lower bound failed")
    positive(R(813, 1000) - quadratic_size, "Q'' quadratic upper bound failed")
    positive(R(66, 1000) - cubic_size, "Q'' cubic upper bound failed")
    q2_majorant_at_right = (
        -R(13, 20)
        + 2 * R(813, 1000) * S_MAX
        + 3 * R(66, 1000) * S_MAX**2
    )
    require(
        q2_majorant_at_right == -R(4411, 1250000),
        "unexpected Q'' majorant",
    )
    negative(q2_majorant_at_right, "Q''<0 majorant failed")

    # Q'''>0.  Keep the positive constant term, discard the positive
    # linear term, and enlarge the two negative terms.
    positive(quadratic_size - R(4, 5), "Q''' constant lower bound failed")
    positive(R(3, 5) - quartic_size, "Q''' quadratic loss bound failed")
    q3_minorant_at_right = (
        R(8, 5)
        - R(36, 5) * S_MAX**2
        - R(68, 15) * S_MAX**3
    )
    require(
        q3_minorant_at_right == R(146047, 468750),
        "unexpected Q''' minorant",
    )
    positive(q3_minorant_at_right, "Q'''>0 minorant failed")

    # Z'' and Z''' have only strictly negative coefficients.
    expected_Z2 = (
        -R(5, 4) * s**4
        - R(8800, 2081) * s**3
        - R(79304639, 25983366) * s**2
        - R(5363, 2081) * s
        - R(10213280, 4330561)
    )
    expected_Z3 = (
        -5 * s**3
        - R(26400, 2081) * s**2
        - R(79304639, 12991683) * s
        - R(5363, 2081)
    )
    require(sp.expand(Z2 - expected_Z2) == 0, "Z'' expansion mismatch")
    require(sp.expand(Z3 - expected_Z3) == 0, "Z''' expansion mismatch")
    require(
        all(coefficient < 0 for coefficient in sp.Poly(Z2, s).all_coeffs()),
        "Z'' coefficient sign failed",
    )
    require(
        all(coefficient < 0 for coefficient in sp.Poly(Z3, s).all_coeffs()),
        "Z''' coefficient sign failed",
    )

    # P0'''>0 after the two positive terms are discarded.
    expected_P3 = (
        R(126, 25) * s**4
        + R(24, 25) * s**2
        - R(264, 25) * s
        + R(894, 125)
    )
    require(sp.expand(P3 - expected_P3) == 0, "P0''' expansion mismatch")
    p3_minorant_at_right = R(894, 125) - R(264, 25) * S_MAX
    require(
        p3_minorant_at_right == R(1962, 625),
        "unexpected P0''' minorant",
    )
    positive(p3_minorant_at_right, "P0'''>0 minorant failed")

    return {
        "Q1_majorant": q1_majorant_at_right,
        "Q2_majorant": q2_majorant_at_right,
        "Q3_minorant": q3_minorant_at_right,
        "P3_minorant": p3_minorant_at_right,
    }


def verify_Z_boxes() -> list[tuple[sp.Rational, sp.Rational]]:
    """Prove the four rational enclosures for Z(s)."""

    z_polynomial = sp.Poly(Z, s)
    require(z_polynomial.degree() == 6, "unexpected degree for Z")
    coefficient_s2 = -z_polynomial.coeff_monomial(s**2)
    require(
        coefficient_s2 == R(5106640, 4330561),
        "unexpected quadratic coefficient in Z",
    )
    require(
        all(
            z_polynomial.coeff_monomial(s**power) < 0
            for power in range(2, 7)
        ),
        "the degree >=2 coefficients of Z must all be negative",
    )

    # Z <= kappa_C+s/6-c*s^2 <= kappa_C+1/(144c) < 429/1000.
    global_upper = kappa_C + 1 / (144 * coefficient_s2)
    require(
        R(429, 1000) - global_upper
        == R(9078956071, 38256904224000),
        "unexpected global Z upper reserve",
    )
    positive(R(429, 1000) - global_upper, "global Z upper bound failed")

    intervals = [
        (R(0), R(1, 10), R(21, 50), R(429, 1000)),
        (R(1, 10), R(1, 5), R(2, 5), R(429, 1000)),
        (R(1, 5), R(3, 10), R(7, 20), R(41, 100)),
        (R(3, 10), R(19, 50), R(7, 25), R(353, 1000)),
    ]

    boxes: list[tuple[sp.Rational, sp.Rational]] = []
    for index, (left, right, lower, upper) in enumerate(intervals):
        # Z is concave, so its minimum on the interval is at an endpoint.
        positive(Z.subs(s, left) - lower, f"Z lower bound failed at I{index} left")
        positive(Z.subs(s, right) - lower, f"Z lower bound failed at I{index} right")

        if index < 2:
            positive(upper - global_upper, f"Z global upper failed on I{index}")
        else:
            # Z'(left)<0 and Z''<0 imply Z decreases on I2 and I3.
            negative(Z1.subs(s, left), f"Z decrease failed on I{index}")
            positive(upper - Z.subs(s, left), f"Z upper bound failed on I{index}")

        boxes.append((lower, upper))

    return boxes


# Each row consists of
# (left, right, Q_min, A_max, B_max, E_max,
#  U_min, U_max, R_min, C_min, P0''_max, expected_final_margin).
ROWS = [
    (
        R(0),
        R(1, 10),
        R(1),
        R(3, 5),
        R(2, 3),
        R(2, 3),
        R(649, 1000),
        R(2, 3),
        R(13, 20),
        R(23, 10),
        R(11, 10),
        R(509459, 390000),
    ),
    (
        R(1, 10),
        R(1, 5),
        R(19, 20),
        R(16, 25),
        R(1, 2),
        R(17, 25),
        R(649, 1000),
        R(67, 100),
        R(33, 50),
        R(13, 5),
        R(163, 100),
        R(26738037, 20900000),
    ),
    (
        R(1, 5),
        R(3, 10),
        R(22, 25),
        R(67, 100),
        R(7, 20),
        R(71, 100),
        R(33, 50),
        R(71, 100),
        R(67, 100),
        R(3),
        R(21, 10),
        R(216531, 176000),
    ),
    (
        R(3, 10),
        R(19, 50),
        R(83, 100),
        R(17, 25),
        R(23, 100),
        R(19, 25),
        R(7, 10),
        R(19, 25),
        R(7, 10),
        R(7, 2),
        R(12, 5),
        R(52203369, 29050000),
    ),
]


def verify_complete_square_and_rows(
    z_boxes: list[tuple[sp.Rational, sp.Rational]],
) -> list[sp.Expr]:
    """Audit the identity, every factor bound, and the four final margins."""

    A = -Q1
    B = -Q2
    C = -Z2
    p = Z1

    decomposed = sp.expand(
        -3 * B * E4
        + 6 * A * U * p
        + 3 * Q * R2 * p**2
        + 3 * Q * U * C
        - P2
    )
    require(sp.expand(V2 - decomposed) == 0, "V'' decomposition mismatch")

    square_identity = sp.factor(
        3 * Q * R2 * p**2
        + 6 * A * U * p
        - (
            3 * Q * R2 * (p + A * U / (Q * R2)) ** 2
            - 3 * A**2 * U**2 / (Q * R2)
        )
    )
    require(square_identity == 0, "complete-square identity mismatch")

    margins: list[sp.Expr] = []
    for index, (row, z_box) in enumerate(zip(ROWS, z_boxes, strict=True)):
        (
            left,
            right,
            q_min,
            a_max,
            b_max,
            e_max,
            u_min,
            u_max,
            r_min,
            c_min,
            p2_max,
            expected_margin,
        ) = row
        z_lower, z_upper = z_box

        # Q decreases; A=-Q' increases; B=-Q'' decreases;
        # C=-Z'' increases; and P0'' increases.
        positive(Q.subs(s, right) - q_min, f"Q lower bound failed on I{index}")
        positive(a_max + Q1.subs(s, right), f"A upper bound failed on I{index}")
        positive(b_max + Q2.subs(s, left), f"B upper bound failed on I{index}")
        positive(-Z2.subs(s, left) - c_min, f"C lower bound failed on I{index}")
        positive(p2_max - P2.subs(s, right), f"P0'' upper failed on I{index}")

        # E4, U=-E4', and R=E4'' all decrease on 0<z<1.
        require(0 < z_lower < z_upper < 1, f"invalid Z box on I{index}")
        positive(e_max - E4_z.subs(z, z_lower), f"E upper failed on I{index}")
        positive(U_z.subs(z, z_upper) - u_min, f"U lower failed on I{index}")
        positive(u_max - U_z.subs(z, z_lower), f"U upper failed on I{index}")
        positive(R_z.subs(z, z_upper) - r_min, f"R lower failed on I{index}")

        # Lower bound after completing the square:
        #
        # V'' >= -3BE + 3QUC - 3A^2U^2/(QR) - P0''.
        margin = sp.factor(
            -3 * b_max * e_max
            + 3 * q_min * u_min * c_min
            - 3 * a_max**2 * u_max**2 / (q_min * r_min)
            - p2_max
        )
        require(margin == expected_margin, f"unexpected final margin on I{index}")
        positive(margin, f"complete-square lower bound failed on I{index}")
        positive(margin - 1, f"complete-square margin is not greater than one on I{index}")
        margins.append(margin)

    return margins


def verify_endpoint_chord_bounds() -> dict[str, sp.Expr]:
    """Audit the hand-sized bounds at s=0 and s=19/50."""

    left = R(0)
    right = R(19, 50)

    left_q_reserve = sp.factor(R(107, 100) - Q.subs(s, left))
    left_z_reserve = sp.factor(Z.subs(s, left) - R(21, 50))
    require(
        left_q_reserve == R(1004318023, 1588670568900),
        "unexpected left Q reserve",
    )
    require(
        left_z_reserve == R(299, 104050),
        "unexpected left Z reserve",
    )
    require(P0.subs(s, left) == 2, "P0(0) mismatch")
    positive(left_q_reserve, "left Q bound failed")
    positive(left_z_reserve, "left Z bound failed")

    left_upper = (
        3 * R(107, 100) * E4_z.subs(z, R(21, 50)) - 2
    )
    left_margin = sp.factor(R(1, 8) - left_upper)
    require(
        left_margin == R(77765933, 5000000000),
        "unexpected left endpoint margin",
    )
    positive(left_margin, "V(0)<1/8 failed")

    right_q_reserve = sp.factor(R(8319, 10000) - Q.subs(s, right))
    right_z_reserve = sp.factor(Z.subs(s, right) - R(713, 2500))
    right_p_reserve = sp.factor(P0.subs(s, right) - R(1629, 1000))
    require(
        right_q_reserve
        == R(11303640796976981653, 2869812025938281250000000),
        "unexpected right Q reserve",
    )
    require(
        right_z_reserve
        == R(273670276198777, 4871881125000000000),
        "unexpected right Z reserve",
    )
    require(
        right_p_reserve == R(26080235217, 97656250000000),
        "unexpected right P0 reserve",
    )
    positive(right_q_reserve, "right Q bound failed")
    positive(right_z_reserve, "right Z bound failed")
    positive(right_p_reserve, "right P0 bound failed")

    right_upper = (
        3 * R(8319, 10000) * E4_z.subs(z, R(713, 2500))
        - R(1629, 1000)
    )
    right_margin = sp.factor(R(99, 400) - right_upper)
    require(
        right_margin
        == R(112180099330641, 3125000000000000000),
        "unexpected right endpoint margin",
    )
    positive(right_margin, "V(19/50)<99/400 failed")

    # Direct reconstruction is an independent final consistency check.
    positive(R(1, 8) - V.subs(s, left), "direct V(0) check failed")
    positive(R(99, 400) - V.subs(s, right), "direct V(19/50) check failed")

    return {
        "left": left_margin,
        "right": right_margin,
    }


def verify() -> None:
    structural = verify_structural_signs()
    z_boxes = verify_Z_boxes()
    margins = verify_complete_square_and_rows(z_boxes)
    endpoints = verify_endpoint_chord_bounds()

    print(
        "PASS analytic C7 audit: complete-square curvature and endpoint chord "
        "bounds are exact"
    )
    print(
        "structural_reserves "
        f"Q1={-structural['Q1_majorant']} "
        f"Q2={-structural['Q2_majorant']} "
        f"Q3={structural['Q3_minorant']} "
        f"P3={structural['P3_minorant']}"
    )
    print("curvature_margins " + " ".join(str(value) for value in margins))
    print(f"endpoint_margins left={endpoints['left']} right={endpoints['right']}")


if __name__ == "__main__":
    verify()
