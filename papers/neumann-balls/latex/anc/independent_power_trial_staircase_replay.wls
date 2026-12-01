(* Independent exact Wolfram replay for the power-trial staircase route. *)

ClearAll["Global`*"];

fail[message_String] := (
  Print["FAIL: " <> message];
  Exit[1]
);

assert[condition_, message_String] :=
  If[TrueQ[condition], Null, fail[message]];

(* The radial integrations and Rayleigh quotient. *)
radialNorm = FullSimplify[
  Integrate[
    radialVariable^(2 gamma + dimension - 1),
    {radialVariable, 0, 1},
    Assumptions -> gamma >= 0 && dimension >= 5
  ]
];
radialEnergyFactor = FullSimplify[
  Integrate[
    radialVariable^(2 gamma + dimension - 3),
    {radialVariable, 0, 1},
    Assumptions -> gamma >= 0 && dimension >= 5
  ]
];
assert[
  radialNorm === 1/(2 gamma + dimension),
  "radial norm integral"
];
assert[
  radialEnergyFactor === 1/(2 gamma + dimension - 2),
  "radial energy integral"
];

rayleighQuotient = Together[
  (gamma^2 + angularEigenvalue) radialEnergyFactor/radialNorm
];
expectedQuotient =
  Together[
    (gamma^2 + angularEigenvalue)
      * (2 gamma + dimension)/(2 gamma + dimension - 2)
  ];
assert[
  rayleighQuotient === expectedQuotient,
  "power-trial Rayleigh quotient"
];

stationaryCubic = (
  4 gamma^3
  + (4 dimension - 6) * gamma^2
  + dimension * (dimension - 2) * gamma
  - 2 angularEigenvalue
);
stationaryResidual = Together[
  D[rayleighQuotient, gamma]
  - 2 stationaryCubic/(2 gamma + dimension - 2)^2
];
assert[
  stationaryResidual === 0,
  "stationary derivative identity"
];
assert[
  Reduce[
    dimension >= 5 && gamma >= 0
      && D[stationaryCubic, gamma] <= 0,
    {dimension, gamma}, Reals
  ] === False,
  "uniqueness of the positive stationary root"
];
assert[
  Reduce[
    dimension >= 5 && angularEigenvalue > 0
      && (stationaryCubic /. gamma -> 0) >= 0,
    {dimension, angularEigenvalue}, Reals
  ] === False,
  "stationary cubic starts below zero for a positive angular level"
];
assert[
  Coefficient[stationaryCubic, gamma, 3] === 4,
  "stationary cubic has positive leading coefficient"
];
Print[
  "PASS quotient: radial integrals, Rayleigh identity, stationary cubic, ",
  "and uniqueness of its positive root."
];

(* Use the explicit Airy-scale power s=(L/2)^(1/3). *)
qAtScale[dimensionArgument_, scaleArgument_] := (
  scaleArgument^2 (2 scaleArgument + 1)
    * (2 scaleArgument + dimensionArgument)
    /(2 scaleArgument + dimensionArgument - 2)
);

qBar[scaleArgument_] := 2 scaleArgument^3 + 3 scaleArgument^2;
qBarResidual = Together[
  qBar[scale]
  - qAtScale[dimension, scale]
  - 2 scale^2 (dimension - 3)/(2 scale + dimension - 2)
];
assert[PossibleZeroQ[qBarResidual], "qbar residual identity"];
assert[
  PossibleZeroQ[
    Together[
      (expectedQuotient /. {
        gamma -> scale, angularEigenvalue -> 2 scale^3
      })
      - qAtScale[dimension, scale]
    ]
  ],
  "Airy-scale substitution in the Rayleigh quotient"
];
assert[
  Reduce[
    dimension >= 3 && scale > 0
      && qAtScale[dimension, scale] > qBar[scale],
    {dimension, scale}, Reals
  ] === False,
  "Airy-scale qbar upper bound"
];
Print[
  "PASS Airy-scale trial: Q_d(L) <= L+3(L/2)^(2/3)."
];

(*
  Global monotonicity of

    C_d Atilde_d(m-1) / Q_d(m(m+d-2))^(d/2).

  Midpoint integration for the convex function 1/(m+x), followed by
  log((1+y)/(1-y)) <= 2 y + 2 y^3/(3(1-y^2)), gives the rational upper
  bound below for the logarithmic derivative of Atilde.
*)
atanhResidual = (
  2 atanhVariable
  + 2 atanhVariable^3/(3 (1 - atanhVariable^2))
  - Log[(1 + atanhVariable)/(1 - atanhVariable)]
);
atanhDerivativeResidual = Together[D[atanhResidual, atanhVariable]];
assert[
  Limit[atanhResidual, atanhVariable -> 0, Direction -> "FromAbove"] == 0,
  "atanh envelope base point"
];
assert[
  Reduce[
    0 < atanhVariable < 1 && atanhDerivativeResidual <= 0,
    atanhVariable, Reals
  ] === False,
  "atanh rational envelope"
];
assert[
  Reduce[
    realM >= 1 && integrationVariable >= -1/2
      && D[1/(realM + integrationVariable),
        {integrationVariable, 2}] <= 0,
    {realM, integrationVariable}, Reals
  ] === False,
  "midpoint-integrand convexity"
];

dimensionOffset = dimension - 2;
centralDenominator = 2 realM + dimension - 3;
angularLogDerivativeUpper = (
  2 (dimension - 1)/centralDenominator
  + 2 (dimension - 2)^3/
    (
      3 centralDenominator (2 realM - 1)
        (2 realM + 2 dimension - 5)
    )
);

elasticity = 1/3 (
  2
  + 2 scale/(2 scale + 1)
  + 2 scale/(2 scale + dimension)
  - 2 scale/(2 scale + dimension - 2)
);
quotientLogDerivative = (
  dimension/2
    * (2 realM + dimensionOffset)
    /(realM (realM + dimensionOffset))
    * elasticity
);

monotonicityCounterexample = Reduce[
  dimension >= 5
    && realM >= 1
    && scale > 0
    && 2 scale^3 == realM (realM + dimension - 2)
    && quotientLogDerivative <= angularLogDerivativeUpper,
  {dimension, realM, scale}, Reals
];
assert[
  monotonicityCounterexample === False,
  "global algebraic staircase monotonicity"
];
Print[
  "PASS monotonicity: exact real quantifier elimination proves the ",
  "power-trial staircase ratio is strictly decreasing for d>=5, m>=1."
];

(* Uniform milestone at a=4/5 in every dimension d>=7. *)
staircaseConstant[dimensionArgument_] := (
  2^dimensionArgument Gamma[dimensionArgument/2 + 1]^2
    /Gamma[dimensionArgument]
);
dimensionFactor[dimensionArgument_] := (
  2 staircaseConstant[dimensionArgument]/dimensionArgument^(3/2)
);
assert[
  FullSimplify[
    dimensionFactor[dimension]
      - Sqrt[Pi dimension] Gamma[dimension/2]
        /Gamma[(dimension + 1)/2],
    Assumptions -> dimension > 0,
    TransformationFunctions -> {Automatic, FunctionExpand}
  ] === 0,
  "duplication-form identity for the dimension factor"
];
assert[
  PossibleZeroQ[
    Together[
      staircaseConstant[dimension]
      - dimension^(3/2) dimensionFactor[dimension]/2
    ]
  ],
  "staircase-constant factorization"
];
(*
  Strict log-convexity of Gamma gives
    Gamma[(d+1)/2]^2 < (d/2) Gamma[d/2]^2,
  and the preceding duplication identity therefore gives
    dimensionFactor[d] > Sqrt[2 Pi].
  The implication after cancelling the positive Gamma factor is replayed
  algebraically below.
*)
assert[
  Reduce[
    dimension > 0 && gammaRatio > 0
      && gammaRatio^2 < dimension/2
      && Sqrt[Pi dimension]/gammaRatio <= Sqrt[2 Pi],
    {dimension, gammaRatio}, Reals
  ] === False,
  "log-convexity implication for dimensionFactor > sqrt(2 Pi)"
];
scaleLower[dimensionArgument_] := 63 dimensionArgument/100;
uniformThreshold[dimensionArgument_] := 16 dimensionArgument^3/25;

scaleGapResidual = Together[
  (113 dimension - 100)/50
    * (uniformThreshold[dimension]
      - qAtScale[dimension, scaleLower[dimension]])
  - dimension^3 (7904689 dimension - 54424850)/25000000
];
assert[
  PossibleZeroQ[scaleGapResidual],
  "exact 63d/100 scale-gap identity"
];
assert[
  Reduce[
    dimension >= 7
      && dimension^3 (7904689 dimension - 54424850) <= 0,
    dimension, Reals
  ] === False,
  "uniform lower enclosure for the Airy scale"
];
assert[
  Reduce[
    dimension >= 5 && scale > 0
      && D[qAtScale[dimension, scale], scale] <= 0,
    {dimension, scale}, Reals
  ] === False,
  "monotonicity of Q_d in its Airy scale"
];
assert[
  Reduce[
    dimension >= 5 && scale > 0
      && qAtScale[dimension, scale] <= 2 scale^3,
    {dimension, scale}, Reals
  ] === False,
  "strict inequality Q_d(L)>L"
];

milestoneMu[dimensionArgument_] := (3 dimensionArgument - 1)/2;
assert[
  PossibleZeroQ[
    Together[
      milestoneMu[dimension]
        (milestoneMu[dimension] + dimension - 2)
      - 5 (dimension - 1) (3 dimension - 1)/4
    ]
  ],
  "rho comparison threshold identity"
];
assert[
  Reduce[
    dimension >= 7
      && 2 scaleLower[dimension]^3
        <= 5 (dimension - 1) (3 dimension - 1)/4,
    dimension, Reals
  ] === False,
  "uniform rho lower factor"
];
rho[dimensionArgument_, muArgument_] := (
  (2 muArgument + dimensionArgument - 3)
    /(muArgument + dimensionArgument - 2)
);
assert[
  PossibleZeroQ[
    Together[
      rho[dimension, milestoneMu[dimension]] - 8/5
    ]
  ],
  "rho value at the comparison threshold"
];
assert[
  Reduce[
    dimension >= 5 && muArgument >= 0
      && D[rho[dimension, muArgument], muArgument] <= 0,
    {dimension, muArgument}, Reals
  ] === False,
  "rho monotonicity"
];

logUpper[value_] := value - value^2/2 + value^3/3;
quadraticLogUpper[value_] := value - 451 value^2/1000;
firstLogArgument[dimensionArgument_] := 50/(63 dimensionArgument);
secondLogArgument[dimensionArgument_] := 100/(113 dimensionArgument - 100);
assert[
  Reduce[
    dimension >= 7
      && !(
        0 < firstLogArgument[dimension] <= 147/1000
          && 0 < secondLogArgument[dimension] <= 147/1000
      ),
    dimension, Reals
  ] === False,
  "uniform logarithm radii"
];
logResidualDerivative = Together[
  D[
    logUpper[logVariable] - Log[1 + logVariable],
    logVariable
  ]
];
assert[
  PossibleZeroQ[
    Together[
      logResidualDerivative - logVariable^3/(1 + logVariable)
    ]
  ],
  "cubic logarithm remainder identity"
];
assert[
  PossibleZeroQ[
    Together[
      quadraticLogUpper[logVariable] - logUpper[logVariable]
      - logVariable^2 (147/1000 - logVariable)/3
    ]
  ],
  "451/1000 quadratic logarithm envelope identity"
];

uniformLogExponent[dimensionArgument_] := (
  dimensionArgument/2 * (
    quadraticLogUpper[firstLogArgument[dimensionArgument]]
    + quadraticLogUpper[secondLogArgument[dimensionArgument]]
  )
);
shiftedLogPolynomial[kArgument_] := (
  10842237 kArgument^3
  + 134569552 kArgument^2
  + 395079889 kArgument
  + 3288466
);
logGapResidual = Together[
  17/20 - uniformLogExponent[dimension]
  - shiftedLogPolynomial[dimension - 7]/(
    79380 dimension (113 dimension - 100)^2
  )
];
assert[
  PossibleZeroQ[logGapResidual],
  "shifted positive-cubic logarithm-gap identity"
];
assert[
  Reduce[
    shiftedVariable >= 0
      && shiftedLogPolynomial[shiftedVariable] <= 0,
    shiftedVariable, Reals
  ] === False,
  "uniform logarithmic penalty"
];

exponentialArgument = 17/20;
exponentialUpper = (
  1
  + exponentialArgument
  + exponentialArgument^2/2
  + (exponentialArgument^3/6)/(1 - exponentialArgument/4)
);
assert[
  exponentialUpper < 50/21,
  "geometric exponential-tail comparison"
];
assert[
  (25/16) (8/5) (21/50) == 21/20,
  "uniform milestone factor arithmetic"
];
assert[
  2 (333/106) > (5/2)^2,
  "prefactor input sqrt(2 pi)>5/2"
];
Print[
  "PASS d>=7 milestone: s>63d/100; the 451/1000 log envelope ",
  "has the displayed positive shifted cubic; K/sqrt(L)>25/16, rho>8/5, ",
  "(L/Q)^(d/2)>21/50, and the product is 21/20>1."
];

(* Two exact seed dimensions, at the unchanged manuscript handoffs. *)
seedRows = {
  {
    5, 41/50, 1681/20,
    3097/1000, 31/10,
    26342/10000, 171/164
  },
  {
    6, 4/5, 3456/25,
    3729/1000, 15/4,
    26127/10000, 171/160
  }
};

Do[
  Module[
    {seedDimension, seedA, seedQ, scaleMinus, scalePlus,
     dimensionFactorLower, seedTarget, penaltyCondition,
     productLower},
    {
      seedDimension, seedA, seedQ,
      scaleMinus, scalePlus,
      dimensionFactorLower, seedTarget
    } = seedRow;
    assert[
      qAtScale[seedDimension, scaleMinus]
        < seedQ
        < qAtScale[seedDimension, scalePlus],
      "seed Airy-scale box d=" <> ToString[seedDimension]
    ];
    assert[
      seedQ/(2 scalePlus^3) > 13/10 > (57/50)^2,
      "seed square-root factor d=" <> ToString[seedDimension]
    ];
    assert[
      If[
        seedDimension == 5,
        dimensionFactor[5] == 3 Sqrt[5] Pi/8
          && 3 Sqrt[5] (333/106)/8 > dimensionFactorLower,
        dimensionFactor[6] == 16 Sqrt[6]/15
          && dimensionFactor[6] > dimensionFactorLower
      ],
      "seed dimension factor d=" <> ToString[seedDimension]
    ];
    assert[
      2 scaleMinus^3
        > seedDimension (2 seedDimension - 2),
      "seed rho factor d=" <> ToString[seedDimension]
    ];
    penaltyCondition = If[
      seedDimension == 5,
      (2 scaleMinus^3/seedQ)^5 > (2/5)^2,
      (2 scaleMinus^3/seedQ)^3 > 2/5
    ];
    assert[
      penaltyCondition,
      "seed exponential penalty d=" <> ToString[seedDimension]
    ];
    productLower = (
      dimensionFactorLower/(2 seedA)
        * (57/50) * (3/2) * (2/5)
    );
    assert[
      productLower > seedTarget,
      "seed milestone product d=" <> ToString[seedDimension]
    ];
    Print[
      "PASS seed d=", seedDimension,
      ": s in (", scaleMinus, ",", scalePlus,
      "), milestone product > ", seedTarget,
      " (exact lower product ", productLower, ")."
    ];
  ],
  {seedRow, seedRows}
];
assert[
  (26342/10000)/(2 (41/50))
    (57/50) (3/2) (2/5) == 2252241/2050000,
  "displayed d=5 seed product"
];
assert[
  (26127/10000)/(2 (4/5))
    (57/50) (3/2) (2/5) == 4467717/4000000,
  "displayed d=6 seed product"
];

(* Strict-wall and terminal ownership checks used by the theorem. *)
assert[
  Reduce[
    dimension >= 5 && angularEigenvalue > 0 && gamma >= 0
      && expectedQuotient <= 0,
    {dimension, angularEigenvalue, gamma}, Reals
  ] === False,
  "positive trial quotient"
];
assert[
  Reduce[
    integerFloor <= realMu < integerFloor + 1
      && integerFloor <= realMu - 1,
    {realMu, integerFloor}, Reals
  ] === False,
  "terminal Gamma-continuation ordering"
];
Print[
  "PASS ownership: strict Rayleigh walls include equality, and ",
  "M=floor(mu)>mu-1 gives the terminal comparison."
];

Print["PASS: independent power-trial staircase Wolfram replay."];
Exit[0];
