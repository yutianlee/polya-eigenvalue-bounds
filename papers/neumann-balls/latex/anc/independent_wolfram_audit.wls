#!/usr/bin/env wolframscript
(*
Independent exact audit under Wolfram Language / Mathematica.

This file has two roles:
  1. verify the six rational polynomial signs used by the analytic
     d=3 and d=4 calculus arguments;
  2. independently reconstruct the fixed degree-28 beta Bernstein
     certificate used in the d>=7 beta bridge.

No floating-point value participates in acceptance.
*)

ClearAll["Global`*"];

fail[message_] := (Print["FAIL: ", message]; Exit[1]);
require[condition_, message_] := If[! TrueQ[condition], fail[message]];

q2[t_] := (-1 + (5441/1000) t^3 - (1261/200) t^5
  - (10479/10000) t^6 + (11313/5000) t^7
  + (6059/10000) t^8 + (503/10000) t^9);

q3[t_] := (-1 + (5101/625) t^3 - (132569/10000) t^5
  - (7859/5000) t^6 + (66979/10000) t^7
  + (12741/10000) t^8 + (377/5000) t^9);

q4[t_] := (-1 + (108821/10000) t^3 - (110701/5000) t^5
  - (20957/10000) t^6 + (697/50) t^7
  + (10639/5000) t^8 + (503/5000) t^9);

j2[t_] := ((16/3)
  - (38601/2000) t^2 - 4 t^3
  + (3667906250449/180000000000) t^4
  + (347411/56250) t^5
  - (51128367255387537/8000000000000000) t^6
  - (74854534781/28800000000) t^7
  - (1556907/6400000) t^8);

j3[t_] := (8
  - (243491/6000) t^2 - 6 t^3
  + (5429053583737/90000000000) t^4
  + (40582/3125) t^5
  - (218258535239085969/8000000000000000) t^6
  - (221592562877/28800000000) t^7
  - (29462411/57600000) t^8);

j4[t_] := ((32/3)
  - (609979/9000) t^2 - 8 t^3
  + (11299168916539/90000000000) t^4
  + (203327/9375) t^5
  - (35537115060722709/500000000000000) t^6
  - (76864688017/4800000000) t^7
  - (73807459/86400000) t^8);

lowDimensionalSigns = {
  Resolve[
    ForAll[t, 4189/5000 <= t <= 1013/1000, q2[t] > 0],
    Reals],
  Resolve[
    ForAll[t, 303/400 <= t <= 8379/10000, q3[t] > 0],
    Reals],
  Resolve[
    ForAll[t, 3593/5000 <= t <= 947/1250, q4[t] > 0],
    Reals],
  Resolve[
    ForAll[t, 9687293/10000000 <= t <= 317889/312500, j2[t] < 0],
    Reals],
  Resolve[
    ForAll[t, 2094709/2500000 <= t <= 4843647/5000000, j3[t] < 0],
    Reals],
  Resolve[
    ForAll[t, 6751063/10000000 <= t <= 8378837/10000000, j4[t] < 0],
    Reals]
  };

Print["LOWDIM exact Resolve results: ", lowDimensionalSigns];
require[And @@ lowDimensionalSigns, "low-dimensional polynomial signs"];

Clear[s];
kA = 887/1842;
kC = 880/2081;

rA = 1 - s^3/5 - kA s^2;
rC = 1 - s^3/6 - kC s^2;
xA = (1 - s^2) s/5;
xC = (1 - s^2) s/6;
yA = (1 - s^2) kA;
yC = (1 - s^2) kC;

q = Expand[
  2 rC^2 - rA (4 xC + (22/9) yC) + (xA + (2/3) yA)^2];

z = Expand[
  (1 - 3 s^2) (s/6 + kC)
  + (1/2) (1 - 3 s^2) s^2 (s/6 + kC)^2];

p0 = Expand[
  (1 - (1 - 3 s^2) s/5)
  (2 - 4 s/5 + (s^2 + s^4)/25)];

e4[u_] := 1 - u + u^2/2 - u^3/6 + u^4/24;
v = Expand[3 q e4[z] - p0];
v2 = Expand[D[v, {s, 2}]];
powerCoefficients = CoefficientList[v2, s];

lambda = 2^15 3^12 5^3 307^2 2081^10;
require[
  Exponent[v, s] == 30 && Exponent[v2, s] == 28,
  "fixed beta degrees"];
require[
  Apply[LCM, Denominator /@ powerCoefficients] == lambda,
  "fixed beta common denominator"];

endpoint = 19/50;
bernsteinCoefficients = Table[
  Sum[
    powerCoefficients[[j + 1]] endpoint^j
    Binomial[k, j]/Binomial[28, j],
    {j, 0, k}],
  {k, 0, 28}];

betaScale =
  2^41 3^14 5^57 7 11 13 17 23 307^2 2081^10;
scaledIntegers =
  Expand[betaScale (4 # - 11)] & /@ bernsteinCoefficients;

require[
  And @@ (IntegerQ /@ scaledIntegers) && Min[scaledIntegers] > 0,
  "fixed beta Bernstein positivity"];

digest = Hash[
  StringRiffle[ToString[#, InputForm] & /@ scaledIntegers, ","],
  "SHA256",
  "HexString"];
require[
  digest ==
    "80a9607613facd82a6c14dfb687388de29cec13cb2c1104acdd61b43f19e73b5",
  "fixed beta pinned digest"];

require[
  1/8 - (v /. s -> 0) > 0
  && 99/400 - (v /. s -> endpoint) > 0,
  "fixed beta endpoint reserves"];

Print[
  "PASS: independent Wolfram exact audit of the analytic d=3/d=4 "
  <> "polynomial signs and the fixed beta certificate."];
Exit[0];
