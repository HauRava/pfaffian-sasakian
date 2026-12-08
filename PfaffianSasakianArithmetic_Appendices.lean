import Std

/-!
Arithmetic certificate for Hau Rava's 25-page Pfaffian–Sasakian revision.
Lean 4.19.0, core/Std only. No Mathlib dependency.
Run: lean PfaffianSasakianArithmetic_Appendices.lean
Includes the arithmetic tables of Appendices A, B.1, and B.2.
The matrices and intersection data are inputs transcribed from the paper:
this file does not formalize the topology that identifies those inputs.
-/

namespace PfaffianSasakian

set_option maxRecDepth 8192
set_option maxHeartbeats 0

abbrev Mat := List (List Int)

def dot (v w : List Int) : Int := (List.zipWith (· * ·) v w).sum

def mul (a b : Mat) : Mat :=
  a.map fun row =>
    (List.range 5).map fun j => dot row (b.map fun col => col.getD j 0)

def id5 : Mat :=
  [[1,0,0,0,0],[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]]

-- Equation (3.1), multiplication by 3A+B in middle degree.
def gysin : Mat :=
  [[3,0,0,0,0],[1,3,0,0,0],[0,1,3,0,0],[0,0,1,3,0],[0,0,0,1,3]]

def leftChange : Mat :=
  [[0,1,-3,9,-27],[0,0,1,-3,9],[0,0,0,1,-3],[0,0,0,0,1],[1,-3,9,-27,81]]

def leftInverse : Mat :=
  [[3,0,0,0,1],[1,3,0,0,0],[0,1,3,0,0],[0,0,1,3,0],[0,0,0,1,0]]

def rightChange : Mat :=
  [[1,0,0,0,81],[0,1,0,0,-27],[0,0,1,0,9],[0,0,0,1,-3],[0,0,0,0,1]]

def rightInverse : Mat :=
  [[1,0,0,0,-81],[0,1,0,0,27],[0,0,1,0,-9],[0,0,0,1,3],[0,0,0,0,1]]

def smith : Mat :=
  [[1,0,0,0,0],[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,243]]

theorem smithCertificate :
    mul leftChange leftInverse = id5 ∧ mul leftInverse leftChange = id5 ∧
    mul rightChange rightInverse = id5 ∧ mul rightInverse rightChange = id5 ∧
    mul (mul leftChange gysin) rightChange = smith := by decide

theorem markedGenerator :
    leftChange.map (fun row => dot row [1,0,0,0,0]) = [0,0,0,0,1] := by decide

-- betaNum represents 243(3A+B)^{-1}A^5 in the chosen basis.
def betaNum : List Int := [81,-27,9,-3,1]
def intersections : List Int := [1,2,4,3,1]

theorem linkingCertificate :
    gysin.map (fun row => dot row betaNum) = [243,0,0,0,0] ∧
    dot betaNum intersections = 55 := by decide

theorem quadraticAndSecondary :
    (2 * 149 : Nat) % 243 = 55 ∧ (55 * 122 : Nat) % 243 = 149 ∧
    Nat.gcd 51 243 = 3 ∧ (51 * 55 : Nat) % 243 = 3 * 44 := by decide

-- Exact residue counts for S = sum over j mod 243 of z^(149*j^2 mod 243).
-- In Z[z]/(z^162+z^81+1) subtracting the high coefficient from each
-- low coefficient gives the normal form after grouping by residues mod 81.
def countResidue (e : Nat) : Int :=
  Int.ofNat (((List.range 243).filter fun j => (149*j*j) % 243 == e).length)

def reducedGauss : List (Int × Int) :=
  (List.range 81).map fun k =>
    (countResidue k - countResidue (k+162),
     countResidue (k+81) - countResidue (k+162))

-- (-9,-18) is the reduction of 9 + 18*z^162. Thus evaluation at
-- z = exp(2*pi*i/243) gives S = 9(1+2*exp(4*pi*i/3)), i.e. normalized -i.
-- The root-of-unity interpretation is explained here, not formalized in Lean.
theorem gaussResidueCertificate :
    reducedGauss = (-9,-18) :: List.replicate 80 (0,0) := by decide

-- Section 8: use denominator 1260 to integrate
-- W(u) = 625*u^4 - 50*u^6 + u^8 from 0 to 3 and integrate (3-u)*W(u).
def volumeMoment0 : Int := 1260*125*3^5 - 180*50*3^7 + 140*3^9
def volumeMoment1 : Int :=
  3*volumeMoment0 - (210*625*3^6 - 315*25*3^8 + 126*3^10)

theorem barycenterCertificate :
    volumeMoment0 = 180*118584 ∧ volumeMoment1 = 9*1397979 ∧
    9760*volumeMoment1 = 5753*volumeMoment0 ∧
    0 < volumeMoment1 ∧ volumeMoment1 < volumeMoment0 := by decide

-- Section 7: independently evaluate the full Weyl product at the ten
-- nonnegative m used in the paper's degree-nine interpolation certificate.
def weylNumerator (m b : Nat) : Nat :=
  let w := [4*m-b, 4*m-b, m+b, m+b, 0]
  ((List.range 5).map fun i =>
    ((List.range (4-i)).map fun t =>
      let j := i+t+1
      w.getD i 0 - w.getD j 0 + (j-i)).foldl (· * ·) 1).foldl (· * ·) 1

def weylSum (m : Nat) : Nat :=
  ((List.range (3*m/2+1)).map fun b => weylNumerator m b / 288).sum

def spinNumerator (k : Nat) : Nat :=
  k*(9*k^2-1)*(9*k^2-4)*(305*k^4+15*k^2+16)

theorem indexCertificate :
    ((List.range 10).map fun m => 13440 * weylSum m) =
      ((List.range 10).map fun m => spinNumerator (m+1)) ∧
    weylSum 0 = 1 ∧ weylSum 1 = 826 := by decide

#print axioms smithCertificate
#print axioms markedGenerator
#print axioms linkingCertificate
#print axioms quadraticAndSecondary
#print axioms gaussResidueCertificate
#print axioms barycenterCertificate
#print axioms indexCertificate

/-! Appendix A. Compute the matrices from B^5 = 0 and the projective
bundle relation, then evaluate each signed minor by Laplace expansion. -/

def basisB (j : Nat) : List Nat :=
  (List.range (min j 4 + 1)).filter (fun b => j - 5 ≤ b)

def projectiveCoeff : Nat → Nat → Nat → Nat → Int
  | 0, _, _, _ => 0
  | fuel + 1, a, b, row =>
      if 5 ≤ b then 0
      else if a ≤ 5 then (if b = row then 1 else 0)
      else
        3 * projectiveCoeff fuel (a-1) (b+1) row
        - 5 * projectiveCoeff fuel (a-2) (b+2) row
        + 5 * projectiveCoeff fuel (a-3) (b+3) row

def computedGysin (j : Nat) : Mat :=
  (basisB (j+1)).map fun row =>
    (basisB j).map fun b =>
      3 * projectiveCoeff 10 (j-b+1) b row +
      projectiveCoeff 10 (j-b) (b+1) row

def m5 : Mat := [[10,3,0,0,0],[-15,1,3,0,0],[15,0,1,3,0],[0,0,0,1,3]]
def m6 : Mat := [[10,3,0,0],[-15,1,3,0],[15,0,1,3]]
def m7 : Mat := [[10,3,0],[-15,1,3]]
def m8 : Mat := [[10,3]]

def lowExpected (j : Nat) : Mat :=
  (List.range (j+2)).map fun r =>
    (List.range (j+1)).map fun c => if r = c then 3 else if r = c+1 then 1 else 0

theorem appendixAMatrices :
    (List.range 4).map computedGysin = (List.range 4).map lowExpected ∧
    computedGysin 4 = gysin ∧
    (List.range 4).map (fun j => computedGysin (j+5)) = [m5,m6,m7,m8] ∧
    basisB 9 = [4] ∧ basisB 10 = [] ∧ computedGysin 9 = [] := by decide

def deleteAt {α : Type} (col : Nat) (row : List α) : List α :=
  row.take col ++ row.drop (col+1)

def signAt (i : Nat) : Int := if i % 2 = 0 then 1 else -1

def det : Nat → Mat → Int
  | 0, _ => 1
  | _+1, [] => 0
  | n+1, row :: tail =>
      ((List.range (n+1)).map fun i =>
        signAt i * row.getD i 0 * det n (tail.map (deleteAt i))).sum

def signedMaximalMinors (n : Nat) (m : Mat) : List Int :=
  (List.range (n+1)).map fun i => signAt i * det n (m.map (deleteAt i))

theorem appendixASignedMaximalMinors :
    signedMaximalMinors 4 m5 = [81,-270,495,-570,190] ∧
    signedMaximalMinors 3 m6 = [27,-90,165,-190] ∧
    signedMaximalMinors 2 m7 = [9,-30,55] ∧
    signedMaximalMinors 1 m8 = [3,-10] := by decide

def lowerMinor (j s : Nat) : Int :=
  det s ((((computedGysin j).drop 1).take s).map fun row => row.take s)

theorem appendixACoprimeAndLowMinors :
    (List.range 5).map (fun j =>
      (List.range (min (j+1) 4)).map (fun i => lowerMinor j (i+1))) =
      [[1],[1,1],[1,1,1],[1,1,1,1],[1,1,1,1]] ∧
    [Nat.gcd 81 190, Nat.gcd 27 190, Nat.gcd 9 55, Nat.gcd 3 10] =
      [1,1,1,1] := by decide

/-! Appendix B.1. Exact normalized fractions implemented with integer
arithmetic; all denominators used below are positive by construction. -/
structure Frac where
  num : Int
  den : Nat
  deriving DecidableEq

def fq (a : Int) (b : Nat := 1) : Frac :=
  let g := Nat.gcd a.natAbs b
  ⟨a / Int.ofNat g, b / g⟩

def fadd (a b : Frac) : Frac :=
  fq (a.num * Int.ofNat b.den + b.num * Int.ofNat a.den) (a.den*b.den)

def fmul (a b : Frac) : Frac := fq (a.num*b.num) (a.den*b.den)
def fdivNat (a : Frac) (b : Nat) : Frac := fq a.num (a.den*b)
def fsum (as : List Frac) : Frac := as.foldl fadd (fq 0)

def factorial (n : Nat) : Nat :=
  (List.range n).foldl (fun u k => u*(k+1)) 1

def choose (n k : Nat) : Nat :=
  if k ≤ n then factorial n / (factorial k * factorial (n-k)) else 0

-- B_0=1 and sum_{k=0}^m binom(m+1,k) B_k = 0 for m>0.
def bernoulliThrough (n : Nat) : List Frac :=
  (List.range n).foldl (fun bs j =>
    let m := j+1
    let total := fsum ((List.range m).map fun k =>
      fmul (fq (Int.ofNat (choose (m+1) k))) (bs.getD k (fq 0)))
    bs ++ [fdivNat (fmul (fq (-1)) total) (m+1)]) [fq 1]

def logA (r : Nat) : Frac :=
  let m := 2*r
  let b := (bernoulliThrough m).getD m (fq 0)
  fdivNat (fmul (fq (-1)) b) (m * factorial m)

theorem appendixBBernoulliLog :
    (bernoulliThrough 8) =
      [fq 1, fq (-1) 2, fq 1 6, fq 0, fq (-1) 30, fq 0, fq 1 42, fq 0, fq (-1) 30] ∧
    (List.range 4).map (fun i => logA (i+1)) =
      [fq (-1) 24, fq 1 2880, fq (-1) 181440, fq 1 9676800] := by decide

-- Coefficient of A^(p-b)B^b in 5B^p+10A^p-5(A+B)^p+(A+2B)^p.
def powerSumCoeff (p b : Nat) : Int :=
  (if p = b then 5 else 0) + (if b = 0 then 10 else 0) +
  Int.ofNat (choose p b) * ((2 : Int)^b - 5)

def ahatRows : List (List Frac) :=
  (List.range 4).foldl (fun rows i =>
    let j := i+1
    rows ++ [(List.range (min (2*j) 4 + 1)).map fun b =>
      let z := fsum ((List.range j).map fun r0 =>
        let r := r0+1
        let prev := rows.getD (j-r) []
        let conv := fsum ((List.range (b+1)).map fun t =>
          fmul (fq (powerSumCoeff (2*r) t)) (prev.getD (b-t) (fq 0)))
        fmul (fmul (fq (Int.ofNat r)) (logA r)) conv)
      fdivNat z j]) [[fq 1]]

theorem appendixBAhatTable :
    ahatRows =
    [[fq 1],
     [fq (-1) 4, fq 1 4, fq (-1) 6],
     [fq 1 30, fq (-1) 15, fq 17 240, fq (-3) 80, fq 7 360],
     [fq (-191) 60480, fq 191 20160, fq (-167) 12096, fq 143 12096, fq (-29) 3024],
     [fq 289 1209600, fq (-289) 302400, fq 917 518400, fq (-113) 57600, fq 751 362880]] := by decide

def characteristicIndexCoeff (j : Nat) : Frac :=
  let n := 9-2*j
  let row := ahatRows.getD j []
  fdivNat (fsum ((List.range (min (2*j) 4+1)).map fun b =>
    let integral := ((List.range (min n (4-b)+1)).map fun t =>
      Int.ofNat (choose n t * 3^(n-t)) * intersections.getD (b+t) 0).sum
    fmul (row.getD b (fq 0)) (fq integral))) (factorial n)

theorem appendixBIndexCoefficients :
    (List.range 5).map characteristicIndexCoeff =
    [fq 1647 896, fq (-417) 448, fq 263 1920, fq (-11) 224, fq 1 210] := by decide

theorem appendixBWeylTable :
    (List.range 10).map weylSum =
    [1,826,34177,466752,3517878,18265004,73412504,244767380,707700630,1828875256] := by decide

#print axioms appendixAMatrices
#print axioms appendixASignedMaximalMinors
#print axioms appendixACoprimeAndLowMinors
#print axioms appendixBBernoulliLog
#print axioms appendixBAhatTable
#print axioms appendixBIndexCoefficients
#print axioms appendixBWeylTable

end PfaffianSasakian
