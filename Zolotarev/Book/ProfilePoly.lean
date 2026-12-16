module
public import Zolotarev.Book.Quartic
public import Zolotarev.ExactInterval
public import Zolotarev.ExactIntegral
@[expose] public section

/-! Compare the squares after integration. The same coefficient test
will be applied to the three profiles and to the finitely many powers. -/

namespace Zolotarev.Book
open Exact Exact.Frac Set

def polyBend : Bi := S^2*(1-polyRatio 2 5*S)
def polyHigh : Bi :=
  let v := S*polyRatio 50 157
  polyRatio 2 1*S*(v+polyRatio 3 4*v^3)

def polyWeight : Bi := polyRatio 1 3 + S^2*polyRatio 1 2 + S^4*polyRatio 7 72

lemma signs_on_segment {x : ℝ} {a b : Scalar} {p : Poly} {xs : List Scalar}
    (ht : segments p b a xs) (hab : number a < number b)
    (hx : x ∈ Icc (number a) (number b)) : 0 ≤ eval x p := by
  have hc : Continuous (fun t => eval t p) := read_continuous p
  have he : Ico (number a) (number b) ⊆ {t | 0 ≤ eval t p} :=
    fun _ hu => (segments_sound ht hu).le
  have h := closure_minimal he (isClosed_le continuous_const hc)
  rw [closure_Ico hab.ne] at h
  exact h hx

lemma signs_on_unit {x : ℝ} {p : Poly} (ht : positive p)
    (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ eval x p := by
  have hc : Continuous (fun t => eval t p) := read_continuous p
  have he : Ico (0:ℝ) 1 ⊆ {t | 0 ≤ eval t p} :=
    fun _ hu => (positive_sound ht hu).le
  have h := closure_minimal he (isClosed_le continuous_const hc)
  rw [closure_Ico zero_ne_one] at h
  exact h hx

def profilePoly (h c : Scalar) (k : ℕ) (W q : Bi) : Poly :=
  let B := integrate (S^k*(1-S^2)^6) 0 1
  let P := integrate (W*(1-argX*q)^6) 0 (promote h)
  (promote c*B)^2-variableX^(k+1)*P^2

def profileTest (h c : Scalar) (k : ℕ) (W q : Bi) :=
  segments (profilePoly h c k W q) (lit 3 2) 0 [lit 1 4,lit 1 2]

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem first_test : profileTest 1 (lit 3 7) 0 polyWeight (S^2) = true := by
  decide +kernel

theorem second_test :
    profileTest (lit 11 7) (lit 21 8) 2 (S^2*polyRatio 33 32) polyBend = true := by
  decide +kernel

theorem third_test :
    profileTest (lit 11 7) (lit 25 12) 2 (S^2*polyHigh) polyBend = true := by
  decide +kernel

end Zolotarev.Book
