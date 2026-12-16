module
public import Zolotarev.Book.Pascal
@[expose] public section

/-! The quartic is determined by the first four terms of the scalar equation
(r₊ − L) W' = 2 (α r₊ − 1) W. Coefficients and real values use one definition. -/
namespace Zolotarev.Book
open Exact Exact.Frac

noncomputable def ratio (a : ℤ) (n : ℕ) : ℝ := a / (max n 1 : ℕ)

section
variable {R : Type} [Add R] [Mul R] [Sub R] [Pow R ℕ] [∀ n : ℕ, OfNat R n]
  (c : ℤ → ℕ → R)

def upperRate (t : R) := 3 - c 3 5*t + c 12 175*t^2
def lowerRate (t : R) := 3 - c 3 5*t + c 1 15*t^2

def sequence4 (z k : R) : R × R × R × R :=
  let α := 1-z
  let a := 2*(3*α-1)
  let d := c 6 5*α
  let e := 2*k*α
  let w := a*c 1 2
  let x := ((a-c 2 5)*w - d)*c 1 4
  let y := ((a-c 4 5)*x - (d+k)*w + e)*c 1 6
  let v := ((a-c 6 5)*y - (d+2*k)*x + e*w)*c 1 8
  (w,x,y,v)

def coefficients (z : R) := sequence4 c z (c 12 175)

def quartic (z t : R) :=
  let a := coefficients c z
  1 + t*(a.1 + t*(a.2.1 + t*(a.2.2.1+t*a.2.2.2)))

def quarticD (z t : R) :=
  let a := coefficients c z
  a.1 + t*(2*a.2.1 + t*(3*a.2.2.1 + t*(4*a.2.2.2)))

def residual (z t : R) :=
  let r := upperRate c t
  (r-(1-t))*quarticD c z t - 2*((1-z)*r-1)*quartic c z t

def modelY (z t : R) := quartic c z t*((1-t)^2+z*t*upperRate c t)

end

def polyRatio := lit (α := List (List ℤ))
def varThird : Bi := polyRatio 1 3 * argX
def varNinth : Bi := polyRatio 1 9 * argX

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem residual_check : Pascal.test 5 6 (residual polyRatio varNinth S) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem model_check : Pascal.test 5 7 (1 - modelY polyRatio varNinth S) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem quartic_bounds {z t : ℝ} (hz : z ∈ Set.Icc (0:ℝ) (1/9))
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ residual ratio z t ∧ modelY ratio z t ≤ 1 := by
  have hh : 9*z ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hc := And.intro (Pascal.sound residual_check hh ht) (Pascal.sound model_check hh ht)
  have he : ratio 1 9 * (9*z) = z := by norm_num [ratio];ring
  have hx : read (val (atReal (9*z)) t) varNinth = z := by
    rw [varNinth,polyRatio,read_mul (read₂ _ _),read_lit (read₂ _ _),readArg]
    exact he
  simp only [residual,modelY,upperRate,quartic,quarticD,coefficients,sequence4,eval₂,polyRatio,
    read_add (read₂ (9*z) t),read_mul (read₂ (9*z) t),read_pow (read₂ (9*z) t),
    read_sub (read₂ (9*z) t),read_nat (read₂ (9*z) t),read_lit (read₂ (9*z) t),
    readVarS,hx,Nat.cast_ofNat,Nat.cast_one] at hc
  exact ⟨hc.1,sub_nonneg.mp hc.2⟩

end Zolotarev.Book
