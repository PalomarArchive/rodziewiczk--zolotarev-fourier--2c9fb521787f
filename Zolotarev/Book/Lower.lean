module
public import Zolotarev.Book.Quartic
@[expose] public section

/-! The adjacent Taylor truncation, now at the lower rate. -/
namespace Zolotarev.Book
open Exact Exact.Frac

section
variable {R : Type} [Add R] [Mul R] [Sub R] [Pow R ℕ] [∀ n : ℕ, OfNat R n]
  (c : ℤ → ℕ → R)

def coefficients5 (z : R) : R × R × R × R × R :=
  let α := 1-z
  let k := c 1 15
  let p := sequence4 c z k
  let h := ((2*(3*α-1)-c 8 5)*p.2.2.2 - (c 6 5*α + 3*k)*p.2.2.1
    + 2*k*α*p.2.1)*c 1 10
  (p.1,p.2.1,p.2.2.1,p.2.2.2,h)

def lowerW (z t : R) :=
  let a := coefficients5 c z
  1 + t*(a.1 + t*(a.2.1 + t*(a.2.2.1+t*(a.2.2.2.1+t*a.2.2.2.2))))

def lowerWD (z t : R) :=
  let a := coefficients5 c z
  a.1 + t*(2*a.2.1 + t*(3*a.2.2.1 + t*(4*a.2.2.2.1+t*(5*a.2.2.2.2))))

def lowerResidual (z t : R) :=
  let r := lowerRate c t
  2*((1-z)*r-1)*lowerW c z t - (r-(1-t))*lowerWD c z t

def lowerY (z t : R) := lowerW c z t*((1-t)^2+z*t*lowerRate c t)

end

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem lower_residual_check : Pascal.test 6 7 (lowerResidual polyRatio varNinth S) = true := by
  decide +kernel

theorem lower_check : Pascal.test 5 5 (lowerW polyRatio varNinth S) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
theorem lower_bounds {z t : ℝ} (hz : z ∈ Set.Icc (0:ℝ) (1/9))
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ lowerResidual ratio z t ∧ 0 ≤ lowerW ratio z t := by
  have hh : 9*z ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hc := And.intro (Pascal.sound lower_residual_check hh ht)
    (Pascal.sound lower_check hh ht)
  have he : ratio 1 9 * (9*z) = z := by norm_num [ratio];ring
  have hx : read (val (atReal (9*z)) t) varNinth = z := by
    rw [varNinth,polyRatio,read_mul (read₂ _ _),read_lit (read₂ _ _),readArg]
    exact he
  simp only [lowerResidual,lowerRate,lowerW,lowerWD,coefficients5,sequence4,eval₂,polyRatio,
    read_add (read₂ (9*z) t),read_mul (read₂ (9*z) t),read_pow (read₂ (9*z) t),
    read_sub (read₂ (9*z) t),read_nat (read₂ (9*z) t),read_lit (read₂ (9*z) t),
    readVarS,hx,Nat.cast_ofNat,Nat.cast_one] at hc
  exact hc

end Zolotarev.Book
