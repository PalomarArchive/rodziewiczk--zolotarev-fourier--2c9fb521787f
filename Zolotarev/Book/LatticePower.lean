module
public import Zolotarev.Book.TwoPowers
@[expose] public section

/-! Quadratic error for both coordinates of a power. A single bound on
the relative loss suffices even when a power has left the first quadrant. -/
noncomputable section
namespace Zolotarev.Book.Lattice

def Q (n : ℕ) (e h : ℝ) := n*e+(n*h)^2

variable {z : ℂ} {e h : ℝ}

theorem power (hz : ‖z‖ ≤ 1) (he : z.re = 1-e) (hh : z.im = -h)
    (hr : 0 ≤ z.re) (hp : 0 ≤ h) (n : ℕ) :
    1-Q n e h ≤ (z^n).re ∧
    n*h*(1-Q n e h) ≤ -(z^n).im ∧ -(z^n).im ≤ n*h := by
  have he0 : 0 ≤ e := by linarith only [he,(Complex.re_le_norm z).trans hz]
  induction n with
  | zero => simp [Q]
  | succ n ih =>
    obtain ⟨hl,hi,hu⟩ := ih
    have hu' : (z^n).re ≤ 1 :=
      (Complex.re_le_norm _).trans (by rw [Complex.norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz)
    have hq : Q n e h+e ≤ Q (n+1) e h := by
      unfold Q
      push_cast
      linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sq_nonneg h),sq_nonneg h]
    rw [pow_succ,Complex.mul_re,Complex.mul_im,hh,Nat.cast_succ]
    refine ⟨?_,?_,?_⟩
    · rw [he]
      unfold Q at hl ⊢
      push_cast
      linarith only [hl,mul_le_mul_of_nonneg_right hu' he0,
        mul_le_mul_of_nonneg_right hu hp,
        mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sq_nonneg h),sq_nonneg h]
    · rw [he]
      linarith only [hi,mul_le_mul_of_nonneg_right hl hp,
        mul_le_mul_of_nonneg_right hu he0,
        mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ ((n:ℝ)+1)*h),mul_nonneg he0 hp]
    · linarith only [mul_le_mul_of_nonneg_right hu hr,mul_le_mul_of_nonneg_right hu' hp,
        mul_le_mul_of_nonneg_left ((Complex.re_le_norm z).trans hz)
          (by positivity : 0 ≤ (n:ℝ)*h)]

end Zolotarev.Book.Lattice
