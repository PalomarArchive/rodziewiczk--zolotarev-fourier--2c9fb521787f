module
public import Zolotarev.Book.Law
public import Zolotarev.Book.Small
@[expose] public section

/-! Final budget in units of the Gaussian density at zero. -/
noncomputable section
namespace Zolotarev.Book
open Set Real MeasureTheory Match Phase
open Joint (natural natural_pos natural_eq)

def gapFactor (η : ℝ) := min η (targetFactor - bulkFactor)

namespace Law
variable (s : Law)

lemma D_eq : s.D = ρ s.μ+2*r s.μ := natural_eq s.std
lemma rho_le : ρ s.μ ≤ s.D := by linarith only [s.D_eq,s.std.r_pos]

lemma clip_le : s.ell*s.c/2+11/36*s.extra ≤ targetFactor*(s.ell-2*r s.μ) := by
  have hh := clip_budget s.k₀
  have hz : spanOf s.k₀ = period s.μ := skew_span s.std
  rw [hz,period,div_div_eq_mul_div,div_one] at hh
  exact hh

lemma replacement_le {n : ℕ} (hn : 2 ≤ n) :
    (s.D-s.ell)*(23/42)+s.cost*priceV n (s.ξ^2)+(s.D-s.ell)*priceJ n (s.ξ^2) ≤
      bulkFactor*(s.D-s.ell)+11/36*s.extra := by
  obtain ⟨hl,hh⟩ := prices hn s.scale_range
  have hs := sub_nonneg.mpr s.ell_le
  have hc : 23/42+23/48 ≤ bulkFactor := by norm_num [bulkFactor]
  unfold cost
  linarith only [mul_le_mul_of_nonneg_left hl s.extra_ge,
    mul_le_mul_of_nonneg_left hh hs,mul_le_mul_of_nonneg_right hc hs]

lemma spend {η : ℝ} (he : 0 ≤ η) :
    s.ell*(s.c/2-η)+bulkFactor*(s.D-s.ell)+11/36*s.extra ≤
      (targetFactor-gapFactor η)*ρ s.μ := by
  have hl : gapFactor η ≤ η := min_le_left _ _
  have hh : gapFactor η ≤ targetFactor-bulkFactor := min_le_right _ _
  have hp : 0 ≤ gapFactor η := le_min he (sub_nonneg.mpr target_gt.le)
  linarith only [s.clip_le,mul_le_mul_of_nonneg_left hl s.ell_pos.le,
    mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr s.ell_le),
    mul_le_mul_of_nonneg_left s.rho_le hp,congrArg (fun x => targetFactor*x) s.D_eq]

theorem budget {n : ℕ} (hn : 2 ≤ n) {η : ℝ} (he : 0 ≤ η) :
    s.ell*(s.c/2-η)+(s.D-s.ell)*(23/42)+s.cost*priceV n (s.ξ^2)
      +(s.D-s.ell)*priceJ n (s.ξ^2) ≤ (targetFactor-gapFactor η)*ρ s.μ := by
  linarith only [s.replacement_le hn,s.spend he]

end Law
end Zolotarev.Book
