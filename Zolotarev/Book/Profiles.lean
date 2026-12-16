module
public import Zolotarev.Book.ProfileRead
@[expose] public section

/-! The two cubic profiles differ only in an increasing multiplier. -/

noncomputable section
namespace Zolotarev.Book
open Real Set MeasureTheory

open Exact Exact.Frac Caps

theorem standardProfile : Test 1 (3/7) 0 weightOne (fun v => v^2) := by
  refine ⟨zero_lt_one,by norm_num,by unfold weightOne;fun_prop,
    by fun_prop,?_,fun v _ => sq_nonneg _,by norm_num,?_,?_,?_,?_⟩
  · intro v _
    unfold weightOne
    positivity
  · exact fun _ hu _ _ huv => pow_le_pow_left₀ hu.1 huv _
  · intro s hs v hv
    have hh := mul_le_of_le_one_left hv.1 hs.2
    have he := mul_nonneg hs.1.le hv.1
    rw [pow_zero,one_mul]
    unfold weightOne
    linarith only [pow_le_pow_left₀ he hh 2,pow_le_pow_left₀ he hh 4]
  · intro s _ v _
    rw [mul_pow]
  · have hh := profile_sign (f:=fun v => v^2) first_test
      (by norm_num [number,read_nat integers]) read_weight
      (by intro y v;rw [eval₂,read_pow (read₂ _ _),readVarS])
    norm_num [number,read_lit integers,read_nat integers] at hh
    intro y hy
    rw [zero_add,pow_one]
    exact hh y hy.1 hy.2

lemma bend_profile {C : ℝ} {w : ℝ → ℝ} (hc : 0 < C) (hw : Continuous w)
    (hw0 : ∀ v, 0 ≤ v → 0 ≤ w v) (hm : MonotoneOn w (Icc 0 d₀))
    (ht : ∀ y ∈ Icc (0:ℝ) (3/2),
      y^(2+1)*raw d₀ (fun v => v^2*w v) bend y^2 ≤ (C*moment 2 12)^2) :
    Test d₀ C 2 (fun v => v^2*w v) bend := by
  refine ⟨by norm_num [d₀],hc,(continuous_id'.pow 2).mul hw,by unfold bend;fun_prop,
    fun v hv => mul_nonneg (sq_nonneg _) (hw0 v hv.1),fun _ hv => (bend_unit hv).1,
    by norm_num [bend,d₀],bend_mono,?_,?_,ht⟩
  · intro s hs v hv
    have hl := mul_le_of_le_one_left hv.1 hs.2
    have he := hm ⟨mul_nonneg hs.1.le hv.1,hl.trans hv.2⟩ hv hl
    rw [mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_left he (by positivity)
  · intro s hs v hv
    unfold bend
    rw [mul_pow,← mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [mul_le_of_le_one_left hv.1 hs.2]

theorem lowProfile : Test d₀ (21/8) 2 (fun v => v^2*lowWeight v) bend := by
  apply bend_profile (w:=lowWeight) (C:=21/8) (by norm_num) continuous_const (fun _ _ => by norm_num [lowWeight])
    (fun _ _ _ _ _ => le_rfl)
  have he := profile_sign second_test (by norm_num [number,read_lit integers])
    (read_weighted read_low) read_bend
  norm_num [number,read_lit integers] at he
  exact fun y hy => he y hy.1 hy.2

theorem highProfile : Test d₀ (25/12) 2 (fun v => v^2*highWeight v) bend := by
  apply bend_profile (by norm_num) high_cont (fun _ hv => high_nonneg hv) high_mono
  have he := profile_sign third_test (by norm_num [number,read_lit integers])
    (read_weighted read_high) read_bend
  norm_num [number,read_lit integers,read_nat integers] at he
  exact fun y hy => he y hy.1 hy.2

end Zolotarev.Book
