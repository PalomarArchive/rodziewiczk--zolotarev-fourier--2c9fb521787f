module
public import Zolotarev.Book.HalfLine
@[expose] public section

/-! Separate the analytic change of variables from the Fourier estimates.
The low integral contains the cancellation at zero. -/
noncomputable section
namespace Zolotarev.Book
open Real MeasureTheory Set

variable {f g B : ℝ → ℝ} {D T : ℝ}

lemma band_int (hB : IntegrableOn B (Ioo 0 (π/2))) :
    IntegrableOn (fun u => B (π*u)) (Ioo (0:ℝ) (1/2)) := by
  rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
    ← intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)] at hB
  have h := hB.comp_mul_left (c:=π)
  rw [zero_div,show π/2/π = 1/2 by field_simp,
    intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num),
    integrableOn_Ioc_iff_integrableOn_Ioo] at h
  exact h

lemma fold_bands (hf : IntegrableOn f (Icc 0 1)) :
    IntegrableOn f (Ioo 0 (1/2)) ∧
    IntegrableOn (fun u => f (1-u)) (Ioo (0:ℝ) (1/2)) ∧
    (∫ u in Ioo (0:ℝ) (1/2), f u)+(∫ u in Ioo (0:ℝ) (1/2), f (1-u)) =
      ∫ u in Ioo (0:ℝ) 1, f u := by
  have hl : IntervalIntegrable f volume 0 (1/2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    exact hf.mono_set (fun _ hx => ⟨hx.1.le,by linarith [hx.2]⟩)
  have hh : IntervalIntegrable f volume (1/2) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    exact hf.mono_set (fun _ hx => ⟨by linarith [hx.1],hx.2⟩)
  have hj := intervalIntegral.integral_add_adjacent_intervals hl hh
  have hr := (hh.comp_sub_left 1).symm
  rw [sub_self,show (1:ℝ)-1/2=1/2 by ring] at hr
  have he : (∫ u in (0:ℝ)..1/2, f (1-u)) = ∫ u in (1/2:ℝ)..1, f u := by
    rw [intervalIntegral.integral_comp_sub_left f 1]
    norm_num
  rw [← he] at hj
  simp only [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1/2),
    intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo] at hj
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num),
    integrableOn_Ioc_iff_integrableOn_Ioo] at hl hr
  exact ⟨hl,hr,hj⟩

lemma fold_low (hf : IntegrableOn f (Icc 0 1)) (hg : IntegrableOn g (Ioi 0))
    (hB : IntegrableOn B (Ioo 0 (π/2)))
    (h : ∀ u ∈ Ioo (0:ℝ) (1/2), D*(f u-g u+f (1-u)) ≤ B (π*u)) :
    π*(D*((∫ u in Ioo (0:ℝ) 1, f u) - ∫ u in Ioo (0:ℝ) (1/2), g u)) ≤
      ∫ w in Ioo (0:ℝ) (π/2), B w := by
  obtain ⟨hl,hr,hj⟩ := fold_bands hf
  have hi : IntegrableOn g (Ioo (0:ℝ) (1/2)) := hg.mono_set (fun _ hx => hx.1)
  have hs := setIntegral_mono_on (((hl.sub hi).add hr).const_mul D) (band_int hB)
    measurableSet_Ioo h
  simp only [Pi.add_apply,Pi.sub_apply] at hs
  erw [integral_const_mul,integral_add (hl.sub hi) hr,integral_sub hl hi] at hs
  have ha := scale_Ioo B (d:=1/2) (by norm_num) pi_pos.le
  rw [show π*(1/2) = π/2 by ring] at ha
  rw [← ha,← hj,add_sub_right_comm]
  exact mul_le_mul_of_nonneg_left hs pi_pos.le

lemma fold_tail (hg : IntegrableOn g (Ioi 0)) (hT : 0 < T)
    (h : ∀ u ∈ Ioi (1/2:ℝ), -g u ≤ 2/π*heat T (π*u)) :
    π*(-∫ u in Ioi (1/2:ℝ), g u) ≤ 2/π*∫ w in Ioi (π/2), heat T w := by
  have hi : IntegrableOn g (Ioi (1/2)) := hg.mono_set (Ioi_subset_Ioi (by norm_num))
  have he : IntegrableOn (fun u => heat T (π*u)) (Ioi (1/2)) := by
    simp_rw [heat,mul_pow,← mul_assoc]
    exact (heat_int (T:=T*π^2) (by positivity)).integrableOn
  have hh := setIntegral_mono_on hi.neg (he.const_mul (2/π)) measurableSet_Ioi h
  simp only [Pi.neg_apply] at hh
  rw [integral_neg,integral_const_mul] at hh
  have ha := integral_comp_mul_left_Ioi' (heat T) (1/2) pi_pos
  rw [smul_eq_mul,show π*(1/2) = π/2 by ring] at ha
  rw [← ha,mul_left_comm (2/π)]
  exact mul_le_mul_of_nonneg_left hh pi_pos.le

theorem fold_integrals (hf : IntegrableOn f (Icc 0 1)) (hg : IntegrableOn g (Ioi 0))
    (hD : 0 < D) (hT : 0 < T) (hB : IntegrableOn B (Ioo 0 (π/2)))
    (hl : ∀ u ∈ Ioo (0:ℝ) (1/2), D*(f u-g u+f (1-u)) ≤ B (π*u))
    (hh : ∀ u ∈ Ioi (1/2:ℝ), -g u ≤ 2/π*heat T (π*u)) :
    π*D*unitRate T*((∫ u in Ioo (0:ℝ) 1, f u) - ∫ u in Ioi (0:ℝ), g u) ≤
      unitRate T*(∫ w in Ioo (0:ℝ) (π/2), B w) + D*(2/π)*heatTail T (π/2) := by
  have ht := intervalIntegral.integral_interval_add_Ioi hg
    (hg.mono_set (Ioi_subset_Ioi (by norm_num : (0:ℝ) ≤ 1/2)))
  have ha := intervalIntegral.integral_interval_add_Ioi (heat_int hT).integrableOn
    ((heat_int hT).integrableOn (s:=Ioi (π/2))) (a:=0)
  rw [intervalIntegral.integral_of_le (by norm_num),integral_Ioc_eq_integral_Ioo] at ht
  rw [intervalIntegral.integral_of_le (by positivity),integral_Ioc_eq_integral_Ioo] at ha
  have hx : heatTail T (π/2) = unitRate T*(∫ w in Ioi (π/2), heat T w) := by
    rw [heatTail,heatMass,← heat_half hT,← ha,mul_add,add_sub_cancel_left]
  rw [← ht,hx]
  linarith only [mul_le_mul_of_nonneg_left (fold_low hf hg hB hl) (unit_pos hT).le,
    mul_le_mul_of_nonneg_left (fold_tail hg hT hh) (mul_pos hD (unit_pos hT)).le]

end Zolotarev.Book
