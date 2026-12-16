module
public import Zolotarev.Book.Density
@[expose] public section

/-! The three integrals including the entire normal tail. No division by
the spread or by a measure of departure from a two-point law. -/
noncomputable section
namespace Zolotarev.Book.Law
open Real Set MeasureTheory Match

variable (s : Law) {n : ℕ} {η : ℝ}

lemma low_price (hn : 2 ≤ n) :
    unitRate (s.T n)*(∫ w in Ioo (0:ℝ) (π/2), s.lowBill n w) ≤
      s.cost*priceV n (s.ξ^2) := by
  have hw : Continuous lowWeight := continuous_const
  have hg : ∀ w, 0 ≤ w → 0 ≤ lowWeight w := by intros; norm_num [lowWeight]
  have hc := curve_cont bend_continuous (s.ξ^2) (n-1)
  have he := coinCurve_cont n (s.ξ^2)
  unfold lowBill
  rw [integral_const_mul,integral_add (costDensity_int _ hw hc)
    (costDensity_int _ hw he),mul_left_comm,mul_add]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (costDensity_cost (s.Tpos hn) hw hc hg (by intro w; unfold curve; positivity))
    (costDensity_cost (s.Tpos hn) hw he hg (coinCurve_pos _ _))) s.cost_ge

lemma high_price (hn : 2 ≤ n) :
    unitRate (s.T n)*(∫ w in Ioo (0:ℝ) (π/2), s.highBill n w) ≤
      (s.D-s.ell)*priceJ n (s.ξ^2) := by
  unfold highBill priceJ
  rw [integral_const_mul,mul_left_comm,← mul_assoc (s.D-s.ell)]
  exact mul_le_mul_of_nonneg_left (costDensity_cost (s.Tpos hn) high_cont
    (curve_cont bend_continuous _ _) (fun _ hw => high_nonneg hw)
    (by intro w; unfold curve; positivity)) (mul_nonneg (sub_nonneg.mpr s.ell_le)
      (discount_mem s.scale_range).1.le)

lemma model_price (hn : 2 ≤ n) (he : η ≤ (1-2/π)*heatTail (s.T n) (π/2)) :
    unitRate (s.T n)*(∫ w in Ioo (0:ℝ) (π/2), s.modelBill n w) +
      s.D*(2/π)*heatTail (s.T n) (π/2) ≤ s.ell*(s.c/2-η)+(s.D-s.ell)*(23/42) := by
  have hi := charge_finite |s.bias| (s.T n) n s.tau_range.1 s.tau_band
  have h₀ := R_finite (τ:=1) ⟨zero_lt_one,le_rfl⟩ (s.T n)
  have h₁ := R_finite s.tau_range (s.T n)
  have ht := s.Tpos hn
  have hd := mul_le_mul_of_nonneg_left (dilation_price s.tau_range ht) s.Dpos.le
  have hh : η ≤ (s.c-2/π)*heatTail (s.T n) (π/2) :=
    he.trans (mul_le_mul_of_nonneg_right (sub_le_sub s.c_ge le_rfl) (tail_nonneg ht _))
  have hc := charge_prefix ⟨abs_nonneg _,s.bias_le⟩ s.tau_range.1 (by positivity)
    s.tau_band (s.heat_scale n)
  unfold modelBill
  erw [integral_add (hi.const_mul s.ell) ((h₀.sub (h₁.const_mul s.τ)).const_mul s.D),
    integral_const_mul,integral_const_mul,integral_sub h₀ (h₁.const_mul _),integral_const_mul]
  have hz : s.D*(1-s.τ) = s.D-s.ell := by rw [mul_sub,mul_one,s.Dtau]
  rw [mul_add,← mul_assoc s.D _ (heatTail _ _),← mul_assoc s.D (1-s.τ),← mul_assoc s.D (1-s.τ),hz] at hd
  simp only [heatTail,heatMass,c,radTotal] at hd hh ⊢
  linarith only [hd,mul_le_mul_of_nonneg_left hh s.ell_pos.le,
    mul_le_mul_of_nonneg_left hc (mul_pos s.ell_pos (unit_pos ht)).le]

theorem total (hn : 2 ≤ n) (hη : 0 ≤ η) (he : η ≤ (1-2/π)*heatTail (s.T n) (π/2)) :
    unitRate (s.T n)*(∫ w in Ioo (0:ℝ) (π/2), s.bill n w) +
      s.D*(2/π)*heatTail (s.T n) (π/2) ≤ (targetFactor-gapFactor η)*ρ s.μ := by
  unfold bill
  erw [integral_add ((s.model_int n).add (s.low_int n)) (s.high_int n),
    integral_add (s.model_int n) (s.low_int n)]
  linarith only [s.low_price hn,s.high_price hn,s.model_price hn he,s.budget hn hη]

end Zolotarev.Book.Law
