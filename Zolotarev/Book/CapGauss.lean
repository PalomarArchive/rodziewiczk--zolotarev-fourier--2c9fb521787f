module
public import Zolotarev.Book.CapMass
@[expose] public section

/-! A Gaussian is the limit of our compact kernels. Only the left
integral, on a fixed bounded interval, has to pass to the limit. -/

noncomputable section
namespace Zolotarev.Book
open Real Set MeasureTheory

open Filter Topology
namespace Caps

lemma power_limit (z u : ℝ) :
    Tendsto (fun n : ℕ => K (2*n) (z/n*u)) atTop (𝓝 (exp (-(z*u)))) := by
  apply (tendsto_one_add_div_pow_exp (-(z*u))).congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (z*u)),
    eventually_gt_atTop (0:ℕ)] with n hn h₀
  have hh : z/n*u ≤ 1 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
    exact hn.le
  rw [K,pow_mul,sq_sqrt (sub_nonneg.mpr hh),div_mul_eq_mul_div,neg_div,sub_eq_add_neg]

namespace Test
variable {W q : ℝ → ℝ} {h c z : ℝ} (p : Test h c 0 W q)
include p

lemma uniform_masses (hz : 0 < z) {n : ℕ} (hn : 6 ≤ n) :
    unitRate z*mass h W q (2*n) (z/n) ≤ c/2 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have he := p.powers (m:=2*n) (div_pos hz hn') (by omega)
  rw [zero_add,pow_one,sqrt_div hz.le] at he
  have hh := he.trans (mul_le_mul_of_nonneg_left (moment0 (2*n)) p.cp.le)
  push_cast at hh
  rw [show 2*(n:ℝ)/2 = n by ring] at hh
  have ht := mul_le_mul_of_nonneg_left hh (unit_pos hn').le
  have hr := mul_le_mul_of_nonneg_left (heat_mass_le hn' 1) p.cp.le
  have hx : unitRate n*(√z/√(n:ℝ)) = unitRate z := by
    unfold unitRate;field_simp
  rw [← mul_assoc,hx] at ht
  linarith only [ht,hr]

theorem gaussian (hz : 0 < z) :
    unitRate z*(∫ v in Ioo (0:ℝ) h, W v*exp (-(z*q v))) ≤ c/2 := by
  have hm : Tendsto (fun n : ℕ => mass h W q (2*n) (z/n)) atTop
      (𝓝 (∫ v in Ioo (0:ℝ) h, W v*exp (-(z*q v)))) := by
    apply tendsto_integral_of_dominated_convergence W
    · exact fun n => (p.mass_int (2*n) (z/n)).aestronglyMeasurable
    · exact compact_int p.wc _
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      have hw := p.wp v (Ioo_subset_Icc_self hv)
      have hq := p.qp v (Ioo_subset_Icc_self hv)
      have hi : √(1-z/n*q v) ≤ 1 :=
        sqrt_le_one.mpr (sub_le_self _ (by positivity))
      rw [Real.norm_of_nonneg (mul_nonneg hw (K0 _ _))]
      exact mul_le_of_le_one_right hw (pow_le_one₀ (sqrt_nonneg _) hi)
    · exact Filter.Eventually.of_forall fun v => tendsto_const_nhds.mul (power_limit z (q v))
  exact le_of_tendsto (hm.const_mul (unitRate z))
    ((eventually_ge_atTop (6:ℕ)).mono fun _ hn => p.uniform_masses hz hn)

end Test
end Caps
end Zolotarev.Book
