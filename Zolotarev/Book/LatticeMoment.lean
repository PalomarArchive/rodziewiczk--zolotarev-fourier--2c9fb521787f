module
public import Zolotarev.Book.HalfLine
@[expose] public section

/-! The two Gaussian moments differ by the integral of (v exp(−v²))'. -/
noncomputable section
namespace Zolotarev.Book.Lattice
open Set Real Direct MeasureTheory Filter Topology

lemma heat_two :
    IntegrableOn (fun v => v^2*heat 1 v) (Ioi 0) := by
  have hh := integrableOn_rpow_mul_exp_neg_mul_sq (show (0:ℝ) < 1 by norm_num)
    (show (-1:ℝ) < ((2:ℕ):ℝ) by norm_num)
  simpa only [Real.rpow_natCast,heat,neg_mul] using hh

lemma heat_first_limit : Tendsto (fun v : ℝ => v*heat 1 v) atTop (𝓝 0) := by
  have hh : Tendsto (fun v : ℝ => v*exp (-v)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with v hv
    exact mul_nonneg hv (heat_pos _ _).le
  filter_upwards [eventually_ge_atTop (1:ℝ)] with v hv
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  exact exp_le_exp.mpr (by nlinarith)

lemma heat_two_eq :
    (∫ v in Ioi (0:ℝ), heat 1 v) = 2*(∫ v in Ioi (0:ℝ), v^2*heat 1 v) := by
  have he (v : ℝ) : HasDerivAt (fun x => x*heat 1 x)
      (heat 1 v-2*(v^2*heat 1 v)) v := by
    convert (hasDerivAt_id' v).mul (heat_deriv 1 v) using 1
    ring
  have hi := (heat_int (show (0:ℝ) < 1 by norm_num)).integrableOn (s:=Ioi 0)
  have ht := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun v _ => he v) (hi.sub (heat_two.const_mul 2)) heat_first_limit
  erw [integral_sub hi (heat_two.const_mul _),integral_const_mul] at ht
  linarith only [ht]

def limiting (b v : ℝ) := heat 1 v*(1+b*(2*v^2)/3)
def major (v : ℝ) := heat 1 v*(1+(2*v^2)/4)

lemma major_int : IntegrableOn major (Ioi 0) := by
  have he (v : ℝ) : major v = heat 1 v + (1/2)*(v^2*heat 1 v) := by unfold major;ring
  simp_rw [show major = fun v => heat 1 v + (1/2)*(v^2*heat 1 v) from funext he]
  exact (heat_int (by norm_num)).integrableOn.add (heat_two.const_mul _)

lemma limiting_int (b : ℝ) :
    2*unitRate 1*(∫ v in Ioi (0:ℝ), limiting b v) = 1+b/3 := by
  have he (v : ℝ) : limiting b v = heat 1 v + (2*b/3)*(v^2*heat 1 v) := by unfold limiting;ring
  have hi := (heat_int (show (0:ℝ) < 1 by norm_num)).integrableOn (s:=Ioi 0)
  simp_rw [he]
  rw [integral_add hi (heat_two.const_mul _),integral_const_mul]
  have hh := heat_half (show (0:ℝ) < 1 by norm_num)
  rw [heat_two_eq] at hh ⊢
  linarith only [hh,congrArg (fun x => b*x) hh]

end Zolotarev.Book.Lattice
