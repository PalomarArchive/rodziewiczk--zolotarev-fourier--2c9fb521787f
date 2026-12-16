module
public import Zolotarev.Book.Clear
public import Zolotarev.Book.Primitive
public import Zolotarev.Book.Costs
@[expose] public section

/-! The two-summand sign controls both the square root and all higher powers.
The only additional hypothesis, W ≥ 0, will follow from the differential comparison. -/
noncomputable section
namespace Zolotarev.Book.Point
variable (p : Point)

lemma T_pos : 0 < p.T := by linarith only [p.R1,p.half_R]

def Z (v : ℝ) := p.Z0 + v*(p.Z1+v*p.V)

lemma k_pos : 0 < p.k := by linarith [p.k0]
lemma R_pos : 0 < p.R := by linarith [p.R1]
lemma A_nonneg : 0 ≤ p.A := by
  have := p.L0
  have := p.t0
  have := p.xp0
  norm_num [A,ratio]
  positivity

lemma transition : 0 ≤ 1-p.t^5 := sub_nonneg.mpr (pow_le_one₀ p.t0.le p.t1)

variable (hw : 0 ≤ p.W)
include hw

lemma Y_nonneg : 0 ≤ p.Y := by
  rw [Y_eq]
  have := p.xp0
  positivity

lemma U_nonneg : 0 ≤ p.U :=
  mul_nonneg (mul_nonneg (mul_nonneg p.transition hw) p.A_nonneg) p.J0

lemma V_nonneg : 0 ≤ p.V :=
  mul_nonneg (mul_nonneg (mul_nonneg p.transition hw) p.k_pos.le) (sq_nonneg _)

lemma tail_nonneg : 0 ≤ p.tail := by
  have := p.t0
  have := p.Y_nonneg hw
  have := p.xp0
  have := p.xm0
  norm_num [tail,ratio]
  positivity

lemma Z1_nonneg : 0 ≤ p.Z1 := by
  have := p.Y_nonneg hw
  have := p.f0
  have := p.R_pos
  have := p.u0
  have := p.U_nonneg hw
  have := p.V_nonneg hw
  unfold Z1
  positivity

lemma H_le_Z0 (hy : p.Ym ≤ p.Y) : p.H ≤ p.Z0 := by
  have ht := mul_le_mul_of_nonneg_left p.threshold p.Ym0
  have hl : p.H ≤ p.Ym*p.T := by
    rw [H,div_le_iff₀ p.xm0]
    linarith only [ht]
  have hr : p.Ym*p.T ≤ p.R*p.Y*p.T := mul_le_mul_of_nonneg_right
    (hy.trans (le_mul_of_one_le_left (p.Y_nonneg hw) p.R1)) p.T_pos.le
  have := p.u0
  have := p.U_nonneg hw
  have := p.V_nonneg hw
  have := p.tail_nonneg hw
  exact (hl.trans hr).trans ((le_add_of_nonneg_right (by positivity)).trans
    (le_add_of_nonneg_right (by positivity)))

lemma H_le_Z (hy : p.Ym ≤ p.Y) {v : ℝ} (hv : 0 ≤ v) : p.H ≤ p.Z v :=
  (p.H_le_Z0 hw hy).trans (le_add_of_nonneg_right (mul_nonneg hv
    (add_nonneg (p.Z1_nonneg hw) (mul_nonneg hv (p.V_nonneg hw)))))

lemma T_sq (hy : p.Ym ≤ p.Y) : p.I ≤ p.T^2 := by
  have h := p.F0_nonneg
  unfold F0 at h
  linarith only [h,p.H_le_Z0 hw hy,p.add_cost]

end Zolotarev.Book.Point
