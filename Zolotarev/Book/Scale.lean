module
public import Zolotarev.Book.Allowance
public import Mathlib.Analysis.Real.Pi.Bounds
@[expose] public section

noncomputable section
namespace Zolotarev.Book
open Real Set MeasureTheory

lemma p₀_pos : 0 < p₀ := by norm_num [p₀]
lemma p₀_le : p₀ ≤ π := by unfold p₀;linarith only [pi_gt_d2]
lemma half_pi_le : π/2 ≤ d₀ := by unfold d₀;linarith only [pi_lt_d4]

lemma halfN_pos {n : ℕ} (hn : 2 ≤ n) : 0 < halfN n := by
  have hh : 0 < n := by omega
  unfold halfN
  positivity

lemma cube_mul {N z : ℝ} (hN : 0 < N) :
    cubeRate (N*z) = cubeRate N * (z*√z) := by
  rw [cubeRate,unitRate,sqrt_mul hN.le,cubeRate,unitRate]
  ring

end Zolotarev.Book
