module
public import Zolotarev.Book.SmallRead
public import Zolotarev.Book.Scale
@[expose] public section

/-! Restore the scale z and the factor π from the two rational comparisons. -/
noncomputable section
namespace Zolotarev.Book
open Exact Exact.Frac Set Real

lemma limitSq_read {n : ℕ} (hn : 2 ≤ n) (c : Frac ℤ) :
    number (limitSq n c) = 9*p₀*number c^2/halfN n^3 := by
  rw [number,limitSq,read_mul integers,read_mul integers,read_mul integers,
    read_nat integers,read_lit integers,read_pow integers,read_pow integers,
    read_lit integers,max_eq_left (by omega : 1 ≤ n)]
  unfold halfN p₀ number
  norm_num
  ring

lemma budget_root {N c : ℝ} (hN : 0 < N) (hc : 0 ≤ c) :
    cubeRate N * √(9*p₀*c^2/N^3) / 3 ≤ c := by
  have h := p₀_pos
  apply le_of_sq_le_sq _ hc
  rw [div_pow,mul_pow,sq_sqrt (by positivity),cubeRate,unitRate,mul_pow,
    div_pow,sq_sqrt hN.le,sq_sqrt pi_pos.le]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right p₀_le (sq_nonneg c)]

theorem small_scale {n : ℕ} {p : Poly} {c : Frac ℤ} {z : ℝ}
    (hn : 2 ≤ n) (hz : z ∈ Ioc (0:ℝ) 1) (hc : 0 ≤ number c)
    (ht : positive (promote (limitSq n c)-variableX^3*p^2)) :
    cubeRate (halfN n*z) * eval z p / 3 ≤ number c := by
  have hp := signs_on_unit ht (Ioc_subset_Icc_self hz)
  rw [eval,read_sub (read_real z),promote_read,read_mul (read_real z),
    read_pow (read_real z),variable_read,read_pow (read_real z),limitSq_read hn] at hp
  have hN := halfN_pos hn
  have hh : (z*√z*eval z p)^2 ≤ 9*p₀*number c^2/halfN n^3 := by
    rw [mul_pow,mul_pow,sq_sqrt hz.1.le,← pow_succ]
    exact sub_nonneg.mp hp
  have he := mul_le_mul_of_nonneg_left (le_sqrt_of_sq_le hh) (cube_pos hN).le
  rw [cube_mul hN]
  linarith only [he,budget_root hN hc]

end Zolotarev.Book
