module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
@[expose] public section

/-! Two estimates for powers of a number in [0,1]. The induction for the
second has the remainder of the first as its forward difference. -/
namespace Zolotarev.Book
open Set

variable {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1)
include hq

theorem bernoulli_pair (m : ℕ) :
    m*(1-q)*q^m ≤ 1-q^m ∧
    (1+q)*(1-q^m) ≤ m*(1-q)*(1+q^m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := mul_nonneg (sub_nonneg.mpr hq.2) (sub_nonneg.mpr ih.1)
    have h₁ := mul_le_mul_of_nonneg_left ih.1 hq.1
    have h₂ := mul_nonneg (sub_nonneg.mpr hq.2)
      (sub_nonneg.mpr (pow_le_one₀ hq.1 hq.2 (n:=m+1)))
    rw [pow_succ] at h₂
    rw [pow_succ,Nat.cast_succ]
    constructor
    · linarith only [h₁,h₂]
    · linarith only [h,ih.2]

theorem power_cost (m : ℕ) {v : ℝ} (hv : v = m*(1-q^2)/2) :
    (1+v)*q^m ≤ 1 ∧ (1+v)*(q*(1-q^m))^2 ≤ v^2 := by
  obtain ⟨hl,hu⟩ := bernoulli_pair hq m
  have hp := pow_nonneg hq.1 m
  have hd := sub_nonneg.mpr (pow_le_one₀ hq.1 hq.2 (n:=m))
  have hv0 : 0 ≤ v := by
    rw [hv]
    have := sub_nonneg.mpr (pow_le_one₀ hq.1 hq.2 (n:=2))
    positivity
  constructor
  · have hh : v ≤ m*(1-q) := by
      rw [hv]
      linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (sq_nonneg (1-q))]
    linarith only [mul_le_mul_of_nonneg_right hh hp,hl]
  have hi : 4*q*(1-q^m) ≤ 2*v*(1+q^m) := by
    rw [hv]
    linarith only [mul_le_mul_of_nonneg_left hu (by linarith [hq.1] : 0 ≤ 1+q),
      mul_nonneg (sq_nonneg (1-q)) hd]
  have hj : (1+v/2)*(q*(1-q^m)) ≤ v := by
    linarith only [hi,mul_nonneg hv0 (mul_nonneg (sub_nonneg.mpr hq.2) hd)]
  have he : 0 ≤ (1+v/2)*(q*(1-q^m)) :=
    mul_nonneg (by positivity) (mul_nonneg hq.1 hd)
  calc
    _ ≤ (1+v/2)^2*(q*(1-q^m))^2 := mul_le_mul_of_nonneg_right
      (by nlinarith [sq_nonneg v]) (sq_nonneg _)
    _ = ((1+v/2)*(q*(1-q^m)))^2 := by rw [← mul_pow]
    _ ≤ _ := by nlinarith only [he,hj]

end Zolotarev.Book
