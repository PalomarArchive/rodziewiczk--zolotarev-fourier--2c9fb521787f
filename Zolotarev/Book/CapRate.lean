module
public import Zolotarev.Book.Scale
@[expose] public section

/-! Scale the two power bounds by N^(3/2). No exponential tilt or
separate tangency parameter is needed. -/
noncomputable section
namespace Zolotarev.Book
open Real Set MeasureTheory

open Caps
variable {N z a b : ℝ} {m : ℕ}

lemma cube_dilate (hN : 0 < N) (ha : 0 < a) (hb : 0 ≤ b) (h : 1 ≤ b^2*a^3) :
    cubeRate N ≤ b*cubeRate (N*a) := by
  apply le_of_sq_le_sq _ (mul_nonneg hb (cube_pos (mul_pos hN ha)).le)
  simp only [cubeRate,unitRate,mul_pow,div_pow,sq_sqrt hN.le,sq_sqrt (mul_pos hN ha).le,
    sq_sqrt pi_pos.le]
  field_simp
  nlinarith only [h,mul_le_mul_of_nonneg_left h (pow_nonneg hN.le 3)]

lemma cube_shifts {x : ℝ} (hN : 0 < N) (hx : x ∈ Icc (0:ℝ) (1/14)) (he : N*x = 1/2) :
    cubeRate N ≤ (1-x)*cubeRate (N+1/2) ∧ cubeRate N ≤ (1+2*x)*cubeRate (N-1/2) := by
  have hh : 0 < 1-x := by linarith [hx.2]
  have hl := hx.1
  constructor
  · rw [show N+1/2=N*(1+x) by linarith only [he]]
    apply cube_dilate hN (by positivity) hh.le
    have hu : 0 ≤ 1-2*x-2*x^2 := by nlinarith [hx.2]
    linarith only [mul_nonneg hl hu,mul_nonneg (by positivity : 0 ≤ 1+x) (sq_nonneg (x^2))]
  · rw [show N-1/2=N*(1-x) by linarith only [he]]
    apply cube_dilate hN hh (by positivity)
    have hu : 0 ≤ 1-6*x+4*x^2 := by nlinarith [hx.2]
    linarith only [mul_nonneg hl hu,mul_nonneg hh.le (sq_nonneg (x-2*x^2))]

lemma priced_power {c : ℝ} {W : ℝ → ℝ} (hc : Test d₀ c 2 (fun v => v^2*W v) bend)
    (hz : 0 < z) (hm : 12 ≤ m) :
    price (((m+2)/2)*z) W (curve bend z m) ≤ c/12 := by
  have hh := hc.powers hz hm
  have hu : 0 < (m+2:ℝ)/2 := by positivity
  have he := mul_le_mul_of_nonneg_left hh (cube_pos hu).le
  have hf := mul_le_mul_of_nonneg_left (moment2 m) hc.cp.le
  rw [show (√z)^(2+1) = z*√z by rw [pow_succ,sq_sqrt hz.le]] at he
  rw [price,cube_mul hu]
  change cubeRate ((m+2)/2)*(z*√z)*mass d₀ (fun v => v^2*W v) bend m z/3 ≤ _
  linarith only [he,hf]

lemma price_shift {M : ℝ} {W f : ℝ → ℝ} (hn : 0 < N) (hm : 0 < M) (hz : 0 < z)
    (hw : ∀ v, 0 ≤ v → 0 ≤ W v) (hf : ∀ v, 0 ≤ f v)
    (he : cubeRate N ≤ b*cubeRate M) :
    price (N*z) W f ≤ b*price (M*z) W f := by
  have hh : 0 ≤ ∫ v in Ioo (0:ℝ) d₀, v^2*W v*f v := by
    refine setIntegral_nonneg measurableSet_Ioo ?_
    intro v hv
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (hw v hv.1.le)) (hf _)
  rw [price,price,cube_mul hn,cube_mul hm]
  have h := mul_le_mul_of_nonneg_right he (mul_nonneg (by positivity : 0 ≤ z*√z) hh)
  linarith only [h]

lemma price_plain (hN : 0 < N) (hz : 0 < z) :
    price (N*z) lowWeight (heat (N*z)) ≤ 11/128 := by
  have he (v : ℝ) : v^2*lowWeight v*heat (N*z) v =
      (33/32)*(v^2*heat (N*z) v) := by unfold lowWeight;ring
  unfold price
  simp_rw [he]
  rw [integral_const_mul]
  have hs := second_le (mul_pos hN hz) (show 0 ≤ d₀ by norm_num [d₀])
  unfold heatSecond at hs
  linarith only [hs]

end Zolotarev.Book
