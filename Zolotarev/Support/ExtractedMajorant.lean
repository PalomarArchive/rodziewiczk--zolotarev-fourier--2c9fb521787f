module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.Tactic.LinearCombination
@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real

namespace BerryEsseen

/-- Normalized Fejér squared-sinc kernel `W(x) = (sin(π x) / (π x))^2` with `W(0) = 1`
(`sections/fourier.tex`, line 1919). -/
def fejerW (x : ℝ) : ℝ :=
  if x = 0 then 1 else (Real.sin (Real.pi * x) / (Real.pi * x)) ^ 2

/-- Imaginary-part coefficient `(1 - t) cot(π t) + 1 / π` of `2 K(t)` (`sections/fourier.tex`,
line 1912). -/
def prawitzCotReal (t : ℝ) : ℝ :=
  (1 - t) * (Real.cos (Real.pi * t) / Real.sin (Real.pi * t)) + 1 / Real.pi

/-- Beurling–Prawitz kernel `K(t) = (1 - t)/2 + (i/2)((1 - t) cot(π t) + 1/π)`
(`sections/fourier.tex`, line 1912). -/
def prawitzKernelK (t : ℝ) : ℂ :=
  (((1 - t) / 2 : ℝ) : ℂ) + (Complex.I / 2) * (prawitzCotReal t : ℂ)

/-- Doubled Prawitz kernel `K_2(t) = 2 K(t) = (1 - t) + i ((1 - t) cot(π t) + 1/π)`
(`sections/fourier.tex`, line 1941). -/
def prawitzKernelK2 (t : ℝ) : ℂ :=
  2 * prawitzKernelK t

theorem fejerW_zero : fejerW 0 = 1 := by
  simp [fejerW]

theorem fejerW_nonneg (x : ℝ) : 0 ≤ fejerW x := by
  unfold fejerW
  split_ifs
  · positivity
  · exact sq_nonneg _

theorem prawitzKernelK2_re (t : ℝ) :
    (prawitzKernelK2 t).re = 1 - t := by
  unfold prawitzKernelK2 prawitzKernelK
  simp
  ring

theorem prawitzKernelK2_im (t : ℝ) :
    (prawitzKernelK2 t).im = prawitzCotReal t := by
  unfold prawitzKernelK2 prawitzKernelK
  simp

/-! ## 1. Fejér squared-sinc kernel `fejerW` and trigonometric integrals -/

/-- `fejerW x` coincides with `Real.sinc (π * x) ^ 2` for every `x : ℝ`. -/
theorem fejerW_eq_sinc_sq (x : ℝ) :
    fejerW x = Real.sinc (Real.pi * x) ^ 2 := by
  unfold fejerW Real.sinc
  have hpi : Real.pi * x = 0 ↔ x = 0 := mul_eq_zero_iff_left Real.pi_ne_zero
  split_ifs with h1 h2 h2
  · ring
  · exact absurd (hpi.mpr h1) h2
  · exact absurd (hpi.mp h2) h1
  · rfl

@[fun_prop]
theorem continuous_fejerW : Continuous fejerW := by
  have heq : fejerW = fun x : ℝ => Real.sinc (Real.pi * x) ^ 2 := funext fejerW_eq_sinc_sq
  rw [heq]
  fun_prop

@[fun_prop]
theorem measurable_fejerW : Measurable fejerW :=
  continuous_fejerW.measurable

@[simp]
theorem fejerW_neg (x : ℝ) : fejerW (-x) = fejerW x := by
  rw [fejerW_eq_sinc_sq, fejerW_eq_sinc_sq, mul_neg, Real.sinc_neg]

theorem fejerW_le_one (x : ℝ) : fejerW x ≤ 1 := by
  rw [fejerW_eq_sinc_sq]
  have h := abs_le.mp (Real.abs_sinc_le_one (Real.pi * x))
  nlinarith

theorem fejerW_le_inv_pi_sq_mul_sq {x : ℝ} (hx : x ≠ 0) :
    fejerW x ≤ 1 / (Real.pi ^ 2 * x ^ 2) := by
  unfold fejerW
  simp only [hx, ↓reduceIte, div_pow, mul_pow]
  exact div_le_div_of_nonneg_right (Real.sin_sq_le_one (Real.pi * x)) (by positivity)

theorem fejerW_intCast {k : ℤ} (hk : k ≠ 0) : fejerW (k : ℝ) = 0 := by
  unfold fejerW
  have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  simp only [hk', ↓reduceIte]
  rw [mul_comm Real.pi (k : ℝ), Real.sin_int_mul_pi, zero_div, zero_pow two_ne_zero]

theorem sin_pi_mul_add_intCast_sq (x : ℝ) (k : ℤ) :
    Real.sin (Real.pi * (x + (k : ℝ))) ^ 2 = Real.sin (Real.pi * x) ^ 2 := by
  have hsplit : Real.pi * (x + (k : ℝ)) = Real.pi * x + (k : ℝ) * Real.pi := by ring
  rw [hsplit, Real.sin_add, Real.sin_int_mul_pi, mul_zero, add_zero, mul_pow]
  have hcs := Real.sin_sq_add_cos_sq ((k : ℝ) * Real.pi)
  rw [Real.sin_int_mul_pi] at hcs
  have hcos : Real.cos ((k : ℝ) * Real.pi) ^ 2 = 1 := by linarith
  rw [hcos, mul_one]

theorem fejerW_add_intCast_of_ne {x : ℝ} (k : ℤ) (hx : x + (k : ℝ) ≠ 0) :
    fejerW (x + (k : ℝ)) = Real.sin (Real.pi * x) ^ 2 / (Real.pi ^ 2 * (x + (k : ℝ)) ^ 2) := by
  unfold fejerW
  simp only [hx, ↓reduceIte, div_pow, sin_pi_mul_add_intCast_sq, mul_pow]

theorem fejerW_sub_intCast_of_ne {x : ℝ} (k : ℤ) (hx : x - (k : ℝ) ≠ 0) :
    fejerW (x - (k : ℝ)) = Real.sin (Real.pi * x) ^ 2 / (Real.pi ^ 2 * (x - (k : ℝ)) ^ 2) := by
  have hx' : x + ((-k : ℤ) : ℝ) ≠ 0 := by
    simpa [sub_eq_add_neg] using hx
  simpa [sub_eq_add_neg] using fejerW_add_intCast_of_ne (-k) hx'

/-- Trigonometric integral identity `W(x) = 2 ∫_0^1 (1 - t) cos(2 π t x) dt`
(`sections/fourier.tex`, line 1927). -/
theorem fejerW_eq_two_mul_intervalIntegral (x : ℝ) :
    fejerW x = 2 * ∫ t in (0 : ℝ)..1, (1 - t) * Real.cos (2 * Real.pi * t * x) := by
  by_cases hx : x = 0
  · subst hx
    simp only [fejerW_zero, mul_zero, Real.cos_zero, mul_one]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => s - s ^ 2 / 2) (1 - t) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
      have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) (2 * t ^ (2 - 1) / 2) t :=
        (hasDerivAt_pow 2 t).div_const 2
      exact (h1.sub h2).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Continuous.intervalIntegrable (by fun_prop) 0 1))]
    norm_num
  · unfold fejerW
    simp only [hx, ↓reduceIte]
    let ω : ℝ := 2 * Real.pi * x
    have hω : ω ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hx
    let F : ℝ → ℝ := fun t => (1 - t) * Real.sin (ω * t) / ω - Real.cos (ω * t) / ω ^ 2
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F ((1 - t) * Real.cos (2 * Real.pi * t * x)) t := by
      intro t _
      have hlin : HasDerivAt (fun s : ℝ => ω * s) ω t :=
        ((hasDerivAt_id t).const_mul ω).congr_deriv (by ring)
      have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
      have hsin : HasDerivAt (fun s : ℝ => Real.sin (ω * s)) (Real.cos (ω * t) * ω) t :=
        Real.hasDerivAt_sin (ω * t) |>.comp t hlin
      have hcos : HasDerivAt (fun s : ℝ => Real.cos (ω * s)) (-Real.sin (ω * t) * ω) t :=
        Real.hasDerivAt_cos (ω * t) |>.comp t hlin
      have hF := ((h1.mul hsin).div_const ω).sub (hcos.div_const (ω ^ 2))
      refine hF.congr_deriv ?_
      have harg : ω * t = 2 * Real.pi * t * x := by simp [ω]; ring
      rw [harg]
      field_simp [hω]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    simp only [F, sub_self, zero_mul, zero_div, zero_sub, mul_zero, Real.sin_zero, Real.cos_zero,
      mul_one]
    have h2sin : 1 - Real.cos ω = 2 * Real.sin (Real.pi * x) ^ 2 := by
      have hc := Real.cos_two_mul' (Real.pi * x)
      have hcs := Real.sin_sq_add_cos_sq (Real.pi * x)
      have hω' : ω = 2 * (Real.pi * x) := by simp [ω]; ring
      rw [hω', hc]
      linarith
    have hcalc : -(Real.cos ω / ω ^ 2) - -(1 / ω ^ 2) = (1 - Real.cos ω) / ω ^ 2 := by ring
    rw [hcalc, h2sin]
    simp only [ω]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi, hx]

/-- Open-interval version of `fejerW_eq_two_mul_intervalIntegral`. -/
theorem fejerW_eq_two_mul_integral_Ioo (x : ℝ) :
    fejerW x = 2 * ∫ t in Set.Ioo (0 : ℝ) 1, (1 - t) * Real.cos (2 * Real.pi * t * x) := by
  rw [fejerW_eq_two_mul_intervalIntegral,
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo]

/-- Trigonometric integral identity `2 x W(x) = (2 / π) ∫_0^1 sin(2 π t x) dt`
(`sections/fourier.tex`, line 1928). -/
theorem two_mul_mul_fejerW_eq_intervalIntegral (x : ℝ) :
    2 * x * fejerW x = (2 / Real.pi) * ∫ t in (0 : ℝ)..1, Real.sin (2 * Real.pi * t * x) := by
  by_cases hx : x = 0
  · subst hx
    simp
  · unfold fejerW
    simp only [hx, ↓reduceIte]
    let ω : ℝ := 2 * Real.pi * x
    have hω : ω ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hx
    let G : ℝ → ℝ := fun t => -Real.cos (ω * t) / ω
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt G (Real.sin (2 * Real.pi * t * x)) t := by
      intro t _
      have hlin : HasDerivAt (fun s : ℝ => ω * s) ω t :=
        ((hasDerivAt_id t).const_mul ω).congr_deriv (by ring)
      have hcos : HasDerivAt (fun s : ℝ => Real.cos (ω * s)) (-Real.sin (ω * t) * ω) t :=
        Real.hasDerivAt_cos (ω * t) |>.comp t hlin
      refine (hcos.neg.div_const ω).congr_deriv ?_
      have harg : ω * t = 2 * Real.pi * t * x := by simp [ω]; ring
      rw [harg]
      field_simp [hω]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    simp only [G, mul_one, mul_zero, Real.cos_zero]
    have h2sin : 1 - Real.cos ω = 2 * Real.sin (Real.pi * x) ^ 2 := by
      have hc := Real.cos_two_mul' (Real.pi * x)
      have hcs := Real.sin_sq_add_cos_sq (Real.pi * x)
      have hω' : ω = 2 * (Real.pi * x) := by simp [ω]; ring
      rw [hω', hc]
      linarith
    have hcalc : -Real.cos ω / ω - (-1 / ω) = (1 - Real.cos ω) / ω := by ring
    rw [hcalc, h2sin]
    simp only [ω]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi, hx]

/-- Open-interval version of `two_mul_mul_fejerW_eq_intervalIntegral`. -/
theorem two_mul_mul_fejerW_eq_integral_Ioo (x : ℝ) :
    2 * x * fejerW x = (2 / Real.pi) * ∫ t in Set.Ioo (0 : ℝ) 1, Real.sin (2 * Real.pi * t * x) := by
  rw [two_mul_mul_fejerW_eq_intervalIntegral,
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo]

/-! ## 2. Cosecant-squared partial-fraction series and `fejerW` partition of unity -/

/-- Elementary telescoping proof of `Summable (fun n : ℕ => 1 / (n + 1)^2)`. -/
theorem summable_inv_nat_add_one_sq :
    Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
  suffices h2 : Summable (fun n : ℕ => 1 / ((n : ℝ) + 2) ^ 2) by
    rw [← summable_nat_add_iff 1]
    refine h2.congr fun n => ?_
    push_cast
    ring
  refine summable_of_sum_range_le (c := 1) (fun n => by positivity) fun N => ?_
  calc
    (∑ n ∈ Finset.range N, 1 / ((n : ℝ) + 2) ^ 2)
        ≤ ∑ n ∈ Finset.range N, (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) := by
          refine Finset.sum_le_sum fun n _ => ?_
          have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          have hsub : 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) =
              1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
            field_simp [hn1.ne', hn2.ne']
            ring
          rw [hsub]
          exact one_div_le_one_div_of_le (mul_pos hn1 hn2) (by nlinarith)
    _ = 1 - 1 / ((N : ℝ) + 1) := by
          induction N with
          | zero => simp
          | succ m ih =>
              rw [Finset.sum_range_succ, ih]
              push_cast
              ring
    _ ≤ 1 := by
          have hpos : (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) := by positivity
          linarith

theorem summable_inv_add_nat_sq (x : ℝ) :
    Summable (fun n : ℕ => 1 / (x + ((n : ℝ) + 1)) ^ 2) := by
  set M : ℕ := Nat.ceil |x| + 1
  rw [← summable_nat_add_iff M]
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    summable_inv_nat_add_one_sq
  have hM : |x| ≤ (Nat.ceil |x| : ℝ) := Nat.le_ceil |x|
  have hxneg : -|x| ≤ x := neg_abs_le x
  have hge : (n : ℝ) + 1 ≤ x + (((n + M : ℕ) : ℝ) + 1) := by
    simp only [M, Nat.cast_add, Nat.cast_one]
    linarith
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  exact one_div_le_one_div_of_le (pow_pos hpos 2) (pow_le_pow_left₀ hpos.le hge 2)

theorem summable_inv_sub_nat_sq (x : ℝ) :
    Summable (fun n : ℕ => 1 / (x - ((n : ℝ) + 1)) ^ 2) := by
  refine (summable_inv_add_nat_sq (-x)).congr fun n => ?_
  ring

theorem summable_fejerW_add_nat (x : ℝ) :
    Summable (fun n : ℕ => fejerW (x + ((n : ℝ) + 1))) := by
  set M : ℕ := Nat.ceil |x| + 1
  rw [← summable_nat_add_iff M]
  refine Summable.of_nonneg_of_le (fun n => fejerW_nonneg _) (fun n => ?_)
    ((summable_inv_add_nat_sq x).comp_injective (add_left_injective M) |>.mul_left
      (1 / Real.pi ^ 2))
  have hM : |x| ≤ (Nat.ceil |x| : ℝ) := Nat.le_ceil |x|
  have hxneg : -|x| ≤ x := neg_abs_le x
  have hpos : 0 < x + (((n + M : ℕ) : ℝ) + 1) := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    simp only [M, Nat.cast_add, Nat.cast_one]
    linarith
  calc
    fejerW (x + (((n + M : ℕ) : ℝ) + 1))
        ≤ 1 / (Real.pi ^ 2 * (x + (((n + M : ℕ) : ℝ) + 1)) ^ 2) :=
          fejerW_le_inv_pi_sq_mul_sq hpos.ne'
    _ = (1 / Real.pi ^ 2) * (1 / (x + (((n + M : ℕ) : ℝ) + 1)) ^ 2) :=
          one_div_mul_one_div (Real.pi ^ 2) _ |>.symm

theorem summable_fejerW_sub_nat (x : ℝ) :
    Summable (fun n : ℕ => fejerW (x - ((n : ℝ) + 1))) := by
  refine (summable_fejerW_add_nat (-x)).congr fun n => ?_
  rw [← fejerW_neg]
  ring_nf

theorem summable_fejerW_sub_fejerW (x : ℝ) :
    Summable (fun n : ℕ => fejerW (x - ((n : ℝ) + 1)) - fejerW (x + ((n : ℝ) + 1))) :=
  (summable_fejerW_sub_nat x).sub (summable_fejerW_add_nat x)

theorem summable_fejerW_add_int (x : ℝ) :
    Summable (fun k : ℤ => fejerW (x + (k : ℝ))) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · rw [← summable_nat_add_iff 1]
    simpa [Nat.cast_add, Nat.cast_one, add_assoc] using summable_fejerW_add_nat x
  · rw [← summable_nat_add_iff 1]
    refine (summable_fejerW_sub_nat x).congr fun n => ?_
    push_cast
    ring_nf

theorem inv_sq_le_inv_sin_sq {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    1 / θ ^ 2 ≤ 1 / Real.sin θ ^ 2 :=
  one_div_le_one_div_of_le (sq_pos_of_ne_zero hsin) Real.sin_sq_le_sq

theorem inv_sin_sq_le_one_add_inv_sq {θ : ℝ} (h0 : θ ≠ 0) (hpi : |θ| < Real.pi / 2) :
    1 / Real.sin θ ^ 2 ≤ 1 + 1 / θ ^ 2 := by
  have hsinc_pos : 0 < Real.sinc θ := Real.sinc_pos (by linarith [Real.pi_pos])
  have hsin_ne : Real.sin θ ≠ 0 := by
    rw [Real.sinc_of_ne_zero h0] at hsinc_pos
    exact fun h => by simp [h] at hsinc_pos
  have hcos_nn : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [(abs_lt.mp hpi).1], (abs_lt.mp hpi).2.le⟩
  have hcs := Real.cos_le_sinc hpi
  rw [Real.sinc_of_ne_zero h0] at hcs
  have hsq : Real.cos θ ^ 2 ≤ (Real.sin θ / θ) ^ 2 :=
    pow_le_pow_left₀ hcos_nn hcs 2
  rw [div_pow] at hsq
  have hid : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  rw [hid] at hsq
  have hsin_pos : 0 < Real.sin θ ^ 2 := sq_pos_of_ne_zero hsin_ne
  rw [div_le_iff₀ hsin_pos]
  calc
    (1 : ℝ) = Real.sin θ ^ 2 + (1 - Real.sin θ ^ 2) := by ring
    _ ≤ Real.sin θ ^ 2 + Real.sin θ ^ 2 / θ ^ 2 := by linarith
    _ = (1 + 1 / θ ^ 2) * Real.sin θ ^ 2 := by ring

theorem inv_sin_two_mul_sq {α : ℝ} (h : Real.sin (2 * α) ≠ 0) :
    1 / Real.sin (2 * α) ^ 2 =
      (1 / 4 : ℝ) * (1 / Real.sin α ^ 2 + 1 / Real.sin (α + Real.pi / 2) ^ 2) := by
  have h2 : Real.sin (2 * α) = 2 * Real.sin α * Real.cos α := Real.sin_two_mul α
  rw [h2] at h ⊢
  have hsin : Real.sin α ≠ 0 := fun hs => h (by simp [hs])
  have hcos : Real.cos α ≠ 0 := fun hc => h (by simp [hc])
  rw [Real.sin_add_pi_div_two]
  have hid := Real.sin_sq_add_cos_sq α
  field_simp [hsin, hcos]
  linarith

theorem dyadic_csc_sq_sum {y : ℝ} (hy : ∀ k : ℤ, y ≠ (k : ℝ)) (N : ℕ) :
    1 / Real.sin (Real.pi * y) ^ 2 =
      (1 / (4 : ℝ) ^ N) *
        ∑ j ∈ Finset.range (2 ^ N),
          1 / Real.sin (Real.pi * ((y + (j : ℝ)) / (2 : ℝ) ^ N)) ^ 2 := by
  induction N with
  | zero => simp
  | succ m ih =>
      rw [ih]
      have hstep :
          ∀ j ∈ Finset.range (2 ^ m),
            1 / Real.sin (Real.pi * ((y + (j : ℝ)) / (2 : ℝ) ^ m)) ^ 2 =
              (1 / 4 : ℝ) *
                (1 / Real.sin (Real.pi * ((y + (j : ℝ)) / (2 : ℝ) ^ (m + 1))) ^ 2 +
                  1 / Real.sin (Real.pi * ((y + ((2 ^ m + j : ℕ) : ℝ)) / (2 : ℝ) ^ (m + 1))) ^ 2) := by
        intro j _
        set α : ℝ := Real.pi * ((y + (j : ℝ)) / (2 : ℝ) ^ (m + 1))
        have h2α : 2 * α = Real.pi * ((y + (j : ℝ)) / (2 : ℝ) ^ m) := by
          simp only [α, pow_succ]
          ring
        have hshift : α + Real.pi / 2 =
            Real.pi * ((y + ((2 ^ m + j : ℕ) : ℝ)) / (2 : ℝ) ^ (m + 1)) := by
          simp only [α, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
          field_simp
          ring
        have hne : Real.sin (2 * α) ≠ 0 := by
          rw [h2α, Real.sin_ne_zero_iff]
          intro k hk
          have hpi : (y + (j : ℝ)) / (2 : ℝ) ^ m = (k : ℝ) :=
            mul_left_cancel₀ Real.pi_ne_zero (by linarith)
          have hpow : ((2 : ℝ) ^ m) ≠ 0 := by positivity
          have hy_eq : y = (((k * (2 : ℤ) ^ m - (j : ℤ)) : ℤ) : ℝ) := by
            rw [div_eq_iff hpow] at hpi
            push_cast
            linarith
          exact hy _ hy_eq
        rw [← h2α, inv_sin_two_mul_sq hne, hshift]
      have h2m : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
      rw [h2m, Finset.sum_range_add, Finset.sum_congr rfl hstep, ← Finset.mul_sum,
        Finset.sum_add_distrib]
      simp only [pow_succ]
      ring

/-- Hofbauer's elementary cosecant-squared expansion on `(0, 1)`. -/
theorem cosecant_sq_series_Ioo {y : ℝ} (hy : y ∈ Set.Ioo 0 1) :
    1 / y ^ 2 +
        (∑' n : ℕ, (1 / (y - ((n : ℝ) + 1)) ^ 2 + 1 / (y + ((n : ℝ) + 1)) ^ 2)) =
      Real.pi ^ 2 / Real.sin (Real.pi * y) ^ 2 := by
  have hy_not_int : ∀ k : ℤ, y ≠ (k : ℝ) := by
    intro k hk
    rcases le_or_gt k 0 with hk0 | hk0
    · have : (k : ℝ) ≤ 0 := Int.cast_nonpos.mpr hk0
      linarith [hy.1]
    · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
      linarith [hy.2]
  let S : ℕ → ℝ := fun M =>
    1 / y ^ 2 +
      (∑ j ∈ Finset.range M, 1 / (y + ((j : ℝ) + 1)) ^ 2) +
      (∑ j ∈ Finset.range (M + 1), 1 / (y - ((j : ℝ) + 1)) ^ 2)
  have hS_lim : Tendsto S atTop
      (𝓝 (1 / y ^ 2 +
        (∑' n : ℕ, (1 / (y - ((n : ℝ) + 1)) ^ 2 + 1 / (y + ((n : ℝ) + 1)) ^ 2)))) := by
    have h1 := (summable_inv_add_nat_sq y).hasSum.tendsto_sum_nat
    have h2 : Tendsto (fun M : ℕ => ∑ j ∈ Finset.range (M + 1), 1 / (y - ((j : ℝ) + 1)) ^ 2)
        atTop (𝓝 (∑' n : ℕ, 1 / (y - ((n : ℝ) + 1)) ^ 2)) :=
      ((summable_inv_sub_nat_sq y).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    have hsum := ((tendsto_const_nhds (x := 1 / y ^ 2)).add h1).add h2
    rw [Summable.tsum_add (summable_inv_sub_nat_sq y) (summable_inv_add_nat_sq y)]
    have htarget :
        1 / y ^ 2 + ((∑' n : ℕ, 1 / (y - ((n : ℝ) + 1)) ^ 2) +
            ∑' n : ℕ, 1 / (y + ((n : ℝ) + 1)) ^ 2) =
          1 / y ^ 2 + (∑' n : ℕ, 1 / (y + ((n : ℝ) + 1)) ^ 2) +
            ∑' n : ℕ, 1 / (y - ((n : ℝ) + 1)) ^ 2 := by ring
    rw [htarget]
    exact hsum
  have hpow_atTop : Tendsto (fun N : ℕ => 2 ^ N - 1) atTop atTop := by
    refine tendsto_atTop_mono (fun N => ?_) tendsto_id
    dsimp only [id_eq]
    have hlt : N < 2 ^ N := Nat.lt_two_pow_self
    omega
  have hS_subseq := hS_lim.comp hpow_atTop
  have h_squeeze : ∀ N : ℕ,
      S (2 ^ N - 1) ≤ Real.pi ^ 2 / Real.sin (Real.pi * y) ^ 2 ∧
        Real.pi ^ 2 / Real.sin (Real.pi * y) ^ 2 ≤ S (2 ^ N - 1) + Real.pi ^ 2 / (2 : ℝ) ^ (N + 1) := by
    intro N
    have hdyad : Real.pi ^ 2 * (1 / Real.sin (Real.pi * y) ^ 2) =
        Real.pi ^ 2 * ((1 / (4 : ℝ) ^ (N + 1)) *
          ∑ j ∈ Finset.range (2 ^ (N + 1)),
            1 / Real.sin (Real.pi * ((y + (j : ℝ)) / (2 : ℝ) ^ (N + 1))) ^ 2) :=
      congrArg (Real.pi ^ 2 * ·) (dyadic_csc_sq_sum hy_not_int (N + 1))
    have h2N : 2 ^ (N + 1) = 2 ^ N + 2 ^ N := by ring
    rw [div_eq_mul_one_div (Real.pi ^ 2), hdyad, h2N, Finset.sum_range_add]
    have hreflect :
        (∑ j ∈ Finset.range (2 ^ N),
            1 / Real.sin (Real.pi * ((y + ((2 ^ N + j : ℕ) : ℝ)) / (2 : ℝ) ^ (N + 1))) ^ 2) =
          ∑ n ∈ Finset.range (2 ^ N),
            1 / Real.sin (Real.pi * ((y - ((n : ℝ) + 1)) / (2 : ℝ) ^ (N + 1))) ^ 2 := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn_lt : n < 2 ^ N := Finset.mem_range.mp hn
      have hidx : 2 ^ N + (2 ^ N - 1 - n) = 2 ^ (N + 1) - (n + 1) := by omega
      rw [hidx]
      have hcast : ((2 ^ (N + 1) - (n + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (N + 1) - ((n : ℝ) + 1) := by
        have hle : n + 1 ≤ 2 ^ (N + 1) := by omega
        rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
      rw [hcast]
      have harg : Real.pi * ((y + ((2 : ℝ) ^ (N + 1) - ((n : ℝ) + 1))) / (2 : ℝ) ^ (N + 1)) =
          Real.pi * ((y - ((n : ℝ) + 1)) / (2 : ℝ) ^ (N + 1)) + Real.pi := by
        have hpow_ne : ((2 : ℝ) ^ (N + 1)) ≠ 0 := by positivity
        field_simp [hpow_ne]
        ring
      rw [harg, Real.sin_add_pi, neg_sq]
    rw [hreflect]
    have h_pos_term : ∀ j ∈ Finset.range (2 ^ N),
        (4 : ℝ) ^ (N + 1) / (Real.pi ^ 2 * (y + (j : ℝ)) ^ 2) ≤
          1 / Real.sin (Real.pi * ((y + (j : ℝ)) / (2 : ℝ) ^ (N + 1))) ^ 2 ∧
        1 / Real.sin (Real.pi * ((y + (j : ℝ)) / (2 : ℝ) ^ (N + 1))) ^ 2 ≤
          1 + (4 : ℝ) ^ (N + 1) / (Real.pi ^ 2 * (y + (j : ℝ)) ^ 2) := by
      intro j hj
      have hj_nn : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      set θ : ℝ := Real.pi * ((y + (j : ℝ)) / (2 : ℝ) ^ (N + 1))
      have hθ_pos : 0 < θ := by
        simp only [θ]
        have : 0 < y + (j : ℝ) := by linarith [hy.1]
        positivity
      have hθ_lt : θ < Real.pi / 2 := by
        simp only [θ]
        have hlt : y + (j : ℝ) < (2 : ℝ) ^ N := by
          have hj_le : j + 1 ≤ 2 ^ N := Finset.mem_range.mp hj
          have : (j : ℝ) + 1 ≤ (2 : ℝ) ^ N := by exact_mod_cast hj_le
          linarith [hy.2]
        have hdiv : (y + (j : ℝ)) / (2 : ℝ) ^ (N + 1) < 1 / 2 := by
          rw [pow_succ, div_lt_iff₀ (by positivity)]
          linarith
        nlinarith [Real.pi_pos]
      have hsin_pos : 0 < Real.sin θ :=
        Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
      have h1 := inv_sq_le_inv_sin_sq hsin_pos.ne'
      have h2 := inv_sin_sq_le_one_add_inv_sq hθ_pos.ne' (by rw [abs_of_pos hθ_pos]; exact hθ_lt)
      have hθ_sq : 1 / θ ^ 2 = (4 : ℝ) ^ (N + 1) / (Real.pi ^ 2 * (y + (j : ℝ)) ^ 2) := by
        simp only [θ]
        have hpow_eq : ((2 : ℝ) ^ (N + 1)) ^ 2 = (4 : ℝ) ^ (N + 1) := by
          rw [← pow_mul, mul_comm, pow_mul]
          norm_num
        have hyj : y + (j : ℝ) ≠ 0 := by linarith [hy.1]
        have hpow2 : ((2 : ℝ) ^ (N + 1)) ≠ 0 := by positivity
        field_simp [Real.pi_ne_zero, hyj, hpow2]
        linarith
      rw [← hθ_sq]
      exact ⟨h1, h2⟩
    have h_neg_term : ∀ n ∈ Finset.range (2 ^ N),
        (4 : ℝ) ^ (N + 1) / (Real.pi ^ 2 * (y - ((n : ℝ) + 1)) ^ 2) ≤
          1 / Real.sin (Real.pi * ((y - ((n : ℝ) + 1)) / (2 : ℝ) ^ (N + 1))) ^ 2 ∧
        1 / Real.sin (Real.pi * ((y - ((n : ℝ) + 1)) / (2 : ℝ) ^ (N + 1))) ^ 2 ≤
          1 + (4 : ℝ) ^ (N + 1) / (Real.pi ^ 2 * (y - ((n : ℝ) + 1)) ^ 2) := by
      intro n hn
      have hn_le : (n : ℝ) + 1 ≤ (2 : ℝ) ^ N := by
        have : n + 1 ≤ 2 ^ N := Finset.mem_range.mp hn
        exact_mod_cast this
      have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      set θ : ℝ := Real.pi * ((y - ((n : ℝ) + 1)) / (2 : ℝ) ^ (N + 1))
      have hθ_neg : θ < 0 := by
        simp only [θ]
        have hneg : y - ((n : ℝ) + 1) < 0 := by linarith [hy.2]
        exact mul_neg_of_pos_of_neg Real.pi_pos (div_neg_of_neg_of_pos hneg (by positivity))
      have hθ_gt : -(Real.pi / 2) < θ := by
        simp only [θ]
        have hgt : -((2 : ℝ) ^ N) < y - ((n : ℝ) + 1) := by linarith [hy.1]
        have hdiv : -(1 / 2 : ℝ) < (y - ((n : ℝ) + 1)) / (2 : ℝ) ^ (N + 1) := by
          rw [pow_succ, lt_div_iff₀ (by positivity)]
          linarith
        nlinarith [Real.pi_pos]
      have hθ_abs : |θ| < Real.pi / 2 := abs_lt.mpr ⟨hθ_gt, by linarith [Real.pi_pos]⟩
      have hsin_ne : Real.sin θ ≠ 0 := by
        have hpos : 0 < Real.sin (-θ) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
        rw [Real.sin_neg] at hpos
        linarith
      have h1 := inv_sq_le_inv_sin_sq hsin_ne
      have h2 := inv_sin_sq_le_one_add_inv_sq hθ_neg.ne hθ_abs
      have hθ_sq : 1 / θ ^ 2 = (4 : ℝ) ^ (N + 1) / (Real.pi ^ 2 * (y - ((n : ℝ) + 1)) ^ 2) := by
        simp only [θ]
        have hpow_eq : ((2 : ℝ) ^ (N + 1)) ^ 2 = (4 : ℝ) ^ (N + 1) := by
          rw [← pow_mul, mul_comm, pow_mul]
          norm_num
        have hyn : y - ((n : ℝ) + 1) ≠ 0 := by linarith [hy.2]
        have hpow2 : ((2 : ℝ) ^ (N + 1)) ≠ 0 := by positivity
        field_simp [Real.pi_ne_zero, hyn, hpow2]
        linarith
      rw [← hθ_sq]
      exact ⟨h1, h2⟩
    have hS_split :
        Real.pi ^ 2 * ((1 / (4 : ℝ) ^ (N + 1)) *
          ((∑ j ∈ Finset.range (2 ^ N), (4 : ℝ) ^ (N + 1) / (Real.pi ^ 2 * (y + (j : ℝ)) ^ 2)) +
           (∑ n ∈ Finset.range (2 ^ N), (4 : ℝ) ^ (N + 1) / (Real.pi ^ 2 * (y - ((n : ℝ) + 1)) ^ 2)))) =
        S (2 ^ N - 1) := by
      have h2N_pos : 1 ≤ 2 ^ N := Nat.one_le_pow N 2 (by norm_num)
      have h2N_eq : 2 ^ N = (2 ^ N - 1) + 1 := (Nat.sub_add_cancel h2N_pos).symm
      conv_lhs =>
        arg 2; arg 2; arg 1
        rw [h2N_eq, Finset.sum_range_succ']
      conv_lhs =>
        arg 2; arg 2; arg 2
        rw [h2N_eq]
      simp only [S, Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
      have h4_ne : ((4 : ℝ) ^ (N + 1)) ≠ 0 := by positivity
      have hpi2_ne : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
      have hsimp1 : ∀ k : ℕ,
          Real.pi ^ 2 * ((1 / (4 : ℝ) ^ (N + 1)) *
            ((4 : ℝ) ^ (N + 1) / (Real.pi ^ 2 * (y + ((k : ℝ) + 1)) ^ 2))) =
          1 / (y + ((k : ℝ) + 1)) ^ 2 := fun k => by field_simp [h4_ne, hpi2_ne]
      have hsimp0 :
          Real.pi ^ 2 * ((1 / (4 : ℝ) ^ (N + 1)) *
            ((4 : ℝ) ^ (N + 1) / (Real.pi ^ 2 * y ^ 2))) = 1 / y ^ 2 := by
        field_simp [h4_ne, hpi2_ne]
      have hsimp2 : ∀ k : ℕ,
          Real.pi ^ 2 * ((1 / (4 : ℝ) ^ (N + 1)) *
            ((4 : ℝ) ^ (N + 1) / (Real.pi ^ 2 * (y - ((k : ℝ) + 1)) ^ 2))) =
          1 / (y - ((k : ℝ) + 1)) ^ 2 := fun k => by field_simp [h4_ne, hpi2_ne]
      calc
        Real.pi ^ 2 * ((1 / (4 : ℝ) ^ (N + 1)) *
            (((∑ x ∈ Finset.range (2 ^ N - 1),
                (4 : ℝ) ^ (N + 1) / (Real.pi ^ 2 * (y + ((x : ℝ) + 1)) ^ 2)) +
              (4 : ℝ) ^ (N + 1) / (Real.pi ^ 2 * y ^ 2)) +
            ∑ x ∈ Finset.range (2 ^ N - 1 + 1),
              (4 : ℝ) ^ (N + 1) / (Real.pi ^ 2 * (y - ((x : ℝ) + 1)) ^ 2)))
            = (∑ x ∈ Finset.range (2 ^ N - 1),
                Real.pi ^ 2 * ((1 / (4 : ℝ) ^ (N + 1)) *
                  ((4 : ℝ) ^ (N + 1) / (Real.pi ^ 2 * (y + ((x : ℝ) + 1)) ^ 2)))) +
              Real.pi ^ 2 * ((1 / (4 : ℝ) ^ (N + 1)) *
                ((4 : ℝ) ^ (N + 1) / (Real.pi ^ 2 * y ^ 2))) +
              (∑ x ∈ Finset.range (2 ^ N - 1 + 1),
                Real.pi ^ 2 * ((1 / (4 : ℝ) ^ (N + 1)) *
                  ((4 : ℝ) ^ (N + 1) / (Real.pi ^ 2 * (y - ((x : ℝ) + 1)) ^ 2)))) := by
                rw [mul_add, mul_add, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum,
                  Finset.mul_sum, Finset.mul_sum]
        _ = (∑ x ∈ Finset.range (2 ^ N - 1), 1 / (y + ((x : ℝ) + 1)) ^ 2) +
              1 / y ^ 2 +
              (∑ x ∈ Finset.range (2 ^ N - 1 + 1), 1 / (y - ((x : ℝ) + 1)) ^ 2) := by
                simp only [hsimp1, hsimp0, hsimp2]
        _ = 1 / y ^ 2 +
              (∑ j ∈ Finset.range (2 ^ N - 1), 1 / (y + ((j : ℝ) + 1)) ^ 2) +
              (∑ j ∈ Finset.range (2 ^ N - 1 + 1), 1 / (y - ((j : ℝ) + 1)) ^ 2) := by ring
    have hlow_sum :
        (∑ j ∈ Finset.range (2 ^ N), (4 : ℝ) ^ (N + 1) / (Real.pi ^ 2 * (y + (j : ℝ)) ^ 2)) +
          (∑ n ∈ Finset.range (2 ^ N), (4 : ℝ) ^ (N + 1) / (Real.pi ^ 2 * (y - ((n : ℝ) + 1)) ^ 2)) ≤
        (∑ j ∈ Finset.range (2 ^ N),
            1 / Real.sin (Real.pi * ((y + (j : ℝ)) / (2 : ℝ) ^ (N + 1))) ^ 2) +
          (∑ n ∈ Finset.range (2 ^ N),
            1 / Real.sin (Real.pi * ((y - ((n : ℝ) + 1)) / (2 : ℝ) ^ (N + 1))) ^ 2) :=
      add_le_add (Finset.sum_le_sum fun j hj => (h_pos_term j hj).1)
        (Finset.sum_le_sum fun n hn => (h_neg_term n hn).1)
    have hhigh_sum :
        (∑ j ∈ Finset.range (2 ^ N),
            1 / Real.sin (Real.pi * ((y + (j : ℝ)) / (2 : ℝ) ^ (N + 1))) ^ 2) +
          (∑ n ∈ Finset.range (2 ^ N),
            1 / Real.sin (Real.pi * ((y - ((n : ℝ) + 1)) / (2 : ℝ) ^ (N + 1))) ^ 2) ≤
        (2 : ℝ) * (2 : ℝ) ^ N +
          ((∑ j ∈ Finset.range (2 ^ N), (4 : ℝ) ^ (N + 1) / (Real.pi ^ 2 * (y + (j : ℝ)) ^ 2)) +
            (∑ n ∈ Finset.range (2 ^ N), (4 : ℝ) ^ (N + 1) / (Real.pi ^ 2 * (y - ((n : ℝ) + 1)) ^ 2))) := by
      calc
        _ ≤ (∑ j ∈ Finset.range (2 ^ N),
              (1 + (4 : ℝ) ^ (N + 1) / (Real.pi ^ 2 * (y + (j : ℝ)) ^ 2))) +
            (∑ n ∈ Finset.range (2 ^ N),
              (1 + (4 : ℝ) ^ (N + 1) / (Real.pi ^ 2 * (y - ((n : ℝ) + 1)) ^ 2))) :=
          add_le_add (Finset.sum_le_sum fun j hj => (h_pos_term j hj).2)
            (Finset.sum_le_sum fun n hn => (h_neg_term n hn).2)
        _ = (2 : ℝ) * (2 : ℝ) ^ N +
            ((∑ j ∈ Finset.range (2 ^ N), (4 : ℝ) ^ (N + 1) / (Real.pi ^ 2 * (y + (j : ℝ)) ^ 2)) +
              (∑ n ∈ Finset.range (2 ^ N), (4 : ℝ) ^ (N + 1) / (Real.pi ^ 2 * (y - ((n : ℝ) + 1)) ^ 2))) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          simp [Finset.sum_const, nsmul_eq_mul]
          ring
    have hfac_nn : 0 ≤ Real.pi ^ 2 * (1 / (4 : ℝ) ^ (N + 1)) := by positivity
    constructor
    · calc
        S (2 ^ N - 1) = Real.pi ^ 2 * ((1 / (4 : ℝ) ^ (N + 1)) *
            ((∑ j ∈ Finset.range (2 ^ N), (4 : ℝ) ^ (N + 1) / (Real.pi ^ 2 * (y + (j : ℝ)) ^ 2)) +
             (∑ n ∈ Finset.range (2 ^ N), (4 : ℝ) ^ (N + 1) / (Real.pi ^ 2 * (y - ((n : ℝ) + 1)) ^ 2)))) :=
          hS_split.symm
        _ ≤ Real.pi ^ 2 * ((1 / (4 : ℝ) ^ (N + 1)) *
            ((∑ j ∈ Finset.range (2 ^ N),
                1 / Real.sin (Real.pi * ((y + (j : ℝ)) / (2 : ℝ) ^ (N + 1))) ^ 2) +
              (∑ n ∈ Finset.range (2 ^ N),
                1 / Real.sin (Real.pi * ((y - ((n : ℝ) + 1)) / (2 : ℝ) ^ (N + 1))) ^ 2))) := by
          nlinarith
    · have herr :
          Real.pi ^ 2 * ((1 / (4 : ℝ) ^ (N + 1)) * ((2 : ℝ) * (2 : ℝ) ^ N)) =
            Real.pi ^ 2 / (2 : ℝ) ^ (N + 1) := by
        have h4 : (4 : ℝ) ^ (N + 1) = (2 : ℝ) ^ (N + 1) * ((2 : ℝ) * (2 : ℝ) ^ N) := by
          calc
            (4 : ℝ) ^ (N + 1) = ((2 : ℝ) * 2) ^ (N + 1) := by norm_num
            _ = (2 : ℝ) ^ (N + 1) * (2 : ℝ) ^ (N + 1) := mul_pow 2 2 (N + 1)
            _ = (2 : ℝ) ^ (N + 1) * ((2 : ℝ) * (2 : ℝ) ^ N) := by rw [pow_succ']
        rw [h4]
        have h2a : ((2 : ℝ) ^ (N + 1)) ≠ 0 := by positivity
        have h2b : ((2 : ℝ) * (2 : ℝ) ^ N) ≠ 0 := by positivity
        field_simp [h2a, h2b]
      calc
        Real.pi ^ 2 * ((1 / (4 : ℝ) ^ (N + 1)) *
            ((∑ j ∈ Finset.range (2 ^ N),
                1 / Real.sin (Real.pi * ((y + (j : ℝ)) / (2 : ℝ) ^ (N + 1))) ^ 2) +
              (∑ n ∈ Finset.range (2 ^ N),
                1 / Real.sin (Real.pi * ((y - ((n : ℝ) + 1)) / (2 : ℝ) ^ (N + 1))) ^ 2)))
            ≤ Real.pi ^ 2 * ((1 / (4 : ℝ) ^ (N + 1)) *
                ((2 : ℝ) * (2 : ℝ) ^ N +
                  ((∑ j ∈ Finset.range (2 ^ N), (4 : ℝ) ^ (N + 1) / (Real.pi ^ 2 * (y + (j : ℝ)) ^ 2)) +
                    (∑ n ∈ Finset.range (2 ^ N), (4 : ℝ) ^ (N + 1) / (Real.pi ^ 2 * (y - ((n : ℝ) + 1)) ^ 2))))) := by
              nlinarith
        _ = S (2 ^ N - 1) + Real.pi ^ 2 / (2 : ℝ) ^ (N + 1) := by
              linear_combination hS_split + herr
  have herr_tendsto : Tendsto (fun N : ℕ => Real.pi ^ 2 / (2 : ℝ) ^ (N + 1)) atTop (𝓝 0) := by
    have hgeom : Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have heq : (fun N : ℕ => Real.pi ^ 2 / (2 : ℝ) ^ (N + 1)) =
        fun N : ℕ => (Real.pi ^ 2 / 2) * (1 / 2 : ℝ) ^ N := by
      funext N
      rw [pow_succ, one_div_pow]
      ring
    rw [heq]
    simpa using hgeom.const_mul (Real.pi ^ 2 / 2)
  have hupper_lim := hS_subseq.add herr_tendsto
  rw [add_zero] at hupper_lim
  have hc_le := le_of_tendsto_of_tendsto hS_subseq tendsto_const_nhds
    (Eventually.of_forall fun N => (h_squeeze N).1)
  have hle_c := le_of_tendsto_of_tendsto tendsto_const_nhds hupper_lim
    (Eventually.of_forall fun N => (h_squeeze N).2)
  exact le_antisymm hc_le hle_c

theorem fejerW_add_tsum_sub_add_eq_tsum_int (x : ℝ) :
    fejerW x + (∑' n : ℕ, (fejerW (x - ((n : ℝ) + 1)) + fejerW (x + ((n : ℝ) + 1)))) =
      ∑' k : ℤ, fejerW (x + (k : ℝ)) := by
  rw [tsum_of_add_one_of_neg_add_one]
  · simp only [Int.cast_zero, add_zero, Int.cast_add, Int.cast_natCast, Int.cast_one,
      Int.cast_neg]
    rw [Summable.tsum_add (summable_fejerW_sub_nat x) (summable_fejerW_add_nat x)]
    have hsub : (∑' n : ℕ, fejerW (x + -(n + 1 : ℝ))) =
        ∑' n : ℕ, fejerW (x - ((n : ℝ) + 1)) := by
      refine tsum_congr fun n => ?_
      ring_nf
    rw [hsub]
    ring
  · simpa [Int.cast_add, Int.cast_natCast, Int.cast_one] using summable_fejerW_add_nat x
  · refine (summable_fejerW_sub_nat x).congr fun n => ?_
    push_cast
    ring_nf

/-- Integer-shift invariance of `∑'_{k : ℤ} fejerW (x + k)`. -/
theorem tsum_fejerW_add_int_periodic (x : ℝ) (m : ℤ) :
    (∑' k : ℤ, fejerW (x + (m : ℝ) + (k : ℝ))) = ∑' k : ℤ, fejerW (x + (k : ℝ)) := by
  rw [← (Equiv.addLeft m).tsum_eq (fun k : ℤ => fejerW (x + (k : ℝ)))]
  refine tsum_congr fun k => ?_
  simp [Int.cast_add, add_assoc]

/-- Partition of unity `∑'_{k : ℤ} W(x + k) = 1` for every real `x`. -/
theorem tsum_fejerW_add_int_eq_one (x : ℝ) :
    (∑' k : ℤ, fejerW (x + (k : ℝ))) = 1 := by
  set m : ℤ := ⌊x⌋
  set y : ℝ := x - (m : ℝ)
  have hx_eq : x = y + (m : ℝ) := by simp [y]
  rw [hx_eq, tsum_fejerW_add_int_periodic y m, ← fejerW_add_tsum_sub_add_eq_tsum_int]
  have hy0 : 0 ≤ y := Int.fract_nonneg x
  have hy1 : y < 1 := Int.fract_lt_one x
  rcases hy0.eq_or_lt with hy_zero | hy_pos
  · rw [← hy_zero, fejerW_zero]
    have hzero : ∀ n : ℕ,
        fejerW (0 - ((n : ℝ) + 1)) + fejerW (0 + ((n : ℝ) + 1)) = 0 := by
      intro n
      have h1 : (0 : ℝ) - ((n : ℝ) + 1) = ((-(n + 1 : ℤ) : ℤ) : ℝ) := by push_cast; ring
      have h2 : (0 : ℝ) + ((n : ℝ) + 1) = (((n + 1 : ℤ) : ℤ) : ℝ) := by push_cast; ring
      rw [h1, h2, fejerW_intCast (by omega), fejerW_intCast (by omega), add_zero]
    rw [tsum_congr hzero, tsum_zero, add_zero]
  · have hy_mem : y ∈ Set.Ioo 0 1 := ⟨hy_pos, hy1⟩
    have hcsc := cosecant_sq_series_Ioo hy_mem
    have hsin_pos : 0 < Real.sin (Real.pi * y) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hy_pos)
        (by nlinarith [Real.pi_pos])
    have hw0 : fejerW y = (Real.sin (Real.pi * y) ^ 2 / Real.pi ^ 2) * (1 / y ^ 2) := by
      unfold fejerW
      simp only [hy_pos.ne', ↓reduceIte, div_pow, mul_pow]
      rw [← div_div, div_eq_mul_one_div]
    have hwn : ∀ n : ℕ,
        fejerW (y - ((n : ℝ) + 1)) + fejerW (y + ((n : ℝ) + 1)) =
          (Real.sin (Real.pi * y) ^ 2 / Real.pi ^ 2) *
            (1 / (y - ((n : ℝ) + 1)) ^ 2 + 1 / (y + ((n : ℝ) + 1)) ^ 2) := by
      intro n
      have hn1 : y - (((n + 1 : ℤ) : ℤ) : ℝ) ≠ 0 := by
        push_cast
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      have hn2 : y + (((n + 1 : ℤ) : ℤ) : ℝ) ≠ 0 := by
        push_cast
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      have heq1 := fejerW_sub_intCast_of_ne (n + 1 : ℤ) hn1
      have heq2 := fejerW_add_intCast_of_ne (n + 1 : ℤ) hn2
      push_cast at heq1 heq2
      rw [heq1, heq2, ← div_div, ← div_div, div_eq_mul_one_div (_ / _),
        div_eq_mul_one_div (Real.sin (Real.pi * y) ^ 2 / Real.pi ^ 2), mul_add]
    rw [hw0, tsum_congr hwn, tsum_mul_left, ← mul_add, hcsc]
    have hpi2 : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
    have hsin2 : Real.sin (Real.pi * y) ^ 2 ≠ 0 := pow_ne_zero 2 hsin_pos.ne'
    field_simp [hpi2, hsin2]

/-- Partition of unity `W(x) + ∑'_{n : ℕ} (W(x - (n + 1)) + W(x + (n + 1))) = 1` for all `x : ℝ`. -/
theorem fejerW_add_tsum_sub_add_eq_one (x : ℝ) :
    fejerW x + (∑' n : ℕ, (fejerW (x - ((n : ℝ) + 1)) + fejerW (x + ((n : ℝ) + 1)))) = 1 := by
  rw [fejerW_add_tsum_sub_add_eq_tsum_int, tsum_fejerW_add_int_eq_one]

/-- Full cosecant-squared partial-fraction series for every non-integer `x : ℝ`
(`sections/fourier.tex`, line 1921). -/
theorem cosecant_sq_series {x : ℝ} (hx : ∀ k : ℤ, x ≠ (k : ℝ)) :
    1 / x ^ 2 +
        (∑' n : ℕ, (1 / (x - ((n : ℝ) + 1)) ^ 2 + 1 / (x + ((n : ℝ) + 1)) ^ 2)) =
      Real.pi ^ 2 / Real.sin (Real.pi * x) ^ 2 := by
  have hpart := fejerW_add_tsum_sub_add_eq_one x
  have hsin_ne : Real.sin (Real.pi * x) ≠ 0 := by
    rw [Real.sin_ne_zero_iff]
    intro k hk
    have := mul_left_cancel₀ Real.pi_ne_zero (by linarith : Real.pi * x = Real.pi * (k : ℝ))
    exact hx k this
  have hx0 : x ≠ 0 := by simpa using hx 0
  have hw0 : fejerW x = (Real.sin (Real.pi * x) ^ 2 / Real.pi ^ 2) * (1 / x ^ 2) := by
    unfold fejerW
    simp only [hx0, ↓reduceIte, div_pow, mul_pow]
    rw [← div_div, div_eq_mul_one_div]
  have hwn : ∀ n : ℕ,
      fejerW (x - ((n : ℝ) + 1)) + fejerW (x + ((n : ℝ) + 1)) =
        (Real.sin (Real.pi * x) ^ 2 / Real.pi ^ 2) *
          (1 / (x - ((n : ℝ) + 1)) ^ 2 + 1 / (x + ((n : ℝ) + 1)) ^ 2) := by
    intro n
    have hn1 : x - (((n + 1 : ℤ) : ℤ) : ℝ) ≠ 0 := sub_ne_zero.mpr (hx (n + 1))
    have hn2 : x + (((n + 1 : ℤ) : ℤ) : ℝ) ≠ 0 := by
      intro h
      apply hx (-(n + 1 : ℤ))
      push_cast at h ⊢
      linarith
    have heq1 := fejerW_sub_intCast_of_ne (n + 1 : ℤ) hn1
    have heq2 := fejerW_add_intCast_of_ne (n + 1 : ℤ) hn2
    push_cast at heq1 heq2
    rw [heq1, heq2, ← div_div, ← div_div, div_eq_mul_one_div (_ / _),
      div_eq_mul_one_div (Real.sin (Real.pi * x) ^ 2 / Real.pi ^ 2), mul_add]
  rw [hw0, tsum_congr hwn, tsum_mul_left, ← mul_add] at hpart
  have hsin2 : Real.sin (Real.pi * x) ^ 2 ≠ 0 := pow_ne_zero 2 hsin_ne
  have hpi2 : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  field_simp [hsin2, hpi2] at hpart ⊢
  linarith

/-- Full `ℤ`-indexed cosecant-squared partial-fraction series
`∑'_{m : ℤ} 1 / (x - m)^2 = π^2 / sin(π x)^2` for every non-integer `x : ℝ`
(`sections/fourier.tex`, line 1921). -/
theorem tsum_inv_sub_int_sq {x : ℝ} (hx : ∀ k : ℤ, x ≠ (k : ℝ)) :
    (∑' m : ℤ, 1 / (x - (m : ℝ)) ^ 2) = Real.pi ^ 2 / Real.sin (Real.pi * x) ^ 2 := by
  rw [tsum_of_add_one_of_neg_add_one]
  · simp only [Int.cast_zero, sub_zero, Int.cast_add, Int.cast_natCast, Int.cast_one, Int.cast_neg]
    have hneg : (∑' n : ℕ, 1 / (x - -((n : ℝ) + 1)) ^ 2) =
        ∑' n : ℕ, 1 / (x + ((n : ℝ) + 1)) ^ 2 :=
      tsum_congr fun n => by ring
    rw [hneg]
    have hcs := cosecant_sq_series hx
    rw [Summable.tsum_add (summable_inv_sub_nat_sq x) (summable_inv_add_nat_sq x)] at hcs
    linarith
  · simpa [Int.cast_add, Int.cast_natCast, Int.cast_one] using summable_inv_sub_nat_sq x
  · refine (summable_inv_add_nat_sq x).congr fun n => ?_
    push_cast
    ring

/-! ## 3. Beurling's sign approximation `beurlingSignH` and majorant `beurlingMajorantM` -/

/-- Beurling's sign-function approximation
`H_B(x) = (∑'_{n : ℕ} (W(x - (n + 1)) - W(x + (n + 1)))) + 2 * x * W(x)`
(`sections/fourier.tex`, line 1920). -/
def beurlingSignH (x : ℝ) : ℝ :=
  (∑' n : ℕ, (fejerW (x - ((n : ℝ) + 1)) - fejerW (x + ((n : ℝ) + 1)))) + 2 * x * fejerW x

/-- Beurling's closed half-line majorant
`M(x) = (1 - H_B(x) + W(x)) / 2` majorizing `1_{(-∞, 0]}(x)` (`sections/fourier.tex`,
line 1924). -/
def beurlingMajorantM (x : ℝ) : ℝ :=
  (1 - beurlingSignH x + fejerW x) / 2

@[simp]
theorem beurlingSignH_zero : beurlingSignH 0 = 0 := by
  unfold beurlingSignH
  have hzero : ∀ n : ℕ, fejerW (0 - ((n : ℝ) + 1)) - fejerW (0 + ((n : ℝ) + 1)) = 0 := by
    intro n
    rw [zero_sub, zero_add, fejerW_neg, sub_self]
  rw [tsum_congr hzero, tsum_zero]
  ring

theorem beurlingSignH_neg (x : ℝ) : beurlingSignH (-x) = -beurlingSignH x := by
  unfold beurlingSignH
  have hterm : ∀ n : ℕ,
      fejerW (-x - ((n : ℝ) + 1)) - fejerW (-x + ((n : ℝ) + 1)) =
        -(fejerW (x - ((n : ℝ) + 1)) - fejerW (x + ((n : ℝ) + 1))) := by
    intro n
    have h1 : -x - ((n : ℝ) + 1) = -(x + ((n : ℝ) + 1)) := by ring
    have h2 : -x + ((n : ℝ) + 1) = -(x - ((n : ℝ) + 1)) := by ring
    rw [h1, h2, fejerW_neg, fejerW_neg]
    ring
  rw [tsum_congr hterm, tsum_neg, fejerW_neg]
  ring

/-- Cancellation of all `W(x - m)` shifts (`m ≥ 1`) in `beurlingMajorantM`:
`M(x) = (1 - x) W(x) + ∑'_{n : ℕ} W(x + (n + 1))` for every `x : ℝ`. -/
theorem beurlingMajorantM_eq_one_sub_mul_fejerW_add_tsum (x : ℝ) :
    beurlingMajorantM x =
      (1 - x) * fejerW x + ∑' n : ℕ, fejerW (x + ((n : ℝ) + 1)) := by
  unfold beurlingMajorantM beurlingSignH
  have hpart := fejerW_add_tsum_sub_add_eq_one x
  rw [Summable.tsum_add (summable_fejerW_sub_nat x) (summable_fejerW_add_nat x)] at hpart
  rw [Summable.tsum_sub (summable_fejerW_sub_nat x) (summable_fejerW_add_nat x)]
  linarith

theorem beurlingMajorantM_neg (x : ℝ) :
    beurlingMajorantM (-x) = 1 - beurlingMajorantM x + fejerW x := by
  unfold beurlingMajorantM
  rw [beurlingSignH_neg, fejerW_neg]
  ring

/-- Exact value `M(0) = 1` (`sections/fourier.tex`, line 1925). -/
@[simp]
theorem beurlingMajorantM_zero : beurlingMajorantM 0 = 1 := by
  unfold beurlingMajorantM
  rw [beurlingSignH_zero, fejerW_zero]
  norm_num

theorem inv_le_inv_sq_add_tsum {x : ℝ} (hx : 0 < x) :
    1 / x ≤ 1 / x ^ 2 + ∑' n : ℕ, 1 / (x + ((n : ℝ) + 1)) ^ 2 := by
  have hsum : Summable (fun m : ℕ => 1 / (x + (m : ℝ)) ^ 2) := by
    rw [← summable_nat_add_iff 1]
    simpa [Nat.cast_add, Nat.cast_one] using summable_inv_add_nat_sq x
  have hsplit : (∑' m : ℕ, 1 / (x + (m : ℝ)) ^ 2) =
      1 / x ^ 2 + ∑' n : ℕ, 1 / (x + ((n : ℝ) + 1)) ^ 2 := by
    rw [hsum.tsum_eq_zero_add]
    simp [Nat.cast_add, Nat.cast_one]
  rw [← hsplit]
  have htel : ∀ N : ℕ,
      1 / x - 1 / (x + (N : ℝ)) ≤ ∑ m ∈ Finset.range N, 1 / (x + (m : ℝ)) ^ 2 := by
    intro N
    calc
      1 / x - 1 / (x + (N : ℝ))
          = ∑ m ∈ Finset.range N, (1 / (x + (m : ℝ)) - 1 / (x + ((m : ℝ) + 1))) := by
            induction N with
            | zero => simp
            | succ k ih =>
                rw [Finset.sum_range_succ, ← ih]
                push_cast
                ring
      _ ≤ ∑ m ∈ Finset.range N, 1 / (x + (m : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun m _ => ?_
            have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
            have hm1 : 0 < x + (m : ℝ) := by linarith
            have hm2 : 0 < x + ((m : ℝ) + 1) := by linarith
            have hsub : 1 / (x + (m : ℝ)) - 1 / (x + ((m : ℝ) + 1)) =
                1 / ((x + (m : ℝ)) * (x + ((m : ℝ) + 1))) := by
              field_simp [hm1.ne', hm2.ne']
              ring
            rw [hsub]
            exact one_div_le_one_div_of_le (pow_pos hm1 2) (by nlinarith)
  have hlim_lhs : Tendsto (fun N : ℕ => 1 / x - 1 / (x + (N : ℝ))) atTop (𝓝 (1 / x - 0)) := by
    refine (tendsto_const_nhds (x := 1 / x)).sub ?_
    have h_atTop : Tendsto (fun N : ℕ => x + (N : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left atTop x tendsto_natCast_atTop_atTop
    exact (tendsto_inv_atTop_zero.comp h_atTop).congr fun N => (one_div _).symm
  rw [sub_zero] at hlim_lhs
  exact le_of_tendsto_of_tendsto hlim_lhs hsum.hasSum.tendsto_sum_nat
    (Eventually.of_forall htel)

theorem tsum_inv_add_sq_le_inv {x : ℝ} (hx : 0 < x) :
    (∑' n : ℕ, 1 / (x + ((n : ℝ) + 1)) ^ 2) ≤ 1 / x := by
  have htel : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, 1 / (x + ((n : ℝ) + 1)) ^ 2) ≤ 1 / x - 1 / (x + (N : ℝ)) := by
    intro N
    calc
      (∑ n ∈ Finset.range N, 1 / (x + ((n : ℝ) + 1)) ^ 2)
          ≤ ∑ n ∈ Finset.range N, (1 / (x + (n : ℝ)) - 1 / (x + ((n : ℝ) + 1))) := by
            refine Finset.sum_le_sum fun n _ => ?_
            have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
            have hn1 : 0 < x + (n : ℝ) := by linarith
            have hn2 : 0 < x + ((n : ℝ) + 1) := by linarith
            have hsub : 1 / (x + (n : ℝ)) - 1 / (x + ((n : ℝ) + 1)) =
                1 / ((x + (n : ℝ)) * (x + ((n : ℝ) + 1))) := by
              field_simp [hn1.ne', hn2.ne']
              ring
            rw [hsub]
            exact one_div_le_one_div_of_le (mul_pos hn1 hn2) (by nlinarith)
      _ = 1 / x - 1 / (x + (N : ℝ)) := by
            induction N with
            | zero => simp
            | succ k ih =>
                rw [Finset.sum_range_succ, ih]
                push_cast
                ring
  have hlim_rhs : Tendsto (fun N : ℕ => 1 / x - 1 / (x + (N : ℝ))) atTop (𝓝 (1 / x - 0)) := by
    refine (tendsto_const_nhds (x := 1 / x)).sub ?_
    have h_atTop : Tendsto (fun N : ℕ => x + (N : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left atTop x tendsto_natCast_atTop_atTop
    exact (tendsto_inv_atTop_zero.comp h_atTop).congr fun N => (one_div _).symm
  rw [sub_zero] at hlim_rhs
  exact le_of_tendsto_of_tendsto (summable_inv_add_nat_sq x).hasSum.tendsto_sum_nat hlim_rhs
    (Eventually.of_forall htel)

theorem beurlingMajorantM_bounds_of_pos {x : ℝ} (hx : 0 < x) :
    0 ≤ beurlingMajorantM x ∧ beurlingMajorantM x ≤ fejerW x := by
  rw [beurlingMajorantM_eq_one_sub_mul_fejerW_add_tsum]
  have hw0 : fejerW x = (Real.sin (Real.pi * x) ^ 2 / Real.pi ^ 2) * (1 / x ^ 2) := by
    unfold fejerW
    simp only [hx.ne', ↓reduceIte, div_pow, mul_pow]
    rw [← div_div, div_eq_mul_one_div]
  have hwn : ∀ n : ℕ,
      fejerW (x + ((n : ℝ) + 1)) =
        (Real.sin (Real.pi * x) ^ 2 / Real.pi ^ 2) * (1 / (x + ((n : ℝ) + 1)) ^ 2) := by
    intro n
    have hn : x + (((n + 1 : ℤ) : ℤ) : ℝ) ≠ 0 := by
      push_cast
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have heq := fejerW_add_intCast_of_ne (n + 1 : ℤ) hn
    push_cast at heq
    rw [heq, ← div_div, div_eq_mul_one_div]
  rw [tsum_congr hwn, tsum_mul_left, hw0]
  set S : ℝ := Real.sin (Real.pi * x) ^ 2 / Real.pi ^ 2
  have hS_nn : 0 ≤ S := by positivity
  have h1 := inv_le_inv_sq_add_tsum hx
  have h2 := tsum_inv_add_sq_le_inv hx
  have h1x : (1 - x) * (S * (1 / x ^ 2)) + S * (∑' n : ℕ, 1 / (x + ((n : ℝ) + 1)) ^ 2) =
      S * ((1 / x ^ 2 + ∑' n : ℕ, 1 / (x + ((n : ℝ) + 1)) ^ 2) - 1 / x) := by
    field_simp [hx.ne']
    ring
  rw [h1x]
  constructor
  · exact mul_nonneg hS_nn (by linarith)
  · exact mul_le_mul_of_nonneg_left (by linarith) hS_nn

/-- Pointwise sign-approximation error `|H_B(x) - 1| ≤ W(x)` for `x > 0`
(`sections/fourier.tex`, line 1922). -/
theorem abs_beurlingSignH_sub_one_le_fejerW {x : ℝ} (hx : 0 < x) :
    |beurlingSignH x - 1| ≤ fejerW x := by
  have ⟨h0, h1⟩ := beurlingMajorantM_bounds_of_pos hx
  unfold beurlingMajorantM at h0 h1
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Pointwise sign-approximation error `|H_B(x) + 1| ≤ W(x)` for `x < 0`
(`sections/fourier.tex`, line 1922). -/
theorem abs_beurlingSignH_add_one_le_fejerW {x : ℝ} (hx : x < 0) :
    |beurlingSignH x + 1| ≤ fejerW x := by
  have h := abs_beurlingSignH_sub_one_le_fejerW (neg_pos.mpr hx)
  rw [beurlingSignH_neg, fejerW_neg] at h
  have heq : |-beurlingSignH x - 1| = |beurlingSignH x + 1| := by
    rw [← abs_neg]
    ring_nf
  rwa [heq] at h

/-- Unified pointwise sign-approximation error `|H_B(x) - sgn(x)| ≤ W(x)` for ALL `x : ℝ`,
including `x = 0` (`sections/fourier.tex`, line 1922). -/
theorem abs_beurlingSignH_sub_sign_le_fejerW (x : ℝ) :
    |beurlingSignH x - (SignType.sign x : ℝ)| ≤ fejerW x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [sign_neg hx, SignType.coe_neg, SignType.coe_one, sub_neg_eq_add]
    exact abs_beurlingSignH_add_one_le_fejerW hx
  · simp [beurlingSignH_zero, fejerW_zero]
  · rw [sign_pos hx, SignType.coe_one]
    exact abs_beurlingSignH_sub_one_le_fejerW hx

/-- Pointwise closed half-line majorization `1_{(-∞, 0]}(x) ≤ M(x)` for ALL `x : ℝ`,
including `x = 0` and all integers (`sections/fourier.tex`, line 1924). -/
theorem indicator_Iic_zero_le_beurlingMajorantM (x : ℝ) :
    (Set.Iic (0 : ℝ)).indicator 1 x ≤ beurlingMajorantM x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hx.le), Pi.one_apply]
    have hrel := beurlingMajorantM_neg (-x)
    rw [neg_neg, fejerW_neg] at hrel
    have ⟨_, hle⟩ := beurlingMajorantM_bounds_of_pos (neg_pos.mpr hx)
    rw [fejerW_neg] at hle
    linarith
  · rw [Set.indicator_of_mem (Set.mem_Iic.mpr le_rfl), Pi.one_apply, beurlingMajorantM_zero]
  · rw [Set.indicator_of_notMem (by simp [hx])]
    exact (beurlingMajorantM_bounds_of_pos hx).1

/-- Pointwise two-sided control `M(x) - 1_{(-∞, 0]}(x) ≤ W(x)` for ALL `x : ℝ`,
including `x = 0` and all integers (`sections/fourier.tex`, line 1925). -/
theorem beurlingMajorantM_sub_indicator_Iic_zero_le_fejerW (x : ℝ) :
    beurlingMajorantM x - (Set.Iic (0 : ℝ)).indicator 1 x ≤ fejerW x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hx.le), Pi.one_apply]
    have hrel := beurlingMajorantM_neg (-x)
    rw [neg_neg, fejerW_neg] at hrel
    have ⟨hnn, _⟩ := beurlingMajorantM_bounds_of_pos (neg_pos.mpr hx)
    linarith
  · rw [Set.indicator_of_mem (Set.mem_Iic.mpr le_rfl), Pi.one_apply, beurlingMajorantM_zero,
      fejerW_zero]
    norm_num
  · rw [Set.indicator_of_notMem (by simp [hx]), sub_zero]
    exact (beurlingMajorantM_bounds_of_pos hx).2

/-- Exact interpolation `M(k) = 1_{(-∞, 0]}(k)` at EVERY integer `k : ℤ` (`M(0) = 1`,
`M(-m) = 1` for `m ≥ 1`, and `M(m) = 0` for `m ≥ 1`). -/
theorem beurlingMajorantM_intCast (k : ℤ) :
    beurlingMajorantM (k : ℝ) = (Set.Iic (0 : ℝ)).indicator 1 (k : ℝ) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · refine le_antisymm ?_ (indicator_Iic_zero_le_beurlingMajorantM (k : ℝ))
    have hub := beurlingMajorantM_sub_indicator_Iic_zero_le_fejerW (k : ℝ)
    rw [fejerW_intCast hk] at hub
    linarith

theorem beurlingMajorantM_nonneg (x : ℝ) : 0 ≤ beurlingMajorantM x := by
  have hind : 0 ≤ (Set.Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) x :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) x
  exact hind.trans (indicator_Iic_zero_le_beurlingMajorantM x)

theorem beurlingMajorantM_le_two (x : ℝ) : beurlingMajorantM x ≤ 2 := by
  have hind : (Set.Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) x ≤ 1 := by
    by_cases hx : x ∈ Set.Iic (0 : ℝ) <;> simp [hx]
  linarith [beurlingMajorantM_sub_indicator_Iic_zero_le_fejerW x, fejerW_le_one x]

@[fun_prop]
theorem continuous_beurlingMajorantM : Continuous beurlingMajorantM := by
  refine continuous_iff_continuousAt.mpr fun x₀ => ?_
  set R : ℝ := |x₀| + 1
  have hmem : Set.Ioo (-R) R ∈ 𝓝 x₀ :=
    Ioo_mem_nhds (by simp [R]; linarith [neg_abs_le x₀])
      (by simp [R]; linarith [le_abs_self x₀])
  refine ContinuousOn.continuousAt ?_ hmem
  have heq : Set.EqOn beurlingMajorantM
      (fun x : ℝ => (1 - x) * fejerW x + ∑' n : ℕ, fejerW (x + ((n : ℝ) + 1)))
      (Set.Ioo (-R) R) := fun x _ => beurlingMajorantM_eq_one_sub_mul_fejerW_add_tsum x
  refine ContinuousOn.congr ?_ heq
  refine (Continuous.continuousOn (by fun_prop)).add ?_
  set M : ℕ := Nat.ceil R + 1
  have hdom : ∀ n : ℕ, ∀ x ∈ Set.Ioo (-R) R,
      ‖fejerW (x + ((n : ℝ) + 1))‖ ≤
        if n < M then 1 else (1 / Real.pi ^ 2) * (1 / (((n - M : ℕ) : ℝ) + 1) ^ 2) := by
    intro n x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (fejerW_nonneg _)]
    split_ifs with hn
    · exact fejerW_le_one _
    · have hmn : M ≤ n := Nat.le_of_not_lt hn
      have hR_le : R ≤ (Nat.ceil R : ℝ) := Nat.le_ceil R
      have hge : (((n - M : ℕ) : ℝ) + 1) ≤ x + ((n : ℝ) + 1) := by
        rw [Nat.cast_sub hmn]
        simp only [M, Nat.cast_add, Nat.cast_one]
        linarith [hx.1]
      have hpos : (0 : ℝ) < ((n - M : ℕ) : ℝ) + 1 := by positivity
      have hxpos : 0 < x + ((n : ℝ) + 1) := lt_of_lt_of_le hpos hge
      calc
        fejerW (x + ((n : ℝ) + 1))
            ≤ 1 / (Real.pi ^ 2 * (x + ((n : ℝ) + 1)) ^ 2) :=
              fejerW_le_inv_pi_sq_mul_sq hxpos.ne'
        _ = (1 / Real.pi ^ 2) * (1 / (x + ((n : ℝ) + 1)) ^ 2) :=
              (one_div_mul_one_div (Real.pi ^ 2) _).symm
        _ ≤ (1 / Real.pi ^ 2) * (1 / (((n - M : ℕ) : ℝ) + 1) ^ 2) :=
              mul_le_mul_of_nonneg_left
                (one_div_le_one_div_of_le (pow_pos hpos 2) (pow_le_pow_left₀ hpos.le hge 2))
                (by positivity)
  have hsum_dom : Summable (fun n : ℕ =>
      if n < M then (1 : ℝ) else (1 / Real.pi ^ 2) * (1 / (((n - M : ℕ) : ℝ) + 1) ^ 2)) := by
    rw [← summable_nat_add_iff M]
    refine (summable_inv_nat_add_one_sq.mul_left (1 / Real.pi ^ 2)).congr fun n => ?_
    have hlt : ¬ (n + M < M) := by omega
    simp [hlt]
  exact continuousOn_tsum (fun n => by fun_prop) hsum_dom hdom

@[fun_prop]
theorem measurable_beurlingMajorantM : Measurable beurlingMajorantM :=
  continuous_beurlingMajorantM.measurable

@[fun_prop]
theorem continuous_beurlingSignH : Continuous beurlingSignH := by
  have heq : beurlingSignH = fun x : ℝ => 1 + fejerW x - 2 * beurlingMajorantM x := by
    funext x
    unfold beurlingMajorantM
    ring
  rw [heq]
  fun_prop

/-! ## 4. Kernel estimates and Fourier representation of `beurlingMajorantM` -/

theorem prawitzKernelK_re (t : ℝ) : (prawitzKernelK t).re = (1 - t) / 2 := by
  have h := prawitzKernelK2_re t
  unfold prawitzKernelK2 at h
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at h
  linarith

theorem prawitzKernelK_im (t : ℝ) : (prawitzKernelK t).im = prawitzCotReal t / 2 := by
  have h := prawitzKernelK2_im t
  unfold prawitzKernelK2 at h
  simp only [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero] at h
  linarith

@[fun_prop]
theorem measurable_prawitzCotReal : Measurable prawitzCotReal := by
  unfold prawitzCotReal
  fun_prop

@[fun_prop]
theorem measurable_prawitzKernelK : Measurable prawitzKernelK := by
  unfold prawitzKernelK
  fun_prop

theorem sin_pi_mul_pos {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    0 < Real.sin (Real.pi * t) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht.1) (by nlinarith [Real.pi_pos, ht.2])

theorem two_mul_le_sin_pi_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    2 * t ≤ Real.sin (Real.pi * t) := by
  have h := Real.le_sin_mul (x := 2 * t) (by linarith) (by linarith)
  have harg : Real.pi / 2 * (2 * t) = Real.pi * t := by ring
  rwa [harg] at h

theorem two_mul_one_sub_le_sin_pi_mul {t : ℝ} (ht0 : 1 / 2 ≤ t) (ht1 : t ≤ 1) :
    2 * (1 - t) ≤ Real.sin (Real.pi * t) := by
  have h := two_mul_le_sin_pi_mul (t := 1 - t) (by linarith) (by linarith)
  have harg : Real.pi * (1 - t) = Real.pi - Real.pi * t := by ring
  rwa [harg, Real.sin_pi_sub] at h

/-- Uniform boundedness of `(1 - t) cot(π t) sin(2 π t x)` on `t ∈ (0, 1)`. -/
theorem abs_one_sub_mul_cot_mul_sin_le {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (x : ℝ) :
    |(1 - t) * (Real.cos (Real.pi * t) / Real.sin (Real.pi * t)) *
        Real.sin (2 * Real.pi * t * x)| ≤
      Real.pi * |x| + 1 / 2 := by
  have ht_pos : 0 < t := ht.1
  have hsin_pos : 0 < Real.sin (Real.pi * t) := sin_pi_mul_pos ht
  have h1t_nn : 0 ≤ 1 - t := by linarith [ht.2]
  rw [abs_mul, abs_mul, abs_of_nonneg h1t_nn, abs_div, abs_of_pos hsin_pos]
  rcases le_total t (1 / 2) with hhalf | hhalf
  · have hsin_ge : 2 * t ≤ Real.sin (Real.pi * t) := two_mul_le_sin_pi_mul ht.1.le hhalf
    have hcos_le : |Real.cos (Real.pi * t)| ≤ 1 := Real.abs_cos_le_one _
    have hsin2_le : |Real.sin (2 * Real.pi * t * x)| ≤ 2 * Real.pi * t * |x| := by
      calc
        |Real.sin (2 * Real.pi * t * x)| ≤ |2 * Real.pi * t * x| := Real.abs_sin_le_abs
        _ = 2 * Real.pi * t * |x| := by
              rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi * t)]
    have hcot_le : |Real.cos (Real.pi * t)| / Real.sin (Real.pi * t) ≤ 1 / (2 * t) :=
      div_le_div₀ zero_le_one hcos_le (by linarith [ht.1]) hsin_ge
    have hprod : (1 - t) * (|Real.cos (Real.pi * t)| / Real.sin (Real.pi * t)) *
        |Real.sin (2 * Real.pi * t * x)| ≤
        1 * (1 / (2 * t)) * (2 * Real.pi * t * |x|) := by
      have h1_le : 1 - t ≤ 1 := by linarith [ht.1]
      have ha : (1 - t) * (|Real.cos (Real.pi * t)| / Real.sin (Real.pi * t)) ≤
          1 * (1 / (2 * t)) :=
        mul_le_mul h1_le hcot_le (by positivity) zero_le_one
      exact mul_le_mul ha hsin2_le (abs_nonneg _) (by positivity)
    have hsimp : 1 * (1 / (2 * t)) * (2 * Real.pi * t * |x|) = Real.pi * |x| := by
      have ht_ne : t ≠ 0 := ht.1.ne'
      field_simp [ht_ne]
    linarith
  · have hsin_ge : 2 * (1 - t) ≤ Real.sin (Real.pi * t) :=
      two_mul_one_sub_le_sin_pi_mul hhalf ht.2.le
    have hcos_le : |Real.cos (Real.pi * t)| ≤ 1 := Real.abs_cos_le_one _
    have hsin2_le : |Real.sin (2 * Real.pi * t * x)| ≤ 1 := Real.abs_sin_le_one _
    have h1t_pos : 0 < 1 - t := by linarith [ht.2]
    have hcot_le : (1 - t) * (|Real.cos (Real.pi * t)| / Real.sin (Real.pi * t)) ≤ 1 / 2 := by
      calc
        (1 - t) * (|Real.cos (Real.pi * t)| / Real.sin (Real.pi * t))
            ≤ (1 - t) * (1 / (2 * (1 - t))) :=
              mul_le_mul_of_nonneg_left
                (div_le_div₀ zero_le_one hcos_le (by positivity) hsin_ge) h1t_pos.le
        _ = 1 / 2 := by field_simp [h1t_pos.ne']
    have hprod : (1 - t) * (|Real.cos (Real.pi * t)| / Real.sin (Real.pi * t)) *
        |Real.sin (2 * Real.pi * t * x)| ≤ (1 / 2) * 1 :=
      mul_le_mul hcot_le hsin2_le (abs_nonneg _) (by norm_num)
    have hx_nn : 0 ≤ Real.pi * |x| := by positivity
    linarith

/-- Uniform `O(t⁻¹)` bound `‖K(t)‖ ≤ 1 / t` on the entire open interval `t ∈ (0, 1)`
(`sections/fourier.tex`, line 1934). -/
theorem norm_prawitzKernelK_le_inv {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ‖prawitzKernelK t‖ ≤ 1 / t := by
  have ht_pos : 0 < t := ht.1
  have hre_im : ‖prawitzKernelK t‖ ≤ |(prawitzKernelK t).re| + |(prawitzKernelK t).im| :=
    Complex.norm_le_abs_re_add_abs_im (prawitzKernelK t)
  rw [prawitzKernelK_re, prawitzKernelK_im] at hre_im
  have hsin_pos : 0 < Real.sin (Real.pi * t) := sin_pi_mul_pos ht
  have h1t_pos : 0 < 1 - t := by linarith [ht.2]
  have hre_abs : |(1 - t) / 2| = (1 - t) / 2 := abs_of_pos (by positivity)
  have him_le : |prawitzCotReal t / 2| ≤
      ((1 - t) / Real.sin (Real.pi * t) + 1 / Real.pi) / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    unfold prawitzCotReal
    calc
      |(1 - t) * (Real.cos (Real.pi * t) / Real.sin (Real.pi * t)) + 1 / Real.pi|
          ≤ |(1 - t) * (Real.cos (Real.pi * t) / Real.sin (Real.pi * t))| + |1 / Real.pi| :=
            abs_add_le _ _
      _ = (1 - t) * (|Real.cos (Real.pi * t)| / Real.sin (Real.pi * t)) + 1 / Real.pi := by
            rw [abs_mul, abs_of_pos h1t_pos, abs_div, abs_of_pos hsin_pos,
              abs_of_pos (one_div_pos.mpr Real.pi_pos)]
      _ ≤ (1 - t) * (1 / Real.sin (Real.pi * t)) + 1 / Real.pi := by
            gcongr
            exact Real.abs_cos_le_one _
      _ = (1 - t) / Real.sin (Real.pi * t) + 1 / Real.pi := by ring
  rcases le_total t (1 / 2) with hhalf | hhalf
  · have hsin_ge : 2 * t ≤ Real.sin (Real.pi * t) := two_mul_le_sin_pi_mul ht.1.le hhalf
    have hcot : (1 - t) / Real.sin (Real.pi * t) ≤ 1 / (2 * t) := by
      calc
        (1 - t) / Real.sin (Real.pi * t) ≤ 1 / Real.sin (Real.pi * t) :=
          div_le_div_of_nonneg_right (by linarith [ht.1]) hsin_pos.le
        _ ≤ 1 / (2 * t) := one_div_le_one_div_of_le (by linarith [ht.1]) hsin_ge
    have hpi_inv : 1 / Real.pi ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Real.pi_gt_three])
    have hhalf_inv : (1 / 2 : ℝ) ≤ 1 / (4 * t) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    have hre_bound : (1 - t) / 2 ≤ 1 / (4 * t) := by linarith [ht.1]
    have him_bound : ((1 - t) / Real.sin (Real.pi * t) + 1 / Real.pi) / 2 ≤
        (1 / (2 * t) + 1 / (4 * t)) / 2 := by linarith
    have hsum : 1 / (4 * t) + (1 / (2 * t) + 1 / (4 * t)) / 2 ≤ 1 / t := by
      rw [le_div_iff₀ ht.1]
      have ht_ne : t ≠ 0 := ht.1.ne'
      have hcalc : (1 / (4 * t) + (1 / (2 * t) + 1 / (4 * t)) / 2) * t = 5 / 8 := by
        field_simp [ht_ne]
        norm_num
      linarith
    linarith
  · have hsin_ge : 2 * (1 - t) ≤ Real.sin (Real.pi * t) :=
      two_mul_one_sub_le_sin_pi_mul hhalf ht.2.le
    have hcot : (1 - t) / Real.sin (Real.pi * t) ≤ 1 / 2 := by
      calc
        (1 - t) / Real.sin (Real.pi * t) ≤ (1 - t) / (2 * (1 - t)) :=
          div_le_div_of_nonneg_left h1t_pos.le (by positivity) hsin_ge
        _ = 1 / 2 := by field_simp [h1t_pos.ne']
    have hpi_inv : 1 / Real.pi ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Real.pi_gt_three])
    have h1_le_inv : (1 : ℝ) ≤ 1 / t := by
      rw [le_div_iff₀ ht_pos]
      linarith [ht.2]
    linarith

/-- Exact Poisson/Abel sine series for `r ∈ (0, 1)` (`sections/fourier.tex`, line 1928). -/
theorem hasSum_two_mul_pow_mul_sin {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (t : ℝ) :
    HasSum (fun n : ℕ => 2 * r ^ (n + 1) * Real.sin (2 * Real.pi * ((n : ℝ) + 1) * t))
      (4 * r * Real.sin (Real.pi * t) * Real.cos (Real.pi * t) /
        ((1 - r) ^ 2 + 4 * r * Real.sin (Real.pi * t) ^ 2)) := by
  have hr_pos : 0 < r := hr.1
  set θ : ℝ := 2 * Real.pi * t
  set z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hz_norm : ‖z‖ < 1 := by
    simp only [z, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hr.2
  have hgeom : HasSum (fun n : ℕ => z ^ (n + 1)) (z / (1 - z)) := by
    have hg := (hasSum_geometric_of_norm_lt_one hz_norm).mul_left z
    refine (hg.congr_fun fun n => ?_) |> fun h => by simpa [div_eq_mul_inv] using h
    rw [pow_succ']
  have him_sum : HasSum (fun n : ℕ => (2 * z ^ (n + 1)).im) ((2 * (z / (1 - z))).im) := by
    have h2 := hgeom.mul_left (2 : ℂ)
    exact Complex.imCLM.hasSum h2
  have hterm : ∀ n : ℕ,
      (2 * z ^ (n + 1)).im = 2 * r ^ (n + 1) * Real.sin (2 * Real.pi * ((n : ℝ) + 1) * t) := by
    intro n
    have hpow : z ^ (n + 1) =
        ((r ^ (n + 1) : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * ((n : ℝ) + 1) * t : ℝ) : ℂ) * Complex.I) := by
      simp only [z, mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
      congr 2
      simp only [θ]
      push_cast
      ring
    rw [hpow, ← mul_assoc, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
      Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have hrhs : (2 * (z / (1 - z))).im =
      4 * r * Real.sin (Real.pi * t) * Real.cos (Real.pi * t) /
        ((1 - r) ^ 2 + 4 * r * Real.sin (Real.pi * t) ^ 2) := by
    have hexp : z = ((r * Real.cos θ : ℝ) : ℂ) + ((r * Real.sin θ : ℝ) : ℂ) * Complex.I := by
      simp only [z, Complex.exp_ofReal_mul_I]
      push_cast
      ring
    set D : ℝ := (1 - r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
    have hD_eq : D = (1 - r) ^ 2 + 4 * r * Real.sin (Real.pi * t) ^ 2 := by
      simp only [D]
      have hcs := Real.sin_sq_add_cos_sq θ
      have hc2 : Real.cos θ = 1 - 2 * Real.sin (Real.pi * t) ^ 2 := by
        have hθ : θ = 2 * (Real.pi * t) := by simp [θ]; ring
        have hc := Real.cos_two_mul' (Real.pi * t)
        have hcs1 := Real.sin_sq_add_cos_sq (Real.pi * t)
        rw [hθ, hc]
        linarith
      calc
        (1 - r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
            = 1 - 2 * r * Real.cos θ + r ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
        _ = 1 - 2 * r * (1 - 2 * Real.sin (Real.pi * t) ^ 2) + r ^ 2 * 1 := by rw [hcs, hc2]
        _ = (1 - r) ^ 2 + 4 * r * Real.sin (Real.pi * t) ^ 2 := by ring
    have hD_pos : 0 < D := by
      rw [hD_eq]
      have h1r : 0 < (1 - r) ^ 2 := sq_pos_of_ne_zero (by linarith [hr.2])
      have h4 : 0 ≤ 4 * r * Real.sin (Real.pi * t) ^ 2 := by positivity
      linarith
    have h1z_ne : 1 - z ≠ 0 := sub_ne_zero.mpr (fun h => by rw [← h, norm_one] at hz_norm; linarith)
    have hconj : 2 * (z / (1 - z)) =
        (2 * z * (1 - starRingEnd ℂ z)) / (D : ℂ) := by
      have hprod : (1 - z) * (1 - starRingEnd ℂ z) = (D : ℂ) := by
        rw [hexp]
        simp only [D, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
        push_cast
        ring_nf
        rw [Complex.I_sq]
        ring
      have hD_cne : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD_pos.ne'
      rw [← hprod]
      have h1zc_ne : 1 - starRingEnd ℂ z ≠ 0 := fun hc => by
        rw [hc, mul_zero] at hprod
        exact hD_cne hprod.symm
      field_simp [h1z_ne, h1zc_ne]
    rw [hconj, div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm _ (((D⁻¹ : ℝ) : ℂ)),
      Complex.im_ofReal_mul]
    have hnum_im : (2 * z * (1 - starRingEnd ℂ z)).im = 2 * r * Real.sin θ := by
      rw [hexp]
      simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      have hre :
          (2 : ℂ) * (((r * Real.cos θ : ℝ) : ℂ) + ((r * Real.sin θ : ℝ) : ℂ) * Complex.I) *
            (1 - (((r * Real.cos θ : ℝ) : ℂ) + ((r * Real.sin θ : ℝ) : ℂ) * -Complex.I)) =
          (((2 * r * Real.cos θ - 2 * r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) : ℝ) : ℂ) +
            ((2 * r * Real.sin θ : ℝ) : ℂ) * Complex.I) := by
        push_cast
        ring_nf
        rw [Complex.I_sq]
        ring
      rw [hre, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, Complex.ofReal_im, Complex.I_re]
      ring
    have hsin2 : 2 * r * Real.sin θ = 4 * r * Real.sin (Real.pi * t) * Real.cos (Real.pi * t) := by
      have hθ : θ = 2 * (Real.pi * t) := by simp [θ]; ring
      rw [hθ, Real.sin_two_mul]
      ring
    rw [hnum_im, hsin2, hD_eq]
    ring
  rw [← hrhs]
  exact him_sum.congr_fun fun n => (hterm n).symm

/-- Exact evaluation of the cotangent sine integral via Abel summation `r ↑ 1`
(`sections/fourier.tex`, lines 1928–1929). -/
theorem integral_one_sub_mul_cot_mul_sin (x : ℝ) :
    (∫ t in Set.Ioo (0 : ℝ) 1,
        (1 - t) * (Real.cos (Real.pi * t) / Real.sin (Real.pi * t)) *
          Real.sin (2 * Real.pi * t * x)) =
      (1 / 2 : ℝ) * ∑' n : ℕ, (fejerW (x - ((n : ℝ) + 1)) - fejerW (x + ((n : ℝ) + 1))) := by
  let μ₀ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hμ₀_fin : IsFiniteMeasure μ₀ := by
    constructor
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  have habel_eq : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      (∑' n : ℕ, r ^ (n + 1) *
          ((1 / 2 : ℝ) * (fejerW (x - ((n : ℝ) + 1)) - fejerW (x + ((n : ℝ) + 1))))) =
        ∫ t in Set.Ioo (0 : ℝ) 1,
          (1 - t) * Real.sin (2 * Real.pi * t * x) *
            (4 * r * Real.sin (Real.pi * t) * Real.cos (Real.pi * t) /
              ((1 - r) ^ 2 + 4 * r * Real.sin (Real.pi * t) ^ 2)) := by
    intro r hr
    let F : ℕ → ℝ → ℝ := fun n t =>
      (1 - t) * Real.sin (2 * Real.pi * t * x) *
        (2 * r ^ (n + 1) * Real.sin (2 * Real.pi * ((n : ℝ) + 1) * t))
    have hterm_int : ∀ n : ℕ,
        (∫ t, F n t ∂μ₀) =
          r ^ (n + 1) * ((1 / 2 : ℝ) *
            (fejerW (x - ((n : ℝ) + 1)) - fejerW (x + ((n : ℝ) + 1)))) := by
      intro n
      have hint1 : IntegrableOn
          (fun t : ℝ => (1 - t) * Real.cos (2 * Real.pi * t * (x - ((n : ℝ) + 1))))
          (Set.Ioo 0 1) :=
        ((Continuous.intervalIntegrable (by fun_prop) 0 1).1).mono_set Set.Ioo_subset_Ioc_self
      have hint2 : IntegrableOn
          (fun t : ℝ => (1 - t) * Real.cos (2 * Real.pi * t * (x + ((n : ℝ) + 1))))
          (Set.Ioo 0 1) :=
        ((Continuous.intervalIntegrable (by fun_prop) 0 1).1).mono_set Set.Ioo_subset_Ioc_self
      have hdiff_cos : ∀ t : ℝ,
          F n t =
            r ^ (n + 1) * ((1 - t) * Real.cos (2 * Real.pi * t * (x - ((n : ℝ) + 1))) -
              (1 - t) * Real.cos (2 * Real.pi * t * (x + ((n : ℝ) + 1)))) := by
        intro t
        have harg1 : 2 * Real.pi * t * (x - ((n : ℝ) + 1)) =
            2 * Real.pi * t * x - 2 * Real.pi * ((n : ℝ) + 1) * t := by ring
        have harg2 : 2 * Real.pi * t * (x + ((n : ℝ) + 1)) =
            2 * Real.pi * t * x + 2 * Real.pi * ((n : ℝ) + 1) * t := by ring
        rw [harg1, harg2, Real.cos_sub, Real.cos_add]
        simp only [F]
        ring
      change (∫ t in Set.Ioo (0 : ℝ) 1, F n t) = _
      simp_rw [hdiff_cos]
      rw [integral_const_mul, integral_sub hint1 hint2]
      have hw1 := fejerW_eq_two_mul_integral_Ioo (x - ((n : ℝ) + 1))
      have hw2 := fejerW_eq_two_mul_integral_Ioo (x + ((n : ℝ) + 1))
      congr 1
      linarith
    have hdom_sum : Summable (fun n : ℕ => 2 * r ^ (n + 1)) := by
      have hg := (summable_geometric_of_lt_one hr.1.le hr.2).mul_right r
      exact (hg.mul_left 2).congr fun n => by rw [pow_succ]
    have hSwap := hasSum_integral_of_dominated_convergence (μ := μ₀)
      (F := F)
      (f := fun t => (1 - t) * Real.sin (2 * Real.pi * t * x) *
        (4 * r * Real.sin (Real.pi * t) * Real.cos (Real.pi * t) /
          ((1 - r) ^ 2 + 4 * r * Real.sin (Real.pi * t) ^ 2)))
      (bound := fun n _ => 2 * r ^ (n + 1))
      (fun n => Continuous.aestronglyMeasurable (by fun_prop))
      (fun n => by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        rw [Real.norm_eq_abs]
        simp only [F]
        have h1t : |1 - t| ≤ 1 := by
          rw [abs_of_pos (by linarith [ht.2])]
          linarith [ht.1]
        have hs1 : |Real.sin (2 * Real.pi * t * x)| ≤ 1 := Real.abs_sin_le_one _
        have hs2 : |Real.sin (2 * Real.pi * ((n : ℝ) + 1) * t)| ≤ 1 := Real.abs_sin_le_one _
        have hrn : 0 ≤ 2 * r ^ (n + 1) := by have := hr.1; positivity
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hrn]
        calc
          |1 - t| * |Real.sin (2 * Real.pi * t * x)| *
              (2 * r ^ (n + 1) * |Real.sin (2 * Real.pi * ((n : ℝ) + 1) * t)|)
              ≤ 1 * 1 * (2 * r ^ (n + 1) * 1) := by
                have ha : |1 - t| * |Real.sin (2 * Real.pi * t * x)| ≤ 1 * 1 :=
                  mul_le_mul h1t hs1 (abs_nonneg _) zero_le_one
                have hb : 2 * r ^ (n + 1) * |Real.sin (2 * Real.pi * ((n : ℝ) + 1) * t)| ≤
                    2 * r ^ (n + 1) * 1 :=
                  mul_le_mul_of_nonneg_left hs2 hrn
                exact mul_le_mul ha hb (by positivity) (by norm_num)
          _ = 2 * r ^ (n + 1) := by ring)
      (Eventually.of_forall fun _ => hdom_sum)
      (integrable_const _)
      (Eventually.of_forall fun t =>
        (hasSum_two_mul_pow_mul_sin hr t).mul_left ((1 - t) * Real.sin (2 * Real.pi * t * x)))
    have hSwap' := hSwap.congr_fun fun n => (hterm_int n).symm
    exact hSwap'.tsum_eq
  have hl_Ioo_neBot : (𝓝[Set.Ioo (0 : ℝ) 1] (1 : ℝ)).NeBot := by
    rw [nhdsWithin_neBot]
    intro s hs
    rcases Metric.mem_nhds_iff.mp hs with ⟨δ, hδ, hball⟩
    refine ⟨max (1 / 2) (1 - δ / 2), hball ?_, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq]
      rcases le_total (1 / 2) (1 - δ / 2) with hm | hm
      · rw [max_eq_right hm, abs_of_neg (by linarith)]
        linarith
      · rw [max_eq_left hm, abs_of_neg (by norm_num)]
        linarith
    · exact ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) (by linarith)⟩
  have hlhs_lim :
      Tendsto
        (fun r : ℝ => ∑' n : ℕ, r ^ (n + 1) *
          ((1 / 2 : ℝ) * (fejerW (x - ((n : ℝ) + 1)) - fejerW (x + ((n : ℝ) + 1)))))
        (𝓝[Set.Ioo (0 : ℝ) 1] 1)
        (𝓝 ((1 / 2 : ℝ) * ∑' n : ℕ, (fejerW (x - ((n : ℝ) + 1)) - fejerW (x + ((n : ℝ) + 1))))) := by
    have hcont : ContinuousOn
        (fun r : ℝ => ∑' n : ℕ, r ^ (n + 1) *
          ((1 / 2 : ℝ) * (fejerW (x - ((n : ℝ) + 1)) - fejerW (x + ((n : ℝ) + 1)))))
        (Set.Icc (0 : ℝ) 1) := by
      refine continuousOn_tsum (fun n => by fun_prop)
        (((summable_fejerW_sub_fejerW x).mul_left (1 / 2)).norm) fun n r hr => ?_
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hr.1]
      have hr1 : r ^ (n + 1) ≤ 1 := pow_le_one₀ hr.1 hr.2
      exact mul_le_of_le_one_left (abs_nonneg _) hr1
    have hwithin := (hcont 1 ⟨zero_le_one, le_rfl⟩).mono Set.Ioo_subset_Icc_self
    simpa only [one_pow, one_mul, tsum_mul_left] using hwithin.tendsto
  have hrhs_lim :
      Tendsto
        (fun r : ℝ => ∫ t in Set.Ioo (0 : ℝ) 1,
          (1 - t) * Real.sin (2 * Real.pi * t * x) *
            (4 * r * Real.sin (Real.pi * t) * Real.cos (Real.pi * t) /
              ((1 - r) ^ 2 + 4 * r * Real.sin (Real.pi * t) ^ 2)))
        (𝓝[Set.Ioo (0 : ℝ) 1] 1)
        (𝓝 (∫ t in Set.Ioo (0 : ℝ) 1,
          (1 - t) * (Real.cos (Real.pi * t) / Real.sin (Real.pi * t)) *
            Real.sin (2 * Real.pi * t * x))) := by
    refine tendsto_integral_filter_of_dominated_convergence (μ := μ₀)
      (bound := fun _ : ℝ => Real.pi * |x| + 1 / 2)
      ?_ ?_ (integrable_const _) ?_
    · filter_upwards [self_mem_nhdsWithin] with r hr
      refine Continuous.aestronglyMeasurable ?_
      have hden : ∀ t : ℝ, (1 - r) ^ 2 + 4 * r * Real.sin (Real.pi * t) ^ 2 ≠ 0 := by
        intro t
        have h1 : 0 < (1 - r) ^ 2 := sq_pos_of_ne_zero (by linarith [hr.2])
        have h2 : 0 ≤ 4 * r * Real.sin (Real.pi * t) ^ 2 := by have := hr.1; positivity
        linarith
      fun_prop (disch := exact hden _)
    · filter_upwards [self_mem_nhdsWithin] with r hr
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_eq_abs]
      have hsin_pos : 0 < Real.sin (Real.pi * t) := sin_pi_mul_pos ht
      have h1t_pos : 0 < 1 - t := by linarith [ht.2]
      have hr_pos : 0 < r := hr.1
      have hden_ge : 4 * r * Real.sin (Real.pi * t) ^ 2 ≤
          (1 - r) ^ 2 + 4 * r * Real.sin (Real.pi * t) ^ 2 := by
        linarith [sq_nonneg (1 - r)]
      have hden_pos : 0 < 4 * r * Real.sin (Real.pi * t) ^ 2 := by positivity
      have hquot_le :
          |4 * r * Real.sin (Real.pi * t) * Real.cos (Real.pi * t) /
              ((1 - r) ^ 2 + 4 * r * Real.sin (Real.pi * t) ^ 2)| ≤
            |Real.cos (Real.pi * t) / Real.sin (Real.pi * t)| := by
        rw [abs_div, abs_div, abs_mul, abs_mul, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hr_pos, abs_of_pos hsin_pos,
          abs_of_pos (lt_of_lt_of_le hden_pos hden_ge)]
        calc
          4 * r * Real.sin (Real.pi * t) * |Real.cos (Real.pi * t)| /
              ((1 - r) ^ 2 + 4 * r * Real.sin (Real.pi * t) ^ 2)
              ≤ 4 * r * Real.sin (Real.pi * t) * |Real.cos (Real.pi * t)| /
                  (4 * r * Real.sin (Real.pi * t) ^ 2) :=
                div_le_div_of_nonneg_left (by positivity) hden_pos hden_ge
          _ = |Real.cos (Real.pi * t)| / Real.sin (Real.pi * t) := by
                have hr_ne : r ≠ 0 := hr_pos.ne'
                have hs_ne : Real.sin (Real.pi * t) ≠ 0 := hsin_pos.ne'
                field_simp [hr_ne, hs_ne]
      calc
        |(1 - t) * Real.sin (2 * Real.pi * t * x) *
            (4 * r * Real.sin (Real.pi * t) * Real.cos (Real.pi * t) /
              ((1 - r) ^ 2 + 4 * r * Real.sin (Real.pi * t) ^ 2))|
            = |(1 - t) * Real.sin (2 * Real.pi * t * x)| *
                |4 * r * Real.sin (Real.pi * t) * Real.cos (Real.pi * t) /
                  ((1 - r) ^ 2 + 4 * r * Real.sin (Real.pi * t) ^ 2)| := abs_mul _ _
        _ ≤ |(1 - t) * Real.sin (2 * Real.pi * t * x)| *
              |Real.cos (Real.pi * t) / Real.sin (Real.pi * t)| :=
              mul_le_mul_of_nonneg_left hquot_le (abs_nonneg _)
        _ = |(1 - t) * (Real.cos (Real.pi * t) / Real.sin (Real.pi * t)) *
              Real.sin (2 * Real.pi * t * x)| := by
              rw [← abs_mul]
              congr 1
              ring
        _ ≤ Real.pi * |x| + 1 / 2 := abs_one_sub_mul_cot_mul_sin_le ht x
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hsin_pos : 0 < Real.sin (Real.pi * t) := sin_pi_mul_pos ht
      have hcont_at : ContinuousAt
          (fun r : ℝ => (1 - t) * Real.sin (2 * Real.pi * t * x) *
            (4 * r * Real.sin (Real.pi * t) * Real.cos (Real.pi * t) /
              ((1 - r) ^ 2 + 4 * r * Real.sin (Real.pi * t) ^ 2))) 1 := by
        have hden1 : (1 - (1 : ℝ)) ^ 2 + 4 * (1 : ℝ) * Real.sin (Real.pi * t) ^ 2 ≠ 0 := by
          have : 0 < Real.sin (Real.pi * t) ^ 2 := sq_pos_of_ne_zero hsin_pos.ne'
          linarith
        fun_prop (disch := exact hden1)
      have hval : (1 - t) * Real.sin (2 * Real.pi * t * x) *
          (4 * (1 : ℝ) * Real.sin (Real.pi * t) * Real.cos (Real.pi * t) /
            ((1 - (1 : ℝ)) ^ 2 + 4 * (1 : ℝ) * Real.sin (Real.pi * t) ^ 2)) =
          (1 - t) * (Real.cos (Real.pi * t) / Real.sin (Real.pi * t)) *
            Real.sin (2 * Real.pi * t * x) := by
        have hs_ne : Real.sin (Real.pi * t) ≠ 0 := hsin_pos.ne'
        norm_num
        field_simp [hs_ne]
      rw [← hval]
      exact hcont_at.tendsto.mono_left nhdsWithin_le_nhds
  have hlhs_congr :
      Tendsto
        (fun r : ℝ => ∫ t in Set.Ioo (0 : ℝ) 1,
          (1 - t) * Real.sin (2 * Real.pi * t * x) *
            (4 * r * Real.sin (Real.pi * t) * Real.cos (Real.pi * t) /
              ((1 - r) ^ 2 + 4 * r * Real.sin (Real.pi * t) ^ 2)))
        (𝓝[Set.Ioo (0 : ℝ) 1] 1)
        (𝓝 ((1 / 2 : ℝ) * ∑' n : ℕ, (fejerW (x - ((n : ℝ) + 1)) - fejerW (x + ((n : ℝ) + 1))))) :=
    hlhs_lim.congr' (by filter_upwards [self_mem_nhdsWithin] with r hr using habel_eq r hr)
  exact tendsto_nhds_unique hrhs_lim hlhs_congr

/-- Elementary chord bound `‖exp(i θ) - 1‖ ≤ |θ|` for every real `θ`. -/
theorem norm_cexp_I_mul_ofReal_sub_one_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ |θ| := by
  have hexp : Complex.exp (Complex.I * (θ : ℂ)) - 1 =
      ((Real.cos θ - 1 : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I := by
    rw [mul_comm Complex.I (θ : ℂ), Complex.exp_ofReal_mul_I]
    push_cast
    ring
  rw [hexp]
  have hsq : ‖((Real.cos θ - 1 : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I‖ ^ 2 ≤ |θ| ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    have hcs := Real.sin_sq_add_cos_sq θ
    have hc2 : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
      have harg : θ = 2 * (θ / 2) := by ring
      have hc := Real.cos_two_mul' (θ / 2)
      have hcs2 := Real.sin_sq_add_cos_sq (θ / 2)
      conv_lhs => rw [harg, hc]
      linarith
    have hsin_half : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := Real.sin_sq_le_sq
    rw [sq_abs]
    nlinarith
  rw [sq, sq] at hsq
  exact nonneg_le_nonneg_of_sq_le_sq (abs_nonneg θ) hsq

/-- Integrability of `t ↦ K(t) (exp(2 π i t x) - 1)` on `(0, 1)` for every `x : ℝ`. -/
theorem integrableOn_prawitzKernelK_mul_exp_sub_one (x : ℝ) :
    IntegrableOn
      (fun t : ℝ =>
        prawitzKernelK t *
          (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (x : ℂ)) - 1))
      (Set.Ioo 0 1) := by
  have hdom : IntegrableOn (fun _ : ℝ => 2 * Real.pi * |x|) (Set.Ioo (0 : ℝ) 1) := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    exact integrable_const _
  refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have ht_pos : 0 < t := ht.1
  rw [norm_mul]
  have hk := norm_prawitzKernelK_le_inv ht
  have harg : 2 * Real.pi * Complex.I * (t : ℂ) * (x : ℂ) =
      Complex.I * ((2 * Real.pi * t * x : ℝ) : ℂ) := by
    push_cast
    ring
  rw [harg]
  have hexp := norm_cexp_I_mul_ofReal_sub_one_le (2 * Real.pi * t * x)
  have habs : |2 * Real.pi * t * x| = 2 * Real.pi * t * |x| := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi * t)]
  rw [habs] at hexp
  calc
    ‖prawitzKernelK t‖ * ‖Complex.exp (Complex.I * ((2 * Real.pi * t * x : ℝ) : ℂ)) - 1‖
        ≤ (1 / t) * (2 * Real.pi * t * |x|) :=
          mul_le_mul hk hexp (norm_nonneg _) (by positivity)
    _ = 2 * Real.pi * |x| := by
          have ht_ne : t ≠ 0 := ht.1.ne'
          field_simp [ht_ne]

/-- Fourier integral representation of Beurling's closed half-line majorant
`M(x) = 1 + 2 Re ∫_{t ∈ (0, 1)} K(t) (e^{2 π i t x} - 1) dt` for ALL `x : ℝ`
(`sections/fourier.tex`, line 1931). -/
theorem beurlingMajorantM_eq_fourier_integral (x : ℝ) :
    beurlingMajorantM x =
      1 + 2 * (∫ t in Set.Ioo (0 : ℝ) 1,
        prawitzKernelK t *
          (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (x : ℂ)) - 1)).re := by
  have hint_c := integrableOn_prawitzKernelK_mul_exp_sub_one x
  have hre_comm :
      (∫ t in Set.Ioo (0 : ℝ) 1,
          prawitzKernelK t *
            (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (x : ℂ)) - 1)).re =
        ∫ t in Set.Ioo (0 : ℝ) 1,
          (prawitzKernelK t *
            (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (x : ℂ)) - 1)).re := by
    simpa using (Complex.reCLM.integral_comp_comm hint_c).symm
  rw [hre_comm, ← integral_const_mul]
  have hpointwise : ∀ t : ℝ,
      2 * (prawitzKernelK t *
          (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (x : ℂ)) - 1)).re =
        ((1 - t) * Real.cos (2 * Real.pi * t * x) - (1 - t)) -
          (1 - t) * (Real.cos (Real.pi * t) / Real.sin (Real.pi * t)) *
            Real.sin (2 * Real.pi * t * x) -
          (1 / Real.pi) * Real.sin (2 * Real.pi * t * x) := by
    intro t
    have harg : 2 * Real.pi * Complex.I * (t : ℂ) * (x : ℂ) =
        ((2 * Real.pi * t * x : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_ofReal_mul_I, Complex.mul_re, prawitzKernelK_re, prawitzKernelK_im]
    unfold prawitzCotReal
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
      Complex.one_re, Complex.sub_im, Complex.add_im, Complex.mul_im, zero_add, Complex.one_im]
    ring
  simp_rw [hpointwise]
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hi1 : IntegrableOn (fun t : ℝ => (1 - t) * Real.cos (2 * Real.pi * t * x)) (Set.Ioo 0 1) :=
    ((Continuous.intervalIntegrable (by fun_prop) 0 1).1).mono_set Set.Ioo_subset_Ioc_self
  have hi2 : IntegrableOn (fun t : ℝ => 1 - t) (Set.Ioo 0 1) :=
    ((Continuous.intervalIntegrable (by fun_prop) 0 1).1).mono_set Set.Ioo_subset_Ioc_self
  have hi3 : IntegrableOn
      (fun t : ℝ =>
        (1 - t) * (Real.cos (Real.pi * t) / Real.sin (Real.pi * t)) *
          Real.sin (2 * Real.pi * t * x))
      (Set.Ioo 0 1) := by
    refine (integrable_const (Real.pi * |x| + 1 / 2)).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs]
    exact abs_one_sub_mul_cot_mul_sin_le ht x
  have hi4 : IntegrableOn (fun t : ℝ => (1 / Real.pi) * Real.sin (2 * Real.pi * t * x))
      (Set.Ioo 0 1) :=
    ((Continuous.intervalIntegrable (by fun_prop) 0 1).1).mono_set Set.Ioo_subset_Ioc_self
  have hi12 : IntegrableOn
      (fun t : ℝ => (1 - t) * Real.cos (2 * Real.pi * t * x) - (1 - t)) (Set.Ioo 0 1) :=
    hi1.sub hi2
  have hi123 : IntegrableOn
      (fun t : ℝ =>
        ((1 - t) * Real.cos (2 * Real.pi * t * x) - (1 - t)) -
          (1 - t) * (Real.cos (Real.pi * t) / Real.sin (Real.pi * t)) *
            Real.sin (2 * Real.pi * t * x))
      (Set.Ioo 0 1) :=
    hi12.sub hi3
  rw [integral_sub hi123 hi4, integral_sub hi12 hi3,
    integral_sub hi1 hi2, integral_const_mul, integral_one_sub_mul_cot_mul_sin]
  have h1t_int : (∫ t in Set.Ioo (0 : ℝ) 1, (1 - t)) = 1 / 2 := by
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => s - s ^ 2 / 2) (1 - t) t := by
      intro t _
      exact ((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    norm_num
  have hw := fejerW_eq_two_mul_integral_Ioo x
  have hxw := two_mul_mul_fejerW_eq_integral_Ioo x
  have hsin_int : (1 / Real.pi) * (∫ t in Set.Ioo (0 : ℝ) 1, Real.sin (2 * Real.pi * t * x)) =
      x * fejerW x := by linear_combination -(1 / 2) * hxw
  rw [h1t_int, hsin_int]
  unfold beurlingMajorantM beurlingSignH
  linarith

/-- Half-open interval `Set.Ioc (0 : ℝ) 1` version of `beurlingMajorantM_eq_fourier_integral`. -/
theorem beurlingMajorantM_eq_fourier_integral_Ioc (x : ℝ) :
    beurlingMajorantM x =
      1 + 2 * (∫ t in Set.Ioc (0 : ℝ) 1,
        prawitzKernelK t *
          (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (x : ℂ)) - 1)).re := by
  rw [integral_Ioc_eq_integral_Ioo, beurlingMajorantM_eq_fourier_integral]

/-- `intervalIntegral` `(0 : ℝ)..1` version of `beurlingMajorantM_eq_fourier_integral`. -/
theorem beurlingMajorantM_eq_fourier_intervalIntegral (x : ℝ) :
    beurlingMajorantM x =
      1 + 2 * (∫ t in (0 : ℝ)..1,
        prawitzKernelK t *
          (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (x : ℂ)) - 1)).re := by
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    beurlingMajorantM_eq_fourier_integral_Ioc]

/-! ## 5. Lemma `j:fourier:closed-majorant` and four-summand specialization -/

/-- Continuity of `t ↦ charFun μ t` for any finite Borel measure `μ` on `ℝ`. -/
@[fun_prop]
theorem continuous_charFun_real (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Continuous (fun t : ℝ => MeasureTheory.charFun μ t) := by
  have heq : (fun t : ℝ => MeasureTheory.charFun μ t) =
      fun t : ℝ => ∫ y : ℝ, Complex.exp (((t * y : ℝ) : ℂ) * Complex.I) ∂μ := by
    funext t
    rw [MeasureTheory.charFun_apply_real]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    push_cast
    ring_nf
  rw [heq]
  exact continuous_of_dominated
    (fun _ => Continuous.aestronglyMeasurable (by fun_prop))
    (fun _ => Eventually.of_forall fun y => by rw [Complex.norm_exp_ofReal_mul_I])
    (integrable_const (1 : ℝ))
    (Eventually.of_forall fun _ => by fun_prop)

@[fun_prop]
theorem measurable_charFun_real (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Measurable (fun t : ℝ => MeasureTheory.charFun μ t) :=
  (continuous_charFun_real μ).measurable

/-- Integrability of `t ↦ K(t) (e^{-i A t h} charFun μ (A t) - 1)` on `(0, 1)` for every
integrable probability law `μ` (`sections/fourier.tex`, lines 1933–1934). -/
theorem integrableOn_prawitzKernelK_mul_charFun_sub_one
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable (fun y : ℝ => y) μ) (h : ℝ) {A : ℝ} (hA : 0 < A) :
    IntegrableOn
      (fun t : ℝ =>
        prawitzKernelK t *
          (Complex.exp (-Complex.I * (A : ℂ) * (t : ℂ) * (h : ℂ)) *
              MeasureTheory.charFun μ (A * t) - 1))
      (Set.Ioo 0 1) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hyh_int : Integrable (fun y : ℝ => |y - h|) μ :=
    (hint.sub (integrable_const h)).abs
  have hdom : IntegrableOn (fun _ : ℝ => A * ∫ y : ℝ, |y - h| ∂μ) (Set.Ioo (0 : ℝ) 1) :=
    integrable_const _
  refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have ht_pos : 0 < t := ht.1
  rw [norm_mul]
  have hk := norm_prawitzKernelK_le_inv ht
  have hdiff_eq :
      Complex.exp (-Complex.I * (A : ℂ) * (t : ℂ) * (h : ℂ)) * MeasureTheory.charFun μ (A * t) - 1 =
        ∫ y : ℝ, (Complex.exp (Complex.I * ((A * t * (y - h) : ℝ) : ℂ)) - 1) ∂μ := by
    rw [MeasureTheory.charFun_apply_real]
    have hcexp_int : Integrable
        (fun y : ℝ => Complex.exp (((A * t : ℝ) : ℂ) * (y : ℂ) * Complex.I)) μ := by
      refine (integrable_const (1 : ℝ)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards with y
      have harg : ((A * t : ℝ) : ℂ) * (y : ℂ) * Complex.I =
          ((A * t * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [← integral_const_mul]
    have h1_eq : (1 : ℂ) = ∫ _ : ℝ, (1 : ℂ) ∂μ := by
      rw [integral_const, probReal_univ, one_smul]
    conv_lhs => arg 2; rw [h1_eq]
    rw [← integral_sub (hcexp_int.const_mul _) (integrable_const _)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hdiff_norm :
      ‖Complex.exp (-Complex.I * (A : ℂ) * (t : ℂ) * (h : ℂ)) * MeasureTheory.charFun μ (A * t) - 1‖ ≤
        A * t * ∫ y : ℝ, |y - h| ∂μ := by
    rw [hdiff_eq]
    calc
      ‖∫ y : ℝ, (Complex.exp (Complex.I * ((A * t * (y - h) : ℝ) : ℂ)) - 1) ∂μ‖
          ≤ ∫ y : ℝ, ‖Complex.exp (Complex.I * ((A * t * (y - h) : ℝ) : ℂ)) - 1‖ ∂μ :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ y : ℝ, (A * t * |y - h|) ∂μ := by
            refine integral_mono_ae
              (by
                refine (hyh_int.const_mul (A * t)).mono'
                  (Measurable.aestronglyMeasurable (by fun_prop)) ?_
                filter_upwards with y
                rw [Real.norm_eq_abs, abs_norm]
                have hcexp := norm_cexp_I_mul_ofReal_sub_one_le (A * t * (y - h))
                have habs : |A * t * (y - h)| = A * t * |y - h| := by
                  rw [abs_mul, abs_of_pos (mul_pos hA ht.1)]
                rwa [habs] at hcexp)
              (hyh_int.const_mul (A * t))
              (Eventually.of_forall fun y => by
                have hcexp := norm_cexp_I_mul_ofReal_sub_one_le (A * t * (y - h))
                have habs : |A * t * (y - h)| = A * t * |y - h| := by
                  rw [abs_mul, abs_of_pos (mul_pos hA ht.1)]
                rwa [habs] at hcexp)
      _ = A * t * ∫ y : ℝ, |y - h| ∂μ := integral_const_mul _ _
  have hint_nn : 0 ≤ ∫ y : ℝ, |y - h| ∂μ := integral_nonneg fun _ => abs_nonneg _
  calc
    ‖prawitzKernelK t‖ *
        ‖Complex.exp (-Complex.I * (A : ℂ) * (t : ℂ) * (h : ℂ)) * MeasureTheory.charFun μ (A * t) - 1‖
        ≤ (1 / t) * (A * t * ∫ y : ℝ, |y - h| ∂μ) :=
          mul_le_mul hk hdiff_norm (norm_nonneg _) (by positivity)
    _ = A * ∫ y : ℝ, |y - h| ∂μ := by
          have ht_ne : t ≠ 0 := ht.1.ne'
          field_simp [ht_ne]

/-- Lebesgue integrability on `(0, 1)` of the real part
`t ↦ Re(K(t) e^{-i A t h} charFun μ (A t))` for every integrable probability law `μ`. -/
theorem integrableOn_re_prawitzKernelK_mul_charFun
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable (fun y : ℝ => y) μ) (h : ℝ) {A : ℝ} (hA : 0 < A) :
    IntegrableOn
      (fun t : ℝ =>
        (prawitzKernelK t *
          Complex.exp (-Complex.I * (A : ℂ) * (t : ℂ) * (h : ℂ)) *
          MeasureTheory.charFun μ (A * t)).re)
      (Set.Ioo 0 1) := by
  have hint_sub :=
    Complex.reCLM.integrable_comp (integrableOn_prawitzKernelK_mul_charFun_sub_one μ hint h hA)
  have hint_lin : IntegrableOn (fun t : ℝ => (1 - t) / 2) (Set.Ioo 0 1) :=
    ((Continuous.intervalIntegrable (by fun_prop) 0 1).1).mono_set Set.Ioo_subset_Ioc_self
  refine (hint_sub.add hint_lin).congr (Eventually.of_forall fun t => ?_)
  dsimp only [Pi.add_apply, Function.comp_apply, Complex.reCLM_apply]
  rw [mul_sub, mul_one, Complex.sub_re, prawitzKernelK_re, ← mul_assoc]
  ring

/-- Complex integrability of `t ↦ K(t) e^{-i A t h} charFun μ (A t)` on `Set.Ioc ε 1` for `ε > 0`. -/
theorem integrableOn_prawitzKernelK_mul_charFun_Ioc
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : ℝ) (A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn
      (fun t : ℝ =>
        prawitzKernelK t *
          Complex.exp (-Complex.I * (A : ℂ) * (t : ℂ) * (h : ℂ)) *
          MeasureTheory.charFun μ (A * t))
      (Set.Ioc ε 1) := by
  rw [integrableOn_Ioc_iff_integrableOn_Ioo]
  rcases le_or_gt 1 ε with h1ε | hε1
  · rw [Set.Ioo_eq_empty (by linarith)]
    exact integrableOn_empty
  · have : IsFiniteMeasure (volume.restrict (Set.Ioo ε 1)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    refine (integrable_const (1 / ε)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [norm_mul, norm_mul]
    have ht01 : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans hε ht.1, ht.2⟩
    have hk : ‖prawitzKernelK t‖ ≤ 1 / ε :=
      (norm_prawitzKernelK_le_inv ht01).trans
        (one_div_le_one_div_of_le hε ht.1.le)
    have hexp : ‖Complex.exp (-Complex.I * (A : ℂ) * (t : ℂ) * (h : ℂ))‖ = 1 := by
      have harg : -Complex.I * (A : ℂ) * (t : ℂ) * (h : ℂ) =
          ((-A * t * h : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    have hcf : ‖MeasureTheory.charFun μ (A * t)‖ ≤ 1 := by
      simpa using MeasureTheory.norm_charFun_le (μ := μ) (A * t)
    rw [hexp, mul_one]
    calc
      ‖prawitzKernelK t‖ * ‖MeasureTheory.charFun μ (A * t)‖
          ≤ (1 / ε) * 1 := mul_le_mul hk hcf (norm_nonneg _) (by positivity)
      _ = 1 / ε := mul_one _

/-- Explicit `ε → 0⁺` convergence of the truncated Beurling–Prawitz integral on `Set.Ioc ε 1`
to the Lebesgue integral on `(0, 1)`. -/
theorem tendsto_beurling_Ioc_integral (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable (fun y : ℝ => y) μ) (h : ℝ) {A : ℝ} (hA : 0 < A) :
    Tendsto
      (fun ε : ℝ => (1 / 2 : ℝ) +
        2 * (∫ t in Set.Ioc ε 1,
          prawitzKernelK t *
            Complex.exp (-Complex.I * (A : ℂ) * (t : ℂ) * (h : ℂ)) *
            MeasureTheory.charFun μ (A * t)).re)
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 ((1 / 2 : ℝ) +
        2 * ∫ t in Set.Ioo (0 : ℝ) 1,
          (prawitzKernelK t *
            Complex.exp (-Complex.I * (A : ℂ) * (t : ℂ) * (h : ℂ)) *
            MeasureTheory.charFun μ (A * t)).re)) := by
  let g : ℝ → ℝ := fun t =>
    (prawitzKernelK t *
      Complex.exp (-Complex.I * (A : ℂ) * (t : ℂ) * (h : ℂ)) *
      MeasureTheory.charFun μ (A * t)).re
  have hg_int : IntegrableOn g (Set.Ioo (0 : ℝ) 1) :=
    integrableOn_re_prawitzKernelK_mul_charFun μ hint h hA
  have hlim_ind :
      Tendsto
        (fun ε : ℝ => ∫ t in Set.Ioo (0 : ℝ) 1, (Set.Ioc ε 1).indicator g t)
        (nhdsWithin 0 (Set.Ioi 0))
        (𝓝 (∫ t in Set.Ioo (0 : ℝ) 1, g t)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (μ := volume.restrict (Set.Ioo (0 : ℝ) 1))
      (bound := fun t => ‖g t‖) ?_ ?_ hg_int.norm ?_
    · exact Eventually.of_forall fun ε =>
        hg_int.aestronglyMeasurable.indicator measurableSet_Ioc
    · exact Eventually.of_forall fun ε =>
        Eventually.of_forall fun t => norm_indicator_le_norm_self g t
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht.1)] with ε hε
      have ht_mem : t ∈ Set.Ioc ε 1 := ⟨hε, ht.2.le⟩
      exact (Set.indicator_of_mem ht_mem g).symm
  have heq_ev :
      (fun ε : ℝ => ∫ t in Set.Ioo (0 : ℝ) 1, (Set.Ioc ε 1).indicator g t) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        fun ε : ℝ =>
          (∫ t in Set.Ioc ε 1,
            prawitzKernelK t *
              Complex.exp (-Complex.I * (A : ℂ) * (t : ℂ) * (h : ℂ)) *
              MeasureTheory.charFun μ (A * t)).re := by
    filter_upwards [self_mem_nhdsWithin] with ε hε0
    have hint_c := integrableOn_prawitzKernelK_mul_charFun_Ioc μ h A hε0
    have hre :
        (∫ t in Set.Ioc ε 1,
            prawitzKernelK t *
              Complex.exp (-Complex.I * (A : ℂ) * (t : ℂ) * (h : ℂ)) *
              MeasureTheory.charFun μ (A * t)).re =
          ∫ t in Set.Ioc ε 1, g t := by
      simpa [g] using (Complex.reCLM.integral_comp_comm hint_c).symm
    have hsub : Set.Ioc ε 1 ⊆ Set.Ioc (0 : ℝ) 1 :=
      fun t ht => ⟨lt_trans hε0 ht.1, ht.2⟩
    rw [← integral_Ioc_eq_integral_Ioo, setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_self_of_subset_right hsub, hre]
  exact tendsto_const_nhds.add ((hlim_ind.congr' heq_ev).const_mul 2)

/-- Explicit `ε → 0⁺` convergence of the `intervalIntegral` `ε..1` Beurling–Prawitz integral
to the Lebesgue integral on `(0, 1)`. -/
theorem tendsto_beurling_intervalIntegral (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable (fun y : ℝ => y) μ) (h : ℝ) {A : ℝ} (hA : 0 < A) :
    Tendsto
      (fun ε : ℝ => (1 / 2 : ℝ) +
        2 * (∫ t in ε..1,
          prawitzKernelK t *
            Complex.exp (-Complex.I * (A : ℂ) * (t : ℂ) * (h : ℂ)) *
            MeasureTheory.charFun μ (A * t)).re)
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 ((1 / 2 : ℝ) +
        2 * ∫ t in Set.Ioo (0 : ℝ) 1,
          (prawitzKernelK t *
            Complex.exp (-Complex.I * (A : ℂ) * (t : ℂ) * (h : ℂ)) *
            MeasureTheory.charFun μ (A * t)).re)) := by
  refine (tendsto_beurling_Ioc_integral μ hint h hA).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with ε hε1
  rw [intervalIntegral.integral_of_le hε1.le]

/-- Exact Fubini identity `𝔼[M(A(Y - h)/(2 π))] = 1 / 2 + 2 ∫_{t ∈ (0, 1)} Re(K(t) e^{-i A t h} charFun μ (A t)) dt`
for every integrable probability law `μ`, threshold `h : ℝ`, and `A > 0`
(`sections/fourier.tex`, lines 1933–1935). -/
theorem integral_beurlingMajorantM_eq_fourier (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable (fun y : ℝ => y) μ) (h : ℝ) {A : ℝ} (hA : 0 < A) :
    (∫ y : ℝ, beurlingMajorantM (A * (y - h) / (2 * Real.pi)) ∂μ) =
      (1 / 2 : ℝ) +
        2 * ∫ t in Set.Ioo (0 : ℝ) 1,
          (prawitzKernelK t *
            Complex.exp (-Complex.I * (A : ℂ) * (t : ℂ) * (h : ℂ)) *
            MeasureTheory.charFun μ (A * t)).re := by
  let U : ℝ → ℝ := fun y => A * (y - h) / (2 * Real.pi)
  let F : ℝ × ℝ → ℂ := fun p =>
    prawitzKernelK p.2 *
      (Complex.exp (Complex.I * (A : ℂ) * (p.2 : ℂ) * ((p.1 - h : ℝ) : ℂ)) - 1)
  have hU_exp : ∀ y t : ℝ,
      2 * Real.pi * Complex.I * (t : ℂ) * ((U y : ℝ) : ℂ) =
        Complex.I * (A : ℂ) * (t : ℂ) * ((y - h : ℝ) : ℂ) := by
    intro y t
    simp only [U]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp [hpi]
  have hF_meas : Measurable F := by
    unfold F
    fun_prop
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hF_prod_int : Integrable F (μ.prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
    rw [integrable_prod_iff hF_meas.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · refine Eventually.of_forall fun y => ?_
      have hu := integrableOn_prawitzKernelK_mul_exp_sub_one (U y)
      refine hu.congr (Eventually.of_forall fun t => ?_)
      simp only [F, hU_exp y t]
    · have hyh_int : Integrable (fun y : ℝ => A * |y - h|) μ :=
        ((hint.sub (integrable_const h)).abs).const_mul A
      refine hyh_int.mono'
        (AEStronglyMeasurable.integral_prod_right'
          (μ := μ) (ν := volume.restrict (Set.Ioo (0 : ℝ) 1)) hF_meas.aestronglyMeasurable.norm) ?_
      filter_upwards with y
      have hnn : 0 ≤ ∫ t in Set.Ioo (0 : ℝ) 1, ‖F (y, t)‖ :=
        integral_nonneg fun _ => norm_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      calc
        (∫ t in Set.Ioo (0 : ℝ) 1, ‖F (y, t)‖)
            ≤ ∫ _ in Set.Ioo (0 : ℝ) 1, (A * |y - h|) := by
              refine integral_mono_ae
                (by
                  have hu := (integrableOn_prawitzKernelK_mul_exp_sub_one (U y)).norm
                  refine hu.congr (Eventually.of_forall fun t => ?_)
                  simp only [F, hU_exp y t])
                (integrable_const _) ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
              have ht_pos : 0 < t := ht.1
              simp only [F, norm_mul]
              have hk := norm_prawitzKernelK_le_inv ht
              have harg : Complex.I * (A : ℂ) * (t : ℂ) * ((y - h : ℝ) : ℂ) =
                  Complex.I * ((A * t * (y - h) : ℝ) : ℂ) := by push_cast; ring
              rw [harg]
              have hexp := norm_cexp_I_mul_ofReal_sub_one_le (A * t * (y - h))
              have habs : |A * t * (y - h)| = A * t * |y - h| := by
                rw [abs_mul, abs_of_pos (mul_pos hA ht.1)]
              rw [habs] at hexp
              calc
                ‖prawitzKernelK t‖ * ‖Complex.exp (Complex.I * ((A * t * (y - h) : ℝ) : ℂ)) - 1‖
                    ≤ (1 / t) * (A * t * |y - h|) :=
                      mul_le_mul hk hexp (norm_nonneg _) (by positivity)
                _ = A * |y - h| := by
                      have ht_ne : t ≠ 0 := ht.1.ne'
                      field_simp [ht_ne]
        _ = A * |y - h| := by
              rw [integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioo]
              norm_num
  have hM_integral_eq :
      (∫ y : ℝ, beurlingMajorantM (U y) ∂μ) =
        1 + 2 * (∫ t in Set.Ioo (0 : ℝ) 1,
          prawitzKernelK t *
            (Complex.exp (-Complex.I * (A : ℂ) * (t : ℂ) * (h : ℂ)) *
                MeasureTheory.charFun μ (A * t) - 1)).re := by
    have hM_fun : (fun y : ℝ => beurlingMajorantM (U y)) =
        fun y : ℝ => 1 + 2 * (∫ t in Set.Ioo (0 : ℝ) 1, F (y, t)).re := by
      funext y
      rw [beurlingMajorantM_eq_fourier_integral (U y)]
      congr 3
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only [F, hU_exp y t]
    rw [hM_fun]
    have hslice_int : Integrable (fun y : ℝ => ∫ t in Set.Ioo (0 : ℝ) 1, F (y, t)) μ :=
      hF_prod_int.integral_prod_left
    have hre_slice_int : Integrable (fun y : ℝ => (∫ t in Set.Ioo (0 : ℝ) 1, F (y, t)).re) μ :=
      Complex.reCLM.integrable_comp hslice_int
    rw [integral_add (integrable_const (1 : ℝ)) (hre_slice_int.const_mul 2),
      integral_const, probReal_univ, one_smul, integral_const_mul]
    have hre_comm :
        (∫ y : ℝ, (∫ t in Set.Ioo (0 : ℝ) 1, F (y, t)).re ∂μ) =
          (∫ y : ℝ, (∫ t in Set.Ioo (0 : ℝ) 1, F (y, t)) ∂μ).re := by
      simpa using Complex.reCLM.integral_comp_comm hslice_int
    rw [hre_comm]
    have hfub :
        (∫ y : ℝ, (∫ t in Set.Ioo (0 : ℝ) 1, F (y, t)) ∂μ) =
          ∫ t in Set.Ioo (0 : ℝ) 1, (∫ y : ℝ, F (y, t) ∂μ) := by
      rw [← integral_prod _ hF_prod_int, integral_prod_symm _ hF_prod_int]
    rw [hfub]
    congr 3
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [F]
    rw [integral_const_mul]
    congr 1
    rw [MeasureTheory.charFun_apply_real, ← integral_const_mul]
    have hcexp_int : Integrable
        (fun y : ℝ =>
          Complex.exp (-Complex.I * (A : ℂ) * (t : ℂ) * (h : ℂ)) *
            Complex.exp (((A * t : ℝ) : ℂ) * (y : ℂ) * Complex.I)) μ := by
      refine (integrable_const (1 : ℝ)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards with y
      have harg : -Complex.I * (A : ℂ) * (t : ℂ) * (h : ℂ) =
          ((-A * t * h : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have harg2 : ((A * t : ℝ) : ℂ) * (y : ℂ) * Complex.I =
          ((A * t * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [norm_mul, harg, harg2, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
        mul_one]
    have h1_eq : (1 : ℂ) = ∫ _ : ℝ, (1 : ℂ) ∂μ := by
      rw [integral_const, probReal_univ, one_smul]
    conv_rhs => arg 2; rw [h1_eq]
    rw [← integral_sub hcexp_int (integrable_const _)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hrhs_eq :
      1 + 2 * (∫ t in Set.Ioo (0 : ℝ) 1,
          prawitzKernelK t *
            (Complex.exp (-Complex.I * (A : ℂ) * (t : ℂ) * (h : ℂ)) *
                MeasureTheory.charFun μ (A * t) - 1)).re =
        (1 / 2 : ℝ) +
          2 * ∫ t in Set.Ioo (0 : ℝ) 1,
            (prawitzKernelK t *
              Complex.exp (-Complex.I * (A : ℂ) * (t : ℂ) * (h : ℂ)) *
              MeasureTheory.charFun μ (A * t)).re := by
    have hint_sub := integrableOn_prawitzKernelK_mul_charFun_sub_one μ hint h hA
    have hre_comm :
        (∫ t in Set.Ioo (0 : ℝ) 1,
            prawitzKernelK t *
              (Complex.exp (-Complex.I * (A : ℂ) * (t : ℂ) * (h : ℂ)) *
                  MeasureTheory.charFun μ (A * t) - 1)).re =
          ∫ t in Set.Ioo (0 : ℝ) 1,
            (prawitzKernelK t *
              (Complex.exp (-Complex.I * (A : ℂ) * (t : ℂ) * (h : ℂ)) *
                  MeasureTheory.charFun μ (A * t) - 1)).re := by
      simpa using (Complex.reCLM.integral_comp_comm hint_sub).symm
    rw [hre_comm]
    have hint_main := integrableOn_re_prawitzKernelK_mul_charFun μ hint h hA
    have hint_lin : IntegrableOn (fun t : ℝ => (1 - t) / 2) (Set.Ioo 0 1) :=
      ((Continuous.intervalIntegrable (by fun_prop) 0 1).1).mono_set Set.Ioo_subset_Ioc_self
    have hsplit :
        (∫ t in Set.Ioo (0 : ℝ) 1,
            (prawitzKernelK t *
              (Complex.exp (-Complex.I * (A : ℂ) * (t : ℂ) * (h : ℂ)) *
                  MeasureTheory.charFun μ (A * t) - 1)).re) =
          (∫ t in Set.Ioo (0 : ℝ) 1,
              (prawitzKernelK t *
                Complex.exp (-Complex.I * (A : ℂ) * (t : ℂ) * (h : ℂ)) *
                MeasureTheory.charFun μ (A * t)).re) -
            ∫ t in Set.Ioo (0 : ℝ) 1, (1 - t) / 2 := by
      rw [← integral_sub hint_main hint_lin]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      dsimp only
      rw [mul_sub, mul_one, Complex.sub_re, prawitzKernelK_re, ← mul_assoc]
    have hlin_val : (∫ t in Set.Ioo (0 : ℝ) 1, (1 - t) / 2) = 1 / 4 := by
      rw [← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ => (s - s ^ 2 / 2) / 2) ((1 - t) / 2) t := by
        intro t _
        exact (((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)).div_const 2).congr_deriv
          (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) 0 1)]
      norm_num
    rw [hsplit, hlin_val]
    ring
  exact hM_integral_eq.trans hrhs_eq
end BerryEsseen
