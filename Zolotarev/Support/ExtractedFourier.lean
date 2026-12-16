module
public import Zolotarev.Support.ExtractedMajorant
public import BerryEsseen.Probability.Reflection
public import BerryEsseen.Analysis.GaussianPhase
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Real Topology

namespace BerryEsseen
/-- Unnormalized finite sample sum `S_n = X_1 + ⋯ + X_n`. -/
def rawSum (n : ℕ) (sample : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, sample i

@[fun_prop]
theorem measurable_rawSum (n : ℕ) : Measurable (rawSum n) := by
  unfold rawSum
  fun_prop

/-- Distribution of the unnormalized iid sum `S_n` of `n` independent copies of `P`. -/
def rawSumLaw (P : ProbabilityMeasure ℝ) (n : ℕ) : Measure ℝ :=
  (Measure.pi (fun _ : Fin n => (P : Measure ℝ))).map (rawSum n)

instance rawSumLaw_isProbability (P : ProbabilityMeasure ℝ) (n : ℕ) :
    IsProbabilityMeasure (rawSumLaw P n) := by
  unfold rawSumLaw
  infer_instance

/-- `normalizedSum n` factors through `rawSum n` via division by `√n`. -/
theorem normalizedSum_eq_div_rawSum (n : ℕ) (sample : Fin n → ℝ) :
    normalizedSum n sample = rawSum n sample / Real.sqrt (n : ℝ) := rfl

/-- `normalizedSumLaw P n` is the pushforward of `rawSumLaw P n` under `s ↦ s / √n`. -/
theorem normalizedSumLaw_eq_map_rawSumLaw (P : ProbabilityMeasure ℝ) (n : ℕ) :
    normalizedSumLaw P n = (rawSumLaw P n).map (fun s : ℝ => s / Real.sqrt (n : ℝ)) := by
  unfold normalizedSumLaw rawSumLaw
  rw [Measure.map_map (by fun_prop) (measurable_rawSum n)]
  rfl

/-- For `0 < n`, `rawSumLaw P n` is the pushforward of `normalizedSumLaw P n` under `x ↦ √n * x`. -/
theorem rawSumLaw_eq_map_normalizedSumLaw (P : ProbabilityMeasure ℝ) {n : ℕ} (hn : 0 < n) :
    rawSumLaw P n = (normalizedSumLaw P n).map (fun x : ℝ => Real.sqrt (n : ℝ) * x) := by
  have hsqrt : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
  rw [normalizedSumLaw_eq_map_rawSumLaw, Measure.map_map (by fun_prop) (by fun_prop)]
  have hcomp : ((fun x : ℝ => Real.sqrt (n : ℝ) * x) ∘ fun s : ℝ => s / Real.sqrt (n : ℝ)) = id := by
    funext s
    simp only [Function.comp_apply, id_eq]
    field_simp [hsqrt]
  rw [hcomp, Measure.map_id]

/-! ## 2. Characteristic functions and Edgeworth comparison (`j:fourier:section`, lines 1722–1730) -/

/-- Characteristic function `f(t) = E_P[exp(i t X)]` of the common marginal `P`, using the
manuscript's `exp(+i t x)` convention without `2π` (`MeasureTheory.charFun`). -/
def marginalCharFun (P : ProbabilityMeasure ℝ) (t : ℝ) : ℂ :=
  MeasureTheory.charFun (P : Measure ℝ) t
/-- Exponential integral `E_1(a) = ∫_{(a, ∞)} e^{-v} v^{-1} dv` (`sections/fourier.tex`,
line 1951). -/
def expIntegralE1 (a : ℝ) : ℝ :=
  ∫ v in Set.Ioi a, Real.exp (-v) / v

/-- Rational cotangent-surplus majorant
`L(x) = x (1/3 - x^2/30 + x^4/840) / (1 - x^2/6 + x^4/120 - x^6/5040)`
for `1/x - cot x` on `(0, 6/5]` (`C15`–`C16`, `sections/fourier.tex`, line 1976). -/
def cotSurplusRationalL (x : ℝ) : ℝ :=
  x * (1 / 3 - x ^ 2 / 30 + x ^ 4 / 840) /
    (1 - x ^ 2 / 6 + x ^ 4 / 120 - x ^ 6 / 5040)

/-- The four-term Prawitz CDF smoothing bound (`sections/fourier.tex`, lines 1944–1948)
for `kolmogorovDistance P n` with scale parameter `c > 0` and split `τ ∈ (0, 1]`. -/
def prawitzFourTermBound (P : ProbabilityMeasure ℝ) (n : ℕ) (c τ : ℝ) : ℝ :=
  (∫ t in Set.Ioc 0 τ,
      ‖prawitzKernelK2 t‖ *
        ‖marginalCharFun P (c * t) ^ n -
          (Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2) : ℂ)‖) +
    (∫ t in Set.Ioc τ 1, ‖prawitzKernelK2 t‖ * ‖marginalCharFun P (c * t)‖ ^ n) +
    (∫ t in Set.Ioc 0 τ,
      ‖prawitzKernelK2 t - Complex.I / ((Real.pi * t : ℝ) : ℂ)‖ *
        Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2)) +
    expIntegralE1 ((n : ℝ) * c ^ 2 * τ ^ 2 / 2) / (2 * Real.pi)
theorem charFun_rawSumLaw (P : ProbabilityMeasure ℝ) (n : ℕ) (t : ℝ) :
    MeasureTheory.charFun (rawSumLaw P n) t = marginalCharFun P t ^ n := by
  unfold rawSumLaw rawSum marginalCharFun
  have hpi :=
    congr_fun (ProbabilityTheory.charFun_map_sum_pi_eq_prod (fun _ : Fin n => (P : Measure ℝ))) t
  simpa [Finset.prod_apply] using hpi
theorem integrable_id_of_integrable_sq {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h2 : Integrable (fun x : ℝ => x ^ 2) μ) :
    Integrable (fun x : ℝ => x) μ := by
  have hdom : Integrable (fun x : ℝ => (x ^ 2 + 1) / 2) μ :=
    (h2.add (integrable_const 1)).div_const 2
  refine hdom.mono' measurable_id.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs]
  have hsq : 0 ≤ (|x| - 1) ^ 2 := sq_nonneg (|x| - 1)
  nlinarith [sq_abs x]
theorem integral_cexp_mul_gaussianPDFReal (ξ : ℝ) :
    (∫ x : ℝ, Complex.exp ((ξ : ℂ) * (x : ℂ) * Complex.I) * (gaussianPDFReal 0 1 x : ℂ)) =
      Complex.exp (-((ξ : ℂ) ^ 2 / 2)) := by
  have h := integral_gaussianReal_eq_integral_smul (μ := 0) (v := 1)
    (f := fun x : ℝ => Complex.exp ((ξ : ℂ) * (x : ℂ) * Complex.I)) one_ne_zero
  have hcf : (∫ x : ℝ, Complex.exp ((ξ : ℂ) * (x : ℂ) * Complex.I) ∂gaussianReal 0 1) =
      Complex.exp (-((ξ : ℂ) ^ 2 / 2)) := by
    rw [← MeasureTheory.charFun_apply_real, charFun_gaussianReal]
    simp
  rw [hcf] at h
  simpa only [Complex.real_smul, mul_comm] using h.symm

theorem integrable_sq_rawSumLaw {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) (n : ℕ) :
    Integrable (fun y : ℝ => y ^ 2) (rawSumLaw P n) := by
  unfold rawSumLaw
  rw [integrable_map_measure (Continuous.aestronglyMeasurable (by fun_prop))
    (measurable_rawSum n).aemeasurable]
  let μπ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => (P : Measure ℝ)
  have hcoord_sq : ∀ i : Fin n, Integrable (fun s : Fin n → ℝ => (s i) ^ 2) μπ := by
    intro i
    exact (measurePreserving_eval (fun _ : Fin n => (P : Measure ℝ)) i).integrable_comp_of_integrable
      hP.integrable_sq
  have hdom : Integrable (fun s : Fin n → ℝ =>
      ∑ i : Fin n, ∑ j : Fin n, ((s i) ^ 2 + (s j) ^ 2) / 2) μπ := by
    refine integrable_finsetSum _ fun i _ => ?_
    refine integrable_finsetSum _ fun j _ => ?_
    exact ((hcoord_sq i).add (hcoord_sq j)).div_const 2
  refine hdom.mono' (Continuous.aestronglyMeasurable (by unfold rawSum; fun_prop)) ?_
  filter_upwards with s
  dsimp only [Function.comp_apply, rawSum]
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hexp : (∑ i : Fin n, s i) ^ 2 = ∑ i : Fin n, ∑ j : Fin n, s i * s j := by
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  rw [hexp]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  nlinarith [sq_nonneg (s i - s j)]
open scoped ComplexConjugate
def expImagTaylorRem (n : ℕ) (y : ℝ) : ℂ :=
  Complex.exp (Complex.I * (y : ℂ)) -
    ∑ k ∈ Finset.range n, (Complex.I * (y : ℂ)) ^ k / (k.factorial : ℂ)

@[continuity, fun_prop]
theorem continuous_expImagTaylorRem (n : ℕ) : Continuous (expImagTaylorRem n) := by
  unfold expImagTaylorRem
  fun_prop

/-- At `y = 0`, `expImagTaylorRem (n + 1) 0 = 0`. -/
@[simp]
theorem expImagTaylorRem_succ_zero (n : ℕ) : expImagTaylorRem (n + 1) 0 = 0 := by
  unfold expImagTaylorRem
  rw [Finset.sum_range_succ']
  simp

/-- Conjugation flips the sign of `y`: `conj (R_n(y)) = R_n(-y)`. -/
theorem conj_expImagTaylorRem (n : ℕ) (y : ℝ) :
    conj (expImagTaylorRem n y) = expImagTaylorRem n (-y) := by
  unfold expImagTaylorRem
  rw [map_sub, ← Complex.exp_conj, map_sum]
  have hIy : conj (Complex.I * (y : ℂ)) = Complex.I * ((-y : ℝ) : ℂ) := by
    simp [Complex.conj_I]
  rw [hIy]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_div₀, map_pow, hIy, Complex.conj_natCast]

/-- Evenness of the remainder norm: `‖R_n(-y)‖ = ‖R_n(y)‖`. -/
theorem norm_expImagTaylorRem_neg (n : ℕ) (y : ℝ) :
    ‖expImagTaylorRem n (-y)‖ = ‖expImagTaylorRem n y‖ := by
  rw [← conj_expImagTaylorRem, RCLike.norm_conj]

/-- Differential recurrence `(d/dy) R_{n+1}(y) = I * R_n(y)`. -/
theorem hasDerivAt_expImagTaylorRem_succ (n : ℕ) (y : ℝ) :
    HasDerivAt (expImagTaylorRem (n + 1)) (Complex.I * expImagTaylorRem n y) y := by
  have hofReal : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 y := by
    simpa only [Complex.ofRealCLM_apply] using! Complex.ofRealCLM.hasDerivAt (x := y)
  have hIy : HasDerivAt (fun x : ℝ => Complex.I * (x : ℂ)) Complex.I y := by
    simpa using hofReal.const_mul Complex.I
  have hexp : HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (x : ℂ)))
      (Complex.I * Complex.exp (Complex.I * (y : ℂ))) y := by
    convert hIy.cexp using 1
    ring
  have hterm : ∀ k : ℕ, HasDerivAt
      (fun x : ℝ => (Complex.I * (x : ℂ)) ^ (k + 1) / ((k + 1).factorial : ℂ))
      (Complex.I * ((Complex.I * (y : ℂ)) ^ k / (k.factorial : ℂ))) y := by
    intro k
    convert (hIy.pow (k + 1)).div_const ((k + 1).factorial : ℂ) using 1
    simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
    have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    field_simp [hk1]
  have hsum : HasDerivAt
      (fun x : ℝ => ∑ k ∈ Finset.range (n + 1), (Complex.I * (x : ℂ)) ^ k / (k.factorial : ℂ))
      (Complex.I * ∑ k ∈ Finset.range n, (Complex.I * (y : ℂ)) ^ k / (k.factorial : ℂ)) y := by
    have hfun :
        (fun x : ℝ => ∑ k ∈ Finset.range (n + 1), (Complex.I * (x : ℂ)) ^ k / (k.factorial : ℂ)) =
          fun x : ℝ =>
            (∑ k ∈ Finset.range n,
              (Complex.I * (x : ℂ)) ^ (k + 1) / ((k + 1).factorial : ℂ)) + 1 := by
      funext x
      rw [Finset.sum_range_succ']
      simp
    rw [hfun]
    convert (HasDerivAt.fun_sum fun k (_ : k ∈ Finset.range n) => hterm k).add_const (1 : ℂ)
      using 1
    rw [Finset.mul_sum]
  unfold expImagTaylorRem
  convert hexp.fun_sub hsum using 1
  ring

private theorem integral_pow_div_factorial (n : ℕ) (y : ℝ) :
    (∫ u in (0 : ℝ)..y, u ^ n / (n.factorial : ℝ)) = y ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  have hd : ∀ u : ℝ, HasDerivAt
      (fun t : ℝ => t ^ (n + 1) / ((n + 1).factorial : ℝ))
      (u ^ n / (n.factorial : ℝ)) u := by
    intro u
    convert ((hasDerivAt_id u).pow (n + 1)).div_const ((n + 1).factorial : ℝ) using 1
    · rfl
    · simp only [Nat.add_sub_cancel, id_eq, mul_one, Nat.factorial_succ, Nat.cast_mul]
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hn1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    ((show Continuous (fun u : ℝ => u ^ n / (n.factorial : ℝ)) by fun_prop).intervalIntegrable 0 y)]
  simp

/-- Sharp scalar oscillatory Taylor bound for all `n : ℕ` and `y : ℝ`:
`‖exp(I * y) - ∑_{k < n} (I * y)^k / k!‖ ≤ |y|^n / n!`. -/
theorem norm_expImagTaylorRem_le (n : ℕ) (y : ℝ) :
    ‖expImagTaylorRem n y‖ ≤ |y| ^ n / (n.factorial : ℝ) := by
  induction n generalizing y with
  | zero =>
    unfold expImagTaylorRem
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one]
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  | succ n ih =>
    have hnonneg : ∀ t : ℝ, 0 ≤ t →
        ‖expImagTaylorRem (n + 1) t‖ ≤ t ^ (n + 1) / ((n + 1).factorial : ℝ) := by
      intro t ht
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := 0) (b := t)
        (f := expImagTaylorRem (n + 1))
        (f' := fun u => Complex.I * expImagTaylorRem n u)
        (fun u _ => hasDerivAt_expImagTaylorRem_succ n u)
        ((continuous_const.mul (continuous_expImagTaylorRem n)).intervalIntegrable 0 t)
      rw [expImagTaylorRem_succ_zero, sub_zero] at hftc
      rw [← hftc]
      have hle := intervalIntegral.norm_integral_le_of_norm_le
        (f := fun u => Complex.I * expImagTaylorRem n u)
        (g := fun u => u ^ n / (n.factorial : ℝ))
        (μ := volume) ht
        (Filter.Eventually.of_forall fun u hu => by
          rw [norm_mul, Complex.norm_I, one_mul]
          simpa [abs_of_nonneg hu.1.le] using ih u)
        ((show Continuous (fun u : ℝ => u ^ n / (n.factorial : ℝ)) by
          fun_prop).intervalIntegrable 0 t)
      rwa [integral_pow_div_factorial] at hle
    rcases le_or_gt 0 y with hy | hy
    · simpa [abs_of_nonneg hy] using hnonneg y hy
    · have hny : 0 ≤ -y := by linarith
      rw [← norm_expImagTaylorRem_neg, ← abs_neg]
      simpa [abs_of_nonneg hny] using hnonneg (-y) hny

theorem cos_le_one_sub_sq_div_two_add_pow_four_div_twenty_four (u : ℝ) :
    Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 := by
  have h4 := norm_expImagTaylorRem_le 4 u
  have hsum4 :
      (∑ k ∈ Finset.range 4, (Complex.I * (u : ℂ)) ^ k / (k.factorial : ℂ)) =
        ((1 - u ^ 2 / 2 : ℝ) : ℂ) + ((u - u ^ 3 / 6 : ℝ) : ℂ) * Complex.I := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    push_cast
    simp only [mul_pow]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hI3 : Complex.I ^ 3 = -Complex.I := by
      calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
      _ = -Complex.I := by rw [hI2]; ring
    rw [hI2, hI3]
    ring
  have hre : (expImagTaylorRem 4 u).re = Real.cos u - (1 - u ^ 2 / 2) := by
    unfold expImagTaylorRem
    have hexp_re : (Complex.exp (Complex.I * (u : ℂ))).re = Real.cos u := by
      rw [mul_comm, Complex.exp_ofReal_mul_I_re]
    rw [hsum4, Complex.sub_re, hexp_re, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
      Complex.I_im, mul_one, sub_zero, add_zero]
  have habs : |Real.cos u - (1 - u ^ 2 / 2)| ≤ u ^ 4 / 24 := by
    have hle := (Complex.abs_re_le_norm (expImagTaylorRem 4 u)).trans h4
    rw [hre] at hle
    have hu4 : |u| ^ 4 / ((4 : ℕ).factorial : ℝ) = u ^ 4 / 24 := by
      have hpow : |u| ^ 4 = (|u| ^ 2) ^ 2 := by ring
      rw [hpow, sq_abs]
      norm_num [Nat.factorial]
      ring
    rwa [hu4] at hle
  linarith [(abs_le.mp habs).2]
/-- **Lemma `j:fourier:closed-majorant` (single-integral `(0, 1)` form):**
for every integrable probability measure `μ`, threshold `h : ℝ` (including atoms!), and `A > 0`,
`closedCDF μ h ≤ 1 / 2 + 2 ∫_{t ∈ (0, 1)} Re(K(t) e^{-i A t h} charFun μ (A t)) dt`. -/
theorem closedCDF_le_beurling_integral (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable (fun y : ℝ => y) μ) (h : ℝ) {A : ℝ} (hA : 0 < A) :
    closedCDF μ h ≤
      (1 / 2 : ℝ) +
        2 * ∫ t in Set.Ioo (0 : ℝ) 1,
          (prawitzKernelK t *
            Complex.exp (-Complex.I * (A : ℂ) * (t : ℂ) * (h : ℂ)) *
            MeasureTheory.charFun μ (A * t)).re := by
  let U : ℝ → ℝ := fun y => A * (y - h) / (2 * Real.pi)
  have hcdf_ind : closedCDF μ h = ∫ y : ℝ, (Set.Iic h).indicator (1 : ℝ → ℝ) y ∂μ := by
    unfold closedCDF
    exact (integral_indicator_one measurableSet_Iic).symm
  have hind_le : ∀ y : ℝ, (Set.Iic h).indicator (1 : ℝ → ℝ) y ≤ beurlingMajorantM (U y) := by
    intro y
    have hiff : y ∈ Set.Iic h ↔ U y ∈ Set.Iic (0 : ℝ) := by
      simp only [U, Set.mem_Iic]
      rw [div_nonpos_iff]
      constructor
      · intro hy
        right
        exact ⟨mul_nonpos_of_nonneg_of_nonpos hA.le (by linarith), by positivity⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
        · exfalso
          linarith [Real.pi_pos]
        · have hyh : y - h ≤ 0 := nonpos_of_mul_nonpos_right h1 hA
          linarith
    have heq_ind : (Set.Iic h).indicator (1 : ℝ → ℝ) y =
        (Set.Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) (U y) := by
      by_cases hy : y ∈ Set.Iic h
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hiff.mp hy), Pi.one_apply, Pi.one_apply]
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (mt hiff.mpr hy)]
    rw [heq_ind]
    exact indicator_Iic_zero_le_beurlingMajorantM (U y)
  have hM_int : Integrable (fun y : ℝ => beurlingMajorantM (U y)) μ := by
    refine (integrable_const (2 : ℝ)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (beurlingMajorantM_nonneg (U y))]
    exact beurlingMajorantM_le_two (U y)
  have hind_int : Integrable ((Set.Iic h).indicator (1 : ℝ → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  calc
    closedCDF μ h ≤ ∫ y : ℝ, beurlingMajorantM (U y) ∂μ := by
      rw [hcdf_ind]
      exact integral_mono hind_int hM_int hind_le
    _ = (1 / 2 : ℝ) +
          2 * ∫ t in Set.Ioo (0 : ℝ) 1,
            (prawitzKernelK t *
              Complex.exp (-Complex.I * (A : ℂ) * (t : ℂ) * (h : ℂ)) *
              MeasureTheory.charFun μ (A * t)).re :=
      integral_beurlingMajorantM_eq_fourier μ hint h hA

/-- Half-open interval `Set.Ioc (0 : ℝ) 1` version of `closedCDF_le_beurling_integral`. -/
theorem closedCDF_le_beurling_integral_Ioc (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable (fun y : ℝ => y) μ) (h : ℝ) {A : ℝ} (hA : 0 < A) :
    closedCDF μ h ≤
      (1 / 2 : ℝ) +
        2 * ∫ t in Set.Ioc (0 : ℝ) 1,
          (prawitzKernelK t *
            Complex.exp (-Complex.I * (A : ℂ) * (t : ℂ) * (h : ℂ)) *
            MeasureTheory.charFun μ (A * t)).re := by
  rw [integral_Ioc_eq_integral_Ioo]
  exact closedCDF_le_beurling_integral μ hint h hA

/-- **Lemma `j:fourier:closed-majorant` (exact cross-lane contract, `sections/fourier.tex`,
eq. 1914):** for every integrable probability law `μ`, every threshold `h : ℝ` (including atoms),
and every `A > 0`, the right-hand limit as `ε → 0⁺` of
`1 / 2 + 2 Re ∫_{t ∈ (ε, 1]} K(t) e^{-i A t h} charFun μ (A t) dt` exists and majorizes
`closedCDF μ h`. -/
theorem closedCDF_le_beurling_limit (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable (fun y : ℝ => y) μ) (h : ℝ) {A : ℝ} (hA : 0 < A) :
    ∃ L : ℝ,
      Filter.Tendsto
        (fun ε : ℝ => (1 / 2 : ℝ) +
          2 * (∫ t in Set.Ioc ε 1,
            prawitzKernelK t *
              Complex.exp (-Complex.I * (A : ℂ) * (t : ℂ) * (h : ℂ)) *
              MeasureTheory.charFun μ (A * t)).re)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds L) ∧
      closedCDF μ h ≤ L :=
  ⟨_, tendsto_beurling_Ioc_integral μ hint h hA, closedCDF_le_beurling_integral μ hint h hA⟩
end BerryEsseen
