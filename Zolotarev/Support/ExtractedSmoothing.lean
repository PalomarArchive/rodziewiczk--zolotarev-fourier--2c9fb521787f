module
public import Zolotarev.Support.ExtractedFourier
public import Mathlib.Analysis.Calculus.ParametricIntegral
@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Real Topology

namespace BerryEsseen
/-- Integral formula `f(t) = ∫ x, exp (t * x * I) ∂P`. -/
theorem marginalCharFun_apply (P : ProbabilityMeasure ℝ) (t : ℝ) :
    marginalCharFun P t = ∫ x : ℝ, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) ∂(P : Measure ℝ) :=
  MeasureTheory.charFun_apply_real t

/-- Normalization `f(0) = 1` for every probability measure `P`. -/
@[simp]
theorem marginalCharFun_zero (P : ProbabilityMeasure ℝ) :
    marginalCharFun P 0 = 1 := by
  simp [marginalCharFun]

/-- Modulus bound `‖f(t)‖ ≤ 1` for every probability measure `P` and frequency `t`. -/
theorem norm_marginalCharFun_le_one (P : ProbabilityMeasure ℝ) (t : ℝ) :
    ‖marginalCharFun P t‖ ≤ 1 := by
  unfold marginalCharFun
  simpa using MeasureTheory.norm_charFun_le (μ := (P : Measure ℝ)) t
theorem pi_lt_twenty_two_div_seven : Real.pi < (22 / 7 : ℝ) := by
  linarith [Real.pi_lt_d4]
theorem cos_le_one_sub_sq_div_two_add_pow4_div_24 (u : ℝ) :
    Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 :=
  cos_le_one_sub_sq_div_two_add_pow_four_div_twenty_four u
theorem sin_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x :=
  Real.sin_le hx
theorem sub_cube_div_six_le_sin {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  have hh : MonotoneOn (fun u : ℝ => Real.sin u - (u - u^3/6)) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) ?_
    intro u hu
    have hd : HasDerivAt (fun v : ℝ => Real.sin v - (v - v^3/6))
        (Real.cos u - (1-3*u^(3-1)*1/6)) u :=
      (Real.hasDerivAt_sin u).sub ((hasDerivAt_id' u).sub
        (((hasDerivAt_id' u).pow 3).div_const 6))
    rw [hd.deriv]
    norm_num
    nlinarith [show 1-u^2/2 ≤ Real.cos u from Real.one_sub_sq_div_two_le_cos]
  have h := hh (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx hx
  dsimp at h
  linarith [Real.sin_zero]
/-! ## 1. Gaussian Gil–Pelaez sine integral (`sections/fourier.tex`, line 1941) -/

/-- Symmetry at zero gives `gaussianCDF 0 = 1 / 2`. -/
@[simp]
theorem gaussianCDF_zero : gaussianCDF 0 = 1 / 2 := by
  have h := gaussianCDF_neg 0
  rw [neg_zero] at h
  linarith

/-- Lebesgue integrability of `u ↦ exp(-u^2 / 2)` on `ℝ`. -/
theorem integrable_exp_neg_sq_div_two :
    Integrable (fun u : ℝ => Real.exp (-u ^ 2 / 2)) := by
  have h := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  refine h.congr (Eventually.of_forall fun u => ?_)
  dsimp only
  congr 1
  ring

/-- Integrability of `u ↦ cos(u * z) * exp(-u^2 / 2)` on `(0, ∞)`. -/
theorem integrableOn_cos_mul_exp_neg_sq_div_two (z : ℝ) :
    IntegrableOn (fun u : ℝ => Real.cos (u * z) * Real.exp (-u ^ 2 / 2)) (Set.Ioi 0) := by
  refine integrable_exp_neg_sq_div_two.integrableOn.mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with u
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one _)

/-- Half-line Gaussian cosine Fourier integral:
`∫_{u > 0} cos(u * z) * exp(-u^2 / 2) du = π * φ(z)` for every `z : ℝ`. -/
theorem integral_Ioi_cos_mul_exp_neg_sq_div_two (z : ℝ) :
    (∫ u in Set.Ioi (0 : ℝ), Real.cos (u * z) * Real.exp (-u ^ 2 / 2)) =
      Real.pi * gaussianPDFReal 0 1 z := by
  have hcexp := congrArg Complex.re (integral_cexp_mul_gaussianPDFReal z)
  have hcont_pdf : Continuous (gaussianPDFReal 0 1) := by
    unfold gaussianPDFReal; fun_prop
  have hint_c :
      Integrable (fun u : ℝ =>
        Complex.exp ((z : ℂ) * (u : ℂ) * Complex.I) * (gaussianPDFReal 0 1 u : ℂ)) := by
    refine (integrable_gaussianPDFReal 0 1).norm.mono'
      (((Complex.continuous_exp.comp (by fun_prop)).mul
        (Complex.continuous_ofReal.comp hcont_pdf)).aestronglyMeasurable) ?_
    filter_upwards with u
    have hexp : Complex.exp ((z : ℂ) * (u : ℂ) * Complex.I) =
        Complex.exp (((z * u : ℝ) : ℂ) * Complex.I) := by push_cast; rfl
    rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
  have hre_comm :
      (∫ u : ℝ, (Complex.exp ((z : ℂ) * (u : ℂ) * Complex.I) *
        (gaussianPDFReal 0 1 u : ℂ)).re) =
      (∫ u : ℝ, Complex.exp ((z : ℂ) * (u : ℂ) * Complex.I) *
        (gaussianPDFReal 0 1 u : ℂ)).re := by
    simpa only [Complex.reCLM_apply] using Complex.reCLM.integral_comp_comm hint_c
  rw [← hre_comm] at hcexp
  have hre_lhs :
      (fun u : ℝ => (Complex.exp ((z : ℂ) * (u : ℂ) * Complex.I) *
          (gaussianPDFReal 0 1 u : ℂ)).re) =
        fun u : ℝ => Real.cos (|u| * z) * gaussianPDFReal 0 1 |u| := by
    funext u
    have hexp : Complex.exp ((z : ℂ) * (u : ℂ) * Complex.I) =
        (Real.cos (u * z) : ℂ) + (Real.sin (u * z) : ℂ) * Complex.I := by
      have harg : (z : ℂ) * (u : ℂ) * Complex.I = ((u * z : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hcos : Real.cos (|u| * z) = Real.cos (u * z) := by
      rcases le_total 0 u with hu | hu
      · rw [abs_of_nonneg hu]
      · rw [abs_of_nonpos hu, neg_mul, Real.cos_neg]
    have hpdf : gaussianPDFReal 0 1 |u| = gaussianPDFReal 0 1 u := by
      unfold gaussianPDFReal
      simp [sq_abs]
    rw [hexp, hcos, hpdf]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
  have hre_rhs :
      (Complex.exp (-((z : ℂ) ^ 2 / 2))).re = Real.exp (-z ^ 2 / 2) := by
    have hcast : -((z : ℂ) ^ 2 / 2) = ((-z ^ 2 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, ← Complex.ofReal_exp, Complex.ofReal_re]
  rw [hre_lhs, hre_rhs,
    integral_comp_abs (f := fun u : ℝ => Real.cos (u * z) * gaussianPDFReal 0 1 u)] at hcexp
  set I := ∫ u in Set.Ioi (0 : ℝ), Real.cos (u * z) * Real.exp (-u ^ 2 / 2)
  set S := Real.sqrt (2 * Real.pi)
  have hfactor :
      (∫ u in Set.Ioi (0 : ℝ), Real.cos (u * z) * gaussianPDFReal 0 1 u) = S⁻¹ * I := by
    dsimp [I, S]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    unfold gaussianPDFReal
    simp only [NNReal.coe_one, mul_one, sub_zero]
    ring
  rw [hfactor] at hcexp
  have hS_pos : 0 < S := by dsimp [S]; positivity
  have hsq_S : S ^ 2 = 2 * Real.pi := by dsimp [S]; exact Real.sq_sqrt (by positivity)
  have hpdf_z : gaussianPDFReal 0 1 z = S⁻¹ * Real.exp (-z ^ 2 / 2) := by
    unfold gaussianPDFReal
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rfl
  rw [hpdf_z]
  have h1 : 2 * (S⁻¹ * I) * S = Real.exp (-z ^ 2 / 2) * S := by rw [hcexp]
  have h2 : 2 * (S⁻¹ * I) * S = 2 * I := by field_simp [hS_pos.ne']
  have h3 : Real.pi * (S⁻¹ * Real.exp (-z ^ 2 / 2)) = Real.exp (-z ^ 2 / 2) * S / 2 := by
    field_simp [hS_pos.ne']
    rw [hsq_S]
    ring
  linarith

/-- Lebesgue integrability of the Gaussian Gil–Pelaez integrand
`u ↦ (sin(u * z) / u) * exp(-u^2 / 2)` on `(0, ∞)` for every `z : ℝ`. -/
theorem integrableOn_gilPelaez_gaussian (z : ℝ) :
    IntegrableOn (fun u : ℝ => Real.sin (u * z) / u * Real.exp (-u ^ 2 / 2)) (Set.Ioi 0) := by
  refine (integrable_exp_neg_sq_div_two.integrableOn.const_mul |z|).mono'
    (ContinuousOn.aestronglyMeasurable
      (by
        refine ContinuousOn.mul (ContinuousOn.div (by fun_prop) continuousOn_id ?_) (by fun_prop)
        intro u hu
        exact (Set.mem_Ioi.mp hu).ne')
      measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu_pos : 0 < u := hu
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hu_pos, abs_of_pos (Real.exp_pos _)]
  have hsin : |Real.sin (u * z)| / u ≤ |z| := by
    rw [div_le_iff₀ hu_pos]
    calc
      |Real.sin (u * z)| ≤ |u * z| := Real.abs_sin_le_abs
      _ = |z| * u := by rw [abs_mul, abs_of_pos hu_pos, mul_comm]
  exact mul_le_mul_of_nonneg_right hsin (Real.exp_pos _).le

/-- Derivative under the integral sign for the Gaussian Gil–Pelaez sine integral. -/
theorem hasDerivAt_gilPelaez_gaussian_integral (z : ℝ) :
    HasDerivAt
      (fun x : ℝ => ∫ u in Set.Ioi (0 : ℝ), Real.sin (u * x) / u * Real.exp (-u ^ 2 / 2))
      (Real.pi * gaussianPDFReal 0 1 z) z := by
  let μ : Measure ℝ := volume.restrict (Set.Ioi 0)
  have hmeas_F : ∀ x : ℝ,
      AEStronglyMeasurable (fun u : ℝ => Real.sin (u * x) / u * Real.exp (-u ^ 2 / 2)) μ :=
    fun x => (integrableOn_gilPelaez_gaussian x).aestronglyMeasurable
  have hint_F0 : Integrable (fun u : ℝ => Real.sin (u * z) / u * Real.exp (-u ^ 2 / 2)) μ :=
    integrableOn_gilPelaez_gaussian z
  have hmeas_F' :
      AEStronglyMeasurable (fun u : ℝ => Real.cos (u * z) * Real.exp (-u ^ 2 / 2)) μ :=
    (integrableOn_cos_mul_exp_neg_sq_div_two z).aestronglyMeasurable
  have hbound : ∀ᵐ u ∂μ, ∀ x ∈ Metric.ball z 1,
      ‖Real.cos (u * x) * Real.exp (-u ^ 2 / 2)‖ ≤ Real.exp (-u ^ 2 / 2) := by
    refine Eventually.of_forall fun u x _ => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hint_bound : Integrable (fun u : ℝ => Real.exp (-u ^ 2 / 2)) μ :=
    integrable_exp_neg_sq_div_two.integrableOn
  have hderiv : ∀ᵐ u ∂μ, ∀ x ∈ Metric.ball z 1,
      HasDerivAt (fun x : ℝ => Real.sin (u * x) / u * Real.exp (-u ^ 2 / 2))
        (Real.cos (u * x) * Real.exp (-u ^ 2 / 2)) x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu x _
    have hu0 : u ≠ 0 := (Set.mem_Ioi.mp hu).ne'
    have h1 : HasDerivAt (fun x : ℝ => u * x) u x := by
      simpa using (hasDerivAt_id' x).const_mul u
    have h2 : HasDerivAt (fun x : ℝ => Real.sin (u * x)) (Real.cos (u * x) * u) x :=
      h1.sin
    convert (h2.div_const u).mul_const (Real.exp (-u ^ 2 / 2)) using 1
    field_simp [hu0]
  have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ)
    (F := fun x u : ℝ => Real.sin (u * x) / u * Real.exp (-u ^ 2 / 2))
    (F' := fun x u : ℝ => Real.cos (u * x) * Real.exp (-u ^ 2 / 2))
    (bound := fun u : ℝ => Real.exp (-u ^ 2 / 2))
    (s := Metric.ball z 1) (Metric.ball_mem_nhds z zero_lt_one)
    (Eventually.of_forall hmeas_F) hint_F0 hmeas_F' hbound hint_bound hderiv
  rw [← integral_Ioi_cos_mul_exp_neg_sq_div_two z]
  exact hdom.2

/-- **Gaussian Gil–Pelaez sine integral** (`sections/fourier.tex`, line 1941):
for every `z : ℝ`,
`gaussianCDF z = 1 / 2 + (1 / π) * ∫_{u > 0} (sin(u * z) / u) * exp(-u^2 / 2) du`. -/
theorem gaussianCDF_eq_gilPelaez (z : ℝ) :
    gaussianCDF z =
      1 / 2 + (1 / Real.pi) *
        ∫ u in Set.Ioi (0 : ℝ), Real.sin (u * z) / u * Real.exp (-u ^ 2 / 2) := by
  let G : ℝ → ℝ := fun x =>
    gaussianCDF x -
      (1 / 2 + (1 / Real.pi) *
        ∫ u in Set.Ioi (0 : ℝ), Real.sin (u * x) / u * Real.exp (-u ^ 2 / 2))
  have hderiv : ∀ x : ℝ, HasDerivAt G 0 x := by
    intro x
    have h1 := hasDerivAt_gaussianCDF x
    have h2 := (hasDerivAt_gilPelaez_gaussian_integral x).const_mul (1 / Real.pi)
    have h3 : HasDerivAt
        (fun y : ℝ => 1 / 2 + (1 / Real.pi) *
          ∫ u in Set.Ioi (0 : ℝ), Real.sin (u * y) / u * Real.exp (-u ^ 2 / 2))
        (gaussianPDFReal 0 1 x) x := by
      convert h2.const_add (1 / 2 : ℝ) using 1
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hpi]
    convert h1.fun_sub h3 using 1
    ring
  have hdiff : Differentiable ℝ G := fun x => (hderiv x).differentiableAt
  have hconst : G z = G 0 := by
    apply is_const_of_deriv_eq_zero hdiff
    intro x
    exact (hderiv x).deriv
  have hG0 : G 0 = 0 := by
    dsimp [G]
    simp
  rw [hG0] at hconst
  dsimp [G] at hconst
  linarith

/-- Integrability of the scaled Gaussian Gil–Pelaez integrand
`t ↦ (sin(c * t * H) / t) * exp(-n * c^2 * t^2 / 2)` on `(0, ∞)` for `0 < n`, `0 < c`. -/
theorem integrableOn_gilPelaez_gaussian_scaled {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c)
    (H : ℝ) :
    IntegrableOn
      (fun t : ℝ => Real.sin (c * t * H) / t * Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2))
      (Set.Ioi 0) := by
  have hb : 0 < (n : ℝ) * c ^ 2 / 2 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    positivity
  have hgauss : IntegrableOn (fun t : ℝ => Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2)) (Set.Ioi 0) := by
    refine (integrable_exp_neg_mul_sq hb).integrableOn.congr_fun (fun t _ => ?_) measurableSet_Ioi
    dsimp only
    congr 1
    ring
  refine (hgauss.const_mul (c * |H|)).mono'
    (ContinuousOn.aestronglyMeasurable
      (by
        refine ContinuousOn.mul (ContinuousOn.div (by fun_prop) continuousOn_id ?_) (by fun_prop)
        intro t ht
        exact (Set.mem_Ioi.mp ht).ne')
      measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht_pos : 0 < t := ht
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos ht_pos, abs_of_pos (Real.exp_pos _)]
  have hsin : |Real.sin (c * t * H)| / t ≤ c * |H| := by
    rw [div_le_iff₀ ht_pos]
    calc
      |Real.sin (c * t * H)| ≤ |c * t * H| := Real.abs_sin_le_abs
      _ = c * |H| * t := by
        rw [abs_mul, abs_mul, abs_of_pos hc, abs_of_pos ht_pos]
        ring
  exact mul_le_mul_of_nonneg_right hsin (Real.exp_pos _).le

/-- Scaled Gaussian Gil–Pelaez sine integral at `u = √n * c * t` (`0 < n`, `0 < c`, `H = z * √n`). -/
theorem gaussianCDF_eq_gilPelaez_scaled {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c) (z : ℝ) :
    gaussianCDF z =
      1 / 2 + (1 / Real.pi) *
        ∫ t in Set.Ioi (0 : ℝ),
          Real.sin (c * t * (z * Real.sqrt (n : ℝ))) / t *
            Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  set α := Real.sqrt (n : ℝ) * c
  have hα : 0 < α := mul_pos hsqrt_pos hc
  let g : ℝ → ℝ := fun u => Real.sin (u * z) / u * Real.exp (-u ^ 2 / 2)
  have hcomp := integral_comp_mul_left_Ioi g 0 hα
  simp only [mul_zero, smul_eq_mul] at hcomp
  have hlhs :
      (∫ t in Set.Ioi (0 : ℝ), g (α * t)) =
        α⁻¹ * ∫ t in Set.Ioi (0 : ℝ),
          Real.sin (c * t * (z * Real.sqrt (n : ℝ))) / t *
            Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : t ≠ 0 := (Set.mem_Ioi.mp ht).ne'
    dsimp [g, α]
    have harg : Real.sqrt (n : ℝ) * c * t * z = c * t * (z * Real.sqrt (n : ℝ)) := by ring
    have hexp : -(Real.sqrt (n : ℝ) * c * t) ^ 2 / 2 = -(n : ℝ) * c ^ 2 * t ^ 2 / 2 := by
      have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      linear_combination -(c ^ 2 * t ^ 2 / 2) * hsq
    rw [harg, hexp]
    field_simp [hsqrt_pos.ne', hc.ne', ht0]
  rw [hlhs] at hcomp
  have heq :
      (∫ u in Set.Ioi (0 : ℝ), g u) =
        ∫ t in Set.Ioi (0 : ℝ),
          Real.sin (c * t * (z * Real.sqrt (n : ℝ))) / t *
            Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2) :=
    mul_left_cancel₀ (inv_ne_zero hα.ne') hcomp.symm
  rw [gaussianCDF_eq_gilPelaez z]
  dsimp [g] at heq
  rw [heq]

/-- Raw-threshold `H` form of the scaled Gaussian Gil–Pelaez sine integral (`z = H / √n`). -/
theorem gaussianCDF_div_sqrt_eq_gilPelaez {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c) (H : ℝ) :
    gaussianCDF (H / Real.sqrt (n : ℝ)) =
      1 / 2 + (1 / Real.pi) *
        ∫ t in Set.Ioi (0 : ℝ),
          Real.sin (c * t * H) / t * Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2) := by
  have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
  rw [gaussianCDF_eq_gilPelaez_scaled hn hc (H / Real.sqrt (n : ℝ)), div_mul_cancel₀ H hsqrt_ne]

/-! ## 2. Exponential integral `E_1(a)` bounds (`sections/fourier.tex`, lines 1951–1956) -/

private theorem hasDerivAt_exp_neg (v : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-v)) v := by
  simpa using (hasDerivAt_neg v).exp

private theorem hasDerivAt_neg_exp_neg (v : ℝ) :
    HasDerivAt (fun x : ℝ => -Real.exp (-x)) (Real.exp (-v)) v := by
  convert (hasDerivAt_exp_neg v).neg using 1
  ring

/-- Integrability of `v ↦ exp(-v)` on `(a, ∞)`. -/
theorem integrableOn_exp_neg_Ioi (a : ℝ) :
    IntegrableOn (fun v : ℝ => Real.exp (-v)) (Set.Ioi a) := by
  exact integrableOn_Ioi_deriv_of_nonneg
    ((by fun_prop : Continuous (fun x : ℝ => -Real.exp (-x))).continuousWithinAt)
    (fun v _ => hasDerivAt_neg_exp_neg v)
    (fun v _ => (Real.exp_pos (-v)).le)
    (by simpa using Real.tendsto_exp_neg_atTop_nhds_zero.neg)

/-- Exact tail integral `∫_{v > a} exp(-v) dv = exp(-a)`. -/
theorem integral_Ioi_exp_neg (a : ℝ) :
    (∫ v in Set.Ioi a, Real.exp (-v)) = Real.exp (-a) := by
  have htend : Tendsto (fun x : ℝ => -Real.exp (-x)) atTop (nhds 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.neg
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun v _ => hasDerivAt_neg_exp_neg v) (integrableOn_exp_neg_Ioi a) htend
  linarith

/-- Integrability of `v ↦ exp(-v) / v` on `(a, ∞)` for `0 < a` (`sections/fourier.tex`, line 1951). -/
theorem integrableOn_expIntegralE1 {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun v : ℝ => Real.exp (-v) / v) (Set.Ioi a) := by
  refine ((integrableOn_exp_neg_Ioi a).const_mul (1 / a)).mono'
    (ContinuousOn.aestronglyMeasurable
      (by
        refine ContinuousOn.div (by fun_prop) continuousOn_id ?_
        intro v hv
        exact (ha.trans (Set.mem_Ioi.mp hv)).ne')
      measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  have hv_pos : 0 < v := ha.trans hv
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos hv_pos]
  calc
    Real.exp (-v) / v ≤ Real.exp (-v) / a :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le ha hv.le
    _ = 1 / a * Real.exp (-v) := by ring

/-- Nonnegativity `0 ≤ expIntegralE1 a` for `0 ≤ a`. -/
theorem expIntegralE1_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ expIntegralE1 a := by
  unfold expIntegralE1
  refine setIntegral_nonneg measurableSet_Ioi fun v hv => ?_
  have hv_pos : 0 < v := ha.trans_lt hv
  exact div_nonneg (Real.exp_pos _).le hv_pos.le

/-- Coarse upper bound `E_1(a) ≤ exp(-a) / a` for `0 < a` (`sections/fourier.tex`, line 1951). -/
theorem expIntegralE1_le_exp_div {a : ℝ} (ha : 0 < a) :
    expIntegralE1 a ≤ Real.exp (-a) / a := by
  unfold expIntegralE1
  calc
    (∫ v in Set.Ioi a, Real.exp (-v) / v) ≤
        ∫ v in Set.Ioi a, (1 / a) * Real.exp (-v) := by
      refine setIntegral_mono_on (integrableOn_expIntegralE1 ha)
        ((integrableOn_exp_neg_Ioi a).const_mul (1 / a)) measurableSet_Ioi fun v hv => ?_
      calc
        Real.exp (-v) / v ≤ Real.exp (-v) / a :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le ha (Set.mem_Ioi.mp hv).le
        _ = (1 / a) * Real.exp (-v) := by ring
    _ = (1 / a) * ∫ v in Set.Ioi a, Real.exp (-v) := integral_const_mul _ _
    _ = Real.exp (-a) / a := by rw [integral_Ioi_exp_neg]; ring

/-- **Sharpened exponential-integral bound** (`sections/fourier.tex`, line 1955):
for `0 < a`, `E_1(a) ≤ exp(-a) * (1 / a - 1 / (a + 1)^2)`. -/
theorem expIntegralE1_le_sharpened {a : ℝ} (ha : 0 < a) :
    expIntegralE1 a ≤ Real.exp (-a) * (1 / a - 1 / (a + 1) ^ 2) := by
  let G : ℝ → ℝ := fun v => -(Real.exp (-v) * (1 / v - 1 / (v + 1) ^ 2))
  let g : ℝ → ℝ := fun v =>
    Real.exp (-v) * (1 / v + 1 / v ^ 2 - 1 / (v + 1) ^ 2 - 2 / (v + 1) ^ 3)
  have hderiv : ∀ v ∈ Set.Ici a, HasDerivAt G (g v) v := by
    intro v hv
    have hv_pos : 0 < v := ha.trans_le hv
    have hv0 : v ≠ 0 := hv_pos.ne'
    have hv1 : v + 1 ≠ 0 := by linarith
    have hexp := hasDerivAt_exp_neg v
    have hinv1 : HasDerivAt (fun x : ℝ => 1 / x) (-1 / v ^ 2) v := by
      convert hasDerivAt_inv hv0 using 1
      · ext x; simp [one_div]
      · field_simp [hv0]
    have hsq : HasDerivAt (fun x : ℝ => (x + 1) ^ 2) (2 * (v + 1)) v := by
      convert ((hasDerivAt_id' v).add_const (1 : ℝ)).pow 2 using 1
      ring
    have hinv2 : HasDerivAt (fun x : ℝ => 1 / (x + 1) ^ 2) (-2 / (v + 1) ^ 3) v := by
      convert hsq.inv (pow_ne_zero 2 hv1) using 1
      · ext x; simp [one_div]
      · field_simp [hv1]
    have hprod := hexp.fun_mul (hinv1.fun_sub hinv2)
    convert hprod.neg using 1
    dsimp [g]; ring
  have hg_int : IntegrableOn g (Set.Ioi a) := by
    have hbound : IntegrableOn (fun v : ℝ => (1 / a + 1 / a ^ 2) * Real.exp (-v)) (Set.Ioi a) :=
      (integrableOn_exp_neg_Ioi a).const_mul (1 / a + 1 / a ^ 2)
    refine hbound.mono'
      (ContinuousOn.aestronglyMeasurable
        (by
          dsimp [g]
          refine ContinuousOn.mul (by fun_prop) ?_
          refine ContinuousOn.sub (ContinuousOn.sub (ContinuousOn.add ?_ ?_) ?_) ?_
          · exact ContinuousOn.div continuousOn_const continuousOn_id
              fun v hv => (ha.trans (Set.mem_Ioi.mp hv)).ne'
          · exact ContinuousOn.div continuousOn_const (continuousOn_id.pow 2)
              fun v hv => pow_ne_zero 2 (ha.trans (Set.mem_Ioi.mp hv)).ne'
          · exact ContinuousOn.div continuousOn_const ((continuousOn_id.add continuousOn_const).pow 2)
              fun v hv => pow_ne_zero 2 (by linarith [Set.mem_Ioi.mp hv])
          · exact ContinuousOn.div continuousOn_const ((continuousOn_id.add continuousOn_const).pow 3)
              fun v hv => pow_ne_zero 3 (by linarith [Set.mem_Ioi.mp hv]))
        measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv_pos : 0 < v := ha.trans hv
    have hgap :
        1 / v ^ 2 - 1 / (v + 1) ^ 2 - 2 / (v + 1) ^ 3 =
          (3 * v + 1) / (v ^ 2 * (v + 1) ^ 3) := by
      have hv0 : v ≠ 0 := hv_pos.ne'
      have hv1 : v + 1 ≠ 0 := by linarith
      field_simp [hv0, hv1]
      ring
    have hgap_nn : 0 ≤ 1 / v ^ 2 - 1 / (v + 1) ^ 2 - 2 / (v + 1) ^ 3 := by
      rw [hgap]
      positivity
    have hg_nn : 0 ≤ g v := by
      dsimp [g]
      exact mul_nonneg (Real.exp_pos _).le (by linarith [div_pos zero_lt_one hv_pos])
    rw [Real.norm_eq_abs, abs_of_nonneg hg_nn]
    dsimp [g]
    have h1 : 1 / v ≤ 1 / a := one_div_le_one_div_of_le ha hv.le
    have h2 : 1 / v ^ 2 ≤ 1 / a ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos ha) (pow_le_pow_left₀ ha.le hv.le 2)
    have h3 : 0 ≤ 1 / (v + 1) ^ 2 + 2 / (v + 1) ^ 3 := by positivity
    nlinarith [Real.exp_pos (-v)]
  have htend : Tendsto G atTop (nhds 0) := by
    have htop : Tendsto (fun v : ℝ => Real.exp (-v)) atTop (nhds 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero
    refine squeeze_zero_norm' ?_ htop
    filter_upwards [eventually_ge_atTop (max a 1)] with v hv
    have hv1 : 1 ≤ v := le_trans (le_max_right a 1) hv
    have hv_pos : 0 < v := by linarith
    dsimp [G]
    simp only [abs_neg, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hsub_nn : 0 ≤ 1 / v - 1 / (v + 1) ^ 2 := by
      have : v ≤ (v + 1) ^ 2 := by nlinarith
      exact sub_nonneg.mpr (one_div_le_one_div_of_le hv_pos this)
    have hsub_le : 1 / v - 1 / (v + 1) ^ 2 ≤ 1 := by
      have : 1 / v ≤ 1 := div_le_one_of_le₀ hv1 hv_pos.le
      have : 0 ≤ 1 / (v + 1) ^ 2 := by positivity
      linarith
    rw [abs_of_nonneg hsub_nn]
    exact mul_le_of_le_one_right (Real.exp_pos _).le hsub_le
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hg_int htend
  have hmono : expIntegralE1 a ≤ ∫ v in Set.Ioi a, g v := by
    unfold expIntegralE1
    refine setIntegral_mono_on (integrableOn_expIntegralE1 ha) hg_int measurableSet_Ioi fun v hv => ?_
    have hv_pos : 0 < v := ha.trans hv
    have hgap :
        1 / v ^ 2 - 1 / (v + 1) ^ 2 - 2 / (v + 1) ^ 3 =
          (3 * v + 1) / (v ^ 2 * (v + 1) ^ 3) := by
      have hv0 : v ≠ 0 := hv_pos.ne'
      have hv1 : v + 1 ≠ 0 := by linarith
      field_simp [hv0, hv1]
      ring
    have hgap_nn : 0 ≤ 1 / v ^ 2 - 1 / (v + 1) ^ 2 - 2 / (v + 1) ^ 3 := by
      rw [hgap]
      positivity
    dsimp [g]
    have hrew : Real.exp (-v) / v = Real.exp (-v) * (1 / v) := by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  dsimp [G] at hftc
  linarith

/-- Derivative of `expIntegralE1` on `(0, ∞)`: `(d/da) E_1(a) = -exp(-a) / a`. -/
theorem hasDerivAt_expIntegralE1 {a : ℝ} (ha : 0 < a) :
    HasDerivAt expIntegralE1 (-(Real.exp (-a) / a)) a := by
  let a₀ : ℝ := a / 2
  have ha₀ : 0 < a₀ := by dsimp [a₀]; positivity
  have ha₀_lt : a₀ < a := by dsimp [a₀]; linarith
  let f : ℝ → ℝ := fun v => Real.exp (-v) / v
  have hf_int_a0 : IntegrableOn f (Set.Ioi a₀) := integrableOn_expIntegralE1 ha₀
  have hcont_at : ContinuousAt f a := by
    dsimp [f]
    exact ((Real.continuous_exp.comp continuous_neg).continuousAt).div continuousAt_id ha.ne'
  have hmeas_at : StronglyMeasurableAtFilter f (nhds a) volume :=
    (show Measurable f by dsimp [f]; fun_prop).stronglyMeasurable.stronglyMeasurableAtFilter
  have hint_ivl : IntervalIntegrable f volume a₀ a := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha₀_lt.le]
    exact hf_int_a0.mono_set Set.Ioc_subset_Ioi_self
  have hprim := intervalIntegral.integral_hasDerivAt_right hint_ivl hmeas_at hcont_at
  have heq : expIntegralE1 =ᶠ[nhds a] fun x => expIntegralE1 a₀ - ∫ v in a₀..x, f v := by
    filter_upwards [Ioi_mem_nhds ha₀_lt] with x hx
    have hx_le : a₀ ≤ x := (Set.mem_Ioi.mp hx).le
    have hx_pos : 0 < x := ha₀.trans hx
    unfold expIntegralE1
    rw [intervalIntegral.integral_of_le hx_le]
    have hunion : Set.Ioi a₀ = Set.Ioc a₀ x ∪ Set.Ioi x := (Set.Ioc_union_Ioi_eq_Ioi hx_le).symm
    have hdisj : Disjoint (Set.Ioc a₀ x) (Set.Ioi x) := Set.Ioc_disjoint_Ioi le_rfl
    have hsplit :
        (∫ v in Set.Ioi a₀, f v) = (∫ v in Set.Ioc a₀ x, f v) + ∫ v in Set.Ioi x, f v := by
      rw [hunion]
      exact setIntegral_union hdisj measurableSet_Ioi
        (hf_int_a0.mono_set Set.Ioc_subset_Ioi_self) (integrableOn_expIntegralE1 hx_pos)
    dsimp [f] at hsplit ⊢
    linarith
  exact (hprim.const_sub (expIntegralE1 a₀)).congr_of_eventuallyEq heq

/-- Integrability of `t ↦ exp(-k * t^2) / t` on `(τ, ∞)` for `0 < k`, `0 < τ`. -/
theorem integrableOn_exp_neg_sq_div_id {k τ : ℝ} (hk : 0 < k) (hτ : 0 < τ) :
    IntegrableOn (fun t : ℝ => Real.exp (-k * t ^ 2) / t) (Set.Ioi τ) := by
  have hgauss : IntegrableOn (fun t : ℝ => Real.exp (-k * t ^ 2)) (Set.Ioi τ) :=
    (integrable_exp_neg_mul_sq hk).integrableOn
  refine (hgauss.const_mul (1 / τ)).mono'
    (ContinuousOn.aestronglyMeasurable
      (ContinuousOn.div (by fun_prop) continuousOn_id fun t ht => (hτ.trans ht).ne')
      measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht_pos : 0 < t := hτ.trans ht
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos ht_pos]
  calc
    Real.exp (-k * t ^ 2) / t ≤ Real.exp (-k * t ^ 2) / τ :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le hτ ht.le
    _ = (1 / τ) * Real.exp (-k * t ^ 2) := by ring

/-- Exact Gaussian tail identity `∫_{t > τ} exp(-k * t^2) / t dt = E_1(k * τ^2) / 2`
for `0 < k`, `0 < τ` (`sections/fourier.tex`, line 1947). -/
theorem integral_Ioi_exp_neg_sq_div_id {k τ : ℝ} (hk : 0 < k) (hτ : 0 < τ) :
    (∫ t in Set.Ioi τ, Real.exp (-k * t ^ 2) / t) = expIntegralE1 (k * τ ^ 2) / 2 := by
  let F : ℝ → ℝ := fun t => -(expIntegralE1 (k * t ^ 2) / 2)
  have hderiv : ∀ t ∈ Set.Ici τ, HasDerivAt F (Real.exp (-k * t ^ 2) / t) t := by
    intro t ht
    have ht_pos : 0 < t := hτ.trans_le ht
    have hkt2 : 0 < k * t ^ 2 := by positivity
    have hinner : HasDerivAt (fun s : ℝ => k * s ^ 2) (2 * k * t) t := by
      convert ((hasDerivAt_id' t).pow 2).const_mul k using 1
      ring
    have hcomp := (hasDerivAt_expIntegralE1 hkt2).comp t hinner
    convert (hcomp.div_const 2).neg using 1
    · ext s; rfl
    · have hexp_arg : -(k * t ^ 2) = -k * t ^ 2 := by ring
      rw [hexp_arg]
      field_simp [hk.ne', ht_pos.ne']
  have htend : Tendsto F atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ (show Tendsto (fun t : ℝ => (1 / (2 * k)) * t⁻¹) atTop (nhds 0) by
      simpa using tendsto_inv_atTop_zero.const_mul (1 / (2 * k)))
    filter_upwards [eventually_ge_atTop (max τ 1)] with t ht
    have ht1 : 1 ≤ t := le_trans (le_max_right τ 1) ht
    have ht_pos : 0 < t := by linarith
    have hkt2 : 0 < k * t ^ 2 := by positivity
    have hF_norm : ‖F t‖ = expIntegralE1 (k * t ^ 2) / 2 := by
      dsimp [F]
      rw [abs_neg, abs_of_nonneg (div_nonneg (expIntegralE1_nonneg hkt2.le) zero_le_two)]
    rw [hF_norm]
    have hle := expIntegralE1_le_exp_div hkt2
    have hexp_le : Real.exp (-(k * t ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have ht_le : t ≤ t ^ 2 := by nlinarith
    calc
      expIntegralE1 (k * t ^ 2) / 2 ≤ (Real.exp (-(k * t ^ 2)) / (k * t ^ 2)) / 2 := by linarith
      _ ≤ (1 / (k * t ^ 2)) / 2 := by gcongr
      _ = (1 / (2 * k)) * (1 / t ^ 2) := by ring
      _ ≤ (1 / (2 * k)) * t⁻¹ := by
        rw [← one_div]
        exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le ht_pos ht_le) (by positivity)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_exp_neg_sq_div_id hk hτ) htend
  dsimp [F] at hftc
  linarith

/-! ## 3. Cotangent surplus and `K_2` modulus bounds (`sections/fourier.tex`, lines 1965–1984) -/

/-- Strict positivity of the denominator `1 - x^2/6 + x^4/120 - x^6/5040` of `cotSurplusRationalL`
on `[0, 6 / 5]` (`C15`, `CERT-FOURIER-COT-DENOM-POS`). -/
theorem cotSurplusDenom_pos {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 6 / 5) :
    0 < 1 - x ^ 2 / 6 + x ^ 4 / 120 - x ^ 6 / 5040 := by
  have hx2 : x ^ 2 ≤ 36 / 25 := by nlinarith
  have htail : 0 ≤ x ^ 4 * (42 - x ^ 2) := mul_nonneg (by positivity) (by linarith)
  nlinarith

/-- Strict positivity of the numerator factor `1/3 - x^2/30 + x^4/840` of `cotSurplusRationalL`
on `[0, 6 / 5]` (`C16`, `CERT-FOURIER-COT-NUM-POS`). -/
theorem cotSurplusNum_pos {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 6 / 5) :
    0 < 1 / 3 - x ^ 2 / 30 + x ^ 4 / 840 := by
  have hx2 : x ^ 2 ≤ 36 / 25 := by nlinarith
  have hx4 : 0 ≤ x ^ 4 := by positivity
  nlinarith

/-- Nonnegativity `0 ≤ cotSurplusRationalL x` on `[0, 6 / 5]`. -/
theorem cotSurplusRationalL_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 6 / 5) :
    0 ≤ cotSurplusRationalL x := by
  unfold cotSurplusRationalL
  exact div_nonneg (mul_nonneg hx0 (cotSurplusNum_pos hx0 hx1).le)
    (cotSurplusDenom_pos hx0 hx1).le

/-- Quintic upper Taylor bound `sin x ≤ x - x^3 / 6 + x^5 / 120` for `0 ≤ x`. -/
theorem sin_le_quintic_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  let f : ℝ → ℝ := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t
  have hcont : ContinuousOn f (Set.Ici 0) := by unfold f; fun_prop
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont (by unfold f; fun_prop) fun t _ => ?_
    have hpoly : HasDerivAt (fun u : ℝ => u - u ^ 3 / 6 + u ^ 5 / 120)
        (1 - t ^ 2 / 2 + t ^ 4 / 24) t := by
      have hp3 : HasDerivAt (fun u : ℝ => u ^ 3 / 6) (t ^ 2 / 2) t := by
        convert ((hasDerivAt_id' t).pow 3).div_const (6 : ℝ) using 1
        dsimp; ring
      have hp5 : HasDerivAt (fun u : ℝ => u ^ 5 / 120) (t ^ 4 / 24) t := by
        convert ((hasDerivAt_id' t).pow 5).div_const (120 : ℝ) using 1
        dsimp; ring
      exact ((hasDerivAt_id' t).fun_sub hp3).fun_add hp5
    have hd : HasDerivAt f ((1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) t :=
      hpoly.fun_sub (Real.hasDerivAt_sin t)
    rw [hd.deriv]
    linarith [cos_le_one_sub_sq_div_two_add_pow4_div_24 t]
  have h0 : f 0 ≤ f x := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx hx
  dsimp [f] at h0
  linarith [Real.sin_zero]

/-- Sextic lower Taylor bound `1 - x^2 / 2 + x^4 / 24 - x^6 / 720 ≤ cos x` for all `x : ℝ`. -/
theorem sextic_le_cos (x : ℝ) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  suffices hnn : ∀ y : ℝ, 0 ≤ y → 1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 ≤ Real.cos y by
    have h := hnn |x| (abs_nonneg x)
    have h4 : |x| ^ 4 = x ^ 4 := by calc |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
      _ = x ^ 4 := by rw [sq_abs]; ring
    have h6 : |x| ^ 6 = x ^ 6 := by calc |x| ^ 6 = (|x| ^ 2) ^ 3 := by ring
      _ = x ^ 6 := by rw [sq_abs]; ring
    rwa [sq_abs, h4, h6, Real.cos_abs] at h
  intro y hy
  let f : ℝ → ℝ := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)
  have hcont : ContinuousOn f (Set.Ici 0) := by unfold f; fun_prop
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont (by unfold f; fun_prop) fun t ht => ?_
    rw [interior_Ici] at ht
    have hpoly : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720)
        (-(t - t ^ 3 / 6 + t ^ 5 / 120)) t := by
      have hp2 : HasDerivAt (fun u : ℝ => u ^ 2 / 2) t t := by
        convert ((hasDerivAt_id' t).pow 2).div_const (2 : ℝ) using 1
        dsimp; ring
      have hp4 : HasDerivAt (fun u : ℝ => u ^ 4 / 24) (t ^ 3 / 6) t := by
        convert ((hasDerivAt_id' t).pow 4).div_const (24 : ℝ) using 1
        dsimp; ring
      have hp6 : HasDerivAt (fun u : ℝ => u ^ 6 / 720) (t ^ 5 / 120) t := by
        convert ((hasDerivAt_id' t).pow 6).div_const (720 : ℝ) using 1
        dsimp; ring
      convert (((hasDerivAt_const t (1 : ℝ)).fun_sub hp2).fun_add hp4).fun_sub hp6 using 1
      ring
    have hd : HasDerivAt f (-Real.sin t - -(t - t ^ 3 / 6 + t ^ 5 / 120)) t :=
      (Real.hasDerivAt_cos t).fun_sub hpoly
    rw [hd.deriv]
    linarith [sin_le_quintic_of_nonneg (Set.mem_Ioi.mp ht).le]
  have h0 : f 0 ≤ f y := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hy hy
  dsimp [f] at h0
  linarith [Real.cos_zero]

/-- Septic lower Taylor bound `x - x^3 / 6 + x^5 / 120 - x^7 / 5040 ≤ sin x` for `0 ≤ x`. -/
theorem septic_le_sin_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x := by
  let f : ℝ → ℝ := fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040)
  have hcont : ContinuousOn f (Set.Ici 0) := by unfold f; fun_prop
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont (by unfold f; fun_prop) fun t _ => ?_
    have hpoly : HasDerivAt (fun u : ℝ => u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040)
        (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720) t := by
      have hp3 : HasDerivAt (fun u : ℝ => u ^ 3 / 6) (t ^ 2 / 2) t := by
        convert ((hasDerivAt_id' t).pow 3).div_const (6 : ℝ) using 1
        dsimp; ring
      have hp5 : HasDerivAt (fun u : ℝ => u ^ 5 / 120) (t ^ 4 / 24) t := by
        convert ((hasDerivAt_id' t).pow 5).div_const (120 : ℝ) using 1
        dsimp; ring
      have hp7 : HasDerivAt (fun u : ℝ => u ^ 7 / 5040) (t ^ 6 / 720) t := by
        convert ((hasDerivAt_id' t).pow 7).div_const (5040 : ℝ) using 1
        dsimp; ring
      exact (((hasDerivAt_id' t).fun_sub hp3).fun_add hp5).fun_sub hp7
    have hd : HasDerivAt f (Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)) t :=
      (Real.hasDerivAt_sin t).fun_sub hpoly
    rw [hd.deriv]
    linarith [sextic_le_cos t]
  have h0 : f 0 ≤ f x := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx hx
  dsimp [f] at h0
  linarith [Real.sin_zero]

private theorem hasDerivAt_sin_sub_mul_cos (t : ℝ) :
    HasDerivAt (fun u : ℝ => Real.sin u - u * Real.cos u) (t * Real.sin t) t := by
  have hm := (hasDerivAt_id' t).fun_mul (Real.hasDerivAt_cos t)
  convert (Real.hasDerivAt_sin t).fun_sub hm using 1
  ring

/-- Nonnegativity `0 ≤ sin x - x * cos x` on `[0, π]`. -/
theorem sin_sub_mul_cos_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hxpi : x ≤ Real.pi) :
    0 ≤ Real.sin x - x * Real.cos x := by
  let f : ℝ → ℝ := fun t => Real.sin t - t * Real.cos t
  have hcont : ContinuousOn f (Set.Icc 0 Real.pi) := by unfold f; fun_prop
  have hmono : MonotoneOn f (Set.Icc 0 Real.pi) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 Real.pi) hcont (by unfold f; fun_prop)
      fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hasDerivAt_sin_sub_mul_cos t).deriv]
    exact mul_nonneg ht.1.le (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).le
  have h0 : f 0 ≤ f x := hmono ⟨le_rfl, Real.pi_pos.le⟩ ⟨hx0, hxpi⟩ hx0
  dsimp [f] at h0
  linarith [Real.sin_zero]

/-- Cubic upper bound `sin x - x * cos x ≤ x^3 / 3` for `0 ≤ x`. -/
theorem sin_sub_mul_cos_le_cube_div_three {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x - x * Real.cos x ≤ x ^ 3 / 3 := by
  let f : ℝ → ℝ := fun t => t ^ 3 / 3 - (Real.sin t - t * Real.cos t)
  have hcont : ContinuousOn f (Set.Ici 0) := by unfold f; fun_prop
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont (by unfold f; fun_prop) fun t ht => ?_
    rw [interior_Ici] at ht
    have ht_pos : 0 < t := ht
    have hp3 : HasDerivAt (fun u : ℝ => u ^ 3 / 3) (t ^ 2) t := by
      convert ((hasDerivAt_id' t).pow 3).div_const (3 : ℝ) using 1
      dsimp; ring
    have hd : HasDerivAt f (t ^ 2 - t * Real.sin t) t :=
      hp3.fun_sub (hasDerivAt_sin_sub_mul_cos t)
    rw [hd.deriv]
    nlinarith [sin_le_self_of_nonneg ht_pos.le]
  have h0 : f 0 ≤ f x := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx hx
  dsimp [f] at h0
  linarith [Real.sin_zero]

/-- Septic upper bound `sin x - x * cos x ≤ x^3 * (1 / 3 - x^2 / 30 + x^4 / 840)` for `0 ≤ x`. -/
theorem sin_sub_mul_cos_le_septic {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x - x * Real.cos x ≤ x ^ 3 * (1 / 3 - x ^ 2 / 30 + x ^ 4 / 840) := by
  let f : ℝ → ℝ := fun t =>
    (t ^ 3 / 3 - t ^ 5 / 30 + t ^ 7 / 840) - (Real.sin t - t * Real.cos t)
  have hcont : ContinuousOn f (Set.Ici 0) := by unfold f; fun_prop
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont (by unfold f; fun_prop) fun t ht => ?_
    rw [interior_Ici] at ht
    have ht_pos : 0 < t := ht
    have hpoly : HasDerivAt (fun u : ℝ => u ^ 3 / 3 - u ^ 5 / 30 + u ^ 7 / 840)
        (t * (t - t ^ 3 / 6 + t ^ 5 / 120)) t := by
      have hp3 : HasDerivAt (fun u : ℝ => u ^ 3 / 3) (t ^ 2) t := by
        convert ((hasDerivAt_id' t).pow 3).div_const (3 : ℝ) using 1
        dsimp; ring
      have hp5 : HasDerivAt (fun u : ℝ => u ^ 5 / 30) (t ^ 4 / 6) t := by
        convert ((hasDerivAt_id' t).pow 5).div_const (30 : ℝ) using 1
        dsimp; ring
      have hp7 : HasDerivAt (fun u : ℝ => u ^ 7 / 840) (t ^ 6 / 120) t := by
        convert ((hasDerivAt_id' t).pow 7).div_const (840 : ℝ) using 1
        dsimp; ring
      convert (hp3.fun_sub hp5).fun_add hp7 using 1
      ring
    have hd : HasDerivAt f (t * (t - t ^ 3 / 6 + t ^ 5 / 120) - t * Real.sin t) t :=
      hpoly.fun_sub (hasDerivAt_sin_sub_mul_cos t)
    rw [hd.deriv]
    nlinarith [sin_le_quintic_of_nonneg ht_pos.le]
  have h0 : f 0 ≤ f x := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx hx
  dsimp [f] at h0
  linarith [Real.sin_zero]

/-- Nonnegativity `0 ≤ 1 / x - cos x / sin x` on `(0, π)`. -/
theorem cotSurplus_nonneg_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi) :
    0 ≤ 1 / x - Real.cos x / Real.sin x := by
  have hsin : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
  have hrew : 1 / x - Real.cos x / Real.sin x = (Real.sin x - x * Real.cos x) / (x * Real.sin x) := by
    field_simp [hx.1.ne', hsin.ne']
  rw [hrew]
  exact div_nonneg (sin_sub_mul_cos_nonneg hx.1.le hx.2.le) (mul_pos hx.1 hsin).le

/-- Coarse cotangent surplus chain on `Set.Ioc 0 1` (`sections/fourier.tex`, line 1965):
`0 ≤ 1 / x - cos x / sin x ≤ x / (3 * (1 - x^2 / 6)) ≤ x`. -/
theorem cotSurplus_bounds_on_Ioc_one {x : ℝ} (hx : x ∈ Set.Ioc 0 1) :
    0 ≤ 1 / x - Real.cos x / Real.sin x ∧
      1 / x - Real.cos x / Real.sin x ≤ x / (3 * (1 - x ^ 2 / 6)) ∧
      x / (3 * (1 - x ^ 2 / 6)) ≤ x := by
  have hx0 : 0 < x := hx.1
  have hx_lt_pi : x < Real.pi := by linarith [Real.two_le_pi, hx.2]
  have hsin_pos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 hx_lt_pi
  have hnn : 0 ≤ 1 / x - Real.cos x / Real.sin x :=
    cotSurplus_nonneg_of_mem_Ioo ⟨hx0, hx_lt_pi⟩
  have hden_pos : 0 < 1 - x ^ 2 / 6 := by nlinarith [hx0, hx.2]
  have hsin_lb : x * (1 - x ^ 2 / 6) ≤ Real.sin x := by
    linarith [sub_cube_div_six_le_sin hx0.le]
  have hmid : 1 / x - Real.cos x / Real.sin x ≤ x / (3 * (1 - x ^ 2 / 6)) := by
    have hrew : 1 / x - Real.cos x / Real.sin x = (Real.sin x - x * Real.cos x) / (x * Real.sin x) := by
      field_simp [hx0.ne', hsin_pos.ne']
    rw [hrew]
    have hnum_ub : Real.sin x - x * Real.cos x ≤ x ^ 3 / 3 := sin_sub_mul_cos_le_cube_div_three hx0.le
    have hxsin_lb : x ^ 2 * (1 - x ^ 2 / 6) ≤ x * Real.sin x := by
      nlinarith [hx0, hsin_lb]
    have hc_nn : 0 ≤ x ^ 3 / 3 := by positivity
    have hd_pos : 0 < x ^ 2 * (1 - x ^ 2 / 6) := mul_pos (sq_pos_of_pos hx0) hden_pos
    calc
      (Real.sin x - x * Real.cos x) / (x * Real.sin x) ≤
          (x ^ 3 / 3) / (x ^ 2 * (1 - x ^ 2 / 6)) :=
        div_le_div₀ hc_nn hnum_ub hd_pos hxsin_lb
      _ = x / (3 * (1 - x ^ 2 / 6)) := by
        field_simp [hx0.ne', hden_pos.ne']
  have hhi : x / (3 * (1 - x ^ 2 / 6)) ≤ x := by
    have h3 : 1 ≤ 3 * (1 - x ^ 2 / 6) := by nlinarith [hx0, hx.2]
    exact div_le_self hx0.le h3
  exact ⟨hnn, hmid, hhi⟩

/-- Alternating Taylor cotangent surplus bound on `Set.Ioc 0 (6 / 5)`
(`sections/fourier.tex`, line 1976):
`0 ≤ 1 / x - cos x / sin x ≤ cotSurplusRationalL x`. -/
theorem cotSurplus_bounds_on_Ioc_six_fifths {x : ℝ} (hx : x ∈ Set.Ioc 0 (6 / 5)) :
    0 ≤ 1 / x - Real.cos x / Real.sin x ∧
      1 / x - Real.cos x / Real.sin x ≤ cotSurplusRationalL x := by
  have hx0 : 0 < x := hx.1
  have hx_lt_pi : x < Real.pi := by linarith [Real.two_le_pi, hx.2]
  have hsin_pos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 hx_lt_pi
  have hnn : 0 ≤ 1 / x - Real.cos x / Real.sin x :=
    cotSurplus_nonneg_of_mem_Ioo ⟨hx0, hx_lt_pi⟩
  have hden_pos : 0 < 1 - x ^ 2 / 6 + x ^ 4 / 120 - x ^ 6 / 5040 :=
    cotSurplusDenom_pos hx0.le hx.2
  have hnum_pos : 0 < 1 / 3 - x ^ 2 / 30 + x ^ 4 / 840 :=
    cotSurplusNum_pos hx0.le hx.2
  have hsin_lb : x * (1 - x ^ 2 / 6 + x ^ 4 / 120 - x ^ 6 / 5040) ≤ Real.sin x := by
    linarith [septic_le_sin_of_nonneg hx0.le]
  have hub : 1 / x - Real.cos x / Real.sin x ≤ cotSurplusRationalL x := by
    have hrew : 1 / x - Real.cos x / Real.sin x = (Real.sin x - x * Real.cos x) / (x * Real.sin x) := by
      field_simp [hx0.ne', hsin_pos.ne']
    rw [hrew]
    have hnum_ub := sin_sub_mul_cos_le_septic hx0.le
    have hxsin_lb : x ^ 2 * (1 - x ^ 2 / 6 + x ^ 4 / 120 - x ^ 6 / 5040) ≤ x * Real.sin x := by
      nlinarith [hx0, hsin_lb]
    have hc_nn : 0 ≤ x ^ 3 * (1 / 3 - x ^ 2 / 30 + x ^ 4 / 840) :=
      mul_nonneg (pow_nonneg hx0.le 3) hnum_pos.le
    have hd_pos : 0 < x ^ 2 * (1 - x ^ 2 / 6 + x ^ 4 / 120 - x ^ 6 / 5040) :=
      mul_pos (sq_pos_of_pos hx0) hden_pos
    calc
      (Real.sin x - x * Real.cos x) / (x * Real.sin x) ≤
          (x ^ 3 * (1 / 3 - x ^ 2 / 30 + x ^ 4 / 840)) /
            (x ^ 2 * (1 - x ^ 2 / 6 + x ^ 4 / 120 - x ^ 6 / 5040)) :=
        div_le_div₀ hc_nn hnum_ub hd_pos hxsin_lb
      _ = cotSurplusRationalL x := by
        unfold cotSurplusRationalL
        field_simp [hx0.ne', hden_pos.ne']
  exact ⟨hnn, hub⟩

/-- Exact norm identity for `prawitzKernelK2 t - I / (π * t)` when `t ≠ 0`:
`‖K_2(t) - i / (π t)‖ = |1 - t| * √(1 + (1 / (π t) - cot(π t))^2)`. -/
theorem norm_prawitzKernelK2_sub_I_div_eq {t : ℝ} (ht0 : t ≠ 0) :
    ‖prawitzKernelK2 t - Complex.I / ((Real.pi * t : ℝ) : ℂ)‖ =
      |1 - t| * Real.sqrt (1 + (1 / (Real.pi * t) - Real.cos (Real.pi * t) / Real.sin (Real.pi * t)) ^ 2) := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hIdiv_re : (Complex.I / ((Real.pi * t : ℝ) : ℂ)).re = 0 := by
    rw [div_eq_mul_inv, ← Complex.ofReal_inv]
    simp
  have hIdiv_im : (Complex.I / ((Real.pi * t : ℝ) : ℂ)).im = 1 / (Real.pi * t) := by
    rw [div_eq_mul_inv, ← Complex.ofReal_inv]
    simp [one_div]
  have hre : (prawitzKernelK2 t - Complex.I / ((Real.pi * t : ℝ) : ℂ)).re = 1 - t := by
    rw [Complex.sub_re, prawitzKernelK2_re, hIdiv_re, sub_zero]
  have him :
      (prawitzKernelK2 t - Complex.I / ((Real.pi * t : ℝ) : ℂ)).im =
        -(1 - t) * (1 / (Real.pi * t) - Real.cos (Real.pi * t) / Real.sin (Real.pi * t)) := by
    rw [Complex.sub_im, prawitzKernelK2_im, hIdiv_im]
    unfold prawitzCotReal
    field_simp [hpi, ht0]
    ring
  rw [Complex.norm_eq_sqrt_sq_add_sq, hre, him]
  have hsq :
      (1 - t) ^ 2 + (-(1 - t) * (1 / (Real.pi * t) - Real.cos (Real.pi * t) / Real.sin (Real.pi * t))) ^ 2 =
        (1 - t) ^ 2 * (1 + (1 / (Real.pi * t) - Real.cos (Real.pi * t) / Real.sin (Real.pi * t)) ^ 2) := by
    ring
  rw [hsq, Real.sqrt_mul (sq_nonneg (1 - t)), Real.sqrt_sq_eq_abs]

/-- Exact norm identity for `prawitzKernelK2 t` when `t ≠ 1`:
`‖K_2(t)‖ = |1 - t| * √(1 + (1 / (π (1 - t)) - cot(π (1 - t)))^2)`. -/
theorem norm_prawitzKernelK2_eq_of_ne_one {t : ℝ} (ht1 : t ≠ 1) :
    ‖prawitzKernelK2 t‖ =
      |1 - t| *
        Real.sqrt (1 + (1 / (Real.pi * (1 - t)) -
          Real.cos (Real.pi * (1 - t)) / Real.sin (Real.pi * (1 - t))) ^ 2) := by
  have hs0 : 1 - t ≠ 0 := sub_ne_zero.mpr ht1.symm
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have him :
      (prawitzKernelK2 t).im =
        (1 - t) * (1 / (Real.pi * (1 - t)) -
          Real.cos (Real.pi * (1 - t)) / Real.sin (Real.pi * (1 - t))) := by
    rw [prawitzKernelK2_im]
    unfold prawitzCotReal
    have harg : Real.pi * t = Real.pi - Real.pi * (1 - t) := by ring
    rw [harg, Real.cos_pi_sub, Real.sin_pi_sub]
    field_simp [hpi, hs0]
    ring
  rw [Complex.norm_eq_sqrt_sq_add_sq, prawitzKernelK2_re, him]
  have hsq :
      (1 - t) ^ 2 +
          ((1 - t) * (1 / (Real.pi * (1 - t)) -
            Real.cos (Real.pi * (1 - t)) / Real.sin (Real.pi * (1 - t)))) ^ 2 =
        (1 - t) ^ 2 *
          (1 + (1 / (Real.pi * (1 - t)) -
            Real.cos (Real.pi * (1 - t)) / Real.sin (Real.pi * (1 - t))) ^ 2) := by
    ring
  rw [hsq, Real.sqrt_mul (sq_nonneg (1 - t)), Real.sqrt_sq_eq_abs]

/-- **`K_2(t) - i / (π t)` modulus bound on `Set.Ioc 0 (19 / 50)`**
(`sections/fourier.tex`, line 1981):
`‖prawitzKernelK2 t - I / (π t)‖ ≤ (1 - t) * √(1 + cotSurplusRationalL (π t)^2)`. -/
theorem norm_prawitzKernelK2_sub_I_div_le {t : ℝ} (ht : t ∈ Set.Ioc 0 (19 / 50)) :
    ‖prawitzKernelK2 t - Complex.I / ((Real.pi * t : ℝ) : ℂ)‖ ≤
      (1 - t) * Real.sqrt (1 + cotSurplusRationalL (Real.pi * t) ^ 2) := by
  rw [norm_prawitzKernelK2_sub_I_div_eq ht.1.ne', abs_of_nonneg (by linarith [ht.2])]
  have hx_mem : Real.pi * t ∈ Set.Ioc 0 (6 / 5) := by
    refine ⟨mul_pos Real.pi_pos ht.1, ?_⟩
    have hpi : Real.pi < 22 / 7 := pi_lt_twenty_two_div_seven
    nlinarith [ht.1, ht.2]
  obtain ⟨hnn, hub⟩ := cotSurplus_bounds_on_Ioc_six_fifths hx_mem
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by linarith [ht.2])
  exact add_le_add_right (pow_le_pow_left₀ hnn hub 2) 1

/-- **`K_2(t)` modulus bound on `Set.Ico (3 / 4) 1`** (`sections/fourier.tex`, line 1982):
`‖prawitzKernelK2 t‖ ≤ (1 - t) * √(1 + cotSurplusRationalL (π (1 - t))^2)`. -/
theorem norm_prawitzKernelK2_le_of_mem_Ico {t : ℝ} (ht : t ∈ Set.Ico (3 / 4) 1) :
    ‖prawitzKernelK2 t‖ ≤
      (1 - t) * Real.sqrt (1 + cotSurplusRationalL (Real.pi * (1 - t)) ^ 2) := by
  rw [norm_prawitzKernelK2_eq_of_ne_one ht.2.ne, abs_of_nonneg (by linarith [ht.2])]
  have hx_mem : Real.pi * (1 - t) ∈ Set.Ioc 0 (6 / 5) := by
    refine ⟨mul_pos Real.pi_pos (by linarith [ht.2]), ?_⟩
    have hpi : Real.pi < 22 / 7 := pi_lt_twenty_two_div_seven
    nlinarith [ht.1, ht.2]
  obtain ⟨hnn, hub⟩ := cotSurplus_bounds_on_Ioc_six_fifths hx_mem
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by linarith [ht.2])
  exact add_le_add_right (pow_le_pow_left₀ hnn hub 2) 1

/-! ## 4. Quadrature, endpoint, and degree-20 Taylor enclosures (`lines 1958–1971, 1985–1988`) -/

/-- **Literal-`n` complex power difference bound** (`sections/fourier.tex`, line 1959):
for `0 ≤ g`, `‖f‖ ≤ m`, and `‖f - g‖ ≤ E₀`,
`‖f^n - g^n‖ ≤ min (E₀ * ∑_{j < n} m^j g^(n - 1 - j)) (m^n + g^n)`. -/
theorem norm_pow_sub_ofReal_pow_le_min (f : ℂ) {g m E₀ : ℝ}
    (hg : 0 ≤ g) (hf : ‖f‖ ≤ m) (hfg : ‖f - (g : ℂ)‖ ≤ E₀) (n : ℕ) :
    ‖f ^ n - (g : ℂ) ^ n‖ ≤
      min (E₀ * ∑ j ∈ Finset.range n, m ^ j * g ^ (n - 1 - j)) (m ^ n + g ^ n) := by
  have hm_nn : 0 ≤ m := (norm_nonneg f).trans hf
  have hE_nn : 0 ≤ E₀ := (norm_nonneg _).trans hfg
  have hnorm_g : ‖(g : ℂ)‖ = g := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hg]
  refine le_min ?_ ?_
  · induction n with
    | zero =>
      simp
    | succ k ih =>
      have hrec : f ^ (k + 1) - (g : ℂ) ^ (k + 1) =
          f * (f ^ k - (g : ℂ) ^ k) + (f - (g : ℂ)) * (g : ℂ) ^ k := by ring
      have hsum :
          ∑ j ∈ Finset.range (k + 1), m ^ j * g ^ (k + 1 - 1 - j) =
            m * (∑ j ∈ Finset.range k, m ^ j * g ^ (k - 1 - j)) + g ^ k := by
        rw [Nat.add_sub_cancel, Finset.sum_range_succ']
        simp only [Nat.sub_zero, pow_zero, one_mul]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hsub : k - (j + 1) = k - 1 - j := by omega
        rw [hsub, pow_succ']
        ring
      rw [hrec, hsum]
      calc
        ‖f * (f ^ k - (g : ℂ) ^ k) + (f - (g : ℂ)) * (g : ℂ) ^ k‖ ≤
            ‖f * (f ^ k - (g : ℂ) ^ k)‖ + ‖(f - (g : ℂ)) * (g : ℂ) ^ k‖ := norm_add_le _ _
        _ = ‖f‖ * ‖f ^ k - (g : ℂ) ^ k‖ + ‖f - (g : ℂ)‖ * ‖(g : ℂ)‖ ^ k := by
            rw [norm_mul, norm_mul, norm_pow]
        _ ≤ m * (E₀ * ∑ j ∈ Finset.range k, m ^ j * g ^ (k - 1 - j)) + E₀ * g ^ k := by
            rw [hnorm_g]
            exact add_le_add (mul_le_mul hf ih (norm_nonneg _) hm_nn)
              (mul_le_mul_of_nonneg_right hfg (pow_nonneg hg k))
        _ = E₀ * (m * (∑ j ∈ Finset.range k, m ^ j * g ^ (k - 1 - j)) + g ^ k) := by ring
  · calc
      ‖f ^ n - (g : ℂ) ^ n‖ ≤ ‖f ^ n‖ + ‖(g : ℂ) ^ n‖ := norm_sub_le _ _
      _ = ‖f‖ ^ n + g ^ n := by rw [norm_pow, norm_pow, hnorm_g]
      _ ≤ m ^ n + g ^ n := add_le_add (pow_le_pow_left₀ (norm_nonneg f) hf n) le_rfl

/-- Specialization of `norm_pow_sub_ofReal_pow_le_min` to `marginalCharFun P u` and
`g(u) = exp(-u^2 / 2)` (`sections/fourier.tex`, lines 1959–1961). -/
theorem norm_marginalCharFun_pow_sub_exp_le_min (P : ProbabilityMeasure ℝ) (n : ℕ) (u : ℝ)
    {m E₀ : ℝ} (hm : ‖marginalCharFun P u‖ ≤ m)
    (hE : ‖marginalCharFun P u - (Real.exp (-u ^ 2 / 2) : ℂ)‖ ≤ E₀) :
    ‖marginalCharFun P u ^ n - (Real.exp (-(n : ℝ) * u ^ 2 / 2) : ℂ)‖ ≤
      min (E₀ * ∑ j ∈ Finset.range n, m ^ j * Real.exp (-u ^ 2 / 2) ^ (n - 1 - j))
        (m ^ n + Real.exp (-u ^ 2 / 2) ^ n) := by
  have hexp : (Real.exp (-(n : ℝ) * u ^ 2 / 2) : ℂ) = (Real.exp (-u ^ 2 / 2) : ℂ) ^ n := by
    rw [← Complex.ofReal_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  rw [hexp]
  exact norm_pow_sub_ofReal_pow_le_min (marginalCharFun P u) (Real.exp_pos _).le hm hE n

/-- Third-moment quadratic Taylor bound `‖f(u) - (1 - u^2 / 2)‖ ≤ ρ |u|^3 / 6` for any
`StandardizedLaw P`. -/
theorem StandardizedLaw.norm_marginalCharFun_sub_quadratic_le
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) (u : ℝ) :
    ‖marginalCharFun P u - (1 - (u : ℂ) ^ 2 / 2)‖ ≤ thirdAbsoluteMoment P * |u| ^ 3 / 6 := by
  have hsum3 : ∀ y : ℝ,
      ∑ k ∈ Finset.range 3, (Complex.I * (y : ℂ)) ^ k / (k.factorial : ℂ) =
        1 + Complex.I * (y : ℂ) - (y : ℂ) ^ 2 / 2 := by
    intro y
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
      pow_zero, pow_one, mul_pow, Complex.I_sq]
    ring
  let μ : Measure ℝ := (P : Measure ℝ)
  have hi_exp : Integrable (fun x : ℝ => Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I)) μ := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
    have hexp : (u : ℂ) * (x : ℂ) * Complex.I = ((u * x : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hexp, Complex.norm_exp_ofReal_mul_I]
  have hi0 : Integrable (fun _ : ℝ => (1 : ℂ)) μ := integrable_const 1
  have hi1 : Integrable (fun x : ℝ => Complex.I * (u : ℂ) * (x : ℂ)) μ := by
    simpa [mul_assoc] using
      (Complex.ofRealCLM.integrable_comp hP.integrable_id).const_mul (Complex.I * (u : ℂ))
  have hi2 : Integrable (fun x : ℝ => (u : ℂ) ^ 2 * ((x ^ 2 : ℝ) : ℂ) / 2) μ := by
    have h :=
      (Complex.ofRealCLM.integrable_comp hP.integrable_sq).const_mul ((u : ℂ) ^ 2 / 2)
    refine h.congr (Eventually.of_forall fun x => ?_)
    dsimp; ring
  have hi01 : Integrable (fun x : ℝ => (1 : ℂ) + Complex.I * (u : ℂ) * (x : ℂ)) μ :=
    hi0.add hi1
  have hi_quad : Integrable
      (fun x : ℝ => (1 : ℂ) + Complex.I * (u : ℂ) * (x : ℂ) - (u : ℂ) ^ 2 * ((x ^ 2 : ℝ) : ℂ) / 2)
      μ := hi01.sub hi2
  have hint_quad_val :
      (∫ x : ℝ, ((1 : ℂ) + Complex.I * (u : ℂ) * (x : ℂ) - (u : ℂ) ^ 2 * ((x ^ 2 : ℝ) : ℂ) / 2) ∂μ) =
        1 - (u : ℂ) ^ 2 / 2 := by
    have hmean : (∫ x : ℝ, (x : ℂ) ∂μ) = 0 := by
      simpa using (Complex.ofRealCLM.integral_comp_comm hP.integrable_id).trans
        (by simp [hP.mean_zero])
    have hsq_int : (∫ x : ℝ, ((x ^ 2 : ℝ) : ℂ) ∂μ) = 1 := by
      simpa using (Complex.ofRealCLM.integral_comp_comm hP.integrable_sq).trans
        (by simp [hP.second_moment_one])
    rw [integral_sub hi01 hi2, integral_add hi0 hi1]
    have h1_eval : (∫ x : ℝ, Complex.I * (u : ℂ) * (x : ℂ) ∂μ) = 0 := by
      have hrew : (fun x : ℝ => Complex.I * (u : ℂ) * (x : ℂ)) =
          fun x : ℝ => (Complex.I * (u : ℂ)) * (x : ℂ) := by funext x; ring
      rw [hrew, integral_const_mul, hmean, mul_zero]
    have h2_eval : (∫ x : ℝ, (u : ℂ) ^ 2 * ((x ^ 2 : ℝ) : ℂ) / 2 ∂μ) = (u : ℂ) ^ 2 / 2 := by
      have hrew : (fun x : ℝ => (u : ℂ) ^ 2 * ((x ^ 2 : ℝ) : ℂ) / 2) =
          fun x : ℝ => ((u : ℂ) ^ 2 / 2) * ((x ^ 2 : ℝ) : ℂ) := by funext x; ring
      rw [hrew, integral_const_mul, hsq_int, mul_one]
    rw [h1_eval, h2_eval]
    simp [μ]
  have hrem_pt : ∀ x : ℝ,
      Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I) -
          ((1 : ℂ) + Complex.I * (u : ℂ) * (x : ℂ) - (u : ℂ) ^ 2 * ((x ^ 2 : ℝ) : ℂ) / 2) =
        expImagTaylorRem 3 (u * x) := by
    intro x
    unfold expImagTaylorRem
    rw [hsum3 (u * x)]
    have hexp : (u : ℂ) * (x : ℂ) * Complex.I = Complex.I * ((u * x : ℝ) : ℂ) := by
      push_cast; ring
    rw [hexp]
    push_cast
    ring
  have hint_rem : Integrable (fun x : ℝ => expImagTaylorRem 3 (u * x)) μ :=
    (hi_exp.sub hi_quad).congr (Eventually.of_forall hrem_pt)
  have hdiff_eq :
      marginalCharFun P u - (1 - (u : ℂ) ^ 2 / 2) =
        ∫ x : ℝ, expImagTaylorRem 3 (u * x) ∂μ := by
    rw [marginalCharFun_apply, ← hint_quad_val, ← integral_sub hi_exp hi_quad]
    exact integral_congr_ae (Eventually.of_forall hrem_pt)
  rw [hdiff_eq]
  calc
    ‖∫ x : ℝ, expImagTaylorRem 3 (u * x) ∂μ‖ ≤
        ∫ x : ℝ, ‖expImagTaylorRem 3 (u * x)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x : ℝ, (|u| ^ 3 / 6) * |x| ^ 3 ∂μ := by
        refine integral_mono hint_rem.norm
          (hP.integrable_abs_cube.const_mul (|u| ^ 3 / 6)) fun x => ?_
        have hb := norm_expImagTaylorRem_le 3 (u * x)
        rw [Nat.factorial_succ, Nat.factorial_two] at hb
        norm_num at hb
        rw [mul_pow] at hb
        linarith
    _ = thirdAbsoluteMoment P * |u| ^ 3 / 6 := by
        rw [integral_const_mul]
        unfold thirdAbsoluteMoment
        dsimp [μ]
        ring

/-- Scalar bound `0 ≤ exp(-s) - (1 - s) ≤ s^2 / 2` for `0 ≤ s`. -/
theorem exp_neg_sub_one_sub_bounds {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ Real.exp (-s) - (1 - s) ∧ Real.exp (-s) - (1 - s) ≤ s ^ 2 / 2 := by
  refine ⟨by linarith [Real.add_one_le_exp (-s)], ?_⟩
  let f : ℝ → ℝ := fun t => 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hcont : ContinuousOn f (Set.Ici 0) := by unfold f; fun_prop
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont (by unfold f; fun_prop) fun t _ => ?_
    have hq : HasDerivAt (fun x : ℝ => 1 - x + x ^ 2 / 2) (-1 + t) t := by
      have hp : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
        convert ((hasDerivAt_id' t).pow 2).div_const 2 using 1; ring
      convert ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).fun_add hp using 1
      ring
    have hd := hq.fun_sub (hasDerivAt_exp_neg t)
    rw [hd.deriv]
    linarith [Real.add_one_le_exp (-t)]
  have h0 : f 0 ≤ f s := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hs hs
  simp [f] at h0
  linarith

/-- Third-moment Gaussian comparison `‖f(u) - exp(-u^2 / 2)‖ ≤ r |u|^3 / 6 + u^4 / 8`
when `thirdAbsoluteMoment P ≤ r`. -/
theorem StandardizedLaw.norm_marginalCharFun_sub_exp_le_cubic_quartic
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {r : ℝ} (hr : thirdAbsoluteMoment P ≤ r) (u : ℝ) :
    ‖marginalCharFun P u - (Real.exp (-u ^ 2 / 2) : ℂ)‖ ≤ r * |u| ^ 3 / 6 + u ^ 4 / 8 := by
  have h1 := hP.norm_marginalCharFun_sub_quadratic_le u
  have h2 : ‖(1 - (u : ℂ) ^ 2 / 2) - (Real.exp (-u ^ 2 / 2) : ℂ)‖ ≤ u ^ 4 / 8 := by
    have hcast : (1 - (u : ℂ) ^ 2 / 2) - (Real.exp (-u ^ 2 / 2) : ℂ) =
        (((1 - u ^ 2 / 2) - Real.exp (-u ^ 2 / 2) : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
    obtain ⟨hlo, hhi⟩ := exp_neg_sub_one_sub_bounds (show 0 ≤ u ^ 2 / 2 by positivity)
    have hexp_u : -u ^ 2 / 2 = -(u ^ 2 / 2) := by ring
    rw [hexp_u, abs_sub_comm, abs_of_nonneg hlo]
    linarith [show (u ^ 2 / 2) ^ 2 / 2 = u ^ 4 / 8 by ring]
  have hsplit :
      marginalCharFun P u - (Real.exp (-u ^ 2 / 2) : ℂ) =
        (marginalCharFun P u - (1 - (u : ℂ) ^ 2 / 2)) +
          ((1 - (u : ℂ) ^ 2 / 2) - (Real.exp (-u ^ 2 / 2) : ℂ)) := by ring
  rw [hsplit]
  have hr_mul : thirdAbsoluteMoment P * |u| ^ 3 / 6 ≤ r * |u| ^ 3 / 6 := by
    gcongr
  exact (norm_add_le _ _).trans (add_le_add (h1.trans hr_mul) h2)

/-- `n`-th power Gaussian comparison `‖f(u)^n - exp(-n u^2 / 2)‖ ≤ n * (r |u|^3 / 6 + u^4 / 8)`. -/
theorem StandardizedLaw.norm_marginalCharFun_pow_sub_exp_le_cubic_quartic
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) (n : ℕ)
    {r : ℝ} (hr : thirdAbsoluteMoment P ≤ r) (u : ℝ) :
    ‖marginalCharFun P u ^ n - (Real.exp (-(n : ℝ) * u ^ 2 / 2) : ℂ)‖ ≤
      (n : ℝ) * (r * |u| ^ 3 / 6 + u ^ 4 / 8) := by
  have hm : ‖marginalCharFun P u‖ ≤ 1 := norm_marginalCharFun_le_one P u
  have hE := hP.norm_marginalCharFun_sub_exp_le_cubic_quartic hr u
  have hmin := (norm_marginalCharFun_pow_sub_exp_le_min P n u hm hE).trans (min_le_left _ _)
  have hsum : ∑ j ∈ Finset.range n, (1 : ℝ) ^ j * Real.exp (-u ^ 2 / 2) ^ (n - 1 - j) ≤ (n : ℝ) := by
    calc
      ∑ j ∈ Finset.range n, (1 : ℝ) ^ j * Real.exp (-u ^ 2 / 2) ^ (n - 1 - j) ≤
          ∑ _ ∈ Finset.range n, (1 : ℝ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [one_pow, one_mul]
        exact pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u]))
      _ = (n : ℝ) := by simp
  have hE_nn : 0 ≤ r * |u| ^ 3 / 6 + u ^ 4 / 8 :=
    (norm_nonneg _).trans hE
  calc
    ‖marginalCharFun P u ^ n - (Real.exp (-(n : ℝ) * u ^ 2 / 2) : ℂ)‖ ≤
        (r * |u| ^ 3 / 6 + u ^ 4 / 8) *
          ∑ j ∈ Finset.range n, (1 : ℝ) ^ j * Real.exp (-u ^ 2 / 2) ^ (n - 1 - j) := hmin
    _ ≤ (r * |u| ^ 3 / 6 + u ^ 4 / 8) * (n : ℝ) := mul_le_mul_of_nonneg_left hsum hE_nn
    _ = (n : ℝ) * (r * |u| ^ 3 / 6 + u ^ 4 / 8) := mul_comm _ _

/-- Coarse bound `‖K_2(t)‖ ≤ 1 + 1 / (π t)` when `π t ∈ Set.Ioc 0 1`. -/
theorem norm_prawitzKernelK2_le_one_add_inv_pi_mul {t : ℝ}
    (ht0 : 0 < t) (hpit : Real.pi * t ≤ 1) :
    ‖prawitzKernelK2 t‖ ≤ 1 + 1 / (Real.pi * t) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have ht_lt_one : t < 1 := by
    have : 2 * t < 2 := by nlinarith [Real.two_le_pi]
    linarith
  obtain ⟨hnn, _, _⟩ := cotSurplus_bounds_on_Ioc_one ⟨mul_pos hpi ht0, hpit⟩
  have hre : 0 ≤ (prawitzKernelK2 t).re ∧ (prawitzKernelK2 t).re ≤ 1 := by
    rw [prawitzKernelK2_re]
    exact ⟨by linarith, by linarith⟩
  have him_eq :
      (prawitzKernelK2 t).im =
        1 / (Real.pi * t) - (1 - t) * (1 / (Real.pi * t) - Real.cos (Real.pi * t) / Real.sin (Real.pi * t)) := by
    rw [prawitzKernelK2_im]
    unfold prawitzCotReal
    field_simp [hpi.ne', ht0.ne']
    ring
  have him_nn : 0 ≤ (prawitzKernelK2 t).im := by
    rw [prawitzKernelK2_im]
    unfold prawitzCotReal
    have hcos_nn : 0 ≤ Real.cos (Real.pi * t) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, mul_pos hpi ht0],
        by linarith [Real.two_le_pi]⟩
    have hsin_pos : 0 < Real.sin (Real.pi * t) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos hpi ht0) (by linarith [Real.two_le_pi])
    positivity
  have him_le : (prawitzKernelK2 t).im ≤ 1 / (Real.pi * t) := by
    rw [him_eq]
    have : 0 ≤ (1 - t) * (1 / (Real.pi * t) - Real.cos (Real.pi * t) / Real.sin (Real.pi * t)) :=
      mul_nonneg (by linarith) hnn
    linarith
  calc
    ‖prawitzKernelK2 t‖ ≤ |(prawitzKernelK2 t).re| + |(prawitzKernelK2 t).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    _ = (prawitzKernelK2 t).re + (prawitzKernelK2 t).im := by
      rw [abs_of_nonneg hre.1, abs_of_nonneg him_nn]
    _ ≤ 1 + 1 / (Real.pi * t) := add_le_add hre.2 him_le

/-- Coarse bound `‖K_2(t) - i / (π t)‖ ≤ 1 + π t` when `π t ∈ Set.Ioc 0 1`. -/
theorem norm_prawitzKernelK2_sub_I_div_le_one_add_pi_mul {t : ℝ}
    (ht0 : 0 < t) (hpit : Real.pi * t ≤ 1) :
    ‖prawitzKernelK2 t - Complex.I / ((Real.pi * t : ℝ) : ℂ)‖ ≤ 1 + Real.pi * t := by
  have ht_lt_one : t < 1 := by
    have : 2 * t < 2 := by nlinarith [Real.two_le_pi]
    linarith
  obtain ⟨hnn, hmid, hhi⟩ := cotSurplus_bounds_on_Ioc_one ⟨mul_pos Real.pi_pos ht0, hpit⟩
  rw [norm_prawitzKernelK2_sub_I_div_eq ht0.ne', abs_of_nonneg (by linarith)]
  have hsurp : 1 / (Real.pi * t) - Real.cos (Real.pi * t) / Real.sin (Real.pi * t) ≤ Real.pi * t :=
    hmid.trans hhi
  have hsqrt :
      Real.sqrt (1 + (1 / (Real.pi * t) - Real.cos (Real.pi * t) / Real.sin (Real.pi * t)) ^ 2) ≤
        1 + Real.pi * t := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hsq := pow_le_pow_left₀ hnn hsurp 2
    nlinarith [Real.pi_pos]
  calc
    (1 - t) * Real.sqrt (1 + (1 / (Real.pi * t) - Real.cos (Real.pi * t) / Real.sin (Real.pi * t)) ^ 2) ≤
        1 * (1 + Real.pi * t) :=
      mul_le_mul (by linarith) hsqrt (Real.sqrt_nonneg _) zero_le_one
    _ = 1 + Real.pi * t := one_mul _

/-- Uniform boundedness of `‖K_2(t) - i / (π t)‖` across the entire open interval `(0, 1)`. -/
theorem exists_norm_prawitzKernelK2_sub_I_div_bound_on_Ioo :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ‖prawitzKernelK2 t - Complex.I / ((Real.pi * t : ℝ) : ℂ)‖ ≤ M := by
  have hcont_mid :
      ContinuousOn (fun t : ℝ => ‖prawitzKernelK2 t - Complex.I / ((Real.pi * t : ℝ) : ℂ)‖)
        (Set.Icc (1 / 4 : ℝ) (3 / 4)) := by
    refine ContinuousOn.norm (ContinuousOn.sub ?_ ?_)
    · unfold prawitzKernelK2 prawitzKernelK prawitzCotReal
      refine ContinuousOn.const_mul (ContinuousOn.add (by fun_prop) (ContinuousOn.mul continuousOn_const ?_)) 2
      refine Complex.continuous_ofReal.comp_continuousOn
        (ContinuousOn.add (ContinuousOn.mul (by fun_prop) ?_) continuousOn_const)
      refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => ?_
      exact (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, ht.1])
        (by nlinarith [Real.pi_pos, ht.2])).ne'
    · refine ContinuousOn.div continuousOn_const (by fun_prop) fun t ht => ?_
      exact Complex.ofReal_ne_zero.mpr (mul_pos Real.pi_pos (by linarith [ht.1])).ne'
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_mid
  refine ⟨max (max M₀ 2) 3, by positivity, fun t ht => ?_⟩
  by_cases h1 : t < 1 / 4
  · have hpit : Real.pi * t ≤ 1 := by
      have hpi : Real.pi < 22 / 7 := pi_lt_twenty_two_div_seven
      nlinarith [ht.1]
    have hb := norm_prawitzKernelK2_sub_I_div_le_one_add_pi_mul ht.1 hpit
    have h2 : 1 + Real.pi * t ≤ 2 := by linarith
    exact (hb.trans h2).trans ((le_max_right M₀ 2).trans (le_max_left _ 3))
  · by_cases h2 : t ≤ 3 / 4
    · have hm := hM₀ t ⟨not_lt.mp h1, h2⟩
      rw [Real.norm_eq_abs, abs_norm] at hm
      exact hm.trans ((le_max_left M₀ 2).trans (le_max_left _ 3))
    · have ht_gt : 3 / 4 < t := not_le.mp h2
      have hs_pit : Real.pi * (1 - t) ≤ 1 := by
        have hpi : Real.pi < 22 / 7 := pi_lt_twenty_two_div_seven
        nlinarith [ht.2]
      obtain ⟨hnn, hmid, hhi⟩ :=
        cotSurplus_bounds_on_Ioc_one ⟨mul_pos Real.pi_pos (by linarith [ht.2]), hs_pit⟩
      have hK2 : ‖prawitzKernelK2 t‖ ≤ 2 := by
        rw [norm_prawitzKernelK2_eq_of_ne_one ht.2.ne, abs_of_nonneg (by linarith [ht.2])]
        have hsurp := hmid.trans hhi
        have hsqrt :
            Real.sqrt (1 + (1 / (Real.pi * (1 - t)) -
                Real.cos (Real.pi * (1 - t)) / Real.sin (Real.pi * (1 - t))) ^ 2) ≤ 2 := by
          refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
          have hsq := pow_le_pow_left₀ hnn hsurp 2
          nlinarith
        nlinarith [Real.sqrt_nonneg (1 + (1 / (Real.pi * (1 - t)) -
          Real.cos (Real.pi * (1 - t)) / Real.sin (Real.pi * (1 - t))) ^ 2), ht_gt]
      have hIdiv : ‖Complex.I / ((Real.pi * t : ℝ) : ℂ)‖ ≤ 1 := by
        rw [norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (mul_pos Real.pi_pos ht.1)]
        have : 1 ≤ Real.pi * t := by nlinarith [Real.two_le_pi, ht_gt]
        exact div_le_one_of_le₀ this (by positivity)
      calc
        ‖prawitzKernelK2 t - Complex.I / ((Real.pi * t : ℝ) : ℂ)‖ ≤
            ‖prawitzKernelK2 t‖ + ‖Complex.I / ((Real.pi * t : ℝ) : ℂ)‖ := norm_sub_le _ _
        _ ≤ 3 := by linarith
        _ ≤ max (max M₀ 2) 3 := le_max_right _ 3

/-- Measurability of `prawitzKernelK2` on `ℝ`. -/
@[fun_prop]
theorem measurable_prawitzKernelK2 : Measurable prawitzKernelK2 := by
  unfold prawitzKernelK2 prawitzKernelK prawitzCotReal
  fun_prop

private theorem continuous_charFun_of_isFiniteMeasure (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Continuous (MeasureTheory.charFun μ) := by
  have h : Continuous (fun t : ℝ =>
      ∫ x : ℝ, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) ∂μ) := by
    refine continuous_of_dominated
      (fun _ => Continuous.aestronglyMeasurable (by fun_prop))
      (fun t => ae_of_all _ fun x => ?_)
      (integrable_const (1 : ℝ))
      (ae_of_all _ fun _ => by fun_prop)
    have hexp : Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) =
        Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) := by push_cast; rfl
    rw [hexp, Complex.norm_exp_ofReal_mul_I]
  exact h.congr fun t => (MeasureTheory.charFun_apply_real t).symm

/-- **Integrability of the third summand of `prawitzFourTermBound`** on `Set.Ioc 0 τ`
for every `n : ℕ`, `c : ℝ`, and `τ ∈ Set.Ioc 0 1`. -/
theorem integrableOn_prawitzTerm3 (n : ℕ) (c : ℝ) {τ : ℝ} (hτ : τ ∈ Set.Ioc 0 1) :
    IntegrableOn
      (fun t : ℝ =>
        ‖prawitzKernelK2 t - Complex.I / ((Real.pi * t : ℝ) : ℂ)‖ *
          Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2))
      (Set.Ioc 0 τ) := by
  obtain ⟨M, _, hM⟩ := exists_norm_prawitzKernelK2_sub_I_div_bound_on_Ioo
  have hsub : Set.Ioc 0 τ ⊆ Set.Ioc 0 1 := Set.Ioc_subset_Ioc_right hτ.2
  refine IntegrableOn.mono_set ?_ hsub
  rw [integrableOn_Ioc_iff_integrableOn_Ioo]
  refine (integrableOn_const (hs := by simp) (C := M)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)]
  have hexp : Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hnn : 0 ≤ (n : ℝ) * c ^ 2 * t ^ 2 := by positivity
    linarith
  exact (mul_le_of_le_one_right (norm_nonneg _) hexp).trans (hM t ht)

/-- **Integrability of the second summand of `prawitzFourTermBound`** on `Set.Ioc τ 1`
for every `P : ProbabilityMeasure ℝ`, `n : ℕ`, `c : ℝ`, and `τ ∈ Set.Ioc 0 1`. -/
theorem integrableOn_prawitzTerm2 (P : ProbabilityMeasure ℝ) (n : ℕ) (c : ℝ)
    {τ : ℝ} (hτ : τ ∈ Set.Ioc 0 1) :
    IntegrableOn
      (fun t : ℝ => ‖prawitzKernelK2 t‖ * ‖marginalCharFun P (c * t)‖ ^ n)
      (Set.Ioc τ 1) := by
  obtain ⟨M, _, hM⟩ := exists_norm_prawitzKernelK2_sub_I_div_bound_on_Ioo
  rw [integrableOn_Ioc_iff_integrableOn_Ioo]
  have hcont_cf : Continuous (fun t : ℝ => marginalCharFun P (c * t)) :=
    (continuous_charFun_of_isFiniteMeasure (P : Measure ℝ)).comp (by fun_prop)
  refine (integrableOn_const (hs := by simp) (C := M + 1 / (Real.pi * τ))).mono'
    (Measurable.aestronglyMeasurable
      (measurable_prawitzKernelK2.norm.mul (hcont_cf.measurable.norm.pow_const n))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have ht0 : 0 < t := hτ.1.trans ht.1
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) n))]
  have hcf : ‖marginalCharFun P (c * t)‖ ^ n ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) (norm_marginalCharFun_le_one P (c * t))
  have hK2 : ‖prawitzKernelK2 t‖ ≤ M + 1 / (Real.pi * τ) := by
    have hsplit : prawitzKernelK2 t =
        (prawitzKernelK2 t - Complex.I / ((Real.pi * t : ℝ) : ℂ)) +
          Complex.I / ((Real.pi * t : ℝ) : ℂ) := by ring
    rw [hsplit]
    have hI : ‖Complex.I / ((Real.pi * t : ℝ) : ℂ)‖ ≤ 1 / (Real.pi * τ) := by
      rw [norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (mul_pos Real.pi_pos ht0)]
      exact one_div_le_one_div_of_le (mul_pos Real.pi_pos hτ.1)
        (mul_le_mul_of_nonneg_left ht.1.le Real.pi_pos.le)
    exact (norm_add_le _ _).trans (add_le_add (hM t ⟨ht0, ht.2⟩) hI)
  exact (mul_le_of_le_one_right (norm_nonneg _) hcf).trans hK2

/-- **Integrability of the first summand of `prawitzFourTermBound`** on `Set.Ioc 0 τ`
for every `StandardizedLaw P`, `n : ℕ`, `0 < c`, and `τ ∈ Set.Ioc 0 1`. -/
theorem StandardizedLaw.integrableOn_prawitzTerm1
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) (n : ℕ)
    {c : ℝ} (hc : 0 < c) {τ : ℝ} (hτ : τ ∈ Set.Ioc 0 1) :
    IntegrableOn
      (fun t : ℝ =>
        ‖prawitzKernelK2 t‖ *
          ‖marginalCharFun P (c * t) ^ n -
            (Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2) : ℂ)‖)
      (Set.Ioc 0 τ) := by
  obtain ⟨M, hM_nn, hM⟩ := exists_norm_prawitzKernelK2_sub_I_div_bound_on_Ioo
  refine IntegrableOn.mono_set ?_ (Set.Ioc_subset_Ioc_right hτ.2)
  rw [integrableOn_Ioc_iff_integrableOn_Ioo]
  let C_dom : ℝ :=
    (M + 1 / Real.pi) * ((n : ℝ) * (thirdAbsoluteMoment P * c ^ 3 / 6 + c ^ 4 / 8))
  have hcont_cf : Continuous (fun t : ℝ => marginalCharFun P (c * t)) :=
    (continuous_charFun_of_isFiniteMeasure (P : Measure ℝ)).comp (by fun_prop)
  have hmeas_diff :
      Measurable (fun t : ℝ =>
        ‖marginalCharFun P (c * t) ^ n - (Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2) : ℂ)‖) :=
    ((hcont_cf.measurable.pow_const n).sub (by fun_prop)).norm
  refine (integrableOn_const (hs := by simp) (C := C_dom)).mono'
    ((measurable_prawitzKernelK2.norm.mul hmeas_diff).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have ht0 : 0 < t := ht.1
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  have hK2 : ‖prawitzKernelK2 t‖ ≤ M + 1 / (Real.pi * t) := by
    have hsplit : prawitzKernelK2 t =
        (prawitzKernelK2 t - Complex.I / ((Real.pi * t : ℝ) : ℂ)) +
          Complex.I / ((Real.pi * t : ℝ) : ℂ) := by ring
    rw [hsplit]
    have hI : ‖Complex.I / ((Real.pi * t : ℝ) : ℂ)‖ = 1 / (Real.pi * t) := by
      rw [norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (mul_pos Real.pi_pos ht0)]
    exact (norm_add_le _ _).trans (by rw [hI]; linarith [hM t ht])
  have hpow := hP.norm_marginalCharFun_pow_sub_exp_le_cubic_quartic n le_rfl (c * t)
  have hexp_eq : -(n : ℝ) * (c * t) ^ 2 / 2 = -(n : ℝ) * c ^ 2 * t ^ 2 / 2 := by ring
  rw [hexp_eq, abs_of_pos (mul_pos hc ht0)] at hpow
  have ht_le1 : t ≤ 1 := ht.2.le
  have ht2_le1 : t ^ 2 ≤ 1 := by nlinarith [ht0]
  have ht3_le_t : t ^ 3 ≤ t := by nlinarith [ht0]
  have ht4_le_t : t ^ 4 ≤ t := by nlinarith [ht0]
  have hrho_nn : 0 ≤ thirdAbsoluteMoment P := thirdAbsoluteMoment_nonneg P
  have hpow_t :
      (n : ℝ) * (thirdAbsoluteMoment P * (c * t) ^ 3 / 6 + (c * t) ^ 4 / 8) ≤
        ((n : ℝ) * (thirdAbsoluteMoment P * c ^ 3 / 6 + c ^ 4 / 8)) * t := by
    have hinner :
        thirdAbsoluteMoment P * c ^ 3 * t ^ 3 / 6 + c ^ 4 * t ^ 4 / 8 ≤
          (thirdAbsoluteMoment P * c ^ 3 / 6 + c ^ 4 / 8) * t := by
      have h1 : thirdAbsoluteMoment P * c ^ 3 * t ^ 3 ≤ thirdAbsoluteMoment P * c ^ 3 * t :=
        mul_le_mul_of_nonneg_left ht3_le_t (by positivity)
      have h2 : c ^ 4 * t ^ 4 ≤ c ^ 4 * t :=
        mul_le_mul_of_nonneg_left ht4_le_t (by positivity)
      linarith
    calc
      (n : ℝ) * (thirdAbsoluteMoment P * (c * t) ^ 3 / 6 + (c * t) ^ 4 / 8) =
          (n : ℝ) * (thirdAbsoluteMoment P * c ^ 3 * t ^ 3 / 6 + c ^ 4 * t ^ 4 / 8) := by ring
      _ ≤ (n : ℝ) * ((thirdAbsoluteMoment P * c ^ 3 / 6 + c ^ 4 / 8) * t) :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = ((n : ℝ) * (thirdAbsoluteMoment P * c ^ 3 / 6 + c ^ 4 / 8)) * t := by ring
  set K_coeff := (n : ℝ) * (thirdAbsoluteMoment P * c ^ 3 / 6 + c ^ 4 / 8)
  have hK_nn : 0 ≤ K_coeff := by dsimp [K_coeff]; positivity
  calc
    ‖prawitzKernelK2 t‖ *
        ‖marginalCharFun P (c * t) ^ n - (Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2) : ℂ)‖ ≤
        (M + 1 / (Real.pi * t)) * (K_coeff * t) :=
      mul_le_mul hK2 (hpow.trans hpow_t) (norm_nonneg _) (by positivity)
    _ = (M * t + 1 / Real.pi) * K_coeff := by
        have ht_ne : t ≠ 0 := ht0.ne'
        have hpi0 : Real.pi ≠ 0 := Real.pi_pos.ne'
        field_simp [ht_ne, hpi0]
    _ ≤ (M + 1 / Real.pi) * K_coeff := by
        refine mul_le_mul_of_nonneg_right ?_ hK_nn
        nlinarith [hM_nn, ht_le1]

end BerryEsseen
