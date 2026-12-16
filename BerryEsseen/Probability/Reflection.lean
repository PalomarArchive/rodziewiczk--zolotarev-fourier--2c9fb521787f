module

public import BerryEsseen.Probability.Basic

/-!
# Reflection of the actual iid law, including threshold atoms

Reflection preserves standardization and the third absolute moment. It commutes
with the finite iid sum law. A reflected closed event is the complement of an
original strict event, so the CDF identity retains `Iio`, rather than silently
discarding a possible atom. The Gaussian reference has no atoms.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace BerryEsseen

/-- The probability law of `-X` for the actual original marginal. -/
def reflectedLaw (P : ProbabilityMeasure ℝ) : ProbabilityMeasure ℝ :=
  P.map (fun x : ℝ => -x)

theorem reflectedLaw_coe (P : ProbabilityMeasure ℝ) :
    (reflectedLaw P : Measure ℝ) = (P : Measure ℝ).map (fun x : ℝ => -x) := rfl

theorem reflectedLaw_involutive (P : ProbabilityMeasure ℝ) :
    reflectedLaw (reflectedLaw P) = P := by
  apply Subtype.ext
  change ((P : Measure ℝ).map (fun x : ℝ => -x)).map (fun x : ℝ => -x) = (P : Measure ℝ)
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  simpa only [Function.comp_def, neg_neg] using
    (Measure.map_id' : (P : Measure ℝ).map (fun x => x) = P)

theorem thirdAbsoluteMoment_reflectedLaw (P : ProbabilityMeasure ℝ) :
    thirdAbsoluteMoment (reflectedLaw P) = thirdAbsoluteMoment P := by
  unfold thirdAbsoluteMoment
  rw [reflectedLaw_coe, integral_map (by fun_prop) (by fun_prop)]
  simp only [abs_neg]

theorem StandardizedLaw.reflected {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) : StandardizedLaw (reflectedLaw P) := by
  constructor
  · rw [reflectedLaw_coe]
    apply (integrable_map_measure (g := fun x : ℝ => |x| ^ 3) (by fun_prop)
      (show AEMeasurable (fun x : ℝ => -x) (P : Measure ℝ) by fun_prop)).2
    simpa only [Function.comp_def, abs_neg] using hP.integrable_abs_cube
  · rw [reflectedLaw_coe, integral_map (by fun_prop) (by fun_prop)]
    change (∫ x : ℝ, -(id x) ∂(P : Measure ℝ)) = 0
    rw [integral_neg]
    simpa only [id_eq, neg_zero] using congrArg Neg.neg hP.mean_zero
  · rw [reflectedLaw_coe, integral_map (by fun_prop) (by fun_prop)]
    simpa only [neg_sq] using hP.second_moment_one

/-- Reflection is applied to every coordinate of the actual common product law. -/
theorem normalizedSumLaw_reflectedLaw (P : ProbabilityMeasure ℝ) (n : ℕ) :
    normalizedSumLaw (reflectedLaw P) n =
      (normalizedSumLaw P n).map (fun x : ℝ => -x) := by
  unfold normalizedSumLaw
  simp_rw [reflectedLaw_coe]
  rw [← Measure.pi_map_pi (fun _ : Fin n =>
    (show AEMeasurable (fun x : ℝ => -x) (P : Measure ℝ) by fun_prop))]
  rw [Measure.map_map (measurable_normalizedSum n) (by fun_prop),
    Measure.map_map (by fun_prop) (measurable_normalizedSum n)]
  congr 1
  funext x
  simp [normalizedSum, Finset.sum_neg_distrib, neg_div]

/-- For any probability measure, reflecting a closed threshold complements
the original strict threshold. No atomlessness assumption is made. -/
theorem closedCDF_map_neg_neg (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    closedCDF (μ.map (fun y : ℝ => -y)) (-x) = 1 - μ.real (Set.Iio x) := by
  unfold closedCDF
  rw [map_measureReal_apply (by fun_prop) measurableSet_Iic]
  have he : (fun y : ℝ => -y) ⁻¹' Set.Iic (-x) = (Set.Iio x)ᶜ := by
    ext y
    simp only [Set.mem_preimage, Set.mem_Iic, neg_le_neg_iff, Set.mem_compl_iff,
      Set.mem_Iio, not_lt]
  rw [he, probReal_compl_eq_one_sub measurableSet_Iio]

theorem closedCDF_reflectedSum_neg (P : ProbabilityMeasure ℝ) (n : ℕ) (x : ℝ) :
    closedCDF (normalizedSumLaw (reflectedLaw P) n) (-x) =
      1 - (normalizedSumLaw P n).real (Set.Iio x) := by
  rw [normalizedSumLaw_reflectedLaw, closedCDF_map_neg_neg]

/-- The possible atom at `x` makes the reflected closed CDF larger, not smaller. -/
theorem one_sub_closedCDF_le_reflectedSum_neg
    (P : ProbabilityMeasure ℝ) (n : ℕ) (x : ℝ) :
    1 - closedCDF (normalizedSumLaw P n) x ≤
      closedCDF (normalizedSumLaw (reflectedLaw P) n) (-x) := by
  rw [closedCDF_reflectedSum_neg]
  exact sub_le_sub_left (measureReal_mono Set.Iio_subset_Iic_self) 1

/-- Gaussian symmetry has equality because its singleton masses vanish. -/
theorem gaussianCDF_neg (x : ℝ) : gaussianCDF (-x) = 1 - gaussianCDF x := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal (by norm_num)
  have h := closedCDF_map_neg_neg (gaussianReal 0 1) x
  rw [gaussianReal_map_neg, neg_zero] at h
  change gaussianCDF (-x) = 1 - (gaussianReal 0 1).real (Set.Iio x) at h
  rw [h]
  congr 1
  exact measureReal_congr Iio_ae_eq_Iic

end BerryEsseen
