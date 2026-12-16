module
public import Zolotarev.Rays
@[expose] public section

/-! The matching distribution as an actual probability measure. -/

noncomputable section
namespace Zolotarev.Match

open MeasureTheory

def binary (μ : Measure ℝ) : Measure ℝ :=
  ENNReal.ofReal (p μ) • Measure.dirac (a μ) +
  ENNReal.ofReal (q μ) • Measure.dirac (- b μ)

lemma int_atom {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) (x w : ℝ) :
    Integrable f (ENNReal.ofReal w • Measure.dirac x) :=
  (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top

lemma int_binary {E : Type*} [NormedAddCommGroup E] (μ : Measure ℝ) (f : ℝ → E) :
    Integrable f (binary μ) :=
  (int_atom f _ _).add_measure (int_atom f _ _)

namespace Standard

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : Standard μ)
include h

theorem binary_prob : IsProbabilityMeasure (binary μ) := by
  constructor
  simp [binary, Measure.add_apply, ← ENNReal.ofReal_add h.p_pos.le h.q_pos.le, h.p_add_q]

theorem binary_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℝ → E) : (∫ x, f x ∂binary μ) = p μ • f (a μ) + q μ • f (- b μ) := by
  unfold binary
  rw [integral_add_measure (int_atom f _ _) (int_atom f _ _)]
  simp [integral_smul_measure, ENNReal.toReal_ofReal h.p_pos.le, ENNReal.toReal_ofReal h.q_pos.le]

theorem binary_standard : Standard (binary μ) := by
  refine ⟨int_binary μ _, ?_, ?_⟩
  · rw [h.binary_integral]
    simp [smul_eq_mul,h.pa,h.qb]
  · rw [h.binary_integral]
    simp [smul_eq_mul,h.pa_sq,h.qb_sq,add_comm,h.p_add_q]

theorem binary_rays : p (binary μ) = p μ ∧ q (binary μ) = q μ := by
  constructor
  · unfold p
    rw [h.binary_integral, smul_eq_mul, smul_eq_mul]
    change p μ * down (a μ)^2 + q μ * down (-b μ)^2 = p μ
    simp [down,max_eq_right (neg_nonpos.mpr h.a_pos.le),max_eq_left h.b_pos.le,h.qb_sq]
  · unfold q
    rw [h.binary_integral, smul_eq_mul, smul_eq_mul]
    change p μ * up (a μ)^2 + q μ * up (-b μ)^2 = q μ
    simp [up,max_eq_left h.a_pos.le,max_eq_right (neg_nonpos.mpr h.b_pos.le),h.pa_sq]

theorem binary_ρ : ρ (binary μ) = B μ := by
  unfold ρ
  rw [h.binary_integral]
  simpa [abs_of_pos h.a_pos, abs_of_pos h.b_pos, smul_eq_mul] using h.third_binary

end Standard
end Zolotarev.Match
