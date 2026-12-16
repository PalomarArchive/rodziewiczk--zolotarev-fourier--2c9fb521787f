module
public import Zolotarev.FourierBridge
public import Zolotarev.JointScale
@[expose] public section

/-! Exactness at an integer jump is a property of the majorant.
It applies before any numerical estimates are made. -/
namespace Zolotarev.Wide
open Set Real Joint BerryEsseen MeasureTheory Match Phase Frequency ProbabilityTheory

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {n : ℕ} {H : ℝ} {j : ℤ}

lemma integer_majorant (k : ℤ) : majorant k = closed k := by
  have hh : Real.sin (π*k) = 0 := by rw [mul_comm];exact Real.sin_int_mul_pi _
  simp [majorant,gap,sineWeight,mul_neg,hh]

variable (hm : Standard μ)
include hm

lemma grid_ae :
    ∀ᵐ x ∂binary μ, ∃ k : ℤ, x*r μ+p μ = k := by
  rw [binary,ae_add_measure_iff]
  constructor
  · apply Measure.ae_smul_measure
    simp only [ae_dirac_eq,Filter.eventually_pure]
    refine ⟨1,?_⟩
    rw [a,div_mul_cancel₀ _ hm.r_pos.ne',Int.cast_one]
    linarith only [hm.p_add_q]
  apply Measure.ae_smul_measure
  simp only [ae_dirac_eq,Filter.eventually_pure]
  exact ⟨0,by rw [b,neg_mul,div_mul_cancel₀ _ hm.r_pos.ne',Int.cast_zero];ring⟩

lemma grid_sum (n : ℕ) :
    ∀ᵐ x ∂iid (binary μ) n, ∃ k : ℤ, S x*r μ+n*p μ = k := by
  let _ := hm.binary_prob
  have hv : ∀ᵐ x ∂iid (binary μ) n, ∀ i : Fin n, ∃ k : ℤ, x i*r μ+p μ = k := by
    apply ae_all_iff.mpr
    intro i
    exact (measurePreserving_eval (fun _ : Fin n => binary μ) i).quasiMeasurePreserving.ae
      (grid_ae hm)
  filter_upwards [hv] with x hx
  choose k hk using hx
  refine ⟨∑ i, k i,?_⟩
  rw [Int.cast_sum,S,Finset.sum_mul]
  simp_rw [← hk]
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

lemma exact_jump (hj : n*p μ + H*r μ = j) :
    (iid (binary μ) n).real {x | S x ≤ H} =
    1/2+∫ s in Ioo (0:ℝ) 1, Fourier.amplitude (binary μ) n (2*π/period μ) H s := by
  let _ := hm.binary_prob
  have hd : 0 < period μ := by linarith only [period_ge hm]
  let Y (x : Fin n → ℝ) := (H-S x)/period μ
  have hy : Measurable Y := by unfold Y;fun_prop
  have he : {x | 0 ≤ Y x} = {x | S x ≤ H} := by
    ext x
    change 0 ≤ (H-S x)/period μ ↔ S x ≤ H
    rw [le_div_iff₀ hd,zero_mul,sub_nonneg]
  rw [← Fourier.expectation hm.binary_standard n H hd,← he,← mean_closed hy]
  apply integral_congr_ae
  filter_upwards [grid_sum hm n] with x hx
  obtain ⟨k,hk⟩ := hx
  have hu : (H-S x)/period μ = ((j-k:ℤ):ℝ) := by
    rw [period,div_eq_mul_inv,one_div,inv_inv,Int.cast_sub]
    linarith only [hj,hk]
  change closed ((H-S x)/period μ) = _
  rw [hu,integer_majorant]

end Zolotarev.Wide
