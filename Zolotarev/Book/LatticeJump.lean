module
public import Zolotarev.Book.LatticeFold
public import Zolotarev.Book.SkewLaw
public import Zolotarev.WideInteger
@[expose] public section

/-! Read the exact integral at zero for any coin whose expected count
is an integer. This uses exactly the majorant from the upper bound. -/
noncomputable section
namespace Zolotarev.Book.Lattice
open Set Real Direct MeasureTheory BerryEsseen Match Phase

variable {b m : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ] {n : ℕ} {j : ℤ}

lemma coin_formula (h : Standard μ) (hc : q μ-p μ = b) (n : ℕ) (s : ℝ) :
    Fourier.amplitude (binary μ) n (2*π/period μ) 0 s =
      (prawitzKernelK2 s*coin b (π*s)^n).re := by
  have hp : 0 < period μ := by linarith only [Joint.period_ge h]
  rw [Fourier.amplitude,Fourier.K,prawitzKernelK2,Complex.ofReal_zero,
    mul_zero,Complex.exp_zero,mul_one,skew_binary h,skewCoin,skew_span h,skew_bias h,hc,
    show period μ*(2*π/period μ*s/2) = π*s by field_simp]

theorem jump_eq (h : Standard μ) (hc : q μ-p μ = b) (hj : n*p μ = j) :
    (∫ w in Ioo (0:ℝ) (π/2), response b n w) =
      π*((iid (binary μ) n).real {x | S x ≤ 0}-1/2) := by
  let _ := h.binary_prob
  have hp : 0 < period μ := by linarith only [Joint.period_ge h]
  have hi := Fourier.amplitude_int h.binary_standard n 0
    (by positivity : 0 < 2*π/period μ)
  rw [Wide.exact_jump h (show n*p μ+0*r μ = j by simpa using hj),add_sub_cancel_left]
  refine fold_exact hi ?_
  intro s hs
  have hidx : (n:ℝ)*(1-b) = 2*j := by
    linarith only [hj,congrArg (fun x => (n:ℝ)*x) hc,congrArg (fun x => (n:ℝ)*x) h.p_add_q]
  rw [coin_formula h hc,coin_formula h hc,show π*(1-s) = π-π*s by ring,
    power_mirror hidx,kernel_sum hs.1]
  rfl

end Zolotarev.Book.Lattice
