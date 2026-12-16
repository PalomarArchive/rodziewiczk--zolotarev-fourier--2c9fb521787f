module
public import Zolotarev.Book.DilationCost
@[expose] public section

/-! The three weights used to price the change of law. -/
noncomputable section
namespace Zolotarev.Book
open Real Set MeasureTheory

def p₀ : ℝ := 157/50
def d₀ : ℝ := 11/7
def bend (v : ℝ) := v^2*(1-2*v/5)
def highWeight (v : ℝ) := 2*v*reflectWeight (v/p₀)

def lowWeight (_ : ℝ) : ℝ := 33/32

lemma mirror_mono : MonotoneOn reflectWeight (Ici 0) := by
  intro u hu v _ huv
  unfold reflectWeight
  linarith only [huv,pow_le_pow_left₀ (show 0 ≤ u from hu) huv 3]

lemma mirror_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ reflectWeight v := by
  unfold reflectWeight
  positivity

lemma high_mono : MonotoneOn highWeight (Icc 0 d₀) := by
  intro u hu v hv huv
  have hp : 0 < p₀ := by norm_num [p₀]
  have hl := div_nonneg hu.1 hp.le
  have hr := div_nonneg hv.1 hp.le
  exact mul_le_mul (mul_le_mul_of_nonneg_left huv (by norm_num))
    (mirror_mono hl hr (div_le_div_of_nonneg_right huv hp.le))
    (mirror_nonneg hl) (mul_nonneg (by norm_num) hv.1)

lemma bend_mono : MonotoneOn bend (Icc 0 d₀) := by
  intro u hu v hv huv
  apply Direct.onSegment huv
  intro w hw
  have he : 0 ≤ w := hu.1.trans hw.1
  have hh : w ≤ 11/7 := hw.2.trans hv.2
  refine ⟨_,?_,mul_nonneg he (show 0 ≤ 2-6*w/5 by linarith)⟩
  have hd := hasDerivAt_id' w
  convert (hd.pow 2).mul (((hd.const_mul 2).div_const 5).const_sub 1) using 1
  · rfl
  norm_num
  ring

lemma bend_unit {v : ℝ} (hv : v ∈ Icc 0 d₀) : bend v ∈ Icc (0:ℝ) 1 :=
  ⟨(by norm_num [bend] : (0:ℝ) ≤ bend 0).trans
    (bend_mono (left_mem_Icc.mpr (by norm_num [d₀])) hv hv.1),
    (bend_mono hv (right_mem_Icc.mpr (by norm_num [d₀])) hv.2).trans (by norm_num [bend,d₀])⟩

lemma high_cont : Continuous highWeight := by
  unfold highWeight reflectWeight
  fun_prop

lemma high_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ highWeight v := by
  have hp : 0 < p₀ := by norm_num [p₀]
  exact mul_nonneg (by positivity) (mirror_nonneg (by positivity))

end Zolotarev.Book
