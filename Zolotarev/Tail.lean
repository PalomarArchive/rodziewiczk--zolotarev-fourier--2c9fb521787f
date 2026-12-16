module
public import Zolotarev.Characteristic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
@[expose] public section

/-! Positive-ray tail estimates for a closed half-line majorant. -/

noncomputable section
namespace Zolotarev.Phase

open Filter

def term (x : ℝ) (i : ℕ) := 1 / (x + i + 1)^2

def tail (x : ℝ) := ∑' i : ℕ, term x i

def midpoint (x : ℝ) := 1 / (x + 1/2)

def trap (x : ℝ) := 1/x - 1/(2*x^2)

private lemma midpoint_step {x : ℝ} (hx : 0 < x) :
    1/(x+1)^2 ≤ midpoint x - midpoint (x+1) := by
  unfold midpoint
  field_simp
  nlinarith

private lemma trap_step {x : ℝ} (hx : 0 < x) :
    trap x - trap (x+1) ≤ 1/(x+1)^2 := by
  unfold trap
  field_simp
  nlinarith

private lemma partial_upper {x : ℝ} (hx : 0 < x) (n : ℕ) :
    ∑ i ∈ Finset.range n, term x i ≤ midpoint x := by
  let f (i : ℕ) := midpoint (x+i)
  calc
    _ ≤ ∑ i ∈ Finset.range n, (f i - f (i+1)) := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [f, term, Nat.cast_succ,← add_assoc] using
        (midpoint_step (x := x + i) (by positivity))
    _ = f 0 - f n := Finset.sum_range_sub' f n
    _ ≤ _ := by
      simp only [f,Nat.cast_zero,add_zero]
      exact sub_le_self _ (by unfold midpoint; positivity)

private lemma partial_lower {x : ℝ} (hx : 0 < x) (n : ℕ) :
    trap x - trap (x+n) ≤ ∑ i ∈ Finset.range n, term x i := by
  let f (i : ℕ) := trap (x+i)
  calc
    _ = f 0 - f n := by simp [f]
    _ = ∑ i ∈ Finset.range n, (f i - f (i+1)) := (Finset.sum_range_sub' f n).symm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [f, term, Nat.cast_succ,←add_assoc] using
        (trap_step (x := x + i) (by positivity))

lemma summable_term {x : ℝ} (hx : 0 < x) : Summable (term x) :=
  summable_of_sum_range_le (fun _ => by unfold term; positivity) (partial_upper hx)

lemma tail_upper {x : ℝ} (hx : 0 < x) : tail x ≤ 1/(x+1/2) :=
  le_of_tendsto (summable_term hx).tendsto_sum_tsum_nat (Eventually.of_forall (partial_upper hx))

lemma tail_lower {x : ℝ} (hx : 0 < x) : 1/x - 1/(2*x^2) ≤ tail x := by
  have ht : Tendsto (fun n : ℕ => x + (n:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left hx.le) tendsto_natCast_atTop_atTop
  have h₀ : Tendsto (fun n : ℕ => trap (x + n)) atTop (nhds 0) := by
    have hh := ht.inv_tendsto_atTop
    have he (z : ℝ) : trap z = z⁻¹ - (z⁻¹)^2/2 := by
      unfold trap
      rw [one_div,one_div,mul_inv,← inv_pow]
      ring
    simp_rw [he]
    simpa using hh.sub ((hh.pow 2).div_const 2)
  have he : Tendsto (fun n : ℕ => trap x - trap (x + n)) atTop (nhds (trap x)) := by
    simpa using tendsto_const_nhds (x := trap x) |>.sub h₀
  exact le_of_tendsto_of_tendsto he (summable_term hx).tendsto_sum_tsum_nat
    (Eventually.of_forall (partial_lower hx))

@[fun_prop] lemma measurable_tail : Measurable tail := by
  unfold tail
  apply Measurable.tsum
  intro i
  unfold term
  fun_prop

end Zolotarev.Phase
