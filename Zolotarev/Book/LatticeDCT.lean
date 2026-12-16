module
public import Zolotarev.Book.LatticeScale
@[expose] public section

/-! On the Gaussian scale the real term tends to one, and the pole
reads the cubic imaginary term. The bias may vary with the index. -/
noncomputable section
namespace Zolotarev.Book.Lattice
open Set Real Direct MeasureTheory Filter Topology

variable {b : ℕ → ℝ} {B v : ℝ}

lemma variance_top (hb : ∀ n, b n ∈ Icc (0:ℝ) (1/6)) :
    Tendsto (fun n => variance n (b n)) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_div_const
    (by norm_num : (0:ℝ) < 2))
  filter_upwards with n
  unfold variance
  have hh : 1/2 ≤ 1-(b n)^2 := by nlinarith [(hb n).1,(hb n).2]
  linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) n)]

lemma pointwise (hb : ∀ n, b n ∈ Icc (0:ℝ) (1/6)) (hlim : Tendsto b atTop (𝓝 B))
    (hv : 0 < v) : Tendsto (fun n => rescaled n (b n) v) atTop (𝓝 (limiting B v)) := by
  have hm := variance_top hb
  have hs : Tendsto (fun n => zoom n (b n)) atTop atTop :=
    tendsto_sqrt_atTop.comp (hm.atTop_div_const (by norm_num : (0:ℝ) < 2))
  let w (n : ℕ) := v/zoom n (b n)
  have hw : Tendsto w atTop (𝓝 0) := tendsto_const_nhds.div_atTop hs
  have hg : Tendsto (fun n => normal (b n) (w n)) atTop (𝓝 1) := by
    simpa [normal] using
      ((((tendsto_const_nhds (x:=(1:ℝ))).sub (hlim.pow 2)).mul (hw.pow 2)).neg.div_const 2).rexp
  have hi : ∀ᶠ n in atTop, 0 < n ∧ v ∈ window (zoom n (b n)) := by
    filter_upwards [eventually_gt_atTop 0,
      (hs.atTop_mul_const (by positivity : 0 < π/2)).eventually (eventually_gt_atTop v)]
      with n hn hn'
    exact ⟨hn,hv,hn'⟩
  let u := 2*v^2
  have hl : Tendsto (fun n => minor (b n) (variance n (b n)) u) atTop (𝓝 (1+B*u/3)) := by
    have he := (tendsto_const_nhds (x:=u^2*((u+6)^2+4))).div_atTop
      (hm.const_mul_atTop (by norm_num : (0:ℝ) < 64))
    simpa only [minor,sub_zero] using
      ((tendsto_const_nhds (x:=(1:ℝ))).add ((hlim.mul_const u).div_const 3)).sub he
  have hu : Tendsto (fun n => 1+b n*u/(3*normal (b n) (w n))) atTop (𝓝 (1+B*u/3)) := by
    simpa only [Pi.div_apply,mul_one] using (tendsto_const_nhds (x:=(1:ℝ))).add
      ((hlim.mul_const u).div (hg.const_mul 3) (by norm_num))
  have hz : Tendsto (fun n => latticeValue (w n) (Z (b n) (w n)^n)) atTop
      (𝓝 (1+B*u/3)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
    · filter_upwards [hi] with n hn
      have hh := minor_bound (hb n) (zoom_mem hn.1 (hb n) hn.2)
        (variance_pos hn.1 (hb n)) rfl
      rw [zoom_eq hn.1 (hb n)] at hh
      exact hh
    filter_upwards [hi] with n hn
    have hh := (signed_bounds (hb n) (zoom_mem hn.1 (hb n) hn.2)
      (show variance n (b n) = n*(1-b n^2) from rfl)).2
    rw [zoom_eq hn.1 (hb n)] at hh
    exact hh
  refine (hz.const_mul (heat 1 v)).congr' ?_
  filter_upwards [hi] with n hn
  exact (rescaled_eq hn.1 (hb n) hn.2).symm

def scaled (n : ℕ) (b : ℝ) := 2*unitRate 1*(∫ v in Ioi (0:ℝ), rescaled n b v)

theorem scaled_limit (hb : ∀ n, b n ∈ Icc (0:ℝ) (1/6)) (hlim : Tendsto b atTop (𝓝 B)) :
    Tendsto (fun n => scaled n (b n)) atTop (𝓝 (1+B/3)) := by
  rw [← limiting_int]
  apply Tendsto.const_mul
  refine tendsto_integral_of_dominated_convergence major
    (fun n => (rescaled_measurable n (b n)).aestronglyMeasurable) major_int
    (fun n => Eventually.of_forall (envelope (hb n) n)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  exact pointwise hb hlim hv

end Zolotarev.Book.Lattice
