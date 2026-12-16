module
public import Zolotarev.Book.Dilation
@[expose] public section

/-! Compactly supported comparison kernels. If the end of the support
lies inside the interval, shrinking the interval reduces the estimate
to the last parameter for which the cutoff is inactive. -/

noncomputable section
namespace Zolotarev.Book
open Real Set MeasureTheory

namespace Caps

def K (m : ℕ) (u : ℝ) := (√(1-u))^m
def moment (k m : ℕ) := ∫ v in Ioo (0:ℝ) 1, v^k*K m (v^2)
def mass (h : ℝ) (W q : ℝ → ℝ) (m : ℕ) (y : ℝ) :=
  ∫ v in Ioo (0:ℝ) h, W v*K m (y*q v)
def raw (h : ℝ) (W q : ℝ → ℝ) (y : ℝ) :=
  ∫ v in Ioo (0:ℝ) h, W v*(1-y*q v)^6

lemma K_cont (m : ℕ) : Continuous (K m) := by unfold K;fun_prop

lemma K0 (m : ℕ) (u : ℝ) : 0 ≤ K m u := by unfold K; positivity

lemma K12 (u : ℝ) : K 12 u = (max (1-u) 0)^6 := by
  rw [K,show 12=2*6 by rfl,pow_mul,sq_sqrt']

lemma K12_cut {u : ℝ} (hu : 1 ≤ u) : K 12 u = 0 := by
  rw [K12,max_eq_right (sub_nonpos.mpr hu)]
  norm_num

lemma compact_int {f : ℝ → ℝ} (hf : Continuous f) (h : ℝ) :
    IntegrableOn f (Ioo 0 h) := hf.integrableOn_Icc.mono_set Ioo_subset_Icc_self

lemma cutoff {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (h : ∀ x, a ≤ x → x < b → f x = 0) :
    (∫ x in Ioo (0:ℝ) b, f x) = ∫ x in Ioo (0:ℝ) a, f x := by
  calc
    _ = ∫ x in Ioo (0:ℝ) b, (Ioo (0:ℝ) a).indicator f x := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro x hx
      by_cases hl : x < a
      · exact (indicator_of_mem (show x ∈ Ioo (0:ℝ) a from ⟨hx.1,hl⟩) _).symm
      rw [indicator_of_notMem (show x ∉ Ioo (0:ℝ) a from fun h => hl h.2),
        h _ (le_of_not_gt hl) hx.2]
    _ = _ := by
      rw [setIntegral_indicator measurableSet_Ioo,inter_eq_self_of_subset_right (Ioo_subset_Ioo_right hab)]

variable {W q : ℝ → ℝ} {h c : ℝ} {k : ℕ}

structure Test (h c : ℝ) (k : ℕ) (W q : ℝ → ℝ) : Prop where
  hp : 0 < h
  cp : 0 < c
  wc : Continuous W
  qc : Continuous q
  wp : ∀ v ∈ Icc 0 h, 0 ≤ W v
  qp : ∀ v ∈ Icc 0 h, 0 ≤ q v
  big : 2/3 ≤ q h
  mono : MonotoneOn q (Icc 0 h)
  grow : ∀ s ∈ Ioc (0:ℝ) 1, ∀ v ∈ Icc 0 h, W (s*v) ≤ s^k*W v
  shrink : ∀ s ∈ Ioc (0:ℝ) 1, ∀ v ∈ Icc 0 h, s^2*q v ≤ q (s*v)
  square : ∀ y ∈ Icc (0:ℝ) (3/2), y^(k+1)*raw h W q y^2 ≤ (c*moment k 12)^2

lemma moment_nonneg (k m : ℕ) : 0 ≤ moment k m := by
  apply setIntegral_nonneg measurableSet_Ioo
  intro v hv
  exact mul_nonneg (pow_nonneg hv.1.le _) (K0 _ _)

namespace Test
variable (p : Test h c k W q) {y : ℝ}
include p

lemma last (hy : 0 < y) (hh : y*q h ≤ 1) :
    (√y)^(k+1)*mass h W q 12 y ≤ c*moment k 12 := by
  have he : mass h W q 12 y = raw h W q y := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro v hv
    have hu := (mul_le_mul_of_nonneg_left (p.mono (Ioo_subset_Icc_self hv)
      (right_mem_Icc.mpr p.hp.le) hv.2.le) hy.le).trans hh
    dsimp only
    rw [K12,max_eq_left (sub_nonneg.mpr hu)]
  have hm : y ≤ 3/2 := by linarith only [hh,mul_le_mul_of_nonneg_left p.big hy.le]
  rw [he]
  apply le_of_sq_le_sq _ (mul_nonneg p.cp.le (moment_nonneg _ _))
  rw [mul_pow,← pow_mul,mul_comm (k+1) 2,pow_mul,sq_sqrt hy.le]
  exact p.square y ⟨hy.le,hm⟩

lemma mass_int (m : ℕ) (y : ℝ) :
    IntegrableOn (fun v => W v*K m (y*q v)) (Ioo 0 h) :=
  compact_int (p.wc.mul ((K_cont m).comp (continuous_const.mul p.qc))) _

lemma reduced (hy : 0 < y) {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) (he : y*s^2*q h = 1) :
    mass h W q 12 y ≤ s^(k+1)*mass h W q 12 (y*s^2) := by
  have hh : s*h ≤ h := mul_le_of_le_one_left p.hp.le hs.2
  have ht := p.shrink s hs h (right_mem_Icc.mpr p.hp.le)
  unfold mass
  rw [cutoff (a:=s*h) hh (by
    intro x h₁ h₂
    have hu := p.mono (show s*h ∈ Icc 0 h from ⟨mul_nonneg hs.1.le p.hp.le,hh⟩)
      ⟨(mul_nonneg hs.1.le p.hp.le).trans h₁,h₂.le⟩ h₁
    have hx : 1 ≤ y*q x := by rw [← he,mul_assoc];exact mul_le_mul_of_nonneg_left (ht.trans hu) hy.le
    rw [K12_cut hx,mul_zero]),← scale_Ioo _ p.hp.le hs.1.le,pow_succ',mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hs.1.le
  rw [← integral_const_mul]
  apply setIntegral_mono_on (compact_int
    ((p.wc.comp (continuous_const.mul continuous_id')).mul
      ((K_cont _).comp (continuous_const.mul (p.qc.comp (continuous_const.mul continuous_id'))))) _)
    ((p.mass_int _ _).const_mul _) measurableSet_Ioo
  intro v hv
  rw [← mul_assoc]
  refine mul_le_mul (p.grow s hs v (Ioo_subset_Icc_self hv)) ?_ (K0 _ _)
    (mul_nonneg (pow_nonneg hs.1.le _) (p.wp v (Ioo_subset_Icc_self hv)))
  apply pow_le_pow_left₀ (sqrt_nonneg _) _ _
  apply sqrt_le_sqrt
  rw [mul_assoc y]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (p.shrink s hs v (Ioo_subset_Icc_self hv)) hy.le) _

theorem six (hy : 0 < y) :
    (√y)^(k+1)*mass h W q 12 y ≤ c*moment k 12 := by
  rcases le_or_gt (y*q h) 1 with hm | hm
  · exact p.last hy hm
  let s := √(1/(y*q h))
  have hh : 0 < q h := by linarith only [p.big]
  have hs : s ∈ Ioc (0:ℝ) 1 := by
    refine ⟨by unfold s;positivity,?_⟩
    exact sqrt_le_one.mpr ((div_le_iff₀ (by positivity)).mpr (by linarith))
  have he : y*s^2*q h = 1 := by
    rw [show s^2 = 1/(y*q h) from sq_sqrt (by positivity)]
    field_simp
  have ht := p.last (mul_pos hy (pow_pos hs.1 2)) he.le
  rw [sqrt_mul hy.le,sqrt_sq hs.1.le,mul_pow,mul_assoc] at ht
  exact (mul_le_mul_of_nonneg_left (p.reduced hy hs he) (by positivity)).trans ht

end Test
end Caps
end Zolotarev.Book
