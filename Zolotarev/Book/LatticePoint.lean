module
public import Zolotarev.Book.LatticeCoin
@[expose] public section

/-! A matching lower polynomial for the full lattice kernel.
At a lattice threshold reflection restores 1+i cot w. -/
noncomputable section
namespace Zolotarev.Book.Lattice
open Set Real Direct

def minor (b m u : ℝ) := 1+b*u/3-u^2*((u+6)^2+4)/(64*m)
def latticeValue (w : ℝ) (z : ℂ) := z.re-(1-freq w)/w*z.im

variable {b w m u : ℝ} {n : ℕ}

lemma price (_hm : 0 < m) (hu : m*w^2 = u) :
    1+b*u/3 - w^2*(u/2+u^2/16) -
      (w^2/2+w^2*(u/2+u^2/16))*(u/4) = minor b m u := by
  rw [minor,← hu]
  field_simp
  ring

lemma lower_power {z : ℂ} {e h : ℝ}
    (hw : 0 < w) (hm : 0 < m) (hu : m*w^2 = u)
    (ht : freq w ∈ Icc 0 1) (ht' : freq w ≤ w^2/2)
    (he : n*e ≤ w^2*u/2) (hh : 0 ≤ h)
    (hl : b*u/3 ≤ n*h/w) (hr : n*h/w ≤ u/4)
    (hz : 1-Q n e h ≤ z.re) (hi : n*h*(1-Q n e h) ≤ -z.im) :
    minor b m u ≤ latticeValue w z := by
  have hp : 0 < u := hu ▸ mul_pos hm (pow_pos hw _)
  have hc : Q n e h ≤ w^2*(u/2+u^2/16) := by
    unfold Q
    have h₂ := pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hw).mp hr) 2
    linarith only [he,h₂]
  have h₀ : 0 ≤ w^2*(u/2+u^2/16) := by positivity
  have h₁ : 0 ≤ (n:ℝ)*h/w := by positivity
  have hq : (1-freq w)*(1-Q n e h) ≥ 1-(w^2/2+w^2*(u/2+u^2/16)) := by
    linarith only [mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr ht.2),
      mul_nonneg ht.1 h₀,ht']
  have hx : (1-freq w)*(1-Q n e h)*(n*h/w) ≤ -((1-freq w)/w*z.im) := by
    rw [show (1-freq w)*(1-Q n e h)*(n*h/w) = (1-freq w)/w*(n*h*(1-Q n e h)) by ring,
      ← mul_neg]
    exact mul_le_mul_of_nonneg_left hi (div_nonneg (sub_nonneg.mpr ht.2) hw.le)
  rw [← price hm hu,latticeValue]
  linarith only [hx,hz,hl,hc,mul_le_mul_of_nonneg_right hq h₁,
    mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ w^2/2+w^2*(u/2+u^2/16))]

theorem minor_bound (hb : b ∈ Icc (0:ℝ) (1/6)) (hw : w ∈ Ioc 0 (π/2))
    (hm : 0 < m) (he : m = n*(1-b^2)) :
    minor b m (m*w^2) ≤ latticeValue w (Z b w ^ n) := by
  obtain ⟨hz,hr,he₁,hl,hu⟩ := bounds hb hw
  let a : Band := ⟨b,w,⟨hb.1,by linarith [hb.2]⟩,hw⟩
  have ht : freq w ≤ w^2/2 := by
    have hi : a.p.t*a.p.r ≤ a.w^2 := a.xm
    change a.p.t ≤ a.w^2/2
    linarith only [hi,mul_le_mul_of_nonneg_left a.p.rlo a.p.t0.le,a.p.t0]
  have hp : 0 ≤ -(Z b w).im := le_trans
    (by have := hb.1; have := hw.1; have : 0 < 1-b^2 := a.p.α0; positivity) hl
  obtain ⟨hy,hi,_⟩ := power hz (e:=1-(Z b w).re) (by ring)
    (h:=-(Z b w).im) (by ring) hr hp n
  apply lower_power hw.1 hm rfl (freq_range (Ioc_subset_Icc_self hw)) ht ?_ hp ?_ ?_ hy hi
  · rw [he]
    linarith only [mul_le_mul_of_nonneg_left he₁ (Nat.cast_nonneg (α:=ℝ) n)]
  · rw [le_div_iff₀ hw.1,he]
    linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) n)]
  · rw [div_le_iff₀ hw.1,he]
    linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) n)]

end Zolotarev.Book.Lattice
