module
public import Zolotarev.ExactDeriv
@[expose] public section

/-! A change of variable for exact polynomial positivity on a rational interval. -/

namespace Zolotarev.Exact
open Ops Frac Set
abbrev Scalar := Frac ℤ

noncomputable def number (a : Scalar) : ℝ := Frac.read (fun z : ℤ => (z:ℝ)) a

def promote (a : Scalar) : Poly := ⟨[a.data],a.den,a.pos⟩

lemma promote_read (t : ℝ) (a : Scalar) : Frac.read (atReal t) (promote a) = number a := by
  simp [Frac.read,promote,atReal,val,number]

def segment (a b : Scalar) (p : Poly) :=
  plug p (promote a+(promote b-promote a)*variableX)
def positiveOn (a b : Scalar) (p : Poly) := positive (segment a b p)

lemma segment_eq (a b : Scalar) (p : Poly) (t : ℝ) :
    eval t (segment a b p) = eval (number a+(number b-number a)*t) p := by
  rw [segment,plug_eq]
  simp only [eval,read_add (read_real _),read_mul (read_real _),read_sub (read_real _),
    promote_read,variable_read]

theorem positiveOn_sound {a b : Scalar} {p : Poly} {x : ℝ}
    (h : positiveOn a b p = true) (hx : x ∈ Ico (number a) (number b)) :
    0 < eval x p := by
  have hd := sub_pos.mpr (hx.1.trans_lt hx.2)
  have he : (x-number a)/(number b-number a) ∈ Ico (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hx.1) hd.le, (div_lt_one hd).mpr (sub_lt_sub_right hx.2 _)⟩
  have hh := positive_sound (p := segment a b p) h he
  rw [segment_eq,mul_div_cancel₀ _ hd.ne',add_sub_cancel] at hh
  exact hh

def segments (p : Poly) (b : Scalar) : Scalar → List Scalar → Bool
  | a, [] => positiveOn a b p
  | a, x::xs => positiveOn a x p && segments p b x xs

theorem segments_sound {a b : Scalar} {p : Poly} {x : ℝ} {xs : List Scalar}
    (h : segments p b a xs = true) (hx : x ∈ Ico (number a) (number b)) :
    0 < eval x p := by
  induction xs generalizing a with
  | nil => exact positiveOn_sound h hx
  | cons c xs ih =>
    rw [segments,Bool.and_eq_true] at h
    rcases lt_or_ge x (number c) with hc|hc
    · exact positiveOn_sound h.1 ⟨hx.1,hc⟩
    · exact ih h.2 ⟨hc,hx.2⟩

end Zolotarev.Exact
