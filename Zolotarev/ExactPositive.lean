module
public import Zolotarev.ExactFrac
@[expose] public section

/-!
For 0 ≤ x < 1 let t = x/(1-x). A single Horner pass builds
(1+t)^d and (1+t)^d p(t/(1+t)). Positivity of the latter follows
from its integer coefficients.
-/

namespace Zolotarev.Exact
open Ops Set

abbrev Poly := Frac (List ℤ)
abbrev Bi := Frac (List (List ℤ))

noncomputable def atReal (t : ℝ) := val (fun z : ℤ => (z:ℝ)) t
noncomputable def eval (t : ℝ) (p : Poly) := Frac.read (atReal t) p
noncomputable def eval₂ (t s : ℝ) (p : Bi) := Frac.read (val (atReal t) s) p

lemma read_real (t : ℝ) : Reads (atReal t) := integers.list t

def transform : List ℤ → List ℤ × List ℤ
  | [] => ([1],[])
  | a::p =>
    let q := transform p
    let r := addList q.1 (0::q.1)
    (r,addList (r.map (fun x => a*x)) (0::q.2))

theorem transform_eq (t : ℝ) (p : List ℤ) (ht : 0 ≤ t) :
    0 < atReal t (transform p).1 ∧
      atReal t (transform p).2 = atReal t (transform p).1 * atReal (t/(1+t)) p := by
  induction p with
  | nil => simp [transform,atReal,val]
  | cons a p ih =>
    let q := transform p
    let r := addList q.1 (0::q.1)
    have hr : atReal t r = (1+t)*atReal t q.1 := by
      unfold r atReal
      rw [val_add integers,val,Int.cast_zero];ring
    have hh : atReal t (r.map (fun x => a*x)) = a*atReal t r :=
      val_scale integers t a r
    have hq : atReal t q.2 = atReal t q.1*atReal (t/(1+t)) p := ih.2
    have hp : 0 < atReal t q.1 := ih.1
    change 0 < atReal t r ∧ atReal t (addList (r.map (fun x => a*x)) (0::q.2)) =
      atReal t r * atReal (t/(1+t)) (a::p)
    refine ⟨by rw [hr];positivity,?_⟩
    rw [(show ∀ u v, atReal t (addList u v) = atReal t u + atReal t v from val_add integers t),
      hh,hr,show atReal t (0::q.2) = 0+t*atReal t q.2 by simp [atReal,val],hq]
    change _ = _*((a:ℝ) + t/(1+t)*atReal (t/(1+t)) p)
    field_simp
    ring

def nonnegative (p : List ℤ) := p.all (fun a => decide (0 ≤ a))
def leading : List ℤ → Bool
  | [] => false
  | a::p => decide (0 < a) && nonnegative p

def positive (p : Poly) := leading (transform p.data).2

lemma nonnegative_sound {p : List ℤ} {t : ℝ} (ht : 0 ≤ t) (h : nonnegative p = true) :
    0 ≤ atReal t p := by
  induction p with
  | nil => simp [atReal,val]
  | cons a p ih =>
    simp only [nonnegative,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    exact add_nonneg (show 0 ≤ (a:ℝ) by exact_mod_cast h.1) (mul_nonneg ht (ih h.2))

lemma leading_sound {p : List ℤ} {t : ℝ} (ht : 0 ≤ t) (h : leading p = true) :
    0 < atReal t p := by
  cases p with
  | nil => simp [leading] at h
  | cons a p =>
    simp only [leading,Bool.and_eq_true,decide_eq_true_eq] at h
    exact add_pos_of_pos_of_nonneg (Int.cast_pos.mpr h.1)
      (mul_nonneg ht (nonnegative_sound ht h.2))

theorem positive_sound {p : Poly} {x : ℝ} (h : positive p = true) (hx : x ∈ Ico (0:ℝ) 1) :
    0 < eval x p := by
  have hd := sub_pos.mpr hx.2
  have ht := div_nonneg hx.1 hd.le
  have hh := leading_sound ht (show leading (transform p.data).2 = true from h)
  obtain ⟨hp,he⟩ := transform_eq _ p.data ht
  have hi : x/(1-x)/(1+x/(1-x)) = x := by
    have hu : 0 < 1+x/(1-x) := add_pos_of_pos_of_nonneg zero_lt_one ht
    field_simp
    ring
  rw [hi] at he
  rw [he] at hh
  exact div_pos (pos_of_mul_pos_right hh hp.le) (Nat.cast_pos.mpr p.pos)

end Zolotarev.Exact
