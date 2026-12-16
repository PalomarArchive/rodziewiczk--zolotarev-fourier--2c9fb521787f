module
public import Zolotarev.ExactHomogeneous
@[expose] public section

/-! Clearing the positive denominators on a product of intervals. -/

namespace Zolotarev.Exact.Box
open Ops Frac Set

variable {α : Type} [Ops α] {f : α → ℝ} {a b d : ℕ} {x t : ℝ}

abbrev Grid := List (List ℤ)

def fits (d e : ℕ) (p : Grid) :=
  decide (p.length ≤ e+1) && p.all (fun l => decide (l.length ≤ d+1))

def across (a b d : ℕ) (p : Grid) := p.map (hom a b d)
def tensor (a b c h d e : ℕ) (p : Grid) := hom c h e (across a b d p)

variable {c h e : ℕ} {u s : ℝ} {p : Grid}

lemma across_eq (he : a+b*t = x*(1000*(1+t)))
    (hp : ∀ l ∈ p, l.length ≤ d+1) :
    val (atReal t) s (across a b d p) = normal t d * val (atReal x) s p := by
  induction p with
  | nil => simp [across,val]
  | cons l p ih =>
    rw [across,List.map_cons,val,val,← across,ih (fun l hl => hp l (List.mem_cons_of_mem _ hl))]
    have hh := hom_eq integers he (hp l List.mem_cons_self)
    change atReal t (hom a b d l) = normal t d * atReal x l at hh
    rw [hh]
    ring

theorem tensor_eq (he : a+b*t = x*(1000*(1+t))) (hf : c+h*u = s*(1000*(1+u)))
    (hp : fits d e p = true) :
    val (atReal t) u (tensor a b c h d e p) =
      (normal u e*normal t d)*val (atReal x) s p := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hp
  have hh : (across a b d p).length ≤ e+1 := by simpa [across] using hp.1
  rw [tensor,hom_eq (read_real t) hf hh,across_eq he hp.2,mul_assoc]

def weights (d e : ℕ) : Grid := column (denom e) (denom d)

theorem weights_eq (t u : ℝ) (d e : ℕ) :
    val (atReal t) u (weights d e) = normal u e * normal t d := by
  rw [weights,column_eq (read_real t),denom_eq,denom_eq]

end Zolotarev.Exact.Box
