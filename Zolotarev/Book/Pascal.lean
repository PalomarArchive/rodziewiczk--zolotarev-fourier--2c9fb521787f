module
public import Zolotarev.ExactTensor
@[expose] public section

/-! Transform a polynomial at 1/(1+x). A Pascal step multiplies by
1+x and adds the next coefficient. The resulting integer table is in
reverse order compared with the chart at x/(1+x). -/

namespace Zolotarev.Book.Pascal
open Exact Exact.Ops Exact.Box Set

variable {α : Type} [Ops α] {f : α → ℝ} {a b d e : ℕ} {x y t s : ℝ}

def step (a : α) (w : List α) := addList [a] (addList w (bump w))

def run : ℕ → List α → List α → List α
  | 0,_,w => w
  | n+1,p,w => run n p.tail (step (p.headD (num 0)) w)

def lift (d : ℕ) (p : List α) := run (d+1) p []

lemma step_eq (hf : Reads f) (t : ℝ) (a : α) (w : List α) :
    val f t (step a w) = f a+(1+t)*val f t w := by
  rw [step,val_add hf,val_add hf,val_bump hf,val,val]
  ring

lemma run_eq (hf : Reads f) (ht : x*(1+t)=1)
    {p : List α} (hp : p.length ≤ d) (w : List α) :
    (1+t)*val f t (run d p w) = (1+t)^d*((1+t)*val f t w+val f x p) := by
  induction d generalizing p w with
  | zero =>
    have he := List.eq_nil_of_length_eq_zero (le_antisymm hp (by omega))
    rw [he,run,val,pow_zero,one_mul,add_zero]
  | succ d ih =>
    have hp' : p.tail.length ≤ d := by rw [List.length_tail];omega
    rw [run,ih hp',step_eq hf,split_val hf x p,pow_succ]
    linear_combination -(1+t)^d*val f x p.tail*ht

theorem lift_eq (hf : Reads f) (ht : 0 ≤ t) (he : x*(1+t)=1)
    {p : List α} (hp : p.length ≤ d+1) :
    val f t (lift d p) = (1+t)^d*val f x p := by
  apply mul_left_cancel₀ (show (1:ℝ)+t ≠ 0 by positivity)
  rw [lift,run_eq hf he hp,val,pow_succ]
  ring

def table (d e : ℕ) (p : Grid) := lift e (p.map (lift d))

lemma across (ht : 0 ≤ t) (he : x*(1+t)=1) {p : Grid}
    (hp : ∀ l ∈ p, l.length ≤ d+1) :
    val (atReal t) y (p.map (lift d)) = (1+t)^d*val (atReal x) y p := by
  induction p with
  | nil => simp [val]
  | cons a p ih =>
    rw [List.map_cons,val,val,ih (fun l hl => hp l (List.mem_cons_of_mem _ hl))]
    have hh := lift_eq integers ht he (hp a List.mem_cons_self)
    change atReal t (lift d a) = (1+t)^d * atReal x a at hh
    rw [hh]
    ring

theorem table_eq (ht : 0 ≤ t) (hs : 0 ≤ s) (he : x*(1+t)=1) (hx : y*(1+s)=1)
    {p : Grid} (hp : fits d e p = true) :
    val (atReal t) s (table d e p) = ((1+s)^e*(1+t)^d)*val (atReal x) y p := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hp
  have hh : (p.map (lift d)).length ≤ e+1 := by simpa using hp.1
  rw [table,lift_eq (read_real _) hs hx hh,across ht he hp.2,mul_assoc]

lemma chart (hx : x ∈ Ioc (0:ℝ) 1) : ∃ t : ℝ, 0 ≤ t ∧ x*(1+t) = 1 := by
  refine ⟨(1-x)/x,div_nonneg (sub_nonneg.mpr hx.2) hx.1.le,?_⟩
  have := hx.1
  field_simp
  ring

lemma closed_unit {f : ℝ → ℝ} (hc : Continuous f)
    (h : ∀ x ∈ Ioc (0:ℝ) 1, 0 ≤ f x) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ f x := by
  have hh : Ioc (0:ℝ) 1 ⊆ {x | 0 ≤ f x} := h
  have he := closure_minimal hh (isClosed_le continuous_const hc)
  rw [closure_Ioc (by norm_num : (0:ℝ) ≠ 1)] at he
  exact he hx

lemma continuous_grid (p : Grid) {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun x => val (atReal (a x)) (b x) p) := by
  induction p with
  | nil => exact continuous_const
  | cons k p ih =>
    have hk : Continuous (fun y => atReal y k) :=
      continuous_iff_continuousAt.mpr fun y => (derivativeData_eq k y).continuousAt
    exact (hk.comp ha).add (hb.mul ih)

def test (d e : ℕ) (p : Bi) : Bool :=
  fits d e p.data && (table d e p.data).all nonnegative

lemma grid_pos {p : Grid} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (h : p.all nonnegative = true) : 0 ≤ val (atReal t) s p := by
  induction p with
  | nil => simp [val]
  | cons a p ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    exact add_nonneg (nonnegative_sound ht h.1) (mul_nonneg hs (ih h.2))

theorem sound {p : Bi} (h : test d e p)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    0 ≤ eval₂ x y p := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply closed_unit (continuous_grid p.data continuous_id continuous_const) _ hx
  intro x hx
  apply closed_unit (continuous_grid p.data continuous_const continuous_id) _ hy
  intro y hy
  obtain ⟨t,ht,he⟩ := chart hx
  obtain ⟨s,hs,hf⟩ := chart hy
  rw [test,Bool.and_eq_true] at h
  have hh := grid_pos ht hs h.2
  rw [table_eq ht hs he hf h.1] at hh
  exact nonneg_of_mul_nonneg_right hh (by positivity)

end Zolotarev.Book.Pascal
