module
public import Zolotarev.Book.SmallScale
public import Zolotarev.Book.Large
@[expose] public section

/-! The three prices needed by the proof are now bounded for the full range. -/
noncomputable section
namespace Zolotarev.Book
open Exact Exact.Frac Set Real

variable {n : ℕ} {z : ℝ}

lemma eval_plus (h : ℝ) (p q : Poly) : eval h (p+q) = eval h p+eval h q :=
  read_add (read_real h) p q

lemma small_polys (hn : 2 ≤ n) (hz : z ∈ Ioc (0:ℝ) 1) :
    priceV n z ≤ cubeRate (halfN n*z) * eval z (polyV n) / 3 ∧
    priceJ n z ≤ cubeRate (halfN n*z) * eval z (polyJ n) / 3 := by
  have ht := mul_pos (halfN_pos hn) hz.1
  have hb : Continuous bend := by unfold bend;fun_prop
  have hq : ∀ {w}, w ∈ Icc (0:ℝ) d₀ → z*bend w ∈ Icc (0:ℝ) 1 := by
    intro w hw
    have hh := bend_unit hw
    exact ⟨mul_nonneg hz.1.le hh.1,(mul_le_of_le_one_left hh.1 hz.2).trans hh.2⟩
  have hl : ∀ v, 0 ≤ v → 0 ≤ lowWeight v := fun v _ => by norm_num [lowWeight]
  constructor
  · rw [priceV,polyV,eval_plus,mul_add,add_div]
    exact add_le_add
      (price_piece _ read_low (read_bend z) continuous_const hb hl hq ht)
      (price_heat hn hz.1 ht)
  · have he : eval z (polyJ n) = discount z * eval z (polyPiece (n-2) polyHigh polyBend) := by
      rw [eval,polyJ,read_mul (read_real z),read_sub (read_real z),
        read_nat (read_real z),read_mul (read_real z),variable_read,read_lit (read_real z)]
      norm_num [discount,eval]
    rw [priceJ,he,mul_left_comm,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (price_piece _ read_high (read_bend z) high_cont hb (fun _ hv => high_nonneg hv) hq ht)
      (discount_mem hz).1.le

theorem small_prices (hn : 2 ≤ n) (hu : n < 14) (hz : z ∈ Ioc (0:ℝ) 1) :
    priceV n z ≤ 11/36 ∧ priceV n z+priceJ n z ≤ 23/48 := by
  obtain ⟨hl,hh⟩ := Bool.and_eq_true_iff.mp (small_checks hn hu)
  obtain ⟨hv,hj⟩ := small_polys hn hz
  have he : number (lit 11 36) = 11/36 := by norm_num [number,read_lit integers]
  have hf : number (lit 23 48) = 23/48 := by norm_num [number,read_lit integers]
  have hc := small_scale hn hz (by rw [he];norm_num) hl
  have hd := small_scale hn hz (by rw [hf];norm_num) hh
  rw [he] at hc
  rw [hf,eval_plus,mul_add,add_div] at hd
  exact ⟨hv.trans hc,(add_le_add hv hj).trans hd⟩

theorem prices (hn : 2 ≤ n) (hz : z ∈ Ioc (0:ℝ) 1) :
    priceV n z ≤ 11/36 ∧ priceV n z+priceJ n z ≤ 23/48 := by
  rcases lt_or_ge n 14 with hu|hu
  · exact small_prices hn hu hz
  · exact large_prices hu hz

end Zolotarev.Book
