module
public import Zolotarev.Book.CapRate
@[expose] public section

/-! The two prices when both powers are at least six. -/
noncomputable section
namespace Zolotarev.Book
open Real Set MeasureTheory

theorem large_prices {n : ℕ} {z : ℝ} (hn : 14 ≤ n) (hz : z ∈ Ioc (0:ℝ) 1) :
    priceV n z ≤ 11/36 ∧ priceV n z+priceJ n z ≤ 23/48 := by
  let x := 1/(n:ℝ)
  have hn' : 14 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hx : x ∈ Icc (0:ℝ) (1/14) :=
    ⟨by unfold x;positivity,one_div_le_one_div_of_le (by norm_num) hn'⟩
  have hN := halfN_pos (n:=n) (by omega)
  have hm : 0 < halfN n-1/2 := by unfold halfN;linarith
  have he : halfN n*x = 1/2 := by unfold halfN x;field_simp
  obtain ⟨hp,hq⟩ := cube_shifts hN hx he
  have hW : ∀ v, 0 ≤ v → 0 ≤ lowWeight v := fun _ _ => by norm_num [lowWeight]
  have hl := priced_power lowProfile hz.1 (m:=n-1) (by omega)
  have hh := priced_power highProfile hz.1 (m:=n-2) (by omega)
  rw [show ((↑(n-1:ℕ):ℝ)+2)/2 = halfN n+1/2 by
    rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one,halfN];ring] at hl
  rw [show ((↑(n-2:ℕ):ℝ)+2)/2 = halfN n by
    rw [Nat.cast_sub (by omega : 2 ≤ n),Nat.cast_ofNat,halfN];ring] at hh
  have h1 := (price_shift hN (by positivity) hz.1 hW
    (f:=curve bend z (n-1)) (by intro v;unfold curve;positivity) hp).trans
    (mul_le_mul_of_nonneg_left hl (by linarith only [hx.2]))
  have h2 := (price_shift hN hm hz.1 hW (fun v => (heat_pos _ v).le) hq).trans
    (mul_le_mul_of_nonneg_left (price_plain hm hz.1) (by linarith only [hx.1]))
  have hv : priceV n z ≤ 39/128 := by
    rw [priceV,coinCurve]
    linarith only [h1,h2,hx.1]
  unfold priceJ
  have hd := discount_mem hz
  have hc := (mul_le_mul_of_nonneg_left hh hd.1.le).trans
    (mul_le_of_le_one_left (by norm_num) hd.2)
  constructor <;> linarith only [hv,hc]

end Zolotarev.Book
