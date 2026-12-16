module
public import Zolotarev.Book.Slice
@[expose] public section

/-! Any comparison with the sixth power gives the very same comparison
for every higher integer or half-integer power. -/

noncomputable section
namespace Zolotarev.Book
open Real Set MeasureTheory

namespace Caps.Test
variable {W q : ℝ → ℝ} {h c z : ℝ} {k : ℕ} (p : Test h c k W q)
include p

lemma compare_slice (hz : 0 < z) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (d : ℕ) :
    (√z)^(k+1)*(∫ v in Ioo (0:ℝ) h, blend d W q z t v) ≤
    c*(∫ v in Ioo (0:ℝ) 1, blend d (fun x => x^k) (fun x => x^2) 1 t v) := by
  let a := 1-t^2
  have ha : 0 < a := by unfold a;nlinarith [ht.1,ht.2]
  have hw (v : ℝ) : blend d W q z t v =
      (t^d*(√a)^12)*(W v*K 12 (z/a*q v)) := by
    have hu := scaled_cap ha (z*q v)
    rw [show 1-a = t^2 by unfold a;ring,← div_mul_eq_mul_div] at hu
    rw [blend,hu]
    ring
  have hr (v : ℝ) : blend d (fun x => x^k) (fun x => x^2) 1 t v =
      t^d*(v^k*K 12 (t^2+v^2)) := by simp [blend]
  have he : √z = √a*√(z/a) := by rw [← sqrt_mul ha.le,mul_div_cancel₀ _ ha.ne']
  simp_rw [hw,hr]
  rw [integral_const_mul,integral_const_mul,slice k (sq_nonneg t),he,mul_pow]
  have hf := mul_le_mul_of_nonneg_left (p.six (div_pos hz ha))
    (mul_nonneg (pow_nonneg ht.1.le d) (pow_nonneg (sqrt_nonneg a) (k+13)))
  change (√a)^(k+1)*(√(z/a))^(k+1)*(t^d*(√a)^12*mass h W q 12 (z/a)) ≤
    c*(t^d*((√a)^(k+13)*moment k 12))
  convert hf using 1 <;> ring

theorem powers (hz : 0 < z) {m : ℕ} (hm : 12 ≤ m) :
    (√z)^(k+1)*mass h W q m z ≤ c*moment k m := by
  rcases hm.eq_or_lt with he|hl
  · rw [← he]; exact p.six hz
  obtain ⟨d,rfl⟩ : ∃ d : ℕ, m = d+13 := ⟨m-13,by omega⟩
  have hv := rectangle_int (h:=h) (blend_cont p.wc p.qc d z)
  have hc := rectangle_int (h:=1)
    (blend_cont (continuous_id'.pow k) (continuous_id'.pow 2) d 1)
  apply le_of_mul_le_mul_right _ (moment_pos d 12)
  rw [mul_assoc,mul_assoc c,← mixture p.wc p.qc p.qp hz d]
  have hq : ∀ v ∈ Icc (0:ℝ) 1, 0 ≤ v^2 := fun _ _ => sq_nonneg _
  have hs := mixture (continuous_id'.pow k) (continuous_id'.pow 2) hq zero_lt_one d
  simp only [mass,one_mul] at hs
  change _ = moment k (d+13)*moment d 12 at hs
  rw [← hs,← integral_const_mul,← integral_const_mul]
  exact setIntegral_mono_on (hv.integral_prod_left.const_mul _)
    (hc.integral_prod_left.const_mul _) measurableSet_Ioo (fun _ ht => p.compare_slice hz ht d)

end Caps.Test
end Zolotarev.Book
