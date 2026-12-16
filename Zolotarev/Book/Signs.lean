module
public import Zolotarev.Book.Interpret
public import Zolotarev.Book.Test0
public import Zolotarev.Book.Test1
public import Zolotarev.Book.Test2
@[expose] public section

namespace Zolotarev.Book
open Set

theorem signs {b t : ℝ} (hb : b ∈ Icc (0:ℝ) (1/3)) (ht : t ∈ Icc (0:ℝ) 1) :
    0 ≤ (expressions b t).1 ∧ ∀ s : ℝ, 0 ≤ s →
      0 ≤ (expressions b t).2.1 + s*(expressions b t).2.2.1 + s^2*(expressions b t).2.2.2 := by
  have hh : 3*b ∈ Icc (0:ℝ) 1 := ⟨by linarith [hb.1],by linarith [hb.2]⟩
  rw [← interpret]
  exact ⟨Pascal.sound test0 hh ht, fun _ hs => Pascal.cone_sound test1 hh ht hs⟩

theorem elementary_signs {b t : ℝ} (hb : b ∈ Icc (0:ℝ) (1/3)) (ht : t ∈ Icc (0:ℝ) 1) :
    0 ≤ (elementary b t).1 ∧ 0 ≤ (elementary b t).2.1 ∧
    0 ≤ (elementary b t).2.2.1 ∧ 0 ≤ (elementary b t).2.2.2 := by
  have hh : 3*b ∈ Icc (0:ℝ) 1 := ⟨by linarith [hb.1],by linarith [hb.2]⟩
  have h := test2
  simp only [Bool.and_eq_true] at h
  rw [← interpret_checks]
  exact ⟨Pascal.sound h.1.1.1 hh ht,Pascal.sound h.1.1.2 hh ht,
    Pascal.sound h.1.2 hh ht,Pascal.sound h.2 hh ht⟩

end Zolotarev.Book
