import Conjectures.LanglandsBridges.HighestRootCommonFibres.Gallery
import Conjectures.LanglandsBridges.HighestRootCommonFibres.Orientation
import Conjectures.LanglandsBridges.HighestRootCommonFibres.Lift

noncomputable section
open scoped Classical
namespace HRC
open EIC (I L Rt Op ip)
open ERL (F)

variable {k : Type} [Field k] [NeZero (2 : F k)] {n : ℕ}

private theorem whole (hn : n = 2 ∨ n = 3) (q : ℕ) (l : List I) (i : Fin n)
    (w : G k) (hw : good q w) :
    ∃ m : L, ip (lam i) m ≤ 0 ∧ ∃ u ∈ up k l,
      same (path q i w) (scale k m * u) ∧
      (oriented i l → ip (lam i) m = 0 → realized q i w (scale k m * u)) := by
  obtain ⟨m,hm,u,hu,c,hc,he,hr⟩ := gallery (retracts_field k) hn q i l w hw.2
  rw [hw.1,sub_self,zero_mul] at hm hr
  exact ⟨m, hm, u, hu, he.symm ▸ same_Kgrp hc _, hr⟩

-- For the chosen i, retract every tower in the same chamber. The endpoint
-- vector is unique in that chamber. Summing the bounds forces equality at i.
theorem common_one (hn : n = 2 ∨ n = 3) (q : ℕ) (w : Fin n → G k)
    (hw : ∀ i, good q (w i))
    (he : ∀ i j, same (path q i (w i)) (path q j (w j))) (i : Fin n) :
    ∃ h : T n k, flag q h ∧ (∀ p ∈ w i, p.2 = true) ∧
      ∀ s : ℕ, s ≤ q → same (path q i ((w i).take s)) (large q i (h.take s)) := by
  obtain ⟨l,hl⟩ := orient (lam i)
  obtain ⟨m,_,u,hu,hs,hr⟩ := whole hn q l i (w i) (hw i)
  have hh (j : Fin n) : ip (lam j) m ≤ 0 := by
    obtain ⟨m',hm',v,hv,hs',_⟩ := whole hn q l j (w j) (hw j)
    have e := same_up hu hv ((hs.symm.trans (he i j)).trans hs')
    rwa [e]
  obtain ⟨ht,h,hf,hp,_⟩ := hr hl (lam_balance hn m hh i)
  rw [(hw i).1] at hf hp
  exact ⟨h,hf,ht,hp⟩

def compare_flags (k : Type) [Field k] (n q : ℕ) : Prop :=
  ∀ (i j : Fin n) (h l : T n k), flag q h → flag q l →
    (same (large q i h) (large q j l) ↔ equal h l)

theorem towers (hn : n = 2 ∨ n = 3) (q : ℕ) (hcmp : compare_flags k n q)
    (w : Fin n → G k) (hw : ∀ i, good q (w i))
    (he : ∀ i j, same (path q i (w i)) (path q j (w j))) :
    ∃ h : Fin n → T n k,
      (∀ i, flag q (h i)) ∧ (∀ i j, equal (h i) (h j)) ∧
      (∀ i, ∀ p ∈ w i, p.2 = true) ∧
      ∀ (i : Fin n) (s : ℕ), s ≤ q →
        same (path q i ((w i).take s)) (large q i ((h i).take s)) := by
  choose h hf ht hp using common_one hn q w hw he
  have full (i : Fin n) : same (path q i (w i)) (large q i (h i)) := by
    have h1 := hp i q le_rfl
    rwa [List.take_of_length_le (hw i).1.le, List.take_of_length_le (hf i).1.le] at h1
  exact ⟨h,hf,fun i j => (hcmp i j _ _ (hf i) (hf j)).mp
    (((full i).symm.trans (he i j)).trans (full j)),ht,hp⟩

end HRC
