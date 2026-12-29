import Conjectures.TriangleLogSaving.Hd04.Sites

/-!
An individual divisibility probe cannot see the medium prime r in a tag.
A smaller probe cannot see its row or column prime t either. This includes
the index 0, for which multiplication by a nonzero prime preserves vanishing.
-/

namespace HD04.Part

variable {Y d i r a b u v : ℕ} {D : Finset ℕ}

lemma strip_prime {m : ℕ} (hr : r.Prime) (hi : i < r) : i ∣ m*r ↔ i ∣ m := by
  by_cases hz : i = 0
  · simp [hz,hr.ne_zero]
  have hn : ¬ r ∣ i := fun hd => hi.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hd)
  have hc := (hr.coprime_iff_not_dvd.mpr hn).symm
  exact ⟨fun h => hc.dvd_of_dvd_mul_right h, fun h => dvd_mul_of_dvd_left h _⟩

lemma probe_bound {m : ℕ} (hy : 2 ≤ Y) (hi : i^m ≤ Y^a) (hlt : a < b*m) : i < Y^b := by
  by_contra! h
  have h' := Nat.pow_le_pow_left h m
  rw [← pow_mul] at h'
  exact (Nat.pow_lt_pow_right hy hlt).not_ge (h'.trans hi)

lemma probe_size (hy : 2 ≤ Y) (hi : i^16 ≤ Y^2001) : i < Y^400 :=
  probe_bound hy hi (by decide)

lemma tag_test (A : Part Y D a b u) (hi : i < Y^400) (k : ℕ) :
    i ∣ A.tag k ↔ i ∣ k*A.h*A.t := by
  rw [show A.tag k = k*A.h*A.t*A.r by unfold tag seed; ring]
  exact strip_prime A.pkt.rp (hi.trans A.pkt.rlo)

lemma tag_small (A : Part Y D a b u) (hd : 2*Y^125 ≤ d) (ht : Thin Y d D)
    (hi : i < Y^400) (hi' : i < Y^125) (k : ℕ) :
    i ∣ A.tag k ↔ i ∣ k*A.h := by
  obtain ⟨hl,_,hp⟩ := ht.shape _ A.ht
  exact (A.tag_test hi k).trans (strip_prime hp (by omega))

lemma tag_same (A : Part Y D a b u) (B : Part Y D a b v) (hi : i < Y^400)
    (hh : A.h = B.h) (ht : A.t = B.t) (k : ℕ) :
    i ∣ A.tag k ↔ i ∣ B.tag k := by
  rw [A.tag_test hi, B.tag_test hi, hh, ht]

lemma tag_agree (A : Part Y D a b u) (B : Part Y D a b v)
    (hd : 2*Y^125 ≤ d) (ht : Thin Y d D) (hi : i < Y^400)
    (hh : A.h = B.h) (hl : A.t = B.t ∨ i < Y^125) (k : ℕ) :
    i ∣ A.tag k ↔ i ∣ B.tag k := by
  rcases hl with hl | hl
  · exact A.tag_same B hi hh hl k
  · rw [A.tag_small hd ht hi hl, B.tag_small hd ht hi hl, hh]

end HD04.Part
