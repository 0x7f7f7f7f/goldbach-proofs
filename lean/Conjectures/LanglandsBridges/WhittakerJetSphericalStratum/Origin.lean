import Conjectures.LanglandsBridges.WhittakerJetSphericalStratum.Paths

noncomputable section
open scoped Classical
namespace WJS.Data
variable (D : Data) {k : Type} [Field k]

lemma extremal_entry {z : D.I → k} {i : D.I} (hi : D.Extremal z i)
    (a b : List D.I) (ha : i ∉ a) (hb : i ∉ b) (u v : D.J)
    (h : D.word z a (.inr (true,i)) u * D.x (true,i) (z i) u v *
      D.word z b v (.inr (false,i)) ≠ 0) :
    u = .inr (true,i) ∧ v = .inr (false,i) := by
  obtain ⟨p,hp,ep,ep'⟩ := D.word_path z a _ _ (left_ne_zero_of_mul (left_ne_zero_of_mul h))
  obtain ⟨q,hq,eq,eq'⟩ := D.word_path z b _ _ (right_ne_zero_of_mul h)
  have hm : D.word z [i] u v ≠ 0 := by
    rw [word_cons,word_nil,mul_one]
    exact right_ne_zero_of_mul (left_ne_zero_of_mul h)
  obtain ⟨r,hr,er,_⟩ := D.word_path z [i] _ _ hm
  have hh : ∀ t ∈ p ++ r ++ q, z t ≠ 0 := by
    intro t ht
    simp only [List.mem_append] at ht
    rcases ht with (h|h)|h
    · exact (hp t h).2
    · exact (hr t h).2
    · exact (hq t h).2
  have hs : ((p ++ r ++ q).map D.a).sum = D.a i + D.a i := by
    rw [root_pos,er,eq,root_neg] at ep
    simp only [List.map_append,List.sum_append]
    calc
      _ = D.a i + (-D.a i + (q.map D.a).sum + (r.map D.a).sum + (p.map D.a).sum) := by abel
      _ = _ := by rw [← ep]
  have he := D.extremal_path hi _ hh hs
  constructor
  · symm
    apply ep'
    cases p with
    | nil => rfl
    | cons t p => exact False.elim (ha ((he t (by simp)) ▸ (hp t List.mem_cons_self).1))
  · apply eq'
    cases q with
    | nil => rfl
    | cons t q => exact False.elim (hb ((he t (by simp)) ▸ (hq t List.mem_cons_self).1))

lemma extremal_coeff {z : D.I → k} {i : D.I} (hi : D.Extremal z i) :
    D.word z (List.finRange D.n) (.inr (true,i)) (.inr (false,i)) = -(z i)^2 := by
  obtain ⟨a,b,he⟩ := List.append_of_mem (show i ∈ List.finRange D.n by simp)
  have hn := List.nodup_finRange D.n
  rw [he] at hn
  have ha : i ∉ a := fun h => hn.disjoint h List.mem_cons_self
  have hb : i ∉ b := (List.nodup_cons.mp (List.nodup_append'.mp hn).2.1).1
  have hw : D.word z (List.finRange D.n) =
      D.word z a * D.x (true,i) (z i) * D.word z b := by
    rw [he]
    simp only [word,List.map_append,List.prod_append,List.map_cons,List.prod_cons,mul_assoc]
  rw [hw,Matrix.mul_apply]
  simp only [Matrix.mul_apply,Finset.sum_mul]
  rw [Finset.sum_eq_single (.inr (false,i))]
  · rw [Finset.sum_eq_single (.inr (true,i))]
    · rw [word_diag,word_diag,one_mul,mul_one]
      have he' : D.root (.inr (false,i)) = -D.root (.inr (true,i)) := rfl
      have hc : (D.E (true,i) ^ 3) (.inr (true,i)) (.inr (false,i)) = 0 :=
        D.E_opp_cube (true,i) _
      rw [x_3,E_opp_sq _ _ _ he',hc]
      simp [br,show (-2:ℤ) / 2 = -1 by decide]
    · intro u _ hu
      by_contra h
      exact hu (D.extremal_entry hi a b ha hb _ _ h).1
    · simp
  · intro v _ hv
    refine Finset.sum_eq_zero fun u _ => ?_
    by_contra h
    exact hv (D.extremal_entry hi a b ha hb _ _ h).2
  · simp

lemma origin_of_split (l : D.H → ℤ) (hl : ∀ i, 0 ≤ D.deg l (D.e i))
    (f : D.J → k) (hf : ∀ j, f j ≠ 0 ↔ D.ht (D.root j) = 1)
    (z : D.I → k) (hz : ∀ i, ¬0 < D.deg l (D.a i) → z i = 0)
    (h : ∀ i, 0 < D.deg l (D.a i) →
      Matrix.vecMul f (D.word z (List.finRange D.n)) (.inr (false,i)) = 0)
    {R : Type} [CommRing R] [IsDomain R] [CharZero R] (φ : R →+* k)
    (hs : D.Split φ (D.word z (List.finRange D.n))) : z = 0 := by
  by_contra hn
  obtain ⟨i,hi⟩ := D.find_extremal z hn
  have hp : 0 < D.deg l (D.a i) := by by_contra h'; exact hi.1 (hz i h')
  have hall : ∀ j, D.deg l (D.root j) < 0 →
      Matrix.vecMul f (D.word z (List.finRange D.n)) j = 0 := by
    rintro (q|⟨b,j⟩) hj
    · simp at hj
    cases b
    · exact h j (by simpa using hj)
    · exact False.elim ((D.deg_pos l hl (D.rt_a j) (D.ht_a j)).not_gt hj)
  have he := hs.flag φ l hl f hf hall (.inr (true,i)) (.inr (false,i))
    (D.ht_a i) (by simpa using hp)
  rw [D.extremal_coeff hi] at he
  exact (neg_ne_zero.mpr (pow_ne_zero 2 hi.1)) he

end WJS.Data
