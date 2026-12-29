import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Common
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Basic
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.EightRoot
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.EicSigns

noncomputable section
open scoped Classical
namespace ECO

variable {n : ℕ} {a : Fin n → Vec 8} (S : Type) [CommRing S]

private theorem e8_select (ha : Good 5 a) (u : Vec 8) (z : S) :
    (∑ l : Slot 8 n, xi a S l * (if root a l = u then z else 0)) =
      if ∃ q : Fin 8, u = e q then z else 0 := by
  by_cases h : ∃ q : Fin 8, u = e q
  · rw [ite_eq_left h]
    obtain ⟨q, hq⟩ := h
    obtain ⟨k, hk⟩ := simple_mem ha q
    let l₀ : Slot 8 n := .inr (true, k)
    have hl : root a l₀ = u := hk.trans hq.symm
    have hn : root a l₀ ≠ 0 := pos_ne ha k
    rw [Finset.sum_eq_single_of_mem l₀ (Finset.mem_univ _)]
    · simp [xi, hl, hq, ht_e]
    · intro l _ hne
      have hg : root a l ≠ u := fun he => hne (root_unique ha (he.trans hl.symm) hn)
      simp [hg]
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro l _
    by_cases he : root a l = u
    · have hn : ht (root a l) ≠ 1 := by
        intro hh
        obtain ⟨q, hq⟩ := (ht_one_iff ha).mp hh
        exact h ⟨q, he.symm.trans hq⟩
      simp [xi, hn]
    · simp [he]

theorem e8_tangent_cart (ha : Good 5 a) (i : Fin n) (q : Fin 8) :
    tangent a S 5 i (.inl q) = if ht (a i) = 1 then -(EIC.ip (a i) (e q) : S) else 0 := by
  have he : ht (a i) = 1 ↔ ∃ b : Fin 8, a i = e b :=
    ht_one_iff ha (j := .inr (true, i))
  simp only [tangent, gen, Matrix.of_apply, len_eight, Int.ediv_one, B_eight]
  simp only [e8_select S ha, he, EIC.ip]

private theorem e8_tangent_inr (ha : Good 5 a) (i : Fin n) (t : Bool × Fin n) :
    tangent a S 5 i (.inr t) =
      if ∃ q : Fin 8, root a (.inr t) + a i = e q then
        EIC.sign S (a i) (root a (.inr t)) else 0 := by
  by_cases he : root a (.inr t) = -a i
  · have hn : ¬ ∃ q : Fin 8, root a (.inr t) + a i = e q := by
      rintro ⟨q, hq⟩
      have hh := congrArg ht hq
      rw [he, neg_add_cancel, ht_zero, ht_e] at hh
      exact zero_ne_one hh
    rw [ite_eq_right hn]
    apply Finset.sum_eq_zero
    intro l _
    cases l <;> simp [gen, he, xi, root_cart, ht_zero]
  · simp only [tangent, gen_inr_eight S ha i _ t he]
    exact e8_select S ha _ _

theorem e8_tangent_neg (ha : Good 5 a) (i b : Fin n) :
    tangent a S 5 i (.inr (false, b)) =
      if ∃ q : Fin 8, a i - a b = e q then EIC.sign S (a i) (a b) else 0 := by
  rw [e8_tangent_inr S ha, root_neg, EIC.sign_neg_right, add_comm, ← sub_eq_add_neg]

theorem e8_tangent_pos (ha : Good 5 a) (i b : Fin n) :
    tangent a S 5 i (.inr (true, b)) = 0 := by
  rw [e8_tangent_inr S ha, root_pos]
  apply ite_eq_right
  rintro ⟨q, hq⟩
  have hi := ht_pos ha i
  have hb := ht_pos ha b
  have hh := congrArg ht hq
  rw [ht_add, ht_e] at hh
  omega

end ECO
