import Conjectures.TriangleLogSaving.Ec03.QBase

open Finset ArithmeticFunction Filter
noncomputable section
namespace EC03.Q

variable {S : Parts}

private theorem sign_insert {p : ℕ} (hs : Pr S) (hp : p.Prime) (hn : p ∉ S) :
    moebius (num (insert p S)) = -moebius (num S) := by
  have hc : p.Coprime (num S) := by
    refine hp.coprime_iff_not_dvd.mpr fun h => hn ?_
    rw [← hs.factors]
    exact hp.mem_primeFactors h hs.pos.ne'
  rw [num_insert hn, isMultiplicative_moebius.map_mul_of_coprime hc,
    moebius_apply_prime hp, neg_one_mul]

private theorem sign_choices (σ : ℤ) (hσ : σ = 1 ∨ σ = -1)
    (hp : Pr S) (hn : S.Nonempty) :
    2^S.card ≤ 2 * (S.powerset.filter fun A => moebius (num A) = σ).card := by
  obtain ⟨p,hp'⟩ := hn
  let F := S.powerset.filter fun A => moebius (num A) = σ
  have hsub : (S.erase p).powerset ⊆ F.image (fun A => A.erase p) := by
    intro A hA
    have ha := mem_powerset.mp hA
    have hna : p ∉ A := fun h => notMem_erase _ _ (ha h)
    have hAS := ha.trans (erase_subset p S)
    by_cases he : moebius (num A) = σ
    · exact mem_image.mpr ⟨A,mem_filter.mpr ⟨mem_powerset.mpr hAS,he⟩,
        erase_eq_of_notMem hna⟩
    · refine mem_image.mpr ⟨insert p A,mem_filter.mpr ⟨mem_powerset.mpr
        (insert_subset hp' hAS),?_⟩,erase_insert hna⟩
      rw [sign_insert (hp.sub hAS) (hp p hp') hna]
      have hs : moebius (num A) ^ 2 = σ ^ 2 := by
        rw [moebius_sq_eq_one_of_squarefree (hp.sub hAS).sqfree]
        rcases hσ with rfl | rfl <;> norm_num
      exact neg_eq_iff_eq_neg.mpr ((sq_eq_sq_iff_eq_or_eq_neg.mp hs).resolve_left he)
  have hc := (card_le_card hsub).trans card_image_le
  rw [card_powerset,card_erase_of_mem hp'] at hc
  have hs : 0 < S.card := card_pos.mpr ⟨p,hp'⟩
  calc
    2^S.card = 2 * 2^(S.card-1) := by rw [← pow_succ',Nat.sub_add_cancel hs]
    _ ≤ 2 * F.card := Nat.mul_le_mul_left _ hc

theorem sign_count (R : ℕ) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1)
    (hp : Pr S) (hn : S.Nonempty) :
    (2:ℝ)^S.card ≤ 2 * (((marked R σ S).card:ℝ) + (bad R S).card) := by
  have hs : (S.powerset.filter fun A => moebius (num A) = σ) ⊆
      marked R σ S ∪ bad R S := by
    intro A hA
    obtain ⟨ha,he⟩ := mem_filter.mp hA
    by_cases hb : A ∈ bad R S
    · exact mem_union.mpr (.inr hb)
    exact mem_union.mpr (.inl (mem_marked.mpr ⟨⟨mem_powerset.mp ha,hb⟩,he⟩))
  have h := (sign_choices σ hσ hp hn).trans
    (Nat.mul_le_mul_left _ ((card_le_card hs).trans (card_union_le _ _)))
  exact_mod_cast h

end EC03.Q
