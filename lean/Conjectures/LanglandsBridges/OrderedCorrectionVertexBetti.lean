import Mathlib

section
namespace BettiDegree

/-- Add the successive quotient dimensions in the prescribed order. -/
theorem filtration (K : Type) [Field K] (N q : ℕ)
    (L : ℕ → Submodule K (Fin N → K)) (g : Fin q → ℕ)
    (h0 : L 0 = ⊥) (hq : L q = ⊤)
    (hs : ∀ i : Fin q, L i.val ≤ L (i.val + 1) ∧
      Module.finrank K (↥(L (i.val + 1)) ⧸
        ((L i.val).comap (L (i.val + 1)).subtype)) = g i) :
    N = ∑ i, g i := by
  let d := fun r => Module.finrank K (L r)
  have step (i : Fin q) : g i + d i.val = d (i.val + 1) := by
    obtain ⟨hi, hg⟩ := hs i
    have h := ((L i.val).comap (L (i.val + 1)).subtype).finrank_quotient_add_finrank
    rw [hg, (Submodule.comapSubtypeEquivOfLe hi).finrank_eq] at h
    exact h
  have aux (r : ℕ) (hr : r ≤ q) :
      ∑ k ∈ Finset.range r, (d (k+1) - d k) = d r := by
    induction r with
    | zero => unfold d; rw [h0, finrank_bot]; simp
    | succ r ih =>
      rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hr), Nat.add_sub_of_le]
      exact (step ⟨r, hr⟩) ▸ Nat.le_add_left _ _
  calc
    N = d q := by unfold d; rw [hq, finrank_top, Module.finrank_pi, Fintype.card_fin]
    _ = ∑ k ∈ Finset.range q, (d (k+1) - d k) := (aux q le_rfl).symm
    _ = ∑ i, g i := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ => by rw [← step i, Nat.add_sub_cancel]

/-- Group the graded pieces by the number of omitted vertices. -/
theorem degree (K : Type) [Field K] (m N : ℕ) (b : ℤ →₀ ℕ) (j : ℤ)
    (hf : ∃ (order : Fin (2 ^ m) ≃ Finset (Fin m))
          (L : ℕ → Submodule K (Fin N → K)),
          L 0 = ⊥ ∧ L (2 ^ m) = ⊤ ∧
          ∀ i : Fin (2 ^ m),
            let S := order i
            let k := ((m - S.card : ℕ) : ℤ)
            L i.val ≤ L (i.val + 1) ∧
            Module.finrank K (↥(L (i.val + 1)) ⧸
              ((L i.val).comap (L (i.val + 1)).subtype)) =
              248 ^ S.card * (b (j-k) + b (j-k-1))) :
    N = ∑ l ∈ Finset.range (m+1), Nat.choose m l * 248 ^ (m-l) *
      (b (j - (l : ℤ)) + b (j - (l : ℤ) - 1)) := by
  obtain ⟨order, L, h0, hq, hs⟩ := hf
  let f := fun s : ℕ => 248 ^ s * (b (j - ((m-s : ℕ) : ℤ)) + b (j - ((m-s : ℕ) : ℤ) - 1))
  calc
    N = ∑ i, f (order i).card := filtration K N (2^m) L _ h0 hq hs
    _ = ∑ S : Finset (Fin m), f S.card := order.sum_comp (fun S => f S.card)
    _ = ∑ s ∈ Finset.range (m+1), Nat.choose m s * f s := by
      simpa [nsmul_eq_mul] using
        (Finset.sum_powerset_apply_card f (x := (Finset.univ : Finset (Fin m))))
    _ = _ := by
      rw [← Finset.sum_range_reflect (fun s => Nat.choose m s * f s)]
      apply Finset.sum_congr rfl
      intro l hl
      have h : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      simp only [Nat.add_sub_cancel, Nat.choose_symm h, f, Nat.sub_sub_self h, mul_assoc]

end BettiDegree
end

section
namespace BettiTotal
open Finset

theorem total_eq (m : ℕ) (b d : ℤ →₀ ℕ)
    (h : ∀ j : ℤ, d j = ∑ l ∈ Finset.range (m+1),
      Nat.choose m l * 248 ^ (m-l) *
        (b (j - (l : ℤ)) + b (j - (l : ℤ) - 1))) :
    d.sum (fun _ n => n) = 2 * 249 ^ m * b.sum (fun _ n => n) := by
  let T := d.support ∪ (range (m+2)).biUnion (fun k => b.support.image (· + (k : ℤ)))
  have hshift (k : ℕ) (hk : k < m+2) :
      (∑ j ∈ T, b (j - (k : ℤ))) = b.sum (fun _ n => n) := by
    have hs : b.support.image (· + (k : ℤ)) ⊆ T := fun _ hj =>
      mem_union_right _ (mem_biUnion.mpr ⟨k,mem_range.mpr hk,hj⟩)
    rw [← sum_subset hs]
    · rw [sum_image (fun _ _ _ _ he => add_right_cancel he)]
      simp [Finsupp.sum]
    · intro j _ hj
      by_contra hne
      exact hj (mem_image.mpr ⟨_, Finsupp.mem_support_iff.mpr hne, sub_add_cancel j _⟩)
  have hsum : (∑ l ∈ range (m+1), Nat.choose m l * 248 ^ (m-l)) = 249 ^ m := by
    simpa only [one_pow, one_mul, Nat.cast_id, mul_comm, Nat.reduceAdd] using
      (add_pow (1 : ℕ) 248 m).symm
  rw [d.sum_of_support_subset (s := T) (fun _ hj => mem_union_left _ hj) _ (fun _ _ => rfl)]
  simp_rw [h]
  rw [sum_comm]
  calc
    _ = ∑ l ∈ range (m+1), Nat.choose m l * 248 ^ (m-l) *
        (b.sum (fun _ n => n) + b.sum (fun _ n => n)) := by
      refine sum_congr rfl fun l hl => ?_
      have hl' := mem_range.mp hl
      rw [← mul_sum, sum_add_distrib, hshift l (by omega)]
      simp_rw [sub_sub, ← Nat.cast_succ, hshift (l+1) (by omega)]
    _ = _ := by rw [← sum_mul, hsum]; ring

end BettiTotal
end

section
namespace BettiRatio
open Filter
theorem total_zero (b : ℤ →₀ ℕ) : b.sum (fun _ n => n) = 0 ↔ b = 0 := by
  constructor
  · intro h
    ext i
    by_cases hi : i ∈ b.support
    · exact Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Nat.zero_le (b j)) |>.mp h i hi
    · simpa using Finsupp.notMem_support_iff.mp hi
  · rintro rfl
    simp

theorem tendsto_iff (u : ℕ → ℕ) (B : ℕ) :
    Tendsto (fun i => (↑(2 * 249 ^ (u i) * B : ℕ) : ℝ) / (249 : ℝ) ^ (u i))
      atTop (nhds 0) ↔ B = 0 := by
  have eq : (fun i => (↑(2 * 249 ^ (u i) * B : ℕ) : ℝ) / (249 : ℝ) ^ (u i)) =
      fun _ : ℕ => 2 * (B:ℝ) := by
    funext i
    push_cast
    field_simp
  rw [eq]
  constructor
  · intro h
    have hz : (2:ℝ) * B = 0 := tendsto_nhds_unique tendsto_const_nhds h
    simpa using hz
  · rintro rfl
    simp
end BettiRatio
end

section
namespace BettiLimit

lemma vanish (B : ℕ) (C ρ : ℝ) (hc : 0 ≤ C) (hr : 0 ≤ ρ) (hlt : ρ < 249)
    (h : ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ (↑(2 * 249 ^ m * B : ℕ) : ℝ) ≤ C * ρ ^ m) :
    B = 0 := by
  by_contra hb
  have hbpos : 0 < (2 : ℝ) * B :=
    mul_pos (by norm_num) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb))
  have hq : ρ / 249 < 1 := (div_lt_one (by norm_num : (0 : ℝ) < 249)).mpr hlt
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg hr (by norm_num : (0 : ℝ) ≤ 249)) hq).const_mul |C|
  rw [abs_of_nonneg hc, mul_zero] at ht
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (ht.eventually (gt_mem_nhds hbpos))
  obtain ⟨m, hm, hmle⟩ := h N
  have hmgt : C * (ρ / 249) ^ m < 2 * B := hN m hm
  rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 249) _),
    mul_right_comm (2 : ℝ)] at hmgt
  push_cast at hmle
  exact hmgt.not_ge hmle

end BettiLimit
end

theorem Conjectures.LanglandsBridges.OrderedCorrectionVertexBetti : (by
  classical
  exact
    ∀ (K : Type) [Field K] [CharZero K]
      (b : ℤ →₀ ℕ) (X : ℕ → Type) (d : ∀ m, X m → (ℤ →₀ ℕ)),
      (∀ (m : ℕ) (x : X m) (j : ℤ),
        ∃ (order : Fin (2 ^ m) ≃ Finset (Fin m))
          (L : ℕ → Submodule K (Fin (d m x j) → K)),
          L 0 = ⊥ ∧ L (2 ^ m) = ⊤ ∧
          ∀ i : Fin (2 ^ m),
            let S := order i
            let k := ((m - S.card : ℕ) : ℤ)
            L i.val ≤ L (i.val + 1) ∧
            Module.finrank K (↥(L (i.val + 1)) ⧸
              ((L i.val).comap (L (i.val + 1)).subtype)) =
              248 ^ S.card * (b (j-k) + b (j-k-1))) →
      let total := fun a : ℤ →₀ ℕ => a.sum (fun _ n => n)
      (∀ (m : ℕ) (x : X m),
        (∀ j : ℤ, d m x j = ∑ l ∈ Finset.range (m+1),
          Nat.choose m l * 248 ^ (m-l) *
            (b (j - (l : ℤ)) + b (j - (l : ℤ) - 1))) ∧
        total (d m x) = 2 * 249 ^ m * total b) ∧
      (∀ u : ℕ → ℕ, ∀ x : ∀ i, X (u i),
        (Filter.Tendsto u Filter.atTop Filter.atTop →
          (Filter.Tendsto
            (fun i : ℕ => (total (d (u i) (x i)) : ℝ) / (249 : ℝ) ^ (u i))
              Filter.atTop (nhds 0) ↔ b = 0))) ∧
      (∀ (C ρ : ℝ), (0 ≤ C → 0 ≤ ρ → ρ < 249 →
        (∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ ∃ x : X m,
          (total (d m x) : ℝ) ≤ C * ρ ^ m) → b = 0))) := by
  intro K _ _ b X d hf total
  have hd (m : ℕ) (x : X m) (j : ℤ) := BettiDegree.degree K m (d m x j) b j (hf m x j)
  have ht (m : ℕ) (x : X m) : total (d m x) = 2 * 249 ^ m * total b :=
    BettiTotal.total_eq m b (d m x) (hd m x)
  refine ⟨fun m x => ⟨hd m x, ht m x⟩, ?_, ?_⟩
  · intro u x _
    simp_rw [ht]
    exact (BettiRatio.tendsto_iff u (total b)).trans (BettiRatio.total_zero b)
  · intro C ρ hc hr hlt h
    apply (BettiRatio.total_zero b).mp
    apply BettiLimit.vanish (total b) C ρ hc hr hlt
    intro N
    obtain ⟨m,hm,x,hx⟩ := h N
    exact ⟨m,hm,by rwa [← ht m x]⟩
