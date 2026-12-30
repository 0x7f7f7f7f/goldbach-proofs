import Mathlib

set_option maxHeartbeats 1600000 in
theorem Conjectures.LanglandsBridges.DanusMergerMonomialCone : (by
  classical
  exact
    ∀ (I J K : Type) [Finite K] (σ : I → ℤ) (π : J → ℤ) (r : K → ℤ) (h : ℤ),
      (((∀ i, 0 ≤ σ i) ∧ (∀ j, 0 ≤ π j ∧ 0 ≤ π j + h) ∧
        (∀ k, 0 ≤ 2*r k + h ∧ 0 ≤ r k + 2*h) ∧ (∀ i k, 0 ≤ σ i + r k)) ↔
       (∃ a b c : ℕ, h = (a : ℤ) - b + 2*c ∧
         (∀ i, (c : ℤ) ≤ σ i) ∧ (∀ j, (b : ℤ) ≤ π j) ∧
         (∀ k, 2*(b : ℤ) - c ≤ r k)))) := by
  classical
  intro I J K _ σ π r h
  constructor
  · rintro ⟨hs,hp,hr,ht⟩
    by_cases hn : ∃ t, r t < 0
    · letI := Fintype.ofFinite K
      obtain ⟨t,ht'⟩ := hn
      obtain ⟨u,hu,hmin⟩ := Finset.exists_min_image Finset.univ r ⟨t,Finset.mem_univ t⟩
      have hm := hmin t (Finset.mem_univ t)
      have hh := hr u
      refine ⟨(h + 2*r u).toNat, 0, (-r u).toNat, by omega, ?_, ?_, ?_⟩
      · intro i; have := ht i u; omega
      · intro j; have := hp j; omega
      · intro k; have := hmin k (Finset.mem_univ k); omega
    · push Not at hn
      refine ⟨h.toNat, (-h).toNat, 0, by omega, ?_, ?_, ?_⟩
      · intro i; have := hs i; omega
      · intro j; have := hp j; omega
      · intro k; have := hn k; have := hr k; omega
  · rintro ⟨a,b,c,rfl,hs,hp,hr⟩
    refine ⟨?_,?_,?_,?_⟩
    · intro i; have := hs i; omega
    · intro j; have := hp j; constructor <;> omega
    · intro k; have := hr k; constructor <;> omega
    · intro i k; have := hs i; have := hr k; omega
