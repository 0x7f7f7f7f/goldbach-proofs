import Mathlib

theorem Conjectures.LanglandsBridges.TrialityPrincipalNilpotentLifting : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 3]
      (n l d g h₀ h₁ : ℕ) (a b c t : ℤ),
      let χ := fun (r z j : ℤ) => z + r * (j*t + 1 - g)
      let L := 2*(g : ℤ) - 2 - t
      0 < d →
      2*a = (d : ℤ)*L → 2*b = 3*(d : ℤ)*L → 2*c = 28*(d : ℤ)*L →
      (h₀ : ℤ) - h₁ =
        χ (28*d) c 1 - χ d a 2 - χ (2*d) (b-a-l) 4 - χ d a 6 →
      let S := Fin n → k
      let H₀ := Fin h₀ → k
      let H₁ := Fin h₁ → k
      ∀ (D C V₀ W U M Z P Q : Type)
        [AddCommGroup D] [Module k D] [AddCommGroup C] [Module k C]
        [AddCommGroup V₀] [Module k V₀] [AddCommGroup W] [Module k W]
        [AddCommGroup U] [Module k U] [AddCommGroup M] [Module k M]
        [AddCommGroup Z] [Module k Z] [AddCommGroup P] [Module k P]
        [AddCommGroup Q] [Module k Q] (sat : Submodule k C),
        let V := D × C × D × V₀
        let N := D × (C ⧸ sat) × D
        ∀ (J : V →ₗ[k] N) (K : W →ₗ[k] Z)
          (Δ : V →ₗ[k] W) (δ : N →ₗ[k] Z)
          (α : U →ₗ[k] M) (A : S →ₗ[k] M)
          (f : U →ₗ[k] V) (F : M →ₗ[k] W)
          (p : V →ₗ[k] P) (q : W →ₗ[k] Q) (s : P →ₗ[k] Q)
          (j : H₀ →ₗ[k] V) (π : W →ₗ[k] H₁)
          (T : S × V →ₗ[k] N × W),
          (∀ x y z, J (x,y,z,0) = (x, sat.mkQ y, z)) →
          (∀ v, K (Δ v) = δ (J v)) →
          (∀ u, J (f u) = 0 ∧ F (α u) = Δ (f u)) →
          (∀ m, K (F m) = 0) →
          (∀ m, ∃ x u, m = A x + α u) →
          Function.Surjective s →
          (∀ y, ∃ v, J v = 0 ∧ p v = y) →
          (∀ v, (J v = 0 → q (Δ v) = s (p v))) →
          (∀ w, (K w = 0 → (q w = 0 ↔ ∃ m, F m = w))) →
          Function.Injective j →
          (∀ v, (v ∈ LinearMap.range j ↔ J v = 0 ∧ Δ v = 0)) →
          (∀ y, ∃ w, K w = 0 ∧ π w = y) →
          (∀ w, (K w = 0 → (π w = 0 ↔ ∃ v, J v = 0 ∧ Δ v = w))) →
          (∀ x v, T (x,v) = (J v, F (A x) + Δ v)) →
          (∀ z w, ((z,w) ∈ LinearMap.range T ↔ K w = δ z)) ∧
          Function.Surjective ((π.comp F).comp A) ∧
          (∃ e : ↥(LinearMap.ker T) ≃ₗ[k] (Fin (n+l) → k),
            ∀ z w, (K w = δ z →
              ∃ base : S × V, T base = (z,w) ∧
                ∀ y : S × V, (T y = (z,w) ↔
                  ∃! u : (Fin (n+l) → k), y = base + (e.symm u).val))) ∧
          Module.finrank k ↥(LinearMap.ker T) = n+l) := by
  intro k _ _ _ n l d g h₀ h₁ a b c t χ L hd ha hb hc hχ S H₀ H₁ D C V₀ W U M Z P Q
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sat V N J K Δ δ α A f F p q s j π T
    hJ hKΔ hf hKF hM hs hp hqΔ hqK hj hrj hπs hπk hT
  have hl : (h₀ : ℤ) - h₁ = l := by
    simp only [χ, L] at hχ ha hb hc
    have h2 : 2 * ((h₀ : ℤ) - h₁ - l) = 0 := by
      linear_combination 2 * hχ + hc - hb - ha
    omega
  have key : ∀ w, K w = 0 → ∃ x v, J v = 0 ∧ w = F (A x) + Δ v := by
    intro w hw
    obtain ⟨pe, hpe⟩ := hs (q w)
    obtain ⟨v, hv, hpv⟩ := hp pe
    have h1 : q (w - Δ v) = 0 := by
      rw [map_sub, hqΔ v hv, hpv, hpe, sub_self]
    have h2 : K (w - Δ v) = 0 := by
      rw [map_sub, hKΔ, hv, map_zero, hw, sub_zero]
    obtain ⟨m, hm⟩ := (hqK _ h2).1 h1
    obtain ⟨x, u, rfl⟩ := hM m
    refine ⟨x, f u + v, ?_, ?_⟩
    · rw [map_add, (hf u).1, hv, add_zero]
    · rw [map_add] at hm
      rw [map_add, ← (hf u).2, ← add_assoc, hm, sub_add_cancel]
  have hsurj : Function.Surjective ((π.comp F).comp A) := by
    intro y
    obtain ⟨w, hw, rfl⟩ := hπs y
    obtain ⟨x, v, hv, rfl⟩ := key w hw
    refine ⟨x, ?_⟩
    have hΔ : π (Δ v) = 0 := (hπk (Δ v) (by rw [hKΔ, hv, map_zero])).2 ⟨v, hv, rfl⟩
    simp only [LinearMap.comp_apply, map_add, hΔ, add_zero]
  have hJs : ∀ z : N, ∃ v, J v = z := by
    intro z
    obtain ⟨y', hy'⟩ := Submodule.mkQ_surjective sat z.2.1
    refine ⟨(z.1, y', z.2.2, 0), ?_⟩
    rw [hJ, hy']
  have hrange : ∀ z w, ((z, w) ∈ LinearMap.range T ↔ K w = δ z) := by
    intro z w
    rw [LinearMap.mem_range]
    constructor
    · rintro ⟨⟨x, v⟩, hxv⟩
      rw [hT] at hxv
      have h1 : J v = z := congrArg Prod.fst hxv
      have h2 : F (A x) + Δ v = w := congrArg Prod.snd hxv
      rw [← h1, ← h2, map_add, hKF, hKΔ, zero_add]
    · intro hw
      obtain ⟨v₀, hv₀⟩ := hJs z
      have h0 : K (w - Δ v₀) = 0 := by rw [map_sub, hKΔ, hv₀, hw, sub_self]
      obtain ⟨x, v, hv, hxv⟩ := key _ h0
      refine ⟨(x, v₀ + v), ?_⟩
      rw [hT]
      refine Prod.ext ?_ ?_
      · show J (v₀ + v) = z
        rw [map_add, hv, add_zero, hv₀]
      · show F (A x) + Δ (v₀ + v) = w
        rw [sub_eq_iff_eq_add] at hxv
        rw [map_add, hxv]
        abel
  have hKer_mem : ∀ x v, (x, v) ∈ LinearMap.ker T ↔ J v = 0 ∧ F (A x) + Δ v = 0 := by
    intro x v
    rw [LinearMap.mem_ker, hT, Prod.mk_eq_zero]
  let ψ : LinearMap.ker T →ₗ[k] S := (LinearMap.fst k S V).comp (LinearMap.ker T).subtype
  have hψ_range : LinearMap.range ψ = LinearMap.ker ((π.comp F).comp A) := by
    ext x
    constructor
    · intro hx
      obtain ⟨⟨⟨x', v⟩, hxv⟩, rfl⟩ := LinearMap.mem_range.1 hx
      rw [hKer_mem] at hxv
      rw [LinearMap.mem_ker]
      show π (F (A x')) = 0
      have h1 : F (A x') = -Δ v := eq_neg_of_add_eq_zero_left hxv.2
      rw [h1, map_neg, neg_eq_zero]
      exact (hπk (Δ v) (by rw [hKΔ, hxv.1, map_zero])).2 ⟨v, hxv.1, rfl⟩
    · intro hx
      rw [LinearMap.mem_ker] at hx
      obtain ⟨v, hv, hΔv⟩ := (hπk (F (A x)) (hKF _)).1 hx
      have hmem : (x, -v) ∈ LinearMap.ker T := by
        rw [hKer_mem]
        exact ⟨by rw [map_neg, hv, neg_zero], by rw [map_neg, hΔv, add_neg_cancel]⟩
      exact LinearMap.mem_range.2 ⟨⟨(x, -v), hmem⟩, rfl⟩
  have hj0 : ∀ h, (0, j h) ∈ LinearMap.ker T := by
    intro h
    have h3 := (hrj (j h)).1 ⟨h, rfl⟩
    rw [hKer_mem, map_zero, map_zero, zero_add]
    exact h3
  let j₁ : H₀ →ₗ[k] LinearMap.ker T :=
    LinearMap.codRestrict (LinearMap.ker T) ((LinearMap.inr k S V).comp j) (fun h => hj0 h)
  have hj₁ : Function.Injective j₁ := by
    intro h h' hh
    apply hj
    exact congrArg (fun y : LinearMap.ker T => (y : S × V).2) hh
  have hψ_ker : LinearMap.ker ψ = LinearMap.range j₁ := by
    ext y
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hx
      obtain ⟨⟨x, v⟩, hxv⟩ := y
      change x = 0 at hx
      subst hx
      have h4 := (hKer_mem 0 v).1 hxv
      rw [map_zero, map_zero, zero_add] at h4
      obtain ⟨h, hh⟩ := (hrj v).2 h4
      subst hh
      exact ⟨h, rfl⟩
    · rintro ⟨h, rfl⟩
      rfl
  have hrn := LinearMap.rank_range_add_rank_ker ψ
  rw [hψ_range, hψ_ker, (LinearEquiv.ofInjective j₁ hj₁).rank_eq.symm] at hrn
  have eH₀ : Module.rank k H₀ = h₀ := rank_fin_fun h₀
  have eH₁ : Module.finrank k H₁ = h₁ := Module.finrank_fin_fun k
  have eS : Module.finrank k S = n := Module.finrank_fin_fun k
  have hfr := LinearMap.finrank_range_add_finrank_ker ((π.comp F).comp A)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, eH₁, eS] at hfr
  have hsum : Module.finrank k (LinearMap.ker ((π.comp F).comp A)) + h₀ = n + l := by
    omega
  have hrankT : Module.rank k (LinearMap.ker T) = ((n + l : ℕ) : Cardinal) := by
    rw [← hrn, ← hsum, Nat.cast_add, Module.finrank_eq_rank, eH₀]
  have hfinT : Module.finrank k (LinearMap.ker T) = n + l :=
    Module.finrank_eq_of_rank_eq hrankT
  have hrankT' : Module.rank k (LinearMap.ker T) = Module.rank k (Fin (n+l) → k) := by
    rw [hrankT, rank_fin_fun]
  obtain ⟨e⟩ : Nonempty (LinearMap.ker T ≃ₗ[k] (Fin (n+l) → k)) :=
    ⟨LinearEquiv.ofRankEq _ _ hrankT'⟩
  refine ⟨hrange, hsurj, ⟨e, ?_⟩, hfinT⟩
  intro z w hzw
  obtain ⟨base, hbase⟩ := LinearMap.mem_range.1 ((hrange z w).2 hzw)
  refine ⟨base, hbase, ?_⟩
  intro y
  constructor
  · intro hy
    have hmem : y - base ∈ LinearMap.ker T := by
      rw [LinearMap.mem_ker, map_sub, hy, hbase, sub_self]
    refine ⟨e ⟨y - base, hmem⟩, ?_, ?_⟩
    · show y = base + ((e.symm (e ⟨y - base, hmem⟩) : LinearMap.ker T) : S × V)
      rw [LinearEquiv.symm_apply_apply]
      show y = base + (y - base)
      abel
    · intro u hu
      have hu' : y = base + ((e.symm u : LinearMap.ker T) : S × V) := hu
      have h5 : ((e.symm u : LinearMap.ker T) : S × V) = y - base := by
        rw [hu']
        abel
      apply e.symm.injective
      rw [LinearEquiv.symm_apply_apply]
      exact Subtype.ext h5
  · rintro ⟨u, hu, -⟩
    have hu' : y = base + ((e.symm u : LinearMap.ker T) : S × V) := hu
    rw [hu', map_add, hbase, LinearMap.map_coe_ker, add_zero]
