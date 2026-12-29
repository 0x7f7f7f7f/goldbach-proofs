import Mathlib

namespace TriSeat

theorem component : (by
  classical
  exact
    ∀ (k G H : Type) [Field k] [CharZero k] [IsAlgClosed k]
      [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
      (D Q M : Subgroup G) (K : Subgroup H) (g : G) (β : G →* H)
      (j : (Fin 3 → kˣ) →* G) (σ : G → Equiv.Perm (Fin 3)),
      let Z := D ⊓ Subgroup.centralizer (M : Set G)
      let Y := Z.map β
      let C := K ⊓ Subgroup.centralizer ((M.map β) : Set H)
      let A := K ⊓ Subgroup.centralizer ((Q.map β) : Set H)
      M ≤ Q → g ∈ Q →
      (∀ x, (g*x*g⁻¹ ∈ M ↔ x ∈ M)) →
      (∀ x, (g*x*g⁻¹ ∈ D ↔ x ∈ D)) →
      D.map β ≤ K → Continuous β →
      (∀ x : H, IsClosed {y : H | Commute x y}) →
      (∀ x : H, Continuous (fun y : H => x*y)) →
      ((Q.map β) : Set H) ⊆ closure (↑(Subgroup.closure
        (((M.map β) : Set H) ∪ {β g})) : Set H) →
      (A : Set H).Finite →
      Function.Injective j → j.range = D ⊓ β.ker →
      IsPreconnected (Set.range fun t : kˣ => j (fun _ => t)) →
      (∀ m ∈ M, ∀ v, m * j v * m⁻¹ = j (v ∘ σ m)) →
      (∀ i l : Fin 3, ∃ m ∈ M, σ m i = l) →
      ∀ (Z₀ : Subgroup G) (Y₀ C₀ : Subgroup H),
        (Z₀ : Set G) = connectedComponentIn (Z : Set G) 1 →
        (Y₀ : Set H) = connectedComponentIn (Y : Set H) 1 →
        (C₀ : Set H) = connectedComponentIn (C : Set H) 1 →
        IsClosed (↑(Z₀.map β) : Set H) →
        (∃ F : Finset G, ∀ z ∈ Z, ∃ x ∈ F, x ∈ Z ∧ x⁻¹*z ∈ Z₀) →
        ∀ (T S R : Type) [CommGroup T] [Fintype S]
          (a : T →* H) (f : T →* kˣ)
          (δ : S → kˣ → T) (e : Equiv.Perm S) (root : R → Set H)
          (n : ℕ) (ρ : G →* Matrix (Fin n) (Fin n) k),
          Function.Injective a → a.range ≤ C →
          (∀ s x, f (δ s x) = x^2 ∧ β g * a (δ s x) * (β g)⁻¹ = a (δ (e s) x)) →
          (∀ _r : R, Nonempty S) →
          C₀ ≤ Subgroup.closure ((a.range : Set H) ∪ ⋃ r, root r) →
          Function.Injective ρ →
          (∀ x ∈ D, (β x ∈ a.range →
            ∀ i l, (i ≠ l → ρ x i l = 0))) →
          Z₀.map β = Y₀) := by
  classical
  intro k G H _ _ _ _ _ _ _ D Q M K g β j σ Z Y C A
    _ _ _ _ _ hc _ hleft _ _ _ _ _ _ _
    Z₀ Y₀ C₀ hz hy _ hclosed hfin
    T S R _ _ a f δ e root n ρ _ _ _ _ _ _ _
  apply le_antisymm
  · change β '' (Z₀ : Set G) ⊆ (Y₀ : Set H)
    rw [hz, hy]
    have h := hc.continuousOn.image_connectedComponentIn_subset
      (show (1 : G) ∈ (Z : Set G) from Z.one_mem)
    rw [map_one] at h
    exact h
  · obtain ⟨F, hF⟩ := hfin
    let B := Z₀.map β
    let J := F.filter (fun x => β x ∉ B)
    let V := ⋃ x ∈ J, {y : H | (β x)⁻¹ * y ∈ B}
    have hv : IsClosed V := by
      apply isClosed_biUnion_finset
      intro x _
      exact hclosed.preimage (hleft ((β x)⁻¹))
    have hconn : IsPreconnected (Y₀ : Set H) := by
      rw [hy]
      exact isPreconnected_connectedComponentIn
    have hcover : (Y₀ : Set H) ⊆ (B : Set H) ∪ V := by
      intro y hy₀
      rw [hy] at hy₀
      have hY := connectedComponentIn_subset (Y : Set H) 1 hy₀
      obtain ⟨z, hz', rfl⟩ := hY
      obtain ⟨x, hx, _, hzx⟩ := hF z hz'
      have hm : (β x)⁻¹ * β z ∈ B := by
        exact ⟨x⁻¹*z, hzx, by rw [map_mul, map_inv]⟩
      by_cases hb : β x ∈ B
      · exact Or.inl ((B.mul_mem_cancel_left (B.inv_mem hb)).mp hm)
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨x, Finset.mem_filter.mpr ⟨hx,hb⟩, hm⟩)
    intro y hy₀
    by_contra hnot
    have hyv : y ∈ V := (hcover hy₀).resolve_left hnot
    obtain ⟨z, _, hzB, hzV⟩ := isPreconnected_closed_iff.mp hconn B V hclosed hv hcover
      ⟨1, Y₀.one_mem, B.one_mem⟩ ⟨y, hy₀, hyv⟩
    obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.mp hzV
    exact (Finset.mem_filter.mp hx).2 (B.inv_mem_iff.mp
      ((B.mul_mem_cancel_right hzB).mp hzx))

end TriSeat

namespace TriSeat

theorem empty : (by
  classical
  exact
    ∀ (k G H : Type) [Field k] [CharZero k] [IsAlgClosed k]
      [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
      (D Q M : Subgroup G) (K : Subgroup H) (g : G) (β : G →* H)
      (j : (Fin 3 → kˣ) →* G) (σ : G → Equiv.Perm (Fin 3)),
      let Z := D ⊓ Subgroup.centralizer (M : Set G)
      let Y := Z.map β
      let C := K ⊓ Subgroup.centralizer ((M.map β) : Set H)
      let A := K ⊓ Subgroup.centralizer ((Q.map β) : Set H)
      M ≤ Q → g ∈ Q →
      (∀ x, (g*x*g⁻¹ ∈ M ↔ x ∈ M)) →
      (∀ x, (g*x*g⁻¹ ∈ D ↔ x ∈ D)) →
      D.map β ≤ K → Continuous β →
      (∀ x : H, IsClosed {y : H | Commute x y}) →
      (∀ x : H, Continuous (fun y : H => x*y)) →
      ((Q.map β) : Set H) ⊆ closure (↑(Subgroup.closure
        (((M.map β) : Set H) ∪ {β g})) : Set H) →
      (A : Set H).Finite →
      Function.Injective j → j.range = D ⊓ β.ker →
      IsPreconnected (Set.range fun t : kˣ => j (fun _ => t)) →
      (∀ m ∈ M, ∀ v, m * j v * m⁻¹ = j (v ∘ σ m)) →
      (∀ i l : Fin 3, ∃ m ∈ M, σ m i = l) →
      ∀ (Z₀ : Subgroup G) (Y₀ C₀ : Subgroup H),
        (Z₀ : Set G) = connectedComponentIn (Z : Set G) 1 →
        (Y₀ : Set H) = connectedComponentIn (Y : Set H) 1 →
        (C₀ : Set H) = connectedComponentIn (C : Set H) 1 →
        IsClosed (↑(Z₀.map β) : Set H) →
        (∃ F : Finset G, ∀ z ∈ Z, ∃ x ∈ F, x ∈ Z ∧ x⁻¹*z ∈ Z₀) →
        ∀ (T S R : Type) [CommGroup T] [Fintype S]
          (a : T →* H) (f : T →* kˣ)
          (δ : S → kˣ → T) (e : Equiv.Perm S) (root : R → Set H)
          (n : ℕ) (ρ : G →* Matrix (Fin n) (Fin n) k),
          Function.Injective a → a.range ≤ C →
          (∀ s x, f (δ s x) = x^2 ∧ β g * a (δ s x) * (β g)⁻¹ = a (δ (e s) x)) →
          (∀ _r : R, Nonempty S) →
          C₀ ≤ Subgroup.closure ((a.range : Set H) ∪ ⋃ r, root r) →
          Function.Injective ρ →
          (∀ x ∈ D, (β x ∈ a.range →
            ∀ i l, (i ≠ l → ρ x i l = 0))) →
          IsEmpty S) := by
  classical
  intro k G H _ _ _ _ _ _ _ D Q M K g β j σ Z Y C A _ _ _ _ _ _ hclosed _ hQ hfin
    _ _ _ _ _ Z₀ Y₀ C₀ _ _ _ _ _ T S R _ _ a f δ e root n ρ ha hC hδ _ _ _ _
  constructor
  intro s
  have hs : 0 < Fintype.card S := Fintype.card_pos_iff.mpr ⟨s⟩
  have hfinite := (hfin.preimage ha.injOn).image (fun t => (f t : k))
  apply Set.infinite_univ (α := k)
  apply (hfinite.insert 0).subset
  intro y _
  by_cases hy : y = 0
  · exact Set.mem_insert_iff.mpr (.inl hy)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq y (by positivity : 0 < 2 * Fintype.card S)
  have hz0 : z ≠ 0 := by
    intro h
    apply hy
    rw [← hz, h, zero_pow (by positivity : 2 * Fintype.card S ≠ 0)]
  let x := Units.mk0 z hz0
  let t := ∏ i : S, δ i x
  have hc (L : Finset S) :
      β g * a (∏ i ∈ L, δ i x) * (β g)⁻¹ = a (∏ i ∈ L, δ (e i) x) := by
    induction L using Finset.induction_on with
    | empty => simp
    | @insert i L hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi, map_mul, map_mul,
        ← (hδ i x).2, ← ih]
      group
  have hg : Commute (β g) (a t) := by
    have h := hc Finset.univ
    rw [Equiv.prod_comp e (fun i => δ i x)] at h
    exact mul_inv_eq_iff_eq_mul.mp h
  have htC : a t ∈ C := hC ⟨t, rfl⟩
  have hcM : Subgroup.closure (((M.map β) : Set H) ∪ {β g}) ≤
      Subgroup.centralizer ({a t} : Set H) := by
    apply (Subgroup.closure_le _).mpr
    rintro y (hy | hy)
    · exact Subgroup.mem_centralizer_singleton_iff.mpr (htC.2 y hy)
    · rw [Set.mem_singleton_iff] at hy
      exact hy.symm ▸ Subgroup.mem_centralizer_singleton_iff.mpr hg
  have hcomm : (Q.map β : Set H) ⊆ {y : H | Commute (a t) y} := by
    apply hQ.trans
    apply closure_minimal _ (hclosed _)
    intro y hy
    exact (Subgroup.mem_centralizer_singleton_iff.mp (hcM hy)).symm
  refine Set.mem_insert_iff.mpr (.inr ⟨t, ?_, ?_⟩)
  · exact show a t ∈ A from ⟨htC.1, fun y hy => (hcomm hy).symm.eq⟩
  · have hft : f t = x ^ (2 * Fintype.card S) := by
      unfold t
      rw [map_prod]
      simp only [(hδ _ x).1, Finset.prod_const, Finset.card_univ, pow_mul]
    change (f t : k) = y
    rw [hft, Units.val_pow_eq_pow_val]
    exact hz

end TriSeat

namespace TriSeat

theorem ker : (by
  classical
  exact
    ∀ (k G H : Type) [Field k] [CharZero k] [IsAlgClosed k]
      [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
      (D Q M : Subgroup G) (K : Subgroup H) (g : G) (β : G →* H)
      (j : (Fin 3 → kˣ) →* G) (σ : G → Equiv.Perm (Fin 3)),
      let Z := D ⊓ Subgroup.centralizer (M : Set G)
      let Y := Z.map β
      let C := K ⊓ Subgroup.centralizer ((M.map β) : Set H)
      let A := K ⊓ Subgroup.centralizer ((Q.map β) : Set H)
      M ≤ Q → g ∈ Q →
      (∀ x, (g*x*g⁻¹ ∈ M ↔ x ∈ M)) →
      (∀ x, (g*x*g⁻¹ ∈ D ↔ x ∈ D)) →
      D.map β ≤ K → Continuous β →
      (∀ x : H, IsClosed {y : H | Commute x y}) →
      (∀ x : H, Continuous (fun y : H => x*y)) →
      ((Q.map β) : Set H) ⊆ closure (↑(Subgroup.closure
        (((M.map β) : Set H) ∪ {β g})) : Set H) →
      (A : Set H).Finite →
      Function.Injective j → j.range = D ⊓ β.ker →
      IsPreconnected (Set.range fun t : kˣ => j (fun _ => t)) →
      (∀ m ∈ M, ∀ v, m * j v * m⁻¹ = j (v ∘ σ m)) →
      (∀ i l : Fin 3, ∃ m ∈ M, σ m i = l) →
      ∀ (Z₀ : Subgroup G) (Y₀ C₀ : Subgroup H),
        (Z₀ : Set G) = connectedComponentIn (Z : Set G) 1 →
        (Y₀ : Set H) = connectedComponentIn (Y : Set H) 1 →
        (C₀ : Set H) = connectedComponentIn (C : Set H) 1 →
        IsClosed (↑(Z₀.map β) : Set H) →
        (∃ F : Finset G, ∀ z ∈ Z, ∃ x ∈ F, x ∈ Z ∧ x⁻¹*z ∈ Z₀) →
        ∀ (T S R : Type) [CommGroup T] [Fintype S]
          (a : T →* H) (f : T →* kˣ)
          (δ : S → kˣ → T) (e : Equiv.Perm S) (root : R → Set H)
          (n : ℕ) (ρ : G →* Matrix (Fin n) (Fin n) k),
          Function.Injective a → a.range ≤ C →
          (∀ s x, f (δ s x) = x^2 ∧ β g * a (δ s x) * (β g)⁻¹ = a (δ (e s) x)) →
          (∀ _r : R, Nonempty S) →
          C₀ ≤ Subgroup.closure ((a.range : Set H) ∪ ⋃ r, root r) →
          Function.Injective ρ →
          (∀ x ∈ D, (β x ∈ a.range →
            ∀ i l, (i ≠ l → ρ x i l = 0))) →
          (↑(Z ⊓ β.ker) : Set G) = Set.range (fun t : kˣ => j (fun _ => t)) ∧
          (∀ x, (g*x*g⁻¹ ∈ Z ↔ x ∈ Z)) ∧
          (M = Q → (Y : Set H).Finite ∧ ∀ x ∈ Z, g*x*g⁻¹ = x)) := by
  classical
  intro k G H _ _ _ _ _ _ _ D Q M K g β j σ Z Y C A
    _ hg hM hD hDK _ _ _ _ hA hj hjR _ hperm htrans
    Z₀ Y₀ C₀ _ _ _ _ _ T S R _ _ a f δ e root n ρ _ _ _ _ _ _ _
  refine ⟨?_, ?_, ?_⟩
  · ext x
    constructor
    · intro hx
      have hJ : x ∈ j.range := by
        rw [hjR]
        exact ⟨hx.1.1, hx.2⟩
      obtain ⟨v, rfl⟩ := hJ
      have hinv (m : G) (hm : m ∈ M) : v ∘ σ m = v := by
        apply hj
        rw [← hperm m hm]
        exact mul_inv_eq_iff_eq_mul.mpr (Subgroup.mem_centralizer_iff.mp hx.1.2 m hm)
      refine ⟨v 0, congrArg j ?_⟩
      funext i
      obtain ⟨m, hm, hmi⟩ := htrans i 0
      simpa [Function.comp_apply, hmi] using congrFun (hinv m hm) i
    · rintro ⟨t, rfl⟩
      have hJ : j (fun _ => t) ∈ D ⊓ β.ker := by
        rw [← hjR]
        exact ⟨_, rfl⟩
      refine ⟨⟨hJ.1, Subgroup.mem_centralizer_iff.mpr ?_⟩, hJ.2⟩
      intro m hm
      exact mul_inv_eq_iff_eq_mul.mp (hperm m hm (fun _ => t))
  · intro x
    let c := MulAut.conj g
    have hcomm (y : G) : c y * c x = c x * c y ↔ y * x = x * y := by
      rw [← map_mul, ← map_mul, c.injective.eq_iff]
    constructor
    · intro hx
      refine ⟨(hD x).mp hx.1, Subgroup.mem_centralizer_iff.mpr ?_⟩
      intro y hy
      exact (hcomm y).mp (Subgroup.mem_centralizer_iff.mp hx.2 (c y) ((hM y).mpr hy))
    · intro hx
      refine ⟨(hD x).mpr hx.1, Subgroup.mem_centralizer_iff.mpr ?_⟩
      intro y hy
      obtain ⟨z, rfl⟩ := c.surjective y
      exact (hcomm z).mpr (Subgroup.mem_centralizer_iff.mp hx.2 z ((hM z).mp hy))
  · intro hMQ
    constructor
    · apply hA.subset
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨hDK ⟨x, hx.1, rfl⟩, Subgroup.mem_centralizer_iff.mpr ?_⟩
      rintro _ ⟨m, hm, rfl⟩
      rw [← map_mul, ← map_mul]
      exact congrArg β (Subgroup.mem_centralizer_iff.mp hx.2 m (hMQ.symm ▸ hm))
    · intro x hx
      exact mul_inv_eq_iff_eq_mul.mpr
        (Subgroup.mem_centralizer_iff.mp hx.2 g (hMQ.symm ▸ hg))

end TriSeat

theorem Conjectures.LanglandsBridges.TrialityCentralizerComponentTransport : (by
  classical
  exact
    ∀ (k G H : Type) [Field k] [CharZero k] [IsAlgClosed k]
      [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
      (D Q M : Subgroup G) (K : Subgroup H) (g : G) (β : G →* H)
      (j : (Fin 3 → kˣ) →* G) (σ : G → Equiv.Perm (Fin 3)),
      let Z := D ⊓ Subgroup.centralizer (M : Set G)
      let Y := Z.map β
      let C := K ⊓ Subgroup.centralizer ((M.map β) : Set H)
      let A := K ⊓ Subgroup.centralizer ((Q.map β) : Set H)
      M ≤ Q → g ∈ Q →
      (∀ x, (g*x*g⁻¹ ∈ M ↔ x ∈ M)) →
      (∀ x, (g*x*g⁻¹ ∈ D ↔ x ∈ D)) →
      D.map β ≤ K → Continuous β →
      (∀ x : H, IsClosed {y : H | Commute x y}) →
      (∀ x : H, Continuous (fun y : H => x*y)) →
      ((Q.map β) : Set H) ⊆ closure (↑(Subgroup.closure
        (((M.map β) : Set H) ∪ {β g})) : Set H) →
      (A : Set H).Finite →
      Function.Injective j → j.range = D ⊓ β.ker →
      IsPreconnected (Set.range fun t : kˣ => j (fun _ => t)) →
      (∀ m ∈ M, ∀ v, m * j v * m⁻¹ = j (v ∘ σ m)) →
      (∀ i l : Fin 3, ∃ m ∈ M, σ m i = l) →
      ∀ (Z₀ : Subgroup G) (Y₀ C₀ : Subgroup H),
        (Z₀ : Set G) = connectedComponentIn (Z : Set G) 1 →
        (Y₀ : Set H) = connectedComponentIn (Y : Set H) 1 →
        (C₀ : Set H) = connectedComponentIn (C : Set H) 1 →
        IsClosed (↑(Z₀.map β) : Set H) →
        (∃ F : Finset G, ∀ z ∈ Z, ∃ x ∈ F, x ∈ Z ∧ x⁻¹*z ∈ Z₀) →
        ∀ (T S R : Type) [CommGroup T] [Fintype S]
          (a : T →* H) (f : T →* kˣ)
          (δ : S → kˣ → T) (e : Equiv.Perm S) (root : R → Set H)
          (n : ℕ) (ρ : G →* Matrix (Fin n) (Fin n) k),
          Function.Injective a → a.range ≤ C →
          (∀ s x, f (δ s x) = x^2 ∧ β g * a (δ s x) * (β g)⁻¹ = a (δ (e s) x)) →
          (∀ _r : R, Nonempty S) →
          C₀ ≤ Subgroup.closure ((a.range : Set H) ∪ ⋃ r, root r) →
          Function.Injective ρ →
          (∀ x ∈ D, (β x ∈ a.range →
            ∀ i l, (i ≠ l → ρ x i l = 0))) →
          IsEmpty S ∧ C₀ ≤ a.range ∧
          (∀ x ∈ Z₀, ∀ i l, (i ≠ l → ρ x i l = 0)) ∧
          (∀ x ∈ Z₀, ∀ y ∈ Z₀, Commute x y) ∧
          (↑(Z ⊓ β.ker) : Set G) = Set.range (fun t : kˣ => j (fun _ => t)) ∧
          Z₀.map β = Y₀ ∧
          (∀ x ∈ Z, ∀ y ∈ Z, (x⁻¹*y ∈ Z₀ ↔ (β x)⁻¹*β y ∈ Y₀)) ∧
          (∀ x, (g*x*g⁻¹ ∈ Z ↔ x ∈ Z)) ∧
          (M = Q → (Y : Set H).Finite ∧ ∀ x ∈ Z, g*x*g⁻¹ = x)) := by
  classical
  intro k G H _ _ _ _ _ _ _ D Q M K g β j σ Z Y C A hMQ hg hgm hgd hdk hc hcl hleft
    hclosure hfin hj hjr hpre hjm hsig Z₀ Y₀ C₀ hz hy hC hclosed hcover T S R _ _ a f δ e
    root n ρ ha har hδ hr hcspan hρ hdiag
  have empty : IsEmpty S := TriSeat.empty k G H D Q M K g β j σ hMQ hg hgm hgd hdk hc hcl hleft hclosure hfin hj hjr hpre hjm hsig
      Z₀ Y₀ C₀ hz hy hC hclosed hcover T S R a f δ e root n ρ ha har hδ hr hcspan hρ hdiag
  have hcomp : Z₀.map β = Y₀ := TriSeat.component k G H D Q M K g β j σ hMQ hg hgm hgd hdk hc hcl hleft hclosure hfin hj hjr hpre hjm hsig
      Z₀ Y₀ C₀ hz hy hC hclosed hcover T S R a f δ e root n ρ ha har hδ hr hcspan hρ hdiag
  obtain ⟨hker,hnorm,hend⟩ := TriSeat.ker k G H D Q M K g β j σ hMQ hg hgm hgd hdk hc hcl hleft hclosure hfin hj hjr hpre hjm hsig
      Z₀ Y₀ C₀ hz hy hC hclosed hcover T S R a f δ e root n ρ ha har hδ hr hcspan hρ hdiag
  have hac : C₀ ≤ a.range := by
    apply hcspan.trans
    rw [Subgroup.closure_le]
    rintro x (h | h)
    · exact h
    · obtain ⟨r,_⟩ := Set.mem_iUnion.mp h
      exact (empty.false (hr r).some).elim
  have hyc : Y ≤ C := by
    rintro _ ⟨z,hz',rfl⟩
    refine ⟨hdk ⟨z,hz'.1,rfl⟩, Subgroup.mem_centralizer_iff.mpr ?_⟩
    rintro _ ⟨m,hm,rfl⟩
    rw [← map_mul,← map_mul,Subgroup.mem_centralizer_iff.mp hz'.2 m hm]
  have hyc' : Y₀ ≤ C₀ := by
    change (Y₀ : Set H) ⊆ (C₀ : Set H)
    rw [hy,hC]
    exact connectedComponentIn_mono 1 hyc
  have hzz : Z₀ ≤ Z := by
    change (Z₀ : Set G) ⊆ (Z : Set G)
    rw [hz]
    exact connectedComponentIn_subset _ _
  have hzdiag (x : G) (hx : x ∈ Z₀) : ∀ i l, i ≠ l → ρ x i l = 0 := by
    apply hdiag _ (hzz hx).1
    apply hac
    apply hyc'
    rw [← hcomp]
    exact ⟨x,hx,rfl⟩
  have he (x : G) (hx : x ∈ Z₀) :
      ρ x = Matrix.diagonal (fun i => ρ x i i) := by
    ext i l
    by_cases hh : i = l
    · subst l
      rw [Matrix.diagonal_apply_eq]
    · rw [Matrix.diagonal_apply_ne _ hh, hzdiag x hx i l hh]
  have hkz : Z ⊓ β.ker ≤ Z₀ := by
    change (↑(Z ⊓ β.ker) : Set G) ⊆ (Z₀ : Set G)
    rw [hz]
    have hp : IsPreconnected (↑(Z ⊓ β.ker) : Set G) := by rw [hker]; exact hpre
    exact hp.subset_connectedComponentIn (Subgroup.one_mem _) (fun _ h => h.1)
  refine ⟨empty,hac,hzdiag,?_,hker,hcomp,?_,hnorm,hend⟩
  · intro x hx y hy'
    apply hρ
    rw [map_mul,map_mul,he x hx,he y hy']
    exact Matrix.commute_diagonal _ _
  · intro x hx y hy'
    rw [← hcomp,← map_inv,← map_mul]
    constructor
    · exact fun h => ⟨_,h,rfl⟩
    · rintro ⟨z,hZ,heq⟩
      have hk : z⁻¹ * (x⁻¹ * y) ∈ Z ⊓ β.ker := by
        refine ⟨Z.mul_mem (Z.inv_mem (hzz hZ)) (Z.mul_mem (Z.inv_mem hx) hy'), ?_⟩
        change β (z⁻¹ * (x⁻¹ * y)) = 1
        rw [map_mul,map_inv,heq,inv_mul_cancel]
      simpa using Z₀.mul_mem hZ (hkz hk)
