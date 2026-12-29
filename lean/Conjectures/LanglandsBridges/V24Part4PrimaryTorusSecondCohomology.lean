import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.AddCircle.Defs

private theorem pt_raise {A : Type} [AddCommGroup A] (r n m : ℕ) (x : A)
    (hnm : n ≤ m) (hx : r^n • x = 0) : r^m • x = 0 := by
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hnm
  rw [ht, Nat.add_comm n t, pow_add, mul_smul, hx, smul_zero]

private theorem pt_bound {T A : Type} [TopologicalSpace T] [CompactSpace T]
    [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    (r a : ℕ) (htor : ∀ x : A, ∃ n : ℕ, r^n • x = 0)
    (f : T → A) (hf : Continuous f) : ∃ n : ℕ, ∀ x, r^(a+n) • f x = 0 := by
  classical
  let N : A → ℕ := fun y => Classical.choose (htor y)
  have hN (y : A) : r^(N y) • y = 0 := Classical.choose_spec (htor y)
  have hfin := (isCompact_range hf).finite_of_discrete
  refine ⟨hfin.toFinset.sup N, ?_⟩
  intro x
  have hx : f x ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨x, rfl⟩
  have hm : N (f x) ≤ hfin.toFinset.sup N := Finset.le_sup (f := N) hx
  exact pt_raise r (N (f x)) _ (f x) (by omega) (hN (f x))
set_option maxHeartbeats 1200000 in

theorem Conjectures.LanglandsBridges.V24Part4PrimaryTorusSecondCohomology : (by
  classical
  exact
    ∀ (r : ℕ) [Fact r.Prime] (Γ A : Type)
      [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ]
      [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
      (act : Γ → A → A) (a : ℕ),
      let ok := fun z : Γ → Γ → A =>
        Continuous (Function.uncurry z) ∧
        ∀ g h k, act g (z h k) + z g (h*k) = z (g*h) k + z g h
      let killed := fun (n : ℕ) (x : A) => r^(a+n) • x = 0
      let stage := fun (n : ℕ) (z : Γ → Γ → A) => ∀ g h, killed n (z g h)
      let lifts := fun (n : ℕ) (z : Γ → Γ → A) =>
        ∃ b : Γ → A, Continuous b ∧ (∀ g, killed n (b g)) ∧
          ∀ g h, z g h = act g (b h) - b (g*h) + b g
      (∀ x : A, ∃ n : ℕ, r^n • x = 0) →
      ∀ (P S Y : ℕ → Type) [∀ n, AddCommGroup (P n)]
        [∀ n, AddCommGroup (S n)] [∀ n, AddCommGroup (Y n)]
        (C D B : Type) [AddCommGroup C]
        [AddCommGroup D] [AddCommGroup B]
        [Finite C] [Finite D] [Finite B]
        (drop : ∀ n, P (n+a) →+ P n)
        (ds : ∀ n, S (n+a) →+ S n) (dy : ∀ n, Y (n+a) →+ Y n)
        (forget : ∀ n, P n →+ S n) (res : ∀ n, S n →+ Y n)
        (pic : ∀ n, P n →+ C)
        (inf : ∀ n, D →+ S n) (bd : ∀ n, B →+ P n)
        (pair : ∀ n, (Γ → Γ → A) → P n →+ (AddCircle (1 : ℚ))),
        (∀ x : C, r^a • x = 0) → (∀ x : D, r^a • x = 0) →
        (∀ x : B, r^a • x = 0) →
        (∀ n x, forget n (drop n x) = ds n (forget (n+a) x)) →
        (∀ n x, res n (ds n x) = dy n (res (n+a) x)) →
        (∀ n x, pic n (drop n x) = r^a • pic (n+a) x) →
        (∀ n x, pic n x = 0 → res n (forget n x) = 0) →
        (∀ n x, res n x = 0 → ∃ u, x = inf n u) →
        (∀ n x, forget n x = 0 → ∃ u, x = bd n u) →
        (∀ n u, ds n (inf (n+a) u) = inf n (r^a • u)) →
        (∀ n u, drop n (bd (n+a) u) = bd n (r^a • u)) →
        (∀ z, ok z → ∀ n, stage n z →
          ((∀ x, pair n z x = 0) → lifts n z) ∧
          ∀ x, pair (n+a) z x = pair n z (drop n x)) →
        (∀ n x, drop n (drop (n+a) (drop (n+a+a) x)) = 0) ∧
        (∀ n z, ok z → stage n z → lifts (n+a+a+a) z) ∧
        ∀ z, ok z → ∃ n, lifts n z) := by
  intro r _ Γ A _ _ _ _ _ _ act a ok killed stage lifts htor
  intro P S Y _ _ _ C D B _ _ _ _ _ _ drop ds dy forget res pic inf bd pair
  intro hC hD hB hforget _ hpic hres hinf hbd hds hdrop hpair
  have hzero (n : ℕ) (x : P (n+a+a+a)) :
      drop n (drop (n+a) (drop (n+a+a) x)) = 0 := by
    have hp : pic (n+a+a) (drop (n+a+a) x) = 0 := by
      rw [hpic, hC]
    obtain ⟨u, hu⟩ := hinf (n+a+a) _ (hres (n+a+a) _ hp)
    have hf : forget (n+a) (drop (n+a) (drop (n+a+a) x)) = 0 := by
      rw [hforget, hu, hds, hD, map_zero]
    obtain ⟨b, hb⟩ := hbd (n+a) _ hf
    rw [hb, hdrop, hB, map_zero]
  have hnext (n : ℕ) (z : Γ → Γ → A) (hn : stage n z) : stage (n+a) z := by
    intro g h
    exact pt_raise r (a+n) (a+(n+a)) (z g h) (by omega) (hn g h)
  have hlift (n : ℕ) (z : Γ → Γ → A) (hz : ok z) (hn : stage n z) :
      lifts (n+a+a+a) z := by
    have h1 := hnext n z hn
    have h2 := hnext (n+a) z h1
    have h3 := hnext (n+a+a) z h2
    apply (hpair z hz (n+a+a+a) h3).1
    intro x
    rw [(hpair z hz (n+a+a) h2).2 x, (hpair z hz (n+a) h1).2,
      (hpair z hz n hn).2, hzero, map_zero]
  refine ⟨hzero, hlift, ?_⟩
  intro z hz
  obtain ⟨n, hn⟩ := pt_bound r a htor (Function.uncurry z) hz.1
  exact ⟨n+a+a+a, hlift n z hz (fun g h => hn (g, h))⟩
