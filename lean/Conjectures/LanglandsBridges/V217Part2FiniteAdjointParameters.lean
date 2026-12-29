import Mathlib

set_option maxHeartbeats 3500000 in
theorem Conjectures.LanglandsBridges.V217Part2FiniteAdjointParameters : (by
  classical
  exact
    ∀ (E : Type) [Field E] [CharZero E]
      (P X K Γ D : Type) [Finite K] [AddCommGroup D] [Module E D] [FiniteDimensional E D]
      (label : X → P) (orb : X → Set X) (comp : K → Set X)
      (dim : Set X → ℕ)
      (tangent adj : X → Submodule E D) (conj : X → Γ → Module.End E D)
      (pr : X → Module.End E D),
      let fixed := fun x => ⨅ γ : Γ, LinearMap.ker (conj x γ - 1)
      Function.Surjective label →
      (∀ x y, y ∈ orb x → label y = label x) →
      (∀ x, ∃ i, orb x ⊆ comp i) →
      (∀ x, Module.finrank E ↥(adj x ⊔ fixed x) ≤ dim (orb x)) →
      (∀ x i, orb x ⊆ comp i →
        dim (orb x) ≤ dim (comp i) ∧ dim (comp i) ≤ Module.finrank E ↥(tangent x)) →
      (∀ i x y, orb x ⊆ comp i → orb y ⊆ comp i →
        dim (orb x) = dim (comp i) → dim (orb y) = dim (comp i) →
        (orb x ∩ orb y).Nonempty) →
      (∀ x v, v ∈ tangent x → ∀ γ, conj x γ v - v ∈ adj x) →
      (∀ x v, pr x v ∈ adj x) →
      (∀ x v, v ∈ adj x → pr x v = v) →
      (∀ x γ v, pr x (conj x γ v) = conj x γ (pr x v)) →
      ∀ (I : Type) [Fintype I] (n : P → I → ℕ) (triv : I → Prop)
        (U : P → Type) [∀ p, Group (U p)] (C Par : P → Type)
        (V : I → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module E (V i)]
        (act : ∀ p i, U p → Module.End E (V i))
        (stable : ∀ i, Submodule E (V i) → Prop),
        let mu := fun p i => ⨅ u : U p, LinearMap.ker (act p i u - 1)
        (∀ i, ¬ triv i) →
        (∀ i W, stable i W → W = ⊥ ∨ W = ⊤) →
        (∀ p i, 0 < n p i → stable i (mu p i) ∧ mu p i ≠ ⊥) →
        (∀ p u, (∀ i, 0 < n p i → act p i u = 1) → u = 1) →
        (∀ p, (∀ i, 0 < n p i → ¬ triv i) → Finite (C p)) →
        (∀ p, Par p → ∃ i, 0 < n p i ∧ triv i) →
        (∀ x, tangent x ≤ adj x ⊔ fixed x) ∧
        Finite P ∧
        (∀ p, Subsingleton (U p) ∧ Finite (C p) ∧
          (∀ i, 0 < n p i → ¬ triv i) ∧ IsEmpty (Par p))) := by
  classical
  intro E _ _ P X K Γ D _ _ _ _ label orb comp dim tangent adj conj pr fixed
    hl ho hco hlo hdim meet htan hpr hfix heq I _ n triv U _ C Par V _ _ act stable
    mu hn hs hmu hu hc hpar
  have le (x : X) : tangent x ≤ adj x ⊔ fixed x := by
    intro v hv
    refine Submodule.mem_sup.mpr ⟨pr x v, hpr _ _, v - pr x v, ?_, by abel⟩
    refine (Submodule.mem_iInf (fun γ => LinearMap.ker (conj x γ - 1))).mpr fun γ => LinearMap.mem_ker.mpr ?_
    have he := hfix x _ (htan x v hv γ)
    rw [map_sub, heq] at he
    rw [LinearMap.sub_apply, Module.End.one_apply, map_sub]
    rw [show conj x γ (pr x v) = conj x γ v - v + pr x v from
      (sub_eq_iff_eq_add.mp he)]
    abel
  have same (x : X) (i : K) (hxi : orb x ⊆ comp i) : dim (orb x) = dim (comp i) :=
    (hdim x i hxi).1.antisymm
      (((hdim x i hxi).2.trans (Submodule.finrank_mono (le x))).trans (hlo x))
  refine ⟨le, ?_, ?_⟩
  · choose rep hr using hl
    choose pick hp using hco
    apply Finite.of_injective (fun p => pick (rep p))
    intro p q h
    change pick (rep p) = pick (rep q) at h
    have hq := hp (rep q)
    rw [← h] at hq
    have hz := hp (rep p)
    obtain ⟨z, hz1, hz2⟩ := meet _ _ _ hz hq (same _ _ hz) (same _ _ hq)
    exact (hr p).symm.trans (((ho _ z hz1).symm.trans (ho _ z hz2)).trans (hr q))
  · intro p
    refine ⟨?_, hc p (fun i _ => hn i), fun i _ => hn i, ⟨fun z => ?_⟩⟩
    · have one (u : U p) : u = 1 := by
        apply hu p u
        intro i hi
        obtain ⟨hm, hne⟩ := hmu p i hi
        have ht := (hs i _ hm).resolve_left hne
        apply LinearMap.ext
        intro v
        have hv : v ∈ mu p i := by rw [ht]; trivial
        exact sub_eq_zero.mp (LinearMap.mem_ker.mp ((Submodule.mem_iInf (fun u => LinearMap.ker (act p i u - 1))).mp hv u))
      exact ⟨fun u v => (one u).trans (one v).symm⟩
    · obtain ⟨i, _, ht⟩ := hpar p z
      exact hn i ht
