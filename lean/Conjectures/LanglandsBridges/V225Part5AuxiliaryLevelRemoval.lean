import Mathlib

theorem auxCompactRestrictionLift : (by
  classical
  exact
    ∀ (𝕜 : Type) [Field 𝕜] [CharZero 𝕜] (K V W : Type) [Group K] [TopologicalSpace K] [CompactSpace K]
      [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W]
      (ρ : Representation 𝕜 K V)
      (R : V →ₗ[𝕜] W) (L : Submodule 𝕜 V) (v : V),
      v ∈ L → (∀ k x, x ∈ L → ρ k x ∈ L) →
      IsLocallyConstant (fun k => ρ k v) →
      (∀ k, R (ρ k v) = R v) →
      ∃ u ∈ L, R u = R v ∧ (∀ k, ρ k u = u) ∧
        u ∈ Submodule.span 𝕜 (Set.range (fun k => ρ k v))) := by
  intro 𝕜 _ _ K V W _ _ _ _ _ _ _ ρ R L v hv hL hlc hR
  classical
  have hfin := hlc.range_finite
  let O := hfin.toFinset
  have hO : ∀ x, x ∈ O ↔ ∃ k, ρ k v = x := fun x => hfin.mem_toFinset
  have hmul : ∀ (g h : K) (x : V), ρ (g * h) x = ρ g (ρ h x) := by
    intro g h x; rw [map_mul]; rfl
  have hne : O.Nonempty := ⟨v, (hO v).2 ⟨1, by simp⟩⟩
  have hc : (O.card : 𝕜) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
  let u := (O.card : 𝕜)⁻¹ • ∑ x ∈ O, x
  refine ⟨u, L.smul_mem _ (L.sum_mem fun x hx => ?_), ?_, fun k => ?_,
    Submodule.smul_mem _ _ (Submodule.sum_mem _ fun x hx => Submodule.subset_span ((hO x).1 hx))⟩
  · obtain ⟨k, rfl⟩ := (hO x).1 hx; exact hL k v hv
  · have : ∀ x ∈ O, R x = R v := fun x hx => by
      obtain ⟨k, rfl⟩ := (hO x).1 hx; rw [hR]
    simp only [u, map_smul, map_sum]
    rw [Finset.sum_congr rfl this, Finset.sum_const, ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul,
      inv_mul_cancel₀ hc, one_smul]
  · simp only [u, map_smul, map_sum]
    congr 1
    refine Finset.sum_nbij' (ρ k) (ρ k⁻¹) (fun x hx => ?_) (fun x hx => ?_) (fun x _ => ?_)
      (fun x _ => ?_) (fun _ _ => rfl)
    · obtain ⟨g, rfl⟩ := (hO x).1 hx; exact (hO _).2 ⟨k * g, hmul _ _ _⟩
    · obtain ⟨g, rfl⟩ := (hO x).1 hx; exact (hO _).2 ⟨k⁻¹ * g, hmul _ _ _⟩
    · rw [← hmul]; simp
    · rw [← hmul]; simp


theorem Conjectures.LanglandsBridges.V225Part5AuxiliaryLevelRemoval : (by
  classical
  exact
    ∀ (k G V I : Type) [Field k] [CharZero k] [Group G] [TopologicalSpace G]
      [IsTopologicalGroup G] [AddCommGroup V] [Module k V] (ρ : Representation k G V)
      (K P : Subgroup G) (χ : P →* kˣ) (v : V)
      (T : I → Module.End k V) (c : I → k),
      IsOpen (K : Set G) → IsCompact (K : Set G) →
      (∀ g : G, ∃ p : P, ∃ u : K, g = p.val * u.val) →
      (∀ p : P, p.val ∈ K → χ p = 1) →
      (∀ x : V, IsLocallyConstant (fun g => ρ g x)) →
      (∀ i g, Commute (T i) (ρ g)) → (∀ i, T i v = c i • v) →
      let U := Submodule.span k (Set.range (fun g => ρ g v))
      ∀ Q : U →ₗ[k] (G → k),
        (∀ f : G → k, (f ∈ LinearMap.range Q ↔ IsLocallyConstant f ∧
          ∀ p : P, ∀ g, f (p.val*g) = (χ p : k) * f g)) →
        (∀ g (x y : U), y.val = ρ g x.val → ∀ b, Q y b = Q x (b*g)) →
        ∃ w : U, w.val ≠ 0 ∧ Q w 1 = 1 ∧ (∀ g ∈ K, ρ g w.val = w.val) ∧
          (∀ i, T i w.val = c i • w.val) ∧ ∀ x : U, (∀ g ∈ K, ρ g x.val = x.val) → Q x = Q x 1 • Q w) := by
  classical
  intro k G V I _ _ _ _ _ _ _ ρ K P χ v T c ho hk h hp hl ht hv U Q hQ he
  choose p u hu using h
  let f := fun g => (χ (p g)).val
  have hf (a : P) (b : K) : f (a.val*b.val) = (χ a).val := by
    let x := a.val*b.val
    have hh : (a⁻¹*p x).val ∈ K := by
      have e : (a⁻¹*p x).val = b.val * (u x).val⁻¹ := by
        change a.val⁻¹ * (p x).val = _
        rw [show (p x).val = x * (u x).val⁻¹ by rw [eq_mul_inv_iff_mul_eq];exact (hu x).symm]
        unfold x
        group
      rw [e]; exact K.mul_mem b.property (K.inv_mem (u x).property)
    have e := hp _ hh
    rw [map_mul,map_inv,inv_mul_eq_one] at e
    exact congrArg Units.val e.symm
  have hr (g) (b : K) : f (g*b.val) = f g := by
    conv_lhs => rw [hu g,mul_assoc]
    exact hf _ (u g*b)
  have hfr : f ∈ LinearMap.range Q := by
    rw [hQ]
    constructor
    · rw [IsLocallyConstant.iff_eventually_eq]
      intro g
      have hh := ho.preimage (show Continuous (fun y => g⁻¹*y) by fun_prop)
      filter_upwards [hh.mem_nhds (show g ∈ _ by simp)] with y hy
      simpa using hr g ⟨_,hy⟩
    · intro a g
      conv_lhs => rw [hu g,← mul_assoc]
      exact (hf (a*p g) (u g)).trans (by rw [map_mul];rfl)
  obtain ⟨z,hz⟩ := hfr
  have hU (a : G) (x) (hx : x ∈ U) : ρ a x ∈ U := by
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨b,rfl⟩ := hx;exact Submodule.subset_span ⟨a*b,by dsimp;rw [map_mul];rfl⟩
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [map_add];exact U.add_mem h1 h2
    | smul _ _ _ h1 => rw [map_smul];exact U.smul_mem _ h1
  let σ := (ρ.subrepresentation U hU).comp K.subtype
  have lc : IsLocallyConstant (fun a => σ a z) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro a
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp ((hl z).comp_continuous (continuous_subtype_val : Continuous (fun l : K => l.val))) a] with b hb
    exact Subtype.ext hb
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hk
  obtain ⟨w,_,hw,hfix,_⟩ := auxCompactRestrictionLift k K U (G → k) σ Q ⊤ z trivial (by simp) lc
    (fun a => by ext b;rw [he a z _ rfl,hz];exact hr _ _)
  rw [hz] at hw
  have hw1 : Q w 1 = 1 := by rw [hw];simpa using hf 1 1
  refine ⟨w,?_,hw1,fun g hg => congrArg Subtype.val (hfix ⟨g,hg⟩),?_,?_⟩
  · intro e
    simp [show w = 0 from Subtype.ext e] at hw1
  · intro i
    have hh := w.property
    generalize w.val = y at hh ⊢
    induction hh using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a,rfl⟩ := hy
      dsimp
      rw [← mul_apply_eq_comp,(ht i a).eq,mul_apply_eq_comp,hv,map_smul]
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [map_add,h1,h2,smul_add]
    | smul _ _ _ h1 => rw [map_smul,h1,smul_comm]
  · intro x hx
    ext g
    obtain ⟨a,b,rfl⟩ : ∃ a : P, ∃ b : K, g = a.val*b.val := ⟨_,_,hu g⟩
    have e := he b x x (hx b b.property).symm 1
    rw [one_mul] at e
    rw [((hQ _).mp ⟨x,rfl⟩).2,Pi.smul_apply,hw,hf,← e,smul_eq_mul,mul_comm]
