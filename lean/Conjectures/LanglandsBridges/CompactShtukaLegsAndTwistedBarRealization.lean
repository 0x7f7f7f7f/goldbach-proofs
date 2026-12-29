import Mathlib
import Conjectures.LanglandsBridges.ExternalSimpleEvaluation

/-!
The kernel criterion lets the matrix action descend to the product group.
We split off one factor at a time using the verified evaluation
theorem. Its tensor product equivalence gives the basis used for the matrix
formula. Finally, restriction to vertices detects the condition on every
simplex, and composition extends naturality from the generating faces.
-/

namespace Shtuka

def Irred {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) : Prop :=
  Nontrivial V ∧ ∀ W : Submodule k V, (∀ g x, x ∈ W → ρ g x ∈ W) → W = ⊥ ∨ W = ⊤

end Shtuka

namespace Shtuka

def Decomposes : Prop :=
  ∀ (k G : Type) [Field k] [IsAlgClosed k] [Group G] (m : ℕ)
    (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k (Fin m → G) V), Irred ρ →
    ∃ (d : Fin m → ℕ) (a : ∀ i, G →* Matrix (Fin (d i)) (Fin (d i)) k)
      (b : Module.Basis (∀ i, Fin (d i)) k V),
      ∀ (g : Fin m → G) s,
        ρ g (b s) = ∑ t, (∏ i, a i (g i) (t i) (s i)) • b t

end Shtuka

namespace Shtuka

variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V]

/-- Descending chains of subspaces terminate, so a nonzero stable space
contains an irreducible subrepresentation. -/
theorem minimal (ρ : Representation k G V) (S : Submodule k V) (hn : S ≠ ⊥)
    (hs : ∀ g x, x ∈ S → ρ g x ∈ S) :
    ∃ (W : Submodule k V) (σ : Representation k G W),
      W ≤ S ∧ Irred σ ∧ ∀ g (x : W), (σ g x).val = ρ g x.val := by
  let A := {W : Submodule k V | W ≤ S ∧ W ≠ ⊥ ∧ ∀ g x, x ∈ W → ρ g x ∈ W}
  obtain ⟨W, ⟨hle, hnW, hW⟩, hmin⟩ :=
    wellFounded_lt.has_min A ⟨S, le_rfl, hn, hs⟩
  let σ := ρ.subrepresentation W (fun g _ hx => hW g _ hx)
  refine ⟨W, σ, hle, ⟨Submodule.nontrivial_iff_ne_bot.mpr hnW, ?_⟩, fun _ _ => rfl⟩
  intro T hT
  have hinj := Submodule.map_injective_of_injective W.subtype_injective
  by_cases hb : T.map W.subtype = ⊥
  · exact Or.inl (hinj (hb.trans (Submodule.map_bot W.subtype).symm))
  right
  apply hinj
  rw [Submodule.map_subtype_top]
  have hTW := W.map_subtype_le T
  by_contra hne
  apply hmin (T.map W.subtype) ⟨hTW.trans hle, hb, ?_⟩ (lt_of_le_of_ne hTW hne)
  intro g x hx
  obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hx
  exact Submodule.mem_map.mpr ⟨σ g v, hT g v hv, rfl⟩

end Shtuka

namespace Shtuka

variable {k G H V : Type} [Field k] [IsAlgClosed k] [Group G] [Group H]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- Apply the verified evaluation theorem to a minimal subspace for
the first action. The full space of intertwiners is simple for the second
action, and evaluation gives the desired linear equivalence. -/
theorem split_eval (ρ : Representation k G V) (τ : Representation k H V)
    (hne : Nontrivial V) (hc : ∀ g h x, ρ g (τ h x) = τ h (ρ g x))
    (joint : ∀ S : Submodule k V, (∀ g x, x ∈ S → ρ g x ∈ S) →
      (∀ h x, x ∈ S → τ h x ∈ S) → S = ⊥ ∨ S = ⊤) :
    ∃ (W : Submodule k V) (Y : Submodule k (W →ₗ[k] V))
        (σ : Representation k G W) (η : Representation k H Y),
      Irred η ∧
      (∀ g (y : Y) (w : W), ρ g (y.val w) = y.val (σ g w)) ∧
      (∀ h (y : Y) (w : W), τ h (y.val w) = (η h y).val w) ∧
      ∃ e : TensorProduct k W Y ≃ₗ[k] V,
        ∀ (w : W) (y : Y), e (TensorProduct.tmul k w y) = y.val w := by
  obtain ⟨W, σ, _, hσ, hval⟩ := minimal ρ ⊤ top_ne_bot (fun _ _ _ => Submodule.mem_top)
  have := hσ.1
  have comm (g : G) (h : H) : Commute (ρ g) (τ h) :=
    LinearMap.ext fun x => hc g h x
  have hn := LinearMap.ne_zero_of_injective W.subtype_injective
  let Y := Submodule.span k {f : W →ₗ[k] V | ∀ g w, f (σ g w) = ρ g (f w)}
  obtain ⟨stable, simple, e, he⟩ := Conjectures.LanglandsBridges.ExternalSimpleEvaluation
    k G H W V σ ρ τ comm hσ.2 joint ⟨W.subtype, hn, hval⟩
  let ψ := (Representation.trivial k H W).linHom τ
  let η := ψ.subrepresentation Y (fun h _ hf => stable h _ hf)
  have hY : Y ≠ ⊥ := Y.ne_bot_iff.mpr ⟨W.subtype, Submodule.subset_span hval, hn⟩
  refine ⟨W, Y, σ, η, ⟨Submodule.nontrivial_iff_ne_bot.mpr hY, ?_⟩, ?_,
    fun _ _ _ => rfl, e, he⟩
  · intro N hN
    have hinj := Submodule.map_injective_of_injective Y.subtype_injective
    have hstable : ∀ h f, f ∈ N.map Y.subtype → (τ h).comp f ∈ N.map Y.subtype := by
      intro h f hf
      obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hf
      exact Submodule.mem_map.mpr ⟨η h y, hN h y hy, rfl⟩
    rcases simple _ (Y.map_subtype_le N) hstable with h | h
    · exact Or.inl (hinj (h.trans (Submodule.map_bot Y.subtype).symm))
    · exact Or.inr (hinj (h.trans (Submodule.map_subtype_top Y).symm))
  · rintro g ⟨f, hy⟩ w
    change ρ g (f w) = f (σ g w)
    induction hy using Submodule.span_induction with
    | mem f hf => exact (hf g w).symm
    | zero => simp
    | add f f' _ _ hf hf' => simp only [LinearMap.add_apply, map_add, hf, hf']
    | smul a f _ hf => simp only [LinearMap.smul_apply, map_smul, hf]

end Shtuka

namespace Shtuka

variable {k G V I : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]

/-- Independence and a transformation formula suffice in a simple representation. -/
theorem basis_of_action [Fintype I] [Nonempty I] (ρ : Representation k G V)
    (hρ : Irred ρ) (u : I → V) (hu : LinearIndependent k u)
    (A : G → I → I → k) (ha : ∀ g s, ρ g (u s) = ∑ t, A g t s • u t) :
    ∃ b : Module.Basis I k V, ∀ g s, ρ g (b s) = ∑ t, A g t s • b t := by
  let S := Submodule.span k (Set.range u)
  have mem (i : I) : u i ∈ S := Submodule.subset_span (Set.mem_range_self i)
  have stable (g : G) : S ≤ S.comap (ρ g) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨s, rfl⟩
    change ρ g (u s) ∈ S
    rw [ha]
    exact S.sum_mem fun i _ => S.smul_mem _ (mem i)
  obtain ⟨i⟩ := ‹Nonempty I›
  have ne : S ≠ ⊥ := S.ne_bot_iff.mpr ⟨_, mem i, hu.ne_zero i⟩
  have htop := (hρ.2 S (fun g _ hx => stable g hx)).resolve_left ne
  refine ⟨Module.Basis.mk hu (le_of_eq htop.symm), ?_⟩
  simpa only [Module.Basis.mk_apply] using ha

def ProductBasis {m : ℕ} (ρ : Representation k (Fin m → G) V) : Prop :=
  ∃ (d : Fin m → ℕ) (a : ∀ i, G →* Matrix (Fin (d i)) (Fin (d i)) k)
    (b : Module.Basis (∀ i, Fin (d i)) k V), ∀ (g : Fin m → G) s,
    ρ g (b s) = ∑ t, (∏ i, a i (g i) (t i) (s i)) • b t

theorem empty_product (ρ : Representation k (Fin 0 → G) V) (hρ : Irred ρ) :
    ProductBasis ρ := by
  let d : Fin 0 → ℕ := Fin.elim0
  let a : ∀ i, G →* Matrix (Fin (d i)) (Fin (d i)) k := fun i => Fin.elim0 i
  have := hρ.1
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  refine ⟨d, a, basis_of_action ρ hρ (fun _ => v) (linearIndependent_unique_iff.mpr hv)
    (fun g t s => ∏ i, a i (g i) (t i) (s i)) ?_⟩
  intro g s
  rw [Subsingleton.elim g 1, map_one]
  simp

end Shtuka

namespace Shtuka

variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V] {m : ℕ}

/-- Embed the first factor and the remaining factors in the full product. -/
def first (m : ℕ) (G : Type) [Group G] : G →* (Fin (m+1) → G) where
  toFun g := Fin.cons g (1 : Fin m → G)
  map_one' := by
    funext i
    cases i using Fin.cases <;> simp
  map_mul' g h := by
    funext i
    cases i using Fin.cases <;> simp

def rest (m : ℕ) (G : Type) [Group G] : (Fin m → G) →* (Fin (m+1) → G) where
  toFun h := Fin.cons 1 h
  map_one' := by
    funext i
    cases i using Fin.cases <;> simp
  map_mul' g h := by
    funext i
    cases i using Fin.cases <;> simp

theorem first_rest_comm (ρ : Representation k (Fin (m+1) → G) V)
    (g : G) (h : Fin m → G) (x : V) :
    ρ (first m G g) (ρ (rest m G h) x) = ρ (rest m G h) (ρ (first m G g) x) := by
  have hc : first m G g * rest m G h = rest m G h * first m G g := by
    funext i
    cases i using Fin.cases <;> simp [first, rest]
  rw [← mul_apply_eq_comp, ← map_mul, hc, map_mul, mul_apply_eq_comp]

theorem first_rest_apply (ρ : Representation k (Fin (m+1) → G) V)
    (g : Fin (m+1) → G) (x : V) :
    ρ g x = ρ (first m G (g 0)) (ρ (rest m G (Fin.tail g)) x) := by
  have hf : first m G (g 0) * rest m G (Fin.tail g) = g := by
    funext i
    cases i using Fin.cases <;> simp [first, rest, Fin.tail]
  rw [← mul_apply_eq_comp, ← map_mul, hf]

end Shtuka

namespace Shtuka

variable {k G V W I J : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [Fintype I] [Fintype J]

theorem pair_action {m : ℕ} (ρ : Representation k (Fin (m+1) → G) V)
    (Y : Submodule k (W →ₗ[k] V)) (σ : Representation k G W)
    (η : Representation k (Fin m → G) Y)
    (he : ∀ g (y : Y) (w : W), ρ (first m G g) (y.val w) = y.val (σ g w))
    (hf : ∀ h (y : Y) (w : W), ρ (rest m G h) (y.val w) = (η h y).val w)
    (b : Module.Basis I k W) (c : Module.Basis J k Y)
    (A : G → I → I → k) (B : (Fin m → G) → J → J → k)
    (hb : ∀ g s, σ g (b s) = ∑ t, A g t s • b t)
    (hc : ∀ h s, η h (c s) = ∑ t, B h t s • c t)
    (g : Fin (m+1) → G) (s : I × J) :
    ρ g ((c s.2).val (b s.1)) =
      ∑ t : I × J, (A (g 0) t.1 s.1 * B (Fin.tail g) t.2 s.2) • (c t.2).val (b t.1) := by
  rw [first_rest_apply, hf, he, hb, hc, Fintype.sum_prod_type]
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, LinearMap.sum_apply,
    LinearMap.smul_apply, map_sum, map_smul, Finset.smul_sum, smul_smul]

end Shtuka

namespace Shtuka

variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
  {m r : ℕ}

/-- Reindex a basis of pairs as a basis of dependent tuples of indices. -/
theorem cons_product (ρ : Representation k (Fin (m+1) → G) V) (hρ : Irred ρ)
    (A : G →* Matrix (Fin r) (Fin r) k)
    (d : Fin m → ℕ) (a : ∀ i, G →* Matrix (Fin (d i)) (Fin (d i)) k)
    (v : Fin r × (∀ i, Fin (d i)) → V)
    (hne : Nonempty (Fin r × (∀ i, Fin (d i))))
    (hv : LinearIndependent k v)
    (ha : ∀ g s, ρ g (v s) =
      ∑ t, (A (g 0) t.1 s.1 * ∏ i, a i (g i.succ) (t.2 i) (s.2 i)) • v t) :
    ProductBasis ρ := by
  let D : Fin (m+1) → ℕ := Fin.cons r d
  let C : ∀ i, G →* Matrix (Fin (D i)) (Fin (D i)) k :=
    Fin.cons (α := fun i => G →* Matrix (Fin (D i)) (Fin (D i)) k) A a
  let e : (∀ i, Fin (D i)) ≃ (Fin r × (∀ i, Fin (d i))) :=
    (Fin.consEquiv (fun i => Fin (D i))).symm
  have : Nonempty (∀ i, Fin (D i)) := hne.map e.symm
  refine ⟨D, C, basis_of_action ρ hρ (v ∘ e) (hv.comp e e.injective)
    (fun g t s => ∏ i, C i (g i) (t i) (s i)) ?_⟩
  intro g s
  rw [Function.comp_apply, ha, ← e.sum_comp]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Fin.prod_univ_succ]
  rfl

end Shtuka

namespace Shtuka

/-- Induction over the legs. Each step splits off the first group, then
uses the product basis for the remaining action on the intertwiners. -/
theorem decompose_tensor : Decomposes := by
  intro k G _ _ _ m
  induction m with
  | zero =>
    intro V _ _ _ ρ hρ
    exact empty_product ρ hρ
  | succ m ih =>
    intro V _ _ _ ρ hρ
    have joint (S : Submodule k V)
        (hs : ∀ g x, x ∈ S → ρ (first m G g) x ∈ S)
        (ht : ∀ h x, x ∈ S → ρ (rest m G h) x ∈ S) : S = ⊥ ∨ S = ⊤ := by
      apply hρ.2
      intro g x hx
      rw [first_rest_apply]
      exact hs _ _ (ht _ _ hx)
    obtain ⟨W, Y, σ, η, ht, he, hf, e, eval⟩ :=
      split_eval (ρ.comp (first m G)) (ρ.comp (rest m G)) hρ.1 (first_rest_comm ρ) joint
    obtain ⟨d, a, c, hc⟩ := ih Y η ht
    let r := Module.finrank k W
    let b := Module.finBasis k W
    let A : G →* Matrix (Fin r) (Fin r) k :=
      (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp σ
    have hb (g : G) (s : Fin r) : σ g (b s) = ∑ t, A g t s • b t := by
      change σ g (b s) = ∑ t, LinearMap.toMatrixAlgEquiv b (σ g) t s • b t
      simp only [LinearMap.toMatrixAlgEquiv_apply, Module.Basis.sum_repr]
    let v := (b.tensorProduct c).map e
    have hv (t : Fin r × (∀ i, Fin (d i))) : v t = (c t.2).val (b t.1) := by
      obtain ⟨i, j⟩ := t
      rw [show v = (b.tensorProduct c).map e from rfl, Module.Basis.map_apply,
        Module.Basis.tensorProduct_apply, eval]
    have := hρ.1
    refine cons_product ρ hρ A d a v v.index_nonempty v.linearIndependent ?_
    intro g s
    simp only [hv]
    exact pair_action ρ Y σ η he hf b c (fun g t s => A g t s)
      (fun h t s => ∏ i, a i (h i) (t i) (s i)) hb hc g s

end Shtuka

namespace Shtuka

/-- A map from a group into a monoid factors through a surjective group map
if its kernel contains the kernel of that map. This allows a matrix monoid
as the target without choosing inverses for arbitrary matrices. -/
private theorem factorThrough {P Q M : Type} [Group P] [Group Q] [Monoid M]
    (p : P →* Q) (r : P →* M) (hp : Function.Surjective p)
    (hk : ∀ g, p g = 1 → r g = 1) : ∃ s : Q →* M, ∀ g, s (p g) = r g := by
  have hf {a b : P} (h : p a = p b) : r a = r b := by
    have he := hk (a * b⁻¹) (by rw [map_mul, map_inv, h, mul_inv_cancel])
    calc
      r a = r (a * b⁻¹ * b) := by rw [inv_mul_cancel_right]
      _ = r b := by rw [map_mul, he, one_mul]
  choose t ht using hp
  let s : Q →* M :=
    { toFun := fun q => r (t q)
      map_one' := (hf (show p (t 1) = p 1 by rw [ht, map_one])).trans (map_one r)
      map_mul' := fun a b =>
        (hf (show p (t (a * b)) = p (t a * t b) by rw [ht, map_mul, ht, ht])).trans
          (map_mul r _ _) }
  exact ⟨s, fun g => hf (ht (p g))⟩

private theorem basis_action {k I V : Type} [Field k] [Fintype I] [AddCommGroup V] [Module k V]
    (b : Module.Basis I k V) (T : V →ₗ[k] V) (c : I → I → k)
    (h : ∀ s, T (b s) = ∑ t, c t s • b t) (z : I → k) :
    T (b.equivFun.symm z) = b.equivFun.symm (fun t => ∑ s, c t s * z s) := by
  rw [Module.Basis.equivFun_symm_apply, Module.Basis.equivFun_symm_apply, map_sum]
  simp only [map_smul, h, Finset.smul_sum, Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

private theorem tensor_identity {k : Type} [Field k] {m : ℕ} (d : Fin m → ℕ)
    (z : (∀ i, Fin (d i)) → k) :
    (fun t => ∑ s, (∏ i, (1 : Matrix (Fin (d i)) (Fin (d i)) k) (t i) (s i)) * z s) = z := by
  classical
  funext t
  simp only [Matrix.one_apply, Fintype.prod_boole, ← funext_iff, ite_mul, one_mul, zero_mul]
  simp

theorem legs (hdec : Decomposes) : (by
  classical
  exact
    ∀ (k G : Type) [Field k] [IsAlgClosed k] [CharZero k] [Group G]
      (P : ℕ → Type) [∀ m, Group (P m)]
      (pr : ∀ m, P m →* (Fin m → G))
      (U : Type) (m n : U → ℕ)
      (r : ∀ u, P (m u) →* Matrix (Fin (n u)) (Fin (n u)) k),
      let ext := fun (u : U) =>
        ∃ (d : Fin (m u) → ℕ)
          (a : ∀ i, G →* Matrix (Fin (d i)) (Fin (d i)) k)
          (f : ((∀ i, Fin (d i)) → k) ≃ₗ[k] (Fin (n u) → k)),
          ∀ (g : P (m u)) z,
            (r u g).mulVec (f z) =
            f (fun t => ∑ s, (∏ i, a i (pr (m u) g i) (t i) (s i)) * z s)
      let desc := fun (u : U) =>
        ∀ g : P (m u), (pr (m u) g = 1 → r u g = 1)
      (∀ j, Function.Surjective (pr j)) →
      (∀ u, 0 < n u ∧ ∀ V : Submodule k (Fin (n u) → k),
        ((∀ g x, (x ∈ V → (r u g).mulVec x ∈ V)) → V = ⊥ ∨ V = ⊤)) →
      (∀ u, (desc u ↔ ext u))) := by
  classical
  intro k G _ _ _ _ P _ pr U m n r ext desc hp hi u
  constructor
  · intro hk
    obtain ⟨s, hs⟩ := factorThrough (pr (m u)) (r u) (hp (m u)) hk
    let ρ : Representation k (Fin (m u) → G) (Fin (n u) → k) :=
      { toFun := fun g => Matrix.toLin' (s g)
        map_one' := by rw [map_one, Matrix.toLin'_one]; rfl
        map_mul' := fun g h => by rw [map_mul, Matrix.toLin'_mul]; rfl }
    have he (g : P (m u)) (x : Fin (n u) → k) :
        ρ (pr (m u) g) x = (r u g).mulVec x := by
      change Matrix.toLin' (s (pr (m u) g)) x = _
      rw [hs, Matrix.toLin'_apply]
    have hir : Irred ρ := by
      refine ⟨?_, fun V hV => (hi u).2 V ?_⟩
      · let _ : Nonempty (Fin (n u)) := Fin.pos_iff_nonempty.mp (hi u).1
        infer_instance
      · intro g x hx
        rw [← he]
        exact hV _ _ hx
    obtain ⟨d,a,b,hb⟩ := hdec k G (m u) _ ρ hir
    refine ⟨d,a,b.equivFun.symm, fun g z => ?_⟩
    rw [← he]
    exact basis_action b (ρ (pr (m u) g)) (fun t s => ∏ i, a i (pr (m u) g i) (t i) (s i))
      (hb (pr (m u) g)) z
  · rintro ⟨d,a,f,hf⟩ g hg
    apply Matrix.ext_of_mulVec_single
    intro j
    obtain ⟨z,hz⟩ := f.surjective (Pi.single j 1)
    rw [← hz, hf, Matrix.one_mulVec]
    simp only [hg, Pi.one_apply, map_one, tensor_identity]

end Shtuka

/-- Naturality on generating faces and descent of constituents at degree zero
suffice to lift the entire cone to the subtypes of good simplices. -/
theorem Shtuka.lift_cone (U : Type) (desc ext : U → Prop) (h : ∀ u, desc u ↔ ext u) :
      ∀ (C : Type) [CategoryTheory.Category.{0} C],
        let H := fun (i j : C) => Quiver.Hom i j
        let id₀ := fun i : C => CategoryTheory.CategoryStruct.id i
        let mul := fun {i j l : C} (f : H i j) (g : H j l) =>
          CategoryTheory.CategoryStruct.comp f g
        let F := fun n : ℕ => Fin (n+1)
        let chain := fun (i : C) (n : ℕ) =>
          Σ X : F n → C, (∀ a b, a ≤ b → H (X a) (X b)) × (∀ a, H (X a) i)
        let ok := fun i n (x : chain i n) =>
          (∀ a, x.2.1 a a le_rfl = id₀ (x.1 a)) ∧
          (∀ a b c h g, mul (x.2.1 a b h) (x.2.1 b c g) =
            x.2.1 a c (le_trans h g)) ∧
          ∀ a b h, mul (x.2.1 a b h) (x.2.2 b) = x.2.2 a
        let post := fun i j n (f : H i j) (x : chain i n) =>
          (⟨x.1, x.2.1, fun a => mul (x.2.2 a) f⟩ : chain j n)
        let pre := fun i n l (θ : F l →o F n) (x : chain i n) =>
          (⟨x.1 ∘ θ, (fun a b h => x.2.1 (θ a) (θ b) (θ.monotone h)),
            fun a => x.2.2 (θ a)⟩ : chain i l)
        ∀ (face : ∀ i j, H i j → Prop)
          (B : C → ℕ → Type)
          (pull : ∀ i j n, H i j → B i n → B j n)
          (res : ∀ i n l, (F l →o F n) → B i n → B i l)
          (constituents : ∀ i, B i 0 → Set U),
          let vertex := fun i n (z : B i n) (a : F n) =>
            res i n 0 (OrderHom.const (F 0) a) z
          let good := fun i n (z : B i n) =>
            ∀ a, ∀ u ∈ constituents i (vertex i n z a), ext u
          let cone := ∀ i n, chain i n → B i n
          let law := fun (s : cone) i j (f : H i j) =>
            ∀ n x, (ok i n x →
              pull i j n f (s i n x) = s j n (post i j n f x))
          let simplicial := fun s : cone =>
            ∀ i n l (θ : F l →o F n) x, (ok i n x →
              res i n l θ (s i n x) = s i l (pre i n l θ x))
          (∀ i n z, pull i i n (id₀ i) z = z) →
          (∀ i j l n (f : H i j) (g : H j l) z,
            pull i l n (mul f g) z = pull j l n g (pull i j n f z)) →
          (∀ Q : (∀ i j, H i j → Prop),
            ((∀ i, Q i i (id₀ i)) →
             (∀ i j f, (face i j f → Q i j f)) →
             (∀ i j l f g, (Q i j f → Q j l g → Q i l (mul f g))) →
             ∀ i j f, Q i j f)) →
          ∀ s : cone, (simplicial s →
            (∀ i j f, (face i j f → law s i j f)) →
            (∀ i x, (ok i 0 x → ∀ u ∈ constituents i (s i 0 x), desc u)) →
            ∃ (f : ∀ i n (x : chain i n), ok i n x →
                ↥{z : B i n | good i n z}),
              (∀ i n x h, (f i n x h).val = s i n x) ∧
              (∀ i n l (θ : F l →o F n) x h h',
                res i n l θ (f i n x h).val = (f i l (pre i n l θ x) h').val) ∧
              (∀ i j n (g : H i j) x h h',
                pull i j n g (f i n x h).val = (f j n (post i j n g x) h').val)) := by
  intro C inst H id₀ mul F chain ok post pre face B pull res constituents
    vertex good cone law simplicial hpId hpComp generate s hs hface hzero
  have hpre (i : C) (n l : ℕ) (θ : F l →o F n) (x : chain i n) (hx : ok i n x) :
      ok i l (pre i n l θ x) := by
    exact ⟨fun a => hx.1 (θ a),
      fun a b c hab hbc => hx.2.1 (θ a) (θ b) (θ c) (θ.monotone hab) (θ.monotone hbc),
      fun a b hab => hx.2.2 (θ a) (θ b) (θ.monotone hab)⟩
  have hpost (i j : C) (n : ℕ) (f : H i j) (x : chain i n) (hx : ok i n x) :
      ok j n (post i j n f x) := by
    refine ⟨hx.1, hx.2.1, ?_⟩
    intro a b hab
    exact (CategoryTheory.Category.assoc (x.2.1 a b hab) (x.2.2 b) f).symm.trans
      (congrArg (fun t => mul t f) (hx.2.2 a b hab))
  have post_id (i : C) (n : ℕ) (x : chain i n) : post i i n (id₀ i) x = x := by
    simp only [post, mul, id₀, CategoryTheory.Category.comp_id]
    rfl
  have post_comp (i j k : C) (n : ℕ) (f : H i j) (g : H j k) (x : chain i n) :
      post j k n g (post i j n f x) = post i k n (mul f g) x := by
    simp only [post, mul, CategoryTheory.Category.assoc]
  have natural : ∀ i j f, law s i j f := by
    refine generate (law s) ?_ hface ?_
    · intro i n x _
      rw [hpId, post_id]
    · intro i j k f g hf hg n x hx
      rw [hpComp, hf n x hx, hg n _ (hpost i j n f x hx), post_comp]
  have hgood (i : C) (n : ℕ) (x : chain i n) (hx : ok i n x) : good i n (s i n x) := by
    intro a u hu
    let θ : F 0 →o F n := OrderHom.const (F 0) a
    apply (h u).mp
    apply hzero i _ (hpre i n 0 θ x hx) u
    rw [← hs i n 0 θ x hx]
    exact hu
  exact ⟨fun i n x hx => ⟨s i n x, hgood i n x hx⟩,
    fun _ _ _ _ => rfl,
    fun i n l θ x hx _ => hs i n l θ x hx,
    fun i j n g x hx _ => natural i j g n x hx⟩

theorem Conjectures.LanglandsBridges.CompactShtukaLegsAndTwistedBarRealization : (by
  classical
  exact
    ∀ (k G : Type) [Field k] [IsAlgClosed k] [CharZero k] [Group G]
      (P : ℕ → Type) [∀ m, Group (P m)]
      (pr : ∀ m, P m →* (Fin m → G))
      (U : Type) (m n : U → ℕ)
      (r : ∀ u, P (m u) →* Matrix (Fin (n u)) (Fin (n u)) k),
      let ext := fun (u : U) =>
        ∃ (d : Fin (m u) → ℕ)
          (a : ∀ i, G →* Matrix (Fin (d i)) (Fin (d i)) k)
          (f : ((∀ i, Fin (d i)) → k) ≃ₗ[k] (Fin (n u) → k)),
          ∀ (g : P (m u)) z,
            (r u g).mulVec (f z) =
            f (fun t => ∑ s, (∏ i, a i (pr (m u) g i) (t i) (s i)) * z s)
      let desc := fun (u : U) =>
        ∀ g : P (m u), (pr (m u) g = 1 → r u g = 1)
      (∀ j, Function.Surjective (pr j)) →
      (∀ u, 0 < n u ∧ ∀ V : Submodule k (Fin (n u) → k),
        ((∀ g x, (x ∈ V → (r u g).mulVec x ∈ V)) → V = ⊥ ∨ V = ⊤)) →
      (∀ u, (desc u ↔ ext u)) ∧
      ∀ (C : Type) [CategoryTheory.Category.{0} C],
        let H := fun (i j : C) => Quiver.Hom i j
        let id₀ := fun i : C => CategoryTheory.CategoryStruct.id i
        let mul := fun {i j l : C} (f : H i j) (g : H j l) =>
          CategoryTheory.CategoryStruct.comp f g
        let F := fun n : ℕ => Fin (n+1)
        let chain := fun (i : C) (n : ℕ) =>
          Σ X : F n → C, (∀ a b, a ≤ b → H (X a) (X b)) × (∀ a, H (X a) i)
        let ok := fun i n (x : chain i n) =>
          (∀ a, x.2.1 a a le_rfl = id₀ (x.1 a)) ∧
          (∀ a b c h g, mul (x.2.1 a b h) (x.2.1 b c g) =
            x.2.1 a c (le_trans h g)) ∧
          ∀ a b h, mul (x.2.1 a b h) (x.2.2 b) = x.2.2 a
        let post := fun i j n (f : H i j) (x : chain i n) =>
          (⟨x.1, x.2.1, fun a => mul (x.2.2 a) f⟩ : chain j n)
        let pre := fun i n l (θ : F l →o F n) (x : chain i n) =>
          (⟨x.1 ∘ θ, (fun a b h => x.2.1 (θ a) (θ b) (θ.monotone h)),
            fun a => x.2.2 (θ a)⟩ : chain i l)
        ∀ (face : ∀ i j, H i j → Prop)
          (B : C → ℕ → Type)
          (pull : ∀ i j n, H i j → B i n → B j n)
          (res : ∀ i n l, (F l →o F n) → B i n → B i l)
          (constituents : ∀ i, B i 0 → Set U),
          let vertex := fun i n (z : B i n) (a : F n) =>
            res i n 0 (OrderHom.const (F 0) a) z
          let good := fun i n (z : B i n) =>
            ∀ a, ∀ u ∈ constituents i (vertex i n z a), ext u
          let cone := ∀ i n, chain i n → B i n
          let law := fun (s : cone) i j (f : H i j) =>
            ∀ n x, (ok i n x →
              pull i j n f (s i n x) = s j n (post i j n f x))
          let simplicial := fun s : cone =>
            ∀ i n l (θ : F l →o F n) x, (ok i n x →
              res i n l θ (s i n x) = s i l (pre i n l θ x))
          (∀ i n z, pull i i n (id₀ i) z = z) →
          (∀ i j l n (f : H i j) (g : H j l) z,
            pull i l n (mul f g) z = pull j l n g (pull i j n f z)) →
          (∀ Q : (∀ i j, H i j → Prop),
            ((∀ i, Q i i (id₀ i)) →
             (∀ i j f, (face i j f → Q i j f)) →
             (∀ i j l f g, (Q i j f → Q j l g → Q i l (mul f g))) →
             ∀ i j f, Q i j f)) →
          ∀ s : cone, (simplicial s →
            (∀ i j f, (face i j f → law s i j f)) →
            (∀ i x, (ok i 0 x → ∀ u ∈ constituents i (s i 0 x), desc u)) →
            ∃ (f : ∀ i n (x : chain i n), ok i n x →
                ↥{z : B i n | good i n z}),
              (∀ i n x h, (f i n x h).val = s i n x) ∧
              (∀ i n l (θ : F l →o F n) x h h',
                res i n l θ (f i n x h).val = (f i l (pre i n l θ x) h').val) ∧
              (∀ i j n (g : H i j) x h h',
                pull i j n g (f i n x h).val = (f j n (post i j n g x) h').val))) := by
  classical
  intro k G _ _ _ _ P _ pr U m n r ext desc hp hi
  have h : ∀ u, desc u ↔ ext u :=
    Shtuka.legs Shtuka.decompose_tensor k G P pr U m n r hp hi
  exact ⟨h, Shtuka.lift_cone U desc ext h⟩
