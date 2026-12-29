import Mathlib

section
namespace AuxFlag

theorem tensor (k V X : Type) [Field k] [AddCommGroup V] [Module k V] [Fintype X] :
    ∃ e : TensorProduct k V (X → k) ≃ₗ[k] (X → V),
      ∀ (v : V) (f : X → k) (x : X), e (TensorProduct.tmul k v f) x = f x • v := by
  classical
  refine ⟨TensorProduct.piScalarRight k k V X, ?_⟩
  intro v f x
  rfl

end AuxFlag
end

section
namespace AuxFlag

theorem descend :
    ∀ (I V : Type) [Fintype I]
      (G H C : I → Type) [∀ i, Group (G i)] [∀ i, Group (H i)]
      [∀ i, Fintype (H i)] [∀ i, Fintype (C i)]
      (π : ∀ i, G i →* H i) (A : ∀ i, Subgroup (G i))
      (B : ∀ i, Subgroup (H i)) (q : ∀ i, H i → C i),
      (∀ i, Function.Surjective (π i)) →
      (∀ i, (A i).map (π i) = B i) →
      (∀ i, Function.Surjective (q i)) →
      (∀ i x y, (q i x = q i y ↔ x * y⁻¹ ∈ B i)) →
      let K := (i : I) → G i
      let D := (i : I) → H i
      let _X := (i : I) → C i
      let P := fun x : K => fun i => π i (x i)
      let Q := fun x : D => fun i => q i (x i)
      let L := fun f : K → V =>
        ∀ x y : K, ((∀ i, x i ∈ A i) → f (x*y) = f y)
      let _T := fun f : K → V =>
        ∀ x y : K, f (x*y) = f x
      let U := fun f : K → V =>
        L f ∧ ∀ x y : K, (P y = 1 → f (x*y) = f x)
      (Function.Surjective (fun x : K => Q (P x))) ∧
        ∀ f : K → V, (U f ↔ ∀ x y : K, Q (P x) = Q (P y) → f x = f y) := by
  intro I V _ G H C _ _ _ _ π A B q hπ hA hq hB K D X P Q L T U
  constructor
  · intro z
    choose y hy using fun i => hq i (z i)
    choose x hx using fun i => hπ i (y i)
    exact ⟨x, funext fun i => (congrArg (q i) (hx i)).trans (hy i)⟩
  intro f
  constructor
  · rintro ⟨hl, hr⟩ x y he
    have hex (i : I) : ∃ u ∈ A i, π i u = π i (x i) * (π i (y i))⁻¹ := by
      apply Subgroup.mem_map.mp
      rw [hA]
      exact (hB i _ _).mp (congrFun he i)
    choose u hu hπu using hex
    have hz : P ((u*y)⁻¹*x) = 1 := by
      funext i
      change π i ((u i * y i)⁻¹ * x i) = 1
      rw [map_mul, map_inv, map_mul, hπu, inv_mul_cancel_right, inv_mul_cancel]
    calc
      f x = f ((u*y) * ((u*y)⁻¹*x)) := by rw [mul_inv_cancel_left]
      _ = f (u*y) := hr _ _ hz
      _ = f y := hl _ _ hu
  · intro h
    constructor
    · intro x y hx
      apply h
      funext i
      apply (hB i _ _).mpr
      change π i (x i * y i) * (π i (y i))⁻¹ ∈ B i
      rw [map_mul, mul_inv_cancel_right]
      rw [← hA]
      exact Subgroup.mem_map.mpr ⟨x i, hx i, rfl⟩
    · intro x y hy
      apply h
      funext i
      have hi : π i (y i) = 1 := congrFun hy i
      change q i (π i (x i * y i)) = q i (π i (x i))
      rw [map_mul, hi, mul_one]

end AuxFlag
end

section
namespace AuxFlag

theorem perm {D X : Type} [Group D] (Q : D → X) (hq : Function.Surjective Q)
    (h : ∀ x y d : D, Q x = Q y → Q (x*d) = Q (y*d)) (d : D) :
    ∃! a : Equiv.Perm X, ∀ x, a (Q x) = Q (x*d) := by
  obtain ⟨s, hs⟩ := hq.hasRightInverse
  let f (g : D) (x : X) := Q (s x * g)
  have hf (g x : D) : f g (Q x) = Q (x*g) := h _ _ _ (hs (Q x))
  let a : Equiv.Perm X :=
    { toFun := f d
      invFun := f d⁻¹
      left_inv := by
        intro y
        exact (hf d⁻¹ (s y * d)).trans (by rw [mul_inv_cancel_right, hs y])
      right_inv := by
        intro y
        exact (hf d (s y * d⁻¹)).trans (by rw [inv_mul_cancel_right, hs y]) }
  refine ⟨a, hf d, ?_⟩
  intro b hb
  apply Equiv.ext
  intro y
  obtain ⟨x, rfl⟩ := hq y
  exact (hb x).trans (hf d x).symm

end AuxFlag
end

section
namespace AuxFlag

theorem family {k K X V : Type} [Field k] [AddCommGroup V] [Module k V]
    (R : K → X) (hr : Function.Surjective R) (small big : Submodule k (K → V))
    (hc : ∀ v : ↥small, ∀ x y, v.val x = v.val y)
    (hs : ∀ v : V, (fun _ => v) ∈ small)
    (hb : ∀ f, f ∈ big ↔ ∀ x y, R x = R y → f x = f y) :
    small ≤ big ∧ (Nontrivial ↥small ↔ Nontrivial ↥big) ∧
      ∃ e : (X → ↥small) ≃ₗ[k] ↥big, ∀ f x, (e f).val x = (f (R x)).val x := by
  have hle : small ≤ big := fun f hf => (hb f).mpr (fun x y _ => hc ⟨f,hf⟩ x y)
  let F : (X → ↥small) →ₗ[k] ↥big :=
    { toFun := fun f => ⟨fun x => (f (R x)).val x, (hb _).mpr (by
        intro x y h
        simp only [h]
        exact hc _ x y)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have heval (f : X → ↥small) (x : K) : (F f).val x = (f (R x)).val x := rfl
  have inj : Function.Injective F := by
    intro f g he
    funext t
    obtain ⟨y, rfl⟩ := hr t
    apply Subtype.ext
    funext x
    rw [hc _ x y, hc (g _) x y, ← heval, ← heval, he]
  have sur : Function.Surjective F := by
    choose s h using hr
    intro v
    refine ⟨fun t => ⟨fun _ => v.val (s t), hs _⟩, ?_⟩
    apply Subtype.ext
    exact funext (fun x => (hb _).mp v.property _ _ (h (R x)))
  let e := LinearEquiv.ofBijective F ⟨inj,sur⟩
  refine ⟨hle, ⟨fun _ => (Submodule.inclusion_injective hle).nontrivial, ?_⟩, e, heval⟩
  rintro ⟨u,v,hne⟩
  have h : ∃ t, e.symm u t ≠ e.symm v t := by
    by_contra! h
    exact hne (e.symm.injective (funext h))
  obtain ⟨t,ht⟩ := h
  exact ⟨_,_,ht⟩
end AuxFlag
end

theorem Conjectures.LanglandsBridges.ReducedAuxiliaryLevelFlagIntertwiner : (by
  classical
  exact
    ∀ (k I V : Type) [Field k] [Fintype I] [AddCommGroup V] [Module k V]
      (G H C : I → Type) [∀ i, Group (G i)] [∀ i, Group (H i)]
      [∀ i, Fintype (H i)] [∀ i, Fintype (C i)]
      (π : ∀ i, G i →* H i) (A : ∀ i, Subgroup (G i))
      (B : ∀ i, Subgroup (H i)) (q : ∀ i, H i → C i),
      (∀ i, Function.Surjective (π i)) →
      (∀ i, (A i).map (π i) = B i) →
      (∀ i, Function.Surjective (q i)) →
      (∀ i x y, (q i x = q i y ↔ x * y⁻¹ ∈ B i)) →
      let K := (i : I) → G i
      let D := (i : I) → H i
      let X := (i : I) → C i
      let P := fun x : K => fun i => π i (x i)
      let Q := fun x : D => fun i => q i (x i)
      let L := fun f : K → V =>
        ∀ x y : K, ((∀ i, x i ∈ A i) → f (x*y) = f y)
      let T := fun f : K → V =>
        ∀ x y : K, f (x*y) = f x
      let U := fun f : K → V =>
        L f ∧ ∀ x y : K, (P y = 1 → f (x*y) = f x)
      ∀ (small big : Submodule k (K → V)),
        (∀ f, (f ∈ small ↔ T f)) →
        (∀ f, (f ∈ big ↔ U f)) →
        let W := TensorProduct k ↥small (X → k)
        (small ≤ big) ∧ (Nontrivial ↥small ↔ Nontrivial ↥big) ∧
        (∀ d : D, ∃! a : Equiv.Perm X, ∀ x, a (Q x) = Q (x*d)) ∧
        ∃ e : W ≃ₗ[k] ↥big,
          (∀ (v : ↥small) (f : X → k) (x : K),
            (e (TensorProduct.tmul k v f)).val x = f (Q (P x)) • v.val x) ∧
          (∀ v : ↥small,
            (e (TensorProduct.tmul k v (1 : X → k))).val = v.val) ∧
          (∀ (d : D) (a : Equiv.Perm X), ((∀ x, a (Q x) = Q (x*d)) →
            ∀ (g : K), (P g = d →
              ∀ (v : ↥small) (f : X → k) (x : K),
                (e (TensorProduct.tmul k v (f ∘ a))).val x =
                (e (TensorProduct.tmul k v f)).val (x*g)))) ∧
          (∀ (h : Module.End k V) (v : ↥small),
            ∃ u : ↥small, u.val = h ∘ v.val ∧ ∀ (f : X → k),
              (e (TensorProduct.tmul k u f)).val =
              h ∘ (e (TensorProduct.tmul k v f)).val)) := by
  classical
  intro k I V _ _ _ _ G H C _ _ _ _ π A B q hπ hA hq hrel K D X P Q L T U
    small big hs hb W
  obtain ⟨hr, hf⟩ := AuxFlag.descend I V G H C π A B q hπ hA hq hrel
  have hc (v : ↥small) (x y : K) : v.val x = v.val y := by
    have ht := (hs _).mp v.property
    simpa only [one_mul] using (ht 1 x).trans (ht 1 y).symm
  have hcst (v : V) : (fun _ => v) ∈ small := (hs _).mpr (fun _ _ => rfl)
  obtain ⟨hle,hnt,a,ha⟩ := AuxFlag.family (fun x => Q (P x)) hr small big hc hcst
    (fun f => (hb f).trans (hf f))
  refine ⟨hle,hnt,?_,?_⟩
  · have hqsur : Function.Surjective Q := by
      intro t
      obtain ⟨x,hx⟩ := hr t
      exact ⟨P x,hx⟩
    refine AuxFlag.perm Q hqsur ?_
    intro x y d hxy
    funext i
    apply (hrel i _ _).mpr
    have h := (hrel i _ _).mp (congrFun hxy i)
    change (x i*d i) * (y i*d i)⁻¹ ∈ B i
    rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]
    exact h
  obtain ⟨t,ht⟩ := AuxFlag.tensor k ↥small X
  let e : W ≃ₗ[k] ↥big := t.trans a
  have he (v : ↥small) (f : X → k) (x : K) :
      (e (TensorProduct.tmul k v f)).val x = f (Q (P x)) • v.val x := by
    change (a (t _)).val x = _
    rw [ha, ht]
    rfl
  refine ⟨e,he,?_,?_,?_⟩
  · intro v
    funext x
    rw [he, Pi.one_apply, one_smul]
  · intro d σ hσ g hg v f x
    have hp : P (x*g) = P x * d := by
      rw [← hg]
      exact funext (fun i => map_mul (π i) _ _)
    rw [he, he, Function.comp_apply, hσ, hp, hc v (x*g) x]
  · intro h v
    have hv : h ∘ v.val ∈ small := (hs _).mpr fun x y => congrArg h (hc v (x*y) x)
    refine ⟨⟨h ∘ v.val,hv⟩,rfl,?_⟩
    intro f
    funext x
    rw [he, Function.comp_apply, he, map_smul]
    rfl
