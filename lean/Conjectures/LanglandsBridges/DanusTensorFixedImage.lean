import Mathlib

set_option maxHeartbeats 1300000 in
theorem Conjectures.LanglandsBridges.DanusTensorFixedImage : (by
  classical
  exact
    ∀ (I : Type) [Fintype I] (G V : I → Type)
      [∀ i, Group (G i)] [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
      (ρ : ∀ i, Representation ℂ (G i) (V i)) (K : ∀ i, Subgroup (G i))
      (p : ∀ i, Module.End ℂ (V i)) (U : ∀ i, Submodule ℂ (V i)),
      (∀ i x, x ∈ U i ↔ ∀ g ∈ K i, ρ i g x = x) →
      (∀ i x, p i x ∈ U i) →
      (∀ i (S : Finset (V i)), ∃ T : Finset (↥(K i)), T.Nonempty ∧
        ∀ x ∈ S, p i x = (T.card : ℂ)⁻¹ • ∑ k ∈ T, ρ i k.val x) →
      let P := PiTensorProduct.map p
      let e := PiTensorProduct.map (fun i => (U i).subtype)
      Function.Injective e ∧ LinearMap.range e = LinearMap.range P ∧
      ∀ t, (t ∈ LinearMap.range e ↔
        ∀ g : ∀ i, ↥(K i), PiTensorProduct.map (fun i => ρ i (g i).val) t = t)) := by
  classical
  intro I _ G V _ _ _ ρ K p U hu hpu avg P e
  have acts (i : I) (x : ↥(U i)) (k : ↥(K i)) : ρ i k.val x.val = x.val :=
    (hu i x.val).mp x.property _ k.property
  have fixed (i : I) (x : ↥(U i)) : p i x.val = x.val := by
    obtain ⟨T, hn, h⟩ := avg i {x.val}
    have hp : (T.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (Finset.card_pos.mpr hn))
    rw [h _ (Finset.mem_singleton_self _)]
    simp only [acts i x, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ hp]
  let r := fun i => (p i).codRestrict (U i) (hpu i)
  let R := PiTensorProduct.map r
  have left (x) : R (e x) = x := by
    have he : (fun i => (r i).comp (U i).subtype) =
        (fun i => (LinearMap.id : Module.End ℂ ↥(U i))) :=
      funext fun i => LinearMap.ext fun y => Subtype.ext (fixed i y)
    change (R.comp e) x = x
    unfold R e
    rw [← PiTensorProduct.map_comp, he, PiTensorProduct.map_id, LinearMap.id_apply]
  have right (x) : e (R x) = P x := by
    change (e.comp R) x = P x
    unfold R e
    rw [← PiTensorProduct.map_comp]
    rfl
  have range : LinearMap.range e = LinearMap.range P := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact ⟨e x, by rw [← right, left]⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨R x, right x⟩
  refine ⟨Function.LeftInverse.injective (show Function.LeftInverse R e from left), range, ?_⟩
  intro t
  constructor
  · rintro ⟨x, rfl⟩ g
    have he : (fun i => (ρ i (g i).val).comp (U i).subtype) = (fun i => (U i).subtype) :=
      funext fun i => LinearMap.ext fun y => acts i y (g i)
    change ((PiTensorProduct.map (fun i => ρ i (g i).val)).comp e) x = e x
    unfold e
    rw [← PiTensorProduct.map_comp, he]
  · intro invari
    have support (z : PiTensorProduct ℂ V) :
        ∃ S : ∀ i, Finset (V i), ∀ A : ∀ i, Module.End ℂ (V i),
          (∀ i, ∀ x ∈ S i, p i x = A i x) → P z = PiTensorProduct.map A z := by
      induction z using PiTensorProduct.induction_on with
      | smul_tprod c f =>
        refine ⟨fun i => {f i}, fun A ha => ?_⟩
        unfold P
        rw [map_smul, map_smul, PiTensorProduct.map_tprod, PiTensorProduct.map_tprod]
        exact congrArg (fun v => c • PiTensorProduct.tprod ℂ v)
          (funext fun i => ha i _ (Finset.mem_singleton_self _))
      | add x y hx hy =>
        obtain ⟨S, hs⟩ := hx
        obtain ⟨T, ht⟩ := hy
        refine ⟨fun i => S i ∪ T i, fun A ha => ?_⟩
        rw [map_add, map_add, hs A (fun i v hv => ha i v (Finset.mem_union_left _ hv)),
          ht A (fun i v hv => ha i v (Finset.mem_union_right _ hv))]
    obtain ⟨S, hs⟩ := support t
    choose T hn ht using fun i => avg i (S i)
    let a := fun i (k : ↥(K i)) => ρ i k.val
    let c := fun i => ((T i).card : ℂ)⁻¹
    let A := fun i => c i • ∑ k ∈ T i, a i k
    have ha : P t = PiTensorProduct.map A t := hs A (by
      intro i x hx
      unfold A a c
      rw [LinearMap.smul_apply, LinearMap.sum_apply]
      exact ht i x hx)
    have hp : (∏ i, ((T i).card : ℂ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ =>
        Nat.cast_ne_zero.mpr (ne_of_gt (Finset.card_pos.mpr (hn i)))
    rw [range]
    refine ⟨t, ha.trans ?_⟩
    let M := PiTensorProduct.mapMultilinear ℂ V V
    change M (fun i => c i • ∑ k ∈ T i, a i k) t = t
    rw [M.map_smul_univ c (fun i => ∑ k ∈ T i, a i k), M.map_sum_finset a T,
      LinearMap.smul_apply, LinearMap.sum_apply]
    have he (g : ∀ i, ↥(K i)) : M (fun i => a i (g i)) t = t := invari g
    simp only [he, RingHom.id_apply, c, Finset.prod_inv_distrib, Finset.sum_const,
      Fintype.card_piFinset, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_prod, inv_smul_smul₀ hp]
