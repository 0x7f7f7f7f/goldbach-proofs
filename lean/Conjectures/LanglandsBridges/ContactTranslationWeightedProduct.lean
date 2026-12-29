import Mathlib

set_option maxHeartbeats 4000000 in
theorem Conjectures.LanglandsBridges.ContactTranslationWeightedProduct : (by
  classical
  exact
    ∀ (k : Type) [Field k] (h m p : ℕ) (big : Bool),
      0 < h →
      (if big then CharP k 3 ∧ 59 * h ≤ m ∧ p ≤ m
       else CharP k 2 ∧ 24 * h < m ∧ p = 0) →
      let d := if big then 3 else 2
      let j := if big then 29 else 11
      let w := if big then 2 else 3
      let a := fun i : Fin d => if i.val = 0 then 1 else
        if big then (if i.val = 1 then 6 else 10) else 4
      let r := fun i : Fin d => if i.val = 0 then h + 1 else (2 * a i - 1) * h
      let s := (2 * j - 1) * h
      let K := (i : Fin d) → Fin (r i) → k
      let Z := Fin s → k
      let X := Fin d → Fin m → k
      let Y := (Fin m → k) × (Fin p → k)
      let T := Fin 2 → k
      ∀ (N E : Type) [AddCommGroup N] [Module k N] [FiniteDimensional k N]
        [AddCommGroup E] [Module k E] [FiniteDimensional k E]
        (L : N →ₗ[k] E) (inc : K →ₗ[k] N)
        (P : N →ₗ[k] X) (Q : Z →ₗ[k] Y)
        (V : ∀ i : Fin d, (Fin (r i) → k) →ₗ[k] (Fin m → k)),
        Function.Surjective L → LinearMap.ker L = LinearMap.range inc →
        (∀ x i, P (inc x) i = V i (x i)) →
        (∀ i x, (x ≠ 0 → (Finset.univ.filter (fun t => V i x t = 0)).card ≤ 2 * h * a i)) →
        (∀ z, (z ≠ 0 → (Finset.univ.filter (fun t => (Q z).1 t = 0)).card ≤ 2 * h * j)) →
        Function.Injective inc ∧ Function.Injective Q ∧
        ∃ (U : Submodule k X) (W : Submodule k Y)
          (f : (N × ↥U) ≃ₗ[k] (E × X)) (g : (Z × ↥W) ≃ₗ[k] Y),
          (∀ x u, f (x,u) = (L x, P x + u.val)) ∧
          (∀ z v, g (z,v) = Q z + v.val) ∧
          Module.finrank k (N × Z) = Module.finrank k E + (∑ i, r i) + s ∧
          Module.finrank k (T × ↥U) + (∑ i, r i) = d * m + 2 ∧
          Module.finrank k ↥W + s = m + p ∧
          ∀ (F : T → N → X → Y),
            (∀ (c : k) t x b,
              F (c ^ w • t) (c ^ w • x) (c ^ w • b) = c ^ (2*w) • F t x b) →
            let domain := (N × Z) × (T × ↥U) × ↥W
            let assemble := fun q : domain =>
              (q.2.1.1, f (q.1.1,q.2.1.2), g (q.1.2,q.2.2) + F q.2.1.1 q.1.1 q.2.1.2.val)
            let lift := fun b : T × (E × X) × Y =>
              let x := f.symm b.2.1
              let y := g.symm (b.2.2 - F b.1 x.1 x.2.val)
              ((x.1,y.1),(b.1,x.2),y.2)
            Function.LeftInverse lift assemble ∧ Function.RightInverse lift assemble ∧
            ∀ (q : domain) (c : k),
              assemble ((c ^ w • q.1.1,c ^ (2*w) • q.1.2), c ^ w • q.2.1,c ^ (2*w) • q.2.2) =
                (c ^ w • (assemble q).1, c ^ w • (assemble q).2.1, c ^ (2*w) • (assemble q).2.2)) := by
  classical
  intro k _ h m p big hh hb d j w a r s K Z X Y T
  intro N E _ _ _ _ _ _ L inc P Q V hL hker hP hV hQ
  have hj : 2 * h * j < m := by
    unfold j
    cases big <;> simp at hb ⊢ <;> omega
  have ha (i : Fin d) : 2 * h * a i < m := by
    have hi : a i ≤ j := by
      unfold a j
      split_ifs <;> decide
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hi) hj
  have hiP : Function.Injective (P.comp inc) := by
    apply (injective_iff_map_eq_zero _).2
    intro x hx
    change P (inc x) = 0 at hx
    funext i
    change x i = 0
    by_contra hn
    have hv : V i (x i) = 0 := by rw [← hP, hx]; rfl
    apply (ha i).not_ge
    simpa [hv] using hV i (x i) hn
  have hi : Function.Injective inc := fun _ _ e => hiP (congrArg P e)
  have hq : Function.Injective Q := by
    apply (injective_iff_map_eq_zero _).2
    intro z hz
    by_contra hn
    apply hj.not_ge
    simpa [hz] using hQ z hn
  obtain ⟨U, hu⟩ := (P.comp inc).range.exists_isCompl
  obtain ⟨W, hw⟩ := Q.range.exists_isCompl
  have hK : Module.finrank k K = ∑ i, r i := by
    simp [K, Module.finrank_pi_fintype]
  have hZ : Module.finrank k Z = s := by simp [Z]
  have hX : Module.finrank k X = d * m := by
    simp [X, Module.finrank_pi_fintype]
  have hY : Module.finrank k Y = m + p := by simp [Y, Module.finrank_prod]
  have hn := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hL, finrank_top, hker,
    LinearMap.finrank_range_of_inj hi, hK] at hn
  have du := Submodule.finrank_add_eq_of_isCompl hu
  rw [LinearMap.finrank_range_of_inj hiP, hK, hX] at du
  have dw := Submodule.finrank_add_eq_of_isCompl hw
  rw [LinearMap.finrank_range_of_inj hq, hZ, hY] at dw
  let A : N × U →ₗ[k] E × X :=
    (L.comp (LinearMap.fst k N U)).prod
      (P.comp (LinearMap.fst k N U) + U.subtype.comp (LinearMap.snd k N U))
  let B : Z × W →ₗ[k] Y :=
    Q.comp (LinearMap.fst k Z W) + W.subtype.comp (LinearMap.snd k Z W)
  have ia : Function.Injective A := by
    apply (injective_iff_map_eq_zero _).2
    rintro ⟨x,u⟩ he
    change (L x, P x + u.val) = (0,0) at he
    obtain ⟨hl, hp⟩ := Prod.mk.inj he
    have hx : x ∈ LinearMap.ker L := hl
    rw [hker] at hx
    obtain ⟨t, rfl⟩ := hx
    have ht : P (inc t) = 0 :=
      (Submodule.disjoint_def.mp hu.disjoint) (P (inc t)) ⟨t,rfl⟩
        (by rw [eq_neg_of_add_eq_zero_left hp]; exact U.neg_mem u.property)
    have et : t = 0 := hiP (ht.trans (map_zero (P.comp inc)).symm)
    rw [ht, zero_add] at hp
    exact Prod.ext (by change inc t = 0; rw [et, map_zero]) (Subtype.ext hp)
  have ib : Function.Injective B := by
    apply (injective_iff_map_eq_zero _).2
    rintro ⟨z,v⟩ he
    change Q z + v.val = 0 at he
    have hz : Q z = 0 :=
      (Submodule.disjoint_def.mp hw.disjoint) (Q z) ⟨z,rfl⟩
        (by rw [eq_neg_of_add_eq_zero_left he]; exact W.neg_mem v.property)
    rw [hz, zero_add] at he
    exact Prod.ext (hq (hz.trans (map_zero Q).symm)) (Subtype.ext he)
  have da : Module.finrank k (N × U) = Module.finrank k (E × X) := by
    rw [Module.finrank_prod, Module.finrank_prod, hX]
    omega
  have db : Module.finrank k (Z × W) = Module.finrank k Y := by
    rw [Module.finrank_prod, hZ, hY]
    exact dw
  let f := LinearEquiv.ofBijective A
    ⟨ia, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank da).mp ia⟩
  let g := LinearEquiv.ofBijective B
    ⟨ib, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank db).mp ib⟩
  refine ⟨hi, hq, U, W, f, g, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · rw [Module.finrank_prod, hZ, hn]
  · have ht : Module.finrank k T = 2 := by simp [T]
    rw [Module.finrank_prod, ht]
    omega
  · omega
  intro F hF domain assemble lift
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨x,z⟩,⟨t,u⟩,v⟩
    simp [lift, assemble]
  · rintro ⟨t,b,y⟩
    simp only [lift, assemble, Prod.mk.eta, LinearEquiv.apply_symm_apply, sub_add_cancel]
  · rintro ⟨⟨x,z⟩,⟨t,u⟩,v⟩ c
    change (c ^ w • t, f (c ^ w • (x,u)),
      g (c ^ (2*w) • (z,v)) + F (c ^ w • t) (c ^ w • x) (c ^ w • u.val)) =
      (c ^ w • t, c ^ w • f (x,u), c ^ (2*w) • (g (z,v) + F t x u.val))
    rw [map_smul, map_smul, hF, smul_add]
