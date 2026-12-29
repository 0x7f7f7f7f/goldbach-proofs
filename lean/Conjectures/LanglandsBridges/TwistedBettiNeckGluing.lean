import Mathlib

theorem Conjectures.LanglandsBridges.TwistedBettiNeckGluing : (by
  classical
  exact
    ∀ (V R K D : Type) [Fintype V] [Fintype R] [Group K] [Group D]
      (ρ : D →* MulAut K) (s t : R → V) (d : R → D)
      (gen : V → ℕ) (order : V → List R),
      (∀ e, s e ≠ t e) →
      (∀ v, (order v).Nodup ∧ ∀ e, (e ∈ order v ↔ s e = v ∨ t e = v)) →
      let G := K × D
      let mul := fun x y : G => ((x.1 * ρ x.2 y.1, x.2 * y.2) : G)
      let inv := fun x : G => ((ρ x.2⁻¹ x.1⁻¹, x.2⁻¹) : G)
      let move := fun (a b : K) (x : G) => mul (mul (a,1) x) (b⁻¹,1)
      let H := (v : V) → Fin (gen v) → G
      let L := (v : V) → Fin (gen v) → K
      let A := (H × H) × (R → G) × (R → G)
      let B := (L × L) × (R → K) × (R → K) × (R → K)
      let plus := fun (x : A) (e : R) =>
        mul (mul (x.2.2 e) (inv (x.2.1 e))) (inv (x.2.2 e))
      let glob := fun x : A =>
        (∀ v i, (x.1.1 v i).2 = 1 ∧ (x.1.2 v i).2 = 1) ∧
        (∀ e, (x.2.1 e).2 = 1 ∧ (x.2.2 e).2 = d e) ∧
        (∀ v, (List.ofFn (fun i : Fin (gen v) =>
          let a := x.1.1 v i
          let b := x.1.2 v i
          mul (mul (mul a b) (inv a)) (inv b)) ++
          (order v).map (fun e => if s e = v then x.2.1 e else plus x e)).foldl
            mul (1,1) = (1,1))
      let loc := fun y : B =>
        (∀ e, y.2.2.1 e = y.2.2.2 e * ρ (d e) (y.2.1 e)⁻¹ * (y.2.2.2 e)⁻¹) ∧
        (∀ v, (List.ofFn (fun i : Fin (gen v) =>
          let a := y.1.1 v i
          let b := y.1.2 v i
          a * b * a⁻¹ * b⁻¹) ++
          (order v).map (fun e => if s e = v then y.2.1 e else y.2.2.1 e)).prod = 1)
      let homG := fun (x y : A) (a : V → K) =>
        (∀ v i, y.1.1 v i = move (a v) (a v) (x.1.1 v i) ∧
          y.1.2 v i = move (a v) (a v) (x.1.2 v i)) ∧
        (∀ e, y.2.1 e = move (a (s e)) (a (s e)) (x.2.1 e) ∧
          y.2.2 e = move (a (t e)) (a (s e)) (x.2.2 e))
      let homL := fun (x y : B) (a : V → K) =>
        (∀ v i, y.1.1 v i = a v * x.1.1 v i * (a v)⁻¹ ∧
          y.1.2 v i = a v * x.1.2 v i * (a v)⁻¹) ∧
        (∀ e, y.2.1 e = a (s e) * x.2.1 e * (a (s e))⁻¹ ∧
          y.2.2.1 e = a (t e) * x.2.2.1 e * (a (t e))⁻¹ ∧
          y.2.2.2 e = a (t e) * x.2.2.2 e * ρ (d e) (a (s e))⁻¹)
      ∃ F : {x : A // glob x} ≃ {y : B // loc y},
        (∀ x : {g : A // glob g},
          let g := x.val
          let l := (F x).val
          (∀ v i, l.1.1 v i = (g.1.1 v i).1 ∧ l.1.2 v i = (g.1.2 v i).1) ∧
          (∀ e, l.2.1 e = (g.2.1 e).1 ∧ l.2.2.1 e = (plus g e).1 ∧
            l.2.2.2 e = (g.2.2 e).1)) ∧
        (∀ (x y : {g : A // glob g}) a, (homG x.val y.val a ↔ homL (F x).val (F y).val a)) ∧
        (∀ x : {g : A // glob g},
          let l := (F x).val
          ((∀ e, (x.val.2.1 e).1 = 1) ↔ (∀ e, l.2.1 e = 1 ∧ l.2.2.1 e = 1)) ∧
          (∀ n : ℕ, 0 < n →
            ((∃ φ : R → (Multiplicative (ZMod n) →* K),
              ∀ e, φ e (Multiplicative.ofAdd (1 : ZMod n)) = (x.val.2.1 e).1) ↔
             (∀ e, (l.2.1 e) ^ n = 1 ∧ (l.2.2.1 e) ^ n = 1))))) := by
  classical
  intro V R K D _ _ _ _ ρ s t d gen order _ _ G mul inv move H L A B plus glob loc homG homL
  let pack : B → A := fun y =>
    ((fun v i => (y.1.1 v i, 1), fun v i => (y.1.2 v i, 1)),
     (fun e => (y.2.1 e, 1)), fun e => (y.2.2.2 e, d e))
  let cut : A → B := fun x =>
    ((fun v i => (x.1.1 v i).1, fun v i => (x.1.2 v i).1),
     (fun e => (x.2.1 e).1), (fun e => (plus x e).1), fun e => (x.2.2 e).1)
  let matchEdge := fun y : B =>
    ∀ e, y.2.2.1 e = y.2.2.2 e * ρ (d e) (y.2.1 e)⁻¹ * (y.2.2.2 e)⁻¹

  have id_symm (a : K) : (1 : MulAut K).symm a = a := rfl

  -- Transport of the reversed loop across a neck.
  have transport (y : B) (e : R) :
      plus (pack y) e = (y.2.2.2 e * ρ (d e) (y.2.1 e)⁻¹ * (y.2.2.2 e)⁻¹, 1) := by
    simp [plus, pack, mul, inv, id_symm]
  have recover (x : A) (hx : glob x) : pack (cut x) = x := by
    obtain ⟨hh, he, _⟩ := hx
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · funext v i
      exact Prod.ext rfl (hh v i).1.symm
    · funext v i
      exact Prod.ext rfl (hh v i).2.symm
    · funext e
      exact Prod.ext rfl (he e).1.symm
    · funext e
      exact Prod.ext rfl (he e).2.symm
  have compatible (x : A) (hx : glob x) : matchEdge (cut x) := by
    intro e
    have h := transport (cut x) e
    rw [recover x hx] at h
    exact congrArg Prod.fst h

  -- Products of loops in the kernel keep the given order of the word.
  let embed := fun a : K => ((a, (1 : D)) : G)
  have fold (l : List K) (a : K) :
      (l.map embed).foldl mul (embed a) = embed (a * l.prod) := by
    induction l generalizing a with
    | nil => simp
    | cons b l ih =>
      rw [List.map_cons, List.foldl_cons, List.prod_cons,
          show mul (embed a) (embed b) = embed (a * b) by simp [mul, embed],
          ih, mul_assoc]
  have equations (y : B) (hy : matchEdge y) : glob (pack y) ↔ loc y := by
    have hp (e : R) : plus (pack y) e = embed (y.2.2.1 e) := by
      rw [transport, ← hy e]
    have hw (v : V) :
        (List.ofFn (fun i : Fin (gen v) =>
          let a := (pack y).1.1 v i
          let b := (pack y).1.2 v i
          mul (mul (mul a b) (inv a)) (inv b)) ++
          (order v).map (fun e => if s e = v then (pack y).2.1 e else plus (pack y) e)).foldl
            mul (1,1) = (1,1) ↔
        (List.ofFn (fun i : Fin (gen v) =>
          let a := y.1.1 v i
          let b := y.1.2 v i
          a * b * a⁻¹ * b⁻¹) ++
          (order v).map (fun e => if s e = v then y.2.1 e else y.2.2.1 e)).prod = 1 := by
      have h := fold (List.ofFn (fun i : Fin (gen v) =>
        y.1.1 v i * y.1.2 v i * (y.1.1 v i)⁻¹ * (y.1.2 v i)⁻¹) ++
        (order v).map (fun e => if s e = v then y.2.1 e else y.2.2.1 e)) 1
      simp only [List.map_append, List.map_ofFn, List.map_map, Function.comp_def,
        apply_ite embed, one_mul] at h
      simp only [hp]
      simp [pack, mul, inv, embed, id_symm] at h ⊢
      rw [h]
      simp [G, Prod.mk.injEq]
    exact ⟨fun h => ⟨hy, fun v => (hw v).mp (h.2.2 v)⟩,
      fun h => ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun v => (hw v).mpr (h.2 v)⟩⟩

  let F : {x : A // glob x} ≃ {y : B // loc y} :=
    { toFun := fun x => ⟨cut x.val, (equations _ (compatible _ x.property)).mp
        (by rw [recover _ x.property]; exact x.property)⟩
      invFun := fun y => ⟨pack y.val, (equations _ y.property.1).mpr y.property⟩
      left_inv := fun x => Subtype.ext (recover _ x.property)
      right_inv := by
        intro y
        apply Subtype.ext
        change cut (pack y.val) = y.val
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
        funext e
        exact (congrArg Prod.fst (transport y.val e)).trans (y.property.1 e).symm }
  refine ⟨F, fun _ => ⟨fun _ _ => ⟨rfl,rfl⟩, fun _ => ⟨rfl,rfl,rfl⟩⟩, ?_, ?_⟩
  · intro x y a
    -- Express both global objects in the coordinates of the local pieces.
    change homG x.val y.val a ↔ homL (cut x.val) (cut y.val) a
    suffices h : homG (pack (cut x.val)) (pack (cut y.val)) a ↔
        homL (cut x.val) (cut y.val) a by
      rwa [recover _ x.property, recover _ y.property] at h
    have natural (l m : B) (hl : matchEdge l) (hm : matchEdge m) :
        homG (pack l) (pack m) a ↔ homL l m a := by
      simp [homG, homL, pack, move, mul, G, Prod.mk.injEq]
      intro _
      constructor
      · intro he e
        refine ⟨(he e).1, ?_, (he e).2⟩
        rw [hm e, hl e, (he e).1, (he e).2]
        simp only [map_inv, map_mul, mul_inv_rev, inv_inv]
        group
      · exact fun h e => ⟨(h e).1, (h e).2.2⟩
    exact natural _ _ (compatible _ x.property) (compatible _ y.property)
  · intro x
    let y := cut x.val
    have hy : matchEdge y := compatible _ x.property
    constructor
    · change (∀ e, y.2.1 e = 1) ↔ (∀ e, y.2.1 e = 1 ∧ y.2.2.1 e = 1)
      exact ⟨fun h e => ⟨h e, by rw [hy e, h e]; simp⟩, fun h e => (h e).1⟩
    · intro n hn
      let : NeZero n := ⟨hn.ne'⟩
      change (∃ φ : R → (Multiplicative (ZMod n) →* K),
        ∀ e, φ e (Multiplicative.ofAdd (1 : ZMod n)) = y.2.1 e) ↔
        (∀ e, (y.2.1 e) ^ n = 1 ∧ (y.2.2.1 e) ^ n = 1)
      constructor
      · rintro ⟨φ, hφ⟩ e
        have h : (y.2.1 e) ^ n = 1 := by
          rw [← hφ e, ← map_pow]
          have hz : Multiplicative.ofAdd (1 : ZMod n) ^ n = 1 := by
            change Multiplicative.ofAdd (n • (1 : ZMod n)) = 1
            rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
            rfl
          rw [hz, map_one]
        refine ⟨h, ?_⟩
        rw [hy e, conj_pow, ← map_pow, inv_pow, h]
        simp
      · intro h
        let φ : R → (Multiplicative (ZMod n) →* K) := fun e =>
          { toFun := fun z => y.2.1 e ^ z.toAdd.val
            map_one' := by
              change y.2.1 e ^ (0 : ZMod n).val = 1
              rw [ZMod.val_zero, pow_zero]
            map_mul' := by
              intro a b
              change y.2.1 e ^ (a.toAdd + b.toAdd).val = _
              rw [ZMod.val_add, ← pow_eq_pow_mod _ (h e).1, pow_add] }
        refine ⟨φ, fun e => ?_⟩
        change y.2.1 e ^ (1 : ZMod n).val = _
        rw [ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod _ (h e).1, pow_one]
