import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.Ring.Parity

private theorem blockSign (r : ℕ) (q : Fin r → ℕ) (n : ℕ)
    (idx : (Σ i, Fin (q i)) ≃ Fin n)
    (emb : ((i : Fin r) → Equiv.Perm (Fin (q i))) →* Equiv.Perm (Fin n))
    (he : ∀ g i j, emb g (idx ⟨i,j⟩) = idx ⟨i,g i j⟩)
    (g : (i : Fin r) → Equiv.Perm (Fin (q i))) :
    Equiv.Perm.sign (emb g) = ∏ i, Equiv.Perm.sign (g i) := by
  classical
  have hs (i : Fin r) (p : Equiv.Perm (Fin (q i))) :
      Equiv.Perm.sign (emb (Pi.mulSingle i p)) = Equiv.Perm.sign p := by
    induction p using Equiv.Perm.swap_induction_on with
    | one => simp
    | swap_mul p x y h ih =>
      let a : Fin n := idx ⟨i,x⟩
      let b : Fin n := idx ⟨i,y⟩
      have hab : a ≠ b := by simpa [a,b] using h
      have hw : emb (Pi.mulSingle i (Equiv.swap x y)) = Equiv.swap a b := by
        ext k
        obtain ⟨⟨j,z⟩,rfl⟩ := idx.surjective k
        rw [he]
        by_cases hij : j = i
        · subst j
          rw [Pi.mulSingle_eq_same]
          by_cases hx : z = x
          · subst z; simp [a,b]
          by_cases hy : z = y
          · subst z; simp [a,b]
          rw [Equiv.swap_apply_of_ne_of_ne hx hy, Equiv.swap_apply_of_ne_of_ne] <;>
            simp [a,b,hx,hy]
        · rw [Pi.mulSingle_eq_of_ne hij,Equiv.swap_apply_of_ne_of_ne] <;> simp [a,b,hij]
      have heq : Pi.mulSingle i (Equiv.swap x y * p) =
          (Pi.mulSingle i (Equiv.swap x y) * Pi.mulSingle i p : (j : Fin r) → Equiv.Perm (Fin (q j))) := by
        funext j
        by_cases hj : j = i
        · subst j; simp
        simp [Pi.mulSingle_eq_of_ne hj]
      rw [heq, map_mul, hw, map_mul, ih, map_mul, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap h]
  have hp (s : Finset (Fin r)) :
      Equiv.Perm.sign (emb (fun i => if i ∈ s then g i else 1)) = ∏ i ∈ s, Equiv.Perm.sign (g i) := by
    induction s using Finset.induction_on with
    | empty =>
      simp [show (fun i => (1 : Equiv.Perm (Fin (q i)))) = (1 : (i : Fin r) → Equiv.Perm (Fin (q i))) from rfl]
    | @insert i s hi ih =>
      have heq : (fun j => if j ∈ insert i s then g j else 1) =
          Pi.mulSingle i (g i) * (fun j => if j ∈ s then g j else 1) := by
        funext j
        by_cases hj : j = i
        · subst j; simp [hi]
        simp [hj]
      rw [heq,map_mul,map_mul,hs,ih,Finset.prod_insert hi]
  simpa using hp Finset.univ

private theorem blockTensor : (∀ (E : Type) [Field E] [CharZero E]
      (r : ℕ) (q : Fin r → ℕ),
      let n := ∑ i, q i
      let I := Fin r
      let J := fun i : I => Fin (q i)
      let G := (i : I) → Equiv.Perm (J i)
      let S := Equiv.Perm (Fin n)
      let chi := fun g : G => ∏ i, (((Equiv.Perm.sign (g i) : ℤˣ) : ℤ) : E)
      let sign := fun h : S => (((Equiv.Perm.sign h : ℤˣ) : ℤ) : E)
      ∀ (emb : G →* S), (∀ g, sign (emb g) = chi g) →
         ∀ (Γ H L : Type) [Group Γ]
           [AddCommGroup H] [Module E H] [AddCommGroup L] [Module E L]
           (R : Γ →* Module.End E H) (A : G →* Module.End E H)
           (B : S →* Module.End E L) (tr : L ≃ₗ[E] E),
           ((∀ g h x, R g (A h x) = A h (R g x)) →
            (∀ h x, tr x = sign h * tr (B h x)) →
            let T := TensorProduct E H L
            let act := fun h : G => TensorProduct.map (A h) (B (emb h))
            let move := fun g : Γ => TensorProduct.map (R g) (LinearMap.id : L →ₗ[E] L)
            let fix := Submodule.span E {x : T | ∀ h, act h x = x}
            let alt := Submodule.span E {x : H | ∀ h, A h x = chi h • x}
            let read := (TensorProduct.rid E H).toLinearMap.comp
              (TensorProduct.map (LinearMap.id : H →ₗ[E] H) tr.toLinearMap)
            (∃ e : ↥fix ≃ₗ[E] ↥alt,
              (∀ x, (e x).val = read x.val) ∧
              (∀ g x, (x ∈ fix → move g x ∈ fix ∧ read (move g x) = R g (read x))) ∧
              (∀ g x, (x ∈ alt → R g x ∈ alt))))) := by
  intro E _ _ r q n I J G S chi sign emb hsign Γ H L _ _ _ _ _ R A B tr hcomm htr
    T act move fix alt read
  let e : T ≃ₗ[E] H := (TensorProduct.congr (LinearEquiv.refl E H) tr).trans
    (TensorProduct.rid E H)
  have hread (x : T) : e x = read x := rfl
  have hfix (x : T) : x ∈ fix ↔ ∀ h, act h x = x := by
    refine ⟨fun hx h => ?_, fun hx => Submodule.subset_span hx⟩
    refine Submodule.span_induction (p := fun y _ => act h y = y) ?_ ?_ ?_ ?_ hx
    · exact fun y hy => hy h
    · exact map_zero _
    · intro y z _ _ hy hz
      rw [map_add, hy, hz]
    · intro a y _ hy
      rw [map_smul, hy]
  have halt (x : H) : x ∈ alt ↔ ∀ h, A h x = chi h • x := by
    refine ⟨fun hx h => ?_, fun hx => Submodule.subset_span hx⟩
    refine Submodule.span_induction (p := fun y _ => A h y = chi h • y) ?_ ?_ ?_ ?_ hx
    · exact fun y hy => hy h
    · rw [map_zero, smul_zero]
    · intro y z _ _ hy hz
      rw [map_add, hy, hz, smul_add]
    · intro a y _ hy
      rw [map_smul, hy, smul_comm]
  have hact (h : G) (x : T) : A h (e x) = chi h • e (act h x) := by
    induction x using TensorProduct.inductionOn
    · rename_i y z
      change A h (tr z • y) = chi h • (tr (B (emb h) z) • A h y)
      rw [map_smul, smul_smul, ← hsign, ← htr]
    · rename_i x y hx hy
      rw [map_add, map_add, hx, hy, map_add, map_add, smul_add]
  have hmem (x : T) : e x ∈ alt ↔ x ∈ fix := by
    rw [halt, hfix]
    refine forall_congr' fun h => ?_
    have hn : chi h ≠ 0 := by
      intro hz
      have he := htr (emb h) (tr.symm 1)
      rw [tr.apply_symm_apply, hsign, hz, zero_mul] at he
      exact one_ne_zero he
    rw [hact, smul_right_inj hn, e.injective.eq_iff]
  have he : fix.map e.toLinearMap = alt := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [hmem]
    exact ⟨fun ⟨z,hz,he⟩ => (e.injective he) ▸ hz, fun hx => ⟨x,hx,rfl⟩⟩
  have hr (g : Γ) (x : T) : e (move g x) = R g (e x) := by
    induction x using TensorProduct.inductionOn
    · rename_i y z
      change tr z • R g y = R g (tr z • y)
      rw [map_smul]
    · rename_i x y hx hy
      rw [map_add, map_add, hx, hy, map_add, map_add]
  have ha (g : Γ) (x : H) (hx : x ∈ alt) : R g x ∈ alt := by
    refine (halt _).mpr fun h => ?_
    rw [← hcomm, (halt x).mp hx h, map_smul]
  refine ⟨e.ofSubmodules fix alt he, fun x => hread _, ?_, ha⟩
  intro g x hx
  refine ⟨(hmem _).mp ?_, hr g x⟩
  rw [hr]
  exact ha g _ ((hmem _).mpr hx)

private theorem blockAlt : (∀ (E : Type) [Field E] [CharZero E] (r : ℕ) (q : Fin r → ℕ),
    let I := Fin r
    let J := fun i : I => Fin (q i)
    let G := (i : I) → Equiv.Perm (J i)
    let chi := fun g : G => ∏ i, (((Equiv.Perm.sign (g i) : ℤˣ) : ℤ) : E)
    ∀ (H : Type) [AddCommGroup H] [Module E H] (A : G →* Module.End E H),
      let alt := Submodule.span E {x : H | ∀ h, A h x = chi h • x}
      ∀ (t d : ℕ),
        let word := (i : I) → J i → Fin d
        let inc := (i : I) → {u : J i → Fin d // StrictMono u}
        ∀ basis : H ≃ₗ[E] (Fin t → word → E),
          ((∀ g x j w, basis (A g x) j w = basis x j (fun i => w i ∘ g i)) →
           (∃ e : ↥alt ≃ₗ[E] (Fin t → inc → E),
             ∀ x j w, e x j w = basis x.val j (fun i => (w i).val)) ∧
           Module.finrank E ↥alt = t * ∏ i, Nat.choose d (q i))) := by
  classical
  intro E _ _ r q I J G chi H _ _ A alt t d word inc basis hb
  have c1 : chi 1 = 1 := by simp [chi, show ∀ i : I, (1 : G) i = 1 from fun i => rfl]
  have cm (g h : G) : chi (g * h) = chi g * chi h := by
    simp [chi, show ∀ i : I, (g * h) i = g i * h i from fun i => rfl, Finset.prod_mul_distrib]
  have ci (g : G) : chi g⁻¹ = chi g := by
    simp only [chi, show ∀ i : I, (g⁻¹) i = (g i)⁻¹ from fun i => rfl, Equiv.Perm.sign_inv]
  let rep : inc → word := fun w i => (w i).val
  have inj : Function.Injective rep := by
    intro s t h
    exact funext fun i => Subtype.ext (congrFun h i)
  have eig (x : alt) (h : G) : A h x.val = chi h • x.val := by
    refine Submodule.span_induction (s := {y : H | ∀ h, A h y = chi h • y}) (R := E) (p := fun y _ => A h y = chi h • y)
      (fun _ hy => hy h) (by simp) ?_ ?_ x.property
    · intro y z _ _ a b
      rw [map_add, a, b, smul_add]
    · intro a y _ hy
      rw [map_smul, hy, smul_comm]
  have perm (x : alt) (j : Fin t) (w : word) (g : G) :
      basis x.val j (fun i => w i ∘ g i) = chi g * basis x.val j w := by
    rw [← hb, eig, map_smul]
    rfl
  let ev : alt →ₗ[E] (Fin t → inc → E) :=
    { toFun := fun x j w => basis x.val j (rep w)
      map_add' := by
        intro x y
        funext j w
        simp
      map_smul' := by
        intro a x
        funext j w
        simp }
  have ei : Function.Injective ev := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    apply Subtype.ext
    apply basis.injective
    rw [Submodule.coe_zero, map_zero]
    funext j w
    change basis x.val j w = 0
    by_cases h : ∀ i, Function.Injective (w i)
    · let g : G := fun i => Tuple.sort (w i)
      let s : inc := fun i => ⟨w i ∘ g i, (Tuple.monotone_sort (w i)).strictMono_of_injective
        ((h i).comp (g i).injective)⟩
      have hz : basis x.val j (rep s) = 0 := congrFun (congrFun hx j) s
      have he : (fun i => rep s i ∘ g⁻¹ i) = w := by
        funext i a
        change w i (g i ((g i)⁻¹ a)) = _
        simp
      have ha := perm x j (rep s) g⁻¹
      rwa [he, hz, mul_zero] at ha
    · obtain ⟨i, hi⟩ := not_forall.mp h
      unfold Function.Injective at hi
      push Not at hi
      obtain ⟨a, b, hab, hne⟩ := hi
      let g : G := Pi.mulSingle (M := fun i => Equiv.Perm (J i)) i (Equiv.swap a b)
      have hchi : chi g = -1 := by
        unfold chi
        rw [Fintype.prod_eq_single i]
        · simp [g, Equiv.Perm.sign_swap hne]
        · intro i' hi'
          simp [g, Pi.mulSingle_eq_of_ne hi']
      have he : (fun i => w i ∘ g i) = w := by
        funext k
        by_cases hki : k = i
        · subst k
          unfold g
          rw [Pi.mulSingle_eq_same]
          funext u
          simp only [Function.comp_apply, Equiv.swap_apply_def]
          split_ifs with h h
          · rw [h, hab]
          · rw [h, hab]
          · rfl
        · unfold g
          rw [Pi.mulSingle_eq_of_ne hki]
          rfl
      have h' := perm x j w g
      rw [he, hchi, neg_one_mul] at h'
      exact neg_eq_self.mp h'.symm
  have es : Function.Surjective ev := by
    intro y
    let v : Fin t → word → E := fun j => Function.extend rep (y j) 0
    let a := basis.symm v
    let x := ∑ g : G, chi g • A g a
    have hx : x ∈ alt := by
      apply Submodule.subset_span
      intro h
      unfold x
      rw [map_sum, Finset.smul_sum, ← Equiv.sum_comp (Equiv.mulLeft h)
        (fun g => chi h • chi g • A g a)]
      apply Finset.sum_congr rfl
      intro g _
      change A h (chi g • A g a) = chi h • chi (h * g) • A (h * g) a
      have he : chi h * chi (h * g) = chi g := by
        rw [← ci h, ← cm, inv_mul_cancel_left]
      rw [map_smul, smul_smul, he, map_mul, mul_apply_eq_comp]
    refine ⟨⟨x, hx⟩, ?_⟩
    funext j s
    change basis x j (rep s) = y j s
    simp only [x, map_sum, Finset.sum_apply, map_smul, Pi.smul_apply, hb, a,
      LinearEquiv.apply_symm_apply, smul_eq_mul]
    rw [Fintype.sum_eq_single (1 : G)]
    · rw [c1, one_mul]
      exact inj.extend_apply (y j) 0 s
    · intro g hg
      have hout : ¬ ∃ u, rep u = fun i => rep s i ∘ g i := by
        rintro ⟨u, hu⟩
        apply hg
        funext i
        have hm : Monotone (rep s i ∘ g i) := by
          rw [← show rep u i = rep s i ∘ g i from congrFun hu i]
          exact (u i).property.monotone
        have hc := Tuple.unique_monotone (τ := 1) hm (s i).property.monotone
        exact Equiv.ext fun b => (s i).property.injective (congrFun hc b)
      unfold v
      rw [Function.extend_apply' _ _ _ hout]
      exact mul_zero _
  let e := LinearEquiv.ofBijective ev ⟨ei, es⟩
  refine ⟨⟨e, fun _ _ _ => rfl⟩, ?_⟩
  have card (i : I) : Fintype.card {u : J i → Fin d // StrictMono u} = Nat.choose d (q i) := by
    let f : {u : J i → Fin d // StrictMono u} ≃ {s : Finset (Fin d) // s.card = q i} :=
      { toFun := fun u => ⟨Finset.univ.image u.val, by
          rw [Finset.card_image_of_injective _ u.property.injective, Finset.card_univ]
          exact Fintype.card_fin _⟩
        invFun := fun s => ⟨s.val.orderEmbOfFin s.property, (s.val.orderEmbOfFin s.property).strictMono⟩
        left_inv := fun u => Subtype.ext (Finset.orderEmbOfFin_unique _
          (fun a => Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩) u.property).symm
        right_inv := fun s => Subtype.ext (Finset.image_orderEmbOfFin_univ s.val s.property) }
    rw [Fintype.card_congr f, Fintype.card_finset_len, Fintype.card_fin]
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  simp only [Module.finrank_pi, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  unfold inc
  rw [Fintype.card_pi]
  simp only [card]
  rfl

theorem Conjectures.LanglandsBridges.BlockCollisionQuadraticHeckeExterior : (by
  classical
  exact
    ∀ (E : Type) [Field E] [CharZero E]
      (r : ℕ) (q : Fin r → ℕ), 1 ≤ r → (∀ i, 5 ≤ q i) →
      let n := ∑ i, q i
      let N := if Even n then n else n+1
      let I := Fin r
      let J := fun i : I => Fin (q i)
      let G := (i : I) → Equiv.Perm (J i)
      let S := Equiv.Perm (Fin n)
      let chi := fun g : G => ∏ i, (((Equiv.Perm.sign (g i) : ℤˣ) : ℤ) : E)
      let sign := fun h : S => (((Equiv.Perm.sign h : ℤˣ) : ℤ) : E)
      n ≤ N ∧ N ≤ n+1 ∧ N = 2 * (N/2) ∧
      ∀ (idx : (Σ i : I, J i) ≃ Fin n) (emb : G →* S),
        ((∀ g i j, emb g (idx ⟨i,j⟩) = idx ⟨i,g i j⟩) →
         (∀ g, sign (emb g) = chi g) ∧
         ∀ (Γ H L : Type) [Group Γ]
           [AddCommGroup H] [Module E H] [AddCommGroup L] [Module E L]
           (R : Γ →* Module.End E H) (A : G →* Module.End E H)
           (B : S →* Module.End E L) (tr : L ≃ₗ[E] E),
           ((∀ g h x, R g (A h x) = A h (R g x)) →
            (∀ h x, tr x = sign h * tr (B h x)) →
            let T := TensorProduct E H L
            let act := fun h : G => TensorProduct.map (A h) (B (emb h))
            let move := fun g : Γ => TensorProduct.map (R g) (LinearMap.id : L →ₗ[E] L)
            let fix := Submodule.span E {x : T | ∀ h, act h x = x}
            let alt := Submodule.span E {x : H | ∀ h, A h x = chi h • x}
            let read := (TensorProduct.rid E H).toLinearMap.comp
              (TensorProduct.map (LinearMap.id : H →ₗ[E] H) tr.toLinearMap)
            (∃ e : ↥fix ≃ₗ[E] ↥alt,
              (∀ x, (e x).val = read x.val) ∧
              (∀ g x, (x ∈ fix → move g x ∈ fix ∧ read (move g x) = R g (read x))) ∧
              (∀ g x, (x ∈ alt → R g x ∈ alt))) ∧
            ∀ (t d : ℕ),
              let word := (i : I) → J i → Fin d
              let inc := (i : I) → {u : J i → Fin d // StrictMono u}
              ∀ basis : H ≃ₗ[E] (Fin t → word → E),
                ((∀ g x j w, basis (A g x) j w =
                    basis x j (fun i => w i ∘ g i)) →
                 (∃ e : ↥fix ≃ₗ[E] (Fin t → inc → E),
                   ∀ x j w, e x j w = basis (read x.val) j (fun i => (w i).val)) ∧
                 Module.finrank E ↥fix = t * ∏ i, Nat.choose d (q i))))) := by
  classical
  intro E _ _ r q _ _ n N I J G S chi sign
  have hn : n ≤ N ∧ N ≤ n+1 ∧ N = 2 * (N/2) := by
    unfold N
    split <;> simp only [Nat.even_iff] at * <;> omega
  refine ⟨hn.1, hn.2.1, hn.2.2, ?_⟩
  intro idx emb he
  have hsg (g : G) : sign (emb g) = chi g := by
    unfold sign chi
    rw [blockSign r q n idx emb he g]
    simp
    rfl
  refine ⟨hsg, ?_⟩
  intro Γ H L _ _ _ _ _ R A B tr hcomm htr T act move fix alt read
  have et := blockTensor E r q emb hsg Γ H L R A B tr hcomm htr
  refine ⟨et, ?_⟩
  obtain ⟨e,he',_⟩ := et
  intro t d word inc basis hb
  obtain ⟨⟨a,ha⟩,hd⟩ := blockAlt E r q H A t d basis hb
  refine ⟨⟨e.trans a, ?_⟩, e.finrank_eq.trans hd⟩
  intro x j w
  rw [LinearEquiv.trans_apply, ha, he']
