import Mathlib

theorem quadPairSignHelper {E I F : Type} [Field E] [CharZero E] [Fintype I] [DecidableEq I]
    [AddCommGroup F] [Module E F] (e : F ≃ₗ[E] E) (qq : I → Module.End E F)
    (hq : ∀ i x, qq i x = -x) :
    ∀ (Z B : Type) [Group Z] [AddCommGroup B] [Module E B] (r : I → ℕ),
            let J := (i : I) → Fin (r i) × Fin (r i)
            let Y := J → E
            let sw := fun (i : I) (x : J) => Function.update x i (x i).swap
            ∀ (ρ : Z →* Module.End E B) (σ : Z →* Module.End E Y),
              let sign := fun x : Y => ∀ i j, x (sw i j) = -x j
              let W := Submodule.span E {x : Y | sign x}
              let hom := fun f : B →ₗ[E] Y =>
                ∀ z u, f (ρ z u) = σ z (f u)
              let target := Submodule.span E {f : B →ₗ[E] Y |
                hom f ∧ ∀ u, f u ∈ W}
              let source := Submodule.span E {f : B →ₗ[E] (J → F) |
                (∀ z u (l : Module.Dual E F),
                  (fun j => l (f (ρ z u) j)) = σ z (fun j => l (f u j))) ∧
                ∀ i u j, qq i (f u (sw i j)) = f u j}
              let J' := {x : J // ∀ i, (x i).1 < (x i).2}
              (∃ ext : ↥W ≃ₗ[E] (J' → E), ∀ x j, ext x j = x.val j.val) ∧
              ∃ iso : ↥source ≃ₗ[E] ↥target,
                ∀ f u j, (iso f).val u j = e (f.val u j) := by
  intro Z B _ _ _ r J Y sw ρ σ sign W hom target source J'
  -- W is exactly the set of sign vectors
  have hWsign : ∀ x : Y, x ∈ W ↔ sign x := by
    intro x
    constructor
    · intro hx
      induction hx using Submodule.span_induction with
      | mem x hx => exact hx
      | zero =>
        intro i j
        show (0 : E) = -0
        exact neg_zero.symm
      | add x y _ _ hx hy =>
        intro i j
        show (x + y) (sw i j) = -((x + y) j)
        rw [Pi.add_apply, Pi.add_apply, hx i j, hy i j, neg_add]
      | smul c x _ hx =>
        intro i j
        show (c • x) (sw i j) = -((c • x) j)
        rw [Pi.smul_apply, Pi.smul_apply, hx i j, smul_neg]
    · intro hx
      exact Submodule.subset_span hx
  -- sign factor and normal form, coordinatewise
  let fc : (i : I) → Fin (r i) × Fin (r i) → E := fun _ t =>
    if t.1 < t.2 then 1 else if t.2 < t.1 then -1 else 0
  let nc : (i : I) → Fin (r i) × Fin (r i) → Fin (r i) × Fin (r i) := fun _ t =>
    if t.1 ≤ t.2 then t else t.swap
  let eps : J → E := fun j => ∏ i, fc i (j i)
  let nrm : J → J := fun j i => nc i (j i)
  have fc_swap : ∀ i (t : Fin (r i) × Fin (r i)), fc i t.swap = - fc i t := by
    intro i t
    simp only [fc, Prod.fst_swap, Prod.snd_swap]
    rcases lt_trichotomy t.1 t.2 with h | h | h
    · simp [h, not_lt.mpr h.le]
    · simp [h]
    · simp [h, not_lt.mpr h.le]
  have nc_swap : ∀ i (t : Fin (r i) × Fin (r i)), nc i t.swap = nc i t := by
    intro i t
    simp only [nc, Prod.fst_swap, Prod.snd_swap]
    rcases lt_trichotomy t.1 t.2 with h | h | h
    · rw [if_neg (not_le.mpr h), if_pos h.le, Prod.swap_swap]
    · have hts : t.swap = t := Prod.ext h.symm h
      rw [if_pos h.ge, if_pos h.le, hts]
    · rw [if_pos h.le, if_neg (not_le.mpr h)]
  have eps_sw : ∀ i j, eps (sw i j) = - eps j := by
    intro i j
    show ∏ i', fc i' (sw i j i') = -(∏ i', fc i' (j i'))
    rw [← Finset.mul_prod_erase Finset.univ (fun i' => fc i' (sw i j i')) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun i' => fc i' (j i')) (Finset.mem_univ i)]
    have h1 : sw i j i = (j i).swap := Function.update_self _ _ _
    have h2 : ∀ i' ∈ Finset.univ.erase i, fc i' (sw i j i') = fc i' (j i') := by
      intro i' hi'
      have h3 : sw i j i' = j i' := Function.update_of_ne (Finset.ne_of_mem_erase hi') _ _
      rw [h3]
    rw [Finset.prod_congr rfl h2, h1, fc_swap, neg_mul]
  have nrm_sw : ∀ i j, nrm (sw i j) = nrm j := by
    intro i j
    funext i'
    show nc i' (sw i j i') = nc i' (j i')
    by_cases h : i' = i
    · subst h
      have h1 : sw i' j i' = (j i').swap := Function.update_self _ _ _
      rw [h1, nc_swap]
    · have h3 : sw i j i' = j i' := Function.update_of_ne h _ _
      rw [h3]
  have eps_good : ∀ j : J, (∀ i, (j i).1 < (j i).2) → eps j = 1 := by
    intro j hj
    show ∏ i, fc i (j i) = 1
    exact Finset.prod_eq_one (fun i _ => if_pos (hj i))
  have nrm_good : ∀ j : J, (∀ i, (j i).1 < (j i).2) → nrm j = j := by
    intro j hj
    funext i
    show (if (j i).1 ≤ (j i).2 then j i else (j i).swap) = j i
    exact if_pos (hj i).le
  -- a sign vector vanishing on J' vanishes
  have hinj : ∀ x : Y, sign x → (∀ j : J', x j.val = 0) → x = 0 := by
    intro x hx h0
    have key : ∀ N : ℕ, ∀ j : J,
        (Finset.univ.filter (fun i => (j i).2 < (j i).1)).card = N → x j = 0 := by
      intro N
      induction N with
      | zero =>
        intro j hj
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hj
        by_cases hall : ∀ i, (j i).1 < (j i).2
        · exact h0 ⟨j, hall⟩
        · push_neg at hall
          obtain ⟨i, hi⟩ := hall
          have heq : (j i).1 = (j i).2 := le_antisymm (not_lt.mp (hj (Finset.mem_univ i))) hi
          have hsw : sw i j = j := by
            show Function.update j i (j i).swap = j
            have hts : (j i).swap = j i := Prod.ext heq.symm heq
            rw [hts, Function.update_eq_self]
          have hxj := hx i j
          rw [hsw] at hxj
          have h2 : (2 : E) * x j = 0 := by linear_combination hxj
          exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
      | succ N ih =>
        intro j hj
        have hne : (Finset.univ.filter (fun i => (j i).2 < (j i).1)).Nonempty := by
          rw [← Finset.card_pos, hj]
          omega
        obtain ⟨i, hi⟩ := hne
        have hi' : (j i).2 < (j i).1 := (Finset.mem_filter.mp hi).2
        have hcount : (Finset.univ.filter (fun i' => (sw i j i').2 < (sw i j i').1)) =
            (Finset.univ.filter (fun i' => (j i').2 < (j i').1)).erase i := by
          ext i'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          by_cases h : i' = i
          · subst h
            have h1 : sw i' j i' = (j i').swap := Function.update_self _ _ _
            rw [h1, Prod.fst_swap, Prod.snd_swap]
            simp only [ne_eq, not_true_eq_false, false_and, iff_false, not_lt]
            exact hi'.le
          · have h3 : sw i j i' = j i' := Function.update_of_ne h _ _
            rw [h3]
            simp [h]
        have hz := ih (sw i j) (by rw [hcount, Finset.card_erase_of_mem hi, hj, Nat.add_sub_cancel])
        have hs := hx i j
        rw [hz] at hs
        linear_combination hs
    funext j
    exact key _ j rfl
  let Rlin : ↥W →ₗ[E] (J' → E) := (LinearMap.funLeft E E (Subtype.val : J' → J)).comp W.subtype
  have hRinj : Function.Injective Rlin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    apply Subtype.ext
    exact hinj w.val ((hWsign _).mp w.2) (fun j => congrFun hw j)
  have hRsurj : Function.Surjective Rlin := by
    intro y
    let y' : J → E := fun j => if h : (∀ i, (j i).1 < (j i).2) then y ⟨j, h⟩ else 0
    let x : Y := fun j => eps j * y' (nrm j)
    have hxs : sign x := by
      intro i j
      show eps (sw i j) * y' (nrm (sw i j)) = -(eps j * y' (nrm j))
      rw [eps_sw, nrm_sw, neg_mul]
    refine ⟨⟨x, (hWsign x).mpr hxs⟩, ?_⟩
    funext j
    show eps j.val * y' (nrm j.val) = y j
    rw [eps_good j.val j.2, nrm_good j.val j.2, one_mul]
    show (if h : (∀ i, (j.val i).1 < (j.val i).2) then y ⟨j.val, h⟩ else 0) = y j
    rw [dif_pos j.2]
  refine ⟨⟨LinearEquiv.ofBijective Rlin ⟨hRinj, hRsurj⟩, fun x j => rfl⟩, ?_⟩
  -- the comparison by `e`
  let Φ : (B →ₗ[E] (J → F)) ≃ₗ[E] (B →ₗ[E] (J → E)) :=
    LinearEquiv.arrowCongr (LinearEquiv.refl E B) (LinearEquiv.piCongrRight (fun _ : J => e))
  have hΦ : ∀ f u j, Φ f u j = e (f u j) := fun f u j => rfl
  have hΦs : ∀ g u j, Φ.symm g u j = e.symm (g u j) := fun g u j => rfl
  have hmap : Submodule.map (Φ : (B →ₗ[E] (J → F)) →ₗ[E] (B →ₗ[E] (J → E))) source =
      target := by
    show Submodule.map (Φ : (B →ₗ[E] (J → F)) →ₗ[E] (B →ₗ[E] (J → E)))
      (Submodule.span E {f : B →ₗ[E] (J → F) |
                (∀ z u (l : Module.Dual E F),
                  (fun j => l (f (ρ z u) j)) = σ z (fun j => l (f u j))) ∧
                ∀ i u j, qq i (f u (sw i j)) = f u j}) =
      Submodule.span E {f : B →ₗ[E] Y | hom f ∧ ∀ u, f u ∈ W}
    rw [Submodule.map_span]
    congr 1
    ext g
    simp only [Set.mem_image, Set.mem_setOf_eq, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨f, ⟨hf1, hf2⟩, rfl⟩
      refine ⟨fun z u => ?_, fun u => ?_⟩
      · funext j
        rw [hΦ]
        have h1 := congrFun (hf1 z u (e : F →ₗ[E] E)) j
        exact h1
      · rw [hWsign]
        intro i j
        show Φ f u (sw i j) = -(Φ f u j)
        rw [hΦ, hΦ]
        have h2 := hf2 i u j
        rw [hq] at h2
        rw [← h2, map_neg, neg_neg]
    · rintro ⟨hg1, hg2⟩
      refine ⟨Φ.symm g, ⟨?_, ?_⟩, Φ.apply_symm_apply g⟩
      · intro z u l
        have hl : ∀ t : E, l (e.symm t) = t * l (e.symm 1) := by
          intro t
          rw [← smul_eq_mul, ← map_smul, ← map_smul, smul_eq_mul, mul_one]
        have h1 : (fun j => l (Φ.symm g (ρ z u) j)) = l (e.symm 1) • g (ρ z u) := by
          funext j
          rw [hΦs, hl, Pi.smul_apply, smul_eq_mul, mul_comm]
        have h2 : (fun j => l (Φ.symm g u j)) = l (e.symm 1) • g u := by
          funext j
          rw [hΦs, hl, Pi.smul_apply, smul_eq_mul, mul_comm]
        rw [h1, h2, map_smul, hg1 z u]
      · intro i u j
        rw [hq, hΦs, hΦs]
        have hs : sign (g u) := (hWsign _).mp (hg2 u)
        rw [hs i j, map_neg, neg_neg]
  exact ⟨(Φ.submoduleMap source).trans (LinearEquiv.ofEq _ _ hmap), fun f u j => rfl⟩

theorem Conjectures.LanglandsBridges.OrderedQuadraticPairVanishingCycles : (by
  classical
  exact
    ∀ (E I : Type) [Field E] [CharZero E] [Fintype I] [Nonempty I] [DecidableEq I],
      let n : ℤ := 2 * (Fintype.card I : ℤ)
      let pt := fun i : ℤ => Fin (if i = 0 then 1 else 0) → E
      ∀ (G C : ℤ → Type)
        [∀ i, AddCommGroup (G i)] [∀ i, Module E (G i)]
        [∀ i, AddCommGroup (C i)] [∀ i, Module E (C i)]
        (g : ∀ i, pt (i-n) →ₗ[E] pt i)
        (s : ∀ i, pt i →ₗ[E] G i)
        (a : ∀ i, G i →ₗ[E] pt (i+1-n))
        (b : ∀ i, G i →ₗ[E] C i)
        (d : ∀ i, C i →ₗ[E] pt (i+1))
        (p : ∀ i, I → Module.End E (G i)) (q : ∀ i, I → Module.End E (C i)),
        (∀ i, LinearMap.range (g i) = LinearMap.ker (s i) ∧
          LinearMap.range (a i) = LinearMap.ker (g (i+1)) ∧
          LinearMap.range (s i) = LinearMap.ker (a i) ∧
          LinearMap.range (s i) = LinearMap.ker (b i) ∧
          LinearMap.range (b i) = LinearMap.ker (d i) ∧
          LinearMap.range (d i) = LinearMap.ker (s (i+1))) →
        (∀ i l, p i l * p i l = 1 ∧ (q i l).comp (b i) = (b i).comp (p i l) ∧
          ∀ x, (p i l x = x ↔ x ∈ LinearMap.range (s i))) →
        (∀ i, (i ≠ n-1 → Subsingleton (C i))) ∧
        (∀ i l x, q i l x = -x) ∧
        ∃ e : C (n-1) ≃ₗ[E] E,
          ∀ (Z B : Type) [Group Z] [AddCommGroup B] [Module E B] (r : I → ℕ),
            let J := (i : I) → Fin (r i) × Fin (r i)
            let Y := J → E
            let F := C (n-1)
            let sw := fun (i : I) (x : J) => Function.update x i (x i).swap
            ∀ (ρ : Z →* Module.End E B) (σ : Z →* Module.End E Y),
              let sign := fun x : Y => ∀ i j, x (sw i j) = -x j
              let W := Submodule.span E {x : Y | sign x}
              let hom := fun f : B →ₗ[E] Y =>
                ∀ z u, f (ρ z u) = σ z (f u)
              let target := Submodule.span E {f : B →ₗ[E] Y |
                hom f ∧ ∀ u, f u ∈ W}
              let source := Submodule.span E {f : B →ₗ[E] (J → F) |
                (∀ z u (l : Module.Dual E F),
                  (fun j => l (f (ρ z u) j)) = σ z (fun j => l (f u j))) ∧
                ∀ i u j, q (n-1) i (f u (sw i j)) = f u j}
              let J' := {x : J // ∀ i, (x i).1 < (x i).2}
              (∃ ext : ↥W ≃ₗ[E] (J' → E), ∀ x j, ext x j = x.val j.val) ∧
              ∃ iso : ↥source ≃ₗ[E] ↥target,
                ∀ f u j, (iso f).val u j = e (f.val u j)) := by
  intro E I _ _ _ _ _ n pt G C _ _ _ _ g s a b d p q hex hp
  have hcard : 0 < Fintype.card I := Fintype.card_pos
  have hn0 : n ≠ 0 := by
    show 2 * (Fintype.card I : ℤ) ≠ 0
    omega
  have hn1 : n - 1 ≠ 0 := by
    show 2 * (Fintype.card I : ℤ) - 1 ≠ 0
    omega
  have hpt : ∀ j : ℤ, j ≠ 0 → ∀ x : pt j, x = 0 := by
    intro j hj x
    funext k
    exact absurd k.isLt (by simp [hj])
  -- s is injective
  have hs0 : ∀ i (x : pt i), s i x = 0 → x = 0 := by
    intro i x hx
    have hm : x ∈ LinearMap.range (g i) := by
      rw [(hex i).1]
      exact LinearMap.mem_ker.mpr hx
    obtain ⟨w, rfl⟩ := hm
    by_cases hi : i = 0
    · rw [hpt (i - n) (by omega) w, map_zero]
    · exact hpt i hi _
  -- b is surjective
  have hbs : ∀ i (y : C i), ∃ x, b i x = y := by
    intro i y
    have h1 : d i y ∈ LinearMap.ker (s (i+1)) := by
      rw [← (hex i).2.2.2.2.2]
      exact ⟨y, rfl⟩
    have h2 : d i y = 0 := hs0 (i+1) _ (LinearMap.mem_ker.mp h1)
    have h3 : y ∈ LinearMap.range (b i) := by
      rw [(hex i).2.2.2.2.1]
      exact LinearMap.mem_ker.mpr h2
    exact LinearMap.mem_range.mp h3
  have hC1 : ∀ i, i ≠ n - 1 → Subsingleton (C i) := by
    intro i hi
    have hz : ∀ y : C i, y = 0 := by
      intro y
      obtain ⟨x, rfl⟩ := hbs i y
      have h1 : a i x = 0 := hpt (i + 1 - n) (by omega) _
      have h2 : x ∈ LinearMap.range (s i) := by
        rw [(hex i).2.2.1]
        exact LinearMap.mem_ker.mpr h1
      have h3 : x ∈ LinearMap.ker (b i) := by
        rw [← (hex i).2.2.2.1]
        exact h2
      exact LinearMap.mem_ker.mp h3
    exact ⟨fun y1 y2 => by rw [hz y1, hz y2]⟩
  have hC2 : ∀ i l x, q i l x = -x := by
    intro i l x
    obtain ⟨y, rfl⟩ := hbs i x
    have hcomm := LinearMap.congr_fun (hp i l).2.1 y
    simp only [LinearMap.comp_apply] at hcomm
    rw [hcomm]
    have hpp : p i l (p i l y) = y := by
      have h0 := LinearMap.congr_fun (hp i l).1 y
      simpa using h0
    have hfix : p i l (p i l y + y) = p i l y + y := by
      rw [map_add, hpp, add_comm]
    have hm : p i l y + y ∈ LinearMap.ker (b i) := by
      rw [← (hex i).2.2.2.1]
      exact ((hp i l).2.2 _).mp hfix
    rw [LinearMap.mem_ker, map_add] at hm
    exact eq_neg_of_add_eq_zero_left hm
  have hsb : ∀ x : pt (n-1), s (n-1) x = 0 := fun x => by rw [hpt (n-1) hn1 x, map_zero]
  have hbinj : Function.Injective (b (n-1)) := by
    rw [← LinearMap.ker_eq_bot, ← (hex (n-1)).2.2.2.1, LinearMap.range_eq_bot]
    apply LinearMap.ext
    intro x
    exact hsb x
  have hainj : Function.Injective (a (n-1)) := by
    rw [← LinearMap.ker_eq_bot, ← (hex (n-1)).2.2.1, LinearMap.range_eq_bot]
    apply LinearMap.ext
    intro x
    exact hsb x
  have hasurj : Function.Surjective (a (n-1)) := by
    intro y
    have hy : y ∈ LinearMap.ker (g (n - 1 + 1)) := by
      rw [LinearMap.mem_ker]
      exact hpt (n - 1 + 1) (by omega) _
    rw [← (hex (n-1)).2.1] at hy
    exact LinearMap.mem_range.mp hy
  have hk : (if n - 1 + 1 - n = 0 then 1 else 0 : ℕ) = 1 := if_pos (by ring)
  let ptE : pt (n - 1 + 1 - n) ≃ₗ[E] E :=
    (LinearEquiv.funCongrLeft E E (finCongr hk.symm)).trans (LinearEquiv.funUnique (Fin 1) E E)
  let e : C (n-1) ≃ₗ[E] E :=
    ((LinearEquiv.ofBijective (b (n-1)) ⟨hbinj, hbs (n-1)⟩).symm.trans
      (LinearEquiv.ofBijective (a (n-1)) ⟨hainj, hasurj⟩)).trans ptE
  refine ⟨hC1, hC2, e, ?_⟩
  exact quadPairSignHelper e (q (n-1)) (hC2 (n-1))
