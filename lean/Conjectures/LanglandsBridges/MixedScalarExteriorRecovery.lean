import Mathlib

namespace MixedScalarData

variable {E : Type} [Field E] [CharZero E] {m b : ℕ}

def Anti (F : (Fin m → Fin b × Fin b) → E) : Prop :=
  ∀ i w, F (Function.update w i (w i).swap) = -F w

def flipSet (S : Finset (Fin m)) (w : Fin m → Fin b × Fin b) : Fin m → Fin b × Fin b :=
  fun i => if i ∈ S then (w i).swap else w i

def srt (w : Fin m → Fin b × Fin b) : Fin m → Fin b × Fin b :=
  fun i => if (w i).1 < (w i).2 then w i else (w i).swap

def sg (p : Fin b × Fin b) : E := if p.1 < p.2 then 1 else -1

def sgn (w : Fin m → Fin b × Fin b) : E := ∏ i, sg (E := E) (w i)

theorem flipSet_empty (w : Fin m → Fin b × Fin b) : flipSet ∅ w = w := by
  funext i
  simp [flipSet]

theorem flipSet_insert (S : Finset (Fin m)) (a : Fin m) (ha : a ∉ S)
    (w : Fin m → Fin b × Fin b) :
    flipSet (insert a S) w = Function.update (flipSet S w) a ((flipSet S w) a).swap := by
  funext k
  by_cases hk : k = a
  · subst hk
    simp [flipSet, ha]
  · simp [flipSet, Function.update_apply, hk]

theorem anti_flipSet {F : (Fin m → Fin b × Fin b) → E} (hF : Anti F)
    (w : Fin m → Fin b × Fin b) (S : Finset (Fin m)) :
    F (flipSet S w) = (-1) ^ S.card * F w := by
  induction S using Finset.induction_on with
  | empty => simp [flipSet_empty]
  | @insert a S ha ih =>
    rw [flipSet_insert S a ha, hF, ih, Finset.card_insert_of_notMem ha, pow_succ]
    ring

theorem srt_eq (w : Fin m → Fin b × Fin b) :
    srt w = flipSet (Finset.univ.filter fun i => ¬ (w i).1 < (w i).2) w := by
  funext i
  by_cases h : (w i).1 < (w i).2 <;> simp [srt, flipSet, h]

theorem sgn_eq (w : Fin m → Fin b × Fin b) :
    sgn (E := E) w = (-1) ^ (Finset.univ.filter fun i => ¬ (w i).1 < (w i).2).card := by
  simp only [sgn, sg]
  rw [Finset.prod_ite]
  simp

theorem sgn_mul_self (w : Fin m → Fin b × Fin b) : sgn (E := E) w * sgn w = 1 := by
  rw [sgn_eq, ← mul_pow]
  simp

theorem anti_srt {F : (Fin m → Fin b × Fin b) → E} (hF : Anti F) (w : Fin m → Fin b × Fin b) :
    F (srt w) = sgn w * F w := by
  rw [srt_eq, anti_flipSet hF, sgn_eq]

theorem anti_tie {F : (Fin m → Fin b × Fin b) → E} (hF : Anti F) (w : Fin m → Fin b × Fin b)
    (i : Fin m) (hi : (w i).1 = (w i).2) : F w = 0 := by
  have hsw : Function.update w i (w i).swap = w := by
    have h0 : (w i).swap = w i := Prod.ext hi.symm hi
    rw [h0, Function.update_eq_self]
  have h1 := hF i w
  rw [hsw] at h1
  have h2 : (2 : E) * F w = 0 := by linear_combination h1
  rcases mul_eq_zero.mp h2 with h | h
  · exact absurd h two_ne_zero
  · exact h

theorem srt_inc (w : Fin m → Fin b × Fin b) (h : ∀ i, (w i).1 ≠ (w i).2) :
    ∀ i, (srt w i).1 < (srt w i).2 := by
  intro i
  by_cases hl : (w i).1 < (w i).2
  · simp [srt, hl]
  · simp only [srt, hl, if_false, Prod.fst_swap, Prod.snd_swap]
    exact lt_of_le_of_ne (not_lt.mp hl) (fun e => h i e.symm)

theorem anti_zero {F : (Fin m → Fin b × Fin b) → E} (hF : Anti F)
    (h0 : ∀ w, (∀ i, (w i).1 < (w i).2) → F w = 0) : F = 0 := by
  funext w
  show F w = 0
  by_cases ht : ∃ i, (w i).1 = (w i).2
  · obtain ⟨i, hi⟩ := ht
    exact anti_tie hF w i hi
  · push_neg at ht
    have h1 := anti_srt hF w
    rw [h0 _ (srt_inc w ht)] at h1
    have h2 := sgn_mul_self (E := E) w
    calc F w = sgn w * sgn w * F w := by rw [h2, one_mul]
      _ = sgn w * (sgn w * F w) := by ring
      _ = 0 := by rw [← h1, mul_zero]

def extA (G : {w : Fin m → Fin b × Fin b // ∀ i, (w i).1 < (w i).2} → E)
    (w : Fin m → Fin b × Fin b) : E :=
  if h : ∀ i, (w i).1 ≠ (w i).2 then sgn w * G ⟨srt w, srt_inc w h⟩ else 0

theorem extA_inc (G : {w : Fin m → Fin b × Fin b // ∀ i, (w i).1 < (w i).2} → E)
    (w : {w : Fin m → Fin b × Fin b // ∀ i, (w i).1 < (w i).2}) : extA G w.val = G w := by
  have hne : ∀ i, (w.val i).1 ≠ (w.val i).2 := fun i => ne_of_lt (w.property i)
  have hsrt : srt w.val = w.val := by
    funext i
    simp [srt, w.property i]
  have hsgn : sgn (E := E) w.val = 1 := by
    simp [sgn, sg, w.property]
  have hG : G ⟨srt w.val, srt_inc w.val hne⟩ = G w := congrArg G (Subtype.ext hsrt)
  unfold extA
  rw [dif_pos hne, hsgn, one_mul, hG]

theorem sg_swap (p : Fin b × Fin b) (h : p.1 ≠ p.2) : sg (E := E) p.swap = -sg p := by
  unfold sg
  rcases lt_or_gt_of_ne h with hl | hl
  · simp [hl, lt_asymm hl]
  · simp [hl, lt_asymm hl]

theorem sgn_flip (w : Fin m → Fin b × Fin b) (i : Fin m) (h : (w i).1 ≠ (w i).2) :
    sgn (E := E) (Function.update w i (w i).swap) = -sgn w := by
  have key : ∀ q : Fin b × Fin b, sgn (E := E) (Function.update w i q) =
      sg q * ∏ k ∈ Finset.univ.erase i, sg (E := E) (w k) := by
    intro q
    unfold sgn
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro k hk
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have h1 := key (w i).swap
  have h2 := key (w i)
  rw [Function.update_eq_self] at h2
  rw [h1, h2, sg_swap _ h, neg_mul]

theorem srt_flip (w : Fin m → Fin b × Fin b) (i : Fin m) (h : (w i).1 ≠ (w i).2) :
    srt (Function.update w i (w i).swap) = srt w := by
  funext k
  by_cases hk : k = i
  · subst hk
    simp only [srt, Function.update_self, Prod.fst_swap, Prod.snd_swap, Prod.swap_swap]
    rcases lt_or_gt_of_ne h with hl | hl
    · simp [hl, lt_asymm hl]
    · simp [hl, lt_asymm hl]
  · simp only [srt, Function.update_of_ne hk]

theorem tie_flip (w : Fin m → Fin b × Fin b) (i : Fin m) :
    (∀ k, (Function.update w i (w i).swap k).1 ≠ (Function.update w i (w i).swap k).2) ↔
      ∀ k, (w k).1 ≠ (w k).2 := by
  constructor
  · intro h k
    by_cases hk : k = i
    · subst hk
      have h1 := h k
      simp only [Function.update_self, Prod.fst_swap, Prod.snd_swap] at h1
      exact fun e => h1 e.symm
    · have h1 := h k
      rwa [Function.update_of_ne hk] at h1
  · intro h k
    by_cases hk : k = i
    · subst hk
      simp only [Function.update_self, Prod.fst_swap, Prod.snd_swap]
      exact fun e => h k e.symm
    · rw [Function.update_of_ne hk]
      exact h k

theorem extA_anti (G : {w : Fin m → Fin b × Fin b // ∀ i, (w i).1 < (w i).2} → E) :
    Anti (extA G) := by
  intro i w
  by_cases h : ∀ k, (w k).1 ≠ (w k).2
  · have h' := (tie_flip w i).mpr h
    have hG : G ⟨srt (Function.update w i (w i).swap), srt_inc _ h'⟩ = G ⟨srt w, srt_inc w h⟩ :=
      congrArg G (Subtype.ext (srt_flip w i (h i)))
    unfold extA
    rw [dif_pos h, dif_pos h', sgn_flip w i (h i), hG, neg_mul]
  · have h' : ¬ ∀ k, (Function.update w i (w i).swap k).1 ≠
        (Function.update w i (w i).swap k).2 := fun hh => h ((tie_flip w i).mp hh)
    unfold extA
    rw [dif_neg h, dif_neg h', neg_zero]

theorem span_neg_eig {X ι : Type} [AddCommGroup X] [Module E X] (sw : ι → Module.End E X)
    (x : X) :
    x ∈ Submodule.span E {y : X | ∀ i, sw i y = if (fun _ : ι => true) i then -y else y} ↔
      ∀ i, sw i x = -x := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      intro i
      have h1 := hy i
      simpa using h1
    | zero => intro i; simp
    | add y z _ _ hy hz => intro i; rw [map_add, hy i, hz i, neg_add]
    | smul c y _ hy => intro i; rw [map_smul, hy i, smul_neg]
  · intro hx
    apply Submodule.subset_span
    intro i
    simpa using hx i

end MixedScalarData

theorem Conjectures.LanglandsBridges.MixedScalarExteriorRecovery : (by
  classical
  exact
    ∀ (E : Type) [Field E] [CharZero E] (m : ℕ), 1 ≤ m →
      let I := Fin m
      let Sign := I → Bool
      let V := fun n : ℕ => Fin n → E
      ∀ (H : ℤ → Type) [∀ h, AddCommGroup (H h)] [∀ h, Module E (H h)]
        (swap : ∀ h : ℤ, I → Module.End E (H h))
        (d a : ℤ → ℕ)
        (res : ∀ h, V (a h) ≃ₗ[E] V (a h))
        (pre : ∀ h, V (a h) →ₗ[E] V (d h))
        (post : ∀ h, V (d h) →ₗ[E] V (a (h-1))),
        (∀ h, LinearMap.range (res h).toLinearMap = LinearMap.ker (pre h)) →
        (∀ h, LinearMap.range (pre h) = LinearMap.ker (post h)) →
        (∀ h, LinearMap.range (post h) = LinearMap.ker (res (h-1)).toLinearMap) →
        let eig := fun (s : Sign) (h : ℤ) =>
          Submodule.span E {x : H h | ∀ i, swap h i x = if s i then -x else x}
        let row := Sign × (I → ℤ × ℕ)
        let valid := fun (J : Finset I) (r : row) =>
          ∀ i, if i ∈ J then r.1 i = true ∧ r.2 i = (0,0)
            else if r.1 i then (r.2 i).2 < d (r.2 i).1 else r.2 i = (0,0)
        let sel := fun J : Finset I => fun i : I => decide (i ∈ J)
        let deg := fun (h : ℤ) (r : row) => h - 2 * (m : ℤ) - ∑ i, (r.2 i).1
        (∀ h, d h = 0) ∧
        (∀ (J : Finset I) (h : ℤ),
          (∀ r : row, (valid J r ↔ r = (sel J, fun _ => (0,0)))) ∧
          Nonempty (((r : {r : row // valid J r}) → ↥(eig r.val.1 (deg h r.val))) ≃ₗ[E]
            ↥(eig (sel J) (h - 2 * (m : ℤ))))) ∧
        ∀ (h : ℤ) (b t : ℕ),
          let W := I → Fin b × Fin b
          let alt := eig (fun _ => true) h
          let inc := {w : W // ∀ i, (w i).1 < (w i).2}
          ∀ v : H h ≃ₗ[E] (Fin t → W → E),
            (∀ i x j w, v (swap h i x) j w = v x j (Function.update w i (w i).swap)) →
            (∃ e : ↥alt ≃ₗ[E] (Fin t → inc → E),
              ∀ x j w, e x j w = v x.val j w.val) ∧
            Module.finrank E ↥alt = t * (Nat.choose b 2)^m ∧
            (b = 27 → Module.finrank E ↥alt = t * 351^m)) := by
  intro E _ _ m _ I Sign V H _ _ swap d a res pre post hex1 hex2 hex3 eig row valid sel deg
  have hd : ∀ h, d h = 0 := by
    intro h
    have hpre : pre h = 0 := by
      apply LinearMap.ker_eq_top.mp
      rw [← hex1 h]
      exact LinearEquiv.range (res h)
    have hpost_inj : LinearMap.ker (post h) = ⊥ := by
      rw [← hex2 h, hpre, LinearMap.range_zero]
    have hpost0 : post h = 0 := by
      apply LinearMap.range_eq_bot.mp
      rw [hex3 h]
      exact LinearEquiv.ker (res (h - 1))
    by_contra hne
    have hpos : 0 < d h := Nat.pos_of_ne_zero hne
    have hx : ((fun _ => (1 : E)) : Fin (d h) → E) ∈ LinearMap.ker (post h) := by
      rw [hpost0]
      exact LinearMap.mem_ker.mpr (LinearMap.zero_apply _)
    rw [hpost_inj] at hx
    have h0 := congrFun ((Submodule.mem_bot E).mp hx) ⟨0, hpos⟩
    exact one_ne_zero h0
  have hrow : ∀ (J : Finset I) (r : row), valid J r ↔ r = (sel J, fun _ => (0,0)) := by
    intro J r
    obtain ⟨s, c⟩ := r
    have key : ∀ i, ((if i ∈ J then s i = true ∧ c i = (0,0)
        else if s i = true then (c i).2 < d (c i).1 else c i = (0,0)) ↔
        (s i = decide (i ∈ J) ∧ c i = (0,0))) := by
      intro i
      by_cases hi : i ∈ J
      · simp [hi]
      · cases hs : s i <;> simp [hi, hs, hd]
    constructor
    · intro hv
      have hs : s = sel J := funext fun i => ((key i).mp (hv i)).1
      have hc : c = fun _ => (0,0) := funext fun i => ((key i).mp (hv i)).2
      rw [hs, hc]
    · intro he
      have hs : s = sel J := congrArg Prod.fst he
      have hc : c = fun _ => (0,0) := congrArg Prod.snd he
      intro i
      exact (key i).mpr ⟨congrFun hs i, congrFun hc i⟩
  refine ⟨hd, fun J h => ⟨hrow J, ?_⟩, ?_⟩
  · let r0 : row := (sel J, fun _ => (0,0))
    have hr0 : valid J r0 := (hrow J r0).mpr rfl
    letI : Unique {r : row // valid J r} :=
      { default := ⟨r0, hr0⟩
        uniq := fun r => Subtype.ext ((hrow J r.val).mp r.property) }
    have hdeg : deg h r0 = h - 2 * (m : ℤ) := by simp [deg, r0]
    have htrans : ∀ (s : Sign) (x y : ℤ), x = y →
        Nonempty (↥(eig s x) ≃ₗ[E] ↥(eig s y)) := by
      intro s x y hxy
      subst hxy
      exact ⟨LinearEquiv.refl E _⟩
    obtain ⟨φ⟩ := htrans (sel J) _ _ hdeg
    exact ⟨(LinearEquiv.piUnique E
      (fun r : {r : row // valid J r} => ↥(eig r.val.1 (deg h r.val)))).trans φ⟩
  · intro h b t W alt inc v hv
    have hmem : ∀ x : H h, x ∈ alt ↔ ∀ i, swap h i x = -x := fun x =>
      MixedScalarData.span_neg_eig (swap h) x
    have hanti : ∀ x : H h, x ∈ alt → ∀ j, MixedScalarData.Anti (fun w => v x j w) := by
      intro x hx j i w
      have h1 := hv i x j w
      rw [(hmem x).mp hx i, map_neg] at h1
      simp only [Pi.neg_apply] at h1
      exact h1.symm
    let Φ : ↥alt →ₗ[E] (Fin t → inc → E) :=
      { toFun := fun x j w => v x.val j w.val
        map_add' := by
          intro x y
          funext j w
          simp
        map_smul' := by
          intro c x
          funext j w
          simp }
    have hinj : Function.Injective Φ := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      have hzero : ∀ j, (fun w => v x.val j w) = 0 := by
        intro j
        apply MixedScalarData.anti_zero (hanti x.val x.property j)
        intro w hw
        have h1 := congrFun (congrFun hx j) ⟨w, hw⟩
        simpa [Φ] using h1
      have hv0 : v x.val = 0 := by
        funext j w
        exact congrFun (hzero j) w
      exact Subtype.ext ((LinearEquiv.map_eq_zero_iff v).mp hv0)
    have hsurj : Function.Surjective Φ := by
      intro g
      let f : Fin t → W → E := fun j => MixedScalarData.extA (g j)
      have hy : v.symm f ∈ alt := by
        rw [hmem]
        intro i
        apply v.injective
        funext j w
        simp only [hv, LinearEquiv.apply_symm_apply, map_neg, Pi.neg_apply, f]
        exact MixedScalarData.extA_anti (g j) i w
      refine ⟨⟨v.symm f, hy⟩, ?_⟩
      funext j w
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply, f]
      exact MixedScalarData.extA_inc (g j) w
    let e : ↥alt ≃ₗ[E] (Fin t → inc → E) := LinearEquiv.ofBijective Φ ⟨hinj, hsurj⟩
    have hcard : Fintype.card inc = (Nat.choose b 2) ^ m := by
      have e1 : inc ≃ (Fin m → {q : Fin b × Fin b // q.1 < q.2}) :=
        Equiv.subtypePiEquivPi (β := fun _ : Fin m => Fin b × Fin b)
          (p := fun _ (q : Fin b × Fin b) => q.1 < q.2)
      rw [Fintype.card_congr e1, Fintype.card_pi, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, Fintype.card_subtype,
        Fintype.card_product_filter_lt, Fintype.card_fin]
    have hfr : Module.finrank E ↥alt = t * (Nat.choose b 2) ^ m := by
      rw [e.finrank_eq, Module.finrank_pi_fintype]
      simp [Module.finrank_fintype_fun_eq_card, hcard]
    refine ⟨⟨e, fun x j w => rfl⟩, hfr, fun hb => ?_⟩
    rw [hfr, hb]
    norm_num [Nat.choose_two_right]
