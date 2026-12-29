import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Data.Fintype.Fin
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.LinearCombination

private theorem gc_contact :
    (∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 2],
      ∀ (u v d t r : k),
        let f := fun x : k => x*(x+u) + x*(x+v) + (x+u)*(x+v) + d + t*r
        (∀ x, f x = x^2 + u*v + d + t*r) ∧ ∃! x, f x = 0) := by
  intro k _ _ _ u v d t r f
  have htwo : (2 : k) = 0 := by simpa only [Nat.cast_ofNat] using CharP.cast_eq_zero k 2
  have hf (x : k) : f x = x^2 + u*v + d + t*r := by
    dsimp only [f]
    linear_combination (x^2 + x*u + x*v) * htwo
  have hroot : ∃ x : k, x^2 = -(u*v + d + t*r) := by
    apply IsAlgClosed.exists_pow_nat_eq <;> decide
  obtain ⟨x, hx⟩ := hroot
  refine ⟨hf, x, ?_, ?_⟩
  · change f x = 0
    rw [hf]
    linear_combination hx
  · intro y hy
    rw [hf] at hy
    have hsq : (y - x) * (y - x) = 0 := by
      linear_combination hy - hx + (x^2 - x*y) * htwo
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsq).elim id id)

private theorem gc_state_induction {m : ℕ} (P : (Fin m → Fin 3) → Prop)
    (hb : ∀ s : Fin m → Fin 3, (∀ i, s i ≠ 2) → P s)
    (hs : ∀ (s : Fin m → Fin 3) (i : Fin m), s i = 2 →
      P (Function.update s i 0) → P (Function.update s i 1) → P s) :
    ∀ s, P s := by
  have aux : ∀ T : Finset (Fin m), ∀ s : Fin m → Fin 3,
      (∀ i, s i = 2 → i ∈ T) → P s := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro s h
      exact hb s (fun i hi => by simpa using h i hi)
    | @insert i T _ ih =>
      intro s h
      by_cases hi : s i = 2
      · have hnext (v : Fin 3) (hv : v ≠ 2) : P (Function.update s i v) := by
          apply ih
          intro l hl
          by_cases hli : l = i
          · subst l
            rw [Function.update_self] at hl
            exact (hv hl).elim
          · rw [Function.update_of_ne hli] at hl
            exact (Finset.mem_insert.mp (h l hl)).resolve_left hli
        exact hs s i hi (hnext 0 (by decide)) (hnext 1 (by decide))
      · apply ih
        intro l hl
        apply (Finset.mem_insert.mp (h l hl)).resolve_left
        rintro rfl
        exact hi hl
  exact fun s => aux Finset.univ s (fun i _ => Finset.mem_univ i)

private theorem gc_state :
    (∀ (E : Type) [Field E] [CharZero E]
      (L : Type) [AddCommGroup L] [Module E L] [FiniteDimensional E L]
      (σ : Module.End E L) (ω : E) (m : ℕ),
      let I := Fin m
      let state := I → Fin 3
      ∀ (A B mark : Finset I)
        (deg : I → ℤ) (H : ℤ → ℕ)
        (total openT closedT : state → ℤ → ℕ),
        let fixed := fun s : state => ∀ i ∈ mark, s i = 0
        let free := fun s : state => ∀ i ∈ A, s i ≠ 2
        let raw := fun s : state => ∃ i ∈ A, s i = 0
        let step := fun (q : state → ℤ → ℕ) (s : state) (i : I) =>
          ∀ j : ℤ, q s j ≤ q (Function.update s i 0) j + q (Function.update s i 1) (j+1)
        let last := fun i : I => if i ∈ mark then (0 : Fin 3) else 2
        let dropA := fun s : state => ∀ i, s i = if i ∈ A then 1 else last i
        let k := (A.card : ℤ)
        ω^3 = 1 → ω ≠ 1 → σ = 1 →
        (∀ i ∈ A, deg i = 1) → (∀ i ∈ B, deg i = -2) →
        (∀ i ∈ mark, deg i = -1 ∨ deg i = 0 ∨ deg i = 1) →
        (∀ s, fixed s → (∀ i, s i ≠ 2) → ∀ j,
          total s j ≤ Module.finrank E ↥(LinearMap.ker (σ - ω • (1 : Module.End E L)))) →
        (∀ s, fixed s → free s → ∀ i, s i = 2 → step total s i) →
        (∀ s, fixed s → ∀ i, s i = 2 → step closedT s i) →
        (∀ s, fixed s → ∀ i, s i = 2 →
          (∀ j, closedT (Function.update s i 0) j = 0) →
          ∀ j, closedT s j = closedT (Function.update s i 1) (j+1)) →
        (∀ s, fixed s → free s → (∀ j, total s j = 0) →
          ∀ j, closedT s j = openT s (j+1)) →
        (∀ s, fixed s → free s → raw s → ∀ j, openT s j = 0) →
        (∀ s, fixed s → dropA s → ∀ j, openT s j =
          if A ∪ B = Finset.univ then H (j-2*k-1) + H (j-2*k-2) else 0) →
        (∀ s, fixed s → free s → ∀ j, total s j = 0) ∧
        (∀ s, fixed s → raw s → ∀ j, closedT s j = 0) ∧
        (∀ s, fixed s → ∀ i ∈ A, s i = 2 →
          ∀ j, closedT s j = closedT (Function.update s i 1) (j+1)) ∧
        (∀ j, closedT last j =
          if mark = ∅ ∧ A ∪ B = Finset.univ then H (j-k) + H (j-k-1) else 0)) := by
  intro E _ _ L _ _ _ σ ω m I state A B mark deg H total openT closedT
  intro fixed free raw step last dropA k _ hω hσ _ hB hmark
  intro hbound htotalStep hclosedStep hshift hlink hraw hdrop
  have hker : LinearMap.ker (σ - ω • (1 : Module.End E L)) = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    rw [hσ] at hx
    change x - ω • x = 0 at hx
    have hz : (1 - ω) • x = 0 := by rw [sub_smul, one_smul, hx]
    calc
      x = ((1 - ω)⁻¹ * (1 - ω)) • x := by
        rw [inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm hω)), one_smul]
      _ = 0 := by rw [mul_smul, hz, smul_zero]
  have hdiff {s : state} {i l : I} (hi : s i = 2) (hl : s l = 0) : l ≠ i := by
    rintro rfl
    exact (by decide : (0 : Fin 3) ≠ 2) (hl.symm.trans hi)
  have hfix (s : state) (hf : fixed s) (i : I) (hi : s i = 2) (v : Fin 3) :
      fixed (Function.update s i v) := by
    intro l hl
    rw [Function.update_of_ne (hdiff hi (hf l hl))]
    exact hf l hl
  have htotal : ∀ s, fixed s → free s → ∀ j, total s j = 0 := by
    refine gc_state_induction (fun s => fixed s → free s → ∀ j, total s j = 0) ?_ ?_
    · intro s hnone hf _ j
      have hz := hbound s hf hnone j
      rw [hker] at hz
      simpa using hz
    · intro s i hi h0 h1 hf hfree j
      have hfr (v : Fin 3) : free (Function.update s i v) := by
        intro l hl
        have hli : l ≠ i := by
          rintro rfl
          exact hfree _ hl hi
        rw [Function.update_of_ne hli]
        exact hfree l hl
      have hz := htotalStep s hf hfree i hi j
      rw [h0 (hfix s hf i hi 0) (hfr 0), h1 (hfix s hf i hi 1) (hfr 1)] at hz
      exact Nat.eq_zero_of_le_zero hz
  have hclosed : ∀ s, fixed s → raw s → ∀ j, closedT s j = 0 := by
    refine gc_state_induction (fun s => fixed s → raw s → ∀ j, closedT s j = 0) ?_ ?_
    · intro s hnone hf hr j
      have hfree : free s := fun i _ => hnone i
      rw [hlink s hf hfree (htotal s hf hfree) j, hraw s hf hfree hr]
    · intro s i hi h0 h1 hf hr j
      obtain ⟨l, hl, hz⟩ := hr
      have hn (v : Fin 3) : raw (Function.update s i v) :=
        ⟨l, hl, by rw [Function.update_of_ne (hdiff hi hz), hz]⟩
      have he := hclosedStep s hf i hi j
      rw [h0 (hfix s hf i hi 0) (hn 0), h1 (hfix s hf i hi 1) (hn 1)] at he
      exact Nat.eq_zero_of_le_zero he
  have hnext : ∀ s, fixed s → ∀ i ∈ A, s i = 2 →
      ∀ j, closedT s j = closedT (Function.update s i 1) (j+1) := by
    intro s hf i hi hs
    exact hshift s hf i hs
      (hclosed _ (hfix s hf i hs 0) ⟨i, hi, by rw [Function.update_self]⟩)
  refine ⟨htotal, hclosed, hnext, ?_⟩
  have hlast : fixed last := by
    intro i hi
    simp [last, hi]
  by_cases hr : raw last
  · have hm : mark ≠ ∅ := by
      intro he
      obtain ⟨i, _, hi⟩ := hr
      have hn : i ∉ mark := by simp [he]
      have ht : last i = 2 := if_neg hn
      exact (by decide : (2 : Fin 3) ≠ 0) (ht.symm.trans hi)
    intro j
    have hn : ¬ (mark = ∅ ∧ A ∪ B = Finset.univ) := fun h => hm h.1
    rw [hclosed last hlast hr j, if_neg hn]
  · have haway (i : I) (hi : i ∈ A) : i ∉ mark :=
      fun hm => hr ⟨i, hi, hlast i hm⟩
    have hempty (hall : A ∪ B = Finset.univ) : mark = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have hmem : i ∈ A ∪ B := by rw [hall]; exact Finset.mem_univ i
      have hib : i ∈ B :=
        (Finset.mem_union.mp hmem).resolve_left (fun h => haway i h hi)
      have hd := hB i hib
      have he := hmark i hi
      omega
    let part := fun (T : Finset I) (i : I) => if i ∈ T then (1 : Fin 3) else last i
    have hpart (T : Finset I) (hs : T ⊆ A) : fixed (part T) := by
      intro i hi
      have hn : i ∉ T := fun h => haway i (hs h) hi
      simp only [part, if_neg hn, hlast i hi]
    have hwalk : ∀ T : Finset I, T ⊆ A → ∀ j : ℤ,
        closedT last j = closedT (part T) (j + T.card) := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro _ j
        have he : part ∅ = last := by funext i; simp [part]
        simp [he]
      | @insert i T hi ih =>
        intro hs j
        have hs' : T ⊆ A := fun _ ht => hs (Finset.mem_insert_of_mem ht)
        have hia : i ∈ A := hs (Finset.mem_insert_self _ _)
        have htwo : part T i = 2 := by simp [part, hi, last, haway i hia]
        have he : Function.update (part T) i 1 = part (insert i T) := by
          funext l
          by_cases hl : l = i
          · subst l
            simp [part]
          · rw [Function.update_of_ne hl]
            simp [part, hl]
        rw [ih hs' j, hnext (part T) (hpart T hs') i hia htwo, he,
          Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_assoc]
    have hf : fixed (part A) := hpart A (fun _ h => h)
    have hfree : free (part A) := by
      intro i hi
      have he : part A i = 1 := if_pos hi
      rw [he]
      decide
    have hd : dropA (part A) := fun _ => rfl
    intro j
    rw [hwalk A (fun _ h => h) j, hlink _ hf hfree (htotal _ hf hfree), hdrop _ hf hd]
    by_cases hall : A ∪ B = Finset.univ
    · have he₁ : j + (A.card : ℤ) + 1 - 2*k - 1 = j-k := by dsimp only [k]; omega
      have he₂ : j + (A.card : ℤ) + 1 - 2*k - 2 = j-k-1 := by dsimp only [k]; omega
      rw [if_pos hall, if_pos (And.intro (hempty hall) hall), he₁, he₂]
    · have hn : ¬ (mark = ∅ ∧ A ∪ B = Finset.univ) := fun h => hall h.2
      rw [if_neg hall, if_neg hn]

private theorem gc_down (m : ℕ) (P : ℕ → Prop) (hbase : P (m+1))
    (hstep : ∀ r, r ≤ m → P (r+1) → P r) : ∀ r, r ≤ m+1 → P r := by
  have aux (k : ℕ) : ∀ r, r ≤ m+1 → m+1 ≤ r+k → P r := by
    induction k with
    | zero =>
      intro r hr hk
      have he : r = m+1 := by omega
      exact he.symm ▸ hbase
    | succ k ih =>
      intro r hr hk
      by_cases h : r ≤ m
      · exact hstep r h (ih (r+1) (by omega) (by omega))
      · have he : r = m+1 := by omega
        exact he.symm ▸ hbase
  exact fun r hr => aux (m+1) r hr (by omega)

private theorem gc_quotient :
    ∀ (E : Type) [Field E] [CharZero E] (m : ℕ)
      (F H : ℕ → Type)
      [∀ i, AddCommGroup (F i)] [∀ i, Module E (F i)]
      [∀ i, AddCommGroup (H i)] [∀ i, Module E (H i)]
      (inU : ∀ r, F (r+1) →ₗ[E] F r)
      (gr : ∀ r, F r →ₗ[E] H r) (bd : ∀ r, H r →ₗ[E] F (r+1))
      (ext : ∀ r, F r →ₗ[E] F 0)
      (read : ∀ r, F 0 →ₗ[E] H r)
      (eig : H 0 →ₗ[E] F 0)
      (P Q : Type) [AddCommGroup P] [Module E P] [AddCommGroup Q] [Module E Q]
      (d₁ : H 0 ≃ₗ[E] P) (d₂ : H 0 ≃ₗ[E] Q) (u : P ≃ₗ[E] Q),
      Subsingleton (F (m+1)) →
      ext 0 = LinearMap.id →
      (∀ r ≤ m, (ext r).comp (inU r) = ext (r+1)) →
      (∀ r ≤ m, LinearMap.range (inU r) = LinearMap.ker (gr r) ∧
        LinearMap.range (gr r) = LinearMap.ker (bd r) ∧
        LinearMap.range (bd r) = LinearMap.ker (inU r)) →
      (∀ r ≤ m, (read r).comp (ext r) = gr r) →
      (∀ x, d₂ (read 0 (eig x)) = u (d₁ x)) →
      (∀ r ≤ m, bd r = 0 ∧ Function.Injective (inU r) ∧
        Function.Injective (ext r) ∧ Function.Surjective (gr r)) ∧
      Function.Bijective (fun x : F 0 => fun i : Fin (m+1) => read i.val x) ∧
      (∀ i, 0 < i → i ≤ m+1 → (read 0).comp (ext i) = 0) ∧
      Function.Bijective ((read 0).comp eig) ∧
      (∃ r : H 0 →ₗ[E] F 0, (read 0).comp r = LinearMap.id) := by
  intro E _ _ m F H _ _ _ _ inU gr bd ext read eig P Q _ _ _ _ d₁ d₂ u
    htop hzero hcomp hex hread heig
  have step (r : ℕ) (hr : r ≤ m) (x : F (r+1)) :
      ext r (inU r x) = ext (r+1) x := LinearMap.congr_fun (hcomp r hr) x
  have coord (r : ℕ) (hr : r ≤ m) (x : F r) :
      read r (ext r x) = gr r x := LinearMap.congr_fun (hread r hr) x
  have kill (r : ℕ) (hr : r ≤ m) (x : F (r+1)) : gr r (inU r x) = 0 := by
    apply LinearMap.mem_ker.mp
    rw [← (hex r hr).1]
    exact ⟨x, rfl⟩
  have sep : ∀ r, r ≤ m+1 → ∀ x : F r,
      (∀ i, r ≤ i → i ≤ m → read i (ext r x) = 0) → x = 0 := by
    refine gc_down m (fun r => ∀ x : F r,
      (∀ i, r ≤ i → i ≤ m → read i (ext r x) = 0) → x = 0) ?_ ?_
    · exact fun x _ => @Subsingleton.elim _ htop x 0
    · intro r hr ih x hx
      have hmem : x ∈ LinearMap.range (inU r) := by
        rw [(hex r hr).1]
        exact LinearMap.mem_ker.mpr ((coord r hr x).symm.trans (hx r le_rfl hr))
      obtain ⟨v, hv⟩ := hmem
      have hv0 : v = 0 := by
        apply ih
        intro i hi him
        rw [← step r hr v, hv]
        exact hx i (by omega) him
      rw [← hv, hv0, map_zero]
  have extInj (r : ℕ) (hr : r ≤ m+1) : Function.Injective (ext r) := by
    intro x y hxy
    apply sub_eq_zero.mp
    apply sep r hr
    intro i _ _
    rw [map_sub, hxy, sub_self, map_zero]
  have inInj (r : ℕ) (hr : r ≤ m) : Function.Injective (inU r) := by
    intro x y hxy
    apply extInj (r+1) (by omega)
    rw [← step r hr x, ← step r hr y, hxy]
  have bzero (r : ℕ) (hr : r ≤ m) : bd r = 0 := by
    apply LinearMap.ext
    intro x
    have hx : bd r x ∈ LinearMap.ker (inU r) := by
      rw [← (hex r hr).2.2]
      exact ⟨x, rfl⟩
    change bd r x = 0
    apply inInj r hr
    rw [LinearMap.mem_ker.mp hx, map_zero]
  have grSurj (r : ℕ) (hr : r ≤ m) : Function.Surjective (gr r) := by
    intro y
    change y ∈ LinearMap.range (gr r)
    rw [(hex r hr).2.1]
    apply LinearMap.mem_ker.mpr
    simp only [bzero r hr, LinearMap.zero_apply]
  have realize : ∀ r, r ≤ m+1 → ∀ y : ∀ i, H i, ∃ x : F r,
      ∀ i, r ≤ i → i ≤ m → read i (ext r x) = y i := by
    refine gc_down m (fun r => ∀ y : ∀ i, H i, ∃ x : F r,
      ∀ i, r ≤ i → i ≤ m → read i (ext r x) = y i) ?_ ?_
    · intro y
      exact ⟨0, fun i hi him => False.elim (by omega)⟩
    · intro r hr ih y
      obtain ⟨x, hx⟩ := grSurj r hr (y r)
      obtain ⟨v, hv⟩ := ih (fun i => y i - read i (ext r x))
      refine ⟨x + inU r v, ?_⟩
      intro i hi him
      by_cases he : i = r
      · subst i
        rw [coord r hr, map_add, hx, kill r hr v]
        simp
      · have hv' := hv i (by omega) him
        rw [map_add, step r hr v, map_add, hv', add_comm, sub_add_cancel]
  let e : H 0 ≃ₗ[E] H 0 := (d₁.trans u).trans d₂.symm
  have he : (read 0).comp eig = e.toLinearMap := by
    apply LinearMap.ext
    intro x
    apply d₂.injective
    change d₂ (read 0 (eig x)) = d₂ (d₂.symm (u (d₁ x)))
    rw [heig, d₂.apply_symm_apply]
  refine ⟨fun r hr => ⟨bzero r hr, inInj r hr, extInj r (by omega), grSurj r hr⟩,
    ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x y hxy
    apply sub_eq_zero.mp
    apply sep 0 (Nat.zero_le _)
    intro i _ him
    rw [hzero, LinearMap.id_apply, map_sub, sub_eq_zero]
    exact congrFun hxy ⟨i, by omega⟩
  · intro y
    let y' : ∀ i, H i := fun i => if h : i < m+1 then y ⟨i, h⟩ else 0
    obtain ⟨x, hx⟩ := realize 0 (Nat.zero_le _) y'
    refine ⟨x, ?_⟩
    funext i
    have hi := hx i.val (Nat.zero_le _) (by omega)
    rw [hzero, LinearMap.id_apply] at hi
    simpa only [y', dif_pos i.isLt] using hi
  · intro i hi him
    induction i with
    | zero => omega
    | succ i ih =>
      have hl : i ≤ m := by omega
      apply LinearMap.ext
      intro y
      change read 0 (ext (i+1) y) = 0
      rw [← step i hl y]
      by_cases h : i = 0
      · subst i
        rw [coord 0 hl, kill 0 hl]
      · exact LinearMap.congr_fun (ih (by omega) (by omega)) (inU i y)
  · rw [he]
    exact e.bijective
  · refine ⟨eig.comp e.symm.toLinearMap, ?_⟩
    apply LinearMap.ext
    intro x
    change ((read 0).comp eig) (e.symm x) = x
    rw [he]
    exact e.apply_symm_apply x
set_option maxHeartbeats 1200000 in

theorem Conjectures.LanglandsBridges.GradedContactBoundaryAndSphericalQuotient : (by
  classical
  exact
    (∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 2],
      ∀ (u v d t r : k),
        let f := fun x : k => x*(x+u) + x*(x+v) + (x+u)*(x+v) + d + t*r
        (∀ x, f x = x^2 + u*v + d + t*r) ∧ ∃! x, f x = 0) ∧
    (∀ (E : Type) [Field E] [CharZero E]
      (L : Type) [AddCommGroup L] [Module E L] [FiniteDimensional E L]
      (σ : Module.End E L) (ω : E) (m : ℕ),
      let I := Fin m
      let state := I → Fin 3
      ∀ (A B mark : Finset I)
        (deg : I → ℤ) (H : ℤ → ℕ)
        (total openT closedT : state → ℤ → ℕ),
        let fixed := fun s : state => ∀ i ∈ mark, s i = 0
        let free := fun s : state => ∀ i ∈ A, s i ≠ 2
        let raw := fun s : state => ∃ i ∈ A, s i = 0
        let step := fun (q : state → ℤ → ℕ) (s : state) (i : I) =>
          ∀ j : ℤ, q s j ≤ q (Function.update s i 0) j + q (Function.update s i 1) (j+1)
        let last := fun i : I => if i ∈ mark then (0 : Fin 3) else 2
        let dropA := fun s : state => ∀ i, s i = if i ∈ A then 1 else last i
        let k := (A.card : ℤ)
        ω^3 = 1 → ω ≠ 1 → σ = 1 →
        (∀ i ∈ A, deg i = 1) → (∀ i ∈ B, deg i = -2) →
        (∀ i ∈ mark, deg i = -1 ∨ deg i = 0 ∨ deg i = 1) →
        (∀ s, fixed s → (∀ i, s i ≠ 2) → ∀ j,
          total s j ≤ Module.finrank E ↥(LinearMap.ker (σ - ω • (1 : Module.End E L)))) →
        (∀ s, fixed s → free s → ∀ i, s i = 2 → step total s i) →
        (∀ s, fixed s → ∀ i, s i = 2 → step closedT s i) →
        (∀ s, fixed s → ∀ i, s i = 2 →
          (∀ j, closedT (Function.update s i 0) j = 0) →
          ∀ j, closedT s j = closedT (Function.update s i 1) (j+1)) →
        (∀ s, fixed s → free s → (∀ j, total s j = 0) →
          ∀ j, closedT s j = openT s (j+1)) →
        (∀ s, fixed s → free s → raw s → ∀ j, openT s j = 0) →
        (∀ s, fixed s → dropA s → ∀ j, openT s j =
          if A ∪ B = Finset.univ then H (j-2*k-1) + H (j-2*k-2) else 0) →
        (∀ s, fixed s → free s → ∀ j, total s j = 0) ∧
        (∀ s, fixed s → raw s → ∀ j, closedT s j = 0) ∧
        (∀ s, fixed s → ∀ i ∈ A, s i = 2 →
          ∀ j, closedT s j = closedT (Function.update s i 1) (j+1)) ∧
        (∀ j, closedT last j =
          if mark = ∅ ∧ A ∪ B = Finset.univ then H (j-k) + H (j-k-1) else 0)) ∧
    ∀ (E : Type) [Field E] [CharZero E] (m : ℕ)
      (F H : ℕ → Type)
      [∀ i, AddCommGroup (F i)] [∀ i, Module E (F i)]
      [∀ i, AddCommGroup (H i)] [∀ i, Module E (H i)]
      (inU : ∀ r, F (r+1) →ₗ[E] F r)
      (gr : ∀ r, F r →ₗ[E] H r) (bd : ∀ r, H r →ₗ[E] F (r+1))
      (ext : ∀ r, F r →ₗ[E] F 0)
      (read : ∀ r, F 0 →ₗ[E] H r)
      (eig : H 0 →ₗ[E] F 0)
      (P Q : Type) [AddCommGroup P] [Module E P] [AddCommGroup Q] [Module E Q]
      (d₁ : H 0 ≃ₗ[E] P) (d₂ : H 0 ≃ₗ[E] Q) (u : P ≃ₗ[E] Q),
      Subsingleton (F (m+1)) →
      ext 0 = LinearMap.id →
      (∀ r ≤ m, (ext r).comp (inU r) = ext (r+1)) →
      (∀ r ≤ m, LinearMap.range (inU r) = LinearMap.ker (gr r) ∧
        LinearMap.range (gr r) = LinearMap.ker (bd r) ∧
        LinearMap.range (bd r) = LinearMap.ker (inU r)) →
      (∀ r ≤ m, (read r).comp (ext r) = gr r) →
      (∀ x, d₂ (read 0 (eig x)) = u (d₁ x)) →
      (∀ r ≤ m, bd r = 0 ∧ Function.Injective (inU r) ∧
        Function.Injective (ext r) ∧ Function.Surjective (gr r)) ∧
      Function.Bijective (fun x : F 0 => fun i : Fin (m+1) => read i.val x) ∧
      (∀ i, 0 < i → i ≤ m+1 → (read 0).comp (ext i) = 0) ∧
      Function.Bijective ((read 0).comp eig) ∧
      (∃ r : H 0 →ₗ[E] F 0, (read 0).comp r = LinearMap.id)) := by
  exact ⟨gc_contact, gc_state, gc_quotient⟩
