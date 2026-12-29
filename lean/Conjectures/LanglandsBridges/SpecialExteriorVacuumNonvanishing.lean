import Mathlib
import Conjectures.LanglandsBridges.ExteriorTopGenerator

section SevAux

open Finset

variable {E J : Type} [Field E] [AddCommGroup J] [Module E J]

noncomputable def sevL {n : ℕ} (A : Fin n → Module.End E J) :
    (Fin n → E) →ₗ[E] Module.End E J :=
  ⟨⟨fun c => ∑ j, c j • A j, fun a b => by
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]⟩,
    fun r a => by
      simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]⟩

theorem sevL_apply {n : ℕ} (A : Fin n → Module.End E J) (c : Fin n → E) :
    sevL A c = ∑ j, c j • A j := rfl

def sevEv {n : ℕ} : Fin n → Fin n → E := fun i => Pi.single i 1

def sevFl {n : ℕ} (S : Finset (Fin n)) : List (Fin n) :=
  (List.finRange n).filter (fun i => decide (i ∈ S))

theorem sevL_ev {n : ℕ} (A : Fin n → Module.End E J) (i : Fin n) :
    sevL A (sevEv i) = A i := by
  rw [sevL_apply]
  simp [sevEv, Pi.single_apply]

theorem sevL_sq [CharZero E] {n : ℕ} (A : Fin n → Module.End E J)
    (hz : ∀ i, A i * A i = 0) (ha : ∀ i j, i ≠ j → A i * A j = -(A j * A i))
    (c : Fin n → E) : sevL A c * sevL A c = 0 := by
  have hexp : sevL A c * sevL A c = ∑ i, ∑ j, (c i * c j) • (A i * A j) := by
    rw [sevL_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [smul_mul_smul_comm]
  have hterm : ∀ i j, (c i * c j) • (A i * A j) = -((c j * c i) • (A j * A i)) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [hz i, smul_zero, neg_zero]
    · rw [ha i j hij, smul_neg, mul_comm (c i) (c j)]
  have hneg : (∑ i, ∑ j, (c i * c j) • (A i * A j)) =
      -(∑ i, ∑ j, (c i * c j) • (A i * A j)) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    exact hterm i j
  rw [hexp]
  have h2 := eq_neg_iff_add_eq_zero.mp hneg
  rw [← two_smul E] at h2
  rcases smul_eq_zero.mp h2 with h | h
  · exact absurd h two_ne_zero
  · exact h

theorem sevL_anti [CharZero E] {n : ℕ} (A : Fin n → Module.End E J)
    (hz : ∀ i, A i * A i = 0) (ha : ∀ i j, i ≠ j → A i * A j = -(A j * A i))
    (c d : Fin n → E) : sevL A c * sevL A d = -(sevL A d * sevL A c) := by
  have h := sevL_sq A hz ha (c + d)
  rw [map_add, add_mul, mul_add, mul_add, sevL_sq A hz ha c, sevL_sq A hz ha d,
    zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

theorem sev_kill [CharZero E] {n : ℕ} (A : Fin n → Module.End E J)
    (hz : ∀ i, A i * A i = 0) (ha : ∀ i j, i ≠ j → A i * A j = -(A j * A i))
    (y : Fin n → E) (ys : List (Fin n → E)) (hy : y ∈ ys) :
    sevL A y * (ys.map (sevL A)).prod = 0 := by
  induction ys with
  | nil => simp at hy
  | cons y' ys ih =>
    rw [List.map_cons, List.prod_cons]
    by_cases h : y' = y
    · rw [h, ← mul_assoc, sevL_sq A hz ha, zero_mul]
    · have hy' : y ∈ ys := by
        rcases List.mem_cons.mp hy with h1 | h1
        · exact absurd h1.symm h
        · exact h1
      rw [← mul_assoc, sevL_anti A hz ha, neg_mul, mul_assoc, ih hy', mul_zero, neg_zero]

theorem sev_dup [CharZero E] {n : ℕ} (A : Fin n → Module.End E J)
    (hz : ∀ i, A i * A i = 0) (ha : ∀ i j, i ≠ j → A i * A j = -(A j * A i))
    (ys : List (Fin n → E)) (hd : ¬ ys.Nodup) : (ys.map (sevL A)).prod = 0 := by
  induction ys with
  | nil => exact absurd List.nodup_nil hd
  | cons y ys ih =>
    rw [List.map_cons, List.prod_cons]
    by_cases hy : y ∈ ys
    · exact sev_kill A hz ha y ys hy
    · have hd' : ¬ ys.Nodup := fun h => hd (List.nodup_cons.mpr ⟨hy, h⟩)
      rw [ih hd', mul_zero]

noncomputable def sevQ {n : ℕ} (A : Fin n → Module.End E J) (l : List (Fin n))
    (z : Fin n → Fin n → E) : Module.End E J :=
  ((l.map z).map (sevL A)).prod

theorem sevQ_nil {n : ℕ} (A : Fin n → Module.End E J) (z : Fin n → Fin n → E) :
    sevQ A [] z = 1 := rfl

theorem sevQ_cons {n : ℕ} (A : Fin n → Module.End E J) (i : Fin n) (l : List (Fin n))
    (z : Fin n → Fin n → E) : sevQ A (i :: l) z = sevL A (z i) * sevQ A l z := by
  simp only [sevQ, List.map_cons, List.prod_cons]

theorem sevQ_append {n : ℕ} (A : Fin n → Module.End E J) (l1 l2 : List (Fin n))
    (z : Fin n → Fin n → E) : sevQ A (l1 ++ l2) z = sevQ A l1 z * sevQ A l2 z := by
  simp only [sevQ, List.map_append, List.prod_append]

theorem sevQ_congr {n : ℕ} (A : Fin n → Module.End E J) (l : List (Fin n))
    (z z' : Fin n → Fin n → E) (h : ∀ i ∈ l, z i = z' i) : sevQ A l z = sevQ A l z' := by
  simp only [sevQ]
  rw [List.map_congr_left h]

theorem sevQ_upd_add {n : ℕ} (A : Fin n → Module.End E J) [DecidableEq (Fin n)]
    (z : Fin n → Fin n → E) (i : Fin n) (a b : Fin n → E) :
    ∀ l : List (Fin n), l.Nodup → i ∈ l →
      sevQ A l (Function.update z i (a + b)) =
        sevQ A l (Function.update z i a) + sevQ A l (Function.update z i b) := by
  intro l
  induction l with
  | nil => intro _ h; simp at h
  | cons j l ih =>
    intro hl hi
    obtain ⟨hj, hl'⟩ := List.nodup_cons.mp hl
    rw [sevQ_cons, sevQ_cons, sevQ_cons]
    by_cases hji : j = i
    · rw [hji] at hj ⊢
      have ht : ∀ x, sevQ A l (Function.update z i x) = sevQ A l z := by
        intro x
        apply sevQ_congr
        intro k hk
        exact Function.update_of_ne (fun h => hj (by rw [← h]; exact hk)) _ _
      rw [ht, ht, ht, Function.update_self, Function.update_self, Function.update_self,
        map_add, add_mul]
    · have hi' : i ∈ l := by
        rcases List.mem_cons.mp hi with h1 | h1
        · exact absurd h1.symm hji
        · exact h1
      rw [Function.update_of_ne hji, Function.update_of_ne hji, Function.update_of_ne hji,
        ih hl' hi', mul_add]

theorem sevQ_upd_smul {n : ℕ} (A : Fin n → Module.End E J) [DecidableEq (Fin n)]
    (z : Fin n → Fin n → E) (i : Fin n) (r : E) (a : Fin n → E) :
    ∀ l : List (Fin n), l.Nodup → i ∈ l →
      sevQ A l (Function.update z i (r • a)) = r • sevQ A l (Function.update z i a) := by
  intro l
  induction l with
  | nil => intro _ h; simp at h
  | cons j l ih =>
    intro hl hi
    obtain ⟨hj, hl'⟩ := List.nodup_cons.mp hl
    rw [sevQ_cons, sevQ_cons]
    by_cases hji : j = i
    · rw [hji] at hj ⊢
      have ht : ∀ x, sevQ A l (Function.update z i x) = sevQ A l z := by
        intro x
        apply sevQ_congr
        intro k hk
        exact Function.update_of_ne (fun h => hj (by rw [← h]; exact hk)) _ _
      rw [ht, ht, Function.update_self, Function.update_self, map_smul, smul_mul_assoc]
    · have hi' : i ∈ l := by
        rcases List.mem_cons.mp hi with h1 | h1
        · exact absurd h1.symm hji
        · exact h1
      rw [Function.update_of_ne hji, Function.update_of_ne hji, ih hl' hi', mul_smul_comm]

noncomputable def sevAlt [CharZero E] {n : ℕ} (A : Fin n → Module.End E J)
    (hz : ∀ i, A i * A i = 0) (ha : ∀ i j, i ≠ j → A i * A j = -(A j * A i))
    (l : List (Fin n)) (hl : l.Nodup) (hall : ∀ i, i ∈ l) (φ : J →ₗ[E] E) (w : J) :
    (Fin n → E) [⋀^Fin n]→ₗ[E] E where
  toFun z := φ (sevQ A l z w)
  map_update_add' z i a b := by
    rw [sevQ_upd_add A z i a b l hl (hall i), LinearMap.add_apply, map_add]
  map_update_smul' z i r a := by
    rw [sevQ_upd_smul A z i r a l hl (hall i), LinearMap.smul_apply, map_smul]
    simp only [smul_eq_mul, RingHom.id_apply]
  map_eq_zero_of_eq' z i j hij hne := by
    have hnd : ¬ (l.map z).Nodup := fun h =>
      hne (List.inj_on_of_nodup_map h (hall i) (hall j) hij)
    rw [sevQ, sev_dup A hz ha _ hnd, LinearMap.zero_apply, map_zero]

theorem sev_alt_eq [CharZero E] {n : ℕ} (A : Fin n → Module.End E J)
    (hz : ∀ i, A i * A i = 0) (ha : ∀ i j, i ≠ j → A i * A j = -(A j * A i))
    (l : List (Fin n)) (hl : l.Nodup) (hall : ∀ i, i ∈ l) (φ : J →ₗ[E] E) (w : J)
    (z : Fin n → Fin n → E) :
    φ (sevQ A l z w) = φ (sevQ A l sevEv w) * (Pi.basisFun E (Fin n)).det z := by
  have h := AlternatingMap.eq_smul_basis_det (Pi.basisFun E (Fin n))
    (sevAlt A hz ha l hl hall φ w)
  have h2 := congrArg (fun f => f z) h
  have hb : (⇑(Pi.basisFun E (Fin n)) : Fin n → Fin n → E) = sevEv := by
    funext i
    simp [sevEv]
  simp only [AlternatingMap.smul_apply, smul_eq_mul] at h2
  rw [hb] at h2
  exact h2

theorem sev_det_expand {n : ℕ} (C : Matrix (Fin n) (Fin n) E) :
    ∑ S : Finset (Fin n), (Pi.basisFun E (Fin n)).det
      (fun i => if i ∈ S then (fun j => C j i) else Pi.single i 1) = (1 + C).det := by
  rw [Pi.basisFun_det]
  have h := (Matrix.detRowAlternating (n := Fin n) (R := E)).toMultilinearMap.map_add_univ
    (fun i j => C j i) (fun i => Pi.single i 1)
  simp only [AlternatingMap.coe_multilinearMap] at h
  have h3 : ((fun i j => C j i) + (fun i => Pi.single i (1:E)) : Fin n → Fin n → E) =
      (1 + C).transpose := by
    ext i j
    simp [Matrix.transpose_apply, Matrix.one_apply, Pi.single_apply, add_comm]
  rw [h3] at h
  have h4 : (1 + C).det = Matrix.detRowAlternating (1 + C).transpose :=
    (Matrix.det_transpose (1 + C)).symm
  rw [h4, h]
  rfl

theorem sev_list_ite {M : Type} [Monoid M] {n : ℕ} (S : Finset (Fin n)) (f : Fin n → M) :
    ∀ l : List (Fin n), (l.map (fun i => if i ∈ S then f i else 1)).prod =
      ((l.filter (fun i => decide (i ∈ S))).map f).prod := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : a ∈ S
    · simp [List.filter_cons, h, ih]
    · simp [List.filter_cons, h, ih]

theorem sev_trace [CharZero E] [FiniteDimensional E J] {n : ℕ} (A : Fin n → Module.End E J)
    (hz : ∀ i, A i * A i = 0) (ha : ∀ i j, i ≠ j → A i * A j = -(A j * A i))
    (G : Module.End E J) (C : Matrix (Fin n) (Fin n) E) (v : J)
    (hG : Function.Injective G)
    (hGA : ∀ i, G * A i = sevL A (fun j => C j i) * G)
    (hli : LinearIndependent E (fun S : Finset (Fin n) =>
      (List.ofFn (fun i => if i ∈ S then A i else 1)).prod v))
    (hfin : Module.finrank E J = 2 ^ n) :
    ∃ u : E, u ≠ 0 ∧ LinearMap.trace E J G = u * (1 + C).det := by
  have hcard : Fintype.card (Finset (Fin n)) = Module.finrank E J := by
    rw [Fintype.card_finset, Fintype.card_fin, hfin]
  set b := basisOfLinearIndependentOfCardEqFinrank hli hcard with hbdef
  have hb : ∀ S, b S = (List.ofFn (fun i => if i ∈ S then A i else 1)).prod v := by
    intro S
    rw [hbdef, coe_basisOfLinearIndependentOfCardEqFinrank]
  have hmulapp : ∀ (X Y : Module.End E J) (y : J), X (Y y) = (X * Y) y := fun _ _ _ => rfl
  have hPQ : ∀ S : Finset (Fin n), (List.ofFn (fun i => if i ∈ S then A i else 1)).prod =
      sevQ A (sevFl S) sevEv := by
    intro S
    rw [List.ofFn_eq_map, sev_list_ite, sevQ, sevFl, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply, sevL_ev]
  have hb' : ∀ S, b S = sevQ A (sevFl S) sevEv v := fun S => by rw [hb, hPQ]
  have hfl_nodup : ∀ S : Finset (Fin n), (sevFl S).Nodup := fun S =>
    (List.nodup_finRange n).filter _
  have hfl_mem : ∀ (S : Finset (Fin n)) (i : Fin n), i ∈ sevFl S ↔ i ∈ S := by
    intro S i
    simp [sevFl, List.mem_filter, List.mem_finRange]
  have hfl_toFinset : ∀ S : Finset (Fin n), (sevFl S).toFinset = S := by
    intro S
    ext i
    rw [List.mem_toFinset, hfl_mem]
  have hfl_empty : sevFl (∅ : Finset (Fin n)) = [] := by
    simp [sevFl]
  have hev_inj : Function.Injective (sevEv : Fin n → Fin n → E) := by
    intro i j h
    have h' := congrFun h i
    by_contra hij
    simp [sevEv, Pi.single_apply, hij] at h'
  have hQdup : ∀ l : List (Fin n), ¬ l.Nodup → sevQ A l sevEv = 0 := by
    intro l hl
    unfold sevQ
    exact sev_dup A hz ha _ (fun h => hl (List.Nodup.of_map _ h))
  have hdupl : ∀ (l1 l2 : List (Fin n)) (i : Fin n), i ∈ l1 → i ∈ l2 → ¬ (l1 ++ l2).Nodup := by
    intro l1 l2 i h1 h2 hnd
    exact List.disjoint_of_nodup_append hnd h1 h2
  have hτb : ∀ R, b.coord Finset.univ (b R) = if R = Finset.univ then 1 else 0 := by
    intro R
    rw [b.coord_apply, b.repr_self, Finsupp.single_apply]
  have hact : ∀ (R : Finset (Fin n)) (l : List (Fin n)), l.Nodup → (∀ i ∈ l, i ∉ R) →
      ∃ c : E, c ≠ 0 ∧ sevQ A l sevEv * (List.ofFn (fun j => if j ∈ R then A j else 1)).prod =
        c • (List.ofFn (fun j => if j ∈ R ∪ l.toFinset then A j else 1)).prod := by
    intro R l
    induction l with
    | nil =>
      intro _ _
      exact ⟨1, one_ne_zero, by simp [sevQ_nil]⟩
    | cons i l ih =>
      intro hl hdisj
      obtain ⟨hi, hl'⟩ := List.nodup_cons.mp hl
      obtain ⟨c, hc, heq⟩ := ih hl' (fun j hj => hdisj j (List.mem_cons_of_mem i hj))
      have hiR : i ∉ R ∪ l.toFinset := by
        rw [Finset.mem_union, List.mem_toFinset, not_or]
        exact ⟨hdisj i List.mem_cons_self, hi⟩
      have hact0 := ExtG.act n A hz ha (R ∪ l.toFinset) i
      try dsimp only at hact0
      obtain ⟨c', hc', heq'⟩ := hact0.2 hiR
      refine ⟨c * c', mul_ne_zero hc hc', ?_⟩
      rw [sevQ_cons, sevL_ev, mul_assoc, heq, mul_smul_comm, heq', smul_smul,
        List.toFinset_cons, Finset.union_insert]
  have hfull : ∀ l : List (Fin n), (∀ i, i ∈ l) → ∀ y,
      sevQ A l sevEv y = b.repr y ∅ • sevQ A l sevEv v := by
    intro l hl y
    conv_lhs => rw [← b.sum_repr y]
    rw [map_sum, Finset.sum_eq_single (∅ : Finset (Fin n))]
    · rw [map_smul, hb' ∅, hfl_empty, sevQ_nil, Module.End.one_apply]
    · intro T _ hT
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hT
      rw [map_smul, hb' T, hmulapp, ← sevQ_append,
        hQdup _ (hdupl l (sevFl T) i (hl i) ((hfl_mem T i).mpr hi)), LinearMap.zero_apply,
        smul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hκ : ∀ S : Finset (Fin n), b.coord Finset.univ (sevQ A (sevFl Sᶜ) sevEv (b S)) ≠ 0 := by
    intro S
    obtain ⟨c, hc, heq⟩ := hact S (sevFl Sᶜ) (hfl_nodup _) (fun i hi hiS => by
      rw [hfl_mem, Finset.mem_compl] at hi
      exact hi hiS)
    rw [hfl_toFinset, Finset.union_compl] at heq
    have h1 : b.coord Finset.univ (sevQ A (sevFl Sᶜ) sevEv (b S)) = c := by
      rw [hb S, hmulapp, heq, LinearMap.smul_apply, map_smul, ← hb, hτb, if_pos rfl,
        smul_eq_mul, mul_one]
    rw [h1]
    exact hc
  have hdual : ∀ (S : Finset (Fin n)) (x : J),
      b.coord Finset.univ (sevQ A (sevFl Sᶜ) sevEv x) =
        b.repr x S * b.coord Finset.univ (sevQ A (sevFl Sᶜ) sevEv (b S)) := by
    intro S x
    conv_lhs => rw [← b.sum_repr x]
    rw [map_sum, map_sum, Finset.sum_eq_single S]
    · rw [map_smul, map_smul, smul_eq_mul]
    · intro T _ hTS
      rw [map_smul, map_smul, smul_eq_mul]
      suffices hsuf : b.coord Finset.univ (sevQ A (sevFl Sᶜ) sevEv (b T)) = 0 by
        rw [hsuf, mul_zero]
      by_cases hsub : ∃ i ∈ T, i ∉ S
      · obtain ⟨i, hiT, hiS⟩ := hsub
        rw [hb' T, hmulapp, ← sevQ_append,
          hQdup _ (hdupl _ _ i ((hfl_mem _ i).mpr (Finset.mem_compl.mpr hiS))
            ((hfl_mem T i).mpr hiT)), LinearMap.zero_apply, map_zero]
      · have hsub' : ∀ i ∈ T, i ∈ S := by
          intro i hi
          by_contra hiS
          exact hsub ⟨i, hi, hiS⟩
        obtain ⟨c, hc, heq⟩ := hact T (sevFl Sᶜ) (hfl_nodup _) (fun i hi hiT => by
          rw [hfl_mem, Finset.mem_compl] at hi
          exact hi (hsub' i hiT))
        rw [hfl_toFinset] at heq
        have hne : T ∪ Sᶜ ≠ Finset.univ := by
          intro hU
          apply hTS
          ext i
          constructor
          · intro hi
            exact hsub' i hi
          · intro hi
            have hmem : i ∈ T ∪ Sᶜ := by
              rw [hU]
              exact Finset.mem_univ i
            rcases Finset.mem_union.mp hmem with h | h
            · exact h
            · exact absurd hi (Finset.mem_compl.mp h)
        rw [hb T, hmulapp, heq, LinearMap.smul_apply, map_smul, ← hb, hτb, if_neg hne,
          smul_zero]
    · intro h
      exact absurd (Finset.mem_univ S) h
  have hGQ : ∀ l : List (Fin n), G * sevQ A l sevEv = sevQ A l (fun i j => C j i) * G := by
    intro l
    induction l with
    | nil => rw [sevQ_nil, sevQ_nil, mul_one, one_mul]
    | cons i l ih =>
      rw [sevQ_cons, sevQ_cons, sevL_ev, ← mul_assoc G, hGA i,
        mul_assoc (sevL A (fun j => C j i)) G, ih, ← mul_assoc]
  have hdiag : ∀ S : Finset (Fin n), b.repr (G (b S)) S =
      b.repr (G v) ∅ * (Pi.basisFun E (Fin n)).det
        (fun i => if i ∈ S then (fun j => C j i) else Pi.single i 1) := by
    intro S
    set zS : Fin n → Fin n → E := fun i => if i ∈ S then (fun j => C j i) else Pi.single i 1
      with hzS
    have hlS_nodup : (sevFl Sᶜ ++ sevFl S).Nodup := by
      refine List.Nodup.append (hfl_nodup _) (hfl_nodup _) ?_
      intro i h1 h2
      rw [hfl_mem, Finset.mem_compl] at h1
      rw [hfl_mem] at h2
      exact h1 h2
    have hlS_all : ∀ i, i ∈ sevFl Sᶜ ++ sevFl S := by
      intro i
      rw [List.mem_append, hfl_mem, hfl_mem, Finset.mem_compl]
      by_cases h : i ∈ S
      · exact Or.inr h
      · exact Or.inl h
    have hb1 : G (b S) = sevQ A (sevFl S) (fun i j => C j i) (G v) := by
      rw [hb' S, hmulapp G, hGQ, ← hmulapp]
    have e1 : sevQ A (sevFl Sᶜ) sevEv = sevQ A (sevFl Sᶜ) zS := by
      apply sevQ_congr
      intro i hi
      rw [hfl_mem, Finset.mem_compl] at hi
      simp [hzS, hi, sevEv]
    have e2 : sevQ A (sevFl S) (fun i j => C j i) = sevQ A (sevFl S) zS := by
      apply sevQ_congr
      intro i hi
      rw [hfl_mem] at hi
      simp [hzS, hi]
    have hc1 : sevQ A (sevFl Sᶜ) sevEv (sevQ A (sevFl S) (fun i j => C j i) (G v)) =
        sevQ A (sevFl Sᶜ ++ sevFl S) zS (G v) := by
      rw [e1, e2, sevQ_append]
      rfl
    have halt := sev_alt_eq A hz ha (sevFl Sᶜ ++ sevFl S) hlS_nodup hlS_all
      (b.coord Finset.univ) (G v) zS
    have hfl := hfull (sevFl Sᶜ ++ sevFl S) hlS_all (G v)
    have hκS : sevQ A (sevFl Sᶜ ++ sevFl S) sevEv v = sevQ A (sevFl Sᶜ) sevEv (b S) := by
      rw [sevQ_append, hb' S]
      rfl
    have hlhs : b.coord Finset.univ (sevQ A (sevFl Sᶜ) sevEv (G (b S))) =
        b.repr (G v) ∅ * b.coord Finset.univ (sevQ A (sevFl Sᶜ) sevEv (b S)) *
          (Pi.basisFun E (Fin n)).det zS := by
      rw [hb1, hc1, halt, hfl, map_smul, smul_eq_mul, hκS]
    have hfinal : b.repr (G (b S)) S * b.coord Finset.univ (sevQ A (sevFl Sᶜ) sevEv (b S)) =
        (b.repr (G v) ∅ * (Pi.basisFun E (Fin n)).det zS) *
          b.coord Finset.univ (sevQ A (sevFl Sᶜ) sevEv (b S)) := by
      rw [← hdual S (G (b S)), hlhs]
      ring
    exact mul_right_cancel₀ (hκ S) hfinal
  have hu : b.repr (G v) ∅ ≠ 0 := by
    intro hu0
    have hall_univ : ∀ i, i ∈ sevFl (Finset.univ : Finset (Fin n)) := fun i =>
      (hfl_mem _ i).mpr (Finset.mem_univ i)
    have h1' : sevQ A (sevFl Finset.univ) sevEv (G v) = 0 := by
      rw [hfull _ hall_univ (G v), hu0, zero_smul]
    have hGb : G (b Finset.univ) = sevQ A (sevFl Finset.univ) (fun i j => C j i) (G v) := by
      rw [hb' Finset.univ, hmulapp G, hGQ, ← hmulapp]
    have h2' : G (b Finset.univ) = 0 := by
      rw [hGb, ← b.forall_coord_eq_zero_iff]
      intro R
      rw [sev_alt_eq A hz ha _ (hfl_nodup _) hall_univ (b.coord R) (G v) (fun i j => C j i),
        h1', map_zero, zero_mul]
    exact b.ne_zero Finset.univ (hG (h2'.trans (map_zero G).symm))
  refine ⟨b.repr (G v) ∅, hu, ?_⟩
  rw [LinearMap.trace_eq_matrix_trace E b G]
  have hsum : (LinearMap.toMatrix b b G).trace = ∑ S, b.repr (G (b S)) S := by
    simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]
  rw [hsum, Finset.sum_congr rfl (fun S _ => hdiag S), ← Finset.mul_sum, sev_det_expand]

end SevAux

theorem Conjectures.LanglandsBridges.SpecialExteriorVacuumNonvanishing : (by
  classical
  exact
    ∀ (E J X I : Type) [Field E] [CharZero E] [AddCommGroup J] [Module E J]
      [FiniteDimensional E J] [Fintype I] (n : ℕ)
      (A : Fin n → Module.End E J) (P : Module.End E J) (F : J ≃ₗ[E] J)
      (B : Matrix (Fin n) (Fin n) E)
      (point : I → X) (weight : I → E) (stalk : X → E),
      let T := P * F.toLinearMap
      let str := LinearMap.trace E J T
      let spec := Matrix.det (1 - B)
      let prod := fun S : Finset (Fin n) =>
        (List.ofFn (fun i : Fin n => if i ∈ S then A i else 1)).prod
      ((∀ i, A i * A i = 0) →
       (∀ i j, (i ≠ j → A i * A j = -(A j * A i))) →
       P * P = 1 → P * F.toLinearMap = F.toLinearMap * P →
       (∀ i, P * A i = -(A i * P)) →
       (∀ i, F.toLinearMap * A i =
          (∑ j, B j i • A j) * F.toLinearMap) →
       str = (∑ i, weight i * stalk (point i)) →
       spec ≠ 0 → Module.finrank E J ≤ 2^n → prod Finset.univ ≠ 0 →
       Module.finrank E J = 2^n ∧
       (∃ v : J, Function.Bijective (fun c : Finset (Fin n) → E =>
         ∑ S, c S • prod S v)) ∧
       (∃ u : E, u ≠ 0 ∧ str = u * spec) ∧
       ∃ x : X, stalk x ≠ 0)) := by
  intro E J X I _ _ _ _ _ _ n A P F B point weight stalk T str spec prod
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  obtain ⟨v, hv⟩ : ∃ v, prod Finset.univ v ≠ 0 := by
    by_contra hcon
    apply h10
    ext x
    by_contra hx
    exact hcon ⟨x, by simpa using hx⟩
  have htop := Conjectures.LanglandsBridges.ExteriorTopGenerator E J n A v h1 h2
  try dsimp only at htop
  obtain ⟨hli, hbij⟩ := htop hv
  have hcardle := hli.fintype_card_le_finrank
  rw [Fintype.card_finset, Fintype.card_fin] at hcardle
  have hfin : Module.finrank E J = 2 ^ n := le_antisymm h9 hcardle
  have hPP : ∀ z, P (P z) = z := fun z => by
    simpa using congrArg (fun f : Module.End E J => f z) h3
  have hG : Function.Injective T := by
    intro x y hxy
    have h' : P (F x) = P (F y) := hxy
    have h'' : P (P (F x)) = P (P (F y)) := by rw [h']
    rw [hPP, hPP] at h''
    exact F.injective h''
  have hGA : ∀ i, T * A i = sevL A (fun j => (-B) j i) * T := by
    intro i
    have hPsum : P * (∑ j, B j i • A j) = -(∑ j, B j i • A j) * P := by
      rw [Finset.mul_sum, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [mul_smul_comm, h5 j, smul_mul_assoc, smul_neg]
    have hL : sevL A (fun j => (-B) j i) = -(∑ j, B j i • A j) := by
      rw [sevL_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Matrix.neg_apply, neg_smul]
    show P * F.toLinearMap * A i = sevL A (fun j => (-B) j i) * (P * F.toLinearMap)
    rw [hL, mul_assoc, h6 i, ← mul_assoc P, hPsum, mul_assoc]
  obtain ⟨u, hu, htr⟩ := sev_trace A h1 h2 T (-B) v hG hGA hli hfin
  have hdet : (1 + -B).det = spec := by
    show (1 + -B).det = (1 - B).det
    rw [sub_eq_add_neg]
  have hstr : str = u * spec := by
    rw [← hdet]
    exact htr
  have hstr0 : str ≠ 0 := by
    rw [hstr]
    exact mul_ne_zero hu h8
  refine ⟨hfin, ⟨v, hbij hfin.le⟩, ⟨u, hu, hstr⟩, ?_⟩
  by_contra hcon
  apply hstr0
  rw [h7]
  apply Finset.sum_eq_zero
  intro i _
  have hzero : stalk (point i) = 0 := by
    by_contra hne
    exact hcon ⟨point i, hne⟩
  rw [hzero, mul_zero]
