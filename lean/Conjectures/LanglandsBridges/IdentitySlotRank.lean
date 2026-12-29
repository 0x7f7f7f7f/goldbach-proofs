import Mathlib

namespace SlotRank
open Matrix Unitary Finset MulAction

lemma traceBound {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℝ)
    (h : A.IsHermitian) : A.trace ^ 2 ≤ (A.rank : ℝ) * (A * A).trace := by
  classical
  have hs : (A * A).trace = ∑ i, h.eigenvalues i ^ 2 := by
    conv_lhs => rw [h.spectral_theorem, ← map_mul, conjStarAlgAut_apply, trace_mul_cycle,
      coe_star_mul_self, one_mul, diagonal_mul_diagonal, trace_diagonal]
    simp [sq]
  rw [hs, h.trace_eq_sum_eigenvalues, h.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  have hc := sq_sum_le_card_mul_sum_sq (s := univ.filter fun i => h.eigenvalues i ≠ 0)
    (f := h.eigenvalues)
  have a (x : ℝ) : (if x = 0 then 0 else x) = x := by split <;> simp_all
  have b (x : ℝ) : (if x = 0 then 0 else x ^ 2) = x ^ 2 := by split <;> simp_all
  simpa [sum_filter, ite_not, a, b] using hc

lemma transfer {I K : Type} [Fintype I] [DecidableEq I] [Field K]
    (f : ℚ →+* K) (A : Matrix I I ℚ) : (A.map f).rank = A.rank := by
  classical
  obtain ⟨V,U,e,hV,hU,h⟩ := A.exists_rank_normal_form
  rw [← diagonal_one, ← diagonal_zero, fromBlocks_diagonal, submatrix_diagonal_equiv] at h
  have hv := hV.map (f.mapMatrix (m := I))
  have hu := hU.map (f.mapMatrix (m := I))
  change (f.mapMatrix A).rank = _
  rw [← rank_mul_eq_right_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).mp hv),
    ← rank_mul_eq_left_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).mp hu),
    ← map_mul, ← map_mul, h, RingHom.mapMatrix_apply, diagonal_map (map_zero f),
    rank_diagonal]
  conv_rhs => rw [← rank_mul_eq_right_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).mp hV),
    ← rank_mul_eq_left_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).mp hU), h, rank_diagonal]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => by simp only [map_ne_zero_iff f f.injective])

section
variable {G X : Type} [Group G] [Fintype G] [Fintype X] [MulAction G X] [DecidableEq X]

def hits {X : Type} [Fintype X] [MulAction G X] [DecidableEq X] (p q : G) : ℕ := Fintype.card {x : X // p • x = q • x}

lemma squares (p : G) [Fintype (Quotient (orbitRel G (X × X)))] :
    ∑ q : G, hits (X := X) p q ^ 2 =
      Fintype.card (Quotient (orbitRel G (X × X))) * Fintype.card G := by
  classical
  rw [← sum_card_fixedBy_eq_card_orbits_mul_card_group G (X × X)]
  refine Fintype.sum_equiv (Equiv.mulLeft p⁻¹) _ _ fun q => ?_
  rw [hits, sq, ← Fintype.card_prod]
  let S := {x : X // p • x = q • x}
  have he (a b : X) : (a,b) ∈ fixedBy (X × X) (p⁻¹ * q) ↔
      p • a = q • a ∧ p • b = q • b := by
    simp [mem_fixedBy, Prod.ext_iff, mul_smul, eq_inv_smul_iff, eq_comm]
  exact Fintype.card_congr
    { toFun := fun z : S × S => ⟨(z.1.val,z.2.val), (he _ _).mpr ⟨z.1.property,z.2.property⟩⟩
      invFun := fun z => (⟨z.val.1, ((he _ _).mp z.property).1⟩,
        ⟨z.val.2, ((he _ _).mp z.property).2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

variable {T : Type} [Fintype T] [DecidableEq T]

def cols (K : Type) [Field K] : Matrix (T × X × X) (T × G) K :=
  of fun z a => if z.1 = a.1 ∧ a.2 • z.2.1 = z.2.2 then 1 else 0

def gram (X : Type) [Fintype X] [MulAction G X] [DecidableEq X] :
    Matrix (T × G) (T × G) ℚ :=
  of fun a b => if a.1 = b.1 then (hits (X := X) a.2 b.2 : ℚ) else 0

lemma gram_eq (K : Type) [Field K] [CharZero K] :
    (gram (G := G) (T := T) X).map (algebraMap ℚ K) =
      (cols (T := T) (G := G) (X := X) K)ᵀ * cols K := by
  classical
  ext ⟨t,p⟩ ⟨u,q⟩
  refine Eq.trans ?_ (Matrix.mul_apply (M := (cols (T := T) (G := G) (X := X) K)ᵀ)
    (N := cols (T := T) (G := G) (X := X) K) (i := (t,p)) (k := (u,q))).symm
  rw [Fintype.sum_prod_type, sum_eq_single t]
  · by_cases h : t = u
    · subst u
      have entry : (gram (G := G) (T := T) X).map (algebraMap ℚ K) (t,p) (t,q) =
          ∑ x : X, if p • x = q • x then (1 : K) else 0 := by
        simp [gram, hits, Fintype.card_subtype]
      rw [entry, Fintype.sum_prod_type]
      simp only [transpose_apply, cols, of_apply, true_and]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_eq_single (p • x)]
      · simp [eq_comm]
      · intro y _ hy
        simp [Ne.symm hy]
      · simp
    · simp [gram, cols, h]
  · intro b _ hb
    simp [cols, hb]
  · simp

set_option maxHeartbeats 2000000 in
lemma bound (K : Type) [Field K] [CharZero K] [Nonempty T]
    [Fintype (Quotient (orbitRel G (X × X)))] :
    Fintype.card T * Fintype.card X ^ 2 ≤
      Fintype.card (Quotient (orbitRel G (X × X))) *
        (cols (T := T) (G := G) (X := X) K).rank := by
  classical
  let A := (gram (G := G) (T := T) X).map (algebraMap ℚ ℝ)
  have herm : A.IsHermitian := by
    unfold A
    rw [gram_eq]
    let B := cols (T := T) (G := G) (X := X) ℝ
    change (Bᵀ * B).IsHermitian
    rw [← show Bᴴ = Bᵀ by simp]
    exact isHermitian_conjTranspose_mul_self B
  have hr : A.rank ≤ (cols (T := T) (G := G) (X := X) K).rank := by
    unfold A
    rw [transfer, ← transfer (algebraMap ℚ K), gram_eq]
    exact rank_mul_le_right _ _
  have ht : A.trace = ((Fintype.card T * Fintype.card G * Fintype.card X : ℕ) : ℝ) := by
    simp [A, trace, diag_apply, gram, hits, Fintype.card_prod, mul_assoc]
  let c := Fintype.card (Quotient (orbitRel G (X × X)))
  have hu : (A * A).trace = ((Fintype.card T * Fintype.card G * (c * Fintype.card G) : ℕ) : ℝ) := by
    have row (t : T) (p : G) : (A * A) (t,p) (t,p) = ((c * Fintype.card G : ℕ) : ℝ) := by
      rw [show c * Fintype.card G = _ from (squares (X := X) p).symm, Matrix.mul_apply,
        Fintype.sum_prod_type, sum_eq_single t]
      · push_cast
        refine sum_congr rfl fun q _ => ?_
        rw [show A (t,q) (t,p) = A (t,p) (t,q) from by simpa using congrArg (fun M : Matrix (T × G) (T × G) ℝ => M (t,p) (t,q)) herm.eq]
        simp [A, gram, sq]
      · intro u _ h
        simp [A, gram, h]
      · simp
    simp [trace, diag_apply, row, mul_assoc]
  have hh := traceBound A herm
  rw [ht, hu] at hh
  have hn : (Fintype.card T * Fintype.card G * Fintype.card X) ^ 2 ≤
      A.rank * (Fintype.card T * Fintype.card G * (c * Fintype.card G)) := by exact_mod_cast hh
  apply le_trans _ (Nat.mul_le_mul_left c hr)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < Fintype.card T * Fintype.card G ^ 2 by positivity)
  convert hn using 1 <;> ring

end
abbrev W (n d : ℕ) := Fin n → Fin d
abbrev P (n : ℕ) := DomMulAct (Equiv.Perm (Fin n))

lemma orbits (n d : ℕ) [Fintype (Quotient (orbitRel (P n) (W n d × W n d)))] :
    Fintype.card (Quotient (orbitRel (P n) (W n d × W n d))) ≤
      Nat.choose (n + d ^ 2 - 1) n := by
  classical
  let Q := Quotient (orbitRel (P n) (W n d × W n d))
  let w (a : Q) (i : Fin n) := (a.out.1 i, a.out.2 i)
  let f (a : Q) : Sym (Fin d × Fin d) n :=
    ⟨univ.val.map (w a), by simp⟩
  have inj : Function.Injective f := by
    intro a b h
    have hcard (c : Fin d × Fin d) :
        Fintype.card {i // w a i = c} = Fintype.card {i // w b i = c} := by
      have hh := congrArg (fun z : Sym (Fin d × Fin d) n => z.val.count c) h
      simp only [f, Multiset.count_map] at hh
      rw [Fintype.card_subtype, Fintype.card_subtype]
      simp only [eq_comm (a := c)] at hh
      exact hh
    let e := fun c => Fintype.equivOfCardEq (hcard c)
    have he : orbitRel (P n) (W n d × W n d) a.out b.out := by
      rw [orbitRel_apply, mem_orbit_iff]
      refine ⟨DomMulAct.mk (Equiv.ofFiberEquiv e), ?_⟩
      exact Prod.ext (funext fun i => congrArg Prod.fst (Equiv.ofFiberEquiv_map e i))
        (funext fun i => congrArg Prod.snd (Equiv.ofFiberEquiv_map e i))
    exact a.out_eq.symm.trans ((Quotient.sound he).trans b.out_eq)
  have hc := Fintype.card_le_of_injective f inj
  rw [Sym.card_sym_eq_choose, Fintype.card_prod, Fintype.card_fin, ← sq, Nat.add_comm] at hc
  exact hc

end SlotRank

open SlotRank Matrix MulAction

set_option maxHeartbeats 3000000 in
theorem Conjectures.LanglandsBridges.IdentitySlotRank : (by
  classical
  exact
    ∀ (K : Type) [Field K] [CharZero K] (d m s : ℕ),
      0 < d → s ≤ m →
        let v : ((Fin s ↪ Fin m) × (Fin m → Fin d)) →
            (((Fin m → Fin d) × (Fin s → Fin d)) → K) :=
          fun p z =>
            if (∀ i : Fin s, z.1 (p.1 i) = z.2 i) ∧
                (∀ j : Fin m, j ∉ Set.range (fun i : Fin s => p.1 i) → z.1 j = p.2 j)
            then 1 else 0
        d ^ (m + s) ≤
          Nat.choose (s + d ^ 2 - 1) s * Module.finrank K (Submodule.span K (Set.range v))) := by

  intro K _ _ d m s hd hsm v
  classical
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hsm
  let : NeZero d := ⟨hd.ne'⟩
  let : Fintype (P s) := Fintype.ofEquiv _ DomMulAct.mk
  let : Fintype (Quotient (orbitRel (P s) (W s d × W s d))) := Fintype.ofFinite _
  let M := Matrix.of fun z a => v a z
  let r (z : W k d × W s d × W s d) := (Fin.append z.2.1 z.1, z.2.2)
  let c (a : W k d × P s) : (Fin s ↪ Fin (s + k)) × W (s + k) d :=
    ((DomMulAct.mk.symm a.2).toEmbedding.trans (Fin.castAddEmb k),
      Fin.append (fun _ => 0) a.1)
  have sub : M.submatrix r c = cols (T := W k d) (G := P s) (X := W s d) K := by
    ext ⟨t,x,y⟩ ⟨u,p⟩
    let e : Equiv.Perm (Fin s) := DomMulAct.mk.symm p
    have left (i : Fin s) : Fin.castAdd k i ∈ Set.range (fun j => Fin.castAdd k (e j)) :=
      ⟨e.symm i, by simp⟩
    have right (i : Fin k) : Fin.natAdd s i ∉ Set.range (fun j => Fin.castAdd k (e j)) := by
      rintro ⟨j,hj⟩
      have hv := congrArg Fin.val hj
      simp at hv
      omega
    simp only [M, submatrix_apply, of_apply, v, r, c, Function.Embedding.trans_apply,
      Equiv.toEmbedding_apply, Fin.castAddEmb_apply, Fin.append_left, cols]
    congr 1
    apply propext
    rw [Fin.forall_fin_add]
    rw [and_comm]
    apply and_congr
    · constructor
      · exact fun h => funext fun i => by simpa using h.2 i (right i)
      · rintro rfl
        exact ⟨fun i hi => (hi (left i)).elim, fun i _ => by simp⟩
    · exact ⟨fun h => funext h, fun h i => congrFun h i⟩
  have h := bound (T := W k d) (G := P s) (X := W s d) K
  rw [← sub] at h
  have hh := h.trans (Nat.mul_le_mul (orbits s d) (M.rank_submatrix_le r c))
  have hr : M.col = v := rfl
  rw [M.rank_eq_finrank_span_cols, hr] at hh
  simpa [W, Fintype.card_fun, ← pow_mul, ← pow_add, show s + k + s = k + s * 2 by omega] using hh
