import Mathlib
import Conjectures.CenterManuscripts.HqqIntegerDefinition
import Conjectures.CenterManuscripts.CuspDegreeBoundary.DprmCore.BrFinal

/-! Assembly: the universal Diophantine family of DprmCore.dprm_universal with natural unknowns,
written as sums of four integer squares, integrality of each square root forced by the integer
definition over Q (HqqIntegerDefinition), and a gate degree reduction to total degree four. -/

namespace HqqUniversalFamilyAux

open MvPolynomial

theorem elim_comp_map {ι α β : Type} (x : ι → ℚ) (y : β → ℚ) (f : α → β) :
    Sum.elim x y ∘ Sum.map id f = Sum.elim x (y ∘ f) := by
  funext s; cases s <;> rfl

theorem gate_rep {ι : Type} (R : MvPolynomial ι ℤ) :
    ∃ (k : ℕ) (G o : MvPolynomial (ι ⊕ Fin k) ℤ), G.totalDegree ≤ 4 ∧ o.totalDegree ≤ 1 ∧
      (∀ v : ι ⊕ Fin k → ℚ, 0 ≤ aeval v G) ∧
      (∀ (x : ι → ℚ) (y : Fin k → ℚ), aeval (Sum.elim x y) G = 0 →
        aeval (Sum.elim x y) o = aeval x R) ∧
      (∀ x : ι → ℚ, ∃ y : Fin k → ℚ, aeval (Sum.elim x y) G = 0) := by
  induction R using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, 0, C a, by simp, by rw [totalDegree_C]; norm_num, by simp, ?_, fun x => ⟨Fin.elim0, by simp⟩⟩
    intro x y _
    simp
  | add p q hp hq =>
    obtain ⟨k1, G1, o1, hG1, ho1, hn1, hs1, hc1⟩ := hp
    obtain ⟨k2, G2, o2, hG2, ho2, hn2, hs2, hc2⟩ := hq
    let e1 : ι ⊕ Fin k1 → ι ⊕ Fin (k1 + k2) := Sum.map id (Fin.castAdd k2)
    let e2 : ι ⊕ Fin k2 → ι ⊕ Fin (k1 + k2) := Sum.map id (Fin.natAdd k1)
    refine ⟨k1 + k2, rename e1 G1 + rename e2 G2, rename e1 o1 + rename e2 o2, ?_, ?_, ?_, ?_, ?_⟩
    · exact (totalDegree_add _ _).trans (max_le ((totalDegree_rename_le _ _).trans hG1)
        ((totalDegree_rename_le _ _).trans hG2))
    · exact (totalDegree_add _ _).trans (max_le ((totalDegree_rename_le _ _).trans ho1)
        ((totalDegree_rename_le _ _).trans ho2))
    · intro v
      rw [map_add, aeval_rename, aeval_rename]
      exact add_nonneg (hn1 _) (hn2 _)
    · intro x y h
      rw [map_add, aeval_rename, aeval_rename, elim_comp_map, elim_comp_map] at h
      rw [map_add, aeval_rename, aeval_rename, elim_comp_map, elim_comp_map]
      obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (hn1 _) (hn2 _)).1 h
      rw [hs1 _ _ h1, hs2 _ _ h2, map_add]
    · intro x
      obtain ⟨y1, hy1⟩ := hc1 x
      obtain ⟨y2, hy2⟩ := hc2 x
      refine ⟨Fin.append y1 y2, ?_⟩
      have ha : Fin.append y1 y2 ∘ Fin.castAdd k2 = y1 := funext (Fin.append_left y1 y2)
      have hb : Fin.append y1 y2 ∘ Fin.natAdd k1 = y2 := funext (Fin.append_right y1 y2)
      rw [map_add, aeval_rename, aeval_rename, elim_comp_map, elim_comp_map, ha, hb, hy1, hy2]
      norm_num
  | mul_X p i hp =>
    obtain ⟨k, G, o, hG, ho, hn, hs, hc⟩ := hp
    let e : ι ⊕ Fin k → ι ⊕ Fin (k+1) := Sum.map id Fin.castSucc
    let z : ι ⊕ Fin (k+1) := Sum.inr (Fin.last k)
    let g : MvPolynomial (ι ⊕ Fin (k+1)) ℤ := X z - rename e o * X (Sum.inl i)
    have hg : g.totalDegree ≤ 2 := by
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · rw [totalDegree_X]; norm_num
      · refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_X]
        have := (totalDegree_rename_le e o).trans ho
        omega
    refine ⟨k+1, rename e G + g^2, X z, ?_, ?_, ?_, ?_, ?_⟩
    · refine (totalDegree_add _ _).trans (max_le ((totalDegree_rename_le _ _).trans hG) ?_)
      exact (totalDegree_pow _ _).trans (by omega)
    · exact (totalDegree_X _).le
    · intro v
      rw [map_add, map_pow, aeval_rename]
      exact add_nonneg (hn _) (sq_nonneg _)
    · intro x y h
      rw [map_add, map_pow, aeval_rename, elim_comp_map] at h
      obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (hn _) (sq_nonneg _)).1 h
      have h3 : aeval (Sum.elim x y) g = 0 := pow_eq_zero_iff two_ne_zero |>.1 h2
      have h4 : aeval (Sum.elim x y) g = y (Fin.last k) -
          aeval (Sum.elim x (y ∘ Fin.castSucc)) o * x i := by
        simp only [g, z, e, map_sub, map_mul, aeval_X, aeval_rename, elim_comp_map, Sum.elim_inl,
          Sum.elim_inr]
      rw [h4, hs _ _ h1] at h3
      rw [map_mul, aeval_X, aeval_X]
      simp only [z, Sum.elim_inr]
      linarith
    · intro x
      obtain ⟨y0, hy0⟩ := hc x
      refine ⟨(Fin.snoc y0 (aeval (Sum.elim x y0) o * x i) : Fin (k+1) → ℚ), ?_⟩
      have hcs : ((Fin.snoc y0 (aeval (Sum.elim x y0) o * x i) : Fin (k+1) → ℚ) ∘
          Fin.castSucc) = y0 := funext (fun j => Fin.snoc_castSucc (α := fun _ => ℚ) _ _ _)
      have hl : (Fin.snoc y0 (aeval (Sum.elim x y0) o * x i) : Fin (k+1) → ℚ) (Fin.last k) =
          aeval (Sum.elim x y0) o * x i := Fin.snoc_last (α := fun _ => ℚ) _ _
      rw [map_add, map_pow, aeval_rename, elim_comp_map, hcs, hy0, zero_add]
      simp only [g, z, e, map_sub, map_mul, aeval_X, aeval_rename, elim_comp_map, hcs, Sum.elim_inl,
        Sum.elim_inr, hl, sub_self]
      norm_num

theorem cast_eval {σ : Type} (f : σ → ℤ) (U : MvPolynomial σ ℤ) :
    ((MvPolynomial.eval f U : ℤ) : ℚ) = MvPolynomial.aeval (fun s => (f s : ℚ)) U := by
  induction U using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp => simp [hp]

theorem sum_sq_zero {α : Type} (s : Finset α) (f : α → ℚ) (h : ∑ a ∈ s, f a ^ 2 = 0) :
    ∀ a ∈ s, f a = 0 := by
  intro a ha
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => sq_nonneg (f b))).1 h a ha
  exact pow_eq_zero_iff two_ne_zero |>.1 this

end HqqUniversalFamilyAux

theorem Conjectures.CenterManuscripts.HqqUniversalFamily : (by
  classical
  exact ∃ m : ℕ, ∃ P : MvPolynomial (Fin 2 ⊕ Fin m) ℤ, P.totalDegree ≤ 4 ∧ ∀ W : ℕ → Prop, REPred W → ∃ i : ℕ, ∀ e : ℕ, (W e ↔ ∃ x : (Fin m → ℚ), MvPolynomial.aeval (Sum.elim (![ (i:ℚ), (e:ℚ)] : Fin 2 → ℚ) x) P = 0)) := by
  classical
  obtain ⟨mI, PI, hPI⟩ := Conjectures.CenterManuscripts.HqqIntegerDefinition
  obtain ⟨mU, U, hU, -⟩ := DprmCore.dprm_universal'
  let V := Fin mU × Fin 4 × Fin (mI + 1)
  let guard : Fin mU → Fin 4 → MvPolynomial (Fin 2 ⊕ V) ℤ := fun j l =>
    MvPolynomial.rename (fun s : Fin (mI+1) => (Sum.inr (j, l, s) : Fin 2 ⊕ V)) PI
  let tpol : Fin mU → MvPolynomial (Fin 2 ⊕ V) ℤ := fun j =>
    ∑ l : Fin 4, (MvPolynomial.X (Sum.inr (j, l, 0)) : MvPolynomial (Fin 2 ⊕ V) ℤ) ^ 2
  let Ut : MvPolynomial (Fin 2 ⊕ V) ℤ := MvPolynomial.bind₁
    (Sum.elim (fun a => (MvPolynomial.X (Sum.inl a) : MvPolynomial (Fin 2 ⊕ V) ℤ)) tpol) U
  let R : MvPolynomial (Fin 2 ⊕ V) ℤ := Ut ^ 2 + ∑ j : Fin mU, ∑ l : Fin 4, (guard j l) ^ 2
  obtain ⟨k, G, o, hG, ho, hn, hs, hc⟩ := HqqUniversalFamilyAux.gate_rep R
  let eV : V ⊕ Fin k ≃ Fin (Fintype.card (V ⊕ Fin k)) := Fintype.equivFin _
  let e : (Fin 2 ⊕ V) ⊕ Fin k ≃ Fin 2 ⊕ Fin (Fintype.card (V ⊕ Fin k)) :=
    (Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _) eV)
  refine ⟨Fintype.card (V ⊕ Fin k), MvPolynomial.rename e (G + o ^ 2), ?_, ?_⟩
  · exact (MvPolynomial.totalDegree_rename_le _ _).trans ((MvPolynomial.totalDegree_add _ _).trans
      (max_le hG ((MvPolynomial.totalDegree_pow _ _).trans (by omega))))
  intro W hW
  obtain ⟨i, hi⟩ := hU W hW
  refine ⟨i, fun e' => ?_⟩
  set p : Fin 2 → ℚ := ![(i:ℚ), (e':ℚ)] with hp
  have hguard : ∀ (y : V → ℚ) (j : Fin mU) (l : Fin 4),
      MvPolynomial.aeval (Sum.elim p y) (guard j l) =
        MvPolynomial.aeval (fun s => y (j, l, s)) PI := by
    intro y j l
    simp only [guard, MvPolynomial.aeval_rename]
    rfl
  have hUt : ∀ y : V → ℚ, MvPolynomial.aeval (Sum.elim p y) Ut =
      MvPolynomial.aeval (Sum.elim p (fun j => ∑ l : Fin 4, (y (j, l, 0)) ^ 2)) U := by
    intro y
    simp only [Ut, MvPolynomial.aeval_bind₁]
    have hfun : (fun s => MvPolynomial.aeval (Sum.elim p y)
        (Sum.elim (fun a => (MvPolynomial.X (Sum.inl a) : MvPolynomial (Fin 2 ⊕ V) ℤ)) tpol s)) =
        Sum.elim p (fun j => ∑ l : Fin 4, (y (j, l, 0)) ^ 2) := by
      funext s
      cases s with
      | inl a => simp
      | inr j => simp [tpol]
    rw [hfun]
  have hR : ∀ y : V → ℚ, MvPolynomial.aeval (Sum.elim p y) R =
      (MvPolynomial.aeval (Sum.elim p y) Ut) ^ 2 +
        ∑ j : Fin mU, ∑ l : Fin 4, (MvPolynomial.aeval (Sum.elim p y) (guard j l)) ^ 2 := by
    intro y
    simp only [R, map_add, map_pow, map_sum]
  have hpt : ∀ t : Fin mU → ℕ,
      (fun s => ((DprmCore.asg ![i, e'] t s : ℤ) : ℚ)) =
        Sum.elim p (fun j => ((t j : ℕ) : ℚ)) := by
    intro t
    funext s
    cases s with
    | inl a => fin_cases a <;> simp [DprmCore.asg, hp]
    | inr j => simp [DprmCore.asg]
  -- step 1: the RE predicate and the zero set of R
  have step1 : W e' ↔ ∃ y : V → ℚ, MvPolynomial.aeval (Sum.elim p y) R = 0 := by
    rw [hi e']
    constructor
    · rintro ⟨t, ht⟩
      have h4 : ∀ j, ∃ a : Fin 4 → ℕ, ∑ l : Fin 4, (a l) ^ 2 = t j := by
        intro j
        obtain ⟨a, b, c, d, habcd⟩ := Nat.sum_four_squares (t j)
        refine ⟨![a, b, c, d], ?_⟩
        rw [Fin.sum_univ_four]
        simpa using habcd
      choose a ha using h4
      have hw : ∀ j l, ∃ w : Fin mI → ℚ,
          MvPolynomial.aeval (Fin.cons ((a j l : ℕ) : ℚ) w : Fin (mI+1) → ℚ) PI = 0 := by
        intro j l
        exact (hPI _).2 ⟨(a j l : ℤ), by simp⟩
      choose w hw' using hw
      refine ⟨fun v => (Fin.cons ((a v.1 v.2.1 : ℕ) : ℚ) (w v.1 v.2.1) : Fin (mI+1) → ℚ) v.2.2, ?_⟩
      rw [hR, hUt]
      have hg0 : ∀ j l, MvPolynomial.aeval (Sum.elim p (fun v : V =>
          (Fin.cons ((a v.1 v.2.1 : ℕ) : ℚ) (w v.1 v.2.1) : Fin (mI+1) → ℚ) v.2.2)) (guard j l) = 0 := by
        intro j l
        rw [hguard]
        exact hw' j l
      simp only [hg0]
      have hsq : (fun j => ∑ l : Fin 4, ((Fin.cons ((a j l : ℕ) : ℚ) (w j l) : Fin (mI+1) → ℚ) 0) ^ 2)
          = (fun j => ((t j : ℕ) : ℚ)) := by
        funext j
        simp only [Fin.cons_zero]
        rw [← ha j]
        push_cast
        rfl
      rw [hsq, ← hpt t, ← HqqUniversalFamilyAux.cast_eval, ht]
      simp
    · rintro ⟨y, hy⟩
      rw [hR] at hy
      have hnn : 0 ≤ ∑ j : Fin mU, ∑ l : Fin 4,
          (MvPolynomial.aeval (Sum.elim p y) (guard j l)) ^ 2 :=
        Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun l _ => sq_nonneg _))
      obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) hnn).1 hy
      have hU0 := pow_eq_zero_iff two_ne_zero |>.1 h1
      have hgz : ∀ j l, MvPolynomial.aeval (Sum.elim p y) (guard j l) = 0 := by
        intro j l
        have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Finset.sum_nonneg
          (fun l _ => sq_nonneg (MvPolynomial.aeval (Sum.elim p y) (guard j l))))).1 h2 j
          (Finset.mem_univ _)
        exact HqqUniversalFamilyAux.sum_sq_zero _ _ hj l (Finset.mem_univ _)
      have hint : ∀ j l, ∃ z : ℤ, (z : ℚ) = y (j, l, 0) := by
        intro j l
        apply (hPI (y (j, l, 0))).1
        refine ⟨Fin.tail (fun s => y (j, l, s)), ?_⟩
        have hcons : (Fin.cons (y (j, l, 0)) (Fin.tail (fun s => y (j, l, s))) : Fin (mI+1) → ℚ)
            = fun s => y (j, l, s) := Fin.cons_self_tail (fun s : Fin (mI+1) => y (j, l, s))
        rw [hcons, ← hguard]
        exact hgz j l
      choose zz hzz using hint
      refine ⟨fun j => (∑ l : Fin 4, (zz j l) ^ 2).toNat, ?_⟩
      have hcast : (fun s => ((DprmCore.asg ![i, e'] (fun j => (∑ l : Fin 4, (zz j l) ^ 2).toNat) s
          : ℤ) : ℚ)) = Sum.elim p (fun j => ∑ l : Fin 4, (y (j, l, 0)) ^ 2) := by
        rw [hpt]
        congr 1
        funext j
        have hnn' : 0 ≤ ∑ l : Fin 4, (zz j l) ^ 2 :=
          Finset.sum_nonneg (fun l _ => sq_nonneg _)
        have : (((∑ l : Fin 4, (zz j l) ^ 2).toNat : ℕ) : ℤ) = ∑ l : Fin 4, (zz j l) ^ 2 :=
          Int.toNat_of_nonneg hnn'
        have h' : (((∑ l : Fin 4, (zz j l) ^ 2).toNat : ℕ) : ℚ) =
            (((∑ l : Fin 4, (zz j l) ^ 2 : ℤ)) : ℚ) := by
          rw [← this]; push_cast; rfl
        rw [h']
        push_cast
        simp only [hzz]
      have hfin := HqqUniversalFamilyAux.cast_eval
        (DprmCore.asg ![i, e'] (fun j => (∑ l : Fin 4, (zz j l) ^ 2).toNat)) U
      rw [hcast, ← hUt, hU0] at hfin
      exact_mod_cast hfin
  -- step 2: the zero set of R and the zero set of the repacked quartic
  rw [step1]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨z, hz⟩ := hc (Sum.elim p y)
    have hoz : MvPolynomial.aeval (Sum.elim (Sum.elim p y) z) o = 0 := by
      rw [hs _ _ hz]; exact hy
    refine ⟨fun r => Sum.elim y z (eV.symm r), ?_⟩
    rw [MvPolynomial.aeval_rename]
    have hfun : (Sum.elim p (fun r => Sum.elim y z (eV.symm r)) ∘ e) =
        Sum.elim (Sum.elim p y) z := by
      funext s
      rcases s with (a | b) | c <;> simp [e]
    rw [hfun, map_add, map_pow, hz, hoz]
    norm_num
  · rintro ⟨x, hx⟩
    rw [MvPolynomial.aeval_rename] at hx
    set uu := Sum.elim p x ∘ e with huu
    have hsplit : uu = Sum.elim (uu ∘ Sum.inl) (uu ∘ Sum.inr) := by
      funext s; cases s <;> rfl
    rw [hsplit, map_add, map_pow] at hx
    obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (hn _) (sq_nonneg _)).1 hx
    have h3 := pow_eq_zero_iff two_ne_zero |>.1 h2
    rw [hs _ _ h1] at h3
    have hinl : uu ∘ Sum.inl = Sum.elim p (fun b => x (eV (Sum.inl b))) := by
      funext s
      rcases s with a | b <;> simp [huu, e]
    rw [hinl] at h3
    exact ⟨_, h3⟩
