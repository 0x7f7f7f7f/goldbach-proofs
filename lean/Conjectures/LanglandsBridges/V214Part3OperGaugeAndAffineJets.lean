import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

private theorem oj_matrix :
    ∀ (R S : Type) [CommRing R] [CommRing S] [Algebra ℂ S]
      (sub : R →+* S) (p : Sˣ) (D : S → S)
      (a : R) (J : Type) (height : J → ℕ) (u : J → R),
      let q := (p : S)
      let d := D q * (↑(p⁻¹) : S)
      let v := d * algebraMap ℂ S (2⁻¹)
      let e := fun b : S => (!![0,b;0,0] : Matrix (Fin 2) (Fin 2) S)
      let con := fun b : S => (!![0,b;1,0] : Matrix (Fin 2) (Fin 2) S)
      let tor := fun r : S => (!![r,0;0,1] : Matrix (Fin 2) (Fin 2) S)
      let X := tor q * (q • con (sub a)) * tor (↑(p⁻¹) : S) -
        (!![v,0;0,-v] : Matrix (Fin 2) (Fin 2) S)
      let trans := fun z : S => (1+e z)*X*(1-e z)-e (D z)
      (∀ z, (trans z 0 0 = 0 ↔ z = v)) ∧
      trans v = con (q^2 * sub a + (v^2-D v)) ∧
      ∀ j, q^(height j) * (q * sub (u j)) = q^(height j+1) * sub (u j) := by
  intro R S _ _ _ sub p D a J height u q d v e con tor X trans
  have hX : X = !![-v, q^2 * sub a; 1, v] := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [X, tor, con, q, Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul] <;> ring
  have ht (z : S) :
      trans z = !![z - v, q^2 * sub a + (v^2 - D z) - (z-v)^2; 1, v-z] := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [trans, hX, e, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> ring
  refine ⟨?_, ?_, ?_⟩
  · intro z
    rw [ht]
    exact sub_eq_zero
  · rw [ht]
    simp [con]
  · intro j
    rw [pow_succ, mul_assoc]

private theorem oj_jet :
    ∀ (j : ℕ) (I P H L : Type) [Fintype I]
      [AddCommGroup P] [Module ℂ P] [AddCommGroup H] [Module ℂ H]
      [AddCommGroup L] [Module ℂ L]
      (incl : H →ₗ[ℂ] P) (pp : P →ₗ[ℂ] ((I → ℂ) × L))
      (lift : ((I → ℂ) × L) →ₗ[ℂ] P)
      (lead : L) (pole : I → Fin j) (test : P →ₗ[ℂ] ℂ) (base : ℂ),
      let sec := fun (u : I → ℂ) (h : H) => lift (u,lead) + incl h
      let jet := fun u h => base + test (sec u h)
      Function.Injective incl → LinearMap.range incl = LinearMap.ker pp →
      (∀ z, pp (lift z) = z) →
      (∀ p, (pp p).2 = lead ↔ ∃! z : (I → ℂ) × H, sec z.1 z.2 = p) ∧
      ∀ u h,
        jet u h = jet 0 0 + test (lift (u,0)) + test (incl h) ∧
        ∃ Q : Polynomial ℂ, Q.natDegree ≤ j ∧
          ∀ t : ℂ, jet (fun i => t^(j-(pole i).val) * u i) (t^(j+1) • h) =
            Q.eval t + t^(j+1) * test (incl h) := by
  classical
  intro j I P H L _ _ _ _ _ _ _ incl pp lift lead pole test base sec jet hi he hl
  have hzero (h : H) : pp (incl h) = 0 := by
    apply LinearMap.mem_ker.mp
    rw [← he]
    exact ⟨h, rfl⟩
  have hpp (u : I → ℂ) (h : H) : pp (sec u h) = (u, lead) := by
    simp [sec, hl, hzero]
  constructor
  · intro p
    constructor
    · intro hp
      have hk : p - lift ((pp p).1, lead) ∈ LinearMap.ker pp := by
        rw [LinearMap.mem_ker, map_sub, hl, ← hp]
        exact sub_self _
      rw [← he] at hk
      obtain ⟨w, hw⟩ := hk
      have hw' : sec (pp p).1 w = p := by
        unfold sec
        rw [hw, add_comm, sub_add_cancel]
      refine ⟨((pp p).1, w), hw', ?_⟩
      rintro ⟨u, h⟩ hs
      change sec u h = p at hs
      have hu : u = (pp p).1 := by rw [← hs, hpp]
      rw [hu] at hs
      refine Prod.ext hu (hi ?_)
      have hh : lift ((pp p).1, lead) + incl h = lift ((pp p).1, lead) + incl w :=
        hs.trans hw'.symm
      exact add_left_cancel hh
    · rintro ⟨⟨u, h⟩, hs, _⟩
      change sec u h = p at hs
      rw [← hs, hpp]
  · have haff (u : I → ℂ) (h : H) :
        jet u h = jet 0 0 + test (lift (u, 0)) + test (incl h) := by
      have hsplit : (u, lead) = ((0, lead) : (I → ℂ) × L) + (u, 0) := by
        apply Prod.ext <;> simp
      unfold jet sec
      rw [hsplit, map_add lift]
      simp [add_assoc]
    let F : (I → ℂ) →ₗ[ℂ] ℂ := test.comp (lift.comp (LinearMap.inl ℂ (I → ℂ) L))
    let e : I → I → ℂ := fun i => Pi.single i 1
    have hsum (x : I → ℂ) : ∑ i, x i • e i = x := by
      funext i
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · simp [e]
      · intro l _ hli
        simp [e, Pi.single_apply, hli, Ne.symm hli]
      · simp
    have hF (x : I → ℂ) : F x = ∑ i, x i * F (e i) := by
      calc
        _ = F (∑ i, x i • e i) := congrArg F (hsum x).symm
        _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]
    intro u h
    let p : I → Polynomial ℂ := fun i =>
      Polynomial.C (u i * F (e i)) * Polynomial.X ^ (j - (pole i).val)
    refine ⟨haff u h, Polynomial.C (jet 0 0) + ∑ i, p i, ?_, ?_⟩
    · apply Polynomial.natDegree_add_le_of_degree_le
      · simp
      · apply Polynomial.natDegree_sum_le_of_forall_le
        intro i _
        exact (Polynomial.natDegree_C_mul_X_pow_le (u i * F (e i))
          (j - (pole i).val)).trans (Nat.sub_le _ _)
    · intro t
      have heval : (∑ i, p i).eval t =
          test (lift ((fun i => t ^ (j - (pole i).val) * u i), 0)) := by
        change (∑ i, p i).eval t = F (fun i => t ^ (j - (pole i).val) * u i)
        rw [Polynomial.eval_finsetSum, hF]
        apply Finset.sum_congr rfl
        intro i _
        simp only [p, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_X]
        ring
      rw [haff, Polynomial.eval_add, Polynomial.eval_C, heval]
      simp only [map_smul, smul_eq_mul]
set_option maxHeartbeats 1200000 in

theorem Conjectures.LanglandsBridges.V214Part3OperGaugeAndAffineJets : (by
  classical
  exact
    (∀ (R I : Type) [CommRing R] (simple : I → Rˣ) (n : ℕ)
      (U B C : Fin n → Type) [∀ i, AddCommGroup (U i)]
      [∀ i, AddCommGroup (B i)] [∀ i, AddCommGroup (C i)]
      (split : ∀ i, B i ≃+ U i × C i)
      (act : (I → Rˣ) → (∀ i, U i) → ∀ i, B i),
      (∀ (t : I → Rˣ) (z w : ∀ i, U i) (i : Fin n),
        (∀ j, (t j)⁻¹ * simple j = 1) →
        (∀ h : Fin n, h < i → z h = w h) →
        split i (act t z i) - split i (act t w i) = (z i - w i, 0)) →
      ∃! g : (I → Rˣ) × (∀ i, U i),
        (∀ i, (g.1 i)⁻¹ * simple i = 1) ∧
        ∀ i, (split i (act g.1 g.2 i)).1 = 0) ∧
    (∀ (R S : Type) [CommRing R] [CommRing S] [Algebra ℂ S]
      (sub : R →+* S) (p : Sˣ) (D : S → S)
      (a : R) (J : Type) (height : J → ℕ) (u : J → R),
      let q := (p : S)
      let d := D q * (↑(p⁻¹) : S)
      let v := d * algebraMap ℂ S (2⁻¹)
      let e := fun b : S => (!![0,b;0,0] : Matrix (Fin 2) (Fin 2) S)
      let con := fun b : S => (!![0,b;1,0] : Matrix (Fin 2) (Fin 2) S)
      let tor := fun r : S => (!![r,0;0,1] : Matrix (Fin 2) (Fin 2) S)
      let X := tor q * (q • con (sub a)) * tor (↑(p⁻¹) : S) -
        (!![v,0;0,-v] : Matrix (Fin 2) (Fin 2) S)
      let trans := fun z : S => (1+e z)*X*(1-e z)-e (D z)
      (∀ z, (trans z 0 0 = 0 ↔ z = v)) ∧
      trans v = con (q^2 * sub a + (v^2-D v)) ∧
      ∀ j, q^(height j) * (q * sub (u j)) = q^(height j+1) * sub (u j)) ∧
    ∀ (j : ℕ) (I P H L : Type) [Fintype I]
      [AddCommGroup P] [Module ℂ P] [AddCommGroup H] [Module ℂ H]
      [AddCommGroup L] [Module ℂ L]
      (incl : H →ₗ[ℂ] P) (pp : P →ₗ[ℂ] ((I → ℂ) × L))
      (lift : ((I → ℂ) × L) →ₗ[ℂ] P)
      (lead : L) (pole : I → Fin j) (test : P →ₗ[ℂ] ℂ) (base : ℂ),
      let sec := fun (u : I → ℂ) (h : H) => lift (u,lead) + incl h
      let jet := fun u h => base + test (sec u h)
      Function.Injective incl → LinearMap.range incl = LinearMap.ker pp →
      (∀ z, pp (lift z) = z) →
      (∀ p, (pp p).2 = lead ↔ ∃! z : (I → ℂ) × H, sec z.1 z.2 = p) ∧
      ∀ u h,
        jet u h = jet 0 0 + test (lift (u,0)) + test (incl h) ∧
        ∃ Q : Polynomial ℂ, Q.natDegree ≤ j ∧
          ∀ t : ℂ, jet (fun i => t^(j-(pole i).val) * u i) (t^(j+1) • h) =
            Q.eval t + t^(j+1) * test (incl h)) := by
  classical
  refine ⟨?_,oj_matrix,oj_jet⟩
  intro R I _ simple n U B C _ _ _ split act h
  let p := fun (z : ∀ i, U i) (i : Fin n) => (split i (act simple z i)).1
  have hs (i : I) : (simple i)⁻¹ * simple i = 1 := inv_mul_cancel _
  have hd (z w : ∀ i, U i) (i : Fin n) (e : ∀ j, j < i → z j = w j) :
      p z i - p w i = z i - w i :=
    congrArg Prod.fst (h simple z w i hs e)
  have stage (m : ℕ) (hm : m ≤ n) :
      ∃ z : ∀ i, U i, ∀ i : Fin n, i.val < m → p z i = 0 := by
    induction m with
    | zero => exact ⟨fun _ => 0,fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ m ih =>
      obtain ⟨z,hz⟩ := ih (by omega)
      let i : Fin n := ⟨m,hm⟩
      let w := Function.update z i (z i - p z i)
      have he (j : Fin n) (hj : j < i) : w j = z j :=
        Function.update_of_ne hj.ne _ _
      refine ⟨w,?_⟩
      intro j hj
      rcases lt_or_eq_of_le (show j ≤ i from Nat.le_of_lt_succ hj) with hj'|hji
      · have hx := hd w z j (fun k hk => he k (hk.trans hj'))
        rw [he j hj',sub_self] at hx
        exact (sub_eq_zero.mp hx).trans (hz j hj')
      · subst j
        have hx := hd w z i he
        have hw : w i = z i - p z i := Function.update_self _ _ _
        rw [hw] at hx
        calc
          p w i = (p w i - p z i) + p z i := (sub_add_cancel _ _).symm
          _ = 0 := by rw [hx]; abel
  obtain ⟨z,hz⟩ := stage n le_rfl
  refine ⟨(simple,z),⟨hs,fun i => hz i i.isLt⟩,?_⟩
  rintro ⟨t,w⟩ ⟨ht,hw⟩
  have he : t = simple := funext (fun i => inv_mul_eq_one.mp (ht i))
  subst t
  have heq (m : ℕ) : ∀ i : Fin n, i.val < m → w i = z i := by
    induction m with
    | zero => exact fun _ h => (Nat.not_lt_zero _ h).elim
    | succ m ih =>
      intro i hi
      have hp := hd w z i (fun j hj => ih j (lt_of_lt_of_le hj (Nat.le_of_lt_succ hi)))
      have hw' : p w i = 0 := hw i
      rw [hw',hz i i.isLt,sub_zero] at hp
      exact sub_eq_zero.mp hp.symm
  exact Prod.ext rfl (funext (fun i => heq n i i.isLt))
