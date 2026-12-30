import Mathlib
import Conjectures.EdgePublic.TothKilledPropagation
import Conjectures.EdgePublic.TothVolumeScaleDustMoments.TorusLift
import Conjectures.EdgePublic.TothVolumeScaleDustMoments.DiscreteReturn
import Conjectures.EdgePublic.TothVolumeScaleDustMoments.KilledExitDisc

open scoped BigOperators Classical
open MeasureTheory Filter Topology Set Matrix

namespace TothDust

section LimitAndExitBound

/-- Single-slice killed transition matrix on a fixed blocked set `B`. -/
noncomputable def sliceMatKilled (d l : ℕ) (B : Finset (X d l)) (x₀ : X d l) (A p : ℝ) :
    Matrix (X d l) (X d l) ℝ :=
  ((List.finRange (d * V d l)).reverse.map fun r =>
    let e := (eEquiv d l).symm r
    projBall d l x₀ A *
      (if e.1 ∉ B ∧ tip e ∉ B
       then (1 - p) • (1 : Matrix (X d l) (X d l) ℝ) + p • permMatX (step d l e)
       else 1) *
      projBall d l x₀ A).prod

private lemma tendsto_sliceMatKilled_pow {d l : ℕ} (hd : 1 ≤ d)
    (B : Finset (X d l)) (x₀ : X d l) (A : ℝ) {h : ℕ → ℝ} {m : ℕ → ℕ} {τ : ℝ}
    (hh0 : ∀ n, 0 ≤ h n) (hh_lim : Tendsto h atTop (nhds 0))
    (hm_pos : ∀ᶠ n in atTop, 1 ≤ m n)
    (hmh_lim : Tendsto (fun n => (m n : ℝ) * h n) atTop (nhds τ)) :
    ∀ x y : X d l,
      Tendsto (fun n => ((sliceMatKilled d l B x₀ A (1 - Real.exp (-(h n)))) ^ (m n)) x y)
        atTop (nhds (killedStep d l B x₀ A τ x y)) := by
  let P := projBall d l x₀ A
  let genMat : Fin (d * V d l) → Matrix (X d l) (X d l) ℝ := fun r =>
    let e := (eEquiv d l).symm r
    if e.1 ∉ B ∧ tip e ∉ B then P * (permMatX (step d l e) - 1) * P else 0
  have hP_gen (r : Fin (d * V d l)) : P * genMat r = genMat r ∧ genMat r * P = genMat r := by
    dsimp only [genMat]
    split_ifs
    · constructor
      · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, projBall_mul_projBall]
      · rw [Matrix.mul_assoc, projBall_mul_projBall]
    · simp
  have hcomm_fac (p : ℝ) (r : Fin (d * V d l)) :
      P * (1 + p • genMat r) = (1 + p • genMat r) * P := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_smul, Matrix.smul_mul, (hP_gen r).1, (hP_gen r).2]
  have hfac_eq (p : ℝ) (r : Fin (d * V d l)) :
      let e := (eEquiv d l).symm r
      P * (if e.1 ∉ B ∧ tip e ∉ B
           then (1 - p) • (1 : Matrix (X d l) (X d l) ℝ) + p • permMatX (step d l e)
           else 1) * P =
      P * (1 + p • genMat r) * P := by
    dsimp only [genMat]
    split_ifs
    · have hlin : (1 - p) • (1 : Matrix (X d l) (X d l) ℝ) + p • permMatX (step d l ((eEquiv d l).symm r)) =
          1 + p • (permMatX (step d l ((eEquiv d l).symm r)) - 1) := by
        ext a b; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
      let Q : Matrix (X d l) (X d l) ℝ := permMatX (step d l ((eEquiv d l).symm r)) - 1
      have hPQ : P * (P * Q * P) * P = P * Q * P := by
        calc P * (P * Q * P) * P
            = (P * P) * Q * (P * P) := by simp only [Matrix.mul_assoc]
          _ = P * Q * P := by rw [projBall_mul_projBall]
      calc P * ((1 - p) • (1 : Matrix (X d l) (X d l) ℝ) + p • permMatX (step d l ((eEquiv d l).symm r))) * P
          = P * (1 + p • Q) * P := by rw [hlin]
        _ = P * P + p • (P * Q * P) := by
            rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]
        _ = P * P + p • (P * (P * Q * P) * P) := by rw [hPQ]
        _ = P * (1 + p • (P * Q * P)) * P := by
            rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]
    · simp
  -- Nonempty list product with P on both sides collapses to P * ∏ (1 + p • genMat r)
  have hlist_P (p : ℝ) : ∀ L : List (Fin (d * V d l)), L ≠ [] →
      (L.map fun r => P * (1 + p • genMat r) * P).prod =
        P * (L.map fun r => 1 + p • genMat r).prod ∧
      P * (L.map fun r => 1 + p • genMat r).prod =
        (L.map fun r => 1 + p • genMat r).prod * P := by
    intro L
    induction L with
    | nil => intro h; exact absurd rfl h
    | cons a tl ih =>
      intro _
      cases tl with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        refine ⟨?_, hcomm_fac p a⟩
        rw [Matrix.mul_assoc, ← hcomm_fac p a, ← Matrix.mul_assoc, projBall_mul_projBall]
      | cons b tl' =>
        obtain ⟨ih1, ih2⟩ := ih (List.cons_ne_nil b tl')
        simp only [List.map_cons, List.prod_cons] at ih1 ih2 ⊢
        refine ⟨?_, ?_⟩
        · rw [ih1]
          calc P * (1 + p • genMat a) * P * (P * ((1 + p • genMat b) * (tl'.map fun r => 1 + p • genMat r).prod))
              = (P * (1 + p • genMat a)) * ((P * P) * ((1 + p • genMat b) * (tl'.map fun r => 1 + p • genMat r).prod)) := by
                  simp only [Matrix.mul_assoc]
            _ = (P * (1 + p • genMat a)) * (P * ((1 + p • genMat b) * (tl'.map fun r => 1 + p • genMat r).prod)) := by
                  rw [projBall_mul_projBall]
            _ = ((P * (1 + p • genMat a) * P)) * ((1 + p • genMat b) * (tl'.map fun r => 1 + p • genMat r).prod) := by
                  simp only [Matrix.mul_assoc]
            _ = ((P * P) * (1 + p • genMat a)) * ((1 + p • genMat b) * (tl'.map fun r => 1 + p • genMat r).prod) := by
                  rw [Matrix.mul_assoc P (1 + p • genMat a) P, ← hcomm_fac p a, ← Matrix.mul_assoc P P]
            _ = P * ((1 + p • genMat a) * ((1 + p • genMat b) * (tl'.map fun r => 1 + p • genMat r).prod)) := by
                  rw [projBall_mul_projBall, Matrix.mul_assoc]
        · rw [← Matrix.mul_assoc, hcomm_fac p a, Matrix.mul_assoc, ih2, ← Matrix.mul_assoc]
  have hne : (List.finRange (d * V d l)).reverse ≠ [] := by
    have hpos : 0 < d * V d l := Nat.mul_pos hd (V_pos d l)
    intro h
    have hlen := congrArg List.length h
    simp only [List.length_reverse, List.length_finRange, List.length_nil] at hlen
    omega
  have hslice_eq (p : ℝ) :
      let M := ((List.finRange (d * V d l)).reverse.map fun r => (1 : Matrix (X d l) (X d l) ℝ) + p • genMat r).prod
      sliceMatKilled d l B x₀ A p = P * M ∧ P * M = M * P := by
    intro M
    have h1 := hlist_P p (List.finRange (d * V d l)).reverse hne
    have hmap : sliceMatKilled d l B x₀ A p =
        ((List.finRange (d * V d l)).reverse.map fun r => P * (1 + p • genMat r) * P).prod := by
      unfold sliceMatKilled
      congr 1
      exact List.map_congr_left fun r _ => hfac_eq p r
    rw [hmap]
    exact h1
  have hpow_aux (M : Matrix (X d l) (X d l) ℝ) (hcomm : P * M = M * P) :
      ∀ k : ℕ, 1 ≤ k → (P * M) ^ k = P * M ^ k := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro _
      cases k with
      | zero => simp
      | succ k =>
        rw [pow_succ (P * M) (k + 1), pow_succ M (k + 1), ih (Nat.succ_pos _)]
        calc P * M ^ (k + 1) * (P * M)
            = P * (M ^ (k + 1) * P) * M := by simp only [Matrix.mul_assoc]
          _ = P * (P * M ^ (k + 1)) * M := by rw [← Commute.pow_left hcomm.symm (k + 1)]
          _ = (P * P) * (M ^ (k + 1) * M) := by simp only [Matrix.mul_assoc]
          _ = P * (M ^ (k + 1) * M) := by rw [projBall_mul_projBall]
  have hpow_eq (p : ℝ) (k : ℕ) (hk : 1 ≤ k) :
      let M := ((List.finRange (d * V d l)).reverse.map fun r => (1 : Matrix (X d l) (X d l) ℝ) + p • genMat r).prod
      (sliceMatKilled d l B x₀ A p) ^ k = P * M ^ k := by
    intro M
    obtain ⟨hsm, hcomm⟩ := hslice_eq p
    rw [hsm]
    exact hpow_aux M hcomm k hk
  -- Sum of `genMat r` equals `killedLap d l B x₀ A`
  have hsum_gen : ((List.finRange (d * V d l)).reverse.map genMat).sum = killedLap d l B x₀ A := by
    rw [List.map_reverse, List.sum_reverse, ← Fin.sum_univ_def]
    unfold killedLap holeLap
    rw [Finset.mul_sum, Finset.sum_mul]
    rw [← Fintype.sum_equiv (eEquiv d l).symm _ _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [genMat]
    split_ifs
    · rfl
    · simp only [Matrix.mul_zero, Matrix.zero_mul]
  -- Apply `tendsto_list_prod_pow_exp` in the CLM Banach algebra
  let As : List ((X d l → ℝ) →L[ℝ] (X d l → ℝ)) :=
    (List.finRange (d * V d l)).reverse.map (fun r => matToCLM (genMat r))
  have h1_norm : ‖(1 : (X d l → ℝ) →L[ℝ] (X d l → ℝ))‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
  have hexp_lim := tendsto_list_prod_pow_exp h1_norm As hh0 hh_lim hmh_lim
  have hAs_sum : As.sum = matToCLM (killedLap d l B x₀ A) := by
    rw [← hsum_gen]
    have hmap_sum : ∀ L : List (Fin (d * V d l)),
        (L.map fun r => matToCLM (genMat r)).sum = matToCLM (L.map genMat).sum := by
      intro L
      induction L with
      | nil => simp [matToCLM_zero]
      | cons a tl ih => simp [ih, matToCLM_add]
    exact hmap_sum _
  have hAs_prod (n : ℕ) :
      ((As.map fun Q => (1 : (X d l → ℝ) →L[ℝ] (X d l → ℝ)) + (1 - Real.exp (-(h n))) • Q).prod) ^ (m n) =
      matToCLM (((List.finRange (d * V d l)).reverse.map fun r =>
        (1 : Matrix (X d l) (X d l) ℝ) + (1 - Real.exp (-(h n))) • genMat r).prod ^ (m n)) := by
    have hmap_prod : ∀ L : List (Fin (d * V d l)),
        (L.map fun r => (1 : (X d l → ℝ) →L[ℝ] (X d l → ℝ)) + (1 - Real.exp (-(h n))) • matToCLM (genMat r)).prod =
        matToCLM (L.map fun r => (1 : Matrix (X d l) (X d l) ℝ) + (1 - Real.exp (-(h n))) • genMat r).prod := by
      intro L
      induction L with
      | nil => simp [matToCLM_one]
      | cons a tl ih =>
        simp only [List.map_cons, List.prod_cons]
        rw [ih, ← matToCLM_smul, ← matToCLM_one, ← matToCLM_add, ← matToCLM_mul]
    have h1 : (As.map fun Q => (1 : (X d l → ℝ) →L[ℝ] (X d l → ℝ)) + (1 - Real.exp (-(h n))) • Q).prod =
        matToCLM (((List.finRange (d * V d l)).reverse.map fun r =>
          (1 : Matrix (X d l) (X d l) ℝ) + (1 - Real.exp (-(h n))) • genMat r).prod) := by
      dsimp only [As]; rw [List.map_map]; exact hmap_prod _
    rw [h1]
    have hpow_clm : ∀ (M : Matrix (X d l) (X d l) ℝ) (k : ℕ), (matToCLM M) ^ k = matToCLM (M ^ k) := by
      intro M k
      induction k with
      | zero => simp [matToCLM_one]
      | succ k ihk => rw [pow_succ, pow_succ, ihk, matToCLM_mul]
    exact hpow_clm _ _
  let Mseq : ℕ → Matrix (X d l) (X d l) ℝ := fun n =>
    ((List.finRange (d * V d l)).reverse.map fun r =>
      (1 : Matrix (X d l) (X d l) ℝ) + (1 - Real.exp (-(h n))) • genMat r).prod ^ (m n)
  have hM_lim : ∀ x y : X d l,
      Tendsto (fun n => Mseq n x y) atTop (nhds (matExp (τ • killedLap d l B x₀ A) x y)) := by
    intro x y
    let evalXY : ((X d l → ℝ) →L[ℝ] (X d l → ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) x).comp
        (ContinuousLinearMap.apply ℝ (X d l → ℝ) (Pi.single y 1))
    have hev (T : (X d l → ℝ) →L[ℝ] (X d l → ℝ)) : evalXY T = clmToMat T x y := by
      simp [evalXY, clmToMat]
    have h1 := (evalXY.continuous.tendsto _).comp hexp_lim
    rw [hAs_sum, ← matToCLM_smul] at h1
    have htarget : evalXY (NormedSpace.exp (matToCLM (τ • killedLap d l B x₀ A))) =
        matExp (τ • killedLap d l B x₀ A) x y := hev _
    rw [htarget] at h1
    refine h1.congr fun n => ?_
    simp only [Function.comp_apply, hAs_prod n, hev, clmToMat_matToCLM, Mseq]
  intro x y
  have hP_lim : Tendsto (fun n => (P * Mseq n) x y) atTop (nhds (killedStep d l B x₀ A τ x y)) := by
    have hks : killedStep d l B x₀ A τ = P * matExp (τ • killedLap d l B x₀ A) := by
      unfold killedStep P
      rw [Matrix.mul_assoc, ← commute_projBall_matExp_killedLap, ← Matrix.mul_assoc,
        projBall_mul_projBall]
    rw [hks]
    have hPconst : ∀ a b : X d l, Tendsto (fun _ : ℕ => P a b) atTop (nhds (P a b)) :=
      fun _ _ => tendsto_const_nhds
    exact tendsto_matrix_mul hPconst hM_lim x y
  refine hP_lim.congr' ?_
  filter_upwards [hm_pos] with n hn
  have heq : (sliceMatKilled d l B x₀ A (1 - Real.exp (-(h n)))) ^ (m n) = P * Mseq n :=
    hpow_eq (1 - Real.exp (-(h n))) (m n) hn
  rw [heq]

private lemma eq_of_mem_halfOpen_slice {h t : ℝ} (hh : 0 < h) {a b : ℕ}
    (ha1 : (a : ℝ) * h < t) (ha2 : t ≤ ((a + 1 : ℕ) : ℝ) * h)
    (hb1 : (b : ℝ) * h < t) (hb2 : t ≤ ((b + 1 : ℕ) : ℝ) * h) : a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : ((a + 1 : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast hlt
    nlinarith
  · have : ((b + 1 : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast hgt
    nlinarith

private lemma list_eq_of_pairwise_lt {α : Type*} [LinearOrder α]
    {L₁ L₂ : List α} (hp₁ : L₁.Pairwise (· < ·)) (hp₂ : L₂.Pairwise (· < ·))
    (hiff : ∀ x, x ∈ L₁ ↔ x ∈ L₂) : L₁ = L₂ := by
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => rfl
    | cons b _ => exact absurd ((hiff b).mpr List.mem_cons_self) (by simp)
  | cons a tl₁ ih =>
    cases L₂ with
    | nil => exact absurd ((hiff a).mp List.mem_cons_self) (by simp)
    | cons b tl₂ =>
      rcases List.pairwise_cons.mp hp₁ with ⟨ha₁, htp₁⟩
      rcases List.pairwise_cons.mp hp₂ with ⟨hb₂, htp₂⟩
      have hab : a = b := by
        rcases List.mem_cons.mp ((hiff a).mp List.mem_cons_self) with rfl | ha'
        · rfl
        · rcases List.mem_cons.mp ((hiff b).mpr List.mem_cons_self) with rfl | hb'
          · rfl
          · exact (lt_asymm (ha₁ b hb') (hb₂ a ha')).elim
      subst hab
      refine congrArg (List.cons a) (ih htp₁ htp₂ fun x => ?_)
      constructor
      · intro hx
        exact (List.mem_cons.mp ((hiff x).mp (List.mem_cons_of_mem _ hx))).resolve_left (ne_of_gt (ha₁ x hx))
      · intro hx
        exact (List.mem_cons.mp ((hiff x).mpr (List.mem_cons_of_mem _ hx))).resolve_left (ne_of_gt (hb₂ x hx))

private lemma discKilledKernel_eq_slices_aux {d l S : ℕ} (hd : 1 ≤ d) (β : ℝ)
    (T : Finset (X d l)) (ωsw : Fin (netSwitches d l (S + 1)) → Bool) (x₀ : X d l) (A : ℝ) :
    discKilledKernel d l (S + 1) β T ωsw x₀ A =
      ((List.finRange (S + 1)).reverse.map fun s : Fin (S + 1) =>
        ((List.finRange (d * V d l)).reverse.map fun r =>
          discKilledStep d l (S + 1) β T ωsw x₀ A
            (sliceEdgeIdx (S := S + 1) hd (s, (eEquiv d l).symm r))).prod).prod := by
  unfold discKilledKernel
  let sliceMat (s : Fin (S + 1)) : Matrix (X d l) (X d l) ℝ :=
    ((List.finRange (d * V d l)).reverse.map fun r =>
      discKilledStep d l (S + 1) β T ωsw x₀ A
        (sliceEdgeIdx (S := S + 1) hd (s, (eEquiv d l).symm r))).prod
  have hsplit : ∀ (m : ℕ) (hm : m ≤ S + 1),
      ((List.finRange (m * (d * V d l))).reverse.map fun k : Fin (m * (d * V d l)) =>
        discKilledStep d l (S + 1) β T ωsw x₀ A
          ⟨k.val, lt_of_lt_of_le k.isLt (Nat.mul_le_mul_right _ hm)⟩).prod =
      ((List.finRange m).reverse.map fun s : Fin m =>
        sliceMat ⟨s.val, lt_of_lt_of_le s.isLt hm⟩).prod := by
    intro m
    induction m with
    | zero =>
      intro _
      have hnil : ((List.finRange (0 * (d * V d l))).reverse.map fun k : Fin (0 * (d * V d l)) =>
          discKilledStep d l (S + 1) β T ωsw x₀ A
            ⟨k.val, lt_of_lt_of_le k.isLt (Nat.mul_le_mul_right _ (Nat.zero_le _))⟩) = [] :=
        List.eq_nil_of_length_eq_zero (by simp)
      rw [hnil]; simp
    | succ m ih =>
      intro hm
      have hm' : m ≤ S + 1 := Nat.le_of_succ_le hm
      rw [List.finRange_succ_last, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.map_cons, List.prod_cons, ← List.map_reverse, List.map_map]
      have hih_eq : ((List.finRange m).reverse.map
          ((fun s : Fin (m + 1) => sliceMat ⟨s.val, lt_of_lt_of_le s.isLt hm⟩) ∘ Fin.castSucc)).prod =
          ((List.finRange (m * (d * V d l))).reverse.map fun k : Fin (m * (d * V d l)) =>
            discKilledStep d l (S + 1) β T ωsw x₀ A
              ⟨k.val, lt_of_lt_of_le k.isLt (Nat.mul_le_mul_right _ hm')⟩).prod := by
        rw [ih hm']; rfl
      rw [hih_eq]
      have hlist : (List.finRange ((m + 1) * (d * V d l))).reverse =
          (List.finRange (d * V d l)).reverse.map (fun r : Fin (d * V d l) =>
            (⟨m * (d * V d l) + r.val, by
              have := r.isLt; rw [Nat.succ_mul]; omega⟩ : Fin ((m + 1) * (d * V d l)))) ++
          (List.finRange (m * (d * V d l))).reverse.map (fun k : Fin (m * (d * V d l)) =>
            (⟨k.val, lt_of_lt_of_le k.isLt (Nat.mul_le_mul_right _ (Nat.le_succ m))⟩ :
              Fin ((m + 1) * (d * V d l)))) := by
        refine List.ext_getElem ?_ fun i hi1 hi2 => ?_
        · simp only [List.length_reverse, List.length_finRange, List.length_append, List.length_map]
          rw [Nat.succ_mul, add_comm]
        · simp only [List.getElem_reverse, List.length_finRange, List.getElem_finRange,
            List.getElem_append, List.length_map, List.length_reverse, List.getElem_map]
          have hmul : (m + 1) * (d * V d l) = m * (d * V d l) + d * V d l := by ring
          by_cases hi : i < d * V d l
          · simp only [hi, ↓reduceDIte]; ext; simp only [Fin.val_cast]; omega
          · simp only [hi, ↓reduceDIte]; ext; simp only [Fin.val_cast]; omega
      rw [hlist, List.map_append, List.prod_append, List.map_map, List.map_map]
      congr 1
      dsimp only [sliceMat]
      congr 1
      refine List.map_congr_left fun r _ => ?_
      dsimp only [Function.comp_def, sliceEdgeIdx, Equiv.coe_fn_mk]
      congr 1
      ext; simp [Fin.val_last, Equiv.apply_symm_apply]
  exact hsplit (S + 1) le_rfl

private lemma discPrefixPerm_eq_confPermPrefix_aux {d l S : ℕ} (hd : 1 ≤ d) {h : ℝ} (hh : 0 < h)
    (ω : TimedConf (E d l) × (X d l → Bool)) (ringSlice : Fin ω.1.1 → ℕ)
    (h1 : ∀ i : Fin ω.1.1, ringSlice i < S + 1 ∧
      (ringSlice i : ℝ) * h < ω.1.2.1 i ∧ ω.1.2.1 i ≤ ((ringSlice i + 1 : ℕ) : ℝ) * h)
    (h2 : ∀ i₁ i₂ : Fin ω.1.1, i₁ < i₂ → ringSlice i₁ + 1 ≤ ringSlice i₂)
    (j : Fin (ω.1.1 + 1)) (k : Fin ((S + 1) * (d * V d l) + 1))
    (hbelow : ∀ i : Fin ω.1.1, i.val < j.val →
      (sliceEdgeIdx (S := S + 1) hd (⟨ringSlice i, (h1 i).1⟩, ω.1.2.2 i)).val < k.val)
    (habove : ∀ i : Fin ω.1.1, j.val ≤ i.val →
      k.val ≤ (sliceEdgeIdx (S := S + 1) hd (⟨ringSlice i, (h1 i).1⟩, ω.1.2.2 i)).val) :
    discPrefixPerm d l (S + 1) (sliceSwitchMap (S := S + 1) hd h ω) k = confPermPrefix d l ω.1 j.val := by
  let ωsw := sliceSwitchMap (S := S + 1) hd h ω
  let idxOf (i : Fin ω.1.1) : Fin ((S + 1) * (d * V d l)) :=
    sliceEdgeIdx hd (⟨ringSlice i, (h1 i).1⟩, ω.1.2.2 i)
  have hbit_iff (r : Fin ((S + 1) * (d * V d l))) :
      ωsw (swEdge d l (S + 1) r) = true ↔ ∃ i : Fin ω.1.1, idxOf i = r := by
    dsimp only [ωsw]; rw [sliceSwitchMap_swEdge]; simp only [sliceBits, decide_eq_true_eq]
    constructor
    · rintro ⟨i, hi1, hi2, heq⟩
      have hsi : ringSlice i = ((sliceEdgeIdx (S := S + 1) hd).symm r).1.val :=
        eq_of_mem_halfOpen_slice hh (h1 i).2.1 (h1 i).2.2 hi1 hi2
      refine ⟨i, ?_⟩
      dsimp only [idxOf]
      have hpair : (⟨ringSlice i, (h1 i).1⟩, ω.1.2.2 i) = (sliceEdgeIdx (S := S + 1) hd).symm r :=
        Prod.ext (Fin.ext hsi) heq
      rw [hpair, Equiv.apply_symm_apply]
    · rintro ⟨i, rfl⟩
      refine ⟨i, ?_, ?_, ?_⟩
      · simp only [idxOf, Equiv.symm_apply_apply]; exact (h1 i).2.1
      · simp only [idxOf, Equiv.symm_apply_apply]; exact (h1 i).2.2
      · simp only [idxOf, Equiv.symm_apply_apply]
  have hidx_strictMono : ∀ i₁ i₂ : Fin ω.1.1, i₁ < i₂ → (idxOf i₁).val < (idxOf i₂).val := by
    intro i₁ i₂ hlt
    dsimp only [idxOf, sliceEdgeIdx, Equiv.coe_fn_mk]
    have hs : ringSlice i₁ + 1 ≤ ringSlice i₂ := h2 i₁ i₂ hlt
    have he1 := (eEquiv d l (ω.1.2.2 i₁)).isLt
    calc ringSlice i₁ * (d * V d l) + (eEquiv d l (ω.1.2.2 i₁)).val
        < ringSlice i₁ * (d * V d l) + d * V d l := by omega
      _ = (ringSlice i₁ + 1) * (d * V d l) := by ring
      _ ≤ ringSlice i₂ * (d * V d l) := Nat.mul_le_mul_right _ hs
      _ ≤ ringSlice i₂ * (d * V d l) + (eEquiv d l (ω.1.2.2 i₂)).val := Nat.le_add_right _ _
  have hdrop1 : ∀ (L : List (Fin k.val)),
      (L.map fun r =>
        let r' : Fin ((S + 1) * (d * V d l)) := ⟨r.val, lt_of_lt_of_le r.isLt (Nat.le_of_lt_succ k.isLt)⟩
        if ωsw (swEdge d l (S + 1) r') then step d l (layerEdge d l (S + 1) r') else 1).prod =
      ((L.filter fun r =>
        ωsw (swEdge d l (S + 1) ⟨r.val, lt_of_lt_of_le r.isLt (Nat.le_of_lt_succ k.isLt)⟩)).map fun r =>
        step d l (layerEdge d l (S + 1) ⟨r.val, lt_of_lt_of_le r.isLt (Nat.le_of_lt_succ k.isLt)⟩)).prod := by
    intro L
    induction L with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.prod_cons, List.filter_cons]
      cases hw : ωsw (swEdge d l (S + 1) ⟨a.val, lt_of_lt_of_le a.isLt (Nat.le_of_lt_succ k.isLt)⟩)
      · simp [ih]
      · simp [ih]
  unfold discPrefixPerm confPermPrefix
  change ((List.finRange k.val).reverse.map fun r =>
    let r' : Fin ((S + 1) * (d * V d l)) := ⟨r.val, lt_of_lt_of_le r.isLt (Nat.le_of_lt_succ k.isLt)⟩
    if ωsw (swEdge d l (S + 1) r') then step d l (layerEdge d l (S + 1) r') else 1).prod = _
  rw [hdrop1]
  let filtL := (List.finRange k.val).reverse.filter fun r =>
    ωsw (swEdge d l (S + 1) ⟨r.val, lt_of_lt_of_le r.isLt (Nat.le_of_lt_succ k.isLt)⟩)
  let targetL : List (Fin k.val) := (List.finRange (min j.val ω.1.1)).reverse.map fun i : Fin (min j.val ω.1.1) =>
    ⟨(idxOf ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩).val,
      hbelow ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩ (lt_of_lt_of_le i.isLt (min_le_left _ _))⟩
  have hlist_eq : filtL = targetL := by
    have hrev_eq : filtL.reverse = targetL.reverse := by
      have hpw1 : filtL.reverse.Pairwise (· < ·) := by
        dsimp only [filtL]; rw [List.filter_reverse, List.reverse_reverse]
        exact (List.pairwise_lt_finRange k.val).filter _
      have hpw2 : targetL.reverse.Pairwise (· < ·) := by
        dsimp only [targetL]; rw [List.map_reverse, List.reverse_reverse, List.pairwise_map]
        refine (List.pairwise_lt_finRange _).imp fun {a b} hab => ?_
        exact hidx_strictMono ⟨a.val, lt_of_lt_of_le a.isLt (min_le_right _ _)⟩
          ⟨b.val, lt_of_lt_of_le b.isLt (min_le_right _ _)⟩ (by simp only [Fin.lt_def]; exact hab)
      refine list_eq_of_pairwise_lt hpw1 hpw2 fun r => ?_
      dsimp only [filtL, targetL]
      rw [List.filter_reverse, List.reverse_reverse, List.map_reverse, List.reverse_reverse,
        List.mem_filter, List.mem_map]
      simp only [List.mem_finRange, true_and, hbit_iff]
      constructor
      · rintro ⟨i, hi⟩
        have hval : (idxOf i).val = r.val := congrArg Fin.val hi
        have hilt : i.val < j.val := by
          by_contra hge; push Not at hge
          have hge' := habove i hge
          dsimp only [idxOf] at hval; omega
        refine ⟨⟨i.val, lt_min hilt i.isLt⟩, Fin.ext hval⟩
      · rintro ⟨i, hi⟩
        have hval : (idxOf ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩).val = r.val :=
          congrArg Fin.val hi
        exact ⟨⟨i.val, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩, Fin.ext hval⟩
    rw [← List.reverse_reverse filtL, hrev_eq, List.reverse_reverse]
  change (filtL.map _).prod = _
  rw [hlist_eq]; dsimp only [targetL]; rw [List.map_map]
  congr 1; refine List.map_congr_left fun i _ => ?_
  dsimp only [Function.comp_def]
  have hfin : (⟨(idxOf ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩).val,
      lt_of_lt_of_le (hbelow ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩
        (lt_of_lt_of_le i.isLt (min_le_left _ _))) (Nat.le_of_lt_succ k.isLt)⟩ :
      Fin ((S + 1) * (d * V d l))) = idxOf ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩ := Fin.ext rfl
  rw [hfin]
  dsimp only [idxOf, layerEdge, sliceEdgeIdx, Equiv.coe_fn_mk]
  have hmod : (ringSlice ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩ * (d * V d l) +
      (eEquiv d l (ω.1.2.2 ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩)).val) % (d * V d l) =
      (eEquiv d l (ω.1.2.2 ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩)).val := by
    rw [mul_comm _ (d * V d l), Nat.mul_add_mod, Nat.mod_eq_of_lt (eEquiv d l _).isLt]
  exact congrArg (step d l) ((Equiv.symm_apply_eq (eEquiv d l)).mpr (Fin.ext hmod))

/-- Pointwise convergence `discKilledKernel S → killedProp 0 β` on `simplex`. -/
lemma tendsto_discKilledKernel_killedProp {d l : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ : 0 < β)
    (T : Finset (X d l)) {ω : TimedConf (E d l) × (X d l → Bool)}
    (hsim : ω.1.2.1 ∈ simplex ω.1.1 β) (x₀ : X d l) (A : ℝ) :
    ∀ x y : X d l,
      Tendsto (fun S : ℕ =>
        discKilledKernel d l (S + 1) β T (sliceSwitchMap hd (β / ((S + 1 : ℕ) : ℝ)) ω) x₀ A x y)
      atTop (nhds (killedProp d l β T ω x₀ A 0 β x y)) := by
  let n := ω.1.1
  let hS (S : ℕ) : ℝ := β / ((S + 1 : ℕ) : ℝ)
  have hhS_pos (S : ℕ) : 0 < hS S := div_pos hβ (Nat.cast_pos.mpr (Nat.succ_pos S))
  have hhS_lim : Tendsto hS atTop (nhds 0) := by
    have h1 : Tendsto (fun S : ℕ => ((S + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    simpa [hS, div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp h1).const_mul β
  let g0 : ℝ := Finset.univ.inf' (Finset.univ_nonempty (α := Fin (n + 1))) fun j : Fin (n + 1) =>
    ringTime β ω.1 (j.val + 1) - ringTime β ω.1 j.val
  have hg0_pos : 0 < g0 := by
    rw [Finset.lt_inf'_iff]
    intro j _
    exact sub_pos.mpr (ringTime_strictMono hβ hsim (Nat.lt_succ_self j.val) (Nat.succ_le_of_lt j.isLt))
  have hlarge : ∀ᶠ S : ℕ in atTop, hS S < g0 / 2 :=
    hhS_lim.eventually (gt_mem_nhds (half_pos hg0_pos))
  let ringSlice (S : ℕ) (i : Fin n) : ℕ := Nat.ceil (ω.1.2.1 i / hS S) - 1
  let ωS (S : ℕ) : Fin (netSwitches d l (S + 1)) → Bool :=
    sliceSwitchMap (S := S + 1) hd (hS S) ω
  have hring_props (S : ℕ) (hsmall : hS S < g0 / 2) :
      (∀ i : Fin n, ringSlice S i < S + 1 ∧
        (ringSlice S i : ℝ) * hS S < ω.1.2.1 i ∧
        ω.1.2.1 i ≤ ((ringSlice S i + 1 : ℕ) : ℝ) * hS S) ∧
      (∀ i₁ i₂ : Fin n, i₁ < i₂ → ringSlice S i₁ + 1 ≤ ringSlice S i₂) ∧
      (∀ j : Fin (n + 1),
        ringTime β ω.1 (j.val + 1) - ringTime β ω.1 j.val ≥ g0) ∧
      discBlocked0 d l (S + 1) T (ωS S) = contBlocked0 d l T ω := by
    have hSh : ((S + 1 : ℕ) : ℝ) * hS S = β := by
      dsimp only [hS]; exact mul_div_cancel₀ β (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero S))
    have hgap (j : Fin (n + 1)) : g0 ≤ ringTime β ω.1 (j.val + 1) - ringTime β ω.1 j.val :=
      Finset.inf'_le _ (Finset.mem_univ j)
    have h1 (i : Fin n) : ringSlice S i < S + 1 ∧
        (ringSlice S i : ℝ) * hS S < ω.1.2.1 i ∧
        ω.1.2.1 i ≤ ((ringSlice S i + 1 : ℕ) : ℝ) * hS S := by
      have hi := hsim.2 i
      have hceil_pos : 1 ≤ Nat.ceil (ω.1.2.1 i / hS S) := Nat.one_le_iff_ne_zero.mpr fun h0 => by
        have := Nat.le_ceil (ω.1.2.1 i / hS S)
        rw [h0] at this; norm_num at this
        have : 0 < ω.1.2.1 i / hS S := div_pos hi.1 (hhS_pos S)
        linarith
      have hceil_le : Nat.ceil (ω.1.2.1 i / hS S) ≤ S + 1 :=
        Nat.ceil_le.mpr ((div_le_iff₀ (hhS_pos S)).mpr (by rw [hSh]; exact hi.2.le))
      refine ⟨by dsimp only [ringSlice]; omega, ?_, ?_⟩
      · have hlt : (ringSlice S i : ℝ) < ω.1.2.1 i / hS S := by
          by_contra hge; push Not at hge
          have hcle := Nat.ceil_le.mpr hge
          dsimp only [ringSlice] at hcle; omega
        exact (lt_div_iff₀ (hhS_pos S)).mp hlt
      · have heq : ringSlice S i + 1 = Nat.ceil (ω.1.2.1 i / hS S) := by
          dsimp only [ringSlice]; omega
        rw [heq]; exact (div_le_iff₀ (hhS_pos S)).mp (Nat.le_ceil _)
    have h2 (i₁ i₂ : Fin n) (hlt : i₁ < i₂) : ringSlice S i₁ + 1 ≤ ringSlice S i₂ := by
      have hg : g0 ≤ ω.1.2.1 i₂ - ω.1.2.1 i₁ := by
        have hstep : ringTime β ω.1 (i₁.val + 2) ≤ ringTime β ω.1 (i₂.val + 1) :=
          ringTime_mono hβ hsim (by omega) (by omega)
        have h1' : ringTime β ω.1 (i₁.val + 1) = ω.1.2.1 i₁ := ringTime_succ_of_lt β ω.1 i₁.isLt
        have h2' : ringTime β ω.1 (i₂.val + 1) = ω.1.2.1 i₂ := ringTime_succ_of_lt β ω.1 i₂.isLt
        linarith [hgap ⟨i₁.val + 1, by omega⟩]
      have hlo := (h1 i₁).2.1
      have hhi := (h1 i₂).2.2
      push_cast at hhi
      have hmul : ((ringSlice S i₁ : ℝ) + 1) * hS S < (ringSlice S i₂ : ℝ) * hS S := by
        linarith
      have hreal : (ringSlice S i₁ : ℝ) + 1 < (ringSlice S i₂ : ℝ) :=
        lt_of_mul_lt_mul_right hmul (hhS_pos S).le
      have hnat : ringSlice S i₁ + 1 < ringSlice S i₂ := by exact_mod_cast hreal
      omega
    have hgood : ω.1 ∉ badSliceSet (S + 1) (hS S) := by
      rintro ⟨s, hcard⟩
      obtain ⟨i, hi, j, hj, hne⟩ := Finset.one_lt_card.mp hcard
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      have hsi : ringSlice S i = s.val :=
        eq_of_mem_halfOpen_slice (hhS_pos S) (h1 i).2.1 (h1 i).2.2 hi'.1 hi'.2
      have hsj : ringSlice S j = s.val :=
        eq_of_mem_halfOpen_slice (hhS_pos S) (h1 j).2.1 (h1 j).2.2 hj'.1 hj'.2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := h2 i j hlt; omega
      · have := h2 j i hgt; omega
    have hperm_eq : layeredEdgePerm d l (S + 1) (ωS S) = confPerm ω.1 := by
      dsimp only [ωS, sliceSwitchMap]
      rw [layeredEdgePerm_sliceSwitchEquiv hd]
      exact sliceEdgePerm_eq_confPerm (hhS_pos S) (hSh.symm ▸ hsim) hgood
    have hB0 : discBlocked0 d l (S + 1) T (ωS S) = contBlocked0 d l T ω := by
      ext x
      rw [mem_discBlocked0_iff, hperm_eq]
      have hseam : (fun y => ωS S (swSeam d l (S + 1) y)) = ω.2 := by
        funext y; simp [ωS, sliceSwitchMap, sliceSwitchEquiv, swSeam]
      rw [hseam]
      simp [contBlocked0]
    exact ⟨h1, h2, hgap, hB0⟩
  -- Define killed slice matrix `sliceMatKD S s`
  let sliceMatKD (S : ℕ) (s : Fin (S + 1)) : Matrix (X d l) (X d l) ℝ :=
    ((List.finRange (d * V d l)).reverse.map fun r =>
      discKilledStep d l (S + 1) β T (ωS S) x₀ A
        (sliceEdgeIdx (S := S + 1) hd (s, (eEquiv d l).symm r))).prod
  have hdiscKilled_eq_slices (S : ℕ) :
      discKilledKernel d l (S + 1) β T (ωS S) x₀ A =
        ((List.finRange (S + 1)).reverse.map (sliceMatKD S)).prod :=
    discKilledKernel_eq_slices_aux hd β T (ωS S) x₀ A
  let startSlice (S : ℕ) (j : ℕ) : ℕ :=
    if h0 : j = 0 then 0 else if h : j ≤ n then ringSlice S ⟨j - 1, by omega⟩ + 1 else S + 1
  let endSlice (S : ℕ) (j : ℕ) : ℕ :=
    if h : j < n then ringSlice S ⟨j, h⟩ else S + 1
  let blockMat (S : ℕ) (j : Fin (n + 1)) : Matrix (X d l) (X d l) ℝ :=
    let emp := (((List.finRange (S + 1)).filter fun s =>
      decide (startSlice S j.val ≤ s.val ∧ s.val < endSlice S j.val)).reverse.map (sliceMatKD S)).prod
    if hj : j.val < n then
      (if hs : ringSlice S ⟨j.val, hj⟩ < S + 1 then sliceMatKD S ⟨ringSlice S ⟨j.val, hj⟩, hs⟩ else 1) * emp
    else emp
  have hdiscKilled_eq_blocks : ∀ᶠ S : ℕ in atTop,
      discKilledKernel d l (S + 1) β T (ωS S) x₀ A =
        ((List.finRange (n + 1)).reverse.map (blockMat S)).prod := by
    filter_upwards [hlarge] with S hsmall
    rw [hdiscKilled_eq_slices S]
    obtain ⟨h1, h2, _, _⟩ := hring_props S hsmall
    let chunk (j : Fin (n + 1)) : List (Fin (S + 1)) :=
      (List.finRange (S + 1)).filter fun s =>
        decide (startSlice S j.val ≤ s.val ∧
          if h : j.val < n then s.val ≤ ringSlice S ⟨j.val, h⟩ else s.val < S + 1)
    have hchunk_mem (j : Fin (n + 1)) (s : Fin (S + 1)) :
        s ∈ chunk j ↔ startSlice S j.val ≤ s.val ∧
          if h : j.val < n then s.val ≤ ringSlice S ⟨j.val, h⟩ else s.val < S + 1 := by
      simp [chunk]
    have hblock_eq (j : Fin (n + 1)) :
        blockMat S j = ((chunk j).reverse.map (sliceMatKD S)).prod := by
      dsimp only [blockMat]
      by_cases hj : j.val < n
      · rw [dite_eq_left hj]
        have hs := (h1 ⟨j.val, hj⟩).1
        rw [dite_eq_left hs]
        have hst_le : startSlice S j.val ≤ ringSlice S ⟨j.val, hj⟩ := by
          dsimp only [startSlice]
          by_cases hj0 : j.val = 0
          · rw [dite_eq_left hj0]; exact Nat.zero_le _
          · rw [dite_eq_right hj0, dite_eq_left (Nat.le_of_lt hj)]
            exact h2 ⟨j.val - 1, by omega⟩ ⟨j.val, hj⟩ (by simp only [Fin.lt_def]; omega)
        have hchunk_split : chunk j =
            ((List.finRange (S + 1)).filter fun (s : Fin (S + 1)) =>
              decide (startSlice S j.val ≤ s.val ∧ s.val < endSlice S j.val)) ++
            [(⟨ringSlice S ⟨j.val, hj⟩, hs⟩ : Fin (S + 1))] := by
          have hpw1 : (chunk j).Pairwise (· < ·) := (List.pairwise_lt_finRange (S + 1)).filter _
          have hpw2 : (((List.finRange (S + 1)).filter fun (s : Fin (S + 1)) =>
              decide (startSlice S j.val ≤ s.val ∧ s.val < endSlice S j.val)) ++
              [(⟨ringSlice S ⟨j.val, hj⟩, hs⟩ : Fin (S + 1))]).Pairwise (· < ·) := by
            rw [List.pairwise_append]
            refine ⟨(List.pairwise_lt_finRange (S + 1)).filter _, List.pairwise_singleton _ _, ?_⟩
            intro a ha b hb
            simp only [List.mem_singleton] at hb; subst hb
            simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
              endSlice, dite_eq_left hj] at ha
            exact ha.2
          refine list_eq_of_pairwise_lt hpw1 hpw2 fun s => ?_
          rw [hchunk_mem, dite_eq_left hj, List.mem_append, List.mem_filter, List.mem_singleton]
          simp only [List.mem_finRange, true_and, decide_eq_true_eq, endSlice, dite_eq_left hj, Fin.ext_iff]
          omega
        rw [hchunk_split, List.reverse_append, List.reverse_singleton, List.singleton_append,
          List.map_cons, List.prod_cons]
      · rw [dite_eq_right hj]
        congr 2; dsimp only [chunk, endSlice]; simp [hj]
    have hflat_chunks : ((List.finRange (n + 1)).map chunk).flatten = List.finRange (S + 1) := by
      have hpw : (((List.finRange (n + 1)).map chunk).flatten).Pairwise (· < ·) := by
        rw [List.pairwise_flatten]
        refine ⟨?_, ?_⟩
        · intro L hL
          rcases List.mem_map.mp hL with ⟨j, _, rfl⟩
          exact (List.pairwise_lt_finRange (S + 1)).filter _
        · rw [List.pairwise_map]
          refine (List.pairwise_lt_finRange (n + 1)).imp fun {j₁ j₂} hjlt => ?_
          intro s₁ hs₁ s₂ hs₂
          rw [hchunk_mem] at hs₁ hs₂
          have hj1lt : j₁.val < n := lt_of_lt_of_le hjlt (Nat.le_of_lt_succ j₂.isLt)
          rw [dite_eq_left hj1lt] at hs₁
          have h12 : ringSlice S ⟨j₁.val, hj1lt⟩ + 1 ≤ startSlice S j₂.val := by
            dsimp only [startSlice]
            have hj2_ne : j₂.val ≠ 0 := by omega
            rw [dite_eq_right hj2_ne]
            by_cases hj2n : j₂.val ≤ n
            · rw [dite_eq_left hj2n]
              rcases eq_or_lt_of_le (show j₁.val ≤ j₂.val - 1 by omega) with heq | hlt
              · have : (⟨j₁.val, hj1lt⟩ : Fin n) = ⟨j₂.val - 1, by omega⟩ := Fin.ext heq; rw [this]
              · exact Nat.le_succ_of_le (h2 ⟨j₁.val, hj1lt⟩ ⟨j₂.val - 1, by omega⟩
                  (by simp only [Fin.lt_def]; omega))
            · rw [dite_eq_right hj2n]; exact (h1 ⟨j₁.val, hj1lt⟩).1
          change s₁.val < s₂.val; omega
      have hmem_all (s : Fin (S + 1)) : s ∈ ((List.finRange (n + 1)).map chunk).flatten := by
        let S_ge : Finset (Fin (n + 1)) := Finset.univ.filter fun j =>
          if h : j.val < n then s.val ≤ ringSlice S ⟨j.val, h⟩ else True
        have hne : S_ge.Nonempty := ⟨Fin.last n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
        let j := S_ge.min' hne
        have hj_mem := (Finset.mem_filter.mp (S_ge.min'_mem hne)).2
        refine List.mem_flatten.mpr ⟨chunk j, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩, ?_⟩
        rw [hchunk_mem]
        refine ⟨?_, ?_⟩
        · dsimp only [startSlice]
          by_cases hj0 : j.val = 0
          · rw [dite_eq_left hj0]; exact Nat.zero_le _
          · rw [dite_eq_right hj0, dite_eq_left (Nat.le_of_lt_succ j.isLt)]
            by_contra hlt; push Not at hlt
            let jprev : Fin (n + 1) := ⟨j.val - 1, by omega⟩
            have hjprev_in : jprev ∈ S_ge := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rw [dite_eq_left (by dsimp only [jprev]; omega)]
              dsimp only [jprev]; omega
            have hle : j.val ≤ jprev.val := S_ge.min'_le jprev hjprev_in
            dsimp only [jprev] at hle; omega
        · by_cases h : j.val < n
          · rw [dite_eq_left h] at hj_mem ⊢; exact hj_mem
          · rw [dite_eq_right h]; exact s.isLt
      exact list_eq_of_pairwise_lt hpw (List.pairwise_lt_finRange (S + 1))
        fun s => ⟨fun _ => List.mem_finRange s, fun _ => hmem_all s⟩
    have hmap_eq : (List.finRange (n + 1)).reverse.map (blockMat S) =
        (List.finRange (n + 1)).reverse.map fun j => ((chunk j).reverse.map (sliceMatKD S)).prod :=
      List.map_congr_left fun j _ => hblock_eq j
    rw [hmap_eq]
    have hprod_eq :
        ((List.finRange (n + 1)).reverse.map fun j => ((chunk j).reverse.map (sliceMatKD S)).prod).prod =
        ((((List.finRange (n + 1)).map chunk).flatten).reverse.map (sliceMatKD S)).prod := by
      rw [List.reverse_flatten, List.map_reverse, List.map_flatten, List.prod_flatten,
        List.map_map, List.map_map]
      simp only [← List.map_reverse, List.map_map]; rfl
    rw [hprod_eq, hflat_chunks]
  -- Prove convergence of each killed block `blockMat S j → killedSegStep 0 β j`
  have hblock_lim (j : Fin (n + 1)) :
      ∀ x y : X d l,
        Tendsto (fun S => blockMat S j x y) atTop
          (nhds (killedSegStep d l β T ω x₀ A 0 β j x y)) := by
    have hprefix_eq (S : ℕ) (hsmall : hS S < g0 / 2) (k : Fin ((S + 1) * (d * V d l) + 1))
        (hbelow : ∀ i : Fin n, i.val < j.val →
          (sliceEdgeIdx (S := S + 1) hd (⟨ringSlice S i, (hring_props S hsmall).1 i |>.1⟩, ω.1.2.2 i)).val < k.val)
        (habove : ∀ i : Fin n, j.val ≤ i.val →
          k.val ≤ (sliceEdgeIdx (S := S + 1) hd (⟨ringSlice S i, (hring_props S hsmall).1 i |>.1⟩, ω.1.2.2 i)).val) :
        discPrefixPerm d l (S + 1) (ωS S) k = confPermPrefix d l ω.1 j.val :=
      discPrefixPerm_eq_confPermPrefix_aux hd (hhS_pos S) ω (ringSlice S)
        (hring_props S hsmall).1 (hring_props S hsmall).2.1 j k hbelow habove
    -- Empty-slice product convergence: `empMat S → killedStep (segBlocked j) (segDur 0 β j)`
    let empMat (S : ℕ) : Matrix (X d l) (X d l) ℝ :=
      (((List.finRange (S + 1)).filter fun s =>
        decide (startSlice S j.val ≤ s.val ∧ s.val < endSlice S j.val)).reverse.map (sliceMatKD S)).prod
    have hemp_lim : ∀ x y : X d l,
        Tendsto (fun S => empMat S x y) atTop
          (nhds (killedStep d l (segBlocked d l T ω j.val) x₀ A (segDur β ω.1 0 β j.val) x y)) := by
      let mCnt : ℕ → ℕ := fun S => endSlice S j.val - startSlice S j.val
      have hemp_eq : ∀ᶠ S : ℕ in atTop,
          empMat S = (sliceMatKilled d l (segBlocked d l T ω j.val) x₀ A (1 - Real.exp (-(hS S)))) ^ (mCnt S) := by
        filter_upwards [hlarge] with S hsmall
        obtain ⟨h1, h2, _, hB0⟩ := hring_props S hsmall
        have hslice_eq (s : Fin (S + 1)) (hs1 : startSlice S j.val ≤ s.val) (hs2 : s.val < endSlice S j.val) :
            sliceMatKD S s = sliceMatKilled d l (segBlocked d l T ω j.val) x₀ A (1 - Real.exp (-(hS S))) := by
          dsimp only [sliceMatKD, sliceMatKilled]
          apply congrArg List.prod
          refine List.map_congr_left fun r _ => ?_
          let k := sliceEdgeIdx (S := S + 1) hd (s, (eEquiv d l).symm r)
          have hlayer_k : layerEdge d l (S + 1) k = (eEquiv d l).symm r := by
            dsimp only [k, layerEdge, sliceEdgeIdx, Equiv.coe_fn_mk]
            have hmod : (s.val * (d * V d l) + (eEquiv d l ((eEquiv d l).symm r)).val) % (d * V d l) = r.val := by
              rw [Equiv.apply_symm_apply, mul_comm s.val (d * V d l), Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
            exact congrArg (eEquiv d l).symm (Fin.ext hmod)
          have hBk : discBlockedLayer d l (S + 1) T (ωS S) k.castSucc = segBlocked d l T ω j.val := by
            have hpref := hprefix_eq S hsmall k.castSucc
              (fun i hi => by
                have hsi : ringSlice S i < s.val := by
                  have hle_st : ringSlice S i + 1 ≤ startSlice S j.val := by
                    dsimp only [startSlice]
                    have hj0 : j.val ≠ 0 := by omega
                    rw [dite_eq_right hj0, dite_eq_left (Nat.le_of_lt_succ j.isLt)]
                    rcases eq_or_lt_of_le (show i.val ≤ j.val - 1 by omega) with heq | hlt
                    · have : i = ⟨j.val - 1, by omega⟩ := Fin.ext heq; rw [this]
                    · exact Nat.le_succ_of_le (h2 i ⟨j.val - 1, by omega⟩ (by simp only [Fin.lt_def]; omega))
                  omega
                dsimp only [k, sliceEdgeIdx, Equiv.coe_fn_mk, Fin.val_castSucc]
                have he := (eEquiv d l (ω.1.2.2 i)).isLt
                calc ringSlice S i * (d * V d l) + (eEquiv d l (ω.1.2.2 i)).val
                    < (ringSlice S i + 1) * (d * V d l) := by nlinarith
                  _ ≤ s.val * (d * V d l) := Nat.mul_le_mul_right _ hsi
                  _ ≤ s.val * (d * V d l) + (eEquiv d l ((eEquiv d l).symm r)).val := Nat.le_add_right _ _)
              (fun i hi => by
                have hsi : s.val < ringSlice S i := by
                  have hend_le : endSlice S j.val ≤ ringSlice S i := by
                    dsimp only [endSlice]; have hjn : j.val < n := by omega
                    rw [dite_eq_left hjn]
                    rcases eq_or_lt_of_le hi with heq | hlt
                    · have : (⟨j.val, hjn⟩ : Fin n) = i := Fin.ext heq; rw [this]
                    · exact Nat.le_of_succ_le (h2 ⟨j.val, hjn⟩ i (by simp only [Fin.lt_def]; omega))
                  omega
                dsimp only [k, sliceEdgeIdx, Equiv.coe_fn_mk, Fin.val_castSucc]
                rw [Equiv.apply_symm_apply]; have hr := r.isLt
                exact le_of_lt (calc s.val * (d * V d l) + r.val
                    < (s.val + 1) * (d * V d l) := by nlinarith
                  _ ≤ ringSlice S i * (d * V d l) := Nat.mul_le_mul_right _ hsi
                  _ ≤ ringSlice S i * (d * V d l) + (eEquiv d l (ω.1.2.2 i)).val := Nat.le_add_right _ _))
            ext z; rw [mem_discBlockedLayer_iff, hpref, hB0]; simp [segBlocked]
          have hbit_false : ωS S (swEdge d l (S + 1) k) = false := by
            dsimp only [ωS]; rw [sliceSwitchMap_swEdge]; simp only [k, Equiv.symm_apply_apply]
            unfold sliceBits; rw [decide_eq_false_iff_not]
            rintro ⟨i, hi1, hi2, _⟩
            have hsi : ringSlice S i = s.val :=
              eq_of_mem_halfOpen_slice (hhS_pos S) (h1 i).2.1 (h1 i).2.2 hi1 hi2
            by_cases hij : i.val < j.val
            · have hle_st : ringSlice S i + 1 ≤ startSlice S j.val := by
                dsimp only [startSlice]
                have hj0 : j.val ≠ 0 := by omega
                rw [dite_eq_right hj0, dite_eq_left (Nat.le_of_lt_succ j.isLt)]
                rcases eq_or_lt_of_le (show i.val ≤ j.val - 1 by omega) with heq | hlt
                · have : i = ⟨j.val - 1, by omega⟩ := Fin.ext heq; rw [this]
                · exact Nat.le_succ_of_le (h2 i ⟨j.val - 1, by omega⟩ (by simp only [Fin.lt_def]; omega))
              omega
            · have hend_le : endSlice S j.val ≤ ringSlice S i := by
                dsimp only [endSlice]; have hjn : j.val < n := by omega
                rw [dite_eq_left hjn]
                rcases eq_or_lt_of_le (show j.val ≤ i.val by omega) with heq | hlt
                · have : (⟨j.val, hjn⟩ : Fin n) = i := Fin.ext heq; rw [this]
                · exact Nat.le_of_succ_le (h2 ⟨j.val, hjn⟩ i (by simp only [Fin.lt_def]; omega))
              omega
          change discKilledStep d l (S + 1) β T (ωS S) x₀ A k = _
          unfold discKilledStep discStepMat
          simp only [swEdge_mem_discUsed_iff, hBk, hlayer_k, hbit_false]
          have hiff : ¬ ((eEquiv d l).symm r).1 ∈ segBlocked d l T ω j.val ∧
              ¬ tip ((eEquiv d l).symm r) ∈ segBlocked d l T ω j.val ↔
              ¬ (((eEquiv d l).symm r).1 ∈ segBlocked d l T ω j.val ∨
                 tip ((eEquiv d l).symm r) ∈ segBlocked d l T ω j.val) := not_or.symm
          by_cases hJ : ((eEquiv d l).symm r).1 ∈ segBlocked d l T ω j.val ∨
              tip ((eEquiv d l).symm r) ∈ segBlocked d l T ω j.val
          · rw [ite_eq_left hJ, ite_eq_right (mt hiff.mp (not_not.mpr hJ))]; simp
          · rw [ite_eq_right hJ, ite_eq_left (hiff.mpr hJ)]
        have hlen : ((List.finRange (S + 1)).filter fun s =>
            decide (startSlice S j.val ≤ s.val ∧ s.val < endSlice S j.val)).length = mCnt S := by
          have hend_le : endSlice S j.val ≤ S + 1 := by
            dsimp only [endSlice]; split_ifs with hlt; exact (h1 ⟨j.val, hlt⟩).1.le; exact le_rfl
          have hcard : (((List.finRange (S + 1)).filter fun s =>
              decide (startSlice S j.val ≤ s.val ∧ s.val < endSlice S j.val)).toFinset).card = mCnt S := by
            have heq_set : ((List.finRange (S + 1)).filter fun s =>
                decide (startSlice S j.val ≤ s.val ∧ s.val < endSlice S j.val)).toFinset =
                (Finset.Ico (startSlice S j.val) (endSlice S j.val)).attach.image fun a =>
                  ⟨a.val, lt_of_lt_of_le (Finset.mem_Ico.mp a.property).2 hend_le⟩ := by
              ext s
              simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
                decide_eq_true_eq, Finset.mem_image, Finset.mem_attach, Subtype.exists, Finset.mem_Ico]
              constructor
              · intro hs; exact ⟨s.val, hs, Fin.ext rfl⟩
              · rintro ⟨a, ha, rfl⟩; exact ha
            rw [heq_set, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
              Finset.card_attach, Nat.card_Ico]
          have hnd := ((List.nodup_finRange (S + 1)).filter fun s =>
            decide (startSlice S j.val ≤ s.val ∧ s.val < endSlice S j.val))
          rw [← List.toFinset_card_of_nodup hnd, hcard]
        dsimp only [empMat]
        have hconst : (((List.finRange (S + 1)).filter fun s =>
            decide (startSlice S j.val ≤ s.val ∧ s.val < endSlice S j.val)).reverse.map (sliceMatKD S)) =
            List.replicate (mCnt S) (sliceMatKilled d l (segBlocked d l T ω j.val) x₀ A (1 - Real.exp (-(hS S)))) := by
          refine List.ext_getElem (by rw [List.length_map, List.length_reverse, List.length_replicate, hlen])
            fun i hi1 hi2 => ?_
          rw [List.getElem_map, List.getElem_replicate]
          have hi1' : i < ((List.finRange (S + 1)).filter fun s =>
              decide (startSlice S j.val ≤ s.val ∧ s.val < endSlice S j.val)).reverse.length := by
            simpa only [List.length_map] using hi1
          have hmem := List.mem_reverse.mp (List.getElem_mem hi1')
          simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hmem
          exact hslice_eq _ hmem.1 hmem.2
        rw [hconst, List.prod_replicate]
      have hmh_lim : Tendsto (fun S => (mCnt S : ℝ) * hS S) atTop (nhds (segDur β ω.1 0 β j.val)) := by
        have hdur_eq : segDur β ω.1 0 β j.val = ringTime β ω.1 (j.val + 1) - ringTime β ω.1 j.val := by
          unfold segDur
          have hlo : 0 ≤ ringTime β ω.1 j.val := ringTime_nonneg hβ hsim (Nat.le_of_lt j.isLt)
          have hhi : ringTime β ω.1 (j.val + 1) ≤ β := ringTime_le_beta hβ hsim (Nat.succ_le_of_lt j.isLt)
          have hle : ringTime β ω.1 j.val ≤ ringTime β ω.1 (j.val + 1) :=
            ringTime_mono hβ hsim (Nat.le_succ j.val) (Nat.succ_le_of_lt j.isLt)
          rw [min_eq_right hhi, max_eq_right hlo, max_eq_right (sub_nonneg.mpr hle)]
        rw [hdur_eq, tendsto_iff_norm_sub_tendsto_zero]
        have hbd : ∀ᶠ S : ℕ in atTop,
            ‖(mCnt S : ℝ) * hS S - (ringTime β ω.1 (j.val + 1) - ringTime β ω.1 j.val)‖ ≤ 2 * hS S := by
          filter_upwards [hlarge] with S hsmall
          obtain ⟨h1, h2, _, _⟩ := hring_props S hsmall
          have hst_bd : ringTime β ω.1 j.val ≤ (startSlice S j.val : ℝ) * hS S ∧
              (startSlice S j.val : ℝ) * hS S ≤ ringTime β ω.1 j.val + hS S := by
            dsimp only [startSlice]
            by_cases hj0 : j.val = 0
            · rw [dite_eq_left hj0, hj0, ringTime_zero]; simp [(hhS_pos S).le]
            · rw [dite_eq_right hj0, dite_eq_left (Nat.le_of_lt_succ j.isLt)]
              have hlt_n : j.val - 1 < n := by have := j.isLt; omega
              have hr := ringTime_succ_of_lt β ω.1 hlt_n
              rw [show j.val - 1 + 1 = j.val by omega] at hr
              rw [hr]; push_cast
              have hi := h1 ⟨j.val - 1, hlt_n⟩; push_cast at hi
              constructor <;> nlinarith
          have hend_bd : ringTime β ω.1 (j.val + 1) - hS S ≤ (endSlice S j.val : ℝ) * hS S ∧
              (endSlice S j.val : ℝ) * hS S ≤ ringTime β ω.1 (j.val + 1) := by
            dsimp only [endSlice]
            by_cases hjlt : j.val < n
            · rw [dite_eq_left hjlt, ringTime_succ_of_lt β ω.1 hjlt]
              have hi := h1 ⟨j.val, hjlt⟩; push_cast at hi
              constructor <;> nlinarith
            · have hjeq : j.val = n := by have := j.isLt; omega
              rw [dite_eq_right hjlt, hjeq, ringTime_last β ω.1]
              have hmul : ((S + 1 : ℕ) : ℝ) * hS S = β := by
                dsimp only [hS]; exact mul_div_cancel₀ β (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero S))
              rw [hmul]; constructor <;> linarith [hhS_pos S]
          have hst_le_end : startSlice S j.val ≤ endSlice S j.val := by
            have hreal : (startSlice S j.val : ℝ) * hS S ≤ (endSlice S j.val : ℝ) * hS S := by
              have hgap : g0 ≤ ringTime β ω.1 (j.val + 1) - ringTime β ω.1 j.val :=
                (hring_props S hsmall).2.2.1 j
              linarith
            have hreal' : (startSlice S j.val : ℝ) ≤ (endSlice S j.val : ℝ) :=
              le_of_mul_le_mul_right hreal (hhS_pos S)
            exact_mod_cast hreal'
          have hm_cast : (mCnt S : ℝ) * hS S = (endSlice S j.val : ℝ) * hS S - (startSlice S j.val : ℝ) * hS S := by
            dsimp only [mCnt]; rw [Nat.cast_sub hst_le_end, sub_mul]
          rw [hm_cast, Real.norm_eq_abs, abs_le]
          constructor <;> linarith
        exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbd
          (by simpa using hhS_lim.const_mul (2 : ℝ))
      have hm_pos : ∀ᶠ S : ℕ in atTop, 1 ≤ mCnt S := by
        have hdur_pos : 0 < segDur β ω.1 0 β j.val := by
          unfold segDur
          have hlo : 0 ≤ ringTime β ω.1 j.val := ringTime_nonneg hβ hsim (Nat.le_of_lt j.isLt)
          have hhi : ringTime β ω.1 (j.val + 1) ≤ β := ringTime_le_beta hβ hsim (Nat.succ_le_of_lt j.isLt)
          have hlt := ringTime_strictMono hβ hsim (Nat.lt_succ_self j.val) (Nat.succ_le_of_lt j.isLt)
          rw [min_eq_right hhi, max_eq_right hlo, max_eq_right (sub_nonneg.mpr hlt.le)]
          exact sub_pos.mpr hlt
        filter_upwards [hmh_lim.eventually (lt_mem_nhds hdur_pos)] with S hpos
        by_contra h0; push Not at h0
        have hm0 : mCnt S = 0 := Nat.lt_one_iff.mp h0
        rw [hm0, Nat.cast_zero, zero_mul] at hpos
        exact lt_irrefl 0 hpos
      intro x y
      refine (tendsto_sliceMatKilled_pow hd (segBlocked d l T ω j.val) x₀ A
        (fun S => (hhS_pos S).le) hhS_lim hm_pos hmh_lim x y).congr' ?_
      filter_upwards [hemp_eq] with S hS
      rw [hS]
    -- Combine ring slice (when `j.val < n`) with empty-slice product
    by_cases hj : j.val < n
    · have hring_lim : ∀ x y : X d l,
          Tendsto (fun S =>
            (if hs : ringSlice S ⟨j.val, hj⟩ < S + 1 then sliceMatKD S ⟨ringSlice S ⟨j.val, hj⟩, hs⟩ else 1) x y)
          atTop (nhds ((projBall d l x₀ A * permMatX (jumpPerm d l T ω ⟨j.val, hj⟩) * projBall d l x₀ A) x y)) := by
        let r0 : Fin (d * V d l) := eEquiv d l (ω.1.2.2 ⟨j.val, hj⟩)
        let factor (S : ℕ) (r : Fin (d * V d l)) : Matrix (X d l) (X d l) ℝ :=
          if hs : ringSlice S ⟨j.val, hj⟩ < S + 1 then
            discKilledStep d l (S + 1) β T (ωS S) x₀ A
              (sliceEdgeIdx (S := S + 1) hd (⟨ringSlice S ⟨j.val, hj⟩, hs⟩, (eEquiv d l).symm r))
          else projBall d l x₀ A
        let limFactor (r : Fin (d * V d l)) : Matrix (X d l) (X d l) ℝ :=
          if r = r0 then projBall d l x₀ A * permMatX (jumpPerm d l T ω ⟨j.val, hj⟩) * projBall d l x₀ A
          else projBall d l x₀ A
        have hp_lim : Tendsto (fun S => 1 - Real.exp (-(hS S))) atTop (nhds 0) := by
          have h1 : Tendsto (fun S => Real.exp (-(hS S))) atTop (nhds 1) := by
            simpa only [Function.comp_def, Real.exp_zero] using
              (Real.continuous_exp.tendsto 0).comp hhS_lim.neg
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
        have hfac_lim (r : Fin (d * V d l)) :
            ∀ x y : X d l, Tendsto (fun S => factor S r x y) atTop (nhds (limFactor r x y)) := by
          by_cases hr : r = r0
          · subst hr
            have hev : ∀ᶠ S : ℕ in atTop,
                factor S r0 = if isExposedRing d l T ω ⟨j.val, hj⟩
                  then projBall d l x₀ A * permMatX (step d l (ω.1.2.2 ⟨j.val, hj⟩)) * projBall d l x₀ A
                  else projBall d l x₀ A *
                    ((1 - (1 - Real.exp (-(hS S)))) • (1 : Matrix (X d l) (X d l) ℝ) +
                      (1 - Real.exp (-(hS S))) • permMatX (step d l (ω.1.2.2 ⟨j.val, hj⟩))) *
                    projBall d l x₀ A := by
              filter_upwards [hlarge] with S hsmall
              obtain ⟨h1, h2, _, hB0⟩ := hring_props S hsmall
              have hs := (h1 ⟨j.val, hj⟩).1
              dsimp only [factor]; rw [dite_eq_left hs]
              let k := sliceEdgeIdx (S := S + 1) hd (⟨ringSlice S ⟨j.val, hj⟩, hs⟩, (eEquiv d l).symm r0)
              have hlayer_k : layerEdge d l (S + 1) k = ω.1.2.2 ⟨j.val, hj⟩ := by
                dsimp only [k, r0, layerEdge, sliceEdgeIdx, Equiv.coe_fn_mk]
                simp only [Equiv.symm_apply_apply]
                have hmod : (ringSlice S ⟨j.val, hj⟩ * (d * V d l) + (eEquiv d l (ω.1.2.2 ⟨j.val, hj⟩)).val) %
                    (d * V d l) = (eEquiv d l (ω.1.2.2 ⟨j.val, hj⟩)).val := by
                  rw [mul_comm _ (d * V d l), Nat.mul_add_mod, Nat.mod_eq_of_lt (eEquiv d l _).isLt]
                exact (Equiv.symm_apply_eq (eEquiv d l)).mpr (Fin.ext hmod)
              have hbit_true : ωS S (swEdge d l (S + 1) k) = true := by
                dsimp only [ωS]; rw [sliceSwitchMap_swEdge]
                simp only [k, Equiv.symm_apply_apply, sliceBits, decide_eq_true_eq]
                exact ⟨⟨j.val, hj⟩, (h1 ⟨j.val, hj⟩).2.1, (h1 ⟨j.val, hj⟩).2.2, by simp [r0]⟩
              have hBk : discBlockedLayer d l (S + 1) T (ωS S) k.castSucc = segBlocked d l T ω j.val := by
                have hpref := hprefix_eq S hsmall k.castSucc
                  (fun i hi => by
                    have hsi : ringSlice S i < ringSlice S ⟨j.val, hj⟩ :=
                      h2 i ⟨j.val, hj⟩ (by simp only [Fin.lt_def]; exact hi)
                    dsimp only [k, sliceEdgeIdx, Equiv.coe_fn_mk, Fin.val_castSucc]
                    have he := (eEquiv d l (ω.1.2.2 i)).isLt
                    calc ringSlice S i * (d * V d l) + (eEquiv d l (ω.1.2.2 i)).val
                        < (ringSlice S i + 1) * (d * V d l) := by nlinarith
                      _ ≤ ringSlice S ⟨j.val, hj⟩ * (d * V d l) := Nat.mul_le_mul_right _ hsi
                      _ ≤ ringSlice S ⟨j.val, hj⟩ * (d * V d l) + (eEquiv d l ((eEquiv d l).symm r0)).val :=
                        Nat.le_add_right _ _)
                  (fun i hi => by
                    dsimp only [k, sliceEdgeIdx, Equiv.coe_fn_mk, Fin.val_castSucc]
                    rcases eq_or_lt_of_le hi with heq | hlt
                    · have hi' : i = ⟨j.val, hj⟩ := Fin.ext heq.symm; subst hi'; simp [r0]
                    · have hsi : ringSlice S ⟨j.val, hj⟩ < ringSlice S i :=
                        h2 ⟨j.val, hj⟩ i (by simp only [Fin.lt_def]; exact hlt)
                      rw [Equiv.apply_symm_apply]; have hr0 := r0.isLt
                      exact le_of_lt (calc ringSlice S ⟨j.val, hj⟩ * (d * V d l) + r0.val
                          < (ringSlice S ⟨j.val, hj⟩ + 1) * (d * V d l) := by nlinarith
                        _ ≤ ringSlice S i * (d * V d l) := Nat.mul_le_mul_right _ hsi
                        _ ≤ ringSlice S i * (d * V d l) + (eEquiv d l (ω.1.2.2 i)).val := Nat.le_add_right _ _))
                ext z; rw [mem_discBlockedLayer_iff, hpref, hB0]; simp [segBlocked]
              change discKilledStep d l (S + 1) β T (ωS S) x₀ A k = _
              unfold discKilledStep discStepMat
              simp only [swEdge_mem_discUsed_iff, hBk, hlayer_k, hbit_true]
              by_cases hexp : isExposedRing d l T ω ⟨j.val, hj⟩
              · rw [ite_eq_left hexp]; unfold isExposedRing at hexp; rw [ite_eq_left hexp]; simp
              · rw [ite_eq_right hexp]; unfold isExposedRing at hexp; rw [ite_eq_right hexp]
            intro x y
            dsimp only [limFactor]; rw [ite_eq_left rfl]
            by_cases hexp : isExposedRing d l T ω ⟨j.val, hj⟩
            · refine tendsto_const_nhds.congr' ?_
              filter_upwards [hev] with S hS
              rw [hS, ite_eq_left hexp]; simp [jumpPerm, hexp]
            · have hlim1 : Tendsto (fun S =>
                  (projBall d l x₀ A *
                    ((1 - (1 - Real.exp (-(hS S)))) • (1 : Matrix (X d l) (X d l) ℝ) +
                      (1 - Real.exp (-(hS S))) • permMatX (step d l (ω.1.2.2 ⟨j.val, hj⟩))) *
                    projBall d l x₀ A) x y)
                  atTop (nhds ((projBall d l x₀ A * (1 : Matrix (X d l) (X d l) ℝ) * projBall d l x₀ A) x y)) := by
                have hmid : ∀ a b, Tendsto (fun S =>
                    ((1 - (1 - Real.exp (-(hS S)))) • (1 : Matrix (X d l) (X d l) ℝ) +
                      (1 - Real.exp (-(hS S))) • permMatX (step d l (ω.1.2.2 ⟨j.val, hj⟩))) a b)
                    atTop (nhds ((1 : Matrix (X d l) (X d l) ℝ) a b)) := by
                  intro a b
                  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
                  have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).sub hp_lim).mul
                    (tendsto_const_nhds (x := (1 : Matrix (X d l) (X d l) ℝ) a b))).add
                    (hp_lim.mul (tendsto_const_nhds (x := permMatX (step d l (ω.1.2.2 ⟨j.val, hj⟩)) a b)))
                  simpa using h1
                have hPconst : ∀ a b : X d l,
                    Tendsto (fun _ : ℕ => projBall d l x₀ A a b) atTop (nhds (projBall d l x₀ A a b)) :=
                  fun _ _ => tendsto_const_nhds
                exact tendsto_matrix_mul (tendsto_matrix_mul hPconst hmid) hPconst x y
              have h1eq : permMatX (jumpPerm d l T ω ⟨j.val, hj⟩) = (1 : Matrix (X d l) (X d l) ℝ) := by
                ext a b; simp [jumpPerm, hexp, permMatX, Matrix.one_apply, eq_comm]
              rw [h1eq]
              refine hlim1.congr' ?_
              filter_upwards [hev] with S hS
              rw [hS, ite_eq_right hexp]
          · have hev_bound : ∀ᶠ S : ℕ in atTop, ∀ x y : X d l,
                |factor S r x y - projBall d l x₀ A x y| ≤ 2 * (1 - Real.exp (-(hS S))) := by
              filter_upwards [hlarge] with S hsmall x y
              obtain ⟨h1, _, _, _⟩ := hring_props S hsmall
              have hs := (h1 ⟨j.val, hj⟩).1
              dsimp only [factor]; rw [dite_eq_left hs]
              let k := sliceEdgeIdx (S := S + 1) hd (⟨ringSlice S ⟨j.val, hj⟩, hs⟩, (eEquiv d l).symm r)
              have hbit_false : ωS S (swEdge d l (S + 1) k) = false := by
                dsimp only [ωS]; rw [sliceSwitchMap_swEdge]; simp only [k, Equiv.symm_apply_apply]
                unfold sliceBits; rw [decide_eq_false_iff_not]
                rintro ⟨i, hi1, hi2, heq⟩
                have hsi : ringSlice S i = ringSlice S ⟨j.val, hj⟩ :=
                  eq_of_mem_halfOpen_slice (hhS_pos S) (h1 i).2.1 (h1 i).2.2 hi1 hi2
                have hi_eq : i = ⟨j.val, hj⟩ := by
                  by_contra hne'
                  rcases lt_or_gt_of_ne hne' with hlt | hgt
                  · have := (hring_props S hsmall).2.1 i ⟨j.val, hj⟩ hlt; omega
                  · have := (hring_props S hsmall).2.1 ⟨j.val, hj⟩ i hgt; omega
                subst hi_eq
                exact hr ((Equiv.symm_apply_eq (eEquiv d l)).mp heq.symm)
              unfold discKilledStep discStepMat
              rw [hbit_false]
              have hp0 : 0 ≤ 1 - Real.exp (-(hS S)) := by
                linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hhS_pos S).le)]
              by_cases hJ : swEdge d l (S + 1) k ∈ discUsed d l (S + 1) (discBlocked d l (S + 1) T (ωS S))
              · dsimp only [k] at hJ
                simp only [hJ, ↓reduceIte, Bool.false_eq_true, Matrix.mul_one, projBall_mul_projBall,
                  sub_self, abs_zero]
                linarith
              · rw [ite_eq_right hJ, mul_projBall_apply, projBall_mul_apply, projBall_apply]
                by_cases hy : y ∈ ballT d l x₀ A
                · rw [ite_eq_left hy]
                  by_cases hx : x ∈ ballT d l x₀ A
                  · rw [ite_eq_left hx]
                    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
                    have hP1 : (if x = y ∧ x ∈ ballT d l x₀ A then (1 : ℝ) else 0) =
                        (1 : Matrix (X d l) (X d l) ℝ) x y := by
                      simp [Matrix.one_apply, hx]
                    rw [hP1]
                    have hdiff : ((1 - (1 - Real.exp (-(hS S)))) * (1 : Matrix (X d l) (X d l) ℝ) x y +
                        (1 - Real.exp (-(hS S))) * permMatX (step d l (layerEdge d l (S + 1) k)) x y) -
                        (1 : Matrix (X d l) (X d l) ℝ) x y =
                        (1 - Real.exp (-(hS S))) *
                          (permMatX (step d l (layerEdge d l (S + 1) k)) x y -
                            (1 : Matrix (X d l) (X d l) ℝ) x y) := by ring
                    rw [hdiff, abs_mul, abs_of_nonneg hp0]
                    have hbd : |permMatX (step d l (layerEdge d l (S + 1) k)) x y -
                        (1 : Matrix (X d l) (X d l) ℝ) x y| ≤ 2 := by
                      unfold permMatX; simp only [Matrix.one_apply]; split_ifs <;> norm_num
                    nlinarith
                  · have hne : ¬ (x = y ∧ x ∈ ballT d l x₀ A) := fun h => hx h.2
                    rw [ite_eq_right hx, ite_eq_right hne, sub_self, abs_zero]; linarith
                · have hne : ¬ (x = y ∧ x ∈ ballT d l x₀ A) := fun h => hy (h.1 ▸ h.2)
                  rw [ite_eq_right hy, ite_eq_right hne, sub_self, abs_zero]; linarith
            intro x y
            dsimp only [limFactor]; rw [ite_eq_right hr]
            rw [tendsto_iff_norm_sub_tendsto_zero]
            exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
              (by filter_upwards [hev_bound] with S hS; simpa [Real.norm_eq_abs] using hS x y)
              (by simpa using hp_lim.const_mul (2 : ℝ))
        -- Product of `limFactor r` equals `projBall * permMatX (jumpPerm j) * projBall`
        have hlim_prod : ((List.finRange (d * V d l)).reverse.map limFactor).prod =
            projBall d l x₀ A * permMatX (jumpPerm d l T ω ⟨j.val, hj⟩) * projBall d l x₀ A := by
          have hgen : ∀ (L : List (Fin (d * V d l))), L.Nodup → r0 ∈ L →
              (L.map limFactor).prod =
                projBall d l x₀ A * permMatX (jumpPerm d l T ω ⟨j.val, hj⟩) * projBall d l x₀ A := by
            intro L
            induction L with
            | nil => intro _ hm; cases hm
            | cons a tl ih =>
              intro hnd hm
              rcases List.nodup_cons.mp hnd with ⟨hnot, hnd'⟩
              simp only [List.map_cons, List.prod_cons]
              by_cases ha : a = r0
              · subst ha
                have htlP : ∀ M ∈ tl.map limFactor, M = projBall d l x₀ A := by
                  intro M hM
                  rcases List.mem_map.mp hM with ⟨r, hrm, rfl⟩
                  dsimp only [limFactor]; rw [ite_eq_right (fun h : r = r0 => hnot (h ▸ hrm))]
                have hprod_P : (tl.map limFactor).prod = 1 ∨ (tl.map limFactor).prod = projBall d l x₀ A := by
                  cases htl : tl with
                  | nil => left; simp
                  | cons b tl' =>
                    right
                    have hall : ∀ c ∈ b :: tl', limFactor c = projBall d l x₀ A :=
                      fun c hc => htlP _ (List.mem_map_of_mem (by rwa [htl]))
                    have hrep : ((b :: tl').map limFactor) = List.replicate (tl'.length + 1) (projBall d l x₀ A) := by
                      refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
                      rw [List.getElem_map, List.getElem_replicate]
                      exact hall _ (List.getElem_mem _)
                    rw [hrep, List.prod_replicate]
                    have hpowP : ∀ k : ℕ, (projBall d l x₀ A) ^ (k + 1) = projBall d l x₀ A := by
                      intro k; induction k with
                      | zero => simp
                      | succ k ihk => rw [pow_succ, ihk, projBall_mul_projBall]
                    exact hpowP tl'.length
                dsimp only [limFactor]; rw [ite_eq_left rfl]
                rcases hprod_P with h1 | hP
                · rw [h1, mul_one]
                · rw [hP, Matrix.mul_assoc, projBall_mul_projBall]
              · have hm' : r0 ∈ tl := (List.mem_cons.mp hm).resolve_left (Ne.symm ha)
                dsimp only [limFactor]; rw [ite_eq_right ha, ih hnd' hm',
                  ← Matrix.mul_assoc, ← Matrix.mul_assoc, projBall_mul_projBall]
          exact hgen _ (List.nodup_reverse.mpr (List.nodup_finRange _))
            (List.mem_reverse.mpr (List.mem_finRange r0))
        intro x y
        have hprod_lim := tendsto_matrix_list_prod hfac_lim x y
        rw [hlim_prod] at hprod_lim
        refine hprod_lim.congr' ?_
        filter_upwards [hlarge] with S hsmall
        have hs := ((hring_props S hsmall).1 ⟨j.val, hj⟩).1
        rw [dite_eq_left hs]
        have hmat : ((List.finRange (d * V d l)).reverse.map (factor S)).prod =
            sliceMatKD S ⟨ringSlice S ⟨j.val, hj⟩, hs⟩ := by
          dsimp only [sliceMatKD, factor]
          congr 1; exact List.map_congr_left fun r _ => dite_eq_left hs
        exact congrFun (congrFun hmat x) y
      intro x y
      have hseg : killedSegStep d l β T ω x₀ A 0 β j =
          (projBall d l x₀ A * permMatX (jumpPerm d l T ω ⟨j.val, hj⟩) * projBall d l x₀ A) *
            killedStep d l (segBlocked d l T ω j.val) x₀ A (segDur β ω.1 0 β j.val) := by
        unfold killedSegStep
        rw [dite_eq_left hj, ite_eq_left ⟨(hsim.2 ⟨j.val, hj⟩).1, (hsim.2 ⟨j.val, hj⟩).2.le⟩]
      rw [hseg]
      exact (tendsto_matrix_mul hring_lim hemp_lim x y).congr fun S => by
        dsimp only [blockMat, empMat]; rw [dite_eq_left hj]
    · intro x y
      have hseg : killedSegStep d l β T ω x₀ A 0 β j =
          killedStep d l (segBlocked d l T ω j.val) x₀ A (segDur β ω.1 0 β j.val) := by
        unfold killedSegStep; rw [dite_eq_right hj]
      rw [hseg]
      exact (hemp_lim x y).congr fun S => by
        dsimp only [blockMat, empMat]; rw [dite_eq_right hj]
  intro x y
  have hall := tendsto_matrix_list_prod hblock_lim x y
  have hcont : killedProp d l β T ω x₀ A 0 β =
      ((List.finRange (n + 1)).reverse.map (killedSegStep d l β T ω x₀ A 0 β)).prod := by
    unfold killedProp; rw [ite_eq_left hsim]
  rw [hcont]
  refine hall.congr' ?_
  filter_upwards [hdiscKilled_eq_blocks] with S hS
  rw [hS]

/-- Asymptotic limit of the combinatorial stars-and-bars bound as `S → ∞`. -/
private lemma tendsto_choose_exit_bound {d : ℕ} {β : ℝ} (j : ℕ) :
    Tendsto (fun S : ℕ =>
      (2 * (d : ℝ)) ^ j * (Nat.choose (S + 1 + j - 1) j : ℝ) * (2 * β / ((S + 1 : ℕ) : ℝ)) ^ j)
      atTop (nhds ((4 * (d : ℝ) * β) ^ j / (Nat.factorial j : ℝ))) := by
  have hfac_pos : (0 : ℝ) < (Nat.factorial j : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
  have hrew (S : ℕ) :
      (2 * (d : ℝ)) ^ j * (Nat.choose (S + 1 + j - 1) j : ℝ) * (2 * β / ((S + 1 : ℕ) : ℝ)) ^ j =
      ((4 * (d : ℝ) * β) ^ j / (Nat.factorial j : ℝ)) *
        ∏ i : Fin j, (((S + j - i.val : ℕ) : ℝ) / ((S + 1 : ℕ) : ℝ)) := by
    have hch : (Nat.choose (S + j) j : ℝ) * (Nat.factorial j : ℝ) =
        ((Nat.descFactorial (S + j) j : ℕ) : ℝ) := by
      have := Nat.descFactorial_eq_factorial_mul_choose (S + j) j
      have hcast : ((Nat.descFactorial (S + j) j : ℕ) : ℝ) =
          (Nat.factorial j : ℝ) * (Nat.choose (S + j) j : ℝ) := by exact_mod_cast this
      linarith
    have hdesc : ((Nat.descFactorial (S + j) j : ℕ) : ℝ) =
        ∏ i : Fin j, ((S + j - i.val : ℕ) : ℝ) := by
      have hnat : Nat.descFactorial (S + j) j = ∏ i ∈ Finset.range j, (S + j - i) :=
        Nat.descFactorial_eq_prod_range (S + j) j
      rw [hnat, Nat.cast_prod, ← Fin.prod_univ_eq_prod_range]
    have hsub : S + 1 + j - 1 = S + j := by omega
    rw [hsub, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← hdesc, ← hch, div_pow, show (4 * (d : ℝ) * β) ^ j = (2 * (d : ℝ)) ^ j * (2 * β) ^ j by
        rw [← mul_pow]; ring_nf]
    have hSpos : ((S + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero S)
    field_simp [hfac_pos.ne', hSpos]
  simp_rw [hrew]
  have hprod_one :
      Tendsto (fun S : ℕ => ∏ i : Fin j, (((S + j - i.val : ℕ) : ℝ) / ((S + 1 : ℕ) : ℝ)))
        atTop (nhds 1) := by
    have hfac (i : Fin j) :
        Tendsto (fun S : ℕ => ((S + j - i.val : ℕ) : ℝ) / ((S + 1 : ℕ) : ℝ)) atTop (nhds 1) := by
      have hcast (S : ℕ) : ((S + j - i.val : ℕ) : ℝ) / ((S + 1 : ℕ) : ℝ) =
          1 + ((j - i.val : ℕ) - (1 : ℝ)) / ((S + 1 : ℕ) : ℝ) := by
        have hle : i.val ≤ j := i.isLt.le
        have hSpos : ((S + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero S)
        have hnat : S + j - i.val = S + (j - i.val) := by omega
        rw [hnat, Nat.cast_add]; field_simp [hSpos]; push_cast; ring
      simp_rw [hcast]
      have h1 : Tendsto (fun S : ℕ => ((S + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
      have h0 : Tendsto (fun S : ℕ => ((j - i.val : ℕ) - (1 : ℝ)) / ((S + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
        simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp h1).const_mul ((j - i.val : ℕ) - (1 : ℝ))
      simpa using tendsto_const_nhds.add h0
    have hprod_fin : ∀ (A : Finset (Fin j)),
        Tendsto (fun S : ℕ => ∏ i ∈ A, (((S + j - i.val : ℕ) : ℝ) / ((S + 1 : ℕ) : ℝ)))
          atTop (nhds 1) := by
      intro A
      induction A using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp only [Finset.prod_insert ha]
        simpa using (hfac a).mul ih
    exact hprod_fin Finset.univ
  simpa using hprod_one.const_mul ((4 * (d : ℝ) * β) ^ j / (Nat.factorial j : ℝ))

/-- Main exponential exit-mass bound for BOTH forward `[0, u]` and backward `[u, β]` killed propagators. -/
theorem integral_exitMass_le (d : ℕ) (hd : 3 ≤ d) :
    ∃ (C_exit c_exit : ℝ), 1 ≤ C_exit ∧ 0 < c_exit ∧
      ∀ {l : ℕ} {β q : ℝ}, 1 ≤ β → 0 ≤ q → q ≤ 1 →
      ∀ (T : Finset (X d l)) (x₀ : X d l) {A : ℝ}, C_exit * β ≤ A →
      ∀ {u : ℝ}, 0 ≤ u → u ≤ β →
        (∫ ω, (∑ y : X d l, (contProp d l β T ω 0 u y x₀ - killedProp d l β T ω x₀ A 0 u y x₀))
          ∂(jointMeasure d l β q)) ≤ Real.exp (-c_exit * β) ∧
        (∫ ω, (∑ y : X d l, (contProp d l β T ω u β x₀ y - killedProp d l β T ω x₀ A u β x₀ y))
          ∂(jointMeasure d l β q)) ≤ Real.exp (-c_exit * β) := by
  obtain ⟨⟨C_exit, c_exit, hC_exit, hc_exit, hfact⟩, _⟩ :=
    Conjectures.EdgePublic.TothKilledPropagation d hd
  refine ⟨C_exit, c_exit, hC_exit, hc_exit, ?_⟩
  intro l β q hβ hq0 hq1 T x₀ A hA u hu0 huβ
  have hd1 : 1 ≤ d := by omega
  have hβpos : 0 < β := by linarith
  have hA0 : 0 ≤ A := by nlinarith
  set μ := jointMeasure d l β q
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_jointMeasure hβpos.le hq0 hq1
  have hsim_ae : ∀ᵐ ω ∂μ, ω.1.2.1 ∈ simplex ω.1.1 β :=
    Measure.quasiMeasurePreserving_fst.ae (simplex_ae_pois hβpos.le)
  set j := Nat.floor A + 1
  have hj_ge : C_exit * β ≤ (j : ℝ) := by
    have hlt : A < (j : ℝ) := by exact_mod_cast Nat.lt_floor_add_one A
    linarith
  have hexp_bd : (4 * (d : ℝ) * β) ^ j / (Nat.factorial j : ℝ) ≤ Real.exp (-c_exit * β) :=
    hfact β hβ j hj_ge
  -- First prove the `[0, β]` integral bounds for both forward (column sum) and backward (row sum)
  have hfull (isFwd : Bool) :
      (∫ ω, (1 - ∑ y : X d l, if isFwd then killedProp d l β T ω x₀ A 0 β y x₀
                               else killedProp d l β T ω x₀ A 0 β x₀ y) ∂μ) ≤
        Real.exp (-c_exit * β) := by
    let gS (S : ℕ) : (Fin (netSwitches d l (S + 1)) → Bool) → ℝ := fun ωsw =>
      1 - ∑ y : X d l, if isFwd then discKilledKernel d l (S + 1) β T ωsw x₀ A y x₀
                        else discKilledKernel d l (S + 1) β T ωsw x₀ A x₀ y
    let fS (S : ℕ) : TimedConf (E d l) × (X d l → Bool) → ℝ := fun ω =>
      gS S (sliceSwitchMap hd1 (β / ((S + 1 : ℕ) : ℝ)) ω)
    let fLim : TimedConf (E d l) × (X d l → Bool) → ℝ := fun ω =>
      1 - ∑ y : X d l, if isFwd then killedProp d l β T ω x₀ A 0 β y x₀
                        else killedProp d l β T ω x₀ A 0 β x₀ y
    have hfS_meas (S : ℕ) : Measurable (fS S) := by
      change Measurable ((gS S) ∘ (sliceSwitchMap hd1 (β / ((S + 1 : ℕ) : ℝ))))
      exact (measurable_of_finite (gS S)).comp (measurable_sliceSwitchMap hd1 _)
    have hfS_bound (S : ℕ) (ω : TimedConf (E d l) × (X d l → Bool)) : ‖fS S ω‖ ≤ 1 := by
      -- Since `discKilledKernel = ∑ ω₂, edgeMass ω₂ • coupledKilledProd`, sum over y is in [0, 1]
      set ωsw := sliceSwitchMap hd1 (β / ((S + 1 : ℕ) : ℝ)) ω
      have hdisc := sum_edgeMass_coupledKilledProd_eq d l (S + 1) β T ωsw x₀ A
      have hsum_y : (∑ y : X d l, if isFwd then discKilledKernel d l (S + 1) β T ωsw x₀ A y x₀
                                  else discKilledKernel d l (S + 1) β T ωsw x₀ A x₀ y) =
          ∑ ω₂ : Fin ((S + 1) * (d * V d l)) → Bool, edgeMass d l (S + 1) β ω₂ *
            (∑ y : X d l, if isFwd then coupledKilledProd d l (S + 1) T ωsw ω₂ x₀ A y x₀
                          else coupledKilledProd d l (S + 1) T ωsw ω₂ x₀ A x₀ y) := by
        rw [← hdisc]
        cases isFwd
        · simp only [Bool.false_eq_true, ↓reduceIte, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ω₂ _ => by rw [Finset.mul_sum]
        · simp only [↓reduceIte, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ω₂ _ => by rw [Finset.mul_sum]
      have h0 : 0 ≤ ∑ y : X d l, if isFwd then discKilledKernel d l (S + 1) β T ωsw x₀ A y x₀
                                 else discKilledKernel d l (S + 1) β T ωsw x₀ A x₀ y := by
        rw [hsum_y]
        refine Finset.sum_nonneg fun ω₂ _ => mul_nonneg (edgeMass_nonneg hβpos.le ω₂) ?_
        have hcb := sum_coupledKilledProd_bounds T ωsw ω₂ x₀ hA0
        cases isFwd
        · simpa using hcb.2.1
        · simpa using hcb.1.1
      have h1 : (∑ y : X d l, if isFwd then discKilledKernel d l (S + 1) β T ωsw x₀ A y x₀
                              else discKilledKernel d l (S + 1) β T ωsw x₀ A x₀ y) ≤ 1 := by
        rw [hsum_y, ← sum_edgeMass_eq_one d l (S + 1) β]
        refine Finset.sum_le_sum fun ω₂ _ => ?_
        have hcb := sum_coupledKilledProd_bounds T ωsw ω₂ x₀ hA0
        have hle1 : (∑ y : X d l, if isFwd then coupledKilledProd d l (S + 1) T ωsw ω₂ x₀ A y x₀
                                  else coupledKilledProd d l (S + 1) T ωsw ω₂ x₀ A x₀ y) ≤ 1 := by
          cases isFwd
          · simpa using hcb.2.2
          · simpa using hcb.1.2
        exact mul_le_of_le_one_right (edgeMass_nonneg hβpos.le ω₂) hle1
      rw [Real.norm_eq_abs, abs_le]
      change -1 ≤ 1 - _ ∧ 1 - _ ≤ 1
      constructor <;> linarith
    have hfS_tendsto : ∀ᵐ ω ∂μ, Tendsto (fun S => fS S ω) atTop (nhds (fLim ω)) := by
      filter_upwards [hsim_ae] with ω hsim
      have hlim := tendsto_discKilledKernel_killedProp hd1 hβpos T hsim x₀ A
      have hsum_lim : ∀ (U : Finset (X d l)),
          Tendsto (fun S => ∑ y ∈ U,
            if isFwd then discKilledKernel d l (S + 1) β T (sliceSwitchMap hd1 (β / ((S + 1 : ℕ) : ℝ)) ω) x₀ A y x₀
            else discKilledKernel d l (S + 1) β T (sliceSwitchMap hd1 (β / ((S + 1 : ℕ) : ℝ)) ω) x₀ A x₀ y)
            atTop (nhds (∑ y ∈ U,
              if isFwd then killedProp d l β T ω x₀ A 0 β y x₀
              else killedProp d l β T ω x₀ A 0 β x₀ y)) := by
        intro U
        induction U using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          refine Tendsto.add ?_ ih
          cases isFwd
          · simpa using hlim x₀ a
          · simpa using hlim a x₀
      exact tendsto_const_nhds.sub (hsum_lim Finset.univ)
    have hint_tendsto : Tendsto (fun S => ∫ ω, fS S ω ∂μ) atTop (nhds (∫ ω, fLim ω ∂μ)) :=
      tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
        (fun S => (hfS_meas S).aestronglyMeasurable) (integrable_const 1)
        (fun S => Eventually.of_forall (hfS_bound S)) hfS_tendsto
    have hint_le (S : ℕ) :
        (∫ ω, fS S ω ∂μ) ≤
          (2 * (d : ℝ)) ^ j * (Nat.choose (S + 1 + j - 1) j : ℝ) * (2 * β / ((S + 1 : ℕ) : ℝ)) ^ j := by
      have heq := integral_sliceSwitchMap_jointMeasure hd1 hβpos hq0 hq1 (gS S)
      rw [show (∫ ω, fS S ω ∂μ) = ∫ ω, gS S (sliceSwitchMap hd1 (β / ((S + 1 : ℕ) : ℝ)) ω) ∂μ from rfl, heq]
      have hbd := sum_swMass_discExit_le hd1 (Nat.succ_pos S) hβpos hq0 hq1 T x₀ hA0
      cases isFwd
      · simpa only [gS, Bool.false_eq_true, ↓reduceIte] using hbd.2
      · simpa only [gS, ↓reduceIte] using hbd.1
    exact (le_of_tendsto_of_tendsto hint_tendsto (tendsto_choose_exit_bound j)
      (Eventually.of_forall hint_le)).trans hexp_bd
  -- Pointwise domination of `[0, u]` forward and `[u, β]` backward by `[0, β]`
  have hmeas_int (t₁ t₂ : ℝ) (isFwd : Bool) :
      Integrable (fun ω => ∑ y : X d l,
        if isFwd then contProp d l β T ω t₁ t₂ y x₀ - killedProp d l β T ω x₀ A t₁ t₂ y x₀
        else contProp d l β T ω t₁ t₂ x₀ y - killedProp d l β T ω x₀ A t₁ t₂ x₀ y) μ := by
    have hm : Measurable (fun ω => ∑ y : X d l,
        if isFwd then contProp d l β T ω t₁ t₂ y x₀ - killedProp d l β T ω x₀ A t₁ t₂ y x₀
        else contProp d l β T ω t₁ t₂ x₀ y - killedProp d l β T ω x₀ A t₁ t₂ x₀ y) := by
      refine Finset.measurable_sum Finset.univ fun y _ => ?_
      cases isFwd
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact (measurable_contProp_entry β T t₁ t₂ x₀ y).sub
          (measurable_killedProp_entry β T x₀ A t₁ t₂ x₀ y)
      · simp only [↓reduceIte]
        exact (measurable_contProp_entry β T t₁ t₂ y x₀).sub
          (measurable_killedProp_entry β T x₀ A t₁ t₂ y x₀)
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun ω => ?_)
    have hb := killedProp_bounds d l β T ω x₀ A t₁ t₂
    have hds := isDoublyStoch_contProp β T ω t₁ t₂
    have hnn : 0 ≤ ∑ y : X d l,
        if isFwd then contProp d l β T ω t₁ t₂ y x₀ - killedProp d l β T ω x₀ A t₁ t₂ y x₀
        else contProp d l β T ω t₁ t₂ x₀ y - killedProp d l β T ω x₀ A t₁ t₂ x₀ y := by
      refine Finset.sum_nonneg fun y _ => ?_
      cases isFwd
      · simp only [Bool.false_eq_true, ↓reduceIte]; linarith [hb.2 x₀ y]
      · simp only [↓reduceIte]; linarith [hb.2 y x₀]
    have hle1 : (∑ y : X d l,
        if isFwd then contProp d l β T ω t₁ t₂ y x₀ - killedProp d l β T ω x₀ A t₁ t₂ y x₀
        else contProp d l β T ω t₁ t₂ x₀ y - killedProp d l β T ω x₀ A t₁ t₂ x₀ y) ≤ 1 := by
      cases isFwd
      · simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_sub_distrib, hds.2.1 x₀]
        have : 0 ≤ ∑ y : X d l, killedProp d l β T ω x₀ A t₁ t₂ x₀ y :=
          Finset.sum_nonneg fun y _ => hb.1 x₀ y
        linarith
      · simp only [↓reduceIte, Finset.sum_sub_distrib, hds.2.2 x₀]
        have : 0 ≤ ∑ y : X d l, killedProp d l β T ω x₀ A t₁ t₂ y x₀ :=
          Finset.sum_nonneg fun y _ => hb.1 y x₀
        linarith
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]; exact hle1
  have hfull_int (isFwd : Bool) :
      Integrable (fun ω => 1 - ∑ y : X d l, if isFwd then killedProp d l β T ω x₀ A 0 β y x₀
                                            else killedProp d l β T ω x₀ A 0 β x₀ y) μ := by
    have heq : (fun ω => 1 - ∑ y : X d l, if isFwd then killedProp d l β T ω x₀ A 0 β y x₀
                                          else killedProp d l β T ω x₀ A 0 β x₀ y) =
        fun ω => ∑ y : X d l,
          if isFwd then contProp d l β T ω 0 β y x₀ - killedProp d l β T ω x₀ A 0 β y x₀
          else contProp d l β T ω 0 β x₀ y - killedProp d l β T ω x₀ A 0 β x₀ y := by
      funext ω
      have hds := isDoublyStoch_contProp β T ω 0 β
      cases isFwd
      · simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_sub_distrib, hds.2.1 x₀]
      · simp only [↓reduceIte, Finset.sum_sub_distrib, hds.2.2 x₀]
    rw [heq]; exact hmeas_int 0 β isFwd
  constructor
  · -- Forward `[0, u]` ≤ `[0, β]`
    refine (integral_mono (by simpa using hmeas_int 0 u true) (hfull_int true) fun ω => ?_).trans (hfull true)
    have hds := isDoublyStoch_contProp β T ω 0 u
    simp only [Finset.sum_sub_distrib, hds.2.2 x₀, ↓reduceIte]
    have hmul := killedProp_mul hβpos T ω x₀ A le_rfl hu0 huβ le_rfl
    have hle : (∑ z : X d l, killedProp d l β T ω x₀ A 0 β z x₀) ≤
        ∑ y : X d l, killedProp d l β T ω x₀ A 0 u y x₀ := by
      rw [← hmul]
      simp only [Matrix.mul_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left ((killedProp_bounds d l β T ω x₀ A 0 u).1 y x₀)
        (killedProp_sum_col_le_one d l β T ω x₀ A u β y)
    linarith
  · -- Backward `[u, β]` ≤ `[0, β]`
    refine (integral_mono (by simpa using hmeas_int u β false) (hfull_int false) fun ω => ?_).trans (hfull false)
    have hds := isDoublyStoch_contProp β T ω u β
    simp only [Finset.sum_sub_distrib, hds.2.1 x₀, Bool.false_eq_true, ↓reduceIte]
    have hmul := killedProp_mul hβpos T ω x₀ A le_rfl hu0 huβ le_rfl
    have hle : (∑ z : X d l, killedProp d l β T ω x₀ A 0 β x₀ z) ≤
        ∑ y : X d l, killedProp d l β T ω x₀ A u β x₀ y := by
      rw [← hmul]
      simp only [Matrix.mul_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right ((killedProp_bounds d l β T ω x₀ A u β).1 x₀ y)
        (killedProp_sum_row_le_one d l β T ω x₀ A 0 u y)
    linarith

end LimitAndExitBound

end TothDust
