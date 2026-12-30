import Mathlib
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CyclicFourierFejer
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.Rank1Det
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.DiscreteExposureBase
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SparsityBootstrap
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BoxVarianceQ5
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.PoissonInsertion
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CycleWindowPrep
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CycleWindowQ14
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.NearestArcPrep

namespace Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.NearestArcTail

open Finset
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CyclicFourierFejer
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.Rank1Det
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.DiscreteExposureBase
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SparsityBootstrap
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BoxVarianceQ5
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.PoissonInsertion
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CycleWindowPrep
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CycleWindowQ14

open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.NearestArcPrep

section SliceExplorationAndQ28

/-- Chronological position of `v₀` at the start of the `c`-th chronological slice of period `p`. -/
noncomputable def sliceWalk {d l N : ℕ} (ω : SwitchCfg d l N) (v₀ : X d l) (p c : ℕ) : X d l :=
  partialSlicePerm d l N ω c ((permOf d l N ω : X d l → X d l)^[p] v₀)

open Classical in
/-- Number of `(p, c, j_e)` triples (`p < j`, `c < N`) where switch `(Fin.rev c, j_e)` is active
and touches `sliceWalk ω v₀ p c`. -/
noncomputable def activeSliceTouched (d l N : ℕ) (ω : SwitchCfg d l N) (v₀ : X d l) (j : ℕ) : ℕ :=
  ((univ : Finset (Fin j × Fin N × Fin (K_edge d l))).filter (fun t =>
    ω (Fin.rev t.2.1) t.2.2 = true ∧
    edgeTouch d l (edgeEnum d l t.2.2) (sliceWalk ω v₀ t.1.val t.2.1.val))).card

lemma sliceWalk_transCfg_of_noDoubleHit {d l N : ℕ} (z : X d l) {ω : SwitchCfg d l N}
    (hnd : noDoubleHit d l N ω) (v₀ : X d l) (p c : ℕ) :
    sliceWalk (transCfg z ω) (v₀ + z) p c = sliceWalk ω v₀ p c + z := by
  unfold sliceWalk
  have hiter : ∀ k : ℕ, (permOf d l N (transCfg z ω) : X d l → X d l)^[k] (v₀ + z) =
      (permOf d l N ω : X d l → X d l)^[k] v₀ + z := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        permOf_transCfg_of_noDoubleHit z hnd]
      simp [Equiv.Perm.mul_apply, Equiv.coe_addRight]
  rw [hiter p, partialSlicePerm_transCfg_of_noDoubleHit z hnd c]
  simp [Equiv.Perm.mul_apply, Equiv.coe_addRight]

lemma activeSliceTouched_transCfg_of_noDoubleHit {d l N : ℕ} (z : X d l) {ω : SwitchCfg d l N}
    (hnd : noDoubleHit d l N ω) (v₀ : X d l) (j : ℕ) :
    activeSliceTouched d l N (transCfg z ω) (v₀ + z) j = activeSliceTouched d l N ω v₀ j := by
  classical
  unfold activeSliceTouched
  let eIdx : Fin (K_edge d l) ≃ Fin (K_edge d l) :=
    { toFun := fun je => (edgeEnum d l).symm (transEdge (-z) (edgeEnum d l je))
      invFun := fun je => (edgeEnum d l).symm (transEdge z (edgeEnum d l je))
      left_inv := fun je => by
        dsimp only; rw [Equiv.apply_symm_apply]
        have : transEdge z (transEdge (-z) (edgeEnum d l je)) = edgeEnum d l je := by
          unfold transEdge; ext <;> simp
        rw [this, Equiv.symm_apply_apply]
      right_inv := fun je => by
        dsimp only; rw [Equiv.apply_symm_apply]
        have : transEdge (-z) (transEdge z (edgeEnum d l je)) = edgeEnum d l je := by
          unfold transEdge; ext <;> simp
        rw [this, Equiv.symm_apply_apply] }
  let eTrip : (Fin j × Fin N × Fin (K_edge d l)) ≃ (Fin j × Fin N × Fin (K_edge d l)) :=
    Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) eIdx)
  refine Finset.card_bij (fun t _ => eTrip t) ?_ (fun _ _ _ _ h => eTrip.injective h) ?_
  · intro t ht
    rcases (mem_filter.mp ht).2 with ⟨hact, htouch⟩
    refine mem_filter.mpr ⟨mem_univ _, hact, ?_⟩
    rw [sliceWalk_transCfg_of_noDoubleHit z hnd] at htouch
    have h1 := (transEdge_edgeTouch (-z) (edgeEnum d l t.2.2) (sliceWalk ω v₀ t.1.val t.2.1.val + z)).mpr htouch
    have h2 : sliceWalk ω v₀ t.1.val t.2.1.val + z + -z = sliceWalk ω v₀ t.1.val t.2.1.val := by simp
    rw [h2] at h1
    simpa [eTrip, eIdx] using h1
  · intro t ht
    rcases (mem_filter.mp ht).2 with ⟨hact, htouch⟩
    refine ⟨eTrip.symm t, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, eTrip.apply_symm_apply t⟩
    · have h1 : transCfg z ω (Fin.rev t.2.1) (eIdx.symm t.2.2) = ω (Fin.rev t.2.1) t.2.2 := by
        unfold transCfg; simp only [eIdx, Equiv.coe_fn_symm_mk, Equiv.apply_symm_apply]
        have : transEdge (-z) (transEdge z (edgeEnum d l t.2.2)) = edgeEnum d l t.2.2 := by
          unfold transEdge; ext <;> simp
        rw [this, Equiv.symm_apply_apply]
      simpa [eTrip] using h1.trans hact
    · rw [sliceWalk_transCfg_of_noDoubleHit z hnd]
      have h1 := (transEdge_edgeTouch z (edgeEnum d l t.2.2) (sliceWalk ω v₀ t.1.val t.2.1.val)).mpr htouch
      simpa [eTrip, eIdx] using h1

/-- Adaptive slice-by-slice query rule on `Fin N × Fin (K_edge d l)` over `j * N` chronological slices. -/
private noncomputable def scanSlicesAux {d l N : ℕ} (hN : 0 < N)
    (S : Finset (Fin N × Fin (K_edge d l))) (b : Fin N × Fin (K_edge d l) → Bool) :
    ℕ → ℕ → X d l → Option (Fin N × Fin (K_edge d l))
  | 0, _, _ => none
  | rem + 1, stepIdx, v =>
    let s : Fin N := Fin.rev ⟨stepIdx % N, Nat.mod_lt _ hN⟩
    let touchList : List (Fin (K_edge d l)) :=
      (List.finRange (K_edge d l)).filter (fun je => decide (edgeTouch d l (edgeEnum d l je) v))
    match touchList.find? (fun je => decide ((s, je) ∉ S)) with
    | some je => some (s, je)
    | none =>
      let vNext : X d l :=
        match touchList.find? (fun je => b (s, je)) with
        | some je => step d l (edgeEnum d l je) v
        | none => v
      scanSlicesAux hN S b rem (stepIdx + 1) vNext

private noncomputable def scanSlices {d l N : ℕ} (hN : 0 < N) (j : ℕ) (v₀ : X d l)
    (S : Finset (Fin N × Fin (K_edge d l))) (b : Fin N × Fin (K_edge d l) → Bool) :
    Option (Fin N × Fin (K_edge d l)) :=
  scanSlicesAux hN S b (j * N) 0 v₀

private lemma scanSlicesAux_fresh {d l N : ℕ} (hN : 0 < N)
    (S : Finset (Fin N × Fin (K_edge d l))) (b : Fin N × Fin (K_edge d l) → Bool) :
    ∀ (rem stepIdx : ℕ) (v : X d l) (m : Fin N × Fin (K_edge d l)),
      scanSlicesAux hN S b rem stepIdx v = some m → m ∉ S
  | 0, _, _, _, h => by simp [scanSlicesAux] at h
  | rem + 1, stepIdx, v, m, h => by
    unfold scanSlicesAux at h; dsimp only at h
    cases hf : ((List.finRange (K_edge d l)).filter (fun je => decide (edgeTouch d l (edgeEnum d l je) v))).find?
        (fun je => decide ((Fin.rev ⟨stepIdx % N, Nat.mod_lt _ hN⟩, je) ∉ S)) with
    | some je =>
      rw [hf] at h; simp only [Option.some.injEq] at h; subst h
      have hpred := List.find?_some hf
      simpa using hpred
    | none =>
      rw [hf] at h
      exact scanSlicesAux_fresh hN S b rem (stepIdx + 1) _ m h

private lemma scanSlicesAux_meas {d l N : ℕ} (hN : 0 < N)
    (S : Finset (Fin N × Fin (K_edge d l))) (b₁ b₂ : Fin N × Fin (K_edge d l) → Bool)
    (heq : ∀ x ∈ S, b₁ x = b₂ x) :
    ∀ (rem stepIdx : ℕ) (v : X d l),
      scanSlicesAux hN S b₁ rem stepIdx v = scanSlicesAux hN S b₂ rem stepIdx v
  | 0, _, _ => rfl
  | rem + 1, stepIdx, v => by
    unfold scanSlicesAux; dsimp only
    let s : Fin N := Fin.rev ⟨stepIdx % N, Nat.mod_lt _ hN⟩
    let tl := (List.finRange (K_edge d l)).filter (fun je => decide (edgeTouch d l (edgeEnum d l je) v))
    cases hf : tl.find? (fun je => decide ((s, je) ∉ S)) with
    | some je => rfl
    | none =>
      have hallS : ∀ je ∈ tl, (s, je) ∈ S := by
        intro je hje
        have h1 := List.find?_eq_none.mp hf je hje
        simpa using h1
      have hfind_eq : tl.find? (fun je => b₁ (s, je)) = tl.find? (fun je => b₂ (s, je)) := by
        have hgen : ∀ L : List (Fin (K_edge d l)), (∀ je ∈ L, (s, je) ∈ S) →
            L.find? (fun je => b₁ (s, je)) = L.find? (fun je => b₂ (s, je)) := by
          intro L; induction L with
          | nil => intro _; rfl
          | cons a rest ih =>
            intro hL
            have ha : b₁ (s, a) = b₂ (s, a) := heq (s, a) (hL a List.mem_cons_self)
            simp only [List.find?_cons, ha]
            cases b₂ (s, a)
            · exact ih (fun je hje => hL je (List.mem_cons_of_mem a hje))
            · rfl
        exact hgen tl hallS
      rw [hfind_eq]
      exact scanSlicesAux_meas hN S b₁ b₂ heq rem (stepIdx + 1) _

/-- All `(s, je)` pairs touched by `sliceWalk ω v₀` during the first `j` periods. -/
private noncomputable def touchedPairs {d l N : ℕ} (ω : SwitchCfg d l N) (v₀ : X d l) (j : ℕ) :
    Finset (Fin N × Fin (K_edge d l)) :=
  (univ : Finset (Fin j × Fin N)).biUnion (fun pc =>
    (univ.filter (fun je : Fin (K_edge d l) =>
      edgeTouch d l (edgeEnum d l je) (sliceWalk ω v₀ pc.1.val pc.2.val))).image
      (fun je => (Fin.rev pc.2, je)))

private lemma card_touchedPairs_le {d l N : ℕ} (ω : SwitchCfg d l N) (v₀ : X d l) (j : ℕ) :
    (touchedPairs ω v₀ j).card ≤ 2 * d * j * N := by
  unfold touchedPairs
  calc _ ≤ ∑ pc : Fin j × Fin N,
        ((univ.filter (fun je : Fin (K_edge d l) =>
          edgeTouch d l (edgeEnum d l je) (sliceWalk ω v₀ pc.1.val pc.2.val))).image
          (fun je => (Fin.rev pc.2, je))).card := card_biUnion_le
    _ ≤ ∑ _pc : Fin j × Fin N, (2 * d) := by
        apply sum_le_sum; intro pc _
        exact card_image_le.trans (card_edges_touching d l _)
    _ = (j * N) * (2 * d) := by simp [Fintype.card_prod]
    _ = 2 * d * j * N := by ring

private lemma scanSlicesAux_spec_of_noDoubleHit {d l N : ℕ} (hN : 0 < N)
    {ω : SwitchCfg d l N} (hnd : noDoubleHit d l N ω) (j : ℕ) (v₀ : X d l)
    (S : Finset (Fin N × Fin (K_edge d l))) :
    ∀ (rem stepIdx : ℕ), rem + stepIdx = j * N →
      (∀ m, scanSlicesAux hN S (Function.uncurry ω) rem stepIdx
          (sliceWalk ω v₀ (stepIdx / N) (stepIdx % N)) = some m → m ∈ touchedPairs ω v₀ j) ∧
      (scanSlicesAux hN S (Function.uncurry ω) rem stepIdx
          (sliceWalk ω v₀ (stepIdx / N) (stepIdx % N)) = none →
        ∀ k, stepIdx ≤ k → k < j * N →
          ∀ je : Fin (K_edge d l),
            edgeTouch d l (edgeEnum d l je) (sliceWalk ω v₀ (k / N) (k % N)) →
            (Fin.rev ⟨k % N, Nat.mod_lt _ hN⟩, je) ∈ S) := by
  intro rem
  induction rem with
  | zero =>
    intro stepIdx hsum
    exact ⟨fun m h => by simp [scanSlicesAux] at h, fun _ k hk1 hk2 => by omega⟩
  | succ rem ih =>
    intro stepIdx hsum
    have hlt_jN : stepIdx < j * N := by omega
    have hp_lt : stepIdx / N < j := (Nat.div_lt_iff_lt_mul hN).mpr hlt_jN
    set c : Fin N := ⟨stepIdx % N, Nat.mod_lt _ hN⟩
    set s : Fin N := Fin.rev c
    set v := sliceWalk ω v₀ (stepIdx / N) c.val
    let tl := (List.finRange (K_edge d l)).filter (fun je => decide (edgeTouch d l (edgeEnum d l je) v))
    have hnext_v : slicePerm d l N ω s v = sliceWalk ω v₀ ((stepIdx + 1) / N) ((stepIdx + 1) % N) := by
      have hc_val : c.val = stepIdx % N := rfl
      have hc_lt : c.val < N := c.isLt
      have hsc_eq : s = ⟨N - 1 - c.val, by omega⟩ := by ext; simp [s, Fin.rev]; omega
      have hstep := partialSlicePerm_succ ω c.isLt
      rw [← hsc_eq] at hstep
      by_cases hlast : stepIdx % N + 1 < N
      · have hd1 : (stepIdx + 1) / N = stepIdx / N := by
          have := Nat.div_add_mod stepIdx N
          have h1 : stepIdx + 1 = N * (stepIdx / N) + (stepIdx % N + 1) := by omega
          rw [h1, Nat.mul_add_div hN, Nat.div_eq_of_lt hlast, add_zero]
        have hm1 : (stepIdx + 1) % N = c.val + 1 := by
          have := Nat.div_add_mod stepIdx N
          have h1 : stepIdx + 1 = N * (stepIdx / N) + (stepIdx % N + 1) := by omega
          rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlast]
        rw [hd1, hm1]; dsimp only [v]; unfold sliceWalk
        rw [hstep, Equiv.Perm.mul_apply]
      · have hceq : c.val + 1 = N := by omega
        have hd1 : (stepIdx + 1) / N = stepIdx / N + 1 := by
          have := Nat.div_add_mod stepIdx N
          have h1 : stepIdx + 1 = N * (stepIdx / N + 1) := by
            rw [Nat.mul_succ]; omega
          rw [h1, Nat.mul_div_right _ hN]
        have hm1 : (stepIdx + 1) % N = 0 := by
          have := Nat.div_add_mod stepIdx N
          have h1 : stepIdx + 1 = N * (stepIdx / N + 1) := by
            rw [Nat.mul_succ]; omega
          rw [h1, Nat.mul_mod_right]
        rw [hd1, hm1]; dsimp only [v]; unfold sliceWalk
        rw [partialSlicePerm_zero, Equiv.Perm.one_apply, Function.iterate_succ_apply']
        have hfull : slicePerm d l N ω s * partialSlicePerm d l N ω c.val = permOf d l N ω := by
          rw [← hstep, hceq, partialSlicePerm_full]
        rw [← Equiv.Perm.mul_apply (slicePerm d l N ω s) (partialSlicePerm d l N ω c.val), hfull]
    have hmatch_next : (match tl.find? (fun je => Function.uncurry ω (s, je)) with
        | some je => step d l (edgeEnum d l je) v
        | none => v) = slicePerm d l N ω s v := by
      change (match tl.find? (fun je => ω s je) with
        | some je => step d l (edgeEnum d l je) v
        | none => v) = slicePerm d l N ω s v
      rw [slicePerm_apply_of_noDoubleHit hnd s v]
      cases hfa : tl.find? (fun je => ω s je) with
      | some je =>
        dsimp only
        have hmem := List.mem_of_find?_eq_some hfa
        have hact : ω s je = true := by simpa using List.find?_some hfa
        have htouch : edgeTouch d l (edgeEnum d l je) v := by
          have := (List.mem_filter.mp hmem).2; simpa using this
        have hex : ∃ j' : Fin (K_edge d l), ω s j' = true ∧ edgeTouch d l (edgeEnum d l j') v :=
          ⟨je, hact, htouch⟩
        rw [dif_pos hex]
        have hc := Classical.choose_spec hex
        have heq : Classical.choose hex = je := by
          by_contra hne; exact hnd s _ _ hne hc.1 hact v ⟨hc.2, htouch⟩
        rw [heq]
      | none =>
        dsimp only
        have hno : ¬ ∃ j' : Fin (K_edge d l), ω s j' = true ∧ edgeTouch d l (edgeEnum d l j') v := by
          rintro ⟨j', hact, htouch⟩
          have hmem : j' ∈ tl := List.mem_filter.mpr ⟨List.mem_finRange j', by simpa using htouch⟩
          have h1 := List.find?_eq_none.mp hfa j' hmem
          simp [hact] at h1
        rw [dif_neg hno]
    cases hf : tl.find? (fun je => decide ((s, je) ∉ S)) with
    | some je =>
      have hmem := List.mem_of_find?_eq_some hf
      have htouch : edgeTouch d l (edgeEnum d l je) v := by
        have := (List.mem_filter.mp hmem).2; simpa using this
      constructor
      · intro m hm
        unfold scanSlicesAux at hm; dsimp only at hm
        change (match tl.find? (fun je => decide ((s, je) ∉ S)) with | some je => some (s, je) | none => _) = some m at hm
        rw [hf] at hm; dsimp only at hm; simp only [Option.some.injEq] at hm; subst hm
        unfold touchedPairs
        refine mem_biUnion.mpr ⟨(⟨stepIdx / N, hp_lt⟩, c), mem_univ _, ?_⟩
        exact mem_image.mpr ⟨je, mem_filter.mpr ⟨mem_univ _, htouch⟩, rfl⟩
      · intro hnone
        unfold scanSlicesAux at hnone; dsimp only at hnone
        change (match tl.find? (fun je => decide ((s, je) ∉ S)) with | some je => some (s, je) | none => _) = none at hnone
        rw [hf] at hnone; dsimp only at hnone; cases hnone
    | none =>
      have hallS : ∀ je : Fin (K_edge d l), edgeTouch d l (edgeEnum d l je) v → (s, je) ∈ S := by
        intro je htouch
        have hmem : je ∈ tl := List.mem_filter.mpr ⟨List.mem_finRange je, by simpa using htouch⟩
        have h1 := List.find?_eq_none.mp hf je hmem
        simpa using h1
      have hstep_eq : scanSlicesAux hN S (Function.uncurry ω) (rem + 1) stepIdx v =
          scanSlicesAux hN S (Function.uncurry ω) rem (stepIdx + 1)
            (sliceWalk ω v₀ ((stepIdx + 1) / N) ((stepIdx + 1) % N)) := by
        conv_lhs => unfold scanSlicesAux; dsimp only
        change (match tl.find? (fun je => decide ((s, je) ∉ S)) with
          | some je => some (s, je)
          | none => scanSlicesAux hN S (Function.uncurry ω) rem (stepIdx + 1)
              (match tl.find? (fun je => Function.uncurry ω (s, je)) with
               | some je => step d l (edgeEnum d l je) v
               | none => v)) = _
        rw [hf]; dsimp only; rw [hmatch_next, hnext_v]
      have hih := ih (stepIdx + 1) (by omega)
      change (∀ m, scanSlicesAux hN S (Function.uncurry ω) (rem + 1) stepIdx v = some m → _) ∧
        (scanSlicesAux hN S (Function.uncurry ω) (rem + 1) stepIdx v = none → _)
      rw [hstep_eq]
      refine ⟨hih.1, fun hnone k hk1 hk2 je htouch => ?_⟩
      by_cases hkeq : k = stepIdx
      · subst hkeq; exact hallS je htouch
      · exact hih.2 hnone k (by omega) hk2 je htouch

/-- On `noDoubleHit` with `len (permOf ω) v₀ = j`, `activeSliceTouched ≤ 2 * adaptCount`. -/
private lemma activeSliceTouched_le_two_adaptCount {d l N j : ℕ} (hN : 0 < N)
    {ω : SwitchCfg d l N} (hnd : noDoubleHit d l N ω) {v₀ : X d l}
    (hlen : len d l (permOf d l N ω) v₀ = j) :
    activeSliceTouched d l N ω v₀ j ≤
      2 * adaptCount (scanSlices hN j v₀) (Function.uncurry ω) (2 * d * j * N) ∅ := by
  classical
  set B := 2 * d * j * N
  set b := Function.uncurry ω
  have hfresh : ∀ S b' m, scanSlices hN j v₀ S b' = some m → m ∉ S :=
    fun S b' m h => scanSlicesAux_fresh hN S b' (j * N) 0 v₀ m h
  have hsw0 : sliceWalk ω v₀ (0 / N) (0 % N) = v₀ := by
    simp [sliceWalk, partialSlicePerm_zero]
  set Sfin := adaptSet (scanSlices hN j v₀) b B ∅
  have hSfin_sub : Sfin ⊆ touchedPairs ω v₀ j :=
    adaptSet_subset_of_invariant (scanSlices hN j v₀) b (touchedPairs ω v₀ j)
      (fun S m h => (scanSlicesAux_spec_of_noDoubleHit hN hnd j v₀ S (j * N) 0 (by omega)).1 m
        (by rw [hsw0]; exact h))
      B ∅ (empty_subset _)
  have hT_sub_Sfin : touchedPairs ω v₀ j ⊆ Sfin := by
    rcases adaptSet_card_or_none (scanSlices hN j v₀) hfresh b B ∅ with hnone | hcard
    · intro x hx
      rcases mem_biUnion.mp hx with ⟨pc, _, hx2⟩
      rcases mem_image.mp hx2 with ⟨je, hje, rfl⟩
      have htouch := (mem_filter.mp hje).2
      have hdiv : (pc.1.val * N + pc.2.val) / N = pc.1.val := by
        rw [mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt pc.2.isLt, add_zero]
      have hmod : (pc.1.val * N + pc.2.val) % N = pc.2.val := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt pc.2.isLt]
      have hk := (scanSlicesAux_spec_of_noDoubleHit hN hnd j v₀ Sfin (j * N) 0 (by omega)).2
        (by rw [hsw0]; exact hnone)
        (pc.1.val * N + pc.2.val) (Nat.zero_le _)
        (by nlinarith [pc.1.isLt, pc.2.isLt]) je (by rw [hdiv, hmod]; exact htouch)
      have hfin : (⟨(pc.1.val * N + pc.2.val) % N, Nat.mod_lt _ hN⟩ : Fin N) = pc.2 := Fin.ext hmod
      rwa [hfin] at hk
    · have hcard_eq : Sfin.card = (touchedPairs ω v₀ j).card := by
        have hle1 : Sfin.card ≤ (touchedPairs ω v₀ j).card := card_le_card hSfin_sub
        have hle2 : (touchedPairs ω v₀ j).card ≤ B := card_touchedPairs_le ω v₀ j
        simp only [card_empty, zero_add] at hcard
        exact le_antisymm hle1 (hcard ▸ hle2)
      exact (eq_of_subset_of_card_le hSfin_sub hcard_eq.ge).symm.subset
  have hcount_eq : adaptCount (scanSlices hN j v₀) b B ∅ =
      (Sfin.filter (fun m => b m = true)).card := by
    rw [adaptCount_eq_card_active _ hfresh b B ∅, sdiff_empty]
  rw [hcount_eq]
  -- Map each active touched triple `(p, c, je)` to `(Fin.rev c, je) ∈ Sfin.filter (b · = true)`:
  -- Fiber over each `(s, je)` has size `≤ 2` because `p ↦ sliceWalk ω v₀ p c` is injective on `Fin j`!
  let Aset := (univ : Finset (Fin j × Fin N × Fin (K_edge d l))).filter (fun t =>
    ω (Fin.rev t.2.1) t.2.2 = true ∧
    edgeTouch d l (edgeEnum d l t.2.2) (sliceWalk ω v₀ t.1.val t.2.1.val))
  let Fset := Sfin.filter (fun m => b m = true)
  have hmaps : ∀ t ∈ Aset, (Fin.rev t.2.1, t.2.2) ∈ Fset := fun t ht => by
    rcases (mem_filter.mp ht).2 with ⟨hact, htouch⟩
    refine mem_filter.mpr ⟨hT_sub_Sfin ?_, hact⟩
    unfold touchedPairs
    exact mem_biUnion.mpr ⟨(t.1, t.2.1), mem_univ _,
      mem_image.mpr ⟨t.2.2, mem_filter.mpr ⟨mem_univ _, htouch⟩, rfl⟩⟩
  have hfib_le : ∀ m ∈ Fset, (Aset.filter (fun t => (Fin.rev t.2.1, t.2.2) = m)).card ≤ 2 := by
    rintro ⟨m1, m2⟩ _
    let c₀ : Fin N := Fin.rev m1
    let ep := edgePair d l (edgeEnum d l m2)
    have hsub : (Aset.filter (fun t => (Fin.rev t.2.1, t.2.2) = (m1, m2))).image
        (fun t => sliceWalk ω v₀ t.1.val t.2.1.val) ⊆ {ep.1, ep.2} := by
      intro x hx
      rcases mem_image.mp hx with ⟨t, ht, rfl⟩
      have htA := (mem_filter.mp ht).1
      have htm := (mem_filter.mp ht).2
      have hje : t.2.2 = m2 := by injection htm
      have htouch := (mem_filter.mp htA).2.2
      rw [hje] at htouch
      rcases htouch with h1 | h2
      · simp [ep, h1]
      · simp [ep, h2]
    have hinj : Set.InjOn (fun t : Fin j × Fin N × Fin (K_edge d l) => sliceWalk ω v₀ t.1.val t.2.1.val)
        (Aset.filter (fun t => (Fin.rev t.2.1, t.2.2) = (m1, m2)) : Set _) := by
      intro t₁ ht₁ t₂ ht₂ hval
      dsimp only at hval
      have hm1 := (mem_filter.mp (Finset.mem_coe.mp ht₁)).2
      have hm2 := (mem_filter.mp (Finset.mem_coe.mp ht₂)).2
      have hc1 : t₁.2.1 = c₀ := by
        have h1 : Fin.rev t₁.2.1 = m1 := by injection hm1
        exact Fin.rev_injective (by simpa [c₀] using h1)
      have hc2 : t₂.2.1 = c₀ := by
        have h2 : Fin.rev t₂.2.1 = m1 := by injection hm2
        exact Fin.rev_injective (by simpa [c₀] using h2)
      have hj1 : t₁.2.2 = m2 := by injection hm1
      have hj2 : t₂.2.2 = m2 := by injection hm2
      rw [hc1, hc2] at hval
      unfold sliceWalk at hval
      have hiter_eq : (permOf d l N ω : X d l → X d l)^[t₁.1.val] v₀ =
          (permOf d l N ω : X d l → X d l)^[t₂.1.val] v₀ :=
        (partialSlicePerm d l N ω c₀.val).injective hval
      have hp_eq : t₁.1 = t₂.1 := by
        ext
        by_contra hne
        obtain ⟨_, _, _, hmin⟩ := len_spec d l (permOf d l N ω) v₀
        rw [hlen] at hmin
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hsub_eq : (permOf d l N ω : X d l → X d l)^[t₂.1.val - t₁.1.val] v₀ = v₀ := by
            have hd' : t₂.1.val = t₁.1.val + (t₂.1.val - t₁.1.val) := by omega
            rw [hd', Function.iterate_add_apply] at hiter_eq
            exact ((permOf d l N ω).injective.iterate t₁.1.val hiter_eq).symm
          exact hmin (t₂.1.val - t₁.1.val) (by omega) (by omega) hsub_eq
        · have hsub_eq : (permOf d l N ω : X d l → X d l)^[t₁.1.val - t₂.1.val] v₀ = v₀ := by
            have hd' : t₁.1.val = t₂.1.val + (t₁.1.val - t₂.1.val) := by omega
            rw [hd', Function.iterate_add_apply] at hiter_eq
            exact (permOf d l N ω).injective.iterate t₂.1.val hiter_eq
          exact hmin (t₁.1.val - t₂.1.val) (by omega) (by omega) hsub_eq
      exact Prod.ext hp_eq (Prod.ext (hc1.trans hc2.symm) (hj1.trans hj2.symm))
    calc (Aset.filter (fun t => (Fin.rev t.2.1, t.2.2) = (m1, m2))).card
        = ((Aset.filter (fun t => (Fin.rev t.2.1, t.2.2) = (m1, m2))).image
            (fun t => sliceWalk ω v₀ t.1.val t.2.1.val)).card := (card_image_of_injOn hinj).symm
      _ ≤ ({ep.1, ep.2} : Finset (X d l)).card := card_le_card hsub
      _ ≤ 2 := card_le_two
  calc Aset.card
      = ∑ m ∈ Fset, (Aset.filter (fun t => (Fin.rev t.2.1, t.2.2) = m)).card := by
        rw [card_eq_sum_card_fiberwise hmaps]
    _ ≤ ∑ _m ∈ Fset, 2 := sum_le_sum hfib_le
    _ = 2 * Fset.card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- Left-multiplication swap-hit identity: if `hasFirstHit σ' x y n m` (`1 ≤ n`, `x ≠ y`),
then `len (Equiv.swap x y * σ') x ∈ [n, m]`. -/
private lemma len_swap_mul_of_hasFirstHit {d l n m : ℕ} (σ' : Equiv.Perm (X d l))
    {x y : X d l} (hxy : x ≠ y) (hn : 1 ≤ n) (h : hasFirstHit d l σ' x y n m) :
    n ≤ len d l (Equiv.swap x y * σ') x ∧ len d l (Equiv.swap x y * σ') x ≤ m := by
  rcases h with ⟨k, hnk, hkm, hk_eq, hk_min⟩
  set τ := Equiv.swap x y * σ'
  have hiter_lt : ∀ t : ℕ, t < k → (τ : X d l → X d l)^[t] x = (σ' : X d l → X d l)^[t] x := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t' ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
      have h1 : (σ' : X d l → X d l)^[t' + 1] x = σ' ((σ' : X d l → X d l)^[t'] x) :=
        Function.iterate_succ_apply' _ _ _
      have hney : σ' ((σ' : X d l → X d l)^[t'] x) ≠ y := by
        rw [← h1]; exact hk_min (t' + 1) (by omega) ht
      have hnex : σ' ((σ' : X d l → X d l)^[t'] x) ≠ x := by
        rw [← h1]; intro hfx
        have hsub : (σ' : X d l → X d l)^[k - (t' + 1)] x = y := by
          have hd' : k = (k - (t' + 1)) + (t' + 1) := by omega
          rw [hd', Function.iterate_add_apply, hfx] at hk_eq; exact hk_eq
        exact hk_min (k - (t' + 1)) (by omega) (by omega) hsub
      exact Equiv.swap_apply_of_ne_of_ne hnex hney
  have hhit_k : (τ : X d l → X d l)^[k] x = x := by
    have hk1 : k = (k - 1) + 1 := by omega
    rw [hk1, Function.iterate_succ_apply', hiter_lt (k - 1) (by omega)]
    have h1 : σ' ((σ' : X d l → X d l)^[k - 1] x) = y := by
      rw [← Function.iterate_succ_apply' (σ' : X d l → X d l) (k - 1) x, show (k - 1).succ = k by omega]; exact hk_eq
    simp [τ, h1]
  have hlen_eq : len d l τ x = k := by
    obtain ⟨hpos, _, hit, hmin⟩ := len_spec d l τ x
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := hiter_lt (len d l τ x) hlt
      rw [hit] at h1
      have hsub : (σ' : X d l → X d l)^[k - len d l τ x] x = y := by
        have hd' : k = (k - len d l τ x) + len d l τ x := by omega
        rw [hd', Function.iterate_add_apply, h1.symm] at hk_eq; exact hk_eq
      exact hk_min (k - len d l τ x) (by omega) (by omega) hsub
    · exact hmin k (by omega) hgt hhit_k
  omega

/-- Cycle length is invariant under conjugation by any permutation `ρ`. -/
lemma len_conj (d l : ℕ) (σ ρ : Equiv.Perm (X d l)) (x : X d l) :
    len d l (ρ * σ * ρ⁻¹) (ρ x) = len d l σ x := by
  have hiter : ∀ k : ℕ, ((ρ * σ * ρ⁻¹ : Equiv.Perm (X d l)) : X d l → X d l)^[k] (ρ x) =
      ρ ((σ : X d l → X d l)^[k] x) := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      simp [Equiv.Perm.mul_apply]
  obtain ⟨hp1, _, hhit1, hmin1⟩ := len_spec d l (ρ * σ * ρ⁻¹) (ρ x)
  obtain ⟨hp2, _, hhit2, hmin2⟩ := len_spec d l σ x
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hmin2 _ hp1 hlt (ρ.injective (by rw [← hiter]; exact hhit1))
  · exact hmin1 _ hp2 hgt (by rw [hiter, hhit2])

/-- Cycle length is constant along orbits of `σ`. -/
lemma len_iterate_eq (d l : ℕ) (σ : Equiv.Perm (X d l)) (x : X d l) (k : ℕ) :
    len d l σ ((σ : X d l → X d l)^[k] x) = len d l σ x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih]
    have h1 := len_conj d l σ σ ((σ : X d l → X d l)^[k] x)
    rwa [mul_inv_cancel_right] at h1

open Classical in
/-- Discrete Q27 pointwise double-counting inequality on `noDoubleHit` for a fixed direction `dir`. -/
private lemma discrete_Q27_pointwise {d l N n m : ℕ} (hN : 0 < N) (hn : 1 ≤ n)
    (dir : Fin d) {ω : SwitchCfg d l N} (hnd : noDoubleHit d l N ω) :
    let eIdx (x : X d l) : Fin (K_edge d l) := (edgeEnum d l).symm (x, dir)
    (∑ s : Fin N, ∑ x : X d l,
      if ω s (eIdx x) = true ∧
        hasFirstHit d l (permOf d l N (clearSwitch (shiftSlices d l N hN s.val ω) ⟨0, hN⟩ (eIdx x)))
          x (x + eVecT d (l + 3) dir) n m
      then (1 : ℝ) else 0) ≤
    ∑ u : X d l,
      if n ≤ len d l (permOf d l N ω) u ∧ len d l (permOf d l N ω) u ≤ m then
        (activeSliceTouched d l N ω u (len d l (permOf d l N ω) u) : ℝ) / (len d l (permOf d l N ω) u : ℝ)
      else 0 := by
  classical
  intro eIdx
  set σ := permOf d l N ω
  -- Define the good `(s, x)` set on the LHS:
  let G : Finset (Fin N × X d l) := univ.filter (fun sx =>
    ω sx.1 (eIdx sx.2) = true ∧
    hasFirstHit d l (permOf d l N (clearSwitch (shiftSlices d l N hN sx.1.val ω) ⟨0, hN⟩ (eIdx sx.2)))
      sx.2 (sx.2 + eVecT d (l + 3) dir) n m)
  have hLHS : (∑ s : Fin N, ∑ x : X d l,
        if ω s (eIdx x) = true ∧
          hasFirstHit d l (permOf d l N (clearSwitch (shiftSlices d l N hN s.val ω) ⟨0, hN⟩ (eIdx x)))
            x (x + eVecT d (l + 3) dir) n m
        then (1 : ℝ) else 0) = (G.card : ℝ) := by
    rw [← Fintype.sum_prod_type', ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  -- For each `(s, x) ∈ G`, anchor `v(s, x) := (partialSlicePerm ω (N - s.val))⁻¹ x`:
  -- Every `u ∈ cycleFinset σ v` has `len σ u = len σ v ∈ [n, m]` and counts `(s, eIdx x)` in `activeSliceTouched`!
  let anchor (sx : Fin N × X d l) : X d l := (partialSlicePerm d l N ω (N - sx.1.val))⁻¹ sx.2
  have hanchor_spec : ∀ sx ∈ G,
      let v := anchor sx
      let k := len d l σ v
      (n ≤ k ∧ k ≤ m) ∧
      ∀ p : Fin k,
        let u := (σ : X d l → X d l)^[p.val] v
        len d l σ u = k ∧
        (let q : Fin k := ⟨(k - p.val) % k, Nat.mod_lt _ (len_spec d l σ v).1⟩
         let c : Fin N := Fin.rev sx.1
         ω (Fin.rev c) (eIdx sx.2) = true ∧
         edgeTouch d l (edgeEnum d l (eIdx sx.2)) (sliceWalk ω u q.val c.val)) := by
    intro sx hsx
    rcases (mem_filter.mp hsx).2 with ⟨hact, hfh⟩
    set ω_s := shiftSlices d l N hN sx.1.val ω
    have hnd_s : noDoubleHit d l N ω_s := noDoubleHit_shiftSlices hN sx.1.val hnd
    have hact_s : ω_s ⟨0, hN⟩ (eIdx sx.2) = true := by
      unfold ω_s shiftSlices; simp [Nat.mod_eq_of_lt sx.1.isLt, hact]
    have hpeel := permOf_peel_zero_of_noDoubleHit hN hnd_s hact_s
    have hstep_eq : step d l (edgeEnum d l (eIdx sx.2)) = Equiv.swap sx.2 (sx.2 + eVecT d (l + 3) dir) := by
      simp only [eIdx, Equiv.apply_symm_apply, step, edgePair]; rfl
    rw [hstep_eq] at hpeel
    have hne_xy : sx.2 ≠ sx.2 + eVecT d (l + 3) dir := by
      intro h
      have hne := edgePair_ne d l (sx.2, dir)
      have hp2 : (edgePair d l (sx.2, dir)).2 = sx.2 + eVecT d (l + 3) dir := by
        funext a; simp [edgePair, eVecT]
      exact hne (by rw [hp2]; exact h)
    have hlen_s := len_swap_mul_of_hasFirstHit _ hne_xy hn hfh
    rw [← hpeel] at hlen_s
    have hconj : permOf d l N ω_s =
        partialSlicePerm d l N ω (N - sx.1.val) * σ * (partialSlicePerm d l N ω (N - sx.1.val))⁻¹ := by
      have hsub : N - (N - sx.1.val) = sx.1.val := by omega
      have hc := permOf_shiftSlices_eq_conj d l N hN (N - sx.1.val) (Nat.sub_le N _) ω
      rwa [hsub] at hc
    have hlen_v : len d l σ (anchor sx) = len d l (permOf d l N ω_s) sx.2 := by
      have h1 := len_conj d l σ (partialSlicePerm d l N ω (N - sx.1.val)) (anchor sx)
      have h2 : partialSlicePerm d l N ω (N - sx.1.val) (anchor sx) = sx.2 := by
        simp [anchor]
      rw [h2, ← hconj] at h1
      exact h1.symm
    refine ⟨by omega, fun p => ?_⟩
    dsimp only
    have hkpos : 0 < len d l σ (anchor sx) := (len_spec d l σ (anchor sx)).1
    have hlen_u : len d l σ ((σ : X d l → X d l)^[p.val] (anchor sx)) = len d l σ (anchor sx) :=
      len_iterate_eq d l σ (anchor sx) p.val
    refine ⟨hlen_u, ?_⟩
    have hrev : Fin.rev (Fin.rev sx.1) = sx.1 := Fin.rev_rev sx.1
    refine ⟨by rwa [hrev], ?_⟩
    -- Evaluate `sliceWalk ω u q (Fin.rev sx.1)`:
    have hqp : (σ : X d l → X d l)^[((len d l σ (anchor sx) - p.val) % len d l σ (anchor sx))]
        ((σ : X d l → X d l)^[p.val] (anchor sx)) = anchor sx := by
      rw [← Function.iterate_add_apply]
      by_cases hp0 : p.val = 0
      · simp [hp0]
      · have hlt := p.isLt
        have hmod : (len d l σ (anchor sx) - p.val) % len d l σ (anchor sx) = len d l σ (anchor sx) - p.val :=
          Nat.mod_eq_of_lt (by omega)
        rw [hmod, show len d l σ (anchor sx) - p.val + p.val = len d l σ (anchor sx) by omega]
        exact (len_spec d l σ (anchor sx)).2.2.1
    unfold sliceWalk
    change edgeTouch d l (edgeEnum d l (eIdx sx.2))
      (partialSlicePerm d l N ω (Fin.rev sx.1).val
        ((σ : X d l → X d l)^[((len d l σ (anchor sx) - p.val) % len d l σ (anchor sx))]
          ((σ : X d l → X d l)^[p.val] (anchor sx))))
    rw [hqp]
    have hsucc : partialSlicePerm d l N ω (N - sx.1.val) =
        slicePerm d l N ω sx.1 * partialSlicePerm d l N ω (Fin.rev sx.1).val := by
      have h1 : (Fin.rev sx.1).val < N := (Fin.rev sx.1).isLt
      have h2 : (Fin.rev sx.1).val + 1 = N - sx.1.val := by simp [Fin.rev]; omega
      have h3 : N - 1 - (Fin.rev sx.1).val = sx.1.val := by simp [Fin.rev]; omega
      have hfin : (⟨N - 1 - (Fin.rev sx.1).val, by omega⟩ : Fin N) = sx.1 := Fin.ext h3
      have hs := partialSlicePerm_succ ω h1
      rw [h2, hfin] at hs
      exact hs
    have hsw : slicePerm d l N ω sx.1 (partialSlicePerm d l N ω (Fin.rev sx.1).val (anchor sx)) = sx.2 := by
      rw [← Equiv.Perm.mul_apply, ← hsucc]; simp [anchor]
    -- On `noDoubleHit`, `slicePerm ω sx.1` swaps `sx.2` and `sx.2 + eVecT dir`, so preimage of `sx.2` is `sx.2 + eVecT dir`!
    have hsw_y : slicePerm d l N ω sx.1 (sx.2 + eVecT d (l + 3) dir) = sx.2 := by
      rw [slicePerm_apply_of_noDoubleHit hnd sx.1 (sx.2 + eVecT d (l + 3) dir)]
      have hty : edgeTouch d l (edgeEnum d l (eIdx sx.2)) (sx.2 + eVecT d (l + 3) dir) := by
        right; simp only [eIdx, Equiv.apply_symm_apply, edgePair]; funext a; simp [eVecT]
      have hex : ∃ j : Fin (K_edge d l), ω sx.1 j = true ∧
          edgeTouch d l (edgeEnum d l j) (sx.2 + eVecT d (l + 3) dir) := ⟨eIdx sx.2, hact, hty⟩
      rw [dif_pos hex]
      have hc := Classical.choose_spec hex
      have heq : Classical.choose hex = eIdx sx.2 := by
        by_contra hne; exact hnd sx.1 _ _ hne hc.1 hact _ ⟨hc.2, hty⟩
      rw [heq, hstep_eq, Equiv.swap_apply_right]
    have hpos_eq : partialSlicePerm d l N ω (Fin.rev sx.1).val (anchor sx) = sx.2 + eVecT d (l + 3) dir :=
      (slicePerm d l N ω sx.1).injective (hsw.trans hsw_y.symm)
    rw [hpos_eq]
    right; simp only [eIdx, Equiv.apply_symm_apply, edgePair]; funext a; simp [eVecT]
  -- Double count over `(sx, u)` where `sx ∈ G` and `u` is in `anchor sx`'s cycle:
  rw [hLHS]
  have hG_eq : (G.card : ℝ) = ∑ sx ∈ G,
      ∑ u ∈ univ.filter (fun u : X d l => ∃ p : Fin (len d l σ (anchor sx)), (σ : X d l → X d l)^[p.val] (anchor sx) = u),
        (1 : ℝ) / (len d l σ u : ℝ) := by
    conv_lhs => rw [← mul_one (G.card : ℝ), ← nsmul_eq_mul, ← sum_const]
    apply sum_congr rfl; intro sx hsx
    set v := anchor sx
    set k := len d l σ v
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (len_spec d l σ v).1
    have hfilt_eq : univ.filter (fun u : X d l => ∃ p : Fin k, (σ : X d l → X d l)^[p.val] v = u) =
        (univ : Finset (Fin k)).image (fun p : Fin k => (σ : X d l → X d l)^[p.val] v) := by
      ext u; simp
    have hinj : Set.InjOn (fun p : Fin k => (σ : X d l → X d l)^[p.val] v) ((univ : Finset (Fin k)) : Set (Fin k)) := by
      intro p₁ _ p₂ _ hpeq
      dsimp only at hpeq
      ext; by_contra hne
      obtain ⟨_, _, _, hmin⟩ := len_spec d l σ v
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : (σ : X d l → X d l)^[p₂.val - p₁.val] v = v := by
          have hd' : p₂.val = p₁.val + (p₂.val - p₁.val) := by omega
          rw [hd', Function.iterate_add_apply] at hpeq
          exact (σ.injective.iterate p₁.val hpeq).symm
        exact hmin (p₂.val - p₁.val) (by omega) (by omega) h1
      · have h1 : (σ : X d l → X d l)^[p₁.val - p₂.val] v = v := by
          have hd' : p₁.val = p₂.val + (p₁.val - p₂.val) := by omega
          rw [hd', Function.iterate_add_apply] at hpeq
          exact σ.injective.iterate p₂.val hpeq
        exact hmin (p₁.val - p₂.val) (by omega) (by omega) h1
    rw [hfilt_eq, sum_image hinj]
    have hterm : ∀ p ∈ (univ : Finset (Fin k)), (1 : ℝ) / (len d l σ ((σ : X d l → X d l)^[p.val] v) : ℝ) = 1 / (k : ℝ) := by
      intro p _; rw [len_iterate_eq]
    rw [sum_congr rfl hterm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div_cancel hkpos.ne']
  rw [hG_eq]
  -- Swap sums `sx ∈ G` and `u : X d l`:
  have hswap : (∑ sx ∈ G, ∑ u ∈ univ.filter (fun u : X d l =>
        ∃ p : Fin (len d l σ (anchor sx)), (σ : X d l → X d l)^[p.val] (anchor sx) = u),
          (1 : ℝ) / (len d l σ u : ℝ)) =
      ∑ u : X d l, ∑ sx ∈ G.filter (fun sx =>
        ∃ p : Fin (len d l σ (anchor sx)), (σ : X d l → X d l)^[p.val] (anchor sx) = u),
          (1 : ℝ) / (len d l σ u : ℝ) := by
    simp_rw [sum_filter]
    rw [sum_comm]
  rw [hswap]
  apply sum_le_sum; intro u _
  set Gu := G.filter (fun sx => ∃ p : Fin (len d l σ (anchor sx)), (σ : X d l → X d l)^[p.val] (anchor sx) = u)
  by_cases hGu : Gu.Nonempty
  · rcases hGu with ⟨sx₀, hsx₀⟩
    have hsx₀G : sx₀ ∈ G := (mem_filter.mp hsx₀).1
    rcases (mem_filter.mp hsx₀).2 with ⟨p₀, hp₀⟩
    have hsp := hanchor_spec sx₀ hsx₀G
    have hlen_u : len d l σ u = len d l σ (anchor sx₀) := by rw [← hp₀]; exact (hsp.2 p₀).1
    have hnm_u : n ≤ len d l σ u ∧ len d l σ u ≤ m := by rw [hlen_u]; exact hsp.1
    rw [if_pos hnm_u, sum_const, nsmul_eq_mul, mul_one_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    -- Inject `Gu` into the active touched triples of `u`:
    suffices hcard_le : Gu.card ≤ activeSliceTouched d l N ω u (len d l σ u) by exact_mod_cast hcard_le
    unfold activeSliceTouched
    let φ : Fin N × X d l → Fin (len d l σ u) × Fin N × Fin (K_edge d l) := fun sx =>
      if h : sx ∈ Gu then
        let hp := (mem_filter.mp h).2
        let p := Classical.choose hp
        let k := len d l σ (anchor sx)
        let hku : k = len d l σ u := by
          have hp_eq := Classical.choose_spec hp
          rw [← hp_eq]; exact (len_iterate_eq d l σ (anchor sx) p.val).symm
        (⟨(k - p.val) % k, by rw [← hku]; exact Nat.mod_lt _ (len_spec d l σ (anchor sx)).1⟩,
          Fin.rev sx.1, eIdx sx.2)
      else (⟨0, (len_spec d l σ u).1⟩, Fin.rev sx.1, eIdx sx.2)
    have hmaps : ∀ sx ∈ Gu, φ sx ∈ (univ : Finset (Fin (len d l σ u) × Fin N × Fin (K_edge d l))).filter (fun t =>
        ω (Fin.rev t.2.1) t.2.2 = true ∧
        edgeTouch d l (edgeEnum d l t.2.2) (sliceWalk ω u t.1.val t.2.1.val)) := by
      intro sx hsx
      have hsxG : sx ∈ G := (mem_filter.mp hsx).1
      have hp := (mem_filter.mp hsx).2
      have hp_eq := Classical.choose_spec hp
      have hsp' := (hanchor_spec sx hsxG).2 (Classical.choose hp)
      rw [hp_eq] at hsp'
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      simpa [φ, hsx] using hsp'.2
    have hinj : Set.InjOn φ (Gu : Set _) := by
      intro sx₁ hsx₁ sx₂ hsx₂ hφ
      have h1 : sx₁ ∈ Gu := Finset.mem_coe.mp hsx₁
      have h2 : sx₂ ∈ Gu := Finset.mem_coe.mp hsx₂
      simp only [φ, h1, h2, ↓reduceDIte] at hφ
      have hs_eq : sx₁.1 = sx₂.1 := Fin.rev_injective (congrArg (fun t => t.2.1) hφ)
      have he_eq : eIdx sx₁.2 = eIdx sx₂.2 := congrArg (fun t => t.2.2) hφ
      have hx_eq : sx₁.2 = sx₂.2 := by
        have := (edgeEnum d l).symm.injective he_eq
        exact congrArg Prod.fst this
      exact Prod.ext hs_eq hx_eq
    calc Gu.card = (Gu.image φ).card := (card_image_of_injOn hinj).symm
      _ ≤ _ := card_le_card (image_subset_iff.mpr hmaps)
  · rw [not_nonempty_iff_eq_empty.mp hGu, sum_empty]
    split_ifs <;> positivity

open Classical in
/-- Exact independence of a single switch `(0, j₀)` from any property invariant under `clearSwitch`. -/
private lemma bernWeight_indep_switch {d l N : ℕ} (hN1 : 1 ≤ N) (j₀ : Fin (K_edge d l)) (p : ℝ)
    (P : SwitchCfg d l N → Prop) (hP : ∀ ω, P (clearSwitch ω ⟨0, hN1⟩ j₀) ↔ P ω) :
    (∑ ω : SwitchCfg d l N, if ω ⟨0, hN1⟩ j₀ = true ∧ P ω then bernWeight d l N p ω else 0) =
      p * ∑ ω : SwitchCfg d l N, if P ω then bernWeight d l N p ω else 0 := by
  let flip0 : SwitchCfg d l N ≃ SwitchCfg d l N :=
    { toFun := fun ω u j => if u = ⟨0, hN1⟩ ∧ j = j₀ then !ω u j else ω u j
      invFun := fun ω u j => if u = ⟨0, hN1⟩ ∧ j = j₀ then !ω u j else ω u j
      left_inv := fun ω => by funext u j; dsimp only; split_ifs <;> simp
      right_inv := fun ω => by funext u j; dsimp only; split_ifs <;> simp }
  have hflip_wt : ∀ ω : SwitchCfg d l N, ω ⟨0, hN1⟩ j₀ = true →
      p * bernWeight d l N p (flip0 ω) = (1 - p) * bernWeight d l N p ω := by
    intro ω hω1
    unfold bernWeight
    have hslice_eq : ∀ u : Fin N, u ≠ ⟨0, hN1⟩ →
        (∏ j : Fin (K_edge d l), if flip0 ω u j then p else 1 - p) =
        ∏ j : Fin (K_edge d l), if ω u j then p else 1 - p := fun u hu =>
      prod_congr rfl fun j _ => by simp [flip0, hu]
    have h0_eq : p * (∏ j : Fin (K_edge d l), if flip0 ω ⟨0, hN1⟩ j then p else 1 - p) =
        (1 - p) * (∏ j : Fin (K_edge d l), if ω ⟨0, hN1⟩ j then p else 1 - p) := by
      rw [← mul_prod_erase univ _ (mem_univ j₀), ← mul_prod_erase univ _ (mem_univ j₀)]
      have hrest : (∏ j ∈ univ.erase j₀, if flip0 ω ⟨0, hN1⟩ j then p else 1 - p) =
          ∏ j ∈ univ.erase j₀, if ω ⟨0, hN1⟩ j then p else 1 - p :=
        prod_congr rfl fun j hj => by
          have hne : j ≠ j₀ := (mem_erase.mp hj).1
          have hfl : flip0 ω ⟨0, hN1⟩ j = ω ⟨0, hN1⟩ j := by
            simp only [flip0, Equiv.coe_fn_mk]; rw [if_neg (fun h => hne h.2)]
          rw [hfl]
      have hfl0 : flip0 ω ⟨0, hN1⟩ j₀ = false := by
        simp only [flip0, Equiv.coe_fn_mk, and_self, ↓reduceIte, hω1]; rfl
      rw [hrest, hfl0, hω1]; simp only [Bool.false_eq_true, ↓reduceIte]; ring
    rw [← mul_prod_erase (s := (univ : Finset (Fin N))) _ (mem_univ (⟨0, hN1⟩ : Fin N)),
        ← mul_prod_erase (s := (univ : Finset (Fin N))) _ (mem_univ (⟨0, hN1⟩ : Fin N))]
    have hrestS : (∏ u ∈ univ.erase (⟨0, hN1⟩ : Fin N), ∏ j : Fin (K_edge d l), if flip0 ω u j then p else 1 - p) =
        ∏ u ∈ univ.erase (⟨0, hN1⟩ : Fin N), ∏ j : Fin (K_edge d l), if ω u j then p else 1 - p :=
      prod_congr rfl fun u hu => hslice_eq u (mem_erase.mp hu).1
    rw [hrestS, ← mul_assoc, h0_eq, mul_assoc]
  have hP_flip : ∀ ω, P (flip0 ω) ↔ P ω := fun ω => by
    have hc : clearSwitch (flip0 ω) ⟨0, hN1⟩ j₀ = clearSwitch ω ⟨0, hN1⟩ j₀ := by
      funext u j; unfold clearSwitch; simp only [flip0, Equiv.coe_fn_mk]; split_ifs <;> rfl
    rw [← hP (flip0 ω), hc, hP ω]
  set A := ∑ ω ∈ univ.filter (fun ω : SwitchCfg d l N => ω ⟨0, hN1⟩ j₀ = true),
      if P ω then bernWeight d l N p ω else 0
  set B := ∑ ω ∈ univ.filter (fun ω : SwitchCfg d l N => ω ⟨0, hN1⟩ j₀ = false),
      if P ω then bernWeight d l N p ω else 0
  have hrel : p * B = (1 - p) * A := by
    have hbij : B = ∑ ω ∈ univ.filter (fun ω : SwitchCfg d l N => ω ⟨0, hN1⟩ j₀ = true),
        if P (flip0 ω) then bernWeight d l N p (flip0 ω) else 0 := by
      refine Finset.sum_bij (fun ω _ => flip0 ω) ?_ (fun _ _ _ _ h => flip0.injective h) ?_
        (fun ω _ => by have hinv : flip0 (flip0 ω) = ω := flip0.left_inv ω; rw [hinv])
      · intro ω hω; simp only [mem_filter, mem_univ, true_and, flip0, ↓reduceIte] at hω ⊢; simp [hω]
      · intro ω hω; refine ⟨flip0 ω, ?_, flip0.apply_symm_apply ω⟩
        simp only [mem_filter, mem_univ, true_and, flip0, ↓reduceIte] at hω ⊢; simp [hω]
    rw [hbij, mul_sum, mul_sum]
    apply sum_congr rfl; intro ω hω
    have hω1 : ω ⟨0, hN1⟩ j₀ = true := (mem_filter.mp hω).2
    by_cases hPω : P ω
    · rw [if_pos ((hP_flip ω).mpr hPω), if_pos hPω, hflip_wt ω hω1]
    · rw [if_neg (fun h => hPω ((hP_flip ω).mp h)), if_neg hPω, mul_zero, mul_zero]
  have hLHS_eq : (∑ ω : SwitchCfg d l N, if ω ⟨0, hN1⟩ j₀ = true ∧ P ω then bernWeight d l N p ω else 0) = A := by
    dsimp only [A]; rw [sum_filter]; apply sum_congr rfl; intro ω _
    by_cases h1 : ω ⟨0, hN1⟩ j₀ = true <;> by_cases h2 : P ω <;> simp [h1, h2]
  have hRHS_eq : (∑ ω : SwitchCfg d l N, if P ω then bernWeight d l N p ω else 0) = A + B := by
    dsimp only [A, B]; rw [sum_filter, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl; intro ω _; cases ω ⟨0, hN1⟩ j₀ <;> simp
  rw [hLHS_eq, hRHS_eq]; linarith

open Classical in
/-- Lower bound on the `noDoubleHit`-restricted LHS of discrete Q27. -/
private lemma discrete_Q28_lhs_lb {d l N n m : ℕ} (hN1 : 1 ≤ N)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβN : β ≤ (N : ℝ)) (dir : Fin d) :
    let p := β / (N : ℝ)
    let eIdx (x : X d l) : Fin (K_edge d l) := (edgeEnum d l).symm (x, dir)
    (V d l : ℝ) * β *
      (discAvg d l N β (fun σ => if hasFirstHit d l σ 0 (eVecT d (l + 3) dir) n m then (1 : ℝ) else 0) -
        (4 * (d : ℝ) + 1) * p - 8 * (d : ℝ) ^ 2 * (V d l : ℝ) * β ^ 2 / (N : ℝ)) ≤
      ∑ ω : SwitchCfg d l N, if noDoubleHit d l N ω then
        bernWeight d l N p ω * (∑ s : Fin N, ∑ x : X d l,
          if ω s (eIdx x) = true ∧
            hasFirstHit d l (permOf d l N (clearSwitch (shiftSlices d l N hN1 s.val ω) ⟨0, hN1⟩ (eIdx x)))
              x (x + eVecT d (l + 3) dir) n m
          then (1 : ℝ) else 0) else 0 := by
  classical
  intro p eIdx
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hp0 : 0 ≤ p := div_nonneg hβ0 hNpos.le
  have hp1 : p ≤ 1 := (div_le_one hNpos).mpr hβN
  have hw_nn : ∀ ω, 0 ≤ bernWeight d l N p ω := fun ω => by
    unfold bernWeight
    exact prod_nonneg fun _ _ => prod_nonneg fun _ _ => by split_ifs <;> linarith
  have hnd_fail := prob_not_noDoubleHit_le (d := d) (l := l) hN1 hβ0 hβN
  -- Swap `∑ ω` with `∑ s, ∑ x`:
  have hcomm : (∑ ω : SwitchCfg d l N, if noDoubleHit d l N ω then
        bernWeight d l N p ω * (∑ s : Fin N, ∑ x : X d l,
          if ω s (eIdx x) = true ∧
            hasFirstHit d l (permOf d l N (clearSwitch (shiftSlices d l N hN1 s.val ω) ⟨0, hN1⟩ (eIdx x)))
              x (x + eVecT d (l + 3) dir) n m
          then (1 : ℝ) else 0) else 0) =
      ∑ s : Fin N, ∑ x : X d l, ∑ ω : SwitchCfg d l N,
        if noDoubleHit d l N ω ∧ ω s (eIdx x) = true ∧
          hasFirstHit d l (permOf d l N (clearSwitch (shiftSlices d l N hN1 s.val ω) ⟨0, hN1⟩ (eIdx x)))
            x (x + eVecT d (l + 3) dir) n m
        then bernWeight d l N p ω else 0 := by
    have h1 : ∀ ω : SwitchCfg d l N,
        (if noDoubleHit d l N ω then
          bernWeight d l N p ω * (∑ s : Fin N, ∑ x : X d l,
            if ω s (eIdx x) = true ∧
              hasFirstHit d l (permOf d l N (clearSwitch (shiftSlices d l N hN1 s.val ω) ⟨0, hN1⟩ (eIdx x)))
                x (x + eVecT d (l + 3) dir) n m
            then (1 : ℝ) else 0) else 0) =
        ∑ s : Fin N, ∑ x : X d l,
          if noDoubleHit d l N ω ∧ ω s (eIdx x) = true ∧
            hasFirstHit d l (permOf d l N (clearSwitch (shiftSlices d l N hN1 s.val ω) ⟨0, hN1⟩ (eIdx x)))
              x (x + eVecT d (l + 3) dir) n m
          then bernWeight d l N p ω else 0 := fun ω => by
      by_cases hnd : noDoubleHit d l N ω
      · rw [if_pos hnd, mul_sum]; apply sum_congr rfl; intro s _
        rw [mul_sum]; apply sum_congr rfl; intro x _
        by_cases hcond : ω s (eIdx x) = true ∧
            hasFirstHit d l (permOf d l N (clearSwitch (shiftSlices d l N hN1 s.val ω) ⟨0, hN1⟩ (eIdx x)))
              x (x + eVecT d (l + 3) dir) n m
        · rw [if_pos hcond, if_pos ⟨hnd, hcond⟩, mul_one]
        · rw [if_neg hcond, if_neg (fun h => hcond h.2), mul_zero]
      · rw [if_neg hnd]; symm; apply sum_eq_zero; intro s _; apply sum_eq_zero; intro x _
        rw [if_neg (fun h => hnd h.1)]
    simp_rw [h1]
    rw [sum_comm]; apply sum_congr rfl; intro s _; rw [sum_comm]
  rw [hcomm]
  have hper_sx : ∀ (s : Fin N) (x : X d l),
      p * (discAvg d l N β (fun σ => if hasFirstHit d l σ 0 (eVecT d (l + 3) dir) n m then (1 : ℝ) else 0) -
            (4 * (d : ℝ) + 1) * p - 8 * (d : ℝ) ^ 2 * (V d l : ℝ) * β ^ 2 / (N : ℝ)) ≤
      ∑ ω : SwitchCfg d l N,
        if noDoubleHit d l N ω ∧ ω s (eIdx x) = true ∧
          hasFirstHit d l (permOf d l N (clearSwitch (shiftSlices d l N hN1 s.val ω) ⟨0, hN1⟩ (eIdx x)))
            x (x + eVecT d (l + 3) dir) n m
        then bernWeight d l N p ω else 0 := by
    intro s x
    let sh : SwitchCfg d l N ≃ SwitchCfg d l N :=
      { toFun := shiftSlices d l N hN1 s.val
        invFun := shiftSlices d l N hN1 (N - s.val)
        left_inv := fun ω => by
          funext u j; unfold shiftSlices; congr 1; ext; dsimp only
          rw [Nat.mod_add_mod, add_assoc, show (N - s.val) + s.val = N by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt u.isLt]
        right_inv := fun ω => by
          funext u j; unfold shiftSlices; congr 1; ext; dsimp only
          rw [Nat.mod_add_mod, add_assoc, show s.val + (N - s.val) = N by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt u.isLt] }
    have hsh_eq : (∑ ω : SwitchCfg d l N,
          if noDoubleHit d l N ω ∧ ω s (eIdx x) = true ∧
            hasFirstHit d l (permOf d l N (clearSwitch (shiftSlices d l N hN1 s.val ω) ⟨0, hN1⟩ (eIdx x)))
              x (x + eVecT d (l + 3) dir) n m
          then bernWeight d l N p ω else 0) =
        ∑ ω : SwitchCfg d l N,
          if noDoubleHit d l N ω ∧ ω ⟨0, hN1⟩ (eIdx x) = true ∧
            hasFirstHit d l (permOf d l N (clearSwitch ω ⟨0, hN1⟩ (eIdx x)))
              x (x + eVecT d (l + 3) dir) n m
          then bernWeight d l N p ω else 0 := by
      conv_rhs => rw [← Equiv.sum_comp sh]
      apply sum_congr rfl; intro ω _
      have hbw : bernWeight d l N p (sh ω) = bernWeight d l N p ω :=
        bernWeight_shiftSlices d l N hN1 s.val p ω
      have hnd_iff : noDoubleHit d l N (sh ω) ↔ noDoubleHit d l N ω :=
        ⟨fun h => by
          have hinv : shiftSlices d l N hN1 (N - s.val) (sh ω) = ω := sh.left_inv ω
          exact hinv ▸ noDoubleHit_shiftSlices hN1 (N - s.val) h,
         fun h => noDoubleHit_shiftSlices hN1 s.val h⟩
      have h0 : sh ω ⟨0, hN1⟩ (eIdx x) = ω s (eIdx x) := by
        simp [sh, shiftSlices, Nat.mod_eq_of_lt s.isLt]
      rw [hbw, h0]
      change (if noDoubleHit d l N ω ∧ ω s (eIdx x) = true ∧
          hasFirstHit d l (permOf d l N (clearSwitch (sh ω) ⟨0, hN1⟩ (eIdx x)))
            x (x + eVecT d (l + 3) dir) n m
          then bernWeight d l N p ω else 0) = _
      by_cases h1 : noDoubleHit d l N ω ∧ ω s (eIdx x) = true ∧
          hasFirstHit d l (permOf d l N (clearSwitch (sh ω) ⟨0, hN1⟩ (eIdx x)))
            x (x + eVecT d (l + 3) dir) n m
      · rw [if_pos h1, if_pos ⟨hnd_iff.mpr h1.1, h1.2⟩]
      · rw [if_neg h1, if_neg (fun h => h1 ⟨hnd_iff.mp h.1, h.2⟩)]
    rw [hsh_eq]
    -- Bound `P(¬ noDoubleHit ω ∧ ω 0 (eIdx x) = true)` by `p * P(¬ noDoubleHit) + 4 d p^2`:
    let y := x + eVecT d (l + 3) dir
    let badTouch : Finset (Fin (K_edge d l)) :=
      (univ.filter (fun j : Fin (K_edge d l) => edgeTouch d l (edgeEnum d l j) x ∨ edgeTouch d l (edgeEnum d l j) y)).erase (eIdx x)
    have hbadTouch_card : (badTouch.card : ℝ) ≤ 4 * (d : ℝ) := by
      have hsub : badTouch ⊆ (univ.filter (fun j => edgeTouch d l (edgeEnum d l j) x)) ∪
          (univ.filter (fun j => edgeTouch d l (edgeEnum d l j) y)) := by
        intro j hj; have := (mem_filter.mp (mem_erase.mp hj).2).2
        rcases this with h1 | h2
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h1⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h2⟩)
      have hc : badTouch.card ≤ 4 * d := by
        calc badTouch.card ≤ _ := card_le_card hsub
          _ ≤ _ := card_union_le _ _
          _ ≤ 2 * d + 2 * d := Nat.add_le_add (card_edges_touching d l x) (card_edges_touching d l y)
          _ = 4 * d := by omega
      exact_mod_cast hc
    have hbad_nd : (∑ ω : SwitchCfg d l N, if ¬ noDoubleHit d l N ω ∧ ω ⟨0, hN1⟩ (eIdx x) = true
          then bernWeight d l N p ω else 0) ≤
        p * (4 * (d : ℝ) ^ 2 * (V d l : ℝ) * β ^ 2 / (N : ℝ)) + 4 * (d : ℝ) * p ^ 2 := by
      have hpt : ∀ ω : SwitchCfg d l N,
          (if ¬ noDoubleHit d l N ω ∧ ω ⟨0, hN1⟩ (eIdx x) = true then bernWeight d l N p ω else 0) ≤
          (if ω ⟨0, hN1⟩ (eIdx x) = true ∧ ¬ noDoubleHit d l N (clearSwitch ω ⟨0, hN1⟩ (eIdx x))
            then bernWeight d l N p ω else 0) +
          ∑ j' ∈ badTouch, if ω ⟨0, hN1⟩ (eIdx x) = true ∧ ω ⟨0, hN1⟩ j' = true then bernWeight d l N p ω else 0 := by
        intro ω
        by_cases hcond : ¬ noDoubleHit d l N ω ∧ ω ⟨0, hN1⟩ (eIdx x) = true
        · rw [if_pos hcond]
          by_cases hcl : ¬ noDoubleHit d l N (clearSwitch ω ⟨0, hN1⟩ (eIdx x))
          · rw [if_pos ⟨hcond.2, hcl⟩]
            exact le_add_of_nonneg_right (sum_nonneg fun _ _ => by split_ifs; exact hw_nn ω; exact le_rfl)
          · push Not at hcl
            have hnotnd := hcond.1; unfold noDoubleHit at hnotnd; push Not at hnotnd
            rcases hnotnd with ⟨u, j₁, j₂, hne, h1, h2, v, ht1, ht2⟩
            have hhit0 : (u = ⟨0, hN1⟩ ∧ j₁ = eIdx x) ∨ (u = ⟨0, hN1⟩ ∧ j₂ = eIdx x) := by
              by_contra hneither; push Not at hneither
              have h1' : clearSwitch ω ⟨0, hN1⟩ (eIdx x) u j₁ = true := by
                unfold clearSwitch; rw [if_neg (fun h => hneither.1 h.1 h.2)]; exact h1
              have h2' : clearSwitch ω ⟨0, hN1⟩ (eIdx x) u j₂ = true := by
                unfold clearSwitch; rw [if_neg (fun h => hneither.2 h.1 h.2)]; exact h2
              exact hcl u j₁ j₂ hne h1' h2' v ⟨ht1, ht2⟩
            have hex_j' : ∃ j' ∈ badTouch, ω ⟨0, hN1⟩ j' = true := by
              have htouch_xy : ∀ w, edgeTouch d l (edgeEnum d l (eIdx x)) w → w = x ∨ w = y := by
                intro w hw; simp only [eIdx, Equiv.apply_symm_apply, edgeTouch, edgePair] at hw
                rcases hw with rfl | rfl
                · exact Or.inl rfl
                · right; funext a; simp [y, eVecT]
              rcases hhit0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · refine ⟨j₂, mem_erase.mpr ⟨hne.symm, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩, h2⟩
                rcases htouch_xy v ht1 with rfl | rfl
                · exact Or.inl ht2
                · exact Or.inr ht2
              · refine ⟨j₁, mem_erase.mpr ⟨hne, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩, h1⟩
                rcases htouch_xy v ht2 with rfl | rfl
                · exact Or.inl ht1
                · exact Or.inr ht1
            rcases hex_j' with ⟨j', hj', hwj'⟩
            have hnn1 : 0 ≤ (if ω ⟨0, hN1⟩ (eIdx x) = true ∧ ¬ noDoubleHit d l N (clearSwitch ω ⟨0, hN1⟩ (eIdx x))
                then bernWeight d l N p ω else 0) := by split_ifs; exact hw_nn ω; exact le_rfl
            have hle2 : bernWeight d l N p ω ≤ ∑ j'' ∈ badTouch,
                if ω ⟨0, hN1⟩ (eIdx x) = true ∧ ω ⟨0, hN1⟩ j'' = true then bernWeight d l N p ω else 0 := by
              calc bernWeight d l N p ω = (if ω ⟨0, hN1⟩ (eIdx x) = true ∧ ω ⟨0, hN1⟩ j' = true
                    then bernWeight d l N p ω else 0) := by rw [if_pos ⟨hcond.2, hwj'⟩]
                _ ≤ _ := single_le_sum (f := fun j'' => if ω ⟨0, hN1⟩ (eIdx x) = true ∧ ω ⟨0, hN1⟩ j'' = true then bernWeight d l N p ω else 0)
                      (fun _ _ => by split_ifs <;> linarith [hw_nn ω]) hj'
            linarith
        · rw [if_neg hcond]
          refine add_nonneg (by split_ifs <;> linarith [hw_nn ω])
            (sum_nonneg fun _ _ => by split_ifs <;> linarith [hw_nn ω])
      have hsum1 : (∑ ω : SwitchCfg d l N, if ω ⟨0, hN1⟩ (eIdx x) = true ∧ ¬ noDoubleHit d l N (clearSwitch ω ⟨0, hN1⟩ (eIdx x))
            then bernWeight d l N p ω else 0) ≤ p * (4 * (d : ℝ) ^ 2 * (V d l : ℝ) * β ^ 2 / (N : ℝ)) := by
        have hind1 := bernWeight_indep_switch hN1 (eIdx x) p
          (fun ω => ¬ noDoubleHit d l N (clearSwitch ω ⟨0, hN1⟩ (eIdx x)))
          (fun ω => by
            have hidem : clearSwitch (clearSwitch ω ⟨0, hN1⟩ (eIdx x)) ⟨0, hN1⟩ (eIdx x) = clearSwitch ω ⟨0, hN1⟩ (eIdx x) := by
              funext u j; unfold clearSwitch; split_ifs <;> rfl
            rw [hidem])
        have heq_hind1 : (∑ ω : SwitchCfg d l N, if ω ⟨0, hN1⟩ (eIdx x) = true ∧ ¬ noDoubleHit d l N (clearSwitch ω ⟨0, hN1⟩ (eIdx x))
              then bernWeight d l N p ω else 0) =
            p * ∑ ω : SwitchCfg d l N, if ¬ noDoubleHit d l N (clearSwitch ω ⟨0, hN1⟩ (eIdx x)) then bernWeight d l N p ω else 0 := by
          convert hind1 using 1
          · apply sum_congr rfl; intro ω _; split_ifs <;> rfl
          · congr 1; apply sum_congr rfl; intro ω _; split_ifs <;> rfl
        rw [heq_hind1]
        apply mul_le_mul_of_nonneg_left _ hp0
        calc (∑ ω : SwitchCfg d l N, if ¬ noDoubleHit d l N (clearSwitch ω ⟨0, hN1⟩ (eIdx x)) then bernWeight d l N p ω else 0)
            ≤ ∑ ω : SwitchCfg d l N, if ¬ noDoubleHit d l N ω then bernWeight d l N p ω else 0 := by
              apply sum_le_sum; intro ω _
              by_cases h1 : ¬ noDoubleHit d l N (clearSwitch ω ⟨0, hN1⟩ (eIdx x))
              · have h2 : ¬ noDoubleHit d l N ω := fun h => h1 (noDoubleHit_clearSwitch h ⟨0, hN1⟩ (eIdx x))
                rw [if_pos h1, if_pos h2]
              · rw [if_neg h1]; split_ifs <;> linarith [hw_nn ω]
          _ ≤ 4 * (d : ℝ) ^ 2 * (V d l : ℝ) * β ^ 2 / (N : ℝ) := by
              dsimp only [p]; rw [← sum_filter]; convert hnd_fail using 1
      have hsum2 : (∑ ω : SwitchCfg d l N, ∑ j' ∈ badTouch,
            if ω ⟨0, hN1⟩ (eIdx x) = true ∧ ω ⟨0, hN1⟩ j' = true then bernWeight d l N p ω else 0) ≤
          4 * (d : ℝ) * p ^ 2 := by
        rw [sum_comm]
        calc (∑ j' ∈ badTouch, ∑ ω : SwitchCfg d l N,
              if ω ⟨0, hN1⟩ (eIdx x) = true ∧ ω ⟨0, hN1⟩ j' = true then bernWeight d l N p ω else 0)
            = ∑ _j' ∈ badTouch, p ^ 2 := sum_congr rfl fun j' hj' =>
                sum_bernWeight_two_switches ⟨0, hN1⟩ (mem_erase.mp hj').1.symm
          _ = (badTouch.card : ℝ) * p ^ 2 := by rw [sum_const, nsmul_eq_mul]
          _ ≤ (4 * (d : ℝ)) * p ^ 2 := mul_le_mul_of_nonneg_right hbadTouch_card (sq_nonneg p)
      calc _ ≤ _ := sum_le_sum fun ω _ => hpt ω
        _ = _ := sum_add_distrib
        _ ≤ _ := add_le_add hsum1 hsum2
    -- Now relate `P(ω 0 (eIdx x) = true ∧ hasFirstHit (permOf (clear ω)) x y)` to `p * discAvg (hasFirstHit 0 e_dir)`:
    have hmain_indep : (∑ ω : SwitchCfg d l N, if ω ⟨0, hN1⟩ (eIdx x) = true ∧
          hasFirstHit d l (permOf d l N (clearSwitch ω ⟨0, hN1⟩ (eIdx x))) x y n m
        then bernWeight d l N p ω else 0) =
        p * ∑ ω : SwitchCfg d l N, if hasFirstHit d l (permOf d l N (clearSwitch ω ⟨0, hN1⟩ (eIdx x))) x y n m
          then bernWeight d l N p ω else 0 := by
      apply bernWeight_indep_switch hN1 (eIdx x) p
      intro ω
      have hidem : clearSwitch (clearSwitch ω ⟨0, hN1⟩ (eIdx x)) ⟨0, hN1⟩ (eIdx x) = clearSwitch ω ⟨0, hN1⟩ (eIdx x) := by
        funext u j; unfold clearSwitch; split_ifs <;> rfl
      rw [hidem]
    -- Compare `clearSwitch ω` with `ω` (they coincide whenever `ω 0 (eIdx x) = false`, which fails w.p. `p`!):
    have hcl_cmp : (∑ ω : SwitchCfg d l N, if hasFirstHit d l (permOf d l N ω) x y n m then bernWeight d l N p ω else 0) - p ≤
        ∑ ω : SwitchCfg d l N, if hasFirstHit d l (permOf d l N (clearSwitch ω ⟨0, hN1⟩ (eIdx x))) x y n m
          then bernWeight d l N p ω else 0 := by
      have hp_eq : (∑ ω : SwitchCfg d l N, if ω ⟨0, hN1⟩ (eIdx x) = true then bernWeight d l N p ω else 0) = p := by
        have h1 := bernWeight_indep_switch hN1 (eIdx x) p (fun _ => True) (fun _ => Iff.rfl)
        simp only [and_true, ↓reduceIte] at h1
        rw [h1, sum_bernWeight_eq_one, mul_one]
      have hpt : ∀ ω : SwitchCfg d l N,
          (if hasFirstHit d l (permOf d l N ω) x y n m then bernWeight d l N p ω else 0) ≤
          (if hasFirstHit d l (permOf d l N (clearSwitch ω ⟨0, hN1⟩ (eIdx x))) x y n m then bernWeight d l N p ω else 0) +
          (if ω ⟨0, hN1⟩ (eIdx x) = true then bernWeight d l N p ω else 0) := by
        intro ω
        by_cases h0 : ω ⟨0, hN1⟩ (eIdx x) = true
        · rw [if_pos h0]; split_ifs <;> linarith [hw_nn ω]
        · have hcl_eq : clearSwitch ω ⟨0, hN1⟩ (eIdx x) = ω := by
            funext u j; unfold clearSwitch; split_ifs with h
            · rcases h with ⟨rfl, rfl⟩; cases hval : ω ⟨0, hN1⟩ (eIdx x) <;> simp_all
            · rfl
          rw [hcl_eq, if_neg h0, add_zero]
      have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (SwitchCfg d l N))) fun ω _ => hpt ω
      rw [sum_add_distrib, hp_eq] at hsum; linarith
    -- Relate `x → y` to `0 → eVecT dir` via `transCfg x` on `noDoubleHit`:
    have htrans_cmp : discAvg d l N β (fun σ => if hasFirstHit d l σ 0 (eVecT d (l + 3) dir) n m then (1 : ℝ) else 0) -
          4 * (d : ℝ) ^ 2 * (V d l : ℝ) * β ^ 2 / (N : ℝ) ≤
        ∑ ω : SwitchCfg d l N, if hasFirstHit d l (permOf d l N ω) x y n m then bernWeight d l N p ω else 0 := by
      have hdisc_rew : discAvg d l N β (fun σ => if hasFirstHit d l σ 0 (eVecT d (l + 3) dir) n m then (1 : ℝ) else 0) =
          ∑ ω : SwitchCfg d l N, if hasFirstHit d l (permOf d l N ω) 0 (eVecT d (l + 3) dir) n m then bernWeight d l N p ω else 0 := by
        unfold discAvg; apply sum_congr rfl; intro ω _; dsimp only; split_ifs <;> simp [p]
      rw [hdisc_rew]
      have hsplit0 : (∑ ω : SwitchCfg d l N, if hasFirstHit d l (permOf d l N ω) 0 (eVecT d (l + 3) dir) n m then bernWeight d l N p ω else 0) ≤
          (∑ ω : SwitchCfg d l N, if noDoubleHit d l N ω ∧ hasFirstHit d l (permOf d l N ω) 0 (eVecT d (l + 3) dir) n m
            then bernWeight d l N p ω else 0) +
          ∑ ω : SwitchCfg d l N, if ¬ noDoubleHit d l N ω then bernWeight d l N p ω else 0 := by
        rw [← sum_add_distrib]; apply sum_le_sum; intro ω _
        by_cases hnd : noDoubleHit d l N ω
        · rw [if_neg (not_not.mpr hnd), add_zero]; by_cases h : hasFirstHit d l (permOf d l N ω) 0 (eVecT d (l + 3) dir) n m
          · rw [if_pos h, if_pos ⟨hnd, h⟩]
          · rw [if_neg h, if_neg (fun h' => h h'.2)]
        · have hneg : ¬ (noDoubleHit d l N ω ∧ hasFirstHit d l (permOf d l N ω) 0 (eVecT d (l + 3) dir) n m) :=
            fun h' => hnd h'.1
          rw [if_pos hnd, if_neg hneg, zero_add]
          by_cases hf : hasFirstHit d l (permOf d l N ω) 0 (eVecT d (l + 3) dir) n m
          · rw [if_pos hf]
          · rw [if_neg hf]; exact hw_nn ω
      have htr_le : (∑ ω : SwitchCfg d l N, if noDoubleHit d l N ω ∧ hasFirstHit d l (permOf d l N ω) 0 (eVecT d (l + 3) dir) n m
            then bernWeight d l N p ω else 0) ≤
          ∑ ω : SwitchCfg d l N, if hasFirstHit d l (permOf d l N ω) x y n m then bernWeight d l N p ω else 0 := by
        let eTr : SwitchCfg d l N ≃ SwitchCfg d l N := Equiv.ofBijective (transCfg x) (transCfg_bijective x)
        conv_rhs => rw [← Equiv.sum_comp eTr]
        apply sum_le_sum; intro ω _
        change (if noDoubleHit d l N ω ∧ hasFirstHit d l (permOf d l N ω) 0 (eVecT d (l + 3) dir) n m
          then bernWeight d l N p ω else 0) ≤
          if hasFirstHit d l (permOf d l N (transCfg x ω)) x y n m then bernWeight d l N p (transCfg x ω) else 0
        rw [bernWeight_transCfg]
        by_cases h : noDoubleHit d l N ω ∧ hasFirstHit d l (permOf d l N ω) 0 (eVecT d (l + 3) dir) n m
        · rw [if_pos h]
          have hfh_x : hasFirstHit d l (permOf d l N (transCfg x ω)) x y n m := by
            rcases h.2 with ⟨k, hnk, hkm, hk_eq, hk_min⟩
            have hconj := permOf_transCfg_of_noDoubleHit x h.1
            have hiter_tr : ∀ t : ℕ, (permOf d l N (transCfg x ω) : X d l → X d l)^[t] x =
                (permOf d l N ω : X d l → X d l)^[t] 0 + x := by
              intro t; induction t with
              | zero => simp
              | succ t ih =>
                rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hconj]
                simp [Equiv.Perm.mul_apply, Equiv.coe_addRight]
            refine ⟨k, hnk, hkm, ?_, fun r hr1 hr2 hhit => ?_⟩
            · rw [hiter_tr k, hk_eq]; simp [y, add_comm]
            · rw [hiter_tr r] at hhit
              have h0 : (permOf d l N ω : X d l → X d l)^[r] 0 = eVecT d (l + 3) dir :=
                (add_right_cancel (b := x) (by simpa [y, add_comm] using hhit))
              exact hk_min r hr1 hr2 h0
          rw [if_pos hfh_x]
        · rw [if_neg h]; split_ifs <;> linarith [hw_nn ω]
      have hnd_fail' : (∑ ω : SwitchCfg d l N, if ¬ noDoubleHit d l N ω then bernWeight d l N p ω else 0) ≤
          4 * (d : ℝ) ^ 2 * (V d l : ℝ) * β ^ 2 / (N : ℝ) := by
        dsimp only [p]; rw [← sum_filter]; exact hnd_fail
      linarith [hsplit0, htr_le, hnd_fail']
    -- Combine:
    have hdrop_nd : (∑ ω : SwitchCfg d l N, if ω ⟨0, hN1⟩ (eIdx x) = true ∧
          hasFirstHit d l (permOf d l N (clearSwitch ω ⟨0, hN1⟩ (eIdx x))) x y n m then bernWeight d l N p ω else 0) -
        (∑ ω : SwitchCfg d l N, if ¬ noDoubleHit d l N ω ∧ ω ⟨0, hN1⟩ (eIdx x) = true then bernWeight d l N p ω else 0) ≤
        ∑ ω : SwitchCfg d l N, if noDoubleHit d l N ω ∧ ω ⟨0, hN1⟩ (eIdx x) = true ∧
          hasFirstHit d l (permOf d l N (clearSwitch ω ⟨0, hN1⟩ (eIdx x))) x y n m then bernWeight d l N p ω else 0 := by
      have h1 : (∑ ω : SwitchCfg d l N, if ω ⟨0, hN1⟩ (eIdx x) = true ∧
            hasFirstHit d l (permOf d l N (clearSwitch ω ⟨0, hN1⟩ (eIdx x))) x y n m then bernWeight d l N p ω else 0) ≤
          (∑ ω : SwitchCfg d l N, if noDoubleHit d l N ω ∧ ω ⟨0, hN1⟩ (eIdx x) = true ∧
            hasFirstHit d l (permOf d l N (clearSwitch ω ⟨0, hN1⟩ (eIdx x))) x y n m then bernWeight d l N p ω else 0) +
          ∑ ω : SwitchCfg d l N, if ¬ noDoubleHit d l N ω ∧ ω ⟨0, hN1⟩ (eIdx x) = true then bernWeight d l N p ω else 0 := by
        rw [← sum_add_distrib]; apply sum_le_sum; intro ω _
        by_cases hnd : noDoubleHit d l N ω
        · have hneg1 : ¬ (¬ noDoubleHit d l N ω ∧ ω ⟨0, hN1⟩ (eIdx x) = true) := fun h => h.1 hnd
          rw [if_neg hneg1, add_zero]
          by_cases h : ω ⟨0, hN1⟩ (eIdx x) = true ∧ hasFirstHit d l (permOf d l N (clearSwitch ω ⟨0, hN1⟩ (eIdx x))) x y n m
          · rw [if_pos h, if_pos ⟨hnd, h⟩]
          · rw [if_neg h, if_neg (fun h' => h h'.2)]
        · have hneg2 : ¬ (noDoubleHit d l N ω ∧ ω ⟨0, hN1⟩ (eIdx x) = true ∧
              hasFirstHit d l (permOf d l N (clearSwitch ω ⟨0, hN1⟩ (eIdx x))) x y n m) := fun h => hnd h.1
          rw [if_neg hneg2, zero_add]
          by_cases h : ω ⟨0, hN1⟩ (eIdx x) = true ∧ hasFirstHit d l (permOf d l N (clearSwitch ω ⟨0, hN1⟩ (eIdx x))) x y n m
          · rw [if_pos h, if_pos ⟨hnd, h.1⟩]
          · rw [if_neg h]; split_ifs <;> linarith [hw_nn ω]
      linarith
    have hcomb : p * (discAvg d l N β (fun σ => if hasFirstHit d l σ 0 (eVecT d (l + 3) dir) n m then (1 : ℝ) else 0) -
          p - 4 * (d : ℝ) ^ 2 * (V d l : ℝ) * β ^ 2 / (N : ℝ)) ≤
        ∑ ω : SwitchCfg d l N, if ω ⟨0, hN1⟩ (eIdx x) = true ∧
          hasFirstHit d l (permOf d l N (clearSwitch ω ⟨0, hN1⟩ (eIdx x))) x y n m then bernWeight d l N p ω else 0 := by
      rw [hmain_indep]
      exact mul_le_mul_of_nonneg_left (by linarith [hcl_cmp, htrans_cmp]) hp0
    have hring : p * (discAvg d l N β (fun σ => if hasFirstHit d l σ 0 (eVecT d (l + 3) dir) n m then (1 : ℝ) else 0) -
          (4 * (d : ℝ) + 1) * p - 8 * (d : ℝ) ^ 2 * (V d l : ℝ) * β ^ 2 / (N : ℝ)) =
        p * (discAvg d l N β (fun σ => if hasFirstHit d l σ 0 (eVecT d (l + 3) dir) n m then (1 : ℝ) else 0) -
          p - 4 * (d : ℝ) ^ 2 * (V d l : ℝ) * β ^ 2 / (N : ℝ)) -
        (p * (4 * (d : ℝ) ^ 2 * (V d l : ℝ) * β ^ 2 / (N : ℝ)) + 4 * (d : ℝ) * p ^ 2) := by ring
    linarith [hdrop_nd, hbad_nd, hcomb, hring]
  calc (V d l : ℝ) * β *
        (discAvg d l N β (fun σ => if hasFirstHit d l σ 0 (eVecT d (l + 3) dir) n m then (1 : ℝ) else 0) -
          (4 * (d : ℝ) + 1) * p - 8 * (d : ℝ) ^ 2 * (V d l : ℝ) * β ^ 2 / (N : ℝ))
      = ∑ _s : Fin N, ∑ _x : X d l, p *
          (discAvg d l N β (fun σ => if hasFirstHit d l σ 0 (eVecT d (l + 3) dir) n m then (1 : ℝ) else 0) -
            (4 * (d : ℝ) + 1) * p - 8 * (d : ℝ) ^ 2 * (V d l : ℝ) * β ^ 2 / (N : ℝ)) := by
        simp only [sum_const, card_univ, Fintype.card_fin, card_X, nsmul_eq_mul]
        dsimp only [p]; field_simp [hNpos.ne']
    _ ≤ _ := sum_le_sum fun s _ => sum_le_sum fun x _ => hper_sx s x

open Classical in
/-- Upper bound on the `noDoubleHit`-restricted RHS of discrete Q27 via adaptive Bernoulli Chernoff. -/
private lemma discrete_Q28_rhs_ub {d l N n m : ℕ} (hN1 : 1 ≤ N)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβN : β ≤ (N : ℝ)) (hn : 1 ≤ n) :
    let p := β / (N : ℝ)
    (∑ ω : SwitchCfg d l N, if noDoubleHit d l N ω then
      bernWeight d l N p ω * ∑ u : X d l,
        (if n ≤ len d l (permOf d l N ω) u ∧ len d l (permOf d l N ω) u ≤ m then
          (activeSliceTouched d l N ω u (len d l (permOf d l N ω) u) : ℝ) / (len d l (permOf d l N ω) u : ℝ)
        else 0) else 0) ≤
    (V d l : ℝ) * ((8 * (d : ℝ) * β + 2) *
      discAvg d l N β (fun σ => if n ≤ len d l σ 0 ∧ len d l σ 0 ≤ m then (1 : ℝ) else 0) +
      4 * Real.exp (-(n : ℝ))) := by
  classical
  intro p
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hp0 : 0 ≤ p := div_nonneg hβ0 hNpos.le
  have hp1 : p ≤ 1 := (div_le_one hNpos).mpr hβN
  have hw_nn : ∀ ω, 0 ≤ bernWeight d l N p ω := fun ω => by
    unfold bernWeight
    exact prod_nonneg fun _ _ => prod_nonneg fun _ _ => by split_ifs <;> linarith
  -- Step 1: Move `∑ u` outside and use `transCfg (-u)` to reduce every `u : X d l` to `0`!
  have hu_eq : ∀ u : X d l,
      (∑ ω : SwitchCfg d l N, if noDoubleHit d l N ω then
        bernWeight d l N p ω *
          (if n ≤ len d l (permOf d l N ω) u ∧ len d l (permOf d l N ω) u ≤ m then
            (activeSliceTouched d l N ω u (len d l (permOf d l N ω) u) : ℝ) / (len d l (permOf d l N ω) u : ℝ)
          else 0) else 0) =
      ∑ ω : SwitchCfg d l N, if noDoubleHit d l N ω then
        bernWeight d l N p ω *
          (if n ≤ len d l (permOf d l N ω) 0 ∧ len d l (permOf d l N ω) 0 ≤ m then
            (activeSliceTouched d l N ω 0 (len d l (permOf d l N ω) 0) : ℝ) / (len d l (permOf d l N ω) 0 : ℝ)
          else 0) else 0 := by
    intro u
    let eTr : SwitchCfg d l N ≃ SwitchCfg d l N := Equiv.ofBijective (transCfg u) (transCfg_bijective u)
    rw [← Equiv.sum_comp eTr]
    apply sum_congr rfl; intro ω _
    change (if noDoubleHit d l N (transCfg u ω) then _ else 0) = _
    have hnd_iff : noDoubleHit d l N (transCfg u ω) ↔ noDoubleHit d l N ω :=
      ⟨fun h => by
        have h1 := noDoubleHit_transCfg (-u) h
        have hid : transCfg (-u) (transCfg u ω) = ω := by
          funext s j; unfold transCfg; rw [Equiv.apply_symm_apply]
          have : transEdge (-u) (transEdge (- -u) (edgeEnum d l j)) = edgeEnum d l j := by
            unfold transEdge; ext <;> simp
          rw [this, Equiv.symm_apply_apply]
        rwa [hid] at h1,
       fun h => noDoubleHit_transCfg u h⟩
    by_cases hnd : noDoubleHit d l N ω
    · rw [if_pos (hnd_iff.mpr hnd), if_pos hnd]
      change bernWeight d l N p (transCfg u ω) *
          (if n ≤ len d l (permOf d l N (transCfg u ω)) u ∧ len d l (permOf d l N (transCfg u ω)) u ≤ m then
            (activeSliceTouched d l N (transCfg u ω) u (len d l (permOf d l N (transCfg u ω)) u) : ℝ) /
              (len d l (permOf d l N (transCfg u ω)) u : ℝ)
          else 0) = _
      rw [bernWeight_transCfg]
      have hlen_eq : len d l (permOf d l N (transCfg u ω)) u = len d l (permOf d l N ω) 0 := by
        rw [permOf_transCfg_of_noDoubleHit u hnd]
        have h1 := len_conj d l (permOf d l N ω) (Equiv.addRight u) 0
        simpa [Equiv.coe_addRight] using h1
      have hact_eq : activeSliceTouched d l N (transCfg u ω) u (len d l (permOf d l N ω) 0) =
          activeSliceTouched d l N ω 0 (len d l (permOf d l N ω) 0) := by
        have h1 := activeSliceTouched_transCfg_of_noDoubleHit u hnd 0 (len d l (permOf d l N ω) 0)
        simpa using h1
      rw [hlen_eq, hact_eq]
    · rw [if_neg (fun h => hnd (hnd_iff.mp h)), if_neg hnd]
  have hLHS_red : (∑ ω : SwitchCfg d l N, if noDoubleHit d l N ω then
        bernWeight d l N p ω * ∑ u : X d l,
          (if n ≤ len d l (permOf d l N ω) u ∧ len d l (permOf d l N ω) u ≤ m then
            (activeSliceTouched d l N ω u (len d l (permOf d l N ω) u) : ℝ) / (len d l (permOf d l N ω) u : ℝ)
          else 0) else 0) =
      (V d l : ℝ) * ∑ ω : SwitchCfg d l N, if noDoubleHit d l N ω then
        bernWeight d l N p ω *
          (if n ≤ len d l (permOf d l N ω) 0 ∧ len d l (permOf d l N ω) 0 ≤ m then
            (activeSliceTouched d l N ω 0 (len d l (permOf d l N ω) 0) : ℝ) / (len d l (permOf d l N ω) 0 : ℝ)
          else 0) else 0 := by
    have hswap : (∑ ω : SwitchCfg d l N, if noDoubleHit d l N ω then
          bernWeight d l N p ω * ∑ u : X d l,
            (if n ≤ len d l (permOf d l N ω) u ∧ len d l (permOf d l N ω) u ≤ m then
              (activeSliceTouched d l N ω u (len d l (permOf d l N ω) u) : ℝ) / (len d l (permOf d l N ω) u : ℝ)
            else 0) else 0) =
        ∑ u : X d l, ∑ ω : SwitchCfg d l N, if noDoubleHit d l N ω then
          bernWeight d l N p ω *
            (if n ≤ len d l (permOf d l N ω) u ∧ len d l (permOf d l N ω) u ≤ m then
              (activeSliceTouched d l N ω u (len d l (permOf d l N ω) u) : ℝ) / (len d l (permOf d l N ω) u : ℝ)
            else 0) else 0 := by
      have h1 : ∀ ω : SwitchCfg d l N,
          (if noDoubleHit d l N ω then bernWeight d l N p ω * ∑ u : X d l,
              (if n ≤ len d l (permOf d l N ω) u ∧ len d l (permOf d l N ω) u ≤ m then
                (activeSliceTouched d l N ω u (len d l (permOf d l N ω) u) : ℝ) / (len d l (permOf d l N ω) u : ℝ)
              else 0) else 0) =
          ∑ u : X d l, if noDoubleHit d l N ω then bernWeight d l N p ω *
              (if n ≤ len d l (permOf d l N ω) u ∧ len d l (permOf d l N ω) u ≤ m then
                (activeSliceTouched d l N ω u (len d l (permOf d l N ω) u) : ℝ) / (len d l (permOf d l N ω) u : ℝ)
              else 0) else 0 := fun ω => by
        by_cases hnd : noDoubleHit d l N ω
        · simp [hnd, mul_sum]
        · simp [hnd]
      simp_rw [h1]; rw [sum_comm]
    rw [hswap]
    simp_rw [hu_eq]
    rw [sum_const, card_univ, card_X, nsmul_eq_mul]
  rw [hLHS_red]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  -- Step 2: Stratify `len 0 = j` over `j ∈ Icc n m` and apply `adaptive_bern_exp_le` for each `j`!
  set s₀ : ℝ := 4 * (d : ℝ) * β + 1
  have hper_j : ∀ j ∈ Icc n m,
      (∑ ω : SwitchCfg d l N, if noDoubleHit d l N ω ∧ len d l (permOf d l N ω) 0 = j then
        bernWeight d l N p ω * ((activeSliceTouched d l N ω 0 j : ℝ) / (j : ℝ)) else 0) ≤
      (2 * s₀) * (∑ ω : SwitchCfg d l N, if len d l (permOf d l N ω) 0 = j then bernWeight d l N p ω else 0) +
      2 * Real.exp (-(j : ℝ)) := by
    intro j hj
    have hj1 : 1 ≤ j := le_trans hn (mem_Icc.mp hj).1
    have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
    set B := 2 * d * j * N
    -- Elementary bound: for all `x ≥ 0`, `x / j ≤ s₀ + exp(x - s₀ * j)`:
    have hpt_exp : ∀ ω : SwitchCfg d l N,
        (if noDoubleHit d l N ω ∧ len d l (permOf d l N ω) 0 = j then
          bernWeight d l N p ω * ((activeSliceTouched d l N ω 0 j : ℝ) / (j : ℝ)) else 0) ≤
        (2 * s₀) * (if len d l (permOf d l N ω) 0 = j then bernWeight d l N p ω else 0) +
        2 * Real.exp (-(s₀ * (j : ℝ))) * (bernWeight d l N p ω *
          Real.exp (adaptCount (scanSlices hN1 j 0) (Function.uncurry ω) B ∅ : ℝ)) := by
      intro ω
      by_cases hcond : noDoubleHit d l N ω ∧ len d l (permOf d l N ω) 0 = j
      · rw [if_pos hcond, if_pos hcond.2]
        set K : ℝ := (adaptCount (scanSlices hN1 j 0) (Function.uncurry ω) B ∅ : ℝ)
        have hact_le : (activeSliceTouched d l N ω 0 j : ℝ) ≤ 2 * K := by
          have := activeSliceTouched_le_two_adaptCount hN1 hcond.1 hcond.2
          dsimp only [K]; exact_mod_cast this
        have hK_ineq : K / (j : ℝ) ≤ s₀ + Real.exp (K - s₀ * (j : ℝ)) := by
          by_cases hle : K ≤ s₀ * (j : ℝ)
          · have h1 : K / (j : ℝ) ≤ s₀ := (div_le_iff₀ hjpos).mpr hle
            linarith [Real.exp_pos (K - s₀ * (j : ℝ))]
          · push Not at hle
            have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
            have hdiff : (K - s₀ * (j : ℝ)) / (j : ℝ) ≤ K - s₀ * (j : ℝ) :=
              div_le_self (by linarith) hj_ge1
            have hexp := Real.add_one_le_exp (K - s₀ * (j : ℝ))
            have hsplit : K / (j : ℝ) = s₀ + (K - s₀ * (j : ℝ)) / (j : ℝ) := by
              field_simp [hjpos.ne']; ring
            linarith
        have hstep : (activeSliceTouched d l N ω 0 j : ℝ) / (j : ℝ) ≤
            2 * s₀ + 2 * Real.exp (-(s₀ * (j : ℝ))) * Real.exp K := by
          have h1 : (activeSliceTouched d l N ω 0 j : ℝ) / (j : ℝ) ≤ 2 * (K / (j : ℝ)) := by
            rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hact_le hjpos.le
          have h2 : Real.exp (K - s₀ * (j : ℝ)) = Real.exp (-(s₀ * (j : ℝ))) * Real.exp K := by
            rw [← Real.exp_add]; congr 1; ring
          linarith
        have hmul := mul_le_mul_of_nonneg_left hstep (hw_nn ω)
        linarith
      · rw [if_neg hcond]
        have h1 : 0 ≤ (2 * s₀) * (if len d l (permOf d l N ω) 0 = j then bernWeight d l N p ω else 0) := by
          have hs0 : 0 ≤ s₀ := by dsimp only [s₀]; positivity
          split_ifs
          · exact mul_nonneg (by linarith) (hw_nn ω)
          · simp
        have h2 : 0 ≤ 2 * Real.exp (-(s₀ * (j : ℝ))) * (bernWeight d l N p ω *
            Real.exp (adaptCount (scanSlices hN1 j 0) (Function.uncurry ω) B ∅ : ℝ)) :=
          mul_nonneg (by positivity) (mul_nonneg (hw_nn ω) (Real.exp_pos _).le)
        linarith
    -- Sum `hpt_exp` over `ω` and apply `adaptive_bern_exp_le`:
    have hexp_sum : (∑ ω : SwitchCfg d l N, bernWeight d l N p ω *
          Real.exp (adaptCount (scanSlices hN1 j 0) (Function.uncurry ω) B ∅ : ℝ)) ≤
        Real.exp (4 * (d : ℝ) * β * (j : ℝ)) := by
      let ePair : SwitchCfg d l N ≃ (Fin N × Fin (K_edge d l) → Bool) := (Equiv.curry _ _ _).symm
      have hrew : (∑ ω : SwitchCfg d l N, bernWeight d l N p ω *
            Real.exp (adaptCount (scanSlices hN1 j 0) (Function.uncurry ω) B ∅ : ℝ)) =
          ∑ b : Fin N × Fin (K_edge d l) → Bool,
            (∏ x : Fin N × Fin (K_edge d l), if b x then p else 1 - p) *
              Real.exp ((1 : ℝ) * (adaptCount (scanSlices hN1 j 0) b B ∅ : ℝ)) := by
        rw [← Equiv.sum_comp ePair.symm]
        apply sum_congr rfl; intro b _
        have hbw : bernWeight d l N p (ePair.symm b) = ∏ x : Fin N × Fin (K_edge d l), if b x then p else 1 - p := by
          unfold bernWeight; rw [Fintype.prod_prod_type]; rfl
        have hunc : Function.uncurry (ePair.symm b) = b := rfl
        rw [hbw, hunc, one_mul]
      rw [hrew]
      have hch := adaptive_bern_exp_le (scanSlices (d := d) (l := l) hN1 j (0 : X d l))
        (fun S b m h => scanSlicesAux_fresh (d := d) (l := l) hN1 S b (j * N) 0 (0 : X d l) m h)
        (fun S b₁ b₂ heq => scanSlicesAux_meas (d := d) (l := l) hN1 S b₁ b₂ heq (j * N) 0 (0 : X d l))
        hp0 hp1 zero_le_one B
      refine hch.trans ?_
      have hbase : 1 - p + p * Real.exp 1 ≤ Real.exp (2 * p) := by
        have he_lt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have h1 : 1 - p + p * Real.exp 1 ≤ 2 * p + 1 := by nlinarith
        exact h1.trans (Real.add_one_le_exp (2 * p))
      calc (1 - p + p * Real.exp 1) ^ B ≤ (Real.exp (2 * p)) ^ B :=
            pow_le_pow_left₀ (by have := Real.one_le_exp zero_le_one; nlinarith) hbase B
        _ = Real.exp ((B : ℝ) * (2 * p)) := (Real.exp_nat_mul (2 * p) B).symm
        _ = Real.exp (4 * (d : ℝ) * β * (j : ℝ)) := by
            congr 1; dsimp only [B, p]; push_cast; field_simp [hNpos.ne']; ring
    have htail_bd : 2 * Real.exp (-(s₀ * (j : ℝ))) * Real.exp (4 * (d : ℝ) * β * (j : ℝ)) =
        2 * Real.exp (-(j : ℝ)) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp only [s₀]; ring
    calc _ ≤ _ := sum_le_sum fun ω _ => hpt_exp ω
      _ = (2 * s₀) * (∑ ω : SwitchCfg d l N, if len d l (permOf d l N ω) 0 = j then bernWeight d l N p ω else 0) +
          2 * Real.exp (-(s₀ * (j : ℝ))) * (∑ ω : SwitchCfg d l N, bernWeight d l N p ω *
            Real.exp (adaptCount (scanSlices hN1 j 0) (Function.uncurry ω) B ∅ : ℝ)) := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ ≤ (2 * s₀) * (∑ ω : SwitchCfg d l N, if len d l (permOf d l N ω) 0 = j then bernWeight d l N p ω else 0) +
          2 * Real.exp (-(s₀ * (j : ℝ))) * Real.exp (4 * (d : ℝ) * β * (j : ℝ)) := by
          linarith [mul_le_mul_of_nonneg_left hexp_sum (by positivity : (0 : ℝ) ≤ 2 * Real.exp (-(s₀ * (j : ℝ))))]
      _ = _ := by rw [htail_bd]
  -- Step 3: Sum `hper_j` over `j ∈ Icc n m`:
  have hstrat : (∑ ω : SwitchCfg d l N, if noDoubleHit d l N ω then
        bernWeight d l N p ω *
          (if n ≤ len d l (permOf d l N ω) 0 ∧ len d l (permOf d l N ω) 0 ≤ m then
            (activeSliceTouched d l N ω 0 (len d l (permOf d l N ω) 0) : ℝ) / (len d l (permOf d l N ω) 0 : ℝ)
          else 0) else 0) =
      ∑ j ∈ Icc n m, ∑ ω : SwitchCfg d l N, if noDoubleHit d l N ω ∧ len d l (permOf d l N ω) 0 = j then
        bernWeight d l N p ω * ((activeSliceTouched d l N ω 0 j : ℝ) / (j : ℝ)) else 0 := by
    rw [sum_comm]; apply sum_congr rfl; intro ω _
    by_cases hnd : noDoubleHit d l N ω
    · rw [if_pos hnd]
      by_cases hnm : n ≤ len d l (permOf d l N ω) 0 ∧ len d l (permOf d l N ω) 0 ≤ m
      · rw [if_pos hnm]
        rw [sum_eq_single (len d l (permOf d l N ω) 0)]
        · rw [if_pos ⟨hnd, rfl⟩]
        · intro j _ hne; rw [if_neg (fun h => hne h.2.symm)]
        · intro hnot; exact absurd (mem_Icc.mpr hnm) hnot
      · rw [if_neg hnm, mul_zero]; symm; apply sum_eq_zero; intro j hj
        rw [if_neg (fun h : noDoubleHit d l N ω ∧ len d l (permOf d l N ω) 0 = j => hnm (h.2.symm ▸ mem_Icc.mp hj))]
    · rw [if_neg hnd]; symm; apply sum_eq_zero; intro j _; rw [if_neg (fun h => hnd h.1)]
  have hdisc_strat : (∑ j ∈ Icc n m, ∑ ω : SwitchCfg d l N,
        if len d l (permOf d l N ω) 0 = j then bernWeight d l N p ω else 0) =
      discAvg d l N β (fun σ => if n ≤ len d l σ 0 ∧ len d l σ 0 ≤ m then (1 : ℝ) else 0) := by
    rw [sum_comm]; unfold discAvg; apply sum_congr rfl; intro ω _
    dsimp only
    by_cases hnm : n ≤ len d l (permOf d l N ω) 0 ∧ len d l (permOf d l N ω) 0 ≤ m
    · rw [if_pos hnm, mul_one, sum_eq_single (len d l (permOf d l N ω) 0)]
      · rw [if_pos rfl]
      · intro j _ hne; rw [if_neg (fun h => hne h.symm)]
      · intro hnot; exact absurd (mem_Icc.mpr hnm) hnot
    · rw [if_neg hnm, mul_zero]; apply sum_eq_zero; intro j hj
      rw [if_neg (fun h : len d l (permOf d l N ω) 0 = j => hnm (h.symm ▸ mem_Icc.mp hj))]
  have hexp_geom : (∑ j ∈ Icc n m, 2 * Real.exp (-(j : ℝ))) ≤ 4 * Real.exp (-(n : ℝ)) := by
    have he_half : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith [Real.exp_one_gt_d9]
    have hgeom : ∀ k : ℕ, (∑ t ∈ range k, Real.exp (-((n + t : ℕ) : ℝ))) ≤ 2 * Real.exp (-(n : ℝ)) := by
      intro k
      have hterm : ∀ t : ℕ, Real.exp (-((n + t : ℕ) : ℝ)) = Real.exp (-(n : ℝ)) * (Real.exp (-1)) ^ t := fun t => by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
      simp_rw [hterm, ← mul_sum]
      have hpow : ∑ t ∈ range k, (Real.exp (-1)) ^ t ≤ 2 := by
        calc ∑ t ∈ range k, (Real.exp (-1)) ^ t ≤ ∑ t ∈ range k, (1 / 2 : ℝ) ^ t :=
              sum_le_sum fun t _ => pow_le_pow_left₀ (Real.exp_pos _).le he_half t
          _ = ((1 / 2 : ℝ) ^ k - 1) / (1 / 2 - 1) := geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) k
          _ = 2 * (1 - (1 / 2 : ℝ) ^ k) := by ring
          _ ≤ 2 := by
              have hnn : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
              linarith
      calc Real.exp (-(n : ℝ)) * ∑ t ∈ range k, (Real.exp (-1)) ^ t
          ≤ Real.exp (-(n : ℝ)) * 2 := mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
        _ = 2 * Real.exp (-(n : ℝ)) := by ring
    by_cases hle : n ≤ m
    · have hbij : (∑ j ∈ Icc n m, Real.exp (-(j : ℝ))) = ∑ t ∈ range (m + 1 - n), Real.exp (-((n + t : ℕ) : ℝ)) := by
        refine Finset.sum_bij (fun j _ => j - n) ?_ ?_ ?_ ?_
        · intro j hj; exact mem_range.mpr (by have := mem_Icc.mp hj; omega)
        · intro j₁ hj₁ j₂ hj₂ h; have := mem_Icc.mp hj₁; have := mem_Icc.mp hj₂; omega
        · intro t ht; refine ⟨n + t, mem_Icc.mpr ⟨by omega, by have := mem_range.mp ht; omega⟩, by omega⟩
        · intro j hj; congr 2; have := mem_Icc.mp hj; exact_mod_cast (show j = n + (j - n) by omega)
      rw [← mul_sum, hbij]
      linarith [hgeom (m + 1 - n)]
    · have hemp : Icc n m = ∅ := Icc_eq_empty hle
      rw [hemp, sum_empty]; positivity
  rw [hstrat]
  calc _ ≤ ∑ j ∈ Icc n m, ((2 * s₀) * (∑ ω : SwitchCfg d l N,
          if len d l (permOf d l N ω) 0 = j then bernWeight d l N p ω else 0) + 2 * Real.exp (-(j : ℝ))) :=
        sum_le_sum hper_j
    _ = (2 * s₀) * (∑ j ∈ Icc n m, ∑ ω : SwitchCfg d l N,
          if len d l (permOf d l N ω) 0 = j then bernWeight d l N p ω else 0) +
        ∑ j ∈ Icc n m, 2 * Real.exp (-(j : ℝ)) := by rw [sum_add_distrib, ← mul_sum]
    _ ≤ (2 * s₀) * discAvg d l N β (fun σ => if n ≤ len d l σ 0 ∧ len d l σ 0 ≤ m then (1 : ℝ) else 0) +
        4 * Real.exp (-(n : ℝ)) := by rw [hdisc_strat]; linarith [hexp_geom]
    _ = _ := by dsimp only [s₀]; ring

open Classical in
/-- Section 15.10 eq (Q28): continuous-time nearest-neighbor directed first-hit tail bound
at `(x, x + eVecT dir)` for any `x : X d l`, `dir : Fin d`, `1 ≤ n`, `1 ≤ β`! -/
theorem prob_nn_firstHit_le_Q28 {d l n m : ℕ} {β : ℝ} (hβ1 : 1 ≤ β) (hn : 1 ≤ n)
    (x : X d l) (dir : Fin d) :
    avg d l β (fun σ => if hasFirstHit d l σ x (x + eVecT d (l + 3) dir) n m then (1 : ℝ) else 0) ≤
      (8 * (d : ℝ) + 2 / β) * avg d l β (fun σ => if n ≤ len d l σ 0 ∧ len d l σ 0 ≤ m then (1 : ℝ) else 0) +
      (4 / β) * Real.exp (-(n : ℝ)) := by
  have hβ0 : 0 ≤ β := by linarith
  have hβpos : 0 < β := by linarith
  -- Translate `(x, x + e_dir)` to `(0, e_dir)` via `avg_translate`:
  have htr : avg d l β (fun σ => if hasFirstHit d l σ x (x + eVecT d (l + 3) dir) n m then (1 : ℝ) else 0) =
      avg d l β (fun σ => if hasFirstHit d l σ 0 (eVecT d (l + 3) dir) n m then (1 : ℝ) else 0) := by
    rw [← avg_translate d l β x (fun σ => if hasFirstHit d l σ x (x + eVecT d (l + 3) dir) n m then (1 : ℝ) else 0)]
    apply congrArg (avg d l β); funext σ
    have hiff : hasFirstHit d l ((Equiv.addRight x) * σ * (Equiv.addRight x)⁻¹) x (x + eVecT d (l + 3) dir) n m ↔
        hasFirstHit d l σ 0 (eVecT d (l + 3) dir) n m := by
      have hiter : ∀ t : ℕ, (((Equiv.addRight x) * σ * (Equiv.addRight x)⁻¹ : Equiv.Perm (X d l)) : X d l → X d l)^[t] x =
          (σ : X d l → X d l)^[t] 0 + x := by
        intro t; induction t with
        | zero => simp
        | succ t ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
          simp [Equiv.Perm.mul_apply, Equiv.coe_addRight]
      constructor
      · rintro ⟨k, hnk, hkm, hk_eq, hk_min⟩
        refine ⟨k, hnk, hkm, ?_, fun r hr1 hr2 hhit => hk_min r hr1 hr2 (by rw [hiter r, hhit, add_comm])⟩
        rw [hiter k] at hk_eq
        exact add_right_cancel (b := x) (by simpa [add_comm] using hk_eq)
      · rintro ⟨k, hnk, hkm, hk_eq, hk_min⟩
        refine ⟨k, hnk, hkm, by rw [hiter k, hk_eq, add_comm], fun r hr1 hr2 hhit => ?_⟩
        rw [hiter r] at hhit
        exact hk_min r hr1 hr2 (add_right_cancel (b := x) (by simpa [add_comm] using hhit))
    by_cases h : hasFirstHit d l σ 0 (eVecT d (l + 3) dir) n m
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
  rw [htr]
  -- Pass from discrete Q28 to continuous time via `tendsto_discAvg_avg`:
  set f1 : Equiv.Perm (X d l) → ℝ := fun σ => if hasFirstHit d l σ 0 (eVecT d (l + 3) dir) n m then (1 : ℝ) else 0
  set f2 : Equiv.Perm (X d l) → ℝ := fun σ => if n ≤ len d l σ 0 ∧ len d l σ 0 ≤ m then (1 : ℝ) else 0
  have ht1 := tendsto_discAvg_avg d l β hβ0 f1
  have ht2 := tendsto_discAvg_avg d l β hβ0 f2
  have hinv0 : Filter.Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hL_lim : Filter.Tendsto (fun N : ℕ =>
      β * (discAvg d l N β f1 - (4 * (d : ℝ) + 1) * (β / (N : ℝ)) -
        8 * (d : ℝ) ^ 2 * (V d l : ℝ) * β ^ 2 / (N : ℝ))) Filter.atTop (nhds (β * avg d l β f1)) := by
    have hsub1 : Filter.Tendsto (fun N : ℕ => (4 * (d : ℝ) + 1) * (β / (N : ℝ))) Filter.atTop (nhds 0) := by
      have : (fun N : ℕ => (4 * (d : ℝ) + 1) * (β / (N : ℝ))) =
          fun (N : ℕ) => ((4 * (d : ℝ) + 1) * β) * (1 / (N : ℝ)) := by
        funext N; ring
      rw [this]; simpa using hinv0.const_mul ((4 * (d : ℝ) + 1) * β)
    have hsub2 : Filter.Tendsto (fun N : ℕ => 8 * (d : ℝ) ^ 2 * (V d l : ℝ) * β ^ 2 / (N : ℝ)) Filter.atTop (nhds 0) := by
      have : (fun N : ℕ => 8 * (d : ℝ) ^ 2 * (V d l : ℝ) * β ^ 2 / (N : ℝ)) =
          fun (N : ℕ) => (8 * (d : ℝ) ^ 2 * (V d l : ℝ) * β ^ 2) * (1 / (N : ℝ)) := by funext N; ring
      rw [this]; simpa using hinv0.const_mul (8 * (d : ℝ) ^ 2 * (V d l : ℝ) * β ^ 2)
    simpa using ((ht1.sub hsub1).sub hsub2).const_mul β
  have hR_lim : Filter.Tendsto (fun N : ℕ =>
      (8 * (d : ℝ) * β + 2) * discAvg d l N β f2 + 4 * Real.exp (-(n : ℝ))) Filter.atTop
      (nhds ((8 * (d : ℝ) * β + 2) * avg d l β f2 + 4 * Real.exp (-(n : ℝ)))) :=
    (ht2.const_mul _).add tendsto_const_nhds
  have hev : ∀ᶠ N : ℕ in Filter.atTop,
      β * (discAvg d l N β f1 - (4 * (d : ℝ) + 1) * (β / (N : ℝ)) -
        8 * (d : ℝ) ^ 2 * (V d l : ℝ) * β ^ 2 / (N : ℝ)) ≤
      (8 * (d : ℝ) * β + 2) * discAvg d l N β f2 + 4 * Real.exp (-(n : ℝ)) := by
    refine Filter.eventually_atTop.mpr ⟨Nat.ceil β + 1, fun N hN => ?_⟩
    have hN1 : 1 ≤ N := by omega
    have hβN : β ≤ (N : ℝ) := by
      have h1 : (Nat.ceil β : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show Nat.ceil β ≤ N by omega)
      linarith [Nat.le_ceil β]
    have hVpos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
    have h1 := discrete_Q28_lhs_lb (d := d) (l := l) (n := n) (m := m) hN1 hβ0 hβN dir
    have h2 := discrete_Q28_rhs_ub (d := d) (l := l) (n := n) (m := m) hN1 hβ0 hβN hn
    have h3 : (∑ ω : SwitchCfg d l N, if noDoubleHit d l N ω then
          bernWeight d l N (β / (N : ℝ)) ω * (∑ s : Fin N, ∑ x' : X d l,
            if ω s ((edgeEnum d l).symm (x', dir)) = true ∧
              hasFirstHit d l (permOf d l N (clearSwitch (shiftSlices d l N hN1 s.val ω) ⟨0, hN1⟩
                ((edgeEnum d l).symm (x', dir)))) x' (x' + eVecT d (l + 3) dir) n m
            then (1 : ℝ) else 0) else 0) ≤
        ∑ ω : SwitchCfg d l N, if noDoubleHit d l N ω then
          bernWeight d l N (β / (N : ℝ)) ω * ∑ u : X d l,
            (if n ≤ len d l (permOf d l N ω) u ∧ len d l (permOf d l N ω) u ≤ m then
              (activeSliceTouched d l N ω u (len d l (permOf d l N ω) u) : ℝ) / (len d l (permOf d l N ω) u : ℝ)
            else 0) else 0 := by
      apply sum_le_sum; intro ω _
      by_cases hnd : noDoubleHit d l N ω
      · rw [if_pos hnd, if_pos hnd]
        have hw : 0 ≤ bernWeight d l N (β / (N : ℝ)) ω := by
          unfold bernWeight; apply prod_nonneg; intro _ _; apply prod_nonneg; intro _ _
          split_ifs
          · exact div_nonneg hβ0 (Nat.cast_nonneg N)
          · have : β / (N : ℝ) ≤ 1 := (div_le_one (Nat.cast_pos.mpr hN1)).mpr hβN
            linarith
        exact mul_le_mul_of_nonneg_left (discrete_Q27_pointwise hN1 hn dir hnd) hw
      · rw [if_neg hnd, if_neg hnd]
    have hcomb : (V d l : ℝ) * (β * (discAvg d l N β f1 - (4 * (d : ℝ) + 1) * (β / (N : ℝ)) -
          8 * (d : ℝ) ^ 2 * (V d l : ℝ) * β ^ 2 / (N : ℝ))) ≤
        (V d l : ℝ) * ((8 * (d : ℝ) * β + 2) * discAvg d l N β f2 + 4 * Real.exp (-(n : ℝ))) := by
      have h1' : (V d l : ℝ) * (β * (discAvg d l N β f1 - (4 * (d : ℝ) + 1) * (β / (N : ℝ)) -
          8 * (d : ℝ) ^ 2 * (V d l : ℝ) * β ^ 2 / (N : ℝ))) =
          (V d l : ℝ) * β * (discAvg d l N β f1 - (4 * (d : ℝ) + 1) * (β / (N : ℝ)) -
          8 * (d : ℝ) ^ 2 * (V d l : ℝ) * β ^ 2 / (N : ℝ)) := by ring
      rw [h1']
      exact (h1.trans h3).trans h2
    exact le_of_mul_le_mul_left hcomb hVpos
  have hlim := le_of_tendsto_of_tendsto hL_lim hR_lim hev
  rw [← le_div_iff₀' hβpos] at hlim
  refine hlim.trans (le_of_eq ?_)
  field_simp [hβpos.ne']

open Classical in
/-- Reverse-direction nearest-neighbor directed first-hit tail `(x + eVecT dir → x)` by symmetry (`y - eVecT dir`). -/
theorem prob_nn_firstHit_rev_le_Q28 {d l n m : ℕ} {β : ℝ} (hβ1 : 1 ≤ β) (hn : 1 ≤ n)
    (x : X d l) (dir : Fin d) :
    avg d l β (fun σ => if hasFirstHit d l σ (x + eVecT d (l + 3) dir) x n m then (1 : ℝ) else 0) ≤
      (8 * (d : ℝ) + 2 / β) * avg d l β (fun σ => if n ≤ len d l σ 0 ∧ len d l σ 0 ≤ m then (1 : ℝ) else 0) +
      (4 / β) * Real.exp (-(n : ℝ)) := by
  -- Use `avg_inv` (time-reversal invariance of `avg d l β`: `σ ↦ σ⁻¹` reverses directed arcs!):
  have hrev_eq : avg d l β (fun σ => if hasFirstHit d l σ (x + eVecT d (l + 3) dir) x n m then (1 : ℝ) else 0) =
      avg d l β (fun σ => if hasFirstHit d l σ x (x + eVecT d (l + 3) dir) n m then (1 : ℝ) else 0) := by
    have hinv_avg : ∀ (f : Equiv.Perm (X d l) → ℝ), avg d l β (fun σ => f σ⁻¹) = avg d l β f := by
      intro f
      unfold avg; congr 1; apply tsum_congr; intro r; congr 1
      let revSeq : (Fin r → E d l) ≃ (Fin r → E d l) :=
        { toFun := fun e i => e (Fin.rev i)
          invFun := fun e i => e (Fin.rev i)
          left_inv := fun e => by funext i; simp
          right_inv := fun e => by funext i; simp }
      rw [← Equiv.sum_comp revSeq]
      apply sum_congr rfl; intro e _
      have hnet_inv : (net d l r (revSeq e))⁻¹ = net d l r e := by
        unfold net revSeq; simp only [Equiv.coe_fn_mk]
        have hstep_inv : ∀ a : E d l, (step d l a)⁻¹ = step d l a := fun a => Equiv.swap_inv _ _
        have hlist_inv : ∀ L : List (E d l), (L.map (step d l)).prod⁻¹ = ((L.reverse).map (step d l)).prod := by
          intro L; induction L with
          | nil => simp
          | cons a rest ih =>
            simp [List.map_cons, List.prod_cons, mul_inv_rev, ih, hstep_inv,
              List.reverse_cons, List.map_append, List.prod_append]
        have hcomp : ((List.finRange r).map (fun i => step d l (e (Fin.rev i)))) =
            (((List.finRange r).map (fun i => e (Fin.rev i))).map (step d l)) := by
          rw [List.map_map]; rfl
        have hcomp2 : ((List.finRange r).map (fun i => step d l (e i))) =
            (((List.finRange r).map e).map (step d l)) := by
          rw [List.map_map]; rfl
        rw [hcomp, hcomp2, hlist_inv]
        congr 2
        have hrev_fr : (List.finRange r).reverse = (List.finRange r).map Fin.rev := by
          apply List.ext_getElem
          · simp
          · intro i hi1 hi2
            simp only [List.getElem_reverse, List.getElem_map, List.getElem_finRange, List.length_finRange]
            ext; simp [Fin.rev]; omega
        rw [← List.map_reverse, hrev_fr]
        simp [List.map_map, Function.comp_def]
      dsimp only; rw [hnet_inv]
    rw [← hinv_avg]
    apply congrArg (avg d l β); funext σ
    have hiff : hasFirstHit d l σ⁻¹ (x + eVecT d (l + 3) dir) x n m ↔
        hasFirstHit d l σ x (x + eVecT d (l + 3) dir) n m := by
      set y := x + eVecT d (l + 3) dir
      have hiter_inv : ∀ (k : ℕ) (a b : X d l),
          ((σ⁻¹ : Equiv.Perm (X d l)) : X d l → X d l)^[k] a = b ↔ (σ : X d l → X d l)^[k] b = a := by
        intro k; induction k with
        | zero => intro a b; simp [eq_comm]
        | succ k ih =>
          intro a b
          rw [Function.iterate_succ_apply, Function.iterate_succ_apply', ih]
          constructor
          · intro h; rw [h]; exact Equiv.apply_symm_apply σ a
          · intro h; rw [← h]; exact (Equiv.symm_apply_apply σ _).symm
      constructor
      · rintro ⟨k, hnk, hkm, hk_eq, hk_min⟩
        refine ⟨k, hnk, hkm, (hiter_inv k y x).mp hk_eq, fun r hr1 hr2 hhit => ?_⟩
        exact hk_min r hr1 hr2 ((hiter_inv r y x).mpr hhit)
      · rintro ⟨k, hnk, hkm, hk_eq, hk_min⟩
        refine ⟨k, hnk, hkm, (hiter_inv k y x).mpr hk_eq, fun r hr1 hr2 hhit => ?_⟩
        exact hk_min r hr1 hr2 ((hiter_inv r y x).mp hhit)
    by_cases h : hasFirstHit d l σ x (x + eVecT d (l + 3) dir) n m
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
  rw [hrev_eq]
  exact prob_nn_firstHit_le_Q28 hβ1 hn x dir

end SliceExplorationAndQ28

end Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.NearestArcTail

