import Mathlib
import Conjectures.EdgePublic.TothExteriorMinorsAndNextPinKernel
import Conjectures.EdgePublic.TothOpenBridgeCommonLaw.DiscreteExposureBase

noncomputable section

namespace TothCapstone

open scoped BigOperators Classical
open Finset Matrix

section DiscreteExposure

variable (d L K : ℕ) [NeZero L]

/-! ## Section 4: Modular Helpers for the Conditional Next-Pin Kernel Identity -/

private lemma sum_bits_single_dep {m : ℕ} (prob : Fin m → ℝ) (r0 : Fin m) (f : Bool → ℝ) :
    (∑ ξ : Fin m → Bool, (∏ r : Fin m, if ξ r then prob r else 1 - prob r) * f (ξ r0)) =
      (1 - prob r0) * f false + prob r0 * f true := by
  have hsplit : ∀ ξ : Fin m → Bool,
      (∏ r : Fin m, if ξ r then prob r else 1 - prob r) * f (ξ r0) =
      ∏ r : Fin m, if r = r0 then (if ξ r then prob r else 1 - prob r) * f (ξ r)
        else (if ξ r then prob r else 1 - prob r) := fun ξ => by
    rw [← Finset.mul_prod_erase Finset.univ
        (fun r => if r = r0 then (if ξ r then prob r else 1 - prob r) * f (ξ r)
          else (if ξ r then prob r else 1 - prob r)) (Finset.mem_univ r0),
      ← Finset.mul_prod_erase Finset.univ
        (fun r => if ξ r then prob r else 1 - prob r) (Finset.mem_univ r0)]
    simp only [↓reduceIte]
    have hcongr : (∏ r ∈ Finset.univ.erase r0,
        if r = r0 then (if ξ r then prob r else 1 - prob r) * f (ξ r)
        else (if ξ r then prob r else 1 - prob r)) =
        ∏ r ∈ Finset.univ.erase r0, if ξ r then prob r else 1 - prob r :=
      Finset.prod_congr rfl fun r hr => by simp [(Finset.mem_erase.mp hr).1]
    rw [hcongr]; ring
  simp_rw [hsplit]
  rw [← Fintype.prod_sum (fun (r : Fin m) (b : Bool) =>
    if r = r0 then (if b then prob r else 1 - prob r) * f b else (if b then prob r else 1 - prob r))]
  rw [Finset.prod_eq_single r0]
  · simp [add_comm]
  · intro r _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ r0) h

private lemma sum_bits_const {m : ℕ} (prob : Fin m → ℝ) :
    (∑ ξ : Fin m → Bool, ∏ r : Fin m, if ξ r then prob r else 1 - prob r) = 1 := by
  rw [← Fintype.prod_sum (fun (r : Fin m) (b : Bool) => if b then prob r else 1 - prob r)]
  simp

private lemma matrix_finset_sum_apply {ι α β : Type*} (s : Finset ι)
    (f : ι → Matrix α β ℝ) (a : α) (b : β) :
    (∑ k ∈ s, f k) a b = ∑ k ∈ s, f k a b := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons k s hk ih => rw [Finset.sum_cons, Finset.sum_cons, Matrix.add_apply, ih]

private def resPermMat {p q m : ℕ} (net : (Fin m → Bool) → Equiv.Perm (Fin p ⊕ Fin q))
    (ξ : Fin m → Bool) : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ :=
  fun i j => if net ξ j = i then 1 else 0

private def resMass {m : ℕ} (prob : Fin m → ℝ) (ξ : Fin m → Bool) : ℝ :=
  ∏ r : Fin m, if ξ r then prob r else 1 - prob r

private def resGood {p q m : ℕ} (net : (Fin m → Bool) → Equiv.Perm (Fin p ⊕ Fin q))
    (ξ : Fin m → Bool) : Prop :=
  ∀ v : Fin p ⊕ Fin q, ∃ k ∈ Finset.range (p + q + 1), ∃ i : Fin p, ((fun z => net ξ z)^[k]) v = Sum.inl i

private def resHit {p q m : ℕ} (net : (Fin m → Bool) → Equiv.Perm (Fin p ⊕ Fin q))
    (ξ : Fin m → Bool) (j : Fin p) : ℕ :=
  ((List.range (p + q + 1)).filter (fun k => decide
    (0 < k ∧ ∃ i : Fin p, ((fun z => net ξ z)^[k]) (Sum.inl j) = Sum.inl i))).headD (p + q)

private def resS {p q m : ℕ} (net : (Fin m → Bool) → Equiv.Perm (Fin p ⊕ Fin q))
    (ξ : Fin m → Bool) : Matrix (Fin p) (Fin p) ℝ :=
  fun i j => if ((fun z => net ξ z)^[resHit net ξ j]) (Sum.inl j) = Sum.inl i then 1 else 0

private lemma ext_minors_wrapper {p q m : ℕ}
    (fixed : Fin m → Equiv.Perm (Fin p ⊕ Fin q))
    (a b : Fin m → Fin p ⊕ Fin q) (prob : Fin m → ℝ)
    (hne : ∀ j, a j ≠ b j) (hprob : ∀ j, 0 ≤ prob j ∧ prob j ≤ 1) :
    let net : (Fin m → Bool) → Equiv.Perm (Fin p ⊕ Fin q) := fun ξ =>
      ((List.finRange m).map (fun j => fixed j * (if ξ j then Equiv.swap (a j) (b j) else 1))).prod * 1
    let M : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ := ∑ ξ, resMass prob ξ • resPermMat net ξ
    let A : Matrix (Fin p) (Fin p) ℝ := fun i j => M (Sum.inl i) (Sum.inl j)
    let B : Matrix (Fin p) (Fin q) ℝ := fun i j => M (Sum.inl i) (Sum.inr j)
    let C : Matrix (Fin q) (Fin p) ℝ := fun i j => M (Sum.inr i) (Sum.inl j)
    let Q : Matrix (Fin q) (Fin q) ℝ := fun i j => M (Sum.inr i) (Sum.inr j)
    let H : Matrix (Fin p) (Fin p) ℝ := A + B * (1 - Q)⁻¹ * C
    let Z : ℝ := ∑ ξ, if resGood net ξ then resMass prob ξ else 0
    0 < Z →
      0 < Matrix.det (1 - Q) ∧
      ∀ i j, (∑ ξ, (if resGood net ξ then resMass prob ξ / Z else 0) * resS net ξ i j) = H i j := by
  intro net M A B C Q H Z hZ
  have hExt := (Conjectures.EdgePublic.TothExteriorMinorsAndNextPinKernel
    p q m fixed 1 a b prob hne hprob).2.2
  dsimp only at hExt
  have hZeq : ∀ (inst : ∀ ω : Fin m → Bool, Decidable
      (∀ v : Fin p ⊕ Fin q, ∃ k ∈ Finset.range (p + q + 1), ∃ i : Fin p, ((fun z => net ω z)^[k]) v = Sum.inl i)),
      Z = ∑ ω : Fin m → Bool,
        @ite ℝ _ (inst ω) (∏ j : Fin m, if ω j then prob j else 1 - prob j) 0 := fun inst => by
    refine Finset.sum_congr rfl fun ω _ => ?_
    unfold resGood resMass
    by_cases h : ∀ v : Fin p ⊕ Fin q, ∃ k ∈ Finset.range (p + q + 1), ∃ i : Fin p, ((fun z => net ω z)^[k]) v = Sum.inl i
    · simp only [eq_true h, ite_true]
    · simp only [eq_false h, ite_false]
  obtain ⟨_, hdet, _, _, hmean, _⟩ := hExt ((hZeq _).symm ▸ hZ)
  refine ⟨hdet, fun i j => ?_⟩
  have hEntry := congr_fun (congr_fun hmean i) j
  rw [matrix_finset_sum_apply] at hEntry
  have hEntry' : (∑ ω : Fin m → Bool,
      ((if resGood net ω then resMass prob ω / Z else 0) • resS net ω) i j) = H i j := by
    refine Eq.trans ?_ hEntry
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul]
    congr 1
    unfold resGood resMass
    rw [← hZeq _]
    dsimp only [net]
    by_cases h : ∀ v : Fin p ⊕ Fin q, ∃ k ∈ Finset.range (p + q + 1), ∃ i : Fin p,
        ((fun z => (((List.finRange m).map (fun j => fixed j * (if ω j then Equiv.swap (a j) (b j) else 1))).prod * 1) z)^[k]) v = Sum.inl i
    · simp only [eq_true h, ite_true]
    · simp only [eq_false h, ite_false]
  simpa only [Matrix.smul_apply, smul_eq_mul] using hEntry'

/-- Directed first-return event from `x` to `y` in `T` before hitting any soft pin. -/
def torusHitsPair (hd : 0 < d) (ω : Cfg d L K) (T : Finset (Tor d L)) (x y : Tor d L) : Prop :=
  ∃ i : ℕ, (torusPerm d L K hd ω.1)^[i + 1] x = y ∧
    (∀ j : ℕ, j < i → (torusPerm d L K hd ω.1)^[j + 1] x ∉ T) ∧
    (∀ j : ℕ, j ≤ i → ω.2 ((torusPerm d L K hd ω.1)^[j + 1] x) = false)

lemma netNextPin_eq_testPin_iff (hd : 0 < d) (hL : 2 ≤ L) (T : Finset (Tor d L))
    (ω : Cfg d L K) {x y : Tor d L} (hx : x ∈ T) (hy : y ∈ T) :
    netNextPin d L K hd T (cfgEquiv d L K ω) (vEquiv d L K (Sum.inl (0, x))) =
      vEquiv d L K (Sum.inl (0, y)) ↔ torusHitsPair d L K hd ω T x y := by
  have hrev : ∀ y' ∈ T, torusHitsPair d L K hd ω T x y' →
      netNextPin d L K hd T (cfgEquiv d L K ω) (vEquiv d L K (Sum.inl (0, x))) =
        vEquiv d L K (Sum.inl (0, y')) := by
    intro y' hy' ⟨i, hiy', hnotT, hpins⟩
    have hxP : vEquiv d L K (Sum.inl (0, x)) ∈ allPins d L K T :=
      testPins_subset_allPins d L K T (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    obtain ⟨hpos, hmem, hmin⟩ := netHit_spec d L K hd T (cfgEquiv d L K ω) _ hxP
    set step := nS d L K + 1
    have hstep_pos : 0 < step := Nat.succ_pos _
    have hland_i : (netPerm d L K hd (cfgEquiv d L K ω))^[(i + 1) * step]
        (vEquiv d L K (Sum.inl (0, x))) = vEquiv d L K (Sum.inl (0, y')) := by
      rw [netPerm_iter_cycles d L K hd hL ω x (i + 1) (fun j hj => hpins j (by omega)), hiy']
    have hhit_le : netHit d L K hd T (cfgEquiv d L K ω) (vEquiv d L K (Sum.inl (0, x))) ≤
        (i + 1) * step := by
      by_contra hgt; push Not at hgt
      refine hmin ((i + 1) * step) (by positivity) hgt ?_
      change (netPerm d L K hd (cfgEquiv d L K ω))^[(i + 1) * step]
        (vEquiv d L K (Sum.inl (0, x))) ∈ allPins d L K T
      rw [hland_i]
      exact (mem_allPins_layer_iff d L K T 0 y').mpr ⟨rfl, hy'⟩
    have hhit_eq : netHit d L K hd T (cfgEquiv d L K ω) (vEquiv d L K (Sum.inl (0, x))) =
        (i + 1) * step := by
      by_contra hne
      have hlt : netHit d L K hd T (cfgEquiv d L K ω) (vEquiv d L K (Sum.inl (0, x))) <
          (i + 1) * step := lt_of_le_of_ne hhit_le hne
      set H := netHit d L K hd T (cfgEquiv d L K ω) (vEquiv d L K (Sum.inl (0, x)))
      set qm := H / step
      set rm := H % step
      have hdiv : qm * step + rm = H := by rw [mul_comm]; exact Nat.div_add_mod H step
      have hrm_lt : rm < step := Nat.mod_lt H hstep_pos
      have hqm_le : qm ≤ i := by
        have h1 : qm * step < (i + 1) * step :=
          lt_of_le_of_lt (Nat.le_add_right _ rm) (hdiv.symm ▸ hlt)
        have h2 : qm < i + 1 := Nat.lt_of_mul_lt_mul_right h1
        omega
      have hprev : ∀ j < qm, ω.2 ((torusPerm d L K hd ω.1)^[j + 1] x) = false :=
        fun j hj => hpins j (by omega)
      by_cases hrm0 : rm = 0
      · have hqm_pos : 0 < qm := Nat.pos_of_ne_zero fun hqm0 => by
          rw [hqm0, hrm0, zero_mul, add_zero] at hdiv
          exact hpos.ne hdiv
        have hH_eq : H = qm * step := by rw [← hdiv, hrm0, add_zero]
        have hcur : (netPerm d L K hd (cfgEquiv d L K ω))^[H] (vEquiv d L K (Sum.inl (0, x))) =
            vEquiv d L K (Sum.inl (0, (torusPerm d L K hd ω.1)^[qm] x)) := by
          rw [hH_eq]; exact netPerm_iter_cycles d L K hd hL ω x qm hprev
        rw [hcur, mem_allPins_layer_iff] at hmem
        have hqm_sub : (qm - 1) + 1 = qm := by omega
        exact hnotT (qm - 1) (by omega) (hqm_sub.symm ▸ hmem.2)
      · have hrm_pos : 0 < rm := Nat.pos_of_ne_zero hrm0
        have hrm_le : rm ≤ nS d L K := by omega
        have hnotP : (netPerm d L K hd (cfgEquiv d L K ω))^[H]
            (vEquiv d L K (Sum.inl (0, x))) ∉ allPins d L K T := by
          rw [← hdiv, add_comm, Function.iterate_add_apply,
            netPerm_iter_cycles d L K hd hL ω x qm hprev]
          have hlay := netPerm_iterate_layers d L K hd hL ω (a := 0) (r := rm) (by omega)
            ((torusPerm d L K hd ω.1)^[qm] x)
          simp only [zero_add] at hlay
          have h0 : (⟨0, Nat.zero_lt_succ _⟩ : Fin (nS d L K + 1)) = 0 := rfl
          rw [h0] at hlay
          rw [hlay, mem_allPins_layer_iff]
          rintro ⟨hzero, _⟩
          have : rm = 0 := congr_arg Fin.val hzero
          exact hrm0 this
        exact hnotP hmem
    unfold netNextPin
    change (netPerm d L K hd (cfgEquiv d L K ω))^[netHit d L K hd T (cfgEquiv d L K ω) _] _ = _
    rw [hhit_eq, hland_i]
  constructor
  · intro heq
    have hmem_test : netNextPin d L K hd T (cfgEquiv d L K ω) (vEquiv d L K (Sum.inl (0, x))) ∈
        testPins d L K T := by
      rw [heq]; exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
    have hx_hits := (netNextPin_mem_testPins_iff d L K hd hL T ω hx).mp hmem_test
    rcases (Finset.mem_filter.mp hx_hits).2 with ⟨i, hiT, hpins⟩
    have hex : ∃ m : ℕ, (torusPerm d L K hd ω.1)^[m + 1] x ∈ T := ⟨i, hiT⟩
    let i₀ := Nat.find hex
    have hi₀_T : (torusPerm d L K hd ω.1)^[i₀ + 1] x ∈ T := Nat.find_spec hex
    have hi₀_le : i₀ ≤ i := Nat.find_min' hex hiT
    have hpair0 : torusHitsPair d L K hd ω T x ((torusPerm d L K hd ω.1)^[i₀ + 1] x) :=
      ⟨i₀, rfl, fun j hj => Nat.find_min hex hj, fun j hj => hpins j (hj.trans hi₀_le)⟩
    have hnext0 := hrev _ hi₀_T hpair0
    have hy_eq : (torusPerm d L K hd ω.1)^[i₀ + 1] x = y := by
      have h1 := (vEquiv d L K).injective (hnext0.symm.trans heq)
      injection h1 with h2
      exact congr_arg Prod.snd h2
    exact hy_eq ▸ hpair0
  · exact hrev y hy

/-- Helper 1 (generalized): For any target subset `S_dst ⊆ T`, the Schur complement column sums
`∑ i ∈ TinP_dst, HU i j` equal `(Uᵀ f_S) x` for a harmonic function `f_S` with `f_S|_T = 1_{S_dst}`. -/
private lemma schur_sub_eq_inner
    (hd : 0 < d) (hL : 2 ≤ L) (hK : 0 < K) {pE q : ℝ}
    (T S_dst : Finset (Tor d L)) (_hS_sub : S_dst ⊆ T) (ω₀ : Cfg d L K)
    {pCnt qCnt : ℕ}
    (Hvert : Finset (Fin (nVert d L K)))
    (hHvert_eq : Hvert = Finset.univ \ blockedV d L K hd T (cfgEquiv d L K ω₀))
    (eP : {z // z ∈ allPins d L K T} ≃ Fin pCnt)
    (eQ : {z // z ∈ Hvert \ allPins d L K T} ≃ Fin qCnt)
    (eV : {z // z ∈ Hvert} ≃ Fin pCnt ⊕ Fin qCnt)
    (heV_P : ∀ (z : {z // z ∈ Hvert}) (hz : z.1 ∈ allPins d L K T),
      eV z = Sum.inl (eP ⟨z.1, hz⟩))
    (heV_Q : ∀ (z : {z // z ∈ Hvert}) (hz : z.1 ∉ allPins d L K T),
      eV z = Sum.inr (eQ ⟨z.1, Finset.mem_sdiff.mpr ⟨z.2, hz⟩⟩))
    (MU : Matrix (Fin pCnt ⊕ Fin qCnt) (Fin pCnt ⊕ Fin qCnt) ℝ)
    (hdetQ_pos : 0 < Matrix.det ((1 : Matrix (Fin qCnt) (Fin qCnt) ℝ) -
      Matrix.of (fun i j => MU (Sum.inr i) (Sum.inr j))))
    (hMU_layer : ∀ (ℓ : Fin (nS d L K)) (x : Tor d L)
      (hxH : vEquiv d L K (Sum.inl (⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩, x)) ∈ Hvert)
      (u : Fin pCnt ⊕ Fin qCnt),
      MU u (eV ⟨vEquiv d L K (Sum.inl (⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩, x)), hxH⟩) =
      match (vEquiv d L K).symm (eV.symm u).1 with
      | Sum.inl (ℓ', y) =>
          if ℓ'.val = ℓ.val + 1 then layerMat d L K hd pE T ω₀ ℓ y x else 0
      | Sum.inr _ => 0)
    (hMU_seam : ∀ (x : Tor d L)
      (hxH : vEquiv d L K (Sum.inl (Fin.last (nS d L K), x)) ∈ Hvert)
      (u : Fin pCnt ⊕ Fin qCnt),
      MU u (eV ⟨vEquiv d L K (Sum.inl (Fin.last (nS d L K), x)), hxH⟩) =
      if (eV.symm u).1 = vEquiv d L K (Sum.inl (0, x)) then 1 - q
      else if (eV.symm u).1 = vEquiv d L K (Sum.inr x) then q else 0) :
    let AU : Matrix (Fin pCnt) (Fin pCnt) ℝ := fun i j => MU (Sum.inl i) (Sum.inl j)
    let BU : Matrix (Fin pCnt) (Fin qCnt) ℝ := fun i j => MU (Sum.inl i) (Sum.inr j)
    let CU : Matrix (Fin qCnt) (Fin pCnt) ℝ := fun i j => MU (Sum.inr i) (Sum.inl j)
    let QU : Matrix (Fin qCnt) (Fin qCnt) ℝ := fun i j => MU (Sum.inr i) (Sum.inr j)
    let HU : Matrix (Fin pCnt) (Fin pCnt) ℝ := AU + BU * (1 - QU)⁻¹ * CU
    let TinP_dst : Finset (Fin pCnt) := Finset.univ.filter (fun i => (eP.symm i).1 ∈ testPins d L K S_dst)
    ∃ f_S : Tor d L → ℝ,
      (∀ x ∈ T, f_S x = if x ∈ S_dst then 1 else 0) ∧
      (∀ x, x ∉ T → f_S x = ((Umat d L K hd pE q T ω₀).transpose.mulVec f_S) x) ∧
      (∀ (x : Tor d L) (_hxT : x ∈ T) (jx : Fin pCnt),
        (eP.symm jx).1 = vEquiv d L K (Sum.inl (0, x)) →
        (∑ i ∈ TinP_dst, HU i jx) = ((Umat d L K hd pE q T ω₀).transpose.mulVec f_S) x) := by
  intro AU BU CU QU HU TinP_dst
  have hP_sub_H : allPins d L K T ⊆ Hvert := by
    rw [hHvert_eq]; intro z hz
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hB =>
      Finset.disjoint_left.mp (blockedV_disjoint_allPins d L K hd T _) hB hz⟩
  let wTilde : Fin pCnt ⊕ Fin qCnt → ℝ := fun u =>
    match u with
    | Sum.inl i => if i ∈ TinP_dst then 1 else 0
    | Sum.inr j => ∑ i ∈ TinP_dst, (BU * (1 - QU)⁻¹) i j
  have hQ_inv_eq : BU * (1 - QU)⁻¹ = BU + BU * (1 - QU)⁻¹ * QU := by
    have hunit : IsUnit (1 - QU).det := isUnit_iff_ne_zero.mpr hdetQ_pos.ne'
    have hmul : (1 - QU)⁻¹ * (1 - QU) = 1 := Matrix.nonsing_inv_mul (1 - QU) hunit
    have h1 : BU * (1 - QU)⁻¹ * (1 - QU) = BU := by rw [Matrix.mul_assoc, hmul, Matrix.mul_one]
    rw [Matrix.mul_sub, Matrix.mul_one] at h1
    exact eq_add_of_sub_eq h1
  have hwTilde_Q : ∀ j : Fin qCnt,
      wTilde (Sum.inr j) = ∑ u : Fin pCnt ⊕ Fin qCnt, wTilde u * MU u (Sum.inr j) := by
    intro j
    rw [Fintype.sum_sum_type]
    have hleft : (∑ i : Fin pCnt, wTilde (Sum.inl i) * MU (Sum.inl i) (Sum.inr j)) =
        ∑ i ∈ TinP_dst, BU i j := by
      simp only [wTilde, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
      rfl
    have hright : (∑ k : Fin qCnt, wTilde (Sum.inr k) * MU (Sum.inr k) (Sum.inr j)) =
        ∑ i ∈ TinP_dst, (BU * (1 - QU)⁻¹ * QU) i j := by
      simp only [wTilde, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_apply]
    rw [hleft, hright, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := congr_fun (congr_fun hQ_inv_eq i) j
    simpa [Matrix.add_apply] using this
  have hwTilde_P : ∀ j : Fin pCnt,
      (∑ i ∈ TinP_dst, HU i j) = ∑ u : Fin pCnt ⊕ Fin qCnt, wTilde u * MU u (Sum.inl j) := by
    intro j
    rw [Fintype.sum_sum_type]
    have hleft : (∑ i : Fin pCnt, wTilde (Sum.inl i) * MU (Sum.inl i) (Sum.inl j)) =
        ∑ i ∈ TinP_dst, AU i j := by
      simp only [wTilde, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
      rfl
    have hright : (∑ k : Fin qCnt, wTilde (Sum.inr k) * MU (Sum.inr k) (Sum.inl j)) =
        ∑ i ∈ TinP_dst, (BU * (1 - QU)⁻¹ * CU) i j := by
      simp only [wTilde, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_apply]
    rw [hleft, hright, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => rfl
  let Wlay : Fin (nS d L K + 1) → Tor d L → ℝ := fun ℓ x =>
    if hx : vEquiv d L K (Sum.inl (ℓ, x)) ∈ Hvert then
      wTilde (eV ⟨vEquiv d L K (Sum.inl (ℓ, x)), hx⟩)
    else 0
  have hW_step_sum : ∀ (ℓ : Fin (nS d L K)) (x : Tor d L)
      (hxH : vEquiv d L K (Sum.inl (⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩, x)) ∈ Hvert),
      (∑ u : Fin pCnt ⊕ Fin qCnt, wTilde u *
        MU u (eV ⟨vEquiv d L K (Sum.inl (⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩, x)), hxH⟩)) =
      ((layerMat d L K hd pE T ω₀ ℓ).transpose.mulVec
        (Wlay ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩)) x := by
    intro ℓ x hxH
    simp_rw [hMU_layer ℓ x hxH]
    rw [← eV.sum_comp]
    simp only [Equiv.symm_apply_apply]
    have hsum_all : (∑ z : {z // z ∈ Hvert}, wTilde (eV z) *
        match (vEquiv d L K).symm z.1 with
        | Sum.inl (ℓ', y) => if ℓ'.val = ℓ.val + 1 then layerMat d L K hd pE T ω₀ ℓ y x else 0
        | Sum.inr _ => 0) =
      ∑ y : Tor d L, Wlay ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ y * layerMat d L K hd pE T ω₀ ℓ y x := by
      let S1 : Finset {z // z ∈ Hvert} := Finset.univ.filter (fun z =>
        ∃ y : Tor d L, z.1 = vEquiv d L K (Sum.inl (⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩, y)))
      have hLHS_S1 : (∑ z : {z // z ∈ Hvert}, wTilde (eV z) *
          match (vEquiv d L K).symm z.1 with
          | Sum.inl (ℓ', y) => if ℓ'.val = ℓ.val + 1 then layerMat d L K hd pE T ω₀ ℓ y x else 0
          | Sum.inr _ => 0) =
        ∑ z ∈ S1, wTilde (eV z) *
          match (vEquiv d L K).symm z.1 with
          | Sum.inl (ℓ', y) => if ℓ'.val = ℓ.val + 1 then layerMat d L K hd pE T ω₀ ℓ y x else 0
          | Sum.inr _ => 0 := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
        cases hv : (vEquiv d L K).symm z.1 with
        | inr _ => simp
        | inl p =>
          rcases p with ⟨ℓ', y⟩
          by_cases hℓ' : ℓ'.val = ℓ.val + 1
          · exfalso; apply hz
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, ?_⟩
            have hfin : ℓ' = ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ := Fin.ext hℓ'
            rw [← hfin, ← hv, Equiv.apply_symm_apply]
          · simp [hℓ']
      rw [hLHS_S1]
      let S2 : Finset (Tor d L) := Finset.univ.filter (fun y =>
        vEquiv d L K (Sum.inl (⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩, y)) ∈ Hvert)
      have hRHS_S2 : (∑ y : Tor d L, Wlay ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ y *
            layerMat d L K hd pE T ω₀ ℓ y x) =
          ∑ y ∈ S2, Wlay ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ y * layerMat d L K hd pE T ω₀ ℓ y x := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
        have hy_notH : vEquiv d L K (Sum.inl (⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩, y)) ∉ Hvert := by
          simpa [S2] using hy
        simp [Wlay, hy_notH]
      rw [hRHS_S2]
      refine Finset.sum_nbij'
        (fun z => match (vEquiv d L K).symm z.1 with | Sum.inl p => p.2 | Sum.inr v => v)
        (fun y => if hy : vEquiv d L K (Sum.inl (⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩, y)) ∈ Hvert
          then ⟨vEquiv d L K (Sum.inl (⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩, y)), hy⟩
          else ⟨vEquiv d L K (Sum.inl (⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩, x)), hxH⟩)
        ?_ ?_ ?_ ?_ ?_
      · intro z hz
        rcases (Finset.mem_filter.mp hz).2 with ⟨y, hyEq⟩
        have hyH : vEquiv d L K (Sum.inl (⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩, y)) ∈ Hvert :=
          hyEq ▸ z.2
        simp [S2, hyEq, hyH]
      · intro y hy
        have hyH : vEquiv d L K (Sum.inl (⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩, y)) ∈ Hvert :=
          (Finset.mem_filter.mp hy).2
        simp [S1, hyH]
      · intro z hz
        rcases (Finset.mem_filter.mp hz).2 with ⟨y, hyEq⟩
        have hyH : vEquiv d L K (Sum.inl (⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩, y)) ∈ Hvert :=
          hyEq ▸ z.2
        apply Subtype.ext; simp [hyEq, hyH]
      · intro y hy
        have hyH : vEquiv d L K (Sum.inl (⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩, y)) ∈ Hvert :=
          (Finset.mem_filter.mp hy).2
        simp [hyH]
      · intro z hz
        rcases (Finset.mem_filter.mp hz).2 with ⟨y, hyEq⟩
        have hyH : vEquiv d L K (Sum.inl (⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩, y)) ∈ Hvert :=
          hyEq ▸ z.2
        have hz_eq : z = ⟨vEquiv d L K (Sum.inl (⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩, y)), hyH⟩ :=
          Subtype.ext hyEq
        subst hz_eq
        simp [Wlay, hyH]
    rw [hsum_all]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun y _ => mul_comm _ _
  have hns_pos : 0 < nS d L K := nS_pos d L K hd hK
  have hW_seam : Wlay (Fin.last (nS d L K)) = (1 - q) • Wlay 0 := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hxH : vEquiv d L K (Sum.inl (Fin.last (nS d L K), x)) ∈ Hvert
    · have hxH0 : vEquiv d L K (Sum.inl (0, x)) ∈ Hvert := by
        rw [hHvert_eq] at hxH ⊢
        have hnotB : x ∉ blockedAt d L K hd T ω₀ (Fin.last (nS d L K)) := fun hB =>
          (Finset.mem_sdiff.mp hxH).2 (Finset.mem_filter.mp hB).2
        rw [blockedAt_last_eq_zero d L K hd hL T ω₀] at hnotB
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hB =>
          hnotB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩)⟩
      have hnotP : vEquiv d L K (Sum.inl (Fin.last (nS d L K), x)) ∉ allPins d L K T := by
        rw [mem_allPins_layer_iff]
        rintro ⟨h0, _⟩
        have := congr_arg Fin.val h0
        simp [Fin.val_last] at this
        omega
      have heV_eq := heV_Q ⟨vEquiv d L K (Sum.inl (Fin.last (nS d L K), x)), hxH⟩ hnotP
      simp only [Wlay, hxH, hxH0, ↓reduceDIte]
      rw [heV_eq, hwTilde_Q, ← heV_eq]
      simp_rw [hMU_seam x hxH]
      rw [← eV.sum_comp]
      have hauxP : vEquiv d L K (Sum.inr x) ∈ allPins d L K T :=
        Finset.subset_union_left ((mem_auxPins_iff d L K _).mpr ⟨x, rfl⟩)
      have hauxH : vEquiv d L K (Sum.inr x) ∈ Hvert := hP_sub_H hauxP
      have haux_w : wTilde (eV ⟨vEquiv d L K (Sum.inr x), hauxH⟩) = 0 := by
        rw [heV_P ⟨vEquiv d L K (Sum.inr x), hauxH⟩ hauxP]
        have hnotS : vEquiv d L K (Sum.inr x) ∉ testPins d L K S_dst :=
          Finset.disjoint_left.mp (disjoint_auxPins_testPins d L K S_dst)
            ((mem_auxPins_iff d L K _).mpr ⟨x, rfl⟩)
        have hnotTinP : eP ⟨vEquiv d L K (Sum.inr x), hauxP⟩ ∉ TinP_dst := by
          simp [TinP_dst, hnotS]
        simp [wTilde, hnotTinP]
      rw [Finset.sum_eq_single (⟨vEquiv d L K (Sum.inl (0, x)), hxH0⟩ : {z // z ∈ Hvert})]
      · simp; ring
      · intro z _ hne
        have hne1 : z.1 ≠ vEquiv d L K (Sum.inl (0, x)) := fun h => hne (Subtype.ext h)
        by_cases h2 : z.1 = vEquiv d L K (Sum.inr x)
        · have hz_eq : z = ⟨vEquiv d L K (Sum.inr x), hauxH⟩ := Subtype.ext h2
          rw [hz_eq, haux_w, zero_mul]
        · simp [hne1, h2]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hxH0 : vEquiv d L K (Sum.inl (0, x)) ∉ Hvert := by
        intro h0
        apply hxH
        rw [hHvert_eq] at h0 ⊢
        have hnotB : x ∉ blockedAt d L K hd T ω₀ 0 := fun hB =>
          (Finset.mem_sdiff.mp h0).2 (Finset.mem_filter.mp hB).2
        rw [← blockedAt_last_eq_zero d L K hd hL T ω₀] at hnotB
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hB =>
          hnotB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩)⟩
      simp [Wlay, hxH, hxH0]
  have hW_back : ∀ (ℓ : Fin (nS d L K)), 0 < ℓ.val →
      Wlay ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ =
      (layerMat d L K hd pE T ω₀ ℓ).transpose.mulVec
        (Wlay ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩) := by
    intro ℓ hℓ0
    funext x
    by_cases hxH : vEquiv d L K (Sum.inl (⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩, x)) ∈ Hvert
    · have hnotP : vEquiv d L K (Sum.inl (⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩, x)) ∉ allPins d L K T := by
        rw [mem_allPins_layer_iff]
        rintro ⟨h0, _⟩
        have := congr_arg Fin.val h0
        simp at this; omega
      have heV_eq := heV_Q ⟨vEquiv d L K (Sum.inl (⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩, x)), hxH⟩ hnotP
      simp only [Wlay, hxH, ↓reduceDIte]
      rw [heV_eq, hwTilde_Q, ← heV_eq]
      exact hW_step_sum ℓ x hxH
    · simp only [Wlay, hxH, ↓reduceDIte]
      symm
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases hyH : vEquiv d L K (Sum.inl (⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩, y)) ∈ Hvert
      · rw [hHvert_eq] at hxH hyH
        have hxB : x ∈ blockedAt d L K hd T ω₀ ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          by_contra hnot; exact hxH (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
        have hy_notB : y ∉ blockedAt d L K hd T ω₀ ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ := fun hB =>
          (Finset.mem_sdiff.mp hyH).2 (Finset.mem_filter.mp hB).2
        rw [layerMat_block_diag d L K hd hL pE T ω₀ ℓ y x (Or.inl ⟨hxB, hy_notB⟩), zero_mul]
      · simp [hyH]
  have hW_tail : ∀ r : ℕ, r ≤ nS d L K - 1 →
      Wlay ⟨nS d L K - r, by omega⟩ =
      (matRange d L K hd pE T ω₀ (nS d L K - r) (nS d L K)).transpose.mulVec
        ((1 - q) • Wlay 0) := by
    intro r
    induction r with
    | zero =>
      intro _
      simp only [Nat.sub_zero, matRange_self, Matrix.transpose_one, Matrix.one_mulVec]
      exact hW_seam
    | succ r ih =>
      intro hr
      set a := nS d L K - (r + 1)
      have ha_pos : 0 < a := by omega
      have ha_lt : a < nS d L K := by omega
      have ha1 : a + 1 = nS d L K - r := by omega
      have h1 := hW_back ⟨a, ha_lt⟩ ha_pos
      have h2 := ih (by omega)
      have hfin_eq : (⟨a + 1, Nat.succ_lt_succ ha_lt⟩ : Fin (nS d L K + 1)) =
          ⟨nS d L K - r, by omega⟩ := Fin.ext ha1
      rw [hfin_eq, h2] at h1
      rw [h1, Matrix.mulVec_mulVec, ← Matrix.transpose_mul]
      congr 2
      have hmul := matRange_mul d L K hd pE T ω₀ (a := a) (b := a + 1) (c := nS d L K)
        (by omega) (by omega) le_rfl
      have hstep : matRange d L K hd pE T ω₀ a (a + 1) = layerMat d L K hd pE T ω₀ ⟨a, ha_lt⟩ := by
        rw [matRange_succ d L K hd pE T ω₀ le_rfl ha_lt, matRange_self, Matrix.mul_one]
      rw [hstep, ha1] at hmul
      exact hmul
  have hW1 : Wlay ⟨1, by omega⟩ =
      (matRange d L K hd pE T ω₀ 1 (nS d L K)).transpose.mulVec ((1 - q) • Wlay 0) := by
    have h := hW_tail (nS d L K - 1) le_rfl
    have hsub : nS d L K - (nS d L K - 1) = 1 := by omega
    convert h using 2 <;> simp [hsub]
  have hlayer0_mul : ∀ x : Tor d L,
      ((layerMat d L K hd pE T ω₀ ⟨0, hns_pos⟩).transpose.mulVec (Wlay ⟨1, by omega⟩)) x =
      ((Umat d L K hd pE q T ω₀).transpose.mulVec (Wlay 0)) x := by
    intro x
    rw [hW1, Matrix.mulVec_mulVec, ← Matrix.transpose_mul]
    have hmul := matRange_mul d L K hd pE T ω₀ (a := 0) (b := 1) (c := nS d L K)
      (Nat.zero_le _) (by omega) le_rfl
    have hstep : matRange d L K hd pE T ω₀ 0 1 = layerMat d L K hd pE T ω₀ ⟨0, hns_pos⟩ := by
      rw [matRange_succ d L K hd pE T ω₀ le_rfl hns_pos, matRange_self, Matrix.mul_one]
    rw [hstep] at hmul
    rw [hmul, Matrix.mulVec_smul]
    simp [Umat, cycleMat, Matrix.transpose_smul, Matrix.smul_mulVec]
  refine ⟨Wlay 0, ?_, ?_, ?_⟩
  · intro x hxT
    have hxP : vEquiv d L K (Sum.inl (0, x)) ∈ allPins d L K T :=
      (mem_allPins_layer_iff d L K T 0 x).mpr ⟨rfl, hxT⟩
    have hxH : vEquiv d L K (Sum.inl (0, x)) ∈ Hvert := hP_sub_H hxP
    simp only [Wlay, hxH, ↓reduceDIte]
    rw [heV_P ⟨vEquiv d L K (Sum.inl (0, x)), hxH⟩ hxP]
    have hiff : eP ⟨vEquiv d L K (Sum.inl (0, x)), hxP⟩ ∈ TinP_dst ↔ x ∈ S_dst := by
      simp only [TinP_dst, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply,
        testPins, Finset.mem_image]
      constructor
      · rintro ⟨z, hzS, hzEq⟩
        have h1 := (vEquiv d L K).injective hzEq
        injection h1 with h2
        have hzx : z = x := congr_arg Prod.snd h2
        exact hzx ▸ hzS
      · intro hxS; exact ⟨x, hxS, rfl⟩
    simp only [wTilde, hiff]
  · intro x hxT
    rw [← hlayer0_mul x]
    by_cases hxH : vEquiv d L K (Sum.inl (0, x)) ∈ Hvert
    · have hnotP : vEquiv d L K (Sum.inl (0, x)) ∉ allPins d L K T := by
        rw [mem_allPins_layer_iff]; rintro ⟨_, h⟩; exact hxT h
      have heV_eq := heV_Q ⟨vEquiv d L K (Sum.inl (0, x)), hxH⟩ hnotP
      simp only [Wlay, hxH, ↓reduceDIte]
      rw [heV_eq, hwTilde_Q, ← heV_eq]
      exact hW_step_sum ⟨0, hns_pos⟩ x hxH
    · simp only [Wlay, hxH, ↓reduceDIte]
      symm
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases hyH : vEquiv d L K (Sum.inl (⟨1, by omega⟩, y)) ∈ Hvert
      · rw [hHvert_eq] at hxH hyH
        have hxB : x ∈ blockedAt d L K hd T ω₀ 0 := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          by_contra hnot; exact hxH (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
        have hy_notB : y ∉ blockedAt d L K hd T ω₀ ⟨1, by omega⟩ := fun hB =>
          (Finset.mem_sdiff.mp hyH).2 (Finset.mem_filter.mp hB).2
        rw [layerMat_block_diag d L K hd hL pE T ω₀ ⟨0, hns_pos⟩ y x (Or.inl ⟨hxB, hy_notB⟩), zero_mul]
      · simp [hyH]
  · intro x hxT jx hjx
    have hxP : vEquiv d L K (Sum.inl (0, x)) ∈ allPins d L K T :=
      (mem_allPins_layer_iff d L K T 0 x).mpr ⟨rfl, hxT⟩
    have hxH : vEquiv d L K (Sum.inl (0, x)) ∈ Hvert := hP_sub_H hxP
    have hj_eq : Sum.inl jx = eV ⟨vEquiv d L K (Sum.inl (0, x)), hxH⟩ := by
      rw [heV_P ⟨vEquiv d L K (Sum.inl (0, x)), hxH⟩ hxP]
      congr 1; exact eP.symm.injective (Subtype.ext (by simp [hjx]))
    rw [hwTilde_P jx, hj_eq]
    exact (hW_step_sum ⟨0, hns_pos⟩ x hxH).trans (hlayer0_mul x)

private lemma schur_sum_eq_inner_fExp
    (hd : 0 < d) (hL : 2 ≤ L) (hK : 0 < K) {pE q : ℝ}
    (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1) (hq0 : 0 < q) (hq1 : q < 1)
    (T : Finset (Tor d L)) (hT : T.Nonempty) (ω₀ : Cfg d L K)
    {pCnt qCnt : ℕ}
    (Hvert : Finset (Fin (nVert d L K)))
    (hHvert_eq : Hvert = Finset.univ \ blockedV d L K hd T (cfgEquiv d L K ω₀))
    (eP : {z // z ∈ allPins d L K T} ≃ Fin pCnt)
    (eQ : {z // z ∈ Hvert \ allPins d L K T} ≃ Fin qCnt)
    (eV : {z // z ∈ Hvert} ≃ Fin pCnt ⊕ Fin qCnt)
    (heV_P : ∀ (z : {z // z ∈ Hvert}) (hz : z.1 ∈ allPins d L K T),
      eV z = Sum.inl (eP ⟨z.1, hz⟩))
    (heV_Q : ∀ (z : {z // z ∈ Hvert}) (hz : z.1 ∉ allPins d L K T),
      eV z = Sum.inr (eQ ⟨z.1, Finset.mem_sdiff.mpr ⟨z.2, hz⟩⟩))
    (MU : Matrix (Fin pCnt ⊕ Fin qCnt) (Fin pCnt ⊕ Fin qCnt) ℝ)
    (hdetQ_pos : 0 < Matrix.det ((1 : Matrix (Fin qCnt) (Fin qCnt) ℝ) -
      Matrix.of (fun i j => MU (Sum.inr i) (Sum.inr j))))
    (hMU_layer : ∀ (ℓ : Fin (nS d L K)) (x : Tor d L)
      (hxH : vEquiv d L K (Sum.inl (⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩, x)) ∈ Hvert)
      (u : Fin pCnt ⊕ Fin qCnt),
      MU u (eV ⟨vEquiv d L K (Sum.inl (⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩, x)), hxH⟩) =
      match (vEquiv d L K).symm (eV.symm u).1 with
      | Sum.inl (ℓ', y) =>
          if ℓ'.val = ℓ.val + 1 then layerMat d L K hd pE T ω₀ ℓ y x else 0
      | Sum.inr _ => 0)
    (hMU_seam : ∀ (x : Tor d L)
      (hxH : vEquiv d L K (Sum.inl (Fin.last (nS d L K), x)) ∈ Hvert)
      (u : Fin pCnt ⊕ Fin qCnt),
      MU u (eV ⟨vEquiv d L K (Sum.inl (Fin.last (nS d L K), x)), hxH⟩) =
      if (eV.symm u).1 = vEquiv d L K (Sum.inl (0, x)) then 1 - q
      else if (eV.symm u).1 = vEquiv d L K (Sum.inr x) then q else 0) :
    let AU : Matrix (Fin pCnt) (Fin pCnt) ℝ := fun i j => MU (Sum.inl i) (Sum.inl j)
    let BU : Matrix (Fin pCnt) (Fin qCnt) ℝ := fun i j => MU (Sum.inl i) (Sum.inr j)
    let CU : Matrix (Fin qCnt) (Fin pCnt) ℝ := fun i j => MU (Sum.inr i) (Sum.inl j)
    let QU : Matrix (Fin qCnt) (Fin qCnt) ℝ := fun i j => MU (Sum.inr i) (Sum.inr j)
    let HU : Matrix (Fin pCnt) (Fin pCnt) ℝ := AU + BU * (1 - QU)⁻¹ * CU
    let TinP : Finset (Fin pCnt) := Finset.univ.filter (fun i => (eP.symm i).1 ∈ testPins d L K T)
    (∑ j ∈ TinP, ∑ i ∈ TinP, HU i j) =
      ipT d L ((Umat d L K hd pE q T ω₀).mulVec (etaT d L T))
        (fExp d L K hd hp0 hp1 hq0 hq1 T hT ω₀) := by
  intro AU BU CU QU HU TinP
  obtain ⟨f_T, hfT_on, hfT_off, hfT_sum⟩ := schur_sub_eq_inner d L K hd hL hK T T (Subset.refl T) ω₀
    Hvert hHvert_eq eP eQ eV heV_P heV_Q MU hdetQ_pos hMU_layer hMU_seam
  have hfT_eq : f_T = fExp d L K hd hp0 hp1 hq0 hq1 T hT ω₀ :=
    (fExp_spec d L K hd hp0 hp1 hq0 hq1 T hT ω₀).2.2.2.1 f_T
      (fun x hx => by simpa [hx] using hfT_on x hx) hfT_off
  have hHU_to_T : (∑ j ∈ TinP, ∑ i ∈ TinP, HU i j) =
      ∑ x ∈ T, ((Umat d L K hd pE q T ω₀).transpose.mulVec
        (fExp d L K hd hp0 hp1 hq0 hq1 T hT ω₀)) x := by
    refine Finset.sum_nbij'
      (fun j => match (vEquiv d L K).symm (eP.symm j).1 with | Sum.inl p => p.2 | Sum.inr v => v)
      (fun x => if hx : x ∈ T then eP ⟨vEquiv d L K (Sum.inl (0, x)),
        testPins_subset_allPins d L K T (Finset.mem_image_of_mem _ hx)⟩
        else eP ⟨vEquiv d L K (Sum.inr x), Finset.subset_union_left ((mem_auxPins_iff d L K _).mpr ⟨x, rfl⟩)⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro j hj
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hj).2 with ⟨x, hxT, hxEq⟩
      rw [← hxEq, Equiv.symm_apply_apply]; exact hxT
    · intro x hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [hx, ↓reduceDIte, Equiv.symm_apply_apply]
      exact Finset.mem_image_of_mem _ hx
    · intro j hj
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hj).2 with ⟨x, hxT, hxEq⟩
      rw [← hxEq, Equiv.symm_apply_apply]
      simp only [hxT, ↓reduceDIte]
      exact eP.symm.injective (Subtype.ext (by simp [hxEq]))
    · intro x hx; simp [hx]
    · intro j hj
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hj).2 with ⟨x, hxT, hxEq⟩
      rw [← hxEq, Equiv.symm_apply_apply, ← hfT_eq]
      exact hfT_sum x hxT j hxEq.symm
  rw [hHU_to_T]
  unfold ipT etaT
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_mem, Finset.univ_inter]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]

private lemma schur_pair_eq_inner
    (hd : 0 < d) (hL : 2 ≤ L) (hK : 0 < K) {pE q : ℝ}
    (T : Finset (Tor d L)) (ω₀ : Cfg d L K)
    {pCnt qCnt : ℕ}
    (Hvert : Finset (Fin (nVert d L K)))
    (hHvert_eq : Hvert = Finset.univ \ blockedV d L K hd T (cfgEquiv d L K ω₀))
    (eP : {z // z ∈ allPins d L K T} ≃ Fin pCnt)
    (eQ : {z // z ∈ Hvert \ allPins d L K T} ≃ Fin qCnt)
    (eV : {z // z ∈ Hvert} ≃ Fin pCnt ⊕ Fin qCnt)
    (heV_P : ∀ (z : {z // z ∈ Hvert}) (hz : z.1 ∈ allPins d L K T),
      eV z = Sum.inl (eP ⟨z.1, hz⟩))
    (heV_Q : ∀ (z : {z // z ∈ Hvert}) (hz : z.1 ∉ allPins d L K T),
      eV z = Sum.inr (eQ ⟨z.1, Finset.mem_sdiff.mpr ⟨z.2, hz⟩⟩))
    (MU : Matrix (Fin pCnt ⊕ Fin qCnt) (Fin pCnt ⊕ Fin qCnt) ℝ)
    (hdetQ_pos : 0 < Matrix.det ((1 : Matrix (Fin qCnt) (Fin qCnt) ℝ) -
      Matrix.of (fun i j => MU (Sum.inr i) (Sum.inr j))))
    (hMU_layer : ∀ (ℓ : Fin (nS d L K)) (x : Tor d L)
      (hxH : vEquiv d L K (Sum.inl (⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩, x)) ∈ Hvert)
      (u : Fin pCnt ⊕ Fin qCnt),
      MU u (eV ⟨vEquiv d L K (Sum.inl (⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩, x)), hxH⟩) =
      match (vEquiv d L K).symm (eV.symm u).1 with
      | Sum.inl (ℓ', y) =>
          if ℓ'.val = ℓ.val + 1 then layerMat d L K hd pE T ω₀ ℓ y x else 0
      | Sum.inr _ => 0)
    (hMU_seam : ∀ (x : Tor d L)
      (hxH : vEquiv d L K (Sum.inl (Fin.last (nS d L K), x)) ∈ Hvert)
      (u : Fin pCnt ⊕ Fin qCnt),
      MU u (eV ⟨vEquiv d L K (Sum.inl (Fin.last (nS d L K), x)), hxH⟩) =
      if (eV.symm u).1 = vEquiv d L K (Sum.inl (0, x)) then 1 - q
      else if (eV.symm u).1 = vEquiv d L K (Sum.inr x) then q else 0)
    (HU : Matrix (Fin pCnt) (Fin pCnt) ℝ)
    (hHU : HU = (Matrix.of (fun i j => MU (Sum.inl i) (Sum.inl j))) +
      (Matrix.of (fun i j => MU (Sum.inl i) (Sum.inr j))) *
      (1 - (Matrix.of (fun i j => MU (Sum.inr i) (Sum.inr j))))⁻¹ *
      (Matrix.of (fun i j => MU (Sum.inr i) (Sum.inl j))))
    (hentry : ∀ i j : Fin pCnt,
      (∑ ω : Cfg d L K, if exposureCfg d L K hd T ω = exposureCfg d L K hd T ω₀
          then cfgMass d L K pE q ω *
            (if netNextPin d L K hd T (cfgEquiv d L K ω) (eP.symm j).1 = (eP.symm i).1 then (1 : ℝ) else 0)
          else 0) /
        (∑ ω : Cfg d L K, if exposureCfg d L K hd T ω = exposureCfg d L K hd T ω₀
          then cfgMass d L K pE q ω else 0) = HU i j)
    {x y : Tor d L} (hx : x ∈ T) (hy : y ∈ T) :
    ∃ f_y : Tor d L → ℝ,
      (∀ z ∈ T, f_y z = if z = y then 1 else 0) ∧
      (∀ z, z ∉ T → f_y z = ((Umat d L K hd pE q T ω₀).transpose.mulVec f_y) z) ∧
      (∑ ω : Cfg d L K, if exposureCfg d L K hd T ω = exposureCfg d L K hd T ω₀
        then cfgMass d L K pE q ω * (if torusHitsPair d L K hd ω T x y then (1 : ℝ) else 0) else 0) /
      (∑ ω : Cfg d L K, if exposureCfg d L K hd T ω = exposureCfg d L K hd T ω₀
        then cfgMass d L K pE q ω else 0) =
        ((Umat d L K hd pE q T ω₀).transpose.mulVec f_y) x := by
  obtain ⟨f_y, hf_on, hf_off, hf_sum⟩ :=
    schur_sub_eq_inner d L K hd hL hK T {y} (Finset.singleton_subset_iff.mpr hy) ω₀
      Hvert hHvert_eq eP eQ eV heV_P heV_Q MU hdetQ_pos hMU_layer hMU_seam
  refine ⟨f_y, fun z hz => by simpa [Finset.mem_singleton] using hf_on z hz, hf_off, ?_⟩
  let jx : Fin pCnt := eP ⟨vEquiv d L K (Sum.inl (0, x)),
    testPins_subset_allPins d L K T (Finset.mem_image_of_mem _ hx)⟩
  let iy : Fin pCnt := eP ⟨vEquiv d L K (Sum.inl (0, y)),
    testPins_subset_allPins d L K T (Finset.mem_image_of_mem _ hy)⟩
  have hjx_eq : (eP.symm jx).1 = vEquiv d L K (Sum.inl (0, x)) := by
    dsimp only [jx]; rw [Equiv.symm_apply_apply]
  have hiy_eq : (eP.symm iy).1 = vEquiv d L K (Sum.inl (0, y)) := by
    dsimp only [iy]; rw [Equiv.symm_apply_apply]
  have hsum_sing : (∑ i ∈ Finset.univ.filter (fun i : Fin pCnt =>
      (eP.symm i).1 ∈ testPins d L K {y}), HU i jx) = HU iy jx := by
    rw [Finset.sum_eq_single iy]
    · intro i hi hne
      have him := (Finset.mem_filter.mp hi).2
      simp only [testPins, Finset.image_singleton, Finset.mem_singleton] at him
      exact absurd (eP.symm.injective (Subtype.ext (him.trans hiy_eq.symm))) hne
    · intro hnot
      exfalso; apply hnot
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hiy_eq]
      exact Finset.mem_image.mpr ⟨y, Finset.mem_singleton_self y, rfl⟩
  have hEq1 : (∑ ω : Cfg d L K, if exposureCfg d L K hd T ω = exposureCfg d L K hd T ω₀
        then cfgMass d L K pE q ω * (if torusHitsPair d L K hd ω T x y then (1 : ℝ) else 0) else 0) /
      (∑ ω : Cfg d L K, if exposureCfg d L K hd T ω = exposureCfg d L K hd T ω₀
        then cfgMass d L K pE q ω else 0) = HU iy jx := by
    rw [← hentry iy jx]
    refine congr_arg (· / _) (Finset.sum_congr rfl fun ω _ => ?_)
    by_cases hE : exposureCfg d L K hd T ω = exposureCfg d L K hd T ω₀
    · simp only [eq_true hE, ite_true]
      refine congr_arg (cfgMass d L K pE q ω * ·) ?_
      rw [hjx_eq, hiy_eq]
      exact if_congr (netNextPin_eq_testPin_iff d L K hd hL T ω hx hy).symm rfl rfl
    · simp only [eq_false hE, ite_false]
  rw [hEq1, ← hsum_sing, hHU]
  exact hf_sum x hx jx hjx_eq

/-- Helper 2: Compute `MU` on layers and at the seam from `hnetU_apply`. -/
private lemma residual_MU_entries
    (hd : 0 < d) (hL : 2 ≤ L) {pE q : ℝ} (T : Finset (Tor d L)) (ω₀ : Cfg d L K)
    {pCnt qCnt mU : ℕ}
    (Hvert : Finset (Fin (nVert d L K)))
    (hHvert_eq : Hvert = Finset.univ \ blockedV d L K hd T (cfgEquiv d L K ω₀))
    (Usw : Finset (Fin (nSw d L K)))
    (hUsw_eq : Usw = Finset.univ \ usedSw d L K hd (blockedV d L K hd T (cfgEquiv d L K ω₀)))
    (eV : {z // z ∈ Hvert} ≃ Fin pCnt ⊕ Fin qCnt)
    (eU : Fin mU ≃ {j // j ∈ Usw})
    (extBits : (Fin mU → Bool) → Bits (nSw d L K))
    (hext_used : ∀ ξ j, j ∈ usedSw d L K hd (blockedV d L K hd T (cfgEquiv d L K ω₀)) →
      extBits ξ j = cfgEquiv d L K ω₀ j)
    (hext_free : ∀ ξ (r : Fin mU), extBits ξ (eU r).1 = ξ r)
    (netU : (Fin mU → Bool) → Equiv.Perm (Fin pCnt ⊕ Fin qCnt))
    (hnetU_apply : ∀ (ξ : Fin mU → Bool) (z : {z // z ∈ Hvert}),
      (eV.symm (netU ξ (eV z))).1 = netPerm d L K hd (extBits ξ) z.1) :
    let probU : Fin mU → ℝ := fun r => swProb d L K pE q (eU r).1
    let MU : Matrix (Fin pCnt ⊕ Fin qCnt) (Fin pCnt ⊕ Fin qCnt) ℝ :=
      ∑ ξ : Fin mU → Bool, resMass probU ξ • resPermMat netU ξ
    (∀ (ℓ : Fin (nS d L K)) (x : Tor d L)
      (hxH : vEquiv d L K (Sum.inl (⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩, x)) ∈ Hvert)
      (u : Fin pCnt ⊕ Fin qCnt),
      MU u (eV ⟨vEquiv d L K (Sum.inl (⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩, x)), hxH⟩) =
      match (vEquiv d L K).symm (eV.symm u).1 with
      | Sum.inl (ℓ', y) =>
          if ℓ'.val = ℓ.val + 1 then layerMat d L K hd pE T ω₀ ℓ y x else 0
      | Sum.inr _ => 0) ∧
    (∀ (x : Tor d L)
      (hxH : vEquiv d L K (Sum.inl (Fin.last (nS d L K), x)) ∈ Hvert)
      (u : Fin pCnt ⊕ Fin qCnt),
      MU u (eV ⟨vEquiv d L K (Sum.inl (Fin.last (nS d L K), x)), hxH⟩) =
      if (eV.symm u).1 = vEquiv d L K (Sum.inl (0, x)) then 1 - q
      else if (eV.symm u).1 = vEquiv d L K (Sum.inr x) then q else 0) := by
  intro probU MU
  constructor
  · intro ℓ x hxH u
    set zx := vEquiv d L K (Sum.inl (⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩, x))
    set jℓ := swEquiv d L K (Sum.inl ℓ)
    have hMU_eval : MU u (eV ⟨zx, hxH⟩) =
        ∑ ξ : Fin mU → Bool, resMass probU ξ * (if netU ξ (eV ⟨zx, hxH⟩) = u then 1 else 0) := by
      dsimp only [MU]
      rw [matrix_finset_sum_apply]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      simp [Matrix.smul_apply, smul_eq_mul, resPermMat]
    rw [hMU_eval]
    have hnet_eq : ∀ ξ : Fin mU → Bool,
        (netU ξ (eV ⟨zx, hxH⟩) = u) ↔ (netPerm d L K hd (extBits ξ) zx = (eV.symm u).1) := fun ξ =>
      ⟨fun h => by have h1 := hnetU_apply ξ ⟨zx, hxH⟩; rw [h] at h1; exact h1.symm,
       fun h => eV.symm.injective (Subtype.ext (by rw [hnetU_apply ξ ⟨zx, hxH⟩]; exact h))⟩
    have hcond_ext : ∀ ξ : Fin mU → Bool,
        netPerm d L K hd (extBits ξ) zx =
        vEquiv d L K (Sum.inl (⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩,
          if extBits ξ jℓ then Equiv.swap (edgeAt d L K hd ℓ).1 (torTip (edgeAt d L K hd ℓ)) x else x)) := by
      intro ξ
      have h1 := netPerm_apply_layer d L K hd hL (bitsToCfg d L K (extBits ξ)) ℓ x
      have heq : cfgEquiv d L K (bitsToCfg d L K (extBits ξ)) = extBits ξ :=
        (cfgEquiv d L K).apply_symm_apply _
      rw [heq] at h1
      have hbit_eq : (bitsToCfg d L K (extBits ξ)).1 ℓ = extBits ξ jℓ := rfl
      unfold layerSwap at h1
      rw [hbit_eq] at h1
      cases hbit : extBits ξ jℓ <;> simpa [zx, hbit] using h1
    by_cases hexp : isExposedEdge d L K hd T ω₀ ℓ
    · have hbit : ∀ ξ : Fin mU → Bool, extBits ξ jℓ = ω₀.1 ℓ := fun ξ => by
        rw [hext_used ξ jℓ hexp]; simp [cfgEquiv, cfgToBits, jℓ]
      have hconst : ∀ ξ : Fin mU → Bool,
          (if netU ξ (eV ⟨zx, hxH⟩) = u then (1 : ℝ) else 0) =
          match (vEquiv d L K).symm (eV.symm u).1 with
          | Sum.inl (ℓ', y) => if ℓ'.val = ℓ.val + 1 then layerMat d L K hd pE T ω₀ ℓ y x else 0
          | Sum.inr _ => 0 := fun ξ => by
        rw [if_congr (hnet_eq ξ) rfl rfl, hcond_ext ξ, hbit ξ]
        have heq_v : (vEquiv d L K (Sum.inl (⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩,
              if ω₀.1 ℓ then Equiv.swap (edgeAt d L K hd ℓ).1 (torTip (edgeAt d L K hd ℓ)) x else x)) =
            (eV.symm u).1) ↔
            (Sum.inl (⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩,
              if ω₀.1 ℓ then Equiv.swap (edgeAt d L K hd ℓ).1 (torTip (edgeAt d L K hd ℓ)) x else x) =
            (vEquiv d L K).symm (eV.symm u).1) :=
          ⟨fun h => by rw [← h, Equiv.symm_apply_apply], fun h => by rw [h, Equiv.apply_symm_apply]⟩
        rw [if_congr heq_v rfl rfl]
        cases hvu : (vEquiv d L K).symm (eV.symm u).1 with
        | inr _ => simp
        | inl p =>
          rcases p with ⟨ℓ', y⟩
          simp only [Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff]
          by_cases hℓ' : ℓ'.val = ℓ.val + 1
          · simp only [hℓ', true_and, ↓reduceIte]
            unfold layerMat
            simp only [hexp, ↓reduceIte]
            cases ω₀.1 ℓ
            · simp [Matrix.one_apply, eq_comm]
            · simp [swapMat]
          · have hne : ¬ (ℓ.val + 1 = ℓ'.val) := Ne.symm hℓ'
            simp [hℓ', hne]
      simp_rw [hconst, ← Finset.sum_mul]
      unfold resMass
      rw [sum_bits_const, one_mul]
    · have hjU : jℓ ∈ Usw := by rw [hUsw_eq]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hexp⟩
      set r0 := eU.symm ⟨jℓ, hjU⟩
      have hr0_eq : (eU r0).1 = jℓ := by simp [r0]
      have hprob_r0 : probU r0 = pE := by simp [probU, hr0_eq, swProb, jℓ]
      have hbit : ∀ ξ : Fin mU → Bool, extBits ξ jℓ = ξ r0 := fun ξ => by
        rw [← hr0_eq, hext_free ξ r0]
      let fbit : Bool → ℝ := fun bit =>
        if vEquiv d L K (Sum.inl (⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩,
          if bit then Equiv.swap (edgeAt d L K hd ℓ).1 (torTip (edgeAt d L K hd ℓ)) x else x)) =
          (eV.symm u).1 then (1 : ℝ) else 0
      have hdep : ∀ ξ : Fin mU → Bool,
          (if netU ξ (eV ⟨zx, hxH⟩) = u then (1 : ℝ) else 0) = fbit (ξ r0) := fun ξ => by
        rw [if_congr (hnet_eq ξ) rfl rfl, hcond_ext ξ, hbit ξ]
      simp_rw [hdep]
      unfold resMass
      rw [sum_bits_single_dep probU r0 fbit, hprob_r0]
      dsimp only [fbit]
      cases hvu : (vEquiv d L K).symm (eV.symm u).1 with
      | inr _ =>
        have h1 : ∀ y : Tor d L,
            vEquiv d L K (Sum.inl (⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩, y)) ≠ (eV.symm u).1 := by
          intro y h; have := congr_arg (vEquiv d L K).symm h
          rw [Equiv.symm_apply_apply, hvu] at this; exact Sum.inl_ne_inr this
        simp [h1]
      | inl p =>
        rcases p with ⟨ℓ', y⟩
        have heq_y : ∀ y0 : Tor d L,
            (vEquiv d L K (Sum.inl (⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩, y0)) = (eV.symm u).1) ↔
            (ℓ'.val = ℓ.val + 1 ∧ y0 = y) := by
          intro y0
          have h1 : (vEquiv d L K (Sum.inl (⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩, y0)) = (eV.symm u).1) ↔
              ((Sum.inl (⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩, y0) : (Fin (nS d L K + 1) × Tor d L) ⊕ Tor d L) =
                Sum.inl (ℓ', y)) := by
            rw [← hvu]
            exact ⟨fun h => by rw [← h, Equiv.symm_apply_apply], fun h => by rw [h, Equiv.apply_symm_apply]⟩
          rw [h1]
          simp only [Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff]
          exact ⟨fun ⟨a, b⟩ => ⟨a.symm, b⟩, fun ⟨a, b⟩ => ⟨a.symm, b⟩⟩
        unfold layerMat
        simp only [hexp, ↓reduceIte, Bool.false_eq_true]
        rw [if_congr (heq_y x) rfl rfl, if_congr (heq_y _) rfl rfl]
        by_cases hℓ' : ℓ'.val = ℓ.val + 1
        · simp [hℓ', Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, swapMat, eq_comm]
        · simp [hℓ']
  · intro x hxH u
    set zx := vEquiv d L K (Sum.inl (Fin.last (nS d L K), x))
    set jx := swEquiv d L K (Sum.inr x)
    have hx_notB : x ∉ blockedAt d L K hd T ω₀ 0 := by
      rw [← blockedAt_last_eq_zero d L K hd hL T ω₀]
      rw [hHvert_eq] at hxH
      intro hB; exact (Finset.mem_sdiff.mp hxH).2 (Finset.mem_filter.mp hB).2
    have hjx_notJ : jx ∉ usedSw d L K hd (blockedV d L K hd T (cfgEquiv d L K ω₀)) := by
      rwa [pinSw_mem_usedSw_iff d L K hd hL T ω₀ x]
    have hjxU : jx ∈ Usw := by rw [hUsw_eq]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hjx_notJ⟩
    set r0 := eU.symm ⟨jx, hjxU⟩
    have hr0_eq : (eU r0).1 = jx := by simp [r0]
    have hprob_r0 : probU r0 = q := by simp [probU, hr0_eq, swProb, jx]
    have hMU_eval : MU u (eV ⟨zx, hxH⟩) =
        ∑ ξ : Fin mU → Bool, resMass probU ξ * (if netU ξ (eV ⟨zx, hxH⟩) = u then 1 else 0) := by
      dsimp only [MU]
      rw [matrix_finset_sum_apply]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      simp [Matrix.smul_apply, smul_eq_mul, resPermMat]
    rw [hMU_eval]
    let fbit : Bool → ℝ := fun bit =>
      if vEquiv d L K (if bit then Sum.inr x else Sum.inl (0, x)) = (eV.symm u).1
      then (1 : ℝ) else 0
    have hdep : ∀ ξ : Fin mU → Bool,
        (if netU ξ (eV ⟨zx, hxH⟩) = u then (1 : ℝ) else 0) = fbit (ξ r0) := fun ξ => by
      have hnet : (netU ξ (eV ⟨zx, hxH⟩) = u) ↔ (netPerm d L K hd (extBits ξ) zx = (eV.symm u).1) :=
        ⟨fun h => by have := hnetU_apply ξ ⟨zx, hxH⟩; rw [h] at this; exact this.symm,
         fun h => eV.symm.injective (Subtype.ext (by rw [hnetU_apply ξ ⟨zx, hxH⟩]; exact h))⟩
      have hseam := netPerm_apply_seam d L K hd hL (bitsToCfg d L K (extBits ξ)) x
      have heq : cfgEquiv d L K (bitsToCfg d L K (extBits ξ)) = extBits ξ :=
        (cfgEquiv d L K).apply_symm_apply _
      rw [heq] at hseam
      have hbit : (bitsToCfg d L K (extBits ξ)).2 x = ξ r0 := by
        show extBits ξ jx = ξ r0
        rw [← hr0_eq, hext_free ξ r0]
      rw [hbit] at hseam
      rw [if_congr hnet rfl rfl, hseam]
    simp_rw [hdep]
    unfold resMass
    rw [sum_bits_single_dep probU r0 fbit, hprob_r0]
    dsimp only [fbit]
    by_cases h1 : (eV.symm u).1 = vEquiv d L K (Sum.inl (0, x))
    · have h2 : (eV.symm u).1 ≠ vEquiv d L K (Sum.inr x) := by
        rw [h1]; intro h; exact Sum.inl_ne_inr ((vEquiv d L K).injective h)
      simp [h1]
    · by_cases h2 : (eV.symm u).1 = vEquiv d L K (Sum.inr x)
      · simp [h2]
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]

/-- Helper 2.5: Express `|torusHits ω T|` as a double sum over `TinP`. -/
private lemma card_torusHits_eq_double_sum
    (hd : 0 < d) (hL : 2 ≤ L) (T : Finset (Tor d L)) {pCnt : ℕ}
    (eP : {z // z ∈ allPins d L K T} ≃ Fin pCnt) (ω : Cfg d L K) :
    let TinP : Finset (Fin pCnt) := Finset.univ.filter (fun i => (eP.symm i).1 ∈ testPins d L K T)
    ((torusHits d L K hd ω T).card : ℝ) =
      ∑ j ∈ TinP, ∑ i ∈ TinP,
        if netNextPin d L K hd T (cfgEquiv d L K ω) (eP.symm j).1 = (eP.symm i).1 then (1 : ℝ) else 0 := by
  intro TinP
  have hinner : ∀ j ∈ TinP,
      (∑ i ∈ TinP, if netNextPin d L K hd T (cfgEquiv d L K ω) (eP.symm j).1 = (eP.symm i).1
        then (1 : ℝ) else 0) =
      if netNextPin d L K hd T (cfgEquiv d L K ω) (eP.symm j).1 ∈ testPins d L K T then 1 else 0 := by
    intro j _
    by_cases hm : netNextPin d L K hd T (cfgEquiv d L K ω) (eP.symm j).1 ∈ testPins d L K T
    · have hmP : netNextPin d L K hd T (cfgEquiv d L K ω) (eP.symm j).1 ∈ allPins d L K T :=
        testPins_subset_allPins d L K T hm
      set i0 := eP ⟨_, hmP⟩
      have hi0 : i0 ∈ TinP := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [i0] using hm⟩
      simp only [hm, ↓reduceIte]
      rw [Finset.sum_eq_single i0]
      · simp [i0]
      · intro i _ hne
        have hval : (eP.symm i).1 ≠ (eP.symm i0).1 := fun h => hne (eP.symm.injective (Subtype.ext h))
        simp only [i0, Equiv.symm_apply_apply] at hval
        simp [Ne.symm hval]
      · intro h; exact absurd hi0 h
    · simp only [hm, ↓reduceIte]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hiT := (Finset.mem_filter.mp hi).2
      have hne : netNextPin d L K hd T (cfgEquiv d L K ω) (eP.symm j).1 ≠ (eP.symm i).1 :=
        fun h => hm (h ▸ hiT)
      simp [hne]
  rw [Finset.sum_congr rfl hinner]
  have hsumT : (∑ j ∈ TinP,
      if netNextPin d L K hd T (cfgEquiv d L K ω) (eP.symm j).1 ∈ testPins d L K T then (1 : ℝ) else 0) =
      ∑ x ∈ T, if x ∈ torusHits d L K hd ω T then (1 : ℝ) else 0 := by
    refine Finset.sum_nbij'
      (fun j => match (vEquiv d L K).symm (eP.symm j).1 with | Sum.inl p => p.2 | Sum.inr v => v)
      (fun x => if hx : x ∈ T then eP ⟨vEquiv d L K (Sum.inl (0, x)),
        testPins_subset_allPins d L K T (Finset.mem_image_of_mem _ hx)⟩
        else eP ⟨vEquiv d L K (Sum.inr x), Finset.subset_union_left ((mem_auxPins_iff d L K _).mpr ⟨x, rfl⟩)⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro j hj
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hj).2 with ⟨x, hxT, hxEq⟩
      rw [← hxEq, Equiv.symm_apply_apply]; exact hxT
    · intro x hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [hx, ↓reduceDIte, Equiv.symm_apply_apply]
      exact Finset.mem_image_of_mem _ hx
    · intro j hj
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hj).2 with ⟨x, hxT, hxEq⟩
      rw [← hxEq, Equiv.symm_apply_apply]
      simp only [hxT, ↓reduceDIte]
      exact eP.symm.injective (Subtype.ext (by simp [hxEq]))
    · intro x hx; simp [hx]
    · intro j hj
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hj).2 with ⟨x, hxT, hxEq⟩
      rw [← hxEq, Equiv.symm_apply_apply]
      exact if_congr (netNextPin_mem_testPins_iff d L K hd hL T ω hxT) rfl rfl
  rw [hsumT, Finset.sum_boole]
  congr 2
  ext x
  rw [Finset.mem_filter]
  exact ⟨fun hx => ⟨(Finset.mem_filter.mp hx).1, hx⟩, fun hx => hx.2⟩

/-- Helper 3: Match `goodU`, `SU`, and the residual expectation with `HU`. -/
private lemma residual_cond_eq_HU
    (hd : 0 < d) (hL : 2 ≤ L) {pE q : ℝ} (T : Finset (Tor d L)) (ω₀ : Cfg d L K)
    {pCnt qCnt mU : ℕ}
    (Hvert : Finset (Fin (nVert d L K)))
    (hHvert_eq : Hvert = Finset.univ \ blockedV d L K hd T (cfgEquiv d L K ω₀))
    (Usw : Finset (Fin (nSw d L K)))
    (hUsw_eq : Usw = Finset.univ \ usedSw d L K hd (blockedV d L K hd T (cfgEquiv d L K ω₀)))
    (eP : {z // z ∈ allPins d L K T} ≃ Fin pCnt)
    (eQ : {z // z ∈ Hvert \ allPins d L K T} ≃ Fin qCnt)
    (eV : {z // z ∈ Hvert} ≃ Fin pCnt ⊕ Fin qCnt)
    (heV_P : ∀ (z : {z // z ∈ Hvert}) (hz : z.1 ∈ allPins d L K T),
      eV z = Sum.inl (eP ⟨z.1, hz⟩))
    (heV_inv_inl : ∀ i : Fin pCnt, (eV.symm (Sum.inl i)).1 = (eP.symm i).1)
    (eU : Fin mU ≃ {j // j ∈ Usw})
    (extBits : (Fin mU → Bool) → Bits (nSw d L K))
    (hext_used : ∀ ξ j, j ∈ usedSw d L K hd (blockedV d L K hd T (cfgEquiv d L K ω₀)) →
      extBits ξ j = cfgEquiv d L K ω₀ j)
    (hext_free : ∀ ξ (r : Fin mU), extBits ξ (eU r).1 = ξ r)
    (netU : (Fin mU → Bool) → Equiv.Perm (Fin pCnt ⊕ Fin qCnt))
    (hnetU_apply : ∀ (ξ : Fin mU → Bool) (z : {z // z ∈ Hvert}),
      (eV.symm (netU ξ (eV z))).1 = netPerm d L K hd (extBits ξ) z.1)
    (_hZ : 0 < ∑ ω : Cfg d L K,
      if exposureCfg d L K hd T ω = exposureCfg d L K hd T ω₀ then cfgMass d L K pE q ω else 0)
    (hResPos : 0 < ∑ b : Bits (nSw d L K),
      if (∀ v : Fin (nVert d L K), v ∉ blockedV d L K hd T (cfgEquiv d L K ω₀) →
        ∃ k ∈ Finset.range (nVert d L K + 1), ((fun z => netPerm d L K hd b z)^[k]) v ∈ allPins d L K T)
      then (if (∀ j ∈ usedSw d L K hd (blockedV d L K hd T (cfgEquiv d L K ω₀)), b j = cfgEquiv d L K ω₀ j)
        then (∏ j ∈ Usw, if b j then swProb d L K pE q j else 1 - swProb d L K pE q j) else 0)
      else 0)
    (hCondLaw : ∀ b : Bits (nSw d L K),
      (if exposureBits d L K hd T b = exposureBits d L K hd T (cfgEquiv d L K ω₀)
        then bitsMass d L K pE q b else 0) /
      (∑ b' : Bits (nSw d L K),
        if exposureBits d L K hd T b' = exposureBits d L K hd T (cfgEquiv d L K ω₀)
        then bitsMass d L K pE q b' else 0) =
      (if (∀ v : Fin (nVert d L K), v ∉ blockedV d L K hd T (cfgEquiv d L K ω₀) →
          ∃ k ∈ Finset.range (nVert d L K + 1), ((fun z => netPerm d L K hd b z)^[k]) v ∈ allPins d L K T)
        then (if (∀ j ∈ usedSw d L K hd (blockedV d L K hd T (cfgEquiv d L K ω₀)), b j = cfgEquiv d L K ω₀ j)
          then (∏ j ∈ Usw, if b j then swProb d L K pE q j else 1 - swProb d L K pE q j) else 0)
        else 0) /
      (∑ b' : Bits (nSw d L K),
        if (∀ v : Fin (nVert d L K), v ∉ blockedV d L K hd T (cfgEquiv d L K ω₀) →
          ∃ k ∈ Finset.range (nVert d L K + 1), ((fun z => netPerm d L K hd b' z)^[k]) v ∈ allPins d L K T)
        then (if (∀ j ∈ usedSw d L K hd (blockedV d L K hd T (cfgEquiv d L K ω₀)), b' j = cfgEquiv d L K ω₀ j)
          then (∏ j ∈ Usw, if b' j then swProb d L K pE q j else 1 - swProb d L K pE q j) else 0)
        else 0))
    (HU : Matrix (Fin pCnt) (Fin pCnt) ℝ)
    (hMeanS :
      let probU : Fin mU → ℝ := fun r => swProb d L K pE q (eU r).1
      let ZU := ∑ ξ : Fin mU → Bool, if resGood netU ξ then resMass probU ξ else 0
      0 < ZU → ∀ i j,
        (∑ ξ : Fin mU → Bool, (if resGood netU ξ then resMass probU ξ / ZU else 0) * resS netU ξ i j) = HU i j) :
    let TinP : Finset (Fin pCnt) := Finset.univ.filter (fun i => (eP.symm i).1 ∈ testPins d L K T)
    (0 < ∑ ξ : Fin mU → Bool,
      if resGood netU ξ then resMass (fun r => swProb d L K pE q (eU r).1) ξ else 0) ∧
    (∀ i j : Fin pCnt,
      (∑ ω : Cfg d L K, if exposureCfg d L K hd T ω = exposureCfg d L K hd T ω₀
          then cfgMass d L K pE q ω *
            (if netNextPin d L K hd T (cfgEquiv d L K ω) (eP.symm j).1 = (eP.symm i).1 then (1 : ℝ) else 0)
          else 0) /
        (∑ ω : Cfg d L K, if exposureCfg d L K hd T ω = exposureCfg d L K hd T ω₀
          then cfgMass d L K pE q ω else 0) = HU i j) ∧
    (∑ ω : Cfg d L K, if exposureCfg d L K hd T ω = exposureCfg d L K hd T ω₀
        then cfgMass d L K pE q ω * ((torusHits d L K hd ω T).card : ℝ) else 0) /
      (∑ ω : Cfg d L K, if exposureCfg d L K hd T ω = exposureCfg d L K hd T ω₀
        then cfgMass d L K pE q ω else 0) =
      ∑ j ∈ TinP, ∑ i ∈ TinP, HU i j := by
  intro TinP
  set b0 := cfgEquiv d L K ω₀
  set B := blockedV d L K hd T b0
  set J := usedSw d L K hd B
  have hP_sub_H : allPins d L K T ⊆ Hvert := by
    rw [hHvert_eq]; intro z hz
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hB =>
      Finset.disjoint_left.mp (blockedV_disjoint_allPins d L K hd T b0) hB hz⟩
  let probU : Fin mU → ℝ := fun r => swProb d L K pE q (eU r).1
  let ZU := ∑ ξ : Fin mU → Bool, if resGood netU ξ then resMass probU ξ else 0
  have hiter_U : ∀ (ξ : Fin mU → Bool) (k : ℕ) (z : {z // z ∈ Hvert}),
      (eV.symm ((netU ξ)^[k] (eV z))).1 = (netPerm d L K hd (extBits ξ))^[k] z.1 := by
    intro ξ k
    induction k with
    | zero => intro z; simp
    | succ k ih =>
      intro z
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih z]
      simpa [Equiv.apply_symm_apply] using hnetU_apply ξ (eV.symm ((netU ξ)^[k] (eV z)))
  have hgood_iff : ∀ ξ : Fin mU → Bool,
      resGood netU ξ ↔ (∀ v : Fin (nVert d L K), v ∉ B →
        ∃ k ∈ Finset.range (nVert d L K + 1),
          ((fun z => netPerm d L K hd (extBits ξ) z)^[k]) v ∈ allPins d L K T) := by
    intro ξ
    have hV_card : Fintype.card (Fin pCnt ⊕ Fin qCnt) = pCnt + qCnt := by simp
    constructor
    · intro hg v hv
      have hvH : v ∈ Hvert := by rw [hHvert_eq]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩
      rcases hg (eV ⟨v, hvH⟩) with ⟨k, hk, i, hi⟩
      have hcard_le : pCnt + qCnt ≤ nVert d L K := by
        have hp : pCnt = (allPins d L K T).card := by
          have := Fintype.card_congr eP; rw [Fintype.card_coe, Fintype.card_fin] at this; exact this.symm
        have hq : qCnt = (Hvert \ allPins d L K T).card := by
          have := Fintype.card_congr eQ; rw [Fintype.card_coe, Fintype.card_fin] at this; exact this.symm
        have hleP : (allPins d L K T).card ≤ Hvert.card := Finset.card_le_card hP_sub_H
        have hsum : pCnt + qCnt = Hvert.card := by
          rw [hp, hq, Finset.card_sdiff_of_subset hP_sub_H]; omega
        rw [hsum]; simpa [Fintype.card_fin] using Finset.card_le_univ Hvert
      refine ⟨k, Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk) (by omega)), ?_⟩
      rw [← hiter_U ξ k ⟨v, hvH⟩, hi, heV_inv_inl i]
      exact (eP.symm i).2
    · intro hall v
      set z := eV.symm v
      have hnotB : z.1 ∉ B := by
        have hz2 : z.1 ∈ Finset.univ \ B := hHvert_eq ▸ z.2
        exact (Finset.mem_sdiff.mp hz2).2
      rcases hall z.1 hnotB with ⟨k, _, hkP⟩
      by_contra hno
      push Not at hno
      let Pl : Finset (Fin pCnt ⊕ Fin qCnt) := Finset.univ.image Sum.inl
      have havoid : ∀ r ∈ Finset.range (Fintype.card (Fin pCnt ⊕ Fin qCnt) + 1),
          (netU ξ)^[r] v ∉ Pl := by
        intro r hr hm
        rw [hV_card] at hr
        rcases Finset.mem_image.mp hm with ⟨i, _, hi⟩
        exact hno r hr i hi.symm
      have hall_av := (perm_iter_avoid_iff (netU ξ) Pl v).mp havoid k
      have hmem_Pl : (netU ξ)^[k] v ∈ Pl := by
        have hz_eq := hiter_U ξ k z
        simp only [z, Equiv.apply_symm_apply] at hz_eq
        have hP' : (eV.symm ((netU ξ)^[k] v)).1 ∈ allPins d L K T := hz_eq.symm ▸ hkP
        have hsum : (netU ξ)^[k] v = Sum.inl (eP ⟨(eV.symm ((netU ξ)^[k] v)).1, hP'⟩) :=
          (eV.apply_symm_apply ((netU ξ)^[k] v)).symm.trans (heV_P (eV.symm ((netU ξ)^[k] v)) hP')
        rw [hsum]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      exact hall_av hmem_Pl
  have hsum_res_eq : ∀ (f : Bits (nSw d L K) → ℝ),
      (∑ b : Bits (nSw d L K),
        if (∀ v : Fin (nVert d L K), v ∉ B →
          ∃ k ∈ Finset.range (nVert d L K + 1), ((fun z => netPerm d L K hd b z)^[k]) v ∈ allPins d L K T)
        then (if (∀ j ∈ J, b j = b0 j) then (∏ j ∈ Usw, if b j then swProb d L K pE q j else 1 - swProb d L K pE q j) else 0) * f b
        else 0) =
      ∑ ξ : Fin mU → Bool, if resGood netU ξ then resMass probU ξ * f (extBits ξ) else 0 := by
    intro f
    let AgreeSet : Finset (Bits (nSw d L K)) := Finset.univ.filter (fun b => ∀ j ∈ J, b j = b0 j)
    let restB : Bits (nSw d L K) → Fin mU → Bool := fun b r => b (eU r).1
    have hstep1 : (∑ b : Bits (nSw d L K),
        if (∀ v : Fin (nVert d L K), v ∉ B →
          ∃ k ∈ Finset.range (nVert d L K + 1), ((fun z => netPerm d L K hd b z)^[k]) v ∈ allPins d L K T)
        then (if (∀ j ∈ J, b j = b0 j) then (∏ j ∈ Usw, if b j then swProb d L K pE q j else 1 - swProb d L K pE q j) else 0) * f b
        else 0) =
      ∑ b ∈ AgreeSet,
        if (∀ v : Fin (nVert d L K), v ∉ B →
          ∃ k ∈ Finset.range (nVert d L K + 1), ((fun z => netPerm d L K hd b z)^[k]) v ∈ allPins d L K T)
        then (∏ j ∈ Usw, if b j then swProb d L K pE q j else 1 - swProb d L K pE q j) * f b
        else 0 := by
      dsimp only [AgreeSet]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases h1 : ∀ v : Fin (nVert d L K), v ∉ B →
          ∃ k ∈ Finset.range (nVert d L K + 1), ((fun z => netPerm d L K hd b z)^[k]) v ∈ allPins d L K T
      · by_cases h2 : ∀ j ∈ J, b j = b0 j
        · simp only [eq_true h1, eq_true h2, ite_true]
        · simp only [eq_true h1, eq_false h2, ite_true, ite_false, zero_mul]
      · simp only [eq_false h1, ite_false, ite_self]
    rw [hstep1]
    refine Finset.sum_nbij' restB extBits ?_ ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro ξ _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => hext_used ξ j hj⟩
    · intro b hb
      have hag := (Finset.mem_filter.mp hb).2
      funext j
      by_cases hj : j ∈ J
      · rw [hext_used _ j hj, hag j hj]
      · have hjU : j ∈ Usw := by rw [hUsw_eq]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩
        set r := eU.symm ⟨j, hjU⟩
        have hr : (eU r).1 = j := by simp [r]
        rw [← hr, hext_free]
    · intro ξ _
      funext r; exact hext_free ξ r
    · intro b hb
      have hag := (Finset.mem_filter.mp hb).2
      have hbeq : extBits (restB b) = b := by
        funext j
        by_cases hj : j ∈ J
        · rw [hext_used _ j hj, hag j hj]
        · have hjU : j ∈ Usw := by rw [hUsw_eq]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩
          set r := eU.symm ⟨j, hjU⟩
          have hr : (eU r).1 = j := by simp [r]
          rw [← hr, hext_free]
      have hprod_eq : (∏ j ∈ Usw, if b j then swProb d L K pE q j else 1 - swProb d L K pE q j) =
          resMass probU (restB b) := by
        unfold resMass probU restB
        rw [← Finset.prod_coe_sort Usw (fun j => if b j then swProb d L K pE q j else 1 - swProb d L K pE q j)]
        exact (eU.prod_comp (fun (j : {x // x ∈ Usw}) =>
          if b j.1 then swProb d L K pE q j.1 else 1 - swProb d L K pE q j.1)).symm
      rw [hprod_eq, hbeq]
      have hiff := hgood_iff (restB b)
      rw [hbeq] at hiff
      exact if_congr hiff.symm rfl rfl
  have hZU_eq : ZU = ∑ b : Bits (nSw d L K),
      if (∀ v : Fin (nVert d L K), v ∉ B →
        ∃ k ∈ Finset.range (nVert d L K + 1), ((fun z => netPerm d L K hd b z)^[k]) v ∈ allPins d L K T)
      then (if (∀ j ∈ J, b j = b0 j) then (∏ j ∈ Usw, if b j then swProb d L K pE q j else 1 - swProb d L K pE q j) else 0)
      else 0 := by
    have := (hsum_res_eq (fun _ => 1)).symm
    simpa [ZU] using this
  have hZU_pos : 0 < ZU := by rwa [hZU_eq]
  have hMean := hMeanS hZU_pos
  have hSU_eq : ∀ (ξ : Fin mU → Bool) (i j : Fin pCnt),
      resS netU ξ i j = if netNextPin d L K hd T (extBits ξ) (eP.symm j).1 = (eP.symm i).1 then 1 else 0 := by
    intro ξ i j
    set zj := (eP.symm j).1
    have hzjP : zj ∈ allPins d L K T := (eP.symm j).2
    have hzjH : zj ∈ Hvert := hP_sub_H hzjP
    have heV_zj : eV ⟨zj, hzjH⟩ = Sum.inl j := by
      rw [heV_P ⟨zj, hzjH⟩ hzjP]; simp [zj]
    obtain ⟨hpos, hmem, hmin⟩ := netHit_spec d L K hd T (extBits ξ) zj hzjP
    have hhit_le : netHit d L K hd T (extBits ξ) zj ≤ pCnt + qCnt := by
      obtain ⟨per, hper0, hperle, hper_eq⟩ := orbit_period_le (netU ξ) (Sum.inl j)
      have hcardV : Fintype.card (Fin pCnt ⊕ Fin qCnt) = pCnt + qCnt := by simp
      rw [hcardV] at hperle
      have hret : (netPerm d L K hd (extBits ξ))^[per] zj = zj := by
        have h1 := hiter_U ξ per ⟨zj, hzjH⟩
        rw [heV_zj, hper_eq, heV_inv_inl j] at h1
        exact h1.symm
      by_contra hgt; push Not at hgt
      exact hmin per hper0 (lt_of_le_of_lt hperle hgt) (hret.symm ▸ hzjP)
    have hcond_iff : ∀ k : ℕ,
        (0 < k ∧ ∃ i' : Fin pCnt, ((fun z => netU ξ z)^[k]) (Sum.inl j) = Sum.inl i') ↔
        (0 < k ∧ ((fun v => netPerm d L K hd (extBits ξ) v)^[k]) zj ∈ allPins d L K T) := by
      intro k
      refine and_congr_right fun _ => ?_
      have h1 := hiter_U ξ k ⟨zj, hzjH⟩
      rw [heV_zj] at h1
      rw [← h1]
      constructor
      · rintro ⟨i', hi'⟩
        rw [hi', heV_inv_inl i']; exact (eP.symm i').2
      · intro hP'
        refine ⟨eP ⟨(eV.symm ((netU ξ)^[k] (Sum.inl j))).1, hP'⟩, ?_⟩
        exact (eV.apply_symm_apply ((netU ξ)^[k] (Sum.inl j))).symm.trans
          (heV_P (eV.symm ((netU ξ)^[k] (Sum.inl j))) hP')
    have hhit_eq : resHit netU ξ j = netHit d L K hd T (extBits ξ) zj := by
      set L1 := (List.range (pCnt + qCnt + 1)).filter
        (fun k => decide (0 < k ∧ ∃ i' : Fin pCnt, ((fun z => netU ξ z)^[k]) (Sum.inl j) = Sum.inl i'))
      have hmem1 : netHit d L K hd T (extBits ξ) zj ∈ L1 :=
        List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),
          decide_eq_true ((hcond_iff _).mpr ⟨hpos, hmem⟩)⟩
      cases hL1 : L1 with
      | nil => rw [hL1] at hmem1; simp at hmem1
      | cons k0 tl =>
        have hhead : resHit netU ξ j = k0 := by unfold resHit; change L1.headD _ = k0; rw [hL1]; rfl
        rw [hhead]
        have hk0_mem : k0 ∈ L1 := by rw [hL1]; exact List.mem_cons_self ..
        have hk0_p := (hcond_iff k0).mp (of_decide_eq_true (List.mem_filter.mp hk0_mem).2)
        have hsorted : L1.Pairwise (· < ·) := (List.pairwise_lt_range (n := pCnt + qCnt + 1)).filter _
        rw [hL1] at hsorted hmem1
        rcases List.mem_cons.mp hmem1 with hEq | htl
        · exact hEq.symm
        · exact absurd hk0_p.2 (hmin k0 hk0_p.1 ((List.pairwise_cons.mp hsorted).1 _ htl))
    unfold resS netNextPin
    rw [hhit_eq]
    have h1 := hiter_U ξ (netHit d L K hd T (extBits ξ) zj) ⟨zj, hzjH⟩
    rw [heV_zj] at h1
    have hiff : ((fun z => netU ξ z)^[netHit d L K hd T (extBits ξ) zj]) (Sum.inl j) = Sum.inl i ↔
        ((fun v => netPerm d L K hd (extBits ξ) v)^[netHit d L K hd T (extBits ξ) zj]) zj = (eP.symm i).1 := by
      rw [← h1]
      constructor
      · intro h; rw [h, heV_inv_inl i]
      · intro h
        apply eV.symm.injective; apply Subtype.ext
        rw [h, heV_inv_inl i]
    exact if_congr hiff rfl rfl
  set Z := ∑ ω : Cfg d L K,
    if exposureCfg d L K hd T ω = exposureCfg d L K hd T ω₀ then cfgMass d L K pE q ω else 0
  have hZeq : Z = ∑ b : Bits (nSw d L K),
      if exposureBits d L K hd T b = exposureBits d L K hd T b0
      then bitsMass d L K pE q b else 0 := by
    rw [← (cfgEquiv d L K).sum_comp]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [bitsMass_cfgEquiv]; rfl
  have hentry : ∀ i j : Fin pCnt,
      (∑ ω : Cfg d L K, if exposureCfg d L K hd T ω = exposureCfg d L K hd T ω₀
          then cfgMass d L K pE q ω *
            (if netNextPin d L K hd T (cfgEquiv d L K ω) (eP.symm j).1 = (eP.symm i).1 then (1 : ℝ) else 0)
          else 0) / Z = HU i j := fun i j => by
    calc (∑ ω : Cfg d L K, if exposureCfg d L K hd T ω = exposureCfg d L K hd T ω₀
            then cfgMass d L K pE q ω *
              (if netNextPin d L K hd T (cfgEquiv d L K ω) (eP.symm j).1 = (eP.symm i).1 then (1 : ℝ) else 0)
            else 0) / Z
        = ∑ b : Bits (nSw d L K),
            ((if exposureBits d L K hd T b = exposureBits d L K hd T b0 then bitsMass d L K pE q b else 0) / Z) *
            (if netNextPin d L K hd T b (eP.symm j).1 = (eP.symm i).1 then (1 : ℝ) else 0) := by
          rw [Finset.sum_div, ← (cfgEquiv d L K).sum_comp]
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [bitsMass_cfgEquiv]
          change (if exposureBits d L K hd T (cfgEquiv d L K ω) = exposureBits d L K hd T b0
              then cfgMass d L K pE q ω * _ else 0) / Z = _
          split_ifs <;> ring
      _ = ∑ b : Bits (nSw d L K),
            ((if (∀ v : Fin (nVert d L K), v ∉ B →
                  ∃ k ∈ Finset.range (nVert d L K + 1), ((fun z => netPerm d L K hd b z)^[k]) v ∈ allPins d L K T)
              then (if (∀ j' ∈ J, b j' = b0 j') then (∏ j' ∈ Usw, if b j' then swProb d L K pE q j' else 1 - swProb d L K pE q j') else 0)
              else 0) / ZU) *
            (if netNextPin d L K hd T b (eP.symm j).1 = (eP.symm i).1 then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [hZeq, hCondLaw b, hZU_eq]
      _ = (∑ ξ : Fin mU → Bool, if resGood netU ξ then resMass probU ξ * resS netU ξ i j else 0) / ZU := by
          simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
          congr 1
          have h1 := hsum_res_eq (fun b =>
            if netNextPin d L K hd T b (eP.symm j).1 = (eP.symm i).1 then (1 : ℝ) else 0)
          have h2 : (∑ b : Bits (nSw d L K),
              (if (∀ v : Fin (nVert d L K), v ∉ B →
                  ∃ k ∈ Finset.range (nVert d L K + 1), ((fun z => netPerm d L K hd b z)^[k]) v ∈ allPins d L K T)
                then (if (∀ j' ∈ J, b j' = b0 j') then (∏ j' ∈ Usw, if b j' then swProb d L K pE q j' else 1 - swProb d L K pE q j') else 0)
                else 0) *
              (if netNextPin d L K hd T b (eP.symm j).1 = (eP.symm i).1 then (1 : ℝ) else 0)) =
            ∑ ξ : Fin mU → Bool, if resGood netU ξ then resMass probU ξ *
              (if netNextPin d L K hd T (extBits ξ) (eP.symm j).1 = (eP.symm i).1 then (1 : ℝ) else 0) else 0 := by
            rw [← h1]
            refine Finset.sum_congr rfl fun b _ => ?_
            by_cases hhit : ∀ v : Fin (nVert d L K), v ∉ B →
                ∃ k ∈ Finset.range (nVert d L K + 1), ((fun z => netPerm d L K hd b z)^[k]) v ∈ allPins d L K T
            · simp only [eq_true hhit, ite_true]
            · simp only [eq_false hhit, ite_false, zero_mul]
          rw [h2]
          refine Finset.sum_congr rfl fun ξ _ => ?_
          by_cases hg : resGood netU ξ
          · simp only [eq_true hg, ite_true, ← hSU_eq ξ i j]
          · simp only [eq_false hg, ite_false]
      _ = ∑ ξ : Fin mU → Bool, (if resGood netU ξ then resMass probU ξ / ZU else 0) * resS netU ξ i j := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun ξ _ => ?_
          by_cases hg : resGood netU ξ
          · simp only [hg, ↓reduceIte]; ring
          · simp [hg]
      _ = HU i j := hMean i j
  refine ⟨hZU_pos, hentry, ?_⟩
  have hcard_hits : ∀ ω : Cfg d L K,
      ((torusHits d L K hd ω T).card : ℝ) =
      ∑ j ∈ TinP, ∑ i ∈ TinP,
        if netNextPin d L K hd T (cfgEquiv d L K ω) (eP.symm j).1 = (eP.symm i).1 then (1 : ℝ) else 0 :=
    fun ω => card_torusHits_eq_double_sum d L K hd hL T eP ω
  have hsum_num : (∑ ω : Cfg d L K, if exposureCfg d L K hd T ω = exposureCfg d L K hd T ω₀
        then cfgMass d L K pE q ω * ((torusHits d L K hd ω T).card : ℝ) else 0) =
      ∑ j ∈ TinP, ∑ i ∈ TinP,
        ∑ ω : Cfg d L K, if exposureCfg d L K hd T ω = exposureCfg d L K hd T ω₀
          then cfgMass d L K pE q ω *
            (if netNextPin d L K hd T (cfgEquiv d L K ω) (eP.symm j).1 = (eP.symm i).1 then (1 : ℝ) else 0)
          else 0 := by
    simp_rw [hcard_hits, Finset.mul_sum]
    have hite : ∀ ω : Cfg d L K,
        (if exposureCfg d L K hd T ω = exposureCfg d L K hd T ω₀
          then ∑ j ∈ TinP, ∑ i ∈ TinP, cfgMass d L K pE q ω *
            (if netNextPin d L K hd T (cfgEquiv d L K ω) (eP.symm j).1 = (eP.symm i).1 then (1 : ℝ) else 0)
          else 0) =
        ∑ j ∈ TinP, ∑ i ∈ TinP,
          if exposureCfg d L K hd T ω = exposureCfg d L K hd T ω₀
          then cfgMass d L K pE q ω *
            (if netNextPin d L K hd T (cfgEquiv d L K ω) (eP.symm j).1 = (eP.symm i).1 then (1 : ℝ) else 0)
          else 0 := fun ω => by
      by_cases h : exposureCfg d L K hd T ω = exposureCfg d L K hd T ω₀ <;> simp [h]
    simp_rw [hite]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
  rw [hsum_num, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => hentry i j

/-- Helper 4: Show that the reduced switch network `netU` agrees with `netPerm ∘ extBits` on `Hvert`. -/
private lemma residual_netU_apply
    (hd : 0 < d) (hL : 2 ≤ L) {pCnt qCnt mU : ℕ}
    (hmU_pos : 0 < mU)
    (Hvert : Finset (Fin (nVert d L K)))
    (J : Finset (Fin (nSw d L K)))
    (Usw : Finset (Fin (nSw d L K)))
    (hUsw_eq : Usw = Finset.univ \ J)
    (eV : {z // z ∈ Hvert} ≃ Fin pCnt ⊕ Fin qCnt)
    (eU : Fin mU ≃ {j // j ∈ Usw})
    (b0 : Bits (nSw d L K))
    (extBits : (Fin mU → Bool) → Bits (nSw d L K))
    (hext_used : ∀ ξ j, j ∈ J → extBits ξ j = b0 j)
    (hext_free : ∀ ξ (r : Fin mU), extBits ξ (eU r).1 = ξ r)
    (fixed0 : Equiv.Perm (Fin pCnt ⊕ Fin qCnt))
    (hfixed0 : ∀ z : {z // z ∈ Hvert},
      (eV.symm (fixed0 (eV z))).1 = netPerm d L K hd (extBits (fun _ => false)) z.1)
    (aU bU : Fin mU → Fin pCnt ⊕ Fin qCnt)
    (haU : ∀ r : Fin mU, (eV.symm (aU r)).1 = swA d L K hd (eU r).1)
    (hbU : ∀ r : Fin mU, (eV.symm (bU r)).1 = swB d L K hd (eU r).1)
    (ξ : Fin mU → Bool) (z : {z // z ∈ Hvert}) :
    let fixedArr : Fin mU → Equiv.Perm (Fin pCnt ⊕ Fin qCnt) := fun r => if r.val = 0 then fixed0 else 1
    let netU : Equiv.Perm (Fin pCnt ⊕ Fin qCnt) :=
      ((List.finRange mU).map (fun r => fixedArr r * (if ξ r then Equiv.swap (aU r) (bU r) else 1))).prod * 1
    (eV.symm (netU (eV z))).1 = netPerm d L K hd (extBits ξ) z.1 := by
  intro fixedArr netU
  have hnetU_eq_prod :
      netU = fixed0 * ((List.finRange mU).map (fun r =>
        if ξ r then Equiv.swap (aU r) (bU r) else 1)).prod := by
    dsimp only [netU]; rw [mul_one]
    have hmU_split : List.finRange mU = ⟨0, hmU_pos⟩ :: (List.finRange mU).tail := by
      cases h : List.finRange mU with
      | nil => have := congr_arg List.length h; simp at this; omega
      | cons hd0 tl =>
        have hget : hd0 = ⟨0, hmU_pos⟩ := by
          have := congr_arg (fun l => l[0]?) h; simp [hmU_pos] at this; exact this.symm
        subst hget; rfl
    rw [hmU_split, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, mul_assoc]
    have h0 : fixedArr ⟨0, hmU_pos⟩ = fixed0 := by simp [fixedArr]
    rw [h0]
    congr 2
    refine congr_arg List.prod (List.map_congr_left fun r hr => ?_)
    have hr_ne0 : r.val ≠ 0 := by
      have hnodup := List.nodup_finRange mU
      rw [hmU_split, List.nodup_cons] at hnodup
      intro hzero
      have hfin : (⟨0, hmU_pos⟩ : Fin mU) = r := Fin.ext hzero.symm
      exact hnodup.1 (hfin ▸ hr)
    simp [fixedArr, hr_ne0]
  rw [hnetU_eq_prod, Equiv.Perm.mul_apply]
  let bOff : Bits (nSw d L K) := extBits (fun _ => false)
  have hU_disj : ∀ r1 r2 : Fin mU, r1 ≠ r2 →
      aU r1 ≠ aU r2 ∧ aU r1 ≠ bU r2 ∧ bU r1 ≠ aU r2 ∧ bU r1 ≠ bU r2 := by
    intro r1 r2 hne
    have hinj := swEndpoints_injective d L K hd hL
    have hjne : (eU r1).1 ≠ (eU r2).1 := fun h => hne (eU.injective (Subtype.ext h))
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      have hv : swA d L K hd (eU r1).1 = swA d L K hd (eU r2).1 := by
        rw [← haU r1, ← haU r2, h]
      exact hjne (congr_arg Prod.fst (hinj (a₁ := ((eU r1).1, false)) (a₂ := ((eU r2).1, false)) hv))
    · intro h
      have hv : swA d L K hd (eU r1).1 = swB d L K hd (eU r2).1 := by
        rw [← haU r1, ← hbU r2, h]
      exact Bool.false_ne_true (congr_arg Prod.snd (hinj (a₁ := ((eU r1).1, false)) (a₂ := ((eU r2).1, true)) hv))
    · intro h
      have hv : swB d L K hd (eU r1).1 = swA d L K hd (eU r2).1 := by
        rw [← hbU r1, ← haU r2, h]
      exact Bool.false_ne_true.symm (congr_arg Prod.snd (hinj (a₁ := ((eU r1).1, true)) (a₂ := ((eU r2).1, false)) hv))
    · intro h
      have hv : swB d L K hd (eU r1).1 = swB d L K hd (eU r2).1 := by
        rw [← hbU r1, ← hbU r2, h]
      exact hjne (congr_arg Prod.fst (hinj (a₁ := ((eU r1).1, true)) (a₂ := ((eU r2).1, true)) hv))
  by_cases htouch : ∃ r : Fin mU, eV z = aU r ∨ eV z = bU r
  · rcases htouch with ⟨r, hr⟩
    obtain ⟨l1, l2, hsp⟩ := List.append_of_mem (List.mem_finRange r)
    have hnodup := List.nodup_finRange mU
    rw [hsp, List.nodup_append] at hnodup
    have hnot1 : r ∉ l1 := fun h => hnodup.2.2 r h r (List.mem_cons_self ..) rfl
    have hnot2 : r ∉ l2 := (List.nodup_cons.mp hnodup.2.1).1
    have hfix : ∀ r' : Fin mU, r' ≠ r → ∀ u, (u = aU r ∨ u = bU r) →
        (if ξ r' then Equiv.swap (aU r') (bU r') else 1) u = u := by
      intro r' hne u hu; have hd' := hU_disj r' r hne; split_ifs
      · rcases hu with rfl | rfl
        · exact Equiv.swap_apply_of_ne_of_ne hd'.1.symm hd'.2.2.1.symm
        · exact Equiv.swap_apply_of_ne_of_ne hd'.2.1.symm hd'.2.2.2.symm
      · rfl
    have hswU : ((List.finRange mU).map (fun r' => if ξ r' then Equiv.swap (aU r') (bU r') else 1)).prod (eV z) =
        (if ξ r then Equiv.swap (aU r) (bU r) else 1) (eV z) := by
      rw [hsp, List.map_append, List.map_cons, List.prod_append, List.prod_cons,
        Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      have h2 : (l2.map (fun r' => if ξ r' then Equiv.swap (aU r') (bU r') else 1)).prod (eV z) = eV z :=
        prod_disjoint_swaps_apply _ _ (fun σ hσ => by
          rcases List.mem_map.mp hσ with ⟨r', hr', rfl⟩
          exact hfix r' (fun h => hnot2 (h ▸ hr')) (eV z) hr)
      rw [h2]
      set y := (if ξ r then Equiv.swap (aU r) (bU r) else 1) (eV z)
      have hy : y = aU r ∨ y = bU r := by
        dsimp only [y]; split_ifs
        · rcases hr with h1 | h1 <;> rw [h1]
          · right; simp
          · left; simp
        · exact hr
      exact prod_disjoint_swaps_apply _ _ (fun σ hσ => by
        rcases List.mem_map.mp hσ with ⟨r', hr', rfl⟩
        exact hfix r' (fun h => hnot1 (h ▸ hr')) y hy)
    rw [hswU]
    have hz_eq : z.1 = swA d L K hd (eU r).1 ∨ z.1 = swB d L K hd (eU r).1 := by
      rcases hr with h1 | h1
      · left; rw [← haU r, ← h1, Equiv.symm_apply_apply]
      · right; rw [← hbU r, ← h1, Equiv.symm_apply_apply]
    have hbit_ext : extBits ξ (eU r).1 = ξ r := hext_free ξ r
    have hbit_off : extBits (fun _ => false) (eU r).1 = false := hext_free (fun _ => false) r
    unfold netPerm
    rw [Equiv.Perm.mul_apply, swProd_apply_eq d L K hd hL _ (eU r).1 z.1 hz_eq, hbit_ext]
    cases hξ : ξ r
    · simp only [Bool.false_eq_true, ↓reduceIte, Equiv.Perm.coe_one, id_eq]
      rw [hfixed0 z]; unfold netPerm
      rw [Equiv.Perm.mul_apply, swProd_apply_eq d L K hd hL _ (eU r).1 z.1 hz_eq, hbit_off]; simp
    · simp only [↓reduceIte]
      rcases hr with h1 | h1
      · have hzA : z.1 = swA d L K hd (eU r).1 := by rw [← haU r, ← h1, Equiv.symm_apply_apply]
        rw [h1, Equiv.swap_apply_left, hzA, Equiv.swap_apply_left]
        have hf0 := hfixed0 (eV.symm (bU r))
        rw [Equiv.apply_symm_apply, hbU r] at hf0
        rw [hf0]; unfold netPerm
        rw [Equiv.Perm.mul_apply, swProd_apply_eq d L K hd hL _ (eU r).1 _ (Or.inr rfl), hbit_off]; simp
      · have hzB : z.1 = swB d L K hd (eU r).1 := by rw [← hbU r, ← h1, Equiv.symm_apply_apply]
        rw [h1, Equiv.swap_apply_right, hzB, Equiv.swap_apply_right]
        have hf0 := hfixed0 (eV.symm (aU r))
        rw [Equiv.apply_symm_apply, haU r] at hf0
        rw [hf0]; unfold netPerm
        rw [Equiv.Perm.mul_apply, swProd_apply_eq d L K hd hL _ (eU r).1 _ (Or.inl rfl), hbit_off]; simp
  · push Not at htouch
    have hswU : ((List.finRange mU).map (fun r' => if ξ r' then Equiv.swap (aU r') (bU r') else 1)).prod (eV z) = eV z :=
      prod_disjoint_swaps_apply _ _ (fun σ hσ => by
        rcases List.mem_map.mp hσ with ⟨r', _, rfl⟩
        split_ifs
        · exact Equiv.swap_apply_of_ne_of_ne (htouch r').1 (htouch r').2
        · rfl)
    rw [hswU, hfixed0 z]
    by_cases hJ : ∃ j : Fin (nSw d L K), z.1 = swA d L K hd j ∨ z.1 = swB d L K hd j
    · rcases hJ with ⟨j, hj⟩
      have hjJ : j ∈ J := by
        by_contra hnotJ
        have hjU : j ∈ Usw := by rw [hUsw_eq]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotJ⟩
        set r := eU.symm ⟨j, hjU⟩
        have hr_eq : (eU r).1 = j := by simp [r]
        rcases hj with hA | hB
        · exact (htouch r).1 (eV.symm.injective (Subtype.ext (by rw [Equiv.symm_apply_apply, haU r, hr_eq, hA])))
        · exact (htouch r).2 (eV.symm.injective (Subtype.ext (by rw [Equiv.symm_apply_apply, hbU r, hr_eq, hB])))
      unfold netPerm
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        swProd_apply_eq d L K hd hL _ j z.1 hj, swProd_apply_eq d L K hd hL _ j z.1 hj]
      rw [hext_used _ j hjJ, hext_used _ j hjJ]
    · push Not at hJ
      unfold netPerm
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        swProd_apply_other d L K hd _ z.1 hJ, swProd_apply_other d L K hd _ z.1 hJ]

/-- Helper 5: Wire `residual_cond_eq_HU`, `residual_MU_entries`, `schur_sum_eq_inner_fExp`,
and `ext_minors_wrapper` without unfolding `eV` / `netU` during unification. -/
private lemma cond_return_wire
    (hd : 0 < d) (hL : 2 ≤ L) (hK : 0 < K) {pE q : ℝ}
    (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1) (hq0 : 0 < q) (hq1 : q < 1)
    (T : Finset (Tor d L)) (hT : T.Nonempty) (ω₀ : Cfg d L K)
    {pCnt qCnt mU : ℕ}
    (Hvert : Finset (Fin (nVert d L K)))
    (hHvert_eq : Hvert = Finset.univ \ blockedV d L K hd T (cfgEquiv d L K ω₀))
    (Usw : Finset (Fin (nSw d L K)))
    (hUsw_eq : Usw = Finset.univ \ usedSw d L K hd (blockedV d L K hd T (cfgEquiv d L K ω₀)))
    (eP : {z // z ∈ allPins d L K T} ≃ Fin pCnt)
    (eQ : {z // z ∈ Hvert \ allPins d L K T} ≃ Fin qCnt)
    (eV : {z // z ∈ Hvert} ≃ Fin pCnt ⊕ Fin qCnt)
    (heV_P : ∀ (z : {z // z ∈ Hvert}) (hz : z.1 ∈ allPins d L K T),
      eV z = Sum.inl (eP ⟨z.1, hz⟩))
    (heV_Q : ∀ (z : {z // z ∈ Hvert}) (hz : z.1 ∉ allPins d L K T),
      eV z = Sum.inr (eQ ⟨z.1, Finset.mem_sdiff.mpr ⟨z.2, hz⟩⟩))
    (heV_inv_inl : ∀ i : Fin pCnt, (eV.symm (Sum.inl i)).1 = (eP.symm i).1)
    (eU : Fin mU ≃ {j // j ∈ Usw})
    (extBits : (Fin mU → Bool) → Bits (nSw d L K))
    (hext_used : ∀ ξ j, j ∈ usedSw d L K hd (blockedV d L K hd T (cfgEquiv d L K ω₀)) →
      extBits ξ j = cfgEquiv d L K ω₀ j)
    (hext_free : ∀ ξ (r : Fin mU), extBits ξ (eU r).1 = ξ r)
    (netU : (Fin mU → Bool) → Equiv.Perm (Fin pCnt ⊕ Fin qCnt))
    (hnetU_apply : ∀ (ξ : Fin mU → Bool) (z : {z // z ∈ Hvert}),
      (eV.symm (netU ξ (eV z))).1 = netPerm d L K hd (extBits ξ) z.1)
    (hZ : 0 < ∑ ω : Cfg d L K,
      if exposureCfg d L K hd T ω = exposureCfg d L K hd T ω₀ then cfgMass d L K pE q ω else 0)
    (hResPos : 0 < ∑ b : Bits (nSw d L K),
      if (∀ v : Fin (nVert d L K), v ∉ blockedV d L K hd T (cfgEquiv d L K ω₀) →
        ∃ k ∈ Finset.range (nVert d L K + 1), ((fun z => netPerm d L K hd b z)^[k]) v ∈ allPins d L K T)
      then (if (∀ j ∈ usedSw d L K hd (blockedV d L K hd T (cfgEquiv d L K ω₀)), b j = cfgEquiv d L K ω₀ j)
        then (∏ j ∈ Usw, if b j then swProb d L K pE q j else 1 - swProb d L K pE q j) else 0)
      else 0)
    (hCondLaw : ∀ b : Bits (nSw d L K),
      (if exposureBits d L K hd T b = exposureBits d L K hd T (cfgEquiv d L K ω₀)
        then bitsMass d L K pE q b else 0) /
      (∑ b' : Bits (nSw d L K),
        if exposureBits d L K hd T b' = exposureBits d L K hd T (cfgEquiv d L K ω₀)
        then bitsMass d L K pE q b' else 0) =
      (if (∀ v : Fin (nVert d L K), v ∉ blockedV d L K hd T (cfgEquiv d L K ω₀) →
          ∃ k ∈ Finset.range (nVert d L K + 1), ((fun z => netPerm d L K hd b z)^[k]) v ∈ allPins d L K T)
        then (if (∀ j ∈ usedSw d L K hd (blockedV d L K hd T (cfgEquiv d L K ω₀)), b j = cfgEquiv d L K ω₀ j)
          then (∏ j ∈ Usw, if b j then swProb d L K pE q j else 1 - swProb d L K pE q j) else 0)
        else 0) /
      (∑ b' : Bits (nSw d L K),
        if (∀ v : Fin (nVert d L K), v ∉ blockedV d L K hd T (cfgEquiv d L K ω₀) →
          ∃ k ∈ Finset.range (nVert d L K + 1), ((fun z => netPerm d L K hd b' z)^[k]) v ∈ allPins d L K T)
        then (if (∀ j ∈ usedSw d L K hd (blockedV d L K hd T (cfgEquiv d L K ω₀)), b' j = cfgEquiv d L K ω₀ j)
          then (∏ j ∈ Usw, if b' j then swProb d L K pE q j else 1 - swProb d L K pE q j) else 0)
        else 0))
    (hExt :
      let probU : Fin mU → ℝ := fun r => swProb d L K pE q (eU r).1
      let MU : Matrix (Fin pCnt ⊕ Fin qCnt) (Fin pCnt ⊕ Fin qCnt) ℝ :=
        ∑ ξ : Fin mU → Bool, resMass probU ξ • resPermMat netU ξ
      let AU : Matrix (Fin pCnt) (Fin pCnt) ℝ := fun i j => MU (Sum.inl i) (Sum.inl j)
      let BU : Matrix (Fin pCnt) (Fin qCnt) ℝ := fun i j => MU (Sum.inl i) (Sum.inr j)
      let CU : Matrix (Fin qCnt) (Fin pCnt) ℝ := fun i j => MU (Sum.inr i) (Sum.inl j)
      let QU : Matrix (Fin qCnt) (Fin qCnt) ℝ := fun i j => MU (Sum.inr i) (Sum.inr j)
      let HU : Matrix (Fin pCnt) (Fin pCnt) ℝ := AU + BU * (1 - QU)⁻¹ * CU
      let ZU : ℝ := ∑ ξ : Fin mU → Bool, if resGood netU ξ then resMass probU ξ else 0
      0 < ZU →
        0 < Matrix.det (1 - QU) ∧
        ∀ i j, (∑ ξ, (if resGood netU ξ then resMass probU ξ / ZU else 0) * resS netU ξ i j) = HU i j) :
    ((∑ ω : Cfg d L K, if exposureCfg d L K hd T ω = exposureCfg d L K hd T ω₀
        then cfgMass d L K pE q ω * ((torusHits d L K hd ω T).card : ℝ) else 0) /
      (∑ ω : Cfg d L K, if exposureCfg d L K hd T ω = exposureCfg d L K hd T ω₀
        then cfgMass d L K pE q ω else 0) =
      ipT d L ((Umat d L K hd pE q T ω₀).mulVec (etaT d L T))
        (fExp d L K hd hp0 hp1 hq0 hq1 T hT ω₀)) ∧
    (∀ x ∈ T, ∀ y ∈ T, ∃ f_y : Tor d L → ℝ,
      (∀ z ∈ T, f_y z = if z = y then 1 else 0) ∧
      (∀ z, z ∉ T → f_y z = ((Umat d L K hd pE q T ω₀).transpose.mulVec f_y) z) ∧
      (∑ ω : Cfg d L K, if exposureCfg d L K hd T ω = exposureCfg d L K hd T ω₀
        then cfgMass d L K pE q ω * (if torusHitsPair d L K hd ω T x y then (1 : ℝ) else 0) else 0) /
      (∑ ω : Cfg d L K, if exposureCfg d L K hd T ω = exposureCfg d L K hd T ω₀
        then cfgMass d L K pE q ω else 0) =
        ((Umat d L K hd pE q T ω₀).transpose.mulVec f_y) x) := by
  let probU : Fin mU → ℝ := fun r => swProb d L K pE q (eU r).1
  let MU : Matrix (Fin pCnt ⊕ Fin qCnt) (Fin pCnt ⊕ Fin qCnt) ℝ :=
    ∑ ξ : Fin mU → Bool, resMass probU ξ • resPermMat netU ξ
  let AU : Matrix (Fin pCnt) (Fin pCnt) ℝ := fun i j => MU (Sum.inl i) (Sum.inl j)
  let BU : Matrix (Fin pCnt) (Fin qCnt) ℝ := fun i j => MU (Sum.inl i) (Sum.inr j)
  let CU : Matrix (Fin qCnt) (Fin pCnt) ℝ := fun i j => MU (Sum.inr i) (Sum.inl j)
  let QU : Matrix (Fin qCnt) (Fin qCnt) ℝ := fun i j => MU (Sum.inr i) (Sum.inr j)
  let HU : Matrix (Fin pCnt) (Fin pCnt) ℝ := AU + BU * (1 - QU)⁻¹ * CU
  have ⟨hZU_pos, hentry, hEq_HU⟩ := residual_cond_eq_HU d L K hd hL T ω₀ Hvert hHvert_eq Usw hUsw_eq
    eP eQ eV heV_P heV_inv_inl eU extBits hext_used hext_free
    netU hnetU_apply hZ hResPos hCondLaw HU (fun hpos => (hExt hpos).2)
  have hdetQ_pos : 0 < Matrix.det ((1 : Matrix (Fin qCnt) (Fin qCnt) ℝ) -
      Matrix.of (fun i j => MU (Sum.inr i) (Sum.inr j))) := (hExt hZU_pos).1
  have ⟨hMU_layer, hMU_seam⟩ := residual_MU_entries d L K hd hL (pE := pE) (q := q) T ω₀ Hvert
    hHvert_eq Usw hUsw_eq eV eU extBits hext_used hext_free netU hnetU_apply
  refine ⟨?_, fun x hx y hy => ?_⟩
  · rw [hEq_HU]
    exact schur_sum_eq_inner_fExp d L K hd hL hK hp0 hp1 hq0 hq1 T hT ω₀ Hvert hHvert_eq
      eP eQ eV heV_P heV_Q MU hdetQ_pos hMU_layer hMU_seam
  · exact schur_pair_eq_inner d L K hd hL hK T ω₀ Hvert hHvert_eq eP eQ eV heV_P heV_Q
      MU hdetQ_pos hMU_layer hMU_seam HU rfl hentry hx hy

/-- Helper 6a: Abstract wrapper around `TothSoftPinsAndCompleteExposure.2` (avoids unfolding `netPerm`). -/
private lemma soft_pins_abstract {n m : ℕ} (base : Equiv.Perm (Fin n))
    (a b : Fin m → Fin n) (p : Fin m → ℝ) (P : Finset (Fin n))
    (net : Bits m → Equiv.Perm (Fin n))
    (blocked : Bits m → Finset (Fin n))
    (used : Finset (Fin n) → Finset (Fin m))
    (hinj : Function.Injective (fun z : Fin m × Bool => if z.2 then b z.1 else a z.1))
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (hnet : ∀ ω : Bits m, net ω = base * ((List.finRange m).map
      (fun j => if ω j then Equiv.swap (a j) (b j) else 1)).prod)
    (hblk : ∀ ω : Bits m, ∀ v : Fin n, v ∈ blocked ω ↔
      ∀ k ∈ Finset.range (n + 1), ((fun z => net ω z)^[k]) v ∉ P)
    (hused : ∀ B : Finset (Fin n), ∀ j : Fin m, j ∈ used B ↔ a j ∈ B ∨ b j ∈ B)
    (ω₀ : Bits m) :
    let mass := fun ω : Bits m => ∏ j, if ω j then p j else 1 - p j
    let exposure := fun ω : Bits m => (blocked ω, (used (blocked ω)).image (fun j => (j, ω j)))
    let B := blocked ω₀
    let J := used B
    let Usw := (Finset.univ : Finset (Fin m)) \ J
    (0 < ∑ ω : Bits m, if exposure ω = exposure ω₀ then mass ω else 0) →
    (∀ ω : Bits m, (∀ j ∈ J, ω j = ω₀ j) → ∀ j ∈ J, ∀ v : Fin n,
      (v = a j ∨ v = b j) → net ω v = net ω₀ v) ∧
    (0 < ∑ ω : Bits m,
      if (∀ v : Fin n, v ∉ B → ∃ k ∈ Finset.range (n + 1), ((fun z => net ω z)^[k]) v ∈ P)
      then (if (∀ j ∈ J, ω j = ω₀ j) then (∏ j ∈ Usw, if ω j then p j else 1 - p j) else 0)
      else 0) ∧
    (∀ ω : Bits m,
      (if exposure ω = exposure ω₀ then mass ω else 0) /
      (∑ ω' : Bits m, if exposure ω' = exposure ω₀ then mass ω' else 0) =
      (if (∀ v : Fin n, v ∉ B → ∃ k ∈ Finset.range (n + 1), ((fun z => net ω z)^[k]) v ∈ P)
        then (if (∀ j ∈ J, ω j = ω₀ j) then (∏ j ∈ Usw, if ω j then p j else 1 - p j) else 0)
        else 0) /
      (∑ ω' : Bits m,
        if (∀ v : Fin n, v ∉ B → ∃ k ∈ Finset.range (n + 1), ((fun z => net ω' z)^[k]) v ∈ P)
        then (if (∀ j ∈ J, ω' j = ω₀ j) then (∏ j ∈ Usw, if ω' j then p j else 1 - p j) else 0)
        else 0)) := by
  intro mass exposure B J Usw hZ
  have hSoft := (Conjectures.EdgePublic.TothSoftPinsAndCompleteExposure).2
    n m base a b p P hinj hp ω₀
  dsimp only at hSoft
  have hblk_eq : ∀ ω : Bits m,
      Finset.univ.filter (fun v : Fin n =>
        @decide (∀ k ∈ Finset.range (n + 1),
          ((fun z => (base * ((List.finRange m).map
            (fun j => if ω j then Equiv.swap (a j) (b j) else 1)).prod) z)^[k]) v ∉ P) _) =
      blocked ω := fun ω => by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, hblk, hnet]
  have hused_eq : ∀ B' : Finset (Fin n),
      Finset.univ.filter (fun j : Fin m => @decide (a j ∈ B' ∨ b j ∈ B') _) = used B' := fun B' => by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, hused]
  have hExp_eq : ∀ ω : Bits m,
      (Finset.univ.filter (fun v : Fin n =>
          @decide (∀ k ∈ Finset.range (n + 1),
            ((fun z => (base * ((List.finRange m).map
              (fun j => if ω j then Equiv.swap (a j) (b j) else 1)).prod) z)^[k]) v ∉ P) _),
        (Finset.univ.filter (fun j : Fin m => @decide (a j ∈
          Finset.univ.filter (fun v : Fin n =>
            @decide (∀ k ∈ Finset.range (n + 1),
              ((fun z => (base * ((List.finRange m).map
                (fun j => if ω j then Equiv.swap (a j) (b j) else 1)).prod) z)^[k]) v ∉ P) _) ∨
          b j ∈ Finset.univ.filter (fun v : Fin n =>
            @decide (∀ k ∈ Finset.range (n + 1),
              ((fun z => (base * ((List.finRange m).map
                (fun j => if ω j then Equiv.swap (a j) (b j) else 1)).prod) z)^[k]) v ∉ P) _)) _)).image
          (fun j => (j, ω j))) = exposure ω := fun ω => by
    dsimp only [exposure]
    rw [hblk_eq ω, hused_eq (blocked ω)]
  have hZ_toth : 0 < ∑ ω : Bits m,
      if (Finset.univ.filter (fun v : Fin n =>
          @decide (∀ k ∈ Finset.range (n + 1),
            ((fun z => (base * ((List.finRange m).map
              (fun j => if ω j then Equiv.swap (a j) (b j) else 1)).prod) z)^[k]) v ∉ P) _),
        (Finset.univ.filter (fun j : Fin m => @decide (a j ∈
          Finset.univ.filter (fun v : Fin n =>
            @decide (∀ k ∈ Finset.range (n + 1),
              ((fun z => (base * ((List.finRange m).map
                (fun j => if ω j then Equiv.swap (a j) (b j) else 1)).prod) z)^[k]) v ∉ P) _) ∨
          b j ∈ Finset.univ.filter (fun v : Fin n =>
            @decide (∀ k ∈ Finset.range (n + 1),
              ((fun z => (base * ((List.finRange m).map
                (fun j => if ω j then Equiv.swap (a j) (b j) else 1)).prod) z)^[k]) v ∉ P) _)) _)).image
          (fun j => (j, ω j))) =
        (Finset.univ.filter (fun v : Fin n =>
          @decide (∀ k ∈ Finset.range (n + 1),
            ((fun z => (base * ((List.finRange m).map
              (fun j => if ω₀ j then Equiv.swap (a j) (b j) else 1)).prod) z)^[k]) v ∉ P) _),
        (Finset.univ.filter (fun j : Fin m => @decide (a j ∈
          Finset.univ.filter (fun v : Fin n =>
            @decide (∀ k ∈ Finset.range (n + 1),
              ((fun z => (base * ((List.finRange m).map
                (fun j => if ω₀ j then Equiv.swap (a j) (b j) else 1)).prod) z)^[k]) v ∉ P) _) ∨
          b j ∈ Finset.univ.filter (fun v : Fin n =>
            @decide (∀ k ∈ Finset.range (n + 1),
              ((fun z => (base * ((List.finRange m).map
                (fun j => if ω₀ j then Equiv.swap (a j) (b j) else 1)).prod) z)^[k]) v ∉ P) _)) _)).image
          (fun j => (j, ω₀ j)))
      then mass ω else 0 := by
    refine lt_of_lt_of_eq hZ (Finset.sum_congr rfl fun ω _ => ?_)
    have hEq := hExp_eq ω
    have hEq0 := hExp_eq ω₀
    by_cases h : exposure ω = exposure ω₀
    · have h' : _ = _ := hEq.trans (h.trans hEq0.symm)
      simp only [eq_true h, eq_true h', ite_true]
    · have h' : ¬ (_ = _) := fun hh => h (hEq.symm.trans (hh.trans hEq0))
      simp only [eq_false h, eq_false h', ite_false]
  obtain ⟨_, hAgreeNet, _, hResPos0, hCondLaw0⟩ := hSoft hZ_toth
  have hB0 : Finset.univ.filter (fun v : Fin n =>
      @decide (∀ k ∈ Finset.range (n + 1),
        ((fun z => (base * ((List.finRange m).map
          (fun j => if ω₀ j then Equiv.swap (a j) (b j) else 1)).prod) z)^[k]) v ∉ P) _) = B :=
    hblk_eq ω₀
  have hJ0 : Finset.univ.filter (fun j : Fin m => @decide (a j ∈
      Finset.univ.filter (fun v : Fin n =>
        @decide (∀ k ∈ Finset.range (n + 1),
          ((fun z => (base * ((List.finRange m).map
            (fun j => if ω₀ j then Equiv.swap (a j) (b j) else 1)).prod) z)^[k]) v ∉ P) _) ∨
      b j ∈ Finset.univ.filter (fun v : Fin n =>
        @decide (∀ k ∈ Finset.range (n + 1),
          ((fun z => (base * ((List.finRange m).map
            (fun j => if ω₀ j then Equiv.swap (a j) (b j) else 1)).prod) z)^[k]) v ∉ P) _)) _) = J := by
    rw [hB0]; exact hused_eq B
  have hAgree : ∀ ω : Bits m, (∀ j ∈ J, ω j = ω₀ j) → ∀ j ∈ J, ∀ v : Fin n,
      (v = a j ∨ v = b j) → net ω v = net ω₀ v := by
    intro ω hω j hj v hv
    rw [hnet ω, hnet ω₀]
    exact hAgreeNet ω (fun j' hj' => hω j' (hJ0 ▸ hj')) j (hJ0.symm ▸ hj) v hv
  have hResTerm : ∀ (ω : Bits m) (B' : Finset (Fin n)) (J' : Finset (Fin m)),
      B' = B → J' = J →
      ∀ (i1 : Decidable (∀ v : Fin n, v ∉ B' → ∃ k ∈ Finset.range (n + 1),
          ((fun z => (base * ((List.finRange m).map
            (fun j => if ω j then Equiv.swap (a j) (b j) else 1)).prod) z)^[k]) v ∈ P))
        (i2 : Decidable (∀ j ∈ J', ω j = ω₀ j)),
      @ite ℝ _ i1 (@ite ℝ _ i2 (∏ j ∈ (Finset.univ : Finset (Fin m)) \ J', if ω j then p j else 1 - p j) 0) 0 =
      (if (∀ v : Fin n, v ∉ B → ∃ k ∈ Finset.range (n + 1), ((fun z => net ω z)^[k]) v ∈ P)
        then (if (∀ j ∈ J, ω j = ω₀ j) then (∏ j ∈ Usw, if ω j then p j else 1 - p j) else 0)
        else 0) := by
    intro ω B' J' hBB hJJ i1 i2
    subst hBB; subst hJJ
    have hnetw := hnet ω
    by_cases h1 : ∀ v : Fin n, v ∉ B → ∃ k ∈ Finset.range (n + 1), ((fun z => net ω z)^[k]) v ∈ P
    · have h1' : ∀ v : Fin n, v ∉ B → ∃ k ∈ Finset.range (n + 1),
          ((fun z => (base * ((List.finRange m).map
            (fun j => if ω j then Equiv.swap (a j) (b j) else 1)).prod) z)^[k]) v ∈ P := by
        simpa only [← hnetw] using h1
      by_cases h2 : ∀ j ∈ J, ω j = ω₀ j
      · simp only [eq_true h1, eq_true h1', eq_true h2, ite_true]; rfl
      · simp only [eq_true h1, eq_true h1', eq_false h2, ite_true, ite_false]
    · have h1' : ¬ (∀ v : Fin n, v ∉ B → ∃ k ∈ Finset.range (n + 1),
          ((fun z => (base * ((List.finRange m).map
            (fun j => if ω j then Equiv.swap (a j) (b j) else 1)).prod) z)^[k]) v ∈ P) := by
        simpa only [← hnetw] using h1
      simp only [eq_false h1, eq_false h1', ite_false]
  have hResPos : 0 < ∑ ω : Bits m,
      if (∀ v : Fin n, v ∉ B → ∃ k ∈ Finset.range (n + 1), ((fun z => net ω z)^[k]) v ∈ P)
      then (if (∀ j ∈ J, ω j = ω₀ j) then (∏ j ∈ Usw, if ω j then p j else 1 - p j) else 0)
      else 0 :=
    lt_of_lt_of_eq hResPos0 (Finset.sum_congr rfl fun ω _ => hResTerm ω _ _ hB0 hJ0 _ _)
  refine ⟨hAgree, hResPos, fun ω => ?_⟩
  have h0 := hCondLaw0 ω
  have hExpL : ∀ ω' : Bits m,
      (if exposure ω' = exposure ω₀ then mass ω' else 0) =
      (if (Finset.univ.filter (fun v : Fin n =>
          @decide (∀ k ∈ Finset.range (n + 1),
            ((fun z => (base * ((List.finRange m).map
              (fun j => if ω' j then Equiv.swap (a j) (b j) else 1)).prod) z)^[k]) v ∉ P) _),
        (Finset.univ.filter (fun j : Fin m => @decide (a j ∈
          Finset.univ.filter (fun v : Fin n =>
            @decide (∀ k ∈ Finset.range (n + 1),
              ((fun z => (base * ((List.finRange m).map
                (fun j => if ω' j then Equiv.swap (a j) (b j) else 1)).prod) z)^[k]) v ∉ P) _) ∨
          b j ∈ Finset.univ.filter (fun v : Fin n =>
            @decide (∀ k ∈ Finset.range (n + 1),
              ((fun z => (base * ((List.finRange m).map
                (fun j => if ω' j then Equiv.swap (a j) (b j) else 1)).prod) z)^[k]) v ∉ P) _)) _)).image
          (fun j => (j, ω' j))) =
        (Finset.univ.filter (fun v : Fin n =>
          @decide (∀ k ∈ Finset.range (n + 1),
            ((fun z => (base * ((List.finRange m).map
              (fun j => if ω₀ j then Equiv.swap (a j) (b j) else 1)).prod) z)^[k]) v ∉ P) _),
        (Finset.univ.filter (fun j : Fin m => @decide (a j ∈
          Finset.univ.filter (fun v : Fin n =>
            @decide (∀ k ∈ Finset.range (n + 1),
              ((fun z => (base * ((List.finRange m).map
                (fun j => if ω₀ j then Equiv.swap (a j) (b j) else 1)).prod) z)^[k]) v ∉ P) _) ∨
          b j ∈ Finset.univ.filter (fun v : Fin n =>
            @decide (∀ k ∈ Finset.range (n + 1),
              ((fun z => (base * ((List.finRange m).map
                (fun j => if ω₀ j then Equiv.swap (a j) (b j) else 1)).prod) z)^[k]) v ∉ P) _)) _)).image
          (fun j => (j, ω₀ j))) then mass ω' else 0) := fun ω' => by
    have hEq := hExp_eq ω'
    have hEq0 := hExp_eq ω₀
    by_cases h : exposure ω' = exposure ω₀
    · have h' : _ = _ := hEq.trans (h.trans hEq0.symm)
      simp only [eq_true h, eq_true h', ite_true]
    · have h' : ¬ (_ = _) := fun hh => h (hEq.symm.trans (hh.trans hEq0))
      simp only [eq_false h, eq_false h', ite_false]
  exact ((congr_arg₂ (· / ·) (hExpL ω) (Finset.sum_congr rfl fun ω' _ => hExpL ω')).trans h0).trans
    (congr_arg₂ (· / ·) (hResTerm ω _ _ hB0 hJ0 _ _)
      (Finset.sum_congr rfl fun ω' _ => hResTerm ω' _ _ hB0 hJ0 _ _))

/-- Helper 6: Instantiate `soft_pins_abstract` for our layered switch network. -/
private lemma soft_pins_wrapper
    (hd : 0 < d) (hL : 2 ≤ L) {pE q : ℝ}
    (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1) (hq0 : 0 < q) (hq1 : q < 1)
    (T : Finset (Tor d L)) (ω₀ : Cfg d L K)
    (hZbits : 0 < ∑ b : Bits (nSw d L K),
      if exposureBits d L K hd T b = exposureBits d L K hd T (cfgEquiv d L K ω₀)
      then bitsMass d L K pE q b else 0) :
    let b0 := cfgEquiv d L K ω₀
    let B := blockedV d L K hd T b0
    let J := usedSw d L K hd B
    let Usw := (Finset.univ : Finset (Fin (nSw d L K))) \ J
    (∀ b : Bits (nSw d L K), (∀ j ∈ J, b j = b0 j) → ∀ j ∈ J, ∀ v : Fin (nVert d L K),
      (v = swA d L K hd j ∨ v = swB d L K hd j) → netPerm d L K hd b v = netPerm d L K hd b0 v) ∧
    (0 < ∑ b : Bits (nSw d L K),
      if (∀ v : Fin (nVert d L K), v ∉ B →
        ∃ k ∈ Finset.range (nVert d L K + 1), ((fun z => netPerm d L K hd b z)^[k]) v ∈ allPins d L K T)
      then (if (∀ j ∈ J, b j = b0 j)
        then (∏ j ∈ Usw, if b j then swProb d L K pE q j else 1 - swProb d L K pE q j) else 0)
      else 0) ∧
    (∀ b : Bits (nSw d L K),
      (if exposureBits d L K hd T b = exposureBits d L K hd T b0
        then bitsMass d L K pE q b else 0) /
      (∑ b' : Bits (nSw d L K),
        if exposureBits d L K hd T b' = exposureBits d L K hd T b0
        then bitsMass d L K pE q b' else 0) =
      (if (∀ v : Fin (nVert d L K), v ∉ B →
          ∃ k ∈ Finset.range (nVert d L K + 1), ((fun z => netPerm d L K hd b z)^[k]) v ∈ allPins d L K T)
        then (if (∀ j ∈ J, b j = b0 j)
          then (∏ j ∈ Usw, if b j then swProb d L K pE q j else 1 - swProb d L K pE q j) else 0)
        else 0) /
      (∑ b' : Bits (nSw d L K),
        if (∀ v : Fin (nVert d L K), v ∉ B →
          ∃ k ∈ Finset.range (nVert d L K + 1), ((fun z => netPerm d L K hd b' z)^[k]) v ∈ allPins d L K T)
        then (if (∀ j ∈ J, b' j = b0 j)
          then (∏ j ∈ Usw, if b' j then swProb d L K pE q j else 1 - swProb d L K pE q j) else 0)
        else 0)) := by
  have hprob : ∀ j : Fin (nSw d L K), 0 ≤ swProb d L K pE q j ∧ swProb d L K pE q j ≤ 1 := by
    intro j; unfold swProb; cases (swEquiv d L K).symm j
    · exact ⟨hp0, hp1⟩
    · exact ⟨hq0.le, hq1.le⟩
  exact soft_pins_abstract (basePerm d L K) (swA d L K hd) (swB d L K hd)
    (swProb d L K pE q) (allPins d L K T) (netPerm d L K hd)
    (blockedV d L K hd T) (usedSw d L K hd)
    (swEndpoints_injective d L K hd hL) hprob
    (fun _ => rfl)
    (fun b v => by simp [blockedV])
    (fun B j => by simp [usedSw])
    (cfgEquiv d L K ω₀) hZbits

/-- **Conditional Next-Pin Mean Identity (total & directed pair)**:
For every exposure class `ω₀` of positive weight `Z > 0`, the conditional expectations of
`|torusHits ω T|` and `1_{torusHitsPair ω T x y}` equal `⟨Umat ω₀ η_T, fExp ω₀⟩` and `(Uᵀ f_y) x`. -/
private theorem cond_return_and_pair_eq_inner (hd : 0 < d) (hL : 2 ≤ L) (hK : 0 < K) {pE q : ℝ}
    (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1) (hq0 : 0 < q) (hq1 : q < 1)
    (T : Finset (Tor d L)) (hT : T.Nonempty) (ω₀ : Cfg d L K)
    (hZ : 0 < ∑ ω : Cfg d L K,
      if exposureCfg d L K hd T ω = exposureCfg d L K hd T ω₀ then cfgMass d L K pE q ω else 0) :
    ((∑ ω : Cfg d L K, if exposureCfg d L K hd T ω = exposureCfg d L K hd T ω₀
        then cfgMass d L K pE q ω * ((torusHits d L K hd ω T).card : ℝ) else 0) /
      (∑ ω : Cfg d L K, if exposureCfg d L K hd T ω = exposureCfg d L K hd T ω₀
        then cfgMass d L K pE q ω else 0) =
      ipT d L ((Umat d L K hd pE q T ω₀).mulVec (etaT d L T))
        (fExp d L K hd hp0 hp1 hq0 hq1 T hT ω₀)) ∧
    (∀ x ∈ T, ∀ y ∈ T, ∃ f_y : Tor d L → ℝ,
      (∀ z ∈ T, f_y z = if z = y then 1 else 0) ∧
      (∀ z, z ∉ T → f_y z = ((Umat d L K hd pE q T ω₀).transpose.mulVec f_y) z) ∧
      (∑ ω : Cfg d L K, if exposureCfg d L K hd T ω = exposureCfg d L K hd T ω₀
        then cfgMass d L K pE q ω * (if torusHitsPair d L K hd ω T x y then (1 : ℝ) else 0) else 0) /
      (∑ ω : Cfg d L K, if exposureCfg d L K hd T ω = exposureCfg d L K hd T ω₀
        then cfgMass d L K pE q ω else 0) =
        ((Umat d L K hd pE q T ω₀).transpose.mulVec f_y) x) := by
  have hprob : ∀ j : Fin (nSw d L K), 0 ≤ swProb d L K pE q j ∧ swProb d L K pE q j ≤ 1 := by
    intro j; unfold swProb; cases (swEquiv d L K).symm j
    · exact ⟨hp0, hp1⟩
    · exact ⟨hq0.le, hq1.le⟩
  set b0 := cfgEquiv d L K ω₀
  set B := blockedV d L K hd T b0
  set J := usedSw d L K hd B
  set P := allPins d L K T
  set Hvert := (Finset.univ : Finset (Fin (nVert d L K))) \ B
  set Usw := (Finset.univ : Finset (Fin (nSw d L K))) \ J
  have hZbits : 0 < ∑ b : Bits (nSw d L K),
      if exposureBits d L K hd T b = exposureBits d L K hd T b0
      then bitsMass d L K pE q b else 0 := by
    have heq : (∑ b : Bits (nSw d L K),
        if exposureBits d L K hd T b = exposureBits d L K hd T b0
        then bitsMass d L K pE q b else 0) =
      (∑ ω : Cfg d L K,
        if exposureCfg d L K hd T ω = exposureCfg d L K hd T ω₀
        then cfgMass d L K pE q ω else 0) := by
      rw [← (cfgEquiv d L K).sum_comp]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [bitsMass_cfgEquiv]; rfl
    linarith
  obtain ⟨hAgreeNet, hResPos, hCondLaw⟩ :=
    soft_pins_wrapper d L K hd hL hp0 hp1 hq0 hq1 T ω₀ hZbits
  have hP_sub_H : P ⊆ Hvert := by
    intro z hz
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hB =>
      Finset.disjoint_left.mp (blockedV_disjoint_allPins d L K hd T b0) hB hz⟩
  set pCnt := P.card
  set qCnt := (Hvert \ P).card
  set mU := Usw.card
  have hmU_pos : 0 < mU := by
    rcases hT with ⟨x0, hx0⟩
    have hnotB : x0 ∉ blockedAt d L K hd T ω₀ 0 :=
      Finset.disjoint_left.mp (disjoint_T_blockedAt_zero d L K hd T ω₀) hx0
    have hnotJ : swEquiv d L K (Sum.inr x0) ∉ J := by
      rwa [pinSw_mem_usedSw_iff d L K hd hL T ω₀ x0]
    exact Finset.card_pos.mpr ⟨swEquiv d L K (Sum.inr x0),
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotJ⟩⟩
  let eP : {z // z ∈ P} ≃ Fin pCnt := Fintype.equivFinOfCardEq (Fintype.card_coe P)
  let eQ : {z // z ∈ Hvert \ P} ≃ Fin qCnt := Fintype.equivFinOfCardEq (Fintype.card_coe (Hvert \ P))
  let eU : Fin mU ≃ {j // j ∈ Usw} := (Fintype.equivFinOfCardEq (Fintype.card_coe Usw)).symm
  let eV : {z // z ∈ Hvert} ≃ Fin pCnt ⊕ Fin qCnt :=
    { toFun := fun z =>
        if hz : z.1 ∈ P then Sum.inl (eP ⟨z.1, hz⟩)
        else Sum.inr (eQ ⟨z.1, Finset.mem_sdiff.mpr ⟨z.2, hz⟩⟩)
      invFun := fun s => match s with
        | Sum.inl i => ⟨(eP.symm i).1, hP_sub_H (eP.symm i).2⟩
        | Sum.inr j => ⟨(eQ.symm j).1, (Finset.mem_sdiff.mp (eQ.symm j).2).1⟩
      left_inv := fun z => by by_cases hz : z.1 ∈ P <;> simp [hz]
      right_inv := fun s => by
        cases s with
        | inl i => simp [(eP.symm i).2]
        | inr j => simp [(Finset.mem_sdiff.mp (eQ.symm j).2).2] }
  let extBits : (Fin mU → Bool) → Bits (nSw d L K) := fun ξ j =>
    if hj : j ∈ J then b0 j else ξ (eU.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩⟩)
  have hnet_pres_B : ∀ (b : Bits (nSw d L K)), (∀ j ∈ J, b j = b0 j) →
      ∀ z : Fin (nVert d L K), z ∈ B → netPerm d L K hd b z = netPerm d L K hd b0 z := by
    intro b hagree z hz
    by_cases htouch : ∃ j : Fin (nSw d L K), z = swA d L K hd j ∨ z = swB d L K hd j
    · rcases htouch with ⟨j, hj⟩
      have hjJ : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true (by
        rcases hj with rfl | rfl; exact Or.inl hz; exact Or.inr hz)⟩
      exact hAgreeNet b hagree j hjJ z hj
    · push Not at htouch
      unfold netPerm
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        swProd_apply_other d L K hd b z htouch, swProd_apply_other d L K hd b0 z htouch]
  have hnet_pres_H : ∀ (b : Bits (nSw d L K)), (∀ j ∈ J, b j = b0 j) →
      ∀ z : Fin (nVert d L K), z ∈ Hvert → netPerm d L K hd b z ∈ Hvert := by
    intro b hagree z hz
    rw [Finset.mem_sdiff] at hz ⊢
    refine ⟨Finset.mem_univ _, fun hB => hz.2 ?_⟩
    set y := (netPerm d L K hd b0).symm (netPerm d L K hd b z)
    have hyB : y ∈ B := by
      have h1 := (blockedV_apply_iff d L K hd T b0 y).mp
      simp only [y, Equiv.apply_symm_apply] at h1; exact h1 hB
    have heq := hnet_pres_B b hagree y hyB
    simp only [y, Equiv.apply_symm_apply] at heq
    exact ((netPerm d L K hd b).injective heq) ▸ hyB
  let bOff : Bits (nSw d L K) := extBits (fun _ => false)
  have hbOff_agree : ∀ j ∈ J, bOff j = b0 j := fun j hj => by simp [bOff, extBits, hj]
  have hbOff_inv : ∀ z : Fin (nVert d L K), z ∈ Hvert → (netPerm d L K hd bOff).symm z ∈ Hvert := by
    intro z hz
    rw [Finset.mem_sdiff] at hz ⊢
    refine ⟨Finset.mem_univ _, fun hB => hz.2 ?_⟩
    have h1 := hnet_pres_B bOff hbOff_agree _ hB
    simp only [Equiv.apply_symm_apply] at h1
    exact h1.symm ▸ (blockedV_apply_iff d L K hd T b0 _).mpr hB
  let fixedH : Equiv.Perm {z // z ∈ Hvert} :=
    { toFun := fun z => ⟨netPerm d L K hd bOff z.1, hnet_pres_H bOff hbOff_agree z.1 z.2⟩
      invFun := fun z => ⟨(netPerm d L K hd bOff).symm z.1, hbOff_inv z.1 z.2⟩
      left_inv := fun z => Subtype.ext (Equiv.symm_apply_apply _ _)
      right_inv := fun z => Subtype.ext (Equiv.apply_symm_apply _ _) }
  let fixed0 : Equiv.Perm (Fin pCnt ⊕ Fin qCnt) := eV.permCongr fixedH
  let fixedArr : Fin mU → Equiv.Perm (Fin pCnt ⊕ Fin qCnt) :=
    fun r => if r.val = 0 then fixed0 else 1
  have hU_in_H : ∀ r : Fin mU, swA d L K hd (eU r).1 ∈ Hvert ∧ swB d L K hd (eU r).1 ∈ Hvert := by
    intro r
    have hnotJ : (eU r).1 ∉ J := (Finset.mem_sdiff.mp (eU r).2).2
    have hnot : ¬ (swA d L K hd (eU r).1 ∈ B ∨ swB d L K hd (eU r).1 ∈ B) := fun hm =>
      hnotJ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true hm⟩)
    push Not at hnot
    exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot.1⟩,
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot.2⟩⟩
  let aU : Fin mU → Fin pCnt ⊕ Fin qCnt := fun r => eV ⟨swA d L K hd (eU r).1, (hU_in_H r).1⟩
  let bU : Fin mU → Fin pCnt ⊕ Fin qCnt := fun r => eV ⟨swB d L K hd (eU r).1, (hU_in_H r).2⟩
  let probU : Fin mU → ℝ := fun r => swProb d L K pE q (eU r).1
  have haUbU_ne : ∀ r : Fin mU, aU r ≠ bU r := fun r h =>
    Bool.false_ne_true (congr_arg Prod.snd (swEndpoints_injective d L K hd hL
      (a₁ := ((eU r).1, false)) (a₂ := ((eU r).1, true))
      (by simpa [aU, bU] using congr_arg Subtype.val (eV.injective h))))
  let netU : (Fin mU → Bool) → Equiv.Perm (Fin pCnt ⊕ Fin qCnt) := fun ξ =>
    ((List.finRange mU).map (fun r => fixedArr r * (if ξ r then Equiv.swap (aU r) (bU r) else 1))).prod * 1
  have hnetU_apply : ∀ (ξ : Fin mU → Bool) (z : {z // z ∈ Hvert}),
      (eV.symm (netU ξ (eV z))).1 = netPerm d L K hd (extBits ξ) z.1 := fun ξ z =>
    residual_netU_apply d L K hd hL hmU_pos Hvert J Usw rfl eV eU b0 extBits
      (fun ξ' j hj => by simp [extBits, hj])
      (fun ξ' r => by simp [extBits, (Finset.mem_sdiff.mp (eU r).2).2])
      fixed0 (fun z' => by simp [fixed0, fixedH, bOff]) aU bU
      (fun r => by simp [aU]) (fun r => by simp [bU]) ξ z
  exact cond_return_wire d L K hd hL hK hp0 hp1 hq0 hq1 T hT ω₀ Hvert rfl Usw rfl
    eP eQ eV (fun z hz => by simp [eV, P, hz]) (fun z hz => by simp [eV, P, hz]) (fun i => rfl)
    eU extBits (fun ξ j hj => by simp [extBits, J, B, b0, hj])
    (fun ξ r => by simp [extBits, (Finset.mem_sdiff.mp (eU r).2).2])
    netU hnetU_apply hZ hResPos hCondLaw
    (ext_minors_wrapper fixedArr aU bU probU haUbU_ne (fun r => hprob (eU r).1))

theorem cond_return_eq_inner (hd : 0 < d) (hL : 2 ≤ L) (hK : 0 < K) {pE q : ℝ}
    (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1) (hq0 : 0 < q) (hq1 : q < 1)
    (T : Finset (Tor d L)) (hT : T.Nonempty) (ω₀ : Cfg d L K)
    (hZ : 0 < ∑ ω : Cfg d L K,
      if exposureCfg d L K hd T ω = exposureCfg d L K hd T ω₀ then cfgMass d L K pE q ω else 0) :
    (∑ ω : Cfg d L K, if exposureCfg d L K hd T ω = exposureCfg d L K hd T ω₀
        then cfgMass d L K pE q ω * ((torusHits d L K hd ω T).card : ℝ) else 0) /
      (∑ ω : Cfg d L K, if exposureCfg d L K hd T ω = exposureCfg d L K hd T ω₀
        then cfgMass d L K pE q ω else 0) =
      ipT d L ((Umat d L K hd pE q T ω₀).mulVec (etaT d L T))
        (fExp d L K hd hp0 hp1 hq0 hq1 T hT ω₀) :=
  (cond_return_and_pair_eq_inner d L K hd hL hK hp0 hp1 hq0 hq1 T hT ω₀ hZ).1

theorem cond_hit_pair_eq_inner (hd : 0 < d) (hL : 2 ≤ L) (hK : 0 < K) {pE q : ℝ}
    (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1) (hq0 : 0 < q) (hq1 : q < 1)
    (T : Finset (Tor d L)) (hT : T.Nonempty) (ω₀ : Cfg d L K)
    (hZ : 0 < ∑ ω : Cfg d L K,
      if exposureCfg d L K hd T ω = exposureCfg d L K hd T ω₀ then cfgMass d L K pE q ω else 0)
    {x y : Tor d L} (hx : x ∈ T) (hy : y ∈ T) :
    ∃ f_y : Tor d L → ℝ,
      (∀ z ∈ T, f_y z = if z = y then 1 else 0) ∧
      (∀ z, z ∉ T → f_y z = ((Umat d L K hd pE q T ω₀).transpose.mulVec f_y) z) ∧
      (∑ ω : Cfg d L K, if exposureCfg d L K hd T ω = exposureCfg d L K hd T ω₀
        then cfgMass d L K pE q ω * (if torusHitsPair d L K hd ω T x y then (1 : ℝ) else 0) else 0) /
      (∑ ω : Cfg d L K, if exposureCfg d L K hd T ω = exposureCfg d L K hd T ω₀
        then cfgMass d L K pE q ω else 0) =
        ((Umat d L K hd pE q T ω₀).transpose.mulVec f_y) x :=
  (cond_return_and_pair_eq_inner d L K hd hL hK hp0 hp1 hq0 hq1 T hT ω₀ hZ).2 x hx y hy

/-- **Master Exposure Decomposition (Formula (6)) on `Cfg d L K`**:
`|T| * returnRate T = E[⟨U η, η⟩] + E[⟨U η, g⟩] + E[⟨U^* η, g⟩] - E[D(g)]`,
and `q * E[‖g‖_2^2] ≤ E[D(g)]`. -/
theorem returnRate_decomposition (hd : 0 < d) (hL : 2 ≤ L) (hK : 0 < K) {pE q : ℝ}
    (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1) (hq0 : 0 < q) (hq1 : q < 1)
    (T : Finset (Tor d L)) (hT : T.Nonempty) :
    (T.card : ℝ) * returnRate d L K hd pE q T =
      (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
        ipT d L ((Umat d L K hd pE q T ω).mulVec (etaT d L T)) (etaT d L T)) +
      (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
        ipT d L ((Umat d L K hd pE q T ω).mulVec (etaT d L T))
          (gExp d L K hd hp0 hp1 hq0 hq1 T hT ω)) +
      (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
        ipT d L ((Umat d L K hd pE q T ω).transpose.mulVec (etaT d L T))
          (gExp d L K hd hp0 hp1 hq0 hq1 T hT ω)) -
      (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
        dissipT d L K hd pE q T ω (gExp d L K hd hp0 hp1 hq0 hq1 T hT ω)) ∧
    q * (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
        ipT d L (gExp d L K hd hp0 hp1 hq0 hq1 T hT ω) (gExp d L K hd hp0 hp1 hq0 hq1 T hT ω)) ≤
      ∑ ω : Cfg d L K, cfgMass d L K pE q ω *
        dissipT d L K hd pE q T ω (gExp d L K hd hp0 hp1 hq0 hq1 T hT ω) := by
  have hcard_pos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hT.card_pos
  have h1 : (T.card : ℝ) * returnRate d L K hd pE q T =
      ∑ ω : Cfg d L K, cfgMass d L K pE q ω * ((torusHits d L K hd ω T).card : ℝ) := by
    unfold returnRate
    rw [mul_div_cancel₀ _ hcard_pos.ne', Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hcard : ((torusHits d L K hd ω T).card : ℝ) =
        ∑ x ∈ T, if x ∈ torusHits d L K hd ω T then (1 : ℝ) else 0 := by
      rw [Finset.sum_boole]
      congr 2; ext x; rw [Finset.mem_filter]
      exact ⟨fun hx => ⟨(Finset.mem_filter.mp hx).1, hx⟩, fun hx => hx.2⟩
    rw [hcard, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
  have h2 : (∑ ω : Cfg d L K, cfgMass d L K pE q ω * ((torusHits d L K hd ω T).card : ℝ)) =
      ∑ ω : Cfg d L K, cfgMass d L K pE q ω *
        ipT d L ((Umat d L K hd pE q T ω).mulVec (etaT d L T))
          (fExp d L K hd hp0 hp1 hq0 hq1 T hT ω) := by
    let Eimg := (Finset.univ : Finset (Cfg d L K)).image (exposureCfg d L K hd T)
    rw [← Finset.sum_fiberwise_of_maps_to (g := exposureCfg d L K hd T) (t := Eimg)
        (fun ω _ => Finset.mem_image_of_mem _ (Finset.mem_univ ω)),
      ← Finset.sum_fiberwise_of_maps_to (g := exposureCfg d L K hd T) (t := Eimg)
        (fun ω _ => Finset.mem_image_of_mem _ (Finset.mem_univ ω))]
    refine Finset.sum_congr rfl fun e he => ?_
    rcases Finset.mem_image.mp he with ⟨ω₀, _, rfl⟩
    set Z := ∑ ω : Cfg d L K,
      if exposureCfg d L K hd T ω = exposureCfg d L K hd T ω₀ then cfgMass d L K pE q ω else 0
    have hZnn : 0 ≤ Z := Finset.sum_nonneg fun ω _ => by
      split_ifs
      · exact cfgMass_nonneg d L K hp0 hp1 hq0.le hq1.le ω
      · exact le_rfl
    have hfib_R : (∑ ω ∈ Finset.univ.filter (fun ω => exposureCfg d L K hd T ω = exposureCfg d L K hd T ω₀),
          cfgMass d L K pE q ω *
            ipT d L ((Umat d L K hd pE q T ω).mulVec (etaT d L T))
              (fExp d L K hd hp0 hp1 hq0 hq1 T hT ω)) =
        Z * ipT d L ((Umat d L K hd pE q T ω₀).mulVec (etaT d L T))
          (fExp d L K hd hp0 hp1 hq0 hq1 T hT ω₀) := by
      have hcongr : ∀ ω ∈ Finset.univ.filter (fun ω => exposureCfg d L K hd T ω = exposureCfg d L K hd T ω₀),
          cfgMass d L K pE q ω *
            ipT d L ((Umat d L K hd pE q T ω).mulVec (etaT d L T))
              (fExp d L K hd hp0 hp1 hq0 hq1 T hT ω) =
          cfgMass d L K pE q ω *
            ipT d L ((Umat d L K hd pE q T ω₀).mulVec (etaT d L T))
              (fExp d L K hd hp0 hp1 hq0 hq1 T hT ω₀) := by
        intro ω hω
        have hEq := (Finset.mem_filter.mp hω).2
        have hU : Umat d L K hd pE q T ω = Umat d L K hd pE q T ω₀ := by
          unfold Umat cycleMat
          rw [matRange_eq_of_exposure_eq d L K hd pE T hEq 0 (nS d L K)]
        rw [hU, fExp_eq_of_exposure_eq d L K hd hp0 hp1 hq0 hq1 T hT hEq]
      rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul, Finset.sum_filter]
    have hfib_L : (∑ ω ∈ Finset.univ.filter (fun ω => exposureCfg d L K hd T ω = exposureCfg d L K hd T ω₀),
          cfgMass d L K pE q ω * ((torusHits d L K hd ω T).card : ℝ)) =
        ∑ ω : Cfg d L K, if exposureCfg d L K hd T ω = exposureCfg d L K hd T ω₀
          then cfgMass d L K pE q ω * ((torusHits d L K hd ω T).card : ℝ) else 0 := by
      rw [Finset.sum_filter]
    rw [hfib_L, hfib_R]
    by_cases hZ0 : Z = 0
    · rw [hZ0, zero_mul]
      refine Finset.sum_eq_zero fun ω _ => ?_
      split_ifs with heq
      · have h0 : cfgMass d L K pE q ω = 0 := by
          have hle : cfgMass d L K pE q ω ≤ Z := by
            have := Finset.single_le_sum (f := fun ω' =>
              if exposureCfg d L K hd T ω' = exposureCfg d L K hd T ω₀ then cfgMass d L K pE q ω' else 0)
              (fun ω' _ => by split_ifs; exact cfgMass_nonneg d L K hp0 hp1 hq0.le hq1.le ω'; exact le_rfl)
              (Finset.mem_univ ω)
            simpa [heq] using this
          exact le_antisymm (hZ0 ▸ hle) (cfgMass_nonneg d L K hp0 hp1 hq0.le hq1.le ω)
        rw [h0, zero_mul]
      · rfl
    · have hZpos : 0 < Z := lt_of_le_of_ne hZnn (Ne.symm hZ0)
      have hcond := cond_return_eq_inner d L K hd hL hK hp0 hp1 hq0 hq1 T hT ω₀ hZpos
      rw [mul_comm]
      exact (div_eq_iff hZpos.ne').mp hcond
  constructor
  · rw [h1, h2]
    have hpt : ∀ ω : Cfg d L K,
        cfgMass d L K pE q ω *
          ipT d L ((Umat d L K hd pE q T ω).mulVec (etaT d L T))
            (fExp d L K hd hp0 hp1 hq0 hq1 T hT ω) =
        cfgMass d L K pE q ω * ipT d L ((Umat d L K hd pE q T ω).mulVec (etaT d L T)) (etaT d L T) +
        cfgMass d L K pE q ω * ipT d L ((Umat d L K hd pE q T ω).mulVec (etaT d L T))
          (gExp d L K hd hp0 hp1 hq0 hq1 T hT ω) +
        cfgMass d L K pE q ω * ipT d L ((Umat d L K hd pE q T ω).transpose.mulVec (etaT d L T))
          (gExp d L K hd hp0 hp1 hq0 hq1 T hT ω) -
        cfgMass d L K pE q ω * dissipT d L K hd pE q T ω (gExp d L K hd hp0 hp1 hq0 hq1 T hT ω) := by
      intro ω
      have hEq6 := (fExp_spec d L K hd hp0 hp1 hq0 hq1 T hT ω).2.2.2.2.2.2.1
      have hadd : ipT d L (((Umat d L K hd pE q T ω) + (Umat d L K hd pE q T ω).transpose).mulVec (etaT d L T))
            (gExp d L K hd hp0 hp1 hq0 hq1 T hT ω) =
          ipT d L ((Umat d L K hd pE q T ω).mulVec (etaT d L T))
            (gExp d L K hd hp0 hp1 hq0 hq1 T hT ω) +
          ipT d L ((Umat d L K hd pE q T ω).transpose.mulVec (etaT d L T))
            (gExp d L K hd hp0 hp1 hq0 hq1 T hT ω) := by
        unfold ipT
        rw [Matrix.add_mulVec, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by simp [Pi.add_apply]; ring
      change cfgMass d L K pE q ω * _ = _
      rw [hEq6]
      rw [hadd]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ => ?_
    have hD := (exists_fExp_spec d L K hd hp0 hp1 hq0 hq1 T hT ω).1
      (gExp d L K hd hp0 hp1 hq0 hq1 T hT ω)
    have hm := cfgMass_nonneg d L K hp0 hp1 hq0.le hq1.le ω
    calc q * (cfgMass d L K pE q ω * ipT d L (gExp d L K hd hp0 hp1 hq0 hq1 T hT ω)
            (gExp d L K hd hp0 hp1 hq0 hq1 T hT ω))
        = cfgMass d L K pE q ω * (q * ipT d L (gExp d L K hd hp0 hp1 hq0 hq1 T hT ω)
            (gExp d L K hd hp0 hp1 hq0 hq1 T hT ω)) := by ring
      _ ≤ cfgMass d L K pE q ω * dissipT d L K hd pE q T ω
            (gExp d L K hd hp0 hp1 hq0 hq1 T hT ω) := mul_le_mul_of_nonneg_left hD hm

end DiscreteExposure

end TothCapstone

end
