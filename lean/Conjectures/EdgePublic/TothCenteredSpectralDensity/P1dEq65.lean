import Mathlib
import Conjectures.EdgePublic.TothCenteredSpectralDensity.P1Frobenius
import Conjectures.EdgePublic.TothCenteredSpectralDensity.P1bCauchy
import Conjectures.EdgePublic.TothCenteredSpectralDensity.P1cEigen
noncomputable section

open Equiv TothP1 TothP1B TothP1C
open scoped Classical BigOperators

namespace TothP1D

/-! ### Part 1: `distinctCycleSum` and expansion of products of power sums -/

def distinctCycleSum (n k : ℕ) (d : Fin k → ℕ) (σ : G n) : ℝ :=
  ∑ f : Fin k → Finset (Fin n),
    if Function.Injective f ∧ ∀ l, f l ∈ orbits σ then
      ∏ l : Fin k, ((f l).card / (n : ℝ)) ^ (d l)
    else 0

def powSumMonPerm (n : ℕ) {m : ℕ} (b : Fin m → ℕ) (σ : G n) : ℝ :=
  ∏ j : Fin m, ∑ C ∈ orbits σ, ((C.card : ℝ) / (n : ℝ)) ^ (b j)

lemma distinctCycleSum_zero (n : ℕ) (d : Fin 0 → ℕ) (σ : G n) :
    distinctCycleSum n 0 d σ = 1 := by
  unfold distinctCycleSum
  have huniv : (Finset.univ : Finset (Fin 0 → Finset (Fin n))) = {Fin.elim0} := by
    ext f
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subsingleton.elim f Fin.elim0
  rw [huniv, Finset.sum_singleton]
  have hcond : Function.Injective (Fin.elim0 : Fin 0 → Finset (Fin n)) ∧
      ∀ l : Fin 0, Fin.elim0 l ∈ orbits σ := ⟨fun i => i.elim0, fun i => i.elim0⟩
  simp [hcond]

lemma distinctCycleSum_conj (n k : ℕ) (d : Fin k → ℕ) (σ τ : G n) :
    distinctCycleSum n k d (τ * σ * τ⁻¹) = distinctCycleSum n k d σ := by
  unfold distinctCycleSum
  let e : Equiv.Perm (Fin k → Finset (Fin n)) :=
    { toFun := fun f l => (f l).image τ
      invFun := fun f l => (f l).image τ.symm
      left_inv := fun f => by
        funext l; ext x; simp [Finset.mem_image]
      right_inv := fun f => by
        funext l; ext x; simp [Finset.mem_image] }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hinj_eq : Function.Injective (e f) ↔ Function.Injective f := by
    constructor
    · intro h l₁ l₂ h12
      apply h; change (f l₁).image τ = (f l₂).image τ; rw [h12]
    · intro h l₁ l₂ h12
      apply h
      have : ((f l₁).image τ).image τ.symm = ((f l₂).image τ).image τ.symm :=
        congrArg (Finset.image τ.symm) h12
      simpa [Finset.image_image] using this
  have hmem_eq : (∀ l, e f l ∈ orbits (τ * σ * τ⁻¹)) ↔ (∀ l, f l ∈ orbits σ) := by
    rw [orbits_conj]
    constructor
    · intro h l
      obtain ⟨C, hC, hCeq⟩ := Finset.mem_image.mp (h l)
      have : C = f l := by
        have := congrArg (Finset.image τ.symm) hCeq
        simpa [e, Finset.image_image] using this
      exact this ▸ hC
    · intro h l
      exact Finset.mem_image.mpr ⟨f l, h l, rfl⟩
  have hcard_eq : ∀ l, (e f l).card = (f l).card := fun l =>
    Finset.card_image_of_injective _ τ.injective
  by_cases hc : Function.Injective f ∧ ∀ l, f l ∈ orbits σ
  · have hc' : Function.Injective (e f) ∧ ∀ l, e f l ∈ orbits (τ * σ * τ⁻¹) :=
      ⟨hinj_eq.mpr hc.1, hmem_eq.mpr hc.2⟩
    rw [ite_eq_left hc', ite_eq_left hc]
    refine Finset.prod_congr rfl fun l _ => by rw [hcard_eq l]
  · have hc' : ¬ (Function.Injective (e f) ∧ ∀ l, e f l ∈ orbits (τ * σ * τ⁻¹)) := by
      intro h; exact hc ⟨hinj_eq.mp h.1, hmem_eq.mp h.2⟩
    rw [ite_eq_right hc', ite_eq_right hc]

lemma powSumMonPerm_conj (n : ℕ) {m : ℕ} (b : Fin m → ℕ) (σ τ : G n) :
    powSumMonPerm n b (τ * σ * τ⁻¹) = powSumMonPerm n b σ := by
  unfold powSumMonPerm
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [orbits_conj, Finset.sum_image]
  · refine Finset.sum_congr rfl fun C _ => by rw [Finset.card_image_of_injective _ τ.injective]
  · intro C₁ _ C₂ _ h
    have := congrArg (Finset.image τ.symm) h
    simpa [Finset.image_image] using this

lemma distinctCycleSum_mul_powSum (n k : ℕ) (d : Fin k → ℕ) (p : ℕ) (σ : G n) :
    distinctCycleSum n k d σ * (∑ C ∈ orbits σ, ((C.card : ℝ) / (n : ℝ)) ^ p) =
      distinctCycleSum n (k + 1) (Fin.cons p d) σ +
      ∑ l₀ : Fin k, distinctCycleSum n k (Function.update d l₀ (d l₀ + p)) σ := by
  unfold distinctCycleSum
  rw [Finset.sum_mul]
  have hterm : ∀ f : Fin k → Finset (Fin n),
      (if Function.Injective f ∧ ∀ l, f l ∈ orbits σ then
        ∏ l : Fin k, ((f l).card / (n : ℝ)) ^ (d l) else 0) *
      (∑ C ∈ orbits σ, ((C.card : ℝ) / (n : ℝ)) ^ p) =
      (∑ C ∈ (orbits σ) \ (Finset.univ.image f),
        if Function.Injective f ∧ ∀ l, f l ∈ orbits σ then
          (((C.card : ℝ) / (n : ℝ)) ^ p) * ∏ l : Fin k, ((f l).card / (n : ℝ)) ^ (d l)
        else 0) +
      (∑ l₀ : Fin k,
        if Function.Injective f ∧ ∀ l, f l ∈ orbits σ then
          ∏ l : Fin k, ((f l).card / (n : ℝ)) ^ (Function.update d l₀ (d l₀ + p) l)
        else 0) := by
    intro f
    by_cases hf : Function.Injective f ∧ ∀ l, f l ∈ orbits σ
    · rw [ite_eq_left hf]
      have hsub : Finset.univ.image f ⊆ orbits σ := by
        intro C hC
        obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hC
        exact hf.2 l
      rw [← Finset.sum_sdiff hsub, mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun C _ => by rw [ite_eq_left hf]; ring
      · rw [Finset.sum_image (fun l₁ _ l₂ _ h => hf.1 h)]
        refine Finset.sum_congr rfl fun l₀ _ => ?_
        rw [ite_eq_left hf]
        rw [← Finset.mul_prod_erase Finset.univ (fun l : Fin k => ((f l).card / (n : ℝ)) ^ (d l))
              (Finset.mem_univ l₀),
            ← Finset.mul_prod_erase Finset.univ
              (fun l : Fin k => ((f l).card / (n : ℝ)) ^ (Function.update d l₀ (d l₀ + p) l))
              (Finset.mem_univ l₀)]
        have hrest : ∏ l ∈ Finset.univ.erase l₀, ((f l).card / (n : ℝ)) ^ (Function.update d l₀ (d l₀ + p) l) =
            ∏ l ∈ Finset.univ.erase l₀, ((f l).card / (n : ℝ)) ^ (d l) := by
          refine Finset.prod_congr rfl fun l hl => ?_
          rw [Function.update_of_ne (Finset.mem_erase.mp hl).1]
        rw [hrest, Function.update_self, pow_add]
        ring
    · rw [ite_eq_right hf, zero_mul]
      simp [hf]
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_sigma']
    have hfilt : ∑ x ∈ (Finset.univ : Finset (Fin k → Finset (Fin n))).sigma (fun f => orbits σ \ Finset.univ.image f),
        (if Function.Injective x.1 ∧ ∀ l, x.1 l ∈ orbits σ then
          (((x.2.card : ℝ) / (n : ℝ)) ^ p) * ∏ l : Fin k, ((x.1 l).card / (n : ℝ)) ^ (d l)
        else 0) =
        ∑ x ∈ ((Finset.univ : Finset (Fin k → Finset (Fin n))).sigma (fun f => orbits σ \ Finset.univ.image f)).filter
          (fun x => Function.Injective x.1 ∧ ∀ l, x.1 l ∈ orbits σ),
          (((x.2.card : ℝ) / (n : ℝ)) ^ p) * ∏ l : Fin k, ((x.1 l).card / (n : ℝ)) ^ (d l) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    rw [hfilt]
    have hrhs_filt : ∑ g : Fin (k + 1) → Finset (Fin n),
        (if Function.Injective g ∧ ∀ l, g l ∈ orbits σ then
          ∏ l : Fin (k + 1), ((g l).card / (n : ℝ)) ^ (Fin.cons p d l) else 0) =
        ∑ g ∈ Finset.univ.filter (fun g : Fin (k + 1) → Finset (Fin n) =>
            Function.Injective g ∧ ∀ l, g l ∈ orbits σ),
          ∏ l : Fin (k + 1), ((g l).card / (n : ℝ)) ^ (Fin.cons p d l) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    rw [hrhs_filt]
    refine Finset.sum_bij (fun x _ => Fin.cons x.2 x.1)
      (fun x hx => ?_)
      (fun x₁ _ x₂ _ h => ?_)
      (fun g hg => ?_)
      (fun x _ => ?_)
    · obtain ⟨hmem_sig, hinj, horb⟩ := Finset.mem_filter.mp hx
      obtain ⟨_, hx2⟩ := Finset.mem_sigma.mp hmem_sig
      obtain ⟨hx2_orb, hx2_not⟩ := Finset.mem_sdiff.mp hx2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro i j hij
        revert hij
        refine Fin.cases ?_ (fun i' => ?_) i
        · refine Fin.cases (fun _ => rfl) (fun j' h0 => ?_) j
          exfalso; apply hx2_not
          exact Finset.mem_image.mpr ⟨j', Finset.mem_univ _, h0.symm⟩
        · refine Fin.cases (fun h0 => ?_) (fun j' hij' => ?_) j
          · exfalso; apply hx2_not
            exact Finset.mem_image.mpr ⟨i', Finset.mem_univ _, h0⟩
          · exact congrArg Fin.succ (hinj hij')
      · intro i
        refine Fin.cases hx2_orb horb i
    · have h0 : x₁.2 = x₂.2 := by have := congrFun h 0; simpa using this
      have htail : x₁.1 = x₂.1 := by funext i; have := congrFun h i.succ; simpa using this
      exact Sigma.ext htail (heq_of_eq h0)
    · obtain ⟨_, hginj, hgorb⟩ := Finset.mem_filter.mp hg
      let f : Fin k → Finset (Fin n) := fun i => g i.succ
      refine ⟨⟨f, g 0⟩, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_sigma, Finset.mem_sdiff]
        refine ⟨⟨Finset.mem_univ _, hgorb 0, ?_⟩, fun i j hij => Fin.succ_injective _ (hginj hij),
          fun i => hgorb i.succ⟩
        intro hmem
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
        exact Fin.succ_ne_zero i (hginj hi)
      · funext i; exact Fin.cases rfl (fun j => rfl) i
    · rw [Fin.prod_univ_succ]; simp
  · rw [Finset.sum_comm]

lemma powSumMonPerm_eq_sum_distinctCycleSum :
    ∀ (m : ℕ) (b : Fin m → ℕ), (∀ j, 1 ≤ b j) →
      ∃ (N : ℕ) (k : Fin N → ℕ) (d : Fin N → ℕ → ℕ),
        (∀ t (l : Fin (k t)), 1 ≤ d t l.1) ∧
        ∀ (n : ℕ) (σ : G n),
          powSumMonPerm n b σ = ∑ t : Fin N, distinctCycleSum n (k t) (fun l => d t l.1) σ := by
  intro m
  induction m with
  | zero =>
    intro b _
    refine ⟨1, fun _ => 0, fun _ _ => 1, fun _ l => l.elim0, fun n σ => ?_⟩
    simp [powSumMonPerm, distinctCycleSum_zero]
  | succ m ih =>
    intro b hb
    obtain ⟨N, k, d, hd, heq⟩ := ih (b ∘ Fin.succ) (fun j => hb j.succ)
    let idxType := Σ t : Fin N, Option (Fin (k t))
    let eIdx : idxType ≃ Fin (Fintype.card idxType) := Fintype.equivFin idxType
    let K : Fin (Fintype.card idxType) → ℕ := fun i =>
      match eIdx.symm i with
      | ⟨t, none⟩ => k t + 1
      | ⟨t, some _⟩ => k t
    let D : Fin (Fintype.card idxType) → ℕ → ℕ := fun i r =>
      match eIdx.symm i with
      | ⟨t, none⟩ => if r = 0 then b 0 else d t (r - 1)
      | ⟨t, some l₀⟩ => if r = l₀.1 then d t l₀.1 + b 0 else d t r
    have hD_pos : ∀ i (l : Fin (K i)), 1 ≤ D i l.1 := by
      intro i l
      dsimp only [D]
      have hK_def : K i = match eIdx.symm i with | ⟨t, none⟩ => k t + 1 | ⟨t, some _⟩ => k t := rfl
      cases h : eIdx.symm i with
      | mk t o =>
        rw [h] at hK_def
        have hl_lt := Nat.lt_of_lt_of_eq l.isLt hK_def
        cases o with
        | none =>
          change l.1 < k t + 1 at hl_lt
          dsimp only
          split_ifs with hr0
          · exact hb 0
          · exact hd t ⟨l.1 - 1, by omega⟩
        | some l₀ =>
          change l.1 < k t at hl_lt
          dsimp only
          split_ifs with hrl
          · have := hd t l₀; omega
          · exact hd t ⟨l.1, by omega⟩
    refine ⟨Fintype.card idxType, K, D, hD_pos, fun n σ => ?_⟩
    have hpow : powSumMonPerm n b σ =
        powSumMonPerm n (b ∘ Fin.succ) σ * ∑ C ∈ orbits σ, ((C.card : ℝ) / (n : ℝ)) ^ (b 0) := by
      unfold powSumMonPerm
      rw [Fin.prod_univ_succ, mul_comm]
      rfl
    rw [hpow, heq n σ, Finset.sum_mul]
    simp_rw [distinctCycleSum_mul_powSum]
    rw [← Equiv.sum_comp eIdx, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Fintype.sum_option]
    congr 1
    · have he : eIdx.symm (eIdx ⟨t, none⟩) = ⟨t, none⟩ := eIdx.symm_apply_apply _
      have hK : K (eIdx ⟨t, none⟩) = k t + 1 := by simp [K, he]
      have hD : ∀ r, D (eIdx ⟨t, none⟩) r = if r = 0 then b 0 else d t (r - 1) := fun r => by simp [D, he]
      have hcongr : ∀ (q : ℕ) (hq : q = k t + 1) (f : Fin q → ℕ),
          (∀ l : Fin q, f l = if l.1 = 0 then b 0 else d t (l.1 - 1)) →
          distinctCycleSum n (k t + 1) (Fin.cons (b 0) (fun l : Fin (k t) => d t l.1)) σ =
            distinctCycleSum n q f σ := by
        intro q hq f hf; subst hq
        congr 1; funext l; rw [hf l]
        exact Fin.cases (by simp) (fun j => by simp) l
      exact hcongr (K (eIdx ⟨t, none⟩)) hK _ (fun l => hD l.1)
    · refine Finset.sum_congr rfl fun l₀ _ => ?_
      have he : eIdx.symm (eIdx ⟨t, some l₀⟩) = ⟨t, some l₀⟩ := eIdx.symm_apply_apply _
      have hK : K (eIdx ⟨t, some l₀⟩) = k t := by simp [K, he]
      have hD : ∀ r, D (eIdx ⟨t, some l₀⟩) r = if r = l₀.1 then d t l₀.1 + b 0 else d t r := fun r => by simp [D, he]
      have hcongr : ∀ (q : ℕ) (hq : q = k t) (f : Fin q → ℕ),
          (∀ l : Fin q, f l = if l.1 = l₀.1 then d t l₀.1 + b 0 else d t l.1) →
          distinctCycleSum n (k t) (Function.update (fun l : Fin (k t) => d t l.1) l₀ (d t l₀.1 + b 0)) σ =
            distinctCycleSum n q f σ := by
        intro q hq f hf; subst hq
        congr 1; funext l; rw [hf l]
        by_cases hl : l = l₀
        · subst hl; simp
        · have hne : l.1 ≠ l₀.1 := fun h => hl (Fin.ext h)
          simp [Function.update_of_ne hl, hne]
      exact hcongr (K (eIdx ⟨t, some l₀⟩)) hK _ (fun l => hD l.1)

/-! ### Part 2: Equation (65) via squarefree multilinear generating function -/

def sqf {k : ℕ} (S : Finset (Fin k)) : Fin k →₀ ℕ :=
  ∑ l ∈ S, Finsupp.single l 1

lemma sqf_apply {k : ℕ} (S : Finset (Fin k)) (l : Fin k) :
    sqf S l = if l ∈ S then 1 else 0 := by
  unfold sqf
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finsupp.add_apply, Finsupp.single_apply, ih]
    by_cases hla : a = l
    · subst hla; simp [ha]
    · have hne : l ≠ a := Ne.symm hla
      simp [hla, hne]

lemma sqf_erase_add_single {k : ℕ} {S : Finset (Fin k)} {l₀ : Fin k} (hl₀ : l₀ ∈ S) :
    sqf (S.erase l₀) + Finsupp.single l₀ 1 = sqf S := by
  refine Finsupp.ext fun l => ?_
  rw [Finsupp.add_apply, sqf_apply, sqf_apply, Finsupp.single_apply]
  by_cases hl : l = l₀
  · subst hl; simp [hl₀]
  · simp [hl, Ne.symm hl]

lemma coeff_X_mul_sqf {k : ℕ} (l₀ : Fin k) (p : MvPolynomial (Fin k) ℝ) (S : Finset (Fin k)) :
    ((MvPolynomial.X l₀ : MvPolynomial (Fin k) ℝ) * p).coeff (sqf S) =
      if l₀ ∈ S then p.coeff (sqf (S.erase l₀)) else 0 := by
  rw [MvPolynomial.coeff_mul]
  by_cases hl₀ : l₀ ∈ S
  · rw [ite_eq_left hl₀]
    rw [Finset.sum_eq_single (Finsupp.single l₀ 1, sqf (S.erase l₀))]
    · rw [MvPolynomial.coeff_X, ite_eq_left rfl, one_mul]
    · intro x hx hne
      rw [MvPolynomial.coeff_X]
      split_ifs with h1
      · exfalso; apply hne
        have hsum : x.1 + x.2 = sqf S := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        have hx2 : x.2 = sqf (S.erase l₀) := by
          refine Finsupp.ext fun l => ?_
          have hs := congrFun (congrArg DFunLike.coe hsum) l
          have hsq := congrFun (congrArg DFunLike.coe (sqf_erase_add_single hl₀)) l
          simp only [Finsupp.coe_add, Pi.add_apply] at hs hsq
          rw [← h1] at hs; omega
        exact Prod.ext h1.symm hx2
      · ring
    · intro h
      have hmem : (Finsupp.single l₀ 1, sqf (S.erase l₀)) ∈ Finset.HasAntidiagonal.antidiagonal (sqf S) :=
        Finset.HasAntidiagonal.mem_antidiagonal.mpr (by rw [add_comm]; exact sqf_erase_add_single hl₀)
      exact absurd hmem h
  · rw [ite_eq_right hl₀]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [MvPolynomial.coeff_X]
    split_ifs with h1
    · exfalso
      have hsum : x.1 + x.2 = sqf S := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      have hs := congrFun (congrArg DFunLike.coe hsum) l₀
      simp only [Finsupp.coe_add, Pi.add_apply, ← h1, Finsupp.single_eq_same, sqf_apply, hl₀,
        ↓reduceIte] at hs
      omega
    · ring

lemma coeff_prod_one_add_lin {α : Type*} [DecidableEq α] [Fintype α] {k : ℕ}
    (O : Finset α) (u : α → Fin k → ℝ) (S : Finset (Fin k)) :
    (∏ C ∈ O, (1 + ∑ l : Fin k, (u C l) • (MvPolynomial.X l : MvPolynomial (Fin k) ℝ))).coeff (sqf S) =
      ∑ f : S → α, if Function.Injective f ∧ ∀ l : S, f l ∈ O then ∏ l : S, u (f l) l.1 else 0 := by
  induction O using Finset.induction_on generalizing S with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty]
    by_cases hS : S = ∅
    · subst hS
      have hsq : sqf (∅ : Finset (Fin k)) = 0 := by simp [sqf]
      rw [hsq, MvPolynomial.coeff_one, ite_eq_left rfl]
      have huniv : (Finset.univ : Finset ((∅ : Finset (Fin k)) → α)) = {fun l => False.elim (Finset.notMem_empty l.1 l.2)} := by
        ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        funext l; exact False.elim (Finset.notMem_empty l.1 l.2)
      rw [huniv, Finset.sum_singleton]
      have hc : Function.Injective (fun l : (∅ : Finset (Fin k)) => (False.elim (Finset.notMem_empty l.1 l.2) : α)) ∧
          ∀ l : (∅ : Finset (Fin k)), False :=
        ⟨fun l => False.elim (Finset.notMem_empty l.1 l.2), fun l => Finset.notMem_empty l.1 l.2⟩
      simp [hc]
    · obtain ⟨l₀, hl₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      have hsq : sqf S ≠ 0 := by
        intro h0
        have := congrFun (congrArg DFunLike.coe h0) l₀
        simp [sqf_apply, hl₀] at this
      rw [MvPolynomial.coeff_one, ite_eq_right hsq.symm]
      symm
      refine Finset.sum_eq_zero fun f _ => ?_
      have hnot : ¬ (Function.Injective f ∧ ∀ l : S, False) := fun h => h.2 ⟨l₀, hl₀⟩
      rw [ite_eq_right hnot]
  | @insert C O hC ih =>
    rw [Finset.prod_insert hC, add_mul, one_mul, Finset.sum_mul]
    have hadd : ∀ p q : MvPolynomial (Fin k) ℝ, (p + q).coeff (sqf S) = p.coeff (sqf S) + q.coeff (sqf S) :=
      fun p q => (MvPolynomial.lcoeff ℝ (sqf S)).map_add p q
    rw [hadd, MvPolynomial.coeff_sum]
    simp_rw [smul_mul_assoc, MvPolynomial.coeff_smul, smul_eq_mul, coeff_X_mul_sqf]
    have hsum_S : ∑ l : Fin k, u C l * (if l ∈ S then
        (∏ E ∈ O, (1 + ∑ l' : Fin k, (u E l') • (MvPolynomial.X l' : MvPolynomial (Fin k) ℝ))).coeff (sqf (S.erase l))
        else 0) =
        ∑ l ∈ S, u C l *
          (∏ E ∈ O, (1 + ∑ l' : Fin k, (u E l') • (MvPolynomial.X l' : MvPolynomial (Fin k) ℝ))).coeff (sqf (S.erase l)) := by
      have h1 : ∀ l : Fin k, u C l * (if l ∈ S then
          (∏ E ∈ O, (1 + ∑ l' : Fin k, (u E l') • (MvPolynomial.X l' : MvPolynomial (Fin k) ℝ))).coeff (sqf (S.erase l))
          else 0) =
          if l ∈ S then u C l *
            (∏ E ∈ O, (1 + ∑ l' : Fin k, (u E l') • (MvPolynomial.X l' : MvPolynomial (Fin k) ℝ))).coeff (sqf (S.erase l))
          else 0 := fun l => by split_ifs <;> ring
      simp_rw [h1, Finset.sum_ite, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext l; simp
    rw [hsum_S, ih S]
    simp_rw [ih]
    -- Split RHS over whether C is in the image of f
    symm
    let Valid : Finset (S → α) := Finset.univ.filter fun f =>
      Function.Injective f ∧ ∀ l : S, f l ∈ insert C O
    have hrhs_eq : ∑ f : S → α, (if Function.Injective f ∧ ∀ l : S, f l ∈ insert C O then
        ∏ l : S, u (f l) l.1 else 0) = ∑ f ∈ Valid, ∏ l : S, u (f l) l.1 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    rw [hrhs_eq]
    rw [← Finset.sum_filter_add_sum_filter_not Valid (fun f => ∀ l : S, f l ≠ C)]
    congr 1
    · -- f avoiding C
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext f
      simp only [Valid, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨⟨hinj, hmem⟩, hne⟩
        exact ⟨hinj, fun l => (hmem l).resolve_left (hne l)⟩
      · rintro ⟨hinj, hmem⟩
        exact ⟨⟨hinj, fun l => Or.inr (hmem l)⟩, fun l heq => hC (heq ▸ hmem l)⟩
    · -- f hitting C at a unique l₀ ∈ S
      have hpart : ∑ l ∈ S, u C l * ∑ f : ↥(S.erase l) → α,
          (if Function.Injective f ∧ ∀ l' : ↥(S.erase l), f l' ∈ O then
            ∏ l' : ↥(S.erase l), u (f l') l'.1 else 0) =
          ∑ x ∈ S.sigma (fun l => Finset.univ.filter fun f : ↥(S.erase l) → α =>
            Function.Injective f ∧ ∀ l' : ↥(S.erase l), f l' ∈ O),
            u C x.1 * ∏ l' : ↥(S.erase x.1), u (x.2 l') l'.1 := by
        rw [Finset.sum_sigma (s := S)
          (t := fun l => Finset.univ.filter fun f : ↥(S.erase l) → α =>
            Function.Injective f ∧ ∀ l' : ↥(S.erase l), f l' ∈ O)
          (f := fun x => u C x.1 * ∏ l' : ↥(S.erase x.1), u (x.2 l') l'.1)]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.mul_sum]
      rw [hpart]
      symm
      refine Finset.sum_bij
        (fun x _ => fun l : S => if hl : l.1 = x.1 then C else x.2 ⟨l.1, Finset.mem_erase.mpr ⟨hl, l.2⟩⟩)
        (fun x hx => ?_)
        (fun x₁ hx₁ x₂ hx₂ h => ?_)
        (fun f hf => ?_)
        (fun x hx => ?_)
      · obtain ⟨hl, hf⟩ := Finset.mem_sigma.mp hx
        obtain ⟨_, hfinj, hforb⟩ := Finset.mem_filter.mp hf
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
        · intro l₁ l₂ h12
          dsimp only at h12
          split_ifs at h12 with h1 h2 h2
          · exact Subtype.ext (h1.trans h2.symm)
          · exfalso; exact hC (h12 ▸ hforb ⟨l₂.1, Finset.mem_erase.mpr ⟨h2, l₂.2⟩⟩)
          · exfalso; exact hC (h12.symm ▸ hforb ⟨l₁.1, Finset.mem_erase.mpr ⟨h1, l₁.2⟩⟩)
          · exact Subtype.ext (Subtype.mk.inj (hfinj h12))
        · intro l; dsimp only; split_ifs with hl'
          · exact Finset.mem_insert_self C O
          · exact Finset.mem_insert_of_mem (hforb ⟨l.1, Finset.mem_erase.mpr ⟨hl', l.2⟩⟩)
        · push Not
          exact ⟨⟨x.1, hl⟩, by simp⟩
      · obtain ⟨hl₁, hf₁⟩ := Finset.mem_sigma.mp hx₁
        obtain ⟨_, _, hforb₁⟩ := Finset.mem_filter.mp hf₁
        obtain ⟨hl₂, hf₂⟩ := Finset.mem_sigma.mp hx₂
        obtain ⟨_, _, hforb₂⟩ := Finset.mem_filter.mp hf₂
        have hx12 : x₁.1 = x₂.1 := by
          have h1 := congrFun h ⟨x₁.1, hl₁⟩
          dsimp only at h1
          rw [dite_eq_left rfl] at h1
          by_contra hne
          rw [dite_eq_right hne] at h1
          exact hC (h1 ▸ hforb₂ ⟨x₁.1, Finset.mem_erase.mpr ⟨hne, hl₁⟩⟩)
        refine Sigma.ext hx12 ?_
        cases x₁ with
        | mk l₁ g₁ =>
          cases x₂ with
          | mk l₂ g₂ =>
            dsimp only at hx12 ⊢
            subst hx12
            apply heq_of_eq
            funext y
            have hy := congrFun h ⟨y.1, Finset.mem_of_mem_erase y.2⟩
            have hne : y.1 ≠ l₁ := (Finset.mem_erase.mp y.2).1
            dsimp only at hy
            rw [dite_eq_right hne, dite_eq_right hne] at hy
            exact hy
      · obtain ⟨hfV, hnotall⟩ := Finset.mem_filter.mp hf
        obtain ⟨_, hfinj, hforb⟩ := Finset.mem_filter.mp hfV
        push Not at hnotall
        obtain ⟨l₀, hl₀⟩ := hnotall
        let g : ↥(S.erase l₀.1) → α := fun y => f ⟨y.1, Finset.mem_of_mem_erase y.2⟩
        refine ⟨⟨l₀.1, g⟩, ?_, ?_⟩
        · rw [Finset.mem_sigma]
          refine ⟨l₀.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
          · intro y₁ y₂ h12
            exact Subtype.ext (Subtype.mk.inj (hfinj h12))
          · intro y
            have hne : (⟨y.1, Finset.mem_of_mem_erase y.2⟩ : S) ≠ l₀ :=
              fun heq => (Finset.mem_erase.mp y.2).1 (congrArg Subtype.val heq)
            have hneC : g y ≠ C := fun hC' => hne (hfinj (hC'.trans hl₀.symm))
            exact (Finset.mem_insert.mp (hforb _)).resolve_left hneC
        · funext l
          dsimp only
          split_ifs with hl
          · have : l = l₀ := Subtype.ext hl
            rw [this, hl₀]
          · rfl
      · obtain ⟨hl, _⟩ := Finset.mem_sigma.mp hx
        have h0mem : (⟨x.1, hl⟩ : S) ∈ Finset.univ := Finset.mem_univ _
        rw [← Finset.mul_prod_erase Finset.univ _ h0mem]
        simp only [↓reduceDIte]
        congr 1
        refine Finset.prod_bij (fun y _ => ⟨y.1, Finset.mem_of_mem_erase y.2⟩)
          (fun y _ => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp y.2).1 (congrArg Subtype.val h), Finset.mem_univ _⟩)
          (fun y₁ _ y₂ _ h => Subtype.ext (Subtype.mk.inj h))
          (fun l hl' => ⟨⟨l.1, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hl').1 (Subtype.ext h), l.2⟩⟩,
            Finset.mem_univ _, rfl⟩)
          (fun y _ => by
            have hne : y.1 ≠ x.1 := (Finset.mem_erase.mp y.2).1
            simp [hne])

def A_val {n k : ℕ} (z : Fin n → ℝ) (w : Fin k → ℕ → ℝ) (m : ℕ) (S : Finset (Fin k)) : ℝ :=
  (1 / (m.factorial : ℝ)) * ∑ σ : G m,
    (∑ f : S → Finset (Fin m),
      if Function.Injective f ∧ ∀ l : S, f l ∈ orbits σ then ∏ l : S, w l.1 (f l).card else 0) *
    orbitProd (powSumR z) σ

def B_val {n k : ℕ} (z : Fin n → ℝ) (w : Fin k → ℕ → ℝ) (m : ℕ) (S : Finset (Fin k)) : ℝ :=
  ∑ j ∈ (Fintype.piFinset fun _ : S => Finset.Icc 1 m).filter (fun j => ∑ l : S, j l ≤ m),
    (∏ l : S, w l.1 (j l) / (j l : ℝ) * powSumR z (j l)) *
    PowerSeries.coeff (m - ∑ l : S, j l) (H_ps z)

lemma A_val_recurrence {n k : ℕ} (z : Fin n → ℝ) (w : Fin k → ℕ → ℝ) (m : ℕ) (S : Finset (Fin k)) :
    ((m : ℝ) + 1) * A_val z w (m + 1) S =
      ∑ r ∈ Finset.range (m + 1), powSumR z (r + 1) *
        (A_val z w (m - r) S + ∑ l₀ ∈ S, w l₀ (r + 1) * A_val z w (m - r) (S.erase l₀)) := by
  let A_poly : ℕ → MvPolynomial (Fin k) ℝ := fun q =>
    (1 / (q.factorial : ℝ)) • ∑ σ : G q,
      (orbitProd (powSumR z) σ) •
        ∏ C ∈ orbits σ, (1 + ∑ l : Fin k, (w l C.card) • (MvPolynomial.X l : MvPolynomial (Fin k) ℝ))
  have hA_coeff : ∀ (q : ℕ) (T : Finset (Fin k)), (A_poly q).coeff (sqf T) = A_val z w q T := by
    intro q T
    dsimp only [A_poly]
    rw [MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_sum]
    unfold A_val
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [MvPolynomial.coeff_smul, smul_eq_mul, coeff_prod_one_add_lin, mul_comm]
  have hrec_poly : ((m : ℝ) + 1) • A_poly (m + 1) =
      ∑ r ∈ Finset.range (m + 1),
        (powSumR z (r + 1) • (1 + ∑ l : Fin k, (w l (r + 1)) • (MvPolynomial.X l : MvPolynomial (Fin k) ℝ))) *
          A_poly (m - r) := by
    apply MvPolynomial.funext
    intro t
    let g : ℕ → ℝ := fun r => powSumR z r * (1 + ∑ l : Fin k, w l r * t l)
    have heval : ∀ q : ℕ, MvPolynomial.eval t (A_poly q) =
        (1 / (q.factorial : ℝ)) * ∑ σ : G q, orbitProd g σ := by
      intro q
      dsimp only [A_poly]
      rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, map_prod]
      unfold orbitProd g
      rw [Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun C _ => ?_
      simp [MvPolynomial.smul_eq_C_mul]
    rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, map_sum, heval (m + 1)]
    have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hfac : (((m + 1).factorial : ℝ)) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hLHS : ((m : ℝ) + 1) * (1 / ((m + 1).factorial : ℝ) * ∑ σ : G (m + 1), orbitProd g σ) =
        (1 / (m.factorial : ℝ)) * ∑ σ : G (m + 1), orbitProd g σ := by
      rw [hfac]; field_simp
    rw [hLHS, orbitProd_recurrence g m, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [map_mul, heval (m - r)]
    have hfac_eval : MvPolynomial.eval t
        (powSumR z (r + 1) • (1 + ∑ l : Fin k, (w l (r + 1)) • (MvPolynomial.X l : MvPolynomial (Fin k) ℝ))) =
        g (r + 1) := by
      simp [g, MvPolynomial.smul_eq_C_mul]; ring
    rw [hfac_eval]
    have hdesc : (m.descFactorial r : ℝ) * ((m - r).factorial : ℝ) = (m.factorial : ℝ) := by
      exact_mod_cast descFactorial_mul_factorial_eq m r hrm
    have hmrf : ((m - r).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hdiv : (m.descFactorial r : ℝ) / (m.factorial : ℝ) = 1 / ((m - r).factorial : ℝ) := by
      field_simp; linarith
    calc 1 / (m.factorial : ℝ) * ((m.descFactorial r : ℝ) * g (r + 1) * ∑ τ : G (m - r), orbitProd g τ)
        = ((m.descFactorial r : ℝ) / (m.factorial : ℝ)) * g (r + 1) * ∑ τ : G (m - r), orbitProd g τ := by ring
      _ = (1 / ((m - r).factorial : ℝ)) * g (r + 1) * ∑ τ : G (m - r), orbitProd g τ := by rw [hdiv]
      _ = g (r + 1) * (1 / ((m - r).factorial : ℝ) * ∑ τ : G (m - r), orbitProd g τ) := by ring
  have h := congrArg (fun p : MvPolynomial (Fin k) ℝ => p.coeff (sqf S)) hrec_poly
  rw [MvPolynomial.coeff_smul, smul_eq_mul, hA_coeff (m + 1) S, MvPolynomial.coeff_sum] at h
  rw [h]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [smul_mul_assoc, MvPolynomial.coeff_smul, smul_eq_mul]
  congr 1
  rw [add_mul, one_mul, Finset.sum_mul]
  have hadd : ∀ p q : MvPolynomial (Fin k) ℝ, (p + q).coeff (sqf S) = p.coeff (sqf S) + q.coeff (sqf S) :=
    fun p q => (MvPolynomial.lcoeff ℝ (sqf S)).map_add p q
  rw [hadd, hA_coeff (m - r) S, MvPolynomial.coeff_sum]
  congr 1
  simp_rw [smul_mul_assoc, MvPolynomial.coeff_smul, smul_eq_mul, coeff_X_mul_sqf, hA_coeff]
  have hite : ∀ l : Fin k, w l (r + 1) * (if l ∈ S then A_val z w (m - r) (S.erase l) else 0) =
      if l ∈ S then w l (r + 1) * A_val z w (m - r) (S.erase l) else 0 := fun l => by split_ifs <;> ring
  simp_rw [hite, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext l; simp

lemma B_val_recurrence {n k : ℕ} (z : Fin n → ℝ) (w : Fin k → ℕ → ℝ) (m : ℕ) (S : Finset (Fin k)) :
    ((m : ℝ) + 1) * B_val z w (m + 1) S =
      ∑ r ∈ Finset.range (m + 1), powSumR z (r + 1) *
        (B_val z w (m - r) S + ∑ l₀ ∈ S, w l₀ (r + 1) * B_val z w (m - r) (S.erase l₀)) := by
  let Dom (q : ℕ) (T : Finset (Fin k)) : Finset (T → ℕ) :=
    (Fintype.piFinset fun _ : T => Finset.Icc 1 q).filter (fun j => ∑ l : T, j l ≤ q)
  unfold B_val
  change ((m : ℝ) + 1) * ∑ j ∈ Dom (m + 1) S,
      (∏ l : S, w l.1 (j l) / (j l : ℝ) * powSumR z (j l)) *
        PowerSeries.coeff (m + 1 - ∑ l : S, j l) (H_ps z) = _
  rw [Finset.mul_sum]
  have hsplit_term : ∀ j ∈ Dom (m + 1) S,
      ((m : ℝ) + 1) * ((∏ l : S, w l.1 (j l) / (j l : ℝ) * powSumR z (j l)) *
        PowerSeries.coeff (m + 1 - ∑ l : S, j l) (H_ps z)) =
      (∏ l : S, w l.1 (j l) / (j l : ℝ) * powSumR z (j l)) *
        (((m + 1 - ∑ l : S, j l : ℕ) : ℝ) * PowerSeries.coeff (m + 1 - ∑ l : S, j l) (H_ps z)) +
      ∑ l₀ : S, (w l₀.1 (j l₀) * powSumR z (j l₀)) *
        (∏ l ∈ Finset.univ.erase l₀, w l.1 (j l) / (j l : ℝ) * powSumR z (j l)) *
        PowerSeries.coeff (m + 1 - ∑ l : S, j l) (H_ps z) := by
    intro j hj
    have hle : ∑ l : S, j l ≤ m + 1 := (Finset.mem_filter.mp hj).2
    have hm_split : ((m : ℝ) + 1) = ((m + 1 - ∑ l : S, j l : ℕ) : ℝ) + ∑ l : S, (j l : ℝ) := by
      rw [Nat.cast_sub hle, Nat.cast_sum]; push_cast; ring
    rw [hm_split, add_mul]
    congr 1
    · ring
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l₀ _ => ?_
      have hjpos : 1 ≤ j l₀ := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hj).1 l₀)).1
      have hjne : (j l₀ : ℝ) ≠ 0 := by exact_mod_cast (show j l₀ ≠ 0 by omega)
      rw [← Finset.mul_prod_erase Finset.univ (fun l : S => w l.1 (j l) / (j l : ℝ) * powSumR z (j l))
            (Finset.mem_univ l₀)]
      field_simp [hjne]
  rw [Finset.sum_congr rfl hsplit_term, Finset.sum_add_distrib]
  simp_rw [mul_add, Finset.sum_add_distrib]
  congr 1
  · -- Part 1: (m + 1 - ∑ j) * coeff (m + 1 - ∑ j) (H_ps z)
    have hpart1 : ∀ j ∈ Dom (m + 1) S,
        (∏ l : S, w l.1 (j l) / (j l : ℝ) * powSumR z (j l)) *
          (((m + 1 - ∑ l : S, j l : ℕ) : ℝ) * PowerSeries.coeff (m + 1 - ∑ l : S, j l) (H_ps z)) =
        ∑ r ∈ Finset.range (m + 1),
          if ∑ l : S, j l ≤ m - r then
            powSumR z (r + 1) *
              ((∏ l : S, w l.1 (j l) / (j l : ℝ) * powSumR z (j l)) *
                PowerSeries.coeff (m - r - ∑ l : S, j l) (H_ps z))
          else 0 := by
      intro j hj
      have hle : ∑ l : S, j l ≤ m + 1 := (Finset.mem_filter.mp hj).2
      by_cases heq : ∑ l : S, j l = m + 1
      · rw [heq, Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero]
        symm
        refine Finset.sum_eq_zero fun r hr => ?_
        have hnot : ¬ m + 1 ≤ m - r := by omega
        rw [ite_eq_right hnot]
      · have hlt : ∑ l : S, j l ≤ m := by omega
        set d := m - ∑ l : S, j l
        have hd1 : m + 1 - ∑ l : S, j l = d + 1 := by omega
        rw [hd1, Nat.cast_add, Nat.cast_one, coeff_H_ps_recurrence z d, Finset.mul_sum]
        have hsub : Finset.range (d + 1) ⊆ Finset.range (m + 1) := Finset.range_mono (by omega)
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        have hfilt : (Finset.range (m + 1)).filter (fun r => ∑ l : S, j l ≤ m - r) = Finset.range (d + 1) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hfilt]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hsub_eq : d - r = m - r - ∑ l : S, j l := by omega
        rw [hsub_eq]; ring
    rw [Finset.sum_congr rfl hpart1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.mul_sum]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j
    simp only [Dom, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hpi, _⟩, hle⟩
      refine ⟨fun l => ⟨(hpi l).1, ?_⟩, hle⟩
      have hsingle : j l ≤ ∑ l' : S, j l' :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
      omega
    · rintro ⟨hpi, hle⟩
      exact ⟨⟨fun l => ⟨(hpi l).1, by have := (hpi l).2; omega⟩, by omega⟩, hle⟩
  · -- Part 2: ∑ j, ∑ l₀ : S, ... = ∑ r, powSumR z (r+1) * ∑ l₀ ∈ S, w l₀ (r+1) * B_val (m-r) (S.erase l₀)
    rw [Finset.sum_comm]
    have hRHS : ∑ r ∈ Finset.range (m + 1), powSumR z (r + 1) *
        ∑ l₀ ∈ S, w l₀ (r + 1) * ∑ j ∈ Dom (m - r) (S.erase l₀),
          (∏ l : ↥(S.erase l₀), w l.1 (j l) / (j l : ℝ) * powSumR z (j l)) *
          PowerSeries.coeff (m - r - ∑ l : ↥(S.erase l₀), j l) (H_ps z) =
        ∑ l₀ : S, ∑ r ∈ Finset.range (m + 1), ∑ j ∈ Dom (m - r) (S.erase l₀.1),
          (w l₀.1 (r + 1) * powSumR z (r + 1)) *
          (∏ l : ↥(S.erase l₀.1), w l.1 (j l) / (j l : ℝ) * powSumR z (j l)) *
          PowerSeries.coeff (m - r - ∑ l : ↥(S.erase l₀.1), j l) (H_ps z) := by
      have h1 : ∀ r ∈ Finset.range (m + 1),
          powSumR z (r + 1) * ∑ l₀ ∈ S, w l₀ (r + 1) *
            ∑ j ∈ Dom (m - r) (S.erase l₀),
              (∏ l : ↥(S.erase l₀), w l.1 (j l) / (j l : ℝ) * powSumR z (j l)) *
              PowerSeries.coeff (m - r - ∑ l : ↥(S.erase l₀), j l) (H_ps z) =
          ∑ l₀ : S, ∑ j ∈ Dom (m - r) (S.erase l₀.1),
            (w l₀.1 (r + 1) * powSumR z (r + 1)) *
            (∏ l : ↥(S.erase l₀.1), w l.1 (j l) / (j l : ℝ) * powSumR z (j l)) *
            PowerSeries.coeff (m - r - ∑ l : ↥(S.erase l₀.1), j l) (H_ps z) := by
        intro r _
        rw [Finset.mul_sum, ← Finset.sum_attach S]
        refine Finset.sum_congr rfl fun l₀ _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    rw [hRHS]
    refine Finset.sum_congr rfl fun l₀ _ => ?_
    rw [Finset.sum_sigma']
    symm
    refine Finset.sum_bij
      (fun x _ => fun l : S => if hl : l.1 = l₀.1 then x.1 + 1 else x.2 ⟨l.1, Finset.mem_erase.mpr ⟨hl, l.2⟩⟩)
      (fun x hx => ?_)
      (fun x₁ hx₁ x₂ hx₂ h => ?_)
      (fun j hj => ?_)
      (fun x hx => ?_)
    · obtain ⟨hr, hj'⟩ := Finset.mem_sigma.mp hx
      have hrm : x.1 < m + 1 := Finset.mem_range.mp hr
      obtain ⟨hpi, hsum⟩ := Finset.mem_filter.mp hj'
      rw [Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun l => ?_, ?_⟩
      · split_ifs with hl
        · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · have h := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hpi ⟨l.1, Finset.mem_erase.mpr ⟨hl, l.2⟩⟩)
          exact Finset.mem_Icc.mpr ⟨h.1, by omega⟩
      · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l₀)]
        simp only [↓reduceDIte]
        have hsum_eq : ∑ l ∈ Finset.univ.erase l₀,
            (if hl : l.1 = l₀.1 then x.1 + 1 else x.2 ⟨l.1, Finset.mem_erase.mpr ⟨hl, l.2⟩⟩) =
            ∑ l : ↥(S.erase l₀.1), x.2 l := by
          symm
          refine Finset.sum_bij (fun y _ => ⟨y.1, Finset.mem_of_mem_erase y.2⟩)
            (fun y _ => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp y.2).1 (congrArg Subtype.val h), Finset.mem_univ _⟩)
            (fun y₁ _ y₂ _ h => Subtype.ext (Subtype.mk.inj h))
            (fun l hl => ⟨⟨l.1, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hl).1 (Subtype.ext h), l.2⟩⟩,
              Finset.mem_univ _, rfl⟩)
            (fun y _ => by have hne : y.1 ≠ l₀.1 := (Finset.mem_erase.mp y.2).1; simp [hne])
        rw [hsum_eq]; omega
    · have hr : x₁.1 = x₂.1 := by
        have h0 := congrFun h l₀
        simp only [↓reduceDIte] at h0
        omega
      have hj' : x₁.2 = x₂.2 := by
        funext y
        have hy := congrFun h ⟨y.1, Finset.mem_of_mem_erase y.2⟩
        have hne : y.1 ≠ l₀.1 := (Finset.mem_erase.mp y.2).1
        simp only [hne, ↓reduceDIte] at hy
        exact hy
      exact Sigma.ext hr (heq_of_eq hj')
    · obtain ⟨hpi, hsum⟩ := Finset.mem_filter.mp hj
      have h0 := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hpi l₀)
      let r := j l₀ - 1
      let j' : ↥(S.erase l₀.1) → ℕ := fun y => j ⟨y.1, Finset.mem_of_mem_erase y.2⟩
      have hsum_split : j l₀ + ∑ y : ↥(S.erase l₀.1), j' y = ∑ l : S, j l := by
        rw [← Finset.add_sum_erase Finset.univ j (Finset.mem_univ l₀)]
        congr 1
        refine Finset.sum_bij (fun y _ => ⟨y.1, Finset.mem_of_mem_erase y.2⟩)
          (fun y _ => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp y.2).1 (congrArg Subtype.val h), Finset.mem_univ _⟩)
          (fun y₁ _ y₂ _ h => Subtype.ext (Subtype.mk.inj h))
          (fun l hl => ⟨⟨l.1, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hl).1 (Subtype.ext h), l.2⟩⟩,
            Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      refine ⟨⟨r, j'⟩, ?_, ?_⟩
      · rw [Finset.mem_sigma]
        dsimp only
        refine ⟨Finset.mem_range.mpr (by omega), ?_⟩
        rw [Finset.mem_filter, Fintype.mem_piFinset]
        refine ⟨fun y => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hpi _)).1, ?_⟩, by omega⟩
        have hsingle : j' y ≤ ∑ y' : ↥(S.erase l₀.1), j' y' :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ y)
        omega
      · funext l; dsimp only; split_ifs with hl
        · have : l = l₀ := Subtype.ext hl
          rw [this]; dsimp [r]; omega
        · rfl
    · obtain ⟨hr, hj'⟩ := Finset.mem_sigma.mp hx
      have hsum_eq : ∑ l : S,
          (if hl : l.1 = l₀.1 then x.1 + 1 else x.2 ⟨l.1, Finset.mem_erase.mpr ⟨hl, l.2⟩⟩) =
          (x.1 + 1) + ∑ y : ↥(S.erase l₀.1), x.2 y := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l₀)]
        simp only [↓reduceDIte]
        congr 1
        symm
        refine Finset.sum_bij (fun y _ => ⟨y.1, Finset.mem_of_mem_erase y.2⟩)
          (fun y _ => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp y.2).1 (congrArg Subtype.val h), Finset.mem_univ _⟩)
          (fun y₁ _ y₂ _ h => Subtype.ext (Subtype.mk.inj h))
          (fun l hl => ⟨⟨l.1, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hl).1 (Subtype.ext h), l.2⟩⟩,
            Finset.mem_univ _, rfl⟩)
          (fun y _ => by have hne : y.1 ≠ l₀.1 := (Finset.mem_erase.mp y.2).1; simp [hne])
      simp only [↓reduceDIte, hsum_eq]
      have hsub_eq : m + 1 - (x.1 + 1 + ∑ y : ↥(S.erase l₀.1), x.2 y) = m - x.1 - ∑ y : ↥(S.erase l₀.1), x.2 y := by
        omega
      rw [hsub_eq]
      congr 2
      refine Finset.prod_bij (fun y _ => ⟨y.1, Finset.mem_of_mem_erase y.2⟩)
        (fun y _ => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp y.2).1 (congrArg Subtype.val h), Finset.mem_univ _⟩)
        (fun y₁ _ y₂ _ h => Subtype.ext (Subtype.mk.inj h))
        (fun l hl => ⟨⟨l.1, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hl).1 (Subtype.ext h), l.2⟩⟩,
          Finset.mem_univ _, rfl⟩)
        (fun y _ => by have hne : y.1 ≠ l₀.1 := (Finset.mem_erase.mp y.2).1; simp [hne])

lemma A_val_eq_B_val {n k : ℕ} (z : Fin n → ℝ) (w : Fin k → ℕ → ℝ) (m : ℕ) :
    ∀ S : Finset (Fin k), A_val z w m S = B_val z w m S := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro S
    cases m with
    | zero =>
      unfold A_val B_val
      have huniv : (Finset.univ : Finset (G 0)) = {1} := by ext σ; simp [Subsingleton.elim σ 1]
      have horb : orbits (1 : G 0) = ∅ := by ext C; simp [orbits]
      by_cases hS : S = ∅
      · subst hS
        rw [huniv, Finset.sum_singleton]
        have hop : orbitProd (powSumR z) (1 : G 0) = 1 := by simp [orbitProd, horb]
        rw [hop, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
        have hdom_A : (Finset.univ : Finset ((∅ : Finset (Fin k)) → Finset (Fin 0))) =
            {fun l => False.elim (Finset.notMem_empty l.1 l.2)} := by
          ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          funext l; exact False.elim (Finset.notMem_empty l.1 l.2)
        have hdom_B : ((Fintype.piFinset fun _ : (∅ : Finset (Fin k)) => Finset.Icc 1 0).filter
            (fun j => ∑ l : (∅ : Finset (Fin k)), j l ≤ 0)) =
            {fun l => False.elim (Finset.notMem_empty l.1 l.2)} := by
          ext j; simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton]
          constructor
          · intro _; funext l; exact False.elim (Finset.notMem_empty l.1 l.2)
          · intro _; exact ⟨fun l => False.elim (Finset.notMem_empty l.1 l.2), by simp⟩
        rw [hdom_A, hdom_B, Finset.sum_singleton, Finset.sum_singleton]
        have hc : Function.Injective (fun l : (∅ : Finset (Fin k)) => (False.elim (Finset.notMem_empty l.1 l.2) : Finset (Fin 0))) ∧
            ∀ l : (∅ : Finset (Fin k)), False :=
          ⟨fun l => False.elim (Finset.notMem_empty l.1 l.2), fun l => Finset.notMem_empty l.1 l.2⟩
        simp [horb, hc, coeff_H_ps_zero]
      · obtain ⟨l₀, hl₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS
        rw [huniv, Finset.sum_singleton]
        have hA0 : ∑ f : S → Finset (Fin 0),
            (if Function.Injective f ∧ ∀ l : S, f l ∈ orbits (1 : G 0) then ∏ l : S, w l.1 (f l).card else 0) = 0 := by
          refine Finset.sum_eq_zero fun f _ => ?_
          rw [ite_eq_right]
          intro h; have := h.2 ⟨l₀, hl₀⟩; rw [horb] at this; exact Finset.notMem_empty _ this
        have hB0 : ((Fintype.piFinset fun _ : S => Finset.Icc 1 0).filter (fun j => ∑ l : S, j l ≤ 0)) = ∅ := by
          ext j; simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, Finset.notMem_empty, iff_false]
          intro h; have := h.1 ⟨l₀, hl₀⟩; omega
        rw [hA0, hB0, zero_mul, mul_zero, Finset.sum_empty]
    | succ m =>
      have hpos : ((m : ℝ) + 1) ≠ 0 := by positivity
      apply mul_left_cancel₀ hpos
      rw [A_val_recurrence, B_val_recurrence]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hlt : m - r < m + 1 := by omega
      rw [ih (m - r) hlt S]
      congr 2
      refine Finset.sum_congr rfl fun l₀ _ => by rw [ih (m - r) hlt (S.erase l₀)]

lemma distinctCycleSum_poly_eq {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (d : Fin k → ℕ) :
    (1 / (n.factorial : ℝ)) • ∑ σ : G n, distinctCycleSum n k d σ • (Δpoly n * Ppoly n σ) =
      ∑ j ∈ (Fintype.piFinset fun _ : Fin k => Finset.Icc 1 n).filter (fun j => ∑ l, j l ≤ n),
        (∏ l : Fin k, ((j l : ℝ) / (n : ℝ)) ^ (d l) / (j l : ℝ)) •
          ((∏ l : Fin k, powSumPoly n (j l)) * aPoly n (hookExp n (n - ∑ l, j l))) := by
  -- Prove without Δpoly first, then multiply by Δpoly and use Δpoly_mul_hPoly!
  have hnoΔ : (1 / (n.factorial : ℝ)) • ∑ σ : G n, distinctCycleSum n k d σ • Ppoly n σ =
      ∑ j ∈ (Fintype.piFinset fun _ : Fin k => Finset.Icc 1 n).filter (fun j => ∑ l, j l ≤ n),
        (∏ l : Fin k, ((j l : ℝ) / (n : ℝ)) ^ (d l) / (j l : ℝ)) •
          ((∏ l : Fin k, powSumPoly n (j l)) * hPoly n (n - ∑ l, j l)) := by
    apply MvPolynomial.funext
    intro z
    rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, map_sum, map_sum]
    simp only [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, map_prod,
      eval_Ppoly, eval_powSumPoly, eval_hPoly]
    let w : Fin k → ℕ → ℝ := fun l r => ((r : ℝ) / (n : ℝ)) ^ (d l)
    have hAB := A_val_eq_B_val z w n (Finset.univ : Finset (Fin k))
    have hA_eq : A_val z w n Finset.univ =
        (1 / (n.factorial : ℝ)) * ∑ σ : G n, distinctCycleSum n k d σ * orbitProd (powSumR z) σ := by
      unfold A_val distinctCycleSum
      congr 1
      refine Finset.sum_congr rfl fun σ _ => ?_
      congr 1
      let e : (↥(Finset.univ : Finset (Fin k)) → Finset (Fin n)) ≃ (Fin k → Finset (Fin n)) :=
        Equiv.arrowCongr (Equiv.subtypeUnivEquiv Finset.mem_univ) (Equiv.refl _)
      rw [← Equiv.sum_comp e.symm]
      refine Finset.sum_congr rfl fun f _ => ?_
      have hinj : Function.Injective (e.symm f) ↔ Function.Injective f := by
        constructor
        · intro h l₁ l₂ h12
          have h12' : e.symm f ⟨l₁, Finset.mem_univ l₁⟩ = e.symm f ⟨l₂, Finset.mem_univ l₂⟩ := h12
          exact congrArg Subtype.val (h h12')
        · intro h l₁ l₂ h12; exact Subtype.ext (h h12)
      have hmem : (∀ l : ↥(Finset.univ : Finset (Fin k)), e.symm f l ∈ orbits σ) ↔ (∀ l, f l ∈ orbits σ) :=
        ⟨fun h l => h ⟨l, Finset.mem_univ l⟩, fun h l => h l.1⟩
      by_cases hc : Function.Injective f ∧ ∀ l, f l ∈ orbits σ
      · rw [ite_eq_left ⟨hinj.mpr hc.1, hmem.mpr hc.2⟩, ite_eq_left hc]
        exact (Finset.prod_coe_sort Finset.univ (fun l : Fin k => w l (f l).card))
      · have hc' : ¬ (Function.Injective (e.symm f) ∧ ∀ l : ↥(Finset.univ : Finset (Fin k)), e.symm f l ∈ orbits σ) :=
          fun h => hc ⟨hinj.mp h.1, hmem.mp h.2⟩
        rw [ite_eq_right hc', ite_eq_right hc]
    have hB_eq : B_val z w n Finset.univ =
        ∑ j ∈ (Fintype.piFinset fun _ : Fin k => Finset.Icc 1 n).filter (fun j => ∑ l, j l ≤ n),
          (∏ l : Fin k, ((j l : ℝ) / (n : ℝ)) ^ (d l) / (j l : ℝ)) *
          ((∏ l : Fin k, powSumR z (j l)) *
            ((1 / ((n - ∑ l, j l).factorial : ℝ)) * ∑ σ : G (n - ∑ l, j l), orbitProd (powSumR z) σ)) := by
      unfold B_val
      let e : (↥(Finset.univ : Finset (Fin k)) → ℕ) ≃ (Fin k → ℕ) :=
        Equiv.arrowCongr (Equiv.subtypeUnivEquiv Finset.mem_univ) (Equiv.refl _)
      refine Finset.sum_bij (fun j _ => e j)
        (fun j hj => ?_)
        (fun j₁ _ j₂ _ h => e.injective h)
        (fun j hj => ⟨e.symm j, ?_, e.apply_symm_apply j⟩)
        (fun j _ => ?_)
      · obtain ⟨hpi, hsum⟩ := Finset.mem_filter.mp hj
        rw [Finset.mem_filter, Fintype.mem_piFinset]
        refine ⟨fun l => Fintype.mem_piFinset.mp hpi ⟨l, Finset.mem_univ l⟩, ?_⟩
        rw [← Finset.sum_coe_sort Finset.univ (fun l => e j l)]
        exact hsum
      · obtain ⟨hpi, hsum⟩ := Finset.mem_filter.mp hj
        rw [Finset.mem_filter, Fintype.mem_piFinset]
        refine ⟨fun l => Fintype.mem_piFinset.mp hpi l.1, ?_⟩
        have hsum_eq : ∑ l : ↥(Finset.univ : Finset (Fin k)), e.symm j l = ∑ l : Fin k, j l :=
          Finset.sum_coe_sort Finset.univ (fun l : Fin k => j l)
        rw [hsum_eq]; exact hsum
      · have hsum_eq : ∑ l : ↥(Finset.univ : Finset (Fin k)), j l = ∑ l : Fin k, e j l :=
          (Finset.sum_coe_sort Finset.univ (fun l : Fin k => e j l))
        rw [hsum_eq, coeff_H_ps_eq_orbitProd]
        have hprod_eq : ∏ l : ↥(Finset.univ : Finset (Fin k)), w l.1 (j l) / (j l : ℝ) * powSumR z (j l) =
            (∏ l : Fin k, ((e j l : ℝ) / (n : ℝ)) ^ (d l) / (e j l : ℝ)) * (∏ l : Fin k, powSumR z (e j l)) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_coe_sort Finset.univ (fun l : Fin k => w l (e j l) / (e j l : ℝ) * powSumR z (e j l))
        rw [hprod_eq]; ring
    rw [← hA_eq, hAB, hB_eq]
  have hmul := congrArg (fun p => Δpoly n * p) hnoΔ
  rw [mul_smul_comm, Finset.mul_sum, Finset.mul_sum] at hmul
  have hLHS_eq : (1 / (n.factorial : ℝ)) • ∑ σ : G n, Δpoly n * (distinctCycleSum n k d σ • Ppoly n σ) =
      (1 / (n.factorial : ℝ)) • ∑ σ : G n, distinctCycleSum n k d σ • (Δpoly n * Ppoly n σ) := by
    congr 1; refine Finset.sum_congr rfl fun σ _ => by rw [mul_smul_comm]
  rw [hLHS_eq] at hmul
  rw [hmul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul_comm]
  congr 1
  calc Δpoly n * ((∏ l : Fin k, powSumPoly n (j l)) * hPoly n (n - ∑ l, j l))
      = (∏ l : Fin k, powSumPoly n (j l)) * (Δpoly n * hPoly n (n - ∑ l, j l)) := by ring
    _ = (∏ l : Fin k, powSumPoly n (j l)) * aPoly n (hookExp n (n - ∑ l, j l)) := by
        rw [Δpoly_mul_hPoly hn]

/-! ### Part 3: `powSumPoly * aPoly` expansion and Frobenius coordinates -/

lemma powSumPoly_mul_aPoly {n : ℕ} (s : ℕ) (e : Fin n → ℕ) :
    powSumPoly n s * aPoly n e = ∑ c : Fin n, aPoly n (Function.update e c (e c + s)) := by
  unfold powSumPoly aPoly
  rw [Matrix.det_apply, Finset.sum_mul]
  simp_rw [Finset.mul_sum, mul_smul_comm]
  rw [Finset.sum_comm]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      ∑ i : Fin n, Equiv.Perm.sign σ •
        ((MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ s *
          ∏ j : Fin n, (Matrix.of fun r c : Fin n => (MvPolynomial.X r : MvPolynomial (Fin n) ℝ) ^ (e c)) (σ j) j) =
      ∑ c : Fin n, Equiv.Perm.sign σ •
        ∏ j : Fin n, (Matrix.of fun r k : Fin n =>
          (MvPolynomial.X r : MvPolynomial (Fin n) ℝ) ^ (Function.update e c (e c + s) k)) (σ j) j := by
    intro σ
    rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    simp only [Matrix.of_apply]
    rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin n => (MvPolynomial.X (σ j) : MvPolynomial (Fin n) ℝ) ^ (e j))
          (Finset.mem_univ c),
        ← Finset.mul_prod_erase Finset.univ
          (fun j : Fin n => (MvPolynomial.X (σ j) : MvPolynomial (Fin n) ℝ) ^ (Function.update e c (e c + s) j))
          (Finset.mem_univ c)]
    have hrest : ∏ j ∈ Finset.univ.erase c,
          (MvPolynomial.X (σ j) : MvPolynomial (Fin n) ℝ) ^ (Function.update e c (e c + s) j) =
        ∏ j ∈ Finset.univ.erase c, (MvPolynomial.X (σ j) : MvPolynomial (Fin n) ℝ) ^ (e j) := by
      refine Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [hrest, Function.update_self, pow_add]
    ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => by rw [Matrix.det_apply]

lemma prod_powSumPoly_mul_aPoly {n k : ℕ} (j : Fin k → ℕ) (e : Fin n → ℕ) :
    (∏ l : Fin k, powSumPoly n (j l)) * aPoly n e =
      ∑ col : Fin k → Fin n,
        aPoly n (fun c => e c + ∑ l ∈ Finset.univ.filter (fun l => col l = c), j l) := by
  induction k generalizing e with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, Finset.filter_empty, Finset.sum_empty, add_zero]
    have huniv : (Finset.univ : Finset (Fin 0 → Fin n)) = {Fin.elim0} := by
      ext col
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim col Fin.elim0
    rw [huniv, Finset.sum_singleton]
  | succ k ih =>
    rw [Fin.prod_univ_succ, mul_assoc]
    change powSumPoly n (j 0) * ((∏ l : Fin k, powSumPoly n ((j ∘ Fin.succ) l)) * aPoly n e) = _
    rw [ih (j ∘ Fin.succ) e, Finset.mul_sum]
    simp_rw [powSumPoly_mul_aPoly]
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_bij (fun p _ => Fin.cons p.2 p.1)
      (fun _ _ => Finset.mem_univ _)
      (fun p₁ _ p₂ _ h => Prod.ext (by funext l; have := congrFun h l.succ; simpa using this)
        (by have := congrFun h 0; simpa using this))
      (fun col _ => ⟨(fun l => col l.succ, col 0), Finset.mem_univ _,
        by funext l; exact Fin.cases rfl (fun _ => rfl) l⟩)
      (fun p _ => ?_)
    congr 1
    funext c
    simp only [Finset.sum_filter]
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    by_cases hc : c = p.2
    · subst hc
      rw [Function.update_self, ite_eq_left rfl]
      dsimp only [Function.comp_apply]
      omega
    · rw [Function.update_of_ne hc, ite_eq_right (Ne.symm hc), zero_add]; rfl

lemma abs_coeff_aPoly_mExp_le {n : ℕ} (e : Fin n → ℕ) (a : Shape n n) :
    |(aPoly n e).coeff (toFinsupp (mExp a))| ≤
      if Function.Injective e ∧ Finset.univ.image e = Finset.univ.image (mExp a) then 1 else 0 := by
  rw [coeff_aPoly_monomial]
  by_cases hc : Function.Injective e ∧ Finset.univ.image e = Finset.univ.image (mExp a)
  · rw [ite_eq_left hc]
    -- At most one τ has e ∘ τ = mExp a (since e is injective)
    by_cases hex : ∃ τ : Equiv.Perm (Fin n), e ∘ τ = mExp a
    · obtain ⟨τ₀, hτ₀⟩ := hex
      rw [Finset.sum_eq_single τ₀]
      · rw [ite_eq_left hτ₀]
        rcases Int.units_eq_one_or (Equiv.Perm.sign τ₀) with h | h <;> simp [h]
      · intro τ _ hne
        rw [ite_eq_right]
        intro hτ
        apply hne
        exact Equiv.ext fun i => hc.1 (by have := congrFun (hτ.trans hτ₀.symm) i; exact this)
      · intro h; exact absurd (Finset.mem_univ τ₀) h
    · push Not at hex
      have h0 : ∑ τ : Equiv.Perm (Fin n), (if e ∘ τ = mExp a then ((Equiv.Perm.sign τ : ℤ) : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun τ _ => ite_eq_right (hex τ)
      rw [h0, abs_zero]; norm_num
  · rw [ite_eq_right hc]
    have h0 : ∑ τ : Equiv.Perm (Fin n), (if e ∘ τ = mExp a then ((Equiv.Perm.sign τ : ℤ) : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun τ _ => ?_
      rw [ite_eq_right]
      intro hcomp
      apply hc
      refine ⟨?_, ?_⟩
      · have hinj : Function.Injective (e ∘ τ) := hcomp.symm ▸ mExp_injective a
        intro x y hxy
        have := hinj (show (e ∘ τ) (τ⁻¹ x) = (e ∘ τ) (τ⁻¹ y) by simpa using hxy)
        exact τ⁻¹.injective this
      · ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩
          exact ⟨τ⁻¹ i, by have := congrFun hcomp (τ⁻¹ i); simpa using this.symm⟩
        · rintro ⟨j, rfl⟩
          exact ⟨τ j, congrFun hcomp j⟩
    rw [h0, abs_zero]

/-! ### Frobenius coordinates of `a : Shape n n` -/

def S_set {n : ℕ} (a : Shape n n) : Finset ℕ := Finset.univ.image (mExp a)
def U_set {n : ℕ} (a : Shape n n) : Finset ℕ := (S_set a).filter (fun x => n ≤ x)
def V_set {n : ℕ} (a : Shape n n) : Finset ℕ := (Finset.range n) \ S_set a

lemma card_S_set {n : ℕ} (a : Shape n n) : (S_set a).card = n := by
  unfold S_set
  rw [Finset.card_image_of_injective _ (mExp_injective a), Finset.card_univ, Fintype.card_fin]

lemma card_V_set_eq_U_set {n : ℕ} (a : Shape n n) : (V_set a).card = (U_set a).card := by
  have h1 : (S_set a ∩ Finset.range n).card + (U_set a).card = n := by
    have hdisj : Disjoint (S_set a ∩ Finset.range n) (U_set a) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hlt : x < n := Finset.mem_range.mp (Finset.mem_inter.mp hx1).2
      have hge : n ≤ x := (Finset.mem_filter.mp hx2).2
      omega
    have hunion : (S_set a ∩ Finset.range n) ∪ U_set a = S_set a := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_range, U_set, Finset.mem_filter]
      rcases lt_or_ge x n with h | h <;> simp [h, not_lt.mpr, not_le.mpr]
    rw [← Finset.card_union_of_disjoint hdisj, hunion, card_S_set]
  have h2 : (S_set a ∩ Finset.range n).card + (V_set a).card = n := by
    have hdisj : Disjoint (S_set a ∩ Finset.range n) (V_set a) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).1
    have hunion : (S_set a ∩ Finset.range n) ∪ V_set a = Finset.range n := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, V_set, Finset.mem_sdiff]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]
  omega

lemma sum_U_sub_sum_V {n : ℕ} (a : Shape n n) :
    (∑ x ∈ U_set a, (x : ℝ)) - (∑ y ∈ V_set a, (y : ℝ)) = (n : ℝ) := by
  have hS : ∑ x ∈ S_set a, (x : ℝ) = (n : ℝ) + ((n * (n - 1) / 2 : ℕ) : ℝ) := by
    unfold S_set
    rw [Finset.sum_image (fun i _ j _ h => mExp_injective a h)]
    have := sum_mExp a
    exact_mod_cast this
  have hR : ∑ y ∈ Finset.range n, (y : ℝ) = ((n * (n - 1) / 2 : ℕ) : ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast Finset.sum_range_id n
  have hS_split : ∑ x ∈ S_set a, (x : ℝ) =
      (∑ x ∈ S_set a ∩ Finset.range n, (x : ℝ)) + ∑ x ∈ U_set a, (x : ℝ) := by
    have hdisj : Disjoint (S_set a ∩ Finset.range n) (U_set a) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      have := Finset.mem_range.mp (Finset.mem_inter.mp h1).2
      have := (Finset.mem_filter.mp h2).2; omega
    have hunion : (S_set a ∩ Finset.range n) ∪ U_set a = S_set a := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_range, U_set, Finset.mem_filter]
      rcases lt_or_ge x n with h | h <;> simp [h, not_lt.mpr, not_le.mpr]
    rw [← Finset.sum_union hdisj, hunion]
  have hR_split : ∑ y ∈ Finset.range n, (y : ℝ) =
      (∑ y ∈ S_set a ∩ Finset.range n, (y : ℝ)) + ∑ y ∈ V_set a, (y : ℝ) := by
    have hdisj : Disjoint (S_set a ∩ Finset.range n) (V_set a) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
    have hunion : (S_set a ∩ Finset.range n) ∪ V_set a = Finset.range n := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, V_set, Finset.mem_sdiff]; tauto
    rw [← Finset.sum_union hdisj, hunion]
  linarith

lemma sum_frobenius_nat {n : ℕ} (a : Shape n n) :
    (∑ x ∈ U_set a, (x - n)) + (∑ y ∈ V_set a, (n - 1 - y)) + (U_set a).card = n := by
  have hR : ((∑ x ∈ U_set a, (x - n) : ℕ) : ℝ) + ((∑ y ∈ V_set a, (n - 1 - y) : ℕ) : ℝ) +
      ((U_set a).card : ℝ) = (n : ℝ) := by
    have hU : ((∑ x ∈ U_set a, (x - n) : ℕ) : ℝ) =
        (∑ x ∈ U_set a, (x : ℝ)) - ((U_set a).card : ℝ) * (n : ℝ) := by
      rw [Nat.cast_sum]
      calc ∑ x ∈ U_set a, ((x - n : ℕ) : ℝ)
          = ∑ x ∈ U_set a, ((x : ℝ) - (n : ℝ)) :=
            Finset.sum_congr rfl fun x hx => Nat.cast_sub (Finset.mem_filter.mp hx).2
        _ = (∑ x ∈ U_set a, (x : ℝ)) - ∑ _x ∈ U_set a, (n : ℝ) := Finset.sum_sub_distrib _ _
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hV : ((∑ y ∈ V_set a, (n - 1 - y) : ℕ) : ℝ) =
        ((V_set a).card : ℝ) * ((n : ℝ) - 1) - (∑ y ∈ V_set a, (y : ℝ)) := by
      rw [Nat.cast_sum]
      calc ∑ y ∈ V_set a, ((n - 1 - y : ℕ) : ℝ)
          = ∑ y ∈ V_set a, (((n : ℝ) - 1) - (y : ℝ)) :=
            Finset.sum_congr rfl fun y hy => by
              have hylt : y < n := Finset.mem_range.mp (Finset.mem_sdiff.mp hy).1
              rw [Nat.cast_sub (by omega : y ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        _ = (∑ _y ∈ V_set a, ((n : ℝ) - 1)) - ∑ y ∈ V_set a, (y : ℝ) := Finset.sum_sub_distrib _ _
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [hU, hV, card_V_set_eq_U_set]
    linarith [sum_U_sub_sum_V a]
  exact_mod_cast hR

lemma card_U_set_pos {n : ℕ} (hn : 1 ≤ n) (a : Shape n n) : 1 ≤ (U_set a).card := by
  by_contra h0
  have hcard0 : (U_set a).card = 0 := by omega
  have hUempty : U_set a = ∅ := Finset.card_eq_zero.mp hcard0
  have hVempty : V_set a = ∅ := Finset.card_eq_zero.mp (by rw [card_V_set_eq_U_set, hcard0])
  have h := sum_frobenius_nat a
  rw [hUempty, hVempty] at h
  simp at h; omega

lemma eigNum_frobenius {n : ℕ} (a : Shape n n) :
    eigNum n a =
      (∑ x ∈ U_set a, ((x - n : ℕ) : ℝ) * (((x - n : ℕ) : ℝ) + 1)) -
      (∑ y ∈ V_set a, ((n - 1 - y : ℕ) : ℝ) * (((n - 1 - y : ℕ) : ℝ) + 1)) := by
  have hS_sq : ∑ i : Fin n, (mExp a i : ℝ) ^ 2 = ∑ x ∈ S_set a, (x : ℝ) ^ 2 := by
    unfold S_set
    rw [Finset.sum_image (fun i _ j _ h => mExp_injective a h)]
  have hR_sq : ∑ i : Fin n, (i.1 : ℝ) ^ 2 = ∑ y ∈ Finset.range n, (y : ℝ) ^ 2 :=
    Fin.sum_univ_eq_sum_range (fun k : ℕ => (k : ℝ) ^ 2) n
  have hdiff_sq : (∑ x ∈ S_set a, (x : ℝ) ^ 2) - (∑ y ∈ Finset.range n, (y : ℝ) ^ 2) =
      (∑ x ∈ U_set a, (x : ℝ) ^ 2) - (∑ y ∈ V_set a, (y : ℝ) ^ 2) := by
    have hdisj1 : Disjoint (S_set a ∩ Finset.range n) (U_set a) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      have := Finset.mem_range.mp (Finset.mem_inter.mp h1).2
      have := (Finset.mem_filter.mp h2).2; omega
    have hunion1 : (S_set a ∩ Finset.range n) ∪ U_set a = S_set a := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_range, U_set, Finset.mem_filter]
      rcases lt_or_ge x n with h | h <;> simp [h, not_lt.mpr, not_le.mpr]
    have hdisj2 : Disjoint (S_set a ∩ Finset.range n) (V_set a) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
    have hunion2 : (S_set a ∩ Finset.range n) ∪ V_set a = Finset.range n := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, V_set, Finset.mem_sdiff]; tauto
    have h1 : ∑ x ∈ S_set a, (x : ℝ) ^ 2 =
        (∑ x ∈ S_set a ∩ Finset.range n, (x : ℝ) ^ 2) + ∑ x ∈ U_set a, (x : ℝ) ^ 2 := by
      rw [← Finset.sum_union hdisj1, hunion1]
    have h2 : ∑ y ∈ Finset.range n, (y : ℝ) ^ 2 =
        (∑ y ∈ S_set a ∩ Finset.range n, (y : ℝ) ^ 2) + ∑ y ∈ V_set a, (y : ℝ) ^ 2 := by
      rw [← Finset.sum_union hdisj2, hunion2]
    rw [h1, h2]; ring
  have hU_sq : ∑ x ∈ U_set a, (x : ℝ) ^ 2 =
      ((U_set a).card : ℝ) * (n : ℝ) ^ 2 +
      (2 * (n : ℝ) - 1) * (∑ x ∈ U_set a, ((x - n : ℕ) : ℝ)) +
      ∑ x ∈ U_set a, ((x - n : ℕ) : ℝ) * (((x - n : ℕ) : ℝ) + 1) := by
    have hterm : ∀ x ∈ U_set a, (x : ℝ) ^ 2 =
        (n : ℝ) ^ 2 + (2 * (n : ℝ) - 1) * ((x - n : ℕ) : ℝ) +
        ((x - n : ℕ) : ℝ) * (((x - n : ℕ) : ℝ) + 1) := by
      intro x hx
      have hge : n ≤ x := (Finset.mem_filter.mp hx).2
      rw [Nat.cast_sub hge]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  have hV_sq : ∑ y ∈ V_set a, (y : ℝ) ^ 2 =
      ((V_set a).card : ℝ) * ((n : ℝ) - 1) ^ 2 -
      (2 * (n : ℝ) - 1) * (∑ y ∈ V_set a, ((n - 1 - y : ℕ) : ℝ)) +
      ∑ y ∈ V_set a, ((n - 1 - y : ℕ) : ℝ) * (((n - 1 - y : ℕ) : ℝ) + 1) := by
    have hterm : ∀ y ∈ V_set a, (y : ℝ) ^ 2 =
        ((n : ℝ) - 1) ^ 2 - (2 * (n : ℝ) - 1) * ((n - 1 - y : ℕ) : ℝ) +
        ((n - 1 - y : ℕ) : ℝ) * (((n - 1 - y : ℕ) : ℝ) + 1) := by
      intro y hy
      have hlt : y < n := Finset.mem_range.mp (Finset.mem_sdiff.mp hy).1
      rw [Nat.cast_sub (by omega : y ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  have hfrob : (∑ x ∈ U_set a, ((x - n : ℕ) : ℝ)) + (∑ y ∈ V_set a, ((n - 1 - y : ℕ) : ℝ)) +
      ((U_set a).card : ℝ) = (n : ℝ) := by
    exact_mod_cast sum_frobenius_nat a
  unfold eigNum
  rw [hS_sq, hR_sq, hdiff_sq, hU_sq, hV_sq, card_V_set_eq_U_set]
  nlinarith

lemma eq_trivShape_of_card_U_one_mem_V {n : ℕ} (hn : 1 ≤ n) (a : Shape n n)
    (hr : (U_set a).card = 1) (heps : n - 1 ∈ V_set a) : a = trivShape n hn := by
  have hVcard : (V_set a).card = 1 := by rw [card_V_set_eq_U_set, hr]
  have hV_eq : V_set a = {n - 1} := by
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hVcard
    rw [hy] at heps ⊢
    rw [Finset.mem_singleton.mp heps]
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hr
  have hfrob := sum_frobenius_nat a
  rw [hx, hV_eq] at hfrob
  simp only [Finset.sum_singleton, Finset.card_singleton, Nat.sub_self, add_zero] at hfrob
  have hx_ge : n ≤ x := by
    have : x ∈ U_set a := by rw [hx]; exact Finset.mem_singleton_self x
    exact (Finset.mem_filter.mp this).2
  have hx_val : x = 2 * n - 1 := by omega
  have hS_eq : S_set a = S_set (trivShape n hn) := by
    ext z
    have hS_triv : S_set (trivShape n hn) = insert (2 * n - 1) (Finset.range (n - 1)) := by
      ext y
      simp only [S_set, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_range]
      constructor
      · rintro ⟨i, rfl⟩
        dsimp [mExp, trivShape]
        split_ifs with hi0
        · left; omega
        · right; omega
      · rintro (rfl | hlt)
        · refine ⟨⟨0, hn⟩, ?_⟩; dsimp [mExp, trivShape]; omega
        · refine ⟨⟨n - 1 - y, by omega⟩, ?_⟩
          have hne : n - 1 - y ≠ 0 := by omega
          dsimp [mExp, trivShape]; rw [ite_eq_right hne]; omega
    rw [hS_triv, Finset.mem_insert, Finset.mem_range]
    by_cases hzn : n ≤ z
    · have : z ∈ S_set a ↔ z ∈ U_set a := by simp [U_set, hzn]
      rw [this, hx, Finset.mem_singleton, hx_val]
      omega
    · have hlt : z < n := by omega
      have : z ∈ S_set a ↔ z ∉ V_set a := by
        simp [V_set, Finset.mem_range.mpr hlt]
      rw [this, hV_eq, Finset.mem_singleton]
      omega
  -- Two shapes with the same S_set are equal!
  have hS_img : Finset.univ.image (mExp a) = Finset.univ.image (mExp (trivShape n hn)) := hS_eq
  have hrev1 : StrictMono (mExp a ∘ Fin.rev) := fun i j hij => mExp_strictAnti a (Fin.rev_lt_rev.mpr hij)
  have hrev2 : StrictMono (mExp (trivShape n hn) ∘ Fin.rev) :=
    fun i j hij => mExp_strictAnti (trivShape n hn) (Fin.rev_lt_rev.mpr hij)
  have himg1 : Finset.univ.image (mExp a ∘ Fin.rev) = S_set a := by
    ext z; simp only [S_set, Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨i, h⟩ => ⟨i.rev, h⟩, fun ⟨i, h⟩ => ⟨i.rev, by simpa using h⟩⟩
  have himg2 : Finset.univ.image (mExp (trivShape n hn) ∘ Fin.rev) = S_set a := by
    rw [hS_eq]
    ext z; simp only [S_set, Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨i, h⟩ => ⟨i.rev, h⟩, fun ⟨i, h⟩ => ⟨i.rev, by simpa using h⟩⟩
  have he1 := Finset.orderEmbOfFin_unique (card_S_set a)
    (fun i => by rw [← himg1]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)) hrev1
  have he2 := Finset.orderEmbOfFin_unique (card_S_set a)
    (fun i => by rw [← himg2]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)) hrev2
  apply mExp_eq_iff.mp
  funext i
  have := congrFun (he1.trans he2.symm) i.rev
  simpa using this


end TothP1D
end
