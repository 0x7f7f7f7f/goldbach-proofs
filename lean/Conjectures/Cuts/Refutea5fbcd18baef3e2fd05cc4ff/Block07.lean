import Conjectures.Cuts.Refutea5fbcd18baef3e2fd05cc4ff.Block06

-- SPDX-License-Identifier: Apache-2.0
/- Adapted from Obinna Okechukwu, Universality of double-critical graphs,
   https://github.com/obinnaokechukwu/math-results
   25bef282fb194241d77b24c1fa26aa758fcf7e1e,
   results/double-critical-conjecture, Apache-2.0.
   Changes include regrouping, library compatibility, proof adjustments
   and the bridge to the chromatic splitting statement. -/

-- DoubleCritical.RecognitionActual
section
namespace DoubleCritical.SpecialForms

open IncidencePlane DoubleCritical.FiniteExposure
open scoped BigOperators
noncomputable section

universe u
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]
variable {m d q half h : ℕ}
variable {b₀ : Block E m} {M : Finset (TernaryWord d)}
variable {C : Finset (Finset (TernaryWord d))}
variable (A : SpecialSetCertificate b₀ M C h)


def recognitionActualBlockEvent {J : Type*} [Fintype J] [DecidableEq J]
    {X : J → Type*} [∀ j, Fintype (X j)]
    (f : ∀ j, Fin 1 ↪ X j) (U : ∀ j, Finset (X j)) :
    Finset (∀ j, Equiv.Perm (X j)) := by
  classical
  exact (Finset.univ : Finset J).biUnion
    (fun j => selected (fun t => permLanding (f t) (U t)) {j})

theorem recognitionActualBlockEventMem {J : Type*} [Fintype J] [DecidableEq J]
    {X : J → Type*} [∀ j, Fintype (X j)]
    (f : ∀ j, Fin 1 ↪ X j) (U : ∀ j, Finset (X j))
    (w : ∀ j, Equiv.Perm (X j)) (j : J)
    (h : w j (f j 0) ∈ U j) :
    w ∈ recognitionActualBlockEvent f U := by
  classical
  unfold recognitionActualBlockEvent
  refine Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,?_⟩
  apply (mem_selected _ _ _).mpr
  intro t ht
  have he : t=j := Finset.mem_singleton.mp ht
  subst t
  simp only [permLanding,Finset.mem_filter,Finset.mem_univ,true_and]
  intro i
  have hi : i=0 := Subsingleton.elim i 0
  simpa only [hi] using h

theorem recognitionActualMemAtLeast {J : Type*} [Fintype J] [DecidableEq J]
    {X : J → Type*} [∀ j, Fintype (X j)]
    (S : ∀ j, Finset (X j)) (k : ℕ) (w : ∀ j, X j)
    (dc : DecidablePred (fun j => w j ∈ S j)) :
    w ∈ atLeast S k ↔
      k ≤ (@Finset.filter J (fun j => w j ∈ S j) dc Finset.univ).card := by
  classical
  simp only [atLeast,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro h
    apply h.trans_eq
    apply congrArg Finset.card
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  · intro h
    apply h.trans_eq
    apply congrArg Finset.card
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]

open scoped Classical in

theorem recognitionActualCanonicalCount {J L : Type*}
    [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]
    {X : J → L → Type*} [∀ j l, Fintype (X j l)]
    (f : ∀ j l, Fin 1 ↪ X j l) (U : ∀ j l, Finset (X j l))
    (denom jBound lBound : ℕ)
    (hdenom : ∀ j l, denom ≤ Fintype.card (X j l))
    (hU : ∀ j l, (U j l).card ≤ 1)
    (hJ : Fintype.card J ≤ jBound) (hL : Fintype.card L ≤ lBound) :
    (atLeast (fun j => recognitionActualBlockEvent (f j) (U j)) 32).card * denom^32 ≤
      Fintype.card (∀ j l, Equiv.Perm (X j l)) * (jBound*lBound)^32 := by
  classical
  have hb := @recognition32_conditioned J L ‹Fintype J› ‹DecidableEq J›
    ‹Fintype L› ‹DecidableEq L› X ‹∀ j l, Fintype (X j l)› f U denom hdenom hU
  change (atLeast (fun j => recognitionActualBlockEvent (f j) (U j)) 32).card*denom^32 ≤
    Fintype.card (∀ j l, Equiv.Perm (X j l)) *
      (Fintype.card J*Fintype.card L)^32 at hb
  exact hb.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul hJ hL) 32))

theorem recognitionActualTransportCount {J : Type*} [Fintype J] [DecidableEq J]
    {Y : J → Type*}
    (f₁ f₂ : ∀ j, Fintype (Y j)) (r₁ r₂ : Fintype (∀ j, Y j))
    (S : ∀ j, Finset (Y j)) (k denom budget : ℕ)
    (h : (@atLeast J _ _ Y f₂ S k).card*denom ≤
      @Fintype.card (∀ j, Y j) r₂*budget) :
    (@atLeast J _ _ Y f₁ S k).card*denom ≤
      @Fintype.card (∀ j, Y j) r₁*budget := by
  have hf : f₁=f₂ := funext (fun j => Subsingleton.elim _ _)
  have hr : @Fintype.card (∀ j, Y j) r₂ = @Fintype.card (∀ j, Y j) r₁ :=
    @Fintype.card_congr _ _ r₂ r₁ (Equiv.refl _)
  calc
    _ = (@atLeast J _ _ Y f₂ S k).card*denom :=
      congrArg (fun ff => (@atLeast J _ _ Y ff S k).card*denom) hf
    _ ≤ _ := h
    _ = _ := congrArg (fun n : ℕ => n*budget) hr

theorem recognitionActualFreshCount {J L : Type*}
    [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]
    {X : J → L → Type*} [∀ j l, Fintype (X j l)]
    (f : ∀ j l, Fin 1 ↪ X j l) (U : ∀ j l, Finset (X j l))
    (denom jBound lBound : ℕ)
    (hdenom : ∀ j l, denom ≤ Fintype.card (X j l))
    (hU : ∀ j l, (U j l).card ≤ 1)
    (hJ : Fintype.card J ≤ jBound) (hL : Fintype.card L ≤ lBound) :
    ∃ familyF : ∀ j, Fintype (∀ l, Equiv.Perm (X j l)),
      ∃ freshF : Fintype (∀ j l, Equiv.Perm (X j l)),
        (@atLeast J ‹Fintype J› ‹DecidableEq J›
          (fun j => ∀ l, Equiv.Perm (X j l)) familyF
          (fun j => @recognitionActualBlockEvent L ‹Fintype L› ‹DecidableEq L›
            (X j) (fun l => ‹∀ j l, Fintype (X j l)› j l) (f j) (U j)) 32).card * denom^32 ≤
          @Fintype.card (∀ j l, Equiv.Perm (X j l)) freshF * (jBound*lBound)^32 := by
  have hb := @recognitionActualCanonicalCount J L ‹Fintype J› ‹DecidableEq J›
    ‹Fintype L› ‹DecidableEq L› X ‹∀ j l, Fintype (X j l)›
    f U denom jBound lBound hdenom hU hJ hL
  exact ⟨_,_,hb⟩

theorem recognitionActualHistoryCount {O H R : Type*} [Fintype O] [Fintype R]
    (split : O ≃ H × R) (dummy : R) (bad : Finset O)
    (next : H → Finset R) (denom budget : ℕ)
    (hsub : ∀ w ∈ bad, (split w).2 ∈ next (split w).1)
    (hcount : ∀ a, (next a).card*denom ≤ Fintype.card R*budget) :
    bad.card*denom ≤ Fintype.card O*budget := by
  classical
  let frozenF : Fintype H := Fintype.ofInjective (fun a => split.symm (a,dummy))
    (fun a b he => congrArg Prod.fst (split.symm.injective he))
  let histories : Finset H := @Finset.univ H frozenF
  let X := extendHistories histories next
  have hs : bad ⊆ X.image split.symm := by
    intro w hw
    refine Finset.mem_image.mpr ⟨split w,?_,split.left_inv w⟩
    change split w ∈ histories.biUnion (fun a => (next a).image (fun r => (a,r)))
    exact Finset.mem_biUnion.mpr ⟨(split w).1,Finset.mem_univ _,
      Finset.mem_image.mpr ⟨(split w).2,hsub w hw,Prod.eta _⟩⟩
  have hb := extend_history_count histories next denom budget (fun a _ => hcount a)
  have hprod : histories.card * Fintype.card R = Fintype.card O := by
    let productF : Fintype (H × R) := @instFintypeProd H R frozenF inferInstance
    calc
      _ = @Fintype.card H frozenF * Fintype.card R := congrArg
        (fun n : ℕ => n * Fintype.card R) Finset.card_univ
      _ = @Fintype.card (H × R) productF := (@Fintype.card_prod H R frozenF inferInstance).symm
      _ = _ := @Fintype.card_congr _ _ productF inferInstance split.symm
  calc
    _ ≤ (X.image split.symm).card*denom := Nat.mul_le_mul_right _ (Finset.card_le_card hs)
    _ ≤ X.card*denom := Nat.mul_le_mul_right _ Finset.card_image_le
    _ ≤ histories.card*Fintype.card R*budget := hb
    _ = _ := congrArg (fun n : ℕ => n*budget) hprod

abbrev RecOtherBlock (v : (Vertices (Block E m) d)) := {b : (Block E m) // b ≠ v.1}
abbrev RecOtherPhase (π : (Phases (Block E m) d)) := {ρ : (Phases (Block E m) d) // ρ ≠ π}

abbrev RecFrozen (π : (Phases (Block E m) d)) (v : (Vertices (Block E m) d)) :=
  GroupSamples E m d ×
    (∀ b : (Block E m), Equiv.Perm (ordinarySet A π b)) ×
    (∀ ρ : RecOtherPhase π, Equiv.Perm (ordinarySet A ρ.val v.1)) ×
    TypeSamples E m

abbrev RecFresh (π : (Phases (Block E m) d)) (v : (Vertices (Block E m) d)) :=
  ∀ b : RecOtherBlock v, ∀ ρ : RecOtherPhase π,
    Equiv.Perm (ordinarySet A ρ.val b.val)

noncomputable local instance recognitionActualOtherPhaseFintype (π : (Phases (Block E m) d)) :
    Fintype (RecOtherPhase π) := by
  classical
  exact @Subtype.fintype (Phases (Block E m) d) (fun ρ => ρ ≠ π) (Classical.decPred _) inferInstance

noncomputable local instance recognitionActualPhaseFamilyFintype (π : (Phases (Block E m) d)) (v : (Vertices (Block E m) d))
    (k : RecOtherBlock v) :
    Fintype (∀ ρ : RecOtherPhase π, Equiv.Perm (ordinarySet A ρ.val k.val)) := by
  classical
  exact @Pi.instFintype (RecOtherPhase π)
    (fun ρ => Equiv.Perm (ordinarySet A ρ.val k.val))
    inferInstance (recognitionActualOtherPhaseFintype π)
    (fun ρ => @Equiv.instFintype (ordinarySet A ρ.val k.val) (ordinarySet A ρ.val k.val)
      inferInstance inferInstance (Finset.fintypeCoeSort _) (Finset.fintypeCoeSort _))

noncomputable local instance recognitionActualFreshFintype (π : (Phases (Block E m) d)) (v : (Vertices (Block E m) d)) :
    Fintype (RecFresh A π v) := by
  classical
  exact @Pi.instFintype (RecOtherBlock v)
    (fun k => ∀ ρ : RecOtherPhase π, Equiv.Perm (ordinarySet A ρ.val k.val))
    inferInstance inferInstance (fun k => recognitionActualPhaseFamilyFintype A π v k)

def recMergeLocal (π : (Phases (Block E m) d)) (v : (Vertices (Block E m) d)) (a : RecFrozen A π v)
    (r : RecFresh A π v) (ρ : (Phases (Block E m) d)) (b : (Block E m)) :
    Equiv.Perm (ordinarySet A ρ b) :=
  if hρ : ρ = π then hρ.symm ▸ a.2.1 b
  else if hb : b = v.1 then hb.symm ▸ a.2.2.1 ⟨ρ,hρ⟩
  else r ⟨b,hb⟩ ⟨ρ,hρ⟩

def recMerge (π : (Phases (Block E m) d)) (v : (Vertices (Block E m) d)) (a : RecFrozen A π v)
    (r : RecFresh A π v) : (PhaseSamples A) :=
  (a.1, recMergeLocal A π v a r, a.2.2.2)

omit [Field E] [Fintype E] in
@[simp] theorem rec_merge_pi (π : (Phases (Block E m) d)) (v : (Vertices (Block E m) d)) (a : RecFrozen A π v)
    (r : RecFresh A π v) (b : (Block E m)) :
    (recMerge A π v a r).2.1 π b = a.2.1 b := by
  simp [recMerge,recMergeLocal]

omit [Field E] [Fintype E] in
@[simp] theorem rec_merge_anchor (π : (Phases (Block E m) d)) (v : (Vertices (Block E m) d)) (a : RecFrozen A π v)
    (r : RecFresh A π v) (ρ : RecOtherPhase π) :
    (recMerge A π v a r).2.1 ρ.val v.1 = a.2.2.1 ρ := by
  simp [recMerge,recMergeLocal,ρ.property]

omit [Field E] [Fintype E] in
@[simp] theorem rec_merge_fresh (π : (Phases (Block E m) d)) (v : (Vertices (Block E m) d)) (a : RecFrozen A π v)
    (r : RecFresh A π v) (b : RecOtherBlock v) (ρ : RecOtherPhase π) :
    (recMerge A π v a r).2.1 ρ.val b.val = r b ρ := by
  simp [recMerge,recMergeLocal,b.property,ρ.property]

def recognitionSplit (π : (Phases (Block E m) d)) (v : (Vertices (Block E m) d)) :
    (PhaseSamples A) ≃ RecFrozen A π v × RecFresh A π v where
  toFun ω := ((ω.1,ω.2.1 π,fun ρ => ω.2.1 ρ.val v.1,ω.2.2),
    fun b ρ => ω.2.1 ρ.val b.val)
  invFun ar := recMerge A π v ar.1 ar.2
  left_inv ω := by
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · funext ρ b
        by_cases hρ : ρ = π
        · subst ρ
          simp [recMerge,recMergeLocal]
        · by_cases hb : b = v.1
          · subst b
            simp [recMerge,recMergeLocal,hρ]
          · simp [recMerge,recMergeLocal,hρ,hb]
      · rfl
  right_inv ar := by
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · apply Prod.ext
        · funext b
          exact rec_merge_pi A π v ar.1 ar.2 b
        · apply Prod.ext
          · funext ρ
            exact rec_merge_anchor A π v ar.1 ar.2 ρ
          · rfl
    · funext b ρ
      exact rec_merge_fresh A π v ar.1 ar.2 b ρ

def recFrozenSample (π : (Phases (Block E m) d)) (v : (Vertices (Block E m) d)) (a : RecFrozen A π v) : (PhaseSamples A) :=
  recMerge A π v a (fun _ _ => Equiv.refl _)

variable (hc : Fintype.card E=2*half) (hroom : (6*d+3)*3*q≤half)
variable (hd : 1≤d)
variable (G : SimpleGraph (TernaryWord d))
variable (hclique : ∀ S∈C,∀ x∈S,∀ y∈S,x≠y → G.Adj x y)

theorem recognition_bin_formula (ω : (PhaseSamples A)) (ρ : (Phases (Block E m) d)) (n : (BinName ((3^(d-1))))) (x : (Vertices (Block E m) d)) :
    x∈(sampleGraph A hc hroom hd G hclique ω).bin ρ n ↔
      ∃ a : ordinarySet A ρ x.1,a.val=x.2 ∧
        (baseBijections A hc hroom hd ω.1 ρ x.1
          (ω.2.1 ρ x.1 a)).val=n := by
  change x∈packedBin A (permutedPalettes hc hroom ω.1)
      (chosenBijections A hc hroom hd ω) ρ n ↔ _
  exact mem_packedBin A (permutedPalettes hc hroom ω.1)
    (chosenBijections A hc hroom hd ω) ρ n x

theorem rec_frozen_pi_bin (π : (Phases (Block E m) d)) (v : (Vertices (Block E m) d)) (a : RecFrozen A π v)
    (r : RecFresh A π v) (n : (BinName ((3^(d-1))))) (x : (Vertices (Block E m) d)) :
    x∈(sampleGraph A hc hroom hd G hclique (recMerge A π v a r)).bin π n ↔
    x∈(sampleGraph A hc hroom hd G hclique (recFrozenSample A π v a)).bin π n := by
  simp only [recognition_bin_formula,recFrozenSample,rec_merge_pi]; rfl

theorem rec_frozen_anchor_bin (π : (Phases (Block E m) d)) (v : (Vertices (Block E m) d)) (a : RecFrozen A π v)
    (r : RecFresh A π v) (ρ : RecOtherPhase π) (n : (BinName ((3^(d-1))))) :
    v∈(sampleGraph A hc hroom hd G hclique (recMerge A π v a r)).bin ρ.val n ↔
    v∈(sampleGraph A hc hroom hd G hclique (recFrozenSample A π v a)).bin ρ.val n := by
  simp only [recognition_bin_formula,recFrozenSample,rec_merge_anchor]; rfl

omit [Field E] [Fintype E] in
include hd in
theorem rec_ordinary_card_lower (ρ : (Phases (Block E m) d)) (k : (Block E m)) :
    2*((3^(d-1))) ≤ Fintype.card (ordinarySet A ρ k) := by
  classical
  rw [Fintype.card_coe,ordinary_card A hd]
  by_cases hk:k=ρ.1
  · rw [ite_eq_left hk]
  · rw [ite_eq_right hk]
    omega

omit [Field E] [Fintype E] in
include hd in
theorem rec_ordinary_nonempty (ρ : (Phases (Block E m) d)) (k : (Block E m)) :
    Nonempty (ordinarySet A ρ k) := by
  apply Fintype.card_pos_iff.mp
  have hp : 0<((3^(d-1))) := Nat.pow_pos (by decide)
  exact (by omega : 0<2*((3^(d-1)))).trans_le (rec_ordinary_card_lower A hd ρ k)

def recPosition (π : (Phases (Block E m) d)) (v : (Vertices (Block E m) d)) (a : RecFrozen A π v) (n : (BinName ((3^(d-1)))))
    (k : RecOtherBlock v) (ρ : RecOtherPhase π) :
    Fin 1 ↪ ordinarySet A ρ.val k.val := by
  classical
  exact ⟨fun _ =>
    if hx : ∃ x : ordinarySet A ρ.val k.val,
        (k.val,x.val)∈(sampleGraph A hc hroom hd G hclique
          (recFrozenSample A π v a)).bin π n then Classical.choose hx
    else Classical.choice (rec_ordinary_nonempty A hd ρ.val k.val),
    fun i j _ => Subsingleton.elim i j⟩

theorem rec_position_eq (π : (Phases (Block E m) d)) (v : (Vertices (Block E m) d)) (a : RecFrozen A π v) (n : (BinName ((3^(d-1)))))
    (k : RecOtherBlock v) (ρ : RecOtherPhase π)
    (x : ordinarySet A ρ.val k.val)
    (hx : (k.val,x.val)∈(sampleGraph A hc hroom hd G hclique
      (recFrozenSample A π v a)).bin π n) :
    recPosition A hc hroom hd G hclique π v a n k ρ 0=x := by
  classical
  let D := sampleGraph A hc hroom hd G hclique (recFrozenSample A π v a)
  have hh : ∃ y : ordinarySet A ρ.val k.val,(k.val,y.val)∈D.bin π n := ⟨x,hx⟩
  have he := D.binAtMostOnePerBlock π n _ _ (Classical.choose_spec hh) hx (by rfl)
  apply Subtype.ext
  change (if h' : ∃ y : ordinarySet A ρ.val k.val,
      (k.val,y.val)∈D.bin π n then Classical.choose h'
      else Classical.choice (rec_ordinary_nonempty A hd ρ.val k.val)).val = x.val
  rw [dite_eq_left hh]
  exact congrArg Prod.snd he

def recTarget (π : (Phases (Block E m) d)) (v : (Vertices (Block E m) d)) (a : RecFrozen A π v)
    (k : RecOtherBlock v) (ρ : RecOtherPhase π) :
    Finset (ordinarySet A ρ.val k.val) := by
  classical
  exact Finset.univ.filter (fun x => ∃ n : (BinName ((3^(d-1)))),
    v∈(sampleGraph A hc hroom hd G hclique
      (recFrozenSample A π v a)).bin ρ.val n ∧
    (baseBijections A hc hroom hd a.1 ρ.val k.val x).val=n)

theorem rec_target_card (π : (Phases (Block E m) d)) (v : (Vertices (Block E m) d)) (a : RecFrozen A π v)
    (k : RecOtherBlock v) (ρ : RecOtherPhase π) :
    (recTarget A hc hroom hd G hclique π v a k ρ).card≤1 := by
  classical
  let D := sampleGraph A hc hroom hd G hclique (recFrozenSample A π v a)
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨n,hvn,hxn⟩ := (Finset.mem_filter.mp hx).2
  obtain ⟨n',hvn',hyn⟩ := (Finset.mem_filter.mp hy).2
  have he : n=n' := by
    by_contra hn
    exact Finset.disjoint_left.mp (D.binsDisjoint ρ.val n n' hn) hvn hvn'
  exact (baseBijections A hc hroom hd a.1 ρ.val k.val).injective
    (Subtype.ext (hxn.trans (he.trans hyn.symm)))

def recBlockSuccess (π : (Phases (Block E m) d)) (v : (Vertices (Block E m) d)) (a : RecFrozen A π v) (n : (BinName ((3^(d-1)))))
    (k : RecOtherBlock v) :
    Finset (∀ ρ : RecOtherPhase π, Equiv.Perm (ordinarySet A ρ.val k.val)) := by
  classical
  exact recognitionActualBlockEvent
    (recPosition A hc hroom hd G hclique π v a n k)
    (recTarget A hc hroom hd G hclique π v a k)

theorem rec_match_mem_success (π : (Phases (Block E m) d)) (v : (Vertices (Block E m) d)) (a : RecFrozen A π v)
    (r : RecFresh A π v) (n : (BinName ((3^(d-1))))) (u : (Vertices (Block E m) d))
    (hu : u∈(sampleGraph A hc hroom hd G hclique
      (recMerge A π v a r)).matchingPoints π n v) :
    ∃ hk : u.1≠v.1,
      r ⟨u.1,hk⟩∈recBlockSuccess A hc hroom hd G hclique π v a n ⟨u.1,hk⟩ := by
  classical
  let D := sampleGraph A hc hroom hd G hclique (recMerge A π v a r)
  change u∈D.matchingPoints π n v at hu
  have hm : u∈D.bin π n ∧ D.block u≠D.block v ∧ D.sharesOtherPhase π v u := by
    simpa only [PhaseData.matchingPoints,Finset.mem_filter] using hu
  obtain ⟨hk,ρ,hρ,c,hvc,huc⟩ := hm.2
  change u.1≠v.1 at hk
  let k : RecOtherBlock v := ⟨u.1,hk⟩
  let ρ' : RecOtherPhase π := ⟨ρ,hρ⟩
  obtain ⟨x,hx,hxn⟩ := (recognition_bin_formula A hc hroom hd G hclique
    (recMerge A π v a r) ρ c u).mp huc
  have huf := (rec_frozen_pi_bin A hc hroom hd G hclique π v a r n u).mp hm.1
  have hxf : (k.val,x.val)∈(sampleGraph A hc hroom hd G hclique
      (recFrozenSample A π v a)).bin π n := by
    have he : (k.val,x.val)=u := Prod.ext rfl hx
    exact he.symm ▸ huf
  have hxpos := rec_position_eq A hc hroom hd G hclique π v a n k ρ' x hxf
  have hvcf := (rec_frozen_anchor_bin A hc hroom hd G hclique π v a r ρ' c).mp hvc
  have hxn' : (baseBijections A hc hroom hd a.1 ρ'.val k.val (r k ρ' x)).val=c := by
    change (baseBijections A hc hroom hd a.1 ρ'.val k.val
      ((recMerge A π v a r).2.1 ρ'.val k.val x)).val=c at hxn
    rwa [rec_merge_fresh A π v a r k ρ'] at hxn
  refine ⟨hk,?_⟩
  unfold recBlockSuccess
  apply recognitionActualBlockEventMem _ _ (r k) ρ'
  rw [hxpos]
  simp only [recTarget,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨c,hvcf,hxn'⟩

theorem rec_matches_card_le_success (π : (Phases (Block E m) d)) (v : (Vertices (Block E m) d)) (a : RecFrozen A π v)
    (r : RecFresh A π v) (n : (BinName ((3^(d-1))))) :
    ((sampleGraph A hc hroom hd G hclique
      (recMerge A π v a r)).matchingPoints π n v).card≤
      ((Finset.univ : Finset (RecOtherBlock v)).filter
        (fun k => r k∈recBlockSuccess A hc hroom hd G hclique π v a n k)).card := by
  classical
  let D := sampleGraph A hc hroom hd G hclique (recMerge A π v a r)
  let S := D.matchingPoints π n v
  have hmatch (x : S) : x.val∈D.bin π n ∧ D.block x.val≠D.block v ∧
      D.sharesOtherPhase π v x.val := by
    simpa only [S,PhaseData.matchingPoints,Finset.mem_filter] using x.property
  let f : S ↪ RecOtherBlock v :=
    ⟨fun x => ⟨x.val.1, (hmatch x).2.1⟩, by
      intro x y he
      apply Subtype.ext
      exact D.binAtMostOnePerBlock π n _ _
        (hmatch x).1 (hmatch y).1
        (congrArg Subtype.val he)⟩
  have hs : (Finset.univ : Finset S).map f ⊆ (Finset.univ : Finset (RecOtherBlock v)).filter
      (fun k => r k∈recBlockSuccess A hc hroom hd G hclique π v a n k) := by
    intro k hk
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hk
    obtain ⟨hx,hgood⟩ := rec_match_mem_success A hc hroom hd G hclique π v a r n x.val x.property
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hgood⟩
  have hcard := Finset.card_le_card hs
  rwa [Finset.card_map,Finset.card_univ,Fintype.card_coe] at hcard

theorem rec_fresh_bad_count (π : (Phases (Block E m) d)) (v : (Vertices (Block E m) d)) (a : RecFrozen A π v) (n : (BinName ((3^(d-1))))) :
    (atLeast (recBlockSuccess A hc hroom hd G hclique π v a n) 32).card*(2*((3^(d-1))))^32 ≤
      Fintype.card (RecFresh A π v)*(Fintype.card (Block E m)*Fintype.card (Phases (Block E m) d))^32 := by
  classical
  have hk : Fintype.card (RecOtherBlock v)≤Fintype.card (Block E m) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hρ : Fintype.card (RecOtherPhase π)≤Fintype.card (Phases (Block E m) d) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  let blockF : Fintype (RecOtherBlock v) := inferInstance
  let blockDE : DecidableEq (RecOtherBlock v) := inferInstance
  let phaseF : Fintype (RecOtherPhase π) := recognitionActualOtherPhaseFintype π
  let phaseDE : DecidableEq (RecOtherPhase π) := inferInstance
  let ordinaryF : ∀ k : RecOtherBlock v, ∀ ρ : RecOtherPhase π,
      Fintype (ordinarySet A ρ.val k.val) := fun _ _ => Finset.fintypeCoeSort _
  obtain ⟨qF,rF,hb⟩ := @recognitionActualFreshCount (RecOtherBlock v) (RecOtherPhase π)
    blockF blockDE phaseF phaseDE (fun k ρ => ordinarySet A ρ.val k.val) ordinaryF
    (recPosition A hc hroom hd G hclique π v a n)
    (recTarget A hc hroom hd G hclique π v a)
    (2*((3^(d-1)))) (Fintype.card (Block E m)) (Fintype.card (Phases (Block E m) d))
    (fun k ρ => rec_ordinary_card_lower A hd ρ.val k.val)
    (fun k ρ => rec_target_card A hc hroom hd G hclique π v a k ρ) hk hρ
  exact @recognitionActualTransportCount (RecOtherBlock v) blockF blockDE
    (fun k => ∀ ρ : RecOtherPhase π, Equiv.Perm (ordinarySet A ρ.val k.val))
    (fun k => recognitionActualPhaseFamilyFintype A π v k) qF
    (recognitionActualFreshFintype A π v) rF
    (recBlockSuccess A hc hroom hd G hclique π v a n) 32
    ((2*((3^(d-1))))^32) ((Fintype.card (Block E m)*Fintype.card (Phases (Block E m) d))^32) hb

def recFixedBad (π : (Phases (Block E m) d)) (n : (BinName ((3^(d-1))))) (v : (Vertices (Block E m) d)) : Finset (PhaseSamples A) := by
  classical
  exact Finset.univ.filter (fun ω=>32≤((sampleGraph A hc hroom hd G hclique ω).matchingPoints π n v).card)

theorem rec_fixed_bad_count (π : (Phases (Block E m) d)) (n : (BinName ((3^(d-1))))) (v : (Vertices (Block E m) d)) :
    (recFixedBad A hc hroom hd G hclique π n v).card*(2*((3^(d-1))))^32 ≤
      Fintype.card (PhaseSamples A)*(Fintype.card (Block E m)*Fintype.card (Phases (Block E m) d))^32 := by
  classical
  let next : RecFrozen A π v → Finset (RecFresh A π v) :=
    fun a => atLeast (recBlockSuccess A hc hroom hd G hclique π v a n) 32
  refine recognitionActualHistoryCount (recognitionSplit A π v)
    (fun _ _ => Equiv.refl _) (recFixedBad A hc hroom hd G hclique π n v)
    next ((2*((3^(d-1))))^32) ((Fintype.card (Block E m)*Fintype.card (Phases (Block E m) d))^32) ?_ ?_
  · intro ω hω
    let z := recognitionSplit A π v ω
    change z.2 ∈ next z.1
    have hz : recMerge A π v z.1 z.2=ω := (recognitionSplit A π v).left_inv ω
    have hb : 32≤((sampleGraph A hc hroom hd G hclique ω).matchingPoints π n v).card := by
      simpa only [recFixedBad,Finset.mem_filter,Finset.mem_univ,true_and] using hω
    have hcount := rec_matches_card_le_success A hc hroom hd G hclique π v z.1 z.2 n
    have hcount' : 32≤((Finset.univ : Finset (RecOtherBlock v)).filter
      (fun k => z.2 k∈recBlockSuccess A hc hroom hd G hclique π v z.1 n k)).card := by
      apply le_trans hb
      simpa only [hz] using hcount
    change z.2 ∈ atLeast (recBlockSuccess A hc hroom hd G hclique π v z.1 n) 32
    exact (recognitionActualMemAtLeast _ 32 z.2 inferInstance).mpr hcount'
  · intro a
    exact rec_fresh_bad_count A hc hroom hd G hclique π v a n

theorem actual_bad_recognition_count :
    (badSets hc hroom A hd G hclique 1).card*(2*((3^(d-1))))^32 ≤
      Fintype.card (PhaseSamples A)*(Fintype.card (Vertices (Block E m) d)*Fintype.card (BinName ((3^(d-1))))*Fintype.card (Phases (Block E m) d)*
        (Fintype.card (Block E m)*Fintype.card (Phases (Block E m) d))^32) := by
  classical
  let I : Finset ((Phases (Block E m) d)×(BinName ((3^(d-1))))×(Vertices (Block E m) d)) := Finset.univ
  let events : (Phases (Block E m) d)×(BinName ((3^(d-1))))×(Vertices (Block E m) d)→Finset (PhaseSamples A) :=
    fun z=>recFixedBad A hc hroom hd G hclique z.1 z.2.1 z.2.2
  have hs : badSets hc hroom A hd G hclique 1⊆I.biUnion events := by
    intro ω hω
    have hb : (sampleGraph A hc hroom hd G hclique ω).BadRecognition32 := by
      change ω∈Finset.univ.filter (badEvent hc hroom A hd G hclique 1) at hω
      simpa [badEvent] using (Finset.mem_filter.mp hω).2
    obtain ⟨π,n,v,hv⟩ := hb
    exact Finset.mem_biUnion.mpr ⟨(π,n,v),Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩⟩
  have hU := union_ratio I events ((2*((3^(d-1))))^32) ((Fintype.card (Block E m)*Fintype.card (Phases (Block E m) d))^32)
    (fun z _=>rec_fixed_bad_count A hc hroom hd G hclique z.1 z.2.1 z.2.2)
  calc
    _ ≤ (I.biUnion events).card*(2*((3^(d-1))))^32 := Nat.mul_le_mul_right _ (Finset.card_le_card hs)
    _ ≤ _ := hU
    _ = _ := by simp only [I,Finset.card_univ,Fintype.card_prod]; ac_rfl

theorem actual_bad_recognition_small
    (hnum : 16*Fintype.card (Vertices (Block E m) d)*Fintype.card (BinName ((3^(d-1))))*Fintype.card (Phases (Block E m) d)*
      (Fintype.card (Block E m)*Fintype.card (Phases (Block E m) d))^32≤(2*((3^(d-1))))^32) :
    16*(badSets hc hroom A hd G hclique 1).card≤Fintype.card (PhaseSamples A) := by
  have hp : 0<((3^(d-1))) := Nat.pow_pos (by decide)
  apply Nat.le_of_mul_le_mul_right (c:=(2*((3^(d-1))))^32) _ (Nat.pow_pos (by omega))
  calc
    _ = 16*((badSets hc hroom A hd G hclique 1).card*(2*((3^(d-1))))^32) := by rw [Nat.mul_assoc]
    _ ≤ 16*(Fintype.card (PhaseSamples A)*(Fintype.card (Vertices (Block E m) d)*Fintype.card (BinName ((3^(d-1))))*Fintype.card (Phases (Block E m) d)*
        (Fintype.card (Block E m)*Fintype.card (Phases (Block E m) d))^32)) :=
      Nat.mul_le_mul_left _ (actual_bad_recognition_count A hc hroom hd G hclique)
    _ = Fintype.card (PhaseSamples A)*(16*Fintype.card (Vertices (Block E m) d)*Fintype.card (BinName ((3^(d-1))))*Fintype.card (Phases (Block E m) d)*
        (Fintype.card (Block E m)*Fintype.card (Phases (Block E m) d))^32) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ hnum

end
end DoubleCritical.SpecialForms
end

-- DoubleCritical.RecognitionActualNumeric
section
namespace DoubleCritical.SpecialForms

open IncidencePlane DoubleCritical.ExplicitGrowth DoubleCritical.ExplicitConstants

universe u
variable {E : Type u} [Fintype E]
variable {m d : ℕ}

theorem recognition_actual_card_identities (hd : 1 ≤ d) :
    Fintype.card (Vertices (Block E m) d) =
      Fintype.card (Block E m) * (3 * 3^(d-1)) ∧
    Fintype.card (BinName (3^(d-1))) = 9 * 3^(d-1) ∧
    Fintype.card (Phases (Block E m) d) =
      (6*d+3) * Fintype.card (Block E m) := by
  refine ⟨?_,?_,?_⟩
  · change Fintype.card (Block E m × TernaryWord d) = _
    rw [Fintype.card_prod,ternary_word_card hd]
  · change Fintype.card (Fin 9 × Fin (3^(d-1))) = _
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  · change Fintype.card (Block E m × TernaryLevel d) = _
    rw [Fintype.card_prod,phase_count_per_root,Nat.mul_comm]

variable [Field E] [DecidableEq E]
variable {q half h : ℕ}
variable {b₀ : Block E m} {M : Finset (TernaryWord d)}
variable {C : Finset (Finset (TernaryWord d))}
variable (A : SpecialSetCertificate b₀ M C h)
variable (hc : Fintype.card E=2*half) (hroom : (6*d+3)*3*q≤half)
variable (hd : 1≤d)
variable (G : SimpleGraph (TernaryWord d))
variable (hclique : ∀ S∈C,∀ x∈S,∀ y∈S,x≠y → G.Adj x y)

theorem actual_bad_recognition_general (cert : GeneralNumericCertificate d h)
    (hD : Fintype.card E = DGeneral d) (hm : m = MGeneral d) :
    16*(badSets hc hroom A hd G hclique 1).card≤Fintype.card (PhaseSamples A) := by
  have hK : Fintype.card (Block E m) = mGeneral d := by
    rw [block_card (E:=E) m,hD,hm]
    unfold mGeneral
    ac_rfl
  obtain ⟨hV0,hB0,hP0⟩ := recognition_actual_card_identities (E:=E) (m:=m) hd
  have hV : Fintype.card (Vertices (Block E m) d) = nGeneral d := by
    rw [hV0,hK]
    unfold nGeneral pGeneral
    ac_rfl
  have hB : Fintype.card (BinName (3^(d-1))) = sGeneral d := hB0
  have hP : Fintype.card (Phases (Block E m) d) = PGeneral d :=
    hP0.trans (congrArg (fun k : ℕ => (6*d+3)*k) hK)
  apply actual_bad_recognition_small A hc hroom hd G hclique
  rw [hV,hB,hP,hK]
  exact cert.recognitionBound.le

theorem actual_bad_recognition_small96
    (hD : Fintype.card E = D96) (hm : m = M96) (hd96 : d = 96) :
    16*(badSets hc hroom A hd G hclique 1).card≤Fintype.card (PhaseSamples A) := by
  have hK : Fintype.card (Block E m) = m96 := by
    rw [block_card (E:=E) m,hD,hm]
    unfold m96
    ac_rfl
  have hp : 3^(d-1) = p96 := congrArg (fun j : ℕ => 3^(j-1)) hd96
  have hf : 6*d+3 = f96 := congrArg (fun j : ℕ => 6*j+3) hd96
  obtain ⟨hV0,hB0,hP0⟩ := recognition_actual_card_identities (E:=E) (m:=m) hd
  have hV : Fintype.card (Vertices (Block E m) d) = n96 := by
    rw [hV0,hK,hp]
    unfold n96
    ac_rfl
  have hB : Fintype.card (BinName (3^(d-1))) = s96 :=
    hB0.trans (congrArg (fun p : ℕ => 9*p) hp)
  have hP : Fintype.card (Phases (Block E m) d) = P96 :=
    hP0.trans (congrArg₂ (fun f k : ℕ => f*k) hf hK)
  apply actual_bad_recognition_small A hc hroom hd G hclique
  rw [hV,hB,hP,hK,hp]
  exact appendixA_bound10_num.le

end DoubleCritical.SpecialForms
end

-- DoubleCritical.DiffuseHistory
section
namespace DoubleCritical.FiniteExposure

def historyTupleEquiv (Ω : ℕ → Type*) : (n : ℕ) →
    History Ω n ≃ (∀ i : Fin n, Ω i.val)
  | 0 =>
    { toFun := fun _ i => Fin.elim0 i
      invFun := fun _ => PUnit.unit
      left_inv := fun x => @Subsingleton.elim PUnit inferInstance PUnit.unit x
      right_inv := fun _ => funext (fun i => Fin.elim0 i) }
  | n+1 =>
    ((Equiv.prodCongr (historyTupleEquiv Ω n) (Equiv.refl (Ω n))).trans
      (Equiv.prodComm _ _)).trans (Fin.snocEquiv (fun i : Fin (n+1) => Ω i.val))

noncomputable def splitSelectedPi {B : Type*} {n : ℕ}
    (e : Fin n ↪ B) (A : B → Type*) :
    (∀ b, A b) ≃ ( (∀ i : Fin n, A (e i)) ×
      (∀ b : {b // b ∉ Set.range e}, A b.val)) := by
  classical
  let er : Fin n ≃ Set.range e := Equiv.ofInjective e e.injective
  exact (Equiv.piEquivPiSubtypeProd (fun b => b ∈ Set.range e) A).trans
    (Equiv.prodCongr (Equiv.piCongrLeft (fun b : Set.range e => A b.val) er).symm
      (Equiv.refl _))

theorem product_event_ratio {Ω U V : Type*} [Fintype Ω]
    [Fintype U] [Fintype V] (e : Ω ≃ U × V)
    (F : Finset Ω) (T : Finset U) (d u : ℕ)
    (h : ∀ x ∈ F, (e x).1 ∈ T)
    (hT : T.card*d ≤ Fintype.card U*u) :
    F.card*d ≤ Fintype.card Ω*u := by
  classical
  have hsub : F.map e.toEmbedding ⊆ T ×ˢ (Finset.univ : Finset V) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hz
    exact Finset.mem_product.mpr ⟨h x hx,Finset.mem_univ _⟩
  calc
    _ = (F.map e.toEmbedding).card*d := by rw [Finset.card_map]
    _ ≤ (T ×ˢ (Finset.univ : Finset V)).card*d :=
      Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ = (T.card*d)*Fintype.card V := by
      rw [Finset.card_product,Finset.card_univ]
      ac_rfl
    _ ≤ (Fintype.card U*u)*Fintype.card V := Nat.mul_le_mul_right _ hT
    _ = _ := by rw [Fintype.card_congr e,Fintype.card_prod]; ac_rfl

theorem weaken_power_ratio (a N d u k l : ℕ)
    (hd : 0<d) (hud : u≤d) (hkl : k≤l)
    (h : a*d^l ≤ N*u^l) : a*d^k ≤ N*u^k := by
  have hl : l=k+(l-k) := by omega
  rw [hl,pow_add,pow_add] at h
  have hm : (a*d^k)*d^(l-k) ≤ (N*u^k)*d^(l-k) := by
    calc
      _ = a*(d^k*d^(l-k)) := by ac_rfl
      _ ≤ N*(u^k*u^(l-k)) := h
      _ = (N*u^k)*u^(l-k) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hud _)
  exact Nat.le_of_mul_le_mul_right hm (Nat.pow_pos hd)

end DoubleCritical.FiniteExposure

namespace DoubleCritical.PhaseData
open DoubleCritical.FiniteExposure

variable {V P B K : Type*}
variable [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
variable [Fintype B] [DecidableEq B]
variable (D : PhaseData V P B K)

omit [Fintype V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] in

theorem diffuse_ordered (h : D.BadDiffuse200) :
    ∃ S : Finset V, ∃ e : Fin 200 ↪ V,
      S.card=200 ∧ (∀ i,e i ∈ S) ∧ Function.Injective (fun i => D.block (e i)) ∧
      Disjoint S D.marks ∧ D.Stable S ∧
      ∀ π b,(S ∩ D.bin π b).card≤31 := by
  classical
  obtain ⟨S,hcard,hmark,hstable,hcap⟩ := h
  let g : S ≃ Fin 200 := Fintype.equivFinOfCardEq (by simpa using hcard)
  let e : Fin 200 ↪ V := g.symm.toEmbedding.trans
    ⟨Subtype.val,Subtype.val_injective⟩
  have he : ∀ i,e i∈S := fun i => (g.symm i).property
  refine ⟨S,e,hcard,he,?_,hmark,hstable,hcap⟩
  intro i j hij
  by_contra hne
  have hn : e i≠e j := fun h => hne (e.injective h)
  have hnm : e i∉D.marks := fun h => Finset.disjoint_left.mp hmark (he i) h
  exact D.stable_pair_different_blocks S hstable (he i) (he j) hnm hn hij

def orderedPredecessors (e : Fin 200 ↪ V) (i : Fin 200) : Finset V :=
  (Finset.univ : Finset (Fin i.val)).map
    (⟨fun j : Fin i.val => e ⟨j.val,lt_trans j.isLt i.isLt⟩,
      fun _ _ h => Fin.ext (congrArg (fun x : Fin 200 => x.val) (e.injective h))⟩ : Fin i.val ↪ V)

omit [Fintype V] [DecidableEq V] in
theorem orderedPredecessors_card (e : Fin 200 ↪ V) (i : Fin 200) :
    (orderedPredecessors e i).card=i.val := by
  rw [orderedPredecessors,Finset.card_map,Finset.card_univ,Fintype.card_fin]

noncomputable def priorPhaseMatches (prev : Finset V) (u : V) (π : P) : Finset V := by
  classical
  exact prev.filter (fun x => ∃ b, u∈D.bin π b ∧ x∈D.bin π b)

noncomputable def matchedPriorPhases (prev : Finset V) (u : V) : Finset P := by
  classical
  exact Finset.univ.filter (fun π => (D.priorPhaseMatches prev u π).Nonempty)

omit [Fintype V] in

theorem diffuse_required_phases (S : Finset V) (e : Fin 200 ↪ V)
    (he : ∀ i,e i∈S) (hmark : Disjoint S D.marks) (hstable : D.Stable S)
    (hcap : ∀ π b,(S∩D.bin π b).card≤31) (i : Fin 200) :
    requiredPhaseCount i.val ≤
      (D.matchedPriorPhases (orderedPredecessors e i) (e i)).card := by
  classical
  let prev := orderedPredecessors e i
  let phases := D.matchedPriorPhases prev (e i)
  let hitSets := D.priorPhaseMatches prev (e i)
  have hprev : ∀ x∈prev, x∈S ∧ x≠e i := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hx
    refine ⟨he _,?_⟩
    intro eq
    have ev := congrArg Fin.val (e.injective eq)
    exact (ne_of_lt j.isLt) ev
  have hall : prev ⊆ phases.biUnion hitSets := by
    intro x hx
    have hnm : x∉D.marks := fun h => Finset.disjoint_left.mp hmark (hprev x hx).1 h
    obtain ⟨π,b,hu,hxb⟩ := D.stable_pair_shares_bin S hstable
      (hprev x hx).1 (he i) hnm (hprev x hx).2
    have hm : x∈hitSets π := Finset.mem_filter.mpr ⟨hx,b,hu,hxb⟩
    exact Finset.mem_biUnion.mpr
      ⟨π,Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨x,hm⟩⟩,hm⟩
  have hc : ∀ π∈phases,(hitSets π).card≤31 := by
    intro π hp
    obtain ⟨x,hx⟩ := (Finset.mem_filter.mp hp).2
    obtain ⟨b,hu,_⟩ := (Finset.mem_filter.mp hx).2
    have hsub : hitSets π ⊆ S∩D.bin π b := by
      intro y hy
      obtain ⟨c,huc,hyc⟩ := (Finset.mem_filter.mp hy).2
      have hcb : c=b := by
        by_contra hn
        exact Finset.disjoint_left.mp (D.binsDisjoint π c b hn) huc hu
      exact Finset.mem_inter.mpr ⟨(hprev y (Finset.mem_filter.mp hy).1).1,hcb ▸ hyc⟩
    exact (Finset.card_le_card hsub).trans (hcap π b)
  have hh := matched_phase_lower_bound prev phases hitSets hall hc
  change requiredPhaseCount i.val ≤ phases.card
  rw [show prev.card=i.val from orderedPredecessors_card e i] at hh
  unfold requiredPhaseCount
  omega

end DoubleCritical.PhaseData
end

-- DoubleCritical.DiffuseLocalName
section
namespace DoubleCritical.SpecialForms

open IncidencePlane DoubleCritical.FiniteExposure

universe u
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]
variable {m d q half h : ℕ}
variable {b₀ : Block E m} {M : Finset (TernaryWord d)}
variable {C : Finset (Finset (TernaryWord d))}
variable (A : SpecialSetCertificate b₀ M C h)
variable (hc : Fintype.card E=2*half) (hroom : (6*d+3)*3*q≤half)
variable (hd : 1≤d)

noncomputable def diffuseNameAt (σ : GroupSamples E m d)
    (π : Phases (Block E m) d) (v : Vertices (Block E m) d)
    (θ : Equiv.Perm (ordinarySet A π v.1)) : Option (BinName (3^(d-1))) := by
  classical
  exact if hv : v.2∈ordinarySet A π v.1 then
    some ((baseBijections A hc hroom hd σ π v.1)
      (θ ⟨v.2,hv⟩)).val else none

variable (G : SimpleGraph (TernaryWord d))
variable (hclique : ∀ S∈C,∀ x∈S,∀ y∈S,x≠y → G.Adj x y)

theorem diffuseNameAt_bin (ω : PhaseSamples A)
    (π : Phases (Block E m) d) (v : Vertices (Block E m) d)
    (n : BinName (3^(d-1))) :
    diffuseNameAt A hc hroom hd ω.1 π v (ω.2.1 π v.1)=some n ↔
      v∈(sampleGraph A hc hroom hd G hclique ω).bin π n := by
  classical
  change _ ↔ v∈packedBin A (permutedPalettes hc hroom ω.1)
    (chosenBijections A hc hroom hd ω) π n
  rw [mem_packedBin]
  by_cases hv : v.2∈ordinarySet A π v.1
  · constructor
    · intro he
      unfold diffuseNameAt at he
      rw [dite_eq_left hv] at he
      exact ⟨⟨v.2,hv⟩,rfl,Option.some.inj he⟩
    · rintro ⟨x,hx,he⟩
      have e : x=⟨v.2,hv⟩ := Subtype.ext hx
      subst x
      unfold diffuseNameAt
      rw [dite_eq_left hv]
      exact congrArg some he
  · constructor
    · intro he
      unfold diffuseNameAt at he
      rw [dite_eq_right hv] at he
      cases he
    · rintro ⟨x,hx,_⟩
      exact (hv (hx ▸ x.property)).elim

noncomputable def diffuseNamePreimage (σ : GroupSamples E m d)
    (π : Phases (Block E m) d) (b : Block E m)
    (U : Finset (BinName (3^(d-1)))) : Finset (ordinarySet A π b) := by
  classical
  exact Finset.univ.filter (fun y => (baseBijections A hc hroom hd σ π b y).val∈U)

theorem diffuseNamePreimage_card_le (σ : GroupSamples E m d)
    (π : Phases (Block E m) d) (b : Block E m)
    (U : Finset (BinName (3^(d-1)))) :
    (diffuseNamePreimage A hc hroom hd σ π b U).card≤U.card := by
  classical
  let f : (diffuseNamePreimage A hc hroom hd σ π b U) → U :=
    fun y => ⟨(baseBijections A hc hroom hd σ π b y.val).val,
      (Finset.mem_filter.mp y.property).2⟩
  apply Finset.card_le_card_of_injective (f:=f)
  intro x y he
  apply Subtype.ext
  apply (baseBijections A hc hroom hd σ π b).injective
  apply Subtype.ext
  have hv := congrArg (fun z : U => z.val) he
  exact hv

noncomputable def diffuseLocalMatch (σ : GroupSamples E m d)
    (π : Phases (Block E m) d) (v : Vertices (Block E m) d)
    (U : Finset (BinName (3^(d-1)))) :
    Finset (Equiv.Perm (ordinarySet A π v.1)) := by
  classical
  exact Finset.univ.filter (fun θ => ∃ n∈U,
    diffuseNameAt A hc hroom hd σ π v θ=some n)

theorem diffuseLocalMatch_eq_permLanding_of_mem (σ : GroupSamples E m d)
    (π : Phases (Block E m) d) (v : Vertices (Block E m) d)
    (U : Finset (BinName (3^(d-1)))) (hv : v.2∈ordinarySet A π v.1)
    (f : Fin 1 ↪ ordinarySet A π v.1)
    (hf : ∀ j : Fin 1, f j = ⟨v.2,hv⟩) :
    diffuseLocalMatch A hc hroom hd σ π v U =
      permLanding f (diffuseNamePreimage A hc hroom hd σ π v.1 U) := by
  classical
  have hName : ∀ θ : Equiv.Perm (ordinarySet A π v.1),
      diffuseNameAt A hc hroom hd σ π v θ =
        some ((baseBijections A hc hroom hd σ π v.1 (θ ⟨v.2,hv⟩)).val) := by
    intro θ
    unfold diffuseNameAt
    rw [dite_eq_left hv]
  have hMem : ∀ y : ordinarySet A π v.1,
      y ∈ diffuseNamePreimage A hc hroom hd σ π v.1 U ↔
        (baseBijections A hc hroom hd σ π v.1 y).val ∈ U := by
    intro y
    simp only [diffuseNamePreimage, Finset.mem_filter, Finset.mem_univ, true_and]
  apply Finset.ext
  intro θ
  simp only [diffuseLocalMatch, permLanding, Finset.mem_filter, Finset.mem_univ,
    true_and, hName, Option.some.injEq, hf, hMem]
  constructor
  · rintro ⟨n, hn, he⟩ _
    exact he.symm ▸ hn
  · intro hθ
    exact ⟨_, hθ 0, rfl⟩

theorem diffuseLocalMatch_eq_empty_of_notMem (σ : GroupSamples E m d)
    (π : Phases (Block E m) d) (v : Vertices (Block E m) d)
    (U : Finset (BinName (3^(d-1)))) (hv : v.2∉ordinarySet A π v.1) :
    diffuseLocalMatch A hc hroom hd σ π v U=∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro θ ht
  simp only [diffuseLocalMatch, Finset.mem_filter, Finset.mem_univ, true_and] at ht
  obtain ⟨n, _, hn⟩ := ht
  unfold diffuseNameAt at hn
  rw [dite_eq_right hv] at hn
  cases hn

theorem diffuseLocalMatch_transport {X : Type*} [Fintype X]
    (pinst : Fintype (Equiv.Perm X)) (s : Finset (Equiv.Perm X))
    (f : Fin 1 ↪ X) (T : Finset X) (a i : ℕ)
    (he : s = permLanding f T) (hdom : a ≤ Fintype.card X) (hT : T.card ≤ i) :
    s.card*a ≤ @Fintype.card (Equiv.Perm X) pinst*i := by
  let qinst : Fintype (Equiv.Perm X) := @Equiv.instFintype X X
    (fun x y => Classical.propDecidable (x = y))
    (fun x y => Classical.propDecidable (x = y))
    (inferInstance : Fintype X) (inferInstance : Fintype X)
  have hcard := @Fintype.card_congr (Equiv.Perm X) (Equiv.Perm X)
    qinst pinst (Equiv.refl _)
  have hb := raw_one_position_bound f T a i hdom hT
  change (permLanding f T).card*a ≤ @Fintype.card (Equiv.Perm X) qinst*i at hb
  rw [← he, hcard] at hb
  exact hb

theorem diffuseLocalMatch_ratio (σ : GroupSamples E m d)
    (π : Phases (Block E m) d) (v : Vertices (Block E m) d)
    (U : Finset (BinName (3^(d-1)))) (i : ℕ) (hU : U.card ≤ i) :
    (diffuseLocalMatch A hc hroom hd σ π v U).card*(2*3^(d-1)) ≤
      Fintype.card (Equiv.Perm (ordinarySet A π v.1))*i := by
  let pinst : Fintype (Equiv.Perm (ordinarySet A π v.1)) := inferInstance
  classical
  by_cases hv : v.2∈ordinarySet A π v.1
  · let x : ordinarySet A π v.1 := ⟨v.2,hv⟩
    let f : Fin 1 ↪ ordinarySet A π v.1 :=
      ⟨fun _=>x,fun j k _=>Subsingleton.elim j k⟩
    have hf : ∀ j : Fin 1, f j = ⟨v.2,hv⟩ := fun _ => rfl
    have hT := (diffuseNamePreimage_card_le A hc hroom hd σ π v.1 U).trans hU
    have hdom : 2*3^(d-1) ≤ Fintype.card (ordinarySet A π v.1) := by
      rw [Fintype.card_coe,ordinary_card A hd]
      split <;> omega
    have he := diffuseLocalMatch_eq_permLanding_of_mem A hc hroom hd σ π v U hv f hf
    exact diffuseLocalMatch_transport pinst (diffuseLocalMatch A hc hroom hd σ π v U)
      f (diffuseNamePreimage A hc hroom hd σ π v.1 U) (2*3^(d-1)) i he hdom hT
  · rw [diffuseLocalMatch_eq_empty_of_notMem A hc hroom hd σ π v U hv,
      Finset.card_empty, Nat.zero_mul]
    exact Nat.zero_le _

end DoubleCritical.SpecialForms
end

-- DoubleCritical.DiffuseActual
section
namespace DoubleCritical.SpecialForms

open IncidencePlane DoubleCritical.FiniteExposure
open scoped BigOperators Classical

universe u
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]
variable {m d q half h : ℕ}
variable {b₀ : Block E m} {M : Finset (TernaryWord d)}
variable {C : Finset (Finset (TernaryWord d))}
variable (A : SpecialSetCertificate b₀ M C h)
variable (hc : Fintype.card E=2*half) (hroom : (6*d+3)*3*q≤half)
variable (hd : 1≤d)

abbrev DV := Vertices (Block E m) d
abbrev DP := Phases (Block E m) d

abbrev DiffuseBlockSample (b : Block E m) :=
  ∀ π : (DP (E:=E) (m:=m) (d:=d)), Equiv.Perm (ordinarySet A π b)

omit [Field E] in

noncomputable abbrev diffuseBlockFintype (b : Block E m) :
    Fintype (DiffuseBlockSample A b) := by
  classical
  exact @Pi.instFintype (DP (E:=E) (m:=m) (d:=d))
        (fun π => Equiv.Perm (ordinarySet A π b))
        inferInstance inferInstance
        (fun π => @Equiv.instFintype (ordinarySet A π b) (ordinarySet A π b)
          inferInstance inferInstance (Finset.fintypeCoeSort _) (Finset.fintypeCoeSort _))

variable (e : Fin 200 ↪ (DV (E:=E) (m:=m) (d:=d)))

noncomputable def diffuseΩ (n : ℕ) : Type u := by
  classical
  exact if hn : n<200 then DiffuseBlockSample A (e ⟨n,hn⟩).1 else PUnit

noncomputable instance diffuseΩ_fintype (n : ℕ) :
    Fintype (diffuseΩ A e n) := by
  classical
  unfold diffuseΩ
  split
  · exact diffuseBlockFintype A _
  · infer_instance

noncomputable def diffuseΩEquiv (i : Fin 200) :
    diffuseΩ A e i.val ≃ DiffuseBlockSample A (e i).1 := by
  classical
  apply Equiv.cast
  unfold diffuseΩ
  rw [dite_eq_left i.isLt]

noncomputable def diffusePriorNames (σ : GroupSamples E m d)
    (n : ℕ) (hn : n≤200) (hist : History (diffuseΩ A e) n)
    (π : (DP (E:=E) (m:=m) (d:=d))) : Finset (BinName (3^(d-1))) := by
  classical
  let t := historyTupleEquiv (diffuseΩ A e) n hist
  exact (Finset.univ : Finset (Fin n)).biUnion (fun j =>
    let i : Fin 200 := ⟨j.val,lt_of_lt_of_le j.isLt hn⟩
    (diffuseNameAt A hc hroom hd σ π (e i)
      (diffuseΩEquiv A e i (t j) π)).toFinset)

theorem diffusePriorNames_card_le (σ : GroupSamples E m d)
    (n : ℕ) (hn : n≤200) (hist : History (diffuseΩ A e) n)
    (π : (DP (E:=E) (m:=m) (d:=d))) : (diffusePriorNames A hc hroom hd e σ n hn hist π).card≤n := by
  classical
  unfold diffusePriorNames
  calc
    _ ≤ ∑ j : Fin n, (let i : Fin 200 := ⟨j.val,lt_of_lt_of_le j.isLt hn⟩
        (diffuseNameAt A hc hroom hd σ π (e i)
          (diffuseΩEquiv A e i (historyTupleEquiv (diffuseΩ A e) n hist j) π)).toFinset).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _j : Fin n, 1 := by
      apply Finset.sum_le_sum
      intro j _
      dsimp only
      rw [Option.card_toFinset]
      cases diffuseNameAt A hc hroom hd σ π
        (e ⟨j.val,lt_of_lt_of_le j.isLt hn⟩)
        (diffuseΩEquiv A e ⟨j.val,lt_of_lt_of_le j.isLt hn⟩
          (historyTupleEquiv (diffuseΩ A e) n hist j) π) <;> simp
    _ = n := by simp

noncomputable def diffuseTest (σ : GroupSamples E m d)
    (n : ℕ) (hist : History (diffuseΩ A e) n) :
    Finset (diffuseΩ A e n) := by
  classical
  by_cases hn : n<200
  · let i : Fin 200 := ⟨n,hn⟩
    exact (atLeast
      (fun π => diffuseLocalMatch A hc hroom hd σ π (e i)
        (diffusePriorNames A hc hroom hd e σ n (le_of_lt hn) hist π))
      (requiredPhaseCount n)).map (diffuseΩEquiv A e i).symm.toEmbedding
  · exact ∅

theorem diffuseTest_ratio (σ : GroupSamples E m d)
    (n : ℕ) (hist : History (diffuseΩ A e) n) :
    (diffuseTest A hc hroom hd e σ n hist).card *
      (2*3^(d-1))^(requiredPhaseCount n) ≤
        Fintype.card (diffuseΩ A e n) *
          (200*Fintype.card (DP (E:=E) (m:=m) (d:=d)))^(requiredPhaseCount n) := by
  classical
  unfold diffuseTest
  split_ifs with hn
  · let i : Fin 200 := ⟨n,hn⟩
    let T (π : (DP (E:=E) (m:=m) (d:=d))) := diffuseLocalMatch A hc hroom hd σ π (e i)
      (diffusePriorNames A hc hroom hd e σ n (le_of_lt hn) hist π)
    have hT (π : (DP (E:=E) (m:=m) (d:=d))) := diffuseLocalMatch_ratio A hc hroom hd σ π (e i)
      (diffusePriorNames A hc hroom hd e σ n (le_of_lt hn) hist π)
      200 ((diffusePriorNames_card_le A hc hroom hd e σ n (le_of_lt hn) hist π).trans (le_of_lt hn))
    have h := atLeast_ratio T (requiredPhaseCount n) (2*3^(d-1)) 200 hT
    let _ : Fintype (DiffuseBlockSample A (e i).1) := diffuseBlockFintype A (e i).1
    rw [Finset.card_map,Fintype.card_congr (diffuseΩEquiv A e i)]
    have hR : (Fintype.card (DP (E:=E) (m:=m) (d:=d)))^(requiredPhaseCount n) *
        Fintype.card (DiffuseBlockSample A (e i).1) * 200^(requiredPhaseCount n) =
        Fintype.card (DiffuseBlockSample A (e i).1) *
          (200*Fintype.card (DP (E:=E) (m:=m) (d:=d)))^(requiredPhaseCount n) := by
      rw [mul_pow]
      ac_rfl
    exact h.trans_eq hR
  · simp

noncomputable def diffuseActualHistory (θ : LocalSamples A) :
    (n : ℕ) → History (diffuseΩ A e) n
  | 0 => PUnit.unit
  | n+1 =>
    (diffuseActualHistory θ n,by
      classical
      by_cases hn : n<200
      · let i : Fin 200 := ⟨n,hn⟩
        exact (diffuseΩEquiv A e i).symm (fun π => θ π (e i).1)
      · unfold diffuseΩ
        rw [dite_eq_right hn]
        exact PUnit.unit)

omit [Field E] [Fintype E] in
theorem diffuseActualHistory_coordinate (θ : LocalSamples A)
    (n : ℕ) (hn : n≤200) (j : Fin n) :
    let i : Fin 200 := ⟨j.val,lt_of_lt_of_le j.isLt hn⟩
    diffuseΩEquiv A e i
      (historyTupleEquiv (diffuseΩ A e) n
        (diffuseActualHistory A e θ n) j) =
      (fun π => θ π (e i).1) := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    classical
    refine Fin.lastCases ?_ (fun k => ?_) j
    · have hlt : n<200 := by omega
      simp only [diffuseActualHistory,historyTupleEquiv,dite_eq_left hlt]
      change diffuseΩEquiv A e ⟨n,hlt⟩
        (@Fin.snoc n (fun i : Fin (n+1) => diffuseΩ A e i.val)
          (historyTupleEquiv (diffuseΩ A e) n
          (diffuseActualHistory A e θ n))
          ((diffuseΩEquiv A e ⟨n,hlt⟩).symm (fun π => θ π (e ⟨n,hlt⟩).1))
          (Fin.last n)) = _
      rw [Fin.snoc_last,Equiv.apply_symm_apply]
      rfl
    · have hn' : n≤200 := by omega
      have hlt : n<200 := by omega
      simp only [diffuseActualHistory,historyTupleEquiv,dite_eq_left hlt]
      change diffuseΩEquiv A e ⟨k.val,lt_of_lt_of_le k.isLt hn'⟩
        (@Fin.snoc n (fun i : Fin (n+1) => diffuseΩ A e i.val)
          (historyTupleEquiv (diffuseΩ A e) n
          (diffuseActualHistory A e θ n))
          ((diffuseΩEquiv A e ⟨n,hlt⟩).symm (fun π => θ π (e ⟨n,hlt⟩).1))
          k.castSucc) = _
      rw [Fin.snoc_castSucc]
      exact ih hn' k

theorem diffusePriorNames_actual_mem (ω : PhaseSamples A) (n : ℕ) (hn : n≤200)
    (π : (DP (E:=E) (m:=m) (d:=d))) (b : BinName (3^(d-1))) :
    b∈diffusePriorNames A hc hroom hd e ω.1 n hn
      (diffuseActualHistory A e ω.2.1 n) π ↔
      ∃ j : Fin n,
        diffuseNameAt A hc hroom hd ω.1 π
          (e ⟨j.val,lt_of_lt_of_le j.isLt hn⟩)
          (ω.2.1 π (e ⟨j.val,lt_of_lt_of_le j.isLt hn⟩).1)=some b := by
  classical
  unfold diffusePriorNames
  constructor
  · intro hb
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hb
    refine ⟨j,?_⟩
    have he := congrFun (diffuseActualHistory_coordinate A e ω.2.1 n hn j) π
    dsimp only at hj
    rw [he,Option.mem_toFinset] at hj
    cases hname : diffuseNameAt A hc hroom hd ω.1 π
      (e ⟨j.val,lt_of_lt_of_le j.isLt hn⟩)
      (ω.2.1 π (e ⟨j.val,lt_of_lt_of_le j.isLt hn⟩).1) with
    | none => simp [hname] at hj
    | some n =>
      have hn : n=b := by simpa only [hname,Option.mem_some] using hj
      exact congrArg some hn
  · rintro ⟨j,hj⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨j,Finset.mem_univ _,?_⟩
    have he := congrFun (diffuseActualHistory_coordinate A e ω.2.1 n hn j) π
    dsimp only
    rw [he,Option.mem_toFinset,hj]
    exact Option.mem_some_self b

variable (G : SimpleGraph (TernaryWord d))
variable (hclique : ∀ S∈C,∀ x∈S,∀ y∈S,x≠y → G.Adj x y)

noncomputable abbrev diffuseGraph (ω : PhaseSamples A) := sampleGraph A hc hroom hd G hclique ω

theorem diffuseActualHistory_kept (ω : PhaseSamples A) (S : Finset (DV (E:=E) (m:=m) (d:=d)))
    (he : ∀ i,e i∈S) (hmark : Disjoint S (diffuseGraph A hc hroom hd G hclique ω).marks)
    (hstable : (diffuseGraph A hc hroom hd G hclique ω).Stable S)
    (hcap : ∀ π b,(S∩(diffuseGraph A hc hroom hd G hclique ω).bin π b).card≤31)
    (n : ℕ) (hn : n≤200) :
    diffuseActualHistory A e ω.2.1 n ∈
      keptHistories (diffuseΩ A e) (diffuseTest A hc hroom hd e ω.1) n := by
  classical
  induction n with
  | zero => exact Finset.mem_singleton_self _
  | succ n ih =>
    have hlt : n<200 := by omega
    let i : Fin 200 := ⟨n,hlt⟩
    let hist := diffuseActualHistory A e ω.2.1 n
    let θ : DiffuseBlockSample A (e i).1 := fun π => ω.2.1 π (e i).1
    let U (π : (DP (E:=E) (m:=m) (d:=d))) := diffusePriorNames A hc hroom hd e ω.1 n (le_of_lt hlt) hist π
    let D := diffuseGraph A hc hroom hd G hclique ω
    let pre := D.matchedPriorPhases (PhaseData.orderedPredecessors e i) (e i)
    have hpre := D.diffuse_required_phases S e he hmark hstable hcap i
    have hsub : pre ⊆ (Finset.univ : Finset (DP (E:=E) (m:=m) (d:=d))).filter
      (fun π => θ π∈diffuseLocalMatch A hc hroom hd ω.1 π (e i) (U π)) := by
      intro π hp
      simp only [pre,PhaseData.matchedPriorPhases,Finset.mem_filter] at hp
      obtain ⟨x,hx⟩ := hp.2
      simp only [PhaseData.priorPhaseMatches,Finset.mem_filter] at hx
      obtain ⟨b,hib,hxb⟩ := hx.2
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hx.1
      have hjname := (diffuseNameAt_bin A hc hroom hd G hclique ω π _ b).mpr hxb
      have hin : b∈U π := (diffusePriorNames_actual_mem A hc hroom hd e ω n
        (le_of_lt hlt) π b).mpr ⟨j,hjname⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,b,hin,
          (diffuseNameAt_bin A hc hroom hd G hclique ω π _ b).mpr hib⟩⟩
    let _ : Fintype (DiffuseBlockSample A (e i).1) := diffuseBlockFintype A (e i).1
    have htest : θ∈atLeast
      (fun π => diffuseLocalMatch A hc hroom hd ω.1 π (e i) (U π))
      (requiredPhaseCount n) := by
      have hcnt : requiredPhaseCount n ≤ ((Finset.univ : Finset (DP (E:=E) (m:=m) (d:=d))).filter
        (fun π => θ π∈diffuseLocalMatch A hc hroom hd ω.1 π (e i) (U π))).card :=
        hpre.trans (Finset.card_le_card hsub)
      simp only [atLeast,Finset.mem_filter,Finset.mem_univ,true_and]
      apply hcnt.trans_eq
      apply congrArg Finset.card
      ext π
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    have hmem : (diffuseΩEquiv A e i).symm θ ∈
      diffuseTest A hc hroom hd e ω.1 n hist := by
      unfold diffuseTest
      simp only [dite_eq_left hlt]
      exact Finset.mem_map.mpr ⟨θ,htest,rfl⟩
    unfold diffuseActualHistory
    change (hist,_) ∈ extendHistories _ _
    apply Finset.mem_biUnion.mpr
    refine ⟨hist,ih (by omega),?_⟩
    simp only [dite_eq_left hlt]
    exact Finset.mem_image.mpr ⟨_,hmem,rfl⟩

noncomputable def diffuseLocalHistoryEquiv
    (hblock : Function.Injective (fun i => (e i).1)) :
    LocalSamples A ≃ (History (diffuseΩ A e) 200 ×
      (∀ b : {b : Block E m // b∉Set.range (fun i : Fin 200 => (e i).1)},
        DiffuseBlockSample A b.val)) := by
  classical
  let eb : Fin 200 ↪ Block E m := ⟨fun i => (e i).1,hblock⟩
  let swap : LocalSamples A ≃ (∀ b : Block E m,DiffuseBlockSample A b) :=
    {toFun := fun θ b π=>θ π b
     invFun := fun g π b=>g b π
     left_inv := fun θ=>rfl
     right_inv := fun g=>rfl}
  let selected : (∀ i : Fin 200,DiffuseBlockSample A (e i).1) ≃
      History (diffuseΩ A e) 200 :=
    (Equiv.piCongrRight (fun i => (diffuseΩEquiv A e i).symm)).trans
      (historyTupleEquiv (diffuseΩ A e) 200).symm
  exact (swap.trans (splitSelectedPi eb (DiffuseBlockSample A))).trans
    (Equiv.prodCongr selected (Equiv.refl _))

omit [Field E] [Fintype E] in
theorem diffuseLocalHistoryEquiv_fst (hblock : Function.Injective (fun i => (e i).1))
    (θ : LocalSamples A) :
    (diffuseLocalHistoryEquiv A e hblock θ).1=diffuseActualHistory A e θ 200 := by
  classical
  apply (historyTupleEquiv (diffuseΩ A e) 200).injective
  funext i
  apply (diffuseΩEquiv A e i).injective
  rw [diffuseActualHistory_coordinate A e θ 200 (le_refl 200) i]
  simp [diffuseLocalHistoryEquiv, splitSelectedPi,
    Equiv.piCongrRight_apply, Equiv.apply_symm_apply]
  change (Equiv.piCongrLeft
    (fun b : Set.range (fun j : Fin 200 => (e j).1) => DiffuseBlockSample A b.val)
    (Equiv.ofInjective (fun j : Fin 200 => (e j).1) hblock)).symm
      (fun b π => θ π b.val) i = _
  rw [Equiv.piCongrLeft_symm_apply]
  rfl

noncomputable def diffuseLocalHistoryEquivAt
    (hblock : Function.Injective (fun i => (e i).1))
    (N : ℕ) (hN : N=200) :
    LocalSamples A ≃ (History (diffuseΩ A e) N ×
      (∀ b : {b : Block E m // b∉Set.range (fun i : Fin 200 => (e i).1)},
        DiffuseBlockSample A b.val)) :=
  Eq.ndrec (motive := fun k => LocalSamples A ≃ (History (diffuseΩ A e) k ×
      (∀ b : {b : Block E m // b∉Set.range (fun i : Fin 200 => (e i).1)},
        DiffuseBlockSample A b.val)))
    (diffuseLocalHistoryEquiv A e hblock) hN.symm

omit [Field E] [Fintype E] in
theorem diffuseLocalHistoryEquivAt_fst
    (hblock : Function.Injective (fun i => (e i).1))
    (N : ℕ) (hN : N=200) (θ : LocalSamples A) :
    (diffuseLocalHistoryEquivAt A e hblock N hN θ).1 =
      diffuseActualHistory A e θ N := by
  subst N
  change (diffuseLocalHistoryEquiv A e hblock θ).1 =
    diffuseActualHistory A e θ 200
  rw [diffuseLocalHistoryEquiv_fst]

def diffuseFixedTuple (ω : PhaseSamples A) (t : Fin 200 → (DV (E:=E) (m:=m) (d:=d))) : Prop :=
  let D := diffuseGraph A hc hroom hd G hclique ω
  Function.Injective t ∧ ∃ S : Finset (DV (E:=E) (m:=m) (d:=d)),S.card=200 ∧ (∀ i,t i∈S) ∧
    Disjoint S D.marks ∧ D.Stable S ∧ ∀ π b,(S∩D.bin π b).card≤31

theorem diffuseFixedTuple_blocks (ω : PhaseSamples A) (t : Fin 200 → (DV (E:=E) (m:=m) (d:=d)))
    (ht : diffuseFixedTuple A hc hroom hd G hclique ω t) :
    Function.Injective (fun i => (t i).1) := by
  classical
  let D := diffuseGraph A hc hroom hd G hclique ω
  obtain ⟨hinj,S,_,he,hmark,hstable,_⟩ := ht
  intro i j hij
  by_contra hn
  have hnm : t i∉D.marks := fun hx => Finset.disjoint_left.mp hmark (he i) hx
  exact D.stable_pair_different_blocks S hstable (he i) (he j) hnm
    (fun h=>hn (hinj h)) hij

theorem diffuseFixedTuple_kept_history (ω : PhaseSamples A)
    (ht : diffuseFixedTuple A hc hroom hd G hclique ω e)
    (n : ℕ) (hn : n≤200) :
    diffuseActualHistory A e ω.2.1 n ∈
      keptHistories (diffuseΩ A e) (diffuseTest A hc hroom hd e ω.1) n := by
  obtain ⟨_,S,_,he,hm,hs,hcap⟩ := ht
  exact diffuseActualHistory_kept A hc hroom hd e G hclique ω S he hm hs hcap n hn

theorem diffuseFixedLocal_ratio_atPower (N : ℕ) (hN : N=200)
    (power : ℕ) (hpower : power≤640) (σ : GroupSamples E m d)
    (τ : TypeSamples E m) (t : Fin 200 → (DV (E:=E) (m:=m) (d:=d)))
    (hnum : 200*Fintype.card (DP (E:=E) (m:=m) (d:=d))≤2*3^(d-1)) :
    let _ : Fintype (LocalSamples A) :=
      @Pi.instFintype (Phases (Block E m) d)
        (fun π => ∀ b : Block E m, Equiv.Perm (ordinarySet A π b))
        inferInstance inferInstance
        (fun π => @Pi.instFintype (Block E m) (fun b => Equiv.Perm (ordinarySet A π b))
          inferInstance inferInstance
          (fun b => @Equiv.instFintype (ordinarySet A π b) (ordinarySet A π b)
            inferInstance inferInstance (Finset.fintypeCoeSort _) (Finset.fintypeCoeSort _)))
    ((Finset.univ : Finset (LocalSamples A)).filter (fun θ =>
      diffuseFixedTuple A hc hroom hd G hclique (σ,θ,τ) t)).card *
        (2*3^(d-1))^power ≤ Fintype.card (LocalSamples A) *
          (200*Fintype.card (DP (E:=E) (m:=m) (d:=d)))^power := by
  classical
  let _ : Fintype (LocalSamples A) :=
    @Pi.instFintype (Phases (Block E m) d)
      (fun π => ∀ b : Block E m, Equiv.Perm (ordinarySet A π b))
      inferInstance inferInstance
      (fun π => @Pi.instFintype (Block E m) (fun b => Equiv.Perm (ordinarySet A π b))
        inferInstance inferInstance
        (fun b => @Equiv.instFintype (ordinarySet A π b) (ordinarySet A π b)
        inferInstance inferInstance (Finset.fintypeCoeSort _) (Finset.fintypeCoeSort _)))
  let F := (Finset.univ : Finset (LocalSamples A)).filter (fun θ =>
      diffuseFixedTuple A hc hroom hd G hclique (σ,θ,τ) t)
  by_cases hb : Function.Injective (fun i => (t i).1)
  · have ht : Function.Injective t := fun _ _ he=>hb (congrArg Prod.fst he)
    let e : Fin 200 ↪ (DV (E:=E) (m:=m) (d:=d)) := ⟨t,ht⟩
    let test := diffuseTest A hc hroom hd e σ
    let K := keptHistories (diffuseΩ A e) test N
    let d0 := 2*3^(d-1)
    let u0 := 200*Fintype.card (DP (E:=E) (m:=m) (d:=d))
    let L := ∑ i∈Finset.range N,requiredPhaseCount i
    have hseq := sequential_exposure test
      (fun i=>d0^(requiredPhaseCount i)) (fun i=>u0^(requiredPhaseCount i))
      (fun n hist _=>diffuseTest_ratio A hc hroom hd e σ n hist) N
    rw [Finset.prod_pow_eq_pow_sum,Finset.prod_pow_eq_pow_sum] at hseq
    have hK : K.card*d0^L≤Fintype.card (History (diffuseΩ A e) N)*u0^L := hseq
    let R := {b : Block E m // b∉Set.range (fun i : Fin 200 => (e i).1)}
    let _ : Fintype (∀ b : R, DiffuseBlockSample A b.val) :=
      @Pi.instFintype R (fun b => DiffuseBlockSample A b.val)
        inferInstance inferInstance (fun b => diffuseBlockFintype A b.val)
    have kept : ∀ θ ∈ F, (diffuseLocalHistoryEquivAt A e hb N hN θ).1 ∈ K := by
      intro θ hθ
      have hθ' : diffuseFixedTuple A hc hroom hd G hclique (σ,θ,τ) t :=
        (Finset.mem_filter.mp hθ).2
      rw [diffuseLocalHistoryEquivAt_fst]
      exact diffuseFixedTuple_kept_history A hc hroom hd e G hclique (σ,θ,τ)
        hθ' N hN.le
    have hFull := @product_event_ratio (LocalSamples A) (History (diffuseΩ A e) N)
      (∀ b : R, DiffuseBlockSample A b.val)
      inferInstance (historyFintype (diffuseΩ A e) N) inferInstance
      (diffuseLocalHistoryEquivAt A e hb N hN) F K (d0^L) (u0^L) kept hK
    have weaken (k : ℕ) (hk : k≤L) :
        F.card*d0^k ≤ Fintype.card (LocalSamples A)*u0^k :=
      weaken_power_ratio F.card (Fintype.card (LocalSamples A)) d0 u0 k L
        (by dsimp [d0]; positivity) hnum hk hFull
    have hL : 640≤L := by
      dsimp only [L]
      rw [hN]
      exact recognition_required_sum
    exact weaken power (hpower.trans hL)
  · have hF : F=∅ := by
      ext θ
      constructor
      · intro hθ
        exact False.elim (hb (diffuseFixedTuple_blocks A hc hroom hd G hclique _
          t (Finset.mem_filter.mp hθ).2))
      · intro hθ
        exact False.elim (Finset.notMem_empty _ hθ)
    change F.card*_≤_
    rw [hF]
    simp

theorem diffuseFixedLocal_ratio_at (N : ℕ) (hN : N=200) (σ : GroupSamples E m d)
    (τ : TypeSamples E m) (t : Fin 200 → (DV (E:=E) (m:=m) (d:=d)))
    (hnum : 200*Fintype.card (DP (E:=E) (m:=m) (d:=d))≤2*3^(d-1)) :
    let _ : Fintype (LocalSamples A) :=
      @Pi.instFintype (Phases (Block E m) d)
        (fun π => ∀ b : Block E m, Equiv.Perm (ordinarySet A π b))
        inferInstance inferInstance
        (fun π => @Pi.instFintype (Block E m) (fun b => Equiv.Perm (ordinarySet A π b))
          inferInstance inferInstance
          (fun b => @Equiv.instFintype (ordinarySet A π b) (ordinarySet A π b)
            inferInstance inferInstance (Finset.fintypeCoeSort _) (Finset.fintypeCoeSort _)))
    ((Finset.univ : Finset (LocalSamples A)).filter (fun θ =>
      diffuseFixedTuple A hc hroom hd G hclique (σ,θ,τ) t)).card *
        (2*3^(d-1))^640 ≤ Fintype.card (LocalSamples A) *
          (200*Fintype.card (DP (E:=E) (m:=m) (d:=d)))^640 :=
  diffuseFixedLocal_ratio_atPower A hc hroom hd G hclique N hN 640 (le_refl 640) σ τ t hnum

theorem diffuseFixedLocal_ratio (σ : GroupSamples E m d)
    (τ : TypeSamples E m) (t : Fin 200 → (DV (E:=E) (m:=m) (d:=d)))
    (hnum : 200*Fintype.card (DP (E:=E) (m:=m) (d:=d))≤2*3^(d-1)) :
    let _ : Fintype (LocalSamples A) :=
      @Pi.instFintype (Phases (Block E m) d)
        (fun π => ∀ b : Block E m, Equiv.Perm (ordinarySet A π b))
        inferInstance inferInstance
        (fun π => @Pi.instFintype (Block E m) (fun b => Equiv.Perm (ordinarySet A π b))
          inferInstance inferInstance
          (fun b => @Equiv.instFintype (ordinarySet A π b) (ordinarySet A π b)
            inferInstance inferInstance (Finset.fintypeCoeSort _) (Finset.fintypeCoeSort _)))
    ((Finset.univ : Finset (LocalSamples A)).filter (fun θ =>
      diffuseFixedTuple A hc hroom hd G hclique (σ,θ,τ) t)).card *
        (2*3^(d-1))^640 ≤ Fintype.card (LocalSamples A) *
          (200*Fintype.card (DP (E:=E) (m:=m) (d:=d)))^640 :=
  diffuseFixedLocal_ratio_at A hc hroom hd G hclique 200 rfl σ τ t hnum

def diffuseFreezeEquiv :
    PhaseSamples A ≃ (GroupSamples E m d × TypeSamples E m) × LocalSamples A where
  toFun ω := ((ω.1,ω.2.2),ω.2.1)
  invFun x := (x.1.1,x.2,x.1.2)
  left_inv x := by rcases x with ⟨_,_,_⟩; rfl
  right_inv x := by rcases x with ⟨⟨_,_⟩,_⟩; rfl

theorem diffuseFrozenProduct_ratio {Ω X Y : Type*}
    [Fintype Ω] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (e : Ω ≃ X × Y) (F : Finset Ω) (next : X → Finset Y) (den num : ℕ)
    (hmem : ∀ ω ∈ F, (e ω).2 ∈ next (e ω).1)
    (hcount : ∀ z ∈ (Finset.univ : Finset X),
      (next z).card * den ≤ Fintype.card Y * num) :
    F.card * den ≤ Fintype.card Ω * num := by
  have hsub : F.map e.toEmbedding ⊆ extendHistories Finset.univ next := by
    intro x hx
    obtain ⟨ω,hω,rfl⟩ := Finset.mem_map.mp hx
    apply Finset.mem_biUnion.mpr
    refine ⟨(e ω).1,Finset.mem_univ _,?_⟩
    exact Finset.mem_image.mpr ⟨(e ω).2,hmem ω hω,rfl⟩
  calc
    F.card*den = (F.map e.toEmbedding).card*den := by rw [Finset.card_map]
    _ ≤ (extendHistories Finset.univ next).card*den :=
      Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ ≤ _ := extend_history_count Finset.univ next den num hcount
    _ = _ := by rw [Finset.card_univ,Fintype.card_congr e,Fintype.card_prod]

theorem diffuseFixedFull_ratio (t : Fin 200 → (DV (E:=E) (m:=m) (d:=d)))
    (hnum : 200*Fintype.card (DP (E:=E) (m:=m) (d:=d))≤2*3^(d-1)) :
    ((Finset.univ : Finset (PhaseSamples A)).filter (fun ω =>
      diffuseFixedTuple A hc hroom hd G hclique ω t)).card *
        (2*3^(d-1))^640 ≤ Fintype.card (PhaseSamples A) *
          (200*Fintype.card (DP (E:=E) (m:=m) (d:=d)))^640 := by
  classical
  let _ : Fintype (LocalSamples A) :=
    @Pi.instFintype (Phases (Block E m) d)
      (fun π => ∀ b : Block E m, Equiv.Perm (ordinarySet A π b))
      inferInstance inferInstance
      (fun π => @Pi.instFintype (Block E m) (fun b => Equiv.Perm (ordinarySet A π b))
        inferInstance inferInstance
        (fun b => @Equiv.instFintype (ordinarySet A π b) (ordinarySet A π b)
        inferInstance inferInstance (Finset.fintypeCoeSort _) (Finset.fintypeCoeSort _)))
  let fg : Fintype (GroupSamples E m d) :=
    @Pi.instFintype (Phases (Block E m) d)
      (fun _ => Fin m → Equiv.Perm (BinName (3^(d-1)))) inferInstance inferInstance
      (fun _ => @Pi.instFintype (Fin m) (fun _ => Equiv.Perm (BinName (3^(d-1))))
        inferInstance inferInstance
        (fun _ => @Equiv.instFintype (BinName (3^(d-1))) (BinName (3^(d-1)))
          inferInstance inferInstance inferInstance inferInstance))
  let ft : Fintype (TypeSamples E m) :=
    @Pi.instFintype (Block E m) (fun _ => Bool) inferInstance inferInstance
      (fun _ => inferInstance)
  let _ : Fintype (GroupSamples E m d × TypeSamples E m) :=
    @instFintypeProd (GroupSamples E m d) (TypeSamples E m) fg ft
  let F := (Finset.univ : Finset (PhaseSamples A)).filter (fun ω =>
      diffuseFixedTuple A hc hroom hd G hclique ω t)
  let next (z : GroupSamples E m d × TypeSamples E m) :=
    (Finset.univ : Finset (LocalSamples A)).filter (fun θ =>
      diffuseFixedTuple A hc hroom hd G hclique (z.1,θ,z.2) t)
  have hmem : ∀ ω ∈ F, (diffuseFreezeEquiv A ω).2 ∈ next (diffuseFreezeEquiv A ω).1 := by
    intro ω hω
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hω).2⟩
  exact diffuseFrozenProduct_ratio (diffuseFreezeEquiv A) F next _ _ hmem
    (fun z _ => diffuseFixedLocal_ratio A hc hroom hd G hclique z.1 z.2 t hnum)

theorem actual_bad_diffuse200_raw (hnum : 200*Fintype.card (DP (E:=E) (m:=m) (d:=d))≤2*3^(d-1)) :
    (badSets hc hroom A hd G hclique 2).card*(2*3^(d-1))^640 ≤
      Fintype.card (PhaseSamples A)*(Fintype.card (DV (E:=E) (m:=m) (d:=d)))^200*
        (200*Fintype.card (DP (E:=E) (m:=m) (d:=d)))^640 := by
  classical
  let events (t : Fin 200 → (DV (E:=E) (m:=m) (d:=d))) :=
    (Finset.univ : Finset (PhaseSamples A)).filter (fun ω =>
      diffuseFixedTuple A hc hroom hd G hclique ω t)
  have hsub : badSets hc hroom A hd G hclique 2 ⊆
      (Finset.univ : Finset (Fin 200 → (DV (E:=E) (m:=m) (d:=d)))).biUnion events := by
    intro ω hw
    have hbad : (diffuseGraph A hc hroom hd G hclique ω).BadDiffuse200 :=
      (Finset.mem_filter.mp hw).2
    obtain ⟨S,e,hcardS,he,_,hm,hs,hcap⟩ :=
      (diffuseGraph A hc hroom hd G hclique ω).diffuse_ordered hbad
    exact Finset.mem_biUnion.mpr ⟨e,Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.injective,S,hcardS,he,hm,hs,hcap⟩⟩
  have h := union_ratio (Finset.univ : Finset (Fin 200 → (DV (E:=E) (m:=m) (d:=d)))) events
    ((2*3^(d-1))^640) ((200*Fintype.card (DP (E:=E) (m:=m) (d:=d)))^640)
    (fun t _=>diffuseFixedFull_ratio A hc hroom hd G hclique t hnum)
  calc
    _ ≤ _ := Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ ≤ _ := h
    _ = _ := by
      rw [Finset.card_univ,Fintype.card_fun,Fintype.card_fin]
      rw [Nat.mul_comm ((Fintype.card (DV (E:=E) (m:=m) (d:=d)))^200) (Fintype.card (PhaseSamples A))]

end DoubleCritical.SpecialForms
end

-- DoubleCritical.DiffuseActualNumeric
section
namespace DoubleCritical.SpecialForms

open IncidencePlane DoubleCritical.ExplicitGrowth

universe u
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]
variable {m d q half h : ℕ}
variable {b₀ : Block E m} {M : Finset (TernaryWord d)}
variable {C : Finset (Finset (TernaryWord d))}

omit [Field E] [DecidableEq E] in
theorem diffuse_general_blocks
    (hD : Fintype.card E = DGeneral d) (hm : m = MGeneral d) :
    Fintype.card (Block E m) = mGeneral d := by
  calc
    Fintype.card (Block E m) = m * (2 * Fintype.card E ^ 2) :=
      block_card (E := E) m
    _ = MGeneral d * (2 * (DGeneral d)^2) := by rw [hD, hm]
    _ = mGeneral d := by unfold mGeneral; ac_rfl

omit [Field E] [DecidableEq E] in
theorem diffuse_general_vertices (hd : 1 ≤ d)
    (hD : Fintype.card E = DGeneral d) (hm : m = MGeneral d) :
    Fintype.card (Vertices (Block E m) d) = nGeneral d := by
  have hV := (recognition_actual_card_identities (E:=E) (m:=m) hd).1
  rw [hV, diffuse_general_blocks (E := E) (m := m) (d := d) hD hm]
  unfold nGeneral pGeneral
  ac_rfl

omit [Field E] [DecidableEq E] in
theorem diffuse_general_phases
    (hD : Fintype.card E = DGeneral d) (hm : m = MGeneral d) :
    Fintype.card (Phases (Block E m) d) = PGeneral d := by
  change Fintype.card (Block E m × TernaryLevel d) = PGeneral d
  rw [Fintype.card_prod,phase_count_per_root,
    diffuse_general_blocks (E:=E) (m:=m) (d:=d) hD hm]
  unfold PGeneral fGeneral
  ac_rfl

theorem diffuse_base_le_power (S U D k : ℕ) (hS : 1 ≤ S)
    (hcert : S*U^k < D^k) : U ≤ D := by
  by_contra hnot
  have hDU : D ≤ U := by omega
  have hp : D^k ≤ U^k := Nat.pow_le_pow_left hDU _
  have hU : U^k ≤ S*U^k := by
    calc
      U^k = 1*U^k := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hS
  exact (not_lt_of_ge (hp.trans hU)) hcert

theorem diffuse_base_le (n U D : ℕ) (hn : 0 < n)
    (hcert : 16*n^200*U^640 < D^640) : U ≤ D :=
  diffuse_base_le_power (16*n^200) U D 640
    (Nat.mul_pos (by decide) (Nat.pow_pos hn)) hcert

theorem diffuse_count_small_arith (k N S U D : ℕ) (hD : 0 < D)
    (hraw : k*D ≤ N*S*U) (hcert : 16*S*U < D) : 16*k ≤ N := by
  apply Nat.le_of_mul_le_mul_right (c:=D) _ hD
  calc
    (16*k)*D = 16*(k*D) := Nat.mul_assoc _ _ _
    _ ≤ 16*(N*S*U) := Nat.mul_le_mul_left _ hraw
    _ = N*(16*S*U) := by ac_rfl
    _ ≤ N*D := Nat.mul_le_mul_left _ hcert.le

theorem diffuse_count_small (k N n U D : ℕ) (hD : 0 < D)
    (hraw : k*D^640 ≤ N*n^200*U^640)
    (hcert : 16*n^200*U^640 < D^640) : 16*k ≤ N := by
  have hgeneric (e : ℕ) (hr : k*D^e ≤ N*n^200*U^e)
      (hc : 16*n^200*U^e < D^e) : 16*k ≤ N :=
    diffuse_count_small_arith k N (n^200) (U^e) (D^e)
      (Nat.pow_pos hD) hr hc
  exact hgeneric 640 hraw hcert

variable (hc : Fintype.card E = 2 * half) (hroom : (6*d+3)*3*q ≤ half)
variable (A : SpecialSetCertificate b₀ M C h) (hd : 1 ≤ d)
variable (G : SimpleGraph (TernaryWord d))
variable (hclique : ∀ S∈C, ∀ x∈S, ∀ y∈S, x≠y → G.Adj x y)

theorem actual_bad_diffuse_general
    (cert : GeneralNumericCertificate d h)
    (hD : Fintype.card E = DGeneral d) (hm : m = MGeneral d) :
    16 * (badSets hc hroom A hd G hclique 2).card ≤
      Fintype.card (PhaseSamples A) := by
  have hV := diffuse_general_vertices (E := E) (m := m) (d := d) hd hD hm
  have hP := diffuse_general_phases (E := E) (m := m) (d := d) hD hm
  have hN : 0 < Fintype.card (Vertices (Block E m) d) :=
    Fintype.card_pos_iff.mpr ⟨(b₀,fun _ => 0)⟩
  have hp : 3^(d-1) = pGeneral d := rfl
  have hnum : 200*Fintype.card (Phases (Block E m) d) ≤ 2*3^(d-1) := by
    apply diffuse_base_le (Fintype.card (Vertices (Block E m) d))
      (200*Fintype.card (Phases (Block E m) d)) (2*3^(d-1)) hN
    rw [hV,hP,hp]
    exact cert.diffuseBound
  have hV' : Fintype.card (DV (E:=E) (m:=m) (d:=d)) = nGeneral d := hV
  have hP' : Fintype.card (DP (E:=E) (m:=m) (d:=d)) = PGeneral d := hP
  have hr := actual_bad_diffuse200_raw A hc hroom hd G hclique hnum
  apply diffuse_count_small (badSets hc hroom A hd G hclique 2).card
    (Fintype.card (PhaseSamples A)) (Fintype.card (DV (E:=E) (m:=m) (d:=d)))
    (200*Fintype.card (DP (E:=E) (m:=m) (d:=d))) (2*3^(d-1))
    (Nat.mul_pos (by decide : 0 < (2:ℕ)) (Nat.pow_pos (n:=d-1) (by decide : 0 < (3:ℕ))))
  · exact hr
  · rw [hV',hP',hp]
    exact cert.diffuseBound

end DoubleCritical.SpecialForms
end

-- DoubleCritical.DiffuseActualNumeric96
section
namespace DoubleCritical.SpecialForms

open IncidencePlane DoubleCritical.ExplicitConstants

universe u
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]
variable {m d q half h : ℕ}
variable {b₀ : Block E m} {M : Finset (TernaryWord d)}
variable {C : Finset (Finset (TernaryWord d))}
variable (hc : Fintype.card E = 2 * half) (hroom : (6*d+3)*3*q ≤ half)
variable (A : SpecialSetCertificate b₀ M C h) (hd : 1 ≤ d)
variable (G : SimpleGraph (TernaryWord d))
variable (hclique : ∀ S∈C, ∀ x∈S, ∀ y∈S, x≠y → G.Adj x y)

theorem actual_bad_diffuse_small96
    (hD : Fintype.card E = D96) (hm : m = M96) (hd96 : d = 96) :
    16 * (badSets hc hroom A hd G hclique 2).card ≤
      Fintype.card (PhaseSamples A) := by
  have hblocks : Fintype.card (Block E m) = m96 := by
    rw [block_card (E := E) m, hD, hm]
    unfold m96
    ac_rfl
  have hp : 3^(d-1) = p96 := congrArg (fun j : ℕ => 3^(j-1)) hd96
  have hf : 6*d+3 = f96 := congrArg (fun j : ℕ => 6*j+3) hd96
  obtain ⟨hV0,_,hP0⟩ := recognition_actual_card_identities (E:=E) (m:=m) hd
  have hV : Fintype.card (Vertices (Block E m) d) = n96 := by
    rw [hV0,hblocks,hp]
    unfold n96
    ac_rfl
  have hP : Fintype.card (Phases (Block E m) d) = P96 :=
    hP0.trans (congrArg₂ (fun f k : ℕ => f*k) hf hblocks)
  have hN : 0 < Fintype.card (Vertices (Block E m) d) :=
    Fintype.card_pos_iff.mpr ⟨(b₀,fun _ => 0)⟩
  have hnum : 200*Fintype.card (Phases (Block E m) d) ≤ 2*3^(d-1) := by
    apply diffuse_base_le (Fintype.card (Vertices (Block E m) d))
      (200*Fintype.card (Phases (Block E m) d)) (2*3^(d-1)) hN
    rw [hV,hP,hp]
    exact appendixA_bound11_num
  have hV' : Fintype.card (DV (E:=E) (m:=m) (d:=d)) = n96 := hV
  have hP' : Fintype.card (DP (E:=E) (m:=m) (d:=d)) = P96 := hP
  have hr := actual_bad_diffuse200_raw A hc hroom hd G hclique hnum
  apply diffuse_count_small (badSets hc hroom A hd G hclique 2).card
    (Fintype.card (PhaseSamples A)) (Fintype.card (DV (E:=E) (m:=m) (d:=d)))
    (200*Fintype.card (DP (E:=E) (m:=m) (d:=d))) (2*3^(d-1))
    (Nat.mul_pos (by decide : 0 < (2:ℕ)) (Nat.pow_pos (n:=d-1) (by decide : 0 < (3:ℕ))))
  · exact hr
  · rw [hV',hP',hp]
    exact appendixA_bound11_num

end DoubleCritical.SpecialForms
end

-- DoubleCritical.CoverageRepresentatives
section
namespace DoubleCritical.SpecialForms

open IncidencePlane
universe u
section RepresentativePrelude
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]
variable {m d q half h : ℕ}
variable (hc : Fintype.card E=2*half) (hroom : (6*d+3)*3*q≤half)
variable {b₀ : Block E m} {M : Finset (TernaryWord d)}
variable {C : Finset (Finset (TernaryWord d))}
variable (A : SpecialSetCertificate b₀ M C h) (hd : 1≤d)
variable (G : SimpleGraph (TernaryWord d))
variable (hclique : ∀ S∈C,∀ x∈S,∀ y∈S,x≠y → G.Adj x y)

def representative (c : Fin m) : Block E m := (c,Sum.inl (0,0))

omit [Fintype E] [DecidableEq E] in
theorem representative_copy (c : Fin m) : (representative (E:=E) c).1=c := rfl

end RepresentativePrelude

noncomputable def wordPosition {d : ℕ} (hd : 1≤d) : TernaryWord d ↪ BinName (3^(d-1)) := by
  have hw : Fintype.card (TernaryWord d)=3*3^(d-1) := by
    rw [Fintype.card_fun,Fintype.card_fin,ternary_card,← pow_succ']
    congr 1
    omega
  exact Classical.choice (Function.Embedding.nonempty_of_card_le
    (α:=TernaryWord d) (β:=BinName (3^(d-1))) (by
      rw [hw,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
      omega))

variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]
variable {m d q half h : ℕ}
variable (hc : Fintype.card E=2*half) (hroom : (6*d+3)*3*q≤half)
variable {b₀ : Block E m} {M : Finset (TernaryWord d)}
variable {C : Finset (Finset (TernaryWord d))}
variable (A : SpecialSetCertificate b₀ M C h) (hd : 1≤d)
variable (G : SimpleGraph (TernaryWord d))
variable (hclique : ∀ S∈C,∀ x∈S,∀ y∈S,x≠y → G.Adj x y)

noncomputable def repInitial (l : LocalSamples A) (π : (Phases (Block E m) d)) (c : Fin m) :
    ordinarySet A π (representative c) ↪ (BinName (3^(d-1))) :=
  (l π (representative c)).toEmbedding.trans
    ((initialBijections A hc hroom hd π (representative c)).toEmbedding.trans
      (Function.Embedding.subtype _))

noncomputable def repPosition (hd : 1≤d) (π : (Phases (Block E m) d)) (c : Fin m) :
    ordinarySet A π (representative c) ↪ (BinName (3^(d-1))) :=
  (Function.Embedding.subtype (fun x : TernaryWord d => x ∈ ordinarySet A π (representative c))).trans (wordPosition (d:=d) hd)

noncomputable def repExtension (hd : 1≤d) (l : LocalSamples A) (π : (Phases (Block E m) d)) (c : Fin m) : Equiv.Perm (BinName (3^(d-1))) :=
    Classical.choose (Equiv.Perm.exists_extending_pair (α:=ordinarySet A π (representative c)) (β:=(BinName (3^(d-1))))
      (repPosition (A:=A) (hd:=hd) π c) (repInitial (hc:=hc) (hroom:=hroom) (A:=A) (hd:=hd) l π c)
      (repPosition (A:=A) (hd:=hd) π c).injective (repInitial (hc:=hc) (hroom:=hroom) (A:=A) (hd:=hd) l π c).injective)

theorem rep_extension_agrees (l : LocalSamples A) (π : (Phases (Block E m) d)) (c : Fin m)
    (x : ordinarySet A π (representative c)) :
    repExtension (hc:=hc) (hroom:=hroom) (A:=A) (hd:=hd) l π c (wordPosition (d:=d) hd x.val) =
      (initialBijections A hc hroom hd π (representative c) (l π (representative c) x)).val :=
  Classical.choose_spec (Equiv.Perm.exists_extending_pair (α:=ordinarySet A π (representative c)) (β:=(BinName (3^(d-1))))
    (repPosition (A:=A) (hd:=hd) π c) (repInitial (hc:=hc) (hroom:=hroom) (A:=A) (hd:=hd) l π c)
    (repPosition (A:=A) (hd:=hd) π c).injective (repInitial (hc:=hc) (hroom:=hroom) (A:=A) (hd:=hd) l π c).injective) x

noncomputable def coveragePermEquiv (hd : 1≤d) (l : LocalSamples A) :
    GroupSamples E m d ≃ GroupSamples E m d where
  toFun σ := fun π c => (repExtension (hc:=hc) (hroom:=hroom) (A:=A) (hd:=hd) l π c).trans (σ π c)
  invFun τ := fun π c => (repExtension (hc:=hc) (hroom:=hroom) (A:=A) (hd:=hd) l π c).symm.trans (τ π c)
  left_inv σ := by
    funext π c
    apply Equiv.ext
    intro x
    change σ π c ((repExtension (hc:=hc) (hroom:=hroom) (A:=A) (hd:=hd) l π c) ((repExtension (hc:=hc) (hroom:=hroom) (A:=A) (hd:=hd) l π c).symm x)) = σ π c x
    rw [Equiv.apply_symm_apply]
  right_inv τ := by
    funext π c
    apply Equiv.ext
    intro x
    change τ π c ((repExtension (hc:=hc) (hroom:=hroom) (A:=A) (hd:=hd) l π c).symm ((repExtension (hc:=hc) (hroom:=hroom) (A:=A) (hd:=hd) l π c) x)) = τ π c x
    rw [Equiv.symm_apply_apply]

noncomputable def extendedName (hd : 1≤d) (τ : GroupSamples E m d) (π : (Phases (Block E m) d)) (c : Fin m) (x : TernaryWord d) : (BinName (3^(d-1))) :=
  τ π c (wordPosition (d:=d) hd x)

theorem extended_name_agrees (ω : PhaseSamples A) (π : (Phases (Block E m) d)) (c : Fin m)
    (x : ordinarySet A π (representative c)) :
    extendedName (hd:=hd) (coveragePermEquiv (hc:=hc) (hroom:=hroom) (A:=A) (hd:=hd) ω.2.1 ω.1) π c x.val =
      (chosenBijections A hc hroom hd ω π (representative c) x).val := by
  rw [chosen_name_formula]
  change ω.1 π c (repExtension (hc:=hc) (hroom:=hroom) (A:=A) (hd:=hd) ω.2.1 π c (wordPosition (d:=d) hd x.val)) = _
  rw [rep_extension_agrees]; rfl

variable (I : Finset ((Phases (Block E m) d)×(BinName (3^(d-1)))))

noncomputable def repUncovered (hd : 1≤d) (I : Finset ((Phases (Block E m) d)×(BinName (3^(d-1))))) (τ : GroupSamples E m d) : Finset (Fin m×TernaryWord d) := by
  classical
  exact Finset.univ.filter (fun z=>∀ π : (Phases (Block E m) d),(π,extendedName (hd:=hd) τ π z.1 z.2)∉I)

def representativeVertex : (Fin m×TernaryWord d) ↪ Vertices (Block E m) d :=
  ⟨fun z=>(representative z.1,z.2),fun _x _y he=>
    Prod.ext (congrArg (fun v : Vertices (Block E m) d=>v.1.1) he) (congrArg (fun v : Vertices (Block E m) d => v.2) he)⟩

theorem representative_uncovered_subset (I : Finset ((Phases (Block E m) d)×(BinName (3^(d-1))))) (ω : PhaseSamples A) :
    (repUncovered (hd:=hd) (I:=I) (coveragePermEquiv (hc:=hc) (hroom:=hroom) (A:=A) (hd:=hd) ω.2.1 ω.1)).map
      (representativeVertex (E:=E) (m:=m) (d:=d)) ⊆
      Finset.univ \ (sampleGraph A hc hroom hd G hclique ω).unionBins I := by
  classical
  intro v hv
  obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hv
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  intro hcovered
  simp only [DoubleCritical.PhaseData.unionBins,Finset.mem_filter,Finset.mem_univ,true_and] at hcovered
  obtain ⟨i,hi,hbin⟩ := hcovered
  change (representative (E:=E) z.1,z.2) ∈
    packedBin A (permutedPalettes hc hroom ω.1) (chosenBijections A hc hroom hd ω) i.1 i.2 at hbin
  obtain ⟨x,hx,hn⟩ := (mem_packedBin A (permutedPalettes hc hroom ω.1)
    (chosenBijections A hc hroom hd ω) i.1 i.2 (representative (E:=E) z.1,z.2)).mp hbin
  change x.val=z.2 at hx
  change (chosenBijections A hc hroom hd ω i.1 (representative (E:=E) z.1) x).val=i.2 at hn
  have he := extended_name_agrees (hc:=hc) (hroom:=hroom) (A:=A) (hd:=hd) ω i.1 z.1 x
  have hname := he.trans hn
  rw [hx] at hname
  simp only [repUncovered,Finset.mem_filter,Finset.mem_univ,true_and] at hz
  exact hz i.1 (by rw [hname]; exact hi)

theorem representative_uncovered_count (I : Finset ((Phases (Block E m) d)×(BinName (3^(d-1))))) (ω : PhaseSamples A) :
    (repUncovered (hd:=hd) (I:=I) (coveragePermEquiv (hc:=hc) (hroom:=hroom) (A:=A) (hd:=hd) ω.2.1 ω.1)).card≤
      (Finset.univ \ (sampleGraph A hc hroom hd G hclique ω).unionBins I).card := by
  have he := Finset.card_le_card (representative_uncovered_subset (hc:=hc) (hroom:=hroom) (A:=A) (hd:=hd) (G:=G) (hclique:=hclique) (I:=I) ω)
  simpa only [Finset.card_map] using he

end DoubleCritical.SpecialForms
end

-- DoubleCritical.CoverageRestriction
section
namespace DoubleCritical.FiniteExposure

open scoped BigOperators
noncomputable section
local instance coverageRestrictionPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable {I X Ω : Type*} [Fintype I] [Fintype X] [Fintype Ω]
variable (f : I ↪ X)

def restrictFunction (g : X→Ω) : I→Ω := fun i=>g (f i)

noncomputable def extensionFunction (y : I→Ω) (z : {x : X // x∉Set.range f}→Ω) : X→Ω := by
  classical
  exact fun x=>if hx : x∈Set.range f then y (Classical.choose hx) else z ⟨x,hx⟩

omit [Fintype X] [Fintype Ω] in
theorem extension_function_on (y : I→Ω) (z : {x : X // x∉Set.range f}→Ω) (i : I) :
    extensionFunction f y z (f i)=y i := by
  classical
  have hi : f i∈Set.range f:=⟨i,rfl⟩
  rw [extensionFunction,dite_eq_left hi]
  exact congrArg y (f.injective (Classical.choose_spec hi))

omit [Fintype X] [Fintype Ω] in
theorem extension_function_off (y : I→Ω) (z : {x : X // x∉Set.range f}→Ω)
    (x : {x : X // x∉Set.range f}) : extensionFunction f y z x.val=z x := by
  classical
  rw [extensionFunction,dite_eq_right x.property]

noncomputable def restrictionFiberEquiv (y : I→Ω) :
    {g : X→Ω // restrictFunction f g=y} ≃ ({x : X // x∉Set.range f}→Ω) where
  toFun g:=fun x=>g.val x.val
  invFun z:=⟨extensionFunction f y z, by
    funext i
    change extensionFunction f y z (f i)=y i
    exact extension_function_on f y z i⟩
  left_inv g:=by
    classical
    apply Subtype.ext
    funext x
    by_cases hx:x∈Set.range f
    · obtain ⟨i,rfl⟩:=hx
      change extensionFunction f y (fun x=>g.val x.val) (f i)=g.val (f i)
      calc
        _ = y i := extension_function_on f y (fun x=>g.val x.val) i
        _ = _ := by
          have hi := congrFun g.property i
          change g.val (f i)=y i at hi
          exact hi.symm
    · exact extension_function_off f y (fun x=>g.val x.val) ⟨x,hx⟩
  right_inv z:=by funext x; exact extension_function_off f y z x

noncomputable def restrictionMultiplicity : ℕ :=
  Fintype.card ({x : X // x∉Set.range f}→Ω)

theorem restrict_function_fiber_count (y : I→Ω) :
    Fintype.card {g : X→Ω // restrictFunction f g=y}=restrictionMultiplicity (Ω:=Ω) f :=
    Fintype.card_congr (restrictionFiberEquiv f y)

noncomputable def restrictionEvent (T : Finset (I→Ω)) : Finset (X→Ω) := by
  classical
  exact Finset.univ.filter (fun g=>restrictFunction f g∈T)

theorem restriction_event_card (T : Finset (I→Ω)) :
    (restrictionEvent f T).card=T.card*restrictionMultiplicity (Ω:=Ω) f := by
  classical
  rw [restrictionEvent,←Finset.sum_card_fiberwise_eq_card_filter Finset.univ T (restrictFunction f)]
  apply Finset.sum_const_nat
  intro g hg
  rw [←Fintype.card_subtype (fun z : X→Ω=>restrictFunction f z=g)]
  exact restrict_function_fiber_count f g

theorem restriction_total_card :
    Fintype.card (X→Ω)=Fintype.card (I→Ω)*restrictionMultiplicity (Ω:=Ω) f := by
  classical
  simpa [restrictionEvent] using restriction_event_card f (Finset.univ : Finset (I→Ω))

end
end DoubleCritical.FiniteExposure
end

-- DoubleCritical.CoverageUniformMasks
section
namespace DoubleCritical.FiniteExposure

open scoped BigOperators
noncomputable section
variable {B : Type*} [Fintype B] [DecidableEq B]

def pullbackMask (S : Finset B) (σ : Equiv.Perm B) : Finset B :=
  S.map σ.symm.toEmbedding

omit [Fintype B] [DecidableEq B] in
theorem mem_pullbackMask (S : Finset B) (σ : Equiv.Perm B) (x : B) :
    x∈pullbackMask S σ ↔ σ x∈S := by
  rw [pullbackMask,Finset.mem_map_equiv,Equiv.symm_symm]

omit [Fintype B] [DecidableEq B] in
theorem pullbackMask_card (S : Finset B) (σ : Equiv.Perm B) :
    (pullbackMask S σ).card=S.card := by simp [pullbackMask]

noncomputable def pullbackFiberEquiv (S T U : Finset B) (hc : T.card=U.card) :
    {σ : Equiv.Perm B // pullbackMask S σ=T} ≃
      {σ : Equiv.Perm B // pullbackMask S σ=U} := by
  classical
  let τ : Equiv.Perm B := Classical.choose (Equiv.Perm.exists_map_finset_eq T U hc)
  have hτ : T.map τ.toEmbedding=U :=
    Classical.choose_spec (Equiv.Perm.exists_map_finset_eq T U hc)
  let e : Equiv.Perm B ≃ Equiv.Perm B :=
    {toFun:=fun σ=>τ.symm.trans σ,invFun:=fun σ=>τ.trans σ,
      left_inv:=by intro σ; ext x; simp,
      right_inv:=by intro σ; ext x; simp}
  apply Equiv.subtypeEquiv e
  intro σ
  have hmem (x : B) : τ.symm x∈T ↔ x∈U := by
    rw [←hτ,Finset.mem_map_equiv]
  constructor
  · intro hs
    ext x
    rw [mem_pullbackMask,←hmem,←hs,mem_pullbackMask]
    rfl
  · intro hs
    ext x
    have he := Finset.ext_iff.mp hs (τ x)
    rw [mem_pullbackMask] at he ⊢
    change σ (τ.symm (τ x))∈S ↔ τ x∈U at he
    rw [Equiv.symm_apply_apply] at he
    have ht : τ x∈U ↔ x∈T := by
      simpa only [Equiv.symm_apply_apply] using (hmem (τ x)).symm
    exact he.trans ht

noncomputable def maskFiberCount (S : Finset B) : ℕ :=
  Fintype.card {σ : Equiv.Perm B // pullbackMask S σ=S}

theorem pullback_fiber_count (S T : Finset B) (hc : T.card=S.card) :
    Fintype.card {σ : Equiv.Perm B // pullbackMask S σ=T}=maskFiberCount S :=
  Fintype.card_congr (pullbackFiberEquiv S T S hc)

abbrev FixedMasks (S : Finset B) := {T : Finset B // T.card=S.card}

def fixedMask (S : Finset B) (σ : Equiv.Perm B) : FixedMasks S :=
  ⟨pullbackMask S σ,pullbackMask_card S σ⟩

theorem fixed_mask_fiber_count (S : Finset B) (T : FixedMasks S) :
    Fintype.card {σ : Equiv.Perm B // fixedMask S σ=T}=maskFiberCount S := by
  let e : {σ : Equiv.Perm B // fixedMask S σ=T} ≃
      {σ : Equiv.Perm B // pullbackMask S σ=T.val} :=
    { toFun := fun σ => ⟨σ.val, congrArg (fun z : FixedMasks S => z.val) σ.property⟩
      invFun := fun σ => ⟨σ.val, by
        apply Subtype.ext
        exact σ.property⟩
      left_inv := fun σ => Subtype.ext rfl
      right_inv := fun σ => Subtype.ext rfl }
  exact (Fintype.card_congr e).trans (pullback_fiber_count S T.val T.property)

def fixedMaskFamily {J : Type*} (S : J→Finset B) (σ : J→Equiv.Perm B) :
    ∀ j,FixedMasks (S j) := fun j=>fixedMask (S j) (σ j)

noncomputable def familyMaskFiberEquiv {J : Type*} (S : J→Finset B) (T : ∀ j,FixedMasks (S j)) :
    {σ : J→Equiv.Perm B // fixedMaskFamily S σ=T} ≃
      (∀ j,{σ : Equiv.Perm B // fixedMask (S j) σ=T j}) where
  toFun σ := fun j=>⟨σ.val j,congrFun σ.property j⟩
  invFun θ := ⟨fun j=>(θ j).val,funext (fun j=>(θ j).property)⟩
  left_inv σ := Subtype.ext rfl
  right_inv θ := by funext j; exact Subtype.ext rfl

theorem family_mask_fiber_count {J : Type*} [Fintype J] [DecidableEq J]
    (S : J→Finset B) (T : ∀ j,FixedMasks (S j)) :
    Fintype.card {σ : J→Equiv.Perm B // fixedMaskFamily S σ=T}=
      ∏ j,maskFiberCount (S j) := by
  classical
  rw [Fintype.card_congr (familyMaskFiberEquiv S T),Fintype.card_pi]
  exact Finset.prod_congr rfl (fun j _=>fixed_mask_fiber_count (S j) (T j))

theorem mask_family_event_count {J : Type*} [Fintype J] [DecidableEq J]
    (S : J→Finset B) (T : Finset (∀ j,FixedMasks (S j))) :
    ((Finset.univ : Finset (J→Equiv.Perm B)).filter
      (fun σ=>fixedMaskFamily S σ∈T)).card=T.card*(∏ j,maskFiberCount (S j)) := by
  classical
  rw [←Finset.sum_card_fiberwise_eq_card_filter Finset.univ T (fixedMaskFamily S)]
  apply Finset.sum_const_nat
  intro t ht
  rw [←Fintype.card_subtype (fun σ : J→Equiv.Perm B=>fixedMaskFamily S σ=t)]
  exact family_mask_fiber_count S t

end
end DoubleCritical.FiniteExposure
end

-- DoubleCritical.CoverageBinomialMode
section
namespace DoubleCritical.FiniteExposure

open scoped BigOperators

def markMass (n a k : ℕ) : ℕ := n.choose k*a^k*(n-a)^(n-k)

theorem mark_mass_step (n a k : ℕ) (hk : k<n) :
    markMass n a (k+1)*((k+1)*(n-a)) = markMass n a k*((n-k)*a) := by
  unfold markMass
  rw [pow_succ a k,show (n-a)^(n-k)=(n-a)^(n-(k+1))*(n-a) by
    rw [←pow_succ]; congr 1; omega]
  calc
    _ = (n.choose (k+1)*(k+1))*(a^k*a)*(n-a)^(n-(k+1))*(n-a) := by ac_rfl
    _ = _ := by rw [Nat.choose_succ_right_eq]; ac_rfl

theorem mark_mass_increases (n a k : ℕ) (ha : a<n) (hk : k<a) :
    markMass n a k≤ markMass n a (k+1) := by
  have hd : 0<(k+1)*(n-a) := Nat.mul_pos (by omega) (by omega)
  apply Nat.le_of_mul_le_mul_right _ hd
  rw [mark_mass_step n a k (hk.trans ha)]
  exact Nat.mul_le_mul_left _ (by
    rw [Nat.mul_comm (n-k) a]
    exact Nat.mul_le_mul (by omega) (by omega))

theorem mark_mass_decreases (n a k : ℕ) (hk : a≤k) (hn : k<n) :
    markMass n a (k+1)≤ markMass n a k := by
  have hd : 0<(k+1)*(n-a) := Nat.mul_pos (by omega) (by omega)
  apply Nat.le_of_mul_le_mul_right _ hd
  rw [mark_mass_step n a k hn]
  exact Nat.mul_le_mul_left _ (by
    rw [Nat.mul_comm (n-k) a]
    exact Nat.mul_le_mul (by omega) (by omega))

theorem mark_mass_mode (n a k : ℕ) (ha : a≤n) (hk : k≤n) :
    markMass n a k≤ markMass n a a := by
  by_cases h0 : a=0
  · subst a
    by_cases hk0:k=0
    · subst k; exact le_rfl
    · simp [markMass,hk0]
  by_cases h1 : a=n
  · subst a
    by_cases hkn:k=n
    · subst k; exact le_rfl
    · have hpos : n-k≠0 := by omega
      simp [markMass,hpos]
  have han : a<n := lt_of_le_of_ne ha h1
  by_cases hka : k≤a
  · have hh : ∀ x y : ℕ,x≤y → y≤a → markMass n a x≤ markMass n a y := by
      intro x y he
      induction he with
      | refl => intro _; exact le_rfl
      | @step y hy ih =>
        intro hya
        exact (ih (by omega)).trans (mark_mass_increases n a y han (by omega))
    exact hh k a hka le_rfl
  · have hh : ∀ x y : ℕ,a≤x → x≤y → y≤n → markMass n a y≤ markMass n a x := by
      intro x y hax hxy
      induction hxy with
      | refl => intro _; exact le_rfl
      | @step y hy ih =>
        intro hyn
        exact (mark_mass_decreases n a y (hax.trans hy) (by omega)).trans (ih (by omega))
    exact hh a k le_rfl (by omega) hk

theorem mark_mode_denominator (n a : ℕ) (ha : a≤n) :
    n^n≤(n+1)*markMass n a a := by
  have hsum : n^n=∑ k∈Finset.range (n+1),markMass n a k := by
    have he := add_pow a (n-a) n
    rw [Nat.add_sub_of_le ha] at he
    rw [he]
    apply Finset.sum_congr rfl
    intro k _
    unfold markMass
    ac_rfl
  calc
    _ = _ := hsum
    _ ≤ ∑ _k∈Finset.range (n+1),markMass n a a :=
      Finset.sum_le_sum (fun k hk=>mark_mass_mode n a k ha (by
        have hl := Finset.mem_range.mp hk; omega))
    _ = _ := by simp

end DoubleCritical.FiniteExposure
end

-- DoubleCritical.CoverageMarkingFibers
section
namespace DoubleCritical.FiniteExposure

open scoped BigOperators
noncomputable section
variable {B : Type*} [Fintype B] [DecidableEq B]

def drawMask (S : Finset B) (f : B→B) : Finset B :=
  Finset.univ.filter (fun x=>f x∈S)

theorem mem_drawMask (S : Finset B) (f : B→B) (x : B) :
    x∈drawMask S f ↔ f x∈S := by simp [drawMask]

noncomputable def drawFiber (S T : Finset B) : Finset (B→B) := by
  classical
  exact Finset.univ.filter (fun f=>drawMask S f=T)

theorem draw_fiber_rectangle (S T : Finset B) :
    drawFiber S T=rectangle (fun x : B =>if x∈T then S else Sᶜ) := by
  classical
  ext f
  simp only [drawFiber,Finset.mem_filter,Finset.mem_univ,true_and,rectangle,Fintype.mem_piFinset]
  constructor
  · intro he x
    have hmem := Finset.ext_iff.mp he x
    rw [mem_drawMask] at hmem
    by_cases hx:x∈T <;> simp [hx,hmem]
  · intro he
    ext x
    rw [mem_drawMask]
    specialize he x
    by_cases hx:x∈T <;> simpa [hx] using he

theorem draw_fiber_card (S T : Finset B) :
    (drawFiber S T).card=S.card^T.card*(Fintype.card B-S.card)^(Fintype.card B-T.card) := by
  rw [draw_fiber_rectangle]
  simp only [rectangle,Fintype.card_piFinset,apply_ite Finset.card,Finset.prod_ite,Finset.prod_const]
  have hT : (Finset.univ.filter (fun x : B => x ∈ T)) = T := by
    ext x; simp
  have hTc : (Finset.univ.filter (fun x : B => x ∉ T)) = Tᶜ := by
    ext x; simp
  simp only [hT,hTc,Finset.card_compl]

noncomputable def exactDrawCount (S : Finset B) : Finset (B→B) := by
  classical
  exact Finset.univ.filter (fun f=>(drawMask S f).card=S.card)

theorem exact_draw_count_card (S : Finset B) :
    (exactDrawCount S).card=markMass (Fintype.card B) S.card S.card := by
  classical
  have he : exactDrawCount S=((Finset.univ : Finset B).powersetCard S.card).biUnion (drawFiber S) := by
    ext f
    constructor
    · intro hf
      refine Finset.mem_biUnion.mpr ⟨drawMask S f,Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _,(Finset.mem_filter.mp hf).2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
    · intro hf
      obtain ⟨T,hT,hf⟩ := Finset.mem_biUnion.mp hf
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,((Finset.mem_filter.mp hf).2 ▸
        (Finset.mem_powersetCard.mp hT).2)⟩
  rw [he,Finset.card_biUnion]
  · simp_rw [draw_fiber_card]
    have hs : ∀ T∈(Finset.univ : Finset B).powersetCard S.card,
        S.card^T.card*(Fintype.card B-S.card)^(Fintype.card B-T.card)=
          S.card^S.card*(Fintype.card B-S.card)^(Fintype.card B-S.card) := by
      intro T hT; rw [(Finset.mem_powersetCard.mp hT).2]
    rw [Finset.sum_congr rfl hs,Finset.sum_const,Finset.card_powersetCard,Finset.card_univ,Nat.nsmul_eq_mul]
    unfold markMass
    ac_rfl
  · intro T _ U _ hne
    apply Finset.disjoint_left.mpr
    intro f hf hg
    exact hne (((Finset.mem_filter.mp hf).2).symm.trans (Finset.mem_filter.mp hg).2)

theorem exact_draw_count_fraction (S : Finset B) :
    Fintype.card (B→B)≤(Fintype.card B+1)*(exactDrawCount S).card := by
  rw [Fintype.card_fun,exact_draw_count_card]
  exact mark_mode_denominator (Fintype.card B) S.card (Finset.card_le_univ S)

variable {J : Type*} [Fintype J] [DecidableEq J]

def drawMaskFamily (S : J→Finset B) (f : J→B→B) : J→Finset B :=
  fun j=>drawMask (S j) (f j)

def forgettingMasks (S : J→Finset B) : (∀ j,FixedMasks (S j)) ↪ (J→Finset B) :=
  ⟨fun t j=>(t j).val,fun _ _ h=>funext (fun j=>Subtype.ext (congrFun h j))⟩

noncomputable def drawFixedEvent (S : J→Finset B) (T : Finset (∀ j,FixedMasks (S j))) :
    Finset (J→B→B) := by
  classical
  exact Finset.univ.filter (fun f=>drawMaskFamily S f∈T.map (forgettingMasks S))

noncomputable def drawFamilyFiberEquiv (S : J→Finset B) (t : J→Finset B) :
    {f : J→B→B // drawMaskFamily S f=t} ≃
      ∀ j,{f : B→B // drawMask (S j) f=t j} where
  toFun f:=fun j=>⟨f.val j,congrFun f.property j⟩
  invFun g:=⟨fun j=>(g j).val,funext (fun j=>(g j).property)⟩
  left_inv f:=Subtype.ext rfl
  right_inv g:=by funext j; exact Subtype.ext rfl

noncomputable def drawWeight (S : J→Finset B) : ℕ :=
    ∏ j,(S j).card^(S j).card*(Fintype.card B-(S j).card)^(Fintype.card B-(S j).card)

theorem draw_fixed_fiber_count (S : J→Finset B) (t : ∀ j,FixedMasks (S j)) :
    Fintype.card {f : J→B→B // drawMaskFamily S f=forgettingMasks S t}=drawWeight S := by
  classical
  rw [Fintype.card_congr (drawFamilyFiberEquiv S (forgettingMasks S t)),Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro j _
  rw [Fintype.card_subtype (fun f : B→B =>drawMask (S j) f=(forgettingMasks S t) j)]
  change (drawFiber (S j) (t j).val).card=_
  rw [draw_fiber_card,(t j).property]

theorem draw_fixed_event_count (S : J→Finset B) (T : Finset (∀ j,FixedMasks (S j))) :
    (drawFixedEvent S T).card=T.card*drawWeight S := by
  classical
  rw [drawFixedEvent,←Finset.sum_card_fiberwise_eq_card_filter Finset.univ
    (T.map (forgettingMasks S)) (drawMaskFamily S),←Finset.card_map (forgettingMasks S)]
  apply Finset.sum_const_nat
  intro t ht
  obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp ht
  rw [←Fintype.card_subtype (fun f : J→B→B =>drawMaskFamily S f=forgettingMasks S x)]
  exact draw_fixed_fiber_count S x

end
end DoubleCritical.FiniteExposure
end

