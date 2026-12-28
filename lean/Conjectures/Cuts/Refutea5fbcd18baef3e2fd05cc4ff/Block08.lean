import Conjectures.Cuts.Refutea5fbcd18baef3e2fd05cc4ff.Block07

-- SPDX-License-Identifier: Apache-2.0
/- Adapted from Obinna Okechukwu, Universality of double-critical graphs,
   https://github.com/obinnaokechukwu/math-results
   25bef282fb194241d77b24c1fa26aa758fcf7e1e,
   results/double-critical-conjecture, Apache-2.0.
   Changes include regrouping, library compatibility, proof adjustments
   and the bridge to the chromatic splitting statement. -/

-- DoubleCritical.CoverageConditioning
section
namespace DoubleCritical.FiniteExposure

open scoped BigOperators
noncomputable section
variable {B J : Type*} [Fintype B] [DecidableEq B] [Fintype J] [DecidableEq J]
variable (S : J→Finset B)

noncomputable def permFixedEvent (T : Finset (∀ j,FixedMasks (S j))) : Finset (J→Equiv.Perm B) := by
  classical
  exact Finset.univ.filter (fun σ=>fixedMaskFamily S σ∈T)

theorem perm_fixed_count (T : Finset (∀ j,FixedMasks (S j))) :
    (permFixedEvent S T).card=T.card*(∏ j,maskFiberCount (S j)) := mask_family_event_count S T

theorem full_perm_fixed_count :
    Fintype.card (J→Equiv.Perm B)=Fintype.card (∀ j,FixedMasks (S j))*(∏ j,maskFiberCount (S j)) := by
  classical
  simpa [permFixedEvent] using perm_fixed_count S (Finset.univ : Finset (∀ j,FixedMasks (S j)))

theorem full_draw_fixed_rectangle :
    drawFixedEvent S (Finset.univ : Finset (∀ j,FixedMasks (S j)))=
      rectangle (fun j=>exactDrawCount (S j)) := by
  classical
  ext f
  simp only [drawFixedEvent,Finset.mem_filter,Finset.mem_univ,true_and,rectangle,Fintype.mem_piFinset]
  constructor
  · intro hf j
    obtain ⟨t,_,ht⟩ := Finset.mem_map.mp hf
    have he : drawMask (S j) (f j)=(t j).val := (congrFun ht j).symm
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [he,(t j).property]⟩
  · intro hf
    let t : ∀ j,FixedMasks (S j) := fun j=>⟨drawMask (S j) (f j),(Finset.mem_filter.mp (hf j)).2⟩
    exact Finset.mem_map.mpr ⟨t,Finset.mem_univ _,rfl⟩

theorem full_draw_conditioning_bound :
    Fintype.card (J→B→B)≤(Fintype.card B+1)^(Fintype.card J)*
      (drawFixedEvent S (Finset.univ : Finset (∀ j,FixedMasks (S j)))).card := by
  classical
  rw [full_draw_fixed_rectangle S]
  simp only [rectangle,Fintype.card_piFinset,Fintype.card_fun]
  have hb : (∏ _j : J,Fintype.card (B→B))≤
      ∏ j : J,(Fintype.card B+1)*(exactDrawCount (S j)).card :=
    Finset.prod_le_prod (fun j _=>exact_draw_count_fraction (S j))
  rw [Finset.prod_mul_distrib] at hb
  simpa using hb

theorem conditioning_transfer (T : Finset (∀ j,FixedMasks (S j))) :
    (permFixedEvent S T).card*Fintype.card (J→B→B) ≤
      Fintype.card (J→Equiv.Perm B)*(Fintype.card B+1)^(Fintype.card J)*(drawFixedEvent S T).card := by
  classical
  have hb:=full_draw_conditioning_bound S
  rw [draw_fixed_event_count S (Finset.univ : Finset (∀ j,FixedMasks (S j))),Finset.card_univ] at hb
  rw [perm_fixed_count S T,full_perm_fixed_count S,draw_fixed_event_count S T]
  calc
    _ ≤ (T.card*(∏ j,maskFiberCount (S j)))*
        ((Fintype.card B+1)^(Fintype.card J)*(Fintype.card (∀ j,FixedMasks (S j))*drawWeight S)) :=
      Nat.mul_le_mul_left _ hb
    _ = _ := by ac_rfl

end
end DoubleCritical.FiniteExposure
end

-- DoubleCritical.CoverageExposure
section
namespace DoubleCritical.FiniteExposure

open scoped BigOperators
open Finset

noncomputable section
local instance coverageExposurePropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

theorem one_sub_sum_le_prod {I : Type*} [DecidableEq I]
    (K : Finset I) (a : I→ℝ) (h : ∀ i∈K,0≤a i ∧ a i≤1) :
    1-(∑ i∈K,a i) ≤ ∏ i∈K,(1-a i) := by
  induction K using Finset.induction_on with
  | empty => simp
  | @insert i K hi ih =>
    have hii := h i (Finset.mem_insert_self _ _)
    have hk j hj := h j (Finset.mem_insert_of_mem hj)
    have hsum : 0≤∑ j∈K,a j := Finset.sum_nonneg (fun j hj => (hk j hj).1)
    have hnon : 0≤1-a i := by linarith
    have hmul := mul_le_mul_of_nonneg_left (ih hk) hnon
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    nlinarith [mul_nonneg hii.1 hsum]

theorem quarter_product_factor (x : ℝ) (hx : 0≤x) (hh : x≤1/2) :
    (1-x/3)^4≤1-x := by
  have h₁ : 0≤x*(1-2*x) := mul_nonneg hx (by linarith)
  have h₂ : 0≤x^3*(12-x) := mul_nonneg (pow_nonneg hx _) (by linarith)
  nlinarith

theorem uncovered_theta {I : Type*} [DecidableEq I] (K : Finset I) (a : I→ℝ)
    (h : ∀ i∈K,0≤a i ∧ a i≤35/36)
    (hs : (∑ i∈K,a i)≤10/9) : (1:ℝ)/100 ≤ ∏ i∈K,(1-a i) := by
  by_cases small : ∀ i∈K,a i≤1/2
  · have hp := one_sub_sum_le_prod K (fun i => a i/3)
      (fun i hi => ⟨by linarith [(h i hi).1],by linarith [(h i hi).2]⟩)
    have hconst : (17:ℝ)/27 ≤ ∏ i∈K,(1-a i/3) := by
      have hsum : (∑ i∈K,a i/3) = (∑ i∈K,a i)/3 := by
        simp only [div_eq_mul_inv,Finset.sum_mul]
      rw [hsum] at hp
      linarith
    have hnon : ∀ i∈K,0≤(1-a i/3)^4 := fun i hi =>
      pow_nonneg (by linarith [(h i hi).2]) _
    have hprod : (∏ i∈K,(1-a i/3)^4)≤∏ i∈K,(1-a i) :=
      Finset.prod_le_prod₀ hnon (fun i hi => quarter_product_factor _ (h i hi).1 (small i hi))
    have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤17/27) hconst 4
    rw [Finset.prod_pow] at hprod
    exact (by norm_num : (1:ℝ)/100≤(17/27)^4).trans (hpow.trans hprod)
  · push Not at small
    obtain ⟨i,hi,hl⟩ := small
    have hs' : ∑ j∈K.erase i,a j ≤ (10:ℝ)/9-1/2 := by
      rw [←Finset.sum_erase_add K a hi] at hs
      linarith
    have hp := one_sub_sum_le_prod (K.erase i) a (fun j hj =>
      ⟨(h j (Finset.mem_of_mem_erase hj)).1,
        by linarith [(h j (Finset.mem_of_mem_erase hj)).2]⟩)
    have hrest : (7:ℝ)/18≤∏ j∈K.erase i,(1-a j) := by linarith
    have hfirst : (1:ℝ)/36≤1-a i := by linarith [(h i hi).2]
    rw [← Finset.prod_erase_mul K (fun j => 1-a j) hi]
    calc
      _ ≤ ((7:ℝ)/18)*(1/36) := by norm_num
      _ ≤ _ := mul_le_mul hrest hfirst (by norm_num)
        (by linarith [hrest])

def exposedIndicator {Ω : Type*} (U : Finset Ω) (x : Ω) : ℝ :=
  if x∈U then 1 else 0

def uncoveredNumber {Ω : Type*} {N : ℕ} (U : Finset Ω) (w : Fin N→Ω) : ℝ :=
  ∑ i,exposedIndicator U (w i)

def coverageFailure {Ω : Type*} [Fintype Ω] {N : ℕ} (U : Finset Ω) (t : ℝ) :
    Finset (Fin N→Ω) :=
  Finset.univ.filter (fun w => uncoveredNumber U w≤t)

theorem uncovered_mgf {Ω : Type*} [Fintype Ω] (U : Finset Ω) (N : ℕ) :
    (∑ w : Fin N→Ω, Real.exp (-uncoveredNumber U w)) =
      ((∑ x : Ω,Real.exp (-exposedIndicator U x)))^N := by
  have he (w : Fin N→Ω) : Real.exp (-uncoveredNumber U w)=
      ∏ i,Real.exp (-exposedIndicator U (w i)) := by
    rw [uncoveredNumber,←Finset.sum_neg_distrib,Real.exp_sum]
  simp_rw [he]
  exact (Fintype.sum_pow (fun x : Ω => Real.exp (-exposedIndicator U x)) N).symm

theorem uncovered_one_mgf_bound {Ω : Type*} [Fintype Ω] (U : Finset Ω)
    (h : (Fintype.card Ω:ℝ)/100≤(U.card:ℝ)) :
    (∑ x : Ω,Real.exp (-exposedIndicator U x)) ≤
      (Fintype.card Ω:ℝ)*Real.exp (-1/200) := by
  have he : Real.exp (-1:ℝ)≤1/2 := by
    rw [Real.exp_neg,one_div]
    exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr
      (by linarith [Real.add_one_le_exp (1:ℝ)])
  have hlo : (0:ℝ)≤Fintype.card Ω := by positivity
  have hall : ∀ x : Ω,Real.exp (-exposedIndicator U x) ≤
      if x∈U then (1:ℝ)/2 else 1 := by
    intro x
    by_cases hx : x∈U
    · simpa only [exposedIndicator,ite_eq_left hx] using he
    · simp [exposedIndicator,hx]
  have hs := Finset.sum_le_sum (s:= (Finset.univ : Finset Ω)) (fun x _ => hall x)
  have hc : (∑ x : Ω,if x∈U then (1:ℝ)/2 else 1) =
      (Fintype.card Ω:ℝ)-(U.card:ℝ)/2 := by
    have hf : (Finset.univ.filter (fun x : Ω => x∈U)) = U := by
      ext x
      simp
    have hpoint (x : Ω) : (if x∈U then (1:ℝ)/2 else 1) =
        1-(if x∈U then (1:ℝ)/2 else 0) := by
      by_cases hx : x∈U
      · simp only [ite_eq_left hx]
        norm_num
      · simp only [ite_eq_right hx,sub_zero]
    simp_rw [hpoint]
    rw [Finset.sum_sub_distrib,←Finset.sum_filter,hf]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    ring
  rw [hc] at hs
  calc
    _ ≤ _ := hs
    _ ≤ (Fintype.card Ω:ℝ)*(1-1/200) := by linarith
    _ ≤ _ := by
      simpa only [neg_div] using
        mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg (x:=(1/200:ℝ))) hlo

theorem coverage_tail_count {Ω : Type*} [Fintype Ω]
    (U : Finset Ω) (N : ℕ) (t : ℝ)
    (h : (Fintype.card Ω:ℝ)/100≤(U.card:ℝ)) :
    ((coverageFailure (N:=N) U t).card:ℝ) ≤
      (Fintype.card Ω:ℝ)^N * Real.exp (t-N/200) := by
  let B := coverageFailure (N:=N) U t
  have hl (w : Fin N→Ω) (hw : w∈B) : Real.exp (-t) ≤
      Real.exp (-uncoveredNumber U w) := Real.exp_le_exp.mpr (by
        have ht := (Finset.mem_filter.mp hw).2
        linarith)
  have hm := Finset.sum_le_sum hl
  have hn : (∑ w∈B,Real.exp (-uncoveredNumber U w)) ≤
      ∑ w : Fin N→Ω,Real.exp (-uncoveredNumber U w) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ =>
      (Real.exp_pos _).le)
  have hb : (B.card:ℝ)*Real.exp (-t)≤
      ((∑ x : Ω,Real.exp (-exposedIndicator U x)))^N := by
    rw [← uncovered_mgf]
    simpa using hm.trans hn
  have hpow := pow_le_pow_left₀
    (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
    (uncovered_one_mgf_bound U h) N
  rw [mul_pow,←dcExpNat] at hpow
  apply (le_of_mul_le_mul_right (a:=Real.exp (-t)) ?_ (Real.exp_pos _))
  calc
    _ ≤ _ := hb.trans hpow
    _ = ((Fintype.card Ω:ℝ)^N*Real.exp (t-(N:ℝ)/200))*Real.exp (-t) := by
      rw [mul_assoc,←Real.exp_add]
      congr 2
      ring

end

end DoubleCritical.FiniteExposure
end

-- DoubleCritical.CoverageTailProduct
section
namespace DoubleCritical.FiniteExposure

open scoped BigOperators
noncomputable section
variable {P B : Type*} [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B]
variable (S : P→Finset B)

noncomputable def uncoveredVectors : Finset (P→B) :=
  rectangle (fun π => (S π)ᶜ)

omit [DecidableEq P] in
theorem uncovered_vector_mem (f : P→B) :
    f∈uncoveredVectors S ↔ ∀ π,f π∉S π := by
  classical
  simp only [uncoveredVectors,rectangle,Fintype.mem_piFinset,Finset.mem_compl]

omit [DecidableEq P] in
theorem uncovered_vector_card :
    (uncoveredVectors S).card=(∏ π : P,(Fintype.card B-(S π).card)) := by
  classical
  simp only [uncoveredVectors,rectangle,Fintype.card_piFinset,Finset.card_compl]

theorem uncovered_vector_fraction (hB : 0<Fintype.card B)
    (hmax : ∀ π,(S π).card*36≤35*Fintype.card B)
    (hsum : 9*(∑ π,(S π).card)≤10*Fintype.card B) :
    (Fintype.card (P→B):ℝ)/100≤(uncoveredVectors S).card := by
  classical
  have hB' : (0:ℝ)<(Fintype.card B:ℝ) := by exact_mod_cast hB
  let a (π : P) : ℝ := ((S π).card:ℝ)/(Fintype.card B:ℝ)
  have hθ := uncovered_theta (Finset.univ : Finset P) a (by
    intro π _
    refine ⟨div_nonneg (Nat.cast_nonneg _) hB'.le,?_⟩
    apply (div_le_iff₀ hB').mpr
    have h₁ : ((S π).card:ℝ)*36≤35*(Fintype.card B:ℝ) := by exact_mod_cast hmax π
    linarith) (by
      unfold a
      have hsdiv : (∑ π : P,((S π).card:ℝ)/(Fintype.card B:ℝ)) =
          (∑ π : P,((S π).card:ℝ))/(Fintype.card B:ℝ) := by
        simp only [div_eq_mul_inv,Finset.sum_mul]
      rw [hsdiv]
      apply (div_le_iff₀ hB').mpr
      have h₁ : (9:ℝ)*(∑ π,((S π).card:ℝ))≤10*(Fintype.card B:ℝ) := by
        exact_mod_cast hsum
      linarith)
  have he (π : P) : 1-a π=((Fintype.card B-(S π).card:ℕ):ℝ)/(Fintype.card B:ℝ) := by
    unfold a
    rw [Nat.cast_sub (Finset.card_le_univ _)]
    field_simp [hB'.ne']
  simp_rw [he] at hθ
  rw [Finset.prod_div_distrib,←Nat.cast_prod,Finset.prod_const,Finset.card_univ,←Nat.cast_pow,
    ←uncovered_vector_card S,←Fintype.card_fun (α:=P) (β:=B)] at hθ
  have hp : (0:ℝ)<(Fintype.card (P→B):ℝ) := by
    rw [Fintype.card_fun (α:=P) (β:=B),Nat.cast_pow]
    positivity
  have hh := (le_div_iff₀ hp).mp hθ
  linarith

variable {X : Type*} [Fintype X] [DecidableEq X] {N : ℕ}
variable (f : Fin N ↪ X)

theorem restricted_coverage_tail (t : ℝ)
    (hθ : (Fintype.card (P→B):ℝ)/100≤(uncoveredVectors S).card) :
    ((restrictionEvent f (coverageFailure (N:=N) (uncoveredVectors S) t)).card:ℝ)≤
      (Fintype.card (X→P→B):ℝ)*Real.exp (t-N/200) := by
  classical
  have hn : Fintype.card (Fin N→P→B)=Fintype.card (P→B)^N := by
    rw [Fintype.card_fun (α:=Fin N) (β:=P→B),Fintype.card_fin]
  have htotal : Fintype.card (X→P→B)=
      Fintype.card (Fin N→P→B)*restrictionMultiplicity (Ω:=P→B) f := by
    simpa only [←Nat.card_eq_fintype_card] using restriction_total_card (Ω:=P→B) f
  have htotalR : (Fintype.card (X→P→B):ℝ)=
      (Fintype.card (P→B):ℝ)^N*(restrictionMultiplicity (Ω:=P→B) f:ℝ) := by
    calc
      _ = ((Fintype.card (Fin N→P→B)*restrictionMultiplicity (Ω:=P→B) f:ℕ):ℝ) :=
        congrArg (fun k : ℕ => (k:ℝ)) htotal
      _ = _ := by rw [hn,Nat.cast_mul,Nat.cast_pow]
  rw [restriction_event_card (Ω:=P→B) f,Nat.cast_mul]
  have htail := coverage_tail_count (uncoveredVectors S) N t hθ
  calc
    _ ≤ ((Fintype.card (P→B):ℝ)^N*Real.exp (t-N/200))*
        (restrictionMultiplicity (Ω:=P→B) f:ℝ) :=
      mul_le_mul_of_nonneg_right htail (Nat.cast_nonneg _)
    _ = ((Fintype.card (P→B):ℝ)^N*(restrictionMultiplicity (Ω:=P→B) f:ℝ))*
        Real.exp (t-N/200) := by ring
    _ = _ := congrArg (fun z : ℝ => z*Real.exp (t-N/200)) htotalR.symm

end
end DoubleCritical.FiniteExposure
end

-- DoubleCritical.CoverageSelectedNames
section
namespace DoubleCritical.SpecialForms
open IncidencePlane
open scoped BigOperators
universe u
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]
variable {m d : ℕ}

omit [Field E] [Fintype E] in
noncomputable def selectedNames (I : Finset (Phases (Block E m) d × BinName (3^(d-1)))) (π : Phases (Block E m) d) : Finset (BinName (3^(d-1))) := by
  classical
  exact Finset.univ.filter (fun n : BinName (3^(d-1)) => (π,n)∈I)

omit [Field E] [Fintype E] [DecidableEq E] in
theorem selected_name_mem (I : Finset (Phases (Block E m) d × BinName (3^(d-1)))) (π : (Phases (Block E m) d)) (n : (BinName (3^(d-1)))) : n∈selectedNames I π ↔ (π,n)∈I := by
  classical
  simp [selectedNames]

omit [Field E] [Fintype E] in
theorem selected_names_card (I : Finset (Phases (Block E m) d × BinName (3^(d-1)))) (π : (Phases (Block E m) d)) :
    (selectedNames I π).card=(I.filter (fun i=>i.1=π)).card := by
  classical
  let e : (BinName (3^(d-1))) ↪ (Phases (Block E m) d)×(BinName (3^(d-1))) := ⟨fun n=>(π,n),fun _ _ he=>congrArg (fun v : (Phases (Block E m) d)×(BinName (3^(d-1))) => v.2) he⟩
  have he : (selectedNames I π).map e=I.filter (fun i=>i.1=π) := by
    ext i
    constructor
    · intro hi
      obtain ⟨n,hn,rfl⟩ := Finset.mem_map.mp hi
      exact Finset.mem_filter.mpr ⟨(selected_name_mem I π n).mp hn,rfl⟩
    · intro hi
      obtain ⟨hm,he⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_map.mpr ⟨i.2,(selected_name_mem I π i.2).mpr (by rwa [←he]),Prod.ext he.symm rfl⟩
  rw [←he,Finset.card_map]

omit [Field E] in
theorem selected_name_sum (I : Finset (Phases (Block E m) d × BinName (3^(d-1)))) : (∑ π : (Phases (Block E m) d),(selectedNames I π).card)=I.card := by
  classical
  simp_rw [selected_names_card]
  rw [Finset.sum_card_fiberwise_eq_card_filter I (Finset.univ : Finset (Phases (Block E m) d)) (fun i : (Phases (Block E m) d)×(BinName (3^(d-1))) => i.1)]
  simp

omit [Field E] [Fintype E] in
noncomputable abbrev selectedFamily (I : Finset (Phases (Block E m) d × BinName (3^(d-1)))) (j : ((Phases (Block E m) d)×Fin m)) : Finset (BinName (3^(d-1))) := selectedNames I j.1

end DoubleCritical.SpecialForms
end

-- DoubleCritical.CoverageActualMasks
section
namespace DoubleCritical.SpecialForms
open IncidencePlane FiniteExposure
open scoped BigOperators
universe u
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]
variable {m d : ℕ}

omit [Field E] in
theorem actual_name_fraction (I : Finset (Phases (Block E m) d × BinName (3^(d-1)))) (hI : I.card≤10*3^(d-1))
    (hphase : ∀ π : (Phases (Block E m) d),4*(I.filter (fun i=>i.1=π)).card+3^(d-1)≤4*(9*3^(d-1))) :
    (@Fintype.card (Phases (Block E m) d → BinName (3^(d-1)))
      (@Pi.instFintype (Phases (Block E m) d) (fun _ => BinName (3^(d-1)))
        inferInstance inferInstance (fun _ => inferInstance)) : ℝ)/100≤(uncoveredVectors (show (Phases (Block E m) d) → Finset (BinName (3^(d-1))) from selectedNames I)).card := by
  classical
  have hs : Fintype.card (BinName (3^(d-1)))=9*3^(d-1) := by simp [BinName,Fintype.card_prod]
  apply uncovered_vector_fraction (show (Phases (Block E m) d) → Finset (BinName (3^(d-1))) from selectedNames I) (by rw [hs]; positivity)
  · intro π
    rw [selected_names_card,hs]
    have he:=hphase π
    omega
  · rw [selected_name_sum,hs]; omega

omit [Field E] in
noncomputable def uncoveredMasks (hd : 1≤d) (T : (Phases (Block E m) d × Fin m) → Finset (BinName (3^(d-1)))) : Finset (Fin m×TernaryWord d) := by
  classical
  exact Finset.univ.filter (fun z=>∀ π : (Phases (Block E m) d),wordPosition (d:=d) hd z.2∉T (π,z.1))

omit [Field E] in
noncomputable def coverageMaskBad (hd : 1≤d) (I : Finset (Phases (Block E m) d × BinName (3^(d-1)))) : Finset (∀ _j : Phases (Block E m) d × Fin m,FixedMasks (selectedFamily I _j)) := by
  classical
  exact Finset.univ.filter (fun t=>(uncoveredMasks hd (fun j=>(t j).val)).card≤2000*3^(d-1))

omit [Field E] in
noncomputable def groupCurry : GroupSamples E m d ≃ (((Phases (Block E m) d)×Fin m)→Equiv.Perm (BinName (3^(d-1)))) where
  toFun σ:=fun j=>σ j.1 j.2
  invFun τ:=fun π c=>τ (π,c)
  left_inv σ:=rfl
  right_inv τ:=by funext j; cases j; rfl

open scoped Classical in
omit [Field E] [DecidableEq E] in
theorem rep_uncovered_mask (hd : 1≤d) (I : Finset (Phases (Block E m) d × BinName (3^(d-1)))) (τ : GroupSamples E m d) :
    repUncovered (hd:=hd) (I:=I) τ = uncoveredMasks hd (fun j=>pullbackMask (selectedFamily I j) (groupCurry τ j)) := by
  apply Finset.ext
  intro z
  have hrep : z ∈ repUncovered (hd:=hd) (I:=I) τ ↔
      ∀ π : (Phases (Block E m) d), (π,extendedName hd τ π z.1 z.2)∉I := by
    simp only [repUncovered,Finset.mem_filter,Finset.mem_univ,true_and]
  have hmask : z ∈ uncoveredMasks hd (fun j=>pullbackMask (selectedFamily I j) (groupCurry τ j)) ↔
      ∀ π : (Phases (Block E m) d), wordPosition (d:=d) hd z.2∉pullbackMask (selectedFamily I (π,z.1)) (groupCurry τ (π,z.1)) := by
    simp only [uncoveredMasks,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [hrep,hmask]
  constructor
  · intro hz π hn
    have he := (mem_pullbackMask (selectedFamily I (π,z.1)) (groupCurry τ (π,z.1)) (wordPosition (d:=d) hd z.2)).mp hn
    change extendedName hd τ π z.1 z.2∈selectedNames I π at he
    exact hz π ((selected_name_mem I π _).mp he)
  · intro hz π hn
    apply hz π
    apply (mem_pullbackMask (selectedFamily I (π,z.1)) (groupCurry τ (π,z.1)) (wordPosition (d:=d) hd z.2)).mpr
    change extendedName hd τ π z.1 z.2∈selectedNames I π
    exact (selected_name_mem I π _).mpr hn

open scoped Classical in
omit [Field E] [DecidableEq E] in
theorem rep_bad_count (hd : 1≤d) (I : Finset (Phases (Block E m) d × BinName (3^(d-1)))) (τ : GroupSamples E m d) :
    (repUncovered (hd:=hd) (I:=I) τ).card≤2000*3^(d-1) ↔
      groupCurry τ∈(permFixedEvent (show ((Phases (Block E m) d)×Fin m)→Finset (BinName (3^(d-1))) from selectedFamily I) (coverageMaskBad hd I) : Finset (((Phases (Block E m) d)×Fin m)→Equiv.Perm (BinName (3^(d-1))))) := by
  rw [rep_uncovered_mask]
  simp only [permFixedEvent,coverageMaskBad,Finset.mem_filter,Finset.mem_univ,true_and,fixedMaskFamily,fixedMask]

omit [Field E] in

noncomputable def coverageDrawBad (hd : 1≤d) (I : Finset (Phases (Block E m) d × BinName (3^(d-1)))) : Finset ((Phases (Block E m) d × Fin m) → BinName (3^(d-1)) → BinName (3^(d-1))) := by
  classical
  exact Finset.univ.filter (fun f=>(uncoveredMasks hd (drawMaskFamily (selectedFamily I) f)).card≤2000*3^(d-1))

open scoped Classical in
omit [Field E] [DecidableEq E] in
theorem fixed_draw_subset_coverage (hd : 1≤d) (I : Finset (Phases (Block E m) d × BinName (3^(d-1)))) :
    (drawFixedEvent (show ((Phases (Block E m) d)×Fin m)→Finset (BinName (3^(d-1))) from selectedFamily I) (coverageMaskBad hd I) : Finset (((Phases (Block E m) d)×Fin m)→(BinName (3^(d-1)))→(BinName (3^(d-1)))))⊆coverageDrawBad hd I := by
  intro f hf
  simp only [drawFixedEvent,Finset.mem_filter,Finset.mem_univ,true_and] at hf
  obtain ⟨t,ht,he⟩ := Finset.mem_map.mp hf
  simp only [coverageDrawBad,Finset.mem_filter,Finset.mem_univ,true_and]
  change (fun j => (t j).val) = drawMaskFamily (selectedFamily I) f at he
  rw [←he]
  simpa only [coverageMaskBad,Finset.mem_filter,Finset.mem_univ,true_and] using ht

end DoubleCritical.SpecialForms
end

-- DoubleCritical.CoverageActualTail
section
namespace DoubleCritical.SpecialForms
open IncidencePlane FiniteExposure
open scoped BigOperators
universe u
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]
variable {m d : ℕ}

def drawTranspose : (((Phases (Block E m) d)×Fin m)→(BinName (3^(d-1)))→(BinName (3^(d-1)))) ≃ ((Fin m×(BinName (3^(d-1))))→(Phases (Block E m) d)→(BinName (3^(d-1)))) where
  toFun f := fun x π=>f (π,x.1) x.2
  invFun g := fun j b=>g (j.2,b) j.1
  left_inv f:=by funext j b; cases j; rfl
  right_inv g:=by funext x π; cases x; rfl

noncomputable def coveragePosEmbedding (hd : 1≤d) : (Fin m×TernaryWord d)↪(Fin m×(BinName (3^(d-1)))) :=
  ⟨fun z=>(z.1,wordPosition (d:=d) hd z.2),fun _x _y he=>
    Prod.ext (congrArg (fun v : (Fin m×(BinName (3^(d-1)))) => v.1) he)
      ((wordPosition (d:=d) hd).injective (congrArg (fun v : (Fin m×(BinName (3^(d-1)))) => v.2) he))⟩

noncomputable def coverageIndex (hd : 1≤d) : Fin (Fintype.card (Fin m×TernaryWord d)) ↪ (Fin m×(BinName (3^(d-1)))) :=
  (Fintype.equivFin (Fin m×TernaryWord d)).symm.toEmbedding.trans (coveragePosEmbedding hd)

omit [Field E] [DecidableEq E] in

theorem draw_uncovered_number (hd : 1≤d) (I : Finset (Phases (Block E m) d × BinName (3^(d-1)))) (g : ((Phases (Block E m) d)×Fin m)→(BinName (3^(d-1)))→(BinName (3^(d-1)))) :
    uncoveredNumber (uncoveredVectors (selectedNames I))
      (restrictFunction (coverageIndex hd) (drawTranspose g))=
      ((uncoveredMasks hd (drawMaskFamily (selectedFamily I) g)).card:ℝ) := by
  classical
  rw [uncoveredNumber,uncoveredMasks,Finset.natCast_card_filter]
  apply Fintype.sum_equiv (Fintype.equivFin (Fin m×TernaryWord d)).symm
  intro i
  unfold exposedIndicator
  have he : restrictFunction (coverageIndex hd) (drawTranspose g) i∈uncoveredVectors (selectedNames I) ↔
      ∀ π : (Phases (Block E m) d),wordPosition (d:=d) hd ((Fintype.equivFin (Fin m×TernaryWord d)).symm i).2∉
        drawMaskFamily (selectedFamily I) g (π,((Fintype.equivFin (Fin m×TernaryWord d)).symm i).1) := by
    rw [uncovered_vector_mem]
    simp only [restrictFunction,coverageIndex,coveragePosEmbedding,Function.Embedding.trans_apply,
      Function.Embedding.coeFn_mk,drawTranspose,drawMaskFamily,mem_drawMask,selectedFamily]
    rfl
  simp [he]

omit [Field E] in
theorem actual_draw_tail (hd : 1≤d) (I : Finset (Phases (Block E m) d × BinName (3^(d-1)))) (hI : I.card≤10*3^(d-1))
    (hphase : ∀ π,4*(I.filter (fun i=>i.1=π)).card+3^(d-1)≤4*(9*3^(d-1))) :
    ((coverageDrawBad hd I).card:ℝ)≤
      (@Fintype.card (((Phases (Block E m) d)×Fin m)→(BinName (3^(d-1)))→(BinName (3^(d-1))))
        (@Pi.instFintype (Phases (Block E m) d × Fin m)
          (fun _ => BinName (3^(d-1)) → BinName (3^(d-1))) (Classical.decEq (Phases (Block E m) d × Fin m)) inferInstance
          (fun _ => @Pi.instFintype (BinName (3^(d-1))) (fun _ => BinName (3^(d-1)))
            inferInstance inferInstance (fun _ => inferInstance))) : ℝ)*Real.exp (((2000*3^(d-1):ℕ):ℝ)-
        ((3*3^(d-1)*m:ℕ):ℝ)/200) := by
  classical
  let drawVectorF : Fintype ((Phases (Block E m) d)→(BinName (3^(d-1)))) := @Pi.instFintype (Phases (Block E m) d)
    (fun _ => BinName (3^(d-1))) inferInstance inferInstance (fun _ => inferInstance)
  let T : Finset (Fin (Fintype.card (Fin m×TernaryWord d)) → (Phases (Block E m) d) → (BinName (3^(d-1)))) :=
    coverageFailure (N:=Fintype.card (Fin m×TernaryWord d)) (uncoveredVectors (selectedNames I)) (2000*3^(d-1):ℕ)
  have hsub : (coverageDrawBad hd I).map (drawTranspose (E:=E) (m:=m) (d:=d)).toEmbedding⊆
      restrictionEvent (coverageIndex hd) T := by
    intro f hf
    obtain ⟨g,hg,rfl⟩ := Finset.mem_map.mp hf
    change drawTranspose g∈restrictionEvent (coverageIndex hd) T
    have hT : restrictFunction (coverageIndex hd) (drawTranspose g)∈T := by
      change _∈coverageFailure (N:=Fintype.card (Fin m×TernaryWord d)) (uncoveredVectors (selectedNames I)) (2000*3^(d-1):ℕ)
      simp only [coverageFailure,Finset.mem_filter,Finset.mem_univ,true_and]
      rw [draw_uncovered_number]
      simp only [coverageDrawBad,Finset.mem_filter,Finset.mem_univ,true_and] at hg
      exact_mod_cast hg
    simp only [restrictionEvent,Finset.mem_filter,Finset.mem_univ,true_and]
    exact hT
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_map] at hcard
  have htail := restricted_coverage_tail (selectedNames I) (show Fin (Fintype.card (Fin m×TernaryWord d)) ↪ (Fin m×(BinName (3^(d-1)))) from coverageIndex (m:=m) hd)
    (2000*3^(d-1):ℕ) (actual_name_fraction I hI hphase)
  have hN : Fintype.card (Fin m×TernaryWord d)=3*3^(d-1)*m := by
    rw [Fintype.card_prod,Fintype.card_fin,ternary_word_card (d:=d) hd,Nat.mul_comm]
  calc
    _ ≤ ((restrictionEvent (coverageIndex hd) T).card:ℝ) := by exact_mod_cast hcard
    _ ≤ (Fintype.card ((Fin m×(BinName (3^(d-1))))→(Phases (Block E m) d)→(BinName (3^(d-1)))):ℝ)*Real.exp
        (((2000*3^(d-1):ℕ):ℝ)-(Fintype.card (Fin m×TernaryWord d):ℝ)/200) := htail
    _ = _ := by rw [hN,←Fintype.card_congr (drawTranspose (E:=E) (m:=m) (d:=d))]

end DoubleCritical.SpecialForms
end

-- DoubleCritical.CoverageActualConditioning
section
namespace DoubleCritical.SpecialForms
open IncidencePlane FiniteExposure
open scoped BigOperators
universe u
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]
variable {m d q half h : ℕ}
variable (hc : Fintype.card E=2*half) (hroom : (6*d+3)*3*q≤half)
variable {b₀ : Block E m} {M : Finset (TernaryWord d)}
variable {C : Finset (Finset (TernaryWord d))}
variable (A : SpecialSetCertificate b₀ M C h) (hd : 1≤d)
variable (G : SimpleGraph (TernaryWord d))
variable (hclique : ∀ S∈C,∀ x∈S,∀ y∈S,x≠y → G.Adj x y)

noncomputable def listCoverageFactor : ℝ :=
    ((Fintype.card (BinName (3^(d-1)))+1:ℕ):ℝ)^(Fintype.card ((Phases (Block E m) d)×Fin m))*
      Real.exp (((2000*3^(d-1):ℕ):ℝ)-((3*3^(d-1)*m:ℕ):ℝ)/200)

noncomputable local instance conditioningPermsFintype : Fintype ((((Phases (Block E m) d)×Fin m)→Equiv.Perm (BinName (3^(d-1))))) := by
  classical
  exact @Pi.instFintype (Phases (Block E m) d × Fin m)
    (fun _ => Equiv.Perm (BinName (3^(d-1)))) inferInstance inferInstance
    (fun _ => @Equiv.instFintype (BinName (3^(d-1))) (BinName (3^(d-1)))
      inferInstance inferInstance inferInstance inferInstance)

open scoped Classical in
omit [Field E] in
theorem representative_mask_bound (hd : 1≤d)
    (I : Finset (Phases (Block E m) d × BinName (3^(d-1)))) (hI : I.card≤10*3^(d-1))
    (hphase : ∀ π,4*(I.filter (fun i=>i.1=π)).card+3^(d-1)≤4*(9*3^(d-1))) :
    ((permFixedEvent (selectedFamily I) (coverageMaskBad hd I)).card:ℝ)≤
      (Fintype.card ((((Phases (Block E m) d)×Fin m)→Equiv.Perm (BinName (3^(d-1))))):ℝ)*listCoverageFactor (E:=E) (m:=m) (d:=d) := by
  classical
  let drawF : Fintype (((Phases (Block E m) d)×Fin m)→(BinName (3^(d-1)))→(BinName (3^(d-1)))) :=
    @Pi.instFintype (Phases (Block E m) d × Fin m)
      (fun _ => BinName (3^(d-1)) → BinName (3^(d-1)))
      (Classical.decEq (Phases (Block E m) d × Fin m)) inferInstance
      (fun _ => @Pi.instFintype (BinName (3^(d-1))) (fun _ => BinName (3^(d-1)))
        inferInstance inferInstance (fun _ => inferInstance))
  let S : ((Phases (Block E m) d)×Fin m)→Finset (BinName (3^(d-1))) := selectedFamily I
  let T := coverageMaskBad hd I
  have hc' := conditioning_transfer S T
  have hs := Finset.card_le_card (fixed_draw_subset_coverage hd I)
  have ht := actual_draw_tail hd I hI hphase
  have hp : (0:ℝ)<(Fintype.card (((Phases (Block E m) d)×Fin m)→(BinName (3^(d-1)))→(BinName (3^(d-1)))):ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty (((Phases (Block E m) d)×Fin m)→(BinName (3^(d-1)))→(BinName (3^(d-1)))) from ⟨fun _ x=>x⟩)
  apply (le_of_mul_le_mul_right (a:=(Fintype.card (((Phases (Block E m) d)×Fin m)→(BinName (3^(d-1)))→(BinName (3^(d-1)))):ℝ)) ?_ hp)
  calc
    _ ≤ (Fintype.card ((((Phases (Block E m) d)×Fin m)→Equiv.Perm (BinName (3^(d-1))))):ℝ)*((Fintype.card (BinName (3^(d-1)))+1:ℕ):ℝ)^(Fintype.card ((Phases (Block E m) d)×Fin m))*
          ((drawFixedEvent S T).card:ℝ) := by exact_mod_cast hc'
    _ ≤ (Fintype.card ((((Phases (Block E m) d)×Fin m)→Equiv.Perm (BinName (3^(d-1))))):ℝ)*((Fintype.card (BinName (3^(d-1)))+1:ℕ):ℝ)^(Fintype.card ((Phases (Block E m) d)×Fin m))*
          ((coverageDrawBad hd I).card:ℝ) := by
          apply mul_le_mul_of_nonneg_left (by exact_mod_cast hs); positivity
    _ ≤ (Fintype.card ((((Phases (Block E m) d)×Fin m)→Equiv.Perm (BinName (3^(d-1))))):ℝ)*((Fintype.card (BinName (3^(d-1)))+1:ℕ):ℝ)^(Fintype.card ((Phases (Block E m) d)×Fin m))*
          ((Fintype.card (((Phases (Block E m) d)×Fin m)→(BinName (3^(d-1)))→(BinName (3^(d-1)))):ℝ)*Real.exp (((2000*3^(d-1):ℕ):ℝ)-((3*3^(d-1)*m:ℕ):ℝ)/200)) := by
          apply mul_le_mul_of_nonneg_left ht; positivity
    _ = _ := by unfold listCoverageFactor; ring

abbrev CoverageHistory := LocalSamples A × TypeSamples E m

noncomputable local instance conditioningHistoryFintype : Fintype (CoverageHistory A) := by
  classical
  exact @Fintype.ofInjective (CoverageHistory A) (PhaseSamples A) (phaseSamplesFintype A)
    (fun z => ((fun _ _ => Equiv.refl _),z))
    (by intro x y he; exact congrArg (fun ω : PhaseSamples A => ω.2) he)

noncomputable def coverageSampleEquiv : (PhaseSamples A) ≃ (CoverageHistory A × ((((Phases (Block E m) d)×Fin m)→Equiv.Perm (BinName (3^(d-1)))))) where
  toFun ω := (ω.2,groupCurry (coveragePermEquiv (hc:=hc) (hroom:=hroom) (A:=A) (hd:=hd) ω.2.1 ω.1))
  invFun z := ((coveragePermEquiv (hc:=hc) (hroom:=hroom) (A:=A) (hd:=hd) z.1.1).symm (groupCurry.symm z.2),z.1)
  left_inv ω := by
    let f := coveragePermEquiv (hc:=hc) (hroom:=hroom) (A:=A) (hd:=hd) ω.2.1
    let c := groupCurry (E:=E) (m:=m) (d:=d)
    change ((f.symm (c.symm (c (f ω.1))),ω.2) : (PhaseSamples A))=ω
    refine Prod.ext ?_ ?_
    · change f.symm (c.symm (c (f ω.1)))=ω.1
      rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    · rfl
  right_inv z := by
    let f := coveragePermEquiv (hc:=hc) (hroom:=hroom) (A:=A) (hd:=hd) z.1.1
    let c := groupCurry (E:=E) (m:=m) (d:=d)
    change ((z.1,c (f (f.symm (c.symm z.2)))) : CoverageHistory A × ((((Phases (Block E m) d)×Fin m)→Equiv.Perm (BinName (3^(d-1))))))=z
    refine Prod.ext ?_ ?_
    · rfl
    · change c (f (f.symm (c.symm z.2)))=z.2
      rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]

noncomputable def fixedCoverageBad (I : Finset (Phases (Block E m) d × BinName (3^(d-1)))) : Finset (PhaseSamples A) := by
  classical
  exact Finset.univ.filter (fun ω=>
    (Finset.univ \ (sampleGraph A hc hroom hd G hclique ω).unionBins I).card≤2000*3^(d-1))

open scoped Classical in
theorem fixed_coverage_image_subset (I : Finset (Phases (Block E m) d × BinName (3^(d-1)))) :
    (fixedCoverageBad hc hroom A hd G hclique I).map (coverageSampleEquiv hc hroom A hd).toEmbedding⊆
      (Finset.univ : Finset (CoverageHistory A)) ×ˢ
        (permFixedEvent (show ((Phases (Block E m) d)×Fin m)→Finset (BinName (3^(d-1))) from selectedFamily I) (coverageMaskBad hd I) : Finset ((((Phases (Block E m) d)×Fin m)→Equiv.Perm (BinName (3^(d-1)))))) := by
  classical
  intro z hz
  obtain ⟨ω,hω,rfl⟩ := Finset.mem_map.mp hz
  have hω' : (Finset.univ \ (sampleGraph A hc hroom hd G hclique ω).unionBins I).card≤2000*3^(d-1) := by
    simpa only [fixedCoverageBad,Finset.mem_filter,Finset.mem_univ,true_and] using hω
  have hr := (representative_uncovered_count (hc:=hc) (hroom:=hroom) (A:=A) (hd:=hd)
    (G:=G) (hclique:=hclique) (I:=I) ω).trans hω'
  exact Finset.mem_product.mpr ⟨Finset.mem_univ _,(rep_bad_count hd I
    (coveragePermEquiv (hc:=hc) (hroom:=hroom) (A:=A) (hd:=hd) ω.2.1 ω.1)).mp hr⟩

theorem fixed_coverage_bound (I : Finset (Phases (Block E m) d × BinName (3^(d-1)))) (hI : I.card≤10*3^(d-1))
    (hphase : ∀ π,4*(I.filter (fun i=>i.1=π)).card+3^(d-1)≤4*(9*3^(d-1))) :
    ((fixedCoverageBad hc hroom A hd G hclique I).card:ℝ)≤
      (Fintype.card (PhaseSamples A):ℝ)*listCoverageFactor (E:=E) (m:=m) (d:=d) := by
  classical
  have hsub := Finset.card_le_card (fixed_coverage_image_subset hc hroom A hd G hclique I)
  rw [Finset.card_map,Finset.card_product,Finset.card_univ] at hsub
  have hb := representative_mask_bound hd I hI hphase
  have hΩ : Fintype.card (PhaseSamples A)=Fintype.card (CoverageHistory A)*Fintype.card ((((Phases (Block E m) d)×Fin m)→Equiv.Perm (BinName (3^(d-1))))) := by
    calc
      _ = Fintype.card (CoverageHistory A × ((((Phases (Block E m) d)×Fin m)→Equiv.Perm (BinName (3^(d-1)))))) := Fintype.card_congr (coverageSampleEquiv hc hroom A hd)
      _ = _ := Fintype.card_prod (CoverageHistory A) ((((Phases (Block E m) d)×Fin m)→Equiv.Perm (BinName (3^(d-1)))))
  rw [hΩ,Nat.cast_mul,mul_assoc]
  calc
    _ ≤ (Fintype.card (CoverageHistory A):ℝ)*((permFixedEvent (selectedFamily I) (coverageMaskBad hd I)).card:ℝ) :=
      by exact_mod_cast hsub
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)

end DoubleCritical.SpecialForms
end

-- DoubleCritical.FiniteSmallSets
section
namespace DoubleCritical.FiniteExposure

noncomputable section
variable {α : Type*} [Fintype α] [DecidableEq α]

def smallSets (u : ℕ) : Finset (Finset α) :=
  (Finset.univ : Finset α).powerset.filter (fun S=>S.card≤u)

omit [DecidableEq α] in
theorem mem_smallSets (S : Finset α) (u : ℕ) : S∈smallSets u ↔ S.card≤u := by
  simp [smallSets]

def insertOrSkip (a : Option α) (S : Finset α) : Finset α :=
  match a with
  | none=>S
  | some x=>insert x S

theorem smallSets_step (u : ℕ) :
    (smallSets (α:=α) (u+1))⊆
      ((Finset.univ : Finset (Option α)) ×ˢ smallSets u).image
        (fun x=>insertOrSkip x.1 x.2) := by
  intro S hS
  have hcard := (mem_smallSets S (u+1)).mp hS
  by_cases hz : S=∅
  · subst S
    exact Finset.mem_image.mpr ⟨(none,∅),Finset.mem_product.mpr
      ⟨Finset.mem_univ _,(mem_smallSets ∅ u).mpr (by simp)⟩,rfl⟩
  · obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr hz
    have he : (S.erase a).card≤u := by
      rw [Finset.card_erase_of_mem ha]
      omega
    exact Finset.mem_image.mpr ⟨(some a,S.erase a),Finset.mem_product.mpr
      ⟨Finset.mem_univ _,(mem_smallSets _ _).mpr he⟩,Finset.insert_erase ha⟩

theorem smallSets_card_le (u : ℕ) :
    (smallSets (α:=α) u).card≤(1+Fintype.card α)^u := by
  induction u with
  | zero =>
    have he : smallSets (α:=α) 0 = {∅} := by
      ext S
      rw [mem_smallSets,Finset.mem_singleton]
      simp
    simp [he]
  | succ u ih =>
    calc
      _ ≤ (((Finset.univ : Finset (Option α)) ×ˢ smallSets u).image
        (fun x=>insertOrSkip x.1 x.2)).card := Finset.card_le_card (smallSets_step u)
      _ ≤ ((Finset.univ : Finset (Option α)) ×ˢ smallSets u).card := Finset.card_image_le
      _ = (1+Fintype.card α)*(smallSets (α:=α) u).card := by
        rw [Finset.card_product,Finset.card_univ,Fintype.card_option,Nat.add_comm 1]
      _ ≤ (1+Fintype.card α)*(1+Fintype.card α)^u := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ']

end
end DoubleCritical.FiniteExposure
end

-- DoubleCritical.CoverageListUnion
section
namespace DoubleCritical.SpecialForms
open IncidencePlane FiniteExposure ExplicitConstants
open scoped BigOperators
universe u
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]
variable {m d q half h : ℕ}
variable (hc : Fintype.card E=2*half) (hroom : (6*d+3)*3*q≤half)
variable {b₀ : Block E m} {M : Finset (TernaryWord d)}
variable {C : Finset (Finset (TernaryWord d))}
variable (A : SpecialSetCertificate b₀ M C h) (hd : 1≤d)
variable (G : SimpleGraph (TernaryWord d))
variable (hclique : ∀ S∈C,∀ x∈S,∀ y∈S,x≠y → G.Adj x y)

noncomputable def coverageLists : Finset (Finset ((Phases (Block E m) d)×(BinName (3^(d-1))))) := by
  classical
  exact (smallSets (10*3^(d-1))).filter (fun I=>∀ π : (Phases (Block E m) d),
    4*(I.filter (fun i=>i.1=π)).card+3^(d-1)≤4*(9*3^(d-1)))

omit [Field E] in
theorem coverage_lists_card :
    (coverageLists (E:=E) (m:=m) (d:=d)).card≤
      (1+Fintype.card (Phases (Block E m) d)*Fintype.card (BinName (3^(d-1))))^(10*3^(d-1)) := by
  classical
  exact (Finset.card_filter_le _ _).trans (by
    rw [←Fintype.card_prod]
    exact smallSets_card_le (10*3^(d-1)))

open scoped Classical in
theorem actual_coverage_subset_lists :
    badSets hc hroom A hd G hclique 3⊆
      (coverageLists (E:=E) (m:=m) (d:=d)).biUnion
        (fixedCoverageBad hc hroom A hd G hclique) := by
  classical
  intro ω hω
  have he : badEvent hc hroom A hd G hclique (3 : Fin 5) ω := by
    simpa only [badSets,Finset.mem_filter,Finset.mem_univ,true_and] using hω
  change badCoverage hc hroom A hd G hclique ω at he
  obtain ⟨I,hI,hu,hphase⟩:=he
  have hlist : I∈coverageLists (E:=E) (m:=m) (d:=d) := by
    simp only [coverageLists,Finset.mem_filter]
    exact ⟨(mem_smallSets _ _).mpr hI,hphase⟩
  have hfixed : ω∈fixedCoverageBad hc hroom A hd G hclique I := by
    simpa only [fixedCoverageBad,Finset.mem_filter,Finset.mem_univ,true_and] using hu
  exact Finset.mem_biUnion.mpr ⟨I,hlist,hfixed⟩

theorem actual_bad_coverage_bound :
    ((badSets hc hroom A hd G hclique 3).card:ℝ) ≤
      (Fintype.card (PhaseSamples A):ℝ)*(((1+Fintype.card (Phases (Block E m) d)*Fintype.card (BinName (3^(d-1))):ℕ):ℝ)^(10*3^(d-1)))*
        listCoverageFactor (E:=E) (m:=m) (d:=d) := by
  classical
  let K := coverageLists (E:=E) (m:=m) (d:=d)
  let f := listCoverageFactor (E:=E) (m:=m) (d:=d)
  have hf : 0≤f := by unfold f listCoverageFactor; positivity
  have hcard := (Finset.card_le_card (actual_coverage_subset_lists hc hroom A hd G hclique)).trans Finset.card_biUnion_le
  calc
    _ ≤ ∑ I∈K,((fixedCoverageBad hc hroom A hd G hclique I).card:ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ _I∈K,(Fintype.card (PhaseSamples A):ℝ)*f := by
      apply Finset.sum_le_sum
      intro I hI
      have hI' : I∈smallSets (10*3^(d-1)) ∧ ∀ π : (Phases (Block E m) d),
          4*(I.filter (fun i=>i.1=π)).card+3^(d-1)≤4*(9*3^(d-1)) := by
        simpa only [K,coverageLists,Finset.mem_filter] using hI
      exact fixed_coverage_bound hc hroom A hd G hclique I
        ((mem_smallSets _ _).mp hI'.1) hI'.2
    _ = (K.card:ℝ)*((Fintype.card (PhaseSamples A):ℝ)*f) := by simp
    _ ≤ ((1+Fintype.card (Phases (Block E m) d)*Fintype.card (BinName (3^(d-1))):ℕ):ℝ)^(10*3^(d-1))*((Fintype.card (PhaseSamples A):ℝ)*f) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (coverage_lists_card (E:=E) (m:=m) (d:=d)))
        (mul_nonneg (Nat.cast_nonneg _) hf)
    _ = _ := by unfold f; ring

theorem actual_bad_coverage_small96 (hP : Fintype.card (Phases (Block E m) d)=P96) (hB : Fintype.card (BinName (3^(d-1)))=s96)
    (hm : m=M96) (hd96 : d=96) :
    16*(badSets hc hroom A hd G hclique 3).card≤Fintype.card (PhaseSamples A) := by
  have h := actual_bad_coverage_bound hc hroom A hd G hclique
  have hp : 3^(d-1)=p96 := by rw [hd96]; rfl
  have hJ : Fintype.card ((Phases (Block E m) d)×Fin m)=M96*P96 := by
    rw [Fintype.card_prod,Fintype.card_fin,hP,hm,Nat.mul_comm]
  have hf : listCoverageFactor (E:=E) (m:=m) (d:=d)=
      ((s96+1:ℕ):ℝ)^(M96*P96)*Real.exp (2000*(p96:ℝ)-3*(p96:ℝ)*(M96:ℝ)/200) := by
    rw [listCoverageFactor,hB,hJ,hp,hm]
    push_cast
    rfl
  rw [hP,hB,hp,hf,Nat.mul_comm P96 s96,mul_assoc] at h
  have hn : 0≤(Fintype.card (PhaseSamples A):ℝ) := Nat.cast_nonneg _
  have hb := mul_le_mul_of_nonneg_left appendixA_bound12_real.le hn
  have he : ((badSets hc hroom A hd G hclique 3).card:ℝ)≤(Fintype.card (PhaseSamples A):ℝ)/16 := by
    exact h.trans (by simpa only [mul_assoc,div_eq_mul_inv,mul_one,one_mul] using hb)
  have he' : (16:ℝ)*((badSets hc hroom A hd G hclique 3).card:ℝ)≤Fintype.card (PhaseSamples A) := by linarith
  exact_mod_cast he'

end DoubleCritical.SpecialForms
end

-- DoubleCritical.CoverageActualNumeric
section
namespace DoubleCritical.SpecialForms
open IncidencePlane FiniteExposure DoubleCritical.ExplicitGrowth DoubleCritical.ExplicitConstants
open scoped BigOperators
universe u
variable {E : Type u} [Fintype E]
variable {m d : ℕ}

theorem actual_general_name_count : Fintype.card (BinName (3^(d-1)))=sGeneral d := by
  simp [BinName,sGeneral,pGeneral,Fintype.card_prod]

theorem actual_general_phase_count (hD : Fintype.card E=DGeneral d) (hm : m=MGeneral d) :
    Fintype.card (Phases (Block E m) d)=PGeneral d := by
  have hK : Fintype.card (Block E m) = mGeneral d := by
    rw [block_card (E:=E) m,hD,hm]
    unfold mGeneral
    ac_rfl
  change Fintype.card (Block E m × TernaryLevel d) = PGeneral d
  rw [Fintype.card_prod,phase_count_per_root,hK]
  unfold PGeneral fGeneral
  ac_rfl

variable [Field E] [DecidableEq E]
variable {q half h : ℕ}
variable (hc : Fintype.card E=2*half) (hroom : (6*d+3)*3*q≤half)
variable {b₀ : Block E m} {M : Finset (TernaryWord d)}
variable {C : Finset (Finset (TernaryWord d))}
variable (A : SpecialSetCertificate b₀ M C h) (hd : 1≤d)
variable (G : SimpleGraph (TernaryWord d))
variable (hclique : ∀ S∈C,∀ x∈S,∀ y∈S,x≠y → G.Adj x y)

theorem actual_bad_coverage_general (cert : GeneralNumericCertificate d h)
    (hD : Fintype.card E=DGeneral d) (hm : m=MGeneral d) :
    16*(badSets hc hroom A hd G hclique 3).card≤Fintype.card (PhaseSamples A) := by
  have hP := actual_general_phase_count (E:=E) (m:=m) (d:=d) hD hm
  have hB := actual_general_name_count (d:=d)
  have hr := actual_bad_coverage_bound hc hroom A hd G hclique
  have hJ : Fintype.card ((Phases (Block E m) d)×Fin m)=MGeneral d*PGeneral d := by
    rw [Fintype.card_prod,Fintype.card_fin,hP,hm,Nat.mul_comm]
  have hf : listCoverageFactor (E:=E) (m:=m) (d:=d)=
      ((sGeneral d+1:ℕ):ℝ)^(MGeneral d*PGeneral d)*
      Real.exp (2000*(pGeneral d:ℝ)-3*(pGeneral d:ℝ)*(MGeneral d:ℝ)/200) := by
    rw [listCoverageFactor,hB,hJ,hm]
    unfold pGeneral
    push_cast
    rfl
  rw [hP,hB,hf,Nat.mul_comm (PGeneral d) (sGeneral d),mul_assoc] at hr
  have hh := mul_le_mul_of_nonneg_left cert.coverageBound.le (Nat.cast_nonneg (Fintype.card (PhaseSamples A)))
  have he : ((badSets hc hroom A hd G hclique 3).card:ℝ)≤(Fintype.card (PhaseSamples A):ℝ)/16 :=
    hr.trans (by simpa only [pGeneral,mul_assoc,div_eq_mul_inv,mul_one,one_mul] using hh)
  have he' : (16:ℝ)*((badSets hc hroom A hd G hclique 3).card:ℝ)≤Fintype.card (PhaseSamples A) := by linarith
  exact_mod_cast he'

theorem actual_bad_coverage_small96_of_dimensions
    (hD : Fintype.card E=D96) (hm : m=M96) (hd96 : d=96) :
    16*(badSets hc hroom A hd G hclique 3).card≤Fintype.card (PhaseSamples A) := by
  have hK : Fintype.card (Block E m) = m96 := by
    rw [block_card (E:=E) m,hD,hm]
    unfold m96
    ac_rfl
  have hp : 3^(d-1) = p96 := congrArg (fun j : ℕ => 3^(j-1)) hd96
  have hf : 6*d+3 = f96 := congrArg (fun j : ℕ => 6*j+3) hd96
  have hB0 : Fintype.card (BinName (3^(d-1))) = 9 * 3^(d-1) := by
    change Fintype.card (Fin 9 × Fin (3^(d-1))) = _
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  have hP0 : Fintype.card (Phases (Block E m) d) = (6*d+3) * Fintype.card (Block E m) := by
    change Fintype.card (Block E m × TernaryLevel d) = _
    rw [Fintype.card_prod,phase_count_per_root,Nat.mul_comm]
  have hB : Fintype.card (BinName (3^(d-1))) = s96 :=
    hB0.trans (congrArg (fun p : ℕ => 9*p) hp)
  have hP : Fintype.card (Phases (Block E m) d) = P96 :=
    hP0.trans (congrArg₂ (fun f k : ℕ => f*k) hf hK)
  exact actual_bad_coverage_small96 hc hroom A hd G hclique hP hB hm hd96

end DoubleCritical.SpecialForms
end

-- DoubleCritical.MissingPositions
section
namespace DoubleCritical.SpecialForms

open IncidencePlane
open scoped BigOperators

universe u
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]
variable {m d q half h : ℕ}
variable (hc : Fintype.card E=2*half) (hroom : (6*d+3)*3*q≤half)
variable {b₀ : Block E m} {M : Finset (TernaryWord d)}
variable {C : Finset (Finset (TernaryWord d))}
variable (A : SpecialSetCertificate b₀ M C h)
variable (hd : 1≤d)
variable (σ : GroupSamples E m d)
variable (π : Phases (Block E m) d)
variable (U : Finset (BinName (3^(d-1))))

abbrev MissingIndex (U : Finset (BinName (3^(d-1)))) (q : ℕ) := U×Fin q

noncomputable def designatedBlock (t : MissingIndex U q) : Block E m :=
    witnessBlock hc hroom σ π t.1.val t.2

noncomputable def designatedPosition (t : MissingIndex U q) :
    Σ b : Block E m,ordinarySet A π b :=
    ⟨designatedBlock hc hroom σ π U t,
      (baseBijections A hc hroom hd σ π (designatedBlock hc hroom σ π U t)).symm
        ⟨t.1.val,witness_name_in_palette hc hroom σ π t.1.val t.2⟩⟩

theorem designated_position_injective :
    Function.Injective (designatedPosition hc hroom A hd σ π U) := by
  classical
  intro a b he
  have hb : designatedBlock hc hroom σ π U a=designatedBlock hc hroom σ π U b :=
    congrArg Sigma.fst he
  have hn : a.1=b.1 := by
    apply Subtype.ext
    let recover : (Σ b : Block E m,ordinarySet A π b)→BinName (3^(d-1)) :=
      fun s=>(baseBijections A hc hroom hd σ π s.1 s.2).val
    have hr := congrArg recover he
    simpa [recover,designatedPosition] using hr
  have hj : a.2=b.2 := by
    have he' : witnessBlock hc hroom σ π a.1.val a.2=witnessBlock hc hroom σ π a.1.val b.2 := by
      simpa only [designatedBlock,← hn] using hb
    exact witness_block_injective hc hroom σ π a.1.val he'
  exact Prod.ext hn hj

noncomputable def allDesignated : Finset (Σ b : Block E m,ordinarySet A π b) := by
  classical
  exact Finset.univ.image (designatedPosition hc hroom A hd σ π U)

noncomputable def positionsInBlock (b : Block E m) : Finset (ordinarySet A π b) := by
  classical
  exact Finset.univ.filter (fun x=>(⟨b,x⟩:Σ b : Block E m,ordinarySet A π b)∈allDesignated hc hroom A hd σ π U)

def positionTag (b : Block E m) : ordinarySet A π b ↪ (Σ b : Block E m,ordinarySet A π b) :=
    ⟨fun x => ⟨b,x⟩, by
      intro x y he
      exact Subtype.ext (congrArg (fun z : (Σ b : Block E m,ordinarySet A π b) => z.2.val) he)⟩

theorem designated_partition :
    Finset.univ.biUnion (fun b =>(positionsInBlock hc hroom A hd σ π U b).map (positionTag A π b))=
      allDesignated hc hroom A hd σ π U := by
  classical
  ext a
  constructor
  · intro ha
    obtain ⟨b,_,hb⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hb
    change (⟨b,x⟩ : Σ b : Block E m,ordinarySet A π b) ∈ allDesignated hc hroom A hd σ π U
    exact (Finset.mem_filter.mp hx).2
  · intro ha
    have he : (positionTag A π a.1) a.2 = a := by
      change (⟨a.1,a.2⟩ : Σ b : Block E m,ordinarySet A π b) = a
      exact Sigma.eta a
    exact Finset.mem_biUnion.mpr ⟨a.1,Finset.mem_univ _,
      Finset.mem_map.mpr ⟨a.2,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩,he⟩⟩

theorem designated_position_count :
    (∑ b : Block E m,(positionsInBlock hc hroom A hd σ π U b).card)=q*U.card := by
  classical
  let T (b : Block E m) := (positionsInBlock hc hroom A hd σ π U b).map (positionTag A π b)
  have hp : ((Finset.univ:Finset (Block E m)):Set (Block E m)).PairwiseDisjoint T := by
    intro i _ j _ hne
    apply Finset.disjoint_left.mpr
    intro z hi hj
    obtain ⟨x,_,hx⟩ := Finset.mem_map.mp hi
    obtain ⟨y,_,hy⟩ := Finset.mem_map.mp hj
    have he := congrArg Sigma.fst (hx.trans hy.symm)
    change i = j at he
    exact hne he
  have hcard := congrArg Finset.card (designated_partition hc hroom A hd σ π U)
  rw [Finset.card_biUnion hp] at hcard
  simp only [T,Finset.card_map] at hcard
  rw [allDesignated,Finset.card_image_of_injective _ (designated_position_injective hc hroom A hd σ π U),Finset.card_univ,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin] at hcard
  exact hcard.trans (Nat.mul_comm _ _)

theorem designated_no_root :
    positionsInBlock hc hroom A hd σ π U π.1=∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨a,_,he⟩ := Finset.mem_image.mp ((Finset.mem_filter.mp hx).2)
  exact witness_block_ne_root hc hroom σ π a.1.val a.2 (congrArg Sigma.fst he)

end DoubleCritical.SpecialForms
end

-- DoubleCritical.MissingForeignUnion
section
namespace DoubleCritical.SpecialForms

open IncidencePlane

universe u
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]
variable {m d q half h : ℕ}
variable (hc : Fintype.card E=2*half) (hroom : (6*d+3)*3*q≤half)
variable {b₀ : Block E m} {M : Finset (TernaryWord d)}
variable {C : Finset (Finset (TernaryWord d))}
variable (A : SpecialSetCertificate b₀ M C h) (hd : 1≤d)
variable (G : SimpleGraph (TernaryWord d))
variable (hclique : ∀ S∈C,∀ x∈S,∀ y∈S,x≠y → G.Adj x y)
variable (ω : PhaseSamples A) (π : Phases (Block E m) d)
variable (I : Finset (Phases (Block E m) d×BinName (3^(d-1))))

noncomputable def foreignPositions (b : Block E m) : Finset (ordinarySet A π b) := by
  classical
  exact if b=π.1 then ∅ else
    Finset.univ.filter (fun x => (b,x.val)∈(sampleGraph A hc hroom hd G hclique ω).unionBins I)

theorem foreign_positions_card (b : Block E m) :
    (foreignPositions hc hroom A hd G hclique ω π I b).card≤I.card := by
  classical
  by_cases hb:b=π.1
  · simp [foreignPositions,hb]
  · let D := sampleGraph A hc hroom hd G hclique ω
    let U := foreignPositions hc hroom A hd G hclique ω π I b
    have hex (x : U) : ∃ i∈I,(b,x.val.val)∈D.bin i.1 i.2 := by
      have hx : x.val∈Finset.univ.filter (fun y : ordinarySet A π b => (b,y.val)∈D.unionBins I) := by
        simpa [U,foreignPositions,hb,D] using x.property
      simp only [PhaseData.unionBins,Finset.mem_filter,Finset.mem_univ,true_and] at hx
      exact hx
    let f : U→I := fun x=>⟨Classical.choose (hex x),(Classical.choose_spec (hex x)).1⟩
    have hf : Function.Injective f := by
      intro x y he
      have hi : Classical.choose (hex x)=Classical.choose (hex y) := congrArg Subtype.val he
      have hx := (Classical.choose_spec (hex x)).2
      have hy := (Classical.choose_spec (hex y)).2
      rw [← hi] at hy
      have hxy := D.binAtMostOnePerBlock _ _ (b,x.val.val) (b,y.val.val) hx hy rfl
      exact Subtype.ext (Subtype.ext (congrArg Prod.snd hxy))
    have hc := Fintype.card_le_of_injective f hf
    simpa only [Fintype.card_coe] using hc

theorem foreign_positions_one_twelfth (b : Block E m) (u : ℕ) (hI : I.card≤u) (hu : 4*u≤3^(d-1)) :
    12*(foreignPositions hc hroom A hd G hclique ω π I b).card≤
      Fintype.card (ordinarySet A π b) := by
  classical
  by_cases hb:b=π.1
  · simp [foreignPositions,hb]
  · rw [Fintype.card_coe,ordinary_card A hd,ite_eq_right hb]
    have hcard := (foreign_positions_card hc hroom A hd G hclique ω π I b).trans hI
    omega

noncomputable def replaceLocalPhase (θ : LocalSamples A)
    (τ : ∀ b : Block E m,Equiv.Perm (ordinarySet A π b)) : LocalSamples A := by
  classical
  exact fun ρ b=>if he : ρ=π then he.symm ▸ (τ b).symm else θ ρ b

omit [Field E] [Fintype E] in
theorem replace_local_same (θ : LocalSamples A) (τ : ∀ b : Block E m,Equiv.Perm (ordinarySet A π b))
    (b : Block E m) : replaceLocalPhase A π θ τ π b=(τ b).symm := by
  classical
  simp [replaceLocalPhase]

omit [Field E] [Fintype E] in
theorem replace_local_other (θ : LocalSamples A) (τ : ∀ b : Block E m,Equiv.Perm (ordinarySet A π b))
    {ρ : Phases (Block E m) d} (hne : ρ≠π) (b : Block E m) :
    replaceLocalPhase A π θ τ ρ b=θ ρ b := by
  classical
  simp [replaceLocalPhase,hne]

noncomputable def variedSample (τ : ∀ b : Block E m,Equiv.Perm (ordinarySet A π b)) : PhaseSamples A :=
    (ω.1,replaceLocalPhase A π ω.2.1 τ,ω.2.2)

theorem other_phase_bin_fixed (τ : ∀ b : Block E m,Equiv.Perm (ordinarySet A π b))
    {ρ : Phases (Block E m) d} (hne : ρ≠π) (n : BinName (3^(d-1))) :
    (sampleGraph A hc hroom hd G hclique (variedSample A ω π τ)).bin ρ n=
      (sampleGraph A hc hroom hd G hclique ω).bin ρ n := by
  classical
  ext v
  change v∈packedBin A (permutedPalettes hc hroom (variedSample A ω π τ).1)
    (chosenBijections A hc hroom hd (variedSample A ω π τ)) ρ n ↔
      v∈packedBin A (permutedPalettes hc hroom ω.1) (chosenBijections A hc hroom hd ω) ρ n
  rw [mem_packedBin,mem_packedBin]
  have he (x : ordinarySet A ρ v.1) :
      (chosenBijections A hc hroom hd (variedSample A ω π τ) ρ v.1 x).val =
        (chosenBijections A hc hroom hd ω ρ v.1 x).val := by
    calc
      _ = (variedSample A ω π τ).1 ρ v.1.1
          ((initialBijections A hc hroom hd ρ v.1
            ((variedSample A ω π τ).2.1 ρ v.1 x)).val) :=
        chosen_name_formula A hc hroom hd (variedSample A ω π τ) ρ v.1 x
      _ = ω.1 ρ v.1.1
          ((initialBijections A hc hroom hd ρ v.1 ((ω.2.1 ρ v.1) x)).val) := by
        change ω.1 ρ v.1.1
          ((initialBijections A hc hroom hd ρ v.1
            ((replaceLocalPhase A π ω.2.1 τ ρ v.1) x)).val) = _
        exact congrArg (fun f : Equiv.Perm (ordinarySet A ρ v.1) =>
          ω.1 ρ v.1.1 ((initialBijections A hc hroom hd ρ v.1 (f x)).val))
          (replace_local_other A π ω.2.1 τ hne v.1)
      _ = _ := (chosen_name_formula A hc hroom hd ω ρ v.1 x).symm
  constructor
  · rintro ⟨x,hx,hn⟩
    exact ⟨x,hx,(he x).symm.trans hn⟩
  · rintro ⟨x,hx,hn⟩
    exact ⟨x,hx,(he x).trans hn⟩

theorem foreign_union_fixed (τ : ∀ b : Block E m,Equiv.Perm (ordinarySet A π b))
    (hne : ∀ i∈I,i.1≠π) :
    (sampleGraph A hc hroom hd G hclique (variedSample A ω π τ)).unionBins I=
      (sampleGraph A hc hroom hd G hclique ω).unionBins I := by
  classical
  ext v
  simp only [PhaseData.unionBins,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor <;> rintro ⟨i,hi,hm⟩
  · exact ⟨i,hi,other_phase_bin_fixed hc hroom A hd G hclique ω π τ (hne i hi) i.2 ▸ hm⟩
  · exact ⟨i,hi,(other_phase_bin_fixed hc hroom A hd G hclique ω π τ (hne i hi) i.2).symm ▸ hm⟩

end DoubleCritical.SpecialForms
end

-- DoubleCritical.MissingLandingBridge
section
namespace DoubleCritical.SpecialForms

open IncidencePlane
open scoped BigOperators

universe u
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]
variable {m d q half h : ℕ}
variable (hc : Fintype.card E=2*half) (hroom : (6*d+3)*3*q≤half)
variable {b₀ : Block E m} {M : Finset (TernaryWord d)}
variable {C : Finset (Finset (TernaryWord d))}
variable (A : SpecialSetCertificate b₀ M C h) (hd : 1≤d)
variable (G : SimpleGraph (TernaryWord d))
variable (hclique : ∀ S∈C,∀ x∈S,∀ y∈S,x≠y → G.Adj x y)
variable (ω : PhaseSamples A) (π : Phases (Block E m) d)
variable (U : Finset (BinName (3^(d-1))))
variable (I : Finset (Phases (Block E m) d×BinName (3^(d-1))))

abbrev MissingPerms := ∀ b : Block E m,Equiv.Perm (ordinarySet A π b)

noncomputable local instance missingLandingPermsFintype : Fintype (MissingPerms A π) := by
  classical
  exact @Pi.instFintype (Block E m) (fun b => Equiv.Perm (ordinarySet A π b))
    (fun a b => FiniteExposure.witnessExposurePropDecidable (a = b)) inferInstance
    (fun b => @Equiv.instFintype (ordinarySet A π b) (ordinarySet A π b)
      (fun a c => FiniteExposure.witnessExposurePropDecidable (a = c))
      (fun a c => FiniteExposure.witnessExposurePropDecidable (a = c))
      (Finset.fintypeCoeSort _) (Finset.fintypeCoeSort _))

noncomputable def landedVertex (τ : MissingPerms A π) (t : MissingIndex U q) :
    Vertices (Block E m) d :=
    witnessVertex hc hroom A (variedSample A ω π τ).1
      (chosenBijections A hc hroom hd (variedSample A ω π τ)) π t.1.val t.2

theorem landed_vertex_in_bin (τ : MissingPerms A π) (t : MissingIndex U q) :
    landedVertex hc hroom A hd ω π U τ t∈
      (sampleGraph A hc hroom hd G hclique (variedSample A ω π τ)).bin π t.1.val := by
  have hm : landedVertex hc hroom A hd ω π U τ t∈sampleWitnesses A hc hroom hd (variedSample A ω π τ) π t.1.val :=
    Finset.mem_image.mpr ⟨t.2,Finset.mem_univ _,rfl⟩
  exact sample_witness_subset A hc hroom hd G hclique (variedSample A ω π τ) π t.1.val hm

include G hclique in
theorem landed_vertex_injective (τ : MissingPerms A π) :
    Function.Injective (landedVertex hc hroom A hd ω π U τ) := by
  intro a b he
  let D := sampleGraph A hc hroom hd G hclique (variedSample A ω π τ)
  have hn : a.1=b.1 := by
    apply Subtype.ext
    by_contra hne
    exact Finset.disjoint_left.mp (D.binsDisjoint π a.1.val b.1.val hne)
      (landed_vertex_in_bin hc hroom A hd G hclique ω π U τ a)
      (he.symm ▸ landed_vertex_in_bin hc hroom A hd G hclique ω π U τ b)
  have hb := congrArg Prod.fst he
  have hx : witnessBlock hc hroom ω.1 π a.1.val a.2=witnessBlock hc hroom ω.1 π a.1.val b.2 := by
    have htyped : witnessBlock hc hroom (variedSample A ω π τ).1 π a.1.val a.2 =
        witnessBlock hc hroom (variedSample A ω π τ).1 π a.1.val b.2 := by
      simpa only [landedVertex,witness_vertex_block,← hn] using hb
    change witnessBlock hc hroom ω.1 π a.1.val a.2 =
      witnessBlock hc hroom ω.1 π a.1.val b.2 at htyped
    exact htyped
  exact Prod.ext hn (witness_block_injective hc hroom ω.1 π a.1.val hx)

theorem landed_position_formula (τ : MissingPerms A π) (t : MissingIndex U q) :
    landedVertex hc hroom A hd ω π U τ t=
      ((designatedPosition hc hroom A hd ω.1 π U t).1,
        (τ (designatedPosition hc hroom A hd ω.1 π U t).1 (designatedPosition hc hroom A hd ω.1 π U t).2).val) := by
  classical
  simp [landedVertex,witnessVertex,namedVertex,chosenBijections,variedSample,replace_local_same,
    designatedPosition,designatedBlock]; rfl

theorem witness_union_image (τ : MissingPerms A π) :
    (sampleGraph A hc hroom hd G hclique (variedSample A ω π τ)).unionWitnesses
      (sampleWitnesses A hc hroom hd (variedSample A ω π τ)) π U=
      Finset.univ.image (landedVertex hc hroom A hd ω π U τ) := by
  classical
  ext x
  simp only [PhaseData.unionWitnesses,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
  constructor
  · rintro ⟨n,hn,hx⟩
    obtain ⟨j,_,he⟩ := Finset.mem_image.mp hx
    exact ⟨(⟨n,hn⟩,j),he⟩
  · rintro ⟨⟨n,j⟩,rfl⟩
    exact ⟨n.val,n.property,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩

noncomputable def selectedIndices (τ : MissingPerms A π) : Finset (MissingIndex U q) := by
  classical
  exact Finset.univ.filter (fun t=>
    landedVertex hc hroom A hd ω π U τ t∈(sampleGraph A hc hroom hd G hclique ω).unionBins I)

theorem landed_intersection_card (τ : MissingPerms A π) (hne : ∀ i∈I,i.1≠π) :
    (((sampleGraph A hc hroom hd G hclique (variedSample A ω π τ)).unionWitnesses
      (sampleWitnesses A hc hroom hd (variedSample A ω π τ)) π U)∩
      (sampleGraph A hc hroom hd G hclique (variedSample A ω π τ)).unionBins I).card=
      (selectedIndices hc hroom A hd G hclique ω π U I τ).card := by
  classical
  rw [witness_union_image,foreign_union_fixed hc hroom A hd G hclique ω π I τ hne]
  have he : (Finset.univ.image (landedVertex hc hroom A hd ω π U τ))∩
      (sampleGraph A hc hroom hd G hclique ω).unionBins I =
      (selectedIndices hc hroom A hd G hclique ω π U I τ).image (landedVertex hc hroom A hd ω π U τ) := by
    ext x
    constructor
    · intro hx
      obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx).1
      exact Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_inter.mp hx).2⟩,rfl⟩
    · intro hx
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩,(Finset.mem_filter.mp ht).2⟩
  rw [he,Finset.card_image_of_injective _ (landed_vertex_injective hc hroom A hd G hclique ω π U τ)]

noncomputable def chosenPositions (τ : MissingPerms A π) (b : Block E m) : Finset (ordinarySet A π b) := by
  classical
  exact (positionsInBlock hc hroom A hd ω.1 π U b).filter
    (fun x=>τ b x∈foreignPositions hc hroom A hd G hclique ω π I b)

theorem selected_index_lands (τ : MissingPerms A π) {t : MissingIndex U q}
    (ht : t∈selectedIndices hc hroom A hd G hclique ω π U I τ) :
    (designatedPosition hc hroom A hd ω.1 π U t).2∈
      chosenPositions hc hroom A hd G hclique ω π U I τ (designatedPosition hc hroom A hd ω.1 π U t).1 := by
  classical
  apply Finset.mem_filter.mpr
  constructor
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩⟩
  · have hroot : (designatedPosition hc hroom A hd ω.1 π U t).1≠π.1 :=
      witness_block_ne_root hc hroom ω.1 π t.1.val t.2
    have hland := (Finset.mem_filter.mp ht).2
    rw [landed_position_formula] at hland
    exact (by simpa [foreignPositions,hroot] using hland)

theorem selected_positions_card_ge (τ : MissingPerms A π) :
    (selectedIndices hc hroom A hd G hclique ω π U I τ).card≤
      ∑ b : Block E m,(chosenPositions hc hroom A hd G hclique ω π U I τ b).card := by
  classical
  let T (b : Block E m) := (chosenPositions hc hroom A hd G hclique ω π U I τ b).map (positionTag A π b)
  have hs : (selectedIndices hc hroom A hd G hclique ω π U I τ).image
      (designatedPosition hc hroom A hd ω.1 π U)⊆Finset.univ.biUnion T := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_biUnion.mpr ⟨(designatedPosition hc hroom A hd ω.1 π U t).1,Finset.mem_univ _,
      Finset.mem_map.mpr ⟨(designatedPosition hc hroom A hd ω.1 π U t).2,
        selected_index_lands hc hroom A hd G hclique ω π U I τ ht,Sigma.eta _⟩⟩
  have hcard := (Finset.card_le_card hs).trans (Finset.card_biUnion_le (s:=Finset.univ) (t:=T))
  rw [Finset.card_image_of_injective _ (designated_position_injective hc hroom A hd ω.1 π U)] at hcard
  simpa [T] using hcard

noncomputable def conditionalMissingBad : Finset (MissingPerms A π) := by
  classical
  exact Finset.univ.filter (fun τ =>
    (q-200-h)*U.card≤
      (((sampleGraph A hc hroom hd G hclique (variedSample A ω π τ)).unionWitnesses
        (sampleWitnesses A hc hroom hd (variedSample A ω π τ)) π U)∩
        (sampleGraph A hc hroom hd G hclique (variedSample A ω π τ)).unionBins I).card)

theorem conditional_missing_contained (hne : ∀ i∈I,i.1≠π) :
    conditionalMissingBad hc hroom A hd G hclique ω π U I⊆
      (FiniteExposure.witnessSelections (positionsInBlock hc hroom A hd ω.1 π U) ((q-200-h)*U.card)).biUnion
        (fun S=>FiniteExposure.selectedLanding S (foreignPositions hc hroom A hd G hclique ω π I)) := by
  classical
  intro τ ht
  have hJ := (Finset.mem_filter.mp ht).2
  rw [landed_intersection_card hc hroom A hd G hclique ω π U I τ hne] at hJ
  let S := chosenPositions hc hroom A hd G hclique ω π U I τ
  have hs : S∈FiniteExposure.witnessSelections (positionsInBlock hc hroom A hd ω.1 π U) ((q-200-h)*U.card) := by
    simp only [FiniteExposure.witnessSelections,Finset.mem_filter,Fintype.mem_piFinset,Finset.mem_powerset]
    refine ⟨?_,hJ.trans (selected_positions_card_ge hc hroom A hd G hclique ω π U I τ)⟩
    intro b
    simp only [S,chosenPositions]
    exact Finset.filter_subset _ _
  have hl : τ∈FiniteExposure.selectedLanding S (foreignPositions hc hroom A hd G hclique ω π I) :=
    (FiniteExposure.mem_selectedLanding S _ τ).mpr (fun b x hx=>(Finset.mem_filter.mp hx).2)
  exact Finset.mem_biUnion.mpr ⟨S,hs,hl⟩

theorem missingLandingAbstractRatioTransport {K : Type*} [Fintype K] {Q : K→Type*}
    [∀ k,Fintype (Q k)] (T V : ∀ k,Finset (Q k)) (d J n : ℕ)
    (F : Fintype (∀ k,Equiv.Perm (Q k)))
    (bad : Finset (∀ k,Equiv.Perm (Q k))) (hd : 0<d)
    (hTV : ∀ k,d*(V k).card≤Fintype.card (Q k))
    (hT : (∑ k,(T k).card)=n)
    (hsub : ∀ τ∈bad,∃ S∈FiniteExposure.witnessSelections T J,
      τ∈FiniteExposure.selectedLanding S V) :
    bad.card*d^J≤2^n*(@Fintype.card (∀ k,Equiv.Perm (Q k)) F) := by
  classical
  let W : Finset (∀ k,Equiv.Perm (Q k)) :=
    @Finset.biUnion (∀ k,Finset (Q k)) (∀ k,Equiv.Perm (Q k))
      (fun f g => FiniteExposure.witnessExposurePropDecidable (f = g))
      (FiniteExposure.witnessSelections T J) (fun S=>FiniteExposure.selectedLanding S V)
  have hc := FiniteExposure.missing_bin_conditioned T V d J hd hTV
  have hcard (dec : DecidableEq (∀ k,Equiv.Perm (Q k))) :
      (@Finset.biUnion (∀ k,Finset (Q k)) (∀ k,Equiv.Perm (Q k)) dec
        (FiniteExposure.witnessSelections T J) (fun S=>FiniteExposure.selectedLanding S V)).card =
        W.card := by
    apply congrArg Finset.card
    apply Finset.ext
    intro τ
    simp only [W,Finset.mem_biUnion]
  have hW : W.card*d^J≤2^(∑ k,(T k).card)*Nat.card (∀ k,Equiv.Perm (Q k)) := by
    rw [hcard] at hc
    simpa only [Fintype.card_eq_nat_card] using hc
  have hb : bad⊆W := by
    intro τ hτ
    simp only [W,Finset.mem_biUnion]
    exact hsub τ hτ
  calc
    _ ≤ W.card*d^J := Nat.mul_le_mul_right (d^J) (Finset.card_le_card hb)
    _ ≤ 2^(∑ k,(T k).card)*Nat.card (∀ k,Equiv.Perm (Q k)) := hW
    _ = 2^n*Nat.card (∀ k,Equiv.Perm (Q k)) :=
      congrArg (fun z : ℕ => 2^z*Nat.card (∀ k,Equiv.Perm (Q k))) hT
    _ = _ := congrArg (fun z : ℕ => 2^n*z)
      (@Fintype.card_eq_nat_card (∀ k,Equiv.Perm (Q k)) F).symm

theorem conditional_missing_ratio (hne : ∀ i∈I,i.1≠π) (hI : I.card≤U.card) (hu : 4*U.card≤3^(d-1)) :
    (conditionalMissingBad hc hroom A hd G hclique ω π U I).card * 12^((q-200-h)*U.card) ≤
      2^(q*U.card)*(@Fintype.card (MissingPerms A π) (missingLandingPermsFintype A π)) := by
  classical
  let T : ∀ b : Block E m, Finset (ordinarySet A π b) :=
    positionsInBlock hc hroom A hd ω.1 π U
  let V : ∀ b : Block E m, Finset (ordinarySet A π b) :=
    foreignPositions hc hroom A hd G hclique ω π I
  let J : ℕ := (q-200-h)*U.card
  refine @missingLandingAbstractRatioTransport (Block E m) inferInstance
    (fun b => ordinarySet A π b) (fun _ => Finset.fintypeCoeSort _)
    T V 12 J (q*U.card) (missingLandingPermsFintype A π)
    (conditionalMissingBad hc hroom A hd G hclique ω π U I) (by decide) ?_ ?_ ?_
  · intro b
    exact foreign_positions_one_twelfth hc hroom A hd G hclique ω π I b U.card hI hu
  · exact designated_position_count hc hroom A hd ω.1 π U
  · intro τ hτ
    have hh := (conditional_missing_contained hc hroom A hd G hclique ω π U I hne) hτ
    exact Finset.mem_biUnion.mp hh

end DoubleCritical.SpecialForms
end

-- DoubleCritical.MissingFullSample
section
namespace DoubleCritical.SpecialForms

open IncidencePlane
universe u
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]
variable {m d q half h : ℕ}
variable (hc : Fintype.card E=2*half) (hroom : (6*d+3)*3*q≤half)
variable {b₀ : Block E m} {M : Finset (TernaryWord d)}
variable {C : Finset (Finset (TernaryWord d))}
variable (A : SpecialSetCertificate b₀ M C h) (hd : 1≤d)
variable (G : SimpleGraph (TernaryWord d))
variable (hclique : ∀ S∈C,∀ x∈S,∀ y∈S,x≠y → G.Adj x y)
variable (π : Phases (Block E m) d)

abbrev MissingHistory := GroupSamples E m d ×
  (∀ ρ : {ρ : Phases (Block E m) d // ρ≠π},∀ b : Block E m,
    Equiv.Perm (ordinarySet A ρ.val b)) × TypeSamples E m

noncomputable def missingHistorySample (a : MissingHistory A π) : PhaseSamples A := by
  classical
  exact (a.1,fun ρ b => if he : ρ=π then Equiv.refl _ else a.2.1 ⟨ρ,he⟩ b,a.2.2)

noncomputable def missingSplit : PhaseSamples A ≃ (MissingHistory A π × MissingPerms A π) where
  toFun ω := ((ω.1,fun ρ b=>ω.2.1 ρ.val b,ω.2.2), fun b=>(ω.2.1 π b).symm)
  invFun a := variedSample A (missingHistorySample A π a.1) π a.2
  left_inv ω := by
    classical
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · funext ρ b
        change replaceLocalPhase A π
          (missingHistorySample A π (ω.1,fun ρ b=>ω.2.1 ρ.val b,ω.2.2)).2.1
          (fun b=>(ω.2.1 π b).symm) ρ b=ω.2.1 ρ b
        by_cases he : ρ=π
        · subst ρ
          calc
            _ = ((ω.2.1 π b).symm).symm := replace_local_same A π _ _ b
            _ = _ := Equiv.symm_symm _
        · rw [replace_local_other A π _ _ he]
          simp [missingHistorySample,he]
      · rfl
  right_inv a := by
    classical
    rcases a with ⟨⟨g,l,bits⟩,τ⟩
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · apply Prod.ext
        · funext ρ b
          change replaceLocalPhase A π (missingHistorySample A π (g,l,bits)).2.1
            τ ρ.val b=l ρ b
          rw [replace_local_other A π _ _ ρ.property]
          simp [missingHistorySample,ρ.property]
        · rfl
    · funext b
      change (replaceLocalPhase A π (missingHistorySample A π (g,l,bits)).2.1 τ π b).symm=τ b
      calc
        _ = (τ b).symm.symm := congrArg Equiv.symm (replace_local_same A π _ _ b)
        _ = _ := Equiv.symm_symm _

noncomputable local instance : Fintype (MissingPerms A π) := missingLandingPermsFintype A π

noncomputable local instance missingFullSampleHistoryFintype : Fintype (MissingHistory A π) := by
  classical
  exact @Fintype.ofInjective (MissingHistory A π) (PhaseSamples A)
    (phaseSamplesFintype A)
    (fun a => (missingSplit A π).symm (a,fun _ => Equiv.refl _))
    (by
      intro a b he
      exact congrArg Prod.fst ((missingSplit A π).symm.injective he))

variable (U : Finset (BinName (3^(d-1))))
variable (I : Finset (Phases (Block E m) d×BinName (3^(d-1))))

noncomputable def fixedMissingBad : Finset (PhaseSamples A) := by
  classical
  exact Finset.univ.filter (fun ω =>
    (q-200-h)*U.card≤
      (((sampleGraph A hc hroom hd G hclique ω).unionWitnesses
        (sampleWitnesses A hc hroom hd ω) π U)∩
        (sampleGraph A hc hroom hd G hclique ω).unionBins I).card)

open scoped Classical in
theorem fixed_missing_image_subset :
    (fixedMissingBad hc hroom A hd G hclique π U I).map (missingSplit A π).toEmbedding ⊆
      FiniteExposure.extendHistories Finset.univ (fun a=>
        conditionalMissingBad hc hroom A hd G hclique (missingHistorySample A π a) π U I) := by
  classical
  intro x hx
  obtain ⟨ω,hw,rfl⟩ := Finset.mem_map.mp hx
  let a := (missingSplit A π ω).1
  let τ := (missingSplit A π ω).2
  simp only [FiniteExposure.extendHistories,Finset.mem_biUnion]
  refine ⟨a,Finset.mem_univ _,Finset.mem_image.mpr ⟨τ,?_,rfl⟩⟩
  have he : variedSample A (missingHistorySample A π a) π τ=ω := by
    change (missingSplit A π).symm (missingSplit A π ω)=ω
    exact (missingSplit A π).left_inv ω
  have hw' : (q-200-h)*U.card≤
      (((sampleGraph A hc hroom hd G hclique ω).unionWitnesses
        (sampleWitnesses A hc hroom hd ω) π U)∩
        (sampleGraph A hc hroom hd G hclique ω).unionBins I).card := by
    simpa only [fixedMissingBad,Finset.mem_filter,Finset.mem_univ,true_and] using hw
  simp only [conditionalMissingBad,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [he]
  exact hw' 

theorem fixed_missing_ratio (hne : ∀ i∈I,i.1≠π) (hI : I.card≤U.card)
    (hu : 4*U.card≤3^(d-1)) :
    (fixedMissingBad hc hroom A hd G hclique π U I).card * 12^((q-200-h)*U.card) ≤
      2^(q*U.card)*Fintype.card (PhaseSamples A) := by
  classical
  let next (a : MissingHistory A π) :=
    conditionalMissingBad hc hroom A hd G hclique (missingHistorySample A π a) π U I
  have hf : ∀ a∈(Finset.univ : Finset (MissingHistory A π)),
      (next a).card*12^((q-200-h)*U.card)≤Fintype.card (MissingPerms A π)*2^(q*U.card) := by
    intro a _
    rw [Nat.mul_comm (Fintype.card (MissingPerms A π))]
    exact conditional_missing_ratio hc hroom A hd G hclique (missingHistorySample A π a) π U I hne hI hu
  have hcount := FiniteExposure.extend_history_count Finset.univ next _ _ hf
  have hsub := Finset.card_le_card (fixed_missing_image_subset hc hroom A hd G hclique π U I)
  rw [Finset.card_map] at hsub
  have he := (Nat.mul_le_mul_right (12^((q-200-h)*U.card)) hsub).trans hcount
  rw [Finset.card_univ] at he
  have hcard : Fintype.card (PhaseSamples A)=
      Fintype.card (MissingHistory A π)*Fintype.card (MissingPerms A π) :=
    (Fintype.card_congr (missingSplit A π)).trans
      (Fintype.card_prod (MissingHistory A π) (MissingPerms A π))
  rw [hcard,Nat.mul_comm (2^(q*U.card))]
  exact he

end DoubleCritical.SpecialForms
end

-- DoubleCritical.MissingListUnion
section
namespace DoubleCritical.SpecialForms

open IncidencePlane FiniteExposure
open scoped BigOperators
universe u
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]
variable {m d q half h : ℕ}
variable (hc : Fintype.card E=2*half) (hroom : (6*d+3)*3*q≤half)
variable {b₀ : Block E m} {M : Finset (TernaryWord d)}
variable {C : Finset (Finset (TernaryWord d))}
variable (A : SpecialSetCertificate b₀ M C h) (hd : 1≤d)
variable (G : SimpleGraph (TernaryWord d))
variable (hclique : ∀ S∈C,∀ x∈S,∀ y∈S,x≠y → G.Adj x y)


abbrev MissingList (Phase Name : Type*) := Phase × Finset Name × Finset (Phase×Name)

noncomputable def missingLists (u : ℕ) : Finset (MissingList (Phases (Block E m) d) (BinName (3^(d-1)))) := by
  classical
  exact ((Finset.univ : Finset (Phases (Block E m) d)) ×ˢ
    (((Finset.univ : Finset (BinName (3^(d-1)))).powersetCard u) ×ˢ smallSets (α:=(Phases (Block E m) d)×(BinName (3^(d-1)))) u)).filter
      (fun t : MissingList (Phases (Block E m) d) (BinName (3^(d-1))) =>∀ i∈t.2.2,i.1≠t.1)

omit [Field E] in
theorem missing_lists_card (u : ℕ) :
    (missingLists (E:=E) (m:=m) (d:=d) u).card≤
      Fintype.card (Phases (Block E m) d)*(Fintype.card (BinName (3^(d-1))))^u*(1+Fintype.card (Phases (Block E m) d)*Fintype.card (BinName (3^(d-1))))^u := by
  classical
  calc
    _ ≤ ((Finset.univ : Finset (Phases (Block E m) d)) ×ˢ
      (((Finset.univ : Finset (BinName (3^(d-1)))).powersetCard u) ×ˢ smallSets (α:=(Phases (Block E m) d)×(BinName (3^(d-1)))) u)).card := Finset.card_filter_le _ _
    _ = Fintype.card (Phases (Block E m) d)*((Fintype.card (BinName (3^(d-1)))).choose u)*(smallSets (α:=(Phases (Block E m) d)×(BinName (3^(d-1)))) u).card := by
      rw [Finset.card_product,Finset.card_product,Finset.card_powersetCard,
        Finset.card_univ,Finset.card_univ,Nat.mul_assoc]
    _ ≤ _ := by
      have hs : (smallSets (α:=(Phases (Block E m) d)×(BinName (3^(d-1)))) u).card≤(1+Fintype.card (Phases (Block E m) d)*Fintype.card (BinName (3^(d-1))))^u := by
        simpa only [Fintype.card_prod] using (smallSets_card_le (α:=(Phases (Block E m) d)×(BinName (3^(d-1)))) u)
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _)) hs

noncomputable def sizeMissingBad (u : ℕ) : Finset (PhaseSamples A) := by
  classical
  exact (missingLists (E:=E) (m:=m) (d:=d) u).biUnion
    (fun t : MissingList (Phases (Block E m) d) (BinName (3^(d-1))) =>fixedMissingBad hc hroom A hd G hclique t.1 t.2.1 t.2.2)

theorem size_missing_ratio (u : ℕ) (hu : 4*u≤3^(d-1)) :
    (sizeMissingBad hc hroom A hd G hclique u).card*12^((q-200-h)*u) ≤
      (Fintype.card (Phases (Block E m) d)*(Fintype.card (BinName (3^(d-1))))^u*(1+Fintype.card (Phases (Block E m) d)*Fintype.card (BinName (3^(d-1))))^u)*
        Fintype.card (PhaseSamples A)*2^(q*u) := by
  classical
  have hU := union_ratio (missingLists (E:=E) (m:=m) (d:=d) u)
    (fun t : MissingList (Phases (Block E m) d) (BinName (3^(d-1))) =>fixedMissingBad hc hroom A hd G hclique t.1 t.2.1 t.2.2)
    (12^((q-200-h)*u)) (2^(q*u)) (by
      intro t ht
      have hm : t∈((Finset.univ : Finset (Phases (Block E m) d)) ×ˢ
          (((Finset.univ : Finset (BinName (3^(d-1)))).powersetCard u) ×ˢ smallSets (α:=(Phases (Block E m) d)×(BinName (3^(d-1)))) u)) ∧
          (∀ i∈t.2.2,i.1≠t.1) := by
        simpa only [missingLists,Finset.mem_filter] using ht
      have hp := Finset.mem_product.mp hm.1
      have hL := Finset.mem_product.mp hp.2
      have hcard := (Finset.mem_powersetCard.mp hL.1).2
      have hsmall := (mem_smallSets _ _).mp hL.2
      rw [←hcard,Nat.mul_comm (Fintype.card (PhaseSamples A))]
      exact fixed_missing_ratio hc hroom A hd G hclique t.1 t.2.1 t.2.2
        hm.2 (by rwa [hcard]) (by rwa [hcard]))
  exact hU.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (missing_lists_card (E:=E) (m:=m) (d:=d) u)))

open scoped Classical in
theorem bad_missing_subset_sizes : badSets hc hroom A hd G hclique 4 ⊆
    (Finset.range (3^(d-1)/4)).biUnion
      (fun u=>sizeMissingBad hc hroom A hd G hclique (u+1)) := by
  classical
  intro ω hω
  have he : badMissing hc hroom A hd G hclique ω := by
    simpa only [badSets,badEvent,Finset.mem_filter,Finset.mem_univ,true_and] using hω
  obtain ⟨π,U,I,h₁,h₂,h₃,h₄,h₅⟩ := he
  let k := U.card-1
  have hk : k+1=U.card := by dsimp [k]; omega
  have hr : k<3^(d-1)/4 := by omega
  apply Finset.mem_biUnion.mpr
  refine ⟨k,Finset.mem_range.mpr hr,?_⟩
  rw [hk]
  simp only [sizeMissingBad,Finset.mem_biUnion]
  refine ⟨(π,U,I),?_,?_⟩
  · simp only [missingLists,Finset.mem_filter]
    exact ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,rfl⟩,
        (mem_smallSets _ _).mpr h₃⟩⟩,h₄⟩
  · simpa only [fixedMissingBad,Finset.mem_filter,Finset.mem_univ,true_and] using h₅

end DoubleCritical.SpecialForms
end

-- DoubleCritical.MissingNumeric
section
namespace DoubleCritical.SpecialForms

open IncidencePlane FiniteExposure ExplicitConstants
open scoped BigOperators
universe u
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]
variable {m d q half h : ℕ}
variable (hc : Fintype.card E=2*half) (hroom : (6*d+3)*3*q≤half)
variable {b₀ : Block E m} {M : Finset (TernaryWord d)}
variable {C : Finset (Finset (TernaryWord d))}
variable (A : SpecialSetCertificate b₀ M C h) (hd : 1≤d)
variable (G : SimpleGraph (TernaryWord d))
variable (hclique : ∀ S∈C,∀ x∈S,∀ y∈S,x≠y → G.Adj x y)


noncomputable def missingBracket : ℝ :=
    ((Fintype.card (BinName (3^(d-1))):ℝ)*(1+(Fintype.card (Phases (Block E m) d):ℝ)*(Fintype.card (BinName (3^(d-1))):ℝ))*2^q)/12^(q-200-h)

theorem size_missing_probability (u : ℕ) (hu : 4*u≤3^(d-1)) :
    ((sizeMissingBad hc hroom A hd G hclique u).card:ℝ)/(Fintype.card (PhaseSamples A):ℝ) ≤
      (Fintype.card (Phases (Block E m) d):ℝ)*(missingBracket (E:=E) (m:=m) (d:=d) (q:=q) (h:=h))^u := by
  have hΩ : (0:ℝ)<(Fintype.card (PhaseSamples A):ℝ) := by exact_mod_cast phase_samples_card_pos A
  have hden : (0:ℝ)<12^((q-200-h)*u) := by positivity
  have hr := size_missing_ratio hc hroom A hd G hclique u hu
  have hr' : ((sizeMissingBad hc hroom A hd G hclique u).card:ℝ)*12^((q-200-h)*u) ≤
      ((Fintype.card (Phases (Block E m) d):ℝ)*(Fintype.card (BinName (3^(d-1))):ℝ)^u*(1+(Fintype.card (Phases (Block E m) d):ℝ)*(Fintype.card (BinName (3^(d-1))):ℝ))^u)*
        (Fintype.card (PhaseSamples A):ℝ)*2^(q*u) := by exact_mod_cast hr
  rw [missingBracket,div_pow]
  have he : ((Fintype.card (BinName (3^(d-1))):ℝ)*(1+(Fintype.card (Phases (Block E m) d):ℝ)*(Fintype.card (BinName (3^(d-1))):ℝ))*2^q)^u =
      (Fintype.card (BinName (3^(d-1))):ℝ)^u*(1+(Fintype.card (Phases (Block E m) d):ℝ)*(Fintype.card (BinName (3^(d-1))):ℝ))^u*2^(q*u) := by
    rw [mul_pow,mul_pow,pow_mul]
  rw [he,←pow_mul,←mul_div_assoc]
  apply (div_le_div_iff₀ hΩ hden).mpr
  convert hr' using 1
  ring

theorem actual_bad_missing_probability :
    ((badSets hc hroom A hd G hclique 4).card:ℝ)/(Fintype.card (PhaseSamples A):ℝ) ≤
      (Fintype.card (Phases (Block E m) d):ℝ)*∑ u∈Finset.range (3^(d-1)/4),
        (missingBracket (E:=E) (m:=m) (d:=d) (q:=q) (h:=h))^(u+1) := by
  classical
  have hΩ : (0:ℝ)<(Fintype.card (PhaseSamples A):ℝ) := by exact_mod_cast phase_samples_card_pos A
  have hsub := Finset.card_le_card (bad_missing_subset_sizes hc hroom A hd G hclique)
  have hsum := hsub.trans Finset.card_biUnion_le
  calc
    _ ≤ ((∑ u∈Finset.range (3^(d-1)/4),
      (sizeMissingBad hc hroom A hd G hclique (u+1)).card):ℝ)/(Fintype.card (PhaseSamples A):ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hsum) hΩ.le
    _ = ∑ u∈Finset.range (3^(d-1)/4),
      ((sizeMissingBad hc hroom A hd G hclique (u+1)).card:ℝ)/(Fintype.card (PhaseSamples A):ℝ) := by
      simp only [div_eq_mul_inv,Finset.sum_mul]
    _ ≤ ∑ u∈Finset.range (3^(d-1)/4),
      (Fintype.card (Phases (Block E m) d):ℝ)*(missingBracket (E:=E) (m:=m) (d:=d) (q:=q) (h:=h))^(u+1) := by
      apply Finset.sum_le_sum
      intro u hmem
      exact size_missing_probability hc hroom A hd G hclique (u+1) (by
        have hu := Finset.mem_range.mp hmem
        omega)
    _ = _ := by rw [Finset.mul_sum]

theorem actual_bad_missing_small96 (hP : Fintype.card (Phases (Block E m) d)=P96) (hB : Fintype.card (BinName (3^(d-1)))=s96)
    (hq : q=q96) (hh : h=3) :
    16*(badSets hc hroom A hd G hclique 4).card≤Fintype.card (PhaseSamples A) := by
  have hΩ : (0:ℝ)<(Fintype.card (PhaseSamples A):ℝ) := by exact_mod_cast phase_samples_card_pos A
  have hbr (b p a t b' p' a' t' num den : ℕ)
      (hb' : b=b') (hp' : p=p') (ha' : a=a') (ht' : t=t')
      (hnum : b'*(1+b'*p')*2^a'=num) (hden : 12^(a'-200-t')=den) :
      ((b:ℝ)*(1+(p:ℝ)*(b:ℝ))*2^a)/12^(a-200-t) = (num:ℝ)/(den:ℝ) := by
    rw [hb',hp',ha',ht',← hnum,← hden]
    push_cast
    ring
  have hb : missingBracket (E:=E) (m:=m) (d:=d) (q:=q) (h:=h)=
      (bracket13Num:ℝ)/(bracket13Den:ℝ) :=
    hbr (Fintype.card (BinName (3^(d-1)))) (Fintype.card (Phases (Block E m) d)) q h s96 P96 q96 3
      bracket13Num bracket13Den hB hP hq hh
      (show s96*(1+s96*P96)*2^q96=bracket13Num from rfl)
      (show 12^(q96-200-3)=bracket13Den from rfl)
  have hr := actual_bad_missing_probability hc hroom A hd G hclique
  rw [hP,hb] at hr
  have hlt := hr.trans_lt (appendixA_bound13_real (3^(d-1)/4))
  have hh' := (div_lt_iff₀ hΩ).mp hlt
  have hfin : (16:ℝ)*((badSets hc hroom A hd G hclique 4).card:ℝ)≤(Fintype.card (PhaseSamples A):ℝ) := by linarith
  exact_mod_cast hfin

end DoubleCritical.SpecialForms
end

-- DoubleCritical.MissingActualNumeric
section
namespace DoubleCritical.SpecialForms
open IncidencePlane FiniteExposure DoubleCritical.ExplicitGrowth DoubleCritical.ExplicitConstants
open scoped BigOperators
universe u
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]
variable {m d q half h : ℕ}
variable (hc : Fintype.card E=2*half) (hroom : (6*d+3)*3*q≤half)
variable {b₀ : Block E m} {M : Finset (TernaryWord d)}
variable {C : Finset (Finset (TernaryWord d))}
variable (A : SpecialSetCertificate b₀ M C h) (hd : 1≤d)
variable (G : SimpleGraph (TernaryWord d))
variable (hclique : ∀ S∈C,∀ x∈S,∀ y∈S,x≠y → G.Adj x y)

theorem actual_bad_missing_general (cert : GeneralNumericCertificate d h)
    (hD : Fintype.card E=DGeneral d) (hm : m=MGeneral d) (hq : q=qGeneral d) :
    16*(badSets hc hroom A hd G hclique 4).card≤Fintype.card (PhaseSamples A) := by
  have hB : Fintype.card (BinName (3^(d-1)))=sGeneral d := by
    simp [BinName,sGeneral,pGeneral,Fintype.card_prod]
  have hK : Fintype.card (Block E m)=mGeneral d := by
    rw [block_card (E:=E) m,hD,hm]
    unfold mGeneral
    ac_rfl
  have hP : Fintype.card (Phases (Block E m) d)=PGeneral d := by
    change Fintype.card (Block E m × TernaryLevel d)=PGeneral d
    rw [Fintype.card_prod,phase_count_per_root,hK]
    unfold PGeneral fGeneral
    ac_rfl
  have hΩ : (0:ℝ)<(Fintype.card (PhaseSamples A):ℝ) := by exact_mod_cast phase_samples_card_pos A
  have hbr (b p a t b' p' a' t' num den : ℕ)
      (hb' : b=b') (hp' : p=p') (ha' : a=a') (ht' : t=t')
      (hnum : b'*(1+b'*p')*2^a'=num) (hden : 12^(a'-200-t')=den) :
      ((b:ℝ)*(1+(p:ℝ)*(b:ℝ))*2^a)/12^(a-200-t) = (num:ℝ)/(den:ℝ) := by
    rw [hb',hp',ha',ht',← hnum,← hden]
    push_cast
    ring
  have hb : missingBracket (E:=E) (m:=m) (d:=d) (q:=q) (h:=h)=
      (generalBracketNum d:ℝ)/(generalBracketDen d h:ℝ) :=
    hbr (Fintype.card (BinName (3^(d-1)))) (Fintype.card (Phases (Block E m) d)) q h (sGeneral d) (PGeneral d) (qGeneral d) h
      (generalBracketNum d) (generalBracketDen d h) hB hP hq rfl
      (show sGeneral d*(1+sGeneral d*PGeneral d)*2^qGeneral d=generalBracketNum d from rfl)
      (show 12^(qGeneral d-200-h)=generalBracketDen d h from rfl)
  have hr := actual_bad_missing_probability hc hroom A hd G hclique
  rw [hP,hb] at hr
  have hlt := hr.trans_lt (cert.missingBound (3^(d-1)/4))
  have hh' := (div_lt_iff₀ hΩ).mp hlt
  have hfin : (16:ℝ)*((badSets hc hroom A hd G hclique 4).card:ℝ)≤(Fintype.card (PhaseSamples A):ℝ) := by linarith
  exact_mod_cast hfin

theorem actual_bad_missing_small96_of_dimensions
    (hD : Fintype.card E=D96) (hm : m=M96) (hd96 : d=96)
    (hq : q=q96) (hh : h=3) :
    16*(badSets hc hroom A hd G hclique 4).card≤Fintype.card (PhaseSamples A) := by
  have hK : Fintype.card (Block E m)=m96 := by
    rw [block_card (E:=E) m,hD,hm]
    unfold m96
    ac_rfl
  have hp : 3^(d-1)=p96 := congrArg (fun j : ℕ => 3^(j-1)) hd96
  have hf : 6*d+3=f96 := congrArg (fun j : ℕ => 6*j+3) hd96
  have hB0 : Fintype.card (BinName (3^(d-1)))=9*3^(d-1) := by
    change Fintype.card (Fin 9 × Fin (3^(d-1))) = _
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  have hP0 : Fintype.card (Phases (Block E m) d)=(6*d+3)*Fintype.card (Block E m) := by
    change Fintype.card (Block E m × TernaryLevel d) = _
    rw [Fintype.card_prod,phase_count_per_root,Nat.mul_comm]
  have hB : Fintype.card (BinName (3^(d-1)))=s96 :=
    hB0.trans (congrArg (fun p : ℕ => 9*p) hp)
  have hP : Fintype.card (Phases (Block E m) d)=P96 :=
    hP0.trans (congrArg₂ (fun f k : ℕ => f*k) hf hK)
  exact actual_bad_missing_small96 hc hroom A hd G hclique hP hB hq hh

end DoubleCritical.SpecialForms
end

-- DoubleCritical.ActualFiveEventBounds
section
namespace DoubleCritical.SpecialForms

open IncidencePlane DoubleCritical.ExplicitGrowth DoubleCritical.ExplicitConstants

universe u
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]
variable {m d q half h : ℕ}
variable {b₀ : Block E m} {M : Finset (TernaryWord d)}
variable {C : Finset (Finset (TernaryWord d))}

variable (hc : Fintype.card E = 2*half) (hroom : (6*d+3)*3*q ≤ half)
variable (A : SpecialSetCertificate b₀ M C h) (hd : 1≤d)
variable (G : SimpleGraph (TernaryWord d))
variable (hclique : ∀ S∈C,∀ x∈S,∀ y∈S,x≠y → G.Adj x y)

theorem actual_five_bad_sets_general
    (cert : GeneralNumericCertificate d h)
    (hD : Fintype.card E = DGeneral d) (hm : m=MGeneral d)
    (hq : q=qGeneral d) :
    ∀ i : Fin 5,16*(badSets hc hroom A hd G hclique i).card≤
      Fintype.card (PhaseSamples A) := by
  have h0 : 16*(badSets hc hroom A hd G hclique 0).card ≤
      Fintype.card (PhaseSamples A) := by
    have hP := actual_general_phase_count (E:=E) (m:=m) (d:=d) hD hm
    have hB := actual_general_name_count (d:=d)
    apply actual_bad_type_small hc hroom A hd G hclique
    rw [Fintype.card_prod,hP,hB,hq]
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm,Nat.add_comm]
      using cert.typeBound.le
  have h1 := actual_bad_recognition_general (A:=A) (hc:=hc) (hroom:=hroom)
    (hd:=hd) (G:=G) (hclique:=hclique) cert hD hm
  have h2 := actual_bad_diffuse_general hc hroom A hd G hclique cert hD hm
  have h3 := actual_bad_coverage_general hc hroom A hd G hclique cert hD hm
  have h4 := actual_bad_missing_general hc hroom A hd G hclique cert hD hm hq
  intro i
  have hi : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 := by omega
  rcases hi with e|e|e|e|e
  · have he : i=(0:Fin 5) := Fin.ext e
    subst i
    exact h0
  · have he : i=(1:Fin 5) := Fin.ext e
    subst i
    exact h1
  · have he : i=(2:Fin 5) := Fin.ext e
    subst i
    exact h2
  · have he : i=(3:Fin 5) := Fin.ext e
    subst i
    exact h3
  · have he : i=(4:Fin 5) := Fin.ext e
    subst i
    exact h4

theorem actual_five_bad_sets_small96
    (hD : Fintype.card E=D96) (hm : m=M96) (hd96 : d=96)
    (hq : q=q96) (hh : h=3) :
    ∀ i : Fin 5,16*(badSets hc hroom A hd G hclique i).card≤
      Fintype.card (PhaseSamples A) := by
  have hK : Fintype.card (Block E m)=m96 := by
    rw [block_card (E:=E) m,hD,hm]
    unfold m96
    ac_rfl
  have h0 := actual_bad_type_small96 hc hroom A hd G hclique hd96 hq hK
  have h1 := actual_bad_recognition_small96 (A:=A) (hc:=hc) (hroom:=hroom)
    (hd:=hd) (G:=G) (hclique:=hclique) hD hm hd96
  have h2 := actual_bad_diffuse_small96 hc hroom A hd G hclique hD hm hd96
  have h3 := actual_bad_coverage_small96_of_dimensions hc hroom A hd G hclique hD hm hd96
  have h4 := actual_bad_missing_small96_of_dimensions hc hroom A hd G hclique hD hm hd96 hq hh
  intro i
  have hi : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 := by omega
  rcases hi with e|e|e|e|e
  · have he : i=(0:Fin 5) := Fin.ext e
    subst i
    exact h0
  · have he : i=(1:Fin 5) := Fin.ext e
    subst i
    exact h1
  · have he : i=(2:Fin 5) := Fin.ext e
    subst i
    exact h2
  · have he : i=(3:Fin 5) := Fin.ext e
    subst i
    exact h3
  · have he : i=(4:Fin 5) := Fin.ext e
    subst i
    exact h4

theorem sample_with_actual_general_conditions
    (cert : GeneralNumericCertificate d h)
    (hD : Fintype.card E = DGeneral d) (hm : m=MGeneral d)
    (hq : q=qGeneral d) (hmin : 1≤h) (hM : M.card≤h) :
    ∃ ω : PhaseSamples A,
      ∃ H : (sampleGraph A hc hroom hd G hclique ω).Conditions
        (3^(d-1)) (9*3^(d-1)) q h,
      Nonempty ((sampleGraph A hc hroom hd G hclique ω).Types H) ∧
      Nonempty ((sampleGraph A hc hroom hd G hclique ω).Separators H) := by
  have hlow := cert.lower
  have hd4 : 4≤d := by omega
  have hpow : d-1 < (3:ℕ)^(d-1) :=
    Nat.lt_pow_self (n:=d-1) (a:=3) (by decide)
  have hpos : h<3^(d-1) := by omega
  have hp : 2≤3^(d-1) := by omega
  have hq5 : q=5*d := by simpa only [qGeneral] using hq
  have hparam : 2*h≤10*3^(d-1) ∧ 200+h<q := by omega
  exact sample_with_all_conditions hc hroom A hd G hclique
    hd4 hp hmin hpos hM hparam (actual_five_bad_sets_general hc hroom A hd G hclique cert hD hm hq)

theorem sample_with_actual_small96_conditions
    (hD : Fintype.card E=D96) (hm : m=M96) (hd96 : d=96)
    (hq : q=q96) (hh : h=3) (hM : M.card≤h) :
    ∃ ω : PhaseSamples A,
      ∃ H : (sampleGraph A hc hroom hd G hclique ω).Conditions
        (3^(d-1)) (9*3^(d-1)) q h,
      Nonempty ((sampleGraph A hc hroom hd G hclique ω).Types H) ∧
      Nonempty ((sampleGraph A hc hroom hd G hclique ω).Separators H) := by
  have hd4 : 4≤d := by omega
  have hpow : d-1 < (3:ℕ)^(d-1) :=
    Nat.lt_pow_self (n:=d-1) (a:=3) (by decide)
  have hpos : h<3^(d-1) := by omega
  have hp : 2≤3^(d-1) := by omega
  have hmin : 1≤h := by omega
  have hq0 : q=480 := hq
  have hparam : 2*h≤10*3^(d-1) ∧ 200+h<q := by omega
  exact sample_with_all_conditions hc hroom A hd G hclique
    hd4 hp hmin hpos hM hparam (actual_five_bad_sets_small96 hc hroom A hd G hclique hD hm hd96 hq hh)

end DoubleCritical.SpecialForms
end

-- DoubleCritical.ExactSelectedSample
section
namespace DoubleCritical.SpecialForms

open IncidencePlane

universe u
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]
variable {m d q half h : ℕ}
variable {b₀ : Block E m} {M : Finset (TernaryWord d)}
variable {C : Finset (Finset (TernaryWord d))}
variable (hc : Fintype.card E = 2 * half) (hroom : (6*d+3)*3*q ≤ half)
variable (A : SpecialSetCertificate b₀ M C h) (hd : 1 ≤ d)
variable (G : SimpleGraph (TernaryWord d))
variable (hclique : ∀ S∈C, ∀ x∈S, ∀ y∈S, x≠y → G.Adj x y)

theorem sample_with_all_conditions_exact_realization
    (hd4 : 4 ≤ d) (hp : 2 ≤ (3^(d-1))) (hmin : 1 ≤ h) (hpos : h < (3^(d-1)))
    (hM : M.card ≤ h) (hparam : 2*h ≤ 10*(3^(d-1)) ∧ 200+h < q)
    (small : ∀ i : Fin 5,
      16 * (badSets hc hroom A hd G hclique i).card ≤ Fintype.card (PhaseSamples A)) :
    ∃ ω : PhaseSamples A,
      ∃ H : (sampleGraph A hc hroom hd G hclique ω).Conditions (3^(d-1)) (9*(3^(d-1))) q h,
      ∃ T : (sampleGraph A hc hroom hd G hclique ω).Types H,
      ∃ _S : (sampleGraph A hc hroom hd G hclique ω).Separators H,
        H.witness = sampleWitnesses A hc hroom hd ω ∧ T.blockType = ω.2.2 := by
  classical
  let _ : Nonempty (PhaseSamples A) := phase_samples_nonempty A
  obtain ⟨ω,good⟩ := FiniteAvoidance.five_small_bad_sets
    (badSets hc hroom A hd G hclique) small
  obtain ⟨H,hW⟩ := sample_conditions_exact_witness hc hroom A hd G hclique ω hM hparam good
  have htype : ¬badType hc hroom A hd ω :=
    not_bad_of_not_mem hc hroom A hd G hclique ω 0 (good 0)
  let T : (sampleGraph A hc hroom hd G hclique ω).Types H := {
    blockType := ω.2.2
    witnessesBoth := by
      intro π b i
      rw [hW]
      change 2 ≤ ((sampleWitnesses A hc hroom hd ω π b).filter (fun x => sampleType A ω x = i)).card
      by_contra hn
      exact htype ⟨π,b,i,by omega⟩
    eachVertexSpecial := by
      intro v
      obtain ⟨π,_,_,hv,_⟩ := A.special_twice hd4 v
      exact ⟨π,hv⟩
    specialAtLeastTwo := hp }
  let S : (sampleGraph A hc hroom hd G hclique ω).Separators H :=
    A.toSeparators G hclique
      (packedBijections A (permutedPalettes hc hroom ω.1)
        (chosenBijections A hc hroom hd ω)) hd4 hmin hpos H
  exact ⟨ω,H,T,S,hW,rfl⟩

end DoubleCritical.SpecialForms
end

-- DoubleCritical.ActualExactSelectedSample
section
namespace DoubleCritical.SpecialForms

open IncidencePlane DoubleCritical.ExplicitGrowth DoubleCritical.ExplicitConstants

universe u
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]
variable {m d q half h : ℕ}
variable {b₀ : Block E m} {M : Finset (TernaryWord d)}
variable {C : Finset (Finset (TernaryWord d))}

variable (hc : Fintype.card E = 2*half) (hroom : (6*d+3)*3*q ≤ half)
variable (A : SpecialSetCertificate b₀ M C h) (hd : 1≤d)
variable (G : SimpleGraph (TernaryWord d))
variable (hclique : ∀ S∈C,∀ x∈S,∀ y∈S,x≠y → G.Adj x y)

theorem sample_with_actual_general_conditions_exact_realization
    (cert : GeneralNumericCertificate d h)
    (hD : Fintype.card E = DGeneral d) (hm : m=MGeneral d)
    (hq : q=qGeneral d) (hmin : 1≤h) (hM : M.card≤h) :
    ∃ ω : PhaseSamples A,
      ∃ H : (sampleGraph A hc hroom hd G hclique ω).Conditions
        (3^(d-1)) (9*3^(d-1)) q h,
      ∃ T : (sampleGraph A hc hroom hd G hclique ω).Types H,
      ∃ _S : (sampleGraph A hc hroom hd G hclique ω).Separators H,
        H.witness = sampleWitnesses A hc hroom hd ω ∧ T.blockType = ω.2.2 := by
  have hlow := cert.lower
  have hd4 : 4≤d := by omega
  have hpow : d-1 < (3:ℕ)^(d-1) :=
    Nat.lt_pow_self (n:=d-1) (a:=3) (by decide)
  have hpos : h<3^(d-1) := by omega
  have hp : 2≤3^(d-1) := by omega
  have hq5 : q=5*d := by simpa only [qGeneral] using hq
  have hparam : 2*h≤10*3^(d-1) ∧ 200+h<q := by omega
  exact sample_with_all_conditions_exact_realization hc hroom A hd G hclique
    hd4 hp hmin hpos hM hparam (actual_five_bad_sets_general hc hroom A hd G hclique cert hD hm hq)

theorem sample_with_actual_small96_conditions_exact_realization
    (hD : Fintype.card E=D96) (hm : m=M96) (hd96 : d=96)
    (hq : q=q96) (hh : h=3) (hM : M.card≤h) :
    ∃ ω : PhaseSamples A,
      ∃ H : (sampleGraph A hc hroom hd G hclique ω).Conditions
        (3^(d-1)) (9*3^(d-1)) q h,
      ∃ T : (sampleGraph A hc hroom hd G hclique ω).Types H,
      ∃ _S : (sampleGraph A hc hroom hd G hclique ω).Separators H,
        H.witness = sampleWitnesses A hc hroom hd ω ∧ T.blockType = ω.2.2 := by
  have hd4 : 4≤d := by omega
  have hpow : d-1 < (3:ℕ)^(d-1) :=
    Nat.lt_pow_self (n:=d-1) (a:=3) (by decide)
  have hpos : h<3^(d-1) := by omega
  have hp : 2≤3^(d-1) := by omega
  have hmin : 1≤h := by omega
  have hq0 : q=480 := hq
  have hparam : 2*h≤10*3^(d-1) ∧ 200+h<q := by omega
  exact sample_with_all_conditions_exact_realization hc hroom A hd G hclique
    hd4 hp hmin hpos hM hparam (actual_five_bad_sets_small96 hc hroom A hd G hclique hD hm hd96 hq hh)

end DoubleCritical.SpecialForms
end

