import Mathlib
import Conjectures.CenterManuscripts.HqqDenominatorGuard.Congruences
import Conjectures.CenterManuscripts.HqqDenominatorGuard.ExistentialPredicates
import Conjectures.CenterManuscripts.HqqDenominatorGuard.OddPrimes
import Conjectures.CenterManuscripts.HqqDenominatorGuard.Progressions

namespace HqqSyntax
noncomputable section

open HqqDSL HqqExtension HqqGate HqqFilter HqqSplit

variable {X Y Z : Type} [Chart X] [Chart Y] [Chart Z]

lemma ex_two {P : X → Y → Z → Prop}
    (h : DP (fun t : X × (Y × Z) => P t.1 t.2.1 t.2.2)) :
    DP (fun x => ∃ y z, P x y z) := by
  refine (DP.ex (p := fun x (t : Y × Z) => P x t.1 t.2) h).congr ?_
  intro x
  simp

lemma split {r : X → ℚ} (hr : DF r) : DP (fun x => Split (r x)) := by
  have h := DF.id (X := X × (ℚ × ℚ))
  have ha := h.snd.fst.pow 2
  have hb := h.snd.snd.pow 2
  have ht := ha.sub ((DF.const 13).mul hb)
  apply DP.and
  · apply ex_two
    exact (hr.comp h.fst).eq (ha.add hb)
  · apply ex_two
    exact ((hr.comp h.fst).eq ht).or ((hr.comp h.fst).neg.eq ht)

lemma finite_product {ι F : Type} [Field F] [Chart F] [DField F] {f : X → ι → F}
    (hf : ∀ i, DF (fun x => f x i)) (s : Finset ι) :
    DF (fun x => ∏ i ∈ s, f x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (DF.const (X := X) (1 : F))
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i).fmul ih

lemma value {r : X → ℚ} {f : X → Fin 6 → L} (hr : DF r)
    (hf : ∀ j, DF (fun x => f x j)) : DF (fun x => W (r x) (f x)) := by
  have hprod : DF (fun x => product (r x) (f x)) := by
    unfold product
    apply finite_product
    intro i
    exact hr.ratL.fdiv (hr.ratL.fadd ((hf i).fpow 2))
  exact (DF.const 1).sub ((DF.const 1).fsub hprod).normQ

def Described (τ : Test) : Prop := DP (fun s : ℚ × ℚ => τ s.1 s.2)

theorem accept {τ : Test} (ht : Described τ) {r : X → ℚ} {f : X → Fin 6 → L} (hr : DF r)
    (hf : ∀ j, DF (fun x => f x j)) : DP (fun x => accepts τ (r x) (f x)) := by
  have hs := (DF.const 56).mul hr
  exact (hr.ne (DF.const 0)).and ((split hr).and (DP.comp ht (hr.pair (value hs hf))))

end
end HqqSyntax

namespace HqqSyntax
noncomputable section

open HqqDSL HqqExtension HqqField HqqShort HqqGlobal
open scoped Classical

variable {X : Type} [Chart X]

lemma param_df {P : X → H} (hp : PF P) : DF (fun x => param (P x)) := by
  have h := hp.1.fneg.fdiv hp.2.2
  convert h using 1
  funext x
  cases P x with
  | zero => exact (div_zero _).symm
  | some a b k => rfl

lemma pole_df {P : X → H} (hp : PF P) : DF (fun x => pole (P x)) := hp.1.finv

lemma combination {A B : X → G} (ha : PF A) (hb : PF B) :
    PF (fun x => combine (A x) (B x)) :=
  ha.incl.add (hb.incl.spin I_sq)

variable {τ : HqqFilter.Test}

lemma test_points (ht : Described τ) {q r : X → ℚ} {A B C E : X → H} (hq : DF q) (hr : DF r)
    (ha : PF A) (hb : PF B) (hc : PF C) (he : PF E) :
    DP (fun x => regular (A x) (B x) (C x) (E x) ∧
      HqqFilter.accepts τ (r x) (data (q x) (A x) (B x) (C x) (E x))) := by
  refine DP.and ?_ (accept ht hr ?_)
  · exact ((pole_df ha).ne (DF.const 0)).and (((pole_df hb).ne (DF.const 0)).and
      (((pole_df hc).ne (DF.const 0)).and ((pole_df he).ne (DF.const 0))))
  · intro j
    fin_cases j
    · exact pole_df ha
    · exact pole_df hb
    · exact (pole_df hc).sigma
    · exact (pole_df he).sigma
    · exact ((param_df hb).fdiv (param_df ha)).fsub hq.ratL
    · exact (((param_df he).fdiv (param_df hc)).fsub hq.ratL).sigma

abbrev Pair := K × K
abbrev Four := (Pair × Pair) × (Pair × Pair)

lemma ex_curve {p : X → G → Prop}
    (h : DP (fun t : X × Pair => p t.1 (decode D t.2))) :
    DP (fun x => ∃ A, p x A) := by
  refine (DP.ex (p := fun x t => p x (decode D t)) h).congr ?_
  intro x
  exact (decode_surjective D).exists.symm

lemma ex_four {p : X → G → G → G → G → Prop}
    (h : DP (fun t : X × Four => p t.1 (decode D t.2.1.1) (decode D t.2.1.2)
      (decode D t.2.2.1) (decode D t.2.2.2))) :
    DP (fun x => ∃ a b c e, p x a b c e) := by
  refine (DP.ex (p := fun x (t : Four) => p x (decode D t.1.1) (decode D t.1.2)
    (decode D t.2.1) (decode D t.2.2)) h).congr ?_
  intro x
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨_,_,_,_,ht⟩
  · rintro ⟨a,b,c,e,h⟩
    obtain ⟨u,rfl⟩ := decode_surjective D a
    obtain ⟨v,rfl⟩ := decode_surjective D b
    obtain ⟨w,rfl⟩ := decode_surjective D c
    obtain ⟨z,rfl⟩ := decode_surjective D e
    exact ⟨((u,v),(w,z)),h⟩

theorem stage (ht : Described τ) (m : ℤ) (Q : G) {P : X → G} {q r : X → ℚ}
    (hp : PF P) (hq : DF q) (hr : DF r) : DP (fun x => Stage τ m Q (P x) (q x) (r x)) := by
  unfold Stage
  apply ex_four
  have h := DF.id (X := X × Four)
  have dec := PF.decode D
  have ha := (dec.comp h.snd.fst.fst).zsmul m
  have hb := (dec.comp h.snd.fst.snd).zsmul m
  have hc := (dec.comp h.snd.snd.fst).zsmul m
  have he := (dec.comp h.snd.snd.snd).zsmul m
  have hu := combination ha hb
  have hv := combination hc he
  exact test_points ht (hq.comp h.fst) (hr.comp h.fst) hu hv
    ((PF.const (lift Q)).sub hu) ((hp.comp h.fst).incl.sub hv)

end
end HqqSyntax

namespace HqqSyntax
noncomputable section

open HqqDSL HqqField HqqShort HqqGlobal HqqSupport HqqProjection HqqFilter HqqContact
open scoped Classical

local instance vector : Chart (Fin 6 → ℚ) where
  Idx := Fin 6
  rep := Equiv.refl _

lemma coord (j : Fin 6) : DF (fun f : Fin 6 → ℚ => f j) :=
  DF.reindex _ (fun _ => j) (by intros; rfl)

variable {X : Type} [Chart X]

lemma sextic_df {f : X → ℚ} (hf : DF f) : DF (fun x => sextic (f x)) := by
  have hs := hf.pow 2
  exact ((hs.sub (DF.const 1)).mul (hs.sub (DF.const 9))).mul (hs.sub (DF.const 25))

lemma shifted {q : X → ℚ} {P : X → G} (hq : DF q) (hp : PF P) (j : Fin 4) :
    DF (fun x => shifts (q x) (P x) j) := by
  fin_cases j
  · exact DF.const _
  · exact hq.pow _
  · exact hp.1.re
  · exact hp.1.im

variable {τ : Test}

theorem cover (ht : Described τ) (m : ℤ) (Q : G) {P : X → G} {q s : X → ℚ}
    (hp : PF P) (hq : DF q) (hs : DF s) :
    DP (fun x => Cover (Stage τ m Q (P x) (q x)) (s x)) := by
  unfold Cover
  apply ex_two
  have h := DF.id (X := X × ((Fin 6 → ℚ) × ℚ))
  have hq' := hq.comp h.fst
  have hp' := hp.comp h.fst
  have hr (j : Fin 6) := (coord j).comp h.snd.fst
  apply (h.snd.snd.ne (DF.const 0)).and
  refine DP.and ?_ ?_
  · apply DP.all
    intro j
    exact ((hr j).ne (DF.const 0)).and (stage ht m Q hp' hq' (hr j))
  · exact (finite_product (f := fun x : X × ((Fin 6 → ℚ) × ℚ) => x.2.1) hr Finset.univ).eq
      ((sextic_df (hs.comp h.fst)).mul (h.snd.snd.pow 2))

theorem project (ht : Described τ) (m : ℤ) (Q : G) : HqqRepair.Projects (Input τ m Q) := by
  apply DP.projects
  unfold Input
  apply ex_curve
  apply DP.ex
  apply DP.all
  intro i
  have h := DF.id (X := (ℚ × Pair) × ℚ)
  have hp := ((PF.decode D).comp h.fst.snd).zsmul m
  exact cover ht m Q hp h.fst.fst (h.snd.add (shifted h.fst.fst hp i))

theorem using_price {c : ℕ} (hc : c = 17 ∨ c = 173) (ht : Described τ) (hsafe : Safe τ) (H : Sufficient τ c)
    {B : ℝ} (h : Price oddPart B) : HqqWitness.IntegerTest := by
  obtain ⟨m,Q,hg,hq,hd,he⟩ := fixed hsafe h
  exact HqqSparse.integers_of_all_nonzero (project ht m Q)
    (fun _ hn => full hc (HqqPrimes.progression hc) H hg hq hd hn) he

end
end HqqSyntax
