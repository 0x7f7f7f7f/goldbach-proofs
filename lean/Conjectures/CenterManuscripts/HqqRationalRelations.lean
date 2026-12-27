import Conjectures.CenterManuscripts.HqqDenominatorGuard.IntegerDefinition
import Mathlib
import Conjectures.CenterManuscripts.HqqDenominatorGuard.IntegerWitnesses
import Conjectures.CenterManuscripts.CuspDegreeBoundary.DprmCore.BrFinal
import Conjectures.CenterManuscripts.HqqRationalRelationsDiophantineRe

/- SPDX-License-Identifier: Apache-2.0
Uses the integer-valued witness construction by xiao-qiu-qiu in
HqqDenominatorGuard and the DPRM results from CuspDegreeBoundary.
The four-square substitution follows DprmCore.BrInt. The private
rational encoding lemmas are from HqqRationalRelationsDiophantineRe. -/

namespace HqqRatBlitz27
open MvPolynomial

private theorem reAnd {α : Type} [Primcodable α] {P Q : α → Prop}
    (hp : REPred P) (hq : REPred Q) : REPred (fun x => P x ∧ Q x) := by
  unfold REPred at hp hq
  have h := Partrec.bind hp (g := fun a (_ : Unit) =>
    Part.assert (Q a) (fun _ => Part.some ())) (Partrec.comp hq Computable.fst).to₂
  apply h.dom_re.of_eq
  intro x
  rw [Part.bind_dom]
  simp [Part.assert, Part.some]

private theorem reAll {α I : Type} [Primcodable α] [Fintype I]
    {P : α → I → Prop} (h : ∀ i, REPred (fun x => P x i)) :
    REPred (fun x => ∀ i, P x i) := by
  classical
  suffices h' : ∀ s : Finset I, REPred (fun x => ∀ i ∈ s, P x i) by
    simpa using h' Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have ht : ComputablePred (fun _ : α => True) := ⟨inferInstance,Computable.const true⟩
    simpa using ht.to_re
  | @insert i s _ ih =>
    exact (reAnd (h i) ih).of_eq fun x => by simp

private theorem reEq {α : Type} [Primcodable α] {a b : α → ℕ}
    (ha : Computable a) (hb : Computable b) : REPred (fun x => a x = b x) := by
  have hr : ComputablePred (fun x => a x = b x) :=
    ⟨inferInstance, Primrec.eq.decide.to_comp.comp ha hb⟩
  exact hr.to_re

private theorem square_nat (n : ℕ) : ∃ w : Fin 4 → ℤ, ∑ i, w i ^ 2 = (n : ℤ) := by
  obtain ⟨a,b,c,d,h⟩ := Nat.sum_four_squares n
  refine ⟨![a,b,c,d], ?_⟩
  rw [Fin.sum_univ_four, ← h]
  push_cast
  simp

private theorem lift_nat {A : Type} {k : ℕ} (hz : HqqWitness.IntegerTest)
    (V : (Fin k → ℕ) → Prop) (hv : REPred V) (F : MvPolynomial (A ⊕ Fin k) ℤ) :
    ∃ m : ℕ, ∃ P : MvPolynomial (A ⊕ Fin m) ℤ, ∀ x : A → ℚ,
      (∃ w : Fin m → ℚ, aeval (Sum.elim x w) P = 0) ↔
      ∃ v : Fin k → ℕ, V v ∧ aeval (Sum.elim x (fun i => (v i : ℚ))) F = 0 := by
  classical
  obtain ⟨r,Q,hQ⟩ := DprmCore.dprm_int' k V hv
  let I := (Fin k × Fin 4) ⊕ Fin r
  let A' := A ⊕ I
  let ss (j : Fin k) : MvPolynomial A' ℤ :=
    ∑ i : Fin 4, X (Sum.inr (Sum.inl (j,i))) ^ 2
  let f : A ⊕ Fin k → MvPolynomial A' ℤ := Sum.elim (fun a => X (.inl a)) ss
  let g : Fin k ⊕ Fin r → MvPolynomial A' ℤ :=
    Sum.elim ss (fun i => X (.inr (.inr i)))
  let R : MvPolynomial (A ⊕ I) ℤ := (bind₁ f F)^2 + (bind₁ g Q)^2
  have evalR (x : A → ℚ) (z : I → ℤ) (v : Fin k → ℕ)
      (he : ∀ j, ∑ i : Fin 4, z (.inl (j,i)) ^ 2 = (v j : ℤ)) :
      aeval (Sum.elim x (fun i => (z i : ℚ))) R = 0 ↔
      aeval (Sum.elim x (fun i => (v i : ℚ))) F = 0 ∧
        eval (Sum.elim (fun i => (v i : ℤ)) (fun j => z (.inr j))) Q = 0 := by
    let y := Sum.elim x (fun i => (z i : ℚ))
    have es (j : Fin k) : aeval y (ss j) = (v j : ℚ) := by
      have h := congrArg (fun a : ℤ => (a : ℚ)) (he j)
      simp only [Int.cast_sum, Int.cast_pow, Int.cast_natCast] at h
      simpa only [ss, map_sum, map_pow, aeval_X, y, Sum.elim_inr] using h
    have ef : (fun j => aeval y (f j)) = Sum.elim x (fun i => (v i : ℚ)) := by
      funext j
      cases j with
      | inl i => simp [f,y]
      | inr i => exact es i
    let zz := Sum.elim (fun i => (v i : ℤ)) (fun j => z (.inr j))
    have eg : (fun j => aeval y (g j)) = (fun j => (zz j : ℚ)) := by
      funext j
      cases j with
      | inl i => simpa [g,zz] using es i
      | inr i => simp [g,y,zz]
    change aeval y R = 0 ↔ _ ∧ eval zz Q = 0
    unfold R
    rw [map_add, map_pow, map_pow, sq_add_sq_eq_zero,
        aeval_bind₁, aeval_bind₁, ef, eg, HqqWitness.eval_cast, Int.cast_eq_zero]
  obtain ⟨B,hB,G,hG⟩ := HqqWitness.restrict hz R
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin B
  let emb : A ⊕ B → A ⊕ Fin m := Sum.map id e
  refine ⟨m, rename emb G, fun x => ?_⟩
  have reindex : (∃ w : Fin m → ℚ, aeval (Sum.elim x w) (rename emb G) = 0) ↔
      (∃ w : B → ℚ, aeval (Sum.elim x w) G = 0) := by
    constructor
    · rintro ⟨w, hw⟩
      have h : Sum.elim x w ∘ emb = Sum.elim x (w ∘ e) := by
        funext j; cases j <;> rfl
      rw [aeval_rename,h] at hw
      exact ⟨w ∘ e,hw⟩
    · rintro ⟨w, hw⟩
      have h : Sum.elim x (w ∘ e.symm) ∘ emb = Sum.elim x w := by
        funext j; cases j <;> simp [emb]
      exact ⟨w ∘ e.symm, by rw [aeval_rename,h]; exact hw⟩
  rw [reindex,hG]
  constructor
  · rintro ⟨z,hz'⟩
    let v := fun j => (∑ i : Fin 4, z (Sum.inl (j,i)) ^ 2).toNat
    have he (j : Fin k) : ∑ i : Fin 4, z (.inl (j,i)) ^ 2 = (v j : ℤ) :=
      (Int.toNat_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
    obtain ⟨ha,hb⟩ := (evalR x z v he).mp hz'
    exact ⟨v, (hQ v).mpr ⟨_,hb⟩, ha⟩
  · rintro ⟨v,hv',hf⟩
    obtain ⟨w,hw⟩ := (hQ v).mp hv'
    choose z hz' using fun i => square_nat (v i)
    let t : I → ℤ := Sum.elim (fun ij => z ij.1 ij.2) w
    exact ⟨t,(evalR x t v hz').mpr ⟨hf,hw⟩⟩

private theorem hqq_enum (s : Set ℕ) [DecidablePred (· ∈ s)] [Infinite s]
    (hs : PrimrecPred (fun x => x ∈ s)) :
    Computable (fun n => (Nat.Subtype.ofNat s n).val) := by
  have hex : ∀ x : ℕ, ∃ m : ℕ, x + m + 1 ∈ s := by
    intro x
    obtain ⟨y,hy,hle⟩ := (Set.infinite_coe_iff.mp (inferInstance : Infinite s)).exists_gt x
    exact ⟨y-x-1,by rwa [show x+(y-x-1)+1=y by omega]⟩
  let step := fun n : ℕ => n + Nat.find (hex n) + 1
  have hstep : Computable step := by
    have hfind := Computable.find (P := fun x m => x+m+1 ∈ s)
      (hs.comp (Primrec.succ.comp (Primrec.nat_add.comp Primrec.fst Primrec.snd))).computablePred hex
    exact Primrec.succ.to_comp.comp (Primrec.nat_add.to_comp.comp Computable.id hfind)
  have h := Computable.nat_rec (f := fun i : ℕ => i) (g := fun _ => (Nat.Subtype.ofNat s 0).val)
    (h := fun _ p => step p.2) Computable.id (Computable.const _)
    (hstep.comp (Computable.snd.comp Computable.snd)).to₂
  apply h.of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    exact congrArg step ih

private abbrev rraw (q : ℚ) : ℕ := @Encodable.encode ℚ Rat.instEncodable q
private theorem hqq_raw (q : ℚ) : rraw q = Nat.pair (Equiv.intEquivNat q.num) q.den := rfl

private theorem hqq_rabs (z : ℤ) : (Equiv.intEquivNat z + 1) / 2 = z.natAbs := by
  cases z with
  | ofNat k => change (2*k+1)/2 = k; omega
  | negSucc k => change (2*k+1+1)/2 = k+1; omega

private theorem hqq_range (n : ℕ) :
    n ∈ Set.range rraw ↔ 0 < n.unpair.2 ∧ ((n.unpair.1+1)/2).Coprime n.unpair.2 := by
  constructor
  · rintro ⟨q,rfl⟩
    rw [hqq_raw,Nat.unpair_pair,hqq_rabs]
    exact ⟨q.den_pos,q.reduced⟩
  · rintro ⟨hp,hc⟩
    let z := Equiv.intEquivNat.symm n.unpair.1
    have hz : Equiv.intEquivNat z = n.unpair.1 := Equiv.apply_symm_apply _ _
    have hr : z.natAbs.Coprime n.unpair.2 := by rw [← hqq_rabs,hz];exact hc
    refine ⟨⟨z,n.unpair.2,hp.ne',hr⟩, ?_⟩
    rw [hqq_raw]
    exact (congrArg (fun a => Nat.pair a n.unpair.2) hz).trans (Nat.pair_unpair n)

private theorem hqq_bridge (q : ℚ) :
    let _dec : DecidablePred (fun x => x ∈ Set.range rraw) := @Encodable.decidableRangeEncode ℚ Rat.instEncodable
    let _inf : Infinite (Set.range rraw) := Infinite.of_injective _
      ((@Encodable.equivRangeEncode ℚ Rat.instEncodable).injective)
    (Nat.Subtype.ofNat (Set.range rraw)
      (@Encodable.encode ℚ (inferInstance : Primcodable ℚ).toEncodable q)).val = rraw q := by
  let _dec : DecidablePred (fun x => x ∈ Set.range rraw) := @Encodable.decidableRangeEncode ℚ Rat.instEncodable
  let _inf : Infinite (Set.range rraw) := Infinite.of_injective _ ((@Encodable.equivRangeEncode ℚ Rat.instEncodable).injective)
  let _ := Nat.Subtype.denumerable (Set.range rraw)
  let x := (@Encodable.equivRangeEncode ℚ Rat.instEncodable) q
  have h := Denumerable.ofNat_encode x
  exact congrArg Subtype.val h

private theorem hqq_dvd : PrimrecRel (fun d n : ℕ => d ∣ n) := by
  exact (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd Primrec.fst) (Primrec.const 0)).of_eq
    (fun _ => Nat.dvd_iff_mod_eq_zero.symm)

private theorem hqq_valid : PrimrecPred (fun n => n ∈ Set.range rraw) := by
  let a := fun n : ℕ => (n.unpair.1+1)/2
  let b := fun n : ℕ => n.unpair.2
  have ha : Primrec a := Primrec.nat_div.comp
    (Primrec.succ.comp (Primrec.fst.comp Primrec.unpair)) (Primrec.const 2)
  have hb : Primrec b := Primrec.snd.comp Primrec.unpair
  have hv : PrimrecRel (fun d n : ℕ => ¬(d ∣ a n ∧ d ∣ b n) ∨ d = 1) :=
    (((hqq_dvd.comp Primrec.fst (ha.comp Primrec.snd)).and
      (hqq_dvd.comp Primrec.fst (hb.comp Primrec.snd))).not).or
        (Primrec.eq.comp Primrec.fst (Primrec.const 1))
  apply ((Primrec.nat_lt.comp (Primrec.const 0) hb).and
    (hv.forall_lt.comp (Primrec.succ.comp hb) Primrec.id)).of_eq
  intro n
  rw [hqq_range]
  apply and_congr_right
  intro hp
  change (∀ d < b n + 1, ¬(d ∣ a n ∧ d ∣ b n) ∨ d = 1) ↔ (a n).Coprime (b n)
  rw [Nat.coprime_iff_gcd_eq_one]
  constructor
  · intro h
    exact (h _ (Nat.lt_succ_of_le (Nat.gcd_le_right (a n) hp))).resolve_left
      (not_not.mpr ⟨Nat.gcd_dvd_left _ _,Nat.gcd_dvd_right _ _⟩)
  · intro h d _
    exact or_iff_not_imp_left.mpr (fun hy => Nat.eq_one_of_dvd_one
      (h ▸ Nat.dvd_gcd (not_not.mp hy).1 (not_not.mp hy).2))

private theorem hqq_den : Computable Rat.den := by
  let _dec : DecidablePred (fun x => x ∈ Set.range rraw) := @Encodable.decidableRangeEncode ℚ Rat.instEncodable
  let _inf : Infinite (Set.range rraw) := Infinite.of_injective _ ((@Encodable.equivRangeEncode ℚ Rat.instEncodable).injective)
  have h : Computable rraw := ((hqq_enum _ hqq_valid).comp Computable.encode).of_eq hqq_bridge
  apply ((Primrec.snd.comp Primrec.unpair).to_comp.comp h).of_eq
  intro q
  rw [hqq_raw,Nat.unpair_pair]


private def numCode (q : ℚ) := Equiv.intEquivNat q.num
private theorem compCode : Computable numCode := by
  let _dec : DecidablePred (fun x => x ∈ Set.range rraw) := @Encodable.decidableRangeEncode ℚ Rat.instEncodable
  let _inf : Infinite (Set.range rraw) := Infinite.of_injective _ ((@Encodable.equivRangeEncode ℚ Rat.instEncodable).injective)
  have h : Computable rraw := ((hqq_enum _ hqq_valid).comp Computable.encode).of_eq hqq_bridge
  apply ((Primrec.fst.comp Primrec.unpair).to_comp.comp h).of_eq
  intro q
  rw [hqq_raw,Nat.unpair_pair]
  rfl

private theorem decodeInt (z : ℤ) :
    let t := Equiv.intEquivNat z
    ((t / 2 : ℕ) : ℚ) - ((t % 2 * t : ℕ) : ℚ) = z := by
  cases z with
  | ofNat k =>
    change (((2*k+0)/2 : ℕ) : ℚ) - (((2*k+0) % 2 *(2*k+0) : ℕ) : ℚ) = (↑(Int.ofNat k) : ℚ)
    simp
  | negSucc k =>
    change (((2*k+1)/2 : ℕ) : ℚ) - (((2*k+1) % 2 *(2*k+1) : ℕ) : ℚ) = (↑(Int.negSucc k) : ℚ)
    rw [show (2*k+1)/2 = k by omega,show (2*k+1) % 2  = 1 by omega]
    simp
    ring

private def Fr {α : Type} [Primcodable α] (f : α → ℚ) : Prop :=
  ∃ a b d : α → ℕ, Computable a ∧ Computable b ∧ Computable d ∧
    ∀ x, d x ≠ 0 ∧ (a x : ℚ) - b x = f x * (d x : ℚ)

variable {α : Type} [Primcodable α]
private theorem compFr {f : α → ℚ} (hf : Computable f) : Fr f := by
  let t := fun x => numCode (f x)
  have ht : Computable t := compCode.comp hf
  refine ⟨fun x => t x / 2, fun x => t x % 2 * t x, fun x => (f x).den,
    Primrec.nat_div.to_comp.comp ht (Computable.const 2),
    Primrec.nat_mul.to_comp.comp (Primrec.nat_mod.to_comp.comp ht (Computable.const 2)) ht,
    hqq_den.comp hf,?_⟩
  intro x
  refine ⟨(f x).den_ne_zero, (decodeInt (f x).num).trans ?_⟩
  exact (div_eq_iff (by exact_mod_cast (f x).den_ne_zero : ((f x).den : ℚ) ≠ 0)).mp (f x).num_div_den

private theorem forward (hZ : HqqWitness.IntegerTest) {n : ℕ} {S : (Fin n → ℚ) → Prop}
    (hS : REPred S) :
    ∃ m : ℕ, ∃ P : MvPolynomial (Fin n ⊕ Fin m) ℤ, ∀ x : Fin n → ℚ,
      (S x ↔ ∃ w : Fin m → ℚ, aeval (Sum.elim x w) P = 0) := by
  classical
  let _ : Encodable (Fin n → ℚ) := (inferInstance : Primcodable (Fin n → ℚ)).toEncodable
  let q : ℕ → Fin n → ℚ := fun t => (Encodable.decode t).getD (fun _ => (0:ℚ))
  have hq : Computable q := Computable.option_getD Computable.decode (Computable.const _)
  have hf (i : Fin n) : Fr (fun t => q t i) :=
    compFr (Computable.fin_app.comp hq (Computable.const i))
  unfold Fr at hf
  choose a b d ha hb hd habd using hf
  let T := Unit ⊕ (Fin n ⊕ Fin n ⊕ Fin n)
  let k := Fintype.card T
  let e : T ≃ Fin k := Fintype.equivFin T
  let j := e (Sum.inl ())
  let A := fun i => e (Sum.inr (Sum.inl i))
  let B := fun i => e (Sum.inr (Sum.inr (Sum.inl i)))
  let D := fun i => e (Sum.inr (Sum.inr (Sum.inr i)))
  let V := fun v : Fin k → ℕ => S (q (v j)) ∧ ∀ i : Fin n,
    v (A i) = a i (v j) ∧ v (B i) = b i (v j) ∧ v (D i) = d i (v j)
  have hV : REPred V := by
    have h (u : Fin k) : Computable (fun v : Fin k → ℕ => v u) :=
      Computable.fin_app.comp Computable.id (Computable.const u)
    have hs : REPred (fun v : Fin k → ℕ => S (q (v j))) := by
      unfold REPred at hS ⊢
      exact Partrec.comp hS (hq.comp (h j))
    refine reAnd hs (reAll ?_)
    intro i
    exact reAnd (reEq (h (A i)) ((ha i).comp (h j))) (reAnd
      (reEq (h (B i)) ((hb i).comp (h j))) (reEq (h (D i)) ((hd i).comp (h j))))
  let F : MvPolynomial (Fin n ⊕ Fin k) ℤ :=
    ∑ i : Fin n, ((X (.inr (A i)) - X (.inr (B i))) -
      X (.inl i) * X (.inr (D i))) ^ 2
  obtain ⟨m,P,hP⟩ := lift_nat hZ V hV F
  refine ⟨m, P, fun x => ?_⟩
  have spec (v : Fin k → ℕ) (hv : V v) :
      aeval (Sum.elim x (fun i => (v i : ℚ))) F = 0 ↔ q (v j) = x := by
    simp only [F, map_sum, map_pow, map_sub, map_mul, aeval_X, Sum.elim_inr,
      Sum.elim_inl, Finset.sum_sq_eq_zero_iff, Finset.mem_univ, forall_const]
    rw [funext_iff]
    apply forall_congr'
    intro i
    obtain ⟨hu,hw,hy⟩ := hv.2 i
    obtain ⟨hn,he⟩ := habd i (v j)
    rw [hu,hw,hy,he,sub_eq_zero]
    exact mul_left_inj' (Nat.cast_ne_zero.mpr hn)
  rw [hP]
  constructor
  · intro hx
    let t := Encodable.encode x
    let parts : T → ℕ := Sum.elim (fun _ => t) (Sum.elim (fun i => a i t)
      (Sum.elim (fun i => b i t) (fun i => d i t)))
    let v := parts ∘ e.symm
    have hvj : v j = t := by simp [v,j,parts]
    have hx' : q (v j) = x := by rw [hvj]; simp only [q,t, Encodable.encodek, Option.getD_some]
    have hv : V v := by
      refine ⟨by rw [hx']; exact hx, fun i => ?_⟩
      rw [hvj]
      simp [v,A,B,D,parts]
    exact ⟨v,hv,(spec v hv).mpr hx'⟩
  · rintro ⟨v,hv,he⟩
    rw [← (spec v hv).mp he]
    exact hv.1

theorem rational (hZ : HqqWitness.IntegerTest) :
    ∀ n : ℕ, ∀ S : (Fin n → ℚ) → Prop, REPred S ↔
      ∃ m : ℕ, ∃ P : MvPolynomial (Fin n ⊕ Fin m) ℤ, ∀ x : Fin n → ℚ,
        (S x ↔ ∃ w : Fin m → ℚ, MvPolynomial.aeval (Sum.elim x w) P = 0) :=
  fun n S => ⟨forward hZ, Conjectures.CenterManuscripts.HqqRationalRelationsDiophantineRe n S⟩

end HqqRatBlitz27

theorem Conjectures.CenterManuscripts.HqqRationalRelations : (by
  classical
  exact ∀ n : ℕ, ∀ S : (Fin n → ℚ) → Prop, (REPred S ↔ ∃ m : ℕ, ∃ P : MvPolynomial (Fin n ⊕ Fin m) ℤ, ∀ x : (Fin n → ℚ), (S x ↔ ∃ w : (Fin m → ℚ), MvPolynomial.aeval (Sum.elim x w) P = 0))) := by
  exact HqqRatBlitz27.rational HqqTwin.integer
