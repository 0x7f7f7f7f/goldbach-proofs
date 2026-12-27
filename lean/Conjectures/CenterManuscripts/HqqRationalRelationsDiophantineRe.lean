import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Lemmas
import Mathlib.Computability.RE
import Mathlib.Data.Rat.Denumerable
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Push
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Prime.Basic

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

private theorem Fr.plus {f g : α → ℚ} (h : Fr f) (k : Fr g) : Fr (fun x => f x + g x) := by
  obtain ⟨a,b,d,ha,hb,hd,hf⟩ := h
  obtain ⟨p,q,r,hp,hq,hr,hg⟩ := k
  refine ⟨fun x => a x*r x + p x*d x, fun x => b x*r x + q x*d x, fun x => d x*r x,
    Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp ha hr) (Primrec.nat_mul.to_comp.comp hp hd),
    Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp hb hr) (Primrec.nat_mul.to_comp.comp hq hd),
    Primrec.nat_mul.to_comp.comp hd hr,?_⟩
  intro x
  refine ⟨mul_ne_zero (hf x).1 (hg x).1,?_⟩
  push_cast
  calc
    _ = ((a x : ℚ) - b x) * r x + ((p x : ℚ) - q x) * d x := by ring
    _ = _ := by rw [(hf x).2,(hg x).2]; ring

private theorem Fr.times {f g : α → ℚ} (h : Fr f) (k : Fr g) : Fr (fun x => f x * g x) := by
  obtain ⟨a,b,d,ha,hb,hd,hf⟩ := h
  obtain ⟨p,q,r,hp,hq,hr,hg⟩ := k
  refine ⟨fun x => a x*p x + b x*q x, fun x => a x*q x + b x*p x, fun x => d x*r x,
    Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp ha hp) (Primrec.nat_mul.to_comp.comp hb hq),
    Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp ha hq) (Primrec.nat_mul.to_comp.comp hb hp),
    Primrec.nat_mul.to_comp.comp hd hr,?_⟩
  intro x
  refine ⟨mul_ne_zero (hf x).1 (hg x).1,?_⟩
  push_cast
  calc
    _ = ((a x : ℚ) - b x) * ((p x : ℚ) - q x) := by ring
    _ = _ := by rw [(hf x).2,(hg x).2]; ring

private theorem polyFr {ι : Type} (f : α → ι → ℚ) (hf : ∀ i, Computable (fun x => f x i))
    (P : MvPolynomial ι ℤ) : Fr (fun x => MvPolynomial.aeval (f x) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C]
    exact compFr (Computable.const _)
  | add p q hp hq =>
    simp only [map_add]
    exact hp.plus hq
  | mul_X p i hp =>
    simp only [map_mul,MvPolynomial.aeval_X]
    exact hp.times (compFr (hf i))

private theorem Fr.zeroTest {f : α → ℚ} (h : Fr f) : ComputablePred (fun x => f x = 0) := by
  obtain ⟨a,b,d,ha,hb,hd,hf⟩ := h
  have he : ComputablePred (fun x => a x = b x) :=
    ⟨inferInstance, Primrec.eq.decide.to_comp.comp ha hb⟩
  apply he.of_eq
  intro x
  have hn : (d x : ℚ) ≠ 0 := by exact_mod_cast (hf x).1
  rw [← Nat.cast_inj (R := ℚ),← sub_eq_zero,(hf x).2,mul_eq_zero,or_iff_left hn]

private theorem existsRE (p : α → ℕ → Prop)
    (h : ComputablePred (fun x : α × ℕ => p x.1 x.2)) : REPred (fun x => ∃ k, p x k) := by
  classical
  have ht : Partrec (fun x => Nat.rfind fun k => Part.some (decide (p x k))) :=
    Partrec.rfind h.decide.partrec
  apply ht.dom_re.of_eq
  intro x
  refine (@Nat.rfind_dom (fun k => Part.some (decide (p x k)))).trans ?_
  constructor
  · rintro ⟨n,hn,_⟩
    refine ⟨n,?_⟩
    simpa using hn
  · rintro ⟨n,hn⟩
    exact ⟨n,by simp [hn],fun {_} _ => ⟨⟩⟩

theorem Conjectures.CenterManuscripts.HqqRationalRelationsDiophantineRe : ((∀ n : ℕ, ∀ S : (Fin n → ℚ) → Prop, (∃ m : ℕ, ∃ P : MvPolynomial (Fin n ⊕ Fin m) ℤ, ∀ x : (Fin n → ℚ), (S x ↔ ∃ w : (Fin m → ℚ), MvPolynomial.aeval (Sum.elim x w) P = 0)) → REPred S)) := by
  intro n S h
  obtain ⟨m,P,hP⟩ := h
  let _ : Encodable (Fin m → ℚ) := (inferInstance : Primcodable (Fin m → ℚ)).toEncodable
  let w : ℕ → Fin m → ℚ := fun t => (Encodable.decode t).getD (fun _ => (0:ℚ))
  have hw : Computable w := Computable.option_getD Computable.decode (Computable.const _)
  let f := fun x : (Fin n → ℚ) × ℕ => Sum.elim x.1 (w x.2)
  have hf : ∀ i : Fin n ⊕ Fin m, Computable fun x => f x i := by
    rintro (i|i)
    · exact Computable.fin_app.comp Computable.fst (Computable.const i)
    · exact Computable.fin_app.comp (hw.comp Computable.snd) (Computable.const i)
  have hr := existsRE (fun x k => MvPolynomial.aeval (Sum.elim x (w k)) P = 0)
    (polyFr f hf P).zeroTest
  apply hr.of_eq
  intro x
  rw [hP]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨w k,hk⟩
  · rintro ⟨v,hv⟩
    refine ⟨Encodable.encode v,?_⟩
    simpa only [w, Encodable.encodek, Option.getD_some] using hv
