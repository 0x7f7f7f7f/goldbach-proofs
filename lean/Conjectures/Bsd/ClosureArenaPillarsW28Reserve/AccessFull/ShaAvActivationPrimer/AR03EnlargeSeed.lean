import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaAvActivationPrimer.ARPortSize
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaAvActivationPrimer.AR02ImageFocus

/- Adapted from openai/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2
   ShaFiniteness and ShaAV/SF Arch/Snap, Pattern, Schedule, Enlarge and Seed.
   Copyright (c) OpenAI. SPDX-License-Identifier: Apache-2.0 -/

noncomputable section
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.Jets
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvImpossibleV1 Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2.Fixed Conjectures.Bsd.PriceFixed Conjectures.Bsd.PriceFixed.Fsq
open Conjectures.Bsd.ShaOpsExactSupportsFull Conjectures.Bsd.ShaOpsExactSupportsFull.Cross
open Conjectures.Bsd.ShaAccessExact Conjectures.Bsd.ShaAvJetsComplete.ArchExt
open Conjectures.Bsd.ShaAvActivationPrimer


namespace Conjectures.Bsd.ShaAvActivationPrimer.Photon

lemma reg_inverse {α : Type} (r : Reg α) (p : Equiv.Perm α) (w : TapeBits) :
    r ((r.gate p)⁻¹ w) = p⁻¹ (r w) := r.put_apply _ _

variable {dim d D : ℕ} [NeZero d] [NeZero D] (h : d ∣ D)

private lemma binaryV {α A : Type*} [AddCommGroup A] (P : ℕ → (α → A) → Prop)
    (step : ∀ {n} {f : α → A}, P n f → ∀ (b : α → ℤ), (∀ x, |b x| ≤ 1) →
      ∀ t, P (n+1) (fun x => f x + b x • t))
    {n : ℕ} {f : α → A} (hf : P n f)
    (k : ℕ) (m : α → ℕ) (hm : ∀ x, m x < 2^k) (t : A) :
    P (n+k) (fun x => f x + m x • t) := by
  induction k generalizing m t with
  | zero =>
    simpa [show ∀ x, m x = 0 by simpa using hm]
  | succ k ih =>
    have hb : ∀ x, |((m x % 2 : ℕ) : ℤ)| ≤ 1 := by intro x; rw [abs_le]; omega
    have p := ih (fun x => m x / 2)
      (fun x => by simpa [Nat.div_lt_iff_lt_mul (by decide : 0 < 2), ← pow_succ] using hm x)
      ((2:ℕ) • t)

    rw [show (fun x => f x + m x • t) =
        (fun x => f x + (m x / 2) • (2:ℕ) • t + ((m x % 2 : ℕ) : ℤ) • t) by
      funext x
      rw [natCast_zsmul, add_assoc, ← mul_smul, ← add_smul,
        show m x / 2 * 2 + m x % 2 = m x by omega]]
    exact step p _ hb t

private lemma binary_gridV {k : ℕ} (hD : D ≤ 2^k)
    (P : ℕ → (GridV dim D → GridV dim D) → Prop) (hzero : P 0 0)
    (step : ∀ {n} {f : GridV dim D → GridV dim D}, P n f → ∀ (b : GridV dim D → ℤ), (∀ x, |b x| ≤ 1) →
      ∀ t, P (n+1) (fun x => f x + b x • t)) :
    P (2*dim*k) id := by
  let e := GridV.ofCoord (n := D) (dim := dim)
  let f (s : Finset (Fin (2*dim))) (x : GridV dim D) :=
    e (fun j => if j ∈ s then e.symm x j else 0)
  have good (s) : P (s.card*k) (f s) := by
    induction s using Finset.induction with
    | empty =>
      rw [show f ∅ = 0 by funext; simp [f, ← Pi.zero_def]]
      simpa
    | @insert i s hi ih =>
      rw [Finset.card_insert_of_notMem hi, add_mul, one_mul]
      have next := binaryV P step ih k (fun x => (e.symm x i).val)
        (fun x => (ZMod.val_lt _).trans_le hD)
        (e (fun j => if j = i then 1 else 0))
      convert next using 1
      funext x
      apply e.symm.injective
      funext j
      by_cases h : j = i
      · subst j
        simp only [f, map_add, map_nsmul, e.symm_apply_apply, Pi.add_apply, Pi.smul_apply]
        simp [hi]
      · simp [f, h]
  simpa [show f Finset.univ = id by funext; simp [f]] using good Finset.univ

def residueV (y : GridV dim D) : GridV dim D := y - GridV.inc h (snapV h y)

lemma residue_addV (y : GridV dim D) (q : GridV dim d) :
    residueV h (y + GridV.inc h q) = residueV h y := by
  simp only [residueV, snap_addV, map_add, add_sub_add_right_eq_sub]

def patternPermV (v : GridV dim D → GridV dim d) : Equiv.Perm (GridV dim D) where
  toFun y := y + GridV.inc h (-(v (residueV h y)))
  invFun y := y + GridV.inc h (v (residueV h y))
  left_inv y := by dsimp only; rw [residue_addV, map_neg, neg_add_cancel_right]
  right_inv y := by dsimp only; rw [residue_addV, map_neg, add_neg_cancel_right]

namespace ScheduleV

variable (r : Reg (GridV dim D)) (f : GridV dim D → GridV dim D) (b : GridV dim D → ℤ)

def pos (w : TapeBits) := GridV.inc h (snapV h (r w)) + f (residueV h (r w))

lemma pos_orbit : OrbitV h (pos h r f) where
  loc := ⟨r.bits, fun _ _ hxy => by rw [pos, pos, r.dep hxy]⟩
  move q := by
    refine ⟨(r.gate (patternPermV h (fun _ => q)))⁻¹, fun w => ?_⟩
    rw [pos, pos, reg_inverse]
    change GridV.inc h (snapV h (r w + GridV.inc h q)) + f (residueV h (r w + GridV.inc h q)) = _
    rw [residue_addV, snap_addV, map_add, add_right_comm]

lemma pos_step (t : GridV dim D) :
    (fun w => pos h r f w + b (residueV h (r w)) • t) =
      pos h r (fun x => f x + b x • t) := by funext; rw [pos, pos, add_assoc]

lemma patternPerm_inv (v : GridV dim D → GridV dim d) (x : GridV dim D) :
    (patternPermV h v)⁻¹ x = x + GridV.inc h (v (residueV h x)) := rfl

def pattern : PatternV dim h h where
  start := pos h r f
  b w := b (residueV h (r w))
  gate q := r.gate (patternPermV h (fun x => b x • q))
  orbit z := by rw [pos_step]; exact pos_orbit ..
  action q w := by
    rw [pos, pos, reg_inverse, patternPerm_inv, residue_addV,
      snap_addV, map_add, add_right_comm, map_zsmul]
  keep q w := by rw [reg_inverse, patternPerm_inv, residue_addV]

end ScheduleV

open ScheduleV in
lemma scheduleV {k : ℕ} (hD : D ≤ 2^k) (r : Reg (GridV dim D))
    (P : ℕ → (TapeBits → GridV dim D) → Prop)
    (start : P 0 (fun w => GridV.inc h (snapV h (r w))))
    (step : ∀ n (p : PatternV dim h h), (∀ q, Based (p.gate q) r.bits) →
      (∀ w, |p.b w| ≤ 1) → P n p.start → ∀ t, P (n+1) (p.pos t)) :
    P (2*dim*k) r := by
  rw [show (r : TapeBits → GridV dim D) = pos h r id by funext; simp [pos, residueV]]
  refine binary_gridV hD (fun n f => P n (pos h r f)) ?_ ?_
  · rw [show pos h r 0 = _ from funext (fun _ => add_zero _)]
    exact start
  · intro n f hf b hb t
    rw [← pos_step]
    exact step n (pattern h r f b) (fun q => r.based _) (fun w => hb _) hf t

lemma coarse_orbitV (r : Reg (GridV dim D)) : OrbitV h (fun w => GridV.inc h (snapV h (r w))) := by
  convert ScheduleV.pos_orbit h r 0 using 1
  funext; simp [ScheduleV.pos]


end Conjectures.Bsd.ShaAvActivationPrimer.Photon

open NSA Pas
open Conjectures.Bsd.ShaAvJetsComplete hiding pair
open Conjectures.Bsd.ShaAvJetsComplete.JetsW3
open Conjectures.Bsd.ShaAccessExact.SceneVExact

namespace Conjectures.Bsd.ShaAvImpossibleV1.TapeFull

variable {D : Script} {S : SquareFull D} {t : TapeFull S}
  {A B : NSA.Obj.{0}} {p : HP D.S A} {q : HP D.S B} {X Y : t.Cut}

namespace Fresh

lemma top : t.Fresh p ⊤ := fun _ _ _ _ => le_top
lemma bot : t.Fresh p ⊥ := fun _ _ _ _ => (Stage.Obj.Hom.map_bot _).le

lemma inf (h : t.Fresh p X) (k : t.Fresh p Y) : t.Fresh p (X ⊓ Y) := by
  intro f a b c
  exact le_inf (((t.act f).map_mono inf_le_left).trans (h a b c))
    (((t.act f).map_mono inf_le_right).trans (k a b c))

lemma sup (h : t.Fresh p X) (k : t.Fresh p Y) : t.Fresh p (X ⊔ Y) := by
  intro f a b c
  rw [Stable, Stage.Obj.Hom.map_sup]
  exact sup_le_sup (h a b c) (k a b c)

lemma sub [HIdx A] [HIdx B] (h : t.Fresh p X) (q' : HP A B) : t.Fresh (hpSub p q') X := by
  rintro f a b ⟨g,rfl⟩
  exact h a b ⟨_,(OpAlg.inflate_subport p q' g).symm⟩

variable [t.Register]

lemma motion (h : t.Fresh p X) (g : Gate) : t.Fresh p (t.motion g X) := by
  intro f a b c
  have eq : t.act f * t.act (Op.gate g) = t.act (Op.gate g) * t.act f := by
    rw [← t.act_mul a (op_rat_gate _), ← t.act_mul (op_rat_gate _) a,
      (op_pure_commute_gate b g).eq]
  rw [Stable, motion_apply, ← Stage.Obj.Hom.mul_map, eq, Stage.Obj.Hom.mul_map]
  exact (t.act _).map_mono (h a b c)

lemma map [HIdx A] [HIdx B] (h : t.Fresh p X) {f : D.R} (hf : f.Rat D.n)
    (hb : OnPort q f) (ho : hpOrth p q) :
    t.Fresh p ((t.act f).map X) := by
  letI := D.ne
  intro g a b c
  have eq : g * f = f * g := by
    obtain ⟨G,rfl⟩ := c
    obtain ⟨F,rfl⟩ := hb
    exact (OpAlg.pure_commute_inflate ho ((OpAlg.inflate_pure p G).mp b) F).eq
  rw [Stable, ← Stage.Obj.Hom.mul_map, ← t.act_mul a hf, eq, t.act_mul hf a,
    Stage.Obj.Hom.mul_map]
  exact (t.act f).map_mono (h a b c)

end Fresh

lemma basis_fresh (t : TapeFull S) (p : HP D.S A) :
    IsBasisLattice {X | t.Fresh p X} where
  top_mem := Fresh.top
  bot_mem := Fresh.bot
  infClosed _ _ h k := Fresh.inf h k
  supClosed _ _ h k := Fresh.sup h k

end Conjectures.Bsd.ShaAvImpossibleV1.TapeFull

namespace Conjectures.Bsd.ShaAvActivationPrimer.Arch

open Set
def GateAddr (g : Gate) (p : Equiv.Perm ℕ) : Prop :=
  ∀ x i, g x (p i) = x i

private lemma exists_addr {I : Set ℕ} (p : Equiv.Perm ℕ)
    (h : ∀ i ∉ I, p i = i) (fin : I.Finite) :
    ∃ g : Gate, Based g I ∧ GateAddr g p := by
  let t := Equiv.arrowCongr p (Equiv.refl Bool)
  have ht : Based t I := {
    out := fun x i hi => congrArg x (p.symm_apply_eq.mpr (h i hi).symm)
    agree := fun {_ _} e i hi => e (p.symm i) (by
      by_contra hn
      have eq := h _ hn
      rw [p.apply_symm_apply] at eq
      exact hn (eq ▸ hi)) }
  exact ⟨⟨t, fin.toFinset, by rwa [fin.coe_toFinset]⟩, ht,
    fun x i => congrArg x (p.symm_apply_apply i)⟩

private lemma exists_addr_between (e f : ℕ ↪ ℕ) {I : Set ℕ} (fin : I.Finite) :
    ∃ g : Gate, Based g (e '' I ∪ f '' I) ∧
      ∃ p : Equiv.Perm ℕ, GateAddr g p ∧ ∀ i ∈ I, p (e i) = f i := by
  classical
  let S := e '' I ∪ f '' I
  let E : I → S := fun i => ⟨e i, .inl ⟨i, i.property, rfl⟩⟩
  let F : I → S := fun i => ⟨f i, .inr ⟨i, i.property, rfl⟩⟩
  have := fin.fintype
  obtain ⟨p, h⟩ := Equiv.Perm.exists_extending_pair E F
    (fun _ _ k => Subtype.ext (e.injective (congrArg Subtype.val k)))
    (fun _ _ k => Subtype.ext (f.injective (congrArg Subtype.val k)))
  obtain ⟨g, hon, addr⟩ := exists_addr (I := S) (Equiv.Perm.ofSubtype p)
    (fun _ hi => Equiv.Perm.ofSubtype_apply_of_not_mem p hi)
    ((fin.image e).union (fin.image f))
  refine ⟨g, hon, _, addr, fun i hi => ?_⟩
  change Equiv.Perm.ofSubtype p (E ⟨i, hi⟩) = _
  simp [h, F]

lemma avoid (I B : Finset ℕ) {J : Finset ℕ} (d : Disjoint J B) :
    ∃ (g : Gate) (p : Equiv.Perm ℕ), Based g (J : Set ℕ)ᶜ ∧ GateAddr g p ∧
      Disjoint (I.map p.toEmbedding) B := by
  let k := (I ∪ J).sup id + 1
  let e : ℕ ↪ ℕ := ⟨fun i => k + i, fun _ _ => Nat.add_left_cancel⟩
  have he (i : ℕ) : e i ∉ I ∪ J := by
    intro h
    have : e i ≤ (I ∪ J).sup id := Finset.le_sup (f := id) h
    change k+i ≤ _ at this
    omega
  obtain ⟨g, hg,p,hp,h⟩ := exists_addr_between e (.refl ℕ) B.finite_toSet
  refine ⟨g,p, hg.mono ?_, hp, Finset.disjoint_left.mpr ?_⟩
  · rintro _ (⟨i, -, rfl⟩ | ⟨i, hi, rfl⟩) hJ
    · exact he i (Finset.mem_union_right _ hJ)
    · exact Finset.disjoint_left.mp d hJ hi
  intro j hj hb
  obtain ⟨i,hi,hij⟩ := Finset.mem_map.mp hj
  have : e j = i := p.injective ((h j hb).trans hij.symm)
  subst i
  exact he j (Finset.mem_union_left _ hi)


section Candidate
variable [FlagTheory.{1}] {D : Script} {S : SquareFull D} {A : NSA.Obj.{0}}
  (t : TapeFull S) (m : Meter (F t.Cut)) (p : HP D.S A)
/-- A competitor for the variational problem. -/
structure Candidate (x : F t.Cut) : Prop where
  simple : Simple x
  cap : InCap (-C0) C0 x
  recipe : ∃ I : Finset ℕ, ∀ r, t.Recipe m I (cut x r)
  spare : ∃ (B : NSA.Obj.{0}) (u : HP D.S B), SmallPort B D.n ∧
    ∀ q : HP D.S A, hpOrth q u → hpOrth q p ∧ ∀ r, t.Fresh q (cut x r)

/-- Symmetries of a comparator. -/
structure Symmetric (J : Set ℕ) (X : F t.Cut) : Prop where
  gate ⦃g : Gate⦄ : Based g Jᶜ → ∀ r, t.Stable (Op.gate g) (cut X r)
  pure ⦃f : D.R⦄ : Op.Good D.n f → f.cost D.n ≤ 0 → f.Pure →
    ∀ r, t.Stable f (cut X r)

/-- A competitor avoiding designated bits and port. -/
structure Clean (T : Finset ℕ) (x : F t.Cut) : Prop extends Candidate t m p x where
  avoids : ∃ I : Finset ℕ, Disjoint I T ∧ ∀ r, t.Recipe m I (cut x r)
  fresh (r) : t.Fresh p (cut x r)
end Candidate


variable [FlagTheory.{1}] {D : Script} {S : SquareFull D} {A : NSA.Obj.{0}}
  {t : TapeFull S} {m : Meter (F t.Cut)} {p : HP D.S A} {x X : F t.Cut}

def objective (t : TapeFull S) (c : ℝ) (X x : F t.Cut) :=
  dist x X ^ 2 + spread t.ht x / c

theorem spread_nonneg (hv : t.Valid) (ht : t.ht ⊤ = 0) (h : ∀ r, t.Small (cut x r)) :
    0 ≤ spread t.ht x := by
  refine MeasureTheory.integral_nonneg fun r => ?_
  simp only [AR.layer, ht, ite_self, sub_zero]
  exact Conjectures.Bsd.ShowCurtain.tape_ht_nonneg t hv (h r)

lemma Candidate.near_min_of_clean (h : Candidate t m p x) {T : Finset ℕ}
    (nonneg : ∀ y, Candidate t m p y → 0 ≤ spread t.ht y)
    (clean : ∀ y, Candidate t m p y → ∃ z, Clean t m p T z ∧
      dist z X = dist y X ∧ spread t.ht z ≤ spread t.ht y)
    {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ z, Clean t m p T z ∧ ∀ y, Candidate t m p y →
      objective t c X z ≤ objective t c X y + ε := by
  let s := objective t c X '' {y | Candidate t m p y}
  have hb : BddBelow s := by
    refine ⟨0,?_⟩
    rintro _ ⟨y, hy : Candidate _ _ _ _, rfl⟩
    exact add_nonneg (sq_nonneg _) (div_nonneg (nonneg y hy) hc.le)
  obtain ⟨_,⟨y,hy,rfl⟩,hmin⟩ := exists_lt_of_csInf_lt (s := s) ⟨_,_,h,rfl⟩
    (lt_add_of_pos_right _ hε)
  obtain ⟨z,hz,hd,hc'⟩ := clean y hy
  refine ⟨z,hz,fun w hw => ?_⟩
  calc
    _ ≤ objective t c X y := by unfold objective; rw [hd]; gcongr
    _ ≤ sInf s + ε := hmin.le
    _ ≤ _ := add_le_add_left (csInf_le hb ⟨_,hw,rfl⟩) _

end Conjectures.Bsd.ShaAvActivationPrimer.Arch

open Conjectures.Bsd.FsRebuildFixed.OpExt
open Conjectures.Bsd.ShowCurtain (tape_ht_nonneg tape_deg_nil)
open Stage.Obj
local instance srcNF {u : ParamV} (a : ActDataV u) : NumberField a.K := a.nf
local instance srcGal {u : ParamV} (a : ActDataV u) : IsGalois ℚ a.K := a.gal
local instance srcIdx {u : ParamV} (a : ActDataV u) : NSA.HIdx a.S := a.idx

namespace Conjectures.Bsd.ShaAvImpossibleV1.TapeFull

variable {D : Script} {S : SquareFull D} {t : TapeFull S} {X Y : t.Cut}
  [v : Fact t.Valid] {f : D.R}

lemma ht_map_le (hf : f.Good D.n) (h : t.Small X) :
    t.ht ((t.act f).map X) ≤ t.ht X + f.cost D.n * len ((t.act f).map X) := by
  have b := v.out.cheap_bot
  have he := Tp.ht_grade' t v.out hf h b.1
  have hn := tape_ht_nonneg t v.out ((v.out.delay_good []).inf h (v.out.small_comap hf b.1))
  simp only [sup_bot_eq, b.2, add_zero, len_bot, sub_zero] at he
  exact (le_add_of_nonneg_left hn).trans he

lemma small_adm (h : t.Small X) : t.Adm X := subset_closure h

lemma scalar_eq {a : Hy D.K} (ha : a ≠ 0)
    (hr : Op.Rat D.n (Op.scalar (S := D.S) (G := Gate) a)) (h : t.Small X) :
    (t.act (Op.scalar a)).map X = X := by
  letI := D.field
  letI := D.numberField
  letI := D.idx
  letI := D.ne
  have hri : Op.Rat D.n (Op.scalar (S := D.S) (G := Gate) a⁻¹) := Conjectures.Bsd.FsRebuildFixed.OpExt.Rat.inv hr
  refine (v.out.stable_scalar hr ⟨a,rfl⟩ (small_adm h)).antisymm ?_
  have hi := v.out.stable_scalar hri ⟨a⁻¹,rfl⟩ (small_adm h)
  have e := (t.act (Op.scalar a)).map_mono hi
  rwa [← Hom.mul_map, ← t.act_mul hr hri, ← scalar_mul, mul_inv_cancel₀ ha,
    scalar_one, t.act_one, Hom.one_map] at e

lemma Sp.fresh {A : NSA.Obj.{0}} (h : t.Sp X) (hx : t.Small X)
    (p : HP D.S A) : t.Fresh p X := by
  letI := D.field
  letI := D.numberField
  letI := D.idx
  letI := D.ne
  intro f hf hp _
  obtain ⟨a,ha,hg,hm⟩ := hf
  have hr : f.Rat D.n := ⟨a,ha,hg,hm⟩
  have hc := OpAlg.Good.rat hg
  have e := h hm (OpAlg.pure_mul (OpAlg.pure_scalar a) hp)
  rwa [Stable, (scalar_commute a f).eq, t.act_mul hr hc, Hom.mul_map,
    scalar_eq ha hc hx] at e

variable [FlagTheory.{1}] {m : Meter (F t.Cut)}

end Conjectures.Bsd.ShaAvImpossibleV1.TapeFull

namespace Conjectures.Bsd.ShaAvActivationPrimer.Arch

lemma Candidate.small [FlagTheory.{1}] {D : Script} {S : SquareFull D} {t : TapeFull S}
    [Fact t.Valid] {m : Meter (F t.Cut)} {A : NSA.Obj.{0}} {p : HP D.S A} {x : F t.Cut}
    (h : Candidate t m p x) (hm : t.Calibrated m) (r) : t.Small (cut x r) :=
  (h.recipe.choose_spec r).small_ar hm

namespace Canvas

variable [FlagTheory.{1}] {u : ParamV} {D : ActDataV u} {S : SquareFull D.script}
    {t : TapeFull S} {m : Meter (F t.Cut)} {M : Type} {l : LayoutV u M}
    {A B : NSA.Obj.{0}} {q : HP D.S B} {Y : F t.Cut} {b : ℝ}

def SourceV (m : Meter (F t.Cut)) (l : LayoutV u M) (q : HP D.S B)
    (Y : F t.Cut) (b : ℝ) : Prop :=
  ∃ (z : Chamber) (f : D.script.R), z.On l.y.bits ∧ t.Auto l.y.bits f ∧ OnPort q f ∧
    f.cost D.n ≤ b ∧ Y = warp (t.act f) (m.eval z)

lemma SourceV.recipe (h : SourceV m l q Y b) (r) :
    t.Recipe m l.y.bits (cut Y r) := by
  obtain ⟨z,f,hz,hf,-,-,rfl⟩ := h
  rw [cut_warp_of_bijective _ _ hf.bij]
  exact .map hf (.ray hz r)

variable [Fact t.Valid] (hm : t.Calibrated m)
include hm

lemma SourceV.ht (h : SourceV m l q Y b) (hb : 0 ≤ b) (r) :
    t.ht (cut Y r) ≤ b := by
  obtain ⟨z,f,-,hf,-,hc,rfl⟩ := h
  rw [cut_warp_of_bijective _ _ hf.bij]
  have he := hm.cheap_eval_ar z r
  refine (TapeFull.ht_map_le hf.good he.1).trans ?_
  rw [he.2,zero_add]
  exact (mul_le_mul hc ((len_mono le_top).trans_eq (show len (⊤ : t.Cut) = 1 from t.total_cut)) (len_nonneg _) hb).trans_eq (mul_one b)

lemma SourceV.fresh [HIdx A] [HIdx B] (h : SourceV m l q Y b) {p : HP D.S A}
    (ho : hpOrth p q) (r) : t.Fresh p (cut Y r) := by
  obtain ⟨z,f,-,hf,hq,-,rfl⟩ := h
  rw [cut_warp_of_bijective _ _ hf.bij]
  exact ((hm.inv_eval_ar z r).fresh (hm.cheap_eval_ar z r).1 p).map hf.rat hq ho

end Canvas
end Conjectures.Bsd.ShaAvActivationPrimer.Arch

/- Address changes on the actual tape. The dial calculation is shared with
   the recoding argument of PV03Pair and AL01Account. -/
namespace Conjectures.Bsd.ShaAvActivationPrimer.Arch
open Set
private lemma gateAddr_agree {g : Gate} {p : Equiv.Perm ℕ} (h : GateAddr g p)
    {I J : Set ℕ} (hIJ : ∀ i, i ∈ I ↔ p i ∈ J) (x y : TapeBits) :
    Agree I x y ↔ Agree J (g x) (g y) := by
  constructor
  · intro e j hj
    obtain ⟨i, rfl⟩ := p.surjective j
    rw [h, h]
    exact e i ((hIJ i).mpr hj)
  · intro e i hi
    rw [← h x i, ← h y i]
    exact e _ ((hIJ i).mp hi)


lemma GateAddr.conjugate {g : Gate} {p : Equiv.Perm ℕ} (a : GateAddr g p)
    {h : Gate} {I : Set ℕ} (hh : Based h I) : Based (g * h * g⁻¹ : Gate) (p '' I) := by
  have e (w : TapeBits) (i : ℕ) : g⁻¹ w i = w (p i) := by
    rw [← a (g⁻¹ w) i]
    have k : g (g⁻¹ w) = w := by rw [← Gate.mul_apply, mul_inv_cancel]; rfl
    rw [k]
  constructor
  · intro w j hj
    obtain ⟨i,rfl⟩ := p.surjective j
    rw [Gate.mul_apply, Gate.mul_apply, a, hh.out _ (by exact fun hi => hj ⟨_,hi,rfl⟩), e]
  · intro w w' hw j hj
    obtain ⟨i,hi,rfl⟩ := hj
    rw [Gate.mul_apply, Gate.mul_apply, Gate.mul_apply, Gate.mul_apply, a, a]
    exact hh.agree (fun k hk => by rw [e,e]; exact hw _ ⟨_,hk,rfl⟩) _ hi

def relabelChamber (g : Gate) (p : Equiv.Perm ℕ) (z : Chamber) : Chamber :=
  ⟨g * z.gate * g⁻¹, z.vec.embDomain p.toEmbedding⟩

lemma GateAddr.rename_on {g : Gate} {p : Equiv.Perm ℕ} (a : GateAddr g p)
    {z : Chamber} {I : Set ℕ} (h : z.On I) : (relabelChamber g p z).On (p '' I) := by
  refine ⟨a.conjugate h.gate,?_⟩
  intro j hj
  change j ∈ (z.vec.embDomain p.toEmbedding).support at hj
  rw [Finsupp.support_embDomain] at hj
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
  exact ⟨_,h.support hi,rfl⟩

section
variable {X : Type 1} [Flags X] [FlagTheory.{1}] (m : Meter X)
private lemma act_dial_single' {g : Gate} {i j : ℕ}
    (pos : ∀ x y, Agree {i} x y ↔ Agree {j} (g x) (g y))
    (neg : ∀ x y, Agree {i}ᶜ x y ↔ Agree {j}ᶜ (g x) (g y)) (t : ℝ) :
    m.act g (m.dial (Finsupp.single i t)) = m.dial (Finsupp.single j t) := by
  rcases le_total 0 t with ht | ht
  · have e (k : ℕ) : Finsupp.single k t = t • ones {k} := by
      simp [ones, Finsupp.smul_single]
    rw [e, e, m.dial_smul_ar ht, m.dial_smul_ar ht, Meter.act, gateAct_dil',
      m.pos {i} {j} g (by simpa using pos)]
  · have e (k : ℕ) : Finsupp.single k t = (-t) • -ones {k} := by
      simp [ones, Finsupp.smul_single]
    rw [e, e, m.dial_smul_ar (neg_nonneg.mpr ht), m.dial_smul_ar (neg_nonneg.mpr ht),
      Meter.act, gateAct_dil', m.neg {i} {j} g (by simpa using neg)]

private lemma act_dial_emb' {g : Gate} (a : Vec) (e : ℕ ↪ ℕ)
    (h : ∀ i ∈ a.support, ∀ t : ℝ,
      m.act g (m.dial (Finsupp.single i t)) = m.dial (Finsupp.single (e i) t)) :
    m.act g (m.dial a) = m.dial (a.embDomain e) := by
  have aux (S : Finset ℕ) (hs : S ⊆ a.support) :
      let b := ∑ i ∈ S, Finsupp.single i (a i)
      m.act g (m.dial b) = m.dial (b.embDomain e) := by
    dsimp only
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, Finsupp.embDomain_zero, m.dial_zero]
      exact gateAct_zero' m.action g
    | @insert i S hi ih =>
      obtain ⟨hi', hs⟩ := Finset.insert_subset_iff.mp hs
      rw [Finset.sum_insert hi, Finsupp.embDomain_add, Finsupp.embDomain_single,
        m.dial_add_ar, m.dial_add_ar, ← h i hi', ← ih hs]
      exact gateAct_cadd' ..
  have eq : ∑ i ∈ a.support, Finsupp.single i (a i) = a := Finsupp.sum_single _
  simpa only [eq] using aux a.support Finset.Subset.rfl

private lemma act_addr' {g : Gate} {p : Equiv.Perm ℕ}
    (hg : GateAddr g p) (a : Vec) :
    m.act g (m.dial a) = m.dial (a.embDomain p.toEmbedding) := by
  apply act_dial_emb'
  intro i _ t
  apply act_dial_single' <;> exact gateAddr_agree hg (fun _ => by simp)


lemma act_eval_addr {g : Gate} {p : Equiv.Perm ℕ} (hg : GateAddr g p) (z : Chamber) :
    m.act g (m.eval z) = m.eval (relabelChamber g p z) := by
  simp only [Meter.eval, relabelChamber, ← act_addr' m hg, Meter.act]
  rw [← gateAct_mul', ← gateAct_mul', inv_mul_cancel_right]

lemma ch_addr {g : Gate} {p : Equiv.Perm ℕ} (hg : GateAddr g p) {I : Set ℕ}
    {x : X} (h : m.Ch I x) : m.Ch (p '' I) (m.act g x) := by
  obtain ⟨z,hz,rfl⟩ := h
  exact ⟨_,hg.rename_on hz,(act_eval_addr m hg z).symm⟩

lemma act_dial_off {I J : Set ℕ} {g : Gate} (hg : Based g I) (d : Disjoint I J)
    {a : Vec} (ha : (a.support : Set ℕ) ⊆ J) : m.act g (m.dial a) = m.dial a := by
  classical
  have h := act_dial_emb' m (g := g) a (.refl ℕ)
  rw [Finsupp.embDomain_refl] at h
  apply h
  intro i hi t
  have hn : i ∉ I := Set.disjoint_left.mp d.symm (ha hi)
  apply act_dial_single'
  · intro x y
    simp only [Agree, Set.mem_singleton_iff, forall_eq, Function.Embedding.refl_apply, hg.out _ hn]
  · intro x y
    constructor
    · intro e j hj
      by_cases hji : j ∈ I
      · exact hg.agree (fun k hk => e k (show k ≠ i from fun h => hn (h ▸ hk))) _ hji
      rw [hg.out _ hji, hg.out _ hji]
      exact e _ hj
    · intro e
      have hinv : Based (g⁻¹ : Gate) I := by
        have eg (w : TapeBits) : g (g⁻¹ w) = w := by rw [← Gate.mul_apply, mul_inv_cancel]; rfl
        constructor
        · intro w j hj
          rw [← hg.out (g⁻¹ w) hj, eg]
        · intro u v huv
          let w : TapeBits := fun k => if k ∈ I then g⁻¹ u k else g⁻¹ v k
          have hgw : g w = v := by
            funext k
            by_cases hk : k ∈ I
            · rw [hg.agree (x := w) (y := g⁻¹ u) (fun k hk => by simp [w,hk]) _ hk, eg]
              exact huv _ hk
            · rw [hg.out _ hk, show w k = g⁻¹ v k by simp [w,hk], ← hg.out (g⁻¹ v) hk, eg]
          have ew : w = g⁻¹ v := by
            rw [← hgw, ← Gate.mul_apply, inv_mul_cancel]
            rfl
          intro k hk
          rw [← ew]
          simp [w,hk]
      intro j hj
      by_cases hj' : j ∈ I
      · have he := hinv.agree (x := g x) (y := g y)
          (fun k hk => e k (show k ≠ i from fun h => hn (h ▸ hk))) _ hj'
        rwa [← Gate.mul_apply, ← Gate.mul_apply, inv_mul_cancel] at he
      simpa only [hg.out _ hj'] using e _ hj

end
end Conjectures.Bsd.ShaAvActivationPrimer.Arch

namespace Conjectures.Bsd.ShaAvImpossibleV1.TapeFull
open Conjectures.Bsd.ShaAvActivationPrimer.Arch
variable {D : Script} {S : SquareFull D} {t : TapeFull S} [t.Register]
  {I : Set ℕ} {g : Gate} {p : Equiv.Perm ℕ}

lemma Auto.rename {f : D.R} (hf : t.Auto I f) (a : GateAddr g p) :
    t.Auto (p '' I) (Op.gate g * f * Op.gate g⁻¹) where
  good := OpAlg.Good.mul (OpAlg.Good.mul (OpAlg.good_gate _) hf.good) (OpAlg.good_gate _)
  bij := by
    rw [t.act_mul (OpAlg.Rat.mul (op_rat_gate _) hf.rat) (op_rat_gate _),
      t.act_mul (op_rat_gate _) hf.rat]
    exact ((t.act_gate_bijective g).comp hf.bij).comp (t.act_gate_bijective _)
  supp := by
    refine OpAlg.supported_mono (OpAlg.supported_mul
      (OpAlg.supported_mul (OpAlg.supported_gate g) hf.supp) (OpAlg.supported_gate g⁻¹)) ?_
    rintro _ ⟨_,⟨y,(hy : _ = g),x,hx,rfl⟩,_,(rfl : _ = g⁻¹),rfl⟩
    subst y
    exact a.conjugate hx

variable [FlagTheory.{1}] {m : Meter (F t.Cut)}

lemma Recipe.rename {X : t.Cut} (h : t.Recipe m I X) (hm : t.Calibrated m) (a : GateAddr g p) :
    t.Recipe m (p '' I) (t.motion g X) := by
  induction h with
  | bot =>
    rw [(t.motion g).toOrderIso.map_bot]
    exact .bot
  | top =>
    rw [(t.motion g).toOrderIso.map_top]
    exact .top
  | ray hz r =>
    rw [← hm.action, ← gateAct_cut']
    rw [← Meter.act, act_eval_addr m a]
    exact Recipe.ray (a.rename_on hz) r
  | proj hf hp hi =>
    have he := (t.act_commute (OpAlg.Good.rat hf) (op_rat_gate g) (op_pure_commute_gate hp _)).symm.eq
    rw [motion_apply, ← Hom.map_top, ← Hom.mul_map, he, Hom.mul_map,
      Hom.map_top, Hom.range_eq_top.mpr (t.act_gate_bijective g).2, Hom.map_top]
    exact .proj hf hp hi
  | map hf _ ih =>
    refine Eq.mp ?_ (Recipe.map (hf.rename a) ih)
    rw [motion_apply, motion_apply, ← Hom.mul_map, ← Hom.mul_map,
      ← t.act_mul (op_rat_gate _) hf.rat, ← t.act_mul (hf.rename a).rat (op_rat_gate _),
      mul_assoc, ← OpAlg.gate_mul, inv_mul_cancel, OpAlg.gate_one, mul_one]
  | inf _ _ h₁ h₂ =>
    rw [(t.motion g).toOrderIso.map_inf]
    exact .inf h₁ h₂
  | sup _ _ h₁ h₂ =>
    rw [(t.motion g).toOrderIso.map_sup]
    exact .sup h₁ h₂

end Conjectures.Bsd.ShaAvImpossibleV1.TapeFull

namespace Conjectures.Bsd.ShaAvActivationPrimer.Arch
open Set
variable {I J : Set ℕ} {g h : Gate}

lemma gate_commute_disjoint (hg : Based g I) (hh : Based h J) (d : Disjoint I J) :
    Commute g h := by
  have e : ∀ w, (g*h) w = (h*g) w := by
    intro w
    funext i
    rw [Gate.mul_apply, Gate.mul_apply]
    by_cases hi : i ∈ I
    · rw [hh.out _ (Set.disjoint_left.mp d hi)]
      exact hg.agree (fun j hj => hh.out w (Set.disjoint_left.mp d hj)) _ hi
    rw [hg.out _ hi]
    by_cases hj : i ∈ J
    · exact (hh.agree (fun j hj' => hg.out w (Set.disjoint_left.mp d.symm hj')) _ hj).symm
    rw [hh.out w hj, hh.out _ hj, hg.out _ hi]
  change g*h = h*g
  generalize (g*h) = a at e ⊢
  generalize (h*g) = b at e ⊢
  cases a
  cases b
  congr
  exact Equiv.ext e

lemma eval_disjoint {X : Type 1} [Flags X] [FlagTheory.{1}] (m : Meter X)
    {z : Chamber} (hz : z.On I) (hg : Based g J) (d : Disjoint I J) :
    m.act g (m.eval z) = m.eval z := by
  rw [Meter.eval, Meter.act, ← gateAct_mul',
    (gate_commute_disjoint hg hz.gate d.symm).eq, gateAct_mul']
  exact congrArg (gateAct m.action z.gate) (act_dial_off m hg d.symm hz.support)

lemma fresh_address (A I B : Finset ℕ) (d : Disjoint I A) :
    ∃ (g : Gate) (p : Equiv.Perm ℕ), Based g (I : Set ℕ)ᶜ ∧ GateAddr g p ∧
      Disjoint B (A.map p.toEmbedding) := by
  let k := (I ∪ B).sup id + 1
  let e : ℕ ↪ ℕ := ⟨fun i => k+i, fun _ _ => Nat.add_left_cancel⟩
  have he (i) : e i ∉ I ∪ B := by
    intro hi
    have h : e i ≤ (I ∪ B).sup id := Finset.le_sup (f := id) hi
    change (I ∪ B).sup id + 1 + i ≤ _ at h
    omega
  obtain ⟨g,hg,p,hp,eq⟩ := exists_addr_between (.refl ℕ) e A.finite_toSet
  refine ⟨g,p,hg.mono ?_,hp,Finset.disjoint_left.mpr ?_⟩
  · rintro _ (⟨i,hi,rfl⟩|⟨i,_,rfl⟩) hI
    · exact Finset.disjoint_left.mp d hI hi
    · exact he i (Finset.mem_union_left _ hI)
  intro j hj h
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp h
  exact he i (Finset.mem_union_right _ (show e i ∈ B from (eq i hi) ▸ hj))

lemma piece_pure {D : Script} (f : D.R) (x : Gate) : (piece f x).Pure := by
  classical
  letI := D.idx
  obtain ⟨r,av,ha⟩ := op_exists_pay f
  refine (supported_iff_pay (t := {1}) (piece_pay x ha)).mpr ?_
  refine Filter.Eventually.of_forall fun k i j g hg => ?_
  by_contra he
  have hn : (1 : Gate) ≠ g := Ne.symm he
  exact hg (by simp [Matrix.map_apply, MonoidAlgebra.coeff_single, hn, Ne.symm hn])

lemma gate_commute_supported {D : Script} {f : D.R} (hf : f.Good D.n)
    (hs : f.Supported {x | Based x I}) (hg : Based g J) (d : Disjoint I J) :
    Commute f (Op.gate g) := by
  classical
  letI := D.field
  letI := D.numberField
  letI := D.idx
  letI := D.ne
  obtain ⟨R,hR,hfR⟩ := hf.supp
  let t := (hR.inter_of_left {x | Based x I}).toFinset
  have ht : f.Supported (t : Set Gate) := by
    obtain ⟨r,av,ha⟩ := op_exists_pay f
    apply (supported_iff_pay ha).mpr
    exact Filter.Eventually.mono (((supported_iff_pay ha).mp hfR).and
      ((supported_iff_pay ha).mp hs)) fun k h i j x hn =>
        (Set.Finite.mem_toFinset _).mpr ⟨h.1 i j x hn,h.2 i j x hn⟩
  rw [Supported.expand ht]
  apply Commute.sum_left
  intro x hx
  refine (Pure.commute (piece_pure (D := D) f x) g).mul_left ?_
  have h : x ∈ R ∩ {x | Based x I} := (Set.Finite.mem_toFinset _).mp hx
  rw [Commute, SemiconjBy, ← OpAlg.gate_mul, ← OpAlg.gate_mul, (gate_commute_disjoint h.2 hg d).eq]

end Conjectures.Bsd.ShaAvActivationPrimer.Arch

namespace Conjectures.Bsd.ShaAvImpossibleV1.TapeFull
open Conjectures.Bsd.ShaAvActivationPrimer.Arch
variable {D : Script} {S : SquareFull D} {t : TapeFull S} [t.Register] [FlagTheory.{1}]
    {m : Meter (F t.Cut)} {I J : Set ℕ} {g : Gate} {X : t.Cut}

lemma Recipe.stable_gate (h : t.Recipe m I X) (hm : t.Calibrated m)
    (hg : Based g J) (d : Disjoint I J) : t.Stable (Op.gate g) X := by
  induction h with
  | bot => exact Hom.Stable.bot
  | top => exact Hom.Stable.top
  | ray hz r => exact hm.stable_gate_of_act (eval_disjoint m hz hg d) r
  | proj hf hp _ =>
    rw [← Hom.map_top]
    have e := (t.act_commute (OpAlg.Good.rat hf) (op_rat_gate g) (op_pure_commute_gate hp g)).symm.eq
    rw [Stable, ← Hom.mul_map, e, Hom.mul_map]
    exact (t.act _).map_mono le_top
  | map hf _ ih =>
    have e := (t.act_commute hf.rat (op_rat_gate g) (gate_commute_supported hf.good hf.supp hg d)).symm.eq
    rw [Stable, ← Hom.mul_map, e, Hom.mul_map]
    exact (t.act _).map_mono ih
  | sup _ _ a b => exact Hom.Stable.sup a b
  | inf _ _ a b => exact Hom.Stable.inf a b

end Conjectures.Bsd.ShaAvImpossibleV1.TapeFull

open Conjectures.Bsd.ShaAvActivationPrimer.Photon
open ProbabilityTheory

namespace Conjectures.Bsd.ShaAvActivationPrimer.Blocks
variable {L : Type 1} [RankLat L] [FlagTheory.{1}] {ι : Type} [Fintype ι] (b : Blocks L ι)

lemma clip_mix (x : ι → F L) (a c : ℝ) :
    clip (b.mix x) a c = b.mix (fun i => clip (x i) a c) := by
  apply cut_ext'
  intro t
  simp only [CutTheory.cut_clip,b.cut_mix]
  split_ifs
  · exact b.split_top.symm
  · rfl
  · exact b.split_bot.symm

lemma Fits.clip {b : Blocks L ι} {x : F L} (h : b.Fits x) (a c : ℝ) :
    b.Fits (AR.clip x a c) := by
  intro t
  rw [CutTheory.cut_clip]
  split_ifs
  · exact b.split_top
  · exact h _
  · exact b.split_bot

end Conjectures.Bsd.ShaAvActivationPrimer.Blocks

namespace Conjectures.Bsd.ShaAvImpossibleV1.Meter
variable [FlagTheory.{1}] {L : Type 1} [RankLat L] {ι : Type} [Fintype ι]
    {m : Meter (F L)} {b : Blocks L ι}

lemma clip_act (m : Meter (F L)) (g : Gate) (x : F L) (a c : ℝ) :
    clip (m.act g x) a c = m.act g (clip x a c) := by
  apply cut_ext'
  intro t
  simp only [act, CutTheory.cut_clip,gateAct_cut']
  split_ifs <;> simp

lemma Splits.clip_mix_f [Nonempty ι] (hm : m.Splits b) {α β : Type}
    (u : Param) (a c : ℝ) {r : ι → TapeBits → α} {s : ι → TapeBits → β}
    (hr : ∀ i, Balanced (r i)) (hs : ∀ i, Balanced (s i))
    (h : ∀ i x y, r i x = r i y → s i x = s i y)
    (orth : ∀ {I J : Finset ℕ} {x y}, Disjoint I J → m.Ch I x → m.Ch J y →
      pair x (clip y a c) = 0) :
    let coarse := b.mix (fun i => m.f u (s i))
    let fine := b.mix (fun i => m.f u (r i))
    pair coarse (clip coarse a c) ≤ pair fine (clip coarse a c) := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  choose e he using fun i => eq_of_finer (hr i) (hs i) (h i)
  obtain ⟨p,-⟩ := (hs j).exists_reg_fresh ∅
  obtain ⟨q,d⟩ := ((hr j).equiv (e j)).snd.exists_reg_fresh p.bits
  let both := fun w => (p w, q w)
  have hb : Balanced both := (p.prod q d.symm).balanced
  choose g hg using fun i => balanced_exists_gate ((hr i).equiv (e i)) hb
  have er (i) : m.f u (r i) = m.act (g i) (m.f u both) := by
    refine (m.act_f u _ hb (hr i) (fun x y => ?_)).symm
    rw [← hg i, ← hg i, (e i).injective.eq_iff]
  have es (i) : m.f u (s i) = m.act (g i) (m.f u p) := by
    refine (m.act_f u _ p.balanced (hs i) (fun x y => ?_)).symm
    have k (w) : s i (g i w) = p w := (he i _).symm.trans (congrArg Prod.fst (hg i w))
    rw [k,k]
  dsimp only
  rw [funext er, funext es, b.clip_mix]
  simp_rw [clip_act]
  have fits := (hm.fits_f u p).clip a c
  rw [hm.pair_mix_act g (hm.fits_f u _) fits, hm.pair_mix_act g (hm.fits_f u _) fits]
  have hd := orth d (m.ch_f u q.balanced q.dep) (m.ch_f u p.balanced p.dep)
  unfold both
  rw [m.f_prod u (r := p) (s := q) hb]
  simpa only [hd, add_zero] using pair_cadd (m.f u p) (m.f u q) (clip (m.f u p) a c)

end Conjectures.Bsd.ShaAvImpossibleV1.Meter

namespace Conjectures.Bsd.ShaAvActivationPrimer.Arch

lemma seed_Y_budget (u : ParamV) : 4 * seedErrV u * (u.Y : ℝ) ≤ 1/2 := by
  have hl := param_L_pos_V u
  have ht : (u.t : ℝ) ≤ u.L := by
    have hb := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    change (u.base.t : ℝ) ≤ u.base.h * 100
    rw [param_h_eq]
    nlinarith [Nat.cast_nonneg (α := ℝ) u.base.t]
  have hY : (u.Y : ℝ) ≤ u.L ^ (1e-8:ℝ) :=
    u.y_small.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) ht (by norm_num))
  have hk : 8 ≤ u.L ^ ((1/3:ℝ) - 1e-8) := by
    have e := Real.rpow_le_rpow (Real.exp_pos _).le (param_exp_le_L u.base)
      (show 0 ≤ (1/3:ℝ) - 1e-8 by norm_num)
    rw [← Real.exp_mul] at e
    linarith [Real.add_one_le_exp (1e100 * ((1/3:ℝ) - 1e-8))]
  rw [Real.rpow_sub hl, le_div_iff₀ (by positivity)] at hk
  rw [seedErrV, ← mul_div_assoc, mul_one, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith only [hY,hk]

private theorem log_card_pΓ (u : ParamV) :
    Real.log (Nat.card (pΓ u)) = (pSteps u : ℝ) * u.h := by
  have hD : u.D = 2 ^ (100 * Param.B * (u.t * (1 + u.dim))) := (Param.pow2Aux _).2
  rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, ZMod.card, hD, ← pow_mul,
    Nat.cast_pow, Real.log_pow, show u.h = (u.t : ℝ) * Real.log 2 from param_h_eq u.base]
  unfold pSteps
  push_cast
  ring

lemma seed_size_read {L : Type 1} [RankLat L] [FlagTheory.{1}] (m : Meter (F L))
    (hr : rate (F L) = 1) {u : ParamV} {M : Type} (l : LayoutV u M) :
    size (m.f u.base l.y) ≤ u.Y := by
  apply le_of_sq_le_sq _ (Nat.cast_nonneg _)
  rw [m.size_f_sq u.base l.y.balanced, hr, one_mul, log_card_pΓ,
    mul_div_cancel_right₀ _ (param_h_pos u.base).ne']
  exact (param_steps_le_Y u).trans (le_self_pow₀ (param_const_le_Y (by norm_num)) (by decide))

lemma seed_C0_tail : Real.sqrt (16000000 / C0 ^ 6) * 2 ≤ 1/2 := by
  have h : Real.sqrt (16000000 / C0 ^ 6) ≤ 1/4 := by
    apply Real.sqrt_le_iff.mpr
    norm_num [C0]
  linarith

namespace Canvas
local instance seedNF {u : ParamV} (a : ActDataV u) : NumberField a.K := a.nf
local instance seedGal {u : ParamV} (a : ActDataV u) : IsGalois ℚ a.K := a.gal
local instance seedIdx {u : ParamV} (a : ActDataV u) : NSA.HIdx a.S := a.idx
variable [FlagTheory.{1}] {u : ParamV} {D : ActDataV u} {S : SquareFull D.script}
    {t : TapeFull S} [Fact t.Valid] {m : Meter (F t.Cut)} (hm : t.Calibrated m)
    {n : ℕ} {b : ℝ} (c : Canvas t n b) {M : Type} (l : LayoutV u M)
    {Y : F t.Cut} (hy : dist (c.photoV m l) Y ≤ 4 * seedErrV u)

include hm hy

lemma correlationV
    (orth : ∀ {I J : Finset ℕ} {x y}, Disjoint I J → m.Ch I x → m.Ch J y →
      pair x (clip y (-C0) C0) = 0) :
    1 ≤ pair (clip Y (-C0) C0) (m.f u.base l.y) := by
  let X := c.photoV m l
  let Z := clip X (-C0) C0
  let Yc := clip Y (-C0) C0
  let F₀ := m.f u.base l.y
  have hx := orbit_centerV (D := D) l
  have hb := c.prism_splitsV hm
  have mono : pair Z X ≤ pair Z F₀ := by
    rw [AR.pair_comm Z, AR.pair_comm Z]
    unfold F₀
    rw [← (hb.fits_f u.base l.y).mix_const]
    refine hb.clip_mix_f u.base (-C0) C0
      (fun _ => l.y.balanced) (fun v => hx.bin_balanced (D.lens v)) ?_ orth
    intro v x y h
    simp only [binV, centerV, h]
  have law : displ 0 X = gaussianReal 0 2 := c.law_imageV hm hx
  have sz : size X ^ 2 = 2 := c.size_imageV hm hx
  have loss : 2 - pair Z X ≤ 1/2 := by
    nth_rw 1 [← sz, ← pair_self]
    refine (abs_le.mp (abs_pair_sub_left X Z X)).2.trans ?_
    exact (mul_le_mul (tail (show 0 < C0 by norm_num [C0]) law)
      (le_of_sq_le_sq (sz.trans_le (show (2:ℝ) ≤ 2 ^ 2 by norm_num)) (by norm_num))
      (size_nonneg _) (by positivity)).trans seed_C0_tail
  have sizeF : size F₀ ≤ u.Y := seed_size_read m ((rate_F' _).trans t.total_cut) l
  have err : pair Z F₀ - pair Yc F₀ ≤ 1/2 := by
    refine (abs_le.mp (abs_pair_sub_left Z Yc F₀)).2.trans ?_
    exact (mul_le_mul ((dist_clip_le ..).trans hy) sizeF (size_nonneg _)
      (dist_nonneg.trans hy)).trans (seed_Y_budget u)
  change 1 ≤ pair Yc F₀
  linarith only [mono, loss, err]


omit hm hy in
lemma seed_error_small (u : ParamV) :
    0 < seedErrV u ∧ 4 * seedErrV u ≤ 1/2 ∧ 1 / u.L ^ 2 ≤ seedErrV u := by
  have hl := param_L_pos_V u
  have h1 : 1 ≤ u.L := by
    have h : Real.exp 1e100 ≤ u.L := param_exp_le_L u.base
    linarith [Real.add_one_le_exp (1e100:ℝ)]
  have hf : fogV u ≤ 1 := by
    unfold fogV
    exact (div_le_one (by positivity)).mpr (Real.one_le_rpow h1 (by norm_num))
  have he : 0 < seedErrV u := by unfold seedErrV; positivity
  refine ⟨he,by linarith only [absorb_budgetV u,hf],?_⟩
  unfold seedErrV
  apply one_div_le_one_div_of_le (by positivity)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)

local instance seedPortIdx (u : ParamV) (n : Hy ℕ) (s : ℝ) :
    HIdx (ProdObj (PoolV u n s) (ProbeV u n s)) :=
  hidxProd (hidxPool u n s) (hidxProbe u n s)

lemma seed_of_photoV {s : ℝ} (J : ArchKitV D.arena) (W : WorkshopV D s)
    {B : NSA.Obj.{0}} [HIdx B] (q : HP D.S B) (ho : hpOrth W.port q)
    (hs : SourceV m l q Y s)
    (orth : ∀ {I J : Finset ℕ} {x y}, Disjoint I J → m.Ch I x → m.Ch J y →
      pair x (clip y (-C0) C0) = 0)
    (test : ∀ (β : M → ℤ), (∀ i, |β i| ≤ u.r) → ∀ x : pΓ u,
      dist (warp (t.act (W.testF J l β x)) (c.photoV m l))
        (m.act (l.shift (fun i => β i • x)) (c.photoV m l)) ≤ 1 / u.L ^ 2) :
    SeedV t m J W l Y where
  source := by
    obtain ⟨z,f,hz,hf,-,-,e⟩ := hs
    exact ⟨z,f,hz,hf,e⟩
  recipe_Y := hs.recipe
  fresh_Y := hs.fresh hm ho
  size_Y := by
    have hx : size (c.photoV m l) ≤ 3/2 :=
      le_of_sq_le_sq ((c.size_imageV hm (orbit_centerV l)).trans_le (by norm_num)) (by norm_num)
    exact (size_triangle ..).trans ((add_le_add ((dist_comm ..).trans_le hy) hx).trans
      (by linarith only [(seed_error_small u).2.1]))
  correlation := c.correlationV hm l hy orth
  absorb q hq a := c.absorbV hm l q hq a hy
  testF β hβ x := by
    let T := warp (t.act (W.testF J l β x))
    let g := l.shift (fun i => β i • x)
    let Z := c.photoV m l
    have ha : dist (T Y) (T Z) ≤ 4 * seedErrV u :=
      (dist_warp ..).trans_le ((dist_comm ..).trans_le hy)
    have hb : dist (m.act g Z) (m.act g Y) ≤ 4 * seedErrV u :=
      ((gateAct_isometry' m.action g).dist_eq ..).trans_le hy
    exact (dist_triangle (T Y) (T Z) (m.act g Y)).trans ((add_le_add ha
      ((dist_triangle (T Z) (m.act g Z) (m.act g Y)).trans
      (add_le_add (test β hβ x) hb))).trans
        (by linarith only [(seed_error_small u).1,(seed_error_small u).2.2,absorb_budgetV u]))


omit hy
omit hm

def centerReg (D : ActDataV u) (l : LayoutV u M) : Reg (pGrid u u.D) :=
  ⟨l.y.bits,l.y.code.trans D.arena.iso.toEquiv⟩

abbrev baseV (D : ActDataV u) (l : LayoutV u M) :=
  fun w => snapV (seedGrid_dvdV u) (centerV D.arena l w)

abbrev initialV (D : ActDataV u) (l : LayoutV u M) :=
  fun w => GridV.inc (seedGrid_dvdV u) (baseV D l w)

omit [FlagTheory] in
lemma base_balV : Balanced (baseV D l) :=
  ((center_orbitV ..).mono (seedGrid_dvdV u)).snap_balanced

include hm in
lemma startV :
    dist (c.imageV m (initialV D l)) (m.f u.base (baseV D l)) ≤ seedErrV u := by
  have hx : OrbitV (seedGrid_dvdV u) (initialV D l) :=
    coarse_orbitV _ (centerReg D l)
  have e : c.focusV m (fun _ => initialV D l) = m.f u.base (baseV D l) := by
    refine Eq.trans ?_ ((c.prism_splitsV hm).fits_f u.base (baseV D l)).mix_const
    exact congrArg c.prism.blocks.mix (funext fun v => m.f_congr u.base
      (hx.bin_balanced (D.lens v)) (base_balV (D := D) l)
      (fun x y => by simp [binV,initialV,project_incV]))
  rw [← e]
  exact c.dist_image_focusV hm hx

include hm in
lemma initial_sourceV {B : NSA.Obj.{0}} [HIdx B] (q : HP D.S B) :
    SourceV m l q (m.f u.base (baseV D l)) 0 := by
  have hb : m.Ch l.y.bits (m.f u.base (baseV D l)) :=
    m.ch_f u.base (base_balV (D := D) l)
      (fun _ _ e => congrArg (snapV (seedGrid_dvdV u)) (center_depV D.arena l e))
  obtain ⟨z,hz,he⟩ := hb
  refine ⟨z,1,hz,TapeFull.Auto.one,⟨1,?_⟩,?_,?_⟩
  · exact OpAlg.inflate_one q
  · exact (OpAlg.cost_one D.n).le
  · rw [t.act_one,warp_eq _ _ (fun _ => Hom.Stable.one)]
    exact he.symm

lemma SourceV.extend {B : NSA.Obj.{0}} [HIdx B] {q : HP D.S B}
    {Y : F t.Cut} {b k : ℝ} (h : SourceV m l q Y b)
    {g : D.script.R} (ha : t.Auto l.y.bits g) (ho : OnPort q g) (hc : g.cost D.n ≤ k) :
    SourceV m l q (warp (t.act g) Y) (k + b) := by
  obtain ⟨z,f,hz,hf,hq,hb,rfl⟩ := h
  refine ⟨z,g*f,hz,ha.mul hf,?_,?_,?_⟩
  · obtain ⟨r,rfl⟩ := ho
    obtain ⟨s,rfl⟩ := hq
    exact ⟨r*s,OpAlg.inflate_mul q r s⟩
  · letI : Fits D.script.S D.script.n := D.fits
    exact (OpAlg.Good.cost_mul_le ha.good hf.good).trans (add_le_add hc hb)
  · rw [t.act_mul ha.rat hf.rat]
    have bij : Function.Bijective (t.act g * t.act f) := ha.bij.comp hf.bij
    apply cut_ext'
    intro r
    rw [cut_warp_of_bijective _ _ ha.bij,cut_warp_of_bijective _ _ hf.bij,
      cut_warp_of_bijective _ _ bij, Hom.mul_map]


lemma seedBits_specV (u : ParamV) : u.D ≤ 2 ^ seedBitsV u := by
  have hd : u.D = 2 ^ (100 * Param.B * (u.t * (1 + u.dim))) := (Param.pow2Aux _).2
  rw [hd, seedBitsV, pStride]
  exact le_of_eq (congrArg (fun k : ℕ => (2:ℕ)^k) (by ring))

lemma seed_length_le (u : ParamV) :
    ((2 * u.dim * seedBitsV u : ℕ) : ℝ) ≤ (u.Y : ℝ) * u.L := by
  have e : 2 * u.dim * seedBitsV u = pSteps u * u.t := by
    unfold seedBitsV pStride pSteps
    ring
  rw [e,Nat.cast_mul]
  refine mul_le_mul (param_steps_le_Y u) ?_ (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  change (u.base.t:ℝ) ≤ u.base.h * 100
  rw [param_h_eq]
  nlinarith [Real.log_two_gt_d9,param_t_pos u.base]

lemma seed_length_budget (u : ParamV) :
    seedErrV u + ((2 * u.dim * seedBitsV u : ℕ) : ℝ) * (1 / u.L ^ 2) ≤ 4 * seedErrV u := by
  have hl := param_L_pos_V u
  have h1 : 1 ≤ u.L := by
    change 1 ≤ u.base.L
    linarith [param_exp_le_L u.base,Real.add_one_le_exp (1e100:ℝ)]
  have hr : 0 < u.L ^ (1/3:ℝ) := by positivity
  have hY : (u.Y : ℝ) ≤ u.L ^ (1/3:ℝ) := by
    have hy := seed_Y_budget u
    rw [seedErrV,← mul_div_assoc,mul_one,div_mul_eq_mul_div,div_le_iff₀ hr] at hy
    linarith only [hy,hr]
  have h : (u.Y : ℝ) * u.L ^ (1/3:ℝ) ≤ u.L := by
    refine (mul_le_mul_of_nonneg_right hY hr.le).trans ?_
    rw [← Real.rpow_add hl]
    exact Real.rpow_le_self_of_one_le h1 (by norm_num)
  have hn := mul_le_mul_of_nonneg_right (seed_length_le u) hr.le
  have hg : ((2 * u.dim * seedBitsV u : ℕ) : ℝ) * (1 / u.L ^ 2) ≤ seedErrV u := by
    rw [seedErrV,← mul_div_assoc, mul_one,div_le_div_iff₀ (by positivity) hr,one_mul]
    exact hn.trans (by nlinarith only [mul_le_mul_of_nonneg_right h hl.le])
  linarith only [hg,(seed_error_small u).1]

lemma seed_height_budget (u : ParamV) {s : ℝ} (hs : 0 < s) :
    ((2 * u.dim * seedBitsV u : ℕ) : ℝ) * (2 * seedScaleV u s * u.L^1000) ≤ s := by
  have hl := param_L_pos_V u
  have h1 : 2 ≤ u.L := by
    change 2 ≤ u.base.L
    linarith [param_exp_le_L u.base,Real.add_one_le_exp (1e100:ℝ)]
  have ht : (u.t:ℝ) ≤ u.L := by
    change (u.base.t:ℝ) ≤ u.base.h * 100
    rw [param_h_eq]
    nlinarith [Real.log_two_gt_d9,param_t_pos u.base]
  have hY : (u.Y : ℝ) ≤ u.L :=
    u.y_small.trans ((Real.rpow_le_rpow (Nat.cast_nonneg _) ht (by norm_num)).trans
      (Real.rpow_le_self_of_one_le (by linarith) (by norm_num)))
  have e : 2 * seedScaleV u s * u.L^1000 = (2*s) / u.L^3 := by
    rw [seedScaleV, show (1003:ℕ) = 3 + 1000 by decide, pow_add]
    field_simp
  rw [e,←mul_div_assoc,div_le_iff₀ (by positivity)]
  have k := mul_le_mul_of_nonneg_right
    ((seed_length_le u).trans (mul_le_mul_of_nonneg_right hY hl.le)) (show 0 ≤ 2*s by positivity)
  exact k.trans (by nlinarith only [mul_le_mul_of_nonneg_right h1 (show 0 ≤ s*u.L^2 by positivity)])

include hm in
lemma enlarge_of_movesV {s : ℝ} (hs : 0 < s) {B : NSA.Obj.{0}} [HIdx B] (q : HP D.S B)
    (move : ∀ (p : PatternV u.dim (seedGrid_dvdV u) (seedGrid_dvdV u)),
      (∀ i, Based (p.gate i) l.y.bits) → (∀ w, |p.b w| ≤ 1) → ∀ x : pGrid u u.D,
      ∃ g : D.script.R, t.Auto l.y.bits g ∧ OnPort q g ∧
        g.cost D.n ≤ 2 * seedScaleV u s * u.L^1000 ∧
        dist (warp (t.act g) (c.imageV m p.start)) (c.imageV m (p.pos x)) ≤ 1 / u.L^2) :
    ∃ Y, SourceV m l q Y s ∧ dist (c.photoV m l) Y ≤ 4 * seedErrV u := by
  let P (k : ℕ) (x : TapeBits → pGrid u u.D) :=
    ∃ Y, SourceV m l q Y (k * (2 * seedScaleV u s * u.L^1000)) ∧
      dist (c.imageV m x) Y ≤ seedErrV u + k * (1/u.L^2)
  suffices h : P (2 * u.dim * seedBitsV u) (centerV D.arena l) by
    obtain ⟨Y,⟨z,f,hz,hf,hq,hc,e⟩,hd⟩ := h
    exact ⟨Y,⟨z,f,hz,hf,hq,hc.trans (seed_height_budget u hs),e⟩,
      hd.trans (seed_length_budget u)⟩
  refine scheduleV (seedGrid_dvdV u) (seedBits_specV u) (centerReg D l) P ?_ ?_
  · refine ⟨m.f u.base (baseV D l),?_,?_⟩
    · rw [Nat.cast_zero,zero_mul]
      exact initial_sourceV hm l q
    · rw [Nat.cast_zero,zero_mul,add_zero]
      exact c.startV hm l
  · rintro k p hg hb ⟨Y,hY,hd⟩ x
    obtain ⟨g,ha,ho,hc,e⟩ := move p hg hb x
    refine ⟨warp (t.act g) Y,?_,?_⟩
    · rw [Nat.cast_succ,add_mul,one_mul,add_comm]
      exact SourceV.extend l hY ha ho hc
    · refine (dist_triangle _ (warp (t.act g) (c.imageV m p.start)) _).trans ?_
      rw [dist_warp]
      exact (add_le_add ((dist_comm ..).trans_le e) hd).trans_eq (by push_cast; ring)

end Canvas
end Conjectures.Bsd.ShaAvActivationPrimer.Arch

namespace Conjectures.Bsd.ShaAvActivationPrimer.Arch
open MeasureTheory

section Transport
variable [FlagTheory.{1}] {C : Stage} [C.Full] {V : C.Obj} (f : Stage.Obj.Hom V V)
  {x : F V.Cut} {a b : ℝ}

lemma warp_monoV : Monotone (warp f) := by
  intro x y h
  apply le_iff_cut.mpr
  intro r
  rw [cut_warp, cut_warp]
  exact (warpIso f).toOrderIso.monotone (cut_mono' h r)

lemma warp_anchorV (a : ℝ) : warp f (anchor a) = anchor a := by
  apply cut_ext'
  intro r
  rw [cut_warp, cut_anchor']
  split
  · exact (warpIso f).toOrderIso.map_top
  · exact (warpIso f).toOrderIso.map_bot

lemma cap_warpV (hx : InCap a b x) : InCap a b (warp f x) :=
  ⟨(warp_anchorV f a).symm.le.trans (warp_monoV f hx.1),
    (warp_monoV f hx.2).trans (warp_anchorV f b).le⟩

lemma simple_warpV (hx : Simple x) : Simple (warp f x) := by
  refine ((show (Set.range (cut x)).Finite from hx).image (warpIso f)).subset ?_
  rintro _ ⟨r,rfl⟩
  exact ⟨_,⟨r,rfl⟩,(cut_warp ..).symm⟩

end Transport

variable [FlagTheory.{1}] {D : Script} {S : SquareFull D} {t : TapeFull S} [v : Fact t.Valid]
    {m : Meter (F t.Cut)} {A : NSA.Obj.{0}} {p : HP D.S A} {x X : F t.Cut}

lemma spread_warp_leV {f : D.R} (hf : f.Good D.n) (hc : f.cost D.n = 0)
    (hb : Function.Bijective (t.act f)) (hx : Simple x) (h : ∀ r, t.Small (cut x r)) :
    spread t.ht (warp (t.act f) x) ≤ spread t.ht x := by
  refine integral_mono ((simple_warpV _ hx).integrable_layer v.out.cheap_bot.2)
    (hx.integrable_layer v.out.cheap_bot.2) ?_
  intro r
  change AR.layer t.ht (warp (t.act f) x) r ≤ AR.layer t.ht x r
  unfold AR.layer
  rw [cut_warp_of_bijective _ _ hb]
  have e := TapeFull.ht_map_le hf (h r)
  rw [hc,zero_mul,add_zero] at e
  exact sub_le_sub e le_rfl

lemma Candidate.clean_of_freshV (hy : Candidate t m p x) (hm : t.Calibrated m)
    (hf : ∀ r, t.Fresh p (cut x r))
    {J T : Finset ℕ} (hX : Symmetric t J X) (d : Disjoint J T) :
    ∃ z, Clean t m p T z ∧ dist z X = dist x X ∧ spread t.ht z ≤ spread t.ht x := by
  obtain ⟨I,hI⟩ := hy.recipe
  obtain ⟨g,e,hg,a,he⟩ := avoid I T d
  let z := warp (t.act (Op.gate g)) x
  have hb := t.act_gate_bijective g
  have ecut (r) : cut z r = t.motion g (cut x r) :=
    cut_warp_of_bijective _ _ hb r
  have recp (r) : t.Recipe m (I.map e.toEmbedding) (cut z r) := by
    rw [ecut, Finset.coe_map]
    exact (hI r).rename hm a
  refine ⟨z, ⟨⟨simple_warpV _ hy.simple,cap_warpV _ hy.cap,⟨_,recp⟩,?_⟩,⟨_,he,recp⟩,?_⟩,?_,?_⟩
  · obtain ⟨B,q,hB,hu⟩ := hy.spare
    exact ⟨B,q,hB,fun p hp => ⟨(hu p hp).1, fun r => by
      rw [ecut]; exact ((hu p hp).2 r).motion _⟩⟩
  · intro r
    rw [ecut]
    exact (hf r).motion _
  · simpa only [z,warp_eq _ _ (hX.gate hg)] using dist_warp (t.act (Op.gate g)) x X
  · exact spread_warp_leV (OpAlg.good_gate _) (OpAlg.cost_gate ..) hb hy.simple (hy.small hm)

lemma Candidate.exchangeV [HIdx A] (h : Candidate t m p x) (hm : t.Calibrated m)
    {J : Finset ℕ} (hX : Symmetric t J X)
    {B : NSA.Obj.{0}} {u : HP D.S B}
    (hu : ∀ q : HP D.S A, hpOrth q u → hpOrth q p ∧ ∀ r, t.Fresh q (cut x r))
    {q : HP D.S A} (hq : hpOrth u q) (hB : SmallPort (ProdObj B A) D.n)
    {f : D.R} (ha : ∀ I, t.Auto I f) (hp : f.Pure) (hc : f.cost D.n = 0)
    (hon : OnPort (hpPair p q (hpOrth_symm (hu q (hpOrth_symm hq)).1)) f)
    (hs : ∀ g : Op A D.K Gate, Op.inflate p g * f = f * Op.inflate q g) :
    ∃ y, Candidate t m p y ∧ (∀ r, t.Fresh p (cut y r)) ∧
      dist y X = dist x X ∧ spread t.ht y ≤ spread t.ht x := by
  letI := D.ne
  letI := hidxProd (inferInstance : HIdx A) (inferInstance : HIdx A)
  obtain ⟨I,hI⟩ := h.recipe
  have a := ha I
  refine ⟨warp (t.act f) x,⟨simple_warpV _ h.simple,cap_warpV _ h.cap,
    ⟨I,fun r => ?_⟩,?_⟩,?_,?_,spread_warp_leV a.good hc a.bij h.simple (h.small hm)⟩
  · rw [cut_warp_of_bijective _ _ a.bij]
    exact .map a (hI r)
  · refine ⟨_,hpPair u q hq,hB,?_⟩
    intro b hb
    have hb₁ : hpOrth b u := by
      simpa only [hpPair_fst_eq] using hpOrth_symm (hpOrth_sub_left (hpOrth_symm hb) hpFst)
    have hb₂ : hpOrth b q := by
      simpa only [hpPair_snd_eq] using hpOrth_symm (hpOrth_sub_left (hpOrth_symm hb) hpSnd)
    obtain ⟨hbp,sp⟩ := hu b hb₁
    refine ⟨hbp,fun r => ?_⟩
    rw [cut_warp_of_bijective _ _ a.bij]
    exact (sp r).map a.rat hon (hpOrth_pair hbp hb₂ _)
  · intro r
    rw [cut_warp_of_bijective _ _ a.bij]
    rintro _ hr hp' ⟨g,rfl⟩
    have hr' : (Op.inflate q g).Rat D.n :=
      (OpAlg.inflate_rat q D.n g).mpr ((OpAlg.inflate_rat p D.n g).mp hr)
    have hp'' : (Op.inflate q g).Pure :=
      (OpAlg.inflate_pure q g).mpr ((OpAlg.inflate_pure p g).mp hp')
    rw [TapeFull.Stable, ← Hom.mul_map, ← t.act_mul hr a.rat, hs,
      t.act_mul a.rat hr',Hom.mul_map]
    exact (t.act _).map_mono ((hu q (hpOrth_symm hq)).2 r hr' hp'' ⟨_,rfl⟩)
  · simpa only [warp_eq _ _ (hX.pure a.good hc.le hp)] using dist_warp (t.act f) x X

end Conjectures.Bsd.ShaAvActivationPrimer.Arch

namespace Conjectures.Bsd.ShaAvActivationPrimer.Arch
open Paint

abbrev SeedPortV (u : ParamV) (n : Hy ℕ) (s : ℝ) :=
  HCoordV u (seedGridV u) (dyLen n (seedScaleV u s))

def seed_indexV (u : ParamV) (n : Hy ℕ) (s : ℝ) : HIdx (SeedPortV u n s) :=
  coordIdx u _ _

namespace Canvas

variable {u : ParamV} {D : ActDataV u} {S : SquareFull D.script} {t : TapeFull S}
    {s : ℝ} (c : Canvas t (cellsV u) (widthV u s))
    [FlagTheory.{1}] [Fact t.Valid] {m : Meter (F t.Cut)} (hm : t.Calibrated m)
    (J : ArchKitV D.arena) {M : Type} (l : LayoutV u M)

include hm J in
lemma enlargeV (hs : 0 < s) (q : HP D.S (SeedPortV u D.n s)) :
    ∃ Y, SourceV m l q Y s ∧ dist (c.photoV m l) Y ≤ 4 * seedErrV u := by
  letI := seed_indexV u D.n s
  exact c.enlarge_of_movesV hm l hs q (c.seed_moveV hm J l hs q)

include hm in
lemma seedV (W : WorkshopV D s) {Y : F t.Cut} (hy : dist (c.photoV m l) Y ≤ 4 * seedErrV u)
    {B : NSA.Obj.{0}} [HIdx B] (q : HP D.S B) (ho : hpOrth W.port q)
    (hs : SourceV m l q Y s)
    (orth : ∀ {I J : Finset ℕ} {x y}, Disjoint I J → m.Ch I x → m.Ch J y →
      pair x (clip y (-C0) C0) = 0) : SeedV t m J W l Y :=
  c.seed_of_photoV hm l hy J W q ho hs orth (c.testF_photoV hm J W l)

include hm in
lemma make_seedV (W : WorkshopV D s) (q : HP D.S (SeedPortV u D.n s))
    (ho : hpOrth W.port q)
    (orth : ∀ {I J : Finset ℕ} {x y}, Disjoint I J → m.Ch I x → m.Ch J y →
      pair x (clip y (-C0) C0) = 0) :
    ∃ Y, SourceV m l q Y s ∧ dist (c.photoV m l) Y ≤ 4 * seedErrV u ∧ SeedV t m J W l Y := by
  letI := seed_indexV u D.n s
  obtain ⟨Y,hs,hy⟩ := c.enlargeV hm J l W.pos q
  exact ⟨Y,hs,hy,c.seedV hm J l W hy q ho hs orth⟩

end Canvas
end Conjectures.Bsd.ShaAvActivationPrimer.Arch

namespace Conjectures.Bsd.ShaAvActivationPrimer.Arch.Spectator
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Filter Classical

lemma hcard_tok {A : NSA.Obj.{0}} {j : ShelfModel.Stage} {α : Sample → Type}
    (ha : A.token = g j α) : hcard A = germ j (fun k => Nat.card (α k)) := by
  unfold hcard
  rw [ha]
  rfl

lemma hcard_prod (A B : NSA.Obj.{0}) :
    hcard (ProdObj A B) = hyMap₂ (· * ·) (hcard A) (hcard B) := by
  obtain ⟨j,α,β,ha,hb⟩ := obj_pair_tok A B
  have hab : (ProdObj A B).token = g j (fun k => α k × β k) := by
    rw [ProdObj,obj₂,NSA.Obj.token_ofToken,ha,hb]; rfl
  rw [hcard_tok hab,hcard_tok ha,hcard_tok hb,hyMap₂_germ]
  exact germ_eq_iff.mpr (Eventually.of_forall fun k => Nat.card_prod ..)

lemma dyadic_ev {j : ShelfModel.Stage} {a : Sample → ℕ} (h : PowTwo (germ j a)) :
    ∀ᶠ k in base j, ∃ n : ℕ, a k = 2^n := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨i,b,rfl⟩ := hy_single_germ m
  let p := Reidx.grow (ShelfModel.Stage.le_joint_left j i)
  let q := Reidx.grow (ShelfModel.Stage.le_joint_right j i)
  rw [hyMap_germ,← Conjectures.Bsd.ShaAvJetsComplete.germ_reidx p,← Conjectures.Bsd.ShaAvJetsComplete.germ_reidx q] at hm
  exact (eventually_reidx_iff p _).mp ((germ_eq_iff.mp hm).mono fun k hk => ⟨b (q k),hk⟩)

lemma small_prod {A B : NSA.Obj.{0}} {n : Hy ℕ} (ha : SmallPort A n) (hb : SmallPort B n) :
    SmallPort (ProdObj A B) n := by
  constructor
  · obtain ⟨a,e⟩ := ha.dyadic
    obtain ⟨b,f⟩ := hb.dyadic
    rw [hcard_prod,e,f]
    obtain ⟨j,x,y,rfl,rfl⟩ := hy_pair_germ a b
    refine ⟨germ j (fun k => x k + y k),?_⟩
    rw [hyMap_germ,hyMap_germ,hyMap₂_germ,hyMap_germ]
    exact germ_eq_iff.mpr (Eventually.of_forall fun k => (pow_add _ (x k) (y k)).symm)
  · obtain ⟨a,e⟩ := ha.small
    obtain ⟨b,f⟩ := hb.small
    refine ⟨a+b,?_⟩
    rw [hcard_prod]
    generalize hcard A = x at e ⊢
    generalize hcard B = y at f ⊢
    obtain ⟨j,X,Y,N,rfl,rfl,rfl⟩ := hy_triple_germ x y n
    rw [hyMap_germ] at e f
    rw [hyMap_germ,hyMap₂_germ]
    refine germ_le_iff.mpr (((germ_le_iff.mp e).and (germ_le_iff.mp f)).mono ?_)
    intro k hk
    rw [pow_add]
    exact Nat.mul_le_mul hk.1 hk.2

private lemma fresh_finite {S A B : Type} (x : Port S A)
    (hA : ∃ a : ℕ, Nat.card A = 2^a) (hB : ∃ b : ℕ, Nat.card B = 2^b)
    (hS : ∃ s : ℕ, Nat.card S = 2^s) (h : Nat.card A * Nat.card B ≤ Nat.card S) :
    ∃ y : Port S B, x.Orth y := by
  obtain ⟨a,ha⟩ := hA
  obtain ⟨b,hb⟩ := hB
  obtain ⟨s,hs⟩ := hS
  have pos : 0 < Nat.card A := by rw [ha]; exact Nat.two_pow_pos _
  obtain ⟨⟨z⟩,_⟩ := Nat.card_pos_iff.mp pos
  letI : Finite S := (Nat.card_pos_iff.mp (show 0 < Nat.card S by rw [hs]; exact Nat.two_pow_pos _)).2
  letI : Finite B := (Nat.card_pos_iff.mp (show 0 < Nat.card B by rw [hb]; exact Nat.two_pow_pos _)).2
  let T := {v : S // x.get v = z}
  let rem : S → T := fun v => ⟨x.put v z,x.get_put v z⟩
  have er (v c) : rem (x.put v c) = rem v := Subtype.ext (x.put_put v c z)
  have er' (v : T) : rem v.val = v := by
    apply Subtype.ext
    change x.put v.val z = v.val
    exact (congrArg (x.put v.val) v.property.symm).trans (x.put_get v.val)
  let e : S ≃ A × T :=
    { toFun := fun v => (x.get v,rem v)
      invFun := fun w => x.put w.2.val w.1
      left_inv := fun v => (x.put_put v z (x.get v)).trans (x.put_get v)
      right_inv := fun w => Prod.ext (x.get_put _ _) ((er _ _).trans (er' w.2)) }
  have hd : Nat.card A * Nat.card B ∣ Nat.card S := by
    rw [ha,hb,← pow_add,hs] at h ⊢
    exact pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h)
  rw [Nat.card_congr e,Nat.card_prod] at hd
  obtain ⟨l,hl⟩ := (Nat.mul_dvd_mul_iff_left pos).mp hd
  have hc : Nat.card T = Nat.card (B × Fin l) := by rw [hl,Nat.card_prod,Nat.card_fin]
  letI : Fintype T := Fintype.ofFinite T
  letI : Fintype B := Fintype.ofFinite B
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at hc
  let w : Port T B := (Port.full (Fintype.equivOfCardEq hc)).sub .fst
  let y : Port S B :=
    { get := fun v => w.get (rem v)
      put := fun v u => x.put (w.put (rem v) u).val (x.get v)
      get_put := by intro v u; rw [er,er',w.get_put]
      put_get := by
        intro v
        rw [w.put_get]
        exact (x.put_put v z _).trans (x.put_get v)
      put_put := by intro v u u'; rw [x.get_put,er,er',w.put_put] }
  refine ⟨y,fun v u => congrArg w.get (er v u),fun v _ => x.get_put _ _,?_⟩
  intro v u b
  dsimp only [y]
  rw [er,x.get_put,x.put_put]

theorem fresh {S A B : NSA.Obj.{0}} {n : Hy ℕ} (hs : Room S n)
    (ha : SmallPort A n) (hb : SmallPort B n) (x : HP S A) : ∃ y : HP S B, hpOrth x y := by
  let s := (support S.token).joint ((support A.token).joint (support B.token))
  let α := (support_le (d := S.token) (j := s) (ShelfModel.Stage.le_joint_left ..)).choose
  let β := (support_le (d := A.token) (j := s) ((ShelfModel.Stage.le_joint_left ..).trans (ShelfModel.Stage.le_joint_right ..))).choose
  let γ := (support_le (d := B.token) (j := s) ((ShelfModel.Stage.le_joint_right ..).trans (ShelfModel.Stage.le_joint_right ..))).choose
  have hS : g s α = S.token := (support_le (d := S.token) (j := s) (ShelfModel.Stage.le_joint_left ..)).choose_spec
  have hA : g s β = A.token := (support_le (d := A.token) (j := s) ((ShelfModel.Stage.le_joint_left ..).trans (ShelfModel.Stage.le_joint_right ..))).choose_spec
  have hB : g s γ = B.token := (support_le (d := B.token) (j := s) ((ShelfModel.Stage.le_joint_right ..).trans (ShelfModel.Stage.le_joint_right ..))).choose_spec
  have hPx : (HP S A).token = g s (fun k => Port (α k) (β k)) := by
    rw [HP, obj₂, NSA.Obj.token_ofToken, ← hS, ← hA]; rfl

  obtain ⟨r,xv,hx⟩ := exists_pay ((tok_payload x).trans hPx)
  have st := hS.symm.trans (g_reidx r α).symm
  have atok := hA.symm.trans (g_reidx r β).symm
  have btok := hB.symm.trans (g_reidx r γ).symm
  obtain ⟨l,hl⟩ := (small_prod ha hb).small
  have hc := hl.trans (hs.large l)
  have hca := ha.dyadic
  have hcb := hb.dyadic
  have hcs := hs.dyadic
  rw [hcard_prod,hcard_tok atok,hcard_tok btok,hcard_tok st,hyMap₂_germ] at hc
  rw [hcard_tok atok] at hca
  rw [hcard_tok btok] at hcb
  rw [hcard_tok st] at hcs
  have ex : ∀ᶠ k in base r.stage, ∃ y : Port (α (r k)) (γ (r k)), (xv k).Orth y := by
    filter_upwards [dyadic_ev hca,dyadic_ev hcb,dyadic_ev hcs,germ_le_iff.mp hc]
      with k hk₁ hk₂ hk₃ hk₄
    exact fresh_finite _ hk₁ hk₂ hk₃ hk₄
  have aux (k : Sample) : ∃ (R : Type) (y : Port (α (r k)) R),
      (∃ y : Port (α (r k)) (γ (r k)), (xv k).Orth y) → R = γ (r k) ∧ (xv k).Orth y := by
    by_cases h : ∃ y : Port (α (r k)) (γ (r k)), (xv k).Orth y
    · exact ⟨_,h.choose,fun _ => ⟨rfl,h.choose_spec⟩⟩
    · exact ⟨_,Port.full (Equiv.refl _),fun e => (h e).elim⟩
  choose δ yv hy using aux
  have ht : B.token = g r.stage δ :=
    btok.trans (geq.mpr (ex.mono fun k hk => (hy k hk).1.symm))
  have hPy : (HP S B).token = g r.stage (fun k => Port (α (r k)) (δ k)) := by
    rw [HP,obj₂,NSA.Obj.token_ofToken,st,ht]; rfl
  let y := fromPayload (HP S B) (pay r.stage yv) ((tok_pay ..).trans hPy.symm)
  have he : payload y = pay r.stage yv := Conjectures.Bsd.ShaAvJetsComplete.payload_fromPayload _ _
  exact ⟨y,(OpAlg.hpOrth_iff_pay st atok ht hx.symm he).mpr (ex.mono fun k hk => (hy k hk).2)⟩

end Conjectures.Bsd.ShaAvActivationPrimer.Arch.Spectator

namespace Conjectures.Bsd.ShaAvActivationPrimer.Arch.Spectator
variable {u : ParamV} (D : ActDataV u) {s : ℝ}

lemma workshop_smallV (_hs : 0 < s) :
    SmallPort (ProdObj (PoolV u D.n s) (ProbeV u D.n s)) D.n :=
  Supply.workshop_small D s

lemma seed_smallV (_hs : 0 < s) : SmallPort (SeedPortV u D.n s) D.n :=
  Supply.seed_small D s

theorem seed_portV (W : WorkshopV D s) :
    ∃ q : HP D.S (SeedPortV u D.n s), hpOrth W.port q ∧
      SmallPort (ProdObj (ProdObj (PoolV u D.n s) (ProbeV u D.n s)) (SeedPortV u D.n s)) D.n := by
  have a := workshop_smallV D W.pos
  have b := seed_smallV D W.pos
  obtain ⟨q,hq⟩ := fresh D.room a b W.port
  exact ⟨q,hq,small_prod a b⟩

end Conjectures.Bsd.ShaAvActivationPrimer.Arch.Spectator

namespace Conjectures.Bsd.ShaAvActivationPrimer.Arch.Spectator
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel Conjectures.Bsd.ShaAvArenaV2.Growth
open Filter Classical Paint

section FiniteSwap
variable {A R : Type} [Semiring R] [DecidableEq (A × A)]

def exchangeMatrix (A R : Type) [Semiring R] [DecidableEq (A × A)] : Matrix (A × A) (A × A) R :=
  Matrix.of fun x y => if x = Prod.swap y then 1 else 0

variable [Fintype (A × A)]

lemma mul_exchange (M : Matrix (A × A) (A × A) R) (x y) :
    (M * exchangeMatrix A R) x y = M x (Prod.swap y) := by
  simp [Matrix.mul_apply,exchangeMatrix,mul_ite]

lemma exchange_mul (M : Matrix (A × A) (A × A) R) (x y) :
    (exchangeMatrix A R * M) x y = M (Prod.swap x) y := by
  have e (i : A × A) : x = Prod.swap i ↔ Prod.swap x = i := by
    constructor
    · intro h; rw [h,Prod.swap_swap]
    · intro h; rw [← h,Prod.swap_swap]
  simp [Matrix.mul_apply,exchangeMatrix,e,ite_mul]

lemma exchange_unit (A R : Type) [Semiring R] [DecidableEq (A × A)] [Fintype (A × A)] :
    IsUnit (exchangeMatrix A R) := by
  have e : exchangeMatrix A R * exchangeMatrix A R = 1 := by
    ext x y
    rw [mul_exchange]
    simp [exchangeMatrix,Matrix.one_apply]
  exact isUnit_iff_exists.mpr ⟨_,e,e⟩

lemma exchange_move (M : Matrix A A R) :
    Port.fst.infM M * exchangeMatrix A R = exchangeMatrix A R * Port.snd.infM M := by
  apply Matrix.ext
  rintro ⟨a,b⟩ ⟨c,d⟩
  rw [mul_exchange,exchange_mul]
  simp [Port.infM,Port.vary,Port.Fiber,Port.fst,Port.snd]

omit [Fintype (A × A)] in
lemma exchange_map {K : Type} [Field K] :
    (exchangeMatrix A K).map (MonoidAlgebra.single (1 : Gate)) =
      exchangeMatrix A (MonoidAlgebra K Gate) := by
  apply Matrix.ext
  intro x y
  simp only [exchangeMatrix,Matrix.map_apply,Matrix.of_apply]
  split
  · rfl
  · simp

end FiniteSwap

variable {A : NSA.Obj.{0}} [ia : HIdx A] [ip : HIdx (ProdObj A A)]
    {j : ShelfModel.Stage} {α : Sample → Type}
    [fv : ∀ k,Fintype (α k × α k)] [dv : ∀ k,DecidableEq (α k × α k)]
    {K : Type} [Field K]

lemma exchange_raw (C : Chart (ProdObj A A) j (fun k => α k × α k))
    (hA : A.token = g j α) (M : Op A K Gate) :
    let P := C.raw (fun k => exchangeMatrix (α k) K)
    Op.inflate hpFst M * P = P * Op.inflate hpSnd M := by
  have hm : (opObj A K Gate).token = g j (fun k => Matrix (α k) (α k) (MonoidAlgebra K Gate)) := by
    rw [opObj,HMatrix,obj₂,NSA.Obj.token_ofToken,hA]; rfl
  obtain ⟨r,mv,hmv⟩ := exists_pay ((tok_payload M).trans hm)
  have ha := hA.trans (g_reidx r α).symm
  have hs := C.tok.trans (g_reidx r _).symm
  have hf := C.fin.trans (pay_reidx r fv).symm
  have hd := C.dec.trans (pay_reidx r dv).symm
  have h1 := Conjectures.Bsd.ShaAvJetsComplete.OpExt.inflate_pay hs ha
    (hpFst_pay_at ha ha) hmv.symm
  have h2 := Conjectures.Bsd.ShaAvJetsComplete.OpExt.inflate_pay hs ha
    (hpSnd_pay_at ha ha) hmv.symm
  have hp := (C.raw_pay (fun k => exchangeMatrix (α k) K)).trans (pay_reidx r _).symm
  refine OpAlg.op_eq_of_pay
    (Conjectures.Bsd.ShaAvJetsComplete.OpExt.mul_pay hs hf hd h1 hp)
    (Conjectures.Bsd.ShaAvJetsComplete.OpExt.mul_pay hs hf hd hp h2) ?_
  refine Eventually.of_forall fun k => ?_
  rw [exchange_map]
  exact exchange_move (mv k)

omit ip fv dv in
lemma exchange_operator {D : Script} {p q : HP D.S A} (ho : hpOrth p q) :
    ∃ f : D.R, f.Good D.n ∧ f.Pure ∧ IsUnit f ∧ f.cost D.n = 0 ∧
      OnPort (hpPair p q ho) f ∧
      ∀ g : Op A D.K Gate, Op.inflate p g * f = f * Op.inflate q g := by
  letI := D.ne
  letI := D.idx
  letI := D.field
  letI := D.numberField
  letI := hidxProd ia ia
  obtain ⟨s,β,hβ⟩ := obj_single_tok A
  have ht : (ProdObj A A).token = g s (fun k => β k × β k) := by
    rw [ProdObj,obj₂,NSA.Obj.token_ofToken,hβ]; rfl
  obtain ⟨r,F,E,hF,hE⟩ := Paint.indexData ht
  let α := fun k => β (r k)
  letI : ∀ k,Fintype (α k × α k) := F
  letI : ∀ k,DecidableEq (α k × α k) := E
  let c : Chart (ProdObj A A) r.stage (fun k => α k × α k) :=
    ⟨ht.trans (g_reidx r _).symm,hF,hE⟩
  let x : Chart.Family (fun k => α k × α k) D.K := fun k => exchangeMatrix (α k) D.K
  let u := hpPair p q ho
  have hz : germ r.stage (fun _ => (0:ℝ)) = 0 := (germ_const ..).trans std_zero
  have b := c.lift_good (D:=D) u (x:=x) (z:=fun _ => 0) (a:=0) le_rfl hz.ge
    (by rw [hz,zero_div]; exact HasSt.zero)
    (Eventually.of_forall fun k i l => by
      change IsIntegral ℤ (exchangeMatrix (α k) D.K i l)
      simp only [exchangeMatrix,Matrix.of_apply]
      split
      · exact isIntegral_one
      · exact isIntegral_zero)
    (Eventually.of_forall fun k i l v => by
      simp only [x,exchangeMatrix,Matrix.of_apply,Real.exp_zero]
      split <;> simp)
  refine ⟨c.lift (D:=D) u x,b.1,c.lift_pure u x,
    c.lift_unit u (Eventually.of_forall fun k => exchange_unit _ _),
    b.2.antisymm (OpAlg.Good.cost_nonneg b.1),⟨_,rfl⟩,?_⟩
  intro M
  have h := congrArg (Op.inflate u) (exchange_raw c (hβ.trans (g_reidx r _).symm) M)
  unfold u at h
  rw [OpAlg.inflate_mul,OpAlg.inflate_mul,← OpAlg.inflate_subport,← OpAlg.inflate_subport,
    hpPair_fst_eq,hpPair_snd_eq] at h
  exact h

end Conjectures.Bsd.ShaAvActivationPrimer.Arch.Spectator

namespace Conjectures.Bsd.ShaAvActivationPrimer.Arch

lemma Candidate.freshenV [FlagTheory.{1}] {D : Script} {S : SquareFull D} {t : TapeFull S}
    [Fact t.Valid] {m : Meter (F t.Cut)} {A : NSA.Obj.{0}} [HIdx A] {p : HP D.S A}
    {x X : F t.Cut} (h : Candidate t m p x) (hm : t.Calibrated m)
    (hA : SmallPort A D.n) (hs : Room D.S D.n)
    {J : Finset ℕ} (hX : Symmetric t J X) :
    ∃ y, Candidate t m p y ∧ (∀ r, t.Fresh p (cut y r)) ∧
      dist y X = dist x X ∧ spread t.ht y ≤ spread t.ht x := by
  obtain ⟨B,u,hB,hu⟩ := h.spare
  obtain ⟨q,hq⟩ := Spectator.fresh hs hB hA u
  have ho := hpOrth_symm (hu q (hpOrth_symm hq)).1
  obtain ⟨f,hg,hp,hunit,hc,hon,hmove⟩ := Spectator.exchange_operator (D:=D) ho
  exact h.exchangeV hm hX hu hq (Spectator.small_prod hB hA)
    (fun _ => TapeFull.Auto.of_pure hg hp hunit) hp hc hon hmove

end Conjectures.Bsd.ShaAvActivationPrimer.Arch

namespace Conjectures.Bsd.ShaAvActivationPrimer.Arch.Paint
open NSA NSA.GermKit ShelfModel Growth Pas Classical NumberField Filter

lemma pay_two {st st' : ShelfModel.Stage} {jv jv' kv kv' : Sample → ℕ}
    (ej : germ st jv = germ st' jv') (ek : germ st kv = germ st' kv')
    {β : ℕ → ℕ → Type} (f : ∀ a b, β a b) :
    pay st (fun k => f (jv k) (kv k)) = pay st' (fun k => f (jv' k) (kv' k)) := by
  let r := Reidx.grow (ShelfModel.Stage.le_joint_left st st')
  let r' := Reidx.grow (ShelfModel.Stage.le_joint_right st st')
  have a := germ_eq_iff.mp ((Conjectures.Bsd.ShaAvJetsComplete.germ_reidx r jv).trans (ej.trans (Conjectures.Bsd.ShaAvJetsComplete.germ_reidx r' jv').symm))
  have b := germ_eq_iff.mp ((Conjectures.Bsd.ShaAvJetsComplete.germ_reidx r kv).trans (ek.trans (Conjectures.Bsd.ShaAvJetsComplete.germ_reidx r' kv').symm))
  rw [← pay_reidx r,← pay_reidx r']
  exact geq.mpr ((a.and b).mono fun k hk => by dsimp only; rw [hk.1,hk.2])

variable {u : ParamV} {d : ℕ} [NeZero d] {j k : Hy ℕ}
    {st : ShelfModel.Stage} {jv kv : Sample → ℕ}
    {K : Amb} [NumberField K] [IsGalois ℚ K] {B : ArenaV u K}

local instance formalCoord : HIdx (HCoordV u d j) := coordIdx u d j
local instance formalBoth : HIdx (ProdObj (HCoordV u d j) (HFin k)) :=
  hidxProd (coordIdx u d j) (hidxHFin k)

lemma formal_tok (u : ParamV) (d : ℕ) (hj : j = germ st jv) (hk : k = germ st kv) :
    (ProdObj (HCoordV u d j) (HFin k)).token =
    GermKit.g st (fun i => CoordV u d (jv i) × Fin (kv i)) := by
  have kg : GermKit.g st kv = germEquiv ℕ k := by
    rw [hk]; exact ((germEquiv ℕ).apply_symm_apply _).symm
  rw [ProdObj,obj₂,NSA.Obj.token_ofToken,coord_tok u d hj,HFin,NSA.Obj.token_ofToken,← kg]
  rfl

set_option maxHeartbeats 1500000 in
lemma formal_raw (J : ArchKitV B) (axis : Fin u.dim) (hj : j = germ st jv) (hk : k = germ st kv)
    (c : Chart (ProdObj (HCoordV u d j) (HFin k)) st (fun n => CoordV u d (jv n) × Fin (kv n))) :
    J.formalOp d j k axis = c.ringMap K (fun n => J.formal d (jv n) (kv n) axis) := by
  let σ := (support (germEquiv ℕ j)).joint (support (germEquiv ℕ k))
  let pj := support_le (d := germEquiv ℕ j) (j := σ) (ShelfModel.Stage.le_joint_left ..)
  let pk := support_le (d := germEquiv ℕ k) (j := σ) (ShelfModel.Stage.le_joint_right ..)
  let f := pj.choose
  let g := pk.choose
  have hj' : j = germ σ f :=
    (germEquiv ℕ).injective (pj.choose_spec.symm.trans (by simp [germ,f]))
  have hk' : k = germ σ g :=
    (germEquiv ℕ).injective (pk.choose_spec.symm.trans (by simp [germ,g]))
  let A := ProdObj (HCoordV u d j) (HFin k)
  have he : (HMatrix A A K).token = GermKit.g σ (fun l =>
      Matrix (CoordV u d (f l) × Fin (g l)) (CoordV u d (f l) × Fin (g l)) K) := by
    rw [HMatrix,obj₂,NSA.Obj.token_ofToken,formal_tok u d hj' hk']; rfl
  have h : payload (fromPayload (HMatrix A A K) (pay σ (fun l => J.formal d (f l) (g l) axis))
      ((tok_pay ..).trans he.symm)) = pay σ (fun l => J.formal d (f l) (g l) axis) := Conjectures.Bsd.ShaAvJetsComplete.payload_fromPayload ..
  have e := h.trans (pay_two (hj'.symm.trans hj) (hk'.symm.trans hk)
    (β:=fun a b => Matrix (CoordV u d a × Fin b) (CoordV u d a × Fin b) K)
    (fun a b => J.formal d a b axis))
  exact OpAlg.op_eq_of_pay (OpExt.ofMatrix_pay c.tok e) (c.raw_pay _) (Eventually.of_forall fun _ => rfl)

lemma formal_chart (u : ParamV) (d : ℕ) [NeZero d] (n : Hy ℕ) (a b : ℝ) :
    ∃ (l : ShelfModel.Stage) (nv : Sample → ℕ),
      n = germ l nv ∧ Chart (ProdObj (HCoordV u d (dyLen n a)) (HFin (dyLen n b))) l
        (fun k => CoordV u d (upDy ((nv k:ℝ)*a)) × Fin (upDy ((nv k:ℝ)*b))) := by
  obtain ⟨j,f,hf⟩ := hy_single_germ n
  have hj : dyLen n a = germ j (fun k => upDy ((f k:ℝ)*a)) := by rw [dyLen,← hf,hyMap_germ]
  have hk : dyLen n b = germ j (fun k => upDy ((f k:ℝ)*b)) := by rw [dyLen,← hf,hyMap_germ]
  have ht := formal_tok u d hj hk
  obtain ⟨r,F,E,hF,hE⟩ := indexData ht
  refine ⟨r.stage,fun k => f (r k),hf.symm.trans (Conjectures.Bsd.ShaAvJetsComplete.germ_reidx r f).symm,?_⟩
  let α := fun k => CoordV u d (upDy ((f (r k):ℝ)*a)) × Fin (upDy ((f (r k):ℝ)*b))
  have ch : @Chart (ProdObj (HCoordV u d (dyLen n a)) (HFin (dyLen n b))) _ r.stage α F E :=
    ⟨ht.trans (GermKit.g_reidx r _).symm,hF,hE⟩
  have all (f' : ∀ k, Fintype (α k)) (d' : ∀ k, DecidableEq (α k)) :
      @Chart (ProdObj (HCoordV u d (dyLen n a)) (HFin (dyLen n b))) _ r.stage α f' d' := by
    rw [Subsingleton.elim f' F,Subsingleton.elim d' E]
    exact ch
  exact all _ _

lemma formal_eventually {D : Script} {nv : Sample → ℕ} (hn : D.n = germ st nv)
    (J : ArchKitV B) {a : ℝ} (ha : 0 < a) (axis : Fin u.dim) :
    ∀ᶠ k in base st, ∀ y, FormalGoodV B u.D (upDy ((nv k:ℝ)*a)) y
      (J.formal u.D (upDy ((nv k:ℝ)*a)) y axis) := by
  have h := upDy_sized (S:=D.S) (n:=D.n) ha
  obtain ⟨r,f,hf,he⟩ := h.dyadic_atTop
    (P:=fun l => ∀ y, FormalGoodV B u.D l y (J.formal u.D l y axis))
    (J.formal_good.mono fun _ h' e y => h' e y axis)
  let q := Reidx.grow (ShelfModel.Stage.le_joint_left st r)
  let q' := Reidx.grow (ShelfModel.Stage.le_joint_right st r)
  have e : dyLen D.n a = germ st (fun k => upDy ((nv k:ℝ)*a)) := by rw [hn,dyLen,hyMap_germ]
  have h' := germ_eq_iff.mp ((Conjectures.Bsd.ShaAvJetsComplete.germ_reidx q (fun k => upDy ((nv k:ℝ)*a))).trans
    (e.symm.trans (hf.trans (Conjectures.Bsd.ShaAvJetsComplete.germ_reidx q' f).symm)))
  rw [← eventually_reidx_iff q]
  exact (h'.and ((eventually_reidx_iff q' _).mpr he)).mono fun k hk => by rw [hk.1]; exact hk.2

end Conjectures.Bsd.ShaAvActivationPrimer.Arch.Paint
