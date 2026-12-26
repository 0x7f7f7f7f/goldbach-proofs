import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaPulseVerbatim.PV02Leakage

/-!
# Recoding the marker and its opposite
Adapted from OpenAI/math, 25d68c071b4859f800ddbe07a3d51f37830104d2,
Apache-2.0. ShaFiniteness/Flags/{Balanced,Reading,Dial,ChamberLevel} and
ShaAV/SF/Chi/Pair. The tag permutation acts only on the marker register.
-/
noncomputable section
namespace Conjectures.Bsd.ShaAccessExact
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.PriceFixed
open Conjectures.Bsd.PriceFixed.Fsq
open Conjectures.Bsd.ShaOpsExactSupportsFull.Cross
open Conjectures.Bsd.ShaOpsExactSupportsFull.Assembly
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology

namespace Chi

variable {α : Type} {r s : TapeBits → α} {B : Finset ℕ}

private lemma raw_trunc (x : B → Bool) : Reg.raw B (truncBits x) = x :=
  funext fun i => dite_eq_left i.property

private lemma uniform_trunc (p : TapeBits → Prop) (hp : DependsOn p B) :
    prob p = frac (fun x : B → Bool => p (truncBits x)) := by
  classical
  unfold prob
  apply Tendsto.limUnder_eq
  refine tendsto_const_nhds.congr' ?_
  apply Ultrafilter.of_le atTop
  filter_upwards [eventually_ge_atTop B] with I hI
  let C := I \ B
  have e : B ∪ C = I := Finset.union_sdiff_of_subset hI
  have dj : Disjoint B C := Finset.disjoint_sdiff
  let q := (Reg.raw B).prod (Reg.raw C) dj
  have hq : q.bits = I := e
  rw [← hq]
  let P := fun x : B → Bool => p (truncBits x)
  let Q := fun x : q.bits → Bool => p (truncBits x)
  have equiv (x : q.bits → Bool) : Q x ↔ P (q.code x).1 := by
    apply Iff.of_eq
    apply hp
    intro i hi
    have hi' : i ∈ q.bits := Finset.mem_union_left C hi
    rw [truncBits, dif_pos hi', truncBits, dif_pos (show i ∈ B from hi)]
    rfl
  let f : {x // Q x} ≃ {x // P x} × (C → Bool) :=
    { toFun := fun x => (⟨(q.code x.val).1, (equiv x.val).mp x.property⟩, (q.code x.val).2)
      invFun := fun y => ⟨q.code.symm (y.1.val,y.2), (equiv _).mpr (by
        rw [q.code.apply_symm_apply]; exact y.1.property)⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun y => by ext <;> simp }
  change frac P = frac Q
  rw [frac, frac, Nat.card_congr f, Nat.card_congr q.code, Nat.card_prod, Nat.card_prod,
    Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr (Nat.card_pos (α := C → Bool)).ne')]

private lemma card_fiber (hr : Balanced r) (dr : DependsOn r B) (a : α) :
    2 ^ B.card = Nat.card α * Nat.card {x : B → Bool // r (truncBits x) = a} := by
  have h := hr.prob_eq a
  have hn : 0 < Nat.card α := Nat.card_pos_iff.mpr ⟨⟨r default⟩,hr.finite⟩
  rw [uniform_trunc _ (B := B) (fun _ _ e => congrArg (· = a) (dr e)),
    frac, show Nat.card (B → Bool) = 2 ^ B.card from (Reg.raw B).card_eq,
    ← one_div, div_eq_div_iff (by positivity) (by positivity), one_mul, mul_comm] at h
  exact_mod_cast h.symm

lemma recode (hr : Balanced r) (hs : Balanced s) (dr : DependsOn r B) (ds : DependsOn s B) :
    ∃ g : Gate, Based g B ∧ ∀ x, r (g x) = s x := by
  have hn : 0 < Nat.card α := Nat.card_pos_iff.mpr ⟨⟨r default⟩,hr.finite⟩
  let e := fun a => (Finite.card_eq.mp (Nat.eq_of_mul_eq_mul_left hn
    ((card_fiber hs ds a).symm.trans (card_fiber hr dr a)))).some
  let q := Reg.raw B
  let k := Equiv.ofFiberEquiv e
  refine ⟨q.gate k, q.based k, fun w => ?_⟩
  have ev (x : TapeBits) : Agree B (truncBits (q x)) x := q.eq_iff.mp (raw_trunc _)
  have h : q (q.gate k w) = k (q w) := q.put_apply _ _
  rw [← dr (ev (q.gate k w)), h, ← ds (ev w)]
  exact Equiv.ofFiberEquiv_map e _

private lemma reg_balanced (q : Reg α) : Balanced q where
  isLocal := ⟨_,q.dep⟩
  finite := Finite.of_equiv _ q.code
  prob_eq a := by
    rw [uniform_trunc _ (B := q.bits) (fun _ _ e => congrArg (· = a) (q.dep e)), frac]
    have e (x : q.bits → Bool) : q (truncBits x) = q.code x := congrArg q.code (raw_trunc x)
    simp_rw [e, ← Equiv.eq_symm_apply]
    rw [Nat.card_congr q.code, Nat.card_eq_one_iff_unique.mpr
      ⟨inferInstance, ⟨⟨_,rfl⟩⟩⟩, Nat.cast_one, one_div]

private lemma ones_val (S : Finset ℕ) (i : ℕ) :
    ones S i = if i ∈ S then 1 else 0 := by simp [ones, Finsupp.single_apply]

private lemma ones_support (S : Finset ℕ) : (ones S).support = S := by
  ext; simp [ones_val]

private lemma recode_reg (hr : Balanced r) (dr : DependsOn r B) :
    ∃ (g : Gate) (q : Reg α), Based g B ∧ ↑q.bits ⊆ (B : Set ℕ) ∧ ∀ x, r (g x) = q x := by
  have dvd : Nat.card α ∣ 2 ^ B.card := ⟨_,card_fiber hr dr (r default)⟩
  obtain ⟨n,hn,e⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dvd
  obtain ⟨C,-,hc,rfl⟩ := Finset.exists_subsuperset_card_eq (Finset.empty_subset B) (by simp) hn
  obtain ⟨q,hq⟩ := Reg.exists_bits C e
  have hb : (q.bits : Set ℕ) ⊆ B := Finset.coe_subset.mpr (hq.le.trans hc)
  obtain ⟨g,hg,p⟩ := recode hr (reg_balanced q) dr (q.dep.mono hb)
  exact ⟨g,q,hg,hb,p⟩


private theorem dep_inter {I J : Set ℕ} (h : DependsOn r I) (k : DependsOn r J) :
    DependsOn r (I ∩ J) := by
  classical
  intro x y e
  let z : TapeBits := fun i => if i ∈ I then x i else y i
  have zx : r z = r x := h fun _ hi => ite_eq_left hi
  refine zx.symm.trans (k fun i hi => ?_)
  by_cases hi' : i ∈ I
  · exact (ite_eq_left hi').trans (e i ⟨hi',hi⟩)
  · exact ite_eq_right hi'
private theorem exists_min_bits {P : Set ℕ → Prop} (h : ∃ B : Finset ℕ, P B)
    (inter : ∀ ⦃I J⦄, P I → P J → P (I ∩ J)) :
    ∃ B : Finset ℕ, P B ∧ ∀ I, P I → ↑B ⊆ I := by
  classical
  obtain ⟨B, hB, hmin⟩ := WellFounded.has_min wellFounded_lt
    {B : Finset ℕ | P B} h
  refine ⟨B, hB, fun I hI => ?_⟩
  let J := ((B : Set ℕ) ∩ I)
  have fin : J.Finite := B.finite_toSet.inter_of_left I
  have hj : P fin.toFinset := by rw [fin.coe_toFinset]; exact inter hB hI
  have eq : fin.toFinset = B := by
    have sub : fin.toFinset ≤ B := fun _ hi => (fin.mem_toFinset.mp hi).1
    exact sub.eq_or_lt.resolve_right (hmin _ hj)
  exact fun i hi => (fin.mem_toFinset.mp (by rwa [eq])).2

private lemma reading_spec (hr : Balanced r) :
    ∃ g S, Presents r g S ∧ reading r = ⟨g, ones S⟩ ∧
      ∀ I, DependsOn r I → (reading r).On I := by
  unfold reading
  split
  next e =>
    obtain ⟨hp,ho⟩ := e.choose_spec.choose_spec
    exact ⟨_,_,hp,rfl,ho⟩
  next e =>
    exfalso
    obtain ⟨B,hB,hmin⟩ := exists_min_bits (P := DependsOn r) hr.isLocal
      (fun _ _ => dep_inter)
    obtain ⟨g,q,hg,hq,p⟩ := recode_reg hr hB
    refine e ⟨g,q.bits,fun x y => by rw [p,p,q.eq_iff],fun I hi => ?_⟩
    exact ⟨hg.mono (hmin I hi), by simpa only [ones_support] using hq.trans (hmin I hi)⟩

variable {X : Type 1} [Flags X] [FlagTheory.{1}] (m : Meter X)

lemma read_eq (h : Balanced r) {g : Gate} {S : Finset ℕ} (p : Presents r g S) :
    m.read r = m.act g (m.dial (ones S)) := by
  obtain ⟨k,T,q,e,-⟩ := reading_spec h
  have a : m.act (g⁻¹ * k) (m.dial (ones T)) = m.dial (ones S) := by
    apply m.pos
    intro x y
    rw [q, p, Gate.mul_apply, Gate.mul_apply]
    change _ ↔ r (g.perm (g.perm.symm _)) = r (g.perm (g.perm.symm _))
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [Meter.read, e, ← a, Meter.act, ← gateAct_mul', mul_inv_cancel_left]
  rfl

lemma act_read (g : Gate) (hr : Balanced r) (hs : Balanced s)
    (h : ∀ x, s (g x) = r x) : m.act g (m.read r) = m.read s := by
  obtain ⟨k,T,p,-⟩ := reading_spec hr
  have q : Presents s (g * k) T := fun x y => by
    rw [Gate.mul_apply, Gate.mul_apply, h, h, p]
  rw [read_eq m hr p, read_eq m hs q]
  exact (gateAct_mul' ..).symm

private lemma varianceBits_eq' {S : Finset ℕ} {a : Vec} (h : a.support ⊆ S) :
    varianceBits a = Real.log 2 * ∑ i ∈ S, (a i) ^ 2 :=
  congrArg _ (Finset.sum_subset h fun i _ hi => by simp [Finsupp.notMem_support_iff.mp hi])

private lemma varianceBits_smul' (s : ℝ) (a : Vec) :
    varianceBits (s • a) = s ^ 2 * varianceBits a := by
  rw [varianceBits_eq' Finsupp.support_smul, varianceBits]
  simp only [Finsupp.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  exact mul_left_comm ..

/-! ## Meter dial & disjoint chamber pairing -/

section MeterSec

private lemma size_dial_sq' (a : Vec) :
    size (m.dial a) ^ 2 = rate X * varianceBits a := by
  simpa only [sub_zero, m.dial_zero, size] using m.dial_dist_sq a 0

private lemma pair_dial' {S : Finset ℕ} {a b : Vec} (ha : a.support ⊆ S) (hb : b.support ⊆ S) :
    pair (m.dial a) (m.dial b) =
      rate X * Real.log 2 * ∑ i ∈ S, a i * b i := by
  rw [pair, size_dial_sq' m, size_dial_sq' m, m.dial_dist_sq,
    varianceBits_eq' ha, varianceBits_eq' hb,
    varianceBits_eq' (Finsupp.support_sub.trans (Finset.union_subset ha hb))]
  simp only [Finsupp.sub_apply, sub_sq, mul_assoc, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

private lemma pair_dial_add' (a b c : Vec) :
    pair (m.dial (a + b)) (m.dial c) =
      pair (m.dial a) (m.dial c) + pair (m.dial b) (m.dial c) := by
  let S := a.support ∪ b.support ∪ c.support
  have hc : c.support ⊆ S := Finset.subset_union_right
  rw [pair_dial' m (Finsupp.support_add.trans Finset.subset_union_left) hc,
    pair_dial' m (Finset.subset_union_left.trans Finset.subset_union_left) hc,
    pair_dial' m (Finset.subset_union_right.trans Finset.subset_union_left) hc]
  simp [add_mul, Finset.sum_add_distrib, mul_add]

private lemma pair_dial_smul' (s : ℝ) (a b : Vec) :
    pair (m.dial (s • a)) (m.dial b) = s * pair (m.dial a) (m.dial b) := by
  rw [pair_dial' m (Finsupp.support_smul.trans Finset.subset_union_left) Finset.subset_union_right,
    pair_dial' m Finset.subset_union_left Finset.subset_union_right]
  simp only [Finsupp.smul_apply, smul_eq_mul, mul_assoc s, ← Finset.mul_sum]
  ring

private lemma dial_add' (a b : Vec) : m.dial (a + b) = cadd (m.dial a) (m.dial b) := by
  have left : pair (m.dial a) (m.dial (a + b)) =
      size (m.dial a) ^ 2 + pair (m.dial a) (m.dial b) := by
    rw [AR.pair_comm, pair_dial_add' m, pair_self, AR.pair_comm]
  have right : pair (m.dial b) (m.dial (a + b)) =
      pair (m.dial a) (m.dial b) + size (m.dial b) ^ 2 := by
    rw [AR.pair_comm, pair_dial_add' m, pair_self]
  apply eq_cadd
  rw [← pair_self (m.dial (a + b)), pair_dial_add' m, left, right]
  exact le_of_eq (by ring)

private lemma dial_smul' {s : ℝ} (hs : 0 ≤ s) (a : Vec) : m.dial (s • a) = dil s (m.dial a) := by
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [dist_sq_eq, pair_dil_right hs, pair_dial_smul' m, pair_self, size_dil hs,
    mul_pow, size_dial_sq' m, size_dial_sq' m, varianceBits_smul']
  ring

end MeterSec

lemma paired_read (hr : Balanced r) (dr : DependsOn r B) {u : Param}
    (h₁ : u.h ≤ Real.log (Nat.card α)) (h₂ : Real.log (Nat.card α) ≤ u.L ^ (0.001:ℝ) * u.h) :
    let z := dil (Real.sqrt u.h)⁻¹ (m.read r)
    m.Ch B z ∧ ∃ y, m.Ch B y ∧ Opp u z y := by
  obtain ⟨g,q,hg,hq,p⟩ := recode_reg hr dr
  let a : Vec := (Real.sqrt u.h)⁻¹ • ones q.bits
  have hp := ph_pos u
  have e : dil (Real.sqrt u.h)⁻¹ (m.read r) = m.act g (m.dial a) := by
    rw [read_eq m hr (g := g) (S := q.bits) (fun x y => by rw [p,p,q.eq_iff]), Meter.act,
       ← gateAct_dil', ← dial_smul' m (by positivity)]
  have sub : (a.support : Set ℕ) ⊆ B :=
    (Finset.coe_subset.mpr Finsupp.support_smul).trans (by rwa [ones_support])
  have va : varianceBits a = Real.log (Nat.card α) / u.h := by
    have qv : varianceBits (ones q.bits) = Real.log (Nat.card α) := by
      rw [q.card_eq, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      simp [varianceBits, ones_support, ones_val, mul_comm]
    rw [show a = (Real.sqrt u.h)⁻¹ • ones q.bits from rfl, varianceBits_smul', qv, inv_pow, Real.sq_sqrt hp.le, div_eq_inv_mul]
  have vn : varianceBits (-a) = varianceBits a := by simp [varianceBits]
  have norm (b : Vec) (hb : varianceBits b = varianceBits a) :
      Normal u (m.act g (m.dial b)) := by
    have pos : 1 ≤ varianceBits b := by rw [hb,va]; exact (one_le_div hp).mpr h₁
    refine ⟨(varianceBits b).toNNReal, ?_, ?_, ?_⟩
    · rwa [Real.coe_toNNReal _ (zero_le_one.trans pos)]
    · rw [Real.coe_toNNReal _ (zero_le_one.trans pos), hb, va]; exact (div_le_iff₀ hp).mpr h₂
    · rw [Meter.act, gateAct, trace_law (riso_embed (m.action g)).toGrade, m.dial_law,
        ENNReal.ofReal_one, one_smul]
  dsimp only
  rw [e]
  refine ⟨⟨⟨g,a⟩,⟨hg,sub⟩,rfl⟩, _, ⟨⟨g,-a⟩,⟨hg,by simpa using sub⟩,rfl⟩,
    norm a rfl, norm (-a) vn, ?_, ?_⟩
  · change cadd (gateAct m.action g (m.dial a)) (gateAct m.action g (m.dial (-a))) = 0
    rw [← gateAct_cadd', ← dial_add', add_neg_cancel, m.dial_zero, gateAct_zero']
  · rw [Meter.act, gateAct, embed_size_push_sq (riso_embed (m.action g)), one_mul,
      size_dial_sq', va]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hp).mpr h₂) rate_nonneg

end Chi

namespace PulseBounds

theorem read_gate {α : Type*} (r : Reg α) (g : Equiv.Perm α) (x : TapeBits) :
    r (r.gate g x) = g (r x) :=
  r.put_apply x (g (r x))

theorem read_shift {u : ParamV} {M : Type} (l : LayoutV u M)
    (f : M → pΓ u) (x : TapeBits) :
    (l.y (l.shift f x), l.mark (l.shift f x)) = (l.y x - f (l.mark x), l.mark x) := by
  unfold LayoutV.shift
  exact read_gate (l.y.prod l.mark l.disj) _ x

theorem mark_shift {u : ParamV} {M : Type} (l : LayoutV u M)
    (f : M → pΓ u) (x : TapeBits) :
    l.mark (l.shift f x) = l.mark x :=
  congrArg Prod.snd (read_shift l f x)

end PulseBounds

namespace SceneVExact
local instance nf {u : ParamV} (d : ActDataV u) : NumberField d.K := d.nf
local instance gal {u : ParamV} (d : ActDataV u) : IsGalois ℚ d.K := d.gal
variable [TapeTheoryFull] [FlagTheory.{1}] {u : ParamV} {d : ActDataV u} (c : SceneVExact d)

structure Duo where
  v : VPlace d.K d.arena.p
  neg : FoldedSqFull.State c.S.toFoldedSqFull
  ch : c.S.meter.Ch c.l.mark.bits neg
  pos : c.S.meter.Ch c.l.mark.bits (c.marker v)
  opp : Chi.Opp u.base (c.marker v) neg
  g : FinEmb d.K d.arena.p → d.script.Br → Gate
  hg (w σ) : Based (g w σ) c.l.mark.bits
  tag (w σ x) : c.key w σ (c.l.mark (g w σ x)) = c.tag v (c.l.mark x)

lemma mark_dep (v) : DependsOn (c.tag v ∘ c.l.mark) c.l.mark.bits :=
  fun _ _ h => congrArg (c.tag v) (c.l.mark.dep h)

lemma duo_exists : Nonempty c.Duo := by
  obtain ⟨v⟩ : Nonempty (VPlace d.K d.arena.p) := Nonempty.map VPlace.mk inferInstance
  obtain ⟨pos,y,hy,o⟩ := Chi.paired_read c.S.meter (c.balanced v) (c.mark_dep v)
    (u := u.base) c.entropy_lo c.entropy_hi
  choose g hg tag using fun (w : FinEmb d.K d.arena.p) (σ : d.script.Br) =>
    Chi.recode (c.balanced (VPlace.mk (w.comp σ))) (c.balanced v) (c.mark_dep _) (c.mark_dep _)
  exact ⟨v,y,hy,pos,o,g,hg,tag⟩

namespace Duo
variable {c} (m : c.Duo)
abbrev src := c.showFlag (c.marker m.v)
abbrev dst := c.showFlag m.neg
def fst (w : FinEmb d.K d.arena.p) := routeFixed c.P.toBAction (m.g w) m.src
def snd (w : FinEmb d.K d.arena.p) := routeFixed c.P.toBAction (m.g w) m.dst

lemma source : Chi.Opp u.base m.src m.dst :=
  m.opp.transport (Y := c.Flag) (embed_realize c.S.toFoldedSqFull c.slot)

lemma destination (w) : Chi.Opp u.base (m.fst w) (m.snd w) :=
  m.source.transport (Y := c.Flag) (riso_embed (homRIso (act_gatesFixed_bijective c.P.toBAction (m.g w))))

lemma send (w σ) :
    c.S.meter.act (m.g w σ) (c.marker m.v) = c.marker (VPlace.mk (w.comp σ)) := by
  unfold marker
  rw [Meter.act, gateAct_dil']
  exact congrArg _ (Chi.act_read c.S.meter _ (c.balanced _) (c.balanced _) (m.tag w σ))

lemma shift_out {M : Type} (l : LayoutV u M) (f : M → pΓ u) (x : TapeBits)
    {i : ℕ} (hi : i ∉ l.y.bits) : l.shift f x i = x i := by
  by_cases j : i ∈ l.mark.bits
  · exact l.mark.eq_iff.mp (PulseBounds.mark_shift l f x) i j
  · exact (l.y.prod l.mark l.disj).put_out _ _ (Finset.notMem_union.mpr ⟨hi,j⟩)

lemma conjugate (w a) :
    c.ripple w a * m.g w = m.g w * (fun σ => c.l.shift (a σ ∘ c.tag m.v)) := by
  funext σ
  have e (x) : c.l.y (m.g w σ x) = c.l.y x := c.l.y.dep (fun i hi =>
    (m.hg w σ).out x (Finset.disjoint_left.mp c.l.disj hi))
  have ey (f x) : c.l.y (c.l.shift f x) = c.l.y x - f (c.l.mark x) :=
    congrArg Prod.fst (PulseBounds.read_shift c.l f x)
  apply Gate.ext
  intro x
  rw [Pi.mul_apply, Pi.mul_apply, ripple, Gate.mul_apply, Gate.mul_apply]
  apply c.l.y.eq_of_eq_and_out
  · rw [ey, e, e, ey, Function.comp_apply, m.tag]
    rfl
  · intro i hi
    rw [shift_out _ _ _ hi]
    by_cases j : i ∈ (c.l.mark.bits : Set ℕ)
    · exact (m.hg w σ).agree (c.l.mark.eq_iff.mp (PulseBounds.mark_shift _ _ _).symm) i j
    rw [(m.hg w σ).out _ j, (m.hg w σ).out _ j, shift_out _ _ _ hi]

variable {Y : c.Flag}
lemma orthos (seed : c.PulseV Y) (w) : pair (m.snd w) Y = 0 ∧ pair Y (m.fst w) = 0 := by
  rw [AR.pair_comm, ← seed.fixed _ (m.hg w), snd, fst, pair_routeFixed, pair_routeFixed]
  exact ⟨seed.ortho m.ch, seed.ortho m.pos⟩

lemma absorb (seed : c.PulseV Y) (w a) :
    dist (routeFixed c.P.toBAction (c.ripple w a) (cadd Y (m.fst w))) (cadd Y (m.fst w)) ^ 2 ≤
      scale c.q / u.L ^ (0.2:ℝ) := by
  have e (x y : c.Flag) :
      routeFixed c.P.toBAction (m.g w) (cadd x y) =
      cadd (routeFixed c.P.toBAction (m.g w) x) (routeFixed c.P.toBAction (m.g w) y) :=
    Chi.embed_cadd (Y := c.Flag) (riso_embed (homRIso (act_gatesFixed_bijective c.P.toBAction (m.g w)))) x y
  rw [← seed.fixed _ (m.hg w), fst, ← e, ← routeFixed_mul, m.conjugate,
    routeFixed_mul, dist_routeFixed]
  exact seed.absorb .. 

end Duo

open Conjectures.Bsd.ShowCurtain
open Conjectures.Bsd.FsRebuildFixed.FSBase
open Conjectures.Bsd.FsRebuildFixed.FsFlow
open Conjectures.Bsd.FsRebuildFixed.TapeExtra
open Conjectures.Bsd.ShaOpsSweetspotV2
open Stage Stage.Obj

/-- At zero history a cheap state already attains the optimum at zero.
The critical-width evaluation is injective and fills its entire view. -/
lemma solvent {X : c.S.states} (hx : c.S.tape.Cheap X.val) :
    0 ≤ c.critical.deg (realize c.S.toFoldedSqFull c.slot X) := by
  letI : c.S.W.Sound := c.S.sound
  have h0 : c.S.tape.deg [] X.val = 0 := by rw [tape_deg_nil, hx.2, neg_zero]
  have opt : c.S.tape.Opt [] 0 X.val := by
    refine ⟨hx.1, ?_⟩
    rw [h0, zero_mul, add_zero, c.S.tape_valid.sol_nil]
    change 0 = (c.S.V 0).obj.vol
    rw [c.S.V_vol, max_self]
  have hw := (Conjectures.Bsd.FsRebuildFixed.FsFlow.stamp_width_pos c.slot.val).le
  have inj := c.S.inj c.slot (w := c.slot.val.width) le_rfl
  have he : (c.S.ev c.slot c.slot.val.width).map (c.S.tape.sat X.val c.slot.val.width) =
      realize c.S.toFoldedSqFull c.slot X := by
    refine eq_of_len_eq (ev_sat c.S.toFoldedSqFull d.arena.unram
      (cheap_nice' c.S.toFoldedSqFull hx).toFine c.slot _) ?_
    have k := tape_len_sec_opt c.S.tape c.S.tape_valid [] opt hw
    rw [TapeFull.sec, c.S.tape_valid.sol_nil, Pi.top_apply, top_inf_eq, h0, zero_add] at k
    rw [Hom.len_map_of_injective inj, k, (embed_realize c.S.toFoldedSqFull c.slot).len_eq]
    rfl
  have h := WC.Bundle.Integral.map_inj' (c.S.ev_integral c.slot c.slot.val.width)
    inj (c.S.tape.sat X.val c.slot.val.width)
  erw [he, c.S.tape_valid.deg_sat] at h
  exact h

lemma cut_showPV (x : FoldedSqFull.State c.S.toFoldedSqFull) (t : ℝ) :
    cut (c.showFlag x) t = realize c.S.toFoldedSqFull c.slot (cut x t) :=
  push_cut (embed_toPush (embed_realize c.S.toFoldedSqFull c.slot)) x t

lemma rate_flag : rate c.Flag = scale c.q * 0.1 := by
  rw [rate_F']
  exact c.vol.trans (actSlot_width_eq c.q)

namespace Duo
variable {c} (m : c.Duo) (r : ℝ) (w : FinEmb d.K d.arena.p)

def col (t : ℝ) : ℝ := gap ⊤
    (c.critical.trace ⟨d.arena.p,VPlace.mk w⟩ r (cut m.src t) ⊔
     c.critical.trace ⟨d.arena.p,VPlace.mk w⟩ r (cut m.dst (-t)))

lemma col_int (hr : 0 ≤ r) : IntegrableOn (m.col r w) (Chi.band u.base) := by
  letI : c.S.W.Sound := c.S.sound
  let v : Conjectures.Bsd.ShaAvImpossibleV1.FinPlace d.K := ⟨d.arena.p,VPlace.mk w⟩
  let Z := F (c.critical.bar v r).Cut
  have h := grade_trace c.critical v hr
  refine (Chi.gap_cadd_clip (push (c.critical.trace v r) m.src : Z)
    (push (c.critical.trace v r) m.dst) (Chi.scope_pos u.base).le).1.congr_fun
    (fun t _ => ?_) measurableSet_Icc
  dsimp only
  rw [push_cut (X := c.Flag) (Y := Z) (grade_toPush h), push_cut (X := c.Flag) (Y := Z) (grade_toPush h)]
  exact (Chi.gap_eq_overlap h (m.source.compl t)).symm

lemma col_ave (t : ℝ) :
    (∑ w, m.col r w t) / (Fintype.card (FinEmb d.K d.arena.p) : ℝ) ≤ c.critical.mass := by
  letI : c.S.W.Sound := c.S.sound
  refine Chi.rebate_patch c.critical (m.source.compl t) ?_ ?_ d.arena.p r
  · rw [src, c.cut_showPV]
    exact c.solvent (c.cheap_marker _ t)
  · rw [dst, c.cut_showPV]
    obtain ⟨z,_,hz⟩ := m.ch
    rw [← hz]
    exact c.solvent (c.S.cheap_eval z _)

end Duo


end SceneVExact
end Conjectures.Bsd.ShaAccessExact
