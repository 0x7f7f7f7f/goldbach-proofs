import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaAvActivationPrimer.AR01CanvasPrism

/- Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Copyright (c) OpenAI. SPDX-License-Identifier: Apache-2.0
   RankCircuits/Glaze/Ruler, ShaFiniteness/Arch/Snap and Flags/Prob,
   ShaAV/SF/Grid and Arch/Snap, Pattern, Lens, Bin. -/
noncomputable section

namespace Conjectures.Bsd
open ShaAvArenaV2 ShaAvArenaV2.Jets
open ShaAvCoarseV1 ShaAvCoarseV1.SAV
open ShaAvImpossibleV1 ShaAvImpossibleV1.AR
open ShaAvActivationPrimer ShaAvJetsComplete
open ShaAvJetsComplete.ArchExt
open PriceFixed ShaAccessExact
open Function Filter
open scoped Topology

local instance a2NF {u:ParamV} (D:ActDataV u): NumberField D.K := D.nf
local instance a2Gal {u:ParamV} (D:ActDataV u): IsGalois ℚ D.K := D.gal
local instance a2Idx {u:ParamV} (D:ActDataV u): NSA.HIdx D.S := D.idx

namespace ShaAvArenaV2
namespace GridV
variable {dim n m:ℕ}
@[simp] lemma coe_inc (h:n ∣ m) (x:GridV dim n): (inc h x:Xtor dim)=x := rfl

variable [NeZero n]
@[simp] lemma coord_val (v:Fin (2*dim) → ZMod n) (i):
    (ofCoord v).val i=ZMod.toAddCircle (v i) := rfl

lemma card: Fintype.card (GridV dim n)=n ^ (2*dim) := by
  rw [← Fintype.card_congr ofCoord.toEquiv]
  simp [ZMod.card]
end GridV

namespace LayoutV
variable {u:ParamV} {M:Type} (l:LayoutV u M)
@[simp] lemma y_inv_shift (f:M → pΓ u) (w:TapeBits):
    l.y ((l.shift f)⁻¹ w)=l.y w+f (l.mark w):=
  congrArg Prod.fst ((l.y.prod l.mark l.disj).put_apply w (l.y w+f (l.mark w), l.mark w))

@[simp] lemma mark_inv_shift (f:M → pΓ u) (w:TapeBits):
    l.mark ((l.shift f)⁻¹ w)=l.mark w:=
  congrArg Prod.snd ((l.y.prod l.mark l.disj).put_apply w (l.y w+f (l.mark w), l.mark w))
end LayoutV

open NumberField
variable {u:ParamV}

namespace ActDataV

variable (D:ActDataV u)

abbrev View := InfinitePlace D.K

instance: IsTotallyComplex D.K where
  isComplex v := by
    rw [← InfinitePlace.not_isReal_iff_isComplex]
    intro h
    obtain ⟨i,hi⟩ := D.arena.imag
    replace hi := congrArg (InfinitePlace.embedding_of_isReal h) hi
    rw [map_pow, map_neg, map_one] at hi
    exact (sq_nonneg _ |>.trans_eq hi).not_gt (by norm_num)

instance: IsTotallyComplex D.script.K:=
  inferInstanceAs (IsTotallyComplex D.K)

def lens (v:D.View): Xtor u.dim ≃+ Xtor u.dim := D.arena.lens v.embedding
end ActDataV

namespace Jets
open Pas

open Classical

variable {K:Amb} [NumberField K] [IsGalois ℚ K] {B:ArenaV u K}
  {A:Type} [Fintype A] {d:ℕ} {point:A → pGrid u d} {t:Xtor u.dim}
  {ε τ R:ℝ} {M:Matrix A A K}

lemma LocalizesV.weaken (h:LocalizesV B point t ε τ R M) {τ' R':ℝ}
    (hτ:τ' ≤ τ) (hR:R ≤ R'): LocalizesV B point t ε τ' R' M := by
  intro e
  obtain ⟨s,r,hs,h₁,h₂,F,hr,hb⟩ := h e
  refine ⟨s,r,hs,fun g => (h₁ g).trans hR, fun g => (h₂ g).trans hR,
    F,hr,fun x y => (hb x y).trans ?_⟩
  gcongr

lemma LocalizesV.inflate {S:Type} [Fintype S] [Nonempty S]
    (h:LocalizesV B point t ε τ R M) (p:Port S A):
    LocalizesV B (point ∘ p.get) t ε τ R (p.infM M) := by
  intro e
  obtain ⟨s,r,hs,hs₁,hs₂,F,hr,hb⟩ := h e
  refine ⟨s,r,hs,hs₁,hs₂,p.infM F,?_,fun x y => ?_⟩
  · have: Nonempty A := (inferInstance:Nonempty S).map p.get
    apply le_of_mul_le_mul_right _ (show 0 < (Nat.card A: ℝ) by exact_mod_cast Nat.card_pos)
    rw [← Nat.cast_mul, OpAlg.port_rank_infM, Nat.cast_mul, mul_right_comm ε,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    gcongr
  · by_cases hc: p.Fiber x y
    · simpa [Port.infM,Port.vary,hc] using hb (p.get x) (p.get y)
    · simp [Port.infM,Port.vary,hc,Real.exp_nonneg]
end Jets

end ShaAvArenaV2

namespace ShaAvActivationPrimer.Arch.Slices

variable {D:Script} {S:SquareFull D} {ι:Type} [Fintype ι] (b:Slices D ι) (g:ι → Gate)
    (t:TapeFull S) [t.Register] {I:Set ℕ}

lemma bend_auto (h:∀ i, Based (g i) I): t.Auto I (b.bend g) := by
  refine ⟨(b.bend_ticket g).good,?_,b.bend_bijective g t⟩
  unfold bend
  suffices ∀ s: Finset ι, (∑ i ∈ s, (Op.gate (g i): D.R)*b.op i).Supported
    {x | Based x I} from this _
  intro s
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact OpAlg.supported_zero _
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine OpAlg.supported_add ?_ ih
    refine OpAlg.supported_mono (OpAlg.supported_mul (OpAlg.supported_gate _) (b.pure i)) ?_
    rintro _ ⟨a,ha,z,hz,rfl⟩
    change a=g i at ha
    change z=1 at hz
    rw [ha,hz,mul_one]
    exact h i

lemma twist_auto (h:∀ i, Based (g i) I) {f:D.R} (hf:t.Auto I f):
    t.Auto I (b.twist g f):=
  ((b.bend_auto g⁻¹ t (fun i => Based.symm (h i))).mul hf).mul (b.bend_auto g t h)

lemma twist_ticket {f:D.R} {w:ℝ} (hf:Ticket D w f): Ticket D w (b.twist g f):=
  (hf.mul_left (b.bend_ticket _)).mul_right (b.bend_ticket _)
end ShaAvActivationPrimer.Arch.Slices

namespace ShaAvActivationPrimer.Photon
namespace Glaze
variable {m:ℕ} [NeZero m]

/-- Boundary sites for blocks of length b. -/
def strip (m b r:ℕ): Finset (ZMod m):=
  (Finset.range (m/b+2)).biUnion fun i =>
    (Finset.Icc (-(r:ℤ)) r).image fun t: ℤ => ((i*b:ℕ): ZMod m)+t

omit [NeZero m] in
lemma strip_count (b r:ℕ):
    (strip m b r).card ≤ (m/b+2)*(2*r+1) := by
  refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun _ _ => Finset.card_image_le).trans ?_)
  rw [Finset.sum_const, Finset.card_range, Int.card_Icc, smul_eq_mul]
  gcongr; omega

lemma peel {b r:ℕ} (hp:0 < b) {x y:ZMod m} (ok:x ∉ strip m b r)
    (dy:(y-x).valMinAbs.natAbs ≤ r): y.val/b=x.val/b := by
  let q := x.val/b
  have low: q*b ≤ x.val := Nat.div_mul_le_self ..
  have high: x.val < (q+1)*b := (Nat.div_lt_iff_lt_mul hp).mp (lt_add_one q)
  have qm: q ≤ m/b := Nat.div_le_div_right x.val_lt.le
  have far (a i:ℕ) (hi:i < m/b+2) (e:(a:ZMod m)=↑(i*b)):
      ¬ (-(r:ℤ) ≤ (x.val:ℤ) - a ∧ (x.val:ℤ) - a ≤ r) := by
    intro t
    refine ok (Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr hi,Finset.mem_image.mpr
      ⟨_,Finset.mem_Icc.mpr t, ?_⟩⟩)
    rw [←e]
    simp
  have lo: q*b+r < x.val := by
    have := far (q*b) q (by omega) rfl; omega
  have hi: x.val+r < (q+1)*b := by
    have := far ((q+1)*b) (q+1) (by omega) rfl; omega
  have sz: x.val+r < m := by
    have g := far m 0 (Nat.succ_pos _) (by simp)
    have := x.val_lt; omega
  let k := (x.val: ℤ)+(y-x).valMinAbs
  have lk: 0 ≤ k := by omega
  have cast: (k.toNat: ZMod m)=y := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg lk]
    simp [k,ZMod.coe_valMinAbs]
  have gy: y.val=k.toNat := cast ▸ ZMod.val_natCast_of_lt (by omega)
  rw [gy]
  apply le_antisymm
  · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hp).mpr (show k.toNat < (q+1)*b by omega))
  · exact (Nat.le_div_iff_mul_le hp).mpr (show q*b ≤ k.toNat by omega)

lemma span_div {b:ℕ} (hp:0 < b) {x y:ZMod m}
    (h:x.val/b=y.val/b): (y-x).valMinAbs.natAbs ≤ b := by
  have half (x y:ZMod m) (h:x.val/b=y.val/b) (le:x.val ≤ y.val):
      (y-x).valMinAbs.natAbs ≤ b := by
    rw [ZMod.valMinAbs_natAbs_eq_min]
    apply le_trans (min_le_left ..)
    have cast: ((y.val-x.val:ℕ): ZMod m)=y-x := by rw [Nat.cast_sub le]; simp
    rw [← cast,ZMod.val_natCast_of_lt ((Nat.sub_le ..).trans_lt y.val_lt)]
    have lo := Nat.div_mul_le_self x.val b
    have hi: y.val < (x.val/b+1)*b := (Nat.div_lt_iff_lt_mul hp).mp (by rw [h]; exact lt_add_one _)
    rw [add_mul,one_mul] at hi; omega
  rcases le_total x.val y.val with le|le
  · exact half x y h le
  rw [← neg_sub x y, ZMod.natAbs_valMinAbs_neg]
  exact half y x h.symm le
end Glaze
section
variable {m d D:ℕ} [NeZero m] [NeZero d] [NeZero D]

def head (_h:m ∣ d) (x:ZMod d): ZMod m:=
  ((x.val/(d/m): ℕ): ZMod m)

theorem head_val (h:m ∣ d) (x:ZMod d):
    (head h x).val=x.val/(d/m) := by
  have hp: 0 < d/m := Nat.div_pos (Nat.le_of_dvd (NeZero.pos _) h) (NeZero.pos _)
  unfold head
  apply ZMod.val_natCast_of_lt
  rw [Nat.div_lt_iff_lt_mul hp, Nat.mul_div_cancel' h]
  exact x.val_lt

omit [NeZero m] [NeZero d] in
theorem head_natCast (h:m ∣ d) (n:ℕ):
    head h (n:ZMod d)=((n/(d/m): ℕ): ZMod m) := by
  rw [head, ZMod.val_natCast, show n % d=n % (m*(d/m)) by rw [Nat.mul_div_cancel' h],
    Nat.mod_mul_left_div_self, ZMod.natCast_mod]

theorem head_head (h:m ∣ d) (g:d ∣ D) (x:ZMod D):
    head h (head g x)=head (h.trans g) x := by
  have e: D/d*(d/m)=D/m := by
    rw [← mul_left_inj' (NeZero.ne m), mul_assoc, Nat.div_mul_cancel h, Nat.div_mul_cancel g,
      Nat.div_mul_cancel (h.trans g)]
  rw [head, head_val, Nat.div_div_eq_div_mul, e]; rfl

def incZ (_h:m ∣ d) (x:ZMod m): ZMod d := ((d/m*x.val: ℕ): ZMod d)

theorem head_add (h:m ∣ d) (x:ZMod d) (y:ZMod m):
    head h (x+incZ h y)=head h x+y := by
  have hp: 0 < d/m := Nat.div_pos (Nat.le_of_dvd (NeZero.pos _) h) (NeZero.pos _)
  rw [← ZMod.natCast_zmod_val x, incZ, ← Nat.cast_add, head_natCast, head_natCast,
    Nat.add_mul_div_left _ _ hp, Nat.cast_add, ZMod.natCast_zmod_val]

theorem incZ_circle (h:m ∣ d) (x:ZMod m):
    ZMod.toAddCircle (incZ h x)=ZMod.toAddCircle x := by
  rw [incZ, ZMod.toAddCircle_natCast]
  conv_rhs => rw [← ZMod.natCast_zmod_val x, ZMod.toAddCircle_natCast]
  have e: ((d/m: ℕ): ℝ)*m=d := by exact_mod_cast Nat.div_mul_cancel h
  have hd: (d:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have hm: (m:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  congr 1
  rw [Nat.cast_mul, div_eq_div_iff hd hm, mul_right_comm, e, mul_comm]

variable {dim m d D:ℕ} [NeZero m] [NeZero d] [NeZero D]

theorem coord_incV (h:m ∣ d) (x:GridV dim m):
    GridV.ofCoord.symm (GridV.inc h x) =
      fun i => incZ h (GridV.ofCoord.symm x i) := by
  obtain ⟨p, rfl⟩ := GridV.ofCoord.surjective x
  rw [GridV.ofCoord.symm_apply_apply, AddEquiv.symm_apply_eq]
  apply Subtype.ext
  funext i
  simp [incZ_circle]

def snapV (h:m ∣ d) (x:GridV dim d): GridV dim m:=
  GridV.ofCoord (fun i => head h (GridV.ofCoord.symm x i))

@[simp] lemma snap_zeroV (h:m ∣ d): snapV (dim := dim) h 0=0 := by
  simp [snapV, head, funext_iff]

lemma snap_addV (h:m ∣ d) (x:GridV dim d) (y:GridV dim m):
    snapV h (x+GridV.inc h y)=snapV h x+y := by
  apply GridV.ofCoord.symm.injective
  funext i
  simp [snapV, coord_incV, head_add]

@[simp] lemma snap_incV (h:m ∣ d) (y:GridV dim m): snapV h (GridV.inc h y)=y := by
  simpa using snap_addV h 0 y

@[simp] lemma snap_selfV (x:GridV dim m): snapV (dvd_refl m) x=x:=
  snap_incV (dvd_refl m) x

lemma snap_snapV (h:m ∣ d) (g:d ∣ D) (x:GridV dim D):
    snapV h (snapV g x)=snapV (h.trans g) x := by simp [snapV, head_head]

lemma snap_eqV (h:m ∣ d) (x y:GridV dim d):
    snapV h x=snapV h y ↔
      ∀ i, (GridV.ofCoord.symm x i).val/(d/m)=(GridV.ofCoord.symm y i).val/(d/m) := by
  simp only [snapV, EmbeddingLike.apply_eq_iff_eq, funext_iff]
  simp only [← head_val h, (ZMod.val_injective m).eq_iff]

-- As in RankCircuits.Glaze.Ruler.
private lemma norm_circleV (z:ZMod d):
    ‖ZMod.toAddCircle z‖=(z.valMinAbs.natAbs: ℝ)/d := by
  have h: z.valMinAbs.natAbs*2 ≤ d:=
    (Nat.le_div_iff_mul_le (by decide)).mp (ZMod.natAbs_valMinAbs_le z)
  have h': |(z.valMinAbs:ℝ)| * 2 ≤ d := by
    simpa using Nat.cast_le (α := ℝ) |>.mpr h
  have hd: (0:ℝ) < d := by exact_mod_cast NeZero.pos d
  conv_lhs => rw [← ZMod.coe_valMinAbs z, ZMod.toAddCircle_intCast]
  rw [(AddCircle.norm_coe_eq_abs_iff _ (by norm_num)).mpr ?_]
  · simp [abs_div, abs_of_pos hd]
  · rw [abs_div, abs_of_pos hd, abs_one, div_le_div_iff₀ hd (by norm_num), one_mul]
    exact h'

lemma close_iffV (x y:GridV dim d) (r:ℕ):
    d*dist (x:Xtor dim) (y:Xtor dim) ≤ (r:ℝ) ↔
      ∀ i, (GridV.ofCoord.symm x i - GridV.ofCoord.symm y i).valMinAbs.natAbs ≤ r := by
  obtain ⟨p,rfl⟩ := GridV.ofCoord.surjective x
  obtain ⟨q,rfl⟩ := GridV.ofCoord.surjective y
  have hd: (0:ℝ) < d := by exact_mod_cast NeZero.pos d
  rw [mul_comm, ← le_div_iff₀ hd, dist_pi_le_iff (by positivity)]
  simp only [GridV.coord_val, AddEquiv.symm_apply_apply, dist_eq_norm, ← map_sub,
    norm_circleV, div_le_div_iff_of_pos_right hd, Nat.cast_le]

lemma snap_closeV {h:m ∣ d} {x y:GridV dim d} (he:snapV h x=snapV h y):
    dist (x:Xtor dim) (y:Xtor dim) ≤ 1/m := by
  have hp: 0 < d/m := Nat.div_pos (Nat.le_of_dvd (NeZero.pos _) h) (NeZero.pos _)
  have e := (snap_eqV ..).mp he
  have hd: (0:ℝ) < d := by exact_mod_cast NeZero.pos d
  rw [← mul_le_mul_iff_right₀ hd, mul_one_div, ← Nat.cast_div h
    (by exact_mod_cast NeZero.ne m), close_iffV]
  exact fun i => Glaze.span_div hp (e i).symm

lemma snap_distV (h:m ∣ d) (x:GridV dim d):
    dist (x:Xtor dim) (snapV h x) ≤ 1/m := by
  rw [← GridV.coe_inc h]
  exact snap_closeV (snap_incV h (snapV h x)).symm

open Finset Classical

def slabV (s:Finset (ZMod d)) (i:Fin (2*dim)):=
  Fintype.piFinset fun j => if i=j then s else univ

lemma card_slabV (s:Finset (ZMod d)) (i:Fin (2*dim)):
    d*(slabV s i).card=d ^ (2*dim)*s.card := by
  rw [slabV, Fintype.card_piFinset]
  have eqn (x:ℕ): (∏ j, (if i=j then x else 1))=x := by
    simp
  conv_lhs => lhs; rw [← eqn d]
  conv_rhs =>
    rhs; rw [← eqn s.card]
  rw [show d ^ (2*dim) = ∏ _: Fin (2*dim), d by simp,
    ← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  by_cases h: i=j <;> simp [h, ZMod.card]

def edgeV (_h:m ∣ d) (r:ℝ): Finset (GridV dim d):=
  let s := Glaze.strip d (d/m) ⌈d*r⌉₊
  (univ.biUnion (slabV s)).map GridV.ofCoord.toEquiv.toEmbedding

lemma agree_off_edgeV (h:m ∣ d) (x y:GridV dim d) (r:ℝ) (hx:x ∉ edgeV h r)
    (hxy:dist (x:Xtor dim) (y:Xtor dim) ≤ r): snapV h x=snapV h y := by
  have hp: 0 < d/m := Nat.div_pos (Nat.le_of_dvd (NeZero.pos _) h) (NeZero.pos _)
  have hxy': d*dist (y:Xtor dim) (x:Xtor dim) ≤ (⌈d*r⌉₊: ℝ) := by
    rw [dist_comm]
    exact (mul_le_mul_of_nonneg_left hxy (by positivity)).trans (Nat.le_ceil _)
  rw [close_iffV] at hxy'
  rw [snap_eqV]
  intro i
  refine (Glaze.peel hp ?_ (hxy' i)).symm
  intro hi
  apply hx
  unfold edgeV
  refine mem_map.mpr ⟨GridV.ofCoord.symm x, ?_, GridV.ofCoord.apply_symm_apply x⟩
  refine mem_biUnion.mpr ⟨i, mem_univ _, Fintype.mem_piFinset.mpr ?_⟩
  intro j
  by_cases e: i=j
  · subst j; simpa
  · simp [e]

lemma edge_cardV (h:m ∣ d) (r:ℝ) (hr:0 ≤ r):
    ((edgeV (dim := dim) h r).card: ℝ) ≤
      Nat.card (GridV dim d)*(18*dim*m*(r+1/d)) := by
  have hp: 0 < d/m := Nat.div_pos (Nat.le_of_dvd (NeZero.pos _) h) (NeZero.pos _)
  have hs := Glaze.strip_count (m := d) (d/m) ⌈d*r⌉₊
  rw [show d/(d/m)=m from Nat.div_eq_of_eq_mul_right hp (Nat.div_mul_cancel h).symm] at hs
  have he: d*(edgeV (dim := dim) h r).card ≤
      (2*dim)*(d^(2*dim)*((m+2)*(2*⌈d*r⌉₊ + 1))) := by
    rw [edgeV, card_map]
    refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
    rw [mul_sum]
    simp_rw [card_slabV]
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    gcongr
  have hm: (1:ℝ) ≤ m := by exact_mod_cast NeZero.pos m
  have hd: (0:ℝ) < d := by exact_mod_cast NeZero.pos d
  rw [Nat.card_eq_fintype_card, GridV.card, Nat.cast_pow]
  rw [← mul_le_mul_iff_right₀ hd]
  calc
    _ ≤ (2*dim:ℝ)*((d:ℝ)^(2*dim)*((m+2)*(2*(⌈d*r⌉₊: ℝ)+1))) := by exact_mod_cast he
    _ ≤ (2*dim:ℝ)*((d:ℝ)^(2*dim)*(3*m*(3*(d*r+1)))) := by
      gcongr
      · linarith
      · linarith [mul_nonneg hd.le hr, Nat.ceil_lt_add_one (show 0 ≤ (d:ℝ)*r by positivity)]
    _=_ := by field_simp; ring

lemma agree_via_snapV (h:m ∣ d) (g:d ∣ D) (x y:GridV dim D) (r:ℝ)
    (hx:snapV g x ∉ edgeV h (r+2/d)) (hxy:dist (x:Xtor dim) (y:Xtor dim) ≤ r):
    snapV (h.trans g) x=snapV (h.trans g) y := by
  rw [← snap_snapV h g x, ← snap_snapV h g y]
  apply agree_off_edgeV _ _ _ _ hx
  apply (dist_triangle4 _ (x:Xtor dim) (y:Xtor dim) _).trans
  rw [dist_comm _ (x:Xtor dim)]
  rw [show r+2/(d:ℝ)=1/d+r+1/d by ring]
  exact add_le_add (add_le_add (snap_distV g x) hxy) (snap_distV g y)


end
section
variable {dim d m D:ℕ}

/-- All translations of a position by a subgroup are achieved by gates. -/
structure OrbitV (h:m ∣ D) (x:TapeBits → GridV dim D): Prop where
  loc: Local x
  move (q:GridV dim m): ∃ g: Gate, ∀ w, x (g w)=x w+GridV.inc h q

lemma OrbitV.mono {h:d ∣ D} {x:TapeBits → GridV dim D} (hx:OrbitV h x) (g:m ∣ d):
    OrbitV (g.trans h) x:=
  ⟨hx.loc, fun q => hx.move (GridV.inc g q)⟩

lemma autoGridV (e:Xtor dim ≃+ Xtor dim) (x:GridV dim D): e x ∈ gridV dim D := by
  rw [mem_gridV, ← map_nsmul, GridV.val_killed, map_zero]

def projectV (e:Xtor dim ≃+ Xtor dim): GridV dim D ≃+ GridV dim D where
  toFun x := ⟨e x, autoGridV e x⟩
  invFun x := ⟨e.symm x, autoGridV e.symm x⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv x := Subtype.ext (e.apply_symm_apply x)
  map_add' x y := Subtype.ext (e.map_add x y)

lemma project_valV (e:Xtor dim ≃+ Xtor dim) (x:GridV dim D):
    (projectV e x:Xtor dim)=e x := rfl

lemma project_incV (e:Xtor dim ≃+ Xtor dim) (h:m ∣ D) (x:GridV dim m):
    projectV e (GridV.inc h x)=GridV.inc h (projectV e x) := rfl

lemma OrbitV.projected {h:m ∣ D} {x:TapeBits → GridV dim D} (hx:OrbitV h x) (e:Xtor dim ≃+ Xtor dim):
    OrbitV h (fun w => projectV e (x w)) where
  loc := by
    obtain ⟨I,hI⟩ := hx.loc
    exact ⟨I, fun _ _ hxy => congrArg (projectV e) (hI hxy)⟩
  move q := by
    obtain ⟨q,rfl⟩ := (projectV e).surjective q
    obtain ⟨g,hg⟩ := hx.move q
    exact ⟨g, fun w => by rw [hg, map_add, project_incV]⟩

/-- `d`: grid of the test; `m`: orbit grid used to control boundary
probabilities, can often take it to be the full grid `D`. -/
structure PatternV (dim:ℕ) (hd:d ∣ D) (hm:m ∣ D) where
  start: TapeBits → GridV dim D
  b: TapeBits → ℤ
  gate: GridV dim d → Gate
  orbit (z:GridV dim D): OrbitV hm (fun w => start w+b w • z)
  action (q:GridV dim d) (w:TapeBits):
    start ((gate q)⁻¹ w)=start w+b w • GridV.inc hd q
  keep (q:GridV dim d) (w:TapeBits):
    b ((gate q)⁻¹ w)=b w

namespace PatternV

variable {hd:d ∣ D} {hm:m ∣ D} (p:PatternV dim hd hm)

def pos (z:GridV dim D) (w:TapeBits): GridV dim D:=
  p.start w+p.b w • z

lemma pos_zero: p.pos 0=p.start := by funext; simp [pos]

lemma gate_pos (z:GridV dim D) (q:GridV dim d) (w:TapeBits):
    p.pos z ((p.gate q)⁻¹ w)=p.pos (GridV.inc hd q+z) w := by
  rw [pos, pos, p.action, p.keep, smul_add, add_assoc]

lemma start_orbit: OrbitV hm p.start := by
  rw [← pos_zero]
  exact p.orbit 0

lemma pos_dist (e:Xtor dim ≃+ Xtor dim) (z z':GridV dim D) (w:TapeBits):
    dist (projectV e (p.pos z w): Xtor dim) (projectV e (p.pos z' w): Xtor dim) ≤
      |(p.b w: ℝ)| * dist (e z) (e z') := by
  simp only [pos, project_valV, AddSubgroup.coe_add, AddSubgroup.coe_zsmul, map_add, map_zsmul,
    dist_add_left]
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub]
  exact norm_zsmul_le ..
end PatternV

variable {u:ParamV} {K:Amb} [NumberField K] [IsGalois ℚ K]
variable (B:ArenaV u K) {M:Type} (l:LayoutV u M)

def centerV (w:TapeBits): pGrid u u.D := B.iso (l.y w)

def offsetPosV (z:M → pGrid u u.D) (w:TapeBits): pGrid u u.D:=
  centerV B l w+z (l.mark w)

lemma offset_orbitV (z:M → pGrid u u.D):
    OrbitV (dvd_refl u.D) (offsetPosV B l z) where
  loc := by
    refine ⟨l.bits, fun x y h => ?_⟩
    have hy: l.y x=l.y y := l.y.dep (fun i hi => h i (Finset.mem_union_left _ hi))
    have hm: l.mark x=l.mark y := l.mark.dep (fun i hi => h i (Finset.mem_union_right _ hi))
    simp [offsetPosV, centerV, hy, hm]
  move q := by
    refine ⟨(l.shift (fun _ => B.iso.symm q))⁻¹, fun w => ?_⟩
    change _=offsetPosV B l z w+q
    simp [offsetPosV, centerV, add_right_comm]

lemma center_orbitV: OrbitV (dvd_refl u.D) (centerV B l) := by
  have e: offsetPosV B l 0=centerV B l := by funext; simp [offsetPosV]
  rw [← e]
  exact offset_orbitV ..

lemma center_shiftV (f:M → pΓ u) (w:TapeBits):
    centerV B l ((l.shift f)⁻¹ w)=offsetPosV B l (fun m => B.iso (f m)) w := by
  rw [centerV, offsetPosV, centerV, l.y_inv_shift, map_add]

/-- Pattern for final tests on a marker-controlled shift. -/
def layoutPatternV (hd:d ∣ u.D) (β:M → ℤ):
    PatternV u.dim hd (dvd_refl u.D) where
  start := centerV B l
  b w := β (l.mark w)
  gate := Jets.gatesV B l hd β
  orbit z := offset_orbitV B l (fun m => β m • z)
  action q w := by
    simp [Jets.gatesV, center_shiftV, offsetPosV, -zsmul_eq_mul]
  keep q w := by simp [Jets.gatesV]

lemma layout_posV (hd:d ∣ u.D) (β:M → ℤ) (t:pΓ u) (w:TapeBits):
    (layoutPatternV B l hd β).pos (B.iso t) w =
      centerV B l ((l.shift (fun m => β m • t))⁻¹ w) := by
  simp [PatternV.pos, layoutPatternV, center_shiftV, offsetPosV, -zsmul_eq_mul]


end
section
variable {dim d m D:ℕ} [NeZero d] [NeZero m] [NeZero D]

def binV (h:m ∣ D) (e:Xtor dim ≃+ Xtor dim) (x:TapeBits → GridV dim D) (w:TapeBits): GridV dim m:=
  snapV h (projectV e (x w))

variable {h:m ∣ D} {g:d ∣ D} {x y:TapeBits → GridV dim D}

lemma OrbitV.snap_balanced (hx:OrbitV h x): Balanced (fun w => snapV h (x w)) := by
  apply balanced_of_prob_constant (local_map hx.loc (snapV h))
  intro a b
  obtain ⟨g,hg⟩ := hx.move (a-b)
  refine prob_gate_congr g fun w => ?_
  simp only [Function.comp_apply]
  rw [hg, snap_addV, ← eq_sub_iff_add_eq, sub_sub_cancel]

lemma OrbitV.bin_balanced (hx:OrbitV h x) (e:Xtor dim ≃+ Xtor dim): Balanced (binV h e x):=
  (hx.projected e).snap_balanced

lemma bin_finerV (h:m ∣ d) (g:d ∣ D) (e:Xtor dim ≃+ Xtor dim) (x:TapeBits → GridV dim D)
    (u v:TapeBits) (he:binV g e x u=binV g e x v):
    binV (h.trans g) e x u=binV (h.trans g) e x v := by
  simpa only [binV, snap_snapV] using congrArg (snapV h) he

lemma OrbitV.prob_ne_bin (hx:OrbitV g x) (h:m ∣ d) (e:Xtor dim ≃+ Xtor dim)
    {r:ℝ} (hxy:∀ w, dist (e (x w)) (e (y w)) ≤ r):
    prob (fun w => binV (h.trans g) e x w ≠ binV (h.trans g) e y w) ≤
      18*dim*m*(r+3/d) := by
  classical
  have hr: 0 ≤ r := dist_nonneg.trans (hxy default)
  let p: GridV dim d → Prop := fun i => i ∈ edgeV h (r+2/d)
  refine le_trans (b := prob fun w => p (binV g e x w)) (prob_mono fun w hne => ?_) ?_
  · exact of_not_not fun hw => hne (agree_via_snapV h g _ _ r hw (hxy w))
  rw [balanced_prob_eq_frac (hx.bin_balanced e) p, frac_card, div_le_iff₀ (by positivity)]
  have hc := edge_cardV (dim := dim) h (r+2/d) (by positivity)
  rw [show Finset.univ.filter p=edgeV h (r+2/d) by ext; simp [p]]
  rw [Nat.card_eq_fintype_card] at hc
  exact hc.trans_eq (by ring)

variable {n:ℕ}

omit [NeZero d] in
lemma PatternV.bin_gate {f:n ∣ D} (p:PatternV dim f g) (e:Xtor dim ≃+ Xtor dim)
    (t:GridV dim D) (q:GridV dim n) (w:TapeBits):
    binV h e (p.pos t) ((p.gate q)⁻¹ w)=binV h e (p.pos (GridV.inc f q+t)) w := by
  rw [binV, binV, p.gate_pos]

lemma PatternV.prob_ne_bin {f:n ∣ D} (p:PatternV dim f g) (h:m ∣ d) (e:Xtor dim ≃+ Xtor dim)
    {C R:ℝ} (hb:∀ w, |(p.b w: ℝ)| ≤ C)
    {z z':GridV dim D} (hz:dist (e z) (e z') ≤ R):
    prob (fun w => binV (h.trans g) e (p.pos z) w ≠ binV (h.trans g) e (p.pos z') w) ≤
      18*dim*m*(C*R+3/d):=
  (p.orbit z).prob_ne_bin h e fun w =>
    (p.pos_dist e z z' w).trans (mul_le_mul (hb w) hz dist_nonneg
      ((abs_nonneg _).trans (hb w)))

variable {u:ParamV} {K:Amb} [NumberField K] [IsGalois ℚ K]
    (B:ArenaV u K) {M:Type} (l:LayoutV u M)

def shiftCenterV (f:M → pΓ u) (w:TapeBits): pGrid u u.D:=
  centerV B l ((l.shift f)⁻¹ w)

lemma shiftCenter_orbitV (f:M → pΓ u):
    OrbitV (dvd_refl u.D) (shiftCenterV B l f) := by
  rw [show shiftCenterV B l f=_ from funext (center_shiftV B l f)]
  apply offset_orbitV

/-- Shift rounded after projection. -/
def roundedV (g:d ∣ u.D) (e:Xtor u.dim ≃+ Xtor u.dim) (a:pΓ u): pΓ u:=
  B.iso.symm ((projectV e).symm (GridV.inc g (snapV g (projectV e (B.iso a)))))

lemma rounded_eqV (g:d ∣ u.D) (e:Xtor u.dim ≃+ Xtor u.dim) (f:M → pΓ u) (w:TapeBits):
    projectV e (shiftCenterV B l (roundedV B g e ∘ f) w) =
    projectV e (centerV B l w)+GridV.inc g (snapV g (projectV e (B.iso (f (l.mark w))))) := by
  simp [shiftCenterV, center_shiftV, roundedV, offsetPosV]

lemma rounded_distV (g:d ∣ u.D) (e:Xtor u.dim ≃+ Xtor u.dim) (f:M → pΓ u) (w:TapeBits):
    dist (e (shiftCenterV B l f w)) (e (shiftCenterV B l (roundedV B g e ∘ f) w)) ≤ 1/d := by
  rw [← project_valV, ← project_valV, rounded_eqV, shiftCenterV, center_shiftV,
    offsetPosV, map_add, AddSubgroup.coe_add, AddSubgroup.coe_add, GridV.coe_inc, dist_add_left]
  exact snap_distV ..

lemma rounded_binV (g:d ∣ u.D) (e:Xtor u.dim ≃+ Xtor u.dim) (f:M → pΓ u) (w:TapeBits):
    binV g e (shiftCenterV B l (roundedV B g e ∘ f)) w =
      binV g e (centerV B l) w+snapV g (projectV e (B.iso (f (l.mark w)))) := by
  rw [binV, rounded_eqV, snap_addV, binV]

lemma center_depV: DependsOn (centerV B l) l.y.bits := fun _ _ h => congrArg B.iso (l.y.dep h)

lemma center_bin_depV (h:m ∣ u.D) (e:Xtor u.dim ≃+ Xtor u.dim):
    DependsOn (binV h e (centerV B l)) l.y.bits:=
  fun _ _ k => congrArg (snapV h ∘ projectV e) (center_depV B l k)

variable {α:Type*} {q:M → α}

lemma balanced_bin_jointV (h:m ∣ u.D) (e:Xtor u.dim ≃+ Xtor u.dim) (hq:Balanced (q ∘ l.mark)):
    Balanced (fun w => (binV h e (centerV B l) w, q (l.mark w))):=
  balanced_prod (((center_orbitV B l).mono h).bin_balanced e) hq (center_bin_depV ..)
    (fun _ _ k => congrArg q (l.mark.dep k)) (Finset.disjoint_coe.mpr l.disj)

lemma balanced_shift_jointV (h:m ∣ u.D) (e:Xtor u.dim ≃+ Xtor u.dim) (hq:Balanced (q ∘ l.mark))
    (f:M → pΓ u):
    Balanced (fun w => (binV h e (shiftCenterV B l f) w, q (l.mark w))) := by
  simpa only [binV, shiftCenterV, l.mark_inv_shift]
    using balanced_gate (balanced_bin_jointV B l h e hq) ((l.shift f)⁻¹)

lemma rounded_joint_iffV (g:d ∣ u.D) (e:Xtor u.dim ≃+ Xtor u.dim)
    (q:M → α) (a:α → pΓ u) (x y:TapeBits):
    let p := binV g e (centerV B l)
    let r := binV g e (shiftCenterV B l (roundedV B g e ∘ (a ∘ q)))
    ((p x, q (l.mark x))=(p y, q (l.mark y))) ↔ ((r x, q (l.mark x))=(r y, q (l.mark y))) := by
  simp only [Prod.mk.injEq, rounded_binV, Function.comp_apply]
  by_cases h: q (l.mark x)=q (l.mark y) <;> simp [h]


end
end ShaAvActivationPrimer.Photon

open MeasureTheory ProbabilityTheory
open ShaAvActivationPrimer.Photon

namespace ShaAvActivationPrimer.Arch
section
section

section
variable [FlagTheory.{1}] {X:Type 1} [Flags X]

lemma law_ext {x y:X} (h:∀ r, len (cut x r)=len (cut y r)):
    displ 0 x=displ 0 y := by
  refine Measure.ext_of_Ici _ _ fun r => ?_
  rw [← measureReal_eq_measureReal_iff, tail_displ', tail_displ', h]

lemma second_moment (x:X): ∫ z, z ^ 2 ∂displ 0 x=size x ^ 2 := by
  rw [(DisplAPI.laws X).displ_area,
    ((DisplAPI.laws X).area_eq_iff (BT.tight _)).mpr (BT.tight _), dist_origin_left]

lemma law_dil {x:X} {a:ℝ} (ha:0 < a):
    displ 0 (dil a x)=(displ 0 x).map (fun z => a*z) := by
  refine Measure.ext_of_Ici _ _ fun r => ?_
  rw [Measure.map_apply (by fun_prop) measurableSet_Ici]
  have e: (fun z:ℝ => a*z) ⁻¹' Set.Ici r=Set.Ici (r/a) := by
    ext z
    simp only [Set.mem_preimage,Set.mem_Ici,div_le_iff₀ ha,mul_comm a]
  rw [e,← measureReal_eq_measureReal_iff,tail_displ',tail_displ',cut_dil ha]

end

section
variable [FlagTheory.{1}] {L:Type 1} [RankLat L] {ι:Type} [Fintype ι]
    {m:Meter (F L)} {b:Blocks L ι}

lemma law_mix_gate (hb:m.Splits b) (g:ι → Gate) {x:F L} (hx:b.Fits x):
    displ 0 (b.mix (fun i => m.act (g i) x))=displ 0 x := by
  apply law_ext
  intro r
  rw [Blocks.cut_mix,Blocks.len_glue,(hx r).len_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Meter.act,gateAct_cut']
  have h := (m.action (g i)).len_eq (b.block i ⊓ cut x r)
  rw [OrderIso.map_inf,hb.fixed] at h
  exact h

lemma law_mix_dial {α:Type*} {r:ι → TapeBits → α} (hb:m.Splits b)
    (hr:∀ i, Balanced (r i)) (j:ι) (u:Param) (hu:0 < u.h):
    ∃ S, Nat.card α=2 ^ Finset.card S ∧
      displ 0 (b.mix (fun i => m.f u (r i))) =
      displ 0 (dil (Real.sqrt u.h)⁻¹ (m.dial (ones S))) := by
  obtain ⟨k,S,p,_⟩ := reading_spec (hr j)
  refine ⟨S,presents_card (hr j) p,?_⟩
  choose g hg using fun i => balanced_exists_gate (hr i) (hr j)
  have ha: 0 < (Real.sqrt u.h)⁻¹ := by positivity
  have h (i): m.f u (r i) =
      m.act (g i*k) (dil (Real.sqrt u.h)⁻¹ (m.dial (ones S))) := by
    have hi: Presents (r i) (g i*k) S := by
      intro x y
      rw [Gate.mul_apply,Gate.mul_apply,hg,hg]
      exact p x y
    rw [Meter.f,m.read_eq (hr i) hi,Meter.act,gateAct_dil_exact _ _ ha.le]
  rw [funext h]
  apply law_mix_gate hb
  intro t
  rw [cut_dil ha]
  have he: m.eval ⟨1,ones S⟩=m.dial (ones S) := gateAct_one' ..
  exact he ▸ hb.fits_eval ⟨1,ones S⟩ (t/(Real.sqrt u.h)⁻¹)

end
end

section
open Photon

instance pR_neZero (u:ParamV): NeZero (pR u) := ⟨(pR_pos u).ne'⟩
instance seedGrid_neZero (u:ParamV): NeZero (seedGridV u) := by
  obtain ⟨k,hk⟩ := seedGrid_dyadicV u
  exact ⟨by rw [hk]; positivity⟩

lemma i_le_t (u:ParamV): u.i ≤ u.t := by
  change _ ≤ u.base.t
  rw [u.t_eq']
  exact Nat.le_mul_of_pos_right _ u.dim_pos

lemma dvd_seedGridV (u:ParamV): pR u ∣ seedGridV u := by
  apply dyadic_dvd ⟨_,pR_eq u⟩ (seedGrid_dyadicV u)
  have h: (pR u:ℝ) ≤ seedGridV u:=
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (one_le_L u)))
      (seedGrid_boundsV u).1
  exact_mod_cast h

lemma seedGrid_dvdV (u:ParamV): seedGridV u ∣ u.D := by
  refine dyadic_dvd (seedGrid_dyadicV u) ⟨100*Param.B*(u.t*(1+u.dim)),rfl⟩ ?_
  have hR: (pR u:ℝ) ≤ u.X := by
    rw [pR_eq]
    change ((2^u.i: ℕ): ℝ) ≤ ((2^u.t: ℕ): ℝ)
    exact_mod_cast Nat.pow_le_pow_right (by decide:0 < 2) (i_le_t u)
  have hL: u.L ≤ u.X ^ 2 := by
    rw [sq]
    exact mul_le_mul (Real.log_le_self (param_X_pos_V u).le)
      (param_const_le_X (u:=u) (c:=100) (by norm_num)) (by norm_num) (param_X_pos_V u).le
  have hX := one_le_X u
  have hX2: 2 ≤ u.X := param_const_le_X (by norm_num)
  have h: (seedGridV u:ℝ) ≤ u.D := by
    refine (seedGrid_boundsV u).2.trans ?_
    calc
      _ ≤ u.X*(u.X*(u.X ^ 2) ^ 5000):=
        mul_le_mul hX2 (mul_le_mul hR (pow_le_pow_left₀ (L_pos u).le hL _)
          (pow_nonneg (L_pos u).le _) (param_X_pos_V u).le)
          (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (L_pos u).le _)) (param_X_pos_V u).le
      _=u.X ^ (2*5000+1+1) := by
        rw [pow_succ u.X (2*5000+1),pow_succ u.X (2*5000),pow_mul]
        exact (show ∀ a b: ℝ, a*(a*b)=b*a*a by intros; ring) _ _
      _ ≤ (u.D: ℝ) := by
        change ((2^u.t: ℕ): ℝ) ^ (2*5000+1+1) ≤
          ((2^(100*Param.B*(u.t*(1+u.dim))): ℕ): ℝ)
        push_cast
        rw [← pow_mul]
        apply pow_le_pow_right₀ (by norm_num)
        rw [Nat.mul_left_comm (100*Param.B)]
        exact Nat.mul_le_mul_left _ (le_trans (by decide:2*5000+1+1 ≤ 100*Param.B)
          (Nat.le_mul_of_pos_right _ (by omega)))
  exact_mod_cast h

lemma bins_dvdV (u:ParamV): pR u ∣ u.D := (dvd_seedGridV u).trans (seedGrid_dvdV u)

lemma grid_logV {u:ParamV} (d:ℕ) [NeZero d]:
    Real.log (Nat.card (pGrid u d))=2*(u.dim:ℝ)*Real.log d := by
  simp [pGrid,Nat.card_eq_fintype_card,GridV.card,Real.log_pow]

lemma grid_log_RV (u:ParamV):
    Real.log (Nat.card (pGrid u (pR u)))=2*u.base.h := by
  rw [grid_logV, pR_eq, param_h_eq, u.t_eq']
  push_cast
  rw [Real.log_pow]
  ring

lemma grid_log_divV (u:ParamV):
    Real.log (Nat.card (pGrid u (pR u)))/u.base.h=2 := by
  rw [grid_log_RV,div_eq_iff (param_h_pos u.base).ne']

section
variable [FlagTheory.{1}] {u:ParamV} {D:ActDataV u} {S:SquareFull D.script}
    {t:TapeFull S} [t.Register] {m:Meter (F t.Cut)} (hm:t.Calibrated m)
    {n:ℕ} {w:ℝ} (c:Canvas t n w)
    {ι:Type} [Fintype ι] {b:Blocks t.Cut ι}
    {r:ι → TapeBits → pGrid u (pR u)}

lemma mix_stats [Nonempty ι] (hb:m.Splits b) (hr:∀ i, Balanced (r i)):
    displ 0 (b.mix (fun i => m.f u.base (r i)))=gaussianReal 0 2 ∧
    size (b.mix (fun i => m.f u.base (r i))) ^ 2=2 := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  have hp := param_h_pos u.base
  have hrate: rate (F t.Cut)=1 := (rate_F' _).trans t.total_cut
  obtain ⟨B,hB,h⟩ := law_mix_dial hb hr j u.base hp
  have hv: varianceBits (ones B)=2*u.base.h := by
    have hc := grid_log_RV u
    rw [hB,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at hc
    exact (varianceBits_ones_ar _).trans hc
  have ha: 0 < (Real.sqrt u.base.h)⁻¹ := by positivity
  have hsq: (Real.sqrt u.base.h)⁻¹ ^ 2*varianceBits (ones B)=2 := by
    rw [hv,inv_pow,Real.sq_sqrt hp.le]
    field_simp
  constructor
  · rw [h,law_dil ha,m.dial_law,hrate,ENNReal.ofReal_one,one_smul,
      gaussianReal_map_const_mul,mul_zero]
    congr 1
    apply NNReal.eq
    have hnn: 0 ≤ varianceBits (ones B) := hv ▸ (by positivity)
    simpa [Real.coe_toNNReal _ hnn] using hsq
  · rw [← second_moment,h,second_moment,size_dil ha.le,mul_pow,size,← m.dial_zero,
      m.dial_dist_sq,sub_zero,hrate,one_mul,hsq]

namespace Canvas
variable [Fact t.Valid] {x:TapeBits → pGrid u u.D} (hx:OrbitV (bins_dvdV u) x)

def pixelV (m:Meter (F t.Cut)) (x:TapeBits → pGrid u u.D) (v:D.View):=
  m.f u.base (binV (bins_dvdV u) (D.lens v) x)

def imageV (m:Meter (F t.Cut)) (x:TapeBits → pGrid u u.D):=
  c.prism.blocks.mix (pixelV (D:=D) m x)

include hm hx

lemma law_image: displ 0 (c.imageV m x)=gaussianReal 0 2:=
  (mix_stats (u:=u) (c.prism_splits hm) (fun v => hx.bin_balanced (D.lens v))).1

lemma size_image: size (c.imageV m x) ^ 2=2:=
  (mix_stats (u:=u) (c.prism_splits hm) (fun v => hx.bin_balanced (D.lens v))).2

lemma law_imageV: displ 0 (c.imageV m x)=gaussianReal 0 2 := c.law_image hm hx
lemma size_imageV: size (c.imageV m x) ^ 2=2 := c.size_image hm hx

omit hx hm in
def photoV {M:Type} (m:Meter (F t.Cut)) (l:LayoutV u M) := c.imageV m (centerV D.arena l)

omit hx hm in
def focusV (m:Meter (F t.Cut)) (x:D.View → TapeBits → pGrid u u.D):=
  c.prism.blocks.mix fun v => m.f u.base (binV (seedGrid_dvdV u) (D.lens v) (x v))
end Canvas
end
end
end

section

section
open Real
open scoped NNReal
variable {v:ℝ≥0}

lemma gaussian_set_le (hv:1 ≤ v) (s:Set ℝ): gaussianReal 0 v s ≤ volume s := by
  have hv': (1:ℝ) ≤ v := by exact_mod_cast hv
  rw [gaussianReal_apply _ (zero_lt_one.trans_le hv).ne']
  refine le_trans (b := ∫⁻ _ in s, 1) (lintegral_mono fun x => ?_) (by simp)
  rw [gaussianPDF, ENNReal.ofReal_le_one, gaussianPDFReal]
  refine le_trans (mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr ?_)) ?_
  · exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  · refine inv_le_one_of_one_le₀ (one_le_sqrt.mpr ?_)
    exact one_le_mul_of_one_le_of_one_le (by linarith [two_le_pi]) hv'


lemma gaussian_tail_diff (hv:1 ≤ v) {a b:ℝ} (h:a ≤ b):
    (gaussianReal 0 v).real (Set.Ici a) - (gaussianReal 0 v).real (Set.Ici b) ≤ b - a := by
  rw [← measureReal_sdiff (Set.Ici_subset_Ici.mpr h) measurableSet_Ici, Set.Ici_sdiff_Ici]
  refine le_trans (b := volume.real (Set.Ico a b))
    (ENNReal.toReal_mono (by simp) (gaussian_set_le hv _)) ?_
  rw [volume_real_Ico]
  exact max_le le_rfl (sub_nonneg.mpr h)

variable {X:Type 1} [Flags X] [FlagTheory.{1}] {x y:X}

lemma gaussian_cut_lip (hv:1 ≤ v) (hx:displ 0 x=gaussianReal 0 v) {a b:ℝ} (h:a ≤ b):
    dist (cut x a) (cut x b) ≤ b - a := by
  rw [dist_comm, dist_rank_of_le (antitone_cut' x h), ← tail_displ', ← tail_displ', hx]
  exact gaussian_tail_diff hv h

lemma gaussian_cut_sq (hv:1 ≤ v) (hx:displ 0 x=gaussianReal 0 v)
    (hy:displ 0 y=gaussianReal 0 v) (t:ℝ):
    dist (cut x t) (cut y t)^2 ≤ 8*d1 x y := by
  let d := dist (cut x t) (cut y t)
  have hd: 0 ≤ d := dist_nonneg
  have hh: d/4*(d/2) ≤ d1 x y := by
    rw [← integral_dist_cut']
    refine le_trans (b := ∫ _ in Set.Icc t (t+d/4), d/2) ?_ ?_
    · simp [volume_real_Icc,show 0 ≤ d/4 by positivity]
    refine le_trans ?_ (setIntegral_le_integral (s := Set.Icc t (t+d/4))
      (integrable_dist_cut' x y) (.of_forall fun _ => dist_nonneg))
    apply setIntegral_mono_on (integrableOn_const (by simp))
      (integrable_dist_cut' x y).integrableOn measurableSet_Icc
    intro u hu
    have h := dist_triangle4 (cut x t) (cut x u) (cut y u) (cut y t)
    rw [dist_comm (cut y u)] at h
    linarith [gaussian_cut_lip hv hx hu.1, gaussian_cut_lip hv hy hu.1, hu.2]
  show d^2 ≤ 8*d1 x y
  linarith

lemma gaussian_cut_le (hv:1 ≤ v) (hx:displ 0 x=gaussianReal 0 v)
    (hy:displ 0 y=gaussianReal 0 v) (hr:rate X=1)
    {ε:ℝ} (hε:0 ≤ ε) (h:8*dist x y ≤ ε^2) (t:ℝ):
    dist (cut x t) (cut y t) ≤ ε := by
  apply le_of_sq_le_sq _ hε
  refine (gaussian_cut_sq hv hx hy t).trans ((mul_le_mul_of_nonneg_left ?_ (by norm_num)).trans h)
  simpa [hr] using d1_le x y

end

section
variable {a b ε s:ℝ}

private lemma int_le {f:ℝ → ℝ} (hi:Integrable f) (hab:a ≤ b)
    (hl:∀ t, t ≤ a → f t=0) (hr:∀ t, b < t → f t=0)
    (h:∀ t ∈ Set.Ioc a b, f t ≤ ε):
    (∫ t, f t) ≤ (b-a)*ε := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc a b)]
  · simpa [Real.volume_real_Ioc,hab] using
      setIntegral_mono_on hi.integrableOn (integrableOn_const (by simp)) measurableSet_Ioc h
  · intro t ht
    rcases le_or_gt t a with hl'|hl'
    · exact hl t hl'
    · exact hr t (lt_of_not_ge (fun k => ht ⟨hl',k⟩))

variable {X:Type 1} [Flags X] [FlagTheory.{1}] {x y:X}

lemma dist_of_cuts (hab:a ≤ b) (hx:InCap a b x) (hy:InCap a b y)
    (h:∀ t ∈ Set.Ioc a b, dist (cut x t) (cut y t) ≤ ε):
    dist x y ≤ √((b-a)*((b-a)*ε)) := by
  apply Real.le_sqrt_of_sq_le
  refine (dist_sq_cap hx hy).trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hab))
  rw [← integral_dist_cut']
  refine int_le (integrable_dist_cut' x y) hab ?_ ?_ h
  · intro t ht; rw [InCap.cut_top' hx ht, InCap.cut_top' hy ht, dist_self]
  · intro t ht; rw [InCap.cut_bot' hx ht, InCap.cut_bot' hy ht, dist_self]

lemma dist_sq_of_leakage (hab:a ≤ b) (hx:InCap a b x) (hy:InCap a b y)
    (he:len x=len y) (hs:0 ≤ s)
    (h:∀ t, gap (cut x t) (cut y (t-s)) ≤ ε):
    dist x y ^ 2 ≤ (b-a)*(2*((b-a)*ε+rate X*s)) := by
  refine (dist_sq_cap hx hy).trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hab))
  rw [d1_eq, show gap y x=gap x y by rw [← sub_eq_zero,gap_sub_rev,he,sub_self], ← two_mul]
  refine mul_le_mul_of_nonneg_left ((gap_triangle x (shift y s) y).trans ?_) zero_le_two
  rw [gap_of_ge (le_shift _ hs), len_shift, add_sub_cancel_left]
  suffices gap x (shift y s) ≤ (b-a)*ε by gcongr
  rw [← integral_gap_cut']
  refine int_le (integrable_gap_cut' ..) hab (fun t ht => gap_of_le ?_)
    (fun t ht => gap_of_le ?_) (fun t _ => by rw [cut_shift]; exact h t)
  · rw [cut_shift, InCap.cut_top' hy ((sub_le_self t hs).trans ht)]
    exact le_top
  · rw [InCap.cut_bot' hx ht]; exact bot_le

lemma dist_of_leakage (hab:a ≤ b) (hx:InCap a b x) (hy:InCap a b y)
    (hr:rate X=1) (he:len x=len y) (hs:0 ≤ s)
    (h:∀ t, gap (cut x t) (cut y (t-s)) ≤ ε):
    dist x y ≤ √((b-a)*(2*((b-a)*ε+s))) := by
  apply Real.le_sqrt_of_sq_le
  simpa [hr] using dist_sq_of_leakage hab hx hy he hs h


lemma tail (ha:0 < a) (hx:displ 0 x=gaussianReal 0 2):
    dist x (clip x (-a) a) ≤ √(16000000/a^6) := by
  apply Real.le_sqrt_of_sq_le
  have h := gaussian_clip_weighted_exact (x:=x) (v:=2) (c:=1)
    (by simpa using hx) zero_le_one ha
  norm_num at h
  exact h

lemma dist_gaussian (ha:0 < a) (hx:displ 0 x=gaussianReal 0 2)
    (hy:displ 0 y=gaussianReal 0 2) (h:∀ t, gap (cut x t) (cut y t) ≤ ε):
    dist x y ≤ √(16000000/a^6) + √((a - -a)*((a - -a)*(2*ε))) + √(16000000/a^6) := by
  have hl: -a ≤ a := by linarith
  refine (dist_triangle4 ..).trans (add_le_add (add_le_add (tail ha hx)
    (dist_of_cuts hl (inCap_clip x hl) (inCap_clip y hl) ?_)) ?_)
  · intro t ht
    simp only [CutTheory.cut_clip, ite_eq_right ht.1.not_ge, ite_eq_left ht.2, dist_eq_d1,d1_eq]
    have g := gap_sub_rev (cut x t) (cut y t)
    rw [← tail_displ', ← tail_displ', hx,hy] at g
    linarith only [g,h t]
  · rw [dist_comm]; exact tail ha hy

end

end
end ShaAvActivationPrimer.Arch

namespace ShaAvImpossibleV1.Meter.Splits
variable [FlagTheory.{1}] {L:Type 1} [RankLat L] {ι:Type} [Fintype ι]
    {m:Meter (F L)} {b:Blocks L ι} (hb:m.Splits b)

include hb

lemma fits_f {α:Type*} (u:Param) (r:TapeBits → α): b.Fits (m.f u r) := by
  intro z
  rw [Meter.f,cut_dil (inv_pos.mpr (Real.sqrt_pos.mpr (param_h_pos u)))]
  exact hb.fits_eval (reading r) _

lemma act_mix (g:Gate) (x:ι → F L):
    m.act g (b.mix x)=b.mix (fun i => m.act g (x i)) := by
  apply cut_ext'
  intro z
  simp_rw [Meter.act,gateAct_cut',Blocks.cut_mix,Blocks.glue,
    OrderIso.map_iSup,OrderIso.map_inf,hb.fixed,gateAct_cut']

lemma dist_mix_act (g:ι → Gate) {x y:F L} (hx:b.Fits x) (hy:b.Fits y):
    dist (b.mix (fun i => m.act (g i) x)) (b.mix (fun i => m.act (g i) y))=dist x y := by
  have l (a:ι → L): len (b.glue fun i => m.action (g i) (a i))=len (b.glue a) := by
    rw [Blocks.len_glue,Blocks.len_glue]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e := (m.action (g i)).len_eq (b.block i ⊓ a i)
    rw [OrderIso.map_inf,hb.fixed] at e
    exact e
  have hc (u v:F L) (hu:b.Fits u) (hv:b.Fits v) (s:ℝ):
      call (b.mix fun i => m.act (g i) u) (b.mix fun i => m.act (g i) v) s=call u v s := by
    rw [call,call,← integral_gap_cut',← integral_gap_cut']
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [cut_shift,Blocks.cut_mix,Meter.act,gateAct_cut',gap,Blocks.glue_inf,
      ← OrderIso.map_inf,l]
    rw [hv z,(hv z).inf (hu (z-s))]
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [← area_bt', ← area_bt',area,area]
  simp_rw [hc x y hx hy,hc y x hy hx]

lemma size_mix_act (g:ι → Gate) {x:F L} (hx:b.Fits x):
    size (b.mix fun i => m.act (g i) x) ^ 2=size x ^ 2 := by
  rw [← Arch.second_moment,Arch.law_mix_gate hb g hx,Arch.second_moment]

lemma pair_mix_act (g:ι → Gate) {x y:F L} (hx:b.Fits x) (hy:b.Fits y):
    AR.pair (b.mix fun i => m.act (g i) x) (b.mix fun i => m.act (g i) y)=AR.pair x y := by
  rw [AR.pair,AR.pair,hb.size_mix_act g hx,hb.size_mix_act g hy,hb.dist_mix_act g hx hy]

lemma cadd_mix_act (g:ι → Gate) {x y:F L}
    (hx:b.Fits x) (hy:b.Fits y) (hz:b.Fits (cadd x y)):
    cadd (b.mix fun i => m.act (g i) x) (b.mix fun i => m.act (g i) y) =
      b.mix fun i => m.act (g i) (cadd x y) := by
  symm
  apply eq_cadd
  rw [hb.size_mix_act g hz,hb.size_mix_act g hx,hb.size_mix_act g hy,
    hb.pair_mix_act g hx hy,hb.pair_mix_act g hx hz,hb.pair_mix_act g hy hz,
    size_sq_cadd,AR.pair_comm x (cadd x y),AR.pair_comm y (cadd x y),
    pair_cadd_left,pair_cadd_right]
  exact le_of_eq (by ring)
end ShaAvImpossibleV1.Meter.Splits

namespace ShaAvActivationPrimer.Arch.Canvas
open Stage Stage.Obj
variable [FlagTheory.{1}] {u:ParamV} {D:ActDataV u} {S:SquareFull D.script}
    {t:TapeFull S} [t.Register] [Fact t.Valid] {m:Meter (F t.Cut)} (hm:t.Calibrated m)
    {n:ℕ} {w:ℝ} (c:Canvas t n w)
    {x:TapeBits → pGrid u u.D} (hx:OrbitV (bins_dvdV u) x)

lemma orbit_centerV {M:Type} (l:LayoutV u M):
    OrbitV (bins_dvdV u) (centerV D.arena l):=
  (center_orbitV ..).mono (bins_dvdV u)

lemma stable_imageV {a:Hom t.Reg t.Reg} (h:∀ v, Commute a (c.prism.e v)) {r}
    (s:∀ v, a.Stable (cut (pixelV (D:=D) m x v) r)):
    a.Stable (cut (c.imageV m x) r) := by
  rw [imageV,Blocks.cut_mix]
  exact Hom.Stable.iSup fun v => (HomGap.Stable.range (h v)).inf (s v)

include hm hx

lemma act_imageV (g:Gate):
    m.act g (c.imageV m x)=c.imageV m (fun w => x (g⁻¹ w)) := by
  rw [imageV,imageV,(c.prism_splitsV hm).act_mix]
  exact congrArg _ (funext fun v => m.act_f_eq u.base (hx.bin_balanced (D.lens v)) g)

lemma gate_imageV {I} (d:DependsOn x I) {g:Gate} (hg:Based g Iᶜ) (r):
    t.Stable (Op.gate g) (cut (c.imageV m x) r) := by
  apply hm.stable_gate_of_act
  rw [c.act_imageV hm hx]
  have e: (fun w => x (g⁻¹ w))=x := by
    funext w
    apply d
    intro i hi
    have h := hg.out (g⁻¹ w) (show i ∉ Iᶜ from fun he => he hi)
    rw [← Gate.mul_apply,mul_inv_cancel] at h
    exact h.symm
  rw [e]
end ShaAvActivationPrimer.Arch.Canvas

namespace ShaAvActivationPrimer.Arch

lemma variance_gapV (u:ParamV):
    2*(u.dim:ℝ)*(Real.log (seedGridV u) - Real.log (pR u))/u.h ≤
      seedErrV u ^ 2 := by
  have hp := L_pos u
  have hr: 0 < (pR u:ℝ) := Nat.cast_pos.mpr (pR_pos _)
  have ht := param_h_pos u.base
  have he: Real.exp 1e100 ≤ u.L := param_exp_le_L u.base
  have hL: (1e100:ℝ) ≤ u.L := by linarith [Real.add_one_le_exp (1e100:ℝ)]
  have h1: 1 ≤ u.L := one_le_L u
  have hdim: (u.dim:ℝ) ≤ u.L ^ (1/12:ℝ) := by
    have hd: u.dim ≤ u.Y := by
      refine le_trans ?_ u.steps_bound
      have hpos: 0 < 100*(1+u.dim)*Param.B := by unfold Param.B; positivity
      exact le_trans (by omega:u.dim ≤ 2*u.dim) (Nat.le_mul_of_pos_left _ hpos)
    have hL': (u.base.t:ℝ) ≤ u.L := by
      change _ ≤ u.base.h*100
      rw [param_h_eq]
      nlinarith [Real.log_two_gt_d9,param_t_pos u.base]
    exact (Nat.cast_le.mpr hd).trans (u.y_small.trans
      ((Real.rpow_le_rpow (Nat.cast_nonneg _) hL' (by norm_num)).trans
        (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num))))
  have hlog: Real.log (seedGridV u) - Real.log (pR u) ≤
      60001*u.L ^ (1/12:ℝ) := by
    have h := Real.log_le_log (Nat.cast_pos.mpr (NeZero.pos (seedGridV u)))
      (seedGrid_boundsV u).2
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul hr.ne' (by positivity),
      Real.log_pow] at h
    have ht' := Real.log_le_rpow_div hp.le (by norm_num:(0:ℝ) < 1/12)
    have ha: 1 ≤ u.L ^ (1/12:ℝ) := Real.one_le_rpow h1 (by norm_num)
    norm_num at h
    linarith [Real.log_two_lt_d9]
  have hbig: (2*60001*100: ℝ) ≤ u.L ^ (1/6:ℝ) := by
    have h := Real.rpow_le_rpow (Real.exp_pos _).le he (by norm_num:(0:ℝ) ≤ 1/6)
    rw [← Real.exp_mul] at h
    linarith [Real.add_one_le_exp (1e100*(1/6:ℝ))]
  rw [seedErrV,div_pow,one_pow,div_le_div_iff₀ ht (by positivity)]
  have heq: u.L=u.h*100 := rfl
  calc
    _ ≤ (2*u.L ^ (1/12:ℝ)*(60001*u.L ^ (1/12:ℝ)))*(u.L ^ (1/3:ℝ))^2:=
      mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hlog (by positivity)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdim (by norm_num))
          (by positivity))) (sq_nonneg _)
    _=(2*60001*100)*u.L ^ (5/6:ℝ)/100 := by
      rw [← Real.rpow_mul_natCast hp.le,
        show (5/6:ℝ)=1/12+1/12+1/3*(2:ℕ) by norm_num,
        Real.rpow_add hp,Real.rpow_add hp]
      ring
    _ ≤ u.L ^ (1/6:ℝ)*u.L ^ (5/6:ℝ)/100 := by gcongr
    _=1*u.h := by
      rw [← Real.rpow_add hp,show (1/6:ℝ)+5/6=1 by norm_num,Real.rpow_one]
      linarith
end ShaAvActivationPrimer.Arch

namespace ShaAvImpossibleV1.Meter.Splits
variable [FlagTheory.{1}] {L:Type 1} [RankLat L] {ι:Type} [Fintype ι] [Nonempty ι]
    {m:Meter (F L)} {b:Blocks L ι} (hb:m.Splits b)
    {α β:Type*} {r:ι → TapeBits → α} {s:ι → TapeBits → β}

include hb

lemma dist_mix_f_sq (u:Param) (hr:∀ i, Balanced (r i)) (hs:∀ i, Balanced (s i))
    (h:∀ i x y, r i x=r i y → s i x=s i y):
    dist (b.mix (fun i => m.f u (r i))) (b.mix (fun i => m.f u (s i))) ^ 2 =
      rate (F L)*((Real.log (Nat.card α) - Real.log (Nat.card β))/u.h) := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  choose e he using fun i => eq_of_finer (hr i) (hs i) (h i)
  choose g hg using fun i => balanced_exists_gate (balanced_equiv (hr i) (e i))
    (balanced_equiv (hr j) (e j))
  have er (i): m.f u (r i)=m.act (g i) (m.f u (r j)) := by
    refine (m.act_f u (g i) (hr j) (hr i) (fun x y => ?_)).symm
    rw [← (e i).injective.eq_iff (a := r i _), hg,hg,(e j).injective.eq_iff]
  have es (i): m.f u (s i)=m.act (g i) (m.f u (s j)) := by
    refine (m.act_f u (g i) (hs j) (hs i) (fun x y => ?_)).symm
    rw [← he i,← he i,hg,hg,he,he]
  rw [funext er,funext es,hb.dist_mix_act g (hb.fits_f u (r j)) (hb.fits_f u (s j))]
  exact m.dist_f_sq u (hr j) (hs j) (h j)

lemma joint_mix (u:Param) (z:TapeBits → β) (h:∀ i, Balanced (fun w => (r i w,z w))):
    cadd (b.mix fun i => m.f u (r i)) (m.f u z) =
      b.mix fun i => m.f u (fun w => (r i w,z w)) := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  choose g hg using fun i => balanced_exists_gate (h i) (h j)
  have er (i): m.f u (r i)=m.act (g i) (m.f u (r j)) := by
    have e (w): r i (g i w)=r j w := congrArg Prod.fst (hg i w)
    exact (m.act_f u (g i) (balanced_fst (h j)) (balanced_fst (h i))
      (fun _ _ => by rw [e,e])).symm
  have es (i): m.act (g i) (m.f u z)=m.f u z := by
    have e (w): z (g i w)=z w := congrArg Prod.snd (hg i w)
    exact m.act_f u (g i) (balanced_snd (h j)) (balanced_snd (h i))
      (fun _ _ => by rw [e,e])
  have eq: b.mix (fun i => m.act (g i) (m.f u z))=m.f u z := by
    simp_rw [es]
    exact (hb.fits_f u z).mix_const
  have hz: b.Fits (cadd (m.f u (r j)) (m.f u z)) := by
    rw [← m.f_prod u (h j)]
    exact hb.fits_f u _
  rw [funext er]
  refine (congrArg (cadd _) eq.symm).trans ?_
  rw [hb.cadd_mix_act g (hb.fits_f u (r j)) (hb.fits_f u z) hz,← m.f_prod u (h j)]
  exact congrArg b.mix (funext fun i => m.act_f u (g i) (h j) (h i)
    (fun x y => by rw [hg,hg]))
end ShaAvImpossibleV1.Meter.Splits

namespace ShaAvActivationPrimer.Arch.Canvas
variable [FlagTheory.{1}] {u:ParamV} {D:ActDataV u} {S:SquareFull D.script}
    {t:TapeFull S} [t.Register] [Fact t.Valid] {m:Meter (F t.Cut)} (hm:t.Calibrated m)
    {n:ℕ} {w:ℝ} (c:Canvas t n w)

section
variable {x:TapeBits → pGrid u u.D} (hx:OrbitV (bins_dvdV u) x)
include hx

lemma ch_pixelV {I} (h:DependsOn x I) (v:D.View):
    m.Ch I (pixelV (D:=D) m x v):=
  m.ch_f u.base (hx.bin_balanced _) (fun _ _ e => congrArg
    (snapV (bins_dvdV u) ∘ projectV (D.lens v)) (h e))

include hm

lemma cheap_pixelV (v:D.View) (r): t.Cheap (cut (pixelV (D:=D) m x v) r):=
  hm.cheap_ch (ch_pixelV hx (dependsOn_univ x) v) r

lemma inv_pixelV (v:D.View) (r): t.Sp (cut (pixelV (D:=D) m x v) r):=
  hm.inv_ch (ch_pixelV hx (dependsOn_univ x) v) r

lemma pure_imageV {f:D.script.R} (hf:f.Good D.n) (hp:f.Pure) (hz:f.cost D.n ≤ 0) (r):
    t.Stable f (cut (c.imageV m x) r):=
  c.stable_imageV (c.act_commute_prism hf hp hz) (fun v => inv_pixelV hm hx v r hf hp)

lemma back_imageV (p r): (c.back p).Stable (cut (c.imageV m x) r):=
  c.stable_imageV (c.back_commute_prism p) (fun v => c.stable_back (cheap_pixelV hm hx v r) p)

end

include hm
lemma dist_focusV {x:D.View → TapeBits → pGrid u u.D}
    (hx:∀ v, OrbitV (seedGrid_dvdV u) (x v)):
    dist (c.prism.blocks.mix (fun v => pixelV (D:=D) m (x v) v)) (c.focusV m x) ≤ seedErrV u := by
  apply le_of_sq_le_sq _ (by have := L_pos u; unfold seedErrV; positivity)
  rw [dist_comm,focusV]
  simp only [pixelV]
  have h := (c.prism_splitsV hm).dist_mix_f_sq u.base (fun v => (hx v).bin_balanced (D.lens v))
    (fun v => ((hx v).mono (dvd_seedGridV u)).bin_balanced (D.lens v))
    (fun v => bin_finerV (dvd_seedGridV u) _ _ (x v))
  have hrate: rate (F t.Cut)=1 := (rate_F' _).trans t.total_cut
  rw [hrate,one_mul,grid_logV (u:=u),grid_logV (u:=u),← mul_sub] at h
  exact h.trans_le (variance_gapV u)

lemma dist_image_focusV {x:TapeBits → pGrid u u.D} (hx:OrbitV (seedGrid_dvdV u) x):
    dist (c.imageV m x) (c.focusV m (fun _ => x)) ≤ seedErrV u:=
  c.dist_focusV hm (fun _ => hx)

variable {M:Type} (l:LayoutV u M) {α:Type}

omit hm in
def twitchV (D:ActDataV u) (l:LayoutV u M) (f:M → pΓ u) (v:D.View):=
  shiftCenterV D.arena l (roundedV D.arena (seedGrid_dvdV u) (D.lens v) ∘ f)

lemma cadd_twitchV (q:M → α) (hq:Balanced (q ∘ l.mark)) (a:α → pΓ u):
    cadd (c.focusV m (fun _ => centerV D.arena l)) (m.f u.base (q ∘ l.mark)) =
      cadd (c.focusV m (twitchV D l (a ∘ q))) (m.f u.base (q ∘ l.mark)) := by
  have spl := c.prism_splitsV hm
  let h := seedGrid_dvdV u
  let shift (v:D.View) := roundedV D.arena h (D.lens v) ∘ (a ∘ q)
  have hx (v:D.View) := balanced_bin_jointV D.arena l h (D.lens v) hq
  have hy (v:D.View) := balanced_shift_jointV D.arena l h (D.lens v) hq (shift v)
  refine (spl.joint_mix u.base (q ∘ l.mark) hx).trans (Eq.trans ?_
    (spl.joint_mix u.base (q ∘ l.mark) hy).symm)
  exact congrArg c.prism.blocks.mix (funext fun v => m.f_congr u.base (hx v) (hy v)
    (rounded_joint_iffV D.arena l h _ q a))
end ShaAvActivationPrimer.Arch.Canvas

namespace ShaAvActivationPrimer.Rare

private lemma prob_zero {p:TapeBits → Prop} (lp:Local p)
    (h:prob p=0) (w:TapeBits): ¬ p w := by
  obtain ⟨B,d⟩ := lp
  obtain ⟨u,rfl⟩ := (Reg.raw B).factor d
  rw [(Reg.raw B).balanced.prob_eq_frac u,frac] at h
  intro he
  have: Nonempty {x // u x} := ⟨_,he⟩
  exact (div_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos)).ne' h

variable [FlagTheory.{1}] {L:Type 1} [RankLat L] {m:Meter (F L)} {ρ:ℝ}
    {ι:Type} [Fintype ι] [Nonempty ι] {α β:Type*} {b:Blocks L ι}

private lemma target (ht:m.Tensor) (h:0 < ρ) (h':ρ ≤ 1/4):
    ∃ x y: TapeBits → Bool, Balanced x ∧ Balanced y ∧
      ρ ≤ prob (fun w => x w ≠ y w) ∧ prob (fun w => x w ≠ y w) ≤ 1/2 ∧
      dist (m.read x) (m.read y) ≤ 8 * √(rate (F L)) * √√ρ := by
  have a: 1 ≤ 1/(2 * √ρ) := by
    rw [le_div_iff₀ (by positivity)]
    have: √ρ ≤ 1/2 := (Real.sqrt_le_left (by norm_num)).mpr (by linarith)
    linarith
  obtain ⟨k,hk,k'⟩ := exists_nat_pow_near a (show (1:ℝ) < 2 by norm_num)
  rw [le_div_iff₀ (by positivity), ← mul_assoc, ← pow_succ] at hk
  rw [div_lt_iff₀ (by positivity), pow_succ] at k'
  obtain ⟨x,y,hx,hy,p,d⟩ := square_pair ht (k+1) (n := 2^k) (by positivity)
    (by rw [pow_succ'])
  refine ⟨x,y,hx,hy,?_,?_,?_⟩
  · rw [p, ← one_div, le_div_iff₀ (by positivity), mul_comm, ← Real.sq_sqrt h.le,
      ← mul_pow]
    exact (pow_le_pow_left₀ (by positivity) hk 2).trans (by norm_num)
  · rw [p, ← one_div]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have hh: (2:ℝ) ≤ 2^(k+1) := le_self_pow₀ (by norm_num) (by simp)
    nlinarith
  · rw [Nat.cast_pow, Nat.cast_ofNat] at d
    apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^k by positivity)
    refine d.trans ?_
    rw [mul_pow (8*_: ℝ), Real.sq_sqrt (Real.sqrt_nonneg _)]
    convert mul_le_mul_of_nonneg_left k'.le (sq_nonneg (4 * √(rate (F L)))) using 1 <;> ring


variable (hb:m.Splits b)
include hb

private lemma fits_read (r:TapeBits → α): b.Fits (m.read r) := hb.fits_eval _

private lemma mix_read_prod {r:ι → TapeBits → α} {s:ι → TapeBits → β}
    (h:∀ i, Balanced (fun w => (r i w,s i w))):
    b.mix (fun i => m.read (fun w => (r i w,s i w))) =
      cadd (b.mix fun i => m.read (r i)) (b.mix fun i => m.read (s i)) := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  choose g hg using fun i => balanced_exists_gate (h i) (h j)
  have er (i): m.read (r i)=m.act (g i) (m.read (r j)) := by
    have e (w): r i (g i w)=r j w := congrArg Prod.fst (hg i w)
    exact (m.act_read (g i) (balanced_fst (h j)) (balanced_fst (h i))
      (fun _ _ => by rw [e,e])).symm
  have es (i): m.read (s i)=m.act (g i) (m.read (s j)) := by
    have e (w): s i (g i w)=s j w := congrArg Prod.snd (hg i w)
    exact (m.act_read (g i) (balanced_snd (h j)) (balanced_snd (h i))
      (fun _ _ => by rw [e,e])).symm
  have hz: b.Fits (cadd (m.read (r j)) (m.read (s j))) := by
    rw [← m.read_prod (h j)]
    exact fits_read hb _
  rw [funext er,funext es,hb.cadd_mix_act g (fits_read hb _) (fits_read hb _) hz,
    ← m.read_prod (h j)]
  exact congrArg b.mix (funext fun i => (m.act_read (g i) (h j) (h i)
    (fun x y => by rw [hg,hg])).symm)

private lemma mixer_bit (ht:m.Tensor)
    {r s:ι → TapeBits → Bool} (hr:∀ i, Balanced (r i)) (hs:∀ i, Balanced (s i))
    (h:∀ i, prob (fun w => r i w ≠ s i w) ≤ ρ):
    dist (b.mix (fun i => m.read (r i))) (b.mix (fun i => m.read (s i))) ≤
      16 * √(rate (F L)) * √√ρ := by
  rcases le_or_gt ρ 0 with h0 | h0
  · have e: r=s := by
      ext i w
      exact (not_not.mp ((prob_zero
        (((hr i).isLocal.prod (hs i).isLocal).map (fun z => z.1 ≠ z.2)))
        (((h i).trans h0).antisymm (prob_nonneg _)) w))
    rw [e, dist_self]
    positivity
  rw [show (16:ℝ)=8+8 by norm_num, add_mul, add_mul]
  rcases le_or_gt ρ (1/4) with h1 | h1
  · obtain ⟨x,y,hx,hy,p,p',d⟩ := target ht h0 h1
    choose t bt et et' using fun i => (hr i).exists_middle_bit (hs i)
      ((hx.isLocal.prod hy.isLocal).map (fun z => z.1 ≠ z.2)) p'
      ((h i).trans (by linarith))
    have step (r:ι → TapeBits → Bool) (hr:∀ i, Balanced (r i))
        (e:∀ i, prob (fun w => r i w ≠ t i w)=prob (fun w => x w ≠ y w)):
        dist (b.mix (fun i => m.read (r i))) (b.mix (fun i => m.read (t i))) ≤
          8 * √(rate (F L)) * √√ρ := by
      choose g eg eg' using fun i => (hr i).exists_gate_bit (bt i) hx hy (e i)
      rw [← hb.dist_mix_act g (fits_read hb x) (fits_read hb y)] at d
      simp_rw [fun i => m.act_read (g i) hx (hr i) (by simp [eg]),
        fun i => m.act_read (g i) hy (bt i) (by simp [eg'])] at d
      exact d
    exact (dist_triangle_right ..).trans (add_le_add (step _ hr et) (step _ hs et'))
  · have step (r:ι → TapeBits → Bool) (hr:∀ i, Balanced (r i)):
        dist (b.mix (fun i => m.read (r i))) (b.mix (fun _ => 0)) ≤
          8 * √(rate (F L)) * √√ρ := by
      obtain ⟨j⟩ := ‹Nonempty ι›
      choose g eg using fun i => (hr i).exists_gate (hr j)
      have z: b.Fits 0 := by
        have hz: m.eval ⟨1,0⟩=0 := (gateAct_one' ..).trans m.dial_zero
        rw [← hz]
        exact hb.fits_eval _
      have d := hb.dist_mix_act g (fits_read hb (r j)) z
      simp_rw [fun i => m.act_read (g i) (hr j) (hr i) (by simp [eg]),
        Meter.act, gateAct_zero'] at d
      rw [d]
      refine le_trans (b := √(rate (F L))) ?_ ?_
      · apply Real.le_sqrt_of_sq_le
        rw [← size, m.size_read_sq (hr j), Nat.card_eq_fintype_card,
          Fintype.card_bool, Nat.cast_ofNat]
        exact mul_le_of_le_one_right rate_nonneg
          ((Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num))
      · have hh: 1/8 ≤ √√ρ:=
          Real.le_sqrt_of_sq_le (Real.le_sqrt_of_sq_le (by linarith))
        rw [mul_right_comm]
        exact le_mul_of_one_le_left (by positivity) (by linarith)
    exact (dist_triangle_right ..).trans (add_le_add (step _ hr) (step _ hs))

private lemma mixer_bits (ht:m.Tensor) (n:ℕ)
    {r s:ι → TapeBits → Fin n → Bool} (hr:∀ i, Balanced (r i)) (hs:∀ i, Balanced (s i))
    (h:∀ i, prob (fun w => r i w ≠ s i w) ≤ ρ):
    dist (b.mix (fun i => m.read (r i))) (b.mix (fun i => m.read (s i))) ≤
      n*(16 * √(rate (F L)) * √√ρ) := by
  induction n with
  | zero => simp [m.read_subsingleton]
  | succ n ih =>
      let e := (Fin.consEquiv (fun _:Fin (n+1) => Bool)).symm
      have eq (r:ι → TapeBits → Fin (n+1) → Bool) (hr:∀ i, Balanced (r i)):
          b.mix (fun i => m.read (r i)) =
            cadd (b.mix (fun i => m.read (fun w => (e (r i w)).1)))
                 (b.mix (fun i => m.read (fun w => (e (r i w)).2))) := by
        refine Eq.trans (congrArg b.mix (funext fun i => (m.read_equiv (hr i) e).symm)) ?_
        exact mix_read_prod hb (r:=fun i w => (e (r i w)).1)
          (s:=fun i w => (e (r i w)).2) fun i => (hr i).equiv e
      rw [eq _ hr, eq _ hs, Nat.cast_succ, add_mul, one_mul, add_comm (↑n*_: ℝ)]
      refine (dist_cadd_le ..).trans (add_le_add
        (mixer_bit hb ht (fun i => ((hr i).equiv e).fst) (fun i => ((hs i).equiv e).fst) ?_)
        (ih (fun i => ((hr i).equiv e).snd) (fun i => ((hs i).equiv e).snd) ?_))
      all_goals
        intro i
        refine le_trans (prob_mono ?_) (h i)
        intro w ne eq
        exact ne (by rw [eq])

lemma dist_mix_read_le (ht:m.Tensor)
    {r s:ι → TapeBits → α} (hr:∀ i, Balanced (r i)) (hs:∀ i, Balanced (s i))
    (h:∀ i, prob (fun w => r i w ≠ s i w) ≤ ρ):
    dist (b.mix (fun i => m.read (r i))) (b.mix (fun i => m.read (s i))) ≤
      100 * √(rate (F L))*Real.log (Nat.card α) * √√ρ := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨n,hn⟩ := balanced_card_pow (hr i)
  have := (hr i).finite
  obtain ⟨e⟩: Nonempty (α ≃ (Fin n → Bool)):=
    Finite.card_eq.mp (by simp [hn])
  simp_rw [← fun i => m.read_equiv (hr i) e, ← fun i => m.read_equiv (hs i) e]
  refine (mixer_bits hb ht n (fun i => (hr i).equiv e) (fun i => (hs i).equiv e)
    (by simpa)).trans ?_
  rw [hn, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have le: 16 ≤ 100*Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)]
  convert mul_le_mul_of_nonneg_right le
    (show 0 ≤ n * √(rate (F L)) * √√ρ by positivity) using 1 <;> ring
end ShaAvActivationPrimer.Rare

namespace ShaAvActivationPrimer.Arch

lemma dil_mix {L:Type 1} [RankLat L] [FlagTheory.{1}] {ι:Type} [Fintype ι]
    (b:Blocks L ι) (x:ι → F L) {a:ℝ} (ha:0 < a):
    dil a (b.mix x)=b.mix (fun i => dil a (x i)) := by
  apply cut_ext'
  intro r
  simp only [cut_dil ha, Blocks.cut_mix]

def grainV (u:ParamV) (ρ:ℝ) := (√u.h)⁻¹*(100*(2*u.h) * √√ρ)

lemma dist_mixV [FlagTheory.{1}] {u:ParamV} {D:ActDataV u} {S:SquareFull D.script}
    {t:TapeFull S} [t.Register] {m:Meter (F t.Cut)} (hm:t.Calibrated m)
    {ι:Type} [Fintype ι] [Nonempty ι] {b:Blocks t.Cut ι} (hb:m.Splits b)
    {r s:ι → TapeBits → pGrid u (pR u)}
    (hr:∀ i, Balanced (r i)) (hs:∀ i, Balanced (s i))
    {ρ:ℝ} (h:∀ i, prob (fun w => r i w ≠ s i w) ≤ ρ):
    dist (b.mix (fun i => m.f u.base (r i))) (b.mix (fun i => m.f u.base (s i))) ≤ grainV u ρ := by
  have ha := inv_pos.mpr (Real.sqrt_pos.mpr (param_h_pos u.base))
  simp only [Meter.f, ← dil_mix b _ ha,dist_dil ha.le]
  have hrate: rate (F t.Cut)=1 := (rate_F' _).trans t.total_cut
  have e := Rare.dist_mix_read_le hb hm.tensor hr hs h
  rw [hrate,grid_log_RV,Real.sqrt_one,mul_one] at e
  exact mul_le_mul_of_nonneg_left e ha.le

lemma dim_le_LV (u:ParamV): (u.dim: ℝ) ≤ u.L := by
  have hd: u.dim ≤ u.Y := by
    refine le_trans ?_ u.steps_bound
    have hpos: 0 < 100*(1+u.dim)*Param.B := by unfold Param.B; positivity
    exact le_trans (by omega:u.dim ≤ 2*u.dim) (Nat.le_mul_of_pos_left _ hpos)
  have hL': (u.base.t:ℝ) ≤ u.L := by
    change _ ≤ u.base.h*100
    rw [param_h_eq]
    nlinarith [Real.log_two_gt_d9,param_t_pos u.base]
  exact (Nat.cast_le.mpr hd).trans (u.y_small.trans
    ((Real.rpow_le_rpow (Nat.cast_nonneg _) hL' (by norm_num)).trans
      (Real.rpow_le_self_of_one_le (one_le_L u) (by norm_num))))

lemma large_LV (u:ParamV): (1e100:ℝ) ≤ u.L := by
  have he: Real.exp 1e100 ≤ u.L := param_exp_le_L u.base
  linarith [Real.add_one_le_exp (1e100:ℝ)]

lemma twitch_probV (u:ParamV):
    18*(u.dim:ℝ)*pR u*(1/(seedGridV u:ℝ)+3/u.D) ≤ 1/u.L ^ 12 := by
  have hp := L_pos u
  have h1 := one_le_L u
  have hd: (seedGridV u:ℝ) ≤ u.D := Nat.cast_le.mpr
    (Nat.le_of_dvd (NeZero.pos u.D) (seedGrid_dvdV u))
  have hn: 0 < (seedGridV u:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hr: 72*(u.dim:ℝ)*u.L ^ 12 ≤ u.L ^ 5000 := by
    calc
      _ ≤ u.L*u.L*u.L ^ 12 := by
        have := dim_le_LV u
        have: 72 ≤ u.L := by linarith [large_LV u]
        gcongr
      _=u.L ^ 14 := by ring
      _ ≤ _ := pow_le_pow_right₀ h1 (by norm_num)
  calc
    _ ≤ 18*(u.dim:ℝ)*pR u*(1/(seedGridV u:ℝ)+3/(seedGridV u:ℝ)) := by gcongr
    _=(72*u.dim*pR u)/(seedGridV u:ℝ) := by ring
    _ ≤ _ := by
      rw [div_le_div_iff₀ hn (by positivity), one_mul]
      refine le_trans ?_ (seedGrid_boundsV u).1
      convert mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α:=ℝ) (pR u)) using 1 <;> ring

lemma twitch_grainV (u:ParamV):
    grainV u (18*(u.dim:ℝ)*pR u*(1/(seedGridV u:ℝ)+3/u.D)) ≤ seedErrV u := by
  have hp := L_pos u
  have h1 := one_le_L u
  have he: u.L=u.h*100 := rfl
  have hh: 1 ≤ u.h := by linarith [large_LV u]
  have ha: (√u.h)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hh)
  have hb: 100*(2*u.h) ≤ u.L ^ 2 := by
    have h: 2 ≤ u.L := by linarith [large_LV u]
    nlinarith
  have ht: √√(18*(u.dim:ℝ)*pR u*(1/(seedGridV u:ℝ)+3/u.D)) ≤ 1/u.L ^ 3 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩⟩
    simpa only [div_pow, one_pow, ← pow_mul] using twitch_probV u
  calc
    _ ≤ 1*(u.L ^ 2*(1/u.L ^ 3)) := by unfold grainV; gcongr
    _=1/u.L := by field_simp
    _ ≤ _ := one_div_le_one_div_of_le (by positivity:0 < u.L ^ (1/3:ℝ))
      (Real.rpow_le_self_of_one_le h1 (by norm_num))

lemma absorb_budgetV (u:ParamV): 11*seedErrV u ≤ fogV u := by
  have hp := L_pos u
  have he: Real.exp 1e100 ≤ u.L := param_exp_le_L u.base
  have h: 11 ≤ u.L ^ ((1/3:ℝ)-1/10) := by
    have k := Real.rpow_le_rpow (Real.exp_pos _).le he (by norm_num:(0:ℝ) ≤ 1/3-1/10)
    rw [← Real.exp_mul] at k
    linarith [Real.add_one_le_exp (1e100*((1/3:ℝ)-1/10))]
  rw [Real.rpow_sub hp] at h
  rw [seedErrV,fogV,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact (le_div_iff₀ (by positivity)).mp h
end ShaAvActivationPrimer.Arch

namespace ShaAvActivationPrimer.Arch.Canvas
variable [FlagTheory.{1}] {u:ParamV} {D:ActDataV u} {S:SquareFull D.script}
    {t:TapeFull S} [t.Register] [Fact t.Valid] {m:Meter (F t.Cut)} (hm:t.Calibrated m)
    {n:ℕ} {w:ℝ} (c:Canvas t n w)


variable {M:Type} (l:LayoutV u M) {α:Type}
include hm

lemma dist_twitchV (f:M → pΓ u):
    dist (m.act (l.shift f) (c.photoV m l)) (c.focusV m (twitchV D l f)) ≤
      seedErrV u+seedErrV u := by
  let x := shiftCenterV D.arena l f
  have hx: OrbitV (dvd_refl u.D) x := shiftCenter_orbitV ..
  have hy (v): OrbitV (dvd_refl u.D) (twitchV D l f v) := shiftCenter_orbitV ..
  have ea: m.act (l.shift f) (c.photoV m l)=c.imageV m x:=
    c.act_imageV hm (orbit_centerV (D:=D) l) _
  rw [ea]
  refine (dist_triangle ..).trans (add_le_add ?_
    (c.dist_focusV hm (fun v => (hy v).mono (seedGrid_dvdV u))))
  refine (dist_mixV (u:=u) hm (c.prism_splitsV hm)
    (fun v => (hx.mono (bins_dvdV u)).bin_balanced (D.lens v))
    (fun v => ((hy v).mono (bins_dvdV u)).bin_balanced (D.lens v))
    (fun v => hx.prob_ne_bin (bins_dvdV u) (D.lens v)
      (y := twitchV D l f v) (rounded_distV D.arena l (seedGrid_dvdV u) _ f))).trans ?_
  exact twitch_grainV u

variable (q:M → α) (hq:Balanced (q ∘ l.mark)) (a:α → pΓ u)

include hq

lemma absorbV {Y} (hy:dist (c.photoV m l) Y ≤ 4*seedErrV u):
    let H := cadd Y (m.f u.base (q ∘ l.mark))
    dist (m.act (l.shift (a ∘ q)) H) H ≤ fogV u := by
  let Z := m.f u.base (q ∘ l.mark)
  let g := l.shift (a ∘ q)
  have e: m.act g Z=Z:=
    (m.act_f_eq u.base hq g).trans (congrArg (m.f u.base) (funext fun _ => by simp [g]))
  have d (x y): dist (cadd x Z) (cadd y Z) ≤ dist x y := by
    simpa using dist_cadd_le x Z y Z
  have d₁ := (c.dist_image_focusV hm
    ((center_orbitV D.arena l).mono (seedGrid_dvdV u)))
  have d₂ := c.dist_twitchV hm l (a ∘ q)
  have d₃: dist (m.act g Y) (m.act g (c.photoV m l)) ≤ 4*seedErrV u := by
    rw [Meter.act,(gateAct_isometry' m.action g).dist_eq,dist_comm]
    exact hy
  show dist (m.act g (cadd Y Z)) (cadd Y Z) ≤ _
  rw [show m.act g (cadd Y Z)=cadd (m.act g Y) (m.act g Z) from gateAct_cadd' .., e]
  let F := c.focusV m (fun _ => centerV D.arena l)
  have left: dist (cadd (m.act g Y) Z) (cadd F Z) ≤
      4*seedErrV u+(seedErrV u+seedErrV u) := by
    dsimp only [F,Z]
    rw [c.cadd_twitchV hm l q hq a]
    exact (d ..).trans ((dist_triangle ..).trans (add_le_add d₃ d₂))
  have right: dist (cadd F Z) (cadd Y Z) ≤ seedErrV u+4*seedErrV u:=
    (d ..).trans ((dist_triangle ..).trans (add_le_add ((dist_comm ..).trans_le d₁) hy))
  exact (dist_triangle ..).trans ((add_le_add left right).trans (by linarith [absorb_budgetV u]))

lemma absorb {Y} (hy:dist (c.photoV m l) Y ≤ 4*seedErrV u):
    let H := cadd Y (m.f u.base (q ∘ l.mark))
    dist (m.act (l.shift (a ∘ q)) H) H ≤ fogV u := by
  exact c.absorbV hm l q hq a hy
end ShaAvActivationPrimer.Arch.Canvas

namespace ShaAvActivationPrimer.Arch
section
section

variable [FlagTheory.{1}]
    {u:ParamV} {D:ActDataV u} {S:SquareFull D.script}
    {t:TapeFull S} [t.Register] [Fact t.Valid] {m:Meter (F t.Cut)} (hm:t.Calibrated m)
    {n:ℕ} {w:ℝ} (c:Canvas t n w)
    {d k:ℕ} [NeZero d] [NeZero k]
    (L:Slices D.script (pGrid u d)) {hd:d ∣ u.D} {hk:k ∣ u.D} (hb:pR u ∣ k)
    (p:PatternV u.dim hd hk)

def fractureV (u:ParamV) (k:ℕ) (C R:ℝ):=
  √(8*grainV u (18*(u.dim:ℝ)*pR u*(C*R+3/k)))

namespace Canvas

abbrev WindowV (D:ActDataV u) (d:ℕ) := D.View × pGrid u d

def pixelsAtV (m:Meter (F t.Cut)) (p:PatternV u.dim hd hk) (f:WindowV D d → pGrid u u.D)
    (z:WindowV D d) := pixelV (D:=D) m (p.pos (f z)) z.1

def shiftAtV (hd:d ∣ u.D) (x:pGrid u u.D) (z:WindowV D d):=
  GridV.inc hd z.2+x

def labelAtV (s:D.View → pGrid u d → pGrid u u.D) (z:WindowV D d):=
  (projectV (D.lens z.1)).symm (s z.1 z.2)

include hb
omit [FlagTheory] [NeZero d] [NeZero k] in
lemma orbit_posV (x): OrbitV (bins_dvdV u) (p.pos x) := (p.orbit x).mono hb
include hm

omit [NeZero d] [NeZero k] in
private lemma move_pixelV (x:pGrid u u.D) (r) (z:WindowV D d):
    t.motion (p.gate z.2) (cut (pixelV (D:=D) m (p.pos x) z.1) r) =
      cut (pixelsAtV (D:=D) m p (shiftAtV (D:=D) hd x) z) r := by
  rw [t.motion_apply, ← hm.cut_act, pixelsAtV, pixelV, pixelV,
    m.act_f_eq u.base ((orbit_posV hb p x).bin_balanced _)]
  exact congrArg (fun f => cut (m.f u.base f) r) (funext fun w => p.bin_gate _ _ _ w)

omit [NeZero k] in
lemma bend_imageV (x:pGrid u u.D) (r):
    (t.act (L.bend p.gate)).map (cut (c.imageV m (p.pos x)) r) =
      cut ((c.mesh L).blocks.mix (pixelsAtV (D:=D) m p (shiftAtV (D:=D) hd x))) r := by
  have hx := orbit_posV hb p x
  rw [imageV, Blocks.cut_mix,
    c.bend_glueV _ _ (fun v => cheap_pixelV hm hx v r) (fun v => inv_pixelV hm hx v r),
    Blocks.cut_mix]
  exact congrArg _ (funext (move_pixelV hm hb p x r))

variable {C R:ℝ} (hC:∀ w, |(p.b w: ℝ)| ≤ C)

omit hm hb in
def NearbyV (D:ActDataV u) (s:D.View → pGrid u d → pGrid u u.D)
    (x:pGrid u u.D) (R:ℝ): Prop:=
  ∀ v i, dist (D.lens v (i.val+x.val)) (s v i:Xtor u.dim) ≤ R

omit hm hb in
def LocalizedV (L:Slices D.script (pGrid u d)) (A:D.script.R)
    (x:pGrid u u.D) (ε R:ℝ): Prop:=
  ∃ a b, NearbyV D a 0 R ∧ NearbyV D b x R ∧ c.Sharp L (fun v i j => b v i=a v j) A ε

include hC

lemma near_labelV {x:pGrid u u.D} {s} (h:NearbyV D s x R) (r):
    dist ((t.act (L.bend p.gate)).map (cut (c.imageV m (p.pos x)) r))
      ((c.mesh L).blocks.glue (fun z => cut (pixelsAtV (D:=D) m p (labelAtV (D:=D) s) z) r)) ≤
      fractureV u k C R := by
  have bal (f:WindowV D d → pGrid u u.D) (z:WindowV D d):=
    (orbit_posV hb p (f z)).bin_balanced (D.lens z.1)
  have spl := c.mesh_splitsV hm L
  rw [c.bend_imageV hm L hb p, ← Blocks.cut_mix]
  refine gaussian_cut_le (v := 2) (by norm_num) (mix_stats (u:=u) spl (bal _)).1 (mix_stats (u:=u) spl (bal _)).1
    ((rate_F' _).trans t.total_cut) (Real.sqrt_nonneg _) ?_ r
  refine le_trans ?_ ((Real.sqrt_le_iff.mp le_rfl).2)
  refine mul_le_mul_of_nonneg_left
    (dist_mixV (u:=u) hm spl (bal _) (bal _) (fun z => ?_)) (by norm_num)
  refine p.prob_ne_bin hb _ hC ?_
  rw [labelAtV, ← project_valV _ ((projectV _).symm _), AddEquiv.apply_symm_apply,
    shiftAtV, AddSubgroup.coe_add, GridV.coe_inc]
  exact h z.1 z.2

lemma image_matchV {x:pGrid u u.D} {ε:ℝ} {A:D.script.R} (h:c.LocalizedV L A x ε R):
    ∃ rel, c.Sharp L rel A ε ∧
      ∀ a b: ℝ, b ≤ a →
      c.MatchV L p.gate rel (cut (c.imageV m p.start) a) (cut (c.imageV m (p.pos x)) b)
        (fractureV u k C R) := by
  obtain ⟨s,t',hs,ht,hl⟩ := h
  refine ⟨_,hl,fun a b hab => ?_⟩
  rw [← p.pos_zero]
  refine ⟨_,_,?_,?_,?_, c.near_labelV hm L hb p hC (x := 0) hs a,
    c.near_labelV hm L hb p hC ht b⟩
  · exact fun _ => cheap_pixelV hm (orbit_posV hb p _) _ _
  · exact fun _ => inv_pixelV hm (orbit_posV hb p _) _ _
  · intro v i j hij
    simp only [pixelsAtV,labelAtV,hij]
    exact antitone_cut' _ hab
end Canvas
end

section

def torStepV (u:ParamV) := 1/u.L^2

lemma R_le_XV (u:ParamV): (pR u:ℝ) ≤ u.X := by
  rw [pR_eq]
  change ((2^u.i: ℕ): ℝ) ≤ ((2^u.t: ℕ): ℝ)
  exact_mod_cast Nat.pow_le_pow_right (by decide:0 < 2) (i_le_t u)

lemma L5000_le_XV (u:ParamV): u.L^5000 ≤ u.X := by
  have hX := param_X_pos_V u
  have he: u.L=Real.log u.X*100 := rfl
  have h: u.L ≤ u.X ^ (1/10000:ℝ)*1000000 := by
    linarith [Real.log_le_rpow_div hX.le (by norm_num:(0:ℝ) < 1/10000)]
  have ht: 1000000 ≤ u.X ^ (1/10000:ℝ) := by linarith [large_LV u]
  have h': u.L ≤ u.X ^ (1/5000:ℝ) := by
    rw [show (1/5000:ℝ)=1/10000+1/10000 by norm_num,Real.rpow_add hX]
    exact h.trans (mul_le_mul_of_nonneg_left ht (by positivity))
  refine (pow_le_pow_left₀ (L_pos u).le h' 5000).trans ?_
  rw [← Real.rpow_mul_natCast hX.le,show (1/5000:ℝ)*(5000:ℕ)=1 by norm_num,Real.rpow_one]

lemma lvl_lt_DV (u:ParamV): pLvl u none < u.D := by
  change (2 ^ u.t)^5 < (2:ℕ) ^ (100*Param.B*(u.t*(1+u.dim)))
  rw [← pow_mul,Nat.mul_left_comm (100*Param.B)]
  apply Nat.pow_lt_pow_right (by decide)
  have ht: 0 < u.t := by exact_mod_cast param_t_pos u.base
  exact Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le (by decide:5 < 100*Param.B)
    (Nat.le_mul_of_pos_right _ (by omega))) ht

lemma seedGrid_le_lvlV (u:ParamV): seedGridV u ≤ pLvl u none := by
  have hp := param_X_pos_V u
  have e: (pLvl u none:ℝ)=u.X^5 := by
    change ((u.r^5:ℕ):ℝ)=(u.r:ℝ)^5
    exact Nat.cast_pow ..
  have h: (seedGridV u:ℝ) ≤ pLvl u none := by
    rw [e]
    refine (seedGrid_boundsV u).2.trans ?_
    have h2: (2:ℝ) ≤ u.X := param_const_le_X (by norm_num)
    calc
      _ ≤ u.X*(u.X*u.X) := mul_le_mul h2 (mul_le_mul (R_le_XV u) (L5000_le_XV u)
        (pow_nonneg (L_pos u).le _) hp.le) (by have := L_pos u; positivity) hp.le
      _=u.X^3 := by ring
      _ ≤ _ := pow_le_pow_right₀ (one_le_X u) (by decide)
  exact_mod_cast h

set_option maxRecDepth 5000 in
private lemma row_aux {r c L:ℝ} (h:1 < L) (hr:0 < r) (hc:r*L^70 ≤ c): r < c:=
  (lt_mul_of_one_lt_right hr (one_lt_pow₀ h (by decide:(70:ℕ) ≠ 0))).trans_le hc

set_option maxRecDepth 5000 in
lemma rows_ltV (u:ParamV): rowsV u < cellsV u := by
  have h: 1 < u.L := by linarith [large_LV u]
  have hr: 0 < (rowsV u:ℝ) := lt_of_lt_of_le zero_lt_one
    ((one_le_pow₀ (one_le_P u)).trans (rows_boundsV u).1)
  exact Nat.cast_lt (α:=ℝ) |>.mp (row_aux h hr (cells_boundsV u).1)

lemma rows_leV (u:ParamV): rowsV u ≤ cellsV u := (rows_ltV u).le

lemma rows_fluxV (u:ParamV): (rowsV u:ℝ)/cellsV u ≤ torFluxV u := by
  have h: 0 < (cellsV u:ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) (rows_ltV u))
  have hp := L_pos u
  rw [torFluxV,div_le_div_iff₀ h (by positivity),one_mul]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_L u) (by decide:30 ≤ 70))
    (Nat.cast_nonneg _)).trans (cells_boundsV u).1

set_option maxRecDepth 64000 in
private lemma span_aux {L s r c:ℝ} (h:0 < L) (hs:0 < s) (hr:0 < r)
    (hl:(1e100:ℝ) ≤ L) (h1:1 ≤ L) (hC:c ≤ 2*(r*L^70)):
    2*(s*L^5)*L^1000*c < r*(s*L^2000) := by
  have hh: 4*L^1075 < L^2000 := by
    calc
      _ < L*L^1075 := mul_lt_mul_of_pos_right (by linarith [hl]) (by positivity)
      _=L^1076 := by rw [pow_succ' L 1075]
      _ ≤ _ := pow_le_pow_right₀ h1 (by decide)
  have aux {a b x y z t:ℝ} (hx:0 < x) (hy:0 < y) (ha:0 < a) (hb:0 < b)
      (hh':4*(a*b*z) < t) (hc:c ≤ 2*(x*z)):
      2*(y*a)*b*c < x*(y*t) := by
    have hev := mul_le_mul_of_nonneg_left hc (show 0 ≤ 2*(y*a)*b by positivity)
    apply hev.trans_lt
    convert mul_lt_mul_of_pos_left hh' (mul_pos hx hy) using 1 <;> ring
  have hr': L^5*L^1000*L^70=L^1075 := by rw [← pow_add,← pow_add]
  apply aux (a:=L^5) (b:=L^1000) (z:=L^70) (t:=L^2000) hr hs (by positivity) (by positivity) _ hC
  rw [hr']
  exact hh

set_option maxRecDepth 64000 in
lemma span_budgetV {u:ParamV} {s:ℝ} (hs:0 < s)
    {D:Script} {S:SquareFull D} {t:TapeFull S} (c:Canvas t (cellsV u) (widthV u s)):
    2*(s*u.L^5)*u.L^1000 < c.span (rowsV u) := by
  have h := L_pos u
  have hr: 0 < (rowsV u:ℝ) := lt_of_lt_of_le zero_lt_one
    ((one_le_pow₀ (one_le_P u)).trans (rows_boundsV u).1)
  have hc: 0 < (cellsV u:ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) (rows_ltV u))
  rw [Canvas.span,widthV,← mul_div_assoc,lt_div_iff₀ hc]
  exact span_aux (r:=(rowsV u:ℝ)) (c:=(cellsV u:ℝ)) (L:=u.L) (s:=s) h hs hr (large_LV u) (one_le_L u) (cells_boundsV u).2

lemma fek_fitsV (u:ParamV) {s:ℝ} (hs:0 < s):
    LocFitsV u (widthV u s) (pLvl u none) (s*u.L ^ 5) (torRadiusV u u.X) := by
  have hp := L_pos u
  have hx := param_X_pos_V u
  have hr: 0 < (pR u:ℝ) := Nat.cast_pos.mpr (pR_pos _)
  refine ⟨lvl_lt_DV u,by unfold widthV; positivity,?_,?_⟩
  · have e: (pLvl u none:ℝ)=u.X^5 := by
      change ((u.r^5:ℕ):ℝ)=(u.r:ℝ)^5
      exact Nat.cast_pow ..
    rw [e,torRadiusV,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    calc
      _=(pR u:ℝ)*u.X*u.L^2400 := by ring
      _ ≤ u.X*u.X*u.X := by
        have := R_le_XV u
        have: u.L^2400 ≤ u.X := (pow_le_pow_right₀ (one_le_L u) (by decide:2400 ≤ 5000)).trans
          (L5000_le_XV u)
        gcongr
      _=u.X^3 := by ring
      _ ≤ _ := pow_le_pow_right₀ (one_le_X u) (by decide)
  · unfold widthV
    calc
      _=s*(10*u.L^2000) := by ring
      _ ≤ s*(u.L*u.L^2000) := by
        have: 10 ≤ u.L := by linarith [large_LV u]
        gcongr
      _=s*u.L^2001 := by rw [pow_succ' u.L 2000]
      _ ≤ s*u.L^3505 := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (one_le_L u) (by decide)) hs.le
      _=_ := by ring

end
end

section

lemma tor_probV (u:ParamV) {k:ℕ} {C:ℝ} (hk:seedGridV u ≤ k) (hC:0 < C):
    18*(u.dim:ℝ)*pR u*(C*torRadiusV u C+3/k) ≤ 1/u.L^320 := by
  have h := L_pos u
  have h1 := one_le_L u
  have hr: 0 < (pR u:ℝ) := Nat.cast_pos.mpr (pR_pos _)
  have hd: (pR u:ℝ)*u.L^400 ≤ k:=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by decide:400 ≤ 5000)) hr.le).trans
      ((seedGrid_boundsV u).1.trans (Nat.cast_le.mpr hk))
  have hl: 72*(u.dim:ℝ)*u.L^320 ≤ u.L^400 := by
    calc
      _ ≤ u.L*u.L*u.L^320 := by
        have := dim_le_LV u
        have: 72 ≤ u.L := by linarith [large_LV u]
        gcongr
      _=u.L^322 := by ring
      _ ≤ _ := pow_le_pow_right₀ h1 (by decide)
  have he: C*torRadiusV u C=1/((pR u:ℝ)*u.L^400) := by
    unfold torRadiusV
    field_simp
  rw [he]
  calc
    _ ≤ 18*(u.dim:ℝ)*pR u*(1/((pR u:ℝ)*u.L^400)+3/((pR u:ℝ)*u.L^400)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply add_le_add le_rfl
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hd
    _=72*u.dim/u.L^400 := by field_simp; ring
    _ ≤ _ := by rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]; exact hl

lemma tor_fractureV {u:ParamV} {k:ℕ} {C:ℝ} (hk:seedGridV u ≤ k) (hC:0 < C):
    fractureV u k C (torRadiusV u C) ≤ torFluxV u := by
  have hp := L_pos u
  have h1 := one_le_L u
  have he: u.L=u.h*100 := rfl
  have hh: 1 ≤ u.h := by linarith [large_LV u]
  have ha: (√u.h)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hh)
  have hb: 100*(2*u.h) ≤ u.L ^ 2 := by
    have h: 2 ≤ u.L := by linarith [large_LV u]
    nlinarith
  have ht: √√(18*(u.dim:ℝ)*pR u*(C*torRadiusV u C+3/k)) ≤ 1/u.L ^ 80 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩⟩
    simpa only [div_pow, one_pow, ← pow_mul] using tor_probV u hk hC
  rw [fractureV,torFluxV,Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ u.L*(1*(u.L ^ 2*(1/u.L ^ 80))) := by
      have: 8 ≤ u.L := by linarith [large_LV u]
      unfold grainV
      gcongr
    _=1/u.L ^ 77 := by field_simp
    _ ≤ _ := by
      rw [div_pow,one_pow,← pow_mul]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h1 (by decide))

lemma tor_gaussianV {u:ParamV} {e:ℝ} (he:e ≤ 5*torFluxV u):
    √(16000000/u.L^6) + √((u.L - -u.L)*((u.L - -u.L)*(2*e))) +
      √(16000000/u.L^6) ≤ torStepV u := by
  have hp := L_pos u
  have h1 := one_le_L u
  have ha: √(16000000/u.L^6) ≤ 4000/u.L^3 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,by rw [div_pow,← pow_mul]; norm_num⟩
  have hb: √((u.L - -u.L)*((u.L - -u.L)*(2*e))) ≤ 4000/u.L^3 := by
    rw [Real.sqrt_le_iff,sub_neg_eq_add]
    refine ⟨by positivity,?_⟩
    calc
      _ ≤ (u.L+u.L)*((u.L+u.L)*(2*(5*torFluxV u))) := by gcongr
      _=40/u.L^28 := by unfold torFluxV; field_simp; ring
      _ ≤ _ := by rw [div_pow,← pow_mul]; gcongr <;> norm_num
  refine (add_le_add (add_le_add ha hb) ha).trans ?_
  unfold torStepV
  field_simp
  linarith [large_LV u]

end
end ShaAvActivationPrimer.Arch

namespace ShaAvActivationPrimer.Arch.Canvas
open ShaAccessExact.SceneVExact (warp cut_warp_of_bijective)
open Stage Stage.Obj
variable [FlagTheory.{1}] {u:ParamV} {D:ActDataV u} {S:SquareFull D.script}
    {t:TapeFull S} [t.Register] [Fact t.Valid] {m:Meter (F t.Cut)} (hm:t.Calibrated m)
    {s:ℝ} (c:Canvas t (cellsV u) (widthV u s))
    {d k:ℕ} [NeZero d] [NeZero k] {hd:d ∣ u.D} {hk:k ∣ u.D}

include hm in
set_option maxHeartbeats 650000 in
lemma dist_localizedV (L:Slices D.script (pGrid u d))
    (hb:pR u ∣ k) (hk':seedGridV u ≤ k) (p:PatternV u.dim hd hk)
    {C:ℝ} (hC:0 < C) (hb':∀ w, |(p.b w: ℝ)| ≤ C)
    {f:D.script.R} (hf:f.Good D.n) (hp:f.Pure) (hu:IsUnit f)
    (hc:f.cost D.n ≤ c.span (rowsV u))
    {x:pGrid u u.D}
    (hl:c.LocalizedV L (scriptPow D.script c.q (widthV u s - c.span (rowsV u))*f)
      x (torFluxV u) (torRadiusV u C)):
    dist (warp (t.act (L.twist p.gate f)) (c.imageV m p.start))
      (c.imageV m (p.pos x)) ≤ torStepV u := by
  obtain ⟨_,hsharp,hmatch⟩ := c.image_matchV hm L hb p hb' hl
  have ho := orbit_posV hb p x
  have hg (r:ℝ) := (hmatch r r le_rfl).gap_raw (rows_leV u) (c.back_imageV hm ho _ _)
    hf hp hc hsharp
  haveI: Fits D.script.S D.script.n := D.fits
  have hr := OpAlg.Good.rat hf
  have hi: Function.Bijective (t.act (L.twist p.gate f)) := by
    rw [Slices.twist,t.act_mul (OpAlg.Rat.mul (L.bend_ticket _).rat hr) (L.bend_ticket _).rat,
      t.act_mul (L.bend_ticket _).rat hr]
    exact ((L.bend_bijective _ t).comp (t.act_pure_bijective hr hp hu)).comp
      (L.bend_bijective _ t)
  have h₀: displ 0 (warp (t.act (L.twist p.gate f)) (c.imageV m p.start)) =
      gaussianReal 0 2 := by
    refine Eq.trans ?_ (c.law_imageV hm (p.start_orbit.mono hb))
    refine law_ext fun r => ?_
    rw [cut_warp_of_bijective _ _ hi]
    exact Hom.len_map_of_injective hi.1 _
  have hcut (r:ℝ): gap (cut (warp (t.act (L.twist p.gate f)) (c.imageV m p.start)) r)
      (cut (c.imageV m (p.pos x)) r) ≤ 5*torFluxV u := by
    rw [cut_warp_of_bijective _ _ hi]
    exact (hg r).trans (by linarith only [tor_fractureV hk' hC,rows_fluxV u])
  exact (dist_gaussian (L_pos u) h₀ (c.law_imageV hm ho) hcut).trans (tor_gaussianV le_rfl)
end ShaAvActivationPrimer.Arch.Canvas

namespace ShaAvActivationPrimer.Arch.Paint
open NSA NSA.GermKit ShelfModel Growth Pas Classical NumberField Real

variable {j:ShelfModel.Stage} {D:Script} {nv:Sample → ℕ}
    (hn:D.n=germ j nv)

include hn in
set_option maxRecDepth 64000 in
lemma tor_window {a w δ L:ℝ} {z y:Sample → ℝ}
    (ha:0 < a) (hw:0 < w) (hl:0 < L)
    (h1:2*a*L^1000 < δ) (h2:10*w ≤ a*L^3500)
    (hz:HasSt (germ j z/hnatToReal D.n) (w-δ))
    (hy:HasSt (germ j y/hnatToReal D.n) w):
    ∀ᶠ k in base j, z k+(upDy ((nv k:ℝ)*a):ℝ)*L^1000 ≤ y k ∧
      z k ≤ (upDy ((nv k:ℝ)*a):ℝ)*L^3500 ∧
      (upDy ((nv k:ℝ)*a):ℝ)*L^1000 ≤ nv k*(2*a*L^1000) := by
  have hδ: 0 < δ := lt_trans (by positivity) h1
  have le: ∀ᶠ k in base j, z k+nv k*(2*a*L^1000) < y k := by
    refine ratio_lt (D:=D) (a:=w-δ+2*a*L^1000) ?_ hy (by linarith)
    rw [← germ_add,add_div]
    exact HasSt.add hz (has_ratio hn _)
  have lt := ratio_lt (D:=D) hz (has_ratio hn (a*L^3500)) (by linarith)
  filter_upwards [dyadic_large hn ha,le,lt] with k hk he ht
  have h: (upDy ((nv k:ℝ)*a):ℝ)*L^1000 ≤ nv k*(2*a*L^1000):=
    (mul_le_mul_of_nonneg_right hk.2.2 (by positivity:0 ≤ L^1000)).trans_eq (by ring)
  refine ⟨(add_le_add le_rfl h).trans he.le, ht.le.trans ?_, h⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hk.2.1 (by positivity)
end ShaAvActivationPrimer.Arch.Paint

namespace ShaAvActivationPrimer.Arch.Canvas
open NSA Growth Pas Classical NumberField Paint
open NSA.GermKit ShelfModel
variable {u:ParamV} {D:ActDataV u} {d:ℕ} [NeZero d]

local instance coordInst {m:Hy ℕ}: HIdx (HCoordV u d m) := coordIdx u d m

private abbrev Labels (D:ActDataV u) (d:ℕ) := D.View → pGrid u d → pGrid u u.D

private def OffV {l:ℕ} (A:Matrix (CoordV u d l) (CoordV u d l) D.K)
    (Q:D.K) (a b:Labels D d): Prop:=
  ∀ v: D.View, ∃ M: Matrix (CoordV u d l) (CoordV u d l) ℂ,
    (M.rank:ℝ) ≤ torFluxV u*Fintype.card (CoordV u d l) ∧
      ∀ i r, ‖(@ite ℂ (b v i.1=a v r.1) (propDecidable _) 0 (v.embedding (A i r))) -
        v.embedding Q*M i r‖ ≤ 1

private lemma tor_entry {l:ℕ} {x:pΓ u}
    {M:Matrix (CoordV u d l) (CoordV u d l) D.K}
    (hg:TorGoodV D.arena d l x M): Entry (Real.exp (l*u.L^1000)) M:=
  fun i r => ⟨hg.integral i r,fun v => hg.bound i r v.embedding⟩

private lemma finite_loc {l:ℕ} {x:pΓ u}
    {M:Matrix (CoordV u d l) (CoordV u d l) D.K}
    (hg:TorGoodV D.arena d l x M) {R:ℝ} (hr:u.L^2000/(d:ℝ) ≤ R)
    (Q V:D.K) (hq:∀ v: D.View, v.embedding Q ≠ 0)
    (hv:∀ v: D.View, ‖v.embedding V‖ ≤ Real.exp (l*u.L^3500)):
    ∃ a b: Labels D d, NearbyV D a 0 R ∧ NearbyV D b (D.arena.iso x) R ∧
      OffV (D:=D) (diag V*M) Q a b := by
  choose a b _ ha hb N hN he using fun v: D.View => hg.loc v.embedding
  refine ⟨a,b,fun v i => ?_,fun v i => (hb v i).trans hr,fun v => ?_⟩
  · change dist (D.lens v (i.val+(0:pGrid u u.D).val)) _ ≤ R
    rw [AddSubgroup.coe_zero,add_zero]
    exact (ha v i).trans hr
  · refine scale_off (I:=CoordV u d l) (ε:=torFluxV u) (M:=N v) (hq v) (hv v) (fun i r => v.embedding (M i r))
      (fun i r => b v i.1=a v r.1) (fun i r => v.embedding ((diag V*M: Matrix (CoordV u d l) (CoordV u d l) D.K) i r))
      (fun i r => by
        letI: DecidableEq (CoordV u d l) := fun i r => propDecidable (i=r)
        rw [diag,Matrix.diagonal_mul,map_mul]) (hN v) ?_
    intro i r
    have hi := he v i r
    by_cases h: b v i.1=a v r.1
    · rw [ite_eq_left h] at hi ⊢
      exact hi
    · rw [ite_eq_right h] at hi ⊢
      exact hi

variable {S:SquareFull D.script} {t:TapeFull S} [t.Register]
    {n:ℕ} {w:ℝ} (c:Canvas t n w) {j:ShelfModel.Stage}
    {m:Hy ℕ} {jv:Sample → ℕ} (p:HP D.S (HCoordV u d m))
    (C:Chart (HCoordV u d m) j (fun k => CoordV u d (jv k)))

set_option maxHeartbeats 800000 in
lemma localized_tor {x:pΓ u} {R δ:ℝ} (hr:u.L^2000/(d:ℝ) ≤ R)
    (Q:Chart.Denominator c j) (V:ScaleData D.script c.q (w-δ) j)
    (M:Chart.Family (fun k => CoordV u d (jv k)) D.K)
    (hg:∀ᶠ k in base j, 0 < jv k ∧ TorGoodV D.arena d (jv k) x (M k) ∧
      V.z k+jv k*u.L^1000 ≤ Q.y k ∧ V.z k ≤ jv k*u.L^3500):
    c.LocalizedV (C.slices (D:=D.script) p (fun _ z => z.1))
      (scriptPow D.script c.q (w-δ)*C.lift (D:=D.script) p M) (D.arena.iso x) (torFluxV u) R := by
  let X: Chart.Family (fun k => CoordV u d (jv k)) D.K := fun k => diag (V.V k)*M k
  let h (k:Sample) (z:Labels D d × Labels D d): Prop:=
    NearbyV D z.1 0 R ∧ NearbyV D z.2 (D.arena.iso x) R ∧ OffV (D:=D) (X k) (Q.Q k) z.1 z.2
  have hgood: ∀ᶠ k in base j, ∃ z, h k z := by
    filter_upwards [hg] with k hk
    have hq (v:D.View): v.embedding (Q.Q k) ≠ 0:=
      norm_pos_iff.mp ((Real.exp_pos _).trans_eq (Q.norm k v).symm)
    obtain ⟨a,b,ha,hb,ho⟩ := finite_loc hk.2.1 hr (Q.Q k) (V.V k) hq
      (fun v => (V.norm k v).trans_le (Real.exp_le_exp.mpr hk.2.2.2))
    exact ⟨(a,b),ha,hb,ho⟩
  obtain ⟨⟨a,b⟩,hab⟩ := standard_choice hgood
  obtain ⟨k,hk⟩ := hab.exists
  refine ⟨a,b,hk.1,hk.2.1,?_⟩
  have e: scriptPow D.script c.q (w-δ)*C.lift (D:=D.script) p M =
      C.lift (D:=D.script) p X := by
    have hs: scriptPow D.script c.q (w-δ) =
        C.lift (D:=D.script) p (fun k => diag (V.V k)) := by
      change Op.scalar (Op.qScalar D.n c.q (w-δ))=_
      rw [V.eq]
      exact (C.lift_diag (D:=D.script) p V.V).symm
    rw [hs,← map_mul]
    rfl
  rw [e]
  refine C.sharp (D:=D.script) p (fun _ z => z.1) c Q _ ?_
  filter_upwards [hg,hab,V.int] with k hk hb hi
  haveI: NeZero (jv k) := ⟨hk.1.ne'⟩
  exact ⟨inferInstance,scale_entry hi (V.norm k) hk.2.2.1 (tor_entry hk.2.1),hb.2.2⟩
end ShaAvActivationPrimer.Arch.Canvas
namespace ShaAvActivationPrimer.Arch.Canvas
open NSA NSA.GermKit ShelfModel Growth Pas Classical NumberField Paint
open ShaAccessExact.SceneVExact (warp)
variable {u:ParamV} {D:ActDataV u} {S:SquareFull D.script} {t:TapeFull S} [t.Register]
    {s:ℝ} (c:Canvas t (cellsV u) (widthV u s)) {d:ℕ} [NeZero d] {a R:ℝ}
local instance coordFrame {m:Hy ℕ}: HIdx (HCoordV u d m) := coordIdx u d m

set_option maxRecDepth 64000 in
lemma rows_span_ltV: c.span (rowsV u) < widthV u s := by
  refine lt_of_lt_of_eq ?_ c.span_full
  change (rowsV u:ℝ)*(widthV u s/cellsV u) < (cellsV u:ℝ)*(widthV u s/cellsV u)
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (rows_ltV u))
    (div_pos c.wide (Nat.cast_pos.mpr c.many))

set_option maxRecDepth 64000 in
set_option maxHeartbeats 1200000 in
lemma tor_dataV (J:ArchKitV D.arena) (hd:d ∣ u.D) (ha:0 < a) (h:LocFitsV u (widthV u s) d a R)
    (hc:2*a*u.L^1000 < c.span (rowsV u))
    (p:HP D.S (HCoordV u d (dyLen D.n a))) (x:pΓ u):
    ∃ (L:Slices D.script (pGrid u d)) (f:D.script.R),
      (∀ g: pGrid u d → Gate, Op.inflate p (J.torTest d (dyLen D.n a) x g)=L.twist g f) ∧
      f.Good D.n ∧ f.Pure ∧ IsUnit f ∧ f.cost D.n ≤ 2*a*u.L^1000 ∧
      c.LocalizedV L (scriptPow D.script c.q (widthV u s - c.span (rowsV u))*f)
        (D.arena.iso x) (torFluxV u) R := by
  obtain ⟨j,nv,hn,C,⟨Q⟩,⟨V⟩⟩ := common_chart c u d a _ (sub_pos.mpr c.rows_span_ltV)
  let jv (k:Sample) := upDy ((nv k:ℝ)*a)
  have hj: dyLen D.script.n a=germ j jv := by rw [hn,dyLen,hyMap_germ]
  let M: Chart.Family (fun k => CoordV u d (jv k)) D.K := fun k => J.tor d (jv k) x
  have good: ∀ᶠ k in base j, TorGoodV D.arena d (jv k) x (M k):=
    tor_eventually (D:=D.script) hn J ha hd h.1 x
  have hwin := tor_window (D:=D.script) hn ha c.wide (L_pos u) hc h.2.2.2 V.st Q.st
  let f := C.lift (D:=D.script) p M
  let L := C.slices (D:=D.script) p (fun _ z => z.1)
  have hL: 0 < u.L := L_pos u
  have hi: 0 ≤ 2*a*u.L^1000 := by positivity
  have hx: f.Good D.n ∧ f.cost D.n ≤ 2*a*u.L^1000 := by
    refine C.lift_entry (D:=D.script) (x:=M) (z:=fun k => nv k*(2*a*u.L^1000)) p hi (.of_forall fun k =>
      mul_nonneg (Nat.cast_nonneg _) hi) (has_ratio (D:=D.script) hn _) ?_
    filter_upwards [good,hwin] with k hk hw
    exact (tor_entry hk).mono (Real.exp_le_exp.mpr hw.2.2)
  refine ⟨L,f,fun g => Chart.tor_test (D:=D) hj C p J x g,hx.1,C.lift_pure (D:=D.script) p M,
    C.lift_unit (D:=D.script) (x:=M) p (good.mono fun k hk => full_unit hk.rank),hx.2,?_⟩
  refine c.localized_tor (δ:=c.span (rowsV u)) p C h.2.2.1 Q V M ?_
  filter_upwards [good,hwin,dyadic_large (D:=D.script) hn ha] with k hk hw hp
  have hpos: 0 < (jv k:ℝ) := zero_lt_one.trans_le (hp.1.trans hp.2.1)
  exact ⟨Nat.cast_pos.mp hpos,hk,hw.1,hw.2.1⟩

variable [FlagTheory.{1}] [Fact t.Valid] {m:Meter (F t.Cut)} (hm:t.Calibrated m)
    (J:ArchKitV D.arena)

include hm in
set_option maxRecDepth 64000 in
lemma dist_torV {k:ℕ} [NeZero k] {hd:d ∣ u.D} {hk:k ∣ u.D}
    (hb:pR u ∣ k) (hk':seedGridV u ≤ k) (p:PatternV u.dim hd hk)
    {C:ℝ} (hC:0 < C) (hb':∀ w, |(p.b w: ℝ)| ≤ C)
    (h:LocFitsV u (widthV u s) d a (torRadiusV u C)) (ha:0 < a)
    (hc:2*a*u.L^1000 < c.span (rowsV u))
    (q:HP D.S (HCoordV u d (dyLen D.n a))) (x:pΓ u):
    dist (warp (t.act (Op.inflate q (J.torTest d (dyLen D.n a) x p.gate))) (c.imageV m p.start))
      (c.imageV m (p.pos (D.arena.iso x))) ≤ torStepV u := by
  obtain ⟨L,f,he,hf,hp,hu,ht,hl⟩ := c.tor_dataV J hd ha h hc q x
  rw [he]
  exact c.dist_localizedV hm L hb hk' p hC hb' hf hp hu (ht.trans hc.le) hl

variable (W:WorkshopV D s) {M:Type} (l:LayoutV u M)

include hm

set_option maxRecDepth 64000 in
set_option maxHeartbeats 650000 in
lemma testF_photoV (β:M → ℤ) (hβ:∀ i, |β i| ≤ u.r) (x:pΓ u):
    dist (warp (t.act (W.testF J l β x)) (c.photoV m l))
      (m.act (l.shift (fun i => β i • x)) (c.photoV m l)) ≤ torStepV u := by
  have ha: 0 < s*u.L^5 := mul_pos W.pos (pow_pos (L_pos _) _)
  let p := layoutPatternV D.arena l (pLvl_dvd u none) β
  have hb: ∀ w, |(p.b w: ℝ)| ≤ u.X := by
    intro w
    change |(β (l.mark w): ℝ)| ≤ (u.r: ℝ)
    exact_mod_cast hβ _
  have h := c.dist_torV hm J (bins_dvdV u) (Nat.le_of_dvd (NeZero.pos u.D) (seedGrid_dvdV u))
    p (param_X_pos_V u) hb (fek_fitsV u W.pos) ha (span_budgetV W.pos c) (W.station none) x
  rw [photoV,c.act_imageV hm (orbit_centerV (D:=D) l),
    ← funext (layout_posV D.arena l (pLvl_dvd u none) β x)]
  exact h

lemma testF_photo (β:M → ℤ) (hβ:∀ i, |β i| ≤ u.r) (x:pΓ u):
    dist (warp (t.act (W.testF J l β x)) (c.photoV m l))
      (m.act (l.shift (fun i => β i • x)) (c.photoV m l)) ≤ torStepV u:=
  c.testF_photoV hm J W l β hβ x
end ShaAvActivationPrimer.Arch.Canvas

namespace ShaAvActivationPrimer.Arch
open NSA Photon Pas Paint
open ShaAccessExact.SceneVExact (warp)

set_option maxRecDepth 64000 in
lemma seed_fitsV (u:ParamV) {s:ℝ} (hs:0 < s):
    LocFitsV u (widthV u s) (seedGridV u) (seedScaleV u s) (torRadiusV u 1) := by
  have hp := L_pos u
  have hr: 0 < (pR u:ℝ) := Nat.cast_pos.mpr (pR_pos _)
  have hd: 0 < (seedGridV u:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  refine ⟨(seedGrid_le_lvlV u).trans_lt (lvl_lt_DV u),by unfold widthV; positivity,?_,?_⟩
  · rw [torRadiusV,div_le_div_iff₀ hd (by positivity),one_mul]
    refine le_trans ?_ (seedGrid_boundsV u).1
    rw [mul_one,mul_left_comm,← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_L u) (by decide)) hr.le
  · unfold widthV seedScaleV
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    calc
      _=s*(10*u.L^3003) := by ring
      _ ≤ s*(u.L*u.L^3003) := by
        have: 10 ≤ u.L := by linarith [large_LV u]
        gcongr
      _=s*u.L^3004 := by rw [pow_succ' u.L 3003]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_L u) (by decide)) hs.le

namespace Canvas
variable {u:ParamV} {D:ActDataV u} {S:SquareFull D.script} {t:TapeFull S} [t.Register]
    {s:ℝ} (c:Canvas t (cellsV u) (widthV u s))
    [FlagTheory.{1}] [Fact t.Valid] {m:Meter (F t.Cut)} (hm:t.Calibrated m)
    (J:ArchKitV D.arena) {M:Type} (l:LayoutV u M)

local instance seedCoord {n:Hy ℕ}: HIdx (HCoordV u (seedGridV u) n) := coordIdx u _ n

include hm J in
set_option maxRecDepth 64000 in
set_option maxHeartbeats 950000 in
lemma seed_moveV (hs:0 < s) (q:HP D.S (HCoordV u (seedGridV u) (dyLen D.n (seedScaleV u s))))
    (p:PatternV u.dim (seedGrid_dvdV u) (seedGrid_dvdV u))
    (hg:∀ i, Based (p.gate i) l.y.bits) (hb:∀ w, |p.b w| ≤ 1) (x:pGrid u u.D):
    ∃ g: D.script.R, t.Auto l.y.bits g ∧ OnPort q g ∧
      g.cost D.n ≤ 2*seedScaleV u s*u.L^1000 ∧
      dist (warp (t.act g) (c.imageV m p.start)) (c.imageV m (p.pos x)) ≤ 1/u.L^2 := by
  obtain ⟨x,rfl⟩ := D.arena.iso.surjective x
  have hp := L_pos u
  have ha: 0 < seedScaleV u s := by unfold seedScaleV; positivity
  have hc: 2*seedScaleV u s*u.L^1000 < c.span (rowsV u) := by
    refine lt_of_le_of_lt ?_ (span_budgetV hs c)
    have h: seedScaleV u s ≤ s*u.L^5:=
      (div_le_self hs.le (one_le_pow₀ (one_le_L u))).trans
        (le_mul_of_one_le_right hs.le (one_le_pow₀ (one_le_L u)))
    gcongr
  obtain ⟨L,f,he,hf,hp',hu,ht,hl⟩ := c.tor_dataV J (seedGrid_dvdV u) ha (seed_fitsV u hs) hc q x
  refine ⟨L.twist p.gate f,L.twist_auto _ t hg (.of_pure hf hp' hu),⟨_,he _⟩,
    (L.twist_ticket _ ⟨hf,ht⟩).cost,?_⟩
  exact c.dist_localizedV hm L (dvd_seedGridV u) le_rfl p zero_lt_one
    (fun w => by exact_mod_cast hb w) hf hp' hu (ht.trans hc.le) hl
end Canvas
end ShaAvActivationPrimer.Arch
end Conjectures.Bsd
