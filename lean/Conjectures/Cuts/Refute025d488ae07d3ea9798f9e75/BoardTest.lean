import Conjectures.Cuts.Refute025d488ae07d3ea9798f9e75.Rigidity
import Conjectures.Cuts.Refute025d488ae07d3ea9798f9e75.Measurement
import Conjectures.Cuts.Refute025d488ae07d3ea9798f9e75.Sizes

/- On the rational carrier a full three-bit menu on the first three columns is impossible. -/

noncomputable section
namespace ReefObstruction
open scoped Classical
open Module

variable {n : ℕ}

open Filter Module
open Conjectures.Bsd
open ShaAvArenaV2.NSA ShaAvArenaV2.ShelfModel
open ShaInitialV2 W1.ScaleSeq W2 W2.ScaleExt
open ErXtrClean GermKit
open ErXtrClean.XTR (ledgerD locTier locPrice)
open R12EngineLift (Flag)
open W3.XTR (Tape Packet Menu hpermApply)
open BoardTransfer

/-- A common finite presentation of all columns and all input rows. -/
structure Station (U R : Obj.{0}) [HFinite U] [HFinite R] (W : (P751.carrier ledgerD).Obj)
    (X : HFinset U → Tape U R → Flag W) where
  j : Stage
  A : Sample → Type
  B : Sample → Type
  ha : U.token = g j A
  hb : R.token = g j B
  width : hnatToReal (hcard U) = Q 110
  slots : ∀ k, Slots (A k)
  loc : R12EngineLift.XTR.Located ledgerD locPrice locTier ErXtrClean.XTR.LocStep W
    (TrioLift.menu ha slots) X
  s : Sample → Surface
  cells : ∀ k, Finset (A k) → BitRows (A k) (B k) → FlatCut
  book : ProdObj (HFinset U) (Tape U R) → Flag W
  reading : Reading (I := ProdObj (HFinset U) (Tape U R)) book
  surface : reading.s = germ j s
  fits : ∀ᶠ k in ShaAvArenaV2.NSA.base j, (s k).Good ∧ ∀ i l, (s k).Fits (cells k i l)
  present : ∀ (q : Reidx j) (u : HFinset U) (v : Tape U R)
      (y : ∀ k, Finset (A (q k))) (z : ∀ k, BitRows (A (q k)) (B (q k))),
      payload u = pay q.stage y → payload v = pay q.stage z →
      ∃ p : ProdObj (HFinset U) (Tape U R), book p = X u v ∧
        reading.x p = germ q.stage (fun k => cells (q k) (y k) (z k))

namespace Station

variable {U R : Obj.{0}} [HFinite U] [HFinite R]
  {W : (P751.carrier ledgerD).Obj} {X : HFinset U → Tape U R → Flag W}
  (d : Station U R W X)

abbrev Records (k : Sample) := BitRows (d.A k) (d.B k)

def size (k : Sample) : ℝ := Nat.card (d.A k)

def signal (k : Sample) : ℝ :=
  ∑' x, (d.s k).d2 (d.cells k {(d.slots k).a} x) (d.s k).zero

def avg (z : Sample → ℝ) : Hy ℝ :=
  germ d.j (fun k => z k / (Nat.card (d.Records k) : ℝ))

def dimension : Hy ℝ := germ d.j (fun k => (d.s k).dim)

def Sound : Prop := 0 < d.dimension ∧ 0 < d.avg d.signal ∧
  ¬ locPrice.Tiny (d.avg d.signal / d.dimension)

end Station

end ReefObstruction
end

noncomputable section
namespace ReefObstruction
open scoped Classical
open Module

variable {n : ℕ}

open Filter Module
open Conjectures.Bsd
open ShaAvArenaV2.NSA ShaAvArenaV2.ShelfModel
open ShaInitialV2 W1.ScaleSeq W2 W2.ScaleExt
open ErXtrClean GermKit
open ErXtrClean.XTR (ledgerD locTier locPrice)
open R12EngineLift (Flag)
open W3.XTR (Tape Packet Menu hpermApply)
open BoardTransfer

namespace Station

variable {U R : Obj.{0}} [HFinite U] [HFinite R]
  {W : (P751.carrier ledgerD).Obj} {X : HFinset U → Tape U R → Flag W}
  (d : Station U R W X)

open ShaAvArenaV2

structure Measurements : Prop where
  spacious : ∀ᶠ k in NSA.base d.j, 10^12 ≤ d.size k ∧ 0 < d.signal k
  read (i : ∀ k, d.A k) (x y : ∀ k, d.Records k)
    (h : ∀ᶠ k in NSA.base d.j, ∀ r, x k r (i k) = y k r (i k)) :
    ∀ᶠ k in NSA.base d.j, d.cells k {i k} (x k) = d.cells k {i k} (y k)
  upper (a : ∀ k, Finset (d.A k)) :
    ∀ᶠ k in NSA.base d.j, (∑' x, (d.s k).d2 (d.cells k (a k) x) (d.s k).zero) ≤
      d.signal k * d.size k^2 / 10000
  rename (i : ∀ k, d.A k) (q : ∀ k, Equiv.Perm (d.A k)) :
    ∀ᶠ k in NSA.base d.j,
      (∑' x, (d.s k).d2 (d.cells k {i k} x)
        (d.cells k {q k (i k)} (permute (q k) x))) ≤ d.signal k / d.size k^20
  shear (p : Equiv.Perm Trio) (hp : Trio.OnPair p) :
    ∀ᶠ k in NSA.base d.j,
      (∑' x, (d.s k).d2 (d.cells k (d.slots k).pair x)
        (d.cells k (d.slots k).pair ((d.slots k).onTape p x))) ≤ d.signal k / d.size k^20
  rectangles (a b : ∀ k, Finset (d.A k))
    (hd : ∀ᶠ k in NSA.base d.j, Disjoint (a k) (b k)) :
    ∀ᶠ k in NSA.base d.j,
      (∑' x, (d.s k).quad (d.s k).zero (d.cells k (a k) x)
        (d.cells k (a k ∪ b k) x) (d.cells k (b k) x)) ≤ d.signal k / d.size k^20

end Station

end ReefObstruction
end

noncomputable section
namespace ReefObstruction
open scoped Classical
open Module

variable {n : ℕ}

namespace Surface

theorem fits_zero {s : Surface} (h : s.Good) : s.Fits s.zero := by
  refine ⟨?_,?_,?_,?_⟩
  · intro t
    unfold zero
    split <;> simp [h.1]
  · intro a b h'
    simp only [zero]
    split_ifs with hb ha ha
    · exact le_rfl
    · exact (ha (h'.trans hb)).elim
    · exact h.1
    · exact le_rfl
  · intro t ht
    exact ite_eq_left (ht.trans (neg_nonpos.mpr h.2.2.le))
  · intro t ht
    exact ite_eq_right (not_le.mpr (h.2.2.trans ht))

theorem no_board {I R : Type} [Finite I] [Finite R]
    {s : Surface} (hs : s.Good) (q : Slots I) (x : Finset I → BitRows I R → FlatCut)
    (hx : ∀ A i, s.Fits (x A i)) {N M : ℝ}
    (h : BoardLaw q s.d2 s.zero x N M) : False := by
  obtain ⟨n,f,hf,good,metric⟩ := realize hs
  let Y (A : Finset I) (i : BitRows I R) := f (x A i)
  have ds (A B : Finset I) (i j : BitRows I R) :
      distSq (Y A i) (Y B j) = s.d2 (x A i) (x B j) := by
    simp only [distSq,normSq,Y,d2,metric _ _ (hx _ _) (hx _ _)]
  have dz (A : Finset I) (i : BitRows I R) :
      distSq (Y A i) 0 = s.d2 (x A i) s.zero := by
    unfold Y
    rw [← hf,distSq,normSq,normSq,d2,
      metric _ _ (hx _ _) (hx _ _),metric _ _ (fits_zero hs) (fits_zero hs),
      metric _ _ (hx _ _) (fits_zero hs)]
  have zd (A : Finset I) (i : BitRows I R) :
      distSq 0 (Y A i) = s.d2 s.zero (x A i) := by
    unfold Y
    rw [← hf,distSq,normSq,normSq,d2,
      metric _ _ (hx _ _) (hx _ _),metric _ _ (fits_zero hs) (fits_zero hs),
      metric _ _ (fits_zero hs) (hx _ _)]
  have okay : NormalBoard q Y N M := by
    refine ⟨⟨h.card,h.large,h.pos,?_,?_,?_,?_,?_,?_⟩,fun A i => good _ (hx A i)⟩
    · exact fun i a b agree => congrArg f (h.read i a b agree)
    · simpa only [dz] using h.signal
    · intro A
      simpa only [dz] using h.upper A
    · intro i p
      simpa only [ds] using h.rename i p
    · intro p hp
      simpa only [ds] using h.shear p hp
    · intro A B hd
      simpa only [ds,dz,zd] using h.rect A B hd
  obtain ⟨_,bad⟩ := okay.seven
  exact bad.impossible

end Surface

end ReefObstruction
end

noncomputable section
namespace ReefObstruction
open scoped Classical
open Filter Module
open Conjectures.Bsd
open ShaAvArenaV2.NSA ShaAvArenaV2.ShelfModel
open ShaInitialV2 W1.ScaleSeq W2 W2.ScaleExt
open ErXtrClean GermKit
open ErXtrClean.XTR (ledgerD locTier locPrice)
open R12EngineLift (Flag)
open W3.XTR (Tape Packet Menu hpermApply)
open BoardTransfer

namespace Station

variable {U R : Obj.{0}} [HFinite U] [HFinite R]
  {W : (P751.carrier ledgerD).Obj} {X : HFinset U → Tape U R → Flag W}
  (d : Station U R W X)

private theorem width_at : Q 110 = germ d.j d.size := by
  rw [← d.width, cardAt d.ha, hnatToReal, hyMap_germ]
  rfl

private theorem width_power (n : ℕ) :
    (Q 110)^n = germ d.j (fun k => (d.size k)^n) := by
  induction n with
  | zero =>
    simp only [pow_zero, germ_const]
    rfl
  | succ n ih =>
    rw [pow_succ, ih, width_at d, P751.gmul]
    simp only [pow_succ]

private theorem div_at (j : Stage) (x y : Sample → ℝ) :
    germ j x / germ j y = germ j (fun k => x k / y k) :=
  hyMap₂_germ (· / ·) j x y

/-- A board always has a record, even if its row type is empty. -/
private theorem count_pos : ∀ᶠ k in ShaAvArenaV2.NSA.base d.j,
    0 < (Nat.card (d.Records k) : ℝ) := by
  filter_upwards [(finiteAt d.ha).mp (inferInstance : HFinite U).out,
    (finiteAt d.hb).mp (inferInstance : HFinite R).out] with k ha hb
  have : Nonempty (d.Records k) := ⟨fun _ _ => false⟩
  exact_mod_cast (Nat.card_pos (α := d.Records k))

theorem small_sum (h : d.Sound) {z : Sample → ℝ} {v : Hy ℝ}
    (he : ledgerD.EqMod (d.avg z / d.dimension) v) (hv : locTier.Tiny v) :
    ∀ᶠ k in ShaAvArenaV2.NSA.base d.j, z k ≤ d.signal k / (d.size k)^20 := by
  have hx := Sizes.loss h.1 h.2.1 h.2.2 he hv
  rw [avg, avg, width_power d 20, div_at, P751.gle] at hx
  filter_upwards [hx, count_pos d] with k hk hc
  rw [div_right_comm] at hk
  exact (div_le_div_iff_of_pos_right hc).mp hk

theorem upper_sum (h : d.Sound) {z : Sample → ℝ} {v m : Hy ℝ}
    (he : ledgerD.EqMod (d.avg z / d.dimension) v)
    (h₀ : 0 ≤ m) (hl : m ≤ Q 110) (hv : W1.Grow locPrice.v (v^2) ((m+1)^3)) :
    ∀ᶠ k in ShaAvArenaV2.NSA.base d.j, z k ≤ d.signal k * (d.size k)^2 / 10000 := by
  have hx := Sizes.upper h.1 h.2.1 h.2.2 he h₀ hl hv
  have hn : (10000 : Hy ℝ) = germ d.j (fun _ => (10000 : ℝ)) := by
    rw [germ_const]
    change (10000 : Hy ℝ) = stdHom 10000
    rw [map_ofNat]
  rw [avg, avg, width_power d 2, P751.gmul, hn, div_at, P751.gle] at hx
  filter_upwards [hx, count_pos d] with k hk hc
  rw [div_mul_eq_mul_div, div_right_comm] at hk
  exact (div_le_div_iff_of_pos_right hc).mp hk

theorem spacious (h : d.Sound) :
    ∀ᶠ k in ShaAvArenaV2.NSA.base d.j, 10^12 ≤ d.size k ∧ 0 < d.signal k := by
  have hw := Sizes.n_large
  have hn : (10 : Hy ℝ)^12 = germ d.j (fun _ => (10 : ℝ)^12) := by
    rw [germ_const]
    change (10 : Hy ℝ)^12 = stdHom ((10 : ℝ)^12)
    rw [map_pow, map_ofNat]
  rw [width_at d, hn, P751.gle] at hw
  have hs := h.2.1
  rw [avg, show (0 : Hy ℝ) = germ d.j (fun _ => (0 : ℝ)) from GridLift.const_at d.j _] at hs
  filter_upwards [hw, (hyPred₂_iff (· < ·)).mp hs, count_pos d] with k hk hp hc
  exact ⟨hk, (div_pos_iff_of_pos_right hc).mp hp⟩

end Station
end ReefObstruction
end

noncomputable section
namespace ReefObstruction
open scoped Classical
open Filter Module
open Conjectures.Bsd
open ShaAvArenaV2.NSA ShaAvArenaV2.ShelfModel
open ShaInitialV2 W1.ScaleSeq W2 W2.ScaleExt
open ErXtrClean GermKit
open ErXtrClean.XTR (ledgerD locTier locPrice)
open R12EngineLift (Flag)
open W3.XTR (Tape Packet Menu hpermApply)
open BoardTransfer

namespace Station

variable {U R : Obj.{0}} [HFinite U] [HFinite R]
  {W : (P751.carrier ledgerD).Obj} {X : HFinset U → Tape U R → Flag W}
  (d : Station U R W X)

theorem read_column (i : ∀ k, d.A k) (x y : ∀ k, d.Records k)
    (h : ∀ᶠ k in ShaAvArenaV2.NSA.base d.j, ∀ r, x k r (i k) = y k r (i k)) :
    ∀ᶠ k in ShaAvArenaV2.NSA.base d.j, d.cells k {i k} (x k) = d.cells k {i k} (y k) := by
  let z := pack d.ha i
  let u := pack (tape_token d.ha d.hb) x
  let v := pack (tape_token d.ha d.hb) y
  have hz : payload z = pay d.j i := payPack _ _
  have hu : payload u = pay d.j x := payPack _ _
  have hv : payload v = pay d.j y := payPack _ _
  have eq := d.loc.reads (ErXtrClean.XTR.oneSet z) u v
    (reads_of_column d.ha d.hb hz hu hv h)
  obtain ⟨a, ha, hx⟩ := d.present (Reidx.ident d.j) _ u _ x (one_pay hz) hu
  obtain ⟨b, hb, hy⟩ := d.present (Reidx.ident d.j) _ v _ y (one_pay hz) hv
  exact germ_eq.mp (hx.symm.trans ((d.reading.congr (ha.trans (eq.trans hb.symm))).trans hy))

theorem rename_pay (i : ∀ k, d.A k) (q : ∀ k, Equiv.Perm (d.A k)) :
    ∃ (z : U) (p : HPerm U),
      payload (ErXtrClean.XTR.oneSet z) = pay d.j (fun k => ({i k} : Finset (d.A k))) ∧
      payload (ErXtrClean.XTR.himage p (ErXtrClean.XTR.oneSet z)) =
        pay d.j (fun k => ({q k (i k)} : Finset (d.A k))) ∧
      payload (ErXtrClean.XTR.align (R:=R) (ErXtrClean.XTR.sew p)) =
        pay d.j (fun k => permute (R:=d.B k) (q k)) := by
  let z := pack d.ha i
  let p := pack (permTok d.ha) q
  have hz : payload z = pay d.j i := payPack _ _
  have hp : payload p = pay d.j q := payPack _ _
  refine ⟨z, p, one_pay hz, ?_, permute_pay d.ha d.hb hp⟩
  rw [himage_one]
  exact one_pay (ErXtrClean.XTR.permPay hp hz)

end Station
end ReefObstruction
end

noncomputable section
namespace ReefObstruction
open scoped Classical
open Module

open Filter Module
open Conjectures.Bsd
open ShaAvArenaV2.NSA ShaAvArenaV2.ShelfModel
open ShaInitialV2 W1.ScaleSeq W2 W2.ScaleExt
open ErXtrClean GermKit
open ErXtrClean.XTR (ledgerD locTier locPrice)
open R12EngineLift (Flag)
open W3.XTR (Tape Packet Menu hpermApply)
open BoardTransfer

namespace Station

variable {U R : Obj.{0}} [HFinite U] [HFinite R]
  {W : (P751.carrier ledgerD).Obj} {X : HFinset U → Tape U R → Flag W}
  (d : Station U R W X)

theorem row_at {S : HFinset U} {Z : ∀ k, Finset (d.A k)} (e : payload S = pay d.j Z) :
    d.reading.RowAt (BoardTransfer.tape_token d.ha d.hb) (X S) (fun k => d.cells k (Z k)) := by
  intro i q v hi
  exact d.present q S i (fun k => Z (q k)) v (payAt e q) hi

theorem empty_at :
    d.reading.RowAt (BoardTransfer.tape_token d.ha d.hb)
      (X (ErXtrClean.XTR.emptySet U)) (fun k _ => (d.s k).zero) :=
  (d.row_at (BoardTransfer.empty_pay d.ha)).zero d.surface d.loc.zero

end Station

end ReefObstruction

end

noncomputable section
namespace ReefObstruction
open scoped Classical
open Module

variable {n : ℕ}

open Filter Module
open Conjectures.Bsd
open ShaAvArenaV2.NSA ShaAvArenaV2.ShelfModel
open ShaInitialV2 W1.ScaleSeq W2 W2.ScaleExt
open ErXtrClean GermKit
open ErXtrClean.XTR (ledgerD locTier locPrice)
open R12EngineLift (Flag)
open W3.XTR (Tape Packet Menu hpermApply)
open BoardTransfer

namespace Station

variable {U R : Obj.{0}} [HFinite U] [HFinite R]
  {W : (P751.carrier ledgerD).Obj} {X : HFinset U → Tape U R → Flag W}
  (d : Station U R W X)

open ShaAvArenaV2
open ErXtrClean.XTR (emptySet oneSet align sew himage permPay)
open ErXtrClean.XTR.Player (real_nat_nn real_le_iff)
open ErXtrClean.XTR.Reef (tape_finite tape_inhabited)


theorem count_limit {S : HFinset U} {a : ∀ k, Finset (d.A k)} (ha : payload S = pay d.j a) :
    hnatToReal (HFinset.card S) ≤ Q 110 := by
  rw [← d.width,real_le_iff,cardAt d.ha,ErXtrClean.XTR.cardPay d.ha ha]
  apply (hyPred₂_iff (· ≤ ·)).mpr
  filter_upwards [(finiteAt d.ha).mp (inferInstance : HFinite U).out] with k hk
  let _ := Fintype.ofFinite (d.A k)
  rw [Nat.card_eq_fintype_card]
  exact Finset.card_le_univ _

theorem column_height {S : HFinset U} {a : ∀ k, Finset (d.A k)}
    (ha : payload S = pay d.j a) :
    ledgerD.EqMod (d.avg (fun k => ∑' x, (d.s k).d2 (d.cells k (a k) x) (d.s k).zero)
      / d.dimension)
      (ravg (fun x => (X S x).d (X (emptySet U) x) ^ 2) / W.dim).val := by
  let _ := tape_finite U R
  let _ := tape_inhabited U R
  exact MeanLift.div
    (d.reading.pairavg Surface.d2_nonneg (tape_token d.ha d.hb) d.surface
      (d.row_at ha) d.empty_at)
    (d.reading.dim_at d.surface) d.loc.large

theorem displacement {S T : HFinset U} {a b : ∀ k, Finset (d.A k)}
    {p : HPerm (Tape U R)} {m : ∀ k, Equiv.Perm (d.Records k)}
    (ha : payload S = pay d.j a) (hb : payload T = pay d.j b) (hp : payload p = pay d.j m) :
    ledgerD.EqMod (d.avg (fun k =>
      ∑' x, (d.s k).d2 (d.cells k (a k) x) (d.cells k (b k) (m k x))) / d.dimension)
      (ravg (fun x => (X S x).d (X T (hpermApply p x)) ^ 2) / W.dim).val := by
  let _ := tape_finite U R
  let _ := tape_inhabited U R
  have hy := (d.row_at hb).pull (tape_token d.ha d.hb) (hpermApply p)
    (fun k x => m k x) (fun i q v hi => permPay (payAt hp q) hi)
  exact MeanLift.div
    (d.reading.pairavg Surface.d2_nonneg (tape_token d.ha d.hb) d.surface (d.row_at ha) hy)
    (d.reading.dim_at d.surface) d.loc.large

theorem quad_height {S T V : HFinset U} {a b c : ∀ k, Finset (d.A k)}
    (ha : payload S = pay d.j a) (hb : payload T = pay d.j b) (hc : payload V = pay d.j c) :
    ledgerD.EqMod (d.avg (fun k => ∑' x, (d.s k).quad (d.s k).zero (d.cells k (a k) x)
      (d.cells k (b k) x) (d.cells k (c k) x)) / d.dimension)
      (ravg (fun x => (X (emptySet U) x).quadGap (X S x) (X T x) (X V x)) / W.dim).val := by
  let _ := tape_finite U R
  let _ := tape_inhabited U R
  exact MeanLift.div
    (d.reading.quadavg Surface.d2_nonneg (tape_token d.ha d.hb) d.surface d.empty_at
      (d.row_at ha) (d.row_at hb) (d.row_at hc))
    (d.reading.dim_at d.surface) d.loc.large

end Station

end ReefObstruction
end

noncomputable section
namespace ReefObstruction
open scoped Classical
open Module

variable {n : ℕ}

open Filter Module
open Conjectures.Bsd
open ShaAvArenaV2.NSA ShaAvArenaV2.ShelfModel
open ShaInitialV2 W1.ScaleSeq W2 W2.ScaleExt
open ErXtrClean GermKit
open ErXtrClean.XTR (ledgerD locTier locPrice)
open R12EngineLift (Flag)
open W3.XTR (Tape Packet Menu hpermApply)
open BoardTransfer

namespace Station

variable {U R : Obj.{0}} [HFinite U] [HFinite R]
  {W : (P751.carrier ledgerD).Obj} {X : HFinset U → Tape U R → Flag W}
  (d : Station U R W X)

open ShaAvArenaV2
open ErXtrClean.XTR (emptySet oneSet align sew himage permPay)
open ErXtrClean.XTR.Player (real_nat_nn real_le_iff)
open ErXtrClean.XTR.Reef (tape_finite tape_inhabited)


/-- The three comparison laws and the size bound pass to the same stage. -/
theorem transfer (h : d.Sound) : d.Measurements := by
  refine ⟨d.spacious h, d.read_column, ?_, ?_, ?_, ?_⟩
  · intro a
    let A := pack (finsetTok d.ha) a
    have ha : payload A = pay d.j a := payPack _ _
    exact d.upper_sum h (d.column_height ha) (real_nat_nn _) (d.count_limit ha) (d.loc.growth A)
  · intro i q
    obtain ⟨u,p,ha,hb,hp⟩ := d.rename_pay i q
    exact d.small_sum h (d.displacement ha hb hp) (d.loc.perm (oneSet u) p)
  · intro p hp
    have ha := TrioLift.pair_pay d.ha d.slots
    have hb := TrioLift.align_pay d.ha d.slots d.hb p
    exact d.small_sum h (d.displacement ha ha hb) (d.loc.gate _ _
      (TrioLift.gate_mem d.ha d.slots p) (TrioLift.pure_pair d.ha d.slots hp))
  · intro a b hab
    let A := pack (finsetTok d.ha) a
    let B := pack (finsetTok d.ha) b
    let C := pack (finsetTok d.ha) (fun k => a k ∪ b k)
    have ha : payload A = pay d.j a := payPack _ _
    have hb : payload B = pay d.j b := payPack _ _
    have hc : payload C = pay d.j (fun k => a k ∪ b k) := payPack _ _
    exact d.small_sum h (d.quad_height ha hc hb) (d.loc.flat (rect_union d.ha ha hb hc hab))

end Station

end ReefObstruction
end

noncomputable section
namespace ReefObstruction
open scoped Classical
open Module

open Filter Module
open Conjectures.Bsd
open ShaAvArenaV2.NSA ShaAvArenaV2.ShelfModel
open ShaInitialV2 W1.ScaleSeq W2 W2.ScaleExt
open ErXtrClean GermKit
open ErXtrClean.XTR (ledgerD locTier locPrice)
open R12EngineLift (Flag)
open W3.XTR (Tape Packet Menu hpermApply)
open BoardTransfer

namespace Station

variable {U R : Obj.{0}} [HFinite U] [HFinite R]
  {W : (P751.carrier ledgerD).Obj} {X : HFinset U → Tape U R → Flag W}
  (d : Station U R W X)

theorem dimension_pos : 0 < d.dimension := by
  have hd : 0 ≤ d.dimension := by
    rw [dimension, show (0 : Hy ℝ) = germ d.j (fun _ => 0) from GridLift.const_at d.j _,
      P751.gle]
    filter_upwards [d.fits] with k hk
    change 0 ≤ (Module.finrank ℚ (d.s k).hi.val : ℝ) - Module.finrank ℚ (d.s k).lo.val
    exact sub_nonneg.mpr (Nat.cast_le.mpr (Submodule.finrank_mono hk.1.1))
  refine lt_of_le_of_ne hd ?_
  intro he
  have hn : ¬ ledgerD.Tiny d.dimension :=
    MeanLift.not_tiny (d.reading.dim_at d.surface) d.loc.large
  exact hn (he ▸ ErXtrClean.XTR.Reef.tiny_zero ledgerD)

theorem positive : d.Sound := by
  let _ : HFinite (Tape U R) := ErXtrClean.XTR.Reef.tape_finite U R
  let _ : Nonempty (Tape U R) := ErXtrClean.XTR.Reef.tape_inhabited U R
  let i : U := pack d.ha (fun k => (d.slots k).a)
  have hi : payload i = pay d.j (fun k => (d.slots k).a) := payPack _ _
  have row := d.row_at (BoardTransfer.one_pay hi)
  have hm := d.reading.pairavg (@Surface.d2_nonneg) (tape_token d.ha d.hb)
    d.surface row d.empty_at
  have hs : 0 ≤ d.avg d.signal := by
    rw [avg, show (0 : Hy ℝ) = germ d.j (fun _ => 0) from GridLift.const_at d.j _,
      P751.gle]
    filter_upwards [d.fits] with k hk
    exact div_nonneg (tsum_nonneg fun x =>
      Surface.d2_nonneg hk.1 (hk.2 {(d.slots k).a} x) (Surface.fits_zero hk.1))
      (Nat.cast_nonneg _)
  have he := MeanLift.div hm (d.reading.dim_at d.surface) d.loc.large
  exact ⟨d.dimension_pos, Sizes.signal d.dimension_pos hs he (d.loc.signal i)⟩

end Station

end ReefObstruction

end

noncomputable section
namespace ReefObstruction

open scoped Classical RealInnerProductSpace
open Module

variable {n : ℕ}

open Filter Module
open Conjectures.Bsd
open ShaAvArenaV2.NSA ShaAvArenaV2.ShelfModel
open ShaInitialV2 W1.ScaleSeq W2 W2.ScaleExt
open ErXtrClean GermKit
open ErXtrClean.XTR (ledgerD locTier locPrice)
open R12EngineLift (Flag)
open W3.XTR (Tape Packet Menu hpermApply)
open BoardTransfer

namespace Station
open ShaAvArenaV2

/-- Choose a bad coordinate whenever one exists, with a fallback elsewhere. -/
theorem universally {j : Stage} {A : Sample → Type} {P : ∀ k, A k → Prop}
    (ex : ∀ k, Nonempty (A k))
    (h : ∀ x : (∀ k, A k), ∀ᶠ k in NSA.base j, P k (x k)) :
    ∀ᶠ k in NSA.base j, ∀ x, P k x := by
  have witness (k : Sample) : ∃ a : A k, P k a → ∀ x, P k x := by
    by_cases all : ∀ x, P k x
    · exact ⟨Classical.choice (ex k), fun _ => all⟩
    obtain ⟨a, ha⟩ := not_forall.mp all
    exact ⟨a, fun hp => (ha hp).elim⟩
  choose x hx using witness
  exact (h x).mono hx

theorem implications {j : Stage} {A : Sample → Type} {P Q : ∀ k, A k → Prop}
    (ex : ∀ k, Nonempty (A k))
    (h : ∀ x : (∀ k, A k), (∀ᶠ k in NSA.base j, P k (x k)) →
      ∀ᶠ k in NSA.base j, Q k (x k)) :
    ∀ᶠ k in NSA.base j, ∀ x, P k x → Q k x := by
  apply universally ex
  intro x
  by_cases hp : ∀ᶠ k in NSA.base j, P k (x k)
  · exact (h x hp).mono fun _ hq _ => hq
  · have hn : ∀ᶠ k in NSA.base j, ¬ P k (x k) := Ultrafilter.eventually_not.mpr hp
    exact hn.mono fun _ hk hv => (hk hv).elim

variable {U R : Obj.{0}} [fu : HFinite U] [fr : HFinite R]
  {W : (P751.carrier ledgerD).Obj} {X : HFinset U → Tape U R → Flag W}

theorem impossible (d : Station U R W X) (h : d.Measurements) : False := by
  have read := implications (j := d.j)
    (A := fun k => d.A k × d.Records k × d.Records k)
    (P := fun _ a => ∀ r, a.2.1 r a.1 = a.2.2 r a.1)
    (Q := fun k a => d.cells k {a.1} a.2.1 = d.cells k {a.1} a.2.2)
    (fun k => ⟨(d.slots k).a, fun _ _ => false, fun _ _ => false⟩)
    (fun a => h.read (fun k => (a k).1) (fun k => (a k).2.1) (fun k => (a k).2.2))
  have upper := universally (j := d.j) (A := fun k => Finset (d.A k))
    (P := fun k a => (∑' x, (d.s k).d2 (d.cells k a x) (d.s k).zero) ≤
      d.signal k * d.size k^2 / 10000)
    (fun _ => ⟨∅⟩) h.upper
  have rename := universally (j := d.j) (A := fun k => d.A k × Equiv.Perm (d.A k))
    (P := fun k a => (∑' x, (d.s k).d2 (d.cells k {a.1} x)
      (d.cells k {a.2 a.1} (permute a.2 x))) ≤ d.signal k / d.size k^20)
    (fun k => ⟨(d.slots k).a, Equiv.refl _⟩)
    (fun a => h.rename (fun k => (a k).1) (fun k => (a k).2))
  have shear : ∀ᶠ k in NSA.base d.j, ∀ p : Equiv.Perm Trio, Trio.OnPair p →
      (∑' x, (d.s k).d2 (d.cells k (d.slots k).pair x)
        (d.cells k (d.slots k).pair ((d.slots k).onTape p x))) ≤ d.signal k / d.size k^20 := by
    apply eventually_all.mpr
    intro p
    by_cases hp : Trio.OnPair p
    · exact (h.shear p hp).mono fun _ e _ => e
    · exact Eventually.of_forall fun _ e => (hp e).elim
  have rect := implications (j := d.j) (A := fun k => Finset (d.A k) × Finset (d.A k))
    (P := fun _ a => Disjoint a.1 a.2)
    (Q := fun k a => (∑' x, (d.s k).quad (d.s k).zero (d.cells k a.1 x)
      (d.cells k (a.1 ∪ a.2) x) (d.cells k a.2 x)) ≤ d.signal k / d.size k^20)
    (fun _ => ⟨∅, ∅⟩) (fun a => h.rectangles (fun k => (a k).1) (fun k => (a k).2))
  have bad : ∀ᶠ k in NSA.base d.j, False := by
    filter_upwards [(finiteAt d.ha).mp fu.out, (finiteAt d.hb).mp fr.out,
      d.fits, h.spacious, read, upper, rename, shear, rect]
      with k hkA hkB fit sizeAt rd up rn sh rt
    exact Surface.no_board fit.1 (d.slots k) (d.cells k) fit.2
      (N := d.size k) (M := d.signal k)
      ⟨rfl, sizeAt.1, sizeAt.2, fun i x y => rd (i, x, y), rfl, up,
        fun i p => rn (i, p), sh, fun a b => rt (a, b)⟩
  exact bad.exists.choose_spec

end Station

end ReefObstruction
end

noncomputable section
namespace ReefObstruction
open scoped Classical
open Filter Module
open Conjectures.Bsd
open ShaAvArenaV2.NSA ShaAvArenaV2.ShelfModel
open ShaInitialV2 W1.ScaleSeq W2 W2.ScaleExt
open ErXtrClean GermKit
open ErXtrClean.XTR (ledgerD locTier locPrice)
open R12EngineLift (Flag)
open W3.XTR (Tape Packet Menu hpermApply)
open BoardTransfer

namespace Station

private theorem column_slots {U : Obj.{0}} (width : hnatToReal (hcard U) = Q 110) :
    ∃ (j : Stage) (A : Sample → Type), U.token = g j A ∧ Nonempty (∀ k, Slots (A k)) := by
  obtain ⟨j, A, ha⟩ := obj_single_tok U
  have bound : (1 : Hy ℝ) + 1 + 1 ≤ hnatToReal (hcard U) := by
    rw [width]
    exact le_trans (by norm_num) Sizes.n_large
  have one : (1 : Hy ℝ) = germ j (fun _ => 1) := (germ_const j _).symm
  rw [cardAt ha, hnatToReal, hyMap_germ, one, P751.gadd, P751.gadd, P751.gle] at bound
  have large : ∀ᶠ k in ShaAvArenaV2.NSA.base j, 3 ≤ Nat.card (A k) := by
    filter_upwards [bound] with k hk
    change (1 : ℝ) + 1 + 1 ≤ (Nat.card (A k) : ℝ) at hk
    norm_num at hk
    exact_mod_cast hk
  obtain ⟨r, _, hr⟩ := reindex_of_eventually large
  exact ⟨r.stage, _, atStage ha r, ⟨fun k => Classical.choice (Slots.of_card (hr k))⟩⟩

private theorem station_of_located {U R : Obj.{0}} [HFinite U] [HFinite R]
    {W : (P751.carrier ledgerD).Obj} {X : HFinset U → Tape U R → Flag W}
    {j : Stage} {A : Sample → Type} (ha : U.token = g j A) (slots : ∀ k, Slots (A k))
    (width : hnatToReal (hcard U) = Q 110)
    (row : hnatToReal (hcard R) ≤ ErXtrClean.XTR.rowCap)
    (loc : R12EngineLift.XTR.Located ledgerD locPrice locTier ErXtrClean.XTR.LocStep W
      (TrioLift.menu ha slots) X) : Nonempty (Station U R W X) := by
  have small : locTier.Mod (hnatToReal (hcard U)) := width.symm ▸ Sizes.n_ok
  let _ := subset_testable small
  let _ := tape_testable small row
  obtain ⟨r, B, hb, hm⟩ := TrioLift.with_rows ha slots R
  have ar := atStage ha r
  obtain ⟨v, s, cells, book, reading, surface, fits, present⟩ :=
    field_table (I:=HFinset U) (J:=Tape U R) X loc.legal_X (finsetTok ar) (tape_token ar hb)
  have hmenu := hm.trans (TrioLift.menu_reindex ar (fun k => slots (r k)) v)
  rw [hmenu] at loc
  exact ⟨⟨v.stage, _, _, atStage ar v, atStage hb v, width, fun k => slots (r (v k)),
    loc, s, cells, book, reading, surface, fits, present⟩⟩

theorem exists_station (h : R12ArenaStation.XtrReefRoutedTask) :
    ∃ (U R : Obj.{0}) (_ : HFinite U) (_ : HFinite R) (W : (P751.carrier ledgerD).Obj)
      (X : HFinset U → Tape U R → Flag W), Nonempty (Station U R W X) := by
  let _ := P751.laws ledgerD
  have dim := P751.axis_dim ledgerD
  have routed := h (C:=P751.carrier ledgerD) (P751.axis ledgerD) dim
    (R12ArenaStation.scale_le_refl ledgerD)
  have produces := R12EngineLift.XTR.Reef.produces_of_routed dim routed
  let U := HFin (QN 110)
  let hu : HFinite U := ErXtrClean.XTR.Player.finite_fin _
  have width : hnatToReal (hcard U) = Q 110 := by
    rw [ErXtrClean.XTR.Player.card_fin]
  obtain ⟨j, A, ha, ⟨slots⟩⟩ := column_slots width
  obtain ⟨W, R, hr, X, _, row, loc⟩ :=
    produces U columns_small_110 (TrioLift.menu ha slots) (TrioLift.menu_cost ha slots)
  exact ⟨U, R, hu, hr, W, X, station_of_located ha slots width row loc⟩

end Station
end ReefObstruction
end

noncomputable section
namespace ReefObstruction
open scoped Classical
open Module

variable {n : ℕ}

open Conjectures.Bsd

theorem no_routed_reef : ¬ R12ArenaStation.XtrReefRoutedTask := by
  intro h
  obtain ⟨U,R,hu,hr,W,X,⟨d⟩⟩ := Station.exists_station h
  exact d.impossible (d.transfer d.positive)

end ReefObstruction
end
