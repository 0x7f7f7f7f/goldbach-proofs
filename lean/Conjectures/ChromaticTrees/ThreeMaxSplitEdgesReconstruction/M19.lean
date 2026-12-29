import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M02
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M15
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M16
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M17
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M18

noncomputable section

-- === StanleyM3.HighCol.Nondivisibility ===
section
/-! Nondivisibility of the first ordinary difference inside a single class.
The proof follows matched large children down to the edge of size r. Below
that edge the strict weight bound on the differentiated omitted polynomial
gives the contradiction at two separate weights of the varying segment. -/
namespace StanleyM3.HighCol
open Polynomial RTree M3 StanleyM3.Path
open MvPolynomial (pderiv pderiv_mul)
variable {d i j r n a h : ℕ} {F G H J L : R} {x y z u v w : RTree}

theorem Trace.impossible (ht : Trace d h L J x y)
    (hd : 0 < d) (hdr : d < r) (hh : 0 < h) (hL : Shape d r L)
    (hJ : J ≠ 0) (hs : x.order ≤ r+d) : False := by
  induction x using RTree.induction generalizing y with
  | h s ih =>
    obtain ⟨u, v, z, w, he, rfl, ho, hz, hu, hu'⟩ := ht.pair hd hdr hh hL hJ hs
    have hc : z ∈ s := by
      rw [← children_node s, he, children_link]
      exact Multiset.mem_cons_self ..
    have hl := child_lt (show z ∈ (node s).children from by simpa)
    rw [he] at ht
    rcases hz.eq_or_lt with h' | h'
    · exact ht.no_split hd hdr hL hJ h'.symm (ho.symm.trans h'.symm) hu' hu.symm
    exact ih z hc (ht.descend hd hdr hL h' hu' (hu.symm.trans_le hu') ho) (hl.le.trans hs)

theorem small_partial (hd : 0 < d) (ho : x.order = y.order) (hs : x.order ≤ r+d)
    (n : ℕ) : (wt (pderiv r (part d n (x.P-y.P)))).natDegree < d := by
  have hb := (part_degree_lt d n ho).trans_le hs
  suffices (wt (pderiv r (part d n (x.P-y.P)))).natDegree ≤ d-1 by omega
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  have e := Connected.pderiv_layer (part d n (x.P-y.P)) (i+r) r
  rw [ite_eq_left (by omega), Nat.add_sub_cancel,
    show layer (part d n (x.P-y.P)) (i+r) = 0 from
      coeff_eq_zero_of_natDegree_lt (hb.trans_le (by omega)), map_zero] at e
  exact e.symm

theorem leading_P (d : ℕ) (ho : x.order = y.order) (hne : x ≠ y) :
    ∃ h, Near d (h+1) x.P y.P ∧
      (entry d x - entry d y).trailingCoeff = part d (h+1) (x.P-y.P) ∧
      part d (h+1) (x.P-y.P) ≠ 0 := by
  let f := entry d x - entry d y
  have hn : f ≠ 0 := sub_ne_zero.mpr (mt (entry_injective ho).mp hne)
  have ht : f = cost d (x.Q-y.Q) := tail_diff ho d
  have hh := trailingCoeff_ne_zero.mpr hn
  have h0 : f.natTrailingDegree ≠ 0 := by
    intro he
    apply hh
    rw [trailingCoeff, he]
    simp [f, entry_zero]
  obtain ⟨h, hd⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have hq : Near d (h+1) x.Q y.Q := by
    intro i hi
    have hz := coeff_eq_zero_of_lt_natTrailingDegree (p := f) (n := i) (by omega)
    rw [ht, map_sub, coeff_sub, sub_eq_zero] at hz
    exact hz
  have hp := hq.toP ho
  have he : f.trailingCoeff = part d (h+1) (x.P-y.P) := by
    rw [trailingCoeff, hd, ht]
    exact hp.leading_Q ho
  exact ⟨h, hp, he, he.symm.trans_ne hh⟩

theorem nondivisibility (hd : 0 < d) (hdr : d < r) (hL : Shape d r L)
    (ho : x.order = y.order) (hs : x.order ≤ r+d)
    (hc : number x r = number y r) (hne : x ≠ y) :
    ¬ L ∣ (entry d x - entry d y).trailingCoeff := by
  intro hdiv
  obtain ⟨h, hp, he, hn⟩ := leading_P d ho hne
  rw [he] at hdiv
  let J := pderiv r (part d (h+1) (x.P-y.P))
  have hj : ∀ i, d ≤ i → pderiv i J = 0 :=
    fun i hi => Connected.pderiv_of_degree ((small_partial hd ho hs _).trans_le hi)
  have hf := linear_factor hL.monic (hj r hdr.le) hdiv
  have hJ : J ≠ 0 := fun h => hn (hf.trans (mul_eq_zero_of_right L h))
  have hh : 0 < h := by
    by_contra! hh
    have h0 := Nat.eq_zero_of_le_zero hh
    apply hJ
    unfold J
    rw [h0, deriv_part hd hdr.le, map_sub, part_sub, deriv_P_const, deriv_P_const, hc, sub_self]
  have ht : Trace d h L J x y := by
    refine ⟨ho, hp, ?_⟩
    intro i hi
    change part d (h+1) (x.P-y.P) = L * J at hf
    rw [hf, pderiv_mul, hj i hi, mul_zero, add_zero]
  exact ht.impossible hd hdr hh hL hJ hs

end StanleyM3.HighCol
end

-- === StanleyM3.HighCol.Binary ===
section
/-! Presence and absence of an r-descendant are the only classes for
2r > a. Both are extremal, with opposite orientations of the same shape. -/
namespace StanleyM3.HighCol
open Polynomial RTree StanleyM3.Path
open M3 (Common)
open scoped Classical
variable {d i r a b m s : ℕ} {t l h u v : Multiset RTree} {x y : RTree} {P Q : R}

def Outside (t : Multiset RTree) (d r : ℕ) : Prop :=
  ∀ i, i < d ∨ r < i → Common t (fun x => number x i)

def signed (b : ℕ) (P : R) := if b = 0 then P else -P

theorem signed_assoc (b : ℕ) (P : R) : Associated P (signed b P) := by
  unfold signed
  split
  · exact Associated.refl _
  exact ⟨-1, by simp⟩

theorem signed_dvd (b : ℕ) : signed b P ∣ Q ↔ P ∣ Q :=
  (signed_assoc b P).symm.dvd_iff_dvd_left

theorem signed_injective (b : ℕ) : Function.Injective (signed b) := by
  intro P Q h
  by_cases hb : b = 0 <;> simpa [signed, hb] using h

theorem between_shape (hd : 0 < d) (hdr : d < r) (ha : ∀ z ∈ t, z.order = r+d)
    (hc : Outside t d r)
    (hp : Between (entry d) t (fun x => number x r = b) (fun _ => 1) P) :
    Shape d r (signed b P) := by
  obtain ⟨x, hx, y, hy, hx', hy', rfl⟩ := hp
  have hxo := ha x hx
  have hyo := ha y hy
  have h₁ := at_most_one (x := x) (j := r) (by omega)
  have h₂ := at_most_one (x := y) (j := r) (by omega)
  change number x r = b at hx'
  change number y r ≠ b at hy'
  have he : form (entry d) (fun _ => 1) x y = lin d y - lin d x := by
    rw [form, inv_one, map_one, one_mul]
    rfl
  rw [he, signed]
  split
  · exact shape hd hdr (hyo.trans hxo.symm) (by omega) (by omega) (by omega)
      (fun i hi => hc i hi y hy x hx)
  rw [neg_sub]
  exact shape hd hdr (hxo.trans hyo.symm) (by omega) (by omega) (by omega)
    (fun i hi => hc i hi x hx y hy)

theorem binary (hd : 0 < d) (hdr : d < r) (ha : ∀ z ∈ t, z.order = r+d)
    (hc : Outside t d r) (b : ℕ) :
    Extremal (entry d) t (fun x => number x r = b) (fun _ => 1) := by
  refine ⟨fun x _ y _ => by rw [entry_zero, entry_zero], fun _ _ _ => one_pos, ?_, ?_, ?_⟩
  · intro P hp
    exact (signed_assoc b P).prime_iff.mpr
      (linear_prime (between_shape hd hdr ha hc hp).monic)
  · intro P Q hp hq he
    apply signed_injective b
    have hs : signed b P ∣ signed b Q :=
      (signed_dvd b).mpr (dvd_trans he (signed_assoc b Q).dvd)
    exact (linear_unique (between_shape hd hdr ha hc hp).monic
      (between_shape hd hdr ha hc hq).monic hs).symm
  intro P hp x hx y hy h1 h2 he hdiv
  exact nondivisibility hd hdr (between_shape hd hdr ha hc hp)
    ((ha y hy).trans (ha x hx).symm) (ha y hy).le (h2.trans h1.symm)
    (fun e => he (congrArg _ e)) ((signed_dvd b).mpr hdiv)

theorem entry_rows (q : M3.Pair a m s l h u v) (d : ℕ) :
    ∃ w, Rows (entry d) l h w ∧ Rows (entry d) h l w := by
  apply rows_of_pair q (graded d) (b := 1)
  · intro x hx y hy he
    have ho := (q.right y hy).trans (q.left x hx).symm
    exact q.separate hx hy ((entry_injective (d := d) ho).mp he).symm
  · simp [layer]
  · exact fun _ _ => entry_zero .. 

end StanleyM3.HighCol
end

-- === StanleyM3.Path.Main ===
section
/-! Entry points for the single-edge table, common positions, and the
comparison of two varying upper trees after their last common position. -/
namespace StanleyM3.Path
open RTree M3 HFT.High

variable {t : Multiset RTree} {x y : RTree} {a i j k : ℕ}

/-- The table hypothesis of the common positions corollary. -/
def Table (t : Multiset RTree) (a : ℕ) : Prop :=
  ∀ j, 0 < j → j < a → Common t (fun x => number x j)

theorem number_at_zero (x : RTree) : number x 0 = 0 := by
  by_contra! h
  obtain ⟨y, _, he⟩ := number_pos.mp (Nat.pos_of_ne_zero h)
  exact y.order_pos.ne' he

theorem Table.linear (h : Table t a) (hk : k < a) :
    Common t (fun x => (layer x.P k).coeff (Finsupp.single k 1)) := by
  intro x hx y hy
  apply common_layer_number
  by_cases h0 : k = 0
  · rw [h0, number_at_zero, number_at_zero]
  exact h _ (Nat.pos_of_ne_zero h0) hk x hx y hy

theorem Table.present (h : Table t a) (ha : ∀ z ∈ t, z.order = a)
    (hj : 2*j < a) : Common t (fun x => Present x j) := by
  intro x hx y hy
  have hn (k : ℕ) (hk : 0 < k) (hl : k < x.order) :=
    h k hk (hl.trans_eq (ha x hx)) x hx y hy
  exact propext ((positions ((ha x hx).trans (ha y hy).symm) hn).1 j
    (hj.trans_eq (ha x hx).symm))

theorem Table.consecutive (h : Table t a) (ha : ∀ z ∈ t, z.order = a)
    (hj : 2*j < a) (hx : x ∈ t) (hy : y ∈ t) (hc : Consecutive x i j) :
    Consecutive y i j := by
  obtain ⟨hi, hp, hij, hn⟩ := hc
  have he (d : ℕ) (hd : d ≤ j) : Present x d = Present y d :=
    h.present ha (by omega) x hx y hy
  exact ⟨he _ hij.le ▸ hi, he _ le_rfl ▸ hp, hij,
    fun d hd hd' => he _ hd'.le ▸ hn d hd hd'⟩

/-- Joint form of (correctpath) and (segfirst). It records the actual
segments, the leading difference before specialization, and a nonzero
specialized difference below the final possible layer. -/
theorem path (hp : SameThrough x y i) (hx : Consecutive x i j)
    (hy : Consecutive y i j) (hb : 2*j ≤ x.order) (hne : upper x j ≠ upper y j) :
    ∃ v w : RTree, v.order = j-i ∧ w.order = j-i ∧ v ≠ w ∧
      lower x i = link v (lower x j) ∧ lower y i = link w (lower y j) ∧
      product x i = product y i ∧ layer (product x i) 0 = 1 ∧
      Agree (j-i) (upper x j).P (product x i * v.P) ∧
      Agree (j-i) (upper y j).P (product x i * w.P) ∧
      (upper x j).P = returnMap (route x i) (j-i) v.P ∧
      (upper y j).P = returnMap (route x i) (j-i) w.P ∧
      (∃ k, 0 < k ∧ k < j-i ∧ Starts k (v.P-w.P) ∧
        Starts k ((upper x j).P-(upper y j).P) ∧
        layer ((upper x j).P-(upper y j).P) k = layer (v.P-w.P) k) ∧
      (∃ k, 0 < k ∧ k + 2 ≤ j-i ∧
        (∀ d < k, barR (layer ((upper x j).P-(upper y j).P) d) = 0) ∧
        barR (layer ((upper x j).P-(upper y j).P) k) ≠ 0) := by
  obtain ⟨v, w, hv, hw, hn, h1, h2, h3, h4⟩ := changing_segment hp hx hy hb hne
  have hij := hx.2.2.1
  refine ⟨v, w, hv, hw, hn, h3, h4, hp.product_eq le_rfl (by omega), product_zero .., ?_⟩
  rw [h1, h2]
  refine ⟨hv ▸ truncate_path _ _, hw ▸ truncate_path _ _, ?_, ?_, ?_, ?_⟩
  · rw [← hv, return_P]
  · rw [← hw, return_P]
  · rw [← hv]
    exact first_variation _ (hv.trans hw.symm) hn
  · obtain ⟨k, hk, hk', h0, hne', he⟩ := geometric_variation (route x i) (hv.trans hw.symm) hn
    exact ⟨k, hk, hk'.trans_eq hv, fun d hd => (h0 d hd).2, he.trans_ne hne'⟩

end StanleyM3.Path
end

-- === StanleyM3.Disjoint.Start ===
section
/-! The disjoint alternative at the first failure. We keep its initial
order k separate from the later varying positions. -/
namespace StanleyM3.Disjoint
open Polynomial RTree M3 StanleyM3.Path
open HFT.High
open scoped Classical

variable {a m s c k b i : ℕ} {l h u v : Multiset RTree} {x y : RTree}

structure Alpha (a m s c k : ℕ) (l h u v : Multiset RTree) : Prop
    extends Comparison a m s c l h u v where
  failure : Failure a (l+h) k
  table : Table (l+h) a
  disjoint : ∀ x ∈ l, ∀ y ∈ h, Path.code x k ≠ Path.code y k

/-- The t-polynomial after the geometric specialization pᵢ ↦ ξtⁱ.
Its coefficients lie in ℚ[ξ]. -/
def geom : R →+* ℚ[X][X] := (mapRingHom barR).comp wt.toRingHom

theorem geom_coeff (F : R) (j : ℕ) : (geom F).coeff j = barR (layer F j) := by
  change ((wt F).map barR).coeff _ = _
  rw [coeff_map]; rfl

theorem geom_p (j : ℕ) : geom (p j) = C X * X^j := by
  change (wt (p j)).map barR = _
  rw [wt_p,Polynomial.map_mul,Polynomial.map_C,bar_p,Polynomial.map_pow,Polynomial.map_X]

def lastSeg (b : ℕ) (x : RTree) := (route x b).getLastD x

theorem lastSeg_eq (hx : Consecutive x i b) (hb : i+b ≤ x.order) :
    route x b = route x i ++ [lastSeg b x] ∧ lower x i = link (lastSeg b x) (lower x b) ∧
    (lastSeg b x).order = b-i ∧ upper x b = plug (route x i) (lastSeg b x) := by
  obtain ⟨w,hr,hl,ho,ht⟩ := segment hx hb
  have he : lastSeg b x = w := by rw [lastSeg,hr,List.getLastD_concat]
  rw [he]
  exact ⟨hr,hl,ho,ht⟩

namespace Alpha
variable (q : Alpha a m s c k l h u v)
include q

theorem swap : Alpha a m s c k h l v u := by
  refine ⟨q.toComparison.swap,by rw [add_comm]; exact q.failure,
    by rw [add_comm]; exact q.table,?_⟩
  exact fun y hy x hx => (q.disjoint _ hx _ hy).symm

theorem positive : 0 < k := q.failure.positive
theorem half : 2*k < a := q.failure.half
theorem narrow : m*k < a := (q.room q.failure.pref).1.trans_lt q.gap_lt
theorem below (he : u ≠ v) : s < a-k := by
  have hm := q.failure.before.marks
  rw [Nat.sub_add_cancel q.positive] at hm
  exact q.active he q.positive q.failure.pref hm

theorem common (i : ℕ) (hi : i < k) : Common (l+h) (fun x => layer x.P i) :=
  q.failure.pref i hi

theorem varying : ¬Common (l+h) (fun x => Path.code x k) := by
  intro he
  obtain ⟨x,hx⟩ := q.exists_left
  obtain ⟨y,hy⟩ := q.swap.exists_left
  exact q.disjoint _ hx _ hy (he _ (by simp [hx]) _ (by simp [hy]))

theorem present (hx : x ∈ l+h) : Present x k := by
  by_contra hn
  have he (y) (hy : y ∈ l+h) : ¬Present y k := by
    rw [show Present y k = Present x k from q.table.present q.maximal q.half y hy x hx]
    exact hn
  exact q.varying fun y hy z hz => by simp [Path.code,he y hy,he z hz]

theorem first_cut : ∃ i, i < k ∧ ∀ x ∈ l+h, Consecutive x i k := by
  obtain ⟨x,hx⟩ := q.exists_left
  have hx' : x ∈ l+h := by simp [hx]
  obtain ⟨i,hi⟩ := previous (q.present hx') q.positive
  exact ⟨i,hi.2.2.1,fun _ hy => q.table.consecutive q.maximal q.half hx' hy hi⟩

theorem first_disjoint (hx : x ∈ l) (hy : y ∈ h) : lastSeg k x ≠ lastSeg k y := by
  have hx' : x ∈ l+h := by simp [hx]
  have hy' : y ∈ l+h := by simp [hy]
  obtain ⟨i,hi,hc⟩ := q.first_cut
  have hb := q.half
  have he := q.failure.before.upper.same hx' hy' ((q.left _ hx).trans (q.right _ hy).symm)
  have hr := he.route_eq (show i ≤ k-1 by omega) (by rw [q.left _ hx]; omega)
  intro hh
  apply q.disjoint x hx y hy
  rw [Path.code,Path.code,ite_eq_left (q.present hx'),ite_eq_left (q.present hy'),
    (lastSeg_eq (hc _ hx') (by rw [q.left _ hx]; omega)).2.2.2,
    (lastSeg_eq (hc _ hy') (by rw [q.right _ hy]; omega)).2.2.2,hr,hh]

end Alpha
end StanleyM3.Disjoint
end

-- === StanleyM3.Disjoint.Records ===
section
/-! Actual varying segments. The raw and geometric starting orders
are minima over all rows, with no pairing of the lists assumed. -/
namespace StanleyM3.Disjoint
open Polynomial RTree M3 StanleyM3.Path HFT.High
open scoped Classical
variable {a m s c k b i e : ℕ} {l h u v : Multiset RTree} {x y : RTree}

def origRow (b j : ℕ) (x : RTree) := layer (lastSeg b x).P j
def geoRow (b j : ℕ) (x : RTree) := barR (origRow b j x)

structure Record (q : Alpha a m s c k l h u v) where
  b : ℕ
  d : ℕ
  raw : ℕ
  geo : ℕ
  lower : k ≤ b
  half : 2*b < a
  size : d ≤ b
  cut : ∀ x ∈ l+h, Consecutive x (b-d) b
  vary : ¬ Common (l+h) (lastSeg b)
  raw_pos : 0 < raw
  raw_le : raw ≤ geo
  geo_le : geo + 2 ≤ d
  raw_common : ∀ j < raw, Common (l+h) (origRow b j)
  geo_common : ∀ j < geo, Common (l+h) (geoRow b j)
  raw_change : ¬ Common (l+h) (origRow b raw)
  geo_change : ¬ Common (l+h) (geoRow b geo)

variable {q : Alpha a m s c k l h u v}

namespace Record
variable (r : Record q)

abbrev seg := lastSeg r.b
abbrev α := origRow r.b r.raw
abbrev γ := geoRow r.b r.geo

def disjoint := ∀ x ∈ l, ∀ y ∈ h, r.seg x ≠ r.seg y
def matched := l.map r.seg = h.map r.seg ∧ (l.map r.seg).Nodup

def new (e : ℕ) (x : RTree) := upper (Path.lower x r.b) e

/-- The first new variation as seen inside the current descendant.
The global half-order condition at b+e is deliberately absent. -/
structure Next (e : ℕ) : Prop where
  pos : 0 < e
  bounded : e ≤ r.geo
  inner : 2*e < a-r.b
  before : ∀ j < e, Common (l+h) (fun x => Path.code (Path.lower x r.b) j)
  vary : ¬ Common (l+h) (fun x => Path.code (Path.lower x r.b) e)

theorem positive : 0 < r.geo := r.raw_pos.trans_le r.raw_le
theorem geo_lt : r.geo < r.d := by have := r.geo_le; omega
theorem raw_lt : r.raw < r.d := r.raw_le.trans_lt r.geo_lt
theorem b_pos : 0 < r.b := q.positive.trans_le r.lower
theorem present (hx : x ∈ l+h) : Present x r.b := (r.cut _ hx).2.1

theorem segment_eq (hx : x ∈ l+h) :
    route x r.b = route x (r.b-r.d) ++ [r.seg x] ∧
    Path.lower x (r.b-r.d) = link (r.seg x) (Path.lower x r.b) ∧
    (r.seg x).order = r.d ∧ upper x r.b = Path.plug (route x (r.b-r.d)) (r.seg x) := by
  have he := lastSeg_eq (r.cut _ hx) (by rw [q.maximal _ hx]; have := r.half; omega)
  rwa [Nat.sub_sub_self r.size] at he

theorem order (hx : x ∈ l+h) : (r.seg x).order = r.d := (r.segment_eq hx).2.2.1

theorem lower_order (hx : x ∈ l+h) : (Path.lower x r.b).order = a-r.b := by
  have he := (r.present hx).add_order.trans (q.maximal _ hx)
  omega

theorem raw_agree (hx : x ∈ l+h) (hy : y ∈ l+h) : Agree r.raw (r.seg x).P (r.seg y).P :=
  fun _ hj => r.raw_common _ hj _ hx _ hy

theorem geo_agree (hx : x ∈ l+h) (hy : y ∈ l+h) :
    X^r.geo ∣ geom ((r.seg x).P-(r.seg y).P) := by
  refine X_pow_dvd_iff.mpr fun j hj => ?_
  rw [geom_coeff,layer_sub,map_sub,sub_eq_zero]
  exact r.geo_common _ hj _ hx _ hy

theorem geo_diff (hx : x ∈ l+h) (hy : y ∈ l+h) (hn : r.seg x ≠ r.seg y) :
    ¬ X^(r.d-1) ∣ geom ((r.seg x).P-(r.seg y).P) := by
  intro he
  apply hn
  apply geometric_prefix ((r.order hx).trans (r.order hy).symm)
  intro j hj
  rw [← geom_coeff]
  exact X_pow_dvd_iff.mp he _ (by rwa [r.order hx] at hj)

end Record

/-- Earlier step lengths are bounded by the previous geometric order.
With strong = true the original order gives the sharper bound. -/
inductive Trail (q : Alpha a m s c k l h u v) (strong : Bool) : Record q → Prop
  | initial (r : Record q) (ht : r.b = k) : Trail q strong r
  | step {r t : Record q} (old : Trail q strong r) (adj : r.Next (t.b-r.b))
      (hs : strong = true → t.b-r.b ≤ r.raw) : Trail q strong t

theorem exists_record (q : Alpha a m s c k l h u v)
    (hk : k ≤ b) (hb : 2*b < a) (hi : i < b)
    (hc : ∀ x ∈ l+h, Consecutive x i b) (hv : ¬Common (l+h) (lastSeg b)) :
    ∃ r : Record q, r.b = b ∧ r.d = b-i := by
  have ho (x) (hx : x ∈ l+h) : (lastSeg b x).order = b-i :=
    (lastSeg_eq (hc x hx) (by rw [q.maximal _ hx]; omega)).2.2.1
  have hx : ∃ j, j < b-i-1 ∧ ¬Common (l+h) (geoRow b j) := by
    by_contra! hn
    apply hv
    intro x h₁ y h₂
    apply geometric_prefix ((ho x h₁).trans (ho y h₂).symm)
    intro j hj
    rw [layer_sub,map_sub,sub_eq_zero]
    exact hn j (by rwa [ho x h₁] at hj) x h₁ y h₂
  let g := Nat.find hx
  obtain ⟨hg,hg'⟩ := Nat.find_spec hx
  have hr : ∃ j, ¬Common (l+h) (origRow b j) := by
    refine ⟨g,?_⟩
    intro he
    exact hg' fun x h₁ y h₂ => congrArg barR (he _ h₁ _ h₂)
  let f := Nat.find hr
  have hfr : ¬Common (l+h) (origRow b f) := Nat.find_spec hr
  have hf : 0 < f := by
    by_contra! hn
    apply hfr
    intro x h₁ y h₂
    rw [origRow,origRow,Nat.eq_zero_of_le_zero hn,P_zero,P_zero]
  have hfg : f ≤ g := Nat.find_min' hr (fun he => hg' fun x h₁ y h₂ =>
    congrArg barR (he _ h₁ _ h₂))
  change g < b-i-1 at hg
  refine ⟨⟨b,b-i,f,g,hk,hb,by omega,by rw [Nat.sub_sub_self hi.le]; exact hc,
    hv,hf,hfg,by omega,?_,?_,hfr,hg'⟩,rfl,rfl⟩
  · exact fun j hj => not_not.mp (Nat.find_min hr hj)
  exact fun j hj => not_not.mp (fun he => Nat.find_min hx hj ⟨by omega,he⟩)

theorem Alpha.initial (q : Alpha a m s c k l h u v) :
    ∃ r : Record q, r.b = k ∧ r.disjoint := by
  obtain ⟨i,hi,hc⟩ := q.first_cut
  have he : ¬Common (l+h) (lastSeg k) := by
    obtain ⟨x,hx⟩ := q.exists_left
    obtain ⟨y,hy⟩ := q.swap.exists_left
    exact fun h => q.first_disjoint hx hy (h _ (by simp [hx]) _ (by simp [hy]))
  obtain ⟨r,hr,_⟩ := exists_record q le_rfl q.half hi hc he
  refine ⟨r,hr,?_⟩
  rw [Record.disjoint,Record.seg,hr]
  exact fun _ hx _ hy => q.first_disjoint hx hy

end StanleyM3.Disjoint
end

-- === StanleyM3.Disjoint.Adjacent ===
section
/-! Moving a record from the local descendant back to the original path.
Until the half-order bound is reestablished, only local routes are used. -/
namespace StanleyM3.Disjoint
open Polynomial RTree M3 StanleyM3.Path
open scoped Classical

variable {a m s c k b i j e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {q : Alpha a m s c k l h u v} {r t : Record q} {strong : Bool}

theorem local_present (hx : Present x b) (hb : b+(b+j) ≤ x.order) :
    Present (Path.lower x b) j ↔ Present x (b+j) := by
  constructor
  · intro h
    have he := prefix_present hx h.spec.2.symm
    rwa [h.spec.1] at he
  intro h
  obtain ⟨p,_,he,hp⟩ := nested_positions hx h (by omega) hb
  exact ⟨p,Path.lower x (b+j),by omega,he.symm⟩

theorem local_route (hx : Present x b) (hj : Present (Path.lower x b) j)
    (hb : 2*(b+j) ≤ x.order) :
    route x (b+j) = route x b ++ route (Path.lower x b) j ∧
    Path.lower x (b+j) = Path.lower (Path.lower x b) j := by
  exact identify hb (by rw [span_append,hx.spec.1,hj.spec.1])
    (by rw [plug_append,hj.spec.2,hx.spec.2])

theorem local_cut (hx : Present x b) (hc : Consecutive (Path.lower x b) i j)
    (hb : b+(b+j) ≤ x.order) : Consecutive x (b+i) (b+j) := by
  obtain ⟨hi,hj,hij,hn⟩ := hc
  refine ⟨(local_present hx (by omega)).mp hi,(local_present hx hb).mp hj,by omega,?_⟩
  intro t ht ht' hp
  exact hn (t-b) (by omega) (by omega) ((local_present hx (by omega)).mpr (by rwa
    [Nat.add_sub_of_le (by omega : b ≤ t)]))

theorem Record.ordered (hr : r.b < t.b) : t.d ≤ t.b-r.b := by
  obtain ⟨x,hx⟩ := q.exists_left
  have hx' : x ∈ l+h := by simp [hx]
  have ht := t.cut _ hx'
  have := t.size
  by_contra! he
  exact ht.2.2.2 r.b (by omega) hr (r.present hx')

namespace Record.Next
variable (n : r.Next e)
include n

theorem through (hx : x ∈ l+h) (hy : y ∈ l+h) :
    SameThrough (Path.lower x r.b) (Path.lower y r.b) (e-1) := by
  apply (sameThrough_iff ((r.lower_order hx).trans (r.lower_order hy).symm)).mpr
  exact fun j hj _ => n.before _ (by have := n.pos; omega) _ hx _ hy

theorem actual (hb : r.b+(r.b+e) ≤ a) (hx : x ∈ l+h) :
    Present (Path.lower x r.b) e := by
  by_contra hn
  have absent (y : RTree) (hy : y ∈ l+h) : ¬Present (Path.lower y r.b) e := by
    intro h
    have he := (local_present (r.present hy) (by rw [q.maximal _ hy]; exact hb)).mp h
    have hh := n.inner
    have h₀ : 0 < r.b+e := by have := n.pos; omega
    have hy' := (present_iff h₀).mp he
    rw [q.maximal _ hy] at hy'
    have hp : 0 < number x (x.order-(r.b+e)) := by
      rw [q.maximal _ hx]
      exact hy'.trans_eq (q.table (a-(r.b+e)) (by omega) (by omega) _ hy _ hx)
    exact hn ((local_present (r.present hx) (by rw [q.maximal _ hx]; exact hb)).mpr
      ((present_iff h₀).mpr hp))
  exact n.vary fun y hy z hz => by simp [Path.code,absent y hy,absent z hz]

theorem last (hb : r.b+(r.b+e) ≤ a) :
    ∃ i, i < e ∧ ∀ x ∈ l+h, Consecutive (Path.lower x r.b) i e := by
  obtain ⟨x,hx⟩ := q.exists_left
  have hx' : x ∈ l+h := by simp [hx]
  obtain ⟨i,hi⟩ := previous (n.actual hb hx') n.pos
  have he := hi.2.2.1
  refine ⟨i,he,fun y hy => ⟨((n.through hx' hy).present i (by omega)).mp hi.1,
    n.actual hb hy,he,?_⟩⟩
  exact fun j hj hj' h => hi.2.2.2 j hj hj' (((n.through hx' hy).present j (by omega)).mpr h)

end Record.Next

namespace Record.Next
variable (n : r.Next e)
include n

theorem new_eq (hb : 2*(r.b+e) < a) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    lastSeg (r.b+e) x = lastSeg (r.b+e) y ↔ r.new e x = r.new e y := by
  obtain ⟨i,hi,hc⟩ := n.last (by omega)
  have hh (z) (hz : z ∈ l+h) :
      r.new e z = Path.plug (route (Path.lower z r.b) i) (lastSeg (r.b+e) z) := by
    have ho := q.maximal _ hz
    have hr := (local_route (r.present hz) (hc _ hz).2.1 (by omega)).1
    have he := lastSeg_eq (hc _ hz) (by rw [r.lower_order hz]; omega)
    rw [Record.new,he.2.2.2,show lastSeg (r.b+e) z = (route z (r.b+e)).getLastD z from rfl,hr,he.1,← List.append_assoc,List.getLastD_concat]
  rw [hh x hx,hh y hy,(n.through hx hy).route_eq (by omega : i ≤ e-1)
    (by rw [r.lower_order hx]; omega)]
  exact (plug_injective _).eq_iff.symm

theorem extend (hb : 2*(r.b+e)<a) :
    ∃ t : Record q, t.b = r.b+e ∧ t.d ≤ e ∧
      ∀ x ∈ l+h, ∀ y ∈ l+h, t.seg x = t.seg y ↔ r.new e x = r.new e y := by
  obtain ⟨i,hi,hc⟩ := n.last (by omega)
  have hv : ¬Common (l+h) (lastSeg (r.b+e)) := by
    intro he
    apply n.vary
    intro x hx y hy
    have hp := n.actual (by omega) hx
    have hp' := n.actual (by omega) hy
    exact code_eq_iff.mpr ⟨iff_of_true hp hp',fun _ => (n.new_eq hb hx hy).mp (he _ hx _ hy)⟩
  have hc' (x) (hx : x ∈ l+h) : Consecutive x (r.b+i) (r.b+e) :=
    local_cut (r.present hx) (hc _ hx) (by rw [q.maximal _ hx]; omega)
  obtain ⟨t,ht,hd⟩ := exists_record q (r.lower.trans (Nat.le_add_right _ _)) hb
    (by omega : r.b+i < r.b+e) hc' hv
  refine ⟨t,ht,by omega,fun x hx y hy => ?_⟩
  rw [Record.seg,ht]
  exact n.new_eq hb hx hy

theorem trail (old : Trail q strong r) (ht : t.b = r.b+e)
    (hs : strong = true → e ≤ r.raw) : Trail q strong t := by
  have he : t.b-r.b = e := by omega
  exact .step old (by rw [he]; exact n) (by rw [he]; exact hs)

end Record.Next

namespace Trail
variable (tr : Trail q strong r)
include tr

theorem small : r.d ≤ k := by
  induction tr with
  | initial r he => exact r.size.trans_eq he
  | @step r t old adj hs ih =>
    have ht : r.b < t.b := by have := adj.pos; omega
    exact (Record.ordered ht).trans (adj.bounded.trans (r.geo_lt.le.trans ih))

theorem segment : r.b = k ∨ (r.d < k ∧ k + r.d ≤ r.b) := by
  induction tr with
  | initial r he => exact .inl he
  | @step r t old adj hs _ =>
    have ht : r.b < t.b := by have := adj.pos; omega
    have := Record.ordered ht
    have := adj.bounded
    have := r.geo_lt
    have := old.small
    have := r.lower
    exact .inr (by omega)

theorem geo_lt : r.geo < k := r.geo_lt.trans_le tr.small

end Trail


end StanleyM3.Disjoint
end

-- === StanleyM3.HighCol.Main ===
section
/-! The larger varying index, §2. The only input besides a centroid
comparison is constancy of the counts outside the candidate interval.
In particular the proof does not assume that any nonlinear layer is common. -/
namespace StanleyM3.HighCol
open RTree StanleyM3.Path
open M3 (Pair Comparison Common)
open scoped Classical

variable {a m s c d r k j : ℕ} {l h u v : Multiset RTree}

theorem outside_common (q : Pair a m s l h u v) (hd : 0 < d) (hdr : d < r) (ha : a = r+d)
    (hc : Outside (l+h) d r) : Common (l+h) (fun x => number x r) := by
  have ho (z : RTree) (hz : z ∈ l+h) : z.order = r+d := (q.maximal z hz).trans ha
  have lim (z : RTree) (hz : z ∈ l+h) : number z r ≤ 1 :=
    at_most_one (by rw [ho z hz]; omega)
  obtain ⟨w, hL, hR⟩ := entry_rows q d
  have hb (b : ℕ) := binary hd hdr ho hc b
  have hb' (b : ℕ) : Extremal (entry d) (h+l) (fun z => number z r = b) (fun _ => 1) := by
    rw [add_comm]
    exact hb _
  apply q.cross_common
  intro x hx y hy
  by_contra he
  change number x r ≠ number y r at he
  have h1 := hL.single (hb (number x r)) hy (Ne.symm he)
  have h2 := hR.single (hb' (number y r)) hx he
  have hm := q.three
  obtain ⟨z, hz, hn⟩ : ∃ z ∈ h, number z r ≠ number y r := by
    by_contra! hh
    rw [Multiset.filter_eq_self.mpr hh, q.lenR] at h2
    omega
  have h3 := hL.single (hb (number y r)) hz hn
  have hl := lim x (Multiset.mem_add.mpr (.inl hx))
  have hr := lim y (Multiset.mem_add.mpr (.inr hy))
  have hf : l.filter (fun z => ¬number z r = number x r) =
      l.filter (fun z => number z r = number y r) := by
    apply Multiset.filter_congr
    intro z hz'
    have := lim z (Multiset.mem_add.mpr (.inl hz'))
    omega
  have hcard := congrArg Multiset.card (Multiset.filter_add_not (fun z => number z r = number x r) l)
  rw [Multiset.card_add, hf, q.lenL] at hcard
  omega

/-- Lemma (highcol). A varying high count forces variation below its
complementary index, provided all larger counts agree. -/
theorem highcol (q : Comparison a m s c l h u v)
    (hr : r < a) (hh : a < 2*r)
    (hc : ∀ j, j < a-r ∨ r < j → Common (l+h) (fun x => number x j)) :
    Common (l+h) (fun x => number x r) :=
  outside_common q.toPair (d := a-r) (by omega) (by omega) (by omega) hc

theorem highcol_impossible (q : Comparison a m s c l h u v)
    (hr : r < a) (hh : a < 2*r) (hk : a-r ≤ k)
    (hlo : ∀ j, 0 < j → j < k → Common (l+h) (fun x => number x j))
    (hhi : ∀ j, r < j → j < a → Common (l+h) (fun x => number x j))
    (hv : ¬Common (l+h) (fun x => number x r)) : False := by
  apply hv (highcol q hr hh ?_)
  intro j hj
  by_cases h0 : j = 0
  · subst j
    intro x _ y _
    exact (number_at_zero x).trans (number_at_zero y).symm
  by_cases hj' : a ≤ j
  · intro x hx y hy
    exact (number_eq_zero ((q.maximal x hx).trans_le hj')).trans
      (number_eq_zero ((q.maximal y hy).trans_le hj')).symm
  rcases hj with hi | hi
  · exact hlo _ (by omega) (by omega)
  exact hhi _ hi (by omega)

end StanleyM3.HighCol
end

-- === StanleyM3.Pairing.Gamma ===
section
/-! In case γ the upper type at the first failing position is common.
The marked slope then differs by exactly the label difference, so unequal
smaller forests would pass this very position. -/
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

def label (k : ℕ) (x : RTree) : R := layer x.P k

theorem upper_through (hf : Failure a (l+h) k)
    (hu : Common (l+h) (fun x => code x k)) : CommonUpper (l+h) k := by
  intro j hj hp
  rcases hj.eq_or_lt with e|e
  · rw [e]; exact hu
  exact hf.before.upper j (by omega) hp

theorem slope_difference (p : Pair a m s l h u v) (hf : Failure a (l+h) k)
    (hu : Common (l+h) (fun x => code x k)) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    slope (a-k) y - slope (a-k) x = label k y - label k x := by
  have hs := hf.before.upper.same hy hx ((p.maximal y hy).trans (p.maximal x hx).symm)
  have he := hs.first_eq hf.positive (hf.half.trans_eq (p.maximal y hy).symm)
    (fun i hi => hf.pref i hi y hy x hx)
  rw [E_eq (p.maximal y hy),E_eq (p.maximal x hx),extra_eq (hu y hy x hx),sub_self,add_zero] at he
  exact he

theorem gamma_regular (p : Pair a m s l h u v) (hf : Failure a (l+h) k)
    (hu : Common (l+h) (fun x => code x k)) : Regular (a-k) l h := by
  intro x hx y hy
  rw [← agree_sub,slope_difference p hf hu (Multiset.mem_add.mpr (.inl hx))
    (Multiset.mem_add.mpr (.inr hy))]
  have hl := p.row_min hx hy hf.pref
  rcases hl.eq_or_lt with e|e
  · rw [← e,agree_sub]
    exact fun i hi => (upper_low y hi).trans (upper_low x hi).symm
  have h₀ := starts (sub_ne_zero.mpr (show y.P ≠ x.P from fun he =>
    p.separate hx hy (P_injective he.symm)))
  have he : label k y = label k x := agree_sub.mp h₀.1 k e
  rw [he,sub_self]
  exact Agree.refl _ _

theorem smaller_eq (p : Pair a m s l h u v) (hf : Failure a (l+h) k)
    (hu : Common (l+h) (fun x => code x k)) : u = v := by
  by_contra hne
  have hk := hf.positive
  have ha := hf.half
  have hm := hf.before.marks
  rw [Nat.sub_add_cancel hk] at hm
  have hp := p.prepared hf.pref hm
  have h₁ := hp.pass p (by omega) hne (.inr (.inr (gamma_regular p hf hu)))
  exact hf.now (h₁.marked k (by omega))

structure Gamma (a m s k : ℕ) (l h u : Multiset RTree) : Prop extends Pair a m s l h u u where
  failure : Failure a (l+h) k
  common : Common (l+h) (fun x => code x k)

namespace Gamma
variable (g : Gamma a m s k l h u)
include g

theorem upper : CommonUpper (l+h) k := upper_through g.failure g.common

theorem varying : ¬ Common (l+h) (label k) := g.failure.gamma g.maximal g.common

theorem positive : 0 < k := g.failure.positive

theorem narrow : m*k < a := (g.room g.failure.pref).1.trans_lt g.gap_lt

theorem short : 2*k < a := g.failure.half

theorem common_slope :
    ∃ B : R, ∀ z ∈ l+h, slope (a-k) z = B + label k z := by
  obtain ⟨w,hw⟩ := g.exists_left
  have hw' : w ∈ l+h := Multiset.mem_add.mpr (.inl hw)
  refine ⟨slope (a-k) w - label k w,fun z hz => ?_⟩
  have he := slope_difference g.toPair g.failure g.common hw' hz
  linear_combination he

theorem original : Agree ((m-1)*a+s+1) (forest l) (forest h) :=
  (g.cancel rfl).2

theorem labels_ne (hx : x ∈ l) (hy : y ∈ h) (he : label k x ≠ label k y) :
    rho x y = k := by
  apply le_antisymm _ (g.row_min hx hy g.failure.pref)
  by_contra! h
  have h₀ := starts (sub_ne_zero.mpr (show y.P ≠ x.P from fun hh =>
    g.separate hx hy (P_injective hh.symm)))
  exact he (agree_sub.mp h₀.1 k h).symm

end Gamma
end StanleyM3.Pairing
end

-- === StanleyM3.Pairing.Costing ===
section
/-! Free costs commute with pderiv_zero differentiation. Conversely, the
ordinary pref and the prefixes of all changed partials control the
entire free-cost pref, since each remaining coefficient is independent
of all changed variables. -/
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
variable {c : ℕ → ℕ}

def CostLow (c : ℕ → ℕ) (n : ℕ) (F : R) := X^n ∣ cost c F

theorem cost_eval (c : ℕ → ℕ) (F : R) : (cost c F).eval 1 = F := by
  induction F using MvPolynomial.induction_on with
  | C x => simp [cost,algebraMap_apply,MvPolynomial.algebraMap_eq]
  | add _ _ h k => rw [map_add,eval_add,h,k]
  | mul_X F i h => rw [map_mul,cost_p,eval_mul,h,eval_mul,eval_C,eval_pow,eval_X,one_pow,mul_one]

theorem cost_mul_p (c : ℕ → ℕ) (F : R) (j i : ℕ) :
    (cost c (F*p j)).coeff i =
      if c j ≤ i then (cost c F).coeff (i-c j) * p j else 0 := by
  rw [map_mul,cost_p,← mul_assoc,coeff_mul_X_pow',coeff_mul_C]

theorem cost_partial (c : ℕ → ℕ) (F : R) (i v : ℕ) :
    pderiv v ((cost c F).coeff i) =
      if c v ≤ i then (cost c (pderiv v F)).coeff (i-c v) else 0 := by
  induction F using MvPolynomial.induction_on generalizing i with
  | C a => cases i <;> simp [cost,algebraMap_apply,MvPolynomial.algebraMap_eq]
  | add F G hf hg =>
    rw [map_add,coeff_add,map_add (pderiv v),hf,hg,map_add (pderiv v),
      map_add (cost c),coeff_add]
    split <;> simp
  | mul_X F j hf =>
    rw [cost_mul_p,pderiv_mul]
    by_cases hj : j = v
    · subst j
      rw [pderiv_X_self,mul_one,map_add (cost c),coeff_add,cost_mul_p]
      by_cases hi : c v ≤ i
      · rw [ite_eq_left hi,ite_eq_left hi,pderiv_mul,hf,p,pderiv_X_self,mul_one]
        split <;> simp
      rw [ite_eq_right hi,ite_eq_right hi,map_zero]
    rw [pderiv_X_of_ne hj,mul_zero,add_zero,cost_mul_p]
    by_cases hji : c j ≤ i
    · rw [ite_eq_left hji,pderiv_mul,p,pderiv_X_of_ne hj,mul_zero,add_zero,hf]
      split_ifs <;> first | omega | simp [show i-c j-c v = i-c v-c j by omega]
    rw [ite_eq_right hji,map_zero,ite_eq_right (show ¬ c j ≤ i-c v by omega)]
    simp

theorem cost_degree (hc : ∀ j, c j ≤ j) (F : R) (i : ℕ) :
    (cost c (layer F i)).natDegree ≤ i := by
  induction F using MvPolynomial.induction_on generalizing i with
  | C a => cases i <;> simp [cost,layer,wt,algebraMap_apply,MvPolynomial.algebraMap_eq]
  | add F G hf hg =>
    rw [Connected.layer_add,map_add]
    exact natDegree_add_le_of_degree_le (hf i) (hg i)
  | mul_X F j hf =>
    rw [layer_mul_p]
    split
    · rw [map_mul,cost_p]
      apply natDegree_mul_le.trans
      exact (Nat.add_le_add (hf _) (natDegree_C_mul_X_pow_le _ _)).trans (by have := hc j; omega)
    simp

theorem cost_fixed (hc : ∀ j ≤ L, c j = j) (hd : (wt F).natDegree ≤ L) :
    cost c F = wt F := by
  have he (i) (hi : i ≤ L) : cost c (layer F i) = wt (layer F i) := by
    clear hd
    induction F using MvPolynomial.induction_on generalizing i with
    | C a => cases i <;> simp [cost,layer,wt,algebraMap_apply,MvPolynomial.algebraMap_eq]
    | add F G hf hg => rw [Connected.layer_add,map_add,map_add,hf _ hi,hg _ hi]
    | mul_X F j hf =>
      rw [layer_mul_p]
      split
      · rw [map_mul,map_mul,hf _ (by omega),cost_p,wt_p,hc j (by omega)]
      simp
  rw [expand (Nat.lt_succ_of_le hd),map_sum,map_sum]
  exact Finset.sum_congr rfl fun i hi => he _ (Nat.le_of_lt_succ (Finset.mem_range.mp hi))

def eraseChanged (c : ℕ → ℕ) : R →ₐ[ℚ] R :=
  MvPolynomial.aeval fun i => if c i = i then p i else 0

theorem erase_cost (c : ℕ → ℕ) (F : R) :
    (cost c F).map (eraseChanged c).toRingHom = (wt F).map (eraseChanged c).toRingHom := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [cost,wt,algebraMap_apply,MvPolynomial.algebraMap_eq]
  | add F G hf hg => rw [map_add,map_add,Polynomial.map_add,Polynomial.map_add,hf,hg]
  | mul_X F i hf =>
    rw [map_mul,map_mul,Polynomial.map_mul,Polynomial.map_mul,hf,cost_p,wt_p]
    by_cases hi : c i = i
    · rw [hi]
    simp [eraseChanged,p,hi]

namespace CostLow

theorem mono (h : CostLow c n F) (hm : m ≤ n) : CostLow c m F :=
  dvd_trans (pow_dvd_pow _ hm) h

theorem add (h : CostLow c n F) (k : CostLow c n G) : CostLow c n (F+G) := by
  unfold CostLow at *
  rw [map_add]
  exact dvd_add h k

theorem sub (h : CostLow c n F) (k : CostLow c n G) : CostLow c n (F-G) := by
  unfold CostLow at *
  rw [map_sub]
  exact dvd_sub h k

theorem mul (h : CostLow c n F) (k : CostLow c m G) : CostLow c (n+m) (F*G) := by
  unfold CostLow at *
  rw [map_mul,pow_add]
  exact mul_dvd_mul h k

theorem left (h : CostLow c n F) (G : R) : CostLow c n (G*F) := by
  unfold CostLow at *
  rw [map_mul]
  exact dvd_mul_of_dvd_right h _

theorem pd (h : CostLow c n F) (i : ℕ) : CostLow c (n-c i) (pderiv i F) := by
  apply X_pow_dvd_iff.mpr
  intro j hj
  have he := cost_partial c F (j+c i) i
  rwa [X_pow_dvd_iff.mp h _ (by omega),map_zero,ite_eq_left (Nat.le_add_left _ _),
    Nat.add_sub_cancel,eq_comm] at he

theorem original (h : CostLow c n F) (hc : ∀ i, c i ≤ i) : Agree n F 0 := by
  apply agree_zero.mpr
  intro i hi
  have he : cost c (layer F i) = 0 := by
    ext j : 2
    rw [coeff_zero]
    by_cases hj : j < n
    · rw [← (cost_graded c).comm,X_pow_dvd_iff.mp h j hj]
      simp [layer]
    exact coeff_eq_zero_of_natDegree_lt ((cost_degree hc F i).trans_lt (by omega))
  rw [← cost_eval c (layer F i),he,eval_zero]

theorem of_partials (h : Agree n F 0)
    (hp : ∀ i, c i ≠ i → CostLow c (n-c i) (pderiv i F)) : CostLow c n F := by
  apply X_pow_dvd_iff.mpr
  intro j hj
  have he : eraseChanged c ((cost c F).coeff j) = (cost c F).coeff j := by
    apply HFT.unchanged
    intro i hi
    by_cases hh : c i = i
    · simp [p,hh]
    have hz : pderiv i ((cost c F).coeff j) = 0 := by
      rw [cost_partial]
      split
      · exact X_pow_dvd_iff.mp (hp i hh) _ (by omega)
      rfl
    exact (avoids hz hi).elim
  have hh := congrArg (fun P : R[X] => P.coeff j) (erase_cost c F)
  rw [coeff_map,coeff_map,show (wt F).coeff j = 0 from layers_agree h hj,map_zero] at hh
  exact he.symm.trans hh

theorem of_high (h : Agree n F 0) (hd : (wt F).natDegree ≤ a)
    (hc : ∀ i ≤ L, c i = i)
    (hp : ∀ i, c i ≠ i → a-i ≤ L ∧ Agree (n-c i) (pderiv i F) 0) : CostLow c n F := by
  apply of_partials h
  intro i hi
  obtain ⟨hb,he⟩ := hp i hi
  rw [CostLow,cost_fixed hc ((pd_bound hd i).trans hb)]
  simpa only [sub_zero] using agree_iff.mp he

end CostLow

end StanleyM3.Pairing
end

-- === StanleyM3.M3.Book ===
section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open scoped Classical

structure Free (a k : ℕ) (d : ℕ → ℕ) : Prop where
  pos : 0 < k
  half : 2*k < a
  x : d a = 0
  z : d (a-k) = 0
  other : ∀ i, i ≠ a → i ≠ a-k → 0 < d i

def kept (u v : Multiset RTree) : Multiset RTree := if u=v then 0 else u
def focus (l h u v : Multiset RTree) := delta l h (kept u v) (kept v u)
def core (l h : Multiset RTree) := forest l - forest h
def minor (u v : Multiset RTree) := forest (kept u v) - forest (kept v u)
def part (d : ℕ → ℕ) (w : ℕ) (F : R) := (cost d F).coeff w
def origin (a k ε : ℕ) : R := 1 + ε * p (a-k)

structure Book (a m s k : ℕ) (l h u v : Multiset RTree) (d : ℕ → ℕ) (w ε η : ℕ) : Prop where
  free : Free a k d
  pos : 0 < w
  eps : ε ≤ 1
  eta : η ≤ 1
  extra : η ≠ 0 → u ≠ v ∧ a-k ≤ s
  counts : ∀ x ∈ l+h, Path.number x (a-k) = ε
  large : ∀ x ∈ l+h, part d 0 (tailQ x) = origin a k ε
  left : part d 0 (forest (kept u v)) = origin a k η
  right : part d 0 (forest (kept v u)) = origin a k η
  small : X^w ∣ cost d (minor u v)
  big : X^w ∣ cost d (core l h)
  full : X^w ∣ cost d (focus l h u v)
  equation : part d w (focus l h u v) = origin a k η * part d w (core l h) +
    part d w (minor u v)*(p a+origin a k ε)^m
  nonzero : subst a (-origin a k ε) (part d w (core l h)) ≠ 0
  lower : Agree ((m-1)*a+s+1) (part d w (focus l h u v)) 0
  upper : (wt (part d w (focus l h u v))).natDegree ≤ m*a+total (kept u v)
  small_degree : (wt (part d w (minor u v))).natDegree ≤ s

end StanleyM3.M3
end

-- === StanleyM3.M3.FreeTerms ===
section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open Pairing (cost_partial)
open StanleyM3.Path (number number_coeff packing)
variable {d : ℕ → ℕ}

theorem part_constant (d : ℕ → ℕ) (F : R) :
    MvPolynomial.constantCoeff (part d 0 F) = MvPolynomial.constantCoeff F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [part,cost,algebraMap_apply,MvPolynomial.algebraMap_eq]
  | add F G hf hg =>
    rw [part,map_add,coeff_add,map_add,map_add];exact congrArg₂ (·+·) hf hg
  | mul_X F j _ =>
    rw [part,Pairing.cost_mul_p]
    split <;> simp [p]

theorem part_eq_const (d : ℕ → ℕ) (F : R)
    (hv : ∀ i, d i = 0 → pderiv i F = 0) :
    part d 0 F = MvPolynomial.C (MvPolynomial.constantCoeff F) := by
  rw [← part_constant d F,MvPolynomial.constantCoeff_eq,← MvPolynomial.vars_eq_empty_iff_eq_C]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i
  apply avoids
  rw [part,cost_partial]
  split
  · rename_i h
    rw [hv i (by omega),map_zero,coeff_zero]
  rfl

theorem Free.low (hd : Free a k d) (h : (wt F).natDegree < a-k) :
    part d 0 F = MvPolynomial.C (MvPolynomial.constantCoeff F) := by
  apply part_eq_const
  intro i hi;apply Connected.pderiv_of_degree
  by_cases h₁ : i=a
  · omega
  by_cases h₂ : i=a-k
  · omega
  have := hd.other i h₁ h₂;omega

theorem Free.affine (hd : Free a k d) (h : (wt F).natDegree ≤ a) (ht : pderiv a F = 0) :
    part d 0 F = MvPolynomial.C (MvPolynomial.constantCoeff F) +
      MvPolynomial.C (MvPolynomial.constantCoeff (pderiv (a-k) F))*p (a-k) := by
  have hp := hd.pos
  have hh := hd.half
  let C₀ : R := MvPolynomial.C (MvPolynomial.constantCoeff (pderiv (a-k) F))
  let G := part d 0 F - C₀*p (a-k)
  have he : G.vars = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i
    apply avoids
    unfold G C₀
    rw [map_sub,pderiv_mul,MvPolynomial.pderiv_C,zero_mul,zero_add,part,cost_partial]
    by_cases h₀ : i=a-k
    · subst i
      rw [hd.z,ite_eq_left le_rfl,p,pderiv_X_self,mul_one]
      exact sub_eq_zero.mpr (hd.low ((pd_bound h (a-k)).trans_lt (by omega)))
    rw [p,pderiv_X_of_ne (Ne.symm h₀),mul_zero,sub_zero]
    by_cases h₁ : i=a
    · subst i;rw [ht];simp
    rw [ite_eq_right (hd.other i h₁ h₀).not_ge]
  have hv := MvPolynomial.vars_eq_empty_iff_eq_C.mp he
  rw [← MvPolynomial.constantCoeff_eq] at hv
  have hc : MvPolynomial.constantCoeff G = MvPolynomial.constantCoeff F := by
    rw [show G = part d 0 F - C₀*p (a-k) from rfl,map_sub,part_constant,map_mul]
    simp [p]
  rw [hc] at hv
  exact sub_eq_iff_eq_add.mp hv

theorem Free.tail (hd : Free a k d) (hx : x.order = a) :
    part d 0 (tailQ x) = origin a k (number x (a-k)) := by
  have ha := hd.pos
  have hh := hd.half
  have hb : (wt (tailQ x)).natDegree ≤ a := by
    rw [tailQ,hx,map_sub,wt_p]
    exact (natDegree_sub_le ..).trans (max_le ((bounds x).1.trans_eq hx)
      (natDegree_C_mul_X_pow_le ..))
  rw [hd.affine hb (by rw [tailQ,hx,map_sub,top_deriv hx,p,pderiv_X_self,sub_self]),
    slope_tail hx (by omega : a-k < a),slope,Centroid.single_deriv,Centroid.coeff_Q,
    tailQ,map_sub,Centroid.constant_Q]
  simp [p,origin,number,Path.countOrder,hx,show a-k ≠ a by omega]

end StanleyM3.M3
end

-- === StanleyM3.HighCol.Complement ===
section
/-! The free complementary mark p_(a-k). The mixed derivative at k
has no remaining weight and counts exactly the two single-edge choices. -/
namespace StanleyM3.HighCol
open Polynomial RTree StanleyM3.Path
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne pderiv_comm)
open M3 (Free slope slope_tail slope_bound slope_const pd_bound)
open Pairing (cost_partial)
variable {a k i j r ε : ℕ} {d : ℕ → ℕ} {x y : RTree} {F : R}

def labelCost (a k i : ℕ) : ℕ :=
  if i = a ∨ i = a-k then 0 else if k ≤ i then 1 else 3

theorem label_free (hp : 0 < k) (hh : 2*k < a) : Free a k (labelCost a k) := by
  refine ⟨hp, hh, by simp [labelCost], by simp [labelCost], ?_⟩
  intro i hi hi'
  unfold labelCost
  split_ifs <;> omega

theorem label_one (hk : k ≤ i) (ha : i < a) (he : i ≠ a-k) : labelCost a k i = 1 := by
  simp [labelCost, hk, ha.ne, he]

theorem label_at (hp : 0 < k) (hh : 2*k < a) : labelCost a k k = 1 :=
  label_one le_rfl (by omega) (by omega)

def freeEntry (a k : ℕ) : RTree → R[X] := scaled (M3.cost (labelCost a k))

theorem cost_injective (d : ℕ → ℕ) : Function.Injective (M3.cost d) :=
  Function.LeftInverse.injective (g := eval 1) (Pairing.cost_eval d)

theorem free_injective (a k : ℕ) (ho : x.order = y.order) :
    freeEntry a k x = freeEntry a k y ↔ x = y := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have e : M3.tailQ x = M3.tailQ y := cost_injective _ h
  exact (entry_injective (d := 1) ho).mp (congrArg (cost 1) e)

theorem free_zero (hp : 0 < k) (hh : 2*k < a) (hx : x.order = a) :
    (freeEntry a k x).coeff 0 = M3.origin a k (number x (a-k)) :=
  (label_free hp hh).tail hx

theorem linear_zero (hi : 0 < i) (ha : i < x.order) :
    layer (pderiv i x.P) 0 = (number x i : R) := by
  have he := M3.deriv_cut x.P hi ha.le
  rw [HFT.cut_P x le_rfl] at he
  rw [he, M3.cut_zero, Centroid.single_deriv, number_coeff, map_natCast]

theorem complementary (hp : 0 < k) (hh : 2*k < a) (hx : x.order = a) :
    pderiv k (pderiv (a-k) x.Q) = (number x k : R) + number x (a-k) := by
  have h := Connected.pderiv_Q x (j := k) (by omega)
  rw [hx] at h
  have hd : pderiv k (pderiv (a-k) x.P) = 0 :=
    Connected.pderiv_of_degree ((pd_bound (le_refl _) _).trans_lt
      (by have := x.P_degree; omega))
  rw [h, map_add, map_add, hd, add_zero, Connected.pderiv_layer,
    ite_eq_left le_rfl, Nat.sub_self, Connected.pderiv_complete _ hp le_rfl,
    Nat.sub_self, linear_zero hp (by omega), linear_zero (by omega) (by omega)]
  simp [complete]

theorem mixed_on_tail (hp : 0 < k) (hh : 2*k < a) (hx : x.order = a) :
    pderiv k (pderiv (a-k) (M3.tailQ x)) = (number x k : R) + number x (a-k) := by
  rw [slope_tail hx (by omega), slope, complementary hp hh hx]

theorem marked_higher (hp : 0 < k) (hh : 2*k < a) (hx : x.order = a)
    (hi : k < i) (hi' : i < a) (hi'' : i ≠ a-k) :
    pderiv i ((freeEntry a k x).coeff 1) = (number x i : R) := by
  have hd := label_free hp hh
  have h : (wt (slope i x)).natDegree < a-k := (slope_bound hx i).trans_lt (by omega)
  rw [freeEntry, scaled, cost_partial, label_one hi.le hi' hi'', ite_eq_left le_rfl,
    Nat.sub_self, slope_tail hx hi']
  change M3.part _ 0 _ = _
  rw [hd.low h]
  exact (part_zero 1 (pderiv i x.Q)).symm.trans (deriv_Q_const 1 (hi'.trans_eq hx.symm))

theorem marked_k (hd : Free a k d) (hk : d k = 1) (hx : x.order = a) :
    pderiv k ((scaled (M3.cost d) x).coeff 1) = (number x k : R) +
      ((number x k : R) + number x (a-k)) * p (a-k) := by
  have hp := hd.pos
  have hh := hd.half
  have h := (slope_bound hx k).trans (Nat.sub_le _ _)
  rw [scaled, cost_partial, hk, ite_eq_left le_rfl, Nat.sub_self, slope_tail hx (by omega)]
  change M3.part d 0 _ = _
  rw [hd.affine h (by unfold slope; rw [pderiv_comm, M3.top_deriv hx, MvPolynomial.pderiv_one]),
    slope, pderiv_comm, complementary hp hh hx, map_add, map_natCast, map_natCast, map_add,
    map_natCast, map_natCast]
  rw [← part_zero 1, deriv_Q_const 1 (by omega)]

theorem cost_no_constant (d : ℕ → ℕ) (F : R) (hi : 0 < i) :
    MvPolynomial.constantCoeff ((M3.cost d F).coeff i) = 0 := by
  induction F using MvPolynomial.induction_on with
  | C c => cases i <;> simp_all [M3.cost, algebraMap_apply, MvPolynomial.algebraMap_eq]
  | add F G h g => rw [map_add, coeff_add, map_add, h, g, zero_add]
  | mul_X F j _ =>
    rw [Pairing.cost_mul_p]
    split <;> simp [p]

theorem marked_z (hp : 0 < k) (hh : 2*k < a) (hx : x.order = a) :
    pderiv (a-k) ((freeEntry a k x).coeff 1) =
      ((number x k : R) + number x (a-k)) * p k := by
  have hd := label_free hp hh
  rw [freeEntry, scaled, cost_partial, hd.z, ite_eq_left (by omega), Nat.sub_zero,
    slope_tail hx (by omega)]
  let F := (M3.cost (labelCost a k) (slope (a-k) x)).coeff 1
  let c : R := (number x k : R) + number x (a-k)
  have hc (i : ℕ) : pderiv i c = 0 := by simp [c]
  have hz : (F - c * p k).vars = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i
    apply M3.avoids
    rw [map_sub, pderiv_mul, hc, zero_mul, zero_add]
    unfold F
    rw [cost_partial]
    rcases lt_trichotomy i k with hi | rfl | hi
    · rw [ite_eq_right (by unfold labelCost; split_ifs <;> omega), p,
        pderiv_X_of_ne hi.ne', mul_zero, sub_self]
    · rw [label_at hp hh, ite_eq_left le_rfl, Nat.sub_self, slope, complementary hp hh hx,
        p, pderiv_X_self, mul_one]
      simp [c]
    · have he := Connected.pderiv_of_degree ((slope_bound hx (a-k)).trans_lt
        (show a-(a-k) < i by omega))
      rw [he, map_zero, coeff_zero, p, pderiv_X_of_ne hi.ne, mul_zero]
      simp
  have he := MvPolynomial.vars_eq_empty_iff_eq_C.mp hz
  rw [← MvPolynomial.constantCoeff_eq, map_sub, map_mul, p, MvPolynomial.constantCoeff_X,
    mul_zero, sub_zero, show MvPolynomial.constantCoeff F = 0 from
      cost_no_constant _ _ (by decide), map_zero] at he
  exact sub_eq_zero.mp he

theorem marked_z2 (hd : Free a k d) (hx : x.order = a) (n : ℕ) :
    pderiv (a-k) (pderiv (a-k) ((scaled (M3.cost d) x).coeff n)) = 0 := by
  have hp := hd.pos
  have hh := hd.half
  rw [scaled, cost_partial, hd.z, ite_eq_left (by omega), cost_partial, hd.z,
    ite_eq_left (by omega), slope_tail hx (by omega), slope_const hx (by omega), map_zero,
    coeff_zero]

end StanleyM3.HighCol
end

-- === StanleyM3.HighCol.Affine ===
section
/-! Divisibility tests for a free mark. If a linear divisor has mark
coefficient p_k, every nonzero multiple that is still affine has nonzero
mixed dependence on p_k and the mark. -/
namespace StanleyM3.HighCol
open Polynomial RTree StanleyM3.Path
open MvPolynomial (pderiv pderiv_mul pderiv_X_self)
variable {a k i j r ε : ℕ} {x y : RTree} {F G H : R}

theorem constant_prime {c : ℚ} (hc : c ≠ 0) (h : pderiv i F = MvPolynomial.C c) :
    Prime F := by
  have hu : IsUnit (MvPolynomial.C c⁻¹ : R) :=
    (isUnit_iff_ne_zero.mpr (inv_ne_zero hc)).map _
  have hd : pderiv i (MvPolynomial.C c⁻¹ * F) = 1 := by
    rw [pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add, h, ← map_mul,
      inv_mul_cancel₀ hc, map_one]
  have he : Associated F (MvPolynomial.C c⁻¹ * F) :=
    ⟨hu.unit, by rw [hu.unit_spec, mul_comm]⟩
  exact he.prime_iff.mpr (linear_prime hd)

theorem affine_divisor (hf : pderiv i F ≠ 0) (hg : pderiv i (pderiv i G) = 0)
    (hd : F ∣ G) : ∃ H, G = F * H ∧ pderiv i G = pderiv i F * H := by
  by_cases hz : G = 0
  · exact ⟨0, by rw [hz, mul_zero], by rw [hz, map_zero, mul_zero]⟩
  have hd2 : derivative (derivative (M3.mark i G)) = 0 := by
    rw [← M3.mark_deriv, ← M3.mark_deriv, hg, map_zero]
  rw [derivative_eq_zero, natDegree_derivative] at hd2
  have hp : (M3.mark i F).natDegree ≠ 0 := derivative_ne_zero.mp (by
    rw [← M3.mark_deriv]
    exact (map_ne_zero_iff _ (mark_injective i)).mpr hf)
  obtain ⟨H, rfl⟩ := hd
  have hm : M3.mark i F * M3.mark i H ≠ 0 := by
    rw [← map_mul]
    exact (map_ne_zero_iff _ (mark_injective i)).mpr hz
  rw [map_mul, natDegree_mul (left_ne_zero_of_mul hm) (right_ne_zero_of_mul hm)] at hd2
  have hh : pderiv i H = 0 := by
    apply mark_injective i
    rw [M3.mark_deriv, map_zero, derivative_eq_zero]
    omega
  exact ⟨H, rfl, by rw [pderiv_mul, hh, mul_zero, add_zero]⟩

theorem same_mark (hf : pderiv i F = p k) (hg : pderiv i G = p k)
    (hi : k ≠ i) (hd : F ∣ G) : F = G := by
  have hp : p k ≠ 0 := MvPolynomial.X_ne_zero _
  obtain ⟨H, h1, h2⟩ := affine_divisor (hf.trans_ne hp)
    (by rw [hg, p, MvPolynomial.pderiv_X_of_ne hi]) hd
  rw [hf, hg] at h2
  have hh := mul_left_cancel₀ hp ((mul_one (p k)).trans h2)
  rw [h1, ← hh, mul_one]

theorem missing_mark (hf : pderiv i F = p k) (hg : pderiv i (pderiv i G) = 0)
    (hk : pderiv k (pderiv i G) = 0) (hne : G ≠ 0) : ¬ F ∣ G := by
  intro hd
  have hp : p k ≠ 0 := MvPolynomial.X_ne_zero _
  obtain ⟨H, h1, h2⟩ := affine_divisor (hf.trans_ne hp) hg hd
  rw [hf] at h2
  have hz : pderiv i G = 0 := by
    have h := fixed hk 0
    rw [h2, map_mul, subst_at, zero_mul] at h
    exact h2.trans h.symm
  have he := (mul_eq_zero.mp (h2.symm.trans hz)).resolve_left hp
  exact hne (by rw [h1, he, mul_zero])

theorem another_count (ho : x.order = y.order) (hk : k < x.order)
    (he : number x k ≠ number y k)
    (hsmall : ∀ i < k, number x i = number y i)
    (hcomp : number x (x.order-k) = number y (x.order-k)) :
    ∃ i, k < i ∧ i < x.order ∧ i ≠ x.order-k ∧ number x i ≠ number y i := by
  by_contra! hn
  have hs : ∑ i ∈ Finset.range x.order, number x i =
      ∑ i ∈ Finset.range x.order, number y i := by rw [sum_number, ho, sum_number]
  have hm : k ∈ Finset.range x.order := Finset.mem_range.mpr hk
  have ht : ∑ i ∈ (Finset.range x.order).erase k, number x i =
      ∑ i ∈ (Finset.range x.order).erase k, number y i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hi', h⟩ := Finset.mem_erase.mp hi
    rcases lt_or_gt_of_ne hi' with hl | hl
    · exact hsmall i hl
    by_cases h0 : i = x.order-k
    · rwa [h0]
    exact hn i hl (Finset.mem_range.mp h) h0
  rw [← Finset.add_sum_erase _ _ hm, ← Finset.add_sum_erase _ (fun i => number y i) hm,
    ht] at hs
  exact he (add_right_cancel hs)

end StanleyM3.HighCol
end

-- === StanleyM3.HighCol.LabelForms ===
section
/-! The normalized inter-class forms at the least varying index. Their
p_(a-k) derivative is p_k, and another coordinate has nonzero constant
derivative. This proves primality, uniqueness and within-class regularity. -/
namespace StanleyM3.HighCol
open Polynomial RTree StanleyM3.Path
open MvPolynomial (pderiv pderiv_mul pderiv_C)
open Pairing (cost_partial)
variable {a k i j r ε : ℕ} {x y : RTree} {s : Multiset RTree} {P Q : R}

def label (k : ℕ) (x : RTree) : ℕ := number x k

structure Least (a k : ℕ) (s : Multiset RTree) : Prop where
  pos : 0 < k
  half : 2*k < a
  order : ∀ x ∈ s, x.order = a
  before : ∀ i < k, M3.Common s (fun x => number x i)
  complement : M3.Common s (fun x => number x (a-k))
  varies : ¬M3.Common s (label k)

theorem Least.base (q : Least a k s) (hx : x ∈ s) (hy : y ∈ s) :
    (freeEntry a k x).coeff 0 = (freeEntry a k y).coeff 0 := by
  rw [free_zero q.pos q.half (q.order x hx), free_zero q.pos q.half (q.order y hy),
    show number x (a-k) = number y (a-k) from q.complement x hx y hy]

theorem Least.mixed_zero (q : Least a k s) (hx : x ∈ s) (hy : y ∈ s)
    (he : label k y = label k x) (n : ℕ) :
    pderiv k (pderiv (a-k) ((freeEntry a k y-freeEntry a k x).coeff n)) = 0 := by
  have h₁ : number y k = number x k := he
  have h₂ : number y (a-k) = number x (a-k) := q.complement y hy x hx
  have hd := label_free q.pos q.half
  rw [freeEntry, scaled, scaled, ← map_sub, cost_partial, hd.z, ite_eq_left (by omega),
    Nat.sub_zero, cost_partial, map_sub, map_sub, mixed_on_tail q.pos q.half (q.order y hy),
    mixed_on_tail q.pos q.half (q.order x hx), h₁, h₂, sub_self, map_zero, coeff_zero]
  simp

theorem Least.normal_z (q : Least a k s) (hp : FormOf (freeEntry a k) s (label k) P) :
    pderiv (a-k) P = p k := by
  obtain ⟨x, hx, y, hy, he, rfl⟩ := hp
  have h₂ : number y (a-k) = number x (a-k) := q.complement y hy x hx
  have hδ : (number y k : R) - (number x k : R) = MvPolynomial.C (scaleDiff (label k) x y) := by
    rw [scaleDiff, map_sub, map_natCast, map_natCast]
    rfl
  rw [normalized, form, pderiv_mul, pderiv_C, zero_mul, zero_add, map_sub,
    marked_z q.pos q.half (q.order y hy), marked_z q.pos q.half (q.order x hx), h₂,
    ← sub_mul, add_sub_add_right_eq_sub, hδ, ← mul_assoc, ← map_mul,
    inv_mul_cancel₀ (diff_nonzero he), map_one, one_mul]

theorem Least.normal_coord (q : Least a k s) (hx : x ∈ s) (hy : y ∈ s)
    (hi : k < i) (hi' : i < a) (hi'' : i ≠ a-k) :
    pderiv i (normalized (freeEntry a k) (label k) x y) =
      MvPolynomial.C (((number y i : ℚ) - number x i) / scaleDiff (label k) x y) := by
  rw [normalized, form, pderiv_mul, pderiv_C, zero_mul, zero_add, map_sub,
    marked_higher q.pos q.half (q.order y hy) hi hi' hi'',
    marked_higher q.pos q.half (q.order x hx) hi hi' hi'',
    div_eq_mul_inv, map_mul, map_sub, map_natCast, map_natCast, mul_comm]

theorem Least.normal_prime (q : Least a k s) (hp : FormOf (freeEntry a k) s (label k) P) :
    Prime P := by
  obtain ⟨x, hx, y, hy, he, rfl⟩ := hp
  have ho := q.order y hy
  have hh := q.half
  obtain ⟨i, h1, h2, h3, h4⟩ := another_count (ho.trans (q.order x hx).symm) (by omega) he
    (fun i hi => q.before i hi y hy x hx) (by rw [ho]; exact q.complement y hy x hx)
  rw [ho] at h2 h3
  exact constant_prime (div_ne_zero (sub_ne_zero.mpr (Nat.cast_injective.ne h4))
    (diff_nonzero he)) (q.normal_coord hx hy h1 h2 h3)

theorem Least.separated (q : Least a k s) :
    Separated (freeEntry a k) s (label k) := by
  have hh := q.half
  refine ⟨fun _ hx _ hy => q.base hx hy, fun _ => q.normal_prime,
    fun _ _ hP hQ => same_mark (q.normal_z hP) (q.normal_z hQ) (by omega), ?_⟩
  intro P hP x hx y hy he hne
  apply missing_mark (q.normal_z hP) _ (q.mixed_zero hx hy he _) (trailingCoeff_ne_zero.mpr
    (sub_ne_zero.mpr hne))
  rw [coeff_sub, map_sub, map_sub, freeEntry, marked_z2 (label_free q.pos q.half) (q.order y hy),
    marked_z2 (label_free q.pos q.half) (q.order x hx), sub_self]

/-- Read any coordinate of the normalized count difference. -/
def project (a k i : ℕ) (F : R) : ℚ :=
  if i = k then 1 else if k < i ∧ i < a ∧ i ≠ a-k then MvPolynomial.constantCoeff (pderiv i F) else 0

theorem Least.project_eq (q : Least a k s) (hx : x ∈ s) (hy : y ∈ s)
    (he : label k y ≠ label k x) (i : ℕ) :
    project a k i (normalized (freeEntry a k) (label k) x y) =
      ((number y i : ℚ) - number x i) / scaleDiff (label k) x y := by
  rw [project]
  split
  · next h =>
    subst i
    exact (div_self (diff_nonzero he)).symm
  next hk =>
    split
    · next h =>
      rw [q.normal_coord hx hy h.1 h.2.1 h.2.2, MvPolynomial.constantCoeff_C]
    next h =>
      have hz : number y i = number x i := by
        by_cases hi : i < k
        · exact q.before i hi y hy x hx
        by_cases hi' : a ≤ i
        · rw [number_eq_zero ((q.order y hy).trans_le hi'),
            number_eq_zero ((q.order x hx).trans_le hi')]
        have hc : i = a-k := by omega
        subst i
        exact q.complement y hy x hx
      rw [hz, sub_self, zero_div]

end StanleyM3.HighCol
end

-- === StanleyM3.HighCol.Listing ===
section
/-! Pair two branch lists by their count labels, independently of the
chosen enumeration. Transfer the recovered factor multisets to a balanced
off-diagonal array. -/
namespace StanleyM3.HighCol
open Polynomial RTree Finset StanleyM3.Path
open scoped Classical
variable {α : Type} {m a k n : ℕ} {l h : Multiset α} {b : α → ℕ}
variable {f : α → R[X]} {x y : Fin m → α}

theorem align (he : l.map b = h.map b) :
    ∃ t : Multiset (α × α), t.map Prod.fst = l ∧ t.map Prod.snd = h ∧
      ∀ z ∈ t, b z.1 = b z.2 := by
  induction l using Multiset.induction_on generalizing h with
  | empty =>
    have hh := congrArg Multiset.card he
    simp at hh
    exact ⟨0, by simp, by rw [Multiset.map_zero, (Multiset.card_eq_zero.mp hh.symm)], by simp⟩
  | @cons x l ih =>
    have hx : b x ∈ h.map b := by rw [← he]; simp
    obtain ⟨y, hy, hxy⟩ := Multiset.mem_map.mp hx
    obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem hy
    rw [Multiset.map_cons, Multiset.map_cons, hxy, Multiset.cons_inj_right] at he
    obtain ⟨t, hl, hs, ht⟩ := ih he
    refine ⟨(x,y) ::ₘ t, by simp [hl], by simp [hs], ?_⟩
    intro z hz
    rcases Multiset.mem_cons.mp hz with rfl | hz
    · exact hxy.symm
    exact ht z hz

structure Listing (b : α → ℕ) (l h : Multiset α) (x y : Fin m → α) : Prop where
  left : univ.val.map x = l
  right : univ.val.map y = h
  same : ∀ i, b (y i) = b (x i)
  unique : Function.Injective (b ∘ x)

theorem aligned (hm : l.card = m) (he : l.map b = h.map b) (hn : (l.map b).Nodup) :
    ∃ x y : Fin m → α, Listing b l h x y := by
  obtain ⟨t, h1, h2, ht⟩ := align he
  have hc : t.toList.length = m := by
    rw [Multiset.length_toList, ← Multiset.card_map Prod.fst, h1, hm]
  clear hm
  subst m
  let g := t.toList.get
  have hg : univ.val.map g = t := by rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]
  have hl : univ.val.map (Prod.fst ∘ g) = l := by rw [← Multiset.map_map, hg, h1]
  refine ⟨Prod.fst ∘ g, Prod.snd ∘ g, hl, by rw [← Multiset.map_map, hg, h2], ?_, ?_⟩
  · intro i
    exact (ht (g i) (by rw [← hg]; exact Multiset.mem_map_of_mem _ (mem_val.mpr (mem_univ _)))).symm
  rw [← hl, Multiset.map_map] at hn
  exact fun i j => Multiset.inj_on_of_nodup_map hn i (mem_val.mpr (mem_univ _))
    j (mem_val.mpr (mem_univ _))

theorem Listing.swap (p : Listing b l h x y) : Listing b h l y x :=
  ⟨p.right, p.left, fun i => (p.same i).symm, fun i j e =>
    p.unique (by simpa only [Function.comp_apply, p.same] using e)⟩

theorem Listing.mem_left (p : Listing b l h x y) (i : Fin m) : x i ∈ l := by
  rw [← p.left]
  exact Multiset.mem_map_of_mem _ (mem_val.mpr (mem_univ _))

theorem Listing.mem_right (p : Listing b l h x y) (i : Fin m) : y i ∈ h := p.swap.mem_left i

theorem Listing.labels_ne (p : Listing b l h x y) {i j : Fin m} (hne : j ≠ i) :
    b (y j) ≠ b (x i) := by rw [p.same]; exact p.unique.ne hne

theorem Listing.off (p : Listing b l h x y) (f : α → R[X]) (i : Fin m) :
    family f b h (x i) = Moments.offRow (fun i j => normalized f b (x i) (y j)) i := by
  rw [family, ← p.right, Multiset.filter_map, Multiset.map_map]
  have hf : univ.val.filter ((fun z => b z ≠ b (x i)) ∘ y) = (univ.erase i).val := by
    change (univ.filter ((fun z => b z ≠ b (x i)) ∘ y)).val = _
    congr 1
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_erase, and_true, Function.comp_apply, p.same]
    exact p.unique.ne_iff
  rw [hf]
  rfl

theorem off_sum {β : Type} (M : Fin m → Fin m → β) :
    (∑ i, Moments.offRow M i) + (∑ i, ({M i i} : Multiset β)) =
      ∑ i, ∑ j, ({M i j} : Multiset β) := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_erase_add _ _ (mem_univ i)]
  congr 1
  exact (Multiset.sum_map_singleton ((univ.erase i).val.map (M i))).symm.trans
    (by rw [Multiset.map_map]; rfl)

theorem balanced_of_rows {β : Type} (hm : 0 < m) (M : Fin m → Fin m → β)
    (h1 : ∀ i j, Moments.offRow M i = Moments.offRow M j)
    (h2 : ∀ i j, Moments.offRow (fun i j => M j i) i = Moments.offRow (fun i j => M j i) j) :
    Moments.balanced M := by
  let z : Fin m := ⟨0, hm⟩
  have he : (∑ i, Moments.offRow M i) = ∑ i, Moments.offRow (fun i j => M j i) i := by
    apply add_right_cancel (b := ∑ i, ({M i i} : Multiset β))
    rw [off_sum M, off_sum (fun i j => M j i), sum_comm]
  have hr := sum_congr (s₁ := univ) rfl (fun i _ => h1 i z)
  have hc := sum_congr (s₁ := univ) rfl (fun i _ => h2 i z)
  rw [hr, hc, sum_const, sum_const, card_univ, Fintype.card_fin] at he
  have hh : Moments.offRow M z = Moments.offRow (fun i j => M j i) z := by
    apply Multiset.ext.mpr
    intro b
    classical
    exact (Nat.mul_right_inj hm.ne').mp (by simp only [← Multiset.count_nsmul, he])
  exact ⟨_, fun i => ⟨h1 i z, (h2 i z).trans hh.symm⟩⟩

theorem Listing.balanced (p : Listing b l h x y) (hm : 0 < m)
    (hl : Rows f l h n) (hr : Rows f h l n) (ha : Separated f (l+h) b) :
    Moments.balanced (fun i j => normalized f b (x i) (y j)) := by
  have ha' : Separated f (h+l) b := by rw [add_comm]; exact ha
  apply balanced_of_rows hm
  · intro i j
    rw [← p.off, ← p.off]
    exact hl.families ha (p.mem_left i) (p.mem_left j)
  intro i j
  have he : (fun i j => normalized f b (x j) (y i)) =
      (fun i j => normalized f b (y i) (x j)) := by
    funext i j
    exact normalized_symm f b (y i) (x j)
  rw [he, ← p.swap.off, ← p.swap.off]
  exact hr.families ha' (p.mem_right i) (p.mem_right j)

end StanleyM3.HighCol
end

-- === StanleyM3.M3.BookCost ===
section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open scoped Classical
variable {d : ℕ → ℕ} {w ε η : ℕ}

theorem kept_total (u v : Multiset RTree) : total (kept u v) ≤ total u := by
  unfold kept;split <;> simp

theorem Pair.same_total (q : Pair a m s l h u v) :
    total (kept u v) = total (kept v u) := by
  by_cases e : u=v
  · rw [e]
  rw [kept,kept,ite_eq_right e,ite_eq_right (Ne.symm e),q.totL,q.totR]

theorem part_mul_zero (d : ℕ → ℕ) (F G : R) :
    part d 0 (F*G) = part d 0 F * part d 0 G := by
  rw [part,map_mul,poly_edge (fun _ h => (Nat.not_lt_zero _ h).elim)];rfl

theorem Free.large_forest (hd : Free a k d) (ha : ∀ x ∈ l, x.order = a)
    (h : ∀ x ∈ l, part d 0 (tailQ x) = origin a k ε) :
    part d 0 (forest l) = (p a+origin a k ε)^l.card := by
  induction l using Multiset.induction_on with
  | empty => simp [part]
  | cons x l ih =>
    have hx := Multiset.mem_cons_self x l
    have he : x.Q = p a + tailQ x := by rw [tailQ,ha x hx,add_comm,sub_add_cancel]
    rw [forest_cons,part_mul_zero,ih (fun y hy => ha y (by simp [hy])) (fun y hy => h y (by simp [hy])),
      Multiset.card_cons,pow_succ',he,← h x hx]
    simp only [part,map_add,coeff_add,cost_p,hd.x,pow_zero,mul_one,coeff_C_zero]

theorem Free.small (hd : Free a k d) (hs : total u < a) :
    part d 0 (forest u) = origin a k (Path.number (node u) (a-k)) := by
  have h := (forest_bound u).1.trans_lt hs
  rw [hd.affine h.le (Connected.pderiv_of_degree h),← P_node,
    Centroid.constant_P,Centroid.single_deriv,Path.number_coeff]
  simp [origin]

theorem Free.bit (hd : Free a k d) (hs : total u < a) :
    Path.number (node u) (a-k) ≤ 1 :=
  Path.at_most_one (by have := hd.half; rw [order_node];omega)

theorem Free.higher (_hd : Free a k d) (hη : Path.number (node u) (a-k) ≠ 0) :
    a-k ≤ total u := by
  have h := Path.packing (node u) (a-k)
  rw [order_node] at h
  have h₀ := Nat.mul_le_mul_right (a-k) (Nat.pos_of_ne_zero hη)
  rw [Nat.one_mul] at h₀;omega

theorem subcost (d : ℕ → ℕ) (F G : R) : part d w (F-G) = part d w F-part d w G := by
  simp [part]

theorem part_interval (d : ℕ → ℕ) (w : ℕ) (hh : Agree n F 0) : Agree n (part d w F) 0 := by
  apply agree_zero.mpr
  intro i hi
  rw [part,(cost_graded d).comm,layers_agree hh hi,map_zero,coeff_zero]

theorem part_upper (d : ℕ → ℕ) (w : ℕ) (hh : (wt F).natDegree ≤ n) :
    (wt (part d w F)).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  change layer _ _ = _
  rw [part,(cost_graded d).comm,show layer F i = 0 from coeff_eq_zero_of_natDegree_lt
    (hh.trans_lt hi),map_zero,coeff_zero]

theorem Pair.focus_low (q : Pair a m s l h u v) :
    Agree ((m-1)*a+s+1) (focus l h u v) 0 := by
  by_cases e : u=v
  · simpa [focus,delta,kept,e] using agree_sub.mpr (q.cancel e).2
  rw [focus,kept,kept,ite_eq_right e,ite_eq_right (Ne.symm e)]
  exact agree_sub.mpr q.interval

theorem Pair.focus_high (q : Pair a m s l h u v) :
    (wt (focus l h u v)).natDegree ≤ m*a+total (kept u v) := by
  rw [focus,delta,← forest_add,← forest_add,map_sub]
  refine (natDegree_sub_le ..).trans (max_le ((forest_bound _).1.trans ?_)
    ((forest_bound _).1.trans ?_))
  · rw [total_add,total_equal q.left,q.lenL]
  rw [total_add,total_equal q.right,q.lenR,q.same_total]

theorem Pair.minor_high (q : Pair a m s l h u v) : (wt (minor u v)).natDegree ≤ s := by
  rw [minor,map_sub]
  exact (natDegree_sub_le ..).trans (max_le
    ((forest_bound _).1.trans ((kept_total _ _).trans_eq q.totL))
    ((forest_bound _).1.trans ((kept_total _ _).trans_eq q.totR)))

end StanleyM3.M3
end

-- === StanleyM3.M3.BookEval ===
section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open scoped Classical
variable {d : ℕ → ℕ} {w ε η : ℕ}

theorem Free.fixed_origin (hd : Free a k d) (ε : ℕ) :
    cost d (M3.origin a k ε) = C (M3.origin a k ε) := by
  simp [M3.origin,cost_p,hd.z]

theorem origin_zero (hk : k < a) (ε : ℕ) : layer (origin a k ε) 0 = 1 := by
  rw [origin,Connected.layer_add,layer_mul_p,ite_eq_right (by omega)]
  simp [layer]

theorem part_subst (hx : d a = 0) (hA : cost d A = C A) (F : R) (w : ℕ) :
    part d w (subst a A F) = subst a A (part d w F) := by
  induction F using MvPolynomial.induction_on generalizing w with
  | C t => cases w <;> simp [part,subst,cost,algebraMap_apply,MvPolynomial.algebraMap_eq]
  | add F G h g =>
    unfold part at *
    rw [map_add,map_add,coeff_add,h,g,map_add (cost d),coeff_add,map_add]
  | mul_X F i ih =>
    rw [map_mul,part,part,Pairing.cost_mul_p]
    by_cases e : i=a
    · subst i
      rw [subst_at,hx,ite_eq_left (by omega),Nat.sub_zero,map_mul,hA,coeff_mul_C,
        map_mul,subst_at]
      exact congrArg (· * A) (ih w)
    rw [subst_ne _ e,Pairing.cost_mul_p]
    split
    · rw [map_mul,subst_ne _ e]
      exact congrArg (· * p i) (ih _)
    rw [map_zero]

theorem part_evaluation (hx : d a = 0) (hA : cost d A = C A) (F : R) (w : ℕ) :
    (((mark a F).map (cost d).toRingHom).eval (C A)).coeff w = subst a A (part d w F) := by
  rw [← hA,cost_at_mark,← part_subst hx hA]
  rfl

theorem mark_part (hx : d a = 0) (F : R) (w j : ℕ) :
    (mark a (part d w F)).coeff j = part d w ((mark a F).coeff j) := by
  induction F using MvPolynomial.induction_on generalizing w j with
  | C t => cases w <;> cases j <;> simp [part,mark,cost,algebraMap_apply,MvPolynomial.algebraMap_eq]
  | add F G h g =>
    unfold part at *
    rw [map_add,coeff_add,map_add,coeff_add,h,g,map_add (mark a),coeff_add,map_add,coeff_add]
  | mul_X F i ih =>
    rw [part,Pairing.cost_mul_p,map_mul (mark a)]
    by_cases e : i=a
    · subst i
      rw [hx,ite_eq_left (by omega),Nat.sub_zero,map_mul,mark_self]
      cases j with
      | zero => rw [coeff_mul_X_zero,coeff_mul_X_zero];simp [part]
      | succ j => rw [coeff_mul_X,coeff_mul_X];exact ih _ _
    rw [mark_ne e,coeff_mul_C,part,Pairing.cost_mul_p]
    split
    · rw [map_mul,mark_ne e,coeff_mul_C]
      exact congrArg (· * p i) (ih _ _)
    rw [map_zero,coeff_zero]

theorem mark_inj (a : ℕ) (F : R) (h : mark a F = 0) : F = 0 := by
  simpa [show subst a (p a) = AlgHom.id ℚ R by
    apply MvPolynomial.algHom_ext; intro i
    by_cases hi : i = a
    · subst i; exact subst_at .. 
    exact subst_ne _ hi] using (mark_eval (a:=a) F (p a)).symm.trans (by rw [h,eval_zero])

theorem cost_fit (hx : d a = 0) (F : R) :
    X^w ∣ cost d F ↔ ∀ j, X^w ∣ cost d ((mark a F).coeff j) := by
  constructor
  · intro h j
    apply X_pow_dvd_iff.mpr
    intro i hi
    change part _ _ _ = 0
    rw [← mark_part hx,show part d i F = 0 from X_pow_dvd_iff.mp h i hi,map_zero,coeff_zero]
  intro h
  rw [← cost_full (cost d) a F]
  exact dvd_eval (fun j => by rw [coeff_map];exact h j) _

end StanleyM3.M3
end

-- === StanleyM3.M3.BookSignal ===
section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open scoped Classical
variable {d : ℕ → ℕ} {w ε η : ℕ}

theorem nonzero_cost (d : ℕ → ℕ) (h : F ≠ 0) : cost d F ≠ 0 :=
  fun e => h (by rw [← Pairing.cost_eval d F,e,eval_zero])

theorem cost_unit (d : ℕ → ℕ) (l : Multiset RTree) :
    (cost d (forest l)).coeff 0 ≠ 0 := by
  intro e
  have h := cost_constant d (forest_bound l).2
  rw [e] at h
  simp [layer] at h

theorem Pair.cost_first (q : Pair a m s l h u v) (hd : Free a k d)
    (hv : ∀ x ∈ l+h, part d 0 (tailQ x) = origin a k ε) :
    ∃ w, 0 < w ∧ X^w ∣ cost d (delta l h u v) ∧
      subst a (-origin a k ε) (part d w (delta l h u v)) ≠ 0 := by
  have he : transformed a l h u v (cost d) ≠ 0 := by
    intro e
    apply nonzero_cost d (sub_ne_zero.mpr q.distinct)
    change cost d (delta l h u v) = 0
    rw [← cost_full _ a,show (mark a (delta l h u v)).map _ = 0 from e,eval_zero]
  obtain ⟨w,hw,hw'⟩ := q.inject_graded (cost_graded d) he
  have hx (y) (hy : y ∈ l+h) : (cost d (tailQ y)).coeff 0 = origin a k ε := hv y hy
  have hpos : 0 < w := by
    obtain ⟨x,hx'⟩ := q.exists_left
    have hv' : ∀ y ∈ h, X^1 ∣ cost d (tailQ y-tailQ x) := by
      intro y hy
      rw [pow_one,X_dvd_iff,map_sub,coeff_sub,hx _ (by simp [hy]),hx _ (by simp [hx']),sub_self]
    by_contra! bad
    have h₀ := dvd_eval (q.cost_delta d hx' hv') (-1)
    exact hw' (X_pow_dvd_iff.mp h₀ w (by rw [mul_one];have := q.three;omega))
  refine ⟨w,hpos,?_,?_⟩
  · rw [← cost_full (cost d) a]
    exact dvd_eval hw _
  rw [← part_evaluation hd.x (show cost d (-origin a k ε) = C (-origin a k ε) by
    rw [map_neg,hd.fixed_origin,map_neg])]
  have hz : layer ((C (-origin a k ε)).coeff 0) 0 ≠ 0 := by
    rw [coeff_C_zero,layer,map_neg,coeff_neg,neg_ne_zero]
    exact (origin_zero (by have := hd.half;omega : k < a) ε).trans_ne one_ne_zero
  apply q.eval_nonzero (cost_graded d) hz (fun j n hn => X_pow_dvd_iff.mp (hw j) n hn)
  by_contra! all
  apply hw'
  rw [eval_eq_sum_range,finsetSum_coeff]
  exact Finset.sum_eq_zero fun i _ => by rw [poly_edge (X_pow_dvd_iff.mp (hw i)),all i,zero_mul]

theorem delta_core (l h u v : Multiset RTree) :
    delta l h u v = core l h * forest u + (forest u-forest v) * forest h := by
  unfold delta core; ring

theorem Pair.cost_parts (q : Pair a m s l h u v) (hx : d a=0)
    (hh : X^w ∣ cost d (delta l h u v)) :
    X^w ∣ cost d (forest u - forest v) ∧ X^w ∣ cost d (core l h) := by
  have hs := (cost_fit hx _).mp hh m
  change X^w ∣ cost d (col a l h u v m) at hs
  rw [q.col_top] at hs
  refine ⟨hs,cancel_cost (cost_unit d u) ?_⟩
  rw [delta_core,map_add,map_mul,map_mul] at hh
  exact (dvd_add_left (dvd_mul_of_dvd_left hs _)).mp hh

theorem part_of_dvd (h : X^w ∣ cost d F) (G : R) :
    part d w (F*G) = part d w F * part d 0 G := by
  rw [part,map_mul,poly_edge (X_pow_dvd_iff.mp h)];rfl

theorem Pair.raw_equation (q : Pair a m s l h u v) (hd : Free a k d)
    (hv : ∀ x ∈ l+h, part d 0 (tailQ x) = origin a k ε)
    (hs : X^w ∣ cost d (forest u-forest v)) (hb : X^w ∣ cost d (core l h)) :
    part d w (delta l h u v) = part d 0 (forest u) * part d w (core l h) +
      part d w (forest u-forest v)*(p a+origin a k ε)^m := by
  rw [delta_core,show ∀ F G, part d w (F+G) = part d w F+part d w G by simp [part],
    part_of_dvd hb,part_of_dvd hs,hd.large_forest q.right
      (fun x hx => hv x (by simp [hx])),q.lenR,mul_comm (part d w (core l h))]

end StanleyM3.M3
end

-- === StanleyM3.M3.Bookkeeping ===
section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open scoped Classical
open StanleyM3.Path (number at_most_one)
variable {d : ℕ → ℕ} {w ε η : ℕ}

theorem Comparison.book (q : Comparison a m s c l h u v) (hd : Free a k d)
    (hc : Common (l+h) (fun x => number x (a-k))) :
    ∃ w ε η, Book a m s k l h u v d w ε η := by
  obtain ⟨x,hx⟩ := q.exists_left
  let ε := number x (a-k)
  have count (y) (hy : y ∈ l+h) : number y (a-k) = ε := hc y hy x (by simp [hx])
  have hε : ε ≤ 1 := at_most_one (by rw [q.left x hx];have := hd.half;omega)
  have hv (y) (hy : y ∈ l+h) : part d 0 (tailQ y) = origin a k ε := by
    rw [hd.tail (q.maximal y hy),count y hy]
  obtain ⟨w,hw,hfull,hn⟩ := q.cost_first hd hv
  obtain ⟨hs,hb⟩ := q.cost_parts hd.x hfull
  have hr := q.raw_equation hd hv hs hb
  have hp := q.pos
  have hk := hd.pos
  have ne : subst a (-origin a k ε) (part d w (core l h)) ≠ 0 := by
    intro hz
    apply hn
    rw [hr,map_add,map_mul,hz,mul_zero,map_mul,map_pow,map_add,subst_at,
      origin,map_add,map_one,map_mul,map_natCast,subst_ne _ (show a-k ≠ a by omega),
      neg_add_cancel,zero_pow (show m ≠ 0 by have := q.three;omega),mul_zero,zero_add]
  have hi := q.small_lt.trans q.smaller
  have low := part_interval d w q.focus_low
  have high := part_upper d w q.focus_high
  have sm := part_upper d w q.minor_high
  by_cases he : u = v
  · subst v
    refine ⟨w,ε,0,hd,hw,hε,by decide,fun h => (h rfl).elim,count,hv,?_,?_,?_,hb,?_,?_,
      ne,low,high,sm⟩ <;> simp [kept,part,minor,origin,focus,delta,core] at hb ⊢
    exact hb
  let η := number (node u) (a-k)
  have hu := hd.small (q.totL.trans_lt hi)
  have hη := hd.bit (q.totL.trans_lt hi)
  have heq := X_pow_dvd_iff.mp hs 0 hw
  change part d 0 (forest u-forest v) = 0 at heq
  rw [subcost,sub_eq_zero] at heq
  refine ⟨w,ε,η,hd,hw,hε,hη,fun ht => ⟨he,(hd.higher ht).trans_eq q.totL⟩,
    count,hv,?_,?_,?_,hb,?_,?_,ne,low,high,sm⟩
  · rw [kept,ite_eq_right he];exact hu
  · rw [kept,ite_eq_right (Ne.symm he),← heq];exact hu
  · rw [minor,kept,kept,ite_eq_right he,ite_eq_right (Ne.symm he)];exact hs
  · rw [focus,kept,kept,ite_eq_right he,ite_eq_right (Ne.symm he)];exact hfull
  rw [focus,minor,kept,kept,ite_eq_right he,ite_eq_right (Ne.symm he),hr,hu]

theorem Book.signal (b : Book a m s k l h u v d w ε η) :
    HighCol.Signal ((mark a (core l h)).map (cost d).toRingHom) w (-origin a k ε) := by
  constructor
  · apply (C_dvd_iff_dvd_coeff ..).mpr
    intro j
    rw [coeff_map]
    exact (cost_fit b.free.x _).mp b.big j
  rw [part_evaluation b.free.x (show cost d (-origin a k ε) = C (-origin a k ε) by
    rw [map_neg,b.free.fixed_origin,map_neg])]
  exact b.nonzero

end StanleyM3.M3
end

-- === StanleyM3.HighCol.LabelRows ===
section
/-! A single shared label suffices for the full matched and distinct
conclusion. If the label sets were disjoint, every cross difference would
start at degree one and the common row order would equal the list length. -/
namespace StanleyM3.HighCol
open Polynomial RTree Finset StanleyM3.Path
open M3 (Comparison Book)
open scoped Classical

variable {a m s c k w ε η : ℕ} {d : ℕ → ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree}

theorem book_rows (q : M3.Pair a m s l h u v) (b : Book a m s k l h u v d w ε η) :
    Rows (scaled (M3.cost d)) l h w ∧ Rows (scaled (M3.cost d)) h l w := by
  have hs : Signal (difference (scaled (M3.cost d)) l h 1 1) w (-M3.origin a k ε) := by
    have e := b.signal
    rw [M3.core, map_sub, Polynomial.map_sub, factor_image _ q.left, factor_image _ q.right] at e
    simpa only [difference, map_one, mul_one] using e
  have hs' := hs.neg
  rw [← difference_swap] at hs'
  have h0 : (1:R[X]).coeff 0 ≠ 0 := by simp
  have hz (z) (hz : z ∈ l+h) : (-(scaled (M3.cost d) z)).coeff 0 = -M3.origin a k ε := by
    rw [coeff_neg]
    exact congrArg Neg.neg (b.large z hz)
  exact ⟨rows_of_signal hs h0 (fun i hi => hz i (Multiset.mem_add.mpr (.inl hi))),
    rows_of_signal hs' h0 (fun i hi => hz i (Multiset.mem_add.mpr (.inr hi)))⟩

theorem Separated.full_order {α : Type} {b : α → ℕ} {f : α → R[X]}
    {s t : Multiset α} {z : α} (a : Separated f s b) (hz : z ∈ s)
    (ht : ∀ y ∈ t, y ∈ s) (hd : ∀ y ∈ t, b y ≠ b z) :
    (cross f t z).natTrailingDegree = t.card ∧ cross f t z ≠ 0 := by
  induction t using Multiset.induction_on with
  | empty =>
    simp [cross]
  | @cons y t ih =>
    have he := hd y (Multiset.mem_cons_self ..)
    have hy := ht y (Multiset.mem_cons_self ..)
    have hv := a.prime _ ⟨z, hz, y, hy, he, rfl⟩
    have h1 := at_one (F := f y-f z) (by rw [coeff_sub, a.base y hy z hz, sub_self])
    have hn : (f y-f z).coeff 1 ≠ 0 := by
      rw [coeff_sub, ← normalize_eq f he]
      exact mul_ne_zero (diff_unit he).ne_zero hv.ne_zero
    obtain ⟨hh, hh'⟩ := ih (fun x hx => ht _ (Multiset.mem_cons_of_mem hx))
      (fun x hx => hd _ (Multiset.mem_cons_of_mem hx))
    rw [cross_cons, natTrailingDegree_mul (h1.nonzero hn) hh', h1.order hn, hh,
      Multiset.card_cons, add_comm]
    exact ⟨rfl, mul_ne_zero (h1.nonzero hn) hh'⟩

theorem disjoint_weight (q : M3.Pair a m s l h u v) (hmin : Least a k (l+h))
    (b : Book a m s k l h u v (labelCost a k) w ε η)
    (hd : ∀ x ∈ l, ∀ y ∈ h, label k y ≠ label k x) : w = m := by
  obtain ⟨x, hx⟩ := q.exists_left
  have hr := (book_rows q b).1.order x hx
  have hf := hmin.separated.full_order (Multiset.mem_add.mpr (.inl hx))
    (fun y hy => Multiset.mem_add.mpr (.inr hy)) (hd x hx)
  exact hr.symm.trans (hf.1.trans q.lenR)

def counts (x : Fin m → RTree) (j : ℕ) (i : Fin m) : ℚ := number (x i) j

theorem Listing.counts_eq (p : Listing (label k) l h x y) : counts x k = counts y k := by
  funext i
  exact congrArg Nat.cast (p.same i).symm

theorem Listing.counts_injective (p : Listing (label k) l h x y) :
    Function.Injective (counts x k) := by
  intro i j hij
  exact p.unique (Nat.cast_injective hij)

theorem balanced_map {α β : Type} {M : Fin m → Fin m → α} {N : Fin m → Fin m → β}
    (h : Moments.balanced M) (g : α → β) (he : ∀ i j, j ≠ i → g (M i j) = N i j) :
    Moments.balanced N := by
  obtain ⟨s, hs⟩ := h
  refine ⟨s.map g, ?_⟩
  intro i
  constructor
  · rw [← (hs i).1, Moments.offRow, Moments.offRow, Multiset.map_map]
    exact Multiset.map_congr rfl fun j hj => (he i j (mem_erase.mp (mem_val.mp hj)).1).symm
  rw [← (hs i).2, Moments.offRow, Moments.offRow, Multiset.map_map]
  exact Multiset.map_congr rfl fun j hj =>
    (he j i (Ne.symm (mem_erase.mp (mem_val.mp hj)).1)).symm

theorem Listing.ratios_balanced (p : Listing (label k) l h x y)
    (hm : 0 < m) (hl : Rows (freeEntry a k) l h w) (hr : Rows (freeEntry a k) h l w)
    (hmin : Least a k (l+h)) (j : ℕ) :
    Moments.balanced (Moments.entry (counts x k) (counts x j) (counts y j)) := by
  have hh := p.balanced hm hl hr hmin.separated
  apply balanced_map hh (project a k j)
  intro i n hne
  rw [hmin.project_eq (Multiset.mem_add.mpr (.inl (p.mem_left i)))
    (Multiset.mem_add.mpr (.inr (p.mem_right n))) (p.labels_ne hne), scaleDiff, p.same]
  rfl

structure Paired (k : ℕ) (l h : Multiset RTree) (x y : Fin m → RTree) : Prop
    extends Listing (label k) l h x y where
  balanced : ∀ j, Moments.balanced (Moments.entry (counts x k) (counts x j) (counts y j))

theorem Paired.affine (p : Paired k l h x y) (j : ℕ) :
    ∃ A β γ : ℚ, (∀ i, counts x j i = A + β * counts x k i + γ * Moments.alpha (counts x k) i ∧
      counts y j i = A + β * counts x k i - γ * Moments.alpha (counts x k) i) ∧
      (γ ≠ 0 → ∃ Q : ℚ[X], Q.natDegree ≤ 2 ∧
        ∀ i, Q.eval (counts x k i) = (Moments.alpha (counts x k) i)^2) :=
  Moments.ratios p.counts_injective (p.balanced j)

theorem countpair_of_shared (q : M3.Pair a m s l h u v) (hmin : Least a k (l+h))
    (b : Book a m s k l h u v (labelCost a k) w ε η)
    (hc : ∃ x ∈ l, ∃ y ∈ h, label k x = label k y) :
    ∃ x y : Fin m → RTree, Paired k l h x y := by
  obtain ⟨z, hz, t, ht, he⟩ := hc
  obtain ⟨hl, hr⟩ := book_rows q b
  obtain ⟨hm, hn⟩ := hl.matching hr hmin.separated hz ht he hmin.varies
  obtain ⟨x, y, hp⟩ := aligned q.lenL hm hn
  exact ⟨x, y, hp, hp.ratios_balanced (by have := q.three; omega) hl hr hmin⟩

end StanleyM3.HighCol
end

end
