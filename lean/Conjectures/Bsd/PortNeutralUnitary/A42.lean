import Conjectures.Bsd.PortNeutralUnitary.A41

-- Ported from openai/math (Apache-2.0), BSD/RADCOM at 25d68c071b48.
noncomputable section
open OAI.NumberTheory.BSD.RADCOM
open PortAuxPortNeutralUnitary
open Conjectures.Bsd.RadcomMegaC07C08.Label (event_univ event_nonmeas event_compl event_inter law_apply)
open Conjectures.Bsd.SeedC03
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03

-- C08.Approx.Test.lean
section
section
noncomputable section
open Finset
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
open Finset
open Finset Wing Tile

abbrev Key := Option Pin

lemma card_pin : Fintype.card Pin = 4 := by decide

lemma card_key : Fintype.card Key = 5 := by simp [Key, card_pin]

lemma weights (n : ℕ) (hn : 0 < n) (s : Finset Key) :
    ∃ w : Key → ℕ, ∀ a b : Key → Fin n,
      (∑ i ∈ s, w i * (a i).val) = (∑ i ∈ s, w i * (b i).val) →
        ∀ i ∈ s, a i = b i := by
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert i s hi ih =>
    obtain ⟨w,h⟩ := ih
    let v := fun j => if j = i then 1 else n * w j
    refine ⟨v, fun a b e => ?_⟩
    have split (c : Key → Fin n) :
        (∑ j ∈ insert i s, v j * (c j).val) = (c i).val + n * ∑ j ∈ s, w j * (c j).val := by
      rw [sum_insert hi, show v i = 1 from ite_eq_left rfl, one_mul, mul_sum]
      congr 1
      exact sum_congr rfl fun j hj => by
        have : j ≠ i := fun e' => hi (e' ▸ hj)
        simp [v, this, mul_assoc]
    rw [split, split] at e
    have z := congrArg (· % n) e
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Fin.isLt _)] at z
    rw [z] at e
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact Fin.ext z
    · exact h a b (mul_left_cancel₀ hn.ne' (add_left_cancel e)) j hj
namespace Grid
variable {K : Type} [MetricSpace K] (g : Grid K)

def wt := (weights g.n g.pos univ).choose

abbrev Tuple := Key → Fin g.n

theorem inhabited_tuple : Nonempty g.Tuple := ⟨fun _ => ⟨0,g.pos⟩⟩

def code : g.Tuple ↪ ℕ where
  toFun a := ∑ i, g.wt i * (a i).val
  inj' _ _ e := funext fun i => (weights _ g.pos univ).choose_spec _ _ e i (mem_univ _)

lemma size_tuple : size g.Tuple = (g.n : ℝ)^5 := by
  simp [size, Tuple, card_pin]

def value [Group K] (a : g.Tuple) : K :=
  (g.v (a (some .x)))⁻¹ *
    (g.v (a (some .y)) * g.v (a none) * (g.v (a (some .s)))⁻¹) * g.v (a (some .r))

def encode {R : Type*} [Ring R] (f : Key → R) : R := ∑ i, ↑(g.wt i) * f i
end Grid

structure Layout where
  v : Vertex
  u : Vertex
  ne : v ≠ u
  c : Bool
namespace Layout
variable (a : Layout)

def src : Pin → Vertex
  | .x | .y => a.v
  | .r | .s => a.u

def w : Pin → Wing
  | .x => here a.v
  | .y => aux a.c false
  | .r => here a.u
  | .s => aux a.c true

lemma inj : Function.Injective a.w := by
  intro i j
  cases i <;> cases j <;> simp [w, a.ne, a.ne.symm]
variable {a b : Layout}

lemma same (hne : a.c ≠ b.c) (i j) : a.w i = b.w j → a.src i = b.src j := by
  cases i <;> cases j <;> simp [w, src, hne]

lemma apart {c} (hne : c ≠ a.c) (i j) : aux c j ≠ a.w i := by
  cases i <;> simp [w,hne]
end Layout
section
variable {R : Type*} [Ring R] [Lab R]

lemma out.sum_le {J : Type*} (s : Finset J) (f : J → R) (U : Cut R) :
    out (∑ j ∈ s, f j) U ≤ ∑ j ∈ s, out (f j) U := by
  obtain ⟨x,rfl⟩ := U.exists_im
  simp only [out, Cut.map_im, mass_im, sum_mul]
  exact rk_sum_le ..

lemma Grid.cm_left {K : Type} [MetricSpace K] (g : Grid K)
    (f : Key → R) (b : R) (U : Cut R) :
    out (cm (g.encode f) b) U ≤ ∑ i, out (cm (f i) b) U := by
  rw [encode, cm, sum_mul, mul_sum, ← sum_sub_distrib]
  apply (out.sum_le ..).trans
  refine sum_le_sum fun i _ => ?_
  rw [mul_assoc, cross (Nat.cast_commute _ _).symm, ← mul_sub]
  exact out.mul_le ..

lemma out.cm_zero {a b : R} (h : Commute a b) (U : Cut R) :
    out (cm a b) U = 0 := by rw [cm, h.eq, sub_self, out.zero]
end
variable {K L I : Type} [MetricSpace K] [Group K] [Fintype L]
variable {g : Grid K} {t : Tune g L}
variable {R : Type*} [Ring R] [Lab R]
variable {E : Input t R} {G : Web I t.d} [LinearOrder I]
variable {W : Arena E G} {η : ℝ} {S : Solution W η}
namespace Stock
variable (P : Stock S)

def connector (c : Bool) := E.digit S.q (P.pin (aux c false)) (P.pin (aux c true))

def digit (a : Layout) : Key → R
  | some i => P.D (a.src i) (a.w i)
  | none => P.connector a.c

def test (a) := g.encode (P.digit a)

private def pairZone (c : Bool) :=
  P.zone (wing (aux c false)) ∪ P.zone (wing (aux c true))

private lemma connector_on (c) : On (P.pairZone c) (P.connector c) :=
  E.digit_on (Or.inl (P.pin_in _)) (Or.inr (P.pin_in _)) _

private lemma other {c j} (h : ∀ b, wing (aux c b) ≠ j) :
    Disjoint (P.pairZone c) (P.zone j) :=
  Set.disjoint_union_left.mpr ⟨P.sep (h _), P.sep (h _)⟩

private lemma connector_comm {a : Layout} {c} (ne : c ≠ a.c) (i) :
    Commute (P.connector c) (P.digit a i) := by
  cases i with
  | none =>
    exact (P.connector_on c).comm (P.connector_on a.c) <|
      Set.disjoint_union_right.mpr ⟨P.other (by simp [ne]), P.other (by simp [ne])⟩
  | some i =>
    exact (P.connector_on c).comm (P.D_on Set.subset_union_left Set.subset_union_right)
      (Set.disjoint_union_right.mpr ⟨P.other (by simp), P.other (by simp [Layout.apart ne])⟩)

lemma digit_low (hη : 0 ≤ η) {a b : Layout} (ne : a.c ≠ b.c) (i j) :
    out (cm (P.digit a i) (P.digit b j)) P.U ≤ η * mass P.U := by
  have easy {x y : R} (h : Commute x y) : out (cm x y) P.U ≤ η * mass P.U := by
    rw [out.cm_zero h]; exact mul_nonneg hη (mass_nn _)
  cases i with
  | none => exact easy (P.connector_comm ne j)
  | some i =>
    cases j with
    | none => exact easy (P.connector_comm ne.symm (some i)).symm
    | some j =>
      rw [digit, digit]
      by_cases w : a.w i = b.w j
      · rw [w, Layout.same ne i j w]
        exact easy (Commute.refl _)
      by_cases v : a.src i = b.src j
      · rw [v]; exact P.star _ w
      apply easy
      apply (P.D_on Set.subset_union_left Set.subset_union_right).comm
        (P.D_on Set.subset_union_left Set.subset_union_right)
      rw [Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
      exact ⟨⟨P.sep (by simpa), P.cw ..⟩, (P.cw ..).symm, P.sep (by simpa)⟩

lemma test_low (hη : 0 ≤ η) {a b : Layout} (ne : a.c ≠ b.c) :
    out (cm (P.test a) (P.test b)) P.U ≤ (25*η) * mass P.U := by
  apply (g.cm_left ..).trans
  apply le_trans (b := ∑ _ : Key, ∑ _ : Key, η * mass P.U)
  · refine sum_le_sum fun i _ => ?_
    rw [out.cm_symm]
    exact (g.cm_left ..).trans (sum_le_sum fun j _ => P.digit_low hη ne.symm j i)
  · simp [card_pin]; exact le_of_eq (by ring)
end Stock
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
end
end
end

-- C08.Approx.Scene.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
open Split Sheet Ob Arr Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Classical
variable {C : Sheet} [C.Tensor] [C.Length] [C.Rectangle]
variable [C.Ab] [C.FlatRects] [C.ProductLength] [C.Ranked] [Ready C]
variable {K L : Type} [MetricSpace K] [Group K] [Fintype L]
  {g : Grid K} {t : Tune g L}
variable {M : Contest C t} {I : Type} [LinearOrder I] {G : Web I t.d}
  {W : Arena M.input G} {η : ℝ} {S : Solution W η}
namespace Template
open Wing Tile Chart Word
variable (T : Template M S) (P : Stock S)

abbrev spectator := T.F * T.A

abbrev V := M.X * T.spectator

abbrev Y := M.X * T.F

abbrev H := T.Y * T.Y

lemma rankSpectator : T.spectator.rk = 1 := by
  rw [spectator,rk_mul,T.rkF,T.rkA,inv_mul_cancel₀ M.pos.ne']

lemma rankAux : T.H.rk = 1 := by
  rw [H,Y,rk_mul,rk_mul,T.rkF,mul_inv_cancel₀ M.pos.ne',one_mul]

def root (v) := T.a.move (P.place (core v))

def tail (w) := T.f.move (P.place (wing w))

lemma moved_point (w) :
    (M.point S.y).move (P.place (wing w)) = M.point (P.pin w) :=
  M.point_move ..

omit [C.Rectangle] [C.Ab] [C.FlatRects] [C.ProductLength] [C.Ranked] [Ready C] in
private lemma apart_move {X Y : C.Ob} {x : Chart X} {y : Chart Y}
    (h : (Chart.Apart (x) (y))) (σ) : (Chart.Apart (x.move σ) (y.move σ)) := by
  change Disjoint (x.word.move σ).set (y.word.move σ).set
  rw [set_move,set_move]
  exact Disjoint.image h (Letter.inj _).injOn (Set.subset_univ _) (Set.subset_univ _)

lemma point_tail (w) : (Chart.Apart (M.point (P.pin w)) (T.tail P w)) := by
  rw [← moved_point]; exact apart_move T.d₁ _

def fin (w : Wing) : Chart T.Y := (Chart.join (M.point (P.pin w)) (T.tail P w) (by exact point_tail T P w))

lemma root_colors (v) : (T.root P v).word.colors ⊆ P.zone (core v) := by
  change (T.a.word.move _).colors ⊆ _
  rw [colors_move]
  exact Set.image_mono T.colors_a

lemma fin_colors (w) : (T.fin P w).word.colors ⊆ P.zone (wing w) := by
  change ((M.point _).word.join (T.f.word.move _) (T.point_tail P w)).colors ⊆ _
  erw [colors_join,M.point_colors,colors_move]
  exact Set.union_subset (Set.singleton_subset_iff.mpr (P.pin_in w)) (Set.image_mono T.colors_f)

lemma root_fin (v w) : (Chart.Apart (T.root P v) (T.fin P w)) :=
  Word.disjoint_colors ((P.cw v w).mono (T.root_colors P v) (T.fin_colors P w))

lemma root_root {v v'} (ne : v ≠ v') : (Chart.Apart (T.root P v) (T.root P v')) :=
  Word.disjoint_colors ((P.sep (fun h => ne (Tile.core.inj h))).mono
    (T.root_colors P _) (T.root_colors P _))

lemma fin_fin {w w'} (ne : w ≠ w') : (Chart.Apart (T.fin P w) (T.fin P w')) :=
  Word.disjoint_colors ((P.sep (fun h => ne (Tile.wing.inj h))).mono
    (T.fin_colors P _) (T.fin_colors P _))

lemma root_pair (v w) : T.a.move (P.pair v w) = T.root P v :=
  T.a.move_eq ((P.pair_core v w).mono T.colors_a)

lemma tail_pair (v w) : T.f.move (P.pair v w) = T.tail P w :=
  T.f.move_eq ((P.pair_wing v w).mono T.colors_f)

omit [C.Rectangle] [C.Ab] [C.FlatRects] [C.ProductLength] [C.Ranked] [Ready C] in
private lemma move_two {X Y : C.Ob} {x x' : Chart X} {y y' : Chart Y} {σ}
    {d : (Chart.Apart (x) (y))} {e : (Chart.Apart (x') (y'))}
    (hx : x.move σ = x') (hy : y.move σ = y') :
    (x.join y d).move σ = x'.join y' e := by
  subst x'; subst y'; exact move_join ..

lemma plays_pair (v w) : ((Chart.join (T.root P v) (T.fin P w) (by exact root_fin T P v w))).Plays T.d (P.D v w) := by
  have pt : (M.point S.y).move (P.pair v w) = M.point (P.pin w) := by
    rw [M.point_move,P.pair_wing v w S.star.has]; rfl
  have e : (T.a.join ((M.point S.y).join T.f T.d₁) T.d₂).move (P.pair v w) =
      ((Chart.join (T.root P v) (T.fin P w) (by exact root_fin T P v w))) :=
    move_two (T.root_pair ..) (move_two pt (T.tail_pair ..))
  rw [← e]
  exact T.plays.move _

lemma root_cut (v) : (T.root P v).cut = (P.tile (core v)).cut := by
  rw [root,Chart.cut,move_e,T.ea]; rfl

lemma tail_cut (w) : (T.tail P w).cut = (P.tile (wing w)).cut := by
  rw [tail,Chart.cut,move_e,T.ef]; rfl

lemma point_cut (w) : (M.point (P.pin w)).cut = ⊤ := by rw [Chart.cut,M.point_e,im_one]

lemma fin_cut (w) : (T.fin P w).cut = (P.tile (wing w)).cut := by
  rw [fin,join_cut,point_cut,T.tail_cut,top_inf_eq]

lemma root_tail (v w) : (Chart.Apart (T.root P v) (T.tail P w)) := by
  have h := T.root_fin P v w
  unfold fin at h; exact ((apart_join_r (point_tail T P w)).mp h).right

lemma root_point (v w) : (Chart.Apart (T.root P v) (M.point (P.pin w))) := by
  have h := T.root_fin P v w
  unfold fin at h; exact ((apart_join_r (point_tail T P w)).mp h).left

def spec (v : Vertex) : Chart T.spectator :=
  (Chart.join (T.tail P (here v)) (T.root P v) (by exact Chart.Apart.symm (root_tail T P v (here v))))

lemma point_spec (v) : (Chart.Apart (M.point (P.pin (here v))) (T.spec P v)) := by
  unfold spec; exact (apart_join_r (spec._proof_1 T P v)).mpr ⟨point_tail T P (here v), Chart.Apart.symm (root_point T P v (here v))⟩

def node (v : Vertex) : Chart T.V :=
  (Chart.join (M.point (P.pin (here v))) (T.spec P v) (by exact point_spec T P v))

lemma adj_sep (c) : (Chart.Apart (T.fin P (aux c false)) (T.fin P (aux c true))) :=
  T.fin_fin P (by simp)

def adj (c : Bool) : Chart T.H :=
  (Chart.join (T.fin P (aux c false)) (T.fin P (aux c true)) (by exact adj_sep T P c))

lemma node_node {v v'} (ne : v ≠ v') : (Chart.Apart (T.node P v) (T.node P v')) := by
  have rr := T.root_root P ne
  have ff := T.fin_fin P (show here v ≠ here v' by simpa)
  have p1 := T.root_point P v (here v')
  have p2 := T.root_tail P v (here v')
  have p3 := (T.root_point P v' (here v)).symm
  have p4 := (T.root_tail P v' (here v)).symm
  unfold fin at ff
  have y := (Chart.apart_join_l _).mp ff
  have a := (Chart.apart_join_r _).mp y.1
  have b := (Chart.apart_join_r _).mp y.2
  unfold node
  refine (Chart.apart_join_l (T.point_spec P v)).mpr ⟨?_, ?_⟩
  · refine (Chart.apart_join_r (T.point_spec P v')).mpr ⟨a.1, ?_⟩
    exact (Chart.apart_join_r (T.root_tail P v' (here v')).symm).mpr ⟨a.2,p3⟩
  · refine (Chart.apart_join_l (T.root_tail P v (here v)).symm).mpr ⟨?_, ?_⟩
    · exact (Chart.apart_join_r (T.point_spec P v')).mpr
        ⟨b.1,(Chart.apart_join_r (T.root_tail P v' (here v')).symm).mpr ⟨b.2,p4⟩⟩
    · exact (Chart.apart_join_r (T.point_spec P v')).mpr
        ⟨p1,(Chart.apart_join_r (T.root_tail P v' (here v')).symm).mpr ⟨p2,rr⟩⟩

lemma node_fin (v c b) : (Chart.Apart (T.node P v) (T.fin P (aux c b))) := by
  have ff := T.fin_fin P (show here v ≠ aux c b by simp)
  have p := T.root_fin P v (aux c b)
  have y := (Chart.apart_join_l (T.point_tail P (here v))).mp ff
  unfold node
  exact (Chart.apart_join_l (T.point_spec P v)).mpr
    ⟨y.1,(Chart.apart_join_l (T.root_tail P v (here v)).symm).mpr ⟨y.2,p⟩⟩

lemma node_adj (v c) : (Chart.Apart (T.node P v) (T.adj P c)) := by unfold adj; exact (apart_join_r (adj_sep T P c)).mpr ⟨node_fin T P v c false, node_fin T P v c true⟩

lemma adj_adj {c c'} (ne : c ≠ c') : (Chart.Apart (T.adj P c) (T.adj P c')) := by
  have h (b b') := T.fin_fin P (show aux c b ≠ aux c' b' by simp [ne])
  unfold adj; exact (apart_join_r (adj_sep T P c')).mpr ⟨(apart_join_l (adj_sep T P c)).mpr ⟨h false false, h true false⟩, (apart_join_l (adj_sep T P c)).mpr ⟨h false true, h true true⟩⟩

lemma node_cut (v) :
    (T.node P v).cut = (P.tile (wing (here v))).cut ⊓ (P.tile (core v)).cut := by
  rw [node, join_cut, point_cut, top_inf_eq, spec, join_cut, tail_cut, root_cut]

lemma adj_cut (c) :
    (T.adj P c).cut = (P.tile (wing (aux c false))).cut ⊓ (P.tile (wing (aux c true))).cut := by
  rw [adj, join_cut, fin_cut, fin_cut]

lemma layout_sep (b : Layout) : (Chart.Apart (T.node P b.v) (T.node P b.u)) :=
  T.node_node P b.ne

def triple (b : Layout) : Chart (T.V * T.V * T.H) :=
  (Chart.join ((Chart.join (T.node P b.v) (T.node P b.u) (by exact layout_sep T P b))) (T.adj P b.c) (by exact (apart_join_l (layout_sep T P b)).mpr ⟨node_adj T P b.v b.c, node_adj T P b.u b.c⟩))

lemma apart01 : (Chart.Apart (T.node P 0) (T.node P 1)) := T.node_node P (by decide)

lemma apart02 : (Chart.Apart (T.node P 0) (T.node P 2)) := T.node_node P (by decide)

lemma apart12 : (Chart.Apart (T.node P 1) (T.node P 2)) := T.node_node P (by decide)

lemma apartTF : (Chart.Apart (T.adj P false) (T.adj P true)) := T.adj_adj P (by decide)

def pair : Chart (pairHost T.V T.H) :=
  (Chart.join ((Chart.join (T.node P 0) (T.node P 1) (by exact apart01 T P))) (((Chart.join (T.node P 2) (((Chart.join (T.adj P false) (T.adj P true) (by exact apartTF T P)))) (by exact (apart_join_r (apartTF T P)).mpr ⟨node_adj T P 2 false, node_adj T P 2 true⟩)))) (by exact (apart_join_r ((apart_join_r (apartTF T P)).mpr ⟨node_adj T P 2 false, node_adj T P 2 true⟩)).mpr ⟨(apart_join_l (apart01 T P)).mpr ⟨apart02 T P, apart12 T P⟩, (apart_join_r (apartTF T P)).mpr ⟨(apart_join_l (apart01 T P)).mpr ⟨node_adj T P 0 false, node_adj T P 1 false⟩, (apart_join_l (apart01 T P)).mpr ⟨node_adj T P 0 true, node_adj T P 1 true⟩⟩⟩))

private lemma vertex_cases (v : Vertex) : v = 0 ∨ v = 1 ∨ v = 2 := by
  revert v; decide

lemma pair_cut : (T.pair P).cut = P.U := by
  simp only [pair, join_cut, node_cut, adj_cut]
  apply le_antisymm
  · rw [P.le_U]
    intro i x hx
    simp only [Cut.mem_inf] at hx
    obtain ⟨⟨⟨h0,c0⟩,h1,c1⟩,⟨h2,c2⟩,⟨a00,a01⟩,a10,a11⟩ := hx
    rcases i with v | (_|_)
    · rcases vertex_cases v with rfl|rfl|rfl <;> assumption
    · rename_i v; rcases vertex_cases v with rfl|rfl|rfl <;> assumption
    · rename_i c b; cases c <;> cases b <;> assumption
  · simp only [le_inf_iff, P.sub_tile, and_self]
end Template
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
end
end
end

-- C08.Approx.Placements.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
open Split Sheet Ob Arr Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Classical
variable {C : Sheet} [C.Tensor] [C.Length] [C.Rectangle]
namespace Chart
open Word
variable {X Y Z : C.Ob} {x : Chart X} {y : Chart Y} {z : Chart Z} {a : Cyl C}

private lemma iso {s : C.Arr} (hs : (Sheet.Arr.On s X Y)) (si : s.Iso)
    {w} (r : path x.word y.word w)
    (e : (Sheet.Arr.comp w x.inc) = (Sheet.Arr.comp y.inc s)) (p : (Sheet.Arr.comp s x.pr) = (Sheet.Arr.comp y.pr w))
    {f : X.End} (h : x.Plays f a) :
    y.Plays ((Slot.ofIso s hs si).op f) a := by
  have t := path_on r
  have k (g : X.End) : y.op ((Slot.ofIso s hs si).op g) = x.op g := by
    rw [op_eq, op_eq, ← cyl_path r]
    apply congrArg y.word.cyl
    apply Hom.ext
    apply r.iso.epi.cancel (by exact Eq.trans (on_iff.mp t).right (Eq.symm (Hom.src_arr (y.lift ((Slot.ofIso s hs si).op g))))) (by exact Eq.trans (on_iff.mp t).right (Eq.symm (Hom.src_arr ((Slot.ofIso w (path_on r) (Route.iso r)).op (x.lift g)))))
    rw [Slot.arr_ofIso_op, lift_arr, lift_arr, Slot.arr_ofIso_op]
    simp only [comp_assoc]
    (focus (rewrite [← p, ← comp_assoc s.inv, si.inv_comp, id_comp, r.iso.inv_comp, comp_id, ← comp_assoc, ← comp_assoc w, e]; rotate_left; exact Eq.trans (src_pr x) (Eq.symm (on_iff.mp t).left); exact Eq.trans (tgt_pr x) (Eq.symm (on_iff.mp hs).left); try with_reducible rfl))
  rw [Plays, k, h, Chart.e, ← k, map_one]
  rfl

private lemma same (he : X = Y)
    (l : x.word.ls = y.word.ls) (i : x.inc = y.inc) (p : x.pr = y.pr)
    {f : X.End} (h : x.Plays f a) :
    y.Plays ((Slot.ofEq he).op f) a := by
  subst Y
  rw [← ext y l i p, show (Slot.ofEq rfl).op f = f from Hom.ext (Slot.arr_ofEq_op ..)]
  exact h

lemma plays_right (d : (Chart.Apart (x) (y))) {f} (h : x.Plays f a) :
    ((Chart.join (x) (y) (by exact d))).Plays ((Slot.right _ _).op f) a := by
  rw [Plays, join_op_right, h, join_e, mul_assoc]

lemma plays_assoc (k : (Chart.Apart (y) (z))) (d : (Chart.Apart (x) ((Chart.join (y) (z) (by exact k))))) {f}
    (h : ((Chart.join ((Chart.join (x) (y) (by exact ((apart_join_r k).mp d).left))) (z) (by exact (apart_join_l ((apart_join_r k).mp d).left).mpr ⟨((apart_join_r k).mp d).right, k⟩))).Plays f a) :
    ((Chart.join (x) (((Chart.join (y) (z) (by exact k)))) (by exact (apart_join_r k).mpr ⟨((apart_join_r k).mp d).left, ((apart_join_r k).mp d).right⟩))).Plays ((Slot.ofEq (mul_assoc ..)).op f) a :=
  same _ (List.append_assoc ..) (mul_assoc ..) (mul_assoc ..) h

lemma plays_assoc' (d : (Chart.Apart (x) (y))) (e : (Chart.Apart ((Chart.join (x) (y) (by exact d))) (z))) {f}
    (h : ((Chart.join (x) (((Chart.join (y) (z) (by exact ((apart_join_l d).mp e).right)))) (by exact (apart_join_r ((apart_join_l d).mp e).right).mpr ⟨d, ((apart_join_l d).mp e).left⟩))).Plays f a) :
    ((Chart.join ((Chart.join (x) (y) (by exact d))) (z) (by exact (apart_join_l d).mpr ⟨((apart_join_l d).mp e).left, ((apart_join_l d).mp e).right⟩))).Plays ((Slot.ofEq (mul_assoc ..).symm).op f) a :=
  same _ (List.append_assoc ..).symm (mul_assoc ..).symm (mul_assoc ..).symm h

lemma plays_swap (d : (Chart.Apart (x) (y))) {f} (h : ((Chart.join (y) (x) (by exact Apart.symm d))).Plays f a) :
    ((Chart.join (x) (y) (by exact d))).Plays ((Slot.swap Y X).op f) a :=
  iso _ _ (path_swap d.symm) (swap_nat_on y.i x.i) (swap_nat_on y.p x.p) h

lemma plays_left (d : (Chart.Apart (x) (y))) {f} (h : y.Plays f a) :
    ((Chart.join (x) (y) (by exact d))).Plays ((Slot.left _ _).op f) a := by
  rw [Slot.left, Slot.comp_op]
  exact plays_swap d (plays_right d.symm h)

lemma plays_mid (d : (Chart.Apart (x) (y))) (e : (Chart.Apart ((Chart.join (x) (y) (by exact d))) (z)))
    {f} (h : ((Chart.join (x) (z) (by exact ((apart_join_l d).mp e).left))).Plays f a) :
    ((Chart.join ((Chart.join (x) (y) (by exact d))) (z) (by exact (apart_join_l d).mpr ⟨((apart_join_l d).mp e).left, ((apart_join_l d).mp e).right⟩))).Plays ((Slot.mid X Y Z).op f) a := by
  rw [Slot.mid, Slot.comp_op]
  have r : path ((Chart.join ((Chart.join (x) (z) (by exact ((apart_join_l d).mp e).left))) (y) (by exact (apart_join_l ((apart_join_l d).mp e).left).mpr ⟨d, Apart.symm ((apart_join_l d).mp e).right⟩))).word ((Chart.join ((Chart.join (x) (y) (by exact d))) (z) (by exact (apart_join_l d).mpr ⟨((apart_join_l d).mp e).left, ((apart_join_l d).mp e).right⟩))).word
      (x.word.ob.id * z.word.ob.swap y.word.ob) := by
    change Route _ ((_ ++ _) ++ _) ((_ ++ _) ++ _) _
    rw [List.append_assoc, List.append_assoc]
    exact (path_id _).mul (path_swap (show (Chart.Apart (z) (y)) by exact Apart.symm ((apart_join_l d).mp e).right))
  refine iso _ _ r ?_ ?_ (plays_right (by exact (apart_join_l ((apart_join_l d).mp e).left).mpr ⟨d, Apart.symm ((apart_join_l d).mp e).right⟩) h)
  · change (Sheet.Arr.comp _ (x.inc * z.inc * y.inc)) = (Sheet.Arr.comp (x.inc * y.inc * z.inc) _)
    (focus (rewrite [mul_assoc, mul_assoc, ← comp_mul_comp, ← comp_mul_comp, id_comp, comp_id, swap_nat_on z.i y.i]; rotate_left; exact src_inc x; exact tgt_inc x; exact Eq.trans (tgt_id X) (Eq.symm (src_inc x)); exact Eq.trans (tgt_swap Z Y) (Eq.symm (Eq.trans (src_mul y.inc z.inc) (Eq.trans (congrArg (fun x => x * z.inc.src) (src_inc y)) (congrArg (fun x => Y * x) (src_inc z))))); exact Eq.trans (tgt_inc x) (Eq.symm (src_id x.word.ob)); exact Eq.trans (Eq.trans (tgt_mul z.inc y.inc) (Eq.trans (congrArg (fun x => x * y.inc.tgt) (tgt_inc z)) (congrArg (fun x => z.word.ob * x) (tgt_inc y)))) (Eq.symm (src_swap z.word.ob y.word.ob)); try with_reducible rfl))
  · change (Sheet.Arr.comp _ (x.pr * z.pr * y.pr)) = (Sheet.Arr.comp (x.pr * y.pr * z.pr) _)
    (focus (rewrite [mul_assoc, mul_assoc, ← comp_mul_comp, ← comp_mul_comp, id_comp, comp_id, swap_nat_on z.p y.p]; rotate_left; exact src_pr x; exact tgt_pr x; exact Eq.trans (tgt_id x.word.ob) (Eq.symm (src_pr x)); exact Eq.trans (tgt_swap z.word.ob y.word.ob) (Eq.symm (Eq.trans (src_mul y.pr z.pr) (Eq.trans (congrArg (fun x => x * z.pr.src) (src_pr y)) (congrArg (fun x => y.word.ob * x) (src_pr z))))); exact Eq.trans (tgt_pr x) (Eq.symm (src_id X)); exact Eq.trans (Eq.trans (tgt_mul z.pr y.pr) (Eq.trans (congrArg (fun x => x * y.pr.tgt) (tgt_pr z)) (congrArg (fun x => Z * x) (tgt_pr y)))) (Eq.symm (src_swap Z Y)); try with_reducible rfl))

lemma plays_rev {y : Chart X} (d : (Chart.Apart (x) (y))) (e : (Chart.Apart ((Chart.join (x) (y) (by exact d))) (z)))
    {f} (h : ((Chart.join ((Chart.join (y) (x) (by exact Apart.symm d))) (z) (by exact (apart_join_l (Apart.symm d)).mpr ⟨((apart_join_l d).mp e).right, ((apart_join_l d).mp e).left⟩))).Plays f a) :
    ((Chart.join ((Chart.join (x) (y) (by exact d))) (z) (by exact (apart_join_l d).mpr ⟨((apart_join_l d).mp e).left, ((apart_join_l d).mp e).right⟩))).Plays ((Slot.revTest X Z).op f) a := by
  unfold Slot.revTest
  refine iso _ _ ((path_swap d.symm).mul (path_id z.word)) ?_ ?_ h
  · change (Sheet.Arr.comp _ (y.inc * x.inc * z.inc)) = (Sheet.Arr.comp (x.inc * y.inc * z.inc) _)
    (focus (rewrite [← comp_mul_comp, ← comp_mul_comp, id_comp, comp_id, swap_nat_on y.i x.i]; rotate_left; exact src_inc z; exact tgt_inc z; exact Eq.trans (tgt_swap X X) (Eq.symm (Eq.trans (src_mul x.inc y.inc) (Eq.trans (congrArg (fun x => x * y.inc.src) (src_inc x)) (congrArg (fun x => X * x) (src_inc y))))); exact Eq.trans (tgt_id Z) (Eq.symm (src_inc z)); exact Eq.trans (Eq.trans (tgt_mul y.inc x.inc) (Eq.trans (congrArg (fun x_1 => x_1 * x.inc.tgt) (tgt_inc y)) (congrArg (fun x => y.word.ob * x) (tgt_inc x)))) (Eq.symm (src_swap y.word.ob x.word.ob)); exact Eq.trans (tgt_inc z) (Eq.symm (src_id z.word.ob)); try with_reducible rfl))
  · change (Sheet.Arr.comp _ (y.pr * x.pr * z.pr)) = (Sheet.Arr.comp (x.pr * y.pr * z.pr) _)
    (focus (rewrite [← comp_mul_comp, ← comp_mul_comp, id_comp, comp_id, swap_nat_on y.p x.p]; rotate_left; exact src_pr z; exact tgt_pr z; exact Eq.trans (tgt_swap y.word.ob x.word.ob) (Eq.symm (Eq.trans (src_mul x.pr y.pr) (Eq.trans (congrArg (fun x => x * y.pr.src) (src_pr x)) (congrArg (fun x_1 => x.word.ob * x_1) (src_pr y))))); exact Eq.trans (tgt_id z.word.ob) (Eq.symm (src_pr z)); exact Eq.trans (Eq.trans (tgt_mul y.pr x.pr) (Eq.trans (congrArg (fun x_1 => x_1 * x.pr.tgt) (tgt_pr y)) (congrArg (fun x => X * x) (tgt_pr x)))) (Eq.symm (src_swap X X)); exact Eq.trans (tgt_pr z) (Eq.symm (src_id Z)); try with_reducible rfl))

lemma plays_amp {x' : Chart X} {y' : Chart Y} (d : (Chart.Apart (x) (y))) (e : (Chart.Apart (x') (y')))
    (k : (Chart.Apart ((Chart.join (x) (y) (by exact d))) ((Chart.join (x') (y') (by exact e))))) {f} (h : ((Chart.join (x) (x') (by exact ((apart_join_l d).mp ((apart_join_r e).mp k).left).left))).Plays f a) :
    ((Chart.join ((Chart.join (x) (y) (by exact d))) (((Chart.join (x') (y') (by exact e)))) (by exact (apart_join_r e).mpr ⟨(apart_join_l d).mpr ⟨((apart_join_l d).mp ((apart_join_r e).mp k).left).left, ((apart_join_l d).mp ((apart_join_r e).mp k).left).right⟩, (apart_join_l d).mpr ⟨((apart_join_l d).mp ((apart_join_r e).mp k).right).left, ((apart_join_l d).mp ((apart_join_r e).mp k).right).right⟩⟩))).Plays ((Slot.amp X Y).op f) a := by
  simp only [Slot.amp, Slot.comp_op]
  apply plays_assoc
  apply plays_right
  apply plays_mid
  exact h
  all_goals (first | exact (apart_join_l d).mpr ⟨((apart_join_l d).mp ((apart_join_r e).mp k).left).left, ((apart_join_l d).mp ((apart_join_r e).mp k).left).right⟩ | exact (apart_join_r e).mpr ⟨(apart_join_l d).mpr ⟨((apart_join_l d).mp ((apart_join_r e).mp k).left).left, ((apart_join_l d).mp ((apart_join_r e).mp k).left).right⟩, (apart_join_l d).mpr ⟨((apart_join_l d).mp ((apart_join_r e).mp k).right).left, ((apart_join_l d).mp ((apart_join_r e).mp k).right).right⟩⟩)

lemma plays_ampTest {x' : Chart X} {y' : Chart Y} (d : (Chart.Apart (x) (y))) (e : (Chart.Apart (x') (y')))
    (k : (Chart.Apart ((Chart.join (x) (y) (by exact d))) ((Chart.join (x') (y') (by exact e))))) (l : (Chart.Apart ((Chart.join ((Chart.join (x) (y) (by exact d))) (((Chart.join (x') (y') (by exact e)))) (by exact (apart_join_r e).mpr ⟨(apart_join_l d).mpr ⟨((apart_join_l d).mp ((apart_join_r e).mp k).left).left, ((apart_join_l d).mp ((apart_join_r e).mp k).left).right⟩, (apart_join_l d).mpr ⟨((apart_join_l d).mp ((apart_join_r e).mp k).right).left, ((apart_join_l d).mp ((apart_join_r e).mp k).right).right⟩⟩))) (z)))
    {f} (h : ((Chart.join (x) (x') (by exact ((apart_join_l d).mp ((apart_join_r e).mp k).left).left))).Plays f a) :
    ((Chart.join ((Chart.join ((Chart.join (x) (y) (by exact d))) (((Chart.join (x') (y') (by exact e)))) (by exact (apart_join_r e).mpr ⟨(apart_join_l d).mpr ⟨((apart_join_l d).mp ((apart_join_r e).mp k).left).left, ((apart_join_l d).mp ((apart_join_r e).mp k).left).right⟩, (apart_join_l d).mpr ⟨((apart_join_l d).mp ((apart_join_r e).mp k).right).left, ((apart_join_l d).mp ((apart_join_r e).mp k).right).right⟩⟩))) (z) (by exact (apart_join_l ((apart_join_r e).mpr ⟨(apart_join_l d).mpr ⟨((apart_join_l d).mp ((apart_join_r e).mp k).left).left, ((apart_join_l d).mp ((apart_join_r e).mp k).left).right⟩, (apart_join_l d).mpr ⟨((apart_join_l d).mp ((apart_join_r e).mp k).right).left, ((apart_join_l d).mp ((apart_join_r e).mp k).right).right⟩⟩)).mpr ⟨(apart_join_l d).mpr ⟨((apart_join_l d).mp ((apart_join_l ((apart_join_r e).mpr ⟨(apart_join_l d).mpr ⟨((apart_join_l d).mp ((apart_join_r e).mp k).left).left, ((apart_join_l d).mp ((apart_join_r e).mp k).left).right⟩, (apart_join_l d).mpr ⟨((apart_join_l d).mp ((apart_join_r e).mp k).right).left, ((apart_join_l d).mp ((apart_join_r e).mp k).right).right⟩⟩)).mp l).left).left, ((apart_join_l d).mp ((apart_join_l ((apart_join_r e).mpr ⟨(apart_join_l d).mpr ⟨((apart_join_l d).mp ((apart_join_r e).mp k).left).left, ((apart_join_l d).mp ((apart_join_r e).mp k).left).right⟩, (apart_join_l d).mpr ⟨((apart_join_l d).mp ((apart_join_r e).mp k).right).left, ((apart_join_l d).mp ((apart_join_r e).mp k).right).right⟩⟩)).mp l).left).right⟩, (apart_join_l e).mpr ⟨((apart_join_l e).mp ((apart_join_l ((apart_join_r e).mpr ⟨(apart_join_l d).mpr ⟨((apart_join_l d).mp ((apart_join_r e).mp k).left).left, ((apart_join_l d).mp ((apart_join_r e).mp k).left).right⟩, (apart_join_l d).mpr ⟨((apart_join_l d).mp ((apart_join_r e).mp k).right).left, ((apart_join_l d).mp ((apart_join_r e).mp k).right).right⟩⟩)).mp l).right).left, ((apart_join_l e).mp ((apart_join_l ((apart_join_r e).mpr ⟨(apart_join_l d).mpr ⟨((apart_join_l d).mp ((apart_join_r e).mp k).left).left, ((apart_join_l d).mp ((apart_join_r e).mp k).left).right⟩, (apart_join_l d).mpr ⟨((apart_join_l d).mp ((apart_join_r e).mp k).right).left, ((apart_join_l d).mp ((apart_join_r e).mp k).right).right⟩⟩)).mp l).right).right⟩⟩))).Plays ((Slot.ampTest X Y Z).op f) a := by
  rw [Slot.ampTest, Slot.comp_op]; exact plays_right l (plays_amp d e k h)
section
variable {x y z : Chart X} {u v : Chart Y}

lemma plays_test₁ (d : (Chart.Apart (x) (y))) (e : (Chart.Apart (u) (v))) (k : (Chart.Apart (z) ((Chart.join (u) (v) (by exact e)))))
    (l : (Chart.Apart ((Chart.join (x) (y) (by exact d))) ((Chart.join (z) (((Chart.join (u) (v) (by exact e)))) (by exact (apart_join_r e).mpr ⟨((apart_join_r e).mp k).left, ((apart_join_r e).mp k).right⟩))))) {f} (h : ((Chart.join ((Chart.join (x) (z) (by exact ((apart_join_l d).mp ((apart_join_r ((apart_join_r e).mpr ⟨((apart_join_r e).mp k).left, ((apart_join_r e).mp k).right⟩)).mp l).left).left))) (u) (by exact (apart_join_l ((apart_join_l d).mp ((apart_join_r ((apart_join_r e).mpr ⟨((apart_join_r e).mp k).left, ((apart_join_r e).mp k).right⟩)).mp l).left).left).mpr ⟨((apart_join_l d).mp ((apart_join_r e).mp ((apart_join_r ((apart_join_r e).mpr ⟨((apart_join_r e).mp k).left, ((apart_join_r e).mp k).right⟩)).mp l).right).left).left, ((apart_join_r e).mp k).left⟩))).Plays f a) :
    ((Chart.join ((Chart.join (x) (y) (by exact d))) (((Chart.join (z) (((Chart.join (u) (v) (by exact e)))) (by exact (apart_join_r e).mpr ⟨((apart_join_r e).mp k).left, ((apart_join_r e).mp k).right⟩)))) (by exact (apart_join_r ((apart_join_r e).mpr ⟨((apart_join_r e).mp k).left, ((apart_join_r e).mp k).right⟩)).mpr ⟨(apart_join_l d).mpr ⟨((apart_join_l d).mp ((apart_join_r ((apart_join_r e).mpr ⟨((apart_join_r e).mp k).left, ((apart_join_r e).mp k).right⟩)).mp l).left).left, ((apart_join_l d).mp ((apart_join_r ((apart_join_r e).mpr ⟨((apart_join_r e).mp k).left, ((apart_join_r e).mp k).right⟩)).mp l).left).right⟩, (apart_join_r e).mpr ⟨(apart_join_l d).mpr ⟨((apart_join_l d).mp ((apart_join_r e).mp ((apart_join_r ((apart_join_r e).mpr ⟨((apart_join_r e).mp k).left, ((apart_join_r e).mp k).right⟩)).mp l).right).left).left, ((apart_join_l d).mp ((apart_join_r e).mp ((apart_join_r ((apart_join_r e).mpr ⟨((apart_join_r e).mp k).left, ((apart_join_r e).mp k).right⟩)).mp l).right).left).right⟩, (apart_join_l d).mpr ⟨((apart_join_l d).mp ((apart_join_r e).mp ((apart_join_r ((apart_join_r e).mpr ⟨((apart_join_r e).mp k).left, ((apart_join_r e).mp k).right⟩)).mp l).right).right).left, ((apart_join_l d).mp ((apart_join_r e).mp ((apart_join_r ((apart_join_r e).mpr ⟨((apart_join_r e).mp k).left, ((apart_join_r e).mp k).right⟩)).mp l).right).right).right⟩⟩⟩))).Plays ((Slot.test₁ X Y).op f) a := by
  simp only [Slot.test₁, Slot.comp_op]
  apply plays_mid
  apply plays_assoc
  apply plays_assoc
  apply plays_right
  exact h
  all_goals simp only [apart_join_l, apart_join_r] at l k ⊢ <;> tauto

lemma plays_test₂ (d : (Chart.Apart (x) (y))) (e : (Chart.Apart (u) (v))) (k : (Chart.Apart (z) ((Chart.join (u) (v) (by exact e)))))
    (l : (Chart.Apart ((Chart.join (x) (y) (by exact d))) ((Chart.join (z) (((Chart.join (u) (v) (by exact e)))) (by exact (apart_join_r e).mpr ⟨((apart_join_r e).mp k).left, ((apart_join_r e).mp k).right⟩))))) {f} (h : ((Chart.join ((Chart.join (y) (z) (by exact ((apart_join_l d).mp ((apart_join_r ((apart_join_r e).mpr ⟨((apart_join_r e).mp k).left, ((apart_join_r e).mp k).right⟩)).mp l).left).right))) (v) (by exact (apart_join_l ((apart_join_l d).mp ((apart_join_r ((apart_join_r e).mpr ⟨((apart_join_r e).mp k).left, ((apart_join_r e).mp k).right⟩)).mp l).left).right).mpr ⟨((apart_join_l d).mp ((apart_join_r e).mp ((apart_join_r ((apart_join_r e).mpr ⟨((apart_join_r e).mp k).left, ((apart_join_r e).mp k).right⟩)).mp l).right).right).right, ((apart_join_r e).mp k).right⟩))).Plays f a) :
    ((Chart.join ((Chart.join (x) (y) (by exact d))) (((Chart.join (z) (((Chart.join (u) (v) (by exact e)))) (by exact (apart_join_r e).mpr ⟨((apart_join_r e).mp k).left, ((apart_join_r e).mp k).right⟩)))) (by exact (apart_join_r ((apart_join_r e).mpr ⟨((apart_join_r e).mp k).left, ((apart_join_r e).mp k).right⟩)).mpr ⟨(apart_join_l d).mpr ⟨((apart_join_l d).mp ((apart_join_r ((apart_join_r e).mpr ⟨((apart_join_r e).mp k).left, ((apart_join_r e).mp k).right⟩)).mp l).left).left, ((apart_join_l d).mp ((apart_join_r ((apart_join_r e).mpr ⟨((apart_join_r e).mp k).left, ((apart_join_r e).mp k).right⟩)).mp l).left).right⟩, (apart_join_r e).mpr ⟨(apart_join_l d).mpr ⟨((apart_join_l d).mp ((apart_join_r e).mp ((apart_join_r ((apart_join_r e).mpr ⟨((apart_join_r e).mp k).left, ((apart_join_r e).mp k).right⟩)).mp l).right).left).left, ((apart_join_l d).mp ((apart_join_r e).mp ((apart_join_r ((apart_join_r e).mpr ⟨((apart_join_r e).mp k).left, ((apart_join_r e).mp k).right⟩)).mp l).right).left).right⟩, (apart_join_l d).mpr ⟨((apart_join_l d).mp ((apart_join_r e).mp ((apart_join_r ((apart_join_r e).mpr ⟨((apart_join_r e).mp k).left, ((apart_join_r e).mp k).right⟩)).mp l).right).right).left, ((apart_join_l d).mp ((apart_join_r e).mp ((apart_join_r ((apart_join_r e).mpr ⟨((apart_join_r e).mp k).left, ((apart_join_r e).mp k).right⟩)).mp l).right).right).right⟩⟩⟩))).Plays ((Slot.test₂ X Y).op f) a := by
  simp only [Slot.test₂, Slot.comp_op]
  apply plays_assoc'
  apply plays_left
  apply plays_assoc
  apply plays_assoc
  apply plays_mid
  exact h
  all_goals simp only [apart_join_l, apart_join_r] at l k ⊢ <;> tauto
end
end Chart
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
end
end
end

-- C08.Approx.Decision.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
open Split Sheet Ob Arr Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Classical
variable {C : Sheet} [C.Tensor] [C.Length] [C.Rectangle]
variable [C.Ab] [C.FlatRects] [C.ProductLength] [C.Ranked] [Ready C]
variable {K L : Type} [MetricSpace K] [Group K] [Fintype L]
  {g : Grid K} {t : Tune g L}
variable {M : Contest C t} {I : Type} [LinearOrder I] {G : Web I t.d}
  {W : Arena M.input G} {η : ℝ} {S : Solution W η}
namespace Template
open Wing Tile Chart Word
variable (T : Template M S) (P : Stock S)

def near : (T.V * T.Y).End :=
  (Slot.right _ _).op ((Slot.ofEq (mul_assoc M.X T.F T.A)).op ((Slot.swap _ _).op T.d))

def far : (T.V * T.Y).End :=
  (Slot.ofEq (mul_assoc ..).symm).op <|
    (Slot.left M.X _).op <|
    (Slot.ofEq (mul_assoc ..).symm).op <|
    (Slot.left T.F _).op T.d

def part₁ (f : (T.V * T.Y).End) : (T.V * T.V * T.H).End :=
  (Slot.ofEq (mul_assoc ..)).op <|
    (Slot.right _ T.Y).op <|
    (Slot.mid T.V T.V T.Y).op f

def part₂ (f : (T.V * T.Y).End) : (T.V * T.V * T.H).End :=
  (Slot.ofEq (mul_assoc ..).symm).op <|
    (Slot.left T.V _).op <|
    (Slot.ofEq (mul_assoc ..)).op <|
    (Slot.mid T.V T.Y T.Y).op f

def connector : (T.V * T.V * T.H).End :=
  (Slot.left _ _).op <| (Slot.amp _ T.F).op <|
    weighted M.p fun l => (S.q (M.k l)).val

def digit : Key → (T.V * T.V * T.H).End
  | some .x => T.part₁ T.near
  | some .y => T.part₁ T.far
  | some .r => T.part₂ T.near
  | some .s => T.part₂ T.far
  | none => T.connector

def test := g.encode T.digit

lemma near_plays (v c b) :
    ((Chart.join (T.node P v) (T.fin P (aux c b)) (by exact node_fin T P v c b))).Plays T.near (P.D v (here v)) := by
  unfold near node spec
  apply plays_right
  apply plays_assoc
  apply plays_swap
  exact T.plays_pair ..
  all_goals exact (apart_join_r (spec._proof_1 T P v)).mpr ⟨point_tail T P (here v), Chart.Apart.symm (root_point T P v (here v))⟩

lemma far_plays (v c b) :
    ((Chart.join (T.node P v) (T.fin P (aux c b)) (by exact node_fin T P v c b))).Plays T.far (P.D v (aux c b)) := by
  have d := T.node_fin P v c b
  unfold node spec at d
  have d₂ := ((Chart.apart_join_l _).mp d).2
  unfold far node spec
  apply plays_assoc'
  apply plays_left
  apply plays_assoc'
  apply plays_left
  exact T.plays_pair ..
  all_goals (first | exact (apart_join_l (spec._proof_1 T P v)).mpr ⟨((apart_join_l (spec._proof_1 T P v)).mp d₂).left, ((apart_join_l (spec._proof_1 T P v)).mp d₂).right⟩ | exact d)
variable {T P}

lemma part₁_plays (a : Layout) {f z}
    (h : ((Chart.join (T.node P a.v) (T.fin P (aux a.c false)) (by exact node_fin T P a.v a.c false))).Plays f z) :
    (T.triple P a).Plays (T.part₁ f) z := by
  unfold triple adj part₁
  apply plays_assoc
  apply plays_right
  apply plays_mid
  exact h
  all_goals (first | exact (apart_join_l (layout_sep T P a)).mpr ⟨node_fin T P a.v a.c false, node_fin T P a.u a.c false⟩ | exact (apart_join_r (adj_sep T P a.c)).mpr ⟨(apart_join_l (layout_sep T P a)).mpr ⟨node_fin T P a.v a.c false, node_fin T P a.u a.c false⟩, (apart_join_l (layout_sep T P a)).mpr ⟨node_fin T P a.v a.c true, node_fin T P a.u a.c true⟩⟩)

lemma part₂_plays (a : Layout) {f z}
    (h : ((Chart.join (T.node P a.u) (T.fin P (aux a.c true)) (by exact node_fin T P a.u a.c true))).Plays f z) :
    (T.triple P a).Plays (T.part₂ f) z := by
  unfold triple adj part₂
  apply plays_assoc'
  apply plays_left
  apply plays_assoc
  apply plays_mid
  exact h
  all_goals (first | exact (apart_join_l ((apart_join_r (adj_sep T P a.c)).mp ?h.d).left).mpr ⟨node_fin T P a.u a.c true, adj_sep T P a.c⟩ | exact (apart_join_r (adj_sep T P a.c)).mpr ⟨node_fin T P a.u a.c false, node_fin T P a.u a.c true⟩ | exact (apart_join_r (adj_sep T P a.c)).mpr ⟨(apart_join_l (layout_sep T P a)).mpr ⟨node_fin T P a.v a.c false, node_fin T P a.u a.c false⟩, (apart_join_l (layout_sep T P a)).mpr ⟨node_fin T P a.v a.c true, node_fin T P a.u a.c true⟩⟩)
variable (T P)

lemma connector_base (c) :
    (T.adj P c).Plays
      ((Slot.amp _ T.F).op (weighted M.p fun l => (S.q (M.k l)).val))
      (P.connector c) := by
  have ne := P.pin_inj.ne (show aux c false ≠ aux c true by simp)
  have d := T.adj_sep P c
  unfold fin at d
  unfold adj fin
  apply plays_amp
  · unfold Stock.connector Input.digit weighted
    refine plays_sum (fun i _ => Plays.mul ?_ ?_)
    · exact plays_natCast ..
    · exact Contest.point_pair ne _
  all_goals exact (apart_join_r (point_tail T P (aux c true))).mpr ⟨(apart_join_l (point_tail T P (aux c false))).mpr ⟨((apart_join_l (point_tail T P (aux c false))).mp ((apart_join_r (point_tail T P (aux c true))).mp d).left).left, ((apart_join_l (point_tail T P (aux c false))).mp ((apart_join_r (point_tail T P (aux c true))).mp d).left).right⟩, (apart_join_l (point_tail T P (aux c false))).mpr ⟨((apart_join_l (point_tail T P (aux c false))).mp ((apart_join_r (point_tail T P (aux c true))).mp d).right).left, ((apart_join_l (point_tail T P (aux c false))).mp ((apart_join_r (point_tail T P (aux c true))).mp d).right).right⟩⟩

lemma connector_plays (a : Layout) :
    (T.triple P a).Plays T.connector (P.connector a.c) := by
  unfold connector triple
  exact plays_left (by exact (apart_join_l (layout_sep T P a)).mpr ⟨node_adj T P a.v a.c, node_adj T P a.u a.c⟩) (T.connector_base ..)

lemma digit_plays (a : Layout) (i) :
    (T.triple P a).Plays (T.digit i) (P.digit a i) := by
  rcases i with _|i
  · exact T.connector_plays ..
  cases i
  · exact part₁_plays _ (T.near_plays ..)
  · exact part₁_plays _ (T.far_plays ..)
  · exact part₂_plays _ (T.near_plays ..)
  · exact part₂_plays _ (T.far_plays ..)

lemma plays_test (a : Layout) :
    (T.triple P a).Plays T.test (P.test a) := by
  unfold test Stock.test Grid.encode
  exact plays_sum fun i _ => (plays_natCast ..).mul (T.digit_plays ..)

def reverse (a : Layout) : Layout := ⟨a.u,a.v,a.ne.symm,a.c⟩

lemma plays_rev_test (a : Layout) :
    (T.triple P a).Plays ((Slot.revTest _ _).op T.test) (P.test (reverse a)) :=
  plays_rev (by exact layout_sep T P a) (by exact (apart_join_l (layout_sep T P a)).mpr ⟨node_adj T P a.v a.c, node_adj T P a.u a.c⟩) (T.plays_test P (reverse a))

def l₁ : Layout := ⟨0,2,by decide,false⟩

def l₂ : Layout := ⟨1,2,by decide,true⟩
variable {T P}

lemma first {f z} (h : (T.triple P l₁).Plays f z) :
    (T.pair P).Plays ((Slot.test₁ _ _).op f) z :=
  plays_test₁ (by exact apart01 T P) (by exact apartTF T P) (by exact (apart_join_r (apartTF T P)).mpr ⟨node_adj T P 2 false, node_adj T P 2 true⟩) (by exact (apart_join_r ((apart_join_r (apartTF T P)).mpr ⟨((apart_join_r (apartTF T P)).mp ((apart_join_r (apartTF T P)).mpr ⟨node_adj T P 2 false, node_adj T P 2 true⟩)).left, ((apart_join_r (apartTF T P)).mp ((apart_join_r (apartTF T P)).mpr ⟨node_adj T P 2 false, node_adj T P 2 true⟩)).right⟩)).mpr ⟨(apart_join_l (apart01 T P)).mpr ⟨apart02 T P, apart12 T P⟩, (apart_join_r (apartTF T P)).mpr ⟨(apart_join_l (apart01 T P)).mpr ⟨node_adj T P 0 false, node_adj T P 1 false⟩, (apart_join_l (apart01 T P)).mpr ⟨node_adj T P 0 true, node_adj T P 1 true⟩⟩⟩) h

lemma second {f z} (h : (T.triple P l₂).Plays f z) :
    (T.pair P).Plays ((Slot.test₂ _ _).op f) z :=
  plays_test₂ (by exact apart01 T P) (by exact apartTF T P) (by exact (apart_join_r (apartTF T P)).mpr ⟨node_adj T P 2 false, node_adj T P 2 true⟩) (by exact (apart_join_r ((apart_join_r (apartTF T P)).mpr ⟨((apart_join_r (apartTF T P)).mp ((apart_join_r (apartTF T P)).mpr ⟨node_adj T P 2 false, node_adj T P 2 true⟩)).left, ((apart_join_r (apartTF T P)).mp ((apart_join_r (apartTF T P)).mpr ⟨node_adj T P 2 false, node_adj T P 2 true⟩)).right⟩)).mpr ⟨(apart_join_l (apart01 T P)).mpr ⟨apart02 T P, apart12 T P⟩, (apart_join_r (apartTF T P)).mpr ⟨(apart_join_l (apart01 T P)).mpr ⟨node_adj T P 0 false, node_adj T P 1 false⟩, (apart_join_l (apart01 T P)).mpr ⟨node_adj T P 0 true, node_adj T P 1 true⟩⟩⟩) h

lemma low_pair {f} {a b : Layout} (hη : 0 ≤ η) (ne : a.c ≠ b.c)
    (h : (T.triple P l₁).Plays f (P.test a)) (k : (T.triple P l₂).Plays f (P.test b)) :
    LowComm (25*η) T.V T.H f := by
  have e := (((first h).mul (second k)).sub ((second k).mul (first h))).rank
  have z := P.test_low hη ne
  rw [← T.pair_cut P, cm, e, Chart.mass_cut, ← mul_div_assoc] at z
  exact (div_le_div_iff_of_pos_right (T.pair P).word.pos).mp z
variable (T P)

include P in
lemma low (hη : 0 ≤ η) : LowComm (25*η) T.V T.H T.test :=
  low_pair hη (by decide) (T.plays_test P _) (T.plays_test P _)

include P in
lemma low_rev (hη : 0 ≤ η) : LowComm (25*η) T.V T.H ((Slot.revTest _ _).op T.test) :=
  low_pair hη (by decide) (T.plays_rev_test P _) (T.plays_rev_test P _)
end Template
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
end
end
end

-- C08.Approx.Quality.lean
section
section
noncomputable section
open Finset
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
open Finset
open Finset Tag Wing Tile
open scoped Classical
section
variable {R : Type*} [Ring R] [Lab R]

private lemma read_group {J : Type} {V : J → Cut R} (dir : Cut.Direct V) {U : Cut R}
    (sub : ∀ i, V i ≤ U) (s : Finset J) (m d n p : R)
    (hit : ∀ i ∈ s, (V i).Fixed p)
    (eig : ∀ i ∈ s, V i ≤ ker (m - n)) :
    (∑ i ∈ s, mass (V i)) ≤
      (out p U - out ((d - n)*p) U) + out (d - m) U := by
  rw [← dir.mass_sup s, out.mul]
  let C := s.sup V
  have cp : C ≤ U.map p := Finset.sup_le fun i hi x hx =>
    Cut.mem_map.mpr ⟨x, sub i hx, hit i hi hx⟩
  have eq : out (d - n) C = out (d - m) C := by
    have k : C ≤ ker (m - n) := Finset.sup_le eig
    refine out.congr (fun x hx => ?_)
    have e := mem_ker.mp (k hx)
    rw [sub_mul, sub_eq_zero] at e
    rw [sub_mul, sub_mul, e]
  have h := out.lipschitz (d - n) cp
  rw [eq] at h
  change mass C ≤ (mass (U.map p) - _) + _
  linarith only [h, out.mono (d - m) (show C ≤ U from Finset.sup_le fun i _ => sub i)]
end
variable {K L I : Type} [MetricSpace K] [Group K] [Fintype L]
variable {g : Grid K} {t : Tune g L}
variable {R : Type*} [Ring R] [Lab R]
variable {E : Input t R} {G : Web I t.d} [LinearOrder I]
variable {W : Arena E G} {η : ℝ} {S : Solution W η}

def Solution.tuple (S : Solution W η) (l : Tag → L) : g.Tuple
  | some i => S.q (E.k (l (link i)))
  | none => S.q (E.k (l (Tag.side .v)))

def Grid.ball (g : Grid K) (k : L → K) (j : g.Tuple) :=
  univ.filter fun l => dist (k l) (g.value j) ≤ g.ε
namespace Stock
variable (P : Stock S) (a : Layout)

def sq : Square W S.good :=
  ⟨P.all, _, _, P.nice a.v, P.nice a.u, P.pin ∘ a.w, P.pin_inj.comp a.inj,
   fun _ => P.pin_outside _⟩

def joint := (P.sq a).joint S.j S.j

lemma joint_sub (l) : P.joint a l ≤ P.U := (P.sq a).sub ..

def cap (j : g.Tuple) :=
  ∑ b ∈ g.ball E.k j, E.p (P.pin (here a.v)) (P.pin (here a.u)) b

lemma cap_joint [Bi K] {l} (hl : l ∈ (P.sq a).heavy S.j S.j) :
    (P.joint a l).Fixed (P.cap a (S.tuple l)) := by
  have h := (P.sq a).heavy_sync S.hj (G.self _) hl
  simp only [Sync, W.self, inv_one, one_mul, mul_one] at h
  have mem : l (side .u) ∈ g.ball E.k (S.tuple l) :=
    mem_filter.mpr ⟨mem_univ _, g.decode S.close h⟩
  intro v hv
  have p := (P.sq a).pick S.j S.j l (side .u)
  rw [cap, sum_mul, sum_eq_single_of_mem _ mem]
  · exact p.fix hv
  · exact fun b _ ne => p.kill ne hv

def modelDigit : Key → R
  | some i => P.model (a.src i) (a.w i)
  | none => P.connector a.c

lemma modelDigit_joint (l k) {x} (hx : x ∈ P.joint a l) :
    P.modelDigit a k * x = ↑(S.tuple l k).val * x := by
  let n := fun b => (S.q (E.k b)).val
  cases k with
  | none => exact ((P.sq a).pick S.j S.j l (side .v)).act n hx
  | some i =>
    have pick : Pick (P.joint a l) (E.p (P.site (a.src i) S.j) (P.pin (a.w i)))
        (l (link i)) := by
      have h := (P.sq a).pick S.j S.j l (link i)
      cases i <;> exact h
    exact (P.tile (core (a.src i))).act
      ((P.joint_sub a l).trans (P.sub_tile _)) pick n hx

def modelTest := g.encode (P.modelDigit a)

lemma model_joint (l) :
    P.joint a l ≤ ker (P.modelTest a - ↑(g.code (S.tuple l))) := by
  intro x hx
  rw [mem_ker, sub_mul, sub_eq_zero, modelTest, Grid.encode, sum_mul]
  have e : g.code (S.tuple l) = ∑ k, g.wt k * (S.tuple l k).val := rfl
  rw [e, Nat.cast_sum, sum_mul]
  exact sum_congr rfl fun k _ => by
    rw [Nat.cast_mul, mul_assoc, mul_assoc, P.modelDigit_joint a _ _ hx]

lemma test_error :
    out (P.test a - P.modelTest a) P.U ≤ (4*(20*g.ρ)) * mass P.U := by
  rw [test, modelTest, Grid.encode, Grid.encode, ← sum_sub_distrib]
  apply (out.sum_le ..).trans
  simp only [← mul_sub]
  rw [Fintype.sum_option, digit, modelDigit, sub_self, mul_zero, out.zero, zero_add]
  apply le_trans (b := ∑ _ : Pin, 20*g.ρ * mass P.U)
  · exact sum_le_sum fun i _ => (out.mul_le ..).trans (P.error ..)
  · simp [card_pin, mul_assoc]

def score (j : g.Tuple) :=
  out (P.cap a j) P.U - out ((P.test a - ↑(g.code j))*P.cap a j) P.U
variable [Bi K]

private lemma fiber (j : g.Tuple) :
    ∑ l ∈ ((P.sq a).heavy S.j S.j).filter (S.tuple · = j), mass (P.joint a l) ≤
      P.score a j + (4*(20*g.ρ)) * mass P.U := by
  unfold score
  apply le_trans _ (add_le_add (le_refl _) (P.test_error a))
  apply read_group ((P.sq a).direct S.j S.j) (P.joint_sub a)
  · intro l hl
    obtain ⟨m,rfl⟩ := mem_filter.mp hl
    exact P.cap_joint a m
  · intro l hl
    obtain ⟨_,rfl⟩ := mem_filter.mp hl
    exact P.model_joint a l

theorem quality [Nonempty L] :
    (1 - g.ε) * mass P.U ≤ ∑ j, P.score a j := by
  have h : (1 - t.ξ) * mass P.U ≤
      ∑ l ∈ (P.sq a).heavy S.j S.j, mass (P.joint a l) :=
    (P.sq a).heavy_bound S.hj S.hj
  rw [← sum_fiberwise _ S.tuple] at h
  have k := h.trans (sum_le_sum fun j _ => P.fiber a j)
  have sz := g.size_tuple
  unfold size at sz
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sz, ← mul_assoc] at k
  have b : t.ξ + (g.n : ℝ)^5 * (4 * (20 * g.ρ)) ≤ g.ε :=
    (add_le_add t.xi_le le_rfl).trans g.budget
  linarith only [k, mul_le_mul_of_nonneg_right b (mass_nn P.U)]
end Stock
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
end
end
end

-- C08.Approx.Achieve.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
open Split Sheet Ob Arr Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Classical
variable {C : Sheet} [C.Tensor] [C.Length] [C.Rectangle]
variable [C.Ab] [C.FlatRects] [C.ProductLength] [C.Ranked] [Ready C]
variable {K L : Type} [MetricSpace K] [Group K] [Fintype L]
  {g : Grid K} {t : Tune g L}
variable {M : Contest C t} {I : Type} [LinearOrder I] {G : Web I t.d}
  {W : Arena M.input G} {η : ℝ} {S : Solution W η}
namespace Template
open Wing Tile Chart Word
variable (T : Template M S) (P : Stock S)

def cap (j : g.Tuple) :=
  (Slot.ampTest M.X T.spectator T.H).op (∑ b ∈ g.ball M.k j, M.p b)

lemma plays_cap (a : Layout) (j) :
    (T.triple P a).Plays (T.cap j) (P.cap a j) := by
  have ne := P.pin_inj.ne (show here a.v ≠ here a.u from fun h => a.ne (Wing.here.inj h))
  have d := T.layout_sep P a
  have e := T.node_adj P a.v a.c
  have f := T.node_adj P a.u a.c
  unfold node at d e f
  unfold triple node cap
  refine plays_ampTest (by exact point_spec T P a.v) (by exact point_spec T P a.u) d (by exact (apart_join_l ((apart_join_r (point_spec T P a.u)).mpr ⟨(apart_join_l (point_spec T P a.v)).mpr ⟨((apart_join_l (point_spec T P a.v)).mp ((apart_join_r (point_spec T P a.u)).mp d).left).left, ((apart_join_l (point_spec T P a.v)).mp ((apart_join_r (point_spec T P a.u)).mp d).left).right⟩, (apart_join_l (point_spec T P a.v)).mpr ⟨((apart_join_l (point_spec T P a.v)).mp ((apart_join_r (point_spec T P a.u)).mp d).right).left, ((apart_join_l (point_spec T P a.v)).mp ((apart_join_r (point_spec T P a.u)).mp d).right).right⟩⟩)).mpr ⟨(apart_join_l (point_spec T P a.v)).mpr ⟨((apart_join_l (point_spec T P a.v)).mp e).left, ((apart_join_l (point_spec T P a.v)).mp e).right⟩, (apart_join_l (point_spec T P a.u)).mpr ⟨((apart_join_l (point_spec T P a.u)).mp f).left, ((apart_join_l (point_spec T P a.u)).mp f).right⟩⟩) ?_
  unfold Stock.cap
  exact plays_sum fun i _ => Contest.point_pair ne _

def ratio := ((pairHost T.V T.H).rk / (T.V*T.V*T.H).rk) / (T.pair P).word.ob.rk

lemma Vpos : 0 < T.V.rk := by rw [V, rk_mul, T.rankSpectator, mul_one]; exact M.pos

lemma triple_pos : 0 < (T.V*T.V*T.H).rk := by
  rw [rk_mul,rk_mul,T.rankAux,mul_one]
  exact mul_pos T.Vpos T.Vpos

lemma ratio_pos : 0 < T.ratio P := by
  refine div_pos (div_pos ?_ T.triple_pos) (T.pair P).word.pos
  rw [pairHost, rk_mul, rk_mul T.V T.V, rk_mul T.V (T.H*T.H), rk_mul T.H T.H, T.rankAux, one_mul, mul_one]
  exact mul_pos (mul_pos T.Vpos T.Vpos) T.Vpos

lemma rank_first {f z} (h : (T.triple P l₁).Plays f z) :
    out z P.U = len f.arr * T.ratio P := by
  rw [← T.pair_cut P, (first h).rank, Slot.len_op, ratio, mul_div_assoc]

lemma mass_ratio : mass P.U = (T.V*T.V*T.H).rk * T.ratio P := by
  rw [← T.pair_cut P, Chart.mass_cut, ratio, ← mul_div_assoc, mul_div_cancel₀ _ T.triple_pos.ne']

def value (j : g.Tuple) :=
  len ((T.test - ↑(g.code j)).arr.ker ⊓ (T.cap j).arr.im)

lemma value_score (j) : P.score l₁ j = T.value j * T.ratio P := by
  have p := T.plays_cap P l₁ j
  have q := ((T.plays_test P l₁).sub (plays_natCast _ (g.code j))).mul p
  rw [Stock.score, T.rank_first _ p, T.rank_first _ q, ← sub_mul,
    nullity_end, sub_sub_cancel, inf_comm, value]

include P in
theorem reads [Bi K] [Nonempty L] :
    Reads g.ε M.X M.p M.k g.code g.value T.spectator T.H T.test := by
  have h := P.quality l₁
  simp only [T.mass_ratio P, T.value_score P, ← Finset.sum_mul, ← mul_assoc (1-g.ε),
    mul_le_mul_iff_of_pos_right (T.ratio_pos P)] at h
  exact h
end Template
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
end
end
end

-- Cat.Stack.Defs.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Stack
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
variable {C : Sheet} {ι κ : Type*}
open scoped Classical
namespace Stack
variable [Finite ι] [Finite κ]

def pack (s : C.Stack ι) (x : ι → C.El) : C.El :=
  let := Fintype.ofFinite ι
  ∑ i, s.inc i (x i)
end Stack
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- Cat.Stack.Canon.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Stack
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
variable {C : Sheet} {ι κ : Type*}
open scoped Classical
namespace Ob
variable {X Y : C.Ob} {s : Finset ι} {f : ι → C.Arr}
end Ob
namespace Stack

private theorem arr_ext {f g : C.Arr} (hs : f.src = g.src) (ht : f.tgt = g.tgt)
    (h : ∀ x : C.El, f x = g x) : f = g := by
  have h' : f.run = g.run := AddMonoidHom.ext h
  rcases f with ⟨⟩
  rcases g with ⟨⟩
  cases hs; cases ht; cases h'; rfl
@[simp] alias fin_partPort := Conjectures.Bsd.SeedC03.Sheet.Stack.fin_part
end Stack

@[simp] lemma stack_part [Finite ι] (X : ι → C.Ob) : (stack X).part = X := rfl
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- Cat.Stack.Cols.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
variable {C : Sheet} {ι κ : Type*}
open scoped Classical
namespace Ob
variable [Finite ι] [Finite κ]
@[simp] alias colsStack_totalPort := Conjectures.Bsd.SeedC03.Sheet.Ob.colsStack_total

@[simp] theorem colsStack_part (X : C.Ob) : (X.colsStack ι).part = fun _ => X := rfl

def colsMap (X Y : C.Ob) (ι : Type*) [Finite ι] (f : C.Arr) : C.Arr :=
  (X.colsStack ι).diag (Y.colsStack ι) fun _ => f

end Ob
def Arr.cols (f : C.Arr) (ι : Type*) [Finite ι] : C.Arr :=
  f.src.colsMap f.tgt ι f
namespace Ob
variable [Finite ι] [Finite κ]
section Scalar
variable {K : Type*} [Field K] [C.Linear K]

def mtrx (X : C.Ob) (M : Matrix ι κ K) : C.Arr :=
  (X.colsStack κ).mat (X.colsStack ι) fun i j => X.sca (M i j)

def row (X : C.Ob) (f : ι → K) : C.Arr :=
  (X.colsStack ι).desc X fun i => X.sca (f i)

def col (X : C.Ob) (f : ι → K) : C.Arr :=
  (X.colsStack ι).lift X fun i => X.sca (f i)
end Scalar
variable [C.Tensor]

def tensorJoin (X Y : C.Ob) (ι κ : Type*) [Finite ι] [Finite κ] : C.Arr :=
  ((X * Y).colsStack (ι × κ)).lift (X.cols ι * Y.cols κ)
    fun i => (X.colsStack ι).pr i.1 * (Y.colsStack κ).pr i.2

def tensorJoinRight (X Y : C.Ob) (ι : Type*) [Finite ι] : C.Arr :=
  ((X * Y).colsStack ι).lift (X.cols ι * Y)
    fun i => (X.colsStack ι).pr i * Y.id

def tensorJoinLeft (X Y : C.Ob) (κ : Type*) [Finite κ] : C.Arr :=
  ((X * Y).colsStack κ).lift (X * Y.cols κ)
    fun i => X.id * (Y.colsStack κ).pr i

def rowsTensor [C.Rectangle] (X Y : C.Ob) (ι κ : Type*) [Finite ι] [Finite κ]
    (U V : C.Cut) : C.Cut :=
  (X.tensorJoin Y ι κ).map (U * V)
end Ob
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- Cat.Stack.Matrix.Defs.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Stack
open Conjectures.Bsd.SeedC03.Sheet.Ob
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
variable {C : Sheet} {W : C.Ob} {ι κ : Type*} [Finite ι] [Finite κ]
namespace Stack

def opMat (s : C.Stack ι) (t : C.Stack κ) (M : Matrix κ ι W.End) : C.Arr :=
  s.mat t (fun i j => (M i j).arr)

def opRow (s : C.Stack ι) (r : ι → W.End) : C.Arr :=
  s.desc W (fun i => (r i).arr)

def opCol (s : C.Stack ι) (r : ι → W.End) : C.Arr :=
  s.lift W (fun i => (r i).arr)

def toOpMat (s : C.Stack ι) (t : C.Stack κ) (hs : ∀ i, s.part i = W)
    (ht : ∀ j, t.part j = W) (f : C.Arr) : Matrix κ ι W.End :=
  Matrix.of fun j i => ⟨(Sheet.Arr.comp (t.pr j) ((Sheet.Arr.comp f (s.inc i)))),
    ⟨(s.inc_on i).src.trans (hs i), (t.pr_on j).tgt.trans (ht j)⟩⟩
variable (s : C.Stack ι) (t : C.Stack κ) (M : Matrix κ ι W.End) (r : ι → W.End)

theorem opMat_on : (Sheet.Arr.On (s.opMat t M) s.total t.total) := ⟨rfl, rfl⟩

theorem opRow_on : (Sheet.Arr.On (s.opRow r) s.total W) := ⟨rfl, rfl⟩

theorem opCol_on : (Sheet.Arr.On (s.opCol r) W s.total) := ⟨rfl, rfl⟩

@[simp] theorem src_opMat : (s.opMat t M).src = s.total := rfl

@[simp] theorem tgt_opMat : (s.opMat t M).tgt = t.total := rfl

@[simp] theorem src_opRow : (s.opRow r).src = s.total := rfl

@[simp] theorem tgt_opRow : (s.opRow r).tgt = W := rfl

@[simp] theorem src_opCol : (s.opCol r).src = W := rfl

@[simp] theorem tgt_opCol : (s.opCol r).tgt = s.total := rfl

@[simp] theorem arr_toOpMat (hs : ∀ i, s.part i = W) (ht : ∀ j, t.part j = W)
    (f : C.Arr) (j i) :
    (s.toOpMat t hs ht f j i).arr = (Sheet.Arr.comp (t.pr j) ((Sheet.Arr.comp f (s.inc i)))) := rfl
end Stack
namespace Ob

abbrev opMat (W : C.Ob) (M : Matrix κ ι W.End) : C.Arr :=
  (W.colsStack ι).opMat (W.colsStack κ) M

abbrev opRow (W : C.Ob) (r : ι → W.End) : C.Arr :=
  (W.colsStack ι).opRow r

abbrev opCol (W : C.Ob) (r : ι → W.End) : C.Arr :=
  (W.colsStack ι).opCol r

abbrev toOpMat (W : C.Ob) (κ ι : Type*) [Finite κ] [Finite ι] (f : C.Arr) :
    Matrix κ ι W.End :=
  (W.colsStack ι).toOpMat (W.colsStack κ) (fun _ => rfl) (fun _ => rfl) f

theorem opMat_on (W : C.Ob) (M : Matrix κ ι W.End) :
    (Sheet.Arr.On (W.opMat M) (W.cols ι) (W.cols κ)) := ⟨rfl, rfl⟩

theorem opRow_on (W : C.Ob) (r : ι → W.End) :
    (Sheet.Arr.On (W.opRow r) (W.cols ι) W) := ⟨rfl, rfl⟩

theorem opCol_on (W : C.Ob) (r : ι → W.End) :
    (Sheet.Arr.On (W.opCol r) W (W.cols ι)) := ⟨rfl, rfl⟩

structure Part (W : C.Ob) (ι : Type*) [Finite ι] where
  e : ι → W.End
  mul_self (i) : e i * e i = e i
  mul_of_ne {i j} : i ≠ j → e i * e j = 0
  sum [Fintype ι] : ∑ i, e i = 1
namespace Part

instance : CoeFun (Part W ι) (fun _ => ι → W.End) := ⟨e⟩

theorem ext {P Q : Part W ι} (h : ∀ i, P i = Q i) : P = Q := by
  cases P; cases Q
  cases funext h
  rfl

def Stable (P : Part W ι) (U : C.Cut) : Prop :=
  ∀ i, (P i).arr.map U ≤ U
end Part
variable {X Y : C.Ob}

def Hom.cols (f : X.Hom Y) (ι : Type*) [Finite ι] : (X.cols ι).Hom (Y.cols ι) :=
  ⟨X.colsMap Y ι f.arr, ⟨rfl, rfl⟩⟩

theorem Hom.arr_cols (f : X.Hom Y) (ι : Type*) [Finite ι] :
    (f.cols ι).arr = X.colsMap Y ι f.arr := rfl
end Ob
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- Cat.Stack.Sum.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Cut
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
variable {C : Sheet} {ι κ : Type*}
open scoped Classical
open Ob Arr Cut
variable {X Y Z : C.Ob} {f g : ι → C.Arr} {s : Finset ι}
  {U V : C.Cut}
namespace Ob

@[simp] theorem src_sum (X Y : C.Ob) (s : Finset ι) (f : ι → C.Arr) :
    (X.sum Y s f).src = X := rfl

@[simp] theorem tgt_sum (X Y : C.Ob) (s : Finset ι) (f : ι → C.Arr) :
    (X.sum Y s f).tgt = Y := rfl

@[simp] theorem src_sumAll [Finite ι] (X Y : C.Ob) (f : ι → C.Arr) :
    (X.sumAll Y f).src = X := rfl

@[simp] theorem tgt_sumAll [Finite ι] (X Y : C.Ob) (f : ι → C.Arr) :
    (X.sumAll Y f).tgt = Y := rfl

theorem sum_apply' (X Y : C.Ob) (s : Finset ι) (f : ι → C.Arr) (x : C.El) :
    X.sum Y s f x = ∑ i ∈ s, Y.id (f i (X.id x)) := by
  change (∑ i ∈ s, ((Sheet.Arr.comp Y.id ((Sheet.Arr.comp (f i) X.id)))).run) x = _
  rw [AddMonoidHom.finsetSum_apply]; rfl

theorem sumAll_apply' [Fintype ι] (X Y : C.Ob) (f : ι → C.Arr) (x : C.El) :
    X.sumAll Y f x = ∑ i, Y.id (f i (X.id x)) := by rw [sumAll_eq, sum_apply']

@[simp] theorem sum_empty (X Y : C.Ob) (f : ι → C.Arr) :
    X.sum Y ∅ f = X.zero Y :=
  Arr.ext rfl rfl fun x => by simp [sum_apply']

theorem sum_insert' [DecidableEq ι] (X Y : C.Ob) {i : ι} (hi : i ∉ s) (f : ι → C.Arr) :
    X.sum Y (insert i s) f = (Sheet.Arr.comp Y.id ((Sheet.Arr.comp (f i) X.id))) + X.sum Y s f :=
  Arr.ext rfl rfl fun x => by simp [sum_apply', Finset.sum_insert hi]

theorem sum_insert [DecidableEq ι] {i : ι} (hi : i ∉ s) (hf : (Sheet.Arr.On (f i) X Y)) :
    X.sum Y (insert i s) f = f i + X.sum Y s f := by
  rw [sum_insert' _ _ hi, Arr.comp_id hf.src, Arr.id_comp hf.tgt]

theorem sum_congr (X Y : C.Ob) (h : ∀ i ∈ s, f i = g i) :
    X.sum Y s f = X.sum Y s g :=
  Arr.ext rfl rfl fun x => by
    rw [sum_apply', sum_apply']
    exact Finset.sum_congr rfl fun i hi => by rw [h i hi]

theorem sum_zero (h : ∀ i ∈ s, f i = X.zero Y) :
    X.sum Y s f = X.zero Y :=
  Arr.ext rfl rfl fun x => by
    rw [sum_apply', zero_apply]
    exact Finset.sum_eq_zero fun i hi => by rw [h i hi, zero_apply, map_zero]

theorem sum_eq_single {i : ι} (hi : i ∈ s) (hf : (Sheet.Arr.On (f i) X Y))
    (hz : ∀ j ∈ s, j ≠ i → f j = X.zero Y) :
    X.sum Y s f = f i :=
  Arr.ext hf.src.symm hf.tgt.symm fun x => by
    rw [sum_apply', Finset.sum_eq_single_of_mem i hi, apply_id hf.src, id_apply_apply hf.tgt]
    intro j hj h
    rw [hz j hj h, zero_apply, map_zero]

theorem sum_neg (X Y : C.Ob) (s : Finset ι) (f : ι → C.Arr) :
    X.sum Y s (fun i => -f i) = -X.sum Y s f :=
  Arr.ext rfl rfl fun x => by simp [sum_apply']

theorem sum_add (X Y : C.Ob) (hp : ∀ i ∈ s, (f i).Par (g i)) :
    X.sum Y s (fun i => f i + g i) = X.sum Y s f + X.sum Y s g :=
  Arr.ext rfl rfl fun x => by
    rw [Arr.add_apply (by simp), sum_apply', sum_apply', sum_apply', ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => by rw [Arr.add_apply (hp i hi), map_add]

theorem sum_sub (X Y : C.Ob) (hp : ∀ i ∈ s, (f i).Par (g i)) :
    X.sum Y s (fun i => f i - g i) = X.sum Y s f - X.sum Y s g := by
  change X.sum Y s (fun i => f i + -g i) = _
  rw [sum_add (g := fun i => -g i) X Y hp, sum_neg]; rfl

theorem comp_sum (X : C.Ob) {a : C.Arr} (ha : (Sheet.Arr.On a Y Z))
    (s : Finset ι) (f : ι → C.Arr) :
    (Sheet.Arr.comp a (X.sum Y s f)) = X.sum Z s fun i => (Sheet.Arr.comp a (f i)) :=
  Arr.ext rfl ha.tgt fun x => by simp [sum_apply', ha.src, ha.tgt]

theorem sum_comp (Z : C.Ob) {a : C.Arr} (ha : (Sheet.Arr.On a X Y))
    (s : Finset ι) (f : ι → C.Arr) :
    (Sheet.Arr.comp (Y.sum Z s f) a) = X.sum Z s fun i => (Sheet.Arr.comp (f i) a) :=
  Arr.ext ha.src rfl fun x => by simp [sum_apply', ha.src, ha.tgt]

theorem sum_map_le (X Y : C.Ob) (h : ∀ i ∈ s, (f i).map U ≤ V) :
    (X.sum Y s f).map U ≤ V := by
  refine map_le_iff.mpr fun x hx => ?_
  rw [sum_apply']
  exact V.sum_mem fun i hi =>
    Y.id_mem_of_mem (h i hi ((f i).mem_map_of_mem (X.id_mem_of_mem hx)))

theorem sum_map_le_sup (X Y : C.Ob) (s : Finset ι) (f : ι → C.Arr) (U : C.Cut) :
    (X.sum Y s f).map U ≤ s.sup fun i => (f i).map U :=
  sum_map_le X Y fun _ hi => Finset.le_sup (f := fun i => (f i).map U) hi

theorem sum_comm (X Y : C.Ob) (s : Finset ι) (t : Finset κ) (a : ι → κ → C.Arr) :
    X.sum Y s (fun i => X.sum Y t fun j => a i j) =
      X.sum Y t (fun j => X.sum Y s fun i => a i j) :=
  Arr.ext rfl rfl fun x => by
    rw [sum_apply (s := s), sum_apply (s := t) (f := fun j => X.sum Y s fun i => a i j)]
      <;> try exact fun _ _ => ⟨rfl,rfl⟩
    simp only [sum_apply']
    exact Finset.sum_comm
variable [Finite ι]

theorem sumAll_congr (X Y : C.Ob) (h : ∀ i, f i = g i) :
    X.sumAll Y f = X.sumAll Y g := by rw [funext h]

theorem sumAll_zero (h : ∀ i, f i = X.zero Y) :
    X.sumAll Y f = X.zero Y := sum_zero fun i _ => h i

theorem sumAll_eq_single (i : ι) (hf : (Sheet.Arr.On (f i) X Y))
    (hz : ∀ j, j ≠ i → f j = X.zero Y) :
    X.sumAll Y f = f i := by
  let := Fintype.ofFinite ι
  exact sum_eq_single (Finset.mem_univ i) hf fun j _ => hz j

theorem sumAll_neg (X Y : C.Ob) (f : ι → C.Arr) :
    X.sumAll Y (fun i => -f i) = -X.sumAll Y f := sum_neg ..

theorem sumAll_add (X Y : C.Ob) (hp : ∀ i, (f i).Par (g i)) :
    X.sumAll Y (fun i => f i + g i) = X.sumAll Y f + X.sumAll Y g :=
  sum_add X Y fun i _ => hp i

theorem sumAll_sub (X Y : C.Ob) (hp : ∀ i, (f i).Par (g i)) :
    X.sumAll Y (fun i => f i - g i) = X.sumAll Y f - X.sumAll Y g :=
  sum_sub X Y fun i _ => hp i

theorem comp_sumAll (X : C.Ob) {a : C.Arr} (ha : (Sheet.Arr.On a Y Z))
    (f : ι → C.Arr) :
    (Sheet.Arr.comp a (X.sumAll Y f)) = X.sumAll Z fun i => (Sheet.Arr.comp a (f i)) :=
  comp_sum X ha _ f

theorem sumAll_comp (Z : C.Ob) {a : C.Arr} (ha : (Sheet.Arr.On a X Y))
    (f : ι → C.Arr) :
    (Sheet.Arr.comp (Y.sumAll Z f) a) = X.sumAll Z fun i => (Sheet.Arr.comp (f i) a) :=
  sum_comp Z ha _ f

theorem sumAll_map_le (X Y : C.Ob) (h : ∀ i, (f i).map U ≤ V) :
    (X.sumAll Y f).map U ≤ V :=
  sum_map_le X Y fun i _ => h i
variable [Finite κ]

theorem sumAll_comm (X Y : C.Ob) (a : ι → κ → C.Arr) :
    X.sumAll Y (fun i => X.sumAll Y fun j => a i j) =
      X.sumAll Y (fun j => X.sumAll Y fun i => a i j) :=
  sum_comm X Y _ _ a

theorem sumAll_reindex (X Y : C.Ob) (e : κ ≃ ι) (f : ι → C.Arr) :
    X.sumAll Y (fun i => f (e i)) = X.sumAll Y f :=
  Arr.ext rfl rfl fun x => by
    let := Fintype.ofFinite ι
    let := Fintype.ofFinite κ
    rw [sumAll_apply', sumAll_apply']
    exact e.sum_comp (fun i => Y.id (f i (X.id x)))
end Ob
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- Cat.Stack.Hom.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Ob.Hom
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
variable {C : Sheet} {ι κ : Type*}
open scoped Classical
namespace Ob.Hom
variable {X Y Z : C.Ob}

@[simp] theorem arr_sum (s : Finset ι) (f : ι → X.Hom Y) :
    (∑ i ∈ s, f i).arr = X.sum Y s fun i => (f i).arr := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hn ih =>
    rw [Finset.sum_insert hn, arr_add, ih, Ob.sum_insert hn]
    exact (f i).on

theorem arr_sumAll [Fintype ι] (f : ι → X.Hom Y) :
    (∑ i, f i).arr = X.sumAll Y fun i => (f i).arr := by rw [arr_sum, Ob.sumAll_eq]

theorem comp_finset_sum (g : Y.Hom Z) (s : Finset ι) (f : ι → X.Hom Y) :
    g.comp (∑ i ∈ s, f i) = ∑ i ∈ s, g.comp (f i) := by
  apply ext
  simp only [arr_comp, arr_sum, Ob.comp_sum X g.on]

theorem finset_sum_comp (s : Finset ι) (g : ι → Y.Hom Z) (f : X.Hom Y) :
    (∑ i ∈ s, g i).comp f = ∑ i ∈ s, (g i).comp f := by
  apply ext
  simp only [arr_comp, arr_sum, Ob.sum_comp Z f.on]
end Ob.Hom
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- Cat.Stack.Basic.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Cut
open Conjectures.Bsd.SeedC03.Sheet.Stack
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
variable {C : Sheet} {ι κ : Type*}
open scoped Classical
open Ob Arr Cut
namespace Stack

theorem pack_eq [Fintype ι] (s : C.Stack ι) (x : ι → C.El) :
    s.pack x = ∑ i, s.inc i (x i) := by
  unfold pack
  rw [Subsingleton.elim (Fintype.ofFinite ι) (inferInstance : Fintype ι)]
section
variable [Finite ι] [Finite κ]
variable (s t u : C.Stack ι)
variable {X Y : C.Ob} {f g : ι → C.Arr} {x y : C.El} {a b : C.Arr}

@[simp] theorem src_inc (i : ι) :
    (s.inc i).src = s.part i := (s.inc_on i).src

@[simp] theorem tgt_inc (i : ι) :
    (s.inc i).tgt = s.total := (s.inc_on i).tgt

@[simp] theorem src_pr (i : ι) :
    (s.pr i).src = s.total := (s.pr_on i).src

@[simp] theorem tgt_pr (i : ι) :
    (s.pr i).tgt = s.part i := (s.pr_on i).tgt

@[simp] theorem src_lift (X : C.Ob) (f : ι → C.Arr) :
    (s.lift X f).src = X := rfl

@[simp] theorem tgt_lift (X : C.Ob) (f : ι → C.Arr) :
    (s.lift X f).tgt = s.total := rfl

theorem lift_on (X : C.Ob) (f : ι → C.Arr) :
    (Sheet.Arr.On (s.lift X f) X s.total) := ⟨rfl,rfl⟩

@[simp] theorem src_desc (X : C.Ob) (f : ι → C.Arr) :
    (s.desc X f).src = s.total := rfl

@[simp] theorem tgt_desc (X : C.Ob) (f : ι → C.Arr) :
    (s.desc X f).tgt = X := rfl

theorem desc_on (X : C.Ob) (f : ι → C.Arr) :
    (Sheet.Arr.On (s.desc X f) s.total X) := ⟨rfl,rfl⟩

@[simp] theorem src_diag (f : ι → C.Arr) :
    (s.diag t f).src = s.total := rfl

@[simp] theorem tgt_diag (f : ι → C.Arr) :
    (s.diag t f).tgt = t.total := rfl

theorem diag_on (f : ι → C.Arr) :
    (Sheet.Arr.On (s.diag t f) s.total t.total) := ⟨rfl,rfl⟩

@[simp] theorem src_mat (v : C.Stack κ) (M : κ → ι → C.Arr) :
    (s.mat v M).src = s.total := rfl

@[simp] theorem tgt_mat (v : C.Stack κ) (M : κ → ι → C.Arr) :
    (s.mat v M).tgt = v.total := rfl

theorem mat_on (v : C.Stack κ) (M : κ → ι → C.Arr) :
    (Sheet.Arr.On (s.mat v M) s.total v.total) := ⟨rfl,rfl⟩

theorem inc_mem (i : ι) (x : C.El) : s.inc i x ∈ s.total.full :=
  (s.inc_on i).apply_mem x

theorem pr_mem (i : ι) (x : C.El) : s.pr i x ∈ (s.part i).full :=
  (s.pr_on i).apply_mem x

theorem pack_mem (x : ι → C.El) : s.pack x ∈ s.total.full := by
  let := Fintype.ofFinite ι
  rw [pack_eq]
  exact s.total.full.sum_mem fun i _ => s.inc_mem i _

@[simp] theorem pr_inc_same (i : ι) (x : C.El) :
    s.pr i (s.inc i x) = (s.part i).id x :=
  congr_apply (s.pr_inc i) x

theorem pr_inc_apply_ne {i j : ι} (h : i ≠ j) (x : C.El) :
    s.pr i (s.inc j x) = 0 := by rw [pr_inc_apply, ite_eq_right h]

@[simp] theorem pr_pack (i : ι) (x : ι → C.El) :
    s.pr i (s.pack x) = (s.part i).id (x i) := by
  let := Fintype.ofFinite ι
  rw [pack_eq, map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i), pr_inc_same]
  intro j _ h
  rw [pr_inc_apply_ne _ h.symm]

theorem pr_pack_of_mem {x : ι → C.El} (hx : ∀ i, x i ∈ (s.part i).full) (i : ι) :
    s.pr i (s.pack x) = x i := by rw [pr_pack, id_apply (hx i)]

@[simp] theorem pack_pr (x : C.El) :
    s.pack (fun i => s.pr i x) = s.total.id x := by
  let := Fintype.ofFinite ι
  rw [pack_eq, sum_inc_pr_apply]

theorem pack_pr_of_mem (hx : x ∈ s.total.full) :
    s.pack (fun i => s.pr i x) = x := by rw [pack_pr, id_apply hx]

theorem el_ext (hx : x ∈ s.total.full) (hy : y ∈ s.total.full)
    (eq : ∀ i, s.pr i x = s.pr i y) : x = y := by
  rw [← s.pack_pr_of_mem hx, ← s.pack_pr_of_mem hy, funext eq]

@[simp] theorem pack_zero : s.pack (fun _ => 0) = 0 :=
  s.el_ext (s.pack_mem _) (Cut.zero_mem _) fun i => by simp

theorem pack_add (x y : ι → C.El) :
    s.pack (fun i => x i + y i) = s.pack x + s.pack y := by
  let := Fintype.ofFinite ι
  simp only [pack_eq, map_add, Finset.sum_add_distrib]

theorem pack_neg (x : ι → C.El) :
    s.pack (fun i => -x i) = -s.pack x := by
  let := Fintype.ofFinite ι
  simp only [pack_eq, map_neg, Finset.sum_neg_distrib]

theorem pack_sub (x y : ι → C.El) :
    s.pack (fun i => x i - y i) = s.pack x - s.pack y := by
  simp only [sub_eq_add_neg, pack_add, pack_neg]

theorem pr_ext (ha : (Sheet.Arr.On a X s.total)) (hb : (Sheet.Arr.On b X s.total))
    (eq : ∀ i, (Sheet.Arr.comp (s.pr i) a) = (Sheet.Arr.comp (s.pr i) b)) : a = b :=
  ha.ext hb fun x _ => s.el_ext (ha.apply_mem x) (hb.apply_mem x)
    fun i => congr_apply (eq i) x

theorem inc_ext (ha : (Sheet.Arr.On a s.total X)) (hb : (Sheet.Arr.On b s.total X))
    (eq : ∀ i, (Sheet.Arr.comp a (s.inc i)) = (Sheet.Arr.comp b (s.inc i))) : a = b := by
  let := Fintype.ofFinite ι
  refine ha.ext hb fun x hx => ?_
  rw [← s.pack_pr_of_mem hx, pack_eq, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => congr_apply (eq i) _

theorem block_ext (v : C.Stack κ) (ha : (Sheet.Arr.On a s.total v.total))
    (hb : (Sheet.Arr.On b s.total v.total))
    (eq : ∀ i j, (Sheet.Arr.comp (v.pr i) ((Sheet.Arr.comp a (s.inc j)))) = (Sheet.Arr.comp (v.pr i) ((Sheet.Arr.comp b (s.inc j))))) : a = b :=
  s.inc_ext ha hb fun j =>
    v.pr_ext (ha.comp (s.inc_on j)) (hb.comp (s.inc_on j)) fun i => eq i j

theorem lift_apply' (X : C.Ob) (f : ι → C.Arr) (x : C.El) :
    s.lift X f x = s.pack fun i => f i (X.id x) := by
  let := Fintype.ofFinite ι
  simp [pack_eq, lift, sumAll_apply']

theorem lift_apply (hf : ∀ i, (Sheet.Arr.On (f i) X (s.part i))) (x : C.El) :
    s.lift X f x = s.pack fun i => f i x := by
  rw [lift_apply']
  exact congrArg s.pack (funext fun i => apply_id (hf i).src x)

theorem pr_lift' (X : C.Ob) (f : ι → C.Arr) (i : ι) :
    (Sheet.Arr.comp (s.pr i) (s.lift X f)) = (Sheet.Arr.comp ((s.part i).id) ((Sheet.Arr.comp (f i) X.id))) :=
  Arr.ext rfl (s.tgt_pr i) fun x => by simp [lift_apply']

theorem pr_lift (hf : ∀ i, (Sheet.Arr.On (f i) X (s.part i))) (i : ι) :
    (Sheet.Arr.comp (s.pr i) (s.lift X f)) = f i := by
  rw [pr_lift', comp_id (hf i).src, id_comp (hf i).tgt]

theorem pr_lift_apply (hf : ∀ i, (Sheet.Arr.On (f i) X (s.part i))) (i : ι) (x : C.El) :
    s.pr i (s.lift X f x) = f i x :=
  congr_apply (s.pr_lift hf i) x
end
variable {X Y : C.Ob} {f g : ι → C.Arr} {a : C.Arr}

theorem desc_apply' [Fintype ι] (s : C.Stack ι) (Y : C.Ob) (f : ι → C.Arr) (x : C.El) :
    s.desc Y f x = ∑ i, Y.id (f i (s.pr i x)) := by
  simp [desc, sumAll_apply']

theorem desc_apply [Fintype ι] (s : C.Stack ι) (hf : ∀ i, (Sheet.Arr.On (f i) (s.part i) Y)) (x : C.El) :
    s.desc Y f x = ∑ i, f i (s.pr i x) := by
  rw [desc_apply']
  exact Finset.sum_congr rfl fun i _ => id_apply_apply (hf i).tgt _

theorem desc_pack [Fintype ι] (s : C.Stack ι) (hf : ∀ i, (Sheet.Arr.On (f i) (s.part i) Y)) (x : ι → C.El) :
    s.desc Y f (s.pack x) = ∑ i, f i (x i) := by
  rw [desc_apply s hf]
  exact Finset.sum_congr rfl fun i _ => by rw [pr_pack, apply_id (hf i).src]
variable [Finite ι] (s t u : C.Stack ι)

theorem desc_inc' (Y : C.Ob) (f : ι → C.Arr) (i : ι) :
    (Sheet.Arr.comp (s.desc Y f) (s.inc i)) = (Sheet.Arr.comp Y.id ((Sheet.Arr.comp (f i) ((s.part i).id)))) :=
  Arr.ext (s.src_inc i) rfl fun x => by
    let := Fintype.ofFinite ι
    rw [comp_apply, desc_apply', Finset.sum_eq_single_of_mem i (Finset.mem_univ i),
      pr_inc_same]
    · rfl
    intro j _ h
    rw [pr_inc_apply_ne _ h, map_zero, map_zero]

theorem desc_inc (hf : ∀ i, (Sheet.Arr.On (f i) (s.part i) Y)) (i : ι) :
    (Sheet.Arr.comp (s.desc Y f) (s.inc i)) = f i := by
  rw [desc_inc', comp_id (hf i).src, id_comp (hf i).tgt]

theorem desc_inc_apply (hf : ∀ i, (Sheet.Arr.On (f i) (s.part i) Y)) (i : ι) (x : C.El) :
    s.desc Y f (s.inc i x) = f i x :=
  congr_apply (s.desc_inc hf i) x

theorem lift_comp (ha : (Sheet.Arr.On a Y X)) (f : ι → C.Arr) :
    (Sheet.Arr.comp (s.lift X f) a) = s.lift Y fun i => (Sheet.Arr.comp (f i) a) := by
  rw [lift, sumAll_comp _ ha]
  rfl

theorem comp_desc (ha : (Sheet.Arr.On a X Y)) (f : ι → C.Arr) :
    (Sheet.Arr.comp a (s.desc X f)) = s.desc Y fun i => (Sheet.Arr.comp a (f i)) := by
  rw [desc, comp_sumAll _ ha]
  rfl

@[simp] theorem lift_pr : s.lift s.total s.pr = s.total.id := s.sum_inc_pr

@[simp] theorem desc_inc_id : s.desc s.total s.inc = s.total.id := s.sum_inc_pr

theorem lift_pr_comp (ha : (Sheet.Arr.On a X s.total)) :
    s.lift X (fun i => (Sheet.Arr.comp (s.pr i) a)) = a := by
  rw [← lift_comp s ha, lift_pr, id_comp ha.tgt]

theorem desc_comp_inc (ha : (Sheet.Arr.On a s.total Y)) :
    s.desc Y (fun i => (Sheet.Arr.comp a (s.inc i))) = a := by
  rw [← comp_desc s ha, desc_inc_id, comp_id ha.src]

theorem desc_lift (Y : C.Ob) (g : ι → C.Arr) (hf : ∀ i, (Sheet.Arr.On (f i) X (s.part i))) :
    (Sheet.Arr.comp (s.desc Y g) (s.lift X f)) = X.sumAll Y fun i => (Sheet.Arr.comp (g i) (f i)) := by
  rw [desc, sumAll_comp _ (s.lift_on X f)]
  exact sumAll_congr _ _ fun i => by rw [comp_assoc, pr_lift s hf]

theorem diag_eq_lift (f : ι → C.Arr) :
    s.diag t f = t.lift s.total fun i => (Sheet.Arr.comp (f i) (s.pr i)) := rfl

theorem diag_eq_desc (f : ι → C.Arr) :
    s.diag t f = s.desc t.total fun i => (Sheet.Arr.comp (t.inc i) (f i)) := rfl

theorem diag_apply (f : ι → C.Arr) (x : C.El) :
    s.diag t f x = t.pack fun i => f i (s.pr i x) := by
  simp [diag_eq_lift, lift_apply']

theorem pr_diag (hf : ∀ i, (Sheet.Arr.On (f i) (s.part i) (t.part i))) (i : ι) :
    (Sheet.Arr.comp (t.pr i) (s.diag t f)) = (Sheet.Arr.comp (f i) (s.pr i)) := by
  rw [diag_eq_lift, pr_lift]
  exact fun i => (hf i).comp (s.pr_on i)

theorem diag_inc (hf : ∀ i, (Sheet.Arr.On (f i) (s.part i) (t.part i))) (i : ι) :
    (Sheet.Arr.comp (s.diag t f) (s.inc i)) = (Sheet.Arr.comp (t.inc i) (f i)) := by
  rw [diag_eq_desc, desc_inc]
  exact fun i => (t.inc_on i).comp (hf i)

theorem pr_diag_apply (hf : ∀ i, (Sheet.Arr.On (f i) (s.part i) (t.part i))) (i : ι) (x : C.El) :
    t.pr i (s.diag t f x) = f i (s.pr i x) :=
  congr_apply (s.pr_diag t hf i) x

theorem diag_inc_apply (hf : ∀ i, (Sheet.Arr.On (f i) (s.part i) (t.part i))) (i : ι) (x : C.El) :
    s.diag t f (s.inc i x) = t.inc i (f i x) :=
  congr_apply (s.diag_inc t hf i) x

theorem diag_pack (hf : ∀ i, (Sheet.Arr.On (f i) (s.part i) (t.part i))) (x : ι → C.El) :
    s.diag t f (s.pack x) = t.pack fun i => f i (x i) := by
  rw [diag_apply]
  exact congrArg t.pack (funext fun i => by rw [pr_pack, apply_id (hf i).src])

theorem desc_diag (X : C.Ob) (g : ι → C.Arr)
    (hf : ∀ i, (Sheet.Arr.On (f i) (s.part i) (t.part i))) :
    (Sheet.Arr.comp (t.desc X g) (s.diag t f)) = s.desc X fun i => (Sheet.Arr.comp (g i) (f i)) := by
  rw [desc, sumAll_comp _ (s.diag_on t f), desc]
  exact sumAll_congr _ _ fun i => by rw [comp_assoc, pr_diag s t hf]; rfl

theorem diag_lift (hf : ∀ i, (Sheet.Arr.On (f i) (s.part i) (t.part i)))
    (X : C.Ob) (g : ι → C.Arr) :
    (Sheet.Arr.comp (s.diag t f) (s.lift X g)) = t.lift X fun i => (Sheet.Arr.comp (f i) (g i)) := by
  rw [lift, comp_sumAll _ (s.diag_on t f), lift]
  exact sumAll_congr _ _ fun i => by rw [← comp_assoc, diag_inc s t hf]; rfl

theorem diag_comp_diag (hf : ∀ i, (Sheet.Arr.On (f i) (s.part i) (t.part i)))
    (g : ι → C.Arr) :
    (Sheet.Arr.comp (t.diag u g) (s.diag t f)) = s.diag u fun i => (Sheet.Arr.comp (g i) (f i)) := by
  rw [diag_eq_desc, desc_diag s t _ _ hf]
  rfl

@[simp] theorem diag_id : (s.diag s fun i => (s.part i).id) = s.total.id :=
  Arr.ext rfl rfl fun x => by simp [diag_apply]

def compare : C.Arr := s.diag t fun i => (s.part i).id

theorem compare_eq_desc : s.compare t = s.desc t.total t.inc :=
  Arr.ext rfl rfl fun x => by
    let := Fintype.ofFinite ι
    simp [compare, diag_apply, pack_eq, desc_apply']

theorem compare_eq_lift : s.compare t = t.lift s.total s.pr :=
  Arr.ext rfl rfl fun x => by simp [compare, diag_apply, lift_apply']

@[simp] theorem src_compare : (s.compare t).src = s.total := rfl

@[simp] theorem tgt_compare : (s.compare t).tgt = t.total := rfl

@[simp] theorem compare_self : s.compare s = s.total.id := s.diag_id

theorem compare_on : (Sheet.Arr.On (s.compare t) s.total t.total) := ⟨rfl,rfl⟩

theorem compare_inc (h : s.part = t.part) (i : ι) :
    (Sheet.Arr.comp (s.compare t) (s.inc i)) = t.inc i := by
  rw [compare_eq_desc, desc_inc]
  simpa only [h] using t.inc_on

theorem pr_compare (h : s.part = t.part) (i : ι) :
    (Sheet.Arr.comp (t.pr i) (s.compare t)) = s.pr i := by
  rw [compare_eq_lift, pr_lift]
  simpa only [h] using s.pr_on

theorem compare_apply (x : C.El) :
    s.compare t x = t.pack fun i => s.pr i x := by simp [compare, diag_apply]

theorem compare_pack (h : s.part = t.part) (x : ι → C.El) :
    s.compare t (s.pack x) = t.pack x := by
  let := Fintype.ofFinite ι
  rw [compare_apply, pack_eq (s := t), pack_eq (s := t)]
  simp [h]

theorem diag_comp_compare (h : s.part = t.part) (f : ι → C.Arr) :
    (Sheet.Arr.comp (t.diag u f) (s.compare t)) = s.diag u f :=
  Arr.ext rfl rfl fun x => by
    rw [comp_apply, diag_apply, diag_apply]
    apply congrArg u.pack
    exact funext fun i => congrArg (f i).run (congr_apply (s.pr_compare t h i) x)

theorem compare_comp_diag (h : t.part = u.part) (f : ι → C.Arr) :
    (Sheet.Arr.comp (t.compare u) (s.diag t f)) = s.diag u f :=
  Arr.ext rfl rfl fun x => by rw [comp_apply, diag_apply, compare_pack t u h, diag_apply]

theorem compare_comp_compare (h : s.part = t.part) :
    (Sheet.Arr.comp (t.compare u) (s.compare t)) = s.compare u := by
  unfold compare
  rw [← h]
  exact s.diag_comp_compare t u h _

theorem ext {s t : C.Stack ι} (hp : s.part = t.part) (ht : s.total = t.total)
    (hi : s.inc = t.inc) (hw : s.pr = t.pr) : s = t := by
  cases s
  cases t
  congr

theorem ext_inc (hp : s.part = t.part) (ht : s.total = t.total)
    (hi : s.inc = t.inc) : s = t := by
  refine Stack.ext hp ht hi (funext fun i => ?_)
  have e : s.compare t = t.total.id := by
    rw [compare_eq_desc, ← ht, ← hi, desc_inc_id]
  rw [← s.pr_compare t hp i, e, comp_id (t.src_pr i)]

theorem ext_pr (hp : s.part = t.part) (ht : s.total = t.total)
    (hp' : s.pr = t.pr) : s = t := by
  refine s.ext_inc t hp ht (funext fun i => ?_)
  have e : s.compare t = s.total.id := by
    rw [compare_eq_lift, ht, hp', lift_pr]
  rw [← s.compare_inc t hp i, e, id_comp (s.tgt_inc i)]
variable [Finite κ] (e : κ ≃ ι)

@[simp] theorem reindex_total : (s.reindex e).total = s.total := rfl

@[simp] theorem reindex_part : (s.reindex e).part = fun i => s.part (e i) := rfl

@[simp] theorem reindex_inc : (s.reindex e).inc = fun i => s.inc (e i) := rfl

@[simp] theorem reindex_pr : (s.reindex e).pr = fun i => s.pr (e i) := rfl

@[simp] theorem reindex_refl : s.reindex (Equiv.refl ι) = s := rfl

theorem reindex_reindex {α : Type*} [Finite α] (d : α ≃ κ) :
    (s.reindex e).reindex d = s.reindex (d.trans e) := rfl

theorem reindex_pack (x : ι → C.El) :
    (s.reindex e).pack (fun i => x (e i)) = s.pack x := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  rw [pack_eq, pack_eq]
  exact e.sum_comp (fun i => s.inc i (x i))

theorem reindex_lift (X : C.Ob) (f : ι → C.Arr) :
    (s.reindex e).lift X (fun i => f (e i)) = s.lift X f :=
  sumAll_reindex _ _ e fun i => (Sheet.Arr.comp (s.inc i) (f i))

theorem reindex_desc (Y : C.Ob) (f : ι → C.Arr) :
    (s.reindex e).desc Y (fun i => f (e i)) = s.desc Y f :=
  sumAll_reindex _ _ e fun i => (Sheet.Arr.comp (f i) (s.pr i))

theorem reindex_diag (f : ι → C.Arr) :
    (s.reindex e).diag (t.reindex e) (fun i => f (e i)) = s.diag t f :=
  sumAll_reindex _ _ e fun i => (Sheet.Arr.comp (t.inc i) ((Sheet.Arr.comp (f i) (s.pr i))))

@[simp] theorem reindex_compare :
    (s.reindex e).compare (t.reindex e) = s.compare t :=
  s.reindex_diag t e (fun i => (s.part i).id)
end Stack
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- Cat.Stack.Box.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Cut
open Conjectures.Bsd.SeedC03.Sheet.Stack
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
variable {C : Sheet} {ι κ : Type*}
open scoped Classical
open Ob Arr Cut
namespace Stack

theorem box_eq [Fintype ι] (s : C.Stack ι) (U : ι → C.Cut) :
    s.box U = Finset.univ.sup fun i => (s.inc i).map (U i) := by
  unfold Stack.box
  rw [Subsingleton.elim (Fintype.ofFinite ι) (inferInstance : Fintype ι)]
section
variable [Finite ι] (s t u : C.Stack ι)
  {U V : ι → C.Cut} {W : C.Cut} {x : C.El} {f g : ι → C.Arr} {a : C.Arr}
  {X : C.Ob}

@[simp] theorem mono_inc (i : ι) : (s.inc i).Mono :=
  mono_of_left_inv (g := s.pr i) (by rw [s.pr_inc, s.src_inc])

@[simp] theorem epi_pr (i : ι) : (s.pr i).Epi :=
  epi_of_right_inv (g := s.inc i) (by rw [s.pr_inc, s.tgt_pr])

theorem box_le_iff :
    s.box U ≤ W ↔ ∀ i, (s.inc i).map (U i) ≤ W := by
  let := Fintype.ofFinite ι
  simp only [box_eq, Finset.sup_le_iff, Finset.mem_univ, forall_true_left]

theorem map_inc_le_box (U : ι → C.Cut) (i : ι) :
    (s.inc i).map (U i) ≤ s.box U :=
  s.box_le_iff.mp le_rfl i

theorem box_le_full (U : ι → C.Cut) : s.box U ≤ s.total.full :=
  s.box_le_iff.mpr fun i => (s.tgt_inc i) ▸ map_le_full (s.inc i) (U i)

theorem box_mono (h : ∀ i, U i ≤ V i) : s.box U ≤ s.box V := by
  exact s.box_le_iff.mpr fun i => ((s.inc i).map_mono (h i)).trans (s.map_inc_le_box V i)

theorem map_box_le_iff (a : C.Arr) :
    a.map (s.box U) ≤ W ↔ ∀ i, ((Sheet.Arr.comp a (s.inc i))).map (U i) ≤ W := by
  let := Fintype.ofFinite ι
  simp only [box_eq, map_finset_sup, Finset.sup_le_iff,
    Finset.mem_univ, forall_true_left, map_comp]

theorem map_pr_box' (U : ι → C.Cut) (i : ι) :
    (s.pr i).map (s.box U) = U i ⊓ (s.part i).full := by
  apply le_antisymm
  · refine (s.map_box_le_iff _).mpr fun j => ?_
    by_cases h : i = j
    · subst j; rw [pr_inc, map_id]
    · rw [pr_inc_ne _ h, map_zero_arr]; exact bot_le
  · rw [← map_id, ← s.pr_inc, map_comp]
    exact (s.pr i).map_mono (s.map_inc_le_box U i)

theorem map_pr_box (h : ∀ i, U i ≤ (s.part i).full) (i : ι) :
    (s.pr i).map (s.box U) = U i := by
  rw [map_pr_box', inf_eq_left.mpr (h i)]

theorem pr_mem_of_mem_box (hx : x ∈ s.box U) (i : ι) : s.pr i x ∈ U i := by
  have h := (s.pr i).mem_map_of_mem hx
  rw [map_pr_box'] at h
  exact h.1

theorem inc_mem_box {i : ι} (hx : x ∈ U i) : s.inc i x ∈ s.box U :=
  s.map_inc_le_box U i ((s.inc i).mem_map_of_mem hx)

theorem pack_mem_box {x : ι → C.El} (hx : ∀ i, x i ∈ U i) : s.pack x ∈ s.box U := by
  let := Fintype.ofFinite ι
  rw [pack_eq]
  exact (s.box U).sum_mem fun i _ => s.inc_mem_box (hx i)

theorem mem_box : x ∈ s.box U ↔ x ∈ s.total.full ∧ ∀ i, s.pr i x ∈ U i := by
  constructor
  · exact fun hx => ⟨s.box_le_full U hx, s.pr_mem_of_mem_box hx⟩
  · rintro ⟨hx,h⟩
    rw [← s.pack_pr_of_mem hx]
    exact s.pack_mem_box h

theorem mem_box' : x ∈ s.box U ↔ ∃ y, (∀ i, y i ∈ U i) ∧ s.pack y = x := by
  constructor
  · exact fun hx => ⟨_,s.pr_mem_of_mem_box hx,s.pack_pr_of_mem (s.box_le_full U hx)⟩
  · rintro ⟨y,h,rfl⟩
    exact s.pack_mem_box h

theorem pack_mem_box_iff {x : ι → C.El} (hx : ∀ i, x i ∈ (s.part i).full) :
    s.pack x ∈ s.box U ↔ ∀ i, x i ∈ U i := by
  rw [mem_box, and_iff_right (s.pack_mem x)]
  simp only [pr_pack_of_mem s hx]

theorem inc_mem_box_iff {i : ι} (hx : x ∈ (s.part i).full) :
    s.inc i x ∈ s.box U ↔ x ∈ U i := by
  refine ⟨fun h => ?_,s.inc_mem_box⟩
  rw [← id_apply hx, ← s.pr_inc_same]
  exact s.pr_mem_of_mem_box h i

theorem comap_inc_box' (U : ι → C.Cut) (i : ι) :
    (s.inc i).comap (s.box U) = U i ⊓ (s.part i).full :=
  Cut.ext fun x => by
    rw [mem_comap, src_inc, mem_inf, and_comm (a := x ∈ U i)]
    exact and_congr_right (fun hx => s.inc_mem_box_iff hx)

theorem comap_inc_box (h : ∀ i, U i ≤ (s.part i).full) (i : ι) :
    (s.inc i).comap (s.box U) = U i := by rw [comap_inc_box', inf_eq_left.mpr (h i)]

theorem box_le_iff_comap (h : ∀ i, U i ≤ (s.part i).full) :
    s.box U ≤ W ↔ ∀ i, U i ≤ (s.inc i).comap W := by
  rw [box_le_iff]
  exact forall_congr' fun i => map_le_iff_le_comap (by rw [src_inc]; exact h i)

theorem le_box_iff (h : W ≤ s.total.full) :
    W ≤ s.box U ↔ ∀ i, (s.pr i).map W ≤ U i := by
  simp only [map_le_iff]
  exact ⟨fun le i _ hx => s.pr_mem_of_mem_box (le hx) i,
    fun k x hx => s.mem_box.mpr ⟨h hx,fun i => k i x hx⟩⟩

theorem box_le_box_iff' : s.box U ≤ s.box V ↔ ∀ i, U i ⊓ (s.part i).full ≤ V i := by
  rw [le_box_iff s (s.box_le_full U)]
  simp only [map_pr_box']

theorem box_le_box_iff (h : ∀ i, U i ≤ (s.part i).full) :
    s.box U ≤ s.box V ↔ ∀ i, U i ≤ V i := by
  rw [le_box_iff s (s.box_le_full U)]
  simp only [map_pr_box s h]

theorem box_inj (hU : ∀ i, U i ≤ (s.part i).full) (hV : ∀ i, V i ≤ (s.part i).full) :
    s.box U = s.box V ↔ ∀ i, U i = V i := by
  rw [le_antisymm_iff, box_le_box_iff s hU, box_le_box_iff s hV, ← forall_and]
  exact forall_congr' fun _ => le_antisymm_iff.symm

@[simp] theorem box_bot : s.box (fun _ => ⊥) = ⊥ :=
  bot_unique (s.box_le_iff.mpr fun _ => (map_bot _).le)

@[simp] theorem box_full : s.box (fun i => (s.part i).full) = s.total.full :=
  le_antisymm (s.box_le_full _) fun x hx =>
    s.mem_box.mpr ⟨hx,fun i => s.pr_mem i x⟩

theorem box_inf (U V : ι → C.Cut) : s.box (fun i => U i ⊓ V i) = s.box U ⊓ s.box V :=
  Cut.ext fun x => by
    simp only [mem_box, mem_inf, forall_and]
    exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.1,h.2.2⟩,fun h => ⟨h.1.1,h.1.2,h.2.2⟩⟩

theorem box_sup (U V : ι → C.Cut) : s.box (fun i => U i ⊔ V i) = s.box U ⊔ s.box V :=
  eq_of_forall_ge_iff fun W => by simp only [box_le_iff, map_sup, sup_le_iff, forall_and]

theorem box_finset_sup (d : Finset κ) (U : κ → ι → C.Cut) :
    s.box (fun i => d.sup fun k => U k i) = d.sup fun k => s.box (U k) := by
  induction d using Finset.induction_on with
  | empty => simp
  | insert _ _ _ ih => rw [Finset.sup_insert, ← ih, ← box_sup]; simp only [Finset.sup_insert]

theorem box_inf_full (U : ι → C.Cut) : s.box (fun i => U i ⊓ (s.part i).full) = s.box U := by
  rw [box_inf, box_full, inf_eq_left.mpr (s.box_le_full U)]

theorem box_single [DecidableEq ι] (i : ι) (W : C.Cut) :
    s.box (fun j => if j = i then W else ⊥) = (s.inc i).map W := by
  apply le_antisymm
  · refine s.box_le_iff.mpr fun j => ?_
    split
    · subst j; exact le_rfl
    · rw [map_bot]; exact bot_le
  · simpa only [ite_true] using s.map_inc_le_box (fun j => if j = i then W else ⊥) i

theorem reindex_box [Finite κ] (e : κ ≃ ι) (U : ι → C.Cut) :
    (s.reindex e).box (fun i => U (e i)) = s.box U :=
  eq_of_forall_ge_iff fun W => by
    simp only [box_le_iff, reindex_inc]
    symm; exact e.surjective.forall

theorem map_diag_box (hf : ∀ i, (Sheet.Arr.On (f i) (s.part i) (t.part i))) (U : ι → C.Cut) :
    (s.diag t f).map (s.box U) = t.box fun i => (f i).map (U i) :=
  eq_of_forall_ge_iff fun W => by
    simp only [map_box_le_iff, diag_inc s t hf, map_comp, box_le_iff]

theorem comap_diag_box (hf : ∀ i, (Sheet.Arr.On (f i) (s.part i) (t.part i))) (V : ι → C.Cut) :
    (s.diag t f).comap (t.box V) = s.box fun i => (f i).comap (V i) :=
  Cut.ext fun x => by
    simp only [mem_comap, mem_box, src_diag, pr_diag_apply s t hf]
    apply and_congr_right
    intro _
    rw [and_iff_right ((s.diag_on t f).apply_mem x)]
    exact forall_congr' fun i =>
      (and_iff_right (show s.pr i x ∈ (f i).src.full from (hf i).src ▸ s.pr_mem i x)).symm

theorem im_diag (hf : ∀ i, (Sheet.Arr.On (f i) (s.part i) (t.part i))) :
    (s.diag t f).im = t.box fun i => (f i).im := by
  rw [im, src_diag, ← s.box_full, map_diag_box s t hf]
  exact congrArg t.box (funext fun i => map_full (hf i).src)

theorem ker_diag (hf : ∀ i, (Sheet.Arr.On (f i) (s.part i) (t.part i))) :
    (s.diag t f).ker = s.box fun i => (f i).ker := by
  rw [ker, ← t.box_bot, comap_diag_box s t hf]; rfl

theorem mono_diag_iff (hf : ∀ i, (Sheet.Arr.On (f i) (s.part i) (t.part i))) :
    (s.diag t f).Mono ↔ ∀ i, (f i).Mono := by
  rw [Mono, ker_diag s t hf, ← s.box_bot]
  exact s.box_inj (fun i => (hf i).src ▸ (f i).ker_le_full) (fun _ => bot_le)

theorem epi_diag_iff (hf : ∀ i, (Sheet.Arr.On (f i) (s.part i) (t.part i))) :
    (s.diag t f).Epi ↔ ∀ i, (f i).Epi := by
  rw [Epi, im_diag s t hf, tgt_diag, ← t.box_full]
  refine (t.box_inj (fun i => (hf i).tgt ▸ (f i).im_le_full) (fun _ => le_rfl)).trans ?_
  exact forall_congr' fun i => by rw [Epi, (hf i).tgt]

theorem iso_diag_iff (hf : ∀ i, (Sheet.Arr.On (f i) (s.part i) (t.part i))) :
    (s.diag t f).Iso ↔ ∀ i, (f i).Iso := by
  rw [Iso, mono_diag_iff s t hf, epi_diag_iff s t hf, ← forall_and]; rfl

theorem exact_diag_iff (hf : ∀ i, (Sheet.Arr.On (f i) (s.part i) (t.part i)))
    (hg : ∀ i, (Sheet.Arr.On (g i) (t.part i) (u.part i))) :
    Exact (s.diag t f) (t.diag u g) ↔ ∀ i, Exact (f i) (g i) := by
  have aux {a b : C.Arr} (h : a.tgt = b.src) : Exact a b ↔ a.im = b.ker :=
    ⟨Exact.eq,fun e => ⟨h,e⟩⟩
  rw [aux (by rfl), im_diag s t hf, ker_diag t u hg]
  refine (t.box_inj (fun i => (hf i).tgt ▸ (f i).im_le_full)
    (fun i => (hg i).src ▸ (g i).ker_le_full)).trans ?_
  exact forall_congr' fun i => (aux ((hf i).tgt.trans (hg i).src.symm)).symm

theorem shortExact_diag_iff (hf : ∀ i, (Sheet.Arr.On (f i) (s.part i) (t.part i)))
    (hg : ∀ i, (Sheet.Arr.On (g i) (t.part i) (u.part i))) :
    ShortExact (s.diag t f) (t.diag u g) ↔ ∀ i, ShortExact (f i) (g i) := by
  have aux {a b : C.Arr} : ShortExact a b ↔ Exact a b ∧ a.Mono ∧ b.Epi :=
    ⟨fun h => ⟨h.toExact,h.mono,h.epi⟩,fun h => ⟨h.1,h.2.1,h.2.2⟩⟩
  simp only [aux, forall_and, mono_diag_iff s t hf, epi_diag_iff t u hg,
    exact_diag_iff s t u hf hg]

theorem iso_compare (h : s.part = t.part) : (s.compare t).Iso := by
  rw [compare, iso_diag_iff]
  · exact fun _ => iso_id _
  · simp [h]

theorem map_compare_box (h : s.part = t.part) (U : ι → C.Cut) :
    (s.compare t).map (s.box U) = t.box U :=
  eq_of_forall_ge_iff fun W => by simp only [map_box_le_iff, compare_inc s t h, box_le_iff]

theorem comap_compare_box (h : s.part = t.part) (U : ι → C.Cut) :
    (s.compare t).comap (t.box U) = s.box U := by
  rw [← map_compare_box s t h]
  exact (s.iso_compare t h).mono.comap_map (s.box_le_full U)

theorem map_desc_box_le_iff (hf : ∀ i, (Sheet.Arr.On (f i) (s.part i) X)) :
    (s.desc X f).map (s.box U) ≤ W ↔ ∀ i, (f i).map (U i) ≤ W := by
  simp only [map_box_le_iff, desc_inc s hf]

theorem map_lift_le_box_iff (hf : ∀ i, (Sheet.Arr.On (f i) X (s.part i))) :
    (s.lift X f).map W ≤ s.box U ↔ ∀ i, (f i).map W ≤ U i := by
  rw [le_box_iff s (map_le_full _ _)]
  simp only [← map_comp, pr_lift s hf]

theorem map_box_le_box_iff [Finite κ] (v : C.Stack κ) {V : κ → C.Cut} (ha : a.tgt = v.total) :
    a.map (s.box U) ≤ v.box V ↔ ∀ j i, ((Sheet.Arr.comp (v.pr j) ((Sheet.Arr.comp a (s.inc i))))).map (U i) ≤ V j := by
  rw [le_box_iff v (ha ▸ map_le_full _ _)]
  simp only [← map_comp, map_box_le_iff, comp_assoc]
end

theorem map_box [Fintype ι] (s : C.Stack ι) (a : C.Arr) (U : ι → C.Cut) :
    a.map (s.box U) = Finset.univ.sup fun i => ((Sheet.Arr.comp a (s.inc i))).map (U i) := by
  simp only [box_eq, map_finset_sup, map_comp]

theorem map_desc_box [Fintype ι] (s : C.Stack ι) {X : C.Ob} {f : ι → C.Arr}
    (hf : ∀ i, (Sheet.Arr.On (f i) (s.part i) X)) (U : ι → C.Cut) :
    (s.desc X f).map (s.box U) = Finset.univ.sup fun i => (f i).map (U i) := by
  simp only [map_box, desc_inc s hf]

theorem im_desc [Fintype ι] (s : C.Stack ι) {X : C.Ob} {f : ι → C.Arr}
    (hf : ∀ i, (Sheet.Arr.On (f i) (s.part i) X)) :
    (s.desc X f).im = Finset.univ.sup fun i => (f i).im := by
  rw [im, src_desc, ← s.box_full, map_desc_box s hf]
  exact congrArg (Finset.sup Finset.univ) (funext fun i => map_full (hf i).src)
end Stack
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end
