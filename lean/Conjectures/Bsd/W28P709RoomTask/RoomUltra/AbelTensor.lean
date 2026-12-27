import Conjectures.Bsd.W28P709RoomTask.RoomUltra.Boxes

/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
-/

noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.RadcomC09C10
open Conjectures.Bsd.RadcomC06Faithful (Monster)

open Conjectures.Bsd.SeedC10C13b

-- Cat/Abel/Acts
section
namespace Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr

variable {C D : Sheet} {I J K I' J' K' T S : Tile C} {a b c a' b' c' : C.Arr}
variable {j : C.Map D} [j.PP] [j.Total]
variable {f g f' g' : D.Arr}

namespace Book

abbrev Check (w : Book j) (I J : Tile C) (f : D.Arr) :=
  Test (w.page I) (w.page J) f

def Acts (w : Book j) (I J : Tile C) (f : D.Arr) (a : C.Arr) : Prop :=
  w.Check I J f I I.X.id a

variable {w : Book j}

namespace Acts

lemma check (h : w.Acts I J f a) : w.Check I J f I I.X.id a := h

lemma on (h : w.Acts I J f a) : Arr.On f (w.idx I) (w.idx J) := h.check.on

lemma leg (h : w.Acts I J f a) : Leg I J a := h.check.right

lemma test (h : w.Acts I J f a) (hb : Leg T I b) :
    w.Check I J f T b (Arr.comp a b) := by
  have t := h.check.pre (j.dom_all _) hb
  rw [id_comp hb.on.tgt] at t
  exact t

lemma unique (h : w.Acts I J f a) (k : w.Acts I J g a) : f = g :=
  h.check.unique k.check I.cover_id

lemma comp (k : w.Acts J K g b) (h : w.Acts I J f a) :
    w.Acts I K (Arr.comp g f) (Arr.comp b a) :=
  (k.test h.leg).comp h.check

end Acts

variable (w)

lemma acts_id (I) : w.Acts I I (w.idx I).id I.X.id := Test.id _

lemma acts_arr {X Y} (ha : Arr.On a X Y) :
    w.Acts (.all X) (.all Y) (j.arr a) a := by
  unfold Acts Check
  rw [w.page_all, w.page_all]
  exact Test.full _ _ ha

lemma has_act [D.Reg] (ha : Carries I J a) : ∃ f, w.Acts I J f a := by
  apply descend _ _ (j.dom_all _) (.id _) ha.toLeg I.cover_id
  intro x hx
  obtain ⟨hx,h⟩ := (mem_null (Leg.id I).on).mp hx
  rw [id_apply (I.bound hx)] at h
  exact (mem_null ha.on).mpr ⟨hx, ha.den h⟩

end Book

end Conjectures.Bsd.SeedC03.Sheet.Abel
end

-- Cat/Abel/Mul
section
namespace Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr

variable {C : Sheet} [C.Tensor] [C.Rectangle]
variable {I J K I' J' K' T S : Tile C}
variable {a b c a' b' c' : C.Arr}

namespace Tile

instance : One (Tile C) := ⟨.all 1⟩

instance : Mul (Tile C) :=
  ⟨fun i j => ⟨i.X * j.X, i.hi * j.hi, i.lo * j.hi ⊔ i.hi * j.lo,
    sup_le (mul_le_mul' i.led le_rfl) (mul_le_mul' le_rfl j.led),
    Cut.mul_le_full i.bound j.bound⟩⟩

omit [C.Rectangle] in lemma one_X : (1 : Tile C).X = 1 := rfl
lemma one_hi : (1 : Tile C).hi = 1 := full_one
omit [C.Rectangle] in lemma one_lo : (1 : Tile C).lo = ⊥ := rfl

variable (I J)

lemma mul_X : (I*J).X = I.X * J.X := rfl
lemma mul_hi : (I*J).hi = I.hi * J.hi := rfl
lemma mul_lo : (I*J).lo = I.lo * J.hi ⊔ I.hi * J.lo := rfl

instance : Monoid (Tile C) where
  one_mul _ := by apply Tile.ext <;> simp [mul_X, mul_hi, mul_lo, one_X, one_hi, one_lo]
  mul_one _ := by apply Tile.ext <;> simp [mul_X, mul_hi, mul_lo, one_X, one_hi, one_lo]
  mul_assoc _ _ _ := by
    apply Tile.ext <;> simp only [mul_X, mul_hi, mul_lo,
      Cut.sup_mul_cut, Cut.mul_sup_cut, mul_assoc, sup_assoc]

lemma all_mul (X Y : C.Ob) : all (X*Y) = all X * all Y := by
  apply Tile.ext <;> simp [mul_X, mul_hi, mul_lo, full_mul]

lemma swap_hi : (I.X.swap J.X).map (I*J).hi = (J*I).hi :=
  map_swap_mul I.bound J.bound

lemma swap_lo : (I.X.swap J.X).map (I*J).lo = (J*I).lo := by
  rw [mul_lo, mul_lo, map_sup, map_swap_mul I.low J.bound,
    map_swap_mul I.bound J.low, sup_comm]

end Tile

omit [C.Tensor] [C.Rectangle] in
lemma Leg.src_hi (ha : Leg T I a) : T.hi ≤ a.src.full :=
  ha.on.src ▸ T.bound

lemma Leg.mul (ha : Leg T I a) (hb : Leg S J b) :
    Leg (T*S) (I*J) (a*b) := by
  refine ⟨ha.on.mul hb.on, ?_⟩
  rw [Tile.mul_hi, map_mul_cut ha.src_hi hb.src_hi]
  exact mul_le_mul' ha.hi hb.hi

lemma Leg.mul_cover (ha : Leg T I a) (hb : Leg S J b)
    (ca : a.map T.hi = I.hi) (cb : b.map S.hi = J.hi) :
    (a*b).map (T*S).hi = (I*J).hi := by
  rw [Tile.mul_hi, Tile.mul_hi, map_mul_cut ha.src_hi hb.src_hi, ca, cb]

lemma Carries.swap (I J : Tile C) : Carries (I*J) (J*I) (I.X.swap J.X) :=
  ⟨⟨swap_on .., le_of_eq (I.swap_hi J)⟩, le_of_eq (I.swap_lo J)⟩

end Conjectures.Bsd.SeedC03.Sheet.Abel
end

-- Cat/Abel/Whisker
section
namespace Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr

variable {C : Sheet} [C.Tensor] [C.Rectangle]
variable {I J K I' J' K' T S : Tile C}
variable {a b c a' b' c' : C.Arr}

def Clean (K : Tile C) : Prop :=
  K.lo = ⊥ ∨ C.PureRects

private lemma strip {U : C.Cut} (hu : U ≤ I.hi)
    (h : U = I.hi ∨ Clean K) :
    (U * K.hi) ⊓ (I.hi * K.lo) ≤ U * K.lo := by
  rcases h with rfl | bot | pure
  · exact inf_le_right
  · simp [bot]
  · let := pure
    rw [Cut.mul_inf_mul_cut (hu.trans I.bound) I.bound K.bound K.low,
      inf_eq_left.mpr hu, inf_eq_right.mpr K.led]

private lemma strip_sup {U : C.Cut} (hu : U ≤ I.hi)
    (h : U ⊔ I.lo = I.hi ∨ Clean K) :
    (U * K.hi) ⊓ (I*K).lo ≤ I.lo * K.hi ⊔ U * K.lo :=
  calc
    _ ≤ ((U ⊔ I.lo) * K.hi) ⊓ (I*K).lo :=
        inf_le_inf (mul_le_mul' le_sup_left le_rfl) le_rfl
    _ = ( ((U ⊔ I.lo) * K.hi) ⊓ (I.hi * K.lo)) ⊔ (I.lo * K.hi) := by
        rw [inf_sup_assoc_of_le _ (mul_le_mul' le_sup_right le_rfl), Tile.mul_lo,
          sup_comm (I.lo * K.hi)]
    _ ≤ ((U ⊔ I.lo) * K.lo) ⊔ (I.lo * K.hi) :=
        sup_le_sup (strip (sup_le hu I.led) h) le_rfl
    _ ≤ _ := by
        rw [Cut.sup_mul_cut]
        exact sup_le (sup_le le_sup_right
          ((mul_le_mul' le_rfl K.led).trans le_sup_left)) le_sup_left

lemma imCore_mul (ha : Leg T I a) (K : Tile C) :
    imCore (T*K) (I*K) (a * K.X.id) =
      imCore T I a * K.hi ⊔ I.hi * K.lo := by
  rw [imCore, Tile.mul_hi, map_mul_id ha.src_hi K.bound,
    Tile.mul_lo, imCore, Cut.sup_mul_cut, sup_assoc]

variable [C.FlatRects]

private lemma null_small (ha : Leg T I a) (K : Tile C) :
    nullCut T I a * K.hi ⊔ T.hi * K.lo =
      (T*K).hi ⊓ (a * K.X.id).comap (I.lo * K.hi ⊔ a.map T.hi * K.lo) := by
  have hm : T.hi * K.lo ≤ T.hi * K.hi := mul_le_mul' le_rfl K.led
  have hs : T.hi * K.lo ≤ (a * K.X.id).src.full := by
    rw [src_mul, src_id]
    exact Cut.mul_le_full ha.src_hi K.low
  rw [← map_mul_id ha.src_hi K.low, comap_sup_map, inf_eq_left.mpr hs,
    Tile.mul_hi, ← inf_sup_assoc_of_le _ hm,
    nullCut, Cut.inf_mul_cut ha.src_hi (a.comap_le_full _) K.bound,
    comap_mul_cut (ha.on.tgt ▸ I.low) K.bound, ← inf_assoc,
    inf_eq_left.mpr (mul_le_mul' ha.src_hi le_rfl)]

lemma null_le_mul (ha : Leg T I a) (K : Tile C) :
    nullCut T I a * K.hi ⊔ T.hi * K.lo ≤ nullCut (T*K) (I*K) (a * K.X.id) := by
  rw [null_small ha]
  exact inf_le_inf le_rfl (comap_mono _ (sup_le_sup le_rfl (mul_le_mul' ha.hi le_rfl)))

lemma null_mul (ha : Leg T I a) (cond : imCore T I a = I.hi ∨ Clean K) :
    nullCut (T*K) (I*K) (a * K.X.id) = nullCut T I a * K.hi ⊔ T.hi * K.lo := by
  apply le_antisymm _ (null_le_mul ha K)
  rw [null_small ha]
  apply le_inf inf_le_left
  have le := (ha.mul (.id K)).src_hi
  rw [← map_le_iff_le_comap (inf_le_left.trans le),
      map_inf_comap, Tile.mul_hi, map_mul_id ha.src_hi K.bound]
  exact strip_sup ha.hi cond

lemma kerCore_mul (ha : Leg T I a) (hb : Leg T J b)
    (cov : a.map T.hi = I.hi) (cond : imCore T J b = J.hi ∨ Clean K) :
    kerCore (T*K) (J*K) (a * K.X.id) (b * K.X.id) =
      kerCore T J a b * K.hi ⊔ I.hi * K.lo := by
  rw [kerCore, null_mul hb cond, map_sup,
      map_mul_id ((null_hi ..).trans ha.src_hi) K.bound,
      map_mul_id ha.src_hi K.low, cov]
  rfl

lemma whisker_compat (ha : Leg T I a) (hb : Leg T J b)
    (cov : a.map T.hi = I.hi) (compat : nullCut T I a ≤ nullCut T J b) (K : Tile C) :
    nullCut (T*K) (I*K) (a * K.X.id) ≤ nullCut (T*K) (J*K) (b * K.X.id) := by
  have epi : imCore T I a = I.hi := by rw [imCore, cov, sup_eq_left.mpr I.led]
  rw [null_mul ha (.inl epi)]
  exact (sup_le_sup (mul_le_mul' compat le_rfl) le_rfl).trans (null_le_mul hb K)

end Conjectures.Bsd.SeedC03.Sheet.Abel
end

-- Cat/Abel/TensorArr
section
namespace Conjectures.Bsd.SeedC03.Sheet.Abel.Book
open Ob Arr

variable {C D : Sheet} {I J K I' J' K' T S : Tile C} {a b c a' b' c' : C.Arr}
variable {j : C.Map D} [j.PP] [j.Total]
variable {f g f' g' : D.Arr}
variable [C.Tensor] [C.Rectangle]
variable (w : Book j)

section
variable [C.FlatRects] [j.Embeds] [D.Reg]

private lemma whisker (hf : Arr.On f (w.idx I) (w.idx J)) (K : Tile C) :
    ∃ g, ∀ T a b, w.Check I J f T a b →
      ∀ S c, Leg S K c → w.Check (I*K) (J*K) g (T*S) (a*c) (b*c) := by
  obtain ⟨R, u, v, h, cov, factor⟩ := universal_test (w.page I) (w.page J) hf
  obtain ⟨g,t⟩ := descend (w.page (I*K)) (w.page (J*K)) (j.dom_all _)
    (h.left.mul (.id K)) (h.right.mul (.id K))
    (h.left.mul_cover (.id K) cov K.cover_id)
    (whisker_compat h.left h.right cov h.compat K)
  refine ⟨g, ?_⟩
  intro T a b k S c hc
  obtain ⟨s,hs,rfl,rfl⟩ := factor _ _ _ k
  have t' := t.pre (j.dom_all _) (hs.mul hc)
  rw [← comp_mul_comp (hs.on.tgt.trans h.left.on.src.symm) hc.on.tgt,
      ← comp_mul_comp (hs.on.tgt.trans h.right.on.src.symm) hc.on.tgt, id_comp hc.on.tgt] at t'
  exact t'

private lemma whisker_left (hf : Arr.On f (w.idx I) (w.idx J)) (K : Tile C) :
    ∃ g, ∀ T a b, w.Check I J f T a b →
      ∀ S c, Leg S K c → w.Check (K*I) (K*J) g (S*T) (c*a) (c*b) := by
  obtain ⟨g,hg⟩ := whisker w hf K
  obtain ⟨l,hl⟩ := w.has_act (.swap K I)
  obtain ⟨r,hr⟩ := w.has_act (.swap J K)
  refine ⟨Arr.comp r (Arr.comp g l), ?_⟩
  intro T a b t S c hc
  have L := hl.test (hc.mul t.left)
  rw [swap_nat_on hc.on t.left.on] at L
  have M := (hg _ _ _ t _ _ hc).pre (j.dom_all _) (Carries.swap S T).toLeg
  have N := (hr.test M.right).comp (M.comp L)
  rw [← swap_nat_on hc.on t.right.on, ← comp_assoc (J.X.swap K.X), swap_swap,
      id_comp (hc.on.mul t.right.on).tgt] at N
  exact N

private lemma exists_product (hf : Arr.On f (w.idx I) (w.idx J))
    (hg : Arr.On g (w.idx I') (w.idx J')) :
    ∃ p, ∀ T a b, w.Check I J f T a b →
      ∀ S c d, w.Check I' J' g S c d → w.Check (I*I') (J*J') p (T*S) (a*c) (b*d) := by
  obtain ⟨r,hr⟩ := whisker w hf I'
  obtain ⟨s,hs⟩ := whisker_left w hg J
  exact ⟨Arr.comp s r, fun _ _ _ t _ _ _ u =>
    (hs _ _ _ u _ _ t.right).comp (hr _ _ _ t _ _ u.left)⟩

end

structure Ops where
  mul : D.Arr → D.Arr → D.Arr
  checks {I J I' J' : Tile C} {f g : D.Arr} {T S : Tile C} {a b c d : C.Arr} :
    w.Check I J f T a b → w.Check I' J' g S c d →
      w.Check (I*I') (J*J') (mul f g) (T*S) (a*c) (b*d)
  braid : D.Ob → D.Ob → D.Arr
  swap (I J : Tile C) : w.Acts (I*J) (J*I) (braid (w.idx I) (w.idx J)) (I.X.swap J.X)

omit [C.Tensor] [C.Rectangle] in
lemma on_idx (f : D.Arr) :
    Arr.On f (w.idx (w.idx.symm f.src)) (w.idx (w.idx.symm f.tgt)) :=
  ⟨(w.idx.apply_symm_apply _).symm, (w.idx.apply_symm_apply _).symm⟩

lemma has_ops [C.FlatRects] [j.Embeds] [D.Reg] : Nonempty (Ops w) := by
  choose mul hm using fun f g => exists_product w (w.on_idx f) (w.on_idx g)
  choose swap hs using fun X Y =>
    w.has_act (.swap (w.idx.symm X) (w.idx.symm Y))
  refine ⟨mul, ?_, swap, ?_⟩
  · intro I J I' J' f g T S a b c d h k
    have hf : Arr.On f (w.idx I) (w.idx J) := h.on
    have hg : Arr.On g (w.idx I') (w.idx J') := k.on
    have hp := hm f g
    simp only [hf.src, hf.tgt, hg.src, hg.tgt, Equiv.symm_apply_apply] at hp
    exact hp _ _ _ h _ _ _ k
  · intro I J
    simpa only [Equiv.symm_apply_apply] using hs (w.idx I) (w.idx J)

end Conjectures.Bsd.SeedC03.Sheet.Abel.Book
end

-- Cat/Abel/TensorLaws
section
namespace Conjectures.Bsd.SeedC03.Sheet.Abel.Book
open Ob Arr

variable {C D : Sheet} {I J K I' J' K' T S : Tile C} {a b c a' b' c' : C.Arr}
variable {j : C.Map D} [j.PP] [j.Total]
variable {f g f' g' : D.Arr}
variable [C.Tensor] [C.Rectangle]

namespace Ops

variable {w : Book j} (p : w.Ops)

lemma acts_mul (h : w.Acts I J f a) (k : w.Acts I' J' g c) :
    w.Acts (I*I') (J*J') (p.mul f g) (a*c) := by
  unfold Acts
  rw [Tile.mul_X, Ob.id_mul]
  exact p.checks h.check k.check

lemma mul_id (I J) : p.mul (w.idx I).id (w.idx J).id = (w.idx (I*J)).id := by
  have h := w.acts_id (I*J)
  rw [Tile.mul_X, Ob.id_mul] at h
  exact (p.acts_mul (w.acts_id I) (w.acts_id J)).unique h

lemma swap_swap (I J) :
    Arr.comp (p.braid (w.idx I) (w.idx J)) (p.braid (w.idx J) (w.idx I)) = (w.idx (J*I)).id := by
  have h := (p.swap I J).comp (p.swap J I)
  rw [Ob.swap_swap] at h
  exact h.unique (w.acts_id _)

lemma braid_mul (I J K) :
    p.braid (w.idx (I*J)) (w.idx K) =
    Arr.comp (p.mul (p.braid (w.idx I) (w.idx K)) (w.idx J).id) (p.mul (w.idx I).id (p.braid (w.idx J) (w.idx K))) := by
  have h := p.swap (I*J) K
  rw [Tile.mul_X, swap_mul_left] at h
  apply h.unique
  rw [show I*J*K = I*(J*K) from mul_assoc .., ← mul_assoc K]
  apply Acts.comp (p.acts_mul (p.swap I K) (w.acts_id J))
  rw [mul_assoc]
  exact p.acts_mul (w.acts_id I) (p.swap J K)

variable [D.Reg] [j.Embeds]

omit [C.Tensor] [C.Rectangle] in
private lemma test (w : Book j) (f : D.Arr) :
    ∃ I J T a b, w.Check I J f T a b ∧ a.map T.hi = I.hi :=
  ⟨_,_,has_test (w.page _) (w.page _) (w.on_idx f)⟩

lemma one_mul_arr (f : D.Arr) : p.mul (w.idx 1).id f = f := by
  obtain ⟨_,_,_,_,_,h,cov⟩ := test w f
  have t := p.checks (w.acts_id 1).check h
  simp only [Tile.one_X, id_one, one_mul] at t
  exact t.unique h cov

lemma mul_one_arr (f : D.Arr) : p.mul f (w.idx 1).id = f := by
  obtain ⟨_,_,_,_,_,h,cov⟩ := test w f
  have t := p.checks h (w.acts_id 1).check
  simp only [Tile.one_X, id_one, mul_one] at t
  exact t.unique h cov

lemma assoc (f g r : D.Arr) : p.mul (p.mul f g) r = p.mul f (p.mul g r) := by
  obtain ⟨_,_,_,_,_,h,cv⟩ := test w f
  obtain ⟨_,_,_,_,_,k,cw⟩ := test w g
  obtain ⟨_,_,_,_,_,l,cx⟩ := test w r
  have t := p.checks (p.checks h k) l
  have v := p.checks k l
  simp only [mul_assoc] at t
  exact t.unique (p.checks h v)
    (h.left.mul_cover v.left cv (k.left.mul_cover l.left cw cx))

lemma add (par : f.Par g) (r : D.Arr) :
    p.mul (f+g) r = p.mul f r + p.mul g r := by
  obtain ⟨I,J,_,_,_,h0,_⟩ := test w f
  obtain ⟨_,_,_,_,_,l,cx⟩ := test w r
  obtain ⟨_,_,_,_,h,k,cv⟩ := joint_add (w.page I) (w.page J) h0.on
    (g := g) ⟨par.src.symm.trans h0.on.src, par.tgt.symm.trans h0.on.tgt⟩
  have t := p.checks (h.add k) l
  rw [add_mul_arr (h.right.on.par k.right.on)] at t
  exact t.unique ((p.checks h l).add (p.checks k l)) (h.left.mul_cover l.left cv cx)

omit [C.Tensor] [C.Rectangle] in
private lemma chain (w : Book j) (m : f.tgt = g.src) :
    ∃ I J K T a b c, w.Check I J f T a b ∧ w.Check J K g T b c ∧ a.map T.hi = I.hi := by
  have h := w.on_idx f
  rw [m] at h
  exact ⟨_,_,_,joint_comp (w.page _) (w.page _) (w.page _) h (w.on_idx g)⟩

lemma comp (m : f.tgt = g.src) (m' : f'.tgt = g'.src) :
    p.mul (Arr.comp g f) (Arr.comp g' f') = Arr.comp (p.mul g g') (p.mul f f') := by
  obtain ⟨_,_,_,_,_,_,_,h,k,cv⟩ := chain w m
  obtain ⟨_,_,_,_,_,_,_,h',k',cv'⟩ := chain w m'
  exact (p.checks (k.comp h) (k'.comp h')).unique
    ((p.checks k k').comp (p.checks h h')) (h.left.mul_cover h'.left cv cv')

lemma natural (f g : D.Arr) :
    Arr.comp (p.braid f.tgt g.tgt) (p.mul f g) = Arr.comp (p.mul g f) (p.braid f.src g.src) := by
  obtain ⟨I,J,T,a,b,h,cv⟩ := test w f
  obtain ⟨K,L,S,c,d,k,cw⟩ := test w g
  rw [h.on.src, h.on.tgt, k.on.src, k.on.tgt]
  have lhs := ((p.swap J L).test (h.right.mul k.right)).comp (p.checks h k)
  have r := (p.swap I K).test (h.left.mul k.left)
  rw [swap_nat_on h.left.on k.left.on] at r
  rw [swap_nat_on h.right.on k.right.on] at lhs
  apply lhs.unique _ (h.left.mul_cover k.left cv cw)
  exact ((p.checks k h).pre (j.dom_all _) (Carries.swap T S).toLeg).comp r

lemma mul_on (f g : D.Arr) :
    Arr.On (p.mul f g) (w.idx (w.idx.symm f.src * w.idx.symm g.src))
      (w.idx (w.idx.symm f.tgt * w.idx.symm g.tgt)) := by
  obtain ⟨_,_,_,h,_⟩ := has_test (w.page _) (w.page _) (w.on_idx f)
  obtain ⟨_,_,_,k,_⟩ := has_test (w.page _) (w.page _) (w.on_idx g)
  exact (p.checks h k).on

end Ops

structure Compatible (w : Book j) [D.Tensor] : Prop where
  one : w.idx 1 = 1
  prod (I J : Tile C) : w.idx (I*J) = w.idx I * w.idx J
  checks {I J I' J' : Tile C} {f g : D.Arr} {T S : Tile C} {a b c d : C.Arr} :
    w.Check I J f T a b → w.Check I' J' g S c d →
      w.Check (I*I') (J*J') (f*g) (T*S) (a*c) (b*d)
  swap (I J : Tile C) : w.Acts (I*J) (J*I) ((w.idx I).swap (w.idx J)) (I.X.swap J.X)

lemma compatible_tensor (w : Book j) [C.FlatRects] [j.Embeds] [D.Reg] :
    ∃ (_ : D.Tensor), w.Compatible := by
  obtain ⟨p⟩ := w.has_ops
  let m (X Y : D.Ob) := w.idx (w.idx.symm X * w.idx.symm Y)
  let : Monoid D.Ob := {
    one := w.idx 1
    mul := m
    one_mul X := by change m (w.idx 1) X = X; simp [m]
    mul_one X := by change m X (w.idx 1) = X; simp [m]
    mul_assoc X Y Z := by change m (m X Y) Z = m X (m Y Z); simp [m, mul_assoc] }
  have prod (I J) : w.idx (I*J) = w.idx I * w.idx J := by
    change _ = m _ _
    simp [m]
  let : Monoid D.Arr := {
    one := (w.idx 1).id
    mul := p.mul
    one_mul := p.one_mul_arr
    mul_one := p.mul_one_arr
    mul_assoc := p.assoc }
  let t : D.Tensor := {
    braid := p.braid
    src_mul f g := (p.mul_on f g).src
    tgt_mul f g := (p.mul_on f g).tgt
    id_one := rfl
    id_mul X Y := by
      obtain ⟨I,rfl⟩ := w.idx.surjective X
      obtain ⟨J,rfl⟩ := w.idx.surjective Y
      rw [← prod]
      exact (p.mul_id I J).symm
    comp_mul_comp := p.comp
    addMul := p.add
    braid_nat := p.natural
    braid_on X Y := by
      obtain ⟨I,rfl⟩ := w.idx.surjective X
      obtain ⟨J,rfl⟩ := w.idx.surjective Y
      rw [← prod, ← prod]
      exact (p.swap I J).on
    braid_braid X Y := by
      obtain ⟨I,rfl⟩ := w.idx.surjective X
      obtain ⟨J,rfl⟩ := w.idx.surjective Y
      rw [← prod]
      exact p.swap_swap I J
    braid_mul X Y Z := by
      obtain ⟨I,rfl⟩ := w.idx.surjective X
      obtain ⟨J,rfl⟩ := w.idx.surjective Y
      obtain ⟨K,rfl⟩ := w.idx.surjective Z
      rw [← prod]
      exact p.braid_mul I J K }
  exact ⟨t, rfl, prod, p.checks, p.swap⟩

end Conjectures.Bsd.SeedC03.Sheet.Abel.Book
end

-- Cat/Abel/TensorExact
section
namespace Conjectures.Bsd.SeedC03.Sheet.Abel.Book.Compatible
open Ob Arr

variable {C D : Sheet} {I J K I' J' K' T S : Tile C} {a b c a' b' c' : C.Arr}
variable {j : C.Map D} [j.PP] [j.Total]
variable {f g f' g' : D.Arr}
variable [C.Tensor] [C.Rectangle]
variable [D.Tensor] {w : Book j} (p : w.Compatible)
include p

section
variable [j.Embeds] [D.Reg]

lemma epi_whisker (e : f.Epi) (K : Tile C) : (f * (w.idx K).id).Epi := by
  obtain ⟨I, hi⟩ := w.idx.surjective f.src
  obtain ⟨J, hj⟩ := w.idx.surjective f.tgt
  obtain ⟨T,a,b,t,cov⟩ := has_test (w.page I) (w.page J) (f := f) ⟨hi.symm,hj.symm⟩
  have u := p.checks t (w.acts_id K).check
  rw [u.epi_iff (t.left.mul_cover (.id K) cov K.cover_id), imCore_mul t.right,
    (t.epi_iff cov).mp e, Tile.mul_hi]
  exact sup_eq_left.mpr (mul_le_mul' le_rfl K.led)

variable [C.FlatRects]

lemma exact_whisker (ex : Exact f g) (cond : g.Epi ∨ Clean K) :
    Exact (f * (w.idx K).id) (g * (w.idx K).id) := by
  have hf := w.on_idx f
  rw [ex.mid] at hf
  obtain ⟨_,_,_,t,cov⟩ := has_test (w.page _) (w.page _) hf
  obtain ⟨_,_,_,u,cov'⟩ := has_test (w.page _) (w.page _) (w.on_idx g)
  apply (p.checks t (w.acts_id K).check).of_exact_core
    (t.left.mul_cover (.id K) cov K.cover_id)
    (p.checks u (w.acts_id K).check)
    (u.left.mul_cover (.id K) cov' K.cover_id)
  rw [u.epi_iff cov'] at cond
  rw [imCore_mul t.right, kerCore_mul u.left u.right cov' cond, t.exact_core cov u cov' ex]

lemma flat (h : Clean K) : (w.idx K).Flat := fun _ _ ex => p.exact_whisker ex (.inr h)

lemma rightExact : D.RightExact where
  epi X := by
    obtain ⟨K,rfl⟩ := w.idx.surjective X
    exact fun _ e => p.epi_whisker e K
  exact X := by
    obtain ⟨K,rfl⟩ := w.idx.surjective X
    exact fun _ _ ex e => p.exact_whisker ex (.inl e)

lemma biexact (h : C.PureRects) : D.Biexact where
  flat X := by
    obtain ⟨K,rfl⟩ := w.idx.surjective X
    exact p.flat (.inr h)

lemma flatImage : j.FlatImage where
  flat_sub {X P i} d hi mi := by
    obtain ⟨U,hu,e⟩ := Map.CutSurj.cut_surj X d _ (hi.tgt ▸ i.im_le_full)
    let s : D.Slice := { host := j.ob X, obj := P, mid := P, i := i, p := P.id }
    have hs : s.Valid := ⟨hi, on_self _, mi, epi_id _⟩
    let I := Tile.sub X U hu
    let A := w.page I
    have lo : A.lo = s.lo := by
      rw [A.eq_lo, s.lo_eq]
      change j.cut ⊥ = i.map P.id.ker
      rw [ker_id, map_bot, j.cut_bot]
    obtain ⟨r, hr, iso⟩ := A.valid.exists_over_iso hs A.eq_host lo (A.eq_hi.trans e)
    exact (p.flat (K := I) (.inl rfl)).iso hr.obj iso

end

lemma acts_mul (h : w.Acts I J f a) (k : w.Acts I' J' g b) :
    w.Acts (I*I') (J*J') (f*g) (a*b) := by
  unfold Acts
  rw [Tile.mul_X, Ob.id_mul]
  exact p.checks h.check k.check

lemma ob_one : j.ob 1 = 1 := (w.idx_all 1).symm.trans p.one

lemma ob_mul (X Y) : j.ob (X*Y) = j.ob X * j.ob Y := by
  rw [← w.idx_all, Tile.all_mul, p.prod, w.idx_all, w.idx_all]

lemma arr_mul (a b : C.Arr) : j.arr (a*b) = j.arr a * j.arr b := by
  have h := w.acts_arr (a.on_self.mul b.on_self)
  rw [Tile.all_mul, Tile.all_mul] at h
  exact h.unique (p.acts_mul (w.acts_arr a.on_self) (w.acts_arr b.on_self))

lemma arr_swap (X Y : C.Ob) : j.arr (X.swap Y) = (j.ob X).swap (j.ob Y) := by
  have h := w.acts_arr (swap_on X Y)
  rw [Tile.all_mul, Tile.all_mul] at h
  rw [← w.idx_all, ← w.idx_all]
  exact h.unique (p.swap _ _)

omit [C.Tensor] [C.Rectangle] [D.Tensor] p in
private lemma im_inc {X : C.Ob} {U : C.Cut} (hu : U ≤ X.full)
    (h : w.Acts (.sub X U hu) (.all X) f X.id) :
    f.im = j.cut U := by
  have e := h.check.pull_im (Tile.cover_id _)
  have tgt := h.on.tgt.trans (w.idx_all X)
  rw [w.page_all, Window.full_pull _ (tgt ▸ f.im_le_full)] at e
  change f.im = j.cut (X.id.map U ⊔ ⊥) at e
  rwa [sup_bot_eq, map_id, inf_eq_left.mpr hu] at e

omit p in
private lemma sub_mul {X Y : C.Ob} {U V : C.Cut}
    (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    Tile.sub X U hu * Tile.sub Y V hv =
      Tile.sub (X*Y) (U*V) (Cut.mul_le_full hu hv) := by
  apply Tile.ext
  · rfl
  · rfl
  · change ⊥ * V ⊔ U * ⊥ = ⊥
    simp

lemma cut_mul [D.Reg] [D.Rectangle] {X Y : C.Ob} {U V : C.Cut}
    (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    j.cut (U*V) = j.cut U * j.cut V := by
  have c : Carries (.sub X U hu) (.all X) X.id := .byId rfl hu le_rfl
  have c' : Carries (.sub Y V hv) (.all Y) Y.id := .byId rfl hv le_rfl
  obtain ⟨f,h⟩ := w.has_act c
  obtain ⟨g,k⟩ := w.has_act c'
  have t := p.acts_mul h k
  rw [sub_mul, ← Tile.all_mul, ← Ob.id_mul] at t
  rw [← im_inc _ t, im_mul, im_inc hu h, im_inc hv k]

end Conjectures.Bsd.SeedC03.Sheet.Abel.Book.Compatible
end

-- Cat/Abel/Existence
section
namespace Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr

theorem abel (C : Sheet) :
    ∃ (D : Sheet) (_ : D.Ab) (j : C.Map D) (_ : j.Total) (_ : j.PP),
      j.Embeds ∧ j.Spans ∧ j.StrictAdd ∧ Function.Injective j.ob := by
  obtain ⟨D, d, j, t, m, e, s, ⟨w⟩⟩ := exists_book C
  exact ⟨D, d, j, t, m, e, w.spans, s, w.injective⟩

theorem tensor (C : Sheet) [C.Tensor] [C.Rectangle] [C.FlatRects] :
    ∃ (D : Sheet) (_ : D.Ab) (_ : D.Tensor) (_ : D.Rectangle)
      (_ : D.RightExact) (j : C.Map D) (_ : j.Total) (_ : j.PP) (_ : j.Sym),
      j.Embeds ∧ j.Spans ∧ j.StrictAdd ∧ j.StrictMul ∧ j.Rect ∧
      j.FlatImage ∧ Function.Injective j.ob ∧ (C.PureRects → D.Biexact) := by
  obtain ⟨D, d, j, t, m, e, s, ⟨w⟩⟩ := exists_book C
  obtain ⟨ten,p⟩ := w.compatible_tensor
  let rex := p.rightExact
  let rect := regRectangleP709 D
  have stamp := j.strictData p.ob_one p.arr_mul p.arr_swap
  let sym := stamp.sym
  have sm : j.StrictMul := stamp.strictMul
  refine ⟨D, d, ten, rect, rex, j, t, m, sym, e, w.spans, s, sm, ⟨?_⟩,
    p.flatImage, w.injective, p.biexact⟩
  intro X Y dx dy U V hu hv
  rw [Map.StrictMul.split_id X Y dx dy, p.cut_mul hu hv, map_id]
  exact inf_eq_left.mpr (Cut.mul_le_full (j.cut_le_full dx hu) (j.cut_le_full dy hv))

end Conjectures.Bsd.SeedC03.Sheet.Abel
end

end
