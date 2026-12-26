import Mathlib
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.Intervals

/- Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
HW denotes OAI/NumberTheory/HeckeWeil. The other modules are under
OAI/NumberTheory/BSD/RADCOM. Operations use the verified BSD signatures. -/

open Conjectures.Bsd.SeedC03

/- Cat.Abel.Descend -/
noncomputable section FromCatAbelDescend

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr

variable {C D : Sheet} {I J K T S : Tile C} {a b c s : C.Arr}
variable {j : C.Map D} [j.PP]
variable {A : Window j I} {B : Window j J} {L : Window j K}
variable {f g : D.Arr} {x y z : D.El}

private lemma realize_leg (A : Window j I) (dt : j.Dom T.X)
    (ha : Leg T I a) (i : D.Arr) (hi : i.im = j.cut T.hi) :
    ∃ r, ((Conjectures.Bsd.SeedC03.Sheet.Arr.On r i.src A.obj)) ∧ ∀ x, r x = A.cls (j.arr a (i x)) := by
  have tgt : ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp (j.arr a) i)).tgt = A.i.tgt :=
    (j.arr_on ha.on).tgt.trans A.i_on.tgt.symm
  have le : ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp (j.arr a) i)).im ≤ A.i.im := by
    rw [A.i_im]
    exact map_le_iff.mpr (fun x _ => ha.mem dt A.dom (hi ▸ i.apply_mem_im x))
  obtain ⟨g, hg, e⟩ := (exists_comp_eq_iff A.valid.mono tgt).mpr le
  exact ⟨(Conjectures.Bsd.SeedC03.Sheet.Arr.comp A.p g), ⟨hg.src, A.valid.p.tgt⟩, fun x => by
    rw [← comp_apply (j.arr a), ← e, comp_apply, comp_apply, A.cls_i]⟩

variable [D.Reg]

lemma descend (A : Window j I) (B : Window j J) (dt : j.Dom T.X)
    (ha : Leg T I a) (hb : Leg T J b) (cov : a.map T.hi = I.hi)
    (compat : nullCut T I a ≤ nullCut T J b) :
    ∃ f, Test A B f T a b := by
  have hi := im_incl (j.cut_le_full dt T.bound)
  generalize (j.ob T.X).incl (j.cut T.hi) = i at hi
  obtain ⟨r, hr, er⟩ := realize_leg A dt ha i hi
  obtain ⟨s, hs, es⟩ := realize_leg B dt hb i hi
  have epi : r.Epi := by
    apply epi_iff.mpr
    intro x hx
    obtain ⟨z, hz, rfl⟩ := A.cover ha dt cov (hr.tgt ▸ hx)
    obtain ⟨y, hy, rfl⟩ := mem_im.mp (hi.symm ▸ hz)
    exact ⟨y, hr.src ▸ hy, er y⟩
  have src := hs.src.trans hr.src.symm
  have le : r.ker ≤ s.ker := by
    intro x hx
    rw [mem_ker, er] at hx
    have hh := (A.mem_null dt ha).mpr ⟨hi ▸ i.apply_mem_im x, hx.2⟩
    rw [mem_ker, src, es]
    exact ⟨hx.1, ((B.mem_null dt hb).mp (j.cut_mono compat hh)).2⟩
  obtain ⟨f, on, e⟩ := (exists_eq_comp_iff epi src).mpr le
  rw [hr.tgt, hs.tgt] at on
  refine ⟨f, on, dt, ha, hb, ?_⟩
  intro z hz
  rw [← hi] at hz
  obtain ⟨y, _, rfl⟩ := mem_im.mp hz
  rw [← er, ← comp_apply, e, es]

lemma solution (hf : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f A.obj B.obj)) (dt : j.Dom T.X)
    (ha : Leg T I a) (hb : Leg T J b) :
    ∃ V : D.Cut, ∀ z, z ∈ V ↔ z ∈ j.cut T.hi ∧
      f (A.cls (j.arr a z)) = B.cls (j.arr b z) := by
  have hi := im_incl (j.cut_le_full dt T.bound)
  generalize (j.ob T.X).incl (j.cut T.hi) = i at hi
  obtain ⟨r, hr, er⟩ := realize_leg A dt ha i hi
  obtain ⟨s, hs, es⟩ := realize_leg B dt hb i hi
  have e (x) : x ∈ ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp f r) - s).ker ↔ x ∈ i.src.full ∧
      f (A.cls (j.arr a (i x))) = B.cls (j.arr b (i x)) := by
    rw [mem_ker, src_sub, src_comp, hr.src, sub_apply ((hf.comp hr).par hs),
      comp_apply, er, es, sub_eq_iff_eq_add, zero_add]
  refine ⟨i.map ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp f r) - s).ker, fun z => ?_⟩
  rw [← hi, mem_im, mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [e] at hx
    exact ⟨⟨x, hx.1, rfl⟩, hx.2⟩
  · rintro ⟨⟨x, hx, rfl⟩, eq⟩
    exact ⟨x, (e x).mpr ⟨hx, eq⟩, rfl⟩

end Conjectures.Bsd.SeedC03.Sheet.Abel

end
end
end FromCatAbelDescend

/- Cat.Abel.Universal -/
noncomputable section FromCatAbelUniversal

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr

variable {C D : Sheet} {I J K T S : Tile C} {a b c s : C.Arr}
variable {j : C.Map D} [j.PP]
variable {A : Window j I} {B : Window j J} {L : Window j K}
variable {f g : D.Arr} {x y z : D.El}

private lemma cut_pair (di : j.Dom I.X) (dj : j.Dom J.X)
    (hx : x ∈ j.cut I.hi) (hy : y ∈ j.cut J.hi) :
    ∃ z ∈ j.cut ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus I J)).hi,
      j.arr (I.X.fst J.X) z = x ∧ j.arr (I.X.snd J.X) z = y := by
  have h := zip_mem_box_of_mem (j.ob I.X) (j.ob J.X) hx hy
  rw [← j.addator_box di dj I.bound J.bound] at h
  obtain ⟨z, hz, e⟩ := mem_map.mp h
  refine ⟨z, hz, ?_, ?_⟩
  · rw [← j.fst_addator, comp_apply, e, fst_zip]
    exact id_apply (j.cut_le_full di I.bound hx)
  · rw [← j.snd_addator, comp_apply, e, snd_zip]
    exact id_apply (j.cut_le_full dj J.bound hy)

lemma Leg.pair (ha : Leg S I a) (hb : Leg S J b) :
    Leg S ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus I J)) (a.pair b) :=
  ⟨ha.on.pair hb.on, map_le_iff.mpr fun _ hx => by
    rw [ha.on.pair_apply hb.on]
    exact zip_mem_box_of_mem _ _ (ha.num hx) (hb.num hx)⟩

variable [j.Embeds] [D.Reg]

private lemma restrict_solution (hf : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f A.obj B.obj)) (dt : j.Dom T.X)
    (ha : Leg T I a) (hb : Leg T J b) :
    ∃ U, U ≤ T.hi ∧
      (∀ z, z ∈ j.cut U ↔ z ∈ j.cut T.hi ∧
        f (A.cls (j.arr a z)) = B.cls (j.arr b z)) ∧
      ∀ S s, Leg S T s → Test A B f S ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp a s)) ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp b s)) → s.map S.hi ≤ U := by
  obtain ⟨V, h⟩ := solution (A := A) (B := B) hf dt ha hb
  have le : V ≤ j.cut T.hi := fun z hz => ((h z).mp hz).1
  obtain ⟨U, hu, rfl⟩ := Map.CutSurj.cut_surj _ dt V (le.trans (j.cut_le_full dt T.bound))
  refine ⟨U, Map.Reflects.le_of dt hu T.bound le, h, ?_⟩
  intro S s hs t
  apply Map.Reflects.le_of dt (hs.hi.trans T.bound) hu
  rw [cut_map_on hs.on t.dom dt S.bound]
  apply map_le_iff.mpr
  intro z hz
  have e := t.eval hz
  rw [arr_comp_on hs.on ha.on t.dom dt A.dom, arr_comp_on hs.on hb.on t.dom dt B.dom] at e
  exact (h _).mpr ⟨hs.mem t.dom dt hz, e⟩

private lemma lift_test (A : Window j I) (B : Window j J)
    (hf : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f A.obj B.obj)) (ds : j.Dom S.X) (hc : Leg S I c) :
    ∃ T a b, Test A B f T ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp c a)) b ∧ Leg T S a ∧ a.map T.hi = S.hi ∧
    ∀ R u v, Leg R S u → Test A B f R ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp c u)) v →
        ∃ s, Leg R T s ∧ (Conjectures.Bsd.SeedC03.Sheet.Arr.comp a s) = u ∧ (Conjectures.Bsd.SeedC03.Sheet.Arr.comp b s) = v := by
  let a := S.X.fst J.X
  let b := S.X.snd J.X
  have ha : Leg ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus S J)) S a := (Carries.fst S J).toLeg
  have hb : Leg ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus S J)) J b := (Carries.snd S J).toLeg
  have d : j.Dom ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus S J)).X := j.dom_plus ds B.dom
  obtain ⟨U, hu, sol, factor⟩ :=
    restrict_solution (A := A) (B := B) hf d (hc.comp ha) hb
  let T := Tile.sub _ _ (hu.trans ((Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus S J)).bound)
  have ha' : Leg T S a := ⟨ha.on, (a.map_mono hu).trans ha.hi⟩
  have hb' : Leg T J b := ⟨hb.on, (b.map_mono hu).trans hb.hi⟩
  refine ⟨T, a, b, ⟨hf, d, hc.comp ha', hb', fun hz => ((sol _).mp hz).2⟩,
    ha', le_antisymm ha'.hi ?_, ?_⟩
  · apply Map.Reflects.le_of ds S.bound (ha'.hi.trans S.bound)
    rw [cut_map_on ha'.on d ds T.bound]
    intro x hx
    obtain ⟨y, hy, e⟩ := B.surj (hf.apply_mem (A.cls (j.arr c x)))
    obtain ⟨z, hz, e1, e2⟩ := cut_pair ds B.dom hx hy
    refine mem_map.mpr ⟨z, (sol z).mpr ⟨hz, ?_⟩, e1⟩
    change j.arr a z = x at e1
    change j.arr b z = y at e2
    rw [arr_comp_on ha.on hc.on d ds A.dom, comp_apply, e1, e2, e]
  · intro R u v hul t
    have hs := hul.pair t.right
    have hv := t.right.on
    have eu : a.comp (u.pair v) = u := by
      unfold a
      rw [← hul.on.tgt, ← hv.tgt, Arr.fst_comp_pair]
    have ev : (Conjectures.Bsd.SeedC03.Sheet.Arr.comp b (u.pair v)) = v :=
      snd_comp_pair hul.on.tgt hv.tgt (hul.on.src.trans hv.src.symm)
    exact ⟨_, ⟨hs.on, factor _ _ hs (by rw [comp_assoc, eu, ev]; exact t)⟩, eu, ev⟩

lemma universal_test (A : Window j I) (B : Window j J) (hf : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f A.obj B.obj)) :
    ∃ T a b, Test A B f T a b ∧ a.map T.hi = I.hi ∧
    ∀ S u v, Test A B f S u v → ∃ s, Leg S T s ∧ (Conjectures.Bsd.SeedC03.Sheet.Arr.comp a s) = u ∧ (Conjectures.Bsd.SeedC03.Sheet.Arr.comp b s) = v := by
  obtain ⟨T, a, b, h, ha, cov, factor⟩ := lift_test A B hf A.dom (.id I)
  rw [id_comp ha.on.tgt] at h
  exact ⟨T, a, b, h, cov, fun _ _ _ t =>
    factor _ _ _ t.left (by rw [id_comp t.left.on.tgt]; exact t)⟩

lemma has_test (A : Window j I) (B : Window j J) (hf : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f A.obj B.obj)) :
    ∃ T a b, Test A B f T a b ∧ a.map T.hi = I.hi := by
  obtain ⟨T,a,b,h,cov,_⟩ := universal_test A B hf
  exact ⟨T,a,b,h,cov⟩

lemma joint_comp (A : Window j I) (B : Window j J) (L : Window j K)
    (hf : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f A.obj B.obj)) (hg : (Conjectures.Bsd.SeedC03.Sheet.Arr.On g B.obj L.obj)) :
    ∃ T a b c, Test A B f T a b ∧ Test B L g T b c ∧ a.map T.hi = I.hi := by
  obtain ⟨S, u, v, h, cov⟩ := has_test A B hf
  obtain ⟨T, s, c, k, hs, cov', _⟩ := lift_test B L hg h.dom h.right
  exact ⟨T, (Conjectures.Bsd.SeedC03.Sheet.Arr.comp u s), (Conjectures.Bsd.SeedC03.Sheet.Arr.comp v s), c, h.pre k.dom hs, k, by rw [map_comp, cov', cov]⟩

lemma joint_add (A : Window j I) (B : Window j J)
    (hf : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f A.obj B.obj)) (hg : (Conjectures.Bsd.SeedC03.Sheet.Arr.On g A.obj B.obj)) :
    ∃ T a b c, Test A B f T a b ∧ Test A B g T a c ∧ a.map T.hi = I.hi := by
  obtain ⟨S, u, v, h, cov⟩ := has_test A B hf
  obtain ⟨T, s, c, k, hs, cov', _⟩ := lift_test A B hg h.dom h.left
  exact ⟨T, (Conjectures.Bsd.SeedC03.Sheet.Arr.comp u s), (Conjectures.Bsd.SeedC03.Sheet.Arr.comp v s), c, h.pre k.dom hs, k, by rw [map_comp, cov', cov]⟩

end Conjectures.Bsd.SeedC03.Sheet.Abel

end
end
end FromCatAbelUniversal

/- Cat.Abel.Acts -/
noncomputable section FromCatAbelActs

section
noncomputable section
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

lemma on (h : w.Acts I J f a) : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f (w.idx I) (w.idx J)) := h.check.on

lemma leg (h : w.Acts I J f a) : Leg I J a := h.check.right

lemma test (h : w.Acts I J f a) (hb : Leg T I b) :
    w.Check I J f T b ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp a b)) := by
  have t := h.check.pre (j.dom_all _) hb
  rw [id_comp hb.on.tgt] at t
  exact t

lemma unique (h : w.Acts I J f a) (k : w.Acts I J g a) : f = g :=
  h.check.unique k.check I.cover_id

lemma comp (k : w.Acts J K g b) (h : w.Acts I J f a) :
    w.Acts I K ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f)) ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp b a)) :=
  (k.test h.leg).comp h.check

end Acts

variable (w)

lemma acts_id (I) : w.Acts I I (w.idx I).id I.X.id := Test.id _

lemma acts_arr {X Y} (ha : (Conjectures.Bsd.SeedC03.Sheet.Arr.On a X Y)) :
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
end
end FromCatAbelActs

/- Cat.Abel.TensorArr -/
noncomputable section FromCatAbelTensorArr

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.Sheet.Abel.Book
open Ob Arr

variable {C D : Sheet} {I J K I' J' K' T S : Tile C} {a b c a' b' c' : C.Arr}
variable {j : C.Map D} [j.PP] [j.Total]
variable {f g f' g' : D.Arr}
variable [C.Tensor] [C.Rectangle]
variable (w : Book j)

section
variable [C.FlatRects] [j.Embeds] [D.Reg]

private lemma whisker (hf : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f (w.idx I) (w.idx J))) (K : Tile C) :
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

private lemma whisker_left (hf : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f (w.idx I) (w.idx J))) (K : Tile C) :
    ∃ g, ∀ T a b, w.Check I J f T a b →
      ∀ S c, Leg S K c → w.Check (K*I) (K*J) g (S*T) (c*a) (c*b) := by
  obtain ⟨g,hg⟩ := whisker w hf K
  obtain ⟨l,hl⟩ := w.has_act (.swap K I)
  obtain ⟨r,hr⟩ := w.has_act (.swap J K)
  refine ⟨(Conjectures.Bsd.SeedC03.Sheet.Arr.comp r (Conjectures.Bsd.SeedC03.Sheet.Arr.comp g l)), ?_⟩
  intro T a b t S c hc
  have L := hl.test (hc.mul t.left)
  rw [swap_nat_on hc.on t.left.on] at L
  have M := (hg _ _ _ t _ _ hc).pre (j.dom_all _) (Carries.swap S T).toLeg
  have N := (hr.test M.right).comp (M.comp L)
  rw [← swap_nat_on hc.on t.right.on, ← comp_assoc (J.X.swap K.X), swap_swap,
      id_comp (hc.on.mul t.right.on).tgt] at N
  exact N

private lemma exists_product (hf : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f (w.idx I) (w.idx J)))
    (hg : (Conjectures.Bsd.SeedC03.Sheet.Arr.On g (w.idx I') (w.idx J'))) :
    ∃ p, ∀ T a b, w.Check I J f T a b →
      ∀ S c d, w.Check I' J' g S c d → w.Check (I*I') (J*J') p (T*S) (a*c) (b*d) := by
  obtain ⟨r,hr⟩ := whisker w hf I'
  obtain ⟨s,hs⟩ := whisker_left w hg J
  exact ⟨(Conjectures.Bsd.SeedC03.Sheet.Arr.comp s r), fun _ _ _ t _ _ _ u =>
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
    (Conjectures.Bsd.SeedC03.Sheet.Arr.On f (w.idx (w.idx.symm f.src)) (w.idx (w.idx.symm f.tgt))) :=
  ⟨(w.idx.apply_symm_apply _).symm, (w.idx.apply_symm_apply _).symm⟩

lemma has_ops [C.FlatRects] [j.Embeds] [D.Reg] : Nonempty (Ops w) := by
  choose mul hm using fun f g => exists_product w (w.on_idx f) (w.on_idx g)
  choose swap hs using fun X Y =>
    w.has_act (.swap (w.idx.symm X) (w.idx.symm Y))
  refine ⟨mul, ?_, swap, ?_⟩
  · intro I J I' J' f g T S a b c d h k
    have hf : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f (w.idx I) (w.idx J)) := h.on
    have hg : (Conjectures.Bsd.SeedC03.Sheet.Arr.On g (w.idx I') (w.idx J')) := k.on
    have hp := hm f g
    simp only [hf.src, hf.tgt, hg.src, hg.tgt, Equiv.symm_apply_apply] at hp
    exact hp _ _ _ h _ _ _ k
  · intro I J
    simpa only [Equiv.symm_apply_apply] using hs (w.idx I) (w.idx J)

end Conjectures.Bsd.SeedC03.Sheet.Abel.Book

end
end
end FromCatAbelTensorArr

/- Cat.Abel.TensorLaws -/
noncomputable section FromCatAbelTensorLaws

section
noncomputable section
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
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (p.braid (w.idx I) (w.idx J)) (p.braid (w.idx J) (w.idx I))) = (w.idx (J*I)).id := by
  have h := (p.swap I J).comp (p.swap J I)
  rw [Ob.swap_swap] at h
  exact h.unique (w.acts_id _)

lemma braid_mul (I J K) :
    p.braid (w.idx (I*J)) (w.idx K) =
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (p.mul (p.braid (w.idx I) (w.idx K)) (w.idx J).id)
      (p.mul (w.idx I).id (p.braid (w.idx J) (w.idx K)))) := by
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
    p.mul ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f)) ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp g' f')) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (p.mul g g') (p.mul f f')) := by
  obtain ⟨_,_,_,_,_,_,_,h,k,cv⟩ := chain w m
  obtain ⟨_,_,_,_,_,_,_,h',k',cv'⟩ := chain w m'
  exact (p.checks (k.comp h) (k'.comp h')).unique
    ((p.checks k k').comp (p.checks h h')) (h.left.mul_cover h'.left cv cv')

lemma natural (f g : D.Arr) :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (p.braid f.tgt g.tgt) (p.mul f g)) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (p.mul g f) (p.braid f.src g.src)) := by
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
    (Conjectures.Bsd.SeedC03.Sheet.Arr.On (p.mul f g) (w.idx (w.idx.symm f.src * w.idx.symm g.src))
      (w.idx (w.idx.symm f.tgt * w.idx.symm g.tgt))) := by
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
end
end FromCatAbelTensorLaws

/- Cat.Abel.TensorExact -/
noncomputable section FromCatAbelTensorExact

section
noncomputable section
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
end
end FromCatAbelTensorExact

/- Cat.Maps.StrictBuilder -/
noncomputable section FromCatMapsStrictBuilder

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.Sheet.Map
open Ob Arr

variable {C D : Sheet} [C.Tensor] [D.Tensor] (F : C.Map D)

structure StrictData : Prop where
  dom_one : F.Dom 1
  dom_mul {X Y} : F.Dom X → F.Dom Y → F.Dom (X*Y)
  ob_one : F.ob 1 = 1
  arr_mul (f g : C.Arr) :
    F.Dom f.src → F.Dom f.tgt → F.Dom g.src → F.Dom g.tgt →
      F.arr (f*g) = F.arr f * F.arr g
  arr_swap (X Y) : F.Dom X → F.Dom Y →
    F.arr (X.swap Y) = (F.ob X).swap (F.ob Y)

theorem strictData [F.Total]
    (one : F.ob 1 = 1)
    (mul : ∀ f g, F.arr (f*g) = F.arr f * F.arr g)
    (swap : ∀ X Y, F.arr (X.swap Y) = (F.ob X).swap (F.ob Y)) : F.StrictData where
  dom_one := Total.all _
  dom_mul _ _ := Total.all _
  ob_one := one
  arr_mul f g _ _ _ _ := mul f g
  arr_swap X Y _ _ := swap X Y

namespace StrictData
variable {F} (h : F.StrictData)
include h

theorem ob_mul {X Y} (x : F.Dom X) (y : F.Dom Y) :
    F.ob (X*Y) = F.ob X * F.ob Y := by
  simpa only [src_arr, src_swap] using congrArg Arr.src (h.arr_swap X Y x y)

def split (F : C.Map D) (X Y : C.Ob) : D.Arr :=
  (Conjectures.Bsd.SeedC03.Sheet.Arr.comp ((F.ob X * F.ob Y).id) ((F.ob (X*Y)).id))

theorem split_eq {X Y} (x : F.Dom X) (y : F.Dom Y) :
    split F X Y = (F.ob X * F.ob Y).id := by
  rw [split, h.ob_mul x y, comp_id (src_id _)]

theorem split_one_left (X) (x : F.Dom X) :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (1 * (F.ob X).id) (split F 1 X)) = (F.ob X).id := by
  rw [h.split_eq h.dom_one x, h.ob_one, one_mul, one_mul, comp_id (src_id _)]

theorem split_one_right (X) (x : F.Dom X) :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp ((F.ob X).id * 1) (split F X 1)) = (F.ob X).id := by
  rw [h.split_eq x h.dom_one, h.ob_one, mul_one, mul_one, comp_id (src_id _)]

theorem assoc (X Y Z) (x : F.Dom X) (y : F.Dom Y) (z : F.Dom Z) :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (split F X Y * (F.ob Z).id) (split F (X*Y) Z)) =
      (Conjectures.Bsd.SeedC03.Sheet.Arr.comp ((F.ob X).id * split F Y Z) (split F X (Y*Z))) := by
  rw [h.split_eq x y, h.split_eq y z, h.split_eq (h.dom_mul x y) z,
    h.split_eq x (h.dom_mul y z), h.ob_mul x y, h.ob_mul y z,
    ← id_mul, ← id_mul, mul_assoc]

theorem natural (f g : C.Arr) (fx : F.Dom f.src) (fy : F.Dom f.tgt)
    (gx : F.Dom g.src) (gy : F.Dom g.tgt) :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (F.arr f * F.arr g) (split F f.src g.src)) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (split F f.tgt g.tgt) (F.arr (f*g))) := by
  rw [h.split_eq fx gx, h.split_eq fy gy, h.arr_mul _ _ fx fy gx gy,
    comp_id (by rw [src_mul, src_arr, src_arr]), id_comp (by rw [tgt_mul, tgt_arr, tgt_arr])]

theorem swap (X Y) (x : F.Dom X) (y : F.Dom Y) :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp ((F.ob X).swap (F.ob Y)) (split F X Y)) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (split F Y X) (F.arr (X.swap Y))) := by
  rw [h.split_eq x y, h.split_eq y x, h.arr_swap _ _ x y,
    comp_id (src_swap ..), id_comp (tgt_swap ..)]

theorem unit_prop : ((Conjectures.Bsd.SeedC03.Sheet.Arr.On (1:D.Arr) (F.ob 1) 1)) ∧ (1:D.Arr).Iso := by
  rw [h.ob_one]
  exact ⟨one_on, iso_one⟩

theorem split_iso (X Y) (x : F.Dom X) (y : F.Dom Y) : (split F X Y).Iso := by
  rw [h.split_eq x y]
  exact iso_id _

abbrev sym (h : F.StrictData) : F.Sym where
  dom_one := h.dom_one
  dom_mul := h.dom_mul
  unit := 1
  split := split F
  unit_on := h.unit_prop.1
  split_on _ _ := ⟨rfl, rfl⟩
  unit_iso := h.unit_prop.2
  split_iso := h.split_iso
  split_one_mul := h.split_one_left
  split_mul_one := h.split_one_right
  split_assoc := h.assoc
  natural := h.natural
  swap := h.swap

theorem strictMul : let := h.sym; F.StrictMul :=
  let := h.sym
  ⟨rfl, fun _ _ => h.split_eq⟩

end StrictData
end Conjectures.Bsd.SeedC03.Sheet.Map

end
end
end FromCatMapsStrictBuilder
