import Conjectures.ArxivProblems.FourHomogeneous.Part01
import Conjectures.ArxivProblems.FourHomogeneous.Part04
import Conjectures.ArxivProblems.FourHomogeneous.Part06
import Conjectures.ArxivProblems.FourHomogeneous.Part09
import Conjectures.ArxivProblems.FourHomogeneous.Part12
import Conjectures.ArxivProblems.FourHomogeneous.Part17
import Conjectures.ArxivProblems.FourHomogeneous.Part22
import Conjectures.ArxivProblems.FourHomogeneous.Part23
import Conjectures.ArxivProblems.FourHomogeneous.Part24
import Conjectures.ArxivProblems.FourHomogeneous.Part25

/-! Cubic graph colourings. Original proofs by the Codex team. -/

/- OSPairMarks -/
section
namespace Chroma.Frame.Routes
open Finset OS
variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes} {D : Finset V}
  {s : Table} {d : ℕ → V}

private theorem disk_arm (m : (R.core.restrict D).Models s d) (i j : ℕ)
    (hi : i < s.length) (hj : j ∈ typed s i) : ∃ l, G.Arm (d i) (d j) l := by
  apply R.core_mem_iff_arm.mp
  apply R.core.restrict_sub D (d i)
  rw [m.nb i hi]
  exact mem_image_of_mem d hj

/-- The arm lengths remain admissible after an arbitrary ordering of the
double ports. Edges are oriented as in the disk colour tables. -/
theorem Region.os_marks (hd : R.Region D) (h : LargeBad R) (bl : G.BelowLarge)
    (m : (R.core.restrict D).Models (disk (R.crossing D)) d) :
    (R.crossing D = 4 ∧ ∃ l, G.Arm (d 0) (d 1) l ∧ l.length = 2) ∨
    (R.crossing D = 6 ∧ G.ShortArms ∧ ∃ p q r,
      G.Arm (d 0) (d 3) p ∧ G.Arm (d 1) (d 3) q ∧ G.Arm (d 2) (d 3) r ∧
      (p.length = 1 ∨ q.length = 1 ∨ r.length = 1)) ∨
    (R.crossing D = 5 ∧ G.ShortArms ∧ ∃ p q r a b,
      G.Arm (d 3) (d 4) p ∧ G.Arm (d 3) (d 2) q ∧ G.Arm (d 4) (d 2) r ∧
      G.Arm (d 3) (d 0) a ∧ G.Arm (d 4) (d 1) b ∧
      TriangleOK p.length q.length r.length a.length b.length) := by
  have he := m.verts
  rw [R.core.restrict_verts hd.sub] at he
  rcases hd.shape with ⟨x,y,l,rfl,hl,hn,_⟩|⟨hs,ht|ht⟩
  · have eq := R.crossing_arm h.simple hl
    have hc := le_antisymm (h.short_arm bl hl) hn
    refine .inl ⟨eq,?_⟩
    rw [eq,show (disk 4).length = 2 by rfl,show range 2 = {0,1} by decide,
      image_insert,image_singleton] at he
    have hx : x ∈ ({d 0,d 1} : Finset V) := by rw [← he]; simp
    have hy : y ∈ ({d 0,d 1} : Finset V) := by rw [← he]; simp
    rw [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl
    · obtain rfl := hy.resolve_left hl.ne.symm
      exact ⟨l,hl,hc⟩
    · obtain rfl := hy.resolve_right hl.ne.symm
      exact ⟨_,hl.reverse,by rw [List.length_reverse,hc]⟩
  · rw [ht.cross] at m he
    rw [show (disk 6).length = 4 by rfl,show range 4 = {3,0,1,2} by decide,
      image_insert,image_insert,image_insert,image_singleton] at he
    obtain ⟨p,hp⟩ := disk_arm m 0 3 (by decide) (by decide)
    obtain ⟨q,hq⟩ := disk_arm m 1 3 (by decide) (by decide)
    obtain ⟨r,hr⟩ := disk_arm m 2 3 (by decide) (by decide)
    refine .inr (.inl ⟨ht.cross,hs,p,q,r,hp,hq,hr,?_⟩)
    exact Source.star h.simple ht he
      ((show Source.Len G (d 0) (d 3) p.length from ⟨p,hp,rfl⟩).symm)
      ((show Source.Len G (d 1) (d 3) q.length from ⟨q,hq,rfl⟩).symm)
      ((show Source.Len G (d 2) (d 3) r.length from ⟨r,hr,rfl⟩).symm)
  · rw [ht.cross] at m he
    rw [show (disk 5).length = 5 by rfl,show range 5 = {3,4,2,0,1} by decide,
      image_insert,image_insert,image_insert,image_insert,image_singleton] at he
    obtain ⟨p,hp⟩ := disk_arm m 3 4 (by decide) (by decide)
    obtain ⟨q,hq⟩ := disk_arm m 3 2 (by decide) (by decide)
    obtain ⟨r,hr⟩ := disk_arm m 4 2 (by decide) (by decide)
    obtain ⟨a,ha⟩ := disk_arm m 3 0 (by decide) (by decide)
    obtain ⟨b,hb⟩ := disk_arm m 4 1 (by decide) (by decide)
    exact .inr (.inr ⟨ht.cross,hs,p,q,r,a,b,hp,hq,hr,ha,hb,
      Source.triangle h.simple ht he ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩ ⟨r,hr,rfl⟩ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩⟩)

end Chroma.Frame.Routes
end

/- DiskMarks -/
section
namespace Chroma.Frame
open Finset PortAtlas
variable {V : Type} [DecidableEq V] {G : Frame V} {d : ℕ → V} {m : ℕ}

/-- The row index records the actual arm lengths, before choosing any colours. -/
def MarksAt (G : Frame V) (b : ℕ) (d : ℕ → V) (m : ℕ) : Prop :=
  (b = 4 ∧ ∃ p, G.Arm (d 0) (d 1) p ∧ (marks b)[m]? = some [p.length]) ∨
  (b = 6 ∧ ∃ p q r, G.Arm (d 0) (d 3) p ∧ G.Arm (d 1) (d 3) q ∧
    G.Arm (d 2) (d 3) r ∧ (marks b)[m]? = some [p.length,q.length,r.length]) ∨
  (b = 5 ∧ ∃ p q r a e,
    G.Arm (d 3) (d 4) p ∧ G.Arm (d 3) (d 2) q ∧ G.Arm (d 4) (d 2) r ∧
    G.Arm (d 3) (d 0) a ∧ G.Arm (d 4) (d 1) e ∧
    (marks b)[m]? = some [p.length,q.length,r.length,a.length,e.length])

theorem MarksAt.star (hm : G.MarksAt 6 d m) : ∃ p q r,
    G.Arm (d 0) (d 3) p ∧ G.Arm (d 1) (d 3) q ∧ G.Arm (d 2) (d 3) r ∧
    (marks 6)[m]? = some [p.length,q.length,r.length] := by
  rcases hm with ⟨h,_⟩|⟨_,h⟩|⟨h,_⟩
  · contradiction
  · exact h
  · contradiction

namespace Routes
variable {R : G.Routes} {D : Finset V} {label : V → ℕ} {y : ℕ → V}

theorem Region.marks_at (hd : R.Region D) (h : LargeBad R) (bl : G.BelowLarge)
    (hs : R.SortedDisk D label d y) :
    ∃ m < (marks (R.crossing D)).length, G.MarksAt (R.crossing D) d m := by
  rcases hd.os_marks h bl hs.model with ⟨e,p,hp,hl⟩|⟨e,hu,p,q,r,hp,hq,hr,hl⟩|
      ⟨e,_,p,q,r,a,f,hp,hq,hr,ha,hf,hl⟩
  · rw [e]
    exact ⟨0,by decide,.inl ⟨rfl,p,hp,by rw [hl]; rfl⟩⟩
  · have cover : ∀ x y z : Fin 2, x.val = 1 ∨ y.val = 1 ∨ z.val = 1 →
        [x.val,y.val,z.val] ∈ marks 6 := by decide +kernel
    obtain ⟨m,hm⟩ := List.mem_iff_getElem?.mp (cover ⟨_,Nat.lt_succ_of_le (hu hp)⟩
      ⟨_,Nat.lt_succ_of_le (hu hq)⟩ ⟨_,Nat.lt_succ_of_le (hu hr)⟩ hl)
    rw [e]
    exact ⟨m,(List.getElem?_eq_some_iff.mp hm).choose,
      .inr (.inl ⟨rfl,p,q,r,hp,hq,hr,hm⟩)⟩
  have cover : ∀ x y z u v : Fin 2, TriangleOK x y z u v →
      [x.val,y.val,z.val,u.val,v.val] ∈ marks 5 := by decide +kernel
  obtain ⟨hx,hy,hz,hu,hv,_⟩ := id hl
  obtain ⟨m,hm⟩ := List.mem_iff_getElem?.mp (cover ⟨_,Nat.lt_succ_of_le hx⟩
    ⟨_,Nat.lt_succ_of_le hy⟩ ⟨_,Nat.lt_succ_of_le hz⟩ ⟨_,Nat.lt_succ_of_le hu⟩
    ⟨_,Nat.lt_succ_of_le hv⟩ hl)
  rw [e]
  exact ⟨m,(List.getElem?_eq_some_iff.mp hm).choose,
    .inr (.inr ⟨rfl,p,q,r,a,f,hp,hq,hr,ha,hf,hm⟩)⟩

end Routes
end Chroma.Frame
end

/- DiskPaint -/
section
namespace Chroma.Frame.Routes
open Finset PortAtlas OS
variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}
  {D : Finset V} {label : V → ℕ} {d y : ℕ → V}

namespace DiskPaint

def exits (b i : ℕ) := (range b).filter fun j => j / 2 = i

def Fits (G : Frame V) (b : ℕ) (d : ℕ → V) (f : ℕ → Hue) (r : ℕ → ℕ → Hue) : Prop :=
  ∀ i < (disk b).length, ∀ j ∈ typed (disk b) i,
    ∃ l, G.Arm (d i) (d j) l ∧ ArmFit l.length (f i) (r i j) (f j) (r j i)

def Two (b : ℕ) (r : ℕ → ℕ → Hue) (z : ℕ → Hue) : Prop :=
  ∀ i < (disk b).length,
    (((typed (disk b) i).image (r i)) ∪ (exits b i).image z).card = 2

end DiskPaint

open DiskPaint

/-- Realize an assignment of joint colours and directed arm sightings. The
outside colours are read once per edge, even for repeated exterior vertices. -/
theorem SortedDisk.paint (hs : R.SortedDisk D label d y)
    (hd : R.Region D) (h : LargeBad R) {q : V → Hue} {f : ℕ → Hue} {r : ℕ → ℕ → Hue}
    (hf : Fits G (R.crossing D) d f r)
    (he : ∀ i < R.crossing D, q (y i) ≠ f (i/2))
    (ht : Two (R.crossing D) r (q ∘ y)) :
    ∃ c, G.OnPiece (R.zone D) c q ∧ ∀ i < R.crossing D, c (d (i/2)) = f (i/2) := by
  classical
  let b := R.crossing D
  let s := disk b
  have wf : WellFormed s := (disk_rows hd.os_width).1
  have bounds : ∀ i < b, i/2 < s.length := by
    change ∀ i < R.crossing D, i/2 < (disk (R.crossing D)).length
    rcases hd.os_width with e|e|e <;> rw [e] <;> decide
  have hv : D = (range s.length).image d :=
    (R.core.restrict_verts hd.sub).symm.trans hs.model.verts
  have index (x : V) (hx : x ∈ D) : ∃ i < s.length, d i = x := by
    rw [hv] at hx
    obtain ⟨i,hi,hi'⟩ := mem_image.mp hx
    exact ⟨i,mem_range.mp hi,hi'⟩
  have mem (i : ℕ) (hi : i < s.length) : d i ∈ D := by
    rw [hv]
    exact mem_image_of_mem d (mem_range.mpr hi)
  let u := Function.invFunOn d (↑(range s.length) : Set ℕ)
  have inv (i : ℕ) (hi : i < s.length) : u (d i) = i :=
    hs.model.inj.leftInvOn_invFunOn (mem_range.mpr hi)
  let F (x : V) := if x ∈ D then f (u x) else q x
  let A (x z : V) := r (u x) (u z)
  have atD (i : ℕ) (hi : i < s.length) : F (d i) = f i :=
    (ite_eq_left (mem i hi)).trans (congrArg f (inv i hi))
  have adj (i : ℕ) (hi : i < s.length) (z : V)
      (hz : z ∈ (R.core.restrict D).nb (d i)) : ∃ j ∈ typed s i, d j = z := by
    rw [hs.model.nb _ hi] at hz
    exact mem_image.mp hz
  have fit : ∀ ⦃x z : V⦄ ⦃l : List V⦄, G.Arm x z l → x ∈ D → z ∈ D →
      ArmFit l.length (F x) (A x z) (F z) (A z x) := by
    intro x z l a hx hz
    obtain ⟨i,hi,rfl⟩ := index x hx
    obtain ⟨j,hj,rfl⟩ := adj i hi z
      (R.core.restrict_mem.mpr ⟨hx,R.core_mem_iff_arm.mpr ⟨l,a⟩,hz⟩)
    obtain ⟨m,p,hm⟩ := hf i hi j hj
    have hj' := mem_range.mp (wf i hi hj)
    unfold A
    rw [R.arm_unique h.simple a p,atD _ hi,atD _ hj',inv i hi,inv _ hj']
    exact hm
  obtain ⟨g,hg,hp⟩ := R.realize_inside fit
  have joint (i : ℕ) (hi : i < s.length) : g (d i) = f i :=
    (hg _ (.inr (hd.sub (mem i hi)))).trans (atD i hi)
  have away (z : V) (hz : z ∉ R.zone D) : g z = q z :=
    (hg _ (.inl hz)).trans (ite_eq_right (fun he => hz (R.zone_in he)))
  have sight (i : ℕ) (hi : i < s.length) (j : ℕ) (hj : j ∈ typed s i)
      {l : List V} (a : G.Arm (d i) (d j) l) : g (l.headD (d j)) = r i j := by
    have hj' := mem_range.mp (wf i hi hj)
    exact (hp a (mem i hi) (mem j hj')).1.trans (by unfold A; rw [inv i hi,inv j hj'])
  refine ⟨g,?_,fun i hi => joint _ (bounds i hi)⟩
  have same : (fun x => if x ∈ R.zone D then g x else q x) = g := by
    ext x
    split
    · rfl
    · exact congrArg Fin.val (away x (by assumption)).symm
  rw [OnPiece,same]
  intro x hx
  rcases R.zone_mem.mp hx with hx|⟨z,hz,a,ha,hw,hm⟩
  · obtain ⟨i,hi,rfl⟩ := index x hx
    have seen : (G.nb (d i)).image g =
        (typed s i).image (r i) ∪ (exits b i).image (q ∘ y) := by
      ext c
      rw [mem_union,mem_image,mem_image,mem_image]
      constructor
      · rintro ⟨a,ha,rfl⟩
        by_cases hz : R.dst (d i) a ∈ D
        · obtain ⟨j,hj,e⟩ := adj i hi _ (R.core.restrict_mem.mpr
            ⟨hx,R.core_mem.mpr ⟨hd.sub hx,a,ha,rfl⟩,hz⟩)
          have p := R.arm (hd.sub hx) ha
          have t := R.head (hd.sub hx) ha
          rw [← e] at p t
          exact .inl ⟨j,hj,(sight i hi j hj p).symm.trans (congrArg g t)⟩
        have hn : a ∉ R.zone D := mt (R.zone_touch hd.sub hx ha).mp hz
        obtain ⟨j,hj,ej,rfl⟩ := hs.cover _ (R.zone_in hx) a (mem_sdiff.mpr ⟨ha,hn⟩)
        exact .inr ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,
          hs.model.inj (mem_range.mpr (bounds j hj)) (mem_range.mpr hi) ej⟩,(away _ hn).symm⟩
      rintro (⟨j,hj,rfl⟩|⟨j,hj,rfl⟩)
      · obtain ⟨l,p,_⟩ := hf i hi j hj
        exact ⟨_,p.head_mem,sight i hi j hj p⟩
      obtain ⟨hbound,rfl⟩ := mem_filter.mp hj
      obtain ⟨ha,hn⟩ := mem_sdiff.mp (hs.edge j (mem_range.mp hbound)).2
      exact ⟨y j,ha,away _ hn⟩
    constructor
    · intro a ha e
      have hn : g (d i) ∈ (G.nb (d i)).image g := mem_image.mpr ⟨a,ha,e.symm⟩
      rw [seen,joint i hi,mem_union,mem_image,mem_image] at hn
      rcases hn with ⟨j,hj,ej⟩|⟨j,hj,ej⟩
      · obtain ⟨_,_,hfit⟩ := hf i hi j hj
        exact hfit.1 ej.symm
      obtain ⟨hbound,rfl⟩ := mem_filter.mp hj
      exact he j (mem_range.mp hbound) ej
    rw [Local,ite_eq_left (mem_joints.mp (hd.sub hx)),seen]
    exact ht i hi
  have a' := R.arm (hd.sub hz) ha
  rw [Local,a'.degree hm,ite_eq_right (by decide : 2 ≠ 3)]
  exact (hp a' hz hw).2 x hm

end Chroma.Frame.Routes
end

/- DiskShapes -/
section
namespace Chroma.Frame.Routes.DiskPaint
open Finset OS
variable {V : Type} [DecidableEq V] {G : Frame V} {d : ℕ → V}
  {f z : ℕ → Hue} {r : ℕ → ℕ → Hue} {i j : ℕ}

def Along (G : Frame V) (d : ℕ → V) (f : ℕ → Hue) (r : ℕ → ℕ → Hue) (i j : ℕ) : Prop :=
  ∃ l, G.Arm (d i) (d j) l ∧ ArmFit l.length (f i) (r i j) (f j) (r j i)

theorem Along.back (h : Along G d f r i j) : Along G d f r j i := by
  obtain ⟨l,p,hp⟩ := h
  exact ⟨_,p.reverse,by rw [List.length_reverse]; exact hp.symm⟩

theorem fits4 (a : Along G d f r 0 1) : Fits G 4 d f r := by
  intro i hi j hj
  change i < 2 at hi
  interval_cases i <;> simp [typed,disk] at hj <;> subst j
  · exact a
  · exact a.back

theorem fits6 (a : Along G d f r 0 3) (b : Along G d f r 1 3)
    (c : Along G d f r 2 3) : Fits G 6 d f r := by
  intro i hi j hj
  change i < 4 at hi
  interval_cases i <;> simp [typed,disk] at hj
  · subst j; exact a
  · subst j; exact b
  · subst j; exact c
  rcases hj with rfl|rfl|rfl
  · exact a.back
  · exact b.back
  · exact c.back

theorem fits5 (a : Along G d f r 3 4) (b : Along G d f r 3 2)
    (c : Along G d f r 4 2) (e : Along G d f r 3 0) (u : Along G d f r 4 1) :
    Fits G 5 d f r := by
  intro i hi j hj
  change i < 5 at hi
  interval_cases i <;> simp [typed,disk] at hj
  · subst j; exact e.back
  · subst j; exact u.back
  · rcases hj with rfl|rfl
    · exact b.back
    · exact c.back
  · rcases hj with rfl|rfl|rfl
    · exact e
    · exact b
    · exact a
  rcases hj with rfl|rfl|rfl
  · exact u
  · exact c
  · exact a.back

def Pair (z : ℕ → Hue) (i : ℕ) (a : Hue) : Prop :=
  ({a,z (2*i),z (2*i+1)} : Finset Hue).card = 2

theorem two4 (a : Pair z 0 (r 0 1)) (b : Pair z 1 (r 1 0)) : Two 4 r z := by
  intro i hi
  change i < 2 at hi
  interval_cases i
  · simp only [show typed (disk 4) 0 = {1} by decide,show exits 4 0 = {0,1} by decide,
      image_singleton,image_insert,singleton_union]
    exact a
  · simp only [show typed (disk 4) 1 = {0} by decide,show exits 4 1 = {2,3} by decide,
      image_singleton,image_insert,singleton_union]
    exact b

theorem two6 (a : Pair z 0 (r 0 3)) (b : Pair z 1 (r 1 3)) (c : Pair z 2 (r 2 3))
    (e : ({r 3 0,r 3 1,r 3 2} : Finset Hue).card = 2) : Two 6 r z := by
  intro i hi
  change i < 4 at hi
  interval_cases i
  · simp only [show typed (disk 6) 0 = {3} by decide,show exits 6 0 = {0,1} by decide,
      image_singleton,image_insert,singleton_union]
    exact a
  · simp only [show typed (disk 6) 1 = {3} by decide,show exits 6 1 = {2,3} by decide,
      image_singleton,image_insert,singleton_union]
    exact b
  · simp only [show typed (disk 6) 2 = {3} by decide,show exits 6 2 = {4,5} by decide,
      image_singleton,image_insert,singleton_union]
    exact c
  · simp only [show typed (disk 6) 3 = {0,1,2} by decide,show exits 6 3 = ∅ by decide,
      image_empty,union_empty,image_singleton,image_insert]
    exact e

theorem two5 (a : Pair z 0 (r 0 3)) (b : Pair z 1 (r 1 4))
    (c : ({r 2 3,r 2 4,z 4} : Finset Hue).card = 2)
    (e : ({r 3 0,r 3 2,r 3 4} : Finset Hue).card = 2)
    (u : ({r 4 1,r 4 2,r 4 3} : Finset Hue).card = 2) : Two 5 r z := by
  intro i hi
  change i < 5 at hi
  interval_cases i
  · simp only [show typed (disk 5) 0 = {3} by decide,show exits 5 0 = {0,1} by decide,
      image_singleton,image_insert,singleton_union]
    exact a
  · simp only [show typed (disk 5) 1 = {4} by decide,show exits 5 1 = {2,3} by decide,
      image_singleton,image_insert,singleton_union]
    exact b
  · simp only [show typed (disk 5) 2 = {3,4} by decide,show exits 5 2 = {4} by decide,
      image_singleton,image_insert,insert_union,singleton_union]
    exact c
  · simp only [show typed (disk 5) 3 = {0,2,4} by decide,show exits 5 3 = ∅ by decide,
      image_empty,union_empty,image_singleton,image_insert]
    exact e
  · simp only [show typed (disk 5) 4 = {1,2,3} by decide,show exits 5 4 = ∅ by decide,
      image_empty,union_empty,image_singleton,image_insert]
    exact u

end Chroma.Frame.Routes.DiskPaint
end

/- DiskWitness -/
section
namespace Chroma.Frame.Routes.DiskPaint
open Finset PortAtlas

/-- The first two digits encode the colours at joints 3 and 4.
The remaining digits encode the two directed sightings of each arm. -/
def face (k n i : ℕ) : Hue := if i < 3 then outColor k i else pickHue n (i-3)

def sight (n i j : ℕ) : Hue :=
  pickHue n (if i < 2 then 2+i else 1 + 5*(i-2) + j)

def lone (x a b t : ℕ) : Bool :=
  everyIndex (fun w => w == x || w % 3 == t % 3 || mixB a b w) 4

def check (b k : ℕ) (t : Interface) (u : List ℕ) (n : ℕ) : Bool :=
  let v := face k n
  let r := sight n
  let arm (e i j : ℕ) :=
    fastFit (u[e]?.getD 0) (v i).val (r i j).val (v j).val (r j i).val
  let tone (i j : ℕ) := (r i j).val == t.val i
  match b with
  | 4 => arm 0 0 1 && tone 0 1 && tone 1 0
  | 6 => arm 0 0 3 && arm 1 1 3 && arm 2 2 3 &&
      mixB (r 3 0).val (r 3 1).val (r 3 2).val &&
      tone 0 3 && tone 1 3 && tone 2 3
  | 5 => arm 0 3 4 && arm 1 3 2 && arm 2 4 2 && arm 3 3 0 && arm 4 4 1 &&
      mixB (r 3 0).val (r 3 2).val (r 3 4).val &&
      mixB (r 4 1).val (r 4 2).val (r 4 3).val &&
      tone 0 3 && tone 1 4 && lone (v 2).val (r 2 3).val (r 2 4).val (t.val 2)
  | _ => false

variable {V : Type} [DecidableEq V] {G : Frame V} {d : ℕ → V}
  {b k i j m n : ℕ} {t : Interface} {z : ℕ → Hue}

private theorem two_residues : ∀ x a b c : Hue, x = 0 ∨ x = topHue →
    a ≠ x → b ≠ x → c ≠ x → (b.val + c.val + a.val) % 3 ≠ 0 →
    mixB a.val b.val c.val = true := by decide +kernel

private theorem pair_ok (h : Ready b k t z) (hi : i < b/2) (hl : i < 3)
    (a : Along G d (face k n) (sight n) i j) (e : (sight n i j).val = t.val i) :
    Pair z i (sight n i j) := by
  obtain ⟨_,_,ha⟩ := a
  have he : face k n i = outColor k i := ite_eq_left hl
  have hz : outColor k i = 0 ∨ outColor k i = topHue := by unfold outColor; split <;> simp
  apply (mixB_iff _ _ _).mp
  apply two_residues _ _ _ _ hz
  · rw [← he]
    exact ha.1.symm
  · simpa only [show 2*i/2 = i by omega] using h.1 (2*i) (by omega)
  · simpa only [show (2*i+1)/2 = i by omega] using h.1 (2*i+1) (by omega)
  · rw [e]
    exact h.2.1 i hi

private theorem lone_ok (h : Ready 5 k t z) {a c : Hue}
    (hl : lone (outColor k 2).val a.val c.val (t.val 2) = true) :
    ({a,c,z 4} : Finset Hue).card = 2 := by
  have hr := (everyIndex_iff _ _).mp hl _ (z 4).isLt
  simp only [Bool.or_eq_true,beq_iff_eq] at hr
  apply (mixB_iff _ _ _).mp
  exact hr.resolve_left (fun e => e.elim (fun he => h.1 4 (by decide) (Fin.ext he)) (h.2.2 rfl))

theorem check_sound (hm : G.MarksAt b d m) (hr : Ready b k t z)
    (ok : ∀ u, (marks b)[m]? = some u → ∃ n, check b k t u n = true) :
    ∃ n, Fits G b d (face k n) (sight n) ∧ Two b (sight n) z := by
  rcases hm with ⟨rfl,p,hp,eq⟩|⟨rfl,p,q,s,hp,hq,hs,eq⟩|
      ⟨rfl,p,q,s,a,e,hp,hq,hs,ha,he,eq⟩
  · obtain ⟨n,hn⟩ := ok _ eq
    simp only [check,Bool.and_eq_true,beq_iff_eq,and_assoc] at hn
    obtain ⟨u,h₀,h₁⟩ := hn
    have A : Along G d (face k n) (sight n) 0 1 := ⟨_,hp,(fastFit_iff _ _ _ _ _).mp u⟩
    exact ⟨n,fits4 A,two4 (pair_ok hr (by decide) (by decide) A h₀)
      (pair_ok hr (by decide) (by decide) A.back h₁)⟩
  · obtain ⟨n,hn⟩ := ok _ eq
    simp only [check,Bool.and_eq_true,beq_iff_eq,and_assoc] at hn
    obtain ⟨u,v,w,h₃,h₀,h₁,h₂⟩ := hn
    have A : Along G d (face k n) (sight n) 0 3 := ⟨_,hp,(fastFit_iff _ _ _ _ _).mp u⟩
    have B : Along G d (face k n) (sight n) 1 3 := ⟨_,hq,(fastFit_iff _ _ _ _ _).mp v⟩
    have C : Along G d (face k n) (sight n) 2 3 := ⟨_,hs,(fastFit_iff _ _ _ _ _).mp w⟩
    exact ⟨n,fits6 A B C,two6 (pair_ok hr (by decide) (by decide) A h₀)
      (pair_ok hr (by decide) (by decide) B h₁) (pair_ok hr (by decide) (by decide) C h₂)
      ((mixB_iff _ _ _).mp h₃)⟩
  obtain ⟨n,hn⟩ := ok _ eq
  simp only [check,Bool.and_eq_true,beq_iff_eq,and_assoc] at hn
  obtain ⟨u,v,w,l,r,h₃,h₄,h₀,h₁,h₂⟩ := hn
  have A : Along G d (face k n) (sight n) 3 0 := ⟨_,ha,(fastFit_iff _ _ _ _ _).mp l⟩
  have B : Along G d (face k n) (sight n) 4 1 := ⟨_,he,(fastFit_iff _ _ _ _ _).mp r⟩
  exact ⟨n,fits5 ⟨_,hp,(fastFit_iff _ _ _ _ _).mp u⟩ ⟨_,hq,(fastFit_iff _ _ _ _ _).mp v⟩
    ⟨_,hs,(fastFit_iff _ _ _ _ _).mp w⟩ A B,
    two5 (pair_ok hr (by decide) (by decide) A.back h₀)
      (pair_ok hr (by decide) (by decide) B.back h₁) (lone_ok hr h₂)
      ((mixB_iff _ _ _).mp h₃) ((mixB_iff _ _ _).mp h₄)⟩

end Chroma.Frame.Routes.DiskPaint
end

/- DiskScan -/
section
namespace Chroma.Frame.Routes.DiskPaint
open PortAtlas

/-- Each set bit consumes a 30-bit witness. The order within one interface
is the order in the marking list. -/
def series (b k : ℕ) (t : Interface) : List (List ℕ) → ℕ → ℕ → Bool
  | [],_,_ => true
  | u :: l,m,n => ((!m.testBit 0) || check b k t u n) &&
      series b k t l (m >>> 1) (bif m.testBit 0 then n >>> 30 else n)

def scan (b k : ℕ) : List Interface → List ℕ → Bool
  | [],_ => true
  | _ :: _,[] => false
  | t :: ts,n :: ns => series b k t (marks b) t.marks n && scan b k ts ns

def Good (b k : ℕ) : Prop :=
  ∀ t ∈ diskRows b k, ∀ j, t.marks.testBit j = true →
    ∀ u, (marks b)[j]? = some u → ∃ n, check b k t u n = true

private theorem series_sound {b k m n j : ℕ} {t : Interface} {l : List (List ℕ)}
    (h : series b k t l m n = true) (he : m.testBit j = true) (u : List ℕ)
    (hu : l[j]? = some u) : ∃ w, check b k t u w = true := by
  induction l generalizing m n j with
  | nil => simp at hu
  | cons v l ih =>
    rw [series,Bool.and_eq_true] at h
    cases j with
    | zero =>
      obtain rfl : v = u := Option.some.inj hu
      exact ⟨n,by simpa only [he,Bool.not_true,Bool.false_or] using h.1⟩
    | succ j =>
      apply ih (j := j) h.2 _ hu
      rwa [Nat.testBit_shiftRight,add_comm]

theorem of_scan (b k : ℕ) (ns : List ℕ) (h : scan b k (diskRows b k) ns = true) :
    Good b k := by
  unfold Good
  generalize diskRows b k = ts at h ⊢
  induction ts generalizing ns with
  | nil => simp
  | cons t ts ih =>
    cases ns with
    | nil => contradiction
    | cons n ns =>
      rw [scan,Bool.and_eq_true] at h
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact fun _ he => series_sound h.1 he
      · exact ih _ h.2 _ ha

end Chroma.Frame.Routes.DiskPaint
end

/- DiskRowsCert -/
section
namespace Chroma.Frame.Routes.DiskPaint

/- One row per interface. Its digits are the sightings of the expanded disk,
in ascending order of the indices set in the marking mask. -/
theorem good40 : Good 4 0 :=
  of_scan 4 0 [
    16,
    32] (by decide +kernel)

theorem good41 : Good 4 1 :=
  of_scan 4 1 [
    64,
    128] (by decide +kernel)

theorem good60 : Good 6 0 :=
  of_scan 6 0 [
    249872,
    127835406795025,
    131601,
    233182364483665,
    152144,
    32913,
    102800,
    181024281756305,
    253984,
    65826,
    202894255260194,
    16482,
    97134980448610,
    156256,
    255258496385186,
    106912] (by decide +kernel)

theorem good61 : Good 6 1 :=
  of_scan 6 1 [
    225344,
    211450903753024,
    131649,
    241792,
    65922,
    211795574960768,
    233182364446801,
    152144,
    4242,
    110380659577234,
    168592,
    8289,
    90464,
    167778602590817,
    255258496348322,
    106912] (by decide +kernel)

theorem good62 : Good 6 2 :=
  of_scan 6 2 [
    127232,
    193024,
    53121229353280,
    16962,
    33153,
    53465900561024,
    127835406610705,
    4626,
    163363376091730,
    102800,
    168592,
    8481,
    202894255075874,
    90464,
    156256,
    114795885928865] (by decide +kernel)

theorem good50 : Good 5 0 :=
  of_scan 5 0 [
    593169661891155551936768820006774982818054711232989449763821076,
    1107733694007670747257836418293635019580756124308079772658115629107315985,
    1032835191857290473500252169390471197257355894051707416,
    1135455777089116269756506143372262937620893219136498797225895319503571281,
    1025026150235266878469310098403878288005996886525455771396630288806314577,
    743165531397694967391219212899508530696864263587128557022190160353757432247419217,
    567458849390331606746236649934238783248788194464766442348939665,
    1130256336096671699423278216168875882805212702530102727809209905344231447350936977,
    829796720782005569206556872428609111477716013924785135068056995283145668835694299031145113,
    593175963128199159461652903783255616805241015297509253086062116,
    552344263431458159255026789075405175172910483728573732,
    553866899236562485821578227824181748324683629943260676028500248526785058,
    644498821976955995998487148987151260423845081780804060365129314,
    1181782492479549358543325473944877183714628061909786030585685212489102864100265898259055974,
    743172795509769479735506228121910865350700798438592196727766775286806527644732002,
    719632431321917048919495979547876017193695926264349453305189894084298402,
    654126531009323460403972875478346286022391776065396956916973785968041490385142434,
    719740692049217082658640906827714347238464537893641576548229147787329954] (by decide +kernel)

theorem good51 : Good 5 1 :=
  of_scan 5 1 [
    825966261091555423817023199377581581415613392167034969326291265,
    1107733772837738861731037136342848965394613234321668121341936931326605380,
    191752767969310779917475325717992092932457318410553922,
    412983289483132576918866015597404277151931310322252551700023681,
    95876531738250997361975211907598450463890482690983297,
    553867056973809378717478881032148286301243545185886667992848401577489544,
    1135455776909259650689046965248672417381572741943221754691756810978933073,
    1025026150363642239972853876710370456666064988863248917266276053362612308,
    743165531314894230286652461559213821926274717539696400453083219452808409097908561,
    567458848957826511388299067692149622834468088832162867777321361,
    1213603499967175671246557481341518251906015549341814552988424151399970054312588289755002265,
    772808418240325402396065853930043353283962690059307920528282287728181191890907545,
    644498822337642901098445864255984768056642953242152075008357986,
    1100620713614279137089673510069425728376796405575404056655574350062787939726996070,
    797975713205472642985798022725154715271019539761884441476070059133970047133455610841086566,
    719632431039314474734076840142882955247015894196863164367275739047999138,
    654126530926522723712389201127991614906686194961436896748503505324371182182675106,
    719740692074847666000800109389099095077943783490661614768108831814919336] (by decide +kernel)

theorem good52 : Good 5 2 :=
  of_scan 5 2 [
    415542003437143301,
    777027616397855242,
    51459396,
    795641497706728025728629320,
    420559168,
    426842163215359974738834820,
    52574856,
    437336448,
    385889553,
    834317623843188147599972882,
    387061264,
    622925136,
    520698358128400900187823877914630738,
    917213871996370820513350740743651455808846161,
    737526671991398666594170257,
    504281022427034028821584536,
    492192093178354910941204938846355714981509521,
    446180143246226625977656609,
    721435170,
    387065376,
    718188525921825196921136484,
    484942876303430558712609378,
    559013618030496444285948928524618807323407970,
    458313251281268278651763360813557153,
    437398176,
    581314448319170164059607240696650581852305058] (by decide +kernel)

end Chroma.Frame.Routes.DiskPaint
end

/- DiskUniform -/
section
namespace Chroma.Frame.Routes
open Finset OS DiskPaint
variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}
  {D : Finset V} {label : V → ℕ} {d y : ℕ → V}

/-- Use the same disk for all extensions of an edge-colour list.
No injectivity of the exterior numbering is assumed. -/
theorem SortedDisk.paint_for (hs : R.SortedDisk D label d y)
    (hd : R.Region D) (h : LargeBad R) {z f : ℕ → Hue} {r : ℕ → ℕ → Hue}
    (hf : Fits G (R.crossing D) d f r)
    (he : ∀ i < R.crossing D, z i ≠ f (i/2))
    (ht : Two (R.crossing D) r z) :
    ∃ c, (∀ q : V → Hue, (∀ i < R.crossing D, q (y i) = z i) →
      G.OnPiece (R.zone D) c q) ∧ ∀ i < R.crossing D, c (d (i/2)) = f (i/2) := by
  classical
  by_cases hz : ∃ p : V → Hue, ∀ i < R.crossing D, p (y i) = z i
  · obtain ⟨p,hp⟩ := hz
    have ht' : Two (R.crossing D) r (p ∘ y) := by
      intro i hi
      have eq : (exits (R.crossing D) i).image (p ∘ y) =
          (exits (R.crossing D) i).image z :=
        image_congr fun j hj => hp j (mem_range.mp (mem_filter.mp hj).1)
      rw [eq]
      exact ht i hi
    obtain ⟨c,hc,hf'⟩ := hs.paint hd h (q := p) hf
      (fun i hi => by rw [hp i hi]; exact he i hi) ht'
    refine ⟨c,?_,hf'⟩
    intro q hq x hx
    let A (t : V → Hue) (v : V) := if v ∈ R.zone D then c v else t v
    have eq : A q x = A p x := by simp [A,hx]
    have near (v : V) (hv : v ∈ G.nb x) : A q v = A p v := by
      by_cases hm : v ∈ R.zone D
      · simp [A,hm]
      obtain ⟨i,hi,_,rfl⟩ := hs.cover x hx v (mem_sdiff.mpr ⟨hv,hm⟩)
      simp only [A,ite_eq_right hm,hq i hi,hp i hi]
    change (∀ v ∈ G.nb x, A q x ≠ A q v) ∧ G.Local (A q) x
    constructor
    · intro v hv
      rw [eq,near v hv]
      exact (hc x hx).1 v hv
    rw [Local,eq,image_congr near]
    exact (hc x hx).2
  let u := Function.invFunOn d (↑(range (disk (R.crossing D)).length) : Set ℕ)
  refine ⟨f ∘ u,fun q hq => (hz ⟨q,hq⟩).elim,?_⟩
  have bounds : ∀ i < R.crossing D, i/2 < (disk (R.crossing D)).length := by
    rcases hd.os_width with e|e|e <;> rw [e] <;> decide
  exact fun i hi => congrArg f (hs.model.inj.leftInvOn_invFunOn (mem_range.mpr (bounds i hi)))

end Chroma.Frame.Routes
end

/- BareWords -/
section
namespace Chroma.PortAtlas.Bare
open Finset

/-- Base-four digits in order: six vertices of the theta, three leaves
and the centre of the star, and one mark on a spoke. -/
def words : ℕ → List ℕ
  | 0 => [1298916,1300627,1825159,1299160,2552107,1252290,767118,1823015,1251265,1686316]
  | 1 => [1299052,1299633,1824301,1300594,2602126,1105464,717099,1823885,734764,1736323]
  | 2 => [2609772,2610317,2610733,2611278,2339939,473298,1276295,464573,318772,2555176]
  | _ => [1299052,1299633,1824301,1300594,2553933,2308243,1808611,1823885,766247,1127400]

def face (n i : ℕ) := pickHue n (6+i)
def span (m i : ℕ) := ((marks 6)[m]?.getD [])[i]?.getD 0
def sight (m n i j : ℕ) :=
  if span m (if i = 3 then j else i) = 0 then face n j else pickHue n 10
def tip (l : Plan) (n i : ℕ) := pickHue n (l.atSlot (2*i)+2)
def rear (l : Plan) (n : ℕ) := pickHue n (l.atRoot 0+2)
def outer (l : Plan) (n i : ℕ) :=
  if i = l.atSlot 0 + 2 then face n 0 else
  if i = l.atSlot 2 + 2 then face n 1 else
  if i = l.atSlot 4 + 2 then face n 2 else topHue

/-- All tests independent of the colours on the exterior branch. -/
def Good (l : Plan) (m n : ℕ) : Prop :=
  rear l n ≠ topHue ∧ outer l n (l.atRoot 0 + 2) = topHue ∧
  (∀ i < 6, l.atSlot i < l.r →
    outer l n (l.atSlot i + 2) = face n (i/2) ∧ pickHue n (l.atSlot i + 2) ≠ face n (i/2)) ∧
  (∀ i < 6, i ∉ [2,3,4,5] → outer l n i = topHue) ∧
  (∀ i < 6, pickHue n i ∉ (typed specT2x2 i).image (pickHue n) ∧
    if (typed specT2x2 i).card = 3
    then ((typed specT2x2 i).image (pickHue n)).card = 2
    else pickHue n i ≠ outer l n i ∧
      (insert (outer l n i) ((typed specT2x2 i).image (pickHue n))).card = 2) ∧
  (∀ i < 3, ArmFit (span m i) (face n i) (sight m n i 3) (face n 3) (sight m n 3 i)) ∧
  ({sight m n 3 0,sight m n 3 1,sight m n 3 2} : Finset Hue).card = 2

instance (l : Plan) (m n : ℕ) : Decidable (Good l m n) := by
  unfold Good
  infer_instance

def Place (l : Plan) (m n i : ℕ) (z x : Hue) : Prop :=
  (face n i = topHue ∨ face n i = x) ∧ z ≠ face n i ∧
  mixB (sight m n i 3).val (tip l n i).val z.val = true

def Apart (n i j : ℕ) (a b : Hue) : Prop :=
  face n i = topHue ∨ face n j = topHue ∨ a ≠ b

/-- Distinct old colours guarantee different branch vertices whenever
two leaves both change. -/
def Accept (l : Plan) (m n : ℕ) (f a b c x y z : Hue) : Prop :=
  rear l n ≠ f ∧ Place l m n 0 a x ∧ Place l m n 1 b y ∧ Place l m n 2 c z ∧
  Apart n 0 1 a b ∧ Apart n 0 2 a c ∧ Apart n 1 2 b c

instance (l : Plan) (m n : ℕ) (f a b c x y z : Hue) :
    Decidable (Accept l m n f a b c x y z) := by
  unfold Accept Place Apart
  infer_instance

/-- After sending the first old and alternative colours to zero and one
there are three bans and two ordered pairs of distinct finite colours. -/
def Cover (l : Plan) (m : ℕ) : Prop :=
  ∀ f : Hue, f ≠ topHue → ∀ b y : Hue, b ≠ topHue → y ≠ topHue → b ≠ y →
    ∀ c z : Hue, c ≠ topHue → z ≠ topHue → c ≠ z →
      ∃ n ∈ words (l.atRoot 0), Accept l m n f 0 b c 1 y z

instance (l : Plan) (m : ℕ) : Decidable (Cover l m) := by
  unfold Cover
  infer_instance

theorem checked : ∀ lm ∈ barePlans, ∀ n ∈ words (lm.1.atRoot 0), Good lm.1 lm.2 n :=
  by decide +kernel

theorem covered : ∀ lm ∈ barePlans, Cover lm.1 lm.2 := by decide +kernel

end Chroma.PortAtlas.Bare
end

/- DiskFill -/
section
namespace Chroma.Frame.Routes
open Finset PortAtlas DiskPaint

private theorem disk_rows_good {b : ℕ} (hb : b = 4 ∨ b = 5 ∨ b = 6) (k : ℕ) : Good b k := by
  rcases hb with rfl|rfl|rfl
  · match k with
    | 0 => exact good40
    | 1 => exact good41
    | _+2 => intro t h; exact (List.not_mem_nil h).elim
  · match k with
    | 0 => exact good50
    | 1 => exact good51
    | 2 => exact good52
    | _+3 => intro t h; exact (List.not_mem_nil h).elim
  · match k with
    | 0 => exact good60
    | 1 => exact good61
    | 2 => exact good62
    | _+3 => intro t h; exact (List.not_mem_nil h).elim

variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}
  {D : Finset V} {label : V → ℕ} {d y : ℕ → V}

/-- The marking is chosen from the geometry alone. All compatible rows
then supply a colouring for any exterior satisfying the interface. -/
theorem Region.disk_uniform (hd : R.Region D) (h : LargeBad R) (bl : G.BelowLarge)
    (hs : R.SortedDisk D label d y) :
    ∃ m < (marks (R.crossing D)).length, G.MarksAt (R.crossing D) d m ∧
      ∀ k, ∀ t ∈ diskRows (R.crossing D) k, t.marks.testBit m = true →
        ∀ z : ℕ → Hue, Ready (R.crossing D) k t z →
          ∃ g : V → Hue, (∀ i < R.crossing D, g (d (i/2)) = outColor k (i/2)) ∧
            ∀ q : V → Hue, (∀ i < R.crossing D, q (y i) = z i) →
              G.OnPiece (R.zone D) g q := by
  obtain ⟨m,hm,ha⟩ := hd.marks_at h bl hs
  refine ⟨m,hm,ha,?_⟩
  intro k t ht he z hr
  obtain ⟨n,hf,htwo⟩ := check_sound ha hr (disk_rows_good hd.os_width k t ht m he)
  have eq (i : ℕ) (hi : i < R.crossing D) : face k n (i/2) = outColor k (i/2) :=
    ite_eq_left (by have := hd.width; omega)
  obtain ⟨c,hc,ho⟩ := hs.paint_for hd h (z := z) hf
    (fun i hi => by rw [eq i hi]; exact hr.1 i hi) htwo
  exact ⟨c,fun i hi => (ho i hi).trans (eq i hi),hc⟩

theorem Region.disk_fill (hd : R.Region D) (h : LargeBad R) (bl : G.BelowLarge)
    (hs : R.SortedDisk D label d y) :
    ∃ m < (marks (R.crossing D)).length, G.MarksAt (R.crossing D) d m ∧
      ∀ k, ∀ t ∈ diskRows (R.crossing D) k, t.marks.testBit m = true →
        ∀ q : V → Hue, Ready (R.crossing D) k t (q ∘ y) →
          ∃ c, G.OnPiece (R.zone D) c q ∧
            ∀ i < R.crossing D, c (d (i/2)) = outColor k (i/2) := by
  obtain ⟨m,hm,ha,hw⟩ := hd.disk_uniform h bl hs
  refine ⟨m,hm,ha,?_⟩
  intro k t ht he q hr
  obtain ⟨c,hc,hq⟩ := hw k t ht he (q ∘ y) hr
  exact ⟨c,hq q (fun _ _ => rfl),hc⟩

end Chroma.Frame.Routes
end

/- BareSolve -/
section
namespace Chroma.PortAtlas.Bare
open Chroma.Frame.Routes.DiskPaint

variable {l : Plan} {m n : ℕ} {f : Hue} {z x : ℕ → Hue}

theorem shape (hb : (l,m) ∈ barePlans) :
    l.r = 4 ∧ l.b = 6 ∧ l.roots.length = 1 ∧
    (∀ i < 3, l.atSlot (2*i) < l.r ∧ l.atSlot (2*i+1) = l.r) ∧
    (∀ i < l.b, l.r ≤ l.atSlot i →
      l.atSlot i = l.r ∧ 2*(i/2)+1 = i) := by
  revert hb
  exact fun h => (show ∀ p ∈ barePlans,
    p.1.r = 4 ∧ p.1.b = 6 ∧ p.1.roots.length = 1 ∧
    (∀ i < 3, p.1.atSlot (2*i) < p.1.r ∧ p.1.atSlot (2*i+1) = p.1.r) ∧
    (∀ i < p.1.b, p.1.r ≤ p.1.atSlot i →
      p.1.atSlot i = p.1.r ∧ 2*(i/2)+1 = i) by decide +kernel) (l,m) h

structure Solution (l : Plan) (m n : ℕ) (f : Hue) (z x : ℕ → Hue) : Prop where
  good : Good l m n
  ban : rear l n ≠ f
  place : ∀ i < 3, Place l m n i (z i) (x i)
  apart : ∀ i < 3, ∀ j < 3, i ≠ j → face n i ≠ topHue → face n j ≠ topHue → z i ≠ z j

theorem solve (hb : (l,m) ∈ barePlans) (hf : f ≠ topHue)
    (hz : ∀ i < 3, z i ≠ topHue ∧ x i ≠ topHue ∧ z i ≠ x i) :
    ∃ n, ∃ e : Equiv.Perm Hue, e topHue = topHue ∧
      Solution l m n (e f) (e ∘ z) (e ∘ x) := by
  obtain ⟨ha,hb',hc⟩ := hz 0 (by decide)
  obtain ⟨e,he,h₀,h₁⟩ := hallFix ha hb' hc.symm
  have fin {a : Hue} (h : a ≠ topHue) : e a ≠ topHue := he ▸ e.injective.ne h
  obtain ⟨hp,hq,hr⟩ := hz 1 (by decide)
  obtain ⟨hs,ht,hu⟩ := hz 2 (by decide)
  obtain ⟨n,hn,h⟩ := covered (l,m) hb (e f) (fin hf) (e (z 1)) (e (x 1)) (fin hp)
    (fin hq) (e.injective.ne hr) (e (z 2)) (e (x 2)) (fin hs) (fin ht) (e.injective.ne hu)
  rw [← h₀,← h₁] at h
  obtain ⟨ban,a,b,c,ab,ac,bc⟩ := h
  refine ⟨n,e,he,checked (l,m) hb n hn,ban,?_,?_⟩
  · intro i hi
    interval_cases i
    · exact a
    · exact b
    · exact c
  intro i hi j hj ne ha' hb''
  interval_cases i <;> interval_cases j <;> first
    | exact absurd rfl ne
    | exact (ab.resolve_left ha').resolve_left hb''
    | exact (ac.resolve_left ha').resolve_left hb''
    | exact (bc.resolve_left ha').resolve_left hb''
    | exact ((ab.resolve_left hb'').resolve_left ha').symm
    | exact ((ac.resolve_left hb'').resolve_left ha').symm
    | exact ((bc.resolve_left hb'').resolve_left ha').symm

def contact (l : Plan) (n : ℕ) (z : ℕ → Hue) (i : ℕ) :=
  if l.atSlot i < l.r then pickHue n (l.atSlot i + 2) else z (i/2)

theorem Solution.star {V : Type} [DecidableEq V] {G : Frame V} {d : ℕ → V}
    (h : Solution l m n f z x) (hb : (l,m) ∈ barePlans) (hm : G.MarksAt 6 d m) :
    Fits G 6 d (face n) (sight m n) ∧
    (∀ i < 6, contact l n z i ≠ face n (i/2)) ∧ Two 6 (sight m n) (contact l n z) := by
  obtain ⟨_,_,_,even,_⟩ := shape hb
  obtain ⟨_,_,hd,_,_,hf,hc⟩ := h.good
  obtain ⟨p,q,r,hp,hq,hr,he⟩ := hm.star
  unfold span at hf
  rw [he] at hf
  have pair (i : ℕ) (hi : i < 3) : Pair (contact l n z) i (sight m n i 3) := by
    obtain ⟨ha,ht⟩ := even i hi
    unfold Pair contact
    rw [ite_eq_left ha,ite_eq_right (not_lt.mpr ht.ge),show (2*i+1)/2 = i by omega]
    exact (mixB_iff _ _ _).mp (h.place i hi).2.2
  refine ⟨fits6 ⟨_,hp,?_⟩ ⟨_,hq,?_⟩ ⟨_,hr,?_⟩,?_,
    two6 (pair 0 (by decide)) (pair 1 (by decide)) (pair 2 (by decide)) hc⟩
  · exact hf 0 (by decide)
  · exact hf 1 (by decide)
  · exact hf 2 (by decide)
  intro i hi
  unfold contact
  split
  · next hl => exact (hd i hi hl).2
  · exact (h.place _ (by omega)).2.1

end Chroma.PortAtlas.Bare
end

/- BareConcert -/
section
namespace Chroma.Frame.Routes
open Finset PortAtlas PortAtlas.Bare
variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}
  {D T : Finset V} {B : (R.remainder D).Branches (R.zone T)}
  {F u d y : ℕ → V} {l : Plan} {m n : ℕ} {C A : ℕ → V → Hue} {f : ℕ → Hue}

private theorem Seat.bare_tips (hs : R.Seat D T B l u d y)
    (hw : Tuning B l u C A f) (hb : (l,m) ∈ barePlans) :
    f 0 ≠ topHue ∧ ∀ i < 3, C 0 (y (2*i+1)) ≠ topHue ∧
      A 0 (y (2*i+1)) ≠ topHue ∧ C 0 (y (2*i+1)) ≠ A 0 (y (2*i+1)) := by
  obtain ⟨_,h6,h1,even,_⟩ := Bare.shape hb
  obtain ⟨_,ho⟩ := hs.order
  have hj : 0 < l.roots.length := by omega
  have hu : u (l.atRoot 0) ∈ (R.remainder D).cutTips (R.zone T) := by
    rw [← hs.roots.1]
    exact mem_image_of_mem _ (mem_range.mpr hj)
  refine ⟨(hw 0 hj).ban,?_⟩
  intro i hi
  have he := (even i hi).2
  have ha := hs.via (2*i+1) (by omega) he.ge
  dsimp only at ha
  rw [he,Nat.sub_self] at ha
  obtain ⟨hx,hy⟩ := ho.edge (2*i+1) (by rw [← hs.size]; omega)
  have ht := G.mem_cutTips.mpr ⟨ha.1,⟨_,mem_sdiff.mpr
    ⟨G.symm (mem_sdiff.mp hy).1,Region.branch_avoids B hu hx⟩⟩⟩
  exact (hw 0 hj).tips _ ht ha.2

private theorem Region.bare_draw (hd : R.Region D) (h : LargeBad R)
    (ht : (R.skeleton D).Block T) (hn : 1 < T.card)
    (hm : (G.restrict (R.zone T)).Models specT2x2 F)
    (hu : ∀ j < 4, u j = F (j+2))
    (hs : R.Seat D T B l u d y) (hb : (l,m) ∈ barePlans) (hw : Good l m n) :
    ∃ c : V → Hue, (∀ j < l.r, c (u j) = pickHue n (j+2)) ∧
      ∀ q : V → Hue, (∀ j < l.roots.length, q (B.root (u (l.atRoot j))) = topHue) →
        (∀ i < l.b, l.atSlot i < l.r → q (d (i/2)) = face n (i/2)) →
          G.OnPiece (R.zone T) c q := by
  obtain ⟨h4,h6,h1,_⟩ := Bare.shape hb
  have wf : WellFormed specT2x2 := by unfold WellFormed; decide +kernel
  have hp : [2,3,4,5].toFinset = R.portIndices T specT2x2 F := by
    symm
    refine eq_of_subset_of_card_le ?_ ?_
    · intro i hi
      exact (show ∀ i < 6, (typed specT2x2 i).card = 2 → i ∈ [2,3,4,5].toFinset by decide)
        i (mem_range.mp (mem_filter.mp hi).1) (hd.portIndices_degree h ht hn hm wf hi)
    · rw [hd.portIndices_card h ht hn hm,← hs.card,h4]
      decide
  obtain ⟨_,hr,hslt,ho,hv,_⟩ := hw
  obtain ⟨c,hc,hq⟩ := hd.draw_of_rows h ht hn hm wf hp ho hv
  refine ⟨c,?_,?_⟩
  · intro j hj
    rw [hu j (by omega)]
    exact hc _ (show j+2 < 6 by omega)
  intro q hroot hdisk
  apply hq q
  intro i hi v hvi
  have hi' : 2 ≤ i ∧ i < 6 := (show ∀ k ∈ [2,3,4,5], 2 ≤ k ∧ k < 6 by decide) i hi
  obtain ⟨j,hj,rfl⟩ : ∃ j < 4, j+2 = i := ⟨i-2,by omega,by omega⟩
  rw [← hu j hj] at hvi
  rcases hs.hits j (by omega) v hvi with ⟨k,hk,rfl,rfl⟩|⟨a,ha,rfl,rfl⟩
  · have hk' : k = 0 := by omega
    subst k
    exact (hroot 0 hk).trans hr.symm
  · exact (hdisk a ha (by omega)).trans (hslt a (by omega) (by omega)).1.symm

/-- The bare theta with one hanging branch and one marked spoke has
a simultaneous colouring, even with repeated contacts on the branch. -/
theorem Region.bare_concert (hd : R.Region D) (h : LargeBad R)
    (ht : (R.skeleton D).Block T) (hn : 1 < T.card)
    (hm : (G.restrict (R.zone T)).Models specT2x2 F)
    (hs : R.Seat D T B l (fun j => F ([2,3,4,5].getD j 0)) d y)
    (hw : Tuning B l (fun j => F ([2,3,4,5].getD j 0)) C A f)
    (hmark : G.MarksAt l.b d m) (hb : (l,m) ∈ barePlans) :
    ∃ c g e, R.Concert D T B l (fun j => F ([2,3,4,5].getD j 0)) d y C A f c g e := by
  let u := fun j => F ([2,3,4,5].getD j 0)
  have hu : ∀ j < 4, u j = F (j+2) := by
    intro j hj
    interval_cases j <;> rfl
  obtain ⟨h4,h6,h1,_,odd⟩ := Bare.shape hb
  have width := hs.size
  obtain ⟨_,ho⟩ := hs.order
  obtain ⟨hf,hz⟩ := hs.bare_tips hw hb
  obtain ⟨n,e,he,hsol⟩ := solve (z := fun i => C 0 (y (2*i+1))) (x := fun i => A 0 (y (2*i+1)))
    hb hf hz
  obtain ⟨c,hc,hcq⟩ := hd.bare_draw h ht hn hm hu hs hb hsol.good
  rw [h6] at hmark
  obtain ⟨hfit,hneq,htwo⟩ := hsol.star hb hmark
  rw [h6] at width
  rw [width] at hfit hneq htwo
  obtain ⟨g,hgq,hg⟩ := ho.paint_for hd h hfit hneq htwo
  refine ⟨c,g,fun _ => e,fun _ _ => he,?_,?_,?_,?_⟩
  · intro j hj
    have hj' : j = 0 := by omega
    subst j
    rw [hc _ (hs.root_lt _ hj)]
    exact ⟨hsol.good.1,hsol.ban⟩
  · intro i hi hv hn'
    obtain ⟨hslt,hidx⟩ := odd i hi hv
    have hk : i/2 < 3 := by omega
    rw [hg i (by omega)] at hn' ⊢
    rw [hslt,Nat.sub_self]
    constructor
    · have heq := (hsol.place _ hk).1.resolve_left hn'
      simpa only [Function.comp_apply,hidx] using heq
    intro j hj hv' heq hji
    have hj' := (odd j hj hv').2
    rw [hg j (by omega)]
    by_contra hne
    apply hsol.apart _ hk (j/2) (by omega) (by omega) hn' hne
    simp only [Function.comp_apply,hidx,hj',heq]
  · intro q hr hq
    exact hcq q hr fun i hi he' => (hq i hi he').trans (hg i (by omega))
  · intro q hq
    apply hgq q
    intro i hi
    rw [hq i (by omega),contact]
    split
    · next ha => exact hc _ ha
    · next ha =>
      obtain ⟨ha',hi'⟩ := odd i (by omega) (le_of_not_gt ha)
      rw [ha',Nat.sub_self,Function.comp_apply,hi']

end Chroma.Frame.Routes
end

/- SeatBasic -/
section
namespace Chroma.PortAtlas
variable {l : Plan} {k j : ℕ}

theorem Plan.active_iff_slot :
    j ∈ l.active k ↔ ∃ i < l.b, i / 2 = k ∧ l.atSlot i = j ∧ j < l.r := by
  rw [active,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨hm,hj⟩
    obtain ⟨a,ha,rfl⟩ := List.getElem_of_mem hm
    have he := ha
    rw [List.length_take,List.length_drop] at he
    refine ⟨2*k+a,by unfold b;omega,by omega,?_,hj⟩
    rw [List.getElem_take,List.getElem_drop,atSlot,List.getElem?_eq_getElem (by omega)]
    rfl
  · rintro ⟨i,hi,hik,rfl,hj⟩
    unfold b at hi
    refine ⟨?_,hj⟩
    have he : i - 2*k < ((l.slots.drop (2*k)).take 2).length := by
      rw [List.length_take,List.length_drop]; omega
    have hm := List.getElem_mem he
    rw [List.getElem_take,List.getElem_drop] at hm
    rw [atSlot,List.getElem?_eq_getElem hi,Option.getD_some]
    simpa only [show 2*k+(i-2*k) = i by omega] using hm

theorem Plan.port_eq {v : Hue} {z : ℕ} (hc : v.val % 3 = digit3 z j)
    (hv : v ≠ if j ∈ l.active k then 0 else topHue) : v = l.port k z j := by
  unfold port
  split
  next h =>
    rw [ite_eq_left h.2] at hv
    fin_cases v <;> simp [topHue] at hc hv ⊢ <;> omega
  next h =>
    apply Fin.ext
    change v.val = digit3 z j
    by_cases hq : j ∈ l.active k
    · have hh : digit3 z j ≠ 0 := fun he => h ⟨he,hq⟩
      omega
    · rw [ite_eq_right hq] at hv
      unfold topHue at hv
      fin_cases v <;> simp at hc hv ⊢ <;> omega

end Chroma.PortAtlas
end

/- OSClass -/
section
namespace Chroma
open Finset OS
variable {V : Type} [DecidableEq V] {G H : Frame V} {R : G.Routes} {D : Finset V}
  {v d : ℕ → V} {s : Table} {b : ℕ} {w : List ℕ}

private theorem OS.assembled (m : (H.restrict (H.verts \ D)).Models s v)
    (u : (H.restrict D).Models (disk b) d) (hs : WellFormed s)
    (hw : ∀ i < b, w.getD i 0 < s.length ∧ v (w.getD i 0) ∈ H.nb (d (i/2))) :
    ∀ k < (Scene.mk b s w).n,
      ((Scene.mk b s w).row k).image (link s.length v d) ⊆ H.nb (link s.length v d k) := by
  intro k hk
  change k < s.length + (disk b).length at hk
  by_cases he : k < s.length
  · simp only [Scene.row,he,ite_true,image_union,link_left]
    refine union_subset ?_ ?_
    · rw [link_image_left hs he,← m.nb k he]
      exact H.restrict_sub _ _
    · intro x hx
      rw [image_image] at hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨hi,hi'⟩ := mem_filter.mp hi
      rw [Function.comp_apply,link_right,← hi']
      exact H.symm (hw i (mem_range.mp hi)).2
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp he)
    replace hk := Nat.lt_of_add_lt_add_left hk
    simp only [Scene.row,he,ite_false,image_union,Nat.add_sub_cancel_left,link_right]
    refine union_subset ?_ ?_
    · rw [link_image_right,← u.nb _ hk]
      exact H.restrict_sub _ _
    · intro x hx
      rw [image_image] at hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨hi,hi'⟩ := mem_filter.mp hi
      obtain ⟨hu,hv⟩ := hw i (mem_range.mp hi)
      rw [Function.comp_apply,link_left hu,← Nat.add_left_cancel hi']
      exact hv

/-- The initial moved region is retained as a marked vertex subset under
the same isomorphism that identifies the core. -/
theorem Frame.Routes.Region.os_class (hd : R.Region D) (h : Frame.LargeBad R) (kc : G.Below)
    (hr : ∀ T, (R.skeleton D).Block T → 1 < T.card → (G.restrict (R.zone T)).OddRing) :
    ∃ g ∈ ringCores, ∃ f, R.core.Models g.table f ∧ ∃ m ∈ g.sources, D = m.vertices.image f := by
  obtain ⟨t,ht,v,hv⟩ := hd.os_residue h kc hr
  have wt := (tile_ok hd.width.2 ht).1
  obtain ⟨w,hw,d,hu,he,hn⟩ := hd.os_pair h hv wt
  let a : Scene := ⟨R.crossing D,t.table,w⟩
  let F := link t.table.length v d
  have ds : D ⊆ R.core.verts := hd.sub
  have listing : Listing R.core a.n F := link_list
    (X := R.core.verts \ D) sdiff_subset hv (by rw [Finset.sdiff_sdiff_eq_self ds]; exact hu)
  have mark : D = a.moves.image F := by
    have hm := hu.verts
    rw [R.core.restrict_verts ds] at hm
    rw [hm,Scene.moves,image_image]
    exact image_congr (fun _ _ => (link_right ..).symm)
  have hl : 8 ≤ a.n := h.many.trans_eq listing.card
  have job : a ∈ Scene.jobs a.b :=
    List.mem_flatMap.mpr ⟨t,ht,List.mem_filter.mpr
      ⟨List.mem_map.mpr ⟨w,hw,rfl⟩,decide_eq_true ⟨hl,fun i _ => hn i⟩⟩⟩
  exact Scene.realize listing (assembled hv hu wt he) h.triple.p3_of_three mark
    (a.complete hd.width.1 hd.width.2 job)

end Chroma
end

/- OSSource -/
section
namespace Chroma.OS
open Chroma.Frame Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes} {D : Finset V}
  {g : Core} {s : Source} {f : ℕ → V} {m : ℕ}

private theorem star_active {p q r : ℕ}
    (h : armLength m 0 p = 1 ∨ armLength m 0 q = 1 ∨ armLength m 0 r = 1) :
    m &&& (2^p ||| 2^q ||| 2^r) ∉ [0] := by
  intro he
  have hz := List.mem_singleton.mp he
  have hp := congrArg (fun z : ℕ => z.testBit p) hz
  have hq := congrArg (fun z : ℕ => z.testBit q) hz
  have hr := congrArg (fun z : ℕ => z.testBit r) hz
  simp [Nat.testBit_and,Nat.testBit_or,Nat.testBit_two_pow] at hp hq hr
  simp [armLength,hp,hq,hr] at h

/-- The original region supplies an active source in the recorded labelling. -/
theorem source_short (h : LargeBad R) (hd : R.Region D) (hs : G.ShortArms)
    (hg : g ∈ ringCores) (hf : R.core.Models g.table f)
    (hx : s ∈ g.sources) (he : D = s.vertices.image f)
    (ha : ∀ (i : ℕ) (hi : i < g.edges.length), ∃ l,
      G.Arm (f g.edges[i].1) (f g.edges[i].2) l ∧ l.length = armLength m 0 i) :
    m &&& s.mask ∉ s.off := by
  have step (p i j : ℕ) (hp : g.edges[p]? = some (i,j)) :
      Source.Len G (f i) (f j) (armLength m 0 p) := by
    obtain ⟨hi,hi'⟩ := List.getElem?_eq_some_iff.mp hp
    have e := ha p hi
    rw [hi'] at e
    exact e
  have ed {p i j : ℕ} (hp : Source.EdgeAt g p i j) :
      Source.Len G (f i) (f j) (armLength m 0 p) :=
    hp.elim (step p i j) (fun e => (step p j i e).symm)
  have move : R.StarMove D ∨ R.TriangleMove D := by
    rcases hd.shape with ⟨_,_,_,_,p,hp,_⟩|⟨_,ht⟩
    · have := hs p
      omega
    · exact ht
  obtain ⟨w,hw⟩ := Source.certified hg hx
  cases w with
  | bare =>
    rw [Source.check,decide_eq_true_eq] at hw
    simp [hw]
  | star i j k x p q r =>
    rw [Source.check,decide_eq_true_eq] at hw
    obtain ⟨hv,hc,hm,ho,hp,hq,hr⟩ := hw
    have ht : R.StarMove D := move.resolve_right (fun t => by
      have hn : D.card ≤ s.vertices.card := he.symm ▸ card_image_le
      rw [t.card,hc] at hn
      omega)
    rw [hv,image_insert,image_insert,image_insert,image_singleton] at he
    rw [hm,ho]
    exact star_active (Source.star h.simple ht he (ed hp) (ed hq) (ed hr))
  | tri i j k x y p q r a b =>
    rw [Source.check,decide_eq_true_eq] at hw
    obtain ⟨hv,hc,hu,hm,ho,hn,hp,hq,hr,ha',hb⟩ := hw
    have ht : R.TriangleMove D := move.resolve_left (fun t => by
      have hi : Set.InjOn f (↑s.vertices : Set ℕ) := hf.inj.mono (coe_subset.mpr hu)
      have h₄ := t.card
      rw [he,card_image_of_injOn hi,hc] at h₄
      omega)
    rw [hv,image_insert,image_insert,image_insert,image_insert,image_singleton] at he
    rw [hm]
    exact fun ht' => (triOff_iff hn).mpr
      (Source.triangle h.simple ht he (ed hp) (ed hq) (ed hr) (ed ha') (ed hb)) (ho ht')

end Chroma.OS
end

/- OSMoves -/
section
namespace Chroma.OS
open Chroma.Frame Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes} {D : Finset V}
  {g : Core} {f : ℕ → V} {r : Law} {m : ℕ}

def RingRemainders (R : G.Routes) : Prop :=
  ∀ D, R.Region D → ∀ T, (R.skeleton D).Block T → 1 < T.card →
    (G.restrict (R.zone T)).OddRing

private theorem short_region (hs : G.ShortArms) (hd : R.StarMove D ∨ R.TriangleMove D) :
    R.Region D := by
  rcases hd with hd|hd
  · obtain ⟨x,hx,y,hy,l,p,he⟩ := hd.mark
    exact ⟨.inr ⟨hs,.inl hd⟩,hd.sub,by rw [hd.card]; decide,
      by rw [hd.cross]; decide,⟨x,hx,y,hy,l,p,by omega⟩,hd.linked,hd.fill⟩
  obtain ⟨x,hx,y,hy,l,p,he⟩ := hd.mark
  exact ⟨.inr ⟨hs,.inr hd⟩,hd.sub,by rw [hd.card]; decide,
    by rw [hd.cross]; decide,⟨x,hx,y,hy,l,p,by omega⟩,hd.linked,hd.fill⟩

private theorem star_region {v p q a : ℕ} {l : List ℕ} (h : LargeBad R)
    (hs : G.ShortArms) (w : Indexed R g f) (ha : Measures G g f m 0)
    (ho : starOpen g r v p q a l = true) (hm : m &&& r.mask ∉ r.off) :
    R.Region ((insert v (typed g.table v)).image f) := by
  simp only [starOpen,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at ho
  obtain ⟨hc,hp,hq,hb,he,h0,ht,hspan⟩ := ho
  have hv := (of_decide_eq_true hc).1
  have hsub := insert_subset (mem_range.mpr hv) (w.well _ hv)
  have link := w.linked hsub ht hspan
  rw [image_insert,← w.model.nb _ hv] at link ⊢
  refine short_region hs (.inl (R.make_star_move h.simple (w.joints hv) (w.isolated hc)
    (fun _ _ hl => hs hl) ?_ link))
  by_cases h1 : m.testBit p = true
  · exact ha.atRim hp h1
  by_cases h2 : m.testBit q = true
  · exact ha.atRim hq h2
  by_cases h3 : m.testBit a = true
  · exact ha.atRim hb h3
  have hz : m &&& r.mask = 0 := by
    simp [he,Nat.and_or_distrib_left,Nat.and_two_pow,Bool.eq_false_iff.mpr h1,
      Bool.eq_false_iff.mpr h2,Bool.eq_false_iff.mpr h3]
  exact (hm (hz.symm ▸ h0)).elim

private theorem triangle_region {i j k I J K p q u a b : ℕ}
    (h : LargeBad R) (hs : G.ShortArms) (w : Indexed R g f) (ha : Measures G g f m 0)
    (ho : triangleOpen g r i j k I J K p q u a b = true) (hm : m &&& r.mask ∉ r.off) :
    R.Region (({i,j,k,I,J} : Finset ℕ).image f) := by
  simp only [triangleOpen,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at ho
  obtain ⟨hp,hq,hu,ha',hb,hsub,hkK,hI,hJ,hK,hIJ,hn,he,hf⟩ := ho
  rw [he] at hm
  have ok := (triOff_iff (m := m) hn).mp fun he => hm (hf _ he)
  have mem (x : ℕ) (hx : x ∈ ({i,j,k,I,J,K} : Finset ℕ)) := mem_range.mp (hsub hx)
  have out (x : ℕ) (hx : x ∈ ({i,j,k,I,J,K} : Finset ℕ))
      (ho : x ∉ ({i,j,k} : Finset ℕ)) : f x ∉ ({f i,f j,f k} : Finset V) := by
    have ht : ({i,j,k} : Finset ℕ) ⊆ {i,j,k,I,J,K} := by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz ⊢
      exact hz.imp_right fun e => e.imp_right Or.inl
    rw [← image_singleton,← image_insert,← image_insert]
    intro hi
    obtain ⟨y,hy,hy'⟩ := mem_image.mp hi
    exact ho (w.model.inj (hsub (ht hy)) (hsub hx) hy' ▸ hy)
  obtain ⟨l1,p1,h1⟩ := ha.atPair hp
  obtain ⟨l2,p2,h2⟩ := ha.atPair hq
  obtain ⟨l3,p3,h3⟩ := ha.atPair hu
  obtain ⟨l4,p4,h4⟩ := ha.atPair ha'
  obtain ⟨l5,p5,h5⟩ := ha.atPair hb
  have legs : R.core.Legs (f i) (f j) (f k) (f I) (f J) (f K) :=
    ⟨h.triple,h.cubic,h.many,R.core_mem_iff_arm.mpr ⟨_,p1⟩,
      R.core_mem_iff_arm.mpr ⟨_,p2⟩,R.core_mem_iff_arm.mpr ⟨_,p3⟩,
      R.core_mem_iff_arm.mpr ⟨_,p4⟩,R.core_mem_iff_arm.mpr ⟨_,p5⟩,
      (w.adj (mem k (by simp)) (mem K (by simp))).mpr hkK,
      out I (by simp) hI,out J (by simp) hJ,out K (by simp) hK⟩
  have hnIJ : f J ∉ R.core.nb (f I) := by
    rw [w.adj (mem I (by simp)) (mem J (by simp))]
    exact hIJ
  simp only [image_insert,image_singleton]
  exact short_region hs (.inr (R.make_triangle_move legs p1 p2 p3 p4 p5 hnIJ
    (by rwa [h1,h2,h3,h4,h5])))

theorem Opening.region {a : Opening} (h : LargeBad R) (hs : G.ShortArms)
    (w : Indexed R g f) (ha : Measures G g f m 0)
    (ho : a.valid g r = true) (hm : m &&& r.mask ∉ r.off) :
    R.Region ((a.zone g).image f) := by
  cases a with
  | star => exact star_region h hs w ha ho hm
  | tri => exact triangle_region h hs w ha ho hm

theorem Certified.holds {rs : List Law} (hc : Certified g rs) (h : LargeBad R)
    (kc : G.Below) (hr : RingRemainders R) (hs : G.ShortArms)
    (hf : R.core.Models g.table f) (ha : Measures G g f m 0) (he : r ∈ rs) :
    Law.Holds g.edges.length m r := by
  by_cases hm : m &&& r.mask ∈ r.off
  · exact .inl hm
  obtain ⟨a,ho,cs,ht⟩ := hc.each he
  have hd := Opening.region h hs ⟨hf,hc.1⟩ ha ho hm
  exact .inr (testLaws_sound ht hf ha (Nat.and_zero _) hd h kc (hr _ hd))

end Chroma.OS
end
