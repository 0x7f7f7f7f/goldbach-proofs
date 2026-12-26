import Mathlib
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.SheetReflection

/- Adapted from the verified BSD community modules ClosureC08OptimizerTheory.M22_Wave.
Original source openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Only the category sections used by the page construction are included.
The pointed ultralimit is supplied by the record model. -/

noncomputable section

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Perm --- -/
namespace List
variable {ι κ A : Type*} [Monoid A]

def ten (l : List ι) (X : ι → A) : A := (l.map X).prod

@[simp] theorem ten_nil (X : ι → A) : ([] : List ι).ten X = 1 := rfl

@[simp] theorem ten_cons (i : ι) (l : List ι) (X : ι → A) :
    (i :: l).ten X = X i * l.ten X := by rw [ten, map_cons, prod_cons, ten]

@[simp] theorem ten_append (l m : List ι) (X : ι → A) :
    (l ++ m).ten X = l.ten X * m.ten X := by
  rw [ten, map_append, prod_append, ten, ten]

@[simp] theorem ten_map (l : List κ) (f : κ → ι) (X : ι → A) :
    (l.map f).ten X = l.ten (fun k => X (f k)) := by rw [ten, map_map]; rfl

@[simp] theorem ten_flatMap (l : List κ) (f : κ → List ι) (X : ι → A) :
    (l.flatMap f).ten X = l.ten (fun k => (f k).ten X) :=
  Finset.List.prod_map_flatMap ..

theorem ten_congr {l : List ι} {X Y : ι → A} (h : ∀ i ∈ l, X i = Y i) :
    l.ten X = l.ten Y := by rw [ten, ten, map_congr_left h]

@[simp] theorem ten_one (l : List ι) : l.ten (fun _ => (1 : A)) = 1 := by
  induction l <;> simp [*]

@[simp] theorem Finset.ten_toList (s : Finset ι) (X : ι → A) :
    s.toList.ten X = s.ten X := rfl

end List

theorem Finset.ten_univ_unique {ι A : Type*} [Monoid A] [Fintype ι]
    [Subsingleton ι] (X : ι → A) (i : ι) : Finset.univ.ten X = X i := by
  have h : Finset.univ = ({i} : Finset ι) := by
    ext j; simp [show j = i from Subsingleton.elim ..]
  rw [h, Finset.ten_singleton]

namespace Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Ob Arr

variable {C : Sheet} [C.Tensor] {ι κ ν : Type*}

namespace Arr

@[simp] theorem src_list_ten (l : List ι) (f : ι → C.Arr) :
    (l.ten f).src = l.ten (fun i => (f i).src) := by
  induction l <;> simp [*]

@[simp] theorem tgt_list_ten (l : List ι) (f : ι → C.Arr) :
    (l.ten f).tgt = l.ten (fun i => (f i).tgt) := by
  induction l <;> simp [*]

@[simp] theorem src_ten (s : Finset ι) (f : ι → C.Arr) :
    (s.ten f).src = s.ten (fun i => (f i).src) :=
  src_list_ten s.toList f

@[simp] theorem tgt_ten (s : Finset ι) (f : ι → C.Arr) :
    (s.ten f).tgt = s.ten (fun i => (f i).tgt) :=
  tgt_list_ten s.toList f

variable {X Y : ι → C.Ob} {f : ι → C.Arr}

theorem list_ten_on {l : List ι} (h : ∀ i ∈ l, (Arr.On (f i) (X i) (Y i))) :
    (Arr.On (l.ten f) (l.ten X) (l.ten Y)) :=
  ⟨(src_list_ten ..).trans (List.ten_congr fun i hi => (h i hi).src),
   (tgt_list_ten ..).trans (List.ten_congr fun i hi => (h i hi).tgt)⟩

theorem ten_on {s : Finset ι} (h : ∀ i ∈ s, (Arr.On (f i) (X i) (Y i))) :
    (Arr.On (s.ten f) (s.ten X) (s.ten Y)) :=
  list_ten_on (l := s.toList) (fun i hi => h i (Finset.mem_toList.mp hi))

end Arr

end Conjectures.Bsd.SeedC03.Sheet


/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.TenSheet --- -/
namespace Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Ob Arr

variable {C : Sheet} [C.Tensor] {ι : Type*}
  {l : List ι} {s : Finset ι}
  {X : ι → C.Ob} {Y : C.Ob} {f g : ι → C.Arr}

namespace Ob

theorem id_list_ten (l : List ι) (X : ι → C.Ob) :
    (l.ten X).id = l.ten (fun i => (X i).id) := by
  induction l <;> simp only [List.ten_nil, List.ten_cons, id_one, id_mul, *]

end Ob
end Conjectures.Bsd.SeedC03.Sheet

end
