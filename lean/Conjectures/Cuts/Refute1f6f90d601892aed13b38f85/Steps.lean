import Conjectures.Cuts.Refute1f6f90d601892aed13b38f85.Core

/-
SPDX-License-Identifier: Apache-2.0
A countable family of rational step functions. Updates raise the value on
a single cylinder. More generally we keep updates admitting the same bound
on their uniform change in terms of the change at a distinguished point.
-/

namespace M0356
open Set Topology Filter PiNat

theorem cylinder_mem (p : Pt) (m : ℕ) : cylinder p m ∈ 𝓝 p :=
  (isOpen_cylinder (fun _ => ℕ) p m).mem_nhds (self_mem_cylinder _ _)

theorem prefix_eventually (p : Pt) (m : ℕ) : ∀ᶠ x in 𝓝 p, res x m = res p m := by
  filter_upwards [cylinder_mem p m] with y hy
  rw [cylinder_eq_res] at hy
  exact hy

theorem fixed_eventually {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
    [DiscreteTopology T] {f : X → T} (h : Continuous f) (x : X) :
    ∀ᶠ y in 𝓝 x, f y = f x :=
  (isOpen_discrete ({f x} : Set T)).preimage h |>.mem_nhds (show x ∈ f ⁻¹' {f x} from rfl)

theorem continuous_locally {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] {f : X → Z}
    (local_eq : ∀ x, ∀ᶠ y in 𝓝 x, f y = f x) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  exact (tendsto_const_nhds (x := f x)).congr' ((local_eq x).mono fun _ h => h.symm)

structure Step where
  changes : List (List ℕ × ℚ)

namespace Step

instance : Countable Step :=
  (show Function.Injective Step.changes by rintro ⟨a⟩ ⟨b⟩ rfl; rfl).countable
instance : TopologicalSpace Step := ⊥
instance : DiscreteTopology Step := ⟨rfl⟩


private def readList : List (List ℕ × ℚ) → Pt → ℚ
  | [], _ => 0
  | (s,a) :: l, y => readList l y + if res y s.length = s then a else 0

def read (u : Step) (p : Pt) : ℚ := readList u.changes p

theorem read_eventually (u : Step) (p : Pt) : ∀ᶠ x in 𝓝 p, u.read x = u.read p := by
  unfold read
  induction u.changes with
  | nil => exact Eventually.of_forall fun _ => rfl
  | cons pair l ih =>
    obtain ⟨s,a⟩ := pair
    filter_upwards [ih,prefix_eventually p s.length] with x hx eq
    simp only [readList,hx,eq]

def val (u : Step) (p : Pt) : ℝ := u.read p

theorem val_eventually (u : Step) (p : Pt) : ∀ᶠ x in 𝓝 p, u.val x = u.val p :=
  (u.read_eventually p).mono (fun _ h => congrArg Rat.cast h)

def element (A : Palette) (u : Step) : A.space :=
  ⟨⟨u.val,continuous_locally u.val_eventually⟩,fun p => A.rat p (u.read p)⟩

def start : Step := ⟨[]⟩

@[simp] theorem start_val (p : Pt) : start.val p = 0 := by
  simp [start,val,read,readList]

def bump (u : Step) (p : Pt) (m : ℕ) (a : ℚ) : Step := ⟨(res p m,a) :: u.changes⟩

open scoped Classical in
theorem bump_val (u : Step) (p : Pt) (m : ℕ) (a : ℚ) (y : Pt) :
    (u.bump p m a).val y = u.val y + if y ∈ cylinder p m then (a : ℝ) else 0 := by
  classical
  simp only [val,read,bump,readList,res_length,cylinder_eq_res,mem_ofPred_eq,Rat.cast_add]
  split <;> simp_all

@[simp] theorem bump_center (u : Step) (p : Pt) (m : ℕ) (a : ℚ) :
    (u.bump p m a).val p = u.val p + a := by
  rw [bump_val,ite_eq_left (self_mem_cylinder _ _)]

end Step

/-- An update along a branch, keeping uniform distance controlled by the height. -/
structure Lift (p : Pt) (m : ℕ) (u v : Step) : Prop where
  cap : v.val p ≤ 1
  fixed : ∀ y, y ∉ cylinder p m → v.val y = u.val y
  grow : ∀ y, 0 ≤ v.val y - u.val y
  bound : ∀ y, v.val y - u.val y ≤ v.val p - u.val p

namespace Lift
variable {p : Pt} {m k : ℕ} {u v w : Step}

theorem refl (h : u.val p ≤ 1) (m : ℕ) : Lift p m u u :=
  ⟨h,fun _ _ => rfl,by simp,by simp⟩

theorem trans (h : Lift p m u v) (g : Lift p k v w) (mk : m ≤ k) : Lift p m u w := by
  refine ⟨g.cap,?_,?_,?_⟩
  · intro y ny
    exact (g.fixed y (fun a => ny (cylinder_anti p mk a))).trans (h.fixed _ ny)
  · intro y
    linarith [h.grow y,g.grow y]
  · intro y
    linarith [h.bound y,g.bound y]

theorem bump (u : Step) (p : Pt) (m : ℕ) {a : ℚ} (ha : 0 ≤ a)
    (le : u.val p + a ≤ 1) : Lift p m u (u.bump p m a) := by
  have nn : 0 ≤ (a : ℝ) := by exact_mod_cast ha
  refine ⟨by rwa [Step.bump_center],?_,?_,?_⟩
  · intro y ny
    rw [Step.bump_val,ite_eq_right ny,add_zero]
  · intro y
    rw [Step.bump_val]
    split <;> linarith
  · intro y
    rw [Step.bump_center,Step.bump_val]
    split <;> linarith

theorem locally (p : Pt) (m : ℕ) (u v : Step) :
    ∀ᶠ x in 𝓝 p, Lift x m u v ↔ Lift p m u v := by
  filter_upwards [u.val_eventually p,v.val_eventually p,cylinder_mem p m] with x eu ev ex
  have ec := mem_cylinder_iff_eq.mp ex
  constructor
  · intro h
    exact ⟨ev ▸ h.cap,fun y ny => h.fixed y (ec.symm ▸ ny),h.grow,
      fun y => by rw [← ev,← eu]; exact h.bound y⟩
  · intro h
    exact ⟨ev.symm ▸ h.cap,fun y ny => h.fixed y (ec ▸ ny),h.grow,
      fun y => by rw [ev,eu]; exact h.bound y⟩

end Lift
end M0356