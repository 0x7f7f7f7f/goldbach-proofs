import Conjectures.Cuts.Refute1f6f90d601892aed13b38f85.Walk

/-
SPDX-License-Identifier: Apache-2.0
At a terminal state, neighboring accepted and rejected steps approach the
same limit. Clopenness forces their common limiting height to be forbidden.
-/

namespace M0356.Layer
open Set Filter Topology

noncomputable section
variable {A : Palette} (B : Layer A)

def upper (u z : Step) (p : Pt) (k n : ℕ) :=
  z.bump p k (B.marks u z p k n).2

private theorem both {u z : Step} {p : Pt} {V : Set A.space} {m k : ℕ}
    (term : B.Terminal p V u m) (prev : Lift p m u z)
    (inV : z.element A ∈ V) (mk : m ≤ k) (n : ℕ) :
    Lift p k z (B.next u z p k n) ∧ (B.next u z p k n).element A ∈ V ∧
      (B.upper u z p k n).element A ∉ V ∧
      ∀ y, dist ((B.next u z p k n).val y) ((B.upper u z p k n).val y) ≤ tol n := by
  let a := B.marks u z p k n
  have h : B.Cut u z p k n a := B.cuts (B.has_cut term prev inV mk n)
  have le : (a.1 : ℝ) ≤ a.2 := by exact_mod_cast h.le
  have l : Lift p k z (B.next u z p k n) :=
    Lift.bump z p k h.nn ((add_le_add_right le _).trans h.cap)
  have r : Lift p k z (B.upper u z p k n) :=
    Lift.bump z p k (h.nn.trans h.le) h.cap
  refine ⟨l,(term.rule _ (prev.trans l mk)).mpr h.yes,
    fun hv => (term.rule _ (prev.trans r mk)).mp hv h.no,?_⟩
  intro y
  change dist ((z.bump p k a.1).val y) ((z.bump p k a.2).val y) ≤ tol n
  rw [Step.bump_val,Step.bump_val]
  split
  · rw [Real.dist_eq,abs_of_nonpos (by linarith)]
    linarith [h.width]
  · rw [dist_self]
    exact (tol_pos n).le

private theorem follows {u : Step} {p : Pt} {V : Set A.space} {m : ℕ}
    (term : B.Terminal p V u m) (n : ℕ) :
    Lift p m u (B.walk u m p n) ∧ (B.walk u m p n).element A ∈ V := by
  induction n with
  | zero => exact ⟨Lift.refl (term.low _ term.start).le _,term.start⟩
  | succ n ih =>
    have mk : m ≤ m+n := Nat.le_add_right _ _
    have h := B.both term ih.1 ih.2 mk n
    exact ⟨ih.1.trans h.1 mk,h.2.1⟩

theorem terminal_forbidden {u : Step} {p : Pt} {V : Set A.space} {m : ℕ}
    (term : B.Terminal p V u m) (hV : V ∈ B.sets) :
    ¬ A.ok p (peak (B.walk u m p) p) := by
  intro ok
  let z := B.walk u m p
  let v (n : ℕ) := B.upper u (z n) p (m+n) n
  have cut (n : ℕ) := B.both term (B.follows term n).1 (B.follows term n).2
    (Nat.le_add_right m n) n
  have run : Run p z (fun n => m+n) := by
    refine ⟨fun i j h => Nat.add_lt_add_left h m,fun i => (cut i).1⟩
  obtain ⟨f,hf,lim⟩ := run.exists_limit A ok
  have inside : f ∈ V := (B.clopen V hV).isClosed.mem_of_tendsto lim
    (Eventually.of_forall (fun n => (B.follows term n).2))
  have left : TendstoUniformly (fun n => (z (n+1)).val) f.val atTop := by
    rw [show (f.val : Pt → ℝ) = peak z by exact funext hf]
    rw [Metric.tendstoUniformly_iff]
    intro ε he
    exact (tendsto_add_atTop_nat 1).eventually
      (Metric.tendstoUniformly_iff.mp run.uniform ε he)
  have right : TendstoUniformly (fun n => (v n).val) f.val atTop :=
    uniform_by_tol (u := fun n => z (n+1)) left (fun n => (cut n).2.2.2)
  have outside : f ∈ Vᶜ := (B.clopen V hV).isOpen.isClosed_compl.mem_of_tendsto
    (uniform_to_space A v f right) (Eventually.of_forall fun n => (cut n).2.2.1)
  exact outside inside

end
end M0356.Layer