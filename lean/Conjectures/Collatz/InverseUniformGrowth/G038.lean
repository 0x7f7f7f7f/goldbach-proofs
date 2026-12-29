import Conjectures.Collatz.InverseUniformGrowth.G037
import Conjectures.Collatz.InverseUniformGrowth.G097
section
 
noncomputable section

namespace MathFind.Signed
open MathFind.Bridge Finset Real
open scoped Classical

theorem visible_iff {d N : ℕ} {u v : Word} :
    visible d N u v ↔ sig d N u = sig d N v := by
  constructor
  · intro h
    funext i
    unfold sig
    by_cases ha : i ≤ N ∧ d ∣ i
    · simp [ha,h i ha.1 ha.2]
    · simp [ha]
  · intro h i hi hd
    have ht := congrFun h i
    simpa only [sig,ite_eq_left (And.intro hi hd)] using ht

def Legal (d N : ℕ) (z : Word → ℝ) :=
  (∀ w : Word, w.length = N → |z w| ≤ 1) ∧
  ∀ u v : Word, u.length = N → v.length = N → visible d N u v → z u = z v

def excess (d N : ℕ) (f b : Word → ℝ) :=
  ∑ c ∈ cells d N, max (|atom d N f c| - atom d N b c) 0

def extremal (p b : ℝ) : ℝ :=
  if b < |p| then (if 0 ≤ p then 1 else -1) else 0

theorem extremal_bound (p b : ℝ) : |extremal p b| ≤ 1 := by
  unfold extremal
  split_ifs <;> norm_num

theorem extremal_eq (p b : ℝ) :
    max (|p|-b) 0 + |extremal p b| * b = extremal p b * p := by
  unfold extremal
  by_cases h : b < |p|
  · rw [ite_eq_left h,max_eq_left (sub_nonneg.mpr h.le)]
    by_cases hp : 0 ≤ p
    · rw [ite_eq_left hp,abs_of_nonneg hp]; simp
    · rw [ite_eq_right hp,abs_of_neg (lt_of_not_ge hp)]; simp
  · rw [ite_eq_right h,max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]
    simp

theorem local_le {z : ℝ} (p b : ℝ) (h : |z| ≤ 1) :
    |z*p| ≤ max (|p|-b) 0 + |z| * b := by
  rw [abs_mul]
  have ha : |z| * (|p|-b) ≤ max (|p|-b) 0 :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg z)).trans
      (mul_le_of_le_one_left (le_max_right _ _) h)
  linarith only [ha]

theorem projected_le {d N : ℕ} (f b : Word → ℝ) {z : Word → ℝ} (hz : Legal d N z) :
    |avg N (fun w => z w * f w)| ≤
      excess d N f b + avg N (fun w => |z w| * b w) := by
  let a (c : Cell) := z (pick d N c)
  have hn (c : Cell) (hc : c ∈ cells d N) : |a c| ≤ 1 := hz.1 _ (pick_ok hc).1
  have hw (w : Word) (h : w.length = N) : z w = a (sig d N w) := by
    have hp := pick_ok (cell_mem d h)
    exact hz.2 _ _ h hp.1 (visible_iff.mpr hp.2.symm)
  have h1 := avg_eqOn N (f := fun w => z w * f w)
    (g := fun w => a (sig d N w) * f w) (fun w h => by rw [hw w h])
  have h2 := avg_eqOn N (f := fun w => |z w| * b w)
    (g := fun w => |a (sig d N w)| * b w) (fun w h => by rw [hw w h])
  rw [h1,h2,cell_identity d N f a,cell_identity d N b (fun c => |a c|),excess,
    ← sum_add_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun c hc => local_le _ _ (hn c hc)))

theorem attain (d N : ℕ) (f b : Word → ℝ) :
    ∃ z, Legal d N z ∧ excess d N f b + avg N (fun w => |z w| * b w) =
                      avg N (fun w => z w * f w) := by
  let a (c : Cell) := extremal (atom d N f c) (atom d N b c)
  refine ⟨fun w => a (sig d N w), ⟨fun _ _ => extremal_bound _ _,
    fun _ _ _ _ h => congrArg a (visible_iff.mp h)⟩, ?_⟩
  rw [cell_identity d N f a,cell_identity d N b (fun c => |a c|),excess,← sum_add_distrib]
  exact sum_congr rfl (fun _ _ => extremal_eq _ _)

theorem dual_iff {d N : ℕ} {f b : Word → ℝ} {U : ℝ} :
    (∀ z, Legal d N z → |avg N (fun w => z w * f w)| ≤
        U + avg N (fun w => |z w| * b w)) ↔ excess d N f b ≤ U := by
  constructor
  · intro h
    obtain ⟨z,hz,he⟩ := attain d N f b
    exact le_of_add_le_add_right ((le_of_eq he).trans ((le_abs_self _).trans (h z hz)))
  · intro h z hz
    exact (projected_le f b hz).trans (add_le_add_left h _)

end MathFind.Signed
end
end
