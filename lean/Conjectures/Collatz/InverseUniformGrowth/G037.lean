import Conjectures.Collatz.InverseUniformGrowth.G016
section
 

noncomputable section
namespace MathFind.Signed
open MathFind.Bridge Finset Real
open scoped Classical

def words : ℕ → Finset Word
  | 0 => {[]}
  | n+1 => ((words n).image (fun w => false::w)) ∪ ((words n).image (fun w => true::w))

theorem words_mem {w : Word} {n : ℕ} : w ∈ words n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons b w =>
      cases b <;> simp [words,ih]

abbrev Cell := ℕ → ℕ

def sig (d N : ℕ) (w : Word) : Cell :=
  fun i => if i ≤ N ∧ d ∣ i then ones (w.take i) else 0

def cells (d N : ℕ) : Finset Cell := (words N).image (sig d N)

theorem cell_mem (d : ℕ) {w : Word} {N : ℕ} (h : w.length = N) :
    sig d N w ∈ cells d N := mem_image_of_mem _ (words_mem.mpr h)

def pick (d N : ℕ) (c : Cell) :=
  if h : ∃ w : Word, w.length = N ∧ sig d N w = c then h.choose else []

theorem pick_ok {d N : ℕ} {c : Cell} (hc : c ∈ cells d N) :
    (pick d N c).length = N ∧ sig d N (pick d N c) = c := by
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hc
  have he : ∃ v : Word, v.length = N ∧ sig d N v = sig d N w :=
    ⟨w,words_mem.mp hw,rfl⟩
  rw [pick, dite_eq_left he]
  exact he.choose_spec

def atom (d N : ℕ) (f : Word → ℝ) (c : Cell) :=
  avg N (fun w => if sig d N w = c then f w else 0)

theorem atom_nonneg (d N : ℕ) (f : Word → ℝ) (c : Cell) (hn : ∀ w, 0 ≤ f w) :
    0 ≤ atom d N f c := by
  rw [← avg_const N 0]
  apply avg_mono
  intro w
  split
  · exact hn w
  · exact le_rfl

theorem cell_identity (d N : ℕ) (f : Word → ℝ) (z : Cell → ℝ) :
    avg N (fun w => z (sig d N w) * f w) =
      ∑ c ∈ cells d N, z c * atom d N f c := by
  have h (c : Cell) : z c * atom d N f c =
      avg N (fun w => z c * (if sig d N w = c then f w else 0)) := by
    rw [avg_mul,atom]
  simp_rw [h]
  rw [← avg_sum N (cells d N) (fun c w => z c * (if sig d N w = c then f w else 0))]
  apply avg_eqOn
  intro w hw
  simp [mul_ite,cell_mem d hw]

theorem atom_sum (d N : ℕ) (f : Word → ℝ) :
    ∑ c ∈ cells d N, atom d N f c = avg N f := by
  simpa using (cell_identity d N f (fun _ => 1)).symm

def charge (d N H : ℕ) (ε σ F : ℝ) (s : Finset ℕ) (w : Word) : ℝ :=
  ∑ m ∈ s, exp (F*m) * mark (σ*m ≤ cover d H N ε w)

theorem charge_nonneg (d N H : ℕ) (ε σ F : ℝ) (s : Finset ℕ) (w : Word) :
    0 ≤ charge d N H ε σ F s w :=
  sum_nonneg (fun _ _ => mul_nonneg (exp_pos _).le (mark_nonneg _))

theorem charge_mean (d N H : ℕ) (ε σ F : ℝ) (s : Finset ℕ) (z : Word → ℝ) :
    avg N (fun w => |z w| * charge d N H ε σ F s w) =
      ∑ m ∈ s, exp (F*m) * avg N
        (fun w => |z w| * mark (σ*m ≤ cover d H N ε w)) := by
  let g (m : ℕ) (w : Word) := exp (F*m) * (|z w| * mark (σ*m ≤ cover d H N ε w))
  have he : (fun w => |z w| * charge d N H ε σ F s w) =
      (fun w => ∑ m ∈ s, g m w) := by
    funext w
    unfold charge g
    rw [mul_sum]
    apply sum_congr rfl
    intro m _
    ring
  rw [he,avg_sum N s g]
  exact sum_congr rfl (fun _ _ => avg_mul _ _ _)

end MathFind.Signed
end
end
