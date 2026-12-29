import Conjectures.TriangleLogSaving.Hd04.Centers
import Conjectures.TriangleLogSaving.Hd04.Growth
import Conjectures.TriangleLogSaving.Hd04.CF
import Conjectures.TriangleLogSaving.Hd04.RF

open Finset Real
noncomputable section
namespace HD04

variable {Y Z z d R W ℓ m P K L U : ℕ} {D : Finset ℕ} {ε A β δ : ℝ}

namespace Cell

/-- The two coordinates over the large primes are balanced within each inner cycle. -/
theorem balanced
    (F : Finset (Rect (Cell Y Z z D))) (x : Edge → ℝ) (n : ℕ)
    (hf : ∀ f : Edge → ℝ, (∀ q ∈ F, q.diff (fun i => (sites ℓ i).diff f) = 0) →
      (∑ e ∈ edges n, x e * f e) = 0) (t : ℕ) :
    (∑ e ∈ edges n, x e * (if e.2.1 = t then 1 else 0)) = 0 ∧
    (∑ e ∈ edges n, x e * (if e.2.2 = t then 1 else 0)) = 0 := by
  constructor
  · apply hf (fun e => if e.2.1 = t then 1 else 0)
    intro q _
    rw [Rect.diff]
    simp only [row_test, sub_zero, add_zero]
  · apply hf (fun e => if e.2.2 = t then 1 else 0)
    intro q _
    rw [Rect.diff]
    simp only [col_test, sub_zero, add_zero]

end Cell

namespace Batch

open Cell

set_option maxHeartbeats 900000 in
theorem combine (b : Batch Y Z d R ε A)
    (s : Scale Y W U P) (hW : ℓ*Z ≤ W)
    (hgap : limitJ Y β (75*W)) (hl : 1 ≤ ℓ) (hwidth : ℓ * width Z ≤ Y)
    (hm : Y^2000 ≤ m) (hm' : m ≤ 75*Z*Y^2000)
    (F : Finset (Rect (Cell Y Z b.z b.D))) (hs : F ⊆ b.G)
    (hf : ∀ q ∈ F, q.a.n = m ∧ 1 ≤ |Cell.swing ℓ q|)
    (hsize : 16*δ*((ℓ*m:ℕ):ℝ) ≤ (log Y)^2 * (F.card:ℝ)) :
    Claim β δ (ℓ*m) := by
  have hbase : Y^2000 ≤ ℓ*m := hm.trans (Nat.le_mul_of_pos_left _ hl)
  have htop : ℓ*m ≤ 75*W*Y^2000 := by
    calc
      _ ≤ ℓ*(75*Z*Y^2000) := Nat.mul_le_mul_left _ hm'
      _ = 75*(ℓ*Z)*Y^2000 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hW)
  have htop' := Cube.edge_top s htop
  have hq (q) (h : q ∈ F) := b.pattern q (hs h)
  have center_eq (q) (h : q ∈ F) (x) (hx : x ∈ q.pts) : x.n = m :=
    one_center (hq q h).2 (hf q h).1 x hx
  have hsep : Rect.Sep F := fun q h r g => b.sep q (hs h) r (hs g)
  have mem (q) (h : q ∈ F) (x) (hx : x ∈ q.pts) :
      (sites ℓ x).In (edges (ℓ*m)) := by
    rw [← center_eq _ h _ hx]
    exact sites_mem x s hW hl
  have inj (q) (h : q ∈ F) (x) (hx : x ∈ q.pts)
      (r) (hr : r ∈ F) (y) (hy : y ∈ r.pts) :
      ((sites ℓ x).a = (sites ℓ y).a ∨ (sites ℓ x).b = (sites ℓ y).b ∨
       (sites ℓ x).c = (sites ℓ y).c ∨ (sites ℓ x).e = (sites ℓ y).e) → x = y :=
    fun ho => b.inj ((hq q h).1.subset hx) ((hq r hr).1.subset hy)
      (recover_site hl ((center_eq _ h _ hx).trans (center_eq _ hr _ hy).symm) ho)
  have val (q) (h : q ∈ F) :
      1 ≤ |q.diff (fun i => (sites ℓ i).diff (reward (ℓ*m)))| := by
    rw [← (hf q h).1, gain q s.ybig b.dlow b.thin hl hwidth
      (by rw [(hf q h).1]; exact htop') (hq q h).2]
    exact (hf q h).2
  obtain ⟨x,hx,hzero,hgain⟩ := Rect.flow F (sites ℓ) (edges (ℓ*m)) (reward (ℓ*m))
    hsep mem inj val
  refine finish s.hy hbase x hx (balanced F x _ hzero) ?_
    (hsize.trans (mul_le_mul_of_nonneg_left hgain (sq_nonneg _)))
  intro i j hi hj hij
  apply hzero (probe i j)
  intro q h
  exact probe_zero q s.hy b.dlow b.thin (hq q h).2.1 (hq q h).2.2 htop' hi hj
    (hgap _ _ _ htop hij)

end Batch
end HD04
