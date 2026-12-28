import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrbitStageScale
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrbitRackEnergy
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchFrontInput
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrbitOrthogonal

/-! Conjugation and finite summation for the two packets. -/
namespace AdjacentPair.Projective.Stage
open Finset Filter
open scoped Classical Topology
noncomputable section

open MeasureTheory Long

theorem pairing_sum_first {ι : Type*} {q : ℕ} {f : ι → Signal} {g : Signal}
    (I : Finset ι) (hf : ∀ i ∈ I, Seed (f i)) (hg : Seed g) :
    pairing q (∑ i ∈ I, f i) g = ∑ i ∈ I, pairing q (f i) g := by
  simp only [pairing,Finset.sum_apply,sum_mul]
  exact integral_finsetSum _ (fun i hi => ((hf i hi).mul_mild (hg.conj.fold_mild q)).integrable)

theorem pairing_sum_last {ι : Type*} {q : ℕ} {f : Signal} {g : ι → Signal}
    (I : Finset ι) (hf : Seed f) (hg : ∀ i ∈ I, Seed (g i)) :
    pairing q f (∑ i ∈ I, g i) = ∑ i ∈ I, pairing q f (g i) := by
  rw [pairing_star hf (seed_sum I hg),pairing_sum_first I hg hf,star_sum]
  exact sum_congr rfl fun i hi => (pairing_star hf (hg i hi) q).symm

theorem pairing_conjugate (q : ℕ) (f g : Signal) :
    pairing q (fun x => star (f x)) (fun x => star (g x)) = star (pairing q f g) := by
  rw [pairing,pairing,Complex.star_def,← integral_conj]
  simp only [← Complex.star_def,fold_star,star_mul,star_star,mul_comm]

theorem negative_note (n : ℤ) (c : ℂ) (f : Signal) :
    note (-n) (fun x => star (c*f x)) =
      star c • (fun x => star (note n f x)) := by
  funext x
  by_cases hx : Strip x
  · simp only [note,trim_on hx,tune,Pi.smul_apply,smul_eq_mul,
      Int.cast_neg,neg_mul,star_mul,wave_star]
    ring
  · simp only [note,trim_off hx,Pi.smul_apply,star_zero,smul_zero]

theorem negative_head (t : Stage) (g : Rule) (b : TripleKey) (f : ℕ) :
    note (-(f:ℤ)) (t.headSignal g b (-(f:ℤ))) =
      star (t.ω f) • (fun x => star (note f (firstWave g t.r f b) x)) := by
  have he : t.headSignal g b (-(f:ℤ)) =
      fun x => star (t.ω f * firstWave g t.r f b x) := by
    funext x
    simp only [headSignal,Int.natAbs_neg,Int.natAbs_natCast,neg_neg]
  rw [he,negative_note]

theorem negative_rear (t : Stage) (g : Rule) (b : TripleKey) (q : Duo) (n : ℤ) :
    note (-n) (t.rearSignal g b q (-n)) =
      (fun x => star (note n (lastWave g t.s (t.ψ q) n b) x)) := by
  unfold rearSignal
  simpa only [neg_neg,one_mul,star_one,one_smul] using
    negative_note n 1 (lastWave g t.s (t.ψ q) n b)

theorem head_as_sum (t : Stage) (g : Rule) (b : TripleKey) (q : Duo) :
    t.head g b q = ∑ f ∈ t.terms q, note (-(f:ℤ)) (t.headSignal g b (-(f:ℤ))) := by
  unfold head packet headSet negatives
  rw [sum_image]
  intro f _ n _ he
  change -(f:ℤ) = -(n:ℤ) at he
  omega

def assemblyIndex (t : Stage) (q : Duo) (m : ℕ) (p : ℤ × ℤ) : ℤ :=
  (m:ℤ)*t.index q p.1 p.2

def kernelPiece (t : Stage) (g : Rule) (b : TripleKey) (q : Duo)
    (f m : ℕ) (p : ℤ × ℤ) : ℂ :=
  pairing (q.1*q.2) (note f (firstWave g t.r f b))
    (note (t.assemblyIndex q m p) (lastWave g t.s (t.ψ q) (t.assemblyIndex q m p) b))

def kernelSum (t : Stage) (g : Rule) (q : Duo) (f m : ℕ) (p : ℤ × ℤ) : ℂ :=
  ∑ b ∈ g.triples, t.kernelPiece g b q f m p

def mixedCell (t : Stage) (q : Duo) (F : ℕ → ℕ → ℤ × ℤ → ℂ) (f m : ℕ) :=
  ∑ p ∈ t.rowsAt q, t.atWeight q p.1 p.2 * F f m p

def assembled (t : Stage) (q : Duo) (F : ℕ → ℕ → ℤ × ℤ → ℂ) :=
  ∑ f ∈ t.terms q, t.ω f * ∑ m ∈ t.I, t.a m * t.mixedCell q F f m

theorem pairing_single (t : Stage) (g : Rule) (b : TripleKey) (q : Duo)
    (f m : ℕ) (p : ℤ × ℤ) :
    pairing (q.1*q.2) (note (-(f:ℤ)) (t.headSignal g b (-(f:ℤ))))
      (t.rearAt g b q m p.1 p.2) =
    star (t.ω f * (t.a m * (t.atWeight q p.1 p.2 * t.kernelPiece g b q f m p))) := by
  rw [negative_head,rearAt,negative_rear,pairing_scale,pairing_conjugate]
  simp only [kernelPiece,assemblyIndex,star_mul]
  ring

variable {t : Stage} {X A ρ Z B ε : ℝ} {k : ℕ} {g : Rule} {q : Duo}

theorem pairing_head_rear (ht : t.Valid X A ρ Z k) (hg : KernelRule g A B ε k)
    (hq : q ∈ t.pairs) {b : TripleKey} (hb : b ∈ g.triples) :
    pairing (q.1*q.2) (t.head g b q) (t.rear g b q) =
      star (t.assembled q (t.kernelPiece g b q)) := by
  let F := fun f : ℕ => note (-(f:ℤ)) (t.headSignal g b (-(f:ℤ)))
  let G := fun (m : ℕ) (p : ℤ × ℤ) => t.rearAt g b q m p.1 p.2
  have hf (f : ℕ) (_ : f ∈ t.terms q) : Seed (F f) :=
    (front_term (t := t) ht.rp hg hb _).note _
  have hr (m : ℕ) (p : ℤ × ℤ) (_ : p ∈ t.rowsAt q) : Seed (G m p) :=
    ((rear_support ht ht.sp hg hb hq _).note _).smul _
  have hr' (m : ℕ) (_ : m ∈ t.I) : Seed (∑ p ∈ t.rowsAt q, G m p) :=
    seed_sum _ (hr m)
  rw [head_as_sum,pairing_sum_first (t.terms q) hf (rear_seed ht ht.sp hg hb hq)]
  simp only [assembled,mixedCell,mul_sum,star_sum]
  refine sum_congr rfl fun f hf' => ?_
  rw [rear,pairing_sum_last t.I (hf _ hf') hr']
  refine sum_congr rfl fun m _ => ?_
  rw [pairing_sum_last (t.rowsAt q) (hf _ hf') (hr m)]
  exact sum_congr rfl fun p _ => pairing_single t g b q f m p

theorem kernel_pairings (ht : t.Valid X A ρ Z k) (hg : KernelRule g A B ε k)
    (hq : q ∈ t.pairs) :
    (∑ b ∈ g.triples, pairing (q.1*q.2) (t.head g b q) (t.rear g b q)) =
      star (t.assembled q (t.kernelSum g q)) := by
  have he : t.assembled q (t.kernelSum g q) =
      ∑ b ∈ g.triples, t.assembled q (t.kernelPiece g b q) := by
    simp only [assembled,mixedCell,kernelSum,mul_sum]
    rw [sum_comm (s := g.triples)]
    refine sum_congr rfl fun f _ => ?_
    rw [sum_comm (s := g.triples)]
    refine sum_congr rfl fun m _ => ?_
    rw [sum_comm (s := g.triples)]
  rw [he,star_sum]
  exact sum_congr rfl fun _ hb => pairing_head_rear ht hg hq hb

end
end AdjacentPair.Projective.Stage
