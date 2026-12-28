import Conjectures.TriangleLogSaving.Rv02.Phase
import Conjectures.TriangleLogSaving.Rv03.Mixed

noncomputable section
namespace TriangleRv02
open PrimeRows Finset TriangleRv03

structure Pivot (K p : ℕ) : Prop where
  large : 1000 ≤ K
  prime : p.Prime
  low : p^2 ≤ K

variable {K p q n : ℕ} {d e : ℕ → ℝ} {a b c f : Ph K}

def Member (p : ℕ) (d : ℕ → ℝ) (a : Ph K) : Prop :=
  (∃ q e, q^2 ≤ K ∧ a = usual q e) ∧
  ∀ x n, n ∈ Icc 1 K → ¬p ∣ n → a x n = usual p d x n

def Flat (a b c f : Ph K) : Prop :=
  ∀ (x : X K) (θ z : ℂ) (n : ℕ), n ∈ Icc 1 K →
    sigAtom n (a x n) θ z + sigAtom n (f x n) θ z =
    sigAtom n (b x n) θ z + sigAtom n (c x n) θ z

def FourBound (p : ℕ) (A : Ph K → ℝ) (M : ℝ) : Prop :=
  ∀ (d : ℕ → ℝ) (a b c f : Ph K), Member p d a → Member p d b → Member p d c →
    Member p d f → Flat a b c f → |rect (A a) (A b) (A c) (A f)| ≤ M

def Matching (K p : ℕ) (d e : ℕ → ℝ) : Prop :=
  ∀ n ∈ Icc 1 K, ¬p ∣ n → e n = d n

lemma Matching.base (K p : ℕ) (d : ℕ → ℝ) : Matching K p d d := fun _ _ _ => rfl

lemma Matching.turn (h : Matching K p d e) (r : ℝ) :
    Matching K p d (newTurn p r e) := by
  intro n hn hd
  simp [newTurn, Nat.factorization_eq_zero_of_not_dvd hd, h n hn hd]

lemma Pivot.current (h : Pivot K p) (hc : Matching K p d e) :
    Member p d (usual (K:=K) p e) := by
  refine ⟨⟨p,e,h.low,rfl⟩,fun x n hn hd => ?_⟩
  simp only [usual,Pi.add_apply,hc n hn hd]

lemma Pivot.former (h : Pivot K p) (hc : Matching K p d e) :
    Member p d (usual (K:=K) (p-1) e) := by
  refine ⟨⟨p-1,e,(Nat.pow_le_pow_left (Nat.sub_le p 1) 2).trans h.low,rfl⟩,
    fun x n hn hd => ?_⟩
  simp only [usual,Pi.add_apply,hc n hn hd,agree h.prime hd x]

lemma atom_neg (n : ℕ) (a : ℝ) (θ z : ℂ) :
    sigAtom n (a + Real.pi) θ z = -sigAtom n a θ z := by
  unfold sigAtom
  rw [Complex.ofReal_add, show θ + ((a:ℂ) + (Real.pi:ℂ)) - z*(Real.log n:ℂ) =
      θ + (a:ℂ) - z*(Real.log n:ℂ) + Real.pi by ring, Complex.cos_add_pi]
  ring

lemma Flat.sum (hs : Flat a b c f) (x : X K) (θ z : ℂ) :
    sig K (a x) θ z + sig K (f x) θ z = sig K (b x) θ z + sig K (c x) θ z := by
  rw [sig,sig,sig,sig,← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl (hs x θ z)

lemma flat_last (h : Pivot K p) (d : ℕ → ℝ) :
    Flat (usual (K:=K) p d) (usual (p-1) d) (usual (p-1) (oldTurn p d))
      (usual p (oldTurn p d)) := by
  intro x θ z n hn
  by_cases hd : p ∣ n
  · simp only [usual,Pi.add_apply,oldTurn,ite_eq_left hd,← add_assoc,atom_neg]
    ring
  · simp only [usual,Pi.add_apply,agree h.prime hd x]

def stage (p j : ℕ) (d : ℕ → ℝ) : ℕ → ℝ :=
  fun n => if 0 < n.factorization p ∧ n.factorization p ≤ j then d n + Real.pi else d n

lemma stage_start (p : ℕ) (d : ℕ → ℝ) : stage p 0 d = d := by
  funext n
  rw [stage,ite_eq_right (by omega : ¬(0 < n.factorization p ∧ n.factorization p ≤ 0))]

lemma stage_match (K p j : ℕ) (d : ℕ → ℝ) : Matching K p d (stage p j d) := by
  intro n hn hd
  simp [stage,Nat.factorization_eq_zero_of_not_dvd hd]

lemma stage_stop (hp : p.Prime) (d : ℕ → ℝ) {j : ℕ} (hn : 0 < n)
    (hj : n.factorization p ≤ j) : stage p j d n = oldTurn p d n := by
  simp only [stage,oldTurn,hj,and_true,Nat.pos_iff_ne_zero, vf hp hn]

def amount (j : ℕ) : ℝ := 1 / (2 * ((j:ℝ) + 1))

lemma turn_active {j : ℕ} (hj : n.factorization p = j+1) (d : ℕ → ℝ) :
    newTurn p (amount j) d n = d n + Real.pi := by
  rw [newTurn,hj,amount,Nat.cast_add,Nat.cast_one]
  have ht : (0:ℝ) < (j:ℝ) + 1 := by positivity
  field_simp

lemma flat_stage (K p j : ℕ) (d : ℕ → ℝ) :
    Flat (usual (K:=K) p (stage p j d)) (usual p (stage p (j+1) d))
      (usual p (newTurn p (amount j) (stage p (j+1) d)))
      (usual p (newTurn p (amount j) (stage p j d))) := by
  intro x θ z n hn
  by_cases hj : n.factorization p = j+1
  · simp only [usual,Pi.add_apply,turn_active hj,← add_assoc,atom_neg]
    ring
  · have he : stage p (j+1) d n = stage p j d n := by
      unfold stage
      simp only [show n.factorization p ≤ j+1 ↔ n.factorization p ≤ j by omega]
    simp only [usual,Pi.add_apply,newTurn,he]

structure SameLaw (p : ℕ) (A : Ph K → ℝ) : Prop where
  prev : ∀ d, A (usual (p-1) (oldTurn p d)) = A (usual (p-1) d)
  next : ∀ d r, A (usual p (newTurn p r d)) = A (usual p d)
  cong : ∀ d e, (∀ n ∈ Icc 1 K, d n = e n) → A (usual p d) = A (usual p e)

variable {A : Ph K → ℝ} {M : ℝ}

lemma stage_bound (hp : Pivot K p) (hA : SameLaw p A) (hM : FourBound p A M)
    (d : ℕ → ℝ) (j : ℕ) :
    2 * |A (usual p (stage p j d)) - A (usual p (stage p (j+1) d))| ≤ M := by
  have hm := stage_match K p j d
  have hn := stage_match K p (j+1) d
  have hu := hM d _ _ _ _ (hp.current hm) (hp.current hn)
    (hp.current (hn.turn (amount j))) (hp.current (hm.turn (amount j))) (flat_stage K p j d)
  rw [hA.next,hA.next,rect,← two_mul,← two_mul,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hu
  exact hu

lemma sum_stages (hp : Pivot K p) (hA : SameLaw p A) (hM : FourBound p A M)
    (d : ℕ → ℝ) (j : ℕ) :
    2 * |A (usual p d) - A (usual p (stage p j d))| ≤ j * M := by
  induction j with
  | zero => simp [stage_start]
  | succ j ih =>
    have hi := abs_sub_le (A (usual p d)) (A (usual p (stage p j d)))
      (A (usual p (stage p (j+1) d)))
    rw [Nat.cast_succ]
    linarith only [hi,ih,stage_bound hp hA hM d j]

lemma switch_bound (hp : Pivot K p) (hA : SameLaw p A) (hM : FourBound p A M)
    (d : ℕ → ℝ) (j : ℕ) (hj : ∀ n ∈ Icc 1 K, n.factorization p ≤ j) :
    2 * |A (usual p d) - A (usual (p-1) d)| ≤ ((j:ℝ)+1) * M := by
  have h₀ := Matching.base K p d
  have h₁ : Matching K p d (oldTurn p d) := by
    intro n hn hd
    simp [oldTurn,hd]
  have hx := hM d _ _ _ _ (hp.current h₀) (hp.former h₀) (hp.former h₁)
    (hp.current h₁) (flat_last hp d)
  rw [rect,hA.prev] at hx
  have hs := sum_stages hp hA hM d j
  rw [hA.cong (stage p j d) (oldTurn p d)
    (fun n hn => stage_stop hp.prime d (mem_Icc.mp hn).1 (hj n hn))] at hs
  obtain ⟨he,hf⟩ := abs_le.mp hx
  have hy := abs_le.mp (show |A (usual p d) - A (usual p (oldTurn p d))| ≤ j*M/2 by
    linarith only [hs])
  rw [← abs_of_pos (show (0:ℝ) < 2 by norm_num),← abs_mul]
  exact abs_le.mpr ⟨by linarith only [he,hy.1,hy.2], by linarith only [hf,hy.1,hy.2]⟩

end TriangleRv02
end
