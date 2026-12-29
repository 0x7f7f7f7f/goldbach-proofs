import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.Common
import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.ConicDefs

noncomputable section
open scoped Classical
namespace EMF
namespace Conic

variable {A : Type} [CommRing A]

private structure First (I : Ideal A) (u p v : A) : Prop where
  linear : p ∈ I
  error : v - (u + p) ∈ I ^ 2

variable {I : Ideal A} {u v p f g t : A}

private theorem atom (u : A) (hp : p ∈ I) : First I u p (u + p) :=
  ⟨hp, by simp⟩

private theorem First.adjust (h : First I u p v) (he : p = t) : First I u t v :=
  he ▸ h

private theorem First.diff (h : First I u p v) : v - u ∈ I := by
  have hr : v - (u + p) ∈ I := Ideal.pow_le_self (by decide : 2 ≠ 0) h.error
  simpa only [sub_add_eq_sub_sub, sub_add_cancel] using I.add_mem hr h.linear

private theorem First.add (h : First I u p v) (k : First I f t g) :
    First I (u + f) (p + t) (v + g) := by
  refine ⟨I.add_mem h.linear k.linear, ?_⟩
  rw [show v + g - (u + f + (p + t)) = (v - (u + p)) + (g - (f + t)) by ring]
  exact (I ^ 2).add_mem h.error k.error

private theorem First.neg (h : First I u p v) : First I (-u) (-p) (-v) := by
  refine ⟨I.neg_mem h.linear, ?_⟩
  rw [show -v - (-u + -p) = -(v - (u + p)) by ring]
  exact (I ^ 2).neg_mem h.error

private theorem First.sub (h : First I u p v) (k : First I f t g) :
    First I (u - f) (p - t) (v - g) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

private theorem First.mul (h : First I u p v) (k : First I f t g) :
    First I (u * f) (p * f + u * t) (v * g) := by
  refine ⟨I.add_mem (I.mul_mem_right f h.linear) (I.mul_mem_left u k.linear), ?_⟩
  have hcross : (v - u) * (g - f) ∈ I ^ 2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul h.diff k.diff
  rw [show v * g - (u * f + (p * f + u * t)) =
      (v - (u + p)) * f + u * (g - (f + t)) + (v - u) * (g - f) by ring]
  exact (I ^ 2).add_mem ((I ^ 2).add_mem ((I ^ 2).mul_mem_right f h.error)
    ((I ^ 2).mul_mem_left u k.error)) hcross

private theorem firstSum {ι : Type} [Fintype ι] {x a y : ι → A}
    (h : ∀ i, First I (x i) (a i) (y i)) :
    First I (∑ i, x i) (∑ i, a i) (∑ i, y i) := by
  refine ⟨I.sum_mem fun i _ => (h i).linear, ?_⟩
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact (I ^ 2).sum_mem fun i _ => (h i).error

variable {a b : T → A}

private theorem firstPair (x y : T → A) (ha : ∀ i, a i ∈ I) (hb : ∀ i, b i ∈ I) :
    First I (pair x y) (pair a y + pair x b) (pair (x + a) (y + b)) := by
  unfold pair
  rw [← Finset.sum_add_distrib]
  apply firstSum
  intro i
  exact (atom _ (ha i.castSucc)).mul (atom _ (hb i.castSucc))

private theorem qf_mem (ha : ∀ i, a i ∈ I) (i : H) : qf a i ∈ I ^ 2 := by
  rw [pow_two]
  fin_cases i <;> simp [qf, neg_mul] <;>
    repeat' first
      | apply Ideal.add_mem
      | apply Ideal.sub_mem
      | apply Submodule.neg_mem
      | exact Ideal.mul_mem_mul (ha _) (ha _)

private theorem qpol_mem {J : Ideal A} (ha : ∀ i, a i ∈ I) (hb : ∀ i, b i ∈ J)
    (i : H) : qpol a b i ∈ J * I := by
  fin_cases i <;> simp [qpol, neg_mul] <;>
    repeat' first
      | apply Ideal.add_mem
      | apply Ideal.sub_mem
      | apply Submodule.neg_mem
      | exact Ideal.mul_mem_mul (hb _) (ha _)

private theorem firstQf (x : T → A) (ha : ∀ i, a i ∈ I) (i : H) :
    First I (qf x i) (qpol x a i) (qf (x + a) i) := by
  refine ⟨Ideal.mul_le_left (qpol_mem (I := ⊤) (a := x) (fun _ => Submodule.mem_top) ha i), ?_⟩
  have he : qf (x + a) i - (qf x i + qpol x a i) = qf a i := by
    fin_cases i <;> simp [qf, qpol] <;> ring
  rw [he]
  exact qf_mem ha i

private theorem firstQpol (x y : T → A) (ha : ∀ i, a i ∈ I) (hb : ∀ i, b i ∈ I) (i : H) :
    First I (qpol x y i) (qpol a y i + qpol x b i) (qpol (x + a) (y + b) i) := by
  refine ⟨I.add_mem ?_ ?_, ?_⟩
  · exact Ideal.mul_le_right (qpol_mem (J := ⊤) (b := y) ha (fun _ => Submodule.mem_top) i)
  · exact Ideal.mul_le_left (qpol_mem (I := ⊤) (a := x) (fun _ => Submodule.mem_top) hb i)
  · have he : qpol (x + a) (y + b) i - (qpol x y i + (qpol a y i + qpol x b i)) =
        qpol a b i := by
      fin_cases i <;> simp [qpol] <;> ring
    rw [he, pow_two]
    exact qpol_mem ha hb i

private theorem gl_eq (x : T → A) : gl x = G x (qf x) := by
  funext i
  fin_cases i <;> simp [G, gl, qf] <;> ring

private theorem firstGl (x : T → A) (ha : ∀ i, a i ∈ I) (i : T) :
    First I (gl x i) (G a (qpol x a) i) (gl (x + a) i) := by
  rw [gl_eq, gl_eq]
  have h (j : T) := atom (x j) (ha j)
  have u := firstQf x ha
  fin_cases i
  · exact h 1
  · exact h 2
  · exact (h 3).neg.sub (h 4)
  · exact (h 5).neg.sub (h 6)
  · exact (h 6).neg
  · exact (h 7).neg
  · exact (h 7).neg.sub (h 8)
  · exact (h 10).neg
  · exact (h 10).neg.sub (h 9)
  · exact (u 0).sub (h 11)
  · exact (h 11).neg.sub (h 12)
  · exact (u 1).sub (h 13)
  · exact (h 13).neg
  · exact (u 2).add (h 14)
  · exact (u 3).add (h 15)
  · exact (h 16).add (u 5)
  · exact h 0

private theorem firstL (x y : T → A) (ha : ∀ i, a i ∈ I) (hb : ∀ i, b i ∈ I) :
    First I (chartL x y) ((∑ i, G a (qpol x a) i * y i) + chartL x b)
      (chartL (x + a) (y + b)) := by
  unfold chartL
  rw [← Finset.sum_add_distrib]
  apply firstSum
  intro i
  exact (firstGl x ha i).mul (atom (y i) (hb i))

private def coef (m : L → A) (x : T → A) (i : H) : A :=
  m (deep i) + qpol x (lb m) i + m (e 6) * qf x i

private def coefX (m : L → A) (x a : T → A) (i : H) : A :=
  qpol a (lb m) i + m (e 6) * qpol x a i

variable {w : L → A}

private theorem firstDeep (m : L → A) (x y : T → A)
    (hw : ∀ r, w r ∈ I) (ha : ∀ i, a i ∈ I) (hb : ∀ i, b i ∈ I) :
    First I (∑ i : H, coef m x i * qf y i)
      ((∑ i : H, coef w x i * qf y i) + (∑ i : H, coefX m x a i * qf y i) +
        ∑ i : H, coef m x i * qpol y b i)
      (∑ i : H, coef (m + w) (x + a) i * qf (y + b) i) := by
  have hw' : ∀ i, lb w i ∈ I := fun i => hw (rootY i)
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply firstSum
  intro i
  have hc : First I (coef m x i) (coef w x i + coefX m x a i) (coef (m + w) (x + a) i) := by
    have h₁ := (atom (m (deep i)) (hw (deep i))).add (firstQpol x (lb m) ha hw' i)
    have h₂ := (atom (m (e 6)) (hw (e 6))).mul (firstQf x ha i)
    refine (h₁.add h₂).adjust ?_
    unfold coef coefX
    ring
  refine (hc.mul (firstQf y hb i)).adjust ?_
  rw [add_mul]

theorem perturb (I : Ideal A) (m w : L → A) (x y a b : T → A)
    (hw : ∀ r, w r ∈ I) (ha : ∀ i, a i ∈ I) (hb : ∀ i, b i ∈ I) :
    chart (m + w) (x + a) (y + b) -
      (chart m x y + chartQ w x y + dx m x y a + dy m x y b) ∈ I ^ 2 := by
  have hw' : ∀ i, lb w i ∈ I := fun i => hw (rootY i)
  have h₁ := (atom (y 16) (hb 16)).sub (firstPair x y ha hb)
  have h₂ := (firstPair (lb m) y hw' hb).add
    ((atom (m (e 6)) (hw (e 6))).mul (atom (y 16) (hb 16)))
  have ht := (firstL x y ha hb).add ((h₁.mul h₂).add (firstDeep m x y hw ha hb))
  have he : First I (chart m x y) (chartQ w x y + dx m x y a + dy m x y b)
      (chart (m + w) (x + a) (y + b)) := by
    refine ht.adjust ?_
    unfold chartQ dx dy coef coefX
    ring
  simpa only [add_assoc] using he.error

end Conic
end EMF
