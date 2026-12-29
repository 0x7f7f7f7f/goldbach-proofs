import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Alphabet

noncomputable section
open scoped Classical
open EIC
namespace ACG
namespace HeadIndep

variable {K : Type} [Field K] {ι : Type}

def Poly (f : K → K) : Prop :=
  ∃ p : Polynomial K, ∀ t, p.eval t = f t

theorem Poly.const (a : K) : Poly (fun _ => a) :=
  ⟨Polynomial.C a, fun _ => Polynomial.eval_C⟩

theorem Poly.affine (a b : K) : Poly (fun t => a + t * b) := by
  refine ⟨Polynomial.C a + Polynomial.X * Polynomial.C b, ?_⟩
  intro t
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]

theorem Poly.mul {f g : K → K} (hf : Poly f) (hg : Poly g) : Poly (fun t => f t * g t) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p * q, fun t => by rw [Polynomial.eval_mul, hp, hq]⟩

theorem Poly.sum (s : Finset ι) (f : ι → K → K) (h : ∀ i, Poly (f i)) :
    Poly (fun t => ∑ i ∈ s, f i t) := by
  unfold Poly at h
  choose p hp using h
  refine ⟨∑ i ∈ s, p i, fun t => ?_⟩
  rw [Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl (fun i _ => hp i t)

theorem Poly.at_zero [CharZero K] {f : K → K} (h : Poly f) (hz : ∀ t, t ≠ 0 → f t = 0) :
    f 0 = 0 := by
  obtain ⟨p, hp⟩ := h
  have hxp : Polynomial.X * p = 0 := by
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_mul, Polynomial.eval_X, hp, Polynomial.eval_zero]
    by_cases ht : t = 0
    · rw [ht, zero_mul]
    · rw [hz t ht, mul_zero]
  have h0 := (mul_eq_zero.mp hxp).resolve_left Polynomial.X_ne_zero
  rw [← hp, h0, Polynomial.eval_zero]

def curve (u v w : Space K) (t : K) : Space K := u + t • v + t ^ 2 • w

theorem curve_zero (u v w : Space K) : curve u v w 0 = u := by
  simp [curve]

theorem curve_const (u : Space K) (t : K) : curve u 0 0 t = u := by
  simp [curve]

theorem axis_poly (A : Letter) (u v w : Space K) : Poly (fun t => axis K A (curve u v w t)) := by
  refine ⟨Polynomial.C (axis K A u) + Polynomial.X * Polynomial.C (axis K A v) +
    Polynomial.X ^ 2 * Polynomial.C (axis K A w), ?_⟩
  intro t
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_pow, curve, map_add, map_smul, smul_eq_mul]

theorem prod_cons (A : Letter) (l : List Letter) (v : Space K) :
    prodV K (A :: l) v = axis K A v * prodV K l v := by
  simp [prodV]

theorem prod_scale (l : List Letter) (z : K) (v : Space K) :
    prodV K l (z • v) = z ^ l.length * prodV K l v := by
  induction l with
  | nil => simp [prodV]
  | cons A l ih =>
    rw [prod_cons, prod_cons, map_smul, smul_eq_mul, ih, List.length_cons, pow_succ]
    ring

theorem prod_poly (l : List Letter) (u v w : Space K) : Poly (fun t => prodV K l (curve u v w t)) := by
  induction l with
  | nil => simpa [prodV] using Poly.const (1 : K)
  | cons A l ih =>
    simp only [prod_cons]
    exact (axis_poly A u v w).mul ih

def family (s : Finset ι) (c : ι → K) (l : ι → List Letter) (v : Space K) : K :=
  ∑ i ∈ s, c i * prodV K (l i) v

structure Test (F : Space K → K) : Prop where
  scale : ∀ (v : Space K) (z : K), F v = 0 → F (z • v) = 0
  along : ∀ u v w, Poly (fun t => F (curve u v w t))

theorem test_family (s : Finset ι) (c : ι → K) (l : ι → List Letter) {m : ℕ}
    (hlen : ∀ i ∈ s, (l i).length = m) : Test (family s c l) where
  scale := by
    intro v z h
    have he : family s c l (z • v) = z ^ m * family s c l v := by
      unfold family
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [prod_scale, hlen i hi]
      ring
    rw [he, h, mul_zero]
  along := by
    intro u v w
    exact Poly.sum s (fun i t => c i * prodV K (l i) (curve u v w t))
      (fun i => (Poly.const (c i)).mul (prod_poly (l i) u v w))

end HeadIndep
end ACG
