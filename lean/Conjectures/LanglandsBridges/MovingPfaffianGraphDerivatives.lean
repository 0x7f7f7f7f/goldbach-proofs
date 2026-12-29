import Mathlib

section
namespace Graph57
abbrev V (R : Type) := Fin 14 → R
abbrev A (R : Type) := Matrix (Fin 14) (Fin 14) R

variable {R : Type} [CommRing R]

def e (i : Fin 14) : V R := fun j => if j = i then 1 else 0
def n (i : Fin 12) : V R := e ⟨i.val+2, by omega⟩
def N (x : V R) : Prop := x 0 = 0 ∧ x 1 = 0
def wedge (x y : V R) : A R := Matrix.of fun i j => x i * y j - x j * y i
def base (x y : V R) : R :=
  (∑ i : Fin 5, wedge x y ⟨i.val+2, by omega⟩ ⟨i.val+8, by omega⟩) + 2 * wedge x y 7 13
def W (f : A R → Module.Dual R (A R)) (u : A R) (x y : V R) : R := f u (wedge x y)
def graph (z : R) (p : V R × V R) : A R := z • wedge (e 0 + p.1) (e 1 + p.2)
def sol (f : A R → Module.Dual R (A R)) (z : R) (p : V R × V R) : Prop :=
  N p.1 ∧ N p.2 ∧ ∀ i, W f (graph z p) (e 0+p.1) (n i) = 0 ∧
    W f (graph z p) (e 1+p.2) (n i) = 0
def big (f : A R → Module.Dual R (A R)) (u : A R) : A R :=
  Matrix.of fun i j => W f u (e i) (e j)
def small (f : A R → Module.Dual R (A R)) (u : A R) : Matrix (Fin 12) (Fin 12) R :=
  Matrix.of fun i j => W f u (n i) (n j)

abbrev P (r : ℕ) := Equiv.Perm (Fin (2*r))
def a {r : ℕ} (i : Fin r) : Fin (2*r) := ⟨2*i.val, by omega⟩
def b {r : ℕ} (i : Fin r) : Fin (2*r) := ⟨2*i.val+1, by omega⟩
def good {r : ℕ} (σ : P r) : Prop := (∀ i, σ (a i) < σ (b i)) ∧ StrictMono (σ ∘ a)

noncomputable def pf (r : ℕ) (D : Matrix (Fin (2*r)) (Fin (2*r)) R) : R := by
  classical
  exact ∑ σ : P r, if good σ then ((Equiv.Perm.sign σ : ℤ) : R) *
    ∏ i, D (σ (a i)) (σ (b i)) else 0

end Graph57
end

section
namespace Graph57

variable {R : Type} [CommRing R] (c : R) (hc : 2*c = 1)

private lemma base_coords (x y : V R) :
    base x y = (x 2 * y 8 - x 8 * y 2) +
      ((x 3 * y 9 - x 9 * y 3) +
      ((x 4 * y 10 - x 10 * y 4) +
      ((x 5 * y 11 - x 11 * y 5) +
       (x 6 * y 12 - x 12 * y 6)))) + 2 * (x 7 * y 13 - x 13 * y 7) := by
  simp only [base, wedge, Matrix.of_apply, Fin.sum_univ_succ, Finset.univ_eq_empty,
    Finset.sum_empty, add_zero]
  rfl

private lemma base_n (x : V R) (i : Fin 12) :
    base x (n i) = ![-x 8,-x 9,-x 10,-x 11,-x 12,-(2*x 13),
      x 2,x 3,x 4,x 5,x 6,2*x 7] i := by
  rw [base_coords]
  fin_cases i <;> simp [n, e, Fin.ext_iff]

private def liftVec (y : Fin 12 → R) : V R :=
  ![0,0,y 6,y 7,y 8,y 9,y 10,c*y 11,-y 0,-y 1,-y 2,-y 3,-y 4,-(c*y 5)]

private def liftLin : (Fin 12 → R) →ₗ[R] V R where
  toFun := liftVec c
  map_add' x y := by
    funext i
    fin_cases i <;> simp [liftVec, mul_add, add_comm]
  map_smul' a x := by
    funext i
    fin_cases i <;> simp [liftVec, mul_left_comm]

include hc in
private theorem recover (x : V R) :
    liftLin c (fun i => base x (n i)) = x - (x 0 • e 0 + x 1 • e 1) := by
  have hc' : c*2 = 1 := by rw [mul_comm, hc]
  funext i
  change liftVec c (fun j => base x (n j)) i = _
  fin_cases i <;> simp [liftVec, base_n, e, ← mul_assoc, hc']

include hc in
theorem radical : ∀ x : V R, ((∀ y, base x y = 0) ↔ ∃ a b : R, x = a • e 0 + b • e 1) := by
  intro x
  constructor
  · intro h
    refine ⟨x 0, x 1, sub_eq_zero.mp ?_⟩
    rw [← recover c hc, show (fun i => base x (n i)) = 0 from funext (fun i => h (n i)), map_zero]
  · rintro ⟨a,b,rfl⟩ y
    simp [base_coords, e]

include hc in
theorem model : ∃ L : (Fin 12 → R) →ₗ[R] V R, (∀ y, N (L y)) ∧
    (∀ y i, base (L y) (n i) = y i) ∧
    (∀ x, N x → L (fun i => base x (n i)) = x) := by
  refine ⟨liftLin c, fun _ => ⟨rfl,rfl⟩, ?_, ?_⟩
  · intro y i
    change base (liftVec c y) (n i) = y i
    rw [base_n]
    fin_cases i <;> simp [liftVec, ← mul_assoc, hc]
  · intro x hx
    rw [recover c hc, hx.1, hx.2, zero_smul, zero_smul, add_zero, sub_zero]

end Graph57
end

section
namespace Graph57

variable {R : Type} [CommRing R]

namespace Fix

private theorem graph_mem {z : R} {J : Ideal R} (hz : z ∈ J) (p : V R × V R)
    (i j : Fin 14) : graph z p i j ∈ J := by
  rw [graph, Matrix.smul_apply, smul_eq_mul]
  exact J.mul_mem_right _ hz

private theorem all_mod (f : A R → Module.Dual R (A R)) (z : R)
    (J : Ideal R) (hz : z ∈ J)
    (h0 : ∀ i j, big f 0 i j - base (e i) (e j) ∈ J)
    (hcont : ∀ (l : ℕ) (u v : A R), (∀ i j, u i j ∈ J ∧ v i j ∈ J) →
      (∀ i j, u i j - v i j ∈ J^l) → ∀ i j, big f u i j - big f v i j ∈ J^l)
    (p : V R × V R) (i j : Fin 14) : big f (graph z p) i j - base (e i) (e j) ∈ J := by
  have h := hcont 1 (graph z p) 0 (fun a b => ⟨graph_mem hz p a b, J.zero_mem⟩)
    (fun a b => by simpa using graph_mem hz p a b) i j
  rw [pow_one] at h
  simpa using J.add_mem h (h0 i j)

end Fix

theorem mod_base (f : A R → Module.Dual R (A R)) (z : R)
    (J : Ideal R) (hz : z ∈ J)
    (h0 : ∀ i j, big f 0 i j - base (e i) (e j) ∈ J)
    (hcont : ∀ (l : ℕ) (u v : A R), (∀ i j, u i j ∈ J ∧ v i j ∈ J) →
      (∀ i j, u i j - v i j ∈ J^l) → ∀ i j, big f u i j - big f v i j ∈ J^l)
    (p : V R × V R) : ∀ i j, small f (graph z p) i j - base (n i) (n j) ∈ J :=
  fun i j => Fix.all_mod f z J hz h0 hcont p ⟨i.val+2, by omega⟩ ⟨j.val+2, by omega⟩

namespace Fix

private def close (I : Ideal R) (p q : V R × V R) : Prop :=
  ∀ i, p.1 i - q.1 i ∈ I ∧ p.2 i - q.2 i ∈ I

private theorem graph_close {I : Ideal R} {p q : V R × V R} (hp : close I p q)
    {z : R} {J : Ideal R} (hz : z ∈ J) (i j : Fin 14) :
    graph z p i j - graph z q i j ∈ I * J := by
  have prod (a b : Fin 14) :
      (e 0 a + p.1 a) * (e 1 b + p.2 b) - (e 0 a + q.1 a) * (e 1 b + q.2 b) ∈ I := by
    rw [show (e 0 a + p.1 a) * (e 1 b + p.2 b) - (e 0 a + q.1 a) * (e 1 b + q.2 b) =
      (p.1 a - q.1 a) * (e 1 b + p.2 b) + (e 0 a + q.1 a) * (p.2 b - q.2 b) by ring]
    exact I.add_mem (I.mul_mem_right _ (hp a).1) (I.mul_mem_left _ (hp b).2)
  simp only [graph, Matrix.smul_apply, smul_eq_mul, ← mul_sub]
  apply Ideal.mul_mem_mul_rev _ hz
  simp only [wedge, Matrix.of_apply, Pi.add_apply]
  rw [sub_sub_sub_comm]
  exact I.sub_mem (prod i j) (prod j i)

private theorem nilpotent_fix (J : Ideal R) (hnil : ∃ l : ℕ, J^l = ⊥)
    (T : V R × V R → V R × V R)
    (hT : ∀ (l : ℕ) (p q : V R × V R), close (J^l) p q → close (J^(l+1)) (T p) (T q)) :
    ∃! p, T p = p := by
  have hiter (p q : V R × V R) (m : ℕ) : close (J^m) (T^[m] p) (T^[m] q) := by
    induction m with
    | zero => simp [close, Ideal.one_eq_top]
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hT m _ _ ih
  obtain ⟨l, hl⟩ := hnil
  have hc (p q : V R × V R) : T^[l] p = T^[l] q := by
    have h := hiter p q l
    rw [hl] at h
    exact Prod.ext (funext fun i => sub_eq_zero.mp (Ideal.mem_bot.mp (h i).1))
      (funext fun i => sub_eq_zero.mp (Ideal.mem_bot.mp (h i).2))
  refine ⟨T^[l] 0, ?_, fun p hp => (Function.iterate_fixed hp l).symm.trans (hc p 0)⟩
  change T (T^[l] 0) = T^[l] 0
  rw [← Function.iterate_succ_apply' T l, Function.iterate_succ_apply]
  exact hc _ _

private theorem map_ideal (L : (Fin 12 → R) →ₗ[R] V R) {I : Ideal R}
    {y : Fin 12 → R} (h : ∀ j, y j ∈ I) (i : Fin 14) : L y i ∈ I := by
  have he : y = ∑ j : Fin 12, y j • (Pi.single j 1 : Fin 12 → R) := by
    funext a
    simp [Finset.sum_apply, Pi.single_apply]
  rw [he, map_sum, Finset.sum_apply]
  refine I.sum_mem fun j _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul]
  exact I.mul_mem_right _ (h j)

private def base_map : Module.Dual R (A R) where
  toFun u := (∑ i : Fin 5, u ⟨i.val+2, by omega⟩ ⟨i.val+8, by omega⟩) + 2 * u 7 13
  map_add' u v := by simp only [Matrix.add_apply, Finset.sum_add_distrib, mul_add]; ring
  map_smul' a u := by
    simp only [Matrix.smul_apply, RingHom.id_apply, smul_eq_mul, ← Finset.mul_sum]
    ring

private theorem expand_first (F : Module.Dual R (A R)) (x y : V R) :
    F (wedge x y) = ∑ j, x j * F (wedge (e j) y) := by
  have h : wedge x y = ∑ j, x j • wedge (e j) y := by
    ext a b
    simp [Matrix.sum_apply, wedge, e, mul_sub, Finset.sum_sub_distrib, ite_mul, mul_ite]
  rw [h, map_sum]
  simp only [map_smul, smul_eq_mul]

private def residue (f : A R → Module.Dual R (A R)) (z : R) (p : V R × V R)
    (x : V R) (i : Fin 12) := base x (n i) - W f (graph z p) x (n i)

private theorem expand_residue (f : A R → Module.Dual R (A R)) (z : R)
    (p : V R × V R) (x : V R) (i : Fin 12) :
    residue f z p x i = ∑ j, x j * (base (e j) (n i) - W f (graph z p) (e j) (n i)) := by
  change base_map (wedge x (n i)) - f (graph z p) (wedge x (n i)) = _
  simp only [expand_first base_map x, expand_first (f (graph z p)) x, mul_sub,
    Finset.sum_sub_distrib]
  rfl

private theorem base_shift (a : Fin 14) (ha : a.val < 2) (x y : V R) :
    base (e a + x) y = base x y := by
  have he (j : Fin 14) (hj : 2 ≤ j.val) : (e a : V R) j = 0 :=
    ite_eq_right (by intro h; subst j; omega)
  unfold base
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [wedge, Matrix.of_apply, Pi.add_apply, he ⟨i.val+2, by omega⟩ (by simp),
      he ⟨i.val+8, by omega⟩ (by simp), zero_add]
  · simp only [wedge, Matrix.of_apply, Pi.add_apply, he 7 (by decide), he 13 (by decide), zero_add]

end Fix

open Graph57.Fix in
theorem fixed (L : (Fin 12 → R) →ₗ[R] V R) (hN : ∀ y, N (L y))
    (h1 : ∀ y i, base (L y) (n i) = y i)
    (h2 : ∀ x, N x → L (fun i => base x (n i)) = x)
    (f : A R → Module.Dual R (A R)) (z : R) (J : Ideal R)
    (hnil : ∃ l : ℕ, J^l = ⊥) (hz : z ∈ J)
    (h0 : ∀ i j, big f 0 i j - base (e i) (e j) ∈ J)
    (hcont : ∀ (l : ℕ) (u v : A R), (∀ i j, u i j ∈ J ∧ v i j ∈ J) →
      (∀ i j, u i j - v i j ∈ J^l) → ∀ i j, big f u i j - big f v i j ∈ J^l) :
    (∃! p, sol f z p) ∧ ∀ p, sol f z p → ∀ i, p.1 i ∈ J ∧ p.2 i ∈ J := by
  let T := fun p : V R × V R =>
    (L (residue f z p (e 0 + p.1)), L (residue f z p (e 1 + p.2)))
  have equiv (p : V R × V R) : T p = p ↔ sol f z p := by
    have one (a : Fin 14) (ha : a.val < 2) (x : V R) :
        L (residue f z p (e a + x)) = x ↔
          N x ∧ ∀ i, W f (graph z p) (e a + x) (n i) = 0 := by
      constructor
      · intro hx
        refine ⟨hx ▸ hN _, fun i => ?_⟩
        have he := h1 (residue f z p (e a + x)) i
        rw [hx, residue, base_shift a ha] at he
        exact sub_eq_self.mp he.symm
      · rintro ⟨hx, hw⟩
        have he : residue f z p (e a + x) = fun i => base x (n i) := by
          funext i
          rw [residue, base_shift a ha, hw, sub_zero]
        rw [he, h2 x hx]
    rw [Prod.ext_iff]
    change L (residue f z p (e 0 + p.1)) = p.1 ∧
      L (residue f z p (e 1 + p.2)) = p.2 ↔ _
    rw [one 0 (by decide), one 1 (by decide)]
    exact ⟨fun h => ⟨h.1.1, h.2.1, fun i => ⟨h.1.2 i, h.2.2 i⟩⟩,
      fun h => ⟨⟨h.1, fun i => (h.2.2 i).1⟩, h.2.1, fun i => (h.2.2 i).2⟩⟩
  have err (p : V R × V R) (j : Fin 14) (i : Fin 12) :
      base (e j) (n i) - W f (graph z p) (e j) (n i) ∈ J := by
    rw [← neg_sub]
    exact J.neg_mem (all_mod f z J hz h0 hcont p j ⟨i.val+2, by omega⟩)
  constructor
  · suffices h : ∃! p, T p = p by
      obtain ⟨p, hp, hu⟩ := h
      exact ⟨p, (equiv p).mp hp, fun q hq => hu q ((equiv q).mpr hq)⟩
    refine nilpotent_fix J hnil T fun l p q hpq => ?_
    have he := hcont (l+1) (graph z p) (graph z q)
      (fun a b => ⟨graph_mem hz p a b, graph_mem hz q a b⟩)
      (fun a b => by rw [pow_succ]; exact graph_close hpq hz a b)
    have inc (a : Fin 14) (x y : V R) (hxy : ∀ i, x i - y i ∈ J^l) (i : Fin 14) :
        L (residue f z p (e a + x)) i - L (residue f z q (e a + y)) i ∈ J^(l+1) := by
      rw [← Pi.sub_apply, ← map_sub]
      refine map_ideal L (fun b => ?_) i
      rw [Pi.sub_apply, expand_residue, expand_residue, ← Finset.sum_sub_distrib]
      refine (J^(l+1)).sum_mem fun j _ => ?_
      rw [Pi.add_apply, Pi.add_apply]
      have hw : W f (graph z p) (e j) (n b) - W f (graph z q) (e j) (n b) ∈ J^(l+1) :=
        he j ⟨b.val+2, by omega⟩
      convert (J^(l+1)).sub_mem
        (show (x j - y j) * (base (e j) (n b) - W f (graph z p) (e j) (n b)) ∈ J^(l+1)
          from by rw [pow_succ]; exact Ideal.mul_mem_mul (hxy j) (err p j b))
        ((J^(l+1)).mul_mem_left (e a j + y j) hw) using 1
      ring
    exact fun i => ⟨inc 0 p.1 q.1 (fun j => (hpq j).1) i,
      inc 1 p.2 q.2 (fun j => (hpq j).2) i⟩
  · intro p hp i
    have hm (x : V R) : L (residue f z p x) i ∈ J := by
      refine map_ideal L (fun b => ?_) i
      rw [expand_residue]
      exact J.sum_mem fun j _ => J.mul_mem_left _ (err p j b)
    rw [← (equiv p).mpr hp]
    exact ⟨hm _, hm _⟩

end Graph57
end

section
namespace Graph57

variable {r : ℕ}
def rel (σ τ : P r) : Prop :=
  ∃ (u : Equiv.Perm (Fin r)) (s : Fin r → Bool), ∀ i,
    σ (a i) = (if s i then τ (b (u i)) else τ (a (u i))) ∧
    σ (b i) = (if s i then τ (a (u i)) else τ (b (u i)))

noncomputable def term {R : Type} [CommRing R]
    (D : Matrix (Fin (2*r)) (Fin (2*r)) R) (σ : P r) :=
  ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i, D (σ (a i)) (σ (b i))

end Graph57
end

section
namespace Graph57

variable {r : ℕ} {σ τ ρ : P r}

theorem rel_symm (h : rel σ τ) : rel τ σ := by
  obtain ⟨u,s,h⟩ := h
  refine ⟨u.symm, fun i ↦ s (u.symm i), fun i ↦ ?_⟩
  have H := h (u.symm i)
  rw [Equiv.apply_symm_apply] at H
  cases h0 : s (u.symm i) <;> simp [h0] at H ⊢ <;> simp [H]

theorem rel_trans (h : rel σ τ) (k : rel τ ρ) : rel σ ρ := by
  obtain ⟨u,s,h⟩ := h
  obtain ⟨v,t,k⟩ := k
  refine ⟨u.trans v,fun i ↦ Bool.xor (s i) (t (u i)),fun i ↦ ?_⟩
  have H := h i
  have L := k (u i)
  cases hs : s i <;> cases ht : t (u i) <;> simp [hs,ht] at H L ⊢ <;> simp [H,L]

theorem rel_left (p : P r) (h : rel σ τ) : rel (p * σ) (p * τ) := by
  obtain ⟨u,s,h⟩ := h
  refine ⟨u,s,fun i ↦ ?_⟩
  simp only [Equiv.Perm.mul_apply, (h i).1, (h i).2]
  split <;> exact ⟨rfl,rfl⟩

end Graph57
end

section
namespace Graph57

theorem cover {r : ℕ} (i : Fin (2*r)) : (∃ j, i = a j) ∨ ∃ j, i = b j := by
  let j : Fin r := ⟨i.val / 2, by omega⟩
  by_cases h : i.val % 2 = 0
  · exact Or.inl ⟨j, Fin.ext (by simp only [a,j]; omega)⟩
  · exact Or.inr ⟨j, Fin.ext (by simp only [b,j]; omega)⟩

private theorem interleave {r : ℕ} (x y : Fin r → Fin (2*r)) :
    ∃ f : Fin (2*r) → Fin (2*r), (∀ i, f (a i) = x i) ∧ ∀ i, f (b i) = y i := by
  let j : Fin (2*r) → Fin r := fun i => ⟨i.val / 2, by omega⟩
  have h₁ (i : Fin r) : j (a i) = i := Fin.ext (by simp only [j,a]; omega)
  have h₂ (i : Fin r) : j (b i) = i := Fin.ext (by simp only [j,b]; omega)
  refine ⟨fun i => if i.val % 2 = 0 then x (j i) else y (j i), ?_, ?_⟩
  · intro i
    simp only [ite_eq_left (show (a i).val % 2 = 0 by simp only [a]; omega), h₁]
  · intro i
    simp only [ite_eq_right (show (b i).val % 2 ≠ 0 by simp only [b]; omega), h₂]

theorem canon {r : ℕ} (σ : P r) : ∃! τ : P r, good τ ∧ rel σ τ := by
  let x := fun i => min (σ (a i)) (σ (b i))
  let y := fun i => max (σ (a i)) (σ (b i))
  have hne (i : Fin r) : σ (a i) ≠ σ (b i) :=
    σ.injective.ne (by intro h; have := congrArg Fin.val h; simp only [a,b] at this; omega)
  let u := Tuple.sort x
  obtain ⟨f,hfa,hfb⟩ := interleave (x ∘ u) (y ∘ u)
  let s := fun i => decide (σ (b i) < σ (a i))
  have hrel (i : Fin r) :
      σ (a i) = (if s i then f (b (u.symm i)) else f (a (u.symm i))) ∧
      σ (b i) = (if s i then f (a (u.symm i)) else f (b (u.symm i))) := by
    rcases lt_or_gt_of_ne (hne i) with h | h
    · simp [s, h.not_gt, hfa, hfb, x, y, min_eq_left h.le, max_eq_right h.le]
    · simp [s, h, hfa, hfb, x, y, min_eq_right h.le, max_eq_left h.le]
  have hsurj : Function.Surjective f := by
    intro z
    obtain ⟨t,rfl⟩ := σ.surjective z
    rcases cover t with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · rw [(hrel i).1]
      split <;> exact ⟨_, rfl⟩
    · rw [(hrel i).2]
      split <;> exact ⟨_, rfl⟩
  let τ : P r := Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj,rfl⟩)
  have ha : τ ∘ a = x ∘ u := funext hfa
  have hb : τ ∘ b = y ∘ u := funext hfb
  refine ⟨τ, ⟨⟨?_,?_⟩,u.symm,s,hrel⟩, ?_⟩
  · intro i
    change f (a i) < f (b i)
    rw [hfa, hfb]
    exact min_lt_max.mpr (hne (u i))
  · apply Monotone.strictMono_of_injective
    · rw [ha]
      exact Tuple.monotone_sort _
    · apply τ.injective.comp
      intro i j h
      have := congrArg Fin.val h
      simp only [a] at this
      omega
  · rintro π ⟨⟨hle,hmono⟩,v,t,he⟩
    have hxy (i : Fin r) : x i = π (a (v i)) ∧ y i = π (b (v i)) := by
      have h := (hle (v i)).le
      simp only [x,y,(he i).1,(he i).2]
      split <;> simp [min_eq_left h, min_eq_right h, max_eq_left h, max_eq_right h]
    have hπa : π ∘ a = x ∘ v.symm := by
      funext i
      simp only [Function.comp_apply, (hxy (v.symm i)).1, Equiv.apply_symm_apply]
    have hπb : π ∘ b = y ∘ v.symm := by
      funext i
      simp only [Function.comp_apply, (hxy (v.symm i)).2, Equiv.apply_symm_apply]
    rw [hπa] at hmono
    have hv : v.symm = u := by
      apply Tuple.eq_sort_iff.mpr
      refine ⟨hmono.monotone, ?_⟩
      intro i j _ hij
      exact le_of_eq (congrArg v.symm (hmono.injective hij))
    rw [hv, ← ha] at hπa
    rw [hv, ← hb] at hπb
    apply Equiv.ext
    intro z
    rcases cover z with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact congrFun hπa i
    · exact congrFun hπb i

end Graph57
end

section
namespace Graph57

open Equiv Equiv.Perm

private def pairLabel (r : ℕ) : Fin r × Bool ≃ Fin (2*r) where
  toFun x := if x.2 then b x.1 else a x.1
  invFun j := (⟨j.val / 2, by omega⟩, decide (j.val % 2 = 1))
  left_inv := by
    rintro ⟨i, _ | _⟩ <;> simp [a, b, Fin.ext_iff]
    omega
  right_inv := by
    intro j
    apply Fin.ext
    simp only [decide_eq_true_eq]
    split <;> simp only [a,b] <;> omega

private def pairFlip (v : Bool) : Equiv.Perm Bool :=
  if v then Equiv.swap false true else 1

private theorem rel_sign {r : ℕ} (σ τ : P r) (u : Equiv.Perm (Fin r)) (s : Fin r → Bool)
    (h : ∀ i, σ (a i) = (if s i then τ (b (u i)) else τ (a (u i))) ∧
      σ (b i) = (if s i then τ (a (u i)) else τ (b (u i)))) :
    sign σ = sign τ * ∏ i, sign (pairFlip (s i)) := by
  let L : Equiv.Perm (Fin r × Bool) := Equiv.prodCongrLeft (fun _ : Bool => u)
  let F : Equiv.Perm (Fin r × Bool) := Equiv.prodCongrRight (fun i => pairFlip (s i))
  have hsgn : sign (L * F) = sign (τ⁻¹ * σ) := by
    apply sign_eq_sign_of_equiv _ _ (pairLabel r)
    rintro ⟨i,v⟩
    have h₀ := (h i).1
    have h₁ := (h i).2
    cases v <;> cases hs : s i <;> simp [L, F, pairFlip, pairLabel, hs, h₀, h₁]
  have hL : sign L = 1 := by
    rw [show L = Equiv.prodCongrLeft (fun _ : Bool => u) from rfl, sign_prodCongrLeft,
      Finset.prod_const, Finset.card_univ, Fintype.card_bool, Int.units_sq]
  have hF : sign F = ∏ i, sign (pairFlip (s i)) := sign_prodCongrRight _
  rw [Equiv.Perm.sign_mul, hL, one_mul, hF] at hsgn
  rw [hsgn, ← Equiv.Perm.sign_mul, mul_inv_cancel_left]

theorem term_eq {R : Type} [CommRing R] {r : ℕ}
    (D : Matrix (Fin (2*r)) (Fin (2*r)) R) (halt : ∀ i j, D i j = -D j i)
    {σ τ : P r} (h : rel σ τ) : term D σ = term D τ := by
  obtain ⟨u,s,h⟩ := h
  unfold term
  rw [rel_sign σ τ u s h, Units.val_mul, Int.cast_mul, Units.coe_prod, Int.cast_prod,
    mul_assoc, ← Finset.prod_mul_distrib,
    ← Equiv.prod_comp u (fun i => D (τ (a i)) (τ (b i)))]
  apply congrArg (_ * ·)
  apply Finset.prod_congr rfl
  intro i _
  rw [(h i).1, (h i).2]
  cases hs : s i
  · simp [pairFlip]
  · simp [pairFlip, sign_swap (by decide : false ≠ true), ← halt]

end Graph57
end

section
namespace Graph57

theorem swap_zero {R : Type} [CommRing R] {r : ℕ} (c : R) (hc : 2*c = 1)
    (hcan : ∀ σ : P r, ∃! τ : P r, good τ ∧ rel σ τ)
    (D : Matrix (Fin (2*r)) (Fin (2*r)) R) (halt : ∀ i j, D i j = -D j i)
    (i j : Fin (2*r)) (hij : i ≠ j)
    (he : ∀ u v, D (Equiv.swap i j u) (Equiv.swap i j v) = D u v) : pf r D = 0 := by
  classical
  let s : P r := Equiv.swap i j
  let T := Finset.univ.filter (good (r := r))
  have hT (σ : P r) : σ ∈ T ↔ good σ := by simp [T]
  let F (σ : P r) := (hcan (s*σ)).exists.choose
  have hF (σ : P r) : good (F σ) ∧ rel (s*σ) (F σ) := (hcan (s*σ)).exists.choose_spec
  have hi (σ : P r) (_ : σ ∈ T) : F σ ∈ T := (hT _).mpr (hF σ).1
  have hf (σ : P r) (h : σ ∈ T) : F (F σ) = σ := by
    have hr := rel_left s (hF σ).2
    have hs : s*s = 1 := by ext x; simp [s]
    rw [← mul_assoc, hs, one_mul] at hr
    exact (hcan _).unique (hF (F σ)) ⟨(hT _).mp h, rel_symm hr⟩
  have hm (σ : P r) : term D (F σ) = - term D σ := by
    rw [← term_eq D halt (hF σ).2]
    simp only [term, s, Equiv.Perm.sign_mul,Equiv.Perm.sign_swap hij, Equiv.Perm.mul_apply, he]
    simp
  have h : pf r D = ∑ σ ∈ T, term D σ := by
    unfold pf T term
    rw [Finset.sum_filter]
  have heq : pf r D = -pf r D := by
    rw [h, ← Finset.sum_neg_distrib]
    exact Finset.sum_bij' (fun σ _ ↦ F σ) (fun σ _ ↦ F σ) hi hi hf hf
      (fun σ _ ↦ by rw [hm,neg_neg])
  have hh := eq_neg_iff_add_eq_zero.mp heq
  rw [← two_mul] at hh
  calc
    pf r D = (2*c) * pf r D := by rw [hc,one_mul]
    _ = c * (2 * pf r D) := by ring
    _ = 0 := by rw [hh,mul_zero]

end Graph57
end

section
namespace Graph57
variable {R : Type} [CommRing R] {r : ℕ}
variable (f : A R → Module.Dual R (A R)) (u : A R)

theorem wflip (x y : V R) : W f u x y = - W f u y x := by
  unfold W
  rw [← map_neg]
  congr 1
  ext
  simp [wedge,mul_comm]

theorem wadd (x y z : V R) (t : R) :
    W f u (x+t • y) z = W f u x z + t * W f u y z := by
  have he : wedge (x+t • y) z = wedge x z + t • wedge y z := by
    ext
    simp only [wedge,Matrix.of_apply,Matrix.add_apply,Matrix.smul_apply,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [W,he,map_add,map_smul]
  rfl

theorem wadd' (x y z : V R) (t : R) :
    W f u z (x+t • y) = W f u z x + t * W f u z y := by
  rw [wflip, wadd, wflip f u z x, wflip f u z y]
  ring

def gram (Y : Fin (2*r) → V R) : Matrix (Fin (2*r)) (Fin (2*r)) R :=
  Matrix.of fun i j => W f u (Y i) (Y j)

theorem gram_repeat (c : R) (hc : 2*c=1) (Y : Fin (2*r) → V R) (i j : Fin (2*r))
    (hij : i ≠ j) (he : Y i = Y j) : pf r (gram f u Y) = 0 := by
  have hs (z : Fin (2*r)) : Y (Equiv.swap i j z) = Y z := by
    by_cases hi : z = i
    · rw [hi, Equiv.swap_apply_left,he]
    by_cases hj : z = j
    · rw [hj, Equiv.swap_apply_right,he]
    rw [Equiv.swap_apply_of_ne_of_ne hi hj]
  exact swap_zero c hc canon (gram f u Y) (fun _ _ => wflip f u _ _) i j hij
    (fun a b => by simp [gram,hs])

theorem pair_add (Y : Fin (2*r) → V R) (j : Fin (2*r)) (x y : V R) (t : R)
    (σ : P r) :
    term (gram f u (Function.update Y j (x+t • y))) σ =
      term (gram f u (Function.update Y j x)) σ +
      t * term (gram f u (Function.update Y j y)) σ := by
  classical
  obtain ⟨i,hi⟩ : ∃ i : Fin r, σ (a i) = j ∨ σ (b i) = j := by
    rcases cover (σ.symm j) with ⟨i,hi⟩|⟨i,hi⟩
    · exact ⟨i,Or.inl (by rw [← hi,Equiv.apply_symm_apply])⟩
    · exact ⟨i,Or.inr (by rw [← hi,Equiv.apply_symm_apply])⟩
  let M (w : V R) (l : Fin r) := gram f u (Function.update Y j w) (σ (a l)) (σ (b l))
  have hM : M (x + t • y) i = M x i + t * M y i := by
    have hne : σ (a i) ≠ σ (b i) := σ.injective.ne (by simp [a,b])
    rcases hi with h | h
    · rw [h] at hne
      simp only [M,gram,Matrix.of_apply,h,Function.update_self,Function.update_of_ne hne.symm]
      exact wadd f u _ _ _ _
    · rw [h] at hne
      simp only [M,gram,Matrix.of_apply,h,Function.update_self,Function.update_of_ne hne]
      exact wadd' f u _ _ _ _
  let B := ∏ l ∈ Finset.univ.erase i, gram f u Y (σ (a l)) (σ (b l))
  have hm (w : V R) : (∏ l, M w l) = M w i * B := by
    rw [← Finset.mul_prod_erase _ (M w) (Finset.mem_univ i)]
    apply congrArg (M w i * ·)
    apply Finset.prod_congr rfl
    intro l hl
    have hli := (Finset.mem_erase.mp hl).1
    have hx : σ (a l) ≠ j ∧ σ (b l) ≠ j := by
      rcases hi with h|h <;> rw [← h] <;> simp only [ne_eq,Equiv.apply_eq_iff_eq,a,b,
        Fin.mk.injEq] <;> omega
    simp [M,gram,hx.1,hx.2]
  unfold term
  change _ * (∏ l, M (x+t • y) l) = _ * (∏ l, M x l) + t * (_ * (∏ l, M y l))
  rw [hm,hm,hm,hM]
  ring

theorem gram_add (Y : Fin (2*r) → V R) (j : Fin (2*r)) (x y : V R) (t : R) :
    pf r (gram f u (Function.update Y j (x+t • y))) =
      pf r (gram f u (Function.update Y j x)) +
      t * pf r (gram f u (Function.update Y j y)) := by
  classical
  unfold pf
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  split
  · exact pair_add f u Y j x y t σ
  · simp

end Graph57
end

section
namespace Graph57

private def tailEq : Fin (2*6) ≃ {i : Fin (2*7) // 2 ≤ i.val} where
  toFun i := ⟨⟨i.val + 2, by omega⟩, by simp⟩
  invFun i := ⟨i.val.val - 2, by omega⟩
  left_inv i := by ext; simp
  right_inv i := by ext; simp [Nat.sub_add_cancel i.property]

private def liftP (σ : P 6) : P 7 := σ.extendDomain tailEq

private lemma lift_tail (σ : P 6) (i : Fin (2*6)) :
    liftP σ (tailEq i).val = (tailEq (σ i)).val := by
  rw [liftP, Equiv.Perm.extendDomain_apply_subtype σ tailEq (tailEq i).property]
  simp

private lemma lift_inj : Function.Injective liftP := by
  intro σ τ h
  apply Equiv.ext
  intro i
  apply tailEq.injective
  apply Subtype.ext
  rw [← lift_tail, ← lift_tail, h]

private lemma lift_zero (σ : P 6) : liftP σ 0 = 0 :=
  Equiv.Perm.extendDomain_apply_not_subtype σ tailEq (by decide)

private lemma lift_one (σ : P 6) : liftP σ 1 = 1 :=
  Equiv.Perm.extendDomain_apply_not_subtype σ tailEq (by decide)

private lemma lift_range (σ : P 7) (h0 : σ 0 = 0) (h1 : σ 1 = 1) :
    σ ∈ Set.range liftP := by
  have hz : (0 : Fin (2*7)).val = 0 := rfl
  have ho : (1 : Fin (2*7)).val = 1 := rfl
  have hh : ∀ i : Fin (2*7), 2 ≤ (σ i).val ↔ 2 ≤ i.val := by
    intro i
    have z : σ i = 0 ↔ i = 0 := by
      conv => lhs; rhs; rw [← h0]
      exact σ.injective.eq_iff
    have o : σ i = 1 ↔ i = 1 := by
      conv => lhs; rhs; rw [← h1]
      exact σ.injective.eq_iff
    omega
  refine ⟨tailEq.symm.permCongr (σ.subtypePerm (p := fun i => 2 ≤ i.val) hh), ?_⟩
  apply Equiv.ext
  intro i
  by_cases hi : 2 ≤ i.val
  · let j : {i : Fin (2*7) // 2 ≤ i.val} := ⟨i,hi⟩
    change liftP _ j.val = σ j.val
    rw [← tailEq.apply_symm_apply j, lift_tail, Equiv.permCongr_apply,
      Equiv.symm_symm, tailEq.apply_symm_apply, tailEq.apply_symm_apply]
    rfl
  · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · rw [lift_zero, h0]
    · rw [lift_one, h1]

private lemma good_first (σ : P 7) (hg : good σ) : σ 0 = 0 := by
  let j := σ.symm 0
  let i : Fin 7 := ⟨j.val / 2, by omega⟩
  have hji : j = a i ∨ j = b i := by
    simp only [a, b, i, Fin.ext_iff]
    omega
  have h0 : σ j = 0 := σ.apply_symm_apply 0
  have hle : σ 0 ≤ σ (a i) := hg.2.monotone (Fin.zero_le i)
  apply le_antisymm _ (Fin.zero_le _)
  conv => rhs; rw [← h0]
  rcases hji with h | h
  · rw [h]; exact hle
  · rw [h]; exact hle.trans (hg.1 i).le


private lemma lift_a (σ : P 6) (i : Fin 6) :
    liftP σ (a i.succ) = (tailEq (σ (a i))).val := by
  rw [← lift_tail]
  rfl

private lemma lift_b (σ : P 6) (i : Fin 6) :
    liftP σ (b i.succ) = (tailEq (σ (b i))).val := by
  rw [← lift_tail]
  rfl

private lemma lift_good (σ : P 6) : good (liftP σ) ↔ good σ := by
  have htail (i j : Fin (2*6)) : (tailEq i).val < (tailEq j).val ↔ i < j := by
    exact Nat.add_lt_add_iff_right
  simp only [good, Fin.strictMono_iff_lt_succ, Function.comp_apply]
  conv => lhs; lhs; rw [Fin.forall_fin_succ]
  conv => lhs; rhs; rw [Fin.forall_fin_succ]
  simp only [← Fin.succ_castSucc, lift_a, lift_b, htail]
  have h0 : liftP σ (a 0) = 0 := lift_zero σ
  have h1 : liftP σ (b 0) = 1 := lift_one σ
  have h2 : ∀ i : Fin (2*6), (0 : Fin (2*7)) < (tailEq i).val := fun i => by
    exact Nat.lt_of_lt_of_le (show 0 < 2 by decide) (tailEq i).property
  simp [h0, h1, h2]




theorem block {R : Type} [CommRing R] (D : Matrix (Fin 14) (Fin 14) R)
    (h : ∀ i : Fin 12, D 0 ⟨i.val+2,by omega⟩ = 0) :
    pf 7 D = D 0 1 * pf 6 (Matrix.of fun i j : Fin 12 =>
      D ⟨i.val+2,by omega⟩ ⟨j.val+2,by omega⟩) := by
  classical
  unfold pf
  rw [Finset.mul_sum]
  symm
  apply Fintype.sum_of_injective liftP lift_inj
  · intro σ hσ
    split
    · rename_i hg
      have h0 := good_first σ hg
      have h1 : σ 1 ≠ 1 := fun he => hσ (lift_range σ h0 he)
      have hp : σ 0 < σ 1 := hg.1 0
      have hz : (0 : Fin (2*7)).val = 0 := rfl
      have ho : (1 : Fin (2*7)).val = 1 := rfl
      have hh : 2 ≤ (σ 1).val := by omega
      have he : D (σ 0) (σ 1) = 0 := by
        let i : Fin 12 := ⟨(σ 1).val - 2, by omega⟩
        have hi : (σ 1 : Fin 14) = ⟨i.val+2,by omega⟩ :=
          Fin.ext (Nat.sub_add_cancel hh).symm
        rw [h0, hi]
        exact h i
      rw [Fin.prod_univ_succ]
      have he' : D (σ (a 0)) (σ (b 0)) = 0 := he
      rw [he',zero_mul,mul_zero]
    · rfl
  · intro σ
    have hs : Equiv.Perm.sign (liftP σ) = Equiv.Perm.sign σ :=
      Equiv.Perm.sign_extendDomain σ tailEq
    have h0 : liftP σ (a 0) = 0 := lift_zero σ
    have h1 : liftP σ (b 0) = 1 := lift_one σ
    by_cases hg : good σ
    · simp only [lift_good, hg, ↓reduceIte, hs]
      conv => rhs; rhs; rw [Fin.prod_univ_succ]
      simp only [lift_a, lift_b, h0, h1, Matrix.of_apply]
      exact mul_left_comm _ _ _
    · simp [lift_good, hg]

end Graph57
end

section
namespace Graph57

variable {R : Type} [CommRing R]

def idx (i : Fin 12) : Fin 14 := ⟨i.val+2,by omega⟩

theorem invariant (F : V R → R) (h : ∀ (x : V R) (i : Fin 12) (t : R),
    F (x + t • n i) = F x) (x v : V R) (hv : N v) : F (x + v) = F x := by
  have hsum : v = ∑ i : Fin 12, v (idx i) • n i := by
    funext j
    rw [Finset.sum_apply]
    by_cases hj : 2 ≤ j.val
    · let i : Fin 12 := ⟨j.val-2,by omega⟩
      have he : idx i = j := by ext; simp [idx,i,hj]
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      · change v j = v (idx i) * (if j = idx i then 1 else 0)
        simp [he]
      · intro l _ hli
        have hne : j ≠ idx l := by
          intro hh
          apply hli
          have := congrArg Fin.val hh
          ext
          simp [idx,i] at *
          omega
        change v (idx l) * (if j = idx l then 1 else 0) = 0
        simp [hne]
    · have hz : v j = 0 := by
        rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
        · exact hv.1
        · exact hv.2
      rw [hz]
      symm
      apply Finset.sum_eq_zero
      intro l _
      have hne : j ≠ idx l := by intro he; have hm := congrArg Fin.val he; simp [idx] at hm; omega
      change v (idx l) * (if j = idx l then 1 else 0) = 0
      simp [hne]
  have aux (s : Finset (Fin 12)) : F (x + ∑ i ∈ s, v (idx i) • n i) = F x := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, add_comm (v (idx i) • n i), ← add_assoc,h,ih]
  exact (congrArg (fun w ↦ F (x+w)) hsum).trans (aux _)

variable (f : A R → Module.Dual R (A R)) (u : A R)

theorem van_normal (x : V R) (h : ∀ i, W f u x (n i) = 0) (v : V R) (hv : N v) :
    W f u x v = 0 := by
  have he := invariant (W f u x) (fun y i t => by rw [wadd',h,mul_zero,add_zero]) 0 v hv
  rw [zero_add] at he
  rw [he, W,show wedge x 0 = 0 from by ext; simp [wedge],map_zero]

theorem shear (c : R) (hc : 2*c=1)
    (Y : Fin 14 → V R) (i : Fin 14) (hi : i.val < 2) (hy : ∀ j, Y (idx j) = n j)
    (v : V R) (hv : N v) :
    pf 7 (gram f u (Function.update Y i (Y i + v))) = pf 7 (gram f u Y) := by
  let F := fun x : V R => pf 7 (gram f u (Function.update Y i x))
  have h (x : V R) (j : Fin 12) (t : R) : F (x+t • n j) = F x := by
    have hne : i ≠ idx j := by intro he; have hm := congrArg Fin.val he; simp [idx] at hm; omega
    have hr : pf 7 (gram f u (Function.update Y i (n j))) = 0 :=
      gram_repeat f u c hc _ i (idx j) hne (by
        rw [Function.update_self,Function.update_of_ne hne.symm,hy])
    unfold F
    rw [gram_add,hr,mul_zero,add_zero]
  exact (invariant F h (Y i) v hv).trans (by unfold F; rw [Function.update_eq_self])

theorem factor (c : R) (hc : 2*c=1) (p q : V R) (hp : N p) (hq : N q)
    (h : ∀ i, W f u (e 0+p) (n i) = 0) :
    W f u (e 0+p) (e 1+q) * pf 6 (small f u) = pf 7 (big f u) := by
  let Y : Fin 14 → V R := Function.update e 0 (e 0 + p)
  let Z := Function.update Y 1 (e 1 + q)
  have hy (j : Fin 12) : Y (idx j) = n j := by
    unfold Y
    rw [Function.update_of_ne (show idx j ≠ 0 by intro he; have hm := congrArg Fin.val he; simp [idx] at hm)]
    rfl
  have hz (j : Fin 12) : Z (idx j) = n j := by
    unfold Z
    rw [Function.update_of_ne (show idx j ≠ 1 by intro he; have hm := congrArg Fin.val he; simp [idx] at hm),hy]
  have hy1 : Y 1 = e 1 := Function.update_of_ne (by decide : (1 : Fin 14) ≠ 0) _ _
  have hz0 : Z 0 = e 0 + p := by simp [Z,Y]
  have hz1 : Z 1 = e 1 + q := by simp [Z]
  have hs : pf 7 (gram f u Z) = pf 7 (big f u) := by
    have h₀ := shear f u c hc e 0 (by decide) (fun _ => rfl) p hp
    have h₁ := shear f u c hc Y 1 (by decide) hy q hq
    rw [hy1] at h₁
    exact h₁.trans h₀
  rw [← hs,block _ (by
    intro i
    change W f u (Z 0) (Z (idx i)) = 0
    rw [hz0,hz,h])]
  have he : (Matrix.of fun i j : Fin 12 => gram (r := 7) f u Z (idx i) (idx j)) = small f u := by
    ext i j
    change W f u (Z (idx i)) (Z (idx j)) = _
    rw [hz,hz]
    rfl
  change _ = W f u (Z 0) (Z 1) * pf 6 (Matrix.of fun i j : Fin 12 => gram (r := 7) f u Z (idx i) (idx j))
  rw [hz0,hz1,he]

end Graph57
end

section
namespace Graph57

private def pairing : P 6 where
  toFun x := ⟨x.val / 2 + 6 * (x.val % 2), by omega⟩
  invFun y := ⟨2 * (y.val % 6) + y.val / 6, by omega⟩
  left_inv x := by
    apply Fin.ext
    change 2 * ((x.val / 2 + 6 * (x.val % 2)) % 6) +
      (x.val / 2 + 6 * (x.val % 2)) / 6 = x.val
    omega
  right_inv y := by
    apply Fin.ext
    change (2 * (y.val % 6) + y.val / 6) / 2 +
      6 * ((2 * (y.val % 6) + y.val / 6) % 2) = y.val
    omega

private theorem pair_a (i : Fin 6) : (pairing (a i)).val = i.val := by
  change (2*i.val) / 2 + 6 * ((2*i.val) % 2) = i.val
  omega

private theorem pair_b (i : Fin 6) : (pairing (b i)).val = i.val + 6 := by
  change (2*i.val+1) / 2 + 6 * ((2*i.val+1) % 2) = i.val + 6
  omega

private theorem pair_good : good pairing := by
  constructor
  · intro i
    rw [Fin.lt_def, pair_a, pair_b]
    omega
  · intro i j h
    simp only [Function.comp_apply, Fin.lt_def, pair_a]
    exact h

private theorem pair_unique (σ : P 6) (hg : good σ)
    (hs : ∀ i, (σ (b i)).val = (σ (a i)).val + 6) : σ = pairing := by
  let f : Fin 6 → Fin 6 := fun i => ⟨(σ (a i)).val, by have := hs i; omega⟩
  have hf : StrictMono f := fun _ _ hij => hg.2 hij
  have hA (i : Fin 6) : (σ (a i)).val = i.val := congrArg Fin.val (congrFun hf.eq_id i)
  ext j
  let i : Fin 6 := ⟨j.val / 2, by omega⟩
  have hji : j = a i ∨ j = b i := by
    simp only [Fin.ext_iff, a, b, i]
    omega
  rcases hji with hj | hj
  · rw [hj, hA, pair_a]
  · rw [hj, hs, hA, pair_b]

variable {R : Type} [CommRing R]

private theorem entry (i j : Fin 12) (hij : i < j) (t : ℕ) (ht : t < 6) :
    wedge (n i) (n j) ⟨t+2, by omega⟩ ⟨t+8, by omega⟩ =
      (if t = i.val ∧ j.val = t+6 then (1 : R) else 0) := by
  simp only [wedge, n, e, Matrix.of_apply, Fin.ext_iff]
  split_ifs <;> first | omega | simp

private theorem outside (i j : Fin 12) (hij : i < j) (h : j.val ≠ i.val+6) :
    base (n i) (n j) = (0 : R) := by
  unfold base
  have hz (t : ℕ) (ht : t < 6) :
      wedge (n i) (n j) ⟨t+2, by omega⟩ ⟨t+8, by omega⟩ = (0 : R) := by
    rw [entry i j hij t ht, ite_eq_right (by omega)]
  have hlast : wedge (n i) (n j) 7 13 = (0 : R) := hz 5 (by decide)
  rw [hlast, mul_zero, add_zero]
  exact Finset.sum_eq_zero fun t _ => hz t.val (by omega)

private theorem pair_entry (c : R) (hc : 2*c = 1) (s : Fin 6) :
    IsUnit (base (n (pairing (a s))) (n (pairing (b s))) : R) := by
  let i := pairing (a s)
  let j := pairing (b s)
  have hi : i.val = s.val := pair_a s
  have hj : j.val = s.val + 6 := pair_b s
  have hij : i < j := pair_good.1 s
  change IsUnit (base (n i) (n j) : R)
  unfold base
  have hw (t : ℕ) (ht : t < 6) :
      wedge (n i) (n j) ⟨t+2, by omega⟩ ⟨t+8, by omega⟩ =
        (if t = s.val then (1 : R) else 0) := by
    rw [entry i j hij t ht]
    split_ifs <;> first | omega | rfl
  have hlast : wedge (n i) (n j) 7 13 = (if 5 = s.val then (1 : R) else 0) :=
    hw 5 (by decide)
  rw [hlast]
  by_cases hs : s.val < 5
  · let t : Fin 5 := ⟨s.val, hs⟩
    rw [Finset.sum_eq_single t]
    · rw [hw t.val (by omega), ite_eq_left (show t.val = s.val from rfl),
        ite_eq_right (show 5 ≠ s.val by omega), mul_zero, add_zero]
      exact isUnit_one
    · intro u _ hu
      rw [hw u.val (by omega), ite_eq_right (show u.val ≠ s.val from fun he => hu (Fin.ext he))]
    · simp
  · rw [Finset.sum_eq_zero, zero_add, ite_eq_left (show 5 = s.val by omega), mul_one]
    · exact isUnit_iff_exists_inv.mpr ⟨c,hc⟩
    · intro u _
      rw [hw u.val (by omega), ite_eq_right (show u.val ≠ s.val by omega)]

theorem unit_pf {R : Type} [CommRing R] (c : R) (hc : 2*c = 1)
    (J : Ideal R) (hnil : ∃ l : ℕ, J^l = ⊥) (D : Matrix (Fin 12) (Fin 12) R)
    (h : ∀ i j, D i j - base (n i) (n j) ∈ J) : IsUnit (pf 6 D) := by
  classical
  have he (i j : Fin 12) :
      Ideal.Quotient.mk J (D i j) = Ideal.Quotient.mk J (base (n i) (n j)) :=
    Ideal.Quotient.eq.mpr (h i j)
  apply (IsNilpotent.isUnit_quotient_mk_iff (I := J) hnil).mp
  unfold pf
  rw [map_sum, Finset.sum_eq_single pairing]
  · rw [ite_eq_left pair_good, map_mul, map_prod]
    apply IsUnit.mul
    · exact ((Equiv.Perm.sign pairing).isUnit.map (Int.castRingHom R)).map (Ideal.Quotient.mk J)
    · apply IsUnit.prod_univ_iff.mpr
      intro i
      rw [he]
      exact (pair_entry c hc i).map _
  · intro σ _ hne
    by_cases hg : good σ
    · have hbad : ∃ i, (σ (b i)).val ≠ (σ (a i)).val + 6 := by
        by_contra! hmatch
        exact hne (pair_unique σ hg hmatch)
      obtain ⟨i, hi⟩ := hbad
      rw [ite_eq_left hg, map_mul, map_prod]
      have hz : Ideal.Quotient.mk J (D (σ (a i)) (σ (b i))) = 0 := by
        rw [he, outside _ _ (hg.1 i) hi, map_zero]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hz, mul_zero]
    · rw [ite_eq_right hg, map_zero]
  · simp

end Graph57
end

theorem Conjectures.LanglandsBridges.MovingPfaffianGraphDerivatives : (by
  classical
  exact
    ∀ (R : Type) [CommRing R] (c : R), 2*c = 1 →
      let V := Fin 14 → R
      let A := Matrix (Fin 14) (Fin 14) R
      let e := fun i : Fin 14 => fun j => if j = i then (1 : R) else 0
      let n := fun i : Fin 12 => e ⟨i.val+2, by omega⟩
      let N := fun v : V => v 0 = 0 ∧ v 1 = 0
      let wedge := fun x y : V => Matrix.of fun i j : Fin 14 => x i * y j - x j * y i
      let base := fun x y : V =>
        (∑ i : Fin 5, wedge x y ⟨i.val+2, by omega⟩ ⟨i.val+8, by omega⟩)
          + 2 * wedge x y 7 13
      let B := fun x y : V =>
        x 2 * y 0 + x 0 * y 2 + 2 * (x 13 * y 13 - x 1 * y 1) +
          ∑ i : Fin 5, (x ⟨i.val+3, by omega⟩ * y ⟨i.val+8, by omega⟩ +
            y ⟨i.val+3, by omega⟩ * x ⟨i.val+8, by omega⟩)
      let m := fun x y : V => c^2 * (B x x * B y y - B x y ^ 2)
      ∀ pf : (r : ℕ) → Matrix (Fin (2*r)) (Fin (2*r)) R → R,
        pf = (fun r D =>
          let a := fun i : Fin r => (⟨2*i.val, by omega⟩ : Fin (2*r))
          let b := fun i : Fin r => (⟨2*i.val+1, by omega⟩ : Fin (2*r))
          ∑ σ : Equiv.Perm (Fin (2*r)),
            if (∀ i, σ (a i) < σ (b i)) ∧ StrictMono (σ ∘ a)
            then ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i, D (σ (a i)) (σ (b i))
            else 0) →
        (∀ x : V, ((∀ y, base x y = 0) ↔ ∃ a b : R, x = a • e 0 + b • e 1)) ∧
        ∀ (f : A → Module.Dual R A) (z : R),
          let W := fun u x y => f u (wedge x y)
          let graph := fun p : V × V => z • wedge (e 0 + p.1) (e 1 + p.2)
          let sol := fun p : V × V =>
            N p.1 ∧ N p.2 ∧
            ∀ i, W (graph p) (e 0+p.1) (n i) = 0 ∧ W (graph p) (e 1+p.2) (n i) = 0
          let big := fun u : A => Matrix.of fun i j => W u (e i) (e j)
          let small := fun u : A => Matrix.of fun i j => W u (n i) (n j)
          (∀ (J : Ideal R),
            ((∃ l : ℕ, J^l = ⊥) → z ∈ J →
             (∀ i j, big 0 i j - base (e i) (e j) ∈ J) →
             (∀ (l : ℕ) (u v : A), ((∀ i j, u i j ∈ J ∧ v i j ∈ J) →
               (∀ i j, u i j - v i j ∈ J^l) →
               ∀ i j, big u i j - big v i j ∈ J^l)) →
             (∃! p, sol p) ∧ ∀ p, (sol p →
               (∀ i, p.1 i ∈ J ∧ p.2 i ∈ J) ∧ IsUnit (pf 6 (small (graph p)))))) ∧
          ∀ (p : V × V), sol p →
            let x := e 0+p.1
            let y := e 1+p.2
            let U := graph p
            let dU := fun (a : R) (v w : V) =>
              a • wedge x y + z • (wedge v y + wedge x w)
            ∀ (v w : V), N v → N w →
              f U (dU 1 v w) * pf 6 (small U) = pf 7 (big U) ∧
              (∀ s : R, s^2 + z^2*m x y + f U (dU 0 v w) = s^2 + z^2*m x y)) := by
  classical
  intro R _ c hc V A e n N wedge base B m pf hpf
  have h : pf = Graph57.pf := by
    rw [hpf]
    funext r D
    unfold Graph57.pf
    dsimp only
    apply Finset.sum_congr rfl
    intro σ _
    split <;> split <;> first | rfl | contradiction
  rw [h]
  refine ⟨Graph57.radical c hc,?_⟩
  intro f z W graph sol big small
  constructor
  · intro J hnil hz h0 hcont
    obtain ⟨L,hN,h1,h2⟩ := Graph57.model c hc
    obtain ⟨hex,hm⟩ := Graph57.fixed L hN h1 h2 f z J hnil hz h0 hcont
    refine ⟨hex,fun p hp => ⟨hm p hp,?_⟩⟩
    exact Graph57.unit_pf c hc J hnil _ (Graph57.mod_base f z J hz h0 hcont p)
  · intro p hp x y U dU v w hv hw
    have h₁ (i : Fin 12) : Graph57.W f U x (n i) = 0 := (hp.2.2 i).1
    have h₂ (i : Fin 12) : Graph57.W f U y (n i) = 0 := (hp.2.2 i).2
    have he : f U (wedge v y + wedge x w) = 0 := by
      rw [map_add]
      change Graph57.W f U v y + Graph57.W f U x w = 0
      rw [Graph57.wflip,Graph57.van_normal f U y h₂ v hv,Graph57.van_normal f U x h₁ w hw,
        neg_zero,zero_add]
    have hd (a : R) : f U (dU a v w) = a * Graph57.W f U x y := by
      unfold dU
      rw [map_add,map_smul,map_smul,he,smul_zero,add_zero]
      rfl
    constructor
    · rw [hd,one_mul]
      exact Graph57.factor f U c hc p.1 p.2 hp.1 hp.2.1 h₁
    · intro s
      rw [hd,zero_mul,add_zero]
