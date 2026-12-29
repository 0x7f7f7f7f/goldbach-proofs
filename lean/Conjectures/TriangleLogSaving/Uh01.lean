import Mathlib
import Conjectures.Goldbach.Baker1966LinearFormsInLogarithms
import Conjectures.TriangleLogSaving.Uh01.Moments

-- Divided differences of monomials, defined without division, with the endpoint identity.
noncomputable section
namespace SharpJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T H g D : ℕ} {x y a b c t ε u v r κ θ B V R K : ℝ}
  {z w s : ℂ} {Z W' : ℕ → ℂ}

def dd (Z : ℕ → ℂ) (i n a : ℕ) : ℂ :=
  match n,a with
  | 0,0 => 1
  | _+1,0 => 0
  | 0,a+1 => Z i * dd Z i 0 a
  | n+1,a+1 => Z i * dd Z i (n+1) a + dd Z (i+1) n a
termination_by a

lemma dd_zero (Z : ℕ → ℂ) (i a : ℕ) : dd Z i 0 a = Z i ^ a := by
  induction a with
  | zero => rw [dd,pow_zero]
  | succ a ih => rw [dd,ih,pow_succ']

lemma dd_vanish (Z : ℕ → ℂ) (i : ℕ) {a : ℕ} (h : a < n) : dd Z i n a = 0 := by
  induction a generalizing n i with
  | zero => cases n with
    | zero => omega
    | succ n => rw [dd]
  | succ a ih =>
    cases n with
    | zero => omega
    | succ n => rw [dd,ih _ (by omega : a < n+1),ih _ (by omega : a < n),mul_zero,zero_add]

lemma dd_edge (Z : ℕ → ℂ) (i n a : ℕ) :
    (Z (i+n+1) - Z i) * dd Z i (n+1) a = dd Z (i+1) n a - dd Z i n a := by
  induction a generalizing i n with
  | zero =>
    rw [dd,mul_zero]
    cases n <;> rw [dd,dd,sub_self]
  | succ a ih =>
    rw [dd]
    cases n with
    | zero =>
      conv_rhs => lhs;rw [dd]
      conv_rhs => rhs;rw [dd]
      linear_combination Z i * ih i 0
    | succ n =>
      conv_rhs => lhs;rw [dd]
      conv_rhs => rhs;rw [dd]
      have h := ih (i+1) n
      rw [show i+1+n+1=i+(n+1)+1 by omega] at h
      linear_combination Z i * ih i (n+1) + h
end SharpJets
end

noncomputable section
namespace SharpJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T H g D : ℕ} {x y a b c t ε u v r κ θ B V R K : ℝ}
  {z w s : ℂ} {Z W' : ℕ → ℂ}

lemma dd_bound (h : ∀ i, ‖Z i‖ ≤ 1) (i n a : ℕ) : ‖dd Z i n a‖ ≤ 2^a := by
  induction a generalizing n i with
  | zero =>
    cases n <;> rw [dd] <;> simp
  | succ a ih =>
    have h1 : ‖Z i * dd Z i n a‖ ≤ 2^a := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (h i)).trans (ih i n)
    cases n with
    | zero => rw [dd,pow_succ];linarith [norm_nonneg (Z i * dd Z i 0 a)]
    | succ n =>
      rw [dd,pow_succ]
      exact (norm_add_le _ _).trans (by linarith [ih (i+1) n])

lemma dd_map (i n a k : ℕ) (h : ∀ l, i ≤ l → l ≤ i+n → W' (k+l) = z * Z l) :
    z^n * dd W' (k+i) n a = z^a * dd Z i n a := by
  induction a generalizing n i with
  | zero => cases n <;> rw [dd,dd]; simp
  | succ a ih =>
    cases n with
    | zero =>
      rw [dd_zero,dd_zero,h i le_rfl (by omega),mul_pow,pow_zero,one_mul]
    | succ n =>
      rw [dd]
      conv_rhs => rhs;rw [dd]
      rw [h i le_rfl (by omega)]
      have ht := ih (i+1) n (fun l hl hu => h l (by omega) (by omega))
      rw [← Nat.add_assoc] at ht
      rw [pow_succ z a]
      linear_combination z * Z i * ih i (n+1) h + z * ht

def prepend (z : ℂ) (Z : ℕ → ℂ) (k : ℕ) := if k = 0 then z else Z (k-1)

lemma dd_shift (z : ℂ) (Z : ℕ → ℂ) (n a : ℕ) :
    dd (prepend z Z) 1 n a = dd Z 0 n a := by
  simpa using dd_map (Z:=Z) (W':=prepend z Z) (z:=1) 0 n a 1
    (fun l _ _ => by simp [prepend, Nat.add_comm])
end SharpJets
end

-- Linear extension and Newton extrapolation. The target itself may be one of the nodes.
noncomputable section
namespace SharpJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T H g D : ℕ} {x y a b c t ε u v r κ θ B V R K : ℝ}
  {z w s : ℂ} {Z W' : ℕ → ℂ}

variable {ι : Type} {S : Finset ι} {c₀ : ι → ℂ} {e : ι → ℕ}

def block (S : Finset ι) (c₀ : ι → ℂ) (e : ι → ℕ) (Z : ℕ → ℂ) (i n : ℕ) :=
  ∑ k ∈ S, c₀ k * dd Z i n (e k)

lemma block_zero (Z : ℕ → ℂ) (i : ℕ) :
    block S c₀ e Z i 0 = ∑ k ∈ S, c₀ k * Z i ^ e k := by
  simp only [block,dd_zero]

lemma block_edge (Z : ℕ → ℂ) (i n : ℕ) :
    (Z (i+n+1) - Z i) * block S c₀ e Z i (n+1) =
      block S c₀ e Z (i+1) n - block S c₀ e Z i n := by
  rw [block,block,block,Finset.mul_sum,← sum_sub_distrib]
  refine sum_congr rfl (fun k _ => ?_)
  rw [mul_left_comm,dd_edge,mul_sub]

lemma block_newton (Z : ℕ → ℂ) (z : ℂ) (n : ℕ) :
    block S c₀ e (prepend z Z) 0 n = block S c₀ e Z 0 n +
      (z-Z n)*block S c₀ e (prepend z Z) 0 (n+1) := by
  have he := block_edge (S:=S) (c₀:=c₀) (e:=e) (prepend z Z) 0 n
  have h1 : block S c₀ e (prepend z Z) 1 n = block S c₀ e Z 0 n := by
    simp only [block,dd_shift]
  rw [zero_add,h1,show prepend z Z (n+1) = Z n by simp [prepend],
    show prepend z Z 0=z by simp [prepend]] at he
  linear_combination he

lemma interp (he : ∀ i ∈ S, e i < D) (hr : 0 ≤ r) (hb : 0 ≤ b)
    (hz : ∀ i < D, ‖z-Z i‖ ≤ r) (hs : ∀ n < D, ‖block S c₀ e Z 0 n‖ ≤ b) :
    ‖∑ i ∈ S, c₀ i * z ^ e i‖ ≤ b*(1+r)^D := by
  have h0 : ∀ k n : ℕ, n+k = D →
      ‖block S c₀ e (prepend z Z) 0 n‖ ≤ b*(1+r)^k := by
    intro k
    induction k with
    | zero =>
      intro n h
      have hh : block S c₀ e (prepend z Z) 0 n = 0 := by
        exact sum_eq_zero (fun i hi => by rw [dd_vanish _ _ (by have := he i hi;omega),mul_zero])
      rw [hh,norm_zero,pow_zero,mul_one]
      exact hb
    | succ k ih =>
      intro n h
      have hn : n < D := by omega
      rw [block_newton,pow_succ]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      refine (add_le_add (hs n hn) (mul_le_mul (hz _ hn) (ih (n+1) (by omega))
        (norm_nonneg _) hr)).trans ?_
      have h1 := one_le_pow₀ (show 1 ≤ 1+r by linarith) (n:=k)
      nlinarith [mul_le_mul_of_nonneg_left h1 hb]
  simpa only [block_zero,show prepend z Z 0=z by simp [prepend]] using h0 D 0 (zero_add _)
end SharpJets
end

-- For separated nodes, retain the factorial in the divided difference bound.
noncomputable section
namespace SharpJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T H g D : ℕ} {x y a b c t ε u v r κ θ B V R K : ℝ}
  {z w s : ℂ} {Z W' : ℕ → ℂ}

def Space (Z : ℕ → ℂ) (D : ℕ) (a : ℝ) :=
  ∀ i n : ℕ, i+n+1 < D → (n+1:ℝ) ≤ D*Real.exp a*‖Z (i+n+1)-Z i‖

variable {ι : Type} {S : Finset ι} {c₀ : ι → ℂ} {e : ι → ℕ}

lemma small_block (hz : Space Z D a) (hb : 0 ≤ b)
    (he : ∀ i < D, ‖block S c₀ e Z i 0‖ ≤ b)
    (hi : i+n < D) :
    ‖block S c₀ e Z i n‖ ≤ b * Real.exp (2*D + a*n) := by
  have h : ∀ n i : ℕ, i+n < D → ‖block S c₀ e Z i n‖ * n.factorial ≤
      b * (2*(D:ℝ))^n * Real.exp (a*n) := by
    intro n
    induction n with
    | zero => intro j hj;simpa using he j hj
    | succ n ih =>
      intro j hj
      have h1 := ih j (by omega)
      have h2 := ih (j+1) (by omega)
      have h3 := hz j n (by omega)
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,← mul_assoc]
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))
        (Nat.cast_nonneg _)).trans ?_
      rw [← mul_assoc, mul_comm ‖block S c₀ e Z j (n+1)‖,
        mul_assoc _ ‖block S c₀ e Z j (n+1)‖,mul_comm ‖block S c₀ e Z j (n+1)‖,
        ← norm_mul,block_edge,mul_assoc]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (norm_sub_le _ _)
        (Nat.cast_nonneg _)) (by positivity)).trans ?_
      rw [add_mul]
      refine (mul_le_mul_of_nonneg_left (add_le_add h2 h1) (by positivity)).trans ?_
      rw [pow_succ,mul_add a,Real.exp_add]
      exact le_of_eq (by rw [mul_one];ring)
  have hn : (0:ℝ) < n.factorial := by positivity
  rw [← mul_div_cancel_right₀ ‖block S c₀ e Z i n‖ hn.ne']
  refine (div_le_div_of_nonneg_right (h n i hi) hn.le).trans ?_
  rw [Real.exp_add]
  have h1 := Real.pow_div_factorial_le_exp (2*D) (by positivity) n
  convert mul_le_mul_of_nonneg_left h1 (show 0 ≤ b*Real.exp (a*n) by positivity) using 1 <;> ring
end SharpJets
end

-- Extrapolate a polynomial from the unit interval to a complex point of size at most 100 V.
noncomputable section
namespace SharpJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T H g D : ℕ} {x y a b c t ε u v r κ θ B V R K : ℝ}
  {z w s : ℂ} {Z W' : ℕ → ℂ}

def grid (D i : ℕ) : ℂ := ((i:ℝ)/D:ℝ)

lemma grid_mem (hi : i < D) : (i:ℝ)/D ∈ Set.Icc (0:ℝ) 1 := by
  exact ⟨by positivity,div_le_one_of_le₀ (by exact_mod_cast hi.le) (Nat.cast_nonneg _)⟩

lemma grid_space (D : ℕ) : Space (grid D) D 0 := by
  intro i n hi
  have hd : (0:ℝ)<D := by exact_mod_cast (show 0 < D by omega)
  rw [grid,grid,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,← sub_div]
  push_cast
  rw [show (i:ℝ)+n+1-i=n+1 by ring,abs_of_nonneg (by positivity),Real.exp_zero,mul_one,
    mul_div_cancel₀ _ hd.ne']

lemma grid_interp {ι : Type} {S : Finset ι} {c₀ : ι → ℂ} {e : ι → ℕ}
    (he : ∀ i ∈ S, e i < D) (hv : 1 ≤ V) (hz : ‖z‖ ≤ 100*V)
    (hs : ∀ x ∈ Set.Icc (0:ℝ) 1, ‖∑ i ∈ S, c₀ i * (x:ℂ)^e i‖ ≤
      Real.exp (-(10+Real.log V)*D)) :
    ‖∑ i ∈ S, c₀ i * z ^ e i‖ ≤ Real.exp (-(D:ℝ)) := by
  have hb : ∀ i < D, ‖block S c₀ e (grid D) i 0‖ ≤ Real.exp (-(10+Real.log V)*D) := by
    intro j hj
    rw [block_zero]
    exact hs _ (grid_mem hj)
  have hc : ∀ n < D, ‖block S c₀ e (grid D) 0 n‖ ≤
      Real.exp (-(10+Real.log V)*D)*Real.exp (2*D) := by
    intro k hk
    simpa using small_block (i:=0) (n:=k) (grid_space D) (Real.exp_pos _).le hb (by omega)
  have h1 : ∀ i < D, ‖z-grid D i‖ ≤ 100*V+1 := by
    intro j hj
    refine (norm_sub_le _ _).trans (add_le_add hz ?_)
    rw [grid,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (grid_mem hj).1]
    exact (grid_mem hj).2
  have he1 : 102 ≤ Real.exp 7 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) Real.exp_one_gt_two.le 7
    rw [← Real.exp_nat_mul] at h
    norm_num at h
    linarith
  have h2 : 1+(100*V+1) ≤ Real.exp (7+Real.log V) := by
    rw [Real.exp_add,Real.exp_log (by linarith)]
    nlinarith
  refine (interp he (by linarith) (by positivity) h1 hc).trans ?_
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h2 D) (by positivity)).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add]
  exact le_of_eq (by congr 1;ring)
end SharpJets
end

-- The same estimate for sums of exponentials via a Taylor polynomial of order proportional to x V.
noncomputable section
namespace SharpJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T H g D : ℕ} {x y a b c t ε u v r κ θ B V R K : ℝ}
  {z w s : ℂ} {Z W' : ℕ → ℂ}

variable {ι : Type} {S : Finset ι} {c₀ : ι → ℂ} {f : ι → ℝ}

def series (S : Finset ι) (c₀ : ι → ℂ) (f : ι → ℝ) (s : ℂ) :=
  ∑ i ∈ S, c₀ i * Complex.exp (s*f i)

def trunc (S : Finset ι) (c₀ : ι → ℂ) (f : ι → ℝ) (D : ℕ) (s : ℂ) :=
  ∑ i ∈ S, c₀ i * truncE D (s*f i)

def tcoef (c₀ : ι → ℂ) (f : ι → ℝ) (i : ι × ℕ) :=
  c₀ i.1 * (f i.1:ℂ)^i.2 / i.2.factorial

lemma trunc_eq (s : ℂ) : trunc S c₀ f D s =
    ∑ i ∈ S ×ˢ range D, tcoef c₀ f i * s^i.2 := by
  rw [trunc,sum_product]
  refine sum_congr rfl (fun i _ => ?_)
  rw [truncE,Finset.mul_sum]
  refine sum_congr rfl (fun j _ => ?_)
  simp only [tcoef,mul_pow]
  ring

lemma trunc_dist (hf : ∀ i ∈ S, |f i| ≤ x) (hc : ∑ i ∈ S, ‖c₀ i‖ ≤ Real.exp (2*x))
    (ha : 0 ≤ a) (hd : 1+2*x ≤ D)
    (hs : ‖s‖ * x ≤ D * Real.exp (-1-a)) :
    ‖series S c₀ f s - trunc S c₀ f D s‖ ≤ Real.exp ((1-a)*D) := by
  rw [series,trunc,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ S, ‖c₀ i‖ * (2*Real.exp (-a*D)) := by
      refine sum_le_sum (fun i hi => ?_)
      rw [← mul_sub,norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have h : ‖s*(f i:ℂ)‖ ≤ D * Real.exp (-1-a) := by
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left (hf i hi) (norm_nonneg _)).trans hs
      convert tail (r:=a*D/10) ha (by linarith) h using 3
      ring
    _ ≤ Real.exp (2*x) * (Real.exp 1 * Real.exp (-a*D)) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul hc (mul_le_mul_of_nonneg_right Real.exp_one_gt_two.le
        (by positivity)) (by positivity) (by positivity)
    _ ≤ _ := by rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp];linarith
end SharpJets
end

noncomputable section
namespace SharpJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T H g D : ℕ} {x y a b c t ε u v r κ θ B V R K : ℝ}
  {z w s : ℂ} {Z W' : ℕ → ℂ}

lemma merge_exp (ha : a+1 ≤ b) : Real.exp a + Real.exp a ≤ Real.exp b := by
  calc
    _ ≤ Real.exp a * Real.exp 1 := by
      nlinarith [Real.exp_pos a,Real.exp_one_gt_two]
    _ ≤ _ := by rw [← Real.exp_add];exact Real.exp_le_exp.mpr ha

lemma radius_real (hv : 1 ≤ V) (hx : 1 ≤ x) (hd : 10000000*x*V ≤ D)
    (ht : t ∈ Set.Icc (0:ℝ) 1) : ‖(t:ℂ)‖ * x ≤ D * Real.exp (-1-(12+Real.log V)) := by
  have h1 : Real.exp 13 ≤ 10000000 := by
    have h := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le 13
    rw [← Real.exp_nat_mul] at h
    norm_num at h
    linarith
  have h2 : 0 < V := by linarith
  have h3 : 0 < x := by linarith
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
  refine (mul_le_of_le_one_left h3.le ht.2).trans ?_
  apply le_of_mul_le_mul_right _ (Real.exp_pos (13+Real.log V))
  rw [mul_assoc (D:ℝ),← Real.exp_add,show -1-(12+Real.log V)+(13+Real.log V)=0 by ring,
    Real.exp_zero,mul_one,Real.exp_add,Real.exp_log h2]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 h2.le) h3.le).trans
    (by linarith)

lemma radius_complex (hv : 1 ≤ V) (hx : 1 ≤ x) (hd : 10000000*x*V ≤ D)
    (hs : ‖s‖ ≤ 100*V) : ‖s‖ * x ≤ D * Real.exp (-1-2) := by
  have h2 : 0 < V := by linarith
  have h3 : 0 < x := by linarith
  refine (mul_le_mul_of_nonneg_right hs h3.le).trans ?_
  apply le_of_mul_le_mul_right _ (Real.exp_pos 3)
  rw [mul_assoc (D:ℝ),← Real.exp_add,show (-1-2+3:ℝ)=0 by norm_num,Real.exp_zero,mul_one]
  have ht : Real.exp 3 ≤ 27 := by
    have h := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le 3
    rw [← Real.exp_nat_mul] at h
    norm_num at h
    linarith
  linarith [mul_le_mul_of_nonneg_left ht (mul_pos h2 h3).le,mul_pos h2 h3]
end SharpJets
end

noncomputable section
namespace SharpJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T H g D : ℕ} {x y a b c t ε u v r κ θ B V R K : ℝ}
  {z w s : ℂ} {Z W' : ℕ → ℂ}

lemma propagate {ι : Type} {S : Finset ι} {c₀ : ι → ℂ} {f : ι → ℝ}
    (hv : 1 ≤ V) (hx : 1 ≤ x) (hd : 10000000*x*V ≤ D)
    (hf : ∀ i ∈ S, |f i| ≤ x) (hc : ∑ i ∈ S, ‖c₀ i‖ ≤ Real.exp (2*x))
    (hs : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖series S c₀ f t‖ ≤ Real.exp (-(11+Real.log V)*D))
    (hz : ‖z‖ ≤ 100*V) :
    ‖series S c₀ f z‖ ≤ Real.exp (-1000*x*V) := by
  have h1 : 1+2*x ≤ D := by nlinarith
  have h2 : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖trunc S c₀ f D t‖ ≤ Real.exp (-(10+Real.log V)*D) := by
    intro t ht
    have he := trunc_dist hf hc (show 0 ≤ 12+Real.log V by linarith [Real.log_nonneg hv]) h1
      (radius_real hv hx hd ht)
    rw [show (1-(12+Real.log V))= -(11+Real.log V) by ring] at he
    refine (norm_le_norm_add_norm_sub (series S c₀ f t) (trunc S c₀ f D t)).trans
      ((add_le_add (hs t ht) he).trans (merge_exp ?_))
    linarith
  simp_rw [trunc_eq] at h2
  have ht : ‖trunc S c₀ f D z‖ ≤ Real.exp (-(D:ℝ)) := by
    rw [trunc_eq]
    exact grid_interp (fun i hi => mem_range.mp (mem_product.mp hi).2) hv hz h2
  have he := trunc_dist hf hc (show (0:ℝ)≤2 by norm_num) h1 (radius_complex hv hx hd hz)
  rw [norm_sub_rev,show (1-2)*(D:ℝ)= -(D:ℝ) by ring] at he
  exact (norm_le_norm_add_norm_sub (trunc S c₀ f D z) (series S c₀ f z)).trans ((add_le_add ht he).trans (merge_exp (by nlinarith)))
end SharpJets
end

-- Close nodes are treated in groups. Across distinct groups we can afford exponential losses in V.
noncomputable section
namespace SharpJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T H g D : ℕ} {x y a b c t ε u v r κ θ B V R K : ℝ}
  {z w s : ℂ} {Z W' : ℕ → ℂ}

variable {ι : Type} {S : Finset ι} {c₀ : ι → ℂ} {e : ι → ℕ}

lemma cross_groups (hv : 1 ≤ V) (hs : ∀ i n, i+n < D →
    ‖block S c₀ e Z i n‖ ≤ Real.exp (-1000*x*V) ∨ Real.exp (-30*V) ≤ ‖Z (i+n)-Z i‖)
    (hi : i+n < D) :
    ‖block S c₀ e Z i n‖ ≤ Real.exp (-1000*x*V+32*V*n) := by
  induction n generalizing i with
  | zero =>
    rcases hs i 0 hi with h|h
    · simpa using h
    · simp at h;exact ((Real.exp_pos _).not_ge h).elim
  | succ n ih =>
    rcases hs i (n+1) hi with h|h
    · exact h.trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right
        (by have hv0 : 0 ≤ V := by linarith
            positivity)))
    have h1 := ih (i:=i) (by omega)
    have h2 := ih (i:=i+1) (by omega)
    apply le_of_mul_le_mul_left _ (Real.exp_pos (-30*V))
    refine (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans ?_
    rw [← norm_mul,← Nat.add_assoc i n 1,block_edge,← Real.exp_add]
    exact (norm_sub_le _ _).trans ((add_le_add h2 h1).trans
      (merge_exp (by push_cast;linarith)))

lemma group_impossible (hx : 1 ≤ x) (hv : 1 ≤ V) (hd : (D:ℝ) ≤ 7*x)
    (hz : ∀ i < D, ‖Z i‖ = 1) (he : ∀ i ∈ S, e i < D)
    (hc : (∑ i ∈ S, c₀ i) = 1)
    (hs : ∀ i n, i+n < D →
      ‖block S c₀ e Z i n‖ ≤ Real.exp (-1000*x*V) ∨ Real.exp (-30*V) ≤ ‖Z (i+n)-Z i‖) :
    False := by
  have h1 : ∀ i < D, ‖(1:ℂ)-Z i‖ ≤ 2 := by
    intro i hi
    exact (norm_sub_le _ _).trans (by rw [norm_one,hz i hi];norm_num)
  have h2 : ∀ n < D, ‖block S c₀ e Z 0 n‖ ≤ Real.exp (-100*x*V) := by
    intro n hn
    have h : (n:ℝ) ≤ 7*x := (Nat.cast_le.mpr hn.le).trans hd
    exact (cross_groups hv hs (by omega)).trans (Real.exp_le_exp.mpr (by nlinarith))
  have h3 := interp he (by norm_num) (Real.exp_pos _).le h1 h2
  simp only [one_pow,mul_one,hc,norm_one] at h3
  have h4 : (1:ℝ) ≤ Real.exp (-100*x*V)*Real.exp 2^D :=
    h3.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num)
      (show 1+2 ≤ Real.exp 2 by linarith [Real.add_one_le_exp 2]) _) (by positivity))
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.one_le_exp_iff] at h4
  nlinarith
end SharpJets
end

-- Rotation estimates. The elementary lower bound for a difference of distinct powers suffices here.
noncomputable section
namespace SharpJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T H g D : ℕ} {x y a b c t ε u v r κ θ B V R K : ℝ}
  {z w s : ℂ} {Z W' : ℕ → ℂ}

lemma wave_exp (x : ℝ) : wave x = Complex.exp ((x*(2*Real.pi):ℝ)*Complex.I) := by
  unfold wave
  push_cast
  congr 1
  ring

lemma wave_norm_one (x : ℝ) : ‖wave x‖ = 1 := by rw [wave_exp,Complex.norm_exp_ofReal_mul_I]

lemma wave_0 : wave 0 = 1 := by simp [wave]

lemma wave_dist (x y : ℝ) : ‖wave x - wave y‖ = ‖wave (x-y) - 1‖ := by
  rw [← mul_one ‖wave (x-y)-1‖,← wave_norm_one y,← norm_mul,sub_mul,
    ← wave_add,sub_add_cancel,one_mul]

lemma wave_upper (x : ℝ) : ‖wave x - 1‖ ≤ 8*|x| := by
  rw [wave_exp,mul_comm _ Complex.I]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (show 0 < 2*Real.pi by positivity)]
  nlinarith [Real.pi_lt_four,abs_nonneg x]

lemma wave_low (hx : 0 ≤ x) (hx' : x ≤ 1/2) : x ≤ ‖wave x - 1‖ := by
  have e : ‖wave x - 1‖ = ‖wave (x/2) - wave (-(x/2))‖ := by
    rw [wave_dist,show x/2- -(x/2)=x by ring]
  rw [e]
  refine le_trans ?_ (Complex.abs_im_le_norm _)
  rw [Complex.sub_im,wave_exp,wave_exp,Complex.exp_ofReal_mul_I_im,
    Complex.exp_ofReal_mul_I_im,neg_mul,Real.sin_neg,show x/2 * (2*Real.pi) = x*Real.pi by ring]
  have hπ := Real.pi_pos
  have he := Real.mul_le_sin (show 0 ≤ x*Real.pi by positivity)
    (by nlinarith : x*Real.pi ≤ Real.pi/2)
  rw [show 2 / Real.pi * (x*Real.pi) = 2*x by field_simp] at he
  exact (show x ≤ Real.sin (x*Real.pi) - -Real.sin (x*Real.pi) by linarith).trans (le_abs_self _)

lemma wave_lower (hx : |x| ≤ 1/2) : |x| ≤ ‖wave x - 1‖ := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h] at hx ⊢;exact wave_low h hx
  rw [abs_of_nonpos h] at hx ⊢
  have he := wave_low (neg_nonneg.mpr h) hx
  rwa [← zero_sub x,← wave_dist,wave_0,norm_sub_rev,zero_sub] at he
end SharpJets
end

noncomputable section
namespace SharpJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T H g D : ℕ} {x y a b c t ε u v r κ θ B V R K : ℝ}
  {z w s : ℂ} {Z W' : ℕ → ℂ}

lemma exp_gap (hx : x ≤ b) (he : Real.exp y + 1 ≤ Real.exp x) :
    1 ≤ Real.exp b * (x-y) := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y-x)) (Real.exp_pos x).le
  rw [← Real.exp_add,add_sub_cancel] at h
  have hh : 1 ≤ Real.exp x * (x-y) := by linarith
  have hxy : y ≤ x := Real.exp_le_exp.mp (by linarith)
  exact hh.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx) (sub_nonneg.mpr hxy))

lemma exp_sep (hx : x ≤ b) (hy : y ≤ b) (hx' : Real.exp x = i)
    (hy' : Real.exp y = j) (he : x ≠ y) : 1 ≤ Real.exp b * |x-y| := by
  have hne : i ≠ j := fun e => he (Real.exp_injective (hx'.trans (e ▸ hy'.symm)))
  rcases hne.lt_or_gt with h|h
  · have hh := exp_gap hy (y:=x) (by rw [hx',hy'];exact_mod_cast h)
    rw [abs_sub_comm]
    exact hh.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
  have hh := exp_gap hx (y:=y) (by rw [hx',hy'];exact_mod_cast h)
  exact hh.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))

lemma rotation_sep {q : ℕ} (hv : 1 ≤ V) (hq : 0 < q) (hg : (q:ℝ) ≤ 5*V) :
    Real.exp (-12*V) ≤ ‖wave (q*α)-1‖ := by
  let p := ⌊q*α+1/2⌋₊
  have ht := α_pos
  have hu := α_lt
  have h1 : (p:ℝ) ≤ q*α+1/2 := Nat.floor_le (by positivity)
  have h2 : q*α+1/2 < (p:ℝ)+1 := Nat.lt_floor_add_one _
  have hp : (p:ℝ) ≤ q := by
    have hq' : (0:ℝ) < q := by exact_mod_cast hq
    have hh : p < q+1 := by exact_mod_cast (show (p:ℝ) < q+1 by nlinarith)
    exact_mod_cast Nat.lt_succ_iff.mp hh
  have hx : q*Real.log 2 ≤ 10*V := by
    nlinarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have hy : p*Real.log 3 ≤ 10*V := by
    nlinarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<3 by norm_num)]
  have hh := Real.log_pos (show (1:ℝ)<3 by norm_num)
  have hne : q*Real.log 2 ≠ p*Real.log 3 := by
    rw [← sub_ne_zero,← δ_eq]
    exact mul_ne_zero (δ_ne _ hq) hh.ne'
  have he := exp_sep (i:=2^q) (j:=3^p) hx hy
    (by rw [Real.exp_nat_mul,Real.exp_log (by norm_num)];norm_cast)
    (by rw [Real.exp_nat_mul,Real.exp_log (by norm_num)];norm_cast) hne
  rw [← δ_eq,abs_mul,abs_of_pos hh] at he
  have h3 : Real.log 3 ≤ Real.exp (2*V) := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<3 by norm_num),Real.add_one_le_exp (2*V)]
  rw [wave_eq (x:=q*α) (y:=δ p q) (k:=p) (by unfold δ;push_cast;ring)]
  refine le_trans ?_ (wave_lower (by unfold δ;rw [abs_le];constructor <;> linarith))
  rw [neg_mul,Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos _),
    show 12*V=10*V+2*V by ring,Real.exp_add]
  linarith [mul_le_mul_of_nonneg_left h3
    (show 0 ≤ Real.exp (10*V) * |δ p q| by positivity)]
end SharpJets
end

noncomputable section
namespace SharpJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T H g D : ℕ} {x y a b c t ε u v r κ θ B V R K : ℝ}
  {z w s : ℂ} {Z W' : ℕ → ℂ}

def spin (r : ℝ) (k : ℕ) := wave ((r+k)*α)
def spread (Z : ℕ → ℂ) (m : ℕ) (r : ℝ) (i : ℕ) := spin r (i/m) * Z (i % m)

lemma spin_one (r : ℝ) (k : ℕ) : ‖spin r k‖ = 1 := wave_norm_one _

lemma spin_gap (hv : 1 ≤ V) (hg : (g:ℝ) ≤ 5*V) (hij : i < j) (hj : j < g) :
    Real.exp (-12*V) ≤ ‖spin r j-spin r i‖ := by
  have h1 : (↑(j-i):ℝ) ≤ 5*V := (Nat.cast_le.mpr (by omega : j-i ≤ g)).trans hg
  rw [spin,spin,wave_dist,show (r+j)*α-(r+i)*α=↑(j-i)*α by rw [Nat.cast_sub hij.le];ring]
  exact rotation_sep hv (by omega) h1

lemma spread_gap (hv : 1 ≤ V) (hb : 100*V ≤ B) (hg : (g:ℝ) ≤ 5*V)
    (hz : ∀ i < m, ‖Z i-1‖ ≤ 8*Real.exp (-B))
    (hm : 0 < m) (hij : i/m < j/m) (hj : j < g*m) :
    Real.exp (-30*V) ≤ ‖spread Z m r j-spread Z m r i‖ := by
  have hπ := spin_gap (r:=r) hv hg hij ((Nat.div_lt_iff_lt_mul hm).mpr hj)
  have h1 (k : ℕ) : ‖spread Z m r k-spin r (k/m)‖ ≤ 8*Real.exp (-B) := by
    rw [spread,← mul_sub_one,norm_mul,spin_one,one_mul]
    exact hz _ (Nat.mod_lt _ hm)
  have he : Real.exp (-30*V)+16*Real.exp (-B) ≤ Real.exp (-12*V) := by
    have h0 : Real.exp (-B) ≤ Real.exp (-30*V) := Real.exp_le_exp.mpr (by linarith)
    rw [show -12*V=-30*V+18*V by ring,Real.exp_add]
    have h2 : 17 ≤ Real.exp (18*V) := by linarith [Real.add_one_le_exp (18*V)]
    nlinarith [Real.exp_pos (-30*V)]
  have h2 := (norm_sub_le _ _).trans (add_le_add (h1 j) (h1 i))
  have h4 := norm_sub_le (spread Z m r j-spread Z m r i)
    ((spread Z m r j-spin r (j/m))-(spread Z m r i-spin r (i/m)))
  rw [show spread Z m r j-spread Z m r i -
    ((spread Z m r j-spin r (j/m))-(spread Z m r i-spin r (i/m))) =
    spin r (j/m)-spin r (i/m) by abel] at h4
  linarith
end SharpJets
end

-- Flatten the groups into a single sequence for Newton extrapolation.
noncomputable section
namespace SharpJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T H g D : ℕ} {x y a b c t ε u v r κ θ B V R K : ℝ}
  {z w s : ℂ} {Z W' : ℕ → ℂ}

lemma spread_at (hl : l < m) :
    spread Z m r (k*m+l) = spin r k * Z l := by
  have hm : 0 < m := by omega
  unfold spread
  rw [Nat.add_comm,Nat.add_mul_div_right _ _ hm,Nat.div_eq_of_lt hl,zero_add,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hl]

lemma indexes (hm : 0 < m) (hi : i+n < g*m) (he : i/m = (i+n)/m) :
    ∃ k l, k < g ∧ l+n < m ∧ i=k*m+l := by
  have hk := (Nat.div_lt_iff_lt_mul hm).mpr hi
  refine ⟨i/m,i % m,by omega,?_,by have := Nat.mod_add_div i m;nlinarith⟩
  have h := Nat.mod_add_div (i+n) m
  rw [← he] at h
  have h' := Nat.mod_add_div i m
  have h2 := Nat.mod_lt (i+n) hm
  omega

lemma spread_block {ι : Type} {S : Finset ι} {c₀ : ι → ℂ} {e : ι → ℕ}
    (r : ℝ) (k : ℕ) (hi : i+n < m) :
    ‖block S c₀ e (spread Z m r) (k*m+i) n‖ =
    ‖∑ a ∈ S, c₀ a * spin r k ^ e a * dd Z i n (e a)‖ := by
  rw [← one_mul ‖block _ _ _ _ _ _‖,
    ← show ‖spin r k ^ n‖ = 1 by rw [norm_pow,spin_one,one_pow],← norm_mul]
  congr 1
  rw [block,Finset.mul_sum]
  refine sum_congr rfl (fun a _ => ?_)
  rw [mul_left_comm, dd_map (Z:=Z) (z:=spin r k) i n (e a) (k*m)
    (fun l _ hl => spread_at (by omega)),mul_assoc]

lemma clustered {ι : Type} {S : Finset ι} {c₀ : ι → ℂ} {e : ι → ℕ}
    (hv : 1 ≤ V) (hx : 1 ≤ x) (hb : 100*V ≤ B) (hg : (g:ℝ) ≤ 5*V)
    (hm : 0 < m) (hd : (↑(g*m):ℝ) ≤ 7*x) (he : ∀ i ∈ S, e i < g*m)
    (hc : (∑ i ∈ S, c₀ i) = 1)
    (h1 : ∀ i, ‖Z i‖ = 1) (hz : ∀ i < m, ‖Z i-1‖ ≤ 8*Real.exp (-B))
    (hs : ∀ k < g, ∀ i n, i+n < m →
      ‖∑ a ∈ S, c₀ a * spin r k ^ e a * dd Z i n (e a)‖ ≤ Real.exp (-1000*x*V)) :
    False := by
  refine group_impossible (Z:=spread Z m r) hx hv hd
    (fun _ _ => by rw [spread,norm_mul,spin_one,h1,mul_one]) he hc ?_
  intro i n hi
  rcases (Nat.div_le_div_right (show i ≤ i+n by omega) : i/m ≤ (i+n)/m).eq_or_lt with h|h
  · obtain ⟨k,l,hk,hl,rfl⟩ := indexes hm hi h
    exact Or.inl ((spread_block r k hl).trans_le (hs k hk _ _ hl))
  exact Or.inr (spread_gap hv hb hg hz hm h hi)
end SharpJets
end

-- Pigeonhole the integer times for a narrow arc of phases, retaining an ordered subsequence.
noncomputable section
namespace SharpJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T H g D : ℕ} {x y a b c t ε u v r κ θ B V R K : ℝ}
  {z w s : ℂ} {Z W' : ℕ → ℂ}

lemma many_one (H m : ℕ) (P : ℕ → ℕ → Prop)
    (h : ∀ i, ∃ j ≤ H, P i j) :
    ∃ j ≤ H, ∃ f : ℕ → ℕ, (∀ i < m, f i < (H+1)*m ∧ P (f i) j) ∧
      ∀ i n, i+n < m → f i+n ≤ f (i+n) := by
  choose g hg hp using h
  obtain ⟨j,hj,hh⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s:=range ((H+1)*m)) (t:=range (H+1)) (f:=g) (n:=m)
    (fun i _ => mem_range.mpr (Nat.lt_succ_iff.mpr (hg i))) (by simp) (by simp)
  let S := (range ((H+1)*m)).filter (fun i => g i = j)
  let f := fun i => if hi : i < S.card then S.orderEmbOfFin rfl ⟨i,hi⟩ else 0
  refine ⟨j,Nat.lt_succ_iff.mp (mem_range.mp hj),f,?_,?_⟩
  · intro i hi
    have he : f i ∈ S := by
      rw [show f i = S.orderEmbOfFin rfl ⟨i,hi.trans_le hh⟩ by
        unfold f;rw [dite_eq_left (hi.trans_le hh)]]
      exact orderEmbOfFin_mem _ _ _
    obtain ⟨hu,hv⟩ := mem_filter.mp he
    exact ⟨mem_range.mp hu,hv ▸ hp (f i)⟩
  intro i n hi
  induction n with
  | zero => simp
  | succ n ih =>
    have ht : f (i+n) < f (i+n+1) := by
      have h1 : i+n+1 < S.card := hi.trans_le hh
      have h2 : i+n < S.card := by omega
      unfold f
      rw [dite_eq_left h2,dite_eq_left h1]
      exact (S.orderEmbOfFin rfl).strictMono (by exact Fin.mk_lt_mk.mpr (by omega))
    specialize ih (by omega)
    rw [← Nat.add_assoc i n 1]
    omega

def angle (m : ℕ) (B : ℝ) (i : ℕ) := i/(m*Real.exp (2*B))

lemma angle_le (hb : B=Real.log ((H:ℝ)+1)) (hi : i < (H+1)*m) :
    |angle m B i| ≤ Real.exp (-B) := by
  have hm : 0 < m := by by_contra! e;rw [Nat.eq_zero_of_le_zero e,mul_zero] at hi;omega
  have h1 : (i:ℝ) < (H+1:ℝ)*m := by exact_mod_cast hi
  rw [angle,abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
  rw [mul_left_comm,← Real.exp_add,show -B+2*B=B by ring,hb,
    Real.exp_log (by positivity),mul_comm]
  exact h1.le
end SharpJets
end

noncomputable section
namespace SharpJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T H g D : ℕ} {x y a b c t ε u v r κ θ B V R K : ℝ}
  {z w s : ℂ} {Z W' : ℕ → ℂ}

lemma pigeon (m : ℕ) (h1 : 10 ≤ B) (hb : B = Real.log ((H:ℝ)+1))
    (P : ℂ → ℕ → Prop) (h : ∀ z : ℂ, ‖z‖=1 → ∃ j ≤ H, P z j) :
    ∃ j ≤ H, ∃ Z : ℕ → ℂ, (∀ i, ‖Z i‖ = 1) ∧ (∀ i < m, ‖Z i-1‖ ≤ 8*Real.exp (-B)) ∧
      Space Z m (2*B) ∧ ∀ i < m, P (Z i) j := by
  obtain ⟨j,hj,f,hf,hg⟩ := many_one H m (fun i => P (wave (angle m B i)))
    (fun i => h _ (wave_norm_one _))
  refine ⟨j,hj,fun i => wave (angle m B (f i)),fun _ => wave_norm_one _,?_,?_,
    fun i hi => (hf i hi).2⟩
  · intro i hi
    exact (wave_upper _).trans (mul_le_mul_of_nonneg_left
      (angle_le hb (hf i hi).1) (by norm_num))
  intro i n hi
  have hm : 0 < m := by omega
  have h2 : Real.exp (-B) ≤ 1/4 := by
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp B])
  have h3 := abs_le.mp ((angle_le hb (hf i (by omega)).1).trans h2)
  have h4 := abs_le.mp ((angle_le hb (hf _ hi).1).trans h2)
  rw [wave_dist]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (wave_lower (by rw [abs_le];constructor <;> linarith [h3.1,h3.2,h4.1,h4.2]))
    (by positivity))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
  rw [angle,angle,← sub_div,mul_div_cancel₀ _ (by positivity)]
  have h5 : (f i:ℝ)+(n+1:ℝ) ≤ f (i+n+1) := by
    exact_mod_cast hg i (n+1) hi
  linarith
end SharpJets
end

-- Move in imaginary time until the second coordinate returns to one.
noncomputable section
namespace SharpJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T H g D : ℕ} {x y a b c t ε u v r κ θ B V R K : ℝ}
  {z w s : ℂ} {Z W' : ℕ → ℂ}

def turn (j : ℕ) := ⌊(j:ℝ)*Real.log 3/(2*Real.pi)⌋

def clockS (j k : ℕ) := Complex.I * ((tm (turn j + (k:ℝ)) - j : ℝ):ℂ)

lemma clock_norm (j : ℕ) (hv : 1 ≤ V) (hg : (g:ℝ) ≤ 5*V) (hk : k < g) :
    ‖clockS j k‖ ≤ 100*V := by
  let a := (j:ℝ)*Real.log 3/(2*Real.pi)
  have h1 : (turn j:ℝ) ≤ a := Int.floor_le _
  have h2 : a < (turn j:ℝ)+1 := Int.lt_floor_add_one _
  have h3 : (k:ℝ) ≤ 5*V := (Nat.cast_le.mpr hk.le).trans hg
  have h4 : 0 < 2*Real.pi := by positivity
  have h5 : 1/2 ≤ Real.log 3 := by
    linarith [Real.log_two_gt_d9,Real.log_lt_log (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)<3)]
  have h6 : 0 < Real.log 3 := by linarith
  have h7 : (tm (turn j+k)-j)*Real.log 3 = ((turn j:ℝ)+k-a)*(2*Real.pi) := by
    unfold tm a
    field_simp
  rw [clockS,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  apply le_of_mul_le_mul_right _ h6
  rw [← abs_of_pos h6,← abs_mul,h7,abs_mul,abs_of_pos h4,abs_of_pos h6]
  have h8 : |(turn j:ℝ)+k-a| ≤ 6*V := by
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg k (α:=ℝ)]
  exact (mul_le_mul h8 (show 2*Real.pi ≤ 8 by linarith [Real.pi_lt_four]) h4.le
    (by linarith)).trans (by nlinarith)

lemma clock_phase (j k : ℕ) (e : Pt) :
    Complex.exp ((clockS j k + Complex.I*j)*L e) = spin (turn j) k ^ e.1 := by
  let t : ℝ := (turn j:ℝ)+k
  have hp := Real.log_pos (show (1:ℝ)<3 by norm_num)
  have hu : Complex.exp (Complex.I*tm t*Real.log 2) = spin (turn j) k := by
    rw [spin,wave_exp]
    have he : tm t * Real.log 2 = t*α*(2*Real.pi) := by
      unfold tm α
      field_simp
    rw [mul_assoc,← Complex.ofReal_mul,he,mul_comm Complex.I]
  have hv : Complex.exp (Complex.I*tm t*Real.log 3) = 1 := by
    rw [mul_assoc,← Complex.ofReal_mul,show tm t * Real.log 3 = t*(2*Real.pi) by unfold tm;field_simp,
      mul_comm Complex.I,← wave_exp]
    simpa [t] using wave_int (turn j+(k:ℤ))
  rw [show clockS j k+Complex.I*j = Complex.I*tm t by
    unfold clockS t;push_cast;ring]
  rw [L,Complex.ofReal_add,mul_add,Complex.exp_add]
  push_cast
  rw [mul_left_comm (Complex.I*tm t) (e.1:ℂ),mul_left_comm (Complex.I*tm t) (e.2:ℂ),
    Complex.exp_nat_mul,Complex.exp_nat_mul,hu,hv,one_pow,mul_one]
end SharpJets
end

-- Choose the cluster size and number of rotations, including the saturated case of singleton groups.
noncomputable section
namespace SharpJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T H g D : ℕ} {x y a b c t ε u v r κ θ B V R K : ℝ}
  {z w s : ℂ} {Z W' : ℕ → ℂ}

structure Span (x B V : ℝ) : Prop where
  large : 100 ≤ V
  less : V ≤ x
  far : 100*V ≤ B
  upper : V=x ∨ B ≤ 4*V^2*Real.log V
  lower : V^2*Real.log V ≤ B

structure Nodes (x B V : ℝ) (m g D : ℕ) : Prop where
  pos : 0 < m
  cap : (g:ℝ) ≤ 5*V
  count : 2*x < (↑(g*m):ℝ)
  size : (↑(g*m):ℝ) ≤ 7*x
  cluster : (m:ℝ) ≤ 7*x
  separation : ∀ n < m, n*B ≤ 2*x*V*Real.log V
  taylor_lo : 10000000*x*V ≤ D
  taylor_hi : (D:ℝ) ≤ 100000000*x*V

namespace Span
variable (h : Span x B V)
include h

lemma v1 : 1 ≤ V := by linarith [h.large]

lemma x1 : 1 ≤ x := h.v1.trans h.less

lemma log1 : 1 ≤ Real.log V := by
  rw [Real.le_log_iff_exp_le (by linarith [h.v1])]
  linarith [h.large,Real.exp_one_lt_three]

lemma nodes : ∃ m g D, Nodes x B V m g D := by
  have hx := h.x1
  have hv := h.v1
  have hx0 : 0 < x := by linarith
  have hv0 : 0 < V := by linarith
  let g := ⌊4*V⌋₊+1
  have hg1 : 4*V < g := by unfold g;push_cast;exact Nat.lt_floor_add_one _
  have hg2 : (g:ℝ) ≤ 5*V := by
    unfold g;push_cast;linarith [Nat.floor_le (show 0 ≤ 4*V by positivity)]
  have hg : 0 < (g:ℝ) := by linarith
  let m := ⌊2*x/g⌋₊+1
  have hm1 : 2*x < m*(g:ℝ) := (div_lt_iff₀ hg).mp (by
    unfold m;push_cast;exact Nat.lt_floor_add_one _)
  have hm2 := (le_div_iff₀ hg).mp (Nat.floor_le (show 0 ≤ 2*x/g by positivity))
  have hm3 : ((m:ℝ)-1)*g ≤ 2*x := by unfold m;push_cast;linarith
  have hm4 : (m:ℝ)*g ≤ 7*x := by linarith [h.less]
  let D := ⌈10000000*x*V⌉₊
  refine ⟨m,g,D,Nat.succ_pos _,hg2,by push_cast;linarith,by push_cast;linarith,
    by nlinarith [Nat.cast_nonneg m (α:=ℝ)],?_,Nat.le_ceil _,?_⟩
  · intro n hn
    have hu : (n:ℝ)*g ≤ 2*x :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.lt_succ_iff.mp hn)) hg.le).trans hm2
    rcases h.upper with h|h
    · have he : n = 0 := by
        by_contra! hn0
        have h0 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
        nlinarith
      rw [he,Nat.cast_zero,zero_mul]
      have := Real.log_nonneg hv
      positivity
    have hnV : 4*(n:ℝ)*V ≤ 2*x := by nlinarith [Nat.cast_nonneg n (α:=ℝ)]
    linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n),
      mul_le_mul_of_nonneg_right hnV (mul_nonneg hv0.le (Real.log_nonneg hv))]
  · have hD : (D:ℝ) < 10000000*x*V+1 := Nat.ceil_lt_add_one (by positivity)
    nlinarith

end Span
end SharpJets
end

-- Propagate within each group before interpolating across groups. This avoids a second short-gap loss.
noncomputable section
namespace SharpJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T H g D : ℕ} {x y a b c t ε u v r κ θ B V R K : ℝ}
  {z w s : ℂ} {Z W' : ℕ → ℂ}

def loss (x V : ℝ) := 10000000000*x*V*Real.log V

lemma Nodes.saved (h : Span x B V) (hn : Nodes x B V m g D) (hi : n < m) :
    -loss x V + (2*m + 2*B*n) ≤ -(11+Real.log V)*D := by
  have h1 := h.x1
  have h2 := h.v1
  have h3 := h.log1
  have h4 : x ≤ x*V := by nlinarith
  have h5 : x*V ≤ x*V*Real.log V := by nlinarith
  have h6 := mul_le_mul_of_nonneg_right hn.taylor_hi (show 0 ≤ Real.log V by linarith)
  unfold loss
  linarith [hn.separation n hi,hn.taylor_hi,hn.cluster]

structure Measure (N : ℕ) (u : Pt → ℝ) : Prop where
  pos : 0 < N
  nn : ∀ e ∈ sample N, 0 ≤ u e
  sum : (∑ e ∈ sample N, u e) = 1

variable {v₀ : Pt → ℝ}

lemma degree {e : Pt} (hn : 0 < N) (he : e ∈ sample N) : (e.1:ℝ) ≤ 2*Real.log N := by
  rw [mem_sample hn,L] at he
  nlinarith [Real.log_two_gt_d9,Real.log_pos (show (1:ℝ)<3 by norm_num),
    Nat.cast_nonneg e.1 (α:=ℝ),Nat.cast_nonneg e.2 (α:=ℝ)]

def coeff (u : Pt → ℝ) (Z : ℕ → ℂ) (i n j : ℕ) (e : Pt) :=
  (u e:ℂ) * Complex.exp (Complex.I*j*L e) * dd Z i n e.1

lemma coeff_bound (hu : Measure N v₀) (hz : ∀ i, ‖Z i‖=1) (i n j : ℕ) :
    ∑ e ∈ sample N, ‖coeff v₀ Z i n j e‖ ≤ Real.exp (2*Real.log N) := by
  calc
    _ ≤ ∑ e ∈ sample N, v₀ e * Real.exp (2*Real.log N) := by
      refine sum_le_sum (fun e he => ?_)
      have h0 := hu.nn e he
      rw [coeff,norm_mul,norm_mul,Complex.norm_exp]
      simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
        Complex.natCast_re,Complex.natCast_im,Complex.ofReal_im,zero_mul,mul_zero,
        sub_zero,Real.exp_zero,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h0]
      refine mul_le_mul_of_nonneg_left ((dd_bound (fun i => (hz i).le) i n _).trans ?_) h0
      refine (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le e.1).trans ?_
      rw [← Real.exp_nat_mul,mul_one,Real.exp_le_exp]
      exact degree hu.pos he
    _ = _ := by rw [← Finset.sum_mul,hu.sum,one_mul]
end SharpJets
end

noncomputable section
namespace SharpJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T H g D : ℕ} {x y a b c t ε u v r κ θ B V R K : ℝ}
  {z w s : ℂ} {Z W' : ℕ → ℂ}

def twist (u : Pt → ℝ) (j : ℕ) (s : ℂ) (e : Pt) :=
  (u e:ℂ) * Complex.exp ((s+Complex.I*j)*L e)

lemma to_block (v₀ : Pt → ℝ) (s : ℂ) :
    series (sample N) (coeff v₀ Z i n j) L s =
      block (sample N) (twist v₀ j s) Prod.fst Z i n := by
  refine sum_congr rfl (fun e _ => ?_)
  rw [coeff,twist,add_mul,Complex.exp_add]
  ring

lemma to_eval (v₀ : Pt → ℝ) (x : ℝ) :
    block (sample N) (twist v₀ j x) Prod.fst Z i 0 =
      eval N v₀ (slot x j) (Z i) 1 := by
  rw [block_zero,eval]
  refine sum_congr rfl (fun e _ => ?_)
  rw [twist,waveTerm,one_pow,slot]
  ring

variable {v₀ : Pt → ℝ}

lemma within_group (h : Span (Real.log N) B V) (hn : Nodes (Real.log N) B V m g D)
    (hu : Measure N v₀) (hz : ∀ i, ‖Z i‖ = 1) (ha : Space Z m (2*B))
    (he : ∀ i < m, ∀ x ∈ Set.Icc (0:ℝ) 1,
      ‖eval N v₀ (slot x j) (Z i) 1‖ ≤ Real.exp (-loss (Real.log N) V))
    (hk : k < g) (hi : i+n < m) :
    ‖∑ e ∈ sample N, (v₀ e:ℂ) * spin (turn j) k ^ e.1 * dd Z i n e.1‖ ≤
      Real.exp (-1000*Real.log N*V) := by
  have hf : ∀ e ∈ sample N, |L e| ≤ Real.log N :=
    fun _ hu' => by rw [abs_of_nonneg (L_nn _)];exact (mem_sample hu.pos).mp hu'
  have hs : ∀ x ∈ Set.Icc (0:ℝ) 1,
      ‖series (sample N) (coeff v₀ Z i n j) L x‖ ≤ Real.exp (-(11+Real.log V)*D) := by
    intro x hx
    rw [to_block]
    have hx' : ∀ l < m, ‖block (sample N) (twist v₀ j (x:ℂ)) Prod.fst Z l 0‖ ≤
        Real.exp (-loss (Real.log N) V) := by
      intro l hl
      rw [to_eval]
      exact he l hl x hx
    refine (small_block ha (Real.exp_pos _).le hx' hi).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (hn.saved h (by omega))
  have hh := propagate h.v1 h.x1 hn.taylor_lo hf (coeff_bound hu hz i n j) hs
    (clock_norm j h.v1 hn.cap hk)
  rw [to_block] at hh
  simpa only [block,twist,clock_phase] using hh
end SharpJets
end

-- A polynomial with nonnegative coefficients summing to one cannot be small at all these nodes.
noncomputable section
namespace SharpJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T H g D : ℕ} {x y a b c t ε u v r κ θ B V R K : ℝ}
  {z w s : ℂ} {Z W' : ℕ → ℂ}

variable {v₀ : Pt → ℝ}

lemma strong_lower (hu : Measure N v₀)
    (h : Span (Real.log N) (Real.log ((H:ℝ)+1)) V) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ j ≤ H, ∃ x ∈ Set.Icc (0:ℝ) 1,
      Real.exp (-loss (Real.log N) V) ≤ ‖eval N v₀ (slot x j) z 1‖ := by
  by_contra! e
  obtain ⟨m,g,D,hn⟩ := h.nodes
  obtain ⟨j,_,Z,hz,hz',ha,he⟩ :=
    pigeon m (by linarith [h.far,h.v1] : 10 ≤ Real.log ((H:ℝ)+1)) (H:=H) rfl
      (fun z j => ∀ x ∈ Set.Icc (0:ℝ) 1,
        ‖eval N v₀ (slot x j) z 1‖ < Real.exp (-loss (Real.log N) V)) e
  refine clustered (S:=sample N) (c₀:=fun i => (v₀ i:ℂ)) (e:=Prod.fst) (r:=turn j)
    h.v1 h.x1 h.far hn.cap hn.pos hn.size ?_ ?_ hz hz' ?_
  · intro i hi
    exact_mod_cast (degree hu.pos hi).trans_lt hn.count
  · exact_mod_cast hu.sum
  · intro k hk i n hi
    exact within_group h hn hu hz ha (fun l hl x hx => (he l hl x hx).le) hk hi

def peak (N : ℕ) (u : Pt → ℝ) (j : ℕ) (z w : ℂ) :=
  sSup ((fun x : ℝ => ‖eval N u (slot x j) z w‖) '' Set.Icc 0 1)

lemma eval_le_peak (hu : Measure N v₀) (hz : ‖z‖=1) (hw : ‖w‖=1)
    (j : ℕ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ‖eval N v₀ (slot x j) z w‖ ≤ peak N v₀ j z w := by
  apply le_csSup (s:=(fun x : ℝ => ‖eval N v₀ (slot x j) z w‖) '' Set.Icc 0 1)
  · refine ⟨Real.exp (Real.log N),?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact avg_norm (f:=waveTerm (slot y j) z w) hu.nn hu.sum
      (fun e he => wave_norm hz hw hy ((mem_sample hu.pos).mp he))
  exact ⟨x,hx,rfl⟩

lemma peak_le (hu : ∀ x ∈ Set.Icc (0:ℝ) 1, ‖eval N v₀ (slot x j) z w‖ ≤ a) :
    peak N v₀ j z w ≤ a := by
  apply csSup_le ((Set.nonempty_Icc.mpr zero_le_one).image _)
  rintro _ ⟨x,hx,rfl⟩
  exact hu x hx
end SharpJets
end

-- Upper bound. The two Taylor orders now depend separately on support size and time horizon.
noncomputable section
namespace SharpJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ} {p q : ℕ} {u v r κ θ H : ℝ} {z w A B : ℂ} {V φ : ℝ}

structure PlanY (m M : ℕ) (H V φ r : ℝ) : Prop where
  one : 1 ≤ H
  gain : H ≤ r
  v1 : 1 ≤ V
  pos : 0 < φ
  main : 2*H ≤ M*Real.exp (-1-Real.log V/4)
  aux : 2*H*Real.exp (-φ) ≤ m*Real.exp (-1-φ/2)
  long : 10*r ≤ M*(Real.log V/4)
  short : 10*r ≤ m*(φ/2)

lemma PlanY.small (ho : PlanY m M H V φ r) : Real.exp (-φ) ≤ 1 := by
  have h := ho.pos
  have h' := ho.one
  rw [Real.exp_le_one_iff]
  nlinarith

lemma prod_tail_y (ho : PlanY m M H V φ r)
    (ha : ‖A‖ ≤ 2*H) (hb : ‖B‖ ≤ 2*H*Real.exp (-φ)) :
    ‖Complex.exp A * Complex.exp B - truncE M A * truncE m B‖ ≤
      4*Real.exp (2*H-10*r) := by
  have hH : 0 < H := by linarith [ho.one]
  have ta := tail (by have := Real.log_nonneg ho.v1;positivity) ho.long (ha.trans ho.main)
  have tb := tail (by have := ho.pos;positivity) ho.short (hb.trans ho.aux)
  have hc : ‖truncE M A‖ ≤ Real.exp (2*H) :=
    (trunc_le _ _).trans (Real.exp_le_exp.mpr ha)
  have hd : ‖Complex.exp B‖ ≤ Real.exp (2*H) :=
    (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr (hb.trans
      (mul_le_of_le_one_right (by positivity) ho.small)))
  rw [show Complex.exp A * Complex.exp B - truncE M A * truncE m B =
    (Complex.exp A-truncE M A) * Complex.exp B + truncE M A * (Complex.exp B-truncE m B)
    by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  refine (add_le_add (mul_le_mul ta hd (norm_nonneg _) (by positivity))
    (mul_le_mul hc tb (norm_nonneg _) (by positivity))).trans ?_
  rw [sub_eq_add_neg,← neg_mul,Real.exp_add]
  exact le_of_eq (by ring)

lemma Jets.descentY (D : Jets d m M) (ho : PlanY m M H V φ r)
    (hd : 8*(d:ℝ) ≤ H) (ha : ‖A‖ ≤ 2) (hb : ‖B‖ ≤ Real.exp (-φ)) :
    ‖∑ i ∈ D.S, (D.w i:ℂ) * (D.Sgn i *
      (Complex.exp (A*L (D.f i)) * Complex.exp (B*(D.f i).1)))‖ ≤
      4*Real.exp (2*H-10*r) := by
  conv_lhs =>
    arg 1
    rw [← sub_zero (∑ i ∈ D.S, _),← D.vanish A B,← sum_sub_distrib]
  simp only [mul_assoc,← mul_sub]
  refine avg_norm D.nonneg D.mass (fun i hi => ?_)
  rw [norm_mul,D.sgn_norm,one_mul]
  apply prod_tail_y ho
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (L_nn _)]
    exact (mul_le_mul_of_nonneg_right ha (L_nn _)).trans
      (by linarith [L_box (D.mem i hi),Nat.cast_nonneg d (α:=ℝ)])
  · rw [norm_mul,Complex.norm_natCast,mul_comm]
    have h1 : ((D.f i).1:ℝ) ≤ 2*d := by exact_mod_cast (mem_box.mp (D.mem i hi)).1
    exact mul_le_mul (by linarith [Nat.cast_nonneg d (α:=ℝ)]) hb
      (norm_nonneg _) (by linarith [ho.one])
end SharpJets
end

-- Reserve half the logarithmic time budget for rounding and the final rotation.
noncomputable section
namespace SharpJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T H g D : ℕ} {x y a b c t ε u v r κ θ B V R K : ℝ}
  {z w s : ℂ} {Z W' : ℕ → ℂ}

lemma adjust (h : Span x B V) (hb : B=Real.log ((H:ℝ)+1))
    (h0 : 0 ≤ y) (hy : y ≤ 1+2*Real.exp (B/2)) :
    0 ≤ tm y ∧ tm y + 1 ≤ H := by
  have hp := Real.log_pos (show (1:ℝ)<3 by norm_num)
  have hl : (1:ℝ)/2 < Real.log 3 := by
    linarith [Real.log_two_gt_d9,Real.log_lt_log (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)<3)]
  have ht : tm y ≤ 16*y := by
    rw [tm,div_le_iff₀ hp]
    nlinarith [Real.pi_lt_four]
  have he : Real.exp (B/2) * Real.exp (B/2) = H+1 := by
    rw [← Real.exp_add,add_halves,hb,Real.exp_log (by positivity)]
  have h1 : 100 ≤ Real.exp (B/2) := by linarith [Real.add_one_le_exp (B/2),h.far,h.large]
  refine ⟨by unfold tm;positivity,?_⟩
  nlinarith

lemma align_y {C : ℝ} (hl : Lower C) (hc : 0 < C) (hk : 2*κ*(C+1)=1)
    (h : Span x B V) (hb : B=Real.log ((H:ℝ)+1)) (hh : 10 ≤ κ*(B/2))
    (ha : |a|=1) (hb' : |b|=1) (hz : ‖z‖=1) (hw : ‖w‖=1) :
    ∃ t : ℝ, ∃ A : ℂ, 0 ≤ t ∧ ⌈t⌉₊ ≤ H ∧ ‖A‖ ≤ Real.exp (-(κ*(B/2))) ∧
      z = (a:ℂ) * Complex.exp (A-Complex.I*t*Real.log 2) ∧
      w = (b:ℂ) * Complex.exp (-Complex.I*t*Real.log 3) := by
  obtain ⟨p,_,ex⟩ := phase ha hz
  obtain ⟨y,hy,ey⟩ := phase hb' hw
  obtain ⟨l,k,hl',he⟩ := align_scaled hl hc hk hh p y
  obtain ⟨ht,ht'⟩ := adjust (y:=y+l) h hb (by linarith [hy.1,Nat.cast_nonneg l (α:=ℝ)])
    (by linarith [hy.2])
  rw [neg_mul] at he
  refine ⟨tm (y+l),err ((y+l)*α-p-k),ht,?_,by rwa [err_norm],?_,?_⟩
  · exact_mod_cast ((Nat.ceil_lt_add_one ht).le.trans ht')
  · rwa [← tm_id]
  · rwa [← tm_id']
end SharpJets
end

noncomputable section
namespace SharpJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T H g D : ℕ} {x y a b c t ε u v r κ θ B V R K : ℝ}
  {z w s : ℂ} {Z W' : ℕ → ℂ}

lemma absorb {H : ℝ} (hh : 1 ≤ H) (hr : H ≤ r) :
    4*Real.exp (3*H-10*r) + Real.exp (-10*r)*Real.exp H ≤ Real.exp (-r) := by
  rw [← Real.exp_add]
  calc
    _ ≤ 4*Real.exp (3*H-10*r)+Real.exp (3*H-10*r) :=
      by exact add_le_add_right (Real.exp_le_exp.mpr (by linarith)) _
    _ = 5*Real.exp (3*H-10*r) := by ring
    _ ≤ Real.exp (9*r-3*H)*Real.exp (3*H-10*r) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (9*r-3*H)]) (by positivity)
    _ = _ := by rw [← Real.exp_add];congr 1;ring

lemma high_candidate {C : ℝ} (hl : Lower C) (hc : 0 < C) (hk : 2*κ*(C+1)=1)
    (h : Span (Real.log N) B V) (hb : B=Real.log ((H:ℝ)+1)) (hh : 10 ≤ κ*(B/2))
    (hn : 0 < N) (hs : Scale d n m M) (hd : 2000*(d:ℝ) ≤ Real.log N)
    (ho : PlanY m M (Real.log N) V (κ*(B/2)) r) :
    ∃ u, Measure N u ∧ ∀ z w : ℂ, ‖z‖=1 → ‖w‖=1 →
      ∃ j ≤ H, peak N u j z w ≤ Real.exp (-r) := by
  obtain ⟨D⟩ := jets hs
  have h0 := core_pos (d:=d) hn h.x1 (by norm_num : (0:ℝ)<1) (by linarith)
  refine ⟨D.lift N,⟨hn,fun e _ => D.lift_nn _ e,D.lift_mass hn h0⟩,?_⟩
  intro z w hz hw
  obtain ⟨t,A,ht,hj,hA,hz',hw'⟩ := align_y hl hc hk h hb hh D.a1 D.b1 hz hw
  refine ⟨⌈t⌉₊,hj,peak_le (fun x hx => ?_)⟩
  have he : ‖∑ i ∈ D.S, (D.w i:ℂ) * waveTerm (slot x ⌈t⌉₊) z w (D.f i)‖ ≤
      4*Real.exp (2*Real.log N-10*r) := by
    simp_rw [fun e => waveTerm_eq (slot x ⌈t⌉₊) e hz' hw']
    exact D.descentY ho (by linarith [h.x1]) (red_slot ht hx) hA
  exact (D.lift_eval_norm hn h0 hx hz hw he).trans
    (le_trans (le_add_of_nonneg_right (by positivity)) (absorb h.x1 ho.gain))
end SharpJets
end

-- Round the support scale, approximation denominator and both Taylor orders.
noncomputable section
namespace SharpJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T H g D : ℕ} {x y a b c t ε u v r κ θ B V R K : ℝ}
  {z w s : ℂ} {Z W' : ℕ → ℂ}

structure Tuned (x B V θ κ : ℝ) extends Span x B V where
  small : 0 < θ
  tiny : 2000000000*θ ≤ 1
  under : θ ≤ κ
  big : 1000000 ≤ θ^4*V

namespace Tuned
variable (h : Tuned x B V θ κ)
include h

lemma one : θ ≤ 1 := by linarith [h.tiny,h.small]

lemma square : 1000000 ≤ θ^2*V := by
  have he := pow_le_pow_of_le_one h.small.le h.one (by decide : 2 ≤ 4)
  exact h.big.trans (mul_le_mul_of_nonneg_right he (by linarith [h.large]))

lemma linear : 1000000 ≤ θ*V := by
  have he : θ^2 ≤ θ := pow_le_of_le_one h.small.le h.one (by decide)
  exact h.square.trans (mul_le_mul_of_nonneg_right he (by linarith [h.large]))

lemma enough : 100*Real.exp (Real.log V/4) ≤ θ^2*V := by
  have hv : 0 < V := by linarith [h.large]
  have h1 : Real.exp (Real.log V/4)^2 ≤ V := by
    rw [sq,← Real.exp_add,← Real.le_log_iff_exp_le hv]
    linarith [h.toSpan.log1]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  nlinarith [mul_le_mul_of_nonneg_right h.big hv.le]

lemma phase_gain : 100*V ≤ κ*(B/2) := by
  have hv : 0 < V := by linarith [h.large]
  have hk := h.small.trans_le h.under
  have h1 : V^2 ≤ B := (le_mul_of_one_le_right (sq_nonneg _) h.toSpan.log1).trans h.lower
  have h2 : 1000000 ≤ κ*V := h.linear.trans (mul_le_mul_of_nonneg_right h.under hv.le)
  nlinarith [mul_le_mul_of_nonneg_left h1 hk.le,mul_le_mul_of_nonneg_right h2 hv.le]

end Tuned

structure Ranges (x V θ : ℝ) (d n m M : ℕ) : Prop where
  d1 : 500000*θ*x ≤ d
  d2 : (d:ℝ) ≤ 1000000*θ*x
  n1 : θ*V ≤ 2*n
  n2 : (n:ℝ) ≤ θ*V
  m1 : x ≤ 2*m*V
  m2 : (m:ℝ)*V ≤ x
  M1 : θ^2*x*V ≤ 2*M
  M2 : (M:ℝ) ≤ θ^2*x*V
end SharpJets
end

noncomputable section
namespace SharpJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T H g D : ℕ} {x y a b c t ε u v r κ θ B V R K : ℝ}
  {z w s : ℂ} {Z W' : ℕ → ℂ}

lemma Tuned.ranges (h : Tuned x B V θ κ) : ∃ d n m M, Ranges x V θ d n m M := by
  have hv : 0 < V := by linarith [h.large]
  have hx := h.toSpan.x1
  have hf (w : ℝ) (hw : 1 ≤ w) : w ≤ 2*⌊w⌋₊ ∧ (⌊w⌋₊:ℝ) ≤ w := by
    have h1 : 1 ≤ ⌊w⌋₊ := Nat.le_floor (by simpa using hw)
    have h2 : (1:ℝ) ≤ ⌊w⌋₊ := by exact_mod_cast h1
    exact ⟨by linarith [Nat.lt_floor_add_one w],Nat.floor_le (by linarith)⟩
  have hd := hf (1000000*θ*x) (by nlinarith [h.small,h.less,h.linear])
  have hn := hf (θ*V) (by linarith [h.linear])
  have hm := hf (x/V) ((le_div_iff₀ hv).mpr (by linarith [h.less]))
  have hM := hf (θ^2*x*V) (by nlinarith [mul_le_mul_of_nonneg_right h.square (show 0 ≤ x by linarith)])
  exact ⟨_,_,_,_,by linarith [hd.1],hd.2,hn.1,hn.2,(div_le_iff₀ hv).mp hm.1,
    (le_div_iff₀ hv).mp hm.2,hM.1,hM.2⟩

lemma Ranges.scale (g : Ranges x V θ d n m M) (h : Tuned x B V θ κ) :
    Scale d n m M := by
  have hv := h.large
  have hv0 : 0 < V := by linarith
  have hx := h.toSpan.x1
  have ht := h.small
  have hn : (0:ℝ) < n := by linarith [h.linear,g.n1]
  have hm : (0:ℝ) < m := by nlinarith [g.m1]
  refine ⟨by exact_mod_cast hn,?_,by exact_mod_cast hm,?_,?_,?_⟩
  · exact_mod_cast (show (n:ℝ) ≤ d by nlinarith [g.n2,g.d1,h.less])
  · have h2 := mul_le_mul_of_nonneg_right h.square (show 0 ≤ x by linarith)
    exact_mod_cast (show 2*(m:ℝ) ≤ M by nlinarith [g.m2,g.M1])
  · have e := mul_le_mul_of_nonneg_left g.n2 hm.le
    exact_mod_cast (show 100000*(m:ℝ)*n ≤ d by
      nlinarith [mul_le_mul_of_nonneg_left g.m2 ht.le,g.d1,mul_pos hm hn])
  · have he := mul_le_mul g.d1 g.n1 (by positivity) (Nat.cast_nonneg _)
    exact_mod_cast (show 100000*(M:ℝ) ≤ d*n by
      linarith [g.M2,Nat.cast_nonneg M (α:=ℝ)])
end SharpJets
end

noncomputable section
namespace SharpJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T H D : ℕ} {x y a b c t ε u v r κ θ B V R K : ℝ}
  {z w s : ℂ} {Z W' : ℕ → ℂ}

def saving (θ x V : ℝ) := θ^2/100 * x * V * Real.log V

namespace Ranges
variable (g : Ranges x V θ d n m M) (h : Tuned x B V θ κ)
include g h

lemma dsmall : 2000*(d:ℝ) ≤ x := by
  have hx := h.toSpan.x1
  nlinarith [h.tiny,g.d2]

lemma main_bound : 2*x ≤ M*Real.exp (-1-Real.log V/4) := by
  have hp : 0 < x := by linarith [h.toSpan.x1]
  apply le_of_mul_le_mul_right _ (Real.exp_pos (1+Real.log V/4))
  rw [mul_assoc (M:ℝ),← Real.exp_add,show -1-Real.log V/4+(1+Real.log V/4)=0 by ring,
    Real.exp_zero,mul_one,Real.exp_add]
  have h1 := mul_le_mul_of_nonneg_right h.enough hp.le
  have h2 := mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le
    (show 0 ≤ x*Real.exp (Real.log V/4) by positivity)
  linarith [g.M1,mul_pos hp (Real.exp_pos (Real.log V/4))]

lemma aux_bound : 2*x*Real.exp (-(κ*(B/2))) ≤ m*Real.exp (-1-κ*(B/2)/2) := by
  apply le_of_mul_le_mul_right _ (Real.exp_pos (1+κ*(B/2)))
  rw [mul_assoc (2*x),mul_assoc (m:ℝ),← Real.exp_add,← Real.exp_add,
    show -(κ*(B/2))+(1+κ*(B/2))=1 by ring,
    show -1-κ*(B/2)/2+(1+κ*(B/2))=κ*(B/2)/2 by ring]
  have h1 : 50*V ≤ Real.exp (κ*(B/2)/2) := by
    linarith [Real.add_one_le_exp (κ*(B/2)/2),h.phase_gain]
  have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg m)
  nlinarith [g.m1,h.toSpan.x1,Real.exp_one_lt_three]

lemma long_bound : 10*saving θ x V ≤ M*(Real.log V/4) := by
  have hl := h.toSpan.log1
  unfold saving
  linarith [mul_le_mul_of_nonneg_right g.M1 (show 0 ≤ Real.log V by linarith),
    mul_nonneg (Nat.cast_nonneg M) (show 0 ≤ Real.log V by linarith)]

lemma short_bound : 10*saving θ x V ≤ m*(κ*(B/2)/2) := by
  have hv := h.large
  have hl := h.toSpan.log1
  have ht := h.small
  have hk : θ^2 ≤ κ := (pow_le_of_le_one ht.le h.one (by decide)).trans h.under
  have h1 : V*Real.log V ≥ 0 := by nlinarith
  have h2 := mul_le_mul_of_nonneg_right g.m1 (mul_nonneg (sq_nonneg θ) h1)
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul hk h.lower
    (mul_nonneg (sq_nonneg _) (by linarith)) (ht.trans_le h.under).le) (Nat.cast_nonneg m)
  have h4 := mul_nonneg (Nat.cast_nonneg m) (mul_nonneg (ht.trans_le h.under).le
    (show 0 ≤ B by linarith [h.far]))
  unfold saving
  linarith

end Ranges
end SharpJets
end

noncomputable section
namespace SharpJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T H g D : ℕ} {x y a b c t ε u v r κ θ B V R K : ℝ}
  {z w s : ℂ} {Z W' : ℕ → ℂ}

lemma Ranges.plany (g : Ranges x V θ d n m M) (h : Tuned x B V θ κ) :
    PlanY m M x V (κ*(B/2)) (saving θ x V) := by
  have h1 := h.toSpan.x1
  refine ⟨h1,?_,h.toSpan.v1,by linarith [h.phase_gain,h.large],
    g.main_bound h,g.aux_bound h,g.long_bound h,g.short_bound h⟩
  have he : 100 ≤ θ^2*V*Real.log V :=
    (show 100 ≤ θ^2*V by linarith [h.square]).trans
      (le_mul_of_one_le_right (by linarith [h.square]) h.toSpan.log1)
  unfold saving
  linarith [mul_le_mul_of_nonneg_right he (show 0 ≤ x by linarith)]

lemma high (h : Tuned (Real.log N) B V θ κ) (hb : B=Real.log ((H:ℝ)+1))
    (hn : 0 < N) {C : ℝ} (hl : Lower C) (hc : 0 < C) (hk : 2*κ*(C+1)=1) :
    ∃ u, Measure N u ∧ ∀ z w : ℂ, ‖z‖=1 → ‖w‖=1 →
      ∃ j ≤ H, peak N u j z w ≤ Real.exp (-saving θ (Real.log N) V) := by
  obtain ⟨d,n,m,M,g⟩ := h.ranges
  exact high_candidate hl hc hk h.toSpan hb (by linarith [h.phase_gain,h.large])
    hn (g.scale h) (g.dsmall h) (g.plany h)

def slope (x B : ℝ) := min (x*Real.log x) (Real.sqrt (B*Real.log B))

def speed (x B : ℝ) := min x (Real.sqrt (B/Real.log B))

lemma increasing (ha : 1 ≤ a) (hab : a ≤ b) : a*Real.log a ≤ b*Real.log b := by
  have ha' : 0 < a := by linarith
  exact mul_le_mul hab (Real.log_le_log ha' hab) (Real.log_nonneg ha) (ha'.le.trans hab)
end SharpJets
end

-- Compare the two regimes and choose all thresholds independently of the input measure.
noncomputable section
namespace SharpJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T H g D : ℕ} {x y a b c t ε u v r κ θ B V R K : ℝ}
  {z w s : ℂ} {Z W' : ℕ → ℂ}

lemma slow_log (hx : 0 < x) : Real.log x ≤ x/2 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < x/2 by positivity)
  rw [Real.log_div hx.ne' (by norm_num)] at h
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]

structure Balance (B V K : ℝ) : Prop where
  high : K ≤ V
  cap : 100 ≤ V
  y : 1 ≤ Real.log B
  eq : V^2*Real.log B = B
  rising : Real.log V ≤ Real.log B
  log_bound : Real.log B ≤ 4*Real.log V
  root : Real.sqrt (B*Real.log B) = V*Real.log B

lemma balance (hk : 100 ≤ K) (hb : 1 ≤ B) (hh : 2*K^2 ≤ Real.log B) :
    Balance B (Real.sqrt (B/Real.log B)) K := by
  let V := Real.sqrt (B/Real.log B)
  have h0 : 0 < B := by linarith
  have hy : 1 ≤ Real.log B := by nlinarith
  have hy' : 0 < Real.log B := by linarith
  have hv : 0 < V := by unfold V;positivity
  have h1 : V^2*Real.log B = B := by
    unfold V
    rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ hy'.ne']
  have h2 : K ≤ V := by
    apply le_of_sq_le_sq _ hv.le
    apply le_of_mul_le_mul_right _ hy'
    have he := Real.quadratic_le_exp_of_nonneg hy'.le
    rw [Real.exp_log h0] at he
    nlinarith [mul_le_mul_of_nonneg_right hh hy'.le]
  have h3 : 100 ≤ V := hk.trans h2
  have h4 : V ≤ B := by nlinarith [mul_le_mul_of_nonneg_left hy (sq_nonneg V)]
  refine ⟨h2,h3,hy,h1,Real.log_le_log hv h4,?_,?_⟩
  · have he := congrArg Real.log h1
    rw [Real.log_mul (by positivity) hy'.ne',Real.log_pow] at he
    push_cast at he
    change Real.log B ≤ 4*Real.log V
    linarith [slow_log hy']
  · change Real.sqrt (B*Real.log B)=V*Real.log B
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    nlinarith [congrArg (fun t => t*Real.log B) h1]
end SharpJets
end

noncomputable section
namespace SharpJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T H g D : ℕ} {x y a b c t ε u v r κ θ B V R K : ℝ}
  {z w s : ℂ} {Z W' : ℕ → ℂ}

lemma Balance.compare (h : Balance B V K) (hk : 100 ≤ K) (hx : K ≤ x) :
    Span x B (min x V) ∧ min x V * Real.log (min x V) ≤ slope x B ∧
      slope x B ≤ 4 * min x V * Real.log (min x V) := by
  let W := min x V
  have hw : 100 ≤ W := le_min (hk.trans hx) h.cap
  have hw1 : 1 ≤ W := by linarith
  have hw0 : 0 < W := by linarith
  have hv0 : 0 < V := by linarith [h.cap]
  have hwv : W ≤ V := min_le_right _ _
  have hwx : W ≤ x := min_le_left _ _
  have hf : 100*W ≤ B := by
    nlinarith [h.eq,h.cap,mul_le_mul_of_nonneg_left h.y (sq_nonneg V)]
  have hu : W=x ∨ B ≤ 4*W^2*Real.log W := by
    rcases min_choice x V with e|e
    · exact Or.inl e
    · right
      rw [show W=V from e]
      linarith [h.eq,mul_le_mul_of_nonneg_left h.log_bound (sq_nonneg V)]
  have hl : W^2*Real.log W ≤ B := by
    exact (mul_le_mul (pow_le_pow_left₀ hw0.le hwv 2)
      ((Real.log_le_log hw0 hwv).trans h.rising) (Real.log_nonneg hw1)
        (sq_nonneg _)).trans_eq h.eq
  refine ⟨⟨hw,hwx,hf,hu,hl⟩,?_,?_⟩
  · unfold slope
    rw [h.root]
    exact le_min (increasing hw1 hwx) ((increasing hw1 hwv).trans
      (mul_le_mul_of_nonneg_left h.rising hv0.le))
  · unfold slope
    rw [h.root]
    rcases min_choice x V with e|e
    · rw [e]
      have hx1 : 1 ≤ x := by linarith
      exact (min_le_left _ _).trans (by nlinarith [mul_nonneg (show 0 ≤ x by linarith) (Real.log_nonneg hx1)])
    · rw [e]
      exact (min_le_right _ _).trans (by linarith [mul_le_mul_of_nonneg_left h.log_bound hv0.le])

lemma parameters (hk : 0 < κ) :
    ∃ θ K : ℝ, 0 < θ ∧ 100 ≤ K ∧ ∀ x B : ℝ, K ≤ x → 1 ≤ B → 2*K^2 ≤ Real.log B →
      Tuned x B (speed x B) θ κ ∧ speed x B * Real.log (speed x B) ≤ slope x B ∧
        slope x B ≤ 4 * speed x B * Real.log (speed x B) := by
  let θ := min κ (1/2000000000)
  let K := max 100 (1000000/θ^4)
  have ht : 0 < θ := by unfold θ;positivity
  have hK : 100 ≤ K := le_max_left _ _
  refine ⟨θ,K,ht,hK,?_⟩
  intro x B hx hb h
  have he := balance hK hb h
  obtain ⟨hs,h1,h2⟩ := he.compare hK hx
  refine ⟨⟨hs,ht,by linarith [show θ ≤ 1/2000000000 from min_le_right _ _],
    min_le_left _ _,?_⟩,h1,h2⟩
  have h3 : 1000000/θ^4 ≤ speed x B := (le_max_right _ _).trans (le_min hx he.high)
  rw [mul_comm]
  exact (div_le_iff₀ (by positivity)).mp h3
end SharpJets
end

noncomputable section
namespace SharpJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T H g D : ℕ} {x y a b c t ε u v r κ θ B V R K : ℝ}
  {z w s : ℂ} {Z W' : ℕ → ℂ}

lemma start_levels (K : ℝ) :
    ∃ N₀ H₀ : ℕ, 16 ≤ N₀ ∧ 16 ≤ H₀ ∧ ∀ N H : ℕ, N₀ ≤ N → H₀ ≤ H →
      K ≤ Real.log N ∧ 1 ≤ Real.log ((H:ℝ)+1) ∧
        2*K^2 ≤ Real.log (Real.log ((H:ℝ)+1)) := by
  obtain ⟨N₀,hN⟩ := exists_nat_gt (Real.exp K)
  obtain ⟨H₀,hH⟩ := exists_nat_gt (Real.exp (Real.exp (2*K^2)))
  refine ⟨max 16 N₀,max 16 H₀,le_max_left _ _,le_max_left _ _,?_⟩
  intro N H hn hh
  have h1 := hN.trans_le (show (N₀:ℝ) ≤ N by exact_mod_cast (le_max_right 16 N₀).trans hn)
  have h2 : Real.exp (Real.exp (2*K^2)) ≤ (H:ℝ)+1 :=
    hH.le.trans (by linarith [show (H₀:ℝ) ≤ H by exact_mod_cast (le_max_right 16 H₀).trans hh])
  have h3 := (Real.le_log_iff_exp_le (by positivity)).mpr h2
  exact ⟨(Real.le_log_iff_exp_le ((Real.exp_pos _).trans h1)).mpr h1.le,
    (Real.one_le_exp (by positivity)).trans h3,
    (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le h3)).mpr h3⟩

def Duplex (c C : ℝ) (N H : ℕ) :=
  let x := Real.log N
  let y := slope x (Real.log ((H:ℝ)+1))
  (∀ u, Measure N u → ∃ z w : ℂ, ‖z‖=1 ∧ ‖w‖=1 ∧
    ∀ j ≤ H, Real.exp (-C*x*y) ≤ peak N u j z w) ∧
  (∃ u, Measure N u ∧ ∀ z w : ℂ, ‖z‖=1 → ‖w‖=1 →
    ∃ j ≤ H, peak N u j z w ≤ Real.exp (-c*x*y))

lemma sharp {A : ℝ} (ha : 0 < A) (hl : Lower A) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N₀ H₀ : ℕ, 16 ≤ N₀ ∧ 16 ≤ H₀ ∧
      ∀ N H : ℕ, N₀ ≤ N → H₀ ≤ H → Duplex c C N H := by
  let κ := 1/(2*(A+1))
  have hk : 0 < κ := by unfold κ;positivity
  have hk' : 2*κ*(A+1)=1 := by unfold κ;field_simp
  obtain ⟨θ,K,ht,_,hp⟩ := parameters hk
  obtain ⟨N₀,H₀,hn,hh,hs⟩ := start_levels K
  refine ⟨θ^2/400,10000000000,by positivity,by norm_num,N₀,H₀,hn,hh,?_⟩
  intro N H hN hH
  obtain ⟨h1,h2,h3⟩ := hs N H hN hH
  obtain ⟨h,hlo,hhi⟩ := hp _ _ h1 h2 h3
  have hx : 0 < Real.log N := by linarith [h.toSpan.x1]
  constructor
  · intro u hu
    obtain ⟨z,hz,he⟩ := strong_lower hu h.toSpan
    refine ⟨z,1,hz,norm_one,fun j hj => ?_⟩
    obtain ⟨x,hx',he⟩ := he j hj
    refine le_trans ?_ (he.trans (eval_le_peak hu hz norm_one _ hx'))
    rw [Real.exp_le_exp,loss]
    linarith [mul_le_mul_of_nonneg_left hlo hx.le]
  obtain ⟨u,hu,he⟩ := high h rfl (by omega) hl ha hk'
  refine ⟨u,hu,?_⟩
  intro z w hz hw
  obtain ⟨j,hj,h⟩ := he z w hz hw
  refine ⟨j,hj,h.trans ?_⟩
  rw [Real.exp_le_exp,saving]
  linarith [mul_le_mul_of_nonneg_left hhi (show 0 ≤ θ^2*Real.log N by positivity)]
end SharpJets
end

noncomputable section
namespace SharpJets

lemma lower_exists : ∃ C > (0:ℝ), Lower C := by
  obtain ⟨C,hC,h⟩ := Conjectures.Goldbach.Baker1966LinearFormsInLogarithms 2 (by decide)
    ![2,3] (by intro i;fin_cases i <;> decide)
  refine ⟨C,hC,?_⟩
  intro p q N hn ha
  let b : Fin 2 → ℤ := ![(q:ℤ),-(p:ℤ)]
  have he : (∑ i : Fin 2, (b i:ℝ) * Real.log (![2,3] i : ℕ)) = δ p q * Real.log 3 := by
    simp [b,Fin.sum_univ_two,δ_eq,sub_eq_add_neg]
  have hp := Real.log_pos (show (1:ℝ)<3 by norm_num)
  have hb : ∀ i, (b i).natAbs ≤ N := by
    intro i
    fin_cases i
    · simpa [b] using ha.large
    · simpa [b] using ha.small.trans ha.large
  have hh := h b (by rw [he];exact mul_ne_zero (δ_ne _ ha.pos) hp.ne') N hn hb
  have hN : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [he,abs_mul,abs_of_pos hp,Real.rpow_neg hN.le,← one_div,ge_iff_le,
    div_le_iff₀ (Real.rpow_pos_of_pos hN _)] at hh
  have hl : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  nlinarith [mul_le_mul_of_nonneg_right hl
    (show 0 ≤ |δ p q| * (N:ℝ)^C by positivity)]

end SharpJets
end

theorem Conjectures.TriangleLogSaving.Uh01 : (open scoped Classical in
let S := fun N : ℕ => (Finset.range (N+1) ×ˢ Finset.range (N+1)).filter
 (fun t => 2^t.1 * 3^t.2 ≤ N)
let prob := fun (N : ℕ) (u : ℕ × ℕ → ℝ) => (∀ t ∈ S N, 0 ≤ u t) ∧
 (∑ t ∈ S N, u t) = 1
let R := fun (N : ℕ) (u : ℕ × ℕ → ℝ) (j : ℕ) (z w : ℂ) =>
 sSup ((fun x : ℝ => ‖∑ t ∈ S N, (u t : ℂ)*z^t.1*w^t.2 *
 Complex.exp (((x:ℂ)+Complex.I*j)*Real.log ((2:ℝ)^t.1*3^t.2))‖) '' Set.Icc 0 1)
∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N₀ H₀ : ℕ, 16 ≤ N₀ ∧ 16 ≤ H₀ ∧
∀ N H : ℕ, N₀ ≤ N → H₀ ≤ H →
let L := Real.log N
let B := Real.log ((H:ℝ)+1)
let d := min (L*Real.log L) (Real.sqrt (B*Real.log B))
(∀ u, prob N u → ∃ z w : ℂ, ‖z‖ = 1 ∧ ‖w‖ = 1 ∧ ∀ j : ℕ, j ≤ H → Real.exp (-C*L*d) ≤ R N u j z w) ∧
(∃ u, prob N u ∧ ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 → ∃ j : ℕ, j ≤ H ∧ R N u j z w ≤ Real.exp (-c*L*d))) := by
  dsimp only
  obtain ⟨A,hA,hL⟩ := SharpJets.lower_exists
  obtain ⟨c,C,hc,hC,N₀,H₀,hn,hh,hs⟩ := SharpJets.sharp hA hL
  refine ⟨c,C,hc,hC,N₀,H₀,hn,hh,?_⟩
  intro N H hN hH
  obtain ⟨lo,hi⟩ := hs N H hN hH
  constructor
  · intro u hu
    obtain ⟨z,w,hz,hw,he⟩ := lo u ⟨by omega,hu.1,hu.2⟩
    refine ⟨z,w,hz,hw,fun j hj => ?_⟩
    simpa only [SharpJets.peak,SharpJets.eval,SharpJets.sample,SharpJets.slot,SharpJets.waveTerm,
      SharpJets.log_num,SharpJets.slope,mul_assoc] using he j hj
  obtain ⟨u,hu,he⟩ := hi
  refine ⟨u,⟨hu.nn,hu.sum⟩,?_⟩
  intro z w hz hw
  obtain ⟨j,hj,he⟩ := he z w hz hw
  refine ⟨j,hj,?_⟩
  simpa only [SharpJets.peak,SharpJets.eval,SharpJets.sample,SharpJets.slot,SharpJets.waveTerm,
    SharpJets.log_num,SharpJets.slope,mul_assoc] using he
