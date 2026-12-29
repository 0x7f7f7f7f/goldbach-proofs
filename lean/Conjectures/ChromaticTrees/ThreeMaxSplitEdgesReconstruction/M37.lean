import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M03
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M17
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M36

noncomputable section

-- === StanleyM3.Pairing.Rigidity ===
section
/-! Two vanishing elementary functions force all opposite slope
differences to vanish. The argument clears the denominators and uses
the sum-of-squares identity over the original polynomial ring. -/
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {e t : ℕ} {f g : RTree → R} {ε : ℚ}

def energy (f g : RTree → R) (l : Multiset RTree) :=
  ((linProd f g l).coeff 1)^2 - 2 * product f l * (linProd f g l).coeff 2

theorem energy_cons (f g : RTree → R) (x : RTree) (l : Multiset RTree) :
    energy f g (x ::ₘ l) = (g x * product f l)^2 + (f x)^2 * energy f g l := by
  rw [energy,energy,lin_coeff f g x l 0,lin_coeff f g x l 1,lin_zero,
    show product f (x ::ₘ l) = f x * product f l by simp [product]]
  ring

theorem energy_nonneg (f g : RTree → R) (l : Multiset RTree) (z : ℕ → ℚ) :
    0 ≤ MvPolynomial.eval z (energy f g l) := by
  induction l using Multiset.induction_on with
  | empty =>
    have hz : energy f g 0 = 0 := by
      rw [energy,linProd,Multiset.map_zero,Multiset.prod_zero,coeff_one,coeff_one]
      norm_num
    rw [hz,map_zero]
  | cons x l ih =>
    rw [energy_cons,map_add,map_mul (MvPolynomial.eval z) (_^2),map_pow,map_pow]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) ih)

theorem product_ne (hf : ∀ x ∈ l, f x ≠ 0) : product f l ≠ 0 := by
  rw [product,Ne,Multiset.prod_eq_zero_iff]
  intro he
  obtain ⟨z,hz,e⟩ := Multiset.mem_map.mp he
  exact hf z hz e

theorem energy_zero (hf : ∀ x ∈ l, f x ≠ 0) (he : energy f g l = 0) :
    ∀ x ∈ l, g x = 0 := by
  induction l using Multiset.induction_on with
  | empty => simp
  | @cons x l ih =>
    have hs := fun y hy => hf y (Multiset.mem_cons_of_mem hy)
    have hx := hf x (Multiset.mem_cons_self ..)
    rw [energy_cons] at he
    have hg : g x * product f l = 0 := by
      apply MvPolynomial.funext
      intro z
      have h := congrArg (MvPolynomial.eval z) he
      rw [map_add,map_mul (MvPolynomial.eval z) (_^2),map_pow,map_pow,map_zero] at h
      have h₁ := mul_nonneg (sq_nonneg (MvPolynomial.eval z (f x))) (energy_nonneg f g l z)
      rw [map_zero]
      exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
    rw [hg,zero_pow (by decide : 2 ≠ 0),zero_add] at he
    exact Multiset.forall_mem_cons.mpr
      ⟨(mul_eq_zero.mp hg).resolve_right (product_ne hs),
        ih hs ((mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hx))⟩

theorem Probe.rigid (p : Probe a m s k L e l h u ε f g) (hu : Unmatched a m s k l h u)
    (h₁ : deltaAt k l h g 1 = 0) (h₂ : deltaAt k l h g 2 = 0) :
    Common (l+h) g := by
  apply p.cross_common
  intro x hx y hy
  rw [p.relative_delta hx,neg_eq_zero] at h₁ h₂
  have he : energy (relative (label k) x) (relative g x) h = 0 := by
    rw [energy,h₁,h₂,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero]
  have hn (z) (hz : z ∈ h) : relative (label k) x z ≠ 0 :=
    sub_ne_zero.mpr (hu.disjoint hx hz).symm
  exact (sub_eq_zero.mp (energy_zero hn he y hy)).symm

theorem Here.varies (w : Here a m s k j b t l h u) :
    ¬ Common (l+h) (scaled (k-t) (upperLayer j t)) := by
  intro hc
  exact w.initialVaries (fun x hx y hy => mul_left_cancel₀ (shift_ne _) (hc x hx y hy))

theorem Here.few (w : Here a m s k j b t l h u) : m ≤ 4 := by
  by_contra! h
  exact w.varies (w.probe.rigid w.toUnmatched (w.delta_zero (q := 1) (by decide) (by omega))
    (w.delta_zero (q := 2) (by decide) (by omega)))

end StanleyM3.Pairing
end

-- === StanleyM3.Pairing.Deck ===
section
/-! Enumerate the two multisets only to apply finite-dimensional linear
algebra. The slot type distinguishes equal entries with multiplicity. -/
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset

abbrev Fr := FractionRing R
abbrev emb := algebraMap R Fr

theorem emb_injective : Function.Injective emb := IsFractionRing.injective R Fr

theorem emb_ne (h : A ≠ 0) : emb A ≠ 0 := by
  rw [← map_zero emb]; exact emb_injective.ne h

structure Deck (m : ℕ) (l h : Multiset RTree) where
  left : Fin m → RTree
  right : Fin m → RTree
  listL : univ.val.map left = l
  listR : univ.val.map right = h

theorem has_deck (p : Pair a m s l h u v) : Nonempty (Deck m l h) := by
  obtain ⟨x,hx⟩ := listing l p.lenL
  obtain ⟨y,hy⟩ := listing h p.lenR
  exact ⟨x,y,hx,hy⟩

namespace Deck
variable (D : Deck m l h) {f g : RTree → R}

def tree (i : Slot m) := Sum.elim D.left D.right i

theorem left_mem (i : Fin m) : D.left i ∈ l := by
  apply Eq.mp (congrArg (fun t => D.left i ∈ t) D.listL)
  exact Multiset.mem_map.mpr ⟨i,by simp,rfl⟩

theorem right_mem (i : Fin m) : D.right i ∈ h := by
  apply Eq.mp (congrArg (fun t => D.right i ∈ t) D.listR)
  exact Multiset.mem_map.mpr ⟨i,by simp,rfl⟩

theorem mem (i : Slot m) : D.tree i ∈ l+h := by
  cases i with
  | inl i => exact Multiset.mem_add.mpr (.inl (D.left_mem i))
  | inr i => exact Multiset.mem_add.mpr (.inr (D.right_mem i))

theorem occurs (hx : x ∈ l+h) : ∃ i, D.tree i = x := by
  rcases Multiset.mem_add.mp hx with hx|hx
  · rw [← D.listL] at hx
    obtain ⟨i,_,he⟩ := Multiset.mem_map.mp hx
    exact ⟨.inl i,he⟩
  rw [← D.listR] at hx
  obtain ⟨i,_,he⟩ := Multiset.mem_map.mp hx
  exact ⟨.inr i,he⟩

def col : (RTree → R) →+* Vec Fr m where
  toFun f i := emb (f (D.tree i))
  map_one' := by funext i; exact map_one emb
  map_zero' := by funext i; exact map_zero emb
  map_add' f g := by funext i; exact map_add emb _ _
  map_mul' f g := by funext i; exact map_mul emb _ _

theorem col_apply (f : RTree → R) (i : Slot m) : D.col f i = emb (f (D.tree i)) := rfl

theorem col_congr (hfg : ∀ x ∈ l+h, f x = g x) : D.col f = D.col g := by
  funext i
  rw [col_apply,col_apply,hfg _ (D.mem i)]

theorem col_const (F : R) : D.col (fun _ => F) = emb F • (1:Vec Fr m) := by
  funext i
  rw [col_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]

theorem col_scale (F : R) (f : RTree → R) :
    D.col (fun z => F*f z) = emb F • D.col f := by
  funext i
  rw [col_apply,map_mul,Pi.smul_apply,col_apply,smul_eq_mul]

theorem col_common (he : Common (l+h) f) :
    ∃ t : Fr, D.col f = t • (1:Vec Fr m) := by
  by_cases hm : 0 < m
  · let i : Fin m := ⟨0,hm⟩
    refine ⟨emb (f (D.left i)),?_⟩
    rw [← col_const]
    exact D.col_congr (fun z hz => he z hz _ (Multiset.mem_add.mpr (.inl (D.left_mem i))))
  refine ⟨0,?_⟩
  funext i
  cases i with
  | inl i => have := i.isLt; omega
  | inr i => have := i.isLt; omega

theorem common_of_col {t : Fr} (he : D.col f = t • (1:Vec Fr m)) : Common (l+h) f := by
  intro x hx y hy
  obtain ⟨i,rfl⟩ := D.occurs hx
  obtain ⟨j,rfl⟩ := D.occurs hy
  apply emb_injective
  rw [← col_apply,← col_apply,he]
  simp

theorem contrast_col (f : RTree → R) : contrast Fr m (D.col f) = emb (bracket l h f) := by
  rw [bracket,list_sum D.listL,list_sum D.listR,map_sub,map_sum,map_sum]
  rfl

theorem apart (w : Unmatched a m s k l h u) : Apart (D.col (label k)) :=
  fun i j => emb_injective.ne (w.disjoint (D.left_mem i) (D.right_mem j))

def level (f : RTree → R) (i : ℕ) := D.col (fun x => layer (f x) i)

theorem level_congr (hfg : ∀ x ∈ l+h, Agree n (f x) (g x)) (hi : i < n) :
    D.level f i = D.level g i := D.col_congr fun x hx => hfg x hx i hi

theorem level_add (f g : RTree → R) (i : ℕ) :
    D.level (fun x => f x + g x) i = D.level f i + D.level g i := by
  funext j
  simp only [level,col_apply,Connected.layer_add,map_add,Pi.add_apply]

theorem level_sub (f g : RTree → R) (i : ℕ) :
    D.level (fun x => f x - g x) i = D.level f i - D.level g i := by
  funext j
  simp only [level,col_apply,StanleyM3.Path.layer_sub,map_sub,Pi.sub_apply]

theorem level_mul (f g : RTree → R) (i : ℕ) :
    D.level (fun x => f x*g x) i =
      ∑ p ∈ antidiagonal i, D.level f p.1 * D.level g p.2 := by
  funext j
  simp only [level,col_apply,layer,map_mul,coeff_mul,map_sum,Finset.sum_apply,Pi.mul_apply]

end Deck
end StanleyM3.Pairing
end

-- === StanleyM3.Pairing.MixedMoments ===
section
/-! Polarizing the truncated Newton identities yields all mixed marked
power sums. The leading homogeneous label may be pulled out before
reading the remaining weight. -/
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset
variable {e : ℕ} {f g : RTree → R} {ε : ℚ}

def momentPoly (f g : RTree → R) (n : ℕ) (l : Multiset RTree) :=
  (l.map fun x => (C (f x)*X+C (g x))^n).sum

theorem moment_eval (f g : RTree → R) (n : ℕ) (l : Multiset RTree) (z : R) :
    (momentPoly f g n l).eval z = (l.map fun x => (z*f x+g x)^n).sum := by
  induction l using Multiset.induction_on with
  | empty => simp [momentPoly]
  | cons x l ih =>
    unfold momentPoly at *
    rw [Multiset.map_cons,Multiset.sum_cons,eval_add,ih,eval_pow,eval_add,eval_mul,eval_C,
      eval_X,eval_C,mul_comm,Multiset.map_cons,Multiset.sum_cons]

theorem affine_power (A B : R) (i j : ℕ) :
    ((C A*X+C B)^(i+j)).coeff i = (i+j).choose i • (A^i*B^j) := by
  have he (d : ℕ) :
      (C A*X)^d * C B^(i+j-d) * ((i+j).choose d : R[X]) =
      C (A^d*B^(i+j-d)*((i+j).choose d : R)) * X^d := by
    rw [map_mul,map_mul,map_pow,map_pow,map_natCast,mul_pow]
    ring
  rw [add_pow,finsetSum_coeff]
  simp_rw [he,coeff_C_mul_X_pow]
  rw [sum_eq_single_of_mem i (mem_range.mpr (by omega)),ite_eq_left rfl,
    Nat.add_sub_cancel_left,nsmul_eq_mul,mul_comm]
  exact fun d _ hd => ite_eq_right hd.symm

theorem moment_coeff (f g : RTree → R) (l : Multiset RTree) (i j : ℕ) :
    (momentPoly f g (i+j) l).coeff i =
      (i+j).choose i • (l.map fun x => f x^i * g x^j).sum := by
  induction l using Multiset.induction_on with
  | empty => simp [momentPoly]
  | cons x l ih =>
    unfold momentPoly at *
    rw [Multiset.map_cons,Multiset.sum_cons,coeff_add,affine_power,ih,Multiset.map_cons,
      Multiset.sum_cons,smul_add]

theorem Stage.moments (w : Stage a m s k L e l h u)
    (hf : Supports a L e (l+h) f) (hg : Supports a L e (l+h) g) (i j : ℕ) :
    Agree (m*k) (l.map fun x => f x^i * g x^j).sum (h.map fun x => f x^i * g x^j).sum := by
  have hh := agree_coeff (n := m*k) (P := momentPoly f g (i+j) l)
    (Q := momentPoly f g (i+j) h) (fun z => by
      rw [moment_eval,moment_eval]
      exact w.powers ((hf.scale (low_const _ z)).plus hg) _) i
  rw [moment_coeff,moment_coeff] at hh
  exact Agree.cancel_smul (Nat.choose_pos (Nat.le_add_right _ _)).ne' hh

theorem sum_layer (l : Multiset RTree) (f : RTree → R) (n : ℕ) :
    layer (l.map f).sum n = (l.map fun x => layer (f x) n).sum := by
  induction l using Multiset.induction_on with
  | empty => simp [layer]
  | cons x l ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,Connected.layer_add,ih,Multiset.map_cons,
      Multiset.sum_cons]

namespace Deck
variable (D : Deck m l h)

theorem contrast_level (f : RTree → R) (i : ℕ) :
    contrast Fr m (D.level f i) = emb (layer (bracket l h f) i) := by
  rw [level,contrast_col,bracket,bracket,StanleyM3.Path.layer_sub,sum_layer,sum_layer]

theorem zero_level (he : Agree n (l.map f).sum (h.map f).sum) (hi : i < n) :
    contrast Fr m (D.level f i) = 0 := by
  rw [contrast_level,bracket,layers_agree (agree_sub.mpr he) hi,map_zero]

theorem level_pure (hp : ∀ z ∈ l+h, Pure n (f z)) (g : RTree → R) (i : ℕ) :
    D.level (fun z => f z*g z) (n+i) = D.col f * D.level g i := by
  funext j
  rw [level,level,Pi.mul_apply,col_apply,col_apply,col_apply,
    mul_comm (f _),M3.split_pure (hp _ (D.mem j)),ite_eq_left (Nat.le_add_right ..),
    Nat.add_sub_cancel_left,map_mul,mul_comm]

theorem level_top (hp : ∀ z ∈ l+h, WeightAt (f z) n (g z)) :
    D.level f n = D.col g := D.col_congr fun z hz => (hp z hz).value

theorem level_low (hp : ∀ z ∈ l+h, Agree n (f z) 0) (hi : i < n) :
    D.level f i = 0 := by
  funext j
  rw [level,col_apply,layers_agree (hp _ (D.mem j)) hi,map_zero]
  rfl

end Deck

theorem weight_power (hf : WeightAt F n A) (j : ℕ) : WeightAt (F^j) (j*n) (A^j) := by
  induction j with
  | zero => simp only [pow_zero,zero_mul]; exact ⟨fun _ h => by omega,by simp [layer]⟩
  | succ j ih => rw [pow_succ,pow_succ,Nat.succ_mul]; exact ih.mul hf

namespace Probe
variable (p : Probe a m s k L e l h u ε f g)
include p

theorem power_level (D : Deck m l h) (i j : ℕ) (hn : i*k+n < m*k) :
    contrast Fr m (D.col (label k)^i * D.level (fun z => f z^j) n) = 0 := by
  have he := D.zero_level (p.moments (p.toStage.theta (.inl p.later)) p.support i j) hn
  have hh (z : RTree) (_ : z ∈ l+h) : Pure (i*k) (label k z ^ i) := by
    rw [Nat.mul_comm]
    exact pure_pow (layer_pure _ _) _
  rw [D.level_pure (f := fun z => label k z ^ i) (g := fun z => f z ^ j) hh,
    show D.col (fun z => label k z ^ i) = D.col (label k)^i from map_pow D.col _ _] at he
  exact he

theorem vanishing (D : Deck m l h) :
    Vanish (D.col (label k)) (D.col g) (m-1) := by
  intro i j hij
  have hm := p.three
  have he := p.power_level D i j (n := j*k)
    (by rw [← Nat.add_mul];exact Nat.mul_lt_mul_of_pos_right (by omega) p.positive)
  rw [D.level_top (f := fun z => f z^j) (g := fun z => g z^j)
      (fun z hz => weight_power (p.lead z hz) j),
    show D.col (fun z => g z ^ j) = D.col g^j from map_pow D.col _ _] at he
  exact he

end Probe
end StanleyM3.Pairing
end

-- === StanleyM3.Pairing.AffineLabels ===
section
/-! A column affine in the leading labels has a single common secant
slope. Its marked coefficients are the binomial expansion of this slope. -/
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {e t : ℕ} {f g : RTree → R} {ε : ℚ} {c d' : Fr}

theorem affine_coeff (c : Fr) (hq : q ≤ m) :
    ((1+X*C c)^m).coeff q = c^q * (m.choose q : Fr) := by
  rw [add_comm,add_pow,finsetSum_coeff]
  have ht (i : ℕ) : (X*C c)^i * 1^(m-i) * (m.choose i:Fr[X]) =
      C (c^i * (m.choose i:Fr)) * X^i := by
    rw [map_mul,map_pow,map_natCast,mul_pow];ring
  simp_rw [ht,coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single_of_mem q (Finset.mem_range.mpr (Nat.lt_succ_of_le hq)),
    ite_eq_left rfl]
  exact fun i _ hi => ite_eq_right (Ne.symm hi)

theorem affine_lin (he : ∀ z ∈ h, emb (g z) = c * emb (f z)) :
    (linProd f g h).map emb = C (emb (product f h)) * (1+X*C c)^h.card := by
  induction h using Multiset.induction_on with
  | empty => simp [linProd,product]
  | @cons y h ih =>
    rw [lin_cons,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_mul,
      Polynomial.map_X,Polynomial.map_C,Polynomial.map_C,
      he y (Multiset.mem_cons_self ..),ih (fun z hz => he z (Multiset.mem_cons_of_mem hz)),
      show product f (y ::ₘ h) = f y * product f h by simp [product],map_mul,map_mul,map_mul,
      Multiset.card_cons,pow_succ]
    ring

theorem Deck.affine_values (D : Deck m l h)
    (he : c • D.col (label k) + d' • (1:Vec Fr m) = D.col g)
    (hx : x ∈ l+h) : emb (g x) = c * emb (label k x) + d' := by
  obtain ⟨i,rfl⟩ := D.occurs hx
  have he' := congrFun he i
  rw [Pi.add_apply,Pi.smul_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,smul_eq_mul,
    mul_one,col_apply,col_apply] at he'
  exact he'.symm

namespace Probe
variable (p : Probe a m s k L e l h u ε f g)
include p

theorem affine_delta (D : Deck m l h)
    (he : c • D.col (label k) + d' • (1:Vec Fr m) = D.col g) (hq : q ≤ m) :
    emb (deltaAt k l h g q) = emb (labelDelta k l h) * (c^q * (m.choose q:Fr)) := by
  obtain ⟨x,hx⟩ := p.exists_left
  have hz : labelDelta k l h = -(product (relative (label k) x) h) := by
    have hh := p.relative_delta hx 0
    rwa [deltaAt,coeff_sub,lin_zero,lin_zero,lin_zero] at hh
  have ht (y) (hy : y ∈ h) : emb (relative g x y) = c * emb (relative (label k) x y) := by
    rw [relative,relative,map_sub,map_sub,
      D.affine_values he (Multiset.mem_add.mpr (.inr hy)),
      D.affine_values he (Multiset.mem_add.mpr (.inl hx))]
    ring
  rw [p.relative_delta hx,map_neg,← coeff_map,affine_lin ht,p.lenR,coeff_C_mul,
    affine_coeff _ hq,hz,map_neg,neg_mul]

theorem affine_constant (D : Deck m l h) (hu : Unmatched a m s k l h u)
    (he : D.col g ∈ affineLine (D.col (label k))) (hz : deltaAt k l h g 1 = 0) :
    Common (l+h) g := by
  obtain ⟨c,d',hh⟩ := line_mem.mp he
  have hm := p.three
  have heq := p.affine_delta D hh (q := 1) (by omega)
  rw [hz,map_zero,pow_one,show m.choose 1 = m by simp] at heq
  have hc := (mul_eq_zero.mp ((mul_eq_zero.mp heq.symm).resolve_left (emb_ne hu.nonzero))).resolve_right
    (Nat.cast_ne_zero.mpr (by omega))
  rw [hc,zero_smul,zero_add] at hh
  exact D.common_of_col hh.symm

theorem affine_relation (D : Deck m l h) (hm : m = 3)
    (he : D.col g ∈ affineLine (D.col (label k))) :
    (deltaAt k l h g 1)^2 = 3*labelDelta k l h*deltaAt k l h g 2 := by
  obtain ⟨c,d',hh⟩ := line_mem.mp he
  apply emb_injective
  rw [map_pow,map_mul,map_mul,map_ofNat,p.affine_delta D hh (q := 1) (by omega),
    p.affine_delta D hh (q := 2) (by omega),hm]
  norm_num [Nat.choose]
  ring

end Probe

theorem Here.nonlinear (w : Here a m s k j b t l h u) (D : Deck m l h) :
    D.col (scaled (k-t) (upperLayer j t)) ∉ affineLine (D.col (label k)) :=
  fun he => w.varies (w.probe.affine_constant D w.toUnmatched he
    (w.delta_zero (by decide) (by have := w.three;omega)))

end StanleyM3.Pairing
end

-- === StanleyM3.Pairing.Convolve ===
section
/-! Shifted weight convolution and the two endpoint terms. -/
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset
variable {f g : RTree → R}

namespace Deck
variable (D : Deck m l h)

theorem convolve (hf : ∀ x ∈ l+h, Agree i (f x) 0)
    (hg : ∀ x ∈ l+h, Agree j (g x) 0) (n : ℕ) :
    D.level (fun x => f x*g x) (i+j+n) =
      ∑ t ∈ range (n+1), D.level f (i+t) * D.level g (j+(n-t)) := by
  rw [level_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hs : Ico i (i+n+1) ⊆ range (i+j+n+1) := by
    intro t ht
    have := mem_Ico.mp ht
    rw [mem_range]; omega
  rw [← sum_subset hs,Finset.sum_Ico_eq_sum_range,show i+n+1-i=n+1 by omega]
  · apply sum_congr rfl
    intro t ht
    have := mem_range.mp ht
    rw [show i+j+n-(i+t)=j+(n-t) by omega]
  intro t ht hn
  have := mem_range.mp ht
  rw [mem_Ico] at hn
  by_cases he : t < i
  · rw [D.level_low hf he,zero_mul]
  rw [D.level_low hg (by omega),mul_zero]

theorem endpoints (hf : ∀ x ∈ l+h, Agree i (f x) 0)
    (hg : ∀ x ∈ l+h, Agree j (g x) 0) (hn : 0 < n) :
    D.level (fun x => f x*g x) (i+j+n) =
      (D.level f i * D.level g (j+n) +
        ∑ t ∈ Ico 1 n, D.level f (i+t) * D.level g (j+(n-t))) +
          D.level f (i+n)*D.level g j := by
  rw [D.convolve hf hg,sum_range_succ,sum_range_eq_add_Ico _ hn,
    Nat.add_zero,Nat.sub_zero,Nat.sub_self,Nat.add_zero]

theorem level_agree (hf : ∀ x ∈ l+h, Agree n (f x) 0) (g : RTree → R)
    (hi : i < n) : D.level (fun x => f x*g x) i = 0 :=
  D.level_low (n := n) (fun x hx => by
    simpa using (hf x hx).mul (Agree.refl n (g x))) hi

theorem level_scalar (A : R) (f : RTree → R) (i : ℕ) :
    D.level (fun x => A*f x) i =
      ∑ p ∈ antidiagonal i, emb (layer A p.1) • D.level f p.2 := by
  rw [D.level_mul (fun _ => A)]
  apply sum_congr rfl
  intro p _
  rw [show D.level (fun _ => A) p.1 = emb (layer A p.1) • (1:Vec Fr m) from
    D.col_const _,smul_mul_assoc,one_mul]

theorem level_C (f : RTree → R) (n i : ℕ) :
    D.level (fun x => complete n (f x)) i =
      if i = n then ∑ k ∈ range n, emb (p (n-k)) • D.level f k else 0 := by
  funext j
  rw [level,col_apply,layer,complete_pure,coeff_C_mul_X_pow]
  split
  · rw [complete,map_sum,Finset.sum_apply]
    apply sum_congr rfl
    intro k _
    rw [level,Pi.smul_apply,col_apply,map_mul,smul_eq_mul]
  rw [map_zero]; rfl

end Deck

end StanleyM3.Pairing
end

-- === StanleyM3.Pairing.PowerPlane ===
section
/-! Extract one new coefficient from a power of a column. Terms involving
only earlier coefficients are evaluations of polynomials of degree at
most the number of factors. -/
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset
variable {e t : ℕ} {f g : RTree → R} {ε : ℚ}

namespace Deck

def series (D : Deck m l h) (f : RTree → R) (k q i : ℕ) :=
  D.level (fun z => f z^q) (q*k+i)

theorem series_one (D : Deck m l h) (f : RTree → R) (k i : ℕ) :
    D.series f k 1 i = D.level f (k+i) := by simp [series]

end Deck

namespace Probe
variable (p : Probe a m s k L e l h u ε f g) (D : Deck m l h)
include p

theorem leading_power (q : ℕ) : D.level (fun z => f z^q) (q*k) = D.col g ^ q := by
  rw [D.level_top (f := fun z => f z^q) (g := fun z => g z^q)
    (fun z hz => weight_power (p.lead z hz) q)]
  exact map_pow D.col g q

theorem power_next (q i : ℕ) :
    D.series f k (q+1) i =
      ∑ j ∈ range (i+1), D.level f (k+j)*D.series f k q (i-j) := by
  unfold Deck.series
  rw [Nat.succ_mul,Nat.add_comm (q*k) k,
    show (fun z => f z^(q+1)) = (fun z => f z*(f z)^q) from funext fun _ => pow_succ' _ _]
  exact D.convolve (fun z hz => (p.lead z hz).low)
    (fun z hz => (weight_power (p.lead z hz) q).low) i

theorem power_tests (hv : ∀ i < t, D.level f (k+i) ∈ affinePlane (D.col (label k)) (D.col g))
    (q : ℕ) (hi : i < t) :
    D.series f k q i ∈ tests (D.col (label k)) (D.col g) q := by
  induction q generalizing i with
  | zero =>
    have he : D.series f k 0 i = emb (layer 1 i) • (1:Vec Fr m) := by
      simp only [Deck.series,pow_zero,zero_mul,zero_add,Deck.level]
      exact D.col_const _
    rw [he]
    apply Submodule.smul_mem
    simpa using test_monomial (D.col (label k)) (D.col g) (show 0+0 ≤ 0 by omega)
  | succ q ih =>
    rw [p.power_next D]
    apply Submodule.sum_mem
    intro j hj
    have := mem_range.mp hj
    rw [Nat.add_comm q 1]
    exact test_product (plane_tests _ _ (hv j (by omega))) (ih (by omega))

theorem isolate_power (ht : 0 < t)
    (hv : ∀ i < t, D.level f (k+i) ∈ affinePlane (D.col (label k)) (D.col g))
    (q : ℕ) :
    ∃ B ∈ tests (D.col (label k)) (D.col g) (q+1),
      D.series f k (q+1) t = (q+1) • ((D.col g)^q * D.level f (k+t)) + B := by
  induction q with
  | zero =>
    refine ⟨0,zero_mem _,?_⟩
    rw [Deck.series_one,pow_zero,one_mul,zero_add,one_smul,add_zero]
  | succ q ih =>
    obtain ⟨B,hB,he⟩ := ih
    let S := ∑ j ∈ Ico 1 t, D.level f (k+j) * D.series f k (q+1) (t-j)
    have hg := plane_tests _ _ (second_plane (D.col (label k)) (D.col g))
    have hS : S ∈ tests (D.col (label k)) (D.col g) (q+1+1) := by
      rw [Nat.add_comm (q+1) 1]
      apply Submodule.sum_mem
      intro j hj
      obtain ⟨hp,hl⟩ := mem_Ico.mp hj
      exact test_product (plane_tests _ _ (hv _ hl)) (p.power_tests D hv (q+1) (by omega))
    refine ⟨B*D.col g + S,add_mem (test_product hB hg) hS,?_⟩
    have hz : D.series f k (q+1) 0 = D.col g ^ (q+1) := by
      exact p.leading_power D _
    rw [p.power_next D,sum_range_succ,sum_range_eq_add_Ico _ ht,
      Nat.add_zero,Nat.sub_zero,Nat.sub_self,hz,D.level_top p.lead,he]
    change _ + S + _ = _
    simp only [nsmul_eq_mul,Nat.cast_succ,pow_succ]
    ring

theorem affine_layer (hu : Unmatched a m s k l h u) (hm : m ≤ 4)
    (hn : D.col g ∉ affineLine (D.col (label k))) (ht : t < k) :
    D.level f (k+t) ∈ affinePlane (D.col (label k)) (D.col g) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases hz : t = 0
    · rw [hz,Nat.add_zero,D.level_top p.lead]
      exact second_plane _ _
    have hv := p.vanishing D
    rw [plane_criterion p.three hm (D.apart hu) hv hn]
    intro i j hij
    have hle : i+(j+1)+1 ≤ m := by have := p.three;omega
    have hp : i*k+((j+1)*k+t) < m*k := by
      have hh := Nat.mul_le_mul_right k hle
      rw [Nat.succ_mul,Nat.add_mul] at hh
      omega
    have he := p.power_level D i (j+1) hp
    obtain ⟨B,hB,heq⟩ := p.isolate_power D (Nat.pos_of_ne_zero hz)
      (fun r hr => ih r hr (hr.trans ht)) j
    have hb : contrast Fr m (D.col (label k)^i * B) = 0 := by
      apply hv.zero
      apply tests_mono (show i+(j+1) ≤ m-1 by omega)
      apply test_product _ hB
      simpa using test_monomial (D.col (label k)) (D.col g) (show i+0 ≤ i by omega)
    change contrast Fr m (D.col (label k)^i * D.series f k (j+1) t) = 0 at he
    rw [heq,mul_add,mul_smul_comm,← mul_assoc,map_add,hb,add_zero,map_nsmul,nsmul_eq_mul] at he
    exact (mul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))

end Probe
end StanleyM3.Pairing
end

-- === StanleyM3.Pairing.Transfer ===
section
/-! Transfer a linear constraint from the first layers of a new upper
tree to every layer of its polynomial. The common path contributes a
unit, and rebuilding adds only products by fixed polynomials, sums and
completions. -/
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset
variable {t : ℕ} {f g : RTree → R}

namespace Deck
variable (D : Deck m l h) {W : Submodule Fr (Vec Fr m)}

def InSpace (W : Submodule Fr (Vec Fr m)) (f : RTree → R) :=
  ∀ n, D.level f n ∈ W

theorem cancel_fixed (ha : layer A 0 = 1)
    (hh : ∀ i < n, D.level (fun z => A*f z) i ∈ W) (hi : i < n) : D.level f i ∈ W := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have he := hh i hi
    rw [D.level_scalar,← add_sum_erase _ _ (show (0,i) ∈ antidiagonal i by simp),ha,
      map_one,one_smul] at he
    apply (W.add_mem_iff_left _).mp he
    apply Submodule.sum_mem
    rintro ⟨a,b⟩ hb
    simp only [mem_erase,mem_antidiagonal,ne_eq,Prod.mk.injEq] at hb
    exact W.smul_mem _ (ih b (by omega) (by omega))

variable {D}

theorem InSpace.fixed (hf : D.InSpace W f) (A : R) :
    D.InSpace W (fun z => A*f z) := by
  intro i
  rw [D.level_scalar]
  exact Submodule.sum_mem _ fun _ _ => W.smul_mem _ (hf _)

theorem InSpace.add (hf : D.InSpace W f) (hg : D.InSpace W g) :
    D.InSpace W (fun z => f z+g z) := by
  intro i
  rw [D.level_add]
  exact W.add_mem (hf i) (hg i)

theorem InSpace.complete (hf : D.InSpace W f) (j : ℕ) :
    D.InSpace W (fun z => StanleyM3.complete j (f z)) := by
  intro i
  rw [D.level_C]
  split
  · exact Submodule.sum_mem _ fun _ _ => W.smul_mem _ (hf _)
  exact W.zero_mem

theorem InSpace.congr (hf : D.InSpace W f) (he : ∀ z ∈ l+h, f z = g z) :
    D.InSpace W g := by
  intro i
  unfold level
  rw [← D.col_congr (f := fun z => layer (f z) i) (g := fun z => layer (g z) i)
    (fun z hz => by rw [he z hz])]
  exact hf _

theorem InSpace.attach {Y : RTree → RTree} (hf : D.InSpace W (fun z => (Y z).P))
    (hy : ∀ z ∈ l+h, (Y z).order = n) : D.InSpace W (fun z => (Y z).Q) := by
  apply (hf.add (hf.complete n)).congr
  intro z hz
  rw [Q_eq,U,hy z hz]

theorem InSpace.path {Y : RTree → RTree} (hf : D.InSpace W (fun z => (Y z).P))
    (hy : ∀ z ∈ l+h, (Y z).order = n) (p : List RTree) :
    D.InSpace W (fun z => (plug p (Y z)).P) := by
  induction p with
  | nil => exact hf
  | cons x p ih =>
    have ho : ∀ z ∈ l+h, (plug p (Y z)).order = StanleyM3.Path.span p+n := by
      intro z hz
      rw [order_plug,hy z hz]
    apply ((ih.attach ho).fixed x.P).congr
    intro z _
    rw [plug,P_link]

end Deck

namespace Defect
variable (w : Defect a m s k j b t l h u)
include w

theorem uniform :
    ∃ (p : List RTree) (Y : RTree → RTree), ∀ z ∈ l+h,
      (Y z).order = j-b ∧ upper z j = plug p (Y z) := by
  classical
  obtain ⟨x,hx⟩ := w.exists_left
  have hx' : x ∈ l+h := Multiset.mem_add.mpr (.inl hx)
  have he (z : RTree) : ∃ y : RTree, z ∈ l+h →
      y.order = j-b ∧ upper z j = plug (route x b) y := by
    by_cases hz : z ∈ l+h
    · have h := w.last z hz
      have hb := h.2.2.1
      have hh := w.half
      have ho := w.maximal z hz
      obtain ⟨y,_,hy,hp,_⟩ := correctpath h (by omega)
      rw [(w.same hz hx').route_eq (show b ≤ j-1 by omega) (by omega)] at hp
      exact ⟨y,fun _ => ⟨hy,hp⟩⟩
    exact ⟨x,fun h => (hz h).elim⟩
  choose Y hY using he
  exact ⟨route x b,Y,hY⟩

theorem transfer (D : Deck m l h) {W : Submodule Fr (Vec Fr m)}
    (hp : ∀ i < j-b, D.col (upperLayer j i) ∈ W) :
    D.InSpace W (fun z => (upper z j).Q) := by
  obtain ⟨p,Y,hY⟩ := w.uniform
  have hy (z) (hz : z ∈ l+h) := (hY z hz).1
  have ht : D.InSpace W (fun z => (Y z).P) := by
    intro i
    by_cases hi : i < j-b
    · apply D.cancel_fixed (n := j-b) (off_zero p) _ hi
      intro n hn
      have he : D.level (fun z => off p*(Y z).P) n = D.col (upperLayer j n) := by
        apply D.col_congr
        intro z hz
        rw [upperLayer,(hY z hz).2]
        exact (truncate_path p (Y z) n (hn.trans_eq (hy z hz).symm)).symm
      rw [he]
      exact hp n hn
    have he : D.level (fun z => (Y z).P) i = 0 := by
      funext q
      rw [Deck.level,Deck.col_apply,layer,coeff_eq_zero_of_natDegree_lt
        ((Y (D.tree q)).P_degree.trans_le ((hy _ (D.mem q)).trans_le (not_lt.mp hi))),map_zero]
      rfl
    rw [he]; exact W.zero_mem
  have ho (z) (hz : z ∈ l+h) : (upper z j).order = j := (w.present hz).upper_order w.jpos
  apply Deck.InSpace.attach _ ho
  apply (ht.path hy p).congr
  intro z hz
  rw [(hY z hz).2]

end Defect
end StanleyM3.Pairing
end

-- === StanleyM3.Pairing.UpperSpace ===
section
/-! The endpoint of the affine range uses the actual intervening
segments. Recover their full omitted polynomials before rebuilding
the common route. -/
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {t : ℕ} {D : Deck m l h}

def upperSpace (D : Deck m l h) (k j t : ℕ) :=
  affinePlane (D.col (label k)) (D.col (scaled (k-t) (upperLayer j t)))

namespace Here
variable (w : Here a m s k j b t l h u) (D : Deck m l h)
include w

theorem paid_early (hi : i < 2*k) :
    D.level (scaled (k-t) (newMark j t)) i ∈ upperSpace D k j t := by
  by_cases hk : i < k
  · rw [D.level_low (n := k) (fun _ hx => (w.j_lead hx).low) hk]
    exact Submodule.zero_mem _
  rw [show i = k+(i-k) by omega]
  exact w.probe.affine_layer D w.toUnmatched w.few (w.nonlinear D) (by omega)

theorem unscaled_early (hi : i < k+t) :
    D.level (newMark j t) i ∈ upperSpace D k j t := by
  have hs := w.small.2
  have he := w.paid_early D (i := k-t+i) (by omega)
  change D.level (fun z => shift (k-t) * newMark j t z) (k-t+i) ∈ _ at he
  rw [D.level_pure (f := fun _ => shift (k-t)) (fun _ _ => shift_pure _),
    D.col_const,smul_mul_assoc,one_mul] at he
  have h := (upperSpace D k j t).smul_mem (emb (shift (k-t)))⁻¹ he
  rwa [inv_smul_smul₀ (emb_ne (shift_ne _))] at h

theorem upper_member (hi : i < j-b) : D.col (upperLayer j i) ∈ upperSpace D k j t := by
  by_cases ht : i < t
  · obtain ⟨c,hc⟩ := D.col_common (w.initialSame _ ht)
    rw [hc]
    unfold upperSpace
    exact Submodule.smul_mem _ _ (base_plane _ _)
  have hw := w.width
  have hq := Nat.mul_le_mul_right (j-k) (show 2 ≤ m-1 by have := w.three;omega)
  have hs := w.after
  have hv : D.level (newMark j t) i = D.col (upperLayer j i) := by
    apply D.col_congr
    intro z hz
    rw [newMark,Connected.layer_add,StanleyM3.Path.layer_sub,initial_layer,
      ite_eq_right ht,sub_zero,label,upper_low z (show i < j by omega),add_zero,
      truncate_Q _ _ (by rw [(w.present hz).upper_order w.jpos]; omega)]
    rfl
  rw [← hv]
  exact w.unscaled_early D (by have := w.tpos; omega)

theorem paid_endpoint :
    D.level (scaled (k-t) (newMark j t)) (2*k) ∈ upperSpace D k j t := by
  have ht := w.small
  have hu := w.transfer D (W := upperSpace D k j t) (fun _ hi => w.upper_member D hi)
  have he : D.level (newMark j t) (k+t) =
      D.level (fun z => (upper z j).Q) (k+t) := by
    apply D.col_congr
    intro z _
    rw [newMark,Connected.layer_add,StanleyM3.Path.layer_sub,initial_layer,
      ite_eq_right (by omega),sub_zero,label,upper_low z (show k+t < j by omega),add_zero]
  change D.level (fun z => shift (k-t) * newMark j t z) (2*k) ∈ _
  rw [show 2*k = k-t+(k+t) by omega,
    D.level_pure (f := fun _ => shift (k-t)) (fun _ _ => shift_pure _),
    D.col_const,smul_mul_assoc,one_mul,he]
  exact Submodule.smul_mem _ _ (hu _)

theorem paid_full (hi : i ≤ 2*k) :
    D.level (scaled (k-t) (newMark j t)) i ∈ upperSpace D k j t := by
  rcases hi.eq_or_lt with e|e
  · rw [e]; exact w.paid_endpoint D
  exact w.paid_early D e

theorem second_mixed :
    layer (bracket l h (fun z =>
      label k z^(m-3) * (scaled (k-t) (newMark j t) z)^2)) (m*k) = 0 := by
  obtain ⟨D⟩ := has_deck w.toPair
  let F := scaled (k-t) (newMark j t)
  let U := D.col (label k)
  let V := D.col (scaled (k-t) (upperLayer j t))
  have hm := w.three
  have he : m*k = (m-3)*k+3*k := by rw [← Nat.add_mul,Nat.sub_add_cancel hm]
  have hp (z : RTree) (_ : z ∈ l+h) : Pure ((m-3)*k) (label k z^(m-3)) := by
    rw [Nat.mul_comm]
    exact pure_pow (layer_pure _ _) _
  apply emb_injective
  rw [← D.contrast_level,map_zero,he,
    D.level_pure (f := fun z => label k z^(m-3)) (g := fun z => F z ^ 2) hp,
    show D.col (fun z => label k z^(m-3)) = U^(m-3) from map_pow D.col _ _,
    show (fun z => F z^2) = (fun z => F z * F z) from funext (fun _ => sq _),
    D.level_mul,Finset.mul_sum,map_sum]
  apply Finset.sum_eq_zero
  rintro ⟨i,q⟩ hi
  have hiq := Finset.mem_antidiagonal.mp hi
  change contrast Fr m (U^(m-3) * (D.level F i * D.level F q)) = 0
  have hz (n) (hn : n < k) : D.level F n = 0 :=
    D.level_low (n := k) (fun _ hx => (w.j_lead hx).low) hn
  by_cases h₁ : i < k
  · rw [hz i h₁,zero_mul,mul_zero,map_zero]
  by_cases h₂ : q < k
  · rw [hz q h₂,mul_zero,mul_zero,map_zero]
  have hu : U^(m-3) ∈ tests U V (m-3) := by
    simpa using test_monomial U V (show (m-3)+0 ≤ m-3 by omega)
  apply (w.probe.vanishing D).zero
  apply tests_mono (show (m-3)+(1+1) ≤ m-1 by omega)
  exact test_product hu (test_product (plane_tests U V (w.paid_full D (by
    change i+q = 3*k at hiq;omega))) (plane_tests U V (w.paid_full D (by
    change i+q = 3*k at hiq;omega))))

end Here
end StanleyM3.Pairing
end

-- === StanleyM3.Pairing.CleanTop ===
section
/-! After translation the top mark degree is the product of the
linear forms -1+zθ+wJ. Extracting the w-coefficients leaves the
unmarked variable z as an arbitrary rational scalar. -/
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {e t : ℕ} {f g : RTree → R} {ε : ℚ}

def offset (k : ℕ) (z : ℚ) (x : RTree) := -1 + scalar z * label k x

def mixedCoeff (l h : Multiset RTree) (f g : RTree → R) (q : ℕ) :=
  (linProd f g l - linProd f g h).coeff q

namespace Probe
variable (p : Probe a m s k L e l h u ε f g)
include p

theorem clean_top (z w : ℚ) :
    T (m*k) m l h (raw a k L e 0 ε z w) =
    T (m*k) m l h (fun y => offset k z y + scalar w*f y) := by
  rw [p.raw_eq p.zero_prior]
  let H := fun y => scalar w*f y + scalar z*label k y
  have hh : Supports a L e (l+h) H :=
    (p.support.scale (low_const _ w)).plus ((p.toStage.theta (.inl p.later)).scale
      (low_const _ z))
  obtain ⟨x,hx⟩ := p.exists_left
  have hx' : x ∈ l+h := Multiset.mem_add.mpr (.inl hx)
  have hb : layer (-initial x.P k) 0 = layer (-1:R) 0 := by
    have hh := initial_const x p.positive
    simp only [layer] at hh ⊢
    rw [map_neg,coeff_neg,hh,map_neg,map_one,coeff_neg,coeff_one,ite_eq_left rfl]
  calc
    _ = T (m*k) m l h (fun y => H y + -initial x.P k) := by
      apply T_congr
      intro y hy
      rw [tested,baseSlope,initial_common p.toGamma hy hx']
      unfold H
      ring
    _ = T (m*k) m l h (fun y => H y + -1) := p.eval_top hh hb
    _ = _ := by apply T_congr; intro y _; unfold H offset; ring

theorem clean_profile (z : ℚ) (hq : q ≤ m) :
    (profile a m k L e 0 l h ε m q).eval (scalar z) =
      (m.factorial:R) * layer (mixedCoeff l h (offset k z) f q) (m*k) := by
  let P := linProd (offset k z) f l - linProd (offset k z) f h
  have he : profilePoly a m k L e 0 l h ε z m = C (m.factorial:R) * focus (m*k) P := by
    apply scalar_ext
    intro w
    rw [p.profilePoly_eval p.zero_prior,p.clean_top,T,panel_top p.toPair,eval_mul,
      eval_C,focus_eval _ _ (pure_scalar _)]
    unfold P
    rw [eval_sub,lin_eval,lin_eval]
  have hh := congrArg (fun Q : R[X] => Q.coeff q) he
  rw [profilePoly,tape_coeff _ hq,coeff_C_mul,focus_coeff] at hh
  exact hh

theorem leading_mixed (hq : q ≤ m) :
    layer (mixedCoeff l h (label k) f q) (m*k) = deltaAt k l h g q := by
  have he (t : Multiset RTree) (ht : t.card = m) (hs : ∀ z ∈ t, z ∈ l+h) :
      layer ((linProd (label k) f t).coeff q) (m*k) = (linProd (label k) g t).coeff q := by
    have hh := (lin_leading (l := t) (g := label k) (g' := label k) (f := f) (f' := g)
      (i := k) (j := k) (fun z _ => weight_pure (layer_pure z.P k))
      (fun z hz => p.lead z (hs z hz)) q).value
    rwa [ht,← Nat.add_mul,Nat.sub_add_cancel hq] at hh
  rw [mixedCoeff,deltaAt,coeff_sub,coeff_sub,StanleyM3.Path.layer_sub,
    he l p.lenL (fun _ hz => Multiset.mem_add.mpr (.inl hz)),
    he h p.lenR (fun _ hz => Multiset.mem_add.mpr (.inr hz))]

end Probe

theorem Here.two_profile (w : Here a m s k j b t l h u) (z : ℚ) :
    layer (mixedCoeff l h (offset k z) (scaled (k-t) (newMark j t)) 2) (m*k) =
    (1+scalar z)^(m-2)*deltaAt k l h (scaled (k-t) (upperLayer j t)) 2 := by
  have hm := w.three
  have hp := w.probe.profile_identity w.zero_prior (q := 2) (by omega)
  rw [w.second_lower_zero w.few,mul_zero,add_zero] at hp
  have he := congrArg (eval (scalar z)) hp
  rw [w.probe.clean_profile z (by omega),eval_mul,eval_C,eval_pow,eval_add,eval_one,eval_X,
    mul_left_comm] at he
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m) :
      (m.factorial:R) ≠ 0)
  exact he

end StanleyM3.Pairing
end

-- === StanleyM3.Pairing.SmallExpansion ===
section
/-! Explicit second coefficients at lengths three and four. Only the
middleTerm coefficient at length four involves a mixed power sum. -/
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {f g : RTree → R}

theorem peel (hc : l.card = n+1) : ∃ x t, l = x ::ₘ t ∧ t.card = n := by
  obtain ⟨x,hx⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < l.card by omega)
  obtain ⟨t,rfl⟩ := Multiset.exists_cons_of_mem hx
  rw [Multiset.card_cons] at hc
  exact ⟨x,t,rfl,by omega⟩

theorem lin_empty (g f : RTree → R) (n : ℕ) : (linProd g f 0).coeff (n+1) = 0 := by
  simp only [linProd,Multiset.map_zero,Multiset.prod_zero,coeff_one];simp

theorem sel_empty (f : RTree → R) (n : ℕ) : sel f 0 (n+1) = 0 := by
  simp only [sel,Multiset.map_zero,Multiset.prod_zero,coeff_one];simp

theorem coeff_three (f : RTree → R) (hc : l.card = 3) :
    (linProd (offset k 0) f l).coeff 2 = -sel f l 2 := by
  obtain ⟨x,t₁,rfl,ht₁⟩ := peel hc
  obtain ⟨y,t₂,rfl,ht₂⟩ := peel ht₁
  obtain ⟨z,t,rfl,ht⟩ := peel ht₂
  rw [Multiset.card_eq_zero.mp ht]
  simp only [lin_coeff,lin_empty,lin_zero,product,sel_cons,sel_zero,sel_empty,offset,scalar,
    map_zero,Multiset.map_cons,Multiset.map_zero,Multiset.prod_cons,Multiset.prod_zero]
  ring

def middleTerm (g f : RTree → R) (l : Multiset RTree) :=
  (l.map g).sum * sel f l 2 - (l.map f).sum * (l.map fun z => g z*f z).sum +
  (l.map fun z => g z*f z^2).sum

set_option maxHeartbeats 800000 in
theorem coeff_four (f : RTree → R) (hc : l.card = 4) :
    (linProd (offset k 1) f l).coeff 2 - (linProd (offset k 0) f l).coeff 2 =
      (linProd (label k) f l).coeff 2 - middleTerm (label k) f l := by
  obtain ⟨x,t₁,rfl,ht₁⟩ := peel hc
  obtain ⟨y,t₂,rfl,ht₂⟩ := peel ht₁
  obtain ⟨z,t₃,rfl,ht₃⟩ := peel ht₂
  obtain ⟨w,t,rfl,ht⟩ := peel ht₃
  rw [Multiset.card_eq_zero.mp ht]
  simp only [lin_coeff,lin_empty,lin_zero,product,sel_cons,sel_zero,sel_empty,offset,scalar,
    middleTerm,map_zero,map_one,Multiset.map_cons,Multiset.map_zero,Multiset.prod_cons,
    Multiset.prod_zero,Multiset.sum_cons,Multiset.sum_zero]
  ring

end StanleyM3.Pairing
end

-- === StanleyM3.Pairing.MiddleZero ===
section
/-! A factor with zero constant term upgrades strict agreement by
one weight. At length four this eliminates the middle coefficient. -/
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {e t : ℕ} {f g : RTree → R} {ε : ℚ}

theorem product_step (hf : Agree n F G) (ha : Agree n A B)
    (h₀ : Agree 1 A 0) (h₁ : Agree 1 G 0) :
    layer (F*A) n = layer (G*B) n := by
  have hh := ((agree_sub.mpr hf).vanish_mul h₀).vanish_add
    ((agree_sub.mpr ha).vanish_mul h₁)
  rw [show (F-G)*A + (A-B)*G = F*A-G*B by ring,agree_sub] at hh
  exact hh n (Nat.lt_succ_self _)

theorem sum_low (hz : ∀ z ∈ l, Agree n (f z) 0) : Agree n (l.map f).sum 0 := by
  induction l using Multiset.induction_on with
  | empty => simp [Agree.refl]
  | cons x l ih =>
    rw [Multiset.map_cons,Multiset.sum_cons]
    exact (hz _ (Multiset.mem_cons_self _ _)).vanish_add
      (ih fun z hm => hz z (Multiset.mem_cons_of_mem hm))

theorem two_layer (F : R) (n : ℕ) : layer (2*F) n = 2*layer F n := by
  rw [two_mul,Connected.layer_add,two_mul]

namespace Probe
variable (p : Probe a m s k L e l h u ε f g)
include p

theorem zero_sum (ht : ∀ z ∈ v, z ∈ l+h) : Agree 1 (v.map f).sum 0 :=
  sum_low fun _ hz => (p.lead _ (ht _ hz)).low.mono p.positive

theorem linear_agree : Agree (m*k) (l.map f).sum (h.map f).sum := by
  simpa only [sel_one] using p.sel_agree p.support 1

theorem square_agree :
    layer ((l.map f).sum^2) (m*k) = layer ((h.map f).sum^2) (m*k) := by
  rw [sq,sq]
  exact product_step p.linear_agree p.linear_agree
    (p.zero_sum (fun _ hx => Multiset.mem_add.mpr (.inl hx)))
    (p.zero_sum (fun _ hx => Multiset.mem_add.mpr (.inr hx)))

theorem sel_two_agree (hz : layer (bracket l h (fun z => f z^2)) (m*k) = 0) :
    layer (sel f l 2) (m*k) = layer (sel f h 2) (m*k) := by
  rw [bracket,StanleyM3.Path.layer_sub,sub_eq_zero] at hz
  apply mul_left_cancel₀ (two_ne_zero : (2:R) ≠ 0)
  rw [← two_layer,← two_layer,sel_two,sel_two,StanleyM3.Path.layer_sub,
    StanleyM3.Path.layer_sub,p.square_agree,hz]

theorem middle_agree (hz : layer (bracket l h (fun z => label k z*f z^2)) (m*k) = 0) :
    layer (middleTerm (label k) f l) (m*k) = layer (middleTerm (label k) f h) (m*k) := by
  have ht : (l.map (label k)).sum = (h.map (label k)).sum := by
    rw [← sel_one,← sel_one,p.toGamma.sel (by have := p.three;omega)]
  have hs : Agree 1 (h.map (label k)).sum 0 :=
    sum_low (fun _ _ => (weight_pure (layer_pure _ _)).low.mono p.positive)
  have hc : Agree (m*k) (l.map fun z => label k z*f z).sum
      (h.map fun z => label k z*f z).sum := by
    simpa only [pow_one] using p.moments (p.toStage.theta (.inl p.later)) p.support 1 1
  have hu : Agree 1 (l.map fun z => label k z*f z).sum 0 :=
    sum_low (fun _ _ => ((weight_pure (layer_pure _ _)).low.mono p.positive).vanish_left _)
  have he := product_step p.linear_agree hc hu
    (p.zero_sum (fun _ hx => Multiset.mem_add.mpr (.inr hx)))
  have hd := ((agree_sub.mpr (p.sel_agree p.support 2)).vanish_mul hs)
  rw [sub_mul,agree_sub] at hd
  rw [bracket,StanleyM3.Path.layer_sub,sub_eq_zero] at hz
  rw [middleTerm,middleTerm,Connected.layer_add,Connected.layer_add,
    StanleyM3.Path.layer_sub,StanleyM3.Path.layer_sub,hz,he,ht,mul_comm _ (sel _ _ _),
    mul_comm _ (sel _ _ _),hd _ (Nat.lt_succ_self _)]

end Probe
end StanleyM3.Pairing
end

-- === StanleyM3.Pairing.Present ===
section
/-! The present-position case of the pairing theorem. -/
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {t : ℕ} {f g : RTree → R}

namespace Here
variable (w : Here a m s k j b t l h u)
include w

theorem three_zero (hm : m = 3) :
    deltaAt k l h (scaled (k-t) (upperLayer j t)) 2 = 0 := by
  subst m
  have hd := w.two_profile 0
  have hs := w.probe.sel_two_agree (by simpa using w.second_mixed)
  rw [mixedCoeff,coeff_sub,coeff_three _ w.lenL,coeff_three _ w.lenR,
    scalar,map_zero,add_zero,one_pow,one_mul] at hd
  simp only [layer,map_sub,coeff_sub,map_neg,coeff_neg] at hd
  rw [layer,layer] at hs
  rw [hs,sub_self] at hd
  exact hd.symm

theorem four_zero (hm : m = 4) :
    deltaAt k l h (scaled (k-t) (upperLayer j t)) 2 = 0 := by
  subst m
  let f := scaled (k-t) (newMark j t)
  let g := scaled (k-t) (upperLayer j t)
  have hs := w.probe.middle_agree (by simpa using w.second_mixed)
  have he : mixedCoeff l h (offset k 1) f 2 - mixedCoeff l h (offset k 0) f 2 =
      mixedCoeff l h (label k) f 2 - (middleTerm (label k) f l - middleTerm (label k) f h) := by
    simp only [mixedCoeff,coeff_sub]
    rw [sub_sub_sub_comm,coeff_four _ w.lenL,coeff_four _ w.lenR,sub_sub_sub_comm]
  have hh := congrArg (fun x => layer x (4*k)) he
  simp only [StanleyM3.Path.layer_sub] at hh
  unfold f at hh
  rw [w.two_profile,w.two_profile,w.probe.leading_mixed (by decide),hs,sub_self,sub_zero,
    scalar,scalar,map_zero,map_one,add_zero,one_pow,one_mul] at hh
  apply mul_left_cancel₀ (two_ne_zero : (2:R) ≠ 0)
  change (1+1:R)^2 * deltaAt k l h g 2 - deltaAt k l h g 2 = deltaAt k l h g 2 at hh
  change 2 * deltaAt k l h g 2 = _
  linear_combination hh

theorem impossible : False := by
  have h₃ := w.three
  have h₄ := w.few
  apply w.varies
  apply w.probe.rigid w.toUnmatched (w.delta_zero (by decide) (by omega))
  rcases show m = 3 ∨ m = 4 by omega with e|e
  · exact w.three_zero e
  exact w.four_zero e

end Here

/-- If the first failed position has a common present upper type,
the two multisets of labels agree. -/
theorem pairpresent (g : Gamma a m s k l h u) (ht : Table (l+h) a)
    (hx : x ∈ l+h) (hp : Present x k) : l.map (label k) = h.map (label k) := by
  by_contra he
  obtain ⟨j,b,t,w⟩ := (Unmatched.mk g he).defect ht
  exact Here.impossible ⟨w,fun y hy => (code_eq_iff.mp (g.common x hx y hy)).1.mp hp⟩

end StanleyM3.Pairing
end

-- === StanleyM3.Pairing.OrthWeights ===
section
/-! The ordinary x-row and the x²-row on three branches. -/
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {f g : RTree → R}

theorem lin_constant (g : RTree → R) (hj : j ≤ l.card) (A : R) :
    (linProd g (fun _ => A) l).coeff j = A^j * sel g l (l.card-j) := by
  simpa only [mul_one,lin_sel g l hj] using lin_scale g (fun _ => 1) l A j

theorem panel_constant (p : Pair a 3 s l h u u) (A : R) :
    panel l h (fun _ => A) 2 = A^2 * bracket l h Q := by
  rw [panel,coeff_sub,pencil,pencil,lin_constant _ (by rw [p.lenL]; decide),
    lin_constant _ (by rw [p.lenR];decide),p.lenL,p.lenR,← mul_sub]
  simp only [show 3-2=1 by decide,sel_one,bracket]

theorem product_const (l : Multiset RTree) (A : R) :
    product (fun _ => A) l = A^l.card := by
  rw [product,Multiset.map_const',Multiset.prod_replicate]

theorem initial_shift (g : Gamma a m s k l h u) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    WeightAt (y.Q-initial x.P k) k (label k y) := by
  rw [initial_common g hx hy]
  exact shifted_prefix (by rw [g.maximal y hy]; have := g.short;omega)

namespace Gamma
variable (w : Gamma a 3 s k l h u)
include w

theorem orth_first : WeightAt (bracket l h Q) (3*k) (labelDelta k l h) := by
  obtain ⟨x,hx⟩ := w.exists_left
  have hx' : x ∈ l+h := Multiset.mem_add.mpr (.inl hx)
  let A := -initial x.P k
  have hu : Supports a k 0 (l+h) (fun _ => 1) := w.basic.constant (low_degree (by simp))
  have hz := w.basic.low hu 2
  rw [panel_constant w.toPair,one_pow,one_mul] at hz
  refine ⟨hz,?_⟩
  have h₀ : layer (A^2) 0 = 1 := by
    rw [show A^2=(initial x.P k)^2 from neg_sq _,layer_pow_zero_index,initial_const _ w.positive,
      one_pow]
  have hp (v : Multiset RTree) (hs : ∀ z ∈ v, z ∈ l+h) (hv : v.card = 3) :
      layer (product (shifted (fun _ => A)) v) (3*k) = product (label k) v := by
    rw [← hv]
    apply (weight_product _).value
    intro z hz
    simpa only [shifted,A,sub_eq_add_neg] using initial_shift w hx' (hs z hz)
  have he := w.basic.at_one (w.basic.constant
    ((initial_low x.P (show k ≤ k+1 by omega)).neg) : Supports a k 0 (l+h) (fun _ => A))
  rw [StanleyM3.Path.layer_sub,hp l (fun _ hm => Multiset.mem_add.mpr (.inl hm)) w.lenL,
    hp h (fun _ hm => Multiset.mem_add.mpr (.inr hm)) w.lenR,T,T,
    panel_top w.toPair,product_const,product_const,w.lenL,w.lenR,sub_self,
    (WeightAt.zero (3*k)).value,add_zero,show 3-1=2 by decide,panel_constant w.toPair,
    layer_right hz,h₀,one_mul] at he
  exact he.symm

theorem orth_second : layer (M3.sel Q l 2) (3*k) = layer (M3.sel Q h 2) (3*k) := by
  have hu : Supports a k 0 (l+h) (fun _ => 1) := w.basic.constant (low_degree (by simp))
  have hv := w.basic.lower_zero hu (j := 1) (by decide)
  rw [T,panel,coeff_sub,pencil,pencil,lin_first_const _ (by rw [w.lenL]; decide),
    lin_first_const _ (by rw [w.lenR]; decide),w.lenL,w.lenR,one_mul,one_mul,
    StanleyM3.Path.layer_sub,sub_eq_zero] at hv
  exact hv

omit w in
theorem sum_Q_zero (t : Multiset RTree) (ht : t.card = 3) :
    layer (t.map Q).sum 0 = 3 := by
  rw [sum_layer]
  simp only [fun x => (bounds x).2,Multiset.map_const',Multiset.sum_replicate,ht,
    nsmul_eq_mul,Nat.cast_ofNat,mul_one]

theorem orth_square : layer (bracket l h (fun z => z.Q^2)) (3*k) = 6*labelDelta k l h := by
  have he : (l.map Q).sum^2 - (h.map Q).sum^2 =
      bracket l h Q * ((l.map Q).sum + (h.map Q).sum) := by unfold bracket; ring
  have hv := congrArg (fun x => layer x (3*k)) he
  rw [StanleyM3.Path.layer_sub,layer_left w.orth_first.low,w.orth_first.value,
    Connected.layer_add,sum_Q_zero l w.lenL,sum_Q_zero h w.lenR] at hv
  have hs (v : Multiset RTree) :
      (v.map fun z => z.Q^2).sum = (v.map Q).sum^2 - 2*M3.sel Q v 2 := by
    rw [sel_two,sub_sub_cancel]
  rw [bracket,hs,hs,StanleyM3.Path.layer_sub,StanleyM3.Path.layer_sub,
    StanleyM3.Path.layer_sub,two_layer,two_layer,w.orth_second,sub_sub_sub_cancel_right,hv]
  ring

end Gamma
end StanleyM3.Pairing
end

-- === StanleyM3.Pairing.InverseOrth ===
section
/-! The logarithmic comparisons for the inverse column. A polynomial
geometric sum represents the inverse through weight a+k-1. -/
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {f g : RTree → R}

theorem inv_identity (n : ℕ) (x : RTree) : Agree n (invPoly n x*x.Q) 1 := by
  apply (precision n).eq.mp
  rw [map_mul,map_one,(precision n).inverse,revQ,
    Ring.inverse_mul_cancel _ ((precision n).attach x)]

theorem inv_const (hn : 0 < n) (x : RTree) : layer (invPoly n x) 0 = 1 := by
  have h := inv_identity n x 0 hn
  rw [layer_mul_zero_index,(bounds x).2,mul_one] at h
  rw [h];simp [layer]

theorem inv_agree (ha : Agree k x.Q y.Q) (hn : k ≤ n) : Agree k (invPoly n x) (invPoly n y) := by
  apply (precision k).eq.mp
  rw [(precision k).long_inverse hn,(precision k).long_inverse hn,revQ,revQ,
    (precision k).eq.mpr ha]

theorem bracket_congr (he : ∀ x ∈ l+h, f x = g x) : bracket l h f = bracket l h g := by
  rw [bracket,bracket,
    Multiset.map_congr (f := f) (g := g) (s := l) rfl
      (fun z hz => he z (Multiset.mem_add.mpr (.inl hz))),
    Multiset.map_congr (f := f) (g := g) (s := h) rfl
      (fun z hz => he z (Multiset.mem_add.mpr (.inr hz)))]

theorem bracket_scale (l h : Multiset RTree) (f : RTree → R) (A : R) :
    bracket l h (fun x => A*f x) = A*bracket l h f := by
  rw [bracket,bracket,scalar_sum,scalar_sum,mul_sub]

theorem bracket_add (l h : Multiset RTree) (f g : RTree → R) :
    bracket l h (fun x => f x + g x) = bracket l h f + bracket l h g := by
  simp only [bracket,Multiset.sum_map_add]
  ring

theorem bracket_sub (l h : Multiset RTree) (f g : RTree → R) :
    bracket l h (fun x => f x - g x) = bracket l h f - bracket l h g := by
  simp only [bracket,Multiset.sum_map_sub]
  ring

namespace Unmatched
variable (w : Unmatched a 3 s k l h u)
include w

theorem log_mark (hr : earlierIndex k s ≤ r) (ha : 2*r < a) :
    Agree (a+k) (bracket l h (fun x => slope (a-r) x * invPoly (a+k) x)) 0 := by
  have hs := w.smaller_lt
  have hk := w.short
  unfold earlierIndex at hr
  have hc : Clear (a-r) u u := by
    intro z hz
    have hzu : z ∈ u := (Multiset.mem_add.mp hz).elim id id
    have ht := order_le_total hzu
    rw [w.totL] at ht
    omega
  rw [bracket,agree_sub]
  apply (precision (a+k)).pull
  refine ((precision (a+k)).m1 w.toPair hc (by omega)).congr ?_
  intro x _
  rw [map_mul,(precision (a+k)).inverse]

theorem inverse_sum : Agree (a+k) (bracket l h (invPoly (a+k))) 0 := by
  let r := earlierIndex k s
  have hr : r < k := by unfold r earlierIndex; have := w.smaller_lt; omega
  have hr' : 2*r < a := by have := w.short;omega
  obtain ⟨x,hx⟩ := w.exists_left
  have hx' : x ∈ l+h := Multiset.mem_add.mpr (.inl hx)
  have hu : layer (slope (a-r) x) 0 = 1 := by
    rw [slope_at_zero (w.maximal x hx') hr',bit,ite_eq_left (w.earlier_present hx'),scalar,map_one]
  have he := w.log_mark le_rfl hr'
  rw [bracket_congr (g := fun z => slope (a-r) x * invPoly (a+k) z)
    (l := l) (h := h) (f := fun z => slope (a-r) z * invPoly (a+k) z)
    (fun z hz => congrArg (· * invPoly (a+k) z)
      (w.failure.before.marks r (by omega) z hz x hx')),bracket_scale,mul_comm] at he
  apply Agree.cancel (H := slope (a-r) x)
  · rwa [zero_mul]
  exact ⟨fun _ hi => by omega,by rw [hu];exact one_ne_zero⟩

theorem inverse_theta :
    Agree (a+k) (bracket l h (fun z => label k z * invPoly (a+k) z)) 0 := by
  obtain ⟨B,hB⟩ := w.common_slope
  have he := w.log_mark (show earlierIndex k s ≤ k by unfold earlierIndex;omega) w.short
  have hh := he.sub (w.inverse_sum.vanish_right B)
  rw [sub_zero,← bracket_scale,← bracket_sub] at hh
  rw [← bracket_congr (l := l) (h := h)
    (f := fun z => slope (a-k) z * invPoly (a+k) z - B * invPoly (a+k) z)
    (g := fun z => label k z * invPoly (a+k) z) (fun z hz => by rw [hB _ hz];ring)]
  exact hh

end Unmatched
end StanleyM3.Pairing
end

-- === StanleyM3.Pairing.ThetaWeight ===
section
/-! Expand inversion around the common pref. Multiplying by a
label raises the quadratic remainder to precisely weight 3k. -/
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {f g : RTree → R}

theorem bracket_agree (he : ∀ x ∈ l+h, Agree n (f x) (g x)) :
    Agree n (bracket l h f) (bracket l h g) :=
  (Agree.summed (fun _ hx => he _ (Multiset.mem_add.mpr (.inl hx)))).sub
    (Agree.summed (fun _ hx => he _ (Multiset.mem_add.mpr (.inr hx))))

theorem bracket_weight (he : ∀ x ∈ l+h, WeightAt (f x) n (g x)) :
    WeightAt (bracket l h f) n (bracket l h g) := by
  have ht (t : Multiset RTree) (hs : ∀ z ∈ t, z ∈ l+h) :
      WeightAt (t.map f).sum n (t.map g).sum := by
    refine ⟨sum_low (fun _ hz => (he _ (hs _ hz)).low),?_⟩
    rw [sum_layer]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun _ hz => (he _ (hs _ hz)).value)
  exact (ht l (fun _ hz => Multiset.mem_add.mpr (.inl hz))).sub
    (ht h (fun _ hz => Multiset.mem_add.mpr (.inr hz)))

theorem exact_weight (he : Agree i F G) (hy : WeightAt G n B) (hi : n < i) :
    WeightAt F n B := ⟨(he.mono hi.le).trans hy.low,(he n hi).trans hy.value⟩

theorem inverse_expand (x : RTree) (A B : R) (n : ℕ) :
    Agree n (B*x.Q)
      (B*((x.Q-A)^2*invPoly n x) - A^2*(B*invPoly n x) + (2*A)*B) := by
  rw [agree_iff,show B*x.Q-(B*((x.Q-A)^2*invPoly n x)-A^2*(B*invPoly n x)+(2*A)*B) =
    (invPoly n x*x.Q-1)*(B*(2*A-x.Q)) by ring,map_mul]
  exact dvd_mul_of_dvd_left (agree_iff.mp (inv_identity n x)) _

namespace Unmatched
variable (w : Unmatched a 3 s k l h u)
include w

theorem theta_sum : bracket l h (label k) = 0 := by
  rw [bracket,sub_eq_zero,← sel_one,← sel_one,w.toGamma.sel (by decide)]

theorem orth_theta :
    WeightAt (bracket l h (fun x => label k x * x.Q)) (3*k) (3*labelDelta k l h) := by
  obtain ⟨x,hx⟩ := w.exists_left
  have hx' : x ∈ l+h := Multiset.mem_add.mpr (.inl hx)
  have ha := w.narrow
  let A := initial x.P k
  let Y := invPoly (a+k)
  let f := fun z => label k z*((z.Q-A)^2*Y z)
  have hu : WeightAt (bracket l h f) (3*k) (bracket l h (fun z => label k z^3)) := by
    apply bracket_weight
    intro z hz
    have he := (weight_pure (layer_pure z.P k)).mul
      ((weight_power (initial_shift w.toGamma hx' hz) 2).mul (WeightAt.start (Y z)))
    rw [show layer (Y z) 0 = 1 from inv_const (by omega) _,mul_one,
      show k+(2*k+0) = 3*k by omega,← show label k z = layer z.P k from rfl,
      ← pow_succ'] at he
    exact he
  rw [w.last_power] at hu
  norm_num at hu
  refine exact_weight (i := a+k) ?_ hu (by omega)
  have hh := bracket_agree (l := l) (h := h)
    (f := fun z => label k z * z.Q)
    (g := fun z => f z - A^2*(label k z * Y z) + (2*A)*label k z)
    (fun z _ => inverse_expand z A (label k z) (a+k))
  rw [bracket_add,bracket_sub,bracket_scale,bracket_scale,w.theta_sum,mul_zero,add_zero] at hh
  apply hh.trans
  simpa only [sub_zero] using (Agree.refl (a+k) (bracket l h f)).sub (w.inverse_theta.vanish_right (A^2))

end Unmatched
end StanleyM3.Pairing
end

-- === StanleyM3.Pairing.OrthSum ===
section
/-! Isolate the two endpoint products in the quadratic comparison. -/
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset
variable {f g : RTree → R}

theorem bracket_const (p : Pair a m s l h u v) (A : R) :
    bracket l h (fun _ => A) = 0 := by
  simp [bracket,p.lenL,p.lenR]

theorem shifted_square (w : Gamma a 3 s k l h u) (ha : layer A 0 = 1) :
    layer (bracket l h (fun z => (z.Q-A)*(z.Q-A))) (3*k) = 4*labelDelta k l h := by
  rw [bracket_congr (g := fun z => z.Q^2 - (2*A)*z.Q + A^2) (fun _ _ => by ring),
    bracket_add,bracket_const w.toPair,add_zero,bracket_sub,bracket_scale,
    StanleyM3.Path.layer_sub,w.orth_square,layer_right w.orth_first.low,w.orth_first.value,
    two_layer,ha]
  ring

namespace Deck
variable (D : Deck m l h)

theorem level_Q (p : Pair a m s l h u v) (hi : i < a) :
    D.level Q i = D.col (label i) :=
  D.col_congr fun z hz => truncate_Q z _ (by rw [p.maximal z hz]; exact hi)

theorem contrast_zero (he : Agree n (bracket l h f) 0) (hi : i < n) :
    contrast Fr m (D.level f i) = 0 := by
  rw [D.contrast_level,layers_agree he hi,map_zero]

theorem label_zero (he : Agree n (bracket l h (fun z => label k z*f z)) 0)
    (hi : k+i < n) : form Fr m (D.col (label k)) (D.level f i) = 0 := by
  rw [form_apply,← D.level_pure (f := label k) (fun _ _ => layer_pure _ _)]
  exact D.contrast_zero he hi

theorem after_shift (x : RTree) (hi : k ≤ i) :
    D.level (fun z => z.Q - initial x.P k) i = D.level Q i := by
  apply D.col_congr
  intro z _
  rw [StanleyM3.Path.layer_sub,initial_layer,ite_eq_right (not_lt.mpr hi),sub_zero]

end Deck

namespace Unmatched
variable (w : Unmatched a 3 s k l h u) (D : Deck 3 l h)
include w

theorem label_sum_zero (hi : i < 3*k) : contrast Fr 3 (D.col (label i)) = 0 := by
  rw [← D.level_Q w.toPair (hi.trans w.narrow)]
  exact D.contrast_zero w.orth_first.low hi

theorem label_sum_top : contrast Fr 3 (D.col (label (3*k))) = emb (labelDelta k l h) := by
  rw [← D.level_Q w.toPair w.narrow,D.contrast_level,w.orth_first.value]

theorem label_form_zero (hi : i < 2*k) :
    form Fr 3 (D.col (label k)) (D.col (label i)) = 0 := by
  rw [← D.level_Q w.toPair (show i < a by have := w.short;omega)]
  exact D.label_zero w.orth_theta.low (by omega)

theorem label_form_top : form Fr 3 (D.col (label k)) (D.col (label (2*k))) =
    3*emb (labelDelta k l h) := by
  rw [← D.level_Q w.toPair w.short,form_apply,
    ← D.level_pure (f := label k) (fun _ _ => layer_pure _ _),show k+2*k=3*k by omega,
    D.contrast_level,w.orth_theta.value,map_mul,map_ofNat]

theorem orthsum :
    ∑ t ∈ Ico 1 k, form Fr 3 (D.col (label (k+t))) (D.col (label (k+(k-t)))) =
      -2*emb (labelDelta k l h) := by
  obtain ⟨x,hx⟩ := w.exists_left
  have hx' : x ∈ l+h := Multiset.mem_add.mpr (.inl hx)
  let f := fun z : RTree => z.Q - initial x.P k
  have hf (z) (hz : z ∈ l+h) : Agree k (f z) 0 :=
    (initial_shift w.toGamma hx' hz).low
  have he := congrArg (contrast Fr 3) (D.endpoints hf hf w.positive)
  rw [show k+k+k=3*k by omega,D.contrast_level,
    shifted_square w.toGamma (initial_const _ w.positive),map_mul,map_ofNat,map_add,
    map_add,map_sum,mul_comm (D.level f (k+k)),show k+k=2*k by omega] at he
  have h₀ (i) (hi : k ≤ i) (hu : i < a) : D.level f i = D.col (label i) :=
    (D.after_shift x hi).trans (D.level_Q w.toPair hu)
  rw [h₀ k le_rfl (by have := w.short;omega),h₀ _ (by omega) w.short,
    ← form_apply,w.label_form_top D] at he
  have hs :
      ∑ t ∈ Ico 1 k, contrast Fr 3 (D.level f (k+t)*D.level f (k+(k-t))) =
      ∑ t ∈ Ico 1 k, form Fr 3 (D.col (label (k+t))) (D.col (label (k+(k-t)))) := by
    apply sum_congr rfl
    intro t ht
    have := (mem_Ico.mp ht).2
    have := w.short
    rw [h₀ _ (by omega) (by omega),h₀ _ (by omega) (by omega)]
    rfl
  rw [hs] at he
  linear_combination -he

end Unmatched
end StanleyM3.Pairing
end

-- === StanleyM3.Pairing.OrthPlane ===
section
/-! Three-dimensional self-orthogonality and inversion of the common
pref. In the inverse product below weight 2k, at least one factor
in each convolution term is constant across the six entries. -/
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset
variable {U V W : Vec Fr 3} {f g : RTree → R}

theorem orth_line (hu : contrast Fr 3 V = 0) (ht : form Fr 3 U V = 0)
    (hw : W ∈ affineLine U) : form Fr 3 W V = 0 := by
  obtain ⟨c,d,rfl⟩ := line_mem.mp hw
  rw [map_add,LinearMap.add_apply,map_smul,map_smul,LinearMap.smul_apply,LinearMap.smul_apply,
    ht,form_apply,one_mul,hu,smul_zero,smul_zero,zero_add]

theorem orth_plane (ha : Apart U) (hv : Vanish U V 2) (hn : V ∉ affineLine U)
    (h₀ : contrast Fr 3 W = 0) (h₁ : form Fr 3 U W = 0)
    (h₂ : form Fr 3 V W = 0) : W ∈ affinePlane U V := by
  rw [self_orthogonal_three rfl ha hv hn,LinearMap.BilinForm.mem_orthogonal_iff]
  intro X hX
  obtain ⟨c,d,e,rfl⟩ := plane_mem.mp hX
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,h₁,h₂,form_apply,
    one_mul,h₀,smul_zero,zero_add]

namespace Unmatched
variable (w : Unmatched a 3 s k l h u) (D : Deck 3 l h)
include w

theorem plane_ready (hc : contrast Fr 3 V = 0) (ht : form Fr 3 (D.col (label k)) V = 0)
    (hs : form Fr 3 V V = 0) : Vanish (D.col (label k)) V 2 := by
  have hk := w.positive
  have h₁ := w.label_sum_zero D (i := k) (by omega)
  have h₂ := w.label_form_zero D (i := k) (by omega)
  rw [form_apply] at ht hs h₂
  intro i j hij
  have hi : i ≤ 2 := by omega
  have hj : j ≤ 2 := by omega
  interval_cases i <;> interval_cases j <;>
    first | omega | simp only [pow_zero,pow_one,sq,mul_one,one_mul,contrast_one,hc,ht,hs,h₁,h₂]

theorem inverse_common (hi : i < k) :
    ∃ c : Fr, D.level (invPoly (a+k)) i = c • (1:Vec Fr 3) := by
  apply D.col_common
  intro x hx y hy
  exact inv_agree (Layers.qagree w.toPair (by have := w.short;omega)
    w.failure.pref hx hy) (by omega) i hi

theorem inverse_back {S : Submodule Fr (Vec Fr 3)} (hc : (1:Vec Fr 3) ∈ S)
    (hy : ∀ j < 2*k, D.level (invPoly (a+k)) j ∈ S) (hi : i < 2*k) :
    D.col (label i) ∈ S := by
  have hk := w.short
  rw [← D.level_Q w.toPair (show i < a by omega)]
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hh : D.level (fun z => invPoly (a+k) z * z.Q) i ∈ S := by
      rw [D.level_congr (f := fun z => invPoly (a+k) z*z.Q) (g := fun _ => 1)
        (fun z _ => inv_identity (a+k) z) (by omega)]
      rw [Deck.level,D.col_const]
      exact S.smul_mem _ hc
    have h₀ : D.level (invPoly (a+k)) 0 = 1 := by
      funext p
      rw [Deck.level,Deck.col_apply,inv_const (by omega),map_one]
      rfl
    rw [D.level_mul,← add_sum_erase _ _ (show (0,i) ∈ antidiagonal i by simp),
      h₀,one_mul] at hh
    apply (S.add_mem_iff_left _).mp hh
    apply Submodule.sum_mem
    rintro ⟨t,v⟩ hv
    simp only [mem_erase,mem_antidiagonal,ne_eq,Prod.mk.injEq] at hv
    by_cases ht : t < k
    · obtain ⟨c,hc⟩ := w.inverse_common D ht
      rw [hc,smul_mul_assoc,one_mul]
      exact S.smul_mem c (ih v (by omega) (by omega))
    have hvk : v < k := by omega
    rw [D.level_Q w.toPair (show v < a by omega)]
    obtain ⟨c,hc⟩ := D.col_common (f := label v) (w.failure.pref v hvk)
    rw [hc,mul_smul_comm,mul_one]
    exact S.smul_mem c (hy _ (by omega))

end Unmatched
end StanleyM3.Pairing
end

-- === StanleyM3.Pairing.Orth ===
section
/-! The orthogonal-column lemma. Its starting weight n can also be
chosen after discarding terms already orthogonal to the inverse. -/
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset
variable {f : RTree → R}

namespace Unmatched
variable (w : Unmatched a 3 s k l h u) (D : Deck 3 l h)
include w

theorem inverse_plane
    (h₀ : ∀ i, contrast Fr 3 (D.level f i) = 0)
    (ht : form Fr 3 (D.col (label k)) (D.level f n) = 0)
    (hs : form Fr 3 (D.level f n) (D.level f n) = 0)
    (hn : D.level f n ∉ affineLine (D.col (label k)))
    (hp : ∀ i, n ≤ i → i < n+k →
      D.level f i ∈ affinePlane (D.col (label k)) (D.level f n))
    (hlo : ∀ i < n, ∀ j, i+j < n+2*k →
      form Fr 3 (D.level f i) (D.level (invPoly (a+k)) j) = 0)
    (hY : ∀ i < n+2*k, contrast Fr 3 (D.level (fun z => f z * invPoly (a+k) z) i) = 0)
    (hi : i < 2*k) :
    D.level (invPoly (a+k)) i ∈ affinePlane (D.col (label k)) (D.level f n) := by
  have hv := w.plane_ready D (h₀ n) ht hs
  have ha := w.short
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    apply orth_plane (D.apart w) hv hn (D.contrast_zero w.inverse_sum (by omega))
      (D.label_zero w.inverse_theta (by omega))
    have he := hY (n+i) (by omega)
    rw [D.level_mul,map_sum,sum_eq_single_of_mem (n,i) (by simp)] at he
    · exact he
    rintro ⟨v,j⟩ hj hne
    simp only [mem_antidiagonal,ne_eq,Prod.mk.injEq] at hj hne
    change contrast Fr 3 (D.level f v * D.level (invPoly (a+k)) j) = 0
    by_cases hl : v < n
    · exact hlo v hl j (by omega)
    by_cases hh : v < n+k
    · exact hv.plane le_rfl (hp v (by omega) hh) (ih j (by omega) (by omega))
    obtain ⟨c,hc⟩ := w.inverse_common D (i := j) (by omega)
    rw [hc,mul_smul_comm,mul_one,map_smul,h₀,smul_zero]

theorem orth_after
    (h₀ : ∀ i, contrast Fr 3 (D.level f i) = 0)
    (ht : form Fr 3 (D.col (label k)) (D.level f n) = 0)
    (hs : form Fr 3 (D.level f n) (D.level f n) = 0)
    (hp : D.level f n ∉ affineLine (D.col (label k)) →
      ∀ i, n ≤ i → i < n+k → D.level f i ∈ affinePlane (D.col (label k)) (D.level f n))
    (hlo : ∀ i < n, ∀ j, i+j < n+2*k →
      form Fr 3 (D.level f i) (D.level (invPoly (a+k)) j) = 0)
    (hY : ∀ i < n+2*k, contrast Fr 3 (D.level (fun z => f z * invPoly (a+k) z) i) = 0) :
    D.level f n ∈ affineLine (D.col (label k)) := by
  by_contra hn
  have hv := w.plane_ready D (h₀ n) ht hs
  have hb := fun i (hi : i < 2*k) =>
    w.inverse_back D (base_plane _ _) (fun _ hj =>
      w.inverse_plane D h₀ ht hs hn (hp hn) hlo hY hj) hi
  have he := w.orthsum D
  rw [sum_eq_zero] at he
  · exact mul_ne_zero (neg_ne_zero.mpr (two_ne_zero : (2:Fr) ≠ 0)) (emb_ne w.nonzero) he.symm
  intro t ht
  obtain ⟨ht₁,ht₂⟩ := mem_Ico.mp ht
  exact hv.plane le_rfl (hb _ (by omega)) (hb _ (by omega))

end Unmatched

/-- For a column starting in weight n, the three orthogonality
conditions and k successive plane memberships force an affine lead. -/
theorem orth (w : Unmatched a 3 s k l h u) (D : Deck 3 l h)
    (hf : ∀ z ∈ l+h, Agree n (f z) 0)
    (h₀ : ∀ i, contrast Fr 3 (D.level f i) = 0)
    (ht : form Fr 3 (D.col (label k)) (D.level f n) = 0)
    (hs : form Fr 3 (D.level f n) (D.level f n) = 0)
    (hp : ∀ i, n ≤ i → i < n+k → D.level f i ∈ affinePlane (D.col (label k)) (D.level f n))
    (hY : Agree (n+2*k) (bracket l h (fun z => f z * invPoly (a+k) z)) 0) :
    D.level f n ∈ affineLine (D.col (label k)) := by
  apply w.orth_after D h₀ ht hs (fun _ => hp) _ (fun _ hi => D.contrast_zero hY hi)
  intro i hi j _
  rw [D.level_low hf hi,map_zero,LinearMap.zero_apply]

end StanleyM3.Pairing
end

-- === StanleyM3.Pairing.Missing ===
section
/-! A first varying upper position after a missing mark. The column
starts in weight n=min(k,t), with the common pref removed. -/
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {t : ℕ}

def headMark (j n : ℕ) (z : RTree) := layer (E z j) n

def paidMark (k j n : ℕ) := scaled (k-n) (residual j n)
def paidHead (k j n : ℕ) := scaled (k-n) (headMark j n)

theorem residual_level (x : RTree) (j n i : ℕ) :
    layer (residual j n x) i = if i < n then 0 else layer (E x j) i := by
  rw [residual,StanleyM3.Path.layer_sub,initial_layer]
  split <;> simp

theorem residual_lead (x : RTree) (j n : ℕ) :
    WeightAt (residual j n x) n (headMark j n x) := by
  refine ⟨agree_zero.mpr fun i hi => ?_,?_⟩
  · rw [residual_level,ite_eq_left hi]
  rw [residual_level,ite_eq_right (lt_irrefl _)]
  rfl

structure Missing (a s k j b t n : ℕ) (l h u : Multiset RTree) : Prop
    extends Defect a 3 s k j b t l h u where
  absent : ∀ x ∈ l+h, ¬ Present x k
  cut : n = min k t

namespace Missing
variable (w : Missing a s k j b t n l h u)
include w

theorem nk : n ≤ k := w.cut.trans_le (min_le_left ..)
theorem nt : n ≤ t := w.cut.trans_le (min_le_right ..)
theorem np : 0 < n := by rw [w.cut];exact lt_min w.positive w.tpos

theorem width3 : 2*j ≤ 3*k := w.cap

theorem room3 : n + earlierIndex k s < j := by
  have := w.earlier_le
  have := w.shortSegment
  have := w.nt
  omega

theorem cost_bound : j+(k-n) < 3*k := by
  have := w.width3
  have := w.np
  have := w.later
  omega

theorem stageJ : Stage a 3 s k j (k-n) l h u := w.paid_stage w.nk w.nt

theorem prefix_E (hx : x ∈ l+h) (hy : y ∈ l+h) :
    initial (E x j) n = initial (E y j) n := by
  apply Finset.sum_congr rfl
  intro i hi
  have he := w.stageJ.last y hy x hx
  rw [Nat.sub_sub_self w.nk,slope,slope,← E_eq (w.maximal x hx),← E_eq (w.maximal y hy)] at he
  exact he i (Finset.mem_range.mp hi)

theorem E_const (hx : x ∈ l+h) : layer (E x j) 0 = 1 := by
  rw [E_eq (w.maximal x hx)]
  change layer (slope (a-j) x) 0 = 1
  rw [slope_at_zero (w.maximal x hx) w.half,bit,ite_eq_left (w.present hx),scalar,map_one]

theorem probe : Probe a 3 s k j (k-n) l h u 0 (paidMark k j n) (paidHead k j n) := by
  refine ⟨w.stageJ,w.later,fun z hz => by rw [bit,ite_eq_right (w.absent z hz)],
    w.residual_support w.nk w.nt,?_,?_⟩
  · intro z _
    have he := (weight_pure (shift_pure (k-n))).mul (residual_lead z j n)
    rw [Nat.sub_add_cancel w.nk] at he
    exact he
  obtain ⟨x,hx⟩ := w.exists_left
  have hx' : x ∈ l+h := Multiset.mem_add.mpr (.inl hx)
  let A := shift (k-n) * initial (E x j) n - (if k-n = 0 then (1:R) else 0)
  have hl : Low j A := by
    apply Low.sub (w.stageJ.shift_low.mul (initial_low _ (by have := w.room3;omega)))
    split <;> exact low_degree (by simp)
  have h₀ : layer A 0 = 0 := by
    unfold A
    rw [StanleyM3.Path.layer_sub,layer_mul_zero_index,initial_layer,ite_eq_left w.np,
      w.E_const hx',mul_one]
    split
    · next he => rw [he,shift,pow_zero,sub_self]
    next he => rw [layer_pure_zero (shift_pure _) (Ne.symm he)];simp [layer]
  apply (Invisible.common w.stageJ hl h₀).congr
  intro y hy
  unfold A
  rw [effSlope,paidMark,scaled,residual,slope,← E_eq (w.maximal y hy),w.prefix_E hx' hy]
  ring

theorem varies (hs : n < k) : ¬ Common (l+h) (paidHead k j n) := by
  have hn : n = t := by have := w.cut;omega
  intro hc
  apply w.initialVaries
  intro x hx y hy
  have he := mul_left_cancel₀ (shift_ne (k-n)) (hc x hx y hy)
  rw [← hn,← sub_eq_zero,← w.E_diff hx hy hs]
  exact sub_eq_zero.mpr he

end Missing
end StanleyM3.Pairing
end

-- === StanleyM3.Pairing.MissingAffine ===
section
/-! All weights of the residual sum vanish. The mixed and squared
sums have sufficient precision for the orthogonal-column argument. -/
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {t : ℕ} {f g : RTree → R}

theorem Deck.level_above (D : Deck m l h)
    (hd : ∀ z ∈ l+h, (wt (f z)).natDegree ≤ d) (hi : d < i) : D.level f i = 0 := by
  funext r
  rw [Deck.level,Deck.col_apply,layer,coeff_eq_zero_of_natDegree_lt
    ((hd _ (D.mem r)).trans_lt hi),map_zero]
  rfl

namespace Missing
variable (w : Missing a s k j b t n l h u)
include w

theorem residual_degree (hx : x ∈ l+h) : (wt (residual j n x)).natDegree ≤ j := by
  rw [residual,map_sub]
  apply (natDegree_sub_le _ _).trans
  have hh := w.room3
  have ha := w.half
  apply max_le _ (initial_degree _ (by omega))
  rw [E_eq (w.maximal x hx)]
  exact (slope_bound (w.maximal x hx) _).trans (by omega)

theorem paid_degree (hx : x ∈ l+h) :
    (wt (paidMark k j n x)).natDegree ≤ j+(k-n) := by
  rw [paidMark,scaled,map_mul,Nat.add_comm]
  exact natDegree_mul_le.trans (Nat.add_le_add
    (by rw [shift_pure]; exact natDegree_C_mul_X_pow_le ..) (w.residual_degree hx))

theorem paid_sum : bracket l h (paidMark k j n) = 0 := by
  have he := w.stageJ.sel_agree w.probe.support 1
  rw [sel_one,sel_one] at he
  rw [bracket,sub_eq_zero]
  exact he.eq_of_bound
    ((bound_sum (fun _ hz => w.paid_degree (Multiset.mem_add.mpr (.inl hz)))).trans_lt w.cost_bound)
    ((bound_sum (fun _ hz => w.paid_degree (Multiset.mem_add.mpr (.inr hz)))).trans_lt w.cost_bound)

theorem paid_paired :
    Agree (3*k) (bracket l h (fun z => label k z * paidMark k j n z)) 0 := by
  rw [bracket,agree_sub]
  simpa only [pow_one] using w.stageJ.moments (w.stageJ.theta (.inl w.later))
    w.probe.support 1 1

theorem paid_square :
    Agree (3*k) (bracket l h (fun z => paidMark k j n z ^ 2)) 0 := by
  rw [bracket,agree_sub]
  exact w.stageJ.powers w.probe.support 2

theorem residual_inverse :
    Agree (a+k) (bracket l h (fun z => residual j n z * invPoly (a+k) z)) 0 := by
  obtain ⟨x,hx⟩ := w.exists_left
  have hx' : x ∈ l+h := Multiset.mem_add.mpr (.inl hx)
  let A := initial (E x j) n
  have he := (w.log_mark (r := j) (by have := w.room3;omega) w.half).sub
    (w.inverse_sum.vanish_right A)
  rw [sub_zero,← bracket_scale,← bracket_sub] at he
  rw [bracket_congr (g := fun z => slope (a-j) z * invPoly (a+k) z - A*invPoly (a+k) z)
    (fun z hz => by rw [residual,w.prefix_E hz hx',sub_mul,E_eq (w.maximal z hz)];rfl)]
  exact he

theorem paid_inverse :
    Agree (a+k) (bracket l h (fun z => paidMark k j n z * invPoly (a+k) z)) 0 := by
  simp only [paidMark,scaled,mul_assoc,bracket_scale]
  exact w.residual_inverse.vanish_right _

theorem affine (D : Deck 3 l h) :
    D.col (paidHead k j n) ∈ affineLine (D.col (label k)) := by
  have hc i : contrast Fr 3 (D.level (paidMark k j n) i) = 0 := by
    rw [D.contrast_level,w.paid_sum,(WeightAt.zero i).value,map_zero]
  have hk := w.positive
  have hv := w.probe.vanishing D
  rw [← D.level_top w.probe.lead]
  apply w.orth_after D hc _ _ _ _ (fun _ hi =>
    D.contrast_zero w.paid_inverse (by have := w.narrow;omega))
  · exact D.label_zero w.paid_paired (by omega)
  · rw [D.level_top w.probe.lead]
    exact hv.plane le_rfl (second_plane _ _) (second_plane _ _)
  · rw [D.level_top w.probe.lead]
    intro hn i hi he
    rw [show i = k+(i-k) by omega]
    exact w.probe.affine_layer D w.toUnmatched (by decide) hn (by omega)
  intro i hi _ _
  rw [D.level_low (fun _ hz => (w.probe.lead _ hz).low) hi,map_zero,LinearMap.zero_apply]

end Missing
end StanleyM3.Pairing
end

-- === StanleyM3.Pairing.Completion ===
section
/-! At its top weight a mark consists of the corresponding branch
layer plus the completion of the strictly lower mark layers. -/
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset
variable {t : ℕ}

def markedAt (j : ℕ) (x : RTree) := E x j

theorem E_top (hj : j < x.order) :
    layer (E x j) j = label j x + complete j (E x j) := by
  have he := Connected.pderiv_U x (x.order-j)
  rw [ite_eq_left (Nat.sub_le ..),Nat.sub_sub_self hj.le,U,
    Connected.pderiv_complete _ (by omega) (Nat.sub_le ..),Nat.sub_sub_self hj.le] at he
  rw [E,← he,label]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [Connected.pderiv_Q_below x (mem_range.mp hi) hj]

namespace Deck
variable (D : Deck m l h)

theorem level_E (p : Pair a m s l h u v) (hj : j < a) :
    D.level (markedAt j) j = D.col (label j) +
      ∑ i ∈ range j, emb (StanleyM3.p (j-i)) • D.level (markedAt j) i := by
  have he : D.level (markedAt j) j = D.col (label j) +
      D.level (fun z => complete j (markedAt j z)) j := by
    funext r
    rw [level,level,col_apply,Pi.add_apply,col_apply,col_apply,layer_pure_eq (complete_pure _ _),
      markedAt,E_top (by rw [p.maximal _ (D.mem r)];exact hj),map_add]
  rw [he,level_C,ite_eq_left rfl]

theorem level_residual (hi : n ≤ i) :
    D.level (residual j n) i = D.level (markedAt j) i := by
  apply D.col_congr
  intro z _
  rw [residual_level,ite_eq_right (not_lt.mpr hi)]
  rfl

theorem level_paid (hi : n ≤ i) :
    D.level (paidMark k j n) (k-n+i) =
      emb (shift (k-n)) • D.level (markedAt j) i := by
  change D.level (fun z => shift (k-n)*residual j n z) (k-n+i) = _
  rw [D.level_pure (f := fun _ => shift (k-n)) (fun _ _ => shift_pure _),D.col_const,
    smul_mul_assoc,one_mul,D.level_residual hi]

end Deck

namespace Missing
variable (w : Missing a s k j b t n l h u) (D : Deck 3 l h)
include w

theorem E_common (hi : i < n) :
    ∃ c : Fr, D.level (markedAt j) i = c • (1:Vec Fr 3) := by
  apply D.col_common
  intro x hx y hy
  have he := congrArg (fun F => layer F i) (w.prefix_E hx hy)
  rw [initial_layer,initial_layer,ite_eq_left hi,ite_eq_left hi] at he
  exact he

theorem E_perp (hi : i < k+n) :
    form Fr 3 (D.col (label k)) (D.level (markedAt j) i) = 0 := by
  by_cases hl : i < n
  · obtain ⟨c,hc⟩ := w.E_common D hl
    rw [hc,form_apply,mul_smul_comm,mul_one,map_smul,
      w.label_sum_zero D (by have := w.positive;omega),smul_zero]
  have hn := w.nk
  have he := D.label_zero w.paid_paired (i := k-n+i) (by omega)
  rw [D.level_paid (not_lt.mp hl),map_smul,smul_eq_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (emb_ne (shift_ne _))

theorem E_perp_top (hj : j = k+n) :
    form Fr 3 (D.col (label k)) (D.level (markedAt j) j) = 0 := by
  rw [D.level_E w.toPair (by have := w.half;omega),map_add,
    w.label_form_zero D (by have := w.width3; have := w.later;omega),zero_add,map_sum]
  apply sum_eq_zero
  intro i hi
  rw [map_smul,w.E_perp D ((mem_range.mp hi).trans_eq hj),smul_zero]

theorem mixed_vanish (hj : j ≤ k+n) :
    layer (bracket l h (fun z => label k z * paidMark k j n z)) (3*k) = 0 := by
  obtain ⟨D⟩ := has_deck w.toPair
  apply emb_injective
  rw [← D.contrast_level,map_zero,show 3*k=k+(k-n+(k+n)) by have := w.nk;omega,
    D.level_pure (f := label k) (fun _ _ => layer_pure _ _),← form_apply]
  rcases hj.eq_or_lt with e|e
  · rw [D.level_paid (by omega),map_smul,← e,w.E_perp_top D e,smul_zero]
  rw [D.level_above (fun _ hz => w.paid_degree hz) (by omega),map_zero]

end Missing
end StanleyM3.Pairing
end

-- === StanleyM3.Pairing.MissingProfiles ===
section
/-! For a missing mark, the lower profile is linear in z for one
paid occurrence and constant for two. The top profile at one paid
occurrence depends on just one mixed sum below its top degree. -/
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset
variable {e t : ℕ} {f g : RTree → R}

theorem coeff_one_base (f : RTree → R) (hc : l.card = 3) :
    (linProd (offset k 0) f l).coeff 1 = (l.map f).sum := by
  obtain ⟨x,t₁,rfl,ht₁⟩ := peel hc
  obtain ⟨y,t₂,rfl,ht₂⟩ := peel ht₁
  obtain ⟨z,t,rfl,ht⟩ := peel ht₂
  rw [Multiset.card_eq_zero.mp ht]
  simp only [lin_coeff,lin_empty,lin_zero,product,offset,scalar,
    map_zero,Multiset.map_cons,Multiset.map_zero,Multiset.prod_cons,Multiset.prod_zero,
    Multiset.sum_cons,Multiset.sum_zero]
  ring

theorem coeff_one_mix (f : RTree → R) (hc : l.card = 3) :
    (linProd (offset k 1) f l).coeff 1 = (l.map f).sum -
      (l.map (label k)).sum * (l.map f).sum + (l.map fun z => label k z*f z).sum +
      (linProd (label k) f l).coeff 1 := by
  obtain ⟨x,t₁,rfl,ht₁⟩ := peel hc
  obtain ⟨y,t₂,rfl,ht₂⟩ := peel ht₁
  obtain ⟨z,t,rfl,ht⟩ := peel ht₂
  rw [Multiset.card_eq_zero.mp ht]
  simp only [lin_coeff,lin_empty,lin_zero,product,offset,scalar,
    map_one,Multiset.map_cons,Multiset.map_zero,Multiset.prod_cons,Multiset.prod_zero,
    Multiset.sum_cons,Multiset.sum_zero]
  ring

theorem profile_one (a k j e i : ℕ) (l h : Multiset RTree) (z : ℚ) :
    (profile a 3 k j e i l h 0 2 1).eval (scalar z) =
      -block a 3 k j e i l h 2 1 0 + scalar z*block a 3 k j e i l h 2 1 1 := by
  rw [profile,homPoly_eval,eval_sub,eval_neg,eval_one,eval_mul,eval_C,eval_X,
    show scalar 0 = 0 from map_zero _,zero_mul,sub_zero,homogeneous]
  norm_num [sum_range_succ]

theorem profile_two (a k j e i : ℕ) (l h : Multiset RTree) (z : ℚ) :
    (profile a 3 k j e i l h 0 2 2).eval (scalar z) =
      block a 3 k j e i l h 2 2 0 := by
  rw [profile,homPoly_eval,homogeneous]
  norm_num [sum_range_succ]

namespace Missing
variable (w : Missing a s k j b t n l h u)
include w

theorem mixed_zero_base :
    mixedCoeff l h (offset k 0) (paidMark k j n) 1 = 0 := by
  rw [mixedCoeff,coeff_sub,coeff_one_base _ w.lenL,coeff_one_base _ w.lenR]
  exact w.paid_sum

theorem mixed_one (hj : j ≤ k+n) :
    layer (mixedCoeff l h (offset k 1) (paidMark k j n) 1) (3*k) =
      deltaAt k l h (paidHead k j n) 1 := by
  have hf := sub_eq_zero.mp w.paid_sum
  have ht := sub_eq_zero.mp w.theta_sum
  rw [mixedCoeff,coeff_sub,coeff_one_mix _ w.lenL,coeff_one_mix _ w.lenR,hf,ht, add_sub_add_comm,add_sub_add_left_eq_sub,Connected.layer_add]
  rw [← w.probe.leading_mixed (q := 1) (by decide),show layer ((l.map fun z => label k z * paidMark k j n z).sum -
      (h.map fun z => label k z * paidMark k j n z).sum) (3*k) = 0 from w.mixed_vanish hj,
      zero_add,mixedCoeff,coeff_sub]

theorem test (hi : Prior l h k i) (hq : q < 3) (z : ℚ) :
    6 * layer (mixedCoeff l h (offset k z) (paidMark k j n) q) (3*k) +
      3 * (profile a 3 k j (k-n) i l h 0 2 q).eval (scalar z) =
      (1+scalar z)^(3-q) * (6 * deltaAt k l h (paidHead k j n) q) := by
  have he := congrArg (eval (scalar z)) (w.probe.profile_identity hi hq)
  rw [eval_add,eval_mul,eval_natCast,w.probe.clean_profile z hq.le,
    eval_mul,eval_C,eval_pow,eval_add,eval_one,eval_X] at he
  norm_num [Nat.factorial] at he
  exact he

end Missing
end StanleyM3.Pairing
end

end
