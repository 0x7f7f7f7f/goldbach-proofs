import Conjectures.Goldbach.Ogp06LocalLaw.Invert.Actual
import Conjectures.Goldbach.Ogp01Holomorphic.Local22
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.RingTheory.PowerSeries.Derivative
-- SPDX-License-Identifier: Apache-2.0
-- Includes adaptations of Goldbach-Proofs and OpenAI math 0364b3e06d for v4.36.
-- RowCost.Monic
section
noncomputable section
namespace GLPrime.DW.Rows
open OGP.Dw.Rows
open R40.PAdic R44 Polynomial Module Finset
variable {M : Type} [AddCommGroup M]
variable {p : ℕ} [hp : Fact p.Prime] [Mesh p] {D : Scale p} [Module ℂ_[p] M]
  (g : Meter D M) {r c l : ℕ}
theorem solve_lagFine (d : ℕ) (F : ℕ → (ℕ → M) → M)
    (dep : ∀ k a b, (∀ i, i < k+d → a i = b i) → F k a = F k b)
    (bound : ∀ k a, (∀ i, i < k+d → g.ok (l+c*i) (a i)) → g.ok (l+c*(k+d)) (F k a)) :
    ∃ x : ℕ → M, g.RowsAt c l x ∧ ∀ k, x (k+d) = F k x := by
  let U (n : ℕ) (x : ℕ → M) := if d ≤ n then F (n-d) x else 0
  have loc : ∀ n a b, (∀ i, i < n → a i = b i) → U n a = U n b := by
    intro n a b h
    unfold U
    split
    · exact dep _ _ _ (fun i hi => h i (by omega))
    rfl
  refine ⟨recRow U,?_,fun k => ?_⟩
  · intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rw [recRow_eq U loc n]
      unfold U
      split
      next e =>
        have h := bound (n-d) (recRow U)
        rw [Nat.sub_add_cancel e] at h
        exact h ih
      exact g.zero _
  rw [recRow_eq U loc]
  simp [U]
theorem solve_leadingFine (d : ℕ) (A : ℕ → End ℂ_[p] M)
    (b : ∀ j < d, g.HasCost (A j) c)
    {y : ℕ → M} (t : g.RowsAt c l y) :
    ∃ x : ℕ → M, g.RowsAt c l x ∧ ∀ k,
      (∑ j ∈ range d, A j (x (k+j))) + x (k+d) = y k := by
  let F (k : ℕ) (x : ℕ → M) := y k - ∑ j ∈ range d, A j (x (k+j))
  have dep : ∀ k a b, (∀ i, i < k+d → a i = b i) → F k a = F k b := by
    intro k a b e
    apply congrArg (y k - ·)
    exact sum_congr rfl (fun j hj => congrArg (A j) (e _ (Nat.add_lt_add_left (mem_range.mp hj) k)))
  have bound : ∀ k a, (∀ i, i < k+d → g.ok (l+c*i) (a i)) → g.ok (l+c*(k+d)) (F k a) := by
    intro k a e
    apply g.sub
    · exact g.mono (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) _) (t k)
    apply g.sum
    intro j hj
    have h := mem_range.mp hj
    refine g.mono ?_ (b j h (e (k+j) (by omega)))
    rw [Nat.add_assoc,← Nat.mul_succ]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left c (by omega)) l
  obtain ⟨x,hx,h⟩ := solve_lagFine g d F dep bound
  exact ⟨x,hx,fun k => by rw [h k]; unfold F; abel⟩
variable (S : End ℂ_[p] M) {P : Bi}
theorem solve_monicFine (m : P.Monic) (b : g.HasCost S r) (u : r*height P ≤ c)
    {y : ℕ → M} (t : g.RowsAt c l y) :
    ∃ x : ℕ → M, g.RowsAt c l x ∧ op (plug S) P x = y := by
  have w (j : ℕ) (hj : j < P.natDegree) : g.HasCost (plug S (P.coeff j)) c := by
    intro l x a
    exact g.mono (Nat.add_le_add_left ((Nat.mul_le_mul_left r (coeff_height P hj.le)).trans u) _)
      (plug_costFine S g b _ a)
  obtain ⟨x,h,e⟩ := solve_leadingFine g P.natDegree _ w t
  exact ⟨x,h,funext fun k => (op_at_monic _ m x k).trans (e k)⟩
end GLPrime.DW.Rows
end
end
-- RowCost.Series
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Rows
open R40.PAdic R44 Polynomial Module
open OGP.Dw.Rows
variable {p : ℕ} [hp : Fact p.Prime]
variable [Mesh p] {D : Scale p} {M : Type} [AddCommGroup M] [Module ℂ_[p] M]
namespace Infinity
variable {T V : End ℂ_[p] (ℕ → M)} {x y : ℕ → M} {n k : ℕ}
def Starts (n : ℕ) (x : ℕ → M) := ∀ i, i < n → x i = 0
def Late (T : End ℂ_[p] (ℕ → M)) := ∀ n x, Starts n x → Starts (n+1) (T x)
theorem Late.add (s : Late T) (u : Late V) : Late (T+V) := by
  intro n x a i hi
  rw [LinearMap.add_apply,Pi.add_apply,s n x a i hi,u n x a i hi,add_zero]
theorem Late.times (s : Late T) (a : ℕ) : Late (a • T) := by
  intro n x g i hi
  rw [LinearMap.smul_apply,Pi.smul_apply,s n x g i hi,smul_zero]
theorem Late.power (h : Late T) (u : Starts n x) (k : ℕ) :
    Starts (n+k) ((T^k) x) := by
  induction k with
  | zero => simpa using u
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp,← Nat.add_assoc]
    exact h _ _ ih
theorem Late.vanish (h : Late T) (x : ℕ → M) (u : k < n) :
    (T^n) x k = 0 :=
  h.power (n:=0) (x:=x) (by intro i hi; omega) n k (by omega)
theorem Late.depend (h : Late T) (u : ∀ i < k, x i = y i) :
    T x k = T y k := by
  have z : Starts k (x-y) := fun i hi => sub_eq_zero.mpr (u i hi)
  have t := h k _ z k (Nat.lt_succ_self _)
  rwa [map_sub,Pi.sub_apply,sub_eq_zero] at t
variable (T : End ℂ_[p] (ℕ → M)) (w : ℕ → ℂ_[p])
def part (n : ℕ) : End ℂ_[p] (ℕ → M) := ∑ i ∈ range (n+1), w i • T^i
theorem part_at (x : ℕ → M) (n k : ℕ) : part T w n x k =
    ∑ i ∈ range (n+1), w i • (T^i) x k := by
  simp only [part,LinearMap.sum_apply,Finset.sum_apply,LinearMap.smul_apply,Pi.smul_apply]
def series : End ℂ_[p] (ℕ → M) where
  toFun x k := part T w k x k
  map_add' a b := by funext k; simp
  map_smul' a x := by funext k; simp
variable {T w}
theorem trunc (h : Late T) (w : ℕ → ℂ_[p]) (x : ℕ → M) (e : k ≤ n) :
    series T w x k = part T w n x k := by
  change part T w k x k = _
  rw [part_at,part_at]
  apply sum_subset (range_mono (Nat.succ_le_succ e))
  intro i _ a
  rw [h.vanish x (by simp at a; omega : k < i),smul_zero]
theorem series_tail (h : Late T) (e : w 0 = 1) : Late (series T w - 1) := by
  intro n x a i hi
  rw [LinearMap.sub_apply,one_apply_eq_self,Pi.sub_apply,trunc h w x (le_refl i),
    part_at,sum_range_succ',e,pow_zero,one_apply_eq_self,one_smul,add_sub_cancel_right]
  apply sum_eq_zero
  intro j _
  rw [h.power a (j+1) i (by omega),smul_zero]
end Infinity
end GLPrime.DW.Rows
end
end
-- RowCost.Triangular
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Rows
open R40.PAdic R44 Polynomial Module
open OGP.Dw.Rows
variable {p : ℕ} [hp : Fact p.Prime]
variable [Mesh p] {D : Scale p} {M : Type} [AddCommGroup M] [Module ℂ_[p] M]
namespace Infinity
variable {T V : End ℂ_[p] (ℕ → M)} {x y : ℕ → M} {n k : ℕ}
variable (g : Meter D M) {c l : ℕ}
def Stable (c : ℕ) (T : End ℂ_[p] (ℕ → M)) :=
  ∀ {l x}, g.RowsAt c l x → g.RowsAt c l (T x)
theorem stable_id : Stable g c 1 := by
  intro l x h
  exact h
theorem Stable.add {g : Meter D M} (a : Stable g c T) (b : Stable g c V) :
    Stable g c (T+V) := by
  intro l x h
  exact g.rows_plus (a h) (b h)
theorem Stable.pow {g : Meter D M} (a : Stable g c T) (n : ℕ) :
    Stable g c (T^n) := by
  intro l x h
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp]
    exact a ih
theorem Stable.seriesMap {g : Meter D M} (a : Stable g c T)
    {w : ℕ → ℂ_[p]} (b : ∀ n, ‖w n‖ ≤ 1) : Stable g c (series T w) := by
  intro l x h k
  change g.ok _ (part T w k x k)
  rw [part_at]
  exact g.sum _ (fun i _ => g.small (b i) (a.pow i h k))
theorem solve_unit (d : Late (T-1)) (a : Stable g c T) (v : g.RowsAt c l y) :
    ∃ x, g.RowsAt c l x ∧ T x = y := by
  let F := fun k (x : ℕ → M) => y k - (T-1) x k
  have dep (k : ℕ) (x z : ℕ → M) (h : ∀ i < k+0, x i = z i) : F k x = F k z :=
    congrArg (y k - ·) (d.depend h)
  have bound (k : ℕ) (x : ℕ → M) (h : ∀ i < k+0, g.ok (l+c*i) (x i)) :
      g.ok (l+c*(k+0)) (F k x) := by
    let z := fun i => if i < k then x i else 0
    have b : g.RowsAt c l z := by
      intro i
      by_cases u : i < k
      · simpa only [z,if_pos u] using h i u
      simpa only [z,if_neg u] using g.zero (l+c*i)
    rw [dep k x z (fun i hi => (if_pos hi).symm)]
    exact g.sub (v k) ((g.rows_sub (a b) b) k)
  obtain ⟨x,h,u⟩ := solve_lagFine g 0 F dep bound
  exact ⟨x,h,funext (fun k => by
    have r := u k
    unfold F at r
    rw [LinearMap.sub_apply,Pi.sub_apply,one_apply_eq_self,Nat.add_zero,eq_sub_iff_add_eq] at r
    rw [← r]
    abel)⟩
end Infinity
end GLPrime.DW.Rows
end
end
-- RowCost.Binomial
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Rows
open R40.PAdic R44 Polynomial Module
open OGP.Dw.Rows
variable {p : ℕ} [hp : Fact p.Prime]
variable [Mesh p] {D : Scale p} {M : Type} [AddCommGroup M] [Module ℂ_[p] M]
namespace Infinity
variable {T V : End ℂ_[p] (ℕ → M)} {x y : ℕ → M} {n k : ℕ}
def weight (p : ℕ) [Fact p.Prime] (n : ℕ) : ℂ_[p] :=
  (-1)^n * rise (shiftNum p true) n / (n.factorial:ℂ_[p])
theorem weight_zero (p : ℕ) [Fact p.Prime] : weight p 0 = 1 := by
  simp [weight,rise_zero]
theorem weight_le (b : 2 < p) (n : ℕ) : ‖weight p n‖ ≤ 1 := by
  rw [weight,norm_div,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  have a : (n.factorial:ℂ_[p]) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [div_le_one (norm_pos_iff.mpr a)]
  simpa only [Nat.cast_zero,zero_add] using rise_bound (p:=p) true (fun _ => b) 0 n
theorem weight_rec (p n : ℕ) [Fact p.Prime] :
    weight p n * (↑(2*n+1:ℕ):ℂ_[p]) +
      weight p (n+1) * (↑(2*(n+1):ℕ):ℂ_[p]) = 0 := by
  rw [weight,weight,rise_succ,pow_succ,Nat.factorial_succ,shiftNum,ite_eq_left rfl]
  have a : (n.factorial:ℂ_[p]) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have b : (n:ℂ_[p])+1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
  push_cast
  field_simp
  ring
variable {L : End ℂ_[p] (ℕ → M)}
theorem commute_power (e : L*T = T*L + (2:ℕ) • V) (f : T*V=V*T) (n : ℕ) :
    L*T^(n+1) = T^(n+1)*L + (2*(n+1)) • (V*T^n) := by
  induction n with
  | zero => simpa using e
  | succ n ih =>
    rw [pow_succ' T (n+1),← mul_assoc,e,add_mul,smul_mul_assoc,mul_assoc T L,ih,mul_add,
      mul_smul_comm,← mul_assoc T V,f,mul_assoc V T,← pow_succ',← mul_assoc T _ L,
      Nat.mul_succ 2 (n+1),add_smul,add_assoc]
theorem commute_monomial (e : L*T = T*L + (2:ℕ) • V) (f : T*V=V*T) (n : ℕ) :
    ((1+T)*L+V)*T^(n+1) =
      (1+T)*T^(n+1)*L + (2*(n+1)) • (V*T^n) + (2*(n+1)+1) • (V*T^(n+1)) := by
  rw [add_mul ((1+T)*L),mul_assoc,commute_power e f,mul_add (1+T),
    ← mul_assoc (1+T) _ L,mul_smul_comm,add_mul 1 T (V*T^n),one_mul,← mul_assoc T V,
    f,mul_assoc V T,← pow_succ',smul_add,add_smul (2*(n+1)) 1,one_smul]
  abel
theorem part_formula (e : L*T = T*L + (2:ℕ) • V) (f : T*V=V*T) (n : ℕ) :
    ((1+T)*L+V)*part T (weight p) n =
      (1+T)*part T (weight p) n*L +
      (weight p n * (↑(2*n+1:ℕ):ℂ_[p])) • (V*T^n) := by
  induction n with
  | zero => simp [part,weight_zero]
  | succ n ih =>
    have u : part T (weight p) (n+1) = part T (weight p) n + weight p (n+1) • T^(n+1) :=
      sum_range_succ _ _
    rw [u,mul_add,ih,mul_smul_comm,commute_monomial e f n,mul_add (1+T),add_mul _ _ L,
      mul_smul_comm,smul_mul_assoc,smul_add,smul_add,
      ← Nat.cast_smul_eq_nsmul ℂ_[p] (2*(n+1)),← Nat.cast_smul_eq_nsmul ℂ_[p] (2*(n+1)+1),
      smul_smul,smul_smul]
    have b := congrArg (fun a : ℂ_[p] => a • (V*T^n)) (weight_rec p n)
    rw [add_smul,zero_smul] at b
    rw [eq_neg_of_add_eq_zero_left b]
    abel
end Infinity
end GLPrime.DW.Rows
end
end
-- RowCost.Diagonal
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Rows
open R40.PAdic R44 Polynomial Module
open OGP.Dw.Rows
variable {p : ℕ} [hp : Fact p.Prime]
variable [Mesh p] {D : Scale p} {M : Type} [AddCommGroup M] [Module ℂ_[p] M]
namespace Infinity
variable {T V : End ℂ_[p] (ℕ → M)} {x y : ℕ → M} {n k : ℕ}
variable {A B U : ℤ[X]} {c l r : ℕ}
def diag (p : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M] [Module ℂ_[p] M] :
    End ℂ_[p] (ℕ → M) where
  toFun x k := (2*k+3) • x k
  map_add' x y := by ext; simp [smul_add]
  map_smul' a x := by funext k; exact smul_comm _ _ _
theorem diag_at (x : ℕ → M) (k : ℕ) : diag p M x k = (2*k+3) • x k := rfl
theorem unit_at (h : Late T) (e : ∀ i ≤ k, x i = y i) :
    (1+T) x k = (1+T) y k := by
  rw [LinearMap.add_apply,LinearMap.add_apply,Pi.add_apply,Pi.add_apply,
    one_apply_eq_self,one_apply_eq_self,e k le_rfl,h.depend (fun i hi => e i hi.le)]
theorem conjugate (e : diag p M*T = T*diag p M + (2:ℕ) • V)
    (f : T*V=V*T) (h : Late T) (b : Late V) (x : ℕ → M) :
    ((1+T)*diag p M+V) (series T (weight p) x) =
      (1+T) (series T (weight p) (diag p M x)) := by
  funext k
  have a := part_formula e f k
  have v : ((1+T)*diag p M+V) (series T (weight p) x) k =
      ((1+T)*diag p M+V) (part T (weight p) k x) k := by
    rw [LinearMap.add_apply,LinearMap.add_apply,Pi.add_apply,Pi.add_apply,
      mul_apply_eq_comp,mul_apply_eq_comp]
    congr 1
    · exact unit_at h (fun i hi => congrArg ((2*i+3) • ·) (trunc h (weight p) x hi))
    exact b.depend (fun i hi => trunc h _ _ hi.le)
  have z : V ((T^k) x) k = 0 :=
    b k _ (fun i u => h.vanish x u) k (Nat.lt_succ_self k)
  rw [v,← mul_apply_eq_comp,a,LinearMap.add_apply,Pi.add_apply,LinearMap.smul_apply,
    Pi.smul_apply,mul_apply_eq_comp V,z,smul_zero,add_zero,mul_apply_eq_comp,mul_apply_eq_comp]
  exact unit_at h (fun _ i => (trunc h _ _ i).symm)
variable (g : Meter D M)
theorem invert_diag (v : g.RowsAt c l y) :
    ∃ l', ∃ x, g.RowsAt (c+1) l' x ∧ diag p M x = y := by
  obtain ⟨a,b⟩ := shift_loss p (charge p)
  refine ⟨l+a+charge p,fun k => (((2*k+3:ℕ):ℂ_[p]))⁻¹ • y k,fun k => ?_,?_⟩
  · have t := g.scale (inverse D (2*k+2)) (v k)
    refine g.mono ?_ t
    rw [Nat.mul_succ,Nat.add_mul  c,one_mul]
    have := b k
    omega
  funext k
  rw [diag_at,← Nat.cast_smul_eq_nsmul ℂ_[p],smul_inv_smul₀
    (by exact_mod_cast (show 2*k+3 ≠ 0 by omega))]
theorem solve_diag (b : 2 < p) (e : diag p M*T = T*diag p M + (2:ℕ) • V)
    (f : T*V=V*T) (h : Late T) (u : Late V)
    (s : Stable g c T) (s' : Stable g (c+1) T) (v : g.RowsAt c l y) :
    ∃ l', ∃ x, g.RowsAt (c+1) l' x ∧ ((1+T)*diag p M+V) x = y := by
  obtain ⟨d,a,r₁⟩ := solve_unit g (T:=1+T) (by simpa using h) (Stable.add (stable_id g) s) v
  obtain ⟨z,w,r₂⟩ := solve_unit g (series_tail h (weight_zero p)) (s.seriesMap (weight_le b)) a
  obtain ⟨l',x,r,r₃⟩ := invert_diag g w
  exact ⟨l',_,s'.seriesMap (weight_le b) r,by rw [conjugate e f h u,r₃,r₂,r₁]⟩
end Infinity
end GLPrime.DW.Rows
end
end
-- RowCost.Delay
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Rows
open R40.PAdic R44 Polynomial Module
open OGP.Dw.Rows
variable {p : ℕ} [hp : Fact p.Prime]
variable [Mesh p] {D : Scale p} {M : Type} [AddCommGroup M] [Module ℂ_[p] M]
namespace Infinity
variable {T V : End ℂ_[p] (ℕ → M)} {x y : ℕ → M} {n k : ℕ}
variable {A B U : ℤ[X]} {c l r : ℕ}
variable (S : End ℂ_[p] M)
def slide (d : ℕ) (A : ℤ[X]) : End ℂ_[p] (ℕ → M) where
  toFun x k := if d ≤ k then plug S A (x (k-d)) else 0
  map_add' x y := by
    funext k
    simp only [Pi.add_apply,map_add]
    split <;> simp
  map_smul' a x := by
    funext k
    simp only [Pi.smul_apply,map_smul,RingHom.id_apply]
    split <;> simp
theorem slide_at (d : ℕ) (A : ℤ[X]) (x : ℕ → M) (k : ℕ) :
    slide S d A x k = if d ≤ k then plug S A (x (k-d)) else 0 := rfl
theorem slide_late {d : ℕ} (u : 0 < d) (A : ℤ[X]) : Late (slide S d A) := by
  intro n x g i hi
  rw [slide_at]
  split
  · rw [g (i-d) (by omega),map_zero]
  rfl
theorem slide_commute (d e : ℕ) (A B : ℤ[X]) : Commute (slide S d A) (slide S e B) := by
  unfold Commute SemiconjBy
  apply LinearMap.ext
  intro x
  funext k
  rw [mul_apply_eq_comp,mul_apply_eq_comp,slide_at,slide_at,slide_at,slide_at]
  split_ifs <;> try omega
  all_goals try simp only [map_zero]
  rw [show k-d-e=k-e-d by omega,← mul_apply_eq_comp,← map_mul,mul_comm,map_mul,
    mul_apply_eq_comp]
theorem slide_diag (d : ℕ) (A : ℤ[X]) :
    diag p M*slide S d A = slide S d A*diag p M + (2:ℕ) • (d • slide S d A) := by
  apply LinearMap.ext
  intro x
  funext k
  simp only [mul_apply_eq_comp,diag_at,slide_at,LinearMap.add_apply,LinearMap.smul_apply,
    Pi.add_apply,Pi.smul_apply,map_nsmul]
  split
  · rw [smul_smul,← add_smul,show 2*(k-d)+3+2*d=2*k+3 by omega]
  simp
theorem slide_stable (g : Meter D M) {d : ℕ} (a : 0 < d) (s : g.HasCost S r)
    (b : r*A.natDegree ≤ c) : Stable g c (slide S d A) := by
  intro l x v k
  rw [slide_at]
  split
  · refine g.mono ?_ (plug_costFine S g s _ (v _))
    have h := Nat.mul_le_mul_left c (by omega : k-d+1 ≤ k)
    rw [Nat.mul_succ] at h
    omega
  exact g.zero _
variable (A B U : ℤ[X])
def tail := slide S 1 A + slide S 2 B + slide S 3 U
def delta := slide S 1 A + (2:ℕ) • slide S 2 B + (3:ℕ) • slide S 3 U
theorem tail_late : Late (tail S A B U) :=
  ((slide_late S (by decide : 0 < 1) A).add
    (slide_late S (by decide : 0 < 2) B)).add (slide_late S (by decide : 0 < 3) U)
theorem delta_late : Late (delta S A B U) :=
  ((slide_late S (by decide : 0 < 1) A).add
    ((slide_late S (by decide : 0 < 2) B).times 2)).add
      ((slide_late S (by decide : 0 < 3) U).times 3)
theorem commute_delta : tail S A B U * delta S A B U = delta S A B U * tail S A B U := by
  have h (d : ℕ) (W : ℤ[X]) : Commute (slide S d W) (delta S A B U) :=
    ((slide_commute S d 1 W A).add_right ((slide_commute S d 2 W B).smul_right 2)).add_right
      ((slide_commute S d 3 W U).smul_right 3)
  exact (((h 1 A).add_left (h 2 B)).add_left (h 3 U)).eq
theorem tail_diag : diag p M*tail S A B U =
    tail S A B U*diag p M + (2:ℕ) • delta S A B U := by
  simp only [tail,delta,mul_add,add_mul,slide_diag,one_smul,smul_add]
  abel
theorem tail_stable (g : Meter D M) (s : g.HasCost S r)
    (a : r*A.natDegree ≤ c) (b : r*B.natDegree ≤ c) (u : r*U.natDegree ≤ c) :
    Stable g c (tail S A B U) :=
  Stable.add (Stable.add (slide_stable S g (by decide) s a) (slide_stable S g (by decide) s b))
    (slide_stable S g (by decide) s u)
end Infinity
end GLPrime.DW.Rows
end
end
-- RowCost.Initial
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Rows
open R40.PAdic R44 Polynomial Module
open OGP.Dw.Rows
variable {p : ℕ} [hp : Fact p.Prime]
variable [Mesh p] {D : Scale p} {M : Type} [AddCommGroup M] [Module ℂ_[p] M]
namespace Infinity
variable {T V : End ℂ_[p] (ℕ → M)} {x y : ℕ → M} {n k : ℕ}
variable {A B U : ℤ[X]} {c l r : ℕ}
variable (S : End ℂ_[p] M)
def place (x : ℕ → M) (k : ℕ) := if 2 ≤ k then x (k-2) else 0
theorem at_two (x : ℕ → M) (k : ℕ) : place x (k+2) = x k := by simp [place]
theorem place_bound (g : Meter D M) (h : g.RowsAt c l x) : g.RowsAt c l (place x) := by
  intro k
  rw [place]
  split
  · exact g.mono (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le k 2)) _) (h _)
  exact g.zero _
theorem factor (d k : ℕ) (x : ℕ → M) (A : ℤ[X]) :
    slide S d A (diag p M x) k + d • slide S d A x k =
      (2*k+3-d) • plug S A (place x (k+2-d)) := by
  rw [slide_at,slide_at,place]
  split
  · rw [diag_at,map_nsmul,← add_smul,if_pos (by omega),show 2*(k-d)+3+d=2*k+3-d by omega,
      show k+2-d-2=k-d by omega]
  rw [if_neg (by omega),map_zero,smul_zero,smul_zero,add_zero]
variable (A B U : ℤ[X])
theorem at_place (x : ℕ → M) (k : ℕ) :
    ((1+tail S A B U)*diag p M+delta S A B U) x k =
      (2*k+3) • place x (k+2) + rest S A B U k (place x) := by
  have a := factor S 1 k x A
  rw [one_smul,show 2*k+3-1=2*k+2 by omega,show k+2-1=k+1 by omega] at a
  have b := factor S 2 k x B
  rw [show 2*k+3-2=2*k+1 by omega,show k+2-2=k by omega] at b
  have u := factor S 3 k x U
  rw [show 2*k+3-3=2*k by omega,show k+2-3=k-1 by omega] at u
  simp only [mul_apply_eq_comp,tail,delta,LinearMap.add_apply,one_apply_eq_self,
    Pi.add_apply,LinearMap.smul_apply,Pi.smul_apply,rest,at_two,← a,← b,← u]
  rw [diag_at]
  abel
theorem initial (g : Meter D M) (s : g.HasCost S r) (q : 2 < p)
    (a : r*A.natDegree ≤ c) (b : r*B.natDegree ≤ c) (u : r*U.natDegree ≤ c)
    (v : g.RowsAt c l (op (plug S) (cubic A B U) y)) :
    ∃ l', ∃ x, g.RowsAt (c+1) l' x ∧ compatible S (cubic A B U) (shiftNum p true) 0 y x := by
  let G := op (plug S) (cubic A B U) y
  have v' : g.RowsAt c l ((2:ℕ) • G) := fun k => g.nats 2 (v k)
  obtain ⟨l',x,w,e⟩ := solve_diag g q (tail_diag S A B U) (commute_delta S A B U)
    (tail_late S A B U) (delta_late S A B U) (tail_stable S A B U g s a b u)
    (tail_stable S A B U g s (by omega) (by omega) (by omega)) v'
  refine ⟨l',place x,place_bound g w,?_⟩
  rw [compatible,shiftNum,ite_eq_left rfl,Nat.cast_zero,zero_add,
    show (1:ℂ_[p])-2⁻¹=2⁻¹ by norm_num]
  symm
  apply initStep_eq
  intro k
  have h := congrFun e k
  rw [at_place,Pi.smul_apply] at h
  unfold G at h
  rw [initStep,← eq_sub_iff_add_eq.mpr h,← Nat.cast_smul_eq_nsmul ℂ_[p] (2*k+3),inv_smul_smul₀
      (by exact_mod_cast (show 2*k+3 ≠ 0 by omega))]
end Infinity
end GLPrime.DW.Rows
end
end
-- RowCost.Continuation
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Rows
open R40.PAdic R44 Polynomial Module
open OGP.Dw.Rows
variable {p : ℕ} [hp : Fact p.Prime]
variable [Mesh p] {D : Scale p} {M : Type} [AddCommGroup M] [Module ℂ_[p] M]
variable (g : Meter D M) (S : End ℂ_[p] M) {P : Bi} {r c l t : ℕ}
def ahead (o : Bool) (j : ℕ) : Meter D M where
  ok n x := ∀ k : ℕ, g.ok (n+k) (chain D o j k • x)
  zero := by intro n k;rw [smul_zero];exact g.zero _
  mono := by intro a b x h u k;exact g.mono (Nat.add_le_add_right h _) (u k)
  plus := by intro a x y h u k;rw [smul_add];exact g.plus (h k) (u k)
  scale := by
    intro a b x d h u k
    rw [smul_comm]
    exact g.mono (by omega) (g.scale h (u k))
theorem ahead_cost (o : Bool) (j : ℕ) (h : g.HasCost S r) :
    (ahead g o j).HasCost S r := by
  intro n x a k
  rw [← map_smul]
  exact g.mono (by omega) (h (a k))
theorem ahead_advance {o : Bool} {j : ℕ} {x : ℕ → M}
    (h : (ahead g o j).RowsAt c l x) :
    (ahead g o (j+1)).RowsAt c (l+1) (nextWeight D (shiftNum p o) j • x) := by
  intro i k
  rw [Pi.smul_apply,← mul_smul,← chain_head]
  exact g.mono (by omega) (h i (k+1))
theorem ahead_start {o : Bool} (h : o = true → 2 < p)
    {A : ℕ} (w : ∀ n, charge p * loss p n ≤ n + A)
    {x : ℕ → M} (hx : g.RowsAt c l x) (j : ℕ) :
    (ahead g o j).RowsAt c (l+A) x := by
  intro i k
  have b := chain_norm D o h j k
  rw [rate] at b
  have := w k
  exact g.mono (by omega) (g.scale b (hx i))
theorem ahead_finish {o : Bool} {j : ℕ} {x : ℕ → M} (e : (ahead g o j).RowsAt c l x) :
    g.RowsAt c l x := by
  intro i
  have v := e i 0
  rw [chain_nil,one_smul] at v
  exact v
theorem solve_first (o : Bool) (q : o = true → 2 < p) (m : P.Monic)
    (b : g.HasCost S r) (u : r*height P ≤ c) (v : 1 ≤ t)
    {T : Array2 M} (a : g.Table c t l T) :
    ∃ X L, g.Table c t L X ∧ DU D S P o X = T := by
  obtain ⟨A,w⟩ := flexible_loss p (charge p)
  have f (j) : g.RowsAt c (l+t+charge p+t*j) (loosen D o T j) := by
    unfold loosen
    split
    next e =>
      intro k
      exact g.mono (by omega) (g.half (q e) (g.invPi (a j k)))
    exact g.rows_mono (g.rows_invPi (a (j+1))) le_rfl (by rw [Nat.mul_succ];omega)
  obtain ⟨x₀,h,e⟩ := solve_monicFine g S m b u (g.rows_invPi (a 0))
  let L := l+t+charge p+A
  let R (j : ℕ) := {x : ℕ → M // (ahead g o j).RowsAt c (L+t*j) x}
  have start : (ahead g o 0).RowsAt c (L+t*0) x₀ := by
    apply (ahead g o 0).rows_mono (ahead_start g q w h 0) le_rfl
    simp only [L,mul_zero,add_zero]
    omega
  have step (j : ℕ) (x : R j) :
      ∃ y : R (j+1), op (plug S) P y.val =
        loosen D o T j + nextWeight D (shiftNum p o) j • x.val := by
    let g' := ahead g o (j+1)
    have v' : g'.RowsAt c (L+t*(j+1)) (loosen D o T j + nextWeight D (shiftNum p o) j • x.val) := by
      apply g'.rows_plus
      · apply g'.rows_mono (ahead_start g q w (f j) (j+1)) le_rfl
        rw [Nat.mul_succ]
        unfold L
        omega
      apply g'.rows_mono (ahead_advance g (o:=o) (j:=j) x.property) le_rfl
      rw [Nat.mul_succ]
      omega
    obtain ⟨y,d,z⟩ := solve_monicFine g' S m (ahead_cost g S o _ b) u v'
    exact ⟨⟨y,d⟩,z⟩
  let X : (j : ℕ) → R j :=
    Nat.rec ⟨x₀,start⟩ (fun j x => (step j x).choose)
  exact ⟨fun j => (X j).val,L,fun j => ahead_finish g (X j).property,
    (DU_iff _ _ _ _ _ _).mpr ⟨fun _ => e,fun j => (step j (X j)).choose_spec⟩⟩
end GLPrime.DW.Rows
end
end
-- RowCost.Jet
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Rows
open PowerSeries
open OGP.Dw.Rows
namespace Jet
variable (P : Bi)
def dy (x : Bi⟦X⟧) := mk (fun i => Polynomial.derivative (coeff i x))
theorem dy_at (x : Bi⟦X⟧) (i : ℕ) :
    coeff i (dy x) = Polynomial.derivative (coeff i x) := coeff_mk _ _
theorem dy_mul (x y : Bi⟦X⟧) : dy (x*y) = dy x*y + x*dy y := by
  ext i : 1
  rw [dy_at,coeff_mul,map_sum,map_add,coeff_mul,coeff_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  rw [dy_at,dy_at,Polynomial.derivative_mul]
theorem dy_pow (x : Bi⟦X⟧) (k : ℕ) : dy (x^(k+1)) = ((k+1:ℕ):Bi⟦X⟧) * x^k * dy x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,dy_mul,ih,pow_succ]
    push_cast
    ring
def unitSeries : Bi⟦X⟧ := mk (fun i => Polynomial.hasseDeriv (i+1) P)
def delta : Bi⟦X⟧ := X*unitSeries P
def H (n k : ℕ) : Bi := coeff n (delta P ^ k)
theorem hasse_step (i : ℕ) :
    Polynomial.derivative (Polynomial.hasseDeriv i P) =
      Polynomial.hasseDeriv (i+1) P * (i+1:Bi) := by
  have t := DFunLike.congr_fun (Polynomial.hasseDeriv_comp (R:=Polynomial ℤ) 1 i) P
  rw [LinearMap.comp_apply,Polynomial.hasseDeriv_one',Nat.add_comm 1,Nat.choose_one_right,
    LinearMap.smul_apply,nsmul_eq_mul,Nat.cast_succ,mul_comm] at t
  exact t
theorem delta_next (i : ℕ) :
    coeff (i+1) (delta P) = Polynomial.hasseDeriv (i+1) P := by
  rw [delta,← pow_one (X:Bi⟦X⟧),coeff_X_pow_mul,unitSeries,coeff_mk]
theorem delta_partial : derivative (delta P) = dy (delta P) + C (Polynomial.derivative P) := by
  ext n : 1
  rw [coeff_derivative,delta_next,map_add,dy_at,coeff_C]
  cases n with
  | zero =>
    simp [delta,coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    rw [delta_next,hasse_step]
    simp
theorem low {n k : ℕ} (h : n < k) : H P n k = 0 := by
  rw [H,delta,mul_pow,coeff_X_pow_mul',ite_eq_right (not_le.mpr h)]
theorem lead (n : ℕ) : H P n n = (Polynomial.derivative P)^n := by
  rw [H,delta,mul_pow,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,
    coeff_zero_eq_constantCoeff_apply,map_pow,← coeff_zero_eq_constantCoeff_apply,
    unitSeries,coeff_mk]
  simp
theorem initial (n : ℕ) : H P n 0 = if n=0 then 1 else 0 := by
  rw [H,pow_zero,coeff_one]
theorem transport (n k : ℕ) :
    (n+1) • H P (n+1) (k+1) = Polynomial.derivative (H P n (k+1)) +
      (k+1) • (Polynomial.derivative P * H P n k) := by
  have h : derivative (delta P^(k+1)) =
      dy (delta P^(k+1)) + (k+1) • (C (Polynomial.derivative P) * delta P^k) := by
    rw [derivative_pow,delta_partial,dy_pow,Nat.add_sub_cancel,nsmul_eq_mul]
    ring
  have t := congrArg (coeff n) h
  rw [coeff_derivative,map_add,dy_at,map_nsmul,coeff_C_mul] at t
  rw [nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_comm]
  exact t
end Jet
end GLPrime.DW.Rows
end
end
-- RowCost.Translate
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Rows
open R40.PAdic R44 Polynomial Module
open OGP.Dw.Rows
variable {p : ℕ} [hp : Fact p.Prime]
variable (D : Scale p) {M : Type} [AddCommGroup M] [Module ℂ_[p] M]
variable (S : End ℂ_[p] M) (P : Bi)
namespace Jet
def renorm (X : Array2 M) (j n : ℕ) := (D.basis n)⁻¹ • X (j+n)
def expand (X : Array2 M) (j n : ℕ) :=
  ∑ i ∈ range (n+1), op (plug S) (H P n i) (renorm D X j i)
theorem renorm_zero (X : Array2 M) (j : ℕ) : renorm D X j 0 = X j := by
  simp [renorm,Scale.basis]
theorem expand_zero (X : Array2 M) (j : ℕ) : expand D S P X j 0 = X j := by
  simp [expand,initial,renorm_zero]
theorem initial_step {T X : Array2 M} (e : DY D S P X = T) (j n : ℕ) :
    Q ℂ_[p] M (renorm D X j n) +
        (n+1) • op (plug S) (derivative P) (renorm D X j (n+1)) = renorm D T j n := by
  rw [← e,renorm,renorm,renorm,DY,second,← Nat.add_assoc j n 1,map_smul,map_smul,smul_add]
  congr 1
  rw [← Nat.cast_smul_eq_nsmul ℂ_[p],smul_smul,smul_smul]
  congr 1
  rw [D.basis_succ,Nat.cast_succ,Scale.c]
  have t := D.pi_ne
  have r := D.basis_ne n
  have u : (n:ℂ_[p])+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp
theorem transform (n k : ℕ) (Z : ℕ → M) :
    (n+1) • op (plug S) (H P (n+1) (k+1)) Z =
      op (plug S) (derivative (H P n (k+1))) Z +
      op (plug S) (H P n k) ((k+1) • op (plug S) (derivative P) Z) := by
  have t := congrArg (fun B => op (plug S) B Z) (transport P n k)
  simp only [map_nsmul,map_add,LinearMap.smul_apply,LinearMap.add_apply,
    mul_comm (derivative P),map_mul,mul_apply_eq_comp] at t
  rw [map_nsmul (op (plug S) (H P n k))]
  exact t
theorem shift_sum (n : ℕ) (u : ℕ → ℕ → M) (a : u 0 = 0) (b : u (n+1) = 0) :
    (∑ i ∈ range (n+1), u (i+1)) = ∑ i ∈ range (n+1), u i := by
  have t := sum_range_succ' u (n+1)
  rw [sum_range_succ,b,a,add_zero,add_zero] at t
  exact t.symm
theorem expand_step (X : Array2 M) (j n : ℕ) :
    (n+1) • expand D S P X j (n+1) =
    (∑ i ∈ range (n+1), op (plug S) (derivative (H P n i)) (renorm D X j i)) +
    ∑ i ∈ range (n+1), op (plug S) (H P n i)
      ((i+1) • op (plug S) (derivative P) (renorm D X j (i+1))) := by
  rw [expand,sum_range_succ',initial,ite_eq_right (by omega),map_zero,LinearMap.zero_apply, add_zero,Finset.smul_sum]
  simp only [transform,sum_add_distrib]
  refine congrArg (· + _) ?_
  apply shift_sum (M:=M) n (fun i => op (plug S) (derivative (H P n i)) (renorm D X j i))
  · rw [initial]
    split <;> simp
  rw [low P (Nat.lt_succ_self n)]
  simp
theorem transfer {T X : Array2 M} (e : DY D S P X = T) (j n : ℕ) :
    Q ℂ_[p] M (expand D S P X j n) + (n+1) • expand D S P X j (n+1) =
    expand D S P T j n := by
  rw [expand_step,← add_assoc,expand,expand,map_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  rw [← commute_Q,← map_add,initial_step D S P e]
theorem leading (X : Array2 M) (j n : ℕ) :
    op (plug S) ((derivative P)^n) (renorm D X j n) = expand D S P X j n -
      ∑ i ∈ range n, op (plug S) (H P n i) (renorm D X j i) := by
  rw [expand,sum_range_succ,lead,add_sub_cancel_left]
end Jet
end GLPrime.DW.Rows
end
end
-- RowCost.Ordinary
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Rows
open R40.PAdic R44 Polynomial Module
open OGP.Dw.Rows
variable {p : ℕ} [hp : Fact p.Prime]
variable [Mesh p] {D : Scale p} {M : Type} [AddCommGroup M] [Module ℂ_[p] M]
namespace Jet
def lossAt (p : ℕ) [Mesh p] (A : ℕ) := charge p * ((p-1)*A)
def overhead (p : ℕ) [Mesh p] (A : ℕ) := 2*lossAt p A + charge p
theorem short_basis (D : Scale p) {n A : ℕ} (e : n < p^A) :
    ‖D.basis n‖ ≤ baseFine D ^ lossAt p A := by
  rw [rate]
  exact pow_le_pow_right₀ (base_largeFine D).le (Nat.mul_le_mul_left _ (local_loss e))
theorem short_up (D : Scale p) (j : ℕ) {n A : ℕ} (e : n < p^A) :
    ‖up D j n‖ ≤ baseFine D ^ lossAt p A := (up_norm D j n).trans (short_basis D e)
variable (g : Meter D M) {c l A : ℕ} {F G : Array2 M}
theorem source_bound {z : M} {k a n : ℕ} (s : g.ok (l+c*k) z) (h : a+n < p^A) :
    g.ok (l+overhead p A + c*k)
      (up D (k+1) a • D.c • D.basis n • z) := by
  have b := g.scale (short_basis D (by omega : n < p^A)) s
  have f := g.scale (r:=charge p) (c:=D.c) (rate_pi D).symm.le b
  unfold overhead
  exact g.mono (by omega) (g.scale (short_up D _ (by omega : a < p^A)) f)
theorem ordinary_step (D : Scale p) (n k : ℕ)
    (t : Q ℂ_[p] M (F n) + (n+1) • F (n+1) = G n) :
    D.basis (n+1) • F (n+1) k = D.c • D.basis n • G n k -
      (k:ℂ_[p]) • D.c • D.basis n • F n (k-1) := by
  have e := congrFun t k
  simp only [Pi.add_apply,Pi.smul_apply,Q_at,← Nat.cast_smul_eq_nsmul ℂ_[p],
    Nat.cast_succ] at e
  rw [D.basis_succ,mul_right_comm D.c,mul_smul,mul_smul,eq_sub_iff_add_eq'.mpr e,
    smul_sub,smul_sub,smul_comm (k:ℂ_[p]) D.c,smul_comm (k:ℂ_[p]) (D.basis n)]
theorem ordinary_bound
    (h : ∀ n, Q ℂ_[p] M (F n) + (n+1) • F (n+1) = G n)
    (u : g.RowsAt c l (F 0)) (v : ∀ n < p^A, g.RowsAt c l (G n))
    (n k a : ℕ) (e : a+n < p^A) :
    g.ok (l+overhead p A + c*k)
      (up D (k+1) a • D.basis n • F n k) := by
  induction n generalizing k a with
  | zero =>
    rw [show D.basis 0 = 1 by simp [Scale.basis],one_smul]
    unfold overhead
    exact g.mono (by omega) (g.scale (short_up D _ (by omega : a < p^A)) (u k))
  | succ n ih =>
    rw [ordinary_step D n k (h n),smul_sub]
    apply g.sub
    · exact source_bound g (v n (by omega) k) (by omega)
    cases k with
    | zero => rw [Nat.cast_zero,zero_smul,smul_zero];exact g.zero _
    | succ k =>
      rw [← mul_smul,← mul_smul,up_step,Nat.succ_sub_one]
      have t := ih k (a+1) (by omega)
      exact g.mono (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_succ _)) _) t
theorem ordinary
    (h : ∀ n, Q ℂ_[p] M (F n) + (n+1) • F (n+1) = G n)
    (u : g.RowsAt c l (F 0)) (v : ∀ n < p^A, g.RowsAt c l (G n))
    {n : ℕ} (e : n < p^A) : g.RowsAt c (l + overhead p A) (F n) := by
  intro k
  have t := ordinary_bound g h u v n k 0 (by omega)
  rw [up,pow_zero,Nat.ascFactorial_zero,Nat.cast_one,mul_one,one_smul] at t
  have b := g.small (inv_basis D n) t
  rwa [inv_smul_smul₀ (D.basis_ne _)] at b
end Jet
end GLPrime.DW.Rows
end
end
-- RowCost.Recover
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Rows
open R40.PAdic R44 Polynomial Module
open OGP.Dw.Rows
variable {p : ℕ} [hp : Fact p.Prime]
variable [Mesh p] {D : Scale p} {M : Type} [AddCommGroup M] [Module ℂ_[p] M]
variable (g : Meter D M) (S : End ℂ_[p] M) {P : Bi} {r c l t : ℕ}
variable {J : End ℂ_[p] M} {A B : Bi} {R : ℤ[X]} {u : ℕ}
namespace Jet
theorem consecutive {o : Bool} {X : Array2 M} (h : Law D S P (shiftNum p o) X) (j n : ℕ) :
    op (plug S) (P^n) (X (j+n)) = chain D o j n • X j := by
  induction n with
  | zero => rw [pow_zero,map_one,one_apply_eq_self,chain_nil,one_smul,Nat.add_zero]
  | succ n ih =>
    rw [pow_succ,map_mul,mul_apply_eq_comp,← Nat.add_assoc,h,map_smul,ih,
      smul_smul,chain_tail,mul_comm]
theorem available {o : Bool} (q : o = true → 2 < p) {X : Array2 M}
    (h : Law D S P (shiftNum p o) X) {j : ℕ} (e : g.RowsAt c l (X j)) (n : ℕ) :
    g.RowsAt c l (op (plug S) (P^n) (renorm D X j n)) := by
  rw [renorm,map_smul,consecutive S h,smul_smul]
  refine g.rows_small ?_ e
  rw [norm_mul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr (D.basis_ne _)),mul_one]
  exact chain_norm D o q j n
def fee (c r u : ℕ) (P A B : Bi) :=
  toll c r P + toll c r (derivative P) + toll c r A + toll c r B + u
theorem swap (V W : Bi) (Z : ℕ → M) :
    op (plug S) V (op (plug S) W Z) = op (plug S) W (op (plug S) V Z) := by
  rw [← mul_apply_eq_comp,← map_mul,mul_comm,map_mul,mul_apply_eq_comp]
theorem refund (bez : A*P+B*derivative P=C R) (j : J * plug S R = 1)
    (b : g.HasCost S r) (w : g.HasCost J u) {Z : ℕ → M}
    (x : g.RowsAt c (l+toll c r P) (op (plug S) P Z))
    (y : g.RowsAt c (l+toll c r (derivative P)) (op (plug S) (derivative P) Z)) :
    g.RowsAt c (l+fee c r u P A B) Z := by
  have a := op_costFine S g b A x
  have d := op_costFine S g b B y
  have e : g.RowsAt c
      (l+toll c r P+toll c r (derivative P)+toll c r A+toll c r B)
      ((op (plug S) A) ((op (plug S) P) Z) +
          (op (plug S) B) ((op (plug S) (derivative P)) Z)) :=
    g.rows_plus (g.rows_mono a le_rfl (by omega)) (g.rows_mono d le_rfl (by omega))
  have t := g.rows_map w e
  rw [← mul_apply_eq_comp,← mul_apply_eq_comp (op (plug S) B),← LinearMap.add_apply,
    ← map_mul,← map_mul,← map_add,bez,op_C,← mul_apply_eq_comp,← map_mul,j,map_one,
    one_apply_eq_self] at t
  exact g.rows_mono t le_rfl (by unfold fee; omega)
theorem recover (bez : A*P+B*derivative P=C R) (j : J * plug S R = 1)
    (b : g.HasCost S r) (w : g.HasCost J u) (n : ℕ) {a d : ℕ} (h : a+d ≤ n)
    {Z : ℕ → M} (x : g.RowsAt c l (op (plug S) (P^a) Z))
    (y : g.RowsAt c l (op (plug S) ((derivative P)^d) Z)) :
    g.RowsAt c (l+fee c r u P A B*n) Z := by
  induction n generalizing a d l Z with
  | zero =>
    rw [show a=0 by omega,pow_zero,map_one,one_apply_eq_self] at x
    rwa [Nat.mul_zero,Nat.add_zero]
  | succ n ih =>
    cases a with
    | zero =>
      rw [pow_zero,map_one,one_apply_eq_self] at x
      exact g.rows_mono x le_rfl (by omega)
    | succ a =>
      cases d with
      | zero =>
        rw [pow_zero,map_one,one_apply_eq_self] at y
        exact g.rows_mono y le_rfl (by omega)
      | succ d =>
        rw [Nat.mul_succ,← Nat.add_assoc]
        apply refund g S bez j b w
        · have s := op_costFine S g b P y
          rw [swap S P] at s
          rw [pow_succ,map_mul,mul_apply_eq_comp] at x
          rw [Nat.add_right_comm l]
          exact ih (a:=a) (by omega) (g.rows_mono x le_rfl (by omega)) s
        have s := op_costFine S g b (derivative P) x
        rw [swap S (derivative P)] at s
        rw [pow_succ,map_mul,mul_apply_eq_comp] at y
        rw [Nat.add_right_comm l]
        exact ih (d:=d) (by omega) s (g.rows_mono y le_rfl (by omega))
end Jet
end GLPrime.DW.Rows
end
end
-- RowCost.Block
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Rows
open R40.PAdic R44 Polynomial Module
open OGP.Dw.Rows
variable {p : ℕ} [hp : Fact p.Prime]
variable [Mesh p] {D : Scale p} {M : Type} [AddCommGroup M] [Module ℂ_[p] M]
variable (g : Meter D M) (S : End ℂ_[p] M) {P : Bi} {r c l t : ℕ}
variable {J : End ℂ_[p] M} {A B : Bi} {R : ℤ[X]} {u : ℕ}
namespace Jet
variable {m j n i : ℕ} {T X : Array2 M} {o : Bool}
def budget (c r : ℕ) (P : Bi) (m : ℕ) :=
  ∑ n ∈ range m, ∑ i ∈ range m, toll c r (H P n i)
theorem price (b : g.HasCost S r) (hn : n < m) (hi : i < m)
    {Z : ℕ → M} (h : g.RowsAt c l Z) (P : Bi) :
    g.RowsAt c (l+budget c r P m) (op (plug S) (H P n i) Z) := by
  apply g.rows_mono (op_costFine S g b _ h) le_rfl
  apply Nat.add_le_add_left
  exact (single_le_sum (f:=fun k => toll c r (H P n k))
    (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)).trans
    (single_le_sum (f:=fun v => ∑ k ∈ range m, toll c r (H P v k))
      (fun _ _ => Nat.zero_le _) (mem_range.mpr hn))
theorem paid (b : g.HasCost S r)
    (v : ∀ i < m, g.RowsAt c l (T (j+i))) (P : Bi) (hn : n < m) :
    g.RowsAt c (l+budget c r P m) (expand D S P T j n) := by
  apply g.rows_sum
  intro i hi
  have e := mem_range.mp hi
  exact price g S b hn (by omega : i < m) (g.rows_small (inv_basis D i) (v i (by omega))) P
theorem bound_expansion (b : g.HasCost S r)
    (h : DY D S P X = T) (a : g.RowsAt c l (X j))
    (v : ∀ i < p^m, g.RowsAt c l (T (j+i))) (hn : n < p^m) :
    g.RowsAt c (l+budget c r P (p^m)+overhead p m) (expand D S P X j n) := by
  apply ordinary g (transfer D S P h j) _ (fun i u => paid g S b v P u) hn
  rw [expand_zero]
  exact g.rows_mono a le_rfl (by omega)
def increment (c r u : ℕ) (P A B : Bi) (m : ℕ) :=
  budget c r P m + fee c r u P A B * (m+m)
theorem bound_normalized (bez : A*P+B*derivative P=C R) (jv : J * plug S R = 1)
    (b : g.HasCost S r) (w : g.HasCost J u) (q : o = true → 2 < p)
    (law : Law D S P (shiftNum p o) X) (h : DY D S P X = T)
    (a : g.RowsAt c l (X j)) (v : ∀ i < p^m, g.RowsAt c l (T (j+i))) (hn : n < p^m) :
    g.RowsAt c (l+budget c r P (p^m)+overhead p m+increment c r u P A B (p^m)*n)
      (renorm D X j n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [renorm_zero]
      exact g.rows_mono a le_rfl (by omega)
    | succ n =>
      let E := budget c r P (p^m)
      let I := increment c r u P A B (p^m)
      let f := l+E+overhead p m
      have dx : g.RowsAt c (f+I*n+E)
          (op (plug S) ((derivative P)^(n+1)) (renorm D X j (n+1))) := by
        rw [leading]
        apply g.rows_sub (g.rows_mono (bound_expansion g S b h a v hn) le_rfl
          (by dsimp [f,E]; omega))
        apply g.rows_sum
        intro i hi
        have z := mem_range.mp hi
        have t := ih i z (by omega)
        exact price g S b hn (by omega : i < p^m)
          (g.rows_mono t le_rfl (Nat.add_le_add_left (Nat.mul_le_mul_left I
            (Nat.le_of_lt_succ z)) f)) P
      have px := available g S q law a (n+1)
      have r₁ := recover g S bez jv b w (p^m+p^m) (by omega)
        (g.rows_mono px le_rfl (by dsimp [f]; omega)) dx
      rw [Nat.mul_succ]
      exact g.rows_mono r₁ le_rfl (by dsimp [f,I,E,increment]; omega)
def constant (c r u : ℕ) (P A B : Bi) (m : ℕ) :=
  budget c r P m + increment c r u P A B m * m
def total (p : ℕ) [Mesh p] (m c r u : ℕ) (P A B : Bi) :=
  constant c r u P A B (p^m) + charge p * (3*((p-1)*m)+1)
theorem block (bez : A*P+B*derivative P=C R) (jv : J * plug S R = 1)
    (b : g.HasCost S r) (w : g.HasCost J u) (q : o = true → 2 < p)
    (law : Law D S P (shiftNum p o) X) (h : DY D S P X = T)
    (a : g.RowsAt c l (X j)) (v : ∀ i < p^m, g.RowsAt c l (T (j+i))) (hn : n < p^m) :
    g.RowsAt c (l+total p m c r u P A B) (X (j+n)) := by
  have d := g.rows_scale (short_basis D hn)
    (bound_normalized g S bez jv b w q law h a v hn)
  rw [renorm,smul_inv_smul₀ (D.basis_ne n)] at d
  apply g.rows_mono d le_rfl
  have k := Nat.mul_le_mul_left (increment c r u P A B (p^m)) hn.le
  unfold total constant overhead lossAt
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (charge p) 3]
  omega
end Jet
end GLPrime.DW.Rows
end
end
-- RowCost.Propagate
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Rows
open R40.PAdic R44 Polynomial Module
open OGP.Dw.Rows
variable {p : ℕ} [hp : Fact p.Prime]
variable [Mesh p] {D : Scale p} {M : Type} [AddCommGroup M] [Module ℂ_[p] M]
variable (g : Meter D M) (S : End ℂ_[p] M) {P : Bi} {r c l t : ℕ}
variable {J : End ℂ_[p] M} {A B : Bi} {R : ℤ[X]} {u : ℕ}
namespace Jet
variable {m j n l₀ : ℕ} {T X : Array2 M} {o : Bool}
theorem propagate (bez : A*P+B*derivative P=C R) (jv : J * plug S R = 1)
    (b : g.HasCost S r) (w : g.HasCost J u) (q : o = true → 2 < p)
    (law : Law D S P (shiftNum p o) X) (h : DY D S P X = T)
    (a : g.RowsAt c l₀ (X 0)) (v : g.Table c t l T) (pos : 1 < p^m)
    (fit : total p m c r u P A B ≤ t*(p^m-1)) :
    g.Table c t (l₀+l+t*(p^m-1)+total p m c r u P A B) X := by
  let L := l₀+l+t*(p^m-1)+total p m c r u P A B
  have step (k : ℕ) (e : g.RowsAt c (L+t*k) (X k)) :
      g.RowsAt c (L+t*(k+(p^m-1))) (X (k+(p^m-1))) := by
    have hv : ∀ i < p^m, g.RowsAt c (L+t*k) (T (k+i)) := by
      intro i hi
      refine g.rows_mono (v _) le_rfl ?_
      have z := Nat.mul_le_mul_left t (by omega : i ≤ p^m-1)
      rw [Nat.mul_add]
      dsimp [L]
      omega
    have hb := block g S bez jv b w q law h e hv (by omega : p^m-1 < p^m)
    rw [Nat.mul_add,← Nat.add_assoc L]
    exact g.rows_mono hb le_rfl (Nat.add_le_add_left fit _)
  change ∀ i, g.RowsAt c (L+t*i) (X i)
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases e : i < p^m
    · have hv : ∀ s < p^m, g.RowsAt c (l₀+l+t*(p^m-1)) (T (0+s)) := by
        intro s hs
        rw [Nat.zero_add]
        exact g.rows_mono (v s) le_rfl (Nat.add_le_add (by omega : l ≤ l₀+l)
          (Nat.mul_le_mul_left _ (by omega)))
      have hb := block g S bez jv b w q law h (g.rows_mono a le_rfl (by omega)) hv e
      rw [Nat.zero_add] at hb
      exact g.rows_mono hb le_rfl (Nat.le_add_right _ _)
    have z := step (i-(p^m-1)) (ih _ (by omega))
    rwa [Nat.sub_add_cancel (by omega : p^m-1 ≤ i)] at z
def blind (D : Scale p) (M : Type) [AddCommGroup M] [Module ℂ_[p] M] : Gauge D M where
  ok := fun _ _ => True
  zero := fun _ => trivial
  mono := fun _ _ => trivial
  plus := fun _ _ => trivial
  scale := fun _ _ => trivial
theorem get_rows (bez : A*P+B*derivative P=C R) (jv : J * plug S R = 1)
    (jv' : plug S R * J = 1) (q : o = true → 2 < p)
    (law : Law D S P (shiftNum p o) T)
    {x : ℕ → M} (i : compatible S P (shiftNum p o) 0 (T 0) x) :
    ∃ X : Array2 M, X 0 = x ∧ Law D S P (shiftNum p o) X ∧ DY D S P X = T := by
  have h : ‖shiftNum p o‖ ≤ 1 := by
    cases o
    · simp [shiftNum]
    exact shift_small (q rfl) true
  obtain ⟨X,e,_,u,v⟩ :=
    solve_y (D:=D) S P (blind D M) (c:=0) (l:=0) (r:=0) (u:=0)
      bez J jv jv' (fun _ => trivial) (fun _ => trivial) h le_rfl
      (fun _ _ => trivial) law (fun _ => trivial) i
  exact ⟨X,e,u,funext v⟩
end Jet
end GLPrime.DW.Rows
end
end
-- RowCost.Limit
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Rows
open R40.PAdic R44 Polynomial Module
open OGP.Dw.Rows
variable {p : ℕ} [hp : Fact p.Prime]
variable [Mesh p] {D : Scale p} {M : Type} [AddCommGroup M] [Module ℂ_[p] M]
variable (g : Meter D M) (S : End ℂ_[p] M) {P : Bi} {r c l t : ℕ}
variable {J : End ℂ_[p] M} {A B : Bi} {R : ℤ[X]} {u : ℕ}
namespace Jet
theorem quadratic (n : ℕ) (e : 6 ≤ n) (p : ℕ) [u : Fact p.Prime] :
    (n+1)^2 ≤ p^n := by
  induction n, e using Nat.le_induction with
  | base => exact le_trans (by decide : (6+1:ℕ)^2 ≤ 2^6) (Nat.pow_le_pow_left u.out.two_le _)
  | succ n e ih =>
    rw [pow_succ]
    exact le_trans (by nlinarith : (n+1+1)^2 ≤ (n+1)^2*2) (Nat.mul_le_mul ih u.out.two_le)
def epoch (p d : ℕ) := d*(101+300*(p-1))+6
theorem epoch_range (p : ℕ) [hp : Fact p.Prime] (d : ℕ) : 1 < p^epoch p d :=
  one_lt_pow₀ hp.out.one_lt (by unfold epoch; omega)
theorem room (p : ℕ) [hp : Fact p.Prime] (d : ℕ) :
    d*(1+100*(3*((p-1)*epoch p d)+1)) ≤ p^epoch p d-1 := by
  let m := epoch p d
  have e : 6 ≤ m := by unfold m epoch; omega
  have s := quadratic m e p
  suffices d*(1+100*(3*((p-1)*m)+1)) + 1 ≤ (m+1)^2 from
    Nat.le_sub_one_of_lt (lt_of_lt_of_le (Nat.lt_succ_self _) (this.trans s))
  have b : d*(101+300*(p-1)) ≤ m := Nat.le_add_right _ _
  have q : d*(1+100*(3*((p-1)*m)+1)) ≤ d*(101+300*(p-1))*m := by
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    nlinarith
  exact le_trans (Nat.add_le_add_right (q.trans (Nat.mul_le_mul_right _ b)) 1) (by nlinarith)
def reserve (p d c r u : ℕ) (P A B : Bi) :=
  constant c r u P A B (p^epoch p d)
theorem fit (p : ℕ) [hp : Fact p.Prime] [Mesh p] {d : ℕ}
    (budget : reserve p d c r u P A B ≤ pitch p) (load : pitch p ≤ d*t) :
    total p (epoch p d) c r u P A B ≤ t*(p^epoch p d-1) := by
  unfold total charge
  refine (Nat.add_le_add_right budget _).trans ?_
  calc
    _ = pitch p*(1+100*(3*((p-1)*epoch p d)+1)) := by ring
    _ ≤ d*t*(1+100*(3*((p-1)*epoch p d)+1)) := Nat.mul_le_mul_right _ load
    _ = t*(d*(1+100*(3*((p-1)*epoch p d)+1))) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (room p d)
end Jet
end GLPrime.DW.Rows
end
end
-- RowCost.Relative
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Rows
open R40.PAdic R44 Polynomial Module
open OGP.Dw.Rows
variable {p : ℕ} [hp : Fact p.Prime]
variable [Mesh p] {D : Scale p} {M : Type} [AddCommGroup M] [Module ℂ_[p] M]
variable (S J : End ℂ_[p] M) {R : ℤ[X]} (z : Block R)
  (g : Meter D M) {r u l t d : ℕ}
def required (p d : ℕ) {R : ℤ[X]} (z : Block R) (r u : ℕ) :=
  Jet.reserve p d (z.width r+1) r u z.P z.L z.H
theorem first_pre (s : g.HasCost S r) (q : z.odd = true → 2 < p)
    (b : z.price r u ≤ t) {T : Array2 M} (x : g.Table r r l T) :
    ∃ X L, g.Table t t L X ∧ DU D S z.P z.odd X = T := by
  have e := z.price_le r u
  have f := z.width_le r
  have o : r*height z.P ≤ z.width r := Nat.le_add_left _ _
  exact solve_first g S _ q z.M s (o.trans (by omega)) (by omega)
    (g.table_mono x (by omega) (by omega) le_rfl)
theorem second_pre (s : g.HasCost S r) (w : g.HasCost J u)
    (j : J * plug S R = 1) (j' : plug S R * J = 1) (q : z.odd = true → 2 < p)
    (b : z.price r u ≤ t) (k : required p d z r u ≤ pitch p) (a : pitch p ≤ d*t)
    {T : Array2 M} (x : g.Table r r l T) (null : DU D S z.P z.odd T = 0) :
    ∃ X L, g.Table t t L X ∧ DU D S z.P z.odd X = 0 ∧ DY D S z.P X = T := by
  obtain ⟨h,law⟩ := (null_iff D S z.P z.odd T).mp null
  let c := z.width r
  have e : c+384 ≤ t := (z.price_le _ _).trans b
  have f : r ≤ c := z.width_le _
  have o : r*height z.P ≤ c := Nat.le_add_left _ _
  have ini : ∃ l₀, ∃ x₀ : ℕ → M, g.RowsAt (c+1) l₀ x₀ ∧
      compatible S z.P (shiftNum p z.odd) 0 (T 0) x₀ ∧
      (z.odd = false → op (plug S) z.P x₀ = 0) := by
    cases ho : z.odd
    · exact ⟨0,0,g.rows_zero,start_linear S z.P (h ho),fun _ => map_zero _⟩
    obtain ⟨A,B,U,hP⟩ := z.ell ho
    have v : g.RowsAt c l (T 0) := g.rows_mono (x 0) f (by simp)
    rw [hP] at o ⊢
    obtain ⟨a₀,b₀,u₀⟩ := cubic_heights A B U
    obtain ⟨l',x₀,g₀,k₀⟩ := Infinity.initial S A B U g s (q ho)
      ((Nat.mul_le_mul_left _ a₀).trans o) ((Nat.mul_le_mul_left _ b₀).trans o)
      ((Nat.mul_le_mul_left _ u₀).trans o) (op_costFine S g s _ v)
    exact ⟨l',x₀,g₀,k₀,fun r => by cases r⟩
  obtain ⟨l₀,x₀,g₀,k₀,m⟩ := ini
  have hT : g.Table (c+1) t l T := g.table_mono x (by omega) (by omega) le_rfl
  obtain ⟨X,hX,qX,dX⟩ := Jet.get_rows S z.bez j j' q law k₀
  have bound := Jet.propagate g S z.bez j s w q qX dX
    (show g.RowsAt (c+1) l₀ (X 0) by rwa [hX]) hT (Jet.epoch_range p d) (Jet.fit p k a)
  refine ⟨X,_,g.table_mono bound (by omega) le_rfl le_rfl,
    (null_iff _ _ _ _ _).mpr ⟨?_,qX⟩,dX⟩
  rw [hX]
  exact m
end GLPrime.DW.Rows
end
end
-- OddBox.Kernel
section
noncomputable section
namespace GLPrime.DW.Family
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 Rows Polynomial Module Finset
variable {f : Family} {p : ℕ} [Fact p.Prime] [Mesh p] (D : Scale p) (m : f.G → ℕ)
  (S : Set f.V) (i : f.I)
def normedFine (D : Scale p) (r n : ℕ) (x : f.Store p) :=
  ∀ w, ‖x w‖ ≤ baseFine D ^ (n+r*mass w)
def tameFine (D : Scale p) (r : ℕ) (x : f.Store p) := ∃ n, normedFine D r n x
theorem normed_monoFine {r t n l : ℕ} {x : f.Store p} (b : normedFine D r n x)
    (d : r ≤ t) (e : n ≤ l) : normedFine D t l x := fun w =>
  (b w).trans (pow_le_pow_right₀ (base_largeFine D).le
    (Nat.add_le_add e (Nat.mul_le_mul_right _ d)))
def gaugeFine (r : ℕ) : Meter D (prior D m S i) where
  ok n x := normedFine D r n x.val
  zero n w := by
    change ‖(0:ℂ_[p])‖ ≤ _
    rw [norm_zero]
    exact pow_nonneg (base_posFine _).le _
  mono e h := normed_monoFine D h le_rfl e
  plus := by
    intro k x y h t w
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h w) (t w))
  scale := by
    intro k s x c b h w
    change ‖c * x.val w‖ ≤ _
    rw [norm_mul,show k+s+r*mass w = s+(k+r*mass w) by omega,pow_add]
    exact mul_le_mul b (h w) (norm_nonneg _) (pow_nonneg (base_posFine D).le _)
theorem normed_stepFine {r n : ℕ} {x : f.Store p} (a : normedFine D r n x) (v : f.V) :
    normedFine D r (n+r) (step p v x) := by
  intro w
  have e := a (bump v w)
  rw [mass_bump,Nat.mul_succ,show n+(r*mass w+r)=n+r+r*mass w by omega] at e
  exact e
theorem cost_AFine (r : ℕ) : (gaugeFine D m S i r).HasCost (A D m S i) r :=
  fun {_ _} h => normed_stepFine D h none
theorem cost_JFine (r : ℕ) : (gaugeFine D m S i r).HasCost (J D m S i) r :=
  fun {_ _} h => normed_stepFine D h (ga f.root)
theorem read_sizeFine {r n : ℕ} {x : f.Store p} (e : ∀ t, ax i t ∉ S) (a : x ∈ old D m S)
    (d : normedFine D r n x) : (gaugeFine D m S i r).Table r r n (readPair D m S i e a) := by
  intro j k w
  apply (d (put i j k w)).trans
  apply pow_le_pow_right₀ (base_largeFine D).le
  have l : mass (put i j k w) ≤ mass w + j + k := by have := mass_put i j k w; omega
  have r' := Nat.mul_le_mul_left r l
  rw [Nat.mul_add,Nat.mul_add] at r'
  omega
theorem insert_sizeFine {r t n : ℕ} {X : Array2 (prior D m S i)} (a : r ≤ t)
    (b : (gaugeFine D m S i r).Table t t n X) : normedFine D t n (insertPair D m S i X) := by
  intro w
  let j := w (ax i true)
  let k := w (ax i false)
  have y := b j k (put i 0 0 w)
  have z : (X j k).val (put i 0 0 w) = (X j k).val w :=
    congrFun (((prior_iff D m S i _).mp (X j k).property).2 0 0) w
  rw [z] at y
  apply y.trans
  apply pow_le_pow_right₀ (base_largeFine D).le
  have m : mass (put i 0 0 w) + j + k = mass w := mass_put i 0 0 w
  have v := Nat.mul_le_mul_right (mass (put i 0 0 w)) a
  have e := congrArg (t * ·) m
  simp only [Nat.mul_add] at e
  omega
end GLPrime.DW.Family
end
-- OddBox.Pair
section
noncomputable section
namespace GLPrime.DW.Family
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 Rows Polynomial Module Finset
variable {f : Family} {p : ℕ} [Fact p.Prime] [Mesh p] (D : Scale p) (m : f.G → ℕ)
  (S : Set f.V) (i : f.I)
def LiftsFine (v : f.V) (r t : ℕ) :=
  ∀ x ∈ old D m S, tameFine D r x →
    ∃ y ∈ old D m S, tameFine D t y ∧ delta D m v y = x
variable {r t : ℕ}
theorem pair_uFine (b : ∀ a, ax i a ∉ S) (hp : 2 < p)
    (cost : (f.pair i).price r r ≤ t) :
    LiftsFine D m S (ax i true) r t := by
  intro x e h
  obtain ⟨n,v⟩ := h
  have a := read_sizeFine D m S i b e v
  obtain ⟨X,_,d,g⟩ := first_pre _ (f.pair i) _ (cost_AFine D m S i r) (fun _ => hp) cost a
  have r' : r ≤ t := ((f.pair i).width_le r).trans
    ((Nat.le_add_right _ _).trans (((f.pair i).price_le r r).trans cost))
  refine ⟨_,insert_mem D m S i b X,⟨_,insert_sizeFine D m S i r' d⟩,?_⟩
  rw [insert_delta,block_true,g,insert_read]
theorem pair_yFine (b : ∀ a, ax i a ∉ S) (hp : 2 < p)
    (init : m f.root = 1) (past : ga f.root ∈ S) {d : ℕ}
    (reserve : required p d (f.pair i) r r ≤ pitch p) (enough : pitch p ≤ d*t)
    (cost : (f.pair i).price r r ≤ t) :
    LiftsFine D m (insert (ax i true) S) (ax i false) r t := by
  intro x a h
  obtain ⟨n,v⟩ := h
  obtain ⟨e,u⟩ := (old_add D m S _ _).mp a
  have d := read_sizeFine D m S i b e v
  have z : DU D (A D m S i) (f.pair i).P (f.pair i).odd (readPair D m S i b e) = 0 := by
    apply insert_injective D m S i
    rw [insert_zero,← block_true,← insert_delta,insert_read,u]
  obtain ⟨X,_,y,c,g⟩ := second_pre _ _ (f.pair i) _ (cost_AFine D m S i r) (cost_JFine D m S i r)
    (J_left D m S i init past) (J_right D m S i init past) (fun _ => hp) cost reserve enough d z
  have r' : r ≤ t := ((f.pair i).width_le r).trans
    ((Nat.le_add_right _ _).trans (((f.pair i).price_le r r).trans cost))
  refine ⟨insertPair D m S i X,(old_add D m S _ _).mpr
    ⟨insert_mem D m S i b X,?_⟩,⟨_,insert_sizeFine D m S i r' y⟩,?_⟩
  · rw [insert_delta,block_true,c,insert_zero]
  rw [insert_delta,block_false,g,insert_read]
end GLPrime.DW.Family
end
-- OddBox.Leading
section
noncomputable section
namespace GLPrime.DW.Family
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 Rows Polynomial Module Finset
variable {f : Family} {p : ℕ} [Fact p.Prime] [Mesh p] (D : Scale p)
def scalarFine : Meter D ℂ_[p] where
  ok k x := ‖x‖ ≤ baseFine D^k
  zero _ := by rw [norm_zero]; exact pow_nonneg (base_posFine _).le _
  mono e h := h.trans (pow_le_pow_right₀ (base_largeFine D).le e)
  plus a b := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
  scale {k r x c} e h := by
    rw [smul_eq_mul,norm_mul,add_comm,pow_add]
    exact mul_le_mul e h (norm_nonneg _) (pow_nonneg (base_posFine _).le _)
theorem shift_solveFine (P : ℤ[X]) (e : ‖(P.leadingCoeff : ℂ_[p])‖ = 1)
    {r n : ℕ} (x : ℕ → ℂ_[p]) (b : (scalarFine D).RowsAt r n x) :
    ∃ y : ℕ → ℂ_[p], (scalarFine D).RowsAt r n y ∧ ∀ k,
      (∑ j ∈ range (P.natDegree+1), P.coeff j • y (k+j)) = x k := by
  let c := (P.leadingCoeff:ℂ_[p])⁻¹
  have hn : c ≠ 0 := inv_ne_zero ((norm_ne_zero_iff).mp (by rw [e]; exact one_ne_zero))
  have v : ‖c‖ ≤ 1 := by rw [show c = _ from rfl,norm_inv,e,inv_one]
  let B (j : ℕ) : End ℂ_[p] ℂ_[p] := c • (P.coeff j • (1 : End ℂ_[p] ℂ_[p]))
  have u (j) (_ : j < P.natDegree) : (scalarFine D).HasCost (B j) r := by
    intro l z a
    exact (scalarFine D).mono (Nat.le_add_right _ _) ((scalarFine D).small v ((scalarFine D).ints _ a))
  obtain ⟨y,o,t⟩ := solve_leadingFine (scalarFine D) P.natDegree B u
    (y:=fun k => c • x k) (l:=n) (fun k => (scalarFine D).small v (b k))
  refine ⟨y,o,fun k => ?_⟩
  apply (smul_right_injective _ hn)
  dsimp only
  rw [sum_range_succ,smul_add,Finset.smul_sum,show P.coeff P.natDegree = P.leadingCoeff from rfl,← Int.cast_smul_eq_zsmul ℂ_[p] P.leadingCoeff]
  have q : c • ((P.leadingCoeff : ℂ_[p]) • y (k+P.natDegree)) = y (k+P.natDegree) :=
    inv_smul_smul₀ ((norm_ne_zero_iff).mp (by rw [e];exact one_ne_zero)) _
  rw [q]
  exact t k
theorem solve_parameterFine (P : ℤ[X]) (e : ‖(P.leadingCoeff : ℂ_[p])‖ = 1)
    {r n : ℕ} {x : f.Store p} (a : normedFine D r n x) :
    ∃ y : f.Store p, normedFine D r n y ∧ plug (f.baseS p) P y = x := by
  have h (w : f.Addr) : (scalarFine D).RowsAt r (n+r*mass (replaceAt none 0 w))
      (fun j => x (replaceAt none j w)) := by
    intro k
    have b := a (replaceAt none k w)
    rw [mass_replace,Nat.mul_add,← Nat.add_assoc] at b
    exact b
  choose Y v g using fun w => shift_solveFine D P e _ (h w)
  let y (w : f.Addr) := Y (replaceAt none 0 w) (w none)
  refine ⟨y,fun w => ?_,?_⟩
  · have t := v (replaceAt none 0 w) (w none)
    have u := mass_replace none (w none) w
    rw [replace_id] at u
    rw [replace_twice,Nat.add_assoc,← Nat.mul_add,← u] at t
    exact t
  funext w
  have t := eval_shift none y P (w none) w
  simp only [replace_id] at t
  rw [baseS,t]
  have q := g (replaceAt none 0 w) (w none)
  simp only [replace_twice,replace_id] at q
  simpa only [y,replace_twice,replace_self] using q
end GLPrime.DW.Family
end
-- OddBox.Gaussian
section
noncomputable section
namespace GLPrime.DW.Family
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 Rows Polynomial Module Finset
variable {f : Family} {p : ℕ} [Fact p.Prime] [Mesh p] (D : Scale p) (m : f.G → ℕ)
  (S : Set f.V) (g : f.G)
variable {r n : ℕ}
theorem cut_sizeFine {x : f.Store p} (h : normedFine D r n x) (j : ℕ) :
    normedFine D r (n+r*j) (cut p g j x) := by
  intro w
  apply (h (replaceAt (ga g) j w)).trans
  apply pow_le_pow_right₀ (base_largeFine D).le
  have h₀ : mass (replaceAt (ga g) j w) ≤ mass w+j := by
    unfold replaceAt
    have := mass_update (ga g) j w
    omega
  have y := Nat.mul_le_mul_left r h₀
  rw [Nat.mul_add] at y
  omega
theorem splice_sizeFine {Y : ℕ → f.Store p} (u : ∀ j, normedFine D r (n+r*j) (Y j)) :
    normedFine D r n (splice g Y) := by
  intro w
  have h := u (w (ga g)) (replaceAt (ga g) 0 w)
  have e := mass_replace (ga g) (w (ga g)) w
  rw [replace_id] at e
  rw [Nat.add_assoc,← Nat.mul_add,add_comm (w (ga g)),← e] at h
  exact h
def RightInvFine (r : ℕ) :=
  ∀ n, ∀ x ∈ old D m S, normedFine D r n x → ∃ y ∈ old D m S,
    normedFine D r (n+r) y ∧ plug (f.baseS p) (factor m g) y = x
theorem gaussianFine (d : ga g ∉ S) (right : RightInvFine D m S g r) :
    LiftsFine D m S (ga g) r r := by
  intro x u h
  obtain ⟨n,h⟩ := h
  let State (j : ℕ) := {y : f.Store p // y ∈ old D m S ∧ normedFine D r (n+r*j) y}
  have next (j : ℕ) (y : State j) : ∃ z : State (j+1),
      plug (f.baseS p) (factor m g) z.val = y.val - cut p g j x := by
    have v := cut_sizeFine D g h j
    have b : normedFine D r (n+r*j) (y.val - cut p g j x) :=
      fun w => by
        rw [Pi.sub_apply,sub_eq_add_neg]
        apply (IsUltrametricDist.norm_add_le_max _ _).trans
        rw [norm_neg]
        exact max_le (y.property.2 w) (v w)
    obtain ⟨z,a,t,g⟩ := right _ _ ((old D m S).sub_mem y.property.1 (cut_old D m S g d u _)) b
    exact ⟨⟨z,a,by rw [Nat.mul_succ,← Nat.add_assoc];exact t⟩,g⟩
  have h₀ : normedFine (f:=f) D r (n+r*0) 0 := fun w => by
    rw [Pi.zero_apply,norm_zero]
    exact pow_nonneg (base_posFine _).le _
  let Y : (j : ℕ) → State j :=
    Nat.rec ⟨0,(old D m S).zero_mem,h₀⟩ (fun j y => (next j y).choose)
  let Z (j : ℕ) := (Y j).val
  refine ⟨splice g Z,splice_old D m S g d (fun j => (Y j).property.1),
    ⟨n,splice_sizeFine D g (fun j => (Y j).property.2)⟩,?_⟩
  rw [gauss_eq]
  apply cut_eq g
  intro j
  have comm (j : ℕ) := cut_step (p:=p) g (v:=none) (by simp [ga]) j
  have a : plug (f.baseS p) (factor m g) (Z (j+1)) = Z j - cut p g j x :=
    (next j (Y j)).choose_spec
  have w : cut p g 0 (cut p g j x) = cut p g j x :=
    funext fun v => congrArg x (replace_twice _ _ _ _)
  rw [map_sub,cut_splice,plug_pass _ (comm j),cut_succ,cut_splice,← plug_pass _ (comm 0),
    a,map_sub,w,sub_sub_cancel]
end GLPrime.DW.Family
end
-- OddBox.Reduction
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Family
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 Rows
variable {f : Family}
open Polynomial Module
variable {p : ℕ} [hp : Fact p.Prime]
def Live (p : ℕ) (P : ℤ[X]) := P.map (Int.castRingHom (ZMod p)) ≠ 0
theorem unit_of_live {z : ℤ} (e : (z : ZMod p) ≠ 0) : ‖(z : ℂ_[p])‖ = 1 := by
  have b : ¬p ∣ z.natAbs := by
    intro t
    apply e
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd,← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
    exact t
  have u : z.natAbs ≠ 0 := fun h => b (h ▸ dvd_zero p)
  have h : ‖(z.natAbs : ℂ_[p])‖ = 1 := by
    rw [cp_pow p u,multiplicity_eq_zero_of_not_dvd b,pow_zero,inv_one]
  rcases Int.natAbs_eq z with r|r
  · exact (congrArg (fun n : ℤ => ‖(n:ℂ_[p])‖) r).trans (by rwa [Int.cast_natCast])
  exact (congrArg (fun n : ℤ => ‖(n:ℂ_[p])‖) r).trans
    (by rwa [Int.cast_neg,Int.cast_natCast,norm_neg])
theorem split_live (P : ℤ[X]) (e : Live p P) :
    ∃ Q B : ℤ[X], P = Q+C (p:ℤ)*B ∧ ‖(Q.leadingCoeff:ℂ_[p])‖ = 1 ∧
      B.natDegree ≤ P.natDegree := by
  let d := (P.map (Int.castRingHom (ZMod p))).natDegree
  let Q := ∑ i ∈ range (d+1), C (P.coeff i) * X^i
  have q (j : ℕ) : Q.coeff j = if j ≤ d then P.coeff j else 0 := by
    simp [Q,coeff_C_mul,coeff_X_pow,mul_ite,
      sum_ite_eq,sum_ite_eq',Nat.lt_succ_iff]
  have hl : ((P.coeff d:ℤ):ZMod p) ≠ 0 := by
    have b := leadingCoeff_ne_zero.mpr e
    rw [leadingCoeff,coeff_map,Int.coe_castRingHom] at b
    exact b
  have dg : Q.natDegree = d := natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr (fun j h => by rw [q,ite_eq_right (not_le.mpr h)]))
    (by rw [q,ite_eq_left le_rfl]; exact fun h => hl (by rw [h,Int.cast_zero]))
  have unit : ‖(Q.leadingCoeff:ℂ_[p])‖ = 1 := by
    rw [leadingCoeff,dg,q,ite_eq_left le_rfl]
    exact unit_of_live hl
  have dvd : C (p:ℤ) ∣ P-Q := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [coeff_sub,q]
    split
    · rw [sub_self];exact dvd_zero _
    rename_i h
    have e₁ := coeff_eq_zero_of_natDegree_lt (not_le.mp h)
      (p:=P.map (Int.castRingHom (ZMod p)))
    rw [coeff_map,Int.coe_castRingHom,ZMod.intCast_zmod_eq_zero_iff_dvd] at e₁
    rwa [sub_zero]
  by_cases a : P-Q=0
  · exact ⟨Q,0,by rw [mul_zero,add_zero,sub_eq_zero.mp a],unit,by simp⟩
  obtain ⟨B,t⟩ := dvd
  exact ⟨Q,B,by rw [← t];ring,unit,
    (natDegree_le_of_dvd (dvd_of_mul_left_eq _ t.symm) a).trans
      (natDegree_sub_le _ _ |>.trans (max_le le_rfl (dg.le.trans natDegree_map_le)))⟩
end GLPrime.DW.Family
end
end
-- OddBox.Contract
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Family
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 Rows
variable {f : Family}
open Polynomial Module
variable {p : ℕ} [hp : Fact p.Prime]
variable [Mesh p] (D : Scale p) {r n : ℕ}
def full (r : ℕ) : Meter D (f.Store p) where
  ok n x := normedFine D r n x
  zero n w := by
    rw [Pi.zero_apply,norm_zero]
    exact pow_nonneg (base_posFine _).le _
  mono e h := normed_monoFine D h le_rfl e
  plus := by
    intro k x y h t w
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h w) (t w))
  scale := by
    intro k s x c b h w
    change ‖c * x w‖ ≤ _
    rw [norm_mul,show k+s+r*mass w = s+(k+r*mass w) by omega,pow_add]
    exact mul_le_mul b (h w) (norm_nonneg _) (pow_nonneg (base_posFine D).le _)
theorem discount {l : ℕ} (a : l ≤ pitch p) :
    ‖-eighthFine D * (p:ℂ_[p])‖ * baseFine D ^ l ≤ 1 := by
  have h : ‖(p:ℂ_[p])‖ ≤ ‖D.pi‖ := by
    rw [D.norm_p]
    exact pow_le_of_le_one D.w_pos.le D.w_lt.le (by have := hp.out.two_le; omega)
  rw [norm_mul,norm_neg,mul_comm ‖eighthFine D‖,mul_assoc,← unit_pi D]
  have e : 0 < pitch p := pitch_pos _
  change ‖(p:ℂ_[p])‖ * (baseFine D * _) ≤ _
  rw [← pow_succ']
  exact mul_le_mul h (pow_le_pow_right₀ (base_largeFine D).le (by omega))
    (pow_nonneg (base_posFine D).le _) (norm_nonneg _)
theorem residual (B : ℤ[X]) (a : r*B.natDegree ≤ pitch p)
    {x : f.Store p} (b : normedFine D r n x) :
    normedFine D r n ((-eighthFine D * (p:ℂ_[p])) • plug (f.baseS p) B x) := by
  have u : (full D r).HasCost (f.baseS p) r := fun {_ _} h => normed_stepFine D h none
  have e : normedFine D r (n+r*B.natDegree) (plug (f.baseS p) B x) :=
    plug_costFine _ (full D r) u B b
  intro w
  rw [Pi.smul_apply,norm_smul]
  apply (mul_le_mul_of_nonneg_left (e w) (norm_nonneg _)).trans
  rw [Nat.add_right_comm n,Nat.add_comm _ (r*B.natDegree),pow_add,← mul_assoc]
  exact mul_le_of_le_one_left (pow_nonneg (base_posFine D).le _) (discount D a)
theorem converge (Y : ℕ → f.Store p) (v : ∀ j, normedFine D r n (Y j))
    (a : ℂ_[p]) (e : ‖a‖ < 1) :
    Summable (fun i => a^i • Y i) ∧ normedFine D r n (∑' i, a^i • Y i) := by
  let X := fun i => a^i • Y i
  have s (w : f.Addr) : Summable (fun i => X i w) := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg _) e).mul_right
      (baseFine D ^ (n+r*mass w))) (fun i => ?_)
    rw [show X i w = a^i • Y i w from rfl,norm_smul,norm_pow]
    exact mul_le_mul_of_nonneg_left (v i w) (pow_nonneg (norm_nonneg _) _)
  have b : HasSum X (fun w => ∑' i, X i w) := by
    refine tendsto_pi_nhds.mpr (fun w => ?_)
    simp only [Finset.sum_apply]
    exact (s w).hasSum
  refine ⟨b.summable,fun w => ?_⟩
  rw [b.tsum_eq]
  apply le_of_tendsto (s w).hasSum.tendsto_sum_nat.norm
  filter_upwards with l
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg (base_posFine D).le _)
  intro i _
  rw [show X i w = a^i • Y i w from rfl,norm_smul,norm_pow]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) e.le)).trans (v _ w)
end GLPrime.DW.Family
end
end
-- OddBox.Parameter
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Family
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 Rows
variable {f : Family}
open Polynomial Module
variable {p : ℕ} [hp : Fact p.Prime]
variable [Mesh p] (D : Scale p) {r n : ℕ}
omit [Mesh p] in
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem continued (P : ℤ[X]) : Continuous (plug (f.baseS p) P) := by
  have s (n : ℕ) : Continuous ((f.baseS p)^n) := by
    induction n with
    | zero => rw [pow_zero]; exact continuous_id
    | succ n ih =>
      rw [pow_succ']
      apply Continuous.comp (g:=f.baseS p) _ ih
      exact continuous_pi (fun w => continuous_apply (bump none w))
  simp only [show ⇑(plug (f.baseS p) P) =
      (fun x => ∑ j ∈ range (P.natDegree+1), P.coeff j • ((f.baseS p)^j) x)
        from funext (plug_at _ P)]
  exact continuous_finsetSum _ (fun i _ => (s i).zsmul _)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def operated (f : Family) (p : ℕ) [Fact p.Prime] (P : ℤ[X]) :
    f.Store p →L[ℂ_[p]] f.Store p := ⟨_,continued P⟩
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem telescope (Q B : ℤ[X]) {x : f.Store p} {Y : ℕ → f.Store p} (s : Summable Y)
    (h : plug (f.baseS p) Q (Y 0) = x)
    (e : ∀ j, plug (f.baseS p) Q (Y (j+1)) = -(p:ℂ_[p]) • plug (f.baseS p) B (Y j)) :
    plug (f.baseS p) (Q+C (p:ℤ)*B) (∑' j, Y j) = x := by
  have a := (s.mapL (operated f p Q)).tsum_eq_zero_add
  have b : Summable (fun j => plug (f.baseS p) B (Y j)) := s.mapL (operated f p B)
  rw [map_add,map_mul,LinearMap.add_apply,mul_apply_eq_comp,plug_C,Int.cast_natCast]
  change operated f p Q _ + (p:ℂ_[p]) • operated f p B _ = _
  rw [ContinuousLinearMap.map_tsum _ s,a,ContinuousLinearMap.map_tsum _ s]
  change plug (f.baseS p) Q (Y 0) + (∑' i, plug (f.baseS p) Q (Y (i+1))) +
    (p:ℂ_[p]) • (∑' i, plug (f.baseS p) B (Y i)) = _
  simp only [h,e]
  rw [b.tsum_const_smul,neg_smul]
  abel
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem solve_live (P : ℤ[X]) (u : Live p P) (a : r*P.natDegree ≤ pitch p)
    {x : f.Store p} (b : normedFine D r n x) :
    ∃ y : f.Store p, normedFine D r n y ∧ plug (f.baseS p) P y = x := by
  obtain ⟨Q,B,h,v,l⟩ := split_live P u
  let S := fun y : f.Store p => (-eighthFine D * (p:ℂ_[p])) • plug (f.baseS p) B y
  let State := {y : f.Store p // normedFine D r n y}
  have next (y : State) : ∃ z : State, plug (f.baseS p) Q z.val = S y.val := by
    obtain ⟨z,c,g⟩ := solve_parameterFine D Q v
      (residual D B ((Nat.mul_le_mul_left r l).trans a) y.property)
    exact ⟨⟨z,c⟩,g⟩
  obtain ⟨y,c,g⟩ := solve_parameterFine D Q v b
  let R := Nat.rec (motive:=fun _ => State) ⟨y,c⟩ (fun _ z => (next z).choose)
  let Y := fun i => (R i).val
  let d := (eighthFine D)⁻¹
  have e : ‖d‖ < 1 := by
    rw [show d = _ from rfl,norm_inv]
    exact inv_lt_one_of_one_lt₀ (base_largeFine D)
  obtain ⟨s,t⟩ := converge D Y (fun i => (R i).property) d e
  refine ⟨_,t,?_⟩
  rw [h]
  apply telescope _ _ s
  · rw [pow_zero,one_smul]
    exact g
  intro i
  have u₁ : plug (f.baseS p) Q (Y (i+1)) = S (Y i) := (next (R i)).choose_spec
  rw [map_smul,u₁,map_smul]
  unfold S
  rw [smul_smul,smul_smul,pow_succ]
  congr 1
  have hn : eighthFine D ≠ 0 := norm_pos_iff.mp (base_posFine D)
  unfold d
  field_simp
  <;> ring
end GLPrime.DW.Family
end
end
-- OddBox.Eliminate
section
noncomputable section
namespace GLPrime.DW.Family
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 Rows Polynomial Module Finset
variable {f : Family} {p : ℕ} [Fact p.Prime] [Mesh p] (D : Scale p) (m : f.G → ℕ)
  {S : Set f.V} {v : f.V} {r t : ℕ}
theorem LiftsFine.weaken (a : LiftsFine D m S v r r) (e : r ≤ t) : LiftsFine D m S v r t := by
  intro x u h
  obtain ⟨y,k,⟨n,b⟩,l⟩ := a x u h
  exact ⟨y,k,⟨n,normed_monoFine D b e le_rfl⟩,l⟩
theorem first_gaussFine (e : m f.root = 1) (u : Live p f.R) (rate : r*f.R.natDegree ≤ pitch p) :
    LiftsFine D m ∅ (ga f.root) r r := by
  apply gaussianFine D m _ _ (Set.notMem_empty _)
  intro n x _ h
  obtain ⟨y,b,g⟩ := solve_live D _ u rate h
  rw [ga_root m e]
  exact ⟨y,(old_iff D m _ _).mpr (by simp),normed_monoFine D b le_rfl (Nat.le_add_right _ _),g⟩
theorem next_gaussFine (e : m f.root = 1) (a : ga f.root ∈ S) (g : f.G) (d : ga g ∉ S)
    (u : ‖(m g : ℂ_[p])‖ = 1) : LiftsFine D m S (ga g) r r := by
  have z : (m g : ℂ_[p]) ≠ 0 := norm_ne_zero_iff.mp (u ▸ one_ne_zero)
  apply gaussianFine D m S g d
  intro n x k h
  let Q := if f.active g then f.R else (1:ℤ[X])
  have b : ∃ y ∈ old D m S, normedFine D r (n+r) y ∧ plug (f.baseS p) Q y = x := by
    unfold Q
    split
    · exact ⟨_,old_step D m S (outer_ga f.root) x k,normed_stepFine D h _,
        inverse_old D m S e a x k⟩
    rw [map_one]
    exact ⟨x,k,normed_monoFine D h le_rfl (Nat.le_add_right _ _),rfl⟩
  obtain ⟨y,w,b,t⟩ := b
  refine ⟨(m g : ℂ_[p])⁻¹ • y,(old D m S).smul_mem _ w,?_,?_⟩
  · intro w
    rw [Pi.smul_apply,norm_smul,norm_inv,u,inv_one,one_mul]
    exact b w
  rw [OGP.Dw.Family.factor,map_mul,mul_apply_eq_comp,plug_C,Int.cast_natCast,map_smul,smul_inv_smul₀ z]
  exact t
theorem eliminationFine (r t d : ℕ)
    (cost : budget f r ≤ t) (res : ∀ i, required p d (f.pair i) r r ≤ pitch p)
    (enough : pitch p ≤ d*t) (hp : 2 < p) (e : m f.root = 1)
    (u : Live p f.R) (rate : r*f.R.natDegree ≤ pitch p) (w : ∀ g, ‖(m g : ℂ_[p])‖ = 1)
    (pass : Set f.V → Prop) (start : pass ∅)
    (next : ∀ S v, v ∉ S → LiftsFine D m S v r t → pass S → pass (insert v S)) :
    pass (other f) := by
  classical
  have c : r ≤ t := (Nat.le_add_right _ _).trans cost
  let G (s : Finset f.G) : Set f.V := ga '' (s : Set f.G)
  have gin (s : Finset f.G) (g : f.G) : ga g ∈ G s ↔ g ∈ s := by simp [G,ga]
  have gg (s : Finset f.G) (d : f.root ∉ s) : pass (insert (ga f.root) (G s)) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [show G ∅ = ∅ by simp [G]]
      exact next _ _ (Set.notMem_empty _) (LiftsFine.weaken D m (first_gaussFine D m e u rate) c) start
    | @insert g s h ih =>
      have b : ga g ∉ insert (ga f.root) (G s) := by
        simp only [Set.mem_insert_iff,gin]
        exact not_or.mpr ⟨fun k => d (mem_insert.mpr (Or.inl
          (show g=f.root by simpa [ga] using k).symm)),h⟩
      have q : G (insert g s) = insert (ga g) (G s) := by simp [G]
      rw [q,Set.insert_comm]
      exact next _ _ b (LiftsFine.weaken D m
        (next_gaussFine D m e (Set.mem_insert _ _) g b (w g)) c)
        (ih (fun l => d (mem_insert_of_mem l)))
  have baseFine : pass (G univ) := by
    have h := gg (univ.erase f.root) (notMem_erase _ _)
    have q : insert (ga f.root) (G (univ.erase f.root)) = G univ := by
      rw [show insert (ga f.root) (G (univ.erase f.root)) =
          G (insert f.root (univ.erase f.root)) by simp only [G,coe_insert,Set.image_insert_eq],insert_erase (mem_univ _)]
    rwa [q] at h
  let T (s : Finset f.I) : Set f.V :=
    G univ ∪ {v | ∃ i ∈ s, ∃ t, v = ax i t}
  have turn (s : Finset f.I) : pass (T s) := by
    induction s using Finset.induction_on with
    | empty => simpa [T] using baseFine
    | @insert i s h ih =>
      have b : ∀ t, ax i t ∉ T s := by simp [T,G,ax,ga,h]
      have p₀ : ga f.root ∈ T s := Or.inl ((gin _ _).mpr (mem_univ _))
      have g := next _ _ (b true) (pair_uFine D m (T s) i b hp ((price_fits _).trans cost)) ih
      have v : ax i false ∉ insert (ax i true) (T s) :=
        fun j => b false ((Set.mem_insert_iff.mp j).resolve_left (by simp [ax]))
      have d : T (insert i s) = insert (ax i false) (insert (ax i true) (T s)) := by
        ext u
        simp only [T,Set.mem_union,Set.mem_ofPred_eq,mem_insert,Set.mem_insert_iff,
          Bool.exists_bool,or_and_right,exists_or,exists_eq_left]
        rw [or_left_comm,or_assoc]
      rw [d]
      exact next _ _ v (pair_yFine D m _ i b hp e p₀ (res i) enough ((price_fits _).trans cost)) g
  have eq : other f = T univ := by
    ext x
    rcases x with _|g|⟨i,t⟩
    · simp [other,T,G,ax,ga]
    · simp [other,T,G,ax,ga]
    cases t <;> simp [other,T,G,ax,ga]
  rw [eq]
  exact turn _
end GLPrime.DW.Family
end
-- Gentle.Survey
section
section
noncomputable section
namespace R45
open R44 Finset Filter Topology
variable {p q : ℕ} [Mesh p] {V J : Type} [Fintype J]
variable {E : Region V} {ν : J → V → ℕ}
variable [Fintype V] {r : V → ℕ}
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
structure ChartFine (p : ℕ) (E : Region V) (ν : J → V → ℕ) [Mesh p] where
  r : V → ℕ
  positive : ∀ i, 0 < r i
  step : Stays E ν p
  price : ∀ j, load r (ν j) ≤ p*(24*pitch p)
  large : 2 ≤ p
  bonus : Key E → ℕ := fun _ => 0
  cap : ℕ := 0
  bounded : ∀ x, bonus x ≤ cap := by intro x;exact Nat.zero_le _
namespace ChartFine
variable (C : ChartFine p E ν)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def charge (x : Key E) := degree C.r x + C.bonus x
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def table : LayoutFine p (Key E) J where
  flow := paths (E:=E) C.step (by have := C.large;omega)
  w := C.charge
  finite := by
    intro n
    obtain ⟨s,h⟩ := degree_proper E C.positive n
    exact ⟨s,fun x hx => h x ((Nat.le_add_right _ (C.bonus x)).trans hx)⟩
  cap := C.cap
  cost := by
    intro a x y h
    have t := C.large
    rw [path_one] at h
    have l := (h.2.level_bound C.r).trans (Nat.add_le_add_left (low_load C.price a) _)
    rw [Nat.mul_assoc p] at l
    have u := numeric t l
    have g := Nat.le_mul_of_pos_left (order a) (pitch_pos p)
    have d := C.bounded y
    simp only [charge,degree]
    rw [Nat.mul_assoc 25]
    rw [Nat.mul_assoc 24] at u
    omega
variable [hp : Fact p.Prime] (D : R40.PAdic.Scale p)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def packet := layoutFine D C.table C.large
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def space := (C.packet D).S.U
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem norm_space (x : Key E) : ‖(C.space D).val x‖ = baseFine D ^ C.charge x :=
  (C.packet D).S.norm x
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem first (k : J → ℕ) (x y : Key E) :
    ((C.packet D).flow.rule 1 k).hit x y ↔ x.face=y.face ∧ Step ν p k x.pos y.pos :=
  path_one (E:=E) C.step hp.out.pos k x y
end ChartFine
end R45
end
end
section
noncomputable section
namespace R45
open R44 Finset Filter Topology
variable {p q : ℕ} [Mesh p] {V J : Type} [Fintype J]
variable [Fintype V] (tor : V → Bool) (ν : J → V → ℕ)
open R40.PAdic R41
variable [Fact p.Prime] {F : Type} [Field F] [Fintype F] [DecidableEq F] (L : Lift p F)
variable {m d : ℕ}
variable [DecidableEq V]
variable (D : Scale p)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem pool_eqFine [DecidableEq J] {I : Type} (G : LayoutFine p I J) (large : 2 ≤ p)
    (h : Fintype.card F=p^m) (d : ℕ) :
    (layoutFine D G large).pool (count tor ν ℂ_[p] (p^m)) m d =
      ∑ x : V → F, allowedValue tor ℂ_[p] x *
        D.box L m d (fun j => monomial (ν j) x) := by
  rw [convert_poolFine,← h]
  simp only [eval_count tor ν L,D.box_expand,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro k _
  rw [mul_left_comm]
end R45
end
end
section
noncomputable section
namespace R45
open R44 Finset Filter Topology
variable {p q : ℕ} [Mesh p] {V J : Type} [Fintype J]
variable {E : Region V} {ν : J → V → ℕ}
variable [Fintype V] {r : V → ℕ}
open R40.PAdic R42
variable [hp : Fact p.Prime] (C : ChartFine p E ν) (D : Scale p)
namespace ChartFine
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def frob := adjust p E * (C.packet D).total
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem tight : Tight (C.frob D) :=
  adjusted.tight (fun _ => toll_le _) (C.packet D).tight
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem approx : Approx (C.frob D) := (C.tight D).outer.approx
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem commute : Commute (parity p E) (C.frob D) := by
  have y : Commute (parity p E) (adjust p E) := by
    apply op_ext
    intro x i
    rw [mul_apply_eq_comp,mul_apply_eq_comp,signed,adjusted,adjusted,signed]
    simp only [Equiv.refl_apply]
    rw [mul_left_comm]
  apply y.mul_right
  let f := C.packet D
  have t (a) := ((f.spec a).1.comm signed
    (fun i j h => congrArg (sign ℂ_[p]) (((C.first D a i j).mp h).1)))
  exact Commute.tsum_right (f:=f.part) (parity p E) t
end ChartFine
end R45
end
end
section
noncomputable section
namespace R45
open R44 Finset Filter Topology
variable {p q : ℕ} [Mesh p] {V J : Type} [Fintype J]
variable {E : Region V} {ν : J → V → ℕ}
variable [Fintype V] {r : V → ℕ}
open R40.PAdic R42
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem eig_finiteFine [hp : Fact p.Prime] (C : ChartFine p E ν) (D : Scale p)
    {z : ℂ_[p]} (hz : z ≠ 0) :
    FiniteDimensional ℂ_[p] ((lin (C.frob D)).maxGenEigenspace z) := by
  have := box_ultra (K:=ℂ_[p]) (I:=Key E)
  exact (C.approx D).local_finite hz
end R45
end
end
section
noncomputable section
namespace R45
open R44 Finset Filter Topology
variable {p q : ℕ} [Mesh p] {V J : Type} [Fintype J]
variable [Fintype V] (tor : V → Bool) (ν : J → V → ℕ)
open R40.PAdic R41
variable [Fact p.Prime] {F : Type} [Field F] [Fintype F] [DecidableEq F] (L : Lift p F)
variable {m d : ℕ}
variable [DecidableEq V] [Algebra (ZMod p) F] (D : Scale p)
include L in
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem full_limitFine [DecidableEq J] {I : Type} (G : LayoutFine p I J) (large : 2 ≤ p)
    (h : Fintype.card F=p^m) (e : Module.finrank (ZMod p) F = m) :
    Tendsto ((layoutFine D G large).pool (count tor ν ℂ_[p] (p^m)) m) atTop
      (𝓝 (finiteSum tor ν (D.unity_primitiveFine large) F)) := by
  have a : Nat.card F=p^m := by rw [← Fintype.card_eq_nat_card,h]
  apply Tendsto.congr (fun d => (pool_eqFine tor ν L D G large h d).symm)
  exact tendsto_finsetSum _ fun x _ =>
    (D.box_limFine large L e a (fun j => monomial (ν j) x)).const_mul _
end R45
end
end
section
noncomputable section
namespace R45
open R44 Finset Filter Topology
variable {p q : ℕ} [Mesh p] {V J : Type} [Fintype J]
variable [Fintype V] [DecidableEq V] {tor : V → Bool} {ν : J → V → ℕ}
open R40.PAdic R41 R42
variable [hp : Fact p.Prime] (C : ChartFine p (allowable tor) ν) (D : Scale p)
namespace ChartFine
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem traced (m : ℕ) (hm : 0 < m) {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod p) F] (L : Lift p F)
    (h : Fintype.card F=p^m) (e : Module.finrank (ZMod p) F=m) :
    Traced (parity p (allowable tor) * C.frob D ^ m)
      (finiteSum tor ν (D.unity_primitiveFine C.large) F) := by
  classical
  have a : 1 < p^m := one_lt_pow₀ hp.out.one_lt hm.ne'
  apply (C.packet D).traced hm signed (fun _ => sign_le _ _) (fun _ => rfl)
    adjusted (fun _ => toll_le _) _ _ (full_limitFine tor ν L D C.table C.large h e)
  · intro k i j y
    rw [((C.first D k i j).mp y).1]
  intro k
  simp only [Equiv.refl_apply,combine]
  exact selected tor ν _ (pow_pos hp.out.pos m) a k
end ChartFine
end R45
end
end
-- Gentle.Differ
section
section
noncomputable section
namespace R46
open R44 R45 R40.PAdic Finset Filter Topology
variable {p k d : ℕ}
variable {V J : Type} [Fintype J] (E : Region V) (ν : J → V → ℕ)
variable {E ν} [Fintype V] [hp : Fact p.Prime] [Mesh p] (C : ChartFine p E ν) (D : Scale p)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem rule_oneFine (a : J → ℕ) :
    (C.packet D).flow.rule 1 a=jump E ν hp.out.pos a := by
  simp only [ChartFine.packet,layoutFine,ChartFine.table,paths,pow_one]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem has_readFine (x : Box ℂ_[p] (Key E)) (i : Key E) :
    HasSum (fun a => piece D a * pick E ν hp.out.pos a ((C.space D).get x) i)
      ((C.space D).get ((C.packet D).total x) i) := by
  have h := (C.packet D).read_sum x i
  simp only [rule_oneFine] at h
  exact h
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem raw_limitFine [DecidableEq J] (x : Box ℂ_[p] (Key E)) (i : Key E) :
    Tendsto (fun d => rawCut (ν:=ν) D d ((C.space D).get x) i) atTop
      (𝓝 ((C.space D).get ((C.packet D).total x) i)) := by
  apply ((has_readFine C D x i).comp rect_limit).congr'
  exact Eventually.of_forall fun d => rect_sum _ d
end R46
end
end
section
noncomputable section
namespace R47
open R44 R45 R46 R40.PAdic Finset Filter Topology
variable {p : ℕ} {J V : Type} {E : Region V} {ν : J → V → ℕ}
variable [Fintype J] [Fintype V] [hp : Fact p.Prime] [Mesh p]
    (C : ChartFine p E ν) (D : Scale p) (i : V)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem tap_existsFine (g : Key E → V → Bool) (w : V → ℕ) {a : Key E → ℂ_[p]} {A : ℝ}
    (h : 0 ≤ A) (e : ∀ v, ‖a v‖ ≤ A) :
    ∃ T : Op ℂ_[p] (Key E), ‖T‖ ≤ A*baseFine D^(load C.r w+C.cap) ∧
      ∀ x v, (C.space D).get (T x) v =
        a v * read ((C.space D).get x) (g v) (shove v.pos w) := by
  have b := base_posFine D
  apply field_move (C.space D) (C.space D) g (fun v => shove v.pos w) (by positivity)
  intro v y _ l
  rw [ChartFine.norm_space,ChartFine.norm_space,ChartFine.charge,ChartFine.charge,degree,degree,l,mul_left_comm,← pow_add]
  exact mul_le_mul (e v) (pow_le_pow_right₀ (base_largeFine D).le (by
    have l := shove_bound C.r v.pos w
    have r := C.bounded y
    omega))
    (by positivity) h
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def tapFine (g : Key E → V → Bool) (w : V → ℕ) {a : Key E → ℂ_[p]} {A : ℝ}
    (h : 0 ≤ A) (e : ∀ v, ‖a v‖ ≤ A) := (tap_existsFine C D g w h e).choose
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem tap_getFine (g : Key E → V → Bool) (w : V → ℕ) {a : Key E → ℂ_[p]} {A : ℝ}
    (h : 0 ≤ A) (e : ∀ v, ‖a v‖ ≤ A) (x : Box ℂ_[p] (Key E)) (v : Key E) :
    (C.space D).get (tapFine C D g w h e x) v =
      a v * read ((C.space D).get x) (g v) (shove v.pos w) :=
  (tap_existsFine C D g w h e).choose_spec.2 x v
end R47
end
end
section
noncomputable section
namespace R47
open R44 R45 R46 R40.PAdic Finset Filter Topology
variable {p : ℕ} {J V : Type} [DecidableEq V] {E : Region V} {ν : J → V → ℕ}
variable [Fintype J] [Fintype V] [hp : Fact p.Prime] [Mesh p]
    (C : ChartFine p E ν) (D : Scale p) (i : V)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def verticalFine := tapFine C D (raised i) (fun _ => 0) (a:=fun v => (v.pos i : ℂ_[p]))
  zero_le_one (fun _ => IsUltrametricDist.norm_intCast_le_one _ _)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def toeFine (j : J) := tapFine C D (raised i) (ν j) (a:=fun _ => D.pi*(ν j i:ℂ_[p]))
  (norm_nonneg _) (fun _ => le_refl _)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def fullOpFine := verticalFine C D i + ∑ j, toeFine C D i j
variable (x : Box ℂ_[p] (Key E)) (v : Key E)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem vertical_getFine :
    (C.space D).get (verticalFine C D i x) v =
      (v.pos i : ℂ_[p])*read ((C.space D).get x) (raised i v) v.pos := by
  have h : shove v.pos (fun _ => 0)=v.pos := by funext j;simp [shove]
  rw [verticalFine,tap_getFine,h]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem toe_getFine (j : J) :
    (C.space D).get (toeFine C D i j x) v =
      leg ν i D.pi j (read ((C.space D).get x) (raised i v)) v.pos := by
  rw [toeFine,tap_getFine]
  rfl
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem full_getFine :
    (C.space D).get (fullOpFine C D i x) v =
      direct ν i D.pi (read ((C.space D).get x) (raised i v)) v.pos := by
  have r : (C.space D).get ((∑ j, toeFine C D i j) x) v =
      ∑ j, (C.space D).get (toeFine C D i j x) v := by
    change (C.space D).read v _ = ∑ j, (C.space D).read v _
    rw [sum_apply,map_sum]
  rw [fullOpFine,add_apply,Weight.get_add,vertical_getFine,r,direct]
  simp only [toe_getFine]
end R47
end
end
section
noncomputable section
namespace R47
open R44 R45 R46 R40.PAdic Finset Filter Topology
variable {p : ℕ} {J V : Type} {E : Region V} {ν : J → V → ℕ}
variable {K : Type} [NontriviallyNormedField K]
variable [DecidableEq V]
variable [Fintype J] [Fintype V] [hp : Fact p.Prime] [Mesh p]
    (C : ChartFine p E ν) (D : Scale p) (i : V)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def diffFine := sectionOp ℂ_[p] E (fun f => f i=false) * fullOpFine C D i
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem diff_getFine (x : Box ℂ_[p] (Key E)) (v : Key E) :
    (C.space D).get (diffFine C D i x) v =
      if v.face i then 0 else direct ν i D.pi (read ((C.space D).get x) (raised i v)) v.pos := by
  rw [diffFine,mul_apply_eq_comp,section_read,full_getFine]
  cases e : v.face i <;> simp
end R47
end
end
section
noncomputable section
namespace R47
open R44 R45 R46 R40.PAdic Finset Filter Topology
variable {p : ℕ} {J V : Type} [DecidableEq V] {E : Region V} {ν : J → V → ℕ}
variable [Fintype J] [Fintype V] [hp : Fact p.Prime] [Mesh p]
    (C : ChartFine p E ν) (D : Scale p) (i : V)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem diff_changeFine (s : Ready E ν) (x : Box ℂ_[p] (Key E)) (v : Key E)
    (G : (V → ℤ) → ℂ_[p]) (e : ∀ y (h : E (raised i v) y),
      (C.space D).get x ⟨raised i v,y,h⟩=G y) :
    (C.space D).get (diffFine C D i x) v =
      if v.face i then 0 else direct ν i D.pi G v.pos := by
  rw [diff_getFine,change_direct i s D.pi _ v G e]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem twiceFine (s : Ready E ν) (j : V) (x : Box ℂ_[p] (Key E)) (v : Key E) :
    (C.space D).get (diffFine C D i (diffFine C D j x)) v =
      if v.face i then 0 else if raised i v j then 0 else direct ν i D.pi
        (direct ν j D.pi (read ((C.space D).get x) (setAt j true (raised i v)))) v.pos := by
  by_cases e : raised i v j=true
  · rw [diff_changeFine C D i s _ _ (fun _ => 0) (by
      intro y b
      rw [diff_getFine,ite_eq_left e]),ite_eq_left e]
    simp [direct,leg]
  rw [ite_eq_right e]
  apply diff_changeFine _ _ _ s
  intro y _
  rw [diff_getFine,ite_eq_right e]
  rfl
end R47
end
end
section
noncomputable section
namespace R47
open R44 R45 R46 R40.PAdic Finset Filter Topology
variable {p : ℕ} {J V : Type} [DecidableEq V] {E : Region V} {ν : J → V → ℕ}
variable [Fintype J] [Fintype V] [hp : Fact p.Prime] [Mesh p]
    (C : ChartFine p E ν) (D : Scale p) (i : V)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem diff_swapFine (s : Ready E ν) (j : V) :
    Commute (diffFine C D i) (diffFine C D j) := by
  by_cases b : i=j
  · rw [b]
  apply op_ext
  intro x v
  apply mul_left_cancel₀ ((C.space D).nz v)
  change (C.space D).get _ v=(C.space D).get _ v
  rw [mul_apply_eq_comp,mul_apply_eq_comp,twiceFine C D i s,twiceFine C D j s]
  simp only [raised,set_else b,set_else (Ne.symm b),set_swap b]
  cases v.face i <;> cases v.face j <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  exact mixed_swap _ _ _ _ _ _
end R47
end
end
section
noncomputable section
namespace R47
open R44 R45 R46 R40.PAdic Finset Filter Topology
variable {p : ℕ} {J V : Type} {E : Region V} {ν : J → V → ℕ}
variable [Fintype J] [Fintype V] [hp : Fact p.Prime] [Mesh p]
    (C : ChartFine p E ν) (D : Scale p) (i : V)
variable {f : V → Bool} {u : V → ℤ}
    (x : Box ℂ_[p] (Key E))
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem walk_sumFine (e : E f u) (F : (V → ℤ) → ℂ_[p])
    (b : ∀ y (t : E f y), F y=(C.space D).get x ⟨f,y,t⟩) :
    HasSum (walk ν D u F) ((C.space D).get ((C.packet D).total x) ⟨f,u,e⟩) := by
  convert has_readFine C D x ⟨f,u,e⟩ using 1
  funext a
  rw [walk,← scan_pick (E:=E) hp.out.pos C.step]
  change piece D a*scan ν hp.out.pos a u F=piece D a*scan ν hp.out.pos a u (read ((C.space D).get x) f)
  apply congrArg (piece D a * ·)
  by_cases t : ∃ v, Step ν p a u v
  · obtain ⟨v,h⟩ := t
    rw [scan_hit _ h,scan_hit _ h,read_valid _ (C.step e h)]
    exact b v _
  rw [scan_nil _ t,scan_nil _ t]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem walk_weightFine (c : ℂ_[p]) (e : c ≠ 0 → E f u) :
    HasSum (fun a => c*walk ν D u (read ((C.space D).get x) f) a)
      (c * read ((C.space D).get ((C.packet D).total x)) f u) := by
  by_cases t : c=0
  · simp only [t,zero_mul]
    exact hasSum_zero
  rw [read_valid _ (e t)]
  exact (walk_sumFine C D x (e t) _ (fun _ h => read_valid _ h)).mul_left _
end R47
end
end
section
noncomputable section
namespace R47
open R44 R45 R46 R40.PAdic Finset Filter Topology
variable {p : ℕ} {J V : Type} [DecidableEq V] {E : Region V} {ν : J → V → ℕ}
variable [Fintype J] [Fintype V] [hp : Fact p.Prime] [Mesh p]
    (C : ChartFine p E ν) (D : Scale p) (i : V)
variable (s : Ready E ν) (x : Box ℂ_[p] (Key E)) (v : Key E)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem leg_sumFine (j : J) :
    Summable (walk ν D v.pos (leg ν i D.pi j (read ((C.space D).get x) (raised i v)))) := by
  exact (walk_sumFine C D (toeFine C D i j x) v.valid _
    (fun y hy => (toe_getFine C D i x ⟨v.face,y,hy⟩ j).symm)).summable
include s in
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem full_linkFine :
    (C.space D).get (fullOpFine C D i ((C.packet D).total x)) v =
    (p:ℂ_[p])*(C.space D).get ((C.packet D).total (fullOpFine C D i x)) v := by
  rw [full_getFine]
  apply combine_walk ν D i v.pos (read ((C.space D).get x) (raised i v))
  · exact walk_weightFine C D x _ (fun a =>
      s.keep i v.valid fun e => a (by rw [e,Int.cast_zero]))
  · intro j
    exact walk_weightFine C D x _ fun a =>
      s.grow i j v.valid fun e => a (by rw [e,Nat.cast_zero,mul_zero])
  · exact leg_sumFine C D i x v
  exact walk_sumFine C D (fullOpFine C D i x) v.valid _
    (fun y hy => (full_getFine C D i x ⟨v.face,y,hy⟩).symm)
end R47
end
end
section
noncomputable section
namespace R47
open R44 R45 R46 R40.PAdic Finset Filter Topology
variable {p : ℕ} {J V : Type} {E : Region V} {ν : J → V → ℕ}
variable [Fintype J] [Fintype V] [hp : Fact p.Prime] [Mesh p]
    (C : ChartFine p E ν) (D : Scale p) (i : V)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem pull_totalFine {T : Op ℂ_[p] (Key E)} {c : (V → Bool) → ℂ_[p]}
    (e : Pull T (Equiv.refl _) (fun x => c x.face)) :
    Commute T (C.packet D).total := by
  let f := C.packet D
  have t (a) := ((f.spec a).1.comm e
    (fun i j h => congrArg c (((C.first D a i j).mp h).1)))
  exact Commute.tsum_right (f:=f.part) T t
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem section_totalFine (b : (V → Bool) → Prop) :
    Commute (sectionOp ℂ_[p] E b) (C.packet D).total := by
  classical
  exact pull_totalFine C D (c:=fun f => if b f then 1 else 0) (section_pull _ _ _)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem section_frobFine (b : (V → Bool) → Prop) :
    Commute (sectionOp ℂ_[p] E b) (C.frob D) := by
  have y : Commute (sectionOp ℂ_[p] E b) (adjust p E) := by
    apply op_ext
    intro x i
    rw [mul_apply_eq_comp,mul_apply_eq_comp,section_get,adjusted,adjusted,Equiv.refl_apply,
      section_get,mul_ite,mul_zero]
  exact y.mul_right (section_totalFine C D _)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem read_adjustFine (x : Box ℂ_[p] (Key E)) (f : V → Bool) (u : V → ℤ) :
    read ((C.space D).get (adjust p E x)) f u =
      toll ℂ_[p] p f * read ((C.space D).get x) f u := by
  unfold read
  split
  · exact adjusted.read (C.space D) (fun _ => rfl) _ _
  rw [mul_zero]
end R47
end
end
section
noncomputable section
namespace R47
open R44 R45 R46 R40.PAdic Finset Filter Topology
variable {p : ℕ} {J V : Type} [DecidableEq V] {E : Region V} {ν : J → V → ℕ}
variable [Fintype J] [Fintype V] [hp : Fact p.Prime] [Mesh p]
    (C : ChartFine p E ν) (D : Scale p) (i : V)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem full_adjustFine (x : Box ℂ_[p] (Key E)) (v : Key E) :
    (C.space D).get (fullOpFine C D i (adjust p E x)) v =
      toll ℂ_[p] p (raised i v)*(C.space D).get (fullOpFine C D i x) v := by
  rw [full_getFine,full_getFine,direct,direct,mul_add,Finset.mul_sum]
  congr 1
  · rw [read_adjustFine,mul_left_comm]
  apply sum_congr rfl
  intro j _
  rw [leg,leg,read_adjustFine,mul_left_comm]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem diff_totalFine (x : Box ℂ_[p] (Key E)) (v : Key E) :
    (C.space D).get ((C.packet D).total (diffFine C D i x)) v =
      if v.face i then 0 else (C.space D).get ((C.packet D).total (fullOpFine C D i x)) v := by
  rw [diffFine,mul_apply_eq_comp,← mul_apply_eq_comp,← (section_totalFine C D _).eq,
    mul_apply_eq_comp,section_read]
  cases v.face i <;> simp
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem diff_linkFine (s : Ready E ν) : Commute (diffFine C D i) (C.frob D) := by
  apply op_ext
  intro x v
  apply mul_left_cancel₀ ((C.space D).nz v)
  change (C.space D).get _ v = (C.space D).get _ v
  rw [mul_apply_eq_comp,mul_apply_eq_comp,ChartFine.frob,mul_apply_eq_comp,mul_apply_eq_comp,
    adjusted.read _ (fun _ => rfl),Equiv.refl_apply,diff_totalFine]
  conv_lhs => rw [diffFine,mul_apply_eq_comp,section_read,full_adjustFine,full_linkFine C D i s]
  cases b : v.face i
  · simp only [toll_raised i v b,Bool.false_eq_true,ite_true,ite_false]
    ring
  simp
end R47
end
end
section
noncomputable section
namespace R46
open R44 R45 R40.PAdic Finset Filter Topology
variable {p k d : ℕ}
variable [hp : Fact p.Prime] [Mesh p] (h : 1344 ≤ p) (D : Scale p)
end R46
end
end
section
noncomputable section
namespace R48
open R44 R45 R46 R47 R40.PAdic Finset Filter Topology
variable {p : ℕ} {J V : Type} [DecidableEq V] {E : Region V} {ν : J → V → ℕ}
variable [Fintype J] [Fintype V] [hp : Fact p.Prime] [Mesh p]
    (C : ChartFine p E ν) (D : Scale p) (i : V)
variable (x : Box ℂ_[p] (Key E))
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def CycleFine := High x ∧ ∀ i, diffFine C D i x=0
omit [DecidableEq V] in
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem high_getFine {x : Box ℂ_[p] (Key E)} (a : High x) (v : Key E) (e : v.face i=false) :
    (C.space D).get x v=0 := by rw [Weight.get,a _ _ e,mul_zero]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem diff_nullFine {x : Box ℂ_[p] (Key E)} :
    diffFine C D i x = 0 ↔
      ∀ v : Key E, v.face i=false →
        direct ν i D.pi (read ((C.space D).get x) (raised i v)) v.pos=0 := by
  constructor
  · intro h v e
    have y := diff_getFine C D i x v
    rw [h,Weight.get_zero,e] at y
    exact y.symm
  intro h
  apply (C.space D).ext
  intro v
  rw [Weight.get_zero,diff_getFine]
  cases a : v.face i
  · exact h v a
  rfl
end R48
end
end
section
noncomputable section
namespace R49
open R44 Finset Filter Topology
open R45 R46 R47 R48 R40.PAdic
variable {p : ℕ} {J V : Type} [DecidableEq V] {E : Region V} {ν : J → V → ℕ}
variable [Fintype J] [Fintype V] [hp : Fact p.Prime] [Mesh p]
    (C : ChartFine p E ν) (D : Scale p) (i : V)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem diff_witnessFine (x : Box ℂ_[p] (Key E)) (v : Key E)
    (e : diffFine C D i x v≠0) :
    v.face i=false ∧ ∃ w, x w≠0 ∧ w.face=raised i v ∧
      (w.pos=v.pos ∨ ∃ j, ν j i ≠ 0 ∧ w.pos=shove v.pos (ν j)) := by
  have l := mt (row_zero (C.space D) _ _).mp e
  rw [diff_getFine] at l
  cases t : v.face i
  case true => exact (l (by rw [t];rfl)).elim
  refine ⟨rfl,?_⟩
  simp only [t,Bool.false_eq_true,ite_false,direct] at l
  by_contra m
  apply l
  have b : read ((C.space D).get x) (raised i v) v.pos = 0 := by
    by_contra h
    obtain ⟨w,y,r,a⟩ := read_witness _ _ h
    exact m ⟨w,y,r,Or.inl a⟩
  rw [b,mul_zero,zero_add]
  apply sum_eq_zero
  intro j _
  rw [leg]
  by_cases h : ν j i=0
  · rw [h,Nat.cast_zero,mul_zero,zero_mul]
  apply mul_eq_zero_of_right
  by_contra g
  obtain ⟨w,y,r,a⟩ := read_witness _ _ g
  exact m ⟨w,y,r,Or.inr ⟨j,h,a⟩⟩
end R49
end
end
end
-- Gentle.Index
section
section
noncomputable section
namespace R51
open Module Module.End Finset
open R44 R45 R46 R47 R48 R49 R40.PAdic Finset Filter Topology R50
variable {p : ℕ} {J V : Type} [DecidableEq V] {E : Region V} {ν : J → V → ℕ}
variable [Fintype J] [Fintype V] [hp : Fact p.Prime] [Mesh p]
    (C : ChartFine p E ν) (D : Scale p) (i : V)
variable (z : ℂ_[p]) (S : Set V) {x : Box ℂ_[p] (Key E)}
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
abbrev carrierFine (F : Faces V) : Submodule ℂ_[p] (Box ℂ_[p] (Key E)) :=
  Root (C.frob D) z ⊓ Stay S (R47.diffFine C D) F
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem carriedFine (F : Faces V) :
    x∈carrierFine C D z S F ↔ x∈Root (C.frob D) z ∧ Marked F x ∧ ∀ i∈S, R47.diffFine C D i x=0 := by
  rw [carrierFine,Submodule.mem_inf,stay_iff]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem finite_carrierFine (hz : z≠0) (F : Faces V) : FiniteDimensional ℂ_[p] (carrierFine C D z S F) := by
  have := eig_finiteFine C D hz
  have b : carrierFine C D z S F ≤ Root (C.frob D) z := inf_le_left
  exact FiniteDimensional.of_injective (Submodule.inclusion b) (Submodule.inclusion_injective b)
omit [DecidableEq V] in
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem carried_byFine {A : Op ℂ_[p] (Key E)} (a : Commute A (C.frob D))
    (e : x∈Root (C.frob D) z) : A x∈Root (C.frob D) z :=
  mapsTo_maxGenEigenspace_of_comm (R42.Green.lift_comm a).symm z e
end R51
end
end
section
noncomputable section
namespace R51
open Module Module.End Finset
open R44 R45 R46 R47 R48 R49 R40.PAdic Finset Filter Topology R50
variable {p : ℕ} {J V : Type} [DecidableEq V] {E : Region V} {ν : J → V → ℕ}
variable [Fintype J] [Fintype V] [hp : Fact p.Prime] [Mesh p]
    (C : ChartFine p E ν) (D : Scale p) (i : V)
variable (z : ℂ_[p]) (S : Set V) {x : Box ℂ_[p] (Key E)}
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def OntoFine (C : ChartFine p E ν) (D : Scale p) (z : ℂ_[p]) (S : Set V) (i : V) :=
  ∀ y∈carrierFine C D z S (lowOn S i), ∃ x∈carrierFine C D z S (highOn S i), R47.diffFine C D i x = y
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem higher_iffFine :
    x∈carrierFine C D z (insert i S) (allOn (insert i S)) ↔
      x∈carrierFine C D z S (highOn S i) ∧ R47.diffFine C D i x=0 := by
  simp only [carriedFine,Marked,← high_insert i S,Set.forall_mem_insert]
  tauto
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem d_shortFine (b : Ready E ν) (e : i∉S) (m : OntoFine C D z S i) :
    Short (carrierFine C D z S (highOn S i)) (carrierFine C D z S (lowOn S i))
      (carrierFine C D z (insert i S) (allOn (insert i S))) (R47.diffFine C D i).toLinearMap := by
  refine ⟨?_,m,fun x => higher_iffFine _ _ _ _ _⟩
  intro x a
  rw [carriedFine] at a ⊢
  refine ⟨carried_byFine C D z (diff_linkFine C D i b) a.1,?_,?_⟩
  · intro v t
    obtain ⟨r,w,l,h,_⟩ := diff_witnessFine C D i x v t
    have g := a.2.1 w l
    rw [h] at g
    exact (low_add _ _ e _).mpr ⟨r,g⟩
  intro j t
  change R47.diffFine C D j (R47.diffFine C D i x)=0
  rw [← mul_apply_eq_comp,(diff_swapFine _ _ _ b i).eq,mul_apply_eq_comp,a.2.2 j t,map_zero]
end R51
end
end
section
noncomputable section
namespace R51
open Module Module.End Finset
open R44 R45 R46 R47 R48 R49 R40.PAdic Finset Filter Topology R50
variable {p : ℕ} {J V : Type} [DecidableEq V] {E : Region V} {ν : J → V → ℕ}
variable [Fintype J] [Fintype V] [hp : Fact p.Prime] [Mesh p]
    (C : ChartFine p E ν) (D : Scale p) (i : V)
variable {A : Op ℂ_[p] (Key E)}
    {r : (V → Bool) → ℂ_[p]} (a : Pull A (Equiv.refl _) (fun v => r v.face))
    (x : Box ℂ_[p] (Key E))
include a in
omit [DecidableEq V] in
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem read_pullFine (f : V → Bool) (u : V → ℤ) :
    read ((C.space D).get (A x)) f u = r f * read ((C.space D).get x) f u := by
  unfold R47.read
  split
  · exact a.read (C.space D) (fun _ => rfl) _ _
  rw [mul_zero]
include a in
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem diff_pullFine (v : Key E) :
    (C.space D).get (R47.diffFine C D i (A x)) v =
      r (raised i v)*(C.space D).get (R47.diffFine C D i x) v := by
  rw [diff_getFine,diff_getFine]
  split
  · rw [mul_zero]
  rw [direct,direct,mul_add,Finset.mul_sum]
  congr 1
  · rw [read_pullFine _ _ a,mul_left_comm]
  apply sum_congr rfl
  intro j _
  rw [leg,leg,read_pullFine _ _ a,mul_left_comm]
include a in
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem diff_killedFine (e : R47.diffFine C D i x=0) : R47.diffFine C D i (A x)=0 := by
  apply (C.space D).ext
  intro v
  rw [diff_pullFine _ _ _ a,e,Weight.get_zero,mul_zero]
end R51
end
end
section
noncomputable section
namespace R51
open Module Module.End Finset
open R44 R45 R46 R47 R48 R49 R40.PAdic Finset Filter Topology R50
variable {p : ℕ} {J V : Type} [DecidableEq V] {E : Region V} {ν : J → V → ℕ}
variable [Fintype J] [Fintype V] [hp : Fact p.Prime] [Mesh p]
    (C : ChartFine p E ν) (D : Scale p) (i : V)
variable (z : ℂ_[p]) (S : Set V) {x : Box ℂ_[p] (Key E)}
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem p_shortFine :
    Short (carrierFine C D z S (allOn S)) (carrierFine C D z S (lowOn S i))
      (carrierFine C D z S (highOn S i)) (splitLow ℂ_[p] E i).toLinearMap := by
  classical
  constructor
  · intro y a
    rw [carriedFine] at a ⊢
    refine ⟨carried_byFine C D z (A:=splitLow ℂ_[p] E i) (section_frobFine C D (fun f => f i=false)) a.1,?_,?_⟩
    · intro v t
      change splitLow ℂ_[p] E i y v≠0 at t
      rw [low_proj] at t
      split at t
      · exact (t rfl).elim
      next b => exact ⟨a.2.1 v t,Bool.eq_false_iff.mpr b⟩
    intro j t
    exact diff_killedFine C D j (A:=splitLow ℂ_[p] E i) (r:=fun f => @ite ℂ_[p] (f i=false) (Classical.propDecidable _) 1 0)
      (section_pull ℂ_[p] E (fun f => f i=false)) y (a.2.2 j t)
  · intro y a
    rw [carriedFine] at a
    refine ⟨y,(carriedFine C D z S (allOn S)).mpr ⟨a.1,fun v b => (a.2.1 v b).1,a.2.2⟩,?_⟩
    exact (marked_iff (fun f => f i=false) y).mp (fun v b => (a.2.1 v b).2)
  intro y
  rw [carriedFine,carriedFine]
  constructor
  · rintro ⟨a,b,c⟩
    refine ⟨⟨a,fun v t => (b v t).1,c⟩,box_ext fun v => ?_⟩
    change splitLow ℂ_[p] E i y v=0
    rw [low_proj]
    by_cases e : y v=0
    · simp [e]
    rw [(b v e).2,ite_eq_left rfl]
  rintro ⟨⟨a,b,c⟩,d⟩
  refine ⟨a,fun v t => ⟨b v t,?_⟩,c⟩
  have e : splitLow ℂ_[p] E i y v=0 := by
    change splitLow ℂ_[p] E i y=0 at d
    rw [d]
    rfl
  rw [low_proj] at e
  exact Classical.byContradiction fun q => t (by rwa [ite_eq_right q] at e)
end R51
end
end
section
noncomputable section
namespace R51
open Module Module.End Finset
open R44 R45 R46 R47 R48 R49 R40.PAdic Finset Filter Topology R50
variable {p : ℕ} {J V : Type} [DecidableEq V] {E : Region V} {ν : J → V → ℕ}
variable [Fintype J] [Fintype V] [hp : Fact p.Prime] [Mesh p]
    (C : ChartFine p E ν) (D : Scale p) (i : V)
variable (z : ℂ_[p]) (S : Set V) {x : Box ℂ_[p] (Key E)}
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem odd_mapFine (y : Box ℂ_[p] (Key E)) :
    R47.diffFine C D i (parity p E y) = -(parity p E (R47.diffFine C D i y)) := by
  apply (C.space D).ext
  intro v
  have u (w) : (C.space D).get (-w) v = -(C.space D).get w v := map_neg ((C.space D).read v) _
  rw [diff_pullFine C D i (r:=sign ℂ_[p]) signed,u,signed.read _ (fun _ => rfl),Equiv.refl_apply]
  cases e : v.face i
  · rw [flip_sign i v e,neg_mul]
  rw [diff_getFine,e,ite_eq_left rfl,mul_zero,mul_zero,neg_zero]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem parity_stableFine (F : Faces V) :
    Keeps (carrierFine C D z S F) (parity p E).toLinearMap := by
  intro y g
  rw [carriedFine] at g ⊢
  refine ⟨carried_byFine C D z (C.commute D) g.1,?_,?_⟩
  · intro v t
    change parity p E y v ≠ 0 at t
    rw [signed,Equiv.refl_apply] at t
    exact g.2.1 v (right_ne_zero_of_mul t)
  intro j b
  exact diff_killedFine _ _ _ (r:=sign ℂ_[p]) signed y (g.2.2 j b)
end R51
end
end
section
noncomputable section
namespace R51
open Module Module.End Finset
open R44 R45 R46 R47 R48 R49 R40.PAdic Finset Filter Topology R50
variable {p : ℕ} {J V : Type} [DecidableEq V] {E : Region V} {ν : J → V → ℕ}
variable [Fintype J] [Fintype V] [hp : Fact p.Prime] [Mesh p]
    (C : ChartFine p E ν) (D : Scale p) (i : V)
variable (z : ℂ_[p]) (S : Set V) {x : Box ℂ_[p] (Key E)}
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def eCharFine :=
  trOn (carrierFine C D z S (allOn S)) (parity p E).toLinearMap
omit [DecidableEq V] in
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem cut_parityFine (w : Box ℂ_[p] (Key E)) :
    splitLow ℂ_[p] E i (parity p E w)=parity p E (splitLow ℂ_[p] E i w) := by
  apply box_ext
  intro v
  rw [low_proj,signed,Equiv.refl_apply,signed,Equiv.refl_apply,low_proj,mul_ite,mul_zero]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem eChar_stepFine (hz : z≠0) (b : Ready E ν) (e : i∉S) (m : OntoFine C D z S i) :
    eCharFine C D z S=eCharFine C D z (insert i S) := by
  have := finite_carrierFine C D z S hz (allOn S)
  exact cancel_trace (p_shortFine C D i z S) (d_shortFine C D i z S b e m)
    (parity_stableFine _ _ _ _ _) (fun w _ => cut_parityFine i w) (fun w _ => odd_mapFine C D i w)
end R51
end
end
section
noncomputable section
namespace R45
open R44 Finset Filter Topology
variable {p q : ℕ} {V J : Type} [Fintype J]
variable {E : Region V} {ν : J → V → ℕ}
variable [Fintype V] {r : V → ℕ}
open R40.PAdic R42
variable [hp : Fact p.Prime] [Mesh p] (C : ChartFine p E ν) (D : Scale p)
namespace ChartFine
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def euler (z : ℂ_[p]) : ℤ := index (slice (Green.lift_comm (C.commute D)) z)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem euler_at {z : ℂ_[p]} (hz : z ≠ 0) :
    wt (Green.lift_comm (C.commute D)) z=(C.euler D z:ℂ_[p]) := by
  have := eig_finiteFine C D hz
  exact wt_index _ (fun x => parity_sq x) z
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem expansion {f : ℕ → ℂ_[p]}
    (h : ∀ n, 0 < n → Traced (parity p E*C.frob D ^ n) (f n)) :
    Expansion f (fun z => (C.euler D z:ℂ_[p])) := by
  have := box_ultra (K:=ℂ_[p]) (I:=Key E)
  exact agree ((C.approx D).series (C.commute D) h) (fun _ _ => rfl)
    (fun _ hz => C.euler_at D hz)
end ChartFine
end R45
end
end
section
noncomputable section
namespace R51
open Module Module.End Finset
open R44 R45 R46 R47 R48 R49 R40.PAdic Finset Filter Topology R50
variable {p : ℕ} {J V : Type} [DecidableEq V] {E : Region V} {ν : J → V → ℕ}
variable [Fintype J] [Fintype V] [hp : Fact p.Prime] [Mesh p]
    (C : ChartFine p E ν) (D : Scale p) (i : V)
variable (z : ℂ_[p]) (S : Set V) {x : Box ℂ_[p] (Key E)}
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem carrier_startFine : carrierFine C D z ∅ (allOn ∅)=Root (C.frob D) z := by
  apply Submodule.ext
  intro y
  rw [carriedFine]
  exact ⟨fun t => t.1,fun t => ⟨t,fun _ _ _ c => c.elim,fun _ c => c.elim⟩⟩
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem carrier_endFine :
    x∈carrierFine C D z Set.univ (allOn Set.univ) ↔ x∈Root (C.frob D) z ∧ CycleFine C D x := by
  simp only [carriedFine,R48.CycleFine,Marked,allOn,Set.mem_univ,forall_const,High]
  constructor
  · rintro ⟨e,g,f⟩
    refine ⟨e,?_,f⟩
    intro v i b
    by_contra t
    exact Bool.false_ne_true (b.symm.trans (g _ t i))
  rintro ⟨e,g,f⟩
  refine ⟨e,?_,f⟩
  intro v t i
  cases b : v.face i
  · exact (t (g _ _ b)).elim
  rfl
omit [DecidableEq V] in
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem end_signFine (e : High x) :
    parity p E x = ((-1:ℂ_[p])^Fintype.card V) • x := by
  apply box_ext
  intro v
  rw [signed,Equiv.refl_apply]
  change _=(((-1:ℂ_[p])^Fintype.card V)*x v)
  by_cases t : x v=0
  · rw [t,mul_zero,mul_zero]
  have g (i) : v.face i=true := by
    cases b : v.face i
    · exact (t (e v i b)).elim
    rfl
  simp only [sign,g,ite_true,prod_const,card_univ]
end R51
end
end
section
noncomputable section
namespace R51
open Module Module.End Finset
open R44 R45 R46 R47 R48 R49 R40.PAdic Finset Filter Topology R50
variable {p : ℕ} {J V : Type} [DecidableEq V] {E : Region V} {ν : J → V → ℕ}
variable [Fintype J] [Fintype V] [hp : Fact p.Prime] [Mesh p]
    (C : ChartFine p E ν) (D : Scale p) (i : V)
variable (z : ℂ_[p]) (S : Set V) {x : Box ℂ_[p] (Key E)}
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem char_startFine (hz : z≠0) :
    eCharFine C D z ∅ = (C.euler D z:ℂ_[p]) := by
  rw [eCharFine,carrier_startFine,← C.euler_at D hz]
  have a := parity_stableFine C D z ∅ (allOn ∅)
  rw [carrier_startFine] at a
  rw [tr_eq a]
  rfl
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def totalRankFine := finrank ℂ_[p] (carrierFine C D z Set.univ (allOn Set.univ))
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem char_endFine (hz : z ≠ 0) :
    eCharFine C D z Set.univ = (-1:ℂ_[p])^Fintype.card V * totalRankFine C D z := by
  have := finite_carrierFine C D z Set.univ hz (allOn Set.univ)
  exact tr_scalar _ _ _ (fun y e => end_signFine ((carrier_endFine C D z).mp e).2.1)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem rank_posFine (hz : z ≠ 0) (a : R48.CycleFine C D x) (l : C.frob D x=z • x)
    (u : x≠0) : 0 < totalRankFine C D z := by
  have := finite_carrierFine C D z Set.univ hz (allOn Set.univ)
  have t : x∈Root (C.frob D) z := by
    rw [Root,mem_maxGenEigenspace]
    refine ⟨1,?_⟩
    rw [pow_one]
    exact sub_eq_zero.mpr l
  have e := (carrier_endFine C D z).mpr ⟨t,a⟩
  have n : Nontrivial (carrierFine C D z Set.univ (allOn Set.univ)) :=
    ⟨⟨⟨x,e⟩,0,fun h => u (congrArg Subtype.val h)⟩⟩
  exact finrank_pos
end R51
end
end
end
