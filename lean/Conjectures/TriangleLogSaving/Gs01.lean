import Mathlib

-- Interior polynomial differences via a central finite difference applied to a divided difference.

noncomputable section
namespace Waves
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {N n m i j h : ℕ} {x y a b δ : ℝ} {z w : ℂ}

lemma harmonic_sum (n : ℕ) : (∑ i ∈ range n, (1:ℝ)/(i+1)) = (harmonic n:ℝ) := by
  induction n with
  | zero => simp [harmonic_zero]
  | succ n ih =>
    rw [sum_range_succ,ih,harmonic_succ];push_cast;ring

lemma central (p : Polynomial ℝ) (hd : p.natDegree < 2*n) :
    |p.eval (n:ℝ)| ≤ ∑ i ∈ range n, (|p.eval ((n-1-i:ℕ):ℝ)| + |p.eval ((n:ℝ)+1+i)|) := by
  let f (i : ℕ) := (-1:ℝ)^(2*n-i)*((2*n).choose i:ℝ)*p.eval (i:ℝ)
  have hf : (∑ i ∈ range (2*n+1), f i) = 0 := by
    have he := fwdDiff_iter_eq_sum_shift (1:ℝ) (fun x => p.eval x) (2*n) 0
    rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hd] at he
    simpa [f,zsmul_eq_mul] using he.symm
  rw [show 2*n+1=n+1+n by omega,sum_range_add,sum_range_succ] at hf
  have he : f n = -∑ i ∈ range n, (f (n-1-i) + f (n+1+i)) := by
    rw [sum_add_distrib,sum_range_reflect]
    linarith
  have h1 (i : ℕ) : |f i| = ((2*n).choose i:ℝ)*|p.eval (i:ℝ)| := by simp [f,abs_mul]
  have hp : 0 < ((2*n).choose n:ℝ) := by exact_mod_cast Nat.choose_pos (by omega : n ≤ 2*n)
  apply le_of_mul_le_mul_left _ hp
  rw [← h1,he,abs_neg,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  refine (abs_add_le _ _).trans ?_
  rw [h1,h1,mul_add]
  push_cast
  have h (j : ℕ) : ((2*n).choose j:ℝ) ≤ ((2*n).choose n:ℝ) :=
    by exact_mod_cast Nat.choose_le_centralBinom j n
  exact add_le_add (mul_le_mul_of_nonneg_right (h _) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (h _) (abs_nonneg _))
end Waves
end

noncomputable section
namespace Waves
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {N n m i j h : ℕ} {x y a b δ : ℝ} {z w : ℂ}

open Polynomial
lemma affine (p : ℝ[X]) (x d : ℝ) :
    ∃ q : ℝ[X], q.natDegree ≤ p.natDegree ∧ ∀ t, q.eval t = p.eval (x+d*t) := by
  refine ⟨p.comp (C x+C d*X),?_,by simp⟩
  rw [natDegree_comp]
  have h₁ : (C x+C d*X).natDegree ≤ 1 := by
    apply natDegree_add_le_of_degree_le
    · simp
    exact natDegree_mul_le.trans (by simp)
  simpa using Nat.mul_le_mul_left p.natDegree h₁

lemma bernstein (p : ℝ[X]) (hn : 0 < n) (hd : p.natDegree ≤ n)
    {H M : ℝ} (hH : 2 ≤ H) (hp : ∀ t, |t-x| ≤ n*H+1 → |p.eval t| ≤ M) :
    |p.eval (x+1)-p.eval x| ≤ 8*M/H * (harmonic n:ℝ) := by
  have hh : 0 < H := by linarith
  have h0 := hp x (by rw [sub_self,abs_zero];positivity)
  have hM := (abs_nonneg _).trans h0
  let P := p-C (p.eval x)
  let Q := P /ₘ (X-C x)
  have e (t : ℝ) : (t-x)*Q.eval t = p.eval t-p.eval x := by
    have he : (X-C x)*Q=P := mul_divByMonic_eq_iff_isRoot.mpr (by simp [IsRoot,P])
    simpa only [P,eval_mul,eval_sub,eval_X,eval_C] using congrArg (eval t) he
  obtain ⟨q,hq,hq'⟩ := affine Q (x+1-H*n) H
  have ih : q.natDegree < 2*n := by
    refine hq.trans_lt ?_
    unfold Q P
    rw [natDegree_divByMonic _ (monic_X_sub_C _)]
    have h := natDegree_sub_le p (C (p.eval x))
    rw [natDegree_C,max_eq_left (Nat.zero_le _)] at h
    omega
  have bound (t i : ℝ) (hi : 1 ≤ i) (h : |t-n| = i) (hu : i ≤ n) :
      |q.eval t| ≤ 4*M/H*(1/i) := by
    let y := x+1-H*n+H*t
    have hs : i*H/2 ≤ |y-x| := by
      have hu' : 2 ≤ i*H := by nlinarith
      have h2 : |(y-x)-1| = H*i := by
        rw [show y-x-1=H*(t-n) by unfold y;ring,abs_mul,abs_of_pos hh,h]
      have h3 := abs_sub (y-x) 1
      rw [abs_one] at h3
      linarith
    have hy : |y-x| ≤ n*H+1 := by
      rw [show y-x=H*(t-n)+1 by unfold y;ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_of_pos hh,h,abs_one]
      nlinarith
    rw [hq']
    change |Q.eval y| ≤ _
    have hq1 : |y-x| * |Q.eval y| ≤ 2*M := by
      rw [← abs_mul,e]
      exact (abs_sub _ _).trans (by linarith [hp y (by linarith)])
    have hi' : 0 < i := by linarith
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hs (abs_nonneg (Q.eval y))]
  have he : q.eval (n:ℝ) = p.eval (x+1)-p.eval x := by
    rw [hq',show x+1-H*n+H*n = x+1 by ring,← e]
    ring
  rw [← he,← harmonic_sum,mul_sum]
  refine (central q ih).trans (sum_le_sum fun i hi => ?_)
  have h1 := mem_range.mp hi
  have h2 : (i:ℝ)+1 ≤ n := by exact_mod_cast h1
  have h3 : ((n-1-i:ℕ):ℝ) = n-(i:ℝ)-1 := by
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one];ring
  apply le_trans (add_le_add (bound ((n-1-i:ℕ):ℝ) (i+1) (by simp) (by rw [h3,abs_of_nonpos (by linarith)];ring) h2)
    (bound (n+1+i) (i+1) (by simp) (by rw [abs_of_nonneg (by linarith)];ring) h2)); exact le_of_eq (by ring)
end Waves
end

-- Smoothness under shifts and products. All sequence arguments use integer indices.

noncomputable section
namespace Waves
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {N n m i j h : ℕ} {x y a b δ : ℝ} {z w : ℂ}
variable {d : ℕ} {F G L H T : ℝ} {f g : ℤ → ℂ}

def step (f : ℤ → ℂ) (i : ℤ) := f (i+1)-f i
def Sm : ℕ → ℝ → ℝ → (ℤ → ℂ) → Prop
  | 0, _, F, f => ∀ i, ‖f i‖ ≤ F
  | d+1, L, F, f => (∀ i, ‖f i‖ ≤ F) ∧ Sm d L (F*L) (step f)

lemma Sm.bd (hf : Sm d L F f) (i : ℤ) : ‖f i‖ ≤ F := by
  cases d <;> simp only [Sm] at hf
  · exact hf _
  exact hf.1 _

lemma Sm.lo (hf : Sm (d+1) L F f) : Sm d L F f := by
  induction d generalizing f F with
  | zero => simp only [Sm] at *; exact hf.1
  | succ d ih => rw [Sm] at hf ⊢; exact ⟨hf.1,ih hf.2⟩

lemma Sm.shift (hf : Sm d L F f) (a : ℤ) : Sm d L F (fun i => f (i+a)) := by
  induction d generalizing f F with
  | zero => exact fun i => hf.bd _
  | succ d ih =>
    rw [Sm] at hf ⊢
    refine ⟨fun i => hf.1 _,?_⟩
    convert ih hf.2 using 1
    ext1 i; simp [step,add_right_comm]

lemma Sm.add (hf : Sm d L F f) (hg : Sm d L G g) :
    Sm d L (F+G) (fun i => f i+g i) := by
  have aux (i) := (norm_add_le _ _).trans (add_le_add (hf.bd i) (hg.bd i))
  induction d generalizing F G f g with
  | zero => exact aux
  | succ d ih =>
    rw [Sm] at hf hg ⊢
    refine ⟨aux,?_⟩
    rw [add_mul,show step (fun i => f i+g i) = (fun i => step f i+step g i) by
      ext1;unfold step;ring]
    exact ih hf.2 hg.2 (fun i => (norm_add_le _ _).trans
      (add_le_add (hf.2.bd i) (hg.2.bd i)))
end Waves
end

noncomputable section
namespace Waves
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {N n m i j h : ℕ} {x y a b δ : ℝ} {z w : ℂ}
variable {d : ℕ} {F G L H T : ℝ} {f g : ℤ → ℂ}

lemma Sm.mono (hf : Sm d L F f) (h : F ≤ G) (hl : 0 ≤ L) : Sm d L G f := by
  induction d generalizing f F G with
  | zero => exact fun i => (hf.bd i).trans h
  | succ d ih =>
    rw [Sm] at hf ⊢
    exact ⟨fun i => (hf.1 i).trans h,ih hf.2 (mul_le_mul_of_nonneg_right h hl)⟩

lemma Sm.scale (hf : Sm d L F f) (z : ℂ) : Sm d L (‖z‖*F) (fun i => z*f i) := by
  induction d generalizing f F with
  | zero =>
    intro i;rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hf.bd _) (norm_nonneg _)
  | succ d ih =>
    rw [Sm] at hf ⊢
    constructor
    · intro i;rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hf.1 _) (norm_nonneg _)
    rw [mul_assoc,show step (fun i => z*f i) = (fun i => z*step f i) by
      ext1;unfold step;ring]
    exact ih hf.2

lemma Sm.prod (hf : Sm d L F f) (hg : Sm d H G g) :
    Sm d (L+H) (F*G) (fun i => f i*g i) := by
  have aux (i) : ‖f i*g i‖ ≤ F*G := by
    rw [norm_mul]
    exact mul_le_mul (hf.bd i) (hg.bd i) (norm_nonneg _) ((norm_nonneg _).trans (hf.bd i))
  induction d generalizing F G f g with
  | zero => exact aux
  | succ d ih =>
    have h1 := hf.lo
    have h2 := hg.lo.shift 1
    rw [Sm] at hf hg ⊢
    refine ⟨aux,?_⟩
    rw [show F*G*(L+H)=F*L*G+F*(G*H) by ring,
      show step (fun i => f i*g i) = (fun i => step f i*g (i+1)+f i*step g i) by
        ext1;unfold step;ring]
    apply Sm.add
    · apply ih hf.2 h2
      intro i;rw [norm_mul];exact mul_le_mul (hf.2.bd _) (h2.bd _) (norm_nonneg _)
        ((norm_nonneg _).trans (hf.2.bd 0))
    apply ih h1 hg.2
    intro i;rw [norm_mul];exact mul_le_mul (h1.bd _) (hg.2.bd _) (norm_nonneg _)
      ((norm_nonneg _).trans (h1.bd 0))
end Waves
end

-- Summation by parts with polynomial weights on a shrinking interior interval.

noncomputable section
namespace Waves
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {N n m i j h : ℕ} {x y a b δ : ℝ} {z w : ℂ}
variable {d : ℕ} {F G L H T : ℝ} {f g : ℤ → ℂ}

open Polynomial
def waved (m : ℕ) (z : ℂ) (f : ℤ → ℂ) (p : ℝ[X]) : ℂ :=
  ∑ i ∈ Icc 1 m, z^i*f i*p.eval (i:ℝ)

lemma waved_parts (m : ℕ) (z : ℂ) (p q : ℝ[X]) (hq : ∀ t, q.eval t=p.eval (t+1))
    (h1 : f 1=0) (hm : f (m+1)=0) :
    (1-z)*waved m z f p = z*(waved m z (step f) q+waved m z f (q-p)) := by
  let A (i : ℕ) := z^i*f i*p.eval (i:ℝ)
  have he : (∑ i ∈ Icc 1 m, (A (i+1)-A i))=0 := by
    rw [show Icc 1 m = Ico 1 (m+1) by ext; simp,sum_Ico_sub _ (by omega)]
    simp [A,hm,h1]
  rw [sum_sub_distrib,sub_eq_zero] at he
  change (1-z)*(∑ i ∈ Icc 1 m,A i)=_
  rw [sub_mul,one_mul]
  nth_rw 1 [← he]
  unfold waved
  rw [← sum_add_distrib,mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [A,step,pow_succ,Nat.cast_add,Nat.cast_one,eval_sub,hq,Complex.ofReal_sub]
  ring

def Interior (m d n : ℕ) (H M : ℝ) (f : ℤ → ℂ) (p : ℝ[X]) : Prop :=
  ∀ i : ℤ, f i ≠ 0 → 1+d < (i:ℝ) ∧ (i:ℝ) ≤ m ∧
    ∀ y : ℝ, |y-i| ≤ d*(n*H+3) → |p.eval y| ≤ M
end Waves
end

noncomputable section
namespace Waves
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {N n m i j h : ℕ} {x y a b δ : ℝ} {z w : ℂ}
variable {d : ℕ} {F G L H T : ℝ} {f g : ℤ → ℂ}
open Polynomial
variable {p q : ℝ[X]} {M V : ℝ}

lemma Interior.next (hf : Interior m (d+1) n H M f p) (hH : 2 ≤ H)
    (hq : ∀ t, q.eval t=p.eval (t+1)) : Interior m d n H M (step f) q := by
  intro i hi
  have hu : ∃ k : ℤ, f k ≠ 0 ∧ (i:ℝ) ≤ k ∧ (k:ℝ) ≤ i+1 := by
    by_cases h1 : f i = 0
    · rw [step,h1,sub_zero] at hi
      exact ⟨i+1,hi,by simp,by simp⟩
    exact ⟨i,h1,le_rfl,by simp⟩
  obtain ⟨k,hk,hik,hki⟩ := hu
  obtain ⟨hl,hr,he⟩ := hf k hk
  push_cast at hl he
  refine ⟨by linarith,by linarith,fun y hy => ?_⟩
  rw [hq]
  apply he
  rw [abs_le] at hy ⊢
  have hh : 0 ≤ H := by linarith
  constructor <;> linarith [show 0 ≤ (n:ℝ)*H by positivity]

lemma Interior.diff (hf : Interior m (d+1) n H M f p) (hH : 2 ≤ H)
    (hq : ∀ t, q.eval t=p.eval (t+1)) (hn : 0 < n) (hp : p.natDegree ≤ n)
    (hM : 0 ≤ M) (ht : 8/H*(harmonic n:ℝ) ≤ T) : Interior m d n H (M*T) f (q-p) := by
  intro i hi
  obtain ⟨hl,hr,he⟩ := hf i hi
  push_cast at hl he
  refine ⟨by linarith,hr,fun y hy => ?_⟩
  rw [eval_sub,hq]
  refine (bernstein (M:=M) p hn hp hH ?_).trans ?_
  · intro t ht'
    apply he
    rw [abs_le] at hy ht' ⊢
    constructor <;> linarith
  calc
    _ = M*(8/H*(harmonic n:ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ht hM
end Waves
end

noncomputable section
namespace Waves
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {N n m i j h : ℕ} {x y a b δ : ℝ} {z w : ℂ}
variable {d : ℕ} {F G L H T : ℝ} {f g : ℤ → ℂ}
open Polynomial
variable {p q : ℝ[X]} {M V : ℝ}

lemma power_save (hn : 0 < n) (hH : 2 ≤ H)
    (hT : 0 ≤ T) (ht : 8/H*(harmonic n:ℝ) ≤ T)
    (hz : ‖z‖=1) (hV : 0 ≤ V) (hz' : 1 ≤ V*‖1-z‖)
    (hM : 0 ≤ M) (hp : p.natDegree ≤ n) (hf : Sm d L F f)
    (hi : Interior m d n H M f p) :
    ‖waved m z f p‖ ≤ m*F*M*(V*(L+T))^d := by
  induction d generalizing f p F M with
  | zero =>
    rw [pow_zero,mul_one,mul_assoc]
    refine (norm_sum_le _ _).trans ?_
    have he : ((Icc 1 m).card:ℝ) = m := by simp
    nth_rw 1 [← he]
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun i _ => ?_
    rw [norm_mul,norm_mul,norm_pow,hz,one_pow,one_mul,Complex.norm_real,Real.norm_eq_abs]
    by_cases hi' : f i=0
    · rw [hi',norm_zero,zero_mul]
      exact mul_nonneg ((norm_nonneg _).trans (hf.bd i)) hM
    refine mul_le_mul (hf.bd i) ((hi i hi').2.2 _ ?_) (abs_nonneg _) ((norm_nonneg _).trans (hf.bd i))
    simp
  | succ d ih =>
    obtain ⟨q,hq,hq'⟩ := affine p 1 1
    simp only [one_mul,add_comm (1:ℝ)] at hq'
    have h1 : f 1=0 := by
      by_contra hh
      have := (hi 1 hh).1
      push_cast at this;linarith
    have hm : f (m+1)=0 := by
      by_contra hh
      have := (hi _ hh).2.1
      push_cast at this;linarith
    have hl := hf.lo
    rw [Sm] at hf
    have a := ih hM (hq.trans hp) hf.2 (hi.next hH hq')
    have b := ih (mul_nonneg hM hT) ((natDegree_sub_le q p).trans (max_le (hq.trans hp) hp))
      hl (hi.diff hH hq' hn hp hM ht)
    apply le_trans (le_mul_of_one_le_left (norm_nonneg _) hz')
    rw [mul_assoc,← norm_mul,waved_parts m z p q hq' h1 hm,norm_mul,hz,one_mul]
    refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add a b)) hV).trans ?_
    rw [pow_succ];exact le_of_eq (by ring)
end Waves
end

-- Repeated running averages give compact windows with a plateau and high order smoothness.

noncomputable section
namespace Waves
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {N n m i j h : ℕ} {x y a b δ : ℝ} {z w : ℂ}
variable {d : ℕ} {F G L H T : ℝ} {f g : ℤ → ℂ}
open Polynomial
variable {p q : ℝ[X]} {M V : ℝ}

lemma Sm.ref (hf : Sm d L F f) (a : ℤ) : Sm d L F (fun i => f (a-i)) := by
  induction d generalizing f F a with
  | zero => exact fun i => hf.bd _
  | succ d ih =>
    rw [Sm] at hf ⊢
    refine ⟨fun i => hf.1 _,?_⟩
    have h1 := (ih hf.2 (a-1)).scale (-1)
    rw [norm_neg,norm_one,one_mul] at h1
    convert h1 using 1
    ext1 i;unfold step
    rw [show a-1-i+1=a-i by omega,show a-1-i=a-(i+1) by omega];ring

lemma Sm.zero (d : ℕ) (L : ℝ) : Sm d L 0 (fun _ => 0) := by
  induction d with
  | zero => simp [Sm]
  | succ d ih => rw [Sm,zero_mul];exact ⟨by simp,by unfold step;simp;exact ih⟩

lemma Sm.sum {ι : Type} (s : Finset ι) (f : ι → ℤ → ℂ) (F : ι → ℝ)
    (hf : ∀ i ∈ s, Sm d L (F i) (f i)) :
    Sm d L (∑ i ∈ s, F i) (fun t => ∑ i ∈ s, f i t) := by
  induction s using Finset.induction with
  | empty => simpa using Sm.zero d L
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (hf i (mem_insert_self _ _)).add (ih (fun j hj => hf j (mem_insert_of_mem hj)))

lemma Sm.down (hf : Sm d L F f) (hj : j ≤ d) : Sm j L F f := by
  induction hj with
  | refl => exact hf
  | step _ ih => exact ih hf.lo

lemma Sm.lip (hf : Sm 1 L F f) (t : ℤ) (i : ℕ) : ‖f (t+i)-f t‖ ≤ i*(F*L) := by
  rw [Sm] at hf
  induction i with
  | zero => simp
  | succ i ih =>
    push_cast
    rw [← add_assoc,add_mul,one_mul,add_comm ((i:ℝ)*_)]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (f (t+i)) _).trans (add_le_add (hf.2.bd _) ih)
end Waves
end

noncomputable section
namespace Waves
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {N n m i j h : ℕ} {x y a b δ : ℝ} {z w : ℂ}
variable {d : ℕ} {F G L H T : ℝ} {f g : ℤ → ℂ}
open Polynomial
variable {p q : ℝ[X]} {M V : ℝ}
variable {J r R : ℕ} {t : ℤ}

def win (J r : ℕ) : ℕ → ℤ → ℝ
  | 0, t => if 0 ≤ t ∧ t ≤ 2*r then 1 else 0
  | h+1, t => (∑ j ∈ range J, win J r h (t+j))/J

lemma win_range (hj : 0 < J) (r h : ℕ) (t : ℤ) :
    0 ≤ win J r h t ∧ win J r h t ≤ 1 := by
  induction h generalizing t with
  | zero => rw [win]; split <;> simp
  | succ h ih =>
    rw [win]
    refine ⟨div_nonneg (sum_nonneg fun i _ => (ih _).1) (by positivity),
      (div_le_iff₀ (by positivity : (0:ℝ)<J)).mpr ?_⟩
    simpa using sum_le_sum (s:=range J) fun i _ => (ih (t+i)).2

lemma win_one (hj : 0 < J) (ht : 0 ≤ t) (he : t+(h:ℤ)*J ≤ 2*r) :
    win J r h t = 1 := by
  induction h generalizing t with
  | zero => rw [win,ite_eq_left ⟨ht,by simpa using he⟩]
  | succ h ih =>
    rw [win,sum_congr rfl (g:=fun _ => (1:ℝ)) (fun j h' => ?_)]
    · simp [hj.ne']
    apply ih (by omega)
    have := mem_range.mp h'
    push_cast at he
    rw [add_mul,one_mul] at he
    omega

lemma win_support (hz : win J r h t ≠ 0) : -(h:ℤ)*J ≤ t ∧ t ≤ 2*r := by
  induction h generalizing t with
  | zero => rw [win] at hz; split at hz <;> simp_all
  | succ h ih =>
    rw [win] at hz
    obtain ⟨j,hj,he⟩ := exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul (by
      rwa [div_eq_mul_inv] at hz : (∑ j ∈ range J, win J r h (t+j))*(J:ℝ)⁻¹≠0))
    have := mem_range.mp hj
    have := ih he
    push_cast
    rw [neg_mul,add_mul,one_mul]
    rw [neg_mul] at this
    omega
end Waves
end

noncomputable section
namespace Waves
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {N n m i j h : ℕ} {x y a b δ : ℝ} {z w : ℂ}
variable {d : ℕ} {F G L H T : ℝ} {f g : ℤ → ℂ}
open Polynomial
variable {p q : ℝ[X]} {M V : ℝ}
variable {J r R : ℕ} {t : ℤ}

lemma win_step (J r h : ℕ) (t : ℤ) :
    win J r (h+1) (t+1)-win J r (h+1) t =
    (win J r h (t+J)-win J r h t)/J := by
  rw [win,win,← sub_div,← sum_sub_distrib]
  have he := sum_range_sub (fun j => win J r h (t+(j:ℕ))) J
  simpa [← add_assoc,add_right_comm t (1:ℤ)] using congrArg (fun x : ℝ => x/J) he

lemma win_smooth (hj : 0 < J) (r h : ℕ) :
    Sm h (2/J) 1 (fun t => (win J r h t:ℂ)) := by
  have aux (h : ℕ) (t : ℤ) : ‖(win J r h t:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (win_range hj r h t).1]
    exact (win_range hj r h t).2
  induction h with
  | zero => exact aux 0
  | succ h ih =>
    rw [Sm]
    refine ⟨aux _,?_⟩
    have he := ((ih.shift J).add (ih.scale (-1))).scale (J:ℂ)⁻¹
    rw [norm_inv,Complex.norm_natCast,norm_neg,norm_one,one_mul,
      show (J:ℝ)⁻¹*(1+1) = 1*(2/J) by ring] at he
    convert he using 1
    ext1 t
    rw [step,← Complex.ofReal_sub,win_step]
    push_cast;ring
end Waves
end

-- Disjoint blocks paired with their reflections around the midpoint.

noncomputable section
namespace Waves
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {N n m i j h : ℕ} {x y a b δ : ℝ} {z w : ℂ}
variable {d : ℕ} {F G L H T : ℝ} {f g : ℤ → ℂ}
open Polynomial
variable {p q : ℝ[X]} {M V : ℝ}
variable {J r R : ℕ} {t : ℤ}

structure Frame where
  h : ℕ
  U : ℕ
  J : ℕ
  R : ℕ
  r : ℕ
  B : ℕ
  N : ℕ
  hp : 0 < h
  ue : U = 2^h
  large : 128*h^2 ≤ U
  je : J = U^7
  re : R = U^8
  rp : 0 < r
  r4 : R = 16*r
  bp : 0 < B
  ne : N = 8*(R*B)

namespace Frame
variable (X : Frame)
lemma up : 0 < X.U := by rw [X.ue]; positivity
lemma jp : 0 < X.J := by rw [X.je]; have := X.up; positivity
lemma Rp : 0 < X.R := by rw [X.re]; have := X.up; positivity
lemma np : 0 < X.N := by rw [X.ne]; have := X.Rp;have := X.bp;positivity
lemma small : X.h*X.J ≤ X.r := by
  have hh : 16*X.h ≤ X.U := by nlinarith [X.hp,X.large]
  have he := Nat.mul_le_mul_right X.J hh
  rw [Nat.mul_assoc,show X.U*X.J=X.R by rw [X.je,X.re];ring,X.r4] at he
  omega

def base (b : Fin X.B) := 2*(X.R*X.B)+X.R*b.val
def top (b : Fin X.B) := X.N-(X.base b+X.R)
def ctr (b : Fin X.B) := X.base b+8*X.r
def W (b : Fin X.B) (t : ℤ) := win X.J X.r X.h (t-X.ctr b)+
  win X.J X.r X.h (X.N-t-X.ctr b)
lemma base_ge (b : Fin X.B) : 2*(X.R*X.B) ≤ X.base b := Nat.le_add_right _ _
lemma base_le (b : Fin X.B) : X.base b+X.R ≤ 3*(X.R*X.B) := by
  have he := Nat.mul_le_mul_left X.R b.isLt
  rw [Nat.mul_succ] at he
  unfold base;omega
lemma bounds (b : Fin X.B) :
    X.base b+X.R ≤ X.top b ∧ X.top b+X.R+X.base b=X.N := by
  have := X.base_le b
  unfold top;rw [X.ne];omega

end Frame
end Waves
end

noncomputable section
namespace Waves
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {N n m i j h : ℕ} {x y a b δ : ℝ} {z w : ℂ}
variable {d : ℕ} {F G L H T : ℝ} {f g : ℤ → ℂ}
open Polynomial
variable {p q : ℝ[X]} {M V : ℝ}
variable {J r R : ℕ} {t : ℤ}

namespace Frame
variable (X : Frame) (b : Fin X.B)
lemma Wsym (t : ℤ) : X.W b (X.N-t)=X.W b t := by
  unfold W;rw [sub_sub_cancel,add_comm]
lemma Wpos (t : ℤ) : 0 ≤ X.W b t := by
  exact add_nonneg (win_range X.jp _ _ _).1 (win_range X.jp _ _ _).1
lemma Wsm : Sm X.h (2/X.J) 2 (fun t => (X.W b t:ℂ)) := by
  have hh := win_smooth X.jp X.r X.h
  have h1 := (hh.shift (-X.ctr b)).add (hh.ref ((X.N:ℤ)-X.ctr b))
  rw [show (1:ℝ)+1=2 by norm_num] at h1
  convert h1 using 1
  ext1 t;unfold W
  rw [show (X.N:ℤ)-t-X.ctr b=X.N-X.ctr b-t by omega,← sub_eq_add_neg,Complex.ofReal_add]
lemma Wcore (t : ℤ) (ht : (X.ctr b:ℤ) ≤ t) (ht' : t ≤ (X.ctr b:ℤ)+X.r) :
    1 ≤ X.W b t := by
  have a : (X.h:ℤ)*X.J ≤ X.r := by exact_mod_cast X.small
  unfold W
  rw [win_one X.jp (show 0≤t-X.ctr b by omega) (by omega)]
  exact le_add_of_nonneg_right (win_range X.jp _ _ _).1

lemma Wloc (t : ℤ) (ht : X.W b t ≠ 0) :
    ((X.base b:ℤ)<t ∧ t<X.base b+(X.R:ℤ)) ∨
    ((X.top b:ℤ)<t ∧ t<X.top b+(X.R:ℤ)) := by
  have a : (X.h:ℤ)*X.J ≤ X.r := by exact_mod_cast X.small
  have := X.r4
  have := X.rp
  have := X.bounds b
  unfold W ctr at ht
  by_cases u : win X.J X.r X.h (t-(X.base b+8*X.r:ℕ))=0
  · rw [u,zero_add] at ht
    have h1 := win_support ht
    rw [neg_mul] at h1
    omega
  have h1 := win_support u
  rw [neg_mul] at h1
  omega
end Frame
end Waves
end

noncomputable section
namespace Waves
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {N n m i j h : ℕ} {x y a b δ : ℝ} {z w : ℂ}
variable {d : ℕ} {F G L H T : ℝ} {f g : ℤ → ℂ}
open Polynomial
variable {p q : ℝ[X]} {M V : ℝ}
variable {J r R : ℕ} {t : ℤ}

namespace Frame
variable (X : Frame) (b : Fin X.B)
def slot (t : ℤ) :=
    ((X.base b:ℤ)<t ∧ t≤X.base b+(X.R:ℤ)) ∨
    ((X.top b:ℤ)<t ∧ t≤X.top b+(X.R:ℤ))

lemma loc (t : ℤ) (ht : X.W b t ≠ 0 ∨ X.W b (t-1) ≠ 0) : X.slot b t := by
  unfold slot
  rcases ht with h1|h1 <;> have := X.Wloc b _ h1 <;> omega

lemma sep (c : Fin X.B) (hbc : b<c) : X.base b+X.R ≤ X.base c := by
  have h1 := Nat.mul_le_mul_left X.R (show b.val+1≤c.val from hbc)
  rw [Nat.mul_succ] at h1
  unfold base; omega

lemma unique (c : Fin X.B) (t : ℤ) (hb : X.slot b t) (hc : X.slot c t) : b=c := by
  have := X.bounds b
  have := X.bounds c
  have := X.base_le b
  have := X.base_le c
  have := X.ne
  unfold slot at hb hc
  rcases lt_trichotomy b c with h1|h1|h1
  · have := X.sep b c h1;omega
  · exact h1
  have := X.sep c b h1;omega

lemma inside (t : ℤ) (ht : X.slot b t) :
    (X.N:ℤ)<4*t ∧ 4*t ≤ 3*X.N := by
  have := X.bounds b
  have := X.base_ge b
  have := X.ne
  unfold slot at ht
  omega

lemma Wvan (t : ℤ) (ht : ¬ X.slot b t) : X.W b t=0 ∧ X.W b (t-1)=0 := by
  by_contra! h1
  exact ht (X.loc b t (by tauto))
end Frame
end Waves
end

-- Rational points on the circle. Products stay away from one, as do short progression steps.

noncomputable section
namespace Waves
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {N n m i j h : ℕ} {x y a b δ : ℝ} {z w : ℂ}
variable {d : ℕ} {F G L H T : ℝ} {f g : ℤ → ℂ}
open Polynomial
variable {p q : ℝ[X]} {M V : ℝ}
variable {J r R : ℕ} {t : ℤ}

def wave (x : ℝ) : ℂ := ⟨(x^2-1)/(x^2+1),2*x/(x^2+1)⟩

lemma wave_unit (x : ℝ) : ‖wave x‖=1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm,Complex.normSq_apply]
  unfold wave;dsimp;field_simp;ring

lemma wave_re (hx : 2 ≤ x) : 1/2 ≤ (wave x).re := by
  unfold wave;dsimp
  rw [le_div_iff₀ (by positivity)];nlinarith

lemma wave_im (hx : 2 ≤ x) : 1 ≤ x*(wave x).im := by
  unfold wave;dsimp
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)];nlinarith

lemma wave_close (hx : 2 ≤ x) : x*‖wave x-1‖ ≤ 2 := by
  have hp : 0 < x := by linarith
  apply (sq_le_sq₀ (by positivity) (by norm_num : (0:ℝ) ≤ 2)).mp
  rw [mul_pow,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im]
  unfold wave;dsimp
  field_simp
  nlinarith [sq_nonneg x]

lemma wave_gap (hx : 2 ≤ x) (hy : 2 ≤ y) (xb : x ≤ V) (yb : y ≤ V) :
    1 ≤ V*‖1-wave x*wave y‖ := by
  have h1 : 0 < (wave x).im := by have := wave_im hx;by_contra! hn;nlinarith
  have h2 : 0 < (wave y).im := by have := wave_im hy;by_contra! hn;nlinarith
  have h3 : 1 ≤ V*(wave x).im := by nlinarith [wave_im hx]
  have h4 : 1 ≤ V*(wave y).im := by nlinarith [wave_im hy]
  have hs := Complex.abs_im_le_norm (1-wave x*wave y)
  rw [Complex.sub_im,Complex.one_im,zero_sub,abs_neg,Complex.mul_im] at hs
  have h5 := (le_abs_self _).trans hs
  have h6 : (wave y).im/2+(wave x).im/2 ≤ ‖1-wave x*wave y‖ := by
    nlinarith [wave_re hx,wave_re hy]
  nlinarith [mul_le_mul_of_nonneg_left h6 (by linarith : 0 ≤ V)]
end Waves
end

noncomputable section
namespace Waves
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {N n m i j h : ℕ} {x y a b δ : ℝ} {z w : ℂ}
variable {d : ℕ} {F G L H T : ℝ} {f g : ℤ → ℂ}
open Polynomial
variable {p q : ℝ[X]} {M V : ℝ}
variable {J r R : ℕ} {t : ℤ}

lemma wave_gap_ap (hx : 2 ≤ x) (hd : 4*d ≤ x) : (d:ℝ)/2 ≤ x*‖wave x^d-1‖ := by
  have hp : 0 < x := by linarith
  have h1 : 1 ≤ x*‖wave x-1‖ := by
    have hs := Complex.abs_im_le_norm (wave x-1)
    rw [Complex.sub_im,Complex.one_im,sub_zero] at hs
    exact (wave_im hx).trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hs) hp.le)
  have h2 (i : ℕ) : ‖∑ j ∈ range i,wave x^j‖ ≤ i := by
    refine (norm_sum_le _ _).trans ?_
    simp [norm_pow,wave_unit]
  have h3 (i : ℕ) (hi : i ∈ range d) : 1/2 ≤ (wave x^i).re := by
    have hi' : (i:ℝ) ≤ d := by exact_mod_cast (mem_range.mp hi).le
    have he : ‖wave x^i-1‖ ≤ 1/2 := by
      rw [← geom_sum_mul,norm_mul]
      apply le_of_mul_le_mul_left _ hp
      rw [mul_left_comm]
      exact (mul_le_mul (h2 i) (wave_close hx) (by positivity) (by positivity)).trans (by linarith)
    have h4 := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans he)
    rw [Complex.sub_re,Complex.one_re] at h4
    linarith
  rw [← geom_sum_mul,norm_mul,mul_left_comm]
  apply le_trans _ (le_mul_of_one_le_right (norm_nonneg _) h1)
  apply le_trans _ (Complex.re_le_norm _)
  rw [Complex.re_sum]
  simpa [div_eq_mul_inv] using sum_le_sum h3
end Waves
end

-- A packet Y and its discrete derivative Z. The reflected product yields the diagonal gain.

noncomputable section
namespace Waves
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {N n m i j h : ℕ} {x y a b δ : ℝ} {z w : ℂ}
variable {d : ℕ} {F G L H T : ℝ} {f g : ℤ → ℂ}
open Polynomial
variable {p q : ℝ[X]} {M V : ℝ}
variable {J r R : ℕ} {t : ℤ}

namespace Frame
variable (X : Frame) (b : Fin X.B)
def u (s : Fin X.h) : ℝ := (X.U:ℝ)^2*2^s.val
def θ (s : Fin X.h) := wave ((X.u s)^2)
def amp (s : Fin X.h) : ℂ := (X.h:ℂ)*X.u s*(1-Complex.I)
def A (s : Fin X.h) : ℂ := X.amp s*X.θ s ^ (-((X.N/2:ℕ):ℤ))
def Y (s : Fin X.h) (t : ℤ) : ℂ := X.A s*X.θ s^t*X.W b t
def Z (s : Fin X.h) (t : ℤ) : ℂ := X.Y b s t-X.Y b s (t-1)

variable (s : Fin X.h)
lemma Uh : 128*(X.h:ℝ)^2 ≤ X.U := by exact_mod_cast X.large
lemma h1 : 1 ≤ (X.h:ℝ) := by exact_mod_cast X.hp
lemma U2 : 2 ≤ (X.U:ℝ) := by nlinarith [X.h1,X.Uh]
lemma ulo : (X.U:ℝ)^2 ≤ X.u s := by
  unfold u
  exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (by norm_num))
lemma uhi : X.u s ≤ (X.U:ℝ)^3 := by
  have hi : (2:ℝ)^s.val ≤ X.U := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) s.isLt.le).trans_eq X.ue.symm
  unfold u
  rw [pow_succ (X.U:ℝ) 2]
  exact mul_le_mul_of_nonneg_left hi (sq_nonneg _)
lemma u2 : 2 ≤ X.u s := by nlinarith [X.ulo s,X.U2]
lemma upos : 0 < X.u s := by linarith [X.u2 s]
lemma usq : 2 ≤ X.u s^2 := by nlinarith [X.u2 s]
lemma ubig : X.u s^2 ≤ (X.U:ℝ)^6 := by
  rw [show 6=3*2 by decide,pow_mul]
  exact pow_le_pow_left₀ (X.upos s).le (X.uhi s) _
lemma ubJ : X.u s^2 ≤ X.J := by
  rw [X.je,Nat.cast_pow]
  exact (X.ubig s).trans (pow_le_pow_right₀ (by linarith [X.U2]) (by decide))
lemma θnorm : ‖X.θ s‖=1 := wave_unit _
lemma θne : X.θ s ≠ 0 := norm_ne_zero_iff.mp (by rw [X.θnorm];norm_num)
lemma θpow (t : ℤ) : ‖X.θ s^t‖=1 := by rw [norm_zpow,X.θnorm,one_zpow]
end Frame
end Waves
end

noncomputable section
namespace Waves
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {N n m i j h : ℕ} {x y a b δ : ℝ} {z w : ℂ}
variable {d : ℕ} {F G L H T : ℝ} {f g : ℤ → ℂ}
open Polynomial
variable {p q : ℝ[X]} {M V : ℝ}
variable {J r R : ℕ} {t : ℤ}

namespace Frame
variable (X : Frame) (b : Fin X.B)
variable (s : Fin X.h)
lemma Winv (s : Fin X.h) : (X.θ s)⁻¹=conj (X.θ s) := by
  apply inv_eq_of_mul_eq_one_right
  rw [Complex.mul_conj,← Complex.sq_norm,X.θnorm];norm_num

lemma Yprod (t k : ℤ) :
    X.Y b s (t-k)*X.Y b s (X.N-t) =
      (X.amp s)^2*X.θ s^(-k)*X.W b (t-k)*X.W b t := by
  have he : 2*((X.N/2:ℕ):ℤ) = X.N := by have := X.ne;omega
  unfold Y A
  rw [X.Wsym]
  have hh : X.θ s^(-k) = X.θ s^(-((X.N/2:ℕ):ℤ))*X.θ s^(-((X.N/2:ℕ):ℤ))*
      X.θ s^(t-k)*X.θ s^((X.N:ℤ)-t) := by
    rw [← zpow_add₀ (X.θne s),← zpow_add₀ (X.θne s),← zpow_add₀ (X.θne s)]
    congr 1;omega
  rw [hh];ring

lemma diag (t : ℤ) : 2*(X.h:ℝ)^2*X.W b (t-1)*X.W b t ≤
    (X.Z b s t*X.Y b s (X.N-t)).re := by
  have h0 := X.Yprod b s t 0
  rw [sub_zero,neg_zero,zpow_zero,mul_one] at h0
  rw [Z,sub_mul,h0,X.Yprod b s t 1,zpow_neg,zpow_one,X.Winv]
  have h1 := mul_le_mul_of_nonneg_right (wave_im (X.usq s))
    (show 0 ≤ 2*(X.h:ℝ)^2*X.W b (t-1)*X.W b t by
      have := X.Wpos b (t-1);have := X.Wpos b t;positivity)
  change _ ≤ X.u s^2*(X.θ s).im*_ at h1
  simp [amp,pow_two]
  linarith only [h1]
end Frame
end Waves
end

noncomputable section
namespace Waves
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {N n m i j h : ℕ} {x y a b δ : ℝ} {z w : ℂ}
variable {d : ℕ} {F G L H T : ℝ} {f g : ℤ → ℂ}
open Polynomial
variable {p q : ℝ[X]} {M V : ℝ}
variable {J r R : ℕ} {t : ℤ}

namespace Frame
variable (X : Frame) (b : Fin X.B)
variable (s : Fin X.h)
lemma diag_sum : 2*(X.h:ℝ)^2*X.r ≤
    ∑ t ∈ Icc 1 X.N, (X.Z b s t*X.Y b s ((X.N:ℤ)-t)).re := by
  let P := Ioc (X.ctr b) (X.ctr b + X.r)
  have h1 : P ⊆ Icc 1 X.N := by
    intro t ht
    have := X.r4;have := X.bounds b
    simp only [P,mem_Ioc,ctr] at ht
    rw [mem_Icc];omega
  calc
    _ = ∑ _t ∈ P, 2*(X.h:ℝ)^2 := by simp [P,mul_comm]
    _ ≤ ∑ t ∈ P, 2*(X.h:ℝ)^2*X.W b (t-1)*X.W b t := by
      refine sum_le_sum fun t ht => ?_
      rw [mem_Ioc] at ht
      have a := X.Wcore b (t-1) (by omega) (by omega)
      have c := X.Wcore b t (by omega) (by omega)
      exact (le_mul_of_one_le_right (by positivity) a).trans
        (le_mul_of_one_le_right (by have := X.Wpos b (t-1);positivity) c)
    _ ≤ ∑ t ∈ Icc 1 X.N, 2*(X.h:ℝ)^2*X.W b (t-1)*X.W b t := by
      apply sum_le_sum_of_subset_of_nonneg h1
      intro t _ _
      have := X.Wpos b (t-1);have := X.Wpos b t;positivity
    _ ≤ _ := sum_le_sum fun t _ => X.diag b s t

lemma Anorm : ‖X.A s‖ ≤ 2*X.h*X.u s := by
  rw [A,norm_mul,X.θpow,mul_one,amp,norm_mul,norm_mul,Complex.norm_natCast,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (X.upos s)]
  have hh := norm_sub_le (1:ℂ) Complex.I
  rw [norm_one,Complex.norm_I] at hh
  have := X.upos s
  exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans (le_of_eq (by ring))

lemma Ynorm (t : ℤ) : ‖X.Y b s t‖ ≤ 4*X.h*X.u s := by
  rw [Y,norm_mul,norm_mul,X.θpow,mul_one]
  have := X.upos s
  exact (mul_le_mul (X.Anorm s) ((X.Wsm b).bd t) (norm_nonneg _) (by positivity)).trans
    (le_of_eq (by ring))
end Frame
end Waves
end

noncomputable section
namespace Waves
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {N n m i j h : ℕ} {x y a b δ : ℝ} {z w : ℂ}
variable {d : ℕ} {F G L H T : ℝ} {f g : ℤ → ℂ}
open Polynomial
variable {p q : ℝ[X]} {M V : ℝ}
variable {J r R : ℕ} {t : ℤ}

namespace Frame
variable (X : Frame) (b : Fin X.B)
variable (s : Fin X.h)
def amp2 := X.A s*(X.θ s)⁻¹
def fast := X.amp2 s*(X.θ s-1)
def env (t : ℤ) := X.fast s*X.W b t+X.amp2 s*((X.W b t:ℂ)-X.W b (t-1))
lemma Zexp (t : ℤ) : X.Z b s t=X.θ s^t*X.env b s t := by
  unfold Z Y env fast amp2
  rw [zpow_sub₀ (X.θne s),zpow_one,div_eq_mul_inv]
  field_simp [X.θne s];ring
lemma amp2_le : ‖X.amp2 s‖ ≤ 2*X.h*X.u s := by
  rw [amp2,norm_mul,norm_inv,X.θnorm,inv_one,mul_one]
  exact X.Anorm s
lemma fast_le : ‖X.fast s‖ ≤ 4*X.h/X.u s := by
  rw [fast,norm_mul,le_div_iff₀ (X.upos s)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (X.amp2_le s)
    (norm_nonneg _)) (X.upos s).le).trans ?_
  have h1 : X.u s^2*‖X.θ s-1‖ ≤ 2 := wave_close (X.usq s)
  linarith only [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) X.h)]

lemma slow_le (t : ℤ) : ‖X.amp2 s*((X.W b t:ℂ)-X.W b (t-1))‖ ≤
    8*X.h*X.u s/X.J := by
  have h1 := (X.Wsm b).down (j:=1) X.hp
  rw [Sm] at h1
  have a := h1.2.bd (t-1)
  simp only [step,sub_add_cancel] at a
  rw [norm_mul]
  have := X.upos s
  exact (mul_le_mul (X.amp2_le s) a (norm_nonneg _) (by positivity)).trans (le_of_eq (by ring))

lemma Znorm (t : ℤ) : ‖X.Z b s t‖ ≤ 16*X.h/X.u s := by
  rw [Zexp,norm_mul,X.θpow,one_mul,env]
  have := X.upos s
  refine (norm_add_le _ _).trans (le_trans (add_le_add (b:=4*X.h/X.u s*2) ?_ (X.slow_le b s t)) ?_)
  · rw [norm_mul]
    exact mul_le_mul (X.fast_le s) ((X.Wsm b).bd _) (norm_nonneg _) (by positivity)
  have := X.jp
  field_simp
  nlinarith [X.ubJ s]
end Frame
end Waves
end

-- Progressions inside a single block. Long progressions are controlled by cancellation.

noncomputable section
namespace Waves
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {N n m i j h : ℕ} {x y a b δ : ℝ} {z w : ℂ}
variable {d : ℕ} {F G L H T : ℝ} {f g : ℤ → ℂ}
open Polynomial
variable {p q : ℝ[X]} {M V : ℝ}
variable {J r R : ℕ} {t : ℤ}

def AP (d r l u : ℕ) := (Icc l u).filter fun i => i % d=r
lemma mem_ap {l u : ℕ} : i ∈ AP d r l u ↔ (l ≤ i ∧ i ≤ u) ∧ i % d=r := by
  simp [AP]
lemma ap_shape (d r l u : ℕ) (hd : 0<d) (hs : (AP d r l u).Nonempty) :
    ∃ a, l ≤ a ∧ a+((AP d r l u).card-1)*d ≤ u ∧
      AP d r l u=(range (AP d r l u).card).image (fun i => a+i*d) := by
  let S := AP d r l u
  let a := S.min' hs
  have ha : a ∈ S := min'_mem _ _
  obtain ⟨⟨hl,hu⟩,hr⟩ := mem_ap.mp ha
  let M := (u-a)/d
  have hm : M*d ≤ u-a := Nat.div_mul_le_self _ _
  have he : S=(range (M+1)).image (fun i => a+i*d) := by
    ext t
    rw [mem_image]
    constructor
    · intro ht
      have hta : a≤t := min'_le S _ ht
      obtain ⟨⟨_,htu⟩,htr⟩ := mem_ap.mp ht
      have hdiv : d ∣ t-a := (Nat.modEq_iff_dvd' hta).mp (hr.trans htr.symm)
      obtain ⟨k,hk⟩ := hdiv
      refine ⟨k,mem_range.mpr (Nat.lt_succ_of_le ?_),by rw [mul_comm];omega⟩
      apply (Nat.le_div_iff_mul_le hd).mpr
      rw [mul_comm];omega
    rintro ⟨k,hk,rfl⟩
    have hle := Nat.mul_le_mul_right d (Nat.le_of_lt_succ (mem_range.mp hk))
    rw [mem_ap]
    exact ⟨by omega,by simpa using hr⟩
  have hc : S.card=M+1 := by
    rw [he,card_image_of_injective,card_range]
    intro i j h
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
  change ∃ a, l ≤ a ∧ a+(S.card-1)*d ≤ u ∧ S=_
  exact ⟨a,hl,by rw [hc];simp;omega,by rw [show (AP d r l u).card=M+1 from hc];exact he⟩
end Waves
end

noncomputable section
namespace Waves
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {N n m i j h : ℕ} {x y a b δ : ℝ} {z w : ℂ}
variable {d : ℕ} {F G L H T : ℝ} {f g : ℤ → ℂ}
open Polynomial
variable {p q : ℝ[X]} {M V : ℝ}
variable {J r R : ℕ} {t : ℤ}

lemma ap_card {l u : ℕ} (hd : 0 < d) : ((AP d r l u).card:ℝ) ≤
    1+((u+1-l:ℕ):ℝ)/d := by
  by_cases hs : (AP d r l u).Nonempty
  · obtain ⟨a,h1,h2,_⟩ := ap_shape _ _ _ _ hd hs
    have hc := card_pos.mpr hs
    rw [add_comm (1:ℝ),← sub_le_iff_le_add,le_div_iff₀ (by positivity),
      ← Nat.cast_one (R:=ℝ),← Nat.cast_sub hc]
    exact_mod_cast (by omega : ((AP d r l u).card-1)*d ≤ u+1-l)
  rw [not_nonempty_iff_eq_empty.mp hs,card_empty,Nat.cast_zero]
  positivity

lemma sumBd {ι : Type} {S : Finset ι} {f : ι → ℂ} (hf : ∀ i ∈ S, ‖f i‖ ≤ F) :
    ‖∑ i ∈ S, f i‖ ≤ S.card*F := by
  refine (norm_sum_le _ _).trans ?_
  simpa using sum_le_sum hf

lemma byParts {A W : ℕ → ℂ} (m : ℕ) (hA : ∀ i, ‖A i‖=1)
    (ha : ∀ i, A (i+1) = z*A i) (hw : ∀ i, ‖W i‖ ≤ 2)
    (hd : ∀ i, ‖W (i+1)-W i‖ ≤ F) :
    ‖z-1‖ * ‖∑ i ∈ range m,A i*W i‖ ≤ 4+m*F := by
  have he : (z-1)*(∑ i ∈ range m,A i*W i) =
      (A m*W m-A 0*W 0)-∑ i ∈ range m,A (i+1)*(W (i+1)-W i) := by
    rw [mul_sum,← sum_range_sub (fun i => A i*W i),← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [ha];ring
  rw [← norm_mul,he]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) ?_)
  · rw [norm_mul,norm_mul,hA,hA,one_mul,one_mul]
    linarith [hw m,hw 0]
  rw [← card_range m]
  simp only [card_range]
  apply (sumBd (F:=F) (fun i _ => ?_)).trans
  · rw [card_range]
  rw [norm_mul,hA,one_mul];exact hd i
end Waves
end

noncomputable section
namespace Waves
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {N n m i j h : ℕ} {x y a b δ : ℝ} {z w : ℂ}
variable {d : ℕ} {F G L H T : ℝ} {f g : ℤ → ℂ}
open Polynomial
variable {p q : ℝ[X]} {M V : ℝ}
variable {J r R : ℕ} {t : ℤ}

namespace Frame
variable (X : Frame) (b : Fin X.B)
variable (s : Fin X.h)
def car (i : ℕ) : ℂ := X.θ s^i*X.W b i
lemma car_ap (a : ℕ) {S : Finset ℕ} (hd : 0 < d)
    (he : S=(range S.card).image (fun i => a+i*d)) :
    ‖X.θ s^d-1‖ * ‖∑ i ∈ S,X.car b s i‖ ≤ 4+S.card*(d*(2*(2/X.J))) := by
  have h1 : Function.Injective (fun i => a+i*d) := by
    intro i j h
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
  nth_rw 1 [he]
  rw [sum_image h1.injOn]
  unfold car
  apply byParts (A:=fun i => X.θ s^(a+i*d)) (W:=fun i => ↑(X.W b (a+i*d:ℕ)))
  · intro i; rw [norm_pow,X.θnorm,one_pow]
  · intro i; rw [show a+(i+1)*d=d+(a+i*d) by ring,pow_add]
  · exact fun i => (X.Wsm b).bd _
  intro i
  rw [show a+(i+1)*d=a+i*d+d by ring,Nat.cast_add]
  exact ((X.Wsm b).down (j:=1) X.hp).lip _ _

lemma Zsplit (S : Finset ℕ) :
    ‖∑ i ∈ S,X.Z b s i‖ ≤ 4*X.h/X.u s*‖∑ i ∈ S,X.car b s i‖+
      S.card*(8*X.h*X.u s/X.J) := by
  let g (i : ℕ) := X.θ s^(i:ℤ)*(X.amp2 s*((X.W b i:ℂ)-X.W b (i-1)))
  have he : (∑ i ∈ S,X.Z b s i)=X.fast s*(∑ i ∈ S,X.car b s i)+∑ i ∈ S,g i := by
    rw [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [Zexp,env,car,g,zpow_natCast];ring
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ (sumBd ?_))
  · rw [norm_mul];exact mul_le_mul_of_nonneg_right (X.fast_le s) (norm_nonneg _)
  intro i _
  unfold g;rw [norm_mul,X.θpow,one_mul];exact X.slow_le b s i
end Frame
end Waves
end

noncomputable section
namespace Waves
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {N n m i j h : ℕ} {x y a b δ : ℝ} {z w : ℂ}
variable {d : ℕ} {F G L H T : ℝ} {f g : ℤ → ℂ}
open Polynomial
variable {p q : ℝ[X]} {M V : ℝ}
variable {J r R : ℕ} {t : ℤ}

namespace Frame
variable (X : Frame) (b : Fin X.B)
variable (s : Fin X.h)
lemma car2 (a : ℕ) {S : Finset ℕ} (hd : 0 < d)
    (he : S=(range S.card).image (fun i => a+i*d)) (hs : 4*d ≤ X.u s^2) :
    ‖∑ i ∈ S,X.car b s i‖ ≤ 8*X.u s^2*(1+S.card/X.J) := by
  have hj := X.jp
  have hv : (d:ℝ)/2 ≤ X.u s^2*‖X.θ s^d-1‖ := wave_gap_ap (X.usq s) hs
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (d:ℝ)/2)
  refine (mul_le_mul_of_nonneg_right hv (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (X.car_ap b s a hd he) (sq_nonneg _)).trans ?_
  have hh : (1:ℝ) ≤ d := by exact_mod_cast hd
  simp only [div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (X.u s))]

lemma Zlarge (a : ℕ) {S : Finset ℕ} (hd : 0 < d)
    (he : S=(range S.card).image (fun i => a+i*d)) (hs : 4*d ≤ X.u s^2)
    (h1 : X.u s ≤ √(S.card:ℝ)) (h2 : √(S.card:ℝ)*X.u s ≤ X.J) :
    ‖∑ i ∈ S,X.Z b s i‖ ≤ 72*X.h*√(S.card:ℝ) := by
  have hu := X.upos s
  have hj := X.jp
  refine (X.Zsplit b s S).trans ((add_le_add_left
    (mul_le_mul_of_nonneg_left (X.car2 b s a hd he hs) (by positivity : (0:ℝ) ≤ 4*X.h/X.u s)) _).trans ?_)
  have h3 : S.card*X.u s/X.J ≤ √(S.card:ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have hh := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg (S.card:ℝ))
    rwa [← mul_assoc,← sq,Real.sq_sqrt (Nat.cast_nonneg S.card)] at hh
  calc
    _ = 32*X.h*(X.u s)+40*X.h*(S.card*X.u s/X.J) := by field_simp;ring
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) X.h),
      mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α:=ℝ) X.h)]
end Frame
end Waves
end

noncomputable section
namespace Waves
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {N n m i j h : ℕ} {x y a b δ : ℝ} {z w : ℂ}
variable {d : ℕ} {F G L H T : ℝ} {f g : ℤ → ℂ}
open Polynomial
variable {p q : ℝ[X]} {M V : ℝ}
variable {J r R : ℕ} {t : ℤ}

namespace Frame
variable (X : Frame) (b : Fin X.B)
variable (s : Fin X.h)
lemma Zsmall (S : Finset ℕ) (h1 : √(S.card:ℝ) ≤ 3*X.u s) :
    ‖∑ i ∈ S,X.Z b s i‖ ≤ 72*X.h*√(S.card:ℝ) := by
  have := X.upos s
  refine (sumBd (S:=S) (fun i _ => X.Znorm b s i)).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ this]
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg (S.card:ℝ))
  rw [← sq,Real.sq_sqrt (Nat.cast_nonneg _)] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) X.h)
  linarith only [h3,show 0 ≤ X.h*√(S.card:ℝ)*X.u s by positivity]

lemma Zpiece (d r l u v : ℕ) (hd : 0<d) :
    let S := AP d r l u ∩ Ioc v (v+X.R)
    ‖∑ i ∈ S,X.Z b s i‖ ≤ 72*X.h*√(S.card:ℝ) := by
  intro S
  by_cases h1 : √(S.card:ℝ) ≤ 3*X.u s
  · exact X.Zsmall b s S h1
  have hu := X.upos s
  have hh : 9*X.u s^2 < S.card := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) S.card)]
  have hc : (0:ℝ)<S.card := lt_trans (by positivity) hh
  have hc' : 0<S.card := by exact_mod_cast hc
  have he : S=AP d r (max l (v+1)) (min u (v+X.R)) := by
    ext i;simp only [S,mem_inter,mem_Ioc,mem_ap];omega
  have h2 := ap_shape d r (max l (v+1)) (min u (v+X.R)) hd (by
    rw [← he];exact card_pos.mp hc')
  rw [← he] at h2
  obtain ⟨a,ha,hb,hs⟩ := h2
  apply X.Zlarge b s a hd hs
  · have h3 : ((S.card:ℝ)-1)*d ≤ X.R := by
      rw [← Nat.cast_one (R:=ℝ),← Nat.cast_sub hc']
      exact_mod_cast (by omega : (S.card-1)*d ≤ X.R)
    have h4 : (X.R:ℝ) ≤ (X.u s^2)^2 := by
      rw [X.re,Nat.cast_pow,show 8=2*(2*2) by decide,pow_mul,pow_mul]
      exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) (X.ulo s) _) _
    have h5 : 4*X.u s^2 ≤ S.card-1 := by linarith [X.usq s]
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hu)
    nlinarith [mul_le_mul_of_nonneg_right h5 (Nat.cast_nonneg (α:=ℝ) d)]
  · linarith
  have h6 : (S.card:ℝ) ≤ (X.U:ℝ)^8 := by
    have h := card_le_card (show S ⊆ Ioc v (v+X.R) from inter_subset_right)
    simpa [X.re] using (Nat.cast_le (α:=ℝ)).mpr h
  rw [X.je,Nat.cast_pow,show 7=4+3 by decide,pow_add]
  apply mul_le_mul _ (X.uhi s) hu.le (by positivity)
  exact Real.sqrt_le_iff.mpr ⟨by positivity,by rwa [← pow_mul]⟩
end Frame
end Waves
end

noncomputable section
namespace Waves
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {N n m i j h : ℕ} {x y a b δ : ℝ} {z w : ℂ}
variable {d : ℕ} {F G L H T : ℝ} {f g : ℤ → ℂ}
open Polynomial
variable {p q : ℝ[X]} {M V : ℝ}
variable {J r R : ℕ} {t : ℤ}

namespace Frame
variable (X : Frame) (b : Fin X.B)
variable (s : Fin X.h)
def piece (S : Finset ℕ) := S.filter fun i : ℕ => X.slot b i
lemma piece_sub (S : Finset ℕ) : X.piece b S ⊆ S := filter_subset _ _
lemma zero_out (t : ℤ) (ht : ¬ X.slot b t) : X.Y b s t=0 ∧ X.Z b s t=0 := by
  obtain ⟨ha,hb⟩ := X.Wvan b t ht
  simp [Z,Y,ha,hb]

lemma pair (d r l u : ℕ) (hd : 0<d) :
    let S := AP d r l u
    ‖∑ i ∈ S,X.Z b s i‖ ≤ 144*X.h*√((X.piece b S).card:ℝ) := by
  intro S
  let P v := S ∩ Ioc v (v+X.R)
  have he : X.piece b S=P (X.base b) ∪ P (X.top b) := by
    ext i;rw [piece,mem_filter];simp only [P,slot,mem_union,mem_inter,mem_Ioc]; by_cases h : i ∈ S <;> simp only [h,true_and,false_and,false_or];omega
  have hdj : Disjoint (P (X.base b)) (P (X.top b)) := by
    rw [disjoint_left]
    intro i h1 h2
    simp only [P,mem_inter,mem_Ioc] at h1 h2
    have := X.bounds b
    omega
  have aux (v) (hv : P v ⊆ X.piece b S) :
      ‖∑ i ∈ P v,X.Z b s i‖ ≤ 72*X.h*√((X.piece b S).card:ℝ) := by
    refine (X.Zpiece b s d r l u v hd).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast card_le_card hv))
      (by positivity)
  rw [← sum_subset (X.piece_sub b S) (fun i hi hni => (X.zero_out b s i
    (fun h => hni (mem_filter.mpr ⟨hi,h⟩))).2)]
  nth_rw 1 [he]
  rw [sum_union hdj]
  refine (norm_add_le _ _).trans ?_
  linarith only [aux (X.base b) (by rw [he];exact subset_union_left),
    aux (X.top b) (by rw [he];exact subset_union_right)]

lemma piece_count (S : Finset ℕ) : (∑ b, ((X.piece b S).card:ℝ)) ≤ S.card := by
  have h1 : (↑(univ : Finset (Fin X.B)) : Set (Fin X.B)).PairwiseDisjoint (fun b => X.piece b S) := by
    intro b _ c _ h
    rw [Function.onFun,disjoint_left]
    intro i hi hj
    exact h (X.unique b c i (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  norm_cast
  rw [← card_biUnion h1]
  exact card_le_card (biUnion_subset.mpr fun b _ => X.piece_sub b S)
end Frame
end Waves
end

-- Independent signs, exponential moments, and selection by a penalized average.

noncomputable section
namespace Waves
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {N n m i j h : ℕ} {x y a b δ : ℝ} {z w : ℂ}
variable {d : ℕ} {F G L H T : ℝ} {f g : ℤ → ℂ}
open Polynomial
variable {p q : ℝ[X]} {M V : ℝ}
variable {J r R : ℕ} {t : ℤ}

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
def sign (b : Bool) : ℝ := if b then 1 else -1
lemma abs_sign (b : Bool) : |sign b|=1 := by cases b <;> simp [sign]
lemma sq_sign (b : Bool) : sign b*sign b=1 := by cases b <;> simp [sign]

def score (v : ι → ℝ) (σ : ι → Bool) := ∑ i, sign (σ i)*v i
lemma mgf (v : ι → ℝ) :
    (∑ σ, Real.exp (score v σ)) ≤ (Fintype.card (ι → Bool):ℝ)*Real.exp (∑ i, v i^2/2) := by
  simp only [score,Real.exp_sum]
  rw [← Fintype.prod_sum (κ:=fun _ : ι => Bool) (fun i b => Real.exp (sign b*v i))]
  rw [Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat,
    ← card_univ (α:=ι),← prod_const,← prod_mul_distrib]
  apply prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => (Real.exp_pos _).le)
  intro i _
  rw [Fintype.sum_bool]
  have h1 := Real.cosh_le_exp_half_sq (v i)
  rw [Real.cosh_eq] at h1
  simp only [sign,Bool.false_eq_true,ite_false,ite_true,one_mul,neg_mul]
  linarith

lemma orth (i j : ι) (hne : i≠j) : (∑ σ : ι → Bool, sign (σ i)*sign (σ j))=0 := by
  let e (k : ι) : Equiv.Perm Bool := if k=i then Equiv.boolNot else Equiv.refl _
  let E : Equiv.Perm (ι → Bool) := Equiv.piCongrRight e
  have he (σ : ι → Bool) : sign (E σ i)*sign (E σ j) = -(sign (σ i)*sign (σ j)) := by
    change sign (e i (σ i))*sign (e j (σ j))=_
    simp [e,hne.symm]
    cases σ i <;> cases σ j <;> simp [sign]
  have h1 := Equiv.sum_comp E (fun σ => sign (σ i)*sign (σ j))
  simp only [he,sum_neg_distrib] at h1
  linarith
end Waves
end

noncomputable section
namespace Waves
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {N n m i j h : ℕ} {x y a b δ : ℝ} {z w : ℂ}
variable {d : ℕ} {F G L H T : ℝ} {f g : ℤ → ℂ}
open Polynomial
variable {p q : ℝ[X]} {M V : ℝ}
variable {J r R : ℕ} {t : ℤ}

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
lemma chooseSigns (v : κ → ι → ℝ) (E : (ι → Bool) → ℝ) (hp : 0<x)
    (hc : (Fintype.card κ:ℝ) ≤ x^6)
    (hv : ∀ t, (∑ i, v t i^2 / 2) ≤ Real.log x)
    (hb : ∀ σ, E σ ≤ x^5) (hd : 1 < δ)
    (he : 2*δ*Fintype.card (ι → Bool) ≤ ∑ σ, E σ) :
    ∃ σ, δ ≤ E σ ∧ ∀ t, score (v t) σ ≤ 12*Real.log x := by
  let P (σ : ι → Bool) := ∑ t, Real.exp (score (v t) σ)
  let C : ℝ := Fintype.card (ι → Bool)
  have hC : 0 < C := by unfold C;positivity
  have hP : (∑ σ,P σ) ≤ C*x^7 := by
    unfold P
    rw [sum_comm]
    calc
      _ ≤ ∑ _t : κ,C*x := by
        apply sum_le_sum
        intro t _
        refine (mgf (v t)).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
        exact (Real.exp_le_exp.mpr (hv t)).trans_eq (Real.exp_log hp)
      _ = Fintype.card κ*(C*x) := by simp
      _ ≤ _ := (mul_le_mul_of_nonneg_right hc (by positivity)).trans (le_of_eq (by ring))
  by_contra! hn
  have h1 (σ) : E σ ≤ δ+P σ / x^7 := by
    by_cases h : δ ≤ E σ
    · obtain ⟨t,ht⟩ := hn σ h
      have hh : x^5*x^7 ≤ P σ := by
        calc
          _ = Real.exp (12*Real.log x) := by
            rw [show (12:ℝ)=↑(12:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_log hp]
            ring
          _ ≤ Real.exp (score (v t) σ) := Real.exp_le_exp.mpr ht.le
          _ ≤ _ := single_le_sum (f:=fun i => Real.exp (score (v i) σ))
            (fun i _ => (Real.exp_pos _).le) (mem_univ t)
      exact (hb σ).trans (((le_div_iff₀ (by positivity)).mpr hh).trans
        (le_add_of_nonneg_left (by linarith)))
    have h2 : 0 ≤ P σ := sum_nonneg fun _ _ => (Real.exp_pos _).le
    exact (le_of_not_ge h).trans (le_add_of_nonneg_right (by positivity))
  have h3 := he.trans (sum_le_sum (s:=univ) fun i _ => h1 i)
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_div] at h3
  change 2*δ*C ≤ C*δ+_ at h3
  linarith only [h3,(div_le_iff₀ (by positivity : 0 < x^7)).mpr hP,
    mul_lt_mul_of_pos_right hd hC]
end Waves
end

noncomputable section
namespace Waves
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {N n m i j h : ℕ} {x y a b δ : ℝ} {z w : ℂ}
variable {d : ℕ} {F G L H T : ℝ} {f g : ℤ → ℂ}
open Polynomial
variable {p q : ℝ[X]} {M V : ℝ}
variable {J r R : ℕ} {t : ℤ}

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
def combine (σ : ι → Bool) (v : ι → ℂ) : ℂ := ∑ i, (sign (σ i):ℂ)*v i

lemma mix (v w : ι → ℂ) : (∑ σ, (combine σ v*combine σ w).re) =
    (Fintype.card (ι → Bool):ℝ)*∑ i,(v i*w i).re := by
  have aux (σ) : (combine σ v*combine σ w).re =
      ∑ i,∑ j, sign (σ i)*sign (σ j)*(v i*w j).re := by
    unfold combine
    rw [sum_mul,Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum,Complex.re_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  simp only [aux]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm,sum_eq_single i]
  · simp [sq_sign];ring
  · intro j _ hji
    rw [← sum_mul,orth i j hji.symm,zero_mul]
  simp

lemma norm_sign (b : Bool) : ‖(sign b:ℂ)‖=1 := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_sign]

def proj (b : Bool) : ℂ →ₗ[ℝ] ℝ := if b then Complex.reLm else Complex.imLm
lemma proj_le (b : Bool) (z : ℂ) : |proj b z| ≤ ‖z‖ := by
  cases b
  · exact Complex.abs_im_le_norm _
  exact Complex.abs_re_le_norm _

omit [DecidableEq ι] in
lemma combine_proj (b : Bool) (σ : ι → Bool) (v : ι → ℂ) :
    proj b (combine σ v) = score (fun i => proj b (v i)) σ := by
  rw [combine,map_sum,score]
  refine sum_congr rfl fun i _ => ?_
  rw [← Complex.real_smul,map_smul,smul_eq_mul]
end Waves
end

-- Signed sums of packets. At any index only one block per frequency can contribute.

noncomputable section
namespace Waves
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {N n m i j h : ℕ} {x y a b δ : ℝ} {z w : ℂ}
variable {d : ℕ} {F G L H T : ℝ} {f g : ℤ → ℂ}
open Polynomial
variable {p q : ℝ[X]} {M V : ℝ}
variable {J r R : ℕ} {t : ℤ}

namespace Frame
variable (X : Frame) (b : Fin X.B)
abbrev IX := Fin X.h × Fin X.B
abbrev Signs := X.IX → Bool
variable (σ : X.Signs)
def valY (t : ℤ) := combine σ (fun i : X.IX => X.Y i.2 i.1 t)
def valZ (t : ℤ) := combine σ (fun i : X.IX => X.Z i.2 i.1 t)
def partY (s : Fin X.h) (t : ℤ) := ∑ b, (sign (σ (s,b)):ℂ)*X.Y b s t
def partZ (s : Fin X.h) (t : ℤ) := ∑ b, (sign (σ (s,b)):ℂ)*X.Z b s t
lemma expandY (t : ℤ) : X.valY σ t=∑ s,X.partY σ s t := by
  rw [valY,combine,Fintype.sum_prod_type];rfl
lemma expandZ (t : ℤ) : X.valZ σ t=∑ s,X.partZ σ s t := by
  rw [valZ,combine,Fintype.sum_prod_type];rfl
lemma part_diff (s : Fin X.h) (t : ℤ) :
    X.partZ σ s t=X.partY σ s t-X.partY σ s (t-1) := by
  simp only [partZ,Z,mul_sub,sum_sub_distrib,partY]
lemma total_diff (t : ℤ) : X.valZ σ t=X.valY σ t-X.valY σ (t-1) := by
  simp only [expandZ,part_diff,sum_sub_distrib,expandY]

lemma part_bd (t : ℤ) {v : Fin X.B → ℂ} (h0 : 0 ≤ F)
    (hv : ∀ b, ‖v b‖ ≤ F) (hz : ∀ b, ¬ X.slot b t → v b=0) : ‖∑ b,v b‖ ≤ F := by
  by_cases h : ∃ b,X.slot b t
  · obtain ⟨b,hb⟩ := h
    rw [sum_eq_single b]
    · exact hv b
    · exact fun c _ hn => hz c fun hc => hn (X.unique c b t hc hb)
    simp
  rw [sum_eq_zero (fun b _ => hz b fun hb => h ⟨b,hb⟩),norm_zero];exact h0

lemma partY_bd (s : Fin X.h) (t : ℤ) : ‖X.partY σ s t‖ ≤ 4*X.h*X.u s := by
  have := X.upos s
  apply X.part_bd t (by positivity)
  · intro b; rw [norm_mul,norm_sign,one_mul];exact X.Ynorm b s t
  intro b hb;rw [(X.zero_out b s t hb).1,mul_zero]

lemma partZ_bd (s : Fin X.h) (t : ℤ) : ‖X.partZ σ s t‖ ≤ 16*X.h/X.u s := by
  have := X.upos s
  apply X.part_bd t (by positivity)
  · intro b; rw [norm_mul,norm_sign,one_mul];exact X.Znorm b s t
  intro b hb;rw [(X.zero_out b s t hb).2,mul_zero]
end Frame
end Waves
end

noncomputable section
namespace Waves
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {N n m i j h : ℕ} {x y a b δ : ℝ} {z w : ℂ}
variable {d : ℕ} {F G L H T : ℝ} {f g : ℤ → ℂ}
open Polynomial
variable {p q : ℝ[X]} {M V : ℝ}
variable {J r R : ℕ} {t : ℤ}

namespace Frame
variable (X : Frame) (b : Fin X.B)
variable (σ : X.Signs)
lemma rn : X.R ≤ X.N := by
  rw [X.ne]
  have := Nat.le_mul_of_pos_right X.R X.bp
  omega
lemma un : (X.U:ℝ)^8 ≤ X.N := by
  exact_mod_cast X.re.symm.le.trans X.rn
lemma un' : (X.U:ℝ) ≤ X.N := by
  exact (le_self_pow₀ (by linarith [X.U2]) (by decide : 8≠0)).trans X.un
lemma n128 : 128 ≤ (X.N:ℝ) := by nlinarith [X.h1,X.Uh,X.un']
lemma hlog : (X.h:ℝ) ≤ Real.log X.N := by
  have := X.up
  have hh := Real.log_le_log (by positivity) X.un
  rw [X.ue,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Real.log_pow] at hh
  norm_num at hh
  nlinarith [Real.log_two_gt_d9,X.h1]

lemma oneZ (t : ℤ) : ‖X.valZ σ t‖ ≤ 1 := by
  rw [expandZ]
  have := X.up
  apply le_trans (b:=((univ : Finset (Fin X.h)).card:ℝ)*(16*X.h/(X.U:ℝ)^2))
  · apply sumBd
    intro s _
    exact (X.partZ_bd σ s t).trans (div_le_div_of_nonneg_left (by positivity)
      (by positivity) (X.ulo s))
  rw [card_univ,Fintype.card_fin,← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith [X.Uh,X.U2]

lemma Yle (t : ℤ) : ‖X.valY σ t‖ ≤ 4*(X.h:ℝ)^2*(X.U:ℝ)^3 := by
  rw [expandY]
  apply le_trans (b:=((univ : Finset (Fin X.h)).card:ℝ)*(4*X.h*(X.U:ℝ)^3))
  · apply sumBd
    intro s _
    exact (X.partY_bd σ s t).trans (mul_le_mul_of_nonneg_left (X.uhi s) (by positivity))
  rw [card_univ,Fintype.card_fin]
  exact le_of_eq (by ring)
lemma Yn (t : ℤ) : ‖X.valY σ t‖ ≤ X.N := by
  refine (X.Yle σ t).trans (le_trans ?_ X.un)
  calc
    _ ≤ (X.U:ℝ)*(X.U:ℝ)^3 := mul_le_mul_of_nonneg_right (by nlinarith [X.Uh]) (by positivity)
    _ = (X.U:ℝ)^4 := by ring
    _ ≤ _ := pow_le_pow_right₀ (by linarith [X.U2]) (by decide)
end Frame
end Waves
end

noncomputable section
namespace Waves
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {N n m i j h : ℕ} {x y a b δ : ℝ} {z w : ℂ}
variable {d : ℕ} {F G L H T : ℝ} {f g : ℤ → ℂ}
open Polynomial
variable {p q : ℝ[X]} {M V : ℝ}
variable {J r R : ℕ} {t : ℤ}

namespace Frame
variable (X : Frame) (b : Fin X.B)
variable (σ : X.Signs)
def gain : ℝ := ∑ i ∈ Icc 1 X.N,(X.valZ σ i*X.valY σ ((X.N:ℤ)-i)).re
def target : ℝ := (X.h:ℝ)^3*X.N/128

lemma target1 : 1 < X.target := by
  have h1 : 1 ≤ (X.h:ℝ)^3 := one_le_pow₀ X.h1
  have h2 : 128 < (X.N:ℝ) := by
    have hh : (2:ℝ)^8 ≤ X.N := (pow_le_pow_left₀ (by norm_num) X.U2 8).trans X.un
    norm_num at hh;exact_mod_cast (show 128 < X.N by omega)
  unfold target;nlinarith

lemma gain_le : X.gain σ ≤ (X.N:ℝ)^5 := by
  unfold gain
  calc
    _ ≤ ∑ _i ∈ Icc 1 X.N, (X.N:ℝ) := by
      apply sum_le_sum
      intro i _
      apply (Complex.re_le_norm _).trans
      rw [norm_mul]
      exact (mul_le_mul (X.oneZ σ _) (X.Yn σ _) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul _)
    _ = (X.N:ℝ)^2 := by simp [pow_two]
    _ ≤ _ := pow_le_pow_right₀ (by linarith [X.n128]) (by decide)

lemma expected : 2*X.target*Fintype.card X.Signs ≤ ∑ σ,X.gain σ := by
  unfold gain valZ valY
  rw [sum_comm]
  unfold Signs
  simp only [mix,← mul_sum]
  rw [mul_comm (2*X.target)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [sum_comm]
  refine le_trans ?_ (sum_le_sum (s:=univ) fun i (_ : i ∈ (univ : Finset X.IX)) =>
    X.diag_sum i.2 i.1)
  rw [sum_const,card_univ,nsmul_eq_mul,target]
  simp only [IX,Fintype.card_prod,Fintype.card_fin,X.ne,X.r4]
  push_cast
  exact le_of_eq (by ring)
end Frame
end Waves
end

-- Control both coordinates on all progressions simultaneously.

noncomputable section
namespace Waves
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {N n m i j h : ℕ} {x y a b δ : ℝ} {z w : ℂ}
variable {d : ℕ} {F G L H T : ℝ} {f g : ℤ → ℂ}
open Polynomial
variable {p q : ℝ[X]} {M V : ℝ}
variable {J r R : ℕ} {t : ℤ}

namespace Frame
variable (X : Frame) (b : Fin X.B)
def noise (S : Finset ℕ) : ℝ := 144*X.h*√(1+(S.card:ℝ))
lemma noise_pos (S : Finset ℕ) : 0 < X.noise S := by
  unfold noise;have := X.hp;positivity
def test (S : Finset ℕ) (p e : Bool) (i : X.IX) :=
  sign e*proj p (∑ j ∈ S,X.Z i.2 i.1 j)/X.noise S
lemma variance (d r l u : ℕ) (hd : 0<d) (p e : Bool) :
    let S := AP d r l u
    (∑ i,X.test S p e i^2/2) ≤ Real.log X.N := by
  intro S
  rw [Fintype.sum_prod_type]
  refine le_trans (b:=∑ _s : Fin X.h,(1:ℝ)) (sum_le_sum (fun s _ => ?_))
    (by simpa using X.hlog)
  have hh := X.noise_pos S
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hh)
  rw [sum_mul,one_mul]
  calc
    _ ≤ ∑ b,(144*(X.h:ℝ))^2*(X.piece b S).card := by
      apply sum_le_sum
      intro b _
      have h1 := (proj_le p _).trans (X.pair b s d r l u hd)
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)] at h2
      rw [test,div_pow,mul_pow,← sq_abs (sign e),abs_sign,one_pow,one_mul]
      field_simp
      linarith [sq_nonneg (proj p (∑ j ∈ S,X.Z b s j))]
    _ ≤ _ := by
      rw [← mul_sum,noise,mul_pow (144*(X.h:ℝ)),Real.sq_sqrt (by positivity)]
      exact mul_le_mul_of_nonneg_left ((X.piece_count S).trans (le_add_of_nonneg_left zero_le_one))
        (sq_nonneg _)
end Frame
end Waves
end

noncomputable section
namespace Waves
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {N n m i j h : ℕ} {x y a b δ : ℝ} {z w : ℂ}
variable {d : ℕ} {F G L H T : ℝ} {f g : ℤ → ℂ}
open Polynomial
variable {p q : ℝ[X]} {M V : ℝ}
variable {J r R : ℕ} {t : ℤ}

namespace Frame
variable (X : Frame) (b : Fin X.B)
variable (σ : X.Signs)
abbrev Tests := Fin X.N × Fin X.N × Fin X.N × Fin X.N × Bool × Bool
def suite (q : X.Tests) := X.test
  (AP (q.1.val+1) q.2.1.val (q.2.2.1.val+1) (q.2.2.2.1.val+1)) q.2.2.2.2.1 q.2.2.2.2.2
def good := X.target ≤ X.gain σ ∧ ∀ q,score (X.suite q) σ ≤ 12*Real.log X.N
lemma possible : ∃ σ,X.good σ := by
  have hh : (Fintype.card X.Tests:ℝ) ≤ (X.N:ℝ)^6 := by
    simp only [Tests,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    push_cast
    have h1 : (4:ℝ) ≤ (X.N:ℝ)^2 := by nlinarith [X.n128]
    linarith only [mul_le_mul_of_nonneg_left h1 (show (0:ℝ)≤(X.N:ℝ)^4 by positivity)]
  exact chooseSigns X.suite X.gain (by linarith [X.n128]) hh
    (fun _ => X.variance _ _ _ _ (Nat.succ_pos _) _ _) X.gain_le X.target1 X.expected

def seq (p : Bool) (i : ℕ) : ℝ := proj p (X.valZ σ i)
lemma test_eq (S : Finset ℕ) (p e : Bool) :
    score (X.test S p e) σ = sign e*(∑ i ∈ S,X.seq σ p i)/X.noise S := by
  have he : (∑ i ∈ S,X.seq σ p i)=
      proj p (combine σ (fun k : X.IX => ∑ i ∈ S,X.Z k.2 k.1 i)) := by
    unfold seq valZ combine
    rw [← map_sum,sum_comm]
    simp only [mul_sum]
  rw [he,combine_proj,score,score,mul_sum,sum_div]
  refine sum_congr rfl fun i _ => ?_
  unfold test;ring

lemma tested (hσ : X.good σ) (d r l u : ℕ) (hd : 0<d) (hu : d ≤ X.N)
    (hr : r<d) (hl : 1≤l) (hlu : l≤u) (hn : u≤X.N) (p : Bool) :
    |∑ i ∈ AP d r l u,X.seq σ p i| ≤ 12*Real.log X.N*X.noise (AP d r l u) := by
  have aux (e : Bool) := hσ.2 (⟨d-1,by omega⟩,⟨r,by omega⟩,⟨l-1,by omega⟩,
    ⟨u-1,by omega⟩,p,e)
  simp only [suite,Nat.sub_add_cancel hd,Nat.sub_add_cancel hl,Nat.sub_add_cancel (hl.trans hlu),
    test_eq,div_le_iff₀ (X.noise_pos _)] at aux
  exact abs_le.mpr ⟨by simpa [sign,neg_le] using aux false,by simpa [sign] using aux true⟩
end Frame
end Waves
end

noncomputable section
namespace Waves
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {N n m i j h : ℕ} {x y a b δ : ℝ} {z w : ℂ}
variable {d : ℕ} {F G L H T : ℝ} {f g : ℤ → ℂ}
open Polynomial
variable {p q : ℝ[X]} {M V : ℝ}
variable {J r R : ℕ} {t : ℤ}

namespace Frame
variable (X : Frame) (b : Fin X.B)
variable (σ : X.Signs)
lemma ap_ok (hσ : X.good σ) (d r l u : ℕ) (hd : 0<d) (hu : d^2 ≤ X.N)
    (hr : r<d) (hl : 1≤l) (hlu : l≤u) (hn : u≤X.N) (p : Bool) :
    |∑ i ∈ AP d r l u,X.seq σ p i| ≤
      1000000*√(1+((u+1-l:ℕ):ℝ)/d)*(Real.log X.N)^2 := by
  have hh := (Nat.le_self_pow (by decide : 2≠0) d).trans hu
  refine (X.tested σ hσ d r l u hd hh hr hl hlu hn p).trans ?_
  have hs : √(1+((AP d r l u).card:ℝ)) ≤ 2*√(1+((u+1-l:ℕ):ℝ)/d) := by
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    refine ⟨by positivity,?_⟩
    linarith [ap_card (r:=r) (l:=l) (u:=u) hd,show 0 ≤ ((u+1-l:ℕ):ℝ)/d by positivity]
  have hp := (Nat.cast_nonneg (α:=ℝ) X.h).trans X.hlog
  rw [noise]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul_of_nonneg_left X.hlog (by norm_num : (0:ℝ)≤144)) hs
      (Real.sqrt_nonneg _) (by positivity)) (by positivity : (0:ℝ)≤12*Real.log X.N)).trans ?_
  linarith only [show 0 ≤ √(1+((u+1-l:ℕ):ℝ)/d)*(Real.log X.N)^2 by positivity]

lemma endY (i : ℕ) (hi : i=0 ∨ i=X.N) : X.valY σ i=0 := by
  unfold valY combine
  apply sum_eq_zero
  intro k _
  dsimp only
  rw [(X.zero_out k.2 k.1 i (fun h => by have := X.inside k.2 i h;omega)).1,mul_zero]

lemma sum_seq (p : Bool) (l u : ℕ) (hle : l≤u) : (∑ i ∈ Ioc l u,X.seq σ p i)=
    proj p (X.valY σ u-X.valY σ l) := by
  unfold seq
  rw [← map_sum]
  congr 1
  rw [show Ioc l u=Ico (l+1) (u+1) by ext;simp, ← sum_Ico_add' _ _ _ 1]
  simpa [total_diff] using sum_Ico_sub (fun i : ℕ => X.valY σ i) hle
end Frame
end Waves
end

-- A telescoping estimate over dyadic frequencies gives the interval energy bound.

noncomputable section
namespace Waves
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {N n m i j h : ℕ} {x y a b δ : ℝ} {z w : ℂ}
variable {d : ℕ} {F G L H T : ℝ} {f g : ℤ → ℂ}
open Polynomial
variable {p q : ℝ[X]} {M V : ℝ}
variable {J r R : ℕ} {t : ℤ}

def potential (a x : ℝ) := a*x/(a+x)

lemma spread (ha : 0<a) (hx : 0<x) (hH : 0 ≤ H)
    (h1 : y ≤ 8*H*x) (h2 : y ≤ a^2*(16*H/x)) :
    y ≤ 96*H*(potential a (2*x)-potential a x) := by
  have he : potential a (2*x)-potential a x=a^2*x/((a+2*x)*(a+x)) := by
    unfold potential;field_simp;ring
  rw [he]
  rcases le_total x a with hl|hl
  · refine h1.trans ?_
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    have h3 : (a+2*x)*(a+x) ≤ 6*a^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left h3 (show 0≤8*H*x by positivity),
      show 0 ≤ H*a^2*x by positivity]
  refine h2.trans ?_
  rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ hx (by positivity)]
  have h3 : (a+2*x)*(a+x) ≤ 6*x^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left h3 (show 0≤16*H*a^2 by positivity)]

lemma telescope (n : ℕ) (ha : 0<a) (hx : 0<x) :
    (∑ s : Fin n, (potential a (2*(x*2^s.val))-potential a (x*2^s.val))) ≤ a := by
  rw [Fin.sum_univ_eq_sum_range (fun i => potential a (2*(x*2^i))-potential a (x*2^i))]
  have h1 := sum_range_sub (fun i => potential a (x*2^i)) n
  simp only [show ∀ i : ℕ, x*2^(i+1)=2*(x*2^i) by intro i;ring] at h1
  rw [h1]
  unfold potential
  apply sub_le_self _ (by positivity) |>.trans
  rw [div_le_iff₀ (by positivity)]
  nlinarith
end Waves
end

noncomputable section
namespace Waves
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {N n m i j h : ℕ} {x y a b δ : ℝ} {z w : ℂ}
variable {d : ℕ} {F G L H T : ℝ} {f g : ℤ → ℂ}
open Polynomial
variable {p q : ℝ[X]} {M V : ℝ}
variable {J r R : ℕ} {t : ℤ}

namespace Frame
variable (X : Frame) (b : Fin X.B)
variable (σ : X.Signs)
lemma part_sum (s : Fin X.h) (l u k : ℕ) (hl : l≤u) (hu : u≤l+k) (hk : 0<k) :
    ‖X.partY σ s u-X.partY σ s l‖ ≤ 96*X.h*
      (potential √(k:ℝ) (2*X.u s)-potential √(k:ℝ) (X.u s)) := by
  apply spread (by positivity) (X.upos s) (by positivity)
  · refine (norm_sub_le _ _).trans ?_
    linarith only [X.partY_bd σ s u,X.partY_bd σ s l]
  have he : (∑ i ∈ Ico l u,X.partZ σ s (i+1))=X.partY σ s u-X.partY σ s l := by
    simpa [part_diff] using sum_Ico_sub (fun i : ℕ => X.partY σ s i) hl
  rw [← he,Real.sq_sqrt (Nat.cast_nonneg _)]
  have := X.upos s
  refine (sumBd (S:=Ico l u) (fun i _ => X.partZ_bd σ s (i+1))).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [Nat.card_Ico];exact_mod_cast (show u-l≤k by omega)

lemma short (l u k : ℕ) (hl : l≤u) (hu : u≤l+k) (hk : 0<k) :
    ‖X.valY σ u-X.valY σ l‖ ≤ 96*X.h*√(k:ℝ) := by
  rw [expandY,expandY,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun s _ => X.part_sum σ s l u k hl hu hk)).trans ?_)
  rw [← mul_sum]
  have := X.up
  exact mul_le_mul_of_nonneg_left (telescope X.h (by positivity)
    (by positivity : 0<(X.U:ℝ)^2)) (by positivity)

lemma long (l u : ℕ) : ‖X.valY σ u-X.valY σ l‖ ≤ (X.U:ℝ)^4 := by
  refine (norm_sub_le _ _).trans ((add_le_add (X.Yle σ u) (X.Yle σ l)).trans ?_)
  have hh : 8*(X.h:ℝ)^2 ≤ X.U := by linarith [X.Uh,sq_nonneg (X.h:ℝ)]
  linarith only [mul_le_mul_of_nonneg_right hh (show 0≤(X.U:ℝ)^3 by positivity)]
end Frame
end Waves
end

noncomputable section
namespace Waves
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {N n m i j h : ℕ} {x y a b δ : ℝ} {z w : ℂ}
variable {d : ℕ} {F G L H T : ℝ} {f g : ℤ → ℂ}
open Polynomial
variable {p q : ℝ[X]} {M V : ℝ}
variable {J r R : ℕ} {t : ℤ}

namespace Frame
variable (X : Frame) (b : Fin X.B)
variable (σ : X.Signs)
lemma interval {k : ℕ} (hk : 1≤k) (hk' : k≤X.N)
    (hN : (X.U:ℝ)^10 ≤ X.N) (p : Bool) (x : ℕ) :
    |∑ i ∈ Ioc (x-k) (min x X.N), X.seq σ p i| ≤
      96*√(k:ℝ)*Real.log (2*X.N/(k:ℝ)) := by
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  have hn : (k:ℝ) ≤ X.N := by exact_mod_cast hk'
  have h2 : 1/2 ≤ Real.log (2*X.N/(k:ℝ)) := by
    refine le_trans (b:=Real.log 2) (by linarith [Real.log_two_gt_d9]) ?_
    exact Real.log_le_log (by norm_num) ((le_div_iff₀ hp).mpr (by linarith))
  have hh : 0 ≤ Real.log (2*X.N/(k:ℝ)) := by linarith
  by_cases hl : x-k ≤ min x X.N
  · rw [sum_seq _ _ _ _ _ hl]
    apply (proj_le _ _).trans
    rcases le_total (k:ℝ) ((X.U:ℝ)^8) with h|h
    · have := X.up
      have h3 : (X.h:ℝ) ≤ Real.log (2*X.N/(k:ℝ)) := by
        apply le_trans _ (Real.log_le_log (by positivity : 0<(X.U:ℝ)^2)
          ((le_div_iff₀ hp).mpr ?_))
        · rw [X.ue,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Real.log_pow]
          push_cast;nlinarith [Real.log_two_gt_d9,X.h1]
        linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (X.U:ℝ)),hN,
          Nat.cast_nonneg (α:=ℝ) X.N]
      refine (X.short σ _ _ k hl (by omega) hk).trans ?_
      linarith only [mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg (k:ℝ))]
    apply (X.long σ _ _).trans
    have h4 : (X.U:ℝ)^4 ≤ √(k:ℝ) :=
      Real.le_sqrt_of_sq_le (by rwa [← pow_mul])
    nlinarith [Real.sqrt_nonneg (k:ℝ)]
  rw [Ioc_eq_empty_of_le (by omega),sum_empty,abs_zero]
  positivity
end Frame
end Waves
end

noncomputable section
namespace Waves
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {N n m i j h : ℕ} {x y a b δ : ℝ} {z w : ℂ}
variable {d : ℕ} {F G L H T : ℝ} {f g : ℤ → ℂ}
open Polynomial
variable {p q : ℝ[X]} {M V : ℝ}
variable {J r R : ℕ} {t : ℤ}

def S := fun (N t : ℕ) (a : ℕ → ℝ) =>
 ∑ i ∈ Finset.Icc 1 N, a i * ∑ j ∈ Finset.Icc 1 (min N (t-i)), a j
def E := fun (N : ℕ) (B : ℝ) (a : ℕ → ℝ) =>
 ∀ h ∈ Finset.Icc 1 N, (∑ x ∈ Finset.Icc 1 (2*N),
 (∑ i ∈ Finset.Ioc (x-h) (min x N), a i)^2) ≤ B*h*N*(Real.log (2*(N:ℝ)/h))^2
def mom := fun (N : ℕ) (a : ℕ → ℝ) (k : ℕ) (p : Polynomial ℝ) =>
 (∑ i ∈ Finset.Icc 1 (N-k), p.eval ((2*(i:ℝ)+k)/(2*N))*a i*a (i+k))/(N:ℝ)
def ok := fun (N : ℕ) (B : ℝ) (a : ℕ → ℝ) =>
 E N B a ∧ (∑ i ∈ Finset.Icc 1 N, a i)=0 ∧ (∀ i ∈ Finset.Icc 1 N, |a i| ≤ 1) ∧
 ∀ d r l u : ℕ, 1 ≤ d → d^2 ≤ N → r < d → 1 ≤ l → l ≤ u → u ≤ N →
 |∑ i ∈ (Finset.Icc l u).filter (fun i => i % d=r), a i| ≤
  B*Real.sqrt (1+((u+1-l:ℕ):ℝ)/d)*(Real.log N)^2

namespace Frame
variable (X : Frame) (σ : X.Signs) (p : Bool)
lemma energy (hN : (X.U:ℝ)^10 ≤ X.N) : E X.N 1000000 (X.seq σ p) := by
  intro k hk
  obtain ⟨hk,hk'⟩ := mem_Icc.mp hk
  calc
    _ ≤ ∑ _i ∈ Icc 1 (2*X.N), (96*√(k:ℝ)*Real.log (2*X.N/(k:ℝ)))^2 := by
      apply sum_le_sum
      intro i _
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (X.interval σ hk hk' hN p i) 2
    _ ≤ _ := by
      rw [sum_const,Nat.card_Icc,nsmul_eq_mul,Nat.add_sub_cancel,mul_pow,
        mul_pow (96:ℝ),Real.sq_sqrt (Nat.cast_nonneg _)]
      push_cast
      linarith only [show 0 ≤ (k:ℝ)*X.N*(Real.log (2*X.N/(k:ℝ)))^2 by positivity]

lemma prefix_seq (u : ℕ) : (∑ i ∈ Icc 1 u, X.seq σ p i)=proj p (X.valY σ u) := by
  rw [show Icc 1 u=Ioc 0 u by ext;simp;omega,X.sum_seq σ p 0 u (Nat.zero_le _),
    X.endY σ 0 (Or.inl rfl),sub_zero]

lemma ok_seq (hσ : X.good σ) (hN : (X.U:ℝ)^10 ≤ X.N) :
    ok X.N 1000000 (X.seq σ p) := by
  refine ⟨X.energy σ p hN,?_,?_,fun d r l u hd hu hr hl hlu hn =>
    X.ap_ok σ hσ d r l u hd hu hr hl hlu hn p⟩
  · rw [prefix_seq,endY _ _ _ (Or.inr rfl),map_zero]
  intro i _
  exact (proj_le p _).trans (X.oneZ σ i)
end Frame
end Waves
end

-- The two real sequences are the coordinates of Z. Their moment difference uses Z times Z.

noncomputable section
namespace Waves
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {N n m i j h : ℕ} {x y a b δ : ℝ} {z w : ℂ}
variable {d : ℕ} {F G L H T : ℝ} {f g : ℤ → ℂ}
open Polynomial
variable {p q : ℝ[X]} {M V : ℝ}
variable {J r R : ℕ} {t : ℤ}

namespace Frame
variable (X : Frame) (b : Fin X.B)
variable (σ : X.Signs)
lemma gain_eq : S X.N X.N (X.seq σ true)-S X.N X.N (X.seq σ false) = X.gain σ := by
  unfold S gain
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [min_eq_right (Nat.sub_le _ _),prefix_seq,prefix_seq,
    Nat.cast_sub (mem_Icc.mp hi).2,Complex.mul_re]
  rfl

lemma target_bound (hσ : X.good σ) (hT : 0<T) (hN : Real.log X.N ≤ T*X.h) :
    (1/(128*T^3))*X.N*(Real.log X.N)^3 ≤
      |S X.N X.N (X.seq σ true)-S X.N X.N (X.seq σ false)| := by
  rw [gain_eq]
  refine le_trans ?_ (hσ.1.trans (le_abs_self _))
  unfold target
  have h1 := pow_le_pow_left₀ (le_trans (Nat.cast_nonneg (α:=ℝ) _) X.hlog) hN 3
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) X.N)]

def kernel (p : ℝ[X]) (k : ℕ) (i : ℕ) := p.eval ((2*(i:ℝ)+k)/(2*X.N))
def mixed (p : ℝ[X]) (k : ℕ) :=
  ∑ i ∈ Icc 1 (X.N-k), (X.kernel p k i:ℂ)*X.valZ σ i*X.valZ σ (i+k:ℕ)
lemma mom_eq (k : ℕ) (p : ℝ[X]) :
    mom X.N (X.seq σ true) k p-mom X.N (X.seq σ false) k p =
    (X.mixed σ p k).re/X.N := by
  unfold mom mixed
  rw [← sub_div,← sum_sub_distrib,Complex.re_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul, add_zero,sub_zero]
  rfl

lemma momB (k : ℕ) (_hk : k<X.N) (p : ℝ[X])
    (hv : ∀ x ∈ Set.Icc (0:ℝ) 1, |p.eval x| ≤ 1) :
    |mom X.N (X.seq σ true) k p-mom X.N (X.seq σ false) k p| ≤ 1 := by
  have hn := X.np
  rw [mom_eq,abs_div,abs_of_pos (by positivity : 0<(X.N:ℝ)),div_le_iff₀ (by positivity),one_mul]
  refine (Complex.abs_re_le_norm _).trans ?_
  unfold mixed
  apply le_trans (b:=((Icc 1 (X.N-k)).card:ℝ)*1)
  · apply sumBd
    intro i hi
    have := mem_Icc.mp hi
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have h1 : |X.kernel p k i| ≤ 1 := by
      refine hv _ ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
      rw [one_mul]; exact_mod_cast (by omega : 2*i+k≤2*X.N)
    exact (mul_le_mul ((mul_le_mul h1 (X.oneZ σ _) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _)) (X.oneZ σ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  rw [mul_one,Nat.card_Icc,Nat.add_sub_cancel]
  exact_mod_cast Nat.sub_le X.N k
end Frame
end Waves
end

noncomputable section
namespace Waves
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {N n m i j h : ℕ} {x y a b δ : ℝ} {z w : ℂ}
variable {d : ℕ} {F G L H T : ℝ} {f g : ℤ → ℂ}
open Polynomial
variable {p q : ℝ[X]} {M V : ℝ}
variable {J r R : ℕ} {t : ℤ}

namespace Frame
variable (X : Frame) (b : Fin X.B)
variable (s : Fin X.h)
lemma ampN : 8*X.h*X.u s ≤ (X.N:ℝ) := by
  have h1 : 8*(X.h:ℝ) ≤ X.U := by nlinarith [X.h1,X.Uh]
  have := X.upos s
  refine (mul_le_mul h1 (X.uhi s) this.le (by positivity)).trans (le_trans ?_ X.un)
  rw [← pow_succ']
  exact pow_le_pow_right₀ (by linarith [X.U2]) (by decide)
lemma env_smooth : Sm X.h (2/X.J) X.N (X.env b s) := by
  have hh := X.Wsm b
  have he := (hh.scale (X.A s)).add ((hh.shift (-1)).scale (-X.amp2 s))
  have ha : X.env b s=(fun t => X.A s*X.W b t+(-X.amp2 s)*X.W b (t+-1)) := by
    ext1 t
    unfold env fast amp2
    rw [sub_eq_add_neg t]
    field_simp [X.θne s]
    ring
  rw [ha]
  apply he.mono _ (by positivity)
  rw [norm_neg]
  linarith only [X.Anorm s,X.amp2_le s,X.ampN s]
lemma env_loc (t : ℤ) (he : X.env b s t≠0) : (X.N:ℤ)<4*t ∧ 4*t ≤ 3*X.N := by
  apply X.inside b t
  by_contra hn
  obtain ⟨h1,h2⟩ := X.Wvan b t hn
  simp [env,h1,h2] at he

lemma IXle : (Fintype.card X.IX:ℝ) ≤ (X.N:ℝ)^2 := by
  have h1 : X.h ≤ X.N := by
    have hh : (X.h:ℝ) ≤ X.N := by nlinarith [X.h1,X.Uh,X.un']
    exact_mod_cast hh
  have h2 : X.B ≤ X.N := by
    have hh := Nat.le_mul_of_pos_left X.B X.Rp
    rw [X.ne];omega
  unfold IX;rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,pow_two]
  exact_mod_cast Nat.mul_le_mul h1 h2
end Frame
end Waves
end

-- Each pair of packets admits repeated summation by parts uniformly in the lag.

noncomputable section
namespace Waves
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {N n m i j h : ℕ} {x y a b δ : ℝ} {z w : ℂ}
variable {d : ℕ} {F G L H T : ℝ} {f g : ℤ → ℂ}
open Polynomial
variable {p q : ℝ[X]} {M V : ℝ}
variable {J r R : ℕ} {t : ℤ}

namespace Frame
variable (X : Frame) (b : Fin X.B)
structure Setup (n d : ℕ) : Prop where
  npos : 0<n
  dsmall : d≤X.h
  pad : d*(n*(X.R:ℝ)+3)+1 ≤ (X.N:ℝ)/4
  harm : 8/(X.R:ℝ)*(harmonic n:ℝ) ≤ 1/(X.J:ℝ)

variable (a c : X.IX) (k : ℕ)
def envelope (t : ℤ) := X.env a.2 a.1 t*X.env c.2 c.1 (t+k)

lemma interior_mom (hk : k < X.N) (h : X.Setup n d)
    (hq : ∀ t, q.eval t=p.eval (k/(2*(X.N:ℝ))+1/X.N*t))
    (hv : ∀ x ∈ Set.Icc (0:ℝ) 1, |p.eval x| ≤ 1) :
    Interior (X.N-k) d n X.R 1 (X.envelope a c k) q := by
  intro t ht
  have ht1 : (X.N:ℝ)<4*(t:ℝ) := by
    exact_mod_cast (X.env_loc a.2 a.1 t (left_ne_zero_of_mul ht)).1
  have ht2 : 4*((t:ℝ)+k) ≤ 3*X.N := by
    exact_mod_cast (X.env_loc c.2 c.1 (t+k) (right_ne_zero_of_mul ht)).2
  have hn := X.np
  have hd := h.pad
  constructor
  · linarith [show (0:ℝ)≤d*n*(X.R:ℝ) by positivity,Nat.cast_nonneg (α:=ℝ) d]
  rw [Nat.cast_sub hk.le]
  refine ⟨by linarith [Nat.cast_nonneg (α:=ℝ) X.N],fun y hy => ?_⟩
  rw [hq,show k/(2*(X.N:ℝ))+1/X.N*y=(2*y+k)/(2*X.N) by field_simp;ring]
  apply hv
  rw [Set.mem_Icc,div_le_iff₀ (by positivity)]
  rw [abs_le] at hy
  have := Nat.cast_nonneg (α:=ℝ) k
  exact ⟨div_nonneg (by linarith) (by positivity),by linarith⟩

lemma smooth_mom (h : X.Setup n d) :
    Sm d (4/X.J) ((X.N:ℝ)^2) (X.envelope a c k) := by
  have hh := (X.env_smooth a.2 a.1).prod ((X.env_smooth c.2 c.1).shift k)
  rw [show 2/(X.J:ℝ)+2/X.J=4/X.J by ring,← sq] at hh
  exact hh.down h.dsmall
end Frame
end Waves
end

noncomputable section
namespace Waves
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {N n m i j h : ℕ} {x y a b δ : ℝ} {z w : ℂ}
variable {d : ℕ} {F G L H T : ℝ} {f g : ℤ → ℂ}
open Polynomial
variable {p q : ℝ[X]} {M V : ℝ}
variable {J r R : ℕ} {t : ℤ}

namespace Frame
variable (X : Frame) (b : Fin X.B)
variable (σ : X.Signs)
variable (p : ℝ[X]) (k : ℕ) (a c : X.IX)
def cross : ℂ := ∑ i ∈ Icc 1 (X.N-k),
  (X.kernel p k i:ℂ)*((sign (σ a):ℂ)*X.Z a.2 a.1 i)*((sign (σ c):ℂ)*X.Z c.2 c.1 (i+k:ℕ))

lemma mixed_expand : X.mixed σ p k=∑ a,∑ c,X.cross σ p k a c := by
  unfold mixed valZ combine cross
  simp only [mul_sum,sum_mul]
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]

lemma cross_eq (hq : ∀ t, q.eval t=p.eval (k/(2*(X.N:ℝ))+1/X.N*t)) :
    ‖X.cross σ p k a c‖ =
    ‖waved (X.N-k) (X.θ a.1*X.θ c.1) (X.envelope a c k) q‖ := by
  let C : ℂ := sign (σ a)*(sign (σ c):ℂ)*X.θ c.1^k
  have he : X.cross σ p k a c =
      C*waved (X.N-k) (X.θ a.1*X.θ c.1) (X.envelope a c k) q := by
    unfold cross waved
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have h1 : q.eval (i:ℝ)=X.kernel p k i := by
      have := X.np
      rw [hq,kernel];congr 1;field_simp;ring
    rw [h1,Zexp,Zexp,envelope,zpow_natCast,zpow_natCast,pow_add,Nat.cast_add,mul_pow]
    unfold C;ring
  rw [he,norm_mul]
  have hc : ‖C‖=1 := by simp only [C,norm_mul,norm_sign,norm_pow,X.θnorm,one_pow,one_mul]
  rw [hc,one_mul]
end Frame
end Waves
end

noncomputable section
namespace Waves
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {N n m i j h : ℕ} {x y a b δ : ℝ} {z w : ℂ}
variable {d : ℕ} {F G L H T : ℝ} {f g : ℤ → ℂ}
open Polynomial
variable {p q : ℝ[X]} {M V : ℝ}
variable {J r R : ℕ} {t : ℤ}

namespace Frame
variable (X : Frame) (b : Fin X.B)
variable (σ : X.Signs)
variable (k : ℕ)
lemma cross_le (a c : X.IX) (hk : k<X.N) (h : X.Setup n d)
    (hp : p.natDegree ≤ n) (hv : ∀ x ∈ Set.Icc (0:ℝ) 1, |p.eval x| ≤ 1) :
    ‖X.cross σ p k a c‖ ≤ (X.N:ℝ)^3*(5/X.U)^d := by
  obtain ⟨q,hq,he⟩ := affine p (k/(2*(X.N:ℝ))) (1/X.N)
  rw [X.cross_eq σ p k a c he]
  have hg : 1 ≤ (X.U:ℝ)^6*‖1-X.θ a.1*X.θ c.1‖ :=
    wave_gap (X.usq _) (X.usq _) (X.ubig _) (X.ubig _)
  have hn : ‖X.θ a.1*X.θ c.1‖=1 := by rw [norm_mul,X.θnorm,X.θnorm,one_mul]
  have hr : 2 ≤ (X.R:ℝ) := by have := X.r4;have := X.rp;exact_mod_cast (by omega : 2≤X.R)
  refine (power_save h.npos hr (by positivity) h.harm hn (by positivity) hg zero_le_one
    (hq.trans hp) (X.smooth_mom a c k h) (X.interior_mom a c k hk h he hv)).trans ?_
  have hu := X.up
  rw [show (X.U:ℝ)^6*(4/X.J+1/X.J) = 5/X.U by rw [X.je,Nat.cast_pow];field_simp;norm_num]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [mul_one,pow_succ' (X.N:ℝ) 2]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le X.N k) (sq_nonneg (X.N:ℝ))

lemma bounded_mom (hk : k<X.N) (h : X.Setup n d)
    (hp : p.natDegree ≤ n) (hv : ∀ x ∈ Set.Icc (0:ℝ) 1, |p.eval x| ≤ 1) :
    |mom X.N (X.seq σ true) k p-mom X.N (X.seq σ false) k p| ≤
      (X.N:ℝ)^6*(5/X.U)^d := by
  have hn := X.np
  rw [mom_eq,abs_div,abs_of_pos (by positivity : 0<(X.N:ℝ)),div_le_iff₀ (by positivity)]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [mixed_expand]
  have aux {v : X.IX → ℂ} {F : ℝ} (hF : 0 ≤ F) (hv : ∀ i, ‖v i‖ ≤ F) :
      ‖∑ i,v i‖ ≤ (X.N:ℝ)^2*F := by
    refine (sumBd (S:=univ) (fun i _ => hv i)).trans ?_
    rw [card_univ]
    exact mul_le_mul_of_nonneg_right X.IXle hF
  rw [show (X.N:ℝ)^6*(5/X.U)^d*X.N=X.N^2*(X.N^2*((X.N:ℝ)^3*(5/X.U)^d)) by ring]
  refine aux (by positivity) fun a => aux (by positivity) fun c => ?_
  exact X.cross_le σ k a c hk h hp hv
end Frame
end Waves
end

-- Choose N as a fixed power of U. The initial scales use a coarse moment estimate.

noncomputable section
namespace Waves
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {N n m i j h : ℕ} {x y a b δ : ℝ} {z w : ℂ}
variable {d : ℕ} {F G L H T : ℝ} {f g : ℤ → ℂ}
open Polynomial
variable {p q : ℝ[X]} {M V : ℝ}
variable {J r R : ℕ} {t : ℤ}
variable {K D : ℕ} {η : ℝ}

namespace Frame
variable (X : Frame) (b : Fin X.B)
lemma logN (he : X.N=X.U^K) : Real.log X.N ≤ (K:ℝ)*X.h := by
  rw [he,Nat.cast_pow,Real.log_pow,X.ue,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])

lemma deg_small (he : X.N=X.U^K) (hk : 10 ≤ K*η) :
    (⌊(X.N:ℝ)^(1-η)⌋₊:ℝ)*(X.U:ℝ)^10 ≤ X.N := by
  have hn := X.np
  have hu := X.up
  refine (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity : 0 ≤ (X.N:ℝ)^(1-η)))
    (by positivity : 0 ≤ (X.U:ℝ)^10)).trans ?_
  rw [he,Nat.cast_pow,← Real.rpow_natCast_mul (by positivity),
    ← Real.rpow_natCast (X.U:ℝ) 10,← Real.rpow_add (by positivity),
    ← Real.rpow_natCast (X.U:ℝ) K]
  apply Real.rpow_le_rpow_of_exponent_le (by linarith [X.U2])
  push_cast;linarith

lemma pad_bd (hn : 0<n) (hd : d≤X.h) (hx : n*(X.U:ℝ)^10 ≤ X.N) :
    d*(n*(X.R:ℝ)+3)+1 ≤ (X.N:ℝ)/4 := by
  have hh : (d:ℝ) ≤ X.h := by exact_mod_cast hd
  have h1 : 20*(X.h:ℝ) ≤ (X.U:ℝ)^2 := by nlinarith [X.h1,X.Uh,X.U2]
  have h2 : 1 ≤ n*(X.R:ℝ) := by exact_mod_cast Nat.mul_pos hn X.Rp
  have h3 := mul_le_mul_of_nonneg_right h1 (show 0≤n*(X.R:ℝ) by positivity)
  rw [show (X.U:ℝ)^2*(n*X.R)=n*(X.U:ℝ)^10 by rw [X.re,Nat.cast_pow];ring] at h3
  nlinarith [X.h1,mul_le_mul_of_nonneg_right hh (show 0≤n*(X.R:ℝ) by positivity)]
end Frame
end Waves
end

noncomputable section
namespace Waves
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {N n m i j h : ℕ} {x y a b δ : ℝ} {z w : ℂ}
variable {d : ℕ} {F G L H T : ℝ} {f g : ℤ → ℂ}
open Polynomial
variable {p q : ℝ[X]} {M V : ℝ}
variable {J r R : ℕ} {t : ℤ}
variable {K D : ℕ} {η : ℝ}

namespace Frame
variable (X : Frame) (b : Fin X.B)
lemma harm_bd (he : X.N=X.U^K) (hK : K≤X.h) (hn : 0<n)
    (hx : n*(X.U:ℝ)^10 ≤ X.N) :
    8/(X.R:ℝ)*(harmonic n:ℝ) ≤ 1/(X.J:ℝ) := by
  have hn' : (n:ℝ) ≤ X.N :=
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith [X.U2]))).trans hx
  have h1 := (Real.log_le_log (by positivity) hn').trans (X.logN he)
  have hk : (K:ℝ) ≤ X.h := by exact_mod_cast hK
  have h2 : 8*(harmonic n:ℝ) ≤ X.U := by
    nlinarith [harmonic_le_one_add_log n,X.Uh,X.h1]
  have := X.up
  rw [X.re,X.je,Nat.cast_pow,Nat.cast_pow]
  field_simp
  exact h2

lemma ready (he : X.N=X.U^K) (hK : K≤X.h) (hη : η<1) (hk : 10 ≤ K*η)
    (hd : d≤X.h) : X.Setup ⌊(X.N:ℝ)^(1-η)⌋₊ d := by
  have hn : 0<⌊(X.N:ℝ)^(1-η)⌋₊ :=
    Nat.floor_pos.mpr (Real.one_le_rpow (by linarith [X.n128]) (by linarith))
  have hx := X.deg_small he hk
  exact ⟨hn,hd,X.pad_bd hn hd hx,X.harm_bd he hK hn hx⟩

lemma asymp_exact (he : X.N=X.U^K) (D : ℕ) :
    (X.N:ℝ)^6*(5/X.U)^(K*(6+D)) =
    5^(K*(6+D))*(X.N:ℝ)^(-(D:ℝ)) := by
  have := X.up
  rw [Real.rpow_neg (by positivity),Real.rpow_natCast,div_pow,he,Nat.cast_pow,
    pow_mul (X.U:ℝ),pow_add]
  field_simp
end Frame
end Waves
end

noncomputable section
namespace Waves
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {N n m i j h : ℕ} {x y a b δ : ℝ} {z w : ℂ}
variable {d : ℕ} {F G L H T : ℝ} {f g : ℤ → ℂ}
open Polynomial
variable {p q : ℝ[X]} {M V : ℝ}
variable {J r R : ℕ} {t : ℤ}
variable {K D : ℕ} {η : ℝ}

namespace Frame
variable (X : Frame) (b : Fin X.B)
variable (σ : X.Signs)
def cost (K D : ℕ) : ℝ := 5^(K*(6+D))+((2^(K*(6+D)))^K)^D
lemma cost_pos (K D : ℕ) : 0 < cost K D := by unfold cost;positivity

lemma uniform (he : X.N=X.U^K) (hK : K≤X.h) (hη : η<1) (hk : 10 ≤ K*η)
    (D k : ℕ) (hkn : k<X.N) (p : ℝ[X]) (hp : p.natDegree ≤ ⌊(X.N:ℝ)^(1-η)⌋₊)
    (hv : ∀ x ∈ Set.Icc (0:ℝ) 1, |p.eval x| ≤ 1) :
    |mom X.N (X.seq σ true) k p-mom X.N (X.seq σ false) k p| ≤
      cost K D*(X.N:ℝ)^(-(D:ℝ)) := by
  have := X.np
  rcases le_total (K*(6+D)) X.h with hd|hd
  · refine (X.bounded_mom σ k hkn (X.ready he hK hη hk hd) hp hv).trans ?_
    rw [X.asymp_exact he D]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  apply (X.momB σ k hkn p hv).trans
  rw [Real.rpow_neg (by positivity),Real.rpow_natCast,← div_eq_mul_inv,le_div_iff₀ (by positivity),
    one_mul,cost]
  apply le_add_of_nonneg_of_le (by positivity)
  rw [he,X.ue,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
  apply pow_le_pow_left₀ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  exact pow_le_pow_right₀ (by norm_num) hd

lemma large_pow (h : ℕ) (hh : 24≤h) : 128*h^2 ≤ 2^h := by
  induction h, hh using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ 2 n]
    nlinarith
end Frame
end Waves
end

noncomputable section
namespace Waves
open Finset Filter
open scoped Real Topology ComplexConjugate

open scoped Classical
variable {N n m i j h : ℕ} {x y a b δ : ℝ} {z w : ℂ}
variable {d : ℕ} {F G L H T : ℝ} {f g : ℤ → ℂ}
open Polynomial
variable {p q : ℝ[X]} {M V : ℝ}
variable {J r R : ℕ} {t : ℤ}
variable {K D : ℕ} {η : ℝ}

namespace Frame
variable (X : Frame) (b : Fin X.B)
def build (h K : ℕ) (hh : 24≤h) (hk : 10≤K) : Frame where
  h := h
  U := 2^h
  J := (2^h)^7
  R := (2^h)^8
  r := 2^(h*8-4)
  B := 2^(h*K-(3+h*8))
  N := (2^h)^K
  hp := by omega
  ue := rfl
  large := large_pow h hh
  je := rfl
  re := rfl
  rp := by positivity
  r4 := by
    rw [← pow_mul,show (16:ℕ)=2^4 by decide,← pow_add]
    congr 1;omega
  bp := by positivity
  ne := by
    rw [← pow_mul,← pow_mul,show (8:ℕ)=2^3 by decide,← pow_add,← pow_add]
    congr 1
    have h1 := Nat.mul_le_mul_left h hk
    norm_num;omega

lemma produced (hk : 10≤K) :
    ∃ Y : ℕ → Frame, StrictMono (fun i => (Y i).N) ∧
      ∀ i,(Y i).N=(Y i).U^K ∧ K≤(Y i).h := by
  refine ⟨fun i => build (24+K+i) K (by omega) hk,?_,fun i => ⟨rfl,?_⟩⟩
  · intro i j hij
    apply Nat.pow_lt_pow_left _ (by omega : K≠0)
    exact Nat.pow_lt_pow_right (by decide : 1<2) (Nat.add_lt_add_left hij _)
  change K ≤ 24+K+i;omega
end Frame
end Waves
end


theorem Conjectures.TriangleLogSaving.Gs01 : (open scoped Classical in
let S := fun (N t : ℕ) (a : ℕ → ℝ) =>
 ∑ i ∈ Finset.Icc 1 N, a i * ∑ j ∈ Finset.Icc 1 (min N (t-i)), a j
let E := fun (N : ℕ) (B : ℝ) (a : ℕ → ℝ) =>
 ∀ h ∈ Finset.Icc 1 N, (∑ x ∈ Finset.Icc 1 (2*N),
 (∑ i ∈ Finset.Ioc (x-h) (min x N), a i)^2) ≤ B*h*N*(Real.log (2*(N:ℝ)/h))^2
let M := fun (N : ℕ) (a : ℕ → ℝ) (k : ℕ) (p : Polynomial ℝ) =>
 (∑ i ∈ Finset.Icc 1 (N-k), p.eval ((2*(i:ℝ)+k)/(2*N))*a i*a (i+k))/(N:ℝ)
let ok := fun (N : ℕ) (B : ℝ) (a : ℕ → ℝ) =>
 E N B a ∧ (∑ i ∈ Finset.Icc 1 N, a i)=0 ∧ (∀ i ∈ Finset.Icc 1 N, |a i| ≤ 1) ∧
 ∀ d r l u : ℕ, 1 ≤ d → d^2 ≤ N → r < d → 1 ≤ l → l ≤ u → u ≤ N →
 |∑ i ∈ (Finset.Icc l u).filter (fun i => i % d=r), a i| ≤
  B*Real.sqrt (1+((u+1-l:ℕ):ℝ)/d)*(Real.log N)^2
∀ η : ℝ, 0 < η → η < 1 → ∃ B c : ℝ, 0 < B ∧ 0 < c ∧
∃ t : ℕ → ℕ, StrictMono t ∧ ∃ a b : ℕ → ℕ → ℝ,
 (∀ j, let N := t j
       16 ≤ N ∧ ok N B (a j) ∧ ok N B (b j) ∧
        c*N*(Real.log N)^3 ≤ |S N N (a j)-S N N (b j)|) ∧
 ∀ D : ℕ, 1 ≤ D → ∃ R : ℝ, 0 < R ∧ ∀ j : ℕ,
 let N := t j
 ∀ k : ℕ, k < N → ∀ p : Polynomial ℝ, p.natDegree ≤ ⌊(N:ℝ)^(1-η)⌋₊ →
 (∀ x ∈ Set.Icc (0:ℝ) 1, |p.eval x| ≤ 1) →
 |M N (a j) k p-M N (b j) k p| ≤ R*(N:ℝ)^(-(D:ℝ))) := by
  intro S E M ok η hη hη'
  obtain ⟨K,hK⟩ := exists_nat_gt (10/η)
  have h1 : 10 ≤ K*η := ((div_lt_iff₀ hη).mp hK).le
  have h2 : 10 ≤ K := by
    have hh : 10 ≤ (K:ℝ) := by nlinarith [Nat.cast_nonneg (α:=ℝ) K]
    exact_mod_cast hh
  have h3 : 0 < (K:ℝ) := by exact_mod_cast (by omega : 0<K)
  obtain ⟨X,hX,h⟩ := Waves.Frame.produced h2
  choose σ hσ using (fun i => (X i).possible)
  refine ⟨1000000,1/(128*(K:ℝ)^3),by norm_num,by positivity,
    fun i => (X i).N,hX,fun i => (X i).seq (σ i) true,fun i => (X i).seq (σ i) false,?_,?_⟩
  · intro i
    have hn : ((X i).U:ℝ)^10 ≤ (X i).N := by
      rw [(h i).1,Nat.cast_pow]
      exact pow_le_pow_right₀ (by linarith [(X i).U2]) h2
    have hh : 16 ≤ (X i).N := by
      exact_mod_cast (show 16 ≤ ((X i).N:ℝ) by linarith [(X i).n128])
    exact ⟨hh,(X i).ok_seq _ true (hσ i) hn,(X i).ok_seq _ false (hσ i) hn,
      (X i).target_bound _ (hσ i) h3 ((X i).logN (h i).1)⟩
  intro D _
  refine ⟨Waves.Frame.cost K D,Waves.Frame.cost_pos K D,?_⟩
  intro i
  exact (X i).uniform (σ i) (h i).1 (h i).2 hη' h1 D
