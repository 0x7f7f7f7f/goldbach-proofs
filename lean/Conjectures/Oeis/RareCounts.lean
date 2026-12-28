import Mathlib

/-!
# Simultaneous low Fibonacci and Lucas representation counts

Motivation: Z.-W. Sun's OEIS A304331 and A304333. The assertion
is an independent result on the number of successful indices.
It does not assume either of the existence conjectures.

We first force hits modulo prime squares at many indices without
spoiling a prescribed family of shifts. We then impose positive
squarefree remainders at that family on a set of positive lower density.
-/

/-!
# Prime squares on Fibonacci and Lucas multiples
The missing values in one family give congruences in the other.
-/
namespace SquareTracks

open Nat

def luc (j : ℕ) := 2 * fib (j+1) - fib j

theorem luc_eq (j : ℕ) : luc j + fib j = 2 * fib (j+1) :=
  Nat.sub_add_cancel (by have := @fib_le_fib_succ j; omega)

theorem double (j : ℕ) : fib (2*j) = fib j * luc j := fib_two_mul j

theorem add (k m : ℕ) :
    fib (k+m) + fib k * fib m = fib (k+1) * fib m + fib k * fib (m+1) := by
  cases k with
  | zero => simp
  | succ k =>
    rw [show k+1+m=k+m+1 by omega,fib_add,show k.succ+1=k+2 by omega,fib_add_two]
    ring

theorem norm (j : ℕ) :
    fib (2*j+1)^2 = 1 + fib (2*j) * fib (2*j+1) + fib (2*j)^2 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 2*(j+1)=2*j+2 by omega,show 2*j+2+1=2*j+1+2 by omega,
      fib_add_two,fib_add_two]
    linear_combination (norm := ring_nf) ih

theorem shift_fib (k j : ℕ) :
    fib (k+2*j+2*j) = fib k + fib (2*j)*luc (k+2*j) := by
  linear_combination add (k+2*j) (2*j) +
    (fib (2*j+1)) * add k (2*j) -
    (fib (2*j)) * fib_add k (2*j) +
    (fib k) * norm j - (fib (2*j)) * luc_eq (k+2*j)

theorem shift_luc (k j : ℕ) :
    luc (k+2*j+2*j) = luc k + 5 * fib (2*j)*fib (k+2*j) := by
  have e (x : ℕ) : 2 * luc (x+1) = luc x + 5 * fib x := by
    linear_combination 2 * luc_eq (x+1) - luc_eq x + 4 * (@fib_add_two x)
  have z := shift_fib (k+1) j
  rw [show k+1+2*j = k+2*j+1 by omega,show k+2*j+1+2*j=k+2*j+2*j+1 by omega] at z
  linear_combination luc_eq (k+2*j+2*j) - luc_eq k - shift_fib k j +
    2 * z + (fib (2*j)) * e (k+2*j)

def val (L : Bool) (k : ℕ) : ℕ := if L then luc k else fib k

theorem below (L : Bool) (k : ℕ) :
    fib k ≤ val L k ∧ val L k ∣ fib (2*k) := by
  rw [double]
  cases L
  · exact ⟨le_rfl,dvd_mul_right _ _⟩
  · have e := luc_eq k
    have h := @fib_le_fib_succ k
    exact ⟨show fib k ≤ luc k by omega,dvd_mul_left _ _⟩

theorem add_luc (k m : ℕ) :
    luc (k+m) + luc k * fib m = luc (k+1) * fib m + luc k * fib (m+1) := by
  have g := add (k+1) m
  rw [Nat.add_right_comm k 1 m] at g
  linear_combination luc_eq (k+m) + (fib m)*luc_eq k -
    (fib m)*luc_eq (k+1) - (fib (m+1))*luc_eq k +
    2 * g - add k m

theorem factor {p j : ℕ} {L : Bool} (h : p ∣ val L j) (v : ℕ) :
    p ∣ val L (j + 2*j*v) := by
  have hj := dvd_trans h (below L j).2
  let k := j + 2*j*v
  have e : val L k + val L j * fib (2*j*v) =
      val L (j+1) * fib (2*j*v) + val L j * fib (2*j*v+1) := by
    cases L
    · exact add j _
    · exact add_luc j _
  have hv : p ∣ fib (2*j*v) := hj.trans (fib_dvd _ _ (dvd_mul_right _ _))
  exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left h (fib (2*j*v)))).mpr
    (e.symm ▸ dvd_add (dvd_mul_of_dvd_right hv _) (dvd_mul_of_dvd_left h _))

theorem lift {p j : ℕ} {L : Bool} (h : p ∣ val (!L) j)
    (v : ℕ) : val L (j+2*j*v) ≡ val L (j+2*j*(v+2)) [MOD p^2] := by
  let k := j+2*j*v
  have hp := dvd_trans h (below (!L) j).2
  have hi : p ∣ val (!L) (k+2*j) := by
    simpa only [k,Nat.mul_succ,← add_assoc] using factor h (v+1)
  rw [show j+2*j*(v+2)=k+2*j+2*j by unfold k;ring]
  cases L
  · change fib k ≡ fib (k+2*j+2*j) [MOD p^2]
    change p ∣ luc (k+2*j) at hi
    rw [shift_fib, Nat.modEq_iff_dvd' (Nat.le_add_right ..),Nat.add_sub_cancel_left,sq]
    exact Nat.mul_dvd_mul hp hi
  · change luc k ≡ luc (k+2*j+2*j) [MOD p^2]
    change p ∣ fib (k+2*j) at hi
    rw [shift_luc,Nat.modEq_iff_dvd' (Nat.le_add_right ..),Nat.add_sub_cancel_left,sq]
    exact Nat.mul_dvd_mul (dvd_mul_of_dvd_right hp _) hi

theorem odd_lifts {p j : ℕ} {L : Bool} (h : p ∣ val (!L) j)
    (v t : ℕ) :
    val L (j+2*j*v) ≡ val L (j+2*j*(v+2*t)) [MOD p^2] := by
  induction t with
  | zero => exact Nat.ModEq.refl _
  | succ t ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact ih.trans (lift h _)

/-- First-order expansion on a subsequence. The factor on the right
is coprime to fib d when the multiplier is coprime to fib d. -/
theorem step_expansion (d m : ℕ) (hd : 0 < d) :
    let s := fib d
    let t := fib (d+1)
    fib (d*m+1) ≡ t^m [MOD s] ∧
      ∃ u : ℕ, fib (d*m) = s*u ∧ u*t ≡ m*t^m [MOD s] := by
  intro s t
  induction m with
  | zero =>
    refine ⟨?_,0,?_,?_⟩ <;> simp <;> rfl
  | succ m ih =>
    obtain ⟨b,u,g,e⟩ := ih
    rw [Nat.mul_succ]
    have z (x : ℕ) : x*s ≡ 0 [MOD s] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
    have h : fib (d*m+d+1) ≡ t^(m+1) [MOD s] := by
      rw [fib_add,pow_succ]
      simpa only [zero_add] using (z (fib (d*m))).add (b.mul_right t)
    refine ⟨h,?_⟩
    obtain ⟨v,hv⟩ := fib_dvd d (d*m+d) (dvd_add (dvd_mul_right ..) (dvd_refl _))
    refine ⟨v,hv,?_⟩
    have hs : s ≠ 0 := (fib_pos.mpr hd).ne'
    have f : v+fib (d*m) = fib (d*m+1)+u*t := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hs)
      have l := add (d*m) d
      rw [hv,g] at l
      change s*v+s*u*s = fib (d*m+1)*s+s*u*t at l
      rw [g]
      linear_combination l
    have a : v ≡ (m+1)*t^m [MOD s] := by
      have zu : fib (d*m) ≡ 0 [MOD s] := Nat.modEq_zero_iff_dvd.mpr ⟨u,g⟩
      have q := Nat.ModEq.add_right_cancel zu (show v + fib (d*m) ≡ (m+1)*t^m+0 [MOD s] by
        rw [f,add_zero,add_mul,one_mul,Nat.add_comm (m*t^m)]
        exact b.add e)
      exact q
    rw [pow_succ,← mul_assoc]
    exact a.mul_right t

/-- A large prime multiplier r supplies a fresh prime for either
family at any admissible base index. The exclusion is uniform in d. -/
theorem fresh {D d r : ℕ} (L : Bool) (hD : 0 < D) (hd : 0 < d)
    (h : 2*d ∣ D) (hr : r.Prime) (big : fib D + 1 < r) :
    ∃ p : ℕ, p.Prime ∧ p ∣ val L (d*r) ∧ p ∣ fib (D*r) ∧ ¬ p ∣ fib D := by
  obtain ⟨_,u,hu,hx⟩ := step_expansion D r hD
  let x := val L (d*r)
  have e : r.Coprime (fib D) := hr.coprime_iff_not_dvd.mpr
    (fun hdv => by have := Nat.le_of_dvd (fib_pos.mpr hD) hdv;omega)
  have cu : u.Coprime (fib D) := by
    have hcu : (u * fib (D+1)).Coprime (fib D) := hx.gcd_eq.trans
      (e.mul_left ((fib_coprime_fib_succ D).symm.pow_left r))
    exact hcu.of_dvd_left (dvd_mul_right ..)
  have dx : x ∣ fib (D*r) := (below L (d*r)).2.trans <|
    fib_dvd _ _ (by rw [←mul_assoc];exact Nat.mul_dvd_mul h (dvd_refl _))
  have nx : x.gcd u ≠ 1 := by
    intro ec
    have du := Nat.Coprime.dvd_of_dvd_mul_right ec (dx.trans (dvd_of_eq hu))
    have sm := Nat.le_of_dvd (fib_pos.mpr hD) du
    have le := (below L (d*r)).1
    have se := Nat.le_fib_add_one (d*r)
    have ge := Nat.le_mul_of_pos_left r hd
    unfold x at sm
    omega
  obtain ⟨p,hp,hpu⟩ := Nat.exists_prime_and_dvd nx
  have px := hpu.trans (Nat.gcd_dvd_left ..)
  exact ⟨p,hp,px,px.trans dx,hp.coprime_iff_not_dvd.mp <|
    cu.of_dvd_left (hpu.trans (Nat.gcd_dvd_right ..))⟩

theorem separate {D r s p : ℕ} (hr : r.Prime) (hs : s.Prime)
    (h : p ∣ fib (D*r)) (g : p ∣ fib (D*s)) (hp : ¬p ∣ fib D) : r = s := by
  by_contra hne
  have t := Nat.dvd_gcd h g
  rw [←fib_gcd,gcd_mul_left,(coprime_primes hr hs).mpr hne |>.gcd_eq_one,mul_one] at t
  exact hp t

theorem period {m : ℕ} (hm : 0 < m) :
    ∃ d : ℕ, 0 < d ∧ m ∣ fib d ∧
      ∀ (L : Bool) (i j : ℕ), val L (i+d*j) ≡ val L i [MOD m] := by
  let f (i : ℕ) : Fin m × Fin m :=
    (⟨fib i % m, Nat.mod_lt _ hm⟩,⟨fib (i+1) % m, Nat.mod_lt _ hm⟩)
  have ex : ∃ i j, i < j ∧ f i = f j := by
    obtain ⟨i,j,e,g⟩ := Finite.exists_ne_map_eq_of_infinite f
    rcases e.lt_or_gt with h | h
    · exact ⟨_,_,h,g⟩
    exact ⟨_,_,h,g.symm⟩
  obtain ⟨i,j,h,g⟩ := ex
  let d := j-i
  have pair (k : ℕ) :
      fib (k+d) ≡ fib k [MOD m] →
      fib (k+1+d) ≡ fib (k+1) [MOD m] →
      fib d ≡ 0 [MOD m] ∧ fib (d+1) ≡ 1 [MOD m] := by
    induction k with
    | zero => simpa [Nat.add_comm] using
        (fun (a : fib d ≡ 0 [MOD m]) (b : fib (1+d) ≡ 1 [MOD m]) => And.intro a b)
    | succ k ih =>
      intro a b
      rw [show k.succ+1+d=k+d+2 by omega,fib_add_two,fib_add_two] at b
      rw [show k.succ+d=k+d+1 by omega] at a
      exact ih (Nat.ModEq.add_right_cancel a b) (by rwa [show k+1+d=k+d+1 by omega])
  have g₁ : fib j ≡ fib i [MOD m] := congrArg (fun z : Fin m × Fin m => z.1.val) g.symm
  have g₂ : fib (j+1) ≡ fib (i+1) [MOD m] :=
    congrArg (fun z : Fin m × Fin m => z.2.val) g.symm
  obtain ⟨e₀,e₁⟩ := pair i (by rwa [show i+d=j by omega]) (by rwa [show i+1+d=j+1 by omega])
  have shift (x : ℕ) : fib (x+d) ≡ fib x [MOD m] := by
    induction x using Nat.twoStepInduction with
    | zero => simpa using e₀
    | one => simpa [Nat.add_comm] using e₁
    | more x a b =>
      rw [show x+2+d=x+d+2 by omega,fib_add_two,fib_add_two]
      rw [show x+1+d=x+d+1 by omega] at b
      exact a.add b
  refine ⟨d,by omega,Nat.modEq_zero_iff_dvd.mp e₀,?_⟩
  intro L x y
  induction y with
  | zero => rw [mul_zero,add_zero]
  | succ y ih =>
    rw [Nat.mul_succ,← add_assoc]
    apply Nat.ModEq.trans _ ih
    cases L
    · exact shift _
    · let z := x+d*y
      change luc (z+d) ≡ luc z [MOD m]
      apply Nat.ModEq.add_right_cancel (shift z)
      rw [luc_eq,luc_eq,show z+d+1=z+1+d by omega]
      exact (shift _).mul_left 2

end SquareTracks

namespace PrimeAvoidance

open Nat Finset

theorem large_reciprocal_sum (B C : ℕ) :
    ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ B < p) ∧ (C:ℝ) ≤ ∑ p ∈ s, 1 / (p:ℝ) := by
  let f : ℕ → ℝ := {p | Nat.Prime p}.indicator (fun n => 1 / (n:ℝ))
  have hf : 0 ≤ f := by
    intro n
    simp only [Pi.zero_apply,f,Set.indicator_apply]
    split <;> positivity
  by_contra! h
  apply not_summable_one_div_on_primes
  refine summable_of_sum_le (c := (C:ℝ) + ∑ n ∈ range (B+1), f n) hf ?_
  intro u
  let v := u.filter (fun p => B < p)
  let s := v.filter Nat.Prime
  have e : (∑ p ∈ v, f p) < C := by
    have a := h s (fun p hp => ⟨(mem_filter.mp hp).2,(mem_filter.mp (mem_filter.mp hp).1).2⟩)
    simpa only [s,sum_filter,f,Set.indicator_apply,Set.mem_ofPred_eq] using a
  have z : u ⊆ v ∪ range (B+1) := by
    intro i hi
    simp only [v,mem_union,mem_filter,mem_range,hi,true_and]
    omega
  have b := sum_le_sum_of_subset_of_nonneg (f := f) z (fun p _ _ => hf p)
  have sep : Disjoint v (range (B+1)) :=
    disjoint_left.mpr (fun _ h₁ h₂ =>
      (Nat.not_lt_of_ge (Nat.le_of_lt_succ (mem_range.mp h₂))) (mem_filter.mp h₁).2)
  rw [sum_union sep] at b
  exact b.trans (add_le_add e.le le_rfl)

theorem reciprocal_cost (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    ((∏ p ∈ s, (p-1:ℕ)):ℕ) * (1 + ∑ p ∈ s, 1 / (p:ℝ)) ≤ ((∏ p ∈ s, p:ℕ):ℝ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have h := hs p (mem_insert_self ..)
    have hl : 1 ≤ p := h.one_lt.le
    have hr : (0:ℝ) < p := by exact_mod_cast h.pos
    specialize ih (fun j hj => hs _ (mem_insert_of_mem hj))
    rw [prod_insert hp,prod_insert hp,sum_insert hp,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hl,
      Nat.cast_one]
    let a : ℝ := ↑(∏ q ∈ s, (q-1:ℕ))
    let t : ℝ := ∑ q ∈ s, 1 / (q:ℝ)
    let b : ℝ := ↑(∏ q ∈ s, q)
    have ha : 0 ≤ a := by unfold a;positivity
    have ht : 0 ≤ t := by unfold t;positivity
    change (p-1:ℝ) * a * (1+(1/p+t)) ≤ (p:ℝ)*b
    change a * (1+t) ≤ b at ih
    rw [← add_assoc,add_right_comm 1]
    calc
      _ = (p:ℝ) * (a * (1+t)) - a*t - a/p := by field_simp;ring
      _ ≤ _ := by nlinarith [div_nonneg ha hr.le,mul_nonneg ha ht]

theorem residue_count (M X : ℕ) (h : 0 < M) (A : Finset ℕ) (ha : ∀ x ∈ A, x ≤ X)
    (hc : ∀ x ∈ A, M.Coprime x) :
    A.card ≤ (X/M+1)*M.totient := by
  let S := (range (X/M+1)) ×ˢ ((range M).filter (M.Coprime ·))
  have e : ∀ x ∈ A, (x/M,x % M) ∈ S := by
    intro x hx
    have g : M.Coprime (x % M) := by
      rw [Nat.coprime_comm,Nat.coprime_iff_gcd_eq_one,← Nat.gcd_rec]
      exact hc x hx
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (ha x hx))),
      mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ h),g⟩⟩
  have le : A.card ≤ S.card := by
    refine card_le_card_of_injOn (fun x => (x/M,x % M)) (fun x hx => e x hx) ?_
    intro x _ y _ he
    obtain ⟨a,b⟩ := Prod.mk.inj he
    exact (Nat.mod_add_div x M).symm.trans (by rw [a,b,Nat.mod_add_div])
  simpa only [S,card_product,card_range,totient] using le

/-- A finite block of primes beyond any prescribed finite list.
The fraction missed by divisibility in every long initial interval is at most 1/C. -/
theorem block (B C : ℕ) :
    ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ B < p) ∧
      ∃ Y : ℕ, ∀ X ≥ Y, ∀ A : Finset ℕ, (∀ x ∈ A, x ≤ X) →
        (∀ x ∈ A, ∀ p ∈ s, ¬p ∣ x) → C * A.card ≤ X := by
  obtain ⟨s,hs,he⟩ := large_reciprocal_sum B (2*C)
  let m := ∏ p ∈ s, p
  have ps (q : ℕ) (hq : q ∈ s) := (hs q hq).1
  have pos : 0 < m := prod_pos fun p h => (ps p h).pos
  have eq : m.totient = ∏ p ∈ s, (p-1) := by
    have e := Nat.totient_mul_prod_primeFactors m
    have hi : m.primeFactors = s := Nat.primeFactors_prod ps
    rw [hi,mul_comm m] at e
    exact Nat.eq_of_mul_eq_mul_right pos e
  have bound : 2*C*m.totient ≤ m := by
    rw [mul_comm,eq]
    have v := reciprocal_cost s ps
    have u := mul_le_mul_of_nonneg_left
      (show ((2*C:ℕ):ℝ) ≤ (1 + ∑ p ∈ s, 1/(p:ℝ)) by linarith)
      (Nat.cast_nonneg (α := ℝ) (∏ p ∈ s, (p-1:ℕ)))
    exact_mod_cast u.trans v
  refine ⟨s,hs,m,?_⟩
  intro X hx A ha g
  have hc : ∀ x ∈ A, m.Coprime x := fun x hi => Nat.coprime_prod_left_iff.mpr
    (fun p hp => (ps p hp).coprime_iff_not_dvd.mpr (g x hi p hp))
  have e := residue_count _ _ pos A ha hc
  have big := Nat.div_mul_le_self X m
  calc
    _ ≤ C*((X/m+1)*m.totient) := Nat.mul_le_mul_left _ e
    _ ≤ X := by
      have eq' : 2 * (C*((X/m+1)*m.totient)) = (2*C*m.totient)*(X/m+1) := by ring
      have he' := Nat.mul_le_mul_right (X/m+1) bound
      rw [←eq',mul_add m,mul_one,mul_comm m] at he'
      omega

end PrimeAvoidance

namespace SquareTracks

open Nat Finset

/-- The norm has either sign. -/
theorem trace_norm (j : ℕ) :
    luc j ^ 2 = 5*fib j ^ 2 + 4 ∨ 5*fib j ^ 2 = luc j ^ 2 + 4 := by
  induction j with
  | zero => decide
  | succ j ih =>
    have g : luc (j+1) ^ 2 + luc j ^ 2 = 5*fib (j+1) ^ 2 + 5*fib j ^ 2 := by
      have f := luc_eq (j+1)
      rw [fib_add_two] at f
      have k : luc (j+1) = 2*fib j + fib (j+1) := by omega
      rw [k]
      have l := luc_eq j
      nlinarith [congrArg (fun x : ℕ => x^2) l]
    omega

def core (x : ℕ) := (x^2-4)*(x^2+4)*(5*x^2-4)*(5*x^2+4)

theorem core_pos {x : ℕ} (h : 3 ≤ x) : 0 < core x := by
  have hx : 9 ≤ x^2 := Nat.pow_le_pow_left h 2
  unfold core
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)

theorem distinguishes {L : Bool} {p j x : ℕ} (h : p ∣ val (!L) j)
    (hx : 3 ≤ x) (g : val L j ≡ x [MOD p]) : p ∣ core x := by
  have z : val (!L) j ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr h
  have a := z.pow 2
  have b := g.pow 2
  simp only [zero_pow (by decide : 2 ≠ 0)] at a
  have u : x^2 ≡ 4 [MOD p] ∨ x^2+4 ≡ 0 [MOD p] ∨
      5*x^2 ≡ 4 [MOD p] ∨ 5*x^2+4 ≡ 0 [MOD p] := by
    cases L
    · change luc j ^ 2 ≡ 0 [MOD p] at a
      change fib j ^ 2 ≡ x^2 [MOD p] at b
      rcases trace_norm j with e|e
      · right;right;right
        exact ((b.symm.mul_left 5).add_right 4).trans (e ▸ a)
      · right;right;left
        have c := b.mul_left 5
        rw [e] at c
        exact c.symm.trans (by simpa using a.add_right 4)
    · change fib j ^ 2 ≡ 0 [MOD p] at a
      change luc j ^ 2 ≡ x^2 [MOD p] at b
      rcases trace_norm j with e|e
      · left
        rw [e] at b
        exact b.symm.trans (by simpa using (a.mul_left 5).add_right 4)
      · right;left
        exact (b.symm.add_right 4).trans (by rw [←e];simpa using a.mul_left 5)
  unfold core
  rcases u with u|u|u|u
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      ((Nat.modEq_iff_dvd' (by nlinarith)).mp u.symm) _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (Nat.modEq_zero_iff_dvd.mp u) _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ((Nat.modEq_iff_dvd' (by nlinarith)).mp u.symm) _) _
  exact dvd_mul_of_dvd_right (Nat.modEq_zero_iff_dvd.mp u) _

/-- A whole phase of odd quotients produces a single hit residue. -/
theorem phase_eq {L : Bool} {p j u v : ℕ} (h : p ∣ val (!L) j)
    (hu : Odd u) (hv : Odd v) (e : u ≡ v [MOD 4]) :
    val L (j*u) ≡ val L (j*v) [MOD p^2] := by
  suffices g : ∀ a b : ℕ, a ≤ b → a ≡ b [MOD 4] → Odd a →
      val L (j*a) ≡ val L (j*b) [MOD p^2] by
    rcases le_total u v with hu'|hv'
    · exact g u v hu' e hu
    exact (g v u hv' e.symm hv).symm
  rintro a b hab he ⟨z,hz⟩
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' hab).mp he
  rw [show a=1+2*z by omega,show b=1+2*(z+2*t) by omega,
    mul_add j, mul_add j 1, mul_one, ← mul_assoc, ← mul_assoc, mul_comm j 2]
  exact odd_lifts h _ _

/-- All quotients with a fixed odd phase at a large prime r.
The modular value also avoids the prescribed finite list of shifts. -/
theorem phase {D d r b : ℕ} {L : Bool} {T : Finset ℕ}
    (hD : 0 < D) (hd : 0 < d) (h : 2*d ∣ D)
    (hr : r.Prime) (big : fib D + 1 < r)
    (ht : ∀ x ∈ T, 3 ≤ x ∧ core x ∣ fib D) :
    ∃ p c : ℕ, p.Prime ∧ p ∣ fib (D*r) ∧ ¬ p ∣ fib D ∧
      (∀ x ∈ T, ¬ c ≡ x [MOD p]) ∧
      ∀ i : ℕ, Odd i → i % 4 = b → r ∣ i → c ≡ val L (d*i) [MOD p^2] := by
  obtain ⟨p,hp,hv,hpD,bad⟩ := fresh (!L) hD hd h hr big
  have hu (v : ℕ) : ∀ x ∈ T, ¬ val L (d*r+2*(d*r)*v) ≡ x [MOD p] := by
    intro x hxt eq
    exact bad ((distinguishes (L:=L) (factor hv v) (ht x hxt).1 eq).trans (ht x hxt).2)
  by_cases ex : ∃ i, Odd i ∧ i % 4 = b ∧ r ∣ i
  · obtain ⟨i,hi,ei,u,rfl⟩ := ex
    have co : Nat.Coprime 4 r := by
      have ne : r ≠ 2 := by have := fib_pos.mpr hD;omega
      exact ((Nat.coprime_primes hr Nat.prime_two).mpr ne).symm.pow_left 2
    have odd : Odd u := (Nat.odd_mul.mp hi).2
    refine ⟨p,val L (d*r*u),hp,hpD,bad,?_,?_⟩
    · obtain ⟨k,hk⟩ := odd
      rw [hk,show d*r*(2*k+1) = d*r+2*(d*r)*k by ring]
      exact hu k
    rintro x hx ex ⟨v,rfl⟩
    rw [← mul_assoc]
    exact phase_eq hv odd (Nat.odd_mul.mp hx).2
      (Nat.ModEq.cancel_left_of_coprime co (ei.trans ex.symm))
  refine ⟨p,_,hp,hpD,bad,hu 0,?_⟩
  exact fun i hi bi ri => (ex ⟨i,hi,bi,ri⟩).elim

def Clear (T : Finset ℕ) (M a : ℕ) : Prop :=
  0 < M ∧ ∀ q : ℕ, q.Prime → q ∣ M → ∀ x ∈ T, ¬ a ≡ x [MOD q]

/-- Refine an existing progression by a finite system of distinct
prime-square constraints, preserving all the shifts in T. -/
theorem refine_class {T s : Finset ℕ} {M a : ℕ} (base : Clear T M a)
    (p c : ℕ → ℕ) (hp : ∀ r ∈ s, (p r).Prime ∧ ¬p r ∣ M ∧ ∀ x ∈ T, ¬ c r ≡ x [MOD p r])
    (dist : Set.InjOn p s) :
    ∃ N b : ℕ, Clear T N b ∧ M ∣ N ∧ b ≡ a [MOD M] ∧
      ∀ n, n ≡ b [MOD N] → ∀ r ∈ s, n ≡ c r [MOD p r ^ 2] := by
  let m (r : ℕ) := p r ^ 2
  let D := ∏ r ∈ s, m r
  have dm (r : ℕ) (h : r ∈ s) : m r ∣ D := dvd_prod_of_mem m h
  have pos : ∀ r ∈ s, 0 < m r := fun r h => pow_pos (hp r h).1.pos _
  have pairs : (↑s : Set ℕ).Pairwise (Function.onFun Coprime m) := by
    intro i hi j hj ne
    exact (((Nat.coprime_primes (hp i hi).1 (hp j hj).1).mpr
      (fun e => ne (dist hi hj e))).pow_right 2).pow_left 2
  obtain ⟨u,hu⟩ := Nat.chineseRemainderOfFinset c m s
    (fun i hi => (pos i hi).ne') pairs
  have co : M.Coprime D :=
    Nat.coprime_prod_right_iff.mpr fun r h =>
      (((hp r h).1.coprime_iff_not_dvd.mpr (hp r h).2.1).symm).pow_right 2
  obtain ⟨b,hb,eb⟩ := Nat.chineseRemainder co a u
  have e (r : ℕ) (h : r ∈ s) : b ≡ c r [MOD m r] :=
    (eb.of_dvd (dm r h)).trans (hu r h)
  refine ⟨M*D,b,⟨Nat.mul_pos base.1 (prod_pos pos),?_⟩,dvd_mul_right ..,hb,?_⟩
  · intro q hq hqm x hx hit
    rcases hq.dvd_mul.mp hqm with left|right
    · exact base.2 q hq left x hx ((hb.of_dvd left).symm.trans hit)
    have ex : ∃ r ∈ s, q ∣ m r := by
      by_contra! he
      exact (hq.coprime_iff_not_dvd.mp (Nat.coprime_prod_right_iff.mpr
        fun r hr => hq.coprime_iff_not_dvd.mpr (he r hr))) right
    obtain ⟨r,h,dr⟩ := ex
    have pe : q = p r := (Nat.prime_dvd_prime_iff_eq hq (hp r h).1).mp
      (hq.dvd_of_dvd_pow dr)
    subst q
    exact (hp r h).2.2 x hx (((e r h).of_dvd (dvd_pow_self (p r) (by decide : 2≠0))).symm.trans hit)
  exact fun n hn r h =>
    (hn.of_dvd ((dm r h).trans (dvd_mul_left D M))).trans (e r h)

def Rep (L : Bool) (n k : ℕ) : Prop :=
  ∃ x : ℕ, 0 < x ∧ Squarefree x ∧ val L k+x = n

theorem forbids {L : Bool} {n k p : ℕ} (hp : p.Prime)
    (hit : n ≡ val L k [MOD p^2]) : ¬Rep L n k := by
  rintro ⟨x,_,hx,rfl⟩
  have h := hit.symm
  rw [Nat.modEq_iff_dvd' (Nat.le_add_right ..),Nat.add_sub_cancel_left,sq] at h
  exact Nat.squarefree_iff_prime_squarefree.mp hx p hp h

theorem one_phase {T : Finset ℕ} {M a d : ℕ}
    (ht : ∀ x ∈ T, 3 ≤ x) (base : Clear T M a)
    (L : Bool) (hd : 0 < d) (b C : ℕ) :
    ∃ N c Y : ℕ, Clear T N c ∧ M ∣ N ∧ c ≡ a [MOD M] ∧
      ∀ n, n ≡ c [MOD N] → ∀ X ≥ Y, ∀ A : Finset ℕ, (∀ i ∈ A, i ≤ X) →
        (∀ i ∈ A, Odd i ∧ i % 4 = b ∧ Rep L n (d*i)) → C * A.card ≤ X := by
  let H := M * ∏ x ∈ T, core x
  obtain ⟨e,he,hdv,_⟩ := period (m:=H)
    (Nat.mul_pos base.1 (prod_pos fun x hx => core_pos (ht x hx)))
  let D := 2*d*e
  have hD : 0 < D := by unfold D;positivity
  have hh : H ∣ fib D := hdv.trans (fib_dvd _ _ (dvd_mul_left ..))
  have hc : ∀ x ∈ T, 3 ≤ x ∧ core x ∣ fib D := fun x h =>
    ⟨ht x h,((dvd_prod_of_mem core h).trans (dvd_mul_left ..)).trans hh⟩
  obtain ⟨s,hs,Y,g⟩ := PrimeAvoidance.block (fib D+1) C
  have step (r : ℕ) (h : r ∈ s) := phase (L:=L) (b:=b) hD hd
    (dvd_mul_right ..) (hs r h).1 (hs r h).2 hc
  choose! p c u using step
  have inj : Set.InjOn p s := by
    intro r hr v hv eq
    have z := (u v hv).2.1
    rw [← eq] at z
    exact separate (hs r hr).1 (hs v hv).1 (u r hr).2.1 z (u r hr).2.2.1
  obtain ⟨N,w,hn,hm,hw,lifted⟩ := refine_class base p c (fun r h =>
    ⟨(u r h).1,fun v => (u r h).2.2.1 (v.trans ((dvd_mul_right ..).trans hh)),
      (u r h).2.2.2.1⟩) inj
  refine ⟨N,w,Y,hn,hm,hw,?_⟩
  intro n hc' X hx A ha hq
  apply g X hx A ha
  intro i hi r hr ri
  obtain ⟨o,l,v⟩ := hq i hi
  exact forbids (u r hr).1 ((lifted n hc' r hr).trans ((u r hr).2.2.2.2 i o l ri)) v

end SquareTracks

namespace SquareTracks

open Nat Finset

/-- For any initially admissible congruence, restrict to a progression
on which successful indices in P have arbitrarily small upper density. -/
def Thin (T : Finset ℕ) (L : Bool) (P : ℕ → Prop) : Prop :=
  ∀ M a, Clear T M a → ∀ C : ℕ,
    ∃ N c Y : ℕ, Clear T N c ∧ M ∣ N ∧ c ≡ a [MOD M] ∧
      ∀ n, n ≡ c [MOD N] → ∀ X ≥ Y, ∀ A : Finset ℕ, (∀ k ∈ A, k ≤ X) →
        (∀ k ∈ A, P k ∧ Rep L n k) → C * A.card ≤ X

variable {T : Finset ℕ} {L : Bool} {P Q : ℕ → Prop}

theorem Thin.union (hp : Thin T L P) (hq : Thin T L Q) :
    Thin T L (fun k => P k ∨ Q k) := by
  classical
  intro M a base C
  obtain ⟨N,b,Y,s,ds,hs,g⟩ := hp _ _ base (2*C)
  obtain ⟨K,c,Z,t,dt,ht,h⟩ := hq _ _ s (2*C)
  refine ⟨K,c,max Y Z,t,ds.trans dt,(ht.of_dvd ds).trans hs,?_⟩
  intro n nn X hx A ha ex
  have u := g n ((nn.of_dvd dt).trans ht) X ((le_max_left ..).trans hx) (A.filter P)
    (fun k e => ha k (mem_filter.mp e).1)
    (fun k e => ⟨(mem_filter.mp e).2,(ex k (mem_filter.mp e).1).2⟩)
  have v := h n nn X ((le_max_right ..).trans hx) (A.filter (fun k => ¬P k))
    (fun k e => ha k (mem_filter.mp e).1)
    (fun k e =>
      let r := ex k (mem_filter.mp e).1
      ⟨r.1.resolve_left (mem_filter.mp e).2,r.2⟩)
  have bnd := Finset.card_filter_add_card_filter_not (s:=A) P
  rw [← bnd,mul_add]
  rw [mul_assoc] at u v
  omega

def Strip (d b k : ℕ) := ∃ i : ℕ, Odd i ∧ i % 4 = b ∧ k = d*i

theorem strip {d : ℕ} (ht : ∀ x ∈ T, 3 ≤ x) (hd : 0 < d) (b : ℕ) :
    Thin T L (Strip d b) := by
  classical
  intro M a base C
  obtain ⟨N,c,Y,e,g,u,h⟩ := one_phase ht base L hd b C
  refine ⟨N,c,Y,e,g,u,?_⟩
  intro n hn X hx A ha ex
  have eq (k : ℕ) (e : k ∈ A) : d*(k/d) = k ∧ Odd (k/d) ∧ k/d % 4 = b := by
    obtain ⟨⟨i,hi,bi,rfl⟩,_⟩ := ex k e
    rw [Nat.mul_div_cancel_left _ hd]
    exact ⟨rfl,hi,bi⟩
  let f (k : ℕ) := k/d
  have inj : Set.InjOn f A := by
    intro i hi j hj e
    exact (eq i hi).1.symm.trans ((congrArg (d*·) e).trans (eq j hj).1)
  rw [←Finset.card_image_of_injOn inj]
  refine h n hn X hx _ ?_ ?_
  · intro i hi
    obtain ⟨k,e,rfl⟩ := mem_image.mp hi
    exact (Nat.div_le_self ..).trans (ha k e)
  intro i hi
  obtain ⟨k,e,rfl⟩ := mem_image.mp hi
  exact ⟨(eq k e).2.1,(eq k e).2.2,by unfold f;rw [(eq k e).1]; exact (ex k e).2⟩

theorem Thin.mono (h : Thin T L P) (f : ∀ k, Q k → P k) : Thin T L Q := by
  intro M a base C
  obtain ⟨N,b,Y,s,ds,hs,g⟩ := h _ _ base C
  refine ⟨N,b,Y,s,ds,hs,?_⟩
  exact fun n hn X hx A ha he =>
    g n hn X hx A ha (fun k hk => ⟨f k (he k hk).1,(he k hk).2⟩)

theorem dyadic (ht : ∀ x ∈ T, 3 ≤ x) (j : ℕ) :
    Thin T L (fun k => ¬2^j ∣ k) := by
  induction j with
  | zero =>
    apply (strip ht (by decide : 0 < 1) 1).mono
    simp
  | succ j ih =>
    have pos : 0 < 2^j := by positivity
    apply (ih.union ((strip ht pos 1).union (strip ht pos 3))).mono
    intro k hk
    by_cases d : 2^j ∣ k
    · right
      obtain ⟨v,rfl⟩ := d
      have o : Odd v := by
        rcases Nat.even_or_odd v with ⟨w,hw⟩|h
        · exact (hk ⟨w,by rw [hw,pow_succ];ring⟩).elim
        exact h
      have a := Nat.odd_iff.mp o
      rcases (show v % 4=1 ∨ v % 4=3 by omega) with g|g
      · exact Or.inl ⟨v,o,g,rfl⟩
      exact Or.inr ⟨v,o,g,rfl⟩
    exact Or.inl d

theorem multiples (d X : ℕ) (hd : 0 < d) (A : Finset ℕ)
    (ha : ∀ k ∈ A, k ≤ X) (g : ∀ k ∈ A, 0 < k ∧ d ∣ k) :
    d*A.card ≤ X := by
  have le : A.card ≤ (Icc 1 (X/d)).card := by
    refine card_le_card_of_injOn (fun k => k/d) ?_ ?_
    · intro k hk
      obtain ⟨pos,h⟩ := g k hk
      exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hd).mpr
        (by rw [one_mul];exact Nat.le_of_dvd pos h),Nat.div_le_div_right (ha k hk)⟩
    intro i hi k hk e
    exact (Nat.mul_div_cancel' (g i hi).2).symm.trans
      ((congrArg (d*·) e).trans (Nat.mul_div_cancel' (g k hk).2))
  rw [Nat.card_Icc,Nat.add_sub_cancel] at le
  rw [mul_comm]
  exact (Nat.le_div_iff_mul_le hd).mp le

theorem positive (ht : ∀ x ∈ T, 3 ≤ x) : Thin T L (fun k => 0 < k) := by
  classical
  intro M a base C
  let j := 2*C
  obtain ⟨N,c,Y,t,dm,ec,w⟩ := dyadic (L:=L) ht j M a base j
  refine ⟨N,c,Y,t,dm,ec,?_⟩
  intro n hn X hx A ha e
  let P (k : ℕ) := 2^j ∣ k
  have u := w n hn X hx (A.filter fun k => ¬P k)
    (fun k h => ha k (mem_filter.mp h).1)
    (fun k h => ⟨(mem_filter.mp h).2,(e k (mem_filter.mp h).1).2⟩)
  have v := multiples (2^j) X (by positivity) (A.filter P)
    (fun k h => ha k (mem_filter.mp h).1)
    (fun k h => ⟨(e k (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩)
  have b := (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n:=j)).le).trans v
  rw [←card_filter_add_card_filter_not (s:=A) P,mul_add]
  unfold j at u b
  rw [mul_assoc] at u b
  omega

end SquareTracks

/-!
# Simultaneously squarefree remainders along an admissible progression
This finite tail argument needs only a starting modulus that
eliminates the small prime constraints on the selected shifts.
-/
namespace SquarefreeProgression

open Finset

theorem square_tail {K : ℕ} (hK : 0 < K)
    (s : Finset ℕ) (hs : ∀ p ∈ s, K < p) :
    (∑ p ∈ s, 1 / (p:ℝ)^2) ≤ 1 / (K:ℝ) := by
  let f := fun j : ℕ => -(1 / ((j:ℝ) - 1))
  let m := s.sup id + K
  have sub : s ⊆ Ico (K+1) (m+1) := by
    intro p hp
    have e : p ≤ s.sup id := le_sup (f := id) hp
    exact mem_Ico.mpr ⟨hs p hp, by unfold m; omega⟩
  calc
    _ ≤ ∑ p ∈ Ico (K+1) (m+1), 1 / (p:ℝ)^2 :=
      sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
    _ ≤ ∑ p ∈ Ico (K+1) (m+1), (f (p+1) - f p) := by
      refine sum_le_sum fun p hp => ?_
      have g : 1 < (p:ℝ) := by
        have := (mem_Ico.mp hp).1
        exact_mod_cast (show 1 < p by omega)
      have d : 0 < (p:ℝ) - 1 := by linarith
      have h : 0 < (p:ℝ) := by linarith
      simp only [f, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      field_simp
      linarith
    _ = f (m+1) - f (K+1) := sum_Ico_sub f (by unfold m; omega)
    _ ≤ _ := by
      simp only [f, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      have : 0 ≤ 1 / (m:ℝ) := by positivity
      linarith

/-- The count in a single congruence class when the modulus is at most X. -/
theorem one_class (s : Finset ℕ) {X D : ℕ} (hx : ∀ n ∈ s, n ≤ X) (hD : D ≤ X)
    (hc : ∀ x ∈ s, ∀ y ∈ s, x ≡ y [MOD D]) :
    s.card * D ≤ 2 * X := by
  have hc' : s.card ≤ X/D+1 := by
    rw [← card_range (X/D+1)]
    apply card_le_card_of_injOn (fun x => x/D)
    · exact fun x h => mem_range.mpr (Nat.lt_succ_of_le <| Nat.div_le_div_right (hx x h))
    intro x h y g hxy
    change x/D = y/D at hxy
    have e : x % D = y % D := hc x h y g
    calc
      x = x % D + D * (x/D) := (Nat.mod_add_div _ _).symm
      _ = y := by rw [e, hxy, Nat.mod_add_div]
  calc
    _ ≤ (X / D+1)*D := Nat.mul_le_mul_right D hc'
    _ ≤ _ := by rw [Nat.succ_mul]; have := Nat.div_mul_le_self X D; omega

/-- The large-square tail counts distinct positive multiples for a
fixed index. No CRT or independence of different indices is required. -/
theorem tail_one {X Y u : ℕ} (hY : 0 < Y) (A : Finset ℕ)
    (hx : ∀ n ∈ A, n ≤ X)
    (h : ∀ n ∈ A, u < n ∧ ∃ p : ℕ, Y < p ∧ p^2 ∣ n-u) :
    (A.card : ℝ) ≤ X / (Y:ℝ) := by
  let U := Ioc Y X
  let B (p : ℕ) := A.filter (fun n => p^2 ∣ n-u)
  have cover : A ⊆ U.biUnion B := by
    intro n hn
    obtain ⟨hu,p,hp,hd⟩ := h n hn
    have k := Nat.le_of_dvd (Nat.sub_pos_of_lt hu) hd
    have hpx : p ≤ X := by
      have := hx _ hn
      nlinarith [Nat.sub_le n u]
    exact mem_biUnion.mpr ⟨p,mem_Ioc.mpr ⟨hp,hpx⟩,mem_filter.mpr ⟨hn,hd⟩⟩
  have inner (p : ℕ) (hp : p ∈ U) :
      ((B p).card:ℝ) ≤ X * (1 / (p:ℝ)^2) := by
    have bound : (B p).card ≤ X/(p^2) := by
      have hc : (Icc 1 (X/(p^2))).card = X/(p^2) := by rw [Nat.card_Icc, Nat.add_sub_cancel]
      rw [← hc]
      apply card_le_card_of_injOn (fun n => (n-u)/(p^2))
      · intro n hn
        obtain ⟨h₁,h₂⟩ := mem_filter.mp hn
        have k := Nat.le_of_dvd (Nat.sub_pos_of_lt (h n h₁).1) h₂
        exact mem_Icc.mpr ⟨Nat.div_pos k (pow_pos (lt_trans hY (mem_Ioc.mp hp).1) _), Nat.div_le_div_right
          ((Nat.sub_le n u).trans (hx n h₁))⟩
      intro n hn m hm e
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hn
      obtain ⟨g₁,g₂⟩ := mem_filter.mp hm
      have q : n-u = m-u := by
        rw [← Nat.div_mul_cancel h₂, ← Nat.div_mul_cancel g₂]
        exact congrArg (· * p^2) e
      have := (h n h₁).1
      have := (h m g₁).1
      omega
    have hpy := (mem_Ioc.mp hp).1
    have hp' : 0 < p := by omega
    rw [mul_one_div, le_div_iff₀ (by positivity : 0 < (p:ℝ)^2)]
    exact_mod_cast Nat.mul_le_of_le_div (p^2) _ _ bound
  calc
    _ ≤ ∑ p ∈ U, ((B p).card:ℝ) := by
      exact_mod_cast (card_le_card cover).trans card_biUnion_le
    _ ≤ ∑ p ∈ U, X * (1 / (p:ℝ)^2) := sum_le_sum inner
    _ ≤ _ := by
      rw [← mul_sum, ← mul_one_div]
      exact mul_le_mul_of_nonneg_left (square_tail hY U
        (fun _ h => (mem_Ioc.mp h).1)) (by positivity)

theorem medium {X M u B Y : ℕ} (hB : 0 < B) (hc : M * Y^2 ≤ X)
    (A : Finset ℕ) (ha : ∀ n ∈ A, n ≤ X) (co : ∀ x ∈ A, ∀ y ∈ A, x ≡ y [MOD M])
    (h : ∀ n ∈ A, ∃ p : ℕ, B < p ∧ p ≤ Y ∧ M.Coprime p ∧ n ≡ u [MOD p^2]) :
    (A.card : ℝ) * M * B ≤ 2 * X := by
  let s := (Ioc B Y).filter (M.Coprime ·)
  let U (p : ℕ) := A.filter (fun n => n ≡ u [MOD p^2])
  have cover : A ⊆ s.biUnion U := by
    intro x hx
    obtain ⟨p,b,y,g,t⟩ := h x hx
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨b,y⟩,g⟩,mem_filter.mpr ⟨hx,t⟩⟩
  have inner (p : ℕ) (hp : p ∈ s) :
      ((U p).card:ℝ) * M ≤ 2 * X * (1/(p:ℝ)^2) := by
    obtain ⟨l,cp⟩ := mem_filter.mp hp
    obtain ⟨b,y⟩ := mem_Ioc.mp l
    have pos : 0 < p := hB.trans b
    have e : M*p^2 ≤ X := (Nat.mul_le_mul_left M (Nat.pow_le_pow_left y 2)).trans hc
    have bound := one_class (U p) (fun n hn => ha n (mem_filter.mp hn).1) e
      (fun x hx y hy => (Nat.modEq_and_modEq_iff_modEq_mul (cp.pow_right 2)).mp
        ⟨co x (mem_filter.mp hx).1 y (mem_filter.mp hy).1,
        (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm⟩)
    rw [mul_one_div,le_div_iff₀ (by positivity : 0 < (p:ℝ)^2),mul_assoc]
    exact_mod_cast bound
  suffices e : (A.card:ℝ) * M ≤ 2 * X * (1 / (B:ℝ)) by
    rwa [mul_one_div,le_div_iff₀ (by positivity : (0:ℝ) < B)] at e
  calc
    _ ≤ (∑ p ∈ s, ((U p).card:ℝ))*M := by
      have b : (A.card:ℝ) ≤ ∑ p ∈ s, ((U p).card:ℝ) := by
        exact_mod_cast (card_le_card cover).trans card_biUnion_le
      exact mul_le_mul_of_nonneg_right b (by positivity)
    _ ≤ ∑ p ∈ s, 2 * X * (1 / (p:ℝ)^2) := by rw [sum_mul];exact sum_le_sum inner
    _ ≤ _ := by
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left (square_tail hB s
        (fun p h => (mem_Ioc.mp (mem_filter.mp h).1).1)) (by positivity)

/-- Separate primes by comparing their square to the length of our
progression, keeping the error of the tail independent of the modulus. -/
theorem one_shift {X M a B u : ℕ} (hb : 0 < B) (hm : 0 < M)
    (hy : M*(M*B)^2 ≤ X)
    (hs : ∀ p : ℕ, p.Prime → p ≤ B → p ∣ M)
    (avoid : ∀ p : ℕ, p.Prime → p ∣ M → ¬ a ≡ u [MOD p])
    (A : Finset ℕ) (ha : ∀ n ∈ A, u < n ∧ n ≤ X ∧ n ≡ a [MOD M] ∧ ¬ Squarefree (n-u)) :
    A.card * M * B ≤ 3 * X := by
  classical
  let Y := M*B
  let P (n : ℕ) := ∃ p : ℕ, Y < p ∧ p^2 ∣ n-u
  have tl := tail_one (X:=X) (u:=u) (Nat.mul_pos hm hb) (A.filter P)
    (fun n hn => (ha n (mem_filter.mp hn).1).2.1)
    (fun n hn => ⟨(ha n (mem_filter.mp hn).1).1,(mem_filter.mp hn).2⟩)
  rw [le_div_iff₀ (by positivity : (0:ℝ) < ↑(M*B))] at tl
  have tl' : (A.filter P).card*(M*B) ≤ X := by exact_mod_cast tl
  let V := A.filter (fun n => ¬P n)
  have hu (n : ℕ) (hn : n ∈ V) := ha n (mem_filter.mp hn).1
  have h (n : ℕ) (hn : n ∈ V) :
      ∃ p : ℕ, B < p ∧ p ≤ M*B ∧ M.Coprime p ∧ n ≡ u [MOD p^2] := by
    obtain ⟨e,_,c,g⟩ := hu n hn
    simp only [Nat.squarefree_iff_prime_squarefree,not_forall,not_not] at g
    obtain ⟨p,hp,hd⟩ := g
    rw [←sq] at hd
    have hit := ((Nat.modEq_iff_dvd' e.le).mpr hd).symm
    have ex : ¬p ∣ M := fun m => avoid p hp m
      ((c.of_dvd m).symm.trans (hit.of_dvd (dvd_pow_self p (by decide : 2≠0))))
    exact ⟨p,lt_of_not_ge (fun b => ex (hs p hp b)),
      le_of_not_gt fun y => (mem_filter.mp hn).2 ⟨p,y,hd⟩, (hp.coprime_iff_not_dvd.mpr ex).symm,hit⟩
  have e := medium hb hy V (fun n hn => (hu n hn).2.1)
    (fun x hx y hy => (hu x hx).2.2.1.trans (hu y hy).2.2.1.symm) h
  have g : V.card*M*B ≤ 2 * X := by exact_mod_cast e
  rw [←card_filter_add_card_filter_not (s:=A) P,add_mul,add_mul]
  rw [←mul_assoc] at tl'
  unfold V at g
  omega

/-- A concrete positive lower density with any finite lower cutoff.
No local solubility at large primes needs to be checked. -/
theorem many {M a B : ℕ} (T : Finset ℕ) (E : ℕ)
    (hm : 0 < M) (hb : 0 < B) (cost : 12*T.card ≤ B)
    (hs : ∀ p : ℕ, p.Prime → p ≤ B → p ∣ M)
    (avoid : ∀ p : ℕ, p.Prime → p ∣ M → ∀ u ∈ T, ¬ a ≡ u [MOD p]) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∃ S : Finset ℕ, X ≤ S.card*(4*M) ∧
      ∀ n ∈ S, E < n ∧ n ≤ X ∧ n ≡ a [MOD M] ∧
        ∀ u ∈ T, u < n ∧ Squarefree (n-u) := by
  classical
  let H := E + T.sup id + 1
  let f (k : ℕ) := a + M*(H+k)
  have low (k : ℕ) : H ≤ f k := by
    have := Nat.le_mul_of_pos_left (H+k) hm
    unfold f
    omega
  refine ⟨max (2*f 0) (M*(M*B)^2),?_⟩
  intro X hx
  obtain ⟨hx,hy⟩ := max_le_iff.mp hx
  let R := range ((X-f 0)/M+1)
  let A := R.image f
  have ha : ∀ n ∈ A, E < n ∧ n ≤ X ∧ n ≡ a [MOD M] ∧ ∀ u ∈ T, u < n := by
    intro n hn
    obtain ⟨k,h,rfl⟩ := mem_image.mp hn
    have e := low k
    unfold H at e
    refine ⟨by omega,?_,?_,?_⟩
    · have u := (Nat.le_div_iff_mul_le hm).mp (Nat.le_of_lt_succ (mem_range.mp h))
      rw [mul_comm] at u
      unfold f at hx u ⊢
      rw [mul_add]
      rw [add_zero] at hx u
      omega
    · unfold f
      exact Nat.ModEq.symm ((Nat.modEq_iff_dvd' (Nat.le_add_right ..)).mpr
        (by rw [Nat.add_sub_cancel_left];exact dvd_mul_right ..))
    intro u hu
    have : u ≤ T.sup id := le_sup (f:=id) hu
    omega
  have total : X ≤ A.card*M*2 := by
    have fi : Function.Injective f := by
      intro i j e
      exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel e))
    rw [show A=R.image f from rfl,card_image_of_injective _ fi,show R=range ((X-f 0)/M+1) from rfl,
      card_range,Nat.succ_mul]
    have q := Nat.mod_add_div (X-f 0) M
    rw [mul_comm M] at q
    have l := Nat.mod_lt (X-f 0) hm
    omega
  let U (u : ℕ) := A.filter (fun n => ¬Squarefree (n-u))
  let F := T.biUnion U
  have bad : F.card*M*4 ≤ X := by
    have u : F.card*M*B ≤ T.card*(3*X) := by
      calc
        _ ≤ (∑ u ∈ T, (U u).card)*M*B :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ card_biUnion_le)
        _ ≤ ∑ _ ∈ T, 3*X := by
          rw [sum_mul,sum_mul]
          refine sum_le_sum fun u hu => one_shift hb hm hy hs
            (fun p hp hd => avoid p hp hd u hu) _ ?_
          intro n hn
          obtain ⟨e,l⟩ := mem_filter.mp hn
          obtain ⟨_,s,t,v⟩ := ha _ e
          exact ⟨v _ hu,s,t,l⟩
        _ = _ := by simp
    apply Nat.le_of_mul_le_mul_right _ hb
    calc
      _ = F.card*M*B*4 := by ring
      _ ≤ T.card*(3*X)*4 := Nat.mul_le_mul_right _ u
      _ = X*(12*T.card) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ cost
  refine ⟨A \ F,?_,?_⟩
  · have eq := Nat.mul_le_mul_right M (card_le_card_sdiff_add_card (s:=A) (t:=F))
    rw [add_mul] at eq
    rw [mul_comm 4,←mul_assoc]
    omega
  intro n hn
  obtain ⟨e,g⟩ := mem_sdiff.mp hn
  obtain ⟨l,u,r,s⟩ := ha n e
  exact ⟨l,u,r,fun x h => ⟨s _ h,of_not_not fun z =>
    g (mem_biUnion.mpr ⟨x,h,mem_filter.mpr ⟨e,z⟩⟩)⟩⟩

end SquarefreeProgression

namespace SquareTracks

open Nat Finset

theorem grows (j : ℕ) : 2^j ≤ fib (2*j+2) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 2*(j+1)+2=2*j+2+2 by omega,fib_add_two,pow_succ]
    have := @fib_le_fib_succ (2*j+2)
    omega

theorem bounded {n k : ℕ} {L : Bool} (hn : 2 ≤ n) (h : Rep L n k) :
    k ≤ 5*Nat.log 2 n := by
  have hl : 1 ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le (by decide : 1 < 2) (by simpa using hn)
  by_cases b : k < 2
  · omega
  obtain ⟨x,_,_,rfl⟩ := h
  let j := (k-2)/2
  have g : 2^j ≤ val L k+x := (grows j).trans <| le_trans
    (fib_mono (show 2*j+2 ≤ k by omega)) ((below L k).1.trans (Nat.le_add_right ..))
  have e := Nat.le_log_of_pow_le (by decide : 1 < 2) g
  omega

def start (L : Bool) : ℕ := if L then 1 else 2

/-- Designate arbitrarily many indices of each kind with mutually
compatible shift values. One can still impose both restrictions. -/
theorem seeds (K : ℕ) {M : ℕ} (hm : 0 < M) :
    ∃ T : Finset ℕ, T.card ≤ 2*K ∧ (∀ x ∈ T, 3 ≤ x) ∧ Clear T M 2 ∧
      ∀ L : Bool, ∃ A : Finset ℕ, A.card = K ∧
        ∀ i ∈ A, start L ≤ i ∧ val L i ∈ T := by
  obtain ⟨d,hd,_,per⟩ := period hm
  let f (L : Bool) (k : ℕ) := start L+d*(k+4)
  let g (L : Bool) (k : ℕ) := val L (f L k)
  let T := (range K).image (g true) ∪ (range K).image (g false)
  have e (L : Bool) (k : ℕ) : 3 ≤ g L k ∧ g L k ≡ 1 [MOD M] := by
    have b : val L (start L) = 1 := by cases L <;> decide
    have le : 4 ≤ f L k := by
      have := Nat.le_mul_of_pos_left (k+4) hd
      unfold f;omega
    exact ⟨(show 3 ≤ fib 4 by decide).trans ((fib_mono le).trans (below ..).1),
      (per L (start L) (k+4)).trans (by rw [b])⟩
  have r : ∀ x ∈ T, 3 ≤ x ∧ x ≡ 1 [MOD M] := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · obtain ⟨k,_,rfl⟩ := mem_image.mp h
      exact e _ _
    obtain ⟨k,_,rfl⟩ := mem_image.mp h
    exact e _ _
  refine ⟨T,?_,fun x h => (r x h).1,⟨hm,?_⟩,?_⟩
  · exact (card_union_le ..).trans ((Nat.add_le_add Finset.card_image_le
      Finset.card_image_le).trans (by rw [card_range,two_mul]))
  · intro p hp hpm x hx g
    have hit : 2 ≡ 1 [MOD p] := g.trans ((r _ hx).2.of_dvd hpm)
    exact hp.not_dvd_one ((Nat.modEq_iff_dvd' (by decide : 1 ≤ 2)).mp hit.symm)
  intro L
  have inj : Function.Injective (f L) := by
    intro i j e
    exact Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel e))
  refine ⟨(range K).image (f L),by rw [card_image_of_injective _ inj,card_range],?_⟩
  intro i hi
  obtain ⟨k,e,rfl⟩ := mem_image.mp hi
  refine ⟨Nat.le_add_right ..,?_⟩
  cases L
  · exact mem_union_right _ (mem_image_of_mem (g false) e)
  exact mem_union_left _ (mem_image_of_mem (g true) e)

theorem luc_old {k : ℕ} (hk : 0 < k) : luc k = fib (k-1) + fib (k+1) := by
  have e := luc_eq k
  have g := @fib_add_two (k-1)
  rw [show k-1+2=k+1 by omega,show k-1+1=k by omega] at g
  omega

theorem simultaneous (K C : ℕ) :
    ∃ D X₀ : ℕ, 0 < D ∧ ∀ X ≥ X₀, ∃ S : Finset ℕ, X ≤ S.card*D ∧
      ∀ n ∈ S, 1 < n ∧ n ≤ X ∧ ∀ L : Bool, ∃ A : Finset ℕ,
        (∀ k, k ∈ A ↔ start L ≤ k ∧ Rep L n k) ∧ K ≤ A.card ∧ C*A.card ≤ Nat.log 2 n := by
  classical
  let B := 24*K+1
  obtain ⟨T,sz,h,clear,cert⟩ := seeds K (Nat.factorial_pos B)
  obtain ⟨M,a,Y,hM,hb,_,f⟩ := positive (L:=false) h _ _ clear (5*C)
  obtain ⟨N,b,Z,hN,hm,eb,g⟩ := positive (L:=true) h _ _ hM (5*C)
  let E := 2^(Y+Z+1)
  have pos : 0 < E := by unfold E; positivity
  have dv (p : ℕ) (hp : p.Prime) (e : p ≤ B) : p ∣ N :=
    (Nat.dvd_factorial hp.pos e).trans (hb.trans hm)
  obtain ⟨X₀,good⟩ := SquarefreeProgression.many T E hN.1
    (show 0 < B by omega) (by unfold B;omega) dv hN.2
  refine ⟨4*N,X₀,Nat.mul_pos (by decide) hN.1,?_⟩
  intro X hX
  obtain ⟨S,hs,worked⟩ := good X hX
  refine ⟨S,hs,?_⟩
  intro n hn
  obtain ⟨low,up,cl,rem⟩ := worked n hn
  have len := Nat.le_log_of_pow_le (by decide : 1 < 2) low.le
  have hn' : 1 < n := by omega
  refine ⟨hn',up,?_⟩
  intro L
  let W := 5*Nat.log 2 n
  let A := (range (W+1)).filter fun k => start L ≤ k ∧ Rep L n k
  have e (k : ℕ) : k ∈ A ↔ start L ≤ k ∧ Rep L n k := by
    unfold A
    rw [mem_filter]
    exact and_iff_right_of_imp (fun h => mem_range.mpr (Nat.lt_succ_of_le (bounded hn' h.2)))
  refine ⟨A,e,?_,?_⟩
  · obtain ⟨V,v,hv⟩ := cert L
    rw [← v]
    apply card_le_card
    intro i hi
    obtain ⟨l,t⟩ := hv i hi
    obtain ⟨lt,sq⟩ := rem _ t
    exact (e i).mpr ⟨l,n-val L i,Nat.sub_pos_of_lt lt,sq,Nat.add_sub_of_le lt.le⟩
  have hi : ∀ k ∈ A, k ≤ W := fun k h => bounded hn' ((e k).mp h).2
  have hr (k : ℕ) (h : k ∈ A) : 0 < k ∧ Rep L n k := by
    obtain ⟨le,r⟩ := (e k).mp h
    exact ⟨lt_of_lt_of_le (by cases L <;> decide) le,r⟩
  have bnd : 5*C*A.card ≤ W := by
    cases L
    · exact f n ((cl.of_dvd hm).trans eb) W (by unfold W;omega) A hi hr
    exact g n cl W (by unfold W;omega) A hi hr
  rw [mul_assoc] at bnd
  exact Nat.le_of_mul_le_mul_left bnd (by decide)

/-- Both representation counts can simultaneously be arbitrarily
large and arbitrarily small relative to the logarithmic scale.
For each pair of requirements this happens on a set of positive
lower density. -/
theorem rare_counts : (by
  classical
  exact
    ∀ K C : ℕ, ∃ D X₀ : ℕ, 0 < D ∧ ∀ X ≥ X₀, ∃ S : Finset ℕ, X ≤ S.card * D ∧
      ∀ n ∈ S, 1 < n ∧ n ≤ X ∧ ∀ L : Bool, ∃ A : Finset ℕ,
        (∀ k, k ∈ A ↔ (if L then 1 else 2) ≤ k ∧
          ∃ m : ℕ, 0 < m ∧ Squarefree m ∧
            (if L then Nat.fib (k-1) + Nat.fib (k+1) else Nat.fib k) + m = n) ∧
          K ≤ A.card ∧ C * A.card ≤ Nat.log 2 n) := by
  intro K C
  obtain ⟨D,X₀,hd,g⟩ := simultaneous K C
  refine ⟨D,X₀,hd,?_⟩
  intro X hx
  obtain ⟨S,z,w⟩ := g _ hx
  refine ⟨S,z,?_⟩
  intro n hn
  obtain ⟨l,u,e⟩ := w n hn
  refine ⟨l,u,?_⟩
  intro L
  obtain ⟨A,b,r⟩ := e L
  refine ⟨A,?_,r⟩
  intro k
  rw [b]
  apply and_congr_right
  intro hk
  have h : 0 < k := lt_of_lt_of_le (by cases L <;> decide) hk
  cases L
  · rfl
  simp only [Rep,val,ite_true,luc_old h]

end SquareTracks

theorem Conjectures.Oeis.RareCounts : (by
  classical
  exact
    ∀ K C : ℕ, ∃ D X₀ : ℕ, 0 < D ∧ ∀ X ≥ X₀, ∃ S : Finset ℕ, X ≤ S.card * D ∧
      ∀ n ∈ S, 1 < n ∧ n ≤ X ∧ ∀ L : Bool, ∃ A : Finset ℕ,
        (∀ k, k ∈ A ↔ (if L then 1 else 2) ≤ k ∧
          ∃ m : ℕ, 0 < m ∧ Squarefree m ∧
            (if L then Nat.fib (k-1) + Nat.fib (k+1) else Nat.fib k) + m = n) ∧
          K ≤ A.card ∧ C * A.card ≤ Nat.log 2 n) :=
  SquareTracks.rare_counts
