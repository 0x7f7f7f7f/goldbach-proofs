import Mathlib

/-!
How closely can the initial squarefree word repeat?

This quantitative version of the squarefree question in Erdős,
Some Unconventional Problems in Number Theory, item 5, counts errors.
The prime-square obstruction to exact returns is prior work. See the
note posted by Boon Suan Ho at boonsuan.github.io/erdos675_squarefree.pdf
with its attribution to Claude Opus 5.5. That note gives a stronger
exponent for the lower bound on the first exact return.

We prove uniform finite estimates for losses and changes. Count
squarefree terms in nonzero residue classes and control the double
count. For the upper bound average shifts over a progression.
-/

/-! Elementary squarefree representatives of nonzero residue classes
modulo prime squares and a uniform lower bound on their number. -/
namespace PrimeSquareAP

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

theorem reciprocal (s : Finset ℕ) (h : ∀ q ∈ s, 2 ≤ q) :
    (∑ q ∈ s, 1 / (q:ℝ)^2) ≤ 3/4 := by
  by_cases hs : 2 ∈ s
  · rw [← add_sum_erase s _ hs]
    have r := square_tail (by decide : 0 < 2) (s.erase 2) fun q hq => by
      obtain ⟨e,u⟩ := mem_erase.mp hq
      exact lt_of_le_of_ne (h q u) (Ne.symm e)
    norm_num at r ⊢
    linarith
  · have r := square_tail (by decide : 0 < 2) s (fun q hq =>
      lt_of_le_of_ne (h q hq) (by rintro rfl; contradiction))
    norm_num at r ⊢
    linarith

theorem one_class (s : Finset ℕ) {X D : ℕ} (hx : ∀ n ∈ s, n ≤ X)
    (hc : ∀ x ∈ s, ∀ y ∈ s, x ≡ y [MOD D]) :
    s.card ≤ X/D+1 := by
  rw [← card_range (X/D+1)]
  apply card_le_card_of_injOn (fun x => x/D)
  · exact fun x h => mem_range.mpr (Nat.lt_succ_of_le <| Nat.div_le_div_right (hx x h))
  intro x h y g hxy
  change x/D = y/D at hxy
  have e : x % D = y % D := hc x h y g
  exact (Nat.mod_add_div x D).symm.trans (by rw [e,hxy,Nat.mod_add_div])

theorem small {p K : ℕ} (hp : p.Prime) (A : Finset ℕ)
    (hx : ∀ a ∈ A, a ≤ 256*K*p^2)
    (hc : ∀ x ∈ A, ∀ y ∈ A, x ≡ y [MOD p^2])
    (h : ∀ a ∈ A, ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ q ≤ 32*K ∧ q^2 ∣ a) :
    A.card ≤ 224*K := by
  let T := (Icc 2 (32*K)).filter fun q => q.Prime ∧ q ≠ p
  let U (q : ℕ) := A.filter fun a => q^2 ∣ a
  have cover : A ⊆ T.biUnion U := by
    intro a ha
    obtain ⟨q,hq,ne,b,dv⟩ := h a ha
    exact mem_biUnion.mpr ⟨q,mem_filter.mpr ⟨mem_Icc.mpr ⟨hq.two_le,b⟩,hq,ne⟩,
      mem_filter.mpr ⟨ha,dv⟩⟩
  have bound (q : ℕ) (hq : q ∈ T) : ((U q).card:ℝ) ≤ 256*K*(1/(q:ℝ)^2)+1 := by
    obtain ⟨_,pr,ne⟩ := mem_filter.mp hq
    have cp := (((Nat.coprime_primes hp pr).mpr (Ne.symm ne)).pow_left 2).pow_right 2
    have ct := one_class (U q) (fun x hx' => hx x (mem_filter.mp hx').1) (D:=p^2*q^2)
      (fun x hx' y hy => (Nat.modEq_and_modEq_iff_modEq_mul cp).mp
        ⟨hc x (mem_filter.mp hx').1 y (mem_filter.mp hy).1,
          (Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hx').2).trans
            (Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hy).2).symm⟩)
    have d : 256*K*p^2 = p^2*(256*K) := by ring
    rw [d,← Nat.div_div_eq_div_mul,Nat.mul_div_cancel_left _ (pow_pos hp.pos 2)] at ct
    rw [mul_one_div]
    have b := Nat.cast_div_le (α:=ℝ) (m:=256*K) (n:=q^2)
    push_cast at b
    exact (show ((U q).card:ℝ) ≤ ((256*K / q^2 : ℕ):ℝ)+1 by exact_mod_cast ct).trans
      (add_le_add b le_rfl)
  have len : T.card ≤ 32*K := (card_filter_le ..).trans (by rw [Nat.card_Icc];omega)
  have cost : (A.card:ℝ) ≤ 224*K := by
    calc
      _ ≤ ∑ q ∈ T, ((U q).card:ℝ) := by exact_mod_cast (card_le_card cover).trans card_biUnion_le
      _ ≤ ∑ q ∈ T, (256*K*(1/(q:ℝ)^2)+1) := sum_le_sum bound
      _ = 256*K*(∑ q ∈ T, 1/(q:ℝ)^2) + T.card := by rw [sum_add_distrib,← mul_sum];simp
      _ ≤ 256*K*(3/4:ℝ)+32*K := add_le_add
        (mul_le_mul_of_nonneg_left (reciprocal T
          (fun q hq => (mem_Icc.mp (mem_filter.mp hq).1).1)) (by positivity))
        (by exact_mod_cast len)
      _ = _ := by ring
  exact_mod_cast cost

theorem sign_ordered {p x y : ℕ} (hp : p.Prime) (p2 : 2 < p)
    (cp : p.Coprime x) (xy : x ≤ y) (h : x^2 ≡ y^2 [MOD p^2]) :
    x ≡ y [MOD p^2] ∨ p^2 ∣ x+y := by
  have f : (y^2-x^2) = (y-x)*(x+y) := by
    apply Nat.sub_eq_of_eq_add
    rw [← Nat.sub_add_cancel xy]
    rw [Nat.add_sub_cancel]
    ring
  have t := (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left xy 2)).mp h
  rw [f] at t
  by_cases d : p ∣ y-x
  · have c : p.Coprime (x+y) := by
      apply hp.coprime_iff_not_dvd.mpr
      intro a
      have w : p ∣ 2*x := by
        have g := Nat.dvd_sub a d
        rw [show x+y-(y-x) = 2*x by omega] at g
        exact g
      exact p2.not_ge (Nat.le_of_dvd (by decide) (cp.dvd_of_dvd_mul_right w))
    exact Or.inl ((Nat.modEq_iff_dvd' xy).mpr ((c.pow_left 2).dvd_of_dvd_mul_right t))
  exact Or.inr (((hp.coprime_iff_not_dvd.mpr d).pow_left 2).dvd_of_dvd_mul_left t)

theorem at_most_two {p : ℕ} (hp : p.Prime) (p2 : 2 < p) (Q : Finset ℕ)
    (b : ∀ q ∈ Q, q ≤ 16*p^2)
    (cp : ∀ q ∈ Q, p.Coprime q)
    (eq : ∀ x ∈ Q, ∀ y ∈ Q, x^2 ≡ y^2 [MOD p^2]) :
    Q.card ≤ 34 := by
  rcases Q.eq_empty_or_nonempty with e|⟨z,hz⟩
  · simp [e]
  let V := Q.filter fun q => q ≡ z [MOD p^2]
  let W := Q.filter fun q => p^2 ∣ q+z
  have cov : Q ⊆ V ∪ W := by
    intro x hx
    have g : x ≡ z [MOD p^2] ∨ p^2 ∣ x+z := by
      rcases le_total x z with h|h
      · exact sign_ordered hp p2 (cp x hx) h (eq x hx z hz)
      exact (sign_ordered hp p2 (cp z hz) h (eq z hz x hx)).imp
        Nat.ModEq.symm (by rw [add_comm];exact id)
    exact g.elim (fun a => mem_union_left _ (mem_filter.mpr ⟨hx,a⟩))
      (fun a => mem_union_right _ (mem_filter.mpr ⟨hx,a⟩))
  have v := one_class V (fun x hx => b x (mem_filter.mp hx).1) (D:=p^2)
    (fun x hx y hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have w := one_class W (fun x hx => b x (mem_filter.mp hx).1) (D:=p^2)
    (fun x hx y hy => Nat.ModEq.add_right_cancel (Nat.ModEq.refl z)
      ((Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hx).2).trans
        (Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hy).2).symm))
  have g := (card_le_card cov).trans (card_union_le ..)
  rw [Nat.mul_div_cancel _ (pow_pos hp.pos 2)] at v w
  omega

/-- Large square divisors can be counted by complementary factors
less than p, even in nonunit classes. -/
theorem large {p K : ℕ} (hp : p.Prime) (hK : p ≤ K) (A : Finset ℕ)
    (hx : ∀ a ∈ A, 0 < a ∧ a ≤ 256*K*p^2)
    (hc : ∀ x ∈ A, ∀ y ∈ A, x ≡ y [MOD p^2])
    (h : ∀ a ∈ A, ∃ q : ℕ, q.Prime ∧ 32*K < q ∧ q^2 ∣ a) :
    A.card ≤ 9*p := by
  let T := Icc 1 (p/4)
  let Q (m : ℕ) := (Icc 1 (16*p^2)).filter fun q => p.Coprime q ∧ m*q^2 ∈ A
  let U (m : ℕ) := (Q m).image fun q => m*q^2
  have p0 := hp.pos
  have cover : A ⊆ T.biUnion U := by
    intro a ha
    obtain ⟨q,pr,b,m,e⟩ := h a ha
    rw [mul_comm] at e
    obtain ⟨pos,u⟩ := hx a ha
    rw [e] at pos u
    have mp : 1 ≤ m := (Nat.pos_of_mul_pos_right pos)
    have bd : m ≤ p/4 := by
      have l : m*(32*K)^2 ≤ 256*K*p^2 :=
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b.le 2)).trans u
      rw [Nat.le_div_iff_mul_le (by decide : 0 < 4)]
      have kp := p0.trans_le hK
      apply Nat.le_of_mul_le_mul_left (c:=256*K*K) _ (by positivity)
      calc
        _ = m*(32*K)^2 := by ring
        _ ≤ 256*K*p^2 := l
        _ = 256*K*p*p := by ring
        _ ≤ 256*K*K*p := Nat.mul_le_mul_right p (Nat.mul_le_mul_left _ hK)
    have qbd : q ≤ 16*p^2 := by
      by_contra! t
      have r := (Nat.le_mul_of_pos_left _ mp).trans u
      have w : 256*K*p^2 ≤ 32*K*(16*p^2) := by
        rw [show 32*K*(16*p^2)=2*(256*K*p^2) by ring]
        omega
      exact (Nat.mul_lt_mul_of_lt_of_lt b t).not_ge (by rw [← sq];exact r.trans w)
    have cp : p.Coprime q := (Nat.coprime_primes hp pr).mpr (by omega)
    exact mem_biUnion.mpr ⟨m,mem_Icc.mpr ⟨mp,bd⟩,mem_image.mpr
      ⟨q,mem_filter.mpr ⟨mem_Icc.mpr ⟨pr.pos,qbd⟩,cp,e ▸ ha⟩,e.symm⟩⟩
  have sz (m : ℕ) (hm : m ∈ T) : (U m).card ≤ 34 := by
    obtain ⟨mp,ml⟩ := mem_Icc.mp hm
    have cm : p.Coprime m := hp.coprime_iff_not_dvd.mpr fun v =>
      (show m < p by omega).not_ge (Nat.le_of_dvd mp v)
    refine card_image_le.trans (at_most_two hp (by omega) (Q m)
      (fun x hx => (mem_Icc.mp (mem_filter.mp hx).1).2)
      (fun x hx => (mem_filter.mp hx).2.1) ?_)
    intro x hx y hy
    exact Nat.ModEq.cancel_left_of_coprime (cm.pow_left 2)
      (hc _ (mem_filter.mp hx).2.2 _ (mem_filter.mp hy).2.2)
  calc
    _ ≤ ∑ m ∈ T, (U m).card := (card_le_card cover).trans card_biUnion_le
    _ ≤ ∑ _m ∈ T, 34 := sum_le_sum sz
    _ ≤ 9*p := by rw [sum_const,smul_eq_mul];unfold T;rw [Nat.card_Icc];omega

/-- A squarefree number lost by a shift for the specified prime. -/
def lost (p t X : ℕ) : Finset ℕ :=
  (Icc 1 X).filter fun a => Squarefree a ∧ p^2 ∣ a+t

theorem full_blocks {p K t : ℕ} (hp : p.Prime) (hK : p ≤ K) (ht : ¬ p^2 ∣ t) :
    23*K ≤ (lost p t (256*K*p^2)).card := by
  classical
  let r := p^2 - t % p^2
  let f := fun k => k*p^2+r
  let A := (range (256*K)).image f
  have pos := pow_pos hp.pos 2
  have rp : 0 < r := Nat.sub_pos_of_lt (Nat.mod_lt _ pos)
  have dh : p^2 ∣ r+t := by
    have u := Nat.mod_add_div t (p^2)
    have e : r+t = p^2 + p^2*(t/p^2) := by
      have b := Nat.mod_lt t pos
      unfold r
      omega
    rw [e]
    exact dvd_add (dvd_refl _) (dvd_mul_right ..)
  have ar (a : ℕ) (ha : a ∈ A) :
      (0 < a ∧ a ≤ 256*K*p^2) ∧ p^2 ∣ a+t := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ha
    unfold f
    refine ⟨⟨by omega,?_⟩,?_⟩
    · calc
        _ ≤ k*p^2+p^2 := Nat.add_le_add_left (Nat.sub_le ..) _
        _ = (k+1)*p^2 := (Nat.succ_mul ..).symm
        _ ≤ _ := Nat.mul_le_mul_right _ (mem_range.mp hk)
    · rw [add_assoc]
      exact dvd_add (dvd_mul_left ..) dh
  have eq (x : ℕ) (hx : x ∈ A) (y : ℕ) (hy : y ∈ A) : x ≡ y [MOD p^2] :=
    Nat.ModEq.add_right_cancel (Nat.ModEq.refl t)
      ((Nat.modEq_zero_iff_dvd.mpr (ar x hx).2).trans
        (Nat.modEq_zero_iff_dvd.mpr (ar y hy).2).symm)
  let B := A.filter (fun a => ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ q ≤ 32*K ∧ q^2 ∣ a)
  let C := A.filter (fun a => ∃ q : ℕ, q.Prime ∧ 32*K < q ∧ q^2 ∣ a)
  have b := small (K:=K) hp B (fun a ha => (ar a (mem_filter.mp ha).1).1.2)
    (fun x hx y hy => eq x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
    (fun a ha => by have r := mem_filter.mp ha;exact r.2)
  have c := large hp hK C (fun a ha => (ar a (mem_filter.mp ha).1).1)
    (fun x hx y hy => eq x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
    (fun a ha => by have r := mem_filter.mp ha;exact r.2)
  have cover : A ⊆ B ∪ C ∪ lost p t (256*K*p^2) := by
    intro a ha
    obtain ⟨u,v⟩ := ar a ha
    by_cases s : Squarefree a
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr u,s,v⟩)
    simp only [Nat.squarefree_iff_prime_squarefree,not_forall,not_not] at s
    obtain ⟨q,pr,dv⟩ := s
    rw [← sq] at dv
    have ne : q ≠ p := by
      rintro rfl
      exact ht ((Nat.dvd_add_iff_right dv).mpr v)
    apply mem_union_left
    rcases le_or_gt q (32*K) with l|l
    · exact mem_union_left _ (mem_filter.mpr ⟨ha,q,pr,ne,l,dv⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨ha,q,pr,l,dv⟩)
  have inj : Function.Injective f := fun _ _ e => Nat.eq_of_mul_eq_mul_right pos (Nat.add_right_cancel e)
  have z := (card_le_card cover).trans (card_union_le ..)
  have y := card_union_le B C
  unfold A at z
  rw [card_image_of_injective _ inj,card_range] at z
  omega

/-- At least a 1/24 fraction on the scale X/p², for every nonzero
class modulo p². No coprimality requirement on the residue. -/
theorem abundance {p X t : ℕ} (hp : p.Prime) (hx : 256*p^3 ≤ X) (ht : ¬ p^2 ∣ t) :
    X ≤ 24*p^2 * (lost p t X).card := by
  let K := X/(256*p^2)
  have hp' := hp.pos
  have d : 0 < 256*p^2 := by positivity
  have hK : p ≤ K := (Nat.le_div_iff_mul_le d).mpr (by convert hx using 1;ring)
  have sub : lost p t (256*K*p^2) ⊆ lost p t X := by
    intro a ha
    obtain ⟨g,u⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp g).1,(mem_Icc.mp g).2.trans ?_⟩,u⟩
    rw [mul_right_comm]
    exact Nat.mul_div_le ..
  have l := (full_blocks hp hK ht).trans (card_le_card sub)
  calc
    _ ≤ (K+1)*(256*p^2) := ((Nat.div_lt_iff_lt_mul d).mp (Nat.lt_succ_self K)).le
    _ = p^2*((K+1)*256) := by ring
    _ ≤ p^2*(24*(lost p t X).card) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

end PrimeSquareAP

/-! Losses of squarefree terms by translation. For primes of size Y
we remove all collisions so that the remaining witnesses are distinct. -/
namespace PrimeSquareAP
open Finset Filter

def failures (t X : ℕ) : Finset ℕ :=
  (Icc 1 X).filter fun n => Squarefree n ∧ ¬Squarefree (n+t)

def window (Y t : ℕ) : Finset ℕ :=
  (Ioc Y (4*Y)).filter fun p => p.Prime ∧ ¬p ∣ t

def solo (Y t X p : ℕ) : Finset ℕ :=
  (lost p t X).filter fun n => ∀ q ∈ window Y t, q^2 ∣ n+t → p = q

theorem overlap {X t Y p q : ℕ} (hy : 0 < Y) (py : Y < p) (qy : Y < q)
    (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) :
    ((lost p t X) ∩ (lost q t X)).card ≤ X/Y^4+1 := by
  let A := lost p t X ∩ lost q t X
  have cp := (((Nat.coprime_primes hp hq).mpr ne).pow_left 2).pow_right 2
  have hit (x : ℕ) (hx : x ∈ A) : x+t ≡ 0 [MOD p^2*q^2] := by
    obtain ⟨a,b⟩ := mem_inter.mp hx
    exact (Nat.modEq_and_modEq_iff_modEq_mul cp).mp
      ⟨Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp a).2.2,
        Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp b).2.2⟩
  have f := one_class A (X:=X)
    (fun x hx => (mem_Icc.mp (mem_filter.mp (mem_inter.mp hx).1).1).2)
    (fun x hx y hy => Nat.ModEq.add_right_cancel (Nat.ModEq.refl t)
      ((hit x hx).trans (hit y hy).symm))
  have e : Y^4 ≤ p^2*q^2 :=
    (show Y^4=Y^2*Y^2 by ring).le.trans
      (Nat.mul_le_mul (Nat.pow_le_pow_left py.le 2) (Nat.pow_le_pow_left qy.le 2))
  exact f.trans (Nat.add_le_add_right (Nat.div_le_div_left e (by positivity)) 1)

theorem rarity {Y X : ℕ} (hy : 6144 ≤ Y) (hx : 16384*Y^3 ≤ X) :
    768*Y^2*(4*Y*(X/Y^4+1)) ≤ X := by
  have e : 6144*Y^3 ≤ Y^4 := by
    rw [show Y^4 = Y*Y^3 by ring]
    exact Nat.mul_le_mul_right _ hy
  have a := (Nat.mul_le_mul_right (X/Y^4) e).trans (Nat.mul_div_le ..)
  have b : 6144*Y^3 ≤ X := by omega
  apply Nat.le_of_mul_le_mul_left (c:=2) _ (by decide)
  calc
    _ = 6144*Y^3*(X/Y^4)+6144*Y^3 := by ring
    _ ≤ _ := by omega

theorem solo_lower {p t Y X : ℕ} (hy : 6144 ≤ Y) (hx : 16384*Y^3 ≤ X)
    (h : p ∈ window Y t) :
    X ≤ 768*Y^2*(solo Y t X p).card := by
  obtain ⟨b,hp,no⟩ := mem_filter.mp h
  obtain ⟨py,bp⟩ := mem_Ioc.mp b
  have ax : 256*p^3 ≤ X := by
    calc
      _ ≤ 256*(4*Y)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bp 3)
      _ = 16384*Y^3 := by ring
      _ ≤ X := hx
  have ln := abundance hp ax (fun d => no ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans d))
  let S := (window Y t).erase p
  let U (q : ℕ) := lost p t X ∩ lost q t X
  have size : S.card ≤ 4*Y :=
    (card_le_card (erase_subset ..)).trans ((card_filter_le ..).trans (by rw [Nat.card_Ioc];omega))
  have cost : (S.biUnion U).card ≤ 4*Y*(X/Y^4+1) := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _q ∈ S, (X/Y^4+1) := by
        apply sum_le_sum
        intro q hq
        obtain ⟨ne,m⟩ := mem_erase.mp hq
        obtain ⟨u,pr,_⟩ := mem_filter.mp m
        exact overlap (by omega) py (mem_Ioc.mp u).1 hp pr (Ne.symm ne)
      _ ≤ _ := by rw [sum_const,smul_eq_mul];exact Nat.mul_le_mul_right _ size
  have cov : lost p t X ⊆ solo Y t X p ∪ S.biUnion U := by
    intro a ha
    by_cases n : ∀ q ∈ window Y t, q^2 ∣ a+t → p = q
    · exact mem_union_left _ (mem_filter.mpr ⟨ha,n⟩)
    push Not at n
    obtain ⟨q,hq,d,ne⟩ := n
    obtain ⟨u,v,_⟩ := mem_filter.mp ha
    exact mem_union_right _ (mem_biUnion.mpr ⟨q,mem_erase.mpr ⟨Ne.symm ne,hq⟩,
      mem_inter.mpr ⟨ha,mem_filter.mpr ⟨u,v,d⟩⟩⟩)
  have ct := (card_le_card cov).trans ((card_union_le ..).trans (Nat.add_le_add_left cost _))
  have g : 24*p^2 ≤ 384*Y^2 := (Nat.mul_le_mul_left 24 (Nat.pow_le_pow_left bp 2)).trans
    (by apply le_of_eq;ring)
  have r := ln.trans (Nat.mul_le_mul g ct)
  have w : 2*X ≤ 768*Y^2*(solo Y t X p).card + 768*Y^2*(4*Y*(X/Y^4+1)) := by
    apply (Nat.mul_le_mul_left 2 r).trans
    apply le_of_eq
    ring
  have := rarity hy hx
  omega

theorem loss_count {t Y X : ℕ} (hy : 6144 ≤ Y) (hx : 16384*Y^3 ≤ X) :
    (window Y t).card * X ≤ 768*Y^2 * (failures t X).card := by
  have sub : (window Y t).biUnion (solo Y t X) ⊆ failures t X := by
    intro n hn
    obtain ⟨p,hp,h⟩ := mem_biUnion.mp hn
    obtain ⟨hn',s,d⟩ := mem_filter.mp (mem_filter.mp h).1
    refine mem_filter.mpr ⟨hn',s,fun e => ?_⟩
    exact Nat.squarefree_iff_prime_squarefree.mp e p (mem_filter.mp hp).2.1 (by rwa [← sq])
  have dis : (↑(window Y t) : Set ℕ).PairwiseDisjoint (solo Y t X) := by
    intro p _ q hq ne
    refine disjoint_left.mpr (fun x hx h => ne ?_)
    exact (mem_filter.mp hx).2 q hq (mem_filter.mp (mem_filter.mp h).1).2.2
  calc
    _ = ∑ _ ∈ window Y t, X := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ p ∈ window Y t, 768*Y^2*(solo Y t X p).card :=
      sum_le_sum fun _ hp => solo_lower hy hx hp
    _ = 768*Y^2*((window Y t).biUnion (solo Y t X)).card := by rw [← mul_sum,← card_biUnion dis]
    _ ≤ _ := Nat.mul_le_mul_left _ (card_le_card sub)

end PrimeSquareAP

/-! Quantitative stability for the initial squarefree word. -/
namespace PrimeSquareAP
open Finset Filter

theorem log_four : Real.log 4 ≤ 2 := by
  rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem excluding {Y t : ℕ} (ht : 0 < t) (ly : Real.log t ≤ Y) :
    Chebyshev.theta (↑(4*Y:ℕ)) ≤
      3*Y + (window Y t).card * Real.log (↑(4*Y:ℕ)) := by
  let A := (4*Y).primesLE
  let B := A.filter (· ∣ t)
  let S := window Y t
  have cover : A ⊆ (Y.primesLE ∪ B) ∪ S := by
    intro p hp
    obtain ⟨b,h⟩ := Nat.mem_primesLE.mp hp
    rcases le_or_gt p Y with hi|hi
    · exact mem_union_left _ (mem_union_left _ (Nat.mem_primesLE.mpr ⟨hi,h⟩))
    by_cases dv : p ∣ t
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp,dv⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hi,b⟩,h,dv⟩)
  have inc : ∀ p ∈ B, Nat.Prime p :=
    fun p hp => (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have dvd := prod_primes_dvd t (s:=B) (fun p hp => (inc p hp).prime)
    (fun _ h => (mem_filter.mp h).2)
  have b : ∑ p ∈ B, Real.log p ≤ Y := by
    rw [← Real.log_prod (fun p h => by exact_mod_cast (inc p h).ne_zero),
      ← Nat.cast_prod]
    have u := prod_pos (s:=B) (f:=id) (fun p h => (inc p h).pos)
    apply (Real.log_le_log _ (Nat.cast_le.mpr (Nat.le_of_dvd ht dvd))).trans ly
    exact_mod_cast u
  have pos (p : ℕ) : 0 ≤ Real.log p := by
    rcases Nat.eq_zero_or_pos p with e|e
    · simp [e]
    exact Real.log_nonneg (by exact_mod_cast e)
  have uni (U V : Finset ℕ) : ∑ p ∈ U ∪ V, Real.log p ≤
      (∑ p ∈ U, Real.log p) + ∑ p ∈ V, Real.log p :=
    (le_add_of_nonneg_right (sum_nonneg (s:=U ∩ V) (fun i _ => pos i))).trans_eq sum_union_inter
  have y : ∑ p ∈ Y.primesLE, Real.log p ≤ 2*Y := by
    rw [← Chebyshev.theta_eq_sum_primesLE_log]
    exact (Chebyshev.theta_le_log4_mul_x (by positivity)).trans
      (mul_le_mul_of_nonneg_right log_four (by positivity))
  have w : ∑ p ∈ S, Real.log p ≤ S.card * Real.log (↑(4*Y:ℕ)) := by
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun p hp => Real.log_le_log ?_ ?_
    · exact_mod_cast (mem_filter.mp hp).2.1.pos
    exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).2
  rw [Chebyshev.theta_eq_sum_primesLE_log]
  apply (sum_le_sum_of_subset_of_nonneg cover (f:=fun p : ℕ => Real.log p) (fun i _ _ => pos i)).trans
  apply (uni _ _).trans
  exact add_le_add ((uni _ _).trans ((add_le_add y b).trans (by linarith))) w

theorem prime_window :
    ∀ᶠ Y : ℕ in atTop, ∀ t : ℕ, 0 < t → Real.log t ≤ Y →
      (Y:ℝ) ≤ 4 * (window Y t).card * Real.log Y := by
  have tend : Tendsto (fun Y : ℕ => ((4*Y:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono
      (f:=id) (fun n => Nat.le_mul_of_pos_left n (by decide : 0 < 4)) tendsto_id)
  have est := Chebyshev.tendsto_theta_div_atTop.eventually_const_lt
    (by norm_num : (7:ℝ)/8 < 1)
  filter_upwards [tend.eventually est,eventually_ge_atTop (4:ℕ)] with Y h hy
  intro t ht g
  have y : (4:ℝ) ≤ Y := by exact_mod_cast hy
  have yp : 0 < (Y:ℝ) := by linarith
  have b : (7:ℝ)/8 < Chebyshev.theta (↑(4*Y:ℕ)) / ↑(4*Y:ℕ) := h
  have e := excluding ht g
  push_cast at b e
  rw [lt_div_iff₀ (by positivity)] at b
  rw [Real.log_mul (by norm_num) yp.ne'] at e
  have r := Real.log_le_log (by norm_num) y
  linarith only [b,e,mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (α:=ℝ) (window Y t).card)]

/-- Any shift of logarithmic size at most Y must lose at least
X / (3072 Y log Y) squarefree terms once X ≥ 16384 Y³. -/
theorem robust_lower :
    ∀ᶠ Y : ℕ in atTop, ∀ X t : ℕ, 16384*Y^3 ≤ X → 0 < t → Real.log t ≤ Y →
      (X:ℝ) ≤ 3072 * Y * Real.log Y * (failures t X).card := by
  filter_upwards [prime_window,eventually_ge_atTop 6144] with Y win hy
  intro X t hx ht h
  have y : (1:ℝ) ≤ Y := by exact_mod_cast (show 1 ≤ Y by omega)
  have pos : 0 < (Y:ℝ) := zero_lt_one.trans_le y
  have g : ((window Y t).card:ℝ)*X ≤ 768*(Y:ℝ)^2 * (failures t X).card := by
    exact_mod_cast loss_count hy hx
  apply le_of_mul_le_mul_left _ pos
  calc
    _ ≤ (4 * (window Y t).card * Real.log Y) * X :=
      mul_le_mul_of_nonneg_right (win t ht h) (Nat.cast_nonneg _)
    _ = (4 * Real.log Y) * ((window Y t).card * (X:ℝ)) := by ring
    _ ≤ (4 * Real.log Y) * (768*(Y:ℝ)^2 * (failures t X).card) :=
      mul_le_mul_of_nonneg_left g (mul_nonneg (by norm_num) (Real.log_nonneg y))
    _ = _ := by ring

end PrimeSquareAP

/-! A finite bound for the reciprocal-square tail over primes. -/
namespace PrimeSquareTail
open Finset

theorem log_four : Real.log 4 ≤ 2 := by
  rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem log_sum {B : ℕ} (s : Finset ℕ) (h : ∀ p ∈ s, p.Prime ∧ p ≤ B) :
    ∑ p ∈ s, Real.log p ≤ 2*B := by
  have sub : s ⊆ B.primesLE := fun p hp => Nat.mem_primesLE.mpr (h p hp).symm
  have e := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg B)
  rw [Chebyshev.theta_eq_sum_primesLE_log] at e
  apply (sum_le_sum_of_subset_of_nonneg sub ?_).trans
  · exact e.trans (mul_le_mul_of_nonneg_right log_four (Nat.cast_nonneg _))
  · intro p hp _
    exact Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos)

theorem finite_tail (u : ℕ) {B : ℕ} (hb : 0 < B) (s : Finset ℕ)
    (h : ∀ p ∈ s, p.Prime ∧ B < p ∧ p ≤ B+u) :
    ∑ p ∈ s, Real.log p / (p:ℝ)^2 ≤ 8/(B:ℝ) := by
  induction u generalizing B s with
  | zero =>
    have e : s = ∅ := eq_empty_iff_forall_notMem.mpr (fun p hp => by
      have g := h p hp
      omega)
    rw [e,sum_empty]
    positivity
  | succ u ih =>
    let a := s.filter (· ≤ 2*B)
    let b := s.filter (fun p => ¬ p ≤ 2*B)
    have top := ih (by omega : 0 < 2*B) b (fun p hp => by
      obtain ⟨x,y⟩ := mem_filter.mp hp
      have g := h p x
      exact ⟨g.1,by omega,by omega⟩)
    have low : ∑ p ∈ a, Real.log p / (p:ℝ)^2 ≤ 4/(B:ℝ) := by
      calc
        _ ≤ ∑ p ∈ a, Real.log p / (B:ℝ)^2 := by
          refine sum_le_sum fun p hp => ?_
          have g := (h p (mem_filter.mp hp).1).2.1
          exact div_le_div_of_nonneg_left (Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega)))
            (by positivity) (by exact_mod_cast Nat.pow_le_pow_left g.le 2)
        _ ≤ 2*↑(2*B:ℕ) / (B:ℝ)^2 := by
          rw [← sum_div]
          exact div_le_div_of_nonneg_right (log_sum a (fun p hp =>
            ⟨(h p (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩)) (by positivity)
        _ = _ := by push_cast;field_simp;ring
    rw [← sum_filter_add_sum_filter_not s (fun p => p ≤ 2*B)]
    exact (add_le_add low top).trans_eq (by push_cast;field_simp;ring)

theorem prime_tail {B : ℕ} (hb : 0 < B) (s : Finset ℕ)
    (h : ∀ p ∈ s, p.Prime ∧ B < p) :
    B * Real.log B * ∑ p ∈ s, 1 / (p:ℝ)^2 ≤ 8 := by
  have e := finite_tail (s.sup id) hb s (fun p hp =>
    ⟨(h p hp).1,(h p hp).2,(le_sup (f:=id) hp).trans (Nat.le_add_left ..)⟩)
  rw [mul_assoc,← le_div_iff₀' (by positivity : (0:ℝ) < B),mul_sum]
  apply le_trans _ e
  refine sum_le_sum fun p hp => ?_
  rw [mul_one_div]
  exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity)
    (Nat.cast_le.mpr (h p hp).2.le)) (by positivity)

end PrimeSquareTail

namespace PrimeSquareTail

open Finset

theorem one_class (s : Finset ℕ) {X D : ℕ} (hx : ∀ n ∈ s, n ≤ X)
    (hc : ∀ x ∈ s, ∀ y ∈ s, x ≡ y [MOD D]) :
    s.card ≤ X/D+1 := by
  rw [← card_range (X/D+1)]
  apply card_le_card_of_injOn (fun x => x/D)
  · exact fun x h => mem_range.mpr (Nat.lt_succ_of_le <| Nat.div_le_div_right (hx x h))
  intro x h y g hxy
  change x/D = y/D at hxy
  have e : x % D = y % D := hc x h y g
  exact (Nat.mod_add_div x D).symm.trans (by rw [e,hxy,Nat.mod_add_div])

def bad (B n : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ B < p ∧ p^2 ∣ n

open scoped Classical in
noncomputable def count (B a M X : ℕ) :=
  ((Icc 1 X).filter fun k => bad B (a+M*k)).card

theorem fiber {p M : ℕ} (a X : ℕ) (hp : p.Prime) (hm : p.Coprime M) :
    (((Icc 1 X).filter fun k => p^2 ∣ a+M*k).card:ℝ) ≤
      X * (1 / (p:ℝ)^2) + if a = 0 then 0 else 1 := by
  let U := (Icc 1 X).filter fun k => p^2 ∣ a+M*k
  have ct : (U.card:ℝ) ≤ ((X / p^2:ℕ):ℝ) + if a = 0 then 0 else 1 := by
    by_cases z : a = 0
    · rw [ite_eq_left z,add_zero]
      have e (k : ℕ) (hk : k ∈ U) : p^2 ∣ k := by
        have u := (mem_filter.mp hk).2
        rw [z,zero_add] at u
        exact (hm.pow_left 2).dvd_of_dvd_mul_left u
      have b : U ⊆ (Icc 1 (X/p^2)).image (p^2 * ·) := by
        intro k hk
        obtain ⟨j,rfl⟩ := e k hk
        obtain ⟨l,u⟩ := mem_Icc.mp (mem_filter.mp hk).1
        exact mem_image.mpr ⟨j,mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left l,
          (Nat.le_div_iff_mul_le (pow_pos hp.pos 2)).mpr (by rwa [mul_comm])⟩,rfl⟩
      have f := (card_le_card b).trans card_image_le
      rw [Nat.card_Icc] at f
      simpa using f
    rw [ite_eq_right z]
    have h := one_class U (X:=X) (fun k hk => (mem_Icc.mp (mem_filter.mp hk).1).2)
      (fun x hx y hy => Nat.ModEq.cancel_left_of_coprime (hm.pow_left 2)
        (Nat.ModEq.add_left_cancel (Nat.ModEq.refl a)
          ((Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hx).2).trans
            (Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hy).2).symm)))
    exact_mod_cast h
  have d := Nat.cast_div_le (α:=ℝ) (m:=X) (n:=p^2)
  rw [Nat.cast_pow] at d
  rw [mul_one_div]
  exact ct.trans (add_le_add_left d _)

theorem linear_bound {B a M X : ℕ} (hb : 1 < B) (hm : 0 < M)
    (h : ∀ p : ℕ, p.Prime → B < p → p.Coprime M)
    (small : a = 0 ∨ B^4*(a+M*X) ≤ X^2) :
    B*Real.log B * count B a M X ≤ 9*X := by
  classical
  let R := (a+M*X).sqrt
  let S := (Ioc B R).filter Nat.Prime
  let U (p : ℕ) := (Icc 1 X).filter fun k => p^2 ∣ a+M*k
  have g (p : ℕ) (hp : p ∈ S) : p.Prime ∧ B < p :=
    ⟨(mem_filter.mp hp).2,(mem_Ioc.mp (mem_filter.mp hp).1).1⟩
  have cover : ((Icc 1 X).filter fun k => bad B (a+M*k)) ⊆ S.biUnion U := by
    intro k hk
    obtain ⟨e,p,pr,b,dv⟩ := mem_filter.mp hk
    obtain ⟨l,r⟩ := mem_Icc.mp e
    have pd := Nat.le_of_dvd (Nat.add_pos_right a (Nat.mul_pos hm l)) dv
    have z : p ≤ R := Nat.le_sqrt.mpr (by
      rw [← sq];exact pd.trans (Nat.add_le_add_left (Nat.mul_le_mul_left M r) a))
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨b,z⟩,pr⟩,
      mem_filter.mpr ⟨e,dv⟩⟩
  let err : ℝ := if a = 0 then 0 else 1
  have total : (count B a M X:ℝ) ≤ X * (∑ p ∈ S, 1 / (p:ℝ)^2) + S.card * err := by
    calc
      _ ≤ ∑ p ∈ S, ((U p).card:ℝ) := by
        unfold count
        exact_mod_cast (card_le_card cover).trans card_biUnion_le
      _ ≤ ∑ p ∈ S, (X*(1/(p:ℝ)^2) + err) :=
        sum_le_sum fun p hp => fiber a X (g p hp).1 (h p (g p hp).1 (g p hp).2)
      _ = _ := by rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  have bt : (1:ℝ) < B := by exact_mod_cast hb
  have lp := Real.log_pos bt
  have tiny : (B*Real.log B) * (S.card * err) ≤ X := by
    rcases small with e|b
    · simp [err,e]
    have z : B^2*R ≤ X := by
      have t : (B^2*R)^2 ≤ X^2 := by
        rw [mul_pow,← pow_mul]
        exact (Nat.mul_le_mul_left (B^4) (show R^2 ≤ a+M*X by rw [sq]; exact Nat.le_sqrt.mp le_rfl)).trans b
      nlinarith
    have c : S.card ≤ R := (card_filter_le ..).trans (by rw [Nat.card_Ioc];omega)
    calc
      _ ≤ (B*Real.log B) * (S.card * (1:ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by unfold err;split <;> norm_num)
          (by positivity)) (by positivity)
      _ ≤ ((B:ℝ)*B) * (R:ℝ) := by
        rw [mul_one]
        exact mul_le_mul (mul_le_mul_of_nonneg_left
          ((Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)) (by positivity))
          (by exact_mod_cast c) (by positivity) (by positivity)
      _ ≤ X := by rw [← sq];exact_mod_cast z
  apply (mul_le_mul_of_nonneg_left total (by positivity : 0 ≤ B*Real.log B)).trans
  rw [mul_add]
  have d := mul_le_mul_of_nonneg_left (prime_tail (by omega : 0 < B) S g)
    (Nat.cast_nonneg (α:=ℝ) X)
  linarith only [d,tiny]

end PrimeSquareTail

namespace PrimeSquareTail

open Finset

theorem switch (X H M B : ℕ) :
    ∑ k ∈ Icc 1 H, (count B (M*k) 1 X : ℝ) =
      ∑ a ∈ Icc 1 X, (count B a M H : ℝ) := by
  classical
  simp only [count,← sum_boole]
  rw [sum_comm]
  refine sum_congr rfl (fun a _ => sum_congr rfl (fun k _ => ?_))
  rw [one_mul,add_comm]

theorem translate {B M : ℕ} (hb : 1 < B) (hm : 0 < M)
    (free : ∀ p : ℕ, p.Prime → B < p → p.Coprime M) (X : ℕ) :
    ∃ k ∈ Icc 1 (B^4*(M+1)), B*Real.log B * count B (M*k) 1 X ≤ 9*X := by
  let H := B^4*(M+1)
  have b : 0 < B := by omega
  have h : 1 ≤ H := by unfold H; exact Nat.mul_pos (pow_pos b 4) (Nat.succ_pos _)
  rcases le_total H X with lt|lt
  · refine ⟨1,mem_Icc.mpr ⟨le_rfl,h⟩,linear_bound hb one_pos (fun _ _ _ => Nat.coprime_one_right _) (Or.inr ?_)⟩
    rw [one_mul,mul_one]
    calc
      _ ≤ B^4*((M+1)*X) := Nat.mul_le_mul_left _ (by
        rw [add_mul,one_mul];exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (h.trans lt)) X)
      _ = H*X := by rw [← mul_assoc]
      _ ≤ _ := by rw [sq];exact Nat.mul_le_mul_right _ lt
  have e (a : ℕ) (ha : a ∈ Icc 1 X) : B*Real.log B * count B a M H ≤ 9*H := by
    refine linear_bound hb hm free (Or.inr ?_)
    calc
      _ ≤ B^4*(H+M*H) := Nat.mul_le_mul_left _ (Nat.add_le_add_right ((mem_Icc.mp ha).2.trans lt) _)
      _ = H^2 := by rw [show H+M*H=(M+1)*H by ring,← mul_assoc];exact (sq _).symm
  have total : (∑ k ∈ Icc 1 H, B*Real.log B * count B (M*k) 1 X) ≤
      ∑ _k ∈ Icc 1 H, (9:ℝ)*X := by
    rw [← mul_sum,switch,mul_sum]
    apply (sum_le_sum e).trans
    rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,Nat.card_Icc,Nat.card_Icc]
    simp only [Nat.add_sub_cancel]
    exact le_of_eq (by ring)
  exact exists_le_of_sum_le ⟨1,mem_Icc.mpr ⟨le_rfl,h⟩⟩ total

def changes (t X : ℕ) : Finset ℕ :=
  (Icc 1 X).filter fun n => ¬(Squarefree n ↔ Squarefree (n+t))

theorem control {B t X : ℕ} (ht : ∀ p : ℕ, p.Prime → p ≤ B → p^2 ∣ t) :
    (changes t X).card ≤ count B 0 1 X + count B t 1 X := by
  classical
  unfold count
  apply le_trans _ (card_union_le ..)
  apply card_le_card
  intro n hn
  obtain ⟨b,h⟩ := mem_filter.mp hn
  by_cases sqn : Squarefree n
  · have d : ¬Squarefree (n+t) := fun g => h (iff_of_true sqn g)
    simp only [Nat.squarefree_iff_prime_squarefree,not_forall,not_not,← sq] at d
    obtain ⟨p,hp,r⟩ := d
    have v : B < p := by
      by_contra! g
      exact Nat.squarefree_iff_prime_squarefree.mp sqn p hp
        (by rw [← sq]; exact (Nat.dvd_add_iff_left (ht p hp g)).mpr r)
    exact mem_union_right _ (mem_filter.mpr ⟨b,p,hp,v,by rw [one_mul,add_comm];exact r⟩)
  · have d : Squarefree (n+t) := by by_contra e;exact h (iff_of_false sqn e)
    simp only [Nat.squarefree_iff_prime_squarefree,not_forall,not_not,← sq] at sqn
    obtain ⟨p,hp,r⟩ := sqn
    have v : B < p := by
      by_contra! g
      exact Nat.squarefree_iff_prime_squarefree.mp d p hp
        (by rw [← sq];exact dvd_add r (ht p hp g))
    exact mem_union_left _ (mem_filter.mpr ⟨b,p,hp,v,by rw [one_mul,zero_add];exact r⟩)

theorem budget {B k : ℕ} (b : 1 < B) (h : k ∈ Icc 1 (B^4*((primorial B)^2+1))) :
    Real.log (↑((primorial B)^2*k:ℕ)) ≤ 16*B := by
  let M := (primorial B)^2
  have z := primorial_pos B
  have mp : 0 < M := pow_pos z 2
  have l : Real.log M ≤ 4*B := by
    unfold M
    rw [Nat.cast_pow,Real.log_pow]
    have e := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg B)
    rw [Chebyshev.theta_eq_log_primorial,Nat.floor_natCast] at e
    push_cast
    linarith [mul_le_mul_of_nonneg_right log_four (Nat.cast_nonneg (α:=ℝ) B)]
  obtain ⟨g,r⟩ := mem_Icc.mp h
  have p : 0 < B := by omega
  have w : k ≤ B^4*(2*M) := r.trans (Nat.mul_le_mul_left _ (show M+1 ≤ 2*M by omega))
  change Real.log (↑(M*k:ℕ)) ≤ _
  have f := Real.log_le_log (by positivity : (0:ℝ) < ↑k) (Nat.cast_le.mpr w)
  push_cast at f ⊢
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num)
    (by positivity),Real.log_pow] at f
  rw [Real.log_mul (by positivity) (by positivity)]
  push_cast at f
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
    Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < B),
    Nat.cast_nonneg (α:=ℝ) B]

theorem upper_at {B : ℕ} (hb : 1 < B) (X : ℕ) :
    ∃ t : ℕ, 0 < t ∧ Real.log t ≤ 16*B ∧
      B*Real.log B * (changes t X).card ≤ 18*X := by
  let M := primorial B ^ 2
  have mp : 0 < M := pow_pos (primorial_pos _) _
  have free (p : ℕ) (pr : p.Prime) (e : B < p) : p.Coprime M :=
    (pr.coprime_iff_not_dvd.mpr (fun d => e.not_ge (pr.dvd_primorial_iff.mp d))).pow_right 2
  obtain ⟨k,hk,b⟩ := translate hb mp free X
  refine ⟨M*k,Nat.mul_pos mp (mem_Icc.mp hk).1,budget hb hk,?_⟩
  have hi : (changes (M*k) X).card ≤ count B 0 1 X + count B (M*k) 1 X :=
    control fun p pr le => (pow_dvd_pow_of_dvd (pr.dvd_primorial_iff.mpr le) 2).trans
      (dvd_mul_right ..)
  have low := linear_bound (a:=0) (X:=X) hb one_pos
    (fun _ _ _ => Nat.coprime_one_right _) (Or.inl rfl)
  apply (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi)
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))).trans
  rw [Nat.cast_add,mul_add]
  linarith only [b,low]

theorem robust_upper {Y : ℕ} (hy : 512 ≤ Y) (X : ℕ) :
    ∃ t : ℕ, 0 < t ∧ Real.log t ≤ Y ∧
      Y*Real.log Y * (changes t X).card ≤ 1152*X := by
  let B := Y/16
  have b : 32 ≤ B := by unfold B;omega
  have l : 16*B ≤ Y := by unfold B;omega
  have u : Y ≤ 32*B := by unfold B;omega
  obtain ⟨t,ht,p,h⟩ := upper_at (by omega : 1 < B) X
  refine ⟨t,ht,p.trans (by exact_mod_cast l),?_⟩
  have log : Real.log Y ≤ 2*Real.log B := by
    have r : (Y:ℝ) ≤ (B:ℝ)^2 := by
      exact_mod_cast (u.trans (by rw [sq];exact Nat.mul_le_mul_right B b))
    have e := Real.log_le_log (by exact_mod_cast (show 0 < Y by omega)) r
    rwa [Real.log_pow,Nat.cast_ofNat] at e
  have w := mul_le_mul (by exact_mod_cast u : (Y:ℝ) ≤ 32*B) log
    (Real.log_natCast_nonneg _) (by positivity)
  linarith only [h,mul_le_mul_of_nonneg_right w (Nat.cast_nonneg (α:=ℝ) (changes t X).card)]

end PrimeSquareTail

namespace SquarefreeReturns

open Filter

/-- Sharp order of the least number of discrepancies under a
logarithmic shift budget, including a one-sided lower bound. -/
theorem quantitative : (by
  classical
  exact
    ∃ Y₀ : ℕ, ∀ Y ≥ Y₀,
      (∀ X t : ℕ, 16384*Y^3 ≤ X → 0 < t → Real.log t ≤ Y →
        (X:ℝ) ≤ 3072 * Y * Real.log Y *
          (((Finset.Icc 1 X).filter (fun a => Squarefree a ∧ ¬Squarefree (a+t))).card:ℝ)) ∧
      (∀ X : ℕ, ∃ t : ℕ, 0 < t ∧ Real.log t ≤ Y ∧
        Y * Real.log Y *
          (((Finset.Icc 1 X).filter (fun a => ¬(Squarefree a ↔ Squarefree (a+t)))).card:ℝ)
            ≤ 1152 * X)) := by
  obtain ⟨Z,hZ⟩ := eventually_atTop.1 PrimeSquareAP.robust_lower
  exact ⟨max 512 Z,fun Y hY =>
    ⟨hZ Y ((le_max_right ..).trans hY),
      PrimeSquareTail.robust_upper ((le_max_left ..).trans hY)⟩⟩

end SquarefreeReturns

theorem Conjectures.PaperProblems.SquarefreeReturns : (by
  classical
  exact
    ∃ Y₀ : ℕ, ∀ Y ≥ Y₀,
      (∀ X t : ℕ, 16384*Y^3 ≤ X → 0 < t → Real.log t ≤ Y →
        (X:ℝ) ≤ 3072 * Y * Real.log Y *
          (((Finset.Icc 1 X).filter (fun a => Squarefree a ∧ ¬Squarefree (a+t))).card:ℝ)) ∧
      (∀ X : ℕ, ∃ t : ℕ, 0 < t ∧ Real.log t ≤ Y ∧
        Y * Real.log Y *
          (((Finset.Icc 1 X).filter (fun a => ¬(Squarefree a ↔ Squarefree (a+t)))).card:ℝ)
            ≤ 1152 * X)) :=
  SquarefreeReturns.quantitative
