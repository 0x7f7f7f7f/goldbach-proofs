import Conjectures.TriangleLogSaving.Eu06.Common
import Conjectures.TriangleLogSaving.Eu06.ProductsBands

open Finset Real EK04
open scoped Classical
noncomputable section
namespace EU6.SupplyAux

variable {Y Q P m n b j k C : ℕ} {x : ZMod P}

def Shape (Y m : ℕ) : Prop :=
  Y^2000 < m*Y^6 ∧ m*Y^5 ≤ Y^2000 ∧ ∀ p : ℕ, p.Prime → p ∣ m → Y^20 < p

theorem shape_of_mem (hy : 2 ≤ Y) (hc : 0 < C) (hs : 2*C ≤ Y) (l : Levels j k)
    (hm : m ∈ allDivs Y C j) : Shape Y m := by
  obtain ⟨u,hu,p,hp,rfl⟩ := mem_appendPrimes.mp hm
  have hy0 : 0 < Y := by omega
  have hpp := end_bounds hy hc hs l hu hp
  obtain ⟨_,hl,hh⟩ := (end_mem (start_bounds hy hc hs l hu).2.2.1).mp hp
  refine ⟨?_,?_,?_⟩
  · exact lt_of_eq_of_lt ((pow_add Y 1994 6).trans rfl)
      (Nat.mul_lt_mul_of_pos_right hl (Nat.pow_pos hy0))
  · exact (Nat.mul_le_mul_right _ hh).trans_eq (pow_add Y 1995 5).symm
  intro a ha hd
  rcases ha.dvd_mul.mp hd with hd|hd
  · obtain ⟨t,ht,r,hr,rfl⟩ := mem_addBand.mp hu
    rcases ha.dvd_mul.mp hd with hd|hd
    · rw [(Nat.prime_dvd_prime_iff_eq ha (tip_mem.mp ht).1).mp hd]
      exact (Nat.pow_le_pow_right hy0 (by decide : 20 ≤ 125)).trans_lt (tip_bounds hy hc hs ht).1
    · rw [(Nat.prime_dvd_prime_iff_eq ha (mem_band.mp hr).1).mp hd]
      have := l.jlo
      exact (Nat.pow_le_pow_right hy0 (by omega : 20 ≤ j)).trans_lt (mem_band.mp hr).2.1
  · rw [(Nat.prime_dvd_prime_iff_eq ha hpp.1).mp hd]
    have := l.klo
    exact (Nat.pow_le_pow_right hy0 (by omega : 20 ≤ k)).trans_lt hpp.2.1

theorem Shape.pos (hm : Shape Y m) : 0 < m := by
  by_contra! h
  have := hm.1
  rw [show m = 0 by omega, zero_mul] at this
  omega

theorem Shape.small_coprime (hm : Shape Y m) (hb : 0 < b) (hs : b ≤ Y^20) :
    Nat.Coprime m b :=
  Nat.coprime_of_dvd fun p hp hd hb' => (hm.2.2 p hp hd).not_ge ((Nat.le_of_dvd hb hb').trans hs)

theorem Shape.residue (hm : Shape Y m) (hy : 2 ≤ Y) (hg : gate Y Q P x)
    (he : x.val = m*b) : 0 < b ∧ b < Y^7 := by
  have hx := hg.1
  rw [he] at hx
  have hpos : 0 < Y^2000 := Nat.pow_pos (by omega)
  have hpos' := hpos.trans_le hx
  refine ⟨Nat.pos_of_mul_pos_left hpos', Nat.lt_of_mul_lt_mul_left (a := m) ?_⟩
  calc
    m*b = x.val := he.symm
    _ ≤ 2*Y^2000 := hg.2.1
    _ < 2*(m*Y^6) := Nat.mul_lt_mul_of_pos_left hm.1 Nat.zero_lt_two
    _ ≤ Y*(m*Y^6) := Nat.mul_le_mul_right _ hy
    _ = m*Y^7 := by rw [pow_succ' Y 6]; ac_rfl

theorem unique_divisor (hy : 2 ≤ Y) (hm : Shape Y m) (hn : Shape Y n)
    (hg : gate Y Q P x) (hmx : m ∣ x.val) (hnx : n ∣ x.val) : m = n := by
  have step (a b : ℕ) (ha : Shape Y a) (hb : Shape Y b) (hax : a ∣ x.val) (hbx : b ∣ x.val) :
      a ∣ b := by
    obtain ⟨u,hu⟩ := hbx
    obtain ⟨hup, hus⟩ := hb.residue hy hg hu
    have hcop := ha.small_coprime hup (hus.le.trans (Nat.pow_le_pow_right (by omega) (by decide)))
    exact hcop.dvd_of_dvd_mul_right (hu ▸ hax)
  exact Nat.dvd_antisymm (step m n hm hn hmx hnx) (step n m hn hm hnx hmx)

private theorem mem_single [NeZero P] :
    x ∈ supp Y Q P {m} ↔ gate Y Q P x ∧ m ∣ x.val := by
  have hx : x ∈ (range P).image (fun n : ℕ => (n:ZMod P)) :=
    mem_image.mpr ⟨x.val, mem_range.mpr x.val_lt, ZMod.natCast_zmod_val _⟩
  simp only [supp, mem_filter, hx, true_and, mem_singleton, exists_eq_left]

private theorem support_union (Y Q P : ℕ) (S : Finset ℕ) :
    supp Y Q P S = S.biUnion (fun m => supp Y Q P {m}) := by
  ext x
  simp only [supp, mem_filter, mem_biUnion, mem_singleton, exists_eq_left]
  aesop

private theorem single_upper [NeZero P] (hy : 2 ≤ Y) (hm : Shape Y m) :
    (supp Y Q P {m}).card ≤ Y^7 := by
  rw [← card_range (Y^7)]
  have he (x : ZMod P) (hx : x ∈ supp Y Q P {m}) : x.val = m*(x.val/m) :=
    (Nat.mul_div_cancel' (mem_single.mp hx).2).symm
  refine card_le_card_of_injOn (fun x : ZMod P => x.val / m) ?_ ?_
  · intro x hx
    exact mem_range.mpr (hm.residue hy (mem_single.mp hx).1 (he x hx)).2
  · intro x hx y hy h
    exact ZMod.val_injective P ((he x hx).trans ((congrArg (m * ·) h).trans (he y hy).symm))

/- Count multiples in the required residue class, using the interval
   construction in Conjectures.TriangleLogSaving.Ek04.TransferIntervalBasic
   with an arbitrary modulus Q. -/
private def tick (X Q m a i : ℕ) := Q * (X / (Q*m) + 1) + a + Q*i

private theorem tick_bounds {X i a : ℕ} (hq : 0 < Q) (hm : 0 < m) (ha : a < Q)
    (hi : i < X/(2*(Q*m))) : X ≤ m*tick X Q m a i ∧ m*tick X Q m a i ≤ 2*X := by
  have hd : 0 < Q*m := Nat.mul_pos hq hm
  constructor
  · calc
      X ≤ Q*m * (X / (Q*m) + 1) := (Nat.lt_mul_div_succ X hd).le
      _ = m * (Q * (X / (Q*m) + 1)) := by ring
      _ ≤ m * tick X Q m a i := Nat.mul_le_mul_left _ (by unfold tick; omega)
  · calc
      m*tick X Q m a i ≤ m*(Q*(X/(Q*m)) + 2*Q*(i+1)) := by
        apply Nat.mul_le_mul_left
        unfold tick
        rw [mul_add Q, mul_one, mul_add (2*Q), mul_one, mul_assoc 2]
        omega
      _ = Q*m*(X/(Q*m)) + (i+1)*(2*(Q*m)) := by ring
      _ ≤ X + X := Nat.add_le_add (Nat.mul_div_le _ _)
        ((Nat.le_div_iff_mul_le (by positivity : 0 < 2*(Q*m))).mp hi)
      _ = 2*X := (two_mul _).symm

private theorem tick_mod (hq : 2 ≤ Q) (hm : Nat.Coprime m Q) (X i : ℕ) :
    m * tick X Q m ((m:ZMod Q)⁻¹).val i % Q = 1 := by
  rw [← Nat.mod_eq_of_lt (show 1 < Q by omega), ← ZMod.natCast_eq_natCast_iff']
  simp only [tick, Nat.cast_mul, Nat.cast_add, ZMod.natCast_self, zero_mul,
    zero_add, add_zero, Nat.cast_one, ZMod.mul_val_inv hm]

private theorem single_lower [NeZero P] (hq : 2 ≤ Q) (hs : 4*Q ≤ Y)
    (hp : 100*Y^2000 < P) (hm : Shape Y m) :
    Y^2000 / (2*(Q*m)) ≤ (supp Y Q P {m}).card := by
  have hq0 : 0 < Q := by omega
  let _ : NeZero Q := ⟨hq0.ne'⟩
  have hcop := hm.small_coprime hq0
    ((show Q ≤ Y by omega).trans (Nat.le_self_pow (by decide : 20 ≠ 0) _))
  let a := ((m:ZMod Q)⁻¹).val
  let f (i : ℕ) := m * tick (Y^2000) Q m a i
  have hu (i : ℕ) (hi : i < Y^2000/(2*(Q*m))) : Y^2000 ≤ f i ∧ f i ≤ 2*Y^2000 :=
    tick_bounds hq0 hm.pos (ZMod.val_lt _) hi
  have hv (i : ℕ) (hi : i < Y^2000/(2*(Q*m))) : ((f i:ℕ):ZMod P).val = f i :=
    ZMod.val_natCast_of_lt (by have := (hu i hi).2; omega)
  refine le_card_of_inj_on_range (fun i => (f i:ZMod P)) ?_ ?_
  · intro i hi
    rw [mem_single, gate, hv i hi]
    exact ⟨⟨(hu i hi).1,(hu i hi).2,tick_mod hq hcop _ _⟩,dvd_mul_right _ _⟩
  · intro i hi j hj he
    have h := congrArg ZMod.val he
    rw [hv i hi,hv j hj] at h
    have h' := Nat.mul_left_cancel hm.pos h
    unfold tick at h'
    exact Nat.mul_left_cancel hq0 (Nat.add_left_cancel h')

private theorem single_real [NeZero P] (hq : 2 ≤ Q) (hs : 4*Q ≤ Y)
    (hp : 100*Y^2000 < P) (hm : Shape Y m) :
    (Y:ℝ)^2000/(4*Q) * (m:ℝ)⁻¹ ≤ (supp Y Q P {m}).card := by
  let n := (supp Y Q P {m}).card
  have hQ : 0 < Q := by omega
  have hM := hm.pos
  have hL : 0 < 2*(Q*m) := by positivity
  have hsmall : 2*(Q*m) ≤ Y^2000 := by
    refine le_trans ?_ hm.2.1
    rw [← mul_assoc, mul_comm m]
    exact Nat.mul_le_mul_right _ ((show 2*Q ≤ Y by omega).trans (Nat.le_self_pow (by decide) _))
  have hlow : Y^2000/(2*(Q*m)) ≤ n := single_lower hq hs hp hm
  have hq' : 1 ≤ Y^2000/(2*(Q*m)) := (Nat.le_div_iff_mul_le hL).mpr (by simpa using hsmall)
  have hnat : Y^2000 ≤ n * (4*Q*m) := calc
    _ ≤ 2*(Q*m)*(Y^2000/(2*(Q*m))+1) := (Nat.lt_mul_div_succ _ hL).le
    _ ≤ 2*(Q*m)*(2*n) := Nat.mul_le_mul_left _ (by omega)
    _ = n * (4*Q*m) := by ring
  rw [← div_eq_mul_inv, div_div, div_le_iff₀ (by positivity)]
  exact_mod_cast hnat

theorem support_lower [NeZero P] (hq : 2 ≤ Q) (hs : 4*Q ≤ Y)
    (hp : 100*Y^2000 < P) {S : Finset ℕ} (hS : ∀ m ∈ S, Shape Y m) :
    (Y:ℝ)^2000/(4*Q) * mass S ≤ (supp Y Q P S).card := by
  have dis : (↑S : Set ℕ).PairwiseDisjoint (fun m => supp Y Q P {m}) := by
    intro a ha b hb hne
    refine disjoint_left.mpr fun x hx hy => hne ?_
    exact unique_divisor (by omega) (hS a ha) (hS b hb) (mem_single.mp hx).1
      (mem_single.mp hx).2 (mem_single.mp hy).2
  rw [support_union, card_biUnion dis, Nat.cast_sum, mass, mul_sum]
  exact sum_le_sum fun m hm => single_real hq hs hp (hS m hm)

theorem trim [NeZero P] (hy : 2 ≤ Y) {S : Finset ℕ} (hS : ∀ m ∈ S, Shape Y m)
    (T : ℕ) (hh : T ≤ (supp Y Q P S).card) :
    ∃ D ⊆ S, T ≤ (supp Y Q P D).card ∧ (supp Y Q P D).card ≤ T + Y^7 := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨∅, Subset.rfl, hh, by simp [supp]⟩
  | @insert m S hm ih =>
    by_cases ht : T ≤ (supp Y Q P S).card
    · obtain ⟨D,hD,h₁,h₂⟩ := ih (fun a ha => hS a (mem_insert_of_mem ha)) ht
      exact ⟨D,hD.trans (subset_insert _ _),h₁,h₂⟩
    refine ⟨insert m S,Subset.rfl,hh,?_⟩
    have he : supp Y Q P (insert m S) = supp Y Q P {m} ∪ supp Y Q P S := by
      rw [support_union, biUnion_insert, support_union Y Q P S]
    rw [he]
    have hu := single_upper (Q := Q) (P := P) hy (hS m (mem_insert_self _ _))
    exact (card_union_le _ _).trans (by omega)

end EU6.SupplyAux
