import Mathlib
import Conjectures.Goldbach.MontgomeryVaughan1973AdditiveLargeSieveSharp

namespace DG
open scoped Classical
noncomputable section
def H (J : Finset ℕ) (p a : ℕ) := J.filter fun x => x % p = a
def V (J : Finset ℕ) (f : ℕ → ℝ) (p : ℕ) : ℝ :=
  p * ∑ a ∈ Finset.range p, ((∑ x ∈ H J p a, f x) - (∑ x ∈ J, f x) / (p:ℝ))^2
def R (J : Finset ℕ) (f : ℕ → ℝ) (p : ℕ) [NeZero p] : ℝ :=
  ∑ r ∈ (Finset.univ : Finset (ZMod p)).erase 0,
    ‖∑ x ∈ J, (f x : ℂ) * ZMod.stdAddChar (r * (x : ZMod p))‖^2
def U (J : Finset ℕ) (f : ℕ → ℝ) (p : ℕ) : ℝ :=
  ∑ r ∈ (Finset.Icc 1 p).filter (fun r => Nat.Coprime r p),
    ‖∑ x ∈ J, (f x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((r * x : ℕ) : ℝ) / (p : ℝ)))‖ ^ 2
def E (J : Finset ℕ) (f : ℕ → ℝ) (p : ℕ) : ℝ :=
  (∑ a ∈ Finset.range p,
     let h := J.filter fun x => x % p = a
     if h.Nonempty then (∑ x ∈ h, f x)^2 / (h.card:ℝ) else 0) / (J.card:ℝ)

-- Orthogonality argument adapted from Conjectures.Goldbach.FiniteLargeSieve.
private theorem parse_aux (J : Finset ℕ) (a : ℕ → ℂ) (Q : ℕ) [NeZero Q] :
    (∑ r : ZMod Q, ‖∑ n ∈ J, a n * ZMod.stdAddChar (r * (n : ZMod Q))‖ ^ 2) =
    (Q : ℝ) * ∑ t : ZMod Q, ‖∑ n ∈ J.filter (fun n : ℕ => (n : ZMod Q) = t), a n‖^2 := by
  classical
  let ψ : AddChar (ZMod Q) ℂ := ZMod.stdAddChar
  have hprim : ψ.IsPrimitive := ZMod.isPrimitive_stdAddChar Q
  let c : ℕ → ZMod Q := fun n : ℕ => (n : ZMod Q)
  let S : ZMod Q → ℂ := fun r => ∑ n ∈ J, a n * ψ (r * c n)
  let T : ZMod Q → ℂ := fun t =>
    ∑ n ∈ (J).filter (fun n : ℕ => c n = t), a n
  have hnorm : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
    intro z
    rw [Complex.star_def, Complex.ofReal_pow]
    exact (RCLike.mul_conj z).symm
  have hstar : ∀ r, star (S r) =
      ∑ m ∈ J, star (a m) * star (ψ (r * c m)) := by
    intro r
    dsimp only [S]
    rw [star_sum]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    rw [star_mul, mul_comm]
  have hSr : ∀ r, S r * star (S r) =
      ∑ n ∈ J, ∑ m ∈ J,
        a n * star (a m) * (ψ (r * c n) * star (ψ (r * c m))) := by
    intro r
    rw [hstar r]
    dsimp only [S]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun n hn => Finset.sum_congr rfl (fun m hm => ?_))
    ring
  have hψprod : ∀ (r : ZMod Q) (n m : ℕ), ψ (r * c n) * star (ψ (r * c m)) =
      ψ (r * (c n - c m)) := by
    intro r n m
    rw [Complex.star_def]
    rw [← AddChar.map_neg_eq_conj]
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  have hsum_r : ∀ n m : ℕ, (∑ r : ZMod Q, ψ (r * (c n - c m))) =
      if (c n = c m) then (Q : ℂ) else 0 := by
    intro n m
    rw [AddChar.sum_mulShift (c n - c m) hprim, ZMod.card Q]
    push_cast
    by_cases h : (c n = c m)
    · rw [if_pos (sub_eq_zero.mpr h), if_pos h]
    · rw [if_neg (fun hz => h (sub_eq_zero.mp hz)), if_neg h]
  have hdouble : (∑ r : ZMod Q, ∑ n ∈ J, ∑ m ∈ J,
        a n * star (a m) * (ψ (r * c n) * star (ψ (r * c m))))
      = ∑ n ∈ J, ∑ m ∈ J,
          a n * star (a m) * (if (c n = c m) then (Q : ℂ) else 0) := by
    simp_rw [hψprod]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    rw [← Finset.mul_sum, hsum_r n m]
  have hTstar : ∀ t : ZMod Q, star (T t) =
      ∑ n ∈ (J).filter (fun n : ℕ => c n = t), star (a n) := by
    intro t
    dsimp only [T]
    rw [star_sum]
  have hTprod : ∀ t : ZMod Q, T t * star (T t) =
      ∑ n ∈ (J).filter (fun n : ℕ => c n = t),
        ∑ m ∈ (J).filter (fun m : ℕ => c m = t), a n * star (a m) := by
    intro t
    rw [hTstar t]
    dsimp only [T]
    rw [Finset.sum_mul_sum]
  have hclassA : (∑ n ∈ J, ∑ m ∈ J,
        a n * star (a m) * (if (c n = c m) then (Q : ℂ) else 0))
      = (Q : ℂ) * ∑ n ∈ J, ∑ m ∈ J,
          a n * star (a m) * (if (c n = c m) then (1 : ℂ) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    by_cases h : (c n = c m)
    · rw [if_pos h, if_pos h]; ring
    · rw [if_neg h, if_neg h]; ring
  have hinner : ∀ n : ℕ, (∑ m ∈ J,
        a n * star (a m) * (if (c n = c m) then (1 : ℂ) else 0))
      = ∑ m ∈ (J).filter (fun m : ℕ => c m = c n), a n * star (a m) := by
    intro n
    simp only [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    rw [show (J).filter (fun m : ℕ => c n = c m)
        = (J).filter (fun m : ℕ => c m = c n) from by
      ext m
      simp only [Finset.mem_filter]
      exact and_congr_right (fun _ => eq_comm)]
  have hclassB : (∑ n ∈ J, ∑ m ∈ J,
        a n * star (a m) * (if (c n = c m) then (1 : ℂ) else 0))
      = ∑ t : ZMod Q, T t * star (T t) := by
    simp_rw [hinner]
    rw [← Finset.sum_fiberwise (s := J) (g := c)
      (f := fun n : ℕ => ∑ m ∈ (J).filter (fun m : ℕ => c m = c n),
        a n * star (a m))]
    have hcongr : ∀ j : ZMod Q, (∑ i ∈ (J).filter (fun i : ℕ => c i = j),
        ∑ m ∈ (J).filter (fun m : ℕ => c m = c i), a i * star (a m))
        = ∑ i ∈ (J).filter (fun i : ℕ => c i = j),
            ∑ m ∈ (J).filter (fun m : ℕ => c m = j), a i * star (a m) := by
      intro j
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [Finset.mem_filter] at hi
      rw [hi.2]
    simp_rw [hcongr]
    exact (Finset.sum_congr rfl (fun t _ => hTprod t)).symm
  have hclass : (∑ n ∈ J, ∑ m ∈ J,
        a n * star (a m) * (if (c n = c m) then (Q : ℂ) else 0))
      = (Q : ℂ) * ∑ t : ZMod Q, T t * star (T t) := by
    rw [hclassA, hclassB]
  have hreal : (∑ r : ZMod Q, ‖S r‖ ^ 2) = (Q : ℝ) * ∑ t : ZMod Q, ‖T t‖ ^ 2 := by
    have hQ : (Q : ℂ) = ((Q : ℝ) : ℂ) := by push_cast; rfl
    have key : (∑ r : ZMod Q, ((‖S r‖ ^ 2 : ℝ) : ℂ)) =
        ((Q : ℝ) : ℂ) * ∑ t : ZMod Q, ((‖T t‖ ^ 2 : ℝ) : ℂ) := by
      calc (∑ r : ZMod Q, ((‖S r‖ ^ 2 : ℝ) : ℂ))
          = ∑ r : ZMod Q, S r * star (S r) :=
              Finset.sum_congr rfl (fun r _ => hnorm (S r))
        _ = ∑ n ∈ J, ∑ m ∈ J,
              a n * star (a m) * (if (c n = c m) then (Q : ℂ) else 0) := by
              rw [Finset.sum_congr rfl (fun r _ => hSr r)]
              exact hdouble
        _ = (Q : ℂ) * ∑ t : ZMod Q, T t * star (T t) := hclass
        _ = ((Q : ℝ) : ℂ) * ∑ t : ZMod Q, ((‖T t‖ ^ 2 : ℝ) : ℂ) := by
              rw [hQ]
              congr 1
              exact Finset.sum_congr rfl (fun t _ => (hnorm (T t)).symm)
    apply Complex.ofReal_inj.mp
    rw [Complex.ofReal_mul]
    simp only [Complex.ofReal_sum]
    exact key
  exact hreal

theorem parse (J : Finset ℕ) (f : ℕ → ℝ) (p : ℕ) [NeZero p] : V J f p = R J f p := by
  classical
  let c : ℕ → ZMod p := fun n => n
  let T : ZMod p → ℝ := fun t => ∑ n ∈ J.filter (fun n => c n = t), f n
  let S : ZMod p → ℝ := fun r => ‖∑ n ∈ J, (f n : ℂ) * ZMod.stdAddChar (r * (n : ZMod p))‖^2
  let m : ℝ := ∑ n ∈ J, f n
  have ht : ∑ t, T t = m := Finset.sum_fiberwise J c f
  have hs : ∑ r, S r = (p : ℝ) * ∑ t, T t ^ 2 := by
    have h := parse_aux J (fun n => (f n : ℂ)) p
    simpa only [S,T,c,← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, sq_abs] using h
  have hs0 : S 0 = m^2 := by
    simp only [S,m,zero_mul,AddChar.map_zero_eq_one,mul_one,← Complex.ofReal_sum,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hv : V J f p = (p:ℝ) * ∑ t, (T t - m / p)^2 := by
    unfold V
    congr 1
    symm
    refine Finset.sum_bij (fun t _ => t.val) (fun t _ => Finset.mem_range.mpr t.val_lt)
      (fun _ _ _ _ h => ZMod.val_injective p h) ?_ ?_
    · intro a ha
      exact ⟨(a : ZMod p), Finset.mem_univ _, by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp ha)]⟩
    · intro t _
      have he : J.filter (fun n => c n = t) = H J p t.val := by
        ext n
        simp only [H,Finset.mem_filter,c]
        rw [← (ZMod.val_injective p).eq_iff, ZMod.val_natCast]
      unfold T
      rw [he]
  have hp : (p:ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne p)
  have hsr : R J f p + m^2 = (p:ℝ) * ∑ t, T t ^ 2 := by
    rw [← hs, ← hs0]
    exact Finset.sum_erase_add _ S (Finset.mem_univ _)
  rw [hv]
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, ht, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  field_simp
  nlinarith [congrArg (fun x : ℝ => p * x) hsr]

theorem bridge (J : Finset ℕ) (f : ℕ → ℝ) (p : ℕ) [NeZero p] (hp : Nat.Prime p) : R J f p = U J f p := by
  unfold R U
  refine Finset.sum_bij (fun r _ => r.val) ?_ ?_ ?_ ?_
  · intro r hr
    have hpos : 0 < r.val := Nat.pos_of_ne_zero (fun h => (Finset.mem_erase.mp hr).1 ((ZMod.val_eq_zero r).mp h))
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, r.val_lt.le⟩,
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hpos r.val_lt)).symm⟩
  · intro r _ s _ h
    exact ZMod.val_injective p h
  · intro r hr
    obtain ⟨hi,hc⟩ := Finset.mem_filter.mp hr
    obtain ⟨hpos,hle⟩ := Finset.mem_Icc.mp hi
    have hlt : r < p := lt_of_le_of_ne hle fun he =>
      hp.coprime_iff_not_dvd.mp hc.symm (he ▸ dvd_refl _)
    have hval : (r : ZMod p).val = r := ZMod.val_natCast_of_lt hlt
    refine ⟨(r : ZMod p), Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, hval⟩
    intro he
    exact Nat.ne_of_gt hpos (hval.symm.trans ((ZMod.val_eq_zero _).mpr he))
  · intro r _
    have e (x : ℕ) : ZMod.stdAddChar (r * (x : ZMod p)) =
        Complex.exp (2 * Real.pi * Complex.I * (((r.val * x : ℕ) : ℝ) / (p : ℝ))) := by
      have hx : (((r.val * x : ℕ) : ℤ) : ZMod p) = r * (x : ZMod p) := by
        rw [Int.cast_natCast, Nat.cast_mul, ZMod.natCast_zmod_val]
      have h := ZMod.stdAddChar_coe (N := p) ((r.val * x : ℕ) : ℤ)
      rw [hx, Int.cast_natCast] at h
      rw [h, Complex.ofReal_natCast, Complex.ofReal_natCast, ← mul_div_assoc]
    simp only [e]

private theorem dg_local_scalar (s h t : ℝ) (hh : 0 < h) (ht : 0 < t) (hs : |s| ≤ h) :
    s^2 / h ≤ 2 / t * (s^2 + (h - t)^2) := by
  by_cases e : t ≤ 2*h
  · rw [div_mul_eq_mul_div, div_le_div_iff₀ hh ht]
    nlinarith [mul_le_mul_of_nonneg_left e (sq_nonneg s), mul_nonneg hh.le (sq_nonneg (h-t))]
  · have hb : s^2 / h ≤ h := by
      rw [div_le_iff₀ hh]
      nlinarith [sq_abs s, mul_self_le_mul_self (abs_nonneg s) hs]
    apply hb.trans
    rw [div_mul_eq_mul_div, le_div_iff₀ ht]
    nlinarith [sq_nonneg s, mul_nonneg (show 0 ≤ t-2*h by linarith) (show 0 ≤ 2*t-h by linarith)]

private theorem dg_local_sum (J : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ x ∈ J, |f x| ≤ 1) (H : Finset ℕ) (hH : H ⊆ J) :
    |∑ x ∈ H, f x| ≤ (H.card : ℝ) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _x ∈ H, (1:ℝ) := Finset.sum_le_sum fun x hx => hf x (hH hx)
    _ = _ := by simp
theorem localBound (J : Finset ℕ) (f : ℕ → ℝ) (p : ℕ) (hp : 0 < p) (hJ : J.Nonempty)
    (hf : ∀ x ∈ J, |f x| ≤ 1) (hz : (∑ x ∈ J, f x) = 0) :
    E J f p ≤ 2 * (V J f p + V J (fun _ => 1) p) / (J.card:ℝ)^2 := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hJ' : (0:ℝ) < J.card := by exact_mod_cast Finset.card_pos.mpr hJ
  have ht : 0 < (J.card:ℝ) / p := div_pos hJ' hp'
  unfold E
  trans (∑ a ∈ Finset.range p, 2 / ((J.card:ℝ) / p) *
    ((∑ x ∈ H J p a, f x)^2 + ((H J p a).card - (J.card:ℝ)/p)^2)) / (J.card:ℝ)
  · apply div_le_div_of_nonneg_right _ hJ'.le
    refine Finset.sum_le_sum fun a _ => ?_
    change (if (H J p a).Nonempty then (∑ x ∈ H J p a, f x)^2 / ((H J p a).card:ℝ) else 0) ≤ _
    split
    · next h =>
        exact dg_local_scalar _ _ _ (by exact_mod_cast Finset.card_pos.mpr h) ht
          (dg_local_sum J f hf _ (Finset.filter_subset _ _))
    · positivity
  · rw [← Finset.mul_sum, Finset.sum_add_distrib]
    unfold V
    simp only [hz, zero_div, sub_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact le_of_eq (by field_simp)

theorem globalBound (N P : ℕ) (hN : 2 ≤ N) (hP : 2 ≤ P)
    (J : Finset ℕ) (sub : J ⊆ Finset.Icc 1 N)
    (f : ℕ → ℝ) (hf : ∀ x ∈ J, |f x| ≤ 1) :
    (∑ p ∈ (Finset.Ico P (2*P)).filter Nat.Prime, U J f p) ≤
       (4 * ((N:ℝ) + (P:ℝ)^2)) * J.card := by
  classical
  let c : ℕ → ℂ := fun n => if n ∈ J then (f n : ℂ) else 0
  have cut (g : ℕ → ℂ) :
      (∑ x ∈ Finset.Icc 1 N, c x * g x) = ∑ x ∈ J, (f x : ℂ) * g x := by
    rw [← Finset.sum_subset sub (f := fun x => c x * g x) (by
      intro x _ hx
      simp [c, hx])]
    exact Finset.sum_congr rfl fun x hx => by simp [c, hx]
  have mass : (∑ x ∈ Finset.Icc 1 N, ‖c x‖^2) ≤ (J.card:ℝ) := by
    rw [← Finset.sum_subset sub (f := fun x => ‖c x‖^2) (by
      intro x _ hx
      simp [c,hx])]
    calc
      _ ≤ ∑ _x ∈ J, (1:ℝ) := by
        refine Finset.sum_le_sum fun x hx => ?_
        simpa [c,hx] using pow_le_pow_left₀ (abs_nonneg _) (hf x hx) 2
      _ = _ := by simp
  have ls := Conjectures.Goldbach.MontgomeryVaughan1973AdditiveLargeSieveSharp N (2*P)
    (by omega) (by omega) c
  simp only [cut] at ls
  have many : (Finset.Ico P (2*P)).filter Nat.Prime ⊆ Finset.Icc 1 (2*P) := by
    intro p hp
    have h := Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (f := U J f) many ?_) ?_
  · intro p _ _
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  · have bound : ((N - 1 + (2*P)^2 : ℕ) : ℝ) ≤ 4 * ((N:ℝ) + (P:ℝ)^2) := by
      push_cast [Nat.cast_sub (show 1 ≤ N by omega)]
      nlinarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]
    have hh := ls.trans (mul_le_mul bound mass (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity))
    unfold U
    convert hh using 1
    congr! 12

end
end DG

theorem Conjectures.TriangleLogSaving.Dg02 : (open scoped Classical in
∃ C : ℝ, 0 < C ∧ ∀ N P : ℕ, 2 ≤ N → 2 ≤ P →
 ∀ J : Finset ℕ, J.Nonempty → J ⊆ Finset.Icc 1 N →
 ∀ f : ℕ → ℝ, (∀ x ∈ J, |f x| ≤ 1) → (∑ x ∈ J, f x) = 0 →
 let E := fun p : ℕ =>
   (∑ a ∈ Finset.range p,
     let H := J.filter fun x => x % p = a
     if H.Nonempty then (∑ x ∈ H, f x)^2 / (H.card:ℝ) else 0) / (J.card:ℝ)
 (∑ p ∈ (Finset.Ico P (2*P)).filter Nat.Prime, E p) ≤
    C * ((N:ℝ)+(P:ℝ)^2) / (J.card:ℝ)) := by
  classical
  refine ⟨16, by norm_num, ?_⟩
  intro N P hN hP J hJ sub f hf hz
  let S := (Finset.Ico P (2*P)).filter Nat.Prime
  have hJ' : (0:ℝ) < J.card := by exact_mod_cast Finset.card_pos.mpr hJ
  have b₁ := DG.globalBound N P hN hP J sub f hf
  have b₂ := DG.globalBound N P hN hP J sub (fun _ => 1) (fun _ _ => by norm_num)
  change (∑ p ∈ S, DG.E J f p) ≤ _
  calc
    _ ≤ ∑ p ∈ S, 2 * (DG.U J f p + DG.U J (fun _ => 1) p) / (J.card:ℝ)^2 := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hpr : p.Prime := (Finset.mem_filter.mp hp).2
      letI : NeZero p := ⟨hpr.ne_zero⟩
      have hl := DG.localBound J f p hpr.pos hJ hf hz
      rw [DG.parse J f p, DG.bridge J f p hpr, DG.parse J (fun _ => 1) p,
        DG.bridge J (fun _ => 1) p hpr] at hl
      exact hl
    _ ≤ 16 * ((N:ℝ)+(P:ℝ)^2) / (J.card:ℝ) := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib]
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add b₁ b₂)
        (show (0:ℝ) ≤ 2 by norm_num)) (by positivity)).trans ?_
      exact le_of_eq (by field_simp <;> ring)

