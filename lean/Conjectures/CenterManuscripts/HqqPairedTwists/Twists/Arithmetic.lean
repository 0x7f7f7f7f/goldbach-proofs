import Conjectures.CenterManuscripts.HqqPairedTwists.Twists.Theta
import Conjectures.CenterManuscripts.HqqPairedTwists.Twists.Positive
import Conjectures.CenterManuscripts.HqqPairedTwists.Twists.Cover2

-- Twists.Indefinite.Defs
section

/-!
Finite weight of the indefinite determinant series (RankTheory/Analytic.md,
indefinite input, and RankTheory/Kernel.md §§1,3). Use the trace and the
upper left entry as independent variables. On the trace support the upper
left entry equals the traceless coordinate modulo 4 and every p dividing u.
This avoids dividing by 2 on the even level.
-/

namespace HqqPT.Indefinite
open Modular.HqqCM HqqPT.Theta
open scoped Classical
noncomputable section

def primal (u : ℕ) (t ξ b c : ℤ) : MatInt :=
  !![4*(u:ℤ)*t + ξ, b; c, 4*(u:ℤ)*t - ξ]

def dual (t ζ x y : ℤ) : MatInt := !![8*(t+ζ), x; 32*y, 8*(t-ζ)]

def twoSign (u : ℕ) (a : ℤ) : ℤ :=
  if u % 8 = 7 then ZMod.χ₄ (a : ZMod 4) else 1

def localSign (p : ℕ) (a b c : ℤ) : ℤ :=
  Theta.value ((a,b,c) : Axis p)

def sign (u : ℕ) (a b c : ℤ) : ℤ :=
  twoSign u a * ∏ p ∈ u.primeFactors, localSign p a b c

def dyadic (u : ℕ) (a b c : ℤ) : ℤ :=
  if a % 2 = 1 ∧ b % 2 = 0 ∧ c % 64 = 0 then twoSign u a else 0

def coeff (u : ℕ) (a b c : ℤ) : ℤ :=
  dyadic u a b c * ∏ p ∈ u.primeFactors, localSign p a b c

def W (u : ℕ) (a b c : ZMod (64*u)) : ℂ := coeff u a.val b.val c.val

def w (u : ℕ) (X : MatMod (64*u)) : ℂ :=
  if 8*u ∣ (X 0 0 + X 1 1).val then W u (X 0 0) (X 0 1) (X 1 0) else 0

def D (u : ℕ) [NeZero (64*u)] (t ζ x y : ℤ) : ℂ :=
  detTransform (w u) (reduce (64*u) (dual t ζ x y))

end
end HqqPT.Indefinite

end

-- Twists.Indefinite.Primal
section

/-! Integral lifts of the finite weight and the nonzero nilpotent
condition at every prime of the odd part. -/

namespace HqqPT.Indefinite
open Modular.HqqCM HqqPT.Theta Finset
open scoped Classical
noncomputable section

variable {u : ℕ}

theorem local_congr {a b c i j l : ℤ} {p : ℕ}
    (ha : a ≡ i [ZMOD p]) (hb : b ≡ j [ZMOD p]) (hc : c ≡ l [ZMOD p]) :
    localSign p a b c = localSign p i j l := by
  rw [localSign,localSign,(ZMod.intCast_eq_intCast_iff _ _ _).mpr ha,
    (ZMod.intCast_eq_intCast_iff _ _ _).mpr hb,(ZMod.intCast_eq_intCast_iff _ _ _).mpr hc]

theorem dyadic_congr {a b c i j l : ℤ}
    (ha : a ≡ i [ZMOD 4]) (hb : b ≡ j [ZMOD 2]) (hc : c ≡ l [ZMOD 64]) :
    dyadic u a b c = dyadic u i j l := by
  have he : a % 2 = i % 2 := ha.of_dvd (by decide : (2:ℤ) ∣ 4)
  have h4 : (a : ZMod 4) = i := (ZMod.intCast_eq_intCast_iff _ _ _).mpr ha
  unfold Int.ModEq at hb hc
  rw [dyadic,dyadic,he,hb,hc,twoSign,twoSign,h4]

theorem coeff_congr {a b c i j l : ℤ}
    (ha : a ≡ i [ZMOD (64*u:ℕ)]) (hb : b ≡ j [ZMOD (64*u:ℕ)])
    (hc : c ≡ l [ZMOD (64*u:ℕ)]) : coeff u a b c = coeff u i j l := by
  have hd : (64:ℤ) ∣ ((64*u : ℕ):ℤ) := by simp
  rw [coeff,coeff, dyadic_congr (ha.of_dvd (dvd_trans (by decide : (4:ℤ) ∣ 64) hd))
    (hb.of_dvd (dvd_trans (by decide : (2:ℤ) ∣ 64) hd)) (hc.of_dvd hd)]
  congr 1
  refine prod_congr rfl fun p hp => ?_
  have he := Int.natCast_dvd_natCast.mpr
    (dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hp) 64)
  exact local_congr (ha.of_dvd he) (hb.of_dvd he) (hc.of_dvd he)

variable [NeZero (64*u)]

theorem val_mod {n : ℕ} [NeZero n] (a : ℤ) : ((a : ZMod n).val : ℤ) ≡ a [ZMOD n] := by
  rw [← ZMod.intCast_eq_intCast_iff,Int.cast_natCast,ZMod.natCast_zmod_val]

theorem W_int (u : ℕ) [NeZero (64*u)] (a b c : ℤ) :
    W u a b c = (coeff u a b c : ℂ) :=
  congrArg (Int.cast : ℤ → ℂ) (coeff_congr (val_mod _) (val_mod _) (val_mod _))

theorem w_reduce (u : ℕ) [NeZero (64*u)] (Y : MatInt) :
    w u (reduce (64*u) Y) =
      if 8*(u:ℤ) ∣ Y 0 0 + Y 1 1 then (coeff u (Y 0 0) (Y 0 1) (Y 1 0) : ℂ) else 0 := by
  have hd : ((8*u:ℕ):ℤ) ∣ ((64*u:ℕ):ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.mul_dvd_mul_right (by decide : 8 ∣ 64) u)
  have e := ((val_mod (n := 64*u) (Y 0 0 + Y 1 1)).of_dvd hd).dvd_iff
  rw [Int.natCast_dvd_natCast,Nat.cast_mul,Nat.cast_ofNat] at e
  simp only [w,reduce_apply,← Int.cast_add,e,W_int]

theorem primal_value (t ξ b c : ℤ) :
    w u (reduce (64*u) (primal u t ξ b c)) =
      if ξ% 2 = 1 ∧ b % 2 = 0 ∧ c % 64 = 0 then (sign u ξ b c : ℂ) else 0 := by
  have htr : 8*(u:ℤ) ∣ 4*(u:ℤ)*t+ξ+(4*(u:ℤ)*t-ξ) := ⟨t,by ring⟩
  have ha : 4*(u:ℤ)*t+ξ ≡ ξ [ZMOD 4] :=
    Int.modEq_iff_dvd.mpr ⟨-(u:ℤ)*t,by ring⟩
  have he : (∏ p ∈ u.primeFactors, localSign p (4*(u:ℤ)*t+ξ) b c) =
      ∏ p ∈ u.primeFactors, localSign p ξ b c := by
    refine prod_congr rfl fun p hp => local_congr ?_ .rfl .rfl
    have hd : (p:ℤ) ∣ u := Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hp)
    obtain ⟨r,hr⟩ := hd
    exact Int.modEq_iff_dvd.mpr ⟨-4*r*t,by rw [hr]; ring⟩
  rw [w_reduce]
  change (if 8*(u:ℤ) ∣ 4*(u:ℤ)*t+ξ+(4*(u:ℤ)*t-ξ) then
    (coeff u (4*(u:ℤ)*t+ξ) b c : ℂ) else 0) = _
  rw [ite_eq_left htr,coeff,dyadic_congr ha .rfl .rfl,he]
  simp [dyadic,sign,ite_mul]

theorem w_primal (t ξ b c : ℤ) (ha : Odd ξ) (hb : Even b) (hc : 64 ∣ c) :
    w u (reduce (64*u) (primal u t ξ b c)) = (sign u ξ b c : ℂ) := by
  rw [primal_value,ite_eq_left ⟨Int.odd_iff.mp ha,Int.even_iff.mp hb,
    Int.emod_eq_zero_of_dvd hc⟩]

theorem w_support {Y : MatInt} :
    w u (reduce (64*u) Y) ≠ 0 ↔
      ∃ t ξ b c : ℤ, Y = primal u t ξ b c ∧ Odd ξ ∧ Even b ∧ 64 ∣ c ∧ sign u ξ b c ≠ 0 := by
  constructor
  · intro h
    have hd : 8*(u:ℤ) ∣ Y 0 0 + Y 1 1 := by
      by_contra hn
      exact h (by rw [w_reduce,ite_eq_right hn])
    obtain ⟨t,ht⟩ := hd
    let ξ := Y 0 0 - 4*(u:ℤ)*t
    have e : Y = primal u t ξ (Y 0 1) (Y 1 0) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [primal,ξ]
      linarith
    rw [e,primal_value] at h
    split at h
    · rename_i he
      exact ⟨t,ξ,Y 0 1,Y 1 0,e,Int.odd_iff.mpr he.1,Int.even_iff.mpr he.2.1,
        Int.dvd_of_emod_eq_zero he.2.2,by exact_mod_cast h⟩
    · exact (h rfl).elim
  · rintro ⟨t,ξ,b,c,rfl,ha,hb,hc,hs⟩
    rw [w_primal _ _ _ _ ha hb hc]
    exact_mod_cast hs

theorem w_layer {Y : MatInt} {p : ℕ} (hp : p.Prime) (hd : p ∣ u)
    (h : w u (reduce (64*u) Y) ≠ 0) : reduce p Y ≠ 0 ∧ (reduce p Y).det = 0 := by
  obtain ⟨t,a,b,c,rfl,_,_,_,hs⟩ := w_support.mp h
  have hu : u ≠ 0 := right_ne_zero_of_mul (NeZero.ne (64*u))
  have hv : localSign p a b c ≠ 0 := by
    intro he
    exact hs (by rw [sign,prod_eq_zero (Nat.mem_primeFactors.mpr ⟨hp,hd,hu⟩) he,mul_zero])
  have hz : (a:ZMod p)^2 + (b:ZMod p)*c = 0 ∧ ((b:ZMod p) ≠ 0 ∨ (c:ZMod p) ≠ 0) := by
    by_contra hn
    exact hv (by simp [localSign,Theta.value,cone,hn])
  have hp0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  constructor
  · intro he
    have hb : (b:ZMod p) = 0 := congrArg (fun M : MatMod p => M 0 1) he
    have hc : (c:ZMod p) = 0 := congrArg (fun M : MatMod p => M 1 0) he
    exact hz.2.elim (· hb) (· hc)
  · simp [Matrix.det_fin_two,primal,hp0]
    linear_combination -hz.1

end
end HqqPT.Indefinite

end

-- Twists.Indefinite.Support
section

/-! Separate the trace coordinate from the determinant Fourier kernel.
The remaining finite transform has three independent coordinates. -/

namespace HqqPT.Indefinite
open Modular.HqqCM HqqPT.Theta Finset
open ZMod (stdAddChar)
noncomputable section

def coordinates (n : ℕ) : ZMod n × Axis n ≃ MatMod n where
  toFun v := !![v.2.1, v.2.2.1; v.2.2.2, v.1-v.2.1]
  invFun X := (X 0 0 + X 1 1, X 0 0, X 0 1, X 1 0)
  left_inv := by
    rintro ⟨t,a,b,c⟩
    simp
  right_inv := by
    intro X
    ext i j
    fin_cases i <;> fin_cases j <;> simp

def dot {n : ℕ} (a b c : ℤ) (X : Axis n) : ZMod n :=
  X.1 * (a:ZMod n) + X.2.1 * (b:ZMod n) + X.2.2 * (c:ZMod n)

def axisWeight (u : ℕ) (X : Axis (64*u)) : ℂ := W u X.1 X.2.1 X.2.2

variable (u : ℕ) [NeZero (64*u)]

def scalar (a : ℤ) : ℂ :=
  ∑ s : ZMod (64*u), if 8*u ∣ s.val then stdAddChar (s * (a : ZMod (64*u))) else 0

def freq (a b c : ℤ) : ℂ :=
  ∑ X : Axis (64*u), axisWeight u X * stdAddChar (dot a b c X)

theorem transform (Y : MatInt) :
    detTransform (w u) (reduce (64*u) Y) =
      (((64*u:ℕ):ℂ)⁻¹)^2 * (scalar u (Y 0 0) *
        freq u (Y 1 1 - Y 0 0) (-Y 1 0) (-Y 0 1)) := by
  rw [detTransform,← Equiv.sum_comp (coordinates (64*u)),Fintype.sum_prod_type]
  unfold scalar freq
  rw [sum_mul]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun X _ => ?_
  have hp : polar (coordinates (64*u) (s,X)) (reduce (64*u) Y) =
      s * (Y 0 0 : ZMod (64*u)) + dot (Y 1 1 - Y 0 0) (-Y 1 0) (-Y 0 1) X := by
    simp [polar_eq,coordinates,dot]
    ring
  have hw : w u (coordinates (64*u) (s,X)) =
      if 8*u ∣ s.val then axisWeight u X else 0 := by simp [w,coordinates,axisWeight]
  rw [hp,hw,AddChar.map_add_eq_mul]
  split <;> ring

theorem scalar_period (a t : ℤ) : scalar u (a + 8*t) = scalar u a := by
  refine sum_congr rfl fun s _ => ?_
  split
  · rename_i hd
    have h0 : s * ((8*t:ℤ) : ZMod (64*u)) = 0 := by
      obtain ⟨m,hm⟩ := hd
      rw [← ZMod.natCast_zmod_val s,hm]
      push_cast
      have hz : (64:ZMod (64*u))*u = 0 := by
        simpa only [Nat.cast_mul,Nat.cast_ofNat] using (ZMod.natCast_self (64*u))
      linear_combination (m : ZMod (64*u)) * (t:ZMod (64*u)) * hz
    rw [Int.cast_add,mul_add,h0,add_zero]
  · rfl

theorem dual_transform (t ζ x y : ℤ) :
    D u t ζ x y = (((64*u:ℕ):ℂ)⁻¹)^2 *
      (scalar u 0 * freq u (-16*ζ) (-32*y) (-x)) := by
  have he : scalar u (8*(t+ζ)) = scalar u 0 := by
    simpa only [zero_add] using scalar_period u 0 (t+ζ)
  rw [D,transform]
  change _ * (scalar u (8*(t+ζ)) *
    freq u (8*(t-ζ)-8*(t+ζ)) (-(32*y)) (-x)) = _
  rw [he,show 8*(t-ζ)-8*(t+ζ) = -16*ζ by ring,← neg_mul]

theorem char_one (a : ℤ) :
    stdAddChar (a : ZMod (64*u)) = 1 ↔ 64*(u:ℤ) ∣ a := by
  rw [← (stdAddChar (N := 64*u)).map_zero_eq_one,ZMod.injective_stdAddChar.eq_iff,
    ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_mul,Nat.cast_ofNat]

theorem char_half : stdAddChar ((32*(u:ℤ) : ℤ) : ZMod (64*u)) = -1 := by
  let z : ℂ := stdAddChar ((32*(u:ℤ) : ℤ) : ZMod (64*u))
  have h : z^2 = 1 := by
    unfold z
    rw [sq,← AddChar.map_add_eq_mul,← Int.cast_add,char_one]
    exact ⟨1,by ring⟩
  have hn : z ≠ 1 := by
    unfold z
    rw [ne_eq,char_one]
    have hpos : 0 < u := Nat.pos_of_ne_zero (right_ne_zero_of_mul (NeZero.ne (64*u)))
    intro he
    have := Int.le_of_dvd (by omega : (0:ℤ) < 32*u) he
    omega
  exact (sq_eq_one_iff.mp h).resolve_left hn

theorem char_eq (a b : ℤ) :
    stdAddChar (a : ZMod (64*u)) = stdAddChar (b : ZMod (64*u)) ↔
      64*(u:ℤ) ∣ b-a := by
  rw [ZMod.injective_stdAddChar.eq_iff,ZMod.intCast_eq_intCast_iff_dvd_sub,
    Nat.cast_mul,Nat.cast_ofNat]

theorem char_shift (a b : ℤ) (h : 64*(u:ℤ) ∣ b-a-32*(u:ℤ)) :
    stdAddChar (a : ZMod (64*u)) = -stdAddChar (b : ZMod (64*u)) := by
  have e := (char_eq u a (b+32*(u:ℤ))).mpr (by
    convert dvd_add h (dvd_refl (64*(u:ℤ))) using 1
    ring)
  rw [Int.cast_add,AddChar.map_add_eq_mul,char_half,mul_neg_one] at e
  exact e

theorem scalar_support {a : ℤ} (h : scalar u a ≠ 0) : 8 ∣ a := by
  let T : ZMod (64*u) := (8*(u:ℤ):ℤ)
  have he (s : ZMod (64*u)) : 8*u ∣ (s+T).val ↔ 8*u ∣ s.val := by
    have hm : (s+T).val ≡ s.val + 8*u [MOD 64*u] := by
      rw [← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val,Nat.cast_add,
        ZMod.natCast_zmod_val]
      simp [T]
    have hd := hm.of_dvd (Nat.mul_dvd_mul_right (by decide : 8 ∣ 64) u)
    rw [Nat.dvd_iff_mod_eq_zero,Nat.dvd_iff_mod_eq_zero]
    change (s+T).val % (8*u) = (s.val+8*u) % (8*u) at hd
    rw [hd,Nat.add_mod_right]
  have e : scalar u a = scalar u a * stdAddChar (T*(a:ZMod (64*u))) := by
    unfold scalar
    rw [sum_mul,← Equiv.sum_comp (Equiv.addRight T)]
    refine sum_congr rfl fun s _ => ?_
    simp [he,add_mul,AddChar.map_add_eq_mul,ite_mul]
  have hc : stdAddChar ((8*(u:ℤ)*a : ℤ) : ZMod (64*u)) = 1 := by
    rw [Int.cast_mul]
    exact mul_left_cancel₀ h (e.symm.trans (mul_one _).symm)
  obtain ⟨m,hm⟩ := (char_one u _).mp hc
  have hu : u ≠ 0 := right_ne_zero_of_mul (NeZero.ne (64*u))
  refine ⟨m,mul_left_cancel₀ (by positivity : (8:ℤ)*u ≠ 0) ?_⟩
  linear_combination hm

end
end HqqPT.Indefinite

/-! Translation by 2u in the upper right entry fixes the weight.
In the upper left coordinate it gives a sign for u = 7 mod 8. These
two eigenvalues determine the dual lattice and the parity of ζ. -/

namespace HqqPT.Indefinite
open Modular.HqqCM HqqPT.Theta Finset
open ZMod (stdAddChar)
noncomputable section

variable {u : ℕ} [NeZero (64*u)]

private theorem translated {a b c : ℤ} (hf : freq u a b c ≠ 0) (r s k : ℤ)
    (h : ∀ i j l : ℤ, (coeff u (i+r) (j+s) l : ℂ) =
      stdAddChar (k : ZMod (64*u)) * (coeff u i j l : ℂ)) :
    64*(u:ℤ) ∣ k + r*a + s*b := by
  let T : Axis (64*u) := (r,s,0)
  have hw (X : Axis (64*u)) :
      axisWeight u (X+T) = stdAddChar (k : ZMod (64*u)) * axisWeight u X := by
    obtain ⟨i,j,l⟩ := X
    obtain ⟨i,rfl⟩ := ZMod.intCast_surjective i
    obtain ⟨j,rfl⟩ := ZMod.intCast_surjective j
    obtain ⟨l,rfl⟩ := ZMod.intCast_surjective l
    change W u ((i:ZMod (64*u))+r) ((j:ZMod (64*u))+s) ((l:ZMod (64*u))+0) =
      _ * W u i j l
    rw [add_zero,← Int.cast_add,← Int.cast_add,W_int,W_int,h]
  have he : freq u a b c = stdAddChar ((k+r*a+s*b:ℤ) : ZMod (64*u)) * freq u a b c := by
    unfold freq
    rw [mul_sum,← Equiv.sum_comp (Equiv.addRight T)]
    refine sum_congr rfl fun X _ => ?_
    have hd : dot a b c (X+T) = ((r*a+s*b:ℤ) : ZMod (64*u)) + dot a b c X := by
      simp [T,dot]
      ring
    simp only [Equiv.coe_addRight,hw,hd,Int.cast_add,AddChar.map_add_eq_mul]
    ring
  exact (char_one u _).mp (mul_right_cancel₀ hf (he.symm.trans (one_mul _).symm))

omit [NeZero (64*u)] in
private theorem coeff_shift_b (i j l : ℤ) :
    coeff u (i+0) (j+2*u) l = coeff u i j l := by
  have hd : j + 2*(u:ℤ) ≡ j [ZMOD 2] := Int.modEq_iff_dvd.mpr ⟨-(u:ℤ),by ring⟩
  rw [add_zero,coeff,coeff,dyadic_congr .rfl hd .rfl]
  congr 1
  refine prod_congr rfl fun p hp => local_congr .rfl ?_ .rfl
  obtain ⟨m,hm⟩ := Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hp)
  exact Int.modEq_iff_dvd.mpr ⟨-2*m,by rw [hm]; ring⟩

def parityBit (u : ℕ) : ℤ := if u % 8 = 7 then 1 else 0

private theorem coeff_shift_a (i j l : ℤ) :
    (coeff u (i+2*u) (j+0) l : ℂ) =
      stdAddChar ((32*(u:ℤ)*parityBit u : ℤ) : ZMod (64*u)) * (coeff u i j l : ℂ) := by
  have hp : (∏ p ∈ u.primeFactors, localSign p (i+2*u) j l) =
      ∏ p ∈ u.primeFactors, localSign p i j l := by
    refine prod_congr rfl fun p h => local_congr ?_ .rfl .rfl
    obtain ⟨m,hm⟩ := Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors h)
    exact Int.modEq_iff_dvd.mpr ⟨-2*m,by rw [hm]; ring⟩
  have h2 : (i+2*(u:ℤ)) % 2 = i % 2 := by omega
  rw [add_zero,coeff,coeff,hp,dyadic,dyadic,h2]
  by_cases h : u % 8 = 7
  · have hn : twoSign u (i+2*u) = -twoSign u i := by
      simp only [twoSign,ite_eq_left h,ZMod.χ₄_int_eq_if_mod_four,h2]
      split_ifs <;> omega
    rw [parityBit,ite_eq_left h,mul_one,char_half,hn]
    split <;> simp
  · simp [parityBit,twoSign,h]

private theorem cancel_two (a : ℤ) (h : 64*(u:ℤ) ∣ 2*u*a) : 32 ∣ a := by
  obtain ⟨m,hm⟩ := h
  have hu := right_ne_zero_of_mul (NeZero.ne (64*u))
  refine ⟨m,mul_left_cancel₀ (by positivity : (2:ℤ)*u ≠ 0) ?_⟩
  linear_combination hm

theorem dual_shape {Y : MatInt} (h : detTransform (w u) (reduce (64*u) Y) ≠ 0) :
    ∃ t ζ x y : ℤ, Y = dual t ζ x y ∧ (if u % 8 = 7 then Odd ζ else Even ζ) := by
  rw [transform] at h
  have hm := right_ne_zero_of_mul h
  obtain ⟨v,hv⟩ := scalar_support u (left_ne_zero_of_mul hm)
  have hf := right_ne_zero_of_mul hm
  have hb := translated hf 0 (2*u) 0 (by
    intro i j l
    rw [coeff_shift_b,Int.cast_zero,AddChar.map_zero_eq_one,one_mul])
  rw [zero_mul,add_zero,zero_add] at hb
  obtain ⟨d,hd⟩ := cancel_two _ hb
  have ha := translated hf (2*u) 0 (32*u*parityBit u) (coeff_shift_a (u := u))
  have he : 32 ∣ 16*parityBit u + (Y 1 1 - Y 0 0) := by
    apply cancel_two (u := u)
    convert ha using 1
    ring
  obtain ⟨m,hm⟩ := he
  let ζ := parityBit u - 2*m
  refine ⟨v-ζ,ζ,Y 0 1,-d,?_,?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [dual,ζ] <;> omega
  · unfold ζ parityBit
    split <;> simp [Int.odd_iff]

theorem D_independent (t t' ζ x y : ℤ) : D u t ζ x y = D u t' ζ x y := by
  rw [dual_transform,dual_transform]

theorem trace_dvd {Y : MatInt} (h : detTransform (w u) (reduce (64*u) Y) ≠ 0) :
    16 ∣ Y.trace := by
  obtain ⟨t,ζ,x,y,rfl,_⟩ := dual_shape h
  refine ⟨t,?_⟩
  rw [Matrix.trace_fin_two]
  change 8*(t+ζ)+8*(t-ζ) = 16*t
  ring

theorem trace_shift (Y : MatInt) (t : ℤ) :
    detTransform (w u) (reduce (64*u) (Y + (8*t) • (1:MatInt))) =
      detTransform (w u) (reduce (64*u) Y) := by
  rw [transform,transform]
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,
    show (0:Fin 2) ≠ 1 by decide,show (1:Fin 2) ≠ 0 by decide,↓reduceIte,
    mul_one,mul_zero,add_zero,add_sub_add_right_eq_sub,scalar_period]

end
end HqqPT.Indefinite

/-! Separate one prime exactly as in Theta.Product, using the indefinite
cone and pairing here. Retain both branches of Theta.value_vanish so
that a scalar dual matrix is excluded at every prime dividing u. -/

namespace HqqPT.Indefinite
open Modular.HqqCM HqqPT.Theta Finset
open ZMod (stdAddChar)
noncomputable section

variable {u p : ℕ}

def remove (u p : ℕ) (a b c : ℤ) : ℤ :=
  dyadic u a b c * ∏ q ∈ u.primeFactors.erase p, localSign q a b c

theorem coeff_remove (hp : p ∈ u.primeFactors) (a b c : ℤ) :
    coeff u a b c = remove u p a b c * localSign p a b c := by
  rw [remove,mul_assoc,prod_erase_mul _ _ hp]
  rfl

private theorem remove_congr {t : ℕ} (hp : p.Prime) (ht : u = p*t)
    {a b c i j k : ℕ} (ha : (a : ZMod (64*t)) = i)
    (hb : (b : ZMod (64*t)) = j) (hc : (c : ZMod (64*t)) = k) :
    remove u p a b c = remove u p i j k := by
  have hx := Int.natCast_modEq_iff.mpr ((ZMod.natCast_eq_natCast_iff _ _ _).mp ha)
  have hy := Int.natCast_modEq_iff.mpr ((ZMod.natCast_eq_natCast_iff _ _ _).mp hb)
  have hz := Int.natCast_modEq_iff.mpr ((ZMod.natCast_eq_natCast_iff _ _ _).mp hc)
  have hd : (64:ℤ) ∣ ((64*t : ℕ):ℤ) := by simp
  rw [remove,remove,dyadic_congr (hx.of_dvd (dvd_trans (by decide : (4:ℤ) ∣ 64) hd))
    (hy.of_dvd (dvd_trans (by decide : (2:ℤ) ∣ 64) hd)) (hz.of_dvd hd)]
  refine congrArg (dyadic u i j k * ·) (prod_congr rfl fun q hq => ?_)
  obtain ⟨hne,hm⟩ := mem_erase.mp hq
  have hpr := Nat.prime_of_mem_primeFactors hm
  have he : q ∣ p*t := ht ▸ Nat.dvd_of_mem_primeFactors hm
  have hqt := (hpr.dvd_mul.mp he).resolve_left fun h =>
    hne ((Nat.prime_dvd_prime_iff_eq hpr hp).mp h)
  have ht' := Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_right hqt 64)
  exact local_congr (hx.of_dvd ht') (hy.of_dvd ht') (hz.of_dvd ht')

def qform {n : ℕ} (V : Axis n) : ZMod n := V.1^2 + V.2.1 * V.2.2

private theorem local_zero [NeZero p] (hp : p.Prime) (ho : p ≠ 2) (a b c : ℤ)
    (hn : qform ((a,b,c) : Axis p) ≠ 0 ∨ ((a,b,c) : Axis p) = 0)
    (ψ : AddChar (ZMod p) ℂ) :
    (∑ x : ZMod p, ∑ y : ZMod p, ∑ z : ZMod p,
      (Theta.value (x,y,z) : ℂ) *
        ψ (x*((-2*a:ℤ) : ZMod p) + y*((-c:ℤ) : ZMod p) + z*((-b:ℤ) : ZMod p))) = 0 := by
  let _ := Fact.mk hp
  have he := value_vanish ho ((a,b,c) : Axis p) hn (fun t => ψ (-t))
  simp only [Fintype.sum_prod_type] at he
  refine Eq.trans ?_ he
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  congr 2
  simp only [pairing]
  push_cast
  ring

variable [NeZero (64*u)]

private def awayWeight (u p : ℕ) (x y z : ZMod (64*u)) : ℂ :=
  remove u p x.val y.val z.val

private theorem freq_remove (hp : p ∈ u.primeFactors) (a b c : ℤ) :
    freq u a b c =
      ∑ x : ZMod (64*u), ∑ y : ZMod (64*u), ∑ z : ZMod (64*u),
        awayWeight u p x y z *
        (Theta.value ((x.val,y.val,z.val) : Axis p) : ℂ) *
        stdAddChar (x * (a:ZMod (64*u)) + y * (b:ZMod (64*u)) + z * (c:ZMod (64*u))) := by
  simp only [freq,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  simp only [axisWeight,W,coeff_remove hp,Int.cast_mul,localSign,Int.cast_natCast,dot,awayWeight]

private theorem vanish_at {t : ℕ} [NeZero (64*t)] [NeZero p] (hp : p.Prime)
    (hp2 : p ≠ 2) (ht : u = p*t) (hc : Nat.Coprime (64*t) p)
    (hm : p ∈ u.primeFactors) (a b c : ℤ)
    (hn : qform ((a,b,c) : Axis p) ≠ 0 ∨ ((a,b,c) : Axis p) = 0) :
    freq u (-2*a) (-c) (-b) = 0 := by
  have hh : 64*u = 64*t*p := by rw [ht]; ring
  rw [freq_remove hm]
  refine factor_at hh hc (awayWeight u p)
    (fun i j l => (Theta.value (i,j,l) : ℂ)) (-2*a) (-c) (-b) ?_ (local_zero hp hp2 a b c hn)
  intro x y z i j l hx hy hz
  exact congrArg (Int.cast : ℤ → ℂ) (remove_congr hp ht hx hy hz)

theorem freq_layer (hs : Squarefree u) (ho : Odd u) (hp : p ∈ u.primeFactors)
    (a b c : ℤ) (hf : freq u (-2*a) (-c) (-b) ≠ 0) :
    qform ((a,b,c) : Axis p) = 0 ∧ ((a,b,c) : Axis p) ≠ 0 := by
  have pr := Nat.prime_of_mem_primeFactors hp
  have hd := Nat.dvd_of_mem_primeFactors hp
  have hp2 := ho.ne_two_of_dvd_nat hd
  let _ : NeZero p := ⟨pr.ne_zero⟩
  obtain ⟨t,ht⟩ := hd
  have hc := Nat.coprime_of_squarefree_mul (ht ▸ hs : Squarefree (p*t))
  have h64 : Nat.Coprime p 64 := by
    rw [show 64 = 2^6 from rfl]
    exact ((Nat.coprime_primes pr Nat.prime_two).mpr hp2).pow_right _
  have hh : 64*u = 64*t*p := by rw [ht]; ring
  let _ : NeZero (64*t) := ⟨left_ne_zero_of_mul (hh ▸ NeZero.ne (64*u) : 64*t*p ≠ 0)⟩
  by_contra he
  have hn : qform ((a,b,c) : Axis p) ≠ 0 ∨ ((a,b,c) : Axis p) = 0 := by
    by_cases hq : qform ((a,b,c) : Axis p) = 0
    · exact .inr (Classical.byContradiction fun h0 => he ⟨hq,h0⟩)
    · exact .inl hq
  exact hf (vanish_at pr hp2 ht (h64.mul_right hc).symm hp a b c hn)

def axis (p : ℕ) (ζ x y : ℤ) : Axis p := ((8*ζ:ℤ),x,(32*y:ℤ))

theorem D_axis (hs : Squarefree u) (ho : Odd u) (hp : p ∈ u.primeFactors)
    {t ζ x y : ℤ} (h : D u t ζ x y ≠ 0) :
    qform (axis p ζ x y) = 0 ∧ axis p ζ x y ≠ 0 := by
  rw [dual_transform] at h
  apply freq_layer hs ho hp (8*ζ) x (32*y)
  rw [show -2*(8*ζ) = -16*ζ by ring,← neg_mul]
  exact right_ne_zero_of_mul (right_ne_zero_of_mul h)

theorem D_dvd (hs : Squarefree u) (ho : Odd u)
    {t ζ x y : ℤ} (h : D u t ζ x y ≠ 0) : (u:ℤ) ∣ 2*ζ^2 + x*y := by
  have hv (q : ℕ) (hq : q ∈ u.primeFactors) : (q:ℤ) ∣ 2*ζ^2 + x*y := by
    have pr := Nat.prime_of_mem_primeFactors hq
    let _ := Fact.mk pr
    have h2 := two_ne pr (ho.ne_two_of_dvd_nat (Nat.dvd_of_mem_primeFactors hq))
    have hn : (32:ZMod q) ≠ 0 := by
      rw [show (32:ZMod q) = 2^5 by ring]
      exact pow_ne_zero _ h2
    have hz := (D_axis hs ho hq h).1
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    apply mul_left_cancel₀ hn
    simp only [qform,axis] at hz
    push_cast at hz ⊢
    linear_combination hz
  have hn : u ∣ (2*ζ^2 + x*y).natAbs := by
    rw [← Nat.prod_primeFactors_of_squarefree hs]
    exact Finset.prod_primes_dvd _ (fun p hp => Nat.prime_iff.mp (Nat.prime_of_mem_primeFactors hp))
      fun p hp => Int.natCast_dvd.mp (hv p hp)
  exact Int.natCast_dvd.mpr hn

end
end HqqPT.Indefinite

end

-- Twists.Indefinite.Main
section

/-! At an admissible dual index, the odd components of the frequency
see only reduction modulo u. At 2, changing ζ by two changes the sign. -/

namespace HqqPT.Indefinite
open Modular.HqqCM HqqPT.Theta Finset
open ZMod (stdAddChar)
noncomputable section

variable {u : ℕ} [NeZero (64*u)]

omit [NeZero (64*u)] in
private theorem delta (ho : Odd u) {z z' e : ℤ} (hz : (z : ZMod u) = z')
    (he : 4 ∣ z'-z-2*u*e) :
    ∃ k : ℤ, z' = z + 4*u*k + 2*u*e := by
  have hd : (u:ℤ) ∣ z'-z-2*u*e :=
    dvd_sub ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hz)
      (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have hc : Nat.Coprime 4 u := (Nat.coprime_two_left.mpr ho).pow_left 2
  have h4 : ((4:ℕ):ℤ) ∣ z'-z-2*u*e := he
  have hk := Int.natCast_dvd.mpr (hc.mul_dvd_of_dvd_of_dvd
    (Int.natCast_dvd.mp h4) (Int.natCast_dvd.mp hd))
  rw [Nat.cast_mul,Nat.cast_ofNat] at hk
  obtain ⟨k,hk⟩ := hk
  exact ⟨k,by linarith⟩

def exponent (ζ x y i j l : ℤ) := i*(-16*ζ) + j*(-32*y) + l*(-x)

theorem cast_exponent (u : ℕ) (ζ x y i j l : ℤ) :
    dot (-16*ζ) (-32*y) (-x) ((i,j,l) : Axis (64*u)) =
      (exponent ζ x y i j l : ZMod (64*u)) := by
  simp [dot,exponent]

private theorem period_term (ζ x y ζ' x' y' e : ℤ) (ho : Odd u)
    (hz : (ζ : ZMod u) = ζ') (hx : (x : ZMod u) = x') (hy : (y : ZMod u) = y')
    (he : 4 ∣ ζ'-ζ-2*u*e) (X : Axis (64*u)) :
    axisWeight u X * stdAddChar (dot (-16*ζ') (-32*y') (-x') X) =
      stdAddChar ((32*(u:ℤ)*e : ℤ) : ZMod (64*u)) *
      (axisWeight u X * stdAddChar (dot (-16*ζ) (-32*y) (-x) X)) := by
  obtain ⟨i,j,l⟩ := X
  obtain ⟨i,rfl⟩ := ZMod.intCast_surjective i
  obtain ⟨j,rfl⟩ := ZMod.intCast_surjective j
  obtain ⟨l,rfl⟩ := ZMod.intCast_surjective l
  rw [cast_exponent,cast_exponent]
  change W u i j l * _ = _ * (W u i j l * _)
  rw [W_int]
  by_cases h : i % 2 = 1 ∧ j % 2 = 0 ∧ l % 64 = 0
  · obtain ⟨a,ha⟩ := delta ho hz he
    obtain ⟨b,hb⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hx
    obtain ⟨c,hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hy
    obtain ⟨d,hd⟩ := Int.odd_iff.mpr h.1
    obtain ⟨f,hf⟩ := Int.dvd_of_emod_eq_zero h.2.1
    obtain ⟨g,hg⟩ := Int.dvd_of_emod_eq_zero h.2.2
    rw [mul_left_comm (stdAddChar _),← AddChar.map_add_eq_mul,← Int.cast_add]
    congr 1
    apply (char_eq u _ _).mpr
    refine ⟨i*a + (d+1)*e + f*c + g*b,?_⟩
    unfold exponent
    rw [ha,show x'=x+u*b by linarith,show y'=y+u*c by linarith,hd,hf,hg]
    ring
  · simp only [coeff,dyadic,ite_eq_right h,zero_mul,Int.cast_zero,mul_zero]

theorem D_period (ho : Odd u) (t ζ x y ζ' x' y' e : ℤ)
    (hz : (ζ : ZMod u) = ζ') (hx : (x : ZMod u) = x') (hy : (y : ZMod u) = y')
    (he : 4 ∣ ζ'-ζ-2*u*e) :
    D u t ζ' x' y' =
      stdAddChar ((32*(u:ℤ)*e : ℤ) : ZMod (64*u)) * D u t ζ x y := by
  have hf : freq u (-16*ζ') (-32*y') (-x') =
      stdAddChar ((32*(u:ℤ)*e : ℤ) : ZMod (64*u)) * freq u (-16*ζ) (-32*y) (-x) := by
    rw [freq,freq,mul_sum]
    exact sum_congr rfl fun X _ => period_term ζ x y ζ' x' y' e ho hz hx hy he X
  rw [dual_transform,dual_transform,hf]
  ring

theorem D_same (ho : Odd u) (t ζ x y ζ' x' y' : ℤ)
    (hz : (ζ : ZMod u) = ζ') (hx : (x : ZMod u) = x') (hy : (y : ZMod u) = y')
    (he : 4 ∣ ζ'-ζ) : D u t ζ' x' y' = D u t ζ x y := by
  simpa using D_period ho t ζ x y ζ' x' y' 0 hz hx hy (by simpa using he)

theorem D_flip (ho : Odd u) (t ζ x y ζ' x' y' : ℤ)
    (hz : (ζ : ZMod u) = ζ') (hx : (x : ZMod u) = x') (hy : (y : ZMod u) = y')
    (he : (ζ'-ζ) % 4 = 2) : D u t ζ' x' y' = -D u t ζ x y := by
  have h2 := Nat.odd_iff.mp ho
  have h := D_period ho t ζ x y ζ' x' y' 1 hz hx hy (by rw [mul_one]; omega)
  rw [mul_one,char_half,neg_one_mul] at h
  exact h

end
end HqqPT.Indefinite

/-! Use integral unipotents trivial modulo 64 to implement a desired
conjugation modulo the odd part of the level. Only the residual change
of the dyadic character needs to be accounted for afterwards. -/

namespace HqqPT.Indefinite
open Modular.HqqCM HqqPT.Theta Finset
open ZMod (stdAddChar)
noncomputable section

variable {u : ℕ}

private theorem coeff_act {r s : ℤ} (hr : 64 ∣ r) (hs : 64 ∣ s) (hrs : r*s = 0)
    (a b c : ℤ) :
    coeff u (a+r*c-s*b) (b-2*r*a-r^2*c) (c+2*s*a-s^2*b) = coeff u a b c := by
  have hm : a+r*c-s*b ≡ a [ZMOD 4] := by
    apply Int.ModEq.of_dvd (by decide : (4:ℤ) ∣ 64)
    rw [Int.modEq_iff_dvd]
    obtain ⟨i,rfl⟩ := hr
    obtain ⟨j,rfl⟩ := hs
    exact ⟨j*b-i*c,by ring⟩
  have hn : b-2*r*a-r^2*c ≡ b [ZMOD 2] := by
    apply Int.ModEq.of_dvd (by decide : (2:ℤ) ∣ 64)
    rw [Int.modEq_iff_dvd]
    obtain ⟨i,rfl⟩ := hr
    exact ⟨2*i*a+64*i^2*c,by ring⟩
  have hk : c+2*s*a-s^2*b ≡ c [ZMOD 64] := by
    rw [Int.modEq_iff_dvd]
    obtain ⟨j,rfl⟩ := hs
    exact ⟨-2*j*a+64*j^2*b,by ring⟩
  rw [coeff,coeff,dyadic_congr hm hn hk]
  refine congrArg (dyadic u a b c * ·) (prod_congr rfl fun p hp => ?_)
  let _ := Fact.mk (Nat.prime_of_mem_primeFactors hp)
  have h0 : (r:ZMod p)*s = 0 := by rw [← Int.cast_mul,hrs,Int.cast_zero]
  have hd : (1:ZMod p)*1-r*s ≠ 0 := by simp [h0]
  have he := value_act hd ((a,b,c) : Axis p)
  simpa [localSign,act,h0,add_comm] using he

private def spinMap {n : ℕ} (r s : ZMod n) (X : Axis n) : Axis n :=
  let a := X.1
  let b := X.2.1
  let c := X.2.2
  ((1+r*s)*a + r*c - s*b, b-2*r*a-r^2*c, c+2*s*a-s^2*b)

private def dualPair {n : ℕ} (V X : Axis n) : ZMod n :=
  2*V.1*X.1 + V.2.1*X.2.2 + V.2.2*X.2.1

-- At level 64u we work over a ring. These identities use only the
-- polynomial formulas of Theta.Spin and no field structure.
private theorem reverse_shear {n : ℕ} (r s : ZMod n) (h : r*s = 0) (X : Axis n) :
    spinMap (-r) (-s) (spinMap r s X) = X := by
  have e : spinMap (-r) (-s) (spinMap r s X) = (1-r*s)^2 • X := by
    ext <;> simp only [spinMap,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring
  rw [e,h]
  simp

private theorem pairing_shear {n : ℕ} (r s : ZMod n) (V X : Axis n) :
    dualPair (spinMap r s V) X = dualPair V (spinMap (-r) (-s) X) := by
  simp only [dualPair,spinMap]
  ring

private def shear {n : ℕ} (r s : ZMod n) (h : r*s = 0) : Axis n ≃ Axis n where
  toFun := spinMap r s
  invFun := spinMap (-r) (-s)
  left_inv := reverse_shear r s h
  right_inv := by
    intro X
    simpa only [neg_neg] using reverse_shear (-r) (-s) (by rw [neg_mul_neg,h]) X

variable [NeZero (64*u)]

private theorem weight_act {r s : ℤ} (hr : 64 ∣ r) (hs : 64 ∣ s) (hrs : r*s = 0)
    (X : Axis (64*u)) :
    axisWeight u (spinMap r s X) = axisWeight u X := by
  obtain ⟨a,b,c⟩ := X
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective a
  obtain ⟨b,rfl⟩ := ZMod.intCast_surjective b
  obtain ⟨c,rfl⟩ := ZMod.intCast_surjective c
  have h0 : (r:ZMod (64*u))*s = 0 := by rw [← Int.cast_mul,hrs,Int.cast_zero]
  have he : spinMap r s ((a,b,c) : Axis (64*u)) =
      (↑(a+r*c-s*b:ℤ),↑(b-2*r*a-r^2*c:ℤ),↑(c+2*s*a-s^2*b:ℤ)) := by
    simp [spinMap,h0]
  rw [he]
  change W u (a+r*c-s*b:ℤ) (b-2*r*a-r^2*c:ℤ) (c+2*s*a-s^2*b:ℤ) = W u a b c
  rw [W_int,W_int,coeff_act hr hs hrs]

def axial (u : ℕ) [NeZero (64*u)] (X : Axis (64*u)) : ℂ :=
  ∑ V : Axis (64*u), axisWeight u V * stdAddChar (-dualPair V X)

theorem axial_act {r s : ℤ} (hr : 64 ∣ r) (hs : 64 ∣ s) (hrs : r*s = 0)
    (X : Axis (64*u)) : axial u (spinMap r s X) = axial u X := by
  have h0 : (r:ZMod (64*u))*s = 0 := by rw [← Int.cast_mul,hrs,Int.cast_zero]
  unfold axial
  rw [← Equiv.sum_comp (shear r s h0)]
  refine sum_congr rfl fun V _ => ?_
  change axisWeight u (spinMap r s V) * stdAddChar (-dualPair (spinMap r s V) _) = _
  rw [weight_act hr hs hrs,pairing_shear,reverse_shear _ _ h0]

def index (u : ℕ) (ζ x y : ℤ) : Axis (64*u) := ((8*ζ:ℤ),x,(32*y:ℤ))

theorem D_axial (t ζ x y : ℤ) :
    D u t ζ x y = (((64*u:ℕ):ℂ)⁻¹)^2 * (scalar u 0 * axial u (index u ζ x y)) := by
  rw [dual_transform]
  have he (V : Axis (64*u)) :
      dot (-16*ζ) (-32*y) (-x) V = -dualPair V (index u ζ x y) := by
    simp [dot,dualPair,index]
    ring
  simp only [freq,axial,he]

theorem D_upper (n t ζ x y : ℤ) :
    D u t (ζ + (256*n)*y) (x - 4*(256*n)*ζ - 2*(256*n)^2*y) y = D u t ζ x y := by
  have he : index u (ζ + (256*n)*y) (x - 4*(256*n)*ζ - 2*(256*n)^2*y) y =
      spinMap (↑(64*n:ℤ)) (↑(0:ℤ)) (index u ζ x y) := by
    ext <;> simp [index,spinMap] <;> ring
  rw [D_axial,D_axial,he,axial_act (dvd_mul_right (64:ℤ) n) (dvd_zero _) (mul_zero _)]

theorem D_lower (n t ζ x y : ℤ) :
    D u t (ζ - (256*n)*x) x (y + 4*(256*n)*ζ - 2*(256*n)^2*x) = D u t ζ x y := by
  have he : index u (ζ - (256*n)*x) x (y + 4*(256*n)*ζ - 2*(256*n)^2*x) =
      spinMap (↑(0:ℤ)) (↑(2048*n:ℤ)) (index u ζ x y) := by
    ext <;> simp [index,spinMap] <;> ring
  have hd : (64:ℤ) ∣ 2048*n := ⟨32*n,by ring⟩
  rw [D_axial,D_axial,he,axial_act (dvd_zero _) hd (zero_mul _)]

omit [NeZero (64*u)] in
private theorem multiplier (ho : Odd u) (a : ℤ) :
    ∃ n : ℤ, ((256*n:ℤ) : ZMod u) = a := by
  have hcop : Nat.Coprime 256 u := (Nat.coprime_two_left.mpr ho).pow_left 8
  have hu : IsUnit (256 : ZMod u) := by
    simpa using (ZMod.isUnit_iff_coprime 256 u).mpr hcop
  obtain ⟨v,hv⟩ := hu
  let b : ZMod u := ↑v⁻¹ * (a : ZMod u)
  obtain ⟨n,hn⟩ := ZMod.intCast_surjective b
  exact ⟨n,by rw [Int.cast_mul,hn]; push_cast; rw [← hv]; simp [b]⟩

theorem upper_twice (ho : Odd u) (t ζ x y : ℤ) (hy : Even y) :
    D u t (ζ+2*y) (x-8*ζ-8*y) y = D u t ζ x y := by
  obtain ⟨n,hn⟩ := multiplier ho 2
  refine Eq.trans (D_same ho t (ζ+(256*n)*y) (x-4*(256*n)*ζ-2*(256*n)^2*y) y
    _ _ _ ?_ ?_ rfl ?_) (D_upper n t ζ x y)
  · rw [Int.cast_add,Int.cast_mul,hn]; push_cast; ring
  · push_cast at hn ⊢
    rw [hn]
    ring
  · obtain ⟨b,rfl⟩ := hy
    exact ⟨b-128*n*b,by ring⟩

theorem lower_twice (ho : Odd u) (t ζ x y : ℤ) (hx : Even x) :
    D u t (ζ-2*x) x (y+8*ζ-8*x) = D u t ζ x y := by
  obtain ⟨n,hn⟩ := multiplier ho 2
  refine Eq.trans (D_same ho t (ζ-(256*n)*x) x (y+4*(256*n)*ζ-2*(256*n)^2*x)
    _ _ _ ?_ rfl ?_ ?_) (D_lower n t ζ x y)
  · rw [Int.cast_sub,Int.cast_mul,hn]; push_cast; ring
  · push_cast at hn ⊢
    rw [hn]
    ring
  · obtain ⟨b,rfl⟩ := hx
    exact ⟨128*n*b-b,by ring⟩

theorem upper_lower (ho : Odd u) (t ζ x y : ℤ) (he : (x+y) % 4=2) :
    D u t (5*ζ-3*x+y) (9*x-12*ζ-2*y) (y+4*ζ-2*x) = -D u t ζ x y := by
  obtain ⟨n,hn⟩ := multiplier ho 1
  let b := 256*n
  let Z := ζ-b*x
  let Y := y+4*b*ζ-2*b^2*x
  have eq : D u t (Z+b*Y) (x-4*b*Z-2*b^2*Y) Y = D u t ζ x y :=
    (D_upper n t Z x Y).trans (D_lower n t ζ x y)
  rw [← eq]
  apply D_flip ho
  · unfold Z Y b
    push_cast at hn ⊢
    rw [hn]
    ring
  · unfold Z Y b
    push_cast at hn ⊢
    rw [hn]
    ring
  · unfold Y b
    push_cast at hn ⊢
    rw [hn]
    ring
  · unfold Z b
    rw [show 5*ζ-3*x+y-(ζ-256*n*x+256*n*Y) =
      x+y + 4*(ζ-x+64*(n*x-n*Y)) by ring]
    omega

end
end HqqPT.Indefinite

/-! Support and changes of variables for the indefinite finite transform.
The trace coordinate is free on the dual side. At a prime of u it is
the traceless part that vanishes under the quadratic form. -/

namespace HqqPT.Indefinite
open Modular.HqqCM HqqPT.Theta
noncomputable section

variable {u : ℕ} [NeZero (64*u)] {Y : MatInt}

omit [NeZero (64*u)] in
private theorem odd_of_residue (h8 : u % 8 = 5 ∨ u % 8 = 7) : Odd u :=
  Nat.odd_iff.mpr (by omega)

variable (hs : Squarefree u) (h8 : u % 8 = 5 ∨ u % 8 = 7)
include hs h8

theorem dual_support (h : detTransform (w u) (reduce (64*u) Y) ≠ 0) :
    ∃ t ζ x y : ℤ, Y = dual t ζ x y ∧
      (if u % 8 = 7 then Odd ζ else Even ζ) ∧ (u:ℤ) ∣ 2*ζ^2 + x*y := by
  obtain ⟨t,ζ,x,y,rfl,hp⟩ := dual_shape h
  exact ⟨t,ζ,x,y,rfl,hp,D_dvd hs (odd_of_residue h8) (t := t) h⟩

/-- Nonzero nilpotent traceless part, with the scalar restored in the
last identity. This is the local statement for each integer lift. -/
theorem D_layer {p : ℕ} (hp : p.Prime) (hd : p ∣ u)
    {t ζ x y : ℤ} (h : D u t ζ x y ≠ 0) :
    reduce p (dual 0 ζ x y) ≠ 0 ∧ (reduce p (dual 0 ζ x y)).det = 0 ∧
      (reduce p (dual t ζ x y)).det = (8*(t:ZMod p))^2 := by
  have hm := Nat.mem_primeFactors.mpr ⟨hp,hd,hs.ne_zero⟩
  obtain ⟨hz,hn⟩ := D_axis hs (odd_of_residue h8) hm h
  simp only [axis,qform] at hz
  push_cast at hz
  refine ⟨?_,?_,?_⟩
  · intro he
    apply hn
    have h00 := congrArg (fun A : MatMod p => A 0 0) he
    have h01 := congrArg (fun A : MatMod p => A 0 1) he
    have h10 := congrArg (fun A : MatMod p => A 1 0) he
    simp [dual] at h00 h01 h10
    simp [axis,h00,h01,h10]
  · simp [Matrix.det_fin_two,dual]
    linear_combination -hz
  · simp [Matrix.det_fin_two,dual]
    linear_combination -hz

theorem dual_layer {p : ℕ} (hp : p.Prime) (hd : p ∣ u)
    (h : detTransform (w u) (reduce (64*u) Y) ≠ 0) :
    reduce p Y ≠ 0 ∧ (∀ a : ZMod p, reduce p Y ≠ a • (1 : MatMod p)) ∧
      (reduce p Y).trace ^ 2 = 4 * (reduce p Y).det := by
  obtain ⟨t,ζ,x,y,rfl,_⟩ := dual_shape h
  have hD : D u t ζ x y ≠ 0 := h
  obtain ⟨hn,_,he⟩ := D_layer hs h8 hp hd hD
  have hm : reduce p (dual t ζ x y) =
      (8*(t:ZMod p)) • (1 : MatMod p) + reduce p (dual 0 ζ x y) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [dual] <;> ring
  have hns (a : ZMod p) : reduce p (dual t ζ x y) ≠ a • (1 : MatMod p) := by
    intro eq
    let _ := Fact.mk hp
    have h2 := two_ne hp ((odd_of_residue h8).ne_two_of_dvd_nat hd)
    have ht := congrArg Matrix.trace eq
    simp [Matrix.trace_fin_two,dual] at ht
    have ha : 8*(t:ZMod p) = a := by
      apply mul_left_cancel₀ h2
      linear_combination ht
    rw [hm,ha] at eq
    exact hn (add_left_cancel (eq.trans (add_zero _).symm))
  refine ⟨fun e => hns 0 (by simpa using e), hns, ?_⟩
  rw [he]
  simp [Matrix.trace_fin_two,dual]
  ring

-- Keep all four transport laws on the same arithmetic interface.
omit hs h8

theorem D_t (_hs : Squarefree u) (_h8 : u % 8=5 ∨ u % 8=7)
    (t t' ζ x y : ℤ) : D u t ζ x y = D u t' ζ x y :=
  D_independent t t' ζ x y

theorem D_U2 (_hs : Squarefree u) (h8 : u % 8=5 ∨ u % 8=7)
    (t ζ x y : ℤ) (hy : Even y) :
    D u t (ζ+2*y) (x-8*ζ-8*y) y = D u t ζ x y :=
  upper_twice (odd_of_residue h8) t ζ x y hy

theorem D_V2 (_hs : Squarefree u) (h8 : u % 8=5 ∨ u % 8=7)
    (t ζ x y : ℤ) (hx : Even x) :
    D u t (ζ-2*x) x (y+8*ζ-8*x) = D u t ζ x y :=
  lower_twice (odd_of_residue h8) t ζ x y hx

theorem D_UV (_hs : Squarefree u) (h8 : u % 8=5 ∨ u % 8=7)
    (t ζ x y : ℤ) (_hx : Odd x) (_hy : Odd y) (he : (x+y) % 4=2) :
    D u t (5*ζ-3*x+y) (9*x-12*ζ-2*y) (y+4*ζ-2*x) = -D u t ζ x y :=
  upper_lower (odd_of_residue h8) t ζ x y he

end
end HqqPT.Indefinite

end

-- Twists.Orbit.Defs
section

/-! The finite sums over isolated fixed points, before parametrization. -/
namespace HqqPT.Orbit
open UpperHalfPlane Modular Modular.HqqCM HqqTwin
open scoped MatrixGroups
noncomputable section

abbrev Node := MatInt × ℍ

def Similar (N : ℕ) (q r : Node) : Prop :=
  ∃ γ : SL(2,ℤ), CM.red N γ = 1 ∧ γ • q.2 = r.2 ∧
    r.1 * (γ.val : MatInt) = (γ.val : MatInt) * q.1

def Complete (N : ℕ) (P : Node → Prop) (S : Finset Node) : Prop :=
  (∀ x ∈ S, P x) ∧ ∀ y, P y → ∃! x, x ∈ S ∧ Similar N y x

def Fixed (n : ℕ) (q : Node) : Prop :=
  q.1.det = (n:ℤ) ∧ IsIsogeny q.1 q.2 q.2 ∧ ∀ a : ℤ, q.1 ≠ a • (1 : MatInt)

def Pure (n : ℕ) (q : Node) : Prop :=
  q.1.det = (n:ℤ) ∧ IsIsogeny q.1 q.2 q.2 ∧ q.1.trace = 0

def primary (u : ℕ) (l : APt →+ ℂ) (S : Finset Node) : ℂ :=
  ∑ q ∈ S, Indefinite.w u (reduce (64*u) q.1) * l (Curve.mapPt q.2)

end
end HqqPT.Orbit

end

-- Twists.Orbit.Table
section

/-! Test table on arbitrary complete sets of representative pairs. -/
namespace HqqPT.Orbit
open UpperHalfPlane Modular Modular.HqqCM HqqTwin Theta Finset
open scoped MatrixGroups
noncomputable section

abbrev Samples := ℕ+ → Finset Node

def Full (N : ℕ) (S : Samples) : Prop :=
  ∀ n : ℕ+, Complete N (Fixed n.val) (S n)

def fixedTable (N : ℕ) (S : Samples) (l : APt →+ ℂ) : Table N :=
  fun i => ∑ q ∈ S i.1, if reduce N q.1 = i.2 then l (Curve.mapPt q.2) else 0

def secondary (u : ℕ) [NeZero (64*u)] (l : APt →+ ℂ) (S : Finset Node) : ℂ :=
  ∑ q ∈ S, detTransform (Indefinite.w u) (reduce (64*u) q.1) * l (Curve.mapPt q.2)

theorem sample_eq {N : ℕ} [NeZero N] (S : Samples) (l : APt →+ ℂ)
    (w : Weight N) (n : ℕ+) :
    sample (fixedTable N S l) w n =
      ∑ q ∈ S n, w (reduce N q.1) * l (Curve.mapPt q.2) := by
  unfold sample fixedTable
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  simp [mul_ite]

end
end HqqPT.Orbit

end

-- Twists.Pic.Restrict
section

/-! Discarding correspondences with scalar components before applying
the finite dimensional interpolation theorem. -/

namespace HqqPT.Theta
open Modular Modular.HqqCM Finset
open scoped Classical

noncomputable section

variable {N : ℕ} [NeZero N] {w : Weight N} {z : Table N}

def Supported (P : MatMod N → Prop) (w : Weight N) : Prop :=
  ∀ i : Bool, ∀ A, ¬P A → both w i A = 0

def LocalTest (P : MatMod N → Prop) (z : Table N) : Prop :=
  ∀ (s : Finset (Key N)) (c : Key N → ℤ),
    (∀ i ∈ s, P i.2) → relation (allTests N) s (fun i => (c i:ℂ)) →
    row s (fun i => (c i:ℂ)) z = 0

def cut (P : MatMod N → Prop) (z : Table N) : Table N :=
  fun i => if P i.2 then z i else 0

variable {P : MatMod N → Prop}

theorem row_cut (P : MatMod N → Prop) (s : Finset (Key N)) (a z : Table N) :
    row s a (cut P z) = row (s.filter fun i => P i.2) a z := by
  simp only [row,cut,mul_ite,mul_zero,sum_filter]

theorem relation_cut (P : MatMod N → Prop) (s : Finset (Key N)) (a : Table N) :
    relation (cut P '' allTests N) s a ↔
      relation (allTests N) (s.filter fun i => P i.2) a := by
  constructor
  · intro h x hx
    rw [← row_cut]
    exact h _ ⟨x,hx,rfl⟩
  rintro h _ ⟨x,hx,rfl⟩
  rw [row_cut]
  exact h _ hx

theorem sample_cut (h : Supported P w) (x : Table N) (i : Bool) (n : ℕ+) :
    sample (cut P x) (both w i) n = sample x (both w i) n := by
  refine sum_congr rfl fun A _ => ?_
  by_cases ha : P A
  · simp only [cut,ite_eq_left ha]
  rw [h i A ha,zero_mul,zero_mul]

theorem realizes_cut (h : Supported P w) (x : Table N) :
    realizes (cut P x) (both w) ↔ realizes x (both w) := by
  simp only [realizes,sample_cut h]

theorem form_of_test (d : Descent N) (hz : LocalTest P z) (h : Supported P w) :
    realizes z (both w) := by
  have st : stable (cut P '' allTests N) := by
    intro σ s a ha
    rw [relation_cut] at ha ⊢
    exact tests_stable d σ _ a ha
  have cert : certifies (cut P '' allTests N) (cut P z) := by
    intro s c hc
    rw [row_cut]
    exact hz _ c (fun _ hi => (mem_filter.mp hi).2) ((relation_cut ..).mp hc)
  apply (realizes_cut h z).mp
  refine realizes_of_certifies st cert _ ?_
  rintro _ ⟨x,hx,rfl⟩
  exact (realizes_cut h x).mpr (allTests_realize w x hx)

end
end HqqPT.Theta

end

-- Twists.Orbit.Graph
section

/-! The intersection statement for moving divisors on a principal
modular curve. We only require the version with finitely many graphs. -/

namespace HqqPT.Orbit
open Modular Modular.HqqCM HqqTwin Theta UpperHalfPlane
open scoped MatrixGroups Classical
noncomputable section

def OffScalar {N : ℕ} (Y : MatMod N) : Prop := ∀ a : ℤ, Y ≠ a • (1 : MatMod N)

def meet (N : ℕ) (A : MatInt) (z : ℍ) : ℤ :=
  if Curve.SameLevel N (moebiusAct A z) z then 1 else 0

def speed (A : MatInt) (z : ℍ) : ℂ :=
  (A.det:ℂ) / rowValue A 1 z ^ 2

def VanishingPullback (N : ℕ) [NeZero N] {m : ℕ}
    (A : Fin m → MatInt) (c : Fin m → ℤ) : Prop :=
  ∀ g : positive N, ∀ z : ℍ,
    (∑ i, ((c i:ℂ) * speed (A i) z) * g.val 1 (moebiusAct (A i) z)) = 0

def GraphLaw (N : ℕ) [NeZero N] : Prop :=
  ∀ {m : ℕ} (A : Fin m → MatInt) (c : Fin m → ℤ),
    (∀ i, 0 < (A i).det) → (∀ i, OffScalar (reduce N (A i))) →
    VanishingPullback N A c → ∀ l : APt →+ ℂ,
      ∃ M : ℕ, 0 < M ∧ ∀ L : ℕ, 0 < L → M ∣ L →
        ∀ Z : Fin m → Finset ℍ, (∀ i, Curve.Reps L (meet N (A i)) (Z i)) →
          (∑ i, (c i:ℂ) * ∑ z ∈ Z i, (meet N (A i) z:ℂ) * l (Curve.mapPt z)) = 0

end
end HqqPT.Orbit

end

-- Twists.Pic.Support
section

/-! Neither weight sees a scalar class. For the Fourier transform
we use nonvanishing of the traceless part modulo an odd prime of u. -/
namespace HqqPT.Pic
open Modular.HqqCM Theta Indefinite Orbit
open scoped Classical
noncomputable section
variable {u : ℕ} [NeZero (64*u)]

theorem primal_scalar_zero (a : ℤ) :
    w u (reduce (64*u) (a • (1:MatInt))) = 0 := by
  by_contra hn
  obtain ⟨t,ξ,b,c,he,hξ,-⟩ := w_support.mp hn
  have h₀ := congrArg (fun M : MatInt => M 0 0) he
  have h₁ := congrArg (fun M : MatInt => M 1 1) he
  simp [primal] at h₀ h₁
  rw [Int.odd_iff] at hξ
  omega

theorem dual_scalar_zero (hs : Squarefree u) (ho : Odd u) (hu : 1 < u) (a : ℤ) :
    detTransform (w u) (reduce (64*u) (a • (1:MatInt))) = 0 := by
  by_contra hn
  obtain ⟨t,ζ,x,y,he,-⟩ := dual_shape hn
  have hp := Nat.mem_primeFactors.mpr
    ⟨Nat.minFac_prime (by omega : u ≠ 1),Nat.minFac_dvd u,by omega⟩
  rw [he] at hn
  have hv := (D_axis hs ho hp (t := t) (ζ := ζ) (x := x) (y := y) hn).2
  have h₀ := congrArg (fun M : MatInt => M 0 0) he
  have h₁ := congrArg (fun M : MatInt => M 1 1) he
  have h₂ := congrArg (fun M : MatInt => M 0 1) he
  have h₃ := congrArg (fun M : MatInt => M 1 0) he
  simp [Indefinite.dual] at h₀ h₁ h₂ h₃
  apply hv
  rw [show ζ = 0 by omega,show x = 0 by omega,show y = 0 by omega]
  simp [axis]

theorem supported (hs : Squarefree u) (hu : u % 8 = 5 ∨ u % 8 = 7) :
    Supported OffScalar (w u) := by
  intro i A h
  unfold OffScalar at h
  push Not at h
  obtain ⟨a,rfl⟩ := h
  have eq : a • (1 : MatMod (64*u)) = reduce (64*u) (a • (1:MatInt)) := by
    rw [map_zsmul,map_one]
  rw [eq]
  cases i
  · exact primal_scalar_zero _
  exact dual_scalar_zero hs (Nat.odd_iff.mpr (by omega)) (by omega) _

end
end HqqPT.Pic

end
