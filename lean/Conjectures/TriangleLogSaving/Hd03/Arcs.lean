import Conjectures.TriangleLogSaving.Hd03.Spectral
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.LinearCombination

-- ArcClose
section
open Finset
open scoped Classical
noncomputable section
namespace HD03.Arc

open scoped ComplexConjugate

variable {P : ℕ} [Fact P.Prime]

variable {X R B : ℕ} {i : ZMod P}

/-- A long almost-return and a pair of close almost-returns force a short denominator. -/
theorem force_major (hX : 0 < X) (hR : 0 < R) (hr : R ≤ X)
    (hb : R^3 ≤ B) (hp : 32*X^3 ≤ P)
    {a b d : ℕ} (ha : Close X R i a) (hc : Close X R i b) (hd : Close X R i d)
    (hab : a < b) (hg : b - a ≤ R) (hdx : X ≤ d*R) (hu : d ≤ 4*X) :
    Major B i := by
  obtain ⟨z,hz,hzi⟩ := hd
  obtain ⟨u,hu',hui⟩ := ha
  obtain ⟨v,hv,hvi⟩ := hc
  let h := b-a
  let t := v-u
  have h0 : 1 ≤ h := by unfold h; omega
  have ht : |t| ≤ 2*((X:ℤ)*R) := by unfold t; rw [abs_le]; rw [abs_le] at hv hu'; omega
  have hti : (t:ZMod P) = (h:ZMod P)*i := by
    rw [show t = v-u from rfl,Int.cast_sub,hvi,hui,← sub_mul,← Nat.cast_sub hab.le]
  have he : (d:ℤ)*t = h*z := by
    have hcast : (((d:ℤ)*t-h*z:ℤ):ZMod P) = 0 := by
      push_cast
      rw [hti,hzi]
      ring
    apply sub_eq_zero.mp
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast)
    have hl : |(d:ℤ)*t - h*z| ≤ 9*(X:ℤ)^3 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul,abs_mul,Int.abs_natCast,Int.abs_natCast]
      have h1 : (d:ℤ) ≤ 4*X := by exact_mod_cast hu
      have h2 : (h:ℤ) ≤ X := by exact_mod_cast (hg.trans hr)
      have hx : (X:ℤ)*R ≤ (X:ℤ)*X := by gcongr
      have h3 := mul_le_mul h1 (ht.trans (mul_le_mul_of_nonneg_left hx (by decide)))
        (abs_nonneg t) (by positivity)
      have h4 := mul_le_mul h2 (hz.trans hx) (abs_nonneg z) (by positivity)
      linarith
    have hlt : 9*(X:ℤ)^3 < P := by
      have h1 : 32*(X:ℤ)^3 ≤ P := by exact_mod_cast hp
      linarith [show (0:ℤ) < (X:ℤ)^3 by positivity]
    have hlim := hl.trans_lt hlt
    rw [abs_lt] at hlim
    omega
  have hB : R ≤ B := (Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) _).trans hb
  refine ⟨h,h0,hg.trans hB,t,?_,hti⟩
  have he' := congrArg abs he
  rw [abs_mul,abs_mul,Int.abs_natCast,Int.abs_natCast] at he'
  apply (mul_le_mul_iff_of_pos_left (show (0:ℤ) < X by positivity)).mp
  calc
    _ ≤ ((d:ℤ)*R)*|t| := mul_le_mul_of_nonneg_right (by exact_mod_cast hdx) (abs_nonneg _)
    _ = (d*|t| : ℤ)*R := by ring
    _ = (h*|z| : ℤ)*R := by rw [he']
    _ ≤ ((R:ℤ)*((X:ℤ)*R))*R := by gcongr
    _ = (X:ℤ)*R^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hb) (by positivity)

def hits (X R : ℕ) (i : ZMod P) := (Icc 1 (4*X)).filter (Close X R i)

theorem hits_bound (hX : 0 < X) (hR : 0 < R) (hr : R ≤ X)
    (hb : R^3 ≤ B) (hp : 32*X^3 ≤ P) (hn : ¬ Major B i) :
    (hits X R i).card * R ≤ 5*X := by
  let S := hits X R i
  by_cases h : ∃ d ∈ S, X ≤ d*R
  · obtain ⟨d,hd,hd'⟩ := h
    have step (a) (ha : a ∈ S) (b) (hc : b ∈ S) (he : a/R = b/R) : ¬a < b := by
      intro ha'
      have h₁ := (Nat.div_mul_le_self a R)
      rw [he] at h₁
      have h₂ := Nat.mod_add_div' b R
      have h₃ := Nat.mod_lt b hR
      exact hn (force_major hX hR hr hb hp (mem_filter.mp ha).2 (mem_filter.mp hc).2
        (mem_filter.mp hd).2 ha' (by omega) hd' (mem_Icc.mp (mem_filter.mp hd).1).2)
    have hi : S.card ≤ (range (4*X/R+1)).card := by
      apply card_le_card_of_injOn (fun a : ℕ => a/R)
      · intro a ha
        exact mem_range.mpr (Nat.lt_succ_of_le
          (Nat.div_le_div_right (mem_Icc.mp (mem_filter.mp ha).1).2))
      · exact fun a ha b hc he => le_antisymm (le_of_not_gt (step b hc a ha he.symm))
          (le_of_not_gt (step a ha b hc he))
    rw [card_range] at hi
    refine (Nat.mul_le_mul_right R hi).trans ?_
    rw [add_mul,one_mul]
    have := Nat.div_mul_le_self (4*X) R
    omega
  · push Not at h
    have hs : S ⊆ Icc 1 (X/R) := fun a ha => mem_Icc.mpr
      ⟨(mem_Icc.mp (mem_filter.mp ha).1).1,(Nat.le_div_iff_mul_le hR).mpr (h a ha).le⟩
    have hl := card_le_card hs
    rw [Nat.card_Icc,Nat.add_sub_cancel] at hl
    exact (Nat.mul_le_mul_right _ hl).trans ((Nat.div_mul_le_self _ _).trans (by omega))

end HD03.Arc
end
end

-- ArcMajor
section
open Finset
open scoped Classical
noncomputable section
namespace HD03.Arc

open scoped ComplexConjugate

variable {P : ℕ} [Fact P.Prime]

variable {X R B : ℕ} {i : ZMod P}

def major (P B : ℕ) [Fact P.Prime] : Finset (ZMod P) := univ.filter (Major B)

theorem major_count (hb : 0 < B) (hp : B < P) : (major P B).card ≤ 3*B^2 := by
  let T := Icc 1 B ×ˢ Icc (-(B:ℤ)) (B:ℤ)
  let φ := fun a : ℕ × ℤ => (a.2 : ZMod P)/(a.1 : ZMod P)
  have hs : major P B ⊆ T.image φ := by
    intro i hi
    obtain ⟨k,hk,hb',r,hr,he⟩ := (mem_filter.mp hi).2
    have hn : (k:ZMod P) ≠ 0 := by
      intro h
      have := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt (hb'.trans_lt hp),ZMod.val_zero] at this
      omega
    exact mem_image.mpr ⟨(k,r), mem_product.mpr
      ⟨mem_Icc.mpr ⟨hk,hb'⟩,mem_Icc.mpr (abs_le.mp hr)⟩,
      (div_eq_iff hn).mpr (he.trans (mul_comm _ _))⟩
  refine (card_le_card hs).trans (card_image_le.trans ?_)
  have hi : (Icc (-(B:ℤ)) (B:ℤ)).card ≤ 3*B := by rw [Int.card_Icc]; omega
  unfold T
  rw [card_product,Nat.card_Icc,Nat.add_sub_cancel]
  exact (Nat.mul_le_mul_left _ hi).trans_eq (by ring)

theorem variation {k p M a b : ℕ} {t : ℤ} {x D : ℝ}
    (hk : 1 ≤ k) (ht : |t| ≤ (B:ℤ)) (he : (t:ZMod P) = (k:ZMod P)*i)
    (hm : 0 < M) (_hd : 0 ≤ D) (hscale : (p:ℝ)*D ≤ P)
    (ha : x ≤ a) (ha' : (a:ℝ) ≤ x+4*D/M)
    (hb : x ≤ b) (hb' : (b:ℝ) ≤ x+4*D/M)
    (hr : (a : ZMod k) = (b : ZMod k)) :
    ‖wave i (p*a) - wave i (p*b)‖ ≤ 32*(B:ℝ)/M := by
  obtain ⟨z,hz⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (b:ℤ) (a:ℤ) k).mp
    (by push_cast; exact hr.symm)
  have hz' : (a:ℝ) - b = k*(z:ℝ) := by exact_mod_cast hz
  have hz0 : |(z:ℝ)| ≤ 4*D/M := by
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    refine (le_mul_of_one_le_left (abs_nonneg _) hk').trans ?_
    rw [← abs_of_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k),← abs_mul,← hz',abs_le]
    constructor <;> linarith
  have hℂ : wave i (p*a) =
      ZMod.stdAddChar ((p*z*t:ℤ):ZMod P) * wave i (p*b) := by
    have hc := congrArg (fun u : ℤ => (u:ZMod P)) hz
    push_cast at hc
    rw [wave,wave,← AddChar.map_add_eq_mul]
    push_cast
    rw [he]
    congr 1
    linear_combination ((p:ZMod P)*i)*hc
  have hP : (0:ℝ) < P := by exact_mod_cast (Fact.out : P.Prime).pos
  rw [hℂ,← sub_one_mul,norm_mul,wave_unit,mul_one]
  refine (chord_upper (P := P) (p*z*t)).trans ?_
  push_cast
  rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),div_le_iff₀ hP]
  have ht' : |(t:ℝ)| ≤ B := by exact_mod_cast ht
  calc
    _ ≤ 8*((p:ℝ)*(4*D/M)*B) := by gcongr
    _ = (32*(B:ℝ)/M)*((p:ℝ)*D) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hscale (by positivity)

theorem local_match {k p M : ℕ} {t : ℤ} {D : ℝ}
    (hk : 1 ≤ k) (ht : |t| ≤ (B:ℤ)) (he : (t:ZMod P) = (k:ZMod P)*i)
    (hm : 0 < M) (hd : 0 ≤ D) (hscale : (p:ℝ)*D ≤ P) (S : Finset ℕ) (x : ℝ) :
    ∃ f : ZMod k → ℂ, ∀ a ∈ S, x ≤ (a:ℝ) → (a:ℝ) ≤ x+4*D/M →
      ‖wave i (p*a) - f (a:ZMod k)‖ ≤ 32*(B:ℝ)/M := by
  let good := fun r : ZMod k => fun a : ℕ => x ≤ (a:ℝ) ∧ (a:ℝ) ≤ x+4*D/M ∧ (a:ZMod k) = r
  let sel := fun r => if h : ∃ a, good r a then h.choose else 0
  refine ⟨fun r => wave i (p*sel r), fun a _ ha ha' => ?_⟩
  have hh : ∃ b, good (a:ZMod k) b := ⟨a,ha,ha',rfl⟩
  have hu : good (a:ZMod k) (sel (a:ZMod k)) := by
    simp only [sel,dite_eq_left hh]
    exact hh.choose_spec
  exact variation hk ht he hm hd hscale ha ha' hu.1 hu.2.1 hu.2.2.symm

end HD03.Arc
end
end

-- ArcPieces
section
open Finset
open scoped Classical
noncomputable section
namespace HD03.Arc

open scoped ComplexConjugate

variable {P : ℕ} [Fact P.Prime]

variable {α β ν : Type} {S : Finset α} {U : Finset β} {T : Finset ℕ} {V : Finset ν}
    {b : α → ℕ} {d : β → ℕ} {w : α → ℝ} {g : β → ℝ} {k : α → ν}

theorem crude (hu : ∀ x ∈ S, b x < P) (hi : Set.InjOn b ↑S)
    (h : ∀ x ∈ S, |w x| ≤ 1) :
    ∑ i : ZMod P, ‖amp S b w i‖^2 ≤ (P:ℝ)^2 := by
  have hn : S.card ≤ P := (card_le_card_of_injOn b
    (show (S : Set α).MapsTo b ↑(range P) from fun x hx => mem_range.mpr (hu x hx)) hi).trans
    (card_range _).le
  rw [parseval S b w hi hu,sq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    _ ≤ ∑ _x ∈ S, (1:ℝ) := by
      refine sum_le_sum fun x hx => ?_
      have hh := pow_le_pow_left₀ (abs_nonneg _) (h x hx) 2
      rwa [sq_abs,one_pow] at hh
    _ ≤ _ := by simp [hn]

theorem amp_neg (v : ℕ → ℝ) (hv : ∀ n ∈ T, |v n| ≤ 1)
    (ht : ∀ n ∈ T, n < P) :
    ∑ i : ZMod P, ‖amp T id v (-i)‖^2 ≤ (P:ℝ)^2 := by
  have hh := Equiv.sum_comp (Equiv.neg (ZMod P)) (fun i => ‖amp T id v i‖^2)
  exact hh.le.trans (crude (b := id) ht Function.injective_id.injOn hv)

variable {v : ℕ → ν → ℝ}

theorem minor_sum {D H E : ℝ} {h : ν → ℝ} {I : Finset (ZMod P)}
    (hD : 0 ≤ D) (he : 0 ≤ E) (hde : (P:ℝ)^2 * (D*H) ≤ E^2)
    (hh : ∀ j ∈ V, 0 < h j) (hH : ∑ j ∈ V, (h j)⁻¹ ≤ H)
    (hv : ∀ n ∈ T, ∀ j ∈ V, |v n j| ≤ 1)
    (ht : ∀ n ∈ T, n < P)
    (hf : ∀ i ∈ I, ∑ j ∈ V, h j * ‖amp (fibre S k j) b w i‖^2 ≤ D)
    (hl : ∑ i : ZMod P, ‖amp U d g i‖^2 ≤ (P:ℝ)^2) :
    (∑ i ∈ I, ∑ j ∈ V, ‖amp (fibre S k j) b w i * amp U d g i *
       amp T id (fun n => v n j) (-i)‖) ≤ (P:ℝ)*E := by
  have hs (F : ZMod P → ℂ) : ∑ i ∈ I, ‖F i‖^2 ≤ ∑ i, ‖F i‖^2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hg (j) (hj : j ∈ V) :
      ∑ i ∈ I, ‖amp T id (fun n => v n j) (-i)‖^2 ≤ (P:ℝ)^2 :=
    (hs (fun i => amp T id (fun n => v n j) (-i))).trans
      (amp_neg _ (fun n hn => hv n hn j hj) ht)
  have ho := off_bound (F := fun i j => amp (fibre S k j) b w i)
    (G := fun i j => amp T id (fun n => v n j) (-i))
    hD (sq_nonneg _) hh hH hf hg ((hs (amp U d g)).trans hl)
  apply le_of_sq_le_sq _ (by positivity)
  refine ho.trans ?_
  rw [mul_pow, sq ((P:ℝ)^2), mul_assoc]
  exact mul_le_mul_of_nonneg_left hde (sq_nonneg _)

theorem major_sum {C : ℝ} {I : Finset (ZMod P)}
    (hw : ∀ x ∈ S, |w x| ≤ 1) (hs : S.card ≤ P)
    (hv : ∀ n ∈ T, ∀ j ∈ V, |v n j| ≤ 1)
    (ht : ∀ n ∈ T, n < P) (hk : ∀ x ∈ S, k x ∈ V)
    (hl : ∀ i ∈ I, ‖amp U d g i‖ ≤ C) (b : α → ℕ) :
    (∑ i ∈ I, ∑ j ∈ V, ‖amp (fibre S k j) b w i * amp U d g i *
      amp T id (fun n => v n j) (-i)‖) ≤ I.card*((P:ℝ)*C*P) := by
  have ht' : T.card ≤ P :=
    (card_le_card (show T ⊆ range P from fun n hn => mem_range.mpr (ht n hn))).trans (card_range _).le
  have hh (i : ZMod P) (_hi : i ∈ I) : ∑ j ∈ V, ‖amp (fibre S k j) b w i‖ ≤ (P:ℝ) := by
    have hm : (S : Set α).MapsTo k ↑V := hk
    have h1 : ∑ j ∈ V, ((fibre S k j).card:ℝ) ≤ P := by
      exact_mod_cast ((card_eq_sum_card_fiberwise hm).ge.trans hs)
    exact (sum_le_sum (fun j _ => amp_bound (S:=fibre S k j)
      (fun x hx => hw x (mem_filter.mp hx).1) i)).trans h1
  refine on_bound (F := fun i j => amp (fibre S k j) b w i)
    (G := fun i j => amp T id (fun n => v n j) (-i))
    (by positivity) hh (fun i _ j hj => ?_) hl
  exact (amp_bound (S:=T) (fun n hn => hv n hn j hj) (-i)).trans
    (Nat.cast_le.mpr ht')

variable {α β ν : Type} {S : Finset α} {U : Finset β} {T : Finset ℕ} {V : Finset ν}
    {b : α → ℕ} {d : β → ℕ} {w : α → ℝ} {g : β → ℝ} {k : α → ν}

theorem mixing {B : ℕ} {D H E C : ℝ} {h : ν → ℝ} {v : ℕ → ν → ℝ}
    (hB : 0 < B) (hBP : B < P)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (he : 0 ≤ E)
    (hde : (P:ℝ)^2 * (D*H) ≤ E^2) (hce : 3*(B:ℝ)^2*P*C ≤ E)
    (hh : ∀ j ∈ V, 0 < h j) (hH : ∑ j ∈ V, (h j)⁻¹ ≤ H)
    (hw : ∀ x ∈ S, |w x| ≤ 1) (hs : S.card ≤ P)
    (hg : ∀ x ∈ U, |g x| ≤ 1) (hi : Set.InjOn d ↑U)
    (hu : ∀ y ∈ U, d y < P)
    (hb : ∀ x ∈ S, ∀ y ∈ U, b x+d y < P) (ht : ∀ n ∈ T, n < P)
    (hk : ∀ x ∈ S, k x ∈ V) (hv : ∀ n ∈ T, ∀ j ∈ V, |v n j| ≤ 1)
    (hf : ∀ i : ZMod P, ¬ Major B i → ∑ j ∈ V, h j * ‖amp (fibre S k j) b w i‖^2 ≤ D)
    (hl : ∀ i : ZMod P, Major B i → ‖amp U d g i‖ ≤ C) :
    |trilinear S U T b d w g k v| ≤ 2*E := by
  let J := univ.filter fun i : ZMod P => ¬Major B i
  let z (i : ZMod P) (j : ν) := amp (fibre S k j) b w i * amp U d g i *
    amp T id (fun n => v n j) (-i)
  have mo : (∑ i ∈ J, ∑ j ∈ V, ‖z i j‖) ≤ (P:ℝ)*E :=
    minor_sum (I:=J) hD he hde hh hH hv ht (fun i h => hf i (mem_filter.mp h).2)
      (crude hu hi hg)
  have ma : (∑ i ∈ major P B, ∑ j ∈ V, ‖z i j‖) ≤ (P:ℝ)*E := by
    refine (major_sum (I:=major P B) hw hs hv ht hk
      (fun i h => hl i (mem_filter.mp h).2) b).trans ?_
    have hh' : ((major P B).card:ℝ) ≤ 3*(B:ℝ)^2 := by exact_mod_cast major_count hB hBP
    refine (mul_le_mul_of_nonneg_right hh' (show 0 ≤ (P:ℝ)*C*P by positivity)).trans ?_
    linarith [mul_le_mul_of_nonneg_left hce (Nat.cast_nonneg P)]
  have hp : (0:ℝ) < P := by exact_mod_cast (Fact.out : P.Prime).pos
  apply (mul_le_mul_iff_of_pos_left hp).mp
  have ht' : ‖∑ i : ZMod P, ∑ j ∈ V, z i j‖ =
      (P:ℝ)*|trilinear S U T b d w g k v| := by
    unfold z
    rw [transfer hb ht hk w g v,norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs]
  rw [← ht']
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun i _ => norm_sum_le V (z i))).trans ?_)
  rw [← sum_filter_add_sum_filter_not univ (Major B)]
  exact (add_le_add ma mo).trans_eq (by ring)

end HD03.Arc
end
end
