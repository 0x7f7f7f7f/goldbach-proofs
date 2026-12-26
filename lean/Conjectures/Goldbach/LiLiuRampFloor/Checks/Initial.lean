import Conjectures.Goldbach.LiLiuRampFloor.Reflection
import Conjectures.Goldbach.GmUnsmoothPsiAp
import Conjectures.Goldbach.LiLiuRampFloor.Checks.Digits

section

open Finset Conjectures.Goldbach.GmUnsmoothPsiApAux
namespace CentralRamp.Finite
noncomputable section

def scale : ℤ := 1000000
def lo (x : ℕ) : ℤ := logLo x
def hi (x : ℕ) : ℤ := logHi x

def mods (X K : ℕ) : Finset ℕ :=
  (Icc 1 K).filter (fun d => d.Coprime X ∧ d^3 ≤ X)

def thetaZ (X d : ℕ) (f : ℕ → ℤ) : ℤ :=
  ∑ p ∈ (window X).filter (fun p => Nat.ModEq d p X), f p

def rowPos (X d : ℕ) : ℤ := thetaZ X d lo * (lo X - 3 * hi d)
def rowMax (X d : ℕ) : ℤ := thetaZ X d hi * (hi X - 3 * lo d)

def lower (X d : ℕ) : ℤ :=
  if ArithmeticFunction.moebius d = 1 then rowPos X d
  else if ArithmeticFunction.moebius d = -1 then -rowMax X d else 0

def upper (X d : ℕ) : ℤ :=
  if ArithmeticFunction.moebius d = 1 then rowMax X d
  else if ArithmeticFunction.moebius d = -1 then -rowPos X d else 0

def floorTest (X K : ℕ) := (X:ℤ) * scale^2 ≤ ∑ d ∈ mods X K, lower X d
instance (X K : ℕ) : Decidable (floorTest X K) := by unfold floorTest; infer_instance
theorem scale_pos : (0:ℝ) < scale := by norm_num [scale]

theorem log_bounds {x : ℕ} (h : 1 ≤ x) :
    (lo x:ℝ) ≤ (scale:ℝ) * Real.log x ∧ (scale:ℝ) * Real.log x ≤ (hi x:ℝ) := by
  obtain ⟨a,b⟩ := logLo_le_log_le_logHi h
  simp only [lo,hi,scale,Int.cast_natCast,Int.cast_ofNat]
  constructor <;> linarith

theorem mods_eq {X K : ℕ} (hk : X < (K+1)^3) : mods X K = moduli X := by
  ext d
  simp only [mods,moduli,mem_filter,mem_Icc,root_cut]
  constructor
  · rintro ⟨⟨h,_⟩,hc,hd⟩
    exact ⟨⟨h,hd⟩,hc⟩
  · rintro ⟨⟨h,hd⟩,hc⟩
    refine ⟨⟨h,?_⟩,hc,hd⟩
    by_contra! hg
    exact hk.not_ge ((Nat.pow_le_pow_left hg 3).trans hd)

theorem theta_bounds (X d : ℕ) :
    (thetaZ X d lo:ℝ) ≤ scale * theta X d ∧ scale * theta X d ≤ (thetaZ X d hi:ℝ) := by
  simp only [thetaZ,theta,Int.cast_sum,mul_sum]
  constructor
  · exact sum_le_sum fun p hp => (log_bounds (mem_filter.mp (mem_filter.mp hp).1).2.one_le).1
  · exact sum_le_sum fun p hp => (log_bounds (mem_filter.mp (mem_filter.mp hp).1).2.one_le).2

theorem unsigned {X d : ℕ} (hX : 128 ≤ X) (hd : d ∈ moduli X) :
    (rowPos X d:ℝ) ≤ 3*(scale:ℝ)^2 * ((Real.log X / 3 - Real.log d) * theta X d) ∧
    3*(scale:ℝ)^2 * ((Real.log X / 3 - Real.log d) * theta X d) ≤ (rowMax X d:ℝ) := by
  obtain ⟨hd1,hd3⟩ := mem_Icc.mp (mem_filter.mp hd).1
  have hd3' : (d:ℝ)^3 ≤ (X:ℝ) := by exact_mod_cast (root_cut X d).mp hd3
  have hl := Real.log_le_log (by positivity : 0 < (d:ℝ)^3) hd3'
  rw [Real.log_pow] at hl
  push_cast at hl
  have hnn : 0 ≤ (scale:ℝ) * (Real.log X - 3 * Real.log d) :=
    mul_nonneg scale_pos.le (by linarith)
  obtain ⟨ta,tb⟩ := theta_bounds X d
  have tp : 0 ≤ (thetaZ X d lo:ℝ) := by
    simp only [thetaZ,lo,Int.cast_sum,Int.cast_natCast]
    exact sum_nonneg fun _ _ => Nat.cast_nonneg _
  obtain ⟨xl,xh⟩ := log_bounds (show 1 ≤ X by omega)
  obtain ⟨dl,dh⟩ := log_bounds hd1
  have r1 : (lo X:ℝ) - 3*hi d ≤ (scale:ℝ) * (Real.log X - 3 * Real.log d) := by linarith
  have r2 : (scale:ℝ) * (Real.log X - 3 * Real.log d) ≤ (hi X:ℝ) - 3*lo d := by linarith
  rw [show 3*(scale:ℝ)^2 * ((Real.log X / 3 - Real.log d) * theta X d) =
      ((scale:ℝ) * theta X d) * ((scale:ℝ) * (Real.log X - 3 * Real.log d)) by ring]
  simp only [rowPos,rowMax,Int.cast_mul,Int.cast_sub,Int.cast_ofNat]
  exact ⟨(mul_le_mul_of_nonneg_left r1 tp).trans (mul_le_mul_of_nonneg_right ta hnn),
    (mul_le_mul_of_nonneg_right tb hnn).trans
      (mul_le_mul_of_nonneg_left r2 (tp.trans (ta.trans tb)))⟩

theorem row_bounds {X d : ℕ} (hX : 128 ≤ X) (hd : d ∈ moduli X) :
    (lower X d:ℝ) ≤ 3*(scale:ℝ)^2 * (weight X d * theta X d) ∧
    3*(scale:ℝ)^2 * (weight X d * theta X d) ≤ (upper X d:ℝ) := by
  have h := unsigned hX hd
  rcases ArithmeticFunction.moebius_eq_or d with hμ | hμ | hμ
  · simp [weight,lower,upper,hμ]
  · simpa [weight,lower,upper,hμ] using h
  · simp [weight,lower,upper,hμ]
    constructor <;> linarith [h.1,h.2]

theorem total_bounds {X K : ℕ} (hX : 128 ≤ X) (hk : X < (K+1)^3) :
    ((∑ d ∈ mods X K, lower X d):ℝ) ≤ 3*(scale:ℝ)^2 * total X (short X) ∧
    3*(scale:ℝ)^2 * total X (short X) ≤ ((∑ d ∈ mods X K, upper X d):ℝ) := by
  rw [mods_eq hk,exchange hX,mul_sum]
  exact ⟨sum_le_sum fun _ hd => (row_bounds hX hd).1,
    sum_le_sum fun _ hd => (row_bounds hX hd).2⟩

theorem floor_sound {X K : ℕ} (hX : 128 ≤ X) (hk : X < (K+1)^3) (test : floorTest X K) :
    (1/3:ℝ)*X ≤ total X (short X) := by
  have ht : (X:ℝ)*(scale:ℝ)^2 ≤ ((∑ d ∈ mods X K, lower X d):ℝ) := by
    unfold floorTest at test
    exact_mod_cast test
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos scale_pos)
  linarith only [ht,(total_bounds hX hk).1]

end
end CentralRamp.Finite

end

section

/-! The reduction path for closed checks consists of natural numbers only.
All endpoints in the public checker are actual X values, not half-indices. -/

open Finset Conjectures.Goldbach.GmUnsmoothPsiApAux

namespace CentralRamp.Kernel

noncomputable section

def winStart (X : ℕ) := (X + 2) / 3
def winStop (X : ℕ) := 2 * X / 3 + 1

/-- A common lower bound for the d=1 row. -/
def credit (R L U : ℕ) : ℕ :=
  segment R 1 logLo (winStart U) (winStop L) * logLo L

/-- Polynomial of upper weights on the outer window. -/
def bank (R B L U : ℕ) : ℕ :=
  segment R B logHi (winStart L) (winStop U)

/-- Charge every possible negative modulus, even if only some X use it. -/
def debit (B z U d : ℕ) : ℕ :=
  if d^3 ≤ U then bucketMax B z d * (logHi U - 3 * logLo d) else 0

def valid (R B L U : ℕ) (D : Finset ℕ) : Prop :=
  128 ≤ L ∧ R < winStart L ∧ winStop U ≤ (R + 1)^2 ∧ winStart U ≤ winStop L ∧
  bank R 1 L U + 1 < B ∧
  U * 1000000^2 + (∑ d ∈ D, debit B (bank R B L U) U d) ≤ credit R L U

instance (R B L U : ℕ) (D : Finset ℕ) : Decidable (valid R B L U D) := by
  unfold valid
  infer_instance

/-- Check blocks [L,U], [U+2,V], ... . Even endpoints certify the gaps. -/
def batch (R B : ℕ) (D : Finset ℕ) (last L : ℕ) : List ℕ → Bool
  | [] => decide (last < L)
  | U :: rest => decide (U % 2 = 0 ∧ valid R B L U D) && batch R B D last (U+2) rest

def covers (K : ℕ) (D : Finset ℕ) : Prop :=
  ∀ d ∈ Icc 2 K, d % 2 = 1 → d ∉ D → ArithmeticFunction.moebius d ≠ -1

instance (K : ℕ) (D : Finset ℕ) : Decidable (covers K D) := by
  unfold covers
  infer_instance

def radix : ℕ := 1099511627776

def negatives : Finset ℕ := {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43}

end
end CentralRamp.Kernel

end

section

/-!
A certificate for a whole interval of even targets. Use the intersection
of the windows for d=1, and the union for every negative Möbius row.
All other rows have nonnegative contribution, including at d^3 = X.
-/

open Finset Conjectures.Goldbach.GmUnsmoothPsiApAux

namespace CentralRamp.Kernel

noncomputable section

def S : ℝ := 1000000

theorem S_pos : 0 < S := by norm_num [S]

theorem bounds {x : ℕ} (hx : 1 ≤ x) :
    (logLo x : ℝ) ≤ S * Real.log x ∧ S * Real.log x ≤ (logHi x : ℝ) := by
  obtain ⟨hl, hu⟩ := logLo_le_log_le_logHi hx
  unfold S
  constructor <;> linarith

def unsignedRow (X d : ℕ) : ℝ :=
  (S * theta X d) * (S * (Real.log X - 3 * Real.log d))

def signedRow (X d : ℕ) : ℝ :=
  (ArithmeticFunction.moebius d : ℝ) * unsignedRow X d

theorem scaled_sum {X : ℕ} (hx : 128 ≤ X) :
    (∑ d ∈ moduli X, signedRow X d) = 3 * S^2 * total X (short X) := by
  rw [exchange hx, mul_sum]
  refine sum_congr rfl fun d _ => ?_
  unfold signedRow unsignedRow weight
  ring

theorem theta_nonneg (X d : ℕ) : 0 ≤ theta X d := by
  unfold theta
  refine sum_nonneg fun p hp => Real.log_nonneg ?_
  exact_mod_cast (mem_filter.mp (mem_filter.mp hp).1).2.one_le

theorem factor_nonneg {X d : ℕ} (hd : d ∈ moduli X) :
    0 ≤ S * (Real.log X - 3 * Real.log d) := by
  obtain ⟨hd1, hd3⟩ := mem_Icc.mp (mem_filter.mp hd).1
  have hcube : (d : ℝ)^3 ≤ (X : ℝ) := by exact_mod_cast (root_cut X d).mp hd3
  have h := Real.log_le_log (by positivity : 0 < (d : ℝ)^3) hcube
  rw [Real.log_pow] at h
  push_cast at h
  exact mul_nonneg S_pos.le (sub_nonneg.mpr h)

theorem signed_nonneg {X d : ℕ} (hd : d ∈ moduli X)
    (hμ : ArithmeticFunction.moebius d ≠ -1) : 0 ≤ signedRow X d := by
  have h : 0 ≤ unsignedRow X d :=
    mul_nonneg (mul_nonneg S_pos.le (theta_nonneg X d)) (factor_nonneg hd)
  rcases ArithmeticFunction.moebius_eq_or d with h0 | h1 | hn
  · simp [signedRow, h0]
  · simpa only [signedRow, h1, Int.cast_one, one_mul] using h
  · exact (hμ hn).elim

theorem winStart_mono {L U : ℕ} (h : L ≤ U) : winStart L ≤ winStart U := by
  unfold winStart
  omega

theorem winStop_mono {L U : ℕ} (h : L ≤ U) : winStop L ≤ winStop U := by
  unfold winStop
  omega

theorem inner_sub {L X U : ℕ} (hl : L ≤ X) (hu : X ≤ U) :
    primesIn (winStart U) (winStop L) ⊆ (window X).filter (fun p => Nat.ModEq 1 p X) := by
  intro p hp
  obtain ⟨ht, hprime⟩ := mem_filter.mp hp
  obtain ⟨ha, hb⟩ := mem_Ico.mp ht
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ?_, hprime⟩, Nat.modEq_one⟩
  unfold winStart at ha
  unfold winStop at hb
  omega

theorem outer_sub {L X U : ℕ} (hl : L ≤ X) (hu : X ≤ U) (d : ℕ) :
    (window X).filter (fun p => Nat.ModEq d p X) ⊆
      (primesIn (winStart L) (winStop U)).filter (fun p => Nat.ModEq d p X) := by
  intro p hp
  obtain ⟨hp', he⟩ := mem_filter.mp hp
  obtain ⟨ht, hprime⟩ := mem_filter.mp hp'
  obtain ⟨ha, hb⟩ := mem_Icc.mp ht
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ?_, hprime⟩, he⟩
  unfold winStart winStop
  omega

theorem credit_bound {R B L X U : ℕ} {D : Finset ℕ}
    (v : valid R B L U D) (hl : L ≤ X) (hu : X ≤ U) :
    (credit R L U : ℝ) ≤ signedRow X 1 := by
  obtain ⟨hL, hr, hb, hab, _, _⟩ := v
  have hLU := hl.trans hu
  have ha : 2 ≤ winStart L := by unfold winStart; omega
  have hs := segment_one R logLo (ha.trans (winStart_mono hLU))
    (hr.trans_le (winStart_mono hLU)) ((winStop_mono hLU).trans hb) hab
  have ht : ((∑ p ∈ primesIn (winStart U) (winStop L), logLo p : ℕ) : ℝ) ≤ S * theta X 1 := by
    rw [Nat.cast_sum, theta, mul_sum]
    calc
      _ ≤ ∑ p ∈ (window X).filter (fun p => Nat.ModEq 1 p X), (logLo p : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (inner_sub hl hu) fun _ _ _ => Nat.cast_nonneg _
      _ ≤ _ := sum_le_sum fun _ hp => (bounds (mem_filter.mp (mem_filter.mp hp).1).2.one_le).1
  have hw : (logLo L : ℝ) ≤ S * Real.log X :=
    (bounds (show 1 ≤ L by omega)).1.trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < L)) (Nat.cast_le.mpr hl)) S_pos.le)
  rw [credit, hs, Nat.cast_mul, signedRow, ArithmeticFunction.moebius_apply_one,
    Int.cast_one, one_mul, unsignedRow, Nat.cast_one, Real.log_one, mul_zero, sub_zero]
  exact mul_le_mul ht hw (Nat.cast_nonneg _) (mul_nonneg S_pos.le (theta_nonneg X 1))

theorem theta_bound {R B L X U d : ℕ} {D : Finset ℕ}
    (v : valid R B L U D) (hl : L ≤ X) (hu : X ≤ U) (hd : 1 ≤ d) :
    S * theta X d ≤ (bucketMax B (bank R B L U) d : ℝ) := by
  obtain ⟨hL, hr, hb, hab, hm, _⟩ := v
  have hLU := hl.trans hu
  have ha : 2 ≤ winStart L := by unfold winStart; omega
  have hab' := (winStart_mono hLU).trans (hab.trans (winStop_mono hLU))
  rw [bank, segment_one R logHi ha hr hb hab'] at hm
  rw [bank, segment_eq R B logHi ha hr hb hab', theta, mul_sum]
  calc
    _ ≤ ∑ p ∈ (window X).filter (fun p => Nat.ModEq d p X), (logHi p : ℝ) :=
      sum_le_sum fun _ hp => (bounds (mem_filter.mp (mem_filter.mp hp).1).2.one_le).2
    _ ≤ ∑ p ∈ (primesIn (winStart L) (winStop U)).filter (fun p => Nat.ModEq d p X),
          (logHi p : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (outer_sub hl hu d) fun _ _ _ => Nat.cast_nonneg _
    _ ≤ _ := by
      rw [← Nat.cast_sum]
      exact Nat.cast_le.mpr (bucket_bound hm hd X)

theorem factor_bound {X U d : ℕ} (hx : 128 ≤ X) (hu : X ≤ U) (hd : 1 ≤ d) :
    S * (Real.log X - 3 * Real.log d) ≤ ((logHi U - 3 * logLo d : ℕ) : ℝ) := by
  have htop : S * Real.log X ≤ (logHi U : ℝ) :=
    (mul_le_mul_of_nonneg_left
      (Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < X)) (Nat.cast_le.mpr hu)) S_pos.le).trans
        (bounds (show 1 ≤ U by omega)).2
  have hsub : (logHi U : ℝ) ≤ ((logHi U - 3 * logLo d : ℕ) : ℝ) + 3 * (logLo d : ℝ) := by
    exact_mod_cast (show logHi U ≤ logHi U - 3 * logLo d + 3 * logLo d by omega)
  linarith only [htop, hsub, (bounds hd).1]

theorem debit_bound {R B L X U d : ℕ} {D : Finset ℕ}
    (v : valid R B L U D) (hl : L ≤ X) (hu : X ≤ U) (hd : d ∈ moduli X)
    (hμ : ArithmeticFunction.moebius d = -1) :
    -(debit B (bank R B L U) U d : ℝ) ≤ signedRow X d := by
  obtain ⟨hd1, hd3⟩ := mem_Icc.mp (mem_filter.mp hd).1
  have hc := ((root_cut X d).mp hd3).trans hu
  rw [signedRow, hμ, Int.cast_neg, Int.cast_one, neg_one_mul, neg_le_neg_iff,
      debit, ite_eq_left hc, Nat.cast_mul]
  exact mul_le_mul (theta_bound v hl hu hd1) (factor_bound (v.1.trans hl) hu hd1)
    (factor_nonneg hd) (Nat.cast_nonneg _)

theorem negative_subset {X K : ℕ} {D : Finset ℕ}
    (hD : covers K D) (hk : X < (K+1)^3) (he : Even X) :
    ((moduli X).erase 1).filter (fun d => ArithmeticFunction.moebius d = -1) ⊆ D := by
  intro d hd
  obtain ⟨ht, hμ⟩ := mem_filter.mp hd
  obtain ⟨hne, hm⟩ := mem_erase.mp ht
  rw [← Finite.mods_eq hk] at hm
  obtain ⟨ha, hc, _⟩ := mem_filter.mp hm
  obtain ⟨hd1, hdK⟩ := mem_Icc.mp ha
  have ho : Odd d := Nat.coprime_two_right.mp (Nat.Coprime.of_dvd_right he.two_dvd hc)
  by_contra hbad
  exact hD d (mem_Icc.mpr ⟨by omega, hdK⟩) (Nat.odd_iff.mp ho) hbad hμ

theorem other_rows {R B L X U K : ℕ} {D : Finset ℕ}
    (hD : covers K D) (hk : X < (K+1)^3) (v : valid R B L U D)
    (hl : L ≤ X) (hu : X ≤ U) (he : Even X) :
    -((∑ d ∈ D, debit B (bank R B L U) U d : ℕ) : ℝ) ≤
      ∑ d ∈ (moduli X).erase 1, signedRow X d := by
  let T := (moduli X).erase 1
  let N := T.filter (fun d => ArithmeticFunction.moebius d = -1)
  have hn : N ⊆ D := negative_subset hD hk he
  calc
    _ ≤ -((∑ d ∈ N, debit B (bank R B L U) U d : ℕ) : ℝ) :=
      neg_le_neg (Nat.cast_le.mpr (sum_le_sum_of_subset hn))
    _ = ∑ d ∈ N, -(debit B (bank R B L U) U d : ℝ) := by
      rw [Nat.cast_sum, sum_neg_distrib]
    _ ≤ ∑ d ∈ N, signedRow X d := by
      refine sum_le_sum fun d hd => ?_
      obtain ⟨ht, hμ⟩ := mem_filter.mp hd
      exact debit_bound v hl hu (mem_erase.mp ht).2 hμ
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg (filter_subset _ T) ?_
      intro d ht hn'
      exact signed_nonneg (mem_erase.mp ht).2 (fun h => hn' (mem_filter.mpr ⟨ht, h⟩))

theorem block_sound {R B L X U K : ℕ} {D : Finset ℕ}
    (hD : covers K D) (hk : X < (K+1)^3) (v : valid R B L U D)
    (hl : L ≤ X) (hu : X ≤ U) (he : Even X) :
    (1/3 : ℝ) * X ≤ total X (short X) := by
  have hx := v.1.trans hl
  have hone : 1 ∈ moduli X := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, (root_cut X 1).mpr ?_⟩, Nat.coprime_one_left X⟩
    simpa only [one_pow] using (show 1 ≤ X by omega)
  have hs : (U : ℝ) * S^2 + ((∑ d ∈ D, debit B (bank R B L U) U d : ℕ) : ℝ) ≤
      (credit R L U : ℝ) := by
    unfold S
    exact_mod_cast v.2.2.2.2.2
  have ht : (X : ℝ) * S^2 ≤ 3 * S^2 * total X (short X) := by
    rw [← scaled_sum hx, ← sum_erase_add (moduli X) (signedRow X) hone]
    calc
      _ ≤ (U : ℝ) * S^2 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) (sq_nonneg S)
      _ ≤ -((∑ d ∈ D, debit B (bank R B L U) U d : ℕ) : ℝ) + (credit R L U : ℝ) := by
        linarith only [hs]
      _ ≤ _ := add_le_add (other_rows hD hk v hl hu he) (credit_bound v hl hu)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos S_pos)
  linarith only [ht]

theorem batch_sound {R B L X last K : ℕ} {D : Finset ℕ} {ends : List ℕ}
    (hD : covers K D) (hk : last < (K+1)^3) (hb : batch R B D last L ends = true)
    (hl : L ≤ X) (hu : X ≤ last) (he : Even X) :
    (1/3 : ℝ) * X ≤ total X (short X) := by
  induction ends generalizing L with
  | nil =>
    simp only [batch, decide_eq_true_eq] at hb
    omega
  | cons U rest ih =>
    simp only [batch, Bool.and_eq_true, decide_eq_true_eq] at hb
    obtain ⟨⟨hU, hv⟩, ht⟩ := hb
    by_cases hxu : X ≤ U
    · exact block_sound hD (hu.trans_lt hk) hv hl hxu he
    · have hev := Nat.even_iff.mp he
      exact ih (L := U+2) ht (by omega)

end
end CentralRamp.Kernel

end

section

-- Generated by blocks.py. Only the partition is supplied.
namespace CentralRamp.Kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem negatives_cover : covers 46 negatives := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem checked_256 : batch 40 radix negatives 256 128
    [138, 144, 158, 176, 198, 212, 230, 248, 256] = true := by
  decide +kernel

end CentralRamp.Kernel

end

section

-- Generated by blocks.py. Only the partition is supplied.
namespace CentralRamp.Kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem checked_1024 : batch 40 radix negatives 1024 258
    [268, 294, 320, 338, 356, 384, 416, 452, 488, 522,
      568, 600, 664, 716, 770, 834, 884, 938, 1014, 1024] = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem checked_2048 : batch 40 radix negatives 2048 1026
    [1114, 1210, 1292, 1388, 1466, 1566, 1684, 1820, 1940, 2048] = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem checked_4096 : batch 84 radix negatives 4096 2050
    [2188, 2328, 2480, 2646, 2824, 3018, 3188, 3368, 3570, 3796,
      3994, 4096] = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem checked_10000 : batch 84 radix negatives 10000 4098
    [4352, 4620, 4862, 5118, 5402, 5694, 6008, 6328, 6676, 7016,
      7376, 7736, 8098, 8456, 8800, 9226, 9650, 10000] = true := by
  decide +kernel

end CentralRamp.Kernel

end

section

-- Generated by blocks.py from the same partition as the tests.
namespace CentralRamp.Kernel

theorem floor_256 {X : ℕ} (hl : 128 ≤ X) (hu : X ≤ 256) (he : Even X) :
    (1/3 : ℝ) * X ≤ total X (short X) :=
  batch_sound (last := 256) negatives_cover (by decide) checked_256 hl hu he

theorem floor_1024 {X : ℕ} (hl : 258 ≤ X) (hu : X ≤ 1024) (he : Even X) :
    (1/3 : ℝ) * X ≤ total X (short X) :=
  batch_sound (last := 1024) negatives_cover (by decide) checked_1024 hl hu he

theorem floor_2048 {X : ℕ} (hl : 1026 ≤ X) (hu : X ≤ 2048) (he : Even X) :
    (1/3 : ℝ) * X ≤ total X (short X) :=
  batch_sound (last := 2048) negatives_cover (by decide) checked_2048 hl hu he

theorem floor_4096 {X : ℕ} (hl : 2050 ≤ X) (hu : X ≤ 4096) (he : Even X) :
    (1/3 : ℝ) * X ≤ total X (short X) :=
  batch_sound (last := 4096) negatives_cover (by decide) checked_4096 hl hu he

theorem floor_10000 {X : ℕ} (hl : 4098 ≤ X) (hu : X ≤ 10000) (he : Even X) :
    (1/3 : ℝ) * X ≤ total X (short X) :=
  batch_sound (last := 10000) negatives_cover (by decide) checked_10000 hl hu he

theorem floor_through_10000 {X : ℕ} (hl : 128 ≤ X)
    (hu : X ≤ 10000) (he : Even X) :
    (1/3 : ℝ) * X ≤ total X (short X) := by
  have hev := Nat.even_iff.mp he
  by_cases h256 : X ≤ 256
  · exact floor_256 (by omega) h256 he
  by_cases h1024 : X ≤ 1024
  · exact floor_1024 (by omega) h1024 he
  by_cases h2048 : X ≤ 2048
  · exact floor_2048 (by omega) h2048 he
  by_cases h4096 : X ≤ 4096
  · exact floor_4096 (by omega) h4096 he
  exact floor_10000 (by omega) hu he

end CentralRamp.Kernel

end
