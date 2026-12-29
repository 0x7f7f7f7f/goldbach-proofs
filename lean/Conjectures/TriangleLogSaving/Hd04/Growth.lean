import Conjectures.TriangleLogSaving.Hd04.Sites
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter Real Finset
noncomputable section
namespace HD04

def limitJ (Y : ℕ) (β : ℝ) (M : ℕ) : Prop :=
  ∀ n i j : ℕ, n ≤ M*Y^2000 → ((i*j:ℕ):ℝ) ≤ (n:ℝ)^β → i*j < Y^250

theorem joint_limit (β : ℝ) (hp : 0 < β) (hb : β < 1/8) (M : ℕ) :
    ∀ᶠ Y : ℕ in atTop, limitJ Y β M := by
  let a := 250 - 2000*β
  have ha : 0 < a := by unfold a; linarith
  have ht : Tendsto (fun Y : ℕ => (Y:ℝ)^a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_gt_atTop ((M:ℝ)^β)),
    eventually_gt_atTop (0:ℕ)] with Y hY hy
  intro n i j hn hi
  have hy' : 0 < (Y:ℝ) := by exact_mod_cast hy
  have h : ((i*j:ℕ):ℝ) < ((Y^250:ℕ):ℝ) := by
    calc
      _ ≤ (n:ℝ)^β := hi
      _ ≤ ((M:ℝ) * (Y:ℝ)^2000)^β :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn) hp.le
      _ = (M:ℝ)^β * ((Y:ℝ)^2000)^β :=
        Real.mul_rpow (by positivity) (by positivity)
      _ < (Y:ℝ)^a * ((Y:ℝ)^2000)^β :=
        mul_lt_mul_of_pos_right hY (by positivity)
      _ = _ := by
        rw [← Real.rpow_natCast_mul hy'.le 2000 β, ← Real.rpow_add hy',
          show a + (↑(2000:ℕ):ℝ)*β = ↑(250:ℕ) by unfold a; push_cast; ring,
          Real.rpow_natCast, Nat.cast_pow]
  exact_mod_cast h

/-- Conversion of the count of packets into the size required after normalization. -/
def factor (Z L : ℕ) : ℝ := 75 * (Z:ℝ) * L

def ratio (Z L : ℕ) (A : ℝ) : ℝ := A / (16 * factor Z L ^ 2)

theorem ratio_pos {Z L : ℕ} {A : ℝ} (hz : 4 ≤ Z) (hl : 1 ≤ L) (ha : 0 < A) :
    0 < ratio Z L A := by
  have hz' : 0 < Z := by omega
  unfold ratio factor
  positivity

private theorem comparison {A X B n v : ℝ}
    (ha : 0 < A) (hx : 0 < X) (hb : 0 < B)
    (hc : n ≤ B*X) (hs : A*X^2 ≤ B*X*v) :
    16 * (A/(16*B^2))*n ≤ v := by
  refine (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 16 * (A/(16*B^2)))).trans ?_
  refine le_of_mul_le_mul_left ?_ (mul_pos hb hx)
  calc
    B*X*(16 * (A/(16*B^2))*(B*X)) = A*X^2 := by field_simp
    _ ≤ _ := hs

set_option maxHeartbeats 900000 in
theorem realize {A : ℝ} {Z L Y N T m ℓ k : ℕ}
    (hz : 4 ≤ Z) (hl : 1 ≤ L) (ha : 0 < A) (hy : 2 ≤ Y)
    (hs : A*(Y:ℝ)^(k*2) ≤ (N:ℝ)*(log Y)^2)
    (ht : N ≤ L*(75*Z*Y^k)*T) (hm : m ≤ 75*Z*Y^k) (hm' : ℓ ≤ L) :
    16 * ratio Z L A * ((ℓ*m:ℕ):ℝ) ≤ (log Y)^2 * (T:ℝ) := by
  have hy' : 0 < Y := by omega
  have hz' : 0 < Z := by omega
  let X := (Y:ℝ)^k
  let B := factor Z L
  have hx : 0 < X := pow_pos (by exact_mod_cast hy' : 0 < (Y:ℝ)) k
  have hb : 0 < B := by unfold B factor; positivity
  have htot : A*X^2 ≤ B*X*((log Y)^2 * (T:ℝ)) := by
    have h' : (N:ℝ) ≤ ((L*(75*Z*Y^k)*T:ℕ):ℝ) := by exact_mod_cast ht
    calc
      _ = A * (Y:ℝ)^(k*2) := by unfold X; rw [← pow_mul]
      _ ≤ _ := hs
      _ ≤ _ := mul_le_mul_of_nonneg_right h' (sq_nonneg _)
      _ = _ := by push_cast; unfold B X factor; ring
  have hcenter : ((ℓ*m:ℕ):ℝ) ≤ B*X := by
    calc
      _ ≤ ((L*(75*Z*Y^k):ℕ):ℝ) := Nat.cast_le.mpr (Nat.mul_le_mul hm' hm)
      _ = _ := by push_cast; unfold B X factor; ring
  exact comparison (X := X) (A := A) (B := B) (n := ((ℓ*m:ℕ):ℝ))
    (v := (log Y)^2 * (T:ℝ)) ha hx hb hcenter htot

end HD04
