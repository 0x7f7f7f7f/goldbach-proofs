import Conjectures.Goldbach.LiLiuRampFloor.Checks.Domination
import Conjectures.Goldbach.LiLiuRampFloor.Sieve.MassCheck
import Conjectures.Goldbach.LiLiuRampFloor.Checks.PrimeTables
import Conjectures.Goldbach.LiLiuRampFloor.Finite.Tables

section

section
/-! Scalar one-sided costs in odd-prime coordinates. A core tile pays
only for deviations from the density, while each of the two moving edges
pays for the entire negative mass of its enclosing tile. -/

open Finset

namespace CentralRamp.Tile
open CentralRamp.Kernel2
noncomputable section

def top : ℕ := 3000016896

def signed (X u v : ℕ) : ℝ :=
  1500 * ∑ d ∈ moduli X, weight X d * binTheta u (v-u) d X

def gap (X u v : ℕ) : ℝ :=
  3000 * ((v : ℝ) - u) * density X - signed X u v

def edge (X u v : ℕ) : ℝ :=
  1500 * ∑ d ∈ moduli X, max 0 (-weight X d) * binTheta u (v-u) d X

theorem signed_add {u v w : ℕ} (hu : u ≤ v) (hv : v ≤ w) (X : ℕ) :
    signed X u w = signed X u v + signed X v w := by
  unfold signed
  rw [← mul_add, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun d _ => ?_
  rw [show w-u = (v-u)+(w-v) by omega, binTheta_add, Nat.add_sub_of_le hu, mul_add]

theorem gap_add {u v w : ℕ} (hu : u ≤ v) (hv : v ≤ w) (X : ℕ) :
    gap X u w = gap X u v + gap X v w := by
  unfold gap
  rw [signed_add hu hv]
  ring

theorem gap_self (X u : ℕ) : gap X u u = 0 := by
  have h := gap_add (le_refl u) (le_refl u) X
  linarith only [h]

theorem partial_edge {u v s t : ℕ} (hu : u ≤ s) (hs : s ≤ t) (ht : t ≤ v) (X : ℕ) :
    -edge X u v ≤ signed X s t := by
  rw [neg_le, signed, edge, ← mul_neg, ← sum_neg_distrib]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun d _ => ?_) (by norm_num)
  have hn : 0 ≤ binTheta s (t-s) d X := by
    unfold binTheta
    refine sum_nonneg fun _ hp => Real.log_nonneg ?_
    exact_mod_cast (mem_filter.mp hp).2.2.1.one_le
  rw [← neg_mul]
  exact mul_le_mul (le_max_right _ _) (binTheta_mono hu (by omega) d X)
    hn (le_max_left _ _)

theorem whole_window {X : ℕ} (hx : 128 ≤ X) :
    signed X (leftIndex X) (rightIndex X) = 1500 * total X (short X) := by
  rw [exchange hx, signed]
  simp_rw [theta_window hx]

/-- Uniformly equal h, except that the second octave has step 2h.
The conclusion is a bound for the actual moving prime window. -/
theorem assemble {X n m : ℕ} {L R E : ℝ} (hx : 128 ≤ X) (he : Even X)
    (hmax : X ≤ top) (hn : 6*n ≤ X) (hm : X ≤ 6*m) (hwidth : m ≤ 2*n)
    (hl : edge X n m ≤ L) (hr : edge X (2*n) (2*m) ≤ R)
    (hcore : gap X m (2*n) ≤ E)
    (hbudget : L + R + E + 3000 * m ≤ 3930 * ((2:ℝ)*n - m)) :
    (1/3 : ℝ) * X ≤ total X (short X) := by
  have hlo : n ≤ leftIndex X := by unfold leftIndex; omega
  have hli : leftIndex X ≤ m := by unfold leftIndex; omega
  have hri : 2*n ≤ rightIndex X := by unfold rightIndex; omega
  have hro : rightIndex X ≤ 2*m := by unfold rightIndex; omega
  have hleft := (neg_le_neg hl).trans (partial_edge hlo hli le_rfl X)
  have hright := (neg_le_neg hr).trans (partial_edge le_rfl hri hro X)
  have hsum := whole_window hx
  rw [signed_add hli (hwidth.trans hri), signed_add hwidth hri] at hsum
  have hd := Explicit.MassCheck.density_through_65535 he (by omega : 125 ≤ X)
    (hmax.trans (by decide : top ≤ 65535^3))
  have hmn : (m : ℝ) ≤ 2*n := by exact_mod_cast hwidth
  have hx' : (X : ℝ) ≤ 6*m := by exact_mod_cast hm
  have hmass := mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hmn)
  rw [gap, Nat.cast_mul, Nat.cast_ofNat] at hcore
  linarith only [hleft, hright, hsum, hcore, hmass, hbudget, hx']

/-! A single family of small tiles, merged eight at a time.
Rates already include the 3/2 factor matching the odd-coordinate length. -/

structure Rate where
  small : ℕ
  large : ℕ
  west : ℕ
  east : ℕ

def price (r : Rate) (i : ℕ) : ℕ := i % 8 * r.small + i/8 * 8 * r.large

def Core (h n bound : ℕ) : Prop :=
  ∀ i < 128/n, ∀ X : ℕ, 128 ≤ X → Even X → X ≤ top →
    X ≤ 6*(128*h + i*(n*h)) →
    gap X (128*h + i*(n*h)) (128*h + (i+1)*(n*h)) ≤ ((n*h*bound : ℕ) : ℝ)

structure Pass (h : ℕ) (r : Rate) : Prop where
  small : Core h 1 r.small
  large : Core h 8 r.large
  west : ∀ i < 128, ∀ X : ℕ, 128 ≤ X → Even X → X ≤ top → X ≤ 6*((129+i)*h) →
    edge X ((128+i)*h) ((129+i)*h) ≤ ((h*r.west : ℕ) : ℝ)
  east : ∀ i < 128, ∀ X : ℕ, 128 ≤ X → Even X → X ≤ top → X ≤ 3*((129+i)*h) →
    edge X ((128+i)*h) ((129+i)*h) ≤ ((h*r.east : ℕ) : ℝ)

private theorem run {X h n bound : ℕ} (ht : Core h n bound)
    (hx : 128 ≤ X) (he : Even X) (hmax : X ≤ top) (i count : ℕ)
    (hc : i+count ≤ 128/n) (hl : X ≤ 6*(128*h + i*(n*h))) :
    gap X (128*h + i*(n*h)) (128*h + (i+count)*(n*h)) ≤ ((count*(n*h*bound) : ℕ) : ℝ) := by
  induction count with
  | zero => simp [gap_self]
  | succ count ih =>
    have hmid : 128*h + i*(n*h) ≤ 128*h + (i+count)*(n*h) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
    have hend : 128*h + (i+count)*(n*h) ≤ 128*h + (i+(count+1))*(n*h) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
    have last := ht (i+count) (by omega) X hx he hmax (hl.trans (Nat.mul_le_mul_left 6 hmid))
    rw [gap_add hmid hend, Nat.succ_mul count, Nat.cast_add]
    exact add_le_add (ih (by omega)) last

theorem prefix_gap {X h : ℕ} {r : Rate} (t : Pass h r) (hx : 128 ≤ X)
    (he : Even X) (hmax : X ≤ top) {i : ℕ} (hi : i ≤ 128)
    (hl : X ≤ 6*(128*h)) :
    gap X (128*h) ((128+i)*h) ≤ ((h*price r i : ℕ) : ℝ) := by
  have first := run t.large hx he hmax 0 (i/8) (by omega) (by simpa using hl)
  have h' := run t.small hx he hmax (i/8*8) (i % 8) (by omega)
    (hl.trans (Nat.mul_le_mul_left 6 (Nat.le_add_right _ _)))
  have heq : i / 8 * 8 + i % 8 = i := by omega
  rw [heq, one_mul, ← Nat.add_mul, ← Nat.add_mul] at h'
  rw [zero_add, zero_mul, add_zero, ← Nat.mul_assoc, ← Nat.add_mul] at first
  have h1 : 128*h ≤ (128+i/8*8)*h := Nat.mul_le_mul_right _ (by omega)
  have h2 : (128+i/8*8)*h ≤ (128+i)*h := Nat.mul_le_mul_right _ (by omega)
  rw [gap_add h1 h2]
  refine (add_le_add first h').trans ?_
  unfold price
  push_cast
  exact le_of_eq (by ring)

theorem suffix_gap {X h : ℕ} {r : Rate} (t : Pass h r) (hx : 128 ≤ X)
    (he : Even X) (hmax : X ≤ top) {i : ℕ} (hi : i ≤ 128)
    (hl : X ≤ 6*((256-i)*h)) :
    gap X ((256-i)*h) (256*h) ≤ ((h*price r i : ℕ) : ℝ) := by
  let j := 16-i/8
  have h1 : (256-i)*h ≤ (128+j*8)*h := Nat.mul_le_mul_right _ (by unfold j; omega)
  have h2 : (128+j*8)*h ≤ 256*h := Nat.mul_le_mul_right _ (by unfold j; omega)
  have first := run t.small hx he hmax (128-i) (i % 8) (by omega)
    (by rw [one_mul, ← Nat.add_mul, show 128+(128-i) = 256-i by omega]; exact hl)
  have h' := run t.large hx he hmax j (i/8) (by unfold j; omega)
    (by rw [← Nat.mul_assoc, ← Nat.add_mul]; exact hl.trans (Nat.mul_le_mul_left 6 h1))
  rw [one_mul, ← Nat.add_mul, ← Nat.add_mul, show 128+(128-i) = 256-i by omega,
    show 128+(128-i+i % 8) = 128+j*8 by unfold j; omega] at first
  rw [show j+i/8 = 16 by unfold j; omega, ← Nat.mul_assoc, ← Nat.add_mul,
    ← Nat.mul_assoc 16, ← Nat.add_mul] at h'
  rw [gap_add h1 h2]
  refine (add_le_add first h').trans ?_
  unfold price
  push_cast
  exact le_of_eq (by ring)

def budget (p q : Rate) (i : ℕ) : Prop :=
  p.west + 2*q.east + (price p (127-i) + 2*price q i) + 3000*(129+i) ≤ 3930*(127+i)

instance (p q : Rate) (i : ℕ) : Decidable (budget p q i) := by
  unfold budget
  infer_instance

theorem one_window {X h i : ℕ} {p q : Rate}
    (hp : Pass h p) (hq : Pass (2*h) q)
    (hi : i < 128) (ok : budget p q i)
    (hx : 128 ≤ X) (he : Even X) (hmax : X ≤ top)
    (ha : 6*((128+i)*h) ≤ X) (hb : X ≤ 6*((129+i)*h)) :
    (1/3 : ℝ) * X ≤ total X (short X) := by
  have h1 : (129+i)*h ≤ 256*h := Nat.mul_le_mul_right _ (by omega)
  have h2 : 256*h ≤ 2*((128+i)*h) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have hw := hp.west i hi X hx he hmax hb
  have hz : X ≤ 3*((129+i)*(2*h)) := by
    convert hb using 1
    ring
  have hr := hq.east i hi X hx he hmax hz
  have hpre := prefix_gap hq hx he hmax hi.le
    (by rw [show 128*(2*h) = 256*h by ring]; exact hb.trans (Nat.mul_le_mul_left 6 h1))
  have hsuf := suffix_gap hp hx he hmax (by omega : 127-i ≤ 128)
    (by rw [show 256-(127-i) = 129+i by omega]; exact hb)
  rw [show 256-(127-i) = 129+i by omega] at hsuf
  rw [show 128*(2*h) = 256*h by ring, show (128+i)*(2*h) = 2*((128+i)*h) by ring] at hpre
  rw [show (128+i)*(2*h) = 2*((128+i)*h) by ring,
    show (129+i)*(2*h) = 2*((129+i)*h) by ring] at hr
  have hc := add_le_add hsuf hpre
  rw [← gap_add h1 h2] at hc
  refine assemble hx he hmax ha hb (h1.trans h2) hw hr hc ?_
  unfold budget at ok
  have hnb := Nat.cast_le (α := ℝ) |>.mpr (Nat.mul_le_mul_left h ok)
  push_cast at hnb ⊢
  linarith only [hnb]

def r0 : Rate := ⟨1255,359,21644,20164⟩
def r1 : Rate := ⟨1049,290,22943,21440⟩
def r2 : Rate := ⟨887,274,24318,22790⟩
def r3 : Rate := ⟨726,214,25667,24116⟩
def r4 : Rate := ⟨599,182,27141,25561⟩
def r5 : Rate := ⟨434,132,27062,27013⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem budgets :
    (∀ i < 128, 8 ≤ i → budget r0 r1 i) ∧
    (∀ i < 128, budget r1 r2 i) ∧
    (∀ i < 128, budget r2 r3 i) ∧
    (∀ i < 128, budget r3 r4 i) ∧
    (∀ i < 128, budget r4 r5 i) := by decide +kernel

theorem band {X h lo : ℕ} {p q : Rate}
    (hp : Pass h p) (hq : Pass (2*h) q) (hh : 0 < h)
    (ok : ∀ i < 128, lo ≤ i → budget p q i)
    (hx : 128 ≤ X) (he : Even X) (hmax : X ≤ top)
    (ha : 6*((128+lo)*h) ≤ X) (hb : X < 6*(256*h)) :
    (1/3 : ℝ) * X ≤ total X (short X) := by
  let j := X/(6*h)
  have h6 : 0 < 6*h := by omega
  have hlow : 128+lo ≤ j := (Nat.le_div_iff_mul_le h6).mpr (by
    rw [show (128+lo)*(6*h) = 6*((128+lo)*h) by ring]; exact ha)
  have hhigh : j < 256 := (Nat.div_lt_iff_lt_mul h6).mpr (by
    rw [show 256*(6*h) = 6*(256*h) by ring]; exact hb)
  have hj : j < j+1 := by omega
  have ha' : 6*((128+(j-128))*h) ≤ X := by
    rw [show 128+(j-128) = j by omega, show 6*(j*h) = j*(6*h) by ring]
    exact (Nat.le_div_iff_mul_le h6).mp le_rfl
  have hb' : X ≤ 6*((129+(j-128))*h) := by
    rw [show 129+(j-128) = j+1 by omega, show 6*((j+1)*h) = (j+1)*(6*h) by ring]
    exact ((Nat.div_lt_iff_lt_mul h6).mp hj).le
  exact one_window hp hq (by omega : j-128 < 128) (ok _ (by omega) (by omega))
    hx he hmax ha' hb'

/-- The five joins use only the four uniform rates on each of six
octaves. No AP table or individual X occurs in the closed budget check. -/
theorem bridge
    (p0 : Pass 122071 r0) (p1 : Pass 244142 r1) (p2 : Pass 488284 r2)
    (p3 : Pass 976568 r3) (p4 : Pass 1953136 r4) (p5 : Pass 3906272 r5)
    {X : ℕ} (hl : 100000000 ≤ X) (hu : X ≤ 3000000000) (he : Even X) :
    (1/3 : ℝ) * X ≤ total X (short X) := by
  have hx : 128 ≤ X := by omega
  have ht : X ≤ top := hu.trans (by decide)
  obtain ⟨b0,b1,b2,b3,b4⟩ := budgets
  by_cases h1 : X < 6*(256*122071)
  · exact band p0 p1 (by decide) b0 hx he ht (by omega) h1
  by_cases h2 : X < 6*(256*244142)
  · exact band (lo := 0) p1 p2 (by decide) (fun i hi _ => b1 i hi) hx he ht (by omega) h2
  by_cases h3 : X < 6*(256*488284)
  · exact band (lo := 0) p2 p3 (by decide) (fun i hi _ => b2 i hi) hx he ht (by omega) h3
  by_cases h4 : X < 6*(256*976568)
  · exact band (lo := 0) p3 p4 (by decide) (fun i hi _ => b3 i hi) hx he ht (by omega) h4
  exact band (lo := 0) p4 p5 (by decide) (fun i hi _ => b4 i hi) hx he ht (by omega) (by omega)

end
end CentralRamp.Tile

end

section
/-! Natural-number verification of a scalar bound for a whole tile.
Core and moving-edge checks can reuse the same weighted extremum witnesses. -/

open Finset ArithmeticFunction Conjectures.Goldbach.GmUnsmoothPsiApAux
namespace CentralRamp.Tile
open CentralRamp.Block CentralRamp.Kernel2
noncomputable section

def factor (T d : ℕ) := liteHi 12 T - 3 * liteLo 12 d

def lowMean (w d : ℕ) := 2000000*w / fastPhi d

def highMean (w d : ℕ) := (2000000*w + fastPhi d - 1) / fastPhi d

def cost (z : Extrema) (T w : ℕ) (shell : Bool) (d : ℕ) : ℕ :=
  if positiveMask.testBit d then
    if shell then 0 else factor T d * (highMean w d - z.lower d)
  else if negativeMask.testBit d then
    factor T d * (if shell then z.upper d else z.upper d - lowMean w d)
  else 0

def checkCost (z : Extrema) (T w K rate : ℕ) (shell : Bool) : Prop :=
  K ≤ 1442 ∧ T < (K+1)^3 ∧ tally (K+1) (cost z T w shell) ≤ 2000000000 * (w * rate)

instance (z : Extrema) (T w K rate : ℕ) (shell : Bool) :
    Decidable (checkCost z T w K rate shell) := by unfold checkCost; infer_instance

structure Valid (z : Extrema) (u w K : ℕ) : Prop where
  lo : ∀ d ≤ K, positiveMask.testBit d = true → ∀ a : ℕ, a.Coprime d →
    (z.lower d : ℝ) ≤ 1000000 * binTheta u w d a
  hi : ∀ d ≤ K, negativeMask.testBit d = true → ∀ a : ℕ, a.Coprime d →
    1000000 * binTheta u w d a ≤ (z.upper d : ℝ)

private theorem cast_sub_le (a b : ℕ) :
    (a : ℝ) - b ≤ ((a-b : ℕ) : ℝ) := by
  apply sub_le_iff_le_add.mpr
  exact_mod_cast (show a ≤ a-b+b by omega)

private theorem mean_bounds {d : ℕ} (hd : 1 ≤ d) (hk : d ≤ 1442) (w : ℕ) :
    (lowMean w d : ℝ) ≤ 1000000 * (2*w/(d.totient : ℝ)) ∧
    1000000 * (2*w/(d.totient : ℝ)) ≤ (highMean w d : ℝ) := by
  have hp := Nat.totient_pos.mpr hd
  have hpr : (0:ℝ) < d.totient := Nat.cast_pos.mpr hp
  unfold lowMean highMean
  rw [fastPhi_eq_totient hd (by omega), ← mul_div_assoc]
  have hr : 1000000 * ((2:ℝ)*w) = ((2000000*w : ℕ) : ℝ) := by push_cast; ring
  rw [hr, le_div_iff₀ hpr, div_le_iff₀ hpr]
  constructor
  · exact_mod_cast Nat.div_mul_le_self (2000000*w) d.totient
  · let a := 2000000*w+d.totient-1
    have h := Nat.div_add_mod a d.totient
    have hm := Nat.mod_lt a hp
    have hle : 2000000*w ≤ a/d.totient*d.totient := by
      rw [Nat.mul_comm (a/d.totient) d.totient]
      unfold a at h hm ⊢
      omega
    exact_mod_cast hle

private theorem factor_bounds {X T d : ℕ} (hd : 1 ≤ d) (hc : d^3 ≤ X)
    (hx : 128 ≤ X) (ht : X ≤ T) :
    0 ≤ Real.log X - 3*Real.log d ∧
      1000000 * (Real.log X - 3*Real.log d) ≤ (factor T d : ℝ) := by
  have hpow : (d:ℝ)^3 ≤ X := by exact_mod_cast hc
  have h := Real.log_le_log (by positivity : 0 < (d:ℝ)^3) hpow
  rw [Real.log_pow] at h
  push_cast at h
  have hl := Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < X)) (Nat.cast_le.mpr ht)
  refine ⟨sub_nonneg.mpr h, le_trans ?_ (cast_sub_le _ _)⟩
  rw [Nat.cast_mul, Nat.cast_ofNat]
  linarith only [hl, (lite_bounds 12 (by omega : 1 ≤ T)).2, (lite_bounds 12 hd).1]

private theorem product_bound {x y : ℝ} {a b : ℕ} (hx : 0 ≤ x)
    (ha : 1000000*x ≤ (a:ℝ)) (hb : 1000000*y ≤ (b:ℝ)) :
    2000000000 * (1500 * (x/3 * y)) ≤ ((a*b : ℕ) : ℝ) := by
  rw [Nat.cast_mul]
  have hh := mul_le_mul hb ha (mul_nonneg (by norm_num) hx) (Nat.cast_nonneg _)
  linarith only [hh]

def rowGap (X u w : ℕ) (shell : Bool) (d : ℕ) : ℝ :=
  let t := binTheta u w d X
  if shell then 1500 * (max 0 (-weight X d) * t)
  else 1500 * (weight X d * (2*w/(d.totient:ℝ) - t))

theorem row_bound {X T d u w K : ℕ} {z : Extrema} (vz : Valid z u w K)
    (hx : 128 ≤ X) (he : Even X) (ht : X ≤ T) (hk : K ≤ 1442)
    (hdK : d ≤ K) (hd : d ∈ moduli X) (shell : Bool) :
    2000000000 * rowGap X u w shell d ≤ (cost z T w shell d : ℝ) := by
  obtain ⟨hi,hco⟩ := mem_filter.mp hd
  obtain ⟨hd1,hc⟩ := mem_Icc.mp hi
  have ho : ¬ 2 ∣ d := fun h =>
    Nat.prime_two.ne_one (Nat.eq_one_of_dvd_coprimes hco h he.two_dvd)
  have hs := mask_spec (d := d) (by omega)
  obtain ⟨hl,hu⟩ := mean_bounds hd1 (hdK.trans hk) w
  obtain ⟨hn,hf⟩ := factor_bounds hd1 ((root_cut X d).mp hc) hx ht
  have hlog : Real.log X / 3 - Real.log d = (Real.log X - 3 * Real.log d)/3 := by ring
  have hh : 0 ≤ (Real.log X - 3 * Real.log d)/3 := by positivity
  rcases moebius_eq_or d with h | h | h
  · have hp : ¬positiveMask.testBit d = true := fun h' => by
      have := (hs.1.mp h').2
      omega
    have hm : ¬negativeMask.testBit d = true := fun h' => by
      have := (hs.2.1.mp h').2
      omega
    simp [rowGap, weight, h, cost, hp, hm]
  · have hp := hs.1.mpr ⟨ho,h⟩
    have ht' := vz.lo d hdK hp X hco.symm
    cases shell
    · simp only [rowGap, weight, h, Int.cast_one, one_mul, hlog, cost, hp,
        Bool.false_eq_true, ite_false, ite_true]
      apply product_bound hn hf
      apply le_trans _ (cast_sub_le _ _)
      linarith only [ht',hu]
    · simp [rowGap, weight, h, hlog, cost, hp, max_eq_left (neg_nonpos.mpr hh)]
  · have hm := hs.2.1.mpr ⟨ho,h⟩
    have hp : ¬positiveMask.testBit d = true := fun h' => by
      have := (hs.1.mp h').2
      omega
    have ht' := vz.hi d hdK hm X hco.symm
    cases shell
    · simp only [rowGap, weight, h, Int.cast_neg, Int.cast_one, neg_one_mul, hlog, cost,
        hp, hm, Bool.false_eq_true, ite_false, ite_true]
      rw [neg_mul, ← mul_neg, neg_sub]
      apply product_bound hn hf
      apply le_trans _ (cast_sub_le _ _)
      linarith only [ht',hl]
    · simp only [rowGap, weight, h, Int.cast_neg, Int.cast_one, neg_one_mul, hlog, cost,
        hp, hm, ite_true, neg_neg, max_eq_right hh]
      exact product_bound hn hf ht'

theorem sum_bound {X T u w K rate : ℕ} {z : Extrema} {shell : Bool}
    (vz : Valid z u w K) (ok : checkCost z T w K rate shell)
    (hx : 128 ≤ X) (he : Even X) (ht : X ≤ T) :
    (∑ d ∈ moduli X, rowGap X u w shell d) ≤ ((w*rate : ℕ):ℝ) := by
  obtain ⟨hk,hk3,hb⟩ := ok
  have hdK : ∀ d ∈ moduli X, d ≤ K := by
    intro d hd
    have hc := (root_cut X d).mp (mem_Icc.mp (mem_filter.mp hd).1).2
    by_contra! h
    exact hk3.not_ge ((Nat.pow_le_pow_left (show K+1 ≤ d by omega) 3).trans (hc.trans ht))
  have sub : moduli X ⊆ range (K+1) := fun d hd =>
    mem_range.mpr (Nat.lt_succ_of_le (hdK d hd))
  rw [tally_eq] at hb
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2000000000)
  rw [mul_sum]
  refine le_trans (sum_le_sum fun d hd => row_bound vz hx he ht hk (hdK d hd) hd shell) ?_
  rw [← Nat.cast_sum]
  exact_mod_cast (sum_le_sum_of_subset sub).trans hb

theorem core_bound {X T u w K rate : ℕ} {z : Extrema}
    (vz : Valid z u w K) (ok : checkCost z T w K rate false)
    (hx : 128 ≤ X) (he : Even X) (ht : X ≤ T) :
    gap X u (u+w) ≤ ((w*rate : ℕ) : ℝ) := by
  refine le_trans (le_of_eq ?_) (sum_bound vz ok hx he ht)
  rw [gap, density, signed, Nat.add_sub_cancel_left, Nat.cast_add, mul_sum, mul_sum,
    ← sum_sub_distrib]
  refine sum_congr rfl fun d _ => ?_
  simp only [rowGap, Bool.false_eq_true, ite_false]
  ring

theorem edge_bound {X T u w K rate : ℕ} {z : Extrema}
    (vz : Valid z u w K) (ok : checkCost z T w K rate true)
    (hx : 128 ≤ X) (he : Even X) (ht : X ≤ T) :
    edge X u (u+w) ≤ ((w*rate : ℕ) : ℝ) := by
  simpa only [edge, rowGap, ite_true, Nat.add_sub_cancel_left, mul_sum] using
    sum_bound vz ok hx he ht

/-- Packed witnesses are restricted to the modulus table for this tile.
The code is indexed by d/2 and uses eleven bits per odd row. -/
def values (W : BinWindow) (code : ℕ) : Extrema where
  lower d := W.minWeight 12 6 d (indexAt code d)
  upper d := W.maxWeight 12 6 d (indexAt code d)

def lanes (W : BinWindow) (code K : ℕ) : Prop :=
  K ≤ 1442 ∧ ∀ d < K+1,
    (positiveMask.testBit d = true →
      certMin 6 d (W.lowWord 12 6 d) (indexAt code d)) ∧
    (negativeMask.testBit d = true →
      certMax 6 d (W.highWord 12 6 d) (indexAt code d))

instance (W : BinWindow) (code K : ℕ) : Decidable (lanes W code K) := by
  unfold lanes
  infer_instance

theorem valid_of_lanes {W : BinWindow} {code K : ℕ}
    (hw : W.Ready 12 6) (hc : lanes W code K) :
    Valid (values W code) W.start W.widths.sum K := by
  obtain ⟨hk,ht⟩ := hc
  constructor
  · intro d hd hp a ha
    have ho : Odd d := by
      rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
      exact ((mask_spec (d := d) (by omega)).1.mp hp).1
    exact BinWindow.lower hw ho ((ht d (by omega)).1 hp) ha
  · intro d hd hm a ha
    have ho : Odd d := by
      rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
      exact ((mask_spec (d := d) (by omega)).2.1.mp hm).1
    exact BinWindow.upper hw ho ((ht d (by omega)).2 hm) ha

/-- The same three scalar checks on a leaf are reused for every X.
For a group of eight leaves only the first check is needed. -/
def leafCheck (z : Extrema) (u w K : ℕ) (r : Rate) : Prop :=
  checkCost z (min top (6*u)) w K r.small false ∧
  checkCost z (min top (6*(u+w))) w K r.west true ∧
  checkCost z (min top (3*(u+w))) w K r.east true

instance (z : Extrema) (u w K : ℕ) (r : Rate) : Decidable (leafCheck z u w K r) := by
  unfold leafCheck
  infer_instance

theorem pass_of_costs {h : ℕ} {r : Rate}
    (small : ∀ i < 128, ∃ (K : ℕ) (z : Extrema),
      Valid z ((128+i)*h) h K ∧ leafCheck z ((128+i)*h) h K r)
    (big : ∀ i < 16, ∃ (K : ℕ) (z : Extrema),
      Valid z (128*h+i*(8*h)) (8*h) K ∧
      checkCost z (min top (6*(128*h+i*(8*h)))) (8*h) K r.large false) :
    Pass h r := by
  constructor
  · intro i hi X hx he hu hl
    obtain ⟨K,z,hz,ht⟩ := small i (by omega)
    rw [one_mul, ← Nat.add_mul] at hl
    rw [one_mul, Nat.succ_mul i, ← Nat.add_assoc, ← Nat.add_mul]
    exact core_bound hz ht.1 hx he (le_min hu hl)
  · intro i hi X hx he hu hl
    obtain ⟨K,z,hz,ht⟩ := big i (by omega)
    rw [Nat.succ_mul i, ← Nat.add_assoc]
    exact core_bound hz ht hx he (le_min hu hl)
  · intro i hi X hx he hu hl
    obtain ⟨K,z,hz,ht⟩ := small i hi
    rw [show (129+i)*h = (128+i)*h+h by ring] at hl ⊢
    exact edge_bound hz ht.2.1 hx he (le_min hu hl)
  · intro i hi X hx he hu hl
    obtain ⟨K,z,hz,ht⟩ := small i hi
    rw [show (129+i)*h = (128+i)*h+h by ring] at hl ⊢
    exact edge_bound hz ht.2.2 hx he (le_min hu hl)

end
end CentralRamp.Tile

end

section
/-! The last octave occurs only as a initial segment. Its core can be priced at
the final X cap and its leaves need only the right-hand edge check. -/

namespace CentralRamp.Tile
open CentralRamp.Block
noncomputable section

def endPrice (q : Rate) (groups i : ℕ) : ℕ :=
  let g := min groups (i/8)
  8*g*q.large + (i-8*g)*q.small

def endBudget (p q : Rate) (groups i : ℕ) : Prop :=
  p.west + 2*q.east + (price p (127-i) + 2*endPrice q groups i) + 3000*(129+i) ≤
    3930*(127+i)

instance (p q : Rate) (groups i : ℕ) : Decidable (endBudget p q groups i) := by
  unfold endBudget
  infer_instance

def endCheck (z : Extrema) (H u w K : ℕ) (r : Rate) : Prop :=
  checkCost z H w K r.small false ∧
  checkCost z (min H (3*(u+w))) w K r.east true

instance (z : Extrema) (H u w K : ℕ) (r : Rate) : Decidable (endCheck z H u w K r) := by
  unfold endCheck
  infer_instance

structure EndPass (H h count groups : ℕ) (q : Rate) : Prop where
  leaf : ∀ j < count, ∃ (K : ℕ) (z : Extrema),
    Valid z ((128+j)*h) h K ∧ endCheck z H ((128+j)*h) h K q
  group : ∀ j < groups, ∃ (K : ℕ) (z : Extrema),
    Valid z ((128+8*j)*h) (8*h) K ∧ checkCost z H (8*h) K q.large false

private theorem repeat_gap {X h n start count rate : ℕ}
    (row : ∀ j < count, gap X ((start+n*j)*h) ((start+n*j)*h+n*h) ≤
      ((n*h*rate : ℕ) : ℝ)) :
    gap X (start*h) ((start+n*count)*h) ≤ ((n*count*h*rate : ℕ) : ℝ) := by
  induction count with
  | zero => simp [gap_self]
  | succ i ih =>
    have h1 : start*h ≤ (start+n*i)*h := Nat.mul_le_mul_right _ (by omega)
    have h2 : (start+n*i)*h ≤ (start+n*i)*h+n*h := Nat.le_add_right _ _
    rw [Nat.mul_succ n i, ← Nat.add_assoc, Nat.add_mul, gap_add h1 h2]
    refine (add_le_add (ih fun j hj => row j (by omega)) (row i (by omega))).trans ?_
    push_cast
    exact le_of_eq (by ring)

theorem EndPass.prefix_gap {X H h count groups i : ℕ} {q : Rate}
    (t : EndPass H h count groups q) (hi : i < count)
    (hx : 128 ≤ X) (he : Even X) (hu : X ≤ H) :
    gap X (128*h) ((128+i)*h) ≤ ((h*endPrice q groups i : ℕ) : ℝ) := by
  let g := min groups (i/8)
  have hg : g ≤ groups := min_le_left _ _
  have hgi : 8*g ≤ i := by unfold g; omega
  have a : gap X (128*h) ((128+8*g)*h) ≤ ((8*g*h*q.large : ℕ) : ℝ) := by
    apply repeat_gap
    intro j hj
    obtain ⟨K,z,hz,hc⟩ := t.group j (by omega)
    exact core_bound hz hc hx he hu
  have b : gap X ((128+8*g)*h) ((128+8*g+1*(i-8*g))*h) ≤
      ((1*(i-8*g)*h*q.small : ℕ) : ℝ) := by
    apply repeat_gap
    intro j hj
    obtain ⟨K,z,hz,hc⟩ := t.leaf (8*g+j) (by omega)
    rw [one_mul, Nat.add_assoc, one_mul]
    exact core_bound hz hc.1 hx he hu
  rw [one_mul, Nat.add_assoc, Nat.add_sub_of_le hgi] at b
  rw [gap_add (Nat.mul_le_mul_right h (by omega : 128 ≤ 128+8*g))
    (Nat.mul_le_mul_right h (by omega : 128+8*g ≤ 128+i))]
  refine (add_le_add a b).trans ?_
  change _ ≤ ((h*(8*g*q.large+(i-8*g)*q.small) : ℕ) : ℝ)
  push_cast
  exact le_of_eq (by ring)

theorem endBand {X H h count groups : ℕ} {p q : Rate}
    (hp : Pass h p) (hq : EndPass H (2*h) count groups q) (hh : 0 < h)
    (hc : count ≤ 128) (ok : ∀ i < count, endBudget p q groups i)
    (ht : H ≤ top) (hx : 128 ≤ X) (he : Even X) (hu : X ≤ H)
    (ha : 6*(128*h) ≤ X) (hb : X < 6*((128+count)*h)) :
    (1/3 : ℝ)*X ≤ total X (short X) := by
  let j := X/(6*h)
  let i := j-128
  have h6 : 0 < 6*h := by omega
  have hj : 128 ≤ j := (Nat.le_div_iff_mul_le h6).mpr (by
    rw [show 128*(6*h) = 6*(128*h) by ring]; exact ha)
  have hj' : j < 128+count := (Nat.div_lt_iff_lt_mul h6).mpr (by
    rw [show (128+count)*(6*h) = 6*((128+count)*h) by ring]; exact hb)
  have hi : i < count := by unfold i; omega
  have ha' : 6*((128+i)*h) ≤ X := by
    rw [show 128+i = j by unfold i; omega, show 6*(j*h) = j*(6*h) by ring]
    exact (Nat.le_div_iff_mul_le h6).mp le_rfl
  have hb' : X ≤ 6*((129+i)*h) := by
    rw [show 129+i = j+1 by unfold i; omega, show 6*((j+1)*h) = (j+1)*(6*h) by ring]
    exact ((Nat.div_lt_iff_lt_mul h6).mp (Nat.lt_succ_self j)).le
  have h1 : (129+i)*h ≤ 256*h := Nat.mul_le_mul_right _ (by omega)
  have h2 : 256*h ≤ 2*((128+i)*h) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have hw := hp.west i (by omega) X hx he (hu.trans ht) hb'
  obtain ⟨K,z,hz,hz'⟩ := hq.leaf i hi
  have hend : X ≤ 3*((128+i)*(2*h)+2*h) := by convert hb' using 1; ring
  have hr := edge_bound hz hz'.2 hx he (le_min hu hend)
  have hpre := hq.prefix_gap hi hx he hu
  have hsuf := suffix_gap hp hx he (hu.trans ht) (by omega : 127-i ≤ 128)
    (by rw [show 256-(127-i) = 129+i by omega]; exact hb')
  rw [show 256-(127-i) = 129+i by omega] at hsuf
  rw [show 128*(2*h) = 256*h by ring, show (128+i)*(2*h) = 2*((128+i)*h) by ring] at hpre
  rw [show (128+i)*(2*h)+2*h = 2*((129+i)*h) by ring,
    show (128+i)*(2*h) = 2*((128+i)*h) by ring] at hr
  have hcore := add_le_add hsuf hpre
  rw [← gap_add h1 h2] at hcore
  refine assemble hx he (hu.trans ht) ha' hb' (h1.trans h2) hw hr hcore ?_
  have hbgt := ok i hi
  unfold endBudget at hbgt
  have hrates := Nat.cast_le (α := ℝ) |>.mpr (Nat.mul_le_mul_left h hbgt)
  push_cast at hrates ⊢
  linarith only [hrates]

/-- The first goal ends before knot 207 in the last octave. -/
def r671 : Rate := ⟨718,193,22347,22334⟩

set_option maxRecDepth 8192 in
theorem end_budgets :
    (∀ i < 79, endBudget r1 r671 2 i) ∧
    (∀ i < 128, endBudget r4 r5 0 i) := by decide +kernel

theorem through671 (p0 : Pass 122071 r0) (p1 : Pass 244142 r1)
    (p2 : EndPass (671^3) 488284 79 2 r671)
    {X : ℕ} (hl : 100000000 ≤ X) (hu : X ≤ 671^3) (he : Even X) :
    (1/3 : ℝ)*X ≤ total X (short X) := by
  have hx : 128 ≤ X := by omega
  have ht : 671^3 ≤ top := by decide
  by_cases h : X < 6*(256*122071)
  · exact band p0 p1 (by decide) budgets.1 hx he (hu.trans ht) (by omega) h
  exact endBand p1 p2 (by decide) (by decide) end_budgets.1 ht hx he hu
    (by omega) (hu.trans_lt (by decide))

theorem through3B (p0 : Pass 122071 r0) (p1 : Pass 244142 r1)
    (p2 : Pass 488284 r2) (p3 : Pass 976568 r3) (p4 : Pass 1953136 r4)
    (p5 : EndPass top 3906272 128 0 r5)
    {X : ℕ} (hl : 100000000 ≤ X) (hu : X ≤ 3000000000) (he : Even X) :
    (1/3 : ℝ)*X ≤ total X (short X) := by
  have hx : 128 ≤ X := by omega
  have ht : X ≤ top := hu.trans (by decide)
  obtain ⟨b0,b1,b2,b3,_⟩ := budgets
  by_cases h1 : X < 6*(256*122071)
  · exact band p0 p1 (by decide) b0 hx he ht (by omega) h1
  by_cases h2 : X < 6*(256*244142)
  · exact band (lo := 0) p1 p2 (by decide) (fun i hi _ => b1 i hi) hx he ht (by omega) h2
  by_cases h3 : X < 6*(256*488284)
  · exact band (lo := 0) p2 p3 (by decide) (fun i hi _ => b2 i hi) hx he ht (by omega) h3
  by_cases h4 : X < 6*(256*976568)
  · exact band (lo := 0) p3 p4 (by decide) (fun i hi _ => b3 i hi) hx he ht (by omega) h4
  exact endBand p4 p5 (by decide) (by decide) end_budgets.2 le_rfl hx he ht
    (by omega) (hu.trans_lt (by decide))

end
end CentralRamp.Tile

end

section
/-! The numerical price check refers only to a packed vector of
signed extrema, making the step independent of the bitmap loader. -/

namespace CentralRamp.Tile.Calc
open CentralRamp.Block CentralRamp.Kernel2
open Conjectures.Goldbach.GmUnsmoothPsiApAux
noncomputable section

def view (v : ℕ) : Extrema := ⟨amount v, amount v⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem prices_ok : ∀ d < 1443,
    (positiveMask.testBit d = true ∨ negativeMask.testBit d = true) →
      phi d = fastPhi d ∧ discount d = 3 * liteLo 12 d := by
  decide +kernel

theorem row_eq (v T w : ℕ) (shell : Bool) {d : ℕ} (hd : d < 1443) :
    row v T w shell d = cost (view v) T w shell d := by
  change (if positiveMask.testBit d then
    if shell then 0 else
      (liteHi 12 T - discount d) * ((2000000*w + phi d - 1)/phi d - amount v d)
    else if negativeMask.testBit d then
      (liteHi 12 T - discount d) *
        (if shell then amount v d else amount v d - 2000000*w/phi d)
    else 0) = _
  unfold cost view highMean lowMean factor
  by_cases hp : positiveMask.testBit d = true
  · obtain ⟨h1,h2⟩ := prices_ok d hd (.inl hp)
    simp only [hp,ite_true,h1,h2]
  simp only [hp,Bool.false_eq_true,ite_false]
  by_cases hn : negativeMask.testBit d = true
  · obtain ⟨h1,h2⟩ := prices_ok d hd (.inr hn)
    simp only [hn,ite_true,h1,h2]
  simp only [hn,Bool.false_eq_true,ite_false]

theorem paid_sound {v T w K rate : ℕ} {shell : Bool}
    (h : Paid v T w K rate shell) : checkCost (view v) T w K rate shell := by
  obtain ⟨hk,ht,hb⟩ := h
  refine ⟨hk,ht,?_⟩
  change tally (K+1) (row v T w shell) ≤ _ at hb
  rw [tally_eq] at hb ⊢
  refine le_trans (le_of_eq ?_) hb
  exact Finset.sum_congr rfl fun d hd =>
    (row_eq v T w shell (d := d) (by have := Finset.mem_range.mp hd; omega)).symm

theorem leaf_sound {v u w K : ℕ} {r : Rate}
    (h : Leaf v u w K r.small r.west r.east) :
    leafCheck (view v) u w K r :=
  ⟨paid_sound h.1, paid_sound h.2.1, paid_sound h.2.2⟩

theorem last_sound {v u w K H : ℕ} {r : Rate}
    (h : Last v u w K H r.small r.east) :
    endCheck (view v) H u w K r :=
  ⟨paid_sound h.1, paid_sound h.2⟩

def Rows (f : ℕ → Entry) (initial width count : ℕ) : Prop :=
  ∀ i < count, Valid (view (f i).v) ((initial+i)*width) width (f i).K

theorem pass_of_entries {l g : ℕ → Entry} {h : ℕ} {r : Rate}
    (hl : Rows l 128 h 128) (hg : Rows g 16 (8*h) 16)
    (pl : ∀ i < 128, Leaf (l i).v ((128+i)*h) h (l i).K r.small r.west r.east)
    (pg : ∀ i < 16, Paid (g i).v (min top (6*((16+i)*(8*h)))) (8*h) (g i).K
      r.large false) : Pass h r := by
  apply pass_of_costs
  · intro i hi
    exact ⟨_,_,hl i hi,leaf_sound (r := r) (pl i hi)⟩
  · intro i hi
    rw [show 128*h+i*(8*h) = (16+i)*(8*h) by ring]
    exact ⟨_,_,hg i hi,paid_sound (pg i hi)⟩

theorem end_of_entries {l g : ℕ → Entry} {H h count groups : ℕ} {r : Rate}
    (hl : Rows l 128 h count) (hg : Rows g 16 (8*h) groups)
    (pl : ∀ i < count, Last (l i).v ((128+i)*h) h (l i).K H r.small r.east)
    (pg : ∀ i < groups, Paid (g i).v H (8*h) (g i).K r.large false) :
    EndPass H h count groups r := by
  constructor
  · intro i hi
    exact ⟨_,_,hl i hi,last_sound (r := r) (pl i hi)⟩
  · intro i hi
    rw [show (128+8*i)*h = (16+i)*(8*h) by ring]
    exact ⟨_,_,hg i hi,paid_sound (pg i hi)⟩

/- One guard mask per divisor stripe instead of d successive gcd prefixes.
Only the direction required by the old kernel2 certificates is used. -/
private theorem origin {f : ℕ → ℕ} (hf : ∀ i, f i = 0 ∨ f i = 2^63)
    {n j : ℕ} (hb : (pack 64 n f).testBit j = true) :
    ∃ i < n, j = 64*i+63 ∧ f i = 2^63 := by
  induction n generalizing f j with
  | zero => simp [pack] at hb
  | succ n ih =>
    have h0 : f 0 < 2^64 := by rcases hf 0 with h|h <;> rw [h] <;> decide
    rw [pack_succ, Nat.testBit_two_pow_mul_add _ h0] at hb
    split at hb
    · rcases hf 0 with h|h
      · simp [h] at hb
      rw [h, Nat.testBit_two_pow, decide_eq_true_eq] at hb
      exact ⟨0, by omega, by omega, h⟩
    · obtain ⟨i,hi,hj,he⟩ := ih (f := fun i => f (i+1)) (fun i => hf (i+1)) hb
      exact ⟨i+1, by omega, by omega, he⟩

private theorem unit_index {d j : ℕ} (hb : (unitGuards 6 d).testBit j = true) :
    ∃ i < d, j = 64*i+63 ∧ (residue 6 i).Coprime d := by
  have hf : ∀ i, unitGuard 6 d i = 0 ∨ unitGuard 6 d i = 2^63 := by
    intro i
    unfold unitGuard
    split
    · exact .inr rfl
    · exact .inl rfl
  rw [unitGuards_eq] at hb
  obtain ⟨i,hi,hj,he⟩ := origin hf (n := d) (j := j) hb
  refine ⟨i,hi,hj,?_⟩
  unfold unitGuard at he
  split at he
  · exact Nat.coprime_iff_gcd_eq_one.mpr (by assumption)
  · norm_num at he

private theorem head_bit {d i : ℕ} (hi : i < d) :
    (heads d).testBit (64*i+63) = true := by
  change (marks 64 d <<< 63).testBit (64*i+63) = true
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, Nat.add_sub_cancel,
    marks_bit (by decide : 0 < 64) d (by omega : 64*i < 64*d)]
  exact ⟨decide_eq_true (by omega), Nat.mul_mod_right _ _⟩

private theorem unit_kept {d i : ℕ} (hi : i < d) (hu : (residue 6 i).Coprime d)
    (n k : ℕ) : (excluded d n k).testBit (64*i+63) = false := by
  induction k generalizing n with
  | zero => exact Nat.zero_testBit _
  | succ k ih =>
    simp only [excluded]
    split
    · rename_i h
      have hs : (Kernel2.Calc.stripe (64*d) (2*hint n+1) (hint n+1)).testBit (64*i) =
          false := by
        apply Bool.eq_false_iff.mpr
        intro he
        have hm := (strike_bit (by omega : 64*i < 64*d) 0 (hint n)).mp (by
          rw [Nat.zero_add]
          exact he)
        rw [Nat.zero_add] at hm
        have hq := Nat.eq_one_of_dvd_coprimes hu hm h.2
        omega
      rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.add_sub_cancel, hs, ih]
      simp
    · exact Nat.zero_testBit _

theorem minFlags_sound {d z i : ℕ} (h : minFlags d z i) : certMin 6 d z i := by
  obtain ⟨hi,hu,hc⟩ := h
  refine ⟨hi,hu,?_⟩
  unfold flags
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and]
  cases hj : (unitGuards 6 d).testBit j with
  | false => exact Bool.and_false _
  | true =>
    obtain ⟨a,ha,rfl,hco⟩ := unit_index hj
    have hm := congrArg (fun x : ℕ => x.testBit (64*a+63)) hc
    simp only [Nat.testBit_and, Nat.testBit_or, head_bit ha, unit_kept ha hco,
      Bool.or_false, Bool.and_true] at hm
    rw [Bool.and_true]
    exact hm

theorem maxFlags_sound {d z i : ℕ} (h : maxFlags d z i) : certMax 6 d z i := by
  obtain ⟨hi,hu,hc⟩ := h
  refine ⟨hi,hu,?_⟩
  unfold flags
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.zero_testBit]
  cases hj : (unitGuards 6 d).testBit j with
  | false => exact Bool.and_false _
  | true =>
    obtain ⟨a,ha,rfl,_⟩ := unit_index hj
    have hm := congrArg (fun x : ℕ => x.testBit (64*a+63)) hc
    simp only [Nat.testBit_and, Nat.zero_testBit, head_bit ha, Bool.and_true] at hm
    rw [Bool.and_true]
    exact hm

end
end CentralRamp.Tile.Calc

end

end

section

/-! Divisor folding is exact before taking any extremum. A larger odd
modulus D shares its six compression steps among every d dividing D. -/

namespace CentralRamp.Tile.Calc
open CentralRamp.Kernel2 CentralRamp.Block Finset
noncomputable section

private theorem preserve {D d : ℕ} (hD : Odd D) (hd : Odd d) (h : d ∣ D)
    {s u w : ℕ} (hw : w+1 < 2^64) :
    rawHistogram 6 s u w D % lowBits (64*d) =
      ∑ j ∈ range w, bitVal s j * (2^64)^(((u+j)*((d+1)/2)^6) % d) := by
  obtain ⟨m,F,hz,he⟩ := rawHistogram_spec hD 6 s u w
  have hm : (∑ i ∈ range m, F i)+1 < 2^64 := by
    have hh := he (fun _ => 1) (fun _ _ _ => rfl)
    simp only [mul_one] at hh
    have hs : (∑ j ∈ range w, bitVal s j) ≤ w := by
      simpa using (sum_le_sum (s := range w) fun j _ => bitVal_le s j)
    omega
  have hpos : 0 < d := by have := Nat.odd_iff.mp hd; omega
  have hone : Nat.ModEq d (2*((d+1)/2)) 1 := by
    rw [show 2*((d+1)/2) = d+1 by have := Nat.odd_iff.mp hd; omega]
    exact Nat.add_mod_left d 1
  have hinv := hone.pow 6
  rw [mul_pow, one_pow] at hinv
  let g := fun x : ℕ => (2^64 : ℕ)^((x*((d+1)/2)^6) % d)
  have hg : PeriodicTest D g := by
    intro a b hab
    exact congrArg (fun i : ℕ => (2^64 : ℕ)^i)
      ((hab.of_dvd h).mul_right (((d+1)/2)^6) :
        (a*((d+1)/2)^6) % d = (b*((d+1)/2)^6) % d)
  rw [hz, lowBits_eq, pow_mul 2 64 d]
  change _ = ∑ j ∈ range w, bitVal s j * g (u+j)
  rw [← he g hg]
  change (∑ i ∈ range m, F i * (2^64)^i) % ((2^64)^d-1) = _
  rw [Kernel.fold_eq hm hpos]
  refine sum_congr rfl fun i _ => ?_
  have hh := hinv.mul_right i
  rw [one_mul, mul_right_comm] at hh
  exact congrArg (fun a : ℕ => F i * (2^64)^a)
    (show i % d = (2^6*i*((d+1)/2)^6) % d from hh.symm)

theorem divisor_histogram {D d : ℕ} (hD : Odd D) (hd : Odd d) (h : d ∣ D)
    {s u w : ℕ} (hw : w+1 < 2^64) :
    histogram 6 s u w D % lowBits (64*d) = histogram 6 s u w d := by
  have hdiv : lowBits (64*d) ∣ lowBits (64*D) := by
    rw [lowBits_eq, lowBits_eq]
    exact Nat.pow_sub_one_dvd_pow_sub_one 2 (mul_dvd_mul_left 64 h)
  change rawHistogram 6 s u w D % lowBits (64*D) % lowBits (64*d) =
    rawHistogram 6 s u w d % lowBits (64*d)
  rw [Nat.mod_mod_of_dvd _ hdiv, preserve hD hd h hw, preserve hd hd dvd_rfl hw]

private theorem compress_same (d b n z k : ℕ) :
    Kernel2.Calc.compress d b n z k = compress d b n z k := by
  induction k generalizing b n z with
  | zero => rfl
  | succ k ih =>
    rw [Kernel2.Calc.compress, compress]
    exact ih _ _ _

theorem hist_same (k s u w d : ℕ) :
    Kernel2.Calc.histogram k s u w d = histogram k s u w d := by
  simp only [Kernel2.Calc.histogram, histogram, Kernel2.Calc.rawHistogram, rawHistogram,
    compress_same]
  rfl

theorem divisor_histogram_calc {D d : ℕ} (hD : D % 2 = 1) (hd : d % 2 = 1) (h : d ∣ D)
    {s u w : ℕ} (hw : w+1 < 2^64) :
    Kernel2.Calc.histogram 6 s u w D % Kernel2.Calc.lowBits (64*d) =
      Kernel2.Calc.histogram 6 s u w d := by
  rw [hist_same, hist_same]
  exact divisor_histogram (Nat.odd_iff.mpr hD) (Nat.odd_iff.mpr hd) h hw

theorem reduced_eq {D d : ℕ} (hD : Odd D) (hd : Odd d) (h : d ∣ D)
    {s u w : ℕ} (hw : w+1 < 2^64) :
    reduced s u w d D = Kernel2.Calc.histogram 6 s u w d := by
  unfold reduced
  split
  · rfl
  rw [withParent_eq, hist_same, hist_same]
  exact divisor_histogram hD hd h hw

theorem treeWords_eq {D d : ℕ} (hD : Odd D) (hd : Odd d) (h : d ∣ D)
    {s u : ℕ} {ws : List ℕ} (hw : ws.sum+1 < 2^64) :
    treeWords s u d D ws = Kernel2.Calc.words 12 6 s u d ws := by
  induction ws generalizing s u with
  | nil => rfl
  | cons w ws ih =>
    rw [List.sum_cons] at hw
    simp only [treeWords, Kernel2.Calc.words, reduced_eq hD hd h (by omega : w+1 < 2^64),
      ih (by omega)]

theorem scan_of_multi {W : Kernel2.Calc.BinWindow} {K n code v order parents inverse : ℕ}
    (hk : K ≤ 1442) (hw : W.widths.sum+1 < 2^64) (hc : spans K n order inverse)
    (ok : slice (multi W code v order parents) 0 n) : slice (scan W code v) 0 (K+1) := by
  intro d hdk
  rw [Nat.zero_add]
  by_cases hs : positiveMask.testBit d = true ∨ negativeMask.testBit d = true
  · let j := Kernel2.Calc.fieldAt 10 inverse (d/2)
    have hi : j < n ∧ orderAt order j = d := hc d hdk hs
    have hj := run ok j hi.1
    simp only [multi,treeRow] at hj
    obtain ⟨hD,hdiv,hrow⟩ := hj
    have heq := hi.2
    rw [heq] at hdiv hrow
    have hd : Odd d := by
      rw [← Nat.not_even_iff_odd,even_iff_two_dvd]
      have hm := mask_spec (d := d) (by omega)
      rcases hs with h|h
      · exact (hm.1.mp h).1
      · exact (hm.2.1.mp h).1
    rw [treeWords_eq (Nat.odd_iff.mpr hD) hd hdiv hw] at hrow
    exact hrow
  · exact ⟨fun h => (hs (.inl h)).elim, fun h => (hs (.inr h)).elim⟩

end
end CentralRamp.Tile.Calc

end

section

/-! Interpret kernel2's numerical page and modulus certificates.
The large integer table enters the real statement only via Tile.Valid. -/

namespace CentralRamp.Tile
open CentralRamp.Kernel2 CentralRamp.Block
noncomputable section

namespace Wide

def Page (g : Kernel2.Calc.Shared) : Prop :=
  Represents g.bits g.start g.width

private theorem sieve_eq (u w : ℕ) (ts : List ℕ) :
    Kernel2.Calc.removeMultiples u w ts = removeMultiples u w ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [Kernel2.Calc.removeMultiples, removeMultiples, ih]
    rfl

theorem page {mask r : ℕ} {g : Kernel2.Calc.Shared}
    (hs : Represents mask 0 22361) (hg : g.wideValid mask r) : Page g := by
  obtain ⟨hr,hu,ha,hcap,hbits⟩ := hg
  have hv := wider_valid (hs.shorten hr) hu ha hcap
  unfold Kernel2.Calc.wideSieve at hbits
  rw [sieve_eq] at hbits
  unfold Page
  rw [← hbits]
  exact hv

theorem certified {r : ℕ} {g : Kernel2.Calc.Shared}
    (hg : g.wideValid Kernel2.Calc.rootMask r) : Page g :=
  page rootMask_represents hg

theorem concat {l r : Kernel2.Calc.Shared} (hl : Page l) (hr : Page r)
    (he : r.start = l.start+l.width) : Page (l.concat r) :=
  join_valid (l := ⟨l.start,l.width,l.bits⟩) (r := ⟨r.start,r.width,r.bits⟩) hl hr he

private theorem words_eq (b k s u d : ℕ) (ws : List ℕ) :
    Kernel2.Calc.words b k s u d ws = words b k s u d ws := by
  induction ws generalizing s u with
  | nil => rfl
  | cons w ws ih =>
    simp only [Kernel2.Calc.words, words, Calc.hist_same, ih]
    rfl

private theorem safe_eq (b u : ℕ) (ws : List ℕ) :
    Kernel2.Calc.budget b u ws = Kernel2.budget b u ws := by
  induction ws generalizing u with
  | nil => rfl
  | cons w ws ih =>
    simp only [Kernel2.Calc.budget, Kernel2.budget, ih]
    rfl

def window (t : Kernel2.Calc.Tile) : BinWindow :=
  ⟨t.window.bits,t.window.start,t.window.widths⟩

theorem checkedWord {t : Kernel2.Calc.Tile} {d : ℕ} {z : ℕ × ℕ}
    (h : Calc.flagsOK t.code t.values d z) : t.checkedWord d z := by
  constructor
  · intro hp
    obtain ⟨hm,he⟩ := h.1 hp
    exact ⟨Calc.minFlags_sound hm,he⟩
  · intro hn
    obtain ⟨hm,he⟩ := h.2 hn
    exact ⟨Calc.maxFlags_sound hm,he⟩

theorem part {t : Kernel2.Calc.Tile} {a n : ℕ}
    (h : Calc.slice (Calc.scan t.window t.code t.values) a n) : t.part a n :=
  fun i hi => checkedWord (t := t) (h i hi)

theorem valid {t : Kernel2.Calc.Tile}
    (hs : Represents t.window.bits t.window.start t.window.widths.sum)
    (ht : t.accepted) :
    Valid (Calc.view t.values) t.window.start t.window.widths.sum t.K := by
  obtain ⟨hk,⟨hw,hb⟩,hc⟩ := ht
  rw [safe_eq] at hb
  have hready : (window t).Ready 12 6 := ⟨hs,hw,hb⟩
  have hrow (d : ℕ) (hd : d ≤ t.K) :
      (positiveMask.testBit d = true →
        certMin 6 d ((window t).lowWord 12 6 d) (indexAt t.code d) ∧
        Calc.amount t.values d = (window t).minWeight 12 6 d (indexAt t.code d)) ∧
      (negativeMask.testBit d = true →
        certMax 6 d ((window t).highWord 12 6 d) (indexAt t.code d) ∧
        Calc.amount t.values d = (window t).maxWeight 12 6 d (indexAt t.code d)) := by
    have h := hc d (by omega)
    simp only [Nat.zero_add, Kernel2.Calc.Tile.lane, Kernel2.Calc.Tile.checkedWord,
      words_eq] at h
    exact h
  constructor
  · intro d hd hp a ha
    obtain ⟨hc',he⟩ := (hrow d hd).1 hp
    have ho : Odd d := by
      rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
      exact ((mask_spec (d := d) (by omega)).1.mp hp).1
    change (Calc.amount t.values d : ℝ) ≤ _
    rw [he]
    exact BinWindow.lower hready ho hc' ha
  · intro d hd hn a ha
    obtain ⟨hc',he⟩ := (hrow d hd).2 hn
    have ho : Odd d := by
      rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
      exact ((mask_spec (d := d) (by omega)).2.1.mp hn).1
    change _ ≤ (Calc.amount t.values d : ℝ)
    rw [he]
    exact BinWindow.upper hready ho hc' ha

/-- One page or an adjacent concatenation can serve as a leaf. -/
theorem ofPage {g : Kernel2.Calc.Shared} {K code v : ℕ} (hg : Page g)
    (ht : (Kernel2.Calc.Tile.ofPage g K code v).accepted) :
    Valid (Calc.view v) g.start g.width K :=
  valid (t := Kernel2.Calc.Tile.ofPage g K code v) hg ht

/-- The row hypothesis is also the conclusion of Calc.Pool.full. -/
theorem ofScan {g : Kernel2.Calc.Shared} {K code v : ℕ} (hg : Page g)
    (hs : Calc.slice (Calc.scan ⟨g.bits,g.start,[g.width]⟩ code v) 0 (K+1))
    (hb : K ≤ 1442 ∧ Kernel2.Calc.safeWidth 12 6 g.start [g.width]) :
    Valid (Calc.view v) g.start g.width K :=
  ofPage (code := code) hg
    (Kernel2.Calc.Tile.verified
      (part (t := Kernel2.Calc.Tile.ofPage g K code v) hs) hb)

/-- A merged tile retains the original log bins of all its children. -/
theorem ofBins {g : Kernel2.Calc.Shared} {K code v : ℕ} {ws : List ℕ}
    (hg : Page g) (hw : ws.sum = g.width)
    (ht : (Kernel2.Calc.Tile.mk ⟨g.bits,g.start,ws⟩ K code v).accepted) :
    Valid (Calc.view v) g.start g.width K := by
  rw [← hw]
  exact valid (t := ⟨⟨g.bits,g.start,ws⟩,K,code,v⟩) (by
    change Represents g.bits g.start ws.sum
    rw [hw]
    exact hg) ht

/-- Local data-facing interface. Each tile has already proved its cap,
word budget, bitmap and a row check for each active modulus. -/
structure Receipt (t : Kernel2.Calc.Tile) (u w : ℕ) (e : Calc.Entry) : Prop where
  first : t.window.start = u
  width : t.window.widths.sum = w
  cutoff : e.K ≤ t.K
  fields : t.values = e.v
  bits : Represents t.window.bits t.window.start t.window.widths.sum
  checked : t.accepted

theorem Receipt.sound {t : Kernel2.Calc.Tile} {u w : ℕ} {e : Calc.Entry}
    (h : Receipt t u w e) : Valid (Calc.view e.v) u w e.K := by
  have hv := valid h.bits h.checked
  rw [h.first,h.width,h.fields] at hv
  exact ⟨fun d hd => hv.lo d (hd.trans h.cutoff),
    fun d hd => hv.hi d (hd.trans h.cutoff)⟩

theorem rows {f : ℕ → Calc.Entry} {a w n : ℕ}
    (hs : ∀ i < n, ∃ t, Receipt t ((a+i)*w) w (f i)) : Calc.Rows f a w n := by
  intro i hi
  obtain ⟨t,ht⟩ := hs i hi
  exact ht.sound

theorem built {g : Kernel2.Calc.Shared} (h : Calc.Built g) : Page g := by
  induction h with
  | checked h => exact certified h
  | join _ _ he l r => exact concat l r he

theorem done {u w : ℕ} {e : Calc.Entry} (h : Calc.Done u w e) :
    Valid (Calc.view e.v) u w e.K := by
  obtain ⟨g,ws,hg,⟨hu,hw,hw'⟩,hb,code,hs⟩ := h
  let t : Kernel2.Calc.Tile := ⟨⟨g.bits,u,ws⟩,e.K,code,e.v⟩
  have hr : Represents g.bits u ws.sum := by
    rw [← hu, hw', ← hw]
    exact built hg
  have ha : t.accepted := Kernel2.Calc.Tile.verified (part (t := t) hs) hb
  rw [← hw']
  exact valid (t := t) hr ha

theorem series {f : ℕ → Calc.Entry} {a w n : ℕ}
    (h : Calc.slice (Calc.Series f a w) 0 n) : Calc.Rows f a w n :=
  fun i hi => done (Calc.run h i hi)

end Wide
end
end CentralRamp.Tile

end

section

/-! Interpret a band of AP jobs as eight leaf rows and one parent row
for the scalar tables. There are no primality assumptions on the jobs. -/

namespace CentralRamp.Tile.Calc.Band
open CentralRamp.Kernel2.Calc
noncomputable section

private def vector (s u w D : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => histogram 6 s u w D :: vector (s >>> w) (u+w) w D n

private theorem fetch_eq (s u w D n : ℕ) (next : List ℕ → Bool) :
    fetch s u w D n next = next (vector s u w D n) := by
  induction n generalizing s u next with
  | zero => rfl
  | succ n ih =>
    rw [fetch, Batch.strict_eq, ih, foldedHistogram_eq, vector]

private theorem project_eq {D d : ℕ} (hD : D % 2 = 1) (hd : d % 2 = 1) (hm : d ∣ D)
    {s u w : ℕ} (hw : w+1 < 2^64) :
    project D d (histogram 6 s u w D) = histogram 6 s u w d := by
  unfold project
  split
  · next h => rw [h]
  · rw [Pool.reduce_eq]
    exact divisor_histogram_calc hD hd hm hw

private def strip (s u w d : ℕ) : List Tag → Prop
  | [] => True
  | t :: ts =>
    (d ≤ t.entry.K → scan ⟨s,u,[w]⟩ t.code t.entry.v d) ∧
    strip (s >>> w) (u+w) w d ts

-- As in SlideSound, simplify the projections before instantiating the histogram.
private def addPair (x y : ℕ × ℕ) : ℕ × ℕ := (x.1+y.1,x.2+y.2)

private theorem add_empty (x y : ℕ × ℕ) (hy : y = (0,0)) : addPair x y = x := by
  simp [hy, addPair]

private theorem cons_word (b k s u d w : ℕ) (ws : List ℕ) :
    words b k s u d (w :: ws) =
      addPair (binWeight b u w (histogram k s u w d))
        (words b k (s >>> w) (u+w) d ws) := by
  simp only [words, addPair]

private theorem singleton_word (b k s u d w : ℕ) :
    words b k s u d [w] = binWeight b u w (histogram k s u w d) :=
  (cons_word b k s u d w []).trans
    (add_empty (binWeight b u w (histogram k s u w d))
      (words b k (s >>> w) (u+w) d []) rfl)

set_option maxRecDepth 32768 in
private theorem collect_sound {D d : ℕ} (hD : D % 2 = 1) (hd : d % 2 = 1) (hm : d ∣ D)
    {s u w K : ℕ} {ts : List Tag} (hr : leafReady u w K ts = true) :
    let result := collect u w D d ts (vector s u w D ts.length)
    result.1 = words 12 6 s u d (widths w ts.length) ∧
    (result.2 = true → strip s u w d ts) := by
  induction ts generalizing s u with
  | nil => exact ⟨rfl,fun _ => trivial⟩
  | cons t ts ih =>
    rw [leafReady, Bool.and_eq_true, decide_eq_true_eq] at hr
    have hw : w+1 < 2^64 := by simpa using hr.1.2.1
    have hi := ih (s := s >>> w) hr.2
    simp only [List.length_cons, vector, collect, project_eq hD hd hm hw,
      widths, List.replicate_succ, words, Bool.and_eq_true] at hi ⊢
    refine ⟨by rw [hi.1],?_⟩
    rintro ⟨hc,ht⟩
    refine ⟨?_,hi.2 ht⟩
    simp only [scan, singleton_word]
    exact of_decide_eq_true hc

private def scanned (g : Group) (d : ℕ) : Prop :=
  (d ≤ g.parent.entry.K →
    scan ⟨g.page.bits,g.page.start,widths g.width g.children.length⟩
      g.parent.code g.parent.entry.v d) ∧
  strip g.page.bits g.page.start g.width d g.children

private theorem part_sound {g : Group} {K : ℕ}
    (hl : layout g K) {jobs : List Pool.Group} (hc : ok g jobs)
    {d : ℕ} (hd : (Pool.mask jobs).testBit d = true) : scanned g d := by
  obtain ⟨job,hj,hm⟩ := Pool.mask_bit hd
  have ht := List.all_eq_true.mp hc job hj
  rw [check, Bool.and_eq_true, decide_eq_true_eq, fetch_eq] at ht
  have ha := List.all_eq_true.mp ht.2 d hm
  simp only [target, Bool.and_eq_true, decide_eq_true_eq] at ha
  obtain ⟨⟨⟨hod,hdiv⟩,hc'⟩,hp⟩ := ha
  have hs := collect_sound ht.1 hod hdiv (s := g.page.bits) hl.2.2.2.2
  rw [hs.1] at hp
  exact ⟨of_decide_eq_true hp,hs.2 hc'⟩

private theorem scanned_of_checked {g : Group} {K M : ℕ} (hl : layout g K)
    (hc : Checked g M) {d : ℕ} (hd : M.testBit d = true) : scanned g d := by
  induction hc with
  | part h => exact part_sound hl h hd
  | join _ _ left right =>
    rw [Nat.testBit_or, Bool.or_eq_true] at hd
    exact hd.elim left right

private def Active (d : ℕ) : Prop :=
  positiveMask.testBit d = true ∨ negativeMask.testBit d = true

private theorem covered {g : Group} {K M : ℕ} (hr : Ready g K M) {d : ℕ}
    (hd : d ≤ K) (hm : Active d) : scanned g d := by
  have hw : (Pool.wanted K).testBit d = true := by
    rw [Pool.wanted, Nat.testBit_and, Nat.testBit_or, Bool.and_eq_true, Bool.or_eq_true]
    exact ⟨hm,(Kernel2.lowBits_bit (K+1) d).trans (decide_eq_true (by omega))⟩
  have he := congrArg (fun z : ℕ => z.testBit d) hr.cover
  rw [Nat.testBit_and, hw, Bool.and_true] at he
  exact scanned_of_checked hr.bounds hr.rows he

private theorem from_scan {s u w : ℕ} {ws : List ℕ} {t : Tag}
    (hs : Kernel2.Represents s u w) (hw : ws.sum = w) (hk : t.entry.K ≤ 1442)
    (hb : safeWidth 12 6 u ws)
    (hr : ∀ d ≤ t.entry.K, Active d → scan ⟨s,u,ws⟩ t.code t.entry.v d) :
    Valid (view t.entry.v) u w t.entry.K := by
  let g : Shared := ⟨u,w,s⟩
  apply Wide.ofBins (g := g) (code := t.code) hs hw
  refine Kernel2.Calc.Tile.verified ?_ ⟨hk,hb⟩
  apply Wide.part
  intro i hi
  rw [Nat.zero_add]
  change i < t.entry.K + 1 at hi
  exact ⟨fun hp => (hr i (by omega) (.inl hp)).1 hp,
    fun hn => (hr i (by omega) (.inr hn)).2 hn⟩

private theorem one_leaf {s u w K : ℕ} {ts : List Tag}
    (hs : Kernel2.Represents s u (widths w ts.length).sum)
    (hk : K ≤ 1442) (hb : leafReady u w K ts = true)
    (hr : ∀ d ≤ K, Active d → strip s u w d ts)
    {i : ℕ} {e : Entry} (he : (ts.map Tag.entry)[i]? = some e) :
    Valid (view e.v) (u+i*w) w e.K := by
  induction ts generalizing s u i with
  | nil => simp at he
  | cons t ts ih =>
    rw [leafReady, Bool.and_eq_true, decide_eq_true_eq] at hb
    simp only [widths, List.length_cons, List.replicate_succ, List.sum_cons] at hs
    cases i with
    | zero =>
      simp only [List.map_cons, List.getElem?_cons_zero, Option.some.injEq] at he
      subst e
      rw [Nat.zero_mul, Nat.add_zero]
      exact from_scan (t := t) (ws := [w]) (hs.shorten (by omega)) (by simp)
        (hb.1.1.trans hk) hb.1.2
        (fun d hd hm => (hr d (hd.trans hb.1.1) hm).1 hd)
    | succ i =>
      rw [List.map_cons, List.getElem?_cons_succ] at he
      rw [Nat.succ_mul, Nat.add_comm (i*w), ← Nat.add_assoc]
      exact ih (hs.slice w _ le_rfl) hb.2 (fun d hd hm => (hr d hd hm).2) he

theorem sound {leaf parent : ℕ → Entry} {w j : ℕ} (hc : Completed leaf parent w j) :
    Valid (view (parent j).v) ((16+j)*(8*w)) (8*w) (parent j).K ∧
    ∀ i < 8, Valid (view (leaf (8*j+i)).v) ((128+(8*j+i))*w) w (leaf (8*j+i)).K := by
  obtain ⟨g,K,M,hr,hu,hw,hp,hc⟩ := hc
  obtain ⟨hK,hk,hsize,hb,hl⟩ := hr.bounds
  have hlen : g.children.length = 8 := by
    simpa only [List.length_map,List.length_range] using congrArg List.length hc
  have hs : Kernel2.Represents g.page.bits g.page.start
      (widths g.width g.children.length).sum := by
    rw [← hsize]
    exact Wide.built hr.page
  constructor
  · have h := from_scan (t := g.parent) hs rfl (hk.trans hK) hb
      (fun d hd hm => (covered hr (hd.trans hk) hm).1 hd)
    rw [hp,hu,hw,hlen] at h
    simpa only [widths, List.sum_replicate_nat] using h
  · intro i hi
    have he : (g.children.map Tag.entry)[i]? = some (leaf (8*j+i)) := by
      rw [hc, List.getElem?_map, List.getElem?_eq_getElem (by simpa using hi)]
      simp
    have h := one_leaf hs hK hl (fun d hd hm => (covered hr hd hm).2) he
    rw [hu,hw,show (16+j)*(8*w)+i*w = (128+(8*j+i))*w by ring] at h
    exact h

theorem rows {leaf parent : ℕ → Entry} {w n : ℕ}
    (h : slice (Completed leaf parent w) 0 n) :
    Rows leaf 128 w (8*n) ∧ Rows parent 16 (8*w) n := by
  constructor
  · intro i hi
    have hi' := (sound (run h (i/8) (by omega))).2 (i % 8) (by omega)
    rwa [Nat.div_add_mod] at hi'
  · exact fun j hj => (sound (run h j hj)).1

theorem solo {leaf : ℕ → Entry} {w j : ℕ} (hc : Solo leaf w j) :
    Valid (view (leaf j).v) ((128+j)*w) w (leaf j).K := by
  obtain ⟨g,K,M,hr,hu,hw,hc⟩ := hc
  obtain ⟨hK,_,hsize,_,hl⟩ := hr.bounds
  have hs : Kernel2.Represents g.page.bits g.page.start
      (widths g.width g.children.length).sum := by
    rw [← hsize]
    exact Wide.built hr.page
  have he : (g.children.map Tag.entry)[0]? = some (leaf j) := by simp [hc]
  have h := one_leaf hs hK hl (fun d hd hm => (covered hr hd hm).2) he
  rwa [Nat.zero_mul,Nat.add_zero,hu,hw] at h

theorem soloRows {leaf : ℕ → Entry} {w n : ℕ}
    (h : slice (Solo leaf w) 0 n) : Rows leaf 128 w n :=
  fun j hj => solo (run h j hj)

end
end CentralRamp.Tile.Calc.Band

end
