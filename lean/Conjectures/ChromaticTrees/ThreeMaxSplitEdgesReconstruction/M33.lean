import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M25
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M32

noncomputable section

-- === StanleyM3.Cross.GeoOrder ===
section
/-! Arithmetic of orders for the geometric specialization. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
open StanleyM3.Disjoint (Series geom Close geom_zero geom_close geom_coeff geom_layer geom_pure
  geom_U geom_sub geom_plug mono_dvd)
open HFT.High (barR)
abbrev TripleSeries := Fin 3 → Series
variable {n d r i j t k σ q : ℕ} {A B C' D : Series}
variable {Y Z L M U V W F G : TripleSeries}

def Hit (n : ℕ) (A : Series) : Prop := X^n ∣ A ∧ A.coeff n ≠ 0

theorem Hit.unit (h : A.coeff 0=1) : Hit 0 A :=
  ⟨by simp,h.trans_ne one_ne_zero⟩

theorem Hit.ne (h : Hit n A) : A ≠ 0 := by
  rintro rfl
  exact h.2 (coeff_zero _)

theorem Hit.bounds (h : Hit n A) (hi : X^i ∣ A) : i≤n :=
  le_of_not_gt fun hi' => h.2 (X_pow_dvd_iff.mp hi _ hi')

theorem Hit.unique (h : Hit n A) (h' : Hit d A) : n=d :=
  le_antisymm (h'.bounds h.1) (h.bounds h'.1)

theorem Hit.degree (h : Hit n A) : n ≤ A.natDegree :=
  le_of_not_gt fun hn => h.2 (coeff_eq_zero_of_natDegree_lt hn)

theorem Hit.congr (h : Hit n A) (hc : Close (n+1) A B) : Hit n B :=
  ⟨(hc.symm.mono (Nat.le_succ _)).dvd h.1,
    (hc.symm.coeff (Nat.lt_succ_self _)).trans_ne h.2⟩

theorem times_low (ha : X^n ∣ A) (hb : X^d ∣ B) : X^(n+d) ∣ A*B := by
  rw [pow_add];exact mul_dvd_mul ha hb

theorem product_coeff (ha : X^n ∣ A) (hb : X^d ∣ B) :
    (A*B).coeff (n+d)=A.coeff n * B.coeff d := by
  obtain ⟨A,rfl⟩ := ha
  obtain ⟨B,rfl⟩ := hb
  rw [mul_mul_mul_comm,← pow_add,coeff_X_pow_mul',coeff_X_pow_mul',coeff_X_pow_mul',
    ite_eq_left le_rfl,ite_eq_left le_rfl,ite_eq_left le_rfl,Nat.sub_self,Nat.sub_self,
    Nat.sub_self,Obstruction.mul_0]

theorem Hit.mul (h : Hit n A) (h' : Hit d B) : Hit (n+d) (A*B) :=
  ⟨times_low h.1 h'.1,(product_coeff h.1 h'.1).trans_ne (mul_ne_zero h.2 h'.2)⟩

theorem Hit.neg (h : Hit n A) : Hit n (-A) :=
  ⟨dvd_neg.mpr h.1,by rw [coeff_neg];exact neg_ne_zero.mpr h.2⟩

theorem Hit.swap (h : Hit n (A-B)) : Hit n (B-A) := by simpa only [neg_sub] using h.neg

theorem step_low (h : X^n ∣ A) (hh : A.coeff n=0) : X^(n+1) ∣ A :=
  X_pow_dvd_iff.mpr fun i hi => by
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|he
    · exact hh
    exact X_pow_dvd_iff.mp h _ he

theorem cancel_low (h : Hit n A) (hh : X^(n+d) ∣ A*B) : X^d ∣ B := by
  apply X_pow_dvd_iff.mpr
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    have he := X_pow_dvd_iff.mp hh (n+j) (by omega)
    rw [product_coeff h.1 (X_pow_dvd_iff.mpr (fun i hi => ih i hi (by omega) :
      ∀ i<j,B.coeff i=0))] at he
    exact (mul_eq_zero.mp he).resolve_left h.2

theorem Hit.factor (h : Hit n A) (hh : Hit (n+d) (A*B)) : Hit d B := by
  have hb := cancel_low h hh.1
  refine ⟨hb,?_⟩
  have he := hh.2
  rw [product_coeff h.1 hb] at he
  exact right_ne_zero_of_mul he

theorem unit_cancel (h : A.coeff 0=1) (hh : X^n ∣ A*B) : X^n ∣ B :=
  cancel_low (Hit.unit h) (by rwa [zero_add])

theorem unit_hit (h : A.coeff 0=1) (hh : Hit n (A*B)) : Hit n B :=
  (Hit.unit h).factor (by rwa [zero_add])

theorem hit_exists (h : A≠0) : Hit A.natTrailingDegree A :=
  ⟨X_pow_dvd_iff.mpr (fun _ h => coeff_eq_zero_of_lt_natTrailingDegree h),trailingCoeff_ne_zero.mpr h⟩

theorem geom_low {F : R} (h : Agree n F 0) : X^n ∣ geom F := by
  have hh := geom_close h
  rwa [Close,map_zero,sub_zero] at hh

theorem geom_degree {F : R} (h : (wt F).natDegree ≤ n) : (geom F).natDegree ≤ n :=
  (natDegree_map_le ..).trans h

theorem close_degree (h : Close n A B) (ha : A.natDegree<n) (hb : B.natDegree<n) : A=B := by
  ext j : 2
  by_cases hj : j<n
  · exact h.coeff hj
  rw [coeff_eq_zero_of_natDegree_lt (ha.trans_le (by omega)),
    coeff_eq_zero_of_natDegree_lt (hb.trans_le (by omega))]

theorem low_degree (h : X^n ∣ A) (ha : A.natDegree<n) : A=0 :=
  close_degree (by rwa [Close,sub_zero] : Close n A 0) ha (by simp;omega)

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Trilinear ===
section
/-! Cubic products in three rows and their polarized coefficients. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
open StanleyM3.Disjoint (Series geom Close geom_zero geom_close geom_coeff geom_layer geom_pure
  geom_U geom_sub geom_plug mono_dvd)
open HFT.High (barR)
variable {K : Type} [CommRing K]

def triple (A B C : Fin 3 → K) := A 0*B 1*C 2+A 1*B 2*C 0+A 2*B 0*C 1
def singleRow (A B : Fin 3 → K) := triple A B B
def mixedRow (A B C : Fin 3 → K) := triple A B C + triple A C B
def pairRow (A B : Fin 3 → K) := mixedRow A 1 B
def dot3 (A B : Fin 3 → K) := ∑ i,A i * B i
def center3 (A : Fin 3 → K) (c : K) (i : Fin 3) := A i-c

theorem pairRow_eq (A B : Fin 3 → K) :
    pairRow A B = (∑ i,A i)*(∑ i,B i)-dot3 A B := by
  simp only [pairRow,mixedRow,triple,dot3,Fin.sum_univ_three,Pi.one_apply]
  ring

theorem single_center (A B : Fin 3 → K) (c : K) :
    singleRow A (center3 B c) = singleRow A B - c*pairRow A B + c^2*∑ i,A i := by
  simp only [pairRow,mixedRow,singleRow,triple,center3,Fin.sum_univ_three,Pi.one_apply]
  ring

theorem mixed_center (A B D : Fin 3 → K) (b c : K) :
    mixedRow A (center3 B b) (center3 D c) =
      mixedRow A B D - b*pairRow A D - c*pairRow A B + 2*b*c*∑ i,A i := by
  simp only [pairRow,mixedRow,triple,center3,Fin.sum_univ_three,Pi.one_apply]
  ring

theorem single_sub (A B D E : Fin 3 → K) :
    singleRow A D-singleRow B E =
      singleRow (A-B) D + (triple B (D-E) D + triple B E (D-E)) := by
  simp only [singleRow,triple,Pi.sub_apply]
  ring

theorem mixed_sub (A B T D E : Fin 3 → K) :
    mixedRow A T D - mixedRow B T E = mixedRow (A-B) T D + mixedRow B T (D-E) := by
  simp only [mixedRow,triple,Pi.sub_apply]
  ring

theorem pair_sub (A B T : Fin 3 → K) :
    pairRow A T-pairRow B T=pairRow (A-B) T := by
  simp only [pairRow,mixedRow,triple,Pi.sub_apply]
  ring

theorem pair_sub_both (A B T D : Fin 3 → K) :
    pairRow A T-pairRow B D=pairRow (A-B) T+pairRow B (T-D) :=
  mixed_sub A B 1 T D

theorem center_sub (A B : Fin 3 → K) (c : K) :
    center3 A c-center3 B c=A-B := by
  funext i;exact sub_sub_sub_cancel_right _ _ _

theorem single_observe (A B Y Z : Fin 3 → K) (c : K) :
    c^2*∑ i,(A-B) i = (singleRow A (center3 Y c)-singleRow B (center3 Z c)) -
      (singleRow A Y-singleRow B Z)+c*(pairRow A Y-pairRow B Z) := by
  rw [single_center,single_center]
  simp only [Pi.sub_apply,sum_sub_distrib]
  ring

theorem mixed_observe (A B E Y Z : Fin 3 → K) (c d : K) :
    c*pairRow (A-B) E =
      (mixedRow A E Y-mixedRow B E Z)-d*(pairRow A Y-pairRow B Z)+2*d*c*(∑ i,(A-B) i)-
      (mixedRow A (center3 E d) (center3 Y c)-mixedRow B (center3 E d) (center3 Z c)) := by
  rw [mixed_center,mixed_center,← pair_sub]
  simp only [Pi.sub_apply,sum_sub_distrib]
  ring

theorem pderiv_three (A : Fin 3 → R) (r : ℕ) :
    pderiv r (∏ i,A i) = singleRow (fun i => pderiv r (A i)) A := by
  rw [Fin.prod_univ_three,singleRow,triple,pderiv_mul,pderiv_mul]
  ring

theorem pderiv_single (A B : Fin 3 → R) (r : ℕ) :
    pderiv r (singleRow A B) = singleRow (fun i => pderiv r (A i)) B +
      mixedRow A (fun i => pderiv r (B i)) B := by
  simp only [singleRow,mixedRow,triple,map_add,pderiv_mul]
  ring

theorem geom_single (A B : Fin 3 → R) :
    geom (singleRow A B)=singleRow (geom ∘ A) (geom ∘ B) := by
  simp [singleRow,triple]

theorem geom_mixed (A B Y : Fin 3 → R) :
    geom (mixedRow A B Y)=mixedRow (geom ∘ A) (geom ∘ B) (geom ∘ Y) := by
  simp [mixedRow,triple]

end StanleyM3.Cross
end

-- === StanleyM3.Cross.CubicOrder ===
section
/-! Order estimates for products centered on one row. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
open StanleyM3.Disjoint (Series geom Close geom_zero geom_close geom_coeff geom_layer geom_pure
  geom_U geom_sub geom_plug mono_dvd)
open HFT.High (barR)
variable {n d r i j t k σ q : ℕ} {A B C' D : Series}
variable {Y Z L M U V W F G : TripleSeries}

def Low3 (n : ℕ) (U : TripleSeries) : Prop := ∀ i,X^n ∣ U i

theorem low3_zero (U : TripleSeries) : Low3 0 U := fun i => by simp

theorem Low3.mono (hu : Low3 n U) (hi : i≤n) : Low3 i U :=
  fun j => mono_dvd (hu j) hi

theorem Low3.dot (hu : Low3 n U) (hv : Low3 d V) : X^(n+d) ∣ dot3 U V := by
  unfold dot3
  exact dvd_sum fun i _ => times_low (hu i) (hv i)

theorem Low3.sum (hu : Low3 n U) : X^n ∣ ∑ i,U i := dvd_sum fun i _ => hu i

theorem triple_low (hu : Low3 n U) (hv : Low3 d V) (hw : Low3 r W) :
    X^(n+d+r) ∣ triple U V W :=
  dvd_add (dvd_add (times_low (times_low (hu 0) (hv 1)) (hw 2))
    (times_low (times_low (hu 1) (hv 2)) (hw 0)))
    (times_low (times_low (hu 2) (hv 0)) (hw 1))

theorem mixed_low (hu : Low3 n U) (hv : Low3 d V) (hw : Low3 r W) :
    X^(n+d+r) ∣ mixedRow U V W :=
  dvd_add (triple_low hu hv hw) (by rw [add_right_comm];exact triple_low hu hw hv)

theorem pair_low (hu : Low3 n U) (hv : Low3 d V) : X^(n+d) ∣ pairRow U V := by
  rw [show n + d = n + 0 + d by omega]
  exact mixed_low hu (low3_zero 1) hv

theorem triple_error (hu : Low3 n (U-V)) (hy : Low3 k Y) (hz : Low3 k Z)
    (hd : Low3 (n+k) (Y-Z)) : X^(n+2*k) ∣ singleRow U Y-singleRow V Z := by
  rw [single_sub,show n+2*k=n+k+k by omega]
  refine dvd_add (triple_low hu hy hy) (dvd_add ?_ ?_)
  · simpa only [zero_add] using triple_low (low3_zero V) hd hy
  simpa only [zero_add,show k+(n+k)=n+k+k by omega] using triple_low (low3_zero V) hz hd

theorem mixed_error (hu : Low3 n (U-V)) (hy : Low3 k Y) (hf : Low3 r F)
    (hd : Low3 (n+k) (Y-Z)) : X^(n+k+r) ∣ mixedRow U F Y-mixedRow V F Z := by
  rw [mixed_sub]
  exact dvd_add (by rw [add_right_comm];exact mixed_low hu hf hy)
    (by rw [add_comm];simpa only [zero_add] using mixed_low (low3_zero V) hf hd)

theorem same_error (hd : Low3 n (Y-Z)) (W : TripleSeries) :
    X^n ∣ singleRow W Y-singleRow W Z := by
  rw [single_sub,sub_self,show singleRow 0 Y=0 by simp [singleRow,triple],zero_add]
  exact dvd_add (by simpa using triple_low (low3_zero W) hd (low3_zero Y))
    (by simpa using triple_low (low3_zero W) (low3_zero Z) hd)

theorem dot_pair (hu : X^n ∣ ∑ i,U i) (hp : X^n ∣ pairRow U Y) : X^n ∣ dot3 U Y := by
  rw [pairRow_eq] at hp
  exact (dvd_sub_right (dvd_mul_of_dvd_left hu _)).mp hp

theorem vec_degree (h : ∀ i,(U i).natDegree ≤ n) : (∑ i,U i).natDegree ≤ n := by
  simp only [Fin.sum_univ_three]
  exact natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (h _) (h _)) (h _)

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Cubic ===
section
/-! Three bounds by centering the ordinary product on a single row. The second bound needs just one top derivative. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
open StanleyM3.Disjoint (Series geom Close geom_zero geom_close geom_coeff geom_layer geom_pure
  geom_U geom_sub geom_plug mono_dvd)
open HFT.High (barR)
variable {n d r i j t k σ q : ℕ} {A B C' D : Series}
variable {Y Z L M U V W F G : TripleSeries}

structure Cubic (k σ q j : ℕ) (U V Y Z : TripleSeries) : Prop where
  room : σ+k<j
  budget : j ≤ q
  unit : (Y 0).coeff 0=1
  nearby : Low3 k (center3 Y (Y 0))
  opposite : Low3 k (center3 Z (Y 0))
  pairs : Low3 q (Y-Z)
  low : Low3 σ (U-V)
  high : ∀ i,((U-V) i).natDegree≤j
  basic : X^(σ+2*k) ∣ singleRow U Y-singleRow V Z
  derived : X^(j+1) ∣ pairRow U Y-pairRow V Z

variable (h : Cubic k σ q j U V Y Z)
include h

theorem Cubic.centered :
    X^(σ+2*k) ∣ singleRow U (center3 Y (Y 0))-singleRow V (center3 Z (Y 0)) := by
  apply triple_error h.low h.nearby h.opposite
  rw [center_sub]
  exact h.pairs.mono (h.room.le.trans h.budget)

theorem Cubic.total : X^(σ+2*k) ∣ ∑ i,(U-V) i := by
  let n := min (σ+2*k) (j+1)
  have hh : X^n ∣ ∑ i,(U-V) i := by
    apply unit_cancel (show ((Y 0)^2).coeff 0=1 by rw [sq,Obstruction.mul_0,h.unit,one_mul])
    rw [single_observe]
    exact dvd_add (dvd_sub (mono_dvd h.centered (min_le_left ..))
      (mono_dvd h.basic (min_le_left ..))) (dvd_mul_of_dvd_right
        (mono_dvd h.derived (min_le_right ..)) _)
  by_cases hi : σ+2*k ≤ j+1
  · exact mono_dvd hh (le_min le_rfl hi)
  rw [low_degree hh ((vec_degree h.high).trans_lt (by unfold n;omega))]
  exact dvd_zero _

theorem Cubic.linear : X^(σ+2*k) ∣ pairRow U Y-pairRow V Z := by
  apply unit_cancel h.unit
  apply (dvd_add_left (dvd_sub h.centered h.basic)).mp
  rw [add_comm (Y 0*_ : Series),← single_observe]
  exact dvd_mul_of_dvd_right h.total _

theorem Cubic.mean : X^(min (σ+2*k) q) ∣ dot3 (U-V) Y := by
  apply dot_pair (mono_dvd h.total (min_le_left ..))
  have hv := h.linear
  rw [pair_sub_both] at hv
  apply (dvd_add_left _).mp (mono_dvd hv (min_le_left _ q))
  exact mono_dvd (pair_low (low3_zero V) h.pairs) (by omega)

theorem Cubic.mark (hr : r≤k) (hf : Low3 r (center3 F (F 0)))
    (hh : X^(σ+k+r) ∣ mixedRow U F Y-mixedRow V F Z) :
    X^(σ+k+r) ∣ dot3 (U-V) F := by
  have h₀ := mono_dvd h.total (show σ+k+r≤σ+2*k by omega)
  apply dot_pair h₀
  apply unit_cancel h.unit
  rw [mixed_observe U V F Y Z (Y 0) (F 0)]
  apply dvd_sub
  · exact dvd_add (dvd_sub hh (dvd_mul_of_dvd_right (mono_dvd h.linear (by omega)) _))
      (dvd_mul_of_dvd_right h₀ _)
  exact mixed_error h.low h.nearby hf (by
    rw [center_sub]
    exact h.pairs.mono (h.room.le.trans h.budget))

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Geometric ===
section
/-! Geometric profiles, the weighted jump and the paired large factors. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
open StanleyM3.Disjoint (Series geom Close geom_zero geom_close geom_coeff geom_layer geom_pure
  geom_U geom_sub geom_plug mono_dvd)
open HFT.High (barR)
variable {a s c k w H J d e δ j n i r t b D g σ q S : ℕ} {l h u v : Multiset RTree}
variable {x y W U : Fin 3 → RTree} {P : Fin 3 → List RTree} {T : List RTree}
variable {z z' : RTree} {u₀ v₀ i₀ t₀ b₀ : Fin 3}
variable {A B C' : Series} {Y Z L M F G : TripleSeries}
variable (p₀ : Mismatch a 3 s c k w H J d e δ l h u v x y W P)

def cutQ (x : Fin 3 → RTree) (i : Fin 3) := geom (x i).Q
def cutP (x : Fin 3 → RTree) (i : Fin 3) := geom (x i).P
def cutE (a j : ℕ) (x : Fin 3 → RTree) (i : Fin 3) := geom (slope (a-j) (x i))
def cutC (j : ℕ) (x : Fin 3 → RTree) (i : Fin 3) := geom (product (x i) j)
def gapE (a j : ℕ) (x y : Fin 3 → RTree) := cutE a j x-cutE a j y
def gapJ (J δ : ℕ) (x y : Fin 3 → RTree) (i : Fin 3) :=
  geom (underneath J δ (x i)).P-geom (underneath J δ (y i)).P
def cutB (a j r : ℕ) (x : Fin 3 → RTree) (i : Fin 3) :=
  geom (pderiv (a-r) (slope (a-j) (x i)))

theorem cutC_zero (x : Fin 3 → RTree) (j : ℕ) (i : Fin 3) : (cutC j x i).coeff 0=1 :=
  geom_zero (product_zero ..)

theorem cutP_zero (x : Fin 3 → RTree) (i : Fin 3) : (cutP x i).coeff 0=1 :=
  geom_zero (P_zero _)

theorem cutQ_zero (x : Fin 3 → RTree) (i : Fin 3) : (cutQ x i).coeff 0=1 :=
  geom_zero (((truncate_Q (x i)) _ (x i).order_pos).trans (P_zero _))

theorem cutP_bound (hx : z.order=d) : (geom z.P).natDegree≤d-1 :=
  geom_degree (hx ▸ Nat.le_sub_one_of_lt z.P_degree)

theorem cutP_hit (ho : z.order=z'.order) (hne : z≠z') :
    ∃ i,0 < i ∧ i+2≤z.order ∧ Hit i (geom z.P-geom z'.P) := by
  obtain ⟨i,hp,hb,h₀,hn,_⟩ := geometric_variation [] ho hne
  rw [← map_sub]
  exact ⟨i,hp,hb,X_pow_dvd_iff.mpr fun j hj => by rw [geom_coeff];exact (h₀ _ hj).1,
    by rw [geom_coeff];exact hn⟩

theorem cutE_bound (hx : z.order=a) (j : ℕ) :
    (geom (slope (a-j) z)).natDegree≤j :=
  geom_degree ((slope_bound hx _).trans (by omega))

theorem single_product (hx : univ.val.map x=l) (a j : ℕ) :
    geom (pderiv (a-j) (forest l)) = singleRow (cutE a j x) (cutQ x) := by
  rw [← hx,forest_list,pderiv_three,geom_single];rfl

theorem mixed_product (hx : univ.val.map x=l) (a j r : ℕ) :
    geom (pderiv (a-r) (pderiv (a-j) (forest l))) =
      singleRow (cutB a j r x) (cutQ x) + mixedRow (cutE a j x) (cutE a r x) (cutQ x) := by
  rw [← hx,forest_list,pderiv_three,pderiv_single,map_add,geom_single,geom_mixed];rfl

theorem head_product (hx : univ.val.map x=l) (ho : ∀ i,(x i).order=a)
    (j : ℕ) :
    geom (pderiv a (pderiv (a-j) (forest l))) = pairRow (cutE a j x) (cutQ x) := by
  have he : cutB a j 0 x=0 := by
    funext i
    rw [cutB,Nat.sub_zero,slope,MvPolynomial.pderiv_comm,top_deriv (ho i),
      MvPolynomial.pderiv_one,map_zero]
    rfl
  have hh : cutE a 0 x=1 := by
    funext i
    rw [cutE,Nat.sub_zero,slope,top_deriv (ho i),map_one]
    rfl
  simpa only [he,hh,singleRow,triple,Pi.zero_apply,zero_mul,zero_add,Nat.sub_zero,pairRow] using
    mixed_product hx a j 0

end StanleyM3.Cross
end

-- === StanleyM3.Cross.MismatchGap ===
section
/-! The first nonzero term of the new mark difference is carried by the new upper trees. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
open StanleyM3.Disjoint (Series geom Close geom_zero geom_close geom_coeff geom_layer geom_pure
  geom_U geom_sub geom_plug mono_dvd)
open HFT.High (barR)
variable {a s c k w H J d e δ j n i r t b D g σ q S : ℕ} {l h u v : Multiset RTree}
variable {x y W U : Fin 3 → RTree} {P : Fin 3 → List RTree} {T : List RTree}
variable {z z' : RTree} {u₀ v₀ i₀ t₀ b₀ : Fin 3}
variable {A B C' : Series} {Y Z L M F G : TripleSeries}
variable (p₀ : Mismatch a 3 s c k w H J d e δ l h u v x y W P)

structure First3 (n : ℕ) (F : TripleSeries) : Prop where
  low : Low3 n F
  sharp : ∃ i,Hit n (F i)

theorem first3_of_ne (hn : ∃ i,F i ≠ 0) : ∃ n,First3 n F := by
  let S := univ.filter fun i => F i ≠ 0
  obtain ⟨i,hi⟩ := hn
  obtain ⟨t,ht,hh⟩ := exists_min_image S (fun i => (F i).natTrailingDegree) ⟨i,by simp [S,hi]⟩
  refine ⟨_,?_,t,hit_exists (mem_filter.mp ht).2⟩
  intro j
  by_cases he : F j=0
  · rw [he];exact dvd_zero _
  exact mono_dvd (hit_exists he).1 (hh j (by simp [S,he]))

include p₀

theorem Mismatch.arrival (hz : z ∈ l+h) : (underneath J δ z).order=δ :=
  (p₀.arrives z hz).upper_order p₀.distance

theorem Mismatch.gap_degree (i : Fin 3) :
    (gapJ J δ x y i).natDegree≤δ-1 :=
  (natDegree_sub_le ..).trans (max_le (cutP_bound (p₀.arrival (p₀.left_mem i)))
    (cutP_bound (p₀.arrival (p₀.right_mem i))))

theorem Mismatch.first_gap : ∃ σ,0<σ ∧ σ<δ ∧ First3 σ (gapJ J δ x y) := by
  obtain ⟨i,hi⟩ := p₀.wrong
  obtain ⟨_,_,_,hh⟩ := cutP_hit ((p₀.arrival (p₀.left_mem i)).trans
    (p₀.arrival (p₀.right_mem i)).symm) hi
  obtain ⟨σ,hσ⟩ := first3_of_ne (F:=gapJ J δ x y) ⟨i,hh.ne⟩
  obtain ⟨j,hj⟩ := hσ.sharp
  have hv := hj.degree.trans (p₀.gap_degree j)
  have hp := p₀.distance
  refine ⟨σ,Nat.pos_of_ne_zero ?_,by omega,hσ⟩
  rintro rfl
  apply hj.2
  rw [gapJ,coeff_sub,geom_zero (P_zero _),geom_zero (P_zero _),sub_self]

theorem Mismatch.unpaired (i : Fin 3) :
    gapE a (J+δ) x y i = cutC J x i * gapJ J δ x y i +
      C ((cutP x i-cutP y i).coeff (J+δ))*X^(J+δ) := by
  have he := congrArg geom (p₀.reaches.unpaired i p₀.prior p₀.arrives)
  rw [map_sub,map_add,geom_layer,map_sub,map_sub,geom_plug _ ((p₀.arrival (p₀.left_mem i)).trans
    (p₀.arrival (p₀.right_mem i)).symm),add_comm] at he
  rw [gapE,Pi.sub_apply,cutE,cutE,← Nat.sub_sub]
  exact he

theorem Mismatch.jump (i : Fin 3) :
    Close (J+δ) (gapE a (J+δ) x y i) (cutC J x i * gapJ J δ x y i) := by
  rw [p₀.unpaired,Close,add_sub_cancel_left]
  exact dvd_mul_left _ _

theorem Mismatch.first_jump (hs : σ<δ) (hf : First3 σ (gapJ J δ x y)) :
    First3 σ (gapE a (J+δ) x y) := by
  have hv (i : Fin 3) := (p₀.jump i).mono (show σ+1 ≤ J+δ by omega)
  refine ⟨fun i => ((hv i).mono (Nat.le_succ _)).dvd (dvd_mul_of_dvd_right (hf.low i) _),?_⟩
  obtain ⟨i,hi⟩ := hf.sharp
  have hh := (Hit.unit (cutC_zero x J i)).mul hi
  rw [zero_add] at hh
  exact ⟨i,hh.congr (hv i).symm⟩

end StanleyM3.Cross
end

-- === StanleyM3.Cross.MismatchRoom ===
section
/-! Earlier columns stay paired. In the delayed case every diagonal also has order greater than three times k. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
open StanleyM3.Disjoint (Series geom Close geom_zero geom_close geom_coeff geom_layer geom_pure
  geom_U geom_sub geom_plug mono_dvd)
open HFT.High (barR)
variable {a s c k w H J d e δ j n i r t b D g σ q S : ℕ} {l h u v : Multiset RTree}
variable {x y W U : Fin 3 → RTree} {P : Fin 3 → List RTree} {T : List RTree}
variable {z z' : RTree} {u₀ v₀ i₀ t₀ b₀ : Fin 3}
variable {A B C' : Series} {Y Z L M F G : TripleSeries}
variable (p₀ : Mismatch a 3 s c k w H J d e δ l h u v x y W P)

include p₀

theorem Mismatch.paired_before (hb : b<J+δ) (i : Fin 3) :
    slope (a-b) (x i)=slope (a-b) (y i) := by
  have hh := p₀.half_J
  have hv := p₀.limit i
  by_cases he : b ≤ J
  · have hs := slope_agree ((p₀.same_J i).mono he) (by rw [p₀.left_order];omega)
      (p₀.diagonal_low i)
    rw [E_eq (p₀.left_order i),E_eq (p₀.right_order i)] at hs
    exact hs.eq_of_bound ((slope_bound (p₀.left_order i) _).trans_lt (by omega))
      ((slope_bound (p₀.right_order i) _).trans_lt (by omega))
  have h₀ := p₀.reaches.smaller_reach (show 0<b-J by omega) (by omega)
  have ht := (p₀.prior _ (p₀.left_mem i) _ (p₀.right_mem i)).mono (show b-J≤δ-1 by omega)
  rw [show a-b=a-J-(b-J) by omega]
  exact h₀.matched_eq i ht (by omega)

theorem Mismatch.same_E (hb : b<J+δ) : cutE a b x=cutE a b y := by
  funext i;rw [cutE,cutE,p₀.paired_before hb]

theorem Mismatch.same_B (hb : b<J+δ) : cutB a (J+δ) b x=cutB a (J+δ) b y := by
  funext i
  rw [cutB,cutB,slope,slope,MvPolynomial.pderiv_comm (a-b) _ (x i).Q,
    MvPolynomial.pderiv_comm (a-b) _ (y i).Q,
    show pderiv (a-b) (x i).Q=pderiv (a-b) (y i).Q from p₀.paired_before hb i]

theorem Mismatch.clear_B (hb : b ≤ J) : cutB a (J+δ) b x=0 := by
  funext i
  have hv := p₀.beyond
  have hh := (slope_bound (p₀.left_order i) (a-(J+δ))).trans_lt (show a-(a-(J+δ))<a-b by omega)
  rw [cutB,Connected.pderiv_of_degree hh,map_zero];rfl

theorem Mismatch.late_diag (hk : k<J) (i : Fin 3) : 3*k<orders x y i := by
  have hp := p₀.history.resolve_left (fun h => hk.ne h.1.symm)
  have hw := p₀.site.room_extra
  have he := p₀.site.weights i
  have hl : ∑ t ∈ univ.erase i,(heights k x i t-(H-e)) ≤ 2*d := by
    calc
      _ ≤ ∑ _ ∈ univ.erase i,d :=
        sum_le_sum fun t ht => (p₀.contact_lt_d (mem_erase.mp ht).1.symm).le
      _ = _ := by simp
  norm_num at hw
  omega

theorem Mismatch.delay (h : k<J) : d ≤ H ∧ k+d ≤ J :=
  p₀.history.resolve_left (fun he => h.ne he.1.symm)

theorem Mismatch.q_low (hq : ∀ i,q ≤ orders x y i) :
    Low3 q (cutQ x-cutQ y) := by
  intro i
  rw [Pi.sub_apply,cutQ,cutQ,← map_sub]
  exact geom_low ((p₀.diagonal i).1.mono (hq i))

theorem Mismatch.jump_degree (i : Fin 3) :
    (gapE a (J+δ) x y i).natDegree≤J+δ :=
  (natDegree_sub_le ..).trans (max_le (cutE_bound (p₀.left_order i) _)
    (cutE_bound (p₀.right_order i) _))

theorem Mismatch.short_delta : δ<k := p₀.short.trans_lt (p₀.reduced.trans_lt p₀.hlt)

theorem Mismatch.leading_jump (h : k<J) (i : Fin 3) :
    gapE a (J+δ) x y i=cutC J x i*gapJ J δ x y i := by
  have hh (t : Fin 3) : J+δ<orders x y t := by
    have he := p₀.delay h
    have hv := p₀.site.weights t
    have hw := p₀.site.room_extra
    have hl : ∑ i ∈ univ.erase t,(heights k x t i-(H-e)) ≤ 2*d := by
      calc
        _ ≤ ∑ _ ∈ univ.erase t,d :=
          sum_le_sum fun i hi => (p₀.contact_lt_d (mem_erase.mp hi).1.symm).le
        _ = _ := by simp
    norm_num at hw
    have := p₀.width
    have := p₀.short_delta
    omega
  rw [p₀.unpaired,cutP,cutP,← map_sub,geom_coeff,
    layers_agree (agree_sub.mpr (p₀.diagonal_low i)) (hh i),map_zero,map_zero,zero_mul,add_zero]

end StanleyM3.Cross
end

-- === StanleyM3.Cross.MismatchCubic ===
section
/-! Products of three genuine branches satisfy the centered cubic bounds. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
open StanleyM3.Disjoint (Series geom Close geom_zero geom_close geom_coeff geom_layer geom_pure
  geom_U geom_sub geom_plug mono_dvd)
open HFT.High (barR)
variable {a s c k w H J d e δ j n i r t b D g σ q S : ℕ} {l h u v : Multiset RTree}
variable {x y W U : Fin 3 → RTree} {P : Fin 3 → List RTree} {T : List RTree}
variable {z z' : RTree} {u₀ v₀ i₀ t₀ b₀ : Fin 3}
variable {A B C' : Series} {Y Z L M F G : TripleSeries}
variable (p₀ : Mismatch a 3 s c k w H J d e δ l h u v x y W P)

include p₀

theorem Mismatch.free_deriv : Agree (a+s+(J+δ)+1)
    (pderiv (a-(J+δ)) (core l h)) 0 := by
  have hh := p₀.core_low.pd (a-(J+δ))
  rw [map_zero] at hh
  have hv := p₀.beyond
  norm_num at hh
  exact hh.mono (by omega)

theorem Mismatch.cubic (hs : σ<δ) (hf : First3 σ (gapJ J δ x y))
    (hq : J+δ ≤ q) (hl : ∀ i,q ≤ orders x y i) :
    Cubic k σ q (J+δ) (cutE a (J+δ) x) (cutE a (J+δ) y) (cutQ x) (cutQ y) := by
  have hk := p₀.endpoint
  have hd := p₀.short_delta
  have ha := p₀.triple
  refine ⟨by omega,hq,cutQ_zero ..,?_,?_,p₀.q_low hl,(p₀.first_jump hs hf).low,p₀.jump_degree,
    ?_,?_⟩
  · intro i
    exact (geom_close (p₀.failure.pref.qagree p₀.toPair (by omega)
      (p₀.left_mem i) (p₀.left_mem 0)))
  · intro i
    exact (geom_close (p₀.rho_uniform 0 i).symm)
  · have he := geom_low (p₀.free_deriv.mono (show σ+2*k≤a+s+(J+δ)+1 by omega))
    rwa [core,map_sub,map_sub,single_product p₀.paired.left,single_product p₀.paired.right] at he
  have h₀ := p₀.free_deriv.pd a
  rw [map_zero] at h₀
  have he := geom_low (h₀.mono (show J+δ+1≤a+s+(J+δ)+1-a by omega))
  rwa [core,map_sub,map_sub,map_sub,head_product p₀.paired.left p₀.left_order,
    head_product p₀.paired.right p₀.right_order] at he

theorem Mismatch.repeated (hb : b ≤ J ∨ k<J) :
    X^(3*k) ∣ singleRow (cutB a (J+δ) b x) (cutQ x)-singleRow (cutB a (J+δ) b x) (cutQ y) := by
  rcases hb with hb|hb
  · simp [p₀.clear_B hb,singleRow,triple]
  exact same_error (p₀.q_low (fun i => (p₀.late_diag hb i).le)) _

theorem Mismatch.mixed (hb : b<J+δ) (hp : b ≤ J ∨ k<J)
    (hs : σ<δ) (hr : r ≤ k) (ht : r ≤ b) :
    X^(σ+k+r) ∣ mixedRow (cutE a (J+δ) x) (cutE a b x) (cutQ x) -
      mixedRow (cutE a (J+δ) y) (cutE a b x) (cutQ y) := by
  have hk := p₀.endpoint
  have hd := p₀.short_delta
  have hv := p₀.beyond
  have h₀ := p₀.free_deriv.pd (a-b)
  rw [map_zero] at h₀
  have h₁ := geom_low (h₀.mono (show σ+k+r ≤ a+s+(J+δ)+1-(a-b) by omega))
  rw [core,map_sub,map_sub,map_sub,mixed_product p₀.paired.left,mixed_product p₀.paired.right,
    ← p₀.same_E hb,← p₀.same_B hb,add_sub_add_comm] at h₁
  exact (dvd_add_right (mono_dvd (p₀.repeated hp) (by omega))).mp h₁

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Probe ===
section
/-! One functional for all the paired positions. Its values are kept as polynomials, without dividing by the common power. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
open StanleyM3.Disjoint (Series geom Close geom_zero geom_close geom_coeff geom_layer geom_pure
  geom_U geom_sub geom_plug mono_dvd)
open HFT.High (barR)
variable {a s c k w H J d e δ j n i r t b D g σ q S : ℕ} {l h u v : Multiset RTree}
variable {x y W U : Fin 3 → RTree} {P : Fin 3 → List RTree} {T : List RTree}
variable {z z' : RTree} {u₀ v₀ i₀ t₀ b₀ : Fin 3}
variable {A B C' : Series} {Y Z L M F G : TripleSeries}


structure Probe (a s c k w H J d e δ σ : ℕ) (l h u v : Multiset RTree)
    (x y W : Fin 3 → RTree) (P : Fin 3 → List RTree) : Prop
    extends Mismatch a 3 s c k w H J d e δ l h u v x y W P where
  start : 0<σ
  stop : σ<δ
  first : First3 σ (gapJ J δ x y)

theorem Mismatch.probe (p₀ : Mismatch a 3 s c k w H J d e δ l h u v x y W P) :
    ∃ σ,Probe a s c k w H J d e δ σ l h u v x y W P := by
  obtain ⟨σ,hσ,hδ,hf⟩ := p₀.first_gap
  exact ⟨σ,p₀,hσ,hδ,hf⟩

variable (p₀ : Probe a s c k w H J d e δ σ l h u v x y W P)
include p₀

theorem Probe.vector : First3 σ (gapE a (J+δ) x y) := p₀.first_jump p₀.stop p₀.first

theorem Probe.total : X^(σ+2*k) ∣ ∑ i,gapE a (J+δ) x y i :=
  (p₀.cubic p₀.stop p₀.first le_rfl p₀.limit).total

theorem Probe.mean (hq : ∀ i,q ≤ orders x y i) (hn : n ≤ σ+2*k) (ht : n≤q) :
    X^n ∣ dot3 (gapE a (J+δ) x y) (cutP x) := by
  have h₀ := (p₀.cubic p₀.stop p₀.first (le_max_left (J+δ) q)
    (fun i => max_le (p₀.limit i) (hq i))).mean
  have hv : Low3 a (cutQ x-cutP x) := by
    intro i
    have hh := geom_close (truncate_Q (x i))
    rw [p₀.left_order] at hh
    exact hh
  have he := p₀.vector.low.dot hv
  rw [show dot3 (gapE a (J+δ) x y) (cutQ x-cutP x) =
    dot3 (gapE a (J+δ) x y) (cutQ x)-dot3 (gapE a (J+δ) x y) (cutP x) by
      simp only [dot3,Pi.sub_apply,mul_sub,sum_sub_distrib]] at he
  have hk := p₀.triple
  exact (dvd_sub_right (mono_dvd h₀ (show n ≤ min (σ+2*k) (max (J+δ) q) by omega))).mp
    (mono_dvd he (by omega))

theorem Probe.test (hb : b<J+δ) (hp : b ≤ J ∨ k<J) (hr : r ≤ k) (ht : r ≤ b)
    (he : ∀ i,Close r (cutE a b x i) (cutE a b x 0)) :
    X^(σ+k+r) ∣ dot3 (gapE a (J+δ) x y) (cutE a b x) :=
  (p₀.cubic p₀.stop p₀.first le_rfl p₀.limit).mark hr he
    (p₀.mixed hb hp p₀.stop hr ht)

theorem Probe.zero_sum : (∑ i,gapJ J δ x y i)=0 := by
  have hδ := p₀.short
  have hv := p₀.start
  have hk := p₀.short_delta
  have hg (i : Fin 3) : Close (δ+1) (gapE a (J+δ) x y i)
      (cutC J x 0*gapJ J δ x y i) := by
    have hh := geom_close (p₀.trunks (p₀.left_mem i) (p₀.left_mem 0))
    exact ((p₀.jump i).mono (by have := p₀.endpoint;omega)).trans
      ((hh.times (p₀.first.low i)).mono (by omega))
  have hh := (Close.sum univ (fun i _ => hg i)).symm.dvd (mono_dvd p₀.total (by omega : δ+1 ≤ σ+2*k))
  rw [← mul_sum] at hh
  exact low_degree (unit_cancel (cutC_zero ..) hh)
    ((vec_degree p₀.gap_degree).trans_lt (by omega))

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Spacings ===
section
/-! Choosing three distinct indices with their closest pair first. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
open StanleyM3.Disjoint (Series geom Close geom_zero geom_close geom_coeff geom_layer geom_pure
  geom_U geom_sub geom_plug mono_dvd)
open HFT.High (barR)
variable {k n d j σ r t u s κ Δ i q : ℕ} {a b c : Fin 3}
variable {A B C' : Series} {F G Y Z L M : TripleSeries} {R' S' : Fin 3 → ℚ[X]}

structure Order3 (a b c : Fin 3) : Prop where
  ab : a≠b
  ac : a≠c
  bc : b≠c

theorem Order3.swap (h : Order3 a b c) : Order3 b a c := ⟨h.ab.symm,h.bc,h.ac⟩
theorem Order3.turn (h : Order3 a b c) : Order3 b c a := ⟨h.bc,h.ab.symm,h.ac.symm⟩

theorem Order3.all (h : Order3 a b c) : (univ : Finset (Fin 3)) = {a,b,c} := by
  apply Eq.symm
  apply eq_of_subset_of_card_le (subset_univ _)
  simp [h.ab,h.ac,h.bc]

theorem Order3.or (h : Order3 a b c) (i : Fin 3) : i=a ∨ i=b ∨ i=c := by
  have he := mem_univ i
  rwa [h.all,mem_insert,mem_insert,mem_singleton] at he

theorem Order3.sum {T : Type} [AddCommMonoid T] (h : Order3 a b c) (f : Fin 3 → T) :
    (∑ i,f i)=f a+f b+f c := by rw [h.all];simp [h.ab,h.ac,h.bc,add_assoc]

theorem Order3.center (h : Order3 a b c) (F Y : TripleSeries) :
    dot3 F Y=(∑ i,F i)*Y a + (F b*(Y b-Y a) + F c*(Y c-Y a)) := by
  rw [dot3,h.sum,h.sum];ring

theorem Hit.sub_high (h : Hit n (A-B)) (he : Close (n+1) A C') : Hit n (C'-B) :=
  h.congr (he.sub (Close.refl ..))

structure Spacing (Y : TripleSeries) (u r : ℕ) (a b c : Fin 3) : Prop extends Order3 a b c where
  sorted : u≤r
  branch : Hit r (Y b-Y a)
  far : Hit u (Y c-Y a)
  far' : Hit u (Y c-Y b)

theorem Spacing.swap (h : Spacing Y u r a b c) : Spacing Y u r b a c :=
  ⟨h.toOrder3.swap,h.sorted,h.branch.swap,h.far',h.far⟩

theorem Spacing.common (h : Spacing Y u r a b c) (i j : Fin 3) : Close u (Y i) (Y j) := by
  have h₁ (i) : Close u (Y i) (Y a) := by
    rcases h.or i with rfl|rfl|rfl
    · exact Close.refl ..
    · exact mono_dvd h.branch.1 h.sorted
    exact h.far.1
  exact (h₁ i).trans (h₁ j).symm

theorem Spacing.transfer (h : Spacing Y u r a b c) (hc : ∀ i,Close d (Y i) (Z i))
    (hr : r<d) : Spacing Z u r a b c :=
  ⟨h.toOrder3,h.sorted,h.branch.congr (((hc _).sub (hc _)).mono hr),
    h.far.congr (((hc _).sub (hc _)).mono (h.sorted.trans_lt hr)),
    h.far'.congr (((hc _).sub (hc _)).mono (h.sorted.trans_lt hr))⟩

theorem Spacing.mult (h : Spacing Y u r a b c) (hs : A.coeff 0=1) :
    Spacing (fun i => A*Y i) u r a b c := by
  refine ⟨h.toOrder3,h.sorted,?_,?_,?_⟩ <;> rw [← mul_sub]
  · simpa only [zero_add] using (Hit.unit hs).mul h.branch
  · simpa only [zero_add] using (Hit.unit hs).mul h.far
  simpa only [zero_add] using (Hit.unit hs).mul h.far'

theorem spacing_of_max (ho : Order3 a b c) (ha : Hit r (Y b-Y a))
    (hb : Hit u (Y c-Y a)) (hc : Hit t (Y c-Y b)) (hu : u≤r) (ht : t≤r) :
    Spacing Y u r a b c := by
  refine ⟨ho,hu,ha,hb,?_⟩
  rcases hu.eq_or_lt with he|he
  · have h₀ : Close u (Y c) (Y b) :=
      (show Close u (Y c) (Y a) from hb.1).trans (by rw [he];exact ha.swap.1)
    rwa [show u=t from le_antisymm (hc.bounds h₀) (ht.trans_eq he.symm)]
  exact (hb.swap.sub_high (show Close (u+1) (Y a) (Y b) from mono_dvd ha.swap.1 he)).swap

theorem spacing_exists (h : ∀ i j : Fin 3,i≠j→Y i ≠ Y j) :
    ∃ u r a b c,Spacing Y u r a b c := by
  let S := univ.filter fun z : Fin 3 × Fin 3 => z.1≠z.2
  have hs : S.Nonempty := ⟨(0,1),by simp [S]⟩
  obtain ⟨⟨a,b⟩,hab,hm⟩ := exists_max_image S
    (fun z => (Y z.2-Y z.1).natTrailingDegree) hs
  have he : a≠b := (mem_filter.mp hab).2
  obtain ⟨c,hc,hc'⟩ := third_index (by decide : 3≤3) he
  exact ⟨_,_,a,b,c,spacing_of_max ⟨he,hc.symm,hc'.symm⟩
    (hit_exists (sub_ne_zero.mpr (h _ _ he.symm))) (hit_exists (sub_ne_zero.mpr (h _ _ hc)))
    (hit_exists (sub_ne_zero.mpr (h _ _ hc'))) (hm (a,c) (by simp [S,hc.symm]))
      (hm (b,c) (by simp [S,hc'.symm]))⟩

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Test3 ===
section
/-! A functional vanishing to first order on the slopes has two minimal entries. The third records the difference of the two contact orders. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
open StanleyM3.Disjoint (Series geom Close geom_zero geom_close geom_coeff geom_layer geom_pure
  geom_U geom_sub geom_plug mono_dvd)
open HFT.High (barR)
variable {k n d j σ r t u s κ Δ i q : ℕ} {a b c : Fin 3}
variable {A B C' : Series} {F G Y Z L M : TripleSeries} {R' S' : Fin 3 → ℚ[X]}

structure Test3 (k σ u r : ℕ) (F Y : TripleSeries) (a b c : Fin 3) : Prop extends
    Spacing Y u r a b c where
  small : r<k
  vector : First3 σ F
  total : X^(σ+2*k) ∣ ∑ i,F i
  test : X^(σ+k+u) ∣ dot3 F Y

variable (h : Test3 k σ u r F Y a b c)
include h

theorem Test3.swap : Test3 k σ u r F Y b a c :=
  ⟨h.toSpacing.swap,h.small,h.vector,h.total,h.test⟩

theorem Test3.minor :
    X^(σ+k+u) ∣ F b*(Y b-Y a)+F c*(Y c-Y a) := by
  have hv := h.test
  rw [h.center] at hv
  have hu := h.sorted.trans_lt h.small
  exact (dvd_add_right (dvd_mul_of_dvd_left (mono_dvd h.total (by omega)) _)).mp hv

theorem Test3.second : Hit σ (F b) := by
  refine ⟨h.vector.low b,?_⟩
  intro hz
  have hu := h.sorted
  have hr := h.small
  have hb := step_low (h.vector.low b) hz
  have hc : X^(σ+1) ∣ F c := by
    apply cancel_low h.far
    rw [mul_comm (Y c-Y a)]
    exact (dvd_add_right (mono_dvd (times_low hb h.branch.1) (by omega))).mp
      (mono_dvd h.minor (by omega))
  have ha : X^(σ+1) ∣ F a := by
    have hh := h.total
    rw [h.sum] at hh
    exact (dvd_add_left hb).mp ((dvd_add_left hc).mp (mono_dvd hh (by omega)))
  obtain ⟨i,hi⟩ := h.vector.sharp
  have he : X^(σ+1) ∣ F i := by rcases h.or i with rfl|rfl|rfl <;> assumption
  exact Nat.not_succ_le_self _ (hi.bounds he)

theorem Test3.third : Hit (σ+(r-u)) (F c) := by
  have hu := h.sorted
  have hr := h.small
  apply h.far.factor
  rw [show u+(σ+(r-u))=σ+r by omega,mul_comm (Y c-Y a)]
  apply (h.second.mul h.branch).neg.congr
  apply Close.symm
  rw [Close,sub_neg_eq_add,add_comm (F c*_)]
  exact mono_dvd h.minor (by omega)

theorem Test3.entry_le (i : Fin 3) :
    ∃ n,σ ≤ n ∧ n ≤ σ+(r-u) ∧ Hit n (F i) := by
  rcases h.or i with rfl|rfl|rfl
  · exact ⟨σ,le_rfl,Nat.le_add_right ..,h.swap.second⟩
  · exact ⟨σ,le_rfl,Nat.le_add_right ..,h.second⟩
  exact ⟨_,Nat.le_add_right ..,le_rfl,h.third⟩

theorem Test3.gap {b' a' c' : Fin 3} (h' : Test3 k σ n t F Z a' b' c') :
    r-u=t-n := by
  obtain ⟨i,_,hi,hi'⟩ := h.entry_le c'
  obtain ⟨j,_,hj,hj'⟩ := h'.entry_le c
  have he := h.third.unique hj'
  have he' := h'.third.unique hi'
  omega

theorem Test3.square :
    Hit (σ+(u+r)) (dot3 F (fun i => (Y i-Y a)^2)) := by
  have hu := h.sorted
  have hr := h.small
  have hh := (h.second.mul h.branch).mul h.far'.swap
  rw [show σ+r+u=σ+(u+r) by omega] at hh
  apply hh.congr
  apply Close.symm
  have he := times_low h.minor h.far.1
  rw [Close,dot3,h.sum]
  convert mono_dvd he (show σ+(u+r)+1≤σ+k+u+u by omega) using 1
  ring

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Reverse3 ===
section
/-! Clearing the three denominators relates the reciprocal column to the square and the original column. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
open StanleyM3.Disjoint (Series geom Close geom_zero geom_close geom_coeff geom_layer geom_pure
  geom_U geom_sub geom_plug mono_dvd)
open HFT.High (barR)
variable {k n d j σ r t u s κ Δ i q : ℕ} {a b c : Fin 3}
variable {A B C' : Series} {F G Y Z L M : TripleSeries} {R' S' : Fin 3 → ℚ[X]}

def sides (Y : TripleSeries) := Y 0*Y 1+Y 1*Y 2+Y 2*Y 0

theorem reciprocal_identity (F Y : TripleSeries) (A : Series) :
    singleRow F Y = dot3 F (fun i => (Y i-A)^2) -
      ((∑ i,Y i)-2*A) * dot3 F Y + (sides Y-A^2)*∑ i,F i := by
  simp only [singleRow,triple,dot3,sides,Fin.sum_univ_three]
  ring

theorem dot_close (hf : Low3 σ F) (hc : ∀ i,Close n (Y i) (Z i)) :
    Close (σ+n) (dot3 F Y) (dot3 F Z) := by
  rw [Close,dot3,dot3,← sum_sub_distrib,pow_add]
  apply dvd_sum
  intro i _
  rw [← mul_sub]
  exact mul_dvd_mul (hf i) (hc i)

theorem reciprocal_high (ht : X^(σ+n) ∣ ∑ i,F i) (hf : Low3 σ F)
    (hy : ∀ i,Close u (Y i) A) (hn : n≤2*u)
    (hc : X^(σ+n) ∣ dot3 F Y) : X^(σ+n) ∣ singleRow F Y := by
  rw [reciprocal_identity F Y A]
  have hv : Low3 n (fun i => (Y i-A)^2) := by
    intro i
    dsimp only
    rw [sq]
    exact mono_dvd (times_low (hy i) (hy i)) (by omega)
  exact dvd_add (dvd_sub (hf.dot hv) (dvd_mul_of_dvd_right hc _)) (dvd_mul_of_dvd_right ht _)

theorem reciprocal_sum (Y F : TripleSeries) :
    singleRow (fun i => Y i*F i) Y=(Y 0*Y 1*Y 2)*∑ i,F i := by
  simp only [singleRow,triple,Fin.sum_univ_three];ring

theorem reciprocal_close (hc : ∀ i,Close n (Y i) (Z i)) (L : TripleSeries) :
    Close n (singleRow Y L) (singleRow Z L) :=
  (((hc 0).mul_right _).mul_right _).add (((hc 1).mul_right _).mul_right _) |>.add
    (((hc 2).mul_right _).mul_right _)

theorem common_square (hc : ∀ i,Close d (Y i) (Z i)) (hu : u ≤ d)
    (hy : ∀ i,Close u (Y i) (Y a)) (i : Fin 3) :
    Close (u+d) ((Y i-Y a)^2) ((Z i-Z a)^2) := by
  rw [Close,sq_sub_sq]
  have he := (hc i).sub (hc a)
  have hv : X^u ∣ Z i-Z a := (he.symm.mono hu).dvd (hy i)
  exact times_low (dvd_add (hy i) hv) he

theorem Test3.reverse (h : Test3 k σ u r F Y a b c) (hc : ∀ i,Close d (Y i) (Z i))
    (hr : r<d) (hz : ∀ i,(Z i).coeff 0=1)
    (hv : X^(σ+(u+r)+1) ∣ singleRow F Z) : Hit (σ+(u+r)) (dot3 F Z) := by
  have ht := h.sorted
  have hs := h.small
  have hh := h.square.congr ((dot_close h.vector.low (common_square hc (ht.trans hr.le)
    (fun i => h.common i a))).mono (by omega))
  have hp : ((∑ i,Z i)-2*Z a).coeff 0=1 := by
    rw [Fin.sum_univ_three,two_mul,coeff_sub,coeff_add,coeff_add,coeff_add,hz,hz,hz,hz]
    ring
  apply unit_hit hp
  apply hh.congr
  rw [Close]
  rw [reciprocal_identity F Z (Z a)] at hv
  exact (dvd_add_left (dvd_mul_of_dvd_right (mono_dvd h.total (by omega)) _)).mp hv

end StanleyM3.Cross
end

-- === StanleyM3.Cross.LastReverse ===
section
/-! The reciprocal condition at the last paired position, including the possible highest-layer correction at k. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
open StanleyM3.Disjoint (Series geom Close geom_zero geom_close geom_coeff geom_layer geom_pure
  geom_U geom_sub geom_plug mono_dvd)
open HFT.High (barR)
variable {a s c k w H J d e δ j n i r t b D g σ q S : ℕ} {l h u v : Multiset RTree}
variable {x y W U : Fin 3 → RTree} {P : Fin 3 → List RTree} {T : List RTree}
variable {z z' : RTree} {u₀ v₀ i₀ t₀ b₀ : Fin 3}
variable {A B C' : Series} {Y Z L M F G : TripleSeries}
variable (p₀ : Probe a s c k w H J d e δ σ l h u v x y W P)

theorem reciprocal_center {Y F : TripleSeries} {n r : ℕ}
    (hf : Low3 n F) (hc : ∀ i,Close r (Y i) (Y 0)) (hs : X^(n+r) ∣ ∑ i,F i) :
    X^(n+r) ∣ singleRow F Y := by
  have h₀ (i j t : Fin 3) : Close (n+r) (F i*Y j*Y t) (F i*Y 0*Y 0) := by
    rw [Close,mul_assoc,mul_assoc,← mul_sub]
    exact times_low (hf i) ((hc j).mul (hc t))
  apply (((h₀ 0 1 2).add (h₀ 1 2 0)).add (h₀ 2 0 1)).dvd
  rw [← add_mul,← add_mul,← add_mul,← add_mul,← Fin.sum_univ_three]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hs _) _

theorem reciprocal_linear (F G Y : TripleSeries) :
    singleRow (F-G) Y = singleRow F Y-singleRow G Y := by
  simp only [singleRow,triple,Pi.sub_apply];ring

theorem degree_sum {G : TripleSeries} {r n : ℕ}
    (h : ∀ i,(G i).natDegree≤r) (h' : ∀ i,(F i).natDegree≤n) :
    (dot3 G F).natDegree≤r+n :=
  vec_degree (U:=fun i => G i*F i) (fun i =>
    natDegree_mul_le.trans (Nat.add_le_add (h i) (h' i)))

include p₀

theorem Probe.weighted_zero (he : J=k) : dot3 (cutC J x) (gapJ J δ x y)=0 := by
  have hh := Close.sum univ (fun i _ => p₀.jump i)
  have hd := p₀.short_delta
  have h₁ := hh.symm.dvd (mono_dvd p₀.total (by omega : J+δ ≤ σ+2*k))
  have h₂ := degree_sum (G:=cutC J x) (fun i =>
    geom_degree (trunk_degree (p₀.present_J _ (p₀.left_mem i)))) p₀.gap_degree
  exact low_degree h₁ (h₂.trans_lt (by have := p₀.distance;omega))

theorem Probe.last_reciprocal {u' r' : ℕ} (hr : r'<k) (hu : u'≤r')
    (hc : ∀ i,Close u' (cutC J x i) (cutC J x 0)) :
    X^(σ+(u'+r')+1) ∣ singleRow (gapE a (J+δ) x y) (cutC J x) := by
  let A := fun i => cutC J x i*gapJ J δ x y i
  have he : singleRow A (cutC J x)=0 := by
    unfold A
    rw [reciprocal_sum,p₀.zero_sum,mul_zero]
  rcases p₀.endpoint.eq_or_lt with hh|hh
  · let F := gapE a (J+δ) x y - A
    have hf : Low3 (σ+r'+1) F := by
      intro i
      exact mono_dvd (p₀.jump i) (by have := p₀.stop;omega)
    have hs : X^(σ+r'+1+u') ∣ ∑ i,F i := by
      simp only [F,Pi.sub_apply,sum_sub_distrib,A]
      rw [← dot3,p₀.weighted_zero hh.symm,sub_zero]
      exact mono_dvd p₀.total (by omega)
    have h₀ := reciprocal_center hf hc hs
    rw [show σ+r'+1+u'=σ+(u'+r')+1 by omega,reciprocal_linear,he,sub_zero] at h₀
    exact h₀
  rw [show gapE a (J+δ) x y=A from funext (p₀.leading_jump hh),he]
  exact dvd_zero _

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Stage ===
section
/-! The three geometric contact orders at a paired record. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
open StanleyM3.Disjoint (Series geom Close geom_zero geom_close geom_coeff geom_layer geom_pure
  geom_U geom_sub geom_plug mono_dvd)
open HFT.High (barR)
variable {a s c k w H J d e δ j n i r t b D g σ q S : ℕ} {l h u v : Multiset RTree}
variable {x y W U : Fin 3 → RTree} {P : Fin 3 → List RTree} {T : List RTree}
variable {z z' : RTree} {u₀ v₀ i₀ t₀ b₀ : Fin 3}
variable {A B C' : Series} {Y Z L M F G : TripleSeries}
variable {α β κ K h₀ d₀ : ℕ} {W₀ : Fin 3 → RTree} {P₀ : Fin 3 → List RTree}

structure Stage (a k K d e α β : ℕ) (x : Fin 3 → RTree) : Prop where
  width : d ≤ k
  endpoint : k ≤ K
  bound : e ≤ α
  low : 0 < α
  order : α ≤ β
  high : β < d
  leading : ∀ i,Close d (cutE a K x i) (cutC K x i)
  spacing : ∃ i t b,Spacing (cutE a K x) α β i t b

variable (f : Record a 3 s c k w H K d e l h u v x y W P)
include f

theorem Record.profile_contact (hi : i₀ ≠ t₀) :
    ∃ j,e ≤ j ∧ j < d ∧ Hit j (cutC K x i₀-cutC K x t₀) := by
  obtain ⟨j,hp,hb,hj⟩ := cutP_hit ((f.size i₀).trans (f.size t₀).symm) (f.inj.ne hi)
  have h₀ := (Hit.unit (geom_zero (off_zero (P i₀)))).mul hj
  rw [zero_add] at h₀
  rw [f.size] at hb
  have hv : Hit j (cutC K x i₀-cutC K x t₀) := by
    apply h₀.congr
    rw [cutC,cutC,f.left_trunk,f.left_trunk,map_mul,map_mul,mul_sub]
    exact (Close.refl ..).sub (((geom_close (f.earlier i₀ t₀)).mono (by omega)).mul_right _)
  exact ⟨j,hv.bounds (geom_close (f.trunks (f.left_mem i₀) (f.left_mem t₀))),by omega,hv⟩

theorem Record.stage : ∃ α β,Stage a k K d e α β x := by
  obtain ⟨α,β,i,t,b,hh⟩ := spacing_exists (Y:=cutC K x) fun i t hi => by
    obtain ⟨_,_,_,he⟩ := f.profile_contact hi
    exact sub_ne_zero.mp he.ne
  obtain ⟨_,h₀,_,hp⟩ := f.profile_contact hh.ac.symm
  obtain ⟨_,_,h₁,hq⟩ := f.profile_contact hh.ab.symm
  have hα := h₀.trans_eq (hp.unique hh.far)
  have hβ := (hh.branch.unique hq).trans_lt h₁
  have hc : ∀ i,Close d (cutE a K x i) (cutC K x i) :=
    fun i => geom_close (f.first (f.left_mem i))
  exact ⟨α,β,f.width,f.endpoint,hα,f.positive_e.trans_le hα,hh.sorted,hβ,hc,
    i,t,b,hh.transfer (fun i => (hc i).symm) hβ⟩

omit f
variable (g₀ : Stage a k K d₀ h₀ α β x)
include g₀

theorem Stage.beta_lt : β<k := g₀.high.trans_le g₀.width

theorem Stage.alpha_lt : α<k := g₀.order.trans_lt g₀.beta_lt

theorem Stage.contact (i t : Fin 3) : Close α (cutE a K x i) (cutE a K x t) := by
  obtain ⟨_,_,_,hh⟩ := g₀.spacing
  exact hh.common i t

theorem Stage.trunks (i t : Fin 3) : Close α (cutC K x i) (cutC K x t) := by
  obtain ⟨_,_,_,hh⟩ := g₀.spacing
  exact (hh.transfer g₀.leading g₀.high).common i t

theorem Stage.varies :
    ∃ i t,(cutC K x i).coeff α ≠ (cutC K x t).coeff α := by
  obtain ⟨a,b,c,hh⟩ := g₀.spacing
  exact ⟨c,a,by
    rw [← sub_ne_zero,← coeff_sub]
    exact (hh.transfer g₀.leading g₀.high).far.2⟩


variable (p₀ : Probe a s c k w H J d e δ σ l h u v x y W P)
include p₀

theorem Stage.test (hb : K ≤ J) :
    X^(σ+k+α) ∣ dot3 (gapE a (J+δ) x y) (cutE a K x) :=
  p₀.test (by have := p₀.distance;omega) (.inl hb) g₀.alpha_lt.le
    (g₀.alpha_lt.le.trans g₀.endpoint) (fun i => g₀.contact i 0)

theorem Stage.test3 (hb : K ≤ J) :
    ∃ i t b,Test3 k σ α β (gapE a (J+δ) x y) (cutE a K x) i t b := by
  obtain ⟨i,t,b,hh⟩ := g₀.spacing
  exact ⟨i,t,b,hh,g₀.beta_lt,p₀.vector,p₀.total,g₀.test p₀ hb⟩

theorem Stage.reverse (hb : K ≤ J)
    (hv : X^(σ+(α+β)+1) ∣ singleRow (gapE a (J+δ) x y) (cutC K x)) :
    Hit (σ+(α+β)) (dot3 (gapE a (J+δ) x y) (cutC K x)) := by
  obtain ⟨_,_,_,hh⟩ := g₀.test3 p₀ hb
  exact hh.reverse g₀.leading g₀.high (cutC_zero x K) hv

omit g₀ in
theorem Probe.last (h : Stage a k J d e α β x) :
    Hit (σ+(α+β)) (dot3 (gapE a (J+δ) x y) (cutC J x)) :=
  h.reverse p₀ le_rfl (p₀.last_reciprocal h.beta_lt h.order (fun i => h.trunks i 0))

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Witness ===
section
/-! Constant columns and the lowest coefficient functional. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
open StanleyM3.Disjoint (Series geom Close geom_zero geom_close geom_coeff geom_layer geom_pure
  geom_U geom_sub geom_plug mono_dvd)
open HFT.High (barR)
variable {k n d j σ r t u s κ Δ i q : ℕ} {a b c : Fin 3}
variable {A B C' : Series} {F G Y Z L M : TripleSeries} {R' S' : Fin 3 → ℚ[X]}

abbrev Const3 := Fin 3 → ℚ[X]

def iso (G : Const3) : TripleSeries := fun i => C (G i)
def cells (Y : TripleSeries) (n : ℕ) : Const3 := fun i => (Y i).coeff n
def pi0 (F : TripleSeries) (σ : ℕ) := iso (cells F σ)
def sigma0 (F : TripleSeries) (σ : ℕ) (Y : TripleSeries) := dot3 (pi0 F σ) Y
def phi (F : TripleSeries) (G : Const3) := dot3 F (iso G)
def spike (F : TripleSeries) (σ : ℕ) (b c : Fin 3) :=
  pi0 F σ b * F c-F b*pi0 F σ c

theorem const_sum (F : TripleSeries) (n : ℕ) :
    ∑ i,pi0 F n i=C ((∑ i,F i).coeff n) := by
  rw [finsetSum_coeff,map_sum];rfl

theorem const_coeff (F : TripleSeries) (n : ℕ) (G : Const3) :
    sigma0 F n (iso G) = C ((phi F G).coeff n) := by
  simp only [sigma0,dot3,pi0,iso,cells,phi,finsetSum_coeff,coeff_mul_C,map_sum,map_mul]

theorem sigma_coeff (F : TripleSeries) (n : ℕ) (Y : TripleSeries) (j : ℕ) :
    (sigma0 F n Y).coeff j=(phi F (cells Y j)).coeff n := by
  simp only [sigma0,dot3,pi0,iso,cells,phi,finsetSum_coeff,coeff_mul_C,coeff_C_mul]

theorem spike_formula (ho : Order3 a b c) (hs : X^(σ+1) ∣ ∑ i,F i) (Y : TripleSeries) :
    pi0 F σ b * dot3 F Y = F b*sigma0 F σ Y + spike F σ b c*(Y c-Y a) +
      pi0 F σ b * (∑ i,F i) * Y a := by
  have he := const_sum F σ
  rw [X_pow_dvd_iff.mp hs _ (Nat.lt_succ_self _),map_zero] at he
  rw [sigma0,ho.center,ho.center (pi0 F σ),he,spike]
  ring

theorem const_hit {b : ℚ[X]} (hb : b≠0) : Hit 0 (C b) :=
  ⟨by simp,by rw [coeff_C_zero];exact hb⟩

theorem Hit.by_C {b : ℚ[X]} (h : Hit n A) (hb : b≠0) : Hit n (C b*A) := by
  simpa only [zero_add] using (const_hit hb).mul h

theorem Hit.at_C (h : Hit σ (F b)) : Hit 0 (pi0 F σ b) := const_hit h.2

theorem kill_coefficient (h : X^(n+1) ∣ phi F R') :
    sigma0 F n (iso R')=0 := by
  rw [const_coeff,X_pow_dvd_iff.mp h _ (Nat.lt_succ_self _),map_zero]

theorem spike_hit (ho : Order3 a b c) (ht : X^(σ+2*k) ∣ ∑ i,F i)
    (hb : Hit σ (F b)) (hp : 0<κ) (hk : κ<k)
    (hh : Hit (σ+κ) (phi F R')) :
    Hit (σ+κ) (spike F σ b c) ∧ R' c≠R' a := by
  have he := spike_formula ho (mono_dvd ht (by omega : σ+1 ≤ σ+2*k)) (iso R')
  rw [kill_coefficient (mono_dvd hh.1 (by omega)),mul_zero,zero_add] at he
  have hs := (hb.at_C.mul hh)
  rw [zero_add] at hs
  have hv : Hit (σ+κ) (spike F σ b c * C (R' c-R' a)) := by
    apply hs.congr
    rw [Close,phi,he,iso,iso,map_sub,add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (mono_dvd ht (by omega)) _) _
  have hn : R' c ≠ R' a := by
    intro h
    exact hv.ne (by rw [h,sub_self,map_zero,mul_zero])
  rw [mul_comm] at hv
  exact ⟨(const_hit (sub_ne_zero.mpr hn)).factor (by rwa [zero_add]),hn⟩

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Kernel3 ===
section
/-! Intrinsic positive order of a nonconstant column on three rows. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
open StanleyM3.Disjoint (Series geom Close geom_zero geom_close geom_coeff geom_layer geom_pure
  geom_U geom_sub geom_plug mono_dvd)
open HFT.High (barR)
variable {k n d j σ r t u s κ Δ i q : ℕ} {a b c : Fin 3}
variable {A B C' : Series} {F G Y Z L M : TripleSeries} {R' S' : Fin 3 → ℚ[X]}

structure Kernel3 (k σ κ : ℕ) (F : TripleSeries) : Prop where
  lower : 0<κ
  upper : κ<k
  total : X^(σ+2*k) ∣ ∑ i,F i
  pivot : ∃ a b c,Order3 a b c ∧ Hit σ (F b) ∧ Hit (σ+κ) (spike F σ b c)

theorem to_kernel (hf : First3 σ F) (ht : X^(σ+2*k) ∣ ∑ i,F i)
    (hp : 0<κ) (hk : κ<k) (h : Hit (σ+κ) (phi F R')) : Kernel3 k σ κ F := by
  obtain ⟨b,hb⟩ := hf.sharp
  obtain ⟨a,c,ho⟩ : ∃ a c,Order3 a b c := by
    have ho : Order3 0 1 2 := ⟨by decide,by decide,by decide⟩
    rcases ho.or b with rfl|rfl|rfl
    · exact ⟨_,_,ho.swap⟩
    · exact ⟨_,_,ho⟩
    exact ⟨_,_,ho.turn⟩
  exact ⟨hp,hk,ht,a,b,c,ho,hb,(spike_hit ho ht hb hp hk h).1⟩

variable (h : Kernel3 k σ κ F)
include h

theorem Kernel3.unique (hp : 0<n) (hk : n<k) (hn : Hit (σ+n) (phi F R')) :
    n=κ := by
  obtain ⟨a,b,c,ho,hb,hs⟩ := h.pivot
  exact Nat.add_left_cancel ((spike_hit ho h.total hb hp hk hn).1.unique hs)

theorem Kernel3.null (hY : ∀ i j,Close u (Y i) (Y j)) (hn : n ≤ κ+u) (hn' : n≤2*k)
    (hy : X^(σ+n) ∣ dot3 F Y) : X^n ∣ sigma0 F σ Y := by
  obtain ⟨a,b,c,ho,hb,hs⟩ := h.pivot
  have hp := h.upper
  have he := dvd_mul_of_dvd_right hy (pi0 F σ b)
  rw [spike_formula ho (mono_dvd h.total (by omega : σ+1≤σ+2*k))] at he
  apply cancel_low hb
  exact (dvd_add_left (mono_dvd (times_low hs.1 (hY c a)) (by omega))).mp
    ((dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (mono_dvd h.total (by omega)) _) _)).mp he)

theorem Kernel3.reverse (hY : ∀ i j,Close u (Y i) (Y j)) (hn : n ≤ κ+u) (hn' : n≤2*k)
    (hy : X^n ∣ sigma0 F σ Y) : X^(σ+n) ∣ dot3 F Y := by
  obtain ⟨a,b,c,ho,hb,hs⟩ := h.pivot
  have hp := h.upper
  apply cancel_low hb.at_C
  rw [zero_add,spike_formula ho (mono_dvd h.total (by omega : σ+1≤σ+2*k))]
  exact dvd_add (dvd_add (times_low hb.1 hy)
    (mono_dvd (times_low hs.1 (hY c a)) (by omega)))
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (mono_dvd h.total (by omega)) _) _)

theorem Kernel3.critical (hp : 0<n) (hn : n<k) (ht : Hit (σ+n) (phi F (cells Y u)))
    (hY : ∀ i j,Close u (Y i) (Y j)) (hu : u<k)
    (he : X^(σ+(u+n)+1) ∣ dot3 F Y) : Hit (u+n) (sigma0 F σ Y) := by
  have hx := h.unique hp hn ht
  subst n
  obtain ⟨a,b,c,ho,hb,hs⟩ := h.pivot
  have hv := (spike_hit ho h.total hb hp hn ht).2
  have hz : Hit u (Y c-Y a) := ⟨hY c a,by rw [coeff_sub];exact sub_ne_zero.mpr hv⟩
  have ht' := (hs.mul hz).neg
  rw [show σ+κ+u=σ+(u+κ) by omega] at ht'
  apply hb.factor
  apply ht'.congr
  apply Close.symm
  rw [Close,sub_neg_eq_add]
  have hf := dvd_mul_of_dvd_right he (pi0 F σ b)
  rw [spike_formula ho (mono_dvd h.total (by omega : σ+1≤σ+2*k))] at hf
  exact (dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
    (mono_dvd h.total (by omega)) _) _)).mp hf

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Dot ===
section
/-! Pointwise operations on the three columns and their weighted sums. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
open StanleyM3.Disjoint (Series geom Close geom_zero geom_close geom_coeff geom_layer geom_pure
  geom_U geom_sub geom_plug mono_dvd)
open HFT.High (barR)
variable {k n d j σ r t u s κ Δ i q : ℕ} {a b c : Fin 3}
variable {A B C' : Series} {F G Y Z L M : TripleSeries} {R' S' : Fin 3 → ℚ[X]}

def Flat (n : ℕ) (Y : TripleSeries) := ∀ i j,Close n (Y i) (Y j)
def copyS (A : Series) (_ : Fin 3) := A
def cell (Y : TripleSeries) (n : ℕ) := fun i => C ((Y i).coeff n)*X^n

theorem dot_add (F Y Z : TripleSeries) : dot3 F (Y+Z)=dot3 F Y+dot3 F Z := by
  simp only [dot3,Pi.add_apply,mul_add,sum_add_distrib]

theorem dot_sub (F Y Z : TripleSeries) : dot3 F (Y-Z)=dot3 F Y-dot3 F Z := by
  simp only [dot3,Pi.sub_apply,mul_sub,sum_sub_distrib]

theorem dot_mul (F Y : TripleSeries) (A : Series) :
    dot3 F (fun i => Y i*A) = dot3 F Y*A := by
  simp only [dot3,sum_mul,mul_assoc]

theorem dot_scale (F Y : TripleSeries) (A : Series) :
    dot3 F (fun i => A*Y i) = A*dot3 F Y := by
  simp only [dot3,mul_sum,mul_left_comm A]

theorem dot_copy (F : TripleSeries) (A : Series) :
    dot3 F (copyS A) = (∑ i,F i)*A := by
  rw [dot3,sum_mul];rfl

theorem dot_cell (F Y : TripleSeries) (n : ℕ) :
    dot3 F (cell Y n)=phi F (cells Y n)*X^n := dot_mul F (iso (cells Y n)) _

theorem dot_translate (h : ∀ i j,Y i-Y j=Z i-Z j) (ht : X^n ∣ ∑ i,F i) :
    Close n (dot3 F Y) (dot3 F Z) := by
  have he : Y-Z=copyS (Y 0-Z 0) := by
    funext i
    rw [Pi.sub_apply,copyS]
    linear_combination h i 0
  rw [Close,← dot_sub,he,dot_copy]
  exact dvd_mul_of_dvd_left ht _

theorem dot_cell_shift (hh : Hit n (dot3 F (cell Y k))) :
    k ≤ n ∧ Hit (n-k) (phi F (cells Y k)) := by
  rw [dot_cell,mul_comm] at hh
  have hk := hh.bounds (dvd_mul_right _ _)
  refine ⟨hk,?_⟩
  apply Hit.factor (A:=(X:Series)^k) (n:=k)
    ⟨dvd_refl _,by rw [coeff_X_pow,ite_eq_left rfl];exact one_ne_zero⟩
  rwa [Nat.add_sub_of_le hk]

theorem Flat.mono (h : Flat n Y) (hi : i≤n) : Flat i Y := fun j t => (h j t).mono hi

theorem Flat.mul (hY : Flat n Y) (hZ : Flat n Z) : Flat n (Y*Z) :=
  fun i j => (hY i j).mul (hZ i j)

theorem Flat.add (hY : Flat n Y) (hZ : Flat n Z) : Flat n (Y+Z) :=
  fun i j => (hY i j).add (hZ i j)

theorem Flat.sub (hY : Flat n Y) (hZ : Flat n Z) : Flat n (Y-Z) :=
  fun i j => (hY i j).sub (hZ i j)

theorem Flat.cancel (h : Flat n (Y*Z)) (hY : Flat n Y) (hy : ∀ i,(Y i).coeff 0=1) :
    Flat n Z :=
  fun i j => (h i j).left_cancel (hY i j) ((hy i).trans_ne one_ne_zero)

theorem Flat.coeff (h : Flat n Y) (hj : j<n) (i t : Fin 3) : (Y i).coeff j=(Y t).coeff j :=
  (h i t).coeff hj

theorem Flat.cell (h : Flat n Y) (j : ℕ) : Flat n (cell Y j) := by
  intro i t
  unfold Cross.cell
  by_cases hj : j<n
  · rw [h.coeff hj];exact Close.refl ..
  exact Close.of_dvd (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)
    (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)

theorem Flat.transfer (h : Flat n Y) (hc : ∀ i,Close n (Y i) (Z i)) : Flat n Z :=
  fun i j => (hc i).symm.trans ((h i j).trans (hc j))

theorem Flat.dot (hY : Flat n Y) (ht : X^(σ+n) ∣ ∑ i,F i) (hf : Low3 σ F) :
    X^(σ+n) ∣ dot3 F Y := by
  apply (dot_close hf (Z:=copyS (Y 0)) (fun i => hY i 0)).dvd
  rw [dot_copy]
  exact dvd_mul_of_dvd_left ht _

end StanleyM3.Cross
end

-- === StanleyM3.Cross.RootValue ===
section
/-! At the initial record the changing part of the slope consists of the path product and the kth omitted coefficient. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
open StanleyM3.Disjoint (Series geom Close geom_zero geom_close geom_coeff geom_layer geom_pure
  geom_U geom_sub geom_plug mono_dvd)
open HFT.High (barR)
variable {a s c k w H J d e δ j n i r t b D g σ q S : ℕ} {l h u v : Multiset RTree}
variable {x y W U : Fin 3 → RTree} {P : Fin 3 → List RTree} {T : List RTree}
variable {z z' : RTree} {u₀ v₀ i₀ t₀ b₀ : Fin 3}
variable {A B C' : Series} {Y Z L M F G : TripleSeries}
variable {α β κ K h₀ d₀ : ℕ} {W₀ : Fin 3 → RTree} {P₀ : Fin 3 → List RTree}
variable (p₀ : Probe a s c k w H J d e δ σ l h u v x y W P)
variable (g₀ : Stage a k k d₀ h₀ α β x)

theorem Opening.initial_marks (h : Opening a 3 s c k w H l h u v x y) (i t : Fin 3) :
    cutE a k x i-cutE a k x t=(cutC k x i+cell (cutP x) k i)-
      (cutC k x t+cell (cutP x) k t) := by
  obtain ⟨d,W,T,f⟩ := h.frames
  have he := congrArg geom (h.slope_sub (h.left_mem t) (h.left_mem i))
  rw [f.shape,f.shape,tag,tag,map_sub,map_add,map_sub,geom_layer,geom_layer,map_sub,
    geom_plug _ ((f.size i).trans (f.size t).symm)] at he
  rw [cutE,cutE,he,cutC,cutC,f.trunk h.half.le h.left_order f.left,
    f.trunk h.half.le h.left_order f.left,map_mul,map_mul,cell,cell,cutP,cutP]
  ring

include p₀

theorem Probe.profile_flat : Flat k (cutP x) := by
  intro i t
  exact geom_close (fun j hj => p₀.failure.pref j hj _ (p₀.left_mem i) _ (p₀.left_mem t))

include g₀

theorem Probe.theta (hc : Hit (σ+(α+β)) (dot3 (gapE a (J+δ) x y) (cutC k x))) :
    k ≤ α+β ∧ Hit (σ+(α+β-k)) (phi (gapE a (J+δ) x y) (cells (cutP x) k)) := by
  let F := gapE a (J+δ) x y
  have ht := g₀.test p₀ p₀.endpoint
  have hv := g₀.beta_lt
  have hu := g₀.order
  have hd : X^(σ+(α+β)+1) ∣ dot3 F (cutC k x+cell (cutP x) k) := by
    apply (dot_translate (Y:=cutE a k x) (Z:=cutC k x+cell (cutP x) k)
      p₀.initial_marks (mono_dvd p₀.total (by omega : σ+(α+β)+1 ≤ σ+2*k))).symm.dvd
    exact mono_dvd ht (by omega)
  rw [dot_add,add_comm (dot3 F _)] at hd
  have hh : Hit (σ+(α+β)) (dot3 F (cell (cutP x) k)) := by
    apply hc.neg.congr
    apply Close.symm
    rw [Close,sub_neg_eq_add];exact hd
  have hl : k≤α+β := by
    have hm : Low3 k (cell (cutP x) k) := fun i => dvd_mul_left _ _
    have hi := hh.bounds (p₀.vector.low.dot hm)
    omega
  refine ⟨hl,?_⟩
  rw [show σ+(α+β-k)=σ+(α+β)-k by omega]
  exact (dot_cell_shift hh).2


omit g₀ in
theorem Probe.project (h : Stage a k J d e α β x) {γ : Const3} (hκ : κ<α)
    (hh : Hit (σ+κ) (phi (gapE a (J+δ) x y) γ)) :
    Hit (σ+κ) (phi (gapJ J δ x y) γ) := by
  have hσ := p₀.stop
  have hk := p₀.endpoint
  have ht := h.alpha_lt
  apply unit_hit (cutC_zero x J 0)
  apply hh.congr
  rw [phi,phi,dot3,dot3,mul_sum]
  apply Close.sum
  intro i _
  rw [← mul_assoc]
  exact (((p₀.jump i).mono (by omega)).trans
    (((h.trunks i 0).times (p₀.first.low i)).mono (by omega))).mul_right _

omit g₀ in
theorem Probe.index_bound (h : Stage a k J d e α β x) {γ : Const3} (hκ : κ<α)
    (hh : Hit (σ+κ) (phi (gapE a (J+δ) x y) γ)) : σ+κ<δ := by
  have hv := (p₀.project h hκ hh).degree
  have ht : ∀ i,(iso γ i).natDegree≤0 := fun i => by simp [iso]
  have he := degree_sum p₀.gap_degree ht
  have hp := p₀.distance
  exact lt_of_le_of_lt (hv.trans he) (by omega)

end StanleyM3.Cross
end

-- === StanleyM3.Cross.RootRoom ===
section
/-! A two-by-two minor bounds the degree of the first nonzero root test. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
open StanleyM3.Disjoint (Series geom Close geom_zero geom_close geom_coeff geom_layer geom_pure
  geom_U geom_sub geom_plug mono_dvd)
open HFT.High (barR)
variable {a s c k w H J d e δ j n i r t b D g σ q S : ℕ} {l h u v : Multiset RTree}
variable {x y W U : Fin 3 → RTree} {P : Fin 3 → List RTree} {T : List RTree}
variable {z z' : RTree} {u₀ v₀ i₀ t₀ b₀ : Fin 3}
variable {A B C' : Series} {Y Z L M F G : TripleSeries}

variable {F' : Const3}

theorem project_minor {a b c : Fin 3} (ho : Order3 a b c)
    (ht : (∑ i,F i)=0) (hy : dot3 F Y=0) (Z : TripleSeries) :
    dot3 F Z*(Y c-Y a) = F b*((Z b-Z a)*(Y c-Y a)-(Z c-Z a)*(Y b-Y a)) := by
  rw [ho.center,ht,zero_mul,zero_add]
  rw [ho.center,ht,zero_mul,zero_add] at hy
  linear_combination (Z c-Z a)*hy

theorem mark_degree (i : Fin 3) (h : Present (x i) k) (hk : 0<k) :
    (cutC k x i).natDegree ≤ k-1 := by
  have h₀ : route (x i) k ≠ [] := by
    intro he
    have hv := h.spec.1
    rw [he,span] at hv;omega
  generalize he : route (x i) k = T at h₀
  cases T with
  | nil => contradiction
  | cons z T =>
    have hs := h.spec.1
    rw [he,span] at hs
    rw [cutC,product,he,off]
    apply geom_degree
    rw [map_mul]
    apply natDegree_mul_le.trans
    have := off_degree T
    have := z.P_degree
    omega

theorem small_minor (hd : ∀ i,(Y i).natDegree ≤ k-1)
    (hZ : ∀ i,(Z i).natDegree ≤ 0) (b c a : Fin 3) :
    ((Z b-Z a)*(Y c-Y a)-(Z c-Z a)*(Y b-Y a)).natDegree ≤ k-1 := by
  have he (i t) : ((Z i-Z a)*(Y t-Y a)).natDegree ≤ k-1 :=
    natDegree_mul_le.trans ((Nat.add_le_add
      ((natDegree_sub_le ..).trans (max_le (hZ i) (hZ a)))
      ((natDegree_sub_le ..).trans (max_le (hd t) (hd a)))).trans (by omega))
  exact (natDegree_sub_le ..).trans (max_le (he _ _) (he _ _))

theorem dot3_comm (Y F : TripleSeries) : dot3 Y F=dot3 F Y := by
  rw [dot3,dot3];exact sum_congr rfl fun i _ => mul_comm .. 

theorem margin_bound {a b c : Fin 3} {κ α : ℕ} (ho : Order3 a b c)
    (ht : ∑ i,F i=0) (hy : dot3 F Y=0) (hm : Hit (σ+κ) (phi F F'))
    (hh : Hit α (Y c-Y a)) (hf : Hit σ (F b)) (hd : ∀ i,(Y i).natDegree ≤ k-1) :
    α+κ ≤ k-1 := by
  have hs := hm.mul hh
  rw [show σ+κ+α=σ+(α+κ) by omega,phi,project_minor ho ht hy] at hs
  have he := hf.factor hs
  exact he.degree.trans (small_minor hd (Z:=iso F') (fun _ => by simp [iso]) b c a)

variable (p₀ : Probe a s c k w H J d e δ σ l h u v x y W P)
variable {α β κ : ℕ}
include p₀

theorem Probe.gap_entry (i : Fin 3) (hh : Hit σ (gapE a (J+δ) x y i)) :
    Hit σ (gapJ J δ x y i) :=
  unit_hit (cutC_zero x J i) (hh.congr ((p₀.jump i).mono (by have := p₀.stop;omega)))

theorem Probe.first_margin (h : Stage a k J d e α β x) (hj : J=k)
    (hκ : κ<α) (hm : Hit (σ+κ) (phi (gapE a (J+δ) x y) F')) :
    α+κ<k := by
  obtain ⟨b,t,i,h₀⟩ := h.test3 p₀ le_rfl
  have hs := h₀.toSpacing.transfer h.leading h.high
  have hv := margin_bound (k:=J) h₀.toOrder3 p₀.zero_sum ((dot3_comm ..).trans (p₀.weighted_zero hj)) (p₀.project h hκ hm)
    hs.far (p₀.gap_entry t h₀.second) (fun i =>
      mark_degree (x:=x) i (p₀.present_J _ (p₀.left_mem i)) (p₀.positive.trans_le p₀.endpoint))
  exact hv.trans_lt (by have := p₀.positive;omega)

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Linear3 ===
section
/-! Columns collinear with a fixed nonconstant vector. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
open StanleyM3.Disjoint (Series geom Close geom_zero geom_close geom_coeff geom_layer geom_pure
  geom_U geom_sub geom_plug mono_dvd)
open HFT.High (barR)
variable {k n d j σ r t u s κ Δ i q : ℕ} {a b c : Fin 3}
variable {A B C' : Series} {F G Y Z L M : TripleSeries} {R' S' : Fin 3 → ℚ[X]}

def OnLine (R S : Const3) :=
  ∀ i j b,(R i-R b)*(S j-S b)=(R j-R b)*(S i-S b)

theorem line_common (R S : Const3) (hc : ∀ i,S i=S 0) : OnLine R S := by
  intro i j b
  rw [hc i,hc j,hc b,sub_self,mul_zero,mul_zero]

theorem line_other (R S : Const3) (hc : ∀ i,R i=R 0) : OnLine R S := by
  intro i j b
  rw [hc i,hc j,hc b,sub_self,zero_mul,zero_mul]

theorem line_self (R : Const3) : OnLine R R := fun _ _ _ => mul_comm ..

theorem OnLine.sub {T : Const3} (h : OnLine R' S') (g : OnLine R' T) :
    OnLine R' (fun i => S' i-T i) := by
  intro i j b
  linear_combination h i j b-g i j b

theorem OnLine.mul (h : OnLine R' S') (A : ℚ[X]) :
    OnLine R' (fun i => A*S' i) := by
  intro i j b
  linear_combination A*h i j b

theorem line_sum {ι : Type} (S : Finset ι) {f : Fin 3 → ι → ℚ[X]}
    (h : ∀ t ∈ S,OnLine R' (fun i => f i t)) :
    OnLine R' (fun i => ∑ t ∈ S,f i t) := by
  intro i j b
  rw [← sum_sub_distrib,← sum_sub_distrib,mul_sum,mul_sum]
  exact sum_congr rfl (fun t ht => h t ht i j b)

theorem on_dot (h : OnLine R' S') (a b : Fin 3) :
    C (R' a-R' b)*phi F S'=C (S' a-S' b)*phi F R'+
      (C (R' a-R' b)*C (S' b)-C (S' a-S' b)*C (R' b))*∑ i,F i := by
  rw [phi,phi,dot3,dot3,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have hv := congrArg (C : ℚ[X] →+* Series) (h a i b)
  simp only [map_mul,map_sub] at hv
  simp only [map_sub,iso]
  linear_combination F i*hv

theorem OnLine.charge (h : OnLine R' S') (hh : Hit (σ+κ) (phi F R'))
    (ht : X^(σ+κ+1) ∣ ∑ i,F i) : X^(σ+κ) ∣ phi F S' := by
  have he : ∃ i,R' i≠R' 0 := by
    by_contra! he
    apply hh.2
    have hv : iso R'=copyS (C (R' 0)) := funext fun i => congrArg C (he i)
    rw [phi,hv,dot_copy]
    exact X_pow_dvd_iff.mp (dvd_mul_of_dvd_left ht _) _ (Nat.lt_succ_self _)
  obtain ⟨i,hi⟩ := he
  apply cancel_low (const_hit (sub_ne_zero.mpr hi))
  rw [zero_add,on_dot h]
  exact dvd_add (dvd_mul_of_dvd_right hh.1 _)
    (dvd_mul_of_dvd_right (mono_dvd ht (Nat.le_succ _)) _)

theorem charge_contra (hh : Hit (σ+κ) (phi F (cells Y k)))
    (hf : Low3 σ F) (ht : X^(σ+2*k) ∣ ∑ i,F i) (hk : κ<k) (hy : Flat k Y)
    (hl : ∀ j,k < j → j ≤ k+κ → OnLine (cells Y k) (cells Y j))
    (hv : X^(σ+(k+κ)+1) ∣ dot3 F Y) : False := by
  have h₀ : Hit (σ+(k+κ)) (dot3 F (cell Y k)) := by
    rw [dot_cell,show σ+(k+κ)=σ+κ+k by omega]
    exact hh.mul ⟨dvd_refl _,by rw [coeff_X_pow,ite_eq_left rfl];exact one_ne_zero⟩
  let S := range (k+κ+1)
  have h₁ : Close (σ+(k+κ)+1) (dot3 F Y) (∑ j ∈ S,dot3 F (cell Y j)) := by
    have he : (∑ j ∈ S,dot3 F (cell Y j)) = dot3 F (fun i => ∑ j ∈ S,cell Y j i) := by
      simp only [dot3,mul_sum]
      rw [sum_comm]
    rw [he,add_assoc]
    apply dot_close hf
    intro i
    apply Close.of_coeff
    intro j hj
    rw [finsetSum_coeff,sum_eq_single_of_mem j (mem_range.mpr hj)]
    · rw [cell,coeff_C_mul_X_pow,ite_eq_left rfl]
    intro t _ hn
    rw [cell,coeff_C_mul_X_pow]
    simp [hn.symm]
  have he := h₁.symm.dvd hv
  rw [← add_sum_erase _ _ (show k ∈ S from mem_range.mpr (by omega))] at he
  apply h₀.2
  apply X_pow_dvd_iff.mp ((dvd_add_left _).mp he) _ (Nat.lt_succ_self _)
  apply dvd_sum
  intro j hj
  have hn := (mem_erase.mp hj).1
  have hj' := mem_range.mp (mem_erase.mp hj).2
  rcases lt_or_gt_of_ne hn with h|h
  · rw [show cell Y j=copyS (C ((Y 0).coeff j)*X^j) from funext fun i => by
      rw [cell,hy.coeff h i 0];rfl,dot_copy]
    exact dvd_mul_of_dvd_left (mono_dvd ht (by omega)) _
  rw [dot_cell]
  exact mono_dvd (times_low ((hl j h (by omega)).charge hh
    (mono_dvd ht (by omega))) (dvd_refl (X^j))) (by omega)

end StanleyM3.Cross
end

-- === StanleyM3.Cross.RootRun ===
section
/-! The interval of paired columns immediately after the first varying upper tree. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
open StanleyM3.Disjoint (Series geom Close geom_zero geom_close geom_coeff geom_layer geom_pure
  geom_U geom_sub geom_plug mono_dvd)
open HFT.High (barR)
variable {a s c k w H J d e δ j n i r t b D g σ q S : ℕ} {l h u v : Multiset RTree}
variable {x y W U : Fin 3 → RTree} {P : Fin 3 → List RTree} {T : List RTree}
variable {z z' : RTree} {u₀ v₀ i₀ t₀ b₀ : Fin 3}
variable {A B C' : Series} {Y Z L M F G : TripleSeries}
variable {α β κ K h₀ d₀ : ℕ} {W₀ : Fin 3 → RTree} {P₀ : Fin 3 → List RTree}

structure RootRun (a s c k w H κ : ℕ) (l h u v : Multiset RTree)
    (x y : Fin 3 → RTree) : Prop extends Opening a 3 s c k w H l h u v x y where
  short : κ<H
  narrow_end : 2*(k+κ)<a
  before : Known l h k κ
  strict : ∀ i,k+κ<orders x y i

theorem equal_bar_Q (h : z.order=z'.order) : barR z.Q=barR z'.Q := by
  rw [Q_eq,Q_eq,map_add,map_add,Connected.bar_P,Connected.bar_P,h,HFT.High.same_bar_U h]

theorem cut_theta (p₀ : Opening a 3 s c k w H l h u v x y) (i t : Fin 3) :
    barR (top a k x i)-barR (top a k x t)=
      cells (cutP x) k i-cells (cutP x) k t := by
  rw [← map_sub,top,top,p₀.slope_sub (p₀.left_mem t) (p₀.left_mem i),map_add,map_sub,map_sub,
    equal_bar_Q ((p₀.kind_order (p₀.left_mem i)).trans
      (p₀.kind_order (p₀.left_mem t)).symm),sub_self,add_zero,cells,cells,cutP,cutP,
    geom_coeff,geom_coeff]
  rfl

variable (g₀ : RootRun a s c k w H κ l h u v x y)
include g₀

theorem RootRun.det (hj : k<j) (hj' : j≤k+κ) :
    PairedMark a k (a-j) x y := by
  obtain ⟨d,W,T,f⟩ := g₀.frames
  have hr : Reach a 3 s c k w H k d H (j-k) l h u v x y W (fun _ => T) := by
    refine ⟨f.record g₀.toOpening,by omega,by have := g₀.short;omega,?_⟩
    intro i;have := g₀.strict i;omega
  have hc : Known l h k (j-k) := fun z hz z' hz' =>
    (g₀.before _ hz _ hz').mono (by omega)
  have ht := hr.control hc
  rw [Nat.sub_self,show a-k-(j-k)=a-j by omega] at ht
  refine ⟨ht,?_⟩
  intro i
  rw [show a-j=a-k-(j-k) by omega]
  exact hr.matched_eq i (hc _ (g₀.left_mem i) _ (g₀.right_mem i))
    (by have := g₀.strict i;omega)

theorem RootRun.bar_line (hj : k<j) (hj' : j≤k+κ) :
    OnLine (cells (cutP x) k) (fun i => barR (slope (a-j) (x i))) := by
  intro i t b
  have hh := (g₀.det hj hj').exact_minor g₀.toOpening (by have := g₀.short;omega) b i t
  have he := congrArg barR hh
  rw [triangle,map_sub,map_mul,map_mul,map_sub,map_sub,map_sub,map_sub,map_zero,
    cut_theta g₀.toOpening,cut_theta g₀.toOpening] at he
  unfold col at he
  linear_combination he

theorem RootRun.present_same (hj : j≤k+κ) (i t : Fin 3) :
    Present (x i) j ↔ Present (x t) j := by
  have he := g₀.table.present g₀.maximal (show 2*j<a by have := g₀.narrow_end;omega)
  exact Iff.of_eq (he _ (g₀.left_mem i) _ (g₀.left_mem t))

theorem RootRun.mark_close (hj : j≤k+κ) (hp : Present (x i₀) j) (t : Fin 3) :
    Agree (k+κ-j+1) (product (x i₀) j) (product (x t) j) := by
  have hh := g₀.narrow_end
  by_cases he : j<k
  · have hs := g₀.failure.before.upper.same (g₀.left_mem i₀) (g₀.left_mem t)
      ((g₀.left_order i₀).trans (g₀.left_order t).symm)
    rw [hs.product_eq (by omega) (by rw [g₀.left_order];omega)]
    exact Agree.refl _ _
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt he)
  have hk := g₀.present (g₀.left_mem i₀)
  have hk' := g₀.present (g₀.left_mem t)
  have hi := (present_shift hk (by rw [g₀.left_order];omega : k+(k+r)≤(x i₀).order)).mpr hp
  have hs := g₀.before _ (g₀.left_mem i₀) _ (g₀.left_mem t)
  have ht := (hs.present r (by omega)).mp hi
  rw [product,product,extend_route (by rw [g₀.left_order];omega) hk hi,
    extend_route (by rw [g₀.left_order];omega) hk' ht,hs.route_eq (by omega)
      (by rw [g₀.low_order (g₀.left_mem i₀)];omega),off_append,off_append]
  obtain ⟨_,_,_,f⟩ := g₀.frames
  exact (((f.record g₀.toOpening).trunks (g₀.left_mem i₀) (g₀.left_mem t)).mono
    (by have := g₀.short;omega)).mul (Agree.refl _ _)


theorem RootRun.same_K (hj : j≤k+κ) (i t : Fin 3) :
    barR (Path.K (x i) j)=barR (Path.K (x t) j) := by
  rw [Path.K,Path.K,map_add,map_add,map_sum,map_sum]
  congr 1
  apply sum_congr rfl
  intro b hb
  obtain ⟨hp,hb'⟩ := mem_Icc.mp hb
  have hv := g₀.present_same (hb'.trans hj) i t
  by_cases hx : Present (x i) b
  · have ht := hv.mp hx
    rw [summand,summand,ite_eq_left hx,ite_eq_left ht,map_mul,map_mul,
      equal_bar_Q ((hx.upper_order hp).trans (ht.upper_order hp).symm)]
    have hc := g₀.mark_close (hb'.trans hj) hx t
    rw [invLayer,invLayer,HFT.Profiles.inv_congr hc _ (by omega : j-b<k+κ-b+1)]
  rw [summand,summand,ite_eq_right hx,ite_eq_right (mt hv.mpr hx)]

theorem RootRun.coefficient (hj : j ≤ k+κ) :
    OnLine (cells (cutP x) k) (cells (cutP x) j) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases lt_trichotomy j k with he|he|he
    · apply line_common
      intro i
      rw [cells,cells,cutP,cutP,geom_coeff,geom_coeff]
      exact congrArg barR (g₀.failure.pref j he _ (g₀.left_mem i) _ (g₀.left_mem 0))
    · rw [he];exact line_self _
    have hf (i : Fin 3) : cells (cutP x) j i =
        barR (slope (a-j) (x i)) -
          ∑ n ∈ range j,barR (Path.K (x 0) (j-n))*cells (cutP x) n i := by
      rw [slope,← E_eq (g₀.left_order i),convolution _ (by rw [g₀.left_order];have := g₀.narrow_end;omega),
        sum_range_succ,Nat.sub_self,K_zero,one_mul,map_add,add_comm,add_sub_assoc,map_sum]
      have h₀ : (∑ n ∈ range j,barR (Path.K (x i) (j-n)*layer (x i).P n)) =
          ∑ n ∈ range j,barR (Path.K (x 0) (j-n))*cells (cutP x) n i := by
        apply sum_congr rfl
        intro n _
        rw [map_mul,g₀.same_K (by omega : j-n≤k+κ) i 0,cells,cutP,geom_coeff]
      rw [h₀,sub_self,add_zero,cells,cutP,geom_coeff]
    rw [funext hf]
    exact (g₀.bar_line he hj).sub (line_sum _ fun n hn =>
      (ih n (mem_range.mp hn) ((mem_range.mp hn).le.trans hj)).mul _)

end StanleyM3.Cross
end

-- === StanleyM3.Cross.FirstThree ===
section
/-! The first new variation of three branches must still be paired. The proof works also when the test mark can repeat. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
open StanleyM3.Disjoint (Series geom Close geom_zero geom_close geom_coeff geom_layer geom_pure
  geom_U geom_sub geom_plug mono_dvd)
open HFT.High (barR)
variable {a s c k w H J d e δ j n i r t b D g σ q S : ℕ} {l h u v : Multiset RTree}
variable {x y W U : Fin 3 → RTree} {P : Fin 3 → List RTree} {T : List RTree}
variable {z z' : RTree} {u₀ v₀ i₀ t₀ b₀ : Fin 3}
variable {A B C' : Series} {Y Z L M F G : TripleSeries}
variable (p₀ : Probe a s c k w H J d e δ σ l h u v x y W P)
variable {κ : ℕ}

include p₀

theorem Probe.root_clash (hr : RootRun a s c k w H κ l h u v x y)
    (hh : Hit (σ+κ) (phi (gapE a (J+δ) x y) (cells (cutP x) k)))
    (hq : ∀ i,σ+(k+κ)<orders x y i) : False := by
  have hk := hr.short.trans hr.hlt
  exact charge_contra hh p₀.vector.low p₀.total hk p₀.profile_flat
    (fun _ _ hj => hr.coefficient hj)
    (p₀.mean (q:=σ+(k+κ)+1) hq (by omega) le_rfl)

theorem Probe.excludes_initial (hj : J=k) : False := by
  subst J
  obtain ⟨α,β,h₀⟩ := p₀.toRecord.stage
  obtain ⟨hl,hh⟩ := p₀.theta h₀ (p₀.last h₀)
  let κ := α+β-k
  have hκ : κ<α := by have := h₀.beta_lt;unfold κ;omega
  have hδ : σ+κ<δ := p₀.index_bound h₀ hκ hh
  have hm := p₀.first_margin h₀ rfl hκ hh
  have hk := p₀.short.trans p₀.reduced
  have hp := p₀.triple
  have he : κ<H := by omega
  have hv (i : Fin 3) : σ+(k+κ)<orders x y i := by have := p₀.limit i;omega
  have hr : RootRun a s c k w H κ l h u v x y :=
    ⟨p₀.toOpening,he,by omega,fun z hz z' hz' => (p₀.prior z hz z' hz').mono (by omega),
      fun i => by have := hv i;omega⟩
  exact p₀.root_clash hr hh hv

theorem Probe.delayed : k<J := lt_of_le_of_ne p₀.endpoint fun h => p₀.excludes_initial h.symm

omit p₀ in
theorem Mismatch.delayed (f : Mismatch a 3 s c k w H J d e δ l h u v x y W P) : k<J := by
  obtain ⟨_,p⟩ := f.probe
  exact p.delayed

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Safe ===
section
/-! The common kernel of the lowest functional is preserved by products up to the first possible quadratic order. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
open StanleyM3.Disjoint (Series geom Close geom_zero geom_close geom_coeff geom_layer geom_pure
  geom_U geom_sub geom_plug mono_dvd)
open HFT.High (barR)
variable {k n d j σ r t u s κ Δ i q : ℕ} {a b c : Fin 3}
variable {A B C' : Series} {F G Y Z L M : TripleSeries} {R' S' : Fin 3 → ℚ[X]}

structure Safe (B : TripleSeries) (u n : ℕ) (Y : TripleSeries) : Prop where
  flat : Flat u Y
  silent : X^n ∣ dot3 B Y

theorem dot_zero (ht : (∑ i,F i)=0) (h : ∀ i,Y i=Y 0) : dot3 F Y=0 := by
  rw [show Y=copyS (Y 0) from funext h,dot_copy,ht,zero_mul]

theorem safe_common (ht : (∑ i,F i)=0) (h : ∀ i,Y i=Y 0) : Safe F u n Y := by
  refine ⟨?_,by rw [dot_zero ht h];exact dvd_zero _⟩
  intro i j
  rw [h i,h j];exact Close.refl ..

theorem safe_constant (ht : (∑ i,F i)=0) (A : Series) : Safe F u n (copyS A) :=
  safe_common ht (fun _ => rfl)

theorem Safe.add (h : Safe F u n Y) (g : Safe F u n Z) : Safe F u n (Y+Z) :=
  ⟨h.flat.add g.flat,by rw [dot_add];exact dvd_add h.silent g.silent⟩

theorem Safe.sub (h : Safe F u n Y) (g : Safe F u n Z) : Safe F u n (Y-Z) :=
  ⟨h.flat.sub g.flat,by rw [dot_sub];exact dvd_sub h.silent g.silent⟩

theorem Safe.scale (h : Safe F u n Y) (A : Series) : Safe F u n (fun i => A*Y i) :=
  ⟨fun i j => (h.flat i j).mul_left _,by rw [dot_scale];exact dvd_mul_of_dvd_right h.silent _⟩

theorem Safe.transfer (h : Safe F u n Y) (hy : ∀ i,Close u (Y i) (Z i))
    (hc : ∀ i,Close n (Y i) (Z i)) : Safe F u n Z :=
  ⟨h.flat.transfer hy,((dot_close (low3_zero F) hc).symm.mono (by omega)).dvd h.silent⟩

theorem linear_product (ht : (∑ i,F i)=0) (hy : Flat u Y) (hz : Flat u Z)
    (hn : n≤2*u) :
    Close n (dot3 F (Y*Z)) (Y 0*dot3 F Z+Z 0*dot3 F Y) := by
  have he : dot3 F (Y*Z)-(Y 0*dot3 F Z+Z 0*dot3 F Y) =
      dot3 F (center3 Y (Y 0)*center3 Z (Z 0)) := by
    rw [← add_zero (dot3 F (_*_)-_),← zero_mul (Y 0*Z 0),← ht]
    simp only [dot3,Pi.mul_apply,center3,Fin.sum_univ_three]
    ring
  rw [Close,he,dot3]
  exact dvd_sum fun i _ => dvd_mul_of_dvd_right
    (mono_dvd (times_low (hy i 0) (hz i 0)) (by omega)) _

theorem Safe.mul (h : Safe F u n Y) (g : Safe F u n Z)
    (ht : (∑ i,F i)=0) (hn : n≤2*u) : Safe F u n (Y*Z) :=
  ⟨h.flat.mul g.flat,(linear_product ht h.flat g.flat hn).dvd
    (dvd_add (dvd_mul_of_dvd_right g.silent _) (dvd_mul_of_dvd_right h.silent _))⟩

theorem Safe.cancel (h : Safe F u n (Y*Z)) (hy : Safe F u n Y)
    (h₀ : ∀ i,(Y i).coeff 0=1) (ht : (∑ i,F i)=0) (hn : n≤2*u) : Safe F u n Z := by
  have hz := h.flat.cancel hy.flat h₀
  exact ⟨hz,unit_cancel (h₀ 0)
    ((dvd_add_left (dvd_mul_of_dvd_right hy.silent _)).mp
      ((linear_product ht hy.flat hz hn).symm.dvd h.silent))⟩

theorem Safe.cell (h : Safe (pi0 F σ) u n Y) (j : ℕ) :
    Safe (pi0 F σ) u n (Cross.cell Y j) := by
  refine ⟨h.flat.cell j,?_⟩
  rw [dot_cell]
  by_cases hj : j<n
  · have he := X_pow_dvd_iff.mp h.silent _ hj
    change (sigma0 F σ Y).coeff j=0 at he
    rw [sigma_coeff] at he
    have hv : phi (pi0 F σ) (cells Y j)=0 := (const_coeff F σ _).trans (by rw [he,map_zero])
    rw [hv,zero_mul];exact dvd_zero _
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _

theorem safe_sum {ι : Type} {Z : Fin 3 → ι → Series} (S : Finset ι)
    (h : ∀ t ∈ S,Safe F u n (fun i => Z i t)) :
    Safe F u n (fun i => ∑ t ∈ S,Z i t) := by
  refine ⟨fun i j => Close.sum S fun t ht => (h t ht).flat i j,?_⟩
  simp only [dot3,mul_sum]
  rw [sum_comm]
  exact dvd_sum fun i hi => (h i hi).silent

end StanleyM3.Cross
end

end
