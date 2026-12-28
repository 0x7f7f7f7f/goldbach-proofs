import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrdGram

section FileOrdProfile

/-! The continuous densities have a common mean on the central grid. -/
namespace AdjacentPair.Ord
open Finset Filter Goldbach.DSBox Walk
open scoped Classical Topology
noncomputable section

variable {X D H W U : ℕ} {s ε C Z γ K : ℝ}
    {I : Finset ℤ} {a l r x d : ℤ} {m n : ℕ}

def central (X : ℕ) (x : ℤ) : Prop := (X:ℤ) ≤ 4*x ∧ 4*x ≤ 7*(X:ℤ)

theorem central_grid (h : Endpoints X W a l r) (hx : x ∈ grid W a l r) : central X x := by
  obtain ⟨hl,hr,_,_⟩ := h
  obtain ⟨⟨h1,h2⟩,_⟩ := show (l ≤ x ∧ x ≤ r) ∧ _ from
    And.intro (mem_Icc.mp (mem_filter.mp hx).1) (mem_filter.mp hx).2
  unfold central
  omega

namespace Bundle
variable {ι : Type} (B : Bundle ι)

def drift (X D : ℕ) (x : ℤ) : ℝ :=
  ∑ j ∈ Icc 1 (Y X), if |(j:ℤ)-x| ≤ (D:ℤ) then |B.profile (j+1)-B.profile j| else 0

theorem drift_nonneg (X D : ℕ) (x : ℤ) : 0 ≤ B.drift X D x :=
  sum_nonneg fun _ _ => by split <;> positivity

theorem profile_diff_ordered (h1 : 1 ≤ n) (h2 : n ≤ m) (h3 : m ≤ Y X)
    (hn : |(n:ℤ)-x| ≤ D) (hm : |(m:ℤ)-x| ≤ D) :
    |B.profile m-B.profile n| ≤ B.drift X D x := by
  have htel : B.profile m-B.profile n =
      ∑ j ∈ Ico n m, (B.profile (j+1)-B.profile j) :=
    (sum_Ico_sub B.profile h2).symm
  rw [htel]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have heq : (∑ j ∈ Ico n m, |B.profile (j+1)-B.profile j|) =
      ∑ j ∈ Ico n m,
        if |(j:ℤ)-x| ≤ D then |B.profile (j+1)-B.profile j| else 0 := by
    refine sum_congr rfl fun j hj => ?_
    rw [mem_Ico] at hj
    rw [ite_eq_left (show |(j:ℤ)-x| ≤ D by rw [abs_le] at hn hm ⊢; omega)]
  rw [heq]
  exact sum_le_sum_of_subset_of_nonneg
    (fun j hj => mem_Icc.mpr (by rw [mem_Ico] at hj; omega))
    (fun _ _ _ => by split <;> positivity)

theorem profile_diff (h1 : 1 ≤ n) (h2 : 1 ≤ m) (h3 : m ≤ Y X) (h4 : n ≤ Y X)
    (hn : |(n:ℤ)-x| ≤ D) (hm : |(m:ℤ)-x| ≤ D) :
    |B.profile m-B.profile n| ≤ B.drift X D x := by
  rcases le_total n m with h|h
  · exact B.profile_diff_ordered h1 h h3 hn hm
  · rw [abs_sub_comm]
    exact B.profile_diff_ordered h2 h h4 hm hn

theorem sum_drift (h : B.Bounded X Z C) (I : Finset ℤ) (D : ℕ) :
    ∑ x ∈ I, B.drift X D x ≤ (2*D+1:ℝ)*B.height C := by
  unfold drift
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (B.profile_variation h (Y X))
    (by positivity : (0:ℝ) ≤ 2*D+1))
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have hsub : I.filter (fun x => |(j:ℤ)-x| ≤ D) ⊆ Icc ((j:ℤ)-D) ((j:ℤ)+D) := by
    intro x hx
    exact mem_Icc.mpr (by have := abs_le.mp (mem_filter.mp hx).2; omega)
  have hcard := card_le_card hsub
  rw [Int.card_Icc] at hcard
  exact_mod_cast (show (I.filter (fun x => |(j:ℤ)-x| ≤ D)).card ≤ 2*D+1 by omega)

theorem drift_average (h : B.Bounded X Z C) (I : Finset ℤ)
    (hI : ∀ x ∈ I, central X x) (hX : 40 ≤ X) (hD : 40*D ≤ X)
    (hd : |d| ≤ D) :
    av I (fun x => |B.profile (x-d).natAbs-B.profile x.natAbs| * |restore X U (x-d)|) ≤
      ((2*D+1:ℝ)*B.height C*U) / I.card := by
  rw [av_apply]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (B.sum_drift h I D) (Nat.cast_nonneg U))
  rw [sum_mul]
  refine sum_le_sum fun x hx => mul_le_mul ?_ (restore_bound X U (x-d))
    (abs_nonneg _) (B.drift_nonneg _ _ _)
  have hc := hI x hx
  unfold central at hc
  rw [abs_le] at hd
  apply B.profile_diff <;> (try simp only [Y,abs_le]) <;> omega

def blockMean (V : ℕ → ℝ) (H t : ℕ) := (∑ n ∈ Ioc (t-H) t, V n) / H

theorem mean_profile_drift (h : B.Bounded X Z C) (hX : 40 ≤ X) (hH : 0 < H)
    (hH' : 40*H ≤ X) (hx : central X x) :
    (B.profile x.natAbs - blockMean B.profile H x.natAbs)^2 ≤
      2 * B.height C * B.drift X H x := by
  unfold central at hx
  have hk : ((Ioc (x.natAbs-H) x.natAbs).card:ℝ) = H := by
    rw [Nat.card_Ioc,show x.natAbs-(x.natAbs-H) = H by omega]
  have he : B.profile x.natAbs - blockMean B.profile H x.natAbs =
      (∑ n ∈ Ioc (x.natAbs-H) x.natAbs, (B.profile x.natAbs - B.profile n)) / H := by
    rw [blockMean,sum_sub_distrib,sum_const,nsmul_eq_mul,hk,sub_div,
      mul_div_cancel_left₀ _ (by positivity)]
  have hle (c : ℝ) (hc : ∀ n ∈ Ioc (x.natAbs-H) x.natAbs,
      |B.profile x.natAbs - B.profile n| ≤ c) :
      |B.profile x.natAbs - blockMean B.profile H x.natAbs| ≤ c := by
    rw [he,abs_div,abs_of_nonneg (Nat.cast_nonneg H : (0:ℝ) ≤ _),div_le_iff₀ (by positivity : (0:ℝ) < H)]
    refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum hc)).trans ?_
    rw [sum_const,nsmul_eq_mul,hk,mul_comm]
  rw [← sq_abs,sq]
  refine mul_le_mul (hle _ ?_) (hle _ ?_) (abs_nonneg _) (by
    have := B.profile_le h 0
    exact mul_nonneg (by norm_num) ((abs_nonneg _).trans this))
  · intro n _
    exact (abs_sub _ _).trans ((add_le_add (B.profile_le h _) (B.profile_le h _)).trans_eq
      (two_mul _).symm)
  · intro n hn
    rw [mem_Ioc] at hn
    apply B.profile_diff <;> (try simp only [Y,abs_le]) <;> omega

theorem block_segment (_hX : 40 ≤ X) (hH : 0 < H) (hH' : 40*H ≤ X)
    (hspan : 2*(X:ℝ) ≤ H*scale X^2) (hx : central X x) :
    segment X (x.natAbs-H:ℕ) x.natAbs := by
  unfold central at hx
  have h1 : (X:ℝ) ≤ 4*x.natAbs := by exact_mod_cast (show X ≤ 4*x.natAbs by omega)
  have h2 : 4*(x.natAbs:ℝ) ≤ 7*X := by exact_mod_cast (show 4*x.natAbs ≤ 7*X by omega)
  have h3 : 40*(H:ℝ) ≤ X := by exact_mod_cast hH'
  have h4 : (0:ℝ) < H := by positivity
  rw [segment,Nat.cast_sub (show H ≤ x.natAbs by omega),sub_sub_cancel]
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem mean_raw (hX : 40 ≤ X) (hH' : 40*H ≤ X) (hx : central X x)
    {V : ℕ → ℝ} (ha : B.Matches X V) :
    blockMean B.raw H x.natAbs =
      normSum X (1 : ZMod 1) (x.natAbs-H:ℕ) x.natAbs V := by
  unfold central at hx
  have heq : numClass (1 : ZMod 1) (x.natAbs-H:ℕ) x.natAbs =
      Ioc (x.natAbs-H) x.natAbs := by
    rw [numClass,Nat.floor_natCast,Nat.floor_natCast,filter_true_of_mem
      (fun _ _ => Subsingleton.elim _ _)]
  rw [blockMean,normSum,heq,primeScale,Nat.totient_one,Nat.cast_one,one_mul,
    Nat.cast_sub (show H ≤ x.natAbs by omega),sub_sub_cancel]
  have he (n : ℕ) (hn : n ∈ Ioc (x.natAbs-H) x.natAbs) :
      B.raw n = Real.log X * V n := by
    rw [mem_Ioc] at hn
    exact ha n (by omega) (by omega)
  rw [sum_congr rfl he,← mul_sum,div_mul_eq_mul_div]

theorem discrepancyAv_eq {t : ℕ} (_hH : H ≤ t) (ht : t ≤ Y X) :
    B.discrepancyAv X H t = blockMean B.raw H t - blockMean B.profile H t := by
  rw [discrepancyAv,cWin,min_eq_right (by omega : t-H ≤ Y X),min_eq_right ht,
    sum_sub_distrib,sub_div,blockMean,blockMean]

theorem approx_point (h : B.Bounded X Z C) (hX : 40 ≤ X) (hH : 0 < H)
    (hH' : 40*H ≤ X) (hx : central X x)
    (hm : |blockMean B.raw H x.natAbs - γ| ≤ ε) :
    (B.profile x.natAbs - γ)^2 ≤
      6*B.height C*B.drift X H x + 3*(B.discrepancyAv X H x.natAbs)^2 + 3*ε^2 := by
  have h1 := B.mean_profile_drift h hX hH hH' hx
  have h2 := pow_le_pow_left₀ (abs_nonneg _) hm 2
  rw [sq_abs] at h2
  unfold central at hx
  rw [B.discrepancyAv_eq (by omega) (by unfold Y;omega)]
  have tri (u v w : ℝ) : (u-v+w)^2 ≤ 3*(u^2+v^2+w^2) := by
    nlinarith only [sq_nonneg (u+v),sq_nonneg (u-w),sq_nonneg (v+w)]
  exact le_trans (by
    convert tri (B.profile x.natAbs - blockMean B.profile H x.natAbs)
      (blockMean B.raw H x.natAbs - blockMean B.profile H x.natAbs)
      (blockMean B.raw H x.natAbs - γ) using 1
    ring) (by linarith)

theorem sum_discrepancyAv (h : B.Bounded X Z C)
    (hK : 0 < K) (hT : TwistBound K) (hZ : 2 ≤ Z) (hX : 40 ≤ X) (hH : 0 < H)
    (hH' : 40*H ≤ X) (hI : ∀ x ∈ I, central X x) :
    ∑ x ∈ I, (B.discrepancyAv X H x.natAbs)^2 ≤
      (B.I.card*C)^2 * varianceCost K X H Z / (H:ℝ)^2 := by
  have hi : Set.InjOn Int.natAbs (↑I : Set ℤ) := by
    intro x hx y hy he
    have h1 := hI x hx
    have h2 := hI y hy
    unfold central at h1 h2
    omega
  rw [← sum_image (f := fun t => (B.discrepancyAv X H t)^2) hi]
  refine le_trans ?_ (B.variance h hK hT (by omega) hZ hH (by omega))
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
  intro t ht
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
  have h1 := hI x hx
  unfold central at h1
  rw [mem_range,Y]
  omega

def profileCost (K C : ℝ) (X H : ℕ) (Z : ℝ) : ℝ :=
  6 * B.height C * ((2*H+1:ℝ)*B.height C) +
    3 * ((B.I.card*C)^2 * varianceCost K X H Z / (H:ℝ)^2)

theorem profile_avg (h : B.Bounded X Z C) (hK : 0 < K) (hT : TwistBound K)
    (hZ : 2 ≤ Z) (hX : 40 ≤ X) (hH : 0 < H) (hH' : 40*H ≤ X)
    (hI : ∀ x ∈ I, central X x) (hi : I.Nonempty)
    (hm : ∀ x ∈ I, |blockMean B.raw H x.natAbs - γ| ≤ ε) :
    av I (fun x => (B.profile x.natAbs - γ)^2) ≤
      B.profileCost K C X H Z / I.card + 3*ε^2 := by
  have hv := B.sum_discrepancyAv h hK hT hZ hX hH hH' hI
  have hb : 0 ≤ B.height C := (abs_nonneg _).trans (B.profile_le h 0)
  refine (av_mono (fun x hx => B.approx_point h hX hH hH' (hI x hx) (hm x hx))).trans ?_
  rw [av_add,av_const hi,av_apply,sum_add_distrib,← mul_sum,← mul_sum]
  exact add_le_add (div_le_div_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left (B.sum_drift h I H) (by positivity))
    (mul_le_mul_of_nonneg_left hv (by norm_num))) (by positivity)) le_rfl

variable {S : Finset ℤ} {V : ℕ → ℝ}

def physicalGap (X U : ℕ) (n : ℤ) :=
  extend (fun n => (B.raw n:ℂ)) (Y X) n - extend (modeled (wheel X) U B.profile) (Y X) n

theorem gap_eq (hX : 40 ≤ X) (hU : (U:ℝ) < (X:ℝ)^(1/4:ℝ)) (hD : 40*D ≤ X)
    (hb : B.Matches X V) (he : Endpoints X (wheel X) a l r)
    (hx : x ∈ grid (wheel X) a l r) (hd : |d| ≤ D) (hd' : (wheel X:ℤ) ∣ d) :
    ((((wheel X).totient:ℝ) / wheel X : ℝ) : ℂ) * B.physicalGap X U (x-d) =
      ((normalized X (wheel X) V (x-d) - B.profile (x-d).natAbs * restore X U (x-d) : ℝ) : ℂ) := by
  have hc := central_grid he hx
  unfold central at hc
  rw [abs_le] at hd
  have h : 1 ≤ x-d ∧ x-d ≤ (Y X:ℤ) := by unfold Y; omega
  have hn : ((x-d).toNat:ℤ) = x-d := by omega
  have hmod := (mem_filter.mp hx).2
  have hu : IsUnit ((x-d : ℤ) : ZMod (wheel X)) := by
    rw [Int.cast_sub,(ZMod.intCast_eq_intCast_iff _ _ _).mpr hmod]
    have hz : (d:ZMod (wheel X)) = 0 := by
      rw [← Int.cast_zero (R := ZMod (wheel X)),ZMod.intCast_eq_intCast_iff,Int.modEq_zero_iff_dvd]
      exact hd'
    rw [hz,sub_zero]
    exact int_unit he.2.2.2
  have hφ : ((wheel X).totient:ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (wheel_pos X)).ne'
  have hw : (wheel X:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (wheel_pos X).ne'
  rw [physicalGap,extend,extend,ite_eq_left h,ite_eq_left h,modeled,hn,
    model_restore hU,pCell,ite_eq_left hu,show (x-d).toNat = (x-d).natAbs by omega,normalized]
  rw [hb _ (by omega) (by omega)]
  push_cast
  field_simp

theorem translated_gap (hX : 40 ≤ X) (hU : (U:ℝ) < (X:ℝ)^(1/4:ℝ)) (hD : 40*D ≤ X)
    (hb : B.Matches X V) (he : Endpoints X (wheel X) a l r)
    (hx : x ∈ grid (wheel X) a l r)
    (hS : ∀ d ∈ S, |d| ≤ D ∧ (wheel X:ℤ) ∣ d) :
    (localAverage S (normalized X (wheel X) V) x -
      localAverage S ((fun x : ℤ => B.profile x.natAbs) * restore X U) x)^2 ≤
      ‖translate S (B.physicalGap X U) x‖^2 := by
  let t := ((wheel X).totient:ℝ) / wheel X
  have ht : |t| ≤ 1 := by
    rw [abs_of_nonneg (by unfold t; positivity)]
    exact div_le_one_of_le₀ (by exact_mod_cast Nat.totient_le _) (Nat.cast_nonneg _)
  have h : (t : ℂ) * translate S (B.physicalGap X U) x =
      ((localAverage S (normalized X (wheel X) V) x -
        localAverage S ((fun x : ℤ => B.profile x.natAbs) * restore X U) x : ℝ):ℂ) := by
    rw [translate,← mul_div_assoc,mul_sum,localAverage,localAverage,av_apply,av_apply,
      ← sub_div,← sum_sub_distrib]
    simp only [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_sum]
    congr 1
    exact sum_congr rfl fun d hd => B.gap_eq hX hU hD hb he hx (hS d hd).1 (hS d hd).2
  have hh := congrArg (fun z : ℂ => ‖z‖^2) h
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hh
  rw [← hh]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) ht) _

def gapEnergy (X U : ℕ) (a : ℤ) (S : Finset ℤ) :=
  let _ : NeZero (wheel X) := ⟨(wheel_pos X).ne'⟩
  mass (mask (wheel X) a (shifted S
    (fun x => B.rawSeries X x - B.smoothSeries X (wheel X) U x))) Set.univ

theorem gap_average (hX : 40 ≤ X) (hU : (U:ℝ) < (X:ℝ)^(1/4:ℝ)) (hD : 40*D ≤ X)
    (hb : B.Matches X V) (he : Endpoints X (wheel X) a l r)
    (hS : ∀ d ∈ S, |d| ≤ D ∧ (wheel X:ℤ) ∣ d) :
    av (grid (wheel X) a l r) (fun x => (localAverage S (normalized X (wheel X) V) x -
      localAverage S ((fun x : ℤ => B.profile x.natAbs) * restore X U) x)^2) ≤
      B.gapEnergy X U a S / (grid (wheel X) a l r).card := by
  let _ : NeZero (wheel X) := ⟨(wheel_pos X).ne'⟩
  let J := Icc (-(4*(X:ℤ))) (4*(X:ℤ))
  have hJ : ∀ n ∈ Icc 1 (Y X:ℤ), ∀ d ∈ S, n+d ∈ J := by
    intro n hn d hd
    have h := abs_le.mp (hS d hd).1
    rw [mem_Icc,Y] at hn
    rw [mem_Icc]
    omega
  have hI : grid (wheel X) a l r ⊆ J.filter (fun n => n ≡ a [ZMOD (wheel X:ℤ)]) := by
    intro x hx
    obtain ⟨h1,h2⟩ := central_grid he hx
    exact mem_filter.mpr ⟨mem_Icc.mpr (by omega),(mem_filter.mp hx).2⟩
  have hf : ∀ n, n ∉ Icc 1 (Y X:ℤ) → B.physicalGap X U n = 0 := by
    intro n hn
    rw [mem_Icc] at hn
    simp [physicalGap,extend,hn]
  have hm := mask_translate_mass (W := wheel X) a (Icc 1 (Y X:ℤ)) J S _ hf hJ
  unfold physicalGap at hm
  rw [poly_sub,extend_series,extend_series] at hm
  rw [av_apply,gapEnergy,rawSeries,smoothSeries,hm]
  exact div_le_div_of_nonneg_right
    ((sum_le_sum (fun _ hx => B.translated_gap hX hU hD hb he hx hS)).trans
      (sum_le_sum_of_subset_of_nonneg hI (fun _ _ _ => sq_nonneg _))) (by positivity)

theorem grid_div_cost {A T : ℝ} (hT : 0 ≤ T) (hX : 40 ≤ X)
    (hg : (X:ℝ) ≤ 10*wheel X*I.card) (hA : 10*wheel X*A ≤ (X:ℝ)*T) :
    A / I.card ≤ T := by
  have hw : (0:ℝ) < 10*wheel X := by have := wheel_pos X; positivity
  have hi : 0 < (I.card:ℝ) := by
    have hx : (0:ℝ) < X := by positivity
    exact pos_of_mul_pos_right (hx.trans_le hg) hw.le
  rw [div_le_iff₀ hi]
  apply (mul_le_mul_iff_right₀ hw).mp
  exact hA.trans ((mul_le_mul_of_nonneg_right hg hT).trans_eq (by ring))

theorem transfer (hK : 0 < K) (hT : TwistBound K)
    (hX : 40 ≤ X) (hH : 0 < H) (hH' : 40*H ≤ X)
    (hspan : 2*(X:ℝ) ≤ H*scale X^2)
    (hW : 10*wheel X ≤ X) (hU : (U:ℝ) < (X:ℝ)^(1/4:ℝ)) (hD : 40*D ≤ X)
    (hZ : 2 ≤ Z) (h : B.Bounded X Z C) (hb : B.Matches X V)
    (he : Endpoints X (wheel X) a l r) (hS' : S.Nonempty)
    (hS : ∀ d ∈ S, |d| ≤ D ∧ (wheel X:ℤ) ∣ d)
    (hε : 0 < ε)
    (hm : ∀ a b : ℝ, segment X a b → |normSum X (1 : ZMod 1) a b V - γ| ≤ ε/3)
    (hprof : 10*wheel X*B.profileCost K C X H Z ≤ (X:ℝ)*(ε^2/2))
    (hmove : 10*wheel X*((2*D+1:ℝ)*B.height C*U) ≤ (X:ℝ)*ε)
    (hgap : 10*wheel X*B.gapEnergy X U a S ≤ (X:ℝ)*ε^2)
    (hmodel : av (grid (wheel X) a l r)
      (fun x => (av S (fun d => restore X U (x-d)) - 1)^2) ≤ ε^2) :
    avg (grid (wheel X) a l r)
      (fun x => |avg S (fun d => normalized X (wheel X) V (x-d)) - γ|) ≤
        ε^2 + (3 + |γ|)*ε := by
  obtain ⟨hi,hc⟩ := grid_card (wheel_pos X) hW he
  have hc' : ∀ x ∈ grid (wheel X) a l r, central X x := fun _ hx => central_grid he hx
  have hraw (x : ℤ) (hx : x ∈ grid (wheel X) a l r) :
      |blockMean B.raw H x.natAbs - γ| ≤ ε/3 := by
    rw [B.mean_raw hX hH' (hc' x hx) hb]
    exact hm _ _ (block_segment hX hH hH' hspan (hc' x hx))
  refine av_local (g := fun x => B.profile x.natAbs) (r := restore X U)
    (V := normalized X (wheel X) V) hi hS' hε.le ?_ hmodel ?_ ?_
  · exact (B.profile_avg h hK hT hZ hX hH hH' hc' hi hraw).trans
      (by nlinarith only [grid_div_cost (by positivity) hX hc hprof,sq_nonneg ε])
  · exact (B.gap_average hX hU hD hb he hS).trans (grid_div_cost (sq_nonneg _) hX hc hgap)
  · intro d hd
    exact (B.drift_average h _ hc' hX hD (hS d hd).1).trans
      (grid_div_cost hε.le hX hc hmove)

end Bundle
end
end AdjacentPair.Ord

end FileOrdProfile

section FileOrdBins

/-! A common partition of the prime variables, with a fixed lower endpoint
at the roughness threshold. -/
namespace AdjacentPair.Ord
open Finset Filter Goldbach.DSBox Shares
open scoped Classical Topology
noncomputable section

variable {X i j k p : ℕ} {s x : ℝ}

def mesh (X : ℕ) := (Real.log X)^12
def edge (X : ℕ) (s : ℝ) (i : ℕ) := s + i / mesh X
def label (X : ℕ) (s x : ℝ) := ⌈(x-s)*mesh X⌉₊ - 1
def tag (X : ℕ) (s : ℝ) (p : ℕ) := label X s (share X p)
def slot (X : ℕ) (s : ℝ) (i : ℕ) : ℝ × ℝ :=
  ((X:ℝ) ^ edge X s i, (X:ℝ) ^ edge X s (i+1))
def basket (X : ℕ) (_s : ℝ) := range ⌈2*mesh X⌉₊
def tolerance (X : ℕ) := 18/(Real.log X)^11

theorem mesh_pos (hx : 1 < X) : 0 < mesh X :=
  pow_pos (Real.log_pos (by exact_mod_cast hx : (1:ℝ) < X)) _

theorem edge_lower (X : ℕ) (s : ℝ) (i : ℕ) : s ≤ edge X s i := by
  unfold edge mesh
  exact le_add_of_nonneg_right (by positivity)

theorem edge_step (X : ℕ) (s : ℝ) (i : ℕ) :
    edge X s (i+1) = edge X s i + 1 / mesh X := by
  unfold edge
  push_cast
  ring

theorem edge_strict (hx : 1 < X) (s : ℝ) : StrictMono (edge X s) :=
  fun _ _ h => add_lt_add_right (div_lt_div_of_pos_right (Nat.cast_lt.mpr h) (mesh_pos hx)) _

theorem edge_label (hx : 1 < X) (hs : s < x) :
    edge X s (label X s x) < x ∧ x ≤ edge X s (label X s x + 1) := by
  have hm := mesh_pos hx
  have ht := mul_pos (sub_pos.mpr hs) hm
  have hc := Nat.ceil_pos.mpr ht
  have hn : label X s x + 1 = ⌈(x-s)*mesh X⌉₊ := by unfold label;omega
  have hi : (label X s x : ℝ) < (x-s)*mesh X :=
    Nat.lt_ceil.mp (by omega)
  rw [edge,edge,hn]
  exact ⟨by linarith [(div_lt_iff₀ hm).mpr hi],
    by linarith [(le_div_iff₀ hm).mpr (Nat.le_ceil ((x-s)*mesh X))]⟩

theorem label_of_edges (hx : 1 < X) (h1 : edge X s i < x) (h2 : x ≤ edge X s (i+1)) :
    label X s x = i := by
  obtain ⟨hl,hu⟩ := edge_label hx ((edge_lower _ _ _).trans_lt h1)
  have ht := edge_strict hx s
  have h₁ := ht.lt_iff_lt.mp (h1.trans_le hu)
  have h₂ := ht.lt_iff_lt.mp (hl.trans_le h2)
  omega

theorem label_mem (hx : 1 < X) (hs : 0 ≤ s) (hl : s < x) (hu : x ≤ 2) :
    label X s x ∈ basket X s := by
  have hh := (edge_label hx hl).1
  rw [basket,mem_range,Nat.lt_ceil]
  exact (div_lt_iff₀ (mesh_pos hx)).mp (by unfold edge at hh;linarith)

theorem slot_iff (hx : 1 < X) (i : ℕ) :
    p ∈ primesIn (slot X s i).1 (slot X s i).2 ↔
      p.Prime ∧ (X:ℝ)^s < p ∧ tag X s p = i := by
  rw [mem_primesIn]
  constructor
  · rintro ⟨hp,h₁,h₂⟩
    have hl := (share_lt hx hp.pos).mpr h₁
    have hu := (share_le hx hp.pos).mpr h₂
    exact ⟨hp,(share_lt hx hp.pos).mp ((edge_lower X s i).trans_lt hl),
      label_of_edges hx hl hu⟩
  · rintro ⟨hp,h₁,rfl⟩
    have he := edge_label hx ((share_lt hx hp.pos).mpr h₁)
    exact ⟨hp,(share_lt hx hp.pos).mp he.1,(share_le hx hp.pos).mp he.2⟩

theorem tag_mono (hx : 1 < X) {p q : ℕ} (hp : (X:ℝ)^s < p) (hp' : 0 < p)
    (hq : (X:ℝ)^s < q) (hq' : 0 < q) (h : p ≤ q) : tag X s p ≤ tag X s q := by
  have h1 := (edge_label hx ((share_lt hx hp').mpr hp)).1
  have h2 := (edge_label hx ((share_lt hx hq').mpr hq)).2
  have h3 : share X p ≤ share X q := rShare_mono
    (by exact_mod_cast hp' : (0:ℝ) < p) (by exact_mod_cast h : (p:ℝ) ≤ q)
  exact Nat.le_of_lt_succ ((edge_strict hx s).lt_iff_lt.mp
    (h1.trans_le (h3.trans h2)))

theorem logX_lim : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem mesh_lim : Tendsto mesh atTop atTop :=
  (tendsto_pow_atTop (by decide : (12:ℕ) ≠ 0)).comp logX_lim

theorem mesh_inv_lim : Tendsto (fun X => 1 / mesh X) atTop (𝓝 0) := by
  simp only [one_div]
  exact mesh_lim.inv_tendsto_atTop

theorem tolerance_lim : Tendsto tolerance atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : (11:ℕ) ≠ 0)).comp logX_lim)

structure BinReady (X : ℕ) (s : ℝ) : Prop where
  large : 40 ≤ X
  pos : 0 ≤ s
  rough : 2 ≤ (X:ℝ)^s
  narrow : tolerance X ≤ 1/32
  error : Real.log X / mesh X * 9 ≤ 1/2

theorem binReady_eventually {s : ℝ} (hs : 0 < s) :
    ∀ᶠ X : ℕ in atTop, BinReady X s := by
  filter_upwards [eventually_ge_atTop (40:ℕ),tolerance_lim.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/32)),((tendsto_rpow_atTop hs).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 2] with X hX ht hz
  refine ⟨hX,hs.le,hz,ht.le,?_⟩
  have hl := Real.log_pos (show (1:ℝ) < X by exact_mod_cast (show 1 < X by omega))
  have h : Real.log X / mesh X * 9 = tolerance X / 2 := by
    unfold mesh tolerance
    field_simp
    ring
  rw [h]
  linarith

theorem BinReady.gt_one (h : BinReady X s) : 1 < X := by have := h.large; omega

theorem BinReady.tol_pos (h : BinReady X s) : 0 < tolerance X :=
  div_pos (by norm_num) (pow_pos (Real.log_pos (by exact_mod_cast h.gt_one)) _)

theorem BinReady.thin (h : BinReady X s) :
    (X:ℝ) ^ (9 / mesh X) ≤ 1 + tolerance X := by
  let t := Real.log X / mesh X * 9
  have hx : (1:ℝ) < X := by exact_mod_cast h.gt_one
  have hl := Real.log_pos hx
  have hm := mesh_pos h.gt_one
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ 1/2 := h.error
  have he : tolerance X = 2*t := by
    unfold t mesh tolerance
    field_simp
    ring
  rw [Real.rpow_def_of_pos (by linarith : 0 < (X:ℝ)),
    show Real.log X * (9/mesh X) = t by unfold t;ring,he]
  refine (Real.exp_bound_div_one_sub_of_interval ht (by linarith)).trans ?_
  rw [div_le_iff₀ (by linarith : 0 < 1-t)]
  nlinarith

theorem slot_step (h : BinReady X s) (i : ℕ) :
    max 2 ((X:ℝ)^s) ≤ (slot X s i).1 ∧ (slot X s i).1 ≤ (slot X s i).2 ∧
      (slot X s i).2 ≤ (1+tolerance X)*(slot X s i).1 := by
  have hx : (1:ℝ) < X := by exact_mod_cast h.gt_one
  have hm := mesh_pos h.gt_one
  simp only [slot,edge_step]
  refine ⟨(max_eq_right h.rough).le.trans
    (Real.rpow_le_rpow_of_exponent_le hx.le (edge_lower X s i)),
    Real.rpow_le_rpow_of_exponent_le hx.le (le_add_of_nonneg_right (by positivity)),?_⟩
  rw [Real.rpow_add (by linarith : 0 < (X:ℝ)),mul_comm]
  exact mul_le_mul_of_nonneg_right
    ((Real.rpow_le_rpow_of_exponent_le hx.le (div_le_div_of_nonneg_right
      (by norm_num : (1:ℝ) ≤ 9) hm.le)).trans h.thin) (by positivity)

theorem slot_dyadic (h : BinReady X s) (i : ℕ) :
    max 2 ((X:ℝ)^s) ≤ (slot X s i).1 ∧ (slot X s i).1 ≤ (slot X s i).2 ∧
      (slot X s i).2 ≤ 2*(slot X s i).1 := by
  obtain ⟨h1,h2,h3⟩ := slot_step h i
  exact ⟨h1,h2,h3.trans (mul_le_mul_of_nonneg_right (by linarith [h.narrow])
    (by simp only [slot]; positivity))⟩

theorem slot_small_product {ι : Type*} {I : Finset ι} (h : BinReady X s)
    (hk : I.card ≤ 9) (v : ι → ℕ) :
    (∏ i ∈ I, (slot X s (v i)).2) ≤
      (1+tolerance X) * ∏ i ∈ I, (slot X s (v i)).1 := by
  have hx : (1:ℝ) < X := by exact_mod_cast h.gt_one
  have hx0 : 0 < (X:ℝ) := by linarith
  have hm := mesh_pos h.gt_one
  simp only [slot,edge_step,← Real.rpow_sum_of_pos hx0, sum_add_distrib,sum_const,nsmul_eq_mul]
  rw [Real.rpow_add hx0,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine le_trans ?_ h.thin
  apply Real.rpow_le_rpow_of_exponent_le hx.le
  rw [← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hk) hm.le

def binned (s : ℝ) (cs : List Column) : WeightFamily := fun _ X p =>
  if shell s (share X ∘ p) then
    if StrictMono (tag X s ∘ p) then score cs (edge X s ∘ tag X s ∘ p) else 0
  else score cs (share X ∘ p)

theorem binned_stable (s : ℝ) (cs : List Column) (k : ℕ) :
    stableWeight s (binned s cs k) (score cs) := by
  intro x hx
  let A := {y : Fin k → ℝ | (shell s y ↔ shell s x) ∧ score cs y = score cs x}
  have hA : A ∈ 𝓝 x := (regular_shell hx).and (regular_score hx cs)
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hA
  refine ⟨Metric.ball x (δ/2), Metric.ball_mem_nhds _ (half_pos hδ),?_⟩
  filter_upwards [mesh_inv_lim.eventually (gt_mem_nhds (half_pos hδ)),
    eventually_gt_atTop (1:ℕ)] with X hX hx'
  intro p hp
  have hdist := Metric.mem_ball.mp hp
  have hm : share X ∘ p ∈ A := hball (Metric.mem_ball.mpr (hdist.trans (half_lt_self hδ)))
  unfold binned
  by_cases h : shell s (share X ∘ p)
  · rw [ite_eq_left h]
    have hu : dist (edge X s ∘ tag X s ∘ p) (share X ∘ p) < δ/2 := by
      refine (dist_pi_lt_iff (half_pos hδ)).mpr fun i => ?_
      obtain ⟨hl,hr⟩ := edge_label hx' (h.2 i)
      rw [edge_step] at hr
      change dist (edge X s (label X s ((share X ∘ p) i))) ((share X ∘ p) i) < δ/2
      rw [Real.dist_eq,abs_of_neg (sub_neg.mpr hl)]
      linarith
    have hq := hball (Metric.mem_ball.mpr ((dist_triangle _ _ _).trans_lt
      (show dist (edge X s ∘ tag X s ∘ p) (share X ∘ p) + dist (share X ∘ p) x < δ
        by linarith)))
    have hs : StrictMono (tag X s ∘ p) := fun i j hij =>
      (edge_strict hx' s).lt_iff_lt.mp ((hq.1.mpr (hm.1.mp h)).1 hij)
    rw [ite_eq_left hs]
    exact hq.2
  · rw [ite_eq_right h]
    exact hm.2

theorem uniform_score_bound (cs : List Column) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k, k ≤ 9 → ∀ x : Fin k → ℝ, |score cs x| ≤ C := by
  choose c hc h using score_bound cs
  refine ⟨1 + ∑ i ∈ range 10, c i, le_add_of_nonneg_right (sum_nonneg fun i _ => hc i),?_⟩
  intro k hk x
  exact (h k x).trans ((single_le_sum (fun i _ => hc i)
    (mem_range.mpr (show k < 10 by omega))).trans (le_add_of_nonneg_left zero_le_one))

theorem obeys_binned {C : ℝ} {cs : List Column} (hC : 1 ≤ C)
    (hc : ∀ k, k ≤ 9 → ∀ x : Fin k → ℝ, |score cs x| ≤ C) (s : ℝ) :
    obeys s C cs (binned s cs) := by
  refine ⟨by linarith, ?_⟩
  intro d hd
  refine ⟨Eventually.of_forall fun X p => ?_, binned_stable s cs _⟩
  have h := hc (d+1) (by rw [mem_Icc] at hd;omega)
  unfold binned
  split_ifs
  · exact h _
  · rw [abs_zero]; linarith
  · exact h _

end
end AdjacentPair.Ord

end FileOrdBins

section FileOrdBoxes

/-! Exact reconstruction of the binned score from independent prime boxes. -/
namespace AdjacentPair.Ord
open Finset Filter Goldbach.DSBox Shares
open scoped Classical Topology
noncomputable section

variable {X n k p : ℕ} {s C : ℝ} {cs : List Column}

def intervals (X : ℕ) (s : ℝ) (v : Fin k → ℕ) := List.ofFn (slot X s ∘ v)
def bottom (X : ℕ) (s : ℝ) (v : Fin k → ℕ) := ∏ i, (slot X s (v i)).1
def topValue (X : ℕ) (s : ℝ) (v : Fin k → ℕ) := ∏ i, (slot X s (v i)).2

def strips (X : ℕ) (s : ℝ) (k : ℕ) :=
  (Fintype.piFinset fun _ : Fin k => basket X s).filter StrictMono

def boxes (X : ℕ) (s : ℝ) (k : ℕ) := (strips X s k).filter fun v =>
  (X:ℝ)/5 ≤ topValue X s v ∧ bottom X s v ≤ 15*(X:ℝ)/8

def tiled (X : ℕ) (s : ℝ) (cs : List Column) : Bundle (Σ k : ℕ, Fin k → ℕ) where
  I := (Icc 1 9).sigma (boxes X s)
  words v := intervals X s v.2
  coeff v := Real.log X * score cs (edge X s ∘ v.2)

variable {v t : Fin k → ℕ}

theorem top_le (h : BinReady X s) (hk : k ≤ 9) (v : Fin k → ℕ) :
    topValue X s v ≤ (1+tolerance X)*bottom X s v :=
  slot_small_product h (by simpa) v

theorem box_left (h : BinReady X s) (hk : k ≤ 9) (hv : v ∈ boxes X s k) :
    (X:ℝ)/6 < bottom X s v := by
  have h1 := (mem_filter.mp hv).2.1
  have hx := h.large
  have h2 : (0:ℝ) < X := by positivity
  have h3 : 0 ≤ bottom X s v := prod_nonneg fun _ _ => by simp only [slot];positivity
  nlinarith [top_le h hk v,mul_le_mul_of_nonneg_right h.narrow h3]

theorem box_right (h : BinReady X s) (hk : k ≤ 9) (hv : v ∈ boxes X s k) :
    topValue X s v ≤ 2*X := by
  have h1 := (mem_filter.mp hv).2.2
  have h3 : 0 ≤ bottom X s v := prod_nonneg fun _ _ => by simp only [slot];positivity
  nlinarith [top_le h hk v,mul_le_mul_of_nonneg_right h.narrow h3]

theorem box_cutoff (h : BinReady X s) (hv : v ∈ boxes X s k) (i : Fin k) :
    (slot X s (v i)).1 ≤ 4*X := by
  have hx (j : Fin k) (_ : j ∈ univ) : 1 ≤ (slot X s (v j)).1 :=
    (by norm_num : (1:ℝ) ≤ 2).trans ((le_max_left _ _).trans (slot_step h _).1)
  have h1 := (mem_filter.mp hv).2.2
  have ht : (slot X s (v i)).1 ≤ bottom X s v :=
    by
      unfold bottom
      rw [← mul_prod_erase _ _ (mem_univ i)]
      exact le_mul_of_one_le_right ((by norm_num : (0:ℝ) ≤ 1).trans (hx i (mem_univ i)))
        (one_le_prod₀ fun j _ => hx j (mem_univ j))
  linarith

theorem mem_strips {v : Fin k → ℕ} :
    v ∈ strips X s k ↔ (∀ i, v i ∈ basket X s) ∧ StrictMono v := by
  rw [strips,mem_filter,Fintype.mem_piFinset]

theorem box_interior (h : BinReady X s) (hk : k ∈ Icc 1 9) (hv : v ∈ boxes X s k) :
    Interior X ((X:ℝ)^s) (intervals X s v) := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp hk
  refine ⟨by simpa [intervals],by simpa [intervals],?_,?_,?_,?_⟩
  · intro e he
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
    exact slot_dyadic h _
  · intro e he
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
    exact box_cutoff h hv i
  · simpa [intervals,aprod,List.map_ofFn,List.prod_ofFn,bottom] using box_left h h2 hv
  · simpa [intervals,upperProduct,List.map_ofFn,List.prod_ofFn,topValue,Y] using box_right h h2 hv

theorem tiled_bounded (h : BinReady X s) (hC : 1 ≤ C)
    (hc : ∀ k, k ≤ 9 → ∀ x : Fin k → ℝ, |score cs x| ≤ C) :
    (tiled X s cs).Bounded X ((X:ℝ)^s) (Real.log X * C) := by
  refine ⟨mul_nonneg (Real.log_natCast_nonneg _) (by linarith),?_,?_⟩
  · intro v hv
    have hk := (mem_Icc.mp (mem_sigma.mp hv).1).2
    simp only [tiled,abs_mul,abs_of_nonneg (Real.log_natCast_nonneg X)]
    exact mul_le_mul_of_nonneg_left (hc _ hk _) (Real.log_natCast_nonneg _)
  · intro v hv
    exact box_interior h (mem_sigma.mp hv).1 (mem_sigma.mp hv).2

theorem ofFn_words_iff {p : Fin k → ℕ} :
    List.ofFn p ∈ words (intervals X s v) ↔
      ∀ i, p i ∈ primesIn (slot X s (v i)).1 (slot X s (v i)).2 := by
  rw [forall_words,List.forall₂_iff_get,intervals]
  constructor
  · intro h i
    have hi := h.2 i.val (by simp) (by simp)
    simp only [List.get_ofFn] at hi
    exact hi
  · intro h
    refine ⟨by simp,fun i h1 h2 => ?_⟩
    rw [List.get_ofFn,List.get_ofFn]
    exact h ⟨i,by simpa using h1⟩

theorem words_slot_iff (h : BinReady X s) {p : Fin k → ℕ} :
    List.ofFn p ∈ words (intervals X s v) ↔
      (∀ i, (p i).Prime ∧ (X:ℝ)^s < p i) ∧ tag X s ∘ p = v := by
  rw [ofFn_words_iff]
  simp only [slot_iff h.gt_one,funext_iff,Function.comp_apply]
  exact ⟨fun hh => ⟨fun i => ⟨(hh i).1,(hh i).2.1⟩,fun i => (hh i).2.2⟩,
    fun hh i => ⟨(hh.1 i).1,(hh.1 i).2,hh.2 i⟩⟩

theorem slot_subproduct {p : Fin k → ℕ} (hp : List.ofFn p ∈ words (intervals X s v))
    (J : Finset (Fin k)) :
    (∏ i ∈ J, (slot X s (v i)).1) ≤ ((∏ i ∈ J, p i : ℕ) : ℝ) ∧
    ((∏ i ∈ J, p i : ℕ) : ℝ) ≤ ∏ i ∈ J, (slot X s (v i)).2 := by
  rw [Nat.cast_prod]
  have h (i : Fin k) := mem_primesIn.mp (ofFn_words_iff.mp hp i)
  exact ⟨prod_le_prod₀ (fun _ _ => by simp only [slot];positivity) (fun i _ => (h i).2.1.le),
    prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => (h i).2.2)⟩

theorem slot_mono (h : BinReady X s) {p : Fin k → ℕ} (hv : StrictMono v)
    (hp : List.ofFn p ∈ words (intervals X s v)) : StrictMono p := by
  obtain ⟨h1,rfl⟩ := (words_slot_iff h).mp hp
  intro i j hij
  exact lt_of_not_ge fun hn => (hv hij).not_ge
    (tag_mono h.gt_one (h1 j).2 (h1 j).1.pos (h1 i).2 (h1 i).1.pos hn)

theorem words_slot_packet (h : BinReady X s) {p : Fin k → ℕ}
    (hv : StrictMono v) (hn : n ≤ 2*X)
    (hp : List.ofFn p ∈ words (intervals X s v)) (he : pref p = n) :
    p ∈ packet X s k n := by
  have hh := ((words_slot_iff h).mp hp).1
  refine mem_packet.mpr ⟨fun i => mem_primesIn.mpr ⟨(hh i).1,(hh i).2,?_⟩,slot_mono h hv hp,he⟩
  have hpn : p i ∣ pref p := dvd_prod_of_mem _ (mem_univ i)
  have hpp : 0 < pref p := prod_pos fun j _ => (hh j).1.pos
  have hpX : p i ≤ 2*X := (Nat.le_of_dvd hpp hpn).trans (he.le.trans hn)
  rw [Real.rpow_two]
  have hX := h.large
  exact_mod_cast hpX.trans (show 2*X ≤ X^2 by nlinarith)

theorem packet_words_slot (h : BinReady X s) {p : Fin k → ℕ} (hp : p ∈ packet X s k n) :
    List.ofFn p ∈ words (intervals X s (tag X s ∘ p)) := by
  have hh (i : Fin k) := mem_primesIn.mp ((mem_packet.mp hp).1 i)
  exact (words_slot_iff h).mpr ⟨fun i => ⟨(hh i).1,(hh i).2.1⟩,rfl⟩

theorem count_words_packet (h : BinReady X s) (hn : n ≤ 2*X) (hv : StrictMono v) :
    countWords (intervals X s v) n =
      ((packet X s k n).filter fun p => tag X s ∘ p = v).card := by
  symm
  refine card_bij (fun p _ => List.ofFn p) ?_ (fun _ _ _ _ he => List.ofFn_injective he) ?_
  · intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    rw [← he]
    exact mem_filter.mpr ⟨packet_words_slot h hp,by rw [List.prod_ofFn]; exact (mem_packet.mp hp).2.2⟩
  · intro u hu
    obtain ⟨hu,he⟩ := mem_filter.mp hu
    have hlen : u.length = k := (word_length hu).trans (List.length_ofFn)
    obtain ⟨p,rfl⟩ : ∃ p : Fin k → ℕ, List.ofFn p = u :=
      ⟨_, (List.ofFn_congr hlen u.get).symm.trans (List.ofFn_get u)⟩
    rw [List.prod_ofFn] at he
    exact ⟨p,mem_filter.mpr ⟨words_slot_packet h hv hn hu he,((words_slot_iff h).mp hu).2⟩,rfl⟩

theorem packet_box_mem (h : BinReady X s) {p : Fin k → ℕ} (hp : p ∈ packet X s k n)
    (h1 : X ≤ 5*n) (h2 : 8*n ≤ 15*X) (ht : StrictMono (tag X s ∘ p)) :
    tag X s ∘ p ∈ boxes X s k := by
  have hh (i : Fin k) := mem_primesIn.mp ((mem_packet.mp hp).1 i)
  have hm : tag X s ∘ p ∈ strips X s k := mem_strips.mpr ⟨fun i =>
    label_mem h.gt_one h.pos ((share_lt h.gt_one (hh i).1.pos).mpr (hh i).2.1)
      ((share_le h.gt_one (hh i).1.pos).mpr (hh i).2.2),ht⟩
  have ha : bottom X s (tag X s ∘ p) ≤ (n:ℝ) ∧ (n:ℝ) ≤ topValue X s (tag X s ∘ p) := by
    rw [← (mem_packet.mp hp).2.2]
    exact slot_subproduct (packet_words_slot h hp) univ
  refine mem_filter.mpr ⟨hm,le_trans ?_ ha.2,ha.1.trans ?_⟩
  · rw [div_le_iff₀ (by norm_num : (0:ℝ) < 5),mul_comm]
    exact_mod_cast h1
  · rw [le_div_iff₀ (by norm_num : (0:ℝ) < 8),mul_comm]
    exact_mod_cast h2

theorem packet_shell (h : BinReady X s) {p : Fin k → ℕ} (hp : p ∈ packet X s k n) :
    shell s (share X ∘ p) := by
  have hh (i : Fin k) := mem_primesIn.mp ((mem_packet.mp hp).1 i)
  exact (shell_tuple_iff h.gt_one (fun i => (hh i).1)).mpr
    ⟨(mem_packet.mp hp).2.1,fun i => (hh i).2.1⟩

theorem sum_box_indicator (h : BinReady X s) (hn : n ≤ 2*X) (f : (Fin k → ℕ) → ℝ) :
    (∑ v ∈ boxes X s k, f v * countWords (intervals X s v) n) =
      ∑ p ∈ packet X s k n,
        if tag X s ∘ p ∈ boxes X s k then f (tag X s ∘ p) else 0 := by
  have hrow (v : Fin k → ℕ) (hv : v ∈ boxes X s k) :
      f v * countWords (intervals X s v) n =
        ∑ p ∈ packet X s k n, if tag X s ∘ p = v then f v else 0 := by
    rw [count_words_packet h hn (mem_strips.mp (mem_filter.mp hv).1).2,
      ← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  rw [sum_congr rfl hrow,sum_comm]
  exact sum_congr rfl fun p _ => sum_ite_eq _ _ f

theorem sum_box_packet (h : BinReady X s) (h1 : X ≤ 5*n) (h2 : 8*n ≤ 15*X)
    (cs : List Column) (k : ℕ) :
    (∑ v ∈ boxes X s k,
      (Real.log X * score cs (edge X s ∘ v)) * countWords (intervals X s v) n) =
      Real.log X * packetWeight X s (binned s cs k X) n := by
  rw [sum_box_indicator h (by omega : n ≤ 2*X)
    (fun v => Real.log X * score cs (edge X s ∘ v)),packetWeight,mul_sum]
  refine sum_congr rfl fun p hp => ?_
  have ht := packet_shell h hp
  have hm : tag X s ∘ p ∈ boxes X s k ↔ StrictMono (tag X s ∘ p) :=
    ⟨fun hx => (mem_strips.mp (mem_filter.mp hx).1).2,packet_box_mem h hp h1 h2⟩
  simp only [binned,ht,↓reduceIte,hm,mul_ite,mul_zero]

theorem packet_one (h : BinReady X s) (hn : (X:ℝ)^s < n) (hn' : n ≤ 2*X)
    {δ : ℝ} (hc : ∀ c ∈ cs, admitted δ c) :
    packetWeight X s (binned s cs 1 X) n = atom n := by
  let t : Fin 1 → ℕ := fun _ => n
  have h₁ (p : Fin 1 → ℕ) (hp : p ∈ packet X s 1 n) : p = t := by
    funext i
    have hp' := (mem_packet.mp hp).2.2
    rw [pref,Fin.prod_univ_one] at hp'
    rwa [Subsingleton.elim i 0]
  have hmono {α : Type} [Preorder α] (f : Fin 1 → α) : StrictMono f :=
    fun i j hij => (hij.ne (Subsingleton.elim i j)).elim
  by_cases hp : n.Prime
  · have hX := h.large
    have hh : (n:ℝ) ≤ (X:ℝ)^(2:ℝ) := by
      rw [Real.rpow_two]
      exact_mod_cast hn'.trans (show 2*X ≤ X^2 by nlinarith)
    have ht : t ∈ packet X s 1 n := mem_packet.mpr
      ⟨fun i => mem_primesIn.mpr ⟨hp,hn,hh⟩,hmono t,by simp [pref,t]⟩
    rw [packetWeight,sum_eq_single_of_mem _ ht (fun p hp' hne => (hne (h₁ p hp')).elim)]
    simp [binned,hmono,score_prime cs hc,atom,hp]
  · rw [atom,ite_eq_right hp]
    refine sum_eq_zero fun p hp' => ?_
    have ht := (h₁ p hp') ▸ hp'
    exact (hp (mem_primesIn.mp ((mem_packet.mp ht).1 0)).1).elim

theorem sum_degrees (f : ℕ → ℝ) :
    ∑ k ∈ Icc 1 9, f k = f 1 + ∑ d ∈ Icc 1 8, f (d+1) := by
  have he : Icc (1:ℕ) 9 = insert 1 (Icc 2 9) := by
    ext i; simp;omega
  rw [he,sum_insert (by decide)]
  congr 1
 

theorem tiled_matches (h : BinReady X s) (hs : (X:ℝ)^s < X/8)
    {δ : ℝ} (hc : ∀ c ∈ cs, admitted δ c) :
    (tiled X s cs).Matches X (arithmetic X s (binned s cs)) := by
  intro n h1 h2
  have hn : (X:ℝ)^s < n := by linarith [show (X:ℝ) ≤ 5*n by exact_mod_cast h1]
  simp only [Bundle.raw,tiled,Finset.sum_sigma,sum_box_packet h h1 h2,← mul_sum]
  rw [sum_degrees (fun k => packetWeight X s (binned s cs k X) n),
    packet_one h hn (by omega) hc,arithmetic]

theorem strips_card (X k : ℕ) (s : ℝ) :
    (strips X s k).card ≤ (basket X s).card ^ k := by
  exact (card_filter_le _ _).trans_eq (by simp)

theorem tiled_card (X : ℕ) (s : ℝ) (cs : List Column) :
    (tiled X s cs).I.card ≤ 9 * ((basket X s).card + 1)^9 := by
  simp only [tiled,card_sigma]
  refine (sum_le_sum (g := fun _ => ((basket X s).card+1)^9) ?_).trans ?_
  · intro k hk
    refine (card_filter_le _ _).trans ((strips_card X k s).trans ?_)
    exact (Nat.pow_le_pow_left (Nat.le_add_right _ 1) k).trans
      (Nat.pow_le_pow_right (by omega) (mem_Icc.mp hk).2)
  · simp

def centralBand (X n : ℕ) : Prop := X ≤ 5*n ∧ 8*n ≤ 15*X

def flank (X n : ℕ) : Prop :=
  (X:ℝ)/5 - 2*X*tolerance X ≤ n ∧ (n:ℝ) ≤ 15*X/8 + 2*X*tolerance X

theorem tiled_near (h : BinReady X s) (hn : (tiled X s cs).raw n ≠ 0) : flank X n := by
  obtain ⟨⟨k,v⟩,hv,hn'⟩ := exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨hk,hv⟩ : k ∈ Icc 1 9 ∧ v ∈ boxes X s k := mem_sigma.mp hv
  have hc : (countWords (intervals X s v) n:ℝ) ≠ 0 := right_ne_zero_of_mul hn'
  have hn2 := (countWords_support (box_interior h hk hv) hc).2.1
  have hmono := (mem_strips.mp (mem_filter.mp hv).1).2
  rw [count_words_packet h hn2 hmono] at hc
  obtain ⟨p,hpm⟩ := card_pos.mp (Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp hc))
  obtain ⟨hp,rfl⟩ := mem_filter.mp hpm
  have hm := slot_subproduct (packet_words_slot h hp) univ
  change bottom X s _ ≤ (pref p:ℝ) ∧ (pref p:ℝ) ≤ topValue X s _ at hm
  rw [(mem_packet.mp hp).2.2] at hm
  have h1 := (mem_filter.mp hv).2
  have h2 := top_le h (mem_Icc.mp hk).2 (tag X s ∘ p)
  have h3 : bottom X s (tag X s ∘ p) ≤ 2*X := by linarith [h1.2]
  constructor <;> linarith [h1.1,h1.2,hm.1,hm.2,mul_le_mul_of_nonneg_right h3 h.tol_pos.le]

theorem tiled_raw_bound (h : BinReady X s) (hC : 1 ≤ C)
    (hc : ∀ k, k ≤ 9 → ∀ x : Fin k → ℝ, |score cs x| ≤ C) (hn : n ≤ 2*X) :
    |(tiled X s cs).raw n| ≤ 9*(Real.log X*C) := by
  have hl := Real.log_natCast_nonneg X
  have h0 : 0 ≤ Real.log X*C := mul_nonneg hl (by linarith)
  simp only [Bundle.raw,tiled,Finset.sum_sigma]
  refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum (g := fun _ => Real.log X*C) ?_)).trans ?_
  · intro k hk
    rw [sum_box_indicator h hn (fun v => Real.log X * score cs (edge X s ∘ v))]
    refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum (g := fun _ => Real.log X*C) ?_)).trans ?_
    · intro p _
      split_ifs
      · rw [abs_mul,abs_of_nonneg hl]
        exact mul_le_mul_of_nonneg_left (hc k (mem_Icc.mp hk).2 _) hl
      · rwa [abs_zero]
    · rw [sum_const,nsmul_eq_mul]
      exact mul_le_of_le_one_left h0 (by exact_mod_cast packet_card_le X s k n)
  · norm_num [sum_const,Nat.card_Icc]

end
end AdjacentPair.Ord

end FileOrdBoxes

section FileOrdMark

/-! A divisor description of the visible columns. -/
namespace AdjacentPair.Ord
open Finset Filter Goldbach.DSBox Shares
open scoped Classical Topology
noncomputable section

variable {X n k : ℕ} {s δ : ℝ} {c : Column} {cs : List Column}

def marksPool (X : ℕ) (s : ℝ) (c : Column) : Finset (Fin c.n → ℕ) :=
  (primeTuples X s 2 c.n).filter fun t =>
    StrictMono (tag X s ∘ t) ∧ c.contains (edge X s ∘ tag X s ∘ t)

def taken (X : ℕ) (s : ℝ) (c : Column) (n : ℕ) :=
  (marksPool X s c).filter fun t => pref t ∣ n

def countScore (X : ℕ) (s : ℝ) (cs : List Column) (n : ℕ) : ℝ :=
  1 + (cs.map (fun c => c.price * (taken X s c n).card)).sum

def veryLarge (X : ℕ) (s : ℝ) : Prop :=
  BinReady X s ∧ 2*(X:ℝ)^(23/36:ℝ) < X/5 ∧
  2*(X:ℝ) < (X:ℝ)^(10*s) ∧ (X:ℝ)^s < X/8

def rough (X : ℕ) (s : ℝ) (n : ℕ) := ∀ p : ℕ, p.Prime → p ∣ n → (X:ℝ)^s < p

def collision (X : ℕ) (s : ℝ) (n : ℕ) :=
  ∃ p q : ℕ, (X:ℝ)^s < p ∧ p ≤ q ∧ (q:ℝ) ≤ (1+tolerance X)*p ∧ p*q ∣ n

theorem veryLarge_eventually (hs : 1/10 < s) (hs' : s < 1) :
    ∀ᶠ X in atTop, veryLarge X s := by
  have h1 : 0 < 10*s-1 := by linarith
  have hh := ((tendsto_rpow_atTop h1).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_gt_atTop 2
  have hk := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1-23/36)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_gt_atTop 10
  filter_upwards [binReady_eventually (by linarith : 0 < s),rough_threshold hs',hh,hk]
    with X h ht h₂ h₁
  have hx : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by have := h.large;omega)
  change 2 < (X:ℝ)^(10*s-1) at h₂
  change 10 < (X:ℝ)^(1-23/36:ℝ) at h₁
  rw [Real.rpow_sub hx,Real.rpow_one,lt_div_iff₀ (by positivity)] at h₂ h₁
  exact ⟨h,by linarith,h₂,ht⟩

theorem admitted_upper (hδ : 0 < δ) (hc : admitted δ c) {v : Fin c.n → ℝ}
    (hm : c.contains v) : ∑ i, v i ≤ 23/36 := by
  rcases hc.2.2.2 with hs | ⟨T,_,_,hl⟩
  · linarith [hs v hm]
  · have h := (hl v hm).2.1
    linarith

theorem pool_values {t : Fin c.n → ℕ} (ht : t ∈ marksPool X s c) :
    ∀ i, (t i).Prime ∧ (X:ℝ)^s < t i ∧ (t i:ℝ) ≤ (X:ℝ)^(2:ℝ) :=
  fun i => mem_primesIn.mp (Fintype.mem_piFinset.mp (mem_filter.mp ht).1 i)

theorem pool_slot (h : BinReady X s) {t : Fin c.n → ℕ} (ht : t ∈ marksPool X s c) :
    List.ofFn t ∈ words (intervals X s (tag X s ∘ t)) :=
  (words_slot_iff h).mpr ⟨fun i => ⟨(pool_values ht i).1,(pool_values ht i).2.1⟩,rfl⟩

theorem pool_small (h : veryLarge X s) (hδ : 0 < δ) (hc : admitted δ c)
    {t : Fin c.n → ℕ} (ht : t ∈ marksPool X s c) : 5*pref t < X := by
  have h1 : (1:ℝ) < X := by exact_mod_cast h.1.gt_one
  have h2 := top_le h.1 (hc.2.1.trans (by decide : 5 ≤ 9)) (tag X s ∘ t)
  have h3 : (pref t:ℝ) ≤ topValue X s (tag X s ∘ t) :=
    (slot_subproduct (pool_slot h.1 ht) univ).2
  have hb : bottom X s (tag X s ∘ t) ≤ (X:ℝ)^(23/36:ℝ) := by
    unfold bottom
    simp only [slot,← Real.rpow_sum_of_pos (by linarith : 0 < (X:ℝ))]
    exact Real.rpow_le_rpow_of_exponent_le h1.le
      (admitted_upper hδ hc (mem_filter.mp ht).2.2)
  have ht' : (pref t:ℝ) < (X:ℝ)/5 := (h3.trans (h2.trans
    (mul_le_mul (by linarith [h.1.narrow]) hb (by unfold bottom; simp only [slot];positivity)
      (by norm_num : (0:ℝ) ≤ 2)))).trans_lt h.2.1
  rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 5),mul_comm] at ht'
  exact_mod_cast ht'

theorem pref_comp {m : ℕ} (p : Fin k → ℕ) (v : Fin m ↪o Fin k) :
    pref (p ∘ v) = ∏ i ∈ univ.map v.toEmbedding, p i :=
  (prod_map _ v.toEmbedding p).symm

theorem pref_comp_dvd {m : ℕ} (p : Fin k → ℕ) (v : Fin m ↪o Fin k) :
    pref (p ∘ v) ∣ pref p := by
  rw [pref_comp]
  exact prod_dvd_prod_of_subset _ _ _ (subset_univ _)

theorem mark_embedding (h : BinReady X s) {t : Fin c.n → ℕ}
    {p : Fin k → ℕ} (ht : t ∈ taken X s c n) (hp : p ∈ packet X s k n) :
    ∃ v : Fin c.n ↪o Fin k, p ∘ v = t := by
  obtain ⟨ht,hdiv⟩ := mem_filter.mp ht
  have hm := slot_mono h (mem_filter.mp ht).2.1 (pool_slot h ht)
  obtain ⟨hp1,hp2,hp3⟩ := mem_packet.mp hp
  have hn : 0 < n := hp3 ▸ (pref_pos (Fintype.mem_piFinset.mpr hp1))
  have hv (j : Fin c.n) : ∃ i : Fin k, p i = t j := by
    have hd : t j ∣ n := (dvd_prod_of_mem _ (mem_univ j)).trans hdiv
    have hj := (Nat.mem_primeFactorsList hn.ne').mpr ⟨(pool_values ht j).1,hd⟩
    rw [← packet_ofFn hp] at hj
    exact List.mem_ofFn.mp hj
  choose f hf using hv
  have hmono : StrictMono f := by
    intro i j hij
    rw [← hp2.lt_iff_lt,hf,hf]
    exact hm hij
  exact ⟨OrderEmbedding.ofStrictMono f hmono,funext hf⟩

theorem taken_card (h : veryLarge X s) (hδ : 0 < δ) (hc : admitted δ c)
    (hn : X ≤ 5*n) {p : Fin k → ℕ} (hp : p ∈ packet X s k n)
    (hs : StrictMono (tag X s ∘ p)) :
    ((taken X s c n).card:ℝ) = marks c (edge X s ∘ tag X s ∘ p) := by
  let T := (univ : Finset (Fin c.n ↪o Fin k)).filter fun v : Fin c.n ↪o Fin k =>
    c.n < k ∧ c.contains ((edge X s ∘ tag X s ∘ p) ∘ v)
  have he : T.card = (taken X s c n).card := by
    refine card_bij (fun v _ => p ∘ v) ?_ ?_ ?_
    · intro v hv
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨Fintype.mem_piFinset.mpr
        (fun i => (mem_packet.mp hp).1 (v i)),hs.comp v.strictMono,
        (mem_filter.mp hv).2.2⟩,?_⟩
      rw [← (mem_packet.mp hp).2.2]
      exact pref_comp_dvd p v
    · intro v hv w hw he
      apply DFunLike.ext
      intro i
      exact (mem_packet.mp hp).2.1.injective (congrFun he i)
    · intro t ht
      obtain ⟨v,rfl⟩ := mark_embedding h.1 ht hp
      have hlt : c.n < k := by
        have hle : c.n ≤ k := by
          simpa using Fintype.card_le_of_injective v v.injective
        refine hle.lt_of_ne ?_
        intro he
        have hbij := (Fintype.bijective_iff_injective_and_card v).mpr
          ⟨v.injective,by simpa⟩
        have hsmall := pool_small h hδ hc (mem_filter.mp ht).1
        rw [pref_comp,map_univ_of_surjective (f := v.toEmbedding) hbij.2,
          ← show pref p = ∏ i, p i from rfl,(mem_packet.mp hp).2.2] at hsmall
        omega
      exact ⟨v,mem_filter.mpr ⟨mem_univ _,hlt,(mem_filter.mp (mem_filter.mp ht).1).2.2⟩,rfl⟩
  rw [← he,marks,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem countScore_eq (h : veryLarge X s) (hδ : 0 < δ)
    (hc : ∀ c ∈ cs, admitted δ c) (hn : X ≤ 5*n) {p : Fin k → ℕ}
    (hp : p ∈ packet X s k n) (hs : StrictMono (tag X s ∘ p)) :
    countScore X s cs n = score cs (edge X s ∘ tag X s ∘ p) := by
  unfold countScore score
  congr 2
  exact List.map_congr_left fun c hc' => congrArg (c.price * ·)
    (taken_card h hδ (hc c hc') hn hp hs)

theorem factor_degree {α : Type*} {I : Finset α} {f : α → ℕ} (h : veryLarge X s)
    (hl : ∀ i ∈ I, (X:ℝ)^s < f i) (hu : ∏ i ∈ I, f i ≤ 2*X) : I.card ≤ 9 := by
  have hX : (1:ℝ) ≤ X := by exact_mod_cast h.1.gt_one.le
  by_contra! hk
  have hc : (X:ℝ)^(10*s) ≤ 2*X := by
    calc
      _ = ((X:ℝ)^s)^10 := by
        rw [← Real.rpow_mul_natCast (by positivity)]
        push_cast; ring_nf
      _ ≤ ((X:ℝ)^s)^I.card := pow_le_pow_right₀ (Real.one_le_rpow hX h.1.pos) hk
      _ = ∏ _i ∈ I, (X:ℝ)^s := (prod_const _).symm
      _ ≤ ∏ i ∈ I, (f i:ℝ) := prod_le_prod₀ (fun _ _ => by positivity) (fun i hi => (hl i hi).le)
      _ ≤ 2*X := by exact_mod_cast hu
  exact h.2.2.1.not_ge hc

theorem factors_packet (h : veryLarge X s) (hn : centralBand X n)
    (hr : rough X s n) (hsep : ¬ collision X s n) :
    ∃ (k : ℕ) (p : Fin k → ℕ), k ∈ Icc 1 9 ∧ p ∈ packet X s k n ∧ StrictMono (tag X s ∘ p) := by
  let t := n.primeFactorsList
  let p := t.get
  have hX := h.1.large
  have hn0 : 1 < n := by unfold centralBand at hn;omega
  have hn2 : n ≤ 2*X := by unfold centralBand at hn;omega
  have hn' : n ≠ 0 := by omega
  have hm : Monotone p := (Nat.primeFactorsList_sorted n).monotone_get
  have hprod : pref p = n := by
    rw [pref,← Fin.prod_ofFn]
    exact (congrArg List.prod (List.ofFn_get t)).trans (Nat.prod_primeFactorsList hn')
  have hp (i : Fin t.length) : (p i).Prime ∧ p i ∣ n :=
    (Nat.mem_primeFactorsList hn').mp (List.get_mem t i)
  have hv (i : Fin t.length) : (X:ℝ)^s < p i := hr _ (hp i).1 (hp i).2
  have hmon : StrictMono (tag X s ∘ p) := by
    intro i j hij
    have hle := tag_mono h.1.gt_one (hv i) (hp i).1.pos (hv j) (hp j).1.pos (hm hij.le)
    refine lt_of_le_of_ne hle ?_
    change tag X s (p i) ≠ tag X s (p j)
    intro he
    have hi := mem_primesIn.mp ((slot_iff h.1.gt_one (tag X s (p i))).mpr
      ⟨(hp i).1,hv i,rfl⟩)
    have hj := mem_primesIn.mp ((slot_iff h.1.gt_one (tag X s (p i))).mpr
      ⟨(hp j).1,hv j,he.symm⟩)
    have hd : p i * p j ∣ n := by
      rw [← hprod,pref,← prod_pair (f := p) hij.ne]
      exact prod_dvd_prod_of_subset _ _ _ (subset_univ _)
    exact hsep ⟨p i,p j,hv i,hm hij.le,hj.2.2.trans (((slot_step h.1 _).2.2).trans
      (mul_le_mul_of_nonneg_left hi.2.1.le (by linarith [h.1.tol_pos]))),hd⟩
  have hk1 : 1 ≤ t.length := by
    by_contra! hh
    have : t = [] := List.length_eq_zero_iff.mp (by omega)
    have he : t.prod = n := Nat.prod_primeFactorsList hn'
    rw [this,List.prod_nil] at he
    omega
  have hk2 : t.length ≤ 9 := by
    simpa using factor_degree (f := p) (I := univ) h (fun i _ => hv i) (hprod.le.trans hn2)
  have htu (i : Fin t.length) : (p i:ℝ) ≤ (X:ℝ)^(2:ℝ) := by
    rw [Real.rpow_two]
    exact_mod_cast (Nat.le_of_dvd (by omega) (hp i).2).trans
      (hn2.trans (show 2*X ≤ X^2 by nlinarith))
  refine ⟨t.length,p,mem_Icc.mpr ⟨hk1,hk2⟩,mem_packet.mpr
    ⟨fun i => mem_primesIn.mpr ⟨(hp i).1,hv i,htu i⟩,?_,hprod⟩,hmon⟩
  exact fun i j hij => (hm hij.le).lt_of_ne fun he => (hmon hij).ne (congrArg (tag X s) he)

theorem arithmetic_degrees (h : veryLarge X s) (hn : centralBand X n)
    (hc : ∀ c ∈ cs, admitted δ c) :
    arithmetic X s (binned s cs) n =
      ∑ k ∈ Icc 1 9, packetWeight X s (binned s cs k X) n := by
  unfold centralBand at hn
  have hsmall : (X:ℝ)^s < n := h.2.2.2.trans_le (by
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 8)]
    exact_mod_cast (show X ≤ n*8 by omega))
  rw [sum_degrees (fun k => packetWeight X s (binned s cs k X) n),
    packet_one h.1 hsmall (by omega) hc,arithmetic]

def rawScore (X : ℕ) (s : ℝ) (cs : List Column) (n : ℕ) :=
  if rough X s n then countScore X s cs n else 0

theorem arithmetic_collision (h : veryLarge X s) (hδ : 0 < δ) (hc : ∀ c ∈ cs, admitted δ c)
    (hn : centralBand X n) (hsep : ¬ collision X s n) :
    arithmetic X s (binned s cs) n = rawScore X s cs n := by
  rw [arithmetic_degrees h hn hc,rawScore]
  split_ifs with hr
  · obtain ⟨k,p,hk,hp,ht⟩ := factors_packet h hn hr hsep
    have hlen : k = n.primeFactorsList.length := by rw [← packet_ofFn hp,List.length_ofFn]
    rw [sum_eq_single_of_mem k hk (fun i _ hne => by
      by_contra hu
      exact hne ((packet_degree hu).trans hlen.symm)),packetWeight,
      sum_eq_single_of_mem p hp (fun q hq hne =>
        (hne (card_le_one.mp (packet_card_le X s k n) _ hq _ hp)).elim),
      countScore_eq h hδ hc hn.1 hp ht]
    simp only [binned,packet_shell h.1 hp,ht,↓reduceIte]
  · refine sum_eq_zero fun k _ => sum_eq_zero fun p hp => (hr ?_).elim
    exact fun _ hq hd => packet_rough hp hq hd

def bigDivisors (X : ℕ) (s : ℝ) (n : ℕ) := n.primeFactors.filter fun p : ℕ => (X:ℝ)^s < p

theorem bigDivisors_card (h : veryLarge X s) (hn : 0 < n) (hn' : n ≤ 2*X) :
    (bigDivisors X s n).card ≤ 9 := by
  refine factor_degree (f := id) h (fun _ hi => (mem_filter.mp hi).2) ?_
  have hd : (∏ p ∈ bigDivisors X s n, id p) ∣ n :=
    (prod_dvd_prod_of_subset _ n.primeFactors _ (filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd n)
  exact (Nat.le_of_dvd hn hd).trans hn'

theorem card_taken (h : veryLarge X s) (hn : 0 < n) (hn' : n ≤ 2*X) (c : Column) :
    (taken X s c n).card ≤ 9^c.n := by
  have hsub : taken X s c n ⊆ Fintype.piFinset fun _ => bigDivisors X s n := by
    intro t ht
    obtain ⟨ht,hd⟩ := mem_filter.mp ht
    apply Fintype.mem_piFinset.mpr
    intro i
    have hi := pool_values ht i
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨hi.1,(dvd_prod_of_mem _ (mem_univ i)).trans hd,hn.ne'⟩,hi.2.1⟩
  refine (card_le_card hsub).trans ?_
  simpa using Nat.pow_le_pow_left (bigDivisors_card h hn hn') c.n

theorem countScore_bound (cs : List Column) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X : ℕ} {s : ℝ}, veryLarge X s →
      ∀ n, 0 < n → n ≤ 2*X → |countScore X s cs n| ≤ C := by
  induction cs with
  | nil => exact ⟨1,le_rfl,fun _ _ _ _ => by simp [countScore]⟩
  | cons c cs ih =>
    obtain ⟨C,hC,hc⟩ := ih
    refine ⟨|c.price| * (9:ℝ)^c.n + C, by exact le_add_of_nonneg_of_le (by positivity) hC,?_⟩
    intro X s h n hn hn'
    have he : countScore X s (c::cs) n =
        c.price * (taken X s c n).card + countScore X s cs n := by
      simp [countScore]
      ring
    rw [he]
    refine (abs_add_le _ _).trans (add_le_add ?_ (hc h n hn hn'))
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (taken X s c n).card : (0:ℝ) ≤ _)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_taken h hn hn' c) (abs_nonneg _)

end
end AdjacentPair.Ord

end FileOrdMark
