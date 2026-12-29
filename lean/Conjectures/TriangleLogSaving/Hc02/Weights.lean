import Mathlib
import Conjectures.TriangleLogSaving.Hc02.Shared
import Main
import Conjectures.Goldbach.MoebiusShiftedPrimesLargeShift

noncomputable section
open scoped Classical
open Finset Filter TwoSieve
namespace CellMod
-- The analytic estimate uses the GRH character sum of
-- Conjectures.Goldbach.MoebiusShiftedPrimesLargeShift (Apache-2.0).
-- We separate the large divisors before applying summation by parts.
def GoodMu (n : ℕ) (U : ℝ) : Prop :=
  ∀ J : ℕ, 0 < J → J ≤ n^14 → ∀ X : ℕ,
    |∑ v ∈ Icc 1 X, if v.Coprime J then (ArithmeticFunction.moebius v : ℝ) else 0|
      ≤ U^20 * (X : ℝ)^((4:ℝ)/5)

namespace MobTail
open ArithmeticFunction

def tail (n a : ℕ) : ℝ :=
  ∑ d ∈ a.divisors, if n < d^16 then (moebius d : ℝ) else 0

theorem full {a : ℕ} (ha : 1 < a) : ∑ d ∈ a.divisors, (moebius d : ℝ) = 0 := by
  rw [← Int.cast_sum, ← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply_ne ha.ne', Int.cast_zero]

theorem coeff_eq {n a : ℕ} (ha : 1 < a) : coeff n a = tail n a := by
  have h := sum_filter_add_sum_filter_not a.divisors (fun d => d^16 ≤ n)
    (fun d => (moebius d : ℝ))
  rw [full ha, sum_filter (fun d => ¬d^16 ≤ n)] at h
  simp only [not_le] at h
  exact (neg_eq_of_add_eq_zero_right h)

def piece (n u b v : ℕ) : ℝ :=
  if n < (u*v)^16 ∧ v.Coprime b then (moebius v : ℝ) else 0

theorem split_tail {n b x : ℕ} (hb : 0 < b) (hx : 0 < x) :
    tail n (b*x) = ∑ u ∈ b.divisors, (moebius u : ℝ) *
      ∑ v ∈ x.divisors, piece n u b v := by
  let S := (b.divisors ×ˢ x.divisors).filter
    fun z => z.2.Coprime b ∧ Squarefree (z.1*z.2)
  let f := fun z : ℕ × ℕ => (moebius z.1 : ℝ) * piece n z.1 b z.2
  let g := fun d : ℕ => if n < d^16 then (moebius d : ℝ) else 0
  have hp (u v : ℕ) (hu : u ∣ b) (hv : v.Coprime b) :
      Nat.gcd (u*v) b = u := by
    rw [hv.gcd_mul_right_cancel, Nat.gcd_eq_left_iff_dvd.mpr hu]
  symm
  calc
    _ = ∑ z ∈ b.divisors ×ˢ x.divisors, f z := by
      rw [sum_product]
      simp only [f,mul_sum]
    _ = ∑ z ∈ S, f z := by
      symm
      apply sum_filter_of_ne
      rintro ⟨u,v⟩ h hne
      have hu := Nat.dvd_of_mem_divisors (mem_product.mp h).1
      change (moebius u : ℝ) * piece n u b v ≠ 0 at hne
      unfold piece at hne
      split at hne
      next hh =>
        refine ⟨hh.2,moebius_ne_zero_iff_squarefree.mp ?_⟩
        rw [isMultiplicative_moebius.map_mul_of_coprime (hh.2.of_dvd_right hu).symm]
        exact_mod_cast hne
      next => simp at hne
    _ = ∑ d ∈ (b*x).divisors.filter Squarefree, g d := by
      refine sum_bij (fun z _ => z.1*z.2) ?_ ?_ ?_ ?_
      · rintro ⟨u,v⟩ h
        obtain ⟨h₁,_,hs⟩ := mem_filter.mp h
        obtain ⟨hu,hv⟩ := mem_product.mp h₁
        exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
          ⟨Nat.mul_dvd_mul (Nat.dvd_of_mem_divisors hu) (Nat.dvd_of_mem_divisors hv),
            (Nat.mul_pos hb hx).ne'⟩,hs⟩
      · rintro ⟨u,v⟩ hu ⟨i,j⟩ hi e
        obtain ⟨hum,hvc,_⟩ := mem_filter.mp hu
        obtain ⟨him,hjc,_⟩ := mem_filter.mp hi
        have hu' := (mem_product.mp hum).1
        have hi' := (mem_product.mp him).1
        change u*v = i*j at e
        have h₁ := hp u v (Nat.dvd_of_mem_divisors hu') hvc
        rw [e,hp i j (Nat.dvd_of_mem_divisors hi') hjc] at h₁
        subst i
        exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors hu') e)
      · intro d hd
        obtain ⟨hm,hs⟩ := mem_filter.mp hd
        let u := Nat.gcd d b
        let v := d/u
        have hub : u ∣ b := Nat.gcd_dvd_right d b
        have hud : u ∣ d := Nat.gcd_dvd_left d b
        have eu : u*v = d := Nat.mul_div_cancel' hud
        have hc : v.Coprime b := by
          have h₁ : v.Coprime u := (Nat.coprime_of_squarefree_mul
            (show Squarefree (u*v) from eu.symm ▸ hs)).symm
          have h₂ : v.Coprime (b/u) := Nat.coprime_div_gcd_div_gcd
            (Nat.gcd_pos_of_pos_right d hb)
          exact (Nat.mul_div_cancel' hub) ▸ h₁.mul_right h₂
        have hvx := hc.dvd_of_dvd_mul_left ((dvd_mul_left v u).trans
          (show u*v ∣ b*x from eu.symm ▸ Nat.dvd_of_mem_divisors hm))
        refine ⟨(u,v),mem_filter.mpr ⟨mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hub,hb.ne'⟩,
          Nat.mem_divisors.mpr ⟨hvx,hx.ne'⟩⟩,hc,?_⟩,eu⟩
        exact eu.symm ▸ hs
      · rintro ⟨u,v⟩ h
        obtain ⟨hm,hc,_⟩ := mem_filter.mp h
        have hu : u ∣ b := Nat.dvd_of_mem_divisors (mem_product.mp hm).1
        have hv : v.Coprime b := hc
        change (moebius u : ℝ) * piece n u b v = g (u*v)
        unfold piece g
        by_cases e : n < (u*v)^16
        · rw [ite_eq_left ⟨e,hv⟩,ite_eq_left e,isMultiplicative_moebius.map_mul_of_coprime
            (hv.of_dvd_right hu).symm,Int.cast_mul]
        rw [ite_eq_right (fun h => e h.1), ite_eq_right e, mul_zero]
    _ = tail n (b*x) := by
      apply sum_filter_of_ne
      intro d _ hd
      by_contra h
      simp [g,moebius_eq_zero_of_not_squarefree h] at hd

def masked (n b H x : ℕ) : ℝ := if x.Coprime H then tail n (b*x) else 0

def rowSum (n u b H x : ℕ) : ℝ :=
  ∑ v ∈ x.divisors, if x.Coprime H then piece n u b v else 0

theorem mask_split {n b H x : ℕ} (hb : 0 < b) (hx : 0 < x) :
    masked n b H x =
      ∑ u ∈ b.divisors, (moebius u : ℝ) * rowSum n u b H x := by
  by_cases hc : x.Coprime H
  · simp only [masked,rowSum,ite_eq_left hc,split_tail hb hx]
  simp only [masked,rowSum,ite_eq_right hc,sum_const_zero,mul_zero]

theorem row_split (n u b H y : ℕ) :
    ∑ x ∈ Icc 1 y, rowSum n u b H x =
      ∑ w ∈ Icc 1 y, ∑ v ∈ Icc 1 (y/w), if w.Coprime H then piece n u (b*H) v else 0 := by
  unfold rowSum
  rw [sum_sigma',sum_sigma']
  symm
  refine sum_bij (fun z _ => ⟨z.2*z.1,z.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨w,v⟩ h
    obtain ⟨hw,hv⟩ := mem_sigma.mp h
    have hw' : 0 < w := (mem_Icc.mp hw).1
    have hv' : 0 < v := (mem_Icc.mp hv).1
    have hi := (Nat.le_div_iff_mul_le hw').mp (mem_Icc.mp hv).2
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hv' hw',hi⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_right v w,(Nat.mul_pos hv' hw').ne'⟩⟩
  · rintro ⟨w,v⟩ h ⟨a,c⟩ _ he
    have hv : 0 < v := (mem_Icc.mp (mem_sigma.mp h).2).1
    have h₁ : v*w = c*a := congrArg Sigma.fst he
    have h₂ : v = c := congrArg (fun z : Σ _ : ℕ, ℕ => z.2) he
    subst c
    rw [Nat.eq_of_mul_eq_mul_left hv h₁]
  · rintro ⟨x,v⟩ h
    obtain ⟨hx,hv⟩ := mem_sigma.mp h
    have hx' : 0 < x := (mem_Icc.mp hx).1
    have hd : v ∣ x := Nat.dvd_of_mem_divisors hv
    have hv' : 0 < v := Nat.pos_of_mem_divisors hv
    have hw := Nat.div_pos (Nat.le_of_dvd hx' hd) hv'
    have hw' := (Nat.div_le_self x v).trans (mem_Icc.mp hx).2
    refine ⟨⟨x/v,v⟩,mem_sigma.mpr ⟨mem_Icc.mpr ⟨hw,hw'⟩,mem_Icc.mpr ⟨hv',?_⟩⟩,?_⟩
    · exact (Nat.le_div_iff_mul_le hw).mpr
        ((Nat.mul_div_cancel' hd).le.trans (mem_Icc.mp hx).2)
    · exact Sigma.ext (Nat.mul_div_cancel' hd) HEq.rfl
  · rintro ⟨w,v⟩ _
    dsimp only [piece]
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right]
    split_ifs <;> grind

theorem remove_lower (n u J X : ℕ) :
    ∃ T ≤ X, ∑ v ∈ Icc 1 X, piece n u J v =
       (∑ v ∈ Icc 1 X, if v.Coprime J then (moebius v : ℝ) else 0) -
       (∑ v ∈ Icc 1 T, if v.Coprime J then (moebius v : ℝ) else 0) := by
  let S := (Icc 0 X).filter fun v => (u*v)^16 ≤ n
  have hs : S.Nonempty := ⟨0, by simp [S]⟩
  let T := S.max' hs
  have ht : T ∈ S := max'_mem S hs
  have hx := (mem_Icc.mp (mem_filter.mp ht).1).2
  refine ⟨T,hx,?_⟩
  have eq : (Icc 1 X).filter (fun v => n < (u*v)^16) = Icc 1 X \ Icc 1 T := by
    ext v
    rw [mem_filter]
    refine Iff.trans ?_ Finset.mem_sdiff.symm
    refine and_congr_right fun hv => ?_
    have h := mem_Icc.mp hv
    constructor
    · intro h' hv'
      have le := Nat.pow_le_pow_left (Nat.mul_le_mul_left u (mem_Icc.mp hv').2) 16
      exact h'.not_ge (le.trans (mem_filter.mp ht).2)
    · intro h'
      by_contra! he
      exact h' (mem_Icc.mpr ⟨h.1, le_max' S v (mem_filter.mpr
        ⟨mem_Icc.mpr ⟨Nat.zero_le _,h.2⟩, he⟩)⟩)
  rw [← sum_sdiff_eq_sub (Icc_subset_Icc_right hx), ← eq, sum_filter]
  exact sum_congr rfl fun v _ => by unfold piece; split_ifs <;> grind

theorem threshold {U : ℝ} {n b X : ℕ} (h : Size n U) (hb : 0 < b) (hX : n < (b*X)^16) :
    U^1500 ≤ (b:ℝ) * (X:ℝ)^((1:ℝ)/5) := by
  have hu : 0 < U := lt_of_lt_of_le (by norm_num) h.big
  have hr : U^7500 ≤ (b:ℝ)*X := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (n := 16) (by decide)).mp
    rw [← pow_mul,show 7500*16 = 120000 by rfl, ← h.scale]
    exact_mod_cast hX.le
  have hb1 : (1:ℝ) ≤ b := by exact_mod_cast hb
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (n := 5) (by decide)).mp
  rw [← pow_mul, show 1500*5 = 7500 by rfl, mul_pow, ← Real.rpow_mul_natCast (by positivity)]
  norm_num
  exact hr.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hb1 (by decide)) (by positivity))

theorem saving {U : ℝ} {n b X : ℕ} (h : Size n U) (hb : 0 < b) (hX : n < (b*X)^16) :
    2 * (U^20 * (X:ℝ)^((4:ℝ)/5)) ≤ (b:ℝ) / U^1000 * X := by
  have hu : 1 ≤ U := le_trans (by norm_num) h.big
  have hu0 : 0 < U := zero_lt_one.trans_le hu
  have h2 : 2 ≤ U := le_trans (by norm_num) h.big
  have hx : 0 < X := by by_contra! ht; simp [Nat.eq_zero_of_le_zero ht] at hX
  have h₁ : 2 * U^20 * U^1000 ≤ U^1500 := by
    calc
      _ ≤ U * U^20 * U^1000 := by gcongr
      _ = U^1021 := by rw [← pow_succ',← pow_add]
      _ ≤ U^1500 := pow_le_pow_right₀ hu (by decide)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc
    _ = (2 * U^20 * U^1000) * (X:ℝ)^((4:ℝ)/5) := by rw [← mul_assoc, mul_right_comm]
    _ ≤ ((b:ℝ) * (X:ℝ)^((1:ℝ)/5)) * (X:ℝ)^((4:ℝ)/5) :=
      mul_le_mul_of_nonneg_right (h₁.trans (threshold h hb hX)) (by positivity)
    _ = _ := by rw [mul_assoc, ← Real.rpow_add (by positivity)]; norm_num

theorem piece_est {U : ℝ} {n u b J : ℕ} (h : Size n U) (hμ : GoodMu n U)
    (hb : 0 < b) (hu : u ≤ b) (hJ : 0 < J) (hj : J ≤ n^14) (X : ℕ) :
    |∑ v ∈ Icc 1 X, piece n u J v| ≤ (b:ℝ) / U^1000 * X := by
  by_cases he : n < (u*X)^16
  · obtain ⟨T, ht, eq⟩ := remove_lower n u J X
    rw [eq]
    refine (abs_sub _ _).trans ((add_le_add (hμ J hJ hj X) (hμ J hJ hj T)).trans ?_)
    have hw : (T:ℝ)^((4:ℝ)/5) ≤ (X:ℝ)^((4:ℝ)/5) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast ht) (by norm_num)
    refine (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hw (by positivity))).trans ?_
    rw [← two_mul]
    exact saving h hb (he.trans_le (Nat.pow_le_pow_left (Nat.mul_le_mul_right X hu) _))
  rw [sum_eq_zero,abs_zero]
  · positivity
  intro v hv
  have hh := Nat.pow_le_pow_left (Nat.mul_le_mul_left u (mem_Icc.mp hv).2) 16
  exact ite_eq_right (fun ht => he (ht.1.trans_le hh))

theorem harmonic_bound {n y : ℕ} {U : ℝ} (h : Size n U) (hy : y ≤ n) :
    ∑ w ∈ Icc 1 y, (w:ℝ)⁻¹ ≤ U := by
  have hi := harmonic_le_one_add_log n
  rw [harmonic_eq_sum_Icc] at hi
  push_cast at hi
  exact (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hy)
    (fun _ _ _ => by positivity)).trans (hi.trans h.log)

theorem row_est {U : ℝ} {n u b H y : ℕ} (h : Size n U) (hμ : GoodMu n U)
    (hb : 0 < b) (hb' : b ≤ n^2) (hH : 0 < H) (hH' : H ≤ n^12) (hu : u ≤ b)
    (hy : y ≤ n) :
    |∑ x ∈ Icc 1 y, rowSum n u b H x| ≤ ((b:ℝ)/U^1000*y)*U := by
  have hJ : b*H ≤ n^14 := (Nat.mul_le_mul hb' hH').trans_eq (pow_add n 2 12).symm
  rw [row_split]
  calc
    _ ≤ ∑ w ∈ Icc 1 y, ((b:ℝ)/U^1000*y)*(w:ℝ)⁻¹ := by
      refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun w _ => ?_)
      rw [sum_ite_irrel, sum_const_zero]
      by_cases hc : w.Coprime H
      · rw [ite_eq_left hc, mul_assoc]
        exact (piece_est h hμ hb hu (Nat.mul_pos hb hH) hJ (y/w)).trans
          (mul_le_mul_of_nonneg_left (by rw [← div_eq_mul_inv]; exact Nat.cast_div_le)
            (by positivity))
      rw [ite_eq_right hc, abs_zero]
      positivity
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (harmonic_bound h hy) (by positivity)

theorem mask_est {U : ℝ} {n b H : ℕ} (h : Size n U) (hμ : GoodMu n U)
    (hb : 0 < b) (hb' : b ≤ n^2) (hH : 0 < H) (hH' : H ≤ n^12)
    (y : ℕ) (hy : y ≤ n) :
    |∑ x ∈ Icc 1 y, masked n b H x| ≤ ((b:ℝ)/U^1000*U^2)*y := by
  have hu : 0 < U := lt_of_lt_of_le (by norm_num) h.big
  rw [sum_congr rfl (fun x hx => mask_split (n := n) (H := H) hb (mem_Icc.mp hx).1),sum_comm]
  calc
    _ ≤ ∑ _u ∈ b.divisors, ((b:ℝ)/U^1000*y)*U := by
      refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun u hum => ?_)
      rw [← mul_sum,abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans
        (row_est h hμ hb hb' hH hH' (Nat.le_of_dvd hb (Nat.dvd_of_mem_divisors hum)) hy)
      exact_mod_cast (abs_moebius_le_one (n := u))
    _ ≤ U * (((b:ℝ)/U^1000*y)*U) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (h.tau b hb') (by positivity)
    _ = _ := by
      generalize (b:ℝ)/U^1000 = t
      ring

-- Finite summation by parts at the next integer keeps the lower endpoint zero.
theorem harmonic_identity (f : ℕ → ℝ) (y : ℕ) :
    (∑ x ∈ Icc 1 y, f x / (x:ℝ)) =
      (∑ x ∈ Icc 1 y, f x) / ((y:ℝ)+1) +
      ∑ j ∈ Icc 1 y, (∑ x ∈ Icc 1 j, f x) / ((j:ℝ)*((j:ℝ)+1)) := by
  induction y with
  | zero => simp
  | succ y ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ y+1),ih,
      sum_Icc_succ_top (by omega : 1 ≤ y+1) f,
      sum_Icc_succ_top (by omega : 1 ≤ y+1),
      sum_Icc_succ_top (by omega : 1 ≤ y+1) f,Nat.cast_add,Nat.cast_one]
    field_simp
    ring

theorem harmonic_est {n : ℕ} {U Z : ℝ} (h : Size n U) (f : ℕ → ℝ) (hz : 0 ≤ Z)
    (hh : ∀ y : ℕ, y ≤ n → |∑ x ∈ Icc 1 y, f x| ≤ Z*y) (y : ℕ) (hy : y ≤ n) :
    |∑ x ∈ Icc 1 y, f x / (x:ℝ)| ≤ Z+Z*U := by
  rw [harmonic_identity]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [abs_div,abs_of_pos (by positivity : 0 < (y:ℝ)+1),div_le_iff₀ (by positivity)]
    exact (hh y hy).trans (mul_le_mul_of_nonneg_left (by linarith) hz)
  · refine (abs_sum_le_sum_abs ..).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (harmonic_bound h hy) hz)
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    have hj0 : 0 < j := (mem_Icc.mp hj).1
    rw [abs_div, abs_of_pos (by positivity : 0 < (j:ℝ)*((j:ℝ)+1)),
      ← div_eq_mul_inv]
    calc
      _ ≤ (Z*j) / ((j:ℝ)*(j+1)) := div_le_div_of_nonneg_right
        (hh j ((mem_Icc.mp hj).2.trans hy)) (by positivity)
      _ = Z / (j+1) := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left hz (by positivity) (by linarith)

theorem envelope {n : ℕ} {U : ℝ} (h : Size n U) (b : ℕ) :
    let Z := (b:ℝ)/U^1000*U^2
    (Z+Z*U) + (Z+Z*U) ≤ b/U^600 := by
  have hu : 1 ≤ U := le_trans (by norm_num) h.big
  have hu0 : 0 < U := zero_lt_one.trans_le hu
  intro Z
  have hz : 0 ≤ Z := by unfold Z; positivity
  have hz' := le_mul_of_one_le_right hz hu
  calc
    _ ≤ 4*(Z*U) := by linarith
    _ ≤ U*(Z*U) :=
      mul_le_mul_of_nonneg_right (le_trans (by norm_num) h.big) (by positivity)
    _ = (b:ℝ)/U^1000*U^4 := by
      change U*((b/U^1000*U^2)*U) = _
      generalize (b:ℝ)/U^1000 = t
      ring
    _ ≤ _ := by
      rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity),
        mul_assoc, ← pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu (by decide)) (by positivity)
end MobTail

theorem cancel {n b H : ℕ} {U : ℝ} (h : Size n U) (hμ : GoodMu n U)
    (hb : 0 < b) (hb' : b ≤ n^2) (hH : 0 < H) (hH' : H ≤ n^12)
    (lo hi : ℕ) (hhi : hi ≤ n) (hl : ∀ x ∈ Icc lo hi, 1 < b*x) :
    |∑ x ∈ (Icc lo hi).filter (fun x => x.Coprime H), coeff n (b*x) / (x:ℝ)|
      ≤ (b:ℝ) / U^600 := by
  by_cases hle : lo ≤ hi
  case neg =>
    rw [Icc_eq_empty_of_lt (lt_of_not_ge hle),filter_empty,sum_empty,abs_zero]
    positivity
  have hlo : 0 < lo := by
    have hw := hl lo (mem_Icc.mpr ⟨le_rfl,hle⟩)
    by_contra! h0
    simp [Nat.eq_zero_of_le_zero h0] at hw
  have eq : Icc lo hi = Icc 1 hi \ Icc 1 (lo-1) := by
    ext x
    refine Iff.trans ?_ Finset.mem_sdiff.symm
    simp only [mem_Icc]
    omega
  let f := MobTail.masked n b H
  have hsum : (∑ x ∈ (Icc lo hi).filter (fun x => x.Coprime H), coeff n (b*x)/(x:ℝ)) =
      ∑ x ∈ Icc lo hi, f x/(x:ℝ) := by
    rw [sum_filter]
    refine sum_congr rfl fun x hx => ?_
    simp only [f,MobTail.masked,MobTail.coeff_eq (hl x hx),ite_div,zero_div]
  have hu : lo-1 ≤ hi := by omega
  rw [hsum,eq,sum_sdiff_eq_sub (Icc_subset_Icc_right hu)]
  have hh := MobTail.harmonic_est h f (by positivity : 0 ≤ (b:ℝ)/U^1000*U^2)
    (MobTail.mask_est h hμ hb hb' hH hH')
  exact (abs_sub _ _).trans ((add_le_add (hh hi hhi) (hh (lo-1) (hu.trans hhi))).trans
    (MobTail.envelope h b))

theorem mu_ready : ∀ᶠ U : ℝ in atTop, ∀ n : ℕ, Size n U → GoodMu n U := by
  have hgrh : GoldbachQuasiRh.q7f (1/2:ℝ) := by
    intro Q _ χ z hp hz₀ hz₁ hz
    exact (LFunction_eq_zero_re_of_isPrimitive Q χ hp z hz₀ hz₁ hz).le
  obtain ⟨C,hC,hq⟩ := GoldbachQuasiRh.q9r (eps := 1/120000)
    (by norm_num) (by norm_num) hgrh (by norm_num)
  filter_upwards [eventually_ge_atTop C] with U hU
  intro n h J hJ hj X
  have h₁ := hC.trans hU
  have hu : 0 < U := zero_lt_one.trans_le h₁
  rcases Nat.eq_zero_or_pos X with rfl | hX
  · rw [Icc_eq_empty_of_lt (by decide : (0:ℕ) < 1),sum_empty,abs_zero]
    positivity
  have : NeZero J := ⟨hJ.ne'⟩
  let χ : DirichletCharacter ℂ 1 := 1
  have hq' := hq 1 J X hX χ 0
  have hχ (v : ℕ) : χ (v:ZMod 1) = 1 := by
    rw [Subsingleton.elim (v:ZMod 1) 1,map_one]
  have e (v : ℕ) :
      χ (v : ZMod 1) * (if v.Coprime J then (1:ℂ) else 0) *
        (ArithmeticFunction.moebius v : ℂ) * (v:ℂ)^(((0:ℝ):ℂ)*Complex.I) =
      ((if v.Coprime J then (ArithmeticFunction.moebius v : ℝ) else 0 : ℝ) : ℂ) := by
    rw [hχ]
    split <;> simp
  simp only [e,← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,Nat.cast_one,one_mul,
    abs_zero,add_zero] at hq'
  have hJ' : (J:ℝ) * 2 ≤ (n:ℝ)^15 := by
    have he : J * 2 ≤ n^15 := by
      rw [show n^15 = n^14*n by rw [← pow_succ]]
      exact Nat.mul_le_mul hj ((show 2 ≤ 4 by decide).trans h.hn)
    exact_mod_cast he
  have hpow : ((J:ℝ)*2)^((1:ℝ)/120000) ≤ U^15 := by
    refine (Real.rpow_le_rpow (by positivity) hJ' (by norm_num : (0:ℝ) ≤ 1/120000)).trans_eq ?_
    rw [h.scale,← pow_mul,← Real.rpow_natCast_mul hu.le]
    norm_num
  refine hq'.trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
  · refine (mul_le_mul hU hpow (by positivity) hu.le).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ h₁ (by decide)
  · exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX)
      (by norm_num [GoldbachQuasiRh.q0a])

theorem canEventually : ∀ᶠ U : ℝ in atTop, ∀ n : ℕ, Size n U → Cancels n U := by
  filter_upwards [mu_ready] with U hμ
  intro n h b H
  exact cancel h (hμ n h)

end CellMod
end
