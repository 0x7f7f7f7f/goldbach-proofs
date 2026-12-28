import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrbitRow

section FileOrbitExponents

/-! Exponent comparisons for the final stage of the long-column estimate. -/
namespace AdjacentPair.Projective.Stage
open Finset Filter
open scoped Classical Topology
noncomputable section

open Long

/-- The powers needed after taking out the factor P V²/e. -/
structure BudgetData (t : Stage) (A S R ρ : ℝ) : Prop where
  P : 0 < t.P
  V : 1 ≤ t.V
  J : 1 ≤ t.J
  M : 0 < t.M
  d : 1 ≤ (t.d:ℝ)
  e : 1 ≤ (t.e:ℝ)
  E : 1 ≤ (t.E:ℝ)
  A1 : 1 ≤ A
  JV : t.J ≤ t.V
  MV : t.M ≤ A*t.V
  EV : (t.E:ℝ) ≤ 2*A*t.V
  Spos : 0 < S
  S1 : S ≤ 1
  Rpos : 0 < R
  ρpos : 0 < ρ
  inv : 1 / (t.P*t.V) ≤ S
  edge : t.J/t.P ≤ A*S
  diagonal : t.M*t.J^2/t.P^2 * R ≤ A^3*S^2
  coarse : t.M*t.J^2/t.P^2 / ρ^2 ≤ A^3*S^4
  lower : t.V*t.J/t.P^2 ≤ A*S^4
  energy : R ≤ S^2

variable {t : Stage} {X u v δ κ₀ κ A ρ Z : ℝ} {k : ℕ}

def edgeExponent (u v : ℝ) := 2*(u+v)-1

theorem common_exponent (h : t.Valid X A ρ Z k) (hX : 0 < X) (hA : 1 ≤ A)
    (hp : t.P = X^u) (hv : t.V = X^v) (hj : t.J ≤ A*X^edgeExponent u v) :
    t.M*t.J^2/t.P^2 ≤ A^3 * X^(edgeExponent u v + 3*v - 1) := by
  have hP : 0 < t.P := zero_lt_one.trans_le h.P.1
  have hV : 0 < t.V := zero_lt_one.trans_le h.V.1
  have hJ : 0 < t.J := zero_lt_one.trans_le h.J.1
  have hA' : 0 < A := zero_lt_one.trans_le hA
  rw [div_le_iff₀ (by positivity)]
  refine (mul_le_mul h.M.2.2 (pow_le_pow_left₀ hJ.le hj 2) (sq_nonneg _)
    (mul_nonneg hA'.le hV.le)).trans_eq ?_
  rw [hp,hv]
  calc
    _ = A^3 * (X^v * (X^edgeExponent u v * X^edgeExponent u v)) := by ring
    _ = A^3 * (X^(edgeExponent u v + 3*v - 1) * (X^u * X^u)) := by
      rw [← Real.rpow_add hX,← Real.rpow_add hX,← Real.rpow_add hX,← Real.rpow_add hX]
      rw [show v+(edgeExponent u v+edgeExponent u v) =
        edgeExponent u v+3*v-1+(u+u) by unfold edgeExponent;ring]
    _ = _ := by ring

theorem small_exponent (h : t.Valid X A ρ Z k) (hX : 0 < X)
    (hp : t.P = X^u) (hv : t.V = X^v) (hj : t.J ≤ A*X^edgeExponent u v) :
    t.V*t.J/t.P^2 ≤ A * X^(3*v-1) := by
  have hP : 0 < t.P := zero_lt_one.trans_le h.P.1
  have hV : 0 < t.V := zero_lt_one.trans_le h.V.1
  rw [div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left hj hV.le).trans_eq ?_
  rw [hp,hv]
  calc
    _ = A * (X^v * X^edgeExponent u v) := by ring
    _ = A * (X^(3*v-1) * (X^u * X^u)) := by
      rw [← Real.rpow_add hX,← Real.rpow_add hX,← Real.rpow_add hX]
      rw [show v+edgeExponent u v = 3*v-1+(u+u) by unfold edgeExponent;ring]
    _ = _ := by ring

theorem budget_data (h : t.Valid X A ρ Z k) (hX : 1000 ≤ X) (hA : 1 ≤ A)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/9) (hd : Long.domain δ u v)
    (hk : κ₀ = 1/9-δ/10) (hk' : κ₀ ≤ κ) (hr : ρ = X^κ₀)
    (hp : t.P = X^u) (hv : t.V = X^v) (hj : t.J ≤ A*X^(2*(u+v)-1)) :
    t.BudgetData A (X^(-δ/10)) (X^(-κ)) ρ := by
  have hX' : 1 ≤ X := by linarith
  have hx : 0 < X := by linarith
  have hA' : 0 < A := zero_lt_one.trans_le hA
  have hP : 0 < t.P := zero_lt_one.trans_le h.P.1
  have hE : 1 ≤ (t.E:ℝ) := by
    exact_mod_cast (show 1 ≤ t.E from Nat.pos_of_dvd_of_pos h.E h.e.1)
  have he : (t.E:ℝ) ≤ 2*A*t.V := by
    have hle : (t.E:ℝ) ≤ t.e := Nat.cast_le.mpr (Nat.le_of_dvd h.e.1 h.E)
    linarith [h.e.2,h.M.2.2]
  have hcore := common_exponent h hx hA hp hv hj
  have hlower := small_exponent h hx hp hv hj
  obtain ⟨hw,hw',hv',_,_,hjv⟩ := hd
  refine ⟨hP,h.V.1,h.J.1,zero_lt_one.trans_le h.M.1,
    by exact_mod_cast (show 1 ≤ t.d from h.d.1),by exact_mod_cast (show 1 ≤ t.e from h.e.1),hE,hA,
    by linarith [h.J.1,h.J.2],h.M.2.2,he,by positivity,?_,by positivity,
    by rw [hr];positivity,?_,?_,?_,?_,?_,?_⟩
  · exact (Real.rpow_le_rpow_of_exponent_le hX' (show -δ/10 ≤ 0 by linarith)).trans_eq
      (Real.rpow_zero X)
  · rw [hp,hv,one_div,← Real.rpow_add hx,← Real.rpow_neg hx.le]
    exact Real.rpow_le_rpow_of_exponent_le hX' (by linarith)
  · rw [div_le_iff₀ hP,hp,mul_assoc,← Real.rpow_add hx]
    exact hj.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hX' (by linarith)) hA'.le)
  · refine (mul_le_mul_of_nonneg_right hcore (by positivity : 0 ≤ X^(-κ))).trans ?_
    rw [mul_assoc,← Real.rpow_add hx,← Real.rpow_mul_natCast hx.le]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le hX'
      (by unfold edgeExponent;push_cast;linarith)
  · refine (div_le_div_of_nonneg_right hcore (sq_nonneg ρ)).trans ?_
    rw [hr,mul_div_assoc,← Real.rpow_mul_natCast hx.le,← Real.rpow_sub hx]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← Real.rpow_mul_natCast hx.le]
    exact Real.rpow_le_rpow_of_exponent_le hX'
      (by unfold edgeExponent;push_cast;linarith)
  · refine hlower.trans (mul_le_mul_of_nonneg_left ?_ hA'.le)
    rw [← Real.rpow_mul_natCast hx.le]
    exact Real.rpow_le_rpow_of_exponent_le hX' (by push_cast;linarith)
  · rw [← Real.rpow_mul_natCast hx.le]
    exact Real.rpow_le_rpow_of_exponent_le hX' (by push_cast;linarith)

end
end AdjacentPair.Projective.Stage

end FileOrbitExponents

section FileOrbitFactors

/-! Rational identities isolating each contribution to the long-column budget. -/
namespace AdjacentPair.Projective.Stage
open Finset Filter
open scoped Classical Topology
noncomputable section

variable {t : Stage} {A S R ρ : ℝ}

def benchmark (t : Stage) := t.P*t.V^2/t.e

def coreFactor (t : Stage) := t.M*t.J^2/t.P^2

def stageScale (t : Stage) := t.coreFactor/((t.d:ℝ)*(t.E:ℝ)^2)

def crossScale (t : Stage) := t.stageScale * Real.sqrt t.Y / t.Q

def directFactor (t : Stage) :=
  t.M/t.V * (1/(t.P*t.V)) + (t.M/t.V * (t.J/t.P))/((t.d:ℝ)*t.e)

def smallerFactor (t : Stage) := t.V*t.J/t.P^2

theorem BudgetData.vpos (h : t.BudgetData A S R ρ) : 0 < t.V := zero_lt_one.trans_le h.V
theorem BudgetData.jpos (h : t.BudgetData A S R ρ) : 0 < t.J := zero_lt_one.trans_le h.J
theorem BudgetData.dpos (h : t.BudgetData A S R ρ) : 0 < (t.d:ℝ) :=
  zero_lt_one.trans_le h.d
theorem BudgetData.epos (h : t.BudgetData A S R ρ) : 0 < (t.e:ℝ) :=
  zero_lt_one.trans_le h.e
theorem BudgetData.bigE (h : t.BudgetData A S R ρ) : 0 < (t.E:ℝ) :=
  zero_lt_one.trans_le h.E
theorem BudgetData.apos (h : t.BudgetData A S R ρ) : 0 < A := zero_lt_one.trans_le h.A1

theorem BudgetData.positive (h : t.BudgetData A S R ρ) :
    0 < t.benchmark ∧ 0 < t.coreFactor ∧ 0 < t.stageScale ∧
    0 < t.Q ∧ 0 < t.N ∧ 0 < t.smallerFactor := by
  have hp := h.P
  have hv := h.vpos
  have hj := h.jpos
  have hm := h.M
  have hd := h.dpos
  have he := h.epos
  have hE := h.bigE
  unfold benchmark stageScale coreFactor smallerFactor Q N U B H
  constructor
  · positivity
  exact ⟨by positivity,by positivity,by positivity,by positivity,by positivity⟩

theorem BudgetData.scale_pos (h : t.BudgetData A S R ρ) : 0 < t.stageScale :=
  h.positive.2.2.1
theorem BudgetData.goal_pos (h : t.BudgetData A S R ρ) : 0 < t.benchmark :=
  h.positive.1

theorem y_identity (h : t.BudgetData A S R ρ) :
    t.Y = t.P^2 * t.V^3 / ((t.d:ℝ)*t.M*t.J) := by
  have hp := h.P
  have hv := h.vpos
  have hj := h.jpos
  have hm := h.M
  have hd := h.dpos
  have he := h.epos
  have hub : 0 ≤ t.U*t.B := by unfold U B;positivity
  rw [Y,r,div_pow,s,Real.sq_sqrt hub,C,U,B]
  field_simp <;> ring

theorem scale_identity (h : t.BudgetData A S R ρ) :
    t.Q * Real.sqrt t.N = t.benchmark * Real.sqrt t.stageScale := by
  have hp := h.P
  have hv := h.vpos
  have hj := h.jpos
  have hm := h.M
  have hd := h.dpos
  have he := h.epos
  have hE := h.bigE
  have hq := h.positive.2.2.2.1
  have hn := h.positive.2.2.2.2.1
  have hb := h.goal_pos
  have ht := h.scale_pos
  have hs : (t.Q * Real.sqrt t.N)^2 = (t.benchmark * Real.sqrt t.stageScale)^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt hn.le,Real.sq_sqrt ht.le]
    unfold benchmark stageScale coreFactor Q N U B H
    field_simp <;> ring
  have hp₁ : 0 ≤ t.Q * Real.sqrt t.N := by positivity
  have hp₂ : 0 ≤ t.benchmark * Real.sqrt t.stageScale := by positivity
  exact (Real.sqrt_sq hp₁).symm.trans ((congrArg Real.sqrt hs).trans (Real.sqrt_sq hp₂))

theorem direct_identity (h : t.BudgetData A S R ρ) :
    t.U + t.U*t.B = t.benchmark*t.directFactor := by
  have hp := h.P
  have hv := h.vpos
  have hd := h.dpos
  have he := h.epos
  unfold U B benchmark directFactor
  field_simp <;> ring

theorem main_identity (h : t.BudgetData A S R ρ) :
    t.stageScale * t.mainWeight =
    t.coreFactor / ((t.d:ℝ)*(t.E:ℝ)^2) +
    t.coreFactor / ((t.d:ℝ)*t.E*t.J) +
    (t.M/t.V)^2 * t.smallerFactor / t.E +
    (t.J/t.V)/(t.d:ℝ)^2 +
    ((t.E:ℝ)/t.V)/(t.d:ℝ)^2 +
    (t.M/t.V)*((t.E:ℝ)/t.V)/t.d := by
  have hp := h.P
  have hv := h.vpos
  have hj := h.jpos
  have hm := h.M
  have hd := h.dpos
  have hE := h.bigE
  have hy : t.stageScale * (t.Y/t.Q^2) = (t.J/t.V)/(t.d:ℝ)^2 := by
    rw [y_identity h]
    unfold stageScale coreFactor Q
    field_simp <;> ring
  rw [mainWeight,← mul_assoc,mul_add t.stageScale 1,mul_one,hy]
  unfold stageScale coreFactor smallerFactor overhang
  field_simp <;> ring

theorem cross_identity (t : Stage) (ρ : ℝ) :
    t.stageScale * t.crossWeight ρ = t.crossScale / ρ +
      t.crossScale * t.E/t.J + t.crossScale*t.overhang * Real.sqrt t.V := by
  unfold crossWeight crossScale
  ring

theorem cross_square (h : t.BudgetData A S R ρ) :
    t.crossScale^2 =
    t.coreFactor * (t.J/t.V) / ((t.d:ℝ)^3*(t.E:ℝ)^2) := by
  have hp := h.P
  have hv := h.vpos
  have hj := h.jpos
  have hm := h.M
  have hd := h.dpos
  have hE := h.bigE
  have hy : 0 ≤ t.Y := sq_nonneg _
  rw [crossScale,div_pow,mul_pow,Real.sq_sqrt hy,y_identity h]
  unfold stageScale coreFactor Q
  field_simp <;> ring

theorem cross_squares (h : t.BudgetData A S R ρ) :
    (t.crossScale/ρ)^2 = (t.coreFactor/ρ^2) * (t.J/t.V) / ((t.d:ℝ)^3*(t.E:ℝ)^2) ∧
    (t.crossScale*t.E/t.J)^2 = (t.M/t.V) * t.smallerFactor / (t.V*(t.d:ℝ)^3) ∧
    (t.crossScale*t.overhang * Real.sqrt t.V)^2 =
      (t.M/t.V)^3 * t.smallerFactor / t.d := by
  have hp := h.P
  have hv := h.vpos
  have hj := h.jpos
  have hm := h.M
  have hd := h.dpos
  have hE := h.bigE
  have hr := h.ρpos
  refine ⟨?_,?_,?_⟩
  · rw [div_pow,cross_square h]
    field_simp <;> ring
  · rw [div_pow,mul_pow,cross_square h]
    unfold coreFactor smallerFactor
    field_simp <;> ring
  · rw [mul_pow,mul_pow,Real.sq_sqrt hv.le,cross_square h]
    unfold coreFactor smallerFactor overhang
    field_simp <;> ring

theorem budget_identity (h : t.BudgetData A S R ρ) :
    t.budget ρ = t.benchmark *
      (t.mass*t.directFactor + (Real.sqrt (t.stageScale*t.mainWeight*t.energy) +
        t.mass * Real.sqrt (t.stageScale*t.crossWeight ρ))) := by
  rw [budget,direct_identity h,scale_identity h,
    mul_assoc t.stageScale t.mainWeight t.energy,mul_comm t.mainWeight t.energy,
    Real.sqrt_mul h.scale_pos.le,Real.sqrt_mul h.scale_pos.le]
  ring

end
end AdjacentPair.Projective.Stage

end FileOrbitFactors

section FileOrbitBudget

/-! Uniform saving before summation over the common divisors d and e. -/
namespace AdjacentPair.Projective.Stage
open Finset Filter
open scoped Classical Topology
noncomputable section

variable {t : Stage} {A S R ρ m : ℝ}

theorem budget_sq {x y : ℝ} (h : x^2 ≤ y^2) (hy : 0 ≤ y) : x ≤ y := by
  by_contra! he
  have hp := mul_pos (sub_pos.mpr he) (show 0 < x+y by linarith)
  nlinarith

theorem budget_div {x y : ℝ} (hx : 0 ≤ x) (hy : 1 ≤ y) : x/y ≤ x := by
  rw [div_le_iff₀ (zero_lt_one.trans_le hy)]
  exact le_mul_of_one_le_right hx hy

theorem budget_mass_nonneg (t : Stage) : 0 ≤ t.mass := sum_nonneg fun _ _ => norm_nonneg _
theorem budget_energy_nonneg (t : Stage) : 0 ≤ t.energy := sum_nonneg fun _ _ => sq_nonneg _

theorem budget_direct (h : t.BudgetData A S R ρ) :
    t.directFactor ≤ 2*A^2*S := by
  have hv := h.vpos
  have ha := h.apos
  have hs := h.Spos
  have hp := h.P
  have hm := h.M
  have hj := h.jpos
  have hl := (div_le_iff₀ hv).mpr h.MV
  have hden : 1 ≤ (t.d:ℝ)*t.e := one_le_mul_of_one_le_of_one_le h.d h.e
  have h1 := mul_le_mul hl h.inv (by positivity) ha.le
  have h2 := (budget_div (show 0 ≤ t.M/t.V*(t.J/t.P) by positivity) hden).trans
    (mul_le_mul hl h.edge (by positivity) ha.le)
  unfold directFactor
  have h3 := mul_le_mul_of_nonneg_right (show A ≤ A^2 by
    simpa using pow_le_pow_right₀ h.A1 (show 1 ≤ 2 by decide)) hs.le
  linarith only [h1,h2,h3]

theorem budget_cross (h : t.BudgetData A S R ρ) :
    t.stageScale * t.crossWeight ρ ≤ 3*A^2*S^2 := by
  have hv := h.vpos
  have ha := h.apos
  have hs := h.Spos
  have hp := h.P
  have hm := h.M
  have hj := h.jpos
  have hd := h.dpos
  have he := h.bigE
  have hr := h.ρpos
  have hl := (div_le_iff₀ hv).mpr h.MV
  have hc : t.J/t.V ≤ 1 := (div_le_iff₀ hv).mpr (by simpa using h.JV)
  have hsm := h.positive.2.2.2.2.2
  have hcore := h.positive.2.1
  have h3 : 1 ≤ (t.d:ℝ)^3 := one_le_pow₀ h.d
  have hA3 : A^3 ≤ A^4 := pow_le_pow_right₀ h.A1 (by decide : 3 ≤ 4)
  have hA2 : A^2 ≤ A^4 := pow_le_pow_right₀ h.A1 (by decide : 2 ≤ 4)
  obtain ⟨ha₁,ha₂,ha₃⟩ := cross_squares h
  have h1 : t.crossScale/ρ ≤ A^2*S^2 := by
    apply budget_sq _ (by positivity)
    rw [ha₁]
    refine (budget_div (by positivity)
      (one_le_mul_of_one_le_of_one_le h3 (one_le_pow₀ h.E))).trans ?_
    refine (mul_le_of_le_one_right (by positivity) hc).trans ?_
    exact h.coarse.trans ((mul_le_mul_of_nonneg_right hA3 (by positivity :
      0 ≤ S^4)).trans_eq (by ring))
  have h2 : t.crossScale*t.E/t.J ≤ A^2*S^2 := by
    apply budget_sq _ (by positivity)
    rw [ha₂]
    refine (budget_div (by positivity) (one_le_mul_of_one_le_of_one_le h.V h3)).trans ?_
    refine (mul_le_mul hl h.lower hsm.le ha.le).trans ?_
    exact (by ring : A*(A*S^4) = A^2*S^4).trans_le
      ((mul_le_mul_of_nonneg_right hA2 (by positivity : 0 ≤ S^4)).trans_eq (by ring))
  have h4 : t.crossScale*t.overhang * Real.sqrt t.V ≤ A^2*S^2 := by
    apply budget_sq _ (by positivity)
    rw [ha₃]
    refine (budget_div (by positivity) h.d).trans ?_
    exact (mul_le_mul (pow_le_pow_left₀ (by positivity) hl 3) h.lower hsm.le
      (by positivity)).trans_eq (by ring)
  rw [cross_identity]
  linarith only [h1,h2,h4]

def massAllowance (m : ℝ) (d : ℕ) := m + Real.sqrt (m/d)

theorem allowance_bounds (hm : 0 ≤ m) (d : ℕ) :
    m ≤ massAllowance m d ∧ m/d ≤ (massAllowance m d)^2 := by
  have hs : 0 ≤ m/(d:ℝ) := by positivity
  unfold massAllowance
  refine ⟨le_add_of_nonneg_right (Real.sqrt_nonneg _),?_⟩
  exact (Real.sq_sqrt hs).symm.trans_le
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_left hm) _)

theorem budget_main (h : t.BudgetData A S R ρ) (hm : 0 ≤ m)
    (he₁ : t.energy ≤ R*m) (he₂ : t.energy ≤ m^2) :
    t.stageScale * t.mainWeight * t.energy ≤ 8*A^4*S^2*(massAllowance m t.d)^2 := by
  let Z := massAllowance m t.d
  let cap := A^4*S^2*Z^2
  have hv := h.vpos
  have ha := h.apos
  have hs := h.Spos
  have hp := h.P
  have hj := h.jpos
  have hM := h.M
  have hd := h.dpos
  have he := h.bigE
  have hr := h.Rpos
  have hsm := h.positive.2.2.2.2.2
  have hcore := h.positive.2.1
  have hmv := (div_le_iff₀ hv).mpr h.MV
  have hev := (div_le_iff₀ hv).mpr h.EV
  have hA3 : A^3 ≤ A^4 := pow_le_pow_right₀ h.A1 (by decide : 3 ≤ 4)
  have hA2 : A^2 ≤ A^4 := pow_le_pow_right₀ h.A1 (by decide : 2 ≤ 4)
  have hA4 : A ≤ A^4 := by simpa using pow_le_pow_right₀ h.A1 (show 1 ≤ 4 by decide)
  obtain ⟨hmz,hmd⟩ := allowance_bounds hm t.d
  have hz : 0 ≤ Z := hm.trans hmz
  have henergy := budget_energy_nonneg t
  have aux (y : ℝ) (hy : (t.d:ℝ) ≤ y) :
      t.coreFactor/y * t.energy ≤ cap := by
    have h₀ := div_le_div_of_nonneg_left hcore.le hd hy
    refine (mul_le_mul h₀ he₁ henergy (by positivity)).trans ?_
    calc
      _ = t.coreFactor * R * (m/t.d) := by ring
      _ ≤ A^4*S^2*Z^2 := mul_le_mul
        (h.diagonal.trans (mul_le_mul_of_nonneg_right hA3 (sq_nonneg _))) hmd
        (by positivity) (by positivity)
  have h1 := aux ((t.d:ℝ)*(t.E:ℝ)^2) (le_mul_of_one_le_right hd.le (one_le_pow₀ h.E))
  have h2 := aux ((t.d:ℝ)*t.E*t.J)
    ((le_mul_of_one_le_right hd.le h.E).trans (le_mul_of_one_le_right (by positivity) h.J))
  have h3 : ((t.M/t.V)^2 * t.smallerFactor / t.E) * t.energy ≤ cap := by
    have hS : S^4 ≤ S^2 := by
      rw [show S^4 = S^2*S^2 by ring]
      exact mul_le_of_le_one_right (sq_nonneg S) (pow_le_one₀ hs.le h.S1)
    have hc : (t.M/t.V)^2 * t.smallerFactor / t.E ≤ A^4*S^2 := by
      refine (budget_div (by positivity) h.E).trans ?_
      refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hmv 2)
        h.lower hsm.le (sq_nonneg _)).trans ?_
      exact (by ring : A^2*(A*S^4) = A^3*S^4).trans_le
        (mul_le_mul hA3 hS (by positivity) (by positivity))
    exact mul_le_mul hc (he₂.trans (pow_le_pow_left₀ hm hmz 2)) henergy (by positivity)
  have tail (a y k : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ k*A^4)
      (hy : (t.d:ℝ) ≤ y) (hk : 0 ≤ k) :
      a/y * t.energy ≤ k*cap := by
    have h₀ := div_le_div_of_nonneg_left ha₀ hd hy
    refine (mul_le_mul h₀ he₁ henergy (by positivity)).trans ?_
    calc
      _ = a * R * (m/t.d) := by ring
      _ ≤ k*A^4*S^2*Z^2 := mul_le_mul
        (mul_le_mul ha₁ h.energy hr.le (by positivity)) hmd (by positivity) (by positivity)
      _ = k*cap := by unfold cap;ring
  have hd' : (t.d:ℝ) ≤ (t.d:ℝ)^2 := by
    simpa using pow_le_pow_right₀ h.d (show 1 ≤ 2 by decide)
  have hjv : t.J/t.V ≤ 1 := (div_le_iff₀ hv).mpr (by simpa using h.JV)
  have h4 := tail (t.J/t.V) _ 1 (by positivity)
    (hjv.trans (by rw [one_mul];exact one_le_pow₀ h.A1))
    hd' zero_le_one
  have h5 := tail ((t.E:ℝ)/t.V) _ 2 (by positivity)
    (hev.trans (mul_le_mul_of_nonneg_left hA4 zero_le_two)) hd' zero_le_two
  have h6 := tail (t.M/t.V*((t.E:ℝ)/t.V)) _ 2 (by positivity)
    ((mul_le_mul hmv hev (by positivity) ha.le).trans
      (by linarith only [hA2])) le_rfl zero_le_two
  rw [main_identity h]
  change _ ≤ 8*A^4*S^2*Z^2
  have heq : 8*A^4*S^2*Z^2 = 8*cap := by unfold cap;ring
  rw [heq]
  linarith only [h1,h2,h3,h4,h5,h6]

theorem budget_data_le (h : t.BudgetData A S R ρ) (h₁ : t.energy ≤ R*m)
    (h₂ : t.energy ≤ m^2) (hm : t.mass ≤ m) :
    t.budget ρ ≤ 100*A^4 * t.benchmark * S * massAllowance m t.d := by
  let L := massAllowance m t.d
  have hm₀ := budget_mass_nonneg t
  have hm' := hm₀.trans hm
  have hmL : t.mass ≤ L := hm.trans (allowance_bounds hm' t.d).1
  have hL : 0 ≤ L := hm₀.trans hmL
  have ha := h.apos
  have hs := h.Spos
  have hmain : Real.sqrt (t.stageScale*t.mainWeight*t.energy) ≤ 3*A^2*S*L := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,(budget_main h hm' h₁ h₂).trans ?_⟩
    change 8*A^4*S^2*L^2 ≤ _
    linarith only [show 0 ≤ A^4*S^2*L^2 by positivity]
  have hcross : Real.sqrt (t.stageScale*t.crossWeight ρ) ≤ 2*A*S := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,(budget_cross h).trans ?_⟩
    linarith only [show 0 ≤ A^2*S^2 by positivity]
  have hdir := (mul_le_mul_of_nonneg_left (budget_direct h) hm₀).trans
    (mul_le_mul_of_nonneg_right hmL (by positivity))
  have hc := (mul_le_mul_of_nonneg_left hcross hm₀).trans
    (mul_le_mul_of_nonneg_right hmL (by positivity))
  have hA₂ : A^2 ≤ A^4 := pow_le_pow_right₀ h.A1 (by decide : 2 ≤ 4)
  have hA₁ : A ≤ A^4 := by simpa using pow_le_pow_right₀ h.A1 (show 1 ≤ 4 by decide)
  rw [budget_identity h]
  have hu : t.mass*t.directFactor + (Real.sqrt (t.stageScale*t.mainWeight*t.energy) +
      t.mass * Real.sqrt (t.stageScale*t.crossWeight ρ)) ≤ 100*A^4*S*L := by
    linarith only [hdir,hmain,hc,
      mul_le_mul_of_nonneg_right hA₂ (show 0 ≤ S*L by positivity),
      mul_le_mul_of_nonneg_right hA₁ (show 0 ≤ S*L by positivity),
      show 0 ≤ A^4*S*L by positivity]
  exact (mul_le_mul_of_nonneg_left hu h.goal_pos.le).trans_eq (by unfold L;ring)

theorem budget_le {X u v δ κ₀ κ Z : ℝ} {k : ℕ}
    (h : t.Valid X A ρ Z k) (hX : 1000 ≤ X) (hA : 1 ≤ A)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/9) (hd : Long.domain δ u v)
    (hk : κ₀ = 1/9-δ/10) (hk' : κ₀ ≤ κ) (hr : ρ = X^κ₀)
    (hp : t.P = X^u) (hv : t.V = X^v) (hj : t.J ≤ A*X^(2*(u+v)-1))
    (h₁ : t.energy ≤ X^(-κ)*m) (h₂ : t.energy ≤ m^2) (hm : t.mass ≤ m) :
    t.budget ρ ≤ 100*A^4 * (t.P*t.V^2/t.e) * X^(-δ/10) *
      (m + Real.sqrt (m / t.d)) :=
  budget_data_le (budget_data h hX hA hδ hδ' hd hk hk' hr hp hv hj) h₁ h₂ hm

end
end AdjacentPair.Projective.Stage

end FileOrbitBudget
