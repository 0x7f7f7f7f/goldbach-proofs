import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrbitRule
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.WalkFinite
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrbitPeriod

section FileOrbitRow

namespace AdjacentPair.Projective

open Finset Filter
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


open Long

def modInverse (q v : ℕ) : ℤ := ((v:ZMod q)⁻¹).val

def shiftAt (q v d : ℕ) (k : ℤ) : ℤ := k*d*modInverse q v

lemma row_congruence {q v : ℕ} [NeZero q] (hv : v.Coprime q) (d : ℕ) (i n : ℤ) :
    ((q:ℤ) ∣ (d:ℤ)*modInverse q v*n - i) ↔
      ((q:ℤ) ∣ i*(v:ℤ) - d*n) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd,modInverse]
  have hh := ZMod.mul_inv_of_unit (v:ZMod q) ((ZMod.isUnit_iff_coprime _ _).mpr hv)
  push_cast
  rw [ZMod.natCast_zmod_val]
  constructor
  · intro h
    linear_combination -(v:ZMod q) * h + (d:ZMod q)*n*hh
  intro h
  linear_combination -(v:ZMod q)⁻¹ * h + (i:ZMod q)*hh

lemma row_character {q v : ℕ} [NeZero q] (hv : v.Coprime q) (d : ℕ) (i n : ℤ) :
    (∑ k ∈ Long.centered q, wave (-(i:ℝ)*(k/(q:ℝ))) *
      wave (shiftAt q v d k * (n:ℝ) / q)) =
    if (q:ℤ) ∣ i*(v:ℤ) - d*n then (q:ℂ) else 0 := by
  have he := Long.sum_wave q ((d:ℤ)*modInverse q v*n - i)
  simp only [row_congruence hv] at he
  rw [← he]
  apply sum_congr rfl
  intro k _
  rw [← wave_add,shiftAt]
  congr 1
  push_cast
  ring

def rowWeight (q : ℕ) (T τ ν : ℝ) (w₁ w₂ : ℝ → ℂ) (k : ℤ) (x : ℝ) :=
  (T:ℂ)⁻¹ * ∑ i ∈ band (2*T),
    (w₁ (i/T) * w₂ (τ*(i/T) - ν*x)) * wave (-(i:ℝ)*(k/(q:ℝ)))


def rowValue (q v d : ℕ) (T τ ν B : ℝ) (w₁ w₂ : ℝ → ℂ) (n : ℤ) :=
  ∑ i ∈ band (2*T) with (q:ℤ) ∣ i*(v:ℤ) - d*n,
      w₁ (i/T) * w₂ (τ*(i/T) - ν*(n/B))

theorem row_value {q v : ℕ} [NeZero q] (hv : v.Coprime q)
    (d : ℕ) {T : ℝ} (hT : 0 < T) (τ ν B : ℝ) (w₁ w₂ : ℝ → ℂ) (n : ℤ) :
    rowValue q v d T τ ν B w₁ w₂ n =
      (T:ℂ)/q * ∑ k ∈ Long.centered q, rowWeight q T τ ν w₁ w₂ k (n/B) *
        wave (shiftAt q v d k * (n:ℝ) / q) := by
  have hq : (q:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have ht : (T:ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  simp only [rowWeight,mul_assoc,← mul_sum]
  rw [← mul_assoc,div_mul_eq_mul_div,mul_inv_cancel₀ ht]
  simp_rw [sum_mul,mul_assoc]
  rw [sum_comm (s := Long.centered q)]
  simp_rw [← mul_sum,row_character hv]
  rw [rowValue,sum_filter,mul_sum]
  apply sum_congr rfl
  intro i _
  split
  · field_simp
  ring

structure RowBox (T τ ν : ℝ) : Prop where
  length : 1/2 ≤ T
  left : |τ| ≤ 2
  right : 1/2 ≤ ν
  upper : ν ≤ 1

structure Cut (k : ℕ) (A : ℝ) (f : ℝ → ℂ) : Prop where
  jet : ∀ y, Jet k f y A
  off : ∀ y, 2 < |y| → f y = 0

variable {T τ ν A B : ℝ} {w₁ w₂ : ℝ → ℂ} {K : ℕ}

lemma RowBox.pos (h : RowBox T τ ν) : 0 < T := by linarith [h.length]

lemma RowBox.off (h : RowBox T τ ν) (h₂ : Cut K A w₂) {x : ℝ} (hx : 16 < |x|)
    {i : ℤ} (hi : i ∈ band (2*T)) :
    w₂ (τ*(i/T) - ν*x) = 0 := by
  have ht := h.pos
  have hi' := (Long.mem_band (by positivity)).mp hi
  have hv : |(i:ℝ)/T| ≤ 2 := by rwa [abs_div,abs_of_pos ht,div_le_iff₀ ht]
  have h₀ : |τ*((i:ℝ)/T)| ≤ 2*2 := by
    rw [abs_mul]
    exact mul_le_mul h.left hv (abs_nonneg _) (by norm_num)
  apply h₂.off
  have he := abs_sub_abs_le_abs_sub (ν*x) (τ*((i:ℝ)/T))
  rw [abs_sub_comm,abs_mul,abs_of_pos (by linarith [h.right] : 0 < ν)] at he
  linarith [mul_le_mul_of_nonneg_right h.right (abs_nonneg x)]


lemma Jet.affine {f : ℝ → ℂ} {a b x C : ℝ} (h : ∀ y, Jet K f y A)
    (hc : 1 ≤ C) (hb : |b| ≤ C) :
    Jet K (fun t => f (a+b*t)) x (K.factorial * A * C^K) := by
  let u := fun t : ℝ => a+b*t
  have hu : ContDiff ℝ K u := by unfold u; fun_prop
  have hf := (h (u x)).smooth
  have ha := (h 0).cost
  refine ⟨hf.comp hu,fun j hj => ?_⟩
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  apply (norm_iteratedFDeriv_comp_le hf hu (n := j)
    (C := A) (D := C) (by exact_mod_cast hj) x ?_ ?_).trans
  · gcongr
  · intro i hi
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact (h _).bound i (hi.trans hj)
  intro i hi _
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  unfold u
  rw [iteratedDeriv_const_add hi,iteratedDeriv_const_mul_field b (fun t : ℝ => t),
    iteratedDeriv_fun_id]
  have hi' : i ≠ 0 := by omega
  simp only [hi',ite_false]
  split_ifs with he
  · simp [he,Real.norm_eq_abs,hb]
  simp [pow_nonneg (zero_le_one.trans hc)]

lemma Jet.affine_sub {f : ℝ → ℂ} {a b x C : ℝ} (h : ∀ y, Jet K f y A)
    (hc : 1 ≤ C) (hb : |b| ≤ C) :
    Jet K (fun t => f (a-b*t)) x (K.factorial * A * C^K) := by
  simpa only [neg_mul,sub_eq_add_neg] using Jet.affine (a := a) (x := x) (b := -b) h hc
    (by rwa [abs_neg])


lemma RowBox.jet (h : RowBox T τ ν) (h₁ : Cut K A w₁) (h₂ : Cut K A w₂)
    (q : ℕ) (k : ℤ) (x : ℝ) :
    Jet K (rowWeight q T τ ν w₁ w₂ k) x (6 * (A * (K.factorial * A))) := by
  have ht := h.pos
  have ha := (h₁.jet 0).cost
  have hν : |ν| ≤ 1 := by rw [abs_of_nonneg (by linarith [h.right] : 0 ≤ ν)];exact h.upper
  have hi (i : ℤ) (_ : i ∈ band (2*T)) :
      Jet K (fun z => w₁ (i/T) * w₂ (τ*(i/T) - ν*z) * wave (-(i:ℝ)*(k/(q:ℝ))))
        x (A * (K.factorial * A)) := by
    have h' := Jet.affine_sub (a := τ*(i/T)) (x := x) h₂.jet le_rfl hν
    rw [one_pow, mul_one] at h'
    simpa only [mul_one] using (h'.const_mul (h₁.jet (i/T)).value).mul_const
      (wave_norm (-(i:ℝ)*(k/(q:ℝ)))).le
  have hsum := jet_sum (band (2*T)) hi
  have hb : ‖(T:ℂ)⁻¹‖ ≤ T⁻¹ := by
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
  apply (hsum.const_mul hb).raise
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [inv_mul_le_iff₀ ht]
  linarith [card_band (by positivity : 0 ≤ 2*T),h.length]

lemma RowBox.support (h : RowBox T τ ν) (h₂ : Cut K A w₂) (q : ℕ) (k : ℤ)
    {x : ℝ} (hx : 16 < |x|) : rowWeight q T τ ν w₁ w₂ k x = 0 := by
  rw [rowWeight,sum_eq_zero (fun i hi => by rw [h.off h₂ hx hi,mul_zero,zero_mul]),mul_zero]

def rowPrice (K : ℕ) (A : ℝ) := 2^K * A * (K.factorial * A * 2^K)

lemma fee_rowPrice (K : ℕ) : Fee (rowPrice K) := by
  have h₂ := (fee_const (show (1:ℝ) ≤ 2 by norm_num)).pow K
  exact (h₂.mul fee_id).mul (((fee_factorial K).mul fee_id).mul h₂)

lemma RowBox.slice (h : RowBox T τ ν) (h₁ : Cut K A w₁) (h₂ : Cut K A w₂)
    (x y : ℝ) :
    Jet K (fun z => w₁ z * w₂ (τ*z - ν*x)) y (rowPrice K A) := by
  have h' := Jet.affine (a := -(ν*x)) (x := y) h₂.jet (by norm_num : (1:ℝ) ≤ 2) h.left
  simp_rw [add_comm (-(ν*x)),← sub_eq_add_neg] at h'
  exact (h₁.jet y).mul h'


variable {q v d : ℕ} {k n : ℤ} {W : ℝ}

def retain (q : ℕ) (T W : ℝ) :=
  (Long.centered q).filter fun k : ℤ => |(k:ℝ)| ≤ q/T * W

lemma retain_size (hq : 0 < q) (hT : 0 < T) (hW : 0 ≤ W) :
    ((retain q T W).card:ℝ) ≤ 2 * (q/T*W) + 1 := by
  have hs : retain q T W ⊆ band (q/T*W) :=
    fun _ hk => (mem_band (R := q/T*W) (by positivity)).mpr (mem_filter.mp hk).2
  exact (Nat.cast_le.mpr (card_le_card hs)).trans (card_band (by positivity))

def rowLoss (K : ℕ) (A : ℝ) := (6+4*K) * rowPrice K A

lemma fee_rowLoss (K : ℕ) : Fee (rowLoss K) :=
  (fee_const (show (1:ℝ) ≤ 6+4*K by linarith [(Nat.cast_nonneg (α := ℝ) K)])).mul
    (fee_rowPrice K)

lemma RowBox.decay (h : RowBox T τ ν) (h₁ : Cut K A w₁) (h₂ : Cut K A w₂)
    (hq : 0 < q) (hW : 0 < W) (hk : k ∈ Long.centered q) (hn : k ∉ retain q T W)
    (x : ℝ) :
    ‖rowWeight q T τ ν w₁ w₂ k x‖ ≤ rowLoss K A * (W⁻¹)^K := by
  have ht := h.pos
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hn' : q/T*W < |(k:ℝ)| :=
    lt_of_not_ge fun h' => hn (mem_filter.mpr ⟨hk,h'⟩)
  have h₀ : 0 < |(k:ℝ)| := lt_trans (by positivity) hn'
  have h₃ : 0 < |(k:ℝ)/q| := by rw [abs_div];positivity
  have h₄ : |(k:ℝ)/q| ≤ 1/2 := by
    rw [abs_div,abs_of_pos hq',div_le_iff₀ hq']
    have hc : 2*|(k:ℝ)| ≤ q := by exact_mod_cast Long.centered_size hk
    linarith
  have h₅ : 1/(T*|(k:ℝ)/q|) ≤ W⁻¹ := by
    rw [one_div, inv_le_inv₀ (by positivity) hW,abs_div,abs_of_pos hq',
      ← mul_div_assoc,le_div_iff₀ hq']
    rw [div_mul_eq_mul_div,div_lt_iff₀ ht] at hn'
    linarith
  let f := fun z => w₁ z * w₂ (τ*z-ν*x)
  have hh (z) : Jet K f z (rowPrice K A) := h.slice h₁ h₂ x z
  have ho (z : ℝ) (hz : z ∉ Set.Icc (-2) 2) : f z = 0 := by
    unfold f
    rw [h₁.off _ (lt_of_not_ge fun he => hz (abs_le.mp he)),zero_mul]
  have hd := Trunc.decay ht (by norm_num : (0:ℝ) ≤ 2) (hh 0).smooth
    (fun z => (hh z).bound _ le_rfl) ho h₃ h₄
  change ‖(T:ℂ)⁻¹ * Trunc.eval 2 T (k/q) f‖ ≤ _
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
  apply (mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr ht.le)).trans
  have hb := (hh 0).cost
  rw [rowLoss,← mul_assoc,← mul_assoc]
  gcongr
  rw [inv_mul_le_iff₀ ht]
  nlinarith [h.length,mul_le_mul_of_nonneg_left h.length (Nat.cast_nonneg (α := ℝ) K)]


def rowLow (q v d : ℕ) (T τ ν B W : ℝ) (w₁ w₂ : ℝ → ℂ) (n : ℤ) :=
  (T:ℂ)/q * ∑ k ∈ retain q T W, rowWeight q T τ ν w₁ w₂ k (n/B) *
    wave (shiftAt q v d k * (n:ℝ) / q)

theorem RowBox.reduce (h : RowBox T τ ν) (h₁ : Cut K A w₁) (h₂ : Cut K A w₂)
    (hv : v.Coprime q) (hq : 0 < q) (hW : 0 < W) (d : ℕ) (B : ℝ) (n : ℤ) :
    ‖rowValue q v d T τ ν B w₁ w₂ n - rowLow q v d T τ ν B W w₁ w₂ n‖ ≤
      T * (rowLoss K A * (W⁻¹)^K) := by
  have : NeZero q := ⟨hq.ne'⟩
  have ht := h.pos
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hs : retain q T W ⊆ Long.centered q := filter_subset _ _
  have ha := (h₁.jet 0).cost
  rw [row_value hv d ht,rowLow,← mul_sub,← sum_sdiff_eq_sub hs,norm_mul,
    norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,Complex.norm_natCast]
  have hc : (Long.centered q \ retain q T W).card ≤ (Long.centered q).card := card_le_card sdiff_subset
  let D := rowLoss K A * (W⁻¹)^K
  have hd : 0 ≤ D := by unfold D rowLoss rowPrice;positivity
  apply le_trans (b := T/q * ∑ _ ∈ Long.centered q \ retain q T W, D)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro k hk
    rw [norm_mul,wave_norm,mul_one]
    exact h.decay h₁ h₂ hq hW (mem_sdiff.mp hk).1 (mem_sdiff.mp hk).2 _
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hd
  rw [div_mul_eq_mul_div,div_le_iff₀ hq']
  apply mul_le_mul_of_nonneg_left _ ht.le
  rw [Long.centered_card] at hc
  exact_mod_cast hc

end
end AdjacentPair.Projective

end FileOrbitRow

section FileOrbitStage

namespace AdjacentPair.Projective

open Finset Filter
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


open Long

abbrev Duo := ℕ × ℕ

structure Stage where
  P : ℝ
  V : ℝ
  J : ℝ
  M : ℝ
  d : ℕ
  e : ℕ
  E₁ : ℕ
  E₂ : ℕ
  F : Finset ℕ
  ω : ℕ → ℂ
  I : Finset ℕ
  a : ℕ → ℂ
  pairs : Finset Duo
  w₁ : Duo → ℝ → ℂ
  w₂ : Duo → ℝ → ℂ
  ψ : Duo → ℝ → ℂ

namespace Stage

variable (t : Stage)

def E := t.E₁*t.E₂
def d₀ := t.d*(t.e/t.E)
def T₁ := t.J/t.E₁
def T₂ := t.J/t.E₂
def H := t.V/t.J
def Q := t.V^2/t.E
def U := t.M/t.e
def B := t.J*t.V/((t.d:ℝ)*t.e)
def C := t.P*t.V^2/((t.d:ℝ)*t.e)
def s := Real.sqrt (t.U*t.B)
def r := t.C/t.s
def Y := t.r^2
def N := t.U*t.B/t.H

def mass := ∑ f ∈ t.F, ‖t.ω f‖
def energy := ∑ f ∈ t.F, ‖t.ω f‖^2

def terms (q : Duo) := t.F.filter fun f => f.Coprime (q.1*q.2)

def index (q : Duo) (i j : ℤ) := det q.1 q.2 i j / t.d₀

def cell (q : Duo) (f m : ℕ) :=
  ∑ i ∈ band (2*t.T₁), t.w₁ q (i/t.T₁) *
    ∑ j ∈ band (2*t.T₂) with det q.1 q.2 i j ≠ 0 ∧ (t.d₀:ℤ) ∣ det q.1 q.2 i j,
      t.w₂ q (j/t.T₂) * completed (q.1*q.2) t.r t.s (t.ψ q) f (m*t.index q i j)

def value (q : Duo) :=
  ∑ f ∈ t.terms q, t.ω f * ∑ m ∈ t.I, t.a m * t.cell q f m

def total := ∑ q ∈ t.pairs, ‖t.value q‖

def overhang := t.d*t.M*t.E/(t.J*t.V)
def mainWeight := (1+t.Y/t.Q^2)*(1+(t.E:ℝ)/t.J+t.overhang)
def crossWeight (ρ : ℝ) := Real.sqrt t.Y/t.Q *
  (1/ρ + (t.E:ℝ)/t.J + t.overhang * Real.sqrt t.V)

def budget (ρ : ℝ) :=
  t.mass * (t.U + t.U*t.B) +
    t.Q * Real.sqrt t.N * (Real.sqrt (t.energy*t.mainWeight) +
      t.mass * Real.sqrt (t.crossWeight ρ))

structure GoodPair (t : Stage) (ρ Z : ℝ) (q : Duo) : Prop where
  left : t.V ≤ (q.1:ℝ)*t.E₁ ∧ (q.1:ℝ)*t.E₁ ≤ 2*t.V
  right : t.V ≤ (q.2:ℝ)*t.E₂ ∧ (q.2:ℝ)*t.E₂ ≤ 2*t.V
  square : Squarefree (q.1*q.2)
  unit : t.d₀.Coprime (q.1*q.2)
  rough : ∀ p : ℕ, p.Prime → p ∣ q.1*q.2 → ρ ≤ p ∧ Z*t.H < p

structure Valid (t : Stage) (X A ρ Z : ℝ) (k : ℕ) : Prop where
  P : 1 ≤ t.P ∧ t.P ≤ X
  V : 1 ≤ t.V ∧ t.V ≤ X
  J : 1 ≤ t.J ∧ 8*t.J ≤ t.V
  M : 1 ≤ t.M ∧ t.M ≤ X ∧ t.M ≤ A*t.V
  d : 0 < t.d ∧ (t.d:ℝ) ≤ X
  e : 0 < t.e ∧ (t.e:ℝ) ≤ 2*t.M
  E : t.E ∣ t.e
  B : 1/8 ≤ t.B
  freq : ∀ f ∈ t.F, 0 < f ∧ (f:ℝ) ≤ X ∧ (f:ℝ) ≤ t.Y
  row : ∀ m ∈ t.I, t.U ≤ m ∧ (m:ℝ) ≤ 2*t.U ∧ ‖t.a m‖ ≤ 1
  pair : ∀ q ∈ t.pairs, GoodPair t ρ Z q
  smooth : ∀ q ∈ t.pairs, Cut k A (t.w₁ q) ∧ Cut k A (t.w₂ q) ∧
    (∀ x, Jet k (t.ψ q) x A) ∧ Restricted (t.ψ q)

def Estimate (X A ρ Z : ℝ) (k : ℕ) :=
  ∀ t : Stage, Valid t X A ρ Z k → t.total ≤ Z*t.budget ρ

def Saving : Prop :=
  ∀ (X : Gauge) {A ρ : ℕ → ℝ} {k : ℕ → ℕ}, Slow X A →
    (∀ᶠ i in atTop, 1 ≤ ρ i) → Tendsto k atTop atTop →
    ∃ Z, Slow X Z ∧ ∀ᶠ i in atTop, Estimate (X i) (A i) (ρ i) (Z i) (k i)

end Stage

end
end AdjacentPair.Projective

end FileOrbitStage

section FileOrbitFraction

namespace AdjacentPair.Projective

open Finset Filter
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


def denomin (q m b : ℕ) := q*(m/b)

def residues (n : ℕ) := (range n).filter fun r => r.Coprime n

def allowed (q m b : ℕ) (a : ℤ) :=
  (residues (denomin q m b)).filter fun j : ℕ => (q:ℤ) ∣ (b:ℤ)*j-a

def reduced (q m : ℕ) (a : ℤ) :=
  m.divisors.biUnion fun b => ({b} : Finset ℕ) ×ˢ allowed q m b a

def enumerate (q m : ℕ) (a : ℤ) (p : ℕ × ℕ) (j : ℤ) :=
  ((p.1:ℤ)*p.2-a)/q - j*m

variable {q m n b r : ℕ} {a z : ℤ} {p : ℕ × ℕ}

lemma mem_reduced : p ∈ reduced q m a ↔
    p.1 ∈ m.divisors ∧ p.2 < denomin q m p.1 ∧ p.2.Coprime (denomin q m p.1) ∧
    (q:ℤ) ∣ (p.1:ℤ)*p.2-a := by
  simp only [reduced,mem_biUnion,mem_product,mem_singleton,allowed,residues,
    mem_filter,mem_range]
  constructor
  · rintro ⟨b,hb,rfl,⟨hr,he⟩,hv⟩
    exact ⟨hb,hr,he,hv⟩
  exact fun h => ⟨p.1,h.1,rfl,⟨h.2.1,h.2.2.1⟩,h.2.2.2⟩


lemma denomin_mul (q m : ℕ) (hb : b ∣ m) : b * denomin q m b = q*m := by
  rw [denomin,mul_left_comm, Nat.mul_div_cancel' hb]

lemma denomin_pos (hq : 0 < q) (hb : b ∈ m.divisors) : 0 < denomin q m b := by
  have ht := Nat.mem_divisors.mp hb
  exact Nat.pos_of_mul_pos_left (by rw [denomin_mul _ _ ht.1];exact Nat.mul_pos hq (Nat.pos_of_ne_zero ht.2) : 0 < b * denomin q m b)

lemma enumerate_eq (hp : p ∈ reduced q m a) (j : ℤ) :
    a + q * enumerate q m a p j =
      (p.1:ℤ) * (p.2 + (denomin q m p.1:ℤ) * (-j)) := by
  obtain ⟨hb,_,_,hv⟩ := mem_reduced.mp hp
  have he : (p.1:ℤ) * denomin q m p.1 = (q:ℤ)*m := by
    exact_mod_cast denomin_mul q m (Nat.dvd_of_mem_divisors hb)
  rw [enumerate,mul_sub,Int.mul_ediv_cancel' hv]
  linear_combination j * he

lemma enumerate_gcd (hp : p ∈ reduced q m a) (j : ℤ) :
    Int.gcd (a + q * enumerate q m a p j) ((q:ℤ)*m) = p.1 := by
  obtain ⟨hb,_,hr,_⟩ := mem_reduced.mp hp
  have he : (p.1:ℤ) * denomin q m p.1 = (q:ℤ)*m := by
    exact_mod_cast denomin_mul q m (Nat.dvd_of_mem_divisors hb)
  rw [enumerate_eq hp,← he, Int.gcd_mul_left,Int.gcd_add_mul_left_left,
    Int.gcd_natCast_natCast,hr.gcd_eq_one,Nat.mul_one,Int.natAbs_natCast]


lemma enumerate_inj (hq : 0 < q) {p p' : ℕ × ℕ} {j j' : ℤ}
    (hp : p ∈ reduced q m a) (hp' : p' ∈ reduced q m a)
    (he : enumerate q m a p j = enumerate q m a p' j') :
    p = p' ∧ j = j' := by
  have hb : p.1 = p'.1 := by rw [← enumerate_gcd hp j,he,enumerate_gcd hp' j']
  have h := enumerate_eq hp j
  rw [he,enumerate_eq hp' j',← hb] at h
  have ht := mem_reduced.mp hp
  have ht' := mem_reduced.mp hp'
  rw [← hb] at ht'
  have hb₀ : (p.1:ℤ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors ht.1).ne'
  have hh := mul_left_cancel₀ hb₀ h
  have hd : (denomin q m p.1:ℤ) ∣ (p.2:ℤ)-p'.2 :=
    ⟨j-j',by linear_combination -hh⟩
  have hr := ht.2.1
  have hr' := ht'.2.1
  have h₀ : (p.2:ℤ)-p'.2 = 0 := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt];omega)
  have h₁ : p.2 = p'.2 := by omega
  rw [h₁] at hh
  have hn : (denomin q m p.1:ℤ) ≠ 0 := by exact_mod_cast (denomin_pos hq ht.1).ne'
  exact ⟨Prod.ext hb h₁,neg_injective (mul_left_cancel₀ hn (add_left_cancel hh.symm))⟩


lemma canonical_numerator (hn : 0 < n) (z : ℤ) :
    ∃ r : ℕ, r < n ∧ ∃ j : ℤ, z = r + n*(-j) := by
  have hn' : 0 < (n:ℤ) := by exact_mod_cast hn
  have h₀ := Int.emod_nonneg z hn'.ne'
  have h₁ := Int.emod_lt_of_pos z hn'
  refine ⟨(z % n).toNat,by omega,-(z/n),?_⟩
  rw [neg_neg,Int.toNat_of_nonneg h₀,Int.emod_add_mul_ediv]

lemma enumerate_surj (hq : 0 < q) (hm : 0 < m) (ha : Int.gcd a q = 1) (t : ℤ) :
    ∃ p ∈ reduced q m a, ∃ j : ℤ, enumerate q m a p j = t := by
  let y := a + q*t
  let b := Int.gcd y ((q:ℤ)*m)
  have ht : Int.gcd y q = 1 := by rw [show y = a + q*t from rfl,Int.gcd_add_mul_left_left,ha]
  have h₁ : (b:ℤ) ∣ y := Int.gcd_dvd_left _ _
  have h₂ : (b:ℤ) ∣ (q:ℤ)*m := Int.gcd_dvd_right _ _
  have h₃ : (b:ℤ) ∣ (m:ℤ) :=
    ((Int.isCoprime_iff_gcd_eq_one.mpr ht).of_isCoprime_of_dvd_left h₁).dvd_of_dvd_mul_left h₂
  have hb : b ∈ m.divisors := Nat.mem_divisors.mpr ⟨by exact_mod_cast h₃,hm.ne'⟩
  have he : (b:ℤ)*denomin q m b = (q:ℤ)*m := by
    exact_mod_cast denomin_mul q m (Nat.dvd_of_mem_divisors hb)
  have h₄ : (b:ℤ)*(y/b) = y := Int.mul_ediv_cancel' h₁
  obtain ⟨r,hr,j,hj⟩ := canonical_numerator (denomin_pos hq hb) (y/b)
  have h₅ : r.Coprime (denomin q m b) := by
    have h₀ : Int.gcd (y/b) (denomin q m b) = 1 := by
      have hz : 0 < b := Nat.pos_of_mem_divisors hb
      apply Nat.eq_of_mul_eq_mul_left hz
      rw [Nat.mul_one]
      nth_rw 1 [← Int.natAbs_natCast b]
      rw [← Int.gcd_mul_left,he,h₄]
    rw [hj,Int.gcd_add_mul_left_left,Int.gcd_natCast_natCast] at h₀
    exact h₀
  rw [hj,mul_add,← mul_assoc,he] at h₄
  have h₆ : (q:ℤ) ∣ (b:ℤ)*r-a := by
    refine ⟨t+j*m,?_⟩
    dsimp [y] at h₄
    linear_combination h₄
  have hp : (b,r) ∈ reduced q m a := mem_reduced.mpr ⟨hb,hr,h₅,h₆⟩
  refine ⟨_,hp,j,?_⟩
  have ht' := enumerate_eq hp j
  dsimp only at ht'
  rw [mul_add,← mul_assoc,he,h₄] at ht'
  exact mul_left_cancel₀ (by exact_mod_cast hq.ne' : (q:ℤ) ≠ 0) (add_left_cancel ht')


def fractionEquiv (hq : 0 < q) (hm : 0 < m) (ha : Int.gcd a q = 1) :
    (↥(reduced q m a) × ℤ) ≃ ℤ :=
  Equiv.ofBijective (fun z => enumerate q m a z.1.val z.2) (by
    constructor
    · intro i j he
      obtain ⟨hu,hv⟩ := enumerate_inj hq i.1.property j.1.property he
      exact Prod.ext (Subtype.ext hu) hv
    intro t
    obtain ⟨p,hp,j,hj⟩ := enumerate_surj hq hm ha t
    exact ⟨(⟨p,hp⟩,j),hj⟩)

lemma enumerate_sum (hq : 0 < q) (hm : 0 < m) (ha : Int.gcd a q = 1)
    {f : ℤ → ℂ} (hf : Summable f) :
    (∑' t, f t) = ∑ p ∈ reduced q m a, ∑' j, f (enumerate q m a p j) := by
  let e := fractionEquiv hq hm ha
  have h : Summable (fun c => f (e c)) := hf.comp_injective e.injective
  rw [← e.tsum_eq f,h.tsum_prod,tsum_fintype]
  exact (sum_attach (reduced q m a) (fun p => ∑' j, f (enumerate q m a p j)))

lemma sum_reduced {E : Type*} [AddCommMonoid E] (q m : ℕ) (a : ℤ) (f : ℕ × ℕ → E) :
    (∑ p ∈ reduced q m a, f p) = ∑ b ∈ m.divisors, ∑ r ∈ allowed q m b a, f (b,r) := by
  rw [reduced,sum_biUnion]
  · simp
  intro i _ j _ h
  apply disjoint_left.mpr
  intro p hp hp'
  exact h ((mem_singleton.mp (mem_product.mp hp).1).symm.trans
    (mem_singleton.mp (mem_product.mp hp').1))


lemma enumerate_real (hq : 0 < q) (hp : p ∈ reduced q m a) (j : ℤ) (x : ℝ) :
    (m:ℝ)*x-a/(q:ℝ)-enumerate q m a p j =
      m * (x+j - p.2/(denomin q m p.1:ℝ)) := by
  have ht := (mem_reduced.mp hp).1
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hn : 0 < (denomin q m p.1:ℝ) := by exact_mod_cast denomin_pos hq ht
  have hd : (p.1:ℝ) * denomin q m p.1 = (q:ℝ)*m := by
    exact_mod_cast denomin_mul q m (Nat.dvd_of_mem_divisors ht)
  have he : (a:ℝ) + q * (enumerate q m a p j:ℝ) =
      p.1 * ((p.2:ℝ) + (denomin q m p.1:ℝ) * (-j)) := by
    exact_mod_cast enumerate_eq hp j
  field_simp
  linear_combination -(denomin q m p.1:ℝ)*he + ((j:ℝ)*denomin q m p.1-p.2)*hd

end
end AdjacentPair.Projective

end FileOrbitFraction

section FileOrbitReciprocity

namespace AdjacentPair.Projective

open Finset Filter
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


variable {q m b n D r d : ℕ} {a : ℤ}

def dualResidues (q l : ℕ) (u v : ℤ) :=
  (residues (q*l)).filter fun d : ℕ => (q:ℤ) ∣ u*d-v

def reciprocal (n D r : ℕ) : ℕ := ((D*r : ZMod n)⁻¹).val

lemma mem_residues : r ∈ residues n ↔ r < n ∧ r.Coprime n := by
  simp [residues]

lemma reciprocal_spec (hn : n ≠ 0) (hD : D.Coprime n) (hr : r ∈ residues n) :
    reciprocal n D r ∈ residues n ∧
    (n:ℤ) ∣ (D:ℤ)*r*reciprocal n D r - 1 := by
  have : NeZero n := ⟨hn⟩
  have hu : IsUnit ((D:ZMod n)*r) := by
    rw [← Nat.cast_mul,ZMod.isUnit_iff_coprime]
    exact hD.mul_left (mem_residues.mp hr).2
  constructor
  · refine mem_residues.mpr ⟨ZMod.val_lt _,?_⟩
    rw [← ZMod.isUnit_iff_coprime,reciprocal,ZMod.natCast_zmod_val]
    exact isUnit_of_dvd_one ⟨_,(ZMod.inv_mul_of_unit _ hu).symm⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,reciprocal]
  push_cast
  rw [ZMod.natCast_zmod_val,ZMod.mul_inv_of_unit _ hu,sub_self]

lemma reciprocal_twice (hn : n ≠ 0) (hD : D.Coprime n) (hr : r ∈ residues n) :
    reciprocal n D (reciprocal n D r) = r := by
  have : NeZero n := ⟨hn⟩
  obtain ⟨hd,h₁⟩ := reciprocal_spec hn hD hr
  obtain ⟨he,h₂⟩ := reciprocal_spec hn hD hd
  let t := reciprocal n D (reciprocal n D r)
  have hh : (n:ℤ) ∣ (r:ℤ) - t := by
    have h₃ := dvd_sub (dvd_mul_of_dvd_right h₁ (t:ℤ)) (dvd_mul_of_dvd_right h₂ (r:ℤ))
    convert h₃ using 1
    dsimp [t]
    ring
  have hr' := (mem_residues.mp hr).1
  have ht : t < n := (mem_residues.mp he).1
  have h := Int.eq_zero_of_abs_lt_dvd hh (by rw [abs_lt];omega)
  change t = r
  omega


lemma reciprocal_pair (hn : denomin q m b ≠ 0) (hD : D.Coprime (denomin q m b))
    (hr : r ∈ residues (denomin q m b)) :
    r ∈ allowed q m b a ↔
      reciprocal (denomin q m b) D r ∈ dualResidues q (m/b) (D*a) b := by
  let j := reciprocal (denomin q m b) D r
  obtain ⟨hj,he⟩ := reciprocal_spec hn hD hr
  have hd : (q:ℤ) ∣ (D:ℤ)*r*j - 1 := dvd_trans
    (by exact_mod_cast (show q ∣ denomin q m b from dvd_mul_right _ _)) he
  rw [allowed,mem_filter,and_iff_right hr,dualResidues,mem_filter,and_iff_right
    (show reciprocal (denomin q m b) D r ∈ residues (q*(m/b)) from hj)]
  change ((q:ℤ) ∣ b*(r:ℤ)-a) ↔ ((q:ℤ) ∣ D*a*j-b)
  constructor
  · intro h
    have h' := dvd_sub (dvd_mul_of_dvd_right hd (b:ℤ)) (dvd_mul_of_dvd_right h ((D:ℤ)*j))
    convert h' using 1
    ring
  intro h
  have h' := dvd_sub (dvd_mul_of_dvd_right hd a) (dvd_mul_of_dvd_right h (r:ℤ))
  convert h' using 1
  ring

theorem reciprocal_sum {E : Type*} [AddCommMonoid E] (hn : denomin q m b ≠ 0)
    (hD : D.Coprime (denomin q m b)) (a : ℤ) (f : ℕ → E) :
    (∑ r ∈ allowed q m b a, f (reciprocal (denomin q m b) D r)) =
      ∑ d ∈ dualResidues q (m/b) (D*a) b, f d := by
  apply sum_bij' (fun r _ => reciprocal (denomin q m b) D r)
    (fun d _ => reciprocal (denomin q m b) D d)
  · intro i hi
    exact (reciprocal_pair hn hD (mem_filter.mp hi).1).mp hi
  · intro j hj
    have ht := (reciprocal_spec hn hD (mem_filter.mp hj).1).1
    rw [reciprocal_pair hn hD ht,reciprocal_twice hn hD (mem_filter.mp hj).1]
    exact hj
  · exact fun i hi => reciprocal_twice hn hD (mem_filter.mp hi).1
  · exact fun j hj => reciprocal_twice hn hD (mem_filter.mp hj).1
  · exact fun _ _ => rfl


lemma dual_scale {l z : ℕ} {u u' v : ℤ}
    (hz : z.Coprime q) (he : (q:ℤ) ∣ u*z-u') :
    dualResidues q l u v = dualResidues q l u' (v*z) := by
  ext i
  have hc : IsCoprime (q:ℤ) z := hz.symm.isCoprime
  rw [dualResidues,dualResidues,mem_filter,mem_filter]
  refine and_congr_right fun _ => ?_
  constructor
  · intro hi
    have h := dvd_sub (dvd_mul_of_dvd_right hi (z:ℤ)) (dvd_mul_of_dvd_right he (i:ℤ))
    convert h using 1
    ring
  intro hi
  apply hc.dvd_of_dvd_mul_left
  have h := dvd_add hi (dvd_mul_of_dvd_right he (i:ℤ))
  convert h using 1
  ring

lemma dual_at_one (l : ℕ) (u v : ℤ) : dualResidues 1 l u v = residues l := by
  simp [dualResidues]


open Matrix

def swing (L : ℝ) : Node :=
  if h : L = 0 then 1 else
    SpecialLinearGroup.mk !![0,-L⁻¹;L,0] (by simp [Matrix.det_fin_two,h])

lemma swing_matrix {L : ℝ} (h : L ≠ 0) :
    (swing L).val = !![0,-L⁻¹;L,0] := by rw [swing,dite_eq_right h];rfl

def lengthAt (D n : ℕ) := Real.sqrt D * n

def cuspAt (D n r d : ℕ) : Node :=
  move (r/(n:ℝ)) * swing (lengthAt D n) * move (d/(n:ℝ))

lemma lengthAt_pos (hD : D ≠ 0) (hn : n ≠ 0) : 0 < lengthAt D n := by
  unfold lengthAt
  positivity

lemma cusp_mark {b : ℤ} (hD : D ≠ 0) (hn : n ≠ 0) (he : (D:ℤ)*r*d-1 = n*b) :
    Mark (cuspAt D n r d) D (D*(r:ℤ)) b (D*(n:ℤ)) (D*(d:ℤ)) := by
  have hp : 0 < (n:ℝ) := by positivity
  have hs : 0 < Real.sqrt D := by positivity
  have ht : (D:ℝ)*r*d-1 = n*(b:ℝ) := by exact_mod_cast he
  have hz := Real.sq_sqrt (by positivity : 0 ≤ (D:ℝ))
  have hw := swing_matrix (lengthAt_pos hD hn).ne'
  refine ⟨hD,?_,?_,?_,?_⟩ <;>
    simp [cuspAt, Matrix.SpecialLinearGroup.coe_mul, hw, Matrix.mul_apply, Fin.sum_univ_two,move]
    <;> unfold lengthAt <;> field_simp <;> rw [hz] <;> linarith

lemma cusp_pivot {S : ℕ} (hD : D ≠ 0) (hn : n ≠ 0) (hs : S ∣ D*n)
    (hc : D.Coprime n) (hr : r ∈ residues n) :
    Pivot D S (cuspAt D n r (reciprocal n D r)) := by
  obtain ⟨b,hb⟩ := (reciprocal_spec hn hc hr).2
  obtain ⟨t,ht⟩ := hs
  refine ⟨r,b,t,reciprocal n D r,?_⟩
  rw [show (S:ℤ)*t = D*(n:ℤ) by exact_mod_cast ht.symm]
  exact cusp_mark hD hn hb


def spreadGroup (q m b : ℕ) (a : ℤ) (f : Signal) :=
  ∑ r ∈ allowed q m b a, pull (move (-(r/(denomin q m b:ℝ)))) f

def shiftedGroup (q l : ℕ) (u v : ℤ) (f : Signal) :=
  ∑ d ∈ dualResidues q l u v, pull (move (d/((q*l:ℕ):ℝ))) f

lemma pull_cusp (D n r d : ℕ) (f : Signal) :
    pull (cuspAt D n r d) (pull (move (-(r/(n:ℝ)))) f) =
      pull (move (d/(n:ℝ))) (pull (swing (lengthAt D n)) f) := by
  rw [← pull_mul,cuspAt,← mul_assoc,← mul_assoc,← move_add,neg_add_cancel,move_zero,
    one_mul,pull_mul]

theorem Pivot.spread_group {S : ℕ} {W : Node} {f : Signal}
    (h : Pivot D S W) (hd : D ∣ S) (hs : S ∣ D * denomin q m b)
    (hD : D ≠ 0) (hn : denomin q m b ≠ 0) (hc : D.Coprime (denomin q m b))
    (hf : Seed f) (a : ℤ) :
    fold S (pull W (spreadGroup q m b a f)) =
      fold S (shiftedGroup q (m/b) (D*a) b (pull (swing (lengthAt D (denomin q m b))) f)) := by
  rw [spreadGroup,pull_sum,fold_sum _ _ _ (fun i _ => (hf.pull _).pull _),
    shiftedGroup,← reciprocal_sum hn hc a,fold_sum _ _ _ (fun i _ => (hf.pull _).pull _)]
  apply sum_congr rfl
  intro r hr
  have h' := cusp_pivot hD hn hs hc (mem_filter.mp hr).1
  rw [h.fold_eq hd,h.pull_eq h' hd,← h'.fold_eq hd,pull_cusp]
  rfl

def dualSum (q l : ℕ) (u v i : ℤ) :=
  ∑ d ∈ dualResidues q l u v, wave ((i:ℝ)*d/((q*l:ℕ):ℝ))

end
end AdjacentPair.Projective

end FileOrbitReciprocity

section FileOrbitCap

namespace AdjacentPair.Projective

open Finset Filter
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


open Long

def ramp (t : ℝ) := Real.smoothTransition (2*t+3/2)
def cap (t : ℝ) : ℂ := ↑(ramp t - ramp (t-1))

lemma ramp_lo {t : ℝ} (h : t ≤ -3/4) : ramp t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma ramp_hi {t : ℝ} (h : -1/4 ≤ t) : ramp t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma cap_hi {t : ℝ} (h : 3/4 ≤ t) : cap t = 0 := by
  rw [cap,ramp_hi (by linarith : -1/4 ≤ t),ramp_hi (by linarith),sub_self,Complex.ofReal_zero]

lemma cap_lo {t : ℝ} (h : t ≤ -3/4) : cap t = 0 := by
  rw [cap,ramp_lo h,ramp_lo (by linarith),sub_self,Complex.ofReal_zero]

lemma cap_on {t : ℝ} (h : |t| ≤ 1/4) : cap t = 1 := by
  rw [cap,ramp_hi (by linarith [(abs_le.mp h).1] : -1/4 ≤ t),
    ramp_lo (by linarith [(abs_le.mp h).2]),sub_zero,Complex.ofReal_one]

lemma cap_bound (x : ℝ) : ‖cap x‖ ≤ 1 := by
  rw [cap,Complex.norm_real,Real.norm_eq_abs,abs_le]
  unfold ramp
  have he (t) := Real.smoothTransition.nonneg t
  have hh (t) := Real.smoothTransition.le_one t
  constructor <;> linarith [he (2*x+3/2),hh (2*x+3/2),he (2*(x-1)+3/2),hh (2*(x-1)+3/2)]

lemma jet_cap (k : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ z, Jet k cap z C := by
  have hr : ContDiff ℝ k ramp := by
    unfold ramp
    apply Real.smoothTransition.contDiff.comp
    fun_prop
  have hc : ContDiff ℝ k cap :=
    Complex.ofRealCLM.contDiff.comp (hr.sub (hr.comp (contDiff_id.sub contDiff_const)))
  apply jet_compact k hc (A := 3/4)
  intro z hz
  rcases lt_abs.mp hz with h|h
  · exact cap_hi h.le
  exact cap_lo (by linarith)

def windowLength (B W : ℝ) := min B (4*W)
def massCap (B W y : ℝ) := ∑' t : ℤ, cap (B*(y-t)/windowLength B W)


variable {B W y z : ℝ}

lemma length_pos (hb : 0 < B) (hw : 0 < W) : 0 < windowLength B W :=
  lt_min hb (by positivity)

lemma cap_out (hb : 0 < B) (hw : 0 < W) (hz : 3/4 ≤ |z|) :
    cap (B*z/windowLength B W) = 0 := by
  obtain h|h := le_abs.mp hz
  · apply cap_hi
    rw [le_div_iff₀ (length_pos hb hw)]
    nlinarith [show windowLength B W ≤ B from min_le_left _ _]
  apply cap_lo
  rw [div_le_iff₀ (length_pos hb hw)]
  nlinarith [show windowLength B W ≤ B from min_le_left _ _]

lemma massCap_two (hb : 0 < B) (hw : 0 < W) (y : ℝ) :
    massCap B W y = cap (B*(y-⌊y⌋)/windowLength B W) +
      cap (B*(y-(⌊y⌋+1:ℝ))/windowLength B W) := by
  rw [massCap,tsum_eq_sum (s := {⌊y⌋,⌊y⌋+1})]
  · rw [sum_insert (by simp),sum_singleton,Int.cast_add,Int.cast_one]
  intro i hi
  simp only [mem_insert,mem_singleton,not_or] at hi
  apply cap_out hb hw
  rcases lt_or_gt_of_ne hi.1 with h|h
  · have ht : (i:ℝ)+1 ≤ ⌊y⌋ := by exact_mod_cast (show i+1 ≤ ⌊y⌋ by omega)
    exact le_abs.mpr (Or.inl (by linarith [Int.floor_le y]))
  have ht : (⌊y⌋:ℝ)+2 ≤ i := by exact_mod_cast (show ⌊y⌋+2 ≤ i by omega)
  exact le_abs.mpr (Or.inr (by linarith [Int.lt_floor_add_one y]))

lemma massCap_unit (hb : 0 < B) (hw : 0 < W) (h : B ≤ 4*W) (y : ℝ) :
    massCap B W y = 1 := by
  rw [massCap_two hb hw,windowLength,min_eq_left h,
    mul_div_cancel_left₀ _ hb.ne',mul_div_cancel_left₀ _ hb.ne',
    sub_add_eq_sub_sub,cap,cap,ramp_hi (by linarith [Int.floor_le y] : -1/4 ≤ y-⌊y⌋),
    ramp_lo (by linarith [Int.lt_floor_add_one y] : y-⌊y⌋-1-1 ≤ -3/4)]
  push_cast
  ring


lemma massCap_near (hb : 0 < B) (hw : 0 < W) (t : ℤ)
    (h : B*|y-t| ≤ W) : massCap B W y = 1 := by
  rcases le_or_gt B (4*W) with h₀|h₀
  · exact massCap_unit hb hw h₀ y
  have hy : |y-t| ≤ 1/4 := by apply le_of_mul_le_mul_left _ hb; linarith
  rw [massCap,tsum_eq_single t]
  · apply cap_on
    rw [abs_div,abs_mul,abs_of_pos hb,abs_of_pos (length_pos hb hw),
      windowLength,min_eq_right h₀.le,div_le_iff₀ (by positivity)]
    linarith
  intro i hi
  have hi' : 1 ≤ |(i:ℝ)-t| := by
    exact_mod_cast (show 1 ≤ |i-t| by rw [abs_eq_max_neg];omega)
  apply cap_out hb hw
  linarith [abs_sub_le (i:ℝ) y (t:ℝ),abs_sub_comm (i:ℝ) y]

lemma massCap_bound (hb : 0 < B) (hw : 0 < W) (y : ℝ) :
    ‖1-massCap B W y‖ ≤ 3 := by
  rw [massCap_two hb hw]
  apply (norm_sub_le _ _).trans
  rw [norm_one]
  exact (add_le_add_right ((norm_add_le _ _).trans
    (add_le_add (cap_bound _) (cap_bound _))) _).trans (by norm_num)

lemma wave_shift (n t : ℤ) (y : ℝ) :
    wave (-(n:ℝ)*(y-t)) = wave (-(n:ℝ)*y) := by
  rw [show -(n:ℝ)*(y-t) = -(n:ℝ)*y + ↑(n*t:ℤ) by push_cast;ring,wave_add,wave_int,mul_one]

def lateral (B : ℝ) (f : ℝ → ℂ) (y : ℝ) :=
  ∑ n ∈ band (16*B), f (n/B) * wave (-(n:ℝ)*y)

lemma lateral_period (B : ℝ) (f : ℝ → ℂ) (y : ℝ) (t : ℤ) :
    lateral B f (y-t) = lateral B f y := by simp only [lateral,wave_shift]

lemma nearest_int (y : ℝ) : ∃ t : ℤ, |y-t| ≤ 1/2 := by
  refine ⟨⌊y+1/2⌋,abs_le.mpr ?_⟩
  constructor <;> linarith [Int.floor_le (y+1/2),Int.lt_floor_add_one (y+1/2)]

def lateralLoss (k : ℕ) (B D W : ℝ) := 3 * ((2*(16*B+k)+1)*D*(W⁻¹)^k)

lemma lateral_error {k : ℕ} {f : ℝ → ℂ} {D : ℝ}
    (hb : 0 < B) (hw : 0 < W) (hf : ∀ z, Jet k f z D)
    (ho : ∀ z, 16 < |z| → f z = 0) (y : ℝ) :
    ‖lateral B f y - massCap B W y * lateral B f y‖ ≤ lateralLoss k B D W := by
  have hd := (hf 0).cost
  obtain ⟨t,ht⟩ := nearest_int y
  rcases le_or_gt (B*|y-t|) W with h|h
  · rw [massCap_near hb hw t h,one_mul,sub_self,norm_zero]
    unfold lateralLoss
    positivity
  have hu : 0 < |y-t| := pos_of_mul_pos_right (hw.trans h) hb.le
  have ho' (z) (hz : z ∉ Set.Icc (-16) 16) : f z = 0 :=
    ho z (lt_of_not_ge fun h' => hz (abs_le.mp h'))
  have he := Trunc.decay hb (by norm_num : (0:ℝ) ≤ 16) (hf 0).smooth
    (fun z => (hf z).bound k le_rfl) ho' hu ht
  rw [← one_sub_mul,norm_mul,lateralLoss]
  apply mul_le_mul (massCap_bound hb hw y) _ (norm_nonneg _) (by norm_num)
  rw [← lateral_period B f y t]
  apply he.trans
  rw [one_div]
  gcongr


def lobe (B W : ℝ) (f : ℝ → ℂ) (z : ℝ) :=
  cap (z/windowLength B W) * lateral B f (z/B) / B

lemma lobe_small (hb : 0 < B) (hw : 0 < W) (f : ℝ → ℂ)
    (h : lobe B W f z ≠ 0) : |z| ≤ 4*W := by
  by_contra! hn
  have h₀ : 0 < windowLength B W := length_pos hb hw
  have hh : 3/4 ≤ |z/windowLength B W| := by
    rw [abs_div,abs_of_pos h₀,le_div_iff₀ h₀]
    linarith [show windowLength B W ≤ 4*W from min_le_right _ _]
  have he : cap (z/windowLength B W) = 0 := by
    rcases le_abs.mp hh with he|he
    · exact cap_hi he
    exact cap_lo (by linarith)
  simp [lobe,he] at h

lemma lobe_sum (hb : 0 < B) (W : ℝ) (f : ℝ → ℂ) (y : ℝ) :
    (B:ℂ) * (∑' t : ℤ, lobe B W f (B*(y-t))) =
    massCap B W y * lateral B f y := by
  have hb' : (B:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [massCap,← tsum_mul_right,← tsum_mul_left]
  apply tsum_congr
  intro t
  rw [lobe,mul_div_cancel_left₀ _ hb.ne',lateral_period,mul_div_cancel₀ _ hb']

lemma lobe_error {k : ℕ} {f : ℝ → ℂ} {D : ℝ}
    (hb : 0 < B) (hw : 0 < W) (hf : ∀ z, Jet k f z D)
    (ho : ∀ z, 16 < |z| → f z = 0) (y : ℝ) :
    ‖lateral B f y - B * (∑' t : ℤ, lobe B W f (B*(y-t)))‖ ≤ lateralLoss k B D W := by
  rw [lobe_sum hb]
  exact lateral_error hb hw hf ho y

end
end AdjacentPair.Projective

end FileOrbitCap

section FileOrbitSpread

namespace AdjacentPair.Projective

open Finset Filter
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


open Long

abbrev Spread := ℝ → ℝ → ℝ → Profile

def rowReal (T τ ν : ℝ) (w₁ w₂ : ℝ → ℂ) (u x : ℝ) :=
  (T:ℂ)⁻¹ * ∑ i ∈ band (2*T),
    (w₁ (i/T) * w₂ (τ*(i/T) - ν*x)) * wave ((-(i:ℝ)/T)*u)

lemma rowReal_eq {T : ℝ} (ht : 0 < T) (q : ℕ) (τ ν : ℝ) (w₁ w₂ : ℝ → ℂ)
    (k : ℤ) (x : ℝ) :
    rowReal T τ ν w₁ w₂ (k*T/q) x = rowWeight q T τ ν w₁ w₂ k x := by
  rw [rowReal,rowWeight]
  apply congrArg (fun s : ℂ => (T:ℂ)⁻¹ * s)
  apply sum_congr rfl
  intro i _
  rw [show (-(i:ℝ)/T)*(k*T/q) = -(i:ℝ)*(k/(q:ℝ)) by
    rw [← mul_div_assoc,mul_comm (k:ℝ) T,← mul_assoc,div_mul_cancel₀ _ ht.ne']
    ring]

def spread (T τ ν : ℝ) (w₁ w₂ ψ : ℝ → ℂ) (p t a : ℝ) : Spread :=
  fun u μ x H v w => rowReal T τ ν w₁ w₂ u x * (apodize v * margin w *
    smoothKernel ψ H p t v w a (μ*x))

def spreadAt (F : Spread) (u μ H v w : ℝ) : ℝ → ℂ :=
  fun x => F u μ x H v w

def spreadLobe (F : Spread) (B W : ℝ) (u μ z H v w : ℝ) :=
  lobe B W (spreadAt F u μ H v w) (μ*z)

structure CompactSpread (F : Spread) : Prop where
  cont : Continuous (fun t : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
    F t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2)
  edge : ∀ u μ x H v w, F u μ x H v w ≠ 0 →
    |x| ≤ 16 ∧ v ∈ Set.Icc 1 2 ∧ w ∈ Set.Icc (1/16) 200

def SpreadJet (k : ℕ) (F : Spread) (A D : ℝ) :=
  ∀ {y : ℝ} {u μ x H v w : ℝ → ℝ}, Jet k u y A → Jet k μ y A → Jet k x y A →
    Jet k H y A → Jet k v y A → Jet k w y A →
    Jet k (fun z => F (u z) (μ z) (x z) (H z) (v z) (w z)) y D

variable {T τ ν A B D W : ℝ} {w₁ w₂ ψ : ℝ → ℂ} {k : ℕ} {F : Spread}

lemma compact_spread (h : RowBox T τ ν) (h₁ : Cut k A w₁) (h₂ : Cut k A w₂)
    (hψ : Continuous ψ) (p t a : ℝ) : CompactSpread (spread T τ ν w₁ w₂ ψ p t a) := by
  constructor
  · have hu := (h₁.jet 0).smooth.continuous
    have hv := (h₂.jet 0).smooth.continuous
    have hw := wave_continuous
    have hd := (apodize_smooth 0).continuous
    have hm := (margin_smooth 0).continuous
    have hi := safeInv_continuous
    unfold spread rowReal smoothKernel safeRatio safePhase
    fun_prop
  intro u μ x H v w hx
  have hv : apodize v ≠ 0 := by intro hv; simp [spread,hv] at hx
  have hw : margin w ≠ 0 := by intro hw; simp [spread,hw] at hx
  refine ⟨?_,apodize_support hv,margin_support hw⟩
  by_contra! hn
  apply hx
  rw [spread,rowReal,sum_eq_zero (fun i hi => by rw [h.off h₂ hn hi,mul_zero,zero_mul]),
    mul_zero,zero_mul]


lemma fee_mul (k : ℕ) {P Q : ℝ → ℝ} (hp : Fee P) (hq : Fee Q) :
    Fee (fun a => 2^k*P a*Q a) :=
  (((fee_const (show (1:ℝ) ≤ 2 by norm_num)).pow k).mul hp).mul hq

lemma fee_chain (k : ℕ) {P Q : ℝ → ℝ} (hp : Fee P) (hq : Fee Q) :
    Fee (fun a => k.factorial*P a*(Q a)^k) :=
  ((fee_factorial k).mul hp).mul (hq.pow k)

lemma jet_average {C L y : ℝ} (ht : 0 < T)
    {s : Finset ℤ} (hs : (s.card:ℝ) ≤ L * T) {f : ℤ → ℝ → ℂ}
    (hc : 0 ≤ C) (h : ∀ i ∈ s, Jet k (f i) y C) :
    Jet k (fun z => (T:ℂ)⁻¹ * ∑ i ∈ s, f i z) y (L*C) := by
  have hb : ‖(T:ℂ)⁻¹‖ ≤ T⁻¹ := by
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
  apply ((jet_sum s (w := fun _ => C) h).const_mul hb).raise
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hc
  rwa [inv_mul_le_iff₀ ht,mul_comm T]

def RowFee (k : ℕ) (C : ℝ → ℝ) :=
  ∀ {T τ ν A : ℝ} {w₁ w₂ : ℝ → ℂ}, RowBox T τ ν → Cut k A w₁ → Cut k A w₂ → 1 ≤ A →
    ∀ {y : ℝ} {u x : ℝ → ℝ}, Jet k u y A → Jet k x y A →
      Jet k (fun z => rowReal T τ ν w₁ w₂ (u z) (x z)) y (C A)

theorem row_fee (k : ℕ) : ∃ C, Fee C ∧ RowFee k C := by
  obtain ⟨D,hD,hD'⟩ := jet_wave k
  have h₁ := fee_const (show (1:ℝ) ≤ 2 by norm_num)
  have h₂ := (fee_const (show (1:ℝ) ≤ 4 by norm_num)).add
    ((fee_const (le_refl (1:ℝ))).mul fee_id)
  have h₃ := fee_id.mul (fee_chain k fee_id h₂)
  have h₄ := fee_chain k (fee_const hD) (h₁.mul fee_id)
  refine ⟨_,(fee_const (show (1:ℝ) ≤ 6 by norm_num)).mul (fee_mul k h₃ h₄),?_⟩
  intro T τ ν A w₁ w₂ h ha hb hA y u x hu hx
  have ht := h.pos
  have hc : ((band (2*T)).card:ℝ) ≤ 6*T := by
    linarith [card_band (R := 2*T) (by positivity),h.length]
  apply jet_average ht hc (by positivity)
  intro i hi
  have hi' := (mem_band (by positivity)).mp hi
  have hv : |(i:ℝ)/T| ≤ 2 := by rwa [abs_div,abs_of_pos ht,div_le_iff₀ ht]
  have h₅ : ‖τ*(i/T)‖ ≤ 4 := by
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul h.left hv (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have h₆ : ‖ν‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (by linarith [h.right] : 0 ≤ ν)]
    exact h.upper
  have h₇ : ‖-(i:ℝ)/T‖ ≤ 2 := by rwa [Real.norm_eq_abs,neg_div,abs_neg]
  have hz := (jet_const k y h₅).sub (hx.const_mul h₆)
  exact (((hb.jet _).comp hz (h₂.one hA)).const_mul (ha.jet (i/T)).value).mul
    ((hD' _).comp (hu.const_mul h₇) ((h₁.mul fee_id).one hA))

def SpreadFee (k : ℕ) (C : ℝ → ℝ) :=
  ∀ {T τ ν p t a A : ℝ} {w₁ w₂ ψ : ℝ → ℂ}, RowBox T τ ν → Cut k A w₁ → Cut k A w₂ →
    (∀ y, Jet k ψ y A) → 1 ≤ A → |p| ≤ A → |t| ≤ A → |a| ≤ A →
    SpreadJet k (spread T τ ν w₁ w₂ ψ p t a) A (C A)

theorem spread_fee (k : ℕ) : ∃ C, Fee C ∧ SpreadFee k C := by
  obtain ⟨C,hC,hrow⟩ := row_fee k
  obtain ⟨P,hP,hkern⟩ := fee_kernel k
  obtain ⟨U,hU,hu'⟩ := jet_apodize k
  obtain ⟨V,hV,hv'⟩ := jet_margin k
  have hm := fee_mul k (fee_chain k (fee_const hU) fee_id)
    (fee_chain k (fee_const hV) fee_id)
  have hs := fee_id.add (fee_product k)
  refine ⟨_,fee_mul k hC (fee_mul k hm (hP.compose hs)),?_⟩
  intro T τ ν p t a A w₁ w₂ ψ h h₁ h₂ hψ hA hp ht ha y u μ x H v w h₃ h₄ h₅ h₆ h₇ h₈
  have hc : A ≤ A + 2^k*A*A := le_add_of_nonneg_right (by positivity)
  have c (b : ℝ) (hb : |b| ≤ A) := (jet_const k y (a := b) hb).raise hc
  have hjet := hkern (hs.one hA) (fun z => (hψ z).raise hc)
    (h₆.raise hc) (c p hp) (c t ht) (h₇.raise hc) (h₈.raise hc)
    (c a ha) ((h₄.mul h₅).raise (le_add_of_nonneg_left (by positivity)))
  exact (hrow h h₁ h₂ hA h₃ h₅).mul ((((hu' _).comp h₇ hA).mul ((hv' _).comp h₈ hA)).mul hjet)


lemma CompactSpread.off (h : CompactSpread F) (u μ H v w : ℝ) {x : ℝ} (hx : 16 < |x|) :
    spreadAt F u μ H v w x = 0 :=
  not_ne_iff.mp fun hn => hx.not_ge (h.edge u μ x H v w hn).1

lemma CompactSpread.vertical (h : CompactSpread F) {u μ H v w x : ℝ}
    (hf : spreadAt F u μ H v w x ≠ 0) :
    v ∈ Set.Icc 1 2 ∧ w ∈ Set.Icc (1/16) 200 := (h.edge u μ x H v w hf).2

lemma CompactSpread.lateral (h : CompactSpread F) {u μ H v w y : ℝ}
    (hf : lateral B (spreadAt F u μ H v w) y ≠ 0) :
    v ∈ Set.Icc 1 2 ∧ w ∈ Set.Icc (1/16) 200 := by
  obtain ⟨n,_,hn⟩ := exists_ne_zero_of_sum_ne_zero hf
  exact h.vertical (left_ne_zero_of_mul hn)

lemma CompactSpread.lobe (h : CompactSpread F) {u μ H v w z : ℝ}
    (hf : spreadLobe F B W u μ z H v w ≠ 0) :
    v ∈ Set.Icc 1 2 ∧ w ∈ Set.Icc (1/16) 200 := by
  rw [spreadLobe,Projective.lobe] at hf
  exact h.lateral (right_ne_zero_of_mul (div_ne_zero_iff.mp hf).1)

lemma CompactSpread.distance (hb : 0 < B) (hw : 0 < W) {u μ H v w z : ℝ}
    (hm : 1 ≤ μ) (hf : spreadLobe F B W u μ z H v w ≠ 0) :
    |z| ≤ 4*W := by
  have hh := lobe_small hb hw (spreadAt F u μ H v w) (z := μ*z) hf
  rw [abs_mul,abs_of_pos (zero_lt_one.trans_le hm)] at hh
  exact (le_mul_of_one_le_left (abs_nonneg _) hm).trans hh

lemma SpreadJet.slice (h : SpreadJet k F A D) (hf : CompactSpread F)
    (hA : 16 ≤ A) {u μ H v w : ℝ} (hu : |u| ≤ A) (hμ : |μ| ≤ A) (hH : |H| ≤ A)
    (hv : |v| ≤ A) (hw : |w| ≤ A) (z : ℝ) :
    Jet k (spreadAt F u μ H v w) z D := by
  have h₀ : 1 ≤ A := by linarith
  have ht (x) (hx : |x| ≤ A) : Jet k (spreadAt F u μ H v w) x D :=
    h (jet_const k x hu) (jet_const k x hμ) (jet_id k hx h₀)
      (jet_const k x hH) (jet_const k x hv) (jet_const k x hw)
  rcases le_or_gt |z| A with hz|hz
  · exact ht z hz
  have he : (fun _ => (0:ℂ)) =ᶠ[nhds z] spreadAt F u μ H v w := by
    filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds hz)] with y hy
    exact (hf.off u μ H v w (hA.trans_lt hy)).symm
  have hx := ht 0 (by rw [abs_zero];linarith)
  exact (jet_const k z (by rw [norm_zero];exact hx.cost : ‖(0:ℂ)‖ ≤ D)).congr hx.smooth he

lemma SpreadJet.error (h : SpreadJet k F A D) (hf : CompactSpread F)
    (hA : 200 ≤ A) (hb : 0 < B) (hw : 0 < W)
    {u μ H v w : ℝ} (hu : |u| ≤ A) (hμ : |μ| ≤ A) (hH : |H| ≤ A)
    (y : ℝ) (hd : 0 ≤ D) :
    ‖lateral B (spreadAt F u μ H v w) y - B *
      (∑' t : ℤ, lobe B W (spreadAt F u μ H v w) (B*(y-t)))‖ ≤ lateralLoss k B D W := by
  rw [lobe_sum hb]
  by_cases hx : lateral B (spreadAt F u μ H v w) y = 0
  · rw [hx,mul_zero,sub_self,norm_zero]
    unfold lateralLoss; positivity
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := hf.lateral hx
  exact lateral_error hb hw (h.slice hf (by linarith) hu hμ hH
    (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_le.mpr ⟨by linarith,by linarith⟩))
    (fun _ hz => hf.off _ _ _ _ _ hz) y


def LobeJet (k : ℕ) (F : Spread) (B W A D : ℝ) :=
  ∀ {y : ℝ} {u μ z H v w : ℝ → ℝ}, Jet k u y A → Jet k μ y A → Jet k z y A →
    Jet k H y A → Jet k v y A → Jet k w y A →
    Jet k (fun t => spreadLobe F B W (u t) (μ t) (z t) (H t) (v t) (w t)) y D

lemma lobe_scale (hB : 1/8 ≤ B) (hW : 1 ≤ W) :
    ‖(windowLength B W)⁻¹‖ ≤ 8 := by
  have hd : 1/8 ≤ windowLength B W := le_min hB (by linarith)
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (by linarith : 0 ≤ windowLength B W)),
    ← one_div,div_le_iff₀ (by linarith : 0 < windowLength B W)]
  linarith

lemma spreadLobe_eq (F : Spread) (B W u μ z H v w : ℝ) :
    spreadLobe F B W u μ z H v w =
      cap (μ*z*(windowLength B W)⁻¹) *
        ((B:ℂ)⁻¹ * ∑ n ∈ band (16*B),
          F u μ (n/B) H v w * wave ((-(n:ℝ)/B)*(μ*z))) := by
  have he (n : ℤ) : -(n:ℝ)*(μ*z/B) = (-(n:ℝ)/B)*(μ*z) := by ring
  simp only [spreadLobe,lobe,lateral,spreadAt,he]
  rw [div_eq_mul_inv,div_eq_mul_inv]
  ring

lemma band_sixteen (hB : 1/8 ≤ B) : ((band (16*B)).card:ℝ) ≤ 40 * B := by
  have hb : 0 < B := by linarith
  linarith [card_band (R := 16*B) (by positivity)]

lemma band_ratio {n : ℤ} (hb : 0 < B) (hn : n ∈ band (16*B)) : |(n:ℝ)/B| ≤ 16 := by
  rw [abs_div,abs_of_pos hb,div_le_iff₀ hb]
  exact (mem_band (by positivity)).mp hn

theorem lobe_fee (k : ℕ) {P : ℝ → ℝ} (hp : Fee P) :
    ∃ C, Fee C ∧ ∀ {B W A F}, 1/8 ≤ B → 1 ≤ W → 16 ≤ A →
      SpreadJet k F A (P A) → LobeJet k F B W A (C A) := by
  obtain ⟨D,hD,hD'⟩ := jet_wave k
  obtain ⟨E,hE,hE'⟩ := jet_cap k
  have h₁ := (fee_const (show (1:ℝ) ≤ 16 by norm_num)).mul (fee_product k)
  have h₂ := (fee_product k).mul (fee_const (show (1:ℝ) ≤ 8 by norm_num))
  have h₃ := fee_mul k hp (fee_chain k (fee_const hD) h₁)
  have h₄ := fee_chain k (fee_const hE) h₂
  have h₅ := (fee_const (show (1:ℝ) ≤ 40 by norm_num)).mul h₃
  refine ⟨_,fee_mul k h₄ h₅,?_⟩
  intro B W A F hB hW hA h y u μ z H v w hu hμ hz hH hv hw
  have h₀ : 1 ≤ A := by linarith
  have hδ := hμ.mul hz
  have hcap := (hE' _).comp (hδ.mul_const (lobe_scale hB hW)) (h₂.one h₀)
  have hb : 0 < B := by linarith
  simp_rw [spreadLobe_eq]
  apply hcap.mul
  apply jet_average hb (band_sixteen hB) (zero_le_one.trans (h₃.one h₀))
  intro n hn
  have hm := band_ratio hb hn
  have hh : ‖-(n:ℝ)/B‖ ≤ 16 := by rwa [Real.norm_eq_abs,neg_div,abs_neg]
  have ht := h hu hμ (jet_const k y (a := (n:ℝ)/B) (hm.trans hA)) hH hv hw
  exact ht.mul ((hD' _).comp (hδ.const_mul hh) (h₁.one h₀))


lemma CompactSpread.cont_lobe (h : CompactSpread F) (B W : ℝ) :
    Continuous (fun t : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
      spreadLobe F B W t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2) := by
  obtain ⟨_,_,hh⟩ := jet_cap 0
  have hc := (hh 0).smooth.continuous
  have he := wave_continuous
  simp only [spreadLobe_eq]
  apply Continuous.mul (by fun_prop)
  apply Continuous.mul continuous_const
  apply continuous_finsetSum
  intro n _
  apply Continuous.mul _ (by fun_prop)
  exact h.cont.comp (f := fun t : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
    (t.1,t.2.1,(n:ℝ)/B,t.2.2.2.1,t.2.2.2.2.1,t.2.2.2.2.2)) (by fun_prop)

lemma CompactSpread.lobe_bound (h : CompactSpread F) (B W : ℝ)
    {μ : ℝ} (hm : 1 ≤ μ) (hb : 0 < B) (hw : 0 < W) (u : ℝ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ z H v w, H ∈ Set.Icc 1 3 →
      ‖spreadLobe F B W u μ z H v w‖ ≤ M := by
  let I : Set (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) := Set.Icc (u,μ,-(4*W),1,1,(1/16:ℝ)) (u,μ,4*W,3,2,(200:ℝ))
  obtain ⟨C,hC⟩ := (show IsCompact I from isCompact_Icc).exists_bound_of_continuousOn
    (h.cont_lobe B W).continuousOn
  refine ⟨max 1 C,le_max_left _ _,fun z H v w hH => ?_⟩
  by_cases hz : spreadLobe F B W u μ z H v w = 0
  · rw [hz,norm_zero]; exact le_max_of_le_left zero_le_one
  have h₀ := abs_le.mp (CompactSpread.distance hb hw hm hz)
  have h₁ := h.lobe hz
  exact le_max_of_le_right (hC (u,μ,z,H,v,w)
    ⟨⟨le_rfl,le_rfl,h₀.1,hH.1,h₁.1.1,h₁.2.1⟩,⟨le_rfl,le_rfl,h₀.2,hH.2,h₁.1.2,h₁.2.2⟩⟩)

end
end AdjacentPair.Projective

end FileOrbitSpread

section FileOrbitBeam

namespace AdjacentPair.Projective

open Finset Filter
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


open MeasureTheory

variable {f : Signal} {r s B M C : ℝ}

lemma SupportAt.compact (h : SupportAt f r B M) (hC : 0 ≤ C)
    (ht : ∀ x, f x ≠ 0 → |horiz x| ≤ C) : Seed f := by
  have hr := h.scale
  have hb := h.width
  have hm := h.amp
  have h₁ : 0 ≤ r*B := by positivity
  have h₂ : 0 ≤ B^2/r := by positivity
  have h₃ := mul_nonneg hC h₁
  refine ⟨h.meas,1+M+r*B+B^2/r+C*(r*B),by linarith,?_⟩
  intro x hx
  have hi := h.pos hx
  obtain ⟨ha,hb',hl,hu,hd,hh⟩ := h.bound x hx
  have hv : |x.1 1| ≤ r*B := by rwa [abs_of_pos hi]
  have hw : |x.2 0 - x.1 0 * x.2 1 / x.1 1| ≤ B^2/r := by
    rw [abs_sub_comm,div_sub' hi.ne',← area,abs_div,abs_of_pos hi,
      abs_of_pos (zero_lt_one.trans_le ha)]
    apply (show area x / x.1 1 ≤ B / (r/B) by gcongr).trans
    exact le_of_eq (by field_simp)
  have h₀ : |x.1 0| ≤ C*(r*B) := by
    have hz := mul_le_mul (ht x hx) hv (abs_nonneg _) hC
    rwa [← abs_mul,horiz,div_mul_cancel₀ _ hi.ne'] at hz
  have ht' : |x.1 0 * x.2 1 / x.1 1| ≤ C*(r*B) := by
    rw [mul_div_right_comm,abs_mul]
    exact mul_le_mul (ht x hx) hd (abs_nonneg _) hC
  have hc := (abs_sub_abs_le_abs_sub (x.2 0) (x.1 0*x.2 1/x.1 1)).trans hw
  refine ⟨ha, ?_,by linarith⟩
  intro i
  fin_cases i <;> constructor <;> simp only [Fin.zero_eta,Fin.mk_one] <;> linarith

def beam (F : Spread) (s B W u μ a : ℝ) : Signal :=
  fun x => if area x ∈ Set.Icc 1 3 then
    spreadLobe F B W u μ (s^2*(horiz x - a)) (area x) (x.1 1/s) (x.2 1/s) else 0

def beamAt (F : Spread) (s B W u μ : ℝ) (q m : ℕ) (p : ℕ × ℕ) : Signal :=
  beam F s B W u μ (p.2 / (denomin q m p.1:ℝ))

def beams (F : Spread) (s B W u μ : ℝ) (q m : ℕ) (a : ℤ) : Signal :=
  ∑ p ∈ reduced q m a, beamAt F s B W u μ q m p

def fan (F : Spread) (s B u μ : ℝ) (q m : ℕ) (a : ℤ) : Signal :=
  fun x => if area x ∈ Set.Icc 1 3 then
    lateral B (spreadAt F u μ (area x) (x.1 1/s) (x.2 1/s)) (m*horiz x - a/(q:ℝ)) else 0

variable {F : Spread} {W u μ c : ℝ} {q m : ℕ} {a : ℤ} {x : Space}

lemma beam_area (hx : beam F s B W u μ c x ≠ 0) : area x ∈ Set.Icc 1 3 :=
  by by_contra h; simp only [beam,h,ite_false,ne_eq,not_true_eq_false] at hx

lemma CompactSpread.beam_back (h : CompactSpread F) (hx : beam F s B W u μ c x ≠ 0) :
    Back (area x) (x.1 1/s) (x.2 1/s) := by
  have ha := beam_area hx
  rw [beam,ite_eq_left ha] at hx
  exact ⟨ha,h.lobe hx⟩


lemma back_support (hs : 0 < s) (hm : 0 ≤ M) (hf : Measurable f)
    (h : ∀ x, f x ≠ 0 → Back (area x) (x.1 1/s) (x.2 1/s) ∧ ‖f x‖ ≤ M) :
    SupportAt f s 200 M := by
  refine ⟨hs,by norm_num,hm,hf,?_⟩
  intro x hx
  obtain ⟨⟨ha,hv,hw⟩,ht⟩ := h x hx
  have h₀ := (one_le_div hs).mp hv.1
  have h₁ := (div_le_iff₀ hs).mp hv.2
  have h₂ := (le_div_iff₀ hs).mp hw.1
  have h₃ := (div_le_iff₀ hs).mp hw.2
  exact ⟨ha.1,by linarith [ha.2],by linarith,by linarith,
    abs_le.mpr ⟨by linarith,by linarith⟩,ht⟩

lemma beam_distance (hb : 0 < B) (hw : 0 < W) (hm : 1 ≤ μ)
    (hx : beam F s B W u μ c x ≠ 0) : |s^2*(horiz x - c)| ≤ 4*W := by
  have ha := beam_area hx
  rw [beam,ite_eq_left ha] at hx
  exact CompactSpread.distance hb hw hm hx

lemma CompactSpread.beam_seed (h : CompactSpread F) (hs : 0 < s)
    (hb : 0 < B) (hw : 0 < W) (hm : 1 ≤ μ) (u c : ℝ) : Seed (beam F s B W u μ c) := by
  obtain ⟨M,hM,hM'⟩ := h.lobe_bound B W hm hb hw u
  have ht : SupportAt (beam F s B W u μ c) s 200 M := by
    apply back_support hs (by linarith)
    · apply Measurable.ite _ _ measurable_const
      · exact measurableSet_Icc.preimage (by unfold area; fun_prop)
      exact (h.cont_lobe B W).measurable.comp
        (f := fun x : Space => (u,μ,s^2*(horiz x-c),area x,x.1 1/s,x.2 1/s))
        (by unfold horiz area;fun_prop)
    intro x hx
    refine ⟨h.beam_back hx,?_⟩
    have ha := beam_area hx
    rw [beam,ite_eq_left ha]
    exact hM' _ _ _ _ ha
  apply ht.compact (C := 4*W/s^2+|c|) (by positivity)
  intro x hx
  have he := beam_distance hb hw hm hx
  rw [abs_mul,abs_of_pos (by positivity : 0 < s^2),mul_comm,
    ← le_div_iff₀ (by positivity : 0 < s^2)] at he
  linarith [abs_sub_abs_le_abs_sub (horiz x) c]

lemma CompactSpread.beams_seed (h : CompactSpread F) (hs : 0 < s)
    (hb : 0 < B) (hw : 0 < W) (hm : 1 ≤ μ) (u : ℝ) (q m : ℕ) (a : ℤ) :
    Seed (beams F s B W u μ q m a) := seed_sum _ fun _ _ => h.beam_seed hs hb hw hm u _

lemma period_finset {α : Type*} (V : Finset α) {f : α → Signal}
    (hs : ∀ i ∈ V, Seed (f i)) (x : Space) :
    period (∑ i ∈ V, f i) x = ∑ i ∈ V, period (f i) x := by
  simp only [period,periodAt,Finset.sum_apply]
  exact Summable.tsum_finsetSum (fun i hi => period_sum (hs i hi) x)

lemma period_smul (z : ℂ) (f : Signal) (x : Space) :
    period (z • f) x = z * period f x := by
  simp only [period,periodAt,Pi.smul_apply,smul_eq_mul,tsum_mul_left]


lemma lobe_summable (hb : 0 < B) (hw : 0 < W) (f : ℝ → ℂ) (y : ℝ) :
    Summable (fun t : ℤ => lobe B W f (B*(y-t))) := by
  refine summable_of_ne_finset_zero (s := Long.band (|y|+4*W/B)) ?_
  intro t ht
  by_contra hn
  apply ht
  have hz := lobe_small hb hw f (z := B*(y-t)) hn
  rw [abs_mul,abs_of_pos hb,mul_comm,← le_div_iff₀ hb,abs_sub_comm] at hz
  rw [Long.mem_band (by positivity)]
  linarith [abs_sub_abs_le_abs_sub (t:ℝ) y]

lemma beam_at_move (hq : 0 < q) (hm : μ*s^2 = m*B) (hx : 0 < x.1 1)
    (ha : area x ∈ Set.Icc 1 3) {p : ℕ × ℕ} (hp : p ∈ reduced q m a) (j : ℤ) :
    beamAt F s B W u μ q m p (act (move j) x) =
      lobe B W (spreadAt F u μ (area x) (x.1 1/s) (x.2 1/s))
        (B*(m*horiz x - a/(q:ℝ) - enumerate q m a p j)) := by
  rw [beamAt,beam,area_act,ite_eq_left ha,horiz_move hx,
    (move_bottom _ _).1,(move_bottom _ _).2,spreadLobe,← mul_assoc,hm,
    enumerate_real hq hp]
  rw [mul_comm (m:ℝ) B,mul_assoc]

lemma CompactSpread.period_beams (h : CompactSpread F)
    (hs : 0 < s) (hb : 0 < B) (hw : 0 < W) (hμ : 1 ≤ μ)
    (hq : 0 < q) (hm : 0 < m) (ha : Int.gcd a q = 1) (ht : μ*s^2 = m*B)
    (hx : 0 < x.1 1) (hH : area x ∈ Set.Icc 1 3) (u : ℝ) :
    period (beams F s B W u μ q m a) x =
      ∑' t : ℤ, Projective.lobe B W (spreadAt F u μ (area x) (x.1 1/s) (x.2 1/s))
        (B*(m*horiz x - a/(q:ℝ) - t)) := by
  have hz (p : ℕ × ℕ) (_ : p ∈ reduced q m a) : Seed (beamAt F s B W u μ q m p) :=
    h.beam_seed hs hb hw hμ u _
  rw [beams, period_finset _ hz, enumerate_sum hq hm ha (lobe_summable hb hw _ _)]
  apply sum_congr rfl
  intro p hp
  apply tsum_congr
  intro j
  simp only [mul_one,beam_at_move hq ht hx hH hp]


lemma period_measurable (hf : Seed f) : Measurable (period f) := by
  apply Measurable.tsum (f := fun j : ℤ => fun x => f (act (move (j*1)) x))
  exact fun j => (hf.comp _).meas

lemma period_ne (hx : period f x ≠ 0) : ∃ j : ℤ, f (act (move j) x) ≠ 0 := by
  by_contra! hn
  simp only [period,periodAt,mul_one,hn,tsum_zero,ne_eq,not_true_eq_false] at hx

lemma period_periodic (f : Signal) : Periodic (period f) := by
  intro j x
  have h := (Equiv.addRight j).tsum_eq (fun t : ℤ => f (act (move t) x))
  simp only [period,periodAt,mul_one,← act_mul,← move_add]
  simpa only [Equiv.coe_addRight,Int.cast_add] using h

lemma CompactSpread.fan_back (h : CompactSpread F)
    (hx : fan F s B u μ q m a x ≠ 0) : Back (area x) (x.1 1/s) (x.2 1/s) := by
  rw [fan] at hx
  split at hx
  next ha => exact ⟨ha,h.lateral hx⟩
  contradiction

lemma CompactSpread.beams_back (h : CompactSpread F)
    (hx : period (beams F s B W u μ q m a) x ≠ 0) :
    Back (area x) (x.1 1/s) (x.2 1/s) := by
  obtain ⟨j,hj⟩ := period_ne hx
  rw [beams,Finset.sum_apply] at hj
  obtain ⟨p,_,hp⟩ := exists_ne_zero_of_sum_ne_zero hj
  have ht := h.beam_back (by exact hp : beam F s B W u μ
    (p.2 / (denomin q m p.1:ℝ)) (act (move j) x) ≠ 0)
  rwa [area_act,(move_bottom _ _).1,(move_bottom _ _).2] at ht

lemma CompactSpread.fan_meas (h : CompactSpread F) (s B u μ : ℝ) (q m : ℕ) (a : ℤ) :
    Measurable (fan F s B u μ q m a) := by
  apply Measurable.ite _ _ measurable_const
  · exact measurableSet_Icc.preimage (by unfold area;fun_prop)
  unfold Projective.lateral
  apply Finset.measurable_sum
  intro n _
  exact (h.cont.measurable.comp
    (f := fun x : Space => (u,μ,(n:ℝ)/B,area x,x.1 1/s,x.2 1/s)) (by unfold area;fun_prop)).mul
    (wave_continuous.measurable.comp (by unfold horiz;fun_prop))

lemma CompactSpread.fan_periodic (h : CompactSpread F) (hs : 0 < s)
    (B u μ : ℝ) (q m : ℕ) (a : ℤ) :
    Periodic (fan F s B u μ q m a) := by
  intro j x
  by_cases hx : 0 < x.1 1
  · have he : m*horiz (act (move j) x) - a/(q:ℝ) =
        m*horiz x - a/(q:ℝ) - ↑(-(m:ℤ)*j : ℤ) := by
      rw [horiz_move hx]
      push_cast
      ring
    simp only [fan,area_act,(move_bottom _ _).1,(move_bottom _ _).2,he,lateral_period]
  have ho (y : Space) (hy : ¬0 < y.1 1) : fan F s B u μ q m a y = 0 := by
    by_contra hn
    exact hy (hs.trans_le ((one_le_div hs).mp (h.fan_back hn).2.1.1))
  rw [ho _ hx,ho _ (by rwa [(move_bottom _ _).1])]


def beamError (F : Spread) (s B W u μ : ℝ) (q m : ℕ) (a : ℤ) : Signal :=
  fan F s B u μ q m a - (B:ℂ) • period (beams F s B W u μ q m a)

lemma CompactSpread.error_periodic (h : CompactSpread F) (hs : 0 < s)
    (B W u μ : ℝ) (q m : ℕ) (a : ℤ) :
    Periodic (beamError F s B W u μ q m a) := by
  intro j x
  simp only [beamError,Pi.sub_apply,Pi.smul_apply,h.fan_periodic hs B u μ q m a j x,
    period_periodic _ _ _]

variable {k : ℕ} {A D : ℝ}

lemma SpreadJet.beam_error (hj : SpreadJet k F A D) (hf : CompactSpread F)
    (hA : 200 ≤ A) (hD : 0 ≤ D) (hs : 0 < s) (hb : 0 < B) (hw : 0 < W)
    (hu : |u| ≤ A) (hμ : 1 ≤ μ) (hμ' : μ ≤ A)
    (hq : 0 < q) (hm : 0 < m) (ha : Int.gcd a q = 1) (ht : μ*s^2 = m*B) :
    SupportAt (beamError F s B W u μ q m a) s 200 (lateralLoss k B D W) := by
  apply back_support hs (by unfold lateralLoss; positivity)
  · exact (hf.fan_meas _ _ _ _ _ _ _).sub
      (measurable_const.smul (period_measurable (hf.beams_seed hs hb hw hμ u q m a)))
  intro x hx
  have hh : Back (area x) (x.1 1/s) (x.2 1/s) := by
    by_cases hg : fan F s B u μ q m a x = 0
    · apply hf.beams_back (B := B) (W := W) (u := u) (μ := μ) (q := q) (m := m) (a := a)
      intro hn
      simp only [beamError,Pi.sub_apply,Pi.smul_apply,hg,hn,smul_zero,sub_zero,
        ne_eq,not_true_eq_false] at hx
    exact hf.fan_back hg
  refine ⟨hh,?_⟩
  have hp := hs.trans_le ((one_le_div hs).mp hh.2.1.1)
  rw [beamError,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,fan,ite_eq_left hh.1,
    hf.period_beams hs hb hw hμ hq hm ha ht hp hh.1]
  exact hj.error hf hA hb hw hu (abs_le.mpr ⟨by linarith,hμ'⟩)
    (abs_le.mpr ⟨by linarith [hh.1.1],by linarith [hh.1.2]⟩) _ hD


theorem fold_fan {g : Signal} (hg : Seed g)
    (hp : period g = fan F s B u μ q m a) (hf : CompactSpread F)
    (hs : 0 < s) (hb : 0 < B) (hw : 0 < W) (hμ : 1 ≤ μ)
    (he : SupportAt (beamError F s B W u μ q m a) s 200 M) (l : ℕ) :
    fold l g = (B:ℂ) • fold l (beams F s B W u μ q m a) +
      fold l (trim (beamError F s B W u μ q m a)) := by
  have hv := hf.beams_seed hs hb hw hμ u q m a
  have hu := he.trimmed.seed (trim_narrow _)
  rw [← fold_smul,← fold_add _ (hv.smul _) hu]
  apply fold_by_period l hg ((hv.smul _).add hu)
  rw [hp,period_add (hv.smul _) hu,he.period (hf.error_periodic hs _ _ _ _ _ _ _)]
  funext x
  rw [Pi.add_apply,period_smul,beamError,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  abel

end
end AdjacentPair.Projective

end FileOrbitBeam

section FileOrbitCluster

namespace AdjacentPair.Projective

open Finset Filter
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


variable {F : Spread} {s B W u μ c : ℝ} {q m b S D : ℕ} {a : ℤ}

lemma CompactSpread.beam_pull (h : CompactSpread F) (hs : 0 < s)
    (B W u μ c : ℝ) :
    beam F s B W u μ c = pull (move (-c)) (beam F s B W u μ 0) := by
  funext x
  by_cases hx : 0 < x.1 1
  · simp only [beam,pull,area_act,horiz_move hx,(move_bottom _ _).1,
      (move_bottom _ _).2, neg_zero, add_zero, sub_eq_add_neg]
  have hn (y : Space) (hy : y.1 1 = x.1 1) (t : ℝ) : beam F s B W u μ t y = 0 := by
    by_contra h'
    apply hx
    rw [← hy]
    exact hs.trans_le ((one_le_div hs).mp (h.beam_back h').2.1.1)
  exact (hn _ rfl c).trans (hn _ (move_bottom _ _).1 0).symm

lemma CompactSpread.beams_group (h : CompactSpread F) (hs : 0 < s)
    (B W u μ : ℝ) (q m : ℕ) (a : ℤ) :
    beams F s B W u μ q m a =
      ∑ b ∈ m.divisors, spreadGroup q m b a (beam F s B W u μ 0) := by
  rw [beams,sum_reduced]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  exact fun _ _ => h.beam_pull hs _ _ _ _ _

lemma Seed.spread_group {f : Signal} (hf : Seed f) (q m b : ℕ) (a : ℤ) :
    Seed (spreadGroup q m b a f) :=
  seed_sum _ fun _ _ => hf.pull _

lemma Seed.shifted_group {f : Signal} (hf : Seed f) (q l : ℕ) (u v : ℤ) :
    Seed (shiftedGroup q l u v f) :=
  seed_sum _ fun _ _ => hf.pull _


lemma shiftAt_unit {v d : ℕ} {k : ℤ} [NeZero q] (hv : v.Coprime q)
    (hd : d.Coprime q) (hk : Int.gcd k q = 1) : Int.gcd (shiftAt q v d k) q = 1 := by
  have ht : IsUnit ((v:ZMod q)⁻¹) := isUnit_of_dvd_one
    ⟨_,(ZMod.inv_mul_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr hv)).symm⟩
  rw [← Int.isCoprime_iff_gcd_eq_one,shiftAt]
  apply ((Int.isCoprime_iff_gcd_eq_one.mpr hk).mul_left hd.isCoprime).mul_left
  rw [modInverse,Nat.isCoprime_iff_coprime,← ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val]
  exact ht

lemma dual_shift {v z d : ℕ} [NeZero q] (hv : v.Coprime q) (he : D*z = v)
    (b l : ℕ) (k : ℤ) :
    dualResidues q l (D*shiftAt q v d k) b = dualResidues q l (k*d) (b*(z:ℤ)) := by
  apply dual_scale (hv.coprime_dvd_left (show z ∣ v by rw [← he]; exact dvd_mul_left _ _))
  have ht := (row_congruence hv d (d:ℤ) v).mpr (by rw [sub_self];exact dvd_zero _)
  convert dvd_mul_of_dvd_right ht k using 1
  unfold shiftAt
  rw [← he,Nat.cast_mul]
  ring


def swungGroup (q l : ℕ) (u v : ℤ) (D : ℕ) (f : Signal) :=
  shiftedGroup q l u v (pull (swing (lengthAt D (q*l))) f)

theorem Pivot.switch {v z d : ℕ} [NeZero q] {A : Node} {f : Signal}
    (h : Pivot D S A) (hd : D ∣ S) (hs : S ∣ D * denomin q m b)
    (hD : D ≠ 0) (hn : denomin q m b ≠ 0) (hc : D.Coprime (denomin q m b))
    (hv : v.Coprime q) (he : D*z = v) (hf : Seed f) (k : ℤ) :
    fold S (pull A (spreadGroup q m b (shiftAt q v d k) f)) =
      fold S (swungGroup q (m/b) (k*d) (b*(z:ℤ)) D f) := by
  rw [h.spread_group hd hs hD hn hc hf,swungGroup,shiftedGroup,dual_shift hv he]
  rfl
end
end AdjacentPair.Projective

end FileOrbitCluster
