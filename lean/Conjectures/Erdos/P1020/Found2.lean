import Conjectures.Erdos.P1020.Found1

-- SPDX-License-Identifier: Apache-2.0
/- Adapted from Rasmus Hjulskov, erdos-1020-lean, for v4.36.
   Files combined, proof steps updated, certificate storage revised.
   Attribution and notices in this proof's entry file. -/
-- Checker.Inputs
section
open Finset
noncomputable section
namespace Checker
namespace Par
variable {P : Par} {t₁ t₂ : ℂ} {p q : TM} {f g x y : ℝ}
theorem enc_nat (T : Torus t₁ t₂) (n : ℕ) : P.Enc t₁ t₂ (P.nat n) n := by
  simpa [nat] using enc_const (P := P) T false n 1
theorem beq_true {a b : ℕ} (h : a = b) : Nat.beq a b = true := by subst h; exact Nat.beq_refl a
theorem beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false :=
  Bool.eq_false_iff.2 fun h' => h (Nat.eq_of_beq_eq_true h')
theorem Enc.of_eq (h : P.Enc t₁ t₂ p f) (e : f = g) : P.Enc t₁ t₂ p g := e ▸ h
theorem enc_nil (T : Torus t₁ t₂) : P.Enc t₁ t₂ (P.nat 0) 0 := by simpa using enc_nat (P := P) T 0
theorem enc_one (T : Torus t₁ t₂) : P.Enc t₁ t₂ (P.nat 1) 1 := by simpa using enc_nat (P := P) T 1
theorem Enc.sub (h : P.Enc t₁ t₂ p f) (h' : P.Enc t₁ t₂ q g) : P.Enc t₁ t₂ (Par.sub p q) (f - g) := by
  have := h.add (h'.smul true 1)
  rw [show f - g = f + (sgn true 1 : ℤ) * g by simp; ring]; exact this
theorem Enc.scale (h : P.Enc t₁ t₂ p f) (k : ℕ) : P.Enc t₁ t₂ (TM.smul false k p) (k * f) := by
  simpa using h.smul false k
theorem enc_prod (H : P.Good) (T : Torus t₁ t₂) {a : ℕ → TM} {b : ℕ → ℝ}
    (h : ∀ i, P.Enc t₁ t₂ (a i) (b i)) (n : ℕ) : P.Enc t₁ t₂ (P.prod a n) (∏ i ∈ range n, b i) := by
  induction n with
  | zero => exact (enc_one T).of_eq (by simp)
  | succ n ih => rw [prod_range_succ]; exact ih.mul H T (h n)
theorem enc_sum (T : Torus t₁ t₂) {a : ℕ → TM} {b : ℕ → ℝ} (h : ∀ i, P.Enc t₁ t₂ (a i) (b i)) (n : ℕ) :
    P.Enc t₁ t₂ (P.sum a n) (∑ i ∈ range n, b i) := by
  induction n with
  | zero => exact (enc_nil T).of_eq (by simp)
  | succ n ih => rw [sum_range_succ]; exact ih.add (h n)
theorem Enc.pow (H : P.Good) (T : Torus t₁ t₂) (h : P.Enc t₁ t₂ p f) (n : ℕ) :
    P.Enc t₁ t₂ (P.pow p n) (f ^ n) :=
  (enc_prod H T (fun _ => h) n).of_eq (by simp)
theorem Enc.err (T : Torus t₁ t₂) (h : P.Enc t₁ t₂ p f) (n : ℕ) {d : ℕ} (hd : 0 < d)
    (h' : |g - f| ≤ n / d) : P.Enc t₁ t₂ (P.err n d p) g :=
  holds_err T h n hd (by rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs])
theorem enc_massM (H : P.Good) (T : Torus t₁ t₂) {r : ℕ} (hy : P.Enc t₁ t₂ q (1 / r)) (m : ℕ) :
    P.Enc t₁ t₂ (P.massM q m) (mass m r) := by
  refine ((enc_prod H T (fun i => (enc_nat T m).sub (hy.scale i)) m).mul H T
    ((enc_prod H T (fun i => (enc_nat T (m + 1)).sub (hy.scale (i + 1))) m).inv H T)).of_eq ?_
  rw [mass, prod_div_distrib, div_eq_mul_inv]
  push_cast; rfl
theorem enc_massR (H : P.Good) (T : Torus t₁ t₂) (hx : P.Enc t₁ t₂ p x) (hy : P.Enc t₁ t₂ q y) (n : ℕ) :
    ∃ a b, (∀ k, P.massR p q n k = k a b) ∧
      P.Enc t₁ t₂ a ((∏ i ∈ range n, (1 - y + (i + 1 : ℕ) * (x * y))) *
        (∏ i ∈ range n, (1 + (i + 1 : ℕ) * (x * y)))⁻¹) ∧ P.Enc t₁ t₂ b (ratio x y n) := by
  have hxy := hx.mul H T hy
  have h1 : P.Enc t₁ t₂ (P.nat 1) 1 := enc_one T
  have hf := fun i : ℕ => (h1.sub hy).add (hxy.scale (i + 1))
  have hg := fun i : ℕ => h1.add (hxy.scale (i + 1))
  refine ⟨_, _, fun k => rfl, (enc_prod H T hf n).mul H T ((enc_prod H T hg n).inv H T), ?_⟩
  induction n with
  | zero => exact (enc_nil T).of_eq rfl
  | succ n ih =>
    exact ih.add ((((hxy.mul H T hy).scale (n + 1)).mul H T (((hf n).mul H T ((hg n).sub hx)).inv H T)).mul H T
      (h1.add (hx.mul H T ih)))
theorem binom_eq (n k : ℕ) : binom n k = n.choose k := by
  induction k with
  | zero => simp [binom]
  | succ k ih =>
    change binom n k * (n - k) / (k + 1) = _
    rw [ih, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos k)]
def avgs (n : ℕ) (y : ℝ) : ℕ → List ℝ
  | 0 => [avg n y 0]
  | j + 1 => avg n y (j + 1) :: avgs n y j
def tailV (y : ℝ) (N : ℕ) : List ℝ → ℕ → ℝ
  | [], _ => 0
  | g :: l, k => (N.choose (k + 1) : ℝ) * (y ^ k * g) + tailV y N l (k + 1)
theorem enc_tail (H : P.Good) (T : Torus t₁ t₂) (hy : P.Enc t₁ t₂ q y) (N : ℕ) {l : List TM}
    {l' : List ℝ} (hl : List.Forall₂ (P.Enc t₁ t₂) l l') :
    ∀ k, P.Enc t₁ t₂ (P.tail q N l k) (tailV y N l' k) := by
  induction hl with
  | nil => intro k; exact (enc_nil T).of_eq rfl
  | @cons a b l l' hg _ ih =>
    intro k
    exact ((((hy.pow H T k).mul H T hg).scale (binom N (k + 1))).add (ih (k + 1))).of_eq (by
      rw [binom_eq]; rfl)
theorem tailV_eq (n : ℕ) (y : ℝ) (j : ℕ) : ∀ k N : ℕ, N = k + 1 + j →
    tailV y N (avgs n y j) k = ∑ h ∈ range (j + 1), (N.choose h : ℝ) * (y ^ (N - 1 - h) * avg n y h) := by
  induction j with
  | zero =>
    rintro k N rfl
    simp [tailV, avgs]
  | succ j ih =>
    rintro k N rfl
    rw [avgs, tailV, ih (k + 1) _ (by ring), sum_range_succ _ (j + 1), add_comm]
    have h₁ : (k + 1 + (j + 1)).choose (k + 1) = (k + 1 + (j + 1)).choose (j + 1) :=
      Nat.choose_symm_of_eq_add (by ring)
    rw [h₁, show k + 1 + (j + 1) - 1 - (j + 1) = k by omega]
theorem enc_powers (H : P.Good) (T : Torus t₁ t₂) {n : ℕ} (hyn : y = 1 / (n + 1 : ℕ))
    (hy : P.Enc t₁ t₂ q y) (j : ℕ) : List.Forall₂ (P.Enc t₁ t₂) (P.powers q j) (avgs n y j) := by
  have h1 : P.Enc t₁ t₂ (P.nat 1) 1 := enc_one T
  induction j with
  | zero => exact .cons (h1.of_eq (avg_zero hyn).symm) .nil
  | succ j ih =>
    refine .cons ?_ ih
    refine ((enc_const T false 1 (j + 2)).mul H T (h1.sub (enc_tail H T hy (j + 2) ih 1))).of_eq ?_
    rw [avg_succ hyn, tailV_eq n y j 1 (j + 2) (by ring)]
    simp
theorem enc_last {l : List TM} {a : ℝ} {l' : List ℝ} (h : List.Forall₂ (P.Enc t₁ t₂) l (a :: l')) :
    P.Enc t₁ t₂ (last l) a := by
  cases h with
  | cons h _ => exact h
theorem enc_geom (H : P.Good) (T : Torus t₁ t₂) (h : P.Enc t₁ t₂ p f) (j : ℕ) :
    P.Enc t₁ t₂ (P.geom p j) (∑ i ∈ range j, f ^ i) := by
  have h1 : P.Enc t₁ t₂ (P.nat 1) 1 := enc_one T
  induction j with
  | zero => exact (enc_nil T).of_eq (by simp)
  | succ j ih => exact (h1.add (h.mul H T ih)).of_eq (by rw [geom_sum_succ, add_comm])
theorem enc_slope (H : P.Good) (T : Torus t₁ t₂) (hy0 : y ≠ 0) (hy1 : 1 - y ≠ 0)
    (h : P.Enc t₁ t₂ p (1 - y)⁻¹) (j : ℕ) : P.Enc t₁ t₂ (P.slope p j) (((1 - y)⁻¹ ^ j - 1) / y) := by
  have h1 : P.Enc t₁ t₂ (P.nat 1) 1 := enc_one T
  induction j with
  | zero => exact (enc_nil T).of_eq (by simp)
  | succ j ih =>
    refine ((h1.add ih).mul H T h).of_eq ?_
    rw [pow_succ]
    generalize (1 - y)⁻¹ ^ j = a
    field_simp; ring
theorem enc_coeff (H : P.Good) (T : Torus t₁ t₂) {n : ℕ} (hyn : y = 1 / (n + 1 : ℕ)) (hy1 : 1 - y ≠ 0)
    (hy : P.Enc t₁ t₂ q y) (hv : P.Enc t₁ t₂ p (1 - y)⁻¹) (j : ℕ) :
    P.Enc t₁ t₂ (P.coeff q p j) (coef n y j) := by
  have hy0 : y ≠ 0 := by rw [hyn]; positivity
  refine ((enc_const T _ 1 (j + 1)).mul H T ((enc_last (enc_powers H T hyn hy (j + 1))).mul H T
    (enc_slope H T hy0 hy1 hv (j + 1)))).of_eq ?_
  rw [coef]
  congr 1
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · rw [show Nat.beq (Nat.mod j 2) 1 = false by rw [show Nat.mod j 2 = 0 from h]; rfl,
      Even.neg_one_pow (Nat.even_iff.2 h)]; simp
  · rw [show Nat.beq (Nat.mod j 2) 1 = true by rw [show Nat.mod j 2 = 1 from h]; rfl,
      Odd.neg_one_pow (Nat.odd_iff.2 h)]; simp
theorem fact_eq (n : ℕ) : expo.fact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ← ih]; rfl
theorem expo_reindex (f : ℝ) (n i k : ℕ) :
    (sgn false 1 : ℤ) / (expo.fact (Nat.add i k) : ℝ) +
      f * (∑ j ∈ range n, f ^ j / (i + 1 + j + k).factorial) =
        ∑ j ∈ range (n + 1), f ^ j / (i + j + k).factorial := by
  rw [sum_range_succ', mul_sum, add_comm, fact_eq]
  apply congrArg₂ (· + ·)
  · refine sum_congr rfl fun j _ => ?_
    rw [show i + 1 + j + k = i + (j + 1) + k by ring, pow_succ]
    ring
  · simp

def expoBody (P : Par) (p : TM) (k : ℕ) : ℕ → ℕ → TM :=
  Nat.rec (motive := fun _ => ℕ → TM) (fun _ => P.nat 0)
    (fun _ r i => TM.add (P.const false 1 (expo.fact (Nat.add i k))) (P.mul p (r (Nat.succ i))))

theorem expoBody_succ (n i k : ℕ) :
    P.expoBody p k (n + 1) i =
    TM.add (P.const false 1 (expo.fact (Nat.add i k))) (P.mul p (P.expoBody p k n (i + 1))) := rfl

theorem expoBody_bound (H : P.Good) (T : Torus t₁ t₂) (h : P.Enc t₁ t₂ p f) (k n : ℕ) :
    ∀ i : ℕ, P.Enc t₁ t₂ (P.expoBody p k n i)
      (∑ j ∈ range n, f ^ j / (i + j + k).factorial) := by
  induction n with
  | zero =>
    intro i
    rw [sum_range_zero]
    exact enc_nil T
  | succ n ih =>
    intro i
    rw [expoBody_succ]
    exact ((enc_const T false 1 (expo.fact (Nat.add i k))).add
      (h.mul H T (ih (i + 1)))).of_eq (expo_reindex f n i k)

theorem enc_expoAux (H : P.Good) (T : Torus t₁ t₂) (h : P.Enc t₁ t₂ p f) (k N : ℕ)
    (hg : |g - ∑ j ∈ range N, f ^ j / (j + k).factorial| ≤ 1 / 10 ^ 17) :
    P.Enc t₁ t₂ (P.err 1 (Nat.pow 10 17) (P.expoBody p k N 0)) g := by
  refine (expoBody_bound H T h k N 0).err T 1 (d := Nat.pow 10 17) (by decide) ?_
  simpa only [zero_add, Nat.pow_eq, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using hg

theorem exposeExpo (k : ℕ) :
    P.expo k p = P.err 1 (Nat.pow 10 17) (P.expoBody p k 20 0) := rfl

theorem enc_expo (H : P.Good) (T : Torus t₁ t₂) (h : P.Enc t₁ t₂ p f) (k : ℕ)
    (hg : |g - ∑ j ∈ range 20, f ^ j / (j + k).factorial| ≤ 1 / 10 ^ 17) :
    P.Enc t₁ t₂ (P.expo k p) g := by
  rw [exposeExpo]
  exact enc_expoAux H T h k 20 hg
theorem exp_bound₀ (hf : |f| ≤ 1) :
    |Real.exp f - ∑ j ∈ range 20, f ^ j / (j + 0).factorial| ≤ 1 / 10 ^ 17 := by
  refine (Real.exp_bound hf (n := 20) (by norm_num)).trans ?_
  have : |f| ^ 20 ≤ 1 := pow_le_one₀ (abs_nonneg f) hf
  calc _ ≤ (1 : ℝ) * ((Nat.succ 20 : ℕ) / ((Nat.factorial 20 : ℕ) * (20 : ℕ))) := by gcongr
    _ ≤ _ := by norm_num [Nat.factorial]
def expq (z : ℝ) : ℝ := if z = 0 then 1 else (Real.exp z - 1) / z
theorem exp_bound₁ (hf : |f| ≤ 1) :
    |expq f - ∑ j ∈ range 20, f ^ j / (j + 1).factorial| ≤ 1 / 10 ^ 17 := by
  rw [expq]
  split_ifs with h0
  · rw [h0, sum_range_succ']; simp
  have h := Real.exp_bound hf (n := 21) (by norm_num)
  rw [sum_range_succ'] at h
  have hs : ∑ j ∈ range 20, f ^ (j + 1) / ((j + 1).factorial : ℝ) =
      f * ∑ j ∈ range 20, f ^ j / (j + 1).factorial := by
    rw [mul_sum]; exact sum_congr rfl fun j _ => by rw [pow_succ]; ring
  rw [hs] at h
  have hf0 : 0 < |f| := abs_pos.2 h0
  rw [show (Real.exp f - 1) / f - ∑ j ∈ range 20, f ^ j / (j + 1).factorial =
    (Real.exp f - (f * ∑ j ∈ range 20, f ^ j / (j + 1).factorial + 1)) / f by field_simp; ring, abs_div,
    div_le_iff₀ hf0]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h
  refine h.trans ?_
  have : |f| ^ 21 ≤ |f| := by
    calc |f| ^ 21 = |f| ^ 20 * |f| := pow_succ _ _
      _ ≤ 1 * |f| := by gcongr; exact pow_le_one₀ (abs_nonneg f) hf
      _ = |f| := one_mul _
  calc _ ≤ |f| * ((Nat.succ 21 : ℕ) / ((Nat.factorial 21 : ℕ) * (21 : ℕ))) := by gcongr
    _ ≤ |f| * (1 / 10 ^ 17) :=
        mul_le_mul_of_nonneg_left (by norm_num [Nat.factorial]) (abs_nonneg f)
    _ = _ := mul_comm _ _
end Par
end Checker
end
end

-- Checker.Final
section
open Finset
noncomputable section
namespace Checker
def Terms.value (Z : Path → ℝ) (V : Env ℝ) (l : List (Path × List Path)) : ℝ :=
  (l.map fun c => (c.2.map Z).sum * V.get 0 c.1).sum
section
variable {P : Par} {d₁ d₂ : ℕ} {t₁ t₂ : ℂ} {Z V : Env TM} {Z' V' : Env ℝ}
theorem isSq_zero : IsSq P.w P.D d₁ d₂ t₁ t₂ TM.zero 0 := by
  simpa [IsSq, TM.zero] using Rep.zero
theorem IsSq.add {t t' : TM} {r r' : ℝ} (h : IsSq P.w P.D d₁ d₂ t₁ t₂ t r)
    (h' : IsSq P.w P.D d₁ d₂ t₁ t₂ t' r') : IsSq P.w P.D d₁ d₂ t₁ t₂ (TM.add t t') (r + r') := by
  obtain ⟨g, X, M, e⟩ := t
  obtain ⟨g', X', M', e'⟩ := t'
  obtain ⟨g'', X'', h₁, h₂⟩ := signed_spec g g' X X' fun g X => TM.mk g X (M + M') (e + e')
  change IsSq _ _ _ _ _ _ (signed g g' X X' fun g X => TM.mk g X (M + M') (e + e')) _
  rw [h₂]
  change Rep _ _ _ _ _ _ (sgn g'' X'') (M + M') _
  rw [h₁]
  convert Rep.add h h' using 1
  push_cast; ring
theorem gather_spec (hZ : Env.Rel (IsSq P.w P.D d₁ d₂ t₁ t₂) Z Z') (l : List Path) :
    IsSq P.w P.D d₁ d₂ t₁ t₂ (gather Z l) (l.map fun p => Z'.get 0 p).sum := by
  induction l with
  | nil => exact isSq_zero
  | cons p l ih =>
    cases l with
    | nil => rw [List.map_singleton, List.sum_singleton]; exact hZ.get isSq_zero p
    | cons q l => exact (hZ.get isSq_zero p).add ih
def shift (P : Par) (d₁ d₂ : ℕ) (t₁ t₂ : ℂ) : ℂ :=
  t₁ ^ (2 * d₁) * t₂ ^ (2 * d₂) * P.unit t₁ t₂
def State (P : Par) (d₁ d₂ : ℕ) (t₁ t₂ : ℂ) (g : Bool) (X M e : ℕ) (r : ℝ) : Prop :=
  P.half ≤ M ∨ ∃ v, Rep P.w P.D t₁ t₂ (4 * d₁ + 2 * P.a) (4 * d₂ + 2 * P.b) (sgn g X) M v ∧
    ‖r * shift P d₁ d₂ t₁ t₂ - v‖ ≤ e
theorem Rep.eq_zero {w D a b : ℕ} {v : ℂ} {X : ℤ} (h : Rep w D t₁ t₂ a b X 0 v) : X = 0 ∧ v = 0 := by
  obtain ⟨ι, _, c, i, j, -, hX, hc, hv⟩ := h
  have h0 : ∀ k, c k = 0 := fun k => by
    have := (sum_eq_zero_iff_of_nonneg (fun k _ => abs_nonneg (c k))).1
      (le_antisymm hc (sum_nonneg fun _ _ => abs_nonneg _)) k (mem_univ k)
    simpa using this
  exact ⟨by simp [hX, h0], by simp [hv, h0]⟩
theorem State.step (T : Torus t₁ t₂) {g : Bool} {X M e : ℕ} {r : ℝ}
    (h : State P d₁ d₂ t₁ t₂ g X M e r) {t₀ t : TM} {z q : ℝ} (hz : IsSq P.w P.D d₁ d₂ t₁ t₂ t₀ z)
    (hq : P.Enc t₁ t₂ t q) {g' : Bool} {X' : ℕ}
    (hX : sgn g' X' = sgn g X + sgn (flip t₀.g t.g) (Nat.mul t₀.X t.X)) :
    State P d₁ d₂ t₁ t₂ g' X' (M + t₀.M * t.M) (e + t₀.M * t.e) (r + z * q) := by
  rcases h with h | ⟨v, hv, hr⟩
  · exact Or.inl (h.trans (Nat.le_add_right _ _))
  rw [sgn_flip] at hX
  have hu : ‖t₁ ^ (2 * d₁) * t₂ ^ (2 * d₂)‖ = 1 := T.norm _ _
  have hz' := hz
  rcases Nat.eq_zero_or_pos t₀.M with h0 | h0
  · rw [IsSq, h0] at hz'
    obtain ⟨h₁, h₂⟩ := Rep.eq_zero hz'
    have hz0 : z = 0 := by
      have := congrArg norm h₂
      rw [norm_mul, hu, one_mul, norm_zero, norm_eq_zero] at this
      exact_mod_cast this
    rw [h₁, zero_mul, add_zero] at hX
    refine Or.inr ⟨v, ?_, ?_⟩
    · rw [hX, h0, zero_mul, add_zero]; exact hv
    · rw [h0, hz0, zero_mul, zero_mul, add_zero, add_zero]; exact hr
  · rcases hq with hq | ⟨u, hu', hq⟩
    · exact Or.inl ((hq.trans (Nat.le_mul_of_pos_left _ h0)).trans (Nat.le_add_left _ _))
    · refine Or.inr ⟨v + t₁ ^ (2 * d₁) * t₂ ^ (2 * d₂) * z * u, ?_, ?_⟩
      · rw [hX]; exact hv.add (Rep.mul hz hu')
      · rw [show ((r + z * q : ℝ) : ℂ) * shift P d₁ d₂ t₁ t₂ - (v + t₁ ^ (2 * d₁) * t₂ ^ (2 * d₂) * z * u) =
          (r * shift P d₁ d₂ t₁ t₂ - v) + t₁ ^ (2 * d₁) * t₂ ^ (2 * d₂) * z *
            (q * P.unit t₁ t₂ - u) by rw [shift]; push_cast; ring]
        push_cast
        refine (norm_add_le _ _).trans (add_le_add hr ?_)
        rw [norm_mul]
        exact mul_le_mul (Rep.norm_le hz T.fst T.snd) hq (norm_nonneg _) (by positivity)
theorem sumUp_spec {α : Type} (T : Torus t₁ t₂) (hZ : Env.Rel (IsSq P.w P.D d₁ d₂ t₁ t₂) Z Z')
    (hV : Env.Rel (P.Enc t₁ t₂) V V') (l : List (Path × List Path)) :
    ∀ {g : Bool} {X M e : ℕ} {r : ℝ} (k : Bool → ℕ → ℕ → ℕ → α), State P d₁ d₂ t₁ t₂ g X M e r →
      ∃ g' X' M' e', sumUp Z V l g X M e k = k g' X' M' e' ∧
        State P d₁ d₂ t₁ t₂ g' X' M' e' (r + Terms.value (fun p => Z'.get 0 p) V' l) := by
  induction l with
  | nil => intro g X M e r k h; exact ⟨g, X, M, e, rfl, by simpa [Terms.value] using h⟩
  | cons c l ih =>
    intro g X M e r k h
    have h₁ := gather_spec hZ c.2
    have h₂ := hV.get Par.enc_zero c.1
    obtain ⟨g', X', h₃, h₄⟩ := signed_spec g (flip (gather Z c.2).g (V.get TM.zero c.1).g) X
      (Nat.mul (gather Z c.2).X (V.get TM.zero c.1).X) fun g X =>
        force (M + (gather Z c.2).M * (V.get TM.zero c.1).M) fun M =>
          force (e + (gather Z c.2).M * (V.get TM.zero c.1).e) fun e => sumUp Z V l g X M e k
    obtain ⟨g'', X'', M'', e'', h₅, h₆⟩ := ih k (h.step T h₁ h₂ h₃)
    refine ⟨g'', X'', M'', e'', ?_, ?_⟩
    · refine Eq.trans ?_ (h₄.trans ?_)
      · rfl
      · rw [force_eq, force_eq]; exact h₅
    · rw [Terms.value, List.map_cons, List.sum_cons, ← add_assoc]; exact h₆
def places (P : Par) (d₁ d₂ : ℕ) : ℕ := ones P.w P.D (4 * d₁ + 2 * P.a + 1) (4 * d₂ + 2 * P.b + 1)
theorem state_zero : State P d₁ d₂ t₁ t₂ false 0 0 0 0 := Or.inr ⟨0, by simpa using Rep.zero, by simp⟩
theorem norm_shift (T : Torus t₁ t₂) : ‖shift P d₁ d₂ t₁ t₂‖ = 2 ^ P.s := by
  rw [shift, norm_mul, T.norm, Par.norm_unit T, one_mul]
theorem State.total (H : P.Good) (hD : 4 * d₁ + 2 * P.a < P.D) (T : Torus t₁ t₂) {g : Bool}
    {X M e : ℕ} {r : ℝ} (h : State P d₁ d₂ t₁ t₂ g X M e r) {k : ℕ → Bool}
    (hk : total P.w (places P d₁ d₂) g X M e k = true) :
    ∃ d : ℕ, k d = true ∧ |r| * 2 ^ P.s ≤ d ∧ d = size P.w (places P d₁ d₂) g X + e ∧ M < P.half := by
  rw [Checker.total, sel_blt] at hk
  split_ifs at hk with hM
  rw [force_eq] at hk
  refine ⟨_, hk, ?_, rfl, hM⟩
  obtain ⟨v, hv, hr⟩ := h.resolve_left (not_le.2 hM)
  have h₁ := (hv.size (by have := H.w; omega) hD hM).norm_le T.fst T.snd
  rw [← norm_shift (P := P) (d₁ := d₁) (d₂ := d₂) T, ← Real.norm_eq_abs, ← Complex.norm_real, ← norm_mul]
  calc _ = ‖(r * shift P d₁ d₂ t₁ t₂ - v) + v‖ := by rw [sub_add_cancel]
    _ ≤ e + size P.w (places P d₁ d₂) g X := (norm_add_le _ _).trans (add_le_add hr h₁)
    _ = ((size P.w (places P d₁ d₂) g X + e : ℕ) : ℝ) := by push_cast; ring
def rest_value (Z : Path → ℝ) (V : Env ℝ) : List Mon → (ℕ → ℝ) → ℝ
  | [], _ => 0
  | m :: l, μ => μ 0 * Terms.value Z V m.terms + rest_value Z V l fun i => μ (i + 1)
theorem rest_spec (H : P.Good) (hD : 4 * d₁ + 2 * P.a < P.D) (T : Torus t₁ t₂)
    (hZ : Env.Rel (IsSq P.w P.D d₁ d₂ t₁ t₂) Z Z') (hV : Env.Rel (P.Enc t₁ t₂) V V') {unit : ℕ}
    (l : List Mon) : ∀ {n : ℕ} {k : ℕ → Bool} {μ : ℕ → ℝ},
      (∀ i, ∀ h : i < l.length, |μ i| * unit ≤ l[i].bound) →
      rest Z V P.w (places P d₁ d₂) l n k = true →
      ∃ n', k n' = true ∧
        (n : ℝ) + rest_value (fun p => Z'.get 0 p) V' l μ * (2 ^ P.s * unit) ≤ n' := by
  induction l with
  | nil => intro n k μ _ h; exact ⟨n, h, by simp [rest_value]⟩
  | cons m l ih =>
    intro n k μ hμ h
    change sumUp Z V m.terms false 0 0 0 (fun g X M e => total P.w (places P d₁ d₂) g X M e fun d =>
      force (n + m.bound * d) fun n => rest Z V P.w (places P d₁ d₂) l n k) = true at h
    obtain ⟨g, X, M, e, h₁, h₂⟩ := sumUp_spec T hZ hV m.terms (fun g X M e =>
      total P.w (places P d₁ d₂) g X M e fun d =>
        force (n + m.bound * d) fun n => rest Z V P.w (places P d₁ d₂) l n k) state_zero
    rw [h₁] at h
    obtain ⟨d, h₃, h₄, -, -⟩ := h₂.total H hD T h
    rw [force_eq] at h₃
    obtain ⟨n', h₅, h₆⟩ := ih (μ := fun i => μ (i + 1))
      (fun i hi => by
        have := hμ (i + 1) (by simpa using hi)
        rwa [List.getElem_cons_succ] at this) h₃
    refine ⟨n', h₅, le_trans ?_ h₆⟩
    rw [rest_value]
    rw [zero_add] at h₄
    have h₇ : |μ 0| * unit ≤ m.bound := hμ 0 (by simp)
    generalize Terms.value (fun p => Z'.get 0 p) V' m.terms = r at h₄ ⊢
    have h₈ : μ 0 * r * (2 ^ P.s * unit) ≤ m.bound * d := by
      calc _ ≤ |μ 0 * r| * (2 ^ P.s * unit) := by gcongr; exact le_abs_self _
        _ = (|μ 0| * unit) * (|r| * 2 ^ P.s) := by rw [abs_mul]; ring
        _ ≤ _ := by gcongr
    push_cast
    linarith
theorem num_mod {w : ℕ} {u : ℕ → ℕ} {N : ℕ} (hu : ∀ n, u n < 2 ^ w) : num w u (N + 1) % 2 ^ w = u 0 := by
  rw [num, sum_range_succ', mul_zero, pow_zero, mul_one, Nat.add_mod, Nat.mod_eq_of_lt (hu 0)]
  have : (∑ i ∈ range N, u (i + 1) * 2 ^ (w * (i + 1))) % 2 ^ w = 0 := by
    refine Nat.mod_eq_zero_of_dvd (dvd_sum fun i _ => ?_)
    rw [mul_add, mul_one, pow_add, ← mul_assoc]; exact Nat.dvd_mul_left _ _
  rw [this, zero_add, Nat.mod_eq_of_lt (hu 0)]
def center (P : Par) (d₁ d₂ : ℕ) : ℕ := 2 * d₁ + P.a + P.D * (2 * d₂ + P.b)
theorem State.neg (H : P.Good) (hD : 4 * d₁ + 2 * P.a < P.D) (T : Torus t₁ t₂) {g : Bool}
    {X M e : ℕ} {r : ℝ} (h : State P d₁ d₂ t₁ t₂ g X M e r) (hM : M < P.half) {n unit : ℕ}
    (hn : unit * (size P.w (places P d₁ d₂) g X + e +
      2 * ((shiftBy (places P d₁ d₂ <<< (P.w - 1)) g X >>> (P.w * center P d₁ d₂)) % 2 ^ P.w)) + n <
        unit * 2 ^ P.w) :
    r * (2 ^ P.s * unit) + n < 0 := by
  have hw : 0 < P.w := by have := H.w; omega
  have hD0 : 0 < P.D := by omega
  obtain ⟨v, hv, hr⟩ := h.resolve_left (not_le.2 hM)
  obtain ⟨c, hc, hX, hcM, hcd, hv'⟩ := hv.small hw hD hM
  have hsize := Rep.size_eq hw hD hM hc hX hcM
  set N := P.D * (4 * d₂ + 2 * P.b + 1) with hN
  set j := center P d₁ d₂ with hj
  have hjN : j < N := by
    have h₁ : P.D * (2 * d₂ + P.b) + P.D ≤ N := by
      rw [hN, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    rw [hj, center]; omega
  have hmod : j % P.D = 2 * d₁ + P.a := by
    rw [hj, center, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hdiv : j / P.D = 2 * d₂ + P.b := by
    rw [hj, center, Nat.add_mul_div_left _ _ hD0, Nat.div_eq_of_lt (by omega), zero_add]
  have hbox : box P.D (4 * d₁ + 2 * P.a + 1) (4 * d₂ + 2 * P.b + 1) j = 1 := by
    rw [box, hmod, hdiv, ite_eq_left ⟨by omega, by omega⟩]
  have hdig : (((shiftBy (places P d₁ d₂ <<< (P.w - 1)) g X >>> (P.w * j)) % 2 ^ P.w : ℕ) : ℤ) =
      c j + 2 ^ (P.w - 1) := by
    obtain ⟨N', hN'⟩ := Nat.exists_eq_add_of_lt hjN
    rw [places, ones_eq hw hD hD0 le_rfl, hc.shiftBy hX, hN', add_assoc j N' 1,
      shiftRight_num hc.digit_lt, num_mod (fun n => hc.digit_lt _), hc.digit, add_zero, hbox]
    simp
  have hs : (2 : ℤ) ^ P.w = 2 * 2 ^ (P.w - 1) := by rw [← pow_succ', Nat.sub_add_cancel hw]
  have hsplit : ∑ n ∈ range N, |c n| = |c j| + ∑ n ∈ (range N).erase j, |c n| :=
    (add_sum_erase _ _ (mem_range.2 hjN)).symm
  have hterm : Rep.term P.D t₁ t₂ j * 2 ^ P.s = shift P d₁ d₂ t₁ t₂ := by
    rw [Rep.term, hmod, hdiv, shift, Par.unit, pow_add, pow_add]; ring
  have hr' : r * 2 ^ P.s ≤ c j + (∑ n ∈ (range N).erase j, |c n| : ℤ) + e := by
    have h₁ : ‖((r * 2 ^ P.s - c j : ℝ) : ℂ) * Rep.term P.D t₁ t₂ j‖ ≤
        (∑ n ∈ (range N).erase j, |c n| : ℤ) + e := by
      rw [show ((r * 2 ^ P.s - c j : ℝ) : ℂ) * Rep.term P.D t₁ t₂ j =
        (∑ n ∈ (range N).erase j, (c n : ℂ) * Rep.term P.D t₁ t₂ n) +
          (r * shift P d₁ d₂ t₁ t₂ - v) by
        rw [hv', ← add_sum_erase _ _ (mem_range.2 hjN), ← hterm]; push_cast; ring]
      refine (norm_add_le _ _).trans (add_le_add ?_ hr)
      refine (norm_sum_le _ _).trans ?_
      push_cast
      refine sum_le_sum fun n _ => ?_
      rw [norm_mul, Rep.norm_term T.fst T.snd, mul_one, Complex.norm_intCast]
    rw [norm_mul, Rep.norm_term T.fst T.snd, mul_one, Complex.norm_real, Real.norm_eq_abs] at h₁
    linarith [le_abs_self (r * 2 ^ P.s - c j)]
  have hn' : (unit : ℤ) * (|c j| + ∑ n ∈ (range N).erase j, |c n| + e + 2 * (c j + 2 ^ (P.w - 1))) + n <
      unit * 2 ^ P.w := by
    rw [← hsplit, ← hsize, ← hdig]; exact_mod_cast hn
  have hu : 0 < unit := by
    rcases Nat.eq_zero_or_pos unit with rfl | h
    · simp at hn
    · exact h
  have hn₂ : (unit : ℤ) * (|c j| + ∑ n ∈ (range N).erase j, |c n| + e + 2 * c j) + n < 0 := by
    rw [hs] at hn'; linarith
  set S := ∑ n ∈ (range N).erase j, |c n| with hS
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ => abs_nonneg _
  have hcneg : c j < 0 := by
    by_contra h0
    rw [not_lt] at h0
    have : 0 ≤ (unit : ℤ) * (|c j| + S + e + 2 * c j) := by positivity
    have : (0 : ℤ) ≤ n := by positivity
    linarith
  rw [abs_of_neg hcneg] at hn₂
  have hn₃ : (unit : ℝ) * (c j + S + e) + n < 0 := by
    have : (unit : ℤ) * (c j + S + e) + n < 0 := by linarith
    exact_mod_cast this
  have : r * 2 ^ P.s * unit ≤ (c j + S + e) * unit := by gcongr
  linarith
theorem test_spec (H : P.Good) (hD : 4 * d₁ + 2 * P.a < P.D) (T : Torus t₁ t₂)
    (hZ : Env.Rel (IsSq P.w P.D d₁ d₂ t₁ t₂) Z Z') (hV : Env.Rel (P.Enc t₁ t₂) V V') {unit : ℕ}
    {l : List Mon} {one : List (Path × List Path)} {μ : ℕ → ℝ}
    (hμ : ∀ i, ∀ h : i < l.length, |μ i| * unit ≤ l[i].bound)
    (h : test Z V P.w (places P d₁ d₂) (P.w * center P d₁ d₂) unit l one = true) :
    Terms.value (fun p => Z'.get 0 p) V' one + rest_value (fun p => Z'.get 0 p) V' l μ < 0 := by
  obtain ⟨g, X, M, e, h₁, h₂⟩ := sumUp_spec T hZ hV one (fun g X M e =>
    total P.w (places P d₁ d₂) g X M e fun d =>
      force (Nat.mod (Nat.shiftRight (shiftBy (Nat.shiftLeft (places P d₁ d₂) (Nat.sub P.w 1)) g X)
        (P.w * center P d₁ d₂)) (Nat.pow 2 P.w)) fun c =>
      rest Z V P.w (places P d₁ d₂) l 0 fun n =>
      Nat.blt (Nat.add (Nat.mul unit (Nat.add d (Nat.mul 2 c))) n) (Nat.mul unit (Nat.pow 2 P.w)))
    state_zero
  rw [test, h₁] at h
  obtain ⟨d, h₃, -, hd, hM⟩ := h₂.total H hD T h
  rw [force_eq] at h₃
  obtain ⟨n, h₄, h₅⟩ := rest_spec H hD T hZ hV l hμ h₃
  rw [blt_iff, hd] at h₄
  have h₆ := h₂.neg H hD T hM h₄
  rw [zero_add] at h₆
  rw [Nat.cast_zero, zero_add] at h₅
  have : (Terms.value (fun p => Z'.get 0 p) V' one + rest_value (fun p => Z'.get 0 p) V' l μ) *
      (2 ^ P.s * unit) < 0 := by linarith
  exact neg_of_mul_neg_left this (by positivity)
end
end Checker
end
end

-- Checker.Sound
section
open Finset
noncomputable section
namespace Checker
deriving instance DecidableEq for Path
def Terms.entry (V : Env ℝ) (z : Path) (l : List (Path × List Path)) : ℝ :=
  (l.map fun c => (c.2.count z : ℝ) * V.get 0 c.1).sum
namespace Sys
variable (S : Sys)
def entry (V : Env ℝ) (μ : ℕ → ℝ) (z : Path) : ℝ :=
  Terms.entry V z S.one + ∑ i ∈ range S.mons.length, μ i * Terms.entry V z (S.mons.getD i ⟨0, []⟩).terms
def entries (V : Env ℝ) (μ : ℕ → ℝ) : List ℝ := S.shape.paths.map (S.entry V μ)
end Sys
def tri (i j : ℕ) : ℕ := max i j * (max i j + 1) / 2 + min i j
def PosSemi (n : ℕ) (l : List ℝ) : Prop :=
  ∀ c : ℕ → ℝ, 0 ≤ ∑ i ∈ range n, ∑ j ∈ range n, c i * c j * l.getD (tri i j) 0
def AllPosSemi : List ℕ → List ℝ → Prop
  | [], _ => True
  | n :: s, l => PosSemi n l ∧ AllPosSemi s (l.drop (n * (n + 1) / 2))
theorem dotV_eq (l m : List ℝ) {K : ℕ} (hl : l.length ≤ K) :
    dotV l m = ∑ k ∈ range K, l.getD k 0 * m.getD k 0 := by
  induction l generalizing m K with
  | nil => simp [dotV]
  | cons x l ih =>
    cases m with
    | nil => simp [dotV]
    | cons y m =>
      obtain ⟨K, rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by simp at hl; omega⟩
      rw [sum_range_succ', add_comm]
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      rw [← ih m (by simpa using hl)]
      simp [dotV]
theorem dotV_comm (l m : List ℝ) : dotV l m = dotV m l := by
  rw [dotV, dotV, List.zipWith_comm]; simp only [mul_comm]
def rowSum (all : List (List ℝ)) (E : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ range j, 2 * dotV (all.getD j []) (all.getD i []) * E (j * (j + 1) / 2 + i) +
    dotV (all.getD j []) (all.getD j []) * E (j * (j + 1) / 2 + j)
theorem tri_succ (j : ℕ) : (j + 1) * (j + 1 + 1) / 2 = j * (j + 1) / 2 + j + 1 := by
  have : (j + 1) * (j + 1 + 1) = j * (j + 1) + (j + 1) * 2 := by ring
  rw [this, Nat.add_mul_div_right _ _ two_pos, add_assoc]
theorem dotV_getD (l m : List ℝ) : dotV l m = ∑ k ∈ range l.length, l.getD k 0 * m.getD k 0 :=
  dotV_eq l m le_rfl
theorem squaresV_sum (rest : List ℝ) (l : List (List ℝ)) : ∀ (done : List (List ℝ)) (E : List ℝ),
    dotV (squaresV l done rest) (E.drop (done.length * (done.length + 1) / 2)) =
      ∑ j ∈ range l.length, rowSum (done ++ l) (fun i => E.getD i 0) (done.length + j) +
        dotV rest (E.drop ((done.length + l.length) * (done.length + l.length + 1) / 2)) := by
  induction l with
  | nil => intro done E; simp [squaresV]
  | cons x l ih =>
    intro done E
    have h := ih (done ++ [x]) E
    set d := done.length with hd
    rw [List.length_append, List.length_singleton, ← hd, List.append_assoc, List.singleton_append] at h
    rw [List.length_cons, sum_range_succ', add_zero, squaresV]
    have hrow : ∀ F : List ℝ, dotV (done.map (fun y => 2 * dotV x y) ++
        dotV x x :: squaresV l (done ++ [x]) rest) F =
        ∑ i ∈ range d, 2 * dotV x (done.getD i []) * F.getD i 0 + dotV x x * F.getD d 0 +
          dotV (squaresV l (done ++ [x]) rest) (F.drop (d + 1)) := by
      intro F
      rw [dotV_comm, dotV_append, dotV_comm F, List.length_map, ← hd,
        dotV_eq (K := d) _ _ (by simp [hd])]
      have h₁ : ∀ i ∈ range d, (done.map (fun y => 2 * dotV x y)).getD i 0 * F.getD i 0 =
          2 * dotV x (done.getD i []) * F.getD i 0 := fun i hi => by
        rw [mem_range, hd] at hi
        simp [List.getD, List.getElem?_eq_getElem hi]
      rw [sum_congr rfl h₁, add_assoc]
      congr 1
      rw [dotV_comm, ← List.drop_drop]
      have h₂ : F.getD d 0 = (F.drop d).getD 0 0 := by simp [List.getD, List.getElem?_drop]
      rw [h₂]
      cases F.drop d <;> simp [dotV]
    rw [hrow, List.drop_drop, show d * (d + 1) / 2 + (d + 1) = (d + 1) * (d + 1 + 1) / 2 by
      rw [tri_succ]; ring, h]
    have h₃ : ∀ i, (E.drop (d * (d + 1) / 2)).getD i 0 = E.getD (d * (d + 1) / 2 + i) 0 := fun i => by
      simp [List.getD, List.getElem?_drop]
    have h₄ : (done ++ x :: l).getD d [] = x := by
      simp [List.getD, hd]
    have h₅ : ∀ i ∈ range d, (done ++ x :: l).getD i [] = done.getD i [] := fun i hi => by
      rw [mem_range, hd] at hi
      simp [List.getD, List.getElem?_append_left hi]
    have h₆ : rowSum (done ++ x :: l) (fun i => E.getD i 0) d =
        ∑ i ∈ range d, 2 * dotV x (done.getD i []) * (E.drop (d * (d + 1) / 2)).getD i 0 +
          dotV x x * (E.drop (d * (d + 1) / 2)).getD d 0 := by
      rw [rowSum, h₄, h₃]
      congr 1
      exact sum_congr rfl fun i hi => by rw [h₅ i hi, h₃]
    rw [h₆, show d + 1 + l.length = d + (l.length + 1) by ring]
    simp only [show ∀ j, d + 1 + j = d + (j + 1) by intro j; ring]
    ring
theorem sum_rowSum (all : List (List ℝ)) (E : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ range n, rowSum all E j =
      ∑ i ∈ range n, ∑ j ∈ range n, dotV (all.getD i []) (all.getD j []) * E (tri i j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ, sum_congr rfl fun i _ => sum_range_succ _ _, sum_add_distrib,
      sum_range_succ (fun j => dotV (all.getD n []) (all.getD j []) * E (tri n j)), rowSum]
    have h₁ : ∀ i ∈ range n, dotV (all.getD i []) (all.getD n []) * E (tri i n) =
        dotV (all.getD n []) (all.getD i []) * E (n * (n + 1) / 2 + i) := fun i hi => by
      have := (mem_range.1 hi).le
      rw [dotV_comm, tri, max_eq_right this, min_eq_left this]
    have h₂ : ∀ i ∈ range n, dotV (all.getD n []) (all.getD i []) * E (tri n i) =
        dotV (all.getD n []) (all.getD i []) * E (n * (n + 1) / 2 + i) := fun i hi => by
      have := (mem_range.1 hi).le
      rw [tri, max_eq_left this, min_eq_right this]
    rw [sum_congr rfl h₁, sum_congr rfl h₂, tri, max_self, min_self]
    simp only [mul_assoc, ← mul_sum]
    ring
theorem blocksV_nonneg (blocks : List (List (List ℝ))) : ∀ E : List ℝ,
    AllPosSemi (blocks.map List.length) E → 0 ≤ dotV (blocksV blocks) E := by
  induction blocks with
  | nil => intro E _; simp [blocksV, dotV]
  | cons b bs ih =>
    intro E h
    have hs := squaresV_sum (blocksV bs) b [] E
    simp only [List.length_nil, List.nil_append, zero_add, zero_mul, Nat.zero_div, List.drop_zero] at hs
    change 0 ≤ dotV (squaresV b [] (blocksV bs)) E
    rw [hs, sum_rowSum]
    refine add_nonneg ?_ (ih _ h.2)
    obtain ⟨K, hK⟩ : ∃ K, ∀ l ∈ b, l.length ≤ K := ⟨(b.map List.length).sum, fun l hl =>
      List.le_sum_of_mem (List.mem_map_of_mem hl)⟩
    have hK' : ∀ i, (b.getD i []).length ≤ K := fun i => by
      by_cases hi : i < b.length
      · rw [List.getD, List.getElem?_eq_getElem hi]; exact hK _ (List.getElem_mem hi)
      · rw [List.getD, List.getElem?_eq_none (not_lt.1 hi)]; exact Nat.zero_le _
    have : ∑ i ∈ range b.length, ∑ j ∈ range b.length,
        dotV (b.getD i []) (b.getD j []) * E.getD (tri i j) 0 =
        ∑ k ∈ range K, ∑ i ∈ range b.length, ∑ j ∈ range b.length,
          (b.getD i []).getD k 0 * (b.getD j []).getD k 0 * E.getD (tri i j) 0 := by
      simp only [dotV_eq _ _ (hK' _), sum_mul]
      rw [sum_congr rfl fun i _ => sum_comm, sum_comm]
    rw [this]
    exact sum_nonneg fun k _ => h.1 fun i => (b.getD i []).getD k 0
theorem sum_count {Z : Path → ℝ} {s : Finset Path} (hZ : ∀ z, z ∉ s → Z z = 0) (zs : List Path) :
    (zs.map Z).sum = ∑ z ∈ s, Z z * zs.count z := by
  induction zs with
  | nil => simp
  | cons a zs ih =>
    have h : ∑ z ∈ s, Z z * (if a = z then 1 else 0) = Z a := by
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
      split_ifs with ha
      · rfl
      · exact (hZ a ha).symm
    rw [List.map_cons, List.sum_cons, ih, ← h, ← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    rw [List.count_cons, ← mul_add]
    by_cases hz : a = z <;> simp [hz, add_comm]
theorem terms_value {Z : Path → ℝ} {s : Finset Path} (hZ : ∀ z, z ∉ s → Z z = 0) (V : Env ℝ)
    (l : List (Path × List Path)) : Terms.value Z V l = ∑ z ∈ s, Z z * Terms.entry V z l := by
  induction l with
  | nil => simp [Terms.value, Terms.entry]
  | cons c l ih =>
    rw [Terms.value, List.map_cons, List.sum_cons, ← Terms.value, ih, sum_count hZ, sum_mul,
      ← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    rw [Terms.entry, Terms.entry, List.map_cons, List.sum_cons]; ring
theorem rest_value_eq {Z : Path → ℝ} {s : Finset Path} (hZ : ∀ z, z ∉ s → Z z = 0) (V : Env ℝ)
    (l : List Mon) : ∀ μ : ℕ → ℝ, rest_value Z V l μ =
      ∑ z ∈ s, Z z * ∑ i ∈ range l.length, μ i * Terms.entry V z (l.getD i ⟨0, []⟩).terms := by
  induction l with
  | nil => intro μ; simp [rest_value]
  | cons m l ih =>
    intro μ
    rw [rest_value, ih, terms_value hZ, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    rw [List.length_cons, sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring
namespace Cert
variable {C : Cert} {S : Sys}
theorem le_deg₁ {q : List ℕ} : ∀ {l : List (List ℕ)}, q ∈ l → q.length - 1 ≤
    List.rec (motive := fun _ => ℕ) 0 (fun q _ n => Nat.max (Nat.sub q.length 1) n) l
  | [], h => by simp at h
  | p :: l, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_max_left _ _
    · exact (le_deg₁ h).trans (Nat.le_max_right _ _)
theorem good_digits (h : (C.bits.all fun l => l.all fun q => Nat.ble 1 q) = true) :
    C.digits.Good C.P.w C.P.D C.deg₁ C.deg₂ := by
  intro c hc
  obtain ⟨⟨q, j⟩, hb, rfl⟩ := List.mem_map.1 hc
  obtain ⟨hj, hq⟩ := List.mem_zipIdx' hb
  have hq' : q ∈ C.bits := by rw [hq]; exact List.getElem_mem _
  refine ⟨⟨j, ?_, rfl⟩, fun e he => ?_⟩
  · change j ≤ C.bits.length - 1; omega
  · obtain ⟨⟨a, i⟩, ha, rfl⟩ := List.mem_map.1 he
    obtain ⟨hi, ha'⟩ := List.mem_zipIdx' ha
    have := List.all_eq_true.1 (List.all_eq_true.1 h q hq') a (by rw [ha']; exact List.getElem_mem _)
    refine ⟨ble_iff.1 this, i, ?_, rfl⟩
    have := le_deg₁ hq'
    change i ≤ C.deg₁
    rw [deg₁]; dsimp only at hi; omega
theorem sound_of_inputs {t₁ t₂ : ℂ} (T : Torus t₁ t₂) (h : C.check S = true) {l : List ℝ}
    (hl : List.Forall₂ (C.P.Enc t₁ t₂) (C.P.inputs C.R) l) {μ : ℕ → ℝ}
    (hμ : ∀ i, ∀ h : i < S.mons.length, |μ i| * S.unit ≤ S.mons[i].bound) :
    ¬ AllPosSemi S.sizes (S.entries (runValue S.prog (storeValue l S.ins)) μ) := by
  intro hpos
  rw [check, Bool.and_eq_true, Bool.and_eq_true, ok, Bool.and_eq_true, Bool.and_eq_true,
    Bool.and_eq_true] at h
  obtain ⟨⟨hP, -, hD, hbits⟩, hlen, h⟩ := h
  have H := Par.good hP
  rw [blt_iff] at hD
  have hD : 4 * C.deg₁ + 2 * C.P.a < C.P.D := hD
  have hw : 0 < C.P.w := by have := H.w; omega
  obtain ⟨v, hv, hs⟩ := blocks_spec T hw (by omega) C.digits (good_digits hbits) C.blocks
  have hV : Env.Rel (C.P.Enc t₁ t₂) (C.values S) (runValue S.prog (storeValue l S.ins)) :=
    Par.run_spec H T S.prog (Par.store_spec hl S.ins .nil)
  obtain ⟨E, r, h₁, h₂, -⟩ := S.shape.fill_spec hs fun Z _ =>
    test Z (C.values S) C.P.w (places C.P C.deg₁ C.deg₂) (C.P.w * center C.P C.deg₁ C.deg₂)
      S.unit S.mons S.one
  have h : test E (C.values S) C.P.w (places C.P C.deg₁ C.deg₂) (C.P.w * center C.P C.deg₁ C.deg₂)
      S.unit S.mons S.one = true := h₁.symm.trans h
  have hneg := test_spec H hD T h₂ hV hμ h
  have hZ : ∀ z, z ∉ S.shape.paths.toFinset → ((S.shape.fillV (blocksV v)).1.get 0 z) = 0 :=
    fun z hz => S.shape.get_fill _ z (by simpa using hz)
  rw [terms_value hZ, rest_value_eq hZ, ← sum_add_distrib] at hneg
  simp only [← mul_add] at hneg
  rw [List.sum_toFinset _ S.shape.nodup] at hneg
  have hneg := (S.shape.sum_fill (blocksV v)
    (S.entry (runValue S.prog (storeValue l S.ins)) μ)).symm.trans_lt hneg
  have hsz : v.map List.length = S.sizes := by
    rw [hv]
    rw [lengths, Bool.and_eq_true] at hlen
    have h₁ : C.blocks.length = S.sizes.length := Nat.eq_of_beq_eq_true hlen.1
    refine List.ext_getElem (by simpa using h₁) fun i hi hi' => ?_
    have := List.all_eq_true.1 hlen.2 (C.blocks[i]'(by simpa using hi), S.sizes[i]) (by
      rw [List.mem_iff_getElem]
      exact ⟨i, by simp at hi ⊢; omega, by simp⟩)
    simpa using Nat.eq_of_beq_eq_true this
  exact absurd (blocksV_nonneg v _ (hsz ▸ hpos)) (not_le.2 hneg)
end Cert
end Checker
end
end

-- Checker.Enclose
section
open Finset
noncomputable section
namespace Checker
structure Region.Mem (R : Region) (m r : ℕ) : Prop where
  m₁ : R.m₁ ≤ m
  m₂ : R.m₂ = 0 ∨ m ≤ R.m₂
  r₁ : R.r₁ ≤ r
  r₂ : R.r₂ = 0 ∨ r ≤ R.r₂
def Region.values (R : Region) (m r : ℕ) : List ℝ :=
  let x : ℝ := 1 / m
  let y : ℝ := 1 / r
  let E := mass m r
  let F := mass (m - 1) r
  [x, y, E, F, (1 - y) * ((F - E) / x) * ((1 - y * F) * (1 - y * E))⁻¹, R.g.1 / R.g.2, R.C.1 / R.C.2,
    if R.q = 0 then R.p * y else R.p / R.q]
theorem exists_circle {c : ℝ} (hc : |c| ≤ 1) : ∃ t : ℂ, ‖t‖ = 1 ∧ (t + t⁻¹) / 2 = c := by
  have h0 : 0 ≤ 1 - c ^ 2 := by nlinarith [abs_le.1 hc]
  have h : ‖(⟨c, √(1 - c ^ 2)⟩ : ℂ)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← Complex.normSq_eq_norm_sq, Complex.normSq_mk,
      Real.mul_self_sqrt h0]; ring
  refine ⟨_, h, ?_⟩
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, h, one_pow, inv_one, Complex.ofReal_one, mul_one,
    Complex.add_conj]
  push_cast; ring
namespace Par
variable {P : Par} {t₁ t₂ : ℂ} {p q : TM} {x y : ℝ}
theorem coord_spec {a b k : ℕ} (ha : 1 ≤ a) (h₁ : a ≤ k) (h₂ : b = 0 ∨ k ≤ b) :
    ∃ c : ℝ, |c| ≤ 1 ∧ ∀ {P : Par} {t₁ t₂ : ℂ} {v : TM}, P.Good → Torus t₁ t₂ → P.Enc t₁ t₂ v c →
      P.Enc t₁ t₂ (P.coord v a b) (1 / k) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hk : (0 : ℝ) < k := by exact_mod_cast ha.trans h₁
  have h₁' : (a : ℝ) ≤ k := by exact_mod_cast h₁
  by_cases hab : a = b
  · refine ⟨0, by simp, fun {P t₁ t₂ v} H T _ => ?_⟩
    have hk' : k = a := by omega
    rw [coord, beq_true hab, Bool.cond_true, hk']
    simpa using enc_const (P := P) T false 1 a
  by_cases hb : b = 0
  · refine ⟨2 * a / k - 1, ?_, fun {P t₁ t₂ v} H T hv => ?_⟩
    · have h₃ : 0 < 2 * a / (k : ℝ) := by positivity
      have h₄ : 2 * a / (k : ℝ) ≤ 2 := by rw [div_le_iff₀ hk]; linarith
      rw [abs_le]; constructor <;> linarith
    · rw [coord, beq_false hab, Bool.cond_false, hb, show Nat.beq 0 0 = true from rfl, Bool.cond_true]
      refine ((enc_const T false 1 (2 * a)).add ((enc_const T false 1 (2 * a)).mul H T hv)).of_eq ?_
      simp only [sgn_false]; push_cast; field_simp; ring
  · have h₂' : (k : ℝ) ≤ b := by exact_mod_cast h₂.resolve_left hb
    have hab' : (a : ℝ) < b := by exact_mod_cast lt_of_le_of_ne (h₁.trans (h₂.resolve_left hb)) hab
    have hd : (0 : ℝ) < b - a := by linarith
    have hb' : (0 : ℝ) < b := by linarith
    refine ⟨(2 * a * b / k - (a + b)) / (b - a), ?_, fun {P t₁ t₂ v} H T hv => ?_⟩
    · have h₃ : 2 * a * b / (k : ℝ) ≤ 2 * b := by rw [div_le_iff₀ hk]; nlinarith
      have h₄ : 2 * a ≤ 2 * a * b / (k : ℝ) := by rw [le_div_iff₀ hk]; nlinarith
      rw [abs_le, div_le_iff₀ hd, le_div_iff₀ hd]; constructor <;> linarith
    · rw [coord, beq_false hab, Bool.cond_false, beq_false hb, Bool.cond_false]
      refine ((enc_const T false (a + b) (2 * (a * b))).add
        ((enc_const T false (b - a) (2 * (a * b))).mul H T hv)).of_eq ?_
      simp only [sgn_false]
      rw [show ((b - a : ℕ) : ℤ) = (b : ℤ) - a from Nat.cast_sub (h₁.trans (h₂.resolve_left hb))]
      push_cast; field_simp; ring
theorem enc_logs (H : P.Good) (T : Torus t₁ t₂) {m n m₁ r₁ J : ℕ} (hm₁ : 2 ≤ m₁) (hr₁ : 2 ≤ r₁)
    (hm : m₁ ≤ m) (hn : r₁ ≤ n + 1) (hx : P.Enc t₁ t₂ p (1 / m)) (hy : P.Enc t₁ t₂ q (1 / (n + 1 : ℕ))) :
    ∃ a b, (∀ k, P.logs p q m₁ r₁ J k = k a b) ∧ P.Enc t₁ t₂ a (Real.log (mass m (n + 1))) ∧
      P.Enc t₁ t₂ b (m * (Real.log (mass (m - 1) (n + 1)) - Real.log (mass m (n + 1)))) := by
  obtain ⟨x, hxd⟩ : ∃ x : ℝ, x = 1 / m := ⟨_, rfl⟩
  obtain ⟨y, hyd⟩ : ∃ y : ℝ, y = 1 / (n + 1 : ℕ) := ⟨_, rfl⟩
  obtain ⟨u, hud⟩ : ∃ u : ℝ, u = 1 / (m - 1 : ℕ) := ⟨_, rfl⟩
  rw [← hxd] at hx
  rw [← hyd] at hy
  have hn1 : 1 ≤ n := by omega
  have hm0 : 0 < m := by omega
  have hm' : ((m - 1 : ℕ) : ℝ) = m - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm₁.trans hm
  have hx0 : 0 < x := by rw [hxd]; positivity
  have hy0 : 0 < y := by rw [hyd]; positivity
  have hu0 : 0 < u := by rw [hud, hm']; exact one_div_pos.2 (by linarith)
  have hyn : y * (n + 1) = 1 := by rw [hyd]; push_cast; field_simp
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hy1 : 1 - y ≠ 0 := by have : 1 - y = n * y := by linarith
                             rw [this]; positivity
  have hmx : (m : ℝ) * x = 1 := by rw [hxd]; field_simp
  have hx1 : 0 < 1 - x := by nlinarith
  have hux : u = x * (1 - x)⁻¹ := by
    rw [hud, hm', hxd]; have : (m : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  have hux' : u * (1 - x) = x := by rw [hux]; field_simp
  have hu : x ≤ u := by nlinarith
  have h1 : P.Enc t₁ t₂ (P.nat 1) 1 := enc_one T
  have hv := (h1.sub hy).inv H T
  have hu' := (hx.mul H T ((h1.sub hx).inv H T)).of_eq hux.symm
  have ha := fun j => enc_coeff H T hyd hy1 hy hv j
  refine ⟨_, _, fun k => rfl, ?_, ?_⟩
  · have hs := (enc_sum T (fun j => (((enc_const T false 1 ((j + 1) * (j + 2))).mul H T
      (hy.pow H T (j + 1))).add ((ha j).mul H T (hx.pow H T (j + 1))))) J).sub h1
    refine Enc.err T (Enc.err T hs 2 (g := n * Real.log (1 - y) + ∑ j ∈ range J, coef n y j * x ^ (j + 1))
      (d := r₁ ^ (J + 1)) (by positivity) ?_) 1 (d := m₁ ^ (J + 1)) (by positivity) ?_
    · rw [sum_add_distrib]
      have := log_one_sub hyd hn1 J
      calc _ = |n * Real.log (1 - y) - (∑ j ∈ range J, 1 / ((j + 1) * (j + 2) : ℕ) * y ^ (j + 1) - 1)| := by
            congr 1; simp only [sgn_false, Nat.cast_one, Int.cast_one]; ring
        _ ≤ 2 * y ^ (J + 1) := this
        _ ≤ _ := by
          rw [hyd, one_div, inv_pow, ← div_eq_mul_inv]; push_cast
          have : (r₁ : ℝ) ≤ n + 1 := by exact_mod_cast hn
          gcongr
    · rw [log_mass hm0 hn1 hxd hyd J, add_sub_cancel_left]
      refine (errX_le hyd hn1 hx0.le).trans ?_
      rw [hxd, one_div, inv_pow, ← one_div]; push_cast
      gcongr
  · have hs := enc_sum T (fun j => (ha j).mul H T ((hu'.pow H T (j + 1)).mul H T
      (enc_geom H T (h1.sub hx) (j + 1)))) J
    refine Enc.err T hs (J + 1) (d := (m₁ - 1) ^ (J + 1)) (pow_pos (by omega) _) ?_
    have hg : ∀ j : ℕ, x * (u ^ (j + 1) * ∑ i ∈ range (j + 1), (1 - x) ^ i) =
        u ^ (j + 1) - x ^ (j + 1) := fun j => by
      have := mul_neg_geom_sum (1 - x) (j + 1)
      rw [sub_sub_cancel] at this
      have hp : x ^ (j + 1) = u ^ (j + 1) * (1 - x) ^ (j + 1) := by rw [← mul_pow, hux']
      rw [hp, mul_left_comm, this]; ring
    have hsum : ∑ j ∈ range J, coef n y j * (u ^ (j + 1) * ∑ i ∈ range (j + 1), (1 - x) ^ i) =
        m * (∑ j ∈ range J, coef n y j * u ^ (j + 1) - ∑ j ∈ range J, coef n y j * x ^ (j + 1)) := by
      rw [← sum_sub_distrib, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [← mul_sub, ← hg j]
      linear_combination (-(coef n y j * (u ^ (j + 1) * ∑ i ∈ range (j + 1), (1 - x) ^ i))) * hmx
    rw [hsum, log_mass hm0 hn1 hxd hyd J, log_mass (m := m - 1) (by omega) hn1 hud hyd J,
      show ∀ a b c d e : ℝ, (m : ℝ) * (a + b + c - (a + d + e)) - m * (b - d) = m * (c - e) by
        intros; ring, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ m)]
    calc _ ≤ (m : ℝ) * ((J + 1) * u ^ J * (u - x)) := by gcongr; exact errX_sub_le hyd hn1 hx0 hu
      _ = (J + 1) * u ^ (J + 1) := by
        have : u - x = u * x := by linarith
        rw [this, pow_succ]; linear_combination ((J + 1) * u ^ J * u) * hmx
      _ ≤ _ := by
        rw [hud, one_div, inv_pow, ← div_eq_mul_inv]; push_cast
        have h₁ : (0 : ℝ) < (m₁ - 1 : ℕ) := by exact_mod_cast (by omega : 0 < m₁ - 1)
        have h₂ : ((m₁ - 1 : ℕ) : ℝ) ≤ (m - 1 : ℕ) := by exact_mod_cast (by omega : m₁ - 1 ≤ m - 1)
        gcongr
theorem enc_masses (H : P.Good) (T : Torus t₁ t₂) {R : Region} (hm₁ : 2 ≤ R.m₁) (hr₁ : 2 ≤ R.r₁)
    {m r : ℕ} (h : R.Mem m r) (hx : P.Enc t₁ t₂ p (1 / m)) (hy : P.Enc t₁ t₂ q (1 / r)) :
    P.Enc t₁ t₂ (P.masses R p q).1 (mass m r) ∧
    P.Enc t₁ t₂ (P.masses R p q).2.1 (mass (m - 1) r) ∧
    P.Enc t₁ t₂ (P.masses R p q).2.2 (m * (mass (m - 1) r - mass m r)) := by
  have hm0 : 0 < m := by have := h.m₁; omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by have := h.r₁; omega⟩
  rw [masses]
  cases hb : (Nat.beq R.m₁ R.m₂ && Nat.ble 1 R.m₁)
  swap
  · rw [Bool.and_eq_true] at hb
    have hm : m = R.m₁ := by
      have h₁ := Nat.eq_of_beq_eq_true hb.1
      have h₂ := h.m₁; have h₃ := h.m₂; omega
    have he := enc_massM H T hy m
    have hf := enc_massM H T hy (m - 1)
    rw [Bool.cond_true, ← hm]
    exact ⟨he, hf, (hf.sub he).scale m⟩
  rw [Bool.cond_false]
  cases hb' : Nat.beq R.r₁ R.r₂
  swap
  · have hn : R.r₁ = n + 1 := by
      have h₁ := Nat.eq_of_beq_eq_true hb'
      have h₂ := h.r₁; have h₃ := h.r₂; omega
    obtain ⟨a, b, h₁, h₂, h₃⟩ := enc_massR H T hx hy n
    rw [← mass_eq' hm0 rfl rfl] at h₂
    have hv := h₂.mul H T h₃
    have hR := mass_ratio (m := m) (n := n) hm0 rfl rfl
    rw [Bool.cond_true, hn]
    change P.Enc t₁ t₂ (P.massR p q n _).1 _ ∧ P.Enc t₁ t₂ (P.massR p q n _).2.1 _ ∧
      P.Enc t₁ t₂ (P.massR p q n _).2.2 _
    rw [h₁]
    refine ⟨h₂, (h₂.add (hx.mul H T hv)).of_eq ?_, hv.of_eq ?_⟩
    · rw [hR]; ring
    · rw [hR]; field_simp; ring
  · obtain ⟨a, b, h₁, h₂, h₃⟩ := enc_logs (J := R.J) H T hm₁ hr₁ h.m₁ h.r₁ hx hy
    rw [Bool.cond_false, h₁]
    have hn1 : 1 ≤ n := by have := h.r₁; omega
    have b₁ := log_mass_bounds (n := n) hm0 hn1
    have b₂ := log_mass_bounds (m := m - 1) (n := n) (by have := h.m₁; omega) hn1
    have e₁ := Real.exp_log (mass_pos m n)
    have e₂ := Real.exp_log (mass_pos (m - 1) n)
    generalize Real.log (mass m (n + 1)) = l at *
    generalize Real.log (mass (m - 1) (n + 1)) = l' at *
    rw [← e₁, ← e₂]
    have he := enc_expo H T h₂ 0 (exp_bound₀ (abs_le.2 ⟨b₁.1, b₁.2.trans zero_le_one⟩))
    have hz := (hx.mul H T h₃).of_eq (show 1 / (m : ℝ) * (m * (l' - l)) = l' - l by field_simp)
    have hq := enc_expo H T hz 1 (exp_bound₁ (abs_le.2 ⟨by linarith, by linarith⟩))
    have hv := (he.mul H T (h₃.mul H T hq)).of_eq
      (show Real.exp l * (m * (l' - l) * expq (l' - l)) = m * (Real.exp l' - Real.exp l) by
        rw [expq]
        split_ifs with h0
        · rw [h0, show l' = l by linarith]; ring
        · rw [show Real.exp l' = Real.exp l * Real.exp (l' - l) by rw [← Real.exp_add]; congr 1; ring]
          field_simp)
    refine ⟨he, (he.add (hx.mul H T hv)).of_eq ?_, hv⟩
    field_simp; ring
theorem inputs_spec (H : P.Good) {R : Region} (hR : R.ok = true) {m r : ℕ} (h : R.Mem m r) :
    ∃ t₁ t₂, Torus t₁ t₂ ∧ List.Forall₂ (P.Enc t₁ t₂) (P.inputs R) (R.values m r) := by
  rw [Region.ok, Bool.and_eq_true, ble_iff, ble_iff] at hR
  obtain ⟨c, hc, hx⟩ := coord_spec (b := R.m₂) (by omega) h.m₁ h.m₂
  obtain ⟨d, hd, hy⟩ := coord_spec (b := R.r₂) (by omega) h.r₁ h.r₂
  obtain ⟨t, ht, htc⟩ := exists_circle hc
  obtain ⟨s, hs, hsd⟩ := exists_circle hd
  have key : ∀ {t₁ t₂ : ℂ}, Torus t₁ t₂ → P.Enc t₁ t₂ (P.coord (P.var 1 P.a) R.m₁ R.m₂) (1 / m) →
      P.Enc t₁ t₂ (P.coord (bif Nat.beq R.m₁ R.m₂ then P.var 1 P.a else P.var P.D P.b) R.r₁ R.r₂)
        (1 / r) → List.Forall₂ (P.Enc t₁ t₂) (P.inputs R) (R.values m r) := by
    intro t₁ t₂ T hx hy
    obtain ⟨he, hf, hv⟩ := enc_masses H T hR.1 hR.2 h hx hy
    have h1 : P.Enc t₁ t₂ (P.nat 1) 1 := enc_one T
    refine .cons hx (.cons hy (.cons he (.cons hf (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil)))))))
    · refine (((h1.sub hy).mul H T hv).mul H T
        (((h1.sub (hy.mul H T hf)).mul H T (h1.sub (hy.mul H T he))).inv H T)).of_eq ?_
      rw [div_div_eq_mul_div, div_one, mul_comm (_ - _) (m : ℝ)]
    · simpa using enc_const (P := P) T false R.g.1 R.g.2
    · simpa using enc_const (P := P) T false R.C.1 R.C.2
    · by_cases hq : R.q = 0
      · rw [ite_eq_left hq, hq]; exact hy.scale R.p
      · rw [ite_eq_right hq, beq_false hq, Bool.cond_false]
        simpa using enc_const (P := P) T false R.p R.q
  cases hb : Nat.beq R.m₁ R.m₂
  · have T : Torus t s := ⟨ht, hs⟩
    refine ⟨t, s, T, key T (hx H T ((holds_var₁ H T).enc htc)) ?_⟩
    rw [hb, Bool.cond_false]; exact hy H T ((holds_var₂ H T).enc hsd)
  · have T : Torus s s := ⟨hs, hs⟩
    refine ⟨s, s, T, key T ?_ ?_⟩
    · 
      have := hx (v := P.const false 0 1) (P := P) H T
      have hm : m = R.m₁ := by
        have h₁ := Nat.eq_of_beq_eq_true hb
        have h₂ := h.m₁; have h₃ := h.m₂; omega
      rw [coord, hb, Bool.cond_true, hm]
      simpa using enc_const (P := P) T false 1 R.m₁
    · rw [hb, Bool.cond_true]; exact hy H T ((holds_var₁ H T).enc hsd)
end Par
theorem Cert.sound {C : Cert} {S : Sys} (h : C.check S = true) {m r : ℕ} (hmr : C.R.Mem m r)
    {μ : ℕ → ℝ} (hμ : ∀ i, ∀ h : i < S.mons.length, |μ i| * S.unit ≤ S.mons[i].bound) :
    ¬ AllPosSemi S.sizes (S.entries (runValue S.prog (storeValue (C.R.values m r) S.ins)) μ) := by
  have h' := h
  rw [check, Bool.and_eq_true, ok, Bool.and_eq_true, Bool.and_eq_true] at h'
  obtain ⟨t₁, t₂, T, hl⟩ := Par.inputs_spec (Par.good h'.1.1) h'.1.2.1 hmr
  exact sound_of_inputs T h hl hμ
end Checker
end
end

-- Checker.Cover
section
open Finset
noncomputable section
namespace Checker
structure Steps where
  steps : List (ℕ × ℕ)
  last : ℕ
namespace Steps
def value (s : Steps) (i : ℕ) : ℕ :=
  s.steps.foldr (fun p v => bif Nat.ble i p.1 then p.2 else v) s.last
def all (s : Steps) (p : ℕ → Bool) (a b : ℕ) : Bool :=
  s.steps.foldr (fun q t => (Nat.blt q.1 a || p q.2) && ((Nat.blt 0 b && Nat.ble b q.1) || t)) (p s.last)
theorem all_spec {s : Steps} {p : ℕ → Bool} {a b i : ℕ} (h : s.all p a b = true) (ha : a ≤ i)
    (hb : b = 0 ∨ i ≤ b) : p (s.value i) = true := by
  obtain ⟨l, v⟩ := s
  induction l with
  | nil => exact h
  | cons q l ih =>
    simp only [all, List.foldr_cons, Bool.and_eq_true, Bool.or_eq_true, blt_iff, ble_iff] at h
    simp only [Steps.value, List.foldr_cons]
    by_cases hi : i ≤ q.1
    · rw [ble_iff.2 hi]
      rcases h.1 with h | h
      · omega
      · exact h
    · have : Nat.ble i q.1 = false := Bool.eq_false_iff.2 (mt ble_iff.1 hi)
      rw [this]
      rcases h.2 with h | h
      · omega
      · exact ih h
end Steps
inductive Case | low | high | far
def Case.eq : Case → Case → Bool
  | low, low => true
  | high, high => true
  | far, far => true
  | _, _ => false
theorem Case.eq_iff {a b : Case} : a.eq b = true ↔ a = b := by cases a <;> cases b <;> simp [Case.eq]
structure Tile where
  K : Case
  R : Region
structure Plan where
  sys : Case → Bool → Sys
  split : ℕ × ℕ
  gaps : List (ℕ × ℕ × ℕ)
  slope : Option Steps
  tiles : List Tile
  cuts : Case → List ℕ
def quot (q : ℕ × ℕ) : ℝ := q.1 / q.2
structure Scalars where
  g : ℝ
  C : ℝ
  σ : ℝ
structure Scalars.Scale (s : Scalars) (r : ℕ) : Prop where
  nonneg : 0 ≤ s.σ
  le : s.σ ^ 2 * r ≤ 1
def inputs (m r : ℕ) (s : Scalars) : List ℝ :=
  let y := 1 / (r : ℝ)
  let E := mass m r
  let F := mass (m - 1) r
  [1 / (m : ℝ), y, E, F, (1 - y) * ((F - E) / (1 / (m : ℝ))) * ((1 - y * F) * (1 - y * E))⁻¹, s.g, s.C, s.σ]
def Feasible (S : Sys) (m r : ℕ) (s : Scalars) : Prop :=
  ∃ μ : ℕ → ℝ, (∀ i, ∀ h : i < S.mons.length, |μ i| * S.unit ≤ S.mons[i].bound) ∧
    AllPosSemi S.sizes (S.entries (runValue S.prog (storeValue (inputs m r s) S.ins)) μ)
namespace Region
variable (R : Region)
def scalars (r : ℕ) : Scalars where
  g := quot R.g
  C := quot R.C
  σ := if R.q = 0 then R.p * (1 / (r : ℝ)) else R.p / R.q
def scale : Bool :=
  bif Nat.beq R.q 0 then Nat.ble (Nat.mul R.p R.p) R.r₁
  else Nat.beq R.p 0 || (Nat.blt 0 R.r₂ && Nat.ble (Nat.mul (Nat.mul R.p R.p) R.r₂) (Nat.mul R.q R.q))
theorem scale_spec {R : Region} (h : R.scale = true) {m r : ℕ} (hmr : R.Mem m r) (hr : 0 < r) :
    (R.scalars r).Scale r := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  unfold scale at h
  cases hq : Nat.beq R.q 0
  · rw [hq, Bool.cond_false, Bool.or_eq_true, Bool.and_eq_true, blt_iff, ble_iff] at h
    have q0 : R.q ≠ 0 := fun h => by rw [h] at hq; exact absurd hq (by decide)
    have q1 : (0 : ℝ) < R.q := by exact_mod_cast Nat.pos_of_ne_zero q0
    refine ⟨?_, ?_⟩ <;> simp only [scalars, ite_eq_right q0]
    · positivity
    · have h₂ : R.p * R.p * r ≤ R.q * R.q := by
        rcases h with h | h
        · rw [Nat.eq_of_beq_eq_true h]; simp
        · have h₁ : r ≤ R.r₂ := by have := hmr.r₂; omega
          exact (Nat.mul_le_mul_left _ h₁).trans h.2
      have h₃ : (R.p : ℝ) * R.p * r ≤ R.q * R.q := by exact_mod_cast h₂
      rw [div_pow, div_mul_eq_mul_div, div_le_one (by positivity)]
      linarith only [h₃]
  · rw [hq, Bool.cond_true, ble_iff] at h
    have q0 : R.q = 0 := Nat.eq_of_beq_eq_true hq
    refine ⟨?_, ?_⟩ <;> simp only [scalars, ite_eq_left q0]
    · positivity
    · have h₂ : R.p * R.p ≤ r := le_trans h hmr.r₁
      have h₃ : (R.p : ℝ) * R.p ≤ r := by exact_mod_cast h₂
      have : ((R.p : ℝ) * (1 / r)) ^ 2 * r = R.p * R.p / r := by field_simp
      rw [this, div_le_one hr']
      exact h₃
end Region
namespace Plan
variable (D : Plan)
def Gap (m r : ℕ) (g : ℝ) : Prop :=
  0 ≤ g ∧ ∃ t ∈ D.gaps, (t.1 = 0 ∨ m ≤ t.1) ∧ t.2.1 ≤ r ∧ g ≤ t.2.2 / 1000
def Slope (r : ℕ) (C : ℝ) : Prop :=
  match D.slope with
  | none => C = 0
  | some s => 0 < C ∧ (s.value r : ℝ) / 1000 ≤ C
structure Passes (m r : ℕ) (u V : ℝ) : Prop where
  low : ∀ s : Scalars, s.Scale r → u ≤ quot D.split → D.Gap m r s.g → D.Slope r s.C →
    V ≤ 1 + 1 / s.C → Feasible (D.sys .low (m == 2)) m r s
  high : ∀ s : Scalars, s.Scale r → u ≤ quot D.split → D.Gap m r s.g → D.Slope r s.C →
    1 + 1 / s.C ≤ V → Feasible (D.sys .high (m == 2)) m r s
  far : ∀ s : Scalars, s.Scale r → quot D.split ≤ u → Feasible (D.sys .far (m == 2)) m r s
def system (t : Tile) : Sys := D.sys t.K (t.R.m₁ == 2)
def gapped (R : Region) : Bool :=
  Nat.blt 0 R.g.2 && D.gaps.any fun t => (Nat.beq t.1 0 || (Nat.blt 0 R.m₂ && Nat.ble R.m₂ t.1)) &&
    (Nat.ble t.2.1 R.r₁ && Nat.ble (Nat.mul 1000 R.g.1) (Nat.mul t.2.2 R.g.2))
def sloped (R : Region) : Bool :=
  match D.slope with
  | none => Nat.beq R.C.1 0
  | some s => Nat.blt 0 R.C.1 && (Nat.blt 0 R.C.2 &&
      s.all (fun v => Nat.ble (Nat.mul v R.C.2) (Nat.mul 1000 R.C.1)) R.r₁ R.r₂)
def limits (t : Tile) : Bool :=
  (Nat.blt 2 t.R.m₁ || (Nat.beq t.R.m₁ 2 && Nat.beq t.R.m₂ 2)) && (t.R.scale &&
    (t.K.eq .far || (D.gapped t.R && D.sloped t.R)))
def meet (a b c d : ℕ) : Bool := (Nat.beq b 0 || Nat.ble c b) && (Nat.beq d 0 || Nat.ble a d)
def ordered (s t : Tile) : Bool :=
  Nat.beq t.R.C.1 0 || !(meet s.R.m₁ s.R.m₂ t.R.m₁ t.R.m₂ && meet s.R.r₁ s.R.r₂ t.R.r₁ t.R.r₂) ||
    Nat.ble (Nat.mul s.R.C.1 t.R.C.2) (Nat.mul t.R.C.1 s.R.C.2)
def walk (l : List Region) (n : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ f c =>
    match l.find? fun R => Nat.ble R.r₁ c && (Nat.beq R.r₂ 0 || Nat.ble c R.r₂) with
    | none => false
    | some R => Nat.beq R.r₂ 0 || f (Nat.succ R.r₂)) n
def strip (a b : ℕ) (R : Region) : Bool :=
  Nat.ble R.m₁ a && (Nat.beq R.m₂ 0 || (Nat.blt 0 b && Nat.ble b R.m₂))
def strips (l : List Region) (cuts : List ℕ) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool)
    (fun a => walk (l.filter (strip a 0)) (Nat.succ l.length) 3)
    (fun b _ f a => Nat.blt a b && (Nat.blt 1 b && (walk (l.filter (strip a (Nat.pred b)))
      (Nat.succ l.length) 3 && f b))) cuts
def rects (K : Case) : List Region := (D.tiles.filter fun t => t.K.eq K).map (·.R)
def complete : Bool :=
  D.tiles.all D.limits &&
    ((D.tiles.filter fun t => t.K.eq .low).all fun s =>
      (D.tiles.filter fun t => t.K.eq .high).all fun t => ordered s t) &&
    ([.low, .high, .far] : List Case).all fun K => strips (D.rects K) (D.cuts K) 2
theorem complete_sys (sys : Case → Bool → Sys) : ({ D with sys := sys } : Plan).complete = D.complete := rfl
theorem walk_spec (l : List Region) (n : ℕ) : ∀ c, walk l n c = true → ∀ r, c ≤ r →
    ∃ R ∈ l, R.r₁ ≤ r ∧ (R.r₂ = 0 ∨ r ≤ R.r₂) := by
  induction n with
  | zero => intro c h; exact absurd h (by simp [walk])
  | succ n ih =>
    intro c h r hr
    change (match l.find? fun R => Nat.ble R.r₁ c && (Nat.beq R.r₂ 0 || Nat.ble c R.r₂) with
      | none => false
      | some R => Nat.beq R.r₂ 0 || walk l n (Nat.succ R.r₂)) = true at h
    split at h
    · exact absurd h (by simp)
    · rename_i R hR
      have hl := List.mem_of_find?_eq_some hR
      have hc := List.find?_some hR
      simp only [Bool.and_eq_true, Bool.or_eq_true, ble_iff] at hc h
      rcases h with h | h
      · exact ⟨R, hl, hc.1.trans hr, .inl (Nat.eq_of_beq_eq_true h)⟩
      · by_cases hr' : r ≤ R.r₂
        · exact ⟨R, hl, hc.1.trans hr, .inr hr'⟩
        · exact ih _ h r (by omega)
theorem strip_spec {a b : ℕ} {R : Region} (h : strip a b R = true) {m : ℕ} (ha : a ≤ m)
    (hb : b = 0 ∨ m ≤ b) : R.m₁ ≤ m ∧ (R.m₂ = 0 ∨ m ≤ R.m₂) := by
  simp only [strip, Bool.and_eq_true, Bool.or_eq_true, ble_iff, blt_iff] at h
  refine ⟨h.1.trans ha, h.2.imp Nat.eq_of_beq_eq_true fun h => ?_⟩
  omega
theorem strips_spec (l : List Region) (cuts : List ℕ) : ∀ a, strips l cuts a = true → ∀ m r,
    a ≤ m → 3 ≤ r → ∃ R ∈ l, R.Mem m r := by
  have key : ∀ {a b n m r}, walk (l.filter (strip a b)) n 3 = true → a ≤ m → (b = 0 ∨ m ≤ b) →
      3 ≤ r → ∃ R ∈ l, R.Mem m r := by
    intro a b n m r h ha hb hr
    obtain ⟨R, hR, h₁, h₂⟩ := walk_spec _ _ _ h r hr
    obtain ⟨hl, hs⟩ := List.mem_filter.1 hR
    obtain ⟨h₃, h₄⟩ := strip_spec hs ha hb
    exact ⟨R, hl, h₃, h₄, h₁, h₂⟩
  induction cuts with
  | nil =>
    intro a h m r hm hr
    change walk (l.filter (strip a 0)) (Nat.succ l.length) 3 = true at h
    exact key h hm (.inl rfl) hr
  | cons b cuts ih =>
    intro a h m r hm hr
    change (Nat.blt a b && (Nat.blt 1 b && (walk (l.filter (strip a (Nat.pred b)))
      (Nat.succ l.length) 3 && strips l cuts b))) = true at h
    simp only [Bool.and_eq_true, blt_iff] at h
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h
    by_cases hb : m < b
    · exact key h₃ hm (.inr (Nat.le_pred_of_lt hb)) hr
    · exact ih b h₄ m r (by omega) hr
theorem meet_of {a b c d i : ℕ} (h₁ : a ≤ i) (h₂ : b = 0 ∨ i ≤ b) (h₃ : c ≤ i) (h₄ : d = 0 ∨ i ≤ d) :
    meet a b c d = true := by
  simp only [meet, Bool.and_eq_true, Bool.or_eq_true, ble_iff]
  refine ⟨h₂.imp (fun h => by rw [h]; rfl) h₃.trans, h₄.imp (fun h => by rw [h]; rfl) h₁.trans⟩
variable {D}
theorem gapped_spec {R : Region} (h : D.gapped R = true) {m r : ℕ} (hmr : R.Mem m r) :
    D.Gap m r (quot R.g) := by
  simp only [gapped, Bool.and_eq_true, List.any_eq_true, Bool.or_eq_true, blt_iff, ble_iff] at h
  obtain ⟨h₀, t, ht, h₁, h₂, h₃⟩ := h
  refine ⟨by unfold quot; positivity, t, ht, h₁.imp Nat.eq_of_beq_eq_true fun h => ?_,
    h₂.trans hmr.r₁, ?_⟩
  · have := hmr.m₂; omega
  · have h₃ : (1000 : ℝ) * R.g.1 ≤ t.2.2 * R.g.2 := by exact_mod_cast h₃
    rw [quot, div_le_div_iff₀ (by exact_mod_cast h₀) (by norm_num)]
    linarith only [h₃]
theorem sloped_spec {R : Region} (h : D.sloped R = true) {m r : ℕ} (hmr : R.Mem m r) :
    D.Slope r (quot R.C) := by
  unfold sloped at h
  unfold Slope
  split at h
  · rw [quot, Nat.eq_of_beq_eq_true h]; simp
  · rename_i s hs
    simp only [Bool.and_eq_true, blt_iff] at h
    obtain ⟨h₁, h₂, h₃⟩ := h
    have := ble_iff.1 (Steps.all_spec (p := fun v => Nat.ble (Nat.mul v R.C.2) (Nat.mul 1000 R.C.1))
      h₃ hmr.r₁ hmr.r₂)
    have h₄ : (s.value r : ℝ) * R.C.2 ≤ 1000 * R.C.1 := by exact_mod_cast this
    refine ⟨div_pos (by exact_mod_cast h₁) (by exact_mod_cast h₂), ?_⟩
    rw [quot, div_le_div_iff₀ (by norm_num) (by exact_mod_cast h₂)]
    linarith only [h₄]
theorem ordered_spec {s t : Tile} (h : ordered s t = true) (hs : D.sloped s.R = true)
    (ht : D.sloped t.R = true) {m r : ℕ} (ms : s.R.Mem m r) (mt : t.R.Mem m r) :
    1 + 1 / quot t.R.C ≤ 1 + 1 / quot s.R.C := by
  rw [ordered, meet_of ms.m₁ ms.m₂ mt.m₁ mt.m₂, meet_of ms.r₁ ms.r₂ mt.r₁ mt.r₂, Bool.and_self,
    Bool.not_true, Bool.or_false, Bool.or_eq_true, ble_iff] at h
  unfold sloped at hs ht
  split at hs
  · rename_i e
    rw [e] at ht
    rw [quot, quot, Nat.eq_of_beq_eq_true hs, Nat.eq_of_beq_eq_true ht]; simp
  · rename_i e
    rw [e] at ht
    simp only [Bool.and_eq_true, blt_iff] at hs ht
    have a₁ : (0 : ℝ) < s.R.C.1 := by exact_mod_cast hs.1
    have a₂ : (0 : ℝ) < s.R.C.2 := by exact_mod_cast hs.2.1
    have b₁ : (0 : ℝ) < t.R.C.1 := by exact_mod_cast ht.1
    have b₂ : (0 : ℝ) < t.R.C.2 := by exact_mod_cast ht.2.1
    rcases h with h | h
    · have := Nat.eq_of_beq_eq_true h; omega
    have h : (s.R.C.1 : ℝ) * t.R.C.2 ≤ t.R.C.1 * s.R.C.2 := by exact_mod_cast h
    rw [quot, quot, one_div_div, one_div_div, add_le_add_iff_left, div_le_div_iff₀ b₁ a₁]
    linarith only [h]
theorem not_passes (h : D.complete = true)
    (hD : ∀ t ∈ D.tiles, ∀ m r, t.R.Mem m r → ¬ Feasible (D.system t) m r (t.R.scalars r))
    {m r : ℕ} (hm : 2 ≤ m) (hr : 3 ≤ r) (u V : ℝ) : ¬ D.Passes m r u V := by
  intro p
  simp only [complete, Bool.and_eq_true, List.all_cons, List.all_nil, and_true] at h
  obtain ⟨⟨hl, ho⟩, h₁, h₂, h₃⟩ := h
  have pick : ∀ K, strips (D.rects K) (D.cuts K) 2 = true → ∃ t ∈ D.tiles, t.K = K ∧ t.R.Mem m r ∧
      D.limits t = true ∧ D.system t = D.sys K (m == 2) := by
    intro K hK
    obtain ⟨R, hR, hmr⟩ := strips_spec _ _ 2 hK m r hm hr
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hR
    obtain ⟨ht, hk⟩ := List.mem_filter.1 ht
    have hlim := List.all_eq_true.1 hl t ht
    refine ⟨t, ht, Case.eq_iff.1 hk, hmr, hlim, ?_⟩
    rw [system, Case.eq_iff.1 hk]
    congr 1
    simp only [limits, Bool.and_eq_true, Bool.or_eq_true, blt_iff] at hlim
    have h₁ := hmr.m₁
    have h₂ := hmr.m₂
    rcases hlim.1 with h | ⟨h, h'⟩
    · rw [beq_false_of_ne (by omega), beq_false_of_ne (by omega)]
    · have h := Nat.eq_of_beq_eq_true h
      have h' := Nat.eq_of_beq_eq_true h'
      rw [show m = 2 by omega, h]
  have hr0 : 0 < r := by omega
  rcases le_total u (quot D.split) with hu | hu
  · obtain ⟨s, hs, ks, ms, ls, es⟩ := pick _ h₁
    obtain ⟨t, ht, kt, mt, lt, et⟩ := pick _ h₂
    have ord := List.all_eq_true.1 (List.all_eq_true.1 ho s (List.mem_filter.2 ⟨hs, Case.eq_iff.2 ks⟩))
      t (List.mem_filter.2 ⟨ht, Case.eq_iff.2 kt⟩)
    simp only [limits, Bool.and_eq_true, ks, kt, show Case.eq .low .far = false from rfl,
      show Case.eq .high .far = false from rfl, Bool.false_or] at ls lt
    obtain ⟨-, σs, gs, cs⟩ := ls
    obtain ⟨-, σt, gt, ct⟩ := lt
    rcases le_total V (1 + 1 / quot s.R.C) with hV | hV
    · exact hD s hs m r ms (es ▸ p.low _ (Region.scale_spec σs ms hr0) hu (gapped_spec gs ms)
        (sloped_spec cs ms) hV)
    · exact hD t ht m r mt (et ▸ p.high _ (Region.scale_spec σt mt hr0) hu (gapped_spec gt mt)
        (sloped_spec ct mt) ((ordered_spec ord cs ct ms mt).trans hV))
  · obtain ⟨t, ht, -, mt, lt, et⟩ := pick _ h₃
    simp only [limits, Bool.and_eq_true] at lt
    exact hD t ht m r mt (et ▸ p.far _ (Region.scale_spec lt.2.1 mt hr0) hu)
end Plan
theorem Cert.infeasible {C : Cert} {S : Sys} {R : Region} (h : C.check S = true)
    (e : { C.R with J := 0 } = { R with J := 0 }) {m r : ℕ} (hmr : R.Mem m r) :
    ¬ Feasible S m r (R.scalars r) := by
  have h₁ : C.R.Mem m r := by
    have : ({ R with J := 0 } : Region).Mem m r := ⟨hmr.m₁, hmr.m₂, hmr.r₁, hmr.r₂⟩
    rw [← e] at this
    exact ⟨this.m₁, this.m₂, this.r₁, this.r₂⟩
  have h₂ : C.R.scalars r = R.scalars r := by
    have := congrArg (fun R : Region => R.scalars r) e
    exact this
  rintro ⟨μ, hμ, hpos⟩
  exact C.sound h h₁ hμ (by rw [← h₂] at hpos; exact hpos)
end Checker
end
end

-- Checker.Names
section
noncomputable section
namespace Checker.Rule
variable {κ : Type}
instance : Add (Rule κ) := ⟨.add⟩
instance : Mul (Rule κ) := ⟨.mul⟩
instance : Neg (Rule κ) := ⟨fun a => .mul (.num true 1 1) a⟩
instance : Sub (Rule κ) := ⟨fun a b => .add a (.mul (.num true 1 1) b)⟩
instance (n : Nat) : OfNat (Rule κ) n := ⟨.num false n 1⟩
instance : Coe κ (Rule κ) := ⟨.key⟩
def frac (n d : Nat) : Rule κ := .num false n d
def nat (n : Nat) : Rule κ := .num false n 1
def sumOf {α : Type} (f : α → Rule κ) : List α → Rule κ
  | [] => 0
  | a :: l => f a + sumOf f l
end Checker.Rule
namespace Checker.Moment
abbrev Word := List Nat
inductive Fn | H | P | R | one | D | h
abbrev Col := Fn × Word
inductive Sc
  | n | R | d | theta | mean | rho | B | A | b | e | p | s | mu | tau | mass | vm | lam | v1 | a2 | a3
  | var | low | vol | ypos | gpos | cov | quad
inductive Key
  | inp (i : Nat)
  | sc (i : Sc)
  | W (j : Nat)
  | u
  | zp
  | zg
  | P (w : Word)
  | H (w : Word)
  | pr (k j : Nat)
  | Du (h : Word)
  | Mx (h w : Word)
  | ed (f : Bool) (k : Fn) (w v : Word) (j : Nat)
  | U (k : Fn) (w v : Word) (j : Nat)
  | C (h w : Word)
  | Rs (h w : Word)
  | rP (w : Word)
  | rH (w : Word) (j : Nat)
  | G (c d : Col)
  | F (c d : Col)
  | tl (c d : Col)
  | ds (c d : Col)
  | inn (c d : Col)
  | pj (w : Word) (c : Col)
  | pw (w v : Word)
  | pv (f : Bool) (w : Word) (j : Nat)
  | sp (k : Fn) (w v : Word) (i j : Nat)
  | sw (k : Fn) (w : Word) (j : Nat)
  | Of (k : Fn) (h w : Word)
  | Sg (k : Fn) (h v w : Word)
  | Tr (b : Bool) (w v z : Word)
  | pt (w v : Word)
def Fn.num : Fn → Nat
  | .H => 0 | .P => 1 | .R => 2 | .one => 3 | .D => 4 | .h => 5
def Fn.all : List Fn := [.H, .P, .R, .one, .D, .h]
def Sc.num : Sc → Nat
  | .n => 0 | .R => 1 | .d => 2 | .theta => 3 | .mean => 4 | .rho => 5 | .B => 6 | .A => 7 | .b => 8
  | .e => 9 | .p => 10 | .s => 11 | .mu => 12 | .tau => 13 | .mass => 14 | .vm => 15 | .lam => 16
  | .v1 => 17 | .a2 => 18 | .a3 => 19 | .var => 20 | .low => 21 | .vol => 22 | .ypos => 23 | .gpos => 24
  | .cov => 25 | .quad => 26
def Sc.all : List Sc := [.n, .R, .d, .theta, .mean, .rho, .B, .A, .b, .e, .p, .s, .mu, .tau, .mass, .vm,
  .lam, .v1, .a2, .a3, .var, .low, .vol, .ypos, .gpos, .cov, .quad]
structure Code where
  tag : Nat
  k : Nat
  l : Nat
  w : Word
  v : Word
  z : Word
  i : Nat
def bit : Bool → Nat
  | true => 1
  | false => 0
def Key.toCode : Key → Code
  | .inp i => ⟨0, 0, 0, [], [], [], i⟩
  | .sc i => ⟨1, i.num, 0, [], [], [], 0⟩
  | .W j => ⟨2, 0, 0, [], [], [], j⟩
  | .u => ⟨3, 0, 0, [], [], [], 0⟩
  | .zp => ⟨3, 0, 0, [], [], [], 1⟩
  | .zg => ⟨3, 0, 0, [], [], [], 2⟩
  | .P w => ⟨4, 0, 0, w, [], [], 0⟩
  | .H w => ⟨5, 0, 0, w, [], [], 0⟩
  | .pr k j => ⟨6, k, 0, [], [], [], j⟩
  | .Du h => ⟨7, 0, 0, h, [], [], 0⟩
  | .Mx h w => ⟨8, 0, 0, h, w, [], 0⟩
  | .ed f k w v j => ⟨9, bit f, k.num, w, v, [], j⟩
  | .U k w v j => ⟨10, k.num, 0, w, v, [], j⟩
  | .C h w => ⟨11, 0, 0, h, w, [], 0⟩
  | .Rs h w => ⟨12, 0, 0, h, w, [], 0⟩
  | .rP w => ⟨13, 0, 0, w, [], [], 0⟩
  | .rH w j => ⟨14, 0, 0, w, [], [], j⟩
  | .G c d => ⟨15, c.1.num, d.1.num, c.2, d.2, [], 0⟩
  | .F c d => ⟨16, c.1.num, d.1.num, c.2, d.2, [], 0⟩
  | .tl c d => ⟨17, c.1.num, d.1.num, c.2, d.2, [], 0⟩
  | .ds c d => ⟨18, c.1.num, d.1.num, c.2, d.2, [], 0⟩
  | .inn c d => ⟨19, c.1.num, d.1.num, c.2, d.2, [], 0⟩
  | .pj w c => ⟨20, c.1.num, 0, w, c.2, [], 0⟩
  | .pw w v => ⟨21, 0, 0, w, v, [], 0⟩
  | .pv f w j => ⟨22, bit f, 0, w, [], [], j⟩
  | .sp k w v i j => ⟨23, k.num, i, w, v, [], j⟩
  | .sw k w j => ⟨24, k.num, 0, w, [], [], j⟩
  | .Of k h w => ⟨25, k.num, 0, h, w, [], 0⟩
  | .Sg k h v w => ⟨26, k.num, 0, h, v, w, 0⟩
  | .Tr b w v z => ⟨27, bit b, 0, w, v, z, 0⟩
  | .pt w v => ⟨28, 0, 0, w, v, [], 0⟩
def wordEq : Word → Word → Bool
  | [], v => match v with | [] => true | _ :: _ => false
  | a :: w, v => match v with | [] => false | b :: v => Nat.beq a b && wordEq w v
def Code.eq (a b : Code) : Bool :=
  Nat.beq a.tag b.tag && (Nat.beq a.i b.i && (Nat.beq a.k b.k && (Nat.beq a.l b.l &&
    (wordEq a.w b.w && (wordEq a.v b.v && wordEq a.z b.z)))))
def mixWord (w : Word) (k : Nat) : Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun k => Nat.add (Nat.mul k 37) 11)
    (fun a _ f k => f (Nat.add (Nat.mul k 37) (Nat.succ a))) w k
def Code.hash (a : Code) : Nat :=
  Nat.div (Nat.mod (Nat.mul 2654435761 (mixWord a.z (mixWord a.v (mixWord a.w
    (Nat.add a.tag (Nat.mul 32 (Nat.add a.k (Nat.mul 8 (Nat.add a.l (Nat.mul 8 a.i)))))))))) 4294967296) 4194304
def ins (a : Nat) : Word → Word
  | [] => [a]
  | b :: w => sel (Nat.ble a b) (a :: b :: w) (b :: ins a w)
def merge : Word → Word → Word
  | [], v => v
  | a :: w, v => ins a (merge w v)
def push (j : Nat) (w : Word) : Word := sel (Nat.beq j 0) w (ins j w)
def bump (i : Nat) : Word → List Word
  | [] => []
  | a :: h => ins (Nat.add a i) h :: (bump i h).map (ins a)
def wordLe : Word → Word → Bool
  | [], _ => true
  | a :: w, v => match v with
    | [] => false
    | b :: v => sel (Nat.beq a b) (wordLe w v) (Nat.blt a b)
def sorted {α : Type} (f : Col → Col → α) (c d : Col) : α :=
  sel (wordLe (c.1.num :: c.2) (d.1.num :: d.2)) (f c d) (f d c)
open Rule (frac nat sumOf)
abbrev Expr := Rule Key
def inp (i : Nat) : Expr := .key (.inp i)
def x : Expr := inp 0
def y : Expr := inp 1
def sc (i : Sc) : Expr := .key (.sc i)
def W (j : Nat) : Expr := .key (.W j)
def H (w : Word) : Expr := .key (.H w)
def P (w : Word) : Expr := .key (.P w)
def u : Expr := .key .u
def ed (k : Fn) (w v : Word) (j : Nat) : Expr := .key (.ed false k w v j)
def ef (k : Fn) (w v : Word) (j : Nat) : Expr := .key (.ed true k w v j)
def L (k : Fn) (w v : Word) (j : Nat) : Expr := ed k (ins 1 w) v j - sc .mean * ed k w v j
def scalar (far three : Bool) : Sc → Expr
  | .n => 1 + x - x * y
  | .R => 1 - y
  | .d => 1 - x * y
  | .theta => y * .inv (sc .n)
  | .mean => .inv (sc .n)
  | .rho => x * .inv (sc .d)
  | .B => sc .R * inp 3 * .inv (1 - y * inp 3)
  | .A => 1 - sc .B
  | .b => sc .R * inp 2 * .inv (1 - y * inp 2)
  | .e => u + y * inp 2
  | .p => sc .b * (1 - sc .e)
  | .s => sc .b + (1 - sc .b) * sc .e
  | .mu => sc .b + x * inp 4 * sc .e
  | .tau => sc .d * inp 4 * (1 - sc .e)
  | .mass => sel far (inp 2 * (sc .A + sc .B * sc .d) * .inv (1 + x))
      (inp 2 * (sc .A + sc .B * sc .d) * .inv (1 + x) + frac 13 100 * x * inp 4 * .inv (1 + x))
  | .vm => sc .d * .inv (sc .n * (sc .n - x * y))
  | .lam => sc .mass * .inv (sc .vm)
  | .v1 => sc .lam * sc .mass * (W 2 - sc .theta)
  | .a2 => sc .R * sc .d * .inv (1 - 2 * x * y)
  | .a3 => sc .a2 * x * (1 - 2 * y) * .inv (1 - 3 * x * y)
  | .var => sc .p * (1 - sc .B * sc .B) + sc .B * sc .B * (sc .s * sc .s + sc .R * sc .d * sc .s * (1 - sc .s))
      - sc .mu * sc .mu
  | .low => sc .theta + sel three 0 (frac 3 100)
  | .vol => (1 - sc .rho * sc .a3) * sc .v1 + sc .rho * sc .a3 * sc .var
      - sc .d * sc .A * sc .A * (1 - sc .rho * sc .rho * sc .a2) * .inv (1 - x) * (sc .e * (1 - sc .e))
      - (1 - sc .mu) * sc .tau
  | .ypos => .key (.U .h [] [] 0) - sc .d * ((1 - sc .s) * (sc .s - sc .B)
      + sc .rho * .key (.G (.H, []) (.H, [])) - sc .rho * sc .rho * .key (.F (.H, []) (.H, [])))
  | .cov => .key (.G (.H, []) (.R, [])) - sc .B * .key (.G (.H, []) (.H, []))
  | .gpos => sc .A * (1 - sc .p) * (sc .s - inp 3) + sc .rho * sc .cov
      - sc .rho * sc .rho * (.key (.F (.H, []) (.R, [])) - sc .B * .key (.F (.H, []) (.H, [])))
  | .quad => (sc .a2 - sc .a3) * ef .R [] [] 0 + sc .a2 * sc .a3 * (sc .var - sc .v1)
def unit (j : Nat) : Expr := sel (Nat.beq j 0) y 1
def upper : Fn → Word → Word
  | .H, _ => []
  | _, w => w
def lower : Fn → Word → Word
  | .H, w => w
  | _, _ => []
def avgCol (c : Col) : Expr := ed c.1 (upper c.1 c.2) (lower c.1 c.2) 0
def isR (c : Col) : Bool := Nat.beq c.1.num 2 && wordEq c.2 []
def isP (c : Col) : Bool := Nat.beq c.1.num 1 && wordEq c.2 []
def edRule (f : Bool) (k : Fn) (w v : Word) (j : Nat) : Expr :=
  match k with
  | .R => sc .A * .key (.ed f .P w v j) + sc .B * .key (.ed f .H w v j)
  | .D => .key (.ed f .H w v j) - .key (.ed f .P w v j)
  | .h => .key (.ed f .one w v j) - .key (.ed f .H w v j)
  | .H => match w with
    | a :: w => sel (Nat.beq a 0) (.key (.ed f .H (a :: w) v j))
        (.key (.ed f .H w (ins a v) j) + unit j * .key (.ed f .H w v (Nat.add j a)))
    | [] => sel f (.key (.rH v j)) (sel (Nat.beq j 0) (H v) (W j * H v - x * H (ins j v)))
  | .P => match v with
    | a :: v => sel (Nat.beq a 0) (.key (.ed f .P w (a :: v) j))
        (.key (.ed f .P (ins a w) v j) - unit j * .key (.ed f .P w v (Nat.add j a)))
    | [] => sel f (.key (.rP (push j w))) (P (push j w))
  | .one => match v with
    | a :: v => sel (Nat.beq a 0) (.key (.ed f .one w (a :: v) j))
        (.key (.ed f .one (ins a w) v j) - unit j * .key (.ed f .one w v (Nat.add j a)))
    | [] => sel f (.key (.Rs [] (push j w))) (.key (.Mx [] (push j w)))
def insertRule (w v : Word) (j : Nat) : Expr :=
  let f := W j
  let c := (Fn.H, w)
  let t := (Fn.R, [j])
  let e := -(((2 - y) * sc .d + x * sc .R) * .inv (sc .n * (sc .n - x * y)))
  let z := f * .key (.rH w 0) - x * .key (.rH v 0) + sc .d * .key (.G c t) - x * .key (.F c t)
  let z := z + sc .mu * sc .d * sc .d * (sc .R * .inv (sc .n) * f * H w - H v)
  (z + sc .lam * sc .d * (sc .R * (f * H (ins 1 w) - x * H (ins 1 v)) - (y - x * .inv (sc .n)) * H v
    + (1 - x) * H (ins (Nat.succ j) w) + (1 + e) * H w * W (Nat.succ j)
    + (y * (sc .R - e) - 1) * .inv (sc .n) * f * H w)) * .inv (1 - x)
def innRule (c d : Col) : Expr :=
  let up := merge (upper c.1 c.2) (upper d.1 d.2)
  let lo := merge (lower c.1 c.2) (lower d.1 d.2)
  match c.1, d.1 with
  | .P, _ => ed .P up lo 0
  | _, .P => ed .P up lo 0
  | .R, .R => ed .P up lo 0 + sc .B * sc .B * ed .D up lo 0
  | .R, _ => ed .R up lo 0
  | _, .R => ed .R up lo 0
  | _, _ => ed .H up lo 0
def Wsum : Nat → Word → Nat := fun j w => w.foldr Nat.add j
def own : Fn → Expr
  | .P => 1
  | _ => sc .R
def fail (k : Fn) (w : Word) : Expr := match k with | .P => P w | _ => H w
def rule (far three : Bool) (k : Key) : Expr := match k with
  | .sc i => scalar far three i
  | .W j => sel (Nat.beq j 1) 1 (.key k)
  | .H w => match w with | [] => sc .s | _ :: _ => .key k
  | .P w => match w with
    | [] => sc .p
    | i :: w => match w with
      | [] => (sc .mu * W i * sc .mean - sc .mass * (W (Nat.succ i) - sc .theta * W i)
          - sc .B * (sc .d * H [i] + y * W i * sc .s)) * .inv (sc .A)
      | _ :: _ => .key k
  | .pr t j => match j with
    | 0 => 1
    | j + 1 => .key (.pr t j) * (1 - nat j * y) *
        .inv (sel (Nat.beq t 0) (sc .n) (sel (Nat.beq t 1) (sc .d) 1) - nat j * (x * y))
  | .Du h => match h with
    | [] => 1
    | i :: h => W i * .key (.Du h) - x * sumOf (fun z => .key (.Du z)) (bump i h)
  | .Mx h w => match w with
    | [] => .key (.pr 0 h.length) * .key (.Du h)
    | i :: w => .key (.Mx (ins i h) w) + sumOf (fun z => .key (.Mx z w)) (bump i h)
  | .ed f k w v j => edRule f k w v j
  | .U k w v j => sc .lam * L k w v j + sc .rho * ef k w v j - sc .tau * ed k w v j
  | .C h w => match h with
    | i :: h => W i * .key (.C h w) - sel (Nat.ble 2 w.length) x 1 * .key (.C h (ins i w))
        - x * sumOf (fun z => .key (.C z w)) (bump i h)
    | [] => sel (Nat.ble 2 w.length) (ed .R w [] 0 - sc .mu * ed .one w [] 0 + sc .lam * L .one w [] 0) 0
  | .Rs h w => match w with
    | [] => .key (.pr 1 h.length) * sc .d * sc .d * .key (.C h [])
    | i :: w => .key (.Rs (ins i h) w) + sumOf (fun z => .key (.Rs z w)) (bump i h)
  | .rH w j => sel (Nat.beq j 0 || Nat.blt 3 (Wsum j w)) (.key k) (insertRule w (ins j w) j)
  | .G c d => sel (isR c) (-(sc .lam * L d.1 (upper d.1 d.2) (lower d.1 d.2) 0))
      (sel (isR d) (-(sc .lam * L c.1 (upper c.1 c.2) (lower c.1 c.2) 0)) (.key k))
  | .F c d => sel (isR c) (ef d.1 (upper d.1 d.2) (lower d.1 d.2) 0)
      (sel (isR d) (ef c.1 (upper c.1 c.2) (lower c.1 c.2) 0) (.key k))
  | .inn c d => innRule c d
  | .tl c d => .key (.inn c d) - avgCol c * avgCol d - .key (sorted .G c d)
  | .ds c d => sel (isP c)
      ((.key (.ds (.R, []) d) - sc .B * .key (.ds (.H, []) d)) * .inv (sc .A))
      (sel (isP d) ((.key (.ds c (.R, [])) - sc .B * .key (.ds c (.H, []))) * .inv (sc .A))
        (avgCol c * avgCol d - sc .rho * .key (sorted .G c d) + sc .rho * sc .rho * .key (sorted .F c d)))
  | .pj w c => ed c.1 (merge w (upper c.1 c.2)) (lower c.1 c.2) 0 - ed .one w [] 0 * avgCol c
  | .pw w v => ed .one (merge w v) [] 0 - ed .one w [] 0 * ed .one v [] 0
  | .pv f w j =>
    let g := fun (v : Word) (i : Nat) => sel f (.key (.U .H w v i)) (ed .H w v i)
    sumOf (fun q => nat (Nat.choose j q) * (sel (Nat.beq q 0) (sc .R) y * g (push q []) (Nat.succ (Nat.sub j q))
      - sel (Nat.beq q j) 1 y * g [Nat.succ q] (Nat.sub j q))) (List.range (Nat.succ j))
  | .sp k w v i j => match w with
    | a :: w => sel (Nat.beq a 0) (.key (.sp k (a :: w) v i j))
        (.key (.sp k w (ins a v) i j) - .key (.sp k w v (Nat.add i a) j))
    | [] => sel (Nat.beq j 0)
        (sel (Nat.beq i 0) (.key (.sp k [] v i j)) ((1 - x * own k * sc .mean) * fail k (ins i v)))
        (sel (Nat.beq i 0) (own k) y * sc .mean * (W j * fail k (push i v) - x * fail k (ins j (push i v))))
  | .sw k w j => sumOf (fun q => nat (Nat.choose j q) *
      (.key (.sp k w [] q (Nat.succ (Nat.sub j q))) - .key (.sp k w [] (Nat.succ q) (Nat.sub j q))))
      (List.range (Nat.succ j))
  | .Of k h w => match h with
    | i :: h => W i * .key (.Of k h w) - x * .key (.Of k h (ins i w))
        - x * sumOf (fun z => .key (.Of k z w)) (bump i h)
    | [] => match k with | .H => H w | k => ed k w [] 0
  | .Sg k h v w => match v with
    | [] => .key (.pr (sel (Nat.beq k.num 0) 2 1) h.length) * .key (.Of k h w)
    | i :: v => .key (.Sg k (ins i h) v w) + sumOf (fun z => .key (.Sg k z v w)) (bump i h)
  | .Tr b w v z => match z with
    | i :: z => 2 * (W i * .key (.Tr b w v z)) - .key (.Tr b (ins i w) v z) - .key (.Tr b w (ins i v) z)
    | [] => sel b (.key (.ds (.P, w) (.H, v))) (.key (.Sg .H [] w v))
  | .pt w v => .key (.Sg .one [] v w) - .key (.Sg .P [] v w) - .key (.Sg .P [] w v)
      - .key (.Tr false w [] v) + .key (.ds (.P, w) (.P, v)) + .key (.Tr true w [] v) + .key (.Tr true v [] w)
  | k => .key k
end Checker.Moment
end
end

-- Checker.Fast
section
noncomputable section
namespace Checker.Fast
variable {α β κ : Type}
def four (z : β) (k : Env α → Env α → Env α → Env α → β) (E : Env α) : β :=
  Env.rec (motive := fun _ => β) z (fun _ => z) (fun w x y z _ _ _ _ => k w x y z) E
def into (E : Env α) (k : Env α → Env α → Env α → Env α → Option β) : Option β :=
  Env.rec (motive := fun _ => Option β) (k .nil .nil .nil .nil) (fun _ => none)
    (fun w x y z _ _ _ _ => k w x y z) E
def put (t : α) (k : Env α → Option β) (p : Path) : Env α → Option β :=
  Path.rec (motive := fun _ => (Env α → Option β) → Env α → Option β)
    (fun k E => Env.rec (motive := fun _ => Option β) (k (.leaf t)) (fun _ => none)
      (fun _ _ _ _ _ _ _ _ => none) E)
    (fun _ f k E => into E fun w x y z => f (fun w => k (.node w x y z)) w)
    (fun _ f k E => into E fun w x y z => f (fun x => k (.node w x y z)) x)
    (fun _ f k E => into E fun w x y z => f (fun y => k (.node w x y z)) y)
    (fun _ f k E => into E fun w x y z => f (fun z => k (.node w x y z)) z) p k
def used (p : Path) : Env α → Bool :=
  Path.rec (motive := fun _ => Env α → Bool)
    (fun E => Env.rec (motive := fun _ => Bool) false (fun _ => true) (fun _ _ _ _ _ _ _ _ => false) E)
    (fun _ f => four false fun w _ _ _ => f w) (fun _ f => four false fun _ x _ _ => f x)
    (fun _ f => four false fun _ _ y _ => f y) (fun _ f => four false fun _ _ _ z => f z) p
def reads (E : Env α) (T : Ex) : Bool :=
  Ex.rec (motive := fun _ => Bool) (fun p => used p E) (fun _ _ _ => true)
    (fun _ _ a b => sel a b false) (fun _ _ _ a => a) (fun _ _ a b => sel a b false) (fun _ a => a) T
def book (k : Env Ex → Option α) (L : Lines) : Env Ex → Option α :=
  List.rec (motive := fun _ => Env Ex → Option α) k
    (fun c _ f B => Prod.rec (motive := fun _ => Option α)
      (fun p T => sel (reads B T) (put T f p B) none) c) L
def samePath (p : Path) : Path → Bool :=
  Path.rec (motive := fun _ => Path → Bool)
    (fun q => Path.rec (motive := fun _ => Bool) true (fun _ _ => false) (fun _ _ => false)
      (fun _ _ => false) (fun _ _ => false) q)
    (fun _ f q => Path.rec (motive := fun _ => Bool) false (fun q _ => f q) (fun _ _ => false)
      (fun _ _ => false) (fun _ _ => false) q)
    (fun _ f q => Path.rec (motive := fun _ => Bool) false (fun _ _ => false) (fun q _ => f q)
      (fun _ _ => false) (fun _ _ => false) q)
    (fun _ f q => Path.rec (motive := fun _ => Bool) false (fun _ _ => false) (fun _ _ => false)
      (fun q _ => f q) (fun _ _ => false) q)
    (fun _ f q => Path.rec (motive := fun _ => Bool) false (fun _ _ => false) (fun _ _ => false)
      (fun _ _ => false) (fun q _ => f q) q) p
def onRef (z : β) (k : Path → β) (T : Ex) : β :=
  Ex.rec (motive := fun _ => β) k (fun _ _ _ => z) (fun _ _ _ _ => z) (fun _ _ _ _ => z)
    (fun _ _ _ _ => z) (fun _ _ => z) T
def onConst (z : β) (k : Bool → Nat → Nat → β) (T : Ex) : β :=
  Ex.rec (motive := fun _ => β) (fun _ => z) k (fun _ _ _ _ => z) (fun _ _ _ _ => z)
    (fun _ _ _ _ => z) (fun _ _ => z) T
def sameEx (T : Ex) : Ex → Bool :=
  Ex.rec (motive := fun _ => Ex → Bool)
    (fun p => onRef false (samePath p))
    (fun g n d => onConst false fun g' n' d' =>
      sel (Nat.beq n n') (sel (Nat.beq d d') (sel g g' (sel g' false true)) false) false)
    (fun _ _ f h T => Ex.rec (motive := fun _ => Bool) (fun _ => false) (fun _ _ _ => false)
      (fun a b _ _ => sel (f a) (h b) false) (fun _ _ _ _ => false) (fun _ _ _ _ => false)
      (fun _ _ => false) T)
    (fun g k _ f T => Ex.rec (motive := fun _ => Bool) (fun _ => false) (fun _ _ _ => false)
      (fun _ _ _ _ => false)
      (fun g' k' a _ => sel (Nat.beq k k') (sel (sel g g' (sel g' false true)) (f a) false) false)
      (fun _ _ _ _ => false) (fun _ _ => false) T)
    (fun _ _ f h T => Ex.rec (motive := fun _ => Bool) (fun _ => false) (fun _ _ _ => false)
      (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun a b _ _ => sel (f a) (h b) false)
      (fun _ _ => false) T)
    (fun _ f T => Ex.rec (motive := fun _ => Bool) (fun _ => false) (fun _ _ _ => false)
      (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun a _ => f a) T) T
def lowest (z : β) (k : Ex → β) (g : Bool) (n d : Nat) : β :=
  sel (Nat.beq n 0) z (force (Nat.gcd n d) fun q => force (Nat.div n q) fun n => force (Nat.div d q) fun d =>
    sel g (k (.const true n d)) (k (.const false n d)))
def plus (z : β) (k : Ex → β) (a b : Ex) : β :=
  onConst (onConst (k (.add a b)) (fun _ n _ => sel (Nat.beq n 0) (k a) (k (.add a b))) b)
    (fun g n d => onConst (sel (Nat.beq n 0) (k b) (k (.add b a))) (fun g' n' d' =>
      sel (Nat.beq (Nat.mul d d') 0) (k (.add a b))
        (signed g g' (Nat.mul n d') (Nat.mul n' d) fun g n => lowest z k g n (Nat.mul d d'))) b) a
def scale (k : Ex → β) (T : Ex) (g : Bool) (n d : Nat) (a : Ex) : β :=
  sel (Nat.beq d 1) (sel (Nat.beq n 1) (sel g (k (.smul true 1 a)) (k a)) (k (.smul g n a))) (k (.mul T a))
def times (z : β) (k : Ex → β) (a b : Ex) : β :=
  onConst (onConst (k (.mul a b)) (fun g n d => scale k b g n d a) b)
    (fun g n d => onConst (scale k a g n d b) (fun g' n' d' =>
      force (Nat.mul n n') fun n => force (Nat.mul d d') fun d => lowest z k (flip g g') n d) b) a
def order (l m : List Nat) (lt eq gt : β) : β :=
  List.rec (motive := fun _ => List Nat → β)
    (fun m => List.rec (motive := fun _ => β) eq (fun _ _ _ => lt) m)
    (fun a _ f m => List.rec (motive := fun _ => β) gt
      (fun b m _ => sel (Nat.beq a b) (f m) (sel (Nat.blt a b) lt gt)) m) l m
def addTo (m : List Nat) (T : Ex) (p : Poly) (f : Poly → Poly) (q : Poly) : Poly :=
  List.rec (motive := fun _ => Poly) ((m, T) :: p) (fun t q r => Prod.rec (motive := fun _ => Poly)
    (fun m' T' => order m m' ((m, T) :: f (t :: q)) (plus (f q) (fun T => (m, T) :: f q) T T') (t :: r)) t) q
def add (p : Poly) : Poly → Poly :=
  List.rec (motive := fun _ => Poly → Poly) (fun q => q)
    (fun t p f => Prod.rec (motive := fun _ => Poly → Poly) (fun m T => addTo m T p f) t) p
def ins (a : Nat) (l : List Nat) : (List Nat → β) → β :=
  List.rec (motive := fun _ => (List Nat → β) → β) (fun k => k [a])
    (fun b l f k => sel (Nat.blt a b) (f fun r => k (b :: r)) (k (a :: b :: l))) l
def join (l m : List Nat) : (List Nat → β) → β :=
  List.rec (motive := fun _ => (List Nat → β) → β) (fun k => k m)
    (fun a _ f k => f fun r => ins a r k) l
def shift (m : List Nat) (T : Ex) (q : Poly) : Poly :=
  List.rec (motive := fun _ => Poly) [] (fun t _ r => Prod.rec (motive := fun _ => Poly)
    (fun m' T' => times r (fun T => join m m' fun m => (m, T) :: r) T T') t) q
def mul (p q : Poly) : Poly :=
  List.rec (motive := fun _ => Poly) [] (fun t _ r => Prod.rec (motive := fun _ => Poly)
    (fun m T => add (shift m T q) r) t) p
def look (same : κ → κ → Bool) (z : β) (k : Poly → β) (a : κ) (l : List (κ × Poly)) : β :=
  List.rec (motive := fun _ => β) z (fun c _ r => Prod.rec (motive := fun _ => β)
    (fun b p => sel (same b a) (k p) r) c) l
def find (same : κ → κ → Bool) (z : β) (k : Poly → β) (a : κ) (D : Dict κ) : Nat → β :=
  Dict.rec (motive := fun _ => Nat → β) (fun l _ => look same z k a l)
    (fun _ _ f g h => force (Nat.div h 2) fun h' => sel (Nat.beq (Nat.mod h 2) 0) (f h') (g h')) D
def insert (c : κ × Poly) (D : Dict κ) : Nat → (Dict κ → β) → β :=
  Dict.rec (motive := fun _ => Nat → (Dict κ → β) → β) (fun l _ k => k (.leaf (c :: l)))
    (fun a b f g h k => force (Nat.div h 2) fun h' =>
      sel (Nat.beq (Nat.mod h 2) 0) (f h' fun a => k (.node a b)) (g h' fun b => k (.node a b))) D
section
variable (N : Names κ) (rule : κ → Rule κ)
def poly (D : Dict κ) (a : Rule κ) : (Poly → Option α) → Option α :=
  Rule.rec (motive := fun _ => (Poly → Option α) → Option α)
    (fun a k => force (N.code a) (find N.same none k a D))
    (fun g n d k => sel (Nat.beq n 0) (k []) (k [([], .const g n d)]))
    (fun _ _ f h k => f fun p => h fun q => k (add p q))
    (fun _ _ f h k => f fun p => h fun q => k (mul p q))
    (fun _ f k => f fun p => List.rec (motive := fun _ => Option α) none (fun t p _ =>
      Prod.rec (motive := fun _ => Option α) (fun m T => List.rec (motive := fun _ => Option α)
        (List.rec (motive := fun _ => Option α) (k [([], .inv T)]) (fun _ _ _ => none) p)
        (fun _ _ _ => none) m) t) p) a
variable (B : Env Ex)
def next (k : Path → List Path → Option α) (T : Ex) (Q : List Path) : Option α :=
  List.rec (motive := fun _ => Option α) none
    (fun q Q _ => sel (sameEx T (B.get hole q)) (k q Q) none) Q
def settle (k : Poly → List Path → Option α) (p : Poly) : List Path → (Poly → Poly) → Option α :=
  List.rec (motive := fun _ => List Path → (Poly → Poly) → Option α) (fun Q f => k (f []) Q)
    (fun t _ r Q f => Prod.rec (motive := fun _ => Option α) (fun m T =>
      (fun other => Ex.rec (motive := fun _ => Option α) (fun _ => r Q fun p => f (t :: p))
        (fun _ _ _ => r Q fun p => f (t :: p)) (fun _ _ _ _ => other) (fun _ _ _ _ => other)
        (fun _ _ _ _ => other) (fun _ _ => other) T)
      (next B (fun q Q => r Q fun p => f ((m, .ref q) :: p)) T Q)) t) p
def tabulate (k : Dict κ → List Path → Option α) (l : List κ) : Dict κ → List Path → Option α :=
  List.rec (motive := fun _ => Dict κ → List Path → Option α) k
    (fun a _ f D Q => poly N D (rule a) fun p => settle B (fun p Q =>
      force (N.code a) fun h => insert (a, p) D h fun D => f D Q) p Q fun p => p) l
def place (k : Places → List Path → Option α) (p : Poly) : List Path → (Places → Places) → Option α :=
  List.rec (motive := fun _ => List Path → (Places → Places) → Option α) (fun Q f => k (f []) Q)
    (fun t _ r Q f => Prod.rec (motive := fun _ => Option α) (fun m T =>
      onRef (next B (fun q Q => r Q fun p => f ((m, q) :: p)) T Q) (fun q => r Q fun p => f ((m, q) :: p)) T) t) p
def layout (D : Dict κ) (k : List Places → Option α) (l : List (Rule κ)) :
    List Path → (List Places → List Places) → Option α :=
  List.rec (motive := fun _ => List Path → (List Places → List Places) → Option α) (fun _ f => k (f []))
    (fun a _ r Q f => poly N D a fun p => place B (fun p Q => r Q fun rs => f (p :: rs)) p Q fun p => p) l
end
def change (f : α → (α → Option β) → Option β) (p : Path) : Env α → (Env α → Option β) → Option β :=
  Path.rec (motive := fun _ => Env α → (Env α → Option β) → Option β)
    (fun E k => Env.rec (motive := fun _ => Option β) none (fun t => f t fun t => k (.leaf t))
      (fun _ _ _ _ _ _ _ _ => none) E)
    (fun _ r E k => four none (fun w x y z => r w fun w => k (.node w x y z)) E)
    (fun _ r E k => four none (fun w x y z => r x fun x => k (.node w x y z)) E)
    (fun _ r E k => four none (fun w x y z => r y fun y => k (.node w x y z)) E)
    (fun _ r E k => four none (fun w x y z => r z fun z => k (.node w x y z)) E) p
def pick (m : List Nat) (c : Path) (l : Places) (k : Places → Option β) : Option β :=
  List.rec (motive := fun _ => Option β) none (fun t l _ => Prod.rec (motive := fun _ => Option β)
    (fun m' c' => order m m' none (sel (samePath c c') (k l) none) none) t) l
def pickAll (m : List Nat) (c : Path) (k : Env Places → Option β) (l : List Path) : Env Places → Option β :=
  List.rec (motive := fun _ => Env Places → Option β) k (fun z _ f E => change (pick m c) z E f) l
def pickTerms (m : List Nat) (k : Env Places → Option β) (l : List (Path × List Path)) :
    Env Places → Option β :=
  List.rec (motive := fun _ => Env Places → Option β) k
    (fun t _ f E => Prod.rec (motive := fun _ => Option β) (fun c zs => pickAll m c f zs E) t) l
def pickMons (k : Env Places → Option β) (ms : List (List Nat)) : List Mon → Env Places → Option β :=
  List.rec (motive := fun _ => List Mon → Env Places → Option β)
    (fun l E => List.rec (motive := fun _ => Option β) (k E) (fun _ _ _ => none) l)
    (fun m _ f l E => List.rec (motive := fun _ => Option β) none
      (fun t l _ => pickTerms m (f l) t.terms E) l) ms
def bare (E : Env Places) : Bool :=
  Env.rec (motive := fun _ => Bool) true
    (fun l => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) l)
    (fun _ _ _ _ w x y z => sel w (sel x (sel y z false) false) false) E
variable (N : Names κ) (rule : κ → Rule κ) (T : Table κ) (S : Sys)
def finish (rs : List Places) : Option Unit :=
  sel (Nat.beq S.shape.paths.length rs.length) (S.shape.plant rs fun E _ =>
    pickTerms [] (pickMons (fun E => sel (bare E) (some ()) none) T.names S.mons) S.one E) none
def seats (k : Env Ex → Option α) (l : List Path) : Env Ex → Option α :=
  List.rec (motive := fun _ => Env Ex → Option α) k (fun p _ f B => put hole f p B) l
def check : Bool := Option.rec (motive := fun _ => Bool) false (fun _ => true)
  (seats (book (fun B => tabulate N rule B (fun D Q => layout N B D (finish T S) T.entries Q fun p => p)
    T.rows (T.start N S) T.places) S.prog) S.ins .nil)
end Checker.Fast
end
end

-- Checker.Meaning
section
noncomputable section
namespace Checker
theorem Path.beq_eq : ∀ {p q : Path}, p.beq q = true → p = q := by
  intro p
  induction p with
  | e => intro q h; cases q <;> first | rfl | cases h
  | w p ih | x p ih | y p ih | z p ih => intro q h; cases q <;> first | cases h | rw [ih h]
theorem eqb_eq {a b : Bool} (h : eqb a b = true) : a = b := by cases a <;> cases b <;> simp_all [eqb]
theorem Ex.beq_eq : ∀ {a b : Ex}, a.beq b = true → a = b := by
  intro a
  induction a with
  | ref p => intro b h; cases b <;> first | cases h | rw [Path.beq_eq h]
  | const g n d =>
    intro b h; cases b <;> try cases h
    simp only [beq, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2.1, eqb_eq h.2.2]
  | add a b iha ihb | mul a b iha ihb =>
    intro c h; cases c <;> try cases h
    simp only [beq, Bool.and_eq_true] at h
    rw [iha h.1, ihb h.2]
  | smul g k a ih =>
    intro b h; cases b <;> try cases h
    simp only [beq, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, eqb_eq h.2.1, ih h.2.2]
  | inv a ih => intro b h; cases b <;> first | cases h | rw [ih h]
section
variable {v : Env ℝ}
theorem lowest_value (g : Bool) (n d : ℕ) : (lowest g n d).value v = sgn g n / d := by
  simp only [lowest, force_eq]
  change ((sgn g (n / n.gcd d) : ℤ) : ℝ) / ((d / n.gcd d : ℕ) : ℝ) = _
  rcases Nat.eq_zero_or_pos (n.gcd d) with h | h
  · rw [Nat.gcd_eq_zero_iff] at h
    rw [h.1, h.2]; simp
  have hn := Nat.div_mul_cancel (Nat.gcd_dvd_left n d)
  have hd := Nat.div_mul_cancel (Nat.gcd_dvd_right n d)
  have k : ((n.gcd d : ℕ) : ℝ) ≠ 0 := by exact_mod_cast h.ne'
  have hs : sgn g n = sgn g (n / n.gcd d) * (n.gcd d : ℤ) := by
    cases g
    · rw [sgn_false, sgn_false]; exact_mod_cast hn.symm
    · rw [sgn_true, sgn_true, neg_mul]; congr 1; exact_mod_cast hn.symm
  have hd' : (d : ℝ) = (d / n.gcd d : ℕ) * (n.gcd d : ℕ) := by exact_mod_cast hd.symm
  rw [hs, hd']
  push_cast
  rw [mul_div_mul_right _ _ k]
namespace Ex
theorem sel_value (b : Bool) (T T' : Ex) : (sel b T T').value v = if b then T.value v else T'.value v := by
  cases b <;> rfl
theorem const_zero {g : Bool} {n d : ℕ} (h : Nat.beq n 0 = true) : (const g n d).value v = 0 := by
  rw [Nat.eq_of_beq_eq_true h, value]; cases g <;> simp
theorem plus_value (a b : Ex) : (a.plus b).value v = a.value v + b.value v := by
  have left (g : Bool) (n d : ℕ) (b : Ex) : (sel (Nat.beq n 0) b (.add b (.const g n d))).value v =
      (const g n d).value v + b.value v := by
    rw [sel_value]
    split_ifs with h
    · rw [const_zero h, zero_add]
    · exact add_comm _ _
  have right (g : Bool) (n d : ℕ) (a : Ex) : (sel (Nat.beq n 0) a (.add a (.const g n d))).value v =
      a.value v + (const g n d).value v := by rw [left, add_comm]
  cases a with
  | const g n d =>
    cases b with
    | const g' n' d' =>
      rw [plus, sel_value]
      split_ifs with h
      · rfl
      have h0 : d ≠ 0 ∧ d' ≠ 0 := by
        rw [← mul_ne_zero_iff]
        exact fun e => h (by rw [show Nat.mul d d' = d * d' from rfl, e]; rfl)
      obtain ⟨s, X, hX, e⟩ := signed_spec g g' (Nat.mul n d') (Nat.mul n' d)
        fun g n => lowest g n (Nat.mul d d')
      rw [e, lowest_value, hX]
      have f (g : Bool) (a b : ℕ) : sgn g (Nat.mul a b) = sgn g a * b := by
        cases g <;> simp [sgn]
      rw [f, f]
      have h1 : (d : ℝ) ≠ 0 := by exact_mod_cast h0.1
      have h2 : (d' : ℝ) ≠ 0 := by exact_mod_cast h0.2
      simp only [value, Nat.mul_eq]
      push_cast
      field_simp
    | _ => exact left g n d _
  | _ =>
    cases b with
    | const g' n' d' => exact right g' n' d' _
    | _ => rfl
theorem scale_value (g : Bool) (n d : ℕ) (a : Ex) :
    (scale g n d a).value v = (const g n d).value v * a.value v := by
  rw [scale, sel_value]
  split_ifs with h
  · rw [sel_value]
    split_ifs with h'
    · rw [sel_value, Nat.eq_of_beq_eq_true h, Nat.eq_of_beq_eq_true h']
      cases g <;> simp [value]
    · rw [Nat.eq_of_beq_eq_true h]; simp [value]
  · rfl
theorem times_value (a b : Ex) : (a.times b).value v = a.value v * b.value v := by
  cases a with
  | const g n d =>
    cases b with
    | const g' n' d' =>
      simp only [times, force_eq]
      rw [lowest_value, sgn_flip]
      simp only [value, Nat.mul_eq]
      push_cast
      rw [div_mul_div_comm]
    | _ => exact scale_value g n d _
  | _ =>
    cases b with
    | const g' n' d' => exact (scale_value g' n' d' _).trans (mul_comm _ _)
    | _ => rfl
theorem isZero_value {a : Ex} (h : a.isZero = true) : a.value v = 0 := by
  cases a <;> first | exact const_zero h | cases h
end Ex
end
def mono (μ : ℕ → ℝ) (m : List ℕ) : ℝ := (m.map μ).prod
theorem order_one : ∀ {l m : List ℕ}, order l m = 1 → l = m := by
  intro l
  induction l with
  | nil => intro m h; cases m <;> simp_all [order]
  | cons a l ih =>
    intro m h
    cases m with
    | nil => simp [order] at h
    | cons b m =>
      rw [order] at h
      rcases hab : Nat.beq a b with _ | _
      · rw [hab, sel_false] at h
        rcases hb : Nat.blt a b with _ | _ <;> rw [hb] at h <;> cases h
      · rw [hab, sel_true] at h
        rw [Nat.eq_of_beq_eq_true hab, ih h]
namespace Poly
variable {v : Env ℝ} {μ : ℕ → ℝ}
def value (v : Env ℝ) (μ : ℕ → ℝ) (p : Poly) : ℝ := (p.map fun t => t.2.value v * mono μ t.1).sum
@[simp] theorem value_nil : value v μ [] = 0 := rfl
@[simp] theorem value_cons (m : List ℕ) (T : Ex) (p : Poly) :
    value v μ ((m, T) :: p) = T.value v * mono μ m + value v μ p := by simp [value]
theorem cons_value (m : List ℕ) (T : Ex) (p : Poly) :
    value v μ (cons m T p) = T.value v * mono μ m + value v μ p := by
  rw [cons]
  rcases h : T.isZero with _ | _
  · rw [sel_false, value_cons]
  · rw [sel_true, Ex.isZero_value h, zero_mul, zero_add]
theorem addTo_value (m : List ℕ) (T : Ex) (p : Poly) (f : Poly → Poly)
    (hf : ∀ q, value v μ (f q) = value v μ p + value v μ q) (q : Poly) :
    value v μ (addTo m T p f q) = value v μ ((m, T) :: p) + value v μ q := by
  induction q with
  | nil => simp [addTo]
  | cons t q ih =>
    obtain ⟨m', T'⟩ := t
    rw [addTo]
    split
    · rw [value_cons, hf, value_cons, value_cons]; ring
    · rename_i h
      rw [cons_value, Ex.plus_value, hf, value_cons, value_cons, order_one h]; ring
    · rw [value_cons, ih, value_cons, value_cons]; ring
theorem add_value (p q : Poly) : value v μ (p.add q) = value v μ p + value v μ q := by
  induction p generalizing q with
  | nil => simp [add]
  | cons t p ih => exact addTo_value _ _ _ _ ih q
theorem put_value (a : ℕ) (l : List ℕ) : mono μ (put a l) = μ a * mono μ l := by
  induction l with
  | nil => simp [put, mono]
  | cons b l ih =>
    rw [put]
    rcases Nat.blt a b with _ | _
    · rw [sel_false]; simp [mono]
    · rw [sel_true]
      simp only [mono, List.map_cons, List.prod_cons] at ih ⊢
      rw [ih]; ring
theorem join_value (l m : List ℕ) : mono μ (join l m) = mono μ l * mono μ m := by
  induction l with
  | nil => simp [join, mono]
  | cons a l ih => rw [join, put_value, ih]; simp [mono, mul_assoc]
theorem shift_value (m : List ℕ) (T : Ex) (q : Poly) :
    value v μ (shift m T q) = T.value v * mono μ m * value v μ q := by
  induction q with
  | nil => simp [shift]
  | cons t q ih =>
    obtain ⟨m', T'⟩ := t
    rw [shift, cons_value, ih, Ex.times_value, join_value, value_cons]; ring
theorem mul_value (p q : Poly) : value v μ (p.mul q) = value v μ p * value v μ q := by
  induction p with
  | nil => simp [mul]
  | cons t p ih =>
    obtain ⟨m, T⟩ := t
    rw [mul, add_value, shift_value, ih, value_cons]; ring
end Poly
section
variable {κ : Type} {N : Names κ} {rule : κ → Rule κ} {V : κ → ℝ} {v : Env ℝ} {μ : ℕ → ℝ}
def Rule.value (V : κ → ℝ) : Rule κ → ℝ
  | .key k => V k
  | .num g n d => sgn g n / d
  | .add a b => a.value V + b.value V
  | .mul a b => a.value V * b.value V
  | .inv a => (a.value V)⁻¹
def Dict.Good (V : κ → ℝ) (v : Env ℝ) (μ : ℕ → ℝ) : Dict κ → Prop
  | .leaf l => ∀ c ∈ l, V c.1 = c.2.value v μ
  | .node a b => a.Good V v μ ∧ b.Good V v μ
namespace Dict
theorem good_empty (n : ℕ) : (empty n : Dict κ).Good V v μ := by
  induction n with
  | zero => intro c h; cases h
  | succ n ih => exact ⟨ih, ih⟩
theorem look_spec {k : κ} {p : Poly} : ∀ {l : List (κ × Poly)}, (∀ c ∈ l, V c.1 = c.2.value v μ) →
    look N k l = some p → V k = p.value v μ := by
  intro l
  induction l with
  | nil => intro _ h; cases h
  | cons c l ih =>
    intro hl h
    rw [look] at h
    rcases hs : N.same c.1 k with _ | _
    · rw [hs, sel_false] at h
      exact ih (fun c hc => hl c (List.mem_cons_of_mem _ hc)) h
    · rw [hs, sel_true] at h
      cases h
      rw [← N.spec _ _ hs]
      exact hl c List.mem_cons_self
theorem get_spec {D : Dict κ} (hD : D.Good V v μ) {k : κ} {p : Poly} (h : D.get N k = some p) :
    V k = p.value v μ := by
  rw [get, force_eq] at h
  generalize N.code k = n at h
  induction D generalizing n with
  | leaf l => exact look_spec hD h
  | node a b iha ihb =>
    rw [find, force_eq] at h
    rcases hb : Nat.beq (n.mod 2) 0 with _ | _
    · rw [hb, sel_false] at h; exact ihb hD.2 _ h
    · rw [hb, sel_true] at h; exact iha hD.1 _ h
theorem good_add {D : Dict κ} (hD : D.Good V v μ) {k : κ} {p : Poly} (h : V k = p.value v μ) :
    (D.add N k p).Good V v μ := by
  rw [add, force_eq]
  generalize N.code k = n
  induction D generalizing n with
  | leaf l =>
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact h
    · exact hD c hc
  | node a b iha ihb =>
    rw [insert, force_eq]
    rcases hb : Nat.beq (n.mod 2) 0 with _ | _
    · exact ⟨hD.1, ihb hD.2 _⟩
    · exact ⟨iha hD.1 _, hD.2⟩
end Dict
theorem Rule.poly_spec {D : Dict κ} (hD : D.Good V v μ) : ∀ {a : Rule κ} {p : Poly},
    a.poly N D = some p → a.value V = p.value v μ := by
  intro a
  induction a with
  | key k => intro p h; exact Dict.get_spec hD h
  | num g n d =>
    intro p h
    cases h
    rw [Poly.cons_value]; simp [value, Ex.value, mono]
  | add a b iha ihb =>
    intro p h
    rw [poly] at h
    split at h
    · cases h
    split at h
    · cases h
    cases h
    rename_i _ _ ha _ _ hb
    rw [value, iha ha, ihb hb, Poly.add_value]
  | mul a b iha ihb =>
    intro p h
    rw [poly] at h
    split at h
    · cases h
    split at h
    · cases h
    cases h
    rename_i _ _ ha _ _ hb
    rw [value, iha ha, ihb hb, Poly.mul_value]
  | inv a ih =>
    intro p h
    rw [poly] at h
    split at h
    · cases h
      rename_i ha
      rw [value, ih ha]; simp [Ex.value, mono]
    · cases h
def Lines.Hold (v : Env ℝ) (L : Lines) : Prop := ∀ c ∈ L, v.get 0 c.1 = c.2.value v
def Book (v : Env ℝ) (B : Env Ex) : Prop := ∀ (q : Path) (T : Ex), T.beq (B.get hole q) = true → T.beq hole = false →
  v.get 0 q = T.value v
variable {B : Env Ex}
theorem settle_spec {α : Type} (hB : Book v B) {k : Poly → List Path → Option α} {out : α} :
    ∀ {p : Poly} {Q : List Path} {f : Poly → Poly}, settle B k p Q f = some out →
      ∃ p' Q', p'.value v μ = p.value v μ ∧ k (f p') Q' = some out := by
  intro p
  induction p with
  | nil => intro Q f h; exact ⟨[], Q, rfl, h⟩
  | cons t p ih =>
    obtain ⟨m, T⟩ := t
    intro Q f h
    rw [settle.eq_def] at h
    simp only at h
    rcases hp : T.plain with _ | _
    · rw [hp, sel_false] at h
      split at h
      · cases h
      rename_i q Q'
      rcases hT : T.beq (B.get hole q) with _ | _
      · rw [hT, sel_false] at h; cases h
      rw [hT, sel_true] at h
      obtain ⟨p', Q₂, e, h⟩ := ih h
      refine ⟨_, Q₂, ?_, h⟩
      rw [Poly.value_cons, Poly.value_cons, e]
      rw [show (Ex.ref q).value v = v.get 0 q from rfl, hB q T hT (by cases T <;> first | rfl | cases hp)]
    · rw [hp, sel_true] at h
      obtain ⟨p', Q₂, e, h⟩ := ih h
      exact ⟨_, Q₂, by rw [Poly.value_cons, Poly.value_cons, e], h⟩
theorem tabulate_spec {α : Type} (hB : Book v B) {k : Dict κ → List Path → Option α} {out : α} :
    ∀ {l : List κ} {D : Dict κ} {Q : List Path}, (∀ a ∈ l, V a = (rule a).value V) → D.Good V v μ →
      tabulate N rule B k l D Q = some out → ∃ D' Q', D'.Good V v μ ∧ k D' Q' = some out := by
  intro l
  induction l with
  | nil => intro D Q _ hD h; exact ⟨D, Q, hD, h⟩
  | cons a l ih =>
    intro D Q hl hD h
    rw [tabulate] at h
    split at h
    · cases h
    rename_i p hp
    obtain ⟨p', Q₁, e, h⟩ := settle_spec (μ := μ) hB h
    have hp' : V a = p'.value v μ := by
      rw [hl a List.mem_cons_self, Rule.poly_spec hD hp, e]
    exact ih (fun b hb => hl b (List.mem_cons_of_mem _ hb)) (Dict.good_add (N := N) hD hp') h
def Places.value (v : Env ℝ) (μ : ℕ → ℝ) (p : Places) : ℝ := (p.map fun t => v.get 0 t.2 * mono μ t.1).sum
@[simp] theorem Places.value_cons (m : List ℕ) (q : Path) (p : Places) :
    Places.value v μ ((m, q) :: p) = v.get 0 q * mono μ m + Places.value v μ p := by simp [Places.value]
theorem place_spec {α : Type} (hB : Book v B) {k : Places → List Path → Option α} {out : α} :
    ∀ {p : Poly} {Q : List Path} {f : Places → Places}, place B k p Q f = some out →
      ∃ r Q', Places.value v μ r = p.value v μ ∧ k (f r) Q' = some out := by
  intro p
  induction p with
  | nil => intro Q f h; exact ⟨[], Q, rfl, h⟩
  | cons t p ih =>
    obtain ⟨m, T⟩ := t
    intro Q f h
    rw [place.eq_def] at h
    simp only at h
    split at h
    · obtain ⟨r, Q', e, h⟩ := ih h
      exact ⟨_, Q', by rw [Places.value_cons, Poly.value_cons, e]; rfl, h⟩
    · rename_i hr
      split at h
      · cases h
      rename_i q Q₁
      rcases hT : T.beq (B.get hole q) with _ | _
      · rw [hT, sel_false] at h; cases h
      rw [hT, sel_true] at h
      obtain ⟨r, Q', e, h⟩ := ih h
      refine ⟨_, Q', ?_, h⟩
      rw [Places.value_cons, Poly.value_cons, e, hB q T hT (by cases T <;> first | rfl | exact absurd rfl (hr _))]
theorem layout_spec {α : Type} (hB : Book v B) {D : Dict κ} (hD : D.Good V v μ)
    {k : List Places → Option α} {out : α} : ∀ {l : List (Rule κ)} {Q : List Path}
      {f : List Places → List Places}, layout N B D k l Q f = some out →
      ∃ rs, rs.map (Places.value v μ) = l.map (·.value V) ∧ k (f rs) = some out := by
  intro l
  induction l with
  | nil => intro Q f h; exact ⟨[], rfl, h⟩
  | cons a l ih =>
    intro Q f h
    rw [layout] at h
    split at h
    · cases h
    rename_i p hp
    obtain ⟨r, Q', er, h⟩ := place_spec (μ := μ) hB h
    obtain ⟨rs, ers, h⟩ := ih h
    refine ⟨r :: rs, ?_, h⟩
    rw [List.map_cons, List.map_cons, ers, er, Rule.poly_spec hD hp]
end
end Checker
end
end

