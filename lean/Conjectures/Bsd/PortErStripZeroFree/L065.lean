import Conjectures.Bsd.PortErStripZeroFree.L053
import Conjectures.Bsd.PortErStripZeroFree.L061

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Theta/Bubble/BlockMatrixSize.lean
section
noncomputable section
namespace GaussianFoundations.Theta.Bubble
open Reduction NumberField Filter
open Lin.Sub hiding map_one
open Ideles (Place pnorm)
open scoped Nat
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] (𝓜 : LargeMatrices K L) {ι κ : Type} {a : Big K κ ι} {p : Place K}

theorem log_pnorm_pos (p : Place K) : 0 < Real.log (pnorm p) := Real.log_pos (mod_cast Ideles.one_lt_pnorm p)

theorem abs_le_of_valuation {x : K} {k : ℤ} (h : p.valuation K x ≤ .exp k) : Spot.abs (some p) x ≤ Real.exp (k * Real.log (pnorm p)) := by
  rw [mul_comm, Real.exp_mul, Real.exp_log (Ideles.pnorm_pos p), Real.rpow_intCast]
  have := (WithZeroMulInt.toNNReal_strictMono (HeightOneSpectrum.one_lt_absNorm_nnreal p)).monotone h
  rw [WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero] at this
  exact NNReal.coe_le_coe.2 this

theorem house_term (j r t e : ℕ) (c : K) : house ((-1) ^ j * r.choose t * c ^ e) ≤ 2 ^ r * house c ^ e := by
  rw [mul_assoc]
  refine (house_mul_le ..).trans ?_
  rw [house_nat_mul, house_pow, house_pow, show house (-1 : K) = 1 by simp [house], one_pow, one_mul]
  exact mul_le_mul_of_nonneg_right (mod_cast r.choose_le_two_pow t) (pow_nonneg (house_nonneg c) e)

theorem valuation_natCast (p : Place K) (n : ℕ) : p.valuation K n ≤ 1 := by simpa using p.valuation_le_one (K := K) n

theorem valuation_term (p : Place K) (j r t e : ℕ) (c : K) : p.valuation K ((-1) ^ j * r.choose t * c ^ e) ≤ p.valuation K c ^ e := by
  simpa using mul_le_of_le_one_left' (valuation_natCast p _)

theorem eventually_abs_le (c : K) : ∀ᶠ D : Spot K →₀ ℝ in atTop, ∀ v : Spot K, v.abs c ≤ Real.exp (D v) := by
  have f : (Function.support fun v : Spot K => Real.log (max 1 (v.abs c))).Finite := by
    refine (((IsDedekindDomain.HeightOneSpectrum.Support.finite (𝓞 K) c).image some).insert none).subset ?_
    rintro (_ | p) h
    · simp
    · refine .inr ⟨p, show 1 < p.valuation K c from not_le.1 fun l => h ?_, rfl⟩
      have := abs_le_of_valuation (k := 0) l; simp_all
  filter_upwards [eventually_ge_atTop (.ofSupportFinite _ f)] with D h v
  exact (le_max_right 1 _).trans ((Real.log_le_iff_le_exp (by simp)).1 (h v))

theorem admissible_of_terms {σ : Type} [Finite σ] (c : σ → K) (M : ℕ)
    (h : ∀ n k i, ∃ s, ∃ j r t e : ℕ, a n k i = (-1) ^ j * r.choose t * c s ^ e ∧ r ≤ M * n ! ∧ e ≤ M * n !) : Admissible a := by
  obtain ⟨D, p, h2, hc⟩ := ((eventually_ge_atTop 0).and ((eventually_abs_le (2 : K)).and
    (eventually_all.2 fun s => eventually_abs_le (c s)))).exists
  refine ⟨(2 * M : ℝ) • D, fun v n k i => ?_⟩
  obtain ⟨s, j, r, t, e, q, hr, he⟩ := h n k i
  have o : 1 ≤ Real.exp (D v) := Real.one_le_exp (p v)
  calc v.abs (a n k i) ≤ Real.exp (D v) ^ r * v.abs (c s) ^ e := by
        rw [q]; cases v
        · refine (pow_le_pow_left₀ (house_nonneg _) (house_term ..) _).trans ?_
          rw [mul_pow, pow_right_comm, pow_right_comm _ e]
          refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) (pow_nonneg (Spot.abs_nonneg none _) _)
          simpa [Spot.abs, show house (2 : K) = 2 by simpa using house_intCast (K := K) 2] using h2 none
        · simp only [Spot.abs, map_mul, map_pow, map_neg_eq_map, map_one, one_pow, one_mul]
          gcongr; exact (HeightOneSpectrum.adicAbv_natCast_le_one ..).trans (one_le_pow₀ o)
    _ ≤ Real.exp (D v) ^ (M * n !) * Real.exp (D v) ^ (M * n !) :=
      mul_le_mul (pow_le_pow_right₀ o hr) ((pow_le_pow_left₀ (v.abs_nonneg _) (hc s v) _).trans (pow_le_pow_right₀ o he))
        (pow_nonneg (v.abs_nonneg _) _) (by positivity)
    _ = _ := by rw [← pow_add, ← Real.exp_nat_mul]; simp; ring

variable [Fintype ι] [Fintype κ] {D : Spot K →₀ ℝ}

theorem rel_plot (x y) : (plot 𝓜 a).Rel x y ↔ op 𝓜 a x = y := mem_plot
theorem bundle_plot : Bdl (plot 𝓜 a) := class_plot 𝓜.bdl_graph

theorem deg_plot (h : ∀ (v : Spot K) n k i, v.abs (a n k i) ≤ Real.exp (D v * n !)) :
    deg (Sum.elim (fun _ => 0) fun _ => Finsupp.linearCombination ℝ 𝓜.div D) (plot 𝓜 a) = 0 := by
  let f : L.Map ι κ := ⟨op 𝓜 a, _, rel_plot 𝓜⟩
  have r b x y : (𝓜.graph b).Rel x y ↔ (fun _ => 𝓜.act b (x ())) = y := by simp [Lin.Sub.Rel, 𝓜.mem_graph, funext_iff, Unique.forall_iff]
  let g b : L.Map Unit Unit := ⟨_, _, r b⟩
  have m : f.Mor (fun _ => 0) fun _ => Finsupp.linearCombination ℝ 𝓜.div D := by
    refine .of_entries (a := fun k i => g (block a k i)) (fun k i => ?_) fun _ _ => rfl
    rw [Lin.Map.mor_iff, show (g (block a k i)).graph = 𝓜.graph _ from rel_ext fun _ _ => Lin.Map.rel_graph.trans (r ..).symm, 𝓜.deg_graph]
    · simp [𝓜.bdl_graph]
    · exact fun v c l => .of_forall fun n _ _ => by rw [block_val ⟨D, h⟩]; exact (h ..).trans (by gcongr)
  rw [← show f.graph = plot 𝓜 a from rel_ext fun _ _ => Lin.Map.rel_graph.trans (rel_plot ..).symm, m.deg_eq]; simp

theorem ht_image_le {b : ℝ} (hb : 0 ≤ b) (h : ∀ n k i, house (a n k i) ≤ Real.exp (b * n !))
    (h' : ∀ (p : Place K) n k i, p.valuation K (a n k i) ≤ 1) : ht (image 𝓜 a ⊤) ≤ Nat.card ι * (Module.finrank ℚ K * b) := by
  have d := deg_plot 𝓜 (a := a) (D := .single none (Module.finrank ℚ K * b)) fun v n k i => by
    cases v
    · rw [Finsupp.single_eq_same, mul_assoc, Real.exp_nat_mul]; exact pow_le_pow_left₀ (house_nonneg _) (h ..) _
    · simpa using abs_le_of_valuation (k := 0) (h' _ n k i)
  rw [deg, sub_eq_zero, Finsupp.linearCombination_single] at d
  rw [image, Lin.Sub.comap_top, inf_top_eq]
  refine (ht_map_le _ (bundle_plot 𝓜)).trans (d.ge.trans ((vol_mono (D' := fun _ => (Module.finrank ℚ K * b) • 𝓜.div none) ?_ _).trans ?_))
  · rintro (_ | _); exacts [prime_nonneg _ _ (by positivity), le_rfl]
  · simp [rk_graph (rel_plot 𝓜), 𝓜.divisorDegree_div]

private theorem exists_poles (ha : Admissible a) (e : ℕ) (h : ∀ n k i, p.valuation K (a n k i) ≤ .exp (-(e * n !))) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ∃ U, U ⊓ Δ • 𝓜.div p = 0 ∧ deg (Sum.elim (fun _ => 0) fun _ => U - (e * Real.log (pnorm p)) • 𝓜.div p) (plot 𝓜 a) = 0 := by
  classical
  obtain ⟨D, hD⟩ := ha
  refine ⟨Finsupp.linearCombination ℝ 𝓜.div ((D ⊔ 0).erase p), ?_, ?_⟩
  · rw [inf_comm]
    refine inf_sum_eq_zero (prime_nonneg _ _ hΔ) fun v m => ?_
    have n : v ≠ p := by rintro rfl; simp at m
    exact prime_inf _ hΔ (by simp [n]) n.symm
  · have := deg_plot 𝓜 (a := a) (D := (D ⊔ 0).erase (some p) - .single (some p) (e * Real.log (pnorm p))) fun v n k i => by
      obtain rfl | n := eq_or_ne v p
      · exact (abs_le_of_valuation (h ..)).trans (by simp; linarith)
      · exact (hD ..).trans (by gcongr; simp [n])
    rwa [map_sub, Finsupp.linearCombination_single] at this

variable [Reductions L] {Δ : ℝ}

theorem reduces (ha : Admissible a) (h : ∀ n k i, p.valuation K (a n k i) ≤ 1) (hΔ : 0 < Δ) :
    ∃ u, Reduces (red (Δ • 𝓜.div p)) (op 𝓜 a) u := by
  obtain ⟨U, i, d⟩ := exists_poles 𝓜 ha 0 (p := p) (by simpa using h) hΔ.le
  exact ⟨_, reduces_of_deg (rel_plot 𝓜) (bundle_plot 𝓜) (d.trans (by simp)) i (fun _ => neg_nonpos.2 (i ▸ inf_le_left)) (by simp)⟩

theorem reduces_zero (ha : Admissible a) {e : ℕ} (h : ∀ n k i, p.valuation K (a n k i) ≤ .exp (-(e * n !))) (hΔ : 0 < Δ)
    (l : Δ ≤ e * Real.log (pnorm p)) : Reduces (red (Δ • 𝓜.div p)) (op 𝓜 a) fun _ => 0 := by
  obtain ⟨U, i, d⟩ := exists_poles 𝓜 ha e h hΔ.le
  refine reduces_zero_of_deg (rel_plot 𝓜) (bundle_plot 𝓜) (d.trans (by simp)) i (fun _ => neg_nonpos.2 (i ▸ inf_le_left))
    (fun _ => sub_le_sub_left (sub_nonneg.1 ?_) _) (posDiv_prime _ _ hΔ)
  exact (prime_nonneg 𝓜.toPrimeDivisors p (sub_nonneg.2 l)).trans_eq (sub_smul _ _ (𝓜.div p))

end GaussianFoundations.Theta.Bubble
end
end

-- Theta/Bubble/CauchyMatrix.lean
section
noncomputable section
namespace GaussianFoundations.Theta.Bubble
open Lin.Sub hiding map_one
open NumberField
open Ideles (Place IsRadius)
open scoped Classical Nat
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] (𝓜 : LargeMatrices K L) {ι κ : Type} {T : Finset K} {m α N : ℕ}

theorem index_lt (i : Fin m × Fin N) : index i < m * N := by have := i.1.2; have := i.2.2; unfold index; nlinarith

theorem index_inj {i j : Fin m × Fin N} : index i = index j ↔ i = j := by
  rw [← finProdFinEquiv.apply_eq_iff_eq, Fin.ext_iff]; simp [index, mul_comm, add_comm]

theorem block_eq {a : Big K κ ι} {k i} (b : Large K) (h : ∀ n p q, a n (k, p) (i, q) = b.1 n p q) : block a k i = b := by
  have e : (fun n => (a n).submatrix (k, ·) (i, ·)) = b.1 := by ext; exact h ..
  simp [block, e]

theorem op_single [Fintype ι] {a : Big K κ ι} {k} (i) (h : ∀ j ≠ i, ∀ n p q, a n (k, p) (j, q) = 0) (x) :
    op 𝓜 a x k = 𝓜.act (block a k i) (x i) :=
  Fintype.sum_eq_single i fun j n => by rw [block_eq 0 (h j n), map_zero]; rfl

theorem cauchy_cases {ρ : K} {n} (P : K → Prop) (zero : P 0) (one : P 1)
    (h : ∀ a b : T, a ≠ b → ∀ j t : ℕ, ∀ e ≤ m * n !, P ((-1) ^ j * (e - 1).choose t * (ρ / (a - b)) ^ e)) (a b) :
    P (cauchy T ρ m α n a b) := by
  simp only [cauchy, Matrix.of_apply]; split_ifs with e
  exacts [one, zero, zero, h _ _ e _ _ _ ((Nat.sub_le ..).trans (index_lt _).le)]

theorem admissible_of_cauchy (ρ : K) {c : Big K _ _} (h : ∀ n a b, c n a b = cauchy T ρ m α n a b ∨ c n a b = 0) : Admissible c := by
  refine admissible_of_terms (fun s : T × T => ρ / (s.1 - s.2)) m fun n a b => ?_
  let P (x : K) := ∃ s : T × T, ∃ j r t e : ℕ, x = (-1) ^ j * r.choose t * (ρ / (s.1 - s.2)) ^ e ∧ r ≤ m * n ! ∧ e ≤ m * n.factorial
  have z : P 0 := ⟨(a.1.1, b.1.1), 0, 0, 1, 0, by simp⟩
  obtain e | e := h n a b <;> rw [e]
  exacts [cauchy_cases P z ⟨(a.1.1, b.1.1), 0, 0, 0, 0, by simp⟩ (fun a b _ j t e l => ⟨(a, b), j, _, t, e, rfl, by omega, l⟩) .., z]

theorem admissible_cauchy (ρ : K) : Admissible (cauchy T ρ m α) := admissible_of_cauchy ρ fun _ _ _ => .inl rfl

theorem op_cauchy (ρ : K) (h : α ≤ m) (x) (a : T × Fin α) : op 𝓜 (cauchy T ρ m α) x (a.1, a.2.castLE h) = x a := by
  have e n p q b : cauchy T ρ m α n ((a.1, a.2.castLE h), p) (b, q) = if a = b ∧ p = q then 1 else 0 := by
    have : index (a.2.castLE h, p) = index (a.2, p) := rfl
    simp [cauchy, this, index_lt, index_inj, Prod.ext_iff, ite_and]
  rw [op_single 𝓜 a fun j n => by simp [e, n.symm], block_eq 1 (by simp [e, Matrix.one_apply]), map_one]; rfl

variable {ρ : Kˣ} {r : ℝ}

theorem valuation_cauchy (h : IsRadius T ρ r) (p : Place K) (n) : ∀ a b, p.valuation K (cauchy T ρ m α n a b) ≤ 1 :=
  cauchy_cases (p.valuation K · ≤ 1) (by simp) (by simp) fun a b n _ _ _ _ => (valuation_term ..).trans <|
    pow_le_one' (p.valuation_le_one (K := K) ⟨_, (h a a.2 b b.2 (mod_cast n)).1⟩) _

theorem bundle_fractions (ρ : K) : Bdl (fractions 𝓜 T ρ m α) := class_image 𝓜.bdl_graph (Class.top _)

theorem ht_fractions (h : IsRadius T ρ r) (p : 0 ≤ r) (l : α ≤ m) : ht (fractions 𝓜 T ρ m α) ≤ Module.finrank ℚ K * r * m ^ 2 * T.card := by
  refine (ht_image_le 𝓜 (b := r * m) (by positivity) (fun n => ?_) (valuation_cauchy h)).trans ?_
  · refine cauchy_cases (house · ≤ _) (by simp [house, Real.exp_nonneg]) (by simp [house]; positivity) fun a b ne j t e l => ?_
    have : house (ρ / (a - b) : K) ≤ Real.exp r / 2 :=
      (canonicalEmbedding.norm_le_iff ..).2 fun f => (h a a.2 b b.2 (mod_cast ne)).2 (.mk f)
    have := house_nonneg (ρ / (a - b) : K)
    calc _ ≤ 2 ^ e * (Real.exp r / 2) ^ e := (house_term ..).trans (by gcongr <;> simp)
      _ = Real.exp (r * e) := by rw [← mul_pow, mul_comm r, Real.exp_nat_mul]; congr; ring
      _ ≤ _ := by rw [mul_assoc]; gcongr; exact_mod_cast l
  · grw [Nat.card_prod, Nat.card_fin, l]; simp; linarith

def rescale (T : Finset K) (m : ℕ) (u : K) : Big K (T × Fin m) (T × Fin m) := fun _ => .diagonal fun a => u ^ index (a.1.2, a.2)

theorem admissible_rescale (u : K) : Admissible (rescale T m u) := admissible_of_terms (fun _ : Unit => u) m fun n a b => by
  obtain rfl | n := eq_or_ne a b
  exacts [⟨(), 0, 0, 0, index (a.1.2, a.2), by simp [rescale, (index_lt _).le]⟩, ⟨(), 0, 0, 1, 0, by simp [rescale, n]⟩]

theorem op_rescale (u : K) (x a) : op 𝓜 (rescale T m u) x a = 𝓜.act (block (rescale T m u) a a) (x a) :=
  op_single 𝓜 a (fun j n => by simp [rescale, n.symm]) x

theorem op_rescale_inv {u : K} (h : u ≠ 0) (x) : op 𝓜 (rescale T m u⁻¹) (op 𝓜 (rescale T m u) x) = x := by
  rw [← op_mul (admissible_rescale _) (admissible_rescale _)]; ext a
  rw [op_single 𝓜 a fun j n => by simp [rescale, n.symm], block_eq 1 (by simp +contextual [rescale, h, Matrix.one_apply, Matrix.diagonal_apply]), map_one]; rfl

theorem rescale_mem (u ρ : K) {x} (h : x ∈ fractions 𝓜 T ρ m α) : op 𝓜 (rescale T m u) x ∈ fractions 𝓜 T (u * ρ) m α := by
  obtain ⟨x, -, rfl⟩ := mem_image.1 h
  refine mem_image.2 ⟨op 𝓜 (rescale T α u) x, trivial, ?_⟩
  rw [← op_mul (admissible_cauchy _) (admissible_rescale _), ← op_mul (admissible_rescale _) (admissible_cauchy _)]
  congr 2; ext n a b
  simp only [rescale, Matrix.mul_diagonal, Matrix.diagonal_mul, cauchy, Matrix.of_apply]
  split_ifs with _ e l
  · simp [e]
  · simp
  · simp
  · rw [← pow_sub_mul_pow u ((index_lt (b.1.2, b.2)).le.trans (not_lt.1 l)), mul_div_assoc, mul_pow]; ring

end GaussianFoundations.Theta.Bubble
end
end

-- Theta/Bubble/Layer.lean
section
noncomputable section
namespace GaussianFoundations.Theta.Bubble
open Lin.Sub Finset
open Ideles (IsRadius)
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] {𝓜 : LargeMatrices K L} {X : Line 𝓜} {m l k q i : ℕ} {a : K}

theorem mem_obey {x} : x ∈ X.obey m l ↔ ∀ p : X.pts × Fin m, (fun _ => x p) ∈ X.mark p.1 ∧ (X.mark p.1 = ⊤ → p.2 < l → x p = 0) := by
  refine Lin.Sub.mem_inter.trans (forall_congr' fun p => ?_)
  split <;> simp_all [funext_iff, -not_lt]

theorem neutral_obey : Neutral (X.obey m l) := Class.inter _ fun _ => Class.comap _ (by split; exacts [Class.bot _, X.neutral _])

theorem obey_inf_ker (h : l + k ≤ m) : X.obey m l ⊓ ker (X.window h) = X.obey m (l + k) := by
  apply GaussianFoundations.Lin.Sub.ext; intro x
  simp only [Lin.Sub.mem_inf, mem_obey, mem_comap, Lin.Sub.mem_bot, Line.window, Mat.pull_app, funext_iff]
  refine ⟨fun ⟨o, z⟩ p => ⟨(o p).1, fun t lt => (lt_or_ge p.2.1 l).elim ((o p).2 t) fun ge => ?_⟩,
    fun o => ⟨fun p => ⟨(o p).1, fun t _ => (o p).2 t (by omega)⟩, fun p => (o _).2 (X.mem_unmarkedPoints.1 p.1.2).2 (by simp)⟩⟩
  simpa [ge] using z (⟨p.1, by simpa⟩, ⟨p.2 - l, by omega⟩)

structure Fits (X : Line 𝓜) (l k q : ℕ) : Prop where
  lt : l * #X.unmarkedPoints + k * #X.pts < q * #X.pts
  le : q * #X.pts ≤ l * #X.unmarkedPoints + 4 * k * #X.pts

theorem exists_fits (X : Line 𝓜) (l : ℕ) (h : 0 < k) : ∃ q, ∀ Y : Line 𝓜, Y.pts.Nonempty → l * |Y.share - X.share| ≤ k → Fits Y l k q := by
  refine ⟨⌊l * X.share⌋₊ + 2 * k + 1, fun Y ne s => ?_⟩
  have n : (0 : ℝ) < #Y.pts := by positivity
  have e : (#Y.unmarkedPoints : ℝ) = Y.share * #Y.pts := (div_mul_cancel₀ _ n.ne').symm
  have := Nat.floor_le (a := l * X.share) (by unfold Line.share; positivity)
  have := Nat.lt_floor_add_one (l * X.share)
  have : (1 : ℝ) ≤ k := mod_cast h
  rw [← l.abs_cast, ← abs_mul, abs_le] at s
  generalize ⌊l * X.share⌋₊ = q at *
  constructor <;> rify <;> rw [e, ← mul_assoc, ← add_mul] <;> gcongr ?_ * _ <;> linarith

def gap (X : Line 𝓜) (m k : ℕ) (a : K) (i : ℕ) : ℝ := rk (X.value m a (i + 5 * k)) - rk (X.value m a i)

theorem sum_gap (X : Line 𝓜) (m k a) : ∑ i ∈ range m, gap X m k a i ≤ 5 * k := by
  have e := sum_range_add (fun i => rk (X.value m a i)) m (5 * k)
  rw [add_comm m, sum_range_add] at e
  have := sum_le_sum (s := range (5 * k)) fun i _ => rk_le_one (X.value m a (m + i))
  simp only [gap, sum_sub_distrib, add_comm _ (5 * k)]
  simp at this; linarith [sum_nonneg (s := range (5 * k)) fun i _ => rk_nonneg (X.value m a i)]

theorem sum_shift {f : ℕ → ℝ} (h : ∀ α, 0 ≤ f α) (m q) : ∑ i ∈ range m, (if i + q < m then f (i + q) else 0) ≤ ∑ α ∈ range m, f α := by
  rw [← sum_filter, ← sum_image (add_left_injective q).injOn]
  exact sum_le_sum_of_subset_of_nonneg (by simp [image_subset_iff]) fun _ _ _ => h _

theorem exists_graded {ι : Type} [Finite ι] (lo hi : ι → L.Sub Unit) (s : Finset ι) {B : L.Sub ι} (b : Bdl B)
    (h : ∀ i ∈ s, ∀ x ∈ lo i, Pi.single i (x ()) ∈ B) (h' : ∀ x ∈ B, ∀ i, (fun _ => x i) ∈ hi i) :
    ∃ G : ι → L.Sub Unit, (∀ i ∈ s, Bdl (G i) ∧ lo i ≤ G i ∧ G i ≤ hi i) ∧ ∑ i ∈ s, ht (G i) ≤ ht B := by
  induction s using Finset.induction_on generalizing B with
  | empty => exact ⟨lo, by simp, ht_nonneg b⟩
  | insert i s n ih =>
    let f : Mat ι Unit := .pull fun _ => i
    have ne j (m : j ∈ s) : j ≠ i := fun e => n (e ▸ m)
    rw [forall_mem_insert] at h
    obtain ⟨G, g, l⟩ := ih (B := B ⊓ ker f) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) (fun j m x hx => ⟨h.2 j m x hx, by simp [f, ne j m, funext_iff]⟩) fun x m => h' x m.1
    refine ⟨Function.update G i (B.map f), forall_mem_insert .. |>.2 ⟨?_, fun j m => by simpa [ne j m] using g j m⟩, ?_⟩
    · rw [Function.update_self]
      exact ⟨Bdl.map b, fun x m => ⟨_, h.1 x m, by simp [f]⟩, map_le_iff.2 fun x m => by simpa [f] using h' x m i⟩
    · rw [sum_insert n, Function.update_self, sum_congr rfl fun j m => by rw [Function.update_of_ne (ne j m)]]; linarith [ht_exact f b]

variable [Lines 𝓜] (ρ : Kˣ)

theorem value_le : X.value m a i ≤ X.value m a (i + k) := Lines.step_mono X m a (by gcongr; omega)
theorem gap_nonneg : 0 ≤ gap X m k a i := sub_nonneg.2 (rk_mono value_le)

namespace Fits
variable (f : Fits X l k q) (h : l + k ≤ m)
include f

theorem le_layer (t : i + q ≤ m) :
    (pi fun a : X.unmarkedPoints => (X.value m a i).pow (Fin k)) ≤ (fractions 𝓜 X.pts ρ m (i + q) ⊓ X.obey m l).map (X.window h) :=
  Lines.le_layer X h ρ.ne_zero t (by linarith [f.lt])

theorem layer_le (t : i + q ≤ m) :
    (fractions 𝓜 X.pts ρ m (i + q) ⊓ X.obey m l).map (X.window h) ≤ pi fun a : X.unmarkedPoints => (X.value m a (i + 5 * k)).pow (Fin k) :=
  (Lines.layer_le X h ρ.ne_zero t).trans <| pi_mono fun _ => pow_mono <| Lines.step_mono X m _ <| by
    have := f.lt; have := f.le; simp only [add_mul, mul_assoc] at *; omega

include h in
theorem gap_eq (t : m ≤ i + q) (r : a ∈ X.unmarkedPoints) : gap X m k a i = dist (X.value m a i) ⊤ := by
  rw [gap, dist_of_le le_top, Line.value, Lines.step_eq_top X (X.mem_unmarkedPoints.1 r).2]
  rw [Nat.mul_sub, Nat.sub_le_iff_le_add]
  linarith [f.le, Nat.mul_le_mul_right #X.pts t, Nat.mul_le_mul_right #X.unmarkedPoints h, (k * #X.pts).zero_le, (k * #X.unmarkedPoints).zero_le]

end Fits

theorem exists_low (X : Line 𝓜) {ρ r} (m : ℕ) (R : IsRadius X.pts ρ r) (p : 0 ≤ r) : ∃ B : K → ℕ → L.Sub Unit, (∀ a i, Bdl (B a i)) ∧
    (∀ a ∈ X.unmarkedPoints, ∑ i ∈ range m, dist (B a i) (X.value m a i) ≤ 5) ∧
    ∑ a ∈ X.unmarkedPoints, ∑ i ∈ range m, ht (B a i) ≤ Module.finrank ℚ K * r * m ^ 2 * #X.pts := by
  obtain rfl | hm := m.eq_zero_or_pos
  · exact ⟨⊤, by simp⟩
  obtain e | ne := X.pts.eq_empty_or_nonempty
  · exact ⟨⊤, by simp [e]⟩
  let S α l := fractions 𝓜 X.pts ρ m α ⊓ X.obey m l
  have b α l : Bdl (S α l) := Bdl.inf (bundle_fractions ..) neutral_obey.1
  obtain ⟨l, hl, low⟩ := exists_le_of_sum_le (nonempty_range_iff.2 hm.ne') (f := fun l => ∑ α ∈ range m, (ht (S α l) - ht (S α (l + 1)))) <|
    sum_comm.trans_le <| sum_le_sum fun α h => (sum_range_sub' ..).trans_le <| (sub_le_self _ (ht_nonneg (b α m))).trans <|
      (ht_inf_neutral (bundle_fractions ..) neutral_obey).trans (ht_fractions 𝓜 R p (mem_range_le h))
  replace hl : l + 1 ≤ m := mem_range.1 hl
  have ex α : ht ((S α l).map (X.window hl)) ≤ ht (S α l) - ht (S α (l + 1)) := by
    have := ht_exact (X.window hl) (b α l); rw [inf_assoc, obey_inf_ker] at this; linarith
  obtain ⟨q, f⟩ := exists_fits X l one_pos
  specialize f X ne (by simp)
  have H i : ∃ B : K → L.Sub Unit, (∀ a, Bdl (B a)) ∧ (∀ a ∈ X.unmarkedPoints, dist (X.value m a i) (B a) ≤ gap X m 1 a i) ∧
      ∑ a ∈ X.unmarkedPoints, ht (B a) ≤ if i + q < m then ht ((S (i + q) l).map (X.window hl)) else 0 := by
    split_ifs with t; swap
    · exact ⟨⊤, by simp, fun a r => (f.gap_eq hl (not_lt.1 t) r).ge, by simp⟩
    obtain ⟨G, g, s⟩ := exists_graded (fun a => X.value m a.1 i) (fun a => X.value m a.1 (i + 5)) univ (Bdl.map (f := X.window hl) (b (i + q) l))
      (fun a _ x h => f.le_layer ρ hl t.le <| Lin.Sub.mem_pi.2 fun b => Lin.Sub.mem_pow.2 fun j => by
        obtain rfl | n := eq_or_ne (b, j) a <;> simp [*])
      fun x h a => Lin.Sub.mem_pow.1 (Lin.Sub.mem_pi.1 (f.layer_le ρ hl t.le h) a.1) a.2
    refine ⟨fun a => if h : a ∈ X.unmarkedPoints then G (⟨a, h⟩, 0) else ⊤, fun a => ?_, fun a r => ?_, ?_⟩
    · dsimp only; split; exacts [(g _ (mem_univ _)).1, Class.top _]
    · obtain ⟨-, lo, hi⟩ := g (⟨a, r⟩, 0) (mem_univ _)
      simp only [dite_eq_left r, dist_of_le lo, gap]; gcongr; simpa using rk_mono hi
    · rw [← sum_coe_sort]; simpa [Fintype.sum_prod_type, -Line.mem_unmarkedPoints] using s
  choose B bB d s using H
  refine ⟨fun a i => B i a, fun _ _ => bB .., fun a r => ?_, ?_⟩
  · simpa [dist_comm] using (sum_le_sum fun i _ => d i a r).trans (sum_gap X m 1 a)
  · exact sum_comm.trans_le <| (sum_le_sum fun i _ => s i).trans <| (sum_shift (fun α => ht_nonneg (Bdl.map (b α l))) m q).trans <|
      (sum_le_sum fun α _ => ex α).trans low

end GaussianFoundations.Theta.Bubble
end
end

-- Theta/Bubble/Defect.lean
section
noncomputable section
namespace GaussianFoundations.Theta.Bubble
open Lin.Sub Finset Reduction
open Ideles (Place IsRadius)

section
variable {L : Lin} [Ranked L] {ι κ : Type} [Finite ι] [Finite κ]

theorem dist_exact (f : Mat ι κ) (X Y : L.Sub ι) : dist (X.map f) (Y.map f) ≤ dist X Y - dist (X ⊓ ker f) (Y ⊓ ker f) := by
  have h := rk_mono (le_inf (map_mono f inf_le_left) (map_mono f (inf_le_right (a := X) (b := Y))))
  have e := rk_exact f (X ⊓ Y)
  rw [inf_inf_distrib_right, rk_inf_eq_dist, rk_inf_eq_dist X Y] at e
  linarith [rk_exact f X, rk_exact f Y, rk_inf_eq_dist (X.map f) (Y.map f)]

theorem rk_le_of_rel {R : L.Sub (ι ⊕ κ)} {X : L.Sub ι} {Y : L.Sub κ} (h : ∀ x ∈ X, ∃ y ∈ Y, R.Rel x y) (i : ∀ x, R.Rel x 0 → x = 0) :
    rk X ≤ rk Y :=
  calc rk X ≤ rk (R.relPreimage Y) := rk_mono fun x m => mem_relPreimage.2 (h x m)
    _ ≤ rk (Y.comap .snd ⊓ R) := rk_map_le ..
    _ = rk ((Y.comap .snd ⊓ R).map .snd) := .symm <| rk_map_eq fun x m z => by
      rw [Mat.pull_app] at z
      ext (j | j); exacts [congrFun (i _ (z ▸ mem_iff_rel.1 m.2)) j, congrFun z j]
    _ ≤ _ := rk_mono (map_le_iff.2 inf_le_left)

end

variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] [Reductions L] {𝓜 : LargeMatrices K L}
  (V : L.Div) (X : Line 𝓜) (ρ : Kˣ) (m α l : ℕ)

def solutions : (Red V).Sub (X.pts × Fin m) := red V (fractions 𝓜 X.pts ρ m α) ⊓ red V (X.obey m l)

def defect : ℝ := rk (solutions V X ρ m α l) - rk (fractions 𝓜 X.pts ρ m α ⊓ X.obey m l)

theorem defect_eq : defect V X ρ m α l = exc (solutions V X ρ m α l) (red V (fractions 𝓜 X.pts ρ m α ⊓ X.obey m l)) := by
  rw [defect, solutions, excess_of_ge₂ ((red V).inf_le ..), Spec.rk_eq]

theorem defect_nonneg : 0 ≤ defect V X ρ m α l := by simp [defect_eq]

variable {V X ρ m α l} {p : Place K} {Δ Δ' r : ℝ} {k : ℕ}

theorem solutions_inf_ker (h : l + k ≤ m) : solutions V X ρ m α l ⊓ ker (X.window h) = solutions V X ρ m α (l + k) := by
  rw [solutions, solutions, ← obey_inf_ker h, (Neutral.keeps neutral_obey V _).inf_ker, inf_assoc]

theorem defect_anti (h : 0 < Δ) (le : Δ ≤ Δ') : defect (Δ' • 𝓜.div p) X ρ m α l ≤ defect (Δ • 𝓜.div p) X ρ m α l := by
  simp only [defect, solutions, rk_inf_red (posDiv_prime 𝓜.toPrimeDivisors p h), rk_inf_red (posDiv_prime 𝓜.toPrimeDivisors p (h.trans_le le))]
  grw [distAt_smul_mono _ _ (𝓜.div_nonneg p) h le]

theorem sum_defect (R : IsRadius X.pts ρ r) (r0 : 0 ≤ r) (t : α ≤ m) (S : Finset (Place K)) (Δ : Place K → ℝ) (h : ∀ p ∈ S, 0 < Δ p) :
    ∑ p ∈ S, Δ p * defect (Δ p • 𝓜.div p) X ρ m α l ≤ Module.finrank ℚ K * r * m ^ 2 * #X.pts := by
  have H := liouville 𝓜.toPrimeDivisors (s := S.map .some) (Δ := (·.elim 0 Δ)) (by simpa using fun p m => (h p m).le)
    (bundle_fractions 𝓜 (α := α) (ρ : K)) (neutral_obey (X := X) (m := m) (l := l)).1
  rw [sum_map, neutral_obey.2, sum_congr rfl (g := fun p => 2 * (Δ p * defect (Δ p • 𝓜.div p) X ρ m α l)) fun p m => ?_, ← mul_sum] at H
  · linarith [ht_fractions 𝓜 R r0 t]
  · rw [defect, solutions, rk_inf_red (posDiv_prime _ _ (h p m))]; simp; ring

theorem defect_radius {ρ' : Kˣ} (h : 0 < Δ) (e : p.valuation K ρ' = p.valuation K ρ) :
    defect (Δ • 𝓜.div p) X ρ m α l ≤ defect (Δ • 𝓜.div p) X ρ' m α l := by
  have o (u : K) : ∀ x ∈ X.obey m l, op 𝓜 (rescale X.pts m u) x ∈ X.obey m l := fun x o => mem_obey.2 fun a => by
    have o := mem_obey.1 o a
    rw [op_rescale]; exact ⟨act_mem (X.off _) _ o.1, fun t lt => by rw [o.2 t lt, map_zero]⟩
  have f (ρ ρ' : Kˣ) : ∀ x ∈ fractions 𝓜 X.pts ρ m α, op 𝓜 (rescale X.pts m (ρ' / ρ : K)) x ∈ fractions 𝓜 X.pts ρ' m α := fun x h => by
    simpa using rescale_mem 𝓜 (ρ' / ρ : K) _ h
  have H (u : K) (e : p.valuation K u = 1) := reduces 𝓜 (p := p) (admissible_rescale (T := X.pts) (m := m) u)
    (fun n a b => by obtain rfl | n := eq_or_ne a b <;> simp [rescale, *]) h
  obtain ⟨u, r⟩ := H (ρ' / ρ) (by simp [e])
  obtain ⟨v, s⟩ := H (ρ' / ρ)⁻¹ (by simp [e])
  have i := s.comp r
  simp only [op_rescale_inv 𝓜 (div_ne_zero ρ'.ne_zero ρ.ne_zero)] at i
  replace i : Function.LeftInverse v u := congrFun (i.unique .id)
  have g := r.rel_iff (rel_plot 𝓜)
  refine sub_le_sub (rk_le_of_rel (fun x m => ⟨u x, ⟨r.mapsTo (f ρ ρ') x m.1, r.mapsTo (o _) x m.2⟩, (g ..).2 rfl⟩)
    fun x z => i.injective (((g ..).1 z).trans ((g ..).1 .zero).symm)) <|
    rk_le_of_rel (fun x m => ⟨_, ⟨f ρ' ρ x m.1, o _ x m.2⟩, (rel_plot ..).2 rfl⟩) fun x z => ?_
  rw [← op_rescale_inv 𝓜 (div_ne_zero ρ.ne_zero ρ'.ne_zero) x, (rel_plot ..).1 z, map_zero]

theorem dist_layer [Lines 𝓜] {q i : ℕ} (f : Fits X l k q) (h : l + k ≤ m) (t : i + q ≤ m) :
    dist ((solutions V X ρ m (i + q) l).map (X.window h)) (pi fun a : X.unmarkedPoints => (red V (X.value m a i)).pow (Fin k)) ≤
      defect V X ρ m (i + q) l + defect V X ρ m (i + q) (l + k) + k * ∑ a ∈ X.unmarkedPoints, gap X m k a i := by
  let S := fractions 𝓜 X.pts ρ m (i + q) ⊓ X.obey m l
  refine (dist_triangle _ (red V (S.map (X.window h))) _).trans (add_le_add ?_ ?_)
  · have e := rk_exact (X.window h) S
    have e' := rk_exact (X.window h) (solutions V X ρ m (i + q) l)
    rw [inf_assoc, obey_inf_ker] at e
    rw [solutions_inf_ker] at e'
    rw [dist_eq_two_mul_excess, Spec.rk_eq]
    grw [excess_mono₃ le_rfl ((red V).map_le _ _), excess_map_le₃, ← defect_eq]
    unfold defect; linarith
  · have d := (red V).dist_le (S.map (X.window h)) (pi fun a : X.unmarkedPoints => (X.value m a i).pow (Fin k))
    grw [dist_comm (S.map _), dist_of_le (f.le_layer ρ h t), rk_mono (f.layer_le ρ h t)] at d
    rw [← sum_coe_sort]
    simpa only [Lax.map_pi, Lax.map_pow, rk_pi, rk_pow, gap, mul_sum, mul_sub, sum_sub_distrib, Nat.card_fin] using d

end GaussianFoundations.Theta.Bubble
end
end

-- Theta/Bubble/Multipole.lean
section
noncomputable section
namespace GaussianFoundations.Theta.Bubble
open Lin.Sub Reduction
open Finset hiding mem_image
open Ideles (Place pnorm IsRadius)
open scoped Classical Nat
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] (𝓜 : LargeMatrices K L) {p : Place K}

theorem binomial_tail {x : K} (h : p.valuation K x < 1) :
    ∀ r n : ℕ, p.valuation K ((1 - x)⁻¹ ^ r - ∑ i ∈ range n, r.multichoose i * x ^ i) ≤ p.valuation K x ^ n
  | r, 0 => by simp [Valuation.map_one_sub_of_lt _ h]
  | 0, n + 1 => by simp [sum_range_succ']
  | r + 1, n + 1 => by
    have z : 1 - x ≠ 0 := fun z => by simp [← sub_eq_zero.1 z] at h
    have := mul_le_mul_right (binomial_tail h (r + 1) n) (p.valuation K x)
    rw [← map_mul, ← pow_succ'] at this
    convert (p.valuation K).map_add_le (binomial_tail h r (n + 1)) this using 2
    simp only [sum_range_succ', Nat.multichoose_succ_succ, Nat.multichoose_zero_right, Nat.cast_add, add_mul, sum_add_distrib, pow_succ,
      ← mul_assoc, ← sum_mul]
    linear_combination (1 - x)⁻¹ ^ r * mul_inv_cancel₀ z

theorem multipole {ρ a b z : K} {θ : ℤ} (n0 : ρ ≠ 0) (hρ : p.valuation K ρ ≤ .exp θ) (hb : p.valuation K (b - z) ≤ .exp θ)
    (ha : .exp θ < p.valuation K (a - z)) (j s n : ℕ) :
    p.valuation K ((j + s).choose j * (ρ / (a - b)) ^ (j + s + 1) -
      ∑ t ∈ range n, (j + t).choose j * (ρ / (a - z)) ^ (j + t + 1) * (t.choose s * ((b - z) / ρ) ^ (t - s))) ≤ .exp (-n) := by
  have ne : a - z ≠ 0 := fun e => by simp [e] at ha
  have small {y} (h : p.valuation K y ≤ .exp θ) : p.valuation K (y / (a - z)) ≤ .exp (-1) := by
    rw [← WithZero.lt_mul_exp_iff_le (by simp), map_div₀, ← WithZero.exp_add]; exact (div_lt_one₀ (pos_of_gt ha)).2 (h.trans_lt ha)
  have e : ∑ t ∈ range n, (j + t).choose j * (ρ / (a - z)) ^ (j + t + 1) * (t.choose s * ((b - z) / ρ) ^ (t - s)) =
      (j + s).choose j * (ρ / (a - z)) ^ (j + s + 1) * ∑ i ∈ range (n - s), (j + s + 1).multichoose i * ((b - z) / (a - z)) ^ i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih]
      obtain l | l := lt_or_ge n s
      · simp [Nat.choose_eq_zero_of_lt l, Nat.sub_eq_zero_of_le l.le, Nat.sub_eq_zero_of_le l]
      obtain ⟨i, rfl⟩ := exists_add_of_le l
      have c : ((j + (s + i)).choose j * (s + i).choose s : K) = (j + s + 1).multichoose i * (j + s).choose j := by
        norm_cast
        rw [Nat.multichoose_eq, show j + s + 1 + i - 1 = j + s + i by omega, ← Nat.choose_symm_add (a := j + s), Nat.choose_mul (by omega)]
        simp [add_assoc]
      rw [show s + i + 1 - s = i + 1 by omega, Nat.add_sub_cancel_left, sum_range_succ, ← div_mul_div_cancel₀ (a := b - z) (c := a - z) n0]
      generalize ρ / (a - z) = y, (b - z) / ρ = w
      linear_combination y ^ (j + s + i + 1) * w ^ i * c
  have e' : ρ / (a - b) = ρ / (a - z) * (1 - (b - z) / (a - z))⁻¹ := by
    rw [one_sub_div ne, inv_div, div_mul_div_cancel₀ ne, sub_sub_sub_cancel_right]
  rw [e, e', mul_pow, ← mul_assoc, ← mul_sub, map_mul, map_mul, map_pow]
  grw [valuation_natCast, binomial_tail ((small hb).trans_lt (by decide)), small hρ, small hb]
  rw [one_mul, ← pow_add, ← WithZero.exp_nsmul, WithZero.exp_le_exp, nsmul_eq_mul]; omega

variable {β : Type} [Fintype β] {T : Finset K} {F : β → Finset K} (h : Parts T F) {ρ : Kˣ} {θ : ℤ} (hρ : p.valuation K ρ ≤ .exp θ)
  (ball : ∀ B, ∃ z, ∀ a ∈ T, a ∈ F B ↔ p.valuation K (a - z) ≤ .exp θ)
include hρ ball

theorem exists_moments (m α e : ℕ) : ∃ (Q : Big K (β × Fin e) (T × Fin α)) (E : Big K (T × Fin m) (T × Fin α)), Admissible E ∧
    (∀ n a b, p.valuation K (E n a b) ≤ .exp (-(e * n !))) ∧
    ∀ x, op 𝓜 Q x = 0 → op 𝓜 (cauchy T ρ m α) x - op 𝓜 E x ∈ h.glue fun B => fractions 𝓜 (F B) ρ m α := by
  choose z ball using ball
  let C : Big K _ _ := fun n => .of fun a b => if ∃ B, a.1.1.1 ∈ F B ∧ b.1.1.1 ∈ F B then cauchy T ρ m α n a b else 0
  let P : Big K (T × Fin m) (β × Fin e) := fun n => .of fun a b =>
    let j := index (a.1.2, a.2) - α * n.factorial
    let t := index (b.1.2, b.2)
    if a.1.1.1 ∈ F b.1.1 ∨ index (a.1.2, a.2) < α * n ! then 0 else (-1) ^ j * (j + t).choose j * (ρ / (a.1.1 - z b.1.1)) ^ (j + t + 1)
  let Q : Big K (β × Fin e) (T × Fin α) := fun n => .of fun a b =>
    let t := index (a.1.2, a.2)
    let s := α * n.factorial - 1 - index (b.1.2, b.2)
    if b.1.1.1 ∈ F a.1.1 then t.choose s * ((b.1.1 - z a.1.1) / ρ) ^ (t - s) else 0
  have hC : Admissible C := admissible_of_cauchy (ρ : K) fun _ _ _ => ite_eq_or_eq ..
  have hP : Admissible P := admissible_of_terms (fun s : T × β => ρ / (s.1 - z s.2)) (m + e) fun n a b => by
    have := index_lt (a.1.2, a.2); have := index_lt (b.1.2, b.2)
    use (a.1.1, b.1.1); simp only [P, Matrix.of_apply, add_mul]; split
    exacts [⟨0, 0, 1, 0, by simp⟩, ⟨_, _, _, _, rfl, by omega⟩]
  have hQ : Admissible Q := admissible_of_terms (fun s : T × β => (s.1 - z s.2) / ρ) e fun n a b => by
    have := index_lt (a.1.2, a.2)
    use (b.1.1, a.1.1), 0; simp only [Q, Matrix.of_apply, pow_zero, one_mul]; split
    exacts [⟨_, _, _, rfl, by omega⟩, ⟨0, 1, 0, by simp⟩]
  have hS := hC.add (admissible_mul hP hQ)
  have hE := (admissible_cauchy (ρ : K)).add hS.neg
  refine ⟨Q, _, hE, fun n a b => ?_, fun x hx => ?_⟩
  · obtain ⟨B, hB, u⟩ := h.unique _ b.1.1.2
    replace u B' : b.1.1.1 ∈ F B' ↔ B' = B := ⟨u B', (· ▸ hB)⟩
    simp only [Pi.add_apply, Pi.neg_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Fintype.sum_eq_single B fun B' n => by simp [Q, u, n]]
    by_cases ha : a.1.1.1 ∈ F B
    · simp [C, P, u, ha]
    have ne : a.1.1 ≠ b.1.1 := fun e => ha (e ▸ hB)
    by_cases l : index (a.1.2, a.2) < α * n.factorial
    · simp [C, P, cauchy, ne, l]
    have := index_lt (b.1.2, b.2)
    have M := multipole ρ.ne_zero hρ ((ball B _ b.1.1.2).1 hB) (not_le.1 (mt (ball B _ a.1.1.2).2 ha))
      (index (a.1.2, a.2) - α * n !) (α * n.factorial - 1 - index (b.1.2, b.2)) (e * n !)
    rw [show index (a.1.2, a.2) - α * n ! + (α * n.factorial - 1 - index (b.1.2, b.2)) = index (a.1.2, a.2) - index (b.1.2, b.2) - 1 by omega,
      Nat.sub_add_cancel (by omega), sum_range, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Nat.cast_mul] at M
    have i (t : Fin e × Fin n !) : finProdFinEquiv t = index t := by simp [index, mul_comm, add_comm]
    simp only [i, mul_assoc] at M
    simpa [C, P, Q, cauchy, ne, l, u, ha, mul_assoc, ← mul_sum, ← sub_eq_add_neg, ← mul_sub] using M
  · have := op_add (𝓜 := 𝓜) hE hS x
    rw [neg_add_cancel_right] at this
    rw [this, add_sub_cancel_left, op_add hC (admissible_mul hP hQ), op_mul hP hQ, hx, map_zero, add_zero, h.mem_glue]
    refine fun B => mem_image.2 ⟨fun b => x (h.incl B b), trivial, funext fun a => ?_⟩
    refine Fintype.sum_of_injective (h.incl B) (fun _ _ => by simp [Prod.ext_iff]) _ _ (fun b n => ?_) fun b => ?_
    · suffices ¬∃ B, a.1.1 ∈ F B ∧ b.1.1 ∈ F B by rw [block_eq (a := C) (k := h.incl B a) (i := b) 0 fun _ _ _ => ite_eq_right this, map_zero]; rfl
      rintro ⟨B', ha, hb⟩
      obtain rfl := (h.unique _ (h.subset _ a.1.2)).unique ha a.1.2
      exact n ⟨(⟨_, hb⟩, b.2), rfl⟩
    · congr 2
      refine block_eq _ fun n _ _ => ?_
      rw [block_val hC]; exact .symm ((ite_eq_left ⟨B, a.1.2, b.1.2⟩).trans (by simp [cauchy]))

theorem dist_fractions [Reductions L] {r Δ : ℝ} {m α e : ℕ} (R : IsRadius T ρ r) (l : α ≤ m) (hΔ : 0 < Δ) (he : Δ ≤ e * Real.log (pnorm p)) :
    dist (red (Δ • 𝓜.div p) (fractions 𝓜 T ρ m α)) (red (Δ • 𝓜.div p) (h.glue fun B => fractions 𝓜 (F B) ρ m α)) ≤
      2 * (Fintype.card β * e) := by
  obtain ⟨Q, E, hE, v, H⟩ := exists_moments 𝓜 h hρ ball m α e
  obtain ⟨u, r⟩ := reduces 𝓜 (admissible_cauchy (m := m) (α := α) _) (valuation_cauchy R p) hΔ
  let f : Mat (T × Fin m) (T × Fin α) := .pull fun a => (a.1, a.2.castLE l)
  have inv := Reduces.id.unique (by simpa [f, op_cauchy] using (Reduces.mat f).comp r : Reduces (red _) (fun x => x) fun x => f.app (u x))
  have le : red _ (preimage 𝓜 Q ⊥) ≤ (red _ (fractions 𝓜 T ρ m α) ⊓ red _ (h.glue fun B => fractions 𝓜 (F B) ρ m α)).map f := fun x hx =>
    ⟨u x, Lin.Sub.mem_inf.2 ⟨r.mapsTo (fun x _ => mem_image.2 ⟨x, mem_top, rfl⟩) x hx,
      by simpa only [sub_zero] using (r.sub (reduces_zero 𝓜 hE v hΔ he)).mapsTo (fun x hx => H x (Theta.mem_preimage.1 hx)) x hx⟩,
      (congrFun inv x).symm⟩
  replace le := (rk_mono le).trans (rk_map_le ..)
  have b (T : Finset K) : rk (fractions 𝓜 T ρ m α) ≤ ∑ _ ∈ T, (α : ℝ) :=
    (rk_map_le ..).trans (by simp [rk_graph (rel_plot 𝓜)])
  have k : #T * α ≤ rk (preimage 𝓜 Q ⊥) + Fintype.card β * e := by
    have := rk_exact .snd (plot 𝓜 Q)
    have := rk_le_card ((plot 𝓜 Q).map .snd)
    rw [Theta.preimage, rk_map_eq fun x _ _ => by ext (i | i) <;> simp_all [funext_iff]]
    simp_all [rk_graph (rel_plot 𝓜)]; linarith
  have b' := (sum_le_sum fun B _ => b (F B)).trans (h.sum _).ge
  specialize b T
  simp only [rk_inf_eq_dist, Spec.rk_eq, h.rk_glue, sum_const, nsmul_eq_mul] at le b b'
  linarith

end GaussianFoundations.Theta.Bubble
end
end

-- Theta/Bubble/Comparison.lean
section
noncomputable section
namespace GaussianFoundations.Theta.Bubble
open Lin.Sub Finset
open Ideles (Place pnorm IsRadius)
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] {𝓜 : LargeMatrices K L} (X : Line 𝓜) (p : Place K) (θ : ℤ)

def bubbles : Finset (Line 𝓜) := X.pts.image (X.bubble p θ)

section
variable {X p θ} (B : bubbles X p θ) {a : K}

theorem exists_centre : ∃ z ∈ X.pts, X.bubble p θ z = B := Finset.mem_image.1 B.2

theorem mem_bubble : a ∈ B.1.pts ↔ a ∈ X.pts ∧ X.bubble p θ a = B := by
  refine ⟨fun h => ?_, fun h => by simp [← h.2, Line.bubble, h.1]⟩
  obtain ⟨z, -, e⟩ := exists_centre B
  simp only [← e, Line.bubble, Line.restrict_pts, mem_filter] at h ⊢
  refine ⟨h.1, congrArg _ (funext fun b => propext ⟨fun l => ?_, fun l => ?_⟩)⟩
  exacts [by simpa using Valuation.map_add_le _ l h.2, by simpa using Valuation.map_sub_le _ l h.2]

theorem nonempty_bubble : B.1.pts.Nonempty := (exists_centre B).imp fun _ => (mem_bubble B).2

theorem mark_bubble (h : a ∈ B.1.pts) : B.1.mark a = X.mark a := by simp [← ((mem_bubble B).1 h).2, Line.bubble]

theorem mem_indexSet_bubble : a ∈ B.1.unmarkedPoints ↔ a ∈ X.unmarkedPoints ∧ X.bubble p θ a = B := by
  rw [Line.mem_unmarkedPoints, Line.mem_unmarkedPoints, and_right_comm, ← mem_bubble]; exact and_congr_right fun h => by rw [mark_bubble B h]

end

theorem parts : Parts X.pts fun B : bubbles X p θ => B.1.pts :=
  ⟨fun B _ h => ((mem_bubble B).1 h).1, fun a h => ⟨⟨_, mem_image_of_mem _ h⟩, (mem_bubble _).2 ⟨h, rfl⟩,
    fun B h => Subtype.ext ((mem_bubble B).1 h).2.symm⟩⟩

theorem parts_indexSet : Parts X.unmarkedPoints fun B : bubbles X p θ => B.1.unmarkedPoints :=
  ⟨fun B _ h => ((mem_indexSet_bubble B).1 h).1, fun a h => ⟨⟨_, mem_image_of_mem _ (X.unmarkedPoints_subset h)⟩, (mem_indexSet_bubble _).2 ⟨h, rfl⟩,
    fun B h => Subtype.ext ((mem_indexSet_bubble B).1 h).2.symm⟩⟩

theorem sum_card : ∑ B : bubbles X p θ, (#B.1.pts : ℝ) = #X.pts := by simpa using ((parts X p θ).sum 1).symm

theorem sum_bubble (f : Line 𝓜 → ℝ) : ∑ a ∈ X.pts, f (X.bubble p θ a) / #(X.bubble p θ a).pts = ∑ B : bubbles X p θ, f B := by
  refine ((parts X p θ).sum _).trans (sum_congr rfl fun B _ => ?_)
  have := nonempty_bubble B
  rw [sum_congr rfl fun a h => by rw [((mem_bubble B).1 h).2], sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]

def loss (m α l : ℕ) : ℝ :=
  ∑ B : bubbles X p θ, rk (B.1.sections m (α * #B.1.pts - l * #B.1.unmarkedPoints)) - rk (X.sections m (α * #X.pts - l * #X.unmarkedPoints))

variable [Reductions L] (V : L.Div) (ρ : Kˣ) (m α l : ℕ)

def far : ℝ := dist (solutions V X ρ m α l) ((parts X p θ).glue fun B => solutions V B.1 ρ m α l)

def defects : ℝ := defect V X ρ m α l + ∑ B : bubbles X p θ, defect V B.1 ρ m α l

theorem defects_nonneg : 0 ≤ defects X p θ V ρ m α l := add_nonneg (defect_nonneg ..) (sum_nonneg fun _ _ => defect_nonneg ..)

variable {m l} {k : ℕ}

theorem dist_le_far (h : l + k ≤ m) : dist ((solutions V X ρ m α l).map (X.window h))
    ((parts_indexSet X p θ).glue fun B => (solutions V B.1 ρ m α l).map (B.1.window h)) ≤ far X p θ V ρ m α l - far X p θ V ρ m α (l + k) := by
  convert dist_exact (X.window h) _ ((parts X p θ).glue fun B => solutions V B.1 ρ m α l) using 2
  · exact .symm (Parts.map_glue _ _ _ _ _ fun _ _ => rfl)
  · rfl
  · simp only [far, ← solutions_inf_ker h, Parts.glue_inf]; congr 2; apply GaussianFoundations.Lin.Sub.ext; intro x
    simpa [Line.window, Parts.glue, funext_iff] using ((parts_indexSet X p θ).mem_glue (fun _ => ⊥) (x := (X.window h).app x)).symm

theorem sum_dist_value [Lines 𝓜] (h : l + k ≤ m) (k0 : 0 < k) (ne : X.pts.Nonempty) (s : ∀ B : bubbles X p θ, l * |B.1.share - X.share| ≤ k) :
    k * ∑ i ∈ range m, ∑ a ∈ X.unmarkedPoints, dist (red V (X.value m a i)) (red V ((X.bubble p θ a).value m a i)) ≤
      ∑ α ∈ range m, (far X p θ V ρ m α l - far X p θ V ρ m α (l + k) + (defects X p θ V ρ m α l + defects X p θ V ρ m α (l + k))) +
        k * (#X.pts * (10 * k)) := by
  obtain ⟨q, f⟩ := exists_fits X l k0
  have fB B := f _ (nonempty_bubble B) (s B)
  specialize f X ne (by simp)
  have P := parts_indexSet X p θ
  have g : ∑ i ∈ range m, ∑ a ∈ X.unmarkedPoints, (gap X m k a i + gap (X.bubble p θ a) m k a i) ≤ #X.pts * (10 * k) := by
    rw [sum_comm]; grw [← X.unmarkedPoints_subset, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun a _ => by grw [sum_add_distrib, sum_gap, sum_gap]; linarith
  grw [← g, ← sum_shift (fun α => add_nonneg (dist_nonneg.trans (dist_le_far X p θ V ρ α h))
    (add_nonneg (defects_nonneg X p θ V ρ m α l) (defects_nonneg X p θ V ρ m α (l + k)))) m q]
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  split_ifs with t; swap
  · rw [zero_add]; gcongr with a r
    let B : bubbles X p θ := ⟨_, mem_image_of_mem _ (X.unmarkedPoints_subset r)⟩
    rw [f.gap_eq h (not_lt.1 t) r, (fB B).gap_eq h (not_lt.1 t) ((mem_indexSet_bubble B).2 ⟨r, rfl⟩)]
    exact ((red V).dist_le ..).trans (dist_triangle_right ..)
  have d := dist_layer (V := V) (ρ := ρ) f h t.le
  have d' := (P.dist_glue _ _).trans_le (sum_le_sum fun B _ => dist_layer (V := V) (ρ := ρ) (fB B) h t.le)
  rw [dist_comm] at d
  rw [P.glue_pi (fun B a => (red V (B.1.value m a i)).pow (Fin k)) (fun a => (red V ((X.bubble p θ a).value m a i)).pow (Fin k))
    fun B a h => by rw [((mem_indexSet_bubble B).1 h).2]] at d'
  have D := (dist_triangle4 ..).trans (add_le_add_three d (dist_le_far X p θ V ρ _ h) d')
  have e : ∑ a ∈ X.unmarkedPoints, gap (X.bubble p θ a) m k a i = ∑ B : bubbles X p θ, ∑ a ∈ B.1.unmarkedPoints, gap B.1 m k a i :=
    (P.sum _).trans <| sum_congr rfl fun B _ => sum_congr rfl fun a h => by rw [((mem_indexSet_bubble B).1 h).2]
  simp only [dist_pi, dist_pow, sum_add_distrib, ← mul_sum, Nat.card_fin] at D
  rw [sum_add_distrib, e, defects, defects, ← sum_coe_sort]; linarith

variable {X p θ ρ α} {r s h h' : ℝ} (R : IsRadius X.pts ρ r) (H : X.Bubbling ρ p θ m s h) (t : α ≤ m)
include H

omit [Reductions L] in
theorem depth_pos : 0 < h * m * s * Real.log (pnorm p) := mul_pos (one_pos.trans_le H.one_le) (log_pnorm_pos p)

omit [Reductions L] in
theorem bubbling_mono (l : h ≤ h') : X.Bubbling ρ p θ m s h' := by
  have := H.s_pos; have := H.h_pos; have := log_pnorm_pos p
  exact ⟨‹_›, H.h_pos.trans_le l, H.one_le.trans (by gcongr), H.valuation_le, H.le_card, fun a m => (H.radius a m).imp fun _ =>
    .imp_right fun R a ha b hb n => (R a ha b hb n).imp_right fun H w => (H w).trans (by gcongr)⟩

include t
variable (l)

theorem sum_defect_bubble :
    ∑ B : bubbles X p θ, defect ((h * m * s * Real.log (pnorm p)) • 𝓜.div p) B.1 ρ m α l ≤ Module.finrank ℚ K * h * m * #X.pts := by
  rw [← sum_card X p θ, mul_sum]
  refine sum_le_sum fun B _ => ?_
  obtain ⟨a, ha, e⟩ := exists_centre B
  obtain ⟨ρ', v, R⟩ := e ▸ H.radius a ha
  have := H.s_pos
  have := sum_defect (l := l) R (by positivity) t {p} _ fun _ _ => depth_pos H
  rw [sum_singleton] at this
  exact (defect_radius (depth_pos H) v).trans (le_of_mul_le_mul_left (by linarith) (depth_pos H))

include R

theorem far_le : far X p θ ((h * m * s * Real.log (pnorm p)) • 𝓜.div p) ρ m α l ≤ 4 * h * m * #X.pts := by
  have o : X.obey m l = (parts X p θ).glue fun B => B.1.obey m l := by
    apply GaussianFoundations.Lin.Sub.ext; intro x
    simp only [Parts.mem_glue, mem_obey, (parts X p θ).bijective.2.forall, Sigma.forall, mark_bubble _ (Subtype.prop _)]
  have c := card_nsmul_le_sum univ (fun B : bubbles X p θ => (#B.1.pts : ℝ)) s fun B _ => let ⟨a, m, e⟩ := exists_centre B; e ▸ H.le_card a m
  simp only [far, solutions, Parts.glue_inf, ← Parts.lax_glue, ← o]
  refine (dist_inf_inf ..).trans ?_
  have := H.h_pos
  grw [dist_fractions 𝓜 (parts X p θ) H.valuation_le (fun B => (exists_centre B).imp fun z e a m => by simp [← e.2, Line.bubble, m]) R t (depth_pos H)
    (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (log_pnorm_pos p).le), Nat.ceil_le_two_mul (by linarith [H.one_le]), ← sum_card X p θ, ← c]
  simp; linarith

variable [Lines 𝓜]

theorem abs_defect_sub (hl : l ≤ m) : |defect ((h * m * s * Real.log (pnorm p)) • 𝓜.div p) X ρ m α l - loss X p θ m α l| ≤
    (Module.finrank ℚ K + 4) * h * m * #X.pts := by
  have f := (abs_rk_sub_le ..).trans (far_le l R H t)
  have b := sum_defect_bubble l H t
  have n := sum_nonneg (s := univ) fun (B : bubbles X p θ) _ => defect_nonneg ((h * m * s * Real.log (pnorm p)) • 𝓜.div p) B.1 ρ m α l
  simp only [Parts.rk_glue, defect, Lines.rk_fractions _ ρ.ne_zero t hl, sum_sub_distrib, loss, abs_le] at f b n ⊢
  constructor <;> linarith

theorem defects_le (hl : l ≤ m) (le : h ≤ h') : defects X p θ ((h' * m * s * Real.log (pnorm p)) • 𝓜.div p) ρ m α l ≤
    loss X p θ m α l + (2 * Module.finrank ℚ K + 4) * h * m * #X.pts := by
  have := H.s_pos
  have a (X : Line 𝓜) := defect_anti (X := X) (ρ := ρ) (m := m) (α := α) (l := l) (p := p) (Δ' := h' * m * s * Real.log (pnorm p)) (depth_pos H) (by gcongr)
  refine (add_le_add (a X) (sum_le_sum fun B _ => a B.1)).trans ?_
  linarith [sum_defect_bubble l H t, (abs_le.1 (abs_defect_sub l R H t hl)).2]

end GaussianFoundations.Theta.Bubble
end
end

-- Theta/Bubble/Main.lean
section
noncomputable section
namespace GaussianFoundations.Theta
open Finset
open Ideles (Place pnorm IsRadius)
open scoped BigOperators
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] {𝓜 : LargeMatrices K L}

namespace Bubble
variable {X : Line 𝓜} {p : Place K} {θ : ℤ} {ρ : Kˣ} {g k m α l : ℕ} {r s h h' C : ℝ}

def mean (X : Line 𝓜) (g k : ℕ) (f : ℕ → ℕ → ℝ) : ℝ :=
  (∑ α ∈ range (g * k), ∑ l ∈ range (g + 1), f α (l * k)) / ((g * k) ^ 2 * (g + 1)) / #X.pts

theorem mean_le {f} (c : 0 ≤ C) (h : ∀ α < g * k, ∀ l ≤ g * k, f α l ≤ C * ↑(g * k) * #X.pts) : mean X g k f ≤ C := by
  rw [mean, div_div]
  refine div_le_of_le_mul₀ (by positivity) c ((sum_le_sum fun α a => sum_le_sum fun l b =>
    h α (mem_range.1 a) _ (Nat.mul_le_mul_right k (mem_range_succ_iff.1 b))).trans ?_)
  simp; linarith

theorem drop_eq : X.drop g k p θ = mean X g k (loss X p θ (g * k)) := by
  let f (X : Line 𝓜) : ℝ := (∑ α ∈ range (g * k), ∑ l ∈ range (g + 1), rk (X.sections (g * k) (α * #X.pts - l * k * #X.unmarkedPoints))) /
    ((g * k) ^ 2 * (g + 1))
  have c (X : Line 𝓜) : X.count g k = f X / #X.pts := by
    simp only [Line.count, f, expect_eq_sum_div_card, ← sum_div, card_range, div_div]; congr 1; push_cast; ring
  simp only [Line.drop, c, expect_eq_sum_div_card, sum_bubble X p θ f]
  simp only [mean, loss, f, ← sum_div, ← sub_div, sum_sub_distrib, sum_comm (s := univ)]

variable [Lines 𝓜] [Reductions L] (R : IsRadius X.pts ρ r) (hC : 2 * Module.finrank ℚ K + 10 ≤ C)
include R hC

theorem loss_bounds (H : X.Bubbling ρ p θ m s h) (t : α ≤ m) (hl : l ≤ m) : -loss X p θ m α l ≤ C * h * m * #X.pts ∧
    loss X p θ m α l ≤ defect ((h * m * s * Real.log (pnorm p)) • 𝓜.div p) X ρ m α l + C * h * m * #X.pts := by
  have := H.h_pos
  have a := abs_defect_sub l R H t hl
  grw [show Module.finrank ℚ K + 4 ≤ C by linarith, abs_le] at a
  constructor <;> linarith [defect_nonneg ((h * m * s * Real.log (pnorm p)) • 𝓜.div p) X ρ m α l]

theorem drop_nonneg (H : X.Bubbling ρ p θ (g * k) s h) : 0 ≤ X.drop g k p θ + C * h := by
  have := mean_le (mul_nonneg (by linarith) H.h_pos.le) fun α t l hl => (loss_bounds R hC H t.le hl).1
  simp only [drop_eq, mean, sum_neg_distrib, neg_div] at this ⊢; linarith

theorem sum_drop {θ : Place K → ℤ} {s : Place K → ℝ} {S : Finset _} (r0 : 0 ≤ r) (H : ∀ p ∈ S, X.Bubbling ρ p (θ p) (g * k) (s p) h) :
    ∑ p ∈ S, h * s p * Real.log (pnorm p) * (X.drop g k p (θ p) - C * h) ≤ C * r := by
  have c : 0 ≤ C := by linarith
  have w p (m : p ∈ S) : 0 ≤ h * s p * Real.log (pnorm p) := by have := (H p m).h_pos; have := (H p m).s_pos; positivity
  have e : ∑ p ∈ S, h * s p * Real.log (pnorm p) * X.drop g k p (θ p) =
      mean X g k fun α l => ∑ p ∈ S, h * s p * Real.log (pnorm p) * loss X p (θ p) (g * k) α l := by
    simp only [drop_eq, mean, ← mul_div_assoc, ← sum_div, mul_sum, sum_comm (s := S)]
  simp only [mul_sub, sum_sub_distrib, sub_le_iff_le_add, e]
  refine mean_le (add_nonneg (mul_nonneg c r0) (sum_nonneg fun p m => mul_nonneg (w p m) (mul_nonneg c (H p m).h_pos.le))) fun α t l hl => ?_
  generalize g * k = m at H t hl ⊢
  refine (sum_le_sum fun p m => mul_le_mul_of_nonneg_left (loss_bounds R hC (H p m) t.le hl).2 (w p m)).trans ?_
  simp only [mul_add, add_mul, sum_add_distrib, sum_mul, ← mul_assoc, add_le_add_iff_right]
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 t.pos)
  have := sum_defect (l := l) R r0 t.le S _ fun p m => depth_pos (H p m)
  grw [show Module.finrank ℚ K ≤ C by linarith] at this
  rw [mul_sum]
  exact (sum_congr rfl fun _ _ => by ring).trans_le (this.trans_eq (by ring))

theorem congruent (H : X.Bubbling ρ p θ (g * k) s h) (le : h ≤ h') (sh : ∀ a ∈ X.pts, |(X.bubble p θ a).share - X.share| ≤ (g : ℝ)⁻¹) :
    ∑ a ∈ X.unmarkedPoints, 𝔼 i ∈ range (g * k), distAt ((h' * (g * k) * s * Real.log (pnorm p)) • 𝓜.div (some p))
      (X.value (g * k) a i) ((X.bubble p θ a).value (g * k) a i) ≤ C * #X.pts * ((g : ℝ)⁻¹ + h' + g * (X.drop g k p θ + C * h)) := by
  obtain e | ne := X.pts.eq_empty_or_nonempty
  · simp [Line.unmarkedPoints, e]
  obtain ⟨g0, k0⟩ : 0 < g ∧ 0 < k := by have := (depth_pos H).ne'; simp at this; omega
  have H' := bubbling_mono H le
  have := H.h_pos; have := H'.h_pos; have := drop_nonneg R hC H
  simp only [← Nat.cast_mul, distAt_eq (Reduction.posDiv_prime _ _ (depth_pos H')), expect_eq_sum_div_card, ← sum_div, card_range]
  set V := (h' * ↑(g * k) * s * Real.log (pnorm p)) • 𝓜.div p
  have S := sum_le_sum (s := range g) fun l hl => sum_dist_value X p θ V ρ (m := g * k) (l := l * k) (by nlinarith [mem_range.1 hl]) k0 ne fun B => by
    obtain ⟨a, m, e⟩ := exists_centre B
    grw [← e, sh a m, mem_range_le hl]; push_cast; field_simp; rfl
  have T α (t : α ∈ range (g * k)) : ∑ l ∈ range g, (far X p θ V ρ (g * k) α (l * k) - far X p θ V ρ (g * k) α (l * k + k) +
      (defects X p θ V ρ (g * k) α (l * k) + defects X p θ V ρ (g * k) α (l * k + k))) ≤
      4 * h' * ↑(g * k) * #X.pts + 2 * ∑ l ∈ range (g + 1), (loss X p θ (g * k) α (l * k) + C * h * ↑(g * k) * #X.pts) := by
    replace t := mem_range_le t
    have b : ∑ l ∈ range (g + 1), defects X p θ V ρ (g * k) α (l * k) ≤
        ∑ l ∈ range (g + 1), (loss X p θ (g * k) α (l * k) + C * h * ↑(g * k) * #X.pts) :=
      sum_le_sum fun l hl => (defects_le _ R H t (Nat.mul_le_mul_right k (mem_range_succ_iff.1 hl)) le).trans (by gcongr; linarith)
    simp only [← add_one_mul]
    rw [sum_add_distrib, sum_range_sub' fun l => far X p θ V ρ (g * k) α (l * k), sum_add_distrib]
    refine add_le_add ((sub_le_self _ dist_nonneg).trans (far_le _ R H' t)) ?_
    linarith [(sum_range_succ ..).ge.trans b, (sum_range_succ' ..).ge.trans b, defects_nonneg X p θ V ρ (g * k) α (0 * k),
      defects_nonneg X p θ V ρ (g * k) α (g * k)]
  grw [sum_add_distrib, sum_comm (s := range g), sum_le_sum T] at S
  have e : ∑ α ∈ range (g * k), ∑ l ∈ range (g + 1), loss X p θ (g * k) α (l * k) = (g * k) ^ 2 * (g + 1) * #X.pts * X.drop g k p θ := by
    rw [drop_eq, mean]; field_simp
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum, e] at S
  have g1 : (1 : ℝ) ≤ g := mod_cast g0
  calc _ ≤ #X.pts * (10 * (g : ℝ)⁻¹ + 4 * h' + 2 * (g + 1) * (X.drop g k p θ + C * h)) := by
        rw [sum_comm]; refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < (g * k) ^ 2 by positivity)
        convert S using 1 <;> push_cast <;> field_simp; ring
    _ ≤ #X.pts * (C * (g : ℝ)⁻¹ + C * h' + C * g * (X.drop g k p θ + C * h)) := by
      have : 10 ≤ C := by linarith
      gcongr _ * (?_ * _ + ?_ * _ + ?_ * _) <;> nlinarith only [this, g1]
    _ = _ := by ring

end Bubble

variable (𝓜) in
open Bubble in
theorem exists_bubbles [Lines 𝓜] [Reductions L] : ∃ C, Bubbles 𝓜 C := by
  refine ⟨2 * Module.finrank ℚ K + 10, by linarith, fun X _ _ m R p => ?_, fun X ρ r p θ s h m α R H t => ?_,
    fun _ _ _ _ _ _ _ _ _ R => drop_nonneg R le_rfl, fun _ _ _ _ _ _ _ _ _ R => sum_drop R le_rfl, fun _ _ _ _ _ _ _ _ _ _ R => congruent R le_rfl⟩
  · obtain ⟨B, b, d, h⟩ := exists_low X m R p
    exact ⟨B, b, fun a r => (d a r).trans (by linarith), h.trans (by gcongr; linarith)⟩
  · have := (loss_bounds R le_rfl H t m.zero_le).1
    simp only [loss, show ∀ (X : Line 𝓜) a b, rk (X.sections m (a - 0 * b)) = rk (X.sections m a) from fun _ _ _ => by rw [zero_mul]; rfl] at this
    rw [sum_add_distrib, sum_bubble X p θ fun B => rk (B.sections m (α * #B.pts)), sum_const, nsmul_eq_mul]; linarith

end GaussianFoundations.Theta
end
end

-- Theta/MarkedLine/Value.lean
section
noncomputable section
namespace GaussianFoundations.Theta.Jet
open Lin.Sub Finset
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] {𝓜 : LargeMatrices K L} {f g : Pol 𝓜} {X X' : Line 𝓜} {j k m D E : ℕ} {a b c : K}

section
variable {ι κ : Type} [Fintype ι] [Fintype κ] (A : Big K κ ι) (W : L.Sub ι) (Y : L.Sub κ)

theorem excess_comap₃ (f : Mat ι κ) : exc W (Y.comap f) = exc (W.map f) Y := by
  have h := rk_exact f (W ⊓ Y.comap f)
  rw [map_inf_comap, inf_assoc, inf_eq_right.2 (comap_mono f bot_le)] at h
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; linarith [rk_exact f W]

theorem excess_preimage : exc W (preimage 𝓜 A Y) = exc (image 𝓜 A W) Y := by
  have e : (plot 𝓜 A ⊓ W.comap .fst).map .fst = W :=
    le_antisymm (map_le_iff.2 inf_le_right) fun x h => ⟨Sum.elim x (op 𝓜 A x), by simpa using h, by simp⟩
  conv_lhs => rw [← e]
  rw [Theta.image, ← excess_comap₃, ← excess_comap₃, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; congr 2; apply GaussianFoundations.Lin.Sub.ext; intro; simp +contextual

theorem rk_image : rk (image 𝓜 A W) = rk W - rk (W ⊓ preimage 𝓜 A ⊥) := by rw [← excess_eq_rank_sub_rank_inf₂, excess_preimage, excess_bot₂]

variable {A W} in
theorem rk_image_eq (h : ∀ x ∈ W, op 𝓜 A x = 0 → x = 0) : rk (image 𝓜 A W) = rk W := by
  rw [rk_image, show W ⊓ preimage 𝓜 A ⊥ = ⊥ from le_bot_iff.1 fun x e => h x e.1 (by simpa using e.2)]; simp

theorem excess_pow₂ (Y Z : L.Sub Unit) : exc (Y.pow ι) (Z.pow ι) = Fintype.card ι * exc Y Z := by
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, show Y.pow ι ⊓ Z.pow ι = (Y ⊓ Z).pow ι by apply GaussianFoundations.Lin.Sub.ext; intro; simp [forall_and]]; simp [mul_sub]

end

theorem poly_eq_zero {x : Fin D → L.M} (h : poly 𝓜 x = 0) : x = 0 := funext fun k => by simpa using congrArg (Pol.val · k) h

theorem rk_eq_of_smul {W : L.Sub (Fin D)} {W' : L.Sub (Fin E)} (P P' : Pol 𝓜 → Prop) (A : Ops K) (h : ∀ x, x ∈ W ↔ P (poly 𝓜 x))
    (h' : ∀ x, x ∈ W' ↔ P' (poly 𝓜 x)) (inj : ∀ f : Pol 𝓜, A • f ∈ below 0 → f ∈ below 0) (hD : ∀ f : Pol 𝓜, A • f ∈ below E ↔ f ∈ below D)
    (e : ∀ g, P' g ↔ ∃ f, P f ∧ A • f = g) : rk W' = rk W := by
  have z x : poly 𝓜 (op 𝓜 (mat (fun _ : Fin E => A) Fin.val D) x) = A • poly 𝓜 x := by
    obtain ⟨y, e⟩ := exists_poly ((hD _).2 (poly_below x))
    rw [← e]; congr 1; ext; simp [← e]
  rw [← rk_image_eq (W := W) fun x _ h => poly_eq_zero (below_zero.1 (inj _ (by rw [← z, show op 𝓜 (mat (fun _ : Fin E => A) Fin.val D) x = 0 from h]; simp)))]
  congr 1; apply GaussianFoundations.Lin.Sub.ext; intro y; rw [Theta.mem_image]; constructor
  · intro hy
    obtain ⟨f, hf, e⟩ := (e _).1 ((h' _).1 hy)
    obtain ⟨x, rfl⟩ := exists_poly ((hD f).1 (e ▸ poly_below y))
    exact ⟨x, (h x).2 hf, by ext; simp [e]⟩
  · rintro ⟨x, hx, rfl⟩; exact (h' _).2 ((e _).2 ⟨_, (h x).1 hx, (z x).symm⟩)

theorem mem_sections {x} : x ∈ X.sections m D ↔ poly 𝓜 x ∈ sols X m := by
  simp only [Line.sections, mem_finsetInf, mem_sols]
  refine forall_congr' fun b => ?_
  by_cases h : b ∈ X.pts
  exacts [by simp [h, obeys_iff_jet (X.off b) one_ne_zero, Fin.forall_iff], by simp [h, X.mark_eq_top h]]

theorem mem_step {v} : v ∈ X.step m a D ↔ ∃ f ∈ sols X m, f ∈ below (D + 1) ∧ (aff a 1 • f).val 0 = v () := by
  simp only [Line.step, Lin.Sub.mem_map, Theta.mem_image, mem_sections]; constructor
  · rintro ⟨_, ⟨x, h, rfl⟩, rfl⟩; exact ⟨_, h, poly_below x, by simp⟩
  · rintro ⟨f, h, d, e⟩
    obtain ⟨x, rfl⟩ := exists_poly d
    exact ⟨_, ⟨x, h, rfl⟩, by simp [e]⟩

theorem van_sols {S : Finset K} (h : ∀ a ∈ S, X.mark a = ⊤) : van S k • f ∈ sols X m ↔ f ∈ sols X m := by
  simp only [mem_sols]; refine forall_congr' fun b => ?_
  by_cases e : b ∈ S
  exacts [by simp [h b e], smul_obeys_iff (isCoprime_van e k)]

theorem T_sols (h : X.mark a = ⊤) : T a ^ k • f ∈ sols X m ↔ f ∈ sols X m := by
  simpa [van] using van_sols (S := {a}) (X := X) (f := f) (k := k) (m := m) (by simpa)

theorem aff_sols (h : ∀ b, X'.mark b = X.mark (a + c * b)) (hf : f ∈ sols X m) : aff a c • f ∈ sols X' m :=
  mem_sols.2 fun b => h b ▸ smul_obeys (fun _ => aff_mult rfl) (mem_sols.1 hf _)

theorem back_sols (hc : c ≠ 0) (h : ∀ b, X'.mark b = X.mark (a + c * b)) (hf : f ∈ sols X' m) : back a c • f ∈ sols X m :=
  aff_sols (fun b => by rw [h]; congr 1; field_simp; ring) hf

theorem step_mono (X : Line 𝓜) (m a) : Monotone (X.step m a) := fun _ _ l _ h =>
  mem_step.2 ((mem_step.1 h).imp fun _ h => ⟨h.1, below_mono h.2.1 (by omega), h.2.2⟩)

theorem valued_of_obeys {Y} (hY : On {𝓜.site}ᶜ Y) (h : f ∈ obeys Y b m) (d : f ∈ below m) : f ∈ valued Y :=
  back_aff one_ne_zero b f ▸ smul_valued ((mem_valued hY).2 fun k =>
    (lt_or_ge k m).elim ((obeys_iff_jet hY one_ne_zero).1 h k) fun e => by simp [aff_below d b 1 k e]) _

theorem step_le_mark (X : Line 𝓜) (a b) (l : D < m) : X.step m a D ≤ X.mark b := fun v h => by
  obtain ⟨f, h, d, e⟩ := mem_step.1 h
  simpa [e] using valued_of_obeys (X.off b) (mem_sols.1 h b) (below_mono d l) (aff a 1) 0

theorem mark_eq_top (h : b ∉ X.pts \ X.unmarkedPoints) : X.mark b = ⊤ := by
  by_cases e : b ∈ X.pts
  exacts [by simpa [e] using h, X.mark_eq_top e]

theorem step_eq_top (X : Line 𝓜) (h : X.mark a = ⊤) (l : m * (#X.pts - #X.unmarkedPoints) ≤ D) : X.step m a D = ⊤ := top_unique fun v _ => by
  rw [← card_sdiff_of_subset X.unmarkedPoints_subset] at l
  obtain ⟨f, d, e⟩ := exists_solve (isCoprime_van (S := X.pts \ X.unmarkedPoints) (a := a) (by simp [h]) m) 1 (back a 1 • poly 𝓜 fun _ : Fin 1 => v ())
  refine mem_step.2 ⟨van (X.pts \ X.unmarkedPoints) m • f, mem_sols.2 fun b => ?_, van_below.2 (below_mono d (by omega)), ?_⟩
  · by_cases e : b ∈ X.pts \ X.unmarkedPoints
    exacts [obeys_of_mult (van_mult e ..), by simp [mark_eq_top e]]
  · rw [(sub_mult_iff one_ne_zero).1 e 0 one_pos, aff_back one_ne_zero]; rfl

theorem step_translate (X X' : Line 𝓜) (m) (h : ∀ b, X'.mark b = X.mark (a + b)) : X'.step m 0 = X.step m a := by
  funext D; apply Lin.Sub.ext; intro v; simp only [mem_step, aff_id]
  exact ⟨fun ⟨f, hf, d, e⟩ => ⟨back a 1 • f, back_sols one_ne_zero (by simpa) hf, aff_below d _ _, by rwa [aff_back one_ne_zero]⟩,
    fun ⟨f, hf, d, e⟩ => ⟨aff a 1 • f, aff_sols (by simpa) hf, aff_below d _ _, e⟩⟩

theorem Reach.mem_step (h : Reach a f 0 g) (ha : a ∈ X.unmarkedPoints) (hf : f ∈ sols X m) (d : f ∈ below D) (hj : j < k) (l : D + k * #X.pts ≤ E + 1) :
    (fun _ => g.val j) ∈ X.step m a E := by
  obtain ⟨s, hs, d, e, -⟩ := exists_section ha hf d ((h.op (triangular_proj j)).back a 1) k
  simp only [sub_mult_iff one_ne_zero, aff_back one_ne_zero, proj_val] at e
  obtain ⟨s, rfl⟩ := mem_mult.1 ((mult_iff_jet (m := j) one_ne_zero).2 fun i h => (e i (h.trans hj)).trans (by simp [h.ne]))
  refine Jet.mem_step.2 ⟨s, (T_sols (X.mem_unmarkedPoints.1 ha).2).1 hs, below_mono (T_below.1 d) (by omega), ?_⟩
  simpa [aff_T (show a + 1 * 0 = a by simp), shift_val] using e j hj

theorem step_dilate (X X' : Line 𝓜) (m D) (hc : c ≠ 0) (h : ∀ b, X'.mark b = X.mark (c * b)) (h0 : 0 ∈ X.unmarkedPoints) :
    X'.step m 0 D ≤ X.step m 0 (D + #X.pts) := fun v hv => by
  obtain ⟨f, hf, d, e⟩ := mem_step.1 hv
  have := ((Reach.refl 0 (back 0 c • f)).aff c).mem_step (E := D + #X.pts) h0 (back_sols hc (by simpa) hf) (aff_below d _ _) one_pos (by omega)
  rw [aff_id] at e; rwa [aff_back hc, e] at this

theorem rk_sections_affine (X X' : Line 𝓜) (m D) (hc : c ≠ 0) (h : ∀ b, X'.mark b = X.mark (a + c * b)) :
    rk (X'.sections m D) = rk (X.sections m D) :=
  rk_eq_of_smul (· ∈ sols X m) (· ∈ sols X' m) (aff a c) (fun _ => mem_sections) (fun _ => mem_sections) (fun _ => (aff_below_iff hc a).1)
    (fun _ => aff_below_iff hc a) fun g => ⟨fun e => ⟨_, back_sols hc h e, aff_back hc a g⟩, fun ⟨_, hf, e⟩ => e ▸ aff_sols h hf⟩

theorem rk_sections (X : Line 𝓜) (l : m * (#X.pts - #X.unmarkedPoints) ≤ D) : rk (X.sections m D) = D - m * ∑ b ∈ X.pts, (1 - rk (X.mark b)) := by
  rw [← card_sdiff_of_subset X.unmarkedPoints_subset] at l
  rw [← sum_subset (sdiff_subset (t := X.unmarkedPoints)) fun b _ h => by simp [mark_eq_top h]]
  have top := @mark_eq_top (X := X)
  generalize X.pts \ X.unmarkedPoints = S at *
  let A := mat (fun p : S × Fin m => aff p.1.1 1) (·.2) D
  have e : X.sections m D = preimage 𝓜 A (Lin.Sub.pi fun b : S => (X.mark b).pow (Fin m)) := by
    apply GaussianFoundations.Lin.Sub.ext; intro x
    simp only [mem_sections, mem_sols, Theta.mem_preimage, Lin.Sub.mem_pi, Subtype.forall]
    refine forall_congr' fun b => ?_
    by_cases h : b ∈ S
    exacts [by simp [A, h, obeys_iff_jet (X.off b) one_ne_zero, Fin.forall_iff], by simp [h, top h]]
  have onto : image 𝓜 A ⊤ = ⊤ := top_unique fun y _ => by
    obtain ⟨h, d, e⟩ := hermite m fun b : S => back b.1 1 • poly 𝓜 fun k => y (b, k)
    obtain ⟨x, z⟩ := exists_poly (below_mono (numer_below d) l)
    refine Theta.mem_image.2 ⟨x, trivial, funext fun p => ?_⟩
    rw [op_mat, z, (sub_mult_iff one_ne_zero).1 (e p.1) _ p.2.2, aff_back one_ne_zero, poly_val]
  have := excess_preimage (𝓜 := 𝓜) A ⊤ (Lin.Sub.pi fun b : S => (X.mark b).pow (Fin m))
  rw [← sum_coe_sort S]
  simp [← e, onto, excess_eq_rank_sub_rank_inf₂, ← mul_sum] at this ⊢; linarith

theorem sum_rk_jets (W : ∀ D, L.Sub (Fin D)) (P : Pol 𝓜 → Prop) (h : ∀ D x, x ∈ W D ↔ P (poly 𝓜 x)) (hP : ∀ f, P (T a ^ 1 • f) ↔ P f) (D) :
    ∑ j ∈ range D, rk ((image 𝓜 (taylor a 1 (j + 1)) (W (j + 1))).map (.pull fun _ : Unit => 0)) = rk (W D) := by
  induction D with
  | zero => exact le_antisymm (by simp) (by simpa using rk_le_card (W 0))
  | succ D ih =>
    rw [sum_range_succ, ih, rk_map_eq (by simp +contextual [funext_iff]), rk_image,
      rk_eq_of_smul (W' := _ ⊓ _) P (fun f => P f ∧ f ∈ mult (T a ^ 1)) (times (T a ^ 1)) (h D) (fun x => ?_) (fun _ => T_below.1) (fun _ => T_below)]
    · ring
    · exact fun g => ⟨fun ⟨h, f, e⟩ => ⟨f, (hP f).1 (by rwa [← e] at h), e⟩, by rintro ⟨f, h, rfl⟩; exact ⟨(hP f).2 h, f, rfl⟩⟩
    · rw [mult_iff_jet one_ne_zero]; simp [h, funext_iff]

theorem sum_rk_step (X : Line 𝓜) (m D) (h : X.mark a = ⊤) : ∑ j ∈ range D, rk (X.step m a j) = rk (X.sections m D) :=
  sum_rk_jets (X.sections m) (· ∈ sols X m) (fun _ _ => mem_sections) (fun _ => T_sols h) D

theorem rk_le_sum (ha : X.mark a = ⊤) (W : ∀ D, L.Sub (Fin D)) (P : Pol 𝓜 → Prop) (V : ℕ → L.Sub Unit) (Z : K → L.Sub Unit)
    (h : ∀ D x, x ∈ W D ↔ P (poly 𝓜 x)) (hP : ∀ f, P (T a ^ 1 • f) ↔ P f)
    (hV : ∀ j f, P f → f ∈ below (j + 1) → (fun _ => (aff a 1 • f).val 0) ∈ V j)
    (hZ : ∀ b f, P f → ∀ k < m, (fun _ => (aff b 1 • f).val k) ∈ Z b) (D) :
    rk (W D) ≤ ∑ j ∈ range D, rk (V j ⊓ X.step m a j) + m * ∑ b ∈ X.pts, exc (Z b) (X.mark b) := by
  have e : exc (W D) (X.sections m D) ≤ m * ∑ b ∈ X.pts, exc (Z b) (X.mark b) := by
    rw [Line.sections]
    induction X.pts using Finset.cons_induction with
    | empty => simp [excess_eq_rank_sub_rank_inf₂]
    | cons b S _ ih =>
      rw [inf_cons, sum_cons, mul_add]; refine (excess_inf_le₂ ..).trans (add_le_add ?_ ih)
      rw [excess_preimage]; refine (excess_mono₃ (c := (Z b).pow (Fin m)) (fun y hy => ?_) le_rfl).trans (by simp [excess_pow₂])
      obtain ⟨x, hx, rfl⟩ := Theta.mem_image.1 hy
      simpa using fun k : Fin m => hZ b _ ((h D x).1 hx) k k.2
  suffices rk (W D ⊓ X.sections m D) ≤ ∑ j ∈ range D, rk (V j ⊓ X.step m a j) by rw [excess_eq_rank_sub_rank_inf₂] at e; linarith
  rw [← sum_rk_jets (a := a) (fun D => W D ⊓ X.sections m D) (fun f => P f ∧ f ∈ sols X m) (by simp [h, mem_sections]) fun f => (hP f).and (T_sols ha)]
  refine sum_le_sum fun j _ => rk_mono (map_le_iff.2 fun y hy => ?_)
  obtain ⟨x, hx, rfl⟩ := Theta.mem_image.1 hy
  exact ⟨by simpa using hV j _ ((h _ x).1 hx.1) (poly_below x), _, Theta.mem_image.2 ⟨x, hx.2, rfl⟩, rfl⟩

theorem sum_dist_step (X X' : Line 𝓜) (m D) (h : X.mark a = ⊤) (h' : X'.mark a = ⊤) :
    ∑ j ∈ range D, dist (X.step m a j) (X'.step m a j) ≤ m * ∑ b ∈ X.pts ∪ X'.pts, dist (X.mark b) (X'.mark b) := by
  have e {X X' : Line 𝓜} {S} (h : X.mark a = ⊤) (h' : X'.mark a = ⊤) (l : X'.pts ⊆ S) :
      ∑ j ∈ range D, exc (X.step m a j) (X'.step m a j) ≤ m * ∑ b ∈ S, exc (X.mark b) (X'.mark b) := by
    have := rk_le_sum h' (X.sections m) (· ∈ sols X m) (X.step m a) X.mark (fun _ _ => mem_sections) (fun _ => T_sols h)
      (fun j f h d => mem_step.2 ⟨f, h, d, rfl⟩) (fun b f h => (obeys_iff_jet (X.off b) one_ne_zero).1 (mem_sols.1 h b)) D
    rw [← sum_subset l fun b _ e => by simp [X'.mark_eq_top e]]
    simp only [excess_eq_rank_sub_rank_inf₂ (X.step ..), sum_sub_distrib, sum_rk_step X m D h]; linarith
  simpa only [dist_eq_excess_add_excess, sum_add_distrib, mul_add] using add_le_add (e h h' subset_union_right) (e h' h subset_union_left)

theorem sum_excess_step_le_sum_mark (X : Line 𝓜) {Z : L.Sub Unit} (m D) (h : X.mark a = ⊤) (hZ : On {𝓜.site}ᶜ Z) :
    ∑ j ∈ range D, exc Z (X.step m a j) ≤ m * ∑ b ∈ X.pts, exc Z (X.mark b) := by
  have e (f : Pol 𝓜) (h : T a ^ 1 • f ∈ valued Z) : f ∈ valued Z := back_aff one_ne_zero a f ▸ smul_valued ((mem_valued hZ).2 fun k => by
    have := h (aff a 1) (k + 1)
    rw [aff_T (b := 0) (by simp), shift_val] at this; simpa using this) _
  have := rk_le_sum (m := m) h (fun D => Z.pow (Fin D)) (· ∈ valued Z) (fun _ => Z) (fun _ => Z) (fun _ _ => (poly_valued hZ).symm)
    (fun f => ⟨e f, Submodule.smul_mem _ _⟩) (fun _ _ h _ => h _ _) (fun _ _ h _ _ => h _ _) D
  simp only [excess_eq_rank_sub_rank_inf₂ Z (X.step ..), sum_sub_distrib]
  simpa [add_comm] using this

end GaussianFoundations.Theta.Jet
end
end

-- Theta/MarkedLine/Main.lean
section
noncomputable section
namespace GaussianFoundations.Theta.Jet
open Lin.Sub Finset
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] {𝓜 : LargeMatrices K L} {f : Pol 𝓜} {X : Line 𝓜} {k l m α D : ℕ} {a ρ : K}

theorem mult_iff_jets (S : Finset K) (m α) (hρ : ρ ≠ 0) : f ∈ mult (T a ^ l) ↔ ∀ k < l, (aff a ρ • unit S m α a • f).val k = 0 := by
  obtain ⟨U, -, e⟩ := exists_inv (unit_spec S m α a).1 l
  rw [← mult_iff_jet hρ]
  exact ⟨Submodule.smul_mem _ _, fun h => by simpa using sub_mem (Submodule.smul_mem _ U h) (inv_smul_sub e f)⟩

theorem jets_obey (hρ : ρ ≠ 0) (hl : l ≤ m) : jets X.pts ρ m α f ∈ X.obey m l ↔ f ∈ sols X m ∧ ∀ a ∈ X.unmarkedPoints, f ∈ mult (T a ^ l) := by
  have e b := (smul_obeys_iff (f := f) (m := m) (unit_spec X.pts m α b).1).symm.trans (obeys_iff_jet (X.off b) hρ)
  simp only [Line.obey, Lin.Sub.mem_inter, mem_comap, Mat.pull_app, jets_apply, mem_sols, e, mult_iff_jets X.pts m α hρ, X.mem_unmarkedPoints]
  refine ⟨fun h => ⟨fun b k hk => ?_, fun a ha k hk => ?_⟩, fun h p => ?_⟩
  · by_cases z : X.mark b = ⊤
    exacts [by simp [z], by simpa [z] using h (⟨b, not_imp_comm.1 X.mark_eq_top z⟩, ⟨k, hk⟩)]
  · simpa [ha.2, hk, funext_iff] using h (⟨a, ha.1⟩, ⟨k, by omega⟩)
  · split_ifs with z
    exacts [funext fun _ => h.2 _ ⟨p.1.2, z.1⟩ _ z.2, h.1 _ _ p.2.2]

theorem mem_fractions_obey (hρ : ρ ≠ 0) (hl : l ≤ m) {y} : y ∈ fractions 𝓜 X.pts ρ m α ⊓ X.obey m l ↔
    ∃ f ∈ sols X m, f ∈ below (α * #X.pts - l * #X.unmarkedPoints) ∧ jets X.pts ρ m α (van X.unmarkedPoints l • f) = y := by
  have e {f} := van_sols (X := X) (f := f) (k := l) (m := m) fun _ h => (X.mem_unmarkedPoints.1 h).2
  rw [Lin.Sub.mem_inf, mem_fractions hρ]; constructor
  · rintro ⟨⟨f, d, rfl⟩, h⟩
    rw [jets_obey hρ hl] at h
    obtain ⟨f, rfl⟩ := mem_mult.1 (mult_van h.2)
    exact ⟨f, e.1 h.1, van_below.1 d, rfl⟩
  · rintro ⟨f, h, d, rfl⟩
    exact ⟨⟨_, van_below.2 d, rfl⟩, (jets_obey hρ hl).2 ⟨e.2 h, fun _ h => van_mult h ..⟩⟩

theorem rk_fractions (X : Line 𝓜) (hρ : ρ ≠ 0) (hα : α ≤ m) (hl : l ≤ m) :
    rk (fractions 𝓜 X.pts ρ m α ⊓ X.obey m l) = rk (X.sections m (α * #X.pts - l * #X.unmarkedPoints)) := by
  let A := mat (fun p : X.pts × Fin m => aff p.1.1 ρ * times (unit X.pts m α p.1 * van X.unmarkedPoints l)) (·.2) (α * #X.pts - l * #X.unmarkedPoints)
  have e x : op 𝓜 A x = jets X.pts ρ m α (van X.unmarkedPoints l • poly 𝓜 x) := by ext; simp only [A, op_mat, jets_apply, mul_smul, times_smul]
  rw [← rk_image_eq (𝓜 := 𝓜) (A := A) fun x _ h => ?_]
  · congr 1; apply GaussianFoundations.Lin.Sub.ext; intro y; simp only [mem_fractions_obey hρ hl, Theta.mem_image, e, mem_sections]
    refine ⟨fun ⟨f, h, d, z⟩ => ?_, fun ⟨x, h, z⟩ => ⟨_, h, poly_below x, z⟩⟩
    obtain ⟨x, rfl⟩ := exists_poly d; exact ⟨x, h, z⟩
  have : van X.unmarkedPoints l • poly 𝓜 x = 0 := eq_zero_of_mult (below_mono (van_below.2 (poly_below x)) (Nat.mul_le_mul_right _ hα)) fun a ha =>
    (mult_iff_jets X.pts m α hρ).2 fun k hk => congrFun ((e x).symm.trans h) (⟨a, ha⟩, ⟨k, hk⟩)
  exact poly_eq_zero (𝓜 := 𝓜) (by simpa using van_below.1 (below_zero.2 this))

theorem exists_unit (X : Line 𝓜) (α) (hρ : ρ ≠ 0) (h : l + k ≤ m) (a : X.unmarkedPoints) : ∃ V, IsCoprime V (T a.1) ∧ ∀ (f : Pol 𝓜) j,
    (X.window h).app (jets X.pts ρ m α (van X.unmarkedPoints l • f)) (a, j) = (aff a.1 ρ • V • f).val j := by
  refine ⟨pw (.C ρ) ^ l * (unit X.pts m α a * van (X.unmarkedPoints.erase a) l), .mul_left (isCoprime_factorialPower ⟨.C ρ⁻¹, 0, ?_⟩).pow_left
    ((unit_spec ..).1.mul_left (isCoprime_van (notMem_erase _ _) l)), fun f j => ?_⟩
  · simp [← Polynomial.C_mul, hρ]
  have e (f : Pol 𝓜) : aff a.1 ρ • pw (.C ρ) ^ l • f = pw (.C ρ) ^ l • aff a.1 ρ • f := by
    rw [← map_pow]; simp only [← times_smul, ← mul_smul]
    exact congrArg (· • f) (ops_ext (by simp [-map_pow]))
  rw [Line.window, Mat.pull_app]; dsimp only [jets_apply]
  rw [← van_erase a.2, smul_smul, mul_left_comm, mul_smul, aff_T (b := 0) (by simp), shift_val, mul_smul (_ ^ l), e]; simp

theorem layer_le (X : Line 𝓜) (h : l + k ≤ m) (hρ : ρ ≠ 0) : (fractions 𝓜 X.pts ρ m α ⊓ X.obey m l).map (X.window h) ≤
    pi fun a : X.unmarkedPoints => (X.step m a (α * #X.pts - l * #X.unmarkedPoints + k * #X.pts)).pow (Fin k) := map_le_iff.2 fun y hy => by
  obtain ⟨f, hf, d, rfl⟩ := (mem_fractions_obey hρ (by omega)).1 hy
  refine Lin.Sub.mem_pi.2 fun a => Lin.Sub.mem_pow.2 fun j => ?_
  obtain ⟨V, -, e⟩ := exists_unit X α hρ h a
  rw [e]; exact (((Reach.refl a.1 f).smul V).aff ρ).mem_step a.2 hf d j.2 (Nat.le_succ _)

theorem le_layer (X : Line 𝓜) (h : l + k ≤ m) (hρ : ρ ≠ 0) (hD : D + k * #X.pts + l * #X.unmarkedPoints < α * #X.pts) :
    (pi fun a : X.unmarkedPoints => (X.step m a D).pow (Fin k)) ≤ (fractions 𝓜 X.pts ρ m α ⊓ X.obey m l).map (X.window h) := fun v hv => by
  rw [← univ_sum_single v]; refine sum_mem fun ⟨a, j⟩ _ => ?_
  choose V hV e using exists_unit X α hρ h
  obtain ⟨U, -, hU⟩ := exists_inv (hV a) k
  obtain ⟨f, hf, d, z⟩ := mem_step.1 (Lin.Sub.mem_pow.1 (Lin.Sub.mem_pi.1 hv a) j)
  obtain ⟨s, hs, d, here, away⟩ := exists_section a.2 hf d
    ((((((Reach.refl a.1 f).aff 1).smul (T 0 ^ j.1)).op (triangular_proj j)).back a.1 ρ).smul U) k
  refine Lin.Sub.mem_map.2 ⟨_, (mem_fractions_obey hρ (by omega)).2 ⟨s, hs, below_mono d (by omega), rfl⟩, funext fun ⟨b, i⟩ => ?_⟩
  rw [e]
  obtain rfl | ne := eq_or_ne b a
  · rw [(sub_mult_iff hρ).1 (solve hU here) i i.2, aff_back hρ, proj_val]
    simp +contextual [Pi.single_apply, Fin.ext_iff, shift_val, z]
  · rw [(mult_iff_jet hρ).1 (Submodule.smul_mem _ _ (away b (mem_erase.2 ⟨Subtype.val_injective.ne ne, X.unmarkedPoints_subset b.2⟩))) i i.2]
    simp [ne]

instance lines : Lines 𝓜 where
  step_mono := step_mono
  step_le_mark X := step_le_mark X
  step_eq_top X := step_eq_top X
  rk_sections X := rk_sections X
  sum_rk_step X := sum_rk_step X
  sum_dist_step X X' := sum_dist_step X X'
  sumExcessStep X := sum_excess_step_le_sum_mark X
  step_translate X X' := step_translate X X'
  step_dilate X X' := step_dilate X X'
  rk_sections_affine X X' := rk_sections_affine X X'
  rk_fractions X := rk_fractions X
  layer_le X _ _ _ _ _ h hρ _ := layer_le X h hρ
  le_layer X _ _ _ _ _ _ h hρ _ := le_layer X h hρ

end GaussianFoundations.Theta.Jet
end
end

-- Theta/Marks/ShortValue.lean
section
noncomputable section
namespace GaussianFoundations.Theta
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] {𝓜 : LargeMatrices K L}

open Ideles

end GaussianFoundations.Theta
namespace GaussianFoundations.Theta.Marks
open Finset Filter Topology MeasureTheory
open Ideles hiding Class
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] {𝓜 : LargeMatrices K L} (X : Line 𝓜) {a b : K} {C : ℝ}

def marked : Line 𝓜 := X.restrict (X.mark · ≠ ⊤)

def part : ℝ := #(marked X).pts / #X.pts

def Short (m : ℕ) (s γ : ℝ) : Prop := ∃ D ≤ m * #(marked X).pts, rk (X.sections m D) + γ * m * #(marked X).pts ≤ D * s

variable {X} in
theorem mem_marked : b ∈ (marked X).pts ↔ X.mark b ≠ ⊤ := by simpa [marked] using not_imp_comm.1 X.mark_eq_top
theorem marked_subset : (marked X).pts ⊆ X.pts := fun _ => by simp +contextual [marked]
@[simp] theorem marked_mark : (marked X).mark b = X.mark b := by simp +contextual [marked]
theorem card_marked : #(marked X).pts = #X.pts - #X.unmarkedPoints := by
  rw [← card_sdiff_of_subset X.unmarkedPoints_subset]; congr 1; ext; simp +contextual [marked]

theorem mark_ne_top {T : Test 𝓜} {x z} : (T.line x z).mark a ≠ ⊤ ↔ a ∈ Ideles.box x z ∧ ‖arch (site x z a)‖ ≤ 2⁻¹ := by simp [T.eq_top]

variable (𝓜) in
theorem exists_part : ∃ μ > 0, ∀ δ > 0, ∀ᶠ x in fine K, ∀ (T : Test 𝓜) z, |part (T.line x z) - μ| < δ := by
  refine ⟨(law K).real {z | ‖arch z - 0‖ ≤ 2⁻¹}, ?_, fun δ p =>
    ((IsTest.ball one_ne_zero 0 (ρ := 2⁻¹) (by simp)).proportion_near (fun p => p) p).mono fun x h T z => ?_⟩
  · have p {s} (n : s ∈ 𝓝 0) (l : s ⊆ cube K 1) : 0 < volume.real s :=
      ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds _ n).ne' (measure_ne_top_of_subset l isCompact_cube.measure_ne_top)
    rw [law_real]
    exact div_pos (p (inter_mem (cube_mem_nhds one_pos) (mem_of_superset (cube_mem_nhds (r := 2⁻¹) (by simp)) fun z h => by simpa using h.1))
      Set.inter_subset_left) (p (cube_mem_nhds one_pos) le_rfl)
  · rw [part, Test.line_pts]; convert h z using 6; ext; rw [mem_marked, mark_ne_top]; simp

theorem rk_sections_le [Lines 𝓜] {m D : ℕ} (l : D ≤ m) (a b) : rk (X.sections m D) ≤ D * rk (X.mark a ⊓ X.mark b) := by
  obtain ⟨o, h⟩ := Infinite.exists_notMem_finset X.pts
  rw [← Lines.sum_rk_step X m D (X.mark_eq_top h)]
  refine (sum_le_card_nsmul _ _ _ fun j k => rk_mono (le_inf (Lines.step_le_mark X o a ?_) (Lines.step_le_mark X o b ?_))).trans (by simp) <;>
    exact (mem_range.1 k).trans_le l

variable [PrimeFacts K]

variable (𝓜) in
set_option maxHeartbeats 2400000 in
theorem exists_bubbles : ∃ k > 0, ∀ h > (0 : ℝ), ∀ᶠ x in fine K, ∀ (T : Test 𝓜) z, let X := marked (T.line x z)
    ∃ ρ r p θ, IsRadius X.pts ρ r ∧ (∀ a ∈ X.pts, #(X.bubble p θ a).pts ≤ k) ∧ ∀ m : ℕ, 1 ≤ h * m * 2 → X.Bubbling ρ p θ m 2 h := by
  obtain ⟨t, pt, lt⟩ := exists_between (a₁ := 0) (a₂ := volume.real (interior (cube K 2⁻¹))) (ENNReal.toReal_pos
    (Measure.measure_pos_of_mem_nhds _ (interior_mem_nhds.2 (cube_mem_nhds (by simp)))).ne'
    (measure_ne_top_of_subset interior_subset isCompact_cube.measure_ne_top))
  obtain ⟨d, pd, H⟩ := eventually_fine.1 ((lt_sites isCompact_cube le_rfl lt).and ((card_box_bounds K).and
    ((tendsto_inorm.eventually_le_const pt).and (tendsto_inorm.eventually_le_const one_pos))))
  obtain ⟨A, pA, S, ρ, hρ⟩ := exists_radii K
  obtain ⟨k, hk⟩ := exists_nat_ge (2 * volume.real (cube K 1) / (d / 2))
  refine ⟨k + 1, by simp, fun h ph => ?_⟩
  have big : Tendsto (fun x => (inorm x)⁻¹ * (d / 2)) (fine K) atTop :=
    (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_inorm, .of_forall inorm_pos⟩)).atTop_mul_const (by positivity)
  filter_upwards [big.eventually (PrimeFacts.exists_prime (K := K) 2 one_lt_two), S.eventually_all.2 fun v _ => big.eventually_ge_atTop (pnorm v),
    big.eventually_ge_atTop (Real.exp (A / (d / 2) / (h ^ 2 * 2))), tendsto_inorm.eventually_le_const one_pos] with x ⟨⟨v, _⟩, lo, hi⟩ out log one T z X
  obtain ⟨y, rfl⟩ := mul_right_surjective (primeIdele v ^ 1) x
  dsimp only at *
  have e : inorm (y * primeIdele v ^ 1) * pnorm v = inorm y := by simp [(pnorm_pos v).ne']
  replace out : v ∉ S := fun m => (out v m).not_gt lo
  replace log := (Real.le_log_iff_exp_le (pnorm_pos v)).2 (log.trans lo.le)
  rw [inv_mul_lt_iff₀ (inorm_pos _), e] at lo; rw [mul_left_comm, le_inv_mul_iff₀ (inorm_pos _), e] at hi
  obtain ⟨two, few, small, one'⟩ := H y (by linarith)
  obtain ⟨rad, val, same⟩ := hρ y one'
  have mem {a} (m : a ∈ X.pts) b : b ∈ (X.bubble v (ord v y) a).pts ↔ site y (site (y * primeIdele v ^ 1) z a) (b - a) ∈ cube K 2⁻¹ := by
    have i := mem_bubble (b := b - a) (mark_ne_top.1 (mem_marked.1 m)).1
    have e : arch (site (y * primeIdele v ^ 1) z b) = arch (site y (site (y * primeIdele v ^ 1) z a) (b - a)) := by simp [site]; ring
    rw [add_sub_cancel] at i
    simp only [Line.bubble, Line.restrict_pts, mem_filter]
    rw [mem_marked, mark_ne_top, and_right_comm, ← i, e, Ideles.mem_box]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨cube_mono (by norm_num) h, h.1⟩⟩
  have sub {a} (m : a ∈ X.pts) b k := Ideles.mem_box.2 (cube_mono (by norm_num) ((mem m b).1 k))
  refine ⟨_, _, v, ord v y, fun a i b j => (hρ _ one).1 z a (marked_subset _ i) b (marked_subset _ j), fun a m => ?_, fun m l =>
    ⟨two_pos, ph, l, (same v out 1).trans_le (val v), fun a m => ?_, fun a m => ⟨ρ y, (same v out 1).symm, fun b i c j n => ?_⟩⟩⟩
  · refine (card_le_card_of_injOn (· - a) (sub m) sub_left_injective.injOn).trans (Nat.le_succ_of_le (Nat.cast_le.1 (le_trans ?_ hk)))
    exact (le_div_iff₀' (by positivity)).2 (le_trans (mul_le_mul_of_nonneg_right lo.le (Nat.cast_nonneg _)) (few _).2)
  · have := Nat.one_lt_cast.1 ((lt_mul_iff_one_lt_right (inorm_pos y)).1 (small.trans_lt (two (site (y * primeIdele v ^ 1) z a))))
    obtain ⟨b, i, c, j, n⟩ := (Set.one_lt_ncard (finite_sites isCompact_cube ..)).1 this
    exact_mod_cast one_lt_card.2 ⟨b + a, (mem m _).2 (by rwa [add_sub_cancel_right]), c + a, (mem m _).2 (by rwa [add_sub_cancel_right]), by simpa⟩
  · have := rad _ _ (sub m b i) _ (sub m c j) (by simpa)
    rw [sub_sub_sub_cancel_right] at this
    refine ⟨this.1, fun w => (this.2 w).trans ?_⟩
    gcongr; exact le_trans (by gcongr) ((div_le_iff₀' (by positivity)).1 log)

theorem exists_short [Lines 𝓜] (B : Bubbles 𝓜 C) {c : ℝ} (pc : 0 < c) : ∃ γ > 0, ∃ m₀, ∀ᶠ x in fine K, ∀ (T : Test 𝓜) z s, let X := T.line x z
    (∀ a b, X.mark a ≠ ⊤ → X.mark b ≠ ⊤ → a ≠ b → rk (X.mark a ⊓ X.mark b) ≤ s - c) → ∀ m ≥ m₀, Short X m s γ := by
  obtain ⟨k, pk, H⟩ := exists_bubbles 𝓜
  have := B.one_le
  obtain ⟨h, ph, e⟩ : ∃ h > 0, c = 4 * k * (C * h) := ⟨c / (4 * k * C), by positivity, by field_simp⟩
  obtain ⟨m₀, big⟩ := exists_nat_ge h⁻¹
  refine ⟨C * h, by positivity, k + m₀, (H h ph).mono fun x H T z s => ?_⟩
  intro X far m l
  obtain ⟨ρ, r, p, θ, rad, few, bub⟩ := H T z
  replace bub := bub m (by linarith [(inv_le_iff_one_le_mul₀ ph).1 (big.trans (Nat.cast_le.2 (le_of_add_le_right l)))])
  refine ⟨m / k * #(marked X).pts, by gcongr; apply Nat.div_le_self, ?_⟩
  have main := (B.rk_le _ rad bub (m.div_le_self k)).trans (sum_le_card_nsmul _ _ ((m / k : ℕ) * (s - c) + C * h * m) fun a i => by
    have two := bub.le_card a i
    obtain ⟨b, hb, b', hb', n⟩ := one_lt_card.1 (Nat.ofNat_le_cast.1 two)
    rw [add_le_add_iff_right, div_le_iff₀ (by linarith)]
    refine (rk_sections_le _ ((Nat.mul_le_mul_left _ (few a i)).trans (m.div_mul_le_self k)) b b').trans ?_
    rw [Nat.cast_mul, mul_right_comm]; gcongr
    simp only [Line.bubble, Line.restrict_pts, mem_filter, mem_marked] at hb hb'
    simpa only [Line.bubble, Line.restrict_mark, hb.2, hb'.2, ↓reduceIte, marked_mark] using far b b' hb.1 hb'.1 n)
  rw [Lines.rk_sections_affine X (marked X) (a := 0) _ _ one_ne_zero (by simp), nsmul_eq_mul] at main
  have : C * h * m * #(marked X).pts ≤ C * h * (2 * k * (m / k) : ℕ) * #(marked X).pts := by
    gcongr; nlinarith [m.div_add_mod k, m.mod_lt pk, Nat.div_pos (le_of_add_le_left l) pk]
  subst e; push_cast at this ⊢; linarith

end GaussianFoundations.Theta.Marks
end
end

-- Theta/Marks/ValueCharge.lean
section
noncomputable section
namespace GaussianFoundations.Theta.Marks
open GaussianFoundations.Flag Finset
open scoped Classical BigOperators
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] {𝓜 : LargeMatrices K L} [Lines 𝓜] {X X' : Line 𝓜} {a : K}
  {c ε B s δ γ : ℝ} {m : ℕ}

theorem le_sum_meanOn {Q : Flag (L.Sub Unit)} (on : ∀ t, On {𝓜.site}ᶜ (Q t)) (z : Q.mean = 0) (u : X.mark a = ⊤) (m : ℕ) {v : ℝ}
    (h : ∀ b, X.mark b ≠ ⊤ → v ≤ Q.meanOn (X.mark b)) : m * #(marked X).pts * v ≤ ∑ j ∈ range (m * #X.pts), Q.meanOn (X.step m a j) := by
  have i V : Integrates (fun t => exc (Q t) V - (if t ≤ 0 then 1 else 0) * (1 - rk V)) (-Q.meanOn V) :=
    (Q.integrates_mean.sub (Q.integrates_meanOn V)).congr (fun t => by split <;> simp [excess_eq_rank_sub_rank_inf₂]; ring) (by simp [z])
  have e : ∑ j ∈ range (m * #X.pts), (1 - rk (X.step m a j)) = m * ∑ b ∈ X.pts, (1 - rk (X.mark b)) := by
    rw [sum_sub_distrib, Lines.sum_rk_step X _ _ u, Lines.rk_sections X (by gcongr; omega)]; simp
  have := (Integrates.sum (range (m * #X.pts)) fun j => i (X.step m a j)).le ((Integrates.sum X.pts fun b => i (X.mark b)).mul m) fun t => by
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, e]; linarith [Lines.sumExcessStep X m (m * #X.pts) u (on t)]
  simp only [sum_neg_distrib, mul_neg, neg_le_neg_iff] at this
  refine le_trans ?_ this
  rw [mul_assoc, ← nsmul_eq_mul _ v]; gcongr
  exact (card_nsmul_le_sum _ _ _ fun b k => h b (mem_marked.1 k)).trans
    (sum_subset (marked_subset X) fun b _ k => by simp [not_not.1 (mt mem_marked.2 k), z]).le

theorem sum_meanOn_le (W : Witness L {𝓜.site}ᶜ c ε B s) (u : X.mark a = ⊤) (h : ∀ b, X.mark b ≠ ⊤ → rk (X.mark b) = s) {D}
    (l : D ≤ m * #(marked X).pts) : ∑ j ∈ range (m * #X.pts), (W.Q.meanOn (X.step m a j) + W.R.meanOn (X.step m a j)) ≤
      m * #(marked X).pts * W.Φ + ε * (rk (X.sections m D) - D * (s - c)) := by
  have e : ∑ b ∈ X.pts, (1 - rk (X.mark b)) = ∑ _ ∈ (marked X).pts, (1 - s) := (sum_subset_zero_on_sdiff (marked_subset X)
    (fun b k => by simp [not_not.1 (mt mem_marked.2 (mem_sdiff.1 k).2)]) fun b k => by rw [h b (mem_marked.1 k)]).symm
  rw [← sum_subset (range_mono (Nat.mul_le_mul_left m (card_le_card (marked_subset X)))) fun j _ k => by
    simp [Lines.step_eq_top X (D := j) (m := m) u (by simpa [card_marked] using k), W.mean_Q, W.mean_R]]
  refine (sum_le_sum (g := fun j => W.Φ + W.t * (rk (X.step m a j) - s) + if j ∈ range D then ε * (rk (X.step m a j) - (s - c)) else 0)
    fun j _ => by split; exacts [W.strict _, by simpa using W.tangent _]).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_ite_mem, inter_eq_right.2 (range_mono l), ← mul_sum, ← mul_sum, sum_sub_distrib, sum_sub_distrib,
    Lines.sum_rk_step X _ _ u, Lines.sum_rk_step X _ _ u, Lines.rk_sections X (by rw [card_marked]), e]
  simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_mul]; linarith

theorem abs_sum_value {f : L.Sub Unit → ℝ} {Λ : ℝ} (p : 0 ≤ Λ) (h : ∀ V W, f V ≤ f W + δ + Λ * dist V W) (u : a ∈ X.unmarkedPoints) (pm : 0 < m) :
    |(∑ j ∈ range (m * #X.pts), f (X.step m a j)) / (m * #X.pts) - 𝔼 i ∈ range m, f (X.value m a i)| ≤ δ + Λ / m := by
  have pn := card_pos.2 ⟨a, X.unmarkedPoints_subset u⟩
  have key k : |∑ j ∈ range (k * #X.pts), f (X.step m a j) - #X.pts * ∑ i ∈ range k, f (X.value m a i)| ≤
      Finset.card X.pts * (k * δ + Λ * rk (X.value m a k)) := by
    induction k with
    | zero => simpa using mul_nonneg (Nat.cast_nonneg _) (mul_nonneg p (rk_nonneg _))
    | succ k ih =>
      have := (abs_sum_le_sum_abs (fun j => f (X.step m a (k * #X.pts + j)) - f (X.value m a k)) (range #X.pts)).trans
        (sum_le_card_nsmul _ _ (δ + Λ * (rk (X.value m a (k + 1)) - rk (X.value m a k))) fun j l => by
          have d : Λ * dist (X.value m a k) (X.step m a (k * #X.pts + j)) ≤ Λ * (rk (X.value m a (k + 1)) - rk (X.value m a k)) := by
            rw [dist_of_le (a := X.value m a k) (Lines.step_mono X m a (by simp))]; gcongr
            apply rk_mono; exact Lines.step_mono X m a (by linarith [mem_range.1 l])
          rw [abs_sub_le_iff, sub_le_iff_le_add, sub_le_iff_le_add]
          exact ⟨(h _ (X.value m a k)).trans (by rw [dist_comm]; linarith), (h _ (X.step m a (k * #X.pts + j))).trans (by linarith)⟩)
      rw [Nat.succ_mul, sum_range_add, sum_range_succ]
      simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at this
      convert (abs_add_le ..).trans (add_le_add ih this) using 1 <;> push_cast <;> ring_nf
  have : |_| ≤ #X.pts * (m * δ + Λ * 1) := (key m).trans (by gcongr; exact rk_le_one _)
  rw [expect_eq_sum_div_card, card_range, div_sub' (by positivity), abs_div, abs_of_pos (a := (m * _ : ℝ)) (by positivity), div_le_iff₀ (by positivity)]
  convert this using 1 <;> field_simp

theorem separate (W : Witness L {𝓜.site}ᶜ c ε B s) (pε : 0 < ε) (pδ : 0 < δ) (pm : 0 < m) (big : B / δ / m ≤ δ)
    (u : a ∈ X.unmarkedPoints) (u' : a ∈ X'.unmarkedPoints) (h : ∀ b, X.mark b ≠ ⊤ → W.Φ - δ ≤ W.Q.meanOn (X.mark b))
    (h' : ∀ b, X'.mark b ≠ ⊤ → -δ ≤ W.R.meanOn (X'.mark b)) (r : ∀ b, X'.mark b ≠ ⊤ → rk (X'.mark b) = s) (short : Short X' m (s - c) γ)
    (near : |part X - part X'| ≤ δ) (gain : 9 * δ ≤ ε * γ * part X') : δ ≤ B / δ * 𝔼 i ∈ range m, dist (X'.value m a i) (X.value m a i) := by
  have cont := meanOn_le_add W.Q W.norm_Q pδ
  have p : 0 ≤ B / δ := div_nonneg ((sq_nonneg _).trans W.norm_Q) pδ.le
  have e (X : Line 𝓜) (v : ℝ) : m * #(marked X).pts * v / (m * #X.pts) = part X * v := by rw [part]; field_simp
  have le (X : Line 𝓜) : part X * δ ≤ δ :=
    mul_le_of_le_one_left pδ.le (div_le_one_of_le₀ (mod_cast card_le_card (marked_subset X)) (by positivity))
  have low := div_le_div_of_nonneg_right (le_sum_meanOn W.on_Q W.mean_Q (X.mem_unmarkedPoints.1 u).2 m h) (c := (m * #X.pts : ℝ)) (by positivity)
  have high : (∑ j ∈ range (m * #X'.pts), W.Q.meanOn (X'.step m a j)) / (m * #X'.pts) ≤ part X' * (W.Φ + δ - ε * γ) := by
    obtain ⟨D, l, k⟩ := short
    have := sum_meanOn_le W (X'.mem_unmarkedPoints.1 u').2 r l
    rw [sum_add_distrib] at this; rw [← e]; gcongr
    linarith [le_sum_meanOn W.on_R W.mean_R (X'.mem_unmarkedPoints.1 u').2 m h', mul_le_mul_of_nonneg_left k pε.le]
  have d := expect_le_expect (s := range m) fun i _ => cont (X.value m a i) (X'.value m a i)
  simp only [expect_add_distrib, expect_const (nonempty_range_iff.2 pm.ne'), ← mul_expect, dist_comm (X.value m a _)] at d
  have : |(part X - part X') * W.Φ| ≤ δ * 1 := by rw [abs_mul]; gcongr; exact W.abs_le
  linarith [(abs_le.1 (abs_sum_value p cont u pm)).2, (abs_le.1 (abs_sum_value p cont u' pm)).1, (abs_le.1 this).1, le X, le X', e X (W.Φ - δ)]

end GaussianFoundations.Theta.Marks
end
end

-- Theta/Boxes.lean
section
noncomputable section
namespace GaussianFoundations.Theta
open Finset Filter Topology MeasureTheory
open Ideles hiding Class
open scoped Classical BigOperators
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] [Reductions L] {𝓜 : LargeMatrices K L} {V : L.Div} {C h : ℝ}

theorem mean_mono {F G : Adele K → ℝ} (i : Integrable F (law K)) (j : Integrable G (law K)) (h : ∀ z ∈ cube K 1, F z ≤ G z) :
    ∫ z, F z ∂law K ≤ ∫ z, G z ∂law K := integral_mono_ae i j (ae_mem_cube.mono h)

theorem mean_le_affine {F G : Adele K → ℝ} (i : Integrable F (law K)) (j : Integrable G (law K)) (a b : ℝ)
    (h : ∀ z ∈ cube K 1, F z ≤ a * G z + b) : ∫ z, F z ∂law K ≤ a * ∫ z, G z ∂law K + b := by
  simpa [integral_add (j.const_mul a), integral_const_mul] using mean_mono i ((j.const_mul a).add (integrable_const b)) h

def meanDist (V : L.Div) (f g : Adele K → L.Sub Unit) : ℝ := ∫ z, dist (red V (f z)) (red V (g z)) ∂law K

section
variable {f g k : Adele K → L.Sub Unit}

theorem integrable_dist (p : IsStep f) (q : IsStep g) : Integrable (fun z => dist (red V (f z)) (red V (g z))) (law K) :=
  ((p.prod q).comp fun X => dist (red V X.1) (red V X.2)).integrable

theorem meanDist_comm : meanDist V f g = meanDist V g f := by simp [meanDist, dist_comm]

theorem meanDist_triangle (p : IsStep f) (q : IsStep g) (r : IsStep k) : meanDist V f k ≤ meanDist V f g + meanDist V g k :=
  (mean_mono (integrable_dist p r) ((integrable_dist p q).add (integrable_dist q r)) fun _ _ => dist_triangle ..).trans
    (integral_add (integrable_dist p q) (integrable_dist q r)).le

theorem meanDist_le (h : ∀ z ∈ cube K 1, dist (f z) (g z) ≤ C) : meanDist V f g ≤ C :=
  (integral_mono_of_nonneg (.of_forall fun _ => dist_nonneg) (integrable_const C)
    (ae_mem_cube.mono fun z m => ((red V).dist_le ..).trans (h z m))).trans (by simp)

theorem meanDist_le_zero (p : IsStep f) (q : IsStep g) : meanDist V f g ≤ meanDist 0 f g :=
  mean_mono (integrable_dist p q) (integrable_dist p q) fun _ _ => by simpa using (red V).dist_le ..

theorem abs_meanDist_sub {f' g'} (p : IsStep f) (q : IsStep g) (p' : IsStep f') (q' : IsStep g') :
    |meanDist V f g - meanDist V f' g'| ≤ meanDist V f f' + meanDist V g g' := by
  have a := meanDist_comm (V := V) (f := f) (g := f')
  have b := meanDist_comm (V := V) (f := g) (g := g')
  exact abs_le.2 ⟨by linarith [meanDist_triangle (V := V) p' p q', meanDist_triangle (V := V) p q q'],
    by linarith [meanDist_triangle (V := V) p p' q, meanDist_triangle (V := V) p' q' q]⟩

end

variable (K) in
def radiusSize : ℝ := (exists_radii K).choose

def radius : Idele K → Kˣ := (exists_radii K).choose_spec.2.choose_spec.choose

variable {x : Idele K} {z : Adele K} {p : Place K} {j g k : ℕ}

variable (K) in
theorem radiusSize_pos : 0 < radiusSize K := one_pos.trans_le (exists_radii K).choose_spec.1

theorem isRadius (h : inorm x ≤ 1) (z) : IsRadius (Ideles.box x z) (radius x) (radiusSize K / inorm x) :=
  ((exists_radii K).choose_spec.2.choose_spec.choose_spec x h).1 z

theorem inorm_mul_prime (x : Idele K) (p) (j : ℕ) : inorm (x * primeIdele p ^ j) ≤ inorm x := by
  rw [map_mul, map_pow, inorm_primeIdele]
  exact mul_le_of_le_one_right (inorm_pos x).le (pow_le_one₀ (by positivity) (Nat.cast_inv_le_one _))

theorem log_pnorm_pos (p : Place K) : 0 < Real.log (pnorm p) := Real.log_pos (mod_cast one_lt_pnorm p)

theorem tendsto_log_pnorm : Tendsto (fun p : Place K => Real.log (pnorm p)) cofinite atTop :=
  Real.tendsto_log_atTop.comp (tendsto_atTop.2 fun t => (Ideles.finite_pnorm_le K t).subset fun p (h : ¬t ≤ pnorm p) => (le_of_not_ge h :))

variable (K) in
def density : ℝ := volume.real (cube K 1) / 2

variable (K) in
theorem density_pos : 0 < density K := half_pos (volume_cube_pos K one_pos)

namespace Test
variable (T : Test 𝓜)

theorem isStep_line (x) : IsStep (T.line x) := T.isTest.isStep_of_box x fun z _ z' _ e h =>
  Line.ext e (funext fun a => by simp +contextual only [line_mark, e, h])

theorem isStep_val (m x) : IsStep (T.val m x) := by
  simpa only [T.eq_top] using! ((T.isStep_line x).prod T.isTest.isStep).comp fun X => if X.2 = ⊤ then stack m (X.1.value m 0) else ⊥

theorem integrable (x) (F : Line 𝓜 → ℝ) : Integrable (fun z => F (T.line x z)) (law K) := ((T.isStep_line x).comp F).integrable

def count (g k : ℕ) (x : Idele K) : ℝ := ∫ z, (T.line x z).count g k ∂law K

structure Fits (h : ℝ) (p : Place K) (x : Idele K) : Prop where
  le_one : inorm x ≤ 1
  unit : ‖(T.N : p.adicCompletion K)‖ = 1
  bubbling (j : ℕ) (z) {m} : 0 < m →
    (T.line (x * primeIdele p ^ j) z).Bubbling (radius (x * primeIdele p ^ j)) p (ord p x) m (density K / inorm x) h

variable (𝓜) in
theorem exists_fits (pos : 0 < h) : ∃ b > 0, ∀ T : Test 𝓜, ∀ᶠ p in cofinite, ∀ x, inorm x ≤ b → T.Fits h p x := by
  obtain ⟨b, b0, B⟩ := eventually_fine.1 (card_box_bounds K)
  have d := density_pos K
  refine ⟨min b (min 1 (h * density K)), by positivity, fun T => ?_⟩
  filter_upwards [eventually_norm_nat K T.isTest.ne_zero, (exists_radii K).choose_spec.2.choose.eventually_cofinite_notMem,
    (tendsto_log_pnorm.const_mul_atTop (by positivity : 0 < h ^ 2 * density K)).eventually_ge_atTop (radiusSize K)] with p u S big x l
  simp only [le_min_iff] at l
  obtain ⟨-, v, e⟩ := (exists_radii K).choose_spec.2.choose_spec.choose_spec x l.2.1
  have x0 := inorm_pos x
  refine ⟨l.2.1, u, fun j z m m0 => ?_⟩
  have pts {a} (h : a ∈ Ideles.box (x * primeIdele p ^ j) z) :=
    (by ext; simp [Line.bubble] : ((T.line (x * primeIdele p ^ j) z).bubble p (ord p x) a).pts =
      {b ∈ Ideles.box (x * primeIdele p ^ j) z | p.valuation K (b - a) ≤ .exp (ord p x)}).trans (bubble_eq h)
  refine ⟨by positivity, pos, ?_, (e p S j).trans_le (v p), fun a m => ?_, fun a m => ⟨radius x, (e p S j).symm, ?_⟩⟩
  · grw [← (Nat.one_le_cast (α := ℝ)).2 m0, mul_one, ← mul_div_assoc, one_le_div x0, l.2.2]
  · rw [pts m, card_map, div_le_iff₀' x0]; exact (B x l.1 _).1
  rw [pts m]
  simp only [IsRadius, forall_mem_map, Equiv.coe_toEmbedding, Equiv.coe_addLeft, add_sub_add_left_eq_sub, add_ne_add_right]
  refine fun b m c n e => (isRadius l.2.1 _ b m c n e).imp_right fun H w => (H w).trans ?_
  grw [big]; ring_nf; rfl

theorem similar_bubble (u : ‖(T.N : p.adicCompletion K)‖ = 1) {a} (m : a ∈ Ideles.box (x * primeIdele p ^ j) z) :
    Similar ((T.line (x * primeIdele p ^ j) z).bubble p (ord p x) a) (T.line x (site (x * primeIdele p ^ j) z a)) a 1 :=
  ⟨one_ne_zero, fun b => by
    have e := mem_bubble (b := b) m
    have := T.isTest.site_bubble (b := b) u m
    simp only [Line.bubble, Line.restrict_pts, Line.restrict_mark, line_pts, line_mark, one_mul, mem_filter, add_sub_cancel_left]
    refine ⟨e, ?_⟩
    rw [← ite_and]; exact ite_congr (propext (e.trans and_comm)) (fun h => (this (e.2 h.symm)).symm) fun _ => rfl⟩

variable (𝓜) in
theorem exists_share (pos : 0 < h) : ∃ b > 0, ∀ (T : Test 𝓜) x x' z z', inorm x ≤ b → inorm x' ≤ b →
    |(T.line x z).share - (T.line x' z').share| ≤ h := by
  obtain ⟨b, b0, B⟩ := eventually_fine.1 ((IsTest.ball (K := K) one_ne_zero 0 (ρ := 2⁻¹) (by norm_num)).proportion_near Not (half_pos pos))
  refine ⟨b, b0, fun T x x' z z' l l' => ?_⟩
  have e x z : (T.line x z).unmarkedPoints = {a ∈ Ideles.box x z | ¬‖arch (site x z a) - 0‖ ≤ 2⁻¹} := by ext; rw [T.mem_unmarkedPoints_line]; simp
  have (x z) (l : inorm x ≤ b) : |(T.line x z).share - (law K).real {s | ¬‖arch s - 0‖ ≤ 2⁻¹}| < h / 2 := by
    rw [Line.share, e]; convert! B x l z
  grw [abs_sub_le _ _ _, this x z l, abs_sub_comm, this x' z' l', add_halves]

variable [Lines 𝓜]

theorem value_site (x z a m) : (T.line x (site x z a)).value m 0 = (T.line x z).value m a := by
  unfold Line.value
  rw [Lines.step_translate (T.line x z) (T.line x (site x z a)) (a := a) m (by simp [mem_box_site]), line_pts, card_box_site]; rfl

theorem integral_drop (u : ‖(T.N : p.adicCompletion K)‖ = 1) :
    ∫ z, (T.line (x * primeIdele p ^ j) z).drop g k p (ord p x) ∂law K = T.count g k x - T.count g k (x * primeIdele p ^ j) := by
  obtain ⟨i, e⟩ := integral_site (x * primeIdele p ^ j) (T.integrable x (·.count g k))
  rw [count, count, ← e, ← integral_sub i (T.integrable _ (·.count g k))]
  congr with z
  rw [Line.drop, ← expect_eq_sum_div_card, sub_left_inj]
  exact expect_congr rfl fun a m => ((T.similar_bubble u m).count_eq g k).symm

variable {T} (B : Bubbles 𝓜 C)
include B

theorem count_prime (F : T.Fits h p x) (m : 0 < g * k) (j : ℕ) : T.count g k (x * primeIdele p ^ j) ≤ T.count g k x + C * h := by
  have := mean_le_affine (integrable_const 0) (T.integrable _ (·.drop g k p (ord p x))) 1 (C * h) fun z _ =>
    (B.drop_nonneg _ g k (isRadius ((inorm_mul_prime x p j).trans F.le_one) z) (F.bubbling j z m)).trans (by rw [one_mul])
  rw [T.integral_drop F.unit, integral_zero] at this; linarith

theorem sum_count {S : Finset (Place K)} (l : inorm x ≤ 1) (F : ∀ p ∈ S, T.Fits h p (x / primeIdele p)) (m : 0 < g * k) :
    h * density K * ∑ p ∈ S, Real.log (pnorm p) / pnorm p * (T.count g k (x / primeIdele p) - T.count g k x - C * h) ≤ C * radiusSize K := by
  have x0 := inorm_pos x
  have i p := T.integrable x (·.drop g k p (ord p (x / primeIdele p)))
  have i' p := ((i p).sub' (integrable_const (C * h))).const_mul (h * (density K / inorm (x / primeIdele p)) * Real.log (pnorm p))
  have := mean_mono (integrable_finsetSum S fun p _ => i' p) (integrable_const _) fun z _ =>
    B.sum_drop (T.line x z) g k S (isRadius l z) (div_pos (radiusSize_pos K) x0).le fun p s => by
      simpa only [pow_one, div_mul_cancel] using (F p s).bubbling 1 z m
  rw [integral_finsetSum S fun p _ => i' p, integral_const, probReal_univ, one_smul, ← mul_div_assoc, le_div_iff₀ x0, sum_mul] at this
  rw [mul_sum]
  refine (sum_congr rfl fun p s => ?_).trans_le this
  have e := T.integral_drop (F p s).unit (x := x / primeIdele p) (j := 1) (g := g) (k := k)
  rw [pow_one, div_mul_cancel] at e
  rw [integral_const_mul, integral_sub (i p) (integrable_const _), e]
  simp [field]

theorem exists_congruent : ∃ C' > 0, ∀ g : ℕ, 0 < g → ∃ b > 0, ∀ T : Test 𝓜, ∀ᶠ p in cofinite, ∀ k > 0, ∀ x, inorm x ≤ b → ∀ j : ℕ,
    T.count g k x ≤ T.count g k (x * primeIdele p ^ j) + (g : ℝ)⁻¹ ^ 2 → ∀ h ≥ (g : ℝ)⁻¹,
      meanDist ((h * (g * k : ℕ) / inorm x * Real.log (pnorm p)) • 𝓜.div (some p))
        (T.val (g * k) (x * primeIdele p ^ j)) (T.val (g * k) x) ≤ C' * h := by
  have d := density_pos K
  have c := B.one_le
  refine ⟨C * (C + 2 + (density K)⁻¹), by positivity, fun g g0 => ?_⟩
  obtain ⟨h₀, p0, l1, l2⟩ : ∃ h₀ > 0, h₀ ≤ (g : ℝ)⁻¹ ^ 2 ∧ h₀ ≤ (g : ℝ)⁻¹ / density K := ⟨_, lt_min (by positivity) (by positivity), min_le_left .., min_le_right ..⟩
  obtain ⟨b, b0, F⟩ := exists_fits 𝓜 p0
  obtain ⟨b', b1, S⟩ := exists_share 𝓜 (h := (g : ℝ)⁻¹) (by positivity)
  refine ⟨min b b', lt_min b0 b1, fun T => (F T).mono fun p F k k0 x l j near h hg => ?_⟩
  rw [le_min_iff] at l
  specialize F x l.1
  have x0 := inorm_pos x
  have lp := log_pnorm_pos p
  have h0 : 0 < h := lt_of_lt_of_le (by positivity) hg
  rw [show h * (g * k : ℕ) / inorm x = h / density K * (g * k) * (density K / inorm x) by simp [field]]
  generalize e : (h / density K * (g * k) * (density K / inorm x) * Real.log (pnorm p)) • 𝓜.div (some p) = V
  have P : PosDiv V := e ▸ .smul ⟨𝓜.div_nonneg _, by simp [𝓜.divisorDegree_div]⟩ (by positivity)
  obtain ⟨i, E⟩ := integral_site (x * primeIdele p ^ j) (integrable_dist (V := V) (T.isStep_val (g * k) (x * primeIdele p ^ j)) (T.isStep_val (g * k) x))
  refine (E.ge.trans (mean_le_affine i (T.integrable (x * primeIdele p ^ j) (·.drop g k p (ord p x))) (C * g)
    (C * ((g : ℝ)⁻¹ + h / density K + g * C * h₀)) fun z m => ?_)).trans ?_
  · have := B.congruent _ (isRadius ((inorm_mul_prime x p j).trans F.le_one) z) (F.bubbling j z (mul_pos g0 k0))
      (h' := h / density K) (by grw [l2, hg]) fun a m =>
        (T.similar_bubble F.unit m).share_eq ▸ S T _ _ _ _ l.2 ((inorm_mul_prime x p j).trans l.2)
    rw [div_le_iff₀ (mod_cast card_pos.2 ⟨0, zero_mem_box.2 m⟩)]
    refine le_trans (le_of_eq ?_) (this.trans (by rw [line_pts]; linarith))
    refine (sum_subset_zero_on_sdiff (T.line (x * primeIdele p ^ j) z).unmarkedPoints_subset (fun a m => ?_) fun a m => ?_).symm
    · rw [Finset.mem_sdiff, line_pts, T.mem_unmarkedPoints_line] at m
      simp [val, not_and.1 m.2 m.1]
    rw [T.mem_unmarkedPoints_line] at m
    have s := T.similar_bubble F.unit m.1
    simp only [val, m.2, ↓reduceIte, dist_red_stack, e, distAt_eq P, T.value_site]
    rw [s.value_eq]
  · grw [T.integral_drop F.unit, sub_le_iff_le_add'.2 near, l1]
    calc _ = C * ((C + 2) * (g : ℝ)⁻¹ + h / density K) := by field
      _ ≤ _ := by grw [hg.le]; ring_nf; rfl

end Test
end GaussianFoundations.Theta
end
end

-- Theta/CountLimit.lean
section
noncomputable section
namespace GaussianFoundations.Theta
open Filter Topology MeasureTheory
open Ideles hiding Class
variable {K : Type} [Field K] [NumberField K]

theorem tendsto_pos : Tendsto (fun x : Idele K => pos (x : Ideles.Class K)) (fine K) atTop :=
  tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_inorm, .of_forall inorm_pos⟩))

variable [PrimeFacts K]

theorem exists_prime {V : Set (Ideles.Class K)} (h : V ∈ 𝓝 1) {P : Place K → Prop} (big : ∀ᶠ p in cofinite, P p) (x₀ : Idele K) :
    ∀ᶠ x : Idele K in fine K, ∃ p, P p ∧ ↑(x / primeIdele p / x₀) ∈ V ∧ inorm (x / primeIdele p) ≤ Real.exp 1 * inorm x₀ := by
  have n : {c | c⁻¹ ∈ V ∧ pos c ∈ Set.Icc (-1) 1} ∈ 𝓝 (1 : Ideles.Class K) :=
    by
      change ((fun c : Ideles.Class K => c⁻¹) ⁻¹' V ∩ pos ⁻¹' Set.Icc (-1) 1) ∈ 𝓝 1
      refine inter_mem ?_ ?_
      · exact continuous_inv.tendsto' 1 1 inv_one h
      · exact continuous_pos.tendsto' 1 0 pos_one (Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos)
  obtain ⟨f, f1, f0, c, b⟩ := exists_continuous_one_zero_of_isCompact isCompact_singleton isOpen_interior.isClosed_compl
    (Set.disjoint_singleton_left.2 (not_not.2 (mem_interior_iff_mem_nhds.2 n)))
  have i := f.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume) (x := 1) c (fun x => (b x).1) (by simp [f1 rfl])
  have t : Tendsto (fun x : Idele K => pos (x / x₀ : Ideles.Class K)) (fine K) atTop := by
    simpa only [pos_div, sub_eq_add_neg] using tendsto_atTop_add_const_right _ _ tendsto_pos
  obtain ⟨a, A⟩ := ((eventually_cofinite.1 big).image fun p => Real.log (pnorm p)).bddAbove
  filter_upwards [((PrimeFacts.equidistribution f f.continuous c).comp (tendsto_comap_iff.2 t)).eventually_const_lt i,
    t.eventually_gt_atTop (a + 1)] with x s l
  obtain ⟨p, e⟩ : ∃ p : DegOne K, f (primeClass p.1 * (x / x₀ : Ideles.Class K)⁻¹) ≠ 0 := by
    contrapose! s; simp only [Function.comp, s, mul_zero, tsum_zero, le_refl]
  obtain ⟨v, lo, hi⟩ := interior_subset (not_not.1 (mt (@f0 _) e))
  simp only [pos_mul, pos_inv, pos_primeClass] at lo hi
  refine ⟨p, by_contra fun n => by linarith [A ⟨_, n, rfl⟩], ?_, ?_⟩
  · rwa [div_right_comm, QuotientGroup.mk_div, QuotientGroup.mk_div, ← inv_div, div_eq_mul_inv _ (_ / _)]
  · rw [inorm_eq_exp, inorm_eq_exp, ← Real.exp_add, Real.exp_le_exp, QuotientGroup.mk_div, pos_div, ← primeClass, pos_primeClass]
    rw [pos_div] at hi; linarith

variable {L : Lin} [World L] [Reductions L] {𝓜 : LargeMatrices K L} [Lines 𝓜] {C ε : ℝ} {g k : ℕ} (T : Test 𝓜) (B : Bubbles 𝓜 C)
include B

theorem Test.count_near (m : 0 < g * k) (e : 0 < ε) : ∃ b > 0, ∀ x x', inorm x ≤ b → inorm x' ≤ b → T.count g k x ≤ T.count g k x' + ε := by
  have c := B.one_le
  obtain ⟨b₁, p1, F⟩ := exists_fits 𝓜 (h := ε / 3 / C) (by positivity)
  obtain ⟨V, v, -, H⟩ := T.exists_near (ε := ε / 3) (by positivity)
  obtain ⟨b, b0, H⟩ := eventually_fine.1 (H.and (tendsto_inorm.eventually_le_const (div_pos p1 (Real.exp_pos 1))))
  have : Nonempty {x : Idele K // inorm x ≤ b} := ⟨realIdele K (-Real.log b), by simp [Real.exp_log b0]⟩
  obtain ⟨⟨x₀, l0⟩, low⟩ := exists_lt_of_ciInf_lt
    (lt_add_of_pos_right (⨅ x : {x : Idele K // inorm x ≤ b}, T.count g k x) (by positivity : 0 < ε / 3))
  obtain ⟨b₂, p2, P⟩ := eventually_fine.1 (exists_prime v (F T) x₀)
  refine ⟨min b b₂, lt_min b0 p2, fun x x' l l' => ?_⟩
  obtain ⟨p, F, v, s⟩ := P x (le_min_iff.1 l).2
  have h1 := count_prime B (F _ (s.trans ((le_div_iff₀' (Real.exp_pos 1)).1 (H x₀ l0).2))) m 1
  rw [pow_one, div_mul_cancel, mul_div_cancel₀ _ (by positivity)] at h1
  have h2 : T.count g k (x / primeIdele p) ≤ 1 * T.count g k x₀ + ε / 3 :=
    mean_le_affine (T.integrable _ (·.count g k)) (T.integrable _ (·.count g k)) _ _ fun z m => by
      rw [one_mul]; exact ((H x₀ l0).1 _ v z m).2 g k
  have h3 := ciInf_le (f := fun x : {x : Idele K // inorm x ≤ b} => T.count g k x)
    ⟨0, Set.forall_mem_range.2 fun x => integral_nonneg fun z => Line.count_nonneg ..⟩ ⟨x', (le_min_iff.1 l').1⟩
  linarith

theorem Test.congruent : ∃ C', ∀ g : ℕ, 0 < g → ∃ S ∈ cofinite, ∀ m > 0, g ∣ m → ∀ᶠ x in fine K, ∀ p ∈ S, ∀ j : ℕ, ∀ h ≥ (g : ℝ)⁻¹,
    meanDist ((h * m / inorm x * Real.log (pnorm p)) • 𝓜.div (some p)) (T.val m (x * primeIdele p ^ j)) (T.val m x) ≤ C' * h := by
  obtain ⟨C', -, H⟩ := exists_congruent B
  refine ⟨C', fun g g0 => ?_⟩
  obtain ⟨b, b0, H⟩ := H g g0
  refine ⟨_, H T, ?_⟩
  rintro _ m ⟨k, rfl⟩
  obtain ⟨b', b1, near⟩ := T.count_near B m (ε := (g : ℝ)⁻¹ ^ 2) (by positivity)
  filter_upwards [tendsto_inorm.eventually_le_const b0, tendsto_inorm.eventually_le_const b1] with x l l' p H j
  exact H k (Nat.pos_of_mul_pos_left m) x l j (near _ _ l' ((inorm_mul_prime x p j).trans l'))

end GaussianFoundations.Theta
end
end

-- Theta/HeightOfValue.lean
section
noncomputable section
namespace GaussianFoundations.Theta
open Finset Filter Topology MeasureTheory
open Ideles hiding Class
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] [Reductions L] {𝓜 : LargeMatrices K L} [Lines 𝓜] {C r : ℝ}

theorem exists_best (p : 0 < r) (X : L.Sub Unit) : ∃ Y, (Bdl Y ∧ dist Y X ≤ r) ∧ ∀ Z, Bdl Z → dist Z X ≤ r → ht Y ≤ ht Z + 1 := by
  obtain ⟨Y, b, d⟩ := Degrees.dense.exists_dist_lt X p
  have : Nonempty {Y // Bdl Y ∧ dist Y X ≤ r} := ⟨Y, b, dist_comm X Y ▸ d.le⟩
  obtain ⟨Y, h⟩ := exists_lt_of_ciInf_lt (lt_add_one (⨅ Y : {Y // Bdl Y ∧ dist Y X ≤ r}, ht Y.1))
  refine ⟨Y, Y.2, fun Z b d => h.le.trans (add_le_add_left ?_ 1)⟩
  exact ciInf_le_of_le ⟨0, Set.forall_mem_range.2 fun Y => ht_nonneg Y.2.1⟩ ⟨Z, b, d⟩ le_rfl

variable (K) in
theorem reading_region_volume_pos : 0 < (law K).real {z | 2⁻¹ < ‖arch z‖} := by
  have p := volume_cube_pos K one_pos
  rw [law_real, show cube K 1 ∩ {z | 2⁻¹ < ‖arch z‖} = cube K 1 \ cube K 2⁻¹ by ext; simp +contextual [cube],
    measureReal_sdiff (cube_mono (by norm_num)) measurableSet_cube isCompact_cube.measure_ne_top, volume_cube (r := 2⁻¹) (by norm_num)]
  exact div_pos (sub_pos.2 (mul_lt_of_lt_one_left p (pow_lt_one₀ (by norm_num) (by norm_num) Module.finrank_pos.ne'))) p

namespace Test
variable (T : Test 𝓜) (B : Bubbles 𝓜 C) {x x' : Idele K} {m : ℕ}
include B

theorem exists_low (m0 : 0 < m) (l : inorm x ≤ 1) : ∃ f : Adele K → L.Sub Unit, IsStep f ∧ (∀ z, Bdl (f z)) ∧
    (∀ z, dist (f z) (T.val m x z) ≤ C / m) ∧ ∫ z, ht (f z) ∂law K ≤ (C * radiusSize K + 1) * (m / inorm x) := by
  have c := B.one_le
  have x0 := inorm_pos x
  choose f h best using exists_best (L := L) (r := C / m) (by positivity)
  refine ⟨_, (T.isStep_val m x).comp f, fun _ => (h _).1, fun _ => (h _).2, ?_⟩
  obtain ⟨i, e⟩ := integral_site x ((T.isStep_val m x).comp fun X => ht (f X)).integrable
  refine (e.ge.trans (mean_mono i (integrable_const (C * (radiusSize K / inorm x) * m + 1)) fun z z1 => ?_)).trans ?_
  swap
  · rw [integral_const, probReal_univ, one_smul]
    linear_combination (one_le_div x0).2 (l.trans (Nat.one_le_cast.2 m0))
  obtain ⟨Y, b, d, H⟩ := B.exists_low (T.line x z) m (isRadius l z) (div_pos (radiusSize_pos K) x0).le
  have := sum_le_sum (s := Ideles.box x z) (f := fun a => ht (f (T.val m x (site x z a))))
      (g := fun a => (if a ∈ (T.line x z).unmarkedPoints then (∑ i ∈ range m, ht (Y a i)) / m else 0) + 1) fun a k => by
    have e := (T.mem_unmarkedPoints_line (x := x) (z := z) (a := a)).trans (and_iff_right k)
    simp only [val, ← e, T.value_site]; split_ifs with r
    · grw [best _ _ (isBundle_stack (m := m) (b a)) (by grw [dist_stack, d a r]), ht_stack (b a)]
    · simpa using best ⊥ ⊥ Bdl.bot (by rw [dist_self]; positivity)
  rw [sum_add_distrib, sum_ite_mem, inter_eq_right.2 (by exact Line.unmarkedPoints_subset (T.line x z)), ← sum_div] at this
  grw [div_le_iff₀ (mod_cast card_pos.2 ⟨0, zero_mem_box.2 z1⟩), this, H]
  apply le_of_eq; simp [field]

theorem meanDist_liouville (m0 : 0 < m) (l : inorm x ≤ 1) (e : inorm x' = inorm x) {V : L.Div} (P : PosDiv V) :
    meanDist 0 (T.val m x') (T.val m x) ≤
      meanDist V (T.val m x') (T.val m x) + 4 * (C / m) + 4 * ((C * radiusSize K + 1) * (m / inorm x)) / ddeg V := by
  obtain ⟨f, s, b, d, h⟩ := T.exists_low B m0 l
  obtain ⟨f', s', b', d', h'⟩ := T.exists_low B m0 (e.trans_le l)
  have near V := abs_le.1 ((abs_meanDist_sub (V := V) s' s (T.isStep_val m x') (T.isStep_val m x)).trans
    (add_le_add (meanDist_le fun z _ => d' z) (meanDist_le fun z _ => d z)))
  have i := (s.comp ht).integrable.const_mul 2
  have i' := (s'.comp ht).integrable.const_mul 2
  have j V := integrable_dist (V := V) s' s
  have := mean_mono (((j 0).sub' (j V)).const_mul (ddeg V)) (i'.fun_add i) fun z _ => by
    simpa only [dist_red_zero, distAt_eq P] using distAt_liouville P.nonneg (b' z) (b z)
  rw [integral_const_mul, integral_sub (j 0) (j V), integral_add i' i, integral_const_mul, integral_const_mul] at this
  have : meanDist 0 f' f - meanDist V f' f ≤ 4 * ((C * radiusSize K + 1) * (m / inorm x)) / ddeg V :=
    (le_div_iff₀' P.pos).2 (this.trans (by rw [e] at h'; linarith))
  linarith [(near 0).1, (near V).2]

end Test

theorem exists_apart [PrimeFacts K] [MarksSeparate 𝓜] (B : Bubbles 𝓜 C) {u : Idele K} (u1 : inorm u = 1) (ne : (u : Ideles.Class K) ≠ 1) :
    ∃ (T : Test 𝓜) (c : ℝ), 0 < c ∧ ∃ g > 0, ∀ᶠ m in atTop, g ∣ m → ∀ᶠ x in fine K, c ≤ meanDist 0 (T.val m (u * x)) (T.val m x) := by
  obtain ⟨c₀, p0, b₀, q0, sep⟩ := MarksSeparate.out (𝓜 := 𝓜) u u1 ne
  obtain ⟨c, c0, ec⟩ : ∃ c > 0, 5 * c = (law K).real {z | 2⁻¹ < ‖arch z‖} * c₀ :=
    ⟨_, div_pos (mul_pos (reading_region_volume_pos K) p0) (by simp), mul_div_cancel₀ _ (by simp)⟩
  obtain ⟨C', C0, cong⟩ := Test.exists_congruent B
  obtain ⟨g, g0, small⟩ := Real.exists_nat_pos_inv_lt (div_pos c0 C0)
  rw [lt_div_iff₀' C0] at small
  obtain ⟨b₁, q1, cong⟩ := cong g g0
  have C1 := B.one_le
  have d := density_pos K
  have r := radiusSize_pos K
  obtain ⟨h, h0, eh⟩ : ∃ h > 0, 4 * C * h = (g : ℝ)⁻¹ ^ 2 := ⟨(g : ℝ)⁻¹ ^ 2 / (4 * C), by positivity, by field⟩
  obtain ⟨b₂, q2, fits⟩ := Test.exists_fits 𝓜 h0
  obtain ⟨t, lt⟩ := (Real.tendsto_exp_neg_atTop_nhds_zero.eventually_le_const (lt_min q0 (lt_min q1 q2))).exists
  obtain ⟨w, w1, ew⟩ : ∃ w ≥ 1, h * density K * ((w - 1) / 2 * (C * h)) = 3 * (C * radiusSize K) :=
    ⟨6 * radiusSize K / (h ^ 2 * density K) + 1, le_add_of_nonneg_left (by positivity), by field⟩
  obtain ⟨T, sep⟩ := sep _ (Real.exp_pos (-(t + w)))
  refine ⟨T, c, c0, g, g0, ?_⟩
  filter_upwards [sep, eventually_gt_atTop 0, (tendsto_const_div_atTop_nhds_zero_nat C).eventually_le_const (by positivity : 0 < c / 4)]
  rintro _ sep m0 thick ⟨k, rfl⟩
  obtain ⟨a, big⟩ := ((eventually_cofinite.1 ((cong T).and ((fits T).and ((tendsto_log_pnorm.const_div_atTop
    (4 * (C * radiusSize K + 1) * g)).eventually_le_const c0)))).image fun p => Real.log (pnorm p)).bddAbove
  filter_upwards [(tendsto_atTop_add_const_right _ (-(t + w)) tendsto_pos).eventually
    ((PrimeFacts.mertens (K := K) 2⁻¹ (by simp)).and (eventually_gt_atTop a)), tendsto_inorm.eventually_le_const one_pos] with x ⟨mass, far⟩ x1
  generalize ea : pos (x : Ideles.Class K) + -(t + w) = a' at *
  obtain ⟨S, eS⟩ := ((finite_log_le K (a' + w)).subset
    (t := {v | Real.log (pnorm v.1) ∈ Set.Ioc a' (a' + w)}) fun _ h => h.2).exists_finset_coe
  replace mass := (abs_le.1 (mass (a' + w) (by linarith))).1
  rw [← eS, primeMass, finsum_mem_coe_finset] at mass
  have window {p} (h : p ∈ S) : Real.log (pnorm p.1) ∈ Set.Ioc a' (a' + w) := eS.le h
  have good {p} (h : p ∈ S) := not_not.1 fun n => (big ⟨p.1, n, rfl⟩).not_gt (far.trans (window h).1)
  have moderate {p} (h : p ∈ S) : inorm (x / primeIdele p.1) ∈ Set.Icc (Real.exp (-(t + w))) (Real.exp (-t)) := by
    rw [inorm_eq_exp, QuotientGroup.mk_div, pos_div, ← primeClass, pos_primeClass]
    constructor <;> apply Real.exp_le_exp.2 <;> linarith [(window h).1, (window h).2]
  have le {v} (v1 : inorm v = 1) {p} (h : p ∈ S) : inorm (v * x / primeIdele p.1) ≤ min b₀ (min b₁ b₂) := by
    rw [mul_div_assoc, map_mul, v1, one_mul]; exact (moderate h).2.trans lt
  simp only [le_min_iff] at le
  have F {v} (v1 : inorm v = 1) {p} (h : p ∈ S) := (good h).2.1 _ (le v1 h).2.2
  let δ (v : Idele K) (p : DegOne K) := T.count g k (v * x / primeIdele p.1) - T.count g k (v * x) - C * h
  have total {v} (v1 : inorm v = 1) : h * density K * ∑ p ∈ S, Real.log (pnorm p.1) / pnorm p.1 * δ v p ≤ C * radiusSize K := by
    simpa only [sum_map] using! Test.sum_count B (x := v * x) (S := S.map (.subtype _)) (by simpa [v1]) (forall_mem_map.2 fun p => F v1) m0
  obtain ⟨p, s, low⟩ : ∃ p ∈ S, δ u p + δ 1 p ≤ C * h := by
    by_contra! H
    have := sum_le_sum fun p s => mul_le_mul_of_nonneg_left (H p s).le (by positivity : 0 ≤ Real.log (pnorm p.1) / pnorm p.1)
    simp only [← sum_mul, mul_add, sum_add_distrib] at this
    have e := ew.ge
    grw [show (w - 1) / 2 ≤ ∑ p ∈ S, Real.log (pnorm p.1) / pnorm p.1 by linarith, this] at e
    linarith [total u1, total (map_one _), (by positivity : 0 < C * radiusSize K)]
  have y0 := inorm_pos (x / primeIdele p.1)
  have lp := log_pnorm_pos p.1
  set V := ((g : ℝ)⁻¹ * (g * k : ℕ) / inorm (x / primeIdele p.1) * Real.log (pnorm p.1)) • 𝓜.div (some p.1)
  have up {v} (v1 : inorm v = 1) : -2 * (C * h) ≤ δ v p := by
    have := Test.count_prime B (F v1 s) m0 1
    rw [pow_one, div_mul_cancel] at this; unfold δ; linarith
  have near {v} (v1 : inorm v = 1) (l : δ v p ≤ 3 * (C * h)) : meanDist V (T.val (g * k) (v * x)) (T.val (g * k) (v * (x / primeIdele p.1))) ≤ c := by
    have := (good s).1 k (Nat.pos_of_mul_pos_left m0) _ (le v1 s).2.1 1
    rw [pow_one, div_mul_cancel] at this
    specialize this (by unfold δ at l; linarith) _ le_rfl
    rw [mul_div_assoc v, map_mul, v1, one_mul] at this
    exact this.trans small.le
  have h1 := near u1 (by linarith [up (map_one _)])
  have h2 := near (map_one _) (by linarith [up u1])
  simp only [one_mul] at h2
  have h3 := T.meanDist_liouville B (x := x / primeIdele p.1) (x' := u * (x / primeIdele p.1)) (V := V) m0
    (by simpa only [one_mul] using (F (map_one _) s).le_one) (by simp [u1]) (.smul ⟨𝓜.div_nonneg _, by simp [𝓜.divisorDegree_div]⟩ (by positivity))
  have h4 : 4 * ((C * radiusSize K + 1) * ((g * k : ℕ) / inorm (x / primeIdele p.1))) / ddeg V ≤ c :=
    le_of_eq_of_le (by rw [map_smul, 𝓜.divisorDegree_div, smul_eq_mul]; field) (good s).2.2
  have st := T.isStep_val (g * k)
  have h5 : 5 * c ≤ meanDist 0 (T.val (g * k) (u * (x / primeIdele p.1))) (T.val (g * k) (x / primeIdele p.1)) := by
    have R : MeasurableSet {z : Adele K | 2⁻¹ < ‖arch z‖} := (isOpen_lt continuous_const (by (have mathRule0 := @GaussianFoundations.Ideles.continuous_arch; fun_prop))).measurableSet
    rw [ec, ← smul_eq_mul, ← integral_indicator_const _ R]
    refine mean_mono ((integrable_const _).indicator R) (integrable_dist (st _) (st _)) fun z m => Set.indicator_apply_le' (fun r => ?_) fun _ => dist_nonneg
    have r : 2⁻¹ < ‖arch z‖ := r
    simpa only [Test.val, r, ↓reduceIte, dist_red_zero, dist_stack, expect_eq_sum_div_card, card_range] using
      sep _ ⟨(moderate s).1, by simpa only [one_mul] using (le (map_one _) s).1⟩ z m r
  linarith [meanDist_le_zero (V := V) (st (u * x)) (st x),
    (abs_le.1 (abs_meanDist_sub (V := V) (st (u * x)) (st x) (st (u * (x / primeIdele p.1))) (st (x / primeIdele p.1)))).1]

end GaussianFoundations.Theta
end
end

-- Graphs/Main.lean
section
noncomputable section
namespace GaussianFoundations
open Lin.Sub Sheaf MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] [RegularDivisors L] {Z : Flow} {ι : Type} [Finite ι] (c : Curve L Z) [MovingDivisors c]

instance [PurePlaces c] [Fibres c] : Graphs c := (Graphs.nonempty c).some

theorem Curve.excess_sections_le_modulus [Graphs c] {X : L.Sub ι} (e : c.Expr X) (o : On c.σ.sitesᶜ X) {Θ : Set Z} (m : MeasurableSet Θ)
    (b : Bornology.IsBounded Θ) {h : ℝ} (p : 0 < h) (u k) :
    exc (c.σ.Γ k (sheaf (c.tr u X))) ((c.K k (Θ.indicator fun _ => h)).left ι ⊔ (c.tr u X).right (Fin k)) ≤
      h * ∫ σ in Θ, c.modulus X 1 (h / Z.exp u) + dist (c.tr (u * σ * u⁻¹) X) X / 2 := by
  have a := c.alg_of_expr e
  have x := Z.exp_pos u
  have q := IsProfile.const m b p.le
  obtain ⟨y, l, f⟩ := ((c.eventually_exc_sections_le_excMod (c.alg_tr u a) (c.alg_tr u a) (c.isBundle_of_expr (c.expr_tr u e)) (c.on_tr u o) (c.on_tr u o) q k).and
    (c.excMod_graph a a)).exists
  have k : Continuous fun σ => c.tr (u * σ * u⁻¹) X := (c.continuous_tr X).comp (by fun_prop)
  rw [← integral_const_mul, ← integral_indicator m]
  refine (l.trans_eq (f _ q u u)).trans (integral_mono_of_nonneg
    (.of_forall fun σ => mul_nonneg x.le (integral_nonneg (c.drift_nonneg a (c.alg_tr _ a))))
    (((ContinuousOn.integrableOn_compact b.isCompact_closure (Continuous.continuousOn (by fun_prop))).mono_set subset_closure).integrable_indicator m)
    (.of_forall fun σ => ?_))
  by_cases s : σ ∈ Θ
  · simp only [Set.indicator_of_mem s]
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (c.modulus_mul_le a 1 _ (div_pos p x)) p.le)
    rw [Curve.modulus, one_mul]; field_simp
  · simp [s]

end GaussianFoundations
end
end

-- Motives/NumberFields/Defs.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Fields
open NumberField Filter Finset
open Ideles (Place)
open GaussianFoundations.Theta (Line)
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L]

structure IsFrob (p : ℕ) (𝔭 : Place K) (F : K ≃ₐ[ℚ] K) : Prop where
  mem : (p : 𝓞 K) ∈ 𝔭.asIdeal
  sub_mem (x : 𝓞 K) : F • x - x ^ p ∈ 𝔭.asIdeal

def conjLine {𝓜 : LargeMatrices K L} (g : K ≃ₐ[ℚ] K) (X : Line 𝓜) : Line 𝓜 where
  pts := X.pts.map g.toEquiv.toEmbedding
  mark b := X.mark (g.symm b)
  off _ := X.off _
  neutral _ := X.neutral _
  mark_eq_top h := X.mark_eq_top (mt mem_map_equiv.2 h)

structure IsFieldCode (V : Place K → L.Div) (A : ℝ → (K ≃ₐ[ℚ] K) → L.Sub Unit) : Prop where
  uniformContinuous (g) : UniformContinuous (A · g)
  ht_le : ∃ C, ∀ t g, Bdl (A t g) ∧ ht (A t g) ≤ C * Real.exp t
  congruent : ∀ ε > 0, ∃ h > 0, ∀ᶠ p : Nat.Primes in cofinite, ∀ 𝔭 F, IsFrob p 𝔭 F → ∀ t g,
    distAt ((h * Real.exp t * Real.log p) • V 𝔭) (A (t + Real.log p) (g * F)) (A t g) ≤ ε

theorem exists_layers : ∃ E : ℕ → FiniteGaloisIntermediateField ℚ Qbar, Monotone E ∧ ∀ x, ∃ n, x ∈ (E n).toIntermediateField := by
  have : Countable Qbar := Set.countable_univ_iff.1 ((Algebraic.countable ℚ Qbar).mono fun x _ => (AlgebraicClosure.isAlgebraic ℚ).1 x)
  have : IsAlgClosure ℚ Qbar := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  obtain ⟨e, s⟩ := exists_surjective_nat Qbar
  exact ⟨fun n => .adjoin ℚ (e '' Set.Iic n),
    fun m n l => (FiniteGaloisIntermediateField.le_iff ..).2 (IntermediateField.normalClosure_mono _ _ (IntermediateField.adjoin.mono _ _ _ (by gcongr))),
    s.forall.2 fun n => ⟨n, FiniteGaloisIntermediateField.subset_adjoin ℚ _ ⟨n, le_refl n, rfl⟩⟩⟩

def layer (n : ℕ) : IntermediateField ℚ Qbar := exists_layers.choose n

instance (n) : NumberField (layer n) := { to_finiteDimensional := (exists_layers.choose n).finiteDimensional }
instance (n) : IsGalois ℚ (layer n) := (exists_layers.choose n).isGalois

theorem layer_mono : Monotone layer := fun _ _ l => exists_layers.choose_spec.1 l
theorem exists_mem_layer (x) : ∃ n, x ∈ layer n := exists_layers.choose_spec.2 x

variable (L) in
structure Splitting extends PrimeDivisors L Nat.Primes where
  part (n) : Place (layer n) → L.Div
  part_nonneg (n 𝔭) : 0 ≤ part n 𝔭
  divisorDegree_part_pos (n 𝔭) : 0 < ddeg (part n 𝔭)
  part_inf {n 𝔭 𝔮} : 𝔭 ≠ 𝔮 → part n 𝔭 ⊓ part n 𝔮 = 0
  sum_part {n} {p : Nat.Primes} (s : Finset (Place (layer n))) : (∀ 𝔭, 𝔭 ∈ s ↔ (p.1 : 𝓞 (layer n)) ∈ 𝔭.asIdeal) → ∑ 𝔭 ∈ s, part n 𝔭 = div p
  part_le {m n 𝔭 𝔓} (h : m ≤ n) :
    𝔓.asIdeal.comap (RingOfIntegers.mapRingHom (IntermediateField.inclusion (layer_mono h)).toRingHom) = 𝔭.asIdeal → part n 𝔓 ≤ part m 𝔭

end GaussianFoundations.Motives.Fields
end
end

-- Motives/NumberFields/Embedding/Defs.lean
section
namespace GaussianFoundations.Motives.Fields
variable {K : Type} [Field K] [NumberField K] {L L₀ : Lin} [World L] [World L₀]

structure Scaling (𝓜 : LargeMatrices K L) (V : Ideles.Place K → L₀.Div) extends Emb L L₀ where
  ht_le {ι : Type} [Finite ι] {X : L.Sub ι} : Bdl X → Bdl (toFun X) ∧ ht (toFun X) ≤ ht X
  distAt_le : ∃ d > (0 : ℝ), ∀ t > (0 : ℝ), ∀ 𝔭 (X Y : L.Sub Unit), distAt (t • V 𝔭) (toFun X) (toFun Y) ≤ distAt ((d * t) • 𝓜.div (some 𝔭)) X Y

instance {𝓜 : LargeMatrices K L} {V : Ideles.Place K → L₀.Div} : CoeFun (Scaling 𝓜 V) fun _ => ∀ {ι : Type} [Finite ι], L.Sub ι → L₀.Sub ι :=
  ⟨fun φ => @Lax.toFun _ _ φ.toLax⟩

end GaussianFoundations.Motives.Fields
end

