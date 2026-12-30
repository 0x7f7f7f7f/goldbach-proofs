import Conjectures.Bsd.PortErStripZeroFree.L015
import Conjectures.Bsd.PortErStripZeroFree.L020
import Conjectures.Bsd.PortErStripZeroFree.L033
import Conjectures.Bsd.PortErStripZeroFree.L047

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- CostComplexityMeasures/SupportingFunctionalsPrice/FunctionalComparison.lean
section
noncomputable section
namespace GaussianFoundations.Cost.MonotoneAdditiveFunctionalsPrice
open Filter Fintype Real

section Grid
variable {P : Type} [Fintype P] [DecidableEq P]

lemma Made.nonempty {b H M : ℝ} {t : Stock P} {𝓡} (h : Made b H M t 𝓡) (hH : 1 ≤ H) : 𝓡.Nonempty := by
  classical
  obtain ⟨T, rfl⟩ := st_surj t
  obtain ⟨F, -, h, k⟩ := h T le_rfl
  obtain ⟨x, hx⟩ := T.ex
  by_contra e
  have : T.val x = 1 := by simp [Rel.val, ind, hx]
  simpa [dotProduct, ind_eq, this] using
    k _ ((mass_ind x).trans_le hH) fun f hf => (e ⟨_, (h f hf).choose_spec.1⟩).elim

lemma IsMonotoneAdditiveFunctionalOfPrice.grid {p : Stock P → ℝ} (hp : IsMonotoneAdditiveOnArrays p) {J : Type} [Fintype J] (w : J → Stock P)
    {t : Stock P} {b D y : ℝ} (hb : 1 ≤ b) (h : ∀ H : ℝ, ∀ M > (1 : ℝ), ∀ᶠ k : ℕ in atTop,
      Made (b ^ k) (H ^ k) (M ^ k) (t ^ k) {r | ∃ h : J → ℕ, (∀ j, h j ≤ D * k) ∧
        ∑ j, h j * p (w j) ≤ y * k ∧ r = ∏ j, w j ^ h j}) : p t ≤ y := by
  classical
  have hw : 0 ≤ ∑ j, p (w j) := Finset.sum_nonneg fun _ _ => hp.nonneg _
  have hy : 0 ≤ y := by
    obtain ⟨k, h, hk⟩ := ((h 1 2 one_lt_two).and (eventually_gt_atTop 0)).exists
    obtain ⟨_, n, -, h, -⟩ := h.nonempty (by simp)
    exact nonneg_of_mul_nonneg_left ((Finset.sum_nonneg fun _ _ =>
      mul_nonneg (by positivity) (hp.nonneg _)).trans h) (by positivity)
  have hs (n : J → ℕ) (s : Finset J) : p (∏ j ∈ s, w j ^ n j) = ∑ j ∈ s, n j * p (w j) := by
    induction s using Finset.induction <;> simp [hp.one, hp.mul, hp.pow, *]
  have key (m : ℕ) (hm : 0 < m) : p (t ^ m) ≤ y * m + ∑ j, p (w j) := by
    refine hp.le (𝓗 := (fun n : J → ℕ => ∏ j, w j ^ n j) '' Set.Iic (fun _ => ⌈D⌉₊ * m + 1) ∩
      {r | p r ≤ y * m + ∑ j, p (w j)}) (by positivity) ?_ fun _ h => h.2
    refine ⟨_, le_rfl, ((Set.finite_Iic _).image _).inter_of_left _, b ^ m, one_le_pow₀ hb, fun H M hM => ?_⟩
    have h1 : 1 < M ^ (m : ℝ)⁻¹ := one_lt_rpow hM (by positivity)
    filter_upwards [(tendsto_id.const_mul_atTop' hm).eventually (h (|H| ^ (m : ℝ)⁻¹) _ h1),
      eventually_gt_atTop 0] with k h hk T hT
    simp only [id, pow_mul, rpow_inv_natCast_pow (by linarith : 0 ≤ M) hm.ne',
      rpow_inv_natCast_pow (abs_nonneg H) hm.ne'] at h
    refine (h.mono le_rfl le_rfl ?_ T hT).mono (abs_pow H k ▸ le_abs_self _) le_rfl fun _ h => h
    rintro _ ⟨n, h1, h2, rfl⟩
    refine ⟨∏ j, w j ^ ((n j / k + 1) * k), ⟨∏ j, w j ^ (n j / k + 1), ⟨⟨_, fun j => ?_, rfl⟩, ?_⟩,
      by simp only [pow_mul, Finset.prod_pow]⟩, ?_⟩
    · refine Nat.succ_le_succ (Nat.div_le_of_le_mul ((Nat.cast_le (α := ℝ)).1 ((h1 j).trans ?_)))
      push_cast; grw [← Nat.le_ceil D]; apply le_of_eq; ring
    · simp only [Set.mem_ofPred_eq, hs, Nat.cast_add, Nat.cast_one, add_mul, one_mul, Finset.sum_add_distrib]
      gcongr
      calc _ ≤ ∑ j, n j / (k : ℝ) * p (w j) := by gcongr; exacts [hp.nonneg _, Nat.cast_div_le]
        _ ≤ _ := by
          simp only [div_mul_eq_mul_div, ← Finset.sum_div]
          rw [div_le_iff₀ (by positivity)]; push_cast at h2; linarith
    · gcongr 1 with j
      exact Stock.pow_le _ (by rw [mul_comm]; exact (Nat.lt_mul_div_succ _ hk).le)
  by_contra! h
  obtain ⟨m, hm⟩ := exists_lt_nsmul (sub_pos.2 h) (∑ j, p (w j))
  have := key (m + 1) m.succ_pos
  rw [hp.pow] at this; rw [nsmul_eq_mul] at hm; push_cast at this; linarith

end Grid

section Near
variable {α β : Type} [Fintype α] [Fintype β] {H M : ℝ} {T : Matrix α β ℤ}

lemma spans_of_near {F} (h : Near H F T) (hF : F.card ≤ M) :
    Spans H M (fun f : α × β → ℤ => Matrix.of (fun a b => f (a, b)) ∈ F) fun x => T x.1 x.2 := by
  classical
  refine ⟨F.image fun (f : Matrix α β ℤ) (x : α × β) => f x.1 x.2, le_trans (by exact_mod_cast Finset.card_image_le) hF,
    Finset.forall_mem_image.2 fun _ h => h, fun ℓ hl k => ?_⟩
  simpa [pair, dotProduct, sum_prod_type] using h (.of fun a b => ℓ (a, b))
    (fun _ _ => (abs_le_mass ℓ _).trans hl) (by simpa [pair, dotProduct, sum_prod_type] using k)

lemma near_of_spans {𝒩 : Matrix α β ℤ → Prop}
    (h : Spans (card (α × β) * H) M (fun f : α × β → ℤ => 𝒩 (.of fun a b => f (a, b))) fun x => T x.1 x.2) :
    ∃ F, Near H F T ∧ F.card ≤ M ∧ ∀ f ∈ F, 𝒩 f := by
  classical
  obtain ⟨F, hF, h, k⟩ := h
  refine ⟨F.image fun f => .of fun a b => f (a, b), fun ℓ hl e => ?_,
    le_trans (by exact_mod_cast Finset.card_image_le) hF, Finset.forall_mem_image.2 h⟩
  simpa [pair, dotProduct, sum_prod_type] using k (fun x => ℓ x.1 x.2) (mass_le fun _ => hl _ _)
    (by simpa [pair, dotProduct, sum_prod_type] using e)

end Near

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Nonempty A] [Nonempty B]
  [Nonempty C] [Nonempty D] {r : D × C → A × B → Prop}

abbrev quad (r : D × C → A × B → Prop) (h : ∃ i j, r i j) : Rel (Fin 4) :=
  ⟨A × B × C × D, lift r, let ⟨i, j, h⟩ := h; ⟨fun _ => (j.1, j.2, i.2, i.1), h⟩⟩

lemma exists_spare {T : Arr A B D C ℤ} (hT : ∀ i j, T i j = ind (r i j)) (h : ∃ i j, r i j) (k n : ℕ)
    [NeZero n] : ∃ r' h', (∀ i j, spare n (power k T) i j = ind (r' i j)) ∧
      (quad r' h').st = link 0 3 (Fin n) * link 1 2 (Fin n) * (quad r h).st ^ k := by
  refine ⟨fun i j => (j.1.2 = i.1.2 ∧ j.2.2 = i.2.2) ∧ ∀ t, r (i.1.1 t, i.2.1 t) (j.1.1 t, j.2.1 t), ?_,
    fun i j => ?_, ?_⟩
  · obtain ⟨i, j, h⟩ := h
    exact ⟨((fun _ => i.1, 0), fun _ => i.2, 0), ((fun _ => j.1, 0), fun _ => j.2, 0), ⟨rfl, rfl⟩, fun _ => h⟩
  · rw [ind_and, ind_forall, mul_comm, ind_eq]
    simp [spare, tens, power, hT, Matrix.one_apply, eq_comm]
  · simp only [link, st_pow, st_mul]
    exact le_antisymm
      (st_le (fun p x => ((if p = 0 then x.1.2 else x.2.2.2.2, if p = 1 then x.2.1.2 else x.2.2.1.2),
        fun t => (x.1.1 t, x.2.1.1 t, x.2.2.1.1 t, x.2.2.2.1 t))) fun _ => Iff.rfl)
      (st_le (fun _ x => ((fun t => (x.2 t).1, x.1.1), (fun t => (x.2 t).2.1, x.1.2),
        (fun t => (x.2 t).2.2.1, x.1.2), (fun t => (x.2 t).2.2.2, x.1.1))) fun _ => Iff.rfl)

theorem IsMonotoneAdditiveFunctionalOfPrice.quad_le_log_bound {p : Stock (Fin 4) → ℝ} (hp : IsMonotoneAdditiveOnArrays p) {T : Arr A B D C ℤ} {ρ ρ' x ℓ u v : ℝ}
    (h : IsBuiltFromBoundedLadders ρ ρ' x T) (hT : ∀ i j, T i j = ind (r i j)) (hr : ∃ i j, r i j) (hρ : 0 ≤ ρ) (hρ' : 0 ≤ ρ')
    (hl : 0 ≤ ℓ) (hu : 0 ≤ u) (hv : 0 ≤ v) (eu : p (bitWire 0 3) = ℓ + u) (ev : p (bitWire 1 2) = ℓ + v)
    (hs : p (bitWire 0 1) + u + v ≤ ℓ * ρ) (hs' : p (bitWire 3 2) ≤ ℓ * ρ') :
    p (quad r hr).st ≤ ℓ * (x / log 2) + u * lg A + v * lg B := by
  have l2 : 0 < log 2 := log_pos one_lt_two
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, hδε⟩ := exists_pos_mul_lt (half_pos hε) ℓ
  obtain ⟨c, h⟩ := h
  obtain ⟨d, hd⟩ := exists_nat_ge (c / log 2)
  suffices p (cyc d d 0 0 * (quad r hr).st) ≤
      ℓ * (x / log 2) + u * lg A + v * lg B + ε + d * (2 * ℓ + u + v) by
    simp only [cyc, hp.mul, hp.pow, eu, ev, Nat.cast_zero] at this; linarith
  refine hp.grid ![bitWire 0 3, bitWire 1 2, bitWire 0 1, bitWire 3 2] (b := exp |c| ^ 27) (D := 5 * d + 4)
    (one_le_pow₀ (one_le_exp (abs_nonneg c))) fun H M hM => ?_
  filter_upwards [h |H| (min (log M) (δ * log 2)) (lt_min (log_pos hM) (by positivity)),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop 1,
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (half_pos hε)).eventually_ge_atTop
      (ℓ * (4 + ρ + ρ') + 2 * u + 2 * v)] with k ⟨n, hn, hnc, F, hF, hc, hN⟩ hk hk'
  have := NeZero.of_pos hn
  have n0 : (0 : ℝ) < n := by positivity
  obtain ⟨r', h', e, e'⟩ := exists_spare hT hr k n
  have hck : logb 2 (exp (c * k)) ≤ d * k := by rw [logb, log_exp, mul_div_right_comm]; gcongr
  obtain ⟨l, l0, l1, l3⟩ : ∃ l : ℕ, 2 ^ l ≤ n ∧ l ≤ logb 2 n ∧ logb 2 n < l + 1 := by
    have h4 := Nat.lt_floor_add_one (logb (2 : ℕ) n)
    rw [natFloor_logb_natCast] at h4
    exact ⟨_, Nat.pow_log_le_self 2 hn.ne', natLog_le_logb n 2, h4⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (show l ≤ d * k by
    exact_mod_cast l1.trans ((logb_le_logb_of_le one_lt_two n0 hnc).trans hck))
  have hm' : (d * k : ℝ) = m + l := by exact_mod_cast hm
  have hlg (X : Type) [Fintype X] [Nonempty X] : lg ((Fin k → X) × Fin n) = k * lg X + logb 2 n := by
    simp [lg, logb_mul, hn.ne', logb_pow]
  generalize h𝓖 : {r | ∃ h : Fin 4 → ℕ, (∀ j, (h j : ℝ) ≤ (5 * d + 4) * k) ∧ _} = 𝓖
  suffices Spans (H ^ k) (M ^ k) (IsNetworkOn (exp (c * k) ^ 27) {R | ∃ g ∈ 𝓖, cyc m m 0 0 * R ≤ g}) (quad r' h').val by
    refine ((this.made (by positivity)).mul (by positivity) (cyc m m 0 0)).mono ?_ ?_
      (by rintro _ ⟨R, h, rfl⟩; exact h)
    · rw [pow_right_comm, ← exp_nat_mul |c|, mul_comm]; gcongr; exact le_abs_self c
    · rw [e', mul_pow, ← mul_assoc, cyc_pow, hm, zero_mul, show cyc (m + l) (m + l) 0 0 = _ from
        (cyc_mul m m 0 0 l l 0 0).symm]
      gcongr
      simp only [cyc, pow_zero, mul_one]
      gcongr <;> exact bitWire_pow_le_link _ _ _ (by simpa)
  rw [show (quad r' h').val = lift (spare n (power k T)) from funext fun _ => (e _ _).symm]
  refine (((spans_of_near hF hc).mono ?_ ?_ fun _ h => h).pull (lift Prod.mk) fun f hf => ?_)
  · rw [mul_comm, exp_nat_mul]
    refine (le_abs_self _).trans ?_
    rw [abs_pow]; gcongr; linarith [add_one_le_exp |H|]
  · grw [min_le_left]; rw [mul_comm, exp_nat_mul, exp_log (by linarith)]
  obtain ⟨a, b, s, s', R, h1, h2, h3, h4, h5, h6⟩ := res_of_net (hN _ hf) hρ hρ'
  refine ⟨R, ⟨cyc m m 0 0 * cyc a b s s', ?_, by gcongr⟩, h2⟩
  subst h𝓖
  have a0 := a.cast_nonneg (α := ℝ); have b0 := b.cast_nonneg (α := ℝ); have l4 := l.cast_nonneg (α := ℝ)
  have s0 := s.cast_nonneg (α := ℝ); have s0' := s'.cast_nonneg (α := ℝ)
  refine ⟨![m + a, m + b, s, s'], fun j => ?_, ?_, by rw [cyc_mul]; simp [cyc, Fin.prod_univ_four, mul_assoc]⟩
  · fin_cases j <;> simp <;> linarith
  simp only [Fin.sum_univ_four, Matrix.cons_val, eu, ev, Nat.cast_add]
  rw [hlg] at h4 h5
  grw [min_le_right] at h6
  rw [show (x * k + 2 * log n + δ * log 2 * k) / log 2 = x / log 2 * k + 2 * logb 2 n + δ * k by
    unfold logb; field_simp] at h6
  have h7 : m + logb 2 n ≤ d * k + 1 := by linarith
  linear_combination ℓ * h6 + u * h4 + v * h5 + (s : ℝ) * hs + (s' : ℝ) * hs' + (2 * ℓ + u + v) * h7 + hk' +
    (k : ℝ) * hδε.le

theorem isBuiltFromBoundedLadders_of_builds {T : Arr A B D C ℤ} {ρ x : ℝ} (hT : ∀ i j, T i j = ind (r i j))
    (hr : ∃ i j, r i j) {m l : ℕ} (hm : 0 < m) (h : Builds (cyc l l 0 0 * (quad r hr).st ^ m)
      {R | ∃ a b s s' : ℕ, R = cyc a b s s' ∧ a + b + ρ * s + ρ * s' ≤ m * x + 2 * l}) :
    IsBuiltFromBoundedLadders ρ ρ (x * log 2) T := by
  have l2 : 0 < log 2 := log_pos one_lt_two
  obtain ⟨F, h1, h2, b, hb, h⟩ := h
  choose! a₁ a₂ a₃ a₄ e₁ e₂ using h1
  obtain ⟨d, hd⟩ := (h2.image fun R => a₁ (a := R) + a₂ (a := R) + a₃ (a := R) + a₄ (a := R)).bddAbove
  refine ⟨2 * (b + 2 ^ d + 2 ^ l), fun c δ hδ => ?_⟩
  filter_upwards [((tendsto_add_atTop_nat 1).comp (Nat.tendsto_div_const_atTop hm.ne')).eventually
    (h ((card A * card B * card C * card D * exp |c|) ^ m * (2 ^ l) ^ 4) (exp (δ / 2)) (by simpa)),
    eventually_gt_atTop 0, ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hδ).eventually_ge_atTop
      (m * |x| * log 2)] with k h hk hk'
  have j1 : k ≤ m * (k / m + 1) := (Nat.lt_mul_div_succ k hm).le
  have j2 : m * (k / m + 1) ≤ k + m := Nat.add_le_add_right (Nat.mul_div_le k m) m
  have j3 : k / m + 1 ≤ 2 * k := by have := Nat.div_le_self k m; omega
  simp only [Function.comp] at h
  generalize k / m + 1 = j at h j1 j2 j3
  have hexp {y : ℝ} (h0 : 0 ≤ y) (hy : y ≤ b + 2 ^ d + 2 ^ l) : y ^ j ≤ exp (2 * (b + 2 ^ d + 2 ^ l) * k) := by
    rw [show 2 * (b + 2 ^ d + 2 ^ l) * k = (2 * k : ℕ) * (b + 2 ^ d + 2 ^ l) by push_cast; ring, exp_nat_mul]
    exact (pow_le_pow_left₀ h0 (by linarith [add_one_le_exp (b + 2 ^ d + 2 ^ l)]) j).trans
      (pow_le_pow_right₀ (one_le_exp (h0.trans hy)) j3)
  have d0 : (0 : ℝ) < 2 ^ d := by positivity
  have l0 : (0 : ℝ) < 2 ^ l := by positivity
  obtain ⟨r', h', e, e'⟩ := exists_spare hT hr k (2 ^ (l * j))
  refine ⟨2 ^ (l * j), by positivity, by push_cast; rw [pow_mul]; exact hexp l0.le (by linarith), near_of_spans ?_⟩
  have := h (quad r' h') (by
    rw [e', mul_pow, cyc_pow, ← pow_mul]
    refine mul_le_mul' ?_ (Stock.pow_le _ j1)
    simp only [cyc, zero_mul, pow_zero, mul_one]
    gcongr <;> exact link_le_bitWire_pow _ _ _ (by simp))
  obtain ⟨z⟩ := (quad r' h').inh
  simp only [e]
  refine (this.mono ?_ ?_ fun _ h => h).pull (J := (_ × _) × _ × _)
    (fun x => ![(x.2.1, z.2), (z.1, x.2.2, z.2.2), (z.1, z.2.1, x.1.2, z.2.2.2), (z.1, z.2.1, z.2.2.1, x.1.1)]) ?_
  · calc _ ≤ (card A * card B * card C * card D * exp |c|) ^ k * ((2 ^ l) ^ 4) ^ j := by
          grw [show exp (c * k) ≤ exp |c| ^ k by rw [← exp_nat_mul, mul_comm]; gcongr; exact le_abs_self c]
          simp only [card_prod, card_fun, Fintype.card_fin]; push_cast; apply le_of_eq; ring
      _ ≤ _ := by
        rw [mul_pow _ _ j, ← pow_mul _ m]; gcongr
        exact one_le_mul_of_one_le_of_one_le (by norm_cast; exact Nat.succ_le_of_lt (by positivity))
          (one_le_exp (abs_nonneg c))
  · rw [← exp_nat_mul]; grw [j3]; push_cast; apply le_of_eq; ring_nf
  rintro f ⟨R, ⟨t, ht, et⟩, hR⟩
  dsimp only at et
  rw [e₁ ht, cyc_pow] at et
  refine ⟨_, _, _, _, by positivity, by positivity, by positivity, by positivity, ?_,
    ((hR.right (et.ge.trans (cyc_le _ _ _ _))).mono (hexp (by linarith) (by linarith))).cyc.ladder
      (fun a => (a, z.2)) (fun a => (z.1, a, z.2.2)) (fun a => (z.1, z.2.1, a, z.2.2.2))
      (fun a => (z.1, z.2.1, z.2.2.1, a)), ?_⟩
  · push_cast
    simp only [← pow_add, ← add_mul]
    rw [pow_mul]
    exact hexp (by positivity) ((pow_le_pow_right₀ one_le_two (hd ⟨t, ht, rfl⟩)).trans (by linarith))
  · have : (m * j - k : ℝ) * x ≤ m * |x| := by
      rify at j1 j2
      nlinarith only [j1, j2, le_abs_self x, abs_nonneg x]
    simp only [Nat.cast_pow, log_pow, Nat.cast_mul, Nat.cast_ofNat]
    linear_combination (j * log 2) * e₂ ht + hk' + log 2 * this

end GaussianFoundations.Cost.MonotoneAdditiveFunctionalsPrice
end
end

-- CostComplexityMeasures/SupportingFunctionalsPrice/FreeMerging.lean
section
noncomputable section
namespace GaussianFoundations.Cost.MonotoneAdditiveFunctionalsPrice
open Fintype Real

lemma from_cyc (t : Stock (Fin 4)) : ∃ n : ℕ, From t (cyc n n n n) := by
  obtain ⟨n, h⟩ := from_star t 0
  refine ⟨2 * n, h.trans ?_⟩
  rw [Finset.prod_pow, ← cyc_pow]
  refine From.pow ?_ n
  rw [Fin.prod_univ_four]
  refine (((from_of_le le_rfl).mul (wire_from_wire_mul_wire 2 1 0)).mul (from_of_le le_rfl)).trans (from_of_le ?_)
  calc _ = cyc 1 1 2 0 := by
        simp only [cyc, bitWire, link_self, link_comm (1 : Fin 4) 0, link_comm (2 : Fin 4) 1,
          link_comm (3 : Fin 4) 0, pow_succ, pow_zero, one_mul, mul_one]
        ac_rfl
    _ ≤ _ := (le_mul_of_one_le_right' (Stock.one_le _)).trans (cyc_mul 1 1 2 0 1 1 0 2).le

theorem isBuiltFromBoundedLadders_of_forall_lt {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Nonempty A]
    [Nonempty B] [Nonempty C] [Nonempty D] {r : D × C → A × B → Prop} {T : Arr A B D C ℤ} {ρ x : ℝ}
    (hT : ∀ i j, T i j = ind (r i j)) (hr : ∃ i j, r i j) (hρ : 0 ≤ ρ)
    (h : ∀ p : Stock (Fin 4) → ℝ, IsMonotoneAdditiveOnArrays p → p (bitWire 0 3) = 1 → p (bitWire 1 2) = 1 → p (bitWire 0 1) ≤ ρ →
      p (bitWire 3 2) ≤ ρ → p (quad r hr).st < x) : IsBuiltFromBoundedLadders ρ ρ (x * log 2) T := by
  let Ψ (R : Stock (Fin 4)) (x : ℝ) := ∃ a b s s' : ℕ, From R (cyc a b s s') ∧ a + b + ρ * s + ρ * s' ≤ x
  have t : Tariff Ψ := ⟨⟨0, 0, 0, 0, rules.one _, by simp⟩,
    fun ⟨_, _, _, _, h, e⟩ ⟨_, _, _, _, k, f⟩ => ⟨_, _, _, _, cyc_mul .. ▸ h.mul k, by push_cast; linarith⟩,
    fun ⟨_, _, _, _, h, e⟩ k => ⟨_, _, _, _, h, e.trans k⟩,
    fun R => let ⟨_, h⟩ := from_cyc R; ⟨_, _, _, _, _, h, le_rfl⟩⟩
  obtain ⟨l, m, hm, k⟩ := affords rules t (V := cyc 1 1 0 0) (T := (quad r hr).st) (c := 2) (x := x)
    (fun p hp k e => by
      have (a b s s' : ℕ) := k _ _ (by positivity) ⟨a, b, s, s', from_of_le le_rfl, le_rfl⟩
      have h1 := this 1 0 0 0; have h2 := this 0 1 0 0; have h3 := this 0 0 1 0; have h4 := this 0 0 0 1
      simp [cyc, hp.mul] at h1 h2 h3 h4 e
      exact h p hp (by linarith) (by linarith) h3 h4)
    zero_le_two ⟨1, 1, 0, 0, from_of_le le_rfl, by norm_num⟩
  rw [mul_pow, ← pow_mul, cyc_pow, mul_comm, one_mul, zero_mul] at k
  exact isBuiltFromBoundedLadders_of_builds hT hr hm (k.cut fun R ⟨a, b, s, s', h, e⟩ =>
    h.trans (rules.refl ⟨a, b, s, s', rfl, by push_cast; linarith⟩))

variable (X : Type) [Fintype X] [DecidableEq X] [Nonempty X]

abbrev swapRel : Rel (Fin 4) := quad (fun i j : X × X => i = j.swap) ⟨_, Classical.arbitrary _, rfl⟩

lemma le_swapRel : link 0 2 X * link 1 3 X ≤ (swapRel X).st :=
  st_le (T := (Rel.equalityWire 0 2 X).mul (.equalityWire 1 3 X)) (fun _ x => (x.1, x.2, x.1, x.2)) fun x => by
    simp only [lift, Prod.swap, Prod.mk.injEq]; grind

lemma IsMonotoneAdditiveFunctionalOfPrice.swap {p : Stock (Fin 4) → ℝ} (hp : IsMonotoneAdditiveOnArrays p) {ρ y : ℝ}
    (h : IsBuiltFromBoundedLadders ρ ρ (2 * log (card X) + y) (swapArray X)) (hρ : 0 ≤ ρ)
    (hs : p (bitWire 0 1) + |p (bitWire 0 3) - p (bitWire 1 2)| ≤ min (p (bitWire 0 3)) (p (bitWire 1 2)) * ρ)
    (hs' : p (bitWire 3 2) ≤ min (p (bitWire 0 3)) (p (bitWire 1 2)) * ρ) :
    lg X * (p (bitWire 0 2) + p (bitWire 1 3) - p (bitWire 0 3) - p (bitWire 1 2)) ≤
      min (p (bitWire 0 3)) (p (bitWire 1 2)) * (y / log 2) := by
  have := (hp.mono (le_swapRel X)).trans (hp.quad_le_log_bound (ℓ := min (p (bitWire 0 3)) (p (bitWire 1 2))) h
    (fun _ _ => (ind_eq _).symm) _ hρ hρ (le_min (hp.nonneg _) (hp.nonneg _))
    (sub_nonneg.2 (min_le_left (p (bitWire 0 3)) (p (bitWire 1 2))))
    (sub_nonneg.2 (min_le_right (p (bitWire 0 3)) (p (bitWire 1 2)))) (by ring) (by ring)
    (le_trans (by grind) hs) hs')
  rw [hp.mul, hp.link 0 2, hp.link 1 3] at this
  unfold lg logb at *
  linear_combination this

abbrev mergeRel (n : ℕ) : Rel (Fin 4) :=
  quad (fun (i : (Fin n → X) × (Fin n → X)) (j : (Equiv.Perm (Fin n ⊕ Fin n) × (Fin n → X)) × (Fin n → X)) =>
    Sum.elim i.1 i.2 = Sum.elim j.1.2 j.2 ∘ j.1.1)
    (let x : Fin n → X := Classical.arbitrary _; ⟨(x, x), ((1, x), x), rfl⟩)

variable (n r : ℕ) [Nonempty {Z : Finset (Fin n) // Z.card = r}]

def Swaps (i : (Fin n → X) × (Fin n → X))
    (j : ({Z : Finset (Fin n) // Z.card = r} × (Fin n → X)) × (Fin n → X)) : Prop :=
  ∀ t, (i.1 t, i.2 t) = if t ∈ j.1.1.1 then (j.2 t, j.1.2 t) else (j.1.2 t, j.2 t)

lemma exists_swaps : ∃ i j, Swaps X n r i j :=
  let x : Fin n → X := Classical.arbitrary _; ⟨(x, x), ((Classical.arbitrary _, x), x), by simp [Swaps]⟩

lemma from_merges : From (link 0 3 (Fin r → X) * link 1 3 (Fin (n - r) → X) *
      (link 1 2 (Fin r → X) * link 0 2 (Fin (n - r) → X)) * (quad _ (exists_swaps X n r)).st)
    (link 0 1 {Z : Finset (Fin n) // Z.card = r} *
      (push ![0, 1, 3, 3] (mergeRel X n).st * push ![0, 1, 2, 2] (mergeRel X n).st)) := by
  have (Z : {Z : Finset (Fin n) // Z.card = r}) :
      ∃ e : Fin r ⊕ Fin (n - r) ≃ Fin n, (∀ i, e (.inl i) ∈ Z.1) ∧ ∀ i, e (.inr i) ∉ Z.1 :=
    let a : Fin r ≃ {t // t ∈ Z.1} := equivOfCardEq (by simp [Z.2])
    let b : Fin (n - r) ≃ {t // t ∉ Z.1} := equivOfCardEq (by simp [Z.2])
    ⟨(a.sumCongr b).trans (Equiv.sumCompl _), fun i => (a i).2, fun i => (b i).2⟩
  choose e e1 e2 using this
  obtain ⟨o⟩ := ‹Nonempty {Z : Finset (Fin n) // Z.card = r}›
  let τ : Equiv.Perm ((Fin r ⊕ Fin (n - r)) ⊕ Fin r ⊕ Fin (n - r)) :=
    Function.Involutive.toPerm (Sum.elim (Sum.elim (.inr ∘ .inl) (.inl ∘ .inr))
      (Sum.elim (.inl ∘ .inl) (.inr ∘ .inr))) (by rintro ((_ | _) | _ | _) <;> rfl)
  let enc (u : Fin r → X) (v : Fin (n - r) → X) : Fin n → X := Sum.elim u v ∘ (e o).symm
  let lo (Z) (x : Fin n → X) (i) := x (e Z (.inl i))
  let hi (Z) (x : Fin n → X) (i) := x (e Z (.inr i))
  have (Z Z' : _) : ∃ g : Equiv.Perm (Fin n ⊕ Fin n), ∀ x y u v u' v',
      Sum.elim x y = Sum.elim (enc u v) (enc u' v') ∘ g ↔
        (lo Z x = u' ∧ hi Z x = v) ∧ lo Z' y = u ∧ hi Z' y = v' := by
    refine ⟨((e Z).sumCongr (e Z')).symm.trans (τ.trans ((e o).sumCongr (e o))), fun x y u v u' v' => ?_⟩
    rw [funext_iff, ((e Z).sumCongr (e Z')).surjective.forall]
    simp [τ, enc, lo, hi, funext_iff, Function.Involutive.toPerm]
  choose g hg using this
  have h1 (u v) : lo o (enc u v) = u := by simp [lo, enc]
  have h2 (u v) : hi o (enc u v) = v := by simp [hi, enc]
  have h3 (x y Z a b) : Swaps X n r (x, y) ((Z, a), b) ↔
      (lo Z x = lo Z b ∧ lo Z y = lo Z a) ∧ hi Z x = hi Z a ∧ hi Z y = hi Z b := by
    rw [Swaps, (e Z).surjective.forall, Sum.forall]
    simp only [e1, e2, ite_true, ite_false, Prod.mk.injEq, forall_and, funext_iff, lo, hi]
  clear_value enc lo hi
  simp only [link, push_st, st_mul]
  let v (x : (((Fin r → X) × (Fin (n - r) → X)) × (Fin r → X) × (Fin (n - r) → X)) ×
      (quad _ (exists_swaps X n r)).L) (Z) : _ × (Fin 4 → (mergeRel X n).L) × (Fin 4 → (mergeRel X n).L) :=
    (Z, fun _ => ((g Z o, enc x.1.1.1 (hi Z x.2.1.2)), enc (lo Z x.2.2.1) x.1.1.2, enc x.1.1.1 x.1.1.2, x.2.2.2.2),
      fun _ => ((g o Z, enc (lo Z x.2.1.2) x.1.2.2), enc x.1.2.1 (hi Z x.2.2.1), x.2.2.2.1, enc x.1.2.1 x.1.2.2))
  refine from_guess 1 (fun _ x => v x x.2.1.1) v (fun _ _ => True) (fun x => (x 0).2.1.1) fun x Z => ?_
  simp only [lift, Matrix.cons_val, Fin.reduceEq, ite_true, ite_false, v, h3, true_and]
  rw [eq_comm]
  refine and_congr_right fun h => ?_
  simp only [h, hg, h1, h2]
  grind

theorem freeMerging : FreeMerging := by
  intro n η hη
  have l2 : 0 < log 2 := log_pos one_lt_two
  obtain ⟨δ, hδ, hδη⟩ := exists_pos_mul_lt (div_pos hη l2) (n + 2 / log 2 + 2 * lg (Equiv.Perm (Fin n ⊕ Fin n)))
  refine ⟨min δ (1 / 2), by positivity, fun ρ ⟨hρ, hρδ⟩ X _ _ _ r y hr hm hs => ?_⟩
  obtain ⟨ρ1, ρ2⟩ := lt_min_iff.1 hρδ
  have : Nonempty {Z : Finset (Fin n) // Z.card = r} := card_pos_iff.1 (by simpa using Nat.choose_pos hr)
  rw [← div_mul_cancel₀ (2 * n * log (card X) + (r * y + η)) l2.ne']
  refine isBuiltFromBoundedLadders_of_forall_lt (r := Swaps X n r) (fun _ _ => by unfold Swaps; exact (ind_eq _).symm)
    (exists_swaps X n r) hρ.le fun p hp a b c d => ?_
  have h1 := hp.swap X hs hρ.le (by simpa [a, b]) (by simpa [a, b])
  have hP := logCard_nonneg₂ (Equiv.Perm (Fin n ⊕ Fin n))
  have hX (k : ℕ) : lg (Fin k → X) = k * lg X := by simp [lg, logb_pow]
  have h2 (o : Fin 4) (ho : p (bitWire 0 o) = 1 ∨ p (bitWire 1 o) = 1) : p (push ![0, 1, o, o] (mergeRel X n).st) ≤
      n * lg X * (p (bitWire 0 o) + p (bitWire 1 o)) + δ / log 2 + δ * lg (Equiv.Perm (Fin n ⊕ Fin n)) := by
    have t1 := hp.triangle 0 1 o
    have t2 := hp.triangle 1 0 o
    rw [show bitWire (1 : Fin 4) 0 = bitWire 0 1 from link_comm ..] at t2
    obtain ⟨ℓ, u, v, e1, e2, hu, hv, l0, l1, huv⟩ : ∃ ℓ u v, p (bitWire 0 o) = ℓ + u ∧ p (bitWire 1 o) = ℓ + v ∧
        0 ≤ u ∧ 0 ≤ v ∧ 1 / 2 ≤ ℓ ∧ ℓ ≤ 1 ∧ u + v ≤ ρ := by
      rcases le_total (p (bitWire 0 o)) (p (bitWire 1 o)) with h | h
      on_goal 1 => use p (bitWire 0 o), 0, p (bitWire 1 o) - p (bitWire 0 o)
      on_goal 2 => use p (bitWire 1 o), p (bitWire 0 o) - p (bitWire 1 o), 0
      all_goals cases ho <;> and_intros <;> linarith
    refine ((hp.push ![0, 1, o, o]).quad_le_log_bound (ℓ := ℓ) hm (fun _ _ => (ind_eq _).symm) _ (by positivity) le_rfl
      (by linarith) hu hv (by simpa) (by simpa) (by simp; nlinarith) (by simp [hp.one])).trans ?_
    rw [show lg (Equiv.Perm (Fin n ⊕ Fin n) × (Fin n → X)) = lg (Equiv.Perm (Fin n ⊕ Fin n)) + lg (Fin n → X) by
      simp [lg, logb_mul], hX, e1, e2, add_div, mul_div_assoc, show log (card X) / log 2 = lg X from rfl]
    have k1 : ℓ * (min δ (1 / 2) / log 2) ≤ 1 * (δ / log 2) := by gcongr; exact min_le_left _ _
    have k2 : u * lg (Equiv.Perm (Fin n ⊕ Fin n)) ≤ δ * lg (Equiv.Perm (Fin n ⊕ Fin n)) := by gcongr; linarith
    linarith
  have h3 := hp.of_from (from_merges X n r)
  have hl (a b : Fin 4) (k : ℕ) : p (link a b (Fin k → X)) = k * lg X * p (bitWire a b) := by rw [hp.link, ← hX]; rfl
  have h4 : p (link 0 1 {Z : Finset (Fin n) // Z.card = r}) ≤ n * δ := by
    grw [hp.mono (link_le_bitWire_pow 0 1 _ (k := n) (by simpa using Nat.choose_le_two_pow n r)), hp.pow, c, ρ1]
  simp only [hp.mul, hl, Nat.cast_sub hr] at h3
  have h5 := h2 3 (.inl a)
  have h6 := h2 2 (.inr b)
  simp only [a, b, min_self] at h1 h3 h5 h6
  rw [add_div, mul_div_assoc, show log (card X) / log 2 = lg X from rfl]
  linear_combination h3 + h4 + h5 + h6 + (r : ℝ) * h1 + hδη

end GaussianFoundations.Cost.MonotoneAdditiveFunctionalsPrice
end
end

-- CostComplexityMeasures/SupportingFunctionalsPrice/MainTheorem.lean
section
noncomputable section
namespace GaussianFoundations.Cost.MonotoneAdditiveFunctionalsPrice
open Filter Finset Real

lemma exists_digits (D : ℕ) : ∃ c : Fin (D + 1) → ℤ, ∀ z : ℤ, -2 ^ D ≤ z ∧ z < 2 ^ D →
    ∃ β : Fin (D + 1) → Bool, z = ∑ i, c i * ind (β i) := by
  induction D with
  | zero => exact ⟨fun _ => -1, fun z h => ⟨fun _ => z = -1, by simp [ind_eq]; grind⟩⟩
  | succ D ih =>
    obtain ⟨c, ih⟩ := ih
    refine ⟨Fin.cons 1 fun i => 2 * c i, fun z h => ?_⟩
    obtain ⟨β, e⟩ := ih (z / 2) (by omega)
    refine ⟨Fin.cons (decide (z % 2 = 1)) β, ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, mul_assoc, ← mul_sum, ← e]
    simp [ind_eq]; grind

lemma Cyc.squares {n p q s s' D : ℕ} {N : ℝ} {f : (Fin 4 → Fin n) → ℤ}
    (h : Cyc (Fin p) (Fin q) (Fin s) (Fin s') N fun a b c d => f ![a, b, c, d]) (hN : N < 2 ^ D) (H : ℝ) :
    Spans H ((D + 1) ^ 4) (Seed.IsSquare s q s' p 1 1) f := by
  classical
  obtain ⟨m₀, m₁, m₂, m₃, h₀, h₁, h₂, h₃, e⟩ := h
  obtain ⟨c, hc⟩ := exists_digits D
  have (z : ℤ) (h : |(z : ℝ)| ≤ N) := hc z (by
    have : |z| < 2 ^ D := by exact_mod_cast h.trans_lt hN
    exact ⟨(abs_lt.1 this).1.le, (abs_lt.1 this).2⟩)
  choose! β hβ using this
  let m (x : Fin 4 → Fin n) (w : Fin s × Fin q × Fin s' × Fin p) : Fin 4 → ℤ :=
    ![m₀ (x 0) (w.2.2.2, w.1), m₁ (x 1) (w.2.1, w.1), m₂ (x 2) (w.2.1, w.2.2.1), m₃ (x 3) (w.2.2.2, w.2.2.1)]
  let G (t : Fin 4 → Fin (D + 1)) (x : Fin 4 → Fin n) : ℤ := ∑ w, ind (∀ i, β (m x w i) (t i))
  have : f = ∑ t, (∏ i, c (t i)) • G t := by
    ext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, G, mul_sum, ind_forall, ← prod_mul_distrib]
    rw [sum_comm]
    trans ∑ w, ∏ i, m x w i
    · rw [show f x = f ![x 0, x 1, x 2, x 3] from congrArg f (FinVec.etaExpand_eq x).symm]
      refine (e _ _ _ _).trans ?_
      simp only [mul_sum, ← Fintype.sum_prod_type']
      exact Fintype.sum_equiv ⟨fun w => (w.2.1, w.2.2.1, w.2.2.2, w.1), fun w => (w.2.2.2, w.1, w.2.1, w.2.2.1),
        fun _ => rfl, fun _ => rfl⟩ _ _ fun w => by simp [m, Fin.prod_univ_four, mul_assoc]
    refine sum_congr rfl fun w _ => ?_
    rw [← Fintype.prod_sum fun i t => c t * ind (β (m x w i) t)]
    refine prod_congr rfl fun i _ => hβ _ ?_
    fin_cases i
    exacts [h₀ .., h₁ .., h₂ .., h₃ ..]
  refine ⟨univ.image G, (Nat.cast_le.2 card_image_le).trans (by simp), forall_mem_image.2 fun t _ => ?_,
    fun ℓ _ h => ?_⟩
  · refine ⟨fun x l i _ => β (m₀ x (l, i)) (t 0), fun x i j _ => β (m₁ x (j, i)) (t 1),
      fun x j k _ => β (m₂ x (j, k)) (t 2), fun x k l _ => β (m₃ x (l, k)) (t 3), fun x => ?_⟩
    simp only [G, Fintype.sum_prod_type, Fin.sum_univ_one, ind_eq]
    congr! 5
    simp [m, Fin.forall_fin_succ]
  · rw [this, dotProduct_sum]
    exact sum_eq_zero fun t ht => by rw [dotProduct_smul, h _ (mem_image_of_mem _ ht), smul_zero]

def Thin (R : Stock (Fin 4)) (x : ℝ) : Prop := ∃ u v : ℕ, From R (cyc u u v v) ∧ u + v ≤ x

lemma thin : Tariff Thin := ⟨⟨0, 0, rules.one _, by simp⟩,
  fun ⟨_, _, h, e⟩ ⟨_, _, k, f⟩ => ⟨_, _, cyc_mul .. ▸ h.mul k, by push_cast; linarith⟩,
  fun ⟨_, _, h, e⟩ k => ⟨_, _, h, e.trans k⟩, fun R => let ⟨_, h⟩ := from_cyc R; ⟨_, _, _, h, le_rfl⟩⟩

lemma isThin {k u v : ℕ} {δ : ℝ} {F} (h : Seed.IsSquare (2 ^ v) (2 ^ u) (2 ^ v) (2 ^ u) 1 1 F) (hδ : 0 ≤ δ)
    (hk : 0 < k) (e : u + v ≤ (1 + δ) * k) : Seed.IsThin δ k F := by
  have k0 : (0 : ℝ) < k := by positivity
  have d0 : 0 ≤ δ * k := by positivity
  have u0 := u.cast_nonneg (α := ℝ)
  have key {n : ℕ} {y : ℝ} (h : n ≤ y) : ((2 ^ n : ℕ) : ℝ) ≤ 2 ^ y := by
    simpa using rpow_le_rpow_of_exponent_le one_le_two h
  refine ⟨min (k : ℝ) v / k, _, _, _, _, _, _, by positivity, (div_le_one k0).2 (min_le_left _ _), h, key ?_,
    key ?_, key ?_, key ?_, key (n := 0) (by simpa), key (n := 0) (by simpa)⟩ <;>
  simp only [add_mul, sub_mul, div_mul_cancel₀ _ k0.ne'] <;>
  rcases min_cases (k : ℝ) v with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

theorem not_affords (h : Seed.Claim) : ∃ γ > 0, ¬ Affords Builds Thin (bitWire 0 2 * bitWire 1 3) (1 + γ) := by
  by_contra! k
  refine h fun δ hδ C => ?_
  obtain ⟨m, hm, h⟩ := k _ (half_pos hδ)
  obtain ⟨𝓕, h1, -, b, hb, h⟩ := h.cut (𝓖 := {R | ∃ u v : ℕ, R = cyc u u v v ∧ u + v ≤ m * (1 + δ / 2)})
    fun R ⟨u, v, h, e⟩ => h.trans (rules.refl ⟨u, v, rfl, e⟩)
  obtain ⟨D, hD⟩ := pow_unbounded_of_one_lt b one_lt_two
  have hM : (1 : ℝ) < 2 ^ (δ / 4) := one_lt_rpow one_lt_two (by positivity)
  have hj := (tendsto_add_atTop_nat 1).comp (Nat.tendsto_div_const_atTop hm.ne')
  have hE : (1 : ℝ) ≤ max 16 (2 ^ C) := le_max_of_le_left (by norm_num)
  filter_upwards [hj.eventually (h ((max 16 (2 ^ C) * (3 * max 16 (2 ^ C)) ^ 7) ^ m) _ hM),
    hj.eventually (((tendsto_pow_const_div_const_pow_of_one_lt 4 hM).const_mul
      ((D + 1 : ℝ) ^ 4)).eventually_le_const (u := 1) (by simp)),
    eventually_gt_atTop 0, ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (half_pos hδ)).eventually_ge_atTop
      (m * (1 + δ / 2))] with k h hp hk hk'
  have j1 : k ≤ m * (k / m + 1) := (Nat.lt_mul_div_succ k hm).le
  have j2 : m * (k / m + 1) ≤ k + m := Nat.add_le_add_right (Nat.mul_div_le k m) m
  have j3 : k / m + 1 ≤ 2 * k := by have := Nat.div_le_self k m; omega
  have j0 : 1 ≤ k / m + 1 := by simp
  simp only [Function.comp] at h hp
  generalize k / m + 1 = j at h hp j0 j1 j2 j3
  let T : Rel (Fin 4) := ⟨Fin (2 ^ k), fun x => x 0 = x 2 ∧ x 1 = x 3, ⟨0, rfl, rfl⟩⟩
  have hT : T.st ≤ ((bitWire 0 2 * bitWire 1 3) ^ m) ^ j := by
    rw [← pow_mul]
    refine le_trans (st_le (R := (Rel.equalityWire 0 2 (Fin (2 ^ k))).mul (.equalityWire 1 3 (Fin (2 ^ k))))
      (fun _ x => (x, x)) fun _ => Iff.rfl) (le_trans ?_ (Stock.pow_le _ j1))
    rw [← st_mul, mul_pow]
    gcongr <;> exact link_le_bitWire_pow _ _ _ (by simp)
  obtain ⟨F, f1, f2, f3⟩ := Spans.trans (I := Fin 4 → Fin (2 ^ k)) (𝒩' := Seed.IsThin δ k)
    (M' := ((D * j : ℕ) + 1) ^ 4) (h T hT) (by
      rintro f ⟨R, ⟨t, ht, e⟩, hR⟩
      obtain ⟨u, v, rfl, huv⟩ := h1 ht
      simp only [cyc_pow] at e
      refine ((hR.right (e.ge.trans (cyc_le _ _ _ _))).cyc.squares (D := D * j) ?_ _).mono le_rfl le_rfl
        fun F h => isThin h hδ.le hk ?_
      · rw [pow_mul]; gcongr
      · rify at j2; push_cast
        linear_combination (j : ℝ) * huv + (1 + δ / 2) * j2 + hk') (by positivity)
  refine ⟨F, f1.trans ?_, f2, ?_⟩
  · rw [← mul_div_assoc, div_le_one (by positivity), ← mul_pow] at hp
    grw [show ((D * j : ℕ) + 1 : ℝ) ≤ (D + 1) * j by rify at j0; push_cast; linarith, hp,
      ← pow_add, pow_le_pow_right₀ hM.le (add_le_add j3 j3)]
    rw [← rpow_mul_natCast zero_le_two]; push_cast; apply le_of_eq; ring_nf
  have hc : (Fintype.card (Fin 4 → Fin (2 ^ k)) : ℝ) ≤ max 16 (2 ^ C) ^ k := by
    grw [← le_max_left]; simp [pow_right_comm _ k]
  have mono : Seed.nearSpan ℚ (max 16 (2 ^ C) ^ k)⁻¹ F ≤ Seed.nearSpan ℚ (2 ^ (-(C * k))) F := by
    refine Submodule.span_mono (Set.image_mono ?_)
    refine fun Z ⟨u, hu, h⟩ => ⟨u, hu, fun i => (h i).trans ?_⟩
    rw [rpow_neg zero_le_two, rpow_mul_natCast zero_le_two]; gcongr; exact le_max_right _ _
  refine mono (Dual.Hull.mem_nearSpan (fun ℓ hl e => ?_) (one_le_pow₀ hE) hc)
  have := f3 ℓ ((mass_le hl).trans ?_) e
  · simp only [Seed.ofInt_apply, Seed.crossing, ← ind_eq]; exact_mod_cast this
  rw [← pow_mul _ m]
  refine le_trans ?_ (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hE (one_le_pow₀ (by linarith))) j1)
  rw [mul_pow _ _ k, pow_right_comm _ 7 k, mul_pow _ _ k]
  gcongr
  exact le_self_pow₀ (by norm_num) hk.ne'

end GaussianFoundations.Cost.MonotoneAdditiveFunctionalsPrice
end
end

-- CostComplexityMeasures/SupportingFunctionalsPrice/Main.lean
section
noncomputable section
namespace GaussianFoundations.Cost.MonotoneAdditiveFunctionalsPrice
open Finset Real

lemma Builds.absorb {P Q : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] {ι : Q → P}
    {t : Stock Q} {𝓗 𝓖} (h : Builds (MonotoneAdditiveFunctionalsPrice.push ι t) 𝓗)
    (k : ∀ r ∈ 𝓗, ∃ g : P → Q, (∀ q, g (ι q) = q) ∧ MonotoneAdditiveFunctionalsPrice.push g r ∈ 𝓖) : Builds t 𝓖 := by
  obtain ⟨T, rfl⟩ := st_surj t
  obtain ⟨d⟩ := T.inh
  refine Builds.round (T := T.push ι) h (fun x p q => if ι q = p then x q else d) (by simp) fun r hr => ?_
  obtain ⟨g, e, hg⟩ := k r hr
  refine ⟨g, fun p z q => if ι q = p then z else d, hg, fun x p => funext fun q => ?_⟩
  dsimp only
  split_ifs with h
  exacts [by rw [← h, e], rfl]

def partyIndex (n : ℕ) (b : Bool) (i : ℕ) : Bool × Fin (n + 1) := (b, ⟨min i n, by omega⟩)

def cut {n : ℕ} (c : Fin n) (x : Bool × Fin (n + 1)) : Fin 4 :=
  if x.2.1 ≤ c then (if x.1 then 3 else 0) else if x.1 then 2 else 1

lemma cut_party_eq_ite {n : ℕ} (c : Fin n) (b : Bool) (i : ℕ) :
    cut c (partyIndex n b i) = if i ≤ c then (if b then 3 else 0) else if b then 2 else 1 := by
  exact if_congr (by simp [partyIndex, c.2.not_ge]) rfl rfl

lemma exists_rows (h : Seed.Claim) : ∃ γ > 0, ∀ n > 0, ∃ p, IsMonotoneAdditiveOnArrays p ∧
    let d (a i b j) := p (bitWire (partyIndex n a i) (partyIndex n b j))
    1 + γ ≤ d false 0 true n + d false n true 0 ∧ d false 0 true 0 + d false n true n ≤ 1 ∧
    (∀ i j, d false 0 false i + d false i false n + (d true 0 true j + d true j true n) ≤ 1) ∧
    ∀ b, ∀ i < n, d b i b (i + 1) ≤ 1 / n := by
  obtain ⟨γ, hγ, h⟩ := not_affords h
  refine ⟨γ, hγ, fun n hn => ?_⟩
  have := NeZero.of_pos hn
  let ι := ![partyIndex n false 0, partyIndex n false n, partyIndex n true n, partyIndex n true 0]
  let Ψ (R) (x : ℝ) := ∃ y : Fin n → ℝ, (∀ c, Thin (push (cut c) R) (y c)) ∧ ∑ c, y c ≤ n * x
  have t : Tariff Ψ := ⟨⟨0, by simp [thin.one], by simp⟩,
    fun ⟨y, h, e⟩ ⟨z, k, f⟩ => ⟨y + z, fun c => by simpa using thin.mul (h c) (k c), by
      simp only [Pi.add_apply, sum_add_distrib]; linarith⟩,
    fun ⟨y, h, e⟩ k => ⟨y, h, e.trans (by gcongr)⟩, fun R => by
      choose y h using fun c : Fin n => thin.total (push (cut c) R)
      exact ⟨_, y, h, (mul_div_cancel₀ _ (by positivity)).ge⟩⟩
  obtain ⟨p, hp, h1, h2⟩ : ∃ p, IsMonotoneAdditiveOnArrays p ∧ (∀ R y, 0 ≤ y → Ψ R y → p R ≤ y) ∧
      1 + γ ≤ p (push ι (bitWire 0 2 * bitWire 1 3)) := by
    by_contra! k
    obtain ⟨l, m, hm, k⟩ := affords rules t (fun p a b _ => k p a b) le_rfl t.one
    rw [one_pow, mul_one, ← map_pow, mul_zero, add_zero] at k
    refine h ⟨m, hm, k.absorb fun R ⟨y, h, e⟩ => ?_⟩
    obtain ⟨c, -, hc⟩ := exists_le_of_sum_le (f := y) (g := fun _ => m * (1 + γ)) univ_nonempty (by simpa using e)
    exact ⟨cut c, fun q => by fin_cases q <;> simp [ι, cut_party_eq_ite], thin.mono (h c) hc⟩
  have one {R} (h : ∀ c : Fin n, Thin (push (cut c) R) 1) : p R ≤ 1 := h1 _ _ zero_le_one ⟨_, h, by simp⟩
  have t1 : Thin (bitWire 0 3 * bitWire 1 2) 1 := ⟨1, 0, from_of_le (by simp [cyc]), by simp⟩
  have t2 {R} (h : R ≤ bitWire 0 1 * bitWire 3 2) : Thin R 1 := ⟨0, 1, from_of_le (by simpa [cyc]), by simp⟩
  refine ⟨p, hp, by simpa [hp.mul, ι] using h2, ?_, fun i j => ?_, fun b i hi => ?_⟩
  · simp only [← hp.mul]
    exact one fun c => by simpa [cut_party_eq_ite, c.2.not_ge] using t1
  · simp only [← hp.mul]
    exact one fun c => t2 (by by_cases a : i ≤ c <;> by_cases b : j ≤ c <;> simp [cut_party_eq_ite, c.2.not_ge, a, b])
  refine h1 _ _ (by positivity) ⟨fun c => if c = ⟨i, hi⟩ then 1 else 0, fun c => ?_, by simp⟩
  simp only [push_link, cut_party_eq_ite, Fin.ext_iff]
  rcases lt_trichotomy i c with h | h | h
  · simpa [h.le, h.ne', Nat.succ_le_of_lt h] using thin.one
  · cases b <;> simp [h]
    exacts [t2 (le_mul_of_one_le_right' (Stock.one_le _)), t2 (le_mul_of_one_le_left' (Stock.one_le _))]
  · simpa [h.not_ge, h.ne, h.not_gt] using thin.one

theorem swapArrayLowerBound_of_claim (h : Seed.Claim) : SwapArrayLowerBound := by
  obtain ⟨γ, hγ, h⟩ := exists_rows h
  have l2 : 0 < log 2 := log_pos one_lt_two
  refine ⟨γ ^ 3 * log 2 / 72, by positivity, fun ρ₀ hρ => ?_⟩
  obtain ⟨n, hρ, hn⟩ := (((tendsto_const_div_atTop_nhds_zero_nat (6 / γ)).eventually_lt_const hρ).and
    (Filter.eventually_gt_atTop 0)).exists
  refine ⟨6 / γ / n, ⟨by positivity, hρ⟩, fun x hx => ?_⟩
  obtain ⟨p, hp, h⟩ := h n hn
  extract_lets d at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have tri (a i b j c k) : d a i c k ≤ d a i b j + d b j c k := hp.triangle ..
  have sym (a i b j) : d a i b j = d b j a i := congrArg p (link_comm ..)
  have pos (a i b j) : 0 ≤ d a i b j := hp.nonneg _
  have path (i j i' j') : d false i' true j' ≤ d false i' false i + d false i true j + d true j true j' := by
    linarith [tri false i' false i true j', tri false i true j true j']
  have lo (i j) : γ / 2 ≤ d false i true j := by
    linarith [path i j 0 n, path i j n 0, h3 i j, sym false n false i, sym true 0 true j]
  have hi (i j) : d false i true j ≤ 2 := by
    linarith [path 0 0 i j, h3 i j, sym false 0 false i, pos false i false n, pos true j true n, pos false n true n]
  have key (i) (a : i < n) (j) (b : j < n) : (d false i true (j + 1) - d false i true j) -
      (d false (i + 1) true (j + 1) - d false (i + 1) true j) ≤ 2 * (max x 0 / log 2) := by
    have hl : 3 * (1 / n) ≤ min (d false i true j) (d false (i + 1) true (j + 1)) * (6 / γ / n) := by
      grw [← le_min (lo i j) (lo (i + 1) (j + 1))]; apply le_of_eq; field_simp; norm_num
    have a := h4 false i a
    have b := h4 true j b
    have := (hp.push ![partyIndex n false i, partyIndex n false (i + 1), partyIndex n true (j + 1), partyIndex n true j]).swap
      Bool (ρ := 6 / γ / n) (y := x) (by simpa using hx) (by positivity)
    simp only [push_link, Matrix.cons_val, show lg Bool = 1 by simp [lg], one_mul] at this
    refine le_trans (le_trans (le_of_eq (by ring)) (this (le_trans ?_ hl) (le_trans ?_ hl))) ?_
    · have : |d false i true j - d false (i + 1) true (j + 1)| ≤ 2 * (1 / n) := by
        rw [abs_le]
        constructor <;> linarith [path i j (i + 1) (j + 1), path (i + 1) (j + 1) i j,
          sym false i false (i + 1), sym true j true (j + 1)]
      exact (add_le_add a this).trans (by linarith)
    · exact b.trans (by linarith [show (0 : ℝ) ≤ 1 / n by positivity])
    · trans min (d false i true j) (d false (i + 1) true (j + 1)) * (max x 0 / log 2)
      · exact mul_le_mul_of_nonneg_left (by gcongr; exact le_max_left _ _) (le_min (pos ..) (pos ..))
      · gcongr; exact min_le_of_left_le (hi i j)
  have := sum_le_sum fun i a => sum_le_sum fun j b => key i (mem_range.1 a) j (mem_range.1 b)
  have e (i) := sum_range_sub (d false i true) n
  conv_lhs at this => enter [2, i]; rw [sum_sub_distrib, e, e]
  rw [sum_range_sub' fun i => d false i true n - d false i true 0] at this
  simp only [sum_const, card_range, nsmul_eq_mul] at this
  have k : γ ^ 3 * log 2 / 72 * (6 / γ / n) ^ 2 ≤ max x 0 :=
    calc _ = γ * (log 2 / (2 * n ^ 2)) := by field_simp; norm_num
      _ ≤ n * (n * (2 * (max x 0 / log 2))) * (log 2 / (2 * n ^ 2)) := by gcongr; linarith
      _ = _ := by field_simp
  exact (le_max_iff.1 k).resolve_right (not_le.2 (by positivity))

end GaussianFoundations.Cost.MonotoneAdditiveFunctionalsPrice
end
end

-- PlanarCrossing/RibbonCutting directory
section
open Classical Finset

noncomputable section

namespace GaussianFoundations.Seed.Narrow.Framed

open Division

variable (F : Framed) {a : ℕ}

def half (a i : ℕ) : ℕ := fld (F.h ^ 4 * (3 * F.par.Q + 1)) a i

def part (a i : ℕ) : Finset ℕ := decode (F.h ^ 4) (3 * F.par.Q) (F.half a i)

def Valid (a : ℕ) : Prop :=
  a < 2 ^ (F.h ^ 4 * (3 * F.par.Q + 1) * 2) ∧ (∀ i < 2, IsCode (F.h ^ 4) (3 * F.par.Q) (F.half a i)) ∧
    F.setup.Sound (F.part a 0) ∧ ∀ c, c ∈ F.part a 1 ↔ toPort c ∈ loose (F.setup.net (F.part a 0).val)

def item : Report where
  deg a := fld (F.h ^ 4) (F.half a 1) 0
  word a j := fld (F.h ^ 4) (F.half a 1) (j + 1) / 2
  side a j := fld (F.h ^ 4) (F.half a 1) (j + 1) % 2 = 1
  plus a j := ∑ y ∈ F.part a 0, (F.count (F.idx y) j).toNat
  minus a j := ∑ y ∈ F.part a 0, (-F.count (F.idx y) j).toNat

def node : Report where
  deg _ := F.h ^ 3
  word u k := quad 0 (u % 2 ^ F.h) k (u.testBit k).toNat
  side _ _ := false
  plus _ j := (F.P.start j).toNat
  minus _ j := (-F.P.start j).toNat

def system : GaloisData := ⟨fun a => F.Valid a, fun a => fld (F.h ^ 4) (F.half a 1) 1, F.item, F.node⟩

structure Large : Prop where
  k_le : 69 * (F.k + 2) + 2 ≤ F.h
  legs : numLegs F.h F.w ≤ 2 ^ F.h

variable {F}

lemma Large.Q_le (H : F.Large) : 4 * F.par.Q ≤ 2 ^ F.h :=
  le_trans (by rw [pow_add, mul_comm]; rfl) (Nat.pow_le_pow_right two_pos H.k_le)

lemma Large.hb_le (H : F.Large) : F.par.hb ≤ F.h ^ 2 := by
  have := H.k_le
  calc F.par.hb ≤ F.h * 3 * (17 * (F.k + 2) + 1) := Nat.mul_le_mul_right _ (by simp only [Par.d, par]; omega)
    _ ≤ _ := by rw [sq, mul_assoc]; gcongr; omega

lemma Large.sq_le (H : F.Large) : F.h * 2 + 3 ≤ F.h ^ 2 ∧ F.h ^ 2 * 20 ≤ F.h ^ 4 := by
  have : 20 ≤ F.h := by have := H.k_le; omega
  rw [show F.h ^ 4 = F.h ^ 2 * F.h ^ 2 by ring]
  exact ⟨by nlinarith, Nat.mul_le_mul_left _ (by nlinarith)⟩

lemma Large.port_lt (H : F.Large) (y j) : F.port y j < 2 ^ F.h ^ 4 := by
  have hb (j) : fld F.par.hb y j < 2 ^ F.h ^ 2 := (fld_lt ..).trans_le (Nat.pow_le_pow_right two_pos H.hb_le)
  obtain ⟨h1, h2⟩ := H.sq_le
  have key (i k c A) (hi : i < 2 ^ F.h) (hk : k ≤ numLegs F.h F.w + 2 ^ F.h * 3 ∧ c < 4) (hA : A < 2 ^ (F.h ^ 2 * 2)) :
      wordOf F.h F.w i k c A < 2 ^ ((F.h ^ 2 * 2 + 3) * 2 * 2) := by
    have : 2 ^ F.h ≤ 2 ^ (F.h ^ 2 * 2) := Nat.pow_le_pow_right two_pos (by omega)
    have := H.legs
    have : F.h ^ 3 + 2 * F.w ≤ numLegs F.h F.w := by unfold numLegs; nlinarith [F.h_pos]
    have := Nat.mul_div_le (k - F.h ^ 3) (2 * F.w)
    have := Nat.mod_lt (i + 2 ^ min ((k - F.h ^ 3) / (2 * F.w)) F.h) (Nat.two_pow_pos F.h)
    unfold wordOf
    split_ifs <;> refine pair_lt (pair_lt ?_ ?_) (pair_lt ?_ ?_) <;> rw [pow_add 2] <;> omega
  have := key (F.par.vert y % 2 ^ F.h) _ _ (if sideOf F.h F.w (F.place (F.idx y) j) (F.kind (F.idx y) j) = 1 then
    Nat.pair (fld F.par.hb y 3) (fld F.par.hb y j) else Nat.pair (fld F.par.hb y j) (fld F.par.hb y 3))
    (Nat.mod_lt _ (by positivity)) (F.place_le (F.idx y) j) (by split_ifs <;> exact pair_lt (hb _) (hb _))
  have : sideOf F.h F.w (F.place (F.idx y) j) (F.kind (F.idx y) j) ≤ 1 := by unfold sideOf; split_ifs <;> omega
  refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right two_pos (show (F.h ^ 2 * 2 + 3) * 2 * 2 + 1 ≤ _ by omega))
  rw [pow_succ, port, codeOf]; omega

lemma toPort_inj : Function.Injective toPort := Function.LeftInverse.injective ofPort_toPort

def Large.items (H : F.Large) : RibbonCuttingDef1 F.setup where
  valid := F.Valid
  piece a := F.part a 0
  report := F.item.ports
  bij := by
    refine ⟨fun a h => h.2.2.1, fun a ha b hb (e : F.part a 0 = F.part b 0) => ?_, fun X (hX : F.setup.Sound X) => ?_⟩
    · refine fld_ext ha.1 hb.1 fun i hi => (ha.2.1 i hi).inj (hb.2.1 i hi) ?_
      interval_cases i
      · exact e
      · ext c; exact (ha.2.2.2 c).trans (e ▸ (hb.2.2.2 c).symm)
    have hQ : 3 * F.par.Q < 2 ^ F.h ^ 4 := by
      have := Nat.pow_lt_pow_right one_lt_two (show F.h < F.h ^ 4 by have := H.sq_le; omega)
      have := H.Q_le; omega
    have hc : X.card ≤ F.par.Q := hX.card
    obtain ⟨u, hu, eu⟩ := exists_code hQ (X := X) (by omega) fun y hy => (hX.passes.lt y hy).trans_le
      (Nat.pow_le_pow_right two_pos (show F.par.hb * 5 ≤ _ by have := H.sq_le; have := H.hb_le; omega))
    obtain ⟨v, hv, ev⟩ := exists_code hQ (X := ((loose (F.setup.net X.val)).map ofPort).toFinset)
      ((Multiset.toFinset_card_le _).trans (by have := F.setup.card_loose_le X.val; simp at this ⊢; omega)) (by
        simp only [Multiset.mem_toFinset, Multiset.forall_mem_map_iff, net_eq]
        intro d hd
        obtain ⟨_, hv, hd⟩ := mem_allPorts.1 (mem_loose.1 hd).1
        obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 hv
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hd
        simpa using H.port_lt y j)
    obtain ⟨a, ha, e⟩ := exists_fld (W := F.h ^ 4 * (3 * F.par.Q + 1)) 2 (fun i => if i = 0 then u else v)
      fun i _ => by split_ifs; exacts [hu.1, hv.1]
    obtain rfl : F.half a 0 = u := e 0 two_pos
    obtain rfl : F.half a 1 = v := e 1 one_lt_two
    obtain rfl : F.part a 0 = X := eu
    refine ⟨a, ⟨ha, fun i _ => by interval_cases i <;> assumption, hX, fun c => ?_⟩, rfl⟩
    rw [show F.part a 1 = _ from ev, Multiset.mem_toFinset,
      ← Multiset.mem_map_of_injective (Function.LeftInverse.injective toPort_ofPort), ofPort_toPort]
  report_eq a h := by
    have : (F.item.ports a : Multiset _) = (F.part a 1).val.map toPort := by
      rw [part, (h.2.1 1 one_lt_two).val, members, Multiset.map_coe, List.map_map]; rfl
    rw [this]
    refine (((F.part a 1).nodup.map toPort_inj).ext (Multiset.nodup_of_le (loose_le _) h.2.2.1.nodup)).2 fun d => ?_
    rw [← toPort_ofPort d, Multiset.mem_map_of_injective toPort_inj]
    exact h.2.2.2 _

lemma deg_eq (R : Report) (a : ℕ) : (R.ports a).length = R.deg a := by simp [Report.ports]

lemma Large.deg_le (H : F.Large) (h : F.Valid a) : F.item.deg a ≤ 3 * F.par.Q := by
  rw [← deg_eq]
  refine (congrArg Multiset.card (H.items.report_eq a h)).trans_le ?_
  exact (F.setup.card_loose_le _).trans (Nat.mul_le_mul_left _ h.2.2.1.card)

lemma count_le (i j) : |F.count i j| ≤ 2 ^ F.h := by unfold count; split_ifs <;> simp [F.fits.count_le]

lemma count_ne {i j} (h : F.count i j ≠ 0) : i < 2 ^ F.n ∧ j < F.h := by
  unfold count at h; split_ifs at h with c
  · exact ⟨c.trans_le F.size_le, not_le.1 fun c => h (F.fits.count_zero _ _ c)⟩
  · simp at h

lemma toNat_le {z : ℤ} {h : ℕ} (H : |z| ≤ 2 ^ h) : z.toNat ≤ 2 ^ h ∧ (-z).toNat ≤ 2 ^ h := by
  simpa using abs_le'.1 H

lemma Large.sum_lt (H : F.Large) (h : F.Valid a) {f : ℕ → ℕ} (hf : ∀ y, f y ≤ 2 ^ F.h) :
    ∑ y ∈ F.part a 0, f y < 2 ^ F.h ^ 2 := by
  have : (F.part a 0).card ≤ F.par.Q := h.2.2.1.card
  have := H.Q_le
  have := H.sq_le
  calc _ ≤ (F.part a 0).card * 2 ^ F.h := sum_le_card_nsmul _ _ _ fun y _ => hf y
    _ ≤ 2 ^ (F.h + F.h) := by rw [pow_add]; exact Nat.mul_le_mul_right _ (by omega)
    _ < _ := Nat.pow_lt_pow_right one_lt_two (by omega)

lemma Large.tally_eq (H : F.Large) (x R) : F.system.systemCounterSum F.h x R = F.graphCounter (H.items.graph R) := by
  have h1 (u) : F.node.count F.h u = F.P.start := by
    ext j; simp only [Report.count, node]; split_ifs with c
    · omega
    · exact (F.fits.start_zero j (not_lt.1 c)).symm
  have h2 (a) : F.item.count F.h a = ∑ y ∈ F.part a 0, F.count (F.idx y) := by
    ext j; simp only [Report.count, item, Finset.sum_apply, Nat.cast_sum, ← sum_sub_distrib]; split_ifs with c
    · exact sum_congr rfl fun _ _ => by omega
    · exact (sum_eq_zero fun y _ => by_contra fun h => c (count_ne h).2).symm
  simp only [GaloisData.systemCounterSum, system, h1, h2, graphCounter, RibbonCuttingDef1.graph, RibbonCuttingDef1.labelled, Multiset.map_map, Multiset.map_bind,
    Multiset.sum_bind, sum_const, card_range]
  rfl

lemma outside_eq (x) : allPorts ((Multiset.range (2 ^ F.h)).map fun i => F.node.ports (input F.h x i)) =
    F.setup.outside (inputLegs F.h x) := by
  simp only [Setup.outside, outerVertex, inputLegs, ← Multiset.map_coe, Multiset.coe_reverse, ← Multiset.coe_bind,
    Multiset.map_bind, Multiset.map_map, allPorts, Multiset.bind_map, Report.ports]
  refine Multiset.bind_congr fun i hi => Multiset.map_congr rfl fun k _ => ?_
  have : input F.h x i % 2 ^ F.h = i := by
    rw [input, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.le_self_pow (by simp) _)), Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (Multiset.mem_range.1 hi)]
  simp [node, this, recode, setup, code]

lemma Large.mem_runs (H : F.Large) {x R} :
    R ∈ F.system.runs F.h x ↔ R ∈ H.items.complete (inputLegs F.h x) ∧ 0 ≤ F.graphCounter (H.items.graph R) := by
  simp only [GaloisData.runs, Set.mem_ofPred_eq, H.tally_eq, RibbonCuttingDef1.complete, ← outside_eq, paired_iff, allPorts_add]
  simp only [system, decide_eq_true_eq]
  exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, c⟩, b⟩, fun ⟨⟨a, c⟩, b⟩ => ⟨a, b, c⟩⟩

variable (hS : SurfaceClaim) (hP : PiecesClaim)
include hS hP

theorem Large.value_eq (H : F.Large) (x) : F.system.value F.h x = F.P.value F.h F.w x := by
  rw [F.value_eq hS, ← finsum_mem_eq_of_bijOn _ (RibbonCuttingDef1.bijOn (I := H.items) hP (F.tame hS x)) fun _ _ => rfl]
  simp only [GaloisData.value, H.tally_eq]
  refine finsum_mem_inter_support_eq' _ _ _ fun R hR => H.mem_runs.trans (and_iff_left ?_)
  by_contra c; exact hR (by simp [weight, c])

theorem Large.small (H : F.Large) {V V' : ℕ} (hV : F.P.Size F.h F.w (2 ^ F.k * V))
    (h : 2 * (2 * V + F.h * F.par.Q + F.h ^ 3) ≤ V') (x) : F.system.Small F.h V' x := by
  intro R hR
  obtain ⟨hR, h0⟩ := H.mem_runs.1 hR
  have hT := F.tame hS x
  have pos (a) (ha : a ∈ R) : 0 < F.item.deg a := deg_eq .. ▸ List.length_pos_iff.2 (RibbonCuttingDef1.report_ne hT hR ha)
  have mem (a) (ha : a ∈ R) : toPort (F.system.key a) ∈ H.items.report a :=
    List.mem_map.2 ⟨0, List.mem_range.2 (pos a ha), rfl⟩
  refine ⟨fun a ha b hb e => RibbonCuttingDef1.eq_of_report hT hR ha hb (mem a ha) (e ▸ mem b hb), ?_⟩
  have h1 : 2 ^ F.k * ∑ a ∈ R, (F.item.ports a).length ≤ _ + _ * F.par.Q + 2 ^ F.k * _ := RibbonCuttingDef1.sum_report hP hT hR
  have h2 := F.card_le hS x hV (RibbonCuttingDef1.graph_mem hR) h0
  rw [show (inputLegs F.h x).length = 2 ^ F.h * F.h ^ 3 by simp [inputLegs]] at h1
  simp only [deg_eq] at h1
  have h3 : ∑ a ∈ R, F.item.deg a ≤ 2 ^ F.h * (2 * V + F.h * F.par.Q + F.h ^ 3) := by
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.two_pow_pos F.k)
    linarith [Nat.le_mul_of_pos_left (2 ^ F.h * F.h * F.par.Q) (Nat.two_pow_pos F.k)]
  calc ∑ a ∈ R, (F.item.deg a + 1) ≤ ∑ a ∈ R, 2 * F.item.deg a := sum_le_sum fun a ha => by have := pos a ha; omega
    _ ≤ _ := by rw [← mul_sum]; linarith [Nat.mul_le_mul_left (2 ^ F.h) h]

end GaussianFoundations.Seed.Narrow.Framed
end
end

-- PlanarCrossing/RibbonCutting/PolynomialCircuit.lean
section
open Finset

noncomputable section

namespace GaussianFoundations.Seed.Narrow

open Division Circ Framed

namespace Framed

variable (F : Framed) (X : Finset ℕ)

def len (y : ℕ) : ℕ := (F.raw (F.idx y)).length

def Shows (c : ℕ) : Prop := ∃ y ∈ X, ∃ j < F.len y, F.port y j = c

lemma mem_net (c : ℕ) : toPort c ∈ allPorts (F.setup.net X.val) ↔ F.Shows X c := by
  simp [net_eq, mem_allPorts, toPort_inj.eq_iff, Shows, len]

lemma loose_iff (D : Finset ℕ) : (∀ c, c ∈ D ↔ toPort c ∈ loose (F.setup.net X.val)) ↔
    (∀ c ∈ D, F.Shows X c ∧ ¬ F.Shows X (c + 1 - 2 * (c % 2))) ∧
      ∀ y ∈ X, ∀ j < F.len y, ¬ F.Shows X (F.port y j + 1 - 2 * (F.port y j % 2)) → ∃ c ∈ D, c = F.port y j := by
  have (c : ℕ) : mate (toPort c) = toPort (c + 1 - 2 * (c % 2)) := by simp [toPort]; grind
  simp only [mem_loose, this, mem_net, exists_eq_right]
  refine ⟨fun h => ⟨fun c => (h c).1, fun y hy j hj n => (h _).2 ⟨⟨y, hy, j, hj, rfl⟩, n⟩⟩, fun h c => ⟨h.1 c, ?_⟩⟩
  rintro ⟨⟨y, hy, j, hj, rfl⟩, n⟩; exact h.2 y hy j hj n

lemma nodup_iff : (allPorts (F.setup.net X.val)).Nodup ↔
    ∀ y ∈ X, ∀ j < F.len y, ∀ y' ∈ X, ∀ j' < F.len y', F.port y j = F.port y' j' → y = y' ∧ j = j' := by
  have : allPorts (F.setup.net X.val) = (X.sigma fun y => range (F.len y)).val.map fun p => toPort (F.port p.1 p.2) := by
    simp only [net_eq, allPorts, Multiset.bind_map, Finset.sigma, Multiset.sigma, Multiset.map_bind, Multiset.map_map]
    rfl
  rw [this, Multiset.nodup_map_iff_inj_on (Finset.nodup _)]
  simp only [mem_val, mem_sigma, mem_range, toPort_inj.eq_iff, Sigma.forall, Sigma.mk.inj_iff, heq_eq_eq]
  exact ⟨fun h y a j b y' a' j' b' => h y j ⟨a, b⟩ y' j' ⟨a', b'⟩, fun h y j a y' j' b => h y a.1 j a.2 y' b.1 j' b.2⟩

lemma ports_ne_inr_iff_kind_lt (y j : ℕ) : (∀ e b, (F.ports (F.par.vert y))[j]? ≠ some (.inr e, b)) ↔
    F.kind (F.idx y) j < 2 ∧ F.place (F.idx y) j < F.h ^ 3 := by
  simp only [ports, globalPorts, List.getElem?_map, kind, place, idx]
  rcases e : (F.raw (F.par.vert y / 2 ^ F.h))[j]? with _ | ⟨⟨k, c⟩ | e', s⟩
  · have := F.h_pos; simp; positivity
  · have := (F.lt_numLegs_of_mem_raw (List.mem_of_getElem? e)).2
    simp only [Option.map_some, Option.elim, Sum.elim_inl, this, true_and]
    split_ifs with a b
    · simp [a]
    all_goals exact iff_of_false (fun h => h _ _ rfl) a
  · exact iff_of_false (fun h => h _ _ rfl) (by simp; omega)

lemma sound_iff : F.setup.Sound X ↔ 0 < ∑ _y ∈ X, 1 ∧ ∑ _y ∈ X, 1 ≤ F.par.Q ∧ (allPorts (F.setup.net X.val)).Nodup ∧
    (∀ y ∈ X, F.idx y < F.size) ∧ (∀ y ∈ X, y < 2 ^ (F.par.hb * 5)) ∧
    (∀ y ∈ X, ∀ j < 3, F.kind (F.idx y) j < 2 ∧ F.place (F.idx y) j < F.h ^ 3 → fld F.par.hb y j = fld F.par.hb y 3) ∧
    (∀ y ∈ X, F.par.own y 0 % 2 ^ F.par.a = F.par.vert y) ∧
    (∀ y ∈ X, ∀ t < F.par.s, Step (2 ^ F.par.k) (2 ^ F.par.a) X F.par.own F.par.nb t y) ∧
    (∀ y ∈ X, ∀ t ≤ F.par.s, ∃ y' ∈ X, F.par.vert y' = F.par.own y t % 2 ^ F.par.a) ∧
    (∀ y ∈ X, F.par.own y F.par.s < 2 ^ F.par.a) ∧ ∀ y ∈ X, ∀ y' ∈ X, F.par.own y' F.par.s = F.par.own y F.par.s := by
  simp only [← ports_ne_inr_iff_kind_lt, ← card_eq_sum_ones, card_pos]
  exact ⟨fun ⟨⟨a, b, c, d, e, f, g, h⟩, i, j, k⟩ => ⟨a, i, k, j, b, c, d, e, f, g, h⟩,
    fun ⟨a, i, k, j, b, c, d, e, f, g, h⟩ => ⟨⟨a, b, c, d, e, f, g, h⟩, i, j, k⟩⟩

end Framed

lemma step_iff {g N X own nb s} : (∀ x ∈ X, ∀ t < s, Step g N X own nb t x) ↔ ∀ x ∈ X, ∀ t < s,
    own x t / N = mass g N X own nb t (own x t % N) ∧ ∃ y ∈ X, ∃ j < 4,
      Choice g N X own nb t x (if j < 3 then nb y j t else own x t) ∧
      own x (t + 1) % N = (if j < 3 then nb y j t else own x t) % N ∧ ∀ y' ∈ X, ∀ j' < 4,
        Choice g N X own nb t x (if j' < 3 then nb y' j' t else own x t) →
        (if j' < 3 then nb y' j' t else own x t) ≤ if j < 3 then nb y j t else own x t := by
  refine forall₂_congr fun x hx => forall₂_congr fun t _ => and_congr_right' ?_
  have key (B) (h : Choice g N X own nb t x B) : ∃ y ∈ X, ∃ j < 4, (if j < 3 then nb y j t else own x t) = B := by
    rcases h with rfl | h
    · exact ⟨x, hx, 3, by simp⟩
    by_contra! c
    rw [show pull N X own nb t (own x t % N) B = 0 from sum_eq_zero fun y hy => ite_eq_right_iff.2 fun _ =>
      sum_eq_zero fun j hj => by have := c y hy j; grind] at h
    simpa using sum_eq_zero_iff.1 (Nat.le_zero.1 h) x hx
  constructor
  · rintro ⟨B, a, b, c⟩
    obtain ⟨y, hy, j, hj, rfl⟩ := key B a
    exact ⟨y, hy, j, hj, a, b, fun _ _ _ _ => c _⟩
  · rintro ⟨y, -, j, -, a, b, c⟩
    refine ⟨_, a, b, fun B h => ?_⟩
    obtain ⟨y, hy, j, hj, rfl⟩ := key B h
    exact c y hy j hj h

structure Poly (D : ℕ) where
  F : Framed
  large : F.Large
  two_le : 2 ≤ F.n
  w_le : F.w ≤ F.h ^ D
  Q_le : F.par.Q ≤ F.h ^ D

structure Pick {D : ℕ} (S : ℕ → Poly D) where
  i : ℕ

namespace Pick

variable {D : ℕ} {S : ℕ → Poly D} (p : Pick S)

def F : Framed := (S p.i).F
lemma large : p.F.Large := (S p.i).large
lemma two_le : 2 ≤ p.F.n := (S p.i).two_le
lemma w_le : p.F.w ≤ p.F.h ^ D := (S p.i).w_le
lemma Q_le : p.F.par.Q ≤ p.F.h ^ D := (S p.i).Q_le

end Pick

variable {Ω : Type} [Ctx Ω] {D : ℕ} {S : ℕ → Poly D} {P : Ω → Pick S} {a b c d q : Ω → ℕ}

lemma easy_fld (hc : Easy c) (ha : Easy a) (hb : Easy b) : Easy fun ω => fld (c ω) (a ω) (b ω) := by unfold fld; exact (ha.div_two_pow (hc.mul hb)).mod_two_pow hc

lemma easy_pair (ha : Easy a) (hb : Easy b) : Easy fun ω => Nat.pair (a ω) (b ω) := by unfold Nat.pair; (focus repeat' with_reducible (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply Proj.id | apply Proj.fst | apply Easy.const | apply Easy.add | apply Easy.mul | apply Easy.sub | apply Easy.div_two_pow | apply Easy.mod_two_pow | apply Easy.div | apply Easy.mod | apply Easy.pow | apply Easy.ite | apply Easy.sum | apply Easy.sup | apply Easy.min | apply Easy.max | apply Easy.xor | apply Easy.land | apply Easy.lor | apply Easy.shiftLeft | apply Easy.shiftRight | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card | apply Few.range | apply Few.filter | apply Few.Ico | apply Test.const | apply Test.and | apply Test.or | apply Test.not | apply Test.iff | apply Test.eq | apply Test.lt | apply Test.le | apply Test.forall_lt | apply Test.forall_le | apply Test.forall_mem | apply Test.exists_lt | apply Test.exists_le | apply Test.exists_mem | apply Test.imp | apply Test.testBit | apply Test.decide | apply Test.ite | apply Test.mem | apply Test.dvd | apply Test.test_bool_not | apply Test.band | apply Test.borel₂ | apply Test.bxor | apply Test.beq | ((fail_if_success apply Test.bool_id); apply Test.bool_eq) | (apply Short.easy; (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card)) | (apply Test.fixed; (focus (repeat' (first | apply Fixed.const | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply Fixed.snd | apply Proj.id | apply Proj.fst | apply Fixed.app)); done))))

lemma easy_quad (ha : Easy a) (hb : Easy b) (hc : Easy c) (hd : Easy d) :
    Easy fun ω => quad (a ω) (b ω) (c ω) (d ω) := easy_pair (easy_pair ha hb) (easy_pair hc hd)

lemma test_code (hc : Short c) (hq : Short q) (ha : Easy a) : Test fun ω => IsCode (c ω) (q ω) (a ω) := by
  unfold IsCode; (focus repeat' with_reducible (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply easy_fld | apply Proj.id | apply Proj.fst | apply Easy.const | apply Easy.add | apply Easy.mul | apply Easy.sub | apply Easy.div_two_pow | apply Easy.mod_two_pow | apply Easy.div | apply Easy.mod | apply Easy.pow | apply Easy.ite | apply Easy.sum | apply Easy.sup | apply Easy.min | apply Easy.max | apply Easy.xor | apply Easy.land | apply Easy.lor | apply Easy.shiftLeft | apply Easy.shiftRight | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card | apply Few.range | apply Few.filter | apply Few.Ico | apply Test.const | apply Test.and | apply Test.or | apply Test.not | apply Test.iff | apply Test.eq | apply Test.lt | apply Test.le | apply Test.forall_lt | apply Test.forall_le | apply Test.forall_mem | apply Test.exists_lt | apply Test.exists_le | apply Test.exists_mem | apply Test.imp | apply Test.testBit | apply Test.decide | apply Test.ite | apply Test.mem | apply Test.dvd | apply Test.test_bool_not | apply Test.band | apply Test.borel₂ | apply Test.bxor | apply Test.beq | ((fail_if_success apply Test.bool_id); apply Test.bool_eq) | (apply Short.easy; (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply easy_fld | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card)) | (apply Test.fixed; (focus (repeat' (first | apply Fixed.const | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply Fixed.snd | apply Proj.id | apply Proj.fst | apply Fixed.app)); done))))

variable (hP : IsPar (fun p : Pick S => p.F.h) (fun p : Pick S => p.F.n) P)
include hP

lemma short_h : Short fun ω => (P ω).F.h := hP.short_h
lemma short_w : Short fun ω => (P ω).F.w := hP.short (·.F.w) D Pick.w_le
lemma short_Q : Short fun ω => (P ω).F.par.Q := hP.short (·.F.par.Q) D Pick.Q_le
lemma short_k : Short fun ω => (P ω).F.par.k :=
  hP.short (·.F.k) 1 fun p => by have := p.large.k_le; simp; omega
lemma short_a : Short fun ω => (P ω).F.par.a := (short_h hP).add (short_h hP)
lemma short_s : Short fun ω => (P ω).F.par.s := by unfold Par.s; (focus repeat' with_reducible (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply short_k | apply Proj.id | apply Proj.fst | apply Easy.const | apply Easy.add | apply Easy.mul | apply Easy.sub | apply Easy.div_two_pow | apply Easy.mod_two_pow | apply Easy.div | apply Easy.mod | apply Easy.pow | apply Easy.ite | apply Easy.sum | apply Easy.sup | apply Easy.min | apply Easy.max | apply Easy.xor | apply Easy.land | apply Easy.lor | apply Easy.shiftLeft | apply Easy.shiftRight | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card | apply Few.range | apply Few.filter | apply Few.Ico | apply Test.const | apply Test.and | apply Test.or | apply Test.not | apply Test.iff | apply Test.eq | apply Test.lt | apply Test.le | apply Test.forall_lt | apply Test.forall_le | apply Test.forall_mem | apply Test.exists_lt | apply Test.exists_le | apply Test.exists_mem | apply Test.imp | apply Test.testBit | apply Test.decide | apply Test.ite | apply Test.mem | apply Test.dvd | apply Test.test_bool_not | apply Test.band | apply Test.borel₂ | apply Test.bxor | apply Test.beq | ((fail_if_success apply Test.bool_id); apply Test.bool_eq) | (apply Short.easy; (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply short_k | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card)) | (apply Test.fixed; (focus (repeat' (first | apply Fixed.const | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply Fixed.snd | apply Proj.id | apply Proj.fst | apply Fixed.app)); done))))
lemma short_d : Short fun ω => (P ω).F.par.d := by unfold Par.d; (focus repeat' with_reducible (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply short_k | apply short_a | apply Proj.id | apply Proj.fst | apply Easy.const | apply Easy.add | apply Easy.mul | apply Easy.sub | apply Easy.div_two_pow | apply Easy.mod_two_pow | apply Easy.div | apply Easy.mod | apply Easy.pow | apply Easy.ite | apply Easy.sum | apply Easy.sup | apply Easy.min | apply Easy.max | apply Easy.xor | apply Easy.land | apply Easy.lor | apply Easy.shiftLeft | apply Easy.shiftRight | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card | apply Few.range | apply Few.filter | apply Few.Ico | apply Test.const | apply Test.and | apply Test.or | apply Test.not | apply Test.iff | apply Test.eq | apply Test.lt | apply Test.le | apply Test.forall_lt | apply Test.forall_le | apply Test.forall_mem | apply Test.exists_lt | apply Test.exists_le | apply Test.exists_mem | apply Test.imp | apply Test.testBit | apply Test.decide | apply Test.ite | apply Test.mem | apply Test.dvd | apply Test.test_bool_not | apply Test.band | apply Test.borel₂ | apply Test.bxor | apply Test.beq | ((fail_if_success apply Test.bool_id); apply Test.bool_eq) | (apply Short.easy; (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply short_k | apply short_a | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card)) | (apply Test.fixed; (focus (repeat' (first | apply Fixed.const | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply Fixed.snd | apply Proj.id | apply Proj.fst | apply Fixed.app)); done))))
lemma short_heightParameter : Short fun ω => (P ω).F.par.hb := by unfold Par.hb; (focus repeat' with_reducible (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply short_s | apply short_d | apply Proj.id | apply Proj.fst | apply Easy.const | apply Easy.add | apply Easy.mul | apply Easy.sub | apply Easy.div_two_pow | apply Easy.mod_two_pow | apply Easy.div | apply Easy.mod | apply Easy.pow | apply Easy.ite | apply Easy.sum | apply Easy.sup | apply Easy.min | apply Easy.max | apply Easy.xor | apply Easy.land | apply Easy.lor | apply Easy.shiftLeft | apply Easy.shiftRight | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card | apply Few.range | apply Few.filter | apply Few.Ico | apply Test.const | apply Test.and | apply Test.or | apply Test.not | apply Test.iff | apply Test.eq | apply Test.lt | apply Test.le | apply Test.forall_lt | apply Test.forall_le | apply Test.forall_mem | apply Test.exists_lt | apply Test.exists_le | apply Test.exists_mem | apply Test.imp | apply Test.testBit | apply Test.decide | apply Test.ite | apply Test.mem | apply Test.dvd | apply Test.test_bool_not | apply Test.band | apply Test.borel₂ | apply Test.bxor | apply Test.beq | ((fail_if_success apply Test.bool_id); apply Test.bool_eq) | (apply Short.easy; (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply short_s | apply short_d | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card)) | (apply Test.fixed; (focus (repeat' (first | apply Fixed.const | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply Fixed.snd | apply Proj.id | apply Proj.fst | apply Fixed.app)); done))))

lemma easy_vert (ha : Easy a) : Easy fun ω => (P ω).F.par.vert (a ω) := easy_fld (short_heightParameter hP).easy ha (.const 4)

lemma easy_neighbour (ha : Easy a) (hb : Easy b) (hc : Easy c) : Easy fun ω => (P ω).F.par.nb (a ω) (b ω) (c ω) :=
  easy_fld (short_d hP).easy (easy_fld (short_heightParameter hP).easy ha hb) hc

lemma easy_par_own (ha : Easy a) (hb : Easy b) : Easy fun ω => (P ω).F.par.own (a ω) (b ω) := easy_neighbour hP ha (.const 3) hb

lemma easy_idx (ha : Easy a) : Easy fun ω => (P ω).F.idx (a ω) := by unfold idx; (focus repeat' with_reducible (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply easy_vert | apply short_h | apply Proj.id | apply Proj.fst | apply Easy.const | apply Easy.add | apply Easy.mul | apply Easy.sub | apply Easy.div_two_pow | apply Easy.mod_two_pow | apply Easy.div | apply Easy.mod | apply Easy.pow | apply Easy.ite | apply Easy.sum | apply Easy.sup | apply Easy.min | apply Easy.max | apply Easy.xor | apply Easy.land | apply Easy.lor | apply Easy.shiftLeft | apply Easy.shiftRight | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card | apply Few.range | apply Few.filter | apply Few.Ico | apply Test.const | apply Test.and | apply Test.or | apply Test.not | apply Test.iff | apply Test.eq | apply Test.lt | apply Test.le | apply Test.forall_lt | apply Test.forall_le | apply Test.forall_mem | apply Test.exists_lt | apply Test.exists_le | apply Test.exists_mem | apply Test.imp | apply Test.testBit | apply Test.decide | apply Test.ite | apply Test.mem | apply Test.dvd | apply Test.test_bool_not | apply Test.band | apply Test.borel₂ | apply Test.bxor | apply Test.beq | ((fail_if_success apply Test.bool_id); apply Test.bool_eq) | (apply Short.easy; (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply easy_vert | apply short_h | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card)) | (apply Test.fixed; (focus (repeat' (first | apply Fixed.const | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply Fixed.snd | apply Proj.id | apply Proj.fst | apply Fixed.app)); done))))

lemma easy_size : Easy fun ω => (P ω).F.size := hP.easy (·.F.size) 1 fun p => by simpa using p.F.size_le'

lemma easy_table (T : Framed → ℕ → ℕ → ℕ) (h1 : ∀ F : Framed, F.Large → ∀ i j, T F i j ≤ 2 ^ F.h * 4)
    (h0 : ∀ (F : Framed) i j, (F.raw i).length ≤ j → T F i j = 0) (ha : Easy a) (hb : Easy b) :
    Easy fun ω => T (P ω).F (a ω) (b ω) := by
  refine hP.table (fun p => T p.F) 2 (fun p i j => (h1 _ p.large i j).trans ?_) (fun p i j h => ?_) ha hb <;>
    have := p.large.sq_le
  · exact (pow_add 2 _ 2).ge.trans (Nat.pow_le_pow_right two_pos (by omega))
  · have h := not_le.1 (mt (h0 _ i j) h)
    refine ⟨lt_of_lt_of_le ?_ p.F.size_le, by have := p.F.length_raw_le_three i; omega⟩
    by_contra c; simp [raw, c] at h

lemma easy_place (ha : Easy a) (hb : Easy b) : Easy fun ω => (P ω).F.place (a ω) (b ω) :=
  easy_table hP place (fun F H i j => by have := F.place_le i j; have := H.legs; omega)
    (fun F i j h => by simp [place, h]) ha hb

lemma easy_kind (ha : Easy a) (hb : Easy b) : Easy fun ω => (P ω).F.kind (a ω) (b ω) :=
  easy_table hP kind (fun F H i j => by have := F.place_le i j; have := F.h.two_pow_pos; omega)
    (fun F i j h => by simp [kind, h]) ha hb

lemma short_len (ha : Easy a) : Short fun ω => (P ω).F.len (a ω) := by
  have : Easy fun ω => (P ω).F.len (a ω) := easy_table hP (fun F i j => (F.raw i).length - j)
    (fun F H i j => by have := F.length_raw_le_three i; have := F.h.two_pow_pos; omega) (fun F i j h => by omega)
    (easy_idx hP ha) (.const 0)
  have : Short fun ω => min ((P ω).F.len (a ω)) 3 := by (focus repeat' with_reducible (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply Proj.id | apply Proj.fst | apply Easy.const | apply Easy.add | apply Easy.mul | apply Easy.sub | apply Easy.div_two_pow | apply Easy.mod_two_pow | apply Easy.div | apply Easy.mod | apply Easy.pow | apply Easy.ite | apply Easy.sum | apply Easy.sup | apply Easy.min | apply Easy.max | apply Easy.xor | apply Easy.land | apply Easy.lor | apply Easy.shiftLeft | apply Easy.shiftRight | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card | apply Few.range | apply Few.filter | apply Few.Ico | apply Test.const | apply Test.and | apply Test.or | apply Test.not | apply Test.iff | apply Test.eq | apply Test.lt | apply Test.le | apply Test.forall_lt | apply Test.forall_le | apply Test.forall_mem | apply Test.exists_lt | apply Test.exists_le | apply Test.exists_mem | apply Test.imp | apply Test.testBit | apply Test.decide | apply Test.ite | apply Test.mem | apply Test.dvd | apply Test.test_bool_not | apply Test.band | apply Test.borel₂ | apply Test.bxor | apply Test.beq | ((fail_if_success apply Test.bool_id); apply Test.bool_eq) | (apply Short.easy; (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card)) | (apply Test.fixed; (focus (repeat' (first | apply Fixed.const | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply Fixed.snd | apply Proj.id | apply Proj.fst | apply Fixed.app)); done))))
  simpa [len, length_raw_le_three] using this

lemma easy_side (ha : Easy a) (hb : Easy b) : Easy fun ω => sideOf (P ω).F.h (P ω).F.w (a ω) (b ω) := by
  unfold sideOf; (focus repeat' with_reducible (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply short_h | apply short_w | apply Proj.id | apply Proj.fst | apply Easy.const | apply Easy.add | apply Easy.mul | apply Easy.sub | apply Easy.div_two_pow | apply Easy.mod_two_pow | apply Easy.div | apply Easy.mod | apply Easy.pow | apply Easy.ite | apply Easy.sum | apply Easy.sup | apply Easy.min | apply Easy.max | apply Easy.xor | apply Easy.land | apply Easy.lor | apply Easy.shiftLeft | apply Easy.shiftRight | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card | apply Few.range | apply Few.filter | apply Few.Ico | apply Test.const | apply Test.and | apply Test.or | apply Test.not | apply Test.iff | apply Test.eq | apply Test.lt | apply Test.le | apply Test.forall_lt | apply Test.forall_le | apply Test.forall_mem | apply Test.exists_lt | apply Test.exists_le | apply Test.exists_mem | apply Test.imp | apply Test.testBit | apply Test.decide | apply Test.ite | apply Test.mem | apply Test.dvd | apply Test.test_bool_not | apply Test.band | apply Test.borel₂ | apply Test.bxor | apply Test.beq | ((fail_if_success apply Test.bool_id); apply Test.bool_eq) | (apply Short.easy; (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply short_h | apply short_w | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card)) | (apply Test.fixed; (focus (repeat' (first | apply Fixed.const | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply Fixed.snd | apply Proj.id | apply Proj.fst | apply Fixed.app)); done))))

lemma easy_word (ha : Easy a) (hb : Easy b) (hc : Easy c) (hd : Easy d) :
    Easy fun ω => wordOf (P ω).F.h (P ω).F.w (a ω) (b ω) (c ω) (d ω) := by
  unfold wordOf; (focus repeat' with_reducible (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply short_h | apply short_w | apply easy_quad | apply Proj.id | apply Proj.fst | apply Easy.const | apply Easy.add | apply Easy.mul | apply Easy.sub | apply Easy.div_two_pow | apply Easy.mod_two_pow | apply Easy.div | apply Easy.mod | apply Easy.pow | apply Easy.ite | apply Easy.sum | apply Easy.sup | apply Easy.min | apply Easy.max | apply Easy.xor | apply Easy.land | apply Easy.lor | apply Easy.shiftLeft | apply Easy.shiftRight | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card | apply Few.range | apply Few.filter | apply Few.Ico | apply Test.const | apply Test.and | apply Test.or | apply Test.not | apply Test.iff | apply Test.eq | apply Test.lt | apply Test.le | apply Test.forall_lt | apply Test.forall_le | apply Test.forall_mem | apply Test.exists_lt | apply Test.exists_le | apply Test.exists_mem | apply Test.imp | apply Test.testBit | apply Test.decide | apply Test.ite | apply Test.mem | apply Test.dvd | apply Test.test_bool_not | apply Test.band | apply Test.borel₂ | apply Test.bxor | apply Test.beq | ((fail_if_success apply Test.bool_id); apply Test.bool_eq) | (apply Short.easy; (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply short_h | apply short_w | apply easy_quad | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card)) | (apply Test.fixed; (focus (repeat' (first | apply Fixed.const | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply Fixed.snd | apply Proj.id | apply Proj.fst | apply Fixed.app)); done))))

lemma easy_port (ha : Easy a) (hb : Easy b) : Easy fun ω => (P ω).F.port (a ω) (b ω) := by
  unfold port codeOf
  (focus repeat' with_reducible (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply short_h | apply short_heightParameter | apply easy_word | apply easy_side | apply easy_place | apply easy_kind | apply easy_idx | apply easy_vert | apply easy_pair | apply easy_fld | apply Proj.id | apply Proj.fst | apply Easy.const | apply Easy.add | apply Easy.mul | apply Easy.sub | apply Easy.div_two_pow | apply Easy.mod_two_pow | apply Easy.div | apply Easy.mod | apply Easy.pow | apply Easy.ite | apply Easy.sum | apply Easy.sup | apply Easy.min | apply Easy.max | apply Easy.xor | apply Easy.land | apply Easy.lor | apply Easy.shiftLeft | apply Easy.shiftRight | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card | apply Few.range | apply Few.filter | apply Few.Ico | apply Test.const | apply Test.and | apply Test.or | apply Test.not | apply Test.iff | apply Test.eq | apply Test.lt | apply Test.le | apply Test.forall_lt | apply Test.forall_le | apply Test.forall_mem | apply Test.exists_lt | apply Test.exists_le | apply Test.exists_mem | apply Test.imp | apply Test.testBit | apply Test.decide | apply Test.ite | apply Test.mem | apply Test.dvd | apply Test.test_bool_not | apply Test.band | apply Test.borel₂ | apply Test.bxor | apply Test.beq | ((fail_if_success apply Test.bool_id); apply Test.bool_eq) | (apply Short.easy; (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply short_h | apply short_heightParameter | apply easy_word | apply easy_side | apply easy_place | apply easy_kind | apply easy_idx | apply easy_vert | apply easy_pair | apply easy_fld | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card)) | (apply Test.fixed; (focus (repeat' (first | apply Fixed.const | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply Fixed.snd | apply Proj.id | apply Proj.fst | apply Fixed.app)); done))))

lemma easy_half (ha : Easy a) (hb : Easy b) : Easy fun ω => (P ω).F.half (a ω) (b ω) := by
  unfold half; (focus repeat' with_reducible (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply easy_fld | apply short_h | apply short_Q | apply Proj.id | apply Proj.fst | apply Easy.const | apply Easy.add | apply Easy.mul | apply Easy.sub | apply Easy.div_two_pow | apply Easy.mod_two_pow | apply Easy.div | apply Easy.mod | apply Easy.pow | apply Easy.ite | apply Easy.sum | apply Easy.sup | apply Easy.min | apply Easy.max | apply Easy.xor | apply Easy.land | apply Easy.lor | apply Easy.shiftLeft | apply Easy.shiftRight | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card | apply Few.range | apply Few.filter | apply Few.Ico | apply Test.const | apply Test.and | apply Test.or | apply Test.not | apply Test.iff | apply Test.eq | apply Test.lt | apply Test.le | apply Test.forall_lt | apply Test.forall_le | apply Test.forall_mem | apply Test.exists_lt | apply Test.exists_le | apply Test.exists_mem | apply Test.imp | apply Test.testBit | apply Test.decide | apply Test.ite | apply Test.mem | apply Test.dvd | apply Test.test_bool_not | apply Test.band | apply Test.borel₂ | apply Test.bxor | apply Test.beq | ((fail_if_success apply Test.bool_id); apply Test.bool_eq) | (apply Short.easy; (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply easy_fld | apply short_h | apply short_Q | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card)) | (apply Test.fixed; (focus (repeat' (first | apply Fixed.const | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply Fixed.snd | apply Proj.id | apply Proj.fst | apply Fixed.app)); done))))

end GaussianFoundations.Seed.Narrow
end
end

-- PlanarCrossing/Division/Euler.lean
section
open Finset Classical Module

namespace GaussianFoundations.Seed.Division

variable {L E W : Type} {ports : ℕ → List (Port (L ⊕ E))} {G : Finset ℕ} {ls : List L} {γ : ℕ}

lemma turns_op (op : ZMod 2 → ZMod 2 → ZMod 2) {φ ψ : Port W → ZMod 2} {v : List (Port W)} {a a' b b'}
    (h : Turns φ a v b) (h' : Turns ψ a' v b') : Turns (fun d => op (φ d) (ψ d)) (op a a') v (op b b') := by
  induction v generalizing a a' with
  | nil => exact congrArg₂ op h h'
  | cons d v ih => exact ⟨congrArg₂ op h.1 h'.1, ih h.2 h'.2⟩

lemma turns_zero (v : List (Port W)) : Turns 0 0 v 0 := by
  induction v with
  | nil => rfl
  | cons d v ih => exact ⟨rfl, ih⟩

lemma turns_sum {φ : Port W → ZMod 2} {v : List (Port W)} {a b} (h : Turns φ a v b) :
    (v.map fun d => φ d + φ (mate d)).sum = a + b := by
  induction v generalizing a with
  | nil => obtain rfl : a = b := h; exact (CharTwo.add_self_eq_zero a).symm
  | cons d v ih => rw [List.map_cons, List.sum_cons, ih h.2, h.1]; grind

lemma exists_small_spanning_set_boundary {σ M : Type} [Fintype σ] [AddCommGroup M] [Module (ZMod 2) M] (Φ : Set (σ → ZMod 2))
    (hΦ : ∀ op : ZMod 2 → ZMod 2 → ZMod 2, ∀ φ ∈ Φ, ∀ ψ ∈ Φ, (fun i => op (φ i) (ψ i)) ∈ Φ) (δ : (σ → ZMod 2) →+ M)
    (h3 : ∀ φ ∈ Φ, δ φ ≠ 0 → 3 ≤ #{i | φ i ≠ 0}) (U : Finset σ) :
    ∃ B : Finset M, 3 * #B ≤ #U ∧ ∀ φ ∈ Φ, (∀ i, φ i ≠ 0 → i ∈ U) → δ φ ∈ Submodule.span (ZMod 2) (B : Set M) := by
  induction U using Finset.strongInduction with | H U ih => ?_
  by_cases! split : ∃ χ ∈ Φ, ∃ i ∈ U, ∃ j ∈ U, χ i = 0 ∧ χ j ≠ 0
  · obtain ⟨χ, hχ, i, hi, j, hj, ei, ej⟩ := split
    obtain ⟨B, b1, b2⟩ := ih (U.filter (χ · = 0)) (filter_ssubset.2 ⟨j, hj, ej⟩)
    obtain ⟨C, c1, c2⟩ := ih (U.filter (¬ χ · = 0)) (filter_ssubset.2 ⟨i, hi, not_not.2 ei⟩)
    refine ⟨B ∪ C, by linarith [card_union_le B C, card_filter_add_card_filter_not (s := U) (χ · = 0)], fun φ hφ hU => ?_⟩
    have m1 := b2 _ (hΦ (fun a b => if b = 0 then a else 0) φ hφ χ hχ) (by grind)
    have m2 := c2 _ (hΦ (fun a b => if b = 0 then 0 else a) φ hφ χ hχ) (by grind)
    rw [coe_union, Submodule.span_union]
    convert Submodule.add_mem_sup m1 m2 using 1
    rw [← map_add]; congr 1; ext i; simp only [Pi.add_apply]; split_ifs <;> simp
  by_cases! ex : ∃ χ ∈ Φ, (∀ i, χ i ≠ 0 → i ∈ U) ∧ δ χ ≠ 0
  · obtain ⟨χ, hχ, hU, ne⟩ := ex
    refine ⟨{δ fun i => if i ∈ U then 1 else 0}, (h3 χ hχ ne).trans (card_le_card (by grind)), fun φ hφ hU => ?_⟩
    obtain rfl | ne := eq_or_ne φ 0
    · simp
    obtain ⟨j, hj⟩ := Function.ne_iff.1 ne
    refine Submodule.subset_span (mem_singleton.2 (congrArg δ (funext fun i => ?_)))
    split_ifs with hi
    · exact (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ fun e => hj (split φ hφ i hi j (hU j hj) e)
    · exact by_contra fun e => hi (hU i e)
  · exact ⟨∅, by simp, fun φ hφ hU => by simp [ex φ hφ hU]⟩

lemma another_port (h : OnSurface ports G ls γ) {φ : Port (L ⊕ E) → ZMod 2} (hφ : ∀ v ∈ G, ∃ a, Turns φ a (ports v) a)
    {c : ℕ → ℕ} {cl : Port (L ⊕ E) → ℕ} (hcl : ∀ v ∈ G, ∀ d ∈ ports v, cl d = c v) {d}
    (hd : d ∈ allPorts (G.val.map ports)) (h1 : φ d ≠ φ (mate d)) (h2 : cl (mate d) ≠ cl d) :
    ∃ d' ∈ allPorts (G.val.map ports), d' ≠ d ∧ cl d' = cl d ∧ φ d' ≠ φ (mate d') ∧
      ¬ (mate d' ∈ allPorts (G.val.map ports) ∧ cl (mate d') = cl d') := by
  by_contra! no
  have two : ∀ a b : ZMod 2, a + b = 0 ↔ a = b := by decide
  let S := (G.biUnion fun v => (ports v).toFinset).filter fun x => cl x = cl d ∧ φ x ≠ φ (mate x)
  have mem (x) : x ∈ S ↔ x ∈ allPorts (G.val.map ports) ∧ cl x = cl d ∧ φ x ≠ φ (mate x) := by simp [S, mem_ports]
  have s0 : ∑ x ∈ S, (φ x + φ (mate x)) = 0 := by
    rw [sum_filter, sum_biUnion fun u hu v hv ne => disjoint_left.2 fun x a b =>
      ne (h.owner hu hv (List.mem_toFinset.1 a) (List.mem_toFinset.1 b))]
    refine sum_eq_zero fun v hv => ?_
    by_cases e : c v = cl d
    · obtain ⟨a, ha⟩ := hφ v hv
      refine Eq.trans ?_ ((turns_sum ha).trans ((two a a).2 rfl))
      rw [← List.sum_toFinset _ (h.nodup_ports hv)]
      exact sum_congr rfl fun x hx => ite_eq_left_iff.2 fun n =>
        ((two _ _).2 (by_contra fun ne => n ⟨(hcl v hv x (List.mem_toFinset.1 hx)).trans e, ne⟩)).symm
    · exact sum_eq_zero fun x hx => by simp [hcl v hv x (List.mem_toFinset.1 hx), e]
  have s1 : ∑ x ∈ S.erase d, (φ x + φ (mate x)) = 0 := by
    refine sum_involution (fun x _ => mate x) (fun x _ => (two _ _).2 (by simp [add_comm])) (fun x _ _ => mate_ne x)
      (fun x hx => ?_) fun x _ => mate_mate x
    simp only [mem_erase, mem, mate_mate] at hx ⊢
    obtain ⟨a, b⟩ := no x hx.2.1 hx.1 hx.2.2.1 hx.2.2.2
    exact ⟨fun e => h2 (by rw [← e, mate_mate, b]), a, b.trans hx.2.2.1, hx.2.2.2.symm⟩
  rw [← add_sum_erase _ _ ((mem d).2 ⟨hd, rfl, h1⟩), s1, add_zero, two] at s0
  exact h1 s0

noncomputable def ends (ports : ℕ → List (Port W)) (G : Finset ℕ) : (W → ZMod 2) →ₗ[ZMod 2] ℕ → ZMod 2 :=
  LinearMap.pi fun v => if v ∈ G then ∑ d ∈ (ports v).toFinset, LinearMap.proj d.1 else 0

lemma ends_apply (h : OnSurface ports G ls γ) (f : L ⊕ E → ZMod 2) {v : ℕ} (hv : v ∈ G) :
    ends ports G f v = ((ports v).map fun d => f d.1).sum := by
  simp only [ends, LinearMap.pi_apply, hv, ite_true, LinearMap.sum_apply, LinearMap.proj_apply]
  convert List.sum_toFinset _ (h.nodup_ports hv)

lemma ends_single (h : OnSurface ports G ls γ) {u v : ℕ} (hu : u ∈ G) (hv : v ∈ G) {d} (du : d ∈ ports u)
    (dv : mate d ∈ ports v) : ends ports G (Pi.single d.1 1) = Pi.single u 1 + Pi.single v 1 := by
  ext x
  by_cases hx : x ∈ G
  · have e (y : Port (L ⊕ E)) : (Pi.single d.1 1 : _ → ZMod 2) y.1 = (if y = d then 1 else 0) + if y = mate d then 1 else 0 := by
      obtain ⟨_, _ | _⟩ := y <;> obtain ⟨_, _ | _⟩ := d <;> simp [Pi.single_apply]
    have e1 : d ∈ ports x ↔ x = u := ⟨fun m => h.owner hx hu m du, fun e => e ▸ du⟩
    have e2 : mate d ∈ ports x ↔ x = v := ⟨fun m => h.owner hx hv m dv, fun e => e ▸ dv⟩
    rw [ends_apply h _ hx, ← List.sum_toFinset _ (h.nodup_ports hx), sum_congr rfl fun y _ => e y]
    simp [sum_add_distrib, e1, e2, Pi.single_apply]
  · simp [ends, hx, (ne_of_mem_of_not_mem hu hx).symm, (ne_of_mem_of_not_mem hv hx).symm]

theorem card_pairs_le {Γ : Cubic} (h : OnSurface ports Γ.G ls γ) (hw : IsEdgeNumberingWire ports Γ.G Γ.n) {c : ℕ → ℕ} (hc : Γ.Conn c)
    (T : Finset ℕ) (P : Finset (ℕ × ℕ)) (hP : ∀ p ∈ P, p.1 ∈ T ∧ p.2 ∈ T ∧ p.1 < p.2 ∧ 0 < Γ.link c p.1 p.2) :
    Finset.card P ≤ 3 * (#T + γ) := by
  obtain ⟨cl, hcl⟩ : ∃ cl : Port (L ⊕ E) → ℕ, ∀ v ∈ Γ.G, ∀ d ∈ ports v, cl d = c v := by
    choose! o o1 o2 using fun d => (mem_ports (G := Γ.G) (f := ports) (d := d)).1
    exact ⟨c ∘ o, fun v hv d hd => have m := mem_ports.2 ⟨v, hv, hd⟩; congrArg c (h.owner (o1 d m) hv (o2 d m) hd)⟩
  set A := allPorts (Γ.G.val.map ports)
  have same {x y : Port (L ⊕ E)} (e : x.1 = y.1) : x = y ∨ x = mate y := by
    obtain ⟨_, _ | _⟩ := x <;> obtain ⟨_, _ | _⟩ := y <;> simpa using e
  have self (f : ℕ → ZMod 2) : f + f = 0 := funext fun _ => CharTwo.add_self_eq_zero _
  let In (x : Port (L ⊕ E)) := x ∈ A ∧ mate x ∈ A ∧ cl (mate x) = cl x
  let Z := (Submodule.pi {w | ∃ x, ¬ In x ∧ x.1 = w} fun _ => ⊥).map (ends ports Γ.G)
  have path (v) (hv : v ∈ Γ.G) : Pi.single v 1 + Pi.single (c v) 1 ∈ Z := by
    refine (hc.spread (fun u => Pi.single u 1 + Pi.single (c v) 1 ∈ Z) (fun u hu j hj e => ?_) v hv).2 (by simp [self])
    obtain e | ⟨w, b, du, dv⟩ := hw.cases hu j
    · rw [e]
    replace du := List.mem_of_getElem? du
    have hn := Γ.mem u hu j hj
    have m1 : _ ∈ A := mem_ports.2 ⟨_, hu, du⟩
    have m2 : _ ∈ A := mem_ports.2 ⟨_, hn, dv⟩
    have : Pi.single u 1 + Pi.single (Γ.n u j) 1 ∈ Z := by
      refine ⟨_, ?_, ends_single h hu hn du dv⟩
      rintro _ ⟨x, hx, rfl⟩
      refine Pi.single_eq_of_ne (fun e' => hx ?_) _
      obtain rfl | rfl := same e' <;> simp [In, m1, m2, hcl _ hu _ du, hcl _ hn _ dv, e]
    rw [← Z.add_mem_iff_right this, add_add_add_comm, self, zero_add]
  have (p : P) : ∃ d f, d ∈ A ∧ mate d ∈ A ∧ cl d = p.1.1 ∧ cl (mate d) = p.1.2 ∧
      ends ports Γ.G f = Pi.single p.1.1 1 + Pi.single p.1.2 1 ∧ ∀ x, ¬ In x → f x.1 = if x.1 = d.1 then 1 else 0 := by
    obtain ⟨-, -, lt, pos⟩ := hP p p.2
    obtain ⟨u, hu, j, hj, e1, e2⟩ := (Γ.link_pos c).1 pos
    obtain e | ⟨w, b, du, dv⟩ := hw.cases hu j
    · rw [e] at e2; omega
    replace du := List.mem_of_getElem? du
    have hn := Γ.mem u hu j hj
    obtain ⟨f, hf, e⟩ := Z.add_mem (path _ hu) (path _ hn)
    refine ⟨(.inr w, b), Pi.single (.inr w) 1 + f, mem_ports.2 ⟨_, hu, du⟩, mem_ports.2 ⟨_, hn, dv⟩,
      (hcl _ hu _ du).trans e1, (hcl _ hn _ dv).trans e2, ?_, fun x hx => ?_⟩
    · rw [map_add, e, ends_single h hu hn du dv, e1, e2]
      linear_combination self (Pi.single u 1) + self (Pi.single (Γ.n u j) 1)
    · simp [show f x.1 = 0 from hf _ ⟨x, hx, rfl⟩, Pi.single_apply]
  choose d f d1 d2 c1 c2 f1 f2 using this
  have lt (p : P) : p.1.1 < p.1.2 := (hP p p.2).2.2.1
  have ext {p q : P} (a : p.1.1 = q.1.1) (b : p.1.2 = q.1.2) : p = q := Subtype.ext (Prod.ext a b)
  let Face (φ : Port (L ⊕ E) → ZMod 2) := (∀ v ∈ Γ.G, ∃ a, Turns φ a (ports v) a) ∧
    ∀ x ∈ A, φ x ≠ φ (mate x) → In x ∨ ∃ p, x.1 = (d p).1
  let side (s : P × Bool) := bif s.2 then d s.1 else mate (d s.1)
  obtain ⟨B, b1, b2⟩ := exists_small_spanning_set_boundary ((· ∘ side) '' {φ | Face φ}) (by
      rintro op _ ⟨φ, hφ, rfl⟩ _ ⟨ψ, hψ, rfl⟩
      refine ⟨fun x => op (φ x) (ψ x), ⟨fun v hv => ?_, fun x hx ne => ?_⟩, rfl⟩
      · exact ⟨_, turns_op op (hφ.1 v hv).choose_spec (hψ.1 v hv).choose_spec⟩
      · by_cases e : φ x = φ (mate x)
        exacts [hψ.2 x hx fun e' => ne (congrArg₂ op e e'), hφ.2 x hx e])
    (AddMonoidHom.mk' (fun φ (p : P) => φ (p, true) + φ (p, false)) fun _ _ => funext fun _ => add_add_add_comm ..) (by
      rintro _ ⟨φ, hφ, rfl⟩ ne
      obtain ⟨p, hp⟩ := Function.ne_iff.1 ne
      replace hp : φ (d p) ≠ φ (mate (d p)) := fun e => hp (CharTwo.add_eq_zero.2 e)
      have other (x) (hx : x = d p ∨ x = mate (d p)) :
          ∃ q, φ (d q) ≠ φ (mate (d q)) ∧ p ≠ q ∧ (cl x = q.1.1 ∨ cl x = q.1.2) := by
        have a1 := c1 p; have a2 := c2 p; have a3 := lt p
        obtain ⟨y, hy, y1, y2, y3, y4⟩ := another_port h hφ.1 hcl (d := x) (by obtain rfl | rfl := hx; exacts [d1 p, d2 p])
          (by obtain rfl | rfl := hx; exacts [hp, by simpa using hp.symm])
          (by obtain rfl | rfl := hx <;> (try rw [mate_mate]) <;> omega)
        obtain ⟨q, hq⟩ := (hφ.2 y hy y3).resolve_left fun i => y4 i.2
        replace hq := same hq
        refine ⟨q, by obtain rfl | rfl := hq; exacts [y3, by simpa using y3.symm], ?_, ?_⟩
        · rintro rfl; clear * - hx hq y1 y2 a1 a2 a3; grind
        · rw [← y2]; obtain rfl | rfl := hq; exacts [.inl (c1 q), .inr (c2 q)]
      obtain ⟨q, q1, q2, q3⟩ := other _ (.inl rfl)
      obtain ⟨r, r1, r2, r3⟩ := other _ (.inr rfl)
      have mem (q) (hq : φ (d q) ≠ φ (mate (d q))) : q ∈ image Prod.fst {i | (φ ∘ side) i ≠ 0} := by
        by_cases e : φ (d q) = 0
        · exact mem_image.2 ⟨(q, false), mem_filter.2 ⟨mem_univ _, fun e' => hq (e.trans e'.symm)⟩, rfl⟩
        · exact mem_image.2 ⟨(q, true), mem_filter.2 ⟨mem_univ _, e⟩, rfl⟩
      refine le_trans (two_lt_card.2 ⟨p, mem p hp, q, mem q q1, r, mem r r1, q2, r2, ?_⟩) card_image_le
      rintro rfl
      rw [c1] at q3; rw [c2] at r3
      have := lt p; have := lt q
      exact q2 (ext (by omega) (by omega))) univ
  obtain ⟨Λ, hΛ⟩ := h.handles
  let F := Fintype.linearCombination (ZMod 2) f
  let Ψ := (LinearMap.funLeft (ZMod 2) (ZMod 2) (Subtype.val : T → ℕ) ∘ₗ ends ports Γ.G ∘ₗ F).prod (Λ ∘ₗ F)
  have hF (x y) (hy : ¬ In y) : F x y.1 = ∑ p, if y.1 = (d p).1 then x p else 0 := by
    simp [F, Fintype.linearCombination_apply, f2 _ y hy]
  have supp (x y) (hy : F x (y : Port (L ⊕ E)).1 ≠ 0) : In y ∨ ∃ p, y.1 = (d p).1 := by
    by_contra! no; exact hy (by simp [hF x y no.1, no.2])
  have key : LinearMap.ker Ψ ≤ Submodule.span (ZMod 2) B := fun x hx => by
    obtain ⟨k1, k2⟩ := Prod.ext_iff.1 (LinearMap.mem_ker.1 hx)
    obtain ⟨φ, φ1, φ2⟩ := hΛ (F x) ⟨Multiset.forall_mem_map_iff.2 fun v hv => by
        rw [← ends_apply h _ hv]
        by_cases hT : v ∈ T
        · exact congrFun k1 ⟨v, hT⟩
        simp only [F, Fintype.linearCombination_apply, map_sum, map_smul, f1, Finset.sum_apply]
        exact sum_eq_zero fun p _ => by
          simp [(ne_of_mem_of_not_mem (hP p p.2).1 hT).symm, (ne_of_mem_of_not_mem (hP p p.2).2.1 hT).symm],
      fun y hy => by_contra fun ne => hy (by
        obtain i | ⟨p, e⟩ := supp x y ne
        · exact i.1
        · obtain rfl | rfl := same e; exacts [d1 p, d2 p])⟩ k2
    convert b2 _ ⟨φ, ⟨fun v hv => φ2 _ (Multiset.mem_map_of_mem _ hv),
      fun y hy ne => supp x y fun e => ne (CharTwo.add_eq_zero.1 (φ1 y hy ▸ e))⟩, rfl⟩ fun _ _ => mem_univ _ using 1
    ext p
    refine Eq.trans (b := F x (d p).1) ?_ (φ1 _ (d1 p))
    rw [hF x _ fun i => (lt p).ne' (by rw [← c1, ← c2, i.2.2]), Fintype.sum_eq_single p, ite_eq_left rfl]
    refine fun q ne => ite_eq_right fun e => ?_
    have a1 := c1 p; have a2 := c2 p; have := lt p; have := lt q
    obtain e | e := same e <;> simp only [e, mate_mate, c1 q, c2 q] at a1 a2
    exacts [ne (ext a1 a2), by omega]
  have n1 : _ ≤ #B := (Submodule.finrank_mono key).trans (finrank_span_finset_le_card B)
  have n2 := Ψ.finrank_range_add_finrank_ker
  have n3 := (LinearMap.range Ψ).finrank_le
  simp only [finrank_prod, finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_fin, card_univ, Fintype.card_prod,
    Fintype.card_bool] at n2 n3 b1
  omega

theorem sparse {Γ : Cubic} (h : OnSurface ports Γ.G ls γ) (hw : IsEdgeNumberingWire ports Γ.G Γ.n) (c : ℕ → ℕ) (hc : Γ.Conn c) :
    Γ.Sparse c γ := fun T => by
  have := card_pairs_le h hw hc T {p ∈ T ×ˢ T | p.1 < p.2 ∧ 0 < Γ.link c p.1 p.2} (by grind)
  let F (A B : ℕ) := if A < B ∧ 0 < Γ.link c A B then 1 else 0
  rw [card_filter, sum_product' _ _ F] at this
  calc _ ≤ ∑ A ∈ T, ∑ B ∈ T, (F A B + F B A) :=
        sum_le_sum fun A _ => sum_le_sum fun B _ => by simp only [F, Γ.link_comm c B A]; split_ifs <;> omega
    _ ≤ _ := by simp only [sum_add_distrib]; rw [sum_comm (f := fun A B => F B A)]; omega

end GaussianFoundations.Seed.Division
end

-- PlanarCrossing/Division/Main.lean
section
open Finset Classical

namespace GaussianFoundations.Seed.Division

section Map

variable {W W' : Type} (ι : W → W') {N : Net W}

lemma allPorts_map : allPorts (N.map (List.map (Prod.map ι id))) = (allPorts N).map (Prod.map ι id) := by
  simp [allPorts, Multiset.bind_map, Multiset.map_bind]

lemma paired_map (h : Paired N) : Paired (N.map (List.map (Prod.map ι id))) := by
  rw [Paired, allPorts_map]
  conv_rhs => rw [← h]
  simp only [Multiset.map_map]; rfl

lemma linked_map (h : Linked N) : Linked (N.map (List.map (Prod.map ι id))) := by
  refine ⟨Multiset.forall_mem_map_iff.2 fun v hv => by simpa using h.ne v hv, fun c hc => ?_⟩
  simp only [allPorts_map, Multiset.forall_mem_map_iff, List.forall_mem_map] at hc ⊢
  exact h.spread (c ∘ ι) hc

lemma loose_map_le : (loose (N.map (List.map (Prod.map ι id)))).card ≤ (loose N).card := by
  rw [loose, allPorts_map, Multiset.filter_map, Multiset.card_map]
  exact Multiset.card_le_card (Multiset.monotone_filter_right _ fun d hd m => hd (Multiset.mem_map_of_mem (Prod.map ι id) m))

lemma countP_ports (ports : ℕ → List (Port W)) (S : Finset ℕ) (P : Port W → Prop) [DecidablePred P] :
    ((allPorts (S.val.map ports)).filter P).card = ∑ v ∈ S, (ports v).countP (P ·) := by
  induction S using Finset.cons_induction with
  | empty => rfl
  | cons a S _ ih => rw [sum_cons, ← ih, cons_val]; simp [List.countP_eq_length_filter]

lemma countP_le_add {α : Type} (P Q : α → Bool) (l : List α) (F : ℕ → ℕ)
    (h : ∀ j d, l[j]? = some d → P d → Q d ∨ 0 < F j) : l.countP P ≤ l.countP Q + ∑ j ∈ range l.length, F j := by
  induction l generalizing F with
  | nil => simp
  | cons a l ih =>
    have h1 := ih (F <| · + 1) fun j => h (j + 1)
    have h2 := h 0 a rfl
    simp only [List.countP_cons, List.length_cons, sum_range_succ']; clear h ih; grind

end Map

theorem piecesClaim : PiecesClaim := by
  intro L E p ports G ls γ hs hG
  obtain ⟨n, hw⟩ := hs.exists_isEdgeNumberingWire
  obtain ⟨Γ, rfl, rfl⟩ : ∃ Γ : Cubic, Γ.G = G ∧ Γ.n = n := ⟨⟨G, n, hw.mem, hw.symm⟩, rfl, rfl⟩
  obtain ⟨r, ht⟩ := Cubic.exists_true hG (sparse hs hw)
  obtain ⟨f, h, hr⟩ := exists_labels hG ht.lt
  choose! o o1 o2 using fun d => (mem_ports (G := Γ.G) (f := ports) (d := d)).1
  have own {v d} (hv : v ∈ Γ.G) (hd : d ∈ ports v) : o d = v :=
    have m := mem_ports.2 ⟨v, hv, hd⟩; hs.owner (o1 d m) hv (o2 d m) hd
  let ι : L ⊕ E → L ⊕ E × ℕ × ℕ :=
    Sum.map id fun e => (e, fld p.hb (f (o (.inr e, true))) 3, fld p.hb (f (o (.inr e, false))) 3)
  have net {S : Finset ℕ} (hS : S ⊆ Γ.G) :
      (S.val.map f).map (p.labelledPorts ports) = (S.val.map ports).map (List.map (Prod.map ι id)) := by
    simp only [Multiset.map_map]
    refine Multiset.map_congr rfl fun v hv => List.ext_getElem? fun j => ?_
    replace hv := hS hv
    simp only [Function.comp, Par.labelledPorts, h.vert v hv, List.getElem?_mapIdx, List.getElem?_map]
    rcases he : (ports v)[j]? with _ | ⟨l | e, b⟩
    · rfl
    · rfl
    have hj := hs.lt hv he
    have e1 := own hv (List.mem_of_getElem? he)
    have e2 := own (Γ.mem v hv j hj) (hw.edge v hv j _ _ he)
    cases b <;> simp only [Bool.not_true, Bool.not_false] at e2 <;> simp [ι, e1, e2, h.nb v hv j hj]
  refine ⟨pieces p Γ r f, fun H => ⟨fun ⟨a, b, c⟩ => h.only hs hw ht.toSolves hr a b c, ?_⟩,
    forall_mem_image.2 fun A _ => ⟨card_image_le.trans (ht.card_le A), fun ne => ?_⟩, ?_⟩
  · rintro rfl
    rw [h.bind_pieces, net subset_rfl]
    refine ⟨h.passes hw ht hr, ?_, ?_⟩
    · rw [Multiset.map_map]; exact (Multiset.map_congr rfl h.vert).trans (Multiset.map_id' _)
    · convert paired_map ι hs.paired using 1
      rw [Multiset.map_cons]; congr 1; simp [outerVertex, ι]
  · rw [h.val, net (filter_subset _ _)]
    refine linked_map ι ⟨Multiset.forall_mem_map_iff.2 fun v hv => ne v (mem_filter.1 hv).1, fun c hc d hd d' hd' cd => ?_⟩
    replace hc (v) (hv : v ∈ Γ.G) (e : r v p.s = A) := hc _ (Multiset.mem_map_of_mem _ (mem_filter.2 ⟨hv, e⟩))
    have := ht.conn.spread (fun v => r v p.s = A → ∀ d ∈ ports v, c d.1) fun v hv j hj e => by
      obtain e' | ⟨w, b, d1, d2⟩ := hw.cases hv j
      · rw [e']
      replace d1 := List.mem_of_getElem? d1
      exact ⟨fun a e' d hd => hc _ (Γ.mem v hv j hj) e' _ d2 _ hd (a (e.symm.trans e') (_, b) d1),
        fun a e' d hd => hc _ hv e' _ d1 _ hd (a (e.trans e') (_, !b) d2)⟩
    obtain ⟨u, hu, du⟩ := mem_ports.1 hd
    obtain ⟨v, hv, dv⟩ := mem_ports.1 hd'
    rw [mem_filter] at hu hv
    have a := (this u hu.1).1 fun e x hx => hc u hu.1 e _ du _ hx cd
    exact (this v hv.1).2 (by rw [hv.2]; rwa [hu.2] at a) hv.2 _ dv
  have legs : ∑ v ∈ Γ.G, (ports v).countP (fun d => decide d.1.isLeft) ≤ ls.length := by
    rw [← countP_ports, ← List.length_map (fun l => ((.inl l, true) : Port (L ⊕ E))), ← Multiset.coe_card]
    refine Multiset.card_le_card ((Multiset.le_iff_subset (hs.nodup.filter _)).2 fun d hd => ?_)
    have no (l) : (.inl l, false) ∉ allPorts (Γ.G.val.map ports) := fun m =>
      have ⟨v, hv, m⟩ := mem_ports.1 m; hs.legs v hv l m
    obtain ⟨m, e⟩ := Multiset.mem_filter.1 hd
    obtain ⟨l | _, _ | _⟩ := d
    · exact (no l m).elim
    · simpa [no, outerVertex] using mate_mem hs.paired (d := (.inl l, true)) (by simp [m])
    all_goals cases e
  suffices le : ∑ X ∈ pieces p Γ r f, (loose (X.val.map (p.labelledPorts ports))).card ≤ ls.length + Γ.cut (r · p.s) by
    linarith [Nat.mul_le_mul_left (2 ^ p.k) le, ht.cut_le]
  refine le_trans ?_ (Nat.add_le_add_right legs _)
  rw [h.sum_pieces, Cubic.cut, ← sum_add_distrib,
    ← sum_fiberwise_of_maps_to (s := Γ.G) fun v hv => mem_image_of_mem (r · p.s) hv]
  refine sum_le_sum fun A _ => ?_
  rw [h.val, net (filter_subset _ _)]
  refine (loose_map_le ι).trans ?_
  rw [loose, @countP_ports]
  refine sum_le_sum fun v m => ?_
  obtain ⟨hv, rfl⟩ := mem_filter.1 m
  refine (countP_le_add _ _ _ _ ?_).trans (Nat.add_le_add_left (sum_le_sum_of_subset (range_mono (hs.deg v hv))) _)
  rintro j ⟨l | e, b⟩ he no
  · simp
  rw [@decide_eq_true_eq] at no
  refine .inr (Nat.pos_of_ne_zero fun z => no (mem_ports.2 ⟨_, mem_filter.2 ⟨Γ.mem v hv j (hs.lt hv he), ?_⟩,
    hw.edge v hv j _ _ he⟩))
  simpa using z

lemma rename_labelledPorts {L E : Type} (p : Par) (ports : ℕ → List (Port (L ⊕ E))) (y : ℕ) :
    rename Prod.fst (p.labelledPorts ports y) = ports (p.vert y) := by
  refine List.ext_getElem? fun j => ?_
  simp only [rename, Par.labelledPorts, List.getElem?_mapIdx, List.getElem?_map]
  rcases (ports (p.vert y))[j]? with _ | ⟨l | e, b⟩ <;> rfl

lemma exists_subsets (Q : ℕ) {n m : ℕ} (h : n ≤ m) (hm : 0 < m) :
    ∃ All : Finset (Finset ℕ), #All ≤ (Q + 1) * m ^ Q ∧ ∀ X, X ∈ All ↔ #X ≤ Q ∧ ∀ y ∈ X, y < n := by
  refine ⟨(range (Q + 1)).biUnion (powersetCard · (range n)), ?_, by simp [subset_iff, Nat.lt_succ_iff]⟩
  refine (card_biUnion_le_card_mul _ _ (m ^ Q) fun i hi => ?_).trans (by rw [card_range])
  rw [card_powersetCard, card_range]
  exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left h _).trans (Nat.pow_le_pow_right hm (mem_range_succ_iff.1 hi)))

theorem divisionClaim : DivisionClaim := by
  intro g
  obtain ⟨Q, hQ⟩ : ∃ Q, ∀ a, (Par.mk (g + 1) a).Q = Q := ⟨2 ^ (69 * (g + 1 + 2)), fun _ => by rw [Par.Q]⟩
  obtain ⟨C, hC⟩ : ∃ C, ∀ a, 1 ≤ a → (Par.mk (g + 1) (a + 1)).hb * 5 ≤ a * C :=
    ⟨(Par.mk (g + 1) 2).hb * 5, fun a ha => by
      simp only [Par.hb, Par.d, Par.s, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by nlinarith))⟩
  refine ⟨Q + C * Q, fun E N deg => ?_⟩
  obtain ⟨p, hk, rfl, ha, hb⟩ : ∃ p : Par, p.k = g + 1 ∧ p.Q = Q ∧ #N ≤ 2 ^ p.a ∧ 2 ^ (p.hb * 5) ≤ (#N + 2) ^ C := by
    refine ⟨⟨g + 1, Nat.log 2 (#N + 2) + 1⟩, rfl, hQ _, le_self_add.trans (Nat.lt_pow_succ_log_self one_lt_two _).le, ?_⟩
    refine (Nat.pow_le_pow_right two_pos (hC _ (Nat.log_pos one_lt_two (by omega)))).trans ?_
    rw [pow_mul]; exact Nat.pow_le_pow_left (Nat.pow_log_le_self _ (by omega)) _
  obtain ⟨ports, idx, i1, i2⟩ : ∃ (ports : ℕ → List (Port (ℕ ⊕ E))) (idx : _ → ℕ),
      (∀ i < #N, ports i ∈ N ∧ idx (ports i) = i) ∧ ∀ v ∈ N, idx v < #N ∧ ports (idx v) = v :=
    ⟨fun i => if h : i < #N then N.equivFin.symm ⟨i, h⟩ else [], fun v => if h : v ∈ N then N.equivFin ⟨v, h⟩ else 0,
      fun i h => by simp [h], fun v h => by simp [h]⟩
  let net (X : Finset ℕ) := X.val.map (p.labelledPorts ports)
  obtain ⟨All, count, mem⟩ := exists_subsets p.Q hb (by positivity)
  let Ok := All.filter fun X => p.Passes ports X ∧ Linked (net X) ∧ ∀ y ∈ X, p.vert y < #N
  refine ⟨ℕ × ℕ, Ok.image net, card_image_le.trans ((card_filter_le _ _).trans ?_), forall_mem_image.2 fun X hX => ?_,
    fun ls G disc sub => ?_⟩
  · rw [pow_add, pow_mul]
    have (n : ℕ) : n + 1 ≤ (#N + 2) ^ n := Nat.lt_pow_self (by omega)
    exact count.trans (Nat.mul_le_mul_right _ (this p.Q))
  · obtain ⟨a, b, c, d⟩ := mem_filter.1 hX
    exact ⟨by simpa [net] using b.nonempty.ne_empty, le_add_right (by simpa [net] using ((mem X).1 a).1), c,
      Multiset.forall_mem_map_iff.2 fun y hy => rename_labelledPorts p ports y ▸ (i1 _ (d y hy)).1⟩
  have back : (G.map idx).map ports = G := by
    rw [Multiset.map_map]; exact (Multiset.map_congr rfl fun v hv => (i2 v (sub v hv)).2).trans (Multiset.map_id' _)
  have nd : G.Nodup := Multiset.nodup_iff_ne_cons_cons.2 fun v G' e => by
    obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil v (disc.linked.ne v (by simp [e]))
    have := disc.nodup
    rw [e, allPorts_cons, Multiset.nodup_add] at this
    exact Multiset.disjoint_left.1 this.2.2 (Multiset.mem_coe.2 hd) (by simp [hd])
  obtain ⟨V, hV⟩ : ∃ V : Finset ℕ, G.map idx = V.val := ⟨⟨G.map idx, .of_map ports (back.symm ▸ nd)⟩, rfl⟩
  rw [hV] at back
  have inG (v) (hv : v ∈ V) : ports v ∈ G := back ▸ Multiset.mem_map_of_mem _ hv
  have lt : ∀ v ∈ V.val, v < #N := hV ▸ Multiset.forall_mem_map_iff.2 fun v hv => (i2 v (sub v hv)).1
  have surf : OnSurface ports V ls 0 := by
    refine ⟨fun v hv => deg _ (sub _ (inG v hv)), fun v hv l m => disc.legs l (mem_allPorts.2 ⟨_, inG v hv, m⟩),
      back.symm ▸ disc.nodup, back.symm ▸ disc.paired, 0, ?_⟩
    rw [back]
    intro f hf _
    obtain ⟨φ, a, b⟩ := disc.plane f ⟨Multiset.forall_mem_cons.2 ⟨List.sum_eq_zero (by
      simp only [outerVertex, List.forall_mem_map]; exact fun l _ => hf.supp _ (disc.legs l)), hf.even⟩,
      fun d hd => hf.supp d fun m => hd (by simp [m])⟩
    exact ⟨φ, fun d m => a d (by simp [m]), fun v m => b v (by simp [m])⟩
  obtain ⟨H₀, only, small, cut⟩ := piecesClaim _ _ p ports V ls 0 surf fun v hv => (lt v hv).trans_le ha
  have join (H : Multiset (Finset ℕ)) : (H.map net).join = (H.bind Finset.val).map (p.labelledPorts ports) :=
    (Multiset.map_bind ..).symm
  have erase (Y : Multiset ℕ) : (Y.map (p.labelledPorts ports)).map (rename Prod.fst) = (Y.map p.vert).map ports := by
    simp [rename_labelledPorts]
  refine ⟨H₀.val.map net, ?_, fun H => ⟨fun ⟨a, b, c⟩ => ?_, ?_⟩⟩
  · rw [Multiset.map_map, ← back, Multiset.card_map]
    change g * ∑ X ∈ H₀, (loose (X.val.map (p.labelledPorts ports))).card ≤ #V + _
    generalize ∑ X ∈ H₀, (loose (X.val.map (p.labelledPorts ports))).card = x at cut
    rw [hk, pow_succ] at cut
    obtain le | le := le_total x ls.length
    · nlinarith
    · obtain ⟨y, rfl⟩ := exists_add_of_le le
      linarith [Nat.mul_le_mul_right y (Nat.lt_two_pow_self (n := g)).le]
  · choose! X X1 X2 using fun q hq => mem_image.1 (a q hq)
    have e : (H.map X).map net = H := by
      rw [Multiset.map_map]; exact (Multiset.map_congr rfl X2).trans (Multiset.map_id' _)
    rw [← e, join] at b c
    rw [← (only (H.map X)).1 ⟨Multiset.forall_mem_map_iff.2 fun q hq => (mem_filter.1 (X1 q hq)).2.1, ?_, c⟩, e]
    rw [← hV, ← b, erase]; simp only [Multiset.map_map]
    refine Multiset.map_congr rfl fun y hy => (i1 _ ?_).2.symm
    rw [Multiset.bind_map] at hy
    obtain ⟨q, hq, hy⟩ := Multiset.mem_bind.1 hy
    exact (mem_filter.1 (X1 q hq)).2.2.2 y hy
  · rintro rfl
    obtain ⟨a, b, c⟩ := (only _).2 rfl
    rw [join, erase, b]
    refine ⟨Multiset.forall_mem_map_iff.2 fun X hX => mem_image_of_mem _ (mem_filter.2 ?_), back, c⟩
    exact ⟨(mem X).2 ⟨(small X hX).1, (a X hX).lt⟩, a X hX, (small X hX).2 fun v hv => disc.linked.ne _ (inG v hv),
      fun y hy => lt _ (b ▸ Multiset.mem_map_of_mem _ (Multiset.mem_bind.2 ⟨X, hX, hy⟩))⟩

end GaussianFoundations.Seed.Division
end

-- CurveSquare/Smoothing/ImposingZeros.lean
section
noncomputable section
namespace GaussianFoundations.Rules
open Lin.Sub Sheaf Places Filter Topology MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] {ι : Type} [Finite ι] {A X Y : L.Sub ι} {F G : L.Sheaf ι}
  {J : ℕ → L.Place → ℝ} {K : L.Place → ℝ} {b c ε : ℝ}

def lenOver (J : L.Place → ℝ) (F : L.Sheaf ι) (A : L.Sub ι) : ℝ := lenMod J (F ⊔ sheaf A) - lenMod J (sheaf A)

def Scattered (J : ℕ → L.Place → ℝ) : Prop := Pairwise fun i j => ∀ᵐ v, J i v = 0 ∨ J j v = 0

def HasManyDisjointDivisors (P : Class (Core.lin L)) : Prop :=
  ∀ c > 0, ∃ J, Scattered J ∧ ∀ i, ∫ v, J i v = c ∧ ∃ I, (∀ n, P (I n)) ∧ TendsTo I (J i)

theorem lenOver_nonneg (i : Integrable K) (F : L.Sheaf ι) (A) : 0 ≤ lenOver K F A := sub_nonneg.2 (lenMod_mono i le_sup_right)
theorem lenOver_mono (i : Integrable K) (l : F ≤ G) (A) : lenOver K F A ≤ lenOver K G A := sub_le_sub_right (lenMod_mono i (sup_le_sup_right l _)) _

theorem lenOver_sup_le (i : Integrable K) (F G : L.Sheaf ι) (A) : lenOver K (F ⊔ G) A ≤ lenOver K F A + lenMod K G := by
  rw [lenOver, lenOver, sup_right_comm]; linarith [lenMod_sup_le i (F ⊔ sheaf A) G]

theorem lenOver_triangle (i : Integrable K) (F : L.Sheaf ι) (X Y) : lenOver K F Y ≤ lenOver K F X + lenOver K (sheaf X) Y := by
  unfold lenOver
  linarith [lenMod_sup_sub_le i (le_sup_right : sheaf X ≤ F ⊔ _) (sheaf Y), lenMod_mono i (by order : F ⊔ sheaf Y ≤ F ⊔ sheaf X ⊔ sheaf Y)]

theorem lenMod_sum (d : Scattered J) (i : ∀ j, Integrable (J j)) (s : Finset ℕ) (F : L.Sheaf ι) :
    lenMod (∑ j ∈ s, J j) F = ∑ j ∈ s, lenMod (J j) F := by
  refine (integral_congr_ae ?_).trans (integral_finsetSum s fun j _ => integrable_lenTo F (i j))
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 fun j => ae_all_iff.2 (@d i j)] with v h
  rw [Finset.sum_apply]
  by_cases! z : ∀ j ∈ s, J j v = 0
  · simp +contextual [z]
  obtain ⟨j, m, n⟩ := z
  have z i (_ : i ∈ s) e := (h i j e).resolve_right n
  rw [s.sum_eq_single_of_mem j m z, s.sum_eq_single_of_mem j m fun i m e => by simp [z i m e]]

theorem sum_lenOver_le (d : Scattered J) (i : ∀ j, Integrable (J j)) (p : ∀ j, 0 ≤ᵐ[volume] J j) (s : Finset ℕ) (F : L.Sheaf ι) (A) :
    ∑ j ∈ s, (lenOver (J j) (sheaf (sat F)) A - lenOver (J j) F A) ≤ height F - ht (sat F) := by
  simp only [lenOver, Finset.sum_sub_distrib, ← lenMod_sum d i]
  have i := integrable_finsetSum' s fun j _ => i j
  have p : 0 ≤ᵐ[volume] ∑ j ∈ s, J j := (ae_all_iff.2 p).mono fun v h => by simpa using s.sum_nonneg fun j _ => h j
  linarith [lenMod_sup_sub_le i (le_sheaf_sat F) (sheaf A), lenMod_sheaf p (isBundle_sat F), ht_add_le_height i F]

theorem sum_integral_mul_excess_le_height (d : Scattered J) (i : ∀ j, Integrable (J j)) (p : ∀ j, 0 ≤ᵐ[volume] J j) (s : Finset ℕ) (F) (a : Bdl A) :
    ∑ j ∈ s, ((∫ v, J j v) * exc (sat F) A - lenOver (J j) F A) ≤ height F + ht A := by
  refine le_trans (le_of_eq (s.sum_congr rfl fun j _ => ?_)) ((sum_lenOver_le d i p s (F ⊔ sheaf A) ⊥).trans ?_)
  · simp [lenOver, lenMod_sheaf (p j), a, Bdl.sup (isBundle_sat F) a, exc]; ring
  · linarith [height_sup_le F (sheaf A), height_sheaf a, ht_nonneg (isBundle_sat (F ⊔ sheaf A))]

theorem lenOver_le_add (i : Integrable K) (p : 0 ≤ᵐ[volume] K) (x : Bdl X) (y : Bdl Y) (a : Bdl A) :
    lenOver K (sheaf X) A ≤ lenOver K (sheaf Y) A + (∫ v, K v) * exc X Y := by
  have := lenMod_map_sheaf_le i p (.fst + .snd) (Bdl.prod x a) (Bdl.prod y a)
  rw [sheaf_prod x a, sheaf_prod y a, ← Lin.Sub.sup_eq_map, ← Lin.Sub.sup_eq_map, excess_prod₂, excess_self₃] at this
  unfold lenOver; linarith

theorem HasManyDisjointDivisors.collect {P : Class (Core.lin L)} {A : L.Sub Unit} (h : HasManyDisjointDivisors P) (a : Bdl A) (b : ℝ) (hε : 0 < ε) :
    ∃ I : L.Sheaf Unit, P I ∧ 1 - ε ≤ rk (sat I) ∧ height I ≤ |b| + ε ∧ ∀ g w, H0 ⊥ (sheaf A ⊔ move g I) w ≤ hp b A w + ε := by
  obtain rfl | hb := eq_or_ne b 0
  · refine ⟨⊤, by simp, by simpa using hε.le, by simpa using hε.le, fun g w => H0_le bot_le fun G _ _ => ?_⟩
    have := le_hp (isBundle_sat G) 0 A w
    simp at this ⊢; linarith [ht_sat_le G]
  obtain ⟨n, hn, k⟩ := (inside ⊤).width_steps_sum_le A (abs_pos.2 hb) (half_pos hε)
  have hc : 0 < |b| / n := by positivity
  have nc : n * (|b| / n) = |b| := by field_simp
  generalize |b| / n = c at *
  obtain ⟨J, d, h⟩ := h c hc
  choose deg I m t using h
  have int j := (t j).integrable; have pos j := (t j).nonneg
  have lip j {X Y : L.Sub Unit} (x : Bdl X) (y : Bdl Y) := deg j ▸ lenOver_le_add (int j) (pos j) x y a
  obtain ⟨p, p0, plip, e⟩ : ∃ p : ℕ → L.Sub Unit → ℝ, (∀ j X, 0 ≤ p j X) ∧ (∀ j X Y, p j X ≤ p j Y + c * exc X Y) ∧
      ∀ X, Bdl X → ∀ j, p j X = lenOver (J j) (sheaf X) A := by
    have : Nonempty {Y : L.Sub Unit // Bdl Y} := ⟨⊥, by simp⟩
    let f j X (Y : {Y : L.Sub Unit // Bdl Y}) := lenOver (J j) (sheaf Y.1) A + c * exc X Y.1
    have f0 j X Y : 0 ≤ f j X Y := add_nonneg (lenOver_nonneg (int j) ..) (mul_nonneg hc.le (by simp))
    have le j X Y : iInf (f j X) ≤ f j X Y := ciInf_le ⟨0, Set.forall_mem_range.2 (f0 j X)⟩ Y
    exact ⟨fun j X => iInf (f j X), fun j X => le_ciInf (f0 j X), fun j X X' => sub_le_iff_le_add.1 (le_ciInf fun Y => by
      have := le j X Y; dsimp only [f] at this ⊢; nlinarith [excess_triangle₄ X X' Y.1]),
      fun X x j => le_antisymm (by simpa [f] using le j X ⟨X, x⟩) (le_ciInf fun Y => lip j x Y.2)⟩
  obtain ⟨s, rfl, main⟩ := k p p0 plip (fun X ⟨x, _⟩ => by
    have : Summable fun j => c * exc X A - lenOver (J j) (sheaf X) A := summable_of_sum_le (c := ht X + ht A)
      (fun j => by simpa [lenOver, add_comm] using lip j x a) fun s => by simpa [deg, x] using sum_integral_mul_excess_le_height d int pos s (sheaf X) a
    simpa [e X x] using this.tendsto_atTop_zero.const_sub (c * exc X A)) fun s X Y ⟨x, _⟩ ⟨y, _⟩ => by
    have := sum_lenOver_le d int pos s (sheaf X ⊔ sheaf Y) A
    rw [Hom.map_sup, sat_sheaf x, sat_sheaf y, height_sheaf_sup x y] at this
    refine le_trans (s.sum_le_sum fun j _ => ?_) (this.trans (by dsimp only [inside]; linarith))
    have := lenMod_sup_add_inf (int j) (sheaf X ⊔ sheaf A) (sheaf Y ⊔ sheaf A)
    rw [← sup_sup_distrib_right] at this
    simp only [e _ x, e _ y, e _ (Bdl.sup x y), e _ (Bdl.inf x y), sheaf_inf x y, lenOver]
    linarith [lenMod_mono (int j) (by order : sheaf X ⊓ sheaf Y ⊔ sheaf A ≤ (sheaf X ⊔ sheaf A) ⊓ (sheaf Y ⊔ sheaf A))]
  obtain ⟨n, h₁, h₂, h₃⟩ := (((tendsto_finsetSum s fun j _ => (t j).cork).eventually_le_const (u := ε) (by simpa)).and <|
    ((tendsto_finsetSum s fun j _ => (t j).height).eventually_le_const (u := |b| + ε) (by simpa [deg, nc])).and <|
    (tendsto_finsetSum s fun j _ => (t j).lenMod).eventually_le_const (u := ε / 2) (by simpa)).exists
  refine ⟨s.inf (I · n), P.finsetInf fun _ _ => m .., ?_, (height_finsetInf_le ..).trans h₂, fun g w => H0_le bot_le fun G _ l => ?_⟩
  · refine (sub_le_sub_left h₁ 1).trans ?_
    clear * -
    induction s using Finset.cons_induction with
    | empty => simp
    | cons j s _ h =>
      rw [Finset.sum_cons, Finset.inf_cons, Hom.map_inf, sheafCorank, Nat.card_unique, Nat.cast_one]
      linarith [rk_sup_add_inf (sat (I j n)) (sat (s.inf (I · n))), rk_le_one (sat (I j n) ⊔ sat (s.inf (I · n)))]
  have h₄ : ∑ j ∈ s, lenOver (J j) G A ≤ ε / 2 := (s.sum_le_sum fun j m => ((lenOver_mono (int j) l A).trans (lenOver_sup_le (int j) ..)).trans
    (by rw [lenMod_move]; simpa [lenOver] using lenMod_mono (int j) (Finset.inf_le (f := (I · n)) m))).trans h₃
  have h₅ := sum_lenOver_le d int pos s G A
  have h₆ : -ht (sat G) - _ + _ ≤ _ := main w (sat G) ⟨isBundle_sat G, le_top⟩
  rw [show ((inside ⊤).price A |b|).H w = hp b A w by simp only [hp, Super.price, abs_abs]] at h₆
  simp only [e _ (isBundle_sat G), Finset.sum_sub_distrib, height_bot, Lax.map_bot, rk_bot] at h₅ h₆ ⊢; linarith

end GaussianFoundations.Rules
end
end

