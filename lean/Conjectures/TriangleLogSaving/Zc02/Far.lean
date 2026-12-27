import Conjectures.TriangleLogSaving.Zc02.FarPack
import Conjectures.TriangleLogSaving.Zc02.Projection

/- Adapted from allezgavin's earlier ZC01 work (Codex, GPT-6.3 Astra). -/

open Finset
open scoped Classical
noncomputable section
namespace ZDensityWindow

private theorem wave_unit (x t : ℝ) : ‖wave x t‖ = 1 := by
  exact Complex.norm_exp_I_mul_ofReal _

private theorem wave_lower (x t : ℝ) (h : |x * t| ≤ 1/2) :
    |x * t| / 2 ≤ ‖wave x t - 1‖ := by
  let z := Complex.I * (↑(x * t) : ℂ)
  have hz : ‖z‖ = |x * t| := by simp [z]
  have he := Complex.norm_exp_sub_one_sub_id_le (x := z) (by rw [hz]; linarith)
  have hu := norm_sub_le (Complex.exp z - 1) (Complex.exp z - 1 - z)
  rw [sub_sub_cancel, hz] at hu
  rw [hz] at he
  change _ ≤ ‖Complex.exp z - 1‖
  nlinarith [abs_nonneg (x * t)]

private def kern (m : ℕ) (x : ℝ) : ℂ :=
  ((∑ i : Fin m, wave x (i.val * (100 / (m : ℝ)))) / (m : ℂ)) ^ 2

private theorem kern_zero {m : ℕ} (hm : 0 < m) : kern m 0 = 1 := by
  have hn : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  simp [kern, wave, hn]

private theorem kern_bound {m : ℕ} (hm : 0 < m) (x : ℝ)
    (hx : 0 < |x|) (h : 200 * |x| ≤ (m : ℝ)) :
    ‖kern m x‖ ≤ (1 / |x| ^ 2) / 100 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let t := (100 : ℝ) / m
  let r := wave x t
  have ha : |x * t| = |x| * 100 / m := by
    rw [abs_mul, abs_of_pos (show 0 < t by unfold t; positivity), mul_div_assoc]
  have hr : (|x| * 100 / m) / 2 ≤ ‖r - 1‖ := by
    rw [← ha]
    exact wave_lower _ _ (by rw [ha, div_le_iff₀ hm']; linarith)
  have hw : ∀ i : ℕ, wave x (i * t) = r ^ i := by
    intro i
    unfold r wave
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  let s := ∑ i ∈ range m, r ^ i
  have hs : ‖s‖ * ‖r - 1‖ ≤ 2 := by
    rw [← norm_mul, show s * (r - 1) = _ from geom_sum_mul r m]
    apply (norm_sub_le _ _).trans
    rw [norm_pow, show ‖r‖ = 1 from wave_unit _ _, one_pow, norm_one]
    norm_num
  have hb := (mul_le_mul_of_nonneg_left hr (norm_nonneg s)).trans hs
  have hd : ‖s‖ / (m : ℝ) ≤ 1 / (10 * |x|) := by
    field_simp at hb ⊢
    linarith
  change ‖((∑ i : Fin m, wave x (i.val * t)) / (m : ℂ)) ^ 2‖ ≤ _
  simp_rw [hw, Fin.sum_univ_eq_sum_range (fun i => r ^ i)]
  rw [norm_pow, norm_div, Complex.norm_natCast]
  calc
    _ ≤ (1 / (10 * |x|)) ^ 2 := pow_le_pow_left₀ (by positivity) hd _
    _ = _ := by rw [div_pow, mul_pow]; ring

private theorem interpolate {α : Type} [Fintype α] [DecidableEq α] (K : α → α → ℂ)
    (g : α) (hk : ∀ z, K z z = 1)
    (hc : ∀ z, ∑ y ∈ univ.erase z, ‖K y z‖ ≤ 1 / 2) :
    ∃ c : α → ℂ, (∑ z, ‖c z‖) ≤ 2 ∧
      ∀ y, ∑ z, K y z * c z = if y = g then 1 else 0 := by
  let B : α → α → ℂ := fun y z => if y = z then 0 else K y z
  have hB (z : α) : ∑ y, ‖B y z‖ ≤ 1 / 2 := by
    rw [← sum_erase_add _ _ (mem_univ z), show B z z = 0 by simp [B], norm_zero, add_zero]
    refine le_trans (le_of_eq (sum_congr rfl ?_)) (hc z)
    intro y hy
    simp [B, (mem_erase.mp hy).1]
  let A : (α → ℂ) →ₗ[ℂ] (α → ℂ) :=
    { toFun := fun c y => ∑ z, K y z * c z
      map_add' := by intro c d; ext y; simp [mul_add, sum_add_distrib]
      map_smul' := by
        intro a c
        funext y
        simp [mul_sum, mul_left_comm] }
  have hn (c : α → ℂ) : ∑ y, ‖c y‖ ≤ 2 * ∑ y, ‖A c y‖ := by
    have he (y : α) : A c y - c y = ∑ z, B y z * c z := by
      change (∑ z, K y z * c z) - c y = _
      rw [← sum_erase_add _ (fun z => K y z * c z) (mem_univ y), hk, one_mul, add_sub_cancel_right,
        ← sum_erase_add _ (fun z => B y z * c z) (mem_univ y),
        show B y y = 0 by simp [B], zero_mul, add_zero]
      refine sum_congr rfl fun z hz => ?_
      simp [B, Ne.symm (mem_erase.mp hz).1]
    have ht : ∑ y, ‖c y‖ ≤ (∑ y, ‖A c y‖) + (∑ y, ‖c y‖) / 2 := by
      calc
        _ ≤ ∑ y, (‖A c y‖ + ∑ z, ‖B y z‖ * ‖c z‖) := by
          refine sum_le_sum fun y _ => ?_
          have h₁ := norm_sub_le (A c y) (A c y - c y)
          rw [sub_sub_cancel, he] at h₁
          apply h₁.trans
          exact add_le_add le_rfl (by simpa only [norm_mul] using
            (norm_sum_le (univ : Finset α) (fun z => B y z * c z)))
        _ ≤ _ := by
          rw [sum_add_distrib, sum_comm (f := fun y z => ‖B y z‖ * ‖c z‖), sum_div]
          refine add_le_add le_rfl (sum_le_sum fun z _ => ?_)
          rw [← sum_mul]
          exact (mul_le_mul_of_nonneg_right (hB z) (norm_nonneg _)).trans_eq (by ring)
    linarith
  have hi : Function.Injective A := by
    intro c d heq
    have h := hn (c - d)
    rw [map_sub, heq, sub_self] at h
    simp only [Pi.zero_apply, norm_zero, sum_const_zero, mul_zero] at h
    apply sub_eq_zero.mp
    funext y
    apply norm_le_zero_iff.mp
    exact (single_le_sum (f := fun z => ‖(c - d) z‖)
      (fun _ _ => norm_nonneg _) (mem_univ y)).trans h
  obtain ⟨c, h⟩ := LinearMap.surjective_of_injective hi (fun y => if y = g then 1 else 0)
  refine ⟨c, ?_, fun y => congrFun h y⟩
  have hb := hn c
  rw [h] at hb
  simpa [apply_ite norm] using hb

private def shift {m : ℕ} (i : Fin m × Fin m) : ℝ :=
  i.1.val * (100 / (m : ℝ)) + i.2.val * (100 / (m : ℝ))

private theorem shift_le {m : ℕ} (hm : 0 < m) (i : Fin m × Fin m) : |shift i| ≤ 200 := by
  have hb (j : Fin m) : j.val * (100 / (m : ℝ)) ≤ 100 := by
    have hj : (j.val : ℝ) ≤ m := by exact_mod_cast j.isLt.le
    rw [← mul_div_assoc, div_le_iff₀ (by exact_mod_cast hm : (0 : ℝ) < m)]
    linarith
  unfold shift
  rw [abs_of_nonneg (by positivity)]
  linarith [hb i.1, hb i.2]

private theorem kern_eq (m : ℕ) (x : ℝ) :
    kern m x = (∑ i : Fin m × Fin m, wave x (shift i)) / (m : ℂ) ^ 2 := by
  have ha (s t : ℝ) : wave x (s + t) = wave x s * wave x t := by
    unfold wave
    rw [← Complex.exp_add, mul_add, Complex.ofReal_add, mul_add]
  unfold kern
  rw [div_pow, sq (∑ i : Fin m, _), Fintype.sum_prod_type]
  simp_rw [sum_mul, mul_sum, shift, ha]

private theorem expand (m : ℕ) (y z : ℝ) (c : ℂ) :
    (∑ i : Fin m × Fin m, (c * wave (-z) (shift i) / (m : ℂ) ^ 2) *
      wave y (shift i)) = kern m (y - z) * c := by
  rw [kern_eq, div_mul_eq_mul_div, sum_mul, sum_div]
  refine sum_congr rfl fun i _ => ?_
  have he : wave (y - z) (shift i) = wave (-z) (shift i) * wave y (shift i) := by
    unfold wave
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [he]
  ring

private theorem cost (m : ℕ) (hm : 0 < m) (z : ℝ) (c : ℂ) :
    (∑ i : Fin m × Fin m, ‖c * wave (-z) (shift i) / (m : ℂ) ^ 2‖) = ‖c‖ := by
  simp only [norm_div, norm_mul, wave_unit, mul_one, norm_pow, Complex.norm_natCast, sum_const,
    card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  field_simp

private theorem build (E : Finset ℝ) (he : sep E) (p : ↥E) :
    ∃ (ι : Type) (_ : Fintype ι) (a : ι → ℂ) (t : ι → ℝ),
      (∀ i, |t i| ≤ 200) ∧ (∑ i, ‖a i‖) ≤ 2 ∧
      ∀ y : ↥E, jet a t y 0 = if y = p then 1 else 0 := by
  let D := ∑ y : ↥E, |(y : ℝ)|
  have hd (y : ↥E) : |(y : ℝ)| ≤ D :=
    single_le_sum (f := fun j : ↥E => |(j : ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ y)
  obtain ⟨m, h⟩ := exists_nat_gt (400 * D)
  have hm : 0 < m := by
    have hm' : (0 : ℝ) < m := by linarith [hd p, abs_nonneg (p : ℝ)]
    exact_mod_cast hm'
  let K (y z : ↥E) := kern m (y - z)
  have hk (z : ↥E) : K z z = 1 := by simp [K, kern_zero hm]
  have hc (z : ↥E) : ∑ y ∈ univ.erase z, ‖K y z‖ ≤ 1 / 2 := by
    calc
      _ ≤ ∑ y ∈ univ.erase z, (1 / |(y : ℝ) - (z : ℝ)| ^ 2) / 100 := by
        refine sum_le_sum fun y hy => kern_bound hm _ ?_ ?_
        · exact lt_of_lt_of_le zero_lt_one
            (he y y.property z z.property (fun e => (mem_erase.mp hy).1 (Subtype.ext e)))
        · linarith [hd y, hd z, abs_sub (y : ℝ) (z : ℝ)]
      _ ≤ _ := by rw [← sum_div]; linarith [farPack E he z]
  obtain ⟨c, hc₁, hc₂⟩ := interpolate K p hk hc
  let I := ↥E × (Fin m × Fin m)
  let t (i : I) := shift i.2
  let a (i : I) := c i.1 * wave (-(i.1 : ℝ)) (t i) / (m : ℂ) ^ 2
  refine ⟨I, inferInstance, a, t, fun i => shift_le hm _, ?_, ?_⟩
  · rw [Fintype.sum_prod_type]
    simpa only [a, t, cost m hm] using (show (∑ z, ‖c z‖) ≤ 2 from hc₁)
  · intro y
    rw [← hc₂, jet, Fintype.sum_prod_type]
    simp only [a, t, pow_zero, mul_one, expand, K]

theorem far : ∃ C : ℝ, 1 ≤ C ∧ ∀ (F : Finset ℝ) (g : ℝ),
    sep F → (∀ y ∈ F, 1 ≤ |g-y|) → Can g C 2 (bits F) := by
  refine ⟨200, by norm_num, ?_⟩
  intro F g hs hg
  let E := insert g F
  have he : sep E := by
    intro x hx y hy hxy
    rcases mem_insert.mp hx with rfl | hxf
    · exact hg y ((mem_insert.mp hy).resolve_left (Ne.symm hxy))
    rcases mem_insert.mp hy with rfl | hyf
    · rw [abs_sub_comm]
      exact hg x hxf
    exact hs x hxf y hyf hxy
  let p : ↥E := ⟨g, mem_insert_self _ _⟩
  obtain ⟨ι, hι, a, t, ht, ha, h⟩ := build E he p
  refine ⟨ι, hι, a, t, ht, ha, ?_, ?_⟩
  · simpa using h p
  intro y j hj
  unfold bits at hj
  split at hj
  next hy =>
    have hj' : j = 0 := by omega
    subst j
    let z : ↥E := ⟨y, mem_insert_of_mem hy⟩
    have hn : z ≠ p := by
      intro hzp
      have hgy : y = g := congrArg Subtype.val hzp
      have hb := hg y hy
      rw [hgy, sub_self, abs_zero] at hb
      linarith
    exact (h z).trans (ite_eq_right hn)
  next => omega


private def raw {E : Finset ℝ} {n : ℕ} (w : ↥E → ℂ) (i : Fin n × Fin n) : ℂ :=
  ∑ z, w z * wave (-(z : ℝ)) (shift i)

private def atoms {E : Finset ℝ} {n : ℕ} (w : ↥E → ℂ) (i : Fin n × Fin n) : ℂ :=
  raw w i / (n : ℂ) ^ 2

private theorem eval_atoms {E : Finset ℝ} (n : ℕ) (w : ↥E → ℂ) (y : ℝ) :
    jet (atoms (n := n) w) shift y 0 = ∑ z : ↥E, kern n (y - z) * w z := by
  simp only [jet, atoms, raw, pow_zero, mul_one, sum_div, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => expand n y z (w z)

private theorem energy_eq {E : Finset ℝ} (n : ℕ) (w : ↥E → ℂ) :
    ((∑ i : Fin n × Fin n, ‖raw w i‖ ^ 2 : ℝ) : ℂ) / (n : ℂ) ^ 2 =
      ∑ y, (starRingEnd ℂ) (w y) * (∑ z : ↥E, kern n (y - z) * w z) := by
  simp_rw [← eval_atoms n, jet, pow_zero, mul_one, mul_sum]
  rw [sum_comm, Complex.ofReal_sum, sum_div]
  refine sum_congr rfl fun i _ => ?_
  have h : (starRingEnd ℂ) (raw w i) = ∑ y, (starRingEnd ℂ) (w y) * wave y (shift i) := by
    simp only [raw, map_sum, map_mul, map_neg, wave, ← Complex.exp_conj, Complex.conj_I,
      Complex.conj_ofReal, neg_mul, Complex.ofReal_neg, mul_neg, neg_neg]
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  have he : (∑ y, (starRingEnd ℂ) (w y) * (atoms w i * wave y (shift i))) =
      atoms w i * (starRingEnd ℂ) (raw w i) := by
    rw [h, mul_sum]
    exact sum_congr rfl fun y _ => mul_left_comm _ _ _
  rw [he, atoms]
  ring

private theorem energy_le {α : Type} [Fintype α] (B : α → α → ℂ) (w : α → ℂ)
    (hr : ∀ y, ∑ z, ‖B y z‖ ≤ 3/2) (hc : ∀ z, ∑ y, ‖B y z‖ ≤ 3/2) :
    ‖∑ y, (starRingEnd ℂ) (w y) * (∑ z, B y z * w z)‖ ≤ (3/2) * ∑ z, ‖w z‖ ^ 2 := by
  simp_rw [mul_sum]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ y, ∑ z, (‖B y z‖ * ‖w y‖ ^ 2 + ‖B y z‖ * ‖w z‖ ^ 2) / 2 := by
      refine sum_le_sum fun y _ => (norm_sum_le _ _).trans (sum_le_sum fun z _ => ?_)
      rw [norm_mul, norm_mul, Complex.norm_conj]
      nlinarith [mul_nonneg (norm_nonneg (B y z)) (sq_nonneg (‖w y‖ - ‖w z‖))]
    _ ≤ _ := by
      simp_rw [← sum_div, sum_add_distrib]
      rw [sum_comm (f := fun y z => ‖B y z‖ * ‖w z‖ ^ 2)]
      simp_rw [← sum_mul]
      have h₁ : (∑ y, (∑ z, ‖B y z‖) * ‖w y‖ ^ 2) ≤ 3/2 * ∑ y, ‖w y‖ ^ 2 := by
        rw [mul_sum]
        exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hr y) (sq_nonneg _)
      have h₂ : (∑ z, (∑ y, ‖B y z‖) * ‖w z‖ ^ 2) ≤ 3/2 * ∑ z, ‖w z‖ ^ 2 := by
        rw [mul_sum]
        exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hc z) (sq_nonneg _)
      rw [← mul_sum]
      linarith


private theorem atoms_cost {E : Finset ℝ} {n : ℕ} (hn : 0 < n) (w : ↥E → ℂ)
    (hw : ∑ y, ‖w y‖ ^ 2 ≤ 1)
    (hr : ∀ y : ↥E, ∑ z : ↥E, ‖kern n (y - z)‖ ≤ 3/2)
    (hc : ∀ z : ↥E, ∑ y : ↥E, ‖kern n (y - z)‖ ≤ 3/2) :
    ∑ i : Fin n × Fin n, ‖atoms w i‖ ≤ 2 := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have h := (energy_le (fun y z : ↥E => kern n (y - z)) w hr hc).trans
    (mul_le_mul_of_nonneg_left hw (by norm_num : (0 : ℝ) ≤ 3/2))
  rw [← energy_eq, norm_div, Complex.norm_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _),
    norm_pow, Complex.norm_natCast, div_le_iff₀ (by positivity)] at h
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun i : Fin n × Fin n => ‖raw w i‖) (fun _ => 1)
  simp only [mul_one, one_pow, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul] at hcs
  simp only [atoms, norm_div, norm_pow, Complex.norm_natCast, ← sum_div,
    div_le_iff₀ (by positivity : 0 < (n : ℝ)^2)]
  apply le_of_sq_le_sq _ (by positivity)
  apply hcs.trans
  calc
    _ ≤ (3/2 * 1 * (n : ℝ)^2) * ((n : ℝ) * n) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ _ := by nlinarith [sq_nonneg ((n : ℝ)^2)]


private theorem offdiag {E : Finset ℝ} (he : sep E) {n : ℕ} (hn : 0 < n)
    (hd : ∀ y z : ↥E, 200 * |(y : ℝ) - z| ≤ (n : ℝ)) (g : ↥E) :
    (∑ z ∈ univ.erase g, ‖kern n (g - z)‖) ≤ 1/2 ∧
    (∑ z ∈ univ.erase g, ‖kern n (z - g)‖) ≤ 1/2 := by
  have h (z : ↥E) (hz : z ∈ univ.erase g) : 0 < |(z : ℝ) - g| :=
    lt_of_lt_of_le zero_lt_one (he z z.property g g.property
      (fun e => (mem_erase.mp hz).1 (Subtype.ext e)))
  have hsum : (∑ z ∈ univ.erase g, (1 / |(z : ℝ) - g| ^ 2) / 100) ≤ 1/2 := by
    rw [← sum_div]
    linarith [farPack E he g]
  constructor
  · refine le_trans (sum_le_sum fun z hz => ?_) hsum
    rw [abs_sub_comm]
    refine kern_bound hn _ ?_ (hd g z)
    rw [abs_sub_comm]
    exact h z hz
  · exact le_trans (sum_le_sum fun z hz => kern_bound hn _ (h z hz) (hd z g)) hsum

private theorem eval_lower {E : Finset ℝ} {n : ℕ} (hn : 0 < n) (w : ↥E → ℂ)
    (hw : ∑ z, ‖w z‖ ^ 2 ≤ 1) (g : ↥E) (hg : 3/4 ≤ ‖w g‖)
    (hr : ∑ z ∈ univ.erase g, ‖kern n (g - z)‖ ≤ 1/2) :
    1/4 ≤ ‖jet (atoms (n := n) w) shift g 0‖ := by
  rw [eval_atoms, ← sum_erase_add _ _ (mem_univ g), sub_self, kern_zero hn, one_mul]
  let r := ∑ z ∈ univ.erase g, kern n (g - z) * w z
  have h : ‖r‖ ≤ 1/2 := by
    refine (norm_sum_le _ _).trans (le_trans (sum_le_sum fun z _ => ?_) hr)
    have hz : ‖w z‖ ^ 2 ≤ 1 :=
      (single_le_sum (f := fun x => ‖w x‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ z)).trans hw
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (by nlinarith)
  have h' := norm_sub_le (r + w g) r
  rw [add_sub_cancel_left] at h'
  change 1/4 ≤ ‖r + w g‖
  linarith

private def constraints (E K : Finset ℝ) (m : ℝ → ℕ) (n : ℕ) :
    (↥E → ℂ) →ₗ[ℂ] ((Σ y : ↥K, Fin (m y)) → ℂ) where
  toFun w p := jet (atoms (n := n) w) shift p.1 p.2.val
  map_add' w v := by
    funext p
    simp only [jet, atoms, raw, Pi.add_apply, add_mul, sum_add_distrib, add_div]
  map_smul' c w := by
    funext p
    simp only [jet, atoms, raw, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      mul_assoc, ← mul_sum, mul_div_assoc]

private theorem normalize_atoms {E K : Finset ℝ} {m : ℝ → ℕ} {n : ℕ} (hn : 0 < n)
    (w : ↥E → ℂ) (g : ↥E) (hf : constraints E K m n w = 0)
    (hc : ∑ i : Fin n × Fin n, ‖atoms w i‖ ≤ 2)
    (hg : 1/4 ≤ ‖jet (atoms (n := n) w) shift g 0‖) :
    Can g 200 8 (fun y => if y ∈ K then m y else 0) := by
  let c := jet (atoms (n := n) w) shift g 0
  have hpos : 0 < ‖c‖ := lt_of_lt_of_le (by norm_num) hg
  have hne : c ≠ 0 := norm_pos_iff.mp hpos
  let a (i : Fin n × Fin n) := atoms w i / c
  have hjet (y : ℝ) (j : ℕ) : jet a shift y j = jet (atoms (n := n) w) shift y j / c := by
    rw [jet, jet, sum_div]
    exact sum_congr rfl fun i _ => by unfold a; ring
  refine ⟨Fin n × Fin n, inferInstance, a, shift, shift_le hn, ?_, ?_, ?_⟩
  · simp only [a, norm_div, ← sum_div, div_le_iff₀ hpos]
    change 1/4 ≤ ‖c‖ at hg
    linarith
  · rw [hjet]
    exact div_self hne
  · intro y j hj
    by_cases hy : y ∈ K
    · simp only [hy, ite_true] at hj
      rw [hjet]
      have h : jet (atoms (n := n) w) shift y j = 0 := congrFun hf ⟨⟨y, hy⟩, ⟨j, hj⟩⟩
      rw [h, zero_div]
    · simp only [hy, ite_false] at hj
      omega


theorem exceptional (E K : Finset ℝ) (he : sep E) (m : ℝ → ℕ) :
    ∃ G : Finset ℝ, G ⊆ E ∧ E.card ≤ G.card + 4 * ∑ y ∈ K, m y ∧
      ∀ g ∈ G, Can g 200 8 (fun y => if y ∈ K then m y else 0) := by
  let D := ∑ y : ↥E, |(y : ℝ)|
  have hd (y : ↥E) : |(y : ℝ)| ≤ D :=
    single_le_sum (f := fun z : ↥E => |(z : ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ y)
  obtain ⟨n, h⟩ := exists_nat_gt (400 * D)
  have hn : 0 < n := by
    have hD : 0 ≤ D := sum_nonneg fun _ _ => abs_nonneg _
    have hp : (0 : ℝ) < n := by linarith
    exact_mod_cast hp
  have hb := offdiag he hn (by
    intro y z
    linarith [hd y, hd z, abs_sub (y : ℝ) (z : ℝ)])
  have hr (g : ↥E) : ∑ z : ↥E, ‖kern n (g - z)‖ ≤ 3/2 := by
    rw [← sum_erase_add _ _ (mem_univ g), sub_self, kern_zero hn, norm_one]
    linarith [(hb g).1]
  have hc (g : ↥E) : ∑ z : ↥E, ‖kern n (z - g)‖ ≤ 3/2 := by
    rw [← sum_erase_add _ _ (mem_univ g), sub_self, kern_zero hn, norm_one]
    linarith [(hb g).2]
  obtain ⟨G, hG, hg⟩ := projection (constraints E K m n)
  refine ⟨G.image Subtype.val, ?_, ?_, ?_⟩
  · intro g hg'
    obtain ⟨z, _, rfl⟩ := mem_image.mp hg'
    exact z.property
  · rw [card_image_of_injective _ Subtype.val_injective]
    simpa only [Fintype.card_coe, Fintype.card_sigma, Fintype.card_fin, sum_coe_sort] using hG
  · intro g hg'
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hg'
    obtain ⟨w, hw, hnorm, hval⟩ := hg z hz
    exact normalize_atoms hn w z hw (atoms_cost hn w hnorm hr hc)
      (eval_lower hn w hnorm z hval (hb z).1)

end ZDensityWindow
