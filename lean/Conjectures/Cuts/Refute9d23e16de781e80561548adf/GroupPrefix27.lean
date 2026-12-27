import Conjectures.Cuts.Refute9d23e16de781e80561548adf.GroupIntegralRelative

open MeasureTheory Finset

namespace P61.Base
noncomputable section

namespace Packet

private theorem geometric {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) (N : ℕ) :
    (∑ k ∈ range N, x ^ k) ≤ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ']
    simp only [pow_succ, pow_zero, ← sum_mul]
    linarith [mul_le_mul_of_nonneg_right ih hx]

private theorem inv_sq (N : ℕ) :
    (∑ k ∈ range N, ((k : ℝ) + 1)⁻¹ ^ 2) ≤ 2 := by
  cases N with
  | zero => simp
  | succ N =>
    rw [sum_range_succ']
    have h (k : ℕ) : ((↑(k + 1 : ℕ) : ℝ) + 1)⁻¹ ^ 2 ≤
        ((k : ℝ) + 1)⁻¹ - ((↑(k + 1 : ℕ) : ℝ) + 1)⁻¹ := by
      push_cast
      field_simp
      linarith
    refine (add_le_add (sum_le_sum (fun k _ => h k)) (le_refl _)).trans ?_
    rw [sum_range_sub' (fun k : ℕ => ((k : ℝ) + 1)⁻¹)]
    norm_num
    linarith [show 0 ≤ ((N : ℝ) + 1)⁻¹ by positivity]

private def index (i : ℕ × ℤ) : ℕ × ℕ × Bool :=
  (i.1, i.2.natAbs - 1, decide (0 < i.2))

end Packet

theorem sum_inv_mass_sq (B : Base) {E : Finset (ℕ × ℤ)}
    (hv : ∀ i ∈ E, B.Valid i) : (∑ i ∈ E, (B.mass i)⁻¹ ^ 2) ≤ 8 := by
  let f := Packet.index
  let M := E.sup (fun i => (f i).1) + 1
  let N := E.sup (fun i => (f i).2.1) + 1
  let g := fun z : ℕ × ℕ × Bool => (B.α⁻¹ ^ 2) ^ z.1 * ((z.2.1 : ℝ) + 1)⁻¹ ^ 2
  have hinj : Set.InjOn f E := by
    intro i hi j hj he
    have hi' := (hv i hi).1
    have hj' := (hv j hj).1
    simp only [f, Packet.index, Prod.mk.injEq, decide_eq_decide] at he
    exact Prod.ext he.1 (by omega)
  have hsub : E.image f ⊆ range M ×ˢ (range N ×ˢ (univ : Finset Bool)) := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (le_sup
      (f := fun i => (f i).1) hi)), mem_product.mpr ⟨mem_range.mpr
      (Nat.lt_succ_of_le (le_sup (f := fun i => (f i).2.1) hi)), mem_univ _⟩⟩
  have hr : B.α⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) B.alpha_gt_two.le
  calc
    _ = ∑ z ∈ E.image f, g z := by
      rw [sum_image hinj]
      refine sum_congr rfl fun i hi => ?_
      have hki := (hv i hi).1
      have hk : (((i.2.natAbs - 1 : ℕ) : ℝ) + 1) = |(i.2 : ℝ)| := by
        rw [← Nat.cast_add_one, show i.2.natAbs - 1 + 1 = i.2.natAbs by omega]
        simp
      simp only [g, f, Packet.index, hk, B.mass_eq, mul_inv, mul_pow, inv_pow,
        ← pow_mul, Nat.mul_comm i.1 2]
    _ ≤ ∑ z ∈ range M ×ˢ (range N ×ˢ (univ : Finset Bool)), g z :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by unfold g; positivity)
    _ = (∑ j ∈ range M, (B.α⁻¹ ^ 2) ^ j) *
          (∑ k ∈ range N, ((k : ℝ) + 1)⁻¹ ^ 2) * 2 := by
      simp only [sum_product, g, sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul,
        Nat.cast_ofNat, ← mul_sum]
      rw [← sum_mul]
      ring
    _ ≤ 8 := by
      have h := Packet.geometric (sq_nonneg B.α⁻¹) (by nlinarith [B.r_pos]) M
      have h' := Packet.inv_sq N
      nlinarith [mul_le_mul h h' (by positivity) (by norm_num : (0 : ℝ) ≤ 2)]

namespace Packet

variable {B : Base} {E : Finset (ℕ × ℤ)} {J : ℕ × ℤ → ℕ}

theorem lengths (hv : ∀ i ∈ E, B.Valid i) (J : ℕ × ℤ → ℕ) (N : ℕ) :
    (∑ j ∈ range N, ∑ i ∈ E.filter (fun i => J i = j), (B.mass i)⁻¹ ^ 2) ≤ 8 := by
  simp only [sum_filter]
  rw [sum_comm]
  refine le_trans (sum_le_sum fun i _ => ?_) (B.sum_inv_mass_sq hv)
  rw [sum_ite_eq]
  split
  · exact le_rfl
  · exact sq_nonneg _

def center (D : B.BlockKernel) (k j d : ℕ) (t : ℕ × ℤ) : ℂ :=
  if k = 0 then D.response 0 j d t 0 else 0

def atom (D : B.BlockKernel) (s : ℝ → ℂ) {k : ℕ} (u : Word k) (b : Bool)
    (j d : ℕ) (t : ℕ × ℤ) (y : ℝ) : ℂ :=
  s y * ((D.prefixWeight (List.ofFn u) b y : ℂ) *
    ((D.response k j d t y - center D k j d t) * B.osc k t y))

def cost (c₀ c₁ x : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then c₀ else c₁ * (x / 2) ^ k

structure Tests (D : B.BlockKernel) (E : Finset (ℕ × ℤ)) (J : ℕ × ℤ → ℕ)
    (S : ℕ × ℤ → ℝ → ℂ) (t : ℕ × ℤ) (a : ℂ) (w c₀ c₁ x : ℝ) : Prop where
  integrable : ∀ i ∈ E, IntegrableOn (fun y => S i y * e (-(B.lam t / B.q) * y))
    (Set.Icc (-(1/2 : ℝ)) (1/2))
  interpolate : ∀ i ∈ E,
    (∫ y in Set.Icc (-(1/2 : ℝ)) (1/2), S i y * e (-(B.lam t / B.q) * y)) =
      if i = t then a / B.firstFactor (J t) t else 0
  residual : ∀ i ∈ E, ∀ {k : ℕ} (u : Word k) (b : Bool) (d : ℕ),
    IntegrableOn (atom D (S i) u b (J i) d t) (Set.Icc (-(1/2 : ℝ)) (1/2)) ∧
      ‖∫ y in Set.Icc (-(1/2 : ℝ)) (1/2), atom D (S i) u b (J i) d t y‖ * w ≤
        cost c₀ c₁ x k * (B.mass i)⁻¹ ^ 2

def Sorted (H : ℕ → ℝ → ℝ) (E : Finset (ℕ × ℤ)) (J : ℕ × ℤ → ℕ)
    (S : ℕ × ℤ → ℝ → ℂ) : Prop :=
  ∀ j, ∀ y ∈ Set.Icc (-(1/2 : ℝ)) (1/2),
    (H (j+1) y : ℂ) = ∑ i ∈ E.filter (fun i => J i = j), S i y

variable {v : ℝ → ℝ} {p : Bool → ℝ → ℝ} {H : ℕ → ℝ → ℝ} {δ κ : ℝ}
  {S : ℕ × ℤ → ℝ → ℂ} {t : ℕ × ℤ} {a : ℂ} {w c₀ c₁ x : ℝ}

private theorem integral_split (h : B.Initial v p δ κ) (hs : Sorted H E J S)
    (ht : t ∈ E) (q : Tests (B.alternating v p H) E J S t a w c₀ c₁ x)
    {k : ℕ} (u : Word k) (b : Bool) (j d : ℕ) :
    let D := B.alternating v p H
    (∫ y in Set.Icc (-(1/2 : ℝ)) (1/2), B.groupIntegrand v p H u b j d t y) =
      (∑ i ∈ E.filter (fun i => J i = j),
        ∫ y in Set.Icc (-(1/2 : ℝ)) (1/2), atom D (S i) u b j d t y) +
      (if J t = j then a / B.firstFactor (J t) t else 0) * center D k j d t := by
  intro D
  let F := E.filter (fun i => J i = j)
  let I := Set.Icc (-(1/2 : ℝ)) (1/2)
  let g := fun i y => S i y * e (-(B.lam t / B.q) * y)
  have hi (i) (hif : i ∈ F) : IntegrableOn (atom D (S i) u b j d t) I := by
    obtain ⟨hi, he⟩ := mem_filter.mp hif
    rw [← he]
    exact (q.residual i hi u b d).1
  have hg (i) (hif : i ∈ F) : IntegrableOn (g i) I := q.integrable i (mem_filter.mp hif).1
  have h₀ : (∑ i ∈ F, ∫ y in I, g i y) =
      if J t = j then a / B.firstFactor (J t) t else 0 := by
    refine (sum_congr rfl (fun i hif => q.interpolate i (mem_filter.mp hif).1)).trans ?_
    simp [sum_ite_eq', ht]
  rw [← h₀, ← integral_finsetSum F hi, ← integral_finsetSum F hg,
    ← integral_mul_const, ← integral_add (integrable_finsetSum F hi)
      ((integrable_finsetSum F hg).mul_const _)]
  refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
  simp only [groupIntegrand, Complex.real_smul, Complex.ofReal_mul, hs j y hy,
    atom, g, ← sum_mul, F, D]
  cases k with
  | zero =>
    have ho : B.osc 0 t y = e (-(B.lam t / B.q) * y) := by
      simp only [osc, zero_add, pow_one, inv_neg, div_eq_mul_inv, mul_neg]
    simp only [List.ofFn_zero, h.prefixWeight_nil H b (abs_le.mpr hy), ho, Complex.ofReal_one]
    ring
  | succ k => simp [center, mul_assoc]

def main (D : B.BlockKernel) (J : ℕ × ℤ → ℕ) (t : ℕ × ℤ) (a : ℂ)
    (k j d : ℕ) : ℂ :=
  if k = 0 ∧ J t = j then
    B.firstAmplitude j t * (a / B.firstFactor (J t) t * D.response 0 j d t 0)
  else 0

private theorem group_split (h : B.Initial v p δ κ) (hs : Sorted H E J S)
    (ht : t ∈ E) (q : Tests (B.alternating v p H) E J S t a w c₀ c₁ x) (k j d : ℕ) :
    let D := B.alternating v p H
    B.groupIntegral v p H k j d t - main D J t a k j d =
      ∑ u : Word k, ∑ b : Bool, Blocks.sign b •
        (B.prefixPhase (List.ofFn u) b j t * ∑ i ∈ E.filter (fun i => J i = j),
          ∫ y in Set.Icc (-(1/2 : ℝ)) (1/2), atom D (S i) u b j d t y) := by
  intro D
  rw [groupIntegral]
  simp only [integral_split h hs ht q, mul_add, smul_add, sum_add_distrib]
  rw [sub_eq_iff_eq_add]
  congr 1
  cases k with
  | zero =>
    simp only [Fintype.sum_unique, List.ofFn_zero, center, ite_true, ← smul_mul_assoc,
      ← sum_mul, B.sum_prefixPhase_nil, main, true_and]
    split <;> simp [D]
  | succ k => simp [center, main]

private theorem weighted_sum {ι : Type*} {F : Finset ι} {f : ι → ℂ} {g : ι → ℝ}
    (hw : 0 ≤ w) (hf : ∀ i ∈ F, ‖f i‖ * w ≤ g i) :
    ‖∑ i ∈ F, f i‖ * w ≤ ∑ i ∈ F, g i := by
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) hw).trans ?_
  rw [sum_mul]
  exact sum_le_sum hf

theorem group_bound (h : B.Initial v p δ κ) (hs : Sorted H E J S)
    (ht : t ∈ E) (hw : 0 ≤ w)
    (q : Tests (B.alternating v p H) E J S t a w c₀ c₁ x) (k j d : ℕ) :
    ‖B.groupIntegral v p H k j d t - main (B.alternating v p H) J t a k j d‖ * w ≤
      2 * 2 ^ k * cost c₀ c₁ x k *
        ∑ i ∈ E.filter (fun i => J i = j), (B.mass i)⁻¹ ^ 2 := by
  rw [group_split h hs ht q]
  let F := E.filter (fun i => J i = j)
  let C := ∑ i ∈ F, cost c₀ c₁ x k * (B.mass i)⁻¹ ^ 2
  have hc : (∑ _ : Word k, ∑ _ : Bool, C) =
      2 * 2 ^ k * cost c₀ c₁ x k * ∑ i ∈ F, (B.mass i)⁻¹ ^ 2 := by
    simp only [sum_const, card_univ, nsmul_eq_mul, Word, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, C, ← mul_sum]
    push_cast
    ring
  refine le_trans ?_ hc.le
  refine weighted_sum hw fun u _ => weighted_sum hw fun b _ => ?_
  rw [norm_smul, Real.norm_eq_abs, Blocks.abs_sign, one_mul, norm_mul, prefixPhase,
    norm_e, one_mul]
  refine weighted_sum hw fun i hi => ?_
  obtain ⟨hi, he⟩ := mem_filter.mp hi
  rw [← he]
  exact (q.residual i hi u b d).2

theorem prefix_bound (h : B.Initial v p δ κ) (hs : Sorted H E J S)
    (hv : ∀ i ∈ E, B.Valid i) (ht : t ∈ E) (hw : 0 ≤ w)
    (q : Tests (B.alternating v p H) E J S t a w c₀ c₁ x)
    (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hx : 0 ≤ x) (k N : ℕ) (d : ℕ → ℕ) :
    ‖∑ j ∈ range N, (B.groupIntegral v p H k j (d j) t -
      main (B.alternating v p H) J t a k j (d j))‖ * w ≤
        16 * (if k = 0 then c₀ else c₁ * x ^ k) := by
  refine (weighted_sum hw fun j _ => group_bound h hs ht hw q k j (d j)).trans ?_
  rw [← mul_sum]
  have hc : 0 ≤ cost c₀ c₁ x k := by unfold cost; split <;> positivity
  refine (mul_le_mul_of_nonneg_left (lengths hv J N)
    (by positivity : 0 ≤ 2 * 2 ^ k * cost c₀ c₁ x k)).trans ?_
  unfold cost
  split
  · subst k
    simp
    linarith
  · rw [div_pow]
    exact le_of_eq (by field_simp; ring)

theorem sum_cost (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hx : 0 ≤ x)
    (hx' : x ≤ 1 / 2) (L : ℕ) :
    (∑ k ∈ range L, 16 * (if k = 0 then c₀ else c₁ * x ^ k)) ≤
      16 * c₀ + 32 * c₁ * x := by
  cases L with
  | zero => simp only [sum_range_zero]; positivity
  | succ L =>
    rw [sum_range_succ']
    simp only [Nat.succ_ne_zero, ite_false, ite_true, pow_succ', ← mul_sum]
    linarith [mul_le_mul_of_nonneg_left (geometric hx hx' L)
      (by positivity : 0 ≤ 16 * c₁ * x)]

theorem main_sum (D : B.BlockKernel) (J : ℕ × ℤ → ℕ) (t : ℕ × ℤ) (a : ℂ)
    {L : ℕ} (hL : J t + 2 ≤ L) :
    (∑ k ∈ range L, ∑ j ∈ range (L - (k+1)), main D J t a k j (L-(k+j+2))) =
      a * (B.firstAmplitude (J t) t * D.response 0 (J t) (L-(J t+2)) t 0 /
        B.firstFactor (J t) t) := by
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega)),
    sum_eq_single_of_mem (J t) (mem_range.mpr (by omega))]
  · simp only [main, ite_true, and_self, Nat.zero_add]
    ring
  · intro j _ hj
    simp [main, Ne.symm hj]
  · intro k _ hk
    exact sum_eq_zero fun j _ => by simp [main, hk]

end Packet

namespace Initial

variable {B : Base} {v : ℝ → ℝ} {p : Bool → ℝ → ℝ}
  {H : ℕ → ℝ → ℝ} {A : ℕ → ℝ} {δ κ : ℝ}
  {E : Finset (ℕ × ℤ)} {J : ℕ × ℤ → ℕ} {S : ℕ × ℤ → ℝ → ℂ}
  {t : ℕ × ℤ} {a : ℂ} {L : ℕ} {w c₀ c₁ x R : ℝ}

theorem packet_error (h : B.Initial v p δ κ) (s : SmallBlocks H δ κ A)
    (hs : Packet.Sorted H E J S) (hv : ∀ i ∈ E, B.Valid i) (ht : t ∈ E)
    (q : Packet.Tests (B.alternating v p H) E J S t a w c₀ c₁ x)
    (hw : 0 ≤ w) (ha : ‖a‖ * w ≤ R) (hL : J t + 2 ≤ L)
    (hμ : |B.mu t| * B.α⁻¹ ^ (J t + 1) ≤ 1 / 4)
    (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) :
    ‖B.blockCoeff v p H L t - B.blockCoeff v p 0 L t - a‖ * w ≤
      R * (2 * Real.pi * B.α⁻¹) + 16 * c₀ + 32 * c₁ * x := by
  let D := B.alternating v p H
  let z := B.firstAmplitude (J t) t * D.response 0 (J t) (L-(J t+2)) t 0 /
    B.firstFactor (J t) t
  have e₀ : ‖a * (z - 1)‖ * w ≤ R * (2 * Real.pi * B.α⁻¹) :=
    h.firstFactor_weighted s (hv t ht) hμ (L-(J t+2)) 0 hw ha
  have er : ‖B.blockCoeff v p H L t - B.blockCoeff v p 0 L t - a * z‖ * w ≤
      16 * c₀ + 32 * c₁ * x := by
    rw [h.expansion_integral s, show a * z = _ from (Packet.main_sum D J t a hL).symm]
    simp only [← sum_sub_distrib]
    refine le_trans ?_ (Packet.sum_cost hc₀ hc₁ hx hx' L)
    exact Packet.weighted_sum hw fun k _ => Packet.prefix_bound h hs hv ht hw q
      hc₀ hc₁ hx k (L - (k+1)) (fun j => L-(k+j+2))
  rw [show B.blockCoeff v p H L t - B.blockCoeff v p 0 L t - a =
    a * (z - 1) + (B.blockCoeff v p H L t - B.blockCoeff v p 0 L t - a * z) by ring]
  refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) hw).trans ?_
  rw [add_mul, add_assoc (R * _)]
  exact add_le_add e₀ er

theorem remainder_of_packets (h : B.Initial v p δ κ) (s : SmallBlocks H δ κ A)
    (hs : Packet.Sorted H E J S) (hv : ∀ i ∈ E, B.Valid i)
    {W : ℕ × ℤ → ℝ} {target : ℕ × ℤ → ℂ}
    (hw : ∀ i ∈ E, 1 ≤ W i) (ha : InBall E W R target)
    (q : ∀ i ∈ E, Packet.Tests (B.alternating v p H) E J S i (target i) (W i) c₀ c₁ x)
    (hL : ∀ i ∈ E, J i + 2 ≤ L)
    (hμ : ∀ i ∈ E, |B.mu i| * B.α⁻¹ ^ (J i + 1) ≤ 1 / 4)
    (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hx : 0 ≤ x) (hx' : x ≤ 1 / 2)
    (budget : R * (2 * Real.pi * B.α⁻¹) + 16 * c₀ + 32 * c₁ * x ≤ R / 3) :
    ∀ i ∈ E, ‖B.blockCoeff v p H L i - B.blockCoeff v p 0 L i - target i‖ * W i ≤ R / 3 :=
  fun i hi => (h.packet_error s hs hv hi (q i hi) (zero_le_one.trans (hw i hi))
    (ha.2 i hi) (hL i hi) (hμ i hi) hc₀ hc₁ hx hx').trans budget

end Initial

end
end P61.Base
