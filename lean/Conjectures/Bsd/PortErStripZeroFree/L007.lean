import Conjectures.Bsd.PortErStripZeroFree.L004

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Slopes/TensorSlopes.lean
section
noncomputable section
namespace GaussianFoundations.HarderNarasimhanLattice
open Filter Topology MeasureTheory Set
variable {α β γ : Type*} [Lattice α] [OrderBot α] [RankLattice α] [Lattice β] [OrderBot β] [RankLattice β] [Lattice γ] [OrderBot γ] [RankLattice γ]
  {P A : α → Prop} {P' B : β → Prop} {P'' : γ → Prop} {d : α → ℝ} {d' : β → ℝ} {d'' : γ → ℝ}
  {S : HarderNarasimhanLattice P rk d} {T : HarderNarasimhanLattice P' rk d'} {U : HarderNarasimhanLattice P'' rk d''} {m : α → β → γ} {a b c : α} {a' b' : β} {a'' b'' : γ} {s t : ℝ}

structure Adds (S : HarderNarasimhanLattice P rk d) (T : HarderNarasimhanLattice P' rk d') (U : HarderNarasimhanLattice P'' rk d'') (a b : α) (a' b' : β) (a'' b'' : γ) : Prop where
  left : Pair P a b
  right : Pair P' a' b'
  pair : Pair P'' a'' b''
  rk_eq : rk b'' - rk a'' = (rk b - rk a) * (rk b' - rk a')
  degree_eq : d'' b'' - d'' a'' = (rk b' - rk a') * (d b - d a) + (rk b - rk a) * (d' b' - d' a')
  law_eq : U.law a'' b'' = S.law a b ∗ T.law a' b'

structure Product (S : HarderNarasimhanLattice P rk d) (T : HarderNarasimhanLattice P' rk d') (U : HarderNarasimhanLattice P'' rk d'') (A : α → Prop) (B : β → Prop) (m : α → β → γ) : Prop where
  left {a b : α} : Pair A a b → Pair P a b ∧ ∀ t, A (S.step a b t)
  right {a b : β} : Pair B a b → Pair P' a b ∧ ∀ t, B (T.step a b t)
  inf (a b : α) (a' b' : β) : m a a' ⊓ m b b' = m (a ⊓ b) (a' ⊓ b')
  apply {a : α} {b : β} : A a → B b → P'' (m a b) ∧ rk (m a b) = rk a * rk b ∧ d'' (m a b) = rk b * d a + rk a * d' b
  degree {a b : α} {a' b' : β} : Pair A a b → Pair B a' b' → d'' (m a b' ⊔ m b a') = d'' (m a b') + d'' (m b a') - d'' (m a a')
  le {a b : α} {a' b' : β} (s t : ℝ) : Pair A a b → Pair B a' b' → S.Le a b s → T.Le a' b' t → U.Le (m a b' ⊔ m b a') (m b b') (s + t)

theorem integrable_conv {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : Integrable (fun x => x) μ) (h' : Integrable (fun x => x) ν) :
    Integrable (fun x => x) (μ ∗ ν) := (integrable_map_measure (by fun_prop) (by fun_prop)).2 ((h.comp_fst ν).add (h'.comp_snd μ))

variable [S.IsComplete] [T.IsComplete] [U.IsComplete]

theorem integrable_h0 (h : Pair P a b) (h' : Pair P' a' b') (w : ℝ) : Integrable (fun x => T.h0 a' b' (x + w)) (S.law a b) := by
  refine ((integrable_const (T.h0 a' b' w)).add ((S.integrable_law h (S.saturated a b)).abs.const_mul (rk b' - rk a'))).mono'
    ((T.continuous_h0 h').comp (continuous_add_const w)).aestronglyMeasurable (.of_forall fun x => ?_)
  simpa [abs_of_nonneg (T.h0_nonneg h' _), add_comm] using le_of_abs_le (T.abs_h0_sub_le h' (x + w) w)

theorem integral_h0 (h : Pair P a b) (h' : Pair P' a' b') (w : ℝ) :
    ∫ x, T.h0 a' b' (x + w) ∂S.law a b = ∫ x, max (x + w) 0 ∂(S.law a b ∗ T.law a' b') := by
  rw [integral_conv (integrable_posPart_add (integrable_conv (S.integrable_law h (S.saturated _ _)) (T.integrable_law h' (T.saturated _ _))) w)]
  simp only [T.h0_eq_integral h' (T.saturated _ _)]; congr! 5; ring

namespace Product
variable (p : Product S T U A B m)
include p

theorem flip : Product T S U B A fun b a => m a b :=
  ⟨p.right, p.left, fun _ _ _ _ => p.inf .., fun h h' => by simp [p.apply h' h, mul_comm, add_comm],
    fun h h' => by rw [sup_comm, p.degree h' h, add_comm], fun s t h h' k k' => by rw [sup_comm, add_comm]; exact p.le t s h' h k' k⟩

theorem mono (l : a ≤ b) (l' : a' ≤ b') : m a a' ≤ m b b' := inf_eq_left.1 (by simp [p.inf, l, l'])

theorem pair (h : Pair A a b) (h' : Pair B a' b') : Pair P'' (m a b' ⊔ m b a') (m b b') :=
  ⟨U.sup (p.apply h.1 h'.2).1 (p.apply h.2 h'.1).1, (p.apply h.2 h'.2).1, sup_le (p.mono h.3 le_rfl) (p.mono le_rfl h'.3)⟩

theorem numbers (h : Pair A a b) (h' : Pair B a' b') : rk (m b b') - rk (m a b' ⊔ m b a') = (rk b - rk a) * (rk b' - rk a') ∧
    d'' (m b b') - d'' (m a b' ⊔ m b a') = (rk b' - rk a') * (d b - d a) + (rk b - rk a) * (d' b' - d' a') := by
  rw [eq_sub_of_add_eq (rk_sup_add_inf ..), p.degree h h', p.inf, inf_eq_left.2 h.3, inf_eq_right.2 h'.3]
  simp only [p.apply h.1 h'.1, p.apply h.1 h'.2, p.apply h.2 h'.1, p.apply h.2 h'.2]; constructor <;> ring

theorem alike (h : Pair A a b) (k : Pair A b c) (h' : Pair B a' b') :
    Alike U U (m a b' ⊔ m b a') (m b b') (m a b' ⊔ m c a') (m b b' ⊔ m c a') 1 := by
  have l := p.mono h.3 (le_refl b')
  have e : m b b' ⊔ (m a b' ⊔ m c a') = m b b' ⊔ m c a' := by order
  obtain ⟨r1, d1⟩ := p.numbers h h'
  obtain ⟨r2, d2⟩ := p.numbers k h'
  obtain ⟨r3, d3⟩ := p.numbers (h.trans k) h'
  refine U.mor_id.alike (p.pair h h') ⟨(p.pair (h.trans k) h').1, (p.pair k h').1, sup_le_sup_right l _⟩ e ?_ (by linarith)
  refine (eq_of_le_of_rk_le (le_inf (p.pair h h').3 (sup_le_sup_left (p.mono k.3 le_rfl) _)) ?_).symm
  have := rk_sup_add_inf (m b b') (m a b' ⊔ m c a')
  rw [e] at this; linarith

theorem bounds (h : Pair A a b) (k : Pair A b c) (h' : Pair B a' b') (w : ℝ) :
    U.h0 (m a b' ⊔ m b a') (m b b') w ≤ U.h0 (m a b' ⊔ m c a') (m c b') w ∧
    U.h0 (m a b' ⊔ m c a') (m c b') w ≤ U.h0 (m a b' ⊔ m b a') (m b b') w + U.h0 (m b b' ⊔ m c a') (m c b') w ∧
    (rk b' - rk a') * (d b - d a) + (rk b - rk a) * (d' b' - d' a' + w * (rk b' - rk a')) + U.h0 (m b b' ⊔ m c a') (m c b') w ≤
      U.h0 (m a b' ⊔ m c a') (m c b') w := by
  have e := p.alike h k h'
  rw [← one_mul (U.h0 _ (m b b') w), ← e.h0_eq]
  refine ⟨U.h0_sub_le e.target (p.pair k h') w, U.h0_subadd e.target (p.pair k h') w, ?_⟩
  have := U.h1_quot_le e.target (p.pair k h') w
  simp only [h1, p.numbers k h', p.numbers (h.trans k) h'] at this; linarith

theorem le_integral (h : Pair A a b) (h' : Pair B a' b') {g : ℝ → ℝ} {w K : ℝ} (i : Integrable g (S.law a b)) (hK : 0 ≤ K)
    (lip : ∀ s t, |g s - g t| ≤ K * |s - t|) (H : ∀ x y s, Pair A x y → S.Le x y s → U.h0 (m x b' ⊔ m y a') (m y b') w ≤ g s * (rk y - rk x)) :
    U.h0 (m a b' ⊔ m b a') (m b b') w ≤ ∫ x, g x ∂S.law a b := by
  obtain ⟨q, hA⟩ := p.left h
  have lo t : Pair A a (S.step a b t) := ⟨h.1, hA t, S.le_step q t⟩
  have hi t : Pair A (S.step a b t) b := ⟨hA t, h.2, S.step_le q t⟩
  have e t := p.alike (lo t) (hi t) h'
  have t1 := U.tendsto_h0_sub (p.pair h h') (U.saturated _ _) (l := atTop) (fun t => (e t).target) (fun t => (p.pair (hi t) h').3)
    (by simpa [(e _).rank_eq, p.numbers (lo _) h'] using ((S.tendsto_step_atTop q).sub_const (rk a)).mul_const (rk b' - rk a')) w
  have t2 := (((S.tendsto_step_atBot q).comp tendsto_neg_atTop_atBot).const_sub (rk b)).const_mul (g 0)
  have t3 := (t1.add t2).add (tendsto_integral_Ico i)
  simp only [(e _).h0_eq, sub_self, mul_zero, zero_add, Function.comp_def] at t3
  refine ge_of_tendsto t3 ((eventually_ge_atTop 0).mono fun n hn => ?_)
  have := sub_le_setIntegral (φ := fun t => U.h0 (m (S.step a b t) b' ⊔ m b a') (m b b') w) i hK lip (fun t s l => ⟨s, ⟨l, le_rfl⟩, by
    have k : Pair A (S.step a b s) (S.step a b t) := ⟨hA s, hA t, S.step_anti q l⟩
    rw [S.law_Ico q l]; linarith [(p.bounds k (hi t) h' w).2.1, H _ _ s k ((S.le_quot_step q s).sub (hi t).3)]⟩) (neg_le_self hn)
  linarith [(p.bounds (lo n) (hi n) h' w).2.1, H _ _ 0 (hi (-n)) ((S.le_quot_step q _).mono (S.step_mem q _) (by linarith))]

theorem h0_le (h : Pair A a b) (h' : Pair B a' b') (H : T.Le a' b' t) (w : ℝ) :
    U.h0 (m a b' ⊔ m b a') (m b b') w ≤ S.h0 a b (t + w) * (rk b' - rk a') := by
  have q := (p.left h).1
  have n := sub_nonneg.2 (rk_mono h'.3)
  rw [S.h0_eq_integral q (S.saturated _ _), ← integral_mul_const]
  refine p.le_integral h h' ((integrable_posPart_add (S.integrable_law q (S.saturated _ _)) _).mul_const _) n (fun u v => ?_) fun x y s k l => ?_
  · rw [← sub_mul, abs_mul, abs_of_nonneg n, mul_comm]; exact mul_le_mul_of_nonneg_left (by grind) n
  · refine ((p.le s t k h' l H).h0_le (p.pair k h') w).trans_eq ?_
    rw [(p.numbers k h').1, add_assoc]; ring

theorem h0_eq (h : Pair A a b) (h' : Pair B a' b') (w : ℝ) : U.h0 (m a b' ⊔ m b a') (m b b') w = ∫ x, T.h0 a' b' (x + w) ∂S.law a b := by
  obtain ⟨q, hA⟩ := p.left h
  obtain ⟨q', hB⟩ := p.right h'
  have i := integrable_h0 (S := S) (T := T) q q' w
  have lip s t : |T.h0 a' b' (s + w) - T.h0 a' b' (t + w)| ≤ (rk b' - rk a') * |s - t| := by simpa using T.abs_h0_sub_le q' (s + w) (t + w)
  refine (p.le_integral h h' i (T.rank_nonneg q') lip fun x y s k l => sup_comm (m x b') _ ▸ p.flip.h0_le h' k l w).antisymm ?_
  have lo t : Pair A a (S.step a b t) := ⟨h.1, hA t, S.le_step q t⟩
  let X := S.step a b
  let Y t := T.step a' b' (-(t + w))
  have hi t : Pair B (Y t) b' := ⟨hB _, h'.2, T.step_le q' _⟩
  let V t := U.h0 (m a b' ⊔ m (X t) (Y t)) (m (X t) b') w + (rk (Y t) - rk a') * S.h0 a b (-t) + (rk (X t) - rk a) * T.h0 a' b' (t + w)
  have eX t : S.h0 a b (-t) = d (X t) - d a - t * (rk (X t) - rk a) := S.h0_step q t
  have eY t : T.h0 a' b' (t + w) = d' (Y t) - d' a' - -(t + w) * (rk (Y t) - rk a') := by rw [← T.h0_step q', neg_neg]
  have sup {x y} (k : Pair A a x) {t} (l : Pair B y (Y t)) := (p.flip.bounds l (hi t) k w).2.2
  simp only [sup_comm _ (m a b')] at sup
  refine le_of_tendsto (tendsto_integral_Ico i) ((eventually_ge_atTop 0).mono fun n hn => ?_)
  have h1 := sub_le_setIntegral (φ := V) (g := fun x => -T.h0 a' b' (x + w)) i.neg (T.rank_nonneg q')
    (fun s t => by rw [neg_sub_neg, abs_sub_comm]; exact lip s t) (fun t s l => ⟨t, ⟨le_rfl, l⟩, by
      have h1 := (p.bounds (b := X s) (c := X t) (lo s) ⟨hA s, hA t, S.step_anti q l⟩ (hi t) w).1
      have h2 := sup (x := X s) (lo s) (y := Y t) (t := s) ⟨hB _, hB _, T.step_anti q' (by linarith)⟩
      have h3 : t * (rk (X t) - rk (X s)) ≤ d (X t) - d (X s) := S.ge_step q t _ (S.step_mem q s) (lo s).3 (S.step_anti q l)
      have h4 : 0 ≤ rk (Y t) - rk a' := T.rank_nonneg (T.pair_step q' _)
      rw [show _ = rk (X t) - rk (X s) from S.law_Ico q l]; simp only [V, eX, eY]
      linarith [mul_le_mul_of_nonneg_left h3 h4]⟩) (neg_le_self hn)
  have h2 : 0 ≤ V n := add_nonneg (add_nonneg (U.h0_nonneg (p.pair (lo n) (hi n)) w) (mul_nonneg (T.rank_nonneg (T.pair_step q' _)) (S.h0_nonneg q _)))
    (mul_nonneg (S.rank_nonneg (S.pair_step q n)) (T.h0_nonneg q' _))
  have h3 : V (-n) ≤ U.h0 (m a b' ⊔ m b a') (m b b') w := by
    simp only [V, eX, eY]
    linarith [sup (x := X (-n)) (lo _) (t := -n) ⟨h'.1, hB _, T.le_step q' _⟩, (p.bounds (b := X (-n)) (lo _) ⟨hA _, h.2, S.step_le q _⟩ h' w).1]
  rw [integral_neg] at h1; linarith

theorem adds (h : Pair A a b) (h' : Pair B a' b') : Adds S T U a b a' b' (m a b' ⊔ m b a') (m b b') :=
  have q := (p.left h).1
  have q' := (p.right h').1
  ⟨q, q', p.pair h h', (p.numbers h h').1, (p.numbers h h').2, U.law_eq (p.pair h h') (U.saturated _ _)
    (integrable_conv (S.integrable_law q (S.saturated _ _)) (T.integrable_law q' (T.saturated _ _))) fun w => by rw [p.h0_eq h h', integral_h0 q q']⟩

end Product

namespace Adds
variable (p : Adds S T U a b a' b' a'' b'')
include p

theorem symm : Adds T S U a' b' a b a'' b'' :=
  ⟨p.right, p.left, p.pair, p.rk_eq.trans (mul_comm ..), p.degree_eq.trans (add_comm ..), p.law_eq.trans (Measure.conv_comm ..)⟩

theorem alike {δ : Type*} [Lattice δ] [OrderBot δ] [RankLattice δ] {Q : δ → Prop} {e : δ → ℝ} {V : HarderNarasimhanLattice Q rk e} [V.IsComplete] {x y}
    (k : Alike U V a'' b'' x y 1) : Adds S T V a b a' b' x y :=
  ⟨p.left, p.right, k.target, by simp [k.rank_eq, p.rk_eq], by simp [k.degree_eq, p.degree_eq], by simp [k.law_eq, p.law_eq]⟩

theorem h0_eq (w : ℝ) : U.h0 a'' b'' w = ∫ x, T.h0 a' b' (x + w) ∂S.law a b := by
  rw [U.h0_eq_integral p.pair (U.saturated _ _), p.law_eq, integral_h0 p.left p.right]

theorem ae {F G H : ℝ → Prop} (c : IsClosed {x | H x}) (hF : ∀ᵐ x ∂S.law a b, F x) (hG : ∀ᵐ x ∂T.law a' b', G x)
    (e : ∀ x y, F x → G y → H (x + y)) : ∀ᵐ x ∂U.law a'' b'', H x := by
  rw [p.law_eq, Measure.conv, ae_map_iff (by fun_prop) c.measurableSet]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hF, Measure.quasiMeasurePreserving_snd.ae hG] with x using e _ _

theorem le (H : S.Le a b s) (H' : T.Le a' b' t) : U.Le a'' b'' (s + t) :=
  (U.le_iff_ae p.pair (U.saturated _ _)).2 <| p.ae isClosed_Iic ((S.le_iff_ae p.left (S.saturated _ _)).1 H)
    ((T.le_iff_ae p.right (T.saturated _ _)).1 H') fun _ _ => add_le_add

theorem ge (H : S.QuotientSlopesGe a b s) (H' : T.QuotientSlopesGe a' b' t) : U.QuotientSlopesGe a'' b'' (s + t) :=
  (U.ge_iff_ae p.pair (U.saturated _ _)).2 <| p.ae isClosed_Ici ((S.ge_iff_ae p.left (S.saturated _ _)).1 H)
    ((T.ge_iff_ae p.right (T.saturated _ _)).1 H') fun _ _ => add_le_add

theorem h0_le_split (H : S.Le a b t) (s w : ℝ) :
    U.h0 a'' b'' w ≤ (rk b - rk a) * T.h0 a' b' (s + w) + (S.law a b).real (Ioi s) * T.h0 a' b' (t + w) := by
  have i := (integrable_const (μ := S.law a b) (T.h0 a' b' (t + w))).indicator (measurableSet_Ioi (a := s))
  rw [p.h0_eq, ← S.law_univ p.left, ← smul_eq_mul, ← smul_eq_mul, ← integral_const, ← integral_indicator_const _ measurableSet_Ioi,
    ← integral_add (integrable_const _) i]
  refine integral_mono_ae (integrable_h0 p.left p.right w) ((integrable_const _).add i) ?_
  filter_upwards [(S.le_iff_ae p.left (S.saturated _ _)).1 H] with x l
  simp only [indicator_apply, mem_Ioi]; split
  · exact le_add_of_nonneg_of_le (T.h0_nonneg p.right _) (T.h0_mono p.right (by linarith))
  · rw [add_zero]; exact T.h0_mono p.right (by linarith)

theorem h0_le_add (s w : ℝ) : U.h0 a'' b'' w ≤ (rk b - rk a) * T.h0 a' b' (s + w) + S.h0 a b (-s) * (rk b' - rk a') := by
  have i := (integrable_posPart_add (S.integrable_law p.left (S.saturated _ _)) (-s)).mul_const (rk b' - rk a')
  rw [p.h0_eq, ← S.law_univ p.left, ← smul_eq_mul, ← integral_const, S.h0_eq_integral p.left (S.saturated _ _), ← integral_mul_const,
    ← integral_add (integrable_const _) i]
  refine integral_mono (integrable_h0 p.left p.right w) ((integrable_const _).add i) fun x => ?_
  linarith [T.h0_mono p.right (show x + w ≤ s + w + max (x + -s) 0 by grind), T.h0_le_add p.right (show s + w ≤ s + w + max (x + -s) 0 by simp)]

theorem h0_le (H : S.Le a b s) (w : ℝ) : U.h0 a'' b'' w ≤ (rk b - rk a) * T.h0 a' b' (s + w) := by
  simpa [H.h0_eq p.left (add_neg_cancel s).le] using p.h0_le_add s w

theorem alike_of_constant (H : S.Le a b 0) (H' : S.QuotientSlopesGe a b 0) : Alike T U a' b' a'' b'' (rk b - rk a) := by
  refine ⟨p.right, p.pair, S.rank_nonneg p.left, p.rk_eq, ?_, fun w => ?_⟩
  · rw [p.degree_eq, show d b - d a = 0 by linarith [H b p.left.2 p.left.3 le_rfl, H' a p.left.1 le_rfl p.left.3]]; ring
  rw [p.h0_eq, ← S.law_univ p.left, ← smul_eq_mul, ← integral_const]; apply integral_congr_ae
  filter_upwards [(S.le_iff_ae p.left (S.saturated _ _)).1 H, (S.ge_iff_ae p.left (S.saturated _ _)).1 H'] with x l l'
  simp [l.antisymm l']

end Adds
end GaussianFoundations.HarderNarasimhanLattice
end
end

-- Slopes/TensorSlopes02.lean
section
noncomputable section
namespace GaussianFoundations
open Lin.Sub MeasureTheory
variable {L : Lin} [World L] {ι κ μ ν : Type} [Finite ι] [Finite κ] [Finite μ] [Finite ν] {X X' : L.Sub ι} {Y Y' : L.Sub κ} {Z Z' : L.Sub μ}
  {Q Q' R R' : L.Sub Unit} {a b : ℝ}

theorem deg_tens (D : ι → L.Div) (E : κ → L.Div) (h : Bdl X) (h' : Bdl Y) (i : Indep X Y := by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))) :
    deg (fun p => D p.1 + E p.2) (X.tens Y) = rk Y * deg D X + rk X * deg E Y := let ⟨_, o, o'⟩ := i; World.deg_tens D E o o' h h'

theorem ht_tens (h : Bdl X) (h' : Bdl Y) (i : Indep X Y := by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))) : ht (X.tens Y) = rk Y * ht X + rk X * ht Y := by
  have := deg_tens 0 0 h h' i
  simp at this; linarith

theorem ht_inf_pow (h : Bdl X) (h' : Bdl Q) (i : Indep X Q := by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))) : ht (X ⊓ Q.pow ι) = rk Q * ht X + rk X * ht Q := by
  rw [← tens_unit, ht_reindex _ (Bdl.tens h h'), ht_tens h h']

theorem Indep.ht_inf (i : Indep R Q) (h : Bdl R) (h' : Bdl Q) : ht (R ⊓ Q) = rk Q * ht R + rk R * ht Q := by simpa using ht_inf_pow h h' i

theorem Indep.indep_hn_step (i' : Indep X' Y) (i : Indep X Y) (D : ι → L.Div) (h : IsSubbundlePair X' X) (a : ℝ) : Indep ((hn D).step X' X a) Y := by
  obtain ⟨S, o, o'⟩ : Indep (X'.prod X) Y := by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))
  exact ⟨S, on_harderNarasimhan_step₂ D h (by simpa using (On S).map (f := .fst) o) (by simpa using (On S).map (f := .snd) o) a, o'⟩

protected theorem Indep.step (i' : Indep X' Y) (i : Indep X Y) (h : IsSubbundlePair X' X) (a : ℝ) : Indep (step X' X a) Y := i'.indep_hn_step i 0 h a

theorem twisted_slopes_add_of_indep (D : ι → L.Div) (E : κ → L.Div) (h : IsSubbundlePair X' X) (h' : IsSubbundlePair Y' Y) (i : Indep (X'.prod X) (Y'.prod Y) := by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))) :
    HarderNarasimhanLattice.Adds (hn D) (hn E) (hn fun p => D p.1 + E p.2) X' X Y' Y (X'.tens Y ⊔ X.tens Y') (X.tens Y) := by
  obtain ⟨S, o, o'⟩ := i
  have W {X' X : L.Sub ι} {Y' Y : L.Sub κ} (h : HarderNarasimhanLattice.Pair (fun X => Bdl X ∧ On S X) X' X) (k : HarderNarasimhanLattice.Pair (fun Y => Bdl Y ∧ On Sᶜ Y) Y' Y) :=
    World.slopes_tens D E h.1.2 h.2.2 k.1.2 k.2.2 h.1.1 h.2.1 k.1.1 k.2.1 h.3 k.3
  have st {ι : Type} [Finite ι] (D : ι → L.Div) {S X' X} (h : HarderNarasimhanLattice.Pair (fun X : L.Sub ι => Bdl X ∧ On S X) X' X) :
      IsSubbundlePair X' X ∧ ∀ t, Bdl ((hn D).step X' X t) ∧ On S ((hn D).step X' X t) :=
    have q : IsSubbundlePair X' X := ⟨h.1.1, h.2.1, h.3⟩
    ⟨q, fun t => ⟨(hn D).step_mem q t, on_harderNarasimhan_step₂ D q h.1.2 h.2.2 t⟩⟩
  exact HarderNarasimhanLattice.Product.adds (m := tens) (A := fun X => Bdl X ∧ On S X) (B := fun Y => Bdl Y ∧ On Sᶜ Y)
    ⟨st D, st E, tens_inf_tens, fun h k => ⟨Bdl.tens h.1 k.1, Tensor.rk_tens h.2 k.2, World.deg_tens D E h.2 k.2 h.1 k.1⟩,
      fun h k => (W h k).1, fun s t h k => (W h k).2 s t⟩
    ⟨⟨h.1, by simpa using (On S).map (f := .fst) o⟩, ⟨h.2, by simpa using (On S).map (f := .snd) o⟩, h.3⟩
    ⟨⟨h'.1, by simpa using (On Sᶜ).map (f := .fst) o'⟩, ⟨h'.2, by simpa using (On Sᶜ).map (f := .snd) o'⟩, h'.3⟩

theorem twisted_slopes_add_pow_of_indep (D : ι → L.Div) (h : IsSubbundlePair X' X) (h' : IsSubbundlePair Q' Q) (i : Indep (X'.prod X) (Q'.prod Q) := by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))) :
    HarderNarasimhanLattice.Adds (hn D) (hn 0) (hn D) X' X Q' Q (X' ⊓ Q.pow ι ⊔ X ⊓ Q'.pow ι) (X ⊓ Q.pow ι) := by
  have p := twisted_slopes_add_of_indep D 0 h h' i
  rw [show (fun p : ι × Unit => D p.1 + (0 : Unit → L.Div) p.2) = fun p => D (Equiv.prodPUnit ι p) by simp] at p
  simpa only [reindex_sup, tens_unit] using p.alike (hn_scales_reindex_one (.prodPUnit ι) D p.pair).toAlike

abbrev Adds (X' X : L.Sub ι) (Y' Y : L.Sub κ) (Z' Z : L.Sub μ) : Prop := HarderNarasimhanLattice.Adds (hn 0) (hn 0) (hn 0) X' X Y' Y Z' Z

namespace Adds
variable (p : Adds X' X Y' Y Z' Z)
include p

theorem symm : Adds Y' Y X' X Z' Z := HarderNarasimhanLattice.Adds.symm p
theorem isSubbundlePair_tensor : IsSubbundlePair Z' Z := p.pair
theorem alike {U' U : L.Sub ν} (k : Alike Z' Z U' U 1) : Adds X' X Y' Y U' U := HarderNarasimhanLattice.Adds.alike p k
theorem slopes_eq : slopes Z' Z = slopes X' X ∗ slopes Y' Y := p.law_eq
theorem ht_eq : ht Z' - ht Z = (rk Y - rk Y') * (ht X' - ht X) + (rk X - rk X') * (ht Y' - ht Y) := by
  simpa only [deg_zero, neg_sub_neg] using p.degree_eq
theorem le (H : SlopesLe 0 X' X a) (H' : SlopesLe 0 Y' Y b) : SlopesLe 0 Z' Z (a + b) := HarderNarasimhanLattice.Adds.le p H H'
theorem ge (H : SlopesGe 0 X' X a) (H' : SlopesGe 0 Y' Y b) : SlopesGe 0 Z' Z (a + b) := HarderNarasimhanLattice.Adds.ge p H H'
theorem h0_eq (w : ℝ) : h0 Z' Z w = ∫ x, h0 Y' Y (x + w) ∂slopes X' X := HarderNarasimhanLattice.Adds.h0_eq p w
theorem h0_le (H : SlopesLe 0 X' X a) (w : ℝ) : h0 Z' Z w ≤ (rk X - rk X') * h0 Y' Y (a + w) := HarderNarasimhanLattice.Adds.h0_le p H w

theorem h0_le_add (a w : ℝ) : h0 Z' Z w ≤ (rk X - rk X') * h0 Y' Y (a + w) + h0 X' X (-a) * (rk Y - rk Y') := HarderNarasimhanLattice.Adds.h0_le_add p a w

theorem h0_le_split (H : SlopesLe 0 X' X b) (a w : ℝ) :
    h0 Z' Z w ≤ (rk X - rk X') * h0 Y' Y (a + w) + (slopes X' X).real (.Ioi a) * h0 Y' Y (b + w) := HarderNarasimhanLattice.Adds.h0_le_split p H a w

theorem alike_right (n' : Neutral X') (n : Neutral X) : Alike Y' Y Z' Z (rk X - rk X') :=
  p.alike_of_constant (slopesLe_neutral n' X) (slopesGe_neutral n X')
theorem alike_left (n' : Neutral Y') (n : Neutral Y) : Alike X' X Z' Z (rk Y - rk Y') := p.symm.alike_right n' n

end Adds

theorem adds_tens (h : IsSubbundlePair X' X) (h' : IsSubbundlePair Y' Y) (i : Indep (X'.prod X) (Y'.prod Y) := by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))) :
    Adds X' X Y' Y (X'.tens Y ⊔ X.tens Y') (X.tens Y) := by
  have p := twisted_slopes_add_of_indep 0 0 h h' i
  rwa [show (fun p : ι × κ => (0 : ι → L.Div) p.1 + (0 : κ → L.Div) p.2) = 0 from funext fun _ => add_zero 0] at p

theorem adds_tens_sub (h : IsSubbundlePair X' X) (h' : Bdl Y) (i : Indep (X'.prod X) Y := by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))) : Adds X' X ⊥ Y (X'.tens Y) (X.tens Y) := by
  simpa using adds_tens h (isSubbundlePair_bot h') ((Apart _).prod (Apart _).bot i.symm.apart).symm

theorem adds_sub_tens (h : Bdl X) (h' : IsSubbundlePair Y' Y) (i : Indep X (Y'.prod Y) := by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))) : Adds ⊥ X Y' Y (X.tens Y') (X.tens Y) := by
  simpa using adds_tens (isSubbundlePair_bot h) h' ((Apart _).prod (Apart _).bot i.apart)

theorem adds_tens_quot (h : Bdl X) (h' : Bdl Y) (i : Indep X Y := by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))) : Adds X ⊤ Y ⊤ (X.left κ ⊔ Y.right ι) ⊤ := by
  simpa using adds_tens (isSubbundlePair_top h) (isSubbundlePair_top h')

theorem adds_pow (h : IsSubbundlePair X' X) (h' : IsSubbundlePair Q' Q) (i : Indep (X'.prod X) (Q'.prod Q) := by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))) :
    Adds X' X Q' Q (X' ⊓ Q.pow ι ⊔ X ⊓ Q'.pow ι) (X ⊓ Q.pow ι) := twisted_slopes_add_pow_of_indep 0 h h' i

theorem adds_pow_sub (h : IsSubbundlePair X' X) (h' : Bdl Q) (i : Indep (X'.prod X) Q := by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))) : Adds X' X ⊥ Q (X' ⊓ Q.pow ι) (X ⊓ Q.pow ι) := by
  simpa using adds_pow h (isSubbundlePair_bot h') ((Apart _).prod (Apart _).bot i.symm.apart).symm

theorem adds_pow_quot (h : IsSubbundlePair X' X) (h' : Bdl Q) (i : Indep (X'.prod X) Q := by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))) : Adds X' X Q ⊤ (X' ⊔ X ⊓ Q.pow ι) X := by
  simpa using adds_pow h (isSubbundlePair_top h') ((Apart _).prod i.symm.apart (Apart _).top).symm

theorem ht_sup_pow (h : Bdl X) (h' : Bdl Q) (i : Indep X Q := by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))) : ht (X ⊔ Q.pow ι) = (1 - rk Q) * ht X + (Nat.card ι - rk X) * ht Q := by
  simpa using (adds_pow_quot (isSubbundlePair_top h) h').ht_eq

theorem adds_layer (h : IsSubbundlePair X' X) (h' : IsSubbundlePair Q' Q) (i : Indep (X'.prod X) (Q'.prod Q) := by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))) :
    Adds X' X Q' Q (Q'.pow ι ⊔ X' ⊓ Q.pow ι) (Q'.pow ι ⊔ X ⊓ Q.pow ι) := by
  obtain ⟨S, o, o'⟩ := i
  have o1 := (On S).map (f := .fst) o; have o2 := (On S).map (f := .snd) o
  have o3 := (On Sᶜ).map (f := .fst) o'; have o4 := (On Sᶜ).map (f := .snd) o'
  simp only [map_fst_prod, map_snd_prod] at o1 o2 o3 o4
  have p := adds_pow h h' ⟨S, o, o'⟩
  have p1 := adds_pow (isSubbundlePair_top h.1) h' ⟨S, by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))), o'⟩
  have p2 := adds_pow (isSubbundlePair_top h.2) h' ⟨S, by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))), o'⟩
  simp only [top_inf_eq, sup_comm _ (Q'.pow ι)] at p1 p2
  have l := h.3
  have l' := (h'.pow ι).3
  have e : X ⊓ Q.pow ι ⊔ (Q'.pow ι ⊔ X' ⊓ Q.pow ι) = Q'.pow ι ⊔ X ⊓ Q.pow ι := by order
  refine p.alike (alike_of_sup_inf p.isSubbundlePair_tensor ⟨p1.isSubbundlePair_tensor.1, p2.isSubbundlePair_tensor.1, by gcongr⟩ e (eq_of_le_of_rk_le (by order) ?_).symm
    (by linarith [p.ht_eq, p1.ht_eq, p2.ht_eq]))
  have := rk_sup_add_inf (X ⊓ Q.pow ι) (Q'.pow ι ⊔ X' ⊓ Q.pow ι)
  rw [e] at this; linarith [p.rk_eq, p1.rk_eq, p2.rk_eq]

theorem adds_sup_pow (h : IsSubbundlePair X' X) (h' : Bdl Q) (i : Indep (X'.prod X) Q := by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))) : Adds X' X Q ⊤ (X' ⊔ Q.pow ι) (X ⊔ Q.pow ι) := by
  simpa [sup_comm (Q.pow ι)] using adds_layer h (isSubbundlePair_top h') ((Apart _).prod i.symm.apart (Apart _).top).symm

theorem adds_inf (h : IsSubbundlePair R' R) (h' : IsSubbundlePair Q' Q) (i : Indep (R'.prod R) (Q'.prod Q) := by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))) : Adds R' R Q' Q (R' ⊓ Q ⊔ R ⊓ Q') (R ⊓ Q) := by
  simpa using adds_pow h h' i

theorem adds_sub_sub (h : Bdl R) (h' : Bdl Q) (i : Indep R Q := by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))) : Adds ⊥ R ⊥ Q ⊥ (R ⊓ Q) := by
  simpa using adds_inf (isSubbundlePair_bot h) (isSubbundlePair_bot h')

theorem adds_quot_quot (h : Bdl R) (h' : Bdl Q) (i : Indep R Q := by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))) : Adds R ⊤ Q ⊤ (R ⊔ Q) ⊤ := by
  simpa using adds_inf (isSubbundlePair_top h) (isSubbundlePair_top h')

theorem Indep.ht_sup (i : Indep R Q) (h : Bdl R) (h' : Bdl Q) : ht (R ⊔ Q) = (1 - rk Q) * ht R + (1 - rk R) * ht Q := by
  simpa using ht_sup_pow h h' i

theorem hn_scales_inf_pow_of_neutral (D : ι → L.Div) (h : IsSubbundlePair X' X) (n : Neutral Q) (i : Indep (X'.prod X) Q := by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))) :
    HarderNarasimhanLattice.Alike (hn D) (hn D) X' X (X' ⊓ Q.pow ι) (X ⊓ Q.pow ι) (rk Q) := by
  simpa using (twisted_slopes_add_pow_of_indep D h (isSubbundlePair_bot n.1) ((Apart _).prod (Apart _).bot i.symm.apart).symm).symm.alike_of_constant
    (slopesLe_bot Q) (slopesGe_neutral n ⊥)

theorem alike_inf_pow (h : IsSubbundlePair X' X) (n : Neutral Q) (i : Indep (X'.prod X) Q := by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))) : Alike X' X (X' ⊓ Q.pow ι) (X ⊓ Q.pow ι) (rk Q) :=
  hn_scales_inf_pow_of_neutral 0 h n i

theorem alike_tens (h : IsSubbundlePair X' X) (n : Neutral Y) (i : Indep (X'.prod X) Y := by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))) : Alike X' X (X'.tens Y) (X.tens Y) (rk Y) := by
  simpa using (adds_tens_sub h n.1 i).alike_left Neutral.bot n

theorem alike_tens' (n : Neutral X) (h : IsSubbundlePair Y' Y) (i : Indep X (Y'.prod Y) := by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))) : Alike Y' Y (X.tens Y') (X.tens Y) (rk X) := by
  simpa using (adds_sub_tens n.1 h i).alike_right Neutral.bot n

theorem alike_left (κ : Type) [Finite κ] (h : IsSubbundlePair X' X) : Alike X' X (X'.left κ) (X.left κ) (Nat.card κ) := by
  simpa using alike_tens (κ := κ) h Neutral.top .top_right
theorem alike_right (κ : Type) [Finite κ] (h : IsSubbundlePair X' X) : Alike X' X (X'.right κ) (X.right κ) (Nat.card κ) := by
  simpa using alike_tens' (ι := κ) Neutral.top h .top_left
theorem alike_pow (κ : Type) [Finite κ] (h : IsSubbundlePair Q' Q) : Alike Q' Q (Q'.pow κ) (Q.pow κ) (Nat.card κ) := by
  simpa only [← pow_eq_right, one_mul] using (alike_right κ h).trans (alike_reindex (.prodPUnit κ) (alike_right κ h).target)

theorem step_tens (h : IsSubbundlePair X' X) (n : Neutral Y) (a : ℝ) (i' : Indep X' Y := by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))) (i : Indep X Y := by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))) :
    step (X'.tens Y) (X.tens Y) a = (step X' X a).tens Y := by
  have j := i'.step i h a
  refine (alike_tens h n).step_eq_of (Bdl.tens (bundle_step h a) n.1) (tens_mono (le_step h a) le_rfl) (tens_mono (step_le h a) le_rfl) ?_ ?_ <;>
    simp only [deg_zero, hn_zero_step_eq_step, rk_tens j, rk_tens i', ht_tens (bundle_step h a) n.1 j, ht_tens h.1 n.1 i', n.2] <;> ring

theorem step_inf_pow (h : IsSubbundlePair X' X) (n : Neutral Q) (a : ℝ) (i' : Indep X' Q := by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))) (i : Indep X Q := by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))) :
    step (X' ⊓ Q.pow ι) (X ⊓ Q.pow ι) a = step X' X a ⊓ Q.pow ι := by
  simp only [← tens_unit, step_reindex (h.tens (.refl n.1)), step_tens h n a]

theorem step_left (h : IsSubbundlePair X' X) (a : ℝ) : step (X'.left κ) (X.left κ) a = (step X' X a).left κ := by
  simpa using step_tens (κ := κ) h Neutral.top a
theorem step_right (h : IsSubbundlePair X' X) (a : ℝ) : step (X'.right κ) (X.right κ) a = (step X' X a).right κ :=
  have := Fintype.ofFinite κ; step_pi (fun _ => h) a
theorem step_pow (h : IsSubbundlePair Q' Q) (a : ℝ) : step (Q'.pow κ) (Q.pow κ) a = (step Q' Q a).pow κ := by
  simp only [pow_eq_right, step_reindex (alike_right κ h).target, step_right h]

end GaussianFoundations
end
end

-- Slopes/FiniteProducts.lean
section
noncomputable section
namespace GaussianFoundations
open Lin.Sub MeasureTheory Finset
variable {L : Lin} [World L] {σ : Type*} {s : Finset σ} {Y Y' B : σ → L.Sub Unit} {a : σ → ℝ} {t : ℝ}

theorem pairwise_induction {r : σ → σ → Prop} {p : Finset σ → Prop} (i : Set.Pairwise s r) (empty : p ∅)
    (cons : ∀ k u (n : k ∉ u), k ∈ s → (∀ j ∈ u, j ∈ s) → (∀ j ∈ u, r j k) → p u → p (cons k u n)) : p s := by
  classical
  exact Finset.induction_on' s empty fun k u m l n h => by simpa using cons k u n m l (fun j hj => i (l hj) m (by grind)) h

theorem Indep.of_prod {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {X : L.Sub ι} {Y : L.Sub κ} {Z : L.Sub μ} (i : Indep (X.prod Y) Z) :
    Indep X Z ∧ Indep Y Z :=
  ⟨.of_apart (by simpa using (Apart Z).map (f := .fst) i), .of_apart (by simpa using (Apart Z).map (f := .snd) i)⟩

theorem adds_cons {k : σ} (n : k ∉ s) (hk : IsSubbundlePair (Y' k) (Y k)) (h : ∀ j ∈ s, IsSubbundlePair (Y' j) (Y j))
    (i : ∀ j ∈ s, Indep ((Y' j).prod (Y j)) ((Y' k).prod (Y k))) :
    Adds (Y' k) (Y k) (s.inf Y ⊓ s.sup Y') (s.inf Y) ((cons k s n).inf Y ⊓ (cons k s n).sup Y') ((cons k s n).inf Y) := by
  obtain ⟨i1, i2⟩ := (Indep.finsetInf fun j m => (i j m).of_prod.2).symm.of_prod
  obtain ⟨i3, i4⟩ := (Indep.finsetSup fun j m => (i j m).of_prod.1).symm.of_prod
  have b := (HarderNarasimhanLattice.Pair.finsetInf h).2
  have p := adds_inf hk ⟨Bdl.inf b (HarderNarasimhanLattice.Pair.finsetSup h).1, b, inf_le_left⟩ <| by
    generalize s.inf Y = A, s.sup Y' = A' at i1 i2 i3 i4 ⊢; (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))
  have e := layer_pow_inf i2.symm i1.symm i4.symm i3.symm hk.3
  simp only [pow_unit] at e
  rw [inf_cons, sup_cons]
  convert p using 1
  have l := hk.3
  have m1 := sup_inf_assoc_of_le (s.sup Y') l
  have m2 := sup_inf_assoc_of_le (Y' k) (show s.inf Y ⊓ s.sup Y' ⊓ Y k ≤ s.inf Y by order)
  order

section
variable (h : ∀ k ∈ s, IsSubbundlePair (Y' k) (Y k)) (i : Set.Pairwise s fun j k => Indep ((Y' j).prod (Y j)) ((Y' k).prod (Y k)))
include h i

theorem charFun_slopes_product (x : ℝ) : charFun (slopes (s.inf Y ⊓ s.sup Y') (s.inf Y)) x = ∏ k ∈ s, charFun (slopes (Y' k) (Y k)) x := by
  refine pairwise_induction (p := fun s => charFun (slopes (s.inf Y ⊓ s.sup Y') (s.inf Y)) x = ∏ k ∈ s, charFun (slopes (Y' k) (Y k)) x) i ?_
    fun k u n m l i ih => by rw [(adds_cons n (h k m) (fun j m => h j (l j m)) i).slopes_eq, charFun_conv, ih, prod_cons]
  have q := isSubbundlePair_bot (Bdl.top (L := L) (ι := Unit))
  rw [inf_empty, sup_empty, top_inf_eq, charFun_apply, integral_congr_ae (g := fun _ => 1)]
  · simp [slopes_univ q]
  filter_upwards [(slopesLe_iff_ae q).1 (slopesLe_bot _), (slopesGe_iff_ae q).1 (slopesGe_top _)] with y l l'
  simp [l.antisymm l']

theorem SlopesLe.product (H : ∀ k ∈ s, SlopesLe 0 (Y' k) (Y k) (a k)) : SlopesLe 0 (s.inf Y ⊓ s.sup Y') (s.inf Y) (∑ k ∈ s, a k) :=
  pairwise_induction (p := fun s => SlopesLe 0 (s.inf Y ⊓ s.sup Y') (s.inf Y) (∑ k ∈ s, a k)) i (by simpa using slopesLe_bot _)
    fun k u n m l i ih => by rw [sum_cons]; exact (adds_cons n (h k m) (fun j m => h j (l j m)) i).le (H k m) ih

theorem SlopesGe.product (H : ∀ k ∈ s, SlopesGe 0 (Y' k) (Y k) (a k)) : SlopesGe 0 (s.inf Y ⊓ s.sup Y') (s.inf Y) (∑ k ∈ s, a k) :=
  pairwise_induction (p := fun s => SlopesGe 0 (s.inf Y ⊓ s.sup Y') (s.inf Y) (∑ k ∈ s, a k)) i (slopesGe_top _)
    fun k u n m l i ih => by rw [sum_cons]; exact (adds_cons n (h k m) (fun j m => h j (l j m)) i).ge (H k m) ih

end

theorem slopes_product [Fintype σ] (h : ∀ k, IsSubbundlePair (Y' k) (Y k)) (i : Pairwise fun j k => Indep ((Y' j).prod (Y j)) ((Y' k).prod (Y k))) :
    slopes (univ.inf Y ⊓ univ.sup Y') (univ.inf Y) = (Measure.pi fun k => slopes (Y' k) (Y k)).map fun x => ∑ k, x k := by
  refine Measure.ext_of_charFun (funext fun x => ?_)
  rw [charFun_slopes_product (fun k _ => h k) (i.set_pairwise _)]
  simp only [charFun_apply_real]
  rw [integral_map (by fun_prop) (by fun_prop), ← integral_fintype_prod_eq_prod]
  simp [mul_sum, sum_mul, Complex.exp_sum]

theorem Indep.prod_bot {R Q : L.Sub Unit} (i : Indep R Q) : Indep ((⊥ : L.Sub Unit).prod R) ((⊥ : L.Sub Unit).prod Q) := by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))
theorem Indep.prod_top {R Q : L.Sub Unit} (i : Indep R Q) : Indep (R.prod (⊤ : L.Sub Unit)) (Q.prod (⊤ : L.Sub Unit)) := by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))

theorem slopes_finsetInf [Fintype σ] (h : ∀ k, Bdl (B k)) (i : Pairwise fun j k => Indep (B j) (B k)) :
    slopes ⊥ (univ.inf B) = (Measure.pi fun k => slopes ⊥ (B k)).map fun x => ∑ k, x k := by
  simpa using slopes_product (fun k => isSubbundlePair_bot (h k)) fun _ _ n => (i n).prod_bot

theorem slopes_finsetSup [Fintype σ] (h : ∀ k, Bdl (B k)) (i : Pairwise fun j k => Indep (B j) (B k)) :
    slopes (univ.sup B) ⊤ = (Measure.pi fun k => slopes (B k) ⊤).map fun x => ∑ k, x k := by
  simpa using slopes_product (fun k => isSubbundlePair_top (h k)) fun _ _ n => (i n).prod_top

variable (h : ∀ k ∈ s, Bdl (B k)) (i : Set.Pairwise s fun j k => Indep (B j) (B k))
include h i

theorem SlopesLe.product_quot (H : ∀ k ∈ s, SlopesLe 0 (B k) ⊤ (a k)) : SlopesLe 0 (s.sup B) ⊤ (∑ k ∈ s, a k) := by
  simpa using SlopesLe.product (fun k m => isSubbundlePair_top (h k m)) (i.imp fun _ _ => .prod_top) H
theorem SlopesGe.product_quot (H : ∀ k ∈ s, SlopesGe 0 (B k) ⊤ (a k)) : SlopesGe 0 (s.sup B) ⊤ (∑ k ∈ s, a k) := by
  simpa using SlopesGe.product (fun k m => isSubbundlePair_top (h k m)) (i.imp fun _ _ => .prod_top) H
theorem SlopesLe.product_sub (H : ∀ k ∈ s, SlopesLe 0 ⊥ (B k) (a k)) : SlopesLe 0 ⊥ (s.inf B) (∑ k ∈ s, a k) := by
  simpa using SlopesLe.product (fun k m => isSubbundlePair_bot (h k m)) (i.imp fun _ _ => .prod_bot) H
theorem SlopesGe.product_sub (H : ∀ k ∈ s, SlopesGe 0 ⊥ (B k) (a k)) : SlopesGe 0 ⊥ (s.inf B) (∑ k ∈ s, a k) := by
  simpa using SlopesGe.product (fun k m => isSubbundlePair_bot (h k m)) (i.imp fun _ _ => .prod_bot) H

omit h i in
private theorem leibniz [DecidableEq σ] {k} (n : k ∉ s) (r e : σ → ℝ) : ∑ j ∈ cons k s n, (∏ l ∈ (cons k s n).erase j, r l) * e j =
    (∏ l ∈ s, r l) * e k + r k * ∑ j ∈ s, (∏ l ∈ s.erase j, r l) * e j := by
  rw [sum_cons, erase_cons, mul_sum]; congr! 2 with j m
  rw [erase_cons_of_ne n (by grind), prod_cons, mul_assoc]

theorem ht_finsetInf_indep [DecidableEq σ] : ht (s.inf B) = ∑ k ∈ s, (∏ j ∈ s.erase k, rk (B j)) * ht (B k) :=
  pairwise_induction (p := fun s => ht (s.inf B) = ∑ k ∈ s, (∏ j ∈ s.erase k, rk (B j)) * ht (B k)) i (by simp) fun k u n m l j ih => by
    rw [leibniz, inf_cons, (Indep.finsetInf j).symm.ht_inf (h k m) (Bdl.finsetInf fun j m => h j (l j m)), ih, rk_finsetInf_indep (i.mono l)]

theorem ht_finsetSup_indep [DecidableEq σ] : ht (s.sup B) = ∑ k ∈ s, (∏ j ∈ s.erase k, (1 - rk (B j))) * ht (B k) :=
  pairwise_induction (p := fun s => ht (s.sup B) = ∑ k ∈ s, (∏ j ∈ s.erase k, (1 - rk (B j))) * ht (B k)) i (by simp) fun k u n m l j ih => by
    rw [leibniz, sup_cons, (Indep.finsetSup j).symm.ht_sup (h k m) (Bdl.finsetSup fun j m => h j (l j m)), ih, rk_finsetSup_indep (i.mono l),
      sub_sub_cancel]

theorem ht_finsetSup_copies {r e : ℝ} (hr : ∀ k ∈ s, rk (B k) = r) (he : ∀ k ∈ s, ht (B k) = e) : ht (s.sup B) = #s * (1 - r) ^ (#s - 1) * e := by
  classical
  rw [ht_finsetSup_indep h i, mul_assoc, ← nsmul_eq_mul]
  exact sum_eq_card_nsmul fun k m => by rw [he k m, prod_eq_pow_card fun j m => by rw [hr j (mem_of_mem_erase m)], card_erase_of_mem m]

theorem ht_finsetInf_copies {r e : ℝ} (hr : ∀ k ∈ s, rk (B k) = r) (he : ∀ k ∈ s, ht (B k) = e) : ht (s.inf B) = #s * r ^ (#s - 1) * e := by
  classical
  rw [ht_finsetInf_indep h i, mul_assoc, ← nsmul_eq_mul]
  exact sum_eq_card_nsmul fun k m => by rw [he k m, prod_eq_pow_card fun j m => hr j (mem_of_mem_erase m), card_erase_of_mem m]

omit i in
theorem ht_atLeast_insert [DecidableEq σ] {k} (n : k ∉ s) (hk : Bdl (B k)) (i : ∀ j ∈ s, Indep (B j) (B k)) (r : ℕ) :
    ht (atLeast (insert k s) B (r + 1)) = (1 - rk (B k)) * ht (atLeast s B (r + 1)) + rk (B k) * ht (atLeast s B r) +
      (rk (atLeast s B r) - rk (atLeast s B (r + 1))) * ht (B k) := by
  have := (adds_pow_quot ⟨Bdl.atLeast h, Bdl.atLeast h, atLeast_antitone s B (r.le_add_right 1)⟩ hk
    ((Apart _).prod (Indep.atLeast i) (Indep.atLeast i))).ht_eq
  rw [atLeast_insert_indep n i]
  simp at this; linarith

theorem ht_atLeast_le : ∀ r, ht (atLeast s B r) ≤ ∑ k ∈ s, ht (B k) := by
  classical
  refine pairwise_induction (p := fun s => ∀ r, ht (atLeast s B r) ≤ ∑ k ∈ s, ht (B k)) i (by rintro (_ | r) <;> simp) fun k u n m l i ih r => ?_
  have := ht_nonneg (h k m)
  rw [sum_cons, cons_eq_insert]
  obtain _ | r := r
  · simpa using add_le_add this (ih 0)
  rw [ht_atLeast_insert (fun j m => h j (l j m)) n (h k m) i]
  nlinarith [ih r, ih (r + 1), rk_nonneg (B k), rk_le_one (B k), rk_le_one (atLeast u B r), rk_nonneg (atLeast u B (r + 1))]

theorem SlopesGe.atLeast (H : ∀ k ∈ s, SlopesGe 0 ⊥ (B k) t) (r : ℕ) : SlopesGe 0 ⊥ (atLeast s B r) (r * t) := by
  rw [← Finset.sup_bot (s.powersetCard r)]
  refine .finsetSup (fun u m => ?_) fun u m => isSubbundlePair_bot (Bdl.finsetInf fun k l => h k ((mem_powersetCard.1 m).1 l))
  obtain ⟨l, rfl⟩ := mem_powersetCard.1 m
  simpa using SlopesGe.product_sub (fun k m => h k (l m)) (i.mono l) fun k m => H k (l m)

end GaussianFoundations
end
end

-- Galois/Field.lean
section
noncomputable section
namespace GaussianFoundations.Galois
open Lin.Sub Filter Topology
variable {K L Ω N : Lin} {ι κ : Type} [Finite ι] [Finite κ] {S : Set Site}

section
variable [Sited K] [Sited L] [Sited Ω] [Sited N]

structure Point (L Ω : Lin) [Sited L] [Sited Ω] extends Spec L Ω where
  map_perm {ι : Type} [Finite ι] (g) (X : L.Sub ι) : toFun (perm g X) = perm g (toFun X)

structure SitedFieldEmbedding (L Ω : Lin) [Sited L] [Sited Ω] extends Emb L Ω where
  map_perm {ι : Type} [Finite ι] (g) (X : L.Sub ι) : toFun (perm g X) = perm g (toFun X)

instance : CoeFun (Point L Ω) fun _ => ∀ {ι : Type} [Finite ι], L.Sub ι → Ω.Sub ι := ⟨fun φ => @Lax.toFun _ _ φ.toLax⟩
instance : CoeFun (SitedFieldEmbedding L Ω) fun _ => ∀ {ι : Type} [Finite ι], L.Sub ι → Ω.Sub ι := ⟨fun φ => @Lax.toFun _ _ φ.toLax⟩
@[simp] alias fgx40_1 := Point.map_perm
@[simp] alias fgx40_2 := SitedFieldEmbedding.map_perm

theorem Point.on (x : Point L Ω) {X : L.Sub ι} : On S X → On S (x X) :=
  fun ⟨T, l, c, h⟩ => ⟨T, l, c, fun g f => by rw [← x.map_perm, h g f]⟩

namespace SitedFieldEmbedding
variable (σ : SitedFieldEmbedding L Ω) {X : L.Sub ι}

theorem ext {σ τ : SitedFieldEmbedding L Ω} (h : ∀ (ι : Type) [Finite ι] (X : L.Sub ι), σ X = τ X) : σ = τ := by
  obtain ⟨⟨⟨⟨f⟩⟩⟩⟩ := σ; obtain ⟨⟨⟨⟨g⟩⟩⟩⟩ := τ
  obtain rfl : @f = @g := by funext ι _ X; exact h ι X
  rfl

def toPoint : Point L Ω := ⟨σ.toSpec, σ.map_perm⟩
def id (L : Lin) [Sited L] : SitedFieldEmbedding L L := ⟨.id L, fun _ _ => rfl⟩
def comp (σ : SitedFieldEmbedding L Ω) (i : SitedFieldEmbedding K L) : SitedFieldEmbedding K Ω := ⟨σ.toEmb.comp i.toEmb, by simp⟩

@[simp] theorem toPoint_apply : σ.toPoint X = σ X := rfl
@[simp] theorem id_apply : id L X = X := rfl
@[simp] theorem comp_apply (i : SitedFieldEmbedding K L) (X : K.Sub ι) : σ.comp i X = σ (i X) := rfl

@[simp] theorem on_iff : On S (σ X) ↔ On S X :=
  ⟨fun ⟨T, l, c, h⟩ => ⟨T, l, c, fun g f => σ.eq_iff.1 (by rw [σ.map_perm, h g f])⟩, σ.toPoint.on⟩

theorem on (h : On S X) : On S (σ X) := σ.on_iff.2 h

end SitedFieldEmbedding

structure SubField (L : Lin) [Sited L] extends Class L where
  closed : toClass.Closed
  perm_mem {ι : Type} [Finite ι] (g) {X : L.Sub ι} : Mem X → Mem (perm g X)

instance : CoeFun (SubField L) fun _ => ∀ {ι : Type} [Finite ι], L.Sub ι → Prop := ⟨fun F => @Class.Mem _ F.toClass⟩

namespace SubField
variable {F F' : SubField L} {X : L.Sub ι}

theorem ext (h : ∀ (ι : Type) [Finite ι] (X : L.Sub ι), F X ↔ F' X) : F = F' := by
  cases F; cases F'; congr; exact Class.ext h

instance : PartialOrder (SubField L) where
  le F F' := ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, F X → F' X
  le_refl _ _ _ _ h := h
  le_trans _ _ _ h h' _ _ _ x := h' (h x)
  le_antisymm _ _ h h' := ext fun _ _ _ => ⟨fun x => h x, fun x => h' x⟩

instance : InfSet (SubField L) where
  sInf s := ⟨⨅ F : s, F.1.toClass, Class.closed_iInf fun F => F.1.closed, fun g _ h =>
    Class.iInf_apply.2 fun F => F.1.perm_mem g (Class.iInf_apply.1 h F)⟩

@[simp] theorem sInf_apply {s : Set (SubField L)} : (sInf s) X ↔ ∀ F ∈ s, F X := Class.iInf_apply.trans Subtype.forall

instance instCompleteLattice : CompleteLattice (SubField L) where
  __ := completeLatticeOfInf (SubField L) fun _ =>
    ⟨fun F m => by intro ι _ X h; exact sInf_apply.1 h F m, fun _ h => by intro ι _ X x; exact sInf_apply.2 fun _ m => h m x⟩
  inf F F' := ⟨F.toClass ⊓ F'.toClass, F.closed.inf F'.closed, fun g _ h => ⟨F.perm_mem g h.1, F'.perm_mem g h.2⟩⟩
  inf_le_left _ _ _ _ _ h := h.1
  inf_le_right _ _ _ _ _ h := h.2
  le_inf _ _ _ h h' _ _ _ x := ⟨h x, h' x⟩
  top := ⟨⊤, Class.closed_top, fun _ _ h => h⟩
  le_top _ _ _ _ _ := trivial

@[simp] theorem top_apply : (⊤ : SubField L) X := trivial
@[simp] theorem inf_apply : (F ⊓ F') X ↔ F X ∧ F' X := .rfl
@[simp] theorem iInf_apply {I : Sort*} {F : I → SubField L} : (⨅ i, F i) X ↔ ∀ i, F i X := sInf_apply.trans Set.forall_mem_range
@[simp] theorem perm_iff (g) : F (perm g X) ↔ F X := ⟨fun h => by simpa using F.perm_mem g⁻¹ h, F.perm_mem g⟩
theorem mono (l : F ≤ F') (h : F X) : F' X := l h
theorem sup_left (h : F X) : (F ⊔ F') X := mono le_sup_left h
theorem sup_right (h : F' X) : (F ⊔ F') X := mono le_sup_right h
theorem mem_iSup {I : Sort*} {F : I → SubField L} (i) (h : F i X) : (⨆ i, F i) X := mono (le_iSup F i) h

def single (X : L.Sub ι) : SubField L := sInf {F | F X}

@[simp] theorem single_self (X : L.Sub ι) : single X X := sInf_apply.2 fun _ h => h
@[simp] theorem single_le : single X ≤ F ↔ F X := ⟨fun h => h (single_self X), fun h => sInf_le h⟩

theorem iSup_toClass {I : Sort*} (F : I → SubField L) : (⨆ i, F i).toClass = (⨆ i, (F i).toClass).closure := by
  have l i := (le_iSup (fun i => (F i).toClass) i).trans (Class.le_closure _)
  refine le_antisymm (iSup_le (f := F) (a := ⟨_, Class.closed_closure _, fun g _ h => ?_⟩) l)
    ((⨆ i, F i).closed.closure_le.2 (iSup_le fun i => le_iSup F i))
  exact ((Class.closed_closure _).preimage (perm g)).closure_le.2 (iSup_le fun i _ _ _ h => l i ((F i).perm_mem g h)) h

def preimage (σ : SitedFieldEmbedding K L) (F : SubField L) : SubField K :=
  ⟨F.toClass.preimage σ.toHom, F.closed.preimage σ.toEmb, by simp⟩

def image [Complete L] (σ : SitedFieldEmbedding L Ω) (F : SubField L) : SubField Ω :=
  ⟨F.toClass.image σ.toHom, F.closed.image σ.toEmb, fun g _ ⟨X, h, e⟩ => ⟨perm g X, by simp [h, e]⟩⟩

def equalizer (σ τ : SitedFieldEmbedding L Ω) : SubField L :=
  ⟨.equalizer σ.toHom τ.toHom, Class.closed_equalizer σ.toEmb τ.toEmb, by simp⟩

@[simp] theorem preimage_apply {σ : SitedFieldEmbedding K L} {X : K.Sub ι} : F.preimage σ X ↔ F (σ X) := .rfl
@[simp] theorem image_apply [Complete L] {σ : SitedFieldEmbedding L Ω} {Y : Ω.Sub ι} : F.image σ Y ↔ ∃ X, F X ∧ σ X = Y := .rfl
@[simp] theorem equalizer_apply {σ τ : SitedFieldEmbedding L Ω} : equalizer σ τ X ↔ σ X = τ X := .rfl

theorem gc [Complete L] (σ : SitedFieldEmbedding L Ω) : GaloisConnection (image σ) (preimage σ) := fun _ _ =>
  ⟨fun h _ _ X x => h ⟨X, x, rfl⟩, fun h _ _ _ ⟨_, x, e⟩ => e ▸ h x⟩

@[simp] theorem preimage_image [Complete L] (σ : SitedFieldEmbedding L Ω) : (F.image σ).preimage σ = F := by apply SubField.ext; intro ι _ X; simp

end SubField

namespace SitedFieldEmbedding
variable [Complete L] (σ : SitedFieldEmbedding L Ω)

def range : SubField Ω := .image σ ⊤

@[simp] theorem range_apply {Y : Ω.Sub ι} : σ.range Y ↔ ∃ X, σ X = Y := by simp [range]
theorem range_self (X : L.Sub ι) : σ.range (σ X) := by simp
theorem range_le {F : SubField Ω} : σ.range ≤ F ↔ ∀ ⦃ι : Type⦄ [Finite ι] (X : L.Sub ι), F (σ X) :=
  ⟨fun h _ _ X => h (σ.range_self X), fun h _ _ _ ⟨X, _, e⟩ => e ▸ h X⟩

theorem exists_lift (τ : SitedFieldEmbedding K Ω) (h : ∀ ⦃ι : Type⦄ [Finite ι] (X : K.Sub ι), σ.range (τ X)) :
    ∃ i : SitedFieldEmbedding K L, ∀ {ι : Type} [Finite ι] (X : K.Sub ι), σ (i X) = τ X := by
  choose f e using fun (ι : Type) [Finite ι] (X : K.Sub ι) => σ.range_apply.1 (h X)
  exact ⟨⟨⟨.mk' (f _) (by simp [← σ.eq_iff, -Emb.eq_iff, e]) (by simp [← σ.eq_iff, -Emb.eq_iff, e]) (by simp [← σ.eq_iff, -Emb.eq_iff, e]),
    fun X => (σ.rk_eq _).symm.trans ((congrArg rk (e _ X)).trans (τ.rk_eq X))⟩,
    fun g X => σ.eq_iff.1 (show σ (f _ _) = σ (perm g (f _ _)) by simp only [map_perm, e])⟩, e _⟩

end SitedFieldEmbedding
end

namespace SubField
variable [Tensor L] (F : SubField L)

def lin : Lin := F.toClass.lin

instance : Tensor F.lin := F.toClass.linTensor F.perm_mem
instance [Complete L] : Complete F.lin := F.toClass.complete_lin F.closed

def incl : SitedFieldEmbedding F.lin L := ⟨F.toClass.emb, F.toClass.incl_perm F.perm_mem⟩

@[simp] theorem incl_mem (X : F.lin.Sub ι) : F (F.incl X) := F.toClass.incl_mem X
theorem exists_incl {X : L.Sub ι} (h : F X) : ∃ Y, F.incl Y = X := ⟨_, F.toClass.incl_toLin X h⟩
@[simp] theorem range_incl [Complete L] : F.incl.range = F :=
  le_antisymm (F.incl.range_le.2 fun _ _ => F.incl_mem) fun _ _ _ h => F.incl.range_apply.2 (F.exists_incl h)

end SubField
end GaussianFoundations.Galois
end
end

-- Galois/Action.lean
section
noncomputable section
namespace GaussianFoundations.Galois
open Lin.Sub Filter Topology
variable {L : Lin} [Sited L] {ι : Type} [Finite ι] {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

structure Action (G : Type*) [Group G] [TopologicalSpace G] (L : Lin) [Sited L] where
  toFun : G → SitedFieldEmbedding L L
  one_apply {ι : Type} [Finite ι] (X : L.Sub ι) : toFun 1 X = X
  mul_apply {ι : Type} [Finite ι] (g h) (X : L.Sub ι) : toFun (g * h) X = toFun h (toFun g X)
  continuous {ι : Type} [Finite ι] (X : L.Sub ι) : Continuous fun g => toFun g X

instance : CoeFun (Action G L) fun _ => G → SitedFieldEmbedding L L := ⟨Action.toFun⟩

namespace Action
variable (ρ : Action G L) {X : L.Sub ι} {g : G}
@[simp] alias fgx41_1 := one_apply

@[simp] theorem inv_apply_apply : ρ g⁻¹ (ρ g X) = X := by simp [← mul_apply]
@[simp] theorem apply_inv_apply : ρ g (ρ g⁻¹ X) = X := by simp [← mul_apply]

def Faithful : Prop := ∀ g, (∀ (ι : Type) [Finite ι] (X : L.Sub ι), ρ g X = X) → g = 1

def fixedBy (s : Set G) : SubField L := ⨅ g ∈ s, .equalizer (ρ g) (.id L)
def fixed : SubField L := ρ.fixedBy .univ

@[simp] theorem fixedBy_apply {s : Set G} : ρ.fixedBy s X ↔ ∀ g ∈ s, ρ g X = X := by simp [fixedBy]
@[simp] theorem fixed_apply : ρ.fixed X ↔ ∀ g, ρ g X = X := by simp [fixed]

def fixing (F : SubField L) : Subgroup G where
  carrier := {g | ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, F X → ρ g X = X}
  one_mem' _ _ X _ := ρ.one_apply X
  mul_mem' h k _ _ X x := by rw [mul_apply, h x, k x]
  inv_mem' h _ _ X x := (congrArg (ρ _ ·) (h x)).symm.trans ρ.inv_apply_apply

theorem mem_fixing {F : SubField L} : g ∈ ρ.fixing F ↔ ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, F X → ρ g X = X := .rfl

theorem isClosed_fixing (F : SubField L) : IsClosed (ρ.fixing F : Set G) :=
  isClosed_of_closure_subset fun _ h _ _ X x =>
    closure_minimal (fun _ k => ρ.mem_fixing.1 k x) (isClosed_eq (ρ.continuous X) continuous_const) h

def comp (f : H →* G) (c : Continuous f) : Action H L := ⟨fun h => ρ (f h), by simp, by simp [mul_apply], fun X => (ρ.continuous X).comp c⟩
def restrict (H : Subgroup G) : Action H L := ρ.comp H.subtype continuous_subtype_val

@[simp] theorem comp_apply (f : H →* G) (c h) : ρ.comp f c h = ρ (f h) := rfl
@[simp] theorem restrict_apply (H : Subgroup G) (h : H) : ρ.restrict H h = ρ h := rfl
@[simp] theorem fixed_restrict (H : Subgroup G) : (ρ.restrict H).fixed = ρ.fixedBy H := by apply SubField.ext; intro _ _ _; simp

theorem Faithful.restrict {ρ : Action G L} (h : ρ.Faithful) (H : Subgroup G) : (ρ.restrict H).Faithful := fun g e => Subtype.ext (h g e)

theorem Faithful.eq {ρ : Action G L} (h : ρ.Faithful) {g k : G} (e : ∀ (ι : Type) [Finite ι] (X : L.Sub ι), ρ g X = ρ k X) : g = k :=
  mul_inv_eq_one.1 (h _ fun ι _ X => by simp [mul_apply, e])

def Tame (X : L.Sub ι) : Prop := ∀ ε > 0, ∃ Y, rk Y ≤ rk X + ε ∧ ∀ᶠ g in 𝓝 1, ρ g X ≤ Y

end Action

def SubField.IsGalois (K : SubField L) : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G) (_ : CompactSpace G) (_ : T2Space G) (ρ : Action G L),
    ρ.Faithful ∧ ρ.fixed = K

def NoSmallSubgroups (G : Type*) [Group G] [TopologicalSpace G] : Prop := ∃ V ∈ 𝓝 (1 : G), ∀ S : Subgroup G, (S : Set G) ⊆ V → S = ⊥

end GaussianFoundations.Galois
end
end

-- Galois/Label/Defs.lean
section
noncomputable section
namespace GaussianFoundations.Galois
open Lin.Sub MeasureTheory Equiv
variable {L L' : Lin} {ι : Type} [Finite ι] {T U G : Type*} [MeasurableSpace T] [MeasurableSpace U] [MeasurableSpace G]

structure Label (L : Lin) [Ranked L] (T : Type*) [MeasurableSpace T] where
  event : Set T → L.Sub Unit
  law : Measure T
  prob : IsProbabilityMeasure law
  union {V V'} : MeasurableSet V → MeasurableSet V' → event (V ∪ V') = event V ⊔ event V'
  rk_eq {V} : MeasurableSet V → rk (event V) = law.real V
  junk {V} : ¬MeasurableSet V → event V = ⊥

namespace Label
instance fgx42_1 : FoundationFieldType (@prob) := @prob

section
variable [Ranked L] [Ranked L']

instance : CoeFun (Label L T) fun _ => Set T → L.Sub Unit := ⟨event⟩

variable (u : Label L T) {V : Set U}

def In (P : Class L) : Prop := ∀ V, P (u V)

open Classical in
def map (f : T → U) (m : Measurable f := by fun_prop) : Label L U where
  event V := if MeasurableSet V then u (f ⁻¹' V) else ⊥
  law := u.law.map f
  prob := ⟨by simp [Measure.map_apply m]⟩
  union h h' := by simp [h, h', u.union (m h) (m h')]
  rk_eq h := by simp [h, u.rk_eq (m h), map_measureReal_apply m h]
  junk h := by simp [h]

def image (φ : Emb L L') : Label L' T :=
  ⟨fun V => φ (u V), u.law, u.prob, fun h h' => by simp [u.union h h'], fun h => by simp [u.rk_eq h], fun h => by simp [u.junk h]⟩

@[simp] theorem map_apply {f : T → U} {m} (h : MeasurableSet V) : u.map f m V = u (f ⁻¹' V) := by simp [map, h]
@[simp] theorem law_map {f : T → U} {m} : (u.map f m).law = u.law.map f := rfl
@[simp] theorem image_apply (φ : Emb L L') (V) : u.image φ V = φ (u V) := rfl
@[simp] theorem law_image (φ : Emb L L') : (u.image φ).law = u.law := rfl

def sum (A : SimpleFunc T (L.Sub ι)) : L.Sub ι := A.range.sup fun X => X ⊓ (u (A ⁻¹' {X})).pow ι

def integral (A : T → L.Sub ι) : L.Sub ι :=
  Classical.epsilon fun X => ∀ B : SimpleFunc T (L.Sub ι), Set.range B ⊆ Set.range A → dist X (u.sum B) = ∫ t, dist (A t) (B t) ∂u.law

def IsMul [Mul G] [MeasurableMul₂ G] (a b c : Label L G) : Prop :=
  ∃ w : Label L (G × G), w.map Prod.fst = a ∧ w.map Prod.snd = b ∧ w.map (fun p => p.1 * p.2) = c

end

variable [Sited L] [Mul G] [MeasurableMul₂ G]

structure IsCocycle (c : Label L G) (S : Set Site) (g : Perm Site) : Prop where
  countable : S.Countable
  disjoint : Disjoint S (g '' S)
  on : c.In (On (S ∪ g '' S))
  mul (h k : Perm Site) : (∀ s ∈ S, h s = g s ∧ k s = s ∧ h (g s) = k (g s)) → IsMul c (c.image (perm h)) (c.image (perm k))

def Solves (u c : Label L G) (S : Set Site) (g : Perm Site) : Prop := u.In (On S) ∧ IsMul c (u.image (perm g)) u

end Label

def Action.Normal [Sited L] [Group G] [TopologicalSpace G] (ρ : Action G L) (u : Label L G) : Prop :=
  ∀ g V, MeasurableSet V → ρ g (u V) = u ((· * g⁻¹) ⁻¹' V)

end GaussianFoundations.Galois
end
end

-- Galois/ConstantFieldAxioms.lean
section
noncomputable section
namespace GaussianFoundations.Galois
open Lin.Sub
variable {K L : Lin} {ι : Type} [Finite ι]

def turn (Θ : L.Sub (Unit ⊕ Unit)) (X : L.Sub ι) : L.Sub ι := pack (packAlong ι Θ) (X.left Unit)

@[simp] theorem map_turn (φ : Hom K L) (Θ) (X : K.Sub ι) : φ (turn Θ X) = turn (φ Θ) (φ X) := by simp [turn]

theorem mem_turn {Θ} {X : L.Sub ι} {y} : y ∈ turn Θ X ↔ ∃ x ∈ X, ∀ i, Sum.elim (fun _ => x i) (fun _ => y i) ∈ Θ := by
  simp only [turn, mem_pack, mem_packAlong, mem_left]
  exact ⟨fun ⟨x, h, e⟩ => ⟨_, h (), e⟩, fun ⟨x, h, e⟩ => ⟨fun p => x p.1, fun _ => h, e⟩⟩

namespace SubField
variable [Sited K] [Sited L] {k k' F F' : SubField L}

def HasPackings (k : SubField L) : Prop := ∀ (ι : Type) [Finite ι] [Nonempty ι], ∃ Φ : L.Sub (ι ⊕ Unit), IsPacking Φ ∧ k Φ

def Swaps (k F : SubField L) : Prop :=
  ∀ (g : Equiv.Perm Site) (R : Set Site), R.Countable → (∀ s ∈ R, g s = s) → ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, F X → ∀ ε > 0,
    ∃ Θ : L.Sub (Unit ⊕ Unit), k Θ ∧ On Rᶜ Θ ∧ IsPacking Θ ∧ dist (turn Θ X) (perm g X) < ε

structure Rich (F : SubField L) : Prop where
  packings : F.HasPackings
  swaps : F.Swaps F

theorem HasPackings.mono (h : k.HasPackings) (l : k ≤ k') : k'.HasPackings := fun ι _ _ => (h ι).imp fun _ m => ⟨m.1, l m.2⟩

theorem Swaps.mono (h : k.Swaps F) (l : k ≤ k') (l' : F' ≤ F) : k'.Swaps F' :=
  fun g R c f _ _ _ x ε p => (h g R c f (l' x) ε p).imp fun _ m => ⟨l m.1, m.2⟩

theorem Swaps.of_hasSwaps (h : k.toClass.HasSwaps) : k.Swaps F := by
  intro g R c f ι _ X _ ε p
  obtain ⟨θ, Θ, Y, m, o, e, y, d⟩ := h g R c f X ε p
  refine ⟨Θ, m, o, ⟨⟨⊤, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  · exact Lin.Sub.ext fun x => iff_of_true ⟨Sum.elim x fun _ => θ (x ()), (e _).2 rfl, by simp⟩ (by simp)
  · exact top_unique fun x _ => ⟨Sum.elim (fun _ => θ.symm (x ())) x, (e _).2 (by simp), by simp⟩
  · refine bot_unique fun x => ?_
    simp +contextual [e, funext_iff, Unique.forall_iff]
  · refine bot_unique fun x => ?_
    simp +contextual [e, funext_iff, Unique.forall_iff]
  · convert d; apply GaussianFoundations.Lin.Sub.ext; intro z
    simp only [mem_turn, e, Sum.elim_inr, Sum.elim_inl]
    exact ⟨fun ⟨x, h, q⟩ => funext q ▸ (y x).1 h, fun h => ⟨fun i => θ.symm (z i), by simpa [y] using h, by simp⟩⟩

theorem Rich.of_hasSwaps (p : k.HasPackings) (h : k.toClass.HasSwaps) (l : k ≤ F) : F.Rich :=
  ⟨p.mono l, (Swaps.of_hasSwaps h).mono l le_rfl⟩

variable [Complete L] (σ : SitedFieldEmbedding L K)

theorem HasPackings.image (h : k.HasPackings) : (k.image σ).HasPackings :=
  fun ι _ _ => let ⟨Φ, p, m⟩ := h ι; ⟨σ Φ, p.hom σ.toHom, Φ, m, rfl⟩

theorem Swaps.image (h : k.Swaps F) : (k.image σ).Swaps (F.image σ) := by
  rintro g R c f ι _ _ ⟨X, x, rfl⟩ ε p
  obtain ⟨Θ, m, o, q, d⟩ := h g R c f x ε p
  exact ⟨σ Θ, ⟨Θ, m, rfl⟩, σ.on o, q.hom σ.toHom, by rwa [← map_turn, ← σ.map_perm, σ.dist_eq]⟩

theorem Rich.image (h : F.Rich) : (F.image σ).Rich := ⟨h.1.image σ, h.2.image σ⟩

omit [Complete L] in
theorem isPacking_of_emb {Φ : L.Sub (ι ⊕ Unit)} (h : IsPacking (σ Φ)) : IsPacking Φ :=
  ⟨⟨packBase Φ, σ.eq_iff.1 (by simpa using h.packs.map_fst)⟩, σ.eq_iff.1 (by simpa using h.target),
    σ.eq_iff.1 (by simpa using h.functional), σ.eq_iff.1 (by simpa using h.injective)⟩

theorem HasPackings.of_image (h : (k.image σ).HasPackings) : k.HasPackings := fun ι _ _ => by
  obtain ⟨_, p, Φ, m, rfl⟩ := h ι; exact ⟨Φ, isPacking_of_emb σ p, m⟩

theorem Swaps.of_image (h : (k.image σ).Swaps (F.image σ)) : k.Swaps F := by
  intro g R c f ι _ X x ε p
  obtain ⟨_, ⟨Θ, m, rfl⟩, o, q, d⟩ := h g R c f ⟨X, x, rfl⟩ ε p
  exact ⟨Θ, m, σ.on_iff.1 o, isPacking_of_emb σ q, by rwa [← map_turn, ← σ.map_perm, σ.dist_eq] at d⟩

theorem Rich.of_image (h : (F.image σ).Rich) : F.Rich := ⟨h.1.of_image σ, h.2.of_image σ⟩

end SubField
end GaussianFoundations.Galois
end
end

-- Galois/Defs.lean
section
noncomputable section
namespace GaussianFoundations.Galois
open Lin.Sub Filter Topology Equiv
variable {Ω Ω' Ω'' : Lin} {ι : Type} [Finite ι] {G : Type*} [Group G] [TopologicalSpace G]

section
variable [Sited Ω] [Sited Ω'] [Sited Ω''] {F N : SubField Ω} {X : Ω.Sub ι}

structure PartialFieldEmb (F : SubField Ω) (Ω' : Lin) [Sited Ω'] extends PartialRankEmbedding F.toClass Ω' where
  map_perm {ι : Type} [Finite ι] (g) {X : Ω.Sub ι} : F X → toFun (perm g X) = perm g (toFun X)

instance : CoeFun (PartialFieldEmb F Ω') fun _ => ∀ {ι : Type} [Finite ι], Ω.Sub ι → Ω'.Sub ι := ⟨fun φ => @PHom.toFun _ _ _ φ.toPHom⟩

def SitedFieldEmbedding.toPartialFieldEmb (σ : SitedFieldEmbedding Ω Ω') (F : SubField Ω) : PartialFieldEmb F Ω' := ⟨σ.toPartialRankEmbedding _, fun g X _ => σ.map_perm g X⟩
def SitedFieldEmbedding.compPartialFieldEmb (j : SitedFieldEmbedding Ω' Ω'') (σ : PartialFieldEmb F Ω') : PartialFieldEmb F Ω'' := ⟨j.compPEmb σ.toPartialRankEmbedding, fun g _ x => by simp [σ.map_perm g x]⟩
def PartialFieldEmb.restrict (σ : PartialFieldEmb N Ω') (l : F ≤ N) : PartialFieldEmb F Ω' := ⟨σ.toPartialRankEmbedding.restrict l, fun g _ x => σ.map_perm g (l x)⟩

def PartialFieldEmb.comp {N : SubField Ω'} (τ : PartialFieldEmb N Ω'') (σ : PartialFieldEmb F Ω') (m : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : Ω.Sub ι⦄, F X → N (σ X)) : PartialFieldEmb F Ω'' :=
  ⟨τ.toPartialRankEmbedding.comp σ.toPartialRankEmbedding m, fun g _ x => by simp [σ.map_perm g x, τ.map_perm g (m x)]⟩

def PartialFieldEmb.range [Complete Ω] (σ : PartialFieldEmb F Ω') : SubField Ω' :=
  ⟨σ.toPHom.range, σ.closed_range F.closed, fun g _ ⟨_, x, e⟩ => ⟨_, F.perm_mem g x, e ▸ σ.map_perm g x⟩⟩

@[simp] theorem SitedFieldEmbedding.toPartialFieldEmb_apply (σ : SitedFieldEmbedding Ω Ω') : σ.toPartialFieldEmb F X = σ X := rfl
@[simp] theorem SitedFieldEmbedding.compPartialFieldEmb_apply (j : SitedFieldEmbedding Ω' Ω'') (σ : PartialFieldEmb F Ω') : j.compPartialFieldEmb σ X = j (σ X) := rfl
@[simp] theorem PartialFieldEmb.restrict_apply (σ : PartialFieldEmb N Ω') (l : F ≤ N) : σ.restrict l X = σ X := rfl
@[simp] theorem PartialFieldEmb.comp_apply {N : SubField Ω'} (τ : PartialFieldEmb N Ω'') (σ : PartialFieldEmb F Ω') (m) : τ.comp σ m X = τ (σ X) := rfl
theorem PartialFieldEmb.range_apply [Complete Ω] (σ : PartialFieldEmb F Ω') {Y : Ω'.Sub ι} : σ.range Y ↔ ∃ X, F X ∧ σ X = Y := .rfl

structure GalExt (K N : SubField Ω) (G : Type*) [Group G] [TopologicalSpace G] where
  toFun : G → PartialFieldEmb N Ω
  mem {ι : Type} [Finite ι] (g) {X : Ω.Sub ι} : N X → N (toFun g X)
  one_apply {ι : Type} [Finite ι] {X : Ω.Sub ι} : N X → toFun 1 X = X
  mul_apply {ι : Type} [Finite ι] (g h) {X : Ω.Sub ι} : N X → toFun (g * h) X = toFun h (toFun g X)
  continuous {ι : Type} [Finite ι] {X : Ω.Sub ι} : N X → Continuous fun g => toFun g X
  faithful (g) : (∀ (ι : Type) [Finite ι] (X : Ω.Sub ι), N X → toFun g X = X) → g = 1
  fixed_iff {ι : Type} [Finite ι] {X : Ω.Sub ι} : K X ↔ N X ∧ ∀ g, toFun g X = X

instance : CoeFun (GalExt F N G) fun _ => G → PartialFieldEmb N Ω := ⟨GalExt.toFun⟩

theorem GalExt.le (E : GalExt F N G) : F ≤ N := fun _ _ _ h => (E.fixed_iff.1 h).1

end

def NearIndep [Ranked Ω] {κ : Type} [Finite κ] (δ : ℝ) (A B : Ω.Sub ι) (A' B' : Ω.Sub κ) : Prop :=
  ∀ X ∈ [A, B, A ⊓ B, A ⊔ B], ∀ X' ∈ [A', B', A' ⊓ B', A' ⊔ B'], |rk (X.tens X') - rk X * rk X'| ≤ δ

variable [Tensor Ω] [Sited Ω'] {K N : SubField Ω}

structure Test (N : SubField Ω) where
  {ι κ : Type}
  [finite : Finite ι]
  [finite' : Finite κ]
  (A B : Ω.Sub ι)
  (A' B' : Ω.Sub κ)
  mem : N A ∧ N B ∧ N A' ∧ N B'
  on : ∃ S, On S A ∧ On S B ∧ On Sᶜ A' ∧ On Sᶜ B'

instance fgx47_1 : FoundationFieldType (@Test.finite) := @Test.finite
instance fgx47_2 : FoundationFieldType (@Test.finite') := @Test.finite'

theorem SubField.incl_retract {X : Ω.Sub ι} (h : N X) : N.incl (N.toClass.retract X) = X := by rw [Class.retract_apply _ h]; rfl

def SubField.toLin (N : SubField Ω) : PartialFieldEmb N N.lin :=
  let φ : PartialRankEmbedding N.toClass N.lin := N.toClass.retractEmb
  have e {ι : Type} [Finite ι] {X : Ω.Sub ι} (h : N X) : N.incl (φ X) = X := N.incl_retract h
  ⟨φ, fun g _ x => N.incl.eq_iff.1 (by rw [SitedFieldEmbedding.map_perm, e x, e (N.perm_mem g x)])⟩

@[simp] theorem SubField.incl_toLin {X : Ω.Sub ι} (h : N X) : N.incl (N.toLin X) = X := N.incl_retract h
@[simp] theorem SubField.toLin_incl (X : N.lin.Sub ι) : N.toLin (N.incl X) = X := N.incl.eq_iff.1 (N.incl_toLin (N.incl_mem X))

def PartialFieldEmb.toSitedFieldEmbedding (σ : PartialFieldEmb N Ω') : SitedFieldEmbedding N.lin Ω' := ⟨σ.compEmb N.incl.toEmb fun _ _ => N.incl_mem, by simp [σ.map_perm]⟩

@[simp] theorem PartialFieldEmb.toFEmb_apply (σ : PartialFieldEmb N Ω') (X : N.lin.Sub ι) : σ.toSitedFieldEmbedding X = σ (N.incl X) := rfl

namespace GalExt
variable (E : GalExt K N G)

def action : Action G N.lin where
  toFun g := (N.toLin.comp (E g) fun _ _ _ => E.mem g).toSitedFieldEmbedding
  one_apply := by simp [E.one_apply]
  mul_apply := by simp [E.mul_apply, E.mem]
  continuous X := N.toLin.continuous (fun g => E.mem g (N.incl_mem X)) (E.continuous (N.incl_mem X))

@[simp] theorem incl_action (g) (X : N.lin.Sub ι) : N.incl (E.action g X) = E g (N.incl X) := N.incl_toLin (E.mem g (N.incl_mem X))

theorem faithful_action : E.action.Faithful := fun g h => E.faithful g fun ι _ X x => by
  obtain ⟨X, rfl⟩ := N.exists_incl x; rw [← incl_action, h]

theorem fixed_action : E.action.fixed = K.preimage N.incl := by apply SubField.ext; intro _ _ _; simp [E.fixed_iff, ← incl_action]

end GalExt

def IsGaloisExt (K N : SubField Ω) : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G) (_ : CompactSpace G) (_ : T2Space G), Nonempty (GalExt K N G)

variable [Complete Ω]

def IsAlgebraicExt (K F : SubField Ω) : Prop :=
  K ≤ F ∧ ∃ (Ω' : Lin) (_ : Tensor Ω') (_ : Complete Ω') (j : SitedFieldEmbedding Ω Ω') (N : SubField Ω'), IsGaloisExt (K.image j) N ∧ F.image j ≤ N

def IsClosure (K N : SubField Ω) : Prop :=
  IsGaloisExt K N ∧ ∀ (Ω' : Lin) [Tensor Ω'] [Complete Ω'] (j : SitedFieldEmbedding Ω Ω') (N' : SubField Ω'), IsGaloisExt (K.image j) N' → N' ≤ N.image j

structure GalExt.Facts {G : Type} [Group G] [TopologicalSpace G] (E : GalExt K N G) : Prop where
  intermediate {F : SubField Ω} {ι : Type} [Finite ι] {X : Ω.Sub ι} : K ≤ F → F ≤ N → N X →
    (∀ g, (∀ (κ : Type) [Finite κ] (Y : Ω.Sub κ), F Y → E g Y = Y) → E g X = X) → F X
  subgroup {H : Subgroup G} {g : G} : IsClosed (H : Set G) →
    (∀ (ι : Type) [Finite ι] (X : Ω.Sub ι), N X → (∀ h ∈ H, E h X = X) → E g X = X) → g ∈ H
  quotient {H : Type} [Group H] [TopologicalSpace H] [T2Space H] (π : G →* H) : Continuous π → Function.Surjective π →
    ∃ (F : SubField Ω) (E' : GalExt K F H), (∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, F X ↔ N X ∧ ∀ g, π g = 1 → E g X = X) ∧
      ∀ {ι : Type} [Finite ι] (g) {X : Ω.Sub ι}, F X → E' (π g) X = E g X
  extend {Ω₁ : Lin} [Tensor Ω₁] [Complete Ω₁] (σ : PartialFieldEmb K Ω₁) :
    ∃ (Ω₂ : Lin) (_ : Tensor Ω₂) (_ : Complete Ω₂) (j : SitedFieldEmbedding Ω₁ Ω₂) (τ : PartialFieldEmb N Ω₂), ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, K X → τ X = j (σ X)
  conjugate {Ω₁ Ω₂ : Lin} [Sited Ω₁] [Tensor Ω₂] (σ τ : PartialFieldEmb N Ω₁) (x y : Point Ω₁ Ω₂) :
    (∀ (ι : Type) [Finite ι] (X : Ω.Sub ι), K X → y (τ X) = x (σ X)) →
      ∃ g, ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, N X → y (τ X) = x (σ (E g X))
  approximate {ι : Type} [Finite ι] {B : Ω.Sub ι} {ε : ℝ} : N B → 0 < ε →
    ∃ δ > 0, ∃ (κ : Type) (_ : Finite κ) (C : Ω.Sub κ) (tests : List (Test N)), K C ∧
      ∀ {Ω₁ Ω₂ : Lin} [Sited Ω₁] [Sited Ω₂] (σ τ : PartialFieldEmb N Ω₁) (x y : Point Ω₁ Ω₂), dist (y (τ C)) (x (σ C)) ≤ δ →
        (∀ t ∈ tests, NearIndep δ (y (τ t.A)) (x (σ t.B)) (y (τ t.A')) (x (σ t.B'))) → ∃ g, dist (y (τ B)) (x (σ (E g B))) < ε
  tame {ι : Type} [Finite ι] {X : Ω.Sub ι} {S : Set Site} {ε : ℝ} : N X → On S X → 0 < ε →
    ∃ A, N A ∧ On S A ∧ dist X A < ε ∧ ∀ η > 0, ∃ Y, N Y ∧ On S Y ∧ rk Y ≤ rk A + η ∧ ∀ᶠ g in 𝓝 1, E g A ≤ Y
  near_fixed {ι : Type} [Finite ι] {X : Ω.Sub ι} {ε : ℝ} : N X → (∀ g, dist X (E g X) ≤ ε) → ∃ Y, K Y ∧ dist X Y ≤ 2 * ε
  primitive : NoSmallSubgroups G → ∃ (ι : Type) (_ : Finite ι) (X : Ω.Sub ι), N X ∧ ∀ g, E g X = X → g = 1
  flow (α : ℝ → PartialFieldEmb K Ω) : (∀ (ι : Type) [Finite ι] (X : Ω.Sub ι), K X →
      (∀ t, K (α t X)) ∧ α 0 X = X ∧ (∀ s t, α (s + t) X = α t (α s X)) ∧ Continuous fun t => α t X) →
    ∃ β : ℝ → PartialFieldEmb N Ω, (∀ {ι : Type} [Finite ι] (t) {X : Ω.Sub ι}, K X → β t X = α t X) ∧ ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, N X →
      (∀ t, N (β t X)) ∧ β 0 X = X ∧ (∀ s t, β (s + t) X = β t (β s X)) ∧ (Continuous fun t => β t X) ∧ ∀ t g, β t (E g X) = E g (β t X)
  swaps {k : SubField Ω} : k ≤ K → k.Swaps K → k.Swaps N

structure GalExt.NormalBasis {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [MeasurableMul₂ G] (E : GalExt K N G)
    (u : Label Ω G) (S : Set Site) : Prop where
  countable : S.Countable
  on : u.In (On S)
  mem : u.In N.toClass
  normal (g) {V} : MeasurableSet V → E g (u V) = u ((· * g⁻¹) ⁻¹' V)

structure GalExt.NormalFacts {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [MeasurableMul₂ G] (E : GalExt K N G)
    (u : Label Ω G) (S : Set Site) : Prop where
  direct_image {ι : Type} [Finite ι] {B : Ω.Sub ι} : N B → On Sᶜ B → K (u.integral fun g => E g B)
  cocycle {g : Perm Site} : Disjoint S (g '' S) → ∃ c : Label Ω G, c.In K.toClass ∧ c.IsCocycle S g ∧ u.Solves c S g
  embeds {Ω₁ : Lin} [Tensor Ω₁] [Complete Ω₁] (σ : PartialFieldEmb K Ω₁) {g : Perm Site} {c : Label Ω G} {c' u' : Label Ω₁ G} :
    Disjoint S (g '' S) → u.Solves c S g → (∀ V, c' V = σ (c V)) → u'.Solves c' S g →
      ∃ τ : PartialFieldEmb N Ω₁, (∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, K X → τ X = σ X) ∧ ∀ V, τ (u V) = u' V

variable (Ω) in
structure TheoryIn : Prop where
  facts {K N : SubField Ω} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (E : GalExt K N G) : K.Rich → E.Facts
  exists_closure {K : SubField Ω} : K.Rich →
    ∃ (Ω' : Lin) (_ : Tensor Ω') (_ : Complete Ω') (j : SitedFieldEmbedding Ω Ω') (N : SubField Ω'), IsClosure (K.image j) N
  isClosure_iff {K F N : SubField Ω} : K.Rich → IsAlgebraicExt K F → (IsClosure F N ↔ IsClosure K N)
  compositum {I : Type} {K N : I → SubField Ω} {G : I → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
    [∀ i, IsTopologicalGroup (G i)] [∀ i, CompactSpace (G i)] [∀ i, T2Space (G i)] (E : ∀ i, GalExt (K i) (N i) (G i))
    {Ω' : Lin} [Tensor Ω'] [Complete Ω'] (σ : ∀ i, PartialFieldEmb (N i) Ω') (F : SubField Ω') : (∀ i, (K i).Rich) →
    (∀ i (ι : Type) [Finite ι] (X : Ω.Sub ι), K i X → F (σ i X)) →
      ∃ (H : Subgroup (∀ i, G i)) (E' : GalExt F (F ⊔ ⨆ i, (σ i).range) H), IsClosed (H : Set (∀ i, G i)) ∧
        ∀ {ι : Type} [Finite ι] (h : H) (i) {X : Ω.Sub ι}, N i X → E' h (σ i X) = σ i (E i (h.1 i) X)
  exists_normal {K N : SubField Ω} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (E : GalExt K N G) {R : Set Site} : K.Rich → R.Countable →
      ∃ u S, Disjoint R S ∧ E.NormalBasis u S
  normalFacts {K N : SubField Ω} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {E : GalExt K N G} {u S} : K.Rich → E.NormalBasis u S → E.NormalFacts u S
  isClosure_self {K : SubField Ω} : K.Rich → (IsClosure K K ↔
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      [MeasurableSpace G] [BorelSpace G] (c : Label Ω G) (S g), c.In K.toClass → c.IsCocycle S g → ∃ u : Label Ω G, u.In K.toClass ∧ u.Solves c S g)
  splitting {K : SubField Ω} {Ω' : Lin} [Tensor Ω'] [Complete Ω'] (j : SitedFieldEmbedding Ω Ω') (K' : SubField Ω') {T : Type} [Fintype T]
    {I : Type 1} {ι : I → Type} [∀ i, Finite (ι i)] (A : ∀ i, T → Ω.Sub (ι i)) : K'.HasPackings → K'.preimage j = K →
    (∀ i t t', rk (A i t) = rk (A i t')) → (∀ i, ∃ (Q : T → Ω'.Sub Unit) (S : Set Site), Finset.univ.sup Q = ⊤ ∧ ∑ t, rk (Q t) = 1 ∧
      (∀ t, Q t ≠ ⊥ ∧ On S (Q t) ∧ On Sᶜ (A i t)) ∧ K' (Finset.univ.sup fun t => j (A i t) ⊓ (Q t).pow (ι i))) →
    IsGaloisExt K (K ⊔ ⨆ i, ⨆ t, .single (A i t))
  excessTensor {ι κ : Type} [Finite ι] [Finite κ] {S : Set Site} {X Y : Ω.Sub ι} {X' Y' : Ω.Sub κ} : On S X → On S Y → On Sᶜ X' → On Sᶜ Y' →
    exc (X.tens X') (Y.left κ ⊔ Y'.right ι) = exc X Y * exc X' Y'
  complement {k F : SubField Ω} {ι : Type} [Finite ι] {X : Ω.Sub ι} {ε : ℝ} : k ≤ F → k.HasPackings → k.Swaps F → F X → 0 < ε →
    ∃ C, k C ∧ rk (X ⊓ C) ≤ ε ∧ exc ⊤ (X ⊔ C) ≤ ε
  rescale {k F : SubField Ω} {ι : Type} [Finite ι] {X : Ω.Sub ι} {S : Set Site} {ε : ℝ} : k ≤ F → k.HasPackings → k.Swaps F → F X →
    X ≠ ⊥ → S.Countable → On S X → 0 < ε → ∃ (α : Type) (_ : Finite α) (Ψ : Ω.Sub (α × ι ⊕ Unit)) (Q : Ω.Sub Unit), k Ψ ∧ On Sᶜ Q ∧
      Ψ.map .fst = Q.pow _ ∧ Ψ.comap .inr = ⊥ ∧ |Nat.card α * rk Q * rk X - 1| ≤ ε ∧ rk (X.right α ⊓ Ψ.comap .inl) ≤ ε

class Theory : Prop where
  out (Ω : Lin) [Tensor Ω] [Complete Ω] : TheoryIn Ω
  specialise {A B N : Lin} [Tensor A] [Tensor B] [Sited N] (α : SitedFieldEmbedding A N) (β : SitedFieldEmbedding B N) {Z : N.Sub Unit} : On ∅ Z → Z ≠ ⊤ →
    (∀ (ι κ : Type) [Finite ι] [Finite κ] (S) (X : A.Sub ι) (Y : B.Sub κ), On S X → On Sᶜ Y → rk ((α X).tens (β Y)) = rk X * rk Y) →
    (∀ (ι : Type) [Finite ι] (X : A.Sub ι), rk (α X ⊓ Z.pow ι) = rk X * rk Z) →
    (∀ (ι : Type) [Finite ι] (Y : B.Sub ι), rk (β Y ⊓ Z.pow ι) = rk Y * rk Z) →
      ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (α' : SitedFieldEmbedding A Ω) (β' : SitedFieldEmbedding B Ω), ∀ {ι : Type} [Finite ι] (X : A.Sub ι) (Y : B.Sub ι),
        (α X ≤ β Y ⊔ Z.pow ι → α' X ≤ β' Y) ∧ (β Y ≤ α X ⊔ Z.pow ι → β' Y ≤ α' X)
  exists_lie (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] {V : Set G} : V ∈ 𝓝 1 →
    ∃ (H : Type) (_ : Group H) (_ : MetricSpace H) (_ : IsTopologicalGroup H) (_ : IsIsometricSMul H H) (_ : IsIsometricSMul Hᵐᵒᵖ H)
      (π : G →* H), NoSmallSubgroups H ∧ Continuous π ∧ Function.Surjective π ∧ ∀ g, π g = 1 → g ∈ V

end GaussianFoundations.Galois
end
end

-- Galois/Quotient.lean
section
noncomputable section
namespace GaussianFoundations.Galois
open Lin.Sub Filter Topology Function
variable {K L Ω : Lin} {ι : Type} [Finite ι] {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

theorem PartialFieldEmb.on [Tensor L] [Sited Ω] {F : SubField L} (σ : PartialFieldEmb F Ω) {X : L.Sub ι} {S} (x : F X) (o : On S X) : On S (σ X) := by
  obtain ⟨X, rfl⟩ := F.exists_incl x
  exact σ.toSitedFieldEmbedding.on (F.incl.on_iff.1 o)

def PartialFieldEmb.preimage [Sited L] [Sited Ω] {F : SubField L} (σ : PartialFieldEmb F Ω) (N : SubField Ω) : SubField L :=
  ⟨σ.toPHom.preimage N.toClass, σ.closed_preimage F.closed N.closed, by simp +contextual [σ.map_perm]⟩

@[simp] theorem PartialFieldEmb.preimage_apply [Sited L] [Sited Ω] {F : SubField L} (σ : PartialFieldEmb F Ω) {N} {X : L.Sub ι} :
    σ.preimage N X ↔ F X ∧ N (σ X) := .rfl

theorem SubField.image_preimage [Sited L] [Complete L] [Sited Ω] {i : SitedFieldEmbedding L Ω} {F : SubField Ω} (l : F ≤ i.range) : (F.preimage i).image i = F :=
  ((gc i).l_u_le F).antisymm fun _ _ _ x => let ⟨X, _, e⟩ := l x; ⟨X, show F (i X) from e ▸ x, e⟩

theorem SubField.Rich.preimage [Sited L] [Complete L] [Sited Ω] {i : SitedFieldEmbedding L Ω} {F : SubField Ω} (h : F.Rich) (l : F ≤ i.range) :
    (F.preimage i).Rich := .of_image i (by rwa [image_preimage l])

namespace Action
section
variable [Sited K] [Sited L] (ρ : Action G L)

theorem exists_induced [Complete K] (i : SitedFieldEmbedding K L) (h : ∀ g ⦃ι : Type⦄ [Finite ι] (X : K.Sub ι), i.range (ρ g (i X))) :
    ∃ ρ' : Action G K, ∀ {ι : Type} [Finite ι] (g) (X : K.Sub ι), i (ρ' g X) = ρ g (i X) := by
  choose f e using fun g => i.exists_lift ((ρ g).comp i) (h g)
  simp only [SitedFieldEmbedding.comp_apply] at e
  exact ⟨⟨f, fun X => i.eq_iff.1 (by rw [e, one_apply]), fun g k X => i.eq_iff.1 (by simp only [e, mul_apply]),
    fun X => i.isometry.comp_continuous_iff.1 (by simpa only [comp_def, e] using ρ.continuous (i X))⟩, fun g => e g⟩

theorem exists_descend [CompactSpace G] [T2Space H] (π : G →* H) (c : Continuous π) (s : Surjective π) (h : π.ker ≤ ρ.fixing ⊤) :
    ∃ ρ' : Action H L, ∀ g, ρ' (π g) = ρ g := by
  have e g : ρ (surjInv s (π g)) = ρ g := SitedFieldEmbedding.ext fun ι _ X => by
    simpa [mul_apply] using h (x := g⁻¹ * surjInv s (π g)) (by simp [surjInv_eq s]) (X := ρ g X) trivial
  exact ⟨⟨fun k => ρ (surjInv s k), fun X => by rw [← π.map_one, e, one_apply], s.forall₂.2 fun g k X => by simp only [← map_mul, e, mul_apply],
    fun X => (c.isClosedMap.isQuotientMap c s).continuous_iff.2 (by simpa only [comp_def, e] using ρ.continuous X)⟩, e⟩

theorem exists_faithful [IsTopologicalGroup G] [CompactSpace G] : ∃ (H : Type) (_ : Group H) (_ : TopologicalSpace H) (_ : IsTopologicalGroup H)
    (_ : CompactSpace H) (_ : T2Space H) (π : G →* H) (ρ' : Action H L), Continuous π ∧ Surjective π ∧ ρ'.Faithful ∧ ∀ g, ρ' (π g) = ρ g := by
  have : (ρ.fixing ⊤).Normal := ⟨fun n h g ι _ X _ => by simp [mul_apply, h (X := ρ g X) trivial]⟩
  have := ρ.isClosed_fixing ⊤
  have s := QuotientGroup.mk'_surjective (ρ.fixing ⊤)
  obtain ⟨ρ', e⟩ := ρ.exists_descend _ QuotientGroup.continuous_mk s (by simp)
  exact ⟨_, _, _, inferInstance, inferInstance, inferInstance, _, ρ', QuotientGroup.continuous_mk, s,
    s.forall.2 fun g h => (QuotientGroup.eq_one_iff g).2 fun ι _ X _ => e g ▸ h ι X, e⟩

theorem isGalois [IsTopologicalGroup G] [CompactSpace G] : ρ.fixed.IsGalois :=
  let ⟨H, _, _, _, _, _, _, ρ', _, s, f, e⟩ := ρ.exists_faithful
  ⟨H, _, _, ‹_›, ‹_›, ‹_›, ρ', f, by apply SubField.ext; intro _ _ _; simp [s.forall, e]⟩

theorem exists_galExt [Complete L] [Sited Ω] (f : ρ.Faithful) (i : SitedFieldEmbedding L Ω) {F N : SubField Ω} (hF : ρ.fixed.image i = F) (hN : i.range = N) :
    ∃ E : GalExt F N G, ∀ {ι : Type} [Finite ι] (g) (X : L.Sub ι), E g (i X) = i (ρ g X) := by
  subst hF hN
  obtain ⟨r, e⟩ : ∃ r : PartialFieldEmb i.range L, ∀ {ι : Type} [Finite ι] (X : L.Sub ι), r (i X) = X := by
    let r : PartialRankEmbedding i.range.toClass L := (i.toPartialRankEmbedding ⊤).symm
    have e {ι : Type} [Finite ι] (X : L.Sub ι) : r (i X) = X := (i.toPartialRankEmbedding ⊤).symm_apply_apply trivial
    exact ⟨⟨r, by rintro ι _ g _ ⟨X, -, rfl⟩; rw [← i.map_perm, e, e]⟩, e⟩
  refine ⟨⟨fun g => (i.comp (ρ g)).compPartialFieldEmb r, by simp, by simp [e], by simp [e, mul_apply], ?_, fun g h => f g ?_, ?_⟩, by simp [e]⟩
  · exact fun _ => i.continuous.comp (ρ.continuous _)
  · simpa [e] using h
  · intro ι _ X; constructor
    · rintro ⟨X, h, rfl⟩; simpa [e] using h
    · rintro ⟨⟨X, -, rfl⟩, h⟩; simpa [e] using h

end

variable [Tensor L] [Complete L] [IsTopologicalGroup G] [CompactSpace G] (ρ : Action G L)

theorem exists_small (X : L.Sub ι) : ∃ (F : SubField L) (H : Type) (_ : Group H) (_ : TopologicalSpace H) (_ : IsTopologicalGroup H)
    (_ : CompactSpace H) (_ : T2Space H) (_ : SecondCountableTopology H) (π : G →* H) (ρ' : Action H F.lin), F X ∧ ρ.fixed ≤ F ∧
      Continuous π ∧ Surjective π ∧ ρ'.Faithful ∧ ρ'.fixed = ρ.fixed.preimage F.incl ∧
      ∀ {κ : Type} [Finite κ] (g) (Y : F.lin.Sub κ), F.incl (ρ' (π g) Y) = ρ g (F.incl Y) := by
  let F := ρ.fixedBy {n | ∀ g, ρ n (ρ g X) = ρ g X}
  have m g : F (ρ g X) := ρ.fixedBy_apply.2 fun _ h => h g
  obtain ⟨ρ₁, e₁⟩ := ρ.exists_induced F.incl fun g κ _ Y => by
    rw [F.range_incl, fixedBy_apply]; intro n h
    have := ρ.fixedBy_apply.1 (F.incl_mem Y) (g * n * g⁻¹) fun k => by rw [mul_apply, mul_apply, ← mul_apply _ k, h, mul_apply, inv_apply_apply]
    simpa [mul_apply] using congrArg (ρ g ·) this
  obtain ⟨H, _, _, _, _, _, π, ρ', c, s, f, e⟩ := ρ₁.exists_faithful
  simp only [← e] at e₁
  refine ⟨F, H, _, _, ‹_›, ‹_›, ‹_›, ?_, π, ρ', by simpa using m 1, fun _ _ _ h => ρ.fixedBy_apply.2 fun g _ => ρ.fixed_apply.1 h g, c, s, f,
    by apply SubField.ext; intro _ _ _; simp [s.forall, ← e₁], e₁⟩
  obtain ⟨D, l, n, d⟩ := (isCompact_range (ρ.continuous X)).isSeparable.exists_countable_dense_subset
  have := n.to_subtype
  choose Y y using fun Z : D => F.exists_incl (X := Z.1) (let ⟨g, e⟩ := l Z.2; e ▸ m g)
  have emb := (continuous_pi fun Z => ρ'.continuous (Y Z)).isClosedEmbedding fun a b h => by
    obtain ⟨n, q⟩ := s (a * b⁻¹)
    refine mul_inv_eq_one.1 (f _ fun κ _ Z => F.incl.eq_iff.1 ?_)
    rw [← q, e₁]
    refine ρ.fixedBy_apply.1 (F.incl_mem Z) n fun g => closure_minimal (fun Z z => ?_) (isClosed_eq (ρ n).continuous continuous_id) (d ⟨g, rfl⟩)
    rw [← show _ = Z from y ⟨Z, z⟩]
    simp [← e₁, q, mul_apply, show ρ' a _ = _ from congrFun h ⟨Z, z⟩]
  have := emb.metrizableSpace
  infer_instance

end Action

namespace GalExt
variable [Tensor L] [Complete L] [Sited Ω] {F N : SubField L} (E : GalExt F N G)

theorem rich_action_fixed (h : F.Rich) : E.action.fixed.Rich := E.fixed_action ▸ h.preimage (N.range_incl.symm ▸ E.le)

theorem exists_map (σ : PartialFieldEmb N Ω) {F' N'} (hF : (σ.restrict E.le).range = F') (hN : σ.range = N') :
    ∃ E' : GalExt F' N' G, ∀ {ι : Type} [Finite ι] (g) {X : L.Sub ι}, N X → E' g (σ X) = σ (E g X) := by
  subst hF hN
  obtain ⟨E', e⟩ := E.action.exists_galExt E.faithful_action σ.toSitedFieldEmbedding (F := (σ.restrict E.le).range) (N := σ.range)
    (by rw [fixed_action]; apply SubField.ext; intro _ _ _; exact ⟨fun ⟨X, x, e⟩ => ⟨_, x, e⟩, fun ⟨X, x, e⟩ => ⟨N.toLin X, by simpa [E.le x, x] using e⟩⟩)
    (by apply SubField.ext; intro _ _ _; exact ⟨fun ⟨X, _, e⟩ => ⟨_, N.incl_mem X, e⟩, fun ⟨X, x, e⟩ => ⟨N.toLin X, by simpa [x] using e⟩⟩)
  exact ⟨E', fun g X x => by simpa [x] using e g (N.toLin X)⟩

end GalExt

theorem IsGaloisExt.le [Tensor L] {F N : SubField L} : IsGaloisExt F N → F ≤ N := fun ⟨_, _, _, _, _, _, ⟨E⟩⟩ => E.le

theorem IsGaloisExt.map [Tensor L] [Complete L] [Tensor Ω] {F N : SubField L} (h : IsGaloisExt F N) (σ : PartialFieldEmb N Ω) :
    IsGaloisExt (σ.restrict h.le).range σ.range :=
  let ⟨G, _, _, _, _, _, ⟨E⟩⟩ := h; ⟨G, _, _, ‹_›, ‹_›, ‹_›, (E.exists_map σ rfl rfl).nonempty⟩

theorem IsGaloisExt.image [Tensor L] [Complete L] [Tensor Ω] {F N : SubField L} (h : IsGaloisExt F N) (j : SitedFieldEmbedding L Ω) :
    IsGaloisExt (F.image j) (N.image j) := h.map (j.toPartialFieldEmb N)

theorem SubField.IsGalois.ext [Sited L] [Complete L] [Tensor Ω] {F : SubField L} (h : F.IsGalois) (i : SitedFieldEmbedding L Ω) : IsGaloisExt (F.image i) i.range :=
  let ⟨G, _, _, _, _, _, ρ, f, e⟩ := h; ⟨G, _, _, ‹_›, ‹_›, ‹_›, (ρ.exists_galExt f i (by rw [e]) rfl).nonempty⟩

theorem isGaloisExt_iff [Tensor L] [Complete L] {F N : SubField L} : IsGaloisExt F N ↔ F ≤ N ∧ (F.preimage N.incl).IsGalois :=
  ⟨fun ⟨G, _, _, _, _, _, ⟨E⟩⟩ => ⟨E.le, G, _, _, ‹_›, ‹_›, ‹_›, _, E.faithful_action, E.fixed_action⟩,
    fun ⟨l, h⟩ => by simpa [SubField.image_preimage (N.range_incl.symm ▸ l)] using h.ext N.incl⟩

end GaussianFoundations.Galois
end
end

-- Integers/FinitenessCriterion/Defs.lean
section
namespace GaussianFoundations.Integers
open Galois
variable {Ω : Lin} [Tensor Ω]

def Controls (D Y X S : Ω.Sub Unit) (δ ε : ℝ) : Prop :=
  ∀ (Ω' : Lin) [Tensor Ω'] (x : Point Ω Ω') (P : Class Ω) (y : PartialRankEmbedding P Ω'),
    (∀ {ι : Type} [Finite ι] (g) {Z : Ω.Sub ι}, P Z → P (perm g Z) ∧ y (perm g Z) = perm g (y Z)) →
    P D → P Y → P X → P S → dist (x D) (y D) ≤ δ → exc (x X) (y S) ≤ ε

def FiniteDegreeCondition (K F : SubField Ω) : Prop :=
  ∃ d : ℝ, ∀ X : Ω.Sub Unit, F X → ∀ η > 0, ∃ U, K U ∧ rk U ≤ d * rk X + η ∧ exc X U ≤ η

def SeparabilityCondition (K F : SubField Ω) : Prop :=
  ∀ ε' > 0, ∃ ε > 0, ∀ D Y X S : Ω.Sub Unit, K D → F Y → F X → F S → ∀ δ > 0, Controls D Y X S δ ε →
    ∃ U, K U ∧ rk U ≤ rk S + ε' ∧ exc X U ≤ ε'

def FiniteOver [Complete Ω] (K F : SubField Ω) : Prop :=
  ∃ (Ω' : Lin) (_ : Tensor Ω') (_ : Complete Ω') (j : SitedFieldEmbedding Ω Ω') (N : SubField Ω') (G : Type) (_ : Group G) (_ : TopologicalSpace G)
    (_ : DiscreteTopology G) (_ : Finite G), Nonempty (GalExt (K.image j) N G) ∧ F.image j ≤ N

theorem FiniteOver.isAlgebraicExt [Complete Ω] {K F : SubField Ω} (l : K ≤ F) : FiniteOver K F → IsAlgebraicExt K F :=
  fun ⟨Ω', _, c, j, N, G, _, _, _, _, e, m⟩ => ⟨l, Ω', _, c, j, N, ⟨G, _, _, inferInstance, inferInstance, inferInstance, e⟩, m⟩

class FinitenessCriterion : Prop where
  out {Ω : Lin} [Tensor Ω] [Complete Ω] {K F : SubField Ω} : K ≤ F → K.HasPackings → F.Swaps F → FiniteDegreeCondition K F → SeparabilityCondition K F → FiniteOver K F

end GaussianFoundations.Integers
end

-- Galois/CompactGroups/Defs.lean
section
namespace GaussianFoundations.Galois
open Function

class GroupFacts : Prop where
  split {Z : Type} [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z] [T2Space Z] (p : Z →* Multiplicative ℝ) :
    Continuous p → IsOpenMap p → Surjective p → IsCompact (p.ker : Set Z) →
      ∃ s : Multiplicative ℝ →* Z, Continuous s ∧ (∀ t, p (s t) = t) ∧ ∀ t g, p g = 1 → Commute (s t) g
  compact {Z Γ : Type} [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z] [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ] (p : Z →* Γ) :
    Continuous p → IsOpenMap p → Surjective p → IsCompact (p.ker : Set Z) → CompactSpace Z

end GaussianFoundations.Galois
end

-- Defs/GeneralCode.lean
section
noncomputable section
namespace GaussianFoundations
open Filter
variable {Z : Flow}

structure AnyPrimes (Z : Flow) where
  P : Type
  cls : P → Z
  pos_pos (p) : 0 < Z.pos (cls p)
  mertens : ∃ c > 0, ∃ᶠ t in atTop, ∃ s : Finset P, (∀ p ∈ s, |Z.pos (cls p) - t| ≤ 1) ∧ c ≤ ∑ p ∈ s, Z.pos (cls p) / Z.exp (cls p)

structure AnyCode (L : Lin) [World L] (π : AnyPrimes Z) extends PrimeDivisors L π.P where
  A : Z → L.Sub Unit
  bdl (z) : Bdl (A z)
  rk_eq (z) : rk (A z) = rk (A 1)
  uniformContinuous : UniformContinuous A
  ht_le : ∃ C, ∀ z, ht (A z) ≤ C * Z.exp z
  congruent : ∀ ε > 0, ∃ h > 0, ∀ᶠ p in cofinite, ∀ z,
    distAt ((h * Z.exp z * Z.pos (π.cls p)) • div p) (A (z * π.cls p)) (A z) ≤ ε
  le_ht : ∃ a > 0, ∀ z X, Bdl X → dist X (A z) < a → a * Z.exp z ≤ ht X

end GaussianFoundations
end
end

