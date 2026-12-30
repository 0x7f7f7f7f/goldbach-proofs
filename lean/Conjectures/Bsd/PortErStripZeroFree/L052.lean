import Conjectures.Bsd.PortErStripZeroFree.L017
import Conjectures.Bsd.PortErStripZeroFree.L020
import Conjectures.Bsd.PortErStripZeroFree.L033
import Conjectures.Bsd.PortErStripZeroFree.L038

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- RiemannRoch/Tower.lean
section
noncomputable section
namespace GaussianFoundations.RiemannRochFamily
open Lin.Sub Filter Topology
variable {ι κ α : Type} [Finite ι] [Finite κ] [Finite α] {ε : ℝ}

def stageTolerance (n : ℕ) : ℝ := 1 / (n + 1)

theorem tolerance_pos₂ (n) : 0 < stageTolerance n := Nat.one_div_pos_of_nat
theorem tolerance_le₂ (n) : stageTolerance n ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
theorem tendsto_tolerance_atTop : Tendsto stageTolerance atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
theorem tendsto_index : Tendsto (fun n => n) ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) atTop := Nat.hyperfilter_le_atTop
theorem tendsto_tolerance : Tendsto stageTolerance ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) (𝓝 0) := tendsto_tolerance_atTop.comp tendsto_index

theorem tendsto_zero {f : ℕ → ℝ} (p : ∀ n, 0 ≤ f n) (h : ∀ ε > 0, ∀ᶠ n in ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ), f n ≤ ε) : Tendsto f ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) (𝓝 0) :=
  tendsto_order.2 ⟨fun _ l => .of_forall fun n => l.trans_le (p n), fun ε p => (h _ (half_pos p)).mono fun _ h => by linarith⟩

namespace Stage
variable {L : Lin} [World L] {c : ℝ} {m : ℕ} (P : Stage L c ε m)

def count (w : ℝ) : ℕ := ⌊(P.s - w) / P.D⌋₊

def E : L.Sub Unit := (Finset.Ico (P.count 0) (P.count (-1))).inf P.K

end Stage

structure PreFactor {L : Lin} [World L] (S : Set Site) (E' E : L.Sub Unit) where
  down : Lax L L
  down_induced {ι : Type} [Finite ι] (X : L.Sub ι) : down (X ⊓ E.pow ι ⊔ E'.pow ι) = down X
  down_sup {ι : Type} [Finite ι] {X : L.Sub ι} (Y) : X ≤ E.pow ι → down (X ⊔ Y) = down X ⊔ down Y
  down_comap {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X} : E'.pow κ ≤ X → down (X.comap f) = (down X).comap f
  rk_down {ι : Type} [Finite ι] (X : L.Sub ι) : rk (down X) = exc (X ⊓ E.pow ι) (E'.pow ι) / (rk E - rk E')
  ht_down {ι : Type} [Finite ι] {X : L.Sub ι} : Bdl X → Bdl (down X) ∧ ht (down X) ≤ ht X / (rk E - rk E')
  down_off {ι : Type} [Finite ι] {Y : L.Sub ι} : On Sᶜ Y → down Y = Y
  down_perm {ι : Type} [Finite ι] {g : Equiv.Perm Site} (X : L.Sub ι) : (∀ s ∈ S, g s = s) → down (perm g X) = perm g (down X)

structure Tower where
  L : ℕ → Lin
  [world : ∀ n, World (L n)]
  L' : Lin
  [limitTensorDegreeStructure : World L']
  c : ℕ → ℝ
  Λ : ModelUltralimit (hyperfilter ℕ) L c L'
  P (n : ℕ) : Stage (L n) (c n) (stageTolerance n) n
  S : Set Site
  countable : S.Countable
  subset (n) : (P n).sites ⊆ S
  factor (n) : PreFactor S (P n).E ⊤

instance fgx338_1 : FoundationFieldType (@Tower.world) := @Tower.world
instance fgx338_2 : FoundationFieldType (@Tower.limitTensorDegreeStructure) := @Tower.limitTensorDegreeStructure

namespace Tower
variable (Ω : Tower)

abbrev Seq (ι : Type) := ∀ n, (Ω.L n).Sub ι
abbrev s (n : ℕ) := (Ω.P n).s
abbrev D (n : ℕ) := (Ω.P n).D
abbrev M (n : ℕ) := (Ω.P n).M
abbrev u (n : ℕ) := (Ω.P n).u

theorem c_pos (n) : 0 < Ω.c n := Ω.Λ.pos n
theorem u_pos (n) : 0 < Ω.u n := (Ω.P n).u_pos
theorem D_pos (n) : 0 < Ω.D n := (Ω.P n).D_pos
theorem one_le_s (n) : 1 ≤ Ω.s n := le_trans (by simp) (Ω.P n).le_s
theorem s_pos (n) : 0 < Ω.s n := one_pos.trans_le (Ω.one_le_s n)
theorem D_le (n) : Ω.D n ≤ 1 := (Ω.P n).D_le.trans (tolerance_le₂ n)
theorem s_le_M (n) : Ω.s n ≤ Ω.M n := (le_div_self (Ω.s_pos n).le (Ω.D_pos n) (Ω.D_le n)).trans (Ω.P n).le_M
theorem one_le_M (n) : 1 ≤ Ω.M n := (Ω.one_le_s n).trans (Ω.s_le_M n)
theorem M_pos (n) : 0 < Ω.M n := one_pos.trans_le (Ω.one_le_M n)
theorem tendsto_D : Tendsto Ω.D ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) (𝓝 0) := squeeze_zero (fun n => (Ω.D_pos n).le) (fun n => (Ω.P n).D_le) tendsto_tolerance
theorem tendsto_s : Tendsto Ω.s ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) atTop :=
  tendsto_atTop_mono (fun n => le_trans (by simp) (Ω.P n).le_s) (tendsto_natCast_atTop_atTop.comp tendsto_index)
theorem tendsto_M : Tendsto Ω.M ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) atTop := tendsto_atTop_mono Ω.s_le_M Ω.tendsto_s

theorem base_subset (n) : (Ω.P n).base ⊆ Ω.S := (Ω.P n).base_subset.trans (Ω.subset n)
theorem point_subset (n i) : (Ω.P n).point i ⊆ Ω.S := ((Ω.P n).point_subset i).trans (Ω.subset n)
theorem on_R (n) : On Ω.S (Ω.P n).R := On.mono (Ω.P n).on_R (Ω.base_subset n)
theorem on_I (n i) : On Ω.S ((Ω.P n).I i) := On.mono ((Ω.P n).on_I i) (Ω.point_subset n i)
theorem on_K (n i) : On Ω.S ((Ω.P n).K i) := On.mono ((Ω.P n).on_K i) (Ω.subset n)
theorem on_K₀ (n) : On Ω.S (Ω.P n).K₀ := On.mono (Ω.P n).on_K₀ (Ω.subset n)
theorem off_I (n i) : On (Ω.P n).baseᶜ ((Ω.P n).I i) := On.compl ((Ω.P n).on_I i) ((Ω.P n).disjoint i)
theorem off_base {n} {X : (Ω.L n).Sub ι} (h : On Ω.Sᶜ X) : On (Ω.P n).baseᶜ X := On.mono h (Set.compl_subset_compl.2 (Ω.base_subset n))

def cod {n} (X : (Ω.L n).Sub ι) : ℝ := (Nat.card ι - rk X) / Ω.u n

def gap {n} (X Y : (Ω.L n).Sub ι) : ℝ := exc X Y / Ω.u n

section
variable {n : ℕ} (X Y : (Ω.L n).Sub ι)

theorem gap_nonneg : 0 ≤ Ω.gap X Y := div_nonneg (by simp) (Ω.u_pos n).le
theorem gap_eq_sup : Ω.gap X Y = Ω.cod Y - Ω.cod (X ⊔ Y) := by unfold gap cod exc; ring
theorem gap_eq_inf : Ω.gap X Y = Ω.cod (X ⊓ Y) - Ω.cod X := by rw [gap, cod, cod, excess_eq_rank_sub_rank_inf₂]; ring
theorem gap_top : Ω.gap ⊤ X = Ω.cod X := by simp [gap, cod, exc]
theorem cod_nonneg : 0 ≤ Ω.cod X := Ω.gap_top X ▸ Ω.gap_nonneg ..
@[simp] theorem cod_top : Ω.cod (⊤ : (Ω.L n).Sub ι) = 0 := by simp [cod]
@[simp] theorem cod_perm (g) : Ω.cod (perm g X) = Ω.cod X := by simp [cod]
theorem cod_pow (Q : (Ω.L n).Sub Unit) : Ω.cod (Q.pow ι) = Nat.card ι * Ω.cod Q := by simp [cod]; ring
theorem cod_anti {X Y : (Ω.L n).Sub ι} (l : X ≤ Y) : Ω.cod Y ≤ Ω.cod X := by have := Ω.u_pos n; unfold cod; gcongr; exact rk_mono l

theorem gap_finsetInf (d : Finset ℕ) (Y : ℕ → (Ω.L n).Sub ι) : Ω.gap X (d.inf Y) ≤ ∑ j ∈ d, Ω.gap X (Y j) := by
  simp only [gap, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right ((excess_mono₃ (by simp) le_rfl).trans (exc_finsetInf_le_sum₂ d (fun _ => X) Y)) (Ω.u_pos n).le

end

def IsNegligibleSequence (ρ : ℕ → ℝ) : Prop := ∀ k : ℕ, ∀ᶠ n in ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ), Ω.M n ^ k * ρ n ≤ 1

def Near (X Y : Ω.Seq ι) : Prop := Tendsto (fun n => Ω.gap (X n) (Y n)) ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) (𝓝 0)

variable {Ω} {ρ ρ' : ℕ → ℝ} {X X' Y Y' Z : Ω.Seq ι}

namespace IsNegligibleSequence

theorem of_mul (h : Ω.IsNegligibleSequence ρ) (j : ℕ) (l : ∀ᶠ n in ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ), ρ' n ≤ Ω.M n ^ j * ρ n) : Ω.IsNegligibleSequence ρ' := fun k => by
  filter_upwards [h (k + j), l] with n h l
  have := Ω.M_pos n
  grw [l, ← h, pow_add, mul_assoc]

theorem of_le (h : Ω.IsNegligibleSequence ρ) (l : ∀ n, ρ' n ≤ ρ n) : Ω.IsNegligibleSequence ρ' := h.of_mul 0 (.of_forall (by simpa using l))

theorem small (h : Ω.IsNegligibleSequence ρ) (k : ℕ) (p : 0 < ε) : ∀ᶠ n in ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ), Ω.M n ^ k * ρ n ≤ ε := by
  filter_upwards [h (k + 1), Ω.tendsto_M.eventually_ge_atTop (1 / ε)] with n h l
  rw [div_le_iff₀ p] at l
  exact le_of_mul_le_mul_left (by rw [← mul_assoc, ← pow_succ']; linarith) (Ω.M_pos n)

theorem le_D (h : Ω.IsNegligibleSequence ρ) (p : 0 < ε) : ∀ᶠ n in ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ), ρ n ≤ ε * Ω.D n := by
  filter_upwards [h.small 1 p] with n h
  have : 1 ≤ Ω.M n * Ω.D n := (Ω.one_le_s n).trans ((div_le_iff₀ (Ω.D_pos n)).1 (Ω.P n).le_M)
  exact le_of_mul_le_mul_left (by nlinarith) (Ω.M_pos n)

theorem add (h : Ω.IsNegligibleSequence ρ) (h' : Ω.IsNegligibleSequence ρ') : Ω.IsNegligibleSequence fun n => ρ n + ρ' n := fun k => by
  filter_upwards [h.small k one_half_pos, h'.small k one_half_pos] with n h h'; linarith

theorem of_slow {k : ℕ → ℕ} (t : Tendsto k ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) atTop) (h : ∀ᶠ n in ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ), Ω.M n ^ k n * ρ n ≤ 1) : Ω.IsNegligibleSequence ρ := fun j => by
  filter_upwards [h, t.eventually_ge_atTop j] with n h l
  have := pow_le_pow_right₀ (Ω.one_le_M n) l
  obtain p | p := le_total (ρ n) 0 <;> nlinarith [pow_pos (Ω.M_pos n) j]

end IsNegligibleSequence

namespace Near

theorem near_of_excess_le (h : Ω.Near X Y) {X' Y' : Ω.Seq κ} (C : ℝ) (l : ∀ n, exc (X' n) (Y' n) ≤ C * exc (X n) (Y n)) : Ω.Near X' Y' :=
  squeeze_zero (fun _ => Ω.gap_nonneg ..) (fun n => (div_le_div_of_nonneg_right (l n) (Ω.u_pos n).le).trans (mul_div_assoc ..).le)
    (by simpa [gap] using Tendsto.const_mul C h)

theorem of_add (h : Ω.Near X Y) (h' : Ω.Near X' Y') {Z Z' : Ω.Seq κ} (l : ∀ n, exc (Z n) (Z' n) ≤ exc (X n) (Y n) + exc (X' n) (Y' n)) :
    Ω.Near Z Z' :=
  squeeze_zero (fun _ => Ω.gap_nonneg ..) (fun n => (div_le_div_of_nonneg_right (l n) (Ω.u_pos n).le).trans (add_div ..).le)
    (by simpa [gap] using Tendsto.add h h')

theorem of_eventually (l : ∀ᶠ n in ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ), X n ≤ Y n) : Ω.Near X Y := tendsto_const_nhds.congr' (l.mono fun n l => by simp [gap, excess_eq_zero₂.2 l])
theorem of_le (l : ∀ n, X n ≤ Y n) : Ω.Near X Y := of_eventually (.of_forall l)
theorem refl (X : Ω.Seq ι) : Ω.Near X X := of_le fun _ => le_rfl
theorem trans (h : Ω.Near X Y) (h' : Ω.Near Y Z) : Ω.Near X Z := h.of_add h' fun _ => excess_triangle₄ ..
theorem mono (h : Ω.Near X Y) (l : ∀ n, X' n ≤ X n) (l' : ∀ n, Y n ≤ Y' n) : Ω.Near X' Y' := (of_le l).trans (h.trans (of_le l'))
theorem sup (h : Ω.Near X Y) (h' : Ω.Near X' Y') : Ω.Near (fun n => X n ⊔ X' n) fun n => Y n ⊔ Y' n := h.of_add h' fun _ => excess_sup_sup ..
theorem inf (h : Ω.Near X Y) (h' : Ω.Near X' Y') : Ω.Near (fun n => X n ⊓ X' n) fun n => Y n ⊓ Y' n := h.of_add h' fun _ => excess_inf_inf ..
theorem comap (h : Ω.Near X Y) (f : Mat κ ι) : Ω.Near (fun n => (X n).comap f) fun n => (Y n).comap f := h.near_of_excess_le 1 (by simp [excess_comap_le₄])
theorem pow {X Y : Ω.Seq Unit} (h : Ω.Near X Y) (ι : Type) [Finite ι] : Ω.Near (fun n => (X n).pow ι) fun n => (Y n).pow ι :=
  h.near_of_excess_le (Nat.card ι) (by simp)
protected theorem perm (h : Ω.Near X Y) (g : ℕ → Equiv.Perm Site) : Ω.Near (fun n => perm (g n) (X n)) fun n => perm (g n) (Y n) :=
  h.near_of_excess_le 1 (by simp)

theorem pi {X Y : α → Ω.Seq ι} (h : ∀ a, Ω.Near (X a) (Y a)) : Ω.Near (fun n => Lin.Sub.pi (X · n)) fun n => Lin.Sub.pi (Y · n) := by
  have := Fintype.ofFinite α
  simpa [Near, gap, Finset.sum_div] using tendsto_finsetSum Finset.univ fun a _ => h a

theorem tendsto {r : ℝ} (t : Tendsto (fun n => Ω.gap (X n) (Y n)) ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) (𝓝 r)) (a : Ω.Near X X') (a' : Ω.Near X' X) (b : Ω.Near Y Y')
    (b' : Ω.Near Y' Y) : Tendsto (fun n => Ω.gap (X' n) (Y' n)) ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) (𝓝 r) := by
  have key {n} (X X' Y' Y : (Ω.L n).Sub ι) : Ω.gap X Y ≤ Ω.gap X X' + Ω.gap X' Y' + Ω.gap Y' Y := by
    simp only [gap, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith [excess_triangle₄ X X' Y, excess_triangle₄ X' Y' Y]) (Ω.u_pos n).le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using (t.sub a).sub b') (by simpa using (t.add a').add b) (fun n => ?_) fun n => ?_
  · dsimp only; linarith [key (X n) (X' n) (Y' n) (Y n)]
  · dsimp only; linarith [key (X' n) (X n) (Y n) (Y' n)]

end Near
end Tower
end GaussianFoundations.RiemannRochFamily
end
end

-- CostComplexityMeasures/ComplexityCalculus/ArrayFamilies.lean
section
noncomputable section
namespace GaussianFoundations.Cost
open Filter Kronecker
open Fintype (card)
open Real (log exp)
open AddMonoidAlgebra (single)

lemma tens_mul {A B A' B' A'' B'' C D C' D' C'' D'' R : Type} [CommRing R] [Fintype A'] [Fintype B']
    [Fintype C'] [Fintype D'] (T : Arr A' B' A'' B'' R) (T' : Arr A B A' B' R)
    (S : Arr C' D' C'' D'' R) (S' : Arr C D C' D' R) :
    tens T S * tens T' S' = tens (T * T') (S * S') := by
  ext i j
  simp only [tens, Matrix.of_apply, Matrix.mul_apply, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.prodProdProdComm _ _ _ _) _ _ fun _ => by simp; ring

lemma spare_map {A B A' B' R : Type} [CommRing R] (n : ℕ) (Z : Arr A B A' B' ℤ) :
    spare n (Z.map (Int.cast : ℤ → R)) = (spare n Z).map Int.cast := by
  ext i j; simp [spare, tens, Matrix.one_apply]

variable {K Ω : Type} [Field K] [CharZero K] {Q : Base} {S : Scale Q Ω} {v : AbsoluteValue K ℝ}
  {τ ρ ρ' τ₁ ρ₁ ρ₁' τ₂ ρ₂ ρ₂' : ℝ} {x y z : Ω → ℝ} {A B A' B' C D C' D' J : Ω → Type}
  [∀ ω, Fintype (A ω)] [∀ ω, Fintype (B ω)] [∀ ω, Fintype (A' ω)] [∀ ω, Fintype (B' ω)]
  [∀ ω, Fintype (C ω)] [∀ ω, Fintype (D ω)] [∀ ω, Fintype (C' ω)] [∀ ω, Fintype (D' ω)]
  [∀ ω, Fintype (J ω)] {T T₁ : ∀ ω, Arr (A ω) (B ω) (A' ω) (B' ω) (Pol K)}
  {T' : ∀ ω, Arr (C ω) (D ω) (C' ω) (D' ω) (Pol K)}

variable (S v τ ρ ρ' x T) in
def Made : Prop := ∃ b, Poly S b ∧ ∀ C : ℝ, ∀ δ > (0 : ℝ), ∀ᶠ ω in S.F,
  HasBoundedExpansion v (Q.κ (S.n ω)) (C * S.sz ω) (δ * S.k ω) (fun y => Net τ ρ ρ' (b ω) (x ω + δ * S.k ω + y)) (T ω)

variable (S v τ ρ ρ' x T) in
def Built : Prop := ∀ᶠ C in atTop,
  Made S v τ ρ ρ' (fun ω => x ω + 2 * τ * log (S.sp C ω)) fun ω => spare (S.sp C ω) (T ω)

lemma half_mul_le {δ : ℝ} (hδ : 0 < δ) (k : ℕ) : δ / 2 * k ≤ δ * k := by gcongr; linarith

namespace Made

lemma mono (h : Made S v τ ρ ρ' x T) (hx : ∀ δ > (0 : ℝ), ∀ᶠ ω in S.F, x ω ≤ y ω + δ * S.k ω)
    (hT : ∀ᶠ ω in S.F, T ω = T₁ ω) (h1 : ρ₁' ≤ ρ') : Made S v τ ρ ρ₁' y T₁ := by
  obtain ⟨b, hb, h⟩ := h
  refine ⟨b, hb, fun C δ hδ => ?_⟩
  filter_upwards [h C _ (half_pos hδ), hx _ (half_pos hδ), hT] with ω h hx hT
  exact hT ▸ h.mono le_rfl (half_mul_le hδ _) fun _ _ h =>
    (h.scale zero_le_one (by simp) (by simp) (by simpa)).mono le_rfl (by linarith)

lemma le (h : Made S v τ ρ ρ' x T) (hx : ∀ ω, x ω ≤ y ω) : Made S v τ ρ ρ' y T :=
  h.mono (fun δ hδ => .of_forall fun ω => le_add_of_le_of_nonneg (hx ω) (by positivity)) (by simp)
    le_rfl

variable [Moderate S C] [Moderate S D] [Moderate S C'] [Moderate S D']

lemma sum_pull [Moderate S J] (h : Made S v τ ρ ρ' x T) (hJ : ∀ᶠ ω in S.F, Nonempty (J ω))
    (hT : ∀ᶠ ω in S.F, ∃ (P : J ω → _) (P' : J ω → _) (f : J ω → _) (g : J ω → _) (f' : J ω → _)
      (g' : J ω → _), T' ω = ∑ u, pull (P u) (P' u) (f u) (g u) (f' u) (g' u) (T ω)) :
    Made S v τ ρ ρ' (fun ω => x ω + (τ + ρ + ρ') * log (card (J ω))) T' := by
  obtain ⟨b, hb, h⟩ := h
  obtain ⟨c, c1, c2⟩ := ((S.poly fun ω => (C' ω × D' ω) × (C ω × D ω) × J ω).ev.and
    (S.poly J).ev).exists
  refine ⟨_, ((S.poly J).pow 3).mul hb, fun C δ hδ => ?_⟩
  filter_upwards [h (C + c) _ (half_pos hδ), c1, c2, hJ, hT, S.slight c (half_pos hδ)]
  rintro ω h c1 c2 hJ ⟨P, P', f, g, f', g', hT⟩ hs
  have key {R : Type} [CommRing R] (Z : Arr _ _ _ _ R) :
      ∑ u, pull (P u) (P' u) (f u) (g u) (f' u) (g' u) Z = sel (fun u i j => P' u i.1 ∧ P u j.1)
        (fun u i _ => (f' u i.1, g' u i.2)) (fun u _ j => (f u j.1, g u j.2)) Z := by
    ext i j; simp only [Matrix.sum_apply, pull, sel, Matrix.of_apply]; congr!
  rw [add_mul] at h
  rw [hT, key]
  refine (h.mono le_rfl (half_mul_le hδ _) fun _ _ h => h).sel (Q.nonneg _) c1 c2 _ _ _ fun y Z hZ => ?_
  rw [← key]
  exact (hZ.sum_pull ..).mono le_rfl (by linarith)

protected lemma pull (h : Made S v τ ρ ρ' x T)
    (hT : ∀ ω, ∃ P P' f g f' g', T' ω = pull P P' f g f' g' (T ω)) : Made S v τ ρ ρ' x T' := by
  refine (h.sum_pull (J := fun _ => Unit) (.of_forall fun _ => ⟨()⟩) (.of_forall fun ω => ?_)).le (by simp)
  obtain ⟨P, P', f, g, f', g', h⟩ := hT ω
  exact ⟨fun _ => P, fun _ => P', fun _ => f, fun _ => g, fun _ => f', fun _ => g', by simpa⟩

variable [Moderate S A] [Moderate S B] [Moderate S A'] [Moderate S B']

lemma bilinear {E F E' F' : Ω → Type} [∀ ω, Fintype (E ω)] [∀ ω, Fintype (F ω)]
    [∀ ω, Fintype (E' ω)] [∀ ω, Fintype (F' ω)] [Moderate S E] [Moderate S F] [Moderate S E']
    [Moderate S F'] [Moderate S J] {V : ∀ ω, Arr (E ω) (F ω) (E' ω) (F' ω) (Pol K)}
    (h : Made S v τ₁ ρ₁ ρ₁' x T) (h' : Made S v τ₂ ρ₂ ρ₂' y T') (m : ℕ)
    (hV : ∀ ω, ∃ (P : J ω → _) (f g : _), V ω = sel P f g (T ω ⊗ₖ T' ω) ∧ ∀ (b x y : ℝ) Z Z',
      card (A ω) ≤ b → card (B ω) ≤ b → Net τ₁ ρ₁ ρ₁' b x Z → Net τ₂ ρ₂ ρ₂' b y Z' →
      Net τ ρ ρ' (b ^ m) (x + y) (sel P f g (Z ⊗ₖ Z'))) :
    Made S v τ ρ ρ' (fun ω => x ω + y ω) V := by
  obtain ⟨C₀, hC⟩ := HasBoundedExpansion.kronecker
  obtain ⟨b, hb, h⟩ := h
  obtain ⟨b', hb', h'⟩ := h'
  obtain ⟨c, c1, c2, c3, c4, c5, c6⟩ := ((S.poly fun ω => (E' ω × F' ω) × (E ω × F ω) × J ω).ev.and <|
    (S.poly J).ev.and <| (S.poly A).ev.and <| (S.poly B).ev.and <| hb.ev.and hb'.ev).exists
  refine ⟨_, (Poly.exp c).pow m, fun C₁ δ hδ => ?_⟩
  obtain ⟨H, H1, H2, H3, H4, H5, H6, H7⟩ := ((eventually_ge_atTop (C₁ + c)).and <|
    (eventually_ge_atTop δ).and <| (Poly.const (S := S) (exp 1)).ev.and <|
    (S.poly fun ω => (A' ω × B' ω) × A ω × B ω).ev.and <|
    (S.poly fun ω => (C' ω × D' ω) × C ω × D ω).ev.and <| (hb.pow 7).ev.and (hb'.pow 7).ev).exists
  have hδ' : 0 < δ / 3 := by positivity
  filter_upwards [h (C₀ * H) _ hδ', h' (C₀ * H) _ hδ', c1, c2, c3, c4, c5, c6, H3, H4, H5, H6, H7,
    S.slight c hδ'] with ω h h' c1 c2 c3 c4 c5 c6 H3 H4 H5 H6 H7 hs
  obtain ⟨P, f, g, hV, hN⟩ := hV ω
  rw [mul_assoc] at h h'
  have k0 : 0 ≤ δ * S.k ω := by positivity
  have := hC h h' (Real.exp_le_exp.1 H3) (mul_le_mul (by linarith) (S.le_sz ω) (by simp) (by linarith))
    H4 H5 (fun _ _ h => h.bdd.mono H6) fun _ _ h => h.bdd.mono H7
  rw [hV]
  refine (this.mono (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right H1 (S.sz_nonneg ω))
    (by linarith) fun _ _ h => h).sel (Q.nonneg _) c1 c2 _ _ _ ?_
  rintro _ _ ⟨y, y', Z, Z', hZ, hZ', rfl, rfl⟩
  exact (hN _ _ _ _ _ c3 c4 (hZ.mono c5 le_rfl) (hZ'.mono c6 le_rfl)).mono le_rfl (by linarith)

protected lemma tens (h : Made S v τ ρ ρ' x T) (h' : Made S v τ ρ ρ' y T') :
    Made S v τ ρ ρ' (fun ω => x ω + y ω) fun ω => tens (T ω) (T' ω) := by
  refine h.bilinear (J := fun _ => Unit) h' 2 fun ω => ⟨⊤,
    fun _ i _ => ((i.1.1, i.2.1), i.1.2, i.2.2), fun _ _ i => ((i.1.1, i.2.1), i.1.2, i.2.2),
    by simp [sel, tens], fun b x y Z Z' _ _ h h' => ?_⟩
  simpa [sel, tens, sq] using h.tens h'

omit [∀ ω, Fintype (C' ω)] [∀ ω, Fintype (D' ω)] [Moderate S C'] [Moderate S D']

lemma mul {T' : ∀ ω, Arr (C ω) (D ω) (A ω) (B ω) (Pol K)} (h : Made S v τ₁ ρ₁ ρ₁' x T)
    (h' : Made S v τ₂ ρ₂ ρ₂' y T') (hj : Joins τ₁ ρ₁ ρ₁' τ₂ ρ₂ ρ₂' τ ρ ρ') :
    Made S v τ ρ ρ' (fun ω => x ω + y ω) fun ω => T ω * T' ω := by
  refine h.bilinear (J := fun ω => A ω × B ω) h' 5 fun ω => ⟨⊤, fun u i _ => (i, u),
    fun u _ j => (u, j), Matrix.ext fun _ _ => by simp [sel, Matrix.mul_apply],
    fun b x y Z Z' hA hB h h' => ?_⟩
  convert h.mul h' hj hA hB
  ext i j; simp [sel, Matrix.mul_apply]

lemma built [∀ ω, DecidableEq (C ω)] [∀ ω, DecidableEq (D ω)]
    (h : Made S v τ ρ ρ' y fun ω => tens (T ω) (1 : Arr (C ω) (D ω) (C ω) (D ω) (Pol K)))
    (hx : ∀ᶠ ω in S.F, Nonempty (C ω) ∧ Nonempty (D ω) ∧
      y ω ≤ x ω + τ * (log (card (C ω)) + log (card (D ω)))) : Built S v τ ρ ρ' x T := by
  obtain ⟨b, hb, h⟩ := h
  filter_upwards [(S.poly C).ev, (S.poly D).ev] with E hC hD
  obtain ⟨c, hc⟩ := (S.poly fun ω => ((A' ω × Fin (S.sp E ω)) × B' ω × Fin (S.sp E ω)) ×
    ((A ω × Fin (S.sp E ω)) × B ω × Fin (S.sp E ω)) × Unit).ev.exists
  have p2 := (Poly.const 2).mul (S.poly_auxiliarySize E)
  refine ⟨_, hb.mul (p2.mul p2), fun H δ hδ => ?_⟩
  filter_upwards [h (H + c) _ (half_pos hδ), hC, hD, hc, hx,
    S.large (fun _ => 2 * |τ| * log 2) (half_pos hδ)] with ω h hC hD hc ⟨_, _, hx⟩ hk
  rw [add_mul] at h
  exact (h.enlarge (Q.nonneg _) (Scale.le_sp_of_le_exp hC) (Scale.le_sp_of_le_exp hD) hc).mono le_rfl (half_mul_le hδ _)
    fun _ _ h => h.mono le_rfl (by linarith)

end Made
end GaussianFoundations.Cost
end
end

-- CostComplexityMeasures/ComplexityCalculus/AuxiliaryRegisters.lean
section
noncomputable section
namespace GaussianFoundations.Cost.Built
open Filter
open Fintype (card)
open Real (log exp)
open AddMonoidAlgebra (single)

variable {K Ω I : Type} [Field K] [CharZero K] {Q : Base} {S : Scale Q Ω} {v : AbsoluteValue K ℝ}
  {τ ρ ρ' τ₁ ρ₁ ρ₁' τ₂ ρ₂ ρ₂' : ℝ} {x y : Ω → ℝ} {A B A' B' C D C' D' J : Ω → Type}
  [∀ ω, Fintype (A ω)] [∀ ω, Fintype (B ω)] [∀ ω, Fintype (A' ω)] [∀ ω, Fintype (B' ω)]
  [∀ ω, Fintype (C ω)] [∀ ω, Fintype (D ω)] [∀ ω, Fintype (C' ω)] [∀ ω, Fintype (D' ω)]
  [∀ ω, Fintype (J ω)] {T T₁ : ∀ ω, Arr (A ω) (B ω) (A' ω) (B' ω) (Pol K)}
  {T' : ∀ ω, Arr (C ω) (D ω) (C' ω) (D' ω) (Pol K)}

lemma weaken (h : Built S v τ ρ ρ' x T) (hx : ∀ δ > (0 : ℝ), ∀ᶠ ω in S.F, x ω ≤ y ω + δ * S.k ω)
    (hT : ∀ᶠ ω in S.F, T ω = T₁ ω) (h1 : ρ₁' ≤ ρ') : Built S v τ ρ ρ₁' y T₁ :=
  Eventually.mono h fun _ h => h.mono (fun δ hδ => (hx δ hδ).mono fun _ _ => by linarith)
    (hT.mono fun _ h => by rw [h]) h1

lemma le (h : Built S v τ ρ ρ' x T) (hx : ∀ᶠ ω in S.F, x ω ≤ y ω) (hT : ∀ ω, T ω = T₁ ω) :
    Built S v τ ρ ρ' y T₁ :=
  h.weaken (fun δ hδ => hx.mono fun ω h => le_add_of_le_of_nonneg h (by positivity)) (.of_forall hT)
    le_rfl

lemma smul (h : Built S v τ ρ ρ' x T) (a r : Ω → ℝ) (c : Ω → K)
    (hc : ∀ᶠ ω in S.F, HasLogSizeLe v (Q.κ (S.n ω)) (r ω) (c ω)) :
    Built S v τ ρ ρ' (fun ω => x ω - a ω + r ω) fun ω => (single (a ω) (c ω) : Pol K) • T ω := by
  filter_upwards [h] with E ⟨b, hb, h⟩
  refine ⟨b, hb, fun C δ hδ => ?_⟩
  filter_upwards [h C δ hδ, hc] with ω h hc
  convert h.smul hc (a ω) fun y f hf => ?_ using 1
  · exact Matrix.ext fun _ _ => by simp [spare, tens, mul_assoc]
  · exact hf.mono le_rfl (by linarith)

lemma sum (s : Ω → Finset I) {V : ∀ p : Ω × I, Arr (A p.1) (B p.1) (A' p.1) (B' p.1) (Pol K)}
    (h : Built (S.over s) v τ ρ ρ' (fun p => x p.1) V) (hs : IsSubexponential S fun ω => (s ω).card)
    (hT : ∀ ω i j, T ω i j = ∑ u ∈ s ω, V (ω, u) i j) : Built S v τ ρ ρ' x T := by
  filter_upwards [h] with E ⟨b, hb, h⟩
  obtain ⟨c, hc⟩ := hb.ev.exists
  refine ⟨_, .exp c, fun C δ hδ => ?_⟩
  filter_upwards [S.ev_over.1 (h C _ (half_pos hδ)), S.ev_over.1 hc, hs _ (half_pos hδ)] with ω h hc hs
  have e : spare (S.sp E ω) (T ω) = ∑ u ∈ s ω, spare (S.sp E ω) (V (ω, u)) :=
    Matrix.ext fun _ _ => by simp [spare, tens, hT, Matrix.sum_apply, Finset.sum_mul]
  rw [e]
  refine (HasBoundedExpansion.sum (fun u hu => ?_) hs (by positivity)).mono le_rfl (by linarith) fun _ _ h => h
  exact (h u hu).mono le_rfl le_rfl fun y f hf =>
    hf.mono (hc u hu) (add_le_add (add_le_add le_rfl (half_mul_le hδ _)) le_rfl)

lemma of_net {Z : ∀ ω, Arr (A ω) (B ω) (A' ω) (B' ω) ℤ} {b : Ω → ℝ} (hb : Poly S b)
    (h : ∀ᶠ ω in S.F, Net τ ρ ρ' (b ω) (x ω) (Z ω)) :
    Built S v τ ρ ρ' x fun ω => (Z ω).map Int.cast := by
  refine .of_forall fun E => ?_
  have hp := hb.mul ((S.poly_auxiliarySize E).mul (S.poly_auxiliarySize E))
  obtain ⟨c, hc⟩ := (hp.pow 7).ev.exists
  refine ⟨_, hp, fun C δ hδ => ?_⟩
  filter_upwards [h, hc, S.slight c hδ] with ω h hc hs
  have := h.tens (Net.one (A := Fin (S.sp E ω)) (B := Fin (S.sp E ω)))
  simp only [Fintype.card_fin] at this
  rw [spare_map]
  refine .of_near (F := {spare _ (Z ω)}) (fun ℓ _ h => h _ (by simp)) (this.bdd.mono hc) (Q.nonneg _)
    (by positivity) (by simp; positivity) fun f hf => ?_
  rw [Finset.mem_singleton.1 hf]
  exact this.mono le_rfl (by linarith)

variable [Moderate S A] [Moderate S B] [Moderate S A'] [Moderate S B'] [Moderate S C] [Moderate S D]
  [Moderate S C'] [Moderate S D'] [Moderate S J]

variable (C D) in
lemma one [∀ ω, DecidableEq (C ω)] [∀ ω, DecidableEq (D ω)]
    (h : ∀ᶠ ω in S.F, Nonempty (C ω) ∧ Nonempty (D ω)) :
    Built S v τ ρ ρ' (fun ω => τ * (log (card (C ω)) + log (card (D ω))))
      fun ω => (1 : Arr (C ω) (D ω) (C ω) (D ω) (Pol K)) :=
  (of_net ((S.poly C).mul (S.poly D)) (h.mono fun _ ⟨_, _⟩ => Net.one)).le (by simp) (by simp)

omit [Moderate S A] [Moderate S B] [Moderate S A'] [Moderate S B'] in
lemma sum_pull (h : Built S v τ ρ ρ' x T) (hJ : ∀ᶠ ω in S.F, Nonempty (J ω))
    (hT : ∀ᶠ ω in S.F, ∃ (P : J ω → _) (P' : J ω → _) (f : J ω → _) (g : J ω → _) (f' : J ω → _)
      (g' : J ω → _), T' ω = ∑ u, pull (P u) (P' u) (f u) (g u) (f' u) (g' u) (T ω)) :
    Built S v τ ρ ρ' (fun ω => x ω + (τ + ρ + ρ') * log (card (J ω))) T' := by
  filter_upwards [h] with E h
  refine (h.sum_pull hJ (hT.mono ?_)).le fun _ => by linarith
  rintro ω ⟨P, P', f, g, f', g', e⟩
  exact ⟨fun u a => P u a.1, fun u a => P' u a.1, fun u => .map (f u) id, fun u => .map (g u) id,
    fun u => .map (f' u) id, fun u => .map (g' u) id,
    Matrix.ext fun _ _ => by simp [e, spare, tens, pull, Matrix.sum_apply, Finset.sum_mul]; rfl⟩

omit [Moderate S A] [Moderate S B] [Moderate S A'] [Moderate S B'] in
protected lemma pull (h : Built S v τ ρ ρ' x T)
    (hT : ∀ᶠ ω in S.F, x ω ≤ y ω ∧ ∃ P P' f g f' g', T' ω = pull P P' f g f' g' (T ω)) :
    Built S v τ ρ ρ' y T' := by
  refine (h.sum_pull (J := fun _ => Unit) (.of_forall fun _ => ⟨()⟩) (hT.mono ?_)).le
    (hT.mono fun _ h => by simpa using h.1) fun _ => rfl
  rintro ω ⟨-, P, P', f, g, f', g', h⟩
  exact ⟨fun _ => P, fun _ => P', fun _ => f, fun _ => g, fun _ => f', fun _ => g', by simpa⟩

protected lemma tens (h : Built S v τ ρ ρ' x T) (h' : Built S v τ ρ ρ' y T') :
    Built S v τ ρ ρ' (fun ω => x ω + y ω) fun ω => tens (T ω) (T' ω) := by
  obtain ⟨E, h, h'⟩ := (Eventually.and h h').exists
  refine Made.built (C := fun ω => Fin (S.sp E ω) × Fin (S.sp E ω))
    (D := fun ω => Fin (S.sp E ω) × Fin (S.sp E ω)) ((h.tens h').pull fun ω => ?_)
    (.of_forall fun ω => ⟨inferInstance, inferInstance, ?_⟩)
  · refine ⟨⊤, ⊤, Equiv.prodProdProdComm _ _ _ _, Equiv.prodProdProdComm _ _ _ _,
      Equiv.prodProdProdComm _ _ _ _, Equiv.prodProdProdComm _ _ _ _, Matrix.ext fun _ _ => ?_⟩
    simp [spare, tens, pull, Matrix.one_apply, Prod.ext_iff]
    split_ifs <;> first | rfl | tauto
  · simp [Real.log_mul, NeZero.ne]; linarith

lemma mul {T' : ∀ ω, Arr (C ω) (D ω) (A ω) (B ω) (Pol K)} (h : Built S v τ₁ ρ₁ ρ₁' x T)
    (h' : Built S v τ₂ ρ₂ ρ₂' y T') (hj : Joins τ₁ ρ₁ ρ₁' τ₂ ρ₂ ρ₂' τ ρ ρ') (hτ : τ = τ₁ + τ₂) :
    Built S v τ ρ ρ' (fun ω => x ω + y ω) fun ω => T ω * T' ω := by
  filter_upwards [h, h'] with E h h'
  have := h.mul h' hj
  simp only [spare, tens_mul, mul_one] at this
  exact this.le fun _ => by rw [hτ]; linarith

lemma cancel [∀ ω, DecidableEq (C ω)] [∀ ω, DecidableEq (D ω)]
    (h : Built S v τ ρ ρ' (fun ω => x ω + τ * (log (card (C ω)) + log (card (D ω))))
      fun ω => tens (T ω) (1 : Arr (C ω) (D ω) (C ω) (D ω) (Pol K)))
    (hx : ∀ᶠ ω in S.F, Nonempty (C ω) ∧ Nonempty (D ω)) : Built S v τ ρ ρ' x T := by
  obtain ⟨E, h⟩ := Eventually.exists h
  refine Made.built (C := fun ω => C ω × Fin (S.sp E ω)) (D := fun ω => D ω × Fin (S.sp E ω))
    (h.pull fun ω => ?_) (hx.mono fun ω ⟨_, _⟩ => ⟨inferInstance, inferInstance, ?_⟩)
  · refine ⟨⊤, ⊤, (Equiv.prodAssoc _ _ _).symm, (Equiv.prodAssoc _ _ _).symm,
      (Equiv.prodAssoc _ _ _).symm, (Equiv.prodAssoc _ _ _).symm, Matrix.ext fun _ _ => ?_⟩
    simp [spare, tens, pull, Matrix.one_apply, Prod.ext_iff]
    split_ifs <;> first | rfl | tauto
  · simp [Real.log_mul, NeZero.ne]; linarith

end GaussianFoundations.Cost.Built
end
end

-- CostComplexityMeasures/ComplexityCalculus/FixedParameterComplexity.lean
section
noncomputable section
namespace GaussianFoundations.Cost
open Filter
open Fintype (card)
open Real (log exp)
open AddMonoidAlgebra (single)

section
variable {A B A' B' C D R : Type} [CommRing R]

lemma power_one [DecidableEq A] [DecidableEq B] (k : ℕ) : power k (1 : Arr A B A B R) = 1 := by
  ext i j
  simp [power, Matrix.one_apply, Finset.prod_ite_zero, Prod.ext_iff, funext_iff, forall_and]

lemma power_mul [Fintype A] [Fintype B] (k : ℕ) (T : Arr A B A' B' R) (S : Arr C D A B R) :
    power k (T * S) = power k T * power k S := by
  ext i j
  simp only [power, Matrix.of_apply, Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]
  exact Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow _ _ _) _ _ fun _ => rfl

end

variable {K : Type} [Field K] [CharZero K] {Q : Base} {v : AbsoluteValue K ℝ}
  {τ ρ ρ' τ₁ ρ₁ ρ₁' τ₂ ρ₂ ρ₂' : ℝ} {x y z : ℕ → ℝ} {A B A' B' C D C' D' : ℕ → Type}
  [∀ n, Fintype (A n)] [∀ n, Fintype (B n)] [∀ n, Fintype (A' n)] [∀ n, Fintype (B' n)]
  [∀ n, Fintype (C n)] [∀ n, Fintype (D n)] [∀ n, Fintype (C' n)] [∀ n, Fintype (D' n)]
  {T T₁ : ∀ n, Arr (A n) (B n) (A' n) (B' n) (Pol K)} {T' : ∀ n, Arr (C n) (D n) (C' n) (D' n) (Pol K)}

variable (Q v τ ρ ρ' x T) in
def HasComplexityLe : Prop := ∀ ⦃Ω : Type⦄ (S : Scale Q Ω) (j : Ω → ℕ), Linear S j →
  Built S v τ ρ ρ' (fun ω => x (S.n ω) * j ω) fun ω => power (j ω) (T (S.n ω))

namespace HasComplexityLe

lemma weaken (h : HasComplexityLe Q v τ ρ ρ' x T) (hx : ∀ δ > 0, ∀ᶠ n in Q.U, x n ≤ y n + δ)
    (hT : ∀ᶠ n in Q.U, T n = T₁ n) (h1 : ρ₁' ≤ ρ') : HasComplexityLe Q v τ ρ ρ₁' y T₁ := fun Ω S j hj => by
  refine (h S j hj).weaken (fun δ hδ => ?_) ((S.base hT).mono fun _ h => by rw [h]) h1
  obtain ⟨c, hc⟩ := hj
  filter_upwards [hc, S.base (hx (δ / (c + 1)) (by positivity))] with ω a b
  calc _ ≤ (y (S.n ω) + δ / (c + 1)) * j ω := by gcongr
    _ ≤ y (S.n ω) * j ω + δ / (c + 1) * ((c + 1) * S.k ω) := by
      rw [add_mul]; gcongr; norm_cast; nlinarith
    _ = _ := by field_simp

lemma le (h : HasComplexityLe Q v τ ρ ρ' x T) (hx : ∀ n, x n ≤ y n) (hT : ∀ n, T n = T₁ n) : HasComplexityLe Q v τ ρ ρ' y T₁ :=
  h.weaken (fun δ hδ => .of_forall fun n => by linarith [hx n]) (.of_forall hT) le_rfl

lemma smul (h : HasComplexityLe Q v τ ρ ρ' x T) (a : ℝ) {c : K} (hc : v c = 1) :
    HasComplexityLe Q v τ ρ ρ' (fun n => x n - a) fun n => (single a c : Pol K) • T n := fun Ω S j hj =>
  ((h S j hj).smul (fun ω => j ω * a) 0 (fun ω => c ^ j ω) (by simp [HasLogSizeLe, hc])).le
    (.of_forall fun ω => by simp; linarith)
    fun ω => Matrix.ext fun _ _ => by simp [power, Finset.prod_mul_distrib]

variable [Low Q C] [Low Q D] [Low Q C'] [Low Q D']

protected lemma pull (h : HasComplexityLe Q v τ ρ ρ' x T)
    (hT : ∀ n, ∃ P P' f g f' g', T' n = pull P P' f g f' g' (T n)) : HasComplexityLe Q v τ ρ ρ' x T' := by
  refine fun Ω S j hj => (h S j hj).pull (.of_forall fun ω => ⟨le_rfl, ?_⟩)
  obtain ⟨P, P', f, g, f', g', e⟩ := hT (S.n ω)
  refine ⟨fun a => ∀ t, P (a t), fun a => ∀ t, P' (a t), (f ∘ ·), (g ∘ ·), (f' ∘ ·), (g' ∘ ·),
    Matrix.ext fun _ _ => ?_⟩
  simp only [e, power, pull, Matrix.of_apply, Finset.prod_ite_zero]
  congr 1; simp [forall_and]

variable (C D) in
lemma one [∀ n, DecidableEq (C n)] [∀ n, DecidableEq (D n)] [∀ n, Nonempty (C n)]
    [∀ n, Nonempty (D n)] : HasComplexityLe Q v τ ρ ρ' (fun n => τ * (log (card (C n)) + log (card (D n))))
      fun n => (1 : Arr (C n) (D n) (C n) (D n) (Pol K)) := fun Ω S j hj =>
  (Built.one (fun ω => Fin (j ω) → C (S.n ω)) (fun ω => Fin (j ω) → D (S.n ω))
    (.of_forall fun _ => ⟨inferInstance, inferInstance⟩)).le
    (.of_forall fun _ => by simp; linarith) fun _ => (power_one _).symm

variable [Low Q A] [Low Q B] [Low Q A'] [Low Q B']

protected lemma tens (h : HasComplexityLe Q v τ ρ ρ' x T) (h' : HasComplexityLe Q v τ ρ ρ' y T') :
    HasComplexityLe Q v τ ρ ρ' (fun n => x n + y n) fun n => tens (T n) (T' n) := fun Ω S j hj => by
  have m (A C : ℕ → Type) [Low Q A] [Low Q C] := Moderate.pi S j fun n => A n × C n
  have := m A C; have := m B D; have := m A' C'; have := m B' D'
  refine ((h S j hj).tens (h' S j hj)).pull (.of_forall fun ω => ⟨by linarith, ⊤, ⊤,
    Equiv.arrowProdEquivProdArrow _ _ _, Equiv.arrowProdEquivProdArrow _ _ _,
    Equiv.arrowProdEquivProdArrow _ _ _, Equiv.arrowProdEquivProdArrow _ _ _, ?_⟩)
  simp [power, pull, tens, Finset.prod_mul_distrib]

lemma cancel [∀ n, DecidableEq (C n)] [∀ n, DecidableEq (D n)] [∀ n, Nonempty (C n)]
    [∀ n, Nonempty (D n)]
    (h : HasComplexityLe Q v τ ρ ρ' y fun n => tens (T n) (1 : Arr (C n) (D n) (C n) (D n) (Pol K)))
    (hx : ∀ n, y n ≤ x n + τ * (log (card (C n)) + log (card (D n)))) : HasComplexityLe Q v τ ρ ρ' x T := by
  intro Ω S j hj
  refine Built.cancel (C := fun ω => Fin (j ω) → C (S.n ω)) (D := fun ω => Fin (j ω) → D (S.n ω))
    ((h.le hx (fun _ => rfl) S j hj).pull (.of_forall fun ω => ⟨by simp; linarith, ⊤, ⊤,
      fun a t => (a.1 t, a.2 t), fun a t => (a.1 t, a.2 t), fun a t => (a.1 t, a.2 t),
      fun a t => (a.1 t, a.2 t), ?_⟩)) (.of_forall fun _ => ⟨inferInstance, inferInstance⟩)
  rw [← power_one]
  simp [power, pull, tens, Finset.prod_mul_distrib]

lemma mul {T' : ∀ n, Arr (C n) (D n) (A n) (B n) (Pol K)} (h : HasComplexityLe Q v τ₁ ρ₁ ρ₁' x T)
    (h' : HasComplexityLe Q v τ₂ ρ₂ ρ₂' y T') (hj' : Joins τ₁ ρ₁ ρ₁' τ₂ ρ₂ ρ₂' τ ρ ρ') (hτ : τ = τ₁ + τ₂) :
    HasComplexityLe Q v τ ρ ρ' (fun n => x n + y n) fun n => T n * T' n := fun Ω S j hj =>
  ((h S j hj).mul (h' S j hj) hj' hτ).le (.of_forall fun _ => by linarith) fun _ => (power_mul ..).symm

protected lemma power (h : HasComplexityLe Q v τ ρ ρ' x T) (m : ℕ) :
    HasComplexityLe Q v τ ρ ρ' (fun n => m * x n) fun n => power m (T n) := fun Ω S j hj => by
  have i (A : ℕ → Type) [Low Q A] := Moderate.pi S j fun n => Fin m → A n
  have := i A; have := i B; have := i A'; have := i B'
  refine (h S (fun ω => j ω * m) (hj.of_le m (by simp [mul_comm]))).pull (.of_forall fun ω =>
    ⟨by push_cast; linarith, ⊤, ⊤, (·.uncurry ∘ finProdFinEquiv.symm),
      (·.uncurry ∘ finProdFinEquiv.symm), (·.uncurry ∘ finProdFinEquiv.symm),
      (·.uncurry ∘ finProdFinEquiv.symm), Matrix.ext fun _ _ => ?_⟩)
  simp only [power, pull, Matrix.of_apply, ← Fintype.prod_prod_type']
  exact (finProdFinEquiv.symm.prod_comp _).symm.trans (ite_eq_left (by simp)).symm

lemma le_of_le_power {m : ℕ} (h : HasComplexityLe Q v τ ρ ρ' (fun n => m * x n) fun n => power m (T n)) (hm : 0 < m)
    (h' : HasComplexityLe Q v τ ρ ρ' y T) : HasComplexityLe Q v τ ρ ρ' x T := fun Ω S j hj => by
  have l1 : Linear S fun ω => j ω / m := hj.of_le 1 (by simp [Nat.div_le_self])
  have l2 : Linear S fun ω => j ω % m := hj.of_le 1 (by simp [Nat.mod_le])
  have i (A : ℕ → Type) [Low Q A] := Moderate.pi S (fun ω => j ω / m) fun n => Fin m → A n
  have := i A; have := i B; have := i A'; have := i B'
  refine (((h S _ l1).tens (h' S _ l2)).pull (.of_forall fun ω => ⟨le_rfl, ?_⟩)).weaken
    (fun δ hδ => ?_) (.of_forall fun _ => rfl) le_rfl
  · obtain ⟨e⟩ : Nonempty (Fin (j ω / m) × Fin m ⊕ Fin (j ω % m) ≃ Fin (j ω)) :=
      Fintype.card_eq.1 (by simp [Nat.div_add_mod'])
    let f {A : Type} (a : Fin (j ω) → A) := (fun s t => a (e (.inl (s, t))), fun t => a (e (.inr t)))
    refine ⟨⊤, ⊤, f, f, f, f, ?_⟩
    simp [power, pull, tens, f, ← e.prod_comp, Fintype.prod_prod_type]
  · filter_upwards [S.large (fun n => |y n - x n| * m) hδ] with ω h
    have e : (j ω : ℝ) = m * (j ω / m : ℕ) + (j ω % m : ℕ) := by exact_mod_cast (Nat.div_add_mod _ _).symm
    have : (y (S.n ω) - x (S.n ω)) * (j ω % m : ℕ) ≤ |y (S.n ω) - x (S.n ω)| * m := by
      gcongr; exacts [le_abs_self _, (Nat.mod_lt _ hm).le]
    rw [e]; linarith

lemma add {a b : ℝ} (h : HasComplexityLe Q v τ ρ ρ' (fun n => x n + τ * log a) T)
    (h' : HasComplexityLe Q v τ ρ ρ' (fun n => x n + τ * log b) T₁) (ha : 0 < a) (hb : 0 < b) (hτ : 0 ≤ τ)
    (hρ : 0 ≤ ρ + ρ') :
    HasComplexityLe Q v τ ρ ρ' (fun n => x n + τ * log (a + b) + (ρ + ρ') * log 2) fun n => T n + T₁ n := by
  intro Ω S j hj
  let s ω := Finset.range (j ω + 1)
  have hs : ∀ᶠ p in (S.over s).F, p.2 ≤ j p.1 := S.ev_over.2 (by simp [s])
  have l0 := hj.over s
  have l1 : Linear (S.over s) fun p => p.2 := l0.of_le 1 (by simpa using hs)
  have l2 : Linear (S.over s) fun p => j p.1 - p.2 := l0.of_le 1 (by simp)
  have i (A : ℕ → Type) [Low Q A] := Moderate.pi (S.over s) (fun p => j p.1) A
  have := i A; have := i B; have := i A'; have := i B'
  have : Moderate (S.over s) fun p => {P : Finset (Fin (j p.1)) // P.card = p.2} :=
    ⟨(i fun _ => Bool).out.mono (.of_forall fun p => by simp; exact_mod_cast Nat.choose_le_two_pow _ _)⟩
  have key := ((h _ _ l1).tens (h' _ _ l2)).sum_pull
    (J := fun p => {P : Finset (Fin (j p.1)) // P.card = p.2})
    (T' := fun p => (∑ P : {P : Finset (Fin (j p.1)) // P.card = p.2}, .of fun i k =>
      (∏ t ∈ P.1, T (S.n p.1) (i.1 t, i.2 t) (k.1 t, k.2 t)) *
        ∏ t ∈ P.1ᶜ, T₁ (S.n p.1) (i.1 t, i.2 t) (k.1 t, k.2 t) :
      Arr (Fin (j p.1) → A (S.n p.1)) (Fin (j p.1) → B (S.n p.1)) (Fin (j p.1) → A' (S.n p.1))
        (Fin (j p.1) → B' (S.n p.1)) _))
    (hs.mono fun p h => Fintype.card_pos_iff.1 (by simpa using Nat.choose_pos h))
    (.of_forall fun p => by
      let e (P : {P : Finset (Fin (j p.1)) // P.card = p.2}) := (P.1.equivFinOfCardEq P.2).symm
      let e' (P : {P : Finset (Fin (j p.1)) // P.card = p.2}) :=
        (P.1ᶜ.equivFinOfCardEq (n := j p.1 - p.2) (by simp [Finset.card_compl, P.2])).symm
      let f {A : Type} P (a : Fin (j p.1) → A) := (fun t => a (e P t), fun t => a (e' P t))
      refine ⟨⊤, ⊤, f, f, f, f, Finset.sum_congr rfl fun P _ => Matrix.ext fun _ _ => ?_⟩
      rw [Matrix.of_apply, ← P.1.prod_coe_sort, ← P.1ᶜ.prod_coe_sort, ← (e P).prod_comp,
        ← (e' P).prod_comp]
      simp [pull, tens, power, f])
  refine .sum s (key.le (hs.mono fun p hp => ?_) fun _ => rfl) (.of_le hj 1 (by simp [s]))
    fun ω _ _ => ?_
  · have c0 := Nat.choose_pos hp
    have bin {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
        log (a ^ p.2 * b ^ (j p.1 - p.2) * (j p.1).choose p.2) ≤ log ((a + b) ^ j p.1) := by
      refine Real.log_le_log (by positivity) ?_
      rw [add_pow]
      exact Finset.single_le_sum (f := fun m => a ^ m * b ^ (j p.1 - m) * (j p.1).choose m)
        (fun _ _ => by positivity) (by simpa)
    have h1 := mul_le_mul_of_nonneg_left (bin ha hb) hτ
    have h2 := mul_le_mul_of_nonneg_left (bin one_pos one_pos) hρ
    simp (disch := positivity) only [Real.log_mul, Real.log_pow, Real.log_one, Nat.cast_sub hp,
      one_add_one_eq_two, Fintype.card_finset_len, Fintype.card_fin] at h1 h2 ⊢
    linarith
  · simp only [power, Matrix.of_apply, Matrix.add_apply, Matrix.sum_apply, Fintype.prod_add]
    rw [← Finset.sum_fiberwise_of_maps_to (t := s ω) (g := Finset.card)
      (fun P _ => by simpa [s] using card_finset_fin_le P)]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_subtype _ (by simp) _

end HasComplexityLe
end GaussianFoundations.Cost
end
end

-- CostComplexityMeasures/ComplexityCalculus/LargeNumbers.lean
section
noncomputable section
namespace GaussianFoundations.Cost
open Filter
open Fintype (card)
open Real (log exp)
open AddMonoidAlgebra (single)

variable {K : Type} [Field K] [CharZero K] {Q : Base} {v : AbsoluteValue K ℝ}
  {τ ρ ρ' : ℝ} {x : ℕ → ℝ} {A B A' B' : ℕ → Type}
  [∀ n, Fintype (A n)] [∀ n, Fintype (B n)] [∀ n, Fintype (A' n)] [∀ n, Fintype (B' n)]
  [Low Q A] [Low Q B] [Low Q A'] [Low Q B'] {T T₁ : ∀ n, Arr (A n) (B n) (A' n) (B' n) (Pol K)}

lemma card_sums_le {J M : Type} [AddCommMonoid M] [DecidableEq M] [Fintype J] (f : J → M) (k : ℕ) :
    (Finset.univ.image fun w : Fin k → J => ∑ t, f (w t)).card ≤ (k + 1) ^ Fintype.card J := by
  classical
  refine le_trans (Finset.card_le_card (t := Finset.univ.image fun c : J → Fin (k + 1) =>
    ∑ u, (c u : ℕ) • f u) ?_) (Finset.card_image_le.trans (by simp))
  refine Finset.image_subset_iff.2 fun w _ => Finset.mem_image.2 ⟨fun u =>
    ⟨(Finset.univ.filter (w · = u)).card, Nat.lt_succ_of_le (card_finset_fin_le _)⟩, by simp, ?_⟩
  rw [← Finset.sum_fiberwise' _ w f]
  simp only [Finset.sum_const]

def HasCoefficientBound (v : AbsoluteValue K ℝ) (κ θ y : ℝ) (a : Pol K) : Prop := ∀ e, HasLogSizeLe v κ (θ * e + y) (a.coeff e)

lemma HasCoefficientBound.prod {κ θ : ℝ} (hκ : 0 ≤ κ) {E : Finset ℝ} {k : ℕ} {f : Fin k → Pol K} {y : Fin k → ℝ}
    (h : ∀ t, HasCoefficientBound v κ θ (y t) (f t)) (hE : ∀ t, (f t).coeff.support ⊆ E) :
    HasCoefficientBound v κ θ (∑ t, y t + k * (κ * E.card)) (∏ t, f t) := by
  induction k with
  | zero => intro e; by_cases h : e = 0 <;> simp [AddMonoidAlgebra.one_def, h, HasLogSizeLe]
  | succ k ih =>
    intro e
    rw [Fin.prod_univ_succ, AddMonoidAlgebra.coeff_mul_apply_left]
    refine (HasLogSizeLe.sum (r := θ * e + ∑ t, y t + k * (κ * E.card)) (c := E.card)
      (fun u _ => ((h 0 u).mul (ih (fun t => h t.succ) (fun t => hE _) _)).mono ?_) hκ ?_).mono ?_
    · rw [Fin.sum_univ_succ]; linarith
    · linarith [Real.add_one_le_exp E.card, Nat.cast_le (α := ℝ).2 (Finset.card_le_card (hE 0))]
    · push_cast; linarith

def sums (E : Finset ℝ) (k : ℕ) : Finset ℝ := Finset.univ.image fun w : Fin k → E => ∑ t, (w t : ℝ)

lemma support_prod {E : Finset ℝ} {k : ℕ} {f : Fin k → Pol K} (hE : ∀ t, (f t).coeff.support ⊆ E) :
    (∏ t, f t).coeff.support ⊆ sums E k := by
  induction k with
  | zero => simp [sums, AddMonoidAlgebra.one_def]
  | succ k ih =>
    intro e he
    rw [Fin.prod_univ_succ, Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_mul_apply_left] at he
    obtain ⟨u, hu, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    obtain ⟨w, -, hw⟩ := Finset.mem_image.1 (ih (fun t => hE t.succ)
      (Finsupp.mem_support_iff.2 (right_ne_zero_of_mul h)))
    exact Finset.mem_image.2 ⟨Fin.cons ⟨u, hE 0 hu⟩ w, by simp, by simp [Fin.sum_univ_succ, hw]⟩

lemma sum_single_coeff {E : Finset ℝ} {a : Pol K} (h : a.coeff.support ⊆ E) :
    ∑ e ∈ E, single e (a.coeff e) = a :=
  (Finsupp.sum_of_support_subset _ h single (by simp)).symm.trans a.sum_coeff_single

lemma Linear.few_card_sums_of_linear {Ω : Type} {S : Scale Q Ω} {j : Ω → ℕ} (hj : Linear S j) (E : Finset ℝ) :
    IsSubexponential S fun ω => (sums E (j ω)).card := .of_le hj (fun _ => card E) fun _ => card_sums_le _ _

lemma Linear.hasCoefficientBound_prod {Ω : Type} {S : Scale Q Ω} {j : Ω → ℕ} (hj : Linear S j) (E : Finset ℝ)
    (v : AbsoluteValue K ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ η > 0, ∀ᶠ ω in S.F, ∀ (θ : ℝ) (y : Fin (j ω) → ℝ)
      (f : Fin (j ω) → Pol K), (∀ t, HasCoefficientBound v (Q.κ (S.n ω)) θ (y t + η) (f t)) →
      (∀ t, (f t).coeff.support ⊆ E) → HasCoefficientBound v (Q.κ (S.n ω)) θ (∑ t, y t + δ * j ω) (∏ t, f t) := by
  refine ⟨δ / 2, half_pos hδ, (S.base (Q.slight E.card (half_pos hδ))).mono ?_⟩
  refine fun ω h θ y f h1 h2 e => (HasCoefficientBound.prod (Q.nonneg _) h1 h2 e).mono ?_
  have : Q.κ (S.n ω) * E.card ≤ δ / 2 := le_trans
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by simp) (Q.one_le _)) (Q.nonneg _)) h
  simp only [Finset.sum_add_distrib, Fin.sum_const, nsmul_eq_mul]
  nlinarith [(j ω).cast_nonneg (α := ℝ)]

lemma HasComplexityLe.zero (h : ∀ n, T n = 0) : HasComplexityLe Q v τ ρ ρ' x T := by
  intro Ω S j hj
  have := (Built.one (S := S) (v := v) (τ := τ) (ρ := ρ) (ρ' := ρ') (fun _ => Unit) (fun _ => Unit)
    (.of_forall fun _ => ⟨⟨()⟩, ⟨()⟩⟩)).smul 0 (fun ω => x (S.n ω) * j ω) (fun ω => 0 ^ j ω)
    (.of_forall fun ω => by by_cases h : j ω = 0 <;> simp [h, HasLogSizeLe])
  refine this.pull (.of_forall fun ω => ⟨by simp, ⊤, ⊤, 0, 0, 0, 0, Matrix.ext fun _ _ => ?_⟩)
  by_cases h0 : j ω = 0 <;> simp [power, pull, h, h0, ← AddMonoidAlgebra.one_def]

open Classical in
lemma HasComplexityLe.trivial (G : ℕ → Type) [∀ n, Fintype (G n)] [∀ n, Nonempty (G n)] [Low Q G]
    [∀ n, Nonempty (A' n)] [∀ n, Nonempty (B' n)] (α : ∀ n, G n → A' n → A n → Pol K)
    (β : ∀ n, G n → B' n → B n → Prop) (E : Finset ℝ) (y : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hT : ∀ n i j, T n i j = ∑ g, if β n g i.2 j.2 then α n g i.1 j.1 else 0)
    (hE : ∀ n g i j, (α n g i j).coeff.support ⊆ E)
    (hα : ∀ δ > 0, ∀ᶠ n in Q.U, ∀ g i j, HasCoefficientBound v (Q.κ n) 1 (y + δ) (α n g i j)) :
    HasComplexityLe Q v τ ρ ρ' (fun n => τ * (log (card (A' n)) + log (card (B' n))) + ρ * log (card (G n)) +
      (y + δ)) T := by
  intro Ω S j hj
  let V ω : Finset (Pol K) := Finset.univ.image
    fun w : Fin (j ω) → G (S.n ω) × A' (S.n ω) × A (S.n ω) => ∏ t, α _ (w t).1 (w t).2.1 (w t).2.2
  let s ω := V ω ×ˢ sums E (j ω)
  have l := hj.over s
  have m (A : ℕ → Type) [∀ n, Fintype (A n)] [Low Q A] :=
    (S.over s).poly _ (h := Moderate.pi (S.over s) (fun p => j p.1) A)
  let Z ω (a : Pol K) : Arr (Fin (j ω) → A (S.n ω)) (Fin (j ω) → B (S.n ω)) (Fin (j ω) → A' (S.n ω))
      (Fin (j ω) → B' (S.n ω)) ℤ := .of fun i k => ∑ g : Fin (j ω) → G (S.n ω),
    (if ∏ t, α _ (g t) (i.1 t) (k.1 t) = a then 1 else 0) *
      if ∀ t, β _ (g t) (i.2 t) (k.2 t) then 1 else 0
  have hZ ω a : HasTwoPartyFactorization 1 (card (Fin (j ω) → G (S.n ω))) (Z ω a) :=
    .intro (fun g i k => if ∏ t, α _ (g t) (i t) (k t) = a then 1 else 0)
      (fun g i k => if ∀ t, β _ (g t) (i t) (k t) then 1 else 0) rfl
      (by intros; split_ifs <;> simp) (by intros; split_ifs <;> simp) fun _ _ => rfl
  have h1 := Built.of_net (S := S.over s) (v := v) (τ := τ) (ρ := ρ) (ρ' := ρ')
    (Z := fun p => Z p.1 p.2.1) ((((m A').mul (m B')).mul (m G)).mul (.const 1))
    (.of_forall fun p => Net.ladder_of_rung (hZ p.1 p.2.1) le_rfl Fintype.card_pos)
  have h2 := h1.smul (fun p => p.2.2) (fun p => p.2.2 + (y + δ) * j p.1) (fun p => p.2.1.coeff p.2.2) <| by
    obtain ⟨η, hη, h⟩ := hj.hasCoefficientBound_prod E v hδ
    rw [S.ev_over]
    filter_upwards [h, S.base (hα η hη)] with ω h h' u hu
    obtain ⟨w, -, hw⟩ := Finset.mem_image.1 (Finset.mem_product.1 hu).1
    rw [← hw]
    exact (h 1 (fun _ => y) _ (fun _ => h' _ _ _) (fun _ => hE _ _ _ _) _).mono (by simp; linarith)
  refine .sum s (h2.le (.of_forall fun p => by simp; linarith) fun _ => rfl)
    (.of_le hj (fun n => card (G n × A' n × A n) + card E) fun ω => ?_)
    fun ω i k => ?_
  · rw [Finset.card_product, pow_add]
    exact Nat.mul_le_mul (card_prods_le (fun w : G _ × A' _ × A _ => α _ w.1 w.2.1 w.2.2) _)
      (card_sums_le _ _)
  trans ∑ a ∈ V ω, a * (Z ω a i k : Pol K)
  · simp only [power, Z, Matrix.of_apply, hT, Fintype.prod_sum, Int.cast_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    have : ∏ t, α _ (g t) (i.1 t) (k.1 t) ∈ V ω :=
      Finset.mem_image.2 ⟨fun t => (g t, i.1 t, k.1 t), by simp, rfl⟩
    simp [Finset.prod_ite_zero, this]
  · rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun a ha => ?_
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 ha
    simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.sum_mul, Matrix.map_apply]
    rw [sum_single_coeff (support_prod fun _ => hE _ _ _ _)]

lemma HasComplexityLe.any [∀ n, Nonempty (A' n)] [∀ n, Nonempty (B' n)] [∀ n, Nonempty (B n)] (E : Finset ℝ)
    (y : ℝ) {δ : ℝ} (hδ : 0 < δ) (hE : ∀ n i j, (T n i j).coeff.support ⊆ E)
    (h : ∀ δ > 0, ∀ᶠ n in Q.U, ∀ i j, HasCoefficientBound v (Q.κ n) 1 (y + δ) (T n i j)) :
    HasComplexityLe Q v 0 0 0 (fun _ => y + δ) T := by
  classical
  refine (HasComplexityLe.trivial (fun n => B' n × B n) (fun n g i j => T n (i, g.1) (j, g.2))
    (fun _ g i j => g = (i, j)) E y hδ (fun n i j => ?_) (fun _ _ _ _ => hE _ _ _)
    fun δ hδ => (h δ hδ).mono fun _ h _ _ _ => h _ _).le (by simp) fun _ => rfl
  rw [Finset.sum_eq_single (i.2, j.2)] <;> simp +contextual

end GaussianFoundations.Cost
end
end

-- CostComplexityMeasures/ComplexityCalculus/RegisterMatrices.lean
section
noncomputable section
namespace GaussianFoundations.Cost
open Filter
open Fintype (card)
open Real (log exp)
open AddMonoidAlgebra (single)

abbrev Op (K X Y : Type) [Field K] := Arr X Y X Y (Pol K)

variable {K ι κ μ ν Y : Type} [Field K] [CharZero K] [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

def flat {X : Type} (m : Matrix ι κ (Op K X Y)) : Arr (κ × X) Y (ι × X) Y (Pol K) :=
  .of fun i j => m i.1.1 j.1.1 (i.1.2, i.2) (j.1.2, j.2)

variable [Fintype Y] [DecidableEq Y]

lemma flat_mul {X : Type} [Fintype X] (m : Matrix ι κ (Op K X Y)) (m' : Matrix κ μ (Op K X Y)) :
    flat (m * m') = flat m * flat m' :=
  Matrix.ext fun _ _ => by simp [flat, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]

def row {X : Type} [DecidableEq X] (a : ℝ) (σ : Op K X Y) : Matrix Unit Bool (Op K X Y) :=
  .of fun _ b => if b then (single a 1 : Pol K) • σ else 1

lemma joins_holder {τ τ' : ℝ} (h : 0 ≤ τ) (h' : 0 ≤ τ') (ρ : ℝ) : Joins τ ρ ρ τ' ρ ρ (τ + τ') ρ ρ := by
  intro w _ _ w' _ _ _ _ _ _
  rcases le_total w w' with h | h
  · exact min_le_of_left_le (by nlinarith)
  · exact min_le_of_right_le (by nlinarith)

variable {Q : Base} {v : AbsoluteValue K ℝ} {τ τ' ρ ρ' x y : ℝ} {X : ℕ → Type} [∀ n, Fintype (X n)]
  {m m₁ : ∀ n, Matrix ι κ (Op K (X n) Y)} {σ : ∀ n, Op K (X n) Y}

variable (Q v τ ρ ρ' x) in
def MLe (m : ∀ n, Matrix ι κ (Op K (X n) Y)) : Prop :=
  HasComplexityLe Q v τ ρ ρ' (fun n => τ * (log (card (X n)) + log (card Y)) + x) fun n => flat (m n)

variable (Q v τ ρ ρ' x) in
def OLe (σ : ∀ n, Op K (X n) Y) : Prop :=
  HasComplexityLe Q v τ ρ ρ' (fun n => τ * (log (card (X n)) + log (card Y)) + x) σ

lemma MLe.le (h : MLe Q v τ ρ ρ' x m) (hx : x ≤ y) (hm : ∀ n, m n = m₁ n) : MLe Q v τ ρ ρ' y m₁ :=
  HasComplexityLe.le h (by simpa) (by simp [hm])

lemma OLe.smul (h : OLe Q v τ ρ ρ' x σ) (a : ℝ) {c : K} (hc : v c = 1) :
    OLe Q v τ ρ ρ' (x - a) fun n => (single a c : Pol K) • σ n :=
  (HasComplexityLe.smul h a hc).le (fun _ => by linarith) fun _ => rfl

variable [Low Q X] [∀ n, DecidableEq (X n)]

lemma MLe.mul {m' : ∀ n, Matrix κ μ (Op K (X n) Y)} {τ₁ ρ₁ ρ₁' τ₂ ρ₂ ρ₂' : ℝ}
    (h : MLe Q v τ₁ ρ₁ ρ₁' x m) (h' : MLe Q v τ₂ ρ₂ ρ₂' y m') (hj : Joins τ₁ ρ₁ ρ₁' τ₂ ρ₂ ρ₂' τ ρ ρ')
    (hτ : τ = τ₁ + τ₂) : MLe Q v τ ρ ρ' (x + y) fun n => m n * m' n :=
  (HasComplexityLe.mul h h' hj hτ).le (fun _ => by rw [hτ]; linarith) fun _ => (flat_mul ..).symm

lemma MLe.holder {m' : ∀ n, Matrix κ μ (Op K (X n) Y)} (h : MLe Q v τ ρ ρ x m)
    (h' : MLe Q v τ' ρ ρ y m') (hτ : 0 ≤ τ := by positivity) (hτ' : 0 ≤ τ' := by positivity) :
    MLe Q v (τ + τ') ρ ρ (x + y) fun n => m n * m' n := h.mul h' (joins_holder hτ hτ' ρ) rfl

lemma MLe.add (h : MLe Q v τ ρ ρ' x m) (h' : MLe Q v τ ρ ρ' y m₁) (hτ : 0 < τ := by positivity)
    (hρ : 0 ≤ ρ + ρ' := by positivity) :
    MLe Q v τ ρ ρ' (τ * log (exp (x / τ) + exp (y / τ)) + (ρ + ρ') * log 2) fun n => m n + m₁ n := by
  have e (x : ℝ) : x ≤ τ * log (exp (x / τ)) := by rw [Real.log_exp]; field_simp; rfl
  exact (HasComplexityLe.add (h.le (e x) fun _ => rfl) (h'.le (e y) fun _ => rfl) (by positivity) (by positivity)
    hτ.le hρ).le (fun _ => by linarith) fun _ => rfl

open Classical in
protected lemma MLe.pull {m' : ∀ n, Matrix μ ν (Op K (X n) Y)} (h : MLe Q v τ ρ ρ' x m) (P' : μ → Prop)
    (P : ν → Prop) (f' : μ → ι) (f : ν → κ)
    (hm : ∀ n i j, m' n i j = if P' i ∧ P j then m n (f' i) (f j) else 0) : MLe Q v τ ρ ρ' x m' :=
  HasComplexityLe.pull h fun n => ⟨(P ·.1), (P' ·.1), .map f id, id, .map f' id, id, Matrix.ext fun _ _ => by
    simp only [flat, pull, hm, Matrix.of_apply]; split_ifs <;> rfl⟩

protected lemma OLe.single [DecidableEq ι] [DecidableEq κ] (h : OLe Q v τ ρ ρ' x σ) (i : ι) (j : κ) :
    MLe Q v τ ρ ρ' x fun n => Matrix.single i j (σ n) :=
  HasComplexityLe.pull h fun n => ⟨(j = ·.1), (i = ·.1), Prod.snd, id, Prod.snd, id, Matrix.ext fun _ _ => by
    simp only [flat, pull, Matrix.single, Matrix.of_apply]; split_ifs <;> rfl⟩

variable [∀ n, Nonempty (X n)] [Nonempty Y]

variable (Q v τ ρ ρ' X Y) in
lemma OLe.one : OLe Q v τ ρ ρ' 0 fun n => (1 : Op K (X n) Y) :=
  (HasComplexityLe.one X fun _ => Y).le (by simp) fun _ => rfl

protected lemma OLe.row (h : OLe Q v τ ρ ρ y σ) (hτ : 0 < τ) (hρ : 0 ≤ ρ) (a : ℝ) :
    MLe Q v τ ρ ρ (τ * exp ((y - a) / τ) + 2 * ρ) fun n => row a (σ n) := by
  refine (((h.smul a v.map_one).single () true).add ((OLe.one Y Q v τ ρ ρ X).single () false)).le ?_
    fun n => Matrix.ext (by simp [row, Matrix.single])
  have := Real.log_le_sub_one_of_pos (x := exp ((y - a) / τ) + 1) (by positivity)
  rw [zero_div, Real.exp_zero]
  nlinarith [Real.log_le_sub_one_of_pos two_pos]

lemma OLe.merge (h : OLe Q v τ ρ ρ y σ) (hτ : 0 < τ) (h1 : τ ≤ 1) (hρ : 0 ≤ ρ) (a : ℝ) :
    MLe Q v 1 ρ 0 (τ * exp ((y - a) / τ) + 2 * ρ) fun n => row a (σ n) := by
  have := ((OLe.one Y Q v (1 - τ) ρ ρ X).single () ()).holder (h.row hτ hρ a) (by linarith)
  rw [sub_add_cancel] at this
  refine HasComplexityLe.weaken this (fun δ hδ => by simp [hδ.le]) (.of_forall fun n => congrArg flat ?_) hρ
  exact Matrix.ext fun () _ => by simp

end GaussianFoundations.Cost
end
end

-- CostComplexityMeasures/ComplexityCalculus/TriangularBlocks.lean
section
noncomputable section
namespace GaussianFoundations.Cost
open Filter
open Fintype (card)
open Real (log exp)
open AddMonoidAlgebra (single)

lemma exists_code {k : ℕ} (w : Fin k → ℕ) : ∃ (enc : (Fin k → ℕ) → ℕ) (dec : ℕ → Fin k → ℕ),
    (∀ c, (∀ t, c t < w t) → enc c < ∏ t, w t ∧ dec (enc c) = c) ∧
    ∀ m < ∏ t, w t, (∀ t, dec m t < w t) ∧ enc (dec m) = m := by
  refine ⟨fun c => if h : ∀ t, c t < w t then finPiFinEquiv fun t => ⟨c t, h t⟩ else 0,
    fun m t => if h : m < ∏ t, w t then finPiFinEquiv.symm ⟨m, h⟩ t else 0, fun c h => ?_,
    fun m h => ?_⟩ <;> simp [h]

variable {K : Type} [Field K] [CharZero K] {Q : Base} {v : AbsoluteValue K ℝ}
  {τ ρ ρ' : ℝ} {x : ℕ → ℝ} {A B A' B' : ℕ → Type}
  [∀ n, Fintype (A n)] [∀ n, Fintype (B n)] [∀ n, Fintype (A' n)] [∀ n, Fintype (B' n)]
  [Low Q A] [Low Q B] [Low Q A'] [Low Q B'] {T T₁ : ∀ n, Arr (A n) (B n) (A' n) (B' n) (Pol K)}
  {C C' : ℕ → Type} [∀ n, Fintype (C n)] [∀ n, Fintype (C' n)] [Low Q C] [Low Q C']
  {T' : ∀ n, Arr (C n) (B n) (C' n) (B' n) (Pol K)} {L : Type} [Fintype L]

lemma HasComplexityLe.graded (h : HasComplexityLe Q v τ ρ ρ' x T) (w : L → ℕ) (d : ∀ n, A n → L) (d' : ∀ n, A' n → ℕ)
    (h0 : ∀ n i j, T n i j ≠ 0 → d' n i.1 ≤ w (d n j.1))
    (hT : ∀ n i j, T₁ n i j = if d' n i.1 = w (d n j.1) then T n i j else 0) :
    HasComplexityLe Q v τ ρ ρ' x T₁ := by
  intro Ω S j hj
  let s ω := Finset.univ.image fun a : Fin (j ω) → L => ∑ t, w (a t)
  have l := hj.over s
  have m (A : ℕ → Type) [Low Q A] := Moderate.pi (S.over s) (fun p => j p.1) A
  have := m A; have := m B; have := m A'; have := m B'
  refine .sum s (V := fun p => pull (fun a => ∑ t, w (d _ (a t)) = p.2)
    (fun a => ∑ t, d' _ (a t) = p.2) id id id id (power (j p.1) (T (S.n p.1))))
    ((h _ _ l).pull (.of_forall fun p => ⟨le_rfl, _, _, _, _, _, _, rfl⟩))
    (.of_le hj (fun _ => card L) fun _ => card_sums_le _ _) fun ω a b => ?_
  refine .trans ?_ (Finset.sum_eq_single_of_mem (s := s ω) (∑ t, w (d _ (b.1 t)))
    (Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩) fun u _ hu => by simp [pull, hu.symm]).symm
  simp only [power, pull, Matrix.of_apply, hT, Finset.prod_ite_zero, id, and_true]
  by_cases h1 : ∏ t, T _ (a.1 t, a.2 t) (b.1 t, b.2 t) = 0
  · simp [h1]
  · simp only [Finset.sum_eq_sum_iff_of_le fun t ht => h0 _ _ _ (Finset.prod_ne_zero_iff.1 h1 t ht)]
    congr

def prods (w : L → ℕ+) (k : ℕ) : Finset ℕ+ := Finset.univ.image fun a : Fin k → L => ∏ t, w (a t)

lemma moderate_prods {Ω : Type} {S : Scale Q Ω} {j : Ω → ℕ} (hj : Linear S j) (w : L → ℕ+) :
    Moderate (S.over fun ω => prods w (j ω)) fun p => Fin p.2 := by
  obtain ⟨M, hM⟩ := Finite.exists_le fun l => (w l : ℕ)
  have := hj.over fun ω => prods w (j ω)
  refine ⟨(Moderate.pi (S.over fun ω => prods w (j ω)) (fun p => j p.1) fun _ => Fin M).out.mono
    (S.ev_over.2 (.of_forall fun ω => Finset.forall_mem_image.2 fun a _ => ?_))⟩
  rw [Nat.abs_cast, Nat.cast_le]
  simpa using Finset.prod_le_pow_card .univ (fun t => (w (a t) : ℕ)) M fun _ _ => hM _

lemma HasComplexityLe.inflate (h : HasComplexityLe Q v 1 ρ ρ' x T) (w : L → ℕ+) (d : ∀ n, A n → L)
    (d' : ∀ n, A' n → L) (f : ∀ n, C n → A n) (f' : ∀ n, C' n → A' n) (c : ∀ n, C n → ℕ)
    (c' : ∀ n, C' n → ℕ) (h0 : ∀ n i j, T n i j ≠ 0 → d' n i.1 = d n j.1)
    (hc : ∀ n a, c n a < w (d n (f n a))) (hc' : ∀ n a, c' n a < w (d' n (f' n a)))
    (hT : ∀ n i j, T' n i j = if c' n i.1 = c n j.1 then
      single (log (w (d n (f n j.1)) : ℕ)) 1 * T n (f' n i.1, i.2) (f n j.1, j.2) else 0) :
    HasComplexityLe Q v 1 ρ ρ' x T' := by
  intro Ω S j hj
  choose enc dec h1 _ using @exists_code
  let s ω := prods w (j ω)
  have l := hj.over s
  have m (A : ℕ → Type) [Low Q A] := Moderate.pi (S.over s) (fun p => j p.1) A
  have := m A; have := m B; have := m A'; have := m B'; have := m C; have := m C'
  have : Moderate (S.over s) fun p => Fin p.2 := moderate_prods hj w
  have key := ((h _ _ l).tens (.one (fun p => Fin p.2) (fun _ => Unit)
    (.of_forall fun _ => ⟨inferInstance, inferInstance⟩))).smul (fun p => log (p.2 : ℕ)) 0 1
    (by simp [HasLogSizeLe])
  refine .sum s (key.pull (.of_forall fun p => ⟨by simp,
      fun a => ∏ t, w (d _ (f _ (a t))) = p.2, ⊤,
      fun a => (f _ ∘ a, Fin.ofNat _ (enc (fun t => w (d _ (f _ (a t)))) (c _ ∘ a))), (·, ()),
      fun a => (f' _ ∘ a, Fin.ofNat _ (enc (fun t => w (d' _ (f' _ (a t)))) (c' _ ∘ a))), (·, ()),
      rfl⟩)) (.of_le hj (fun _ => card L) fun _ => card_prods_le _ _) fun ω a b => ?_
  refine .trans ?_ (Finset.sum_eq_single_of_mem (s := s ω) (∏ t, w (d _ (f _ (b.1 t))))
    (Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩) fun u _ hu => by simp [pull, hu.symm]).symm
  simp only [power, pull, tens, Matrix.of_apply, hT, Finset.prod_ite_zero, Finset.prod_mul_distrib,
    Matrix.smul_apply, Function.comp_apply]
  by_cases h2 : ∏ t, T _ (f' _ (a.1 t), a.2 t) (f _ (b.1 t), b.2 t) = 0
  · simp [h2]
  have e t : d' _ (f' _ (a.1 t)) = d _ (f _ (b.1 t)) :=
    h0 _ _ _ (Finset.prod_ne_zero_iff.1 h2 t (by simp))
  obtain ⟨a1, a2⟩ := h1 (fun t => w (d _ (f _ (b.1 t)))) (c' _ ∘ a.1) fun t => e t ▸ hc' _ _
  obtain ⟨b1, b2⟩ := h1 (fun t => w (d _ (f _ (b.1 t)))) (c _ ∘ b.1) fun t => hc _ _
  have e' : enc (fun t => w (d _ (f _ (b.1 t)))) (c' _ ∘ a.1) =
      enc (fun t => w (d _ (f _ (b.1 t)))) (c _ ∘ b.1) ↔ ∀ t, c' _ (a.1 t) = c _ (b.1 t) :=
    ⟨fun h => congrFun (a2.symm.trans (h ▸ b2)), fun h => congrArg _ (funext h)⟩
  simp [Matrix.one_apply, e, Fin.ext_iff, Nat.mod_eq_of_lt a1, Nat.mod_eq_of_lt b1, e', Real.log_prod]

lemma HasComplexityLe.deflate (h : HasComplexityLe Q v 1 ρ ρ' x T') (w : L → ℕ+) (d : ∀ n, A n → L)
    (d' : ∀ n, A' n → L) (f : ∀ n, A n → ℕ → C n) (f' : ∀ n, A' n → ℕ → C' n)
    (h0 : ∀ n i j, T n i j ≠ 0 → d' n i.1 = d n j.1)
    (hT : ∀ n i j (c' c : ℕ), c' < w (d' n i.1) → c < w (d n j.1) →
      T' n (f' n i.1 c', i.2) (f n j.1 c, j.2) =
        if c' = c then single (log (w (d n j.1) : ℕ)) 1 * T n i j else 0) : HasComplexityLe Q v 1 ρ ρ' x T := by
  intro Ω S j hj
  choose enc dec _ h1 using @exists_code
  let s ω := prods w (j ω)
  have l := hj.over s
  have m (A : ℕ → Type) [Low Q A] := Moderate.pi (S.over s) (fun p => j p.1) A
  have := m A; have := m B; have := m A'; have := m B'; have := m C; have := m C'
  have : Moderate (S.over s) fun p => Fin p.2 := moderate_prods hj w
  have key := (h _ _ l).smul (fun p => -log (p.2 : ℕ)) 0 1 (by simp [HasLogSizeLe])
  refine .sum s (V := fun p => pull (fun a => ∏ t, w (d _ (a t)) = p.2)
    (fun a => ∏ t, w (d' _ (a t)) = p.2) id id id id (power (j p.1) (T (S.n p.1))))
    (.cancel (C := fun p => Fin p.2) (D := fun _ => Unit) (key.pull (.of_forall fun p => ⟨by simp, ?_⟩))
      (.of_forall fun _ => ⟨inferInstance, inferInstance⟩))
    (.of_le hj (fun _ => card L) fun _ => card_prods_le _ _) fun ω a b => ?_
  · refine ⟨fun a => ∏ t, w (d _ (a.1 t)) = p.2, fun a => ∏ t, w (d' _ (a.1 t)) = p.2,
      fun a t => f _ (a.1 t) (dec (fun t => w (d _ (a.1 t))) a.2 t), Prod.fst,
      fun a t => f' _ (a.1 t) (dec (fun t => w (d' _ (a.1 t))) a.2 t), Prod.fst, Matrix.ext ?_⟩
    rintro ⟨⟨a, m⟩, b, _⟩ ⟨⟨a', m'⟩, b', _⟩
    simp only [pull, tens, Matrix.of_apply]
    split_ifs with h2
    swap; · simp
    obtain ⟨a1, a2⟩ := h1 (fun t => w (d' _ (a t))) m (m.2.trans_eq (by simp [← h2.1]))
    obtain ⟨b1, b2⟩ := h1 (fun t => w (d _ (a' t))) m' (m'.2.trans_eq (by simp [← h2.2]))
    have hT t := hT _ (a t, b t) (a' t, b' t) _ _ (a1 t) (b1 t)
    simp only [power, Matrix.smul_apply, Matrix.of_apply, hT, Finset.prod_ite_zero,
      Finset.prod_mul_distrib, id]
    by_cases h3 : ∏ t, T _ (a t, b t) (a' t, b' t) = 0
    · simp [h3]
    have e t : d' _ (a t) = d _ (a' t) := h0 _ _ _ (Finset.prod_ne_zero_iff.1 h3 t (by simp))
    simp only [e] at a2 ⊢
    have e' : (∀ t, dec (fun t => w (d _ (a' t))) m t = dec (fun t => w (d _ (a' t))) m' t) ↔ m = m' :=
      ⟨fun h => Fin.ext (by rw [← a2, funext h, b2]), by simp +contextual⟩
    simp [Matrix.one_apply, e', ← mul_assoc, Real.log_prod, ← AddMonoidAlgebra.one_def,
      show log (p.2 : ℕ) = ∑ t, log (w (d _ (a' t)) : ℕ) by simp [← h2.2, Real.log_prod]]
  refine .trans ?_ (Finset.sum_eq_single_of_mem (s := s ω) (∏ t, w (d _ (b.1 t)))
    (Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩) fun u _ hu => by simp [pull, hu.symm]).symm
  by_cases h3 : ∏ t, T _ (a.1 t, a.2 t) (b.1 t, b.2 t) = 0
  · simp [pull, power, h3]
  have e t : d' _ (a.1 t) = d _ (b.1 t) := h0 _ _ _ (Finset.prod_ne_zero_iff.1 h3 t (by simp))
  simp [pull, e]

end GaussianFoundations.Cost
end
end

-- CostComplexityMeasures/ComplexityCalculus/FunnelDirectSums.lean
section
noncomputable section
namespace GaussianFoundations.Cost
open Filter
open Fintype (card)
open Real (log exp)
open AddMonoidAlgebra (single)
open Matrix (fromBlocks blockDiagonal)

lemma joins_left (ρ : ℝ) : Joins 0 0 0 1 ρ 0 1 ρ 0 :=
  fun _ _ _ _ _ _ _ _ _ _ => min_le_of_right_le (by linarith)

lemma joins_right (ρ : ℝ) : Joins 1 ρ 0 0 ρ ρ 1 ρ 0 :=
  fun _ _ _ _ _ _ _ _ _ _ => min_le_of_left_le (by linarith)

section
variable {K : Type} [Field K] [CharZero K] {Q : Base} {v : AbsoluteValue K ℝ}
  {τ ρ ρ' : ℝ} {x : ℕ → ℝ} {A B A' B' : ℕ → Type}
  [∀ n, Fintype (A n)] [∀ n, Fintype (B n)] [∀ n, Fintype (A' n)] [∀ n, Fintype (B' n)]
  [Low Q A] [Low Q B] [Low Q A'] [Low Q B'] {T T₁ : ∀ n, Arr (A n) (B n) (A' n) (B' n) (Pol K)}
  {C D C' D' : ℕ → Type} [∀ n, Fintype (C n)] [∀ n, Fintype (D n)] [∀ n, Fintype (C' n)]
  [∀ n, Fintype (D' n)] [Low Q C] [Low Q D] [Low Q C'] [Low Q D'] [∀ n, Nonempty (C' n)]
  [∀ n, Nonempty (D' n)] [∀ n, Nonempty (A n)] [∀ n, Nonempty (B n)] [∀ n, Nonempty (B' n)]

lemma HasComplexityLe.sort {G : Type} [Fintype G] [Nonempty G] {T' : ∀ n, Arr (C n) (D n) (C' n) (D' n) (Pol K)}
    (h : HasComplexityLe Q v 1 ρ 0 x T) {δ : ℝ} (hδ : 0 < δ) (F : ∀ n, C' n × D' n → A' n × B' n) (c : ∀ n, C n → G)
    (f : ∀ n, C n → A n) (g : ∀ n, G → D n → B n)
    (hT : ∀ n i j, T' n i j = T n (F n i) (f n j.1, g n (c n j.1) j.2)) :
    HasComplexityLe Q v 1 ρ 0 (fun n => x n + ρ * log (card G) + δ) T' := by
  classical
  have s (p : Prop) [Decidable p] : (if p then 1 else 0 : Pol K).coeff.support ⊆ {0} := by
    split_ifs <;> simp [AddMonoidAlgebra.one_def]
  have b (p : Prop) [Decidable p] {κ δ : ℝ} (hδ : 0 < δ) : HasCoefficientBound v κ 1 (0 + δ) (if p then 1 else 0) :=
    fun e => by split_ifs <;> by_cases h : e = 0 <;> simp [AddMonoidAlgebra.one_def, HasLogSizeLe, h, hδ.le]
  have L := HasComplexityLe.any (Q := Q) (v := v) (T := fun n => .of fun i j => if j = F n i then 1 else 0) {0} 0
    (half_pos hδ) (fun _ _ _ => s _) fun _ h => .of_forall fun _ _ _ => b _ h
  have R := HasComplexityLe.trivial (Q := Q) (v := v) (τ := 0) (ρ := ρ) (ρ' := ρ)
    (T := fun n => .of fun i (j : C n × D n) => if i = (f n j.1, g n (c n j.1) j.2) then 1 else 0)
    (fun _ => G) (fun n u i j => if u = c n j ∧ i = f n j then 1 else 0) (fun n u i j => i = g n u j)
    {0} 0 (half_pos hδ) (fun n i j => by
      rw [Finset.sum_eq_single (c n j.1)] <;> simp +contextual [Prod.ext_iff, ← ite_and, and_comm])
    (fun _ _ _ _ => s _) fun _ h => .of_forall fun _ _ _ _ => b _ h
  exact (L.mul (h.mul R (joins_right ρ) (by simp)) (joins_left ρ) (by simp)).le (fun _ => by linarith)
    fun n => Matrix.ext fun i j => by simp [Matrix.mul_apply, hT]

end

variable {K ι κ μ ν Y : Type} [Field K] [CharZero K] [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]
  [Fintype Y] [DecidableEq Y] [Nonempty Y] {Q : Base} {v : AbsoluteValue K ℝ} {τ ρ ρ' x y : ℝ}
  {X : ℕ → Type} [∀ n, Fintype (X n)] [Low Q X] [∀ n, DecidableEq (X n)] [∀ n, Nonempty (X n)]
  {a : ∀ n, Matrix ι κ (Op K (X n) Y)} {z : ∀ n, Matrix μ ν (Op K (X n) Y)}

lemma MLe.part (h : MLe Q v τ ρ ρ' x a) (f' : μ → Option ι) (f : ν → Option κ) :
    MLe Q v τ ρ ρ' x fun n => .of fun i j => (f' i).elim 0 fun i => (f j).elim 0 (a n i) := by
  rcases isEmpty_or_nonempty (ι × κ) with e | ⟨⟨i₀, j₀⟩⟩
  · refine HasComplexityLe.zero fun n => Matrix.ext fun i j => ?_
    simp only [flat, Matrix.of_apply]
    rcases f' i.1.1 with _ | i <;> rcases f j.1.1 with _ | j <;> first | rfl | exact e.elim (i, j)
  · refine h.pull (fun i => (f' i).isSome) (fun j => (f j).isSome) (fun i => (f' i).getD i₀)
      (fun j => (f j).getD j₀) fun n i j => ?_
    rcases h : f' i with _ | i <;> rcases h' : f j with _ | j <;> simp [h, h']

lemma MLe.tri {b : ∀ n, Matrix ι ν (Op K (X n) Y)}
    (h : MLe Q v τ ρ ρ' x fun n => fromBlocks (a n) (b n) 0 (z n)) :
    MLe Q v τ ρ ρ' x fun n => fromBlocks (a n) 0 0 (z n) := by
  refine HasComplexityLe.graded h (Sum.elim 0 1) (fun _ => Prod.fst) (fun _ i => Sum.elim 0 1 i.1) ?_ ?_ <;>
    rintro n ⟨⟨i | i, _⟩, _⟩ ⟨⟨j | j, _⟩, _⟩ <;> simp [flat]

lemma MLe.copies {r : ℕ} (hr : 0 < r) :
    (MLe Q v 1 ρ ρ' x fun n =>
      fromBlocks (blockDiagonal fun _ : Fin r => (single (log r) 1 : Pol K) • a n) 0 0 (z n)) ↔
    MLe Q v 1 ρ ρ' x fun n => fromBlocks (a n) 0 0 (z n) := by
  lift r to ℕ+ using hr
  constructor <;> intro h
  · refine HasComplexityLe.deflate h (fun b : Bool => if b then r else 1) (fun _ i => i.1.isLeft)
      (fun _ i => i.1.isLeft) (fun _ i c => (i.1.map (·, Fin.ofNat r c) id, i.2))
      (fun _ i c => (i.1.map (·, Fin.ofNat r c) id, i.2)) ?_ ?_ <;>
    rintro n ⟨⟨i | i, _⟩, _⟩ ⟨⟨j | j, _⟩, _⟩ <;> simp +contextual [flat, ← AddMonoidAlgebra.one_def]
    intro c' c h' h
    by_cases e : c' = c <;> simp [Matrix.blockDiagonal_apply, Fin.ext_iff, Nat.mod_eq_of_lt, h, h', e]
  · refine HasComplexityLe.inflate h (fun b : Bool => if b then r else 1) (fun _ i => i.1.isLeft)
      (fun _ i => i.1.isLeft) (fun _ i => (i.1.map Prod.fst id, i.2))
      (fun _ i => (i.1.map Prod.fst id, i.2)) (fun _ i => i.1.elim (·.2) 0) (fun _ i => i.1.elim (·.2) 0)
      ?_ ?_ ?_ ?_
    · rintro n ⟨⟨i | i, _⟩, _⟩ ⟨⟨j | j, _⟩, _⟩ <;> simp [flat]
    · rintro n ⟨i | i, _⟩ <;> simp
    · rintro n ⟨i | i, _⟩ <;> simp
    · rintro n ⟨⟨i | i, _⟩, _⟩ ⟨⟨j | j, _⟩, _⟩ <;> simp [flat, ← AddMonoidAlgebra.one_def]
      by_cases e : i.2 = j.2 <;> simp [Matrix.blockDiagonal_apply, Fin.val_inj, e]

lemma MLe.unit [Nonempty μ] (h : MLe Q v 1 ρ 0 x fun n => fromBlocks (1 : Matrix Unit Unit _) 0 0 (z n))
    (h' : MLe Q v 1 ρ 0 y z) {k r : ℕ} (hr : 0 < r) (hk : r ≤ k) {w : ℝ}
    (hw : k * x + ρ * log (k.choose r) < r * w + log (k.choose r)) : MLe Q v 1 ρ 0 w z := by
  let G := {P : Finset (Fin k) // P.card = r}
  have cG : card G = k.choose r := by simp [G]
  have c0 := Nat.choose_pos hk
  have : Nonempty G := Fintype.card_pos_iff.1 (cG ▸ c0)
  have (P : G) : ∃ e : Fin k ≃ Fin r ⊕ Fin (k - r), ∀ t, t ∈ P.1 ↔ (e t).isLeft :=
    ⟨(Equiv.sumCompl (· ∈ P.1)).symm.trans (.sumCongr (P.1.equivFinOfCardEq P.2)
      (Fintype.equivFinOfCardEq (by simp [P.2]))), fun t => by
        by_cases h : t ∈ P.1 <;> simp [h, Equiv.sumCompl]⟩
  choose e he using this
  let f {ι X : Type} (a : (Fin r → ι × X) × G × (Fin (k - r) → X)) (t : Fin k) : (Unit ⊕ ι) × X :=
    (e a.2.1 t).elim (fun u => (.inr (a.1 u).1, (a.1 u).2)) fun u => (.inl (), a.2.2 u)
  let g (P : G) (b : (Fin r → Y) × (Fin (k - r) → Y)) (t : Fin k) : Y := (e P t).elim b.1 b.2
  refine HasComplexityLe.le_of_le_power (HasComplexityLe.cancel (C := fun n => G × (Fin (k - r) → X n)) (D := fun _ => Fin (k - r) → Y)
    ((HasComplexityLe.power h k).sort (sub_pos.2 hw) (fun _ i => (f i.1, g i.1.2.1 i.2)) (fun _ a => a.2.1)
      (fun _ => f) (fun _ => g) ?_) fun n => ?_) hr h'
  · rintro n ⟨⟨a, P, b⟩, c, d⟩ ⟨⟨a', P', b'⟩, c', d'⟩
    by_cases hP : P = P'
    · subst hP
      simp only [tens, power, Matrix.of_apply, ← (e P).symm.prod_comp]
      simp [f, g, flat, Matrix.one_apply, Finset.prod_ite_zero, funext_iff, forall_and]
    · obtain ⟨t, ht⟩ := not_forall.1 (mt (fun h => Subtype.ext (Finset.ext h)) hP)
      rw [he, he] at ht
      simp only [tens, power, Matrix.of_apply]
      rw [Finset.prod_eq_zero (Finset.mem_univ t)]
      · simp [hP]
      · simp only [f]; revert ht
        rcases e P t with u | u <;> rcases e P' t with u' | u' <;> simp [flat]
  · simp [cG, Real.log_mul, c0.ne', Nat.cast_sub hk]; linarith

lemma exists_lift {X₀ Y₀ D : Type} {C : ℕ → Type} [Fintype X₀] [Fintype Y₀] [Fintype D]
    [∀ n, Fintype (C n)] [DecidableEq X₀] [DecidableEq Y₀] [DecidableEq D] [∀ n, DecidableEq (C n)]
    [Nonempty X₀] [Nonempty Y₀] [Nonempty D] [∀ n, Nonempty (C n)] (Q : Base) [Low Q C] [Low Q X]
    (v : AbsoluteValue K ℝ) (e : ∀ n, X n ≃ X₀ × C n) (e' : Y ≃ Y₀ × D) :
    ∃ L : ∀ n, Op K X₀ Y₀ →ₗ[Pol K] Op K (X n) Y, (∀ n, L n 1 = 1) ∧
      (∀ n T i j, L n T i j = if (e n i.1).2 = (e n j.1).2 ∧ (e' i.2).2 = (e' j.2).2 then
        T ((e n i.1).1, (e' i.2).1) ((e n j.1).1, (e' j.2).1) else 0) ∧
      ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {ρ x : ℝ} (m : Matrix ι κ (Op K X₀ Y₀)),
        (MLe Q v 1 ρ 0 x fun n => m.map (L n)) ↔ MLe Q v 1 ρ 0 x fun _ => m := by
  refine ⟨fun n => ⟨⟨fun T => .of fun i j => if (e n i.1).2 = (e n j.1).2 ∧ (e' i.2).2 = (e' j.2).2 then
    T ((e n i.1).1, (e' i.2).1) ((e n j.1).1, (e' j.2).1) else 0,
    fun _ _ => Matrix.ext fun _ _ => by simp [ite_add_ite]⟩, fun _ _ => Matrix.ext fun _ _ => by simp⟩,
    fun n => Matrix.ext fun i j => ?_, fun _ _ _ _ => rfl, fun m => ⟨fun h => ?_, fun h => ?_⟩⟩
  · simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Matrix.one_apply, ← ite_and,
      Prod.ext_iff, ← (e n).injective.eq_iff (a := i.1), ← e'.injective.eq_iff (a := i.2)]
    exact if_congr (by tauto) rfl rfl
  · refine HasComplexityLe.cancel (C := C) (D := fun _ => D) (HasComplexityLe.pull h fun n => ⟨⊤, ⊤,
      fun a => (a.1.1, (e n).symm (a.1.2, a.2)), e'.symm, fun a => (a.1.1, (e n).symm (a.1.2, a.2)),
      e'.symm, by simp [tens, pull, flat, Matrix.one_apply]⟩) fun n => ?_
    simp [Fintype.card_congr (e n), Fintype.card_congr e', Real.log_mul]; linarith
  · refine HasComplexityLe.le ((HasComplexityLe.tens h (HasComplexityLe.one C fun _ => D)).pull fun n => ⟨⊤, ⊤,
      fun a => ((a.1, (e n a.2).1), (e n a.2).2), e', fun a => ((a.1, (e n a.2).1), (e n a.2).2), e', ?_⟩)
      (fun n => ?_) fun _ => rfl
    · simp [tens, pull, flat, Matrix.one_apply]
    · simp [Fintype.card_congr (e n), Fintype.card_congr e', Real.log_mul]; linarith

end GaussianFoundations.Cost
end
end

-- CostComplexityMeasures/ComplexityCalculus/ProductFormula.lean
section
noncomputable section
namespace GaussianFoundations.Cost
open Filter
open Fintype (card)
open Real (log exp)
open AddMonoidAlgebra (single)

variable {K : Type} [Field K] [CharZero K] {Q : Base} {v : AbsoluteValue K ℝ}
  {τ ρ ρ' : ℝ} {x : ℕ → ℝ} {A B A' B' : ℕ → Type}
  [∀ n, Fintype (A n)] [∀ n, Fintype (B n)] [∀ n, Fintype (A' n)] [∀ n, Fintype (B' n)]
  [Low Q A] [Low Q B] [Low Q A'] [Low Q B'] {T T₁ : ∀ n, Arr (A n) (B n) (A' n) (B' n) (Pol K)}
  {P : Type} [Fintype P] {V : P → AbsoluteValue K ℝ} {O : Subring K}

lemma zero_apply {a : K} (h : a ≠ 0) : zero K a = 1 := by simp [zero, h]

lemma sz_zero {κ r : ℝ} (h : 0 ≤ r) (a : K) : HasLogSizeLe (zero K) κ r a := fun h0 => by simpa [zero_apply h0]

lemma HasBoundedExpansion.product {A B A' B' : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    {T : Arr A B A' B' (Pol K)} {κ H d b c X : ℝ} {x : P → ℝ} (hO : ∀ a ∈ O, a ≠ 0 → 1 ≤ ∏ p, V p a)
    (h : ∀ p, HasBoundedExpansion (V p) κ H d (fun y => Net τ ρ ρ' b (x p + y)) T) (hκ : 0 ≤ κ)
    (hc : card ((A' × B') × A × B) ≤ exp c) (hX : ∑ p, (x p - X + κ * (H + c + d)) < 0) (e : ℝ)
    (hT : ∀ i j, (T i j).coeff e ∈ O) : ∃ F, Near (exp H) F (T.map (·.coeff e)) ∧
      F.card ≤ card P * (exp d * exp d) ∧ ∀ f ∈ F, Net τ ρ ρ' b (X + e) f := by
  classical
  choose I _ E S hI hS r F h1 h2 h3 h4 using h
  refine ⟨(Finset.univ.biUnion fun p => Finset.univ.biUnion (F p)).filter (Net τ ρ ρ' b (X + e)),
    fun ℓ hℓ hF => ?_, ?_, fun f hf => (Finset.mem_filter.1 hf).2⟩
  swap
  · refine (Nat.cast_le.2 ((Finset.card_filter_le _ _).trans (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le)))).trans ?_
    push_cast
    refine (Finset.sum_le_sum (g := fun _ => exp d * exp d) fun p _ => ?_).trans (by simp)
    exact (Finset.sum_le_sum fun i _ => h3 p i).trans (by simp; gcongr; exact hI p)
  by_contra h0
  have small (p) : HasLogSizeLe (V p) κ (x p - X + κ * (H + c + d)) (pair ℓ (T.map (·.coeff e))) := by
    have : pair ℓ (T.map (·.coeff e)) = ∑ i, if E p i = e then pair ℓ (S p i) else 0 := by
      simp only [pair, Matrix.map_apply, hS p, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
        Finset.mul_sum, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      simp only [Finset.sum_comm (t := (.univ : Finset (I p)))]
      simp
    rw [this]
    refine (HasLogSizeLe.sum (r := κ * H + (x p - X) + κ * c) (fun i _ => ?_) hκ (hI p)).mono (by linarith)
    split_ifs with he
    swap; · simp
    by_cases hr : r p i ≤ x p - X
    · rw [pair, ← Fintype.sum_prod_type']
      exact .sum (fun _ _ => (HasLogSizeLe.int hκ (hℓ _ _)).mul ((h1 _ _ _ _).mono hr)) hκ hc
    · rw [h2 p i ℓ hℓ fun f hf => hF f (Finset.mem_filter.2
        ⟨by simpa using ⟨p, i, hf⟩, (h4 p i f hf).mono le_rfl (by linarith)⟩)]
      simp
  have := Real.log_nonneg (hO (pair ℓ (T.map (·.coeff e))) (sum_mem fun _ _ => sum_mem fun _ _ =>
    mul_mem (intCast_mem _ _) (hT _ _)) h0)
  rw [Real.log_prod fun p _ => (V p).ne_zero h0] at this
  have h5 := Finset.sum_le_sum (s := .univ) fun p _ => small p h0
  rw [← Finset.mul_sum] at h5
  linarith [mul_nonneg hκ this]

section
variable {Ω : Type} {S : Scale Q Ω} {A B A' B' : Ω → Type} [∀ ω, Fintype (A ω)] [∀ ω, Fintype (B ω)]
  [∀ ω, Fintype (A' ω)] [∀ ω, Fintype (B' ω)] {T : ∀ ω, Arr (A ω) (B ω) (A' ω) (B' ω) (Pol K)}
  {x r : Ω → ℝ}

variable (S τ ρ ρ' x T) in
def Each : Prop := ∀ᶠ E in atTop, ∃ c, ∀ C : ℝ, ∀ δ > (0 : ℝ), ∀ᶠ ω in S.F, ∀ e, ∃ F,
  Near (exp (C * S.sz ω)) F ((spare (S.sp E ω) (T ω)).map (·.coeff e)) ∧ F.card ≤ exp (δ * S.k ω) ∧
    ∀ f ∈ F, Net τ ρ ρ' (exp (c * S.sz ω)) (x ω + 2 * τ * log (S.sp E ω) + δ * S.k ω + e) f

lemma spare_ind {A B A' B' R : Type} [CommRing R] {T : Arr A B A' B' R} {n : ℕ} (p : R → Prop)
    (h0 : p 0) (h : ∀ i j, p (T i j)) (i j) : p (spare n T i j) := by
  simp only [spare, tens, Matrix.of_apply, Matrix.one_apply]; split_ifs <;> simp [h0, h]

lemma Each.built (h : Each τ ρ ρ' S T x) {s : Ω → Finset ℝ} (hs : IsSubexponential S fun ω => (s ω).card)
    (hT : ∀ ω i j, (T ω i j).coeff.support ⊆ s ω)
    (hr : ∀ᶠ ω in S.F, ∀ i j e, HasLogSizeLe v (Q.κ (S.n ω)) (r ω) ((T ω i j).coeff e)) :
    Built S v τ ρ ρ' (fun ω => x ω + r ω) T := by
  filter_upwards [h] with E ⟨c, h⟩
  refine ⟨_, .exp c, fun C δ hδ => ?_⟩
  filter_upwards [h C δ hδ, hs δ hδ, hr] with ω h hs hr
  refine ⟨s ω, inferInstance, (↑), fun e => (spare (S.sp E ω) (T ω)).map (·.coeff e), by simpa,
    spare_ind (fun a : Pol K => a = ∑ e : s ω, single e.1 (a.coeff e)) (by simp)
      fun i j => (sum_single_coeff (hT ω i j)).symm.trans (Finset.sum_coe_sort _ _).symm, fun e => ?_⟩
  obtain ⟨F, h1, h2, h3⟩ := h e
  exact ⟨r ω, F, spare_ind (fun a : Pol K => HasLogSizeLe v _ _ (a.coeff e)) (by simp) fun _ _ => hr _ _ _,
    h1, h2, fun f hf => (h3 f hf).mono le_rfl (by linarith)⟩

variable [Moderate S A] [Moderate S B] [Moderate S A'] [Moderate S B']

lemma Built.each [Nonempty P] {y : P → Ω → ℝ} (hO : ∀ a ∈ O, a ≠ 0 → 1 ≤ ∏ p, V p a)
    (h : ∀ p, Built S (V p) τ ρ ρ' (y p) T) (hx : ∀ ω, ∑ p, y p ω ≤ card P * x ω)
    (hT : ∀ᶠ ω in S.F, ∀ i j e, (T ω i j).coeff e ∈ O) : Each τ ρ ρ' S T x := by
  filter_upwards [eventually_all.2 h] with E h
  choose b hb h using h
  obtain ⟨c, c1, c2⟩ := ((eventually_all.2 fun p => (hb p).ev).and (S.poly fun ω =>
    ((A' ω × Fin (S.sp E ω)) × B' ω × Fin (S.sp E ω)) × (A ω × Fin (S.sp E ω)) × B ω ×
      Fin (S.sp E ω)).ev).exists
  refine ⟨c, fun C δ hδ => ?_⟩
  have h4 : 0 < δ / 4 := by positivity
  filter_upwards [eventually_all.2 fun p => h p C _ h4, eventually_all.2 c1, c2, hT,
    S.slight (C + c + δ / 4) h4, S.large (fun _ => card P) h4] with ω h c1 c2 hT hs hk e
  have hP : (0 : ℝ) < card P := by positivity
  have hκ := Q.nonneg (S.n ω)
  obtain ⟨F, h1, h2, h3⟩ := HasBoundedExpansion.product (X := x ω + 2 * τ * log (S.sp E ω) + δ * S.k ω) hO
    (fun p => (h p).mono le_rfl le_rfl fun _ _ h => h.mono (c1 p) le_rfl) hκ c2 (by
      have : Q.κ (S.n ω) * (δ / 4 * S.k ω) ≤ Q.κ (S.n ω) * (δ / 4 * S.sz ω) := by
        gcongr; exact S.le_sz ω
      have := mul_pos hP (show 0 < 3 * (δ / 4 * S.k ω) -
        Q.κ (S.n ω) * (C * S.sz ω + c * S.sz ω + δ / 4 * S.k ω) by linarith)
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.card_univ]
      linarith [hx ω]) e (spare_ind (fun a : Pol K => a.coeff e ∈ O) (by simp) fun _ _ => hT _ _ _)
  refine ⟨F, h1, h2.trans ?_, h3⟩
  calc _ ≤ exp (δ / 4 * S.k ω) * (exp (δ / 4 * S.k ω) * exp (δ / 4 * S.k ω)) := by
        gcongr; linarith [Real.add_one_le_exp (δ / 4 * S.k ω)]
    _ ≤ _ := by simp only [← Real.exp_add, Real.exp_le_exp]; linarith

lemma Built.each_zero (h : Built S (zero K) τ ρ ρ' x T) : Each τ ρ ρ' S T x :=
  Built.each (P := Unit) (O := ⊤) (fun a _ h => by simp [zero_apply h]) (fun _ => h) (by simp) (by simp)

end

def Pol.over (O : Subring K) : Subring (Pol K) :=
  { carrier := {a | ∀ e, a.coeff e ∈ O}
    zero_mem' := by simp
    one_mem' e := by by_cases h : e = 0 <;> simp [AddMonoidAlgebra.one_def, h], add_mem' h h' e := by simpa using add_mem (h e) (h' e)
    neg_mem' h e := by simpa using h e
    mul_mem' h h' e := by
      rw [AddMonoidAlgebra.coeff_mul_apply_left]; exact sum_mem fun _ _ => mul_mem (h _) (h' _) }

theorem HasComplexityLe.product [Nonempty P] {y : P → ℕ → ℝ} {E : Finset ℝ} (hO : ∀ a ∈ O, a ≠ 0 → 1 ≤ ∏ p, V p a)
    (h : ∀ p, HasComplexityLe Q (V p) τ ρ ρ' (y p) T) (hx : ∀ n, ∑ p, y p n ≤ card P * x n)
    (hT : ∀ᶠ n in Q.U, ∀ i j, T n i j ∈ Pol.over O) (hE : ∀ n i j, (T n i j).coeff.support ⊆ E)
    {Q' : Base} (hU : Q'.U = Q.U) (hΛ : Q'.Λ = Q.Λ) : HasComplexityLe Q' (Cost.zero K) τ ρ ρ' x T := by
  obtain ⟨U, Λ, κ, _, _, _⟩ := Q'
  subst hU hΛ
  intro Ω S' j hj'
  let S : Scale Q Ω := ⟨S'.F, S'.n, S'.k, S'.ev⟩
  have hj : Linear S j := ⟨hj'.out⟩
  have := Built.each (x := fun ω => x (S.n ω) * j ω) hO (fun p => h p S j hj)
    (fun ω => by rw [← Finset.sum_mul, ← mul_assoc]; gcongr; exact hx _)
    ((S.base hT).mono fun ω h i k =>
      show ∏ t, T _ (i.1 t, i.2 t) (k.1 t, k.2 t) ∈ Pol.over O from Subring.prod_mem _ fun _ _ => h _ _)
  exact (Each.built (S := S') (r := 0) this (hj'.few_card_sums_of_linear E) (fun _ _ _ => support_prod fun _ => hE _ _ _)
    (.of_forall fun _ _ _ _ => sz_zero le_rfl _)).le (.of_forall fun _ => (add_zero _).le) fun _ => rfl

theorem HasComplexityLe.compare {L : Type} [Fintype L] {E : Finset ℝ} {δ : ℝ} (hδ : 0 < δ) (b : L → ℝ)
    (d : ∀ n, A' n → L) (h : HasComplexityLe Q (Cost.zero K) τ ρ ρ' x T)
    (hT : ∀ n i j, T₁ n i j = single (b (d n i.1)) 1 * T n i j)
    (hE : ∀ n i j, (T n i j).coeff.support ⊆ E)
    (hb : ∀ δ > 0, ∀ᶠ n in Q.U, ∀ i j, HasCoefficientBound v (Q.κ n) 0 (b (d n i.1) + δ) (T n i j)) :
    HasComplexityLe Q v τ ρ ρ' (fun n => x n + δ) T₁ := by
  intro Ω S j hj
  let s ω := Finset.univ.image fun a : Fin (j ω) → L => ∑ t, b (a t)
  have l := hj.over s
  have m (A : ℕ → Type) [Low Q A] := Moderate.pi (S.over s) (fun p => j p.1) A
  have := m A; have := m B; have := m A'; have := m B'
  have h1 := ((h _ _ l).pull (T' := fun p => pull ⊤ (fun a => ∑ t, b (d _ (a t)) = p.2) id id id id
    (power (j p.1) (T (S.n p.1)))) (.of_forall fun p => ⟨le_rfl, _, _, _, _, _, _, rfl⟩)).each_zero
  have h2 := h1.built (v := v) (r := fun p => p.2 + δ * j p.1) (l.few_card_sums_of_linear E) (fun p i k => by
    simp only [pull, Matrix.of_apply]; split_ifs; exacts [support_prod fun _ => hE _ _ _, by simp]) <| by
    obtain ⟨η, hη, h⟩ := l.hasCoefficientBound_prod E v hδ
    filter_upwards [h, (S.over s).base (hb η hη)] with p h h' i k e
    simp only [pull, Matrix.of_apply]; split_ifs with hi
    · exact (h 0 (fun t => b (d _ (i.1 t))) _ (fun t => h' (i.1 t, _) _) (fun _ => hE _ _ _) e).mono
        (by simp [hi.1])
    · simp
  refine .sum s ((h2.smul (·.2) 0 1 (by simp [HasLogSizeLe])).le (.of_forall fun p => by simp; linarith)
    fun _ => rfl) (.of_le hj (fun _ => card L) fun _ => card_sums_le _ _) fun ω a c => ?_
  refine .trans ?_ (Finset.sum_eq_single_of_mem (s := s ω) (∑ t, b (d _ (a.1 t)))
    (Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩) fun u _ hu => by simp [pull, hu.symm]).symm
  simp [power, pull, hT, Finset.prod_mul_distrib]

end GaussianFoundations.Cost
end
end

-- CostComplexityMeasures/ComplexityCalculus/IntegerArrayCostShort.lean
section
noncomputable section
namespace GaussianFoundations.Cost
open Filter
open Fintype (card)
open Real (log exp)
open AddMonoidAlgebra (single)

variable {K A B A' B' : Type} [Field K] [CharZero K] {Q : Base} {v : AbsoluteValue K ℝ} {τ ρ ρ' x : ℝ}
  [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] {Z : Arr A B A' B' ℤ}

variable (K) in
abbrev intCastMatrix₃ (Z : Arr A B A' B' ℤ) : Arr A B A' B' (Pol K) := Z.map Int.cast

def Base.plain : Base := ⟨⊤, 1, 0, by simp, by simp, by simp⟩

lemma HasComplexityLe.shot (hQ : Q.U.NeBot) (h : HasComplexityLe Q (Cost.zero K) 1 ρ ρ' (fun _ => x) fun _ => intCastMatrix₃ K Z) :
    ∃ C' : ℝ, ∀ C : ℝ, ∀ δ > (0 : ℝ), ∃ n, ∀ᶠ k : ℕ in atTop,
      Shot ρ ρ' (exp (C' * (Q.Λ n * k))) (exp (C * (Q.Λ n * k))) (δ * k) (x * k) (power k Z) := by
  have m (A : Type) := Moderate.pi Q.std Q.std.k fun _ => A
  obtain ⟨E, c, h⟩ := Eventually.exists (h Q.std Q.std.k inferInstance).each_zero
  obtain ⟨C', c1, c2⟩ := ((Poly.exp (S := Q.std) c).ev.and (Q.std.poly_auxiliarySize E).ev).exists
  refine ⟨C', fun C δ hδ => ?_⟩
  obtain ⟨n, h⟩ := (eventually_curry_iff.1 ((h C δ hδ).and (c1.and c2))).exists
  refine ⟨n, h.mono fun k ⟨h, c1, c2⟩ => ?_⟩
  obtain ⟨F, h1, h2, h3⟩ := h 0
  refine ⟨Q.std.sp E (n, k), Nat.succ_pos _, c2, F, ?_, h2,
    fun f hf => (h3 f hf).mono c1 (by simp [Base.std])⟩
  suffices Near (exp (C * Q.std.sz (n, k))) F (spare _ (power (Q.std.k (n, k)) Z)) from this
  intro ℓ a b
  have := h1 ℓ a b
  beta_reduce at this
  rw [show power _ (intCastMatrix₃ K Z) = intCastMatrix₃ K (power _ Z) from Matrix.ext (by simp [power]), spare_map] at this
  exact Int.cast_injective (α := K) (by simpa [pair, AddMonoidAlgebra.intCast_def] using this)

lemma HasComplexityLe.rough (hQ : Q.U.NeBot) (h : HasComplexityLe Q (Cost.zero K) 1 ρ ρ' (fun _ => x) fun _ => intCastMatrix₃ K Z) :
    Rough ρ ρ' x Z :=
  let ⟨C', h⟩ := h.shot hQ
  ⟨C', fun C δ hδ => let ⟨n, h⟩ := h C δ hδ; ⟨_, Q.one_le n, h⟩⟩

lemma HasComplexityLe.isBuiltFromBoundedLadders_of_hasComplexityLe (h : HasComplexityLe .plain (Cost.zero K) 1 ρ ρ' (fun _ => x) fun _ => intCastMatrix₃ K Z) :
    IsBuiltFromBoundedLadders ρ ρ' x Z := by
  simpa only [Base.plain, Pi.one_apply, one_mul, exists_const, IsBuiltFromBoundedLadders] using h.shot (inferInstanceAs (NeBot ⊤))

variable [Nonempty A'] [Nonempty B'] [Nonempty B]

variable (ρ ρ' Z) in
lemma exists_net_power : ∃ c : ℝ, ∀ k : ℕ, Net 1 ρ ρ' (exp (c * k)) (c * k) (power k Z) := by
  classical
  obtain ⟨b, hb⟩ := Finite.exists_le fun p : _ × _ => |(Z p.1 p.2 : ℝ)|
  obtain ⟨b, x, h⟩ : ∃ b x, Net 1 ρ ρ' b x Z := ⟨_, _, .ladder_of_rung (b := max b 1)
    (.intro (J := B' × B) (fun g i j => Z (i, g.1) (j, g.2)) (fun g i j => if g = (i, j) then 1 else 0)
      rfl (fun _ _ _ => le_max_of_le_left (hb (_, _))) (by intros; split_ifs <;> simp) (by simp))
    (by simp) Fintype.card_pos⟩
  have h := h.mono (b' := exp (max b x)) (by linarith [Real.add_one_le_exp (max b x), le_max_left b x])
    (le_max_right b x)
  refine ⟨max b x, fun k => ?_⟩
  induction k with
  | zero =>
    convert (Net.one (τ := 1) (ρ := ρ) (ρ' := ρ') (A := Unit) (B := Unit)).sum_pull (J := Unit)
      ⊤ ⊤ 0 0 0 0 using 1 <;> simp [power, pull]
  | succ k ih =>
    let f {A : Type} (_ : Unit) (a : Fin (k + 1) → A) := (a 0, fun t : Fin k => a t.succ)
    convert (h.tens ih).sum_pull ⊤ ⊤ f f f f using 1 <;>
      simp [power, pull, tens, f, Fin.prod_univ_succ, mul_add, add_comm, Real.exp_add]

lemma IsBuiltFromBoundedLadders.uniform (h : IsBuiltFromBoundedLadders ρ ρ' x Z) : ∃ C' : ℝ, ∀ (c : ℕ) (C : ℝ), ∀ δ > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
    ∀ j ≤ c * k, Shot ρ ρ' (exp (C' * j)) (exp (C * k)) (δ * k) (x * j) (power j Z) := by
  obtain ⟨c₀, h0⟩ := exists_net_power ρ ρ' Z
  obtain ⟨C', h⟩ := h
  refine ⟨max |c₀| C', fun c C δ hδ => ?_⟩
  obtain ⟨m, hm⟩ := exists_lt_nsmul hδ (c₀ - x)
  obtain ⟨j₀, h⟩ := eventually_atTop.1 (h (|C| * m) (δ / (c + 1)) (by positivity))
  filter_upwards [eventually_ge_atTop (m * j₀)] with k hk j hj
  by_cases hs : m * j ≤ k
  · refine ⟨1, one_pos, by simp; positivity, {spare 1 (power j Z)}, fun ℓ _ h => h _ (by simp),
      by simp; positivity, fun f hf => ?_⟩
    rw [Finset.mem_singleton.1 hf]
    refine ((h0 j).tens .one).mono (by simp; gcongr; simp [le_abs_self]) ?_
    have : (m * j : ℝ) ≤ k := by exact_mod_cast hs
    simp at hm ⊢; nlinarith [j.cast_nonneg (α := ℝ)]
  obtain ⟨n, h1, h2, F, h3, h4, h5⟩ := h j (by nlinarith)
  have a1 : exp (C' * j) ≤ exp (max |c₀| C' * j) := by gcongr; simp
  have a2 : δ / (c + 1) * j ≤ δ * k := calc
    _ ≤ δ / (c + 1) * ((c + 1) * k) := by gcongr; norm_cast; nlinarith
    _ = _ := by field_simp
  refine ⟨n, h1, h2.trans a1, F, h3.mono ?_, h4.trans (by gcongr 1),
    fun f hf => (h5 f hf).mono a1 (by linarith)⟩
  rw [mul_assoc]; gcongr; exacts [le_abs_self _, by norm_cast; omega]

lemma IsBuiltFromBoundedLadders.le (h : IsBuiltFromBoundedLadders (ρ / τ) (ρ' / τ) x Z) (hτ : τ ∈ Set.Ioc 0 1) :
    HasComplexityLe Q v τ ρ ρ' (fun _ => τ * x) fun _ => intCastMatrix₃ K Z := by
  intro Ω S j hj
  obtain ⟨C', h⟩ := h.uniform
  obtain ⟨c, hc⟩ := hj.out
  obtain ⟨τ0, τ1⟩ := hτ
  have m (A : Type) := Moderate.pi S j fun _ => A
  have pe (a : ℝ) : Poly S fun ω => exp (a * j ω) := (m (Fin ⌈exp a⌉₊)).out.mono (.of_forall fun ω => by
    rw [mul_comm, Real.exp_nat_mul]; simp; gcongr; exact Nat.le_ceil _)
  obtain ⟨c₀, h0⟩ := exists_net_power 0 0 Z
  filter_upwards [(pe C').ev] with E hE
  obtain ⟨a, a1, a2⟩ := (((pe c₀).pow 7).ev.and (S.poly fun ω =>
    (((Fin (j ω) → A') × Fin (S.sp E ω)) × (Fin (j ω) → B') × Fin (S.sp E ω)) ×
    (((Fin (j ω) → A) × Fin (S.sp E ω)) × (Fin (j ω) → B) × Fin (S.sp E ω)) × Unit).ev).exists
  have p2 := (Poly.const 2).mul (S.poly_auxiliarySize E)
  refine ⟨_, (pe C').mul (p2.mul p2), fun C δ hδ => ?_⟩
  have h3 : 0 < δ / 3 := by positivity
  filter_upwards [S.ev (.of_forall fun n => h c ((C + a) * Q.Λ n) _ h3), hc, hE, a1, a2, S.slight a h3,
    S.large (fun _ => 2 * |τ| * log 2) h3] with ω h hc hE a1 a2 s1 s2
  obtain ⟨n, n0, n1, F, F1, F2, F3⟩ := h _ hc
  have : NeZero n := ⟨n0.ne'⟩
  have k0 : 0 ≤ δ / 3 * S.k ω := by positivity
  rw [mul_assoc, add_mul] at F1
  have := HasBoundedExpansion.of_near (v := v) (c := a * S.sz ω) (𝒩 := fun y => Net τ ρ ρ' (exp (C' * j ω))
    (τ * (x * j ω + 2 * log n) + 2 * (δ / 3 * S.k ω) + y)) F1
    (spare_ind (fun z : ℤ => |(z : ℝ)| ≤ _) (by simp; positivity) ((h0 _).bdd.mono a1))
    (Q.nonneg (S.n ω)) k0 F2 fun f hf => ((F3 f hf).scale τ0.le (by simp) (by field_simp; rfl)
      (by field_simp; rfl)).mono le_rfl (by nlinarith)
  rw [← spare_map, ← show power _ (intCastMatrix₃ K Z) = (power _ Z).map Int.cast from
    Matrix.ext (by simp [power])] at this
  have hn : card (Fin n) ≤ S.sp E ω := by simpa using Scale.le_sp_of_le_exp (n1.trans hE)
  exact (this.enlarge (Q.nonneg _) hn hn a2).mono le_rfl (by linarith) fun _ _ h =>
    h.mono le_rfl (by simp only [Fintype.card_fin]; linarith)

end GaussianFoundations.Cost
end
end

-- CostComplexityMeasures/ComplexityCalculus/ThreeShears.lean
section
noncomputable section
namespace GaussianFoundations.Cost
open Filter
open Fintype (card)
open Real (log exp)
open AddMonoidAlgebra (single)

variable {K : Type} [Field K] [CharZero K] {Q : Base} {v : AbsoluteValue K ℝ} {τ ρ μ η x : ℝ}

lemma log_two_le : log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]

lemma HasComplexityLe.sum {A B A' B' : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    {T : ℕ → Arr A B A' B' (Pol K)} {n : ℕ} (h : ∀ r ≤ n, HasComplexityLe Q v τ ρ ρ (fun _ => x) fun _ => T r)
    (hτ : 0 ≤ τ) (hρ : 0 ≤ ρ) : HasComplexityLe Q v τ ρ ρ (fun _ => x + 2 * ρ * n + τ * log (n + 1))
      fun _ => ∑ r ∈ .range (n + 1), T r := by
  induction n with
  | zero => simpa using h 0 le_rfl
  | succ n ih =>
    exact (HasComplexityLe.add (x := fun _ => x + 2 * ρ * n) (b := 1) (ih fun r hr => h r (by omega))
      ((h _ le_rfl).le (fun _ => by simp; positivity) fun _ => rfl) (by positivity) one_pos hτ
      (by positivity)).le (fun _ => by push_cast; nlinarith [log_two_le])
      fun _ => (Finset.sum_range_succ _ _).symm

lemma power_swap (X : Type) [DecidableEq X] (m : ℕ) :
    power m (intCastMatrix₃ K (swapArray X)) = intCastMatrix₃ K (swapArray (Fin m → X)) :=
  Matrix.ext fun _ _ => by simp [power, swapArray, Finset.prod_ite_zero, Prod.ext_iff, funext_iff, forall_and]

variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]

variable (K Q v τ ρ X) in
lemma le_swap {δ : ℝ} (hδ : 0 < δ) :
    HasComplexityLe Q v τ ρ ρ (fun _ => (τ + ρ) * (2 * log (card X)) + δ) fun _ => intCastMatrix₃ K (swapArray X) := by
  refine (HasComplexityLe.trivial (fun _ => X × X) (fun _ g i j => if g = (i, j) then 1 else 0)
    (fun _ g i j => g = (j, i)) {0} 0 hδ (fun _ i j => ?_) (fun _ _ _ _ => ?_)
    fun δ hδ => .of_forall fun _ _ _ _ e => ?_).le (fun _ => ?_) fun _ => rfl
  · rw [Finset.sum_eq_single (j.2, i.2)] <;> simp +contextual [swapArray]
    simp [Prod.ext_iff, eq_comm]
  · split_ifs <;> simp [AddMonoidAlgebra.one_def]
  · split_ifs <;> by_cases h : e = 0 <;> simp [AddMonoidAlgebra.one_def, HasLogSizeLe, h, hδ.le]
  · simp [Real.log_mul]; linarith

lemma le_row {n : ℕ} (hn : 0 < n) (hρ : 0 ≤ ρ) (h : ∀ r ≤ n,
    IsBuiltFromBoundedLadders (9 * ρ) (9 * ρ) (2 * n * log (card X) + (r * (9 * μ) + 1)) (partialSwapArray X n r)) :
    MLe Q v (1 / 9) ρ ρ ((1 + log (n + 1)) / n + 2 * ρ) fun _ => row μ (intCastMatrix₃ K (swapArray X)) := by
  classical
  have h0 : OLe Q v (1 / 9) ρ ρ (ρ * (2 * log (card X)) + 1) fun _ => intCastMatrix₃ K (swapArray X) :=
    (le_swap K Q v _ ρ X one_pos).le (fun _ => by linarith) fun _ => rfl
  refine HasComplexityLe.le_of_le_power ?_ hn (h0.row (by simp) hρ μ)
  let W (a : Fin n → Bool × X) := Finset.univ.filter fun t => (a t).1
  have key := HasComplexityLe.sum (Q := Q) (v := v) (τ := 1 / 9) (ρ := ρ) (n := n)
    (x := 1 / 9 * (2 * n * log (card X) + 1)) (T := fun r => pull (fun a => (W a).card = r) ⊤ id id id id
      (power n (flat (row μ (intCastMatrix₃ K (swapArray X)))))) (fun r hr => ?_) (by simp) hρ
  · refine key.le (fun _ => ?_) fun _ => Matrix.ext fun i j => ?_
    · have : (n : ℝ) * ((1 + log (n + 1)) / n) = 1 + log (n + 1) := by field_simp
      have := Real.log_nonneg (show (1 : ℝ) ≤ n + 1 by simp)
      linarith
    · simp [Matrix.sum_apply, pull, card_finset_fin_le]
  obtain ⟨Z₀⟩ : Nonempty {Z : Finset (Fin n) // Z.card = r} :=
    Fintype.card_pos_iff.1 (by simpa using Nat.choose_pos hr)
  have h := h r hr
  rw [show 9 * ρ = ρ / (1 / 9) by ring] at h
  refine (((h.le (by norm_num)).smul (r * μ) v.map_one).le (fun _ => by linarith) fun _ => rfl).pull
    fun _ => ⟨fun a => (W a).card = r, ⊤,
      fun a => (if h : (W a).card = r then ⟨_, h⟩ else Z₀, fun t => (a t).2), id,
      fun a t => (a t).2, id, Matrix.ext fun i j => ?_⟩
  by_cases e : (W j.1).card = r
  swap; · simp [pull, e]
  have (t : Fin n) : flat (row μ (intCastMatrix₃ K (swapArray X))) (i.1 t, i.2 t) (j.1 t, j.2 t) =
      (if t ∈ W j.1 then single μ 1 else 1) * if ((i.1 t).2, i.2 t) =
        if t ∈ W j.1 then (j.2 t, (j.1 t).2) else ((j.1 t).2, j.2 t) then 1 else 0 := by
    by_cases h : (j.1 t).1 <;> simp [flat, row, W, h, swapArray, Matrix.one_apply]
  simp only [pull, power, Matrix.of_apply, id, this, Finset.prod_mul_distrib, Finset.prod_ite_zero]
  simp [e, partialSwapArray]

theorem three_shears {σ : Op K X X} (hσ : σ * σ = 1) (hρ : 0 ≤ ρ) (hη : 0 ≤ η)
    (h : MLe Q v (1 / 9) ρ ρ η fun _ => row μ σ) :
    OLe Q v 1 ρ ρ (14 * μ ^ 2 + 3 * η + 18 * ρ) fun _ => σ := by
  have o := OLe.one X Q v (1 / 9) ρ ρ fun _ => X
  have hL := ((o.single false true).le hη fun _ => rfl).add (h.pull (m' := fun _ =>
    .of fun i j => if i then row μ σ () j else 0) (· = true) ⊤ (fun _ : Bool => ()) id (by simp))
  have D (a : ℝ) (c : K) (hc : v c = 1) (i j : Bool) :=
    (o.single (!i) (!j)).add ((o.smul a hc).single i j)
  have m1 : v (-1) = 1 := by simp
  have S (c c' : K) (hc : v c = 1) (hc' : v c' = 1) (i j : Bool) :=
    ((D (-μ) c hc i true).holder hL).holder (D μ c' hc' false j)
  have S' (c c' : K) (hc : v c = 1) (hc' : v c' = 1) (i j : Bool) :
      MLe Q v (1 / 9 + 1 / 9 + 1 / 9) ρ ρ (log 2 / 3 + 9 / 2 * μ ^ 2 + η + 6 * ρ) fun _ =>
        .of fun a b => if a = i then (single 0 c : Pol K) • if b = j then (single 0 c' : Pol K) • 1 else σ
          else if b = j then 0 else (1 : Op K X X) := by
    refine (S c c' hc hc' i j).le ?_ fun _ => Matrix.ext fun a b => ?_
    · have c := Real.cosh_le_exp_half_sq (9 * μ)
      have e : exp (9 * μ) * exp (-(9 * μ)) = 1 := by simp [← Real.exp_add]
      rw [Real.cosh_eq] at c
      have l : log ((1 + exp (9 * μ)) * (1 + exp (-(9 * μ)))) ≤ log (2 * 2 * exp ((9 * μ) ^ 2 / 2)) :=
        Real.log_le_log (by positivity) (by linarith [Real.one_le_exp (x := (9 * μ) ^ 2 / 2) (by positivity)])
      rw [← two_mul (exp _), zero_div, Real.exp_zero, show (0 - -μ) / (1 / 9) = 9 * μ by ring,
        show (0 - μ) / (1 / 9) = -(9 * μ) by ring]
      simp (disch := positivity) only [Real.log_mul, Real.log_exp] at l ⊢
      nlinarith [log_two_le]
    · cases i <;> cases j <;> cases a <;> cases b <;>
        simp [Matrix.mul_apply, row, smul_smul, ← AddMonoidAlgebra.one_def, mul_comm c']
  have key := ((S' 1 (-1) v.map_one m1 true false).holder (S' 1 1 v.map_one v.map_one true true)).holder
    (S' (-1) (-1) m1 m1 false false)
  rw [show (1 / 9 + 1 / 9 + 1 / 9 + (1 / 9 + 1 / 9 + 1 / 9) + (1 / 9 + 1 / 9 + 1 / 9) : ℝ) = 1 by
    norm_num] at key
  have key := key.le (m₁ := fun _ => .of fun a b => if a = b then σ else 0) le_rfl
    fun _ => Matrix.ext fun a b => by
      cases a <;> cases b <;> simp [Matrix.mul_apply, ← AddMonoidAlgebra.one_def, hσ]
  refine HasComplexityLe.cancel (C := fun _ => Bool) (D := fun _ => Unit) (HasComplexityLe.pull key fun _ =>
    ⟨⊤, ⊤, Prod.swap, Prod.fst, Prod.swap, Prod.fst, Matrix.ext fun i j => ?_⟩) fun _ => ?_
  · by_cases h : i.1.2 = j.1.2 <;> simp [tens, pull, flat, Matrix.one_apply, h]
  · simp; nlinarith [sq_nonneg μ]

end GaussianFoundations.Cost
end
end

-- CostComplexityMeasures/ComplexityCalculus/GatesAndShifts.lean
section
noncomputable section
namespace GaussianFoundations.Cost
open Filter
open Fintype (card)
open Real (log exp)
open AddMonoidAlgebra (single)
open Topology
open scoped Classical

variable {K A s : Type} [Field K] [CharZero K] [Ring A] (Φ : Coeffs K A) [Fintype s] [DecidableEq s]

namespace Coeffs

def base (ε : ℝ) : Base where
  U := Φ.U
  Λ n := 1 + log (Φ.N n)
  κ n := |ε| / Φ.N n
  one_le _ := by simp; positivity
  nonneg _ := by positivity
  tendsto := by
    convert (((tendsto_inv_atTop_zero.add (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1
      one_ne_zero)).const_mul |ε|).comp tendsto_natCast_atTop_atTop).comp Φ.tendsto using 2 <;> simp
    ring

lemma exists_idx : ∃ f : ℕ → ℕ, (∀ n, Nonempty (Φ.I (f n))) ∧ ∀ᶠ n in Φ.U, f n = n := by
  obtain ⟨L, h⟩ := Φ.card
  have h := h.mono fun n h => Fintype.card_pos_iff.1 h.1
  obtain ⟨n₀, h0⟩ := h.exists
  exact ⟨fun n => if Nonempty (Φ.I n) then n else n₀, fun n => by dsimp only; split_ifs <;> assumption,
    h.mono fun n h => by simp [h]⟩

def idx : ℕ → ℕ := Φ.exists_idx.choose

abbrev Ix (n : ℕ) := Φ.I (Φ.idx n)

instance (n : ℕ) : Nonempty (Φ.Ix n) := Φ.exists_idx.choose_spec.1 n

lemma ev {p : ℕ → Prop} (h : ∀ᶠ n in Φ.U, p n) : ∀ᶠ n in Φ.U, p (Φ.idx n) := by
  filter_upwards [h, Φ.exists_idx.choose_spec.2] with n a b; rwa [idx, b]

lemma N_idx : ∀ᶠ n in Φ.U, Φ.N (Φ.idx n) = Φ.N n :=
  Φ.exists_idx.choose_spec.2.mono fun _ => congrArg Φ.N

instance (ε : ℝ) : Low (Φ.base ε) Φ.Ix := by
  obtain ⟨L, h⟩ := Φ.card
  refine ⟨L, ?_⟩
  filter_upwards [Φ.ev h, Φ.N_idx] with n a b
  refine (Nat.cast_le.2 (Nat.card_eq_fintype_card.trans_le a.2)).trans ?_
  rw [b, Nat.cast_pow, Real.exp_nat_mul]; gcongr
  exact (Real.le_exp_log _).trans (by simp [base])

lemma val_zero : ∀ᶠ n in Φ.U, Φ.val 0 n = 0 := by simpa using Φ.val_add 0 0

variable (v : AbsoluteValue K ℝ) (ε : ℝ)

def Tiny (r : ℝ) (a : A) : Prop :=
  ∀ δ > 0, ∀ᶠ n in Φ.U, ∀ i j, HasLogSizeLe v ((Φ.base ε).κ n) (r + δ) (Φ.val a (Φ.idx n) i j)

variable {Φ v ε} {r r' θ y : ℝ} {a b : A}

lemma Small.tiny (h : Φ.Small v a r) (hε : 0 < ε) : Φ.Tiny v ε (ε * r) a := fun δ hδ => by
  filter_upwards [Φ.ev (h (r + δ / ε) (by simp; positivity)), Φ.N_idx,
    Φ.tendsto.eventually_gt_atTop 0] with n h e n0 i j h0
  have := (Real.log_le_iff_le_exp (v.pos h0)).2 (e ▸ h i j)
  refine (mul_le_mul_of_nonneg_left this (Base.nonneg _ _)).trans (le_of_eq ?_)
  simp only [base, abs_of_pos hε]; field_simp

variable (Φ ε) in
lemma rate_le (c : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n in Φ.U, (Φ.base ε).κ n * c ≤ δ :=
  ((Φ.base ε).slight c hδ).mono fun _ => le_trans
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by simp) (Base.one_le _ _)) (Base.nonneg _ _))

namespace Tiny

lemma mono (h : Φ.Tiny v ε r a) (hr : r ≤ r') : Φ.Tiny v ε r' a :=
  fun δ hδ => (h δ hδ).mono fun _ h i j => (h i j).mono (by simpa)

protected lemma zero : Φ.Tiny v ε r 0 := fun _ _ => (Φ.ev Φ.val_zero).mono fun _ h => by simp [h]

protected lemma one : Φ.Tiny v ε 0 1 := fun _ hδ => (Φ.ev Φ.val_one).mono fun _ h i j => by
  by_cases e : i = j <;> simp [h, e, HasLogSizeLe, hδ.le]

lemma add (h : Φ.Tiny v ε r a) (h' : Φ.Tiny v ε r b) : Φ.Tiny v ε r (a + b) := fun δ hδ => by
  filter_upwards [h _ (half_pos hδ), h' _ (half_pos hδ), Φ.ev (Φ.val_add a b),
    Φ.rate_le ε 2 (half_pos hδ)] with n h h' e k i j
  simpa [e] using (HasLogSizeLe.sum (s := .univ) (f := ![Φ.val a _ i j, Φ.val b _ i j]) (c := (2 : ℕ))
    (r := r + δ / 2) (v := v) (by simp [h, h']) ((Φ.base ε).nonneg n)
    (by simp; linarith [Real.add_one_le_exp 2])).mono (r' := r + δ) (by linarith)

lemma neg (h : Φ.Tiny v ε r a) : Φ.Tiny v ε r (-a) := fun δ hδ => by
  filter_upwards [h δ hδ, Φ.ev (Φ.val_add (-a) a), Φ.ev Φ.val_zero] with n h e z i j
  rw [neg_add_cancel, z] at e
  simpa [eq_neg_of_add_eq_zero_left e.symm, HasLogSizeLe] using h i j

lemma mul (h : Φ.Tiny v ε r a) (h' : Φ.Tiny v ε r' b) : Φ.Tiny v ε (r + r') (a * b) := fun δ hδ => by
  obtain ⟨C, hC⟩ := Low.out (Q := Φ.base ε) (A := Φ.Ix)
  have h3 : 0 < δ / 3 := by positivity
  filter_upwards [h _ h3, h' _ h3, Φ.ev (Φ.val_mul a b), hC, (Φ.base ε).slight C h3] with n h h' e c k i j
  rw [e, Matrix.mul_apply]
  rw [Nat.card_eq_fintype_card] at c
  exact (HasLogSizeLe.sum (fun _ _ => (h _ _).mul (h' _ _)) (Base.nonneg _ _) c).mono (by linarith)

end Tiny

lemma tiny_of_int (hε : 0 < ε) {x : Lam A s} (h : x ∈ Φ.int s v ε) :
    ∀ g, Φ.Tiny v ε g.2.toAdd (x.coeff g) := by
  have (a : A) (g g' : Gam s × Multiplicative ℝ) (h : Φ.Tiny v ε g.2.toAdd a) :
      Φ.Tiny v ε g'.2.toAdd ((MonoidAlgebra.single g a).coeff g') := by
    by_cases e : g' = g <;> simp [e, h, Tiny.zero]
  induction h using Subring.closure_induction with
  | mem x h =>
    obtain ⟨a, γ, e, h, rfl⟩ := h
    exact fun g => this _ _ _ ((h.tiny hε).mono (by field_simp; rfl))
  | zero => exact fun _ => .zero
  | one => exact fun g => this _ _ _ .one
  | add x y _ _ h h' => exact fun g => (h g).add (h' g)
  | neg x _ h => exact fun g => (h g).neg
  | mul x y _ _ h h' =>
    intro g
    rw [MonoidAlgebra.coeff_mul_apply_left]
    exact Finset.sum_induction _ _ (fun _ _ => Tiny.add) .zero fun u _ => ((h u).mul (h' _)).mono (by simp)

lemma intLoc_le : Φ.intLoc s v ε ≤ Φ.int s v ε :=
  Subring.closure_mono fun _ ⟨a, _, _, e, h⟩ => ⟨a, _, e, h⟩

lemma local_of_intLoc {x : Lam A s} (h : x ∈ Φ.intLoc s v ε) :
    ∀ g, x.coeff g ≠ 0 → ∃ a b, g.1 = loc a b := by
  induction h using Subring.closure_induction with
  | mem x h =>
    obtain ⟨a, b, c, e, -, rfl⟩ := h
    exact fun g h => ⟨b, c, by rw [(Finsupp.single_apply_ne_zero.1 h).1]⟩
  | zero => simp
  | one => exact fun g h => ⟨1, 1, by rw [(Finsupp.single_apply_ne_zero.1 h).1]; rfl⟩
  | add x y _ _ h h' => exact fun g h0 => by_cases (fun e : x.coeff g = 0 => h' g (by simpa [e] using h0)) (h g)
  | neg x _ h => exact fun g h0 => h g (by simpa using h0)
  | mul x y _ _ h h' =>
    intro g h0
    rw [MonoidAlgebra.coeff_mul_apply_left] at h0
    obtain ⟨u, -, h0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
    obtain ⟨a, b, e⟩ := h u (left_ne_zero_of_mul h0)
    obtain ⟨a', b', e'⟩ := h' _ (right_ne_zero_of_mul h0)
    exact ⟨a * a', b * b', by rw [inv_mul_eq_iff_eq_mul.1 e', e]; rfl⟩

variable (Φ) in
def entry (x : Lam A s) (n : ℕ) (P : Gam s → Prop) (i j : Φ.Ix n) : Pol K :=
  ∑ g ∈ x.coeff.support, if P g.1 then single g.2.toAdd (Φ.val (x.coeff g) _ i j) else 0

lemma coeff_entry (x : Lam A s) (n P i j e) : (Φ.entry x n P i j).coeff e =
    ∑ g ∈ x.coeff.support, if P g.1 ∧ g.2.toAdd = e then Φ.val (x.coeff g) _ i j else 0 := by
  simp only [entry, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  congr! 1 with g; by_cases h : P g.1 <;> simp [h, Finsupp.single_apply]

variable (Φ) in
lemma exists_support {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix ι κ (Lam A s)) :
    ∃ E : Finset ℝ, ∀ a b n P i j, (Φ.entry (m a b) n P i j).coeff.support ⊆ E := by
  refine ⟨Finset.univ.biUnion fun p : ι × κ => (m p.1 p.2).coeff.support.image (·.2.toAdd),
    fun a b n P i j e he => ?_⟩
  rw [Finsupp.mem_support_iff, coeff_entry] at he
  obtain ⟨g, hg, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  exact Finset.mem_biUnion.2 ⟨(a, b), by simp, Finset.mem_image.2 ⟨g, hg, (ite_ne_right_iff.1 h).1.2⟩⟩

lemma eventually_hasCoefficientBound_entry {ι κ : Type} [Fintype ι] [Fintype κ] {m : Matrix ι κ (Lam A s)} {y : ι → ℝ}
    (h : ∀ a b g, Φ.Tiny v ε (θ * g.2.toAdd + y a) ((m a b).coeff g)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in Φ.U, ∀ a b P i j, HasCoefficientBound v ((Φ.base ε).κ n) θ (y a + δ) (Φ.entry (m a b) n P i j) := by
  refine eventually_all.2 fun a => eventually_all.2 fun b => ?_
  filter_upwards [(m a b).coeff.support.eventually_all.2 fun g _ => h a b g _ (half_pos hδ),
    Φ.rate_le ε (m a b).coeff.support.card (half_pos hδ)] with n h k P i j e
  rw [coeff_entry]
  refine (HasLogSizeLe.sum (r := θ * e + y a + δ / 2) (c := (m a b).coeff.support.card) (fun g hg => ?_)
    (Base.nonneg _ _) (le_trans (by simp) (Real.add_one_le_exp _))).mono (by linarith)
  split_ifs with h1; exacts [h1.2 ▸ h g hg i j, .zero]

end Coeffs

abbrev Reg (s : Type) (m : ℕ) := Fin m → s → Bool

def Takes {m : ℕ} (i j : Reg s m × Reg s m) (γ : Gam s) : Prop := ∀ t, (i.1 t, i.2 t) = γ.1 (j.1 t, j.2 t)

namespace Coeffs
variable (m : ℕ)

def rep (n : ℕ) (x : Lam A s) : Op K (Φ.Ix n × Reg s m) (Reg s m) :=
  .of fun i j => Φ.entry x n (Takes (i.1.2, i.2) (j.1.2, j.2)) i.1.1 j.1.1

@[simp] lemma rep_zero (n : ℕ) : Φ.rep m n (0 : Lam A s) = 0 := Matrix.ext (by simp [rep, entry])

lemma rep_eq : ∀ᶠ n in Φ.U, ∀ (x : Lam A s) F, x.coeff.support ⊆ F → ∀ i j, Φ.rep m n x i j = ∑ g ∈ F,
    if Takes (i.1.2, i.2) (j.1.2, j.2) g.1 then single g.2.toAdd (Φ.val (x.coeff g) _ i.1.1 j.1.1) else 0 :=
  (Φ.ev Φ.val_zero).mono fun n h x F hF i j =>
    Finset.sum_subset hF fun g _ hg => by simp [Finsupp.notMem_support_iff.1 hg, h]

lemma rep_single : ∀ᶠ n in Φ.U, ∀ (g : Gam s × _) a i j, Φ.rep m n (.single g a) i j =
    if Takes (i.1.2, i.2) (j.1.2, j.2) g.1 then single g.2.toAdd (Φ.val a _ i.1.1 j.1.1) else 0 :=
  (Φ.rep_eq m).mono fun n h g a i j => by rw [h (.single g a) {g} Finsupp.support_single_subset]; simp

lemma rep_add (x y : Lam A s) : ∀ᶠ n in Φ.U, Φ.rep m n (x + y) = Φ.rep m n x + Φ.rep m n y := by
  filter_upwards [Φ.rep_eq (s := s) m, (x.coeff.support ∪ y.coeff.support).eventually_all.2
    fun g _ => Φ.ev (Φ.val_add (x.coeff g) (y.coeff g))] with n h h'
  refine Matrix.ext fun i j => ?_
  rw [Matrix.add_apply, h (x + y) _ Finsupp.support_add, h x _ Finset.subset_union_left,
    h y _ Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun g hg => by simp [h' g hg, ite_add_ite]

lemma rep_mul (x y : Lam A s) : ∀ᶠ n in Φ.U, Φ.rep m n (x * y) = Φ.rep m n x * Φ.rep m n y := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x x' h h' =>
    filter_upwards [h, h', Φ.rep_add m x x', Φ.rep_add m (x * y) (x' * y)] with n a b c d
    simp only [add_mul, a, b, c, d]
  | single g a =>
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y y' h h' =>
    filter_upwards [h, h', Φ.rep_add m y y', Φ.rep_add m (.single g a * y) (.single g a * y')] with n a b c d
    simp only [mul_add, a, b, c, d]
  | single g' b =>
  filter_upwards [Φ.rep_single (s := s) m, Φ.ev (Φ.val_mul a b)] with n h e
  refine Matrix.ext fun i j => ?_
  have t (u w : Reg s m) : Takes (u, w) (j.1.2, j.2) g'.1 ↔
      w = (fun t => (g'.1.1 (j.1.2 t, j.2 t)).2) ∧ u = fun t => (g'.1.1 (j.1.2 t, j.2 t)).1 := by
    rw [funext_iff, funext_iff, and_comm]; simp [Takes, Prod.ext_iff, forall_and]
  simp only [MonoidAlgebra.single_mul_single, Matrix.mul_apply, h, e, t, Fintype.sum_prod_type, ite_and,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp [Takes]
  simp only [← AddMonoidAlgebra.singleAddHom_apply, map_sum]

lemma rep_matrix {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (x : Matrix ι κ (Lam A s))
    (y : Matrix κ μ (Lam A s)) :
    ∀ᶠ n in Φ.U, x.map (Φ.rep m n) * y.map (Φ.rep m n) = (x * y).map (Φ.rep m n) := by
  have (i : ι) (j : μ) (F : Finset κ) : ∀ᶠ n in Φ.U,
      ∑ k ∈ F, Φ.rep m n (x i k) * Φ.rep m n (y k j) = Φ.rep m n (∑ k ∈ F, x i k * y k j) := by
    induction F using Finset.cons_induction with
    | empty => simp
    | cons k F hk ih =>
      filter_upwards [ih, Φ.rep_mul m (x i k) (y k j),
        Φ.rep_add m (x i k * y k j) (∑ k ∈ F, x i k * y k j)] with n a b c
      simp only [Finset.sum_cons, a, b, c]
  exact (eventually_all.2 fun i => eventually_all.2 fun j => this i j .univ).mono fun _ => Matrix.ext

def gate (n : ℕ) (γ : Gam s) : Op K (Φ.Ix n × Reg s m) (Reg s m) :=
  .of fun i j => if Takes (i.1.2, i.2) (j.1.2, j.2) γ ∧ i.1.1 = j.1.1 then 1 else 0

@[simp] lemma gate_one (n : ℕ) : Φ.gate m n (1 : Gam s) = 1 := Matrix.ext fun i j => by
  simp only [gate, Matrix.of_apply, Matrix.one_apply]
  refine if_congr ?_ rfl rfl
  simp [Takes, Prod.ext_iff, forall_and, ← funext_iff]; tauto

lemma rep_term : ∀ᶠ n in Φ.U, Φ.rep m n (1 : Lam A s) = 1 ∧
    ∀ (γ : Gam s) e, Φ.rep m n (term 1 γ e) = (single e 1 : Pol K) • Φ.gate m n γ := by
  filter_upwards [Φ.rep_single (s := s) m, Φ.ev Φ.val_one] with n h e
  refine (and_iff_right_of_imp fun h => (h 1 0).trans (by simp [← AddMonoidAlgebra.one_def])).2
    fun γ _ => Matrix.ext fun i j => ?_
  by_cases h1 : i.1.1 = j.1.1 <;> simp [term, h, e, gate, h1]

end Coeffs
end GaussianFoundations.Cost
end
end

-- CostComplexityMeasures/ComplexityCalculus/RegisterSizes.lean
section
noncomputable section
namespace GaussianFoundations.Cost
open Filter Topology
open Fintype (card)
open Real (log exp)

lemma IsBuiltFromBoundedLadders.mono {A B A' B' : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    {Z : Arr A B A' B' ℤ} {ρ ρ' x y : ℝ} (h : IsBuiltFromBoundedLadders ρ ρ' x Z) (hx : x ≤ y) : IsBuiltFromBoundedLadders ρ ρ' y Z :=
  let ⟨C', h⟩ := h
  ⟨C', fun C δ hδ => (h C δ hδ).mono fun _ ⟨n, a, b, F, c, d, e⟩ =>
    ⟨n, a, b, F, c, d, fun f hf => (e f hf).mono le_rfl (by gcongr)⟩⟩

def SwapLe (ρ x : ℝ) : Prop := IsBuiltFromBoundedLadders ρ ρ (2 * log 2 + x) (swapArray Bool)

lemma swapLe_talk {ρ : ℝ} (hρ : 0 < ρ) : SwapLe ρ (3 * ρ) :=
  (le_swap ℚ .plain _ 1 ρ Bool hρ).isBuiltFromBoundedLadders_of_hasComplexityLe.mono (by simp; nlinarith [log_two_le])

lemma SwapLe.le {K : Type} [Field K] [CharZero K] (Q : Base) (v : AbsoluteValue K ℝ) {τ ρ x : ℝ}
    (h : SwapLe (ρ / τ) x) (hτ : τ ∈ Set.Ioc 0 1) (m : ℕ) :
    OLe Q v τ ρ ρ (τ * m * x) fun _ => intCastMatrix₃ K (swapArray (Fin m → Bool)) :=
  ((IsBuiltFromBoundedLadders.le h hτ).power m).le (fun _ => by simp; linarith) fun _ => power_swap _ _

lemma exists_talk (h : SwapArrayLowerBound) : ∃ C ≥ (1 : ℝ), ∀ ρ₀ > (0 : ℝ), ∃ ρ ∈ Set.Ioo 0 ρ₀, ∃ e > 0,
    (∀ x, SwapLe ρ x → e ≤ x) ∧ ∀ t ≥ 1, SwapLe (t * ρ) (C * t ^ 2 * e) := by
  let L (ρ c : ℝ) := ∀ x, SwapLe ρ x → c * ρ ^ 2 ≤ x
  have up {ρ c} (h : ¬L ρ c) : SwapLe ρ (c * ρ ^ 2) := by
    simp only [L] at h; push Not at h
    obtain ⟨x, a, b⟩ := h
    exact IsBuiltFromBoundedLadders.mono a (by linarith)
  have bd {ρ c} (hρ : 0 < ρ) (h : L ρ c) : c * ρ ≤ 3 := by nlinarith [h _ (swapLe_talk hρ)]
  by_cases hM : ∃ M, ∀ ρ > 0, ¬L ρ M
  · obtain ⟨M, hM⟩ := hM
    obtain ⟨c, hc, h⟩ := h
    refine ⟨max 1 (M / c), by simp, fun ρ₀ h0 => ?_⟩
    obtain ⟨ρ, ⟨hρ, h1⟩, h⟩ := h ρ₀ h0
    refine ⟨ρ, ⟨hρ, h1⟩, _, by positivity, h, fun t ht => IsBuiltFromBoundedLadders.mono (up (hM _ (by positivity))) ?_⟩
    calc _ = 2 * log 2 + M / c * t ^ 2 * (c * ρ ^ 2) := by field_simp
      _ ≤ _ := by gcongr; simp
  push Not at hM
  refine ⟨2, by simp, fun ρ₀ h0 => ?_⟩
  obtain ⟨ρ₁, h1, l1⟩ := hM (8 / ρ₀)
  let s := {c | 0 < c ∧ ∃ ρ ≥ ρ₁, L ρ c}
  have m1 : 8 / ρ₀ ∈ s := ⟨by positivity, ρ₁, le_rfl, l1⟩
  have b : BddAbove s := ⟨3 / ρ₁, fun c ⟨hc, ρ, a, b⟩ =>
    (le_div_iff₀ h1).2 (by nlinarith [bd (h1.trans_le a) b])⟩
  have s1 := le_csSup b m1
  obtain ⟨c, ⟨hc, ρ, a, l⟩, s2⟩ := exists_lt_of_lt_csSup ⟨_, m1⟩ (half_lt_self (m1.1.trans_le s1))
  have hρ := h1.trans_le a
  refine ⟨ρ, ⟨hρ, ?_⟩, _, by positivity, l, fun t ht => IsBuiltFromBoundedLadders.mono (up (c := 2 * c) fun h => ?_)
    (by linarith)⟩
  · rw [div_le_iff₀ h0] at s1; nlinarith [bd hρ l]
  · linarith [le_csSup b (show 2 * c ∈ s from ⟨by positivity, _, by nlinarith, h⟩)]

structure Sizes where
  ρ : ℕ → ℝ
  q : ℕ → ℕ
  ρ_pos (i) : 0 < ρ i
  tendsto : Tendsto ρ atTop (𝓝 0)
  q_pos (i) : 0 < q i
  upper (i) : ∀ t ≥ 1, SwapLe (t * ρ i) (t ^ 2 / (4 ^ i * q i))
  lower : ∃ n : ℕ, ∃ δ > 0, ∀ᶠ i in atTop, ¬Rough (ρ i) 0 (2 * n * (4 ^ i * q i * log 2) + δ)
    (mergeArray (Fin (4 ^ i * q i) → Bool) n)

theorem exists_sizes (h1 : SwapArrayLowerBound) (h2 : FreeMerging) (h3 : Batches) : Nonempty Sizes := by
  obtain ⟨C, hC, h⟩ := exists_talk h1
  obtain ⟨u, hu, eu⟩ : ∃ u > (0 : ℝ), 20000 * C ^ 2 * u = 1 := ⟨(20000 * C ^ 2)⁻¹, by positivity, by field_simp⟩
  choose ρ hρ e he lo up using fun i : ℕ => h (u / 3 / 4 ^ i) (by positivity)
  have ρ0 i := (hρ i).1
  have t0 : Tendsto ρ atTop (𝓝 0) := squeeze_zero (fun i => (ρ0 i).le) (fun i => (hρ i).2.le)
    (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by simp)))
  have (i : ℕ) : ∃ q : ℕ, 0 < q ∧ u ≤ 4 ^ i * q * e i ∧ 4 ^ i * q * e i ≤ 2 * u := by
    have := he i
    have p : 0 < u / (4 ^ i * e i) := by positivity
    have a := (div_le_iff₀ (by positivity)).1 (Nat.le_ceil (u / (4 ^ i * e i)))
    have b := (lt_div_iff₀ (by positivity)).1 (sub_lt_iff_lt_add.2 (Nat.ceil_lt_add_one p.le))
    have c := (lt_div_iff₀ (by positivity)).1 (hρ i).2
    have d := mul_le_mul_of_nonneg_left (lo i _ (swapLe_talk (ρ0 i))) (show (0 : ℝ) ≤ 4 ^ i by positivity)
    exact ⟨_, Nat.ceil_pos.2 p, by linarith, by linarith⟩
  choose q q0 q1 q2 using this
  refine ⟨fun i => 2 * (4 * (9 * ρ i)), q, fun i => by linarith [ρ0 i],
    by simpa using ((t0.const_mul 9).const_mul 4).const_mul 2, q0, fun i t ht => ?_, ?_⟩
  · have := q0 i
    rw [show t * (2 * (4 * (9 * ρ i))) = 72 * t * ρ i by ring]
    refine IsBuiltFromBoundedLadders.mono (up i _ (by linarith)) (add_le_add le_rfl ((le_div_iff₀ (by positivity)).2 ?_))
    have : 72 ^ 2 * C * (4 ^ i * q i * e i) ≤ 1 := by
      nlinarith [q2 i, mul_le_mul_of_nonneg_right (le_self_pow₀ hC two_ne_zero) hu.le]
    nlinarith [sq_nonneg t]
  obtain ⟨n, n0, hn⟩ : ∃ n : ℕ, 0 < n ∧ (1 + log (n + 1)) / n ≤ u / 12 := by
    have a := ((tendsto_inv_atTop_zero.add (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero
      |>.comp (tendsto_atTop_add_const_right _ 1 tendsto_id))).comp tendsto_natCast_atTop_atTop)
    obtain ⟨n, b, c⟩ := ((eventually_gt_atTop 0).and
      (a.eventually_le_const (u := u / 12) (by simpa))).exists
    exact ⟨n, b, by simpa [add_div] using c⟩
  obtain ⟨δ, hδ, h2⟩ := h2 n 1 one_pos
  refine ⟨n, δ / 2, by positivity, ?_⟩
  filter_upwards [t0.eventually_lt_const (u := δ / 9) (by positivity),
    t0.eventually_lt_const (u := u / 100) (by positivity)] with i r1 r2 h
  have r0 := ρ0 i
  have q0 := q0 i
  have h := h3 _ _ _ _ _ _ _ (2 * n * log (card (Fin (4 ^ i * q i) → Bool)) + δ) (by positivity)
    (by simp; linarith) (by simpa) h
  have s := SwapLe.le .plain (zero ℚ) (τ := 1) (by rw [div_one]; exact up i 9 (by simp)) (by simp)
    (4 ^ i * q i)
  have h := le_row (Q := .plain) (v := zero ℚ) (μ := 18 * C * u) n0 r0.le fun r hr =>
    h2 (9 * ρ i) ⟨by positivity, by linarith⟩ _ r _ hr h
      ((HasComplexityLe.isBuiltFromBoundedLadders_of_hasComplexityLe s).mono (by push_cast; nlinarith [q2 i]))
  have l0 := Real.log_nonneg (show (1 : ℝ) ≤ n + 1 by simp)
  have h := three_shears (Matrix.ext fun _ _ => by simp [Matrix.mul_apply, swapArray, Matrix.one_apply])
    r0.le (by positivity) h
  have h : SwapLe (ρ i) (3 / 4 * e i) := HasComplexityLe.isBuiltFromBoundedLadders_of_hasComplexityLe <| HasComplexityLe.le_of_le_power (m := 4 ^ i * q i)
    (HasComplexityLe.le h (fun _ => by simp; nlinarith [q1 i]) fun _ => (power_swap _ _).symm) (by positivity)
    (le_swap ℚ .plain _ 1 _ Bool one_pos)
  linarith [lo i _ h, he i]

end GaussianFoundations.Cost
end
end

-- Zeros/RiemannZeta/ExponentialTestFunction.lean
section
noncomputable section
namespace GaussianFoundations.Zeros.Zeta
open Complex Filter Topology Set MeasureTheory LFun
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
variable {s : ℂ} {ξ d : ℝ} {a : ℝ → ℂ}

def rampExponential (s : ℂ) (ξ : ℝ) : ℂ := (max ξ 0 : ℝ) * exp (-s * ξ)

theorem continuous_rampExponential : Continuous (rampExponential s) := by unfold rampExponential; fun_prop

theorem norm_rampExponential : ‖rampExponential s ξ‖ = max ξ 0 * Real.exp (-s.re * ξ) := by simp [rampExponential, norm_exp]

theorem expTestFunction_mul_exp (z : ℂ) : rampExponential s ξ * exp (z * ξ) = rampExponential (s - z) ξ := by rw [rampExponential, rampExponential, mul_assoc, ← exp_add]; ring_nf

theorem rampExponential_eq_indicator : rampExponential s = (Ioi 0).indicator fun ξ : ℝ => ξ * exp (-s * ξ) := by
  ext ξ; obtain h | h := le_or_gt ξ 0
  · simp [rampExponential, h]
  · simp [rampExponential, h, h.le]

theorem integrable_rampExponential (p : 0 < s.re) : Integrable (rampExponential s) := by
  rw [rampExponential_eq_indicator, integrable_indicator_iff measurableSet_Ioi]
  exact (integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (by simp) (by simp) p).mono' (by fun_prop)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun ξ h => by simp [norm_exp, abs_of_pos h.out])

theorem integral_expTestFunction (p : 0 < s.re) : ∫ ξ, rampExponential s ξ = 1 / s ^ 2 := by
  have i := integrable_rampExponential p
  rw [rampExponential_eq_indicator, integrable_indicator_iff measurableSet_Ioi] at i
  have j := integrableOn_exp_mul_complex_Ioi (a := -s) (by simpa) 0
  have D (ξ : ℝ) : HasDerivAt (fun ξ : ℝ => ξ * exp (-s * ξ)) (exp (-s * ξ) - s * (ξ * exp (-s * ξ))) ξ :=
    ((hasDerivAt_id' _).fun_mul (hasDerivAt_const_mul (-s)).cexp).comp_ofReal.congr_deriv (by ring)
  have := integral_Ioi_of_hasDerivAt_of_tendsto' (fun ξ _ => D ξ) (j.sub (i.const_mul s))
    (tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (fun ξ _ => D ξ) (j.sub (i.const_mul s)) i)
  rw [integral_sub j (i.const_mul s), integral_const_mul, integral_exp_mul_complex_Ioi (by simpa)] at this
  rw [rampExponential_eq_indicator, integral_indicator measurableSet_Ioi, sq, ← div_div, eq_div_iff (ne_zero_of_re_pos p)]
  simp only [ofReal_zero, mul_zero, exp_zero] at this
  linear_combination -this

theorem vonMangoldt_smul_expTestFunction_eq_term (n : ℕ) : vonMangoldt n • (rampExponential s (Real.log n) * a (Real.log n)) =
    LSeries.term (fun k => vonMangoldt k * Real.log k * a (Real.log k)) s n := by
  obtain rfl | h := eq_or_ne n 0
  · simp
  rw [LSeries.term_of_ne_zero h, rampExponential, max_eq_left (by positivity), cpow_def_of_ne_zero (by simpa), natCast_log, neg_mul, exp_neg, real_smul]
  ring_nf

theorem eqOn_inv_smul_expTestFunction_k2 : EqOn (fun ξ => (1 - Real.exp (-2 * ξ))⁻¹ • (rampExponential s ξ * a ξ)) (fun ξ => a ξ * k2 s ξ) (Ioi 0) := fun ξ h => by
  simp [rampExponential, k2, h.out.le]; ring

theorem integrable_expTestFunction_mul (m : Measurable a) (b : ∀ ξ, ‖a ξ‖ ≤ d) (l : 1 < s.re) : Integrable (fun ξ => rampExponential s ξ * a ξ) primeMeasure := by
  refine integrable_primeMeasure.2 ⟨(dom_k2.integrable_mul m b (one_pos.trans l)).congr_fun eqOn_inv_smul_expTestFunction_k2.symm measurableSet_Ioi, ?_⟩
  refine (LSeriesSummable_of_abscissaOfAbsConv_lt_re (f := LSeries.logMul (LSeries.logMul (logCoeff a))) (s := s)
    (by simpa using abscissa_lt b l)).norm.congr fun n => ?_
  rw [logMul_logMul, ← vonMangoldt_smul_expTestFunction_eq_term, norm_smul, Real.norm_of_nonneg vonMangoldt_nonneg]

theorem integrable_expTestFunction_primeMeasure (l : 1 < s.re) : Integrable (rampExponential s) primeMeasure := by
  simpa using integrable_expTestFunction_mul (d := 1) measurable_one (by simp) l

theorem integral_expTestFunction_mul_eq_LSeries (m : Measurable a) (b : ∀ ξ, ‖a ξ‖ ≤ d) (l : 1 < s.re) :
    ∫ ξ, rampExponential s ξ * a ξ ∂primeMeasure = arch k2 a s + LSeries (fun k => vonMangoldt k * Real.log k * a (Real.log k)) s := by
  rw [integral_primeMeasure (integrable_expTestFunction_mul m b l), setIntegral_congr_fun measurableSet_Ioi eqOn_inv_smul_expTestFunction_k2, tsum_congr vonMangoldt_smul_expTestFunction_eq_term]; rfl

theorem norm_rho_sq (t : ℝ) : ‖(1 / 2 + t * I : ℂ)‖ ^ 2 = 1 / 4 + t ^ 2 := by rw [← normSq_eq_norm_sq, normSq_apply]; simp; ring

theorem norm_rho_pos (t : ℝ) : 0 < ‖(1 / 2 + t * I : ℂ)‖ := norm_pos_iff.2 (ne_zero_of_re_pos (by simp))

theorem summable_rho {m : ℝ → ℝ} (p : ∀ t, 0 ≤ m t) (h : Summable fun t => m t / (1 + t ^ 2)) :
    Summable fun t : ℝ => m t / ‖(1 / 2 + t * I : ℂ)‖ ^ 2 :=
  (h.mul_right 4).of_nonneg_of_le (fun t => by have := p t; positivity) fun t => by
    rw [norm_rho_sq, div_mul]; gcongr; exacts [p t, by linarith [sq_nonneg t]]

theorem hasSum_integral {F : ℝ → ℝ → ℂ} {f : ℝ → ℂ} {u v : ℝ → ℝ} (sum : Summable u) (i : Integrable v)
    (m : ∀ t, AEStronglyMeasurable (F t)) (le : ∀ t y, ‖F t y‖ ≤ u t * v y) (h : ∀ y, HasSum (F · y) (f y)) :
    HasSum (fun t => ∫ y, F t y) (∫ y, f y) := by
  have := sum.countable_support.to_subtype
  have z (t) (e : u t = 0) (y) : F t y = 0 := by simpa [e] using le t y
  exact (hasSum_subtype_iff_of_support_subset (s := u.support) fun t => mt fun e => by simp [z t e]).1 <|
    hasSum_integral_of_dominated_convergence (F := fun t : u.support => F t) (fun t y => u t * v y) (m ·) (fun t => .of_forall (le t))
      (.of_forall fun y => (sum.subtype _).mul_right _) (by simpa only [tsum_mul_right] using i.const_mul _)
      (.of_forall fun y => (hasSum_subtype_iff_of_support_subset (f := (F · y)) (s := u.support) fun t => mt (z t · y)).2 (h y))

end GaussianFoundations.Zeros.Zeta
end
end

