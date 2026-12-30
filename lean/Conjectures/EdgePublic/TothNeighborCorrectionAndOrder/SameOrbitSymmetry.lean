import Mathlib
import Conjectures.EdgePublic.TothNeighborCorrectionAndOrder.LayeredNetwork
import Conjectures.EdgePublic.TothNeighborCorrectionAndOrder.ClockCoupling
import Conjectures.EdgePublic.TothNeighborCorrectionAndOrder.TwoPointCoupling

/-!
# Symmetry (`same x y = same y x`) and Strict Positivity (`0 < same x y`)

This module proves `same_symm`: `same x y = same y x` via round-reversal involution `revRound` on
`EdgeCfg` restricted to the high-probability event `AllGood1` (at most 1 active bell per vertex per round).
-/

namespace TothNCO

open scoped BigOperators
open MeasureTheory
open Classical

noncomputable section

/-! ## Section 1: Segment-Permutation Algebra & Round-Reversal Symmetry -/

lemma segPerm_add {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (ω : SwCfg d L N hd) (a k₁ k₂ : ℕ) (h : a + (k₁ + k₂) ≤ numLayers d N) :
    segPerm hL hd ω a (k₁ + k₂) h =
      segPerm hL hd ω (a + k₁) k₂ (by omega) * segPerm hL hd ω a k₁ (by omega) := by
  induction k₂ with
  | zero =>
    simp [segPerm]
  | succ k₂ ih =>
    have heq : a + (k₁ + (k₂ + 1)) = a + (k₁ + k₂) + 1 := by omega
    have hidx : (⟨a + (k₁ + k₂), by omega⟩ : Fin (numLayers d N)) =
        ⟨a + k₁ + k₂, by omega⟩ := Fin.ext (by dsimp; omega)
    change layerPerm hL hd ω ⟨a + (k₁ + k₂), by omega⟩ * segPerm hL hd ω a (k₁ + k₂) (by omega) =
      (layerPerm hL hd ω ⟨a + k₁ + k₂, by omega⟩ * segPerm hL hd ω (a + k₁) k₂ (by omega)) *
        segPerm hL hd ω a k₁ (by omega)
    rw [ih (by omega), hidx, mul_assoc]

private lemma segPerm_eq_of_eq {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (ω : SwCfg d L N hd)
    {a₁ a₂ k₁ k₂ : ℕ} (ha : a₁ = a₂) (hk : k₁ = k₂)
    (h₁ : a₁ + k₁ ≤ numLayers d N) (h₂ : a₂ + k₂ ≤ numLayers d N) :
    segPerm hL hd ω a₁ k₁ h₁ = segPerm hL hd ω a₂ k₂ h₂ := by
  subst ha; subst hk; rfl

/-- One-round torus permutation for round `r : Fin N`. -/
def roundPerm {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (ωe : EdgeCfg d L N hd) (r : Fin N) : Equiv.Perm (Tor d L) :=
  segPerm hL hd (mkSwCfg ωe (fun _ => false)) (2 * d * r.val) (2 * d)
    (by unfold numLayers; nlinarith [r.isLt])

/-- Event that every torus site experiences at most one active edge switch per round. -/
def AllGood1 {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (ωe : EdgeCfg d L N hd) : Prop :=
  ∀ (r : Fin N) (v : Tor d L) (m₁ m₂ : Fin (2 * d)),
    ωe (edgeSwOf hL hd ⟨2 * d * r.val + m₁.val, by unfold numLayers; nlinarith [r.isLt, m₁.isLt]⟩ v) = true →
    ωe (edgeSwOf hL hd ⟨2 * d * r.val + m₂.val, by unfold numLayers; nlinarith [r.isLt, m₂.isLt]⟩ v) = true →
    m₁ = m₂

/-- On `AllGood1 ωe`, every single-round permutation `roundPerm ωe r` is an involution! -/
lemma roundPerm_invol_of_AllGood1 {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    {ωe : EdgeCfg d L N hd} (hG : AllGood1 hL hd ωe) (r : Fin N) :
    (roundPerm hL hd ωe r)⁻¹ = roundPerm hL hd ωe r := by
  let ω := mkSwCfg ωe (fun _ => false)
  let sOf : Fin (2 * d) → Fin (numLayers d N) := fun m =>
    ⟨2 * d * r.val + m.val, by unfold numLayers; nlinarith [r.isLt, m.isLt]⟩
  have hlayer_false : ∀ (m : Fin (2 * d)) (v : Tor d L),
      ωe (edgeSwOf hL hd (sOf m) v) = false → layerPerm hL hd ω (sOf m) v = v := by
    intro m v hf; simp [layerPerm, ω, mkSwCfg, hf]
  have hlayer_true : ∀ (m : Fin (2 * d)) (v : Tor d L),
      ωe (edgeSwOf hL hd (sOf m) v) = true →
      layerPerm hL hd ω (sOf m) v = mate (layerM hd (sOf m)) v := by
    intro m v ht; simp [layerPerm, ω, mkSwCfg, ht]
  have hseg_fixed : ∀ (a k : ℕ) (hk : 2 * d * r.val + a + k ≤ 2 * d * (r.val + 1)) (v : Tor d L),
      (∀ m : Fin (2 * d), a ≤ m.val → m.val < a + k → ωe (edgeSwOf hL hd (sOf m) v) = false) →
      segPerm hL hd ω (2 * d * r.val + a) k (by unfold numLayers; nlinarith [r.isLt]) v = v := by
    intro a k; induction k with
    | zero => intro _ v _; simp [segPerm]
    | succ k ih =>
      intro hk v hall
      change layerPerm hL hd ω ⟨2 * d * r.val + a + k, _⟩
        (segPerm hL hd ω (2 * d * r.val + a) k _ v) = v
      rw [ih (by omega) v (fun m hm1 hm2 => hall m hm1 (by omega))]
      have hr2d : 2 * d * (r.val + 1) = 2 * d * r.val + 2 * d := by ring
      let m_k : Fin (2 * d) := ⟨a + k, by omega⟩
      have hs_eq : (⟨2 * d * r.val + a + k, by unfold numLayers; nlinarith [r.isLt]⟩ : Fin (numLayers d N)) =
          sOf m_k := Fin.ext (by dsimp only [sOf, m_k]; omega)
      rw [hs_eq]
      exact hlayer_false m_k v (hall m_k (by dsimp only [m_k]; omega) (by dsimp only [m_k]; omega))
  have htrace : ∀ v : Tor d L, roundPerm hL hd ωe r (roundPerm hL hd ωe r v) = v := by
    intro v
    by_cases hex : ∃ m : Fin (2 * d), ωe (edgeSwOf hL hd (sOf m) v) = true
    · obtain ⟨m₀, hm₀⟩ := hex
      set w := mate (layerM hd (sOf m₀)) v
      have hm₀w : ωe (edgeSwOf hL hd (sOf m₀) w) = true := by
        dsimp only [w]; rw [edgeSwOf_mate]; exact hm₀
      have hother_v : ∀ m : Fin (2 * d), m ≠ m₀ → ωe (edgeSwOf hL hd (sOf m) v) = false := by
        intro m hne; cases h : ωe (edgeSwOf hL hd (sOf m) v)
        · rfl
        · exfalso; exact hne (hG r v m m₀ h hm₀)
      have hother_w : ∀ m : Fin (2 * d), m ≠ m₀ → ωe (edgeSwOf hL hd (sOf m) w) = false := by
        intro m hne; cases h : ωe (edgeSwOf hL hd (sOf m) w)
        · rfl
        · exfalso; exact hne (hG r w m m₀ h hm₀w)
      have heval : ∀ (u : Tor d L),
          ωe (edgeSwOf hL hd (sOf m₀) u) = true →
          (∀ m : Fin (2 * d), m ≠ m₀ → ωe (edgeSwOf hL hd (sOf m) u) = false) →
          (∀ m : Fin (2 * d), m ≠ m₀ → ωe (edgeSwOf hL hd (sOf m) (mate (layerM hd (sOf m₀)) u)) = false) →
          roundPerm hL hd ωe r u = mate (layerM hd (sOf m₀)) u := by
        intro u hu ho1 ho2
        unfold roundPerm
        have hlen1 : 2 * d = (m₀.val + 1) + (2 * d - (m₀.val + 1)) := by omega
        have hsplit : segPerm hL hd ω (2 * d * r.val) (2 * d) (by unfold numLayers; nlinarith [r.isLt]) =
            segPerm hL hd ω (2 * d * r.val + (m₀.val + 1)) (2 * d - (m₀.val + 1)) (by unfold numLayers; nlinarith [r.isLt]) *
              segPerm hL hd ω (2 * d * r.val) (m₀.val + 1) (by unfold numLayers; nlinarith [r.isLt]) := by
          have h1 := segPerm_add hL hd ω (2 * d * r.val) (m₀.val + 1) (2 * d - (m₀.val + 1))
            (by unfold numLayers; nlinarith [r.isLt])
          exact (segPerm_eq_of_eq hL hd ω rfl hlen1 _ _).trans h1
        change segPerm hL hd ω (2 * d * r.val) (2 * d) _ u = _
        rw [hsplit, Equiv.Perm.mul_apply]
        have hr2d : 2 * d * (r.val + 1) = 2 * d * r.val + 2 * d := by ring
        have hfirst : segPerm hL hd ω (2 * d * r.val) (m₀.val + 1) (by unfold numLayers; nlinarith [r.isLt]) u =
            mate (layerM hd (sOf m₀)) u := by
          change layerPerm hL hd ω ⟨2 * d * r.val + m₀.val, _⟩
            (segPerm hL hd ω (2 * d * r.val) m₀.val _ u) = _
          have h0 : segPerm hL hd ω (2 * d * r.val + 0) m₀.val (by unfold numLayers; nlinarith [r.isLt]) u = u :=
            hseg_fixed 0 m₀.val (by omega) u (fun m _ hm2 => ho1 m (fun heq => by subst heq; omega))
          have h0' : segPerm hL hd ω (2 * d * r.val) m₀.val (by unfold numLayers; nlinarith [r.isLt]) u = u := by
            simpa using h0
          rw [h0']; exact hlayer_true m₀ u hu
        rw [hfirst]
        exact hseg_fixed (m₀.val + 1) (2 * d - (m₀.val + 1)) (by omega) _
          (fun m hm1 _ => ho2 m (fun heq => by subst heq; omega))
      have hv_to_w : roundPerm hL hd ωe r v = w := heval v hm₀ hother_v hother_w
      have hw_to_v : roundPerm hL hd ωe r w = v := by
        have hmate_w : mate (layerM hd (sOf m₀)) w = v := mate_invol hL _ v
        have h1 := heval w hm₀w hother_w (by rw [hmate_w]; exact hother_v)
        rwa [hmate_w] at h1
      rw [hv_to_w, hw_to_v]
    · push Not at hex
      have hall : ∀ m : Fin (2 * d), ωe (edgeSwOf hL hd (sOf m) v) = false :=
        fun m => Bool.eq_false_iff.mpr (hex m)
      have hfix : roundPerm hL hd ωe r v = v := by
        unfold roundPerm
        have hr2d : 2 * d * (r.val + 1) = 2 * d * r.val + 2 * d := by ring
        have h0 := hseg_fixed 0 (2 * d) (by omega) v (fun m _ _ => hall m)
        simpa using h0
      rw [hfix, hfix]
  exact Equiv.ext fun v => by rw [Equiv.Perm.inv_eq_iff_eq]; exact (htrace v).symm

/-- Layer index reversing the round index `r ↦ N - 1 - r` while preserving `m ∈ Fin (2 * d)`. -/
def revLayer {d N : ℕ} (hd : 0 < d) (s : Fin (numLayers d N)) : Fin (numLayers d N) :=
  ⟨2 * d * (N - 1 - s.val / (2 * d)) + s.val % (2 * d), by
    have hlt : s.val < 2 * d * N := s.isLt
    have hN1 : 1 ≤ N := by
      by_contra h0; push Not at h0
      have hN0 : N = 0 := by omega
      subst hN0; simp at hlt
    have hmod : s.val % (2 * d) < 2 * d := Nat.mod_lt _ (by omega)
    have hsub : (N - 1 - s.val / (2 * d)) + 1 ≤ N :=
      Nat.add_le_of_le_sub hN1 (Nat.sub_le (N - 1) _)
    unfold numLayers; nlinarith⟩

lemma layerM_revLayer {d N : ℕ} (hd : 0 < d) (s : Fin (numLayers d N)) :
    layerM hd (revLayer hd s) = layerM hd s := by
  apply Fin.ext; simp only [layerM, revLayer]
  rw [Nat.mul_add_mod, Nat.mod_mod]

lemma revLayer_invol {d N : ℕ} (hd : 0 < d) (s : Fin (numLayers d N)) :
    revLayer hd (revLayer hd s) = s := by
  apply Fin.ext; simp only [revLayer]
  have h2d : 0 < 2 * d := by omega
  have hlt : s.val < 2 * d * N := s.isLt
  have hdiv : s.val / (2 * d) < N := Nat.div_lt_of_lt_mul (by linarith)
  have hmod : s.val % (2 * d) < 2 * d := Nat.mod_lt _ h2d
  have hdiv_rev : (2 * d * (N - 1 - s.val / (2 * d)) + s.val % (2 * d)) / (2 * d) = N - 1 - s.val / (2 * d) := by
    rw [Nat.mul_add_div h2d, Nat.div_eq_of_lt hmod, add_zero]
  have hmod_rev : (2 * d * (N - 1 - s.val / (2 * d)) + s.val % (2 * d)) % (2 * d) = s.val % (2 * d) := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hmod]
  have hss : N - 1 - (N - 1 - s.val / (2 * d)) = s.val / (2 * d) :=
    Nat.sub_sub_self (Nat.le_sub_one_of_lt hdiv)
  rw [hdiv_rev, hmod_rev, hss]
  exact Nat.div_add_mod s.val (2 * d)

/-- Round-reversing involution on `EdgeSw d L N hd`. -/
def revSw {d L N : ℕ} {hd : 0 < d} : EdgeSw d L N hd ≃ EdgeSw d L N hd where
  toFun e := ⟨(revLayer hd e.1.1, e.1.2), by rw [layerM_revLayer]; exact e.2⟩
  invFun e := ⟨(revLayer hd e.1.1, e.1.2), by rw [layerM_revLayer]; exact e.2⟩
  left_inv e := Subtype.ext (Prod.ext (revLayer_invol hd e.1.1) rfl)
  right_inv e := Subtype.ext (Prod.ext (revLayer_invol hd e.1.1) rfl)

/-- Round-reversing involution on `EdgeCfg d L N hd`. -/
def revRound {d L N : ℕ} {hd : 0 < d} (ωe : EdgeCfg d L N hd) : EdgeCfg d L N hd :=
  fun e => ωe (revSw e)

lemma revRound_invol {d L N : ℕ} {hd : 0 < d} (ωe : EdgeCfg d L N hd) :
    revRound (revRound ωe) = ωe := by
  funext e; simp only [revRound]; congr 1; exact revSw.left_inv e

lemma edgeMass_revRound {d L N : ℕ} [NeZero L] {hd : 0 < d} (β : ℝ) (ωe : EdgeCfg d L N hd) :
    edgeMass β (revRound ωe) = edgeMass β ωe := by
  unfold edgeMass revRound
  exact Equiv.prod_comp revSw (fun e => if ωe e then pEdge β N else 1 - pEdge β N)

lemma revLayer_round_m {d N : ℕ} (hd : 0 < d) (r : Fin N) (m : Fin (2 * d)) :
    revLayer hd (⟨2 * d * r.val + m.val, by unfold numLayers; nlinarith [r.isLt, m.isLt]⟩ : Fin (numLayers d N)) =
      (⟨2 * d * (N - 1 - r.val) + m.val, by
        have hsub : (N - 1 - r.val) + 1 ≤ N := by omega
        unfold numLayers; nlinarith [m.isLt]⟩ : Fin (numLayers d N)) := by
  apply Fin.ext; simp only [revLayer]
  have h2d : 0 < 2 * d := by omega
  rw [Nat.mul_add_div h2d, Nat.div_eq_of_lt m.isLt, add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt m.isLt]

lemma edgeSwOf_revLayer {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (s : Fin (numLayers d N)) (v : Tor d L) :
    revSw (edgeSwOf hL hd s v) = edgeSwOf hL hd (revLayer hd s) v := by
  apply Subtype.ext; unfold edgeSwOf revSw
  simp only [Equiv.coe_fn_mk, layerM_revLayer]
  split_ifs <;> rfl

lemma AllGood1_revRound {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    {ωe : EdgeCfg d L N hd} (hG : AllGood1 hL hd ωe) :
    AllGood1 hL hd (revRound ωe) := by
  intro r v m₁ m₂ h1 h2
  dsimp only [revRound] at h1 h2
  rw [edgeSwOf_revLayer, revLayer_round_m] at h1 h2
  exact hG ⟨N - 1 - r.val, by omega⟩ v m₁ m₂ h1 h2

lemma roundPerm_revRound {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (ωe : EdgeCfg d L N hd) (r : Fin N) :
    roundPerm hL hd (revRound ωe) r = roundPerm hL hd ωe ⟨N - 1 - r.val, by omega⟩ := by
  unfold roundPerm
  have haux : ∀ (k : ℕ) (hk : k ≤ 2 * d),
      segPerm hL hd (mkSwCfg (revRound ωe) (fun _ => false)) (2 * d * r.val) k
        (by unfold numLayers; nlinarith [r.isLt]) =
      segPerm hL hd (mkSwCfg ωe (fun _ => false)) (2 * d * (N - 1 - r.val)) k
        (by
          have hsub : (N - 1 - r.val) + 1 ≤ N := by omega
          unfold numLayers; nlinarith) := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      change layerPerm hL hd (mkSwCfg (revRound ωe) (fun _ => false)) ⟨2 * d * r.val + k, _⟩ *
          segPerm hL hd (mkSwCfg (revRound ωe) (fun _ => false)) (2 * d * r.val) k _ =
        layerPerm hL hd (mkSwCfg ωe (fun _ => false)) ⟨2 * d * (N - 1 - r.val) + k, _⟩ *
          segPerm hL hd (mkSwCfg ωe (fun _ => false)) (2 * d * (N - 1 - r.val)) k _
      rw [ih (by omega)]; congr 1
      apply Equiv.ext; intro v
      have hlm : layerM hd (⟨2 * d * r.val + k, by unfold numLayers; nlinarith [r.isLt]⟩ : Fin (numLayers d N)) =
          layerM hd (⟨2 * d * (N - 1 - r.val) + k, by
            have hsub : (N - 1 - r.val) + 1 ≤ N := by omega
            unfold numLayers; nlinarith⟩ : Fin (numLayers d N)) := by
        rw [← revLayer_round_m hd r ⟨k, by omega⟩, layerM_revLayer]
      simp only [layerPerm, Equiv.coe_fn_mk, mkSwCfg, Sum.elim_inl, revRound,
        edgeSwOf_revLayer, revLayer_round_m hd r ⟨k, by omega⟩, hlm]; rfl
  exact haux (2 * d) le_rfl

/-- On `AllGood1 ωe`, `edgeTorusPerm (revRound ωe) = (edgeTorusPerm ωe)⁻¹` globally on `Tor d L`! -/
theorem edgeTorusPerm_revRound_eq_inv {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    {ωe : EdgeCfg d L N hd} (hG : AllGood1 hL hd ωe) :
    edgeTorusPerm hL hd (revRound ωe) = (edgeTorusPerm hL hd ωe)⁻¹ := by
  have haux : ∀ (k : ℕ) (hk : k ≤ N),
      segPerm hL hd (mkSwCfg (revRound ωe) (fun _ => false)) 0 (2 * d * k)
        (by unfold numLayers; nlinarith) =
      (segPerm hL hd (mkSwCfg ωe (fun _ => false)) (2 * d * (N - k)) (2 * d * k)
        (by
          have hsub : (N - k) + k = N := by omega
          unfold numLayers; nlinarith))⁻¹ := by
    intro k; induction k with
    | zero => intro _; simp [segPerm]
    | succ k ih =>
      intro hk
      have hsub1 : (N - (k + 1)) + (k + 1) = N := by omega
      have hsub0 : (N - k) + k = N := by omega
      have h1 := segPerm_add hL hd (mkSwCfg (revRound ωe) (fun _ => false)) 0 (2 * d * k) (2 * d)
        (by unfold numLayers; nlinarith)
      have h2 := segPerm_add hL hd (mkSwCfg ωe (fun _ => false)) (2 * d * (N - (k + 1))) (2 * d) (2 * d * k)
        (by unfold numLayers; nlinarith)
      have hlen : 2 * d * (k + 1) = 2 * d * k + 2 * d := by ring
      have hlen2 : 2 * d * (k + 1) = 2 * d + 2 * d * k := by ring
      have hstart : 2 * d * (N - (k + 1)) + 2 * d = 2 * d * (N - k) := by
        have : N - (k + 1) + 1 = N - k := by omega
        calc 2 * d * (N - (k + 1)) + 2 * d = 2 * d * (N - (k + 1) + 1) := by ring
          _ = 2 * d * (N - k) := by rw [this]
      have hL_eq : segPerm hL hd (mkSwCfg (revRound ωe) (fun _ => false)) 0 (2 * d * (k + 1))
            (by unfold numLayers; nlinarith) =
          roundPerm hL hd (revRound ωe) ⟨k, by omega⟩ *
            segPerm hL hd (mkSwCfg (revRound ωe) (fun _ => false)) 0 (2 * d * k)
              (by unfold numLayers; nlinarith) := by
        unfold roundPerm
        calc segPerm hL hd (mkSwCfg (revRound ωe) (fun _ => false)) 0 (2 * d * (k + 1)) _
            = segPerm hL hd (mkSwCfg (revRound ωe) (fun _ => false)) 0 (2 * d * k + 2 * d) _ :=
              segPerm_eq_of_eq hL hd _ rfl hlen _ _
          _ = segPerm hL hd (mkSwCfg (revRound ωe) (fun _ => false)) (0 + 2 * d * k) (2 * d) _ *
                segPerm hL hd (mkSwCfg (revRound ωe) (fun _ => false)) 0 (2 * d * k) _ := h1
          _ = _ := by
              congr 1; exact segPerm_eq_of_eq hL hd _ (zero_add _) rfl _ _
      have hR_eq : segPerm hL hd (mkSwCfg ωe (fun _ => false)) (2 * d * (N - (k + 1))) (2 * d * (k + 1))
            (by unfold numLayers; nlinarith) =
          segPerm hL hd (mkSwCfg ωe (fun _ => false)) (2 * d * (N - k)) (2 * d * k)
            (by unfold numLayers; nlinarith) *
            roundPerm hL hd ωe ⟨N - 1 - k, by omega⟩ := by
        have hidx : 2 * d * (N - (k + 1)) = 2 * d * (N - 1 - k) := by congr 1; omega
        unfold roundPerm
        calc segPerm hL hd (mkSwCfg ωe (fun _ => false)) (2 * d * (N - (k + 1))) (2 * d * (k + 1)) _
            = segPerm hL hd (mkSwCfg ωe (fun _ => false)) (2 * d * (N - (k + 1))) (2 * d + 2 * d * k) _ :=
              segPerm_eq_of_eq hL hd _ rfl hlen2 _ _
          _ = segPerm hL hd (mkSwCfg ωe (fun _ => false)) (2 * d * (N - (k + 1)) + 2 * d) (2 * d * k) _ *
                segPerm hL hd (mkSwCfg ωe (fun _ => false)) (2 * d * (N - (k + 1))) (2 * d) _ := h2
          _ = _ := by
              congr 1
              · exact segPerm_eq_of_eq hL hd _ hstart rfl _ _
              · exact segPerm_eq_of_eq hL hd _ hidx rfl _ _
      rw [hL_eq, hR_eq, mul_inv_rev, ih (by omega), roundPerm_revRound hL hd ωe ⟨k, by omega⟩,
        roundPerm_invol_of_AllGood1 hL hd hG ⟨N - 1 - k, by omega⟩]
  have hfin := haux N le_rfl
  simp only [Nat.sub_self, Nat.mul_zero] at hfin
  exact hfin

/-- Elementary union bound on `edgeProb (¬ AllGood1) ≤ 4 * d^2 * L^d * β^2 / N`. -/
lemma edgeProb_not_AllGood1_le {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β : ℝ} (hβ : 0 < β) :
    (∑ ωe : EdgeCfg d L N hd, if ¬ AllGood1 hL hd ωe then edgeMass β ωe else 0) ≤
      4 * (d : ℝ) ^ 2 * (L : ℝ) ^ d * β ^ 2 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hp_le : pEdge β N ≤ β / (N : ℝ) := by
    unfold pEdge; rw [neg_div]; linarith [Real.add_one_le_exp (-(β / (N : ℝ)))]
  have hp_nn : 0 ≤ pEdge β N := by
    unfold pEdge; rw [neg_div]
    linarith [Real.exp_le_one_iff.mpr (show -(β / (N : ℝ)) ≤ 0 by have := div_pos hβ hNpos; linarith)]
  have h1p_nn : 0 ≤ 1 - pEdge β N := by unfold pEdge; rw [neg_div]; linarith [Real.exp_pos (-(β / (N : ℝ)))]
  have hem_nn : ∀ ωe : EdgeCfg d L N hd, 0 ≤ edgeMass β ωe := fun ωe =>
    Finset.prod_nonneg (fun e _ => by split_ifs <;> assumption)
  have hpair_prob : ∀ (e₁ e₂ : EdgeSw d L N hd), e₁ ≠ e₂ →
      (∑ ωe : EdgeCfg d L N hd, if ωe e₁ = true ∧ ωe e₂ = true then edgeMass β ωe else 0) =
      (pEdge β N) ^ 2 := by
    intro e₁ e₂ hne
    let g : EdgeSw d L N hd → Bool → ℝ := fun e b =>
      if e = e₁ ∨ e = e₂ then (if b = true then pEdge β N else 0)
      else (if b then pEdge β N else 1 - pEdge β N)
    trans ∑ ωe : EdgeCfg d L N hd, ∏ e : EdgeSw d L N hd, g e (ωe e)
    · apply Finset.sum_congr rfl; intro ωe _
      by_cases h12 : ωe e₁ = true ∧ ωe e₂ = true
      · simp only [h12]; unfold edgeMass
        apply Finset.prod_congr rfl; intro e _
        by_cases he : e = e₁ ∨ e = e₂
        · rcases he with rfl | rfl <;> simp [g, h12.1, h12.2]
        · simp [g, he]
      · simp only [h12, ite_false]; symm
        by_cases h1 : ωe e₁ = true
        · have h2 : ωe e₂ = false := Bool.eq_false_iff.mpr (fun ht => h12 ⟨h1, ht⟩)
          exact Finset.prod_eq_zero (Finset.mem_univ e₂) (by simp [g, h2])
        · have h1f : ωe e₁ = false := Bool.eq_false_iff.mpr h1
          exact Finset.prod_eq_zero (Finset.mem_univ e₁) (by simp [g, h1f])
    · rw [← Fintype.prod_sum]
      have hfact : ∀ e : EdgeSw d L N hd, (∑ b : Bool, g e b) =
          if e = e₁ ∨ e = e₂ then pEdge β N else 1 := by
        intro e; simp only [Fintype.sum_bool, g]
        by_cases he : e = e₁ ∨ e = e₂
        · simp [he]
        · simp [he]
      simp_rw [hfact]
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      have hcard : (Finset.univ.filter (fun e : EdgeSw d L N hd => e = e₁ ∨ e = e₂)).card = 2 := by
        have hset : Finset.univ.filter (fun e : EdgeSw d L N hd => e = e₁ ∨ e = e₂) = {e₁, e₂} := by
          ext e; simp
        rw [hset, Finset.card_pair hne]
      rw [hcard]
  have hpt : ∀ ωe : EdgeCfg d L N hd,
      (if ¬ AllGood1 hL hd ωe then edgeMass β ωe else 0) ≤
      ∑ r : Fin N, ∑ v : Tor d L, ∑ m₁ : Fin (2 * d), ∑ m₂ : Fin (2 * d),
        if m₁ ≠ m₂ ∧
           ωe (edgeSwOf hL hd ⟨2 * d * r.val + m₁.val, by unfold numLayers; nlinarith [r.isLt, m₁.isLt]⟩ v) = true ∧
           ωe (edgeSwOf hL hd ⟨2 * d * r.val + m₂.val, by unfold numLayers; nlinarith [r.isLt, m₂.isLt]⟩ v) = true
        then edgeMass β ωe else 0 := by
    intro ωe
    by_cases hG : AllGood1 hL hd ωe
    · simp only [hG, not_true_eq_false, ite_false]
      exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
        Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> [exact hem_nn ωe; exact le_rfl]))))
    · simp only [hG, not_false_eq_true, ite_true]
      unfold AllGood1 at hG; push Not at hG
      obtain ⟨r₀, v₀, m₁₀, m₂₀, ht1, ht2, hne⟩ := hG
      have hnn : ∀ r : Fin N, 0 ≤ ∑ v : Tor d L, ∑ m₁ : Fin (2 * d), ∑ m₂ : Fin (2 * d),
          if m₁ ≠ m₂ ∧
             ωe (edgeSwOf hL hd ⟨2 * d * r.val + m₁.val, by unfold numLayers; nlinarith [r.isLt, m₁.isLt]⟩ v) = true ∧
             ωe (edgeSwOf hL hd ⟨2 * d * r.val + m₂.val, by unfold numLayers; nlinarith [r.isLt, m₂.isLt]⟩ v) = true
          then edgeMass β ωe else 0 := fun _ => Finset.sum_nonneg (fun _ _ =>
            Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> [exact hem_nn ωe; exact le_rfl])))
      refine le_trans ?_ (Finset.single_le_sum (fun r _ => hnn r) (Finset.mem_univ r₀))
      refine le_trans ?_ (Finset.single_le_sum (fun v _ => Finset.sum_nonneg (fun _ _ =>
        Finset.sum_nonneg (fun _ _ => by split_ifs <;> [exact hem_nn ωe; exact le_rfl]))) (Finset.mem_univ v₀))
      refine le_trans ?_ (Finset.single_le_sum (fun m₁ _ => Finset.sum_nonneg (fun _ _ => by
        split_ifs <;> [exact hem_nn ωe; exact le_rfl])) (Finset.mem_univ m₁₀))
      refine le_trans ?_ (Finset.single_le_sum (fun m₂ _ => by
        split_ifs <;> [exact hem_nn ωe; exact le_rfl]) (Finset.mem_univ m₂₀))
      simp [hne, ht1, ht2]
  calc ∑ ωe : EdgeCfg d L N hd, (if ¬ AllGood1 hL hd ωe then edgeMass β ωe else 0)
      ≤ ∑ ωe : EdgeCfg d L N hd, ∑ r : Fin N, ∑ v : Tor d L, ∑ m₁ : Fin (2 * d), ∑ m₂ : Fin (2 * d),
          if m₁ ≠ m₂ ∧
             ωe (edgeSwOf hL hd ⟨2 * d * r.val + m₁.val, by unfold numLayers; nlinarith [r.isLt, m₁.isLt]⟩ v) = true ∧
             ωe (edgeSwOf hL hd ⟨2 * d * r.val + m₂.val, by unfold numLayers; nlinarith [r.isLt, m₂.isLt]⟩ v) = true
          then edgeMass β ωe else 0 := Finset.sum_le_sum (fun ωe _ => hpt ωe)
    _ = ∑ r : Fin N, ∑ v : Tor d L, ∑ m₁ : Fin (2 * d), ∑ m₂ : Fin (2 * d),
          ∑ ωe : EdgeCfg d L N hd,
            if m₁ ≠ m₂ ∧
               ωe (edgeSwOf hL hd ⟨2 * d * r.val + m₁.val, by unfold numLayers; nlinarith [r.isLt, m₁.isLt]⟩ v) = true ∧
               ωe (edgeSwOf hL hd ⟨2 * d * r.val + m₂.val, by unfold numLayers; nlinarith [r.isLt, m₂.isLt]⟩ v) = true
            then edgeMass β ωe else 0 := by
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro r _
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro v _
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro m₁ _
          rw [Finset.sum_comm]
    _ ≤ ∑ _r : Fin N, ∑ _v : Tor d L, ∑ _m₁ : Fin (2 * d), ∑ _m₂ : Fin (2 * d), (β / (N : ℝ)) ^ 2 := by
          apply Finset.sum_le_sum; intro r _
          apply Finset.sum_le_sum; intro v _
          apply Finset.sum_le_sum; intro m₁ _
          apply Finset.sum_le_sum; intro m₂ _
          by_cases hne : m₁ ≠ m₂
          · have hsw_ne : edgeSwOf hL hd (⟨2 * d * r.val + m₁.val, by unfold numLayers; nlinarith [r.isLt, m₁.isLt]⟩ : Fin (numLayers d N)) v ≠
                edgeSwOf hL hd (⟨2 * d * r.val + m₂.val, by unfold numLayers; nlinarith [r.isLt, m₂.isLt]⟩ : Fin (numLayers d N)) v := by
              intro heq
              have h1 := congrArg (fun e : EdgeSw d L N hd => e.1.1.val) heq
              have he1 : (edgeSwOf hL hd (⟨2 * d * r.val + m₁.val, by unfold numLayers; nlinarith [r.isLt, m₁.isLt]⟩ : Fin (numLayers d N)) v).1.1.val =
                  2 * d * r.val + m₁.val := by unfold edgeSwOf; split_ifs <;> rfl
              have he2 : (edgeSwOf hL hd (⟨2 * d * r.val + m₂.val, by unfold numLayers; nlinarith [r.isLt, m₂.isLt]⟩ : Fin (numLayers d N)) v).1.1.val =
                  2 * d * r.val + m₂.val := by unfold edgeSwOf; split_ifs <;> rfl
              rw [he1, he2] at h1
              exact hne (Fin.ext (by omega))
            have hif : ∀ ωe : EdgeCfg d L N hd,
                (if m₁ ≠ m₂ ∧
                   ωe (edgeSwOf hL hd (⟨2 * d * r.val + m₁.val, by unfold numLayers; nlinarith [r.isLt, m₁.isLt]⟩ : Fin (numLayers d N)) v) = true ∧
                   ωe (edgeSwOf hL hd (⟨2 * d * r.val + m₂.val, by unfold numLayers; nlinarith [r.isLt, m₂.isLt]⟩ : Fin (numLayers d N)) v) = true
                 then edgeMass β ωe else 0) =
                (if ωe (edgeSwOf hL hd (⟨2 * d * r.val + m₁.val, by unfold numLayers; nlinarith [r.isLt, m₁.isLt]⟩ : Fin (numLayers d N)) v) = true ∧
                   ωe (edgeSwOf hL hd (⟨2 * d * r.val + m₂.val, by unfold numLayers; nlinarith [r.isLt, m₂.isLt]⟩ : Fin (numLayers d N)) v) = true
                 then edgeMass β ωe else 0) := fun ωe => by simp [hne]
            rw [Finset.sum_congr rfl (fun ωe _ => hif ωe), hpair_prob _ _ hsw_ne]
            exact pow_le_pow_left₀ hp_nn hp_le 2
          · simp only [hne, false_and, ite_false, Finset.sum_const_zero]; positivity
    _ = 4 * (d : ℝ) ^ 2 * (L : ℝ) ^ d * β ^ 2 / (N : ℝ) := by
          simp only [Tor, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fun,
            ZMod.card, nsmul_eq_mul]
          push_cast; field_simp; ring

/-! ## Section 2: Proof of `same x y = same y x` -/

/-- Exact symmetry `same x y = same y x` for every `x, y : Fin d → ℤ`. -/
theorem same_symm {d : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β)
    (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (bells : ((Fin d → ℤ) × Fin d) → Ω → Finset ℝ)
    (hbells_ran : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    (hcount_m : ∀ e s t, Measurable (fun ω => ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card))
    (hcount_law : ∀ (n : ℕ) (edge : Fin n → ((Fin d → ℤ) × Fin d)) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, ((bells (edge i) ω).filter (fun u => a i < u ∧ u ≤ b i)).card = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)))
    (π : ℝ → Ω → Equiv.Perm (Fin d → ℤ))
    (hπm : ∀ t z, Measurable (fun ω => π t ω z))
    (hπdef : ∀ t : ℝ, 0 ≤ t → t ≤ β →
      μ {ω | ¬ (∀ u v, π t ω u = v ↔
        (∃ a : ℝ, a ≤ t ∧
          Relation.ReflTransGen (fun (p r : ℝ × (Fin d → ℤ)) =>
            p.1 < r.1 ∧
            (∀ e, touchesZ e p.2 → ∀ u ∈ bells e ω, p.1 < u → u < r.1 → False) ∧
            ∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = tipZ e) ∨ (p.2 = tipZ e ∧ r.2 = e.1))) (0, u) (a, v) ∧
          ∀ e, touchesZ e v → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))} = 0)
    (x y : Fin d → ℤ) :
    let orbit := fun ω k z => Nat.iterate (π β ω : (Fin d → ℤ) → (Fin d → ℤ)) k z
    let free := fun ω z => ∀ k : ℕ, 0 < k → orbit ω k z ≠ z
    (μ {ω | free ω x ∧ ∃ n : ℕ, 0 < n ∧ orbit ω n x = y}).toReal =
      (μ {ω | free ω y ∧ ∃ n : ℕ, 0 < n ∧ orbit ω n y = x}).toReal := by
  intro orbit free
  -- Finite-horizon symmetric event `F K M u v σ`:
  let F : ∀ {α : Type}, ℕ → ℕ → α → α → Equiv.Perm α → Prop :=
    fun {_} K M u v σ =>
      (∃ k, 1 ≤ k ∧ k ≤ K ∧ ((σ : _ → _)^[k]) u = v) ∧
      (∀ m, 1 ≤ m → m ≤ M → ((σ : _ → _)^[m]) u ≠ u) ∧
      (∀ m, 1 ≤ m → m ≤ M → ((σ : _ → _)^[m]) v ≠ v)
  have hF_inv : ∀ {α : Type} (K M : ℕ) (u v : α) (σ : Equiv.Perm α),
      F K M u v σ⁻¹ ↔ F K M v u σ := by
    intro α K M u v σ
    have hpow_inv : ∀ (k : ℕ) (a b : α), (((σ⁻¹ : Equiv.Perm α) : α → α)^[k]) a = b ↔ ((σ : α → α)^[k]) b = a := by
      intro k; induction k with
      | zero => intro a b; simp [eq_comm]
      | succ k ih =>
        intro a b
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply, Equiv.Perm.inv_eq_iff_eq]
        exact ih a (σ b)
    dsimp only [F]
    refine and_congr (exists_congr (fun k => and_congr_right (fun _ => and_congr_right (fun _ => hpow_inv k u v)))) ?_
    rw [and_comm]
    exact and_congr
      (forall_congr' (fun m => imp_congr_right (fun _ => imp_congr_right (fun _ => not_congr (hpow_inv m v v)))))
      (forall_congr' (fun m => imp_congr_right (fun _ => imp_congr_right (fun _ => not_congr (hpow_inv m u u)))))
  have horb_m : ∀ k z, Measurable (fun ω => orbit ω k z) := by
    intro k z; induction k with
    | zero => exact measurable_const
    | succ k ih =>
      intro S hS
      have heq : (fun ω => orbit ω (k + 1) z) ⁻¹' S =
          ⋃ w : Fin d → ℤ, ((fun ω => orbit ω k z) ⁻¹' {w} ∩ (fun ω => π β ω w) ⁻¹' S) := by
        ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
        constructor
        · intro h; refine ⟨orbit ω k z, rfl, ?_⟩; simpa [orbit, Function.iterate_succ_apply'] using h
        · rintro ⟨w, hw, hπ⟩; simpa [orbit, Function.iterate_succ_apply', hw] using hπ
      rw [heq]; exact MeasurableSet.iUnion (fun w => (ih (MeasurableSet.singleton w)).inter (hπm β w hS))
  have hF_meas : ∀ K M u v, MeasurableSet {ω | F K M u v (π β ω)} := by
    intro K M u v
    have heq : {ω | F K M u v (π β ω)} =
        (⋃ k ∈ Finset.Icc 1 K, (fun ω => orbit ω k u) ⁻¹' {v}) ∩
        (⋂ m ∈ Finset.Icc 1 M, ((fun ω => orbit ω m u) ⁻¹' {u})ᶜ) ∩
        (⋂ m ∈ Finset.Icc 1 M, ((fun ω => orbit ω m v) ⁻¹' {v})ᶜ) := by
      ext ω; simp [F, orbit, and_assoc]
    rw [heq]
    exact ((Finset.measurableSet_biUnion _ (fun k _ => horb_m k u (MeasurableSet.singleton v))).inter
      (Finset.measurableSet_biInter _ (fun m _ => (horb_m m u (MeasurableSet.singleton u)).compl))).inter
      (Finset.measurableSet_biInter _ (fun m _ => (horb_m m v (MeasurableSet.singleton v)).compl))
  -- Step 1: For EVERY fixed `K, M : ℕ`, `(μ {F K M x y (π β)}).toReal = (μ {F K M y x (π β)}).toReal`!
  have hKM_eq : ∀ K M : ℕ, (μ {ω | F K M x y (π β ω)}).toReal = (μ {ω | F K M y x (π β ω)}).toReal := by
    intro K M
    apply eq_of_abs_sub_le_all; intro δ hδ
    let K₁ := max K M
    let R_init : ℕ := Finset.univ.sup (fun i : Fin d => max (x i).natAbs (y i).natAbs)
    have hx_init : x ∈ cubeZ (0 : Fin d → ℤ) R_init := by
      rw [mem_cubeZ_zero_iff]; intro i
      have hle : (x i).natAbs ≤ R_init :=
        (le_max_left _ _).trans (Finset.le_sup (f := fun j : Fin d => max (x j).natAbs (y j).natAbs) (Finset.mem_univ i))
      omega
    have hy_init : y ∈ cubeZ (0 : Fin d → ℤ) R_init := by
      rw [mem_cubeZ_zero_iff]; intro i
      have hle : (y i).natAbs ≤ R_init :=
        (le_max_right _ _).trans (Finset.le_sup (f := fun j : Fin d => max (x j).natAbs (y j).natAbs) (Finset.mem_univ i))
      omega
    obtain ⟨T_sub, R_sub, _, _, hBox⟩ :=
      exists_box_orbit_coupling hd hβ Ω μ bells hbells_ran hcount_m hcount_law π hπdef R_init K₁ (by linarith : 0 < δ / 3)
    let R_box : ℕ := R_init + K₁ * T_sub * R_sub
    let L_val : ℕ := 2 * (R_box + 3)
    have hL_even : Even L_val := ⟨R_box + 3, by dsimp only [L_val]; ring⟩
    have hL_pos : 0 < L_val := by dsimp only [L_val]; omega
    have : NeZero L_val := ⟨hL_pos.ne'⟩
    have hRL_strict : 2 * (R_box + 2) < L_val := by dsimp only [L_val]; omega
    have hRL_box : 2 * R_box < L_val := by omega
    obtain ⟨N_coup, _, hBoxN⟩ := hBox hL_even hRL_strict
    let N_good : ℝ := 3 * (4 * (d : ℝ) ^ 2 * (L_val : ℝ) ^ d * β ^ 2) / δ
    let N_val : ℕ := max 1 (max (Nat.ceil N_coup) (Nat.ceil N_good))
    have hN_pos : 0 < N_val := by dsimp only [N_val]; omega
    have hN_coup : N_coup ≤ (N_val : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_left _ _) (le_max_right _ _))
    have hN_good : N_good ≤ (N_val : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _))
    have hAllG_err : (∑ ωe : EdgeCfg d L_val N_val hd, if ¬ AllGood1 hL_even hd ωe then edgeMass β ωe else 0) ≤ δ / 3 := by
      refine (edgeProb_not_AllGood1_le hL_even hd hN_pos hβ).trans ?_
      have hNpos : (0 : ℝ) < (N_val : ℝ) := Nat.cast_pos.mpr hN_pos
      rw [div_le_div_iff₀ hNpos (by norm_num)]
      have hmul := (div_le_iff₀ hδ).mp hN_good
      linarith
    obtain ⟨hdisc_all, G_pi, BadMeas, hGpi_zero, hBad_meas, hBad_prob, horb_agree⟩ := hBoxN hN_pos hN_coup
    let disc : Ω → EdgeCfg d L_val N_val hd := fun ω e =>
      decide (0 < ((bells (edgeOfSw e) ω).filter (fun u =>
        (roundOf e.1.1 : ℝ) * (β / (N_val : ℝ)) < u ∧
        u ≤ ((roundOf e.1.1 + 1 : ℕ) : ℝ) * (β / (N_val : ℝ)))).card)
    have happrox : ∀ (u v : Fin d → ℤ), u ∈ cubeZ (0 : Fin d → ℤ) R_init → v ∈ cubeZ (0 : Fin d → ℤ) R_init →
        |(μ {ω | F K M u v (π β ω)}).toReal -
         ∑ ωe : EdgeCfg d L_val N_val hd, if F K M (redT u) (redT v) (edgeTorusPerm hL_even hd ωe)
           then edgeMass β ωe else 0| ≤ δ / 3 := by
      intro u v hu hv
      have hu_box : u ∈ cubeZ (0 : Fin d → ℤ) R_box := by
        have hle : R_init ≤ R_box := Nat.le_add_right _ _
        rw [mem_cubeZ_zero_iff] at hu ⊢; intro i; have ⟨h1, h2⟩ := hu i; omega
      have hv_box : v ∈ cubeZ (0 : Fin d → ℤ) R_box := by
        have hle : R_init ≤ R_box := Nat.le_add_right _ _
        rw [mem_cubeZ_zero_iff] at hv ⊢; intro i; have ⟨h1, h2⟩ := hv i; omega
      let g_c : Ω → ℝ := Set.indicator {ω | F K M u v (π β ω)} (fun _ => 1)
      let f_d : Ω → ℝ := fun ω => if F K M (redT u) (redT v) (edgeTorusPerm hL_even hd (disc ω)) then 1 else 0
      have hfd_sum : f_d = fun ω => ∑ ωe : EdgeCfg d L_val N_val hd,
          Set.indicator {ω' | disc ω' = ωe} (fun _ => if F K M (redT u) (redT v) (edgeTorusPerm hL_even hd ωe) then (1 : ℝ) else 0) ω := by
        funext ω
        rw [Finset.sum_eq_single (disc ω) (fun ωe _ hne => Set.indicator_of_notMem (by simp [Ne.symm hne]) _)
          (fun h => absurd (Finset.mem_univ _) h)]
        rw [Set.indicator_of_mem (by simp)]
      have hfd_pair := integrable_and_integral_finset_sum μ (Finset.univ : Finset (EdgeCfg d L_val N_val hd))
        (fun ωe ω => Set.indicator {ω' | disc ω' = ωe} (fun _ => if F K M (redT u) (redT v) (edgeTorusPerm hL_even hd ωe) then (1 : ℝ) else 0) ω)
        (fun ωe _ => (integrable_const _).indicator (hdisc_all ωe).1)
      have hfd_int : Integrable f_d μ := by rw [hfd_sum]; exact hfd_pair.1
      have hfd_val : ∫ ω, f_d ω ∂μ = ∑ ωe : EdgeCfg d L_val N_val hd,
          if F K M (redT u) (redT v) (edgeTorusPerm hL_even hd ωe) then edgeMass β ωe else 0 := by
        rw [hfd_sum, hfd_pair.2]
        apply Finset.sum_congr rfl; intro ωe _
        rw [integral_indicator_const _ (hdisc_all ωe).1, smul_eq_mul, Measure.real, (hdisc_all ωe).2]
        split_ifs <;> ring
      have hgc_int : Integrable g_c μ := (integrable_const _).indicator (hF_meas K M u v)
      have hgc_val : ∫ ω, g_c ω ∂μ = (μ {ω | F K M u v (π β ω)}).toReal := by
        rw [integral_indicator_const _ (hF_meas K M u v), smul_eq_mul, mul_one]; rfl
      have hae : ∀ᵐ ω ∂μ, |g_c ω - f_d ω| ≤ Set.indicator BadMeas (fun _ => (1 : ℝ)) ω := by
        have hmem : ∀ᵐ ω ∂μ, ω ∈ G_pi := by rwa [ae_iff]
        filter_upwards [hmem] with ω hωpi
        by_cases hbad : ω ∈ BadMeas
        · rw [Set.indicator_of_mem hbad]
          have h1 : 0 ≤ g_c ω ∧ g_c ω ≤ 1 := by unfold g_c Set.indicator; split_ifs <;> constructor <;> norm_num
          have h2 : 0 ≤ f_d ω ∧ f_d ω ≤ 1 := by dsimp only [f_d]; split_ifs <;> constructor <;> norm_num
          rw [abs_le]; constructor <;> linarith
        · rw [Set.indicator_of_notMem hbad]
          have hiff : F K M u v (π β ω) ↔ F K M (redT u) (redT v) (edgeTorusPerm hL_even hd (disc ω)) := by
            have hbox_w : ∀ (w : Fin d → ℤ), w ∈ cubeZ (0 : Fin d → ℤ) R_init → ∀ j ≤ K₁,
                orbit ω j w ∈ cubeZ (0 : Fin d → ℤ) R_box ∧
                redT (L := L_val) (orbit ω j w) = ((edgeTorusPerm hL_even hd (disc ω) : Tor d L_val → Tor d L_val)^[j]) (redT w) := by
              intro w hw j hj
              obtain ⟨h1, h2⟩ := horb_agree ω hωpi hbad w hw j hj
              refine ⟨?_, h2⟩
              dsimp only [orbit] at h1 ⊢
              rw [mem_cubeZ_zero_iff] at h1 ⊢; intro i; have ⟨ha, hb⟩ := h1 i
              have hle : R_init + j * T_sub * R_sub ≤ R_box :=
                Nat.add_le_add_left (Nat.mul_le_mul_right R_sub (Nat.mul_le_mul_right T_sub hj)) R_init
              omega
            have heq_at : ∀ (w₁ w₂ : Fin d → ℤ), w₁ ∈ cubeZ (0 : Fin d → ℤ) R_init →
                w₂ ∈ cubeZ (0 : Fin d → ℤ) R_box → ∀ j ≤ K₁,
                (orbit ω j w₁ = w₂) ↔ (((edgeTorusPerm hL_even hd (disc ω) : Tor d L_val → Tor d L_val)^[j]) (redT w₁) = redT w₂) := by
              intro w₁ w₂ hw₁ hw₂ j hj
              obtain ⟨hmem, hred⟩ := hbox_w w₁ hw₁ j hj
              rw [← hred]; exact ⟨fun h => congrArg redT h, fun h => redT_inj_on_cubeZ hRL_box hmem hw₂ h⟩
            dsimp only [F]
            refine and_congr (exists_congr (fun k => and_congr_right (fun _ => and_congr_right (fun hk =>
              heq_at u v hu hv_box k (hk.trans (le_max_left _ _))))))
              (and_congr (forall_congr' (fun m => imp_congr_right (fun _ => imp_congr_right (fun hm =>
                not_congr (heq_at u u hu hu_box m (hm.trans (le_max_right _ _)))))))
                (forall_congr' (fun m => imp_congr_right (fun _ => imp_congr_right (fun hm =>
                  not_congr (heq_at v v hv hv_box m (hm.trans (le_max_right _ _))))))))
          have heq_val : g_c ω = f_d ω := by
            by_cases h : F K M u v (π β ω)
            · simp [g_c, f_d, h, hiff.mp h]
            · simp [g_c, f_d, h, mt hiff.mpr h]
          rw [heq_val, sub_self, abs_zero]
      calc |(μ {ω | F K M u v (π β ω)}).toReal -
              ∑ ωe : EdgeCfg d L_val N_val hd, if F K M (redT u) (redT v) (edgeTorusPerm hL_even hd ωe)
                then edgeMass β ωe else 0|
          = |∫ ω, (g_c ω - f_d ω) ∂μ| := by rw [integral_sub hgc_int hfd_int, hgc_val, hfd_val]
        _ ≤ ∫ ω, |g_c ω - f_d ω| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ ω, Set.indicator BadMeas (fun _ => (1 : ℝ)) ω ∂μ :=
            integral_mono_ae (hgc_int.sub hfd_int).abs ((integrable_const _).indicator hBad_meas) hae
        _ = (μ BadMeas).toReal := by rw [integral_indicator_const _ hBad_meas, smul_eq_mul, mul_one]; rfl
        _ ≤ δ / 3 := hBad_prob
    -- Compare the two discrete expectations using `revRound` on `AllGood1`:
    have hdisc_symm : |(∑ ωe : EdgeCfg d L_val N_val hd,
          if F K M (redT x) (redT y) (edgeTorusPerm hL_even hd ωe) then edgeMass β ωe else 0) -
        (∑ ωe : EdgeCfg d L_val N_val hd,
          if F K M (redT y) (redT x) (edgeTorusPerm hL_even hd ωe) then edgeMass β ωe else 0)| ≤ δ / 3 := by
      have hem_nn : ∀ ωe : EdgeCfg d L_val N_val hd, 0 ≤ edgeMass β ωe := fun ωe => by
        unfold edgeMass; apply Finset.prod_nonneg; intro e _
        have hNpos : (0 : ℝ) < (N_val : ℝ) := Nat.cast_pos.mpr hN_pos
        have hexp_pos : 0 < Real.exp (-(β / (N_val : ℝ))) := Real.exp_pos _
        have hexp_le1 : Real.exp (-(β / (N_val : ℝ))) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by have := div_pos hβ hNpos; linarith)
        unfold pEdge; rw [neg_div]; split_ifs <;> linarith
      let eRev : EdgeCfg d L_val N_val hd ≃ EdgeCfg d L_val N_val hd :=
        ⟨revRound, revRound, revRound_invol, revRound_invol⟩
      have hgood_eq : (∑ ωe : EdgeCfg d L_val N_val hd,
            if AllGood1 hL_even hd ωe ∧ F K M (redT x) (redT y) (edgeTorusPerm hL_even hd ωe) then edgeMass β ωe else 0) =
          (∑ ωe : EdgeCfg d L_val N_val hd,
            if AllGood1 hL_even hd ωe ∧ F K M (redT y) (redT x) (edgeTorusPerm hL_even hd ωe) then edgeMass β ωe else 0) := by
        rw [← Equiv.sum_comp eRev]
        apply Finset.sum_congr rfl; intro ωe _
        dsimp only [eRev, Equiv.coe_fn_mk]
        rw [edgeMass_revRound]
        have hGiff : AllGood1 hL_even hd (revRound ωe) ↔ AllGood1 hL_even hd ωe :=
          ⟨fun h => by simpa [revRound_invol] using AllGood1_revRound hL_even hd h,
           fun h => AllGood1_revRound hL_even hd h⟩
        by_cases hG : AllGood1 hL_even hd ωe
        · have hG' : AllGood1 hL_even hd (revRound ωe) := hGiff.mpr hG
          simp only [hG, hG', true_and, edgeTorusPerm_revRound_eq_inv hL_even hd hG, hF_inv]
        · have hG' : ¬ AllGood1 hL_even hd (revRound ωe) := mt hGiff.mp hG
          simp [hG, hG']
      have hsplit : ∀ (u v : Tor d L_val),
          (∑ ωe : EdgeCfg d L_val N_val hd, if F K M u v (edgeTorusPerm hL_even hd ωe) then edgeMass β ωe else 0) -
          (∑ ωe : EdgeCfg d L_val N_val hd, if AllGood1 hL_even hd ωe ∧ F K M u v (edgeTorusPerm hL_even hd ωe) then edgeMass β ωe else 0) =
          (∑ ωe : EdgeCfg d L_val N_val hd, if ¬ AllGood1 hL_even hd ωe ∧ F K M u v (edgeTorusPerm hL_even hd ωe) then edgeMass β ωe else 0) := by
        intro u v; rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro ωe _
        by_cases hG : AllGood1 hL_even hd ωe <;> by_cases hF : F K M u v (edgeTorusPerm hL_even hd ωe) <;> simp [hG, hF]
      have hrem_bd : ∀ (u v : Tor d L_val),
          0 ≤ (∑ ωe : EdgeCfg d L_val N_val hd, if ¬ AllGood1 hL_even hd ωe ∧ F K M u v (edgeTorusPerm hL_even hd ωe) then edgeMass β ωe else 0) ∧
          (∑ ωe : EdgeCfg d L_val N_val hd, if ¬ AllGood1 hL_even hd ωe ∧ F K M u v (edgeTorusPerm hL_even hd ωe) then edgeMass β ωe else 0) ≤ δ / 3 := by
        intro u v; constructor
        · exact Finset.sum_nonneg (fun ωe _ => by split_ifs <;> [exact hem_nn ωe; exact le_rfl])
        · refine (Finset.sum_le_sum (fun ωe _ => ?_)).trans hAllG_err
          by_cases hG : ¬ AllGood1 hL_even hd ωe
          · by_cases hF : F K M u v (edgeTorusPerm hL_even hd ωe) <;> simp [hG, hF, hem_nn ωe]
          · simp [hG]
      have hs1 := hsplit (redT x) (redT y)
      have hs2 := hsplit (redT y) (redT x)
      have hr1 := hrem_bd (redT x) (redT y)
      have hr2 := hrem_bd (redT y) (redT x)
      rw [abs_le]; constructor <;> linarith only [hgood_eq, hs1, hs2, hr1.1, hr1.2, hr2.1, hr2.2]
    have h1 := happrox x y hx_init hy_init
    have h2 := happrox y x hy_init hx_init
    have htri := abs_sub_le
      ((μ {ω | F K M x y (π β ω)}).toReal)
      (∑ ωe : EdgeCfg d L_val N_val hd, if F K M (redT x) (redT y) (edgeTorusPerm hL_even hd ωe) then edgeMass β ωe else 0)
      ((μ {ω | F K M y x (π β ω)}).toReal)
    have htri2 := abs_sub_le
      (∑ ωe : EdgeCfg d L_val N_val hd, if F K M (redT x) (redT y) (edgeTorusPerm hL_even hd ωe) then edgeMass β ωe else 0)
      (∑ ωe : EdgeCfg d L_val N_val hd, if F K M (redT y) (redT x) (edgeTorusPerm hL_even hd ωe) then edgeMass β ωe else 0)
      ((μ {ω | F K M y x (π β ω)}).toReal)
    rw [abs_sub_comm (∑ ωe, if F K M (redT y) (redT x) _ then _ else _) _] at htri2
    linarith only [htri, htri2, h1, h2, hdisc_symm]
  -- Step 2: Let `M → ∞` (monotone decreasing) to get equality for fixed `K`:
  let G_inf : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → Set Ω := fun K u v =>
    {ω | (∃ k, 1 ≤ k ∧ k ≤ K ∧ orbit ω k u = v) ∧ free ω u ∧ free ω v}
  have hK_eq : ∀ K : ℕ, (μ (G_inf K x y)).toReal = (μ (G_inf K y x)).toReal := by
    intro K
    have htend : ∀ u v, Filter.Tendsto (fun M : ℕ => (μ {ω | F K M u v (π β ω)}).toReal) Filter.atTop
        (nhds (μ (G_inf K u v)).toReal) := by
      intro u v
      have hanti : Antitone (fun M : ℕ => {ω | F K M u v (π β ω)}) := by
        intro a b hab ω ⟨h1, h2, h3⟩
        exact ⟨h1, fun m hm1 hm2 => h2 m hm1 (hm2.trans hab), fun m hm1 hm2 => h3 m hm1 (hm2.trans hab)⟩
      have hinter : (⋂ M : ℕ, {ω | F K M u v (π β ω)}) = G_inf K u v := by
        ext ω; simp only [Set.mem_iInter, Set.mem_ofPred_eq, F, G_inf, free, orbit]
        constructor
        · intro h; refine ⟨(h 0).1, fun k hk => (h k).2.1 k hk le_rfl, fun k hk => (h k).2.2 k hk le_rfl⟩
        · rintro ⟨h1, h2, h3⟩ M; exact ⟨h1, fun m hm _ => h2 m hm, fun m hm _ => h3 m hm⟩
      rw [← hinter]
      have h1 := tendsto_measure_iInter_atTop (μ := μ)
        (fun M => (hF_meas K M u v).nullMeasurableSet) hanti ⟨0, measure_ne_top μ _⟩
      exact (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp h1
    have h1 := htend x y
    have h2 := htend y x
    have heq_fn : (fun M : ℕ => (μ {ω | F K M x y (π β ω)}).toReal) =
        fun M : ℕ => (μ {ω | F K M y x (π β ω)}).toReal := funext (hKM_eq K)
    rw [heq_fn] at h1
    exact tendsto_nhds_unique h1 h2
  -- Step 3: Let `K → ∞` (monotone increasing) and use `{free u ∧ ∃ n > 0, orbit n u = v} = ⋃ K, G_inf K u v`!
  have hsame_eq_union : ∀ u v, (⋃ K : ℕ, G_inf K u v) =
      {ω | free ω u ∧ ∃ n : ℕ, 0 < n ∧ orbit ω n u = v} := by
    intro u v; ext ω; simp only [Set.mem_iUnion, G_inf, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨K, ⟨k, hk1, _, hkv⟩, hfu, _⟩; exact ⟨hfu, k, hk1, hkv⟩
    · rintro ⟨hfu, n, hn, hnv⟩
      refine ⟨n, ⟨n, hn, le_rfl, hnv⟩, hfu, ?_⟩
      intro k hk hkv
      have h1 : orbit ω (n + k) u = orbit ω n u := by
        have : orbit ω (n + k) u = orbit ω k (orbit ω n u) := by
          dsimp only [orbit]; rw [add_comm, Function.iterate_add_apply]
        rw [this, hnv, hkv]
      have h2 : orbit ω k u = u := (π β ω).injective.iterate n (by
        dsimp only [orbit] at h1 ⊢; rwa [← Function.iterate_add_apply])
      exact hfu k hk h2
  have htend_K : ∀ u v, Filter.Tendsto (fun K : ℕ => (μ (G_inf K u v)).toReal) Filter.atTop
      (nhds (μ {ω | free ω u ∧ ∃ n : ℕ, 0 < n ∧ orbit ω n u = v}).toReal) := by
    intro u v; rw [← hsame_eq_union u v]
    have hmono : Monotone (fun K : ℕ => G_inf K u v) := by
      intro a b hab ω ⟨⟨k, hk1, hk2, hkv⟩, hfu, hfv⟩
      exact ⟨⟨k, hk1, hk2.trans hab, hkv⟩, hfu, hfv⟩
    have h1 := tendsto_measure_iUnion_atTop (μ := μ) hmono
    exact (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp h1
  have h1 := htend_K x y
  have h2 := htend_K y x
  have heq_fn : (fun K : ℕ => (μ (G_inf K x y)).toReal) =
      fun K : ℕ => (μ (G_inf K y x)).toReal := funext hK_eq
  rw [heq_fn] at h1
  exact tendsto_nhds_unique h1 h2


end
end TothNCO
