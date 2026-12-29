import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.DegLower
import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.Count

/-! Multiplicities and the finite-rank inequality of Theorem 37.1. The
    invariant condition is imposed modulo the bracket span in the chosen
    degree, including its quantification over tensor lifts. -/
noncomputable section
open scoped Classical
open ACG EIC Module Filter Topology
namespace ABEG

variable {K : Type} [Field K]

def invariantPiece (H : GroupSet K) (n : ℕ) : Submodule K (Alg K) :=
  Submodule.span K {z | z ∈ layers K (n-1) ∧ ∀ a ∈ H, ∀ w : U K, quot K w = z →
    actPair a w - z ∈ denom (fixed H) n}

def multiplicity (H : GroupSet K) (g n : ℕ) :=
  (g-1) * residue (fixed H) n +
    (finrank K (invariantPiece H n) - finrank K (denom (fixed H) n))

variable [CharZero K]

theorem multiplicity_bounds (H : GroupSet K) (g : ℕ) (hg : 1 < g) (n : ℕ) (_hn : 0 < n) :
    residue (fixed H) n ≤ multiplicity H g n ∧
    multiplicity H g n ≤ g * residue (fixed H) n := by
  let _ := layer_finite K (n-1)
  have hle : invariantPiece H n ≤ layers K (n-1) :=
    Submodule.span_le.mpr (fun _ hz => hz.1)
  have h : finrank K (invariantPiece H n) - finrank K (denom (fixed H) n) ≤
      residue (fixed H) n := Nat.sub_le_sub_right (Submodule.finrank_mono hle) _
  unfold multiplicity
  constructor
  · refine le_trans ?_ (Nat.le_add_right _ _)
    exact Nat.le_mul_of_pos_left _ (by omega)
  · calc
      _ ≤ (g-1) * residue (fixed H) n + residue (fixed H) n := Nat.add_le_add_left h _
      _ = _ := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1 ≤ g)]

theorem residue_one (P : Alg K → Prop) : 0 < residue P 1 := by
  have hD : denom P 1 = ⊥ := by
    apply bot_unique
    apply Submodule.span_le.mpr
    rintro _ ⟨i,j,_,_,he,_⟩
    omega
  rw [residue,hD,finrank_bot,Nat.sub_zero]
  change 0 < finrank K (layers K 0)
  let _ := layer_finite K 0
  apply Nat.pos_of_ne_zero
  intro hh
  have he := layers_gap (Submodule.finrank_eq_zero.mp hh) (Nat.zero_le 1)
  have hk := Degree.rank_two K
  rw [he,finrank_bot] at hk
  omega

theorem residue_growth_bound (P : Alg K → Prop) (T : ℝ) (ht : R < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → (residue P n : ℝ) ≤ C * T ^ n := by
  obtain ⟨f,hf⟩ := exists_model K
  obtain ⟨C,hC,h⟩ := count_upper T ht
  exact ⟨C,hC,fun n hn => (Nat.cast_le.mpr (residue_upper hf P n hn)).trans (h n)⟩

theorem rank_transfer (p : ℕ → ℝ) (h0 : ∀ n, 0 ≤ p n)
    (hp : Tendsto (fun n : ℕ => p n ^ (n : ℝ)⁻¹) atTop (𝓝 R))
    (g : ℕ) (t : ℤ → ℕ) (s : ℕ → ℤ → ℕ)
    (hs : ∀ n i, 30 * (2 * g - 2) < n → (t i : ℝ) * p n ≤ (s n i : ℝ))
    (i : ℤ) (hi : 0 < t i) (r : ℝ) (hr : r < R) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → r < (s n i : ℝ) ^ (n : ℝ)⁻¹ := by
  apply eventually_atTop.mp
  filter_upwards [hp.eventually (lt_mem_nhds hr), eventually_gt_atTop (30 * (2*g-2))]
    with n h hn
  have ht : (1 : ℝ) ≤ t i := by exact_mod_cast hi
  exact h.trans_le (Real.rpow_le_rpow (h0 n)
    ((le_mul_of_one_le_left (h0 n) ht).trans (hs n i hn)) (by positivity))

end ABEG
