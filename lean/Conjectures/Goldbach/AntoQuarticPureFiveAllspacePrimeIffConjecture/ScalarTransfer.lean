import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.RealWindows
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.LowPowers
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.ThreeLevels
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.WindowStatistics
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.SpectralLink
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.SievePrelim
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.UnitPrimes
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.BoxControl
-- SPDX-License-Identifier: Apache-2.0
-- Integral quartic development for radicand 5. Reuses the Goldbach mini-fleet
-- mixed-signature ports for radicands 2 and 3 under Apache-2.0, based on
-- dhw1225's cubic-81 and cubic-169 proofs (2e79e8c715 and 908d16d379).
-- Shares the quartic-two coordinate and analysis setup from the Goldbach mini-fleet (Apache-2.0).
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture (2e79e8c715).

section

/-! Physical-coordinate coefficients for the low-frequency window.
The minus sign in the coordinate matches the positive Fourier wave. -/
namespace Quartic5.Fock
open Finset Seven Matrix
open scoped Classical MatrixOrder Matrix.Norms.L2Operator BigOperators Matrix ComplexConjugate
noncomputable section

open Edge Supply
variable {H : Type*} [AddCommGroup H] [DecidableEq H] {N : ℕ}
  {γ γinv : Quad} {A W : Finset Quad} {Y : Quad →+ H} {C : Finset H}

def vecWork (γ γinv : Quad) (P : Finset Quad) (Y : Quad →+ H)
    (x w : Quad) (i : H) : ℂ :=
  if x + Quartic5.prod γ w ∈ P ∧ i = -Y (Quartic5.prod γinv x + w) then 1 else 0

lemma undo_shift (hγ : Quartic5.prod γinv γ = one) (x w : Quad) :
    Quartic5.prod γinv (x + Quartic5.prod γ w) = Quartic5.prod γinv x + w := by
  change leftMul γinv (x + Quartic5.prod γ w) = _
  rw [map_add]
  change Quartic5.prod γinv x + Quartic5.prod γinv (Quartic5.prod γ w) = _
  rw [← Quartic5.prod_assoc,hγ,one_prod]

lemma vecWork_mem {x w : Quad} (h : vecWork γ γinv A Y x w ≠ 0) :
    x + Quartic5.prod γ w ∈ A := by
  by_contra hn
  exact h (by funext; simp [vecWork,hn])

lemma vecWork_eq (γ γinv : Quad) (A : Finset Quad) (Y : Quad →+ H) (x w : Quad) :
    vecWork γ γinv A Y x w =
      Pi.single (-Y (Quartic5.prod γinv x + w)) (indicatorPacket γ A x w ()) := by
  funext i
  rw [Pi.single_apply,indicatorPacket,vecWork]
  split_ifs <;> tauto

lemma vecWork_hz {P : Type*} {F : P → Type*} [∀ p, AddCommGroup (F p)]
    {q : ∀ p, Grid N →+ F p} (hγ : Quartic5.prod γinv γ = one)
    (hA : ∀ p y, y ∈ A → q p (reduce N (Quartic5.prod γinv y)) ≠ 0)
    (x w : Quad) (hw : vecWork γ γinv A Y x w ≠ 0) (p : P) :
    q p (reduce N (Quartic5.prod γinv x + w)) ≠ 0 := by
  rw [← undo_shift hγ]
  exact hA p _ (vecWork_mem hw)

variable [Fintype H]

lemma vecWork_norm (γ γinv : Quad) (A : Finset Quad) (Y : Quad →+ H) (x w : Quad) :
    (∑ i, ‖vecWork γ γinv A Y x w i‖^2) ≤ 1 := by
  by_cases hm : x + Quartic5.prod γ w ∈ A
  · rw [sum_eq_single (-Y (Quartic5.prod γinv x + w))]
    · simp [vecWork,hm]
    · exact fun i _ hi => by rw [vecWork,ite_eq_right (fun h => hi h.2)]; simp
    simp
  simp [vecWork,hm]

lemma vecWork_gate (hγ : Quartic5.prod γinv γ = one)
    (hC : ∀ y ∈ A, -Y (Quartic5.prod γinv y) ∈ C) (W : Finset Quad) (x : Quad) (ξ : Freq N) :
    Small.gate (Grid N) C ξ *ᵥ packet W (vecWork γ γinv A Y) x ξ =
      packet W (vecWork γ γinv A Y) x ξ := by
  rw [packet,mulVec_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [mulVec_smul]
  apply congrArg (_ • ·)
  funext i
  rw [Small.gate,mulVec_diagonal,vecWork]
  split
  · rw [one_mul]
  rename_i hi
  have he : ¬(x+Quartic5.prod γ w ∈ A ∧ i = -Y (Quartic5.prod γinv x + w)) :=
    fun h => hi (by rw [h.2,← undo_shift hγ]; exact hC _ h.1)
  rw [ite_eq_right he,mul_zero]

theorem vecWork_window {P : Type*} {F : P → Type*} [∀ p, AddCommGroup (F p)]
    [Fintype P] [∀ p, Fintype (F p)] [∀ p, Nontrivial (F p)]
    [NeZero N] {B : ℕ} {q : ∀ p, Grid N →+ F p}
    {L a S r c : ℝ} {T : Small.Symbol (Grid N) H} {Φ : P → Small.Symbol (Grid N) H}
    (s : Scale F L a S r c) (hL : L = 3 * Real.log B)
    (hq : Residues F q B L) (h : Symbols F q a S r c T Φ)
    (hγ : Quartic5.prod γinv γ = one) (hδ : (normForm γinv).natAbs = 1)
    (hA : ∀ p y, y ∈ A → q p (reduce N (Quartic5.prod γinv y)) ≠ 0) :
    WindowBound B a r W (vecWork γ γinv A Y) T :=
  window s hL hq h hδ (fun x _ w _ => vecWork_norm _ _ _ _ x w)
    (fun x _ w _ => vecWork_hz hγ hA x w)

def charVec (ψ : AddChar H ℂ) : H → ℂ := fun i => ψ i

lemma vecWork_fourier (γ γinv : Quad) (A : Finset Quad) (Y : Quad →+ H)
    (x w : Quad) (ψ : AddChar H ℂ) :
    star (charVec ψ) ⬝ᵥ vecWork γ γinv A Y x w =
      ψ (Y (Quartic5.prod γinv x + w)) * indicatorPacket γ A x w () := by
  rw [vecWork_eq,dotProduct_single]
  rw [Pi.star_apply,charVec,Complex.star_def,← AddChar.inv_apply_eq_conj,
    AddChar.map_neg_eq_inv,inv_inv]

theorem packet_fourier {ρ : Grid N →+ H} (hρ : ∀ t, Y t = ρ (reduce N t))
    (γ γinv : Quad) (A W : Finset Quad) (x : Quad) (ξ : Freq N) (ψ : AddChar H ℂ) :
    star (charVec ψ) ⬝ᵥ packet W (vecWork γ γinv A Y) x ξ =
      ψ (Y (Quartic5.prod γinv x)) *
        scalarPacket W γ A x (ξ + ψ.compAddMonoidHom ρ) := by
  rw [packet,dotProduct_sum,scalarPacket,mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [dotProduct_smul,vecWork_fourier,map_add,AddChar.map_add_eq_mul,hρ w,
    AddChar.add_apply,AddChar.compAddMonoidHom_apply,smul_eq_mul,indicatorPacket]
  ring

end
end Quartic5.Fock

end

section

/-! The functional calculus acts on every eigenvector, including
vectors in repeated eigenspaces. A character basis then turns the
quadratic form into an average over scalar transforms. -/
namespace Quartic5.Fock
open Finset Seven Matrix
open scoped Classical MatrixOrder Matrix.Norms.L2Operator BigOperators Matrix ComplexConjugate
noncomputable section

variable {H : Type*} [Fintype H] [DecidableEq H]

lemma cfc_vector {A : Matrix H H ℂ} (hA : A.IsHermitian) (g : ℝ → ℝ)
    {u : H → ℂ} {r : ℝ} (hu : A *ᵥ u = (r:ℂ) • u) :
    cfc g A *ᵥ u = (g r:ℂ) • u := by
  let U := hA.eigenvectorUnitary
  let B := (U : Matrix H H ℂ)
  have hi : star B * B = 1 := U.property.1
  have hj : B * star B = 1 := U.property.2
  have hd (f : ℝ → ℝ) (i : H) :
      (star B *ᵥ (cfc f A *ᵥ u)) i = (f (hA.eigenvalues i) : ℂ) * (star B *ᵥ u) i := by
    rw [hA.cfc_eq,Matrix.IsHermitian.cfc,Unitary.conjStarAlgAut_apply,mulVec_mulVec,
      ← mul_assoc,← mul_assoc,hi,one_mul,← mulVec_mulVec,mulVec_diagonal]
    rfl
  have he : star B *ᵥ (cfc g A *ᵥ u) = star B *ᵥ ((g r:ℂ) • u) := by
    funext i
    rw [hd g,mulVec_smul,Pi.smul_apply,smul_eq_mul]
    by_cases hz : (star B *ᵥ u) i = 0
    · rw [hz,mul_zero,mul_zero]
    have hm := hd id i
    rw [cfc_id ℝ A hA.isSelfAdjoint,hu,mulVec_smul,Pi.smul_apply,smul_eq_mul] at hm
    have hr := Complex.ofReal_injective (mul_right_cancel₀ hz hm)
    rw [show r = hA.eigenvalues i from hr]
  have hk := congrArg (fun v => B *ᵥ v) he
  simp only [mulVec_mulVec,← Matrix.mul_assoc,hj,one_mul,one_mulVec] at hk
  exact hk

variable [AddCommGroup H]

omit [DecidableEq H] in
lemma char_pair (ψ : AddChar H ℂ) (u v : H → ℂ) (i j : H) :
    conj (star (charVec ψ) i * u i) * (star (charVec ψ) j * v j) =
      ψ (i-j) * (star u i * v j) := by
  simp only [Pi.star_apply,charVec,Complex.star_def,map_mul,starRingEnd_self_apply,
    AddChar.map_sub_eq_div,div_eq_mul_inv,AddChar.inv_apply_eq_conj]
  ring

lemma char_parseval (u v : H → ℂ) :
    star u ⬝ᵥ v = 𝔼 ψ : AddChar H ℂ,
      conj (star (charVec ψ) ⬝ᵥ u) * (star (charVec ψ) ⬝ᵥ v) := by
  simp only [dotProduct,map_sum,sum_mul,mul_sum,char_pair,expect_sum_comm,
    ← expect_mul,AddChar.expect_apply_eq_ite,sub_eq_zero,ite_mul,one_mul,zero_mul,
    sum_ite_eq',mem_univ,ite_true]

lemma char_mass (u : H → ℂ) :
    vecSq u = 𝔼 ψ : AddChar H ℂ, ‖star (charVec ψ) ⬝ᵥ u‖^2 := by
  rw [← vecSq_dot_re,char_parseval,Complex.re_expect]
  exact expect_congr rfl fun ψ _ => by
    rw [mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

lemma char_cfc {A : Matrix H H ℂ} (hA : A.IsHermitian) (g : ℝ → ℝ)
    (r : AddChar H ℂ → ℝ) (h : ∀ ψ, A *ᵥ charVec ψ = (r ψ:ℂ) • charVec ψ)
    (u : H → ℂ) :
    (star u ⬝ᵥ (cfc g A *ᵥ u)).re =
      𝔼 ψ : AddChar H ℂ, g (r ψ) * ‖star (charVec ψ) ⬝ᵥ u‖^2 := by
  have hh : (cfc g A).IsHermitian := IsSelfAdjoint.cfc
  rw [char_parseval,Complex.re_expect]
  refine expect_congr rfl fun ψ _ => ?_
  rw [← mul_symm hh,cfc_vector hA g (h ψ),star_smul,smul_dotProduct,smul_eq_mul,
    Complex.star_def,Complex.conj_ofReal,mul_comm (conj _),mul_assoc,Complex.mul_conj,
    Complex.re_ofReal_mul,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

end
end Quartic5.Fock

end

section

/-! When the translation tag factors through the grid, averaging the
eigenvectors of the full step symbol gives the same scalar packet for
each internal character. This applies to any real spectral function. -/
namespace Quartic5.Fock
open Finset Seven Matrix
open scoped Classical MatrixOrder Matrix.Norms.L2Operator BigOperators Matrix ComplexConjugate
noncomputable section

open Edge
variable {N : ℕ} [NeZero N] {H : Type*} [AddCommGroup H]
  {Y : Quad →+ H} {ρ : Grid N →+ H} {U : Finset Quad} {z : Quad}
  {X : Small.Steps (Grid N) H U}

lemma step_wave (hX : X.Symmetric) (hv : ∀ u, X.val u = u.val)
    (hf : ∀ t, X.freq t = reduce N (Quartic5.prod t z))
    (L : ℝ) (ξ : Freq N) :
    ((L/U.card:ℝ):ℂ) * ∑ u, ξ (X.freq (X.val u)) = ((L*symbol z U ξ:ℝ):ℂ) := by
  let a := ∑ u, ξ (X.freq (X.val u))
  have ha : conj a = a := by
    obtain ⟨e,he⟩ := hX
    unfold a
    rw [map_sum]
    refine Fintype.sum_equiv e _ _ fun u => ?_
    rw [he,map_neg,AddChar.map_neg_eq_inv,AddChar.inv_apply_eq_conj]
  have he : a = (a.re:ℂ) := by
    apply Complex.ext
    · rfl
    have hm := congrArg Complex.im ha
    rw [Complex.conj_im] at hm
    rw [Complex.ofReal_im]
    linarith only [hm]
  have hr : a.re = ∑ u ∈ U, (ξ (reduce N (Quartic5.prod u z))).re := by
    unfold a
    simp only [Complex.re_sum,hv,hf]
    exact sum_coe_sort U (fun u => (ξ (reduce N (Quartic5.prod u z))).re)
  change ((L/U.card:ℝ):ℂ) * a = _
  rw [he,hr,symbol,expect_eq_sum_div_card,← Complex.ofReal_mul]
  congr 1
  ring

variable [Fintype H] [DecidableEq H]

theorem full_character (hX : X.Symmetric) (hv : ∀ u, X.val u = u.val)
    (hf : ∀ t, X.freq t = reduce N (Quartic5.prod t z))
    (ht : ∀ t, X.tag t = Y (Quartic5.prod t z))
    (hρ : ∀ t, Y t = ρ (reduce N t))
    (L : ℝ) (ξ : Freq N) (ψ : AddChar H ℂ) :
    X.full (L/U.card) ξ *ᵥ charVec ψ =
      ((L * symbol z U (ξ + ψ.compAddMonoidHom ρ) : ℝ) : ℂ) • charVec ψ := by
  funext i
  rw [mulVec,dotProduct,Pi.smul_apply,smul_eq_mul]
  simp_rw [X.full_apply,sum_mul]
  rw [sum_comm]
  simp only [ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true,charVec]
  rw [← step_wave hX hv hf,mul_sum,sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [AddChar.map_add_eq_mul,AddChar.add_apply,AddChar.compAddMonoidHom_apply,ht,hρ,hf]
  ring

omit [DecidableEq H] in
lemma average_translate (ρ : Grid N →+ H) (f : Freq N → ℝ) :
    (𝔼 ξ : Freq N, 𝔼 ψ : AddChar H ℂ, f (ξ + ψ.compAddMonoidHom ρ)) = 𝔼 ξ, f ξ := by
  rw [expect_comm]
  have he (ψ : AddChar H ℂ) :
      (𝔼 ξ : Freq N, f (ξ + ψ.compAddMonoidHom ρ)) = 𝔼 ξ, f ξ := by
    rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card]
    exact congrArg (· / _) (Equiv.sum_comp (Equiv.addRight (ψ.compAddMonoidHom ρ)) f)
  simp only [he,Fintype.expect_const]

theorem packet_mass (hρ : ∀ t, Y t = ρ (reduce N t))
    (γ γinv : Quad) (A W : Finset Quad) (x : Quad) :
    (𝔼 ξ : Freq N, ∑ i, ‖packet W (vecWork γ γinv A Y) x ξ i‖^2) =
      𝔼 ξ : Freq N, ‖scalarPacket W γ A x ξ‖^2 := by
  change (𝔼 ξ : Freq N, vecSq (packet W (vecWork γ γinv A Y) x ξ)) = _
  simp_rw [char_mass,packet_fourier hρ,norm_mul,AddChar.norm_apply,one_mul]
  exact average_translate ρ (fun ξ => ‖scalarPacket W γ A x ξ‖^2)

theorem packet_cfc (hX : X.Symmetric) (hv : ∀ u, X.val u = u.val)
    (hf : ∀ t, X.freq t = reduce N (Quartic5.prod t z))
    (ht : ∀ t, X.tag t = Y (Quartic5.prod t z))
    (hρ : ∀ t, Y t = ρ (reduce N t))
    (γ γinv : Quad) (A W : Finset Quad) (x : Quad) (L : ℝ) (g : ℝ → ℝ) :
    (𝔼 ξ : Freq N,
      (star (packet W (vecWork γ γinv A Y) x ξ) ⬝ᵥ
        (cfc g (X.full (L/U.card) ξ) *ᵥ packet W (vecWork γ γinv A Y) x ξ)).re) =
      𝔼 ξ : Freq N, g (L*symbol z U ξ) * ‖scalarPacket W γ A x ξ‖^2 := by
  have he (ξ : Freq N) := char_cfc (X.full_hermitian hX (L/U.card) ξ) g
    (fun ψ => L * symbol z U (ξ + ψ.compAddMonoidHom ρ))
    (full_character hX hv hf ht hρ L ξ) (packet W (vecWork γ γinv A Y) x ξ)
  simp_rw [he,packet_fourier hρ,norm_mul,AddChar.norm_apply,one_mul]
  exact average_translate ρ (fun ξ => g (L*symbol z U ξ) * ‖scalarPacket W γ A x ξ‖^2)

theorem packet_trim (hX : X.Symmetric) (hv : ∀ u, X.val u = u.val)
    (hf : ∀ t, X.freq t = reduce N (Quartic5.prod t z))
    (ht : ∀ t, X.tag t = Y (Quartic5.prod t z))
    (hρ : ∀ t, Y t = ρ (reduce N t))
    {γ γinv : Quad} {A : Finset Quad} {C : Finset H}
    (hγ : Quartic5.prod γinv γ = one)
    (hC : ∀ y ∈ A, -Y (Quartic5.prod γinv y) ∈ C)
    (W : Finset Quad) (x : Quad) (L R : ℝ) :
    (𝔼 ξ : Freq N,
      (star (packet W (vecWork γ γinv A Y) x ξ) ⬝ᵥ
        (X.trim (L/U.card) C R ξ *ᵥ packet W (vecWork γ γinv A Y) x ξ)).re) =
      𝔼 ξ : Freq N, Small.clip R (L*symbol z U ξ) * ‖scalarPacket W γ A x ξ‖^2 := by
  rw [← packet_cfc hX hv hf ht hρ γ γinv]
  refine expect_congr rfl fun ξ _ => ?_
  rw [Small.Steps.trim,Small.cutMatrix,← mulVec_mulVec,vecWork_gate hγ hC,
    ← mulVec_mulVec,← mul_symm (Small.gate_hermitian C ξ),vecWork_gate hγ hC]

lemma symbol_step (U : Finset Quad) (z : Quad) (ξ ψ : Freq N) :
    |symbol z U (ξ+ψ) - symbol z U ξ| ≤
      𝔼 u ∈ U, ‖ψ (reduce N (Quartic5.prod u z)) - 1‖ := by
  rw [symbol,symbol,← expect_sub_distrib]
  apply (abs_expect_le _ _).trans
  refine expect_le_expect fun u _ => ?_
  rw [← Complex.sub_re,AddChar.add_apply,← mul_sub_one]
  apply (Complex.abs_re_le_norm _).trans_eq
  rw [norm_mul,AddChar.norm_apply,one_mul]

lemma clip_step {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R)
    (U : Finset Quad) (z : Quad) (ξ ψ : Freq N) :
    |Small.clip R (L*symbol z U (ξ+ψ)) - Small.clip R (L*symbol z U ξ)| ≤
      L * 𝔼 u ∈ U, ‖ψ (reduce N (Quartic5.prod u z)) - 1‖ := by
  apply (Small.clip_lip hR _ _).trans
  rw [← mul_sub,abs_mul,abs_of_nonneg hL]
  exact mul_le_mul_of_nonneg_left (symbol_step U z ξ ψ) hL


end
end Quartic5.Fock

end

section

/-! Layer-cake estimate at three spectral levels, before integration. -/

namespace Quartic5.Low
open Finset Real Seven Quartic5.Small Quartic5.Creation Quartic5.Edge
open scoped Classical BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section
open scoped InnerProductSpace Matrix

variable {c v y : ℝ} {j : ℕ} {H : Type*} [Fintype H] [DecidableEq H]
  {A Q D : Mat H} (p : Plan j c v)

def tariff (j : ℕ) (c v : ℝ) : Fin 3 → ℝ :=
  ![2*threshold j v 1,2*threshold j v 2,c]

def stepCost (j : ℕ) (c v y : ℝ) := 2*v +
  ∑ i, tariff j c v i * trigger (threshold j v i) y ^ 2

include p

theorem Plan.tariff_pos (i : Fin 3) : 0 < tariff j c v i := by
  have h₁ := p.level_pos 1
  have h₂ := p.level_pos 2
  have hc := p.radius
  fin_cases i <;> simp [tariff] <;> positivity

theorem Plan.bound (hy : |y| ≤ c) : |y| ≤ stepCost j c v y := by
  have h₀ := p.level_pos 0
  have h₁ := p.level_pos 1
  have h₂ := p.level_pos 2
  have hv := p.level
  have hc := p.radius
  have a : (0:ℝ) ≤ 2*threshold j v 1 * trigger (threshold j v 0) y ^ 2 := by positivity
  have b : (0:ℝ) ≤ 2*threshold j v 2 * trigger (threshold j v 1) y ^ 2 := by positivity
  have d : (0:ℝ) ≤ c * trigger (threshold j v 2) y ^ 2 := by positivity
  rw [stepCost,Fin.sum_univ_three]
  simp only [tariff,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  rcases le_or_gt |y| (2*threshold j v 0) with hs|hs
  · have he : threshold j v 0 = v := by simp [threshold,levelPow]
    linarith only [hs,he,a,b,d]
  rw [trigger_on h₀ hs.le]
  rcases le_or_gt |y| (2*threshold j v 1) with ht|ht
  · linarith only [ht,b,d,hv]
  rw [trigger_on h₁ ht.le]
  rcases le_or_gt |y| (2*threshold j v 2) with hr|hr
  · linarith only [hr,d,hv,h₁]
  rw [trigger_on h₂ hr.le]
  linarith only [hy,hv,h₁,h₂]

omit p

theorem cfc_stepCost (ha : IsSelfAdjoint A) (j : ℕ) (c v : ℝ) :
    cfc (stepCost j c v) A = (2*v) • (1 : Mat H) +
       ∑ i, tariff j c v i • (cfc (trigger (threshold j v i)) A)^2 := by
  have ht (i : Fin 3) :
      cfc (fun y => tariff j c v i * trigger (threshold j v i) y ^ 2) A =
        tariff j c v i • (cfc (trigger (threshold j v i)) A)^2 := by
    rw [cfc_const_mul _ _ A (mat_cont ha _),cfc_pow _ _ A (mat_cont ha _) ha]
  unfold stepCost
  simp only [Fin.sum_univ_three]
  rw [cfc_add A _ _ (mat_cont ha _) (mat_cont ha _),
    cfc_const _ A ha,Algebra.algebraMap_eq_smul_one,
    cfc_add A _ _ (mat_cont ha _) (mat_cont ha _),
    cfc_add A _ _ (mat_cont ha _) (mat_cont ha _),ht,ht,ht]

theorem cut_norm (hq : IsSelfAdjoint Q) (he : Q*Q = Q)
    (hd : IsSelfAdjoint D) (hc : 0 ≤ c) :
    ‖cutMatrix Q D c‖ ≤ c := by
  have hs := cut_self hq D c
  have hh : (cutMatrix Q D c)^2 ≤ c^2 • (1 : Mat H) :=
    compressed_bound hq he IsSelfAdjoint.cfc (sq_nonneg c) (clip_bound hd hc)
  have hs' := norm_sq_of_le (A:=cutMatrix Q D c) (sq_nonneg c)
    (by rw [hs.star_eq,← pow_two]; exact hh)
  exact (sq_le_sq₀ (norm_nonneg _) hc).mp hs'

include p

theorem Plan.spectral [Nonempty H] (ha : IsSelfAdjoint A) (hb : ‖A‖ ≤ c)
    (u : H → ℂ) :
    |(star u ⬝ᵥ (A *ᵥ u)).re| ≤
      2*v*(∑ i, ‖u i‖^2) +
      ∑ i, tariff j c v i * (star u ⬝ᵥ ((cfc (trigger (threshold j v i)) A)^2 *ᵥ u)).re := by
  have hs (y : ℝ) (hy : y ∈ spectrum ℝ A) : |y| ≤ stepCost j c v y :=
    p.bound ((Real.norm_eq_abs y).ge.trans ((spectrum.norm_le_norm_of_mem hy).trans hb))
  have h₁ := cfc_mono (a:=A) (f:=fun y : ℝ => y) (g:=stepCost j c v)
    (fun y hy => (le_abs_self y).trans (hs y hy)) (mat_cont ha _) (mat_cont ha _)
  have h₂ := cfc_mono (a:=A) (f:=fun y : ℝ => -y) (g:=stepCost j c v)
    (fun y hy => (neg_le_abs y).trans (hs y hy)) (mat_cont ha _) (mat_cont ha _)
  rw [cfc_id' ℝ A ha] at h₁
  rw [cfc_neg (fun y : ℝ => y),cfc_id' ℝ A ha] at h₂
  let w : Cell H := WithLp.toLp 2 u
  have ht := act_mono h₁ w
  have hu := act_mono h₂ w
  have h₀ : |(star u ⬝ᵥ (A *ᵥ u)).re| ≤ ⟪w,act (cfc (stepCost j c v) A) w⟫_ℝ := by
    rw [real_action] at ht hu
    rw [Matrix.neg_mulVec,dotProduct_neg,Complex.neg_re] at hu
    exact abs_le.mpr ⟨neg_le.mp hu,ht⟩
  rw [cfc_stepCost ha,act_add,inner_add_right,act_sum,inner_sum,act_smul,act_one,
    real_inner_smul_right,real_inner_self_eq_norm_sq,EuclideanSpace.norm_sq_eq] at h₀
  simp only [act_smul,real_inner_smul_right,real_action] at h₀
  exact h₀


end
end Quartic5.Low

end

section

/-! The actual vector packets, retaining the signed quadratic form. -/

namespace Quartic5.Low
open Finset Real Seven Quartic5.Small Quartic5.Creation Quartic5.Edge
open scoped Classical BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section
open scoped Matrix
open Supply Fock

variable {H : Type*} [Fintype H] [DecidableEq H] {N T j : ℕ} [NeZero N]
  {γ γinv z : Quad} {W A U : Finset Quad} {α c v : ℝ}
  {B C : Finset H}

def avQ (T : ℕ) (W : Finset Quad) (f : Quad → Quad → H → ℂ)
    (M : Small.Symbol (Grid N) H) :=
  𝔼 x ∈ box4 (2*T), 𝔼 ξ : Freq N,
    (star (packet W f x ξ) ⬝ᵥ (M ξ *ᵥ packet W f x ξ)).re

def avMass (N : ℕ) [NeZero N] (T : ℕ) (W : Finset Quad) (f : Quad → Quad → H → ℂ) :=
  𝔼 x ∈ box4 (2*T), 𝔼 ξ : Freq N, ∑ i, ‖packet W f x ξ i‖^2

omit [DecidableEq H] in
theorem mass_nn (W : Finset Quad) (f : Quad → Quad → H → ℂ) :
    0 ≤ avMass N T W f :=
  expect_nonneg fun _ _ => expect_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

variable [AddCommGroup H] (X : Steps (Grid N) H U) (p : Plan j c v)

include p in
theorem av_spectral (hs : X.Symmetric) (B : Finset H)
    (α : ℝ) (T : ℕ) (W : Finset Quad) (f : Quad → Quad → H → ℂ) :
    |avQ T W f (X.trim α B c)| ≤ 2*v*avMass N T W f +
      ∑ i, tariff j c v i * avQ T W f (X.detect α B c (threshold j v i) ^ 2) := by
  have h (x : Quad) (ξ : Freq N) := p.spectral
    (cut_self (gate_hermitian (Γ:=Grid N) B ξ).isSelfAdjoint (X.full α ξ) c)
    (cut_norm (gate_hermitian B ξ).isSelfAdjoint (congrFun (gate_gate (Γ:=Grid N) B) ξ)
      (X.full_hermitian hs α ξ).isSelfAdjoint p.radius.le) (packet W f x ξ)
  unfold avQ avMass Steps.trim Steps.detect
  simp only [Steps.trim,Pi.pow_apply]
  apply (abs_expect_le _ _).trans
  simp only [mul_expect,← expect_sum_comm,← expect_add_distrib]
  refine expect_le_expect fun x _ => ?_
  apply (abs_expect_le _ _).trans
  exact expect_le_expect fun ξ _ => h x ξ

variable {P : Type*} (F : P → Type*) [Fintype P] [∀ p, AddCommGroup (F p)]
  [∀ p, Fintype (F p)] (q : ∀ p, Grid N →+ F p)
  {Y : Quad →+ H} {E M : Small.Symbol (Grid N) H}

theorem av_split (d : ℝ) (hγ : Quartic5.prod γinv γ = one)
    (hC : ∀ y ∈ A, -Y (Quartic5.prod γinv y) ∈ C) :
    avQ T W (vecWork γ γinv A Y) (E^2) =
      avQ T W (vecWork γ γinv A Y) (firstBand F q d E M) +
      avQ T W (vecWork γ γinv A Y) (secondBand F q C d E M) := by
  have he : firstBand F q d E M + discarded F q d E M = E^2 := primary_add _ _ _ _ _
  rw [← he,avQ,avQ,avQ,← expect_add_distrib]
  refine expect_congr rfl fun x _ => ?_
  rw [← expect_add_distrib]
  refine expect_congr rfl fun ξ _ => ?_
  rw [Pi.add_apply,Matrix.add_mulVec,dotProduct_add,Complex.add_re]
  rw [secondBand,secondary,Pi.mul_apply,Pi.mul_apply,
    ← Matrix.mulVec_mulVec,vecWork_gate hγ hC,← Matrix.mulVec_mulVec,
    ← Fock.mul_symm (gate_hermitian C ξ),vecWork_gate hγ hC]
  rfl


def expense (a : ℝ) (W : Finset Quad) := (W.card:ℝ)^2 * exp (-0.018*a)
def price (j : ℕ) (i : Fin 3) := 128/(j:ℝ)^(gainPow i)

theorem price_nn (j : ℕ) (i : Fin 3) : 0 ≤ price j i := by unfold price; positivity

variable {Q : Type*} (G : Q → Type*) [Fintype Q] [∀ p, AddCommGroup (G p)]
  [∀ p, Fintype (G p)] (q' : ∀ p, Grid N →+ G p)
  [∀ p, Nontrivial (F p)] [∀ p, Nontrivial (G p)]
  {L a S R : ℝ} {i : Fin 3}

theorem av_pair (hf : Auxiliary F L a S j) (hg : Auxiliary G L a R j)
    (hL : L = 3 * log T) (hq : Residues F q T L) (hq' : Residues G q' T L)
    (hp : Pair F G q q' L a S R j C E M)
    (hγ : Quartic5.prod γinv γ = one) (hδ : (normForm γinv).natAbs = 1)
    (hA : ∀ p y, y ∈ A → q p (reduce N (Quartic5.prod γinv y)) ≠ 0)
    (hA' : ∀ p y, y ∈ A → q' p (reduce N (Quartic5.prod γinv y)) ≠ 0)
    (hC : ∀ y ∈ A, -Y (Quartic5.prod γinv y) ∈ C)
    (hj : 0 < (j:ℝ)) (hF : (j:ℝ)^(gainPow i) ≤ exp (sieveB F))
    (hG : (j:ℝ)^(gainPow i) ≤ exp (sieveB G)) :
    avQ T W (vecWork γ γinv A Y) (E^2) ≤
      price j i * avMass N T W (vecWork γ γinv A Y) + 2*expense a W := by
  have h₁ := vecWork_window (Y:=Y) (W:=W) hf.scale hL hq hp.first hγ hδ hA
  have h₂ := vecWork_window (Y:=Y) (W:=W) hg.scale hL hq' hp.second hγ hδ hA'
  rw [av_split F q (M:=M) (delta L j) hγ hC]
  apply (add_le_add h₁ h₂).trans
  have hprice : (sieveSaving (sieveB F))⁻¹ + (sieveSaving (sieveB G))⁻¹ ≤ price j i := by
    simp only [sieveSaving,inv_div,price]
    apply (add_le_add (div_le_div_of_nonneg_left (by norm_num : 0 ≤ (64:ℝ))
      (by positivity) hF) (div_le_div_of_nonneg_left (by norm_num : 0 ≤ (64:ℝ))
        (by positivity) hG)).trans
    rw [← add_div]
    norm_num
  have h3 := mul_le_mul_of_nonneg_right hprice
    (mass_nn (N:=N) (T:=T) W (vecWork γ γinv A Y))
  unfold expense avMass at *
  linarith only [h3]

end
end Quartic5.Low

end

section

/-! Sum over the three thresholds and remove the finite label space. -/

namespace Quartic5.Low
open Finset Real Seven Quartic5.Small Quartic5.Creation Quartic5.Edge
open scoped Classical BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section
open scoped Matrix
open Supply Fock

variable {j N T : ℕ} {c v a L α : ℝ} (p : Plan j c v)

include p

theorem Plan.tariff_total (hv : v ≤ 1) (hc : c ≤ 8*(j:ℝ)^60) :
    ∑ i, tariff j c v i ≤ 12*(j:ℝ)^60 := by
  have hu (m : ℕ) (hm : m ≤ 60) : v*(j:ℝ)^m ≤ (j:ℝ)^60 :=
    (mul_le_of_le_one_left (by positivity) hv).trans (pow_le_pow_right₀ p.oneR hm)
  have hh : ∑ i, tariff j c v i = 2*(v*(j:ℝ)^10)+2*(v*(j:ℝ)^30)+c := by
    rw [Fin.sum_univ_three]
    rfl
  rw [hh]
  linarith only [hu 10 (by decide),hu 30 (by decide),hc]

theorem Plan.tariff_cost (hv : v ≤ 1) (hc : c ≤ 8*(j:ℝ)^60) :
    ∑ i, tariff j c v i * price j i ≤ 1536 / (j:ℝ)^2 := by
  have hj := p.positive
  rw [Fin.sum_univ_three]
  change 2*(v*(j:ℝ)^10)*(128/(j:ℝ)^12) + 2*(v*(j:ℝ)^30)*(128/(j:ℝ)^32) +
    c*(128/(j:ℝ)^62) ≤ _
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc (by positivity :
    (0:ℝ) ≤ 128/(j:ℝ)^62))).trans
  field_simp
  linarith only [hv]

omit p

def basePrice (j : ℕ) (v : ℝ) := 2*v + 1536/(j:ℝ)^2
def windowPrice (j : ℕ) := 24*(j:ℝ)^60

variable [NeZero N] {H : Type*} [Fintype H] [DecidableEq H] [AddCommGroup H]
  {γ γinv z : Quad} {W A U : Finset Quad} {B : Finset H}
  {X : Steps (Grid N) H U} {f : Quad → Quad → H → ℂ}
  {Y : Quad →+ H} {ρ : Grid N →+ H}

def AllCosts (X : Steps (Grid N) H U) (j T : ℕ) (a c v α : ℝ)
    (B : Finset H) (W : Finset Quad) (f : Quad → Quad → H → ℂ) :=
  ∀ i, avQ T W f (X.detect α B c (threshold j v i) ^ 2) ≤
    price j i * avMass N T W f + 2*expense a W

include p

theorem combine (hs : X.Symmetric) (hv : v ≤ 1) (hc : c ≤ 8*(j:ℝ)^60)
    (h : AllCosts X j T a c v α B W f) :
    |avQ T W f (X.trim α B c)| ≤
      basePrice j v * avMass N T W f + windowPrice j * expense a W := by
  have ht (i : Fin 3) := mul_le_mul_of_nonneg_left (h i) (p.tariff_pos i).le
  apply (av_spectral X p hs B α T W f).trans
  apply (add_le_add le_rfl (sum_le_sum (s:=univ) (fun i _ => ht i))).trans
  simp only [mul_add,← mul_assoc,sum_add_distrib,← sum_mul]
  have he : 0 ≤ expense a W := by unfold expense; positivity
  have h₁ := mul_le_mul_of_nonneg_right (p.tariff_cost hv hc) (mass_nn (T:=T) (N:=N) W f)
  have h₂ := mul_le_mul_of_nonneg_right (p.tariff_total hv hc) he
  unfold basePrice windowPrice
  linarith only [h₁,h₂]

theorem collapse (hs : X.Symmetric) (hval : ∀ u, X.val u = u.val)
    (hfreq : ∀ t, X.freq t = reduce N (Quartic5.prod t z))
    (htag : ∀ t, X.tag t = Y (Quartic5.prod t z))
    (hρ : ∀ t, Y t = ρ (reduce N t))
    (hγ : Quartic5.prod γinv γ = one)
    (hB : ∀ y ∈ A, -Y (Quartic5.prod γinv y) ∈ B)
    (hv : v ≤ 1) (hc : c ≤ 8*(j:ℝ)^60)
    (h : AllCosts X j T a c v (L/U.card) B W (vecWork γ γinv A Y)) :
    |𝔼 x ∈ box4 (2*T), 𝔼 ξ : Freq N, clip c (L * symbol z U ξ) *
      ‖scalarPacket W γ A x ξ‖^2| ≤
    basePrice j v * (𝔼 x ∈ box4 (2*T), 𝔼 ξ : Freq N, ‖scalarPacket W γ A x ξ‖^2) +
      windowPrice j * expense a W := by
  have hh := combine p hs hv hc h
  unfold avQ avMass at hh
  simpa only [packet_trim hs hval hfreq htag hρ hγ hB,packet_mass hρ] using hh


end
end Quartic5.Low

end

section

/-!
Restoration of the scalar expression on the shifted unit piece. The
bound is uniform over all subsets of the selected physical vertices.
-/

namespace Quartic5.Low
open Finset Real Seven Quartic5.Small Quartic5.Creation Quartic5.Edge
open scoped Classical BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section
open scoped Matrix
open Supply Fock

variable {j N T D : ℕ} [NeZero N] {H : Type*} [Fintype H] [DecidableEq H] [AddCommGroup H]
  {γ γinv z : Quad} {A U : Finset Quad} {B : Finset H}
  {X : Steps (Grid N) H U} {Y : Quad →+ H} {ρ : Grid N →+ H}
  {c v a L R : ℝ} (p : Plan j c v)

def response (N : ℕ) [NeZero N] (U A : Finset Quad) (z : Quad) (L c : ℝ) :=
  𝔼 ξ : Freq N, clip c (L * symbol z U ξ) * ‖wave A ξ‖^2

def restError (T j D : ℕ) (a : ℝ) :=
  windowPrice j * (box4 D).card * ((box4 (2*T)).card:ℝ) * exp (-0.018*a)

def drift (D : ℕ) (L R : ℝ) := L * sqrt (16*R/(2*D+1))

include p in
theorem recover (hs : X.Symmetric) (hval : ∀ u, X.val u = u.val)
    (hfreq : ∀ t, X.freq t = reduce N (Quartic5.prod t z))
    (htag : ∀ t, X.tag t = Y (Quartic5.prod t z))
    (hρ : ∀ t, Y t = ρ (reduce N t))
    (hγ : Quartic5.prod γinv γ = one) (hγ' : (normForm γ).natAbs = 1)
    (hB : ∀ y ∈ A, -Y (Quartic5.prod γinv y) ∈ B)
    (hv : v ≤ 1) (hc : c ≤ 8*(j:ℝ)^60)
    (hA : A ⊆ box4 T) (hN : 4*T < N) (hD : D ≤ T)
    (hW : ∀ w ∈ box4 D, ‖Quartic5.prod γ w‖ ≤ T)
    (hU : ∀ u ∈ U, ‖Quartic5.prod u z‖ ≤ R) (hR : 0 ≤ R) (hL : 0 ≤ L)
    (h : AllCosts X j T a c v (L/U.card) B (box4 D) (vecWork γ γinv A Y)) :
    |response N (Piece.shift γ U) A z L c| ≤
      (basePrice j v + drift D L R)*(A.card:ℝ) + restError T j D a := by
  let σ := Residue.unitAction N hγ'
  have hσ := Residue.unitAction_reduce N hγ'
  have hg := restore_gap (g := fun ξ => clip c (L*symbol z U ξ)) σ hσ hA hN hD hW
    (clip_step hL p.radius.le U z) hU hR hL
  have he (ξ : Freq N) : symbol z U (ξ.compAddMonoidHom σ.toAddMonoidHom) =
      symbol z (Piece.shift γ U) ξ := Mid.pull_symbol hγ' U z ξ
  simp only [he] at hg
  have hm := restore_mass σ hσ hA hN hD hW
  have hb := collapse p hs hval hfreq htag hρ hγ hB hv hc h
  let d := ((box4 D).card:ℝ)
  let b := ((box4 (2*T)).card:ℝ)
  have hd : 0 < d := Nat.cast_pos.mpr (card_pos.mpr (box_nonempty D))
  have hn : 0 ≤ b/d := by unfold d b; positivity
  have hb' := mul_le_mul_of_nonneg_left hb hn
  have her : b/d * (windowPrice j * expense a (box4 D)) = restError T j D a := by
    change b/d * (windowPrice j * (d^2 * exp (-0.018*a))) =
      windowPrice j * d * b * exp (-0.018*a)
    field_simp
  rw [mul_add,mul_left_comm _ (basePrice j v),her] at hb'
  conv_lhs at hb' => lhs; rw [← abs_of_nonneg hn]
  rw [← abs_mul] at hb'
  unfold b d at hb'
  rw [hm] at hb'
  unfold response drift
  have hh := (abs_sub_abs_le_abs_sub _ _).trans hg
  linarith only [hb',hh]


end
end Quartic5.Low

end

section

/-! Cost of removing the exceptional physical coordinates. -/

namespace Quartic5.Low
open Finset Real Seven Quartic5.Small Quartic5.Creation Quartic5.Edge
open scoped Classical BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section
open scoped Matrix
open Supply Fock

variable {c v L R : ℝ} {T N : ℕ} [NeZero N] {A P U : Finset Quad} {z : Quad}

theorem young_square {u : ℝ} (hv : 0 < v) (hc : 0 ≤ c)
    (hu : |u| ≤ c) (x y : ℂ) :
    |u * ‖x‖^2 - u * ‖y‖^2| ≤
      v * (‖x‖^2 + ‖y‖^2) + c^2/v*‖x-y‖^2 := by
  rw [← mul_sub,abs_mul,sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _)
    (norm_nonneg _))]
  apply (mul_le_mul hu (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y)
    (by positivity : 0 ≤ ‖x‖+‖y‖)) (by positivity) hc).trans
  apply le_of_mul_le_mul_left _ hv
  rw [mul_add,← mul_assoc v _ (‖x-y‖^2),mul_div_cancel₀ _ hv.ne']
  nlinarith only [sq_nonneg (v*‖x‖-c*‖x-y‖/2),sq_nonneg (v*‖y‖-c*‖x-y‖/2),
    sq_nonneg (c*‖x-y‖)]

omit [NeZero N] in
theorem wave_diff (h : A ⊆ P) (ξ : Freq N) :
    wave P ξ - wave A ξ = wave (P \ A) ξ := by
  rw [sub_eq_iff_eq_add,wave,wave,wave,Finset.sum_sdiff h]

theorem delete_diff (hv : 0 < v) (hc : 0 ≤ c)
    (hP : P ⊆ box4 T) (h : A ⊆ P) (hN : 4*T < N) :
    |response N U P z L c - response N U A z L c| ≤
      2*v*(P.card:ℝ) + c^2/v * ((P \ A).card:ℝ) := by
  rw [response,response,← expect_sub_distrib]
  apply (abs_expect_le _ _).trans
  apply (expect_le_expect (s:=univ) fun ξ _ =>
    young_square hv hc (clip_radius hc (L*symbol z U ξ)) (wave P ξ) (wave A ξ)).trans
  simp only [wave_diff h,expect_add_distrib,← mul_expect,
    point_parseval hP hN,point_parseval (h.trans hP) hN,
    point_parseval (show P \ A ⊆ box4 T from sdiff_subset.trans hP) hN]
  have hk : (A.card:ℝ) ≤ P.card := by exact_mod_cast card_le_card h
  linarith only [mul_le_mul_of_nonneg_left hk hv.le]

theorem restore_deleted (hv : 0 < v) (hc : 0 ≤ c)
    (hP : P ⊆ box4 T) (h : A ⊆ P) (hN : 4*T < N)
    {r e : ℝ} (hr : 0 ≤ r)
    (hA : |response N U A z L c| ≤ r*(A.card:ℝ)+e) :
    |response N U P z L c| ≤ (2*v+r)*(P.card:ℝ) +
      c^2/v*((P \ A).card:ℝ) + e := by
  have ht := (abs_sub_abs_le_abs_sub _ _).trans
    (delete_diff (U:=U) (z:=z) (L:=L) hv hc hP h hN)
  have hk : (A.card:ℝ) ≤ P.card := by exact_mod_cast card_le_card h
  linarith only [ht,hA,mul_le_mul_of_nonneg_left hk hr]


open Mid Quartic5.Field

variable {J : Finset Label} {γ γinv : Quad} {B C : Finset (LabelSpace J)}
  {j : ℕ}

def allowed (J : Finset Label) : Finset (LabelSpace J) :=
  univ.filter fun x => ∀ i, x i ≠ 0

def restricted (T : ℕ) (γinv : Quad) (C : Finset (LabelSpace J)) :=
  (thinBox T).filter fun y => -labelMap J (Quartic5.prod γinv y) ∈ C

theorem restricted_sub (γinv : Quad) (C : Finset (LabelSpace J)) (T : ℕ) :
    restricted T γinv C ⊆ thinBox T := filter_subset _ _

theorem restricted_mem (γinv : Quad) (C : Finset (LabelSpace J)) (T : ℕ) :
    ∀ y ∈ restricted T γinv C, -labelMap J (Quartic5.prod γinv y) ∈ C :=
  fun _ hy => (mem_filter.mp hy).2

theorem inverse_shift (hγ : Quartic5.prod γinv γ = one)
    (hg : (normForm γ).natAbs = 1) (x : Quad) :
    reduce N (Quartic5.prod γinv x) = (Residue.unitAction N hg).symm (reduce N x) := by
  apply (Residue.unitAction N hg).injective
  rw [Residue.unitAction_reduce,AddEquiv.apply_symm_apply,← Quartic5.prod_assoc,
    Quartic5.prod_comm γ,hγ,one_prod]

theorem hits_no_label (hn : T.factorial ∣ N)
    (hJ : ∀ P ∈ J, Prime P ∧ P.absNorm ≤ T)
    (hγ : Quartic5.prod γinv γ = one) (hg : (normForm γ).natAbs = 1)
    (i : J) (x : Quad) (hx : x ∈ thinBox T) :
    residues N J i (reduce N (Quartic5.prod γinv x)) ≠ 0 := by
  rw [inverse_shift hγ hg]
  exact shift_avoid hn hg (hJ _ i.property).1 (hJ _ i.property).2 x hx

theorem all_allowed (hn : T.factorial ∣ N)
    (hJ : ∀ P ∈ J, Prime P ∧ P.absNorm ≤ T)
    (hγ : Quartic5.prod γinv γ = one) (hg : (normForm γ).natAbs = 1)
    (x : Quad) (hx : x ∈ thinBox T) :
    -labelMap J (Quartic5.prod γinv x) ∈ allowed J := by
  refine mem_filter.mpr ⟨mem_univ _,fun i => ?_⟩
  change -localMap i.val (Quartic5.prod γinv x) ≠ 0
  rw [neg_ne_zero,← gridMap_small hn (hJ _ i.property).1 (hJ _ i.property).2]
  exact hits_no_label hn hJ hγ hg i x hx

theorem exception_count (hn : T.factorial ∣ N)
    (hJ : ∀ P ∈ J, Prime P ∧ P.absNorm ≤ T)
    (hγ : Quartic5.prod γinv γ = one) (hg : (normForm γ).natAbs = 1)
    (hg' : (normForm γinv).natAbs = 1) (hh : Fintype.card (LabelSpace J) ≤ T)
    (hc : ((allowed J \ C).card:ℝ) ≤ 9*loss j*Fintype.card (LabelSpace J)) :
    ((thinBox T \ restricted T γinv C).card:ℝ) ≤ 243*loss j*Supply.volume T := by
  let D := allowed J \ C
  let E := (box4 T).filter fun x =>
    (fun i : J => localMap i.val (-(Quartic5.prod γinv x))) ∈ D
  have hs : thinBox T \ restricted T γinv C ⊆ E := by
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    refine mem_filter.mpr ⟨(mem_filter.mp (thinBox_subset T hx)).1,?_⟩
    change labelMap J (-(Quartic5.prod γinv x)) ∈ D
    rw [map_neg]
    exact mem_sdiff.mpr ⟨all_allowed hn hJ hγ hg x hx,
      fun h => hx' (mem_filter.mpr ⟨hx,h⟩)⟩
  have he := bad_card (fun P hP => (hJ P hP).1) hh D hg'
  have hi : 0 < (Fintype.card (LabelSpace J):ℝ) := by positivity
  apply le_of_mul_le_mul_right _ hi
  apply (mul_le_mul_of_nonneg_right (show ((thinBox T \ restricted T γinv C).card:ℝ) ≤
    E.card by exact_mod_cast card_le_card hs) hi.le).trans
  apply he.trans
  apply (mul_le_mul_of_nonneg_left hc (by positivity : (0:ℝ) ≤ 27*(2*(T:ℝ)+1)^4)).trans
  unfold Supply.volume
  exact le_of_eq (by ring)

end
end Quartic5.Low

end

section

/-!
Complete finite estimate, with a single scalar coefficient. Sizes of
matrix spaces no longer appear in the output.
-/

namespace Quartic5.Low
open Finset Real Seven Quartic5.Small Quartic5.Creation Quartic5.Edge
open scoped Classical BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section
open scoped Matrix
open Supply Fock
open Mid (Label)

def smallBox (j D : ℕ) (a : ℝ) :=
  16*windowPrice j*(2*(D:ℝ)+1)^4*exp (-0.018*a)

def coefficient (j D : ℕ) (a L R c v : ℝ) :=
  (2*v + (basePrice j v + drift D L R))*primeCap +
    (c^2/v * (243*loss j) + smallBox j D a) * L

variable {T N D j : ℕ} [NeZero N] {J : Finset Label} {γ γinv z : Quad}
  {A P U : Finset Quad} {a c v L R : ℝ} {B C : Finset (LabelSpace J)}
  {ρ : Grid N →+ LabelSpace J}
  {X : Steps (Grid N) (LabelSpace J) U}

set_option maxRecDepth 4000 in
theorem box_cost (T j D : ℕ) (a : ℝ) : restError T j D a ≤ smallBox j D a * volume T := by
  have ht : ((box4 (2*T:ℝ)).card:ℝ) ≤ 16 * volume T := by
    have hh := box_card_nat (2*T)
    push_cast at hh
    rw [hh,volume,show (16:ℝ) = 2^4 by norm_num,← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) T]) _
  rw [restError,box_card_nat]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht
    (by unfold windowPrice; positivity : 0 ≤ windowPrice j*(2*(D:ℝ)+1)^4)) (exp_pos _).le).trans
  unfold smallBox
  exact le_of_eq (by ring)

theorem use_coefficient (hv : 0 < v) (hL : 0 < L)
    (hP : (P.card:ℝ) ≤ primeCap * (volume T/L))
    (hd : ((P \ A).card:ℝ) ≤ 243*loss j*volume T) :
    (2*v+(basePrice j v+drift D L R))*(P.card:ℝ) +
      c^2/v*((P \ A).card:ℝ) + restError T j D a ≤
      coefficient j D a L R c v * (volume T/L) := by
  have hb : 0 ≤ 2*v+(basePrice j v+drift D L R) := by unfold basePrice drift; positivity
  apply (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hP hb)
    (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ c^2/v))) (box_cost T j D a)).trans
  conv_rhs => rw [coefficient,add_mul,mul_assoc _ L (volume T/L),mul_div_cancel₀ _ hL.ne']
  exact le_of_eq (by ring)

theorem physical (p : Plan j c v) (hs : X.Symmetric) (hval : ∀ u, X.val u = u.val)
    (hfreq : ∀ t, X.freq t = reduce N (Quartic5.prod t z))
    (htag : ∀ t, X.tag t = labelMap J (Quartic5.prod t z))
    (hρ : ∀ t, labelMap J t = ρ (reduce N t))
    (hγ : Quartic5.prod γinv γ = one) (hg : (normForm γ).natAbs = 1)
    (hg' : (normForm γinv).natAbs = 1)
    (hv : v ≤ 1) (hc : c ≤ 8*(j:ℝ)^60)
    (hN : 4*T < N) (hD : D ≤ T) (hn : T.factorial ∣ N)
    (hW : ∀ w ∈ box4 D, ‖Quartic5.prod γ w‖ ≤ T)
    (hU : ∀ u ∈ U, ‖Quartic5.prod u z‖ ≤ R) (hR : 0 ≤ R) (hL : 0 < L)
    (hP : ((thinBox T).card:ℝ) ≤ primeCap * (volume T / L))
    (hJ : ∀ P ∈ J, Prime P ∧ P.absNorm ≤ T) (hh : Fintype.card (LabelSpace J) ≤ T)
    (hcb : C ⊆ B)
    (hcost : ((allowed J \ C).card:ℝ) ≤ 9*loss j*Fintype.card (LabelSpace J))
    (h : AllCosts X j T a c v (L/U.card) B (box4 D)
      (vecWork γ γinv (restricted T γinv C) (labelMap J))) :
    |response N (Piece.shift γ U) (thinBox T) z L c| ≤
      coefficient j D a L R c v * (volume T/L) := by
  have hd := exception_count hn hJ hγ hg hg' hh hcost
  have hA := restricted_sub γinv C T
  have hA' : thinBox T ⊆ box4 T := (thinBox_subset T).trans (filter_subset _ _)
  have hr : 0 ≤ basePrice j v + drift D L R := by
    have hv' := p.level
    unfold basePrice drift
    positivity
  have hb := recover p hs hval hfreq htag hρ hγ hg
    (fun y hy => hcb (restricted_mem γinv C T y hy)) hv hc
    (hA.trans hA') hN hD hW hU hR hL.le h
  exact (restore_deleted p.level p.radius.le hA' hA hN hr hb).trans
    (use_coefficient p.level hL hP hd)


end
end Quartic5.Low

end

section

namespace Quartic5.Fock
open Filter Finset Real Quartic5.Field Fejer Mid Orders
open Seven (oneDegreeBand mem_oneDegreeBand mertens_oneDegreeBand)
open scoped Classical BigOperators Topology
noncomputable section

/-! Prime labels of large order and the cost of deleting a thin set. -/

theorem remove_band_cost {r s : ℝ} {c : ℝ} (hc : 0 ≤ c)
    (g : Ideal O → ℝ) (hg : ∀ P, Prime P → g P ≤ c/(P.absNorm:ℝ))
    (D : Finset (Ideal O)) (h : (D.card:ℝ) ≤ exp r) :
    (∑ P ∈ oneDegreeBand K r s, g P) ≤ (∑ P ∈ oneDegreeBand K r s \ D, g P) + c := by
  let A := oneDegreeBand K r s
  have hh := sum_sdiff (f := g) (show A ∩ D ⊆ A from inter_subset_left)
  rw [sdiff_inter_self_left] at hh
  have hu : (∑ P ∈ A ∩ D, g P) ≤ c := by
    calc
      _ ≤ ∑ _P ∈ A ∩ D, c/exp r := sum_le_sum fun P hP =>
        (hg P (Sieve.band_prime (mem_inter.mp hP).1)).trans
          (div_le_div_of_nonneg_left hc (exp_pos r)
            ((mem_oneDegreeBand K).mp (mem_inter.mp hP).1).2.1.le)
      _ = ((A ∩ D).card:ℝ)/exp r * c := by rw [sum_const,nsmul_eq_mul]; ring
      _ ≤ 1 * c := mul_le_mul_of_nonneg_right ((div_le_one (exp_pos _)).mpr
        ((Nat.cast_le.mpr (card_le_card inter_subset_right)).trans h)) hc
      _ = _ := one_mul _
  exact hh.symm.le.trans (add_le_add le_rfl hu)

theorem remove_band_weight {r s : ℝ} (D : Finset (Ideal O)) (h : (D.card:ℝ) ≤ exp r) :
    (∑ P ∈ oneDegreeBand K r s, 1/((P.absNorm:ℝ)-1)) ≤
      (∑ P ∈ oneDegreeBand K r s \ D, 1/((P.absNorm:ℝ)-1)) + 2 :=
  remove_band_cost (by norm_num : (0:ℝ) ≤ 2) _ (fun _ hp => Sieve.cost_le_twice hp) D h

theorem remove_band {r s : ℝ} (D : Finset (Ideal O)) (h : (D.card:ℝ) ≤ exp r) :
    (∑ P ∈ oneDegreeBand K r s, 1/(P.absNorm:ℝ)) ≤
      (∑ P ∈ oneDegreeBand K r s \ D, 1/(P.absNorm:ℝ)) + 1 :=
  remove_band_cost zero_le_one _ (fun _ _ => le_rfl) D h

theorem label_volume {J : Finset (Ideal O)} {s : ℝ} (hs : 12 ≤ s)
    (hp : ∀ P ∈ J, Prime P ∧ (P.absNorm:ℝ) ≤ exp s)
    (hm : (∑ P ∈ J, 1/(P.absNorm:ℝ)) ≤ 2 * s) :
    (Fintype.card (LabelSpace J):ℝ) ≤ exp (exp (2*s)) := by
  have hs' : 0 < s := by linarith
  have hc : (J.card:ℝ) ≤ 2*s*exp s := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hm (exp_pos s).le)
    rw [sum_mul,show (J.card:ℝ) = J.card • (1:ℝ) by rw [nsmul_eq_mul,mul_one]]
    refine card_nsmul_le_sum _ _ _ fun P hP => ?_
    rw [one_div,inv_mul_eq_div]
    exact (one_le_div (Sieve.norm_pos (hp P hP).1)).mpr (hp P hP).2
  have h2 : 2*s^2 ≤ exp s := by
    have h := pow_div_factorial_le_exp s hs'.le 3
    norm_num [Nat.factorial] at h
    linarith only [h,mul_le_mul_of_nonneg_right hs (sq_nonneg s)]
  rw [label_card (fun P hP => (hp P hP).1),Nat.cast_prod]
  calc
    _ ≤ ∏ _P ∈ J, exp s := Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun P hP => (hp P hP).2)
    _ = exp ((J.card:ℝ) * s) := by rw [prod_const,exp_nat_mul]
    _ ≤ exp (exp (2*s)) := by
      rw [exp_le_exp,two_mul,exp_add]
      apply (mul_le_mul_of_nonneg_right hc hs'.le).trans
      rw [show 2*s*exp s*s = 2*s^2 * exp s by ring]
      exact mul_le_mul_of_nonneg_right h2 (exp_pos s).le

theorem order_turn {P : Ideal O} (hp : Prime P) :
    let _ := wordField P hp
    orderOf ((wordResidue P hp).map (unitVec turn)) = orderOf (residueUnit P turn) := by
  change orderOf (Ideal.Quotient.mk (checked P) (ofQuad (unitVec turn))) = _
  rw [checked_eq hp,unitVec_eval,← residueUnit_val,orderOf_units]

def small_forbidden (z : Quad) (j : ℕ) :=
  primeDivisors (ofQuad z) ∪ smallOrderPrimes (j^1000)

theorem small_avoid {z : Quad} (hz : z ≠ 0) {P : Ideal O} {j : ℕ}
    (hp : Prime P) (hP : P ∉ small_forbidden z j) :
    let _ := wordField P hp
    (wordResidue P hp).map z ≠ 0 ∧ j^1000 ≤ orderOf ((wordResidue P hp).map (unitVec turn)) := by
  let _ := wordField P hp
  have hx : ofQuad z ≠ 0 := fun he => hz (ofQuad_inj (he.trans (map_zero ofQuad).symm))
  have hpi := Ideal.isPrime_of_prime hp
  constructor
  · change localMap P z ≠ 0
    intro he
    exact hP (mem_union_left _ ((mem_primeDivisors hx).mpr ⟨hpi,(localMap_zero hp z).mp he⟩))
  rw [order_turn hp]
  exact le_of_not_ge fun ho => hP (mem_union_right _ (mem_smallOrderPrimes hpi hp.ne_zero ho))

theorem small_forbidden_le (z : Quad) :
    ∀ᶠ j : ℕ in atTop, ((small_forbidden z j).card:ℝ) ≤ exp (20000*log j) := by
  let B := (primeDivisors (ofQuad z)).card
  filter_upwards [eventually_ge_atTop (B+18)] with j hj
  have hj' : 1 ≤ j := by omega
  have hj'' : 0 < (j:ℝ) := by exact_mod_cast hj'
  have hc : (small_forbidden z j).card ≤ B + 18 * (j^1000)^2 :=
    (card_union_le _ _).trans (Nat.add_le_add_left (smallOrderPrimes_card _) _)
  rw [← pow_mul,show (1000:ℕ)*2=2000 by decide] at hc
  have h1 : 1 ≤ j^2000 := one_le_pow₀ hj'
  have h2 : (small_forbidden z j).card ≤ j^20000 := by
    calc
      _ ≤ B + 18 * j^2000 := hc
      _ ≤ (B + 18) * j^2000 := by
        rw [add_mul]
        exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ h1) _
      _ ≤ j * j^2000 := Nat.mul_le_mul_right _ hj
      _ = j^(2000+1) := (pow_succ' j 2000).symm
      _ ≤ j^20000 := pow_le_pow_right₀ hj' (show (2000+1:ℕ) ≤ 20000 by decide)
  rw [show (20000:ℝ) = ((20000:ℕ):ℝ) by norm_num,exp_nat_mul,exp_log hj'',← Nat.cast_pow]
  exact Nat.cast_le.mpr h2

end
end Quartic5.Fock

end

section

/-!
The logarithmic window admits the low-frequency word and fibre lengths.
The constants below are uniform in the choice of a piece at this scale.
-/

open Finset Filter Real
open scoped Classical BigOperators
noncomputable section
namespace Quartic5.Low

variable {L b : ℝ} {A j q N : ℕ}

private lemma room_poly (d : ℕ) (D : ℝ) :
    ∀ᶠ j : ℕ in atTop, ∀ L : ℝ, 0 < L → (j:ℝ)^20 ≤ log L → D*(j:ℝ)^d ≤ L := by
  filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop (R := ℝ)
    |>.eventually ((tendsto_exp_div_pow_atTop d).eventually (eventually_ge_atTop D))]
    with j hj h L hL hl
  have h₁ : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have h₂ : (j:ℝ) ≤ (j:ℝ)^20 := le_self_pow₀ h₁ (by decide)
  rw [le_div_iff₀ (by positivity)] at h
  exact h.trans ((exp_le_exp.mpr (h₂.trans hl)).trans_eq (exp_log hL))

private lemma room_gap (hj : 3 ≤ (j:ℝ)) (hL : 20000001 ≤ L)
    (hn : 12*(j:ℝ)^110 ≤ L) (hl : log L ≤ 2*(j:ℝ)^20)
    (hq : (q:ℝ) ≤ 20*L) :
    log (Word.gapSize (j^110) q) ≤ ((j^22:ℕ):ℝ) := by
  have h₁ : 4*((j^110:ℕ):ℝ)+8 ≤ L := by
    push_cast
    linarith only [hL,hn]
  have h₂ : Word.ratio q ≤ L^2 := by
    unfold Word.ratio
    nlinarith only [hq,hL]
  have hh : Word.gapSize (j^110) q ≤ L^3 :=
    (mul_le_mul h₁ h₂ (by unfold Word.ratio; positivity) (by positivity)).trans_eq (by ring)
  refine (log_le_log (Word.gapScale _ _).pos hh).trans ?_
  rw [log_pow]
  push_cast
  calc
    _ ≤ 6*(j:ℝ)^20 := by linarith only [hl]
    _ ≤ (j:ℝ)^2*(j:ℝ)^20 :=
      mul_le_mul_of_nonneg_right (by nlinarith only [hj]) (by positivity)
    _ = _ := by ring

private lemma room_population (hA : 400 ≤ (A:ℝ)*b)
    (hu : (q:ℝ) ≤ 20*L) (hl : b*L^2 ≤ (N:ℝ)) :
    q^2 ≤ A*N := by
  have h : (q:ℝ)^2 ≤ (A:ℝ)*N := by
    calc
      _ ≤ (20*L)^2 := by gcongr
      _ = 400 * L^2 := by ring
      _ ≤ A*b * L^2 := mul_le_mul_of_nonneg_right hA (sq_nonneg _)
      _ = A*(b * L^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)
  exact_mod_cast h

private lemma room_diameter (hb : 0 < b) (hl : b*L^2 ≤ (N:ℝ))
    (hu : N ≤ Word.width 0 * q^2) : (√b/110)*L ≤ q := by
  have hN : (N:ℝ) ≤ 11979*(q:ℝ)^2 := by
    change N ≤ 11979*q^2 at hu
    exact_mod_cast hu
  rw [div_mul_eq_mul_div,div_le_iff₀ (by norm_num)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt hb.le]
  linarith only [hl,hN,sq_nonneg (q:ℝ)]

private lemma room_price (hj : 36000 ≤ j) (ha : A ≤ j) :
    (Word.width (j^22))^30 * (2*(j^110+1))^20 * (j^110+2)^5 * A^5 ≤ j^6110 := by
  have hj' : 1 ≤ j := by omega
  have hx : 1 ≤ j^110 := Nat.one_le_pow 110 j (by omega)
  have hw : Word.width (j^22) ≤ j^111 := by
    unfold Word.width
    have hy : j^22 ≤ j^110 := Nat.pow_le_pow_right hj' (by decide)
    rw [pow_succ]
    exact le_trans (by omega : 11979*(2*j^22+1) ≤ j^110*36000) (Nat.mul_le_mul_left _ hj)
  have hn : 2*(j^110+1) ≤ j^111 := by
    rw [pow_succ]
    exact le_trans (by omega : 2*(j^110+1) ≤ j^110*36000) (Nat.mul_le_mul_left _ hj)
  have hm : j^110+2 ≤ j^111 := by omega
  calc
    _ ≤ (j^111)^30 * (j^111)^20 * (j^111)^5 * j^5 := by gcongr
    _ = _ := by ring

private lemma room_fibre (hj : 1 ≤ j) (ha : 33275*A*3^6 ≤ j) :
    33275*A*(j^110+2)^6 ≤ j^1000 := by
  have hx : 1 ≤ j^110 := Nat.one_le_pow 110 j (by omega)
  calc
    _ ≤ 33275*A*(3*j^110)^6 := by gcongr; omega
    _ = (33275*A*3^6)*j^660 := by ring
    _ ≤ j*j^660 := by gcongr
    _ = j^661 := by rw [mul_comm, ← pow_succ]
    _ ≤ _ := pow_le_pow_right₀ hj (by decide : 661 ≤ 1000)

theorem room_late (hb : 0 < b) (t : ℝ) (u : Quad) :
    ∀ᶠ j : ℕ in atTop, ∀ T : ℕ, 2 ≤ T →
      (j:ℝ)^20 ≤ log (log T) → log (log T) ≤ 2*(j:ℝ)^20 →
      ∀ {C η θ : ℝ} {z γ : Quad} {q : ℕ} {U : Finset Quad},
        Piece t b C η θ z T q γ U →
        Word.Budget (j^110) q (j^22) (Fintype.card U) ∧
        (j^110+2)^6 * (33275*q^2) ≤ Fintype.card U * j^1000 ∧
        ∀ i, 2*((j^1000:ℕ):ℝ)*|Word.logAt t i u| ≤ q := by
  let A := ⌈400/b⌉₊
  let c := √b / 110
  have hc : 0 < c := by unfold c; positivity
  have hA : 400 ≤ (A:ℝ)*b := (div_le_iff₀ hb).mp (Nat.le_ceil _)
  have hu := eventually_all.mpr fun i => room_poly 1000 (2*|Word.logAt t i u|/c)
  filter_upwards [eventually_ge_atTop 36000, eventually_ge_atTop A,
    eventually_ge_atTop (33275*A*3^6), room_poly 0 20000001, room_poly 110 12,
    room_poly 6110 (1/c), hu]
    with j hj ha ha' hL hn hp hshift T hT hlo hhi C η θ z γ q U H
  have hL' : 0 < log T := log_pos (by exact_mod_cast (show 1 < T by omega))
  have h₁ : 3 ≤ (j:ℝ) := by exact_mod_cast (show 3 ≤ j by omega)
  have h₂ : 20000001 ≤ log T := by simpa using hL _ hL' hlo
  have hx : b*(log T)^2 ≤ (Fintype.card U:ℝ) := by simpa using H.lower
  have hN := room_population hA H.q_le hx
  have hq : c*log T ≤ (q:ℝ) :=
    room_diameter hb hx (H.window.total_bound (s:=0) H.scale.1)
  have hs := hp _ hL' hlo
  rw [div_mul_eq_mul_div,div_le_iff₀ hc,one_mul,mul_comm (log _)] at hs
  have hq' : j^6110 ≤ q := by exact_mod_cast (hs.trans hq)
  refine ⟨Word.Budget.of_size H.scale.1 (room_gap h₁ h₂ (hn _ hL' hlo) hhi H.q_le)
      hN ((room_price hj ha).trans hq'),
    Word.fiber_room hN (room_fibre (by omega) ha'), ?_⟩
  intro i
  have hh := hshift i _ hL' hlo
  rw [div_mul_eq_mul_div, div_le_iff₀ hc,mul_comm (log _)] at hh
  push_cast
  exact le_trans (by ring_nf; exact le_rfl) (hh.trans hq)

end Quartic5.Low

end
end
