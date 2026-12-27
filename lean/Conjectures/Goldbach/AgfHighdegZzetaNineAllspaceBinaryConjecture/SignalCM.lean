import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.RestoreCM
import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.BlockCM
import Conjectures.Goldbach.AntoCubicCosTwoPiNineAllspaceUniversalConjecture.ScalarTransfer

-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the ninth cyclotomic ring from ScalarTransfer in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section

/-! Physical-coordinate coefficients for the low-frequency window.
The minus sign in the coordinate matches the positive Fourier wave. -/
namespace NineCM.Fock
open Finset Seven Matrix
open scoped Classical MatrixOrder Matrix.Norms.L2Operator BigOperators Matrix ComplexConjugate
noncomputable section

open Edge Supply
variable {H : Type*} [AddCommGroup H] [DecidableEq H] {N : ℕ}
  {γ γinv : Triple} {A W : Finset Triple} {Y : Triple →+ H} {C : Finset H}

def vecWork (γ γinv : Triple) (P : Finset Triple) (Y : Triple →+ H)
    (x w : Triple) (i : H) : ℂ :=
  if x + NineCM.prod γ w ∈ P ∧ i = -Y (NineCM.prod γinv x + w) then 1 else 0

lemma undo_shift (hγ : NineCM.prod γinv γ = one) (x w : Triple) :
    NineCM.prod γinv (x + NineCM.prod γ w) = NineCM.prod γinv x + w := by
  change leftMul γinv (x + NineCM.prod γ w) = _
  rw [map_add]
  change NineCM.prod γinv x + NineCM.prod γinv (NineCM.prod γ w) = _
  rw [← NineCM.prod_assoc,hγ,one_prod]

lemma vecWork_mem {x w : Triple} (h : vecWork γ γinv A Y x w ≠ 0) :
    x + NineCM.prod γ w ∈ A := by
  by_contra hn
  exact h (by funext; simp [vecWork,hn])

lemma vecWork_eq (γ γinv : Triple) (A : Finset Triple) (Y : Triple →+ H) (x w : Triple) :
    vecWork γ γinv A Y x w =
      Pi.single (-Y (NineCM.prod γinv x + w)) (indicatorPacket γ A x w ()) := by
  funext i
  rw [Pi.single_apply,indicatorPacket,vecWork]
  split_ifs <;> tauto

lemma vecWork_hz {P : Type*} {F : P → Type*} [∀ p, AddCommGroup (F p)]
    {q : ∀ p, Grid N →+ F p} (hγ : NineCM.prod γinv γ = one)
    (hA : ∀ p y, y ∈ A → q p (reduce N (NineCM.prod γinv y)) ≠ 0)
    (x w : Triple) (hw : vecWork γ γinv A Y x w ≠ 0) (p : P) :
    q p (reduce N (NineCM.prod γinv x + w)) ≠ 0 := by
  rw [← undo_shift hγ]
  exact hA p _ (vecWork_mem hw)

variable [Fintype H]

lemma vecWork_norm (γ γinv : Triple) (A : Finset Triple) (Y : Triple →+ H) (x w : Triple) :
    (∑ i, ‖vecWork γ γinv A Y x w i‖^2) ≤ 1 := by
  by_cases hm : x + NineCM.prod γ w ∈ A
  · rw [sum_eq_single (-Y (NineCM.prod γinv x + w))]
    · simp [vecWork,hm]
    · exact fun i _ hi => by rw [vecWork,ite_eq_right (fun h => hi h.2)]; simp
    simp
  simp [vecWork,hm]

lemma vecWork_gate (hγ : NineCM.prod γinv γ = one)
    (hC : ∀ y ∈ A, -Y (NineCM.prod γinv y) ∈ C) (W : Finset Triple) (x : Triple) (ξ : Freq N) :
    Cubic81.Small.gate (Grid N) C ξ *ᵥ packet W (vecWork γ γinv A Y) x ξ =
      packet W (vecWork γ γinv A Y) x ξ := by
  rw [packet,mulVec_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [mulVec_smul]
  apply congrArg (_ • ·)
  funext i
  rw [Cubic81.Small.gate,mulVec_diagonal,vecWork]
  split
  · rw [one_mul]
  rename_i hi
  have he : ¬(x+NineCM.prod γ w ∈ A ∧ i = -Y (NineCM.prod γinv x + w)) :=
    fun h => hi (by rw [h.2,← undo_shift hγ]; exact hC _ h.1)
  rw [ite_eq_right he,mul_zero]

theorem vecWork_window {P : Type*} {F : P → Type*} [∀ p, AddCommGroup (F p)]
    [Fintype P] [∀ p, Fintype (F p)] [∀ p, Nontrivial (F p)]
    [NeZero N] {B : ℕ} {q : ∀ p, Grid N →+ F p}
    {L a S r c : ℝ} {T : Cubic81.Small.Symbol (Grid N) H} {Φ : P → Cubic81.Small.Symbol (Grid N) H}
    (s : Scale F L a S r c) (hL : L = 3 * Real.log B)
    (hq : Residues F q B L) (h : Symbols F q a S r c T Φ)
    (hγ : NineCM.prod γinv γ = one) (hδ : (normForm γinv).natAbs = 1)
    (hA : ∀ p y, y ∈ A → q p (reduce N (NineCM.prod γinv y)) ≠ 0) :
    WindowBound B a r W (vecWork γ γinv A Y) T :=
  window s hL hq h hδ (fun x _ w _ => vecWork_norm _ _ _ _ x w)
    (fun x _ w _ => vecWork_hz hγ hA x w)

def charVec (ψ : AddChar H ℂ) : H → ℂ := fun i => ψ i

lemma vecWork_fourier (γ γinv : Triple) (A : Finset Triple) (Y : Triple →+ H)
    (x w : Triple) (ψ : AddChar H ℂ) :
    star (charVec ψ) ⬝ᵥ vecWork γ γinv A Y x w =
      ψ (Y (NineCM.prod γinv x + w)) * indicatorPacket γ A x w () := by
  rw [vecWork_eq,dotProduct_single]
  rw [Pi.star_apply,charVec,Complex.star_def,← AddChar.inv_apply_eq_conj,
    AddChar.map_neg_eq_inv,inv_inv]

theorem packet_fourier {ρ : Grid N →+ H} (hρ : ∀ t, Y t = ρ (reduce N t))
    (γ γinv : Triple) (A W : Finset Triple) (x : Triple) (ξ : Freq N) (ψ : AddChar H ℂ) :
    star (charVec ψ) ⬝ᵥ packet W (vecWork γ γinv A Y) x ξ =
      ψ (Y (NineCM.prod γinv x)) *
        scalarPacket W γ A x (ξ + ψ.compAddMonoidHom ρ) := by
  rw [packet,dotProduct_sum,scalarPacket,mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [dotProduct_smul,vecWork_fourier,map_add,AddChar.map_add_eq_mul,hρ w,
    AddChar.add_apply,AddChar.compAddMonoidHom_apply,smul_eq_mul,indicatorPacket]
  ring

end
end NineCM.Fock

end

section

/-! The functional calculus acts on every eigenvector, including
vectors in repeated eigenspaces. A character basis then turns the
quadratic form into an average over scalar transforms. -/
namespace NineCM.Fock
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
end NineCM.Fock

end

section

/-! When the translation tag factors through the grid, averaging the
eigenvectors of the full step symbol gives the same scalar packet for
each internal character. This applies to any real spectral function. -/
namespace NineCM.Fock
open Finset Seven Matrix
open scoped Classical MatrixOrder Matrix.Norms.L2Operator BigOperators Matrix ComplexConjugate
noncomputable section

open Edge
variable {N : ℕ} [NeZero N] {H : Type*} [AddCommGroup H]
  {Y : Triple →+ H} {ρ : Grid N →+ H} {U : Finset Triple} {z : Triple}
  {X : Cubic81.Small.Steps (Grid N) H U}

lemma step_wave (hX : X.Symmetric) (hv : ∀ u, incl (X.val u) = u.val)
    (hf : ∀ t, X.freq t = reduce N (NineCM.prod (incl t) z))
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
  have hr : a.re = ∑ u ∈ U, (ξ (reduce N (NineCM.prod u z))).re := by
    unfold a
    simp only [Complex.re_sum,hf,hv]
    exact sum_coe_sort U (fun u => (ξ (reduce N (NineCM.prod u z))).re)
  change ((L/U.card:ℝ):ℂ) * a = _
  rw [he,hr,symbol,expect_eq_sum_div_card,← Complex.ofReal_mul]
  congr 1
  ring

variable [Fintype H] [DecidableEq H]

theorem full_character (hX : X.Symmetric) (hv : ∀ u, incl (X.val u) = u.val)
    (hf : ∀ t, X.freq t = reduce N (NineCM.prod (incl t) z))
    (ht : ∀ t, X.tag t = Y (NineCM.prod (incl t) z))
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
    (γ γinv : Triple) (A W : Finset Triple) (x : Triple) :
    (𝔼 ξ : Freq N, ∑ i, ‖packet W (vecWork γ γinv A Y) x ξ i‖^2) =
      𝔼 ξ : Freq N, ‖scalarPacket W γ A x ξ‖^2 := by
  change (𝔼 ξ : Freq N, vecSq (packet W (vecWork γ γinv A Y) x ξ)) = _
  simp_rw [char_mass,packet_fourier hρ,norm_mul,AddChar.norm_apply,one_mul]
  exact average_translate ρ (fun ξ => ‖scalarPacket W γ A x ξ‖^2)

theorem packet_cfc (hX : X.Symmetric) (hv : ∀ u, incl (X.val u) = u.val)
    (hf : ∀ t, X.freq t = reduce N (NineCM.prod (incl t) z))
    (ht : ∀ t, X.tag t = Y (NineCM.prod (incl t) z))
    (hρ : ∀ t, Y t = ρ (reduce N t))
    (γ γinv : Triple) (A W : Finset Triple) (x : Triple) (L : ℝ) (g : ℝ → ℝ) :
    (𝔼 ξ : Freq N,
      (star (packet W (vecWork γ γinv A Y) x ξ) ⬝ᵥ
        (cfc g (X.full (L/U.card) ξ) *ᵥ packet W (vecWork γ γinv A Y) x ξ)).re) =
      𝔼 ξ : Freq N, g (L*symbol z U ξ) * ‖scalarPacket W γ A x ξ‖^2 := by
  have he (ξ : Freq N) := char_cfc (X.full_hermitian hX (L/U.card) ξ) g
    (fun ψ => L * symbol z U (ξ + ψ.compAddMonoidHom ρ))
    (full_character hX hv hf ht hρ L ξ) (packet W (vecWork γ γinv A Y) x ξ)
  simp_rw [he,packet_fourier hρ,norm_mul,AddChar.norm_apply,one_mul]
  exact average_translate ρ (fun ξ => g (L*symbol z U ξ) * ‖scalarPacket W γ A x ξ‖^2)

theorem packet_trim (hX : X.Symmetric) (hv : ∀ u, incl (X.val u) = u.val)
    (hf : ∀ t, X.freq t = reduce N (NineCM.prod (incl t) z))
    (ht : ∀ t, X.tag t = Y (NineCM.prod (incl t) z))
    (hρ : ∀ t, Y t = ρ (reduce N t))
    {γ γinv : Triple} {A : Finset Triple} {C : Finset H}
    (hγ : NineCM.prod γinv γ = one)
    (hC : ∀ y ∈ A, -Y (NineCM.prod γinv y) ∈ C)
    (W : Finset Triple) (x : Triple) (L R : ℝ) :
    (𝔼 ξ : Freq N,
      (star (packet W (vecWork γ γinv A Y) x ξ) ⬝ᵥ
        (X.trim (L/U.card) C R ξ *ᵥ packet W (vecWork γ γinv A Y) x ξ)).re) =
      𝔼 ξ : Freq N, Cubic81.Small.clip R (L*symbol z U ξ) * ‖scalarPacket W γ A x ξ‖^2 := by
  rw [← packet_cfc hX hv hf ht hρ γ γinv]
  refine expect_congr rfl fun ξ _ => ?_
  rw [Cubic81.Small.Steps.trim,Cubic81.Small.cutMatrix,← mulVec_mulVec,vecWork_gate hγ hC,
    ← mulVec_mulVec,← mul_symm (Cubic81.Small.gate_hermitian C ξ),vecWork_gate hγ hC]

lemma symbol_step (U : Finset Triple) (z : Triple) (ξ ψ : Freq N) :
    |symbol z U (ξ+ψ) - symbol z U ξ| ≤
      𝔼 u ∈ U, ‖ψ (reduce N (NineCM.prod u z)) - 1‖ := by
  rw [symbol,symbol,← expect_sub_distrib]
  apply (abs_expect_le _ _).trans
  refine expect_le_expect fun u _ => ?_
  rw [← Complex.sub_re,AddChar.add_apply,← mul_sub_one]
  apply (Complex.abs_re_le_norm _).trans_eq
  rw [norm_mul,AddChar.norm_apply,one_mul]

lemma clip_step {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R)
    (U : Finset Triple) (z : Triple) (ξ ψ : Freq N) :
    |Cubic81.Small.clip R (L*symbol z U (ξ+ψ)) - Cubic81.Small.clip R (L*symbol z U ξ)| ≤
      L * 𝔼 u ∈ U, ‖ψ (reduce N (NineCM.prod u z)) - 1‖ := by
  apply (Cubic81.Small.clip_lip hR _ _).trans
  rw [← mul_sub,abs_mul,abs_of_nonneg hL]
  exact mul_le_mul_of_nonneg_left (symbol_step U z ξ ψ) hL


end
end NineCM.Fock

end
