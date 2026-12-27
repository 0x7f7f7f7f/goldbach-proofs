import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.CorrelationCM

-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the ninth cyclotomic ring from RealWindows in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section

/-! Parseval at the window centres. The positive wave convention
introduces the difference ξ − η∘ρ in the small box factor. -/
namespace NineCM.Fock
open Finset Seven Matrix
open scoped Classical MatrixOrder Matrix.Norms.L2Operator BigOperators Matrix ComplexConjugate
noncomputable section

open Supply Edge
variable {N B D : ℕ} [NeZero N] {X P W : Finset Triple} {γ : Triple}

def scalarPacket (W : Finset Triple) (γ : Triple) (P : Finset Triple)
    (x : Triple) (ξ : Freq N) : ℂ :=
  ∑ w ∈ W, ξ (reduce N w) * (if x + NineCM.prod γ w ∈ P then 1 else 0)

lemma box_parseval (f : Triple → ℂ) {R : ℝ} (hx : ∀ x ∈ X, ‖x‖ ≤ R)
    (hn : 2*R < (N:ℝ)) :
    (𝔼 η : Freq N, ‖∑ x ∈ X, f x * η (reduce N x)‖^2) =
      ∑ x ∈ X, ‖f x‖^2 := by
  have hp (η : Freq N) (x y : Triple) :
      f x * η (reduce N x) * conj (f y * η (reduce N y)) =
        (f x * conj (f y)) * η (reduce N (x-y)) := by
    rw [map_mul,map_sub,AddChar.map_sub_eq_div,div_eq_mul_inv,AddChar.inv_apply_eq_conj]
    ring
  have he (z : ℂ) : ‖z‖^2 = (z * conj z).re := by
    rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  have hd (x) (hx' : x ∈ X) (y) (hy : y ∈ X) :
      reduce N (x-y) = 0 ↔ y = x := by
    constructor
    · intro h
      have ht : ‖x-y‖ < (N:ℝ) :=
        (norm_sub_le x y).trans_lt (by linarith only [hx x hx',hx y hy,hn])
      exact (sub_eq_zero.mp (small_eq_zero ht h)).symm
    rintro rfl
    simp
  simp_rw [he]
  rw [← Complex.re_expect]
  simp_rw [map_sum,sum_mul,mul_sum,hp,expect_sum_comm,← mul_expect,
    AddChar.expect_apply_eq_ite,Complex.re_sum]
  refine sum_congr rfl fun x hx' => ?_
  rw [sum_eq_single_of_mem x hx']
  · simp
  intro y hy hy'
  rw [ite_eq_right (mt (hd x hx' y hy).mp hy'),mul_zero]
  rfl

omit [NeZero N] in
lemma translated_wave (P X : Finset Triple) (d : Triple) (η : Freq N)
    (hX : ∀ y ∈ P, y-d ∈ X) :
    (∑ x ∈ X, (if x+d ∈ P then (1:ℂ) else 0) * η (reduce N x)) =
      wave P η * η (-reduce N d) := by
  simp only [ite_mul,one_mul,zero_mul,← sum_filter]
  unfold wave
  rw [sum_mul]
  symm
  refine sum_bij' (fun y _ => y-d) (fun x _ => x+d)
    (fun y hy => mem_filter.mpr ⟨hX y hy,by simpa using hy⟩) (fun x hx => (mem_filter.mp hx).2)
    (fun y _ => sub_add_cancel y d) (fun x _ => add_sub_cancel_right x d) ?_
  intro y _
  rw [map_sub,sub_eq_add_neg,AddChar.map_add_eq_mul]

omit [NeZero N] in
lemma packet_wave (ρ : Grid N ≃+ Grid N)
    (hρ : ∀ x, ρ (reduce N x) = reduce N (NineCM.prod γ x))
    (hP : P ⊆ box3 B) (hW : ∀ w ∈ W, ‖NineCM.prod γ w‖ ≤ B)
    (ξ η : Freq N) :
    (∑ x ∈ box3 (2*B), scalarPacket W γ P x ξ * η (reduce N x)) =
      wave P η * wave W (ξ - η.compAddMonoidHom ρ.toAddMonoidHom) := by
  simp only [scalarPacket,sum_mul,mul_assoc]
  rw [sum_comm]
  conv_rhs =>
    arg 2
    rw [wave]
  rw [mul_sum]
  refine sum_congr rfl fun w hw => ?_
  have hX : ∀ y ∈ P, y - NineCM.prod γ w ∈ box3 (2*B) := by
    intro y hy
    exact box_mem.mpr ((norm_sub_le _ _).trans (by
      linarith only [box_mem.mp (hP hy),hW w hw]))
  rw [← mul_sum,translated_wave P _ _ η hX,AddChar.sub_apply,AddChar.compAddMonoidHom_apply,
    AddEquiv.coe_toAddMonoidHom,map_neg ρ,hρ]
  ring

theorem packet_parseval (ρ : Grid N ≃+ Grid N)
    (hρ : ∀ x, ρ (reduce N x) = reduce N (NineCM.prod γ x))
    (hP : P ⊆ box3 B) (hN : 4*B < N) (hW : ∀ w ∈ W, ‖NineCM.prod γ w‖ ≤ B)
    (ξ : Freq N) :
    (∑ x ∈ box3 (2*B), ‖scalarPacket W γ P x ξ‖^2) =
      𝔼 η : Freq N, ‖wave P η‖^2 *
        ‖wave W (ξ - η.compAddMonoidHom ρ.toAddMonoidHom)‖^2 := by
  have hn : 2*(2*(B:ℝ)) < N := by
    linarith only [show (4:ℝ)*B < N by exact_mod_cast hN]
  rw [← box_parseval (N := N) (fun x => scalarPacket W γ P x ξ)
    (fun _ hx => box_mem.mp hx) hn]
  refine expect_congr rfl fun η _ => ?_
  rw [packet_wave ρ hρ hP hW,norm_mul,mul_pow]

def smoothed (W : Finset Triple) (g : Freq N → ℝ) (ξ : Freq N) :=
  𝔼 υ, g (ξ+υ) * ‖wave W υ‖^2

lemma smoothed_eq (W : Finset Triple) (g : Freq N → ℝ) (ξ : Freq N) :
    smoothed W g ξ = 𝔼 υ, g υ * ‖wave W (υ-ξ)‖^2 := by
  rw [smoothed,Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card]
  refine congrArg (· / _) (Fintype.sum_equiv (Equiv.addLeft ξ) _ _ fun υ => ?_)
  rw [show (Equiv.addLeft ξ) υ = ξ+υ from rfl,add_sub_cancel_left]

theorem packet_total (ρ : Grid N ≃+ Grid N)
    (hρ : ∀ x, ρ (reduce N x) = reduce N (NineCM.prod γ x))
    (hP : P ⊆ box3 B) (hN : 4*B < N) (hW : ∀ w ∈ W, ‖NineCM.prod γ w‖ ≤ B)
    (g : Freq N → ℝ) :
    (box3 (2*B)).card * (𝔼 x ∈ box3 (2*B), 𝔼 ξ,
      g ξ * ‖scalarPacket W γ P x ξ‖^2) =
      𝔼 η, smoothed W g (η.compAddMonoidHom ρ.toAddMonoidHom) * ‖wave P η‖^2 := by
  rw [card_mul_expect,← expect_sum_comm]
  simp_rw [← mul_sum,packet_parseval ρ hρ hP hN hW,mul_expect]
  rw [expect_comm]
  refine expect_congr rfl fun η _ => ?_
  rw [smoothed_eq,expect_mul]
  exact expect_congr rfl fun ξ _ => by ring

lemma window_parseval (hN : 4*B < N) (hD : D ≤ B) :
    (𝔼 ξ : Freq N, ‖wave (box3 D) ξ‖^2) = ((box3 D).card:ℝ) := by
  apply Edge.parseval (fun _ hx => box_mem.mp hx)
  exact_mod_cast (by omega : 2*D < N)

lemma point_parseval (hP : P ⊆ box3 B) (hN : 4*B < N) :
    (𝔼 ξ : Freq N, ‖wave P ξ‖^2) = (P.card:ℝ) := by
  apply Edge.parseval (fun _ hx => box_mem.mp (hP hx))
  exact_mod_cast (by omega : 2*B < N)

theorem restore_mass (ρ : Grid N ≃+ Grid N)
    (hρ : ∀ x, ρ (reduce N x) = reduce N (NineCM.prod γ x))
    (hP : P ⊆ box3 B) (hN : 4*B < N) (hD : D ≤ B)
    (hW : ∀ w ∈ box3 D, ‖NineCM.prod γ w‖ ≤ B) :
    (box3 (2*B)).card / ((box3 D).card:ℝ) *
      (𝔼 x ∈ box3 (2*B), 𝔼 ξ : Freq N, ‖scalarPacket (box3 D) γ P x ξ‖^2) = P.card := by
  have hn : 0 < ((box3 D).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (box_nonempty D))
  have he := packet_total ρ hρ hP hN hW (fun _ => (1:ℝ))
  simp only [smoothed,one_mul,window_parseval hN hD,← mul_expect,point_parseval hP hN] at he
  rw [div_mul_eq_mul_div,he,mul_div_cancel_left₀ _ hn.ne']


end
end NineCM.Fock

end

section

/-! The cubic smoothing kernel and the scalar restoration error.
The Lipschitz assumption uses a single average over the displacement
pool, also covering maxima over collections of frequency translates. -/
namespace NineCM.Fock
open Finset Seven Matrix
open scoped Classical MatrixOrder Matrix.Norms.L2Operator BigOperators Matrix ComplexConjugate
noncomputable section

open Supply Edge
variable {N B D : ℕ} [NeZero N] {P U : Finset Triple} {γ z : Triple}
  {R Λ : ℝ} {g : Freq N → ℝ}

lemma overlap_correlation (W : Finset Triple) (d : Triple) :
    ((overlap W d).card:ℝ) ≤
      𝔼 ξ : Freq N, (ξ (reduce N d)).re * ‖wave W ξ‖^2 := by
  rw [correlation]
  have he : ((overlap W d).card:ℝ) =
      ∑ x ∈ W, if x+d ∈ W then (1:ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  rw [he]
  refine sum_le_sum fun x _ => ?_
  split
  · rename_i hx
    apply le_trans _ (single_le_sum (f := fun y =>
      if reduce N (x+d-y) = 0 then (1:ℝ) else 0) (fun _ _ => by split <;> norm_num) hx)
    simp
  exact sum_nonneg fun _ _ => by split <;> norm_num

lemma char_dist_sq (ξ : Freq N) (u : Grid N) :
    ‖ξ u - 1‖^2 = 2 * (1 - (ξ u).re) := by
  have h := congrArg (fun x : ℝ => x^2) (AddChar.norm_apply ξ u)
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im] at h ⊢
  linarith only [h]

lemma dist_second (hN : 4*B < N) (hD : D ≤ B) {u : Triple} (hu : ‖u‖ ≤ R) :
    (𝔼 ξ : Freq N, ‖ξ (reduce N u)-1‖^2 * ‖wave (box3 D) ξ‖^2) ≤
      24*R/(2*D+1) * (box3 D).card := by
  have he (ξ : Freq N) :
      ‖ξ (reduce N u)-1‖^2 * ‖wave (box3 D) ξ‖^2 =
      2 * (‖wave (box3 D) ξ‖^2 - (ξ (reduce N u)).re * ‖wave (box3 D) ξ‖^2) := by
    rw [char_dist_sq]; ring
  simp_rw [he]
  rw [← mul_expect,expect_sub_distrib,window_parseval hN hD]
  apply le_trans _ (show 2*(12*R*(2*D+1)^5) = 24*R/(2*D+1) * ((box3 D).card:ℝ) by
    rw [box_card_nat]
    field_simp
    ring).le
  exact mul_le_mul_of_nonneg_left
    ((sub_le_sub_left (overlap_correlation (N := N) (box3 D) u) _).trans
      (overlap_le D hu)) zero_le_two

lemma dist_first (hN : 4*B < N) (hD : D ≤ B) {u : Triple} (hu : ‖u‖ ≤ R) :
    (𝔼 ξ : Freq N, ‖ξ (reduce N u)-1‖ * ‖wave (box3 D) ξ‖^2) ≤
      Real.sqrt (24*R/(2*D+1)) * (box3 D).card := by
  have hR := (norm_nonneg u).trans hu
  have hh := expect_mul_sq_le_sq_mul_sq univ
    (fun ξ : Freq N => ‖ξ (reduce N u)-1‖ * ‖wave (box3 D) ξ‖)
    (fun ξ => ‖wave (box3 D) ξ‖)
  simp only [mul_assoc,← sq,mul_pow] at hh
  rw [window_parseval hN hD] at hh
  apply le_of_sq_le_sq _ (by positivity)
  apply hh.trans
  rw [mul_pow,Real.sq_sqrt (by positivity),sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (dist_second hN hD hu) (Nat.cast_nonneg _)

lemma shift_mean (hN : 4*B < N) (hD : D ≤ B)
    (hU : ∀ u ∈ U, ‖NineCM.prod u z‖ ≤ R) :
    (𝔼 ξ : Freq N, (𝔼 u ∈ U, ‖ξ (reduce N (NineCM.prod u z)) - 1‖) *
      ‖wave (box3 D) ξ‖^2) ≤ Real.sqrt (24*R/(2*D+1)) * (box3 D).card := by
  simp_rw [expect_mul]
  rw [expect_comm]
  rcases U.eq_empty_or_nonempty with rfl | h
  · rw [expect_empty]
    positivity
  exact expect_le h fun u hu => dist_first hN hD (hU _ hu)

lemma smoothed_gap (hN : 4*B < N) (hD : D ≤ B)
    (hLip : ∀ ξ ψ, |g (ξ+ψ) - g ξ| ≤
      Λ * 𝔼 u ∈ U, ‖ψ (reduce N (NineCM.prod u z)) - 1‖)
    (hU : ∀ u ∈ U, ‖NineCM.prod u z‖ ≤ R) (hΛ : 0 ≤ Λ) (ξ : Freq N) :
    |g ξ - smoothed (box3 D) g ξ / ((box3 D).card:ℝ)| ≤
      Λ * Real.sqrt (24*R/(2*D+1)) := by
  have hp : 0 < ((box3 D).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (box_nonempty D))
  have hdiv (u t : ℝ) :
      u / ((box3 D).card:ℝ) - t = (u - t * (box3 D).card) / (box3 D).card := by
    rw [sub_div,mul_div_cancel_right₀ _ hp.ne']
  rw [abs_sub_comm,hdiv,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (shift_mean hN hD hU) hΛ)
  unfold smoothed
  rw [← window_parseval hN hD,mul_expect,← expect_sub_distrib,mul_expect]
  refine (abs_expect_le _ _).trans (expect_le_expect fun ψ _ => ?_)
  rw [← sub_mul,abs_mul,abs_of_nonneg (sq_nonneg ‖wave (box3 D) ψ‖),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hLip _ _) (sq_nonneg _)

theorem restore_gap (ρ : Grid N ≃+ Grid N)
    (hρ : ∀ x, ρ (reduce N x) = reduce N (NineCM.prod γ x))
    (hP : P ⊆ box3 B) (hN : 4*B < N) (hD : D ≤ B)
    (hW : ∀ w ∈ box3 D, ‖NineCM.prod γ w‖ ≤ B)
    (hLip : ∀ ξ ψ, |g (ξ+ψ) - g ξ| ≤
      Λ * 𝔼 u ∈ U, ‖ψ (reduce N (NineCM.prod u z)) - 1‖)
    (hU : ∀ u ∈ U, ‖NineCM.prod u z‖ ≤ R) (_hR : 0 ≤ R) (hΛ : 0 ≤ Λ) :
    |(𝔼 η : Freq N, g (η.compAddMonoidHom ρ.toAddMonoidHom) * ‖wave P η‖^2) -
      (box3 (2*B)).card / ((box3 D).card:ℝ) *
        (𝔼 x ∈ box3 (2*B), 𝔼 ξ : Freq N,
          g ξ * ‖scalarPacket (box3 D) γ P x ξ‖^2)| ≤
      Λ * Real.sqrt (24*R/(2*D+1)) * P.card := by
  rw [div_mul_eq_mul_div,packet_total ρ hρ hP hN hW,expect_div,← expect_sub_distrib,
    ← point_parseval hP hN,mul_expect]
  refine (abs_expect_le _ _).trans (expect_le_expect fun η _ => ?_)
  rw [← div_mul_eq_mul_div,← sub_mul,abs_mul,abs_of_nonneg (sq_nonneg ‖wave P η‖)]
  exact mul_le_mul_of_nonneg_right (smoothed_gap hN hD hLip hU hΛ _) (sq_nonneg _)

end
end NineCM.Fock

end

section

/-! Scalar row data as a one-dimensional positive matrix symbol.
Taking absolute values of the mask preserves all local squares. -/
namespace NineCM.Fock
open Finset Seven Matrix
open scoped Classical MatrixOrder Matrix.Norms.L2Operator BigOperators Matrix ComplexConjugate
noncomputable section

open Edge Supply

def blockOne (t : ℝ) : Matrix Unit Unit ℂ := t • (1 : Matrix Unit Unit ℂ)

lemma blockOne_cap {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ blockOne t ∧ blockOne t ≤ 1 := by
  constructor
  · exact smul_nonneg ht zero_le_one
  exact (smul_le_smul_of_nonneg_right ht' zero_le_one).trans_eq (one_smul _ _)

lemma blockOne_sub (x y : ℝ) : ‖blockOne x - blockOne y‖ = |x-y| := by
  rw [blockOne,blockOne,← sub_smul,norm_smul,NormOneClass.norm_one,mul_one,Real.norm_eq_abs]

lemma blockOne_quad (t : ℝ) (u : Unit → ℂ) :
    (star u ⬝ᵥ (blockOne t *ᵥ u)).re = t * ‖u ()‖^2 := by
  rw [blockOne,smul_mulVec,one_mulVec,dotProduct_smul,Complex.real_smul,
    Complex.re_ofReal_mul,vecSq_dot_re]
  simp [vecSq]

lemma blockOne_mask (t : ℝ) (u : Unit → ℂ) :
    (∑ i, ‖(blockOne |t| *ᵥ u) i‖^2) = t^2 * ‖u ()‖^2 := by
  rw [blockOne,smul_mulVec,one_mulVec]
  simp [Real.norm_eq_abs,mul_pow,sq_abs]

lemma blockOne_rare {I : Type*} [Fintype I] [Nonempty I] (φ : I → ℝ) :
    ‖𝔼 i, (blockOne |φ i|)^4‖ = 𝔼 i, φ i ^ 4 := by
  have h4 : Even 4 := by decide
  have hp : 0 ≤ 𝔼 i, φ i ^ 4 := expect_nonneg fun _ _ => by positivity
  have he : (𝔼 i, (blockOne |φ i|)^4) = blockOne (𝔼 i, φ i ^ 4) := by
    simp only [blockOne,smul_pow,one_pow,h4.pow_abs]
    rw [mat_average,← Finset.sum_smul,smul_smul,Fintype.expect_eq_sum_div_card,
      div_eq_inv_mul]
  rw [he,blockOne,norm_smul,NormOneClass.norm_one,mul_one,Real.norm_eq_abs,abs_of_nonneg hp]

lemma square_control {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    |u^2-v^2| ≤ 2 * |u-v| := by
  rw [sq_sub_sq,abs_mul]
  exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith only [hu,hv])) (abs_nonneg _)

variable {P Γ : Type*} [AddCommGroup Γ] {F : P → Type*} [∀ p, AddCommGroup (F p)]
  [Fintype P] [∀ p, Fintype (F p)] {a S r c L : ℝ}

lemma scalar_local {π : ∀ p, Γ →+ F p} {Ψ : AddChar Γ ℂ → ℝ} {φ : P → AddChar Γ ℂ → ℝ}
    (h : ScalarLocal F π a r c Ψ φ) :
    Local F π a r c (fun ξ => blockOne (Ψ ξ ^ 2)) (fun p ξ => blockOne |φ p ξ|) := by
  intro β u hu
  let v : SieveSpace F := WithLp.toLp 2 fun y => u y ()
  have hv (y) : v y = u y () := rfl
  have hh (p y) : rowMean F p v y = mean F p u y () := by
    rw [rowMean_apply,mean_eq,Pi.smul_apply,Finset.sum_apply]
    rfl
  have h0 : ∀ y, v y ≠ 0 → bill F (rowActive F y) ≤ a := by
    exact fun y hy => hu y (fun e => hy (by rw [hv,e]; rfl))
  have he := h β v h0
  simp only [EuclideanSpace.norm_sq_eq,rowCut_apply,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    hv,hh] at he
  simp only [blockOne_quad,blockOne_mask]
  simp only [Fintype.sum_unique]
  linarith only [he]

variable {N : ℕ} [NeZero N] {q : ∀ p, Grid N →+ F p}
  {Ψ : Freq N → ℝ} {φ : P → Freq N → ℝ}

theorem ScalarSymbols.blocks (h : ScalarSymbols F q a S r c Ψ φ) (s : Scale F L a S r c) :
    Symbols F q a S r c (fun ξ => blockOne (Ψ ξ^2)) (fun p ξ => blockOne |φ p ξ|) := by
  have h2 : 2 ≤ Real.exp (a/2000) := by
    linarith only [Real.add_one_le_exp (a/2000),s.small,s.cut,s.log_lower]
  have he : 2 * (Real.exp (a/2000)/N) ≤ Real.exp (a/1000)/N := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add]; congr 1; ring)) (Nat.cast_nonneg _)
  refine ⟨?_,?_,?_,?_,?_,scalar_local h.lower,?_,?_⟩
  · simpa using (Real.one_le_exp_iff.mpr (by linarith only [s.base] : 0 ≤ a/1000))
  · intro ξ
    apply blockOne_cap (sq_nonneg _)
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (h.target _)
  · exact fun p ξ => blockOne_cap (abs_nonneg _) (h.mask p ξ)
  · intro p ξ χ
    simp only [h.fixed p ξ χ]
  · intro p
    rw [blockOne_rare]
    exact h.rare p
  · intro β i
    rw [blockOne_sub]
    exact (square_control (h.target _) (h.target _)).trans
      ((mul_le_mul_of_nonneg_left (h.target_step β i) zero_le_two).trans he)
  intro p β i
  rw [blockOne_sub]
  apply (abs_abs_sub_abs_le _ _).trans
  apply (h.mask_step p β i).trans
  exact (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans he

def indicatorPacket (γ : Triple) (A : Finset Triple) (x w : Triple) (_ : Unit) : ℂ :=
  if x + NineCM.prod γ w ∈ A then 1 else 0

omit [NeZero N] in
lemma indicator_apply (γ : Triple) (A W : Finset Triple) (x : Triple) (ξ : Freq N) :
    packet W (indicatorPacket γ A) x ξ () = scalarPacket W γ A x ξ := by
  simp only [packet,indicatorPacket,Finset.sum_apply,Pi.smul_apply,scalarPacket,smul_eq_mul]

variable [∀ p, Nontrivial (F p)] {B D : ℕ} {W A U : Finset Triple}
  {γ z : Triple} {ρ : Grid N ≃+ Grid N} {R Λ : ℝ}

theorem scalar_window (s : Scale F L a S r c) (hL : L = 3*Real.log B)
    (hq : Residues F q B L) (h : ScalarSymbols F q a S r c Ψ φ)
    (hγ : (normForm γ).natAbs = 1)
    (hρ : ∀ x, ρ (reduce N x) = reduce N (NineCM.prod γ x))
    (hPq : ∀ p x, x ∈ A → q p (ρ.symm (reduce N x)) ≠ 0) :
    (𝔼 x ∈ box3 (2*B), 𝔼 ξ : Freq N, Ψ ξ ^ 2 * ‖scalarPacket W γ A x ξ‖^2) ≤
      r⁻¹ * (𝔼 x ∈ box3 (2*B), 𝔼 ξ : Freq N, ‖scalarPacket W γ A x ξ‖^2) +
      (W.card:ℝ)^2 * Real.exp (-0.018*a) := by
  obtain ⟨δ,hδ,hδ'⟩ := inverse_exists hγ
  have he (x w) :
      reduce N (NineCM.prod δ x + w) = ρ.symm (reduce N (x+NineCM.prod γ w)) := by
    apply ρ.injective
    rw [map_add,map_add ρ,hρ,hρ,← NineCM.prod_assoc,NineCM.prod_comm γ,hδ,one_prod,
      ρ.apply_symm_apply,map_add]
  have hf (x : Triple) (_ : x ∈ box3 (2*B)) (w) (_ : w ∈ W) :
      (∑ i, ‖indicatorPacket γ A x w i‖^2) ≤ 1 := by
    by_cases hx : x + NineCM.prod γ w ∈ A <;> simp [indicatorPacket,hx]
  have hz (x : Triple) (_ : x ∈ box3 (2*B)) (w) (_ : w ∈ W)
      (hw : indicatorPacket γ A x w ≠ 0) (p) :
      q p (reduce N (NineCM.prod δ x + w)) ≠ 0 := by
    rw [he]
    exact hPq p _ (by_contra fun h' => hw (by funext; simp [indicatorPacket,h']))
  have ht := window s hL hq (h.blocks s) hδ' hf hz
  simpa only [WindowBound,blockOne_quad,Fintype.sum_unique,show (default:Unit) = () from rfl,indicator_apply] using ht

theorem restore_scalar (s : Scale F L a S r c) (hL : L = 3*Real.log B)
    (hq : Residues F q B L) (h : ScalarSymbols F q a S r c Ψ φ)
    (hγ : (normForm γ).natAbs = 1)
    (hρ : ∀ x, ρ (reduce N x) = reduce N (NineCM.prod γ x))
    (hP : A ⊆ box3 B) (hN : 4*B < N) (hD : D ≤ B)
    (hW : ∀ w ∈ box3 D, ‖NineCM.prod γ w‖ ≤ B)
    (hPq : ∀ p x, x ∈ A → q p (ρ.symm (reduce N x)) ≠ 0)
    (hLip : ∀ ξ ψ, |Ψ (ξ+ψ)^2 - Ψ ξ^2| ≤
      Λ * 𝔼 u ∈ U, ‖ψ (reduce N (NineCM.prod u z)) - 1‖)
    (hU : ∀ u ∈ U, ‖NineCM.prod u z‖ ≤ R) (hR : 0 ≤ R) (hΛ : 0 ≤ Λ) :
    (𝔼 η : Freq N, Ψ (η.compAddMonoidHom ρ.toAddMonoidHom)^2 * ‖wave A η‖^2) ≤
      r⁻¹ * (A.card:ℝ) + Λ * Real.sqrt (24*R/(2*D+1)) * A.card +
        (box3 D).card * ((box3 (2*B)).card:ℝ) * Real.exp (-0.018*a) := by
  have hgap := (le_abs_self _).trans
    (restore_gap (g := fun ξ => Ψ ξ^2) ρ hρ hP hN hD hW hLip hU hR hΛ)
  have hmass := restore_mass ρ hρ hP hN hD hW
  let d := ((box3 D).card : ℝ)
  let t := ((box3 (2*B)).card : ℝ)
  have hd : 0 < d := Nat.cast_pos.mpr (card_pos.mpr (box_nonempty D))
  have hb := mul_le_mul_of_nonneg_left
    (scalar_window (W := box3 D) s hL hq h hγ hρ hPq)
    (by unfold d t; positivity : 0 ≤ t/d)
  rw [mul_add,mul_left_comm _ r⁻¹] at hb
  have hc : t/d * (d^2 * Real.exp (-0.018*a)) = d * t * Real.exp (-0.018*a) := by
    field_simp
  unfold d t at hb hc
  rw [hmass,hc] at hb
  linarith only [hgap,hb]


end
end NineCM.Fock

end
