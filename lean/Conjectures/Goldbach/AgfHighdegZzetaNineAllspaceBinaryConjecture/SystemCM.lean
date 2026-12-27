import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.SizesCM

-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the ninth cyclotomic ring from SignedBound in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section

/-!
The concrete step system and its compatibility with the residue maps
and the auxiliary ideal lines.
-/

namespace NineCM.Low
open Finset Real Seven Cubic81.Small Cubic81.Creation NineCM.Edge
open scoped Classical BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section
open Filter
open NineCM.Field
open Mid (Label family residues)
open Fock Supply
open Mid (wordVal word_eq)

variable {T N j n : ℕ} {J A : Finset Label} {z : Triple} {U : Finset Triple}
  {R L : ℝ}

def system (N : ℕ) (U : Finset Triple) (z : Triple) (J : Finset Label) :
    Steps (Grid N) (LabelSpace J) U :=
  ⟨fun u => u.val.1, ((reduce N).comp (leftMul z)).comp incl,
    ((labelMap J).comp (leftMul z)).comp incl⟩

theorem system_freq (x : Cubic81.Triple) :
    (system N U z J).freq x = reduce N (NineCM.prod (incl x) z) := by
  rw [NineCM.prod_comm]
  rfl

theorem system_tag (x : Cubic81.Triple) :
    (system N U z J).tag x = labelMap J (NineCM.prod (incl x) z) := by
  rw [NineCM.prod_comm]
  rfl

theorem system_sym (hs : ∀ u ∈ U, -u ∈ U) : (system N U z J).Symmetric :=
  ⟨{ toFun := fun x => ⟨-x.val,hs _ x.property⟩
     invFun := fun x => ⟨-x.val,hs _ x.property⟩
     left_inv := fun _ => Subtype.ext (neg_neg _)
     right_inv := fun _ => Subtype.ext (neg_neg _) },fun _ => rfl⟩

theorem system_total (hre : ∀ u : U, incl u.val.1 = u.val) (w : Fin n → U) :
    incl ((system N U z J).total w) = ∑ i, (w i).val := by
  change incl (∑ i, (w i).val.1) = _
  rw [map_sum]
  exact sum_congr rfl (fun i _ => hre _)

theorem system_word (hre : ∀ u : U, incl u.val.1 = u.val) (w : Fin n → U) :
    (system N U z J).freq ((system N U z J).total w) =
      reduce N (wordVal z w) := by
  rw [system_freq,word_eq,system_total hre]

theorem system_nowrap (hre : ∀ u : U, incl u.val.1 = u.val) (hN : T < N) (hz : z ≠ 0)
    (hu : ∀ u ∈ U, ‖NineCM.prod u z‖ ≤ R)
    (hr : 0 ≤ R) (hR : (j:ℝ)^110 * R ≤ T) :
    (system N U z J).NoWrap (j^110) := by
  intro n hn w hw
  rw [system_word hre] at hw
  have hh : ‖wordVal z w‖ < (N:ℝ) := by
    have h₀ : (T:ℝ) < (N:ℝ) := Nat.cast_lt.mpr hN
    have h₁ : (n:ℝ) ≤ (j:ℝ)^110 := by exact_mod_cast hn
    apply lt_of_le_of_lt _ h₀
    apply (Mid.word_bound z hu w).trans
    exact (mul_le_mul_of_nonneg_right h₁ hr).trans hR
  apply incl_inj
  rw [system_total hre,map_zero]
  exact Mid.word_zero hz w (small_eq_zero hh hw)

variable [NeZero N]

def quotient (N : ℕ) [NeZero N] (J : Finset Label) : Grid N →+ LabelSpace J where
  toFun ξ i := residues N J i ξ
  map_zero' := by funext i; exact map_zero _
  map_add' ξ ψ := by funext i; exact map_add _ _ _

theorem label_factor (hn : T.factorial ∣ N)
    (hJ : ∀ P ∈ J, Prime P ∧ P.absNorm ≤ T) (x : Triple) :
    labelMap J x = quotient N J (reduce N x) := by
  funext i
  exact (Mid.gridMap_small hn (hJ _ i.property).1 (hJ _ i.property).2 x).symm

theorem system_compatible (hn : T.factorial ∣ N)
    (hJ : ∀ P ∈ J, Prime P ∧ P.absNorm ≤ T) :
    (system N U z J).Compatible (fun χ => χ.compAddMonoidHom (quotient N J)) := by
  intro ξ u
  rw [system_freq,system_tag,label_factor hn hJ,AddChar.compAddMonoidHom_apply]

theorem system_rare (hre : ∀ u : U, incl u.val.1 = u.val) (h : Size j L)
    (ha : Residues (family A) (residues N A) T L)
    (hu : ∀ u ∈ U, ‖NineCM.prod u z‖ ≤ R)
    (hr : 0 ≤ R) (hR : (j:ℝ)^110 * R ≤ T) :
    Rare (family A) (residues N A) (system N U z J) (202*j^21) L := by
  intro n hn w hw
  rw [system_word hre] at hw ⊢
  exact ha.divisors _ (fun he => hw (by rw [he,map_zero]))
    ((Mid.word_bound z hu w).trans (word_fits h hr hR hn))

theorem system_clear (hre : ∀ u : U, incl u.val.1 = u.val) (hn : T.factorial ∣ N) (i : Fin 3)
    (ha : ∀ P ∈ A, Prime P ∧ P.absNorm ≤ T)
    (hA : A = strip j 42 i (allDivisors z U j)) :
    Clear (family A) (residues N A) (system N U z J) (202*j^21) := by
  intro p n hm w hw
  rw [system_word hre] at hw ⊢
  have hp : p.val ∈ strip j 42 i (allDivisors z U j) := by rw [← hA]; exact p.property
  have hc := clean_of_strip i hp hm
  change Mid.gridMap N p.val (reduce N (wordVal z w)) ≠ 0
  rw [Mid.gridMap_small hn (ha _ p.property).1 (ha _ p.property).2,
    Ne,Mid.word_clean (ha _ p.property).1 hc]
  exact fun he => hw (by rw [he,map_zero])


end
end NineCM.Low

end

section

/-! Verification of the matrix symbol growth hypotheses. -/

namespace NineCM.Low
open Finset Real Seven Cubic81.Small Cubic81.Creation NineCM.Edge
open scoped Classical BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section
open Filter
open NineCM.Field
open Mid (Label family residues)
open Fock Supply
open Mid (wordVal word_eq)

structure RangeControl (j T : ℕ) (R K : ℝ) : Prop where
  size : Size j (3*log T)
  reach : (j:ℝ)^110*R ≤ T
  high : exp ((j:ℝ)^110) ≤ K
  low : K ≤ exp ((3*log T/1000)/1000)
  room : (log T)^3 ≤ K
  move : K^(j^25)*(2*Real.pi*R) ≤ exp ((3*log T/1000)/1000)
  nonneg : 0 ≤ R

variable {j T N : ℕ} {c v α τ R K S : ℝ}
  {U : Finset Triple} {J : Finset Label} {z : Triple} {M : Test}
  (r : RangeControl j T R K)

include r

theorem RangeControl.pay : (j:ℝ)^110+1 ≤ K :=
  (add_one_le_exp _).trans r.high

theorem RangeControl.large : 2 ≤ K :=
  (by linarith only [one_le_pow₀ (n:=110) r.size.one] : 2 ≤ (j:ℝ)^110+1).trans r.pay

theorem RangeControl.log_bound : 1 ≤ log T := by linarith only [r.size.largeL]

theorem RangeControl.budget : log T ≤ K :=
  (le_self_pow₀ r.log_bound (by decide : 3 ≠ 0)).trans r.room

theorem RangeControl.exp_bound (hs : S ≤ (j:ℝ)^105) :
    exp (5*(j:ℝ)*S) ≤ K := by
  apply le_trans _ r.high
  rw [exp_le_exp]
  apply (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 5*(j:ℝ))).trans
  have hj := r.size.one
  rw [mul_assoc,← pow_succ']
  apply (mul_le_mul_of_nonneg_right (by linarith only [r.size.x] : 5 ≤ (j:ℝ))
    (by positivity : 0 ≤ (j:ℝ)^(105+1))).trans
  rw [← pow_succ']
  exact pow_le_pow_right₀ hj (by decide)

theorem RangeControl.envelope (h : Envelope M j) (hk : M.k = j^21) :
    M.Limited K := by
  have hx := r.size.one
  have hkl : (j:ℝ)^110 ≤ K := by linarith only [r.pay]
  refine ⟨r.large,?_,?_,?_,h.level,?_⟩
  · rw [hk,Nat.cast_pow]
    exact (add_le_add (pow_le_pow_right₀ hx (by decide : 21 ≤ 110)) le_rfl).trans r.pay
  · have hh := (one_le_pow₀ hx).trans h.radius
    nlinarith only [hh,M.radius]
  · apply le_trans _ hkl
    rw [← sq_le_sq₀ M.radius (by positivity),← pow_mul]
    exact h.radiusUp.trans (pow_le_pow_right₀ hx (by decide))
  · have hh : M.v⁻¹ ≤ (j:ℝ) := by
      rw [← sq_le_sq₀ (inv_nonneg.mpr M.level) r.size.pos.le,inv_pow]
      exact h.inverse.trans (le_self_pow₀ hx (by decide))
    exact hh.trans ((le_self_pow₀ hx (by decide : 110 ≠ 0)).trans hkl)

theorem RangeControl.degree (h : Envelope M j) (hk : M.k = j^21) :
    M.maskDegree ≤ j^25 := by
  have hj : 20020 ≤ j := by exact_mod_cast r.size.x
  have hj' : 1 ≤ j := by omega
  have hm : 1 ≤ j^21 := one_le_pow₀ hj'
  apply le_trans _ (Nat.pow_le_pow_right hj' (by decide : 22 ≤ 25))
  rw [Test.maskDegree,Test.bandDegree,h.exponent,hk,pow_succ j 21]
  have hq := Nat.mul_le_mul_left (j^21) hj
  omega

variable [NeZero N]

theorem RangeControl.frame (hre : ∀ u : U, incl u.val.1 = u.val) (hu : ∀ u ∈ U, ‖NineCM.prod u z‖ ≤ R)
    (hs : ∀ u ∈ U, -u ∈ U) (hd : (U.card:ℝ) ≤ (log T)^3)
    (hn : U.Nonempty) (hh : (Fintype.card (LabelSpace J):ℝ) ≤ K)
    (h : Envelope M j) (hk : M.k = j^21) :
    Frame (system N U z J) (log T/U.card) K (2*Real.pi*R/N) (3*log T/1000) M := by
  have hl := r.log_bound
  have hr := r.nonneg
  have hd' : 1 ≤ (U.card:ℝ) := by exact_mod_cast hn.card_pos
  have hL : 0 ≤ log T := by linarith
  have hα : 0 ≤ log T / U.card := by positivity
  refine ⟨system_sym hs,hα,?_,r.envelope h hk,?_,hh.trans r.low,?_⟩
  · rw [h.exponent]
    exact Nat.mul_pos (by decide) M.pos
  · intro i
    refine ⟨r.large,by positivity,hh,?_,?_,?_⟩
    · rw [Fintype.card_coe]
      exact hd.trans r.room
    · rw [abs_of_nonneg hα]
      exact (div_le_self hL hd').trans r.budget
    · intro u
      rw [system_freq,show incl ((system N U z J).val u) = u.val from hre u]
      apply (Fock.step_small _ _).trans
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hu u.val u.property) (by positivity)) (by positivity)
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_trans _ r.move
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith only [r.large])
    (r.degree h hk)) (by positivity)


end
end NineCM.Low

end
