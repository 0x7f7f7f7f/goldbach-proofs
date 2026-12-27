import Mathlib
import Conjectures.Erdos.P89.AxisAction

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- FourOrbit -/
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Scale
open Motion

variable {P S E U : Finset ℂ} {G : Motion → Prop} {q C T v : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → Coordinate P} {I J : Finset ι} {f b : ι → ℂ}
    {g : Motion} {w : κ → ι → ℂ} {u c : κ → ℂ}
    {z : ℂ → κ → ℝ} {M : Motion → Module.End ℝ (κ → ℝ)}

namespace Layers

variable {γ β : Type*} [Fintype γ] [Fintype β]
    {t : γ → ℕ} {R : γ → Finset ι} {i : γ} {j : β} {m : ℕ}
    {W : γ → β → ι → ℂ} {B : γ → Motion → β → β → ℂ}
    {p D F L : ℝ}

variable {r s d : ι → ℂ} {l k : ι} {α μ : ℂ} {N : ℕ}

variable {x y z' : ι → ℂ} {τ δ H : ℝ}

variable {l' k' : ι} {K : Finset ι}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def polynomial (a : ι → Coordinate P) (g : Motion) (k k' j : ι) :=
  ((a j).slope g - (a k).slope g) * ((a j).slope g - (a k').slope g)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def kill (a : ι → Coordinate P) (g : Motion) (k k' l : ι) (f : ι → ℂ) :=
  f - (polynomial a g k k' l)⁻¹ • residual a g k' (residual a g k f)

omit [Fintype ι] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem kill_at (a : ι → Coordinate P) (g : Motion) (k k' l j : ι) (f : ι → ℂ) :
    kill a g k k' l f j = f j * (1 - (polynomial a g k k' l)⁻¹ * polynomial a g k k' j) := by
  simp only [kill,residual,moved,polynomial,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

omit [Fintype ι] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem kill_off (f : ι → ℂ) (h : polynomial a g k k' l ≠ 0) :
    kill a g k k' l f l = 0 := by rw [kill_at,inv_mul_cancel₀ h,sub_self,mul_zero]

omit [Fintype ι] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem kill_on (a : ι → Coordinate P) (g : Motion) (l : ι) (f : ι → ℂ)
    {j : ι} (hj : j ∈ ({k,k'}:Finset ι)) :
    kill a g k k' l f j = f j := by
  rw [kill_at]
  simp only [mem_insert,mem_singleton] at hj
  rcases hj with rfl|rfl <;> simp [polynomial]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem kill_bound (hs : State a univ q S G v) (hN : Large P.card q C)
    (hg : G g) (hp : 16 ≤ p)
    (hu : exp (-level q p) ≤ ‖(a l).slope g - (a k).slope g‖)
    (hv : exp (-level q p) ≤ ‖(a l).slope g - (a k').slope g‖) :
    polynomial a g k k' l ≠ 0 ∧ ∀ f,
    osc a S (kill a g k k' l f) ≤ exp (level q (p+1))*osc a S f := by
  have ht : exp (-level q p) * exp (-level q p) ≤ ‖polynomial a g k k' l‖ := by
    rw [polynomial,norm_mul]
    exact mul_le_mul hu hv (exp_pos _).le (norm_nonneg _)
  have hn := (mul_pos (exp_pos _) (exp_pos _)).trans_le ht
  refine ⟨norm_pos_iff.mp hn,fun f => ?_⟩
  have he : ‖(polynomial a g k k' l)⁻¹‖ ≤ exp (level q p)*exp (level q p) := by
    rw [norm_inv]
    rw [exp_neg] at ht
    simpa using (inv_le_inv₀ hn (by positivity)).mpr ht
  have ha := hs.action hN
  have hb := ha g hg f (rows_iff.mpr (by simp)) k
  have hc := ha g hg (residual a g k f) (rows_iff.mpr (by simp)) k'
  apply (osc_sub ..).trans
  rw [osc_smul]
  apply (add_le_add le_rfl (mul_le_mul he (hc.trans
    (mul_le_mul_of_nonneg_left hb (exp_pos _).le)) (osc_nonneg ..) (by positivity))).trans
  unfold actionBound
  rw [← mul_assoc,← mul_assoc,← one_add_mul]
  apply mul_le_mul_of_nonneg_right _ (osc_nonneg ..)
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  rw [max_def]
  split <;> linarith [hN.step (le_refl (p+1)),hN.tall (show 1 ≤ p by linarith),
    hN.level_mono hp]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Split (a : ι → Coordinate P) (S : Finset ℂ) (J I K : Finset ι) (H : ℝ) : Prop :=
  ∀ f ∈ rows (J ∪ (I ∪ K)), ∃ r ∈ rows (J ∪ I), ∃ s ∈ rows (J ∪ K),
    f = r+s ∧ osc a S r ≤ H * osc a S f ∧ osc a S s ≤ H * osc a S f

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem spectral_split (hs : State a univ q S G v) (hN : Large P.card q C)
    (hg : G g) (hp : 16 ≤ p) (hp' : p+2 ≤ H)
    (hi : I = {l,l'}) (hk : K = {k,k'})
    (hd : ∀ i ∈ I, ∀ j ∈ K, exp (-level q p) ≤ ‖(a i).slope g - (a j).slope g‖) :
    Split a S J I K (exp (level q H)) := by
  subst I K
  have ht (i) (hi : i ∈ ({l,l'}:Finset ι)) := kill_bound hs hN hg hp
    (hd _ hi k (by simp)) (hd _ hi k' (by simp))
  obtain ⟨hn,hb⟩ := ht l (by simp)
  obtain ⟨hn',hb'⟩ := ht l' (by simp)
  intro f hf
  let s := kill a g k k' l' (kill a g k k' l f)
  have hs' : osc a S s ≤ exp (level q (p+1))*exp (level q (p+1))*osc a S f :=
    (hb' _).trans (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left (hb f) (exp_pos _).le)
  have hu : 1+exp (level q (p+1))*exp (level q (p+1)) ≤ exp (level q H) := by
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    rw [max_def]
    split <;> linarith [hN.step (show p+1+1 ≤ H by linarith),
      hN.tall (show 1 ≤ p+1 by linarith)]
  have hs'' : osc a S f + osc a S s ≤ exp (level q H)*osc a S f :=
    (add_le_add le_rfl hs').trans (by rw [← one_add_mul]
                                      exact mul_le_mul_of_nonneg_right hu (osc_nonneg ..))
  refine ⟨f-s,?_,s,?_,(sub_add_cancel ..).symm,(osc_sub ..).trans hs'',
    (le_add_of_nonneg_left (osc_nonneg ..)).trans hs''⟩
  · intro j hj
    rw [Pi.sub_apply,sub_eq_zero]
    unfold s
    by_cases h : j ∈ ({k,k'}:Finset ι)
    · rw [kill_on _ _ _ _ h,kill_on _ _ _ _ h]
    rw [kill_at,kill_at,hf j (by grind),zero_mul,zero_mul]
  intro j hj
  unfold s
  by_cases h : j ∈ ({l,l'}:Finset ι)
  · simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · rw [kill_at,kill_off _ hn,zero_mul]
    exact kill_off _ hn'
  rw [kill_at,kill_at,hf j (by grind),zero_mul,zero_mul]

end Layers
end Erdos89.Scale

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Scale
open Motion

variable {P S E U : Finset ℂ} {G : Motion → Prop} {q C T v : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → Coordinate P} {I J : Finset ι} {f b : ι → ℂ}
    {g : Motion} {w : κ → ι → ℂ} {u c : κ → ℂ}
    {z : ℂ → κ → ℝ} {M : Motion → Module.End ℝ (κ → ℝ)}

namespace Layers

variable {γ β : Type*} [Fintype γ] [Fintype β]
    {t : γ → ℕ} {R : γ → Finset ι} {i : γ} {j : β} {m : ℕ}
    {W : γ → β → ι → ℂ} {B : γ → Motion → β → β → ℂ}
    {p D F L : ℝ}

variable {r s d : ι → ℂ} {l k : ι} {α μ : ℂ} {N : ℕ}

variable {x y z' : ι → ℂ} {τ δ H : ℝ}

variable {K : Finset ι} {u₁ u₂ : β → ι → ℂ} {b₁ b₂ : Motion → β → β → ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def blocks (b c : β → β → ℂ) : β ⊕ β → β ⊕ β → ℂ :=
  Sum.elim (fun j => Sum.elim (b j) 0) (fun j => Sum.elim 0 (c j))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem norm_join {X : Type*} [NormedAddCommGroup X] {x y : β → X}
    (hx : ‖x‖ ≤ H) (hy : ‖y‖ ≤ H) : ‖Sum.elim x y‖ ≤ H := by
  apply (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hx)).mpr
  rintro (j|j)
  · exact (norm_le_pi_norm x j).trans hx
  exact (norm_le_pi_norm y j).trans hy

omit [Fintype ι] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem combine_join (u v : β → ι → ℂ) (x y : β → ℂ) :
    combineRows (Sum.elim u v) (Sum.elim x y) = combineRows u x + combineRows v y := by
  rw [combineRows,Fintype.sum_sum_type]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem join_layer (h₁ : Layer a S G J I L u₁ b₁) (h₂ : Layer a S G J K L u₂ b₂)
    (hd : Disjoint I K) (he : Split a S J I K H)
    (hp : 0 < H) (hD : H * L ≤ D) (hl : L ≤ D) :
    ∃ w, Layer a S G J (I ∪ K) D w (fun g => blocks (b₁ g) (b₂ g)) := by
  refine layer_scaled (w:=Sum.elim u₁ u₂)
    (by rw [Fintype.card_sum,card_union_of_disjoint hd,← h₁.card,← h₂.card])
    ?_ ?_ ?_ hp hD ?_ ?_ ?_
  · rintro (i|i)
    · exact rows_mono (by grind) (h₁.sub i)
    exact rows_mono (by grind) (h₂.sub i)
  · rintro (i|i)
    · exact h₁.real i
    exact h₂.real i
  · rintro (i|i)
    · exact h₁.size i
    exact h₂.size i
  · intro f hf
    obtain ⟨r,hr,s,hs,he',hr',hs'⟩ := he _ hf
    obtain ⟨c,hc,hc'⟩ := h₁.expand r hr
    obtain ⟨d,hd,hd'⟩ := h₂.expand s hs
    refine ⟨_,?_,norm_join (hc'.trans hr') (hd'.trans hs')⟩
    rw [combine_join,he',← sub_add_sub_comm]
    exact (rows _).add_mem hc hd
  · intro g hg j
    cases j with
    | inl j =>
      simp only [blocks,Sum.elim_inl,combine_join]
      have hz : combineRows u₂ 0 = 0 := by simp [combineRows]
      rw [hz,add_zero]
      exact h₁.action g hg j
    | inr j =>
      simp only [blocks,Sum.elim_inr,combine_join]
      have hz : combineRows u₁ 0 = 0 := by simp [combineRows]
      rw [hz,zero_add]
      exact h₂.action g hg j
  intro g hg j
  cases j with
  | inl j =>
    have ht := (h₁.coeff _ hg j).trans hl
    exact norm_join ht (norm_zero.trans_le ((norm_nonneg _).trans ht))
  | inr j =>
    have ht := (h₂.coeff _ hg j).trans hl
    exact norm_join (norm_zero.trans_le ((norm_nonneg _).trans ht)) ht

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def lhsPart (x : β ⊕ β → ℝ) (j : β) := x (.inl j)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def rhsPart (x : β ⊕ β → ℝ) (j : β) := x (.inr j)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem both {x : β ⊕ β → ℝ} (h₁ : ‖lhsPart x‖ ≤ H) (h₂ : ‖rhsPart x‖ ≤ H) : ‖x‖ ≤ H := by
  have he : x = Sum.elim (lhsPart x) (rhsPart x) := by ext1 j;cases j <;> rfl
  rw [he]
  exact norm_join h₁ h₂

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem lhs_le (x : β ⊕ β → ℝ) : ‖lhsPart x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun j => norm_le_pi_norm x (.inl j)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem rhs_le (x : β ⊕ β → ℝ) : ‖rhsPart x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun j => norm_le_pi_norm x (.inr j)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem matrix_lhs (b c : β → β → ℂ) (x : β ⊕ β → ℝ) :
    lhsPart (matrix (blocks b c) x) = matrix b (lhsPart x) := by
  ext1 j
  simp [lhsPart,matrix_apply,readings_apply,Fintype.sum_sum_type,blocks]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem matrix_rhs (b c : β → β → ℂ) (x : β ⊕ β → ℝ) :
    rhsPart (matrix (blocks b c) x) = matrix c (rhsPart x) := by
  ext1 j
  simp [rhsPart,matrix_apply,readings_apply,Fintype.sum_sum_type,blocks]

omit [Fintype ι] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem LocalBounds.join (h₁ : LocalBounds a G q I b₁) (h₂ : LocalBounds a G q K b₂) :
    LocalBounds a G q (I ∪ K) (fun g => blocks (b₁ g) (b₂ g)) where
  upper g hg x := by
    apply both
    · rw [matrix_lhs]
      exact (h₁.upper _ hg _).trans (mul_le_mul_of_nonneg_left (lhs_le _) (by positivity))
    rw [matrix_rhs]
    exact (h₂.upper _ hg _).trans (mul_le_mul_of_nonneg_left (rhs_le _) (by positivity))
  lower g hg x := by
    apply both
    · apply (h₁.lower _ hg _).trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← matrix_lhs _ (b₂ g)]
      exact lhs_le _
    apply (h₂.lower _ hg _).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← matrix_rhs (b₁ g)]
    exact rhs_le _
  close g hg g' hg' he x := by
    apply both
    · change ‖lhsPart _ - lhsPart _‖ ≤ _
      rw [matrix_lhs,matrix_lhs]
      exact (h₁.close _ hg _ hg' (fun _ hi => he _ (mem_union_left _ hi)) _).trans
        (mul_le_mul_of_nonneg_left (lhs_le _) (by positivity))
    change ‖rhsPart _ - rhsPart _‖ ≤ _
    rw [matrix_rhs,matrix_rhs]
    exact (h₂.close _ hg _ hg' (fun _ hi => he _ (mem_union_right _ hi)) _).trans
      (mul_le_mul_of_nonneg_left (rhs_le _) (by positivity))

end Layers
end Erdos89.Scale

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Scale
open Motion

variable {P S E U : Finset ℂ} {G : Motion → Prop} {q C T v : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → Coordinate P} {I J : Finset ι} {f b : ι → ℂ}
    {g : Motion} {w : κ → ι → ℂ} {u c : κ → ℂ}
    {z : ℂ → κ → ℝ} {M : Motion → Module.End ℝ (κ → ℝ)}

namespace Layers

variable {γ β : Type*} [Fintype γ] [Fintype β]
    {t : γ → ℕ} {R : γ → Finset ι} {i : γ} {j : β} {m : ℕ}
    {W : γ → β → ι → ℂ} {B : γ → Motion → β → β → ℂ}
    {p D F L : ℝ}

variable {r s d : ι → ℂ} {l k : ι} {α μ : ℂ} {N : ℕ}

variable {x y z' : ι → ℂ} {τ δ H : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem alt_gap (hN : Large N q C) (hc : Band q α)
    (hw : exp (-804 * level q 25) < ‖α^2 - 1‖) :
    exp (-level q 30) ≤ |‖α‖-1| ∨ exp (-level q 30) ≤ |α.im| := by
  by_contra! hn
  have he : α^2-1 = α*(α-conj α) + ((‖α‖:ℂ)-1)*((‖α‖:ℂ)+1) := by
    have ht := Complex.mul_conj α
    rw [Complex.normSq_eq_norm_sq,Complex.ofReal_pow] at ht
    linear_combination ht
  have hm : ‖α-conj α‖ ≤ 2*exp (-level q 30) := by
    rw [Complex.sub_conj,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [hn.2]
  have h₁ : ‖(‖α‖:ℂ)-1‖ ≤ exp (-level q 30) := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact hn.1.le
  have h₂ : ‖(‖α‖:ℂ)+1‖ ≤ exp (level q 1)+1 := by
    apply (norm_add_le ..).trans
    rw [Complex.norm_real,norm_norm,norm_one]
    exact add_le_add (hc.relax hN).1 le_rfl
  apply hw.not_ge
  rw [he]
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul]
  apply (add_le_add (mul_le_mul (hc.relax hN).1 hm (norm_nonneg _) (by positivity))
    (mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity))).trans
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  rw [max_eq_left (level_pos q 1).le,max_def]
  split <;> linarith [hN.step (show (25:ℝ)+1 ≤ 30 by norm_num),
    hN.level_mono (show (1:ℝ) ≤ 25 by norm_num),hN.tall (le_refl 1)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem inv_gap (hc : α ≠ 0) :
    |‖α‖ - 1| ≤ |‖α‖ - ‖α⁻¹‖| := by
  rw [norm_inv]
  rcases le_total 1 ‖α‖ with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (sub_le_sub_left (inv_le_one_of_one_le₀ h) _).trans (le_abs_self _)
  rw [abs_of_nonpos (sub_nonpos.mpr h)]
  have he := (one_le_inv₀ (norm_pos_iff.mpr hc)).mpr h
  exact le_trans (by linarith : -(‖α‖-1) ≤ -(‖α‖-‖α‖⁻¹)) (neg_le_abs _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem inv_im_le (hN : Large N q C) (hc : Band q α⁻¹) :
    |(α⁻¹).im| ≤ |α.im| * exp (level q 1)^2 := by
  rw [Complex.inv_im,Complex.normSq_eq_norm_sq,abs_div,abs_neg,
    abs_of_nonneg (sq_nonneg ‖α‖),div_eq_mul_inv,← inv_pow,← norm_inv]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hc.relax hN).1 _)
    (abs_nonneg _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem small_im (hN : Large N q C) (hc : Band q α⁻¹) (hh : |α.im| ≤ exp (-level q 1000)) :
    |(α⁻¹).im| ≤ exp (-level q 900) := by
  apply (inv_im_le hN hc).trans
  apply (mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [hN.step (show (900:ℝ)+1 ≤ 1000 by norm_num),
    hN.level_mono (show (1:ℝ) ≤ 900 by norm_num),level_pos q 900]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem big_im (hN : Large N q C) (hc : Band q α) (hh : exp (-level q 1000) ≤ |α.im|) :
    exp (-level q 1010) ≤ |(α⁻¹).im| := by
  have hv := inv_im_le (α:=α⁻¹) hN (by rwa [inv_inv])
  rw [inv_inv] at hv
  apply le_of_mul_le_mul_right _ (by positivity : 0 < exp (level q 1)^2)
  apply le_trans _ (hh.trans hv)
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [hN.step (show (1000:ℝ)+1 ≤ 1010 by norm_num),
    hN.level_mono (show (1:ℝ) ≤ 1000 by norm_num),level_pos q 1000]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem smaller_level (hN : Large N q C) {p r : ℝ} (hp : p ≤ r) :
    exp (-level q r) ≤ exp (-level q p) := exp_le_exp.mpr (neg_le_neg (hN.level_mono hp))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem gap_of_small (hN : Large N q C) (hc : Band q α)
    (hw : exp (-804 * level q 25) < ‖α^2 - 1‖)
    (he : |α.im| ≤ exp (-level q 1000)) : exp (-level q 30) ≤ |‖α‖-1| := by
  apply (alt_gap hN hc hw).resolve_right
  exact not_le.mpr (he.trans_lt (exp_lt_exp.mpr (by
    linarith [hN.step (show (30:ℝ)+1 ≤ 1000 by norm_num), level_pos q 30])))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem gap_of_compact (hN : Large N q C) (hc : Band q α)
    (hw : exp (-804 * level q 25) < ‖α^2 - 1‖)
    (he : |‖α‖-1| ≤ exp (-level q 1000)) : exp (-level q 30) ≤ |α.im| := by
  apply (alt_gap hN hc hw).resolve_left
  exact not_le.mpr (he.trans_lt (exp_lt_exp.mpr (by
    linarith [hN.step (show (30:ℝ)+1 ≤ 1000 by norm_num), level_pos q 30])))

end Layers
end Erdos89.Scale

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Scale
open Motion

variable {P S E U : Finset ℂ} {G : Motion → Prop} {q C T v : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → Coordinate P} {I J : Finset ι} {f b : ι → ℂ}
    {g : Motion} {w : κ → ι → ℂ} {u c : κ → ℂ}
    {z : ℂ → κ → ℝ} {M : Motion → Module.End ℝ (κ → ℝ)}

namespace Layers

variable {γ β : Type*} [Fintype γ] [Fintype β]
    {t : γ → ℕ} {R : γ → Finset ι} {i : γ} {j : β} {m : ℕ}
    {W : γ → β → ι → ℂ} {B : γ → Motion → β → β → ℂ}
    {p D F L : ℝ}

variable {r s d : ι → ℂ} {l k : ι} {α μ : ℂ} {N : ℕ}

variable {x y z' : ι → ℂ} {τ δ H : ℝ}

variable {l' k' : ι} {K : Finset ι} {b₁ b₂ : Motion → β → β → ℂ}
    {g₀ g₁ : Motion}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Ready (a : ι → Coordinate P) (S : Finset ℂ) (G : Motion → Prop)
    (q p : ℝ) (J I : Finset ι) (B : Motion → β → β → ℂ) : Prop :=
  (∃ w, Layer a S G J I (exp (level q p)) w B) ∧ LocalBounds a G q I B

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem reciprocal_split (hN : Large P.card q C) (hs : State a univ q S G v)
    (hl : EigenPair a G l l') (hk : EigenPair a G k k') (hg : G g)
    (hinv : (a k).slope g = ((a l).slope g)⁻¹)
    (hp : 16 ≤ p) (hp' : p+2 ≤ H)
    (hd : exp (-level q p) ≤ |‖(a l).slope g‖-1|) :
    Split a S J {l,l'} {k,k'} (exp (level q H)) := by
  apply spectral_split hs hN hg hp hp' (l:=l) (l':=l') (k:=k) (k':=k') rfl rfl
  intro i hi j hj
  apply le_trans _ (abs_norm_sub_norm_le ..)
  have he := hd.trans (inv_gap (hs.family.band _ hg l).ne)
  simp only [mem_insert,mem_singleton] at hi hj
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
  · rwa [hinv]
  · rwa [hk _ hg,Complex.norm_conj,hinv]
  · rwa [hl _ hg,Complex.norm_conj,hinv]
  rwa [hl _ hg,hk _ hg,Complex.norm_conj,Complex.norm_conj,hinv]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Ready.join (h₁ : Ready a S G q L J I b₁) (h₂ : Ready a S G q L J K b₂)
    (hN : Large P.card q C) (hd : Disjoint I K)
    (he : Split a S J I K (exp (level q L))) (hp : L+1 ≤ p) :
    Ready a S G q p J (I ∪ K) (fun g => blocks (b₁ g) (b₂ g)) := by
  obtain ⟨⟨_,hw⟩,hb⟩ := h₁
  obtain ⟨⟨_,hw'⟩,hb'⟩ := h₂
  refine ⟨join_layer hw hw' hd he (exp_pos _) ?_ ?_,hb.join hb'⟩
  · rw [← exp_add,exp_le_exp]
    linarith [hN.step hp,level_pos q L]
  exact exp_le_exp.mpr (hN.level_mono (by linarith))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Reciprocal (a : ι → Coordinate P) (G : Motion → Prop) (l k : ι) :=
  ∀ g, G g → (a k).slope g = ((a l).slope g)⁻¹

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Witness (a : ι → Coordinate P) (q : ℝ) (g : Motion) :=
  ∀ l, exp (-804 * level q 25) < ‖(a l).slope g ^ 2 - 1‖

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def RealIndex (a : ι → Coordinate P) (l : ι) :=
  (∀ x y, conj ((a l).val x - (a l).val y) = (a l).val x - (a l).val y) ∧
  ∀ g, ((a l).slope g).im = 0

omit [Fintype ι] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem RealIndex.pair (h : RealIndex a l) : EigenPair a G l l :=
  fun g _ => (Complex.conj_eq_iff_im.mpr (h.2 g)).symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem real_orbit (hN : Large P.card q C) (hs : State a univ q S G v)
    (hj : Reflects a J) (hl : l ∉ J) (hk : k ∉ J)
    (hr : RealIndex a l) (hr' : RealIndex a k)
    (hinv : Reciprocal a G l k) (hne : l ≠ k)
    (hg : G g) (hw : Witness a q g) :
    Ready a S G q 240 J {l,k} (fun g =>
      blocks (line ((a l).slope g)) (line ((a k).slope g))) := by
  obtain ⟨f,hf,hf'⟩ := UnitRow.real_exists hs.faithful hj hl hr.1
  obtain ⟨b,hb,hb'⟩ := UnitRow.real_exists hs.faithful hj hk hr'.1
  have h₁ := line_layer (p:=170) hN hs hf hf' (fun g _ => hr.2 g) (by norm_num)
  have h₂ := line_layer (p:=170) hN hs hb hb' (fun g _ => hr'.2 g) (by norm_num)
  have hd := gap_of_small hN (hs.family.band _ hg l) (hw l) (by rw [hr.2,abs_zero];positivity)
  have he := reciprocal_split (J:=J) (H:=170) hN hs hr.pair hr'.pair hg (hinv g hg)
    (by norm_num) (by norm_num) hd
  simp only [insert_eq_of_mem (mem_singleton_self _)] at he
  rw [show ({l,k}:Finset ι) = {l} ∪ {k} by simp]
  exact Ready.join h₁ h₂ hN (by simp [hne]) he (by norm_num)

structure PairData (a : ι → Coordinate P) (G : Motion → Prop) (J : Finset ι)
    (l k : ι) : Prop where
  left : l ∉ J
  right : k ∉ J
  ne : l ≠ k
  pair : Pair a l k
  eigen : EigenPair a G l k

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem PairData.twins (h : PairData a G J l k)
    (hs : State a univ q S G v) (hj : Reflects a J) :
    ∃ f b, Twins a S J l k f b := Layers.twins hs.faithful hj h.left h.right h.ne h.pair

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem compact_orbit (hN : Large P.card q C) (hs : State a univ q S G v)
    (hj : Reflects a J) (hl : PairData a G J l l') (hg : G g) (hw : Witness a q g)
    (hc : ∀ g, G g → |‖(a l).slope g‖-1| ≤ exp (-level q 1000)) :
    Ready a S G q 240 J {l,l'} (fun g => plane ((a l).slope g)) := by
  obtain ⟨f,b,hf⟩ := hl.twins hs hj
  have hd := gap_of_compact hN (hs.family.band _ hg l) (hw l) (hc g hg)
  exact plane_layer hN hs hf hl.eigen hg hd (by norm_num) (by norm_num)

end Layers
end Erdos89.Scale

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Scale
open Motion

variable {P S E U : Finset ℂ} {G : Motion → Prop} {q C T v : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → Coordinate P} {I J : Finset ι} {f b : ι → ℂ}
    {g : Motion} {w : κ → ι → ℂ} {u c : κ → ℂ}
    {z : ℂ → κ → ℝ} {M : Motion → Module.End ℝ (κ → ℝ)}

namespace Layers

variable {γ β : Type*} [Fintype γ] [Fintype β]
    {t : γ → ℕ} {R : γ → Finset ι} {i : γ} {j : β} {m : ℕ}
    {W : γ → β → ι → ℂ} {B : γ → Motion → β → β → ℂ}
    {p D F L : ℝ}

variable {r s d : ι → ℂ} {l k : ι} {α μ : ℂ} {N : ℕ}

variable {x y z' : ι → ℂ} {τ δ H : ℝ}

variable {l' k' : ι} {K : Finset ι} {b₁ b₂ : Motion → β → β → ℂ}
    {g₀ g₁ : Motion}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def AlmostReal (q : ℝ) (c d : ℂ) (B : Bool ⊕ Bool → Bool ⊕ Bool → ℂ) :=
  ∃ b b', Near q c b ∧ Near q d b' ∧ B = blocks b b'

omit [Fintype ι] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem far_disjoint (hs : Family P q a S G)
    (hl : EigenPair a G l l') (hk : EigenPair a G k k')
    (hi : Reciprocal a G l k) (hg : G g)
    (ht : 0 < |‖(a l).slope g‖-1|) : Disjoint ({l,l'}:Finset ι) {k,k'} := by
  have hne : ‖(a l).slope g‖ ≠ ‖(a k).slope g‖ := by
    rw [hi g hg]
    exact sub_ne_zero.mp (abs_pos.mp (ht.trans_le (inv_gap (hs.band _ hg _).ne)))
  apply disjoint_left.mpr
  intro i hi hj
  apply hne
  apply Eq.trans (b:=‖(a i).slope g‖)
  · simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl
    · rfl
    rw [hl g hg,Complex.norm_conj]
  simp only [mem_insert,mem_singleton] at hj
  rcases hj with rfl|rfl
  · rfl
  rw [hk g hg,Complex.norm_conj]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem near_orbit (hN : Large P.card q C) (hs : State a univ q S G v)
    (hj : Reflects a J) (hl : PairData a G J l l') (hk : PairData a G J k k')
    (hi : Reciprocal a G l k) (hg : G g) (hw : Witness a q g)
    (hc : ∀ g, G g → |((a l).slope g).im| ≤ exp (-level q 1000)) :
    ∃ B, Ready a S G q 240 J ({l,l'} ∪ {k,k'}) B ∧
      ∀ g, G g → AlmostReal q ((a l).slope g) ((a k).slope g) (B g) := by
  obtain ⟨f,b,hf⟩ := hl.twins hs hj
  obtain ⟨x,y,hx⟩ := hk.twins hs hj
  have hd := gap_of_small hN (hs.family.band _ hg l) (hw l) (hc g hg)
  have he := reciprocal_split (J:=J) (H:=170) hN hs hl.eigen hk.eigen hg (hi g hg)
    (by norm_num) (by norm_num) hd
  have hh := far_disjoint hs.family hl.eigen hk.eigen hi hg ((exp_pos _).trans_le hd)
  obtain ⟨w,B,hb,hb',h₁⟩ := skew_layer (p:=170) hN hs hf hl.eigen hj
    (fun g hg => (hc g hg).trans (smaller_level hN (by norm_num))) (by norm_num)
  have ht (g) (hg : G g) : |((a k).slope g).im| ≤ exp (-level q 900) := by
    rw [hi g hg]
    exact small_im hN (by rw [← hi g hg];exact hs.family.band _ hg _) (hc g hg)
  obtain ⟨u,D,hD,hD',h₂⟩ := skew_layer (p:=170) hN hs hx hk.eigen hj ht (by norm_num)
  exact ⟨_,Ready.join ⟨⟨w,hb⟩,hb'⟩ ⟨⟨u,hD⟩,hD'⟩ hN hh he (by norm_num),
    fun g hg => ⟨_,_,h₁ g hg,h₂ g hg,rfl⟩⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem separated_orbit (hN : Large P.card q C) (hs : State a univ q S G v)
    (hj : Reflects a J) (hl : PairData a G J l l') (hk : PairData a G J k k')
    (hi : Reciprocal a G l k) (hg : G g) (hg' : G g₁)
    (hc : exp (-level q 1000) ≤ |‖(a l).slope g‖ - 1|)
    (hc' : exp (-level q 1000) ≤ |((a l).slope g₁).im|) :
    Ready a S G q 2090 J ({l,l'} ∪ {k,k'})
      (fun g => blocks (plane ((a l).slope g)) (plane ((a k).slope g))) := by
  obtain ⟨f,b,hf⟩ := hl.twins hs hj
  obtain ⟨x,y,hx⟩ := hk.twins hs hj
  have hb := big_im hN (hs.family.band _ hg' l) hc'
  rw [← hi g₁ hg'] at hb
  have he := reciprocal_split (J:=J) (H:=2000) hN hs hl.eigen hk.eigen hg (hi g hg)
    (by norm_num) (by norm_num) hc
  have hh := far_disjoint hs.family hl.eigen hk.eigen hi hg ((exp_pos _).trans_le hc)
  have h₁ := plane_layer (L:=2000) hN hs hf hl.eigen hg' hc' (by norm_num) (by norm_num)
  have h₂ := plane_layer (L:=2000) hN hs hx hk.eigen hg' hb (by norm_num) (by norm_num)
  exact Ready.join h₁ h₂ hN hh he (by norm_num)

end Layers
end Erdos89.Scale

end
end


/- RealGrid -/
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Scale
open Motion Layers
namespace Places

variable {P S : Finset ℂ} {K : Subfield ℂ} {q C δ : ℝ} {hK : Stable K}
    {U A : Finset (K →+* ℂ)} {j : Fin 4} {f : Lift P K}
    {a : A → Coordinate P} {G : Motion → Prop} {g : Motion}

variable (h : Chosen P q δ hK U A j f a S G)

namespace Chosen

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def one (i : U) : A := ⟨i, h.included _ i.property (self hK i.val)⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def two (i : U) : A := ⟨post i.val,h.included _ i.property (by simp [orbit])⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def three (i : U) : A := ⟨pre hK i.val,h.included _ i.property (by simp [orbit])⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def four (i : U) : A := ⟨post (pre hK i.val),h.included _ i.property (by simp [orbit])⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def first (i : U) : Finset A := {h.one i,h.two i}
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def second (i : U) : Finset A := {h.three i,h.four i}
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def indices (i : U) : Finset A :=
  if j = 1 then h.first i else h.first i ∪ h.second i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem supported (i : U) (l : A) (hl : l ∈ h.first i ∪ h.second i) :
    l.val ∈ orbit hK i.val := by
  simp only [first,second,mem_union,mem_insert,mem_singleton] at hl
  rcases hl with (rfl|rfl)|rfl|rfl <;> simp [one,two,three,four,orbit]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem within (i : U) : h.indices i ⊆ h.first i ∪ h.second i := by
  unfold indices
  split
  · exact subset_union_left
  exact Subset.rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem apart (i i' : U) (hn : i ≠ i') :
    Disjoint (h.first i ∪ h.second i) (h.first i' ∪ h.second i') :=
  disjoint_left.mpr fun _ hl hl' =>
    disjoint_left.mp (h.separate i.property i'.property (fun e => hn (Subtype.ext e)))
      (h.supported i _ hl) (h.supported i' _ hl')

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem disjoint (i i' : U) (hn : i ≠ i') :
    Disjoint (h.indices i) (h.indices i') := (h.apart i i' hn).mono (h.within i) (h.within i')

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem outside (t : U → ℕ) (i : U) {l : A} (hl : l ∈ h.first i ∪ h.second i) :
    l ∉ past t h.indices (t i) := by
  intro e
  obtain ⟨i',hi',hh⟩ := in_past.mp e
  exact disjoint_left.mp (h.apart i i' (by rintro rfl;exact lt_irrefl _ hi')) hl (h.within _ hh)

include h in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem formula (i : A) : ∃ r : ℝ, 0 < r ∧ ∀ x y,
    (a i).val x - (a i).val y = i.val (f.val x-f.val y)/r := by
  obtain ⟨r,hr,c,hc⟩ := h.affine i
  refine ⟨r,hr,fun x y => ?_⟩
  rw [hc,hc,← sub_div,sub_sub_sub_cancel_right,map_sub]

include h in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pairing {l k : A} (he : k.val = post l.val) : Pair a l k := by
  obtain ⟨r,hr,hr'⟩ := h.formula l
  obtain ⟨s,hs,hs'⟩ := h.formula k
  have hr0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hs0 := Complex.ofReal_ne_zero.mpr hs.ne'
  refine ⟨s/r,div_ne_zero hs0 hr0,?_⟩
  intro x y
  rw [hr',hs',he,map_div₀,Complex.conj_ofReal]
  change conj (l.val _) / (r:ℂ) = (s:ℂ)/r*(conj (l.val _)/s)
  field_simp

include h in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem real_index {l : A} (he : post l.val = l.val) : RealIndex a l := by
  obtain ⟨r,hr,hr'⟩ := h.formula l
  refine ⟨fun x y => ?_,fun g => by rw [h.sim.mul];exact real_multiplier he _⟩
  rw [hr',map_div₀,Complex.conj_ofReal]
  change post l.val _ / _ = _
  rw [he]

include h in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem eigen {l k : A} (he : k.val = post l.val) : EigenPair a G l k := by
  intro g _
  rw [h.sim.mul,h.sim.mul,he,post_multiplier]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem reciprocal (i : U) : Reciprocal a G (h.one i) (h.three i) := by
  intro g hg
  rw [h.sim.mul,h.sim.mul]
  exact pre_multiplier hK i.val (h.sim.state.family.mid g hg).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem reflects (t : U → ℕ) (m : ℕ) : Reflects a (past t h.indices m) := by
  apply reflects_of_pairs
  intro l hl
  obtain ⟨i,hi,hl⟩ := in_past.mp hl
  have h₁ (l) (hm : l ∈ h.first i) : l ∈ past t h.indices m := by
    apply in_past.mpr
    refine ⟨i,hi,?_⟩
    unfold indices;split
    · exact hm
    exact mem_union_left _ hm
  have hm : l ∈ h.first i ∨ (l ∈ h.second i ∧ j ≠ 1) := by
    unfold indices at hl
    split at hl <;> grind
  rcases hm with hl|⟨hl,hj⟩
  · simp only [first,mem_insert,mem_singleton] at hl
    rcases hl with rfl|rfl
    · exact ⟨h.two i,h₁ _ (by simp [first]),h.pairing rfl⟩
    exact ⟨h.one i,h₁ _ (by simp [first]),(h.pairing rfl).symm⟩
  have h₂ (l) (hm : l ∈ h.second i) : l ∈ past t h.indices m :=
    in_past.mpr ⟨i,hi,by rw [indices,if_neg hj];exact mem_union_right _ hm⟩
  simp only [second,mem_insert,mem_singleton] at hl
  rcases hl with rfl|rfl
  · exact ⟨h.four i,h₂ _ (by simp [second]),h.pairing rfl⟩
  exact ⟨h.three i,h₂ _ (by simp [second]),(h.pairing rfl).symm⟩

end Chosen
end Places
end Erdos89.Scale

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Scale
open Motion Layers
namespace Places

variable {P S : Finset ℂ} {K : Subfield ℂ} {q C δ : ℝ} {hK : Stable K}
    {U A : Finset (K →+* ℂ)} {j : Fin 4} {f : Lift P K}
    {a : A → Coordinate P} {G : Motion → Prop} {g : Motion}

variable (h : Chosen P q δ hK U A j f a S G)

namespace Chosen

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pair_data (t : U → ℕ) (i : U) (hn : post i.val ≠ i.val) :
    PairData a G (past t h.indices (t i)) (h.one i) (h.two i) ∧
    PairData a G (past t h.indices (t i)) (h.three i) (h.four i) := by
  have hn' : post (pre hK i.val) ≠ pre hK i.val := by
    intro e
    apply hn
    simpa only [pre_post,pre_pre] using congrArg (pre hK) e
  exact ⟨⟨h.outside t i (by simp [first]),h.outside t i (by simp [first]),
      fun e => hn (congrArg Subtype.val e.symm),h.pairing rfl,h.eigen rfl⟩,
    ⟨h.outside t i (by simp [second]),h.outside t i (by simp [second]),
      fun e => hn' (congrArg Subtype.val e.symm),h.pairing rfl,h.eigen rfl⟩⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem one_slope (i : U) : (a (h.one i)).slope = multiplier i.val := h.sim.mul _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem real_ready (hN : Large P.card q C) (t : U → ℕ) (i : U) (hg : G g)
    (hw : Witness a q g) (hj : j = 0) :
    ((∀ g, ((a (h.one i)).slope g).im = 0) ∧
    Ready a S G q 240 (past t h.indices (t i)) (h.indices i)
      (fun g => blocks (line ((a (h.one i)).slope g)) (line ((a (h.three i)).slope g)))) := by
  have he := h.same _ i.property
  simp [Kind,hj] at he
  have hr : RealIndex a (h.one i) := h.real_index he
  have hr' : RealIndex a (h.three i) :=
    h.real_index (show post (pre hK i.val) = pre hK i.val by rw [← pre_post,he])
  have he₁ : h.two i = h.one i := Subtype.ext he
  have he₂ : h.four i = h.three i := Subtype.ext (congrArg (pre hK) he)
  have hi : h.indices i = {h.one i,h.three i} := by
    rw [indices,if_neg (by simp [hj]),first,second,he₁,he₂]
    simp
  rw [hi]
  refine ⟨hr.2,?_⟩
  convert real_orbit hN h.sim.state (h.reflects t (t i))
    (h.outside t i (by simp [first])) (h.outside t i (by simp [second]))
    hr hr' (h.reciprocal i) (fun e => h.free _ (congrArg Subtype.val e.symm)) hg hw using 1
  ext; simp

variable (s : Chosen P q (exp (-level q 1000)) hK U A j f a S G)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem compact_ready (hN : Large P.card q C) (t : U → ℕ) (i : U) (hg : G g)
    (hw : Witness a q g) (hj : j = 1) :
    (∀ g, G g → |‖(a (s.one i)).slope g‖-1| ≤ exp (-level q 1000)) ∧
    Ready a S G q 240 (past t s.indices (t i)) (s.indices i)
      (fun g => plane ((a (s.one i)).slope g)) := by
  have he := s.same _ i.property
  simp [Kind,hj] at he
  rw [← s.one_slope] at he
  rw [show s.indices i = s.first i by rw [indices,if_pos hj]]
  refine ⟨he.2,?_⟩
  convert compact_orbit hN s.sim.state (s.reflects t (t i)) (s.pair_data t i he.1).1 hg hw he.2 using 1
  ext; simp [first]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem near_ready (hN : Large P.card q C) (t : U → ℕ) (i : U) (hg : G g)
    (hw : Witness a q g) (hj : j = 2) :
    ∃ B, Ready a S G q 240 (past t s.indices (t i)) (s.indices i) B ∧
      ∀ g, G g → |((a (s.one i)).slope g).im| ≤ exp (-level q 1000) ∧
        AlmostReal q ((a (s.one i)).slope g) ((a (s.three i)).slope g) (B g) := by
  have he := s.same _ i.property
  simp [Kind,hj] at he
  rw [← s.one_slope] at he
  obtain ⟨hl,hk⟩ := s.pair_data t i he.1
  obtain ⟨B,hb,hb'⟩ := near_orbit hN s.sim.state (s.reflects t (t i)) hl hk
    (s.reciprocal i) hg hw he.2.2
  have hi : s.indices i = s.first i ∪ s.second i := by rw [indices,if_neg (by simp [hj])]
  rw [hi,first,second]
  refine ⟨B,?_,fun g hg => ⟨he.2.2 _ hg,hb' _ hg⟩⟩
  convert hb using 1
  ext; simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem separated_ready (hN : Large P.card q C) (t : U → ℕ) (i : U)
    (hj : j = 3) :
    Ready a S G q 2090 (past t s.indices (t i)) (s.indices i)
      (fun g => blocks (plane ((a (s.one i)).slope g)) (plane ((a (s.three i)).slope g))) := by
  have he := s.same _ i.property
  simp [Kind,hj] at he
  rw [← s.one_slope] at he
  obtain ⟨hl,hk⟩ := s.pair_data t i he.1
  obtain ⟨g,hg,hg'⟩ := he.2.1
  obtain ⟨w,hw,hw'⟩ := he.2.2
  have hi : s.indices i = s.first i ∪ s.second i := by rw [indices,if_neg (by simp [hj])]
  rw [hi]
  convert separated_orbit hN s.sim.state (s.reflects t (t i)) hl hk (s.reciprocal i)
    hg hw hg'.le hw'.le using 1
  ext; simp [first,second]

end Chosen
end Places
end Erdos89.Scale

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Scale
open Motion Layers
namespace Places

variable {P S : Finset ℂ} {K : Subfield ℂ} {q C δ : ℝ} {hK : Stable K}
    {U A : Finset (K →+* ℂ)} {j : Fin 4} {f : Lift P K}
    {a : A → Coordinate P} {G : Motion → Prop} {g : Motion}

variable {γ β : Type} {t : γ → ℕ} {p : ℝ}
    {c d : γ → Motion → ℂ} {B : γ → Motion → β → β → ℂ}

inductive Shape (q : ℝ) (G : Motion → Prop) (c d : γ → Motion → ℂ) :
    {β : Type} → ℝ → (γ → Motion → β → β → ℂ) → Prop where
  | real (hr : ∀ i g, (c i g).im = 0) :
      Shape q G c d 250 (fun i g => blocks (line (c i g)) (line (d i g)))
  | compact (hc : ∀ i g, G g → |‖c i g‖-1| ≤ exp (-level q 1000)) :
      Shape q G c d 250 (fun i g => plane (c i g))
  | near {B : γ → Motion → Bool ⊕ Bool → Bool ⊕ Bool → ℂ}
      (hn : ∀ i g, G g → |(c i g).im| ≤ exp (-level q 1000) ∧
        AlmostReal q (c i g) (d i g) (B i g)) :
      Shape q G c d 250 B
  | separated : Shape q G c d 2100 (fun i g => blocks (plane (c i g)) (plane (d i g)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Shape.bounds (h : Shape q G c d p B) : 250 ≤ p ∧ p ≤ 2100 := by
  cases h <;> norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Shape.dim [ft : Fintype β] (h : Shape q G c d p B) :
    Fintype.card β = 2 ∨ Fintype.card β = 4 := by
  rw [← Nat.card_eq_fintype_card]
  clear ft
  cases h <;> simp [Nat.card_eq_fintype_card,Fintype.card_sum]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Shape.axes (h : Shape q G c d p B) : Nonempty β := by
  cases h <;> infer_instance

namespace Chosen

variable (h : Chosen P q (exp (-level q 1000)) hK U A j f a S G)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def slope (i : U) := (a (h.one i)).slope
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def other (i : U) := (a (h.three i)).slope

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem witness (hr : Regime P q C) (hs : Simultaneous P q A a S G) :
    ∃ g, G g ∧ Witness a q g := by
  obtain ⟨R,hR,hg,hb⟩ := hs.rich hr
  exact hs.state.family.gaps hr.toLarge hs.size
    (hr.level_range (by norm_num) (by norm_num)) hR hg hb

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ready (hr : Regime P q C) (t : U → ℕ) :
    ∃ (β : Type) (_ : Fintype β) (p : ℝ) (B : U → Motion → β → β → ℂ),
      Shape q G h.slope h.other p B ∧
      ∀ i, Ready a S G q (p-10) (past t h.indices (t i)) (h.indices i) (B i) := by
  obtain ⟨g,hg,hw⟩ := witness hr h.sim
  rcases show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega with hj|hj|hj|hj
  · have hv (i) := h.real_ready hr.toLarge t i hg hw hj
    refine ⟨Unit ⊕ Unit,inferInstance,250,_,Shape.real (fun i => (hv i).1),?_⟩
    rw [show (250:ℝ)-10 = 240 by norm_num]
    exact fun i => (hv i).2
  · have hv (i) := h.compact_ready hr.toLarge t i hg hw hj
    refine ⟨Bool,inferInstance,250,_,Shape.compact (fun i => (hv i).1),?_⟩
    rw [show (250:ℝ)-10 = 240 by norm_num]
    exact fun i => (hv i).2
  · choose B hm hd using fun i => h.near_ready hr.toLarge t i hg hw hj
    refine ⟨Bool ⊕ Bool,inferInstance,250,B,Shape.near hd,?_⟩
    rw [show (250:ℝ)-10 = 240 by norm_num]
    exact hm
  refine ⟨Bool ⊕ Bool,inferInstance,2100,_,Shape.separated,?_⟩
  rw [show (2100:ℝ)-10 = 2090 by norm_num]
  exact fun i => h.separated_ready hr.toLarge t i hj

end Chosen
end Places
end Erdos89.Scale

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Scale
open Motion Layers
namespace Places

variable {P S : Finset ℂ} {K : Subfield ℂ} {q C δ : ℝ} {hK : Stable K}
    {U A : Finset (K →+* ℂ)} {j : Fin 4} {f : Lift P K}
    {a : A → Coordinate P} {G : Motion → Prop} {g : Motion}

variable {γ β : Type} {t : γ → ℕ} {p : ℝ}
    {c d : γ → Motion → ℂ} {B : γ → Motion → β → β → ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Shape.mono (h : Shape q G c d p B) {H : Motion → Prop}
    (hs : ∀ g, H g → G g) : Shape q H c d p B := by
  cases h with
  | real hr => exact .real hr
  | compact hc => exact .compact fun i g hg => hc i g (hs _ hg)
  | near hn => exact .near fun i g hg => hn i g (hs _ hg)
  | separated => exact .separated

end Places

open Places

structure RealGrid (P : Finset ℂ) (q : ℝ) where
  γ : Type
  β : Type
  [finγ : Fintype γ]
  [finβ : Fintype β]
  number : Fintype.card γ = Places.count P.card
  size : Size q (γ × β)
  order : γ → ℕ
  inj : Function.Injective order
  lt : ∀ i, order i < Fintype.card γ
  p : ℝ
  T : ℝ
  resolution : T = level q (p+200)
  E : Finset ℂ
  sub : E ⊆ P
  many : 3*P.card ≤ 4*E.card
  loss : ((P \ E).card:ℝ) ≤ 2 * exp (-q) * P.card
  A : Finset Motion
  mid : ∀ g ∈ A, Middle P (middle q) g
  supply : ∃ v, Supply E (fun g => g ∈ A) (expense q P) v ∧ Limit P q v
  z : ℂ → γ × β → ℝ
  M : Motion → Module.End ℝ (γ × β → ℝ)
  acts : ∀ g ∈ A, Axes.Acts E z z g (M g).toAddMonoidHom (distortion q)
  diameter : ∀ x ∈ E, ∀ y ∈ E, ‖z x-z y‖ ≤ exp (T / level q 100)
  population : ∀ t : γ × β → ℤ, ((E.filter fun x => stamps z T x = t).card:ℝ) ≤
    exp (2*(T/level q 60) - Fintype.card (γ × β) * T) * P.card
  c : γ → Motion → ℂ
  d : γ → Motion → ℂ
  B : γ → Motion → β → β → ℂ
  band : ∀ i g, g ∈ A → Band q (c i g) ∧ Band q (d i g)
  inv : ∀ i g, g ∈ A → d i g = (c i g)⁻¹
  shape : Shape q (fun g => g ∈ A) c d p B
  stair : Stair order (fun g => g ∈ A) B M (exp (-level q 140))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
instance {P : Finset ℂ} {q : ℝ} (R : RealGrid P q) : Fintype R.γ := R.finγ
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
instance {P : Finset ℂ} {q : ℝ} (R : RealGrid P q) : Fintype R.β := R.finβ

variable {P S : Finset ℂ} {G : Motion → Prop} {g : Motion} {q C : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Chart.acts_sub {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → Coordinate P} {I : Finset ι} {T : ℝ} {E : Finset ℂ}
    {z : ℂ → κ → ℝ} {M : Motion → Module.End ℝ (κ → ℝ)}
    {e : ι → (κ → ℝ) →ₗ[ℝ] ℂ} (h : Chart a I z M e G q T S)
    (hs : E ⊆ P) (hg : G g) :
    Axes.Acts E z z g (M g).toAddMonoidHom (distortion q) := by
  refine ⟨(distortion_pos _).le,h.upper _ hg,h.lower _ hg,?_⟩
  intro x hx y hy
  change z x.2-z y.2 = M g (z x.1-z y.1)
  apply h.injective
  intro i hi
  have hu : matchesOf (E ×ˢ E) g ⊆ matchesOf (P ×ˢ P) g :=
    filter_subset_filter _ (product_subset_product hs hs)
  rw [h.lifts _ hi,h.linear _ hg _ hi,h.lifts _ hi,(a i).rel g _ (hu hx) _ (hu hy)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem real_grid_loss {E : Finset ℂ} (h : Large P.card q C) (he : E ⊆ S) (hs : S ⊆ P)
    (h₁ : ((P \ S).card:ℝ) ≤ exp (-q) * P.card)
    (h₂ : ((S \ E).card:ℝ) ≤ exp (-10*q) * P.card) :
    ((P \ E).card:ℝ) ≤ 2 * exp (-q) * P.card := by
  have hn : (P \ E).card = (P \ S).card + (S \ E).card := by
    have := card_sdiff_add_card_eq_card he
    have := card_sdiff_add_card_eq_card hs
    have := card_sdiff_add_card_eq_card (he.trans hs)
    omega
  rw [hn,Nat.cast_add]
  linarith [mul_le_mul_of_nonneg_right (exp_le_exp.mpr (show -10*q ≤ -q by linarith [h.size]))
    (Nat.cast_nonneg (α:=ℝ) P.card)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Regime.real_grid (hr : Regime P q C) (hd : ¬FieldModel P (100 * W P.card ^ 2)) :
    Nonempty (RealGrid P q) := by
  obtain ⟨U,A,j,f,a,S,G,h⟩ := Places.choose hr hd (exp (-level q 1000))
  let t (i : U) := (Fintype.equivFin U i).val
  have ht : Function.Injective t := Fin.val_injective.comp (Fintype.equivFin U).injective
  have ht' (i) : t i < Fintype.card U := (Fintype.equivFin U i).isLt
  have hc : Fintype.card U = Places.count P.card := (Fintype.card_coe U).trans h.number
  have : Nonempty U := Fintype.card_pos_iff.mp (by rw [hc];exact (count_bounds hr.toLarge).1)
  obtain ⟨β,ft,p,B,hb,hw⟩ := h.ready hr t
  have : Nonempty β := hb.axes
  choose w hw' using fun i => (hw i).1
  obtain ⟨z,M,e,hc',hm⟩ := make_chart hr.toLarge h.sim.size h.sim.state
    hb.bounds.1 hb.bounds.2 ht ht' h.disjoint hw' (fun i => (hw i).2)
  obtain ⟨E,F,hh,_,he⟩ := h.sim.terminal hr hc'
  have hs := h.sim.state.family.sub
  have hp := hh.sub.trans hs
  exact ⟨⟨U,β,hc,hc'.size,t,ht,ht',p,_,rfl,E,hp,hh.many,
    real_grid_loss hr.toLarge hh.sub hs h.sim.loss hh.loss,F,
    fun g hg => h.sim.state.family.mid _ (hh.good _ hg),⟨_,hh.supply,hh.limit⟩,
    z,M,fun g hg => hc'.acts_sub hp (hh.good _ hg),
    fun x hx y hy => hc'.bound x (hh.sub hx) y (hh.sub hy),he,
    h.slope,h.other,B,fun i g hg => ⟨h.sim.state.family.band _ (hh.good _ hg) _,
      h.sim.state.family.band _ (hh.good _ hg) _⟩,fun i g hg => h.reciprocal i g (hh.good _ hg),
    hb.mono hh.good,⟨fun g hg => hm.close _ (hh.good _ hg),
      fun g hg => hm.lower _ (hh.good _ hg)⟩⟩⟩

end Erdos89.Scale

end
end
