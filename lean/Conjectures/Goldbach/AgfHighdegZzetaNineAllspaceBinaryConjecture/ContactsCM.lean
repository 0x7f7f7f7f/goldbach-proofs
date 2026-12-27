import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.TwoViews
import Conjectures.Goldbach.AntoCubicCosTwoPiNineAllspaceUniversalConjecture.MiddleArcs

-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the ninth cyclotomic ring from SparseOuter and MiddleArcs in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/


noncomputable section
open Finset Filter Real
open scoped Classical BigOperators
namespace NineCM.Sparse
open Edge Fejer Beam

variable {t η τ s : ℝ} {z : Triple} {m N Q T : ℕ} [NeZero m] [NeZero N]

def Saturated (t η τ : ℝ) (z : Triple) {m N T : ℕ} [NeZero m] [NeZero N]
    (j : Extreme.Ticket m) (E : Finset (Freq N)) : Prop :=
  ∀ ξ ∈ E, ∀ i, 1-6*τ ≤ ‖Beam.value t η (orient z i) m T ξ (j i)‖

def Goal (t : ℝ) : Prop :=
  ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ {s τ η C δ : ℝ} {z : Triple} {m : ℕ} [NeZero m],
    0 < s → s ≤ 1/10^7 → 0 < τ → τ ≤ τ₀ → regular η → η ≤ τ/100 →
    0 < C → 0 < δ → z ≠ 0 →
    ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q → ∀ᶠ T : ℕ in atTop,
      ∀ (N : ℕ) [NeZero N], 32*T < N → T.factorial ∣ N →
      ∀ (j : Extreme.Ticket m) (E : Finset (Freq N)),
        volume E ≤ (T:ℝ)^(-6+s/100) → Saturated (T:=T) t η τ z j E →
        ∀ A B : Finset Triple, Pair t C T A B →
          energy T (tail E T s Q) (signal A B) ≤ δ
def contacts (E : Finset (Freq N)) (T : ℕ) (s : ℝ) (Q : ℕ) :=
  univ.filter fun ρ => addOrderOf ρ ≤ Q ∧ ∃ ξ ∈ E, near ξ ρ ((T:ℝ)^s/T)

def Few (t η τ s : ℝ) (z : Triple) {m : ℕ} [NeZero m] (j : Extreme.Ticket m) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∃ Q₀ : ℕ, ∀ᶠ T : ℕ in atTop,
    ∀ (N : ℕ) [NeZero N], 32*T < N → ∀ E : Finset (Freq N),
      Saturated (T:=T) t η τ z j E → ∀ Q : ℕ, Q₀ ≤ Q → (Q:ℝ) ≤ 2*(T:ℝ)^s →
        ((contacts E T s Q).card:ℝ) ≤ M*(Q:ℝ)^(0.04:ℝ)


lemma view_order (a : Triple) (ρ : Freq N) : addOrderOf (view a ρ) ≤ addOrderOf ρ := by
  apply Nat.le_of_dvd (addOrderOf_pos _)
  apply (Cubic81.Sparse.annihilates_iff _ _).mpr
  intro y
  change ρ (axis N a (addOrderOf ρ • y)) = 1
  rw [map_nsmul]
  exact (annihilates_iff ρ _).mp dvd_rfl _

lemma image_contacts (hs : 0 < s) (z : Triple) :
    ∀ᶠ T : ℕ in atTop, ∀ {N : ℕ} [NeZero N] (E : Finset (Freq N))
      (i : Fin 3) (Q : ℕ) (ρ : Freq N), ρ ∈ contacts E T s Q →
        view (orient z i) ρ ∈ Cubic81.Sparse.contacts (E.image (view (orient z i))) T (2*s) Q := by
  obtain ⟨L,hL,h⟩ := point_short z
  filter_upwards [later_power (6*L) (show s < 2*s by linarith)] with T hT
  intro N hn E i Q ρ hρ
  obtain ⟨hq,ξ,hξ,hh⟩ := (mem_filter.mp hρ).2
  refine mem_filter.mpr ⟨mem_univ _,(view_order _ _).trans hq,_,mem_image_of_mem _ hξ,?_⟩
  intro k
  rw [view_reduce,view_reduce]
  have h₁ := (h i _).trans (mul_le_of_le_one_right (zero_le_one.trans hL)
    (Cubic81.Sparse.small_axis k))
  refine (near_eval (by positivity) hh _).trans ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (by norm_num))
      (by positivity)).trans hT) (by positivity)

lemma image_saturated {j : Extreme.Ticket m} {E : Finset (Freq N)}
    (h : Saturated (T:=T) t η τ z j E) (i : Fin 3) :
    Cubic81.Sparse.Saturated (T:=T) t η (3*τ) Cubic81.one (j i) (E.image (view (orient z i))) := by
  rintro _ h'
  obtain ⟨ξ,hξ,rfl⟩ := mem_image.mp h'
  have hu := h ξ hξ i
  rw [Beam.value,Beam.packet_view] at hu
  rw [show 1-2*(3*τ)=1-6*τ by ring]
  exact hu

theorem sparse_contacts (r : Root t) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ {s τ η : ℝ} {z : Triple} {m : ℕ} [NeZero m],
      0 < s → s ≤ 1/10^7 → 0 < τ → τ ≤ τ₀ → regular η → η ≤ τ/100 → z ≠ 0 →
      ∀ j : Extreme.Ticket m, Few t η τ s z j := by
  obtain ⟨τ₀,hτ₀,hh⟩ := Cubic81.Sparse.sparse_contacts r
  refine ⟨τ₀/3,by positivity,?_⟩
  intro s τ η z m hm hs hs' ht ht' hη hη' hz j
  have hf (i : Fin 3) : Cubic81.Sparse.Few t η (3*τ) (2*s) Cubic81.one (j i) :=
    hh (by linarith) (by positivity) (by linarith) hη (by linarith) (by decide) _
  obtain ⟨D,hD,hfibre⟩ := view_bound hz
  obtain ⟨A,hA,P,h₀⟩ := hf 0
  obtain ⟨B,hB,R,h₁⟩ := hf 1
  refine ⟨D*A*B,by positivity,max 1 (max P R),?_⟩
  filter_upwards [h₀,h₁,image_contacts hs z,eventually_ge_atTop 1] with T h₀ h₁ hmap ht
  intro N hn hN E hE Q hQ hq
  have hq' : (Q:ℝ) ≤ 2*(T:ℝ)^(2*s) :=
    hq.trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le (by exact_mod_cast ht) (by linarith)) (by norm_num))
  obtain ⟨hQ,hP,hR⟩ := (show 1 ≤ Q ∧ P ≤ Q ∧ R ≤ Q by simpa [max_le_iff] using hQ)
  have hQ' : (0:ℝ) < Q := by exact_mod_cast hQ
  have ha := h₀ N hN _ (image_saturated hE 0) Q hP hq'
  have hb := h₁ N hN _ (image_saturated hE 1) Q hR hq'
  let S (i : Fin 3) := Cubic81.Sparse.contacts (E.image (view (orient z i))) T (2*s) Q
  have hm : ∀ ρ ∈ contacts E T s Q, observe z ρ ∈ S 0 ×ˢ S 1 :=
    fun ρ hρ => mem_product.mpr ⟨hmap _ 0 _ _ hρ,hmap _ 1 _ _ hρ⟩
  have hc := card_le_mul_card_image_of_maps_to hm D (fun x _ => hfibre _ x)
  rw [card_product] at hc
  have hc' := Nat.cast_le (α:=ℝ) |>.mpr hc
  push_cast at hc'
  refine hc'.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul ha hb (by positivity) (by positivity)) (by positivity)).trans_eq ?_)
  rw [show (0.04:ℝ)=0.02+0.02 by norm_num,Real.rpow_add hQ']
  ring

end NineCM.Sparse
end
