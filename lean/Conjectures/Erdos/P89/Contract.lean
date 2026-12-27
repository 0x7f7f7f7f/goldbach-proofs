import Mathlib
import Conjectures.Erdos.P89.Heights

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- Detection -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open Erdos89.Additive
variable {q p y : ℝ} {N d : ℕ}

variable {S U : Finset ℂ} {G G' : Motion → Prop} {u v u' v' : ℝ}

variable {ι : Type*} [Fintype ι] {a : ι → Coordinate P} {f b : ι → ℂ}
    {I : Finset ι} {i : ι} {g : Motion} {x y' : ℂ}

variable {w : ι → ι → ℂ} {D B : ℝ}

variable {m : ℕ}

variable {E : Finset ℂ} {A : Finset Motion} {j : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Broad (a : ι → Coordinate P) (I : Finset ι) (q : ℝ) (S : Finset ℂ) :=
  ∀ U ⊆ S, P.card ≤ 2*U.card → ∀ f ∈ rows I, osc a S f ≤ actionBound q * osc a U f

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Detect (a : ι → Coordinate P) (I : Finset ι) (q : ℝ) (S : Finset ℂ)
    (G : Motion → Prop) :=
  ∀ Y ⊆ S, Probe P S G q Y → ∀ f ∈ rows I, osc a S f ≤ detection q * osc a Y f

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Probe.mono (h : Probe P U G' q E) (hs : U ⊆ S) (hg : ∀ g, G' g → G g) :
    Probe P S G q E := by
  rcases h with h|⟨g,hh,he⟩
  · exact Or.inl h
  exact Or.inr ⟨g,hg _ hh,he.trans (mul_le_mul_of_nonneg_left
    (pop_mono (product_subset_product Subset.rfl hs) _) (exp_pos _).le)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Detect.mono (h : Detect a I q S G) (hs : U ⊆ S) (hg : ∀ g, G' g → G g) :
    Detect a I q U G' := by
  intro Y hy hp f hf
  exact (osc_mono hs).trans (h Y (hy.trans hs) (hp.mono hs hg) f hf)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.buffer (h : Large N q C) : actionBound q * detection q < exp (level q 19) := by
  unfold actionBound detection
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [h.level_mono (show (14:ℝ) ≤ 16 by norm_num),
    h.step (show (16:ℝ)+1 ≤ 19 by norm_num),level_pos q 16]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.save (h : Large N q C) (hs : Size q ι) (I : Finset ι) :
    3^I.card * exp (level q 12) ≤ detection q := by
  unfold detection
  have ht := hs.pow h I (by norm_num : (0:ℝ) ≤ 3) (by norm_num)
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [h.level_mono (show (2:ℝ) ≤ 12 by norm_num),
    h.step (show (12:ℝ)+1 ≤ 14 by norm_num),level_pos q 12]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem unscale (h : Large N q C) (hb : Broad a I q S)
    (hu : U ⊆ S) (hv : P.card ≤ 2*U.card) (hf : f ∈ rows I)
    (hh : ∀ c : ℂ, osc a S (c • f) ≤ exp (level q 19) → osc a E (c • f) ≤ 1 →
       osc a U (c • f) ≤ detection q) : osc a U f ≤ detection q * osc a E f := by
  have hn := osc_nonneg a S f
  by_cases hh' : osc a S f = 0
  · exact (osc_mono hu).trans (hh'.le.trans (mul_nonneg (exp_pos _).le (osc_nonneg ..)))
  let L := exp (level q 19)
  have hl : 0 < L := exp_pos _
  have hp : 0 < osc a S f := lt_of_le_of_ne hn (Ne.symm hh')
  let t := max (osc a E f) (osc a S f/L)
  have ht : 0 < t := lt_of_lt_of_le (div_pos hp hl) (le_max_right ..)
  have h₁ : osc a S f ≤ t * L := (div_le_iff₀ hl).mp (le_max_right ..)
  have h₂ : osc a E f ≤ t := le_max_left ..
  have he : ‖(t:ℂ)⁻¹‖ = t⁻¹ := by rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
  have h₃ : osc a U f ≤ t * detection q := by
    specialize hh (t:ℂ)⁻¹
    simp only [osc_smul,he,inv_mul_le_iff₀ ht,mul_one] at hh
    exact hh h₁ h₂
  rw [mul_comm]
  unfold t at h₃
  rw [max_def] at h₃
  split at h₃
  next =>
    exfalso
    have h₄ := (hb U hu hv f hf).trans (mul_le_mul_of_nonneg_left h₃ (exp_pos _).le)
    rw [div_mul_eq_mul_div,← mul_div_assoc,le_div_iff₀ hl] at h₄
    have he : actionBound q * detection q < L := h.buffer
    linarith only [h₄,mul_lt_mul_of_pos_left he hp]
  exact h₃

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Calibrated.common (h : Calibrated a I q C S E G G' v w) (hb : Broad a I q S)
    (he : 3*P.card ≤ 4*E.card) :
    ∃ U ⊆ E, ((E \ U).card:ℝ) ≤ exp (-3*q)*P.card ∧ Detect a I q U G' := by
  let A := fun f => f ∈ rows I ∧ osc a S f ≤ exp (level q 19) ∧
    ∃ Y ⊆ E, Probe P E G' q Y ∧ osc a Y f ≤ 1
  have hh : ∀ f, A f → f ∈ rows I ∧ Nearly a E (exp (-4*q)*P.card)
      (exp (level q 12)) f := by
    rintro f ⟨hf,hs,Y,hy,hp,hu⟩
    exact ⟨hf,h.nearly hf hs hy hp hu⟩
  obtain ⟨U,hu,hl,hU⟩ := combine A (by positivity) (exp_pos _).le hh
  have h₁ : ((E \ U).card:ℝ) ≤ exp (-3*q)*P.card := by
    apply hl.trans
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have ht := h.dim.sub I
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast); linarith [h.reg.ge]
  have h₂ : P.card ≤ 2*U.card := by
    have he' : 3*(P.card:ℝ) ≤ 4*E.card := by exact_mod_cast he
    have hk : 4*exp (-3*q) ≤ 1 := by rw [← exp_zero];((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast);linarith [h.reg.size]
    have hh' : (P.card:ℝ) ≤ 2*U.card := by
      rw [card_sdiff_of_subset hu,Nat.cast_sub (card_le_card hu)] at h₁
      linarith only [h₁,he',mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg P.card : (0:ℝ) ≤ _)]
    exact_mod_cast hh'
  refine ⟨U,hu,h₁,?_⟩
  intro Y hy hp f hf
  apply unscale h.reg.toLarge hb (hu.trans h.sub) h₂ hf
  intro c hc hc'
  exact (hU (c • f) ⟨(rows _).smul_mem c hf,hc,Y,hy.trans hu,hp.mono hu (fun _ h => h),
    hc'⟩).trans (h.reg.save h.dim I)

end Erdos89.Scale
end
end


/- Recondition -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open Erdos89.Additive
variable {q p y : ℝ} {N d : ℕ}

variable {S U : Finset ℂ} {G G' : Motion → Prop} {u v u' v' : ℝ}

variable {ι : Type*} [Fintype ι] {a : ι → Coordinate P} {f b : ι → ℂ}
    {I : Finset ι} {i : ι} {g : Motion} {x y' : ℂ}

variable {w : ι → ι → ℂ} {D B : ℝ}

variable {m : ℕ}

variable {E : Finset ℂ} {A : Finset Motion} {j : ℕ}

structure State (a : ι → Coordinate P) (I : Finset ι) (q : ℝ)
    (S : Finset ℂ) (G : Motion → Prop) (v : ℝ) : Prop where
  family : Family P q a S G
  supply : Supply S G (expense q P) v
  faithful : Faithful a S I
  detect : Detect a I q S G
  visible : ∀ g, G g → Visible P S q g

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.shrink (h : Large N q C) {U : Finset ℂ} (hu : U ⊆ S)
    (hs : 7*N ≤ 8*S.card) (hl : ((S \ U).card:ℝ) ≤ exp (-10*q)*N) :
    3*N ≤ 4*U.card := by
  have hs' : 7*(N:ℝ) ≤ 8*S.card := by exact_mod_cast hs
  have hk : 8*exp (-10*q) ≤ 1 := by rw [← exp_zero];((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast);linarith [h.size]
  rw [card_sdiff_of_subset hu,Nat.cast_sub (card_le_card hu)] at hl
  have hu' : 3*(N:ℝ) ≤ 4*U.card := by
    linarith only [hl,hs',mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg N : (0:ℝ) ≤ _)]
  exact_mod_cast hu'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.probe_half (h : Large P.card q C) (hU : P.card ≤ 2*U.card) :
    Probe P S G q U := by
  left
  apply le_trans (show (P.card:ℝ) ≤ 2*U.card by exact_mod_cast hU)
  have h₂ := h.two_factor.trans h.growth_ge
  exact mul_le_mul_of_nonneg_right (h₂.trans (le_self_pow₀ (by linarith)
    (by norm_num : (6:ℕ) ≠ 0))) (Nat.cast_nonneg _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Faithful.shrink (hf : Faithful a S I) (hb : Broad a I q S)
    (hu : U ⊆ S) (hh : P.card ≤ 2*U.card) : Faithful a U I := by
  intro f h hl
  have he := hb U hu hh f h
  rw [hl,mul_zero] at he
  exact hf f h (he.antisymm (osc_nonneg ..))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem recondition (h : Regime P q C) (hs : Size q ι)
    (ha : Family P q a S G) (hg : Supply S G (expense q P) v)
    (hf : Faithful a S I) (hb : Broad a I q S) (hc : Action a S I G (actionBound q))
    (hu : 7*P.card ≤ 8*S.card) (hv : Limit P q (v+2*toll P)) :
    ∃ U ⊆ S, ((S \ U).card:ℝ) ≤ exp (-2*q)*P.card ∧
      ∃ G' : Motion → Prop, (∀ g, G' g → G g) ∧ State a I q U G' (v+3*toll P) := by
  have hl : 0 ≤ toll P := by unfold toll;positivity
  have hv' : Limit P q v := le_trans (by linarith : v ≤ v+2*toll P) hv
  obtain ⟨w,hw⟩ := has_frame hf (one_le_exp_iff.mpr (level_pos ..).le)
    (exp_pos _).le hc
  obtain ⟨E,he,hE,hd,H,hh,ht⟩ := hw.uniform h hs ha (by omega) hv' hg
  have h₁ := h.shrink he hu hE
  have hn := h.pos
  have hcal : Calibrated a I q C S E G (fun g => H g ∧ Occurs E g)
      (v+2*toll P) w :=
    ⟨h,hs,ha,hw,hc,he,card_pos.mp (by omega),hd,fun g h => hh g h.1,
      fun _ h => h.2,ht.occurs,hv⟩
  obtain ⟨U,hU,h₂,h₃⟩ := hcal.common hb h₁
  have h₄ : ((S \ U).card:ℝ) ≤ exp (-2*q)*P.card := by
    apply (loss_trans he hU hE h₂).trans
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast);rw [max_def];split <;> linarith [h.size]
  have h₅ : P.card ≤ 2*U.card := by
    have hs' : 7*(P.card:ℝ) ≤ 8*S.card := by exact_mod_cast hu
    have hk : 8*exp (-2*q) ≤ 1 := by rw [← exp_zero];((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast);linarith [h.size]
    rw [card_sdiff_of_subset (hU.trans he),Nat.cast_sub (card_le_card (hU.trans he))] at h₄
    have hu' : (P.card:ℝ) ≤ 2*U.card := by
      linarith [mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg P.card : (0:ℝ) ≤ _)]
    exact_mod_cast hu'
  have hsub := hU.trans he
  let K := fun g => (H g ∧ Occurs E g) ∧ Visible P U q g
  have hk : ∀ g, K g → G g := fun g h => (hh g h.1.1).1
  refine ⟨U,hsub,h₄,K,hk,ha.mono hsub hk,?_,hf.shrink hb hsub h₅,
    h₃.mono Subset.rfl (fun _ h => h.1),fun _ h => h.2⟩
  rw [show v+3*toll P = v+2*toll P+P.card^3 by unfold toll;ring]
  exact (hcal.supply.mono hU (fun _ hg => hg) le_rfl le_rfl).visible h (hsub.trans ha.sub)

end Erdos89.Scale
end
end


/- Observable -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open Erdos89.Additive
variable {q p y : ℝ} {N d : ℕ}

variable {S U : Finset ℂ} {G G' : Motion → Prop} {u v u' v' : ℝ}

variable {ι : Type*} [Fintype ι] {a : ι → Coordinate P} {f b : ι → ℂ}
    {I : Finset ι} {i : ι} {g : Motion} {x y' : ℂ}

variable {w : ι → ι → ℂ} {D B : ℝ}

variable {m : ℕ}

variable {E : Finset ℂ} {A : Finset Motion} {j : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def cutoff (q : ℝ) (N : ℕ) := exp (-4*q)*N

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.cutoff_gt (h : Large N q C) : 1 < cutoff q N := by
  rw [cutoff,h.card,← exp_add,one_lt_exp_iff]
  linarith [h.ge,h.big]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.cutoff_small (h : Large N q C) (hs : N ≤ 2*S.card) :
    cutoff q N ≤ S.card := by
  have hs' : (N:ℝ) ≤ 2*S.card := by exact_mod_cast hs
  have ht : 2*exp (-4*q) ≤ 1 := by rw [← exp_zero];((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast);linarith [h.size]
  unfold cutoff
  linarith [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg N : (0:ℝ) ≤ _)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.product (h : Large N q C) (hs : cutoff q N ≤ S.card)
    (hu : cutoff q N ≤ U.card) :
    exp (-11*q)*N^2 < ((S ×ˢ U).card:ℝ) := by
  rw [card_product,Nat.cast_mul]
  apply lt_of_lt_of_le _ (mul_le_mul hs hu (zero_le_one.trans h.cutoff_gt.le)
    (Nat.cast_nonneg _))
  rw [← sq,cutoff,mul_pow,← Real.exp_nat_mul]
  apply mul_lt_mul_of_pos_right _ (by exact pow_pos (Nat.cast_pos.mpr h.pos) _)
  rw [exp_lt_exp];push_cast;linarith [h.size]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Supply.observer (hs : Supply S G (expense q P) v) (h : Regime P q C)
    (hv : Limit P q v) (hp : S ⊆ P) (hu : U ⊆ S) (hh : cutoff q P.card ≤ U.card) :
    ∃ g, G g ∧ Visible P U q g := by
  by_contra! hn
  apply (h.product hh hh).not_ge
  apply hs.small h hp hv h.limit_toll (product_subset_product hu hu)
  intro R hr ht
  apply h.rare (hr.trans (comparisons_mono (offDiag_mono hp) _))
  intro z hz
  obtain ⟨h₁,h₂,hg⟩ := ht z hz
  exact ⟨mem_product.mpr ⟨(mem_product.mp h₁).2,(mem_product.mp h₂).2⟩,hn _ hg⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Visible.domain_probe (h : Visible P U q g) (hg : G g) (hu : U ⊆ S) :
    Probe P S G q (domain U g) := by
  have hl : matchesOf (U ×ˢ U) g ⊆ matchesOf (domain U g ×ˢ S) g := by
    intro t ht
    obtain ⟨ht,he⟩ := mem_matchesOf.mp ht
    obtain ⟨hx,hy⟩ := mem_product.mp ht
    exact mem_matchesOf.mpr ⟨mem_product.mpr ⟨mem_domain.mpr ⟨hx,he.symm ▸ hy⟩,hu hy⟩,he⟩
  rw [Visible,← pop_full U] at h
  exact Or.inr ⟨g,hg,h.trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_le_card hl)) (exp_pos _).le)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem osc_residual (hp : U ⊆ P) (f : ι → ℂ) (g : Motion) (i : ι) :
    osc a (domain U g) (residual a g i f) ≤ (1+‖(a i).slope g‖) * osc a U f := by
  have hn := osc_nonneg a U f
  have hm (x) (hx : x ∈ domain U g) : (x,g.act x) ∈ matchesOf (P ×ˢ P) g := by
    obtain ⟨hx,hy⟩ := mem_domain.mp hx
    exact mem_matchesOf.mpr ⟨mem_product.mpr ⟨hp hx,hp hy⟩,rfl⟩
  apply osc_le (by positivity)
  intro x hx y hy
  have he := along_residual (f:=f) (a:=a) (i:=i) (hm _ hx) (hm _ hy)
  obtain ⟨hx,hx'⟩ := mem_domain.mp hx
  obtain ⟨hy,hy'⟩ := mem_domain.mp hy
  rw [he,add_mul,one_mul]
  exact norm_sub_le_of_le (le_osc _ _ hx' hy') ((norm_mul _ _).le.trans
    (mul_le_mul_of_nonneg_left (le_osc _ _ hx hy) (norm_nonneg _)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem State.observe (hs : State a I q S G v) (h : Large N q C)
    (hg : G g) (hu : U ⊆ S) (hv : Visible P U q g)
    (hf : f ∈ rows (insert i I)) :
    osc a S (residual a g i f) ≤ exp (2*level q 14)*osc a U f := by
  have hh := hs.detect _ ((filter_subset _ _).trans hu)
    (hv.domain_probe hg hu) _ (rows_residual (g:=g) (a:=a) hf)
  apply (hh.trans (mul_le_mul_of_nonneg_left
    (osc_residual (hu.trans hs.family.sub) _ _ _) (exp_pos _).le)).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (osc_nonneg ..)
  have ht : Cap ‖(a i).slope g‖ (level q 1) :=
    ⟨norm_nonneg _,((hs.family.band _ hg i).relax h).1⟩
  unfold detection
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  rw [max_eq_right (level_pos ..).le]
  linarith [h.size,h.level_ge (show (1:ℝ) ≤ 1 by norm_num),
    h.step (show (1:ℝ)+1 ≤ 14 by norm_num)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem State.independent (hs : State a I q S G v) (h : Regime P q C)
    (hv : Limit P q v) (hu : U ⊆ S) (hh : cutoff q P.card ≤ U.card) (i : ι) :
    Faithful a U (insert i I) := by
  obtain ⟨g,hg,hg'⟩ := hs.supply.observer h hv hs.family.sub hu hh
  have hp : 1 < U.card := by exact_mod_cast (h.cutoff_gt.trans_le hh)
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hp
  intro b hb he
  have ht := hs.observe h.toLarge hg hu hg' hb
  rw [he,mul_zero] at ht
  have hr := hs.faithful _ (rows_residual (a:=a) (g:=g) hb)
    (ht.antisymm (osc_nonneg ..))
  have hu' (j) (hj : j ≠ i) : b j = 0 := by
    have hn : (a j).slope g ≠ (a i).slope g := fun e => hj (hs.family.sep _ hg e)
    have hj' := congrFun hr j
    simp only [residual,moved,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hj'
    rw [mul_comm _ (b j),← mul_sub] at hj'
    exact (mul_eq_zero.mp hj').resolve_right (sub_ne_zero.mpr hn)
  have hv' : b = Pi.single i (b i) := by
    ext1 j
    by_cases hj : j = i
    · subst j; simp
    rw [hu' _ hj,Pi.single_eq_of_ne hj]
  have hz := (le_osc a b hx hy).trans he.le
  have h₀ := norm_le_zero_iff.mp hz
  conv_lhs at h₀ => rw [hv']
  simp only [along,single_dotProduct,← mul_sub] at h₀
  have hi := (mul_eq_zero.mp h₀).resolve_right
    (sub_ne_zero.mpr fun h' => hxy ((a i).inj (hs.family.sub (hu hx)) (hs.family.sub (hu hy)) h'))
  exact funext fun j => by by_cases hj : j = i;exact hj.symm ▸ hi;exact hu' j hj

end Erdos89.Scale
end
end


/- OuterRatio -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open Erdos89.Additive
variable {q p y : ℝ} {N d : ℕ}

variable {S U : Finset ℂ} {G G' : Motion → Prop} {u v u' v' : ℝ}

variable {ι : Type*} [Fintype ι] {a : ι → Coordinate P} {f b : ι → ℂ}
    {I : Finset ι} {i : ι} {g : Motion} {x y' : ℂ}

variable {w : ι → ι → ℂ} {D B : ℝ}

variable {m : ℕ}

variable {E : Finset ℂ} {A : Finset Motion} {j : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ratio_approx {x y t : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) {n : ℕ}
    (h : 1024*(n:ℝ)*‖y-t*x‖ ≤ ‖y‖) : Approx n (y/x) t := by
  refine ⟨div_ne_zero hy hx,?_⟩
  rw [norm_sub_rev,div_sub' hx,mul_comm x t,norm_div,norm_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right h (norm_nonneg _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.outer_size (h : Large N q C) :
    1024*(precision (firstLevel q):ℝ)*
      (1 + exp (level q 1) + exp (2*level q 14)) ≤ exp (4*level q 14) := by
  have hr : Range q (firstLevel q) := ⟨le_rfl,h.first⟩
  have ht : Cap (precision (firstLevel q)) (400*firstLevel q) := by
    refine ⟨Nat.cast_nonneg _,?_⟩
    linarith [h.round hr,exp_pos (400*firstLevel q)]
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  simp only [max_def]
  split_ifs <;> linarith [h.first_small,h.size,h.level_ge (show (1:ℝ) ≤ 1 by norm_num),
    h.step (show (1:ℝ)+1 ≤ 14 by norm_num)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def exterior (a : ι → Coordinate P) (f : ι → ℂ) (S : Finset ℂ) (q : ℝ) (x : ℂ) (s : ℝ) :=
  S.filter fun y => exp (4*level q 14)*s ≤ ‖along a f y-along a f x‖

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem State.outer (hs : State a I q S G v) (h : Large N q C)
    (hf : f ∈ rows (insert i I)) (hu : U ⊆ S) (hx : x ∈ U)
    (hp : 0 < osc a U f) {z : Comparison} (hz : z ∈ all S)
    (hg : G (ofPair z)) (hv : Visible P U q (ofPair z))
    (h₁ : z.1 ∈ exterior a f S q x (osc a U f) ×ˢ U)
    (h₂ : z.2 ∈ exterior a f S q x (osc a U f) ×ˢ U) :
    Approx (precision (firstLevel q))
      ((along a f z.2.1-along a f x)/(along a f z.1.1-along a f x)) ((a i).slope (ofPair z)) := by
  obtain ⟨h₁',h₁⟩ := mem_product.mp h₁
  obtain ⟨h₂',h₂⟩ := mem_product.mp h₂
  obtain ⟨h₁',hl⟩ := mem_filter.mp h₁'
  obtain ⟨_,hr⟩ := mem_filter.mp h₂'
  have hn := mul_pos (exp_pos (4*level q 14)) hp
  apply ratio_approx (norm_pos_iff.mp (hn.trans_le hl)) (norm_pos_iff.mp (hn.trans_le hr))
  let b := (a i).slope (ofPair z)
  let s := osc a U f
  have hm := comparisons_mono (offDiag_mono hs.family.sub) lengthOf hz
  have he := (le_osc a _ h₁' (hu h₁)).trans (hs.observe h hg hu hv hf)
  have he' := along_residual (a:=a) (i:=i) (f:=f) (left_mem hm) (right_mem hm)
  change ‖along a _ (left z).1 - along a _ (right z).1‖ ≤ _ at he
  rw [he'] at he
  have hbp : ‖b‖ ≤ exp (level q 1) := ((hs.family.band _ hg i).relax h).1
  have h₃ : ‖(along a f z.2.2-along a f x) - b * (along a f z.1.2-along a f x)‖ ≤
      (1+exp (level q 1))*s := by
    rw [add_mul,one_mul]
    exact norm_sub_le_of_le (le_osc a f h₂ hx) ((norm_mul _ _).le.trans
      (mul_le_mul hbp (le_osc _ _ h₁ hx) (norm_nonneg _) (exp_pos _).le))
  apply le_trans _ hr
  apply le_trans _ (mul_le_mul_of_nonneg_right h.outer_size hp.le)
  conv_rhs => rw [mul_assoc,add_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ ((norm_add_le ..).trans (add_le_add h₃ he))
  simp only [b,left,right]
  exact le_of_eq (congrArg norm (by ring))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem State.exterior_small (hs : State a I q S G v) (h : Regime P q C)
    (hv : Limit P q v) (hf : f ∈ rows (insert i I)) (hu : U ⊆ S)
    (hU : cutoff q P.card ≤ U.card) (hx : x ∈ U) (hp : 0 < osc a U f) :
    ((exterior a f S q x (osc a U f)).card:ℝ) < cutoff q P.card := by
  have hl := h.toLarge
  let E := exterior a f S q x (osc a U f)
  let η := exp (-100*firstLevel q)
  let J := gapCost P.card C (middle q) (exp (-200*q)) η
  have ht : Limit P q (J*P.card^3+toll P) := by
    have hj : Cap J (12*q) := by
      have hc := h.const
      unfold J η
      rw [gapCost,middle,Real.log_exp,h.log]
      ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
      simp only [max_def]
      split_ifs <;> linarith [h.size,h.ge,large_level h.size (le_refl (firstLevel q))]
    rw [Limit,toll,← add_one_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    rw [max_def];split <;> linarith [h.size]
  by_contra! hh
  apply (hl.product hh hU).not_ge
  apply hs.supply.small h hs.family.sub hv ht (product_subset_product (filter_subset _ _) hu)
  intro R hr he
  rw [← card_filter_add_card_filter_not (s:=R) (fun t => Visible P U q (ofPair t)),
    Nat.cast_add]
  apply add_le_add
  · apply (hs.family.slopes i _ ⟨le_rfl,h.first⟩).approx_count
      (prec_pos _) h.incidences h.const.nonneg h.middle_ge h.pos hs.family.sub
      ((filter_subset _ _).trans hr)
      (fun t => (along a f t.2 - along a f x)/(along a f t.1 - along a f x))
      _ h.Hδ (exp_pos _) (exp_pos _).le
    intro t ht
    obtain ⟨ht,hh⟩ := mem_filter.mp ht
    obtain ⟨h₁,h₂,hg⟩ := he t ht
    exact hs.outer hl hf hu hx hp (hr ht) hg hh h₁ h₂
  apply h.rare ((filter_subset _ _).trans
    (hr.trans (comparisons_mono (offDiag_mono hs.family.sub) _)))
  intro t ht
  obtain ⟨ht,hb⟩ := mem_filter.mp ht
  obtain ⟨h₁,h₂,_⟩ := he t ht
  exact ⟨mem_product.mpr ⟨(mem_product.mp h₁).2,(mem_product.mp h₂).2⟩,hb⟩

end Erdos89.Scale
end
end


/- Adjoin -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open Erdos89.Additive
variable {q p y : ℝ} {N d : ℕ}

variable {S U : Finset ℂ} {G G' : Motion → Prop} {u v u' v' : ℝ}

variable {ι : Type*} [Fintype ι] {a : ι → Coordinate P} {f b : ι → ℂ}
    {I : Finset ι} {i : ι} {g : Motion} {x y' : ℂ}

variable {w : ι → ι → ℂ} {D B : ℝ}

variable {m : ℕ}

variable {E : Finset ℂ} {A : Finset Motion} {j : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem State.adjoin_row (hs : State a I q S G v) (h : Regime P q C) (hv : Limit P q v)
    (hf : f ∈ rows (insert i I)) (hu : U ⊆ S) (hh : P.card ≤ 2*U.card)
    (he : osc a U f ≤ 1) : Nearly a S (cutoff q P.card) (2*exp (4*level q 14)) f := by
  have hU := h.cutoff_small hh
  have ht : 1 < U.card := by exact_mod_cast (h.cutoff_gt.trans_le hU)
  by_cases hz : osc a U f = 0
  · have hf' := hs.independent h hv hu hU i f hf hz
    exact ⟨S,Subset.rfl,by simp [show 0 ≤ cutoff q P.card from zero_le_one.trans h.cutoff_gt.le],
      by simp [hf',osc];positivity⟩
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < U.card by omega)
  have hp : 0 < osc a U f := lt_of_le_of_ne (osc_nonneg ..) (Ne.symm hz)
  let E := exterior a f S q x (osc a U f)
  refine ⟨S \ E,sdiff_subset,?_,osc_le (by positivity) ?_⟩
  · rw [Finset.sdiff_sdiff_eq_self (show E ⊆ S from filter_subset _ _)]
    exact (hs.exterior_small h hv hf hu hU hx hp).le
  have hr (y) (hy : y ∈ S \ E) : ‖along a f y - along a f x‖ ≤ exp (4*level q 14) := by
    obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
    exact (le_of_not_ge (fun he => hn (mem_filter.mpr ⟨hy,he⟩))).trans
      (mul_le_of_le_one_right (exp_pos _).le he)
  intro y hy z hz
  rw [two_mul,← sub_sub_sub_cancel_right (along a f y) (along a f z) (along a f x)]
  exact norm_sub_le_of_le (hr y hy) (hr z hz)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem State.adjoin_broad (hs : State a I q S G v) (h : Regime P q C)
    (hd : Size q ι) (hv : Limit P q v) (i : ι) :
    ∃ E ⊆ S, ((S \ E).card:ℝ) ≤ exp (-3*q)*P.card ∧ Broad a (insert i I) q E := by
  let J := insert i I
  let A := fun f => f ∈ rows J ∧ ∃ U ⊆ S, P.card ≤ 2*U.card ∧ osc a U f ≤ 1
  have hA : ∀ f, A f → f ∈ rows J ∧ Nearly a S (cutoff q P.card)
      (2*exp (4*level q 14)) f := by
    rintro f ⟨hf,U,hU,hh,hu⟩
    exact ⟨hf,hs.adjoin_row h hv hf hU hh hu⟩
  obtain ⟨E,he,hl,hm⟩ := combine A (zero_le_one.trans h.cutoff_gt.le) (by positivity) hA
  refine ⟨E,he,?_,?_⟩
  · apply hl.trans
    rw [cutoff,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have := hd.sub J
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast);linarith [h.ge]
  intro U hu hh f hf
  by_cases hz : osc a U f = 0
  · have ht := hs.independent h hv (hu.trans he) (h.cutoff_small hh) i f hf hz
    simp [ht,osc]
  have hp := lt_of_le_of_ne (osc_nonneg a U f) (Ne.symm hz)
  let c := (osc a U f:ℂ)⁻¹
  have hc (V : Finset ℂ) : osc a V (c • f) = (osc a U f)⁻¹ * osc a V f := by
    rw [osc_smul];simp [c,abs_of_pos hp]
  have h₁ := hm (c • f) ⟨(rows _).smul_mem _ hf,U,hu.trans he,hh,
    by rw [hc,inv_mul_cancel₀ hp.ne']⟩
  rw [hc,inv_mul_le_iff₀ hp,mul_comm] at h₁
  apply h₁.trans
  apply mul_le_mul_of_nonneg_right _ hp.le
  have ht := hd.pow h.toLarge J (by norm_num : (0:ℝ) ≤ 3) (by norm_num)
  unfold actionBound
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [h.level_mono (show (2:ℝ) ≤ 14 by norm_num),
    h.level_ge (show (1:ℝ) ≤ 2 by norm_num),h.size,
    h.step (show (14:ℝ)+1 ≤ 16 by norm_num)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem State.adjoin_action (hs : State a I q S G v) (h : Large N q C)
    (he : E ⊆ S) (i : ι) :
    Action a E (insert i I) (fun g => G g ∧ Visible P E q g) (actionBound q) := by
  rintro g ⟨hg,hv⟩ f hf j
  have hu := (osc_mono he).trans (hs.observe h hg he hv hf)
  have ht (k) := ((hs.family.band _ hg k).relax h).1
  have hm : osc a E (residual a g j f) ≤ osc a E (residual a g i f) +
      ‖(a j).slope g - (a i).slope g‖ * osc a E f := by
    rw [← osc_smul]
    have heq : residual a g j f =
        residual a g i f - ((a j).slope g - (a i).slope g) • f := by
      rw [residual,residual,sub_smul];abel
    rw [heq]
    exact osc_sub ..
  apply (hm.trans (add_le_add hu (mul_le_mul_of_nonneg_right
    (norm_sub_le_of_le (ht j) (ht i)) (osc_nonneg ..)))).trans
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (osc_nonneg ..)
  unfold actionBound
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  rw [max_self,max_def]
  split <;> linarith [h.step (show (14:ℝ)+1 ≤ 16 by norm_num),h.size,
    h.level_ge (show (1:ℝ) ≤ 1 by norm_num),h.level_mono (show (1:ℝ) ≤ 14 by norm_num)]

end Erdos89.Scale
end
end


/- Flag -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open Erdos89.Additive
variable {q p y : ℝ} {N d : ℕ}

variable {S U : Finset ℂ} {G G' : Motion → Prop} {u v u' v' : ℝ}

variable {ι : Type*} [Fintype ι] {a : ι → Coordinate P} {f b : ι → ℂ}
    {I : Finset ι} {i : ι} {g : Motion} {x y' : ℂ}

variable {w : ι → ι → ℂ} {D B : ℝ}

variable {m : ℕ}

variable {E : Finset ℂ} {A : Finset Motion} {j : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def pointLoss (q : ℝ) (m : ℕ) := exp (-5*q)+2*m*exp (-2*q)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def totalCost (P : Finset ℂ) (q : ℝ) (m : ℕ) :=
  exp (24*q)*toll P + toll P + 4*m*toll P

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.point_loss (h : Large N q C) (hd : Size q ι) (I : Finset ι) :
    pointLoss q I.card ≤ exp (-q) := by
  have ht := hd.sub I
  unfold pointLoss
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  rw [max_def]
  split <;> linarith [h.size]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.total_cost (h : Large P.card q C) (hd : Size q ι) (I : Finset ι) :
    Limit P q (totalCost P q I.card+3*toll P) := by
  have ht := hd.sub I
  have hn := h.num
  unfold Limit totalCost toll
  conv_rhs => rw [h.card,← Real.exp_nat_mul,← Real.exp_add]
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  simp only [max_def]
  split_ifs <;> linarith [h.size]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.retained (h : Large P.card q C) (hu : S ⊆ P)
    (he : ((P \ S).card:ℝ) ≤ exp (-q)*P.card) : 15*P.card ≤ 16*S.card := by
  have ht : 16*exp (-q) ≤ 1 := by rw [← exp_zero];((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast);linarith [h.size]
  rw [card_sdiff_of_subset hu,Nat.cast_sub (card_le_card hu)] at he
  have hh : 15*(P.card:ℝ) ≤ 16*S.card := by
    linarith [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg P.card : (0:ℝ) ≤ _)]
  exact_mod_cast hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.remaining (h : Large P.card q C) (hu : U ⊆ S)
    (he : ((S \ U).card:ℝ) ≤ exp (-3*q)*P.card) (hs : 15*P.card ≤ 16*S.card) :
    7*P.card ≤ 8*U.card := by
  have ht : 16*exp (-3*q) ≤ 1 := by rw [← exp_zero];((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast);linarith [h.size]
  rw [card_sdiff_of_subset hu,Nat.cast_sub (card_le_card hu)] at he
  have hh : 7*(P.card:ℝ) ≤ 8*U.card := by
    have hs' : 15*(P.card:ℝ) ≤ 16*S.card := by exact_mod_cast hs
    linarith [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg P.card : (0:ℝ) ≤ _)]
  exact_mod_cast hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem State.extend (h : Regime P q C) (hd : Size q ι)
    (hs : State a I q S G (totalCost P q I.card))
    (hl : ((P \ S).card:ℝ) ≤ pointLoss q I.card*P.card) (hi : i ∉ I) :
    ∃ U ⊆ S, ((P \ U).card:ℝ) ≤ pointLoss q (insert i I).card*P.card ∧
      ∃ G' : Motion → Prop, (∀ g, G' g → G g) ∧
        State a (insert i I) q U G' (totalCost P q (insert i I).card) := by
  have hn := h.retained hs.family.sub (hl.trans
    (mul_le_mul_of_nonneg_right (h.point_loss hd _) (Nat.cast_nonneg _)))
  have hp := h.total_cost hd I
  have ht : 0 ≤ toll P := by unfold toll;positivity
  have hv : Limit P q (totalCost P q I.card) := le_trans (le_add_of_nonneg_right
    (show 0 ≤ 3*toll P by positivity)) hp
  obtain ⟨E,he,hE,hb⟩ := hs.adjoin_broad h hd hv i
  have he' := h.remaining he hE hn
  have hf := hs.independent h hv he (h.cutoff_small (by omega)) i
  let H := fun g => G g ∧ Visible P E q g
  have hx : Family P q a E H := hs.family.mono he (fun _ h => h.1)
  have hh : Supply E H (expense q P) (totalCost P q I.card+toll P) :=
    (hs.supply.mono he (fun _ hh => hh) le_rfl le_rfl).visible h hx.sub
  have hu : Limit P q ((totalCost P q I.card+toll P)+2*toll P) := by
    rw [add_assoc,show toll P+2*toll P = 3*toll P by ring]
    exact hp
  obtain ⟨U,hU,hl',G',hg,hr⟩ := recondition h hd hx hh hf hb
    (hs.adjoin_action h.toLarge he i) he' hu
  refine ⟨U,hU.trans he,?_,G',fun _ h' => (hg _ h').1,?_⟩
  · apply (loss_trans hs.family.sub (hU.trans he) hl (loss_trans he hU hE hl')).trans
    rw [card_insert_of_notMem hi,pointLoss,pointLoss,Nat.cast_add,Nat.cast_one]
    have hm := exp_le_exp.mpr (show -3*q ≤ -2*q by linarith [h.ge])
    linarith only [mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg P.card : (0:ℝ) ≤ _)]
  rw [card_insert_of_notMem hi,show totalCost P q (I.card+1) =
      totalCost P q I.card+toll P+3*toll P by unfold totalCost; push_cast; ring]
  exact hr

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Regime.flag (h : Regime P q C) (hd : Size q ι)
    (ha : Family P q a S G)
    (hl : ((P \ S).card:ℝ) ≤ exp (-5*q)*P.card)
    (hh : Supply S G (expense q P) (exp (24*q)*toll P)) (I : Finset ι) :
    ∃ U ⊆ S, ((P \ U).card:ℝ) ≤ pointLoss q I.card*P.card ∧
      ∃ G' : Motion → Prop, (∀ g, G' g → G g) ∧
        State a I q U G' (totalCost P q I.card) := by
  induction I using Finset.induction_on with
  | empty =>
    let H := fun g => G g ∧ Visible P S q g
    have he : ∀ g, H g → G g := fun _ h => h.1
    refine ⟨S,Subset.rfl,by simpa [pointLoss] using hl,H,he,ha.mono Subset.rfl he,
      ?_,fun _ hf _ => rows_empty hf,?_,fun _ h => h.2⟩
    · simp only [totalCost,card_empty,Nat.cast_zero,mul_zero,zero_mul,add_zero]
      exact hh.visible h ha.sub
    intro Y _ _ f hf
    simp [rows_empty hf,osc]
  | @insert i I hi ih =>
    obtain ⟨V,hv,hV,H,hh,ht⟩ := ih
    obtain ⟨U,hu,hU,H',h',ht'⟩ := ht.extend h hd hV hi
    exact ⟨U,hu.trans hv,hU,H',fun _ hh' => hh _ (h' _ hh'),ht'⟩

end Erdos89.Scale
end
end


/- Simultaneous -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open Erdos89.Additive
variable {q p y : ℝ} {N d : ℕ}

variable {S U : Finset ℂ} {G G' : Motion → Prop} {u v u' v' : ℝ}

variable {ι : Type*} [Fintype ι] {a : ι → Coordinate P} {f b : ι → ℂ}
    {I : Finset ι} {i : ι} {g : Motion} {x y' : ℂ}

variable {w : ι → ι → ℂ} {D B : ℝ}

variable {m : ℕ}

variable {E : Finset ℂ} {A : Finset Motion} {j : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem State.action (hs : State a I q S G v) (h : Large N q C) :
    Action a S I G (actionBound q) := by
  intro g hg f hf i
  have hu := hs.detect _ (filter_subset _ _)
    ((hs.visible g hg).domain_probe hg Subset.rfl) _ (rows_residual (a:=a) (g:=g)
      (rows_mono (subset_insert i I) hf))
  apply (hu.trans (mul_le_mul_of_nonneg_left
    (osc_residual hs.family.sub _ _ _) (exp_pos _).le)).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (osc_nonneg ..)
  have ht : Cap ‖(a i).slope g‖ (level q 1) :=
    ⟨norm_nonneg _,((hs.family.band _ hg i).relax h).1⟩
  unfold actionBound detection
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  rw [max_eq_right (level_pos ..).le]
  linarith [h.size,h.level_ge (show (1:ℝ) ≤ 1 by norm_num),
    h.level_mono (show (1:ℝ) ≤ 14 by norm_num),h.step (show (14:ℝ)+1 ≤ 16 by norm_num)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Regime.over (h : Regime P q C) : Over P (coord P (middle q)) := by
  have he : √(L P.card) = exp (50*q) := by
    rw [h.log,← Real.exp_half,show 100*q/2 = 50*q by ring]
  apply over_coord h.four h.ratio_le h.incidences h.const.nonneg h.middle_ge
  · have := h.const
    rw [he,middle,Real.log_exp];((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast);linarith [h.size]
  rw [he];((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast);linarith [h.size]

structure Simultaneous (P : Finset ℂ) (q : ℝ) {K : Subfield ℂ}
    (A : Finset (K →+* ℂ)) (a : A → Coordinate P) (S : Finset ℂ) (G : Motion → Prop) : Prop where
  mul : ∀ i : A, (a i).slope = multiplier i.val
  size : Size q A
  loss : ((P \ S).card:ℝ) ≤ exp (-q)*P.card
  state : State a univ q S G (totalCost P q A.card)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Regime.simultaneous (h : Regime P q C)
    (A : Finset (coord P (middle q) →+* ℂ)) (hd : Size q A) :
    ∃ (a : A → Coordinate P) (S : Finset ℂ) (G : Motion → Prop),
      Simultaneous P q A a S G := by
  have hh : Cap A.card q := by
    unfold Size at hd
    rw [Fintype.card_coe] at hd
    exact hd.mono (by linarith [h.ge])
  have he (E) (hE : E ∈ conflicts A) : ¬Over P E := by
    obtain ⟨⟨σ,τ⟩,hm,rfl⟩ := mem_image.mp hE
    exact not_over_equalizer σ τ (mem_offDiag.mp hm).2.2
  obtain ⟨a,S,G,hm,hf,hl,hs⟩ := h.family h.ratio_le h.incidences h.over A hh he
  obtain ⟨U,_,hu,H,_,ht⟩ := h.flag hd hf hl hs univ
  rw [card_univ,Fintype.card_coe] at ht
  exact ⟨a,U,H,hm,hd,hu.trans (mul_le_mul_of_nonneg_right
    (h.point_loss hd univ) (Nat.cast_nonneg _)),ht⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.dim (h : Large N q C) {β : Type*} [Fintype β]
    (he : (Fintype.card β:ℝ) ≤ W N ^ 10) : Size q β := by
  have h₁ : W N = 100*q := by rw [W,h.log,Real.log_exp]
  refine ⟨Nat.cast_nonneg _,he.trans ?_⟩
  have := h.very_small
  rw [h₁];((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast);linarith [h.size]

end Erdos89.Scale
end
end


/- ContractingDifference -/
section
noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace Erdos89.Scale
open Motion Real

namespace Places

variable {K : Subfield ℂ} (hK : Stable K)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def invol : K →+* K :=
  ((starRingEnd ℂ).comp K.subtype).codRestrict K (fun z => hK _ z.property)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem twice : Function.Involutive (invol hK) :=
  fun z => Subtype.ext (Complex.conj_conj (z : ℂ))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def pre (σ : K →+* ℂ) := σ.comp (invol hK)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def post (σ : K →+* ℂ) := (starRingEnd ℂ).comp σ

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
@[simp] theorem pre_pre (σ : K →+* ℂ) : pre hK (pre hK σ) = σ :=
  RingHom.ext fun z => congrArg σ (twice hK z)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
@[simp] theorem post_post (σ : K →+* ℂ) : post (post σ) = σ :=
  RingHom.ext fun z => Complex.conj_conj (σ z)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pre_post (σ : K →+* ℂ) : pre hK (post σ) = post (pre hK σ) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pre_multiplier (σ : K →+* ℂ) {g : Motion} (hu : ‖g.u‖ = 1) :
    multiplier (pre hK σ) g = (multiplier σ g)⁻¹ := by
  have he : invol hK (into K g.u) = (into K g.u)⁻¹ := by
    by_cases hm : g.u ∈ K
    · apply Subtype.ext
      change conj (into K g.u : ℂ) = (into K g.u : ℂ)⁻¹
      rw [into_coe hm,Complex.inv_eq_conj hu]
    simp [into,hm]
  change σ (invol hK (into K g.u)) = _
  rw [he,map_inv₀]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem post_multiplier (σ : K →+* ℂ) (g : Motion) :
    multiplier (post σ) g = conj (multiplier σ g) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem real_multiplier {σ : K →+* ℂ} (h : post σ = σ) (g : Motion) :
    (multiplier σ g).im = 0 :=
  Complex.conj_eq_iff_im.mp (congrArg (fun τ => multiplier τ g) h)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem compact_multiplier {σ : K →+* ℂ} (h : pre hK σ = post σ) {g : Motion}
    (hu : ‖g.u‖ = 1) (hg : g.u ∈ K) : ‖multiplier σ g‖ = 1 := by
  have hn : into K g.u ≠ 0 := by
    intro e
    have hr := into_coe hg
    rw [e] at hr
    simp [← hr] at hu
  have he := pre_multiplier hK σ hu
  rw [h,post_multiplier] at he
  have ht := Complex.mul_conj (multiplier σ g)
  rw [he,mul_inv_cancel₀ (show multiplier σ g ≠ 0 from fun e => hn (σ.injective (e.trans (map_zero σ).symm))),Complex.normSq_eq_norm_sq] at ht
  have hr : (1:ℝ) = ‖multiplier σ g‖^2 := by exact_mod_cast ht
  nlinarith [norm_nonneg (multiplier σ g)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem uniqueness {P : Finset ℂ} {H : ℝ}
    {σ : coord P H →+* ℂ} (hσ : pre stable_coord σ = σ)
    (σ₁ σ₂ : coord P H →+* ℂ) : σ₁ = σ₂ := by
  have ht : coord P H ≤ (σ₁.eqLocusField σ₂).map (coord P H).subtype := by
    apply Subfield.closure_le.mpr
    rintro u ⟨z,hz,hg,rfl⟩
    let v : coord P H := ⟨(ofPair z).u,Subfield.subset_closure ⟨z,hz,hg,rfl⟩⟩
    have hv : invol stable_coord v = v := σ.injective (DFunLike.congr_fun hσ v)
    have he : conj (v:ℂ) = (v:ℂ) := congrArg Subtype.val hv
    have hu : ‖(v:ℂ)‖ = 1 := hg.1
    have he' : v*v = 1 := by
      apply Subtype.ext
      change (v:ℂ)*(v:ℂ) = 1
      simpa only [he,Complex.normSq_eq_norm_sq,hu,one_pow,Complex.ofReal_one]
        using Complex.mul_conj (v:ℂ)
    refine Subfield.mem_map.mpr ⟨v,?_,rfl⟩
    change σ₁ v = σ₂ v
    rcases mul_self_eq_one_iff.mp he' with hv | hv <;> simp [hv]
  apply RingHom.ext
  intro v
  obtain ⟨w,hw,he⟩ := Subfield.mem_map.mp (ht v.property)
  exact (show w = v from Subtype.ext he) ▸ (show σ₁ w = σ₂ w from hw)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def orbit (σ : K →+* ℂ) : Finset (K →+* ℂ) :=
  {σ,post σ,pre hK σ,post (pre hK σ)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem self (σ : K →+* ℂ) : σ ∈ orbit hK σ := by simp [orbit]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem card_le (σ : K →+* ℂ) : (orbit hK σ).card ≤ 4 := by
  unfold orbit
  apply (card_insert_le ..).trans
  apply Nat.succ_le_succ
  apply (card_insert_le ..).trans
  apply Nat.succ_le_succ
  exact (card_insert_le ..).trans (by simp)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem post_orbit (σ : K →+* ℂ) : orbit hK (post σ) = orbit hK σ := by
  ext z
  simp only [orbit,mem_insert,mem_singleton,pre_post,post_post]
  tauto

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pre_orbit (σ : K →+* ℂ) : orbit hK (pre hK σ) = orbit hK σ := by
  ext z
  simp only [orbit,mem_insert,mem_singleton,pre_pre]
  tauto

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem orbit_eq {σ τ : K →+* ℂ} (h : τ ∈ orbit hK σ) :
    orbit hK τ = orbit hK σ := by
  simp only [orbit,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl
  · rfl
  · apply post_orbit
  · apply pre_orbit
  · rw [post_orbit,pre_orbit]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem disjoint {σ τ : K →+* ℂ} (h : τ ∉ orbit hK σ) :
    Disjoint (orbit hK σ) (orbit hK τ) := by
  refine disjoint_left.mpr fun x hx hy => h ?_
  rw [← orbit_eq hK hx, orbit_eq hK hy]
  exact self hK τ

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem representatives {m : ℕ} (S : Finset (K →+* ℂ)) (hs : 4*m ≤ S.card) :
    ∃ U ⊆ S, U.card = m ∧ (U : Set _).PairwiseDisjoint (orbit hK) := by
  induction m generalizing S with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp⟩
  | succ m ih =>
    obtain ⟨σ,hσ⟩ := card_pos.mp (show 0 < S.card by omega)
    have hc : 4*m ≤ (S \ orbit hK σ).card := by
      have := card_sdiff_add_card S (orbit hK σ)
      have := card_le_card (subset_union_left (s₁:=S) (s₂:=orbit hK σ))
      have := card_le hK σ
      omega
    obtain ⟨U,hu,hc,hd⟩ := ih _ hc
    refine ⟨insert σ U,insert_subset hσ (hu.trans sdiff_subset),?_,?_⟩
    · rw [card_insert_of_notMem (fun h => (mem_sdiff.mp (hu h)).2 (self hK σ)),hc]
    rw [coe_insert]
    exact hd.insert fun τ ht _ => disjoint hK (mem_sdiff.mp (hu ht)).2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem select {m : ℕ} (S : Finset (K →+* ℂ)) (hs : 16*m ≤ S.card)
    (color : (K →+* ℂ) → Fin 4) :
    ∃ (U : Finset (K →+* ℂ)) (j : Fin 4), U ⊆ S ∧ U.card = m ∧
      (U : Set _).PairwiseDisjoint (orbit hK) ∧ ∀ σ ∈ U, color σ = j := by
  obtain ⟨V,hv,hc,hd⟩ := representatives hK (m:=4*m) S (by omega)
  obtain ⟨j,_,hj⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s:=V) (f:=color) (fun _ _ => mem_univ _) univ_nonempty
    (n:=m) (by simpa using hc.ge)
  obtain ⟨U,hu,he⟩ := exists_subset_card_eq hj
  have hu' := hu.trans (filter_subset _ _)
  exact ⟨U,j,hu'.trans hv,he,hd.subset hu',fun _ h => (mem_filter.mp (hu h)).2⟩

end Places
end Erdos89.Scale

end

noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace Erdos89.Scale
open Motion Real

variable {P S : Finset ℂ} {K : Subfield ℂ} {q C : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.family_with_lift (h : Large P.card q C) (hp : ratio P ≤ 1) (hC : SparseCount C)
    (f : Lift P K) (ho : Over P K) (A : Finset (K →+* ℂ)) (ha : Cap A.card q)
    (he : ∀ E ∈ conflicts A, ¬Over P E) :
    ∃ (a : A → Coordinate P) (S : Finset ℂ) (G : Motion → Prop),
      (∀ i : A, (a i).slope = multiplier i.val) ∧
      (∀ i : A, ∃ r : ℝ, 0 < r ∧ ∃ c : ℂ, ∀ x, (a i).val x = (i.val (f.val x)-c)/r) ∧
      Family P q a S G ∧
      ((P \ S).card:ℝ) ≤ exp (-5*q)*P.card ∧
      Supply S G (exp (-16*q)*P.card^2) (exp (24*q)*P.card^3) := by
  choose a T hb using fun i : A => h.normalize hp hC (f.coordinate i.val)
  have hs (i : A) : (a i).slope = multiplier i.val := (hb i).2.1
  have hw : Cap (Fintype.card A) q := by simpa using ha
  obtain ⟨S,hS,ht,hl,hb'⟩ := h.common hw (fun i => (hb i).1)
  let G₀ := fun g => Middle P (middle q) g ∧ separates A g.u
  have hg : Supply S G₀ _ _ := (h.separation hp hC ho A ha he).mono hS (fun _ hg => hg)
    le_rfl le_rfl
  let G := fun g => G₀ g ∧ ∀ i, Band q ((a i).slope g)
  refine ⟨a,S,G,hs,fun i => (hb i).2.2,⟨hS,fun i _ hx => (hb i).1.bounded _ (ht i hx),?_,?_,
    fun _ hh => hh.1.1,?_,fun _ hh => hh.2⟩,hl,?_⟩
  · intro i y hy c
    exact lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (ht i))))
      ((hb i).1.disk y hy c)
  · exact fun i y hy => ((hb i).1.slopes y hy).mono (ht i) le_rfl
  · intro g hh i j hij
    simp only [hs] at hij
    exact Subtype.ext (multiplier_inj hh.1.2 i.property j.property hij)
  apply (hg.inter hb').mono Subset.rfl (fun _ hh => hh) _ (by simp)
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  rw [max_self];linarith [h.size]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Regime.simultaneous_lift (h : Regime P q C)
    (A : Finset (coord P (middle q) →+* ℂ)) (hd : Size q A) :
    ∃ (f : Lift P (coord P (middle q))) (a : A → Coordinate P) (S : Finset ℂ) (G : Motion → Prop),
      Simultaneous P q A a S G ∧
      (∀ i : A, ∃ r : ℝ, 0 < r ∧ ∃ c : ℂ, ∀ x, (a i).val x = (i.val (f.val x)-c)/r) := by
  have hh : Cap A.card q := by
    unfold Size at hd
    rw [Fintype.card_coe] at hd
    exact hd.mono (by linarith [h.ge])
  have he (E) (hE : E ∈ conflicts A) : ¬Over P E := by
    obtain ⟨⟨σ,τ⟩,hm,rfl⟩ := mem_image.mp hE
    exact not_over_equalizer σ τ (mem_offDiag.mp hm).2.2
  obtain ⟨f⟩ := lift_of_over h.over
  obtain ⟨a,S,G,hm,hv,hf,hl,hs⟩ := h.family_with_lift h.ratio_le h.incidences f h.over A hh he
  obtain ⟨U,_,hu,H,_,ht⟩ := h.flag hd hf hl hs univ
  rw [card_univ,Fintype.card_coe] at ht
  exact ⟨f,a,U,H,⟨hm,hd,hu.trans (mul_le_mul_of_nonneg_right
    (h.point_loss hd univ) (Nat.cast_nonneg _)),ht⟩,hv⟩

namespace Places

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Kind (G : Motion → Prop) (δ : ℝ) (σ : K →+* ℂ) (j : Fin 4) : Prop :=
  (j = 0 ∧ post σ = σ) ∨
  (j = 1 ∧ post σ ≠ σ ∧ ∀ g, G g → |‖multiplier σ g‖ - 1| ≤ δ) ∨
  (j = 2 ∧ post σ ≠ σ ∧ (∃ g, G g ∧ δ < |‖multiplier σ g‖ - 1|) ∧
    ∀ g, G g → |(multiplier σ g).im| ≤ δ) ∨
  (j = 3 ∧ post σ ≠ σ ∧ (∃ g, G g ∧ δ < |‖multiplier σ g‖ - 1|) ∧
    ∃ g, G g ∧ δ < |(multiplier σ g).im|)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem kind_exists (G : Motion → Prop) (δ : ℝ) (σ : K →+* ℂ) :
    ∃ j, Kind G δ σ j := by
  by_cases he : post σ = σ
  · exact ⟨0,Or.inl ⟨rfl,he⟩⟩
  by_cases hc : ∀ g, G g → |‖multiplier σ g‖ - 1| ≤ δ
  · exact ⟨1,Or.inr (Or.inl ⟨rfl,he,hc⟩)⟩
  push Not at hc
  by_cases hr : ∀ g, G g → |(multiplier σ g).im| ≤ δ
  · exact ⟨2,Or.inr (Or.inr (Or.inl ⟨rfl,he,hc,hr⟩))⟩
  push Not at hr
  exact ⟨3,Or.inr (Or.inr (Or.inr ⟨rfl,he,hc,hr⟩))⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def count (n : ℕ) := ⌈W n ^ 2⌉₊

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem count_bounds {n : ℕ} (h : Large n q C) :
    1 ≤ count n ∧ (count n:ℝ) ≤ 2*W n ^ 2 ∧ 32*W n ^ 2 ≤ W n ^ 10 := by
  have hw : 100 ≤ W n := by rw [W,h.log,Real.log_exp];linarith [h.size]
  have h₂ : 1 ≤ W n ^ 2 := one_le_pow₀ (by linarith)
  refine ⟨Nat.ceil_pos.mpr (by linarith),?_,?_⟩
  · unfold count
    linarith [Nat.ceil_lt_add_one (sq_nonneg (W n))]
  rw [show (10:ℕ) = 8+2 by rfl,pow_add]
  exact mul_le_mul_of_nonneg_right ((show (32:ℝ) ≤ 100^8 by norm_num).trans
    (pow_le_pow_left₀ (by norm_num) hw _)) (sq_nonneg _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem union_bound (hK : Stable K) (V : Finset (K →+* ℂ)) :
    (V.biUnion (orbit hK)).card ≤ 4*V.card := by
  apply card_biUnion_le.trans
  simpa [mul_comm] using sum_le_sum (s:=V) (fun σ _ => card_le hK σ)

structure Chosen (P : Finset ℂ) (q δ : ℝ) (hK : Stable K)
    (U A : Finset (K →+* ℂ)) (j : Fin 4) (f : Lift P K) (a : A → Coordinate P)
    (S : Finset ℂ) (G : Motion → Prop) : Prop where
  number : U.card = count P.card
  separate : (U : Set _).PairwiseDisjoint (orbit hK)
  included : ∀ σ ∈ U, orbit hK σ ⊆ A
  free : ∀ σ : K →+* ℂ, pre hK σ ≠ σ
  same : ∀ σ ∈ U, Kind G δ σ j
  sim : Simultaneous P q A a S G
  affine : ∀ i : A, ∃ r : ℝ, 0 < r ∧ ∃ c : ℂ, ∀ x, (a i).val x = (i.val (f.val x)-c)/r

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem choose (h : Regime P q C) (hd : ¬FieldModel P (100 * W P.card ^ 2))
    (δ : ℝ) :
    ∃ (U A : Finset (coord P (middle q) →+* ℂ)) (j : Fin 4)
      (f : Lift P (coord P (middle q))) (a : A → Coordinate P)
      (S : Finset ℂ) (G : Motion → Prop),
      Chosen P q δ stable_coord U A j f a S G := by
  obtain ⟨S,hs⟩ := many_embeddings stable_coord h.over hd
  obtain ⟨h₁,h₂,h₃⟩ := count_bounds h.toLarge
  have hs' : 4*(4*count P.card) ≤ S.card := by
    have hr : (4:ℝ)*(4*count P.card) ≤ S.card := by
      rw [hs];push_cast
      linarith [Nat.lt_floor_add_one (100*W P.card ^ 2)]
    exact_mod_cast hr
  obtain ⟨V,_,hv,hv'⟩ := representatives stable_coord S hs'
  let A := V.biUnion (orbit stable_coord)
  have ha : Size q A := by
    apply h.dim
    rw [Fintype.card_coe]
    have ht : A.card ≤ 4*(4*count P.card) := hv ▸ union_bound stable_coord V
    have ht' : (A.card:ℝ) ≤ 4*(4*count P.card) := by exact_mod_cast ht
    linarith
  obtain ⟨f,a,T,G,sim,ha'⟩ := h.simultaneous_lift A ha
  choose color hc using kind_exists (K:=coord P (middle q)) G δ
  obtain ⟨j,_,hj⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s:=V) (f:=color) (fun _ _ => mem_univ _) univ_nonempty
    (n:=count P.card) (by simpa using hv.ge)
  obtain ⟨U,hU,he⟩ := exists_subset_card_eq hj
  have hu := hU.trans (filter_subset _ _)
  refine ⟨U,A,j,f,a,T,G,he,hv'.subset hu,?_,?_,?_,sim,ha'⟩
  · intro σ hσ τ hτ
    exact mem_biUnion.mpr ⟨σ,hu hσ,hτ⟩
  · intro σ he
    obtain ⟨x,_,y,_,hx⟩ := one_lt_card.mp (show 1 < S.card by omega)
    exact hx (uniqueness he x y)
  · intro σ hσ
    rw [← (mem_filter.mp (hU hσ)).2]
    exact hc σ

end Places
end Erdos89.Scale

end

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P S : Finset ℂ} {R : Finset Comparison} {q C v y : ℝ} {G : Motion → Prop}
    {ι : Type*} [Fintype ι] {a : ι → Coordinate P}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Supply.rich (hs : Supply S G (expense q P) v) (h : Regime P q C)
    (hv : Limit P q v) (hp : S ⊆ P) (hh : P.card ≤ 2*S.card) :
    ∃ R ⊆ all S, (∀ z ∈ R, G (ofPair z)) ∧ toll P < (R.card:ℝ) := by
  by_contra! hn
  have hd := h.cutoff_small hh
  apply (h.product hd hd).not_ge
  apply hs.small h hp hv h.limit_toll Subset.rfl
  intro R hr ht
  exact hn _ hr (fun z hz => (ht z hz).2.2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Simultaneous.limit {K : Subfield ℂ} {A : Finset (K →+* ℂ)} {a : A → Coordinate P}
    (ha : Simultaneous P q A a S G) (h : Large P.card q C) :
    Limit P q (totalCost P q A.card) := by
  have ht := h.total_cost ha.size univ
  rw [card_univ,Fintype.card_coe] at ht
  exact le_trans (le_add_of_nonneg_right (show 0 ≤ 3*toll P by unfold toll; positivity)) ht

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Simultaneous.rich {K : Subfield ℂ} {A : Finset (K →+* ℂ)} {a : A → Coordinate P}
    (ha : Simultaneous P q A a S G) (h : Regime P q C) :
    ∃ R ⊆ all S, (∀ z ∈ R, G (ofPair z)) ∧ toll P < (R.card:ℝ) := by
  have hp := ha.state.family.sub
  have := h.retained hp ha.loss
  exact ha.state.supply.rich h (ha.limit h.toLarge) hp (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.close_of_dist {u : ℂ} {g : Motion} {b : Coordinate P}
    (h : Large P.card q C) (hy : Range q y) (hu : exp (-y) ≤ ‖u‖)
    (he : ‖b.slope g - u‖ ≤ exp (-402*y)) : Close b u (precision y) g := by
  have hp := (exp_pos _).trans_le hu
  have hn := norm_pos_iff.mp hp
  have hr : 32*(precision y:ℝ) ≤ exp (400*y) := by
    linarith [h.round hy,Nat.cast_nonneg (α:=ℝ) (precision y)]
  unfold Close
  rw [div_sub_one hn, norm_div,← mul_div_assoc,div_le_iff₀ hp,one_mul]
  apply (mul_le_mul hr he (norm_nonneg _) (exp_pos _).le).trans
  rw [← Real.exp_add]
  apply le_trans _ hu
  rw [exp_le_exp]
  linarith [large_level h.size hy.1,h.size]

omit [Fintype ι] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Family.few (hf : Family P q a S G) (h : Large P.card q C) (hy : Range q y)
    (hr : R ⊆ all S) (hg : ∀ z ∈ R, G (ofPair z))
    (i : ι) (u : ℂ) (hu : exp (-y) ≤ ‖u‖)
    (he : ∀ z ∈ R, ‖(a i).slope (ofPair z) - u‖ ≤ exp (-402*y)) :
    (R.card:ℝ) ≤ exp (-100*y)*toll P := by
  have hw := motion_fibers hr (G:=R.image ofPair) (fun _ hz => mem_image_of_mem _ hz)
    (fun _ => S ×ˢ S) (fun _ => S ×ˢ S)
    (fun _ hz => (mem_matchesOf.mp (left_mem (hr hz))).1)
    (fun _ hz => (mem_matchesOf.mp (right_mem (hr hz))).1)
  simp_rw [pop_full,← sq] at hw
  apply hw.trans
  apply hf.slopes i y hy u (norm_pos_iff.mp ((exp_pos _).trans_le hu))
  rintro _ hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  exact ⟨hf.mid _ (hg _ hz), h.close_of_dist hy hu (he _ hz)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Family.avoid (hf : Family P q a S G) (h : Large P.card q C)
    (hd : Size q ι) (hy : Range q y)
    (hr : R ⊆ all S) (hg : ∀ z ∈ R, G (ofPair z))
    (hb : exp (-10*y)*toll P < (R.card:ℝ))
    (U : ι → Finset ℂ) (hu : ∀ i, ((U i).card:ℝ) ≤ exp y)
    (hn : ∀ i, ∀ u ∈ U i, exp (-y) ≤ ‖u‖) :
    ∃ z ∈ R, ∀ i, ∀ u ∈ U i, exp (-402*y) < ‖(a i).slope (ofPair z)-u‖ := by
  let B (i : ι) (u : ℂ) :=
    R.filter fun z => ‖(a i).slope (ofPair z)-u‖ ≤ exp (-402*y)
  have hc (i) : (((U i).biUnion (B i)).card:ℝ) ≤ exp y * (exp (-100*y)*toll P) := by
    apply (Nat.cast_le.mpr card_biUnion_le).trans
    rw [Nat.cast_sum]
    apply le_trans _ (mul_le_mul_of_nonneg_right (hu i) (by unfold toll; positivity))
    rw [← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro u huu
    exact hf.few h hy ((filter_subset _ _).trans hr) (fun _ hz => hg _ (mem_filter.mp hz).1)
      i u (hn _ _ huu) (fun _ hz => (mem_filter.mp hz).2)
  by_contra! hh
  have hs : R ⊆ univ.biUnion (fun i => (U i).biUnion (B i)) := by
    intro z hz
    obtain ⟨i,u,hu,he⟩ := hh _ hz
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr ⟨u,hu,mem_filter.mpr ⟨hz,he⟩⟩⟩
  apply hb.not_ge
  apply (Nat.cast_le.mpr (card_le_card hs)).trans
  apply (union_real _ hc).trans
  rw [← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by unfold toll; positivity)
  unfold Size at hd
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [large_level h.size hy.1,h.size]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Family.gaps (hf : Family P q a S G) (h : Large P.card q C)
    (hd : Size q ι) (hy : Range q y)
    (hr : R ⊆ all S) (hg : ∀ z ∈ R, G (ofPair z)) (hb : toll P < (R.card:ℝ)) :
    ∃ g, G g ∧ ∀ i, exp (-804*y) < ‖(a i).slope g ^ 2 - 1‖ := by
  have hy' := large_level h.size hy.1
  have ht : exp (-10*y)*toll P < (R.card:ℝ) :=
    lt_of_le_of_lt (mul_le_of_le_one_left (by unfold toll; positivity)
      (exp_le_one_iff.mpr (by linarith [h.size]))) hb
  let U := ({1,-1} : Finset ℂ)
  have hu : (U.card:ℝ) ≤ exp y := by
    have : U.card ≤ 2 := (card_insert_le ..).trans (by simp)
    apply (Nat.cast_le.mpr this).trans
    push_cast
    linarith [h.size,Real.add_one_le_exp y]
  have hn : ∀ u ∈ U, exp (-y) ≤ ‖u‖ := by
    have hw : exp (-y) ≤ 1 := exp_le_one_iff.mpr (by linarith [h.size])
    intro u hm
    simp only [U,mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl <;> simpa using hw
  obtain ⟨z,hz,he⟩ := hf.avoid h hd hy hr hg ht (fun _ => U) (fun _ => hu) (fun _ => hn)
  refine ⟨ofPair z,hg _ hz,fun i => ?_⟩
  have h₁ := he i 1 (by simp [U])
  have h₂ := he i (-1) (by simp [U])
  rw [sub_neg_eq_add] at h₂
  rw [show -804*y = -402*y + -402*y by ring,Real.exp_add,
    show (a i).slope (ofPair z)^2-1 =
      ((a i).slope (ofPair z)-1)*((a i).slope (ofPair z)+1) by ring, norm_mul]
  exact (mul_lt_mul_of_pos_right h₁ (exp_pos _)).trans
    (mul_lt_mul_of_pos_left h₂ ((exp_pos _).trans h₁))

end Erdos89.Scale

end

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P S : Finset ℂ} {R : Finset Comparison} {q C v y t : ℝ} {G : Motion → Prop}
    {ι : Type*} [Fintype ι] {a : ι → Coordinate P}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def bins (a : ι → Coordinate P) (t : ℝ) (z : Comparison) (i : ι × Bool) :=
  Axes.plane.cell ((exp (2*t):ℂ) * (a i.1).slope (ofPair z)) i.2

omit [Fintype ι] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem bins_near {z z' : Comparison} (ht : 1 ≤ t) (hb : bins a t z = bins a t z') (i : ι) :
    ‖(a i).slope (ofPair z)-(a i).slope (ofPair z')‖ ≤ exp (-t) := by
  have he := Axes.plane.near (x:= (exp (2*t):ℂ) * (a i).slope (ofPair z))
    (y:=(exp (2*t):ℂ) * (a i).slope (ofPair z')) (funext fun b => congrFun hb (i,b))
  rw [← mul_sub,norm_mul,Complex.norm_real,norm_of_nonneg (exp_pos _).le] at he
  apply le_of_mul_le_mul_left _ (exp_pos (2*t))
  rw [← Real.exp_add,show 2*t + -t = t by ring]
  exact he.trans (by linarith [Real.add_one_le_exp t])

omit [Fintype ι] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Family.bin_scale (hf : Family P q a S G) (h : Large P.card q C)
    (ht : level q 1 ≤ t) {z : Comparison} (hg : G (ofPair z)) (i : ι) :
    ‖(exp (2*t):ℂ) * (a i).slope (ofPair z)‖ ≤ exp (3*t) := by
  rw [norm_mul,Complex.norm_real,norm_of_nonneg (exp_pos _).le]
  have hm : Cap ‖(a i).slope (ofPair z)‖ (level q 1) :=
    ⟨norm_nonneg _,((hf.band _ hg i).relax h).1⟩
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Family.bins_card (hf : Family P q a S G) (h : Large P.card q C)
    (hd : Size q ι) (ht : level q 1 ≤ t) (hy : 10*level q 1*t ≤ y)
    (hg : ∀ z ∈ R, G (ofPair z)) : ((R.image (bins a t)).card:ℝ) ≤ exp y := by
  let m := ⌈exp (4*t)⌉₊
  have ht' : 1000 ≤ t := by
    linarith [h.size,h.level_ge (le_refl (1:ℝ))]
  have hb : exp (3*t) + exp (3*t) + 1 ≤ m := by
    apply le_trans _ (Nat.le_ceil _)
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    rw [max_self,max_eq_left (by linarith : 0 ≤ 3*t+1)]
    linarith
  apply (grid_card (m:=m) ?_).trans
  · have hc : Cap (m:ℝ) (4*t+1) := (Cap.unit _).ceil (by linarith)
    have he : 2*(m:ℝ)+1 ≤ exp (5*t) := by
      ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
      rw [max_eq_left (by linarith : 0 ≤ 100 + (4*t+1))]
      linarith
    unfold gridCount
    apply (pow_le_pow_left₀ (by positivity) he _).trans
    rw [← Real.exp_nat_mul,exp_le_exp,Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,
      Nat.cast_ofNat]
    have hd' : (Fintype.card ι:ℝ) ≤ level q 1 := by simpa [level] using hd.le
    apply le_trans _ hy
    nlinarith [mul_le_mul_of_nonneg_right hd' (show 0 ≤ t by linarith)]
  intro x hx x' hx' i
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  obtain ⟨z',hz',rfl⟩ := mem_image.mp hx'
  exact (Axes.plane.gap _ _ i.2).trans
    ((add_le_add_left (norm_sub_le_of_le (hf.bin_scale h ht (hg _ hz) i.1)
      (hf.bin_scale h ht (hg _ hz') i.1)) 1).trans hb)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem heavy_fiber {α β : Type*} [DecidableEq β] (f : α → β) {X : Finset α} {b K : ℝ}
    (hb : 0 ≤ b) (hc : ((X.image f).card:ℝ) ≤ K) (h : K*b < (X.card:ℝ)) :
    ∃ u, b < ((X.filter fun x => f x = u).card:ℝ) := by
  by_contra! hn
  apply h.not_ge
  apply le_trans _ (mul_le_mul_of_nonneg_right hc hb)
  conv_lhs => rw [card_eq_sum_card_fiberwise (f:=f) (t:=X.image f)
    (fun _ hx => mem_image_of_mem _ hx), Nat.cast_sum]
  rw [← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ (fun u _ => hn u)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Family.difference (hf : Family P q a S G) (h : Large P.card q C)
    (hd : Size q ι) (ht : level q 1 ≤ t) (hy : 10*level q 1*t ≤ y) (hy' : Range q y)
    (hr : R ⊆ all S) (hg : ∀ z ∈ R, G (ofPair z)) (hb : toll P < (R.card:ℝ)) :
    ∃ z ∈ R, ∃ z' ∈ R, ∀ i, exp (-402*y) < ‖(a i).slope (ofPair z')-(a i).slope (ofPair z)‖ ∧
      ‖(a i).slope (ofPair z')-(a i).slope (ofPair z)‖ ≤ exp (-t) := by
  have ht' : 1 ≤ t := by linarith [h.level_ge (le_refl (1:ℝ)),h.size]
  have hy₁ : level q 1 ≤ y := by nlinarith only [hy,ht',level_pos q 1]
  have hy₂ : 0 < y := (level_pos _ _).trans_le hy₁
  have he : exp y * (exp (-10*y)*toll P) < (R.card:ℝ) := by
    rw [← mul_assoc,← Real.exp_add]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (by unfold toll; positivity)
      (exp_le_one_iff.mpr (by linarith))) hb
  obtain ⟨u,hu⟩ := heavy_fiber (X:=R) (b:=exp (-10*y)*toll P) (bins a t) (by unfold toll; positivity)
    (hf.bins_card h hd ht hy hg) he
  obtain ⟨z,hz⟩ := card_pos.mp (Nat.cast_pos.mp (lt_trans
    (show (0:ℝ) < exp (-10*y)*toll P by have := h.pos; unfold toll; positivity) hu))
  obtain ⟨hz,hz'⟩ := mem_filter.mp hz
  let U (i : ι) := ({(a i).slope (ofPair z)} : Finset ℂ)
  have hs (i) : ((U i).card:ℝ) ≤ exp y := by simpa [U] using Real.one_le_exp hy₂.le
  have hn (i) : ∀ w ∈ U i, exp (-y) ≤ ‖w‖ := by
    intro w hw
    obtain rfl := mem_singleton.mp hw
    apply le_of_mul_le_mul_right _ (exp_pos (level q 1))
    rw [← Real.exp_add]
    exact (exp_le_one_iff.mpr (by linarith)).trans ((hf.band _ (hg z hz) i).relax h).2
  obtain ⟨z',hz₁,hw⟩ := hf.avoid h hd hy' ((filter_subset (fun z => bins a t z = u) R).trans hr)
    (fun _ hz => hg _ (mem_filter.mp hz).1) hu U hs hn
  obtain ⟨hz₁,hz₂⟩ := mem_filter.mp hz₁
  exact ⟨z,hz,z',hz₁,fun i =>
    ⟨hw i _ (mem_singleton_self _),bins_near (a:=a) (z:=z') (z':=z) ht' (hz₂.trans hz'.symm) i⟩⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Simultaneous.difference {K : Subfield ℂ} {A : Finset (K →+* ℂ)} {a : A → Coordinate P}
    (ha : Simultaneous P q A a S G) (h : Regime P q C) :
    ∃ g g', G g ∧ G g' ∧ ∀ i : A,
      exp (-level q 94) < ‖multiplier i.val g'-multiplier i.val g‖ ∧
      ‖multiplier i.val g'-multiplier i.val g‖ ≤ exp (-level q 90) := by
  have he : 10*level q 1*level q 90 ≤ level q 93 := by
    rw [mul_assoc,← level_add]
    linarith [h.step (show (1:ℝ)+90+1 ≤ 93 by norm_num),level_pos q (1+90)]
  obtain ⟨R,hr,hg,hb⟩ := ha.rich h
  obtain ⟨z,hz,z',hz',hu⟩ := ha.state.family.difference h.toLarge ha.size
    (h.level_mono (by norm_num)) he (h.level_range (by norm_num) (by norm_num)) hr hg hb
  refine ⟨_,_,hg z hz,hg z' hz',fun i => ?_⟩
  have hi := hu i
  rw [ha.mul] at hi
  exact ⟨lt_of_le_of_lt (exp_le_exp.mpr (by
    linarith [h.step (show (93:ℝ)+1 ≤ 94 by norm_num),level_pos q 93])) hi.1,hi.2⟩

end Erdos89.Scale

end
end
