import Mathlib
import Conjectures.Erdos.P89.Support

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- FieldProjection -/
section
noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace Erdos89

set_option maxHeartbeats 2000000 in
def Stable (E : Subfield ℂ) : Prop := ∀ z ∈ E, conj z ∈ E

set_option maxHeartbeats 2000000 in
def Over (P : Finset ℂ) (E : Subfield ℂ) : Prop :=
  ∃ u v : ℂ, u ≠ 0 ∧ ∀ x ∈ P, u * x + v ∈ E

namespace Beck

variable {E : Subfield ℂ} {P : Finset ℂ} {x y : ℂ}

set_option maxHeartbeats 2000000 in
def parallel (E : Subfield ℂ) (x y : ℂ) : Submodule E (ℂ →ₗ[E] ℂ) :=
  { add_mem' := by
      intro f g hf hg
      change f x * y = f y * x at hf
      change g x * y = g y * x at hg
      simp only [Set.mem_ofPred_eq,LinearMap.add_apply,add_mul,hf,hg]
    carrier := {f | f x * y = f y * x}
    zero_mem' := by simp
    smul_mem' := by
      intro c f hf
      change f x * y = f y * x at hf
      change (c • f x) * y = (c • f y) * x
      rw [smul_mul_assoc,smul_mul_assoc,hf] }

set_option maxHeartbeats 2000000 in
theorem parallel_proper (h : x/y ∉ E) : parallel E x y ≠ ⊤ := by
  have hy : y ≠ 0 := fun he => h (by rw [he,div_zero]; exact E.zero_mem)
  have hx : x ∉ Submodule.span E ({y} : Set ℂ) := by
    intro hm
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hm
    apply h
    rw [← hc,Subfield.smul_def,smul_eq_mul,mul_div_cancel_right₀ _ hy]
    exact c.property
  obtain ⟨f,hf,hker⟩ := Submodule.exists_le_ker_of_notMem hx
  have hfy : f y = 0 := hker (Submodule.subset_span (Set.mem_singleton _))
  let g := (Algebra.linearMap E ℂ).comp f
  intro he
  have hh : g ∈ parallel E x y := by rw [he]; exact Submodule.mem_top
  change (f x : ℂ) * y = (f y : ℂ) * x at hh
  rw [hfy,Subfield.coe_zero,zero_mul] at hh
  exact hf (Subtype.ext ((mul_eq_zero.mp hh).resolve_right hy))

set_option maxHeartbeats 2000000 in
theorem project (E : Subfield ℂ) (S : Finset ℂ) :
    ∃ f : ℂ →ₗ[E] ℂ, ∀ x ∈ S, ∀ y ∈ S, f x * y = f y * x → x/y ∈ E := by
  let T := (S ×ˢ S).filter (fun p => p.1/p.2 ∉ E)
  let W (p : T) := parallel E p.val.1 p.val.2
  obtain ⟨f,hf⟩ := Submodule.exists_forall_notMem_of_forall_ne_top W
    (fun p => parallel_proper (mem_filter.mp p.property).2)
  refine ⟨f,?_⟩
  intro x hx y hy he
  by_contra h
  exact hf ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,h⟩⟩ he

set_option maxHeartbeats 2000000 in
theorem parallel_of_ratio {f : ℂ →ₗ[E] ℂ} (hy : y ≠ 0) (h : x/y ∈ E) :
    f x * y = f y * x := by
  let c : E := ⟨x/y,h⟩
  have he : x = c • y := (div_mul_cancel₀ _ hy).symm
  rw [he,map_smul,Subfield.smul_def,Subfield.smul_def,smul_eq_mul,smul_eq_mul]
  ring

set_option maxHeartbeats 2000000 in
def Faithful (P : Finset ℂ) (f : ℂ →ₗ[E] ℂ) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, ∀ d ∈ P,
    f (a-b)*(c-d) = f (c-d)*(a-b) → (a-b)/(c-d) ∈ E

set_option maxHeartbeats 2000000 in
theorem projection (P : Finset ℂ) (E : Subfield ℂ) : ∃ f : ℂ →ₗ[E] ℂ, Faithful P f := by
  obtain ⟨f,hf⟩ := project E ((P ×ˢ P).image fun a => a.1 - a.2)
  exact ⟨f,fun a ha b hb c hc d hd => hf _ (mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩)
    _ (mem_image.mpr ⟨(c,d),mem_product.mpr ⟨hc,hd⟩,rfl⟩)⟩

set_option maxHeartbeats 2000000 in
theorem Faithful.line {f : ℂ →ₗ[E] ℂ} (hf : Faithful P f) {g : Motion} {z : ℂ}
    (hx : x ∈ sectionOf P f g) (hy : y ∈ sectionOf P f g) (hz : z ∈ sectionOf P f g) :
    (z-x)/(y-x) ∈ E := by
  obtain ⟨hx,hx'⟩ := mem_section.mp hx
  obtain ⟨hy,hy'⟩ := mem_section.mp hy
  obtain ⟨hz,hz'⟩ := mem_section.mp hz
  apply hf z hz x hx y hy x hx
  rw [map_sub,map_sub,← hz',← hx',← hy']
  unfold Motion.act
  ring

end Beck
end Erdos89
end
end


/- FieldLines -/
section
noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace Erdos89.Beck

variable {P : Finset ℂ} {E : Subfield ℂ} {f : ℂ →ₗ[E] ℂ} {g : Motion}

set_option maxHeartbeats 2000000 in
theorem norm_bisector {z w : ℂ} (h : ‖z‖ = ‖z-w‖) :
    z * conj w + conj z * w = w * conj w := by
  have he : z * conj z = (z-w)*conj (z-w) := by
    simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq,h]
  rw [map_sub] at he
  linear_combination he

set_option maxHeartbeats 2000000 in
theorem center_mem (he : Stable E) {z w : ℂ} (hw : w ∈ E) (hw' : w ≠ 0) (hw'' : w ≠ 1)
    (h₁ : ‖z‖ = ‖z-1‖) (h₂ : ‖z‖ = ‖z-w‖) : z ∈ E := by
  have h := norm_bisector h₁
  rw [map_one,mul_one,mul_one,mul_one] at h
  have h' := norm_bisector h₂
  have hmul : z * (conj w - w) = w * (conj w-1) := by
    linear_combination h' - w*h
  have hn : conj w - w ≠ 0 := by
    intro he
    rw [he,mul_zero] at hmul
    have h1 := sub_eq_zero.mp ((mul_eq_zero.mp hmul.symm).resolve_left hw')
    exact hw'' ((sub_eq_zero.mp he).symm.trans h1)
  have hcw := he w hw
  rw [← (div_eq_iff hn).mpr hmul.symm]
  exact E.div_mem (E.mul_mem hw (E.sub_mem hcw E.one_mem)) (E.sub_mem hcw hw)

set_option maxHeartbeats 2000000 in
theorem center_ratio (he : Stable E) {a b c z : ℂ} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (hw : (c-a)/(b-a) ∈ E)
    (h₁ : dist z a = dist z b) (h₂ : dist z a = dist z c) : (z-a)/(b-a) ∈ E := by
  have hn := sub_ne_zero.mpr hab.symm
  apply center_mem he hw (div_ne_zero (sub_ne_zero.mpr hac.symm) hn)
  · intro h
    exact hbc (sub_left_injective ((div_eq_one_iff_eq hn).mp h).symm)
  · rw [div_sub_one hn,sub_sub_sub_cancel_right,norm_div,norm_div,← dist_eq_norm,
      ← dist_eq_norm,h₁,dist_eq_norm z b]
  · rw [← sub_div,sub_sub_sub_cancel_right,norm_div,norm_div,← dist_eq_norm,
      ← dist_eq_norm,h₂,dist_eq_norm z c]

set_option maxHeartbeats 2000000 in
theorem on_graph {a b c : ℂ} (ha : g.act a = f a) (hb : g.act b = f b)
    (hab : a ≠ b) (hc : (c-a)/(b-a) ∈ E) : g.act c = f c := by
  have hh := parallel_of_ratio (f:=f) (sub_ne_zero.mpr hab.symm) hc
  rw [map_sub,map_sub,← ha,← hb] at hh
  apply mul_right_cancel₀ (sub_ne_zero.mpr hab.symm)
  unfold Motion.act at hh ⊢
  linear_combination -hh

set_option maxHeartbeats 2000000 in
theorem section_cap (hP : 2 ≤ P.card) (hf : Faithful P f) (he : Stable E) (hp : ¬Over P E) (g : Motion) :
    (sectionOf P f g).card ≤ 2*distinctDistances P := by
  by_contra! hh
  have hlarge : 1 < (sectionOf P f g).card := by
    have hD := distinctDistances_pos hP
    omega
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hlarge
  have hba := sub_ne_zero.mpr hab.symm
  apply hp
  refine ⟨(b-a)⁻¹,-((b-a)⁻¹*a),inv_ne_zero hba,?_⟩
  intro z hz
  rw [← sub_eq_add_neg,← mul_sub,inv_mul_eq_div]
  apply hf.line ha hb
  by_contra h
  have hd : ∀ x ∈ sectionOf P f g, dist z x ∈ distanceSet P := by
    intro x hx
    exact mem_distanceSet.mpr ⟨z,hz,x,(mem_section.mp hx).1,fun heq => h (heq.symm ▸ hx),rfl⟩
  have hct : (sectionOf P f g).card ≤ 2 * (distanceSet P).card := by
    apply card_le_mul_card_image_of_maps_to hd
    intro d _
    by_contra! hm
    obtain ⟨x,hx,y,hy,w,hw,hxy,hxw,hyw⟩ := two_lt_card.mp hm
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    obtain ⟨hw,hw'⟩ := mem_filter.mp hw
    have hz' := center_ratio he hxy hxw hyw (hf.line hx hy hw)
      (hx'.trans hy'.symm) (hx'.trans hw'.symm)
    exact h (mem_section.mpr ⟨hz,on_graph (mem_section.mp hx).2 (mem_section.mp hy).2 hxy hz'⟩)
  exact hh.not_ge hct

set_option maxHeartbeats 2000000 in
theorem join_parallel {p q : Segment} (hp : vec p ≠ 0) (hq : vec q ≠ 0)
    (h : vec q / vec p ∈ E) :
    (join f q).u = f (vec p) / vec p := by
  change (f q.2-f q.1) / vec q = _
  rw [← map_sub,div_eq_div_iff hq hp]
  exact parallel_of_ratio hp h

set_option maxHeartbeats 2000000 in
def thin (P : Finset ℂ) (f : ℂ → ℂ) (t : ℕ) :=
  P.offDiag.filter fun p => (sectionOf P f (join f p)).card < 8*t

set_option maxHeartbeats 2000000 in
theorem thin_comparisons {t : ℕ} {S : Finset Comparison} (hs : S ⊆ Motion.all P)
    (hf : ∀ z ∈ S, z.2 ∈ thin P f t) (he : ∀ z ∈ S, (Motion.ofPair z).u ∈ E) :
    S.card ≤ 8*t*P.card^3 := by
  have hh (z : Comparison) (hz : z ∈ S) :
      (z.1,z.2.1) ∈ (P ×ˢ P) ×ˢ P := by
    obtain ⟨hx,hy,-⟩ := mem_comparisons.mp (hs hz)
    exact mem_product.mpr ⟨mem_product.mpr ⟨(mem_offDiag.mp hx).1,(mem_offDiag.mp hx).2.1⟩,
      (mem_offDiag.mp hy).1⟩
  have hu (z : Comparison) (hz : z ∈ S) :
      (join f z.2).u = f (vec z.1) / vec z.1 :=
    join_parallel (vec_ne_zero (mem_comparisons.mp (hs hz)).1)
      (vec_ne_zero (mem_comparisons.mp (hs hz)).2.1) (he z hz)
  rw [show P.card^3 = ((P ×ˢ P) ×ˢ P).card by rw [card_product,card_product]; ring]
  apply card_le_mul_card_image_of_maps_to (f:=fun z : Comparison => (z.1,z.2.1)) hh
  intro p _
  let U := S.filter fun z => (z.1,z.2.1) = p
  obtain h|⟨a,ha⟩ := U.eq_empty_or_nonempty
  · change U.card ≤ _
    simp [h]
  obtain ⟨ha',hp⟩ := mem_filter.mp ha
  apply le_trans _ (mem_filter.mp (hf a ha')).2.le
  apply card_le_card_of_injOn (fun z : Comparison => z.2.2)
  · intro z hz
    obtain ⟨hz',he'⟩ := mem_filter.mp hz
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj (he'.trans hp.symm)
    have hj : join f z.2 = join f a.2 := by
      have heq : (join f z.2).u = (join f a.2).u := by rw [hu _ hz',hu _ ha',h₁]
      have hval (w : Segment) : (join f w).v = f w.1 - (join f w).u * w.1 := rfl
      have hv : (join f z.2).v = (join f a.2).v := by rw [hval,hval,heq,h₂]
      exact (show ∀ b c : Motion, b.u = c.u → b.v = c.v → b = c from
        by rintro ⟨_,_⟩ ⟨_,_⟩ h₁ h₂; exact (Motion.mk.injEq _ _ _ _).mpr ⟨h₁,h₂⟩) _ _ heq hv
    rw [← hj]
    exact (mem_offDiag.mp (join_hits (mem_comparisons.mp (hs hz')).2.1 f)).2.1
  · intro z hz w hw hzw
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj ((mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm)
    exact Prod.ext h₁ (Prod.ext h₂ hzw)

set_option maxHeartbeats 2000000 in
theorem field_exclusions (hP : 2 ≤ P.card) (he : Stable E) (hp : ¬Over P E)
    {t : ℕ} (ht : 0 < t) :
    ∃ T ⊆ P.offDiag,
      (P.offDiag.card:ℝ) ≤ T.card + (192 * P.card^2 / t +
        2*(distinctDistances P:ℝ)*(P.card*t)) ∧
      ∀ S ⊆ Motion.all P, (∀ z ∈ S, z.2 ∈ T) → (∀ z ∈ S, (Motion.ofPair z).u ∈ E) →
        S.card ≤ 8*t*P.card^3 := by
  obtain ⟨f,hf⟩ := projection P E
  refine ⟨thin P f t,filter_subset ..,?_,fun _ hs hh he => thin_comparisons hs hh he⟩
  have h := rich_pairs (P:=P) (card_pos.mp (by omega)) ht (section_cap hP hf he hp)
  push_cast at h
  apply le_trans _ (add_le_add le_rfl h)
  unfold thin
  exact_mod_cast (show P.offDiag.card ≤ _ from
    (by simpa only [not_lt] using
      (card_filter_add_card_filter_not (s:=P.offDiag) (fun p =>
        (sectionOf P f (join f p)).card < 8*t)).symm.le))

end Erdos89.Beck
end
end


/- Generation -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Motion

open Filter
variable {P : Finset ℂ} {C H : ℝ}

set_option maxHeartbeats 2000000 in
theorem simultaneously (hP : 2 ≤ P.card)
    (S : Finset (Subfield ℂ)) (he : ∀ E ∈ S, Stable E ∧ ¬Over P E)
    {t : ℕ} (ht : 0 < t) :
    ∃ T ⊆ P.offDiag,
      (P.offDiag.card : ℝ) ≤ T.card + S.card *
        (192 * (P.card : ℝ)^2 / t + 2 * (distinctDistances P : ℝ) * (P.card * (t : ℝ))) ∧
      ∀ R ⊆ all P, (∀ z ∈ R, z.2 ∈ T) →
        (∀ z ∈ R, ∃ E ∈ S, (ofPair z).u ∈ E) →
        R.card ≤ S.card * (8 * t * P.card^3) := by
  choose! A hA hB hR using fun E h =>
    Beck.field_exclusions hP (he E h).1 (he E h).2 ht
  let B := fun E => P.offDiag \ A E
  refine ⟨P.offDiag \ S.biUnion B,sdiff_subset,?_,?_⟩
  · apply le_trans (b := ((P.offDiag \ S.biUnion B).card : ℝ) + (S.biUnion B).card)
    · exact_mod_cast card_le_card_sdiff_add_card
    apply add_le_add_right
    apply le_trans (Nat.cast_le.mpr card_biUnion_le)
    rw [Nat.cast_sum, ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro E h
    dsimp [B]
    rw [card_sdiff_of_subset (hA E h), Nat.cast_sub (card_le_card (hA E h))]
    linarith [hB E h]
  · intro R hr ht' er
    let F := fun E : Subfield ℂ => R.filter fun z => (ofPair z).u ∈ E
    apply le_trans (b := (S.biUnion F).card)
    · apply card_le_card
      intro z hz
      obtain ⟨E,h,hz'⟩ := er z hz
      exact mem_biUnion.mpr ⟨E,h,mem_filter.mpr ⟨hz,hz'⟩⟩
    apply card_biUnion_le_card_mul
    intro E h
    refine hR E h _ ((filter_subset _ _).trans hr) ?_ (fun _ hz => (mem_filter.mp hz).2)
    intro z hz
    obtain ⟨hz',hne⟩ := mem_sdiff.mp (ht' z (mem_filter.mp hz).1)
    by_contra hy
    exact hne (mem_biUnion.mpr ⟨E,h,mem_sdiff.mpr ⟨hz',hy⟩⟩)

set_option maxHeartbeats 2000000 in
private theorem retained {m n d f a : ℝ}
    (hm : 0 ≤ m) (hn : 4 ≤ n) (hf : 1048576 * (m+1)^2 ≤ f) (hd : d * f ≤ n)
    (h : n*n-n ≤ a + m * (192*n^2/(2048*(m+1)) + 2*d*(n*(2048*(m+1))))) :
    n^2/2 ≤ a := by
  have hn' : 0 ≤ n := by linarith
  have hb : 0 < m+1 := by positivity
  have h₁ : m * (192*n^2/(2048*(m+1))) ≤ n^2/8 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hm (sq_nonneg n)]
  have h₂ : m * (2*d*(n*(2048*(m+1)))) ≤ n^2/8 := by
    by_cases hh : 0 ≤ d
    · have hh' : 32768*m*(m+1) ≤ f := by
        nlinarith [sq_nonneg m]
      have hh'' := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hh' hh).trans hd) hn'
      linarith
    · have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ m * (2*(n*(2048*(m+1)))) by positivity)
        (le_of_not_ge hh)
      nlinarith
  nlinarith

set_option maxHeartbeats 2000000 in
theorem comparison_lower (hn : 4 ≤ P.card) (hp : ratio P ≤ 1)
    {T : Finset Segment} (ht : T ⊆ P.offDiag) (hc : (P.card:ℝ)^2/2 ≤ T.card) :
    (P.card:ℝ)^3 * Real.sqrt (L P.card) / 4 ≤ (comparisons T lengthOf).card := by
  have hn' : (0:ℝ) < P.card := by exact_mod_cast (by omega : 0 < P.card)
  have h := comparisons_cs (S := T) (f := lengthOf) (B := distanceSet P)
    fun p h => mem_image_of_mem (fun p => dist p.1 p.2) (ht h)
  have hd := (ratio_le_iff (by omega : 1 ≤ P.card) 1).mp hp
  have hf := Real.sqrt_pos.2 (L_pos (by omega : 1 ≤ P.card))
  have hb : (P.card:ℝ)^4/4 ≤ (P.card:ℝ) / Real.sqrt (L P.card) * (comparisons T lengthOf).card := by
    apply le_trans (b := (T.card : ℝ)^2)
    · nlinarith [pow_le_pow_left₀ (by positivity) hc 2]
    apply le_trans (b := (distinctDistances P : ℝ) * (comparisons T lengthOf).card)
    · unfold distinctDistances
      exact_mod_cast h
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    simpa using hd
  rw [div_mul_eq_mul_div, le_div_iff₀ hf] at hb
  apply le_of_mul_le_mul_left _ hn'
  linarith

set_option maxHeartbeats 2000000 in
def avoiding (P : Finset ℂ) (H : ℝ) (S : Finset (Subfield ℂ)) : Finset Comparison :=
  (all P).filter fun z => Middle P H (ofPair z) ∧ ∀ E ∈ S, (ofPair z).u ∉ E

set_option maxHeartbeats 800000 in
set_option maxHeartbeats 2000000 in
theorem many_avoiding (hn : 4 ≤ P.card) (hp : ratio P ≤ 1)
    (hC : SparseCount C) (hc : 0 ≤ C) (hH : 2 ≤ H)
    (hh : 1024 * C * Real.log H ≤ Real.sqrt (L P.card))
    (S : Finset (Subfield ℂ)) (he : ∀ E ∈ S, Stable E ∧ ¬Over P E)
    (hf : 1048576 * ((S.card:ℝ)+1)^2 ≤ Real.sqrt (L P.card)) :
    (P.card:ℝ)^3 * Real.sqrt (L P.card) / 8 ≤ (avoiding P H S).card := by
  let t := 2048 * (S.card + 1)
  obtain ⟨T,ht,hb,hr⟩ := simultaneously (by omega : 2 ≤ P.card) S he
    (show 0 < t by unfold t; omega)
  have hn' : (0:ℝ) < P.card := by exact_mod_cast (by omega : 0 < P.card)
  have hp' := (div_le_iff₀ hn').mp hp
  rw [one_mul] at hp'
  have ht' : (P.card:ℝ)^2 / 2 ≤ T.card := by
    rw [offDiag_card, Nat.cast_sub (Nat.le_mul_of_pos_left _ (by omega))] at hb
    unfold t at hb
    push_cast at hb
    exact retained (Nat.cast_nonneg _) (by exact_mod_cast hn) hf hp' hb
  let A := comparisons T lengthOf
  let B := A.filter fun z => ¬ Middle P H (ofPair z)
  let D := A.filter fun z => ∃ E ∈ S, (ofPair z).u ∈ E
  have hs : A ⊆ all P := comparisons_mono ht _
  have hcov : A.card ≤ (avoiding P H S).card + B.card + D.card := by
    apply le_trans (b := ((avoiding P H S ∪ B) ∪ D).card)
    · apply card_le_card
      intro z hz
      by_cases h : Middle P H (ofPair z)
      · by_cases h' : ∃ E ∈ S, (ofPair z).u ∈ E
        · exact mem_union_right _ (mem_filter.mpr ⟨hz,h'⟩)
        push Not at h'
        exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hs hz,h,h'⟩))
      exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hz,h⟩))
    exact (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  have hB : (B.card:ℝ) ≤ 64 * C * (P.card:ℝ)^3 * Real.log H :=
    hC.outside hc hH ((filter_subset _ _).trans hs) (fun _ hz => (mem_filter.mp hz).2)
  have hD : D.card ≤ S.card * (8 * t * P.card^3) :=
    hr D ((filter_subset _ _).trans hs)
      (fun _ hz => (mem_comparisons.mp (mem_filter.mp hz).1).2.1)
      (fun _ hz => (mem_filter.mp hz).2)
  have hD' : (D.card:ℝ) ≤ S.card * (8 * (2048 * ((S.card : ℝ)+1)) * (P.card:ℝ)^3) := by
    unfold t at hD
    exact_mod_cast hD
  have hS : (S.card:ℝ) * (8 * (2048 * ((S.card : ℝ)+1))) * 16 ≤ Real.sqrt (L P.card) := by
    nlinarith [(Nat.cast_nonneg S.card : (0:ℝ) ≤ S.card)]
  have hl := (comparison_lower hn hp ht ht').trans (Nat.cast_le.mpr hcov)
  push_cast at hl
  have h0 : 0 ≤ (P.card:ℝ)^3 := by positivity
  linarith [mul_le_mul_of_nonneg_left hS h0, mul_le_mul_of_nonneg_left hh h0]

end Erdos89.Motion
end
end


/- CoordinateField -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Motion

open scoped ComplexConjugate

variable {P : Finset ℂ} {C H : ℝ} {E K : Subfield ℂ}

set_option maxHeartbeats 2000000 in
theorem stable_of_unit {S : Set ℂ} (hs : ∀ u ∈ S, ‖u‖ = 1) :
    Stable (Subfield.closure S) := by
  have h : Subfield.closure S ≤ (Subfield.closure S).comap (starRingEnd ℂ) := by
    apply Subfield.closure_le.mpr
    intro z hz
    rw [SetLike.mem_coe, Subfield.mem_comap, ← Complex.inv_eq_conj (hs z hz)]
    exact (Subfield.closure S).inv_mem (Subfield.subset_closure hz)
  exact fun _ hz => h hz

set_option maxHeartbeats 2000000 in
theorem multiplier_mem (h : Over P E) {z : Comparison} (hz : z ∈ all P) :
    (ofPair z).u ∈ E := by
  obtain ⟨u,v,hu,he⟩ := h
  have hv : ∀ p ∈ P.offDiag, u * vec p ∈ E := by
    intro p hp
    obtain ⟨hx,hy,_⟩ := mem_offDiag.mp hp
    simpa only [add_sub_add_right_eq_sub,vec,mul_sub] using E.sub_mem (he _ hy) (he _ hx)
  obtain ⟨hx,hy,_⟩ := mem_comparisons.mp hz
  change vec _ / vec _ ∈ E
  rw [← mul_div_mul_left _ _ hu]
  exact E.div_mem (hv _ hy) (hv _ hx)

set_option maxHeartbeats 2000000 in
def coord (P : Finset ℂ) (H : ℝ) :=
  Subfield.closure {u | ∃ z ∈ all P, Middle P H (ofPair z) ∧ (ofPair z).u = u}

set_option maxHeartbeats 2000000 in
theorem stable_coord : Stable (coord P H) := by
  apply stable_of_unit
  rintro u ⟨z,_,hz,rfl⟩
  exact hz.1

set_option maxHeartbeats 2000000 in
theorem coord_le (h : Over P E) : coord P H ≤ E := by
  apply Subfield.closure_le.mpr
  rintro u ⟨z,hz,_,rfl⟩
  exact multiplier_mem h hz

set_option maxHeartbeats 2000000 in
theorem over_coord (hn : 4 ≤ P.card) (hp : ratio P ≤ 1)
    (hC : SparseCount C) (hc : 0 ≤ C) (hH : 2 ≤ H)
    (hh : 1024 * C * Real.log H ≤ Real.sqrt (L P.card))
    (hf : 4194304 ≤ Real.sqrt (L P.card)) : Over P (coord P H) := by
  by_contra he
  have h := many_avoiding hn hp hC hc hH hh {coord P H}
    (by simpa using And.intro stable_coord he) (by norm_num; exact hf)
  have ha : 0 < (avoiding P H {coord P H}).card := by
    have hn' : (0:ℝ) < P.card := by exact_mod_cast (by omega : 0 < P.card)
    have hf' : 0 < Real.sqrt (L P.card) := by linarith
    exact Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) h)
  obtain ⟨z,hz⟩ := card_pos.mp ha
  obtain ⟨hz,hg,hf⟩ := mem_filter.mp hz
  exact hf _ (mem_singleton_self _) (Subfield.subset_closure ⟨z,hz,hg,rfl⟩)

set_option maxHeartbeats 2000000 in
def equalizer (σ τ : K →+* ℂ) :=
  Subfield.closure {u : ℂ | ‖u‖ = 1 ∧ u ∈ (σ.eqLocusField τ).map K.subtype}

set_option maxHeartbeats 2000000 in
theorem stable_equalizer (σ τ : K →+* ℂ) : Stable (equalizer σ τ) :=
  stable_of_unit (fun _ h => h.1)

set_option maxHeartbeats 2000000 in
theorem not_over_equalizer (σ τ : coord P H →+* ℂ) (h : σ ≠ τ) :
    ¬Over P (equalizer σ τ) := by
  intro he
  have hle : coord P H ≤ (σ.eqLocusField τ).map (coord P H).subtype :=
    (coord_le he).trans (Subfield.closure_le.mpr fun _ h => h.2)
  apply h
  ext x
  obtain ⟨y,hy,hyx⟩ := Subfield.mem_map.mp (hle x.property)
  have hxy : y = x := Subtype.ext hyx
  subst y
  exact hy

end Erdos89.Motion
end
end


/- EmbeddingCount -/
section
noncomputable section
open scoped Classical
open Cardinal

namespace Erdos89

set_option maxHeartbeats 2000000 in
theorem extend_to_complex {K L : Type} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] (f : K →+* ℂ) :
    ∃ g : L →+* ℂ, ∀ x, g (algebraMap K L x) = f x := by
  let : Algebra K ℂ := f.toAlgebra
  let g : L →ₐ[K] ℂ := IsAlgClosed.lift
  exact ⟨g.toRingHom,fun x => g.commutes x⟩

set_option maxHeartbeats 2000000 in
theorem permute_basis {F : Type} [Field F] [Algebra F ℂ] {ι : Type} {v : ι → ℂ} (h : IsTranscendenceBasis F v)
    (p : Equiv.Perm ι) : ∃ g : ℂ →+* ℂ, ∀ i, g (v i) = v (p i) := by
  let E := IntermediateField.adjoin F (Set.range v)
  let E' := IntermediateField.adjoin F (Set.range (v ∘ p))
  have hv := h.1
  have hw := hv.comp p p.injective
  let e : E ≃ₐ[F] E' := hv.aevalEquivField.symm.trans hw.aevalEquivField
  let f := (E'.val.comp e.toAlgHom).toRingHom
  let : Algebra.IsAlgebraic E ℂ := h.isAlgebraic_field
  obtain ⟨g,hg⟩ := extend_to_complex (L := ℂ) f
  refine ⟨g, fun i => ?_⟩
  let a := algebraMap (MvPolynomial ι F) (FractionRing (MvPolynomial ι F)) (MvPolynomial.X i)
  have hi := hg (hv.aevalEquivField a)
  change g (hv.aevalEquivField a : ℂ) =
    (hw.aevalEquivField (hv.aevalEquivField.symm (hv.aevalEquivField a)) : ℂ) at hi
  rw [AlgEquiv.symm_apply_apply] at hi
  simpa only [a, AlgebraicIndependent.aevalEquivField_algebraMap_apply_coe,
    MvPolynomial.aeval_X, Function.comp_apply] using hi

set_option maxHeartbeats 2000000 in
theorem infinite_embeddings_of_transcendental {K : Subfield ℂ} {x : K}
    (h : Transcendental ℚ x) : Infinite (K →+* ℂ) := by
  have h' : Transcendental ℚ (x:ℂ) := fun e =>
    h ((isAlgebraic_algHom_iff K.subtype.toRatAlgHom K.subtype.toRatAlgHom.injective).mp e)
  have hi : AlgebraicIndepOn ℚ id {(x:ℂ)} :=
    (algebraicIndependent_singleton_iff (x := id ∘ ((↑) : ({(x:ℂ)} : Set ℂ) → ℂ))
      (⟨x,rfl⟩ : ({(x:ℂ)} : Set ℂ))).mpr h'
  obtain ⟨S,hs,hv⟩ := exists_isTranscendenceBasis_superset hi
  let j : S := ⟨x,hs rfl⟩
  let : Nonempty S := ⟨j⟩
  have : Infinite S := by
    by_contra! hh
    have hr := hv.lift_rank_eq_max_lift
    simp only [lift_id, Complex.rank_rat_complex] at hr
    exact aleph0_lt_continuum.not_ge (hr.le.trans
      (max_le (max_le mk_le_aleph0 mk_lt_aleph0.le) le_rfl))
  choose f hf using fun k : S => permute_basis hv (Equiv.swap j k)
  have hx (k : S) : f k ↑x = k := by simpa using hf k j
  apply Infinite.of_injective (fun k => (f k).comp K.subtype)
  intro i k e
  have he : f i ↑x = f k ↑x := DFunLike.congr_fun e x
  exact Subtype.ext ((hx i).symm.trans (he.trans (hx k)))

set_option maxHeartbeats 2000000 in
theorem numberField_of_finite_embeddings (K : Subfield ℂ) [Finite (K →+* ℂ)] :
    NumberField K := by
  have : Algebra.IsAlgebraic ℚ K := by
    constructor
    intro x
    by_contra hx
    have := infinite_embeddings_of_transcendental (x := x) hx
    exact not_finite (K →+* ℂ)
  have : Module.Finite ℚ K := by
    apply Module.rank_lt_aleph0_iff.mp
    by_contra! h
    obtain ⟨g,_⟩ := extend_to_complex (L := AlgebraicClosure K) K.subtype
    have he : Function.Injective (fun e : Field.Emb ℚ K => g.comp e.toRingHom) := by
      intro e f hef
      exact AlgHom.ext (fun x => g.injective (DFunLike.congr_fun hef x))
    have hc := (mk_le_of_injective he).trans_lt mk_lt_aleph0
    rw [Field.Emb.cardinal_eq_two_pow_rank h] at hc
    exact (h.trans_lt (Cardinal.cantor _)).not_ge hc.le
  exact ⟨⟩

end Erdos89
end
end


/- Separate -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Motion

variable {P : Finset ℂ} {C H : ℝ} {K : Subfield ℂ}

set_option maxHeartbeats 2000000 in
theorem many_embeddings (hs : Stable K) (he : Over P K) {d : ℝ}
    (h : ¬FieldModel P d) :
    ∃ S : Finset (K →+* ℂ), S.card = ⌊d⌋₊ + 1 := by
  cases finite_or_infinite (K →+* ℂ) with
  | inr _ => exact Infinite.exists_subset_card_eq _ _
  | inl hfin =>
    have hN := numberField_of_finite_embeddings K
    have hd : d < Module.finrank ℚ K := by
      by_contra! h'
      obtain ⟨u,v,hu,he⟩ := he
      exact h ⟨⟨K,hs⟩,h',⟨⟨u,v,hu,he⟩⟩⟩
    have hh : ⌊d⌋₊ + 1 ≤ (univ : Finset (K →+* ℂ)).card := by
      rw [card_univ, NumberField.Embeddings.card]
      by_cases h₀ : 0 ≤ d
      · exact (Nat.floor_lt h₀).mpr hd
      rw [Nat.floor_of_nonpos (le_of_not_ge h₀)]
      exact Module.finrank_pos
    obtain ⟨s,_,e⟩ := exists_subset_card_eq hh
    exact ⟨s,e⟩

set_option maxHeartbeats 2000000 in
def conflicts (S : Finset (K →+* ℂ)) : Finset (Subfield ℂ) :=
  S.offDiag.image (fun p => equalizer p.1 p.2)

set_option maxHeartbeats 2000000 in
theorem conflicts_card (S : Finset (K →+* ℂ)) : (conflicts S).card ≤ S.card^2 :=
  card_image_le.trans (by rw [offDiag_card,sq]; omega)

set_option maxHeartbeats 2000000 in
def separates (S : Finset (K →+* ℂ)) (u : ℂ) : Prop :=
  ∃ h : u ∈ K, Set.InjOn (fun σ : K →+* ℂ => σ ⟨u,h⟩) (S : Set (K →+* ℂ))

set_option maxHeartbeats 2000000 in
theorem separates_of_avoids (S : Finset (K →+* ℂ)) {u : ℂ} (hu : u ∈ K)
    (hn : ‖u‖ = 1) (ha : ∀ E ∈ conflicts S, u ∉ E) : separates S u := by
  refine ⟨hu,?_⟩
  intro σ hσ τ hτ he
  by_contra h
  have h' : equalizer σ τ ∈ conflicts S :=
    mem_image.mpr ⟨(σ,τ),mem_offDiag.mpr ⟨hσ,hτ,h⟩,rfl⟩
  apply ha (equalizer σ τ) h'
  apply Subfield.subset_closure
  refine ⟨hn,Subfield.mem_map.mpr ⟨⟨u,hu⟩,?_,rfl⟩⟩
  exact he

structure Separated (P : Finset ℂ) (H : ℝ) (K : Subfield ℂ)
    (S : Finset (K →+* ℂ)) (R : Finset Comparison) : Prop where
  stable : Stable K
  model : Over P K
  subset : R ⊆ all P
  middle : ∀ z ∈ R, Middle P H (ofPair z)
  inj : ∀ z ∈ R, separates S (ofPair z).u
  lower : (P.card:ℝ)^3 * Real.sqrt (L P.card) / 8 ≤ R.card

set_option maxHeartbeats 2000000 in
theorem separated (hn : 4 ≤ P.card) (hp : ratio P ≤ 1)
    (hC : SparseCount C) (hc : 0 ≤ C) (hH : 2 ≤ H)
    (hh : 1024 * C * Real.log H ≤ Real.sqrt (L P.card))
    {d : ℝ} (hd : ¬FieldModel P d)
    (hf : 1048576 * ((((⌊d⌋₊ : ℝ)+1)^2)+1)^2 ≤ Real.sqrt (L P.card)) :
    ∃ (S : Finset (coord P H →+* ℂ)) (R : Finset Comparison), S.card = ⌊d⌋₊ + 1 ∧
      Separated P H (coord P H) S R := by
  have ho := over_coord hn hp hC hc hH hh (by
    apply le_trans _ hf
    have : 1 ≤ (⌊d⌋₊:ℝ) + 1 := by simp
    nlinarith [pow_le_pow_left₀ (by norm_num) this 2])
  obtain ⟨S,hs⟩ := many_embeddings stable_coord ho hd
  have hF : ∀ E ∈ conflicts S, Stable E ∧ ¬Over P E := by
    intro E he
    obtain ⟨⟨σ,τ⟩,hm,rfl⟩ := mem_image.mp he
    exact ⟨stable_equalizer _ _,not_over_equalizer σ τ (mem_offDiag.mp hm).2.2⟩
  have hf' : 1048576 * (((conflicts S).card:ℝ)+1)^2 ≤ Real.sqrt (L P.card) := by
    apply le_trans _ hf
    gcongr
    exact_mod_cast (conflicts_card S).trans_eq (congrArg (· ^ 2) hs)
  refine ⟨S,avoiding P H (conflicts S),hs,stable_coord,ho,filter_subset _ _,
    fun _ hz => (mem_filter.mp hz).2.1,?_,many_avoiding hn hp hC hc hH hh _ hF hf'⟩
  intro z hz
  obtain ⟨hz,hg,ha⟩ := mem_filter.mp hz
  exact separates_of_avoids S (multiplier_mem ho hz) hg.1 ha

end Erdos89.Motion
end
end


/- DegreeReduction -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Motion

open Filter

set_option maxHeartbeats 2000000 in
def threshold (n : ℕ) := Real.exp (Real.exp (W n / 4))
set_option maxHeartbeats 2000000 in
def width (n : ℕ) := ⌊100 * W n ^ 2⌋₊ + 1

set_option maxHeartbeats 2000000 in
theorem sqrt_L_eq {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt (L n) = Real.exp (W n / 2) := by
  rw [Real.exp_half,W,Real.exp_log (L_pos hn)]

set_option maxHeartbeats 2000000 in
theorem eventual_width :
    ∀ᶠ n in atTop, 1048576 * (((width n:ℝ)^2)+1)^2 ≤ Real.sqrt (L n) := by
  filter_upwards [eventually_ge_atTop 1, tendsto_W.eventually (eventually_ge_atTop 1),
    ((tendsto_exp_mul_div_rpow_atTop (↑(8:ℕ)) (1/2) (by norm_num)).comp tendsto_W).eventually
      (eventually_ge_atTop 1000000000000000)] with n hn hw he
  have hp : 0 < W n := by linarith
  have hw' : 1 ≤ W n ^ 2 := one_le_pow₀ hw
  have hw'' : (width n : ℝ) ≤ 101 * W n ^ 2 := by
    unfold width
    push_cast
    linarith [Nat.floor_le (show (0:ℝ) ≤ 100 * W n ^ 2 by positivity)]
  have h₂ : (width n : ℝ)^2 + 1 ≤ 10202 * W n ^ 4 := by
    nlinarith [pow_le_pow_left₀ (by positivity) hw'' 2, one_le_pow₀ hw (n:=4)]
  change 1000000000000000 ≤ Real.exp (1/2 * W n) / W n ^ (↑(8:ℕ):ℝ) at he
  rw [Real.rpow_natCast, show 1/2 * W n = W n / 2 by ring] at he
  rw [sqrt_L_eq hn]
  apply le_trans _ ((le_div_iff₀ (by positivity)).mp he)
  have hw₈ := pow_nonneg hp.le 8
  nlinarith [pow_le_pow_left₀ (by positivity) h₂ 2]

set_option maxHeartbeats 2000000 in
theorem eventual_threshold (C : ℝ) :
    ∀ᶠ n in atTop, 2 ≤ threshold n ∧
      1024 * C * Real.log (threshold n) ≤ Real.sqrt (L n) := by
  have h := Real.tendsto_exp_atTop.comp (tendsto_W.atTop_div_const (show (0:ℝ)<4 by norm_num))
  filter_upwards [eventually_ge_atTop 1, h.eventually (eventually_ge_atTop (1024 * C)),
    (Real.tendsto_exp_atTop.comp h).eventually (eventually_ge_atTop 2)] with n hn he hh
  refine ⟨hh,?_⟩
  rw [sqrt_L_eq hn, show W n / 2 = W n / 4 + W n / 4 by ring, Real.exp_add,
    threshold,Real.log_exp]
  exact mul_le_mul_of_nonneg_right he (Real.exp_pos _).le

set_option maxHeartbeats 2000000 in
def Obstruction : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℂ, P.card = n → ratio P ≤ 1 →
    ∀ (K : Subfield ℂ) (S : Finset (K →+* ℂ)) (R : Finset Comparison),
      S.card = width n → ¬Separated P (threshold n) K S R

set_option maxHeartbeats 2000000 in
theorem degree_of_obstruction (h : Obstruction) : Degree := by
  obtain ⟨C,hc,hC⟩ := sparse_count
  filter_upwards [eventually_ge_atTop 4, eventual_width, eventual_threshold C,h]
    with n hn hw hh ho
  rintro P rfl hp
  by_contra hd
  unfold width at hw
  push_cast at hw
  obtain ⟨S,R,hs,hr⟩ := separated hn hp hC (by linarith) hh.1 hh.2 hd hw
  exact ho P rfl hp _ S R hs hr

end Erdos89.Motion
end
end
