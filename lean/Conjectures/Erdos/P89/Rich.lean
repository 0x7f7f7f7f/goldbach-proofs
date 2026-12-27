import Mathlib
import Conjectures.Erdos.P89.Geometry
import Conjectures.Erdos.P89.GuthKatz

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- Incidence -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Motion

set_option maxHeartbeats 2000000 in
abbrev coords : ℂ ≃ₗᵢ[ℝ] Plane := Complex.orthonormalBasisOneI.repr

set_option maxHeartbeats 2000000 in
def height (g : Motion) : ℝ := -g.u.im / (1 - g.u.re)

set_option maxHeartbeats 2000000 in
def motionPoint (g : Motion) : OMA.Space :=
  (g.height, g.v.re + g.height * g.v.im, g.v.im - g.height * g.v.re)

set_option maxHeartbeats 2000000 in
private theorem height_equations {g : Motion} (h : ‖g.u‖ = 1) (hn : g.u ≠ 1) :
    1 + g.u.re + g.height * g.u.im = 0 ∧
    g.u.im + g.height * (1 - g.u.re) = 0 := by
  have hsq : g.u.re * g.u.re + g.u.im * g.u.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq,h,one_pow]
  have hz : 1 - g.u.re ≠ 0 := by
    intro he
    apply hn
    apply Complex.ext
    · change g.u.re = 1
      linarith
    · change g.u.im = 0
      have h1 : g.u.re = 1 := by linarith
      rw [h1] at hsq
      nlinarith
  unfold height
  constructor
  · field_simp
    linarith
  · rw [div_mul_cancel₀ _ hz]
    ring

set_option maxHeartbeats 2000000 in
theorem motionPoint_incident {g : Motion} (h : ‖g.u‖ = 1) (hn : g.u ≠ 1) (x : ℂ) :
    (OMA.esLine (coords x) (coords (g.act x))).Contains g.motionPoint := by
  obtain ⟨hx,hy⟩ := height_equations h hn
  change (g.height, x.re + (g.act x).re + g.height * ((g.act x).im - x.im),
      x.im + (g.act x).im + g.height * (x.re - (g.act x).re)) =
    (g.height, g.v.re + g.height * g.v.im, g.v.im - g.height * g.v.re)
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · simp only [act,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
    linear_combination x.re * hx - x.im * hy
  · simp only [act,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
    linear_combination x.im * hx + x.re * hy

set_option maxHeartbeats 2000000 in
theorem motionPoint_inj {G : Finset Motion}
    (hg : ∀ g ∈ G, ‖g.u‖ = 1 ∧ g.u ≠ 1) :
    Set.InjOn motionPoint (G : Set Motion) := by
  intro g h₁ j h₂ e
  have same (x : ℂ) : g.act x = j.act x := by
    have a := motionPoint_incident (hg g h₁).1 (hg g h₁).2 x
    have b := motionPoint_incident (hg j h₂).1 (hg j h₂).2 x
    rw [e] at a
    have w := a.trans b.symm
    let t := j.height
    change (t,x.re + (g.act x).re + t * ((g.act x).im - x.im),
      x.im + (g.act x).im + t * (x.re - (g.act x).re)) =
      (t,x.re + (j.act x).re + t * ((j.act x).im - x.im),
      x.im + (j.act x).im + t * (x.re - (j.act x).re)) at w
    obtain ⟨wx,wy⟩ := Prod.mk.inj (Prod.mk.inj w).2
    have hz : 1 + t^2 ≠ 0 := by positivity
    apply Complex.ext
    · apply mul_left_cancel₀ hz
      linear_combination wx - t * wy
    · apply mul_left_cancel₀ hz
      linear_combination wy + t * wx
  exact eq_of_agree zero_ne_one (same 0) (same 1)

set_option maxHeartbeats 2000000 in
theorem k_le_incident (P : Finset ℂ) {g : Motion} (h : ‖g.u‖ = 1) (hn : g.u ≠ 1) :
    k P g ≤ (OMA.incidentPairs (P.image coords) g.motionPoint).card := by
  apply card_le_card_of_injOn (fun z => (coords z,coords (g.act z)))
  · intro z hz
    obtain ⟨hz,hz'⟩ := mem_domain.mp hz
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_image_of_mem coords hz,mem_image_of_mem coords hz'⟩,motionPoint_incident h hn z⟩
  · intro z _ w _ e
    exact coords.injective (congrArg Prod.fst e)

set_option maxHeartbeats 2000000 in
theorem translation_count (P : Finset ℂ) {m : ℕ} (hm : m ≤ P.card)
    (G : Finset Motion) (hg : ∀ g ∈ G, g.u = 1) (hk : ∀ g ∈ G, m ≤ k P g) :
    G.card * m ^ 2 ≤ P.card ^ 3 := by
  have ht : G.card * m ≤ P.card ^ 2 := calc
    _ = ∑ _g ∈ G, m := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ g ∈ G, k P g := sum_le_sum hk
    _ ≤ _ := first_moment P G 1 hg
  rw [pow_succ P.card 2, sq m, ← mul_assoc]
  exact Nat.mul_le_mul ht hm

set_option maxHeartbeats 2000000 in
def RichMotions : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (P : Finset ℂ) (G : Finset Motion) (m : ℕ),
    2 ≤ m → m ≤ P.card → (∀ g ∈ G, ‖g.u‖ = 1) → (∀ g ∈ G, m ≤ k P g) →
    (G.card : ℝ) * (m : ℝ) ^ 2 ≤ K * (P.card : ℝ) ^ 3

set_option maxHeartbeats 2000000 in
theorem rich_motions : RichMotions := by
  obtain ⟨K,hK,base⟩ := OMA.rich_points
  refine ⟨K+1,by positivity,fun P G m h2 hm hg hk => ?_⟩
  let H := G.filter fun g => g.u ≠ 1
  let T := G.filter fun g => g.u = 1
  have hH : ∀ g ∈ H, ‖g.u‖ = 1 ∧ g.u ≠ 1 := fun g h =>
    ⟨hg g (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  have hcoords := card_image_of_injective P coords.injective
  have hrich := base (P.image coords) m h2 (hcoords.symm ▸ hm) (H.image motionPoint) (by
    intro p hp
    obtain ⟨g,gh,rfl⟩ := mem_image.mp hp
    exact (hk g (mem_filter.mp gh).1).trans (k_le_incident P (hH g gh).1 (hH g gh).2))
  rw [card_image_iff.mpr (motionPoint_inj hH),hcoords] at hrich
  have hT : (T.card : ℝ) * (m : ℝ)^2 ≤ (P.card : ℝ)^3 := by
    exact_mod_cast translation_count P hm T (fun _ h => (mem_filter.mp h).2)
      (fun g h => hk g (mem_filter.mp h).1)
  have hcard : T.card + H.card = G.card := card_filter_add_card_filter_not .. 
  rw [← hcard, Nat.cast_add]
  linarith only [hrich,hT]

end Erdos89.Motion
end
end


/- Sparse -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Motion

set_option maxHeartbeats 2000000 in
def matchesOf (E : Finset Segment) (g : Motion) := E.filter fun a => g.act a.1 = a.2

set_option maxHeartbeats 2000000 in
def pop (E : Finset Segment) (g : Motion) : ℝ := (matchesOf E g).card

set_option maxHeartbeats 2000000 in
def mass (P : Finset ℂ) (g : Motion) : ℝ := k P g

set_option maxHeartbeats 2000000 in
@[simp] theorem mem_matchesOf {E : Finset Segment} {g : Motion} {a : Segment} :
    a ∈ matchesOf E g ↔ a ∈ E ∧ g.act a.1 = a.2 := mem_filter

set_option maxHeartbeats 2000000 in
theorem pop_nonneg (E : Finset Segment) (g : Motion) : 0 ≤ pop E g := Nat.cast_nonneg _

set_option maxHeartbeats 2000000 in
theorem mass_nonneg (P : Finset ℂ) (g : Motion) : 0 ≤ mass P g := Nat.cast_nonneg _

set_option maxHeartbeats 2000000 in
theorem mass_le (P : Finset ℂ) (g : Motion) : mass P g ≤ (P.card:ℝ) := Nat.cast_le.mpr (k_le ..)

set_option maxHeartbeats 2000000 in
theorem pop_mono {E F : Finset Segment} (h : E ⊆ F) (g : Motion) :
    pop E g ≤ pop F g := Nat.cast_le.mpr (card_le_card (filter_subset_filter _ h))

set_option maxHeartbeats 2000000 in
theorem pop_full (P : Finset ℂ) (g : Motion) : pop (P ×ˢ P) g = mass P g := by
  have he : matchesOf (P ×ˢ P) g = (domain P g).image (fun x => (x,g.act x)) := by
    ext a
    simp only [mem_matchesOf,mem_product,mem_image,mem_domain]
    constructor
    · rintro ⟨⟨hx,hy⟩,ha⟩
      exact ⟨a.1,⟨hx,ha.symm ▸ hy⟩,Prod.ext rfl ha⟩
    · rintro ⟨x,⟨hx,hy⟩,rfl⟩
      exact ⟨⟨hx,hy⟩,rfl⟩
  unfold pop
  rw [he,card_image_of_injective _ (fun x y h => congrArg Prod.fst h)]
  rfl

set_option maxHeartbeats 2000000 in
theorem pop_le_mass {P : Finset ℂ} {E : Finset Segment} (h : E ⊆ P ×ˢ P) (g : Motion) :
    pop E g ≤ mass P g := (pop_mono h g).trans_eq (pop_full P g)

set_option maxHeartbeats 2000000 in
theorem pop_first_moment (E : Finset Segment) (G : Finset Motion) (u : ℂ)
    (hu : ∀ g ∈ G, g.u = u) : ∑ g ∈ G, pop E g ≤ (E.card:ℝ) := by
  unfold pop
  rw [← Nat.cast_sum, ← card_sigma]
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun a : Σ _g : Motion, Segment => a.2)
  · exact fun a h => (mem_matchesOf.mp (mem_sigma.mp h).2).1
  · rintro ⟨g,a⟩ hg ⟨h,b⟩ hh he
    change a = b at he
    subst b
    obtain ⟨hg,ha⟩ := mem_sigma.mp hg
    obtain ⟨hh,hb⟩ := mem_sigma.mp hh
    have he := (mem_matchesOf.mp ha).2.trans (mem_matchesOf.mp hb).2.symm
    have hue : g.u = h.u := (hu g hg).trans (hu h hh).symm
    unfold act at he
    rw [hue] at he
    have : g = h := by
      cases g
      cases h
      exact (Motion.mk.injEq _ _ _ _).mpr ⟨hue,add_left_cancel he⟩
    subst h
    rfl

set_option maxHeartbeats 2000000 in
def lines (E : Finset Segment) := E.image fun a => (coords a.1,coords a.2)

set_option maxHeartbeats 2000000 in
@[simp] theorem card_lines (E : Finset Segment) : (lines E).card = E.card :=
  card_image_of_injective _ fun _ _ e => Prod.ext
    (coords.injective (congrArg Prod.fst e)) (coords.injective (congrArg Prod.snd e))

set_option maxHeartbeats 2000000 in
theorem lines_rich {g : Motion} (hu : ‖g.u‖ = 1) (hne : g.u ≠ 1) (E : Finset Segment) :
    (matchesOf E g).card ≤ ((lines E).filter fun a =>
      (OMA.esLine a.1 a.2).Contains g.motionPoint).card := by
  rw [← card_lines]
  apply card_le_card
  intro a ha
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨hx,he⟩ := mem_matchesOf.mp hx
  refine mem_filter.mpr ⟨mem_image_of_mem _ hx,?_⟩
  exact he ▸ motionPoint_incident hu hne x.1

set_option maxHeartbeats 2000000 in
def SparseCount (C : ℝ) : Prop :=
  ∀ P : Finset ℂ, ∀ E ⊆ P ×ˢ P, ∀ (G : Finset Motion) (t N : ℝ),
    2 ≤ t → t ≤ N → P.card ≤ N*t → E.card ≤ N^2 →
    (∀ g ∈ G, ‖g.u‖ = 1) → (∀ g ∈ G, t ≤ pop E g) →
    (G.card:ℝ)*t^2 ≤ C*N*E.card

set_option maxHeartbeats 2000000 in
theorem sparse_count : ∃ C : ℝ, 1 ≤ C ∧ SparseCount C := by
  obtain ⟨c,hc,h⟩ := OMA.sparse_points
  refine ⟨2*c+1,by linarith,?_⟩
  intro P E hp G t N ht htn hpt he hu hg
  have ht' : 0 < t := by linarith
  have hn := ht'.trans_le htn
  let H := G.filter fun g => g.u ≠ 1
  let T := G.filter fun g => g.u = 1
  have hh (g) (h : g ∈ H) := And.intro (hu g (mem_filter.mp h).1) (mem_filter.mp h).2
  have hf : lines E ⊆ P.image coords ×ˢ P.image coords := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact mem_product.mpr ⟨mem_image_of_mem _ (mem_product.mp (hp hx)).1,
      mem_image_of_mem _ (mem_product.mp (hp hx)).2⟩
  have h₁ : (P.image coords).card ≤ ⌈N⌉₊ * ⌈t⌉₊ := by
    rw [card_image_of_injective _ coords.injective]
    exact_mod_cast hpt.trans (mul_le_mul (Nat.le_ceil N) (Nat.le_ceil t) ht'.le (Nat.cast_nonneg _))
  have h₂ : (lines E).card ≤ ⌈N⌉₊ ^ 2 := by
    rw [card_lines]
    exact_mod_cast he.trans (pow_le_pow_left₀ hn.le (Nat.le_ceil _) _)
  have hr := h _ _ hf ⌈t⌉₊ ⌈N⌉₊ (by exact_mod_cast ht.trans (Nat.le_ceil t))
    (Nat.ceil_mono htn) h₁ h₂ (H.image motionPoint) (by
      intro p hp
      obtain ⟨g,hg',rfl⟩ := mem_image.mp hp
      exact (Nat.ceil_le.mpr (hg _ (mem_filter.mp hg').1)).trans
        (lines_rich (hh _ hg').1 (hh _ hg').2 E))
  rw [card_image_iff.mpr (motionPoint_inj hh),card_lines] at hr
  have hr' : (H.card:ℝ)*t^2 ≤ c*(2*N)*E.card := by
    have hn' : (⌈N⌉₊:ℝ) ≤ 2*N := by linarith [Nat.ceil_lt_add_one hn.le]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht'.le (Nat.le_ceil _) _)
      (Nat.cast_nonneg _)).trans (hr.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hn' hc.le) (Nat.cast_nonneg _)))
  have hT : (T.card:ℝ)*t^2 ≤ (E.card:ℝ)*N := by
    have ha := (sum_le_sum (s:=T) (fun g h => hg g (mem_filter.mp h).1)).trans
      (pop_first_moment E T 1 (fun _ h => (mem_filter.mp h).2))
    rw [sum_const,nsmul_eq_mul] at ha
    rw [sq,← mul_assoc]
    exact mul_le_mul ha htn ht'.le (Nat.cast_nonneg _)
  have htcard : T.card + H.card = G.card := card_filter_add_card_filter_not ..
  rw [← htcard,Nat.cast_add]
  linarith only [hT,hr']

end Erdos89.Motion
end
end


/- Dyadic -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Motion

section Sum

variable {α : Type*} {G : Finset α} {f : α → ℝ} {A l u : ℝ}

set_option maxHeartbeats 2000000 in
theorem dyadic_aux (ha : 0 ≤ A) (hl : 0 < l)
    (h : ∀ H ⊆ G, ∀ t, l ≤ t → (∀ g ∈ H, t ≤ f g) → (H.card:ℝ)*t^2 ≤ A)
    (m : ℕ) (hg : ∀ g ∈ G, l ≤ f g ∧ f g < l*2^m) :
    (∑ g ∈ G, f g ^ 2) ≤ 4*A*m ∧ (∑ g ∈ G, f g)*l ≤ 4*A := by
  induction m generalizing G l with
  | zero =>
    have : G = ∅ := eq_empty_iff_forall_notMem.mpr fun g h => by
      have he := hg g h
      simp only [pow_zero,mul_one] at he
      exact he.2.not_ge he.1
    simp [this,ha]
  | succ m ih =>
    let H := G.filter fun g => f g < l*2
    let J := G.filter fun g => ¬f g < l*2
    have hl' : l ≤ l*2 := by linarith
    have hn := h H (filter_subset _ _) l le_rfl (fun g h => (hg g (mem_filter.mp h).1).1)
    have hm (g) (hh : g ∈ H) := (mem_filter.mp hh).2.le
    have hp := sum_le_card_nsmul H (fun g => f g ^ 2) ((l*2)^2)
      (fun g hh => pow_le_pow_left₀ (hl.le.trans (hg g (mem_filter.mp hh).1).1) (hm g hh) 2)
    have hq := sum_le_card_nsmul H f (l*2) hm
    rw [nsmul_eq_mul] at hp hq
    have hsub : J ⊆ G := filter_subset ..
    obtain ⟨h₁,h₂⟩ := ih (G:=J) (l:=l*2) (hl.trans_le hl')
      (fun K hK t ht => h _ (hK.trans hsub) t (hl'.trans ht)) (by
        intro g hj
        refine ⟨le_of_not_gt (mem_filter.mp hj).2,?_⟩
        apply (hg g (hsub hj)).2.trans_eq
        rw [pow_succ]
        ring)
    have he (v : α → ℝ) : ∑ g ∈ G, v g = ∑ g ∈ H, v g + ∑ g ∈ J, v g :=
      (sum_filter_add_sum_filter_not ..).symm
    constructor
    · rw [he,Nat.cast_succ]
      linarith only [hp,h₁,hn]
    · rw [he]
      linarith only [mul_le_mul_of_nonneg_right hq hl.le,h₂,hn]

set_option maxHeartbeats 2000000 in
theorem dyadic (ha : 0 ≤ A) (hl : 0 < l) (hu : l ≤ u)
    (h : ∀ H ⊆ G, ∀ t, l ≤ t → t ≤ u → (∀ g ∈ H, t ≤ f g) → (H.card:ℝ)*t^2 ≤ A)
    (hg : ∀ g ∈ G, l ≤ f g ∧ f g ≤ u) :
    (∑ g ∈ G, f g ^ 2) ≤ 8*A*(1 + Real.log u - Real.log l) ∧
    (∑ g ∈ G, f g)*l ≤ 4*A := by
  have h₂ := Real.log_two_gt_d9
  have hu' := hl.trans_le hu
  let m := ⌊(Real.log u - Real.log l)/Real.log 2⌋₊ + 1
  have hlog := Real.log_le_log hl hu
  have hm : (m:ℝ) ≤ 2*(1+Real.log u-Real.log l) := by
    have hfloor := Nat.floor_le (show 0 ≤ (Real.log u - Real.log l)/Real.log 2 from
      div_nonneg (sub_nonneg.mpr hlog) (by linarith))
    have he : (Real.log u - Real.log l)/Real.log 2 ≤ 2*(Real.log u-Real.log l) := by
      rw [div_le_iff₀ (by linarith : 0 < Real.log 2)]
      nlinarith
    unfold m
    push_cast
    linarith
  have hmu : u < l*2^m := by
    rw [← Real.log_lt_log_iff hu' (by positivity),Real.log_mul hl.ne' (by positivity),
      Real.log_pow]
    have he : (Real.log u-Real.log l)/Real.log 2 < (m:ℝ) := by
      unfold m
      push_cast
      exact Nat.lt_floor_add_one _
    linarith [(div_lt_iff₀ (by linarith : 0 < Real.log 2)).mp he]
  have h' (H) (hh : H ⊆ G) (t) (ht : l ≤ t) (ht' : ∀ g ∈ H, t ≤ f g) :
      (H.card:ℝ)*t^2 ≤ A := by
    obtain he|⟨g,hg'⟩ := H.eq_empty_or_nonempty
    · simpa [he] using ha
    exact h H hh t ht ((ht' g hg').trans (hg g (hh hg')).2) ht'
  obtain ⟨h₁,h₂⟩ := dyadic_aux ha hl h' m
    (fun g hh => ⟨(hg g hh).1,(hg g hh).2.trans_lt hmu⟩)
  exact ⟨h₁.trans ((mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 4*A)).trans_eq
    (by ring)),h₂⟩

end Sum

variable {C : ℝ} {G : Finset Motion} {P : Finset ℂ} {E : Finset Segment}
    {l u : ℝ}

set_option maxHeartbeats 2000000 in
theorem SparseCount.at_scale (hC : SparseCount C) (hE : E ⊆ P ×ˢ P)
    (hu : ∀ g ∈ G, ‖g.u‖ = 1) {t N : ℝ} (ht : 2 ≤ t) (htn : t ≤ N)
    (hn : (P.card:ℝ) ≤ N*t) (hg : ∀ g ∈ G, t ≤ pop E g) :
    (G.card:ℝ)*t^2 ≤ C*(N+Real.sqrt E.card)*E.card := by
  have ht' : 0 ≤ t := by linarith
  have hn' := ht'.trans htn
  apply hC _ _ hE _ _ _ ht (htn.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))) _ _ hu hg
  · exact hn.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.sqrt_nonneg _)) ht')
  · exact (Real.sq_sqrt (Nat.cast_nonneg E.card)).symm.le.trans
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_left hn') 2)

set_option maxHeartbeats 2000000 in
theorem SparseCount.band (hC : SparseCount C) (hc : 0 ≤ C) (hE : E ⊆ P ×ˢ P)
    (hu : ∀ g ∈ G, ‖g.u‖ = 1) (hl : 2 ≤ l) (hlu : l ≤ u)
    (hg : ∀ g ∈ G, l ≤ pop E g ∧ pop E g ≤ u) :
    let D := C*(u + P.card/l + Real.sqrt E.card)*E.card
    (∑ g ∈ G, pop E g ^ 2) ≤ 8*D*(1+Real.log u-Real.log l) ∧
      (∑ g ∈ G, pop E g)*l ≤ 4*D := by
  have hl' : 0 < l := by linarith
  have hu' := hl'.trans_le hlu
  apply dyadic (by positivity) hl' hlu _ hg
  intro H hH t ht ht' hG
  apply hC.at_scale hE (fun _ h => hu _ (hH h)) (hl.trans ht)
    (ht'.trans (le_add_of_nonneg_right (by positivity))) _ hG
  exact (div_le_iff₀ (hl'.trans_le ht)).mp
    ((div_le_div_of_nonneg_left (Nat.cast_nonneg _) hl' ht).trans (le_add_of_nonneg_left hu'.le))

set_option maxHeartbeats 2000000 in
theorem SparseCount.full_band (hC : SparseCount C) (hc : 0 ≤ C)
    (hu : ∀ g ∈ G, ‖g.u‖ = 1) (hl : 2 ≤ l) (hlu : l ≤ u)
    (hg : ∀ g ∈ G, l ≤ mass P g ∧ mass P g ≤ u) :
    (∑ g ∈ G, mass P g ^ 2) ≤ 8*(C*P.card^3)*(1+Real.log u-Real.log l) ∧
      (∑ g ∈ G, mass P g)*l ≤ 4*(C*P.card^3) := by
  apply dyadic (by positivity) (by linarith : 0 < l) hlu _ hg
  intro H hH t ht _ hG
  obtain he|⟨g,hg'⟩ := H.eq_empty_or_nonempty
  · simp only [he,card_empty,Nat.cast_zero,zero_mul]
    positivity
  have ht' : 1 ≤ t := by linarith
  have hh := hC P (P ×ˢ P) (Subset.refl _) H t P.card (hl.trans ht)
    ((hG g hg').trans (mass_le ..)) (le_mul_of_one_le_right (Nat.cast_nonneg _) ht')
    (by rw [card_product,Nat.cast_mul,sq]) (fun _ h => hu _ (hH h))
    (fun g h => (hG g h).trans_eq (pop_full P g).symm)
  rw [card_product,Nat.cast_mul] at hh
  exact hh.trans_eq (by ring)

set_option maxHeartbeats 2000000 in
theorem SparseCount.second (hC : SparseCount C) (hc : 0 ≤ C)
    (hu : ∀ g ∈ G, ‖g.u‖ = 1) (hg : ∀ g ∈ G, 2 ≤ mass P g) :
    (∑ g ∈ G, mass P g ^ 2) ≤ 16*C*P.card^3 * L P.card := by
  obtain he|⟨g,hg'⟩ := G.eq_empty_or_nonempty
  · rw [he,sum_empty]
    by_cases h : P.card = 0
    · simp [h]
    have hl : 0 ≤ L P.card := Real.log_nonneg (by
      have : (1:ℝ) ≤ P.card := by exact_mod_cast Nat.pos_of_ne_zero h
      linarith)
    positivity
  have hn := (hg g hg').trans (mass_le ..)
  have hn' : 0 < (P.card:ℝ) := by linarith
  have h := (hC.full_band hc hu le_rfl hn (fun g h => ⟨hg g h,mass_le ..⟩)).1
  apply h.trans
  have hh : 1+Real.log P.card-Real.log 2 ≤ 2*L P.card := by
    rw [L,Real.log_mul (by norm_num) hn'.ne']
    linarith [Real.log_two_gt_d9,Real.log_nonneg (show (1:ℝ) ≤ P.card by linarith)]
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 8*(C*(P.card:ℝ)^3))).trans_eq (by ring)

end Erdos89.Motion
end
end


/- Selective -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Motion

variable {C H : ℝ} {P : Finset ℂ} {G : Finset Motion}

set_option maxHeartbeats 2000000 in
def Middle (P : Finset ℂ) (H : ℝ) (g : Motion) : Prop :=
  ‖g.u‖ = 1 ∧ H^2 ≤ mass P g ∧ mass P g ≤ P.card/H^2

set_option maxHeartbeats 2000000 in
theorem Middle.unit {g : Motion} (h : Middle P H g) : ‖g.u‖ = 1 := h.1

set_option maxHeartbeats 2000000 in
theorem middle_num {g : Motion} (hH : 2 ≤ H) (h : Middle P H g) :
    H ≤ H^2 ∧ H^2 ≤ (P.card:ℝ) ∧ (P.card:ℝ)/H^2 ≤ P.card/H ∧
    (P.card:ℝ)/H ≤ P.card := by
  have hh : H ≤ H^2 := by nlinarith
  exact ⟨hh,h.2.1.trans (mass_le ..),
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith) hh,
    div_le_self (Nat.cast_nonneg _) (by linarith)⟩

set_option maxHeartbeats 2000000 in
theorem SparseCount.middle_first (hC : SparseCount C) (hc : 0 ≤ C)
    (hH : 2 ≤ H) (hg : ∀ g ∈ G, Middle P H g) :
    (∑ g ∈ G, mass P g)*H^2 ≤ 4*(C*P.card^3) := by
  obtain he|⟨g,hg'⟩ := G.eq_empty_or_nonempty
  · rw [he,sum_empty,zero_mul]
    positivity
  obtain ⟨hh,hn,-⟩ := middle_num hH (hg _ hg')
  exact (hC.full_band hc (fun g h => (hg g h).unit) (hH.trans hh) hn
    (fun g h => ⟨(hg g h).2.1,mass_le ..⟩)).2

set_option maxHeartbeats 2000000 in
theorem log_scale {n : ℕ} (hn : (1:ℝ) ≤ n) : 1/2 ≤ L n := by
  rw [L,Real.log_mul (by norm_num) (by linarith : (n:ℝ) ≠ 0)]
  linarith [Real.log_nonneg hn,Real.log_two_gt_d9]

set_option maxHeartbeats 2000000 in
theorem log_scale_nonneg (n : ℕ) : 0 ≤ L n := by
  by_cases hn : n = 0
  · simp [L,hn]
  exact le_trans (by norm_num) (log_scale (by exact_mod_cast Nat.pos_of_ne_zero hn))

set_option maxHeartbeats 2000000 in
theorem SparseCount.middle_high (hC : SparseCount C) (hc : 0 ≤ C)
    (hH : 2 ≤ H) (hg : ∀ g ∈ G, Middle P H g)
    {E : Finset Segment} (hE : E ⊆ P ×ˢ P) (he : ∀ g ∈ G, H ≤ pop E g) :
    (∑ g ∈ G, pop E g ^ 2) ≤
      16*C*L P.card * (Real.sqrt E.card + 2*(P.card/H)) * E.card := by
  have hl := log_scale_nonneg P.card
  have hh : 0 < H := by linarith
  obtain he'|⟨g,hg'⟩ := G.eq_empty_or_nonempty
  · rw [he',sum_empty]
    positivity
  obtain ⟨h₁,h₂,h₃,h₄⟩ := middle_num hH (hg _ hg')
  have hup (g) (h : g ∈ G) := (pop_le_mass hE g).trans ((hg _ h).2.2.trans h₃)
  have hn := (he g hg').trans (hup g hg')
  have hu := hh.trans_le hn
  have h := (hC.band hc hE (fun g h => (hg g h).unit) hH hn
    (fun g h => ⟨he g h,hup g h⟩)).1
  have hlog : 1+Real.log (P.card/H)-Real.log H ≤ 2*L P.card := by
    rw [L,Real.log_mul (by norm_num) (hu.trans_le h₄).ne']
    linarith [Real.log_two_gt_d9,Real.log_le_log hu h₄,Real.log_nonneg (show 1 ≤ H by linarith),
      Real.log_nonneg (show (1:ℝ) ≤ P.card by linarith)]
  apply h.trans
  apply (mul_le_mul_of_nonneg_left hlog (by positivity)).trans_eq
  ring

set_option maxHeartbeats 2000000 in
theorem SparseCount.selected (hC : SparseCount C) (hc : 0 ≤ C)
    (hH : 2 ≤ H) (hg : ∀ g ∈ G, Middle P H g)
    {ι : Type*} [DecidableEq ι] {I : Finset ι} (E : ι → Finset Segment)
    (hE : ∀ i ∈ I, E i ⊆ P ×ˢ P) (mark : Motion → ι) (hm : ∀ g ∈ G, mark g ∈ I) :
    (∑ g ∈ G, pop (E (mark g)) g ^ 2) ≤
      4*(C*P.card^3)/H + 16*C*L P.card *
        ∑ i ∈ I, (Real.sqrt (E i).card + 2*(P.card/H)) * (E i).card := by
  have hh : 0 < H := by linarith
  let Y := G.filter fun g => H ≤ pop (E (mark g)) g
  let Z := G.filter fun g => ¬H ≤ pop (E (mark g)) g
  have hlo : ∑ g ∈ Z, pop (E (mark g)) g ^ 2 ≤ 4*(C*P.card^3)/H := by
    have h₁ := hC.middle_first hc hH (fun g h => hg g ((filter_subset _ _ : Z ⊆ G) h))
    calc
      _ ≤ ∑ g ∈ Z, mass P g * H := by
        apply sum_le_sum
        intro g h
        obtain ⟨ha,hb⟩ := mem_filter.mp h
        rw [sq]
        exact mul_le_mul (pop_le_mass (hE _ (hm g ha)) g) (le_of_not_ge hb)
          (pop_nonneg ..) (mass_nonneg ..)
      _ ≤ _ := by rw [← sum_mul,le_div_iff₀ hh,mul_assoc,← sq]; exact h₁
  have hhi : ∑ g ∈ Y, pop (E (mark g)) g ^ 2 ≤
      16*C*L P.card * ∑ i ∈ I, (Real.sqrt (E i).card + 2*(P.card/H))*(E i).card := by
    rw [← sum_fiberwise_of_maps_to (g:=mark) (t:=I)
      (fun g h => hm g (mem_filter.mp h).1),mul_sum]
    apply sum_le_sum
    intro i hi
    let U := Y.filter fun g => mark g = i
    have hU (g) (h : g ∈ U) : g ∈ Y ∧ mark g = i := mem_filter.mp h
    calc
      _ = ∑ g ∈ U, pop (E i) g ^ 2 :=
        sum_congr rfl fun g h => by rw [(hU g h).2]
      _ ≤ _ := by
        rw [← mul_assoc]
        apply hC.middle_high hc hH (fun g h => hg g (mem_filter.mp (hU g h).1).1) (hE i hi)
        intro g h
        rw [← (hU g h).2]
        exact (mem_filter.mp (hU g h).1).2
  rw [← sum_filter_add_sum_filter_not G (fun g => H ≤ pop (E (mark g)) g),add_comm]
  exact add_le_add hlo hhi

set_option maxHeartbeats 2000000 in
theorem SparseCount.small_parts (hC : SparseCount C) (hc : 0 ≤ C)
    (hH : 2 ≤ H) (hg : ∀ g ∈ G, Middle P H g)
    {ι : Type*} [DecidableEq ι] {I : Finset ι} (E : ι → Finset Segment)
    (hE : ∀ i ∈ I, E i ⊆ P ×ˢ P) (mark : Motion → ι) (hm : ∀ g ∈ G, mark g ∈ I)
    (hsize : ∑ i ∈ I, (E i).card ≤ P.card^2)
    {δ : ℝ} (hd : 1/H ≤ δ) (he : ∀ i ∈ I, ((E i).card:ℝ) ≤ (δ*P.card)^2) :
    (∑ g ∈ G, pop (E (mark g)) g ^ 2) ≤ 64*δ*C*P.card^3*L P.card := by
  have hh : 0 < H := by linarith
  have hδ : 0 ≤ δ := le_trans (by positivity) hd
  have hl := log_scale_nonneg P.card
  obtain he'|⟨g,hg'⟩ := G.eq_empty_or_nonempty
  · rw [he',sum_empty]
    positivity
  have hn : 1/2 ≤ L P.card := log_scale (by linarith [(middle_num hH (hg _ hg')).2.1,
    (middle_num hH (hg _ hg')).1])
  have ht : (P.card:ℝ)/H ≤ δ*P.card := by
    simpa [div_eq_mul_inv,mul_comm] using mul_le_mul_of_nonneg_right hd
      (Nat.cast_nonneg (α:=ℝ) P.card)
  have hm' : (∑ i ∈ I, (Real.sqrt (E i).card + 2*(P.card/H))*(E i).card) ≤
      (3*(δ*P.card))*P.card^2 := by
    have hct : ∑ i ∈ I, ((E i).card:ℝ) ≤ (P.card:ℝ)^2 := by exact_mod_cast hsize
    apply le_trans _ (mul_le_mul_of_nonneg_left hct (by positivity : 0 ≤ 3*(δ*P.card)))
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have he' := Real.sqrt_le_sqrt (he _ hi)
    rw [Real.sqrt_sq (by positivity)] at he'
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  have hh' : 4*(C*P.card^3)/H ≤ 16*δ*C*P.card^3*L P.card := by
    have hδ' : 1/H ≤ 4*δ*L P.card := by nlinarith
    rw [one_div] at hδ'
    rw [div_eq_mul_inv]
    linarith only [mul_le_mul_of_nonneg_right hδ' (by positivity : 0 ≤ 4*(C*P.card^3))]
  apply (hC.selected hc hH hg E hE mark hm).trans
  linarith only [hh',mul_le_mul_of_nonneg_left hm' (by positivity : 0 ≤ 16*C*L P.card)]

end Erdos89.Motion
end
end


/- MotionCosts -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Motion

set_option maxHeartbeats 2000000 in
abbrev all (P : Finset ℂ) := comparisons P.offDiag lengthOf

set_option maxHeartbeats 2000000 in
def left (z : Comparison) := (z.1.1,z.2.1)

set_option maxHeartbeats 2000000 in
def right (z : Comparison) := (z.1.2,z.2.2)

variable {P : Finset ℂ} {S : Finset Comparison} {G : Finset Motion} {C H : ℝ}

set_option maxHeartbeats 2000000 in
theorem left_mem {z : Comparison} (h : z ∈ all P) :
    left z ∈ matchesOf (P ×ˢ P) (ofPair z) := by
  obtain ⟨h₁,h₂,-⟩ := mem_comparisons.mp h
  exact mem_matchesOf.mpr ⟨mem_product.mpr ⟨(mem_offDiag.mp h₁).1,(mem_offDiag.mp h₂).1⟩,first z⟩

set_option maxHeartbeats 2000000 in
theorem right_mem {z : Comparison} (h : z ∈ all P) :
    right z ∈ matchesOf (P ×ˢ P) (ofPair z) := by
  obtain ⟨h₁,h₂,-⟩ := mem_comparisons.mp h
  exact mem_matchesOf.mpr ⟨mem_product.mpr ⟨(mem_offDiag.mp h₁).2.1,(mem_offDiag.mp h₂).2.1⟩,
    second (vec_ne_zero h₁)⟩

set_option maxHeartbeats 2000000 in
theorem motion_fibers (hs : S ⊆ all P) (hg : ∀ z ∈ S, ofPair z ∈ G)
    (E F : Motion → Finset Segment) (he : ∀ z ∈ S, left z ∈ E (ofPair z))
    (hf : ∀ z ∈ S, right z ∈ F (ofPair z)) :
    (S.card:ℝ) ≤ ∑ g ∈ G, pop (E g) g * pop (F g) g := by
  rw [card_eq_sum_card_fiberwise (s:=S) (t:=G) (f:=ofPair) hg,Nat.cast_sum]
  apply sum_le_sum
  intro g _
  unfold pop
  rw [← Nat.cast_mul,← card_product]
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun z => (left z,right z))
  · intro z hz
    obtain ⟨hz',rfl⟩ := mem_filter.mp hz
    have hz : z ∈ S := hz'
    exact mem_product.mpr ⟨mem_matchesOf.mpr ⟨he z hz,(mem_matchesOf.mp (left_mem (hs hz))).2⟩,
      mem_matchesOf.mpr ⟨hf z hz,(mem_matchesOf.mp (right_mem (hs hz))).2⟩⟩
  · intro z _ w _ h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    obtain ⟨ha,hb⟩ := Prod.mk.inj h₁
    obtain ⟨hc,hd⟩ := Prod.mk.inj h₂
    exact Prod.ext (Prod.ext ha hc) (Prod.ext hb hd)

set_option maxHeartbeats 2000000 in
theorem count_motions (hs : S ⊆ all P) :
    (S.card:ℝ) ≤ ∑ g ∈ S.image ofPair, mass P g ^ 2 := by
  have h := motion_fibers hs (G:=S.image ofPair) (fun _ hz => mem_image_of_mem _ hz)
    (fun _ => P ×ˢ P) (fun _ => P ×ˢ P)
    (fun _ hz => (mem_matchesOf.mp (left_mem (hs hz))).1)
    (fun _ hz => (mem_matchesOf.mp (right_mem (hs hz))).1)
  simpa only [pop_full,sq] using h

set_option maxHeartbeats 2000000 in
theorem SparseCount.marked (hC : SparseCount C) (hc : 0 ≤ C)
    (hH : 2 ≤ H) (hs : S ⊆ all P) (hg : ∀ z ∈ S, Middle P H (ofPair z))
    {ι : Type*} [DecidableEq ι] {I : Finset ι} (E : ι → Finset Segment)
    (hE : ∀ i ∈ I, E i ⊆ P ×ˢ P) (mark : Motion → ι)
    (hm : ∀ z ∈ S, mark (ofPair z) ∈ I ∧ left z ∈ E (mark (ofPair z)))
    (hsize : ∑ i ∈ I, (E i).card ≤ P.card^2)
    {δ : ℝ} (hd : 1/H ≤ δ^2) (hd' : 0 ≤ δ) (he : ∀ i ∈ I, ((E i).card:ℝ) ≤ (δ^2*P.card)^2) :
    (S.card:ℝ) ≤ 32*δ*C*P.card^3*L P.card := by
  let G := S.image ofPair
  have hG (g) (h : g ∈ G) : Middle P H g ∧ mark g ∈ I := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    exact ⟨hg z hz,(hm z hz).1⟩
  have h := motion_fibers hs (G:=G) (fun _ hz => mem_image_of_mem _ hz)
    (fun g => E (mark g)) (fun _ => P ×ˢ P) (fun z hz => (hm z hz).2)
    (fun _ hz => (mem_matchesOf.mp (right_mem (hs hz))).1)
  simp_rw [pop_full] at h
  have h₁ := hC.small_parts hc hH (fun g hg => (hG g hg).1) E hE mark
    (fun g hg => (hG g hg).2) hsize hd he
  have h₂ := hC.second hc (G:=G) (P:=P) (fun g hg => (hG g hg).1.unit)
    (fun g hg => (show 2 ≤ H^2 by nlinarith).trans (hG g hg).1.2.1)
  have hl := log_scale_nonneg P.card
  apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (by decide : (2:ℕ) ≠ 0)).mp
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) h 2).trans
  apply (sum_mul_sq_le_sq_mul_sq G (fun g => pop (E (mark g)) g) (mass P)).trans
  exact (mul_le_mul h₁ h₂ (sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)).trans_eq (by ring)

set_option maxHeartbeats 2000000 in
theorem image_scale (hs : S ⊆ all P) (g) (hg : g ∈ S.image ofPair) :
    ‖g.u‖ = 1 ∧ 2 ≤ mass P g := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
  exact ⟨unit (hs hz),by unfold mass; exact_mod_cast k_ge_two (hs hz)⟩

set_option maxHeartbeats 2000000 in
theorem SparseCount.energy_le (hC : SparseCount C) (hc : 0 ≤ C) (P : Finset ℂ) :
    (energy P:ℝ) ≤ 16*C*P.card^3*L P.card := by
  have ht := image_scale (Subset.refl (all P))
  exact (count_motions (Subset.refl (all P))).trans
    (hC.second hc (fun _ h => (ht _ h).1) (fun _ h => (ht _ h).2))

set_option maxHeartbeats 2000000 in
theorem SparseCount.cost_band (hC : SparseCount C) (hc : 0 ≤ C)
    (hs : S ⊆ all P) {l u : ℝ} (hl : 2 ≤ l) (hu : l ≤ u)
    (hg : ∀ z ∈ S, l ≤ mass P (ofPair z) ∧ mass P (ofPair z) ≤ u) :
    (S.card:ℝ) ≤ 8*(C*P.card^3)*(1+Real.log u-Real.log l) := by
  apply (count_motions hs).trans
  apply (hC.full_band hc (fun g h => (image_scale hs g h).1) hl hu _).1
  intro g h
  obtain ⟨z,hz,rfl⟩ := mem_image.mp h
  exact hg z hz

set_option maxHeartbeats 2000000 in
theorem SparseCount.outside (hC : SparseCount C) (hc : 0 ≤ C)
    (hH : 2 ≤ H) (hs : S ⊆ all P) (hg : ∀ z ∈ S, ¬Middle P H (ofPair z)) :
    (S.card:ℝ) ≤ 64*C*P.card^3*Real.log H := by
  have hh : 0 < H := by linarith
  have hl := (Real.log_two_gt_d9.trans_le (Real.log_le_log (by norm_num) hH))
  obtain he|⟨z,hz⟩ := S.eq_empty_or_nonempty
  · have : 0 ≤ Real.log H := by linarith
    rw [he,card_empty,Nat.cast_zero]
    positivity
  have hk (w) (hw : w ∈ S) : 2 ≤ mass P (ofPair w) := by
    unfold mass
    exact_mod_cast k_ge_two (hs hw)
  have hn := (hk z hz).trans (mass_le ..)
  have hn' : 0 < (P.card:ℝ) := by linarith
  let B (w : Comparison) := mass P (ofPair w) < H^2
  let l := max 2 ((P.card:ℝ)/H^2)
  have hl' : 2 ≤ l := le_max_left ..
  have hln : l ≤ P.card := max_le hn (div_le_self hn'.le (by nlinarith))
  have h1 := hC.cost_band hc ((filter_subset B S).trans hs) le_rfl
    (show 2 ≤ H^2 by nlinarith) (fun w h => ⟨hk w (mem_filter.mp h).1,(mem_filter.mp h).2.le⟩)
  have h2 := hC.cost_band hc ((filter_subset (fun w => ¬B w) S).trans hs) hl' hln (by
    intro w hw
    obtain ⟨hw',hb⟩ := mem_filter.mp hw
    refine ⟨max_le (hk _ hw') (le_of_not_ge fun he => ?_),mass_le ..⟩
    exact hg w hw' ⟨unit (hs hw'),le_of_not_gt hb,he⟩)
  have h3 := Real.log_le_log (show 0 < (P.card:ℝ)/H^2 by positivity)
    (show (P.card:ℝ)/H^2 ≤ l from le_max_right ..)
  rw [Real.log_div hn'.ne' (by positivity),Real.log_pow] at h3
  rw [Real.log_pow] at h1
  push_cast at h1 h3
  rw [← card_filter_add_card_filter_not (s:=S) B,Nat.cast_add]
  apply (add_le_add h1 h2).trans
  have h4 : (1+2*Real.log H-Real.log 2)+(1+Real.log P.card-Real.log l) ≤ 8*Real.log H :=
    by linarith [Real.log_two_gt_d9]
  linarith only [mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 8*(C*P.card^3))]

end Erdos89.Motion
end
end


/- CrossEnergy -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Motion

variable {A B P : Finset ℂ} {G : Finset Motion} {C : ℝ}

set_option maxHeartbeats 2000000 in
def cross (A B : Finset ℂ) : Finset Comparison :=
  (A.offDiag ×ˢ B.offDiag).filter fun z => lengthOf z.1 = lengthOf z.2

set_option maxHeartbeats 2000000 in
theorem mem_cross {z : Comparison} :
    z ∈ cross A B ↔ z.1 ∈ A.offDiag ∧ z.2 ∈ B.offDiag ∧ lengthOf z.1 = lengthOf z.2 := by
  simp [cross,and_assoc]

set_option maxHeartbeats 2000000 in
theorem cross_cs (A B : Finset ℂ) :
    (cross A B).card ^ 2 ≤ energy A * energy B := by
  let S := distanceSet A ∪ distanceSet B
  have ha : ∀ p ∈ A.offDiag, lengthOf p ∈ S :=
    fun _ h => mem_union_left _ (mem_image_of_mem _ h)
  have hb : ∀ p ∈ B.offDiag, lengthOf p ∈ S :=
    fun _ h => mem_union_right _ (mem_image_of_mem _ h)
  let f := fun z : Comparison => lengthOf z.1
  have hf : Set.MapsTo f ↑(cross A B) (↑S : Set ℝ) := fun _ h => ha _ (mem_cross.mp h).1
  have he (d : ℝ) : ((cross A B).filter (fun z => f z = d)) =
      (A.offDiag.filter (fun p => lengthOf p = d)) ×ˢ
        B.offDiag.filter (fun p => lengthOf p = d) := by
    ext z
    simp only [mem_filter,mem_cross,mem_product,f]
    grind
  unfold energy
  rw [comparisons_card ha,comparisons_card hb,card_eq_sum_card_fiberwise hf]
  simp_rw [he,card_product]
  exact sum_mul_sq_le_sq_mul_sq S _ _

set_option maxHeartbeats 2000000 in
theorem matches_cross (A B : Finset ℂ) (g : Motion) (hg : ‖g.u‖ = 1) :
    (matchesOf (A ×ˢ B) g).offDiag.card ≤
      ((cross A B).filter fun z => ofPair z = g).card := by
  apply card_le_card_of_injOn (fun z => (left z,right z))
  · rintro ⟨⟨x,u⟩,⟨y,v⟩⟩ hz
    obtain ⟨h₁,h₂,hne⟩ := mem_offDiag.mp hz
    obtain ⟨h₁,e₁⟩ := mem_matchesOf.mp h₁
    obtain ⟨h₂,e₂⟩ := mem_matchesOf.mp h₂
    change g.act x = u at e₁
    change g.act y = v at e₂
    subst u v
    have hx : x ≠ y := fun h => hne (by simp [h])
    have hxy : (x,y) ∈ A.offDiag :=
      mem_offDiag.mpr ⟨(mem_product.mp h₁).1,(mem_product.mp h₂).1,hx⟩
    apply mem_filter.mpr
    refine ⟨mem_cross.mpr ⟨hxy,mem_offDiag.mpr ⟨(mem_product.mp h₁).2,
      (mem_product.mp h₂).2,(isometry hg).injective.ne hx⟩,(isometry hg).dist_eq x y |>.symm⟩,?_⟩
    apply eq_of_agree hx
    · exact first ((x,y),(g.act x,g.act y))
    · exact second (z:=((x,y),(g.act x,g.act y))) (vec_ne_zero hxy)
  · intro z _ w _ h
    exact congrArg (fun z => (left z,right z)) h

set_option maxHeartbeats 2000000 in
theorem cross_moment (A B : Finset ℂ) (hu : ∀ g ∈ G, ‖g.u‖ = 1) :
    (∑ g ∈ G, if 2 ≤ pop (A ×ˢ B) g then pop (A ×ˢ B) g ^ 2 else 0) ≤
      2 * ((cross A B).card:ℝ) := by
  have ht := card_eq_sum_card_fiberwise (s := cross A B) (f := ofPair)
    (t:= G ∪ (cross A B).image ofPair) (fun z h => mem_union_right _ (mem_image_of_mem _ h))
  rw [ht,Nat.cast_sum,mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_union_left (s₂ := (cross A B).image ofPair))
    (fun _ _ _ => by positivity))
  apply sum_le_sum
  intro g h
  have h' := matches_cross A B g (hu g h)
  rw [offDiag_card] at h'
  unfold pop
  split
  · rename_i hj
    have hj' : 2 ≤ (matchesOf (A ×ˢ B) g).card := by exact_mod_cast hj
    exact_mod_cast (show (matchesOf (A ×ˢ B) g).card ^ 2 ≤
      2 * ((cross A B).filter fun z => ofPair z = g).card by
        rw [sq]
        have hm := Nat.mul_le_mul_left (matchesOf (A ×ˢ B) g).card hj'
        omega)
  positivity

set_option maxHeartbeats 2000000 in
theorem SparseCount.energy_sub (hC : SparseCount C) (hc : 0 ≤ C) (ha : A ⊆ P) :
    (energy A:ℝ) ≤ 16*C*A.card^3*L P.card := by
  apply (hC.energy_le hc A).trans
  by_cases h : 1 ≤ A.card
  · exact mul_le_mul_of_nonneg_left (L_mono h (card_le_card ha)) (by positivity)
  have h' : A.card = 0 := by omega
  simp [h']

set_option maxHeartbeats 2000000 in
theorem SparseCount.cross_bound (hC : SparseCount C) (hc : 0 ≤ C)
    (ha : A ⊆ P) (hb : B ⊆ P) :
    ((cross A B).card:ℝ) ≤
      16*C*L P.card * ((A.card:ℝ)*B.card) * Real.sqrt ((A.card:ℝ)*B.card) := by
  have hl := log_scale_nonneg P.card
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (2:ℕ) ≠ 0)).mp
  apply le_trans (b := (energy A:ℝ) * energy B)
  · exact_mod_cast cross_cs A B
  apply (mul_le_mul (hC.energy_sub hc ha) (hC.energy_sub hc hb) (by positivity) (by positivity)).trans_eq
  rw [mul_pow _ (Real.sqrt _),Real.sq_sqrt (by positivity)]
  ring

set_option maxHeartbeats 2000000 in
def charge (A B : Finset ℂ) (g : Motion) : ℝ :=
  (if 2 ≤ pop (A ×ˢ B) g then pop (A ×ˢ B) g ^ 2 else 0) /
    Real.sqrt ((A.card:ℝ)*B.card)

set_option maxHeartbeats 2000000 in
theorem charge_nonneg (A B : Finset ℂ) (g : Motion) : 0 ≤ charge A B g := by
  unfold charge
  split <;> positivity

set_option maxHeartbeats 2000000 in
theorem SparseCount.charge_le (hC : SparseCount C) (hc : 0 ≤ C)
    (ha : A ⊆ P) (hb : B ⊆ P) (hu : ∀ g ∈ G, ‖g.u‖ = 1) :
    (∑ g ∈ G, charge A B g) ≤ 32*C*L P.card * ((A.card:ℝ)*B.card) := by
  unfold charge
  rw [← sum_div]
  have hl := log_scale_nonneg P.card
  by_cases h : (A.card:ℝ) * B.card = 0
  · simp [h]
  rw [div_le_iff₀ (Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm h)))]
  linarith [cross_moment A B hu,hC.cross_bound hc ha hb]

end Erdos89.Motion
end
end


/- Cells -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89
open Motion

structure Cells (ι κ : Type*) where
  U : Finset ℂ
  X : ℂ → ι
  Y : ℂ → κ

namespace Cells

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (d : Cells ι κ)
variable {P : Finset ℂ} {C b T : ℝ} {G : Finset Motion} {g : Motion} {c : ι × κ}

set_option maxHeartbeats 2000000 in
def src (i : ι) := d.U.filter fun x => d.X x = i
set_option maxHeartbeats 2000000 in
def tgt (j : κ) := d.U.filter fun x => d.Y x = j
set_option maxHeartbeats 2000000 in
def rows := d.U.image d.X
set_option maxHeartbeats 2000000 in
def cols := d.U.image d.Y
set_option maxHeartbeats 2000000 in
def labels (a : Segment) := (d.X a.1, d.Y a.2)
set_option maxHeartbeats 2000000 in
def rect (c : ι × κ) := d.src c.1 ×ˢ d.tgt c.2
set_option maxHeartbeats 2000000 in
def sizeX (i : ι) := ((d.src i).card:ℝ)
set_option maxHeartbeats 2000000 in
def sizeY (j : κ) := ((d.tgt j).card:ℝ)
set_option maxHeartbeats 2000000 in
def area (c : ι × κ) := d.sizeX c.1 * d.sizeY c.2
set_option maxHeartbeats 2000000 in
def hits (g : Motion) := matchesOf (d.U ×ˢ d.U) g
set_option maxHeartbeats 2000000 in
def edges (g : Motion) := (d.hits g).image d.labels
set_option maxHeartbeats 2000000 in
def count (g : Motion) (c : ι × κ) := pop (d.rect c) g
set_option maxHeartbeats 2000000 in
def volume (g : Motion) := ∑ c ∈ d.edges g, d.area c
set_option maxHeartbeats 2000000 in
def cost (g : Motion) := ∑ c ∈ d.edges g, charge (d.src c.1) (d.tgt c.2) g

omit [DecidableEq κ] in
set_option maxHeartbeats 2000000 in
theorem sum_sizeX : ∑ i ∈ d.rows, d.sizeX i = (d.U.card : ℝ) := by
  unfold sizeX src rows
  rw [← Nat.cast_sum, ← card_eq_sum_card_fiberwise (fun _ hx => mem_image_of_mem _ hx)]

omit [DecidableEq ι] in
set_option maxHeartbeats 2000000 in
theorem sum_sizeY : ∑ j ∈ d.cols, d.sizeY j = (d.U.card : ℝ) := by
  unfold sizeY tgt cols
  rw [← Nat.cast_sum, ← card_eq_sum_card_fiberwise (fun _ hx => mem_image_of_mem _ hx)]

set_option maxHeartbeats 2000000 in
theorem sum_area : ∑ c ∈ d.rows ×ˢ d.cols, d.area c = (d.U.card : ℝ)^2 := by
  rw [sum_product]
  simp only [area, ← mul_sum, d.sum_sizeY, ← sum_mul, d.sum_sizeX,sq]

omit [DecidableEq κ] in
set_option maxHeartbeats 2000000 in
theorem sizeX_pos {i : ι} (hi : i ∈ d.rows) : 0 < d.sizeX i := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩)

omit [DecidableEq ι] in
set_option maxHeartbeats 2000000 in
theorem sizeY_pos {j : κ} (hj : j ∈ d.cols) : 0 < d.sizeY j := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩)

set_option maxHeartbeats 2000000 in
theorem area_nonneg (c) : 0 ≤ d.area c := by unfold area sizeX sizeY; positivity
set_option maxHeartbeats 2000000 in
theorem volume_nonneg (g) : 0 ≤ d.volume g := sum_nonneg (fun c _ => d.area_nonneg c)
set_option maxHeartbeats 2000000 in
theorem cost_nonneg (g) : 0 ≤ d.cost g := sum_nonneg (fun _ _ => charge_nonneg ..)
set_option maxHeartbeats 2000000 in
theorem count_nonneg (g c) : 0 ≤ d.count g c := by unfold count pop; positivity

set_option maxHeartbeats 2000000 in
theorem edges_sub (g : Motion) : d.edges g ⊆ d.rows ×ˢ d.cols := by
  intro c h
  obtain ⟨a,ha,rfl⟩ := mem_image.mp h
  obtain ⟨hx,hy⟩ := mem_product.mp (mem_matchesOf.mp ha).1
  exact mem_product.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hy⟩

set_option maxHeartbeats 2000000 in
theorem pos_of_edge (hc : c ∈ d.edges g) : 0 < d.sizeX c.1 ∧ 0 < d.sizeY c.2 := by
  obtain ⟨hx,hy⟩ := mem_product.mp (d.edges_sub g hc)
  exact ⟨d.sizeX_pos hx,d.sizeY_pos hy⟩

set_option maxHeartbeats 2000000 in
theorem mem_rect {a : Segment} : a ∈ d.rect c ↔ a ∈ d.U ×ˢ d.U ∧ d.labels a = c := by
  simp [rect,src,tgt,labels,Prod.ext_iff,and_assoc,and_left_comm]

set_option maxHeartbeats 2000000 in
theorem hits_fiber (g c) :
    (d.hits g).filter (fun a => d.labels a = c) = matchesOf (d.rect c) g := by
  ext a
  simp only [hits,mem_filter,mem_matchesOf,mem_rect]
  tauto

set_option maxHeartbeats 2000000 in
theorem count_pos (h : c ∈ d.edges g) : 0 < d.count g c := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp h
  unfold count pop
  rw [← hits_fiber]
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩)

set_option maxHeartbeats 2000000 in
theorem sum_count (g : Motion) : ∑ c ∈ d.edges g, d.count g c = ((d.hits g).card:ℝ) := by
  simp only [count,pop,← hits_fiber,edges]
  rw [← Nat.cast_sum, ← card_eq_sum_card_fiberwise (fun _ hx => mem_image_of_mem _ hx)]

set_option maxHeartbeats 2000000 in
theorem cost_bound (hC : SparseCount C) (hc : 0 ≤ C)
    (hd : d.U ⊆ P) (hu : ∀ g ∈ G, ‖g.u‖ = 1) :
    (∑ g ∈ G, d.cost g) ≤ 32 * C * L P.card * (P.card:ℝ)^2 := by
  apply le_trans (b := ∑ g ∈ G, ∑ c ∈ d.rows ×ˢ d.cols, charge (d.src c.1) (d.tgt c.2) g)
  · exact sum_le_sum fun g _ => sum_le_sum_of_subset_of_nonneg
      (d.edges_sub g) (fun _ _ _ => charge_nonneg ..)
  rw [sum_comm]
  have hl := log_scale_nonneg P.card
  apply le_trans (b := 32 * C * L P.card * (d.U.card:ℝ)^2)
  · rw [← sum_area, mul_sum]
    exact sum_le_sum fun c _ => hC.charge_le hc
      ((filter_subset _ _).trans hd) ((filter_subset _ _).trans hd) hu
  gcongr

end Cells
end Erdos89
end
end


/- Valence -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89
open Motion

set_option maxHeartbeats 2000000 in
theorem sum_fiber_bound {α β : Type*} [DecidableEq β] {S : Finset α} {B : Finset β}
    {f : α → β} (hf : ∀ x ∈ S, f x ∈ B) {w : α → ℝ} {v : β → ℝ}
    (h : ∀ y ∈ B, ∑ x ∈ S with f x = y, w x ≤ v y) :
    ∑ x ∈ S, w x ≤ ∑ y ∈ B, v y := by
  rw [← sum_fiberwise_of_maps_to hf w]
  exact sum_le_sum h

set_option maxHeartbeats 2000000 in
theorem sum_weight_le {α β : Type*} [DecidableEq β] {S : Finset α} {B : Finset β}
    {f : α → β} (hf : ∀ x ∈ S, f x ∈ B) {b : ℝ}
    (hb : ∀ y ∈ B, ((S.filter fun x => f x = y).card:ℝ) ≤ b)
    (v : β → ℝ) (hv : ∀ i ∈ B, 0 ≤ v i) :
    ∑ x ∈ S, v (f x) ≤ b * ∑ y ∈ B, v y := by
  rw [← sum_fiberwise_of_maps_to' hf v, mul_sum]
  apply sum_le_sum
  intro y hy
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hb y hy) (hv y hy)

namespace Cells

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (d : Cells ι κ)
variable {P : Finset ℂ} {C b T : ℝ} {G : Finset Motion} {g : Motion} {c : ι × κ}

structure Valence (b : ℝ) (g : Motion) : Prop where
  row : ∀ i ∈ d.rows, (((d.edges g).filter fun c => c.1 = i).card:ℝ) ≤ b
  col : ∀ j ∈ d.cols, (((d.edges g).filter fun c => c.2 = j).card:ℝ) ≤ b

variable {d}

set_option maxHeartbeats 2000000 in
theorem Valence.sizeX (h : d.Valence b g) :
    ∑ c ∈ d.edges g, d.sizeX c.1 ≤ b*d.U.card := by
  have t := sum_weight_le (f := Prod.fst)
    (fun c hc => (mem_product.mp (d.edges_sub g hc)).1) h.row d.sizeX
    (fun _ hi => (d.sizeX_pos hi).le)
  rwa [sum_sizeX] at t

set_option maxHeartbeats 2000000 in
theorem Valence.sizeY (h : d.Valence b g) :
    ∑ c ∈ d.edges g, d.sizeY c.2 ≤ b*d.U.card := by
  have t := sum_weight_le (f := Prod.snd)
    (fun c hc => (mem_product.mp (d.edges_sub g hc)).2) h.col d.sizeY
    (fun _ hi => (d.sizeY_pos hi).le)
  rwa [sum_sizeY] at t

set_option maxHeartbeats 2000000 in
theorem Valence.card (h : d.Valence b g) : ((d.edges g).card:ℝ) ≤ b*d.rows.card := by
  simpa using sum_weight_le (f := Prod.fst)
    (fun c hc => (mem_product.mp (d.edges_sub g hc)).1) h.row
    (fun _ => 1) (fun _ _ => zero_le_one)

variable (d)

structure Regular (P : Finset ℂ) (T : ℝ) (g : Motion) (c : ι × κ) : Prop where
  loX : mass P g * d.sizeX c.1 ≤ d.count g c * P.card * T
  loY : mass P g * d.sizeY c.2 ≤ d.count g c * P.card * T
  hi : d.count g c * P.card ≤ mass P g * T * Real.sqrt (d.area c)
  coverage : (P.card:ℝ) * d.sizeX c.1 ≤ T^4 * d.volume g

variable {d}

set_option maxHeartbeats 2000000 in
theorem Regular.compare_of_bounds {n k l a y T : ℝ} (hk : 0 < k)
    (ha : 0 < a) (hy : 0 < y) (ht : 1 ≤ T)
    (h₁ : k * a ≤ l * n * T) (h₂ : k * y ≤ l*n*T)
    (h₃ : l*n ≤ k*T*Real.sqrt (a*y)) :
    a ≤ T^4*y ∧ y ≤ T^4*a ∧ l*n ≤ k*T^3*a ∧ l*n ≤ k*T^3*y := by
  have ht' : 0 < T := by linarith
  have h (x : ℝ) (hx : k*x ≤ l*n*T) : x ≤ T^2 * Real.sqrt (a*y) := by
    apply le_of_mul_le_mul_left _ hk
    exact (hx.trans (mul_le_mul_of_nonneg_right h₃ ht'.le)).trans_eq (by ring)
  have hsq (x : ℝ) (hx' : 0 < x) (hx : k*x ≤ l*n*T) :
      x^2 ≤ T^4 * (a*y) := by
    apply (pow_le_pow_left₀ hx'.le (h x hx) 2).trans_eq
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    ring
  have he : a ≤ T^4*y := le_of_mul_le_mul_left (by linarith [hsq a ha h₁]) ha
  have he' : y ≤ T^4*a := le_of_mul_le_mul_left (by linarith [hsq y hy h₂]) hy
  have hit (x : ℝ) (hx : 0 < x) (hxy : a*y ≤ T^4*x^2) :
      l*n ≤ k*T^3*x := by
    have hq : Real.sqrt (a*y) ≤ T^2*x :=
      Real.sqrt_le_iff.mpr ⟨by positivity,hxy.trans_eq (by ring)⟩
    exact (h₃.trans (mul_le_mul_of_nonneg_left hq (by positivity))).trans_eq (by ring)
  exact ⟨he,he',hit a ha (by linarith [mul_le_mul_of_nonneg_left he' ha.le]),
    hit y hy (by linarith [mul_le_mul_of_nonneg_right he hy.le])⟩

set_option maxHeartbeats 2000000 in
theorem Regular.compare (hr : d.Regular P T g c) (hk : 0 < mass P g) (ht : 1 ≤ T)
    (he : c ∈ d.edges g) :
    d.sizeX c.1 ≤ T^4*d.sizeY c.2 ∧ d.sizeY c.2 ≤ T^4*d.sizeX c.1 ∧
    d.count g c * P.card ≤ mass P g * T^3*d.sizeX c.1 ∧
    d.count g c * P.card ≤ mass P g * T^3*d.sizeY c.2 :=
  Regular.compare_of_bounds hk (d.pos_of_edge he).1 (d.pos_of_edge he).2 ht hr.loX hr.loY hr.hi

end Cells
end Erdos89
end
end


/- LabelWeights -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89
open Motion

variable {α β γ : Type*} [DecidableEq β] [DecidableEq γ]

set_option maxHeartbeats 2000000 in
def freq (A : Finset α) (f : α → β) (y : β) : ℝ := (A.filter fun x => f x = y).card

set_option maxHeartbeats 2000000 in
theorem freq_sum {A : Finset α} {B : Finset β} {f : α → β}
    (h : ∀ x ∈ A, f x ∈ B) : ∑ y ∈ B, freq A f y = (A.card:ℝ) := by
  unfold freq
  rw [← Nat.cast_sum,← card_eq_sum_card_fiberwise h]

set_option maxHeartbeats 2000000 in
theorem freq_nonneg (A : Finset α) (f : α → β) (y : β) : 0 ≤ freq A f y :=
  Nat.cast_nonneg _

set_option maxHeartbeats 2000000 in
theorem freq_at {A : Finset α} {f : α → β} {x : α} (h : x ∈ A) :
    0 < freq A f (f x) :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨x,mem_filter.mpr ⟨h,rfl⟩⟩)

set_option maxHeartbeats 2000000 in
theorem freq_comp {A : Finset α} {B : Finset β} {f : α → β}
    (h : ∀ x ∈ A, f x ∈ B) (g : β → γ) (z : γ) :
    freq A (g ∘ f) z = ∑ y ∈ B with g y = z, freq A f y := by
  let S := A.filter fun x => g (f x) = z
  have hh : ∀ x ∈ S, f x ∈ B.filter fun y => g y = z := by
    intro x hx
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨h _ ha,hb⟩
  change (S.card : ℝ) = _
  rw [← freq_sum hh]
  apply sum_congr rfl
  intro y hy
  have h' := (mem_filter.mp hy).2
  have he : (S.filter fun x => f x = y) = (A.filter fun x => f x = y) := by
    ext x
    simp only [S,mem_filter]
    grind
  simp only [freq,he]

set_option maxHeartbeats 2000000 in
theorem freq_prod {δ : Type*} (A : Finset α) (D : Finset δ) (f : α → β)
    (g : δ → γ) (z : β × γ) :
    freq (A ×ˢ D) (Prod.map f g) z = freq A f z.1 * freq D g z.2 := by
  have h : ((A ×ˢ D).filter fun x => Prod.map f g x = z) =
      (A.filter fun x => f x = z.1) ×ˢ (D.filter fun x => g x = z.2) := by
    ext x
    simp [Prod.ext_iff,and_assoc,and_left_comm]
  rw [freq,h,card_product,Nat.cast_mul]
  rfl

set_option maxHeartbeats 2000000 in
theorem freq_pair_bound {δ : Type*} {A : Finset α} {D : Finset δ} {B : Finset β}
    {f : α → β} {g : δ → β} (hf : ∀ a ∈ A, f a ∈ B) (hg : ∀ a ∈ D, g a ∈ B)
    {n k : ℝ} (hn : 0 ≤ n) (hk : 0 ≤ k)
    (he : ∀ y ∈ B, freq A f y * n ≤ k * freq D g y) (l : β × β → γ) (z : γ) :
    freq (A ×ˢ A) (l ∘ Prod.map f f) z * n^2 ≤
      k^2 * freq (D ×ˢ D) (l ∘ Prod.map g g) z := by
  have h₁ : ∀ p ∈ A ×ˢ A, Prod.map f f p ∈ B ×ˢ B := by
    intro p h
    exact mem_product.mpr ⟨hf _ (mem_product.mp h).1,hf _ (mem_product.mp h).2⟩
  have h₂ : ∀ p ∈ D ×ˢ D, Prod.map g g p ∈ B ×ˢ B := by
    intro p h
    exact mem_product.mpr ⟨hg _ (mem_product.mp h).1,hg _ (mem_product.mp h).2⟩
  rw [freq_comp h₁, freq_comp h₂,sum_mul,mul_sum]
  apply sum_le_sum
  intro p h
  rw [freq_prod,freq_prod]
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp h).1
  have hx := mul_le_mul (he _ ha) (he _ hb)
    (mul_nonneg (freq_nonneg ..) hn) (mul_nonneg hk (freq_nonneg ..))
  linarith

end Erdos89
end
end


/- Irregular -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89
open Motion

namespace Cells

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (d : Cells ι κ)
variable {P : Finset ℂ} {C b T : ℝ} {G : Finset Motion} {g : Motion} {c : ι × κ}

variable {d}

set_option maxHeartbeats 2000000 in
theorem high_cost (ht : 1 ≤ T)
    (hi : mass P g*T*Real.sqrt (d.area c) < d.count g c*P.card)
    (he : 0 < d.area c) :
    d.count g c * mass P g * T ≤
      mass P g * T + P.card * charge (d.src c.1) (d.tgt c.2) g := by
  have h₀ := d.count_nonneg g c
  have hk : 0 ≤ mass P g := by unfold mass; positivity
  have hp : 0 < T := by linarith
  by_cases hj : 2 ≤ d.count g c
  · apply le_add_of_nonneg_of_le (by positivity)
    change _ ≤ (P.card:ℝ) * ((if 2 ≤ d.count g c then d.count g c ^ 2 else 0) / Real.sqrt (d.area c))
    rw [if_pos hj,← mul_div_assoc,le_div_iff₀ (Real.sqrt_pos.mpr he)]
    linarith [mul_le_mul_of_nonneg_left hi.le h₀]
  · have hj' : d.count g c ≤ 1 := by
      unfold count pop at hj ⊢
      push Not at hj
      have h : (matchesOf (d.rect c) g).card < 2 := by exact_mod_cast hj
      exact_mod_cast (show (matchesOf (d.rect c) g).card ≤ 1 by omega)
    have hch := charge_nonneg (d.src c.1) (d.tgt c.2) g
    have hx := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hj' hk) hp.le
    rw [one_mul] at hx
    exact le_add_of_le_of_nonneg hx (by positivity)

set_option maxHeartbeats 2000000 in
theorem bad_coverage (ht : 1 ≤ T) (he : c ∈ d.edges g)
    (hv : T^4*d.volume g < P.card * d.sizeX c.1)
    (hi : d.count g c * P.card ≤ mass P g * T^3*d.sizeY c.2) :
    d.count g c * mass P g * T ≤ (mass P g)^2 * (d.area c / d.volume g) := by
  have ha : 0 < d.area c := mul_pos (d.pos_of_edge he).1 (d.pos_of_edge he).2
  have hv' : 0 < d.volume g :=
    ha.trans_le (single_le_sum (fun z _ => d.area_nonneg z) he)
  have hp : 0 < T := by linarith
  have hk : 0 ≤ mass P g := by unfold mass; positivity
  have hl := d.count_nonneg g c
  have hx := (d.pos_of_edge he).1
  rw [← mul_div_assoc,le_div_iff₀ hv']
  apply le_of_mul_le_mul_left _ (show 0 < T^3 by positivity)
  unfold area
  calc
    _ = d.count g c * mass P g * (T^4*d.volume g) := by ring
    _ ≤ d.count g c * mass P g * (P.card * d.sizeX c.1) :=
        mul_le_mul_of_nonneg_left hv.le (by positivity)
    _ = (d.count g c * P.card) * (mass P g * d.sizeX c.1) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ mass P g * d.sizeX c.1)).trans_eq
      (by ring)

set_option maxHeartbeats 2000000 in
theorem irregular_one (ht : 1 ≤ T) (hn : 0 < P.card) (hk : 0 < mass P g)
    (he : c ∈ d.edges g) (h : ¬d.Regular P T g c) :
    d.count g c * mass P g * T ≤
      (mass P g)^2/P.card * (d.sizeX c.1 + d.sizeY c.2) +
        (mass P g * T + P.card * charge (d.src c.1) (d.tgt c.2) g) +
        (mass P g)^2 * (d.area c / d.volume g) := by
  have hn' : (0:ℝ) < P.card := by exact_mod_cast hn
  have hp : 0 < T := by linarith
  obtain ⟨hx,hy⟩ := d.pos_of_edge he
  have ha : 0 < d.area c := mul_pos hx hy
  have hv := d.volume_nonneg g
  have hch := charge_nonneg (d.src c.1) (d.tgt c.2) g
  by_cases hi : d.count g c*P.card ≤ mass P g*T*Real.sqrt (d.area c)
  · by_cases hxy : mass P g * d.sizeX c.1 ≤ d.count g c*P.card*T ∧
        mass P g * d.sizeY c.2 ≤ d.count g c*P.card*T
    · have hs := Regular.compare_of_bounds hk hx hy ht hxy.1 hxy.2 hi
      exact le_add_of_nonneg_of_le (by positivity)
        (bad_coverage ht he (lt_of_not_ge fun hv => h ⟨hxy.1,hxy.2,hi,hv⟩) hs.2.2.2)
    · apply le_add_of_le_of_nonneg _ (by positivity)
      apply le_add_of_le_of_nonneg _ (by positivity)
      have hw : d.count g c * P.card * T ≤ mass P g * (d.sizeX c.1 + d.sizeY c.2) := by
        by_contra! hgt
        exact hxy ⟨by nlinarith,by nlinarith⟩
      rw [div_mul_eq_mul_div,le_div_iff₀ hn']
      linarith [mul_le_mul_of_nonneg_left hw hk.le]
  · exact le_add_of_le_of_nonneg
      (le_add_of_nonneg_of_le (by positivity) (high_cost ht (lt_of_not_ge hi) ha)) (by positivity)

end Cells
end Erdos89
end
end


/- BadCells -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89
open Motion

namespace Cells

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (d : Cells ι κ)
variable {P : Finset ℂ} {C b T : ℝ} {G : Finset Motion} {g : Motion} {c : ι × κ}

set_option maxHeartbeats 2000000 in
def rejects (P : Finset ℂ) (T : ℝ) (g : Motion) :=
  (d.hits g).filter fun a => ¬d.Regular P T g (d.labels a)

set_option maxHeartbeats 2000000 in
theorem rejects_size (P : Finset ℂ) (T : ℝ) (g : Motion) :
    ((d.rejects P T g).card:ℝ) =
      ∑ c ∈ d.edges g with ¬d.Regular P T g c, d.count g c := by
  let S := (d.edges g).filter fun c => ¬d.Regular P T g c
  have h : Set.MapsTo d.labels ↑(d.rejects P T g) (↑S : Set (ι × κ)) := by
    intro a ha
    obtain ⟨hx,hy⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_image_of_mem _ hx,hy⟩
  rw [card_eq_sum_card_fiberwise h,Nat.cast_sum]
  apply sum_congr rfl
  intro c hc
  unfold count pop
  rw [← hits_fiber]
  have hn := (mem_filter.mp hc).2
  congr 2
  ext z
  simp only [rejects,mem_filter]
  grind

variable {d}

set_option maxHeartbeats 2000000 in
theorem sum_irregular (ht : 1 ≤ T) (hn : 0 < P.card) (hk : 0 < mass P g) :
    ((d.rejects P T g).card:ℝ) * mass P g * T ≤
      (mass P g)^2/P.card * ((∑ c ∈ d.edges g, d.sizeX c.1) + ∑ c ∈ d.edges g, d.sizeY c.2) +
        (((d.edges g).card:ℝ) * (mass P g * T) + P.card * d.cost g) +
        (mass P g)^2 * (d.volume g / d.volume g) := by
  rw [rejects_size,← sum_add_distrib,mul_sum,cost,mul_sum]
  conv_rhs =>
    arg 1
    arg 2
    arg 1
    rw [← nsmul_eq_mul,← sum_const]
  conv_rhs =>
    arg 2
    arg 2
    arg 1
    unfold volume
  rw [sum_div,mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib,
    sum_mul,sum_mul]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun c => ¬d.Regular P T g c) _) ?_)
  · apply sum_le_sum
    intro c h
    obtain ⟨hc,hb⟩ := mem_filter.mp h
    exact irregular_one ht hn hk hc hb
  · intro c h _
    have ht' : 0 < T := by linarith
    have hv := d.volume_nonneg g
    have ha := d.area_nonneg c
    have hch := charge_nonneg (d.src c.1) (d.tgt c.2) g
    obtain ⟨hx,hy⟩ := d.pos_of_edge h
    positivity

set_option maxHeartbeats 2000000 in
theorem rejects_le (ht : 1 ≤ T) (hb : 1 ≤ b) (hn : 0 < P.card) (hd : d.U ⊆ P)
    (hk : 0 < mass P g) (h : d.Valence b g) (hr : b*d.rows.card*T ≤ mass P g) :
    ((d.rejects P T g).card:ℝ) * mass P g * T ≤
      4*b*(mass P g)^2 + P.card * d.cost g := by
  have h₀ : 0 < T := by linarith
  have h₁ : 0 < b := by linarith
  have hn' : (0:ℝ) < P.card := by exact_mod_cast hn
  have hs : b*d.U.card ≤ b*P.card :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hd)) h₁.le
  have hx := h.sizeX.trans hs
  have hy := h.sizeY.trans hs
  have hi : (mass P g)^2/P.card * ((∑ c ∈ d.edges g, d.sizeX c.1) +
      ∑ c ∈ d.edges g, d.sizeY c.2) ≤ 2*b*(mass P g)^2 := by
    apply (mul_le_mul_of_nonneg_left (add_le_add hx hy) (by positivity : 0 ≤ mass P g ^ 2 / P.card)).trans_eq
    field_simp
    ring
  have hj : ((d.edges g).card:ℝ) * (mass P g * T) ≤ (mass P g)^2 := by
    have h' := (mul_le_mul_of_nonneg_right h.card h₀.le).trans hr
    linarith [mul_le_mul_of_nonneg_left h' hk.le]
  have hq : d.volume g / d.volume g ≤ 1 := div_self_le_one _
  apply (sum_irregular ht hn hk).trans
  linarith [mul_le_mul_of_nonneg_left hq (sq_nonneg (mass P g)),
    mul_le_mul_of_nonneg_right hb (sq_nonneg (mass P g))]

end Cells
end Erdos89
end
end


/- Rejected -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89
open Motion

namespace Motion

set_option maxHeartbeats 2000000 in
def opposite (z : Comparison) : Comparison := (z.1,z.2.swap)

set_option maxHeartbeats 2000000 in
def backwards (z : Comparison) : Comparison := (z.1.swap,z.2.swap)

set_option maxHeartbeats 2000000 in
theorem opposite_mem {P : Finset ℂ} {z : Comparison} (h : z ∈ all P) :
    opposite z ∈ all P := by
  obtain ⟨ha,hb,he⟩ := mem_comparisons.mp h
  obtain ⟨hx,hy,hn⟩ := mem_offDiag.mp hb
  exact mem_comparisons.mpr ⟨ha,mem_offDiag.mpr ⟨hy,hx,hn.symm⟩,he.trans (dist_comm _ _)⟩

set_option maxHeartbeats 2000000 in
theorem backwards_mem {P : Finset ℂ} {z : Comparison} (h : z ∈ all P) :
    backwards z ∈ all P := by
  obtain ⟨ha,hb,he⟩ := mem_comparisons.mp (opposite_mem h)
  obtain ⟨hx,hy,hn⟩ := mem_offDiag.mp ha
  exact mem_comparisons.mpr ⟨mem_offDiag.mpr ⟨hy,hx,hn.symm⟩,hb,(dist_comm _ _).trans he⟩

set_option maxHeartbeats 2000000 in
theorem backwards_motion {P : Finset ℂ} {z : Comparison} (h : z ∈ all P) :
    ofPair (backwards z) = ofPair z := by
  apply eq_of_agree (mem_offDiag.mp (mem_comparisons.mp h).1).2.2
  · exact (second (vec_ne_zero (mem_comparisons.mp (backwards_mem h)).1)).trans (first z).symm
  · exact (first (backwards z)).trans (second (vec_ne_zero (mem_comparisons.mp h).1)).symm

set_option maxHeartbeats 2000000 in
theorem opposite_injective : Function.Injective opposite :=
  Function.LeftInverse.injective (f := opposite) (g := opposite) (fun _ => rfl)

set_option maxHeartbeats 2000000 in
theorem backwards_injective : Function.Injective backwards :=
  Function.LeftInverse.injective (f := backwards) (g := backwards) (fun _ => rfl)

end Motion

namespace Cells

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (d : Cells ι κ)
variable {P : Finset ℂ} {C b T : ℝ} {G : Finset Motion} {g : Motion} {c : ι × κ}

set_option maxHeartbeats 2000000 in
def Ready (P : Finset ℂ) (b T : ℝ) (g : Motion) : Prop :=
  d.Valence b g ∧ b*d.rows.card*T ≤ mass P g

set_option maxHeartbeats 2000000 in
def Good (P : Finset ℂ) (T : ℝ) (z : Comparison) :=
  d.Regular P T (ofPair z) (d.labels (left z))

variable {d} {S : Finset Comparison}

set_option maxHeartbeats 2000000 in
theorem rejected (hC : SparseCount C) (hc : 0 ≤ C) (ht : 1 ≤ T) (hb : 1 ≤ b)
    (hn : 0 < P.card) (hd : d.U ⊆ P)
    (hs : S ⊆ all d.U) (he : ∀ z ∈ S, d.Ready P b T (ofPair z))
    (hr : ∀ z ∈ S, ¬d.Good P T z) :
    (S.card:ℝ) * T ≤ 96 * b * C * L P.card * P.card^3 := by
  let G := S.image ofPair
  have hs' : S ⊆ all P := hs.trans (comparisons_mono (offDiag_mono hd) _)
  have hg := image_scale hs'
  have hu : ∀ g ∈ G, ‖g.u‖ = 1 := fun g h => (hg g h).1
  have ht' : 0 < T := by linarith
  have hb' : 0 < b := by linarith
  have h := motion_fibers hs' (G:=G) (fun _ h => mem_image_of_mem _ h)
    (d.rejects P T) (fun _ => P ×ˢ P)
    (fun _ h => mem_filter.mpr ⟨left_mem (hs h),hr _ h⟩)
    (fun _ h => (mem_matchesOf.mp (right_mem (hs' h))).1)
  simp_rw [pop_full] at h
  apply (mul_le_mul_of_nonneg_right h ht'.le).trans
  rw [sum_mul]
  apply le_trans (b := ∑ g ∈ G, (4*b*(mass P g)^2 + P.card*d.cost g))
  · apply sum_le_sum
    intro g h
    have hk : 0 < mass P g := lt_of_lt_of_le (by norm_num) (hg g h).2
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    obtain ⟨hv,hh⟩ := he z hz
    apply le_trans _ (rejects_le ht hb hn hd hk hv hh)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_filter_le _ _)) hk.le) ht'.le
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have hl := log_scale_nonneg P.card
  have ht₁ := hC.second hc hu (fun g h => (hg g h).2)
  have ht₂ := d.cost_bound hC hc hd hu
  have hx := mul_le_mul_of_nonneg_left ht₁ (show 0 ≤ 4*b by positivity)
  have hy := mul_le_mul_of_nonneg_left ht₂ (Nat.cast_nonneg P.card)
  have hz := mul_le_mul_of_nonneg_right hb (show 0 ≤ C*L P.card*P.card^3 by positivity)
  linarith

end Cells
end Erdos89
end
end
