import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.FieldSupply
-- SPDX-License-Identifier: Apache-2.0
-- Integral quartic development for radicand 5. Reuses the Goldbach mini-fleet
-- mixed-signature ports for radicands 2 and 3 under Apache-2.0, based on
-- dhw1225's cubic-81 and cubic-169 proofs (2e79e8c715 and 908d16d379).
-- Adapted from lllpoiuy, AgfHighdegZzetaNineAllspaceBinaryConjecture (daf065f678).

/- Adapted to the pure quartic ring from SupplyLaw in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section

open NumberField Finset CMGold Filter MaynardClassOrbit MaynardMixedModes
open scoped Classical nonZeroDivisors Topology
noncomputable section

namespace Quartic5.Semi
open Quartic5.Field Supply

/-!
The direction cutoffs use the distance to the normalized points of an
inner region. This is a coordinate version of the shell idea in
Maynard2020IncompleteNormFormsAsymptotic4k.GridShell by sudaoer
(f4ef75465d2f098184841c6659f81293635ed421, Apache 2.0).
-/

private lemma smooth_cut {T : ℝ} (hT : 1 ≤ T) (S : Set (Arch K))
    (hs : ∀ y ∈ S, ‖y‖ + 1 ≤ T) :
    ∃ F : Arch K → ℝ, ShellWeight (archCast F) T ∧ (∀ x, F x ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ x ∈ S, F x = 1) ∧ (∀ x, F x ≠ 0 → ∃ y ∈ S, ‖x-y‖ < 1/T) := by
  have hp := zero_lt_one.trans_le hT
  rcases S.eq_empty_or_nonempty with h|h
  · subst S
    refine ⟨fun _ => 0,⟨?_,?_,?_⟩,?_,?_,?_⟩ <;> simp [archCast,hp.le]
    exact fun x y => mul_nonneg hp.le (norm_nonneg _)
  let F := fun z => max (1-T*Metric.infDist z S) 0
  have hn x : F x ∈ Set.Icc (0:ℝ) 1 :=
    ⟨le_max_right _ _,max_le (sub_le_self _ (mul_nonneg hp.le Metric.infDist_nonneg)) zero_le_one⟩
  have ha (x) (hx : F x ≠ 0) : ∃ y ∈ S, ‖x-y‖ < 1/T := by
    have hpos := lt_of_le_of_ne (hn x).1 (Ne.symm hx)

    have hh : Metric.infDist x S < 1/T := by
      rw [lt_div_iff₀ hp,mul_comm]
      exact sub_pos.mp ((lt_max_iff.mp hpos).resolve_right (lt_irrefl _))
    simpa [dist_eq_norm] using (Metric.infDist_lt_iff h).mp hh
  refine ⟨F,⟨?_,?_,?_⟩,hn,?_,ha⟩
  · intro x hx
    suffices F x = 0 by simp [archCast,this]
    by_contra he
    obtain ⟨y,hy,hd⟩ := ha x he
    linarith only [hx,hd,div_le_self zero_le_one hT,hs y hy,norm_sub_norm_le x y]
  · intro x
    rw [archCast,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hn x).1]
    exact (hn x).2.trans hT
  · intro x y
    simp only [archCast,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    have hd : |Metric.infDist y S - Metric.infDist x S| ≤ ‖x-y‖ := by
      simpa [Real.dist_eq,dist_eq_norm,abs_sub_comm] using
        (Metric.lipschitz_infDist_pt S).dist_le_mul x y
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [sub_sub_sub_cancel_left,← mul_sub,abs_mul,abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left hd hp.le
  · intro x hx
    simp [F,Metric.infDist_zero_of_mem hx]

private def rad (v : Quad) : ℝ := (mass v)^(1/(4:ℝ))

private lemma rad_nonneg (v : Quad) : 0 ≤ rad v :=
  Real.rpow_nonneg (Nat.cast_nonneg _) _

private lemma rad_pow (v : Quad) : rad v^4 = mass v := by
  simpa [rad, one_div] using Real.rpow_inv_natCast_pow (x:=mass v)
    (n:=4) (Nat.cast_nonneg _) (by decide)

private lemma reconstruct {v : Quad} (hv : 0 < mass v) :
    rad v • direction v = emb (ofQuad v) := by
  have hh : ofQuad v ≠ 0 := nrm_eq_zero.not.mp (by
    rw [nrm_eq]; exact Nat.ne_of_gt (Nat.cast_pos.mp hv))
  have hr : 0 < rad v := Real.rpow_pos_of_pos hv _
  rw [direction,normDir_emb hh,deg_eq,rank,nrm_eq,Nat.cast_ofNat]
  exact smul_inv_smul₀ hr.ne' _

private lemma norm_reconstruct {v : Quad} (hv : 0 < mass v) :
    rad v * ‖direction v‖ = ‖emb (ofQuad v)‖ := by
  rw [← norm_smul_of_nonneg (rad_nonneg _), reconstruct hv]

private lemma radii_close {δ X Y : ℝ} (hδ : 0 < δ) (hYX : Y ≤ (1+δ)*X)
    {v w : Quad} (hv : mass v ≤ Y) (hw : X < mass w) :
    rad v ≤ (1+δ)*rad w := by
  have hd := le_add_of_nonneg_right (a:=(1:ℝ)) hδ.le
  apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (mul_nonneg (by positivity) (rad_nonneg _))
  rw [rad_pow,mul_pow,rad_pow]
  refine (hv.trans hYX).trans ?_
  exact (mul_le_mul_of_nonneg_left hw.le (zero_le_one.trans hd)).trans
    (mul_le_mul_of_nonneg_right (le_self_pow₀ hd (by decide : (4:ℕ) ≠ 0)) (Nat.cast_nonneg _))

private lemma arch_close {δ X Y B C : ℝ} (hδ : 0 < δ) (hX : 0 ≤ X)
    (hYX : Y ≤ (1+δ)*X) (hY : Y ≤ (C*B)^4) (hu : 0 ≤ C*B)
    {v w : Quad} (hv : X < mass v ∧ mass v ≤ Y) (hw : X < mass w ∧ mass w ≤ Y)
    (hs : ‖emb (ofQuad w)‖ ≤ C*B) (hd : ‖direction v - direction w‖ ≤ δ) :
    ‖emb (ofQuad v) - emb (ofQuad w)‖ ≤ 2*δ*(C*B) := by
  have hr : rad v ≤ C*B := le_of_pow_le_pow_left₀ (n:=4) (by decide) hu
    ((rad_pow _).le.trans (hv.2.trans hY))
  have hn : |rad v - rad w| ≤ δ * rad w := by
    have h1 := radii_close hδ hYX hv.2 hw.1
    have h2 := radii_close hδ hYX hw.2 hv.1
    rw [abs_sub_le_iff]
    refine ⟨by linarith,?_⟩
    rcases le_total (rad v) (rad w) with h|h
    · linarith only [h2,mul_le_mul_of_nonneg_left h hδ.le]
    linarith only [h,mul_nonneg hδ.le (rad_nonneg w)]
  have he : emb (ofQuad v) - emb (ofQuad w) =
      rad v • (direction v - direction w) + (rad v-rad w) • direction w := by
    rw [smul_sub,sub_smul,reconstruct (hX.trans_lt hv.1),reconstruct (hX.trans_lt hw.1)]
    abel
  rw [he]
  apply (norm_add_le ..).trans
  rw [norm_smul_of_nonneg (rad_nonneg _),norm_smul,Real.norm_eq_abs]
  refine (add_le_add (mul_le_mul hr hd (norm_nonneg _) hu)
    (mul_le_mul_of_nonneg_right hn (norm_nonneg _))).trans ?_
  rw [mul_assoc δ,norm_reconstruct (hX.trans_lt hw.1)]
  linarith only [mul_le_mul_of_nonneg_left hs hδ.le]

private theorem direction_cut {C δ X Y B T u : ℝ} (c : Geometry C)
    (hδ : 0 < δ) (hb : 0 < B) (hu : 0 < u) (hT : C*u+1 ≤ T) (ht : 1/T ≤ δ)
    (hX : (B/u)^4 ≤ X) (hYX : Y ≤ (1+δ)*X) (hY : Y ≤ (C*B)^4)
    {s : Finset Quad} (hs : ∀ v ∈ s, ‖v‖ ≤ B) :
    ∃ F : Arch K → ℝ, ShellWeight (archCast F) T ∧ (∀ x, F x ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ v ∈ s, X < mass v → mass v ≤ Y → F (direction v) = 1) ∧
      (∀ v, X < mass v → mass v ≤ Y → F (direction v) ≠ 0 →
        ∃ w ∈ s, ‖v-w‖ ≤ 2*C^2*δ*B) := by
  have hc := zero_lt_one.trans_le c.ge
  let S := direction '' {v | v ∈ s ∧ X < mass v ∧ mass v ≤ Y}
  have hx : 0 < X := lt_of_lt_of_le (by positivity) hX
  have hd (z) (hz : z ∈ S) : ‖z‖+1 ≤ T := by
    obtain ⟨v,⟨hv,hn,_⟩,rfl⟩ := hz
    have hr : B/u ≤ rad v := le_of_pow_le_pow_left₀ (n:=4) (by decide) (rad_nonneg _)
      (hX.trans (hn.le.trans (rad_pow _).ge))
    apply le_trans _ hT
    apply add_le_add_left
    apply le_of_mul_le_mul_left _ (div_pos hb hu)
    rw [show B/u*(C*u)=C*B by field_simp]
    exact (mul_le_mul_of_nonneg_right hr (norm_nonneg _)).trans
      ((norm_reconstruct (hx.trans hn)).le.trans ((c.upper v).trans
        (mul_le_mul_of_nonneg_left (hs v hv) hc.le)))
  obtain ⟨F,hF,h₁,h₂,h₃⟩ := smooth_cut (by linarith [mul_pos hc hu]) S hd
  refine ⟨F,hF,h₁,fun x h hl hu => h₂ _ ⟨x,⟨h,hl,hu⟩,rfl⟩,?_⟩
  intro x lx ux hfx
  obtain ⟨z,⟨y,⟨hy,hw⟩,rfl⟩,hz⟩ := h₃ _ hfx
  have ha := arch_close hδ hx.le hYX hY (mul_nonneg hc.le hb.le) ⟨lx,ux⟩ hw
    ((c.upper y).trans (mul_le_mul_of_nonneg_left (hs y hy) hc.le)) (hz.le.trans ht)
  have hh := c.lower (x-y)
  rw [map_sub,emb_sub] at hh
  exact ⟨y,hy,by linarith only [hh,mul_le_mul_of_nonneg_left ha hc.le]⟩

theorem arbitrary_cut {m : Level} {B : ℕ} {C ε X Y : ℝ} (hc : Geometry C) (hε : 0 < ε)
    (hb : Ready m B C ε) (hX : lowerCut B ≤ X) (hY : Y ≤ upperCut C B)
    (hYX : Y ≤ (1+margin C ε)*X) {s : Finset Quad}
    (hs : ∀ v ∈ s, ‖v‖ ≤ (B:ℝ)) :
    ∃ F : Arch K → ℝ, ShellWeight (archCast F) ((Real.log B)^4) ∧
      (∀ x, F x ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ v ∈ s, X < mass v → mass v ≤ Y → F (direction v) = 1) ∧
      (∀ v, X < mass v → mass v ≤ Y → F (direction v) ≠ 0 →
        ∃ w ∈ s, ‖v-w‖ ≤ ε*B) := by
  have hC := zero_lt_one.trans_le hc.ge
  have hd : 0 < margin C ε := div_pos hε (by positivity)
  obtain ⟨F,hF,h₁,h₂,h₃⟩ := direction_cut hc hd (zero_lt_one.trans hb.large)
    (sq_pos_of_pos (zero_lt_one.trans_le hb.log)) hb.support hb.width hX hYX hY hs
  refine ⟨F,hF,h₁,h₂,?_⟩
  rw [margin,mul_div_cancel₀ _ (by positivity : (2:ℝ)*C^2 ≠ 0)] at h₃
  exact h₃

end Quartic5.Semi

end
end

section

/-! Angular comparison for nested arbitrary finite sets of lattice points. -/

open NumberField Finset CMGold Filter MaynardClassOrbit MaynardMixedModes
open scoped Classical nonZeroDivisors Topology
noncomputable section

namespace Quartic5.Semi
open Quartic5.Field Supply

def slice (s : Finset Quad) (X Y : ℝ) := s.filter fun v => X < mass v ∧ mass v ≤ Y
def select (m : Level) (a : Quad) (s : Finset Quad) :=
  s.filter fun v => good v ∧ congruent m v a

def Bounds (m : Level) (a : Quad) (s q : Finset Quad) (L U X Y E : ℝ) : Prop :=
  ((select m a (slice s X Y)).card:ℝ) ≤
      weightConstant m / Real.log L * (slice q X Y).card + E ∧
    weightConstant m / Real.log U * (slice s X Y).card ≤
      (select m a (slice q X Y)).card + E

private lemma one_step {m : Level} {B : ℕ} {a : Quad} (hm : 0 < m) (ha : admissible m a)
    (hacc : Accurate m B) {s q : Finset Quad} (hs : s ⊆ q) (hq : q ⊆ box4 B)
    {L U X Y : ℝ} (hBL : (B:ℝ) ≤ L) (hL : 1 < L) (hX : L ≤ X) (hXY : X ≤ Y) (hY : Y ≤ U)
    {F : Arch K → ℝ} (hF : ShellWeight (archCast F) ((Real.log B)^4))
    (hf : ∀ x, F x ∈ Set.Icc (0:ℝ) 1)
    (hr : ∀ v ∈ s, X < mass v → mass v ≤ Y → F (direction v) = 1)
    (ht : ∀ v, X < mass v → mass v ≤ Y → F (direction v) ≠ 0 → v ∈ q) :
    Bounds m a s q L U X Y (Y / (Real.log B)^2) := by
  have hz (v) (hl : X < mass v) (hu : mass v ≤ Y) (h : v ∉ q) : F (direction v) = 0 :=
    Classical.byContradiction fun hn => h (ht v hl hu hn)
  have hw := abs_le.mp (hacc a ha X Y B (hBL.trans hX) hXY F hF
    (fun v hl hu h => box_mem.mp (hq (ht v hl hu h))))
  have h₀ : (∑ v ∈ select m a (slice q X Y), F (direction v)) =
      ∑ v ∈ primeWindow m a B X Y, F (direction v) := by
    refine sum_subset (filter_subset_filter _ (filter_subset_filter _ hq)) ?_
    intro v hv hv'
    obtain ⟨⟨_,hl,hu⟩,hp⟩ := primeWindow_mem.mp hv
    exact hz v hl hu (fun h => hv' (mem_filter.mpr ⟨mem_filter.mpr ⟨h,hl,hu⟩,hp⟩))
  have h₀' : (∑ v ∈ slice q X Y, F (direction v)/Real.log (mass v)) =
      ∑ v ∈ window B X Y, F (direction v)/Real.log (mass v) := by
    refine sum_subset (filter_subset_filter _ hq) ?_
    intro v hv hv'
    obtain ⟨_,hl,hu⟩ := window_mem.mp hv
    rw [hz v hl hu (fun h => hv' (mem_filter.mpr ⟨h,hl,hu⟩)),zero_div]
  rw [← h₀, ← h₀'] at hw
  have h₁ : ((select m a (slice s X Y)).card:ℝ) ≤
      ∑ v ∈ select m a (slice q X Y), F (direction v) := by
    calc
      _ = ∑ v ∈ select m a (slice s X Y), F (direction v) := by
        rw [sum_congr (s₁:=select m a (slice s X Y)) rfl (g:=fun _ => (1:ℝ)) (by
          intro v hv
          obtain ⟨hv,hl,hu⟩ := mem_filter.mp (mem_filter.mp hv).1
          exact hr v hv hl hu)]
        simp
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (filter_subset_filter _ (filter_subset_filter _ hs)) (fun _ _ _ => (hf _).1)
  have h₂ : (∑ v ∈ select m a (slice q X Y), F (direction v)) ≤
      (select m a (slice q X Y)).card := by
    simpa using sum_le_sum (s:=select m a (slice q X Y)) (fun v _ => (hf (direction v)).2)
  have hn (v : Quad) (hv : v ∈ slice q X Y) : L < mass v :=
    hX.trans_lt (mem_filter.mp hv).2.1
  have h₃ : (∑ v ∈ slice q X Y, F (direction v)/Real.log (mass v)) ≤
      (slice q X Y).card * (1/Real.log L) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum (fun v hv => ?_)
    exact div_le_div₀ zero_le_one (hf _).2 (Real.log_pos hL)
      (Real.log_le_log (zero_lt_one.trans hL) (hn _ hv).le)
  have h₄ : (slice s X Y).card * (1/Real.log U) ≤
      ∑ v ∈ slice q X Y, F (direction v)/Real.log (mass v) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine le_trans (b:=∑ v ∈ slice s X Y, F (direction v)/Real.log (mass v)) ?_
      (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hs) ?_)
    · refine sum_le_sum (fun v hv => ?_)
      obtain ⟨hv,hu,hy⟩ := mem_filter.mp hv
      rw [hr v hv hu hy]
      have hl := hL.trans (hX.trans_lt hu)
      exact one_div_le_one_div_of_le (Real.log_pos hl)
        (Real.log_le_log (zero_lt_one.trans hl) (hy.trans hY))
    · intro v hv _
      exact div_nonneg (hf _).1 (Real.log_nonneg (hL.trans (hn _ hv)).le)
  have hc := weightConstant_pos hm
  have he (r b : ℝ) : weightConstant m / r * b = weightConstant m * (b * (1 / r)) := by ring
  constructor
  · rw [he]
    linarith only [h₁,hw.2,mul_le_mul_of_nonneg_left h₃ hc.le]
  rw [he]
  linarith only [h₂,hw.1,mul_le_mul_of_nonneg_left h₄ hc.le]

private theorem slice_add {X Y Z : ℝ} (hx : X ≤ Z) (hy : Z ≤ Y) (s : Finset Quad) :
    ((slice s X Y).card:ℝ) = (slice s X Z).card + (slice s Z Y).card := by
  have h : slice s X Y = slice s X Z ∪ slice s Z Y := by
    ext v
    simp only [slice,mem_filter,mem_union]
    grind
  have hd : Disjoint (slice s X Z) (slice s Z Y) :=
    disjoint_left.mpr fun _ hv hw => ((mem_filter.mp hw).2.1.not_ge (mem_filter.mp hv).2.2)
  rw [h, card_union_of_disjoint hd, Nat.cast_add]

private theorem select_slice (m : Level) (a : Quad) (s : Finset Quad) (X Y : ℝ) :
    select m a (slice s X Y) = slice (select m a s) X Y := by
  ext v
  simp only [select,slice,mem_filter]
  tauto
variable {m : Level} {a : Quad} {s q : Finset Quad} {L U X Y Z E D : ℝ}

lemma Bounds.weaken (h : Bounds m a s q L U X Y E) (hED : E ≤ D) :
    Bounds m a s q L U X Y D :=
  ⟨h.1.trans (add_le_add_right hED _),h.2.trans (add_le_add_right hED _)⟩

lemma Bounds.append (hx : X ≤ Z) (hy : Z ≤ Y)
    (h₁ : Bounds m a s q L U X Z E) (h₂ : Bounds m a s q L U Z Y D) :
    Bounds m a s q L U X Y (E+D) := by
  simp only [Bounds,select_slice] at h₁ h₂ ⊢
  rw [slice_add hx hy,slice_add hx hy,slice_add hx hy,slice_add hx hy]
  constructor <;> linarith only [h₁.1,h₂.1,h₁.2,h₂.2]

lemma gather {δ F : ℝ} (hL : 0 < L) (hU : L ≤ U) (hδ : 0 < δ)
    (hh : ∀ X Y, L ≤ X → X ≤ Y → Y ≤ U → Y ≤ (1+δ)*X →
        Bounds m a s q L U X Y (Y/F^2)) :
    Bounds m a s q L U L U ((1+δ)/δ*U/F^2) := by
  have hd : 1 < 1+δ := by linarith
  have hd' := zero_lt_one.trans hd
  have he (Y : ℝ) (hl : L ≤ Y) (hu : Y ≤ U) (hy : Y ≤ (1+δ)*L) :
      Bounds m a s q L U L Y ((1+δ)/δ*Y/F^2) := by
    apply (hh L Y le_rfl hl hu hy).weaken
    exact div_le_div_of_nonneg_right
      (le_mul_of_one_le_left (hL.le.trans hl) ((one_le_div hδ).mpr (by linarith))) (sq_nonneg _)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (U/L) hd
  suffices ∀ Y, L ≤ Y → Y ≤ U → Y ≤ (1+δ)^n*L →
      Bounds m a s q L U L Y ((1+δ)/δ*Y/F^2) from
    this U hU le_rfl ((div_lt_iff₀ hL).mp hn).le
  clear hn
  induction n with
  | zero =>
    intro Y hl hu hy
    rw [pow_zero,one_mul] at hy
    exact he _ hl hu (hy.trans (le_mul_of_one_le_left hL.le hd.le))
  | succ n ih =>
    intro Y hl hu hy
    by_cases h : Y ≤ (1+δ)*L
    · exact he _ hl hu h
    let Z := Y/(1+δ)
    have hz : L ≤ Z := (le_div_iff₀ hd').mpr (by rw [mul_comm]; exact (lt_of_not_ge h).le)
    have hyz : Z ≤ Y := div_le_self (hL.le.trans hl) hd.le
    have h' : Z ≤ (1+δ)^n*L := by
      rw [pow_succ] at hy
      exact (div_le_iff₀ hd').mpr (by linarith)
    have hs : Y = (1+δ)*Z := (mul_div_cancel₀ _ hd'.ne').symm
    have hc := Bounds.append hz hyz (ih Z hz (hyz.trans hu) h') (hh Z Y hz hyz hu hs.le)
    apply hc.weaken
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    rw [show (1+δ)/δ*Z + Y = (1+δ)/δ*Y by unfold Z; field_simp]


theorem neighbors_bounds {C ε : ℝ} {B : ℕ} (hc : Geometry C) (he : 0 < ε)
    (hm : 0 < m) (hb : Ready m B C ε) (ha : admissible m a)
    (hq : q ⊆ box4 B) (hnear : ∀ v, ∀ w ∈ s, ‖v-w‖ ≤ ε*B → v ∈ q) :
    Bounds m a s q (lowerCut B) (upperCut C B) (lowerCut B) (upperCut C B)
      (shellCost C ε B) := by
  have hB := zero_lt_one.trans hb.large
  have hl' := hb.large.trans_le hb.edge
  have hC := zero_lt_one.trans_le hc.ge
  have hx : lowerCut B ≤ upperCut C B := by
    exact pow_le_pow_left₀ (by positivity)
      ((div_le_self hB.le (one_le_pow₀ hb.log)).trans (le_mul_of_one_le_left hB.le hc.ge)) _
  have hs : s ⊆ q := fun v hv => hnear v v hv (by rw [sub_self,norm_zero]; positivity)
  have hd : 0 < margin C ε := div_pos he (by positivity)
  apply gather (zero_lt_one.trans hl') hx hd
  intro X Y hX hXY hY hw
  obtain ⟨F,hF,h₁,h₂,h₃⟩ := arbitrary_cut hc he hb hX hY hw
    (fun v hv => box_mem.mp (hq (hs hv)))
  refine one_step hm ha hb.accurate hs hq hb.edge hl' hX hXY hY hF h₁ h₂ ?_
  intro v hv hv' h
  obtain ⟨w,hw,hd⟩ := h₃ v hv hv' h
  exact hnear v w hw hd

private theorem partition {C : ℝ} {B : ℕ} (hc : Geometry C) (hs : s ⊆ box4 B) :
    (s.card:ℝ) ≤ (slice s (lowerCut B) (upperCut C B)).card + (low B (lowerCut B)).card := by
  suffices s ⊆ slice s (lowerCut B) (upperCut C B) ∪ low B (lowerCut B) by
    exact_mod_cast (card_le_card this).trans (card_union_le _ _)
  intro v hv
  rcases lt_or_ge (lowerCut B) (mass v) with h|h
  · have hh := (hc.massLe v).trans (pow_le_pow_left₀
      (mul_nonneg (zero_le_one.trans hc.ge) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (box_mem.mp (hs hv)) (zero_le_one.trans hc.ge)) 4)
    exact mem_union_left _ (mem_filter.mpr ⟨hv,h,hh⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨hs hv,h⟩)

theorem global_bounds {C ε : ℝ} {B : ℕ} (hc : Geometry C) (he : 0 < ε)
    (hm : 0 < m) (hb : Ready m B C ε) (ha : admissible m a)
    (hq : q ⊆ box4 B) (hnear : ∀ v, ∀ w ∈ s, ‖v-w‖ ≤ ε*B → v ∈ q) :
    (weightConstant m / Real.log (upperCut C B) *
        ((s.card:ℝ) - (low B (lowerCut B)).card) - shellCost C ε B ≤
        (select m a q).card) ∧
    ((select m a s).card:ℝ) ≤ weightConstant m / Real.log (lowerCut B) *
      q.card + shellCost C ε B + (low B (lowerCut B)).card := by
  have hs : s ⊆ q := fun v hv => hnear v v hv (by rw [sub_self,norm_zero]; positivity)
  have hbds := neighbors_bounds hc he hm hb ha hq hnear
  simp only [Bounds,select_slice] at hbds
  have hp (r : Finset Quad) : ((slice r (lowerCut B) (upperCut C B)).card : ℝ) ≤ r.card :=
    Nat.cast_le.mpr (card_filter_le _ _)
  constructor
  · have hu : 1 < upperCut C B :=
      one_lt_pow₀ (one_lt_mul_of_le_of_lt hc.ge hb.large) (by decide)
    have hc' := div_pos (weightConstant_pos hm) (Real.log_pos hu)
    linarith only [hbds.2,hp (select m a q),
      mul_le_mul_of_nonneg_left (partition hc (hs.trans hq)) hc'.le]
  have hx := div_pos (weightConstant_pos hm) (Real.log_pos (hb.large.trans_le hb.edge))
  have hy : select m a s ⊆ box4 B := (filter_subset _ _).trans (hs.trans hq)
  linarith only [hbds.1, mul_le_mul_of_nonneg_left (hp q) hx.le, partition hc hy]

end Quartic5.Semi

end
end

section

/-! Normalizing the shell bounds at a positive real scaling parameter. -/

open Filter Real
open scoped Topology
noncomputable section

namespace Quartic5.Semi
open Supply

def extent (H A : ℝ) := ⌈H*A⌉₊

variable {H C ε : ℝ}

theorem extent_tendsto (hH : 0 < H) : Tendsto (extent H) atTop atTop :=
  tendsto_nat_ceil_atTop.comp (tendsto_id.const_mul_atTop hH)

theorem extent_limit (hH : 0 < H) :
    Tendsto (fun A : ℝ => (extent H A : ℝ)/A) atTop (𝓝 H) :=
  tendsto_nat_ceil_mul_div_atTop hH.le

theorem extent_log (hH : 0 < H) :
    Tendsto (fun A => log (A^4) / log (extent H A)) atTop (𝓝 4) := by
  have he := tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp (extent_tendsto hH)
  have hl : Tendsto (fun A => log (extent H A)) atTop atTop := tendsto_log_atTop.comp he
  have h := ((extent_limit hH).log hH.ne').div_atTop hl
  have ht := ((tendsto_const_nhds (x:=(1:ℝ))).sub h).const_mul 4
  rw [sub_zero,mul_one] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ),he.eventually (eventually_gt_atTop 1)] with A hA hb
  change 1 < (extent H A : ℝ) at hb
  have hp := log_pos hb
  rw [log_div (zero_lt_one.trans hb).ne' hA.ne',log_pow]
  push_cast
  field_simp
  ring

private theorem cut_log (hH : 0 < H) {W : ℕ → ℝ}
    (hw : Tendsto (fun B : ℕ => log (W B)/log B) atTop (𝓝 4)) :
    Tendsto (fun A => log (A^4) / log (W (extent H A))) atTop (𝓝 1) := by
  have ht := (extent_log hH).div (hw.comp (extent_tendsto hH)) (by norm_num)
  rw [div_self (by norm_num : (4:ℝ) ≠ 0)] at ht
  apply ht.congr'
  filter_upwards [(extent_tendsto hH).eventually (eventually_gt_atTop 1)] with A hb
  have hp := log_pos (show 1 < (extent H A:ℝ) by exact_mod_cast hb)
  exact div_div_div_cancel_right₀ hp.ne' _ _

private theorem change_scale (hH : 0 < H) {F : ℕ → ℝ}
    (hf : Tendsto (fun B : ℕ => F B * log B / (B:ℝ)^4) atTop (𝓝 0)) :
    Tendsto (fun A => F (extent H A) * log (A^4)/A^4) atTop (𝓝 0) := by
  have ht := ((hf.comp (extent_tendsto hH)).mul (extent_log hH)).mul ((extent_limit hH).pow 4)
  rw [zero_mul,zero_mul] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (extent_tendsto hH).eventually (eventually_gt_atTop 1)] with A hA hb
  have hb' : 1 < (extent H A:ℝ) := by exact_mod_cast hb
  have hp := log_pos hb'
  have hp' := zero_lt_one.trans hb'
  simp only [Function.comp_apply]
  field_simp

def lowerGuess (m : Level) (C ε H V A : ℝ) : ℝ :=
  let B := extent H A
  (weightConstant m / log (upperCut C B) *
    (V*A^4 - (low B (lowerCut B)).card) - shellCost C ε B) * log (A^4)/A^4

def upperGuess (m : Level) (C ε H V A : ℝ) : ℝ :=
  let B := extent H A
  (weightConstant m / log (lowerCut B) *
    (V*A^4) + shellCost C ε B + (low B (lowerCut B)).card) * log (A^4)/A^4

theorem lowerGuess_limit (m : Level) (hc : 0 < C) (hH : 0 < H) (ε V : ℝ) :
    Tendsto (lowerGuess m C ε H V) atTop (𝓝 (weightConstant m * V)) := by
  have hcost := change_scale hH (F:=fun B => shellCost C ε B) (cost_limit C ε)
  have hlog := cut_log hH (W:=fun B => upperCut C B) (upper_log_limit hc)
  have hlow : Tendsto (fun A => ((low (extent H A) (lowerCut (extent H A))).card:ℝ)/A^4)
      atTop (𝓝 0) := by
    have ht := (lowMass_limit.comp (extent_tendsto hH)).mul ((extent_limit hH).pow 4)
    rw [zero_mul] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ),
      (extent_tendsto hH).eventually (eventually_gt_atTop 0)] with A hA hb
    simp only [Function.comp_apply,lowMass]
    field_simp
  have ht := ((hlog.const_mul (weightConstant m)).mul
    ((tendsto_const_nhds (x:=V)).sub hlow)).sub hcost
  rw [mul_one,sub_zero,sub_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with A hA
  unfold lowerGuess
  dsimp
  field_simp

theorem upperGuess_limit (m : Level) (hH : 0 < H) (C ε V : ℝ) :
    Tendsto (upperGuess m C ε H V) atTop (𝓝 (weightConstant m * V)) := by
  have hcost := change_scale hH (F:=fun B => shellCost C ε B) (cost_limit C ε)
  have hlog := cut_log hH (W:=fun B => lowerCut B) lower_log_limit
  have hlow := change_scale hH (F:=fun B => ((low B (lowerCut B)).card:ℝ))
    (by simpa [lowMass,div_mul_eq_mul_div] using low_log_limit)
  have ht := (((hlog.const_mul (weightConstant m)).mul_const V).add hcost).add hlow
  rw [mul_one,add_zero,add_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with A hA
  unfold upperGuess
  dsimp
  field_simp

end Quartic5.Semi

end
end
