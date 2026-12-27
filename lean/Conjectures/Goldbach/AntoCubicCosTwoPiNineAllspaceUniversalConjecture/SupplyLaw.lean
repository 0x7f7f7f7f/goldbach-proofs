import Conjectures.Goldbach.AntoCubicCosTwoPiNineAllspaceUniversalConjecture.FieldSupply
import Conjectures.Goldbach.AntoCubicCosTwoPiNineAllspaceUniversalConjecture.FourierTools
import Conjectures.Goldbach.AntoCubicCosTwoPiNineAllspaceUniversalConjecture.LocalWave

section

open NumberField Finset CMGold Filter MaynardClassOrbit MaynardMixedModes
open scoped Classical nonZeroDivisors Topology
noncomputable section

namespace Cubic81.Semi
open Cubic81.Field Supply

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

private def rad (v : Triple) : ℝ := (mass v)^(1/(3:ℝ))

private lemma rad_nonneg (v : Triple) : 0 ≤ rad v :=
  Real.rpow_nonneg (Nat.cast_nonneg _) _

private lemma rad_pow (v : Triple) : rad v^3 = mass v := by
  simpa [rad, one_div] using Real.rpow_inv_natCast_pow (x:=mass v)
    (n:=3) (Nat.cast_nonneg _) (by decide)

private lemma reconstruct {v : Triple} (hv : 0 < mass v) :
    rad v • direction v = emb (ofTriple v) := by
  have hh : ofTriple v ≠ 0 := nrm_eq_zero.not.mp (by
    rw [nrm_eq]; exact Nat.ne_of_gt (Nat.cast_pos.mp hv))
  have hr : 0 < rad v := Real.rpow_pos_of_pos hv _
  rw [direction,normDir_emb hh,deg_eq,rank,nrm_eq,Nat.cast_ofNat]
  exact smul_inv_smul₀ hr.ne' _

private lemma norm_reconstruct {v : Triple} (hv : 0 < mass v) :
    rad v * ‖direction v‖ = ‖emb (ofTriple v)‖ := by
  rw [← norm_smul_of_nonneg (rad_nonneg _), reconstruct hv]

private lemma radii_close {δ X Y : ℝ} (hδ : 0 < δ) (hYX : Y ≤ (1+δ)*X)
    {v w : Triple} (hv : mass v ≤ Y) (hw : X < mass w) :
    rad v ≤ (1+δ)*rad w := by
  have hd := le_add_of_nonneg_right (a:=(1:ℝ)) hδ.le
  apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (mul_nonneg (by positivity) (rad_nonneg _))
  rw [rad_pow,mul_pow,rad_pow]
  refine (hv.trans hYX).trans ?_
  exact (mul_le_mul_of_nonneg_left hw.le (zero_le_one.trans hd)).trans
    (mul_le_mul_of_nonneg_right (le_self_pow₀ hd (by decide : (3:ℕ) ≠ 0)) (Nat.cast_nonneg _))

private lemma arch_close {δ X Y B C : ℝ} (hδ : 0 < δ) (hX : 0 ≤ X)
    (hYX : Y ≤ (1+δ)*X) (hY : Y ≤ (C*B)^3) (hu : 0 ≤ C*B)
    {v w : Triple} (hv : X < mass v ∧ mass v ≤ Y) (hw : X < mass w ∧ mass w ≤ Y)
    (hs : ‖emb (ofTriple w)‖ ≤ C*B) (hd : ‖direction v - direction w‖ ≤ δ) :
    ‖emb (ofTriple v) - emb (ofTriple w)‖ ≤ 2*δ*(C*B) := by
  have hr : rad v ≤ C*B := le_of_pow_le_pow_left₀ (n:=3) (by decide) hu
    ((rad_pow _).le.trans (hv.2.trans hY))
  have hn : |rad v - rad w| ≤ δ * rad w := by
    have h1 := radii_close hδ hYX hv.2 hw.1
    have h2 := radii_close hδ hYX hw.2 hv.1
    rw [abs_sub_le_iff]
    refine ⟨by linarith,?_⟩
    rcases le_total (rad v) (rad w) with h|h
    · linarith only [h2,mul_le_mul_of_nonneg_left h hδ.le]
    linarith only [h,mul_nonneg hδ.le (rad_nonneg w)]
  have he : emb (ofTriple v) - emb (ofTriple w) =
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
    (hX : (B/u)^3 ≤ X) (hYX : Y ≤ (1+δ)*X) (hY : Y ≤ (C*B)^3)
    {s : Finset Triple} (hs : ∀ v ∈ s, ‖v‖ ≤ B) :
    ∃ F : Arch K → ℝ, ShellWeight (archCast F) T ∧ (∀ x, F x ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ v ∈ s, X < mass v → mass v ≤ Y → F (direction v) = 1) ∧
      (∀ v, X < mass v → mass v ≤ Y → F (direction v) ≠ 0 →
        ∃ w ∈ s, ‖v-w‖ ≤ 2*C^2*δ*B) := by
  have hc := zero_lt_one.trans_le c.ge
  let S := direction '' {v | v ∈ s ∧ X < mass v ∧ mass v ≤ Y}
  have hx : 0 < X := lt_of_lt_of_le (by positivity) hX
  have hd (z) (hz : z ∈ S) : ‖z‖+1 ≤ T := by
    obtain ⟨v,⟨hv,hn,_⟩,rfl⟩ := hz
    have hr : B/u ≤ rad v := le_of_pow_le_pow_left₀ (n:=3) (by decide) (rad_nonneg _)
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

theorem arbitrary_cut {m B : ℕ} {C ε X Y : ℝ} (hc : Geometry C) (hε : 0 < ε)
    (hb : Ready m B C ε) (hX : lowerCut B ≤ X) (hY : Y ≤ upperCut C B)
    (hYX : Y ≤ (1+margin C ε)*X) {s : Finset Triple}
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

end Cubic81.Semi

end
end

section

/-! Angular comparison for nested arbitrary finite sets of lattice points. -/

open NumberField Finset CMGold Filter MaynardClassOrbit MaynardMixedModes
open scoped Classical nonZeroDivisors Topology
noncomputable section

namespace Cubic81.Semi
open Cubic81.Field Supply

def slice (s : Finset Triple) (X Y : ℝ) := s.filter fun v => X < mass v ∧ mass v ≤ Y
def select (m : ℕ) (a : Triple) (s : Finset Triple) :=
  s.filter fun v => good v ∧ congruent m v a

def Bounds (m : ℕ) (a : Triple) (s q : Finset Triple) (L U X Y E : ℝ) : Prop :=
  ((select m a (slice s X Y)).card:ℝ) ≤
      weightConstant m / Real.log L * (slice q X Y).card + E ∧
    weightConstant m / Real.log U * (slice s X Y).card ≤
      (select m a (slice q X Y)).card + E

private lemma one_step {m B : ℕ} {a : Triple} (hm : 0 < m) (ha : Nat.Coprime (nval a) m)
    (hacc : Accurate m B) {s q : Finset Triple} (hs : s ⊆ q) (hq : q ⊆ box3 B)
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
  have hn (v : Triple) (hv : v ∈ slice q X Y) : L < mass v :=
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

private theorem slice_add {X Y Z : ℝ} (hx : X ≤ Z) (hy : Z ≤ Y) (s : Finset Triple) :
    ((slice s X Y).card:ℝ) = (slice s X Z).card + (slice s Z Y).card := by
  have h : slice s X Y = slice s X Z ∪ slice s Z Y := by
    ext v
    simp only [slice,mem_filter,mem_union]
    grind
  have hd : Disjoint (slice s X Z) (slice s Z Y) :=
    disjoint_left.mpr fun _ hv hw => ((mem_filter.mp hw).2.1.not_ge (mem_filter.mp hv).2.2)
  rw [h, card_union_of_disjoint hd, Nat.cast_add]

private theorem select_slice (m : ℕ) (a : Triple) (s : Finset Triple) (X Y : ℝ) :
    select m a (slice s X Y) = slice (select m a s) X Y := by
  ext v
  simp only [select,slice,mem_filter]
  tauto
variable {m : ℕ} {a : Triple} {s q : Finset Triple} {L U X Y Z E D : ℝ}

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
    (hm : 0 < m) (hb : Ready m B C ε) (ha : Nat.Coprime (nval a) m)
    (hq : q ⊆ box3 B) (hnear : ∀ v, ∀ w ∈ s, ‖v-w‖ ≤ ε*B → v ∈ q) :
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

private theorem partition {C : ℝ} {B : ℕ} (hc : Geometry C) (hs : s ⊆ box3 B) :
    (s.card:ℝ) ≤ (slice s (lowerCut B) (upperCut C B)).card + (low B (lowerCut B)).card := by
  suffices s ⊆ slice s (lowerCut B) (upperCut C B) ∪ low B (lowerCut B) by
    exact_mod_cast (card_le_card this).trans (card_union_le _ _)
  intro v hv
  rcases lt_or_ge (lowerCut B) (mass v) with h|h
  · have hh := (hc.massLe v).trans (pow_le_pow_left₀
      (mul_nonneg (zero_le_one.trans hc.ge) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (box_mem.mp (hs hv)) (zero_le_one.trans hc.ge)) 3)
    exact mem_union_left _ (mem_filter.mpr ⟨hv,h,hh⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨hs hv,h⟩)

theorem global_bounds {C ε : ℝ} {B : ℕ} (hc : Geometry C) (he : 0 < ε)
    (hm : 0 < m) (hb : Ready m B C ε) (ha : Nat.Coprime (nval a) m)
    (hq : q ⊆ box3 B) (hnear : ∀ v, ∀ w ∈ s, ‖v-w‖ ≤ ε*B → v ∈ q) :
    (weightConstant m / Real.log (upperCut C B) *
        ((s.card:ℝ) - (low B (lowerCut B)).card) - shellCost C ε B ≤
        (select m a q).card) ∧
    ((select m a s).card:ℝ) ≤ weightConstant m / Real.log (lowerCut B) *
      q.card + shellCost C ε B + (low B (lowerCut B)).card := by
  have hs : s ⊆ q := fun v hv => hnear v v hv (by rw [sub_self,norm_zero]; positivity)
  have hbds := neighbors_bounds hc he hm hb ha hq hnear
  simp only [Bounds,select_slice] at hbds
  have hp (r : Finset Triple) : ((slice r (lowerCut B) (upperCut C B)).card : ℝ) ≤ r.card :=
    Nat.cast_le.mpr (card_filter_le _ _)
  constructor
  · have hu : 1 < upperCut C B :=
      one_lt_pow₀ (one_lt_mul_of_le_of_lt hc.ge hb.large) (by decide)
    have hc' := div_pos (weightConstant_pos hm) (Real.log_pos hu)
    linarith only [hbds.2,hp (select m a q),
      mul_le_mul_of_nonneg_left (partition hc (hs.trans hq)) hc'.le]
  have hx := div_pos (weightConstant_pos hm) (Real.log_pos (hb.large.trans_le hb.edge))
  have hy : select m a s ⊆ box3 B := (filter_subset _ _).trans (hs.trans hq)
  linarith only [hbds.1, mul_le_mul_of_nonneg_left (hp q) hx.le, partition hc hy]

end Cubic81.Semi

end
end

section

/-! Normalizing the shell bounds at a positive real scaling parameter. -/

open Filter Real
open scoped Topology
noncomputable section

namespace Cubic81.Semi
open Supply

def extent (H A : ℝ) := ⌈H*A⌉₊

variable {H C ε : ℝ}

theorem extent_tendsto (hH : 0 < H) : Tendsto (extent H) atTop atTop :=
  tendsto_nat_ceil_atTop.comp (tendsto_id.const_mul_atTop hH)

theorem extent_limit (hH : 0 < H) :
    Tendsto (fun A : ℝ => (extent H A : ℝ)/A) atTop (𝓝 H) :=
  tendsto_nat_ceil_mul_div_atTop hH.le

theorem extent_log (hH : 0 < H) :
    Tendsto (fun A => log (A^3) / log (extent H A)) atTop (𝓝 3) := by
  have he := tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp (extent_tendsto hH)
  have hl : Tendsto (fun A => log (extent H A)) atTop atTop := tendsto_log_atTop.comp he
  have h := ((extent_limit hH).log hH.ne').div_atTop hl
  have ht := ((tendsto_const_nhds (x:=(1:ℝ))).sub h).const_mul 3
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
    (hw : Tendsto (fun B : ℕ => log (W B)/log B) atTop (𝓝 3)) :
    Tendsto (fun A => log (A^3) / log (W (extent H A))) atTop (𝓝 1) := by
  have ht := (extent_log hH).div (hw.comp (extent_tendsto hH)) (by norm_num)
  rw [div_self (by norm_num : (3:ℝ) ≠ 0)] at ht
  apply ht.congr'
  filter_upwards [(extent_tendsto hH).eventually (eventually_gt_atTop 1)] with A hb
  have hp := log_pos (show 1 < (extent H A:ℝ) by exact_mod_cast hb)
  exact div_div_div_cancel_right₀ hp.ne' _ _

private theorem change_scale (hH : 0 < H) {F : ℕ → ℝ}
    (hf : Tendsto (fun B : ℕ => F B * log B / (B:ℝ)^3) atTop (𝓝 0)) :
    Tendsto (fun A => F (extent H A) * log (A^3)/A^3) atTop (𝓝 0) := by
  have ht := ((hf.comp (extent_tendsto hH)).mul (extent_log hH)).mul ((extent_limit hH).pow 3)
  rw [zero_mul,zero_mul] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (extent_tendsto hH).eventually (eventually_gt_atTop 1)] with A hA hb
  have hb' : 1 < (extent H A:ℝ) := by exact_mod_cast hb
  have hp := log_pos hb'
  have hp' := zero_lt_one.trans hb'
  simp only [Function.comp_apply]
  field_simp

def lowerGuess (m : ℕ) (C ε H V A : ℝ) : ℝ :=
  let B := extent H A
  (weightConstant m / log (upperCut C B) *
    (V*A^3 - (low B (lowerCut B)).card) - shellCost C ε B) * log (A^3)/A^3

def upperGuess (m : ℕ) (C ε H V A : ℝ) : ℝ :=
  let B := extent H A
  (weightConstant m / log (lowerCut B) *
    (V*A^3) + shellCost C ε B + (low B (lowerCut B)).card) * log (A^3)/A^3

theorem lowerGuess_limit (m : ℕ) (hc : 0 < C) (hH : 0 < H) (ε V : ℝ) :
    Tendsto (lowerGuess m C ε H V) atTop (𝓝 (weightConstant m * V)) := by
  have hcost := change_scale hH (F:=fun B => shellCost C ε B) (cost_limit C ε)
  have hlog := cut_log hH (W:=fun B => upperCut C B) (upper_log_limit hc)
  have hlow : Tendsto (fun A => ((low (extent H A) (lowerCut (extent H A))).card:ℝ)/A^3)
      atTop (𝓝 0) := by
    have ht := (lowMass_limit.comp (extent_tendsto hH)).mul ((extent_limit hH).pow 3)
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

theorem upperGuess_limit (m : ℕ) (hH : 0 < H) (C ε V : ℝ) :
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

end Cubic81.Semi

end
end

section

/-! The real coordinate convention used for sampling two prime elements. -/

open Finset
open scoped Classical BigOperators
noncomputable section
namespace Cubic81.Semi

abbrev Space := Fin 3 → ℝ
def emb (t : ℝ) (x : Triple) : Space := fun i => realPlaces t i x
def vol (Ω : Set Space) : ℝ := MeasureTheory.volume.real Ω / 9
def box (pos : Fin 3 → Prop) (a b : Space) : Set Space :=
  Set.pi Set.univ fun i => if pos i then Set.Ico (a i) (b i) else Set.Ioc (a i) (b i)
def points (t : ℝ) (Ω : Set Space) : Finset Triple :=
  if h : (emb t ⁻¹' Ω).Finite then h.toFinset else ∅

theorem emb_apply (t : ℝ) (x : Triple) (i : Fin 3) : emb t x i = realPlaces t i x := rfl

theorem emb_mul {t : ℝ} (ht : t^3 = 3*t+1) (x y : Triple) :
    emb t (prod x y) = emb t x * emb t y :=
  funext fun i => places_mul ht i x y

theorem emb_sub (t : ℝ) (x y : Triple) : emb t (x-y) = emb t x - emb t y :=
  funext fun i => map_sub (realPlaces t i) _ _

theorem mem_box {pos : Fin 3 → Prop} {a b x : Space} :
    x ∈ box pos a b ↔ ∀ i, if pos i then a i ≤ x i ∧ x i < b i else a i < x i ∧ x i ≤ b i := by
  rw [box, Set.mem_univ_pi]
  apply forall_congr'
  intro i
  split <;> rfl

theorem box_sub (pos : Fin 3 → Prop) (a b : Space) : box pos a b ⊆ Set.Icc a b := by
  intro x hx
  have h := mem_box.mp hx
  constructor
  · intro i
    specialize h i
    split at h
    · exact h.1
    · exact h.1.le
  · intro i
    specialize h i
    split at h
    · exact h.2.le
    · exact h.2

theorem box_bounded (pos : Fin 3 → Prop) (a b : Space) :
    Bornology.IsBounded (box pos a b) :=
  isCompact_Icc.isBounded.subset (box_sub _ _ _)

end Cubic81.Semi

end
end

section

/-! Fixed real windows for the two prime variables. -/

open scoped Classical
noncomputable section
namespace Cubic81.Semi

def matrix (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, t, t^2; 1, t^2-t-2, 2-t; 1, 2-t^2, 4+t-t^2]

def realMap (t : ℝ) : Space →ₗ[ℝ] Space := Matrix.toLin' (matrix t)
def body (t : ℝ) : Set Space := realMap t '' Set.Icc (-1 : Space) 1
def cube (d : ℝ) : Set Space :=
  box (fun _ => True) (fun _ => 1) (fun _ => 1+d)

structure GoodWindow (t d : ℝ) (Ω : Set Space) : Prop where
  hd : 0 < d
  hd1 : d < 1
  bounded : Bornology.IsBounded Ω
  frontier_null : MeasureTheory.volume (frontier Ω) = 0
  away : ∀ x ∈ closure Ω, ∀ i, x i ≠ 0
  volume_pos : 0 < vol Ω
  inside : ∀ x ∈ cube d, ∀ y ∈ Ω, x*y ∈ body t

theorem mem_cube {d : ℝ} {x : Space} :
    x ∈ cube d ↔ ∀ i, 1 ≤ x i ∧ x i < 1+d := by
  simp only [cube, mem_box, ite_true]

end Cubic81.Semi

end
end

section

/-! The embedding matrix and its covolume, with the sup norm at infinity. -/

open MeasureTheory Finset
open scoped Classical BigOperators
noncomputable section
namespace Cubic81.Semi

def coeff (x : Triple) : Space := ![(x.1 : ℝ), (x.2.1 : ℝ), (x.2.2 : ℝ)]

theorem norm_coeff (x : Triple) : ‖coeff x‖ = ‖x‖ := by
  suffices h : ∀ c : ℝ, 0 ≤ c → (‖coeff x‖ ≤ c ↔ ‖x‖ ≤ c) from
    le_antisymm ((h _ (norm_nonneg _)).mpr le_rfl) ((h _ (norm_nonneg _)).mp le_rfl)
  intro c hc
  rw [pi_norm_le_iff_of_nonneg hc, Prod.norm_def, Prod.norm_def]
  simp [coeff, Fin.forall_fin_succ, Int.norm_eq_abs]

theorem realMap_coeff (t : ℝ) (x : Triple) : realMap t (coeff x) = emb t x := by
  ext i
  fin_cases i <;>
    simp [matrix, realMap, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      emb, realPlaces, ev, rotation, rotate, coeff] <;> ring

theorem realMap_det {t : ℝ} (ht : t^3 = 3*t+1) : LinearMap.det (realMap t) = -9 := by
  rw [realMap, LinearMap.det_toLin', Matrix.det_fin_three]
  simp [matrix]
  linear_combination (3-3*t) * ht

theorem realMap_bijective {t : ℝ} (ht : t^3 = 3*t+1) : Function.Bijective (realMap t) := by
  have h : IsUnit (LinearMap.det (realMap t)) := by rw [realMap_det ht]; norm_num
  have hb := (LinearMap.equivOfIsUnitDet h).bijective
  simpa only [show (LinearMap.equivOfIsUnitDet h : Space → Space) = realMap t from
    funext (LinearMap.equivOfIsUnitDet_apply h)] using hb

def equiv {t : ℝ} (ht : t^3 = 3*t+1) : Space ≃L[ℝ] Space :=
  (LinearEquiv.ofBijective (realMap t) (realMap_bijective ht)).toContinuousLinearEquiv

theorem equiv_apply {t : ℝ} (ht : t^3 = 3*t+1) (x : Space) :
    equiv ht x = realMap t x := rfl

theorem realMap_injective {t : ℝ} (ht : t^3 = 3*t+1) : Function.Injective (realMap t) :=
  (equiv ht).injective

theorem norm_le_emb {t : ℝ} (ht : t^3 = 3*t+1) (x : Triple) :
    ‖x‖ ≤ ‖(equiv ht).symm.toContinuousLinearMap‖ * ‖emb t x‖ := by
  have h := (equiv ht).symm.toContinuousLinearMap.le_opNorm (emb t x)
  change ‖(equiv ht).symm (emb t x)‖ ≤ _ at h
  rw [← realMap_coeff, ← equiv_apply ht, (equiv ht).symm_apply_apply, norm_coeff] at h
  rw [equiv_apply,realMap_coeff] at h
  exact h

theorem emb_le_norm {t : ℝ} (ht : t^3 = 3*t+1) (x : Triple) :
    ‖emb t x‖ ≤ ‖(equiv ht).toContinuousLinearMap‖ * ‖x‖ := by
  rw [← norm_coeff x, ← realMap_coeff]
  exact (equiv ht).toContinuousLinearMap.le_opNorm _

theorem mem_points {t : ℝ} {Ω : Set Space} {v : Triple}
    (ht : t^3 = 3*t+1) (hΩ : Bornology.IsBounded Ω) :
    v ∈ points t Ω ↔ emb t v ∈ Ω := by
  obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp hΩ
  have h : (emb t ⁻¹' Ω).Finite := by
    refine (Supply.box3 (‖(equiv ht).symm.toContinuousLinearMap‖ * C)).finite_toSet.subset ?_
    intro x hx
    exact Supply.box_mem.mpr ((norm_le_emb ht x).trans
      (mul_le_mul_of_nonneg_left (hC (emb t x) hx) (norm_nonneg _)))
  simp only [points, dite_eq_left h, Set.Finite.mem_toFinset, Set.mem_preimage]

theorem vol_image {t : ℝ} (ht : t^3 = 3*t+1) (s : Set Space) :
    vol (realMap t '' s) = volume.real s := by
  rw [vol,measureReal_def,Measure.addHaar_image_linearMap,realMap_det ht,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal', measureReal_def]
  norm_num

theorem volume_real_Icc (a b : Space) :
    volume.real (Set.Icc a b) = ∏ i, max (b i - a i) 0 := by
  rw [measureReal_def,Real.volume_Icc_pi,ENNReal.toReal_prod]
  simp only [ENNReal.toReal_ofReal']

theorem volume_real_box (pos : Fin 3 → Prop) (a b : Space) :
    volume.real (box pos a b) = ∏ i, max (b i - a i) 0 := by
  rw [measureReal_def,box,volume_pi_pi,ENNReal.toReal_prod]
  apply prod_congr rfl
  intro i _
  split
  · exact Real.volume_real_Ico
  · exact Real.volume_real_Ioc

theorem vol_body {t : ℝ} (ht : t^3 = 3*t+1) : vol (body t) = 8 := by
  rw [body,vol_image ht,volume_real_Icc]
  norm_num

theorem vol_cube {d : ℝ} (hd : 0 ≤ d) : vol (cube d) = d^3 / 9 := by
  simp [vol,cube,volume_real_box, max_eq_left hd]

end Cubic81.Semi

end
end

section

/-! Independent sampling of two prime elements in specified real windows. -/

open Finset
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace Cubic81.Semi
open Edge

def primes (t : ℝ) (Ω : Set Space) (A : ℝ) (M : ℕ) (w : Residue.Ring M) : Finset Triple :=
  (points t ((fun s : Space => A⁻¹ • s) ⁻¹' Ω)).filter fun x => good x ∧ Residue.res M x = w

def measure (N : ℕ) (A B : Finset Triple) (y : Grid N) : ℂ :=
  𝔼 a ∈ A, 𝔼 b ∈ B, if reduce N (prod a b) = y then (1:ℂ) else 0

def sample {α : Type*} (N : ℕ) (J : Finset α) (A B : α → Finset Triple)
    (y : Grid N) : ℂ := 𝔼 i ∈ J, measure N (A i) (B i) y

variable {N : ℕ} [NeZero N] {α : Type*}

theorem measure_sum (A B : Finset Triple) (f : Grid N → ℂ) :
    (∑ y, measure N A B y * f y) = 𝔼 a ∈ A, 𝔼 b ∈ B, f (reduce N (prod a b)) := by
  simp only [measure, expect_mul]
  rw [← expect_sum_comm]
  apply expect_congr rfl
  intro a _
  rw [← expect_sum_comm]
  simp [ite_mul]

theorem wave_measure (A B : Finset Triple) (ξ : Freq N) :
    Fejer.wave (measure N A B) ξ = 𝔼 a ∈ A, 𝔼 b ∈ B, ξ (reduce N (prod a b)) :=
  measure_sum A B ξ

theorem sample_sum (J : Finset α) (A B : α → Finset Triple) (f : Grid N → ℂ) :
    (∑ y, sample N J A B y * f y) =
      𝔼 i ∈ J, 𝔼 a ∈ A i, 𝔼 b ∈ B i, f (reduce N (prod a b)) := by
  simp only [sample,expect_mul]
  rw [← expect_sum_comm]
  exact expect_congr rfl fun i _ => measure_sum _ _ f

theorem wave_sample (J : Finset α) (A B : α → Finset Triple) (ξ : Freq N) :
    Fejer.wave (sample N J A B) ξ = 𝔼 i ∈ J, Fejer.wave (measure N (A i) (B i)) ξ := by
  simp only [sample,Fejer.wave,expect_mul]
  rw [expect_sum_comm]

end Cubic81.Semi

end
end

section

/-! Convexity for the restricted Fourier norm under independent sampling. -/

open Finset
open scoped Classical BigOperators
noncomputable section
namespace Cubic81.Semi
open Edge

variable {N : ℕ} [NeZero N] {α : Type*} {J : Finset α}

theorem jensen (hJ : J.Nonempty) (f : α → ℂ) :
    ‖𝔼 i ∈ J, f i‖^2 ≤ 𝔼 i ∈ J, ‖f i‖^2 := by
  let m := 𝔼 i ∈ J, ‖f i‖
  have h : m^2 ≤ 𝔼 i ∈ J, ‖f i‖^2 := by
    have h₁ := expect_le_expect (s:=J) (fun i _ =>
      show 2*m*‖f i‖-m^2 ≤ ‖f i‖^2 by nlinarith [sq_nonneg (‖f i‖-m)])
    rw [expect_sub_distrib, ← mul_expect, expect_const hJ] at h₁
    change 2*m*m-m^2 ≤ _ at h₁
    linarith only [h₁]
  exact (pow_le_pow_left₀ (norm_nonneg _) (Fejer.norm_expect_le_avg J f) 2).trans h

theorem wave_sample_sub (hJ : J.Nonempty) (A B : α → Finset Triple) (ξ : Freq N) (z : ℂ) :
    ‖Fejer.wave (sample N J A B) ξ - z‖^2 ≤
      𝔼 i ∈ J, ‖Fejer.wave (measure N (A i) (B i)) ξ - z‖^2 := by
  rw [wave_sample]
  simpa only [expect_sub_distrib,expect_const hJ] using
    jensen hJ (fun i => Fejer.wave (measure N (A i) (B i)) ξ - z)

theorem wave_sample_bound (hJ : J.Nonempty) (A B : α → Finset Triple)
    (W : Finset (Freq N)) (f : Freq N → ℂ) {C : ℝ}
    (h : ∀ i ∈ J,
      (𝔼 ξ : Freq N, if ξ ∈ W then ‖Fejer.wave (measure N (A i) (B i)) ξ - f ξ‖^2
        else 0) ≤ C) :
    (𝔼 ξ : Freq N, if ξ ∈ W then ‖Fejer.wave (sample N J A B) ξ - f ξ‖^2
      else 0) ≤ C := by
  have hh := expect_le_expect h
  rw [expect_const hJ, expect_comm] at hh
  refine le_trans (expect_le_expect ?_) hh
  intro ξ _
  by_cases hξ : ξ ∈ W
  · simp only [ite_eq_left hξ]
    exact wave_sample_sub hJ A B ξ _
  simp only [ite_eq_right hξ,expect_const hJ, le_refl]

end Cubic81.Semi

end
end

section

/-! Counting mass and atom size for a product law with unique factor labels. -/

open Finset
open scoped Classical BigOperators
noncomputable section

namespace Cubic81.Semi
open Edge

variable {N : ℕ} {α : Type*} {J : Finset α} {A B : α → Finset Triple}
    {i : α} {a b : Triple} {y : Grid N}

theorem sample_hit (hy : sample N J A B y ≠ 0) :
    ∃ i ∈ J, ∃ a ∈ A i, ∃ b ∈ B i, reduce N (prod a b) = y := by
  unfold sample measure at hy
  obtain ⟨i,hi,h⟩ := exists_ne_zero_of_expect_ne_zero hy
  obtain ⟨a,ha,h⟩ := exists_ne_zero_of_expect_ne_zero h
  obtain ⟨b,hb,h⟩ := exists_ne_zero_of_expect_ne_zero h
  exact ⟨i,hi,a,ha,b,hb,by simpa using h⟩

theorem sample_atom (hi : i ∈ J) (ha : a ∈ A i) (hb : b ∈ B i)
    (hy : reduce N (prod a b) = y)
    (hu : ∀ j ∈ J, ∀ c ∈ A j, ∀ e ∈ B j,
      reduce N (prod c e) = y → i = j ∧ a = c ∧ b = e) :
    sample N J A B y = (((J.card : ℝ) * (A i).card * (B i).card)⁻¹ : ℝ) := by
  simp only [sample, measure, expect_eq_sum_div_card]
  rw [sum_eq_single_of_mem i hi]
  · rw [sum_eq_single_of_mem a ha]
    · rw [sum_eq_single_of_mem b hb]
      · simp only [hy,ite_true,Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_natCast]
        simp only [div_eq_mul_inv,mul_inv_rev]
        ring
      intro e he hne
      exact ite_eq_right (fun h => hne (hu i hi a ha e he h).2.2.symm)
    intro c hc hne
    rw [sum_eq_zero (fun e he => ite_eq_right (fun h => hne (hu i hi c hc e he h).2.1.symm))]
    exact zero_div _
  intro j hj hne
  refine div_eq_zero_iff.mpr (.inl (sum_eq_zero fun c hc => ?_))
  rw [sum_eq_zero (fun e he => ite_eq_right (fun h => hne (hu j hj c hc e he h).1.symm))]
  exact zero_div _

theorem sample_re_norm (y : Grid N) :
    (sample N J A B y).re = ‖sample N J A B y‖ := by
  have h : sample N J A B y = ((𝔼 i ∈ J, 𝔼 a ∈ A i, 𝔼 b ∈ B i,
      if reduce N (prod a b) = y then (1:ℝ) else 0 : ℝ) : ℂ) := by
    simp only [sample, measure, expect_eq_sum_div_card,Complex.ofReal_div,
      Complex.ofReal_sum,Complex.ofReal_natCast,apply_ite, Complex.ofReal_one, Complex.ofReal_zero]
  rw [h,Complex.ofReal_re,Complex.norm_real,Real.norm_eq_abs]
  exact (abs_of_nonneg (expect_nonneg (fun _ _ => expect_nonneg
    (fun _ _ => expect_nonneg (fun _ _ => by split <;> norm_num))))).symm

theorem sample_total [NeZero N] (hJ : J.Nonempty) (h : ∀ i ∈ J,
    (A i).Nonempty ∧ (B i).Nonempty) :
    (∑ y, ‖sample N J A B y‖) = 1 ∧ (∑ y, (sample N J A B y).re) = 1 := by
  have h₁ : (∑ y, sample N J A B y) = 1 := by
    have h' := sample_sum (N:=N) J A B (fun _ => 1)
    simp only [mul_one] at h'
    rw [h',← expect_const hJ (1:ℂ)]
    apply expect_congr rfl
    intro i hi
    simp only [expect_const (h i hi).1, expect_const (h i hi).2, expect_const hJ]
  have h₂ : (∑ y, (sample N J A B y).re) = 1 := by
    rw [← Complex.re_sum,h₁,Complex.one_re]
  exact ⟨by simp_rw [← sample_re_norm]; exact h₂,h₂⟩

end Cubic81.Semi

end
end

section

/-! Partition of the coefficient space into half-open cubes in any fixed residue. -/

open MeasureTheory Finset
open scoped Classical BigOperators
noncomputable section
namespace Cubic81.Semi
open Residue

variable {t : ℝ} {M : ℕ}

def tile (M : ℕ) (v : Triple) : Set Space :=
  box (fun _ => True) (coeff v) (fun i => coeff v i + (M : ℝ))

theorem mem_tile {v : Triple} {x : Space} :
    x ∈ tile M v ↔ ∀ i, coeff v i ≤ x i ∧ x i < coeff v i + M := by
  simp only [tile, mem_box, ite_true]

theorem volume_tile (M : ℕ) (v : Triple) :
    volume.real (tile M v) = (M:ℝ)^3 := by
  simp [tile,volume_real_box]

private lemma same_coord {u v : ℤ} {z : ℝ}
    (hd : (M:ℤ) ∣ u-v) (hu : (u:ℝ) ≤ z ∧ z < u+M)
    (hv : (v:ℝ) ≤ z ∧ z < v+M) : u = v := by
  have h : |(u:ℝ)-v| < M := abs_lt.mpr ⟨by linarith,by linarith⟩
  have h' : (u-v).natAbs < M := by
    rw [← Int.cast_sub] at h
    rw [← Nat.cast_lt (α := ℤ),Int.natCast_natAbs]
    exact_mod_cast h
  exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by simpa using h'))

theorem tile_disjoint {u v : Triple} (hc : res M u = res M v) (hne : u ≠ v) :
    Disjoint (tile M u) (tile M v) := by
  rw [Set.disjoint_left]
  intro z h₁ h₂
  obtain ⟨h₀,h₁',h₂'⟩ := (res_eq _ _ _).mp hc
  rw [mem_tile] at h₁ h₂
  exact hne (Prod.ext (same_coord h₀ (h₁ 0) (h₂ 0))
    (Prod.ext (same_coord h₁' (h₁ 1) (h₂ 1)) (same_coord h₂' (h₁ 2) (h₂ 2))))

private lemma find_coord (hM : 0 < M) (a : ℤ) (z : ℝ) :
    ∃ u : ℤ, (M:ℤ) ∣ u-a ∧ (u:ℝ) ≤ z ∧ z < u+M := by
  have hm : (0:ℝ) < M := by exact_mod_cast hM
  let k := ⌊(z-a)/M⌋
  have hk : (k:ℝ)*M ≤ z-a := (le_div_iff₀ hm).mp (Int.floor_le _)
  have hk' : z-a < ((k:ℝ)+1)*M := (div_lt_iff₀ hm).mp (Int.lt_floor_add_one _)
  refine ⟨a+M*k, by simp, ?_⟩
  push_cast
  constructor <;> linarith

theorem find_tile (hM : 0 < M) (x : Residue.Ring M) (z : Space) :
    ∃ v, res M v = x ∧ z ∈ tile M v := by
  obtain ⟨a,rfl⟩ := res_onto M x
  obtain ⟨u,hu,h₀⟩ := find_coord hM a.1 (z 0)
  obtain ⟨v,hv,h₁⟩ := find_coord hM a.2.1 (z 1)
  obtain ⟨w,hw,h₂⟩ := find_coord hM a.2.2 (z 2)
  refine ⟨(u,v,w), (res_eq _ _ _).mpr ⟨hu,hv,hw⟩, mem_tile.mpr ?_⟩
  intro i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

def cluster (t : ℝ) (M : ℕ) (s : Finset Triple) : Set Space :=
  realMap t '' (⋃ v ∈ s, tile M v)

theorem vol_cluster (ht : t^3 = 3*t+1) {x : Residue.Ring M} {s : Finset Triple}
    (hx : ∀ v ∈ s, res M v = x) :
    vol (cluster t M s) = s.card * (M : ℝ)^3 := by
  have hd : (s : Set Triple).PairwiseDisjoint (tile M) := fun u hu v hv huv =>
    tile_disjoint ((hx u hu).trans (hx v hv).symm) huv
  have hm (v : Triple) (_ : v ∈ s) : MeasurableSet (tile M v) := by
    simp only [tile, box, ite_true]
    exact (measurableSet_pi (Set.countable_univ)).mpr (.inl fun _ _ => measurableSet_Ico)
  have hf (v : Triple) (_ : v ∈ s) : volume (tile M v) ≠ ⊤ :=
    (Bornology.IsBounded.measure_lt_top (box_bounded _ _ _)).ne
  rw [cluster,vol_image ht,measureReal_biUnion_finset hd hm hf]
  simp [volume_tile]

def radius {t : ℝ} (ht : t^3 = 3*t+1) (M : ℕ) : ℝ :=
  ‖(equiv ht).toContinuousLinearMap‖ * M + 1

theorem radius_pos (ht : t^3 = 3*t+1) (M : ℕ) : 0 < radius ht M := by
  unfold radius
  positivity

theorem tile_dist (ht : t^3 = 3*t+1) {z : Space} {v : Triple} (hz : z ∈ tile M v) :
    ‖realMap t z - emb t v‖ < radius ht M := by
  have ha : ‖z - coeff v‖ ≤ M := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [Pi.sub_apply,Real.norm_eq_abs]
    have h := mem_tile.mp hz i
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [← realMap_coeff, ← map_sub]
  have hb := (equiv ht).toContinuousLinearMap.le_opNorm (z - coeff v)
  exact lt_of_le_of_lt (hb.trans (mul_le_mul_of_nonneg_left ha (norm_nonneg _)))
    (lt_add_one _)

theorem cluster_upper (ht : t^3 = 3*t+1) {s : Finset Triple} {z : Space}
    (hz : z ∈ cluster t M s) :
    ∃ v ∈ s, ‖z - emb t v‖ < radius ht M := by
  obtain ⟨u,hu,rfl⟩ := hz
  obtain ⟨v,hv,hvu⟩ := Set.mem_iUnion₂.mp hu
  exact ⟨v,hv,tile_dist ht hvu⟩

theorem cluster_lower (ht : t^3 = 3*t+1) (hM : 0 < M) (x : Residue.Ring M)
    {s : Finset Triple} {z : Space}
    (hs : ∀ v, res M v = x → ‖z - emb t v‖ < radius ht M → v ∈ s) :
    z ∈ cluster t M s := by
  obtain ⟨u,rfl⟩ := (realMap_bijective ht).surjective z
  obtain ⟨v,hv,hu⟩ := find_tile hM x u
  exact ⟨u,Set.mem_iUnion₂.mpr ⟨v, hs v hv (tile_dist ht hu), hu⟩,rfl⟩

end Cubic81.Semi

end
end

section

/-! Approximating a bounded Jordan region by scaled integral points. -/

open MeasureTheory Finset Metric Filter
open scoped Classical BigOperators Pointwise Topology
noncomputable section
namespace Cubic81.Semi

variable {t A r : ℝ} {Ω U : Set Space}

def dilate (Ω : Set Space) (A : ℝ) := (fun x : Space => A⁻¹ • x) ⁻¹' Ω

theorem dilate_bounded (hb : Bornology.IsBounded Ω) (hA : 0 < A) :
    Bornology.IsBounded (dilate Ω A) := by
  rw [dilate,Set.preimage_smul_inv₀ hA.ne']
  exact hb.smul₀ _

theorem vol_dilate (hA : 0 < A) (Ω : Set Space) :
    vol (dilate Ω A) = vol Ω * A^3 := by
  rw [vol,dilate,Set.preimage_smul_inv₀ hA.ne',measureReal_def,
    Measure.addHaar_smul_of_nonneg _ hA.le,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),vol,measureReal_def]
  simp only [Space, Module.finrank_pi, Fintype.card_fin]
  ring

theorem vol_mono (hb : Bornology.IsBounded U) (hs : Ω ⊆ U) :
    vol Ω ≤ vol U :=
  div_le_div_of_nonneg_right (measureReal_mono hs hb.measure_lt_top.ne) (by norm_num)

def lattice (t : ℝ) (Ω : Set Space) (A : ℝ) := points t (dilate Ω A)

theorem mem_lattice {v : Triple} (ht : t^3 = 3*t+1) (hb : Bornology.IsBounded Ω)
    (hA : 0 < A) : v ∈ lattice t Ω A ↔ A⁻¹ • emb t v ∈ Ω :=
  mem_points ht (dilate_bounded hb hA)

theorem dist_small {x y : Space} (hA : 0 < A) (h : ‖x-y‖ < r*A) :
    dist (A⁻¹ • x) (A⁻¹ • y) < r := by
  rw [dist_eq_norm, ← smul_sub, norm_smul_of_nonneg (inv_nonneg.mpr hA.le),
    inv_mul_lt_iff₀ hA, mul_comm]
  exact h

theorem lattice_bounds (ht : t^3 = 3*t+1) (hb : Bornology.IsBounded Ω)
    (hA : 0 < A) (h : radius ht 1 ≤ r*A) :
    ((lattice t Ω A).card:ℝ) ≤ vol (thickening r Ω) * A^3 ∧
    ∀ K : Set Space, thickening r K ⊆ Ω → vol K * A^3 ≤ (lattice t Ω A).card := by
  let s := lattice t Ω A
  have hr (y) (_ : y ∈ s) : Residue.res 1 y = Residue.res 1 0 := by
    rw [Residue.res_eq]
    simp [Supply.congruent]
  have hvol : vol (cluster t 1 s) = s.card := by simpa using vol_cluster ht hr
  have ho : cluster t 1 s ⊆ dilate (thickening r Ω) A := by
    intro z hz
    obtain ⟨v,hv,hd⟩ := cluster_upper ht hz
    change A⁻¹ • z ∈ thickening r Ω
    exact mem_thickening_iff.mpr
      ⟨A⁻¹ • emb t v,(mem_lattice ht hb hA).mp hv, dist_small hA (hd.trans_le h)⟩
  have hb' := dilate_bounded (Ω:=thickening r Ω) hb.thickening hA
  constructor
  · rw [← vol_dilate hA,← show vol _ = ((lattice t Ω A).card:ℝ) from hvol]
    exact vol_mono hb' ho
  intro K hK
  rw [← vol_dilate hA,← show vol _ = ((lattice t Ω A).card:ℝ) from hvol]
  apply vol_mono (hb'.subset ho)
  intro z hz
  change A⁻¹ • z ∈ K at hz
  apply cluster_lower ht (M:=1) (by decide) (Residue.res 1 0)
  intro v _ hd
  exact (mem_lattice ht hb hA).mpr (hK (mem_thickening_iff.mpr
    ⟨A⁻¹ • z,hz, by rw [dist_comm]; exact dist_small hA (hd.trans_le h)⟩))

theorem jordan_outer (hb : Bornology.IsBounded Ω) (hf : volume (frontier Ω) = 0)
    {δ : ℝ} (hδ : 0 < δ) : ∃ r > 0, vol (thickening (r+r) Ω) < vol Ω + δ := by
  have ht := tendsto_measure_thickening (μ:=volume) (s:=Ω)
    ⟨1,zero_lt_one,hb.thickening.measure_lt_top.ne⟩
  rw [measure_closure_of_null_frontier hf] at ht
  have h : Tendsto (fun s => vol (thickening s Ω)) (𝓝[>] 0) (𝓝 (vol Ω)) :=
    ((ENNReal.tendsto_toReal hb.measure_lt_top.ne).comp ht).div_const _
  have hp : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  obtain ⟨s,hs,hv⟩ := (hp.and ((tendsto_order.mp h).2 _ (lt_add_of_pos_right _ hδ))).exists
  exact ⟨s/2, by positivity, by rwa [add_halves]⟩

theorem jordan_inner (hb : Bornology.IsBounded Ω) (hf : volume (frontier Ω) = 0)
    {δ : ℝ} (hδ : 0 < δ) : ∃ K : Set Space, IsCompact K ∧
      vol Ω - δ < vol K ∧ ∃ r > 0, thickening (r+r) K ⊆ Ω := by
  have hi : volume (interior Ω) ≠ ⊤ := (hb.subset interior_subset).measure_lt_top.ne
  obtain ⟨K,hK,hc,hm⟩ := measurableSet_interior.exists_isCompact_lt_add hi
    (ENNReal.ofReal_pos.mpr (show 0 < 9*δ by positivity)).ne'
  have hv := (ENNReal.toReal_lt_toReal hi
    (ENNReal.add_ne_top.mpr ⟨hc.measure_lt_top.ne,ENNReal.ofReal_ne_top⟩)).mpr hm
  rw [ENNReal.toReal_add hc.measure_lt_top.ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity), measure_interior_of_null_frontier hf] at hv
  obtain ⟨s,hs,hsub⟩ := hc.exists_thickening_subset_open isOpen_interior hK
  refine ⟨K,hc,?_,s/2,by positivity,by rw [add_halves]; exact hsub.trans interior_subset⟩
  unfold vol
  simp only [measureReal_def]
  linarith

end Cubic81.Semi

end
end

section

/-! Prime counts in bounded Jordan regions at the three real places. -/

open Filter Real Finset Metric
open scoped Classical Topology
noncomputable section

namespace Cubic81.Semi
open Supply

variable {t A H C ε r : ℝ} {m : ℕ} {Ω U : Set Space} {w : Residue.Ring m}

theorem mem_primes {v : Triple} (ht : t^3 = 3*t+1) (hb : Bornology.IsBounded Ω)
    (hA : 0 < A) :
    v ∈ primes t Ω A m w ↔ A⁻¹ • emb t v ∈ Ω ∧ good v ∧ Residue.res m v = w := by
  change v ∈ (lattice t Ω A).filter _ ↔ _
  rw [mem_filter, mem_lattice ht hb hA]

theorem primes_select (t : ℝ) (Ω : Set Space) (A : ℝ) (m : ℕ) (a : Triple) :
    primes t Ω A m (Residue.res m a) = select m a (lattice t Ω A) := by
  simp only [primes,select,lattice,dilate,Residue.res_eq]

theorem lattice_bound (ht : t^3 = 3*t+1) (hb : Bornology.IsBounded Ω) :
    ∃ H : ℝ, 0 < H ∧ ∀ A : ℝ, 0 < A → ∀ v ∈ lattice t Ω A, ‖v‖ ≤ H*A := by
  obtain ⟨L,hL⟩ := isBounded_iff_forall_norm_le.mp hb
  refine ⟨‖(equiv ht).symm.toContinuousLinearMap‖ * |L|+1, by positivity, ?_⟩
  intro A hA v hv
  have h := hL _ ((mem_lattice ht hb hA).mp hv)
  rw [norm_smul_of_nonneg (inv_nonneg.mpr hA.le),inv_mul_le_iff₀ hA] at h
  calc
    _ ≤ _ := norm_le_emb ht v
    _ ≤ ‖(equiv ht).symm.toContinuousLinearMap‖ * (A*|L|) :=
      mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hA.le))
        (norm_nonneg _)
    _ ≤ _ := by linarith

private theorem padding (ht : t^3 = 3*t+1) (hb : Bornology.IsBounded Ω)
    (hu : Bornology.IsBounded U) (hr : 0 < r) (hs : thickening r Ω ⊆ U) :
    ∃ H > 0, ∃ ε > 0, ∀ A : ℝ, 1 ≤ A →
      lattice t U A ⊆ box3 (extent H A) ∧
      ∀ v, ∀ u ∈ lattice t Ω A, ‖v-u‖ ≤ ε*extent H A → v ∈ lattice t U A := by
  obtain ⟨H,hH,h⟩ := lattice_bound ht hu
  let c := ‖(equiv ht).toContinuousLinearMap‖+1
  have hc : 0 < c := by unfold c; positivity
  let ε := r/(2*c*(H+1))
  have he : 0 < ε := by unfold ε; positivity
  refine ⟨H,hH,ε,he,?_⟩
  intro A hA
  have hA' := zero_lt_one.trans_le hA
  refine ⟨fun v hv => box_mem.mpr ((h A hA' v hv).trans (Nat.le_ceil _)),?_⟩
  intro v u hu' hv
  have hext : (extent H A:ℝ) ≤ (H+1)*A :=
    (Nat.ceil_lt_add_one (mul_pos hH hA').le).le.trans (by linarith)
  have h₀ : ‖emb t v - emb t u‖ < r*A := by
    rw [← emb_sub]
    calc
      _ ≤ _ := emb_le_norm ht (v-u)
      _ ≤ c * (ε*((H+1)*A)) := mul_le_mul (le_add_of_nonneg_right zero_le_one)
        (hv.trans (mul_le_mul_of_nonneg_left hext he.le)) (norm_nonneg _) hc.le
      _ = r*A/2 := by unfold ε; field_simp
      _ < _ := by linarith [mul_pos hr hA']
  exact (mem_lattice ht hu hA').mpr (hs (mem_thickening_iff.mpr
    ⟨_,(mem_lattice ht hb hA').mp hu',dist_small hA' h₀⟩))

private theorem region_bounds (ht : t^3 = 3*t+1) (hb : Bornology.IsBounded Ω)
    (hu : Bornology.IsBounded U) (hr : 0 < r) (hs : thickening r Ω ⊆ U)
    (hm : 0 < m) (hw : IsUnit w) :
    ∃ C > 0, ∃ H > 0, ∃ ε > 0, ∀ᶠ A : ℝ in atTop,
      (∀ V, V*A^3 ≤ (lattice t Ω A).card →
        lowerGuess m C ε H V A ≤ (primes t U A m w).card * log (A^3)/A^3) ∧
      (∀ V, ((lattice t U A).card:ℝ) ≤ V*A^3 →
        (primes t Ω A m w).card * log (A^3)/A^3 ≤ upperGuess m C ε H V A) := by
  obtain ⟨a,rfl⟩ := Residue.res_onto m w
  obtain ⟨H,hH,ε,he,hpad⟩ := padding ht hb hu hr hs
  obtain ⟨C,hc⟩ := geometry_exists
  refine ⟨C,zero_lt_one.trans_le hc.ge,H,hH,ε,he,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (extent_tendsto hH).eventually (ready_eventually hc he hm)] with A hA hB
  obtain ⟨hq,hnear⟩ := hpad A hA.le
  obtain ⟨hl,hu'⟩ := global_bounds hc he hm hB (residue_coprime hw) hq hnear
  have ha := zero_lt_one.trans hA
  have hg : 0 ≤ log (A^3) := log_nonneg (one_le_pow₀ hA.le)
  have hp := weightConstant_pos hm
  have hp' : 0 < log (upperCut C (extent H A)) :=
    log_pos (one_lt_pow₀ (one_lt_mul_of_le_of_lt hc.ge hB.large) (by decide))
  have hp'' : 0 < log (lowerCut (extent H A)) := log_pos (hB.large.trans_le hB.edge)
  constructor
  · intro V hv
    rw [primes_select,lowerGuess]
    gcongr
    refine le_trans ?_ hl
    gcongr
  intro V hv
  rw [primes_select,upperGuess]
  gcongr
  refine hu'.trans ?_
  gcongr

theorem prime_jordan (ht : t^3 = 3*t+1) (hb : Bornology.IsBounded Ω)
    (hf : MeasureTheory.volume (frontier Ω) = 0) (hm : 0 < m) (hw : IsUnit w) :
    Tendsto (fun A : ℝ => ((primes t Ω A m w).card:ℝ)*log (A^3)/A^3) atTop
      (𝓝 (weightConstant m * vol Ω)) := by
  have hp := weightConstant_pos hm
  apply tendsto_order.mpr
  constructor
  · intro b h
    let δ := vol Ω - b/weightConstant m
    have hδ : 0 < δ := sub_pos.mpr ((div_lt_iff₀' hp).mpr h)
    obtain ⟨K,hK,hv,r,hr,hsub⟩ := jordan_inner hb hf hδ
    let U := thickening r K
    have hu : Bornology.IsBounded U := hK.isBounded.thickening
    have hn : thickening r U ⊆ Ω :=
      (thickening_thickening_subset r r K).trans hsub
    obtain ⟨C,hc,H,hH,ε,_,hreg⟩ := region_bounds ht hu hb hr hn hm hw
    have h₀ : b < weightConstant m * vol K := by
      rw [← div_lt_iff₀' hp]
      dsimp [δ] at hv
      linarith
    have h₁ := (tendsto_order.mp (lowerGuess_limit m hc hH ε (vol K))).1 _ h₀
    have h₂ : ∀ᶠ A : ℝ in atTop, radius ht 1 ≤ r*A :=
      (tendsto_id.const_mul_atTop hr).eventually_ge_atTop _
    filter_upwards [hreg,h₁,h₂,eventually_gt_atTop (0:ℝ)] with A hg hl hr' hA
    exact hl.trans_le (hg.1 _ ((lattice_bounds ht hu hA hr').2 K (Set.Subset.refl _)))
  intro b h
  let δ := b/weightConstant m - vol Ω
  have hδ : 0 < δ := sub_pos.mpr ((lt_div_iff₀' hp).mpr h)
  obtain ⟨r,hr,hv⟩ := jordan_outer hb hf hδ
  let U := thickening r Ω
  have hu : Bornology.IsBounded U := hb.thickening
  obtain ⟨C,_,H,hH,ε,_,hreg⟩ := region_bounds ht hb hu hr (Set.Subset.refl _) hm hw
  have h₀ : weightConstant m * vol (thickening (r+r) Ω) < b := by
    rw [← lt_div_iff₀' hp]
    dsimp [δ] at hv
    linarith
  have h₁ := (tendsto_order.mp (upperGuess_limit m hH C ε _)).2 _ h₀
  have h₂ : ∀ᶠ A : ℝ in atTop, radius ht 1 ≤ r*A :=
    (tendsto_id.const_mul_atTop hr).eventually_ge_atTop _
  filter_upwards [hreg,h₁,h₂,eventually_gt_atTop (0:ℝ)] with A hg hl hr' hA
  refine lt_of_le_of_lt (hg.2 _ ?_) hl
  exact (lattice_bounds ht hu hA hr').1.trans (mul_le_mul_of_nonneg_right
    (vol_mono hb.thickening (thickening_thickening_subset r r Ω)) (by positivity))

theorem primes_limit (ht : t^3 = 3*t+1) (hb : Bornology.IsBounded Ω)
    (hf : MeasureTheory.volume (frontier Ω) = 0)
    (_h₀ : ∀ s ∈ closure Ω, ∀ i, s i ≠ 0) (hm : 0 < m) (hw : IsUnit w) :
    Tendsto (fun A : ℝ => ((primes t Ω A m w).card:ℝ)*log (A^3)/A^3) atTop
      (𝓝 (weightConstant m * vol Ω)) := prime_jordan ht hb hf hm hw

end Cubic81.Semi

end
end

section

/-! Integer logarithmic scales, residue labels, and the product distribution. -/

open Filter Real Finset
open scoped Classical Topology
noncomputable section

namespace Cubic81.Semi
open Supply

def scales (T : ℕ) := Finset.Icc ⌈0.405*log T⌉₊ ⌊0.435*log T⌋₊

abbrev Index (M : ℕ) := ℕ × (Residue.Ring M)ˣ

def indices (M T : ℕ) [Fintype (Residue.Ring M)] : Finset (Index M) :=
  scales T ×ˢ univ

def left {M : ℕ} (t d : ℝ) (i : Index M) : Finset Triple :=
  primes t (cube d) (exp i.1) M i.2.val

def right {M : ℕ} (t : ℝ) (Ω : Set Space) (T : ℕ) (x : Residue.Ring M)
    (i : Index M) : Finset Triple :=
  primes t Ω (T / exp i.1) M (x * (i.2⁻¹).val)

def law (N : ℕ) {M : ℕ} [Fintype (Residue.Ring M)] (t d : ℝ) (Ω : Set Space)
    (T : ℕ) (x : Residue.Ring M) : Edge.Grid N → ℂ :=
  sample N (indices M T) (left t d) (right t Ω T x)

structure Scales (T : ℕ) (A B : ℝ) : Prop where
  positive : 1 < T
  first : 0 < A
  second : 0 < B
  mul : A*B = T
  small_lo : (T:ℝ)^(0.405:ℝ) ≤ A
  small_hi : A ≤ (T:ℝ)^(0.435:ℝ)
  large_lo : (T:ℝ)^(0.565:ℝ) ≤ B
  large_hi : B ≤ (T:ℝ)^(0.595:ℝ)

variable {M T : ℕ} {A B : ℝ}

theorem Scales.sizes (h : Scales T A B) :
    ((T:ℝ)^(0.4:ℝ) ≤ A ∧ A ≤ T) ∧ ((T:ℝ)^(0.4:ℝ) ≤ B ∧ B ≤ T) := by
  have ht : (1:ℝ) ≤ T := by exact_mod_cast h.positive.le
  refine ⟨⟨le_trans ?_ h.small_lo,h.small_hi.trans ?_⟩,
    le_trans ?_ h.large_lo,h.large_hi.trans ?_⟩
  · exact rpow_le_rpow_of_exponent_le ht (by norm_num)
  · exact (rpow_le_rpow_of_exponent_le ht (by norm_num : (0.435:ℝ) ≤ 1)).trans_eq
      (rpow_one _)
  · exact rpow_le_rpow_of_exponent_le ht (by norm_num)
  · exact (rpow_le_rpow_of_exponent_le ht (by norm_num : (0.595:ℝ) ≤ 1)).trans_eq
      (rpow_one _)

theorem scales_spec {j : ℕ} (ht : 1 < T) (hj : j ∈ scales T) :
    Scales T (exp j) (T / exp j) := by
  have ht' : 1 < (T:ℝ) := by exact_mod_cast ht
  have hT := zero_lt_one.trans ht'
  have hl := log_pos ht'
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
  have hx := (Nat.ceil_le.mp h₁)
  have hy := (Nat.le_floor_iff (by positivity : 0 ≤ 0.435*log T)).mp h₂
  have h₃ : (T:ℝ)^(0.405:ℝ) ≤ exp j := by
    rw [Real.rpow_def_of_pos hT,exp_le_exp]
    linarith
  have h₄ : exp j ≤ (T:ℝ)^(0.435:ℝ) := by
    rw [Real.rpow_def_of_pos hT,exp_le_exp]
    linarith
  have hp := exp_pos (j:ℝ)
  refine ⟨ht,hp,div_pos hT hp,mul_div_cancel₀ _ hp.ne',h₃,h₄,?_,?_⟩
  · rw [le_div_iff₀ hp]
    refine (mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ (T:ℝ)^(0.565:ℝ))).trans_eq ?_
    rw [← rpow_add hT,show (0.565:ℝ)+0.435=1 by norm_num,rpow_one]
  rw [div_le_iff₀ hp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₃ (by positivity))
  rw [← rpow_add hT,show (0.595:ℝ)+0.405=1 by norm_num,rpow_one]

theorem scales_card (hT : 100 ≤ log T) :
    log T / 50 ≤ ((scales T).card:ℝ) := by
  have hl : 0 ≤ log T := by linarith
  have h₁ := Nat.ceil_lt_add_one (by positivity : 0 ≤ 0.405*log T)
  have h₂ := Nat.lt_floor_add_one (0.435*log T)
  have h₃ : ⌈0.405*log T⌉₊ ≤ ⌊0.435*log T⌋₊ + 1 := by
    rw [← Nat.cast_le (α:=ℝ),Nat.cast_add,Nat.cast_one]
    linarith
  rw [scales,Nat.card_Icc,Nat.cast_sub h₃,Nat.cast_add,Nat.cast_one]
  linarith

theorem scales_nonempty (hT : 100 ≤ log T) : (scales T).Nonempty := by
  rw [← card_pos,← Nat.cast_pos (α:=ℝ)]
  exact lt_of_lt_of_le (by linarith) (scales_card hT)

theorem scales_gap {i j : ℕ} (h : i < j) : 2 * exp i < exp j := by
  calc
    _ < exp 1 * exp i := mul_lt_mul_of_pos_right (by linarith [exp_one_gt_d9]) (exp_pos _)
    _ ≤ _ := by
      rw [← exp_add,exp_le_exp]
      exact_mod_cast (show 1+i ≤ j by omega)

variable [Fintype (Residue.Ring M)]

theorem indices_nonempty (M : ℕ) [Fintype (Residue.Ring M)] (hT : 100 ≤ log T) :
    (indices M T).Nonempty :=
  (scales_nonempty hT).product univ_nonempty

theorem indices_card (M T : ℕ) [Fintype (Residue.Ring M)] :
    (indices M T).card = (scales T).card * phiK M := by
  rw [indices,card_product,card_univ,phiK,Nat.card_eq_fintype_card]

theorem indices_spec (ht : 1 < T) {i : Index M} (hi : i ∈ indices M T) :
    Scales T (exp i.1) (T / exp i.1) := scales_spec ht (mem_product.mp hi).1

end Cubic81.Semi

end
end

section

/-! Geometric control of the physical product and the sizes of its factors. -/

open Filter Real Finset
open scoped Classical Topology
noncomputable section

namespace Cubic81.Semi
open Supply

variable {t d A B : ℝ} {Ω : Set Space} {M T : ℕ} {r s : Residue.Ring M} {a b : Triple}

theorem box_frontier (pos : Fin 3 → Prop) (u v : Space) :
    MeasureTheory.volume (frontier (box pos u v)) = 0 := by
  apply Set.OrdConnected.null_frontier
  apply Set.ordConnected_pi
  intro i _
  split <;> infer_instance

theorem cube_frontier (d : ℝ) : MeasureTheory.volume (frontier (cube d)) = 0 :=
  box_frontier _ _ _

theorem cube_bounded (d : ℝ) : Bornology.IsBounded (cube d) := box_bounded _ _ _

theorem cube_pos (hd : 0 < d) : 0 < vol (cube d) := by
  rw [vol_cube hd.le]
  positivity

theorem mem_body (ht : t^3 = 3*t+1) (hA : 0 < A) :
    A⁻¹ • emb t a ∈ body t ↔ ‖a‖ ≤ A := by
  have h : (A⁻¹ • coeff a ∈ Set.Icc (-1 : Space) 1) ↔ ‖A⁻¹ • coeff a‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    simp only [Set.mem_Icc,Pi.le_def,Pi.neg_apply, Pi.one_apply,Real.norm_eq_abs, abs_le]
    exact forall_and.symm
  rw [norm_smul_of_nonneg (inv_nonneg.mpr hA.le),norm_coeff,inv_mul_le_iff₀ hA,mul_one] at h
  rw [body, ← realMap_coeff, ← map_smul, ← h]
  constructor
  · rintro ⟨x,hx,he⟩
    rwa [← realMap_injective ht he]
  exact fun hv => ⟨_,hv,rfl⟩

theorem product_inside (ht : t^3 = 3*t+1) (h : GoodWindow t d Ω) (hs : Scales T A B)
    (ha : a ∈ primes t (cube d) A M r) (hb : b ∈ primes t Ω B M s) :
    prod a b ∈ box3 T ∧ Residue.res M (prod a b) = r*s := by
  obtain ⟨ha,_,hr⟩ := (mem_primes ht (cube_bounded _) hs.first).mp ha
  obtain ⟨hb,_,hs'⟩ := (mem_primes ht h.bounded hs.second).mp hb
  refine ⟨box_mem.mpr ?_,by rw [Residue.res_mul,hr,hs']⟩
  have hh := h.inside _ ha _ hb
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,← mul_inv,hs.mul,← emb_mul ht] at hh
  exact (mem_body ht (by exact_mod_cast (zero_lt_one.trans hs.positive))).mp hh

theorem mass_formula (ht : t^3 = 3*t+1) (v : Triple) :
    mass v = ∏ i, |emb t v i| := by
  rw [← Finset.abs_prod]
  simp only [mass, nval, emb, places_prod ht]
  simp

theorem small_shape (ht : t^3 = 3*t+1) (hA : 0 < A)
    (ha : a ∈ primes t (cube d) A M r) (i : Fin 3) :
    A ≤ emb t a i ∧ emb t a i < (1+d)*A := by
  obtain ⟨hx,_,_⟩ := (mem_primes ht (cube_bounded _) hA).mp ha
  have hi := mem_cube.mp hx i
  simpa only [Pi.smul_apply,smul_eq_mul,le_inv_mul_iff₀ hA,inv_mul_lt_iff₀ hA,
    mul_one, one_mul, mul_comm A] using hi

theorem small_mass (ht : t^3 = 3*t+1) (hd : d < 1) (hA : 0 < A)
    (ha : a ∈ primes t (cube d) A M r) :
    A^3 ≤ mass a ∧ mass a < (2*A)^3 := by
  rw [mass_formula ht]
  have h (i) : A ≤ |emb t a i| ∧ |emb t a i| < 2*A := by
    obtain ⟨hl,hu⟩ := small_shape ht hA ha i
    rw [abs_of_nonneg (hA.le.trans hl)]
    exact ⟨hl,hu.trans (by nlinarith)⟩
  constructor
  · simpa using prod_le_prod₀ (s:=univ) (f:=fun _ : Fin 3 => A)
      (fun _ _ => hA.le) (fun i _ => (h i).1)
  simpa using prod_lt_prod_of_nonempty₀ (s:=univ) (g:=fun _ : Fin 3 => 2*A)
    (fun i _ => hA.trans_le (h i).1) (fun i _ => (h i).2) univ_nonempty

theorem large_mass (ht : t^3 = 3*t+1) (h : GoodWindow t d Ω) :
    ∃ q : ℝ, 0 < q ∧ ∀ (B : ℝ), 0 < B → ∀ b : Triple,
      B⁻¹ • emb t b ∈ Ω → q * B^3 ≤ mass b := by
  let f := fun x : Space => ∏ i, |x i|
  have hf : Continuous f := by unfold f; fun_prop
  have hn : Ω.Nonempty := by
    by_contra! he
    have hv := h.volume_pos
    simp [vol,he] at hv
  obtain ⟨v,hv,hmin⟩ := h.bounded.isCompact_closure.exists_isMinOn
    (hn.mono subset_closure) hf.continuousOn
  refine ⟨f v,prod_pos (fun i _ => abs_pos.mpr (h.away v hv i)),?_⟩
  intro B hB b hb
  have h₁ := hmin (subset_closure hb)
  change f v ≤ ∏ i, |(B⁻¹ • emb t b) i| at h₁
  simp only [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hB),
    prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,inv_pow,← mass_formula ht] at h₁
  exact (mul_comm _ _).le.trans ((le_inv_mul_iff₀ (pow_pos hB 3)).mp h₁)

theorem mass_late (ht : t^3 = 3*t+1) (h : GoodWindow t d Ω) :
    ∀ᶠ T : ℕ in atTop, ∀ {A B : ℝ}, Scales T A B → ∀ {M : ℕ} {r s : Residue.Ring M}
      {a b : Triple}, a ∈ primes t (cube d) A M r → b ∈ primes t Ω B M s →
      (T:ℝ)^(1.20:ℝ) ≤ mass a ∧ mass a ≤ (T:ℝ)^(1.32:ℝ) ∧
        (T:ℝ)^(1.68:ℝ) ≤ mass b := by
  obtain ⟨q,hq,hq'⟩ := large_mass ht h
  have hpow : Tendsto (fun T : ℕ => (T:ℝ)^(0.015:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.015)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hpow.eventually_ge_atTop 8,hpow.eventually_ge_atTop (1/q)]
    with T h₁ h₂ A B hs M r s a b ha hb
  have hT : 1 < (T:ℝ) := by exact_mod_cast hs.positive
  have hT' := zero_lt_one.trans hT
  obtain ⟨hl,hu⟩ := small_mass ht h.hd1 hs.first ha
  have hb' := hq' B hs.second b ((mem_primes ht h.bounded hs.second).mp hb).1
  refine ⟨le_trans ?_ hl,hu.le.trans ?_,le_trans ?_ hb'⟩
  · refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hs.small_lo 3)
    rw [← rpow_mul_natCast hT'.le]
    exact rpow_le_rpow_of_exponent_le hT.le (by norm_num)
  · rw [mul_pow]
    refine (mul_le_mul (by exact (show (2:ℝ)^3 ≤ 8 by norm_num).trans h₁)
      (pow_le_pow_left₀ hs.first.le hs.small_hi 3) (by have := hs.first; positivity) (by positivity)).trans_eq ?_
    rw [← rpow_mul_natCast hT'.le, ← rpow_add hT']
    norm_num
  · have hh : (T:ℝ)^(1.68:ℝ) ≤ (T:ℝ)^(1.68:ℝ)*(q*(T:ℝ)^(0.015:ℝ)) :=
      le_mul_of_one_le_right (by positivity) ((div_le_iff₀' hq).mp h₂)
    refine hh.trans (le_trans ?_ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hs.large_lo 3) hq.le))
    rw [mul_left_comm,← rpow_add hT',← rpow_mul_natCast hT'.le]
    norm_num

end Cubic81.Semi

end
end
