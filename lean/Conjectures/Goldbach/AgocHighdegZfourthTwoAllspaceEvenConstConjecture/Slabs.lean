import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.Layout
import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.Micro

-- SPDX-License-Identifier: Apache-2.0
/- Adapted for a quartic field of signature (2,1) from ProductLattice and ProductGrid in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/


-- SPDX-License-Identifier: Apache-2.0
/- Uniform control of the logarithmic preimage of a small perturbation. -/

open Finset Metric Filter
open scoped Classical Topology
noncomputable section
namespace Qrt2.LogGrid
open Semi
variable {r : ℝ} {v : Space}

lemma chart_lower (hr : tiny r) (hv : solid v) :
    ∃ b > 0, ∀ x : Space, ‖x‖ ≤ 2000*r → ∀ i : Places, b ≤ ‖place (Semi.ev (chart v x)) i‖ := by
  have h : ∀ᶠ b : ℝ in 𝓝[>] 0, ∀ i, b < ‖place (Semi.ev v) i‖ / 2 :=
    eventually_all.mpr fun i => mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (half_pos (norm_pos_iff.mpr (hv i))))
  obtain ⟨b,hb,hl⟩ := (Eventually.and (show ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b from self_mem_nhdsWithin) h).exists
  refine ⟨b,hb,?_⟩
  intro x hx i
  have hu := (place_norm _ i).trans_lt (hr.close x hx)
  rw [place_sub,place_one] at hu
  have ht := norm_sub_norm_le (1 : ℂ) (place (Semi.ev (pilot x)) i)
  rw [show ‖(1:ℂ)‖ = 1 by simp,norm_sub_rev] at ht
  have hm : 1/2 ≤ ‖place (Semi.ev (pilot x)) i‖ := by linarith only [ht,hu]
  rw [chart,ev_times,place_mul,norm_mul]
  exact (hl i).le.trans (by rw [div_eq_mul_one_div]; exact
    mul_le_mul_of_nonneg_left hm (norm_nonneg _))

lemma place_div (x y : Target) (i : Places) :
    place (x/y) i = place x i / place y i := by
  fin_cases i <;> simp [place]

def localLog (w : Target) : Target :=
  (Real.log (1+w.1), Real.log (1+w.2.1),Complex.log (1+w.2.2))

lemma place_localLog {w : Target} (h : ∀ i, ‖place w i‖ ≤ 1/2) (i : Places) :
    place (localLog w) i = Complex.log (1+place w i) := by
  have hs {x : ℝ} (hx : ‖(x:ℂ)‖ ≤ 1/2) : 0 ≤ 1+x := by
    rw [Complex.norm_real,Real.norm_eq_abs] at hx
    linarith [(abs_le.mp hx).1]
  have h₁ : 0 ≤ 1+w.1 := hs (h 0)
  have h₂ : 0 ≤ 1+w.2.1 := hs (h 1)
  fin_cases i <;> simp [place,localLog,Complex.ofReal_log h₁,Complex.ofReal_log h₂]

lemma perturb_chart (hr : tiny r) (hv : solid v) :
    ∃ L : ℝ, 0 < L ∧ ∃ d > 0, ∀ ε ∈ Set.Ioc (0:ℝ) d,
      ∀ x : Space, ‖x‖ ≤ 2000*r → ∀ y : Space, dist y (chart v x) < ε+ε →
      ∃ u : Space, chart v u = y ∧ ‖u-x‖ ≤ L*ε := by
  obtain ⟨C,hc,hf,hg⟩ := evLipschitz
  obtain ⟨b,hb,hl⟩ := chart_lower hr hv
  have hc' : 0 < C := zero_lt_one.trans_le hc
  refine ⟨C*(3/2)*(2*C/b),by positivity,b/(4*C),by positivity,?_⟩
  intro ε hε x hx y hy
  let z := chart v x
  let w : Target := Semi.ev (y-z) / Semi.ev z
  have hε' := hε.1
  have hsmall : 2*C/b*ε ≤ 1/2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hb]
    linarith only [(le_div_iff₀ (by positivity : 0 < 4*C)).mp hε.2]
  have hw (i : Places) : ‖place w i‖ ≤ 2*C/b*ε := by
    have h₁ : b ≤ ‖place (Semi.ev z) i‖ := hl x hx i
    rw [show w = Semi.ev (y-z) / Semi.ev z from rfl,place_div,norm_div,
      div_le_iff₀ (hb.trans_le h₁)]
    have hh := (place_norm _ i).trans (hf (y-z))
    rw [dist_eq_norm] at hy
    have hnum : ‖place (Semi.ev (y-z)) i‖ ≤ 2*C/b*ε*b := by
      rw [div_mul_eq_mul_div,div_mul_cancel₀ _ hb.ne']
      exact hh.trans ((mul_le_mul_of_nonneg_left hy.le hc'.le).trans_eq (by ring))
    exact hnum.trans (mul_le_mul_of_nonneg_left h₁ (by positivity))
  let l := localLog w
  have hl (i : Places) : place l i = Complex.log (1+place w i) :=
    place_localLog (fun j => (hw j).trans hsmall) i
  have hlog : ‖l‖ ≤ 3/2 * (2*C/b*ε) :=
    norm_bound fun i => (show ‖place l i‖ = ‖Complex.log (1+place w i)‖ by rw [hl]).trans_le <|
      (Complex.norm_log_one_add_half_le_self ((hw i).trans hsmall)).trans
        (mul_le_mul_of_nonneg_left (hw i) (by norm_num))
  refine ⟨x + Semi.ev.symm l,?_,?_⟩
  · rw [chart_add]
    apply Semi.ev.injective
    apply places_ext
    intro i
    have hn : 1 + place w i ≠ 0 := by
      intro he
      have he' : place w i = -1 := by linear_combination he
      have hq := (hw i).trans hsmall
      rw [he',show ‖-(1:ℂ)‖ = 1 by simp] at hq
      norm_num at hq
    rw [ev_chart,Semi.ev.apply_symm_apply,hl,Complex.exp_log hn,show w = Semi.ev (y-z) / Semi.ev z from rfl,place_div]
    change place (Semi.ev z) i * (1 + place (Semi.ev (y-z)) i / place (Semi.ev z) i) = place (Semi.ev y) i
    have hz : place (Semi.ev z) i ≠ 0 := chart_solid hv x i
    rw [mul_add,mul_one,mul_div_cancel₀ _ hz,map_sub,place_sub,add_sub_cancel]
  rw [add_sub_cancel_left]
  exact (hg l).trans ((mul_le_mul_of_nonneg_left hlog hc'.le).trans_eq (by ring))

end Qrt2.LogGrid
end


-- SPDX-License-Identifier: Apache-2.0
/- Exponential subdivision, adapted from ProductLattice in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

noncomputable section
namespace Qrt2.LogGrid
open Semi Finset
open scoped Classical BigOperators Pointwise

variable {v w x y : Space} {r δ : ℝ} {m k : ℕ} {p q : Digits}

def base (δ : ℝ) (p : Digits) : Space := fun i => p i * δ
def corner (v : Space) (δ : ℝ) (p : Digits) := chart v (base δ p)
def slab (v : Space) (δ : ℝ) (p : Digits) := cell (corner v δ p) δ

lemma solid_corner (hv : solid v) (δ : ℝ) (p : Digits) : solid (corner v δ p) :=
  chart_solid hv _

lemma slab_eq : slab v δ p = chart v '' blockBox (base δ p) δ := cell_shift ..

lemma mem_slab :
    y ∈ slab v δ p ↔
      ∃ x : Space, (∀ i, x i ∈ Set.Ico (p i * δ) ((p i + 1)*δ)) ∧ chart v x = y := by
  rw [slab_eq]
  simp only [Set.mem_image,block_iff,base,Set.mem_Ico,add_mul,one_mul]

lemma small_block (hδ : 0 ≤ δ) (hp : p ∈ digits m) :
    blockBox (base δ p) δ ⊆ blockBox 0 (m*δ) := by
  intro x hx
  apply block_zero.mpr
  intro i
  obtain ⟨h₁,h₂⟩ := block_iff.mp hx i
  have h : ((p i:ℝ)+1)*δ ≤ m*δ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast mem_digits.mp hp i) hδ
  rw [add_mul,one_mul] at h
  exact ⟨(mul_nonneg (Nat.cast_nonneg (p i)) hδ).trans h₁,h₂.trans_le h⟩

lemma slab_sub (v : Space) (hδ : 0 ≤ δ) (hp : p ∈ digits m) :
    slab v δ p ⊆ cell v (m*δ) := by
  rw [slab_eq]
  exact Set.image_mono (small_block hδ hp)

lemma slab_of_mem (hδ : 0 < δ) (hy : y ∈ cell v (m*δ)) :
    ∃ p ∈ digits m, y ∈ slab v δ p := by
  obtain ⟨s,hs,rfl⟩ := hy
  have h := block_zero.mp hs
  let p : Digits := fun i => ⌊s i/δ⌋₊
  have hq (i) := div_nonneg (h i).1 hδ.le
  refine ⟨p,mem_digits.mpr fun i => ?_,mem_slab.mpr ⟨s,fun i => ⟨?_,?_⟩,rfl⟩⟩
  · exact (Nat.floor_lt (hq i)).mpr ((div_lt_iff₀ hδ).mpr (h i).2)
  · exact (le_div_iff₀ hδ).mp (Nat.floor_le (hq i))
  exact (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one _)

lemma slab_unique (hv : solid v) (hδ : 0 < δ)
    (hr : tiny r) (hh : m*δ ≤ 2000*r) (ha : p ∈ digits m) (hb : q ∈ digits m)
    (hp : y ∈ slab v δ p) (hq : y ∈ slab v δ q) : p = q := by
  rw [slab_eq] at hp hq
  obtain ⟨s,hs,rfl⟩ := hp
  obtain ⟨t,ht,he⟩ := hq
  have hts := chart_inj hv (hr.cut _ ((block_norm (small_block hδ.le hb ht)).trans hh))
    (hr.cut _ ((block_norm (small_block hδ.le ha hs)).trans hh)) he
  subst t
  funext i
  obtain ⟨hl,hu⟩ := block_iff.mp hs i
  obtain ⟨hl',hu'⟩ := block_iff.mp ht i
  unfold base at hl hl' hu hu'
  have h₁ : (p i:ℝ) < q i+1 := lt_of_mul_lt_mul_right (by rw [add_mul,one_mul];exact hl.trans_lt hu') hδ.le
  have h₂ : (q i:ℝ) < p i+1 := lt_of_mul_lt_mul_right (by rw [add_mul,one_mul];exact hl'.trans_lt hu) hδ.le
  norm_cast at h₁ h₂
  omega

lemma corner_first (v : Space) (δ : ℝ) (k : ℕ) (p q : Digits) :
    corner v δ (first k p+q) = corner (corner v (k*δ) p) δ q := by
  unfold corner
  rw [← chart_add]
  congr 1
  funext i
  simp only [base,first,Pi.add_apply,Nat.cast_add,Nat.cast_mul]
  ring

lemma slab_first (v : Space) (δ : ℝ) (k : ℕ) (p q : Digits) :
    slab v δ (first k p+q) = slab (corner v (k*δ) p) δ q := by
  rw [slab,corner_first]; rfl

lemma slab_coupled {a : Digits} (hδ : 0 < δ)
    (ha : a ∈ digits 2) (hx : x ∈ slab unity δ p)
    (hy : y ∈ slab v δ q) {z : Space} (hz : z ∈ slab v δ (a+p+q)) :
    ∃ s t : Space, times x y = chart v s ∧ z = chart v t ∧ ‖s-t‖ ≤ 2*δ ∧
      s ∈ blockBox (base δ p) δ + blockBox (base δ q) δ := by
  obtain ⟨u,hu,rfl⟩ := mem_slab.mp hx
  obtain ⟨w,hw,rfl⟩ := mem_slab.mp hy
  obtain ⟨t,ht,rfl⟩ := mem_slab.mp hz
  refine ⟨u+w,t,by rw [chart_mul,one_times],rfl,?_,?_⟩
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    obtain ⟨h₁,h₂⟩ := hu i
    obtain ⟨h₃,h₄⟩ := hw i
    obtain ⟨h₅,h₆⟩ := ht i
    simp only [Pi.add_apply,Nat.cast_add] at h₅ h₆
    have hb : (a i:ℝ) ≤ 1 := by
      exact_mod_cast (show a i ≤ 1 from Nat.le_of_lt_succ (mem_digits.mp ha i))
    rw [Pi.sub_apply,Pi.add_apply,Real.norm_eq_abs,abs_le]
    constructor <;> linarith only [h₁,h₂,h₃,h₄,h₅,h₆,
      mul_le_mul_of_nonneg_right hb hδ.le,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (a i)) hδ.le]
  · exact ⟨u,block_iff.mpr (by simpa only [base,Set.mem_Ico,add_mul,one_mul] using hu),
      w,block_iff.mpr (by simpa only [base,Set.mem_Ico,add_mul,one_mul] using hw),rfl⟩

lemma scale_simple (v : Space) (δ : ℝ) (m : ℕ) :
    simpleVol v δ * (m:ℝ)^4 = simpleVol v (m*δ) := by
  unfold simpleVol
  ring

lemma volume_squeeze (v : Space) (hδ : 0 ≤ δ) (hp : p ∈ digits m)
    (hr : tiny r) (ht : (m:ℝ)*δ ≤ 2000*r) :
    (1-fluct)*simpleVol v δ ≤ vol (slab v δ p) ∧
      vol (slab v δ p) ≤ (1+fluct)*simpleVol v δ := by
  rw [slab_eq]
  simpa only [simpleVol,block_measure _ hδ] using
    volume_chart v hr (block_measurable (base δ p) δ)
      (fun _ hx => (block_norm (small_block hδ hp hx)).trans ht)

lemma volume_compare {v : Space} (_hv : solid v) (hδ : 0 ≤ δ) (hp : p ∈ digits m)
    (hr : tiny r) (ht : (m:ℝ)*δ ≤ 2000*r) :
    vol (slab v δ p) * (m:ℝ)^4 ≤ (1+1/10^31) * vol (cell v (m*δ)) ∧
    vol (cell v (m*δ)) ≤ (1+1/10^31) * (vol (slab v δ p) * (m:ℝ)^4) := by
  have h := volume_squeeze v hδ hp hr ht
  have hy := cell_volume v hr (by positivity) ht
  have he : 1+fluct ≤ (1+1/10^31)*(1-fluct) := by norm_num [fluct]
  have hx := mul_le_mul_of_nonneg_right he (simple_nonneg v (by positivity : 0 ≤ (m:ℝ)*δ))
  rw [← scale_simple] at hy hx
  have hm : 0 ≤ (m:ℝ)^4 := by positivity
  constructor
  · linarith only [mul_le_mul_of_nonneg_right h.2 hm,hx,hy.1]
  linarith only [mul_le_mul_of_nonneg_right h.1 hm,hx,hy.2]

end Qrt2.LogGrid
end


-- SPDX-License-Identifier: Apache-2.0
/- Uniform estimates for the boundary layer of a logarithmic microcell,
and a translation independent version for ordinary coefficient cubes. -/

open Finset Metric MeasureTheory
open scoped Classical
noncomputable section
namespace Qrt2.Sieve
open Semi LogGrid

private lemma larger_block {δ h r : ℝ} {m : ℕ} {p : Digits} (hδ : 0 < δ)
    (hp : p ∈ digits m) (hs : (m:ℝ)*δ ≤ 1002*r) (hb : 2*h ≤ δ)
    {x : Space} (hx : x ∈ blockBox (padded (base δ p) h) (δ+2*h)) :
    ‖x‖ ≤ 2000*r := by
  have hm : 1 ≤ (m:ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.zero_le _ |>.trans_lt (mem_digits.mp hp 0))
  have hh : δ ≤ 1002*r := (le_mul_of_one_le_left hδ.le hm).trans hs
  have hr : 0 < r := by linarith
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  obtain ⟨h₁,h₂⟩ := block_iff.mp hx i
  dsimp [padded,base] at h₁ h₂
  have hu : ((p i:ℝ)+1)*δ ≤ m*δ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast mem_digits.mp hp i) hδ.le
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith only [h₁,h₂,hb,hu,hs,hh,hr,
    show 0 ≤ (p i:ℝ)*δ by positivity]

theorem slab_shapes {r : ℝ} {v : Space} (hr : tiny r) (hv : solid v) :
    ∃ L > 0, ∃ J > 0, ∃ b > 0, ∃ d > 0, ∀ {m : ℕ} {p : Digits} {δ : ℝ}, 0 < δ →
      p ∈ digits m → (m:ℝ)*δ ≤ 1002*r → Shape L J b d δ (slab v δ p) := by
  obtain ⟨L,hl,d,hd,hi⟩ := perturb_chart hr hv
  have hj := jac_pos hv
  have hf : 0 < 1-fluct := by linarith only [fluct_small]
  have hf' := fluct_pos
  refine ⟨L,hl,400000*((1+fluct)*jac v)*L,by positivity,(1-fluct)*jac v,
    by positivity,d,hd,?_⟩
  intro m p δ hδ hp hs
  have hs' : (m:ℝ)*δ ≤ 2000*r := by linarith only [hr.pos,hs]
  refine ⟨cell_bounded (solid_corner hv _ _) _,?_,?_⟩
  · rw [mul_assoc]
    exact (volume_squeeze v hδ.le hp hr hs').1
  intro ε he h
  have hm : 1 ≤ (m:ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.zero_le _ |>.trans_lt (mem_digits.mp hp 0))
  have hu : δ ≤ 4 := by
    have h₂ := (le_mul_of_one_le_left hδ.le hm).trans hs
    have h₃ := hr.small
    norm_num at h₃
    linarith only [h₂,h₃]
  rw [slab_eq]
  apply image_rim (chart v) (by positivity) he.1.le hl.le h hu (fun _ hs => chart_bounded v hs)
  · intro S hS hS'
    rw [mul_assoc]
    exact (volume_chart v hr hS' (fun _ hx => larger_block hδ hp hs h (hS hx))).2
  exact fun x hx => hi ε he x ((block_norm (small_block hδ.le hp hx)).trans hs')

end Qrt2.Sieve
end
