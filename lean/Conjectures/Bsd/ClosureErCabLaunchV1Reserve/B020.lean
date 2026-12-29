import Conjectures.Bsd.ClosureErVerbatimHxArchiveW28Reserve
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.B019
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2

-- OAI.NumberTheory.RankCircuits.Bose.Linearize
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Bose

open MeasureTheory
open scoped CompactlySupported

section Linear

variable {V : Type} [AddCommGroup V] [Module ℝ V]

def Extends (S : Set (V × ℝ)) (x : V × ℝ) : Prop :=
  ∀ y ∈ S, ∀ r : ℝ, 0 < r → y + r • x ∈ S

variable {S : Set (V × ℝ)} {x y : V × ℝ}

lemma Extends.zero : Extends S 0 :=
  fun _ hy _ _ => by simpa

lemma Extends.add (hx : Extends S x) (hy : Extends S y) :
    Extends S (x+y) := fun z hz r hr => by
  rw [smul_add, ← add_assoc]
  exact hy _ (hx _ hz r hr) _ hr

lemma Extends.smul (hx : Extends S x) {t : ℝ} (ht : 0 < t) :
    Extends S (t • x) := fun z hz r hr => by
  rw [smul_smul]
  exact hx _ hz _ (mul_pos hr ht)

private def rel (S : Set (V × ℝ)) (x : V × ℝ) : Submodule ℝ (V × ℝ) := {
  carrier := {y | ∃ a b, Extends S a ∧ Extends S b ∧ ∃ r : ℝ, y = a - b + r • x}
  zero_mem' := ⟨0,0,.zero,.zero,0,by simp⟩
, add_mem' := by
    rintro _ _ ⟨a,b,ha,hb,r,rfl⟩ ⟨c,d,hc,hd,t,rfl⟩
    exact ⟨_,_,ha.add hc,hb.add hd,r+t,by rw [add_smul]; abel⟩
  smul_mem' := by
    rintro r _ ⟨a,b,ha,hb,t,rfl⟩
    rcases lt_trichotomy 0 r with h | rfl | h
    · exact ⟨_,_,ha.smul h,hb.smul h,r*t,by rw [smul_add,smul_sub,smul_smul]⟩
    · exact ⟨0,0,.zero,.zero,0,by simp⟩
    · exact ⟨_,_, hb.smul (neg_pos.mpr h),ha.smul (neg_pos.mpr h),r*t,
        by rw [smul_add,smul_sub,smul_smul,neg_smul,neg_smul]; abel⟩ }

private lemma rotate (h0 : 0 ∈ S) (hx : x ∈ S) (hy : y ∈ rel S x) :
    ∃ c ∈ S, ∃ d ∈ S, ∃ s : ℝ, 0 < s ∧ s • y = d - c := by
  obtain ⟨a,b,ha,hb,r,rfl⟩ := hy

  rcases lt_trichotomy 0 r with h | rfl | h
  · have hp := inv_pos.mpr h
    exact ⟨_,hb _ h0 _ hp,_,ha _ hx _ hp,_,hp, by
      rw [smul_add,smul_sub,smul_smul,inv_mul_cancel₀ h.ne',one_smul]; abel⟩
  · exact ⟨_,hb _ h0 _ zero_lt_one,_,ha _ h0 _ zero_lt_one,_,zero_lt_one,by simp⟩
  · have hp : 0 < -r⁻¹ := neg_pos.mpr (inv_neg''.mpr h)
    exact ⟨_,hb _ hx _ hp,_,ha _ h0 _ hp,_,hp,by
      rw [smul_add,smul_sub,smul_smul,neg_mul,inv_mul_cancel₀ h.ne,neg_smul (1:ℝ),one_smul]
      abel⟩

variable [PartialOrder V] [IsOrderedAddMonoid V] [PosSMulMono ℝ V]

lemma linearize (h0 : 0 ∈ S) (hx : x ∈ S)
    (hm : ∀ a ∈ S, ∀ b ∈ S, a.1 ≤ b.1 → a.2 ≤ b.2)
    (hd : ∀ v : V, ∃ y, Extends S y ∧ v ≤ y.1) :
    ∃ g : V →ₗ[ℝ] ℝ, Monotone g ∧ g x.1 = x.2 ∧ ∀ y, Extends S y → g y.1 = y.2 := by
  have pos y (hy : y ∈ rel S x) (h : 0 ≤ y.1) : 0 ≤ y.2 := by
    obtain ⟨a,ha,b,hb,r,hr,e⟩ := rotate h0 hx hy

    have h' : 0 ≤ (r • y).1 := smul_nonneg hr.le h
    rw [e] at h'
    have h'' : 0 ≤ (r • y).2 := by
      rw [e]
      exact sub_nonneg.mpr (hm _ ha _ hb (sub_nonneg.mp h'))
    exact nonneg_of_mul_nonneg_right h'' hr
  let f := (rel S x).toLinearPMap
  have hf : f.graph = rel S x := by
    apply Submodule.toLinearPMap_graph_eq
    intro y hy he
    exact le_antisymm (neg_nonneg.mp (pos _ ((rel S x).neg_mem hy)
      (by simp [he]))) (pos _ hy he.ge)
  have mem y (he : Extends S y) : y ∈ rel S x := ⟨y,0,he,.zero,0,by simp⟩
  obtain ⟨g,hg,hpos⟩ := riesz_extension (PointedCone.positive ℝ V) f
    (fun y hy => pos (y,f y) (by rw [← hf]; exact f.mem_graph y) hy)
    (fun v => by
      obtain ⟨y,he,hle⟩ := hd (-v)
      have := mem _ he
      rw [← hf,f.mem_graph_iff] at this
      obtain ⟨a,ha,-⟩ := this
      exact ⟨a,neg_le_iff_add_nonneg.mp (by rw [ha]; exact hle)⟩)
  have hg' y (hy : y ∈ rel S x) : g y.1 = y.2 := by
    rw [← hf, f.mem_graph_iff] at hy
    obtain ⟨a,ha,he⟩ := hy
    rw [← ha,hg,he]

  refine ⟨g,?_,hg' _ ⟨0,0,.zero,.zero,1,by simp⟩,fun y hy => hg' y (mem y hy)⟩
  intro a b hab
  rw [← sub_nonneg, ← map_sub]
  exact hpos _ (sub_nonneg.mpr hab)

omit [PartialOrder V] [IsOrderedAddMonoid V] [PosSMulMono ℝ V] in
lemma Extends.sum {ι : Type*} (s : Finset ι) (e : ι → V × ℝ) (h : ∀ i, Extends S (e i)) :
    Extends S (∑ i ∈ s, e i) :=
  Finset.sum_induction _ _ (@Extends.add _ _ _ S) .zero (fun i _ => h i)

end Linear

variable {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

lemma representing {S : Set ((X →C_c ℝ) × ℝ)} {x} (h0 : 0 ∈ S) (hx : x ∈ S)
    (hm : ∀ a ∈ S, ∀ b ∈ S, a.1 ≤ b.1 → a.2 ≤ b.2)
    (hc : ∀ z : X, ∃ y, Extends S y ∧ 0 ≤ y.1 ∧ 0 < y.1 z) :
    ∃ μ : Measure X, IsLocallyFiniteMeasure μ ∧ (∫ z, x.1 z ∂μ) = x.2 ∧
      ∀ y, Extends S y → (∫ z, y.1 z ∂μ) = y.2 := by
  have : PosSMulMono ℝ (X →C_c ℝ) :=
    ⟨fun _ hs _ _ h z => mul_le_mul_of_nonneg_left (h z) hs⟩
  suffices hd : ∀ v, ∃ y, Extends S y ∧ v ≤ y.1 by
    obtain ⟨g,hg,h1,h2⟩ := linearize h0 hx hm hd
    exact ⟨RealRMK.rieszMeasure ⟨g,hg⟩,inferInstance,
      (RealRMK.integral_rieszMeasure _ _).trans h1,
      fun y hy => (RealRMK.integral_rieszMeasure _ _).trans (h2 y hy)⟩
  intro f
  have cov z : ∃ y, Extends S y ∧ 0 ≤ y.1 ∧ f z < y.1 z := by
    obtain ⟨y,hy,hn,hp⟩ := hc z
    obtain ⟨r,hr,h⟩ : ∃ r : ℝ, 0 < r ∧ f z / y.1 z < r :=
      (exists_gt (max 0 (f z / y.1 z))).imp (fun r => max_lt_iff.mp)
    exact ⟨_,hy.smul hr,smul_nonneg hr.le hn,(div_lt_iff₀ hp).mp h⟩
  choose e he hn hp using cov
  obtain ⟨s,hs⟩ := f.hasCompactSupport.elim_finite_subcover
    (fun z => {w | f w < (e z).1 w}) (fun z => isOpen_lt f.continuous (e z).1.continuous)
    (fun w _ => Set.mem_iUnion.mpr ⟨w,hp w⟩)

  refine ⟨_,.sum s e he,fun z => ?_⟩
  rw [Prod.fst_sum,CompactlySupportedContinuousMap.sum_apply]
  by_cases hz : z ∈ tsupport f
  · obtain ⟨w,hw,h⟩ := Set.mem_iUnion₂.mp (hs hz)
    exact le_trans (show f z < (e w).1 z from h).le
      (Finset.single_le_sum (fun i _ => hn i z) hw)
  · rw [image_eq_zero_of_notMem_tsupport hz]
    exact Finset.sum_nonneg (fun i _ => hn i z)
end Bose
end RankCircuits
end NumberTheory
end OAI
end
end

-- OAI.NumberTheory.RankCircuits.Crystal.Duet
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal.Deck
open NSA OAI.NumberTheory.RankCircuits.Igneous ScaleSeq Growth

abbrev StdDuet (r : Rack) := r.Level × r.Copy × r.Copy

def StdDuet.slot {r : Rack} (d : StdDuet r) (i : Fin 2) : r.Row :=
  (d.1, decide (i=0), if i=0 then d.2.1 else d.2.2)

lemma StdDuet.inj {r : Rack} (d : StdDuet r) : Function.Injective d.slot := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [slot]

abbrev Duet := (OAI.NumberTheory.RankCircuits.NSA.ProdObj Level ((OAI.NumberTheory.RankCircuits.NSA.ProdObj Copy Copy)))

def duetRow (d : Duet) (i : fixed (Fin 2)) : Row := by
  classical
  exact row (ifst d) (if i = 0 then std true else std false)
    (if i = 0 then ifst (isnd d) else isnd (isnd d))

private lemma duetCases (i : fixed (Fin 2)) : i = 0 ∨ i = 1 := by
  obtain ⟨j,a,h⟩ := exists_rep_hy i
  change i = std (0 : Fin 2) ∨ i = std (1 : Fin 2)
  rw [h.eq_iff (rep_std j (0 : Fin 2)), h.eq_iff (rep_std j (1 : Fin 2))]
  apply Ultrafilter.eventually_or.mp
  apply Filter.Eventually.of_forall
  intro t
  have h2 (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> decide
  exact h2 (a t)
private theorem duet_one_ne : (1 : fixed (Fin 2)) ≠ 0 := by
  change std (1 : Fin 2) ≠ std (0 : Fin 2)
  exact fun e => (by decide : (1 : Fin 2) ≠ 0) (std_inj.mp e)

lemma duetRow_inj (d : Duet) : Function.Injective (duetRow d) := by
  intro i j h
  have e := congrArg rowBit h
  rcases duetCases i with rfl | rfl <;> rcases duetCases j with rfl | rfl
  · rfl
  · simp [duetRow,duet_one_ne,rowBit,row] at e
  · simp [duetRow,duet_one_ne,rowBit,row] at e
  · rfl

@[simp] lemma duetRow_level (d i) : rowLevel (duetRow d i) = ifst d := by
  simp [duetRow,rowLevel,row]
@[simp] lemma duetRow_true (d) : rowBit (duetRow d 0) = std true := by
  simp [duetRow,rowBit,row]
@[simp] lemma duetRow_false (d) : rowBit (duetRow d 1) = std false := by
  simp [duetRow,duet_one_ne,rowBit,row]

def duet (l : Level) (h v : Copy) : Duet := ipair l (ipair h v)

@[simp] lemma duetRow_h (l h v) :
    duetRow (duet l h v) 0 = row l (std true) h := by simp [duetRow,duet]
@[simp] lemma duetRow_v (l h v) :
    duetRow (duet l h v) 1 = row l (std false) v := by simp [duetRow,duet_one_ne,duet]

def StdDuet.Next {r : Rack} (a b : StdDuet r) : Prop :=
  b.1.val = a.1.val + 1

lemma StdDuet.Next.ne {r : Rack} {a b : StdDuet r} (h : a.Next b) (i j) :
    a.slot i ≠ b.slot j := by
  intro e
  have : a.1.val = b.1.val := congrArg (fun x => x.1.val) e
  unfold Next at h; omega

def Adjacent (a b : Duet) : Prop :=
  hval (ifst b) = hval (ifst a) + 1

lemma Adjacent.ne {a b : Duet} (h : Adjacent a b) (i j) :
    duetRow a i ≠ duetRow b j := by
  intro e
  have r := congrArg (fun z => hval (rowLevel z)) e
  simp only [duetRow_level] at r
  unfold Adjacent at h
  exact (ne_of_lt (lt_add_of_pos_right (hval (ifst a)) zero_lt_one)) (r.trans h)

end OAI.NumberTheory.RankCircuits.Crystal.Deck
end
end

-- OAI.NumberTheory.RankCircuits.Crystal.Round
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal.Deck

abbrev Two := Fin 2
abbrev Square := Matrix Two Two

def cup {R} [Ring R] (p a : R) : Square R := !![a,p;-p,0]

lemma cup_det {R} [CommRing R] (p a : R) :
    (cup p a).det = p ^ 2 := by simp [cup, Two, sq]

lemma cup_map {R S} [Ring R] [Ring S] (f : R →+* S) (p a : R) :
    (cup p a).map f = cup (f p) (f a) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [cup]

lemma cup_smul {R} [Ring R] (x p a : R) :
    x • cup p a = cup (x*p) (x*a) := by
  simp [cup]

structure Suede (R : Type*) where
  (a b c d : R)

variable {R : Type*}

def Suede.mat [Ring R] (W : Suede R) (p : R) :=
  cup p W.a * cup p W.b * cup p W.c * cup 1 W.d

lemma Suede.det [CommRing R] (W : Suede R) (p : R) :
    (W.mat p).det = p ^ 6 := by
  simp only [mat, Matrix.det_mul, cup_det]
  ring

open Matrix

private lemma cup_factor [Field R] (A : Square R) (h : A.det = 1) (d : R)
    (b : R) (nz : b ≠ 0) (hb : b = A 1 0 - A 1 1 * d) :
    cup 1 ((1 - A 0 0 + A 0 1*d) / b) *
      cup 1 b * cup 1 ((1 - A 1 1)/b) * cup 1 d = A := by
  rw [Matrix.det_fin_two] at h
  simp [cup, Two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> subst b
  · linear_combination d * h
  · linear_combination h
  · ring
  · ring

def Tucked (A : Square ℂ) (r : ℝ) : Prop :=
  ∀ i j, ‖A i j‖ ≤ r

variable {A B : Square ℂ} {r s : ℝ}

lemma Tucked.nonneg (h : Tucked A r) : 0 ≤ r :=
  le_trans (norm_nonneg _) (h 0 0)

lemma Tucked.add (h : Tucked A r) (h' : Tucked B s) :
    Tucked (A+B) (r+s) :=
  fun i j => le_trans (norm_add_le ..) (add_le_add (h i j) (h' i j))

lemma Tucked.neg (h : Tucked A r) : Tucked (-A) r := by
  intro i j; simpa using h i j

lemma Tucked.mul (h : Tucked A r) (h' : Tucked B s) :
    Tucked (A*B) (2 * (r*s)) := by
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_two, two_mul]
  apply le_trans (norm_add_le ..)
  simp only [norm_mul]
  exact add_le_add
    (mul_le_mul (h ..) (h' ..) (norm_nonneg _) h.nonneg)
    (mul_le_mul (h ..) (h' ..) (norm_nonneg _) h.nonneg)

lemma Tucked.cup {a p : ℂ} (ha : ‖a‖ ≤ r) (hp : ‖p‖ ≤ r) :
    Tucked (cup p a) r := by
  intro i j
  have : 0 ≤ r := le_trans (norm_nonneg a) ha
  fin_cases i <;> fin_cases j <;> simpa [Deck.cup]

lemma Tucked.cup_diff {a b : ℂ} (p : ℂ) (h : ‖a-b‖ ≤ r) :
    Tucked (Deck.cup p a - Deck.cup p b) r := by
  intro i j
  have : 0 ≤ r := le_trans (norm_nonneg _) h
  fin_cases i <;> fin_cases j <;> simpa [Deck.cup]

lemma Tucked.mono (h : Tucked A r) (hl : r ≤ s) : Tucked A s :=
  fun i j => le_trans (h i j) hl

lemma Tucked.ball (h : Tucked A r) (h' : Tucked (A-B) s) : Tucked B (r+s) := by
  simpa using h.add h'.neg

private lemma diff_four {A B C D X Y Z : Square ℂ} {t u : ℝ}
    (ha : Tucked A t) (hb : Tucked B t) (hc : Tucked C t)
    (hd : Tucked D 1)
    (hx : Tucked (A-X) u) (hy : Tucked (B-Y) u) (hz : Tucked (C-Z) u) :
    Tucked (A*B*C*D - X*Y*Z*D) (24*(t+u)^2*u) := by
  rw [← sub_mul, show A*B*C-X*Y*Z = A*B*(C-Z)+A*(B-Y)*Z+(A-X)*Y*Z by
    simp only [mul_sub, sub_mul]; abel]
  have hY := hb.ball hy
  have hZ := hc.ball hz
  replace ha := ha.mono (le_add_of_nonneg_right hx.nonneg)
  replace hb := hb.mono (le_add_of_nonneg_right hx.nonneg)
  exact ((((ha.mul hb).mul hz).add ((ha.mul hy).mul hZ) |>.add
    ((hx.mul hY).mul hZ)).mul hd).mono (by apply le_of_eq; ring)

private lemma pivot (h : Tucked A r) (detA : A.det = 1) :
    ∃ d : ℤ, ‖(d : ℂ)‖ ≤ 1 ∧ 1 ≤ ‖A 1 0 - A 1 1 * d‖ * (3*r) := by
  rw [det_fin_two] at detA
  have z : (1:ℝ) ≤ r*‖A 1 1‖ + r*‖A 1 0‖ := by
    rw [← norm_one (α := ℂ), ← detA]
    apply le_trans (norm_sub_le ..)
    simp only [norm_mul]
    gcongr
    · exact h _ _
    · exact h _ _
  have e : ‖A 1 1‖ ≤ ‖A 1 0‖ + ‖A 1 0 - A 1 1‖ := by
    simpa using norm_sub_le (A 1 0) (A 1 0 - A 1 1)
  by_cases h' : 1 ≤ ‖A 1 0‖ * (3*r)
  · exact ⟨0, by simp, by simpa using h'⟩
  refine ⟨1, by simp, ?_⟩
  simp only [Int.cast_one, mul_one]
  linarith [mul_le_mul_of_nonneg_left e h.nonneg]

lemma cup_decompose (h : Tucked A r) (detA : A.det = 1) (hr : 1 ≤ r) :
    ∃ (a b c : ℂ) (d : ℤ), ‖a‖ ≤ 10*r^2 ∧ ‖b‖ ≤ 10*r^2 ∧ ‖c‖ ≤ 10*r^2 ∧
      ‖(d : ℂ)‖ ≤ 1 ∧
      cup 1 a * cup 1 b * cup 1 c * cup 1 (d : ℂ) = A := by
  obtain ⟨d, hd, hp⟩ := pivot h detA
  set b := A 1 0 - A 1 1 * (d : ℂ)
  have hb : ‖b‖ ≤ r+r := by
    apply le_trans (norm_sub_le ..)
    rw [norm_mul]
    refine add_le_add (h ..) ?_
    simpa using mul_le_mul (h 1 1) hd (norm_nonneg _) h.nonneg
  have nz : b ≠ 0 := by
    intro e
    rw [e] at hp
    norm_num at hp
  have divl (x : ℂ) (hx : ‖x‖ ≤ 3*r) : ‖x/b‖ ≤ 10*r^2 := by
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr nz)]
    linarith [mul_le_mul_of_nonneg_left hp h.nonneg, h.nonneg]
  refine ⟨_, b, _, d, divl _ ?_, ?_, divl _ ?_, hd, cup_factor A detA d b nz rfl⟩
  · apply le_trans (norm_add_le ..)
    rw [norm_mul]
    linarith [h 0 0, norm_sub_le 1 (A 0 0), norm_one (α := ℂ),
      mul_le_mul (h 0 1) hd (norm_nonneg _) h.nonneg]
  · nlinarith
  · apply le_trans (norm_sub_le ..)
    rw [norm_one]
    linarith [h 1 1]

lemma round_cup [Ring R] (f : R →+* ℂ) {t : ℝ}
    (dense : ∀ z : ℂ, ∃ x, ‖z - f x‖ ≤ t)
    (h : Tucked A r) (detA : A.det = 1) (hr : 1 ≤ r) (p : ℕ) :
    ∃ W : Suede R, Tucked ((p : ℂ)^3 • A - (W.mat p).map f)
      (24*(p*(10*r^2)+t)^2*t) := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,rfl⟩ := cup_decompose h detA hr
  let s : ℂ := p
  obtain ⟨x, hx⟩ := dense (s*a)
  obtain ⟨y, hy⟩ := dense (s*b)
  obtain ⟨z, hz⟩ := dense (s*c)
  refine ⟨⟨x,y,z,d⟩, ?_⟩
  have sc (u : ℂ) (hu : ‖u‖ ≤ 10*r^2) :
      Tucked (cup s (s*u)) (p*(10*r^2)) := by
    apply Tucked.cup
    · rw [norm_mul, show ‖s‖ = p by simp [s]]
      gcongr
    · rw [show ‖s‖ = p by simp [s]]
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by nlinarith)
  simp only [Suede.mat, Matrix.map_mul, cup_map, map_natCast, map_one,
    map_intCast]
  have e (A B C D : Square ℂ) :
      s^3 • (A*B*C*D) = (s • A)*(s • B)*(s • C)*D := by
    simp [show s^3=s*s*s by ring, mul_smul]
  rw [e]
  simp only [cup_smul, mul_one]
  exact diff_four (sc a ha) (sc b hb) (sc c hc)
    (Tucked.cup hd (by simp)) (Tucked.cup_diff _ hx)
    (Tucked.cup_diff _ hy) (Tucked.cup_diff _ hz)
end OAI.NumberTheory.RankCircuits.Crystal.Deck
end
end

-- OAI.NumberTheory.RankCircuits.Freeze.Reel
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze.Keys

open EC Spectral Matrix

variable {E : Env}

variable (J : Job E)

abbrev Ax := Grid J.d
abbrev End := Grid J.d →+ Grid J.d
abbrev Aut := AddAut (Grid J.d)

def braid (f : End J) (x : Pad J) : Pad J := f ∘ x

structure Reel (L : Type*) where
  hor : Pad J → Equiv.Perm L
  ver : Pad J → Equiv.Perm L
  pitch : End J → Equiv.Perm L
  spin : Aut J → Equiv.Perm L
  hor_add : ∀ x y, hor (x+y) = hor x * hor y
  ver_add : ∀ x y, ver (x+y) = ver x * ver y
  pitch_add : ∀ f g, pitch (f+g) = pitch f * pitch g
  spin_add : ∀ a b, spin (a+b) = spin a * spin b
  ver_hor : ∀ x y, Commute (ver x) (hor y)
  ver_pitch : ∀ x f, Commute (ver x) (pitch f)
  ver_spin : ∀ x a, Commute (ver x) (spin a)
  hor_pitch : ∀ x f,
    hor x * pitch f = pitch f * ver (braid J f x) * hor x
  spin_hor : ∀ a x, spin a * hor x =
    hor (braid J a.toAddMonoidHom x) * spin a
  pitch_spin : ∀ f a, pitch f * spin a = spin a * pitch (f.comp a.toAddMonoidHom)

def adjust (y : Fin E.r → Z) (σ : J.Gal) : Pad J :=
  fun i => J.drift σ (pr (y i))

theorem adjust_mul (y : Fin E.r → Z) (σ τ : J.Gal) :
    adjust J y (σ*τ) = braid J (J.strain σ).toAddMonoidHom (adjust J y τ) + adjust J y σ := by
  funext i
  change J.drift (σ*τ) _ = J.strain σ (J.drift τ _) + J.drift σ _
  by_cases h : pr (y i) ∈ E.level J.d
  · exact J.drift_mul σ τ h
  · simp [Job.drift,h]

namespace Reel

variable {J} {L : Type*} (R : Reel J L)

@[simp] theorem hor_zero : R.hor 0 = 1 := by simpa using R.hor_add 0 0
@[simp] theorem ver_zero : R.ver 0 = 1 := by simpa using R.ver_add 0 0
@[simp] theorem pitch_zero : R.pitch 0 = 1 := by simpa using R.pitch_add 0 0
@[simp] theorem spin_zero : R.spin 0 = 1 := by simpa using R.spin_add 0 0

def raw (p : Board J) : Equiv.Perm L :=
  R.pitch (shear J p) * R.ver (pad J p)

theorem raw_add (p q : Board J) : R.raw (p+q) = R.raw p * R.raw q := by
  rw [raw,shear_add,pad_add,pitch_add,ver_add,raw,raw]
  rw [mul_assoc _ (R.ver _), (R.ver_pitch ..).left_comm, mul_assoc]

@[simp] theorem raw_zero : R.raw 0 = 1 := by simp [raw]

def action : Action J L where
  go p := R.raw p
  color _ := ()
  zero := by simp
  add _ _ _ := by rw [raw_add]; rfl
  inv _ _ := rfl

variable (y : Fin E.r → Z)

def place (σ : J.Gal) : Equiv.Perm L :=
  R.spin (J.strain σ) * R.hor (adjust J y σ⁻¹)

theorem place_mul (σ τ : J.Gal) :
    R.place y (σ*τ) = R.place y σ * R.place y τ := by
  have undo (x : Pad J) : braid J (J.strain τ).toAddMonoidHom
      (braid J (J.strain τ⁻¹).toAddMonoidHom x) = x := by
    funext i
    rw [J.strain_inv]
    exact (J.strain τ).apply_symm_apply _
  rw [place,show (σ*τ)⁻¹ = τ⁻¹ * σ⁻¹ by group,adjust_mul,hor_add,J.strain_mul,spin_add,mul_assoc,
    ← mul_assoc (R.spin (J.strain τ)), spin_hor, undo]
  simp [place, mul_assoc]

@[simp] theorem place_one : R.place y 1 = 1 := by simpa using R.place_mul y 1 1

@[simp] theorem place_inv (σ : J.Gal) : R.place y σ⁻¹ = (R.place y σ)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right; rw [← place_mul]; simp

theorem ver_place (x : Pad J) (σ : J.Gal) : Commute (R.ver x) (R.place y σ) :=
  (R.ver_spin _ _).mul_right (R.ver_hor _ _)

def slope (π : J.Gal) (j : ℤ) : Equiv.Perm L :=
  R.pitch (j • (J.strain π).toAddMonoidHom)

theorem raw_gauge (σ : J.Gal) (j : ℤ) :
    R.raw (j • gauge J y σ) = R.slope σ⁻¹ j * R.ver (j • adjust J y σ⁻¹) := by
  rw [raw,shear_zsmul,pad_zsmul,gauge,shear_join,pad_join]; rfl

theorem raw_gauge_place (σ : J.Gal) (j : ℤ) :
    R.raw (j • gauge J y σ) * R.place y σ = R.place y σ * R.slope 1 j := by
  have spinSlide : R.slope σ⁻¹ j * R.spin (J.strain σ) =
      R.spin (J.strain σ) * R.slope 1 j := by
    rw [slope,pitch_spin,slope]
    congr 2; apply AddMonoidHom.ext; intro x
    change j • J.strain σ⁻¹ (J.strain σ x) = j • J.strain 1 x
    rw [show J.strain 1 x = x by rw [J.strain_one]; rfl, J.strain_inv,
      show (-J.strain σ) (J.strain σ x) = x from (J.strain σ).symm_apply_apply _]
  rw [raw_gauge,place,mul_assoc,(R.ver_spin ..).left_comm, ← mul_assoc,spinSlide]
  have b (x : Pad J) : braid J (j • (J.strain 1).toAddMonoidHom) x = j • x := by
    rw [J.strain_one]; rfl
  symm; rw [mul_assoc, slope, hor_pitch,b]
  simp only [mul_assoc]

theorem raw_gauge_relative (σ π : J.Gal) (j : ℤ) :
    R.raw (j • gauge J y σ) * R.place y (σ*π) =
    R.place y (σ*π) * (R.slope π j * R.ver (j • adjust J y π)) := by
  have h := R.raw_gauge_place y π⁻¹ j
  rw [raw_gauge,inv_inv,place_inv] at h
  rw [place_mul, ← mul_assoc, raw_gauge_place]
  rw [mul_assoc,mul_assoc]; congr 1
  rw [mul_inv_eq_iff_eq_mul, mul_assoc] at h
  rw [h,mul_inv_cancel_left]

end OAI.NumberTheory.RankCircuits.Igneous.Freeze.Keys.Reel
end
end

-- OAI.NumberTheory.RankCircuits.Freeze.Render
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze.Keys

open EC Spectral Matrix

variable {G H K L : Type*} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H]
  [Field K] [CharZero K]
variable (χ : Bichar G K) (A : Shift G L Unit)

open Classical in
def render (u : G → K) : Matrix L L K := A.mat χ (fun x => u x.2)

omit [CharZero K] in
theorem render_eq [DecidableEq L] (u : G → K) :
    render χ A u = A.mat χ (fun x => u x.2) := by
  rename_i d
  have e : d = Classical.typeDecidableEq _ := Subsingleton.elim ..
  subst d; rfl

variable (K) in
open Classical in
def pm (g : Equiv.Perm L) : Matrix L L K := Matrix.of fun i j => if i = g j then 1 else 0

section
omit [CharZero K]
variable (g h : Equiv.Perm L)

theorem pm_entry [DecidableEq L] (i j : L) :
    (pm K g i j : K) = if i = g j then 1 else 0 := by
  by_cases a : i = g j <;> simp [pm,a]

@[simp] theorem pm_one [DecidableEq L] : pm K 1 = (1 : Matrix L L K) := by
  ext i j
  by_cases h : i = j <;> simp [pm_entry, Matrix.one_apply, h]

variable [Fintype L]

theorem pm_col (b : Matrix L L K) (i j : L) :
    (b * pm K g) i j = b i (g j) := by
  classical
  simp [Matrix.mul_apply,pm_entry]

theorem pm_row (b : Matrix L L K) (i j : L) :
    (pm K g * b) (g i) j = b i j := by
  classical
  simp [Matrix.mul_apply,pm_entry]

theorem pm_mul : pm K (g*h) = pm K g * (pm K h : Matrix L L K) := by
  classical
  ext i j; rw [pm_col,pm_entry,pm_entry]; rfl
end

variable {χ A} {ψ : Bichar H K} {B : Shift H L Unit} (hp : χ.Perfect)
include hp

theorem render_mul [Fintype L] (u v : G → K) :
    render χ A (u*v) = render χ A u * render χ A v := by
  classical
  rw [render_eq,render_eq,render_eq, ← A.mat_mul hp]
  rfl

theorem render_wave (z : G) (g : Equiv.Perm L) (hz : ∀ i, A.go z i = g i) :
    render χ A (fun p => χ p z) = pm K g := by
  classical
  ext i j; rw [render_eq,A.wave hp,pm_entry,hz]

theorem render_restrict (hy : ψ.Perfect)
    (p : G → H) (f : H → G)
    (h : ∀ x z, ψ (p x) z = χ x (f z))
    (hs : ∀ z i, A.go (f z) i = B.go z i)
    (v : H → K) :
    render χ A (v ∘ p) = render ψ B v := by
  classical
  ext i j; rw [render_eq,render_eq]
  exact Shift.compare hp hy p f h (fun _ => rfl) (fun z => by rw [hs])

theorem render_pm [Fintype L] (hy : ψ.Perfect) (g : Equiv.Perm L)
    (p : G → H) (f : H → G)
    (h : ∀ x z, ψ (p x) z = χ x (f z))
    (hs : ∀ z i, B.go z (g i) = g (A.go (f z) i))
    (v : H → K) :
    render ψ B v * pm K g = pm K g * render χ A (v ∘ p) := by
  classical
  ext i j
  obtain ⟨k,rfl⟩ := g.surjective i
  rw [pm_col,pm_row,render_eq,render_eq]
  symm
  exact Shift.compare hp hy p f h (fun _ => rfl) (fun z => by rw [hs,g.injective.eq_iff])

end OAI.NumberTheory.RankCircuits.Igneous.Freeze.Keys
end
end

-- OAI.NumberTheory.RankCircuits.Crystal.Quilt
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal.Deck

open EC Function Matrix
abbrev Pair (G : Type*) := Two → G

def act {R G} [Ring R] [AddCommGroup G] (f : R →+* Module.End ℤ G) :
    Square R →+* Module.End ℤ (Pair G) where
  toFun A := {
    toFun x i := ∑ j, f (A i j) (x j)
    map_smul' := by intros; ext; simp
    map_add' := by intros; ext i; simp [Finset.sum_add_distrib]
  }
  map_zero' := by apply LinearMap.ext; intro x; ext; simp
  map_one' := by apply LinearMap.ext; intro x; ext i; fin_cases i <;> simp [one_apply]
  map_add' := by intros; apply LinearMap.ext; intro x; ext; simp [Finset.sum_add_distrib]
  map_mul' := by intros; apply LinearMap.ext; intro x; ext; simp [Matrix.mul_apply]; abel

lemma act_apply {R G} [Ring R] [AddCommGroup G] (f : R →+* Module.End ℤ G)
    (A : Square R) (x : Pair G) (i : Two) :
    act f A x i = f (A i 0) (x 0) + f (A i 1) (x 1) :=
  Fin.sum_univ_two (fun j => f (A i j) (x j))

def strip {G H} [AddCommGroup G] [AddCommGroup H]
    (f : G →ₗ[ℤ] H) (P : H → Prop) (h : ∀ y, P y → ∃ x, f x = y) :
    {x // P (f x)} ≃ {y // P y} × {x // f x = 0} := by
  let g (y : {y // P y}) := (h y y.property).choose
  have hg (y) : f (g y) = y := (h y y.property).choose_spec
  exact {
    toFun x :=
      let y : {y // P y} := ⟨f x, x.property⟩
      (y, ⟨x.val - g y, by rw [map_sub, hg]; exact sub_self _⟩)
    invFun p := ⟨p.2.val + g p.1, by rw [map_add, p.2.property, hg, zero_add]; exact p.1.property⟩
    left_inv _ := Subtype.ext (sub_add_cancel ..)
    right_inv p := by
      simp [hg, p.2.property]
  }

lemma divide_grid {a b n : ℕ} [NeZero b] (dvd : a*b ∣ n) (x : Grid n)
    (hx : a • x = 0) : ∃ y, b • y = x := by
  let y : Pt := pr (Z.frac b (x : Pt).up)
  have h : b • y = (x : Pt) := by
    rw [← map_nsmul, Z.nsmul_frac, pr_up]
  have m : y ∈ grid (a*b) := by
    rw [mem_grid, mul_smul, h]
    exact congrArg Subtype.val hx
  exact ⟨⟨y, grid_mono dvd m⟩, Subtype.ext h⟩

variable {R} [CommRing R] {n : ℕ} (f : R →+* Module.End ℤ (Grid n))

lemma killed {A : Square R} {a : ℕ} (h : A.det = a) {x} (hx : act f A x = 0) :
    a • x = 0 := by
  have e : (act f (A.adjugate*A)) x = 0 := by
    rw [map_mul, Module.End.mul_apply, hx, map_zero]
  rwa [adjugate_mul, h, Nat.cast_smul_eq_nsmul, nsmul_one,
    map_natCast, Module.End.natCast_apply] at e

lemma preim {A : Square R} {a : ℕ} (h : A.det = a) (x) :
    ∃ y, act f A y = a • x := by
  refine ⟨act f A.adjugate x, ?_⟩
  rw [← Module.End.mul_apply, ← map_mul, mul_adjugate, h,
    Nat.cast_smul_eq_nsmul, nsmul_one, map_natCast, Module.End.natCast_apply]

structure Nice (A : Square R) (a : ℕ) : Prop where
  det : A.det = a
  card : a ∣ n → Nat.card {x // act f A x = 0} = a^2

variable {f} in
lemma Nice.mul [NeZero n] {A B : Square R} {a b : ℕ}
    (h : Nice f A a) (h' : Nice f B b) :
    Nice f (A*B) (a*b) := by
  refine ⟨by rw [det_mul, h.det, h'.det, Nat.cast_mul], fun dvd => ?_⟩
  have ha : a ∣ n := dvd_trans (dvd_mul_right ..) dvd
  have hb : b ∣ n := dvd_trans (dvd_mul_left ..) dvd
  have : NeZero b := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne n) hb⟩
  have hit (x) (hx : act f A x = 0) : ∃ y, act f B y = x := by
    have e := killed f h.det hx
    choose z hz using fun i => divide_grid dvd (x i) (congrFun e i)
    rw [← show b • z = x from funext hz]
    exact preim f h'.det z
  simp only [map_mul, Module.End.mul_apply]
  rw [Nat.card_congr (strip (act f B) _ hit), Nat.card_prod, h.card ha, h'.card hb,
    mul_pow]

lemma nice_unit {A : Square R} (h : A.det = 1) :
    Nice f A 1 := by
  have hd : A.det = (1:ℕ) := by rwa [Nat.cast_one]
  refine ⟨hd, fun _ => ?_⟩
  let : Unique {x // act f A x = 0} := {
    default := ⟨0,map_zero _⟩
    uniq x := Subtype.ext (by simpa using killed f hd x.property)
  }
  simp

def shrink (p : R) : Square R := !![1,0;0,p]

lemma nice_shrink (p : ℕ) [NeZero n] : Nice f (shrink p) p := by
  refine ⟨by simp [shrink, Two], fun dvd => ?_⟩
  have : NeZero p := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne n) dvd⟩
  have l (x) : act f (shrink p) x = 0 ↔ x 0 = 0 ∧ p • x 1 = 0 := by
    simp [funext_iff, Fin.forall_fin_two, act_apply, shrink]
  rw [← Grid.card (n:=p), ← Nat.card_eq_fintype_card]
  refine Nat.card_congr {
    toFun x := ⟨x.val 1, congrArg Subtype.val ((l _).mp x.property).2⟩
    invFun y := ⟨![0, Grid.inc dvd y], (l _).mpr ⟨rfl, Subtype.ext y.property⟩⟩
    left_inv x := Subtype.ext (by
      funext i; fin_cases i
      · exact ((l _).mp x.property).1.symm
      · rfl)
    right_inv _ := rfl
  }

lemma nice_cup (p : ℕ) [NeZero n] (x : R) : Nice f (cup p x) (p^2) := by
  have h := nice_shrink f p
  have u : Nice f (cup 1 x) 1 := nice_unit f (by simp [cup_det])
  have e := (h.mul u).mul h
  simpa [cup, shrink, sq, Two] using e

lemma nice_mat [NeZero n] (W : Suede R) (p : ℕ) :
    Nice f (W.mat p) (p^6) := by
  rw [show p^6 = p^2 * p^2 * p^2 * 1 by ring]
  exact (((nice_cup f _ _).mul (nice_cup f _ _)).mul (nice_cup f _ _)).mul
    (nice_unit f (by simp [cup_det]))

section

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

private lemma split_ker (f : G →ₗ[ℤ] H) (hf : Surjective f) (K : Submodule ℤ G)
    (eK : f.ker = K) :
    ∃ e : G ≃ H × K, (∀ x, (e x).1 = f x) ∧
      (∀ x (y : K), (e (x+y)).2 = (e x).2 + y) := by
  subst K
  choose g hg using hf
  exact ⟨{
    toFun x := (f x, ⟨x - g (f x), by simp [hg]⟩)
    invFun p := p.2 + g p.1
    left_inv x := sub_add_cancel ..
    right_inv p := by simp [hg]
  }, fun _ => rfl, fun x y => Subtype.ext (by simp; abel)⟩

private lemma card_coker (f : G →ₗ[ℤ] G) [Finite G] :
    Nat.card (G ⧸ f.range) = Nat.card f.ker := by
  obtain ⟨e,-⟩ := split_ker _ f.range.mkQ_surjective _ f.range.ker_mkQ
  obtain ⟨e',-⟩ := split_ker f.rangeRestrict
    (LinearMap.range_eq_top.mp f.range_rangeRestrict) f.ker
    (LinearMap.ker_rangeRestrict f)
  have h := Nat.card_congr (e.symm.trans e')
  rw [Nat.card_prod, Nat.card_prod, mul_comm] at h
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h

lemma bucket [Finite G] [Finite H] {u v : ℕ}
    (f : G →ₗ[ℤ] G) (g : G →ₗ[ℤ] H)
    (surj : Surjective g) (sub : f.ker ≤ g.ker)
    (cu : Nat.card f.ker = u) (cv : Nat.card G = u*(Nat.card H*v)) :
    ∃ e : G ≃ (Fin u × Fin v) × H,
      (∀ x y, (e (x+f y)).1.1 = (e x).1.1) ∧
      (∀ x y, (e (x+f y)).2 = (e x).2 + g y) := by
  let r := (f.ker.liftQ g sub).comp f.quotKerEquivRange.symm.toLinearMap
  have hr (x : G) : r (f.rangeRestrict x) = g x := by
    change f.ker.liftQ g sub (f.quotKerEquivRange.symm ⟨_,_⟩) = _
    rw [f.quotKerEquivRange_symm_apply_image]
    rfl
  obtain ⟨e, e1, e2⟩ := split_ker _ f.range.mkQ_surjective _ f.range.ker_mkQ
  have rs : Surjective r := by
    intro y; obtain ⟨x,rfl⟩ := surj y; exact ⟨_, hr x⟩
  obtain ⟨w, w1, -⟩ := split_ker r rs _ rfl
  have c := Nat.card_congr e
  rw [Nat.card_prod, Nat.card_congr w, Nat.card_prod, cv, ← cu, card_coker] at c
  have vk : Nat.card r.ker = v := Nat.eq_of_mul_eq_mul_left Nat.card_pos
    (Nat.eq_of_mul_eq_mul_left Nat.card_pos c.symm)
  have : Finite (G ⧸ f.range) := Finite.of_surjective _ f.range.mkQ_surjective
  let q := Finite.equivFinOfCardEq ((card_coker f).trans cu)
  let k := Finite.equivFinOfCardEq vk
  refine ⟨(e.trans (q.prodCongr ((w.trans (Equiv.prodComm ..)).trans
    (k.prodCongr (Equiv.refl _))))).trans (Equiv.prodAssoc ..).symm, ?_, ?_⟩
  · intro x y
    change q (e _).1 = q (e _).1
    rw [e1, e1]
    congr 1
    change f.range.mkQ (x+f y) = f.range.mkQ x
    rw [map_add, show f.range.mkQ (f y) = 0 by simp, add_zero]
  · intro x y
    change (w (e (x + (f.rangeRestrict y : G))).2).1 = (w (e x).2).1 + g y
    rw [w1, w1, e2, map_add, hr]
end

abbrev Header (p : ℕ) := Fin (p^12)
abbrev Tail (p : ℕ) := Fin (p^36)
abbrev Resid (p) := Header p × Tail p

lemma pair_card (n : ℕ) [NeZero n] :
    Nat.card (Pair (Grid n)) = n^4 := by
  rw [Nat.card_pi]
  simp [Nat.card_eq_fintype_card, Grid.card]; ring

def project {n : ℕ} (m s : ℕ) (h : n = m*s) : Grid n →ₗ[ℤ] Grid m where
  toFun x := ⟨s • x.val, mem_grid.mpr (by rw [← mul_smul, ← h, x.val_killed])⟩
  map_add' x y := Subtype.ext (smul_add s x.val y.val)
  map_smul' k x := Subtype.ext (smul_comm s k x.val)

lemma project_val {n m s : ℕ} (h : n = m*s) (x : Grid n) :
    (project m s h x : Pt) = s • x.val := rfl

lemma project_surj {n m s : ℕ} [NeZero n] (h : n = m*s) :
    Surjective (project m s h) := by
  subst n
  have : NeZero s := ⟨right_ne_zero_of_mul (NeZero.ne (m*s))⟩
  intro x
  let x' := Grid.inc (dvd_mul_right m s) x
  obtain ⟨y, hy⟩ := divide_grid dvd_rfl x' (Subtype.ext x.val_killed)
  have e := congrArg Subtype.val hy
  exact ⟨y, Subtype.ext e⟩

def pairMap {G H} [AddCommGroup G] [AddCommGroup H] (f : G →ₗ[ℤ] H) :
    Pair G →ₗ[ℤ] Pair H := LinearMap.pi fun i => f.comp (LinearMap.proj i)

structure Hand {n} (p m) (h : n = m*p^12)
    (B : Module.End ℤ (Pair (Grid n))) where
  split : Pair (Grid n) ≃ Resid p × Pair (Grid m)
  read : ∀ x y, (split (x+B y)).1.1 = (split x).1.1
  blur : ∀ x y, (split (x+p^12 • y)).1.1 = (split x).1.1
  move : ∀ x y i, (split (x+B y)).2 i = (split x).2 i + project _ _ h (y i)

lemma hand_exists [NeZero n] (W : Suede R) (p m) (h : n = m*p^12) :
    Nonempty (Hand p m h (act f (W.mat p))) := by
  have nice := nice_mat f W p
  have d : p^6 ∣ p^12 := pow_dvd_pow _ (by decide)
  have dn : p^6 ∣ n := h.symm ▸ dvd_trans d (dvd_mul_left ..)
  have : NeZero m := ⟨left_ne_zero_of_mul (h ▸ NeZero.ne n : m*p^12 ≠ 0)⟩
  refine Exists.elim (bucket (u:=p^12) (v:=p^36) (act f (W.mat p))
    (pairMap (project _ _ h)) ?_ ?_ ?_ ?_) ?_
  · intro x
    choose y hy using fun i => project_surj h (x i)
    exact ⟨y, funext hy⟩
  · intro x hx
    have kx := killed f nice.det hx
    have kx' : p^12 • x = 0 := by
      rw [show p^12=p^6*p^6 by ring, mul_smul, kx, smul_zero]
    suffices ∀ i, p^12 • (x i : Pt) = 0 from
      LinearMap.mem_ker.mpr (funext fun i => Subtype.ext (this i))
    intro i; have e := congrArg Subtype.val (congrFun kx' i); exact e
  · exact (nice.card dn).trans (by ring)
  · rw [pair_card, pair_card, h]; ring
  · rintro e ⟨eq,ev⟩
    refine ⟨⟨e, eq, fun x y => ?_, fun x y i => ?_⟩⟩
    · have a : p^12 • y = p^6 • (p^6 • y) := by rw [← mul_smul, ← pow_add]
      obtain ⟨z, hz⟩ := preim f nice.det (p^6 • y)
      rw [a, ← hz, eq]
    · exact congrFun (ev x y) i
end OAI.NumberTheory.RankCircuits.Crystal.Deck
end
end

-- OAI.NumberTheory.RankCircuits.Crystal.Wire
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Crystal.Deck
namespace Wire
open EC
open Igneous (Rack)

variable {E : Env} {r : Rack} {u : Job E}
open Equiv (Perm)
open Igneous.Rack (advance hearPod observe packCell cellShift)

def relay (g : Perm (r.Registry u)) (a : Perm (r.Packet u)) : Perm (r.Cell u) where
  toFun x := packCell (g x.1) (hearPod a (observe x))
  invFun y := packCell (g⁻¹ y.1) ((hearPod a)⁻¹ (observe y))
  left_inv x := by simp
  right_inv y := by simp

section
variable (g h : Perm (r.Registry u)) (a b : Perm (r.Packet u))

@[simp] lemma relay_fst (x) : (relay g a x).1 = g x.1 := rfl
@[simp] lemma relay_obs (x) : observe (relay g a x) = hearPod a (observe x) := by
  simp [relay]

lemma relay_mul : relay g a * relay h b = relay (g*h) (a*b) := by
  apply Equiv.ext; intro x; apply Rack.cell_ext <;> simp

lemma relay_comm (hg : Commute g h) (ha : Commute a b) : Commute (relay g a) (relay h b) := by
  show _ * _ = _ * _
  rw [relay_mul, relay_mul, hg.eq, ha.eq]

lemma shift_relay (ρ : r.Registry u) :
    cellShift ρ = relay (Equiv.addLeft ρ) (advance ρ) := by
  apply Equiv.ext; intro x; refine Rack.cell_ext rfl ?_
  rw [relay_obs, Rack.observe_cellShift]
end

def hush (ρ : r.Registry u) := relay (Equiv.addLeft ρ) 1

variable (ρ σ : r.Registry u)

@[local simp] lemma shift_fst (x) : (cellShift ρ x).1 = ρ + x.1 := rfl
@[simp] lemma hush_fst (x) : (hush ρ x).1 = ρ + x.1 := rfl
@[simp] lemma hush_obs (x) : observe (hush ρ x) = observe x := by simp [hush]

lemma shift_add : cellShift (ρ+σ) = cellShift ρ * cellShift σ := by
  apply Equiv.ext; intro x
  exact Prod.ext (add_assoc ..) rfl

lemma shift_comm : Commute (cellShift ρ) (cellShift σ) := by
  show _ * _ = _ * _
  rw [← shift_add, ← shift_add, add_comm]

lemma hush_add : hush (ρ+σ) = hush ρ * hush σ := by
  apply Equiv.ext; intro x; apply Rack.cell_ext <;> simp [add_assoc]

lemma hush_comm : Commute (hush ρ) (cellShift σ) := by
  show _ * _ = _ * _
  apply Equiv.ext; intro x; apply Rack.cell_ext <;> simp [Rack.observe_cellShift, add_left_comm]

abbrev Cord (r : Rack) (u : Job E) := r.Col → Fin 2 → Grid u.d
abbrev Note (u : Job E) (a : StdDuet r) := Fin 2 → r.Letter u a.1

variable (a : StdDuet r)

def block : r.Registry u →+ Cord r u where
  toFun x j i := x (a.slot i,j)
  map_zero' := rfl
  map_add' _ _ := rfl

def Outside (k : r.Row) : Prop := ∀ i, a.slot i ≠ k

lemma in_or_out (k : r.Row) : (∃ i, a.slot i = k) ∨ Outside a k :=
  em _ |>.imp_right fun h i e => h ⟨i,e⟩

def thread : Cord r u →+ r.Registry u where
  toFun x j :=
    if j.1 = a.slot 0 then x j.2 0
    else if j.1 = a.slot 1 then x j.2 1
    else 0
  map_zero' := by ext; split_ifs <;> rfl
  map_add' x y := by funext j; simp only [Pi.add_apply]; split_ifs; rfl; rfl; simp

lemma thread_at (v : Cord r u) (i j) : thread a v (a.slot i,j) = v j i := by
  fin_cases i <;> simp [thread, a.inj.eq_iff]

lemma thread_out (v : Cord r u) {k} (h : Outside a k) (j) :
    thread a v (k,j) = 0 := by
  simp [thread, (h 0).symm, (h 1).symm]

@[simp] lemma block_thread (v : Cord r u) : block a (thread a v) = v := by
  funext j i; exact thread_at ..

def listen : r.Letters u →+ Note u a where
  toFun x i := x (a.slot i)
  map_zero' := rfl
  map_add' _ _ := rfl

def write (v : Note u a) (x : r.Letters u) : r.Letters u :=
  Function.update (Function.update x (a.slot 1) (v 1)) (a.slot 0) (v 0)

@[simp] lemma listen_write (v : Note u a) (x) :
    listen a (write a v x) = v := by
  funext i
  change (write a v x) (a.slot i) = v i
  fin_cases i
  · exact Function.update_self ..
  · change (Function.update (Function.update x (a.slot 1) (v 1)) (a.slot 0) (v 0)) (a.slot 1) = v 1
    have ne : a.slot 1 ≠ a.slot 0 := fun h => (by decide : (1 : Fin 2) ≠ 0) (a.inj h)
    erw [Function.update_of_ne ne, Function.update_self]

lemma write_out (v : Note u a) (x) {k} (h : Outside a k) :
    write a v x k = x k := by
  unfold write
  erw [Function.update_of_ne (h 0).symm, Function.update_of_ne (h 1).symm]

lemma notes_ext {x y : r.Letters u} (h : listen a x = listen a y)
    (hout : ∀ k, Outside a k → x k = y k) : x = y := by
  funext k
  rcases in_or_out a k with ⟨i,rfl⟩|k
  · exact congrFun h i
  · exact hout _ k

lemma block_ext {ρ σ : r.Registry u} (h : block a ρ = block a σ)
    (hout : ∀ k, Outside a k → ∀ j, ρ (k,j) = σ (k,j)) : ρ = σ := by
  funext ⟨k,j⟩
  rcases in_or_out a k with ⟨i,rfl⟩|k
  · exact congrFun (congrFun h j) i
  · exact hout _ k j

abbrev Lid (r : Rack) (u : Job E) := r.Marks u × r.Bits E × r.Annex u

def lid (x : r.Packet u) : Lid r u := (x.1, x.2.1, x.2.2.2.2)
def lines (x : r.Packet u) : r.Letters u := x.2.2.1
def drum (x : r.Packet u) : r.Dummy u := x.2.2.2.1

def kit (l : Lid r u) (s : r.Letters u) (d : r.Dummy u) : r.Packet u :=
  (l.1, l.2.1, s, d, l.2.2)

lemma packet_ext {x y : r.Packet u}
    (hl : lid x = lid y) (hs : lines x = lines y) (hd : drum x = drum y) : x = y := by
  change kit (lid x) (lines x) (drum x) = _
  rw [hl,hs,hd]; rfl

def note (x : r.Packet u) : Note u a := listen a (lines x)

lemma note_ext {x y : r.Packet u}
    (hl : lid x = lid y) (hd : drum x = drum y)
    (h : note a x = note a y)
    (hout : ∀ k, Outside a k → lines x k = lines y k) : x = y :=
  packet_ext hl (notes_ext a h hout) hd

def buzz (l : Lid r u) : r.Registry u →+ r.Letters u :=
  Rack.modulate l.1 l.2.1

def play (l : Lid r u) : Cord r u →+ (Fin 2 → Grid u.d) where
  toFun z := ∑ j, Rack.signal l.1 l.2.1 j • z j
  map_zero' := by simp only [Pi.zero_apply, smul_zero, Finset.sum_const_zero]
  map_add' _ _ := by simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]

abbrev Duo (u : Job E) := Fin 2 → Grid u.d

def emit : Duo u →+ Note u a where
  toFun x i := r.chop u a.1 (x i)
  map_zero' := by ext i; simp
  map_add' _ _ := by funext; simp

@[simp] lemma lid_advance (x) : lid (advance ρ x) = lid x := rfl
@[simp] lemma drum_advance (x) : drum (advance ρ x) = drum x := rfl
lemma lines_advance (x) : lines (advance ρ x) = lines x + buzz (lid x) ρ := rfl

lemma note_advance (x) :
    note a (advance ρ x) = note a x + emit a (play (lid x) (block a ρ)) := by
  rw [note, lines_advance, map_add, ← note]
  congr 1
  funext i
  change r.chop u a.1 _ = r.chop u a.1 ((∑ j, _ • block a ρ j) i)
  rw [Finset.sum_apply]; rfl

lemma flat_note {a} (h : block a ρ = 0) (x) :
    note a (advance ρ x) = note a x := by
  rw [note_advance, h, map_zero, map_zero, add_zero]

lemma buzz_thread_out (v : Cord r u) {k} (h : Outside a k) (l) :
    buzz l (thread a v) k = 0 := by
  change r.chop u k.1 (∑ c, _ • thread a v (k,c)) = 0
  simp only [thread_out _ _ h, smul_zero, Finset.sum_const_zero, map_zero]

lemma thread_static (v : Cord r u) {k} (h : Outside a k) (x) :
    lines (advance (thread a v) x) k = lines x k := by
  rw [lines_advance, Pi.add_apply, buzz_thread_out _ _ h, add_zero]

def warpFn (f : Perm (Note u a)) (x : r.Packet u) : r.Packet u :=
  kit (lid x) (write a (f (note a x)) (lines x)) (drum x)

lemma warp_cancel (f : Perm (Note u a)) (x : r.Packet u) :
    warpFn a f⁻¹ (warpFn a f x) = x := by
  refine note_ext a rfl rfl ?_ ?_
  · change listen a (write a (f⁻¹ (listen a (write a _ _))) _) = _
    rw [listen_write, listen_write]
    exact f.left_inv _
  · intro k hk
    change write a _ (write a _ _) k = _
    rw [write_out _ _ _ hk, write_out _ _ _ hk]

def warp (f : Perm (Note u a)) : Perm (r.Packet u) where
  toFun := warpFn a f
  invFun := warpFn a f⁻¹
  left_inv := warp_cancel a f
  right_inv x := warp_cancel a f⁻¹ x

section
variable (f g : Perm (Note u a))

@[simp] lemma warp_lid (x) : lid (warp a f x) = lid x := rfl
@[simp] lemma warp_drum (x) : drum (warp a f x) = drum x := rfl
@[simp] lemma warp_note (x) : note a (warp a f x) = f (note a x) := listen_write ..
lemma warp_out (x) {k} (h : Outside a k) : lines (warp a f x) k = lines x k := write_out _ _ _ h

lemma warp_mul : warp a (f*g) = warp a f * warp a g := by
  apply Equiv.ext; intro x
  rw [Equiv.Perm.mul_apply]
  refine note_ext a rfl rfl (by simp) ?_
  intro k hk; rw [warp_out _ _ _ hk, warp_out _ _ _ hk, warp_out _ _ _ hk]

lemma warp_flat (h : block a ρ = 0) :
    Commute (warp a f) (advance ρ) := by
  apply Equiv.ext; intro x
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  refine note_ext a rfl rfl ?_ ?_
  · rw [warp_note, flat_note _ h, flat_note _ h, warp_note]
  · intro k hk
    rw [warp_out _ _ _ hk, lines_advance, lines_advance, Pi.add_apply, Pi.add_apply,
      warp_out _ _ _ hk, warp_lid]

lemma warp_passive (h : block a ρ = 0) :
    Commute (relay 1 (warp a f)) (cellShift ρ) := by
  rw [shift_relay]
  exact relay_comm _ _ _ _ (Commute.one_left _) (warp_flat _ _ _ h)

end

end OAI.NumberTheory.RankCircuits.Crystal.Deck.Wire
end
end

-- OAI.NumberTheory.RankCircuits.Freeze.Weave
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze.Keys

open EC Spectral Matrix

variable {E : Env}

variable (J : Job E)

def threadTone : Bichar (Pad J) J.K := J.bow.pi _

theorem thread_perfect : (threadTone J).Perfect := J.bow_perfect.pi _

abbrev Web := Fin 2 → Pad J

def webTone : Bichar (Web J) J.K := (threadTone J).pi _

theorem web_perfect : (webTone J).Perfect := (thread_perfect J).pi _

theorem webTone_eq (x z : Web J) :
    webTone J x z = threadTone J (x 0) (z 0) * threadTone J (x 1) (z 1) := by
  rw [webTone,Bichar.pi_apply,Fin.prod_univ_two]

namespace Reel

variable {J} {L : Type*} (R : Reel J L)

def hAct : Shift (Pad J) L Unit where
  go x := R.hor x
  color _ := ()
  zero := by simp
  add _ _ _ := by rw [hor_add]; rfl
  inv _ _ := rfl

def vAct : Shift (Pad J) L Unit where
  go x := R.ver x
  color _ := ()
  zero := by simp
  add _ _ _ := by rw [ver_add]; rfl
  inv _ _ := rfl

def ago (z : Web J) : Equiv.Perm L := R.ver (z 1) * R.hor (z 0)

def weave : Shift (Web J) L Unit where
  go z := R.ago z
  color _ := ()
  zero := by simp [ago]
  add x y i := by
    rw [ago,Pi.add_apply,Pi.add_apply,ver_add,hor_add,mul_assoc,
      (R.ver_hor ..).left_comm]
    rfl
  inv _ _ := rfl

def woven (u : Web J → J.K) := render (webTone J) R.weave u
def horizontal (u : Pad J → J.K) := render (threadTone J) R.hAct u
def vertical (u : Pad J → J.K) := render (threadTone J) R.vAct u

theorem woven_mul [Fintype L] (u v : Web J → J.K) :
    R.woven (u*v) = R.woven u * R.woven v :=
  render_mul (web_perfect J) u v

theorem woven_wave (z : Web J) :
    R.woven (fun x => webTone J x z) = pm J.K (R.ago z) :=
  render_wave (web_perfect J) _ _ (fun _ => rfl)

theorem woven_h (u : Pad J → J.K) :
    R.woven (fun x => u (x 0)) = R.horizontal u :=
  render_restrict (web_perfect J) (thread_perfect J)
    (fun x => x 0) (fun z => ![z,0]) (by simp [webTone_eq])
    (by simp [weave,ago,hAct]) u

theorem woven_v (u : Pad J → J.K) :
    R.woven (fun x => u (x 1)) = R.vertical u :=
  render_restrict (web_perfect J) (thread_perfect J)
    (fun x => x 1) (fun z => ![0,z]) (by simp [webTone_eq])
    (by simp [weave,ago,vAct]) u

theorem mat_pad (u : Pad J → J.K) :
    mat R.action (u ∘ pad J) = R.vertical u :=
  render_restrict (tone_perfect J) (thread_perfect J)
    (A := R.action) (B := R.vAct)
    (pad J) (fun z => join J z 0)
    (by simp [tone_join,threadTone,Bichar.pi_apply])
    (by simp [action,raw,vAct]) u

theorem vertical_place [Fintype L] (u : Pad J → J.K)
    (y : Fin E.r → Z) (σ : J.Gal) :
    R.vertical u * pm J.K (R.place y σ) = pm J.K (R.place y σ) * R.vertical u := by
  refine render_pm (A := R.vAct) (B := R.vAct) (thread_perfect J) (thread_perfect J)
    (R.place y σ) id id (fun _ _ => rfl) ?_ u
  exact fun z i => DFunLike.congr_fun (R.ver_place y z σ).eq i

theorem ago_pitch (z : Web J) (f : End J) :
    R.ago z * R.pitch f = R.pitch f * R.ago ![z 0,z 1 + braid J f (z 0)] := by
  rw [ago,mul_assoc,hor_pitch, mul_assoc, (R.ver_pitch ..).left_comm]
  simp [ago,ver_add,mul_assoc]

theorem woven_pitch [Fintype L] (u : Web J → J.K)
    (f : End J) (d : Grid J.d → Grid J.d)
    (h : ∀ x z, J.bow (d x) z = J.bow x (f z)) :
    R.woven u * pm J.K (R.pitch f) =
    pm J.K (R.pitch f) * R.woven (fun x => u ![x 0 + d ∘ x 1, x 1]) := by
  refine render_pm (A := R.weave) (B := R.weave)
    (web_perfect J) (web_perfect J) _
    (fun x => ![x 0 + d ∘ x 1, x 1])
    (fun z => ![z 0,z 1 + braid J f (z 0)]) ?_ ?_ u
  · intro x z
    have adj : threadTone J (d ∘ x 1) (z 0) =
        threadTone J (x 1) (braid J f (z 0)) := by
      simp [threadTone, Bichar.pi_apply, h, braid]
    simp [webTone_eq,Bichar.add_left,Bichar.add_right,adj]; ac_rfl
  · exact fun z i => DFunLike.congr_fun (R.ago_pitch z f) i

theorem horizontal_place [Fintype L] (u : Pad J → J.K)
    (y : Fin E.r → Z) (π : J.Gal) (d : Grid J.d → Grid J.d)
    (h : ∀ x z, J.bow (d x) z = J.bow x (J.strain π z)) :
    R.horizontal u * pm J.K (R.place y π⁻¹) =
    pm J.K (R.place y π⁻¹) * R.horizontal (fun x => u (d ∘ x)) := by
  refine render_pm (A := R.hAct) (B := R.hAct) (thread_perfect J) (thread_perfect J)
    (R.place y π⁻¹) (fun x => d ∘ x)
    (braid J (J.strain π).toAddMonoidHom)
    (by simp [threadTone,Bichar.pi_apply,braid,h]) ?_ u
  intro z i
  have e : R.place y π * R.hor z =
      R.hor (braid J (J.strain π).toAddMonoidHom z) * R.place y π := by
    rw [place,mul_assoc, ← hor_add,add_comm,hor_add, ← mul_assoc,spin_hor,mul_assoc]
  rw [← mul_inv_eq_iff_eq_mul, mul_assoc, ← eq_inv_mul_iff_mul_eq] at e
  rw [place_inv]
  exact DFunLike.congr_fun e i

end OAI.NumberTheory.RankCircuits.Igneous.Freeze.Keys.Reel
end
end

-- OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion
section
namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks

section

namespace Fermion

open Finset

abbrev State := Finset ℕ

def weight (S : State) : ℕ := ∑ i ∈ S, (2*i + 1)

theorem mode_lt_weight {S : State} {i : ℕ} (hi : i ∈ S) : i < weight S := by
  have h := Finset.single_le_sum (f := fun j : ℕ ↦ 2*j+1) (fun _ _ ↦ Nat.zero_le _) hi
  unfold weight
  omega

theorem card_le_weight (S : State) : S.card ≤ weight S := by
  simpa only [weight, sum_const, smul_eq_mul, mul_one] using
    Finset.sum_le_sum (s := S) (f := fun _ : ℕ ↦ 1) (g := fun j ↦ 2*j+1)
      (fun i _ ↦ by omega)

def states (B : ℤ) : Finset State := ((range B.toNat).powerset).filter (fun S ↦ (weight S : ℤ) ≤ B)

@[simp] theorem mem_states {S : State} {B : ℤ} : S ∈ states B ↔ (weight S : ℤ) ≤ B := by
  simp only [states, mem_filter, mem_powerset, and_iff_right_iff_imp]
  intro h i hi
  apply mem_range.mpr
  exact (mode_lt_weight hi).trans_le (by omega)

abbrev Label (H : ℕ) := ↥((states H).erase ∅)

@[simp] theorem empty_mem_states_nat (H : ℕ) : ∅ ∈ states (H : ℤ) := by
  simp [weight]

theorem label_nonempty {H : ℕ} (i : Label H) : i.val.Nonempty :=
  Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase i.property)

theorem label_weight_le {H : ℕ} (i : Label H) : weight i.val ≤ H := by
  have h := mem_states.mp (Finset.mem_of_mem_erase i.property)
  exact_mod_cast h

theorem card_label (H : ℕ) : Fintype.card (Label H) = (states H).card - 1 := by
  simp [Label, Finset.card_erase_of_mem (empty_mem_states_nat H)]

end Fermion

end

section

noncomputable section
namespace Fermion

open Finset
open scoped BigOperators Classical

abbrev ModeMatrix := State → ℤ → State → State → ℤ

def order (w v : ℕ) := (w+v)/2 - 1

def multiplier (L a : ℕ) : ℤ := (-1)^a * (L.choose a : ℤ)

abbrev PlusStates (H E : ℕ) (s : ℤ) := ↥(states (E+H+2*s))
abbrev MinusStates (H E : ℕ) (s : ℤ) := ↥(states (E+H-2*s))

def CoefficientIdentity (C : State → State → ℤ) (Y : ModeMatrix) : Prop :=
  ∀ (H E : ℕ) (s : ℤ) (i j : Label H) (_ : i.val.card = j.val.card)
    (α β : ↥(states (E : ℤ))),
    let L := order (weight i.val) (weight j.val)
    C i.val j.val * (if α = β then 1 else 0) =
      ∑ a : Fin (H+1), multiplier L a *
        ((∑ k : PlusStates H E s,
            Y i.val (-s-1-L+a) α.val k.val * Y j.val (s-a) k.val β.val) -
          (-1)^(i.val.card*j.val.card) * ∑ k : MinusStates H E s,
            Y j.val (s-a) α.val k.val * Y i.val (-s-1-L+a) k.val β.val)

structure Factors (I A P M : Type*) where
  plusLeft : I → A → P → ℤ
  plusRight : I → A → P → ℤ
  minusLeft : I → A → M → ℤ
  minusRight : I → A → M → ℤ

def Factors.entry {I A P M : Type*} [Fintype P] [Fintype M] (F : Factors I A P M)
    (i j : I) (α β : A) : ℤ :=
  (∑ k, F.plusLeft i α k * F.plusRight j β k) +
    ∑ k, F.minusLeft i β k * F.minusRight j α k

abbrev BlockTag (H : ℕ) := Fin (H+1) × Fin (H+1)

private def tag {H : ℕ} (j : Label H) : BlockTag H :=
  (⟨j.val.card, Nat.lt_succ_of_le ((card_le_weight j.val).trans (label_weight_le j))⟩,
   ⟨weight j.val, Nat.lt_succ_of_le (label_weight_le j)⟩)

abbrev Channel (H : ℕ) (K : Type*) := BlockTag H × (Fin (H+1) × K)

theorem card_channel (H : ℕ) (K : Type*) [Fintype K] :
    Fintype.card (Channel H K) = (H+1)^3 * Fintype.card K := by
  simp only [Channel, BlockTag, Fintype.card_prod, Fintype.card_fin]
  ring

private def split (Y : ModeMatrix) (H E : ℕ) (s : ℤ) :
    Factors (Label H) ↥(states (E : ℤ))
      (Channel H (PlusStates H E s)) (Channel H (MinusStates H E s)) where
  plusLeft i α k :=
    let L := order (weight i.val) k.1.2.val
    if i.val.card = k.1.1.val then
      multiplier L k.2.1 * Y i.val (-s-1-L+k.2.1) α.val k.2.2.val else 0
  plusRight j β k :=
    if k.1 = tag j then Y j.val (s-k.2.1) k.2.2.val β.val else 0
  minusLeft i β k :=
    let L := order (weight i.val) k.1.2.val
    if i.val.card = k.1.1.val then
      -multiplier L k.2.1 * (-1)^(i.val.card*k.1.1.val) *
        Y i.val (-s-1-L+k.2.1) k.2.2.val β.val else 0
  minusRight j α k :=
    if k.1 = tag j then Y j.val (s-k.2.1) α.val k.2.2.val else 0

private theorem split_entry {C : State → State → ℤ} {Y : ModeMatrix}
    (h : CoefficientIdentity C Y)
    (hzero : ∀ i j : State, i.card ≠ j.card → C i j = 0)
    {H E : ℕ} {s : ℤ} (i j : Label H) (α β : ↥(states (E : ℤ))) :
    (split Y H E s).entry i j α β = C i.val j.val * (if α = β then 1 else 0) := by
  unfold Factors.entry split
  dsimp only
  conv_lhs => simp only [Channel, mul_ite, mul_zero, Fintype.sum_prod_type, Prod.ext_iff, ite_and,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, tag]
  by_cases he : i.val.card = j.val.card
  · simp only [ite_eq_left he]
    rw [h H E s i j he α β, ← sum_add_distrib]
    refine sum_congr rfl (fun a _ ↦ ?_)
    simp only [mul_sub, mul_sum]
    congr 1
    · exact sum_congr rfl (fun _ _ ↦ by ring)
    · rw [← Finset.sum_neg_distrib]
      exact sum_congr rfl (fun _ _ ↦ by ring)
  · simp [he, hzero i.val j.val he]

def Factors.rowMap {I A P M : Type*} [Fintype I] (F : Factors I A P M) (B : Matrix I I ℤ) :
    Factors I A P M where
  plusLeft i α k := ∑ l, B i l * F.plusLeft l α k
  plusRight := F.plusRight
  minusLeft i β k := ∑ l, B i l * F.minusLeft l β k
  minusRight := F.minusRight

theorem Factors.rowMap_entry {I A P M : Type*} [Fintype I] [Fintype P] [Fintype M]
    (F : Factors I A P M) (B : Matrix I I ℤ) (i j : I) (α β : A) :
    (F.rowMap B).entry i j α β = ∑ l, B i l * F.entry l j α β := by
  simp only [Factors.rowMap, Factors.entry, sum_mul, mul_add, mul_sum, mul_assoc, sum_add_distrib]
  congr 1 <;> rw [sum_comm]

theorem exists_integral_factors {C : State → State → ℤ} {Y : ModeMatrix}
    (h : CoefficientIdentity C Y)
    (hzero : ∀ i j : State, i.card ≠ j.card → C i j = 0)
    (H E : ℕ) (s : ℤ) (B : Matrix (Label H) (Label H) ℤ)
    (hB : B * (Matrix.of fun i j : Label H ↦ C i.val j.val) = 1) :
    ∃ F : Factors (Label H) ↥(states (E : ℤ)) (Channel H (PlusStates H E s))
      (Channel H (MinusStates H E s)),
      ∀ i j α β, F.entry i j α β = if i=j ∧ α=β then 1 else 0 := by
  refine ⟨(split Y H E s).rowMap B, fun i j α β ↦ ?_⟩
  rw [Factors.rowMap_entry]
  simp_rw [split_entry h hzero, ← mul_assoc]
  rw [← sum_mul]
  change ((B * (Matrix.of fun i j : Label H ↦ C i.val j.val)) i j) * _ = _
  rw [hB, Matrix.one_apply]
  split_ifs <;> simp_all

end Fermion

end

end

section

namespace Fermion

open Matrix Finset

noncomputable def stateMinor (f : ℕ → ℕ → ℤ) (I J : Finset ℕ) : ℤ :=
  if h : J.card = I.card then
    (Matrix.of fun i j : Fin I.card ↦ f (I.orderEmbOfFin rfl i) (J.orderEmbOfFin h j)).det
  else 0

noncomputable def pascalMinor := stateMinor (fun i j ↦ (i.choose j : ℤ))

def pairingSign (I : Finset ℕ) : ℤ := (-1) ^ (I.card.choose 2 + ∑ i ∈ I, i)

noncomputable def pairing (I J : Finset ℕ) : ℤ :=
  pairingSign I * stateMinor (fun i j ↦ ((i+j).choose i : ℤ)) I J

theorem pascal_gram_entry {N i j : ℕ} (hi : i < N) :
    (∑ k ∈ range N, (i.choose k : ℤ) * (j.choose k : ℤ)) = ((i + j).choose i : ℤ) := by
  have hN : (∑ k ∈ range N, i.choose k * j.choose k) =
      ∑ k ∈ range (i+1), i.choose k * j.choose k := by
    symm
    apply sum_subset_zero_on_sdiff (range_mono hi) <;> simp_all [Nat.choose_eq_zero_of_lt]
  exact_mod_cast hN.trans (by
    rw [Nat.add_comm i j, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply sum_congr rfl
    intro k hk
    rw [Nat.choose_symm (mem_range_succ_iff.mp hk), mul_comm])

end Fermion

end

section

namespace Fermion

open Finset Matrix

private theorem principal {k : ℕ} {m : Type} [Fintype m] [DecidableEq m]
    (A : Matrix (Fin k) m ℤ) (B : Matrix m (Fin k) ℤ) :
    Matrix.det (A * B) =
      ∑ s ∈ (Finset.univ : Finset m).powersetCard k,
        Matrix.det ((B * A).submatrix (Subtype.val : s → m) (Subtype.val : s → m)) := by
  rw [OAI_S2Pin.Matrix.cauchyBinet]
  refine Finset.sum_bij (fun I _ => I.val) (by simp)
    (fun _ _ _ _ => Subtype.ext) ?_ ?_
  · intro s hs
    exact ⟨⟨s, (Finset.mem_powersetCard.mp hs).2⟩, Finset.mem_univ _, rfl⟩
  · intro I _
    rw [mul_comm, ← det_mul,
      ← det_submatrix_equiv_self (enumSubEquiv I) ((B * A).submatrix _ _)]
    rfl

private theorem stateMinor_of_card (f : ℕ → ℕ → ℤ) {I J : Finset ℕ} {k : ℕ}
    (hI : I.card = k) (hJ : J.card = k) :
    stateMinor f I J =
      (Matrix.of fun i j : Fin k ↦ f (I.orderEmbOfFin hI i) (J.orderEmbOfFin hJ j)).det := by
  subst k
  rw [stateMinor, dite_eq_left hJ]

private theorem sum_powersetCard_fin_val {M : Type*} [AddCommMonoid M] (N k : ℕ)
    (F : Finset ℕ → M) :
    ∑ S ∈ (univ : Finset (Fin N)).powersetCard k, F (S.map Fin.valEmbedding) =
      ∑ S ∈ (range N).powersetCard k, F S := by
  rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ, powersetCard_map, sum_map]
  rfl

private theorem orderEmb_map_val {N k : ℕ} (S : Finset (Fin N)) (hS : S.card = k)
    (i : Fin k) :
    (S.orderEmbOfFin hS i : ℕ) =
      (S.map Fin.valEmbedding).orderEmbOfFin ((card_map _).trans hS) i := by
  apply congrFun (orderEmbOfFin_unique _ _ (Fin.val_strictMono.comp (S.orderEmbOfFin hS).strictMono))
  intro j
  exact mem_map.mpr ⟨_, S.orderEmbOfFin_mem hS j, rfl⟩

theorem pascal_gram_minor {N : ℕ} {I J : Finset ℕ} (hI : I ⊆ range N) :
    stateMinor (fun i j ↦ ((i + j).choose i : ℤ)) I J =
      ∑ S ∈ (range N).powerset, pascalMinor I S * pascalMinor J S := by
  classical
  by_cases hJ : J.card = I.card
  · let A : Matrix (Fin I.card) (Fin N) ℤ :=
      Matrix.of fun i k ↦ ((I.orderEmbOfFin rfl i).choose k : ℤ)
    let B : Matrix (Fin I.card) (Fin N) ℤ :=
      Matrix.of fun j k ↦ ((J.orderEmbOfFin hJ j).choose k : ℤ)
    have hgram : stateMinor (fun i j ↦ ((i + j).choose i : ℤ)) I J = (A * B.transpose).det := by
      rw [stateMinor_of_card _ rfl hJ]
      congr 1
      ext i j
      change _ = ∑ k : Fin N, _
      exact ((Fin.sum_univ_eq_sum_range _ _).trans <|
        pascal_gram_entry (j := J.orderEmbOfFin hJ j) (mem_range.mp (hI (I.orderEmbOfFin_mem rfl i)))).symm
    rw [hgram, principal]
    let F := fun S ↦ pascalMinor I S * pascalMinor J S
    calc
      _ = ∑ S ∈ (univ : Finset (Fin N)).powersetCard I.card, F (S.map Fin.valEmbedding) := by
        apply sum_congr rfl
        intro S hS
        have hc := (mem_powersetCard.mp hS).2
        let e := (S.orderIsoOfFin hc).toEquiv
        let col := fun i : Fin I.card ↦ S.orderEmbOfFin hc i
        have hA : (A.submatrix id col).det = pascalMinor I (S.map Fin.valEmbedding) := by
          rw [pascalMinor, stateMinor_of_card _ rfl ((card_map _).trans hc)]
          congr 1
          ext i j
          simp only [Matrix.submatrix_apply, Matrix.of_apply, id_eq, A, col, orderEmb_map_val]
        have hB : (B.submatrix id col).det = pascalMinor J (S.map Fin.valEmbedding) := by
          rw [pascalMinor, stateMinor_of_card _ hJ ((card_map _).trans hc)]
          congr 1
          ext i j
          simp only [Matrix.submatrix_apply, Matrix.of_apply, id_eq, B, col, orderEmb_map_val]
        rw [← Matrix.det_submatrix_equiv_self e]
        change ((B.transpose * A).submatrix col col).det = _
        rw [← Matrix.submatrix_mul_equiv B.transpose A col (Equiv.refl _) col, Matrix.det_mul]
        change ((B.submatrix id col).transpose).det * (A.submatrix id col).det = _
        rw [Matrix.det_transpose, hA, hB, mul_comm]
      _ = ∑ S ∈ (range N).powersetCard I.card, F S := sum_powersetCard_fin_val ..
      _ = _ := by
        apply sum_subset (by simp [powersetCard_eq_filter])
        intro S hS hout
        have hc : S.card ≠ I.card := fun h ↦ hout (mem_powersetCard.mpr ⟨mem_powerset.mp hS, h⟩)
        simp [F, pascalMinor, stateMinor, hc]
  · rw [stateMinor, dite_eq_right hJ]
    symm
    apply sum_eq_zero
    intro S _
    by_cases hS : S.card = I.card
    · have hSJ : S.card ≠ J.card := fun h ↦ hJ (h.symm.trans hS)
      simp [pascalMinor, stateMinor, hSJ]
    · simp [pascalMinor, stateMinor, hS]

end Fermion

end

section

namespace Fermion

open Finset Matrix

@[simp] theorem pascalMinor_self (I : Finset ℕ) : pascalMinor I I = 1 := by
  classical
  unfold pascalMinor stateMinor
  rw [dite_eq_left rfl]
  rw [Matrix.det_of_isLowerTriangular]
  · simp
  · intro i j hij
    change i < j at hij
    simp [Nat.choose_eq_zero_of_lt ((I.orderEmbOfFin rfl).strictMono hij)]

private theorem weight_enumeration (S : Finset ℕ) {k : ℕ} (h : S.card = k) :
    weight S = ∑ i : Fin k, (2 * S.orderEmbOfFin h i + 1) := by
  calc
    weight S = ∑ j ∈ univ.map (S.orderEmbOfFin h).toEmbedding, (2*j + 1) := by
      rw [S.map_orderEmbOfFin_univ]
      rfl
    _ = _ := sum_map _ _ _

theorem eq_or_weight_lt_of_pascalMinor_ne_zero {I J : Finset ℕ} (h : pascalMinor I J ≠ 0) :
    I = J ∨ weight J < weight I := by
  classical
  by_cases hc : J.card = I.card
  · simp only [pascalMinor, stateMinor, dite_eq_left hc, Matrix.det_apply', Matrix.of_apply] at h
    obtain ⟨σ, _, hσ⟩ := exists_ne_zero_of_sum_ne_zero h
    have hle (i : Fin I.card) : J.orderEmbOfFin hc i ≤ I.orderEmbOfFin rfl (σ i) := by
      by_contra! hn
      have hz := prod_eq_zero (s := univ) (mem_univ i)
        (f := fun j : Fin I.card ↦ (((I.orderEmbOfFin rfl (σ j)).choose (J.orderEmbOfFin hc j)) : ℤ))
        (by simp [Nat.choose_eq_zero_of_lt hn])
      exact hσ (by simp [hz])
    by_cases heq : ∀ i, J.orderEmbOfFin hc i = I.orderEmbOfFin rfl (σ i)
    · left
      symm
      apply eq_of_subset_of_card_le _ hc.ge
      intro n hn
      obtain ⟨i, hi⟩ := (J.orderIsoOfFin hc).surjective ⟨n, hn⟩
      have hi' : J.orderEmbOfFin hc i = n := congrArg Subtype.val hi
      rw [← hi', heq]
      exact I.orderEmbOfFin_mem rfl _
    · right
      push Not at heq
      obtain ⟨i, hi⟩ := heq
      rw [weight_enumeration J hc, weight_enumeration I rfl,
        ← Equiv.sum_comp σ (fun j ↦ 2 * I.orderEmbOfFin rfl j + 1)]
      apply sum_lt_sum (fun j _ ↦ by have := hle j; omega)
      exact ⟨i, mem_univ i, by have := hle i; omega⟩
  · simp [pascalMinor, stateMinor, hc] at h

end Fermion

end

section

namespace Fermion

open Matrix Finset

private noncomputable def pascalMatrix (H : ℕ) : Matrix (Label H) (Label H) ℤ :=
  Matrix.of fun i j ↦ pascalMinor i.val j.val

private theorem det_pascalMatrix (H : ℕ) : (pascalMatrix H).det = 1 := by
  classical
  let w (i : Label H) := weight i.val
  have ht : (pascalMatrix H).transpose.BlockTriangular w := by
    intro i j hj
    change pascalMinor j.val i.val = 0
    by_contra hn
    rcases eq_or_weight_lt_of_pascalMinor_ne_zero hn with he | he
    · simp only [w, he, lt_self_iff_false] at hj
    · exact he.not_gt hj
  have hblock (a : ℕ) : ((pascalMatrix H).transpose.toSquareBlock w a) = 1 := by
    ext i j
    by_cases he : i = j
    · subst j
      rw [Matrix.one_apply_eq]
      exact pascalMinor_self i.val.val
    · rw [Matrix.one_apply_ne he]
      change pascalMinor j.val.val i.val.val = 0
      by_contra hn
      rcases eq_or_weight_lt_of_pascalMinor_ne_zero hn with hval | hlt
      · exact he (Subtype.ext (Subtype.ext hval.symm))
      · exact hlt.ne (i.property.trans j.property.symm)
  rw [← Matrix.det_transpose, ht.det]
  simp [hblock]

private theorem gram_pairing (H : ℕ) :
    (Matrix.of (fun i j : Label H ↦ pairing i.val j.val)) =
      (Matrix.diagonal (fun i : Label H ↦ pairingSign i.val)) *
        (pascalMatrix H * (pascalMatrix H).transpose) := by
  classical
  ext i j
  rw [Matrix.diagonal_mul]
  simp only [Matrix.of_apply, pairing, Matrix.mul_apply,
    Matrix.transpose_apply, pascalMatrix]
  congr 1
  have hset {S : Finset ℕ} (hS : S ∈ (states (H : ℤ)).erase ∅) : S ⊆ range H := by
    intro k hk
    exact mem_range.mpr ((mode_lt_weight hk).trans_le (label_weight_le ⟨S,hS⟩))
  rw [pascal_gram_minor (hset i.property)]
  change _ = ∑ a : Label H, pascalMinor i.val a.val * pascalMinor j.val a.val
  rw [Finset.sum_coe_sort ((states (H : ℤ)).erase ∅) (fun S ↦ pascalMinor i.val S * pascalMinor j.val S)]
  symm
  apply sum_subset (fun S hS ↦ mem_powerset.mpr (hset hS))
  intro S _ hS
  by_cases hn : pascalMinor i.val S = 0
  · simp [hn]
  · apply False.elim (hS _)
    apply mem_erase.mpr
    constructor
    · intro h0
      subst S
      have hc : (∅ : Finset ℕ).card ≠ i.val.card := by
        simpa using (label_nonempty i).card_pos.ne
      exact hn (by rw [pascalMinor, stateMinor, dite_eq_right hc])
    · rw [mem_states, Int.ofNat_le]
      rcases eq_or_weight_lt_of_pascalMinor_ne_zero hn with he | he
      · exact he ▸ label_weight_le i
      · exact he.le.trans (label_weight_le i)

theorem pairing_left_inverse (H : ℕ) :
    ∃ A : Matrix (Label H) (Label H) ℤ,
      A * (Matrix.of (fun i j : Label H ↦ pairing i.val j.val)) = 1 := by
  classical
  apply IsUnit.exists_left_inv
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [gram_pairing, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    det_pascalMatrix, mul_one, mul_one, Matrix.det_diagonal]
  apply IsUnit.prod_univ_iff.mpr
  exact fun i ↦ IsUnit.pow _ (isUnit_one.neg)

end Fermion

end

section

namespace Fermion

open Finset
open scoped BigOperators

def wedgeSign (r : ℕ) (S : State) : ℤ := (-1) ^ (S.filter (· < r)).card

def negativeChoose (r j : ℕ) : ℤ := (-1) ^ j * ((r+j).choose j : ℤ)

def listMode : List ℕ → ℤ → State → State → ℤ
  | [], b, α, β => if b = 0 ∧ α = β then 1 else 0
  | j :: l, b, α, β =>
      (∑ r ∈ α, (r.choose j : ℤ) * wedgeSign r α *
        listMode l (b-r+j) (α.erase r) β) +
      (-1) ^ l.length * ∑ r ∈ β, negativeChoose r j * wedgeSign r β *
        listMode l (b+r+1+j) α (β.erase r)

def blockMode (I : State) := listMode (I.sort (· ≤ ·))

private theorem weight_erase_add {s : State} {r : ℕ} (hr : r ∈ s) :
    weight (s.erase r) + (2*r+1) = weight s := by
  exact Finset.sum_erase_add _ _ hr

def listWeight (l : List ℕ) := (l.map (fun r ↦ 2*r+1)).sum

theorem weight_eq_of_listMode_ne_zero {l : List ℕ} {b : ℤ} {α β : State}
    (h : listMode l b α β ≠ 0) : (weight α : ℤ) = weight β + 2*b + listWeight l := by
  induction l generalizing b α β with
  | nil =>
    have he : b = 0 ∧ α = β := by simpa [listMode] using h
    simp [he.1, he.2, listWeight]
  | cons j l ih =>
    rw [listMode] at h
    have step {x y : ℤ} (hne : x + y ≠ 0) : x ≠ 0 ∨ y ≠ 0 := by omega
    rw [show listWeight (j :: l) = 2*j+1 + listWeight l from rfl]
    rcases step h with hc | ha
    · obtain ⟨r, hr, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
      have htail := ih ((mul_ne_zero_iff.mp hterm).2)
      have hw := weight_erase_add hr
      omega
    · obtain ⟨r, hr, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((mul_ne_zero_iff.mp ha).2)
      have htail := ih ((mul_ne_zero_iff.mp hterm).2)
      have hw := weight_erase_add hr
      omega

private theorem listWeight_sort (I : State) : listWeight (I.sort (· ≤ ·)) = weight I := by
  change (Multiset.map (fun r : ℕ ↦ 2*r+1) (I.sort (· ≤ ·) : Multiset ℕ)).sum = _
  rw [Finset.sort_eq]
  rfl

theorem weight_eq_of_blockMode_ne_zero {I α β : State} {b : ℤ}
    (h : blockMode I b α β ≠ 0) : (weight α : ℤ) = weight β + 2*b + weight I := by
  simpa only [listWeight_sort] using weight_eq_of_listMode_ne_zero h

end Fermion

end

section

namespace Fermion

open Finset Filter
open scoped BigOperators

def TruncatedIdentity : Prop :=
  ∀ (i j α β : State) (_ : i.Nonempty) (_ : i.card = j.card) (s : ℤ),
    let L := order (weight i) (weight j)
    ∀ᶠ N : ℕ in atTop,
      pairing i j * (if α = β then 1 else 0) =
        ∑ a ∈ range (L+1), multiplier L a *
          ((∑ k ∈ (range N).powerset, blockMode i (-s-1-L+a) α k * blockMode j (s-a) k β) -
            (-1)^(i.card*j.card) * ∑ k ∈ (range N).powerset,
              blockMode j (s-a) α k * blockMode i (-s-1-L+a) k β)

private theorem states_subset {B : ℤ} {N : ℕ} (hN : B ≤ N) :
    states B ⊆ (range N).powerset := by
  intro S hS
  apply mem_powerset.mpr
  intro i hi
  have hw := mem_states.mp hS
  exact mem_range.mpr ((mode_lt_weight hi).trans_le (by omega))

theorem coefficientIdentity_of_truncated (h : TruncatedIdentity) :
    CoefficientIdentity pairing blockMode := by
  intro H E s i j hij α β
  have hi := label_weight_le i
  have hj := label_weight_le j
  have hβ := mem_states.mp β.property
  let L := order (weight i.val) (weight j.val)
  have hL : L ≤ H := by dsimp [L, order]; omega
  obtain ⟨N, hN, hN'⟩ := ((h i.val j.val α.val β.val (label_nonempty i) hij s).and
    (eventually_ge_atTop (max (E+H+2*s).toNat (E+H-2*s).toNat))).exists
  let term (U V : Finset State) (a : ℕ) : ℤ := multiplier L a *
    ((∑ k ∈ U, blockMode i.val (-s-1-L+a) α.val k * blockMode j.val (s-a) k β.val) -
      (-1)^(i.val.card*j.val.card) * ∑ k ∈ V,
        blockMode j.val (s-a) α.val k * blockMode i.val (-s-1-L+a) k β.val)
  have hc : α = β ↔ α.val = β.val := Subtype.ext_iff
  rw [if_congr hc rfl rfl, hN]
  dsimp only
  trans ∑ a : Fin (H+1), term (states (E+H+2*s)) (states (E+H-2*s)) a.val
  swap
  · apply sum_congr rfl
    intro a _
    dsimp only [term]
    rw [sum_coe_sort (states (E+H+2*s)) (fun k ↦ blockMode i.val (-s-1-L+a) α.val k *
      blockMode j.val (s-a) k β.val),
      sum_coe_sort (states (E+H-2*s)) (fun k ↦ blockMode j.val (s-a) α.val k *
        blockMode i.val (-s-1-L+a) k β.val)]
  rw [Fin.sum_univ_eq_sum_range]
  apply Finset.sum_subset_zero_on_sdiff (range_mono (Nat.succ_le_succ hL))
  · intro a ha
    have hla : L < a := by
      have hn := (mem_sdiff.mp ha).2
      simpa only [mem_range, not_lt, Nat.succ_le_iff] using hn
    simp [term, multiplier, Nat.choose_eq_zero_of_lt hla]
  · intro a ha
    have haL := mem_range_succ_iff.mp ha
    dsimp only [term]
    congr 1
    congr 1
    · apply (sum_subset (states_subset (B := E+H+2*s) (by omega)) ?_).symm
      intro k _ hk
      rw [mem_states] at hk
      by_cases hmk : blockMode j.val (s-a) k β.val = 0
      · simp [hmk]
      · have hw := weight_eq_of_blockMode_ne_zero hmk
        omega
    · congr 1
      apply (sum_subset (states_subset (B := E+H-2*s) (by omega)) ?_).symm
      intro k _ hk
      rw [mem_states] at hk
      by_cases hmk : blockMode i.val (-s-1-L+a) k β.val = 0
      · exact mul_eq_zero_of_right _ hmk
      · have hw := weight_eq_of_blockMode_ne_zero hmk
        omega

end Fermion

end

section

noncomputable section
namespace Fermion

open LaurentPolynomial

abbrev FieldLabel := Bool × ℕ

def fieldExponent (side : Bool) (d : ℤ) : ℤ := if side then d else 0

def creationCoeff (f : FieldLabel) (r : ℕ) : LaurentPolynomial ℤ :=
  C (r.choose f.2 : ℤ) * T (fieldExponent f.1 ((r : ℤ) - f.2))

def annihilationCoeff (f : FieldLabel) (r : ℕ) : LaurentPolynomial ℤ :=
  C (negativeChoose r f.2) * T (fieldExponent f.1 (-(r : ℤ) - 1 - f.2))

def mixedNormal : List FieldLabel → State → State → LaurentPolynomial ℤ
  | [], α, β => if α = β then 1 else 0
  | f :: l, α, β =>
    (∑ r ∈ α, creationCoeff f r * C (wedgeSign r α) * mixedNormal l (α.erase r) β) +
    (-1) ^ l.length * ∑ r ∈ β,
      annihilationCoeff f r * C (wedgeSign r β) * mixedNormal l α (β.erase r)

def modeDegree (l : List ℕ) (α β : State) : ℤ :=
  ((weight α : ℤ) - weight β - listWeight l) / 2

theorem modeDegree_of_listMode_ne_zero {l : List ℕ} {α β : State} {b : ℤ}
    (h : listMode l b α β ≠ 0) : modeDegree l α β = b := by
  unfold modeDegree
  have hw := weight_eq_of_listMode_ne_zero h
  omega

end Fermion

end

end

section

noncomputable section
namespace Fermion

open LaurentPolynomial

private theorem weight_erase_cast {α : State} {r : ℕ} (hr : r ∈ α) :
    (weight (α.erase r) : ℤ) + (2 * r + 1) = weight α := by
  exact_mod_cast (Finset.sum_erase_add α (fun i : ℕ ↦ 2*i+1) hr)

private theorem modeDegree_create (l : List ℕ) (j : ℕ) (α β : State) {r : ℕ} (hr : r ∈ α) :
    modeDegree l (α.erase r) β = modeDegree (j :: l) α β - r + j := by
  unfold modeDegree
  rw [show listWeight (j :: l) = 2*j+1 + listWeight l from rfl]
  push_cast
  have hw := weight_erase_cast hr
  omega

private theorem modeDegree_annihilate (l : List ℕ) (j : ℕ) (α β : State) {r : ℕ} (hr : r ∈ β) :
    modeDegree l α (β.erase r) = modeDegree (j :: l) α β + r + 1 + j := by
  unfold modeDegree
  rw [show listWeight (j :: l) = 2*j+1 + listWeight l from rfl]
  push_cast
  have hw := weight_erase_cast hr
  omega

private theorem combine_modes (x s y d e : ℤ) :
    (C x * T d : LaurentPolynomial ℤ) * C s * (C y * T e) = C (x*s*y) * T (d+e) := by
  rw [T_add, map_mul, map_mul]
  ring

theorem mixedNormal_one_variable (side : Bool) (l : List ℕ) (α β : State) :
    mixedNormal (l.map (Prod.mk side)) α β =
      C (listMode l (modeDegree l α β) α β) * T (fieldExponent side (modeDegree l α β)) := by
  induction l generalizing α β with
  | nil =>
    by_cases he : α = β
    · subst β
      simp [modeDegree, listWeight, fieldExponent, mixedNormal, listMode]
    · simp [mixedNormal, listMode, he]
  | cons j l ih =>
    rw [List.map_cons, mixedNormal, listMode, map_add, add_mul]
    simp only [List.length_map, map_mul, map_pow, map_neg, map_one, map_sum, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [ih, creationCoeff, combine_modes, modeDegree_create l j α β hr]
      rw [← map_mul, ← map_mul]
      congr 2
      cases side <;> simp [fieldExponent]
    · rw [mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [ih, annihilationCoeff, combine_modes, modeDegree_annihilate l j α β hr]
      rw [← map_mul, ← map_mul]
      congr 2
      cases side <;> simp [fieldExponent]

end Fermion

end

end

section

namespace Fermion

open Finset
open scoped BigOperators

noncomputable def truncatedRhs (i j α β : State) (s : ℤ) (N : ℕ) : ℤ :=
  let L := order (weight i) (weight j)
  ∑ a ∈ range (L+1), multiplier L a *
    ((∑ k ∈ (range N).powerset, blockMode i (-s-1-L+a) α k * blockMode j (s-a) k β) -
      (-1)^(i.card*j.card) * ∑ k ∈ (range N).powerset,
        blockMode j (s-a) α k * blockMode i (-s-1-L+a) k β)

theorem two_mul_order_add {i j : State} (hi : i.Nonempty) (hij : i.card = j.card) :
    2 * (order (weight i) (weight j) : ℤ) + 2 = (weight i : ℤ) + weight j := by
  have hw (S : State) : weight S = 2 * ∑ k ∈ S, k + S.card := by
    simp [weight, sum_add_distrib, mul_sum]
  have hp := card_pos.mpr hi
  simp only [order, hw]
  omega

theorem truncatedRhs_eq_zero_of_weight_ne {i j α β : State}
    (hi : i.Nonempty) (hij : i.card = j.card) (hαβ : weight α ≠ weight β)
    (s : ℤ) (N : ℕ) : truncatedRhs i j α β s N = 0 := by
  let L := order (weight i) (weight j)
  have hL : 2 * (L : ℤ) + 2 = (weight i : ℤ) + weight j := two_mul_order_add hi hij
  have hz {I J : State} {b c : ℤ} (h : (weight I : ℤ) + weight J + 2*(b+c) = 0) :
      ∑ k ∈ (range N).powerset, blockMode I b α k * blockMode J c k β = 0 := by
    apply sum_eq_zero
    intro k _
    by_contra hne
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp hne
    have hα := weight_eq_of_blockMode_ne_zero h₁
    have hβ := weight_eq_of_blockMode_ne_zero h₂
    omega
  unfold truncatedRhs
  dsimp only
  apply sum_eq_zero
  intro a _
  change multiplier L a * _ = 0
  rw [hz (I := i) (J := j) (b := -s-1-L+a) (c := s-a) (by omega),
      hz (I := j) (J := i) (b := s-a) (c := -s-1-L+a) (by omega)]
  simp

end Fermion

end

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
end

-- OAI.NumberTheory.RankCircuits.Crystal.Spin
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal.Deck
namespace Wire
open EC
open Igneous (Rack)

variable {E : Env} {r : Rack} {u : Job E}
open Equiv (Perm)
open Igneous.Rack (advance observe packCell cellShift)

def listenIn (r : Rack) (u : Job E) (l : r.Level) :
    r.Letter u l →+ Grid u.d :=
  Grid.inc ⟨_, (r.side_cut u l).symm⟩

lemma listenIn_inj (r : Rack) (u : Job E) (l : r.Level) :
    Function.Injective (listenIn r u l) :=
  fun _ _ h => Subtype.ext (congrArg (Subtype.val (p:=fun x => x ∈ grid u.d)) h)

variable (a : StdDuet r)

def amp : Note u a →+ Duo u where
  toFun x i := listenIn r u a.1 (x i)
  map_zero' := by funext i; exact map_zero _
  map_add' _ _ := by funext i; exact map_add _ _ _

lemma amp_inj : Function.Injective (amp a (u:=u)) := by
  intro x y h
  exact funext fun i => listenIn_inj _ _ _ (congrFun h i)

lemma amp_emit (x : Duo u) :
    amp a (emit a x) = r.cut u a.1 • x := by
  funext i; rfl

lemma note_killed (x : Note u a) : r.side u a.1 • x = 0 := by
  funext i; exact Grid.killed _

lemma amp_preim (x : Duo u) (hx : r.side u a.1 • x = 0) :
    ∃ y, amp a y = x := by
  refine ⟨fun i => ⟨(x i : Pt), congrArg Subtype.val (congrFun hx i)⟩, rfl⟩

lemma dim_preim (f : AddAut (Duo u)) (x : Note u a) :
    ∃ y, amp a y = f (amp a x) := by
  apply amp_preim
  rw [← map_nsmul, ← map_nsmul, note_killed, map_zero, map_zero]

def dimNote (f : AddAut (Duo u)) : AddAut (Note u a) where
  toFun x := (dim_preim a f x).choose
  invFun x := (dim_preim a f.symm x).choose
  left_inv x := by
    apply amp_inj
    rw [(dim_preim ..).choose_spec, (dim_preim ..).choose_spec]
    exact f.left_inv _
  right_inv x := by
    apply amp_inj
    rw [(dim_preim ..).choose_spec, (dim_preim ..).choose_spec]
    exact f.right_inv _
  map_add' x y := by
    apply amp_inj
    rw [(dim_preim ..).choose_spec, map_add, map_add, map_add,
      (dim_preim ..).choose_spec, (dim_preim ..).choose_spec]

lemma dim_amp (f : AddAut (Duo u)) (x) :
    amp a (dimNote a f x) = f (amp a x) :=
  (dim_preim ..).choose_spec

lemma dim_add (f g : AddAut (Duo u)) :
    dimNote a (f+g) = dimNote a f + dimNote a g := by
  apply AddEquiv.ext; intro x
  apply amp_inj
  change amp a _ = amp a (dimNote a f (dimNote a g x))
  rw [dim_amp, dim_amp, dim_amp]; rfl

lemma dim_emit (f : AddAut (Duo u)) (x) :
    dimNote a f (emit a x) = emit a (f x) := by
  apply amp_inj
  rw [dim_amp, amp_emit, amp_emit, map_nsmul]

def onCord (f : Duo u →+ Duo u) : Cord r u →+ Cord r u where
  toFun v j := f (v j)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

lemma play_onCord (f : Duo u →+ Duo u) (v : Cord r u) (l) :
    play l (onCord f v) = f (play l v) := by
  change (∑ j, _ • f (v j)) = f (∑ j, _ • v j)
  rw [map_sum]
  simp only [map_zsmul]

abbrev castCord (f : AddAut (Duo u)) : Cord r u →+ Cord r u :=
  onCord f.toAddMonoidHom

def twirlFn (f : AddAut (Duo u)) : r.Registry u →+ r.Registry u where
  toFun ρ := ρ + thread a (castCord f (block a ρ) - block a ρ)
  map_zero' := by simp only [map_zero, sub_self, add_zero]
  map_add' _ _ := by simp only [map_add, add_sub_add_comm]; abel

variable (f g : AddAut (Duo u)) (ρ : r.Registry u)

lemma twirlFn_def : twirlFn a f ρ =
    ρ + thread a (castCord f (block a ρ) - block a ρ) := rfl

lemma twirlFn_block :
    block a (twirlFn a f ρ) = castCord f (block a ρ) := by
  rw [twirlFn_def, map_add, block_thread]; abel

lemma twirlFn_zero : twirlFn a 0 ρ = ρ := by
  rw [twirlFn_def]
  change ρ + thread a (block a ρ - block a ρ) = _
  rw [sub_self, map_zero, add_zero]

lemma twirlFn_add :
    twirlFn a (f+g) ρ = twirlFn a f (twirlFn a g ρ) := by
  rw [twirlFn_def, twirlFn_def, twirlFn_block, twirlFn_def,
    show castCord (f+g) (block a ρ) = castCord f (castCord g (block a ρ)) from rfl, add_assoc, ← map_add]
  congr 2
  abel

def twirl : AddAut (r.Registry u) where
  toFun := twirlFn a f
  map_add' := map_add _
  invFun := twirlFn a (-f)
  left_inv ρ := by rw [← twirlFn_add, neg_add_cancel, twirlFn_zero]
  right_inv ρ := by rw [← twirlFn_add, add_neg_cancel, twirlFn_zero]

lemma twirl_def : twirl a f ρ =
    ρ + thread a (castCord f (block a ρ) - block a ρ) := rfl

lemma twirl_block :
    block a (twirl a f ρ) = castCord f (block a ρ) := twirlFn_block ..

lemma twirl_add : twirl a (f+g) = twirl a f + twirl a g :=
  AddEquiv.ext (twirlFn_add a f g)

lemma twirl_thread (v) : twirl a f (thread a v) = thread a (castCord f v) := by
  rw [twirl_def, block_thread, map_sub]; abel

lemma twirl_flat (h : block a ρ = 0) : twirl a f ρ = ρ := by
  rw [twirl_def, h, map_zero, sub_self, map_zero, add_zero]

def playNote : Perm (r.Packet u) := warp a (dimNote a f).toEquiv

lemma playNote_advance :
    playNote a f * advance ρ = advance (twirl a f ρ) * playNote a f := by
  apply Equiv.ext; intro x
  simp only [playNote, Equiv.Perm.mul_apply]
  refine note_ext a rfl rfl ?_ ?_
  · rw [warp_note, note_advance, note_advance, warp_note, warp_lid, twirl_block,
      play_onCord]
    exact (map_add (dimNote a f) ..).trans (by rw [dim_emit]; rfl)
  · intro k hk
    rw [warp_out _ _ _ hk, lines_advance, lines_advance, warp_lid,
      twirl_def, map_add, Pi.add_apply, Pi.add_apply, Pi.add_apply, buzz_thread_out _ _ hk, add_zero, warp_out _ _ _ hk]

def spin : Perm (r.Cell u) := relay (twirl a f).toEquiv (playNote a f)

@[simp] lemma spin_fst (x) : (spin a f x).1 = twirl a f x.1 := rfl
@[simp] lemma spin_obs (x) : observe (spin a f x) = Rack.hearPod (playNote a f) (observe x) :=
  relay_obs ..

lemma playNote_add : playNote a (f+g) = playNote a f * playNote a g := by
  rw [playNote, playNote, playNote, dim_add, ← warp_mul]; rfl

lemma spin_add : spin a (f+g) = spin a f * spin a g := by
  rw [spin, spin, spin, relay_mul, twirl_add, playNote_add]; rfl

lemma spin_zero : spin a (0 : AddAut (Duo u)) = 1 :=
  mul_right_cancel (a := spin a (0 : AddAut (Duo u))) (by rw [← spin_add, add_zero, one_mul])

lemma spin_neg : spin a (-f) = (spin a f)⁻¹ :=
  (eq_inv_of_mul_eq_one_left (by rw [← spin_add, neg_add_cancel, spin_zero]))

lemma spin_shift :
    spin a f * cellShift ρ = cellShift (twirl a f ρ) * spin a f := by
  apply Equiv.ext; intro x
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  refine Rack.cell_ext ?_ ?_
  · rw [spin_fst, shift_fst, shift_fst, spin_fst, map_add]
  · rw [spin_obs, Rack.observe_cellShift, Rack.observe_cellShift, spin_obs, ← Equiv.Perm.mul_apply,
      ← map_mul, playNote_advance, map_mul, Equiv.Perm.mul_apply]

lemma spin_flat (h : block a ρ = 0) : Commute (spin a f) (cellShift ρ) := by
  show _ * _ = _ * _
  rw [spin_shift, twirl_flat _ _ _ h]

lemma spin_thread (v) :
    spin a f * cellShift (thread a v) =
      cellShift (thread a (castCord f v)) * spin a f := by
  rw [spin_shift, twirl_thread]

lemma spin_hush :
    spin a f * hush ρ = hush (twirl a f ρ) * spin a f := by
  apply Equiv.ext; intro x; apply Rack.cell_ext <;> simp

section
variable (A B : AddAut (Grid u.d))

def plain : AddAut (Duo u) where
  toFun x := ![A (x 0), x 1]
  invFun x := ![A.symm (x 0), x 1]
  left_inv x := by funext i; fin_cases i <;> simp
  right_inv x := by funext i; fin_cases i <;> simp
  map_add' x y := by funext i; fin_cases i <;> simp

@[simp] lemma plain_h (x) : plain A x 0 = A (x 0) := rfl
@[simp] lemma plain_v (x) : plain A x 1 = x 1 := rfl

lemma plain_add : plain (A+B) = plain A + plain B := by
  apply AddEquiv.ext; intro x; funext i; fin_cases i <;> rfl

lemma twirl_plain_h (j) :
    twirl a (plain A) ρ (a.slot 0,j) = A (ρ (a.slot 0,j)) :=
  congrFun (congrFun (twirl_block a (plain A) ρ) j) 0

lemma twirl_plain_out (k) (hne : k ≠ a.slot 0) (j) :
    twirl a (plain A) ρ (k,j) = ρ (k,j) := by
  rcases in_or_out a k with ⟨i,rfl⟩|h
  · fin_cases i
    · exact (hne rfl).elim
    · exact congrFun (congrFun (twirl_block a (plain A) ρ) j) 1
  · rw [twirl_def, Pi.add_apply, thread_out _ _ h, add_zero]

lemma spin_plain_flat (h : ∀ j, ρ (a.slot 0,j) = 0) : Commute (spin a (plain A)) (cellShift ρ) := by
  have e : twirl a (plain A) ρ = ρ := by
    funext ⟨k,j⟩
    by_cases hk : k = a.slot 0
    · rw [hk, twirl_plain_h, h, map_zero]
    · exact twirl_plain_out _ _ _ _ hk _
  show _ * _ = _ * _
  rw [spin_shift, e]

lemma playNote_amp (x) :
    amp a (note a (playNote a f x)) = f (amp a (note a x)) := by
  rw [playNote, warp_note]; exact dim_amp ..

def ampLine (x : r.Packet u) (k : r.Row) := listenIn r u k.1 (lines x k)

lemma plain_lines_h (x) :
    ampLine (playNote a (plain A) x) (a.slot 0) = A (ampLine x (a.slot 0)) :=
  congrFun (playNote_amp a (plain A) x) 0

lemma plain_lines_out (x) (k) (hne : k ≠ a.slot 0) :
    lines (playNote a (plain A) x) k = lines x k := by
  rcases in_or_out a k with ⟨i,rfl⟩|h
  · fin_cases i
    · exact (hne rfl).elim
    · exact listenIn_inj _ _ _ (congrFun (playNote_amp a (plain A) x) 1)
  · exact warp_out _ _ _ h

lemma spin_plain_eq (b : StdDuet r) (h : a.slot 0 = b.slot 0) :
    spin a (plain A) = spin b (plain A) := by
  unfold spin
  congr 1
  · congr 1
    apply AddEquiv.ext; intro ρ; funext ⟨k,j⟩
    by_cases hk : k = a.slot 0
    · rw [hk, twirl_plain_h, h, twirl_plain_h]
    · rw [twirl_plain_out _ _ _ _ hk, twirl_plain_out _ _ _ _ (h ▸ hk)]
  · apply Equiv.ext; intro x
    refine packet_ext rfl ?_ rfl
    funext k
    by_cases hk : k = a.slot 0
    · apply listenIn_inj
      change ampLine _ _ = ampLine _ _
      rw [hk, plain_lines_h, h, plain_lines_h]
    · rw [plain_lines_out _ _ _ _ hk, plain_lines_out _ _ _ _ (h ▸ hk)]

end

variable (L M : Grid u.d →+ Grid u.d)

def inclineBy : AddAut (Duo u) where
  toFun x := ![x 0, x 1 - L (x 0)]
  invFun x := ![x 0, x 1 + L (x 0)]
  left_inv x := by funext i; fin_cases i <;> simp
  right_inv x := by funext i; fin_cases i <;> simp
  map_add' x y := by funext i; fin_cases i <;> simp; abel

@[simp] lemma inclineBy_h (x) : inclineBy L x 0 = x 0 := rfl
@[simp] lemma inclineBy_v (x) : inclineBy L x 1 = x 1 - L (x 0) := rfl

lemma inclineBy_add : inclineBy (L+M) = inclineBy L + inclineBy M := by
  apply AddEquiv.ext; intro x; funext i
  fin_cases i <;> simp [AddAut.add_apply]; abel

lemma inclineBy_zero : inclineBy 0 = (0 : AddAut (Duo u)) := by
  apply AddEquiv.ext; intro x; funext i; fin_cases i <;> simp

lemma inclineBy_plain (A : AddAut (Grid u.d)) :
    inclineBy L + plain A = plain A + inclineBy (L.comp A.toAddMonoidHom) := by
  apply AddEquiv.ext; intro x; funext i; fin_cases i <;> rfl

end OAI.NumberTheory.RankCircuits.Crystal.Deck.Wire
end
end

-- OAI.NumberTheory.RankCircuits.Freeze.Seam
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze.Keys

open EC Spectral Matrix

variable {E : Env}

section
variable (J : Job E) (y : Fin E.r → Z)
    (h c : ℕ) (π : J.Gal) (d : Grid J.d → Grid J.d) (j : ℤ)

def crossRatio (w : Z) (a b : Grid J.d) : J.K :=
  J.gate h w (a + j • d b) /
    (J.gate h w a * J.gate c (j • w) b * J.bow b (j • J.drift π (pr w)))

def slopeRatio (w : Z) (b : Grid J.d) : J.K :=
  J.gate h w (d b) /
    (J.gate c w b * J.bow b (J.drift π (pr w)))

def thread (p : Pad J) : J.K :=
  ∏ i, J.gate h (y i) (p i)

def splice (x : Web J) : J.K :=
  ∏ i, crossRatio J h c π d j (y i) (x 0 i) (x 1 i)

def spliceLow (x : Pad J) : J.K :=
  ∏ i, slopeRatio J h c π d (y i) (x i)

theorem thread_ne (hy : ∀ i, pr (y i) ∈ J.main) (p : Pad J) :
    thread J y h p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun i _ => J.gate_ne _ (hy i) _)

theorem splice_eq (x : Web J) :
    splice J y h c π d j x =
      thread J y h (x 0 + j • (d ∘ x 1)) /
        (thread J y h (x 0) * thread J (j • y) c (x 1) *
         threadTone J (x 1) (j • adjust J y π)) := by
  rw [splice]
  simp only [crossRatio,Finset.prod_div_distrib,Finset.prod_mul_distrib]
  rfl

theorem spliceLow_eq (x : Pad J) :
    spliceLow J y h c π d x =
      thread J y h (d ∘ x) / (thread J y c x * threadTone J x (adjust J y π)) := by
  rw [spliceLow]
  simp only [slopeRatio,Finset.prod_div_distrib,Finset.prod_mul_distrib]
  rfl

end
namespace Reel

variable {L : Type*}

variable {J : Job E} (R : Reel J L) (y : Fin E.r → Z)
    (h c : ℕ) (π : J.Gal) (d : Grid J.d → Grid J.d) (j : ℤ)

def insertion (γ : J.Gal) : Matrix L L J.K :=

  Matrix.of fun i k =>
    R.horizontal (thread J y h) ((R.place y γ)⁻¹ i) k

theorem hor_wave (z : Pad J) :
    R.horizontal (fun p => threadTone J p z) = pm J.K (R.hor z) :=
  render_wave (thread_perfect J) _ _ (fun _ => rfl)

theorem ver_wave (z : Pad J) :
    R.vertical (fun p => threadTone J p z) = pm J.K (R.ver z) :=
  render_wave (thread_perfect J) _ _ (fun _ => rfl)

variable [Fintype L]

theorem insertion_eq (γ : J.Gal) :
    R.insertion y h γ =
    pm J.K (R.place y γ) * R.horizontal (thread J y h) := by
  ext i k; obtain ⟨i,rfl⟩ := (R.place y γ).surjective i
  rw [pm_row,insertion,of_apply]
  simp

theorem decorated (σ : J.Gal) :
    mat R.action (tilt J c y σ j) * pm J.K (R.place y (σ*π)) =
    pm J.K (R.place y (σ*π)) * pm J.K (R.slope π j) *
      pm J.K (R.ver (j • adjust J y π)) * R.vertical (thread J (j • y) c) := by
  have markEq : mark J c (j • y) = thread J (j • y) c ∘ pad J := rfl
  have eq (q) : mat R.action (chip J q) = pm J.K (R.raw q) :=
    render_wave (A := R.action) (tone_perfect J) _ _ (fun _ => rfl)
  rw [mat_tilt,eq,markEq,mat_pad,mul_assoc,vertical_place, ← mul_assoc, ← pm_mul,
    raw_gauge_relative, ← mul_assoc (R.place ..), pm_mul,pm_mul]

variable (hy : ∀ i, pr (y i) ∈ J.main)
    (adj : ∀ x z, J.bow (d x) z = J.bow x (J.strain π z))
include hy adj

theorem intertwine (σ : J.Gal) :
    R.insertion y h (σ*π) * pm J.K (R.slope π j) =
      (mat R.action (tilt J c y σ j) * R.insertion y h (σ*π)) *
        R.woven (splice J y h c π d j) := by
  have aj : ∀ x z, J.bow (j • d x) z =
      J.bow x ((j • (J.strain π).toAddMonoidHom) z) := by
    intro x z; rw [Bichar.zsmul_left,adj, ← Bichar.zsmul_right]; rfl
  rw [insertion_eq, ← mul_assoc (mat _ _),decorated, ← ver_wave, ← woven_v,
      ← woven_v, ← woven_h, mul_assoc (pm _ _),slope,
      woven_pitch R _ _ (fun x => j • d x) aj]
  simp only [mul_assoc, ← woven_mul]
  congr 3
  funext x; simp only [Pi.mul_apply,splice_eq]
  have hy' : ∀ i, pr ((j • y) i) ∈ J.main := fun i => by
    rw [Pi.smul_apply,map_zsmul]; exact J.main.zsmul_mem (hy i) _
  have h1 := thread_ne J y h hy (x 0)
  have h2 := thread_ne J (j • y) c hy' (x 1)
  have h3 := (threadTone J).nz (x 1) (j • adjust J y π)
  change thread J y h (x 0 + j • (d ∘ x 1)) = _
  field_simp

omit hy adj in
private theorem horizontal_product (u v : Pad J → J.K) :
    R.horizontal (u*v) = R.horizontal u * R.horizontal v :=
  render_mul (thread_perfect J) u v

omit hy adj in
private theorem cancel_ratio {K : Type*} [Field K] (a b c : K) (hb : b ≠ 0) (hc : c ≠ 0) :
    a * b⁻¹ = c * (a / (c * b)) := by
  field_simp

omit adj in
private theorem low_product :
    (fun x => thread J y h (d ∘ x)) * (fun x => threadTone J x (-adjust J y π)) =
      thread J y c * spliceLow J y h c π d := by
  funext x
  rw [Pi.mul_apply, Pi.mul_apply, spliceLow_eq, Bichar.neg_right]
  exact cancel_ratio _ _ _ ((threadTone J).nz x (adjust J y π)) (thread_ne J y c hy x)

set_option maxHeartbeats 550000 in
theorem intertwine_high (σ : J.Gal) :
    R.insertion y h (σ*π) * pm J.K (R.spin (J.strain π⁻¹)) =
      R.insertion y c σ * R.horizontal (spliceLow J y h c π d) := by
  have perm : R.spin (J.strain π⁻¹) = R.place y π⁻¹ * R.hor (-adjust J y π) := by
    rw [place,inv_inv,mul_assoc, ← hor_add,add_neg_cancel,hor_zero,mul_one]
  have prod := congrArg R.horizontal (low_product (J := J) y h c π d hy)
  rw [horizontal_product,horizontal_product,hor_wave] at prod
  have sep := R.horizontal_place (thread J y h) y π d adj
  have mul : pm J.K (R.place y (σ*π)) * pm J.K (R.place y π⁻¹) = pm J.K (R.place y σ) := by
    rw [← pm_mul, ← place_mul,mul_inv_cancel_right]
  rw [perm,pm_mul, insertion_eq,insertion_eq,
    mul_assoc, ← mul_assoc (R.horizontal _),sep,
    mul_assoc (pm _ (R.place y π⁻¹)), ← mul_assoc, mul, prod, mul_assoc]

end OAI.NumberTheory.RankCircuits.Igneous.Freeze.Keys.Reel
end
end

-- OAI.NumberTheory.RankCircuits.Crystal.Swap
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal.Deck
namespace Wire
open EC
open Igneous (Rack)

variable {E : Env} {r : Rack} {u : Job E}
open Equiv (Perm)
open Igneous.Rack (advance observe packCell cellShift)

abbrev Header (r : Rack) (u : Job E) := Deck.Header (r.step u)
abbrev Tail (r : Rack) (u : Job E) := Deck.Tail (r.step u)
abbrev Resid (r : Rack) (u : Job E) := Deck.Resid (r.step u)

lemma residual_card (r : Rack) (u : Job E) :
    Nat.card (Resid r u) = (r.step u)^48 := by
  rw [Nat.card_prod, Nat.card_fin, Nat.card_fin, ← pow_add]

def zipOfCard {X Y : Type} [Finite X] [Finite Y]
    (h : Nat.card X = Nat.card Y) : X ≃ Y :=
  (Finite.equivFinOfCardEq h).trans (Finite.equivFinOfCardEq rfl).symm

def packDrum (r : Rack) (u : Job E) : r.Dummy u ≃ Resid r u :=
  zipOfCard (by rw [residual_card, Nat.card_eq_fintype_card, ZMod.card])

def header (d : r.Dummy u) : Header r u := (packDrum _ _ d).1

variable {a b : StdDuet r} (h : a.Next b)

include h

lemma b_out (i) : Outside a (b.slot i) := fun j => h.ne j i
lemma a_out (i) : Outside b (a.slot i) := fun j => (h.ne i j).symm

lemma cut_step (u : Job E) :
    r.cut u b.1 = r.step u ^ 12 * r.cut u a.1 := by
  unfold Rack.cut
  rw [show b.1.val = a.1.val + 1 from h, ← pow_add]; ring

lemma side_step (u : Job E) :
    r.side u a.1 = r.side u b.1 * r.step u ^ 12 := by
  apply Nat.eq_of_mul_eq_mul_right (NeZero.pos (r.cut u a.1))
  rw [Rack.side_cut, mul_assoc, ← cut_step h, Rack.side_cut]

omit h in
lemma block_ne {a b : StdDuet r} (h : ∀ i, Outside a (b.slot i)) (v : Cord r u) :
    block b (thread a v) = 0 :=
  funext fun _ => funext fun i => thread_out _ _ (h i) _

lemma block_ab (v : Cord r u) : block b (thread a v) = 0 := block_ne (b_out h) v
lemma block_ba (v : Cord r u) : block a (thread b v) = 0 := block_ne (a_out h) v

omit h in
lemma write_ne {a b : StdDuet r} (h : ∀ i, Outside a (b.slot i))
    (v : Note u a) (x) : listen b (write a v x) = listen b x :=
  funext fun i => write_out _ _ _ (h i)

def slicer (u : Job E) : Note u a ≃ r.Dummy u × Note u b :=
  zipOfCard (by
    rw [pair_card, Nat.card_prod, Nat.card_congr (packDrum ..), residual_card, pair_card,
      side_step h]; ring)

def remnant (n : Note u a) : r.Dummy u := (slicer h u n).1
def nub (n : Note u a) : Header r u := header (remnant h n)
def port (n : Note u a) : Note u b := (slicer h u n).2

def sw (x : r.Packet u) : r.Packet u :=
  kit (lid x)
    (write a ((slicer h u).symm (drum x, note b x))
     (write b (port h (note a x)) (lines x)))
    (remnant h (note a x))

variable (x : r.Packet u)

@[simp] lemma lid_sw : lid (sw h x) = lid x := rfl

lemma sw_out (k) (ha : Outside a k) (hb : Outside b k) :
    lines (sw h x) k = lines x k := by
  change write a _ _ _ = _
  rw [write_out _ _ _ ha, write_out _ _ _ hb]

@[simp] lemma drum_sw : drum (sw h x) = remnant h (note a x) := rfl

lemma note_a_sw :
    note a (sw h x) = (slicer h u).symm (drum x, note b x) :=
  listen_write ..

lemma note_b_sw : note b (sw h x) = port h (note a x) := by
  change listen b (write a _ _) = _
  rw [write_ne (b_out h), listen_write]

lemma remnant_sw :
    remnant h (note a (sw h x)) = drum x := by
  rw [remnant, note_a_sw, Equiv.apply_symm_apply]

lemma port_sw :
    port h (note a (sw h x)) = note b x := by
  rw [port, note_a_sw, Equiv.apply_symm_apply]

omit h in
lemma both_lines {x y : r.Packet u}
    (ha : note a x = note a y)
    (hb : note b x = note b y)
    (ho : ∀ k, Outside a k → Outside b k → lines x k = lines y k) :
    lines x = lines y := by
  refine notes_ext a ha ?_
  intro k hk
  rcases in_or_out b k with ⟨i,rfl⟩|k
  · exact congrFun hb i
  · exact ho _ hk k

lemma sw_twice : sw h (sw h x) = x := by
  refine packet_ext rfl (both_lines (a:=a) (b:=b) ?_ ?_ ?_) ?_
  · rw [note_a_sw, drum_sw, note_b_sw]; exact (slicer h u).symm_apply_apply _
  · rw [note_b_sw, port_sw]
  · intro k ha hb; rw [sw_out _ _ _ ha hb, sw_out _ _ _ ha hb]
  · rw [drum_sw, remnant_sw]

def swingPacket (u : Job E) : Perm (r.Packet u) where
  toFun := sw h
  invFun := sw h
  left_inv := sw_twice h
  right_inv := sw_twice h

def swing (u : Job E) : Perm (r.Cell u) := relay 1 (swingPacket h u)

lemma swing_obs (c : r.Cell u) :
    observe (swing h u c) = Rack.hearPod (swingPacket h u) (observe c) :=
  relay_obs ..

lemma sw_flat (ρ : r.Registry u) (ha : block a ρ = 0) (hb : block b ρ = 0) :
    sw h (advance ρ x) = advance ρ (sw h x) := by
  refine packet_ext rfl (both_lines (a:=a) (b:=b) ?_ ?_ ?_) ?_
  · rw [note_a_sw, drum_advance, flat_note _ hb, flat_note _ ha, note_a_sw]
  · rw [note_b_sw, flat_note _ ha, flat_note _ hb, note_b_sw]
  · intro k ea eb
    rw [sw_out _ _ _ ea eb, lines_advance, lines_advance, lid_sw, Pi.add_apply, Pi.add_apply,
      sw_out _ _ _ ea eb]
  · rw [drum_sw, flat_note _ ha, drum_advance, drum_sw]

lemma swing_flat (ρ : r.Registry u) (ha : block a ρ = 0) (hb : block b ρ = 0) :
    Commute (swing h u) (cellShift ρ) := by
  rw [shift_relay]
  exact relay_comm _ _ _ _ (Commute.one_left _) (Equiv.ext fun _ => sw_flat _ _ _ ha hb)

omit h

structure Unravels (U : Duo u →+ Duo u) (w : Perm (Note u a)) : Prop where
  blind : ∀ x y, nub h (w (x + r.step u ^ 12 • y)) = nub h (w x)
  tag : ∀ x z, nub h (w (x + emit a (U z))) = nub h (w x)
  port : ∀ x z, Wire.port h (w (x + emit a (U z))) =
    Wire.port h (w x) + emit b z

section

variable (r u)

def dial (l : r.Level) :
    Module.End ℤ (Grid u.d) →+* Module.End ℤ (r.Letter u l) where
  toFun f := AddMonoidHom.toIntLinearMap {
    toFun x := ⟨f (listenIn _ _ _ x), by
      have : r.side u l • f (listenIn r u l x) = 0 := by
        rw [← map_nsmul, ← map_nsmul, Grid.killed, map_zero, map_zero]
      exact congrArg Subtype.val this⟩
    map_zero' := listenIn_inj r u l (map_zero f)
    map_add' x y := listenIn_inj r u l (map_add f (listenIn r u l x) (listenIn r u l y))
  }
  map_one' := by apply LinearMap.ext; intro x; rfl
  map_zero' := by apply LinearMap.ext; intro x; rfl
  map_add' _ _ := by apply LinearMap.ext; intro x; rfl
  map_mul' _ _ := by apply LinearMap.ext; intro x; rfl

lemma dial_chop (l : r.Level) (f) (x) :
    dial r u l f (r.chop u l x) = r.chop u l (f x) :=
  listenIn_inj _ _ _ (map_nsmul f (r.cut u l) x)
end

lemma dial_act {R : Type*} [CommRing R] (f : R →+* Module.End ℤ (Grid u.d))
    (A : Square R) (x) :
    act ((dial r u a.1).comp f) A (emit a x) = emit a (act f A x) := by
  funext i
  rw [act_apply]
  change dial r u a.1 (f _) (r.chop _ _ _) + dial r u a.1 (f _) (r.chop _ _ _) =
    r.chop _ _ (act f A x i)
  rw [dial_chop, dial_chop, act_apply, map_add]

include h

lemma step_emit (z : Duo u) (i) :
    project _ _ (side_step h u) (emit a z i) = emit b z i := by
  apply Subtype.ext
  change _ • r.cut u a.1 • _ = r.cut u b.1 • _
  rw [cut_step h, mul_smul]

lemma unravels_exists {R : Type*} [CommRing R] (f : R →+* Module.End ℤ (Grid u.d))
    (W : Suede R) :
    ∃ w, Unravels h (act f (W.mat (r.step u))).toAddMonoidHom w := by
  obtain ⟨H⟩ := hand_exists ((dial r u a.1).comp f) W _ _ (side_step h u)
  let w : Perm (Note u a) := H.split.trans
    (((packDrum ..).symm.prodCongr (Equiv.refl _)).trans (slicer h u).symm)
  have nw (x) : nub h (w x) = (H.split x).1.1 := by
    simp [nub, header, remnant, w]
  have pw (x) : port h (w x) = (H.split x).2 := by simp [port, w]
  refine ⟨w, fun x y => ?_, fun x z => ?_, fun x z => ?_⟩
  · rw [nw, nw, H.blur]
  · change nub h (w (x + emit a (act f _ z))) = _
    rw [nw, nw, ← dial_act, H.read]
  · change port h (w (x + emit a (act f _ z))) = _
    rw [pw, pw, ← dial_act]
    funext i; rw [H.move, step_emit h]; rfl

end OAI.NumberTheory.RankCircuits.Crystal.Deck.Wire
end
end

-- OAI.NumberTheory.RankCircuits.Freeze.Loom
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC Crystal.Deck Keys

namespace Loom

variable {E : Env} {r : Rack} {u : Job E}

open Equiv (Perm)

section
variable {I : Type} [Fintype I]

def castShuttle (ρ : r.Row) (Γ : I → r.Cols) (x : I → Grid u.d) : r.Stroke u :=
  ∑ i, Rack.strikeCord (Rack.insertCord ρ (Γ i)) (x i)

def roll (ρ : r.Row) (Γ : I → r.Cols) (x : I → Grid u.d) : Perm (r.Actor u) :=
  Rack.actorShift (castShuttle ρ Γ x)

theorem castShuttle_add (ρ : r.Row) (Γ : I → r.Cols) (x y : I → Grid u.d) :
    castShuttle ρ Γ (x+y) = castShuttle ρ Γ x + castShuttle ρ Γ y := by
  unfold castShuttle
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => ?_
  funext _ _
  exact smul_add ..

theorem roll_add (ρ : r.Row) (Γ : I → r.Cols) (x y : I → Grid u.d) :
    roll ρ Γ (x+y) = roll ρ Γ x * roll ρ Γ y := by
  rw [roll,castShuttle_add,Rack.actorShift_add]; rfl

theorem roll_zero (ρ : r.Row) (Γ : I → r.Cols) :
    roll ρ Γ (0 : I → Grid u.d) = 1 := by simpa using roll_add ρ Γ (0 : I → Grid u.d) 0

end

variable (a : StdDuet r) (Γ : Fin E.r → r.Cols)

def wheel (f : AddAut (Wire.Duo u)) : Perm (r.Actor u) :=
  Equiv.prodCongr (Equiv.refl _) (Wire.spin a f)

theorem wheel_add (f g : AddAut (Wire.Duo u)) :
    wheel a (f+g) = wheel a f * wheel a g := by
  rw [wheel,Wire.spin_add]; rfl

def doubles (x y : Pad u) (b : r.Tile) : Wire.Cord r u :=
  fun j => ∑ i, Γ i b j • (![x i,y i] : Wire.Duo u)

theorem thread_doubles (x y : Pad u) (b : r.Tile) :
    Wire.thread a (doubles Γ x y b) =
    castShuttle (a.slot 0) Γ x b + castShuttle (a.slot 1) Γ y b := by
  classical
  funext ⟨ρ,j⟩
  simp only [Pi.add_apply,castShuttle,Finset.sum_apply,Rack.strikeCord,Rack.insertCord]
  rcases Wire.in_or_out a ρ with ⟨i,rfl⟩ | h
  · rw [Wire.thread_at]
    fin_cases i <;> simp [doubles,Finset.sum_apply,a.inj.eq_iff]
  · rw [Wire.thread_out _ _ h]
    simp [(h 0).symm,(h 1).symm]

abbrev horizontal (x : Pad u) := roll (a.slot 0) Γ x
abbrev vertical (x : Pad u) := roll (a.slot 1) Γ x

theorem commute (x y : Pad u) : Commute (vertical a Γ x) (horizontal a Γ y) := by
  unfold Commute SemiconjBy vertical horizontal roll
  rw [← Rack.actorShift_add,← Rack.actorShift_add,add_comm]

theorem wheel_both (f : AddAut (Wire.Duo u)) (x y v w : Pad u)
    (e : ∀ i, f ![x i,y i] = ![v i,w i]) :
    wheel a f * (horizontal a Γ x * vertical a Γ y) =
    horizontal a Γ v * vertical a Γ w * wheel a f := by
  have c (b) : Wire.castCord f (doubles Γ x y b) = doubles Γ v w b := by
    funext j
    change f (∑ i, _) = _
    rw [map_sum,doubles]
    simp only [map_zsmul,e]
  unfold horizontal vertical roll
  rw [← Rack.actorShift_add,← Rack.actorShift_add]
  apply Equiv.ext
  rintro ⟨b,z⟩
  refine Prod.ext rfl ?_
  have h := Wire.spin_thread a f (doubles Γ x y b)
  rw [c,thread_doubles,thread_doubles] at h
  exact DFunLike.congr_fun h z

theorem wheel_ver (f : AddAut (Wire.Duo u)) (y : Pad u)
    (e : ∀ z, f ![0,z] = ![0,z]) :
    Commute (vertical a Γ y) (wheel a f) := by
  have h := wheel_both a Γ f 0 y 0 y (fun _ => e _)
  rw [horizontal,roll_zero,one_mul] at h
  exact h.symm

def reel : Reel u (r.Actor u) where
  hor := horizontal a Γ
  ver := vertical a Γ
  pitch f := wheel a (Wire.inclineBy f)
  spin g := wheel a (Wire.plain g)
  hor_add := roll_add _ _
  ver_add := roll_add _ _
  pitch_add f g := by rw [Wire.inclineBy_add,wheel_add]
  spin_add f g := by rw [Wire.plain_add,wheel_add]
  ver_hor := commute a Γ
  ver_pitch y f := wheel_ver _ _ _ _ (by intro z; funext i; fin_cases i <;> simp)
  ver_spin y g := wheel_ver _ _ _ _ (by intro z; funext i; fin_cases i <;> simp)
  hor_pitch x f := by
    rw [mul_assoc,(commute ..).eq,
      wheel_both _ _ _ _ (braid u f x) x 0 ?_,vertical,roll_zero,mul_one]
    intro i; funext j; fin_cases j <;> simp [braid]
  spin_hor g x := by
    have k := wheel_both a Γ (Wire.plain g) x 0
      (braid u g.toAddMonoidHom x) 0 (by intro i; funext j; fin_cases j <;> rfl)
    rwa [vertical,roll_zero,mul_one,mul_one] at k
  pitch_spin f g := by rw [← wheel_add,← wheel_add,Wire.inclineBy_plain]

end OAI.NumberTheory.RankCircuits.Igneous.Freeze.Loom
end
end
