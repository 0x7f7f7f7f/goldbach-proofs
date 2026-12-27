import Conjectures.Bsd.PortNeutralUnitary.A24

-- Ported from openai/math (Apache-2.0), BSD/RADCOM at 25d68c071b48.
noncomputable section
open OAI.NumberTheory.BSD.RADCOM
open PortAuxPortNeutralUnitary
open Conjectures.Bsd.SeedC03
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03

-- C03.Loc.Loss.Sum.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Filter Conjectures.Bsd.SeedC03.Coh.Place
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Arr Ob Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {W : Coh} [W.Strict] {A B : W.C.Ob} {f : W.C.Arr}
  {X Y : W.G.Cut} {h k : ℝ}
variable {ι : Type*}
section
variable (s : Finset ι) (v : ι → W.Place) (H : ι → ℝ)
  (c : (s : Set ι).Pairwise fun i j => (v i).Coprime (v j))
  (p : ∀ i ∈ s, 0 ≤ H i)
include c p

theorem sum_reduction_loss {I : W.C.Cut} (b : W.Reg B Y)
    (u : I ≤ B.full) (e : W.η.cut I = Y) :
    ∑ i ∈ s, (W.charge ((v i).spec (H i) B Y) - W.charge (((v i).reduce (H i) B).map I)) ≤
      W.deg B Y - W.charge I := by
  have le := (b.le_sat_iff u).mpr e.le
  have eq (i) (hi : i ∈ s) :
      W.charge ((v i).spec (H i) B Y) - W.charge (((v i).reduce (H i) B).map I) =
        W.charge.gap (((v i).reduce (H i) B).map (W.sat B Y)) (((v i).reduce (H i) B).map I) := by
    rw [b.spec_eq_reduce _ (p i hi), Charge.gap, inf_of_le_right (map_mono _ le)]
  rw [Finset.sum_congr rfl eq, deg]
  exact W.sum_gap_map_le s (fun i => (v i).reduce (H i) B) (fun i _ => by exact Place.src_reduce (v i) (H i) B)
    (fun i hi j hj n _ => (c hi hj n).crt (p i hi) (p j hj)) b.sat_le le
    (e.trans b.eta_sat.symm) (fun _ _ => le_rfl)

theorem sum_cutDefect_le (hf : (Sheet.Arr.On f A B)) (a : W.Reg A X) (b : W.Reg B Y) :
    ∑ i ∈ s, (v i).cutDefect (H i) f X Y ≤ W.cutLoss f X Y := by
  have e : W.η.cut (f.map (W.sat A X) ⊔ W.sat B Y) = (W.η.arr f).map X ⊔ Y := by
    rw [W.η.cut_sup, a.eta_map_sat hf.src, b.eta_sat]
  rw [W.cutLoss_eq_sub hf a b]
  refine Eq.trans_le (Finset.sum_congr rfl ?_) <|
    sum_reduction_loss s v H c p ((a.map b.bundle hf).sup b) (by exact sup_le (le_trans (map_le_full f (W.sat A X)) (Eq.mpr (congrArg (fun x => x.full ≤ B.full) (on_iff.mp hf).right) (le_refl B.full))) (Reg.sat_le b)) e
  intro i hi
  rw [(v i).cutDefect_eq_sup (p i hi) hf (a.dom _) (b.dom _),
    a.spec_eq_reduce _ (p i hi), b.spec_eq_reduce _ (p i hi),
    (v i).map_redArr_reduce _ hf, Arr.map_sup]

theorem sum_defect_le (t : f.tgt = B) (b : W.Bundle B) :
    ∑ i ∈ s, (v i).defect (H i) f ≤ W.loss f := by
  rw [W.loss_eq_sub ⟨rfl, t⟩ b]
  refine Eq.trans_le (Finset.sum_congr rfl ?_) <|
    sum_reduction_loss s v H c p (b.reg_im t) (by exact le_trans (im_le_full f) (Eq.mpr (congrArg (fun x => x.full ≤ B.full) t) (le_refl B.full))) (W.η.cut_imT f)
  intro i hi
  rw [(v i).defect_eq_im (p i hi) t b, (v i).im_redArr _ t]
end
namespace Place
variable (v : W.Place)

theorem cutDefect_le_loss (p : 0 ≤ h) (hf : (Sheet.Arr.On f A B)) (a : W.Reg A X) (b : W.Reg B Y) :
    v.cutDefect h f X Y ≤ W.cutLoss f X Y := by
  simpa using sum_cutDefect_le {()} (fun _ => v) (fun _ => h)
    (by simp) (fun _ _ => p) hf a b

theorem defect_le_loss (p : 0 ≤ h) (t : f.tgt = B) (b : W.Bundle B) :
    v.defect h f ≤ W.loss f := by
  simpa using sum_defect_le {()} (fun _ => v) (fun _ => h)
    (by simp) (fun _ _ => p) t b
open Filter Topology

noncomputable def totalDefect (f : W.C.Arr) : ℝ :=
  ⨆ h : Set.Ici (0 : ℝ), v.defect h f

noncomputable def totalCutDefect (f : W.C.Arr) (X Y : W.G.Cut) : ℝ :=
  ⨆ h : Set.Ici (0 : ℝ), v.cutDefect h f X Y
section
variable (t : f.tgt = B) (b : W.Bundle B)
include t b

theorem defect_le_total (p : 0 ≤ h) : v.defect h f ≤ v.totalDefect f :=
  le_ciSup (f := fun h : Set.Ici (0 : ℝ) => v.defect h f)
    ⟨_, Set.forall_mem_range.mpr (fun h => v.defect_le_loss h.prop t b)⟩ ⟨h, p⟩

theorem totalDefect_nonneg : 0 ≤ v.totalDefect f :=
  (v.defect_nonneg le_rfl t b).trans (v.defect_le_total t b le_rfl)

theorem tendsto_defect :
    Tendsto (fun h : Set.Ici (0 : ℝ) => v.defect h f) atTop (𝓝 (v.totalDefect f)) :=
  tendsto_atTop_ciSup (fun h _ l => v.defect_mono h.prop l t b)
    ⟨_, Set.forall_mem_range.mpr (fun h => v.defect_le_loss h.prop t b)⟩
end
section
variable (hf : (Sheet.Arr.On f A B)) (a : W.Reg A X) (b : W.Reg B Y)
include hf a b

theorem cutDefect_le_total (p : 0 ≤ h) : v.cutDefect h f X Y ≤ v.totalCutDefect f X Y :=
  le_ciSup (f := fun h : Set.Ici (0 : ℝ) => v.cutDefect h f X Y)
    ⟨_, Set.forall_mem_range.mpr (fun h => v.cutDefect_le_loss h.prop hf a b)⟩ ⟨h, p⟩

theorem totalCutDefect_nonneg : 0 ≤ v.totalCutDefect f X Y :=
  (v.cutDefect_nonneg le_rfl hf (a.dom _) (b.dom _)).trans (v.cutDefect_le_total hf a b le_rfl)

theorem tendsto_cutDefect :
    Tendsto (fun h : Set.Ici (0 : ℝ) => v.cutDefect h f X Y) atTop (𝓝 (v.totalCutDefect f X Y)) :=
  tendsto_atTop_ciSup (fun h _ l => v.cutDefect_mono h.prop l hf (a.dom _) (b.dom _))
    ⟨_, Set.forall_mem_range.mpr (fun h => v.cutDefect_le_loss h.prop hf a b)⟩
end
end Place
open Filter Topology
section
variable (v : ι → W.Place) (c : Pairwise fun i j => (v i).Coprime (v j))
  (t : f.tgt = B) (b : W.Bundle B)
include c t b

theorem sum_totalDefect_le (s : Finset ι) :
    ∑ i ∈ s, (v i).totalDefect f ≤ W.loss f :=
  le_of_tendsto' (tendsto_finsetSum s fun i _ => (v i).tendsto_defect t b)
    (fun h => sum_defect_le s v (fun _ => h) (fun _ _ _ _ n => c n)
      (fun _ _ => h.prop) t b)

theorem summable_totalDefect : Summable (fun i => (v i).totalDefect f) :=
  summable_of_sum_le (fun i => (v i).totalDefect_nonneg t b)
    (sum_totalDefect_le v c t b)

theorem tsum_totalDefect_le :
    ∑' i, (v i).totalDefect f ≤ W.loss f :=
  (summable_totalDefect v c t b).tsum_le_of_sum_le (sum_totalDefect_le v c t b)
end
section
variable (v : ι → W.Place) (c : Pairwise fun i j => (v i).Coprime (v j))
  (hf : (Sheet.Arr.On f A B)) (a : W.Reg A X) (b : W.Reg B Y)
include c hf a b

theorem sum_totalCutDefect_le (s : Finset ι) :
    ∑ i ∈ s, (v i).totalCutDefect f X Y ≤ W.cutLoss f X Y :=
  le_of_tendsto' (tendsto_finsetSum s fun i _ => (v i).tendsto_cutDefect hf a b)
    (fun h => sum_cutDefect_le s v (fun _ => h) (fun _ _ _ _ n => c n)
      (fun _ _ => h.prop) hf a b)

theorem summable_totalCutDefect : Summable (fun i => (v i).totalCutDefect f X Y) :=
  summable_of_sum_le (fun i => (v i).totalCutDefect_nonneg hf a b)
    (sum_totalCutDefect_le v c hf a b)

theorem tsum_totalCutDefect_le :
    ∑' i, (v i).totalCutDefect f X Y ≤ W.cutLoss f X Y :=
  (summable_totalCutDefect v c hf a b).tsum_le_of_sum_le (sum_totalCutDefect_le v c hf a b)
end
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end

-- C05.Energy.Indic.lean
section
section
noncomputable section
open Filter Conjectures.Bsd.SeedC03.ShaFiniteness
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness Set MeasureTheory Filter
open scoped unitInterval Topology ENNReal
variable {L : Type*} [RankLat L] (U V : L)

lemma indic_inf : indic (U ⊓ V) = indic U ⊓ indic V := ind_inf ..

lemma indic_sup : indic (U ⊔ V) = indic U ⊔ indic V := ind_sup ..

lemma indic_bot : indic (⊥ : L) = 0 := ind_bot

lemma indic_top : indic (⊤ : L) = anchor 1 := ind_top

lemma indic_inj : indic U = indic V ↔ U = V := ind_inj

lemma indic_mono : Monotone (indic (L := L)) := ind_mono

lemma indic_le_iff : indic U ≤ indic V ↔ U ≤ V := by
  rw [← inf_eq_left, ← indic_inf, indic_inj, inf_eq_left]

lemma indic_nonneg : 0 ≤ indic U := ind_nonneg _

lemma indic_le_one : indic U ≤ anchor 1 := ind_le_one _

lemma len_indic : len (indic U) = len U := len_ind _

lemma size_sq_indic : size (indic U) ^ 2 = len U := size_sq_ind _

lemma size_indic : size (indic U) = √(len U) := by
  rw [← size_sq_indic, Real.sqrt_sq (size_nonneg _)]

lemma size_indic_le : size (indic U) ≤ √(total L) := by
  rw [size_indic]
  exact Real.sqrt_le_sqrt (len_le_total _)

lemma dist_sq_indic : dist (indic U) (indic V) ^ 2 = dist U V := dist_sq_ind ..

lemma pair_indic : pair (indic U) (indic V) = len (U ⊓ V) := pair_ind ..

lemma gap_indic : gap (indic U) (indic V) = gap U V := gap_ind ..

lemma isInd_indic : IsInd (indic U) := isInd_ind _

lemma continuous_indic : Continuous (indic (L := L)) := continuous_ind

lemma cut_indic (t : ℝ) :
    (cut (indic U) t : L) = if t ≤ 0 then ⊤ else if t ≤ 1 then U else ⊥ :=
  cut_ind ..

lemma cut_indic_of_mem {t : ℝ} (h : 0 < t) (h' : t ≤ 1) :
    (cut (indic U) t : L) = U :=
  cut_ind_of_mem _ h h'
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
end
end
end

-- C03.Slope.Tilt.lean
section
section
open Conjectures.Bsd.SeedC03.Deg
open Conjectures.Bsd.SeedC03.Sheet
open Filter Conjectures.Bsd.SeedC03.ShaFiniteness Conjectures.Bsd.SeedC03.Deg.FullOn
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Deg
open Sheet Conjectures.Bsd.SeedC03.ShaFiniteness Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter
open scoped Topology DistRank
variable {C : Sheet} [C.Length] [C.Complete] {U : C.Cut} {ι κ : Type*}
  [Fintype ι] [Fintype κ]
variable (D : Deg C.Cut ℝ) (x y : ι → U.Flag)

@[simp] lemma tilt_zero : D.tilt (fun _ : ι => (0 : U.Flag)) = D := by
  apply Deg.ext <;> intro
  · rfl
  · simp [deg_tilt]

lemma tilt_equiv (e : κ ≃ ι) : D.tilt (fun j => x (e j)) = D.tilt x := by
  apply Deg.ext <;> intro X
  · rfl
  · simp only [deg_tilt]
    exact congrArg _ (e.sum_comp (fun i => pair (x i) (indic (U.bound X))))

lemma tilt_sum (z : κ → U.Flag) :
    D.tilt (Sum.elim x z) = (D.tilt x).tilt z := by
  apply Deg.ext <;> intro
  · rfl
  · simp [deg_tilt, Fintype.sum_sum_type, add_assoc]

lemma deg_tilt_of_le {X : C.Cut} (h : X ≤ U) :
    (D.tilt x).deg X = D.deg X + ∑ i, pair (x i) (indic ⟨X,h⟩) := by
  have e : U.bound X = ⟨X,h⟩ := Subtype.ext (inf_eq_left.mpr h)
  simp only [deg_tilt, e]

lemma deg_tilt_host :
    (D.tilt x).deg U = D.deg U + ∑ i, len (x i) := by
  rw [deg_tilt_of_le _ _ le_rfl]
  change _ + ∑ i, pair (x i) (indic ⊤) = _
  simp [indic_top]

lemma dist_deg_tilt (X : C.Cut) :
    dist ((D.tilt x).deg X) ((D.tilt y).deg X) ≤
      (∑ i, dist (x i) (y i)) * √(len U) := by
  rw [Real.dist_eq, deg_tilt, deg_tilt, add_sub_add_left_eq_sub,
      ← Finset.sum_sub_distrib, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs ..).trans <| Finset.sum_le_sum fun i _ =>
    (abs_pair_sub_left ..).trans <| mul_le_mul_of_nonneg_left (size_indic_le _) dist_nonneg

private lemma continuous_pair_apply {L X : Type*} [TopologicalSpace L] [MetricSpace X] [Zero X]
    {f g : L → X} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun u => pair (f u) (g u)) :=
  by
    have join (op : X → X → ℝ) (c : Continuous (fun p : X × X => op p.1 p.2)) :
        Continuous (fun u => op (f u) (g u)) := c.comp (hf.prodMk hg)
    exact join pair continuous_pair

lemma continuous_deg_tilt (X : C.Cut) :
    Continuous (fun x : ι → U.Flag => (D.tilt x).deg X) := by
  simp only [deg_tilt]
  exact continuous_const.add <| continuous_finsetSum _ fun i _ =>
    continuous_pair_apply (continuous_apply i) continuous_const
variable {D x y}

lemma Same.tilt {D' : Deg C.Cut ℝ} (h : D.Same D') (x : ι → U.Flag) :
    (D.tilt x).Same (D'.tilt x) := h.plus _

lemma Law.tilt (h : D.Law) (le : ∀ ⦃X⦄, D.Reg X → X ≤ U) (x : ι → U.Flag) :
    (D.tilt x).Law where
  bot := h.bot
  deg_bot := by
    rw [deg_tilt_of_le _ _ bot_le, h.deg_bot]
    change _ + ∑ i, pair (x i) (indic ⊥) = _
    simp [indic_bot]
  inf := h.inf
  sup := h.sup
  supermod {X Y} hx hy := by
    let p : Set.Iic U := ⟨X, le hx⟩
    let q : Set.Iic U := ⟨Y, le hy⟩
    rw [deg_tilt_of_le _ _ p.property, deg_tilt_of_le _ _ q.property,
      deg_tilt_of_le _ _ (le (h.inf hx hy)), deg_tilt_of_le _ _ (le (h.sup hx hy)), add_add_add_comm]

    conv_rhs => rw [add_add_add_comm]
    simp only [← Finset.sum_add_distrib]
    refine add_le_add (h.supermod hx hy) (Finset.sum_le_sum fun i _ => ?_)
    change pair (x i) (indic p) + pair (x i) (indic q) ≤
      pair (x i) (indic (p ⊓ q)) + pair (x i) (indic (p ⊔ q))
    simp only [indic_inf, indic_sup, pair_comm (x i)]
    exact pair_supermod ..

lemma Good.tilt (h : D.Good) (le : ∀ ⦃X⦄, D.Reg X → X ≤ U) (x : ι → U.Flag) :
    (D.tilt x).Good where
  toLaw := h.toLaw.tilt le x
  host := h.host
  closed := by
    have hcont : Continuous U.bound := by unfold Cut.bound; fun_prop
    exact h.usc.plus <| continuous_finsetSum _ fun i _ =>
      continuous_pair_apply continuous_const (continuous_indic.comp hcont)
  bdd := by
    obtain ⟨c,hc⟩ := h.bdd
    refine ⟨c + (∑ i, dist (x i) 0) * √(len U), fun X hx => ?_⟩
    have H := D.dist_deg_tilt x (fun _ => 0) X
    rw [tilt_zero, Real.dist_eq] at H
    exact (sub_le_iff_le_add'.mp ((le_abs_self _).trans H)).trans
      (add_le_add_left (hc hx) _)
namespace FullOn
variable (h : D.FullOn U)
include h

lemma tilt (x : ι → U.Flag) : (D.tilt x).FullOn U :=
  ⟨h.toGood.tilt (fun _ => h.le) x, h.top, h.le⟩

private lemma H_tilt_le (x y : ι → U.Flag) (t : ℝ) :
    (D.tilt x).H t - (D.tilt y).H t ≤ (∑ i, dist (x i) (y i)) * √(len U) := by
  rw [sub_le_iff_le_add, (h.tilt x).H_le_iff]
  intro X hx
  refine le_trans ?_ (add_le_add_right ((h.tilt y).score_le_H t hx) _)
  rw [← sub_le_iff_le_add, score, score, sub_sub_sub_cancel_right]
  exact (le_abs_self _).trans (by rw [← Real.dist_eq]; exact D.dist_deg_tilt x y X)

lemma dist_H_tilt (x y : ι → U.Flag) (t : ℝ) :
    dist ((D.tilt x).H t) ((D.tilt y).H t) ≤
      (∑ i, dist (x i) (y i)) * √(len U) := by
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨H_tilt_le h x y t, by simpa only [dist_comm] using H_tilt_le h y x t⟩

lemma continuous_H_tilt (t : ℝ) :
    Continuous (fun x : ι → U.Flag => (D.tilt x).H t) := by
  refine continuous_iff_continuousAt.mpr fun x => tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun y => h.dist_H_tilt y x t) ?_)
  have hc : Continuous (fun y : ι → U.Flag =>
      (∑ i, dist (y i) (x i)) * √(len U)) := by fun_prop
  simpa using hc.tendsto x

lemma continuous_slope_tilt :
    Continuous (fun x : ι → U.Flag => (D.tilt x).slope) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply SLaw.tendsto_of_call
  · simp only [(h.tilt _).mass]
    exact tendsto_const_nhds
  · simp only [(h.tilt _).moment]
    exact (D.continuous_deg_tilt U).tendsto x
  · intro t
    simp only [(h.tilt _).call]
    exact (h.continuous_H_tilt t).tendsto x
end FullOn
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Deg
end
end

-- C03.Slope.StrongTilt.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Deg
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.ShaFiniteness Conjectures.Bsd.SeedC03.Coh.Strong
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
open Sheet Conjectures.Bsd.SeedC03.ShaFiniteness Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {C D : Sheet} [C.Length] [C.Complete] [D.Length] [D.Complete]
  {U : C.Cut} {V : D.Cut} {ι : Type*}

def Pens.ofFlags (g : Levels) (x : ι → U.Flag) : Pens (ι × Fin g.n) C.Cut where
  w ij := g.jump ij.2
  tgt ij := (x ij.1).atCut (g ij.2.succ)

lemma Pens.nonneg_ofFlags (g : Levels) (x : ι → U.Flag) :
    (ofFlags g x).Nonneg := fun ij => (g.jump_pos ij.2).le

lemma Pens.le_ofFlags (g : Levels) (x : ι → U.Flag) (ij) :
    (ofFlags g x).tgt ij ≤ U := F.atCut_le ..
variable {c : ℝ} {f : C.Cut → D.Cut} {k : U.Flag → V.Flag}

lemma Pens.ofFlags_map (v : Via c f k) (g : Levels) (x : ι → U.Flag) :
    ofFlags g (fun i => k (x i)) = (ofFlags g x).map f := by
  refine Pens.ext rfl (funext fun ij => ?_)
  exact v.cut (x ij.1) (g ij.2.succ)

lemma Sheet.Via.levels_supports (v : Via c f k) {g : Levels} {x : U.Flag} (hx : g.Supports x) :
    g.Supports (k x) := by
  intro s t h
  apply Subtype.ext
  change (k x).atCut _ = (k x).atCut _
  rw [v.cut, v.cut]
  exact congrArg f (congrArg Subtype.val (hx h))
variable {g : Levels}

lemma ShaFiniteness.Levels.Supports.pair_atCut {x : U.Flag} (h : g.Supports x) (X : Set.Iic U) :
    pair x (indic X) =
      g.lo * len X.val + ∑ i, g.jump i * len (X.val ⊓ x.atCut (g i.succ)) := by
  simp only [inf_comm X.val]
  exact h.pair_ind_eq X
variable [Fintype ι]

lemma Pens.loss_ofFlags {x : ι → U.Flag} (hx : ∀ i, g.Supports (x i)) (X : Set.Iic U) :
    (ofFlags g x).loss X.val =
      (Fintype.card ι * g.hi) * len X.val - ∑ i, pair (x i) (indic X) := by
  simp only [Pens.loss, Pens.ofFlags, Fintype.sum_prod_type, mul_sub, Finset.sum_sub_distrib,
    (hx _).pair_atCut, Finset.sum_add_distrib]
  simp only [← Finset.sum_mul, g.sum_jump, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  ring
namespace Deg
variable {d : Deg C.Cut ℝ} {e : Deg D.Cut ℝ}

lemma H_tilt_eq_P (le : ∀ ⦃X⦄, d.Reg X → X ≤ U) {x : ι → U.Flag}
    (hx : ∀ i, g.Supports (x i)) (t : ℝ) :
    (d.tilt x).H t = d.P (Pens.ofFlags g x) (Fintype.card ι * g.hi - t) := by
  unfold Deg.P Deg.H
  refine congrArg sSup (Set.image_congr fun X hX => ?_)
  rw [Deg.score, deg_tilt_of_le _ _ (le hX), Deg.score]
  simp only [Deg.penalize]
  have heq := Pens.loss_ofFlags hx ⟨X, le hX⟩
  dsimp only at heq
  rw [heq]
  ring

lemma FullOn.H_tilt_transport (hd : d.FullOn U) (he : e.FullOn V)
    (v : Via c f k) {a : ℝ}
    (h : ∀ {n : ℕ} (p : Pens (ι × Fin n) C.Cut),
      p.Nonneg → (∀ i, p.tgt i ≤ U) → ∀ t,
      e.P (p.map f) t = a * d.P p t)
    (x : ι → U.Flag) (t : ℝ) :
    (e.tilt (fun i => k (x i))).H t = a * (d.tilt x).H t := by
  have ck : Continuous (fun y : ι → U.Flag => fun i => k (y i)) :=
    continuous_pi fun i => v.continuous_map.comp' (continuous_apply i)
  refine congrFun (Continuous.ext_on (dense_pi Set.univ (fun _ _ => dense_simple))
    ((he.continuous_H_tilt t).comp' ck)
    ((continuous_const (y := a)).mul (hd.continuous_H_tilt t)) ?_) x
  intro y hy
  obtain ⟨g, hg⟩ := exists_common_levels (x := y) (fun i => hy i trivial)
  dsimp only [Pi.mul_apply]
  rw [H_tilt_eq_P (fun _ => he.le) (fun i => v.levels_supports (hg i)),
      H_tilt_eq_P (fun _ => hd.le) hg, Pens.ofFlags_map v]
  exact h _ (Pens.nonneg_ofFlags g y) (Pens.le_ofFlags g y) _
end Deg
namespace Coh.Strong
variable {W V : Coh} [W.Strict] [V.Strict] [W.Metric] [V.Metric]
    (F : W.Strong V) {A : W.C.Ob} {X : W.G.Ob}

lemma H_tilt (ha : W.Bundle A) (he : W.η.ob A = X) (x : ι → X.Flag) (t : ℝ) :
    ((V.D (F.c.ob A)).tilt (fun i => F.g.flag X (x i))).H t =
      ((W.D A).tilt x).H t := by
  subst X
  have : F.g.ClosedSub := ⟨fun _ _ ↦ Sheet.Map.Total.all _⟩
  have : F.g.LengthPreserving := .of_rk fun _ _ ↦ F.rk _
  have hd := (F.bundle ha).fullOn
  rw [F.eta_ob] at hd
  refine Eq.trans (ha.fullOn.H_tilt_transport hd
    (F.g.via_flag (Sheet.Map.Total.all _)).toVia ?_ x t) (one_mul _)
  intro _ p hp le s
  rw [one_mul]
  exact F.P ha hp le s

lemma slope_tilt (ha : W.Bundle A) (he : W.η.ob A = X) (x : ι → X.Flag) :
    ((V.D (F.c.ob A)).tilt (fun i => F.g.flag X (x i))).slope =
      ((W.D A).tilt x).slope := by
  unfold Deg.slope
  rw [funext (F.H_tilt ha he x)]
end Coh.Strong
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
end
end
end

-- C03.Slope.FreshEstimate.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Filter Conjectures.Bsd.SeedC03.ShaFiniteness Conjectures.Bsd.SeedC03.Coh.Place
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness Filter Topology
variable {W : Coh} [W.Strict] {A : W.C.Ob}
namespace Place
variable (v : W.Place) {U Y : W.G.Cut}

lemma panel_formula (u : W.Reg A U) (y : W.Reg A Y) {l t : ℝ} (lt : l ≤ t) :
    W.deg (v.panel l t A Y) U =
      W.deg A U + v.weight * l * len U +
        v.weight * (t-l) * len (U ⊓ Y) + v.cutDefect (t-l) A.id U Y := by
  have p := sub_nonneg.mpr lt
  have u' := ((y.dom v).bound_panel (neg_nonpos.mpr p)).comm.reg_iff.mp u
  have sh := v.shift_panel (-(t-l)) 0 t A Y
  rw [zero_add, show -(t-l)+t = l by ring] at sh
  rw [← sh, v.deg_shift t u', v.panel_neg_zero,
      u.deg_modif p ((y.dom v).spec_le p),
      v.cutDefect_id p (u.dom v)]
  unfold gap; ring

lemma increment_lower (u : W.Reg A U) (y : W.Reg A Y)
    {B} {l s t : ℝ} (b : v.Bound l s A B) (st : s ≤ t) :
    v.weight * (t-s) * len (U ⊓ Y) ≤
      W.deg (W.join (v.panel l t A Y) B) U - W.deg B U := by
  have p := (y.dom v).bound_panel (b.le.trans st)
  have c := p.comm.symm.trans b.comm
  have val := c.deg_supermod (p.comm.reg_iff.mp u)
  have m := c.meet_left.meet (c.meet_right.trans b.hi)
  rw [(y.dom v).panel_meet b.le st] at m
  have w := m.deg_le (c.meet_left.reg_iff.mpr (p.comm.reg_iff.mp u))
  have d := v.cutDefect_mono (sub_nonneg.mpr b.le) (sub_le_sub_right st l)
    (f := A.id) (by exact Arr.on_iff.mpr ⟨Ob.src_id A, Ob.tgt_id A⟩) (u.dom v) (y.dom v)
  rw [v.panel_formula u y b.le] at w
  rw [v.panel_formula u y (b.le.trans st)] at val
  linear_combination w + val + d

lemma increment_upper (u : W.Reg A U) (y : W.Reg A Y)
    {B C} {s t : ℝ} (c : W.Comm A C) (st : s ≤ t)
    (m : W.meet C (v.shift s A) = B)
    (j : W.join C (v.shift s A) = v.panel s t A Y) :
    W.deg C U - W.deg B U - v.weight * (t-s) * len (U ⊓ Y)
      ≤ v.totalCutDefect A.id U Y := by
  have val := (c.symm.trans (v.comm_shift_right u.bundle s)).deg_supermod (c.reg_iff.mp u)
  rw [v.deg_shift s u, m, j, v.panel_formula u y st] at val
  refine le_trans ?_ (v.cutDefect_le_total (by exact Arr.on_iff.mpr ⟨Ob.src_id A, Ob.tgt_id A⟩) u y (sub_nonneg.mpr st))
  linear_combination val
variable [W.Metric] {X : W.G.Ob} {x : X.Flag}

def excess (v : W.Place) (A : W.C.Ob) (x : X.Flag) (U : W.G.Cut) : ℝ :=
  W.deg (v.flagMod A x) U - W.deg A U - v.weight * pair x (indic (X.full.bound U))

lemma excess_bound (h : W.RFlag A x) (u : W.Reg A U)
    {g : Levels} (hg : g.Supports x) :
    0 ≤ v.excess A x U ∧
    v.excess A x U ≤
      ∑ i : Fin g.n, v.totalCutDefect A.id U (x.atCut (g i.succ)) := by
  have le : U ≤ X.full := by rw [← h.eta]; exact u.le
  obtain ⟨B,b⟩ := v.builds_exists h hg
  have e : v.excess A x U =
      ∑ i : Fin g.n, (W.deg (B i.succ) U - W.deg (B i.castSucc) U -
        v.weight * g.jump i * len (U ⊓ x.atCut (g i.succ))) := by
    have eq := hg.pair_atCut (X.full.bound U)
    rw [show (X.full.bound U).val = U from inf_eq_left.mpr le] at eq
    rw [Finset.sum_sub_distrib, sum_rises (fun i => W.deg (B i) U), b.last, b.start,
        v.deg_shift _ u, excess, eq]
    simp only [mul_assoc, ← Finset.mul_sum]
    ring
  rw [e]
  constructor
  · refine Finset.sum_nonneg fun i _ => ?_
    rw [b.step]
    exact sub_nonneg.mpr
      (v.increment_lower u (h.reg _) (b.bound i.castSucc) (g.lt_succ i).le)
  · exact Finset.sum_le_sum fun i _ =>
      v.increment_upper u (h.reg _) (b.bound i.succ).comm (g.lt_succ i).le
        (b.grades i).1 (b.grades i).2

lemma excess_nonneg (h : W.RFlag A x) (u : W.Reg A U) :
    0 ≤ v.excess A x U := by
  obtain ⟨_,hg⟩ := h.simple.levels
  exact (v.excess_bound h u hg).1

lemma excess_scale (h : W.RFlag A x) (u : W.Reg A U)
    {g : Levels} (hg : g.Supports x) {c : ℝ} (hc : 0 < c) :
    v.excess A (dil c x) U ≤
      ∑ i : Fin g.n, v.totalCutDefect A.id U (x.atCut (g i.succ)) := by
  refine (v.excess_bound (h.dil hc.le) u (hg.scale hc)).2.trans_eq ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [atCut_dil hc, PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.ShaFiniteness.Levels.scale_val, mul_div_cancel_left₀ _ hc.ne']
  rfl

lemma excess_fresh (h : W.RFlag A x) (u : W.Reg A U)
    {v : ℕ → W.Place} (fresh : Pairwise fun i j => (v i).Coprime (v j))
    {c : ℕ → ℝ} (hc : ∀ i, 0 < c i) :
    Tendsto (fun i => (v i).excess A (dil (c i) x) U) atTop (𝓝 0) := by
  obtain ⟨g,hg⟩ := h.simple.levels
  refine squeeze_zero (fun i => (v i).excess_nonneg (h.dil (hc i).le) u)
    (fun i => (v i).excess_scale h u hg (hc i)) ?_
  have hs (t : ℝ) := (summable_totalCutDefect v fresh (f := A.id)
    (by exact Arr.on_iff.mpr ⟨Ob.src_id A, Ob.tgt_id A⟩) u (h.reg t)).tendsto_atTop_zero
  simpa only [Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ (fun i (_ : (i : Fin g.n) ∈ _) => hs (g i.succ))
variable {l r : ℝ}

lemma excess_increment (h : W.RFlag A x) (le : l ≤ r) (cap : InCap l r x)
    (u : W.Reg A U) (y : W.Reg A Y) (uy : U ≤ Y) :
    |v.excess A x Y - v.excess A x U| ≤ v.weight * (r-l) * (len Y - len U) := by
  let z (Z : W.G.Cut) := indic (X.full.bound Z)
  have lenz {Z : W.G.Cut} (hZ : W.Reg A Z) : len (z Z) = len Z := by
    have e : (X.full.bound Z).val = Z := inf_eq_left.mpr (h.eta ▸ hZ.le)
    exact (len_ind (X := X.Flag) _).trans (congrArg len e)
  have zuy : z U ≤ z Y :=
    ind_mono (show U ⊓ X.full ≤ Y ⊓ X.full from inf_le_inf_right _ uy)
  have p := pair_mono_diff cap.1 zuy
  have q := pair_mono_diff cap.2 zuy
  rw [pair_anchor_left, pair_anchor_left, lenz u, lenz y] at p q
  have b := h.bound v le cap
  have jb := (u.dom v).J_inc (y.dom v) b uy
  unfold excess
  rw [y.deg_lat b.lat, u.deg_lat b.lat]
  rw [abs_le]
  have pos := v.pos
  constructor
  · linear_combination v.weight * q + v.weight * jb.1
  · linear_combination v.weight * p + v.weight * jb.2

lemma excess_lip (h : W.RFlag A x) (le : l ≤ r) (cap : InCap l r x)
    (u : W.Reg A U) (y : W.Reg A Y) :
    |v.excess A x U - v.excess A x Y| ≤ v.weight * (r-l) * dist U Y := by
  have z := u.inf y
  refine (abs_sub_le _ (v.excess A x (U ⊓ Y)) _).trans ?_
  rw [abs_sub_comm _ (v.excess A x Y)]
  refine (add_le_add (v.excess_increment h le cap z u inf_le_left)
    (v.excess_increment h le cap z y inf_le_right)).trans_eq ?_
  rw [Cut.dist_eq]
  simp only [d1, gap, inf_comm Y U]
  ring
end Place
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end

-- C03.Slope.FlagRules.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.ShaFiniteness Conjectures.Bsd.SeedC03.Coh.Map
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
variable {W : Coh} [W.Strict] [W.Metric] {X Y : W.G.Ob}
    {A B : W.C.Ob} {x : X.Flag} {y : Y.Flag}
namespace RFlag
variable (h : W.RFlag A x) (k : W.RFlag B y) (v : W.Place)
include h

omit [W.Strict] in
lemma rk : X.rk = W.r A := by rw [← h.eta]; rfl

lemma score_shift (t : ℝ) :
    v.flagMod A (Conjectures.Bsd.SeedC03.HeckeWeil.AR.shift x t) = v.shift t (v.flagMod A x) := by
  obtain ⟨g,hg⟩ := h.simple.levels
  symm
  refine Below.eq_of_d ?_ ?_
  · refine h.join_closure v g.lo_le_hi hg.cap
      (P := fun C => W.Below (v.shift t C) _) ?_ ?_
    · intro s hs _
      rw [v.shift_panel]
      simpa only [atCut_shift, add_sub_cancel_right] using
        (h.shift t).contains v (hg.cap.shift t).1 (show g.lo+t ≤ s+t from by gcongr)
    · intro C D c b b'
      rw [← v.join_shift t c]
      exact b.join b'
  · rw [(h.shift t).d, v.d_shift, h.d, len_shift, X.rate_flag, h.rk, ← (h.lattice v).comm.r]
    exact (by ring : _ = _).le
include k

omit [W.Strict] in
private lemma caps : ∃ l u, l ≤ u ∧ InCap l u x ∧ InCap l u y := by
  obtain ⟨g,hg⟩ := h.simple.levels
  obtain ⟨g',hg'⟩ := k.simple.levels
  exact ⟨_, _, (min_le_left ..).trans (g.lo_le_hi.trans (le_max_left ..)),
    hg.cap.mono (min_le_left ..) (le_max_left ..),
    hg'.cap.mono (min_le_right ..) (le_max_right ..)⟩

lemma integral {f} (hf : W.Integral A B f)
    (le : ∀ t, f.map (x.atCut t) ≤ y.atCut t) :
    W.Integral (v.flagMod A x) (v.flagMod B y) f := by
  obtain ⟨l,u,e,cx,cy⟩ := h.caps k
  refine h.join_closure v e cx (P := fun C => W.Integral C _ f) ?_
    (fun _ _ c i j => c.integral_join.mpr ⟨i,j⟩)
  intro t ht _
  exact (((h.reg t).dom v).integral_panel ht ((k.reg t).dom v) hf (le t)).grow
    (k.contains v cy.1 ht)

lemma below (b : W.Below A B) (le : ∀ t, x.atCut t ≤ y.atCut t) :
    W.Below (v.flagMod A x) (v.flagMod B y) := by
  obtain ⟨l,u,e,cx,cy⟩ := h.caps k
  refine h.join_closure v e cx (P := fun C => W.Below C _) ?_
    (fun _ _ _ => Below.join)
  intro t ht _
  exact (((h.reg t).dom v).below_panel ht ((k.reg t).dom v) b (le t)).trans
    (k.contains v cy.1 ht)

lemma flagMod_tensor :
    v.flagMod (A * B) (X.tensorFlag Y x y) = v.flagMod A x * v.flagMod B y := by
  obtain ⟨l,u,e,cx,cy⟩ := h.caps k
  have cz : anchor (l+l) ≤ X.tensorFlag Y x y := by
    refine anchor_le_iff.mpr (top_unique ?_)
    change (X * Y).full ≤ (X.tensorFlag Y x y).atCut _
    have ex : x.atCut l = X.full := congrArg Subtype.val (cx.cut_top le_rfl)
    have ey : y.atCut l = Y.full := congrArg Subtype.val (cy.cut_top le_rfl)
    conv_lhs => rw [Ob.full_mul, ← ex, ← ey]
    exact X.mul_le_tensorFlag ..
  symm
  let w := (u-l) + (u-l)
  have hw : u-l ≤ w := by unfold w; linarith
  refine Below.eq_of_d ?_ ?_
  · refine h.join_closure_width v e cx hw (P := fun C => W.Below (C * _) _) ?_ ?_
    swap
    · intro C D c p q
      rw [← c.join_mul (k.lattice v).right]
      exact p.join q
    intro s _ hs
    have e' : s-w ≤ s := by linarith
    have dx := (h.reg s).dom v
    refine k.join_closure_width v e cy hw (P := fun C => W.Below (_ * C) _) ?_ ?_
    swap
    · intro C D c p q
      rw [← c.mul_join (dx.bound_panel e').right]
      exact p.join q
    intro t _ ht
    have dy := (k.reg t).dom v
    have dz := ((h.tensor k).reg (s+t)).dom v
    have e'' : s-w+t ≤ s+t := by linarith
    refine (dx.mul_panel e' (by ring) dy).trans ?_
    refine ((dx.mul dy).panel_mono e'' dz (X.mul_le_tensorFlag ..)).trans ?_
    exact (h.tensor k).contains v
      ((anchor_mono (by unfold w; linarith : s-w+t ≤ l+l)).trans cz) e''
  · rw [(h.tensor k).d, X.len_tensorFlag, h.rk, k.rk,
      W.d_mul h.bundle, W.d_mul (h.lattice v).right, h.d, k.d,
      ← (h.lattice v).comm.r, ← (k.lattice v).comm.r]
    exact (by ring : _ = _).le
end RFlag

lemma Place.flagMod_zero (v : W.Place) (a : W.Bundle A) (he : W.η.ob A = X) :
    v.flagMod A (0 : X.Flag) = A := by
  have h := (a.rFlag_zero he).bound v le_rfl ⟨anchor_zero.le, anchor_zero.ge⟩
  exact (h.hi.antisymm h.lo).trans (v.shift_zero A)

omit [W.Strict] in
private lemma line_cut (x : X.Flag) (t : ℝ) :
    (Ob.tensorFlag 1 X 0 x).atCut t = x.atCut t := by
  rw [Ob.zero_tensorFlag, Ob.atCut_rFlag, Ob.full_one, one_mul]

lemma RFlag.line (h : W.RFlag A x) {L} (hl : W.Line L) : W.RFlag (L * A) x where
  bundle := hl.bundle.mul h.bundle
  eta := by rw [W.η.ob_mulT, hl.eta, one_mul, h.eta]
  simple := h.simple
  reg t := by
    have p := ((hl.bundle.rFlag_zero hl.eta).tensor h).reg t
    rwa [line_cut] at p

lemma RFlag.flagMod_line (h : W.RFlag A x) (v : W.Place) {L} (hl : W.Line L) :
    v.flagMod (L * A) x = L * v.flagMod A x := by
  have z := hl.bundle.rFlag_zero hl.eta
  have e := z.flagMod_tensor h v
  rw [v.flagMod_zero hl.bundle hl.eta] at e
  have l := h.line hl
  exact ((l.below (z.tensor h) v l.bundle.below (fun t => (line_cut x t).ge)).antisymm
    ((z.tensor h).below l v l.bundle.below (fun t => (line_cut x t).le))).trans e

lemma Place.flagMod_indic (v : W.Place) (U : Set.Iic X.full) (h : W.Reg A U.val)
    (e : W.η.ob A = X) {t : ℝ} (ht : 0 ≤ t) :
    v.flagMod A (dil t (indic U)) = v.panel 0 t A U.val := by
  have z := h.dom v
  rcases ht.eq_or_lt with eq | pos
  · subst t
    simpa [z.panel_point, Place.shift_zero] using v.flagMod_zero h.bundle e
  have r := (rFlag_indic U h e).dil ht
  have low : anchor 0 ≤ dil t (indic U) := by
    apply anchor_le_iff.mpr
    apply Subtype.ext
    change (dil t (indic U)).atCut 0 = X.full
    rw [atCut_dil pos, zero_div, atCut_indic, ite_eq_left le_rfl]
  have b := r.contains v low ht
  rw [atCut_dil pos, div_self pos.ne', atCut_indic, ite_eq_right (not_le.mpr zero_lt_one),
      ite_eq_left le_rfl] at b
  symm
  apply b.eq_of_d
  have lenU : len (indic U) = len U.val := len_ind (X := X.Flag) U
  rw [r.d, len_dil ht, lenU, z.d_panel ht, v.shift_zero]
  exact (by ring : _ = _).le

theorem prove_flagLattice : FlagLattice where
  api W := {
    bound := fun h v _ _ le lo hi => h.bound v le ⟨lo,hi⟩
    lattice := RFlag.lattice
    d := RFlag.d
    integral := fun h k => RFlag.integral h k
    mono := fun h k v le => h.below k v h.bundle.below (le_iff_atCut.mp le)
    rTensor := RFlag.tensor
    tensor := RFlag.flagMod_tensor
    rLine := RFlag.line
    line := RFlag.flagMod_line
    rDil := RFlag.dil
    rShift := RFlag.shift
    scoreShift := RFlag.score_shift
    rInd := rFlag_indic
    posInd U h e v t ht := by
      rw [v.flagMod_indic U h e ht, ← v.panel_neg_zero, v.shift_panel,
          neg_add_cancel, zero_add]
  }
namespace Map
variable {V : Coh} [V.Strict] [V.Metric]

lemma rFlag (F : W.Map V) (h : W.RFlag A x) :
    V.RFlag (F.c.ob A) (F.g.flag X x) := by
  have via := F.g.via_flag (Sheet.Map.Total.all X)
  exact {
    bundle := F.bundle h.bundle
    eta := by rw [F.eta_ob, h.eta]
    simple := via.simple h.simple
    reg := fun t => by rw [via.cut]; exact F.reg (h.reg t)
  }

lemma Places.flagMod {F : W.Map V} {v : W.Place} {w : V.Place}
    (p : F.Places v w) (h : W.RFlag A x) :
    F.c.ob (v.flagMod A x) = w.flagMod (F.c.ob A) (F.g.flag X x) := by
  have via := F.g.via_flag (Sheet.Map.Total.all X)
  have k := F.rFlag h
  obtain ⟨g,hg⟩ := h.simple.levels
  symm
  refine Below.eq_of_d ?_ ?_
  · refine k.join_closure w g.lo_le_hi (via.inCap hg.cap)
      (P := fun C => V.Below C (F.c.ob (v.flagMod A x))) ?_ (fun _ _ _ => Below.join)
    intro t lo _
    rw [via.cut, ← p.panel_reg (h.reg _) lo]
    exact F.below (h.contains v hg.cap.1 lo)
  · rw [F.d, h.d, k.d, F.d, p.weight, via.len_map, one_mul]
end Map
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end

-- C03.Slope.TiltCompat.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh.Bundle
open Conjectures.Bsd.SeedC03.ShaFiniteness Conjectures.Bsd.SeedC03.Coh.TiltCompat
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Conjectures.Bsd.SeedC03.ShaFiniteness
variable {W : Coh} [W.Metric] {A B : W.C.Ob} {X Y : W.G.Ob}
  {ι κ : Type*} [Fintype ι] [Fintype κ]
namespace Bundle

theorem fullOn' (ha : W.Bundle A) (he : W.η.ob A = X) : (W.D A).FullOn X.full :=
  he ▸ ha.fullOn

theorem continuous_slope_tilt (ha : W.Bundle A) (he : W.η.ob A = X) :
    Continuous (fun x : ι → X.Flag => ((W.D A).tilt x).slope) :=
  (ha.fullOn' he).continuous_slope_tilt
end Bundle
namespace TiltCompat

theorem mul' [W.TiltCompat]
    (ha : W.Bundle A) (hb : W.Bundle B) (he : W.η.ob A = X) (hf : W.η.ob B = Y)
    (x : ι → X.Flag) (y : ι → Y.Flag) :
    ((W.D (A * B)).tilt (fun i => X.tensorFlag Y (x i) (y i))).slope =
      ((W.D A).tilt x).slope * ((W.D B).tilt y).slope := by
  subst X Y
  let e := (Fintype.equivFin ι).symm
  rw [← Deg.tilt_equiv _ _ e, ← Deg.tilt_equiv _ x e, ← Deg.tilt_equiv _ y e]
  exact mul ha hb (x ∘ e) (y ∘ e)
section Cylinder
variable [W.TiltCompat] (ha : W.Bundle A) (hb : W.Bundle B)
    (he : W.η.ob A = X) (hf : W.η.ob B = Y)
include ha hb he hf

theorem left (x : ι → X.Flag) :
    ((W.D (A * B)).tilt (fun i => X.lFlag Y (x i))).slope =
      ((W.D A).tilt x).slope * W.slope B := by
  simpa only [Ob.tensorFlag_zero, Deg.tilt_zero, Coh.slope] using mul' ha hb he hf x (fun _ => 0)

theorem right (y : ι → Y.Flag) :
    ((W.D (A * B)).tilt (fun i => X.rFlag Y (y i))).slope =
      W.slope A * ((W.D B).tilt y).slope := by
  simpa only [Ob.zero_tensorFlag, Deg.tilt_zero, Coh.slope] using mul' ha hb he hf (fun _ => 0) y

theorem mixed (x : ι → X.Flag) (y : κ → Y.Flag) :
    ((W.D (A * B)).tilt (Sum.elim
      (fun i => X.lFlag Y (x i))
      (fun j => X.rFlag Y (y j)))).slope =
      ((W.D A).tilt x).slope * ((W.D B).tilt y).slope := by
  have h := mul' ha hb he hf (Sum.elim x (fun _ => 0)) (Sum.elim (fun _ => 0) y)
  simp only [Deg.tilt_sum, Deg.tilt_zero] at h
  refine Eq.trans ?_ h
  congr 2
  funext i
  cases i <;> simp
end Cylinder

omit [Fintype ι] in
private theorem mul_ext
    {P Q R : Type*} [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace R]
    {t : P → Q → R} (ct : Continuous (Function.uncurry t))
    {s : Set P} {u : Set Q} (ds : Base.SetDense s) (du : Base.SetDense u)
    {f : (ι → P) → SLaw} {g : (ι → Q) → SLaw} {k : (ι → R) → SLaw}
    (cf : Continuous f) (cg : Continuous g) (ck : Continuous k)
    (h : ∀ x y, (∀ i, x i ∈ s) → (∀ i, y i ∈ u) →
      k (fun i => t (x i) (y i)) = f x * g y) (x y) :
    k (fun i => t (x i) (y i)) = f x * g y := by
  have cl : Continuous (fun z : (ι → P) × (ι → Q) => k (fun i => t (z.1 i) (z.2 i))) := by
    refine ck.comp' (continuous_pi fun i => ?_)
    exact ct.comp₂ ((continuous_apply i).comp continuous_fst)
      ((continuous_apply i).comp continuous_snd)
  refine congrFun (Continuous.ext_on
    ((dense_pi Set.univ (fun _ _ => ds)).prod (dense_pi Set.univ (fun _ _ => du)))
    cl ((cf.comp' continuous_fst).mul (cg.comp' continuous_snd)) ?_) (x,y)
  exact fun _ hz => h _ _ (fun i => hz.1 i trivial) (fun i => hz.2 i trivial)
variable [W.Strict]

theorem of_dense (S : (A : W.C.Ob) → Set (W.η.ob A).Flag)
    (hd : ∀ ⦃A⦄, W.Bundle A → Base.SetDense (S A))
    (h : ∀ {A B} (_ : W.Bundle A) (_ : W.Bundle B) {n : ℕ}
      (x : Fin n → (W.η.ob A).Flag) (y : Fin n → (W.η.ob B).Flag),
      (∀ i, x i ∈ S A) → (∀ i, y i ∈ S B) →
      ((W.D (A*B)).tilt (fun i => (W.η.ob A).tensorFlag (W.η.ob B) (x i) (y i))).slope =
        ((W.D A).tilt x).slope * ((W.D B).tilt y).slope) :
    W.TiltCompat where
  mul {A B} ha hb {_} :=
    mul_ext (Ob.continuous_tensorFlag _ _) (hd ha) (hd hb)
      (ha.continuous_slope_tilt rfl) (hb.continuous_slope_tilt rfl)
      ((ha.mul hb).continuous_slope_tilt (W.η.ob_mulT A B)) (h ha hb)

theorem of_simple
    (h : ∀ {A B} (_ : W.Bundle A) (_ : W.Bundle B) {n : ℕ}
      (x : Fin n → (W.η.ob A).Flag) (y : Fin n → (W.η.ob B).Flag),
      (∀ i, Simple (x i)) → (∀ i, Simple (y i)) →
      ((W.D (A*B)).tilt (fun i => (W.η.ob A).tensorFlag (W.η.ob B) (x i) (y i))).slope =
        ((W.D A).tilt x).slope * ((W.D B).tilt y).slope) :
    W.TiltCompat :=
  of_dense _ (fun _ _ => dense_simple) h
end TiltCompat
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end

-- C03.Slope.Anneal.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Filter Conjectures.Bsd.SeedC03.ShaFiniteness Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness Filter Topology
variable {W : Coh} [W.Strict] [W.Metric] {A B : W.C.Ob} {X Y : W.G.Ob}
    {x : X.Flag} {y : Y.Flag}

lemma Comm.rFlag (c : W.Comm A B) (h : W.RFlag A x) : W.RFlag B x where
  bundle := c.right
  eta := c.eta.symm.trans h.eta
  simple := h.simple
  reg t := c.reg_iff.mp (h.reg t)
namespace Anneal

def scale (v : W.Place) (N : ℕ) := 1 / ((N:ℝ) * v.weight)

def move (x : X.Flag) (A : W.C.Ob) (v : W.Place) (N : ℕ) : W.C.Ob :=
  v.flagMod A (dil (scale v N) x)

def walk (A : W.C.Ob) (x : X.Flag) (v : ℕ → W.Place) (N : ℕ) : List ℕ → W.C.Ob
  | [] => A
  | i :: l => move x (walk A x v N l) (v i) N

omit [W.Strict] [W.Metric] in
lemma scale_nonneg (v : W.Place) (N : ℕ) : 0 ≤ scale v N := by
  unfold scale
  have := v.pos
  positivity

lemma move_comm (h : W.RFlag A x) (v : W.Place) (N : ℕ) :
    W.Comm A (move x A v N) :=
  ((h.dil (scale_nonneg v N)).lattice v).comm

lemma walk_comm (h : W.RFlag A x) (v : ℕ → W.Place) (N : ℕ) (l : List ℕ) :
    W.Comm A (walk A x v N l) := by
  induction l with
  | nil => rw [walk]; exact h.bundle.comm
  | cons i l ih =>
    rw [walk]
    exact ih.trans (move_comm (ih.rFlag h) _ _)

lemma walk_mul (h : W.RFlag A x) (k : W.RFlag B y) (v : ℕ → W.Place)
    (N : ℕ) (l : List ℕ) :
    walk (A * B) (X.tensorFlag Y x y) v N l =
      walk A x v N l * walk B y v N l := by
  induction l with
  | nil => simp [walk]
  | cons i l ih =>
    simp only [walk]
    rw [ih, move, X.dil_tensorFlag]
    exact (((walk_comm h v N l).rFlag h).dil (scale_nonneg _ _)).flagMod_tensor
      (((walk_comm k v N l).rFlag k).dil (scale_nonneg _ _)) _

lemma walk_map {V : Coh} [V.Strict] [V.Metric] (F : W.Map V) (h : W.RFlag A x)
    {v : ℕ → W.Place} {w : ℕ → V.Place} (p : ∀ i, F.Places (v i) (w i))
    (N : ℕ) (l : List ℕ) :
    walk (F.c.ob A) (F.g.flag X x) w N l = F.c.ob (walk A x v N l) := by
  induction l with
  | nil => simp [walk]
  | cons i l ih =>
    have k := (walk_comm h v N l).rFlag h
    have via := F.g.via_flag (Sheet.Map.Total.all X)
    simp only [walk, move]
    rw [(p i).flagMod (k.dil (scale_nonneg _ _)), via.map_dil, ih]
    unfold scale
    rw [(p i).weight]
variable {n : ℕ} (z : Fin (n+1) → X.Flag)

def frac (N k : ℕ) : ℝ := ((N:ℝ)-k)/N

lemma frac_nn {N k : ℕ} (h : k ≤ N) : 0 ≤ frac N k :=
  div_nonneg (sub_nonneg.mpr (by exact_mod_cast h)) (by positivity)

def residual (N k : ℕ) : Fin (n+1) → X.Flag :=
  Fin.cons (dil (frac N k) (z 0)) (fun i => z i.succ)

def atStep (N k : ℕ) (A : W.C.Ob) := (W.D A).tilt (residual z N k)
variable {N k : ℕ}

omit [W.Strict] in
lemma start (h : 0 < N) : atStep z N 0 A = (W.D A).tilt z := by
  have one : frac N 0 = 1 := by simp [frac, (by positivity : (N:ℝ) ≠ 0)]
  have eq : residual z N 0 = z := by
    funext i
    cases i using Fin.cases <;> simp [residual, one]
  rw [atStep, eq]

omit [W.Strict] in
lemma final_step : atStep z N N A = (W.D A).tilt (fun i : Fin n => z i.succ) := by
  apply Deg.ext <;> intro U
  · rfl
  · rw [atStep, Deg.deg_tilt, Deg.deg_tilt, Fin.sum_univ_succ]
    simp [residual, frac]

omit [W.Strict] [W.Metric] in
lemma scale_eq (v : W.Place) (N : ℕ) : v.weight * scale v N = 1/(N:ℝ) := by
  rw [scale, ← div_div, mul_div_cancel₀ _ v.pos.ne']

omit [W.Strict] in
lemma diff (v : W.Place) (lt : k < N) (U : W.G.Cut) :
    (atStep z N (k+1) (move (z 0) A v N)).deg U - (atStep z N k A).deg U =
      v.excess A (dil (scale v N) (z 0)) U := by
  simp only [atStep, Deg.deg_tilt, Fin.sum_univ_succ, residual, Fin.cons_zero, Fin.cons_succ,
    move, D_deg, Place.excess, pair_dil_left (frac_nn lt.le),
    pair_dil_left (frac_nn (show k+1 ≤ N from lt)), pair_dil_left (scale_nonneg v N)]
  rw [← mul_assoc v.weight, scale_eq]
  unfold frac
  push_cast
  ring

lemma excess_full (h : W.RFlag A x) (v : W.Place) : v.excess A x X.full = 0 := by
  have da : W.deg A X.full = W.d A := h.eta ▸ W.deg_full A
  have db := W.deg_full (v.flagMod A x)
  rw [← (h.lattice v).comm.eta, h.eta] at db
  have top : indic (X.full.bound X.full) = anchor 1 := by
    rw [show X.full.bound X.full = ⊤ from Subtype.ext (inf_idem _)]
    exact ind_top
  rw [Place.excess, da, db, h.d, top, pair_anchor]
  ring
variable {v : ℕ → W.Place} (fresh : Pairwise fun i j => (v i).Coprime (v j))
include fresh

lemma move_step (h : W.RFlag A (z 0)) {l u : ℝ} (le : l ≤ u)
    (cap : InCap l u (z 0)) (lt : k < N) :
    Heat.Step ((u-l)/N) (atStep z N k A).slope
      (fun i => (atStep z N (k+1) (move (z 0) A (v i) N)).slope) := by
  have valid (j) (B) (hb : W.RFlag B (z 0)) : (atStep z N j B).FullOn X.full :=
    (hb.bundle.fullOn' hb.eta).tilt _
  have c (i) := move_comm h (v i) N
  have hd (i) := h.dil (scale_nonneg (v i) N)
  refine Heat.step (valid _ _ h) (fun i => valid _ _ ((c i).rFlag h))
    (fun i _ => (c i).reg_iff.symm) ?_
    (fun i => (v i).excess A (dil (scale (v i) N) (z 0)))
    (fun i U _ => diff z (v i) lt U) ?_ ?_ ?_
  · intro i
    rw [← sub_eq_zero, diff z (v i) lt, excess_full (hd i)]
  · exact fun i _ r => (v i).excess_nonneg (hd i) r
  · intro i _ _ r s
    have sc := scale_nonneg (v i) N
    refine ((v i).excess_lip (hd i) (mul_le_mul_of_nonneg_left le sc)
      (cap.dil sc) r s).trans_eq ?_
    rw [← mul_sub, ← mul_assoc (v i).weight, scale_eq]
    ring
  · intro U r
    exact Place.excess_fresh h r fresh fun i => by
      have := (v i).pos
      have : 0 < N := by omega
      unfold scale
      positivity

theorem limit (h : W.RFlag A (z 0)) :
    Tendsto (fun l : List ℕ =>
      ((W.D (walk A (z 0) v l.length l)).tilt (fun i : Fin n => z i.succ)).slope)
      Heat.schedule (𝓝 ((W.D A).tilt z).slope) := by
  obtain ⟨g,hg⟩ := h.simple.levels
  have p : Heat.HeatFlow ((W.D A).tilt z).slope
      (fun N l => (atStep z N l.length (walk A (z 0) v N l)).slope)
      (g.hi-g.lo) := by
    constructor
    · intro N hn
      simp only [List.length_nil, walk, start z hn]
    · intro N l lt
      simp only [walk, List.length_cons]
      exact move_step z fresh ((walk_comm h v N l).rFlag h) g.lo_le_hi hg.cap lt
  simpa only [final_step] using p.limit
end Anneal
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end

-- C03.Slope.TiltPenalty.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Pens
open Conjectures.Bsd.SeedC03.Deg
open Conjectures.Bsd.SeedC03.Deg.FullOn
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.ShaFiniteness Conjectures.Bsd.SeedC03.Coh.TiltCompat
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
open Sheet Conjectures.Bsd.SeedC03.ShaFiniteness Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {C : Sheet} [C.Length] [C.Complete] {ι κ : Type*}
namespace Pens
variable (p : Pens ι C.Cut)

def asFlags (U : C.Cut) (i : ι) : U.Flag :=
  shift (dil (p.w i) (indic (U.bound (p.tgt i)))) (-p.w i)

lemma asFlags_append (q : Pens κ C.Cut) (U : C.Cut) :
    (p.append q).asFlags U = Sum.elim (p.asFlags U) (q.asFlags U) := by
  ext i; cases i <;> rfl

lemma simple_asFlags (U : C.Cut) (i : ι) : Simple (p.asFlags U i) :=
  ((simple_ind _).dil _).shift _

lemma asFlags_map {D : Sheet} [D.Length] [D.Complete] {U : C.Cut} {V : D.Cut}
    {c : ℝ} {f : C.Cut → D.Cut} {g : U.Flag → V.Flag} (via : Via c f g)
    (le : ∀ i, p.tgt i ≤ U) :
    (p.map f).asFlags V = fun i => g (p.asFlags U i) := by
  funext i
  have eq : f (U.bound (p.tgt i)) = (V.bound ((p.map f).tgt i) : D.Cut) := by
    change f (_ ⊓ U) = f (p.tgt i) ⊓ V
    rw [inf_eq_left.mpr (le i), inf_eq_left.mpr (via.le (le i))]
  simp only [asFlags, via.map_shift, via.map_dil, via.map_indic eq]
  rfl
variable {p}

lemma Nonneg.pair_asFlags (h : p.Nonneg) {U : C.Cut} (i : ι) (X : Set.Iic U) :
    pair (p.asFlags U i) (indic X) =
      -(p.w i * (len (X : C.Cut) - len (X.val ⊓ p.tgt i))) := by
  rw [asFlags, pair_shift_left, pair_dil_left (h i), pair_indic, len_indic]
  change _ * len ((p.tgt i ⊓ U) ⊓ X.val) + _ * len X.val = _
  rw [inf_assoc, inf_eq_right.mpr (show X.val ≤ U from X.property), inf_comm]
  ring
end Pens
variable [Fintype ι] [Fintype κ]
namespace Deg
variable {D : Deg C.Cut ℝ} {U : C.Cut} {p : Pens ι C.Cut}

lemma same_penalize_tilt (le : ∀ ⦃X⦄, D.Reg X → X ≤ U) (hp : p.Nonneg) :
    (D.penalize p).Same (D.tilt (p.asFlags U)) where
  iff _ := .rfl
  eq {X} hx := by
    rw [deg_tilt_of_le _ _ (le hx)]
    simp only [Deg.penalize, Pens.loss, hp.pair_asFlags, Finset.sum_neg_distrib, sub_eq_add_neg]
namespace FullOn
variable (h : D.FullOn U)
include h

lemma slope_penalize_tilt (hp : p.Nonneg) :
    (D.penalize p).slope = (D.tilt (p.asFlags U)).slope :=
  (same_penalize_tilt (fun _ => h.le) hp).slope

lemma P_tilt (hp : p.Nonneg) (t : ℝ) : D.P p t = (D.tilt (p.asFlags U)).slope.call (-t) := by
  rw [P, (h.tilt _).call]
  exact congrFun (same_penalize_tilt (fun _ => h.le) hp).H _
end FullOn
end Deg
namespace Coh.TiltCompat
variable {W : Coh} [W.Strict] [W.Metric] [W.TiltCompat] {A B : W.C.Ob}
    (ha : W.Bundle A) (hb : W.Bundle B) {p : Pens ι W.G.Cut}
include ha hb

lemma penalize_left (hp : p.Nonneg) (le : ∀ i, p.tgt i ≤ (W.η.ob A).full) :
    ((W.D (A * B)).penalize (p.map (· * (W.η.ob B).full))).slope =
      ((W.D A).penalize p).slope * W.slope B := by
  have h := (ha.mul hb).fullOn' (W.η.ob_mulT A B)
  rw [h.slope_penalize_tilt (hp.map _), ha.fullOn.slope_penalize_tilt hp,
    p.asFlags_map (Ob.via_lFlag _ _).toVia le]
  exact left ha hb rfl rfl _

lemma penalize_right (hp : p.Nonneg) (le : ∀ i, p.tgt i ≤ (W.η.ob B).full) :
    ((W.D (A * B)).penalize (p.map ((W.η.ob A).full * ·))).slope =
      W.slope A * ((W.D B).penalize p).slope := by
  have h := (ha.mul hb).fullOn' (W.η.ob_mulT A B)
  rw [h.slope_penalize_tilt (hp.map _), hb.fullOn.slope_penalize_tilt hp,
    p.asFlags_map (Ob.via_rFlag _ _).toVia le]
  exact right ha hb rfl rfl _

lemma penalize_mixed {q : Pens κ W.G.Cut}
    (hp : p.Nonneg) (hq : q.Nonneg)
    (le : ∀ i, p.tgt i ≤ (W.η.ob A).full) (le' : ∀ j, q.tgt j ≤ (W.η.ob B).full) :
    ((W.D (A * B)).penalize
      ((p.map (· * (W.η.ob B).full)).append (q.map ((W.η.ob A).full * ·)))).slope =
      ((W.D A).penalize p).slope * ((W.D B).penalize q).slope := by
  have h := (ha.mul hb).fullOn' (W.η.ob_mulT A B)
  rw [h.slope_penalize_tilt ((hp.map _).append (hq.map _)),
    ha.fullOn.slope_penalize_tilt hp, hb.fullOn.slope_penalize_tilt hq,
    Pens.asFlags_append,
    p.asFlags_map (Ob.via_lFlag _ _).toVia le,
    q.asFlags_map (Ob.via_rFlag _ _).toVia le']
  exact mixed ha hb rfl rfl _ _
end Coh.TiltCompat
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
end
end
end

-- C03.Slope.FreshProof.lean
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Filter Conjectures.Bsd.SeedC03.Coh.Map
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Filter Topology
variable {W : Coh} [W.Strict]
section Tensor
variable [W.Metric] [W.TensorCompat]
    {v : ℕ → W.Place} (fresh : Pairwise fun i j => (v i).Coprime (v j))
include fresh

lemma tensor_fresh {X Y : W.G.Ob} {A B : W.C.Ob} (a : W.Bundle A) (b : W.Bundle B)
    {n : ℕ} {x : Fin n → X.Flag} {y : Fin n → Y.Flag}
    (hx : ∀ i, W.RFlag A (x i)) (hy : ∀ i, W.RFlag B (y i)) :
    ((W.D (A*B)).tilt (fun i => X.tensorFlag Y (x i) (y i))).slope =
      ((W.D A).tilt x).slope * ((W.D B).tilt y).slope := by
  induction n generalizing A B with
  | zero =>
    simp only [Deg.tilt_empty]
    exact TensorCompat.mul a b
  | succ n ih =>
    let z i := X.tensorFlag Y (x i) (y i)
    refine tendsto_nhds_unique_of_eventuallyEq
      (Anneal.limit z fresh ((hx 0).tensor (hy 0)))
      ((Anneal.limit x fresh (hx 0)).mul (Anneal.limit y fresh (hy 0))) ?_
    refine Eventually.of_forall fun l => ?_
    simp only [z, Anneal.walk_mul (hx 0) (hy 0)]
    have ca := Anneal.walk_comm (hx 0) v l.length l
    have cb := Anneal.walk_comm (hy 0) v l.length l
    exact ih ca.right cb.right (fun i => ca.rFlag (hx i.succ)) (fun i => cb.rFlag (hy i.succ))

lemma tilt_fresh [W.Dense] : W.TiltCompat :=
  TiltCompat.of_dense
    (fun A => {x | W.RFlag A x})
    (fun _ a => a.dense_rFlag rfl)
    (fun a b _ _ _ hx hy => tensor_fresh fresh a b hx hy)
end Tensor
variable {V : Coh} [V.Strict]
namespace Map

lemma infPlaces (F : W.Map V) (h : W.InfPlaces) : V.InfPlaces := by
  obtain ⟨v,fresh⟩ := h
  exact ⟨fun i => F.pushPlace (v i), fun _ _ ne =>
    (F.places_pushPlace _).coprime (F.places_pushPlace _) (fresh ne)⟩
variable [W.Metric] [V.Metric] (F : W.Map V) (fresh : W.InfPlaces)
    (hs : ∀ ⦃A⦄, W.Bundle A → V.slope (F.c.ob A) = W.slope A)
    {X : W.G.Ob} {A : W.C.Ob}
include fresh hs

lemma tilt_rational (a : W.Bundle A) {n : ℕ} {x : Fin n → X.Flag}
    (hx : ∀ i, W.RFlag A (x i)) :
    ((V.D (F.c.ob A)).tilt (fun i => F.g.flag X (x i))).slope =
      ((W.D A).tilt x).slope := by
  induction n generalizing A with
  | zero =>
    simp only [Deg.tilt_empty]
    exact hs a
  | succ n ih =>
    obtain ⟨v,fv⟩ := fresh
    have fw : Pairwise fun i j => (F.pushPlace (v i)).Coprime (F.pushPlace (v j)) :=
      fun _ _ ne => (F.places_pushPlace _).coprime (F.places_pushPlace _) (fv ne)
    let y i := F.g.flag X (x i)
    refine tendsto_nhds_unique_of_eventuallyEq
      (Anneal.limit y fw (F.rFlag (hx 0))) (Anneal.limit x fv (hx 0)) ?_
    refine Eventually.of_forall fun l => ?_
    simp only [y, Anneal.walk_map F (hx 0) (v := v) (fun i => F.places_pushPlace (v i))]
    have c := Anneal.walk_comm (hx 0) v l.length l
    exact ih c.right (fun i => c.rFlag (hx i.succ))
variable [W.Dense]

lemma tilt_all (a : W.Bundle A) {n : ℕ} (x : Fin n → (W.η.ob A).Flag) :
    ((V.D (F.c.ob A)).tilt (fun i => F.g.flag (W.η.ob A) (x i))).slope =
      ((W.D A).tilt x).slope := by
  have via := F.g.via_flag (Sheet.Map.Total.all (W.η.ob A))
  have c : Continuous (fun x : Fin n → (W.η.ob A).Flag => fun i =>
      F.g.flag (W.η.ob A) (x i)) :=
    continuous_pi fun i => via.continuous_map.comp' (continuous_apply i)
  refine congrFun (Continuous.ext_on
    (dense_pi Set.univ (fun _ _ => a.dense_rFlag rfl))
    (((F.bundle a).continuous_slope_tilt (F.eta_ob A)).comp' c)
    (a.continuous_slope_tilt rfl) ?_) x
  exact fun _ h => F.tilt_rational fresh hs a (fun i => h i trivial)

lemma P_fresh (a : W.Bundle A) {n : ℕ} (p : Pens (Fin n) W.G.Cut) (t : ℝ)
    (nn : p.Nonneg) (le : ∀ i, p.tgt i ≤ (W.η.ob A).full) :
    (V.D (F.c.ob A)).P (p.map F.g.cut) t = (W.D A).P p t := by
  have via := F.g.via_flag (Sheet.Map.Total.all (W.η.ob A))
  have nm : (p.map F.g.cut).Nonneg := nn
  rw [((F.bundle a).fullOn' (F.eta_ob A)).P_tilt nm, (a.fullOn' rfl).P_tilt nn,
      p.asFlags_map via.toVia le, F.tilt_all fresh hs a]
end Map

theorem prove_freshness : Freshness where
  tilt h := by
    obtain ⟨_,h⟩ := h
    exact tilt_fresh h
  push := Map.infPlaces
  P_fin F h hs _ a := F.P_fresh h hs a
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end

-- C03.Strict.Signature.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet

structure Replacement (W : Coh) where
  o : Over W.G
  [strict : o.coh.Strict]
  c : W.C.Map o.coh.C
  [ct : c.Total]
  [cp : c.PP]
  [cs : c.Sym]
  [ce : c.IsEquiv]
  eta_ob (A) : o.coh.η.ob (c.ob A) = W.η.ob A
  eta_arr (f) : o.coh.η.arr (c.arr f) = W.η.arr f
  eta_unit : o.coh.η.arr c.unit = W.η.unit
  eta_split (A B) : o.coh.η.arr (c.split A B) = W.η.split A B
  bundle (A) : o.coh.Bundle (c.ob A) ↔ W.Bundle A
  d (A) : o.coh.d (c.ob A) = W.d A
namespace Replacement
instance inststrictPort {W : Coh} (z : Replacement W) : z.o.coh.Strict := z.strict
instance instctPort {W : Coh} (z : Replacement W) : z.c.Total := z.ct
instance instcpPort {W : Coh} (z : Replacement W) : z.c.PP := z.cp
instance instcsPort {W : Coh} (z : Replacement W) : z.c.Sym := z.cs
instance instcePort {W : Coh} (z : Replacement W) : z.c.IsEquiv := z.ce
end Replacement

structure CanAdjust
    {W V : Coh} [W.Strict] [V.Strict]
    (c : W.C.Map V.C) [c.Sym]
    (g : W.G.Map V.G)
    (i : W.C.Ob → V.G.Arr) : Prop where
  rk (X) : (g.ob X).rk = X.rk
  bundle {A} : W.Bundle A → V.Bundle (c.ob A)
  d (A) : V.d (c.ob A) = W.d A
  on (A) : (Sheet.Arr.On (i A) (V.η.ob (c.ob A)) (g.ob (W.η.ob A)))
  iso (A) : (i A).Iso
  natural (f : W.C.Arr) :
    (Sheet.Arr.comp (i f.tgt) (V.η.arr (c.arr f))) = (Sheet.Arr.comp (g.arr (W.η.arr f)) (i f.src))
  unit : i 1 = V.η.arr c.unit
  split (A B) : i (A * B) = (Sheet.Arr.comp (i A * i B) (V.η.arr (c.split A B)))

class Strictifier : Prop where
  present (W : Coh) : Nonempty (Replacement W)
  adjust
      {W V : Coh} [W.Strict] [V.Strict]
      {c : W.C.Map V.C} [c.Total] [c.PP] [c.Sym]
      {g : W.G.Map V.G} [g.Total] [g.PP] [g.Sym] [g.Strict]
      {i : W.C.Ob → V.G.Arr} :
      CanAdjust c g i →
      ∃ (F : W.Map V) (τ : c.Trans F.c), F.Over g ∧ τ.IsIso ∧ τ.Monoidal ∧
        ∀ A, V.η.arr (τ.app A) = i A
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end
end

-- C03.Strict.Labels.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.SF
open Sheet Sheet.Ob Sheet.Arr
variable (W : Coh)

class Std : Prop where
  sub {X Y} {f : W.C.Arr} (h : (Sheet.Arr.On f X Y)) : f.Mono → W.Bundle Y → W.Bundle X
  faithful {f g : W.C.Arr} :
    f.Par g → W.Bundle f.tgt → W.η.arr f = W.η.arr g → f = g
  plus (X Y) : W.Bundle ((Sheet.HasPlus.plus X Y)) ↔ W.Bundle X ∧ W.Bundle Y
  of_zero {X : W.C.Ob} : X.full = ⊥ → W.Bundle X
  of_mul {X Y} : W.Bundle (X * Y) → (X * Y).full ≠ ⊥ → W.Bundle X ∧ W.Bundle Y
variable {W}

theorem bundle_iso [Std W] {X Y} {f : W.C.Arr}
    (h : (Sheet.Arr.On f X Y)) (i : f.Iso) : W.Bundle X ↔ W.Bundle Y :=
  ⟨Std.sub (by exact on_iff.mpr ⟨Eq.trans (src_inv f) (on_iff.mp h).right, Eq.trans (tgt_inv f) (on_iff.mp h).left⟩) i.inv.mono, Std.sub h i.mono⟩

structure Comp (l m : W.η.Link) (f : W.C.Arr) : Prop where
  on : (Sheet.Arr.On f l.src m.src)
  iso : f.Iso
  eq : l.arr m f = l.tgt.id
namespace Comp
variable {l m n : W.η.Link} {f g : W.C.Arr}

theorem refl (l : W.η.Link) : Comp l l l.src.id :=
  ⟨by exact on_iff.mpr ⟨src_id l.src, tgt_id l.src⟩, by exact iso_id l.src, by simp⟩

theorem tgt (h : Comp l m f) : l.tgt = m.tgt := by
  simpa using congrArg Arr.tgt h.eq.symm

theorem inv (h : Comp l m f) : Comp m l f.inv := by
  have t := h.on
  refine ⟨by exact on_iff.mpr ⟨Eq.trans (src_inv f) (on_iff.mp t).right, Eq.trans (tgt_inv f) (on_iff.mp t).left⟩, h.iso.inv, ?_⟩
  rw [Map.Link.arr_inv _ _ t h.iso, h.eq, h.tgt]
  exact Iso.inv_eq_of_right (by exact iso_id m.tgt) (by exact Eq.trans (tgt_id m.tgt) (Eq.symm (src_id m.tgt))) (by simp)

theorem trans (h : Comp l m f) (k : Comp m n g) : Comp l n ((Sheet.Arr.comp g f)) := by
  have t := h.on
  have s := k.on
  have i := h.iso
  have j := k.iso
  exact ⟨by exact on_iff.mpr ⟨Eq.trans (src_comp g f) (on_iff.mp t).left, Eq.trans (tgt_comp g f) (on_iff.mp s).right⟩, by exact Iso.comp j i (Eq.trans (on_iff.mp t).right (Eq.symm (on_iff.mp s).left)), by rw [Map.Link.arr_comp _ _ _ t s, k.eq, h.eq, h.tgt]; simp⟩

theorem bundle [Std W] (h : Comp l m f) : W.Bundle l.src ↔ W.Bundle m.src :=
  bundle_iso h.on h.iso

theorem iso_sq (h : Comp l m f) : (Sheet.Arr.comp m.iso (W.η.arr f)) = l.iso := by
  rw [← l.arr_iso m h.on.src, h.eq, id_comp (by exact Map.Link.tgt_iso l)]

theorem unique [Std W] (h : Comp l m f) (k : Comp l m g)
    (b : W.Bundle m.src) : f = g := by
  have t := h.on
  have s := k.on
  refine Std.faithful (by exact par_iff.mpr ⟨Eq.trans (on_iff.mp t).left (Eq.symm (on_iff.mp s).left), Eq.trans (on_iff.mp t).right (Eq.symm (on_iff.mp s).right)⟩) (by rw [t.tgt]; exact b) ?_
  exact m.isIso.mono.cancel (by exact Eq.trans (Eq.trans (W.η.tgt_arr f) (congrArg (fun x => W.η.5 x) (on_iff.mp t).right)) (Eq.symm (Map.Link.src_iso m))) (by exact Eq.trans (Eq.trans (W.η.tgt_arr g) (congrArg (fun x => W.η.5 x) (on_iff.mp s).right)) (Eq.symm (Map.Link.src_iso m))) (h.iso_sq.trans k.iso_sq.symm)
end Comp
section Normal
variable {α : Type*} {r : α → α → Prop}

def Normal (r : α → α → Prop) (a : α) : Prop :=
  have : Nonempty α := ⟨a⟩
  a = Classical.epsilon (r a)

theorem exists_normal (hr : Equivalence r) (a : α) :
    ∃ b, Normal r b ∧ r b a := by
  let : Nonempty α := ⟨a⟩
  let b := Classical.epsilon (r a)
  have h : r a b := Classical.epsilon_spec ⟨a, hr.refl a⟩
  refine ⟨b, ?_, hr.symm h⟩
  unfold Normal
  have : r b = r a := funext fun _ => propext ⟨hr.trans h, hr.trans (hr.symm h)⟩
  rw [this]

theorem normal_unique (hr : Equivalence r) {a b : α}
    (ha : Normal r a) (hb : Normal r b) (h : r a b) : a = b := by
  let : Nonempty α := ⟨a⟩
  change a = Classical.epsilon (r a) at ha
  change b = Classical.epsilon (r b) at hb
  have : r b = r a := funext fun _ => propext ⟨hr.trans h, hr.trans (hr.symm h)⟩
  rw [this] at hb
  exact ha.trans hb.symm
end Normal

def Alias (l m : W.η.Link) : Prop := ∃ f, Comp l m f

theorem alias_equiv : Equivalence (Alias (W := W)) where
  refl l := ⟨_, Comp.refl l⟩
  symm := by rintro _ _ ⟨_,h⟩; exact ⟨_, h.inv⟩
  trans := by rintro _ _ _ ⟨_,h⟩ ⟨_,k⟩; exact ⟨_, h.trans k⟩
variable (W)

structure Req where
  l : W.η.Link
  P : W.η.Link
  p : W.C.Arr
  on : (Sheet.Arr.On p P.src l.src)
  epi : p.Epi
  bundle : W.Bundle P.src
  normalP : Normal Alias P
  trivial : W.Bundle l.src → P = l ∧ p = l.src.id
variable {W}

def Req.rel (x y : Req W) : Prop :=
  x.P = y.P ∧ ∃ f, Comp x.l y.l f ∧ (Sheet.Arr.comp f x.p) = y.p

theorem Req.equiv : Equivalence (Req.rel (W := W)) where
  refl x := ⟨rfl, _, Comp.refl x.l, id_comp x.on.tgt⟩
  symm := by
    rintro x y ⟨e,f,h,g⟩
    refine ⟨e.symm, _, h.inv, ?_⟩
    rw [← g, ← comp_assoc, h.iso.inv_comp, h.on.src, id_comp x.on.tgt]
  trans := by
    rintro x y z ⟨e,f,h,g⟩ ⟨e',f',h',g'⟩
    exact ⟨e.trans e', _, h.trans h', by rw [comp_assoc, g, g']⟩
variable (W)

structure Label extends Req W where
  normal : ¬W.Bundle l.src → Normal Req.rel toReq
namespace Label
variable {W}

def base (m : W.η.Link) (b : W.Bundle m.src) (h : Normal Alias m) : Label W where
  l := m
  P := m
  p := m.src.id
  on := by exact on_iff.mpr ⟨src_id m.src, tgt_id m.src⟩
  epi := by exact Iso.epi (iso_id m.src)
  bundle := b
  normalP := h
  trivial := fun _ => ⟨rfl,rfl⟩
  normal nb := (nb b).elim
variable {x y : Label W} {f : W.C.Arr}

def top (x : Label W) : Label W := base x.P x.bundle x.normalP

theorem src_p (x : Label W) : x.p.src = x.top.l.src := x.on.src

theorem tgt_p (x : Label W) : x.p.tgt = x.l.src := x.on.tgt

theorem bundle_top (x : Label W) : W.Bundle x.top.l.src := x.bundle

theorem ext (hl : x.l = y.l) (hP : x.P = y.P) (hp : x.p = y.p) : x = y := by
  rcases x with ⟨⟨⟩,_⟩
  rcases y with ⟨⟨⟩,_⟩
  cases hl; cases hP; cases hp
  rfl

theorem ext_bundle (bx : W.Bundle x.l.src) (hl : x.l = y.l) : x = y := by
  have hx := x.trivial bx
  have hy := y.trivial (by rwa [← hl])
  exact ext hl (by rw [hx.1, hy.1, hl]) (by rw [hx.2, hy.2, hl])

theorem top_eq (bx : W.Bundle x.l.src) : x.top = x :=
  ext_bundle x.bundle_top (x.trivial bx).1

theorem p_eq (bx : W.Bundle x.l.src) : x.p = x.l.src.id := (x.trivial bx).2

theorem normal_bundle (bx : W.Bundle x.l.src) : Normal Alias x.l := by
  rw [← (x.trivial bx).1]
  exact x.normalP
variable [Std W]

theorem compare_bundle (bx : W.Bundle x.l.src) (h : Comp x.l y.l f) :
    x = y ∧ f = x.l.src.id := by
  have : x = y := ext_bundle bx <| normal_unique alias_equiv
    (normal_bundle bx) (normal_bundle (h.bundle.mp bx)) ⟨_,h⟩
  subst y
  exact ⟨rfl, h.unique (Comp.refl _) bx⟩

theorem compare (h : Comp x.l y.l f)
    (s : ¬W.Bundle x.l.src → x.top = y.top ∧ (Sheet.Arr.comp f x.p) = y.p) :
    x = y ∧ f = x.l.src.id := by
  by_cases b : W.Bundle x.l.src
  · exact compare_bundle b h
  obtain ⟨e,g⟩ := s b
  have he : x.toReq = y.toReq :=
    normal_unique Req.equiv (x.normal b) (y.normal (h.bundle.not.mp b))
      ⟨congrArg (fun z => z.l) e, _, h, g⟩
  have : x = y := by cases x; cases y; cases he; rfl
  subst y
  have t := h.on
  exact ⟨rfl, x.epi.cancel (by exact Eq.trans (tgt_p x) (Eq.symm (on_iff.mp t).left)) (by exact Eq.trans (tgt_p x) (Eq.symm (src_id x.l.src))) (g.trans (id_comp x.on.tgt).symm)⟩

theorem exists_bundle (m : W.η.Link) (b : W.Bundle m.src) :
    ∃ (x : Label W), ∃ f, Comp x.l m f := by
  obtain ⟨n,h,_,g⟩ := exists_normal alias_equiv m
  exact ⟨base n (g.bundle.mpr b) h, _, g⟩

theorem rename (m : W.η.Link) (z : Label W) (p : W.C.Arr)
    (t : (Sheet.Arr.On p z.l.src m.src)) (b : W.Bundle z.l.src) (e : p.Epi) :
    ∃ x : Label W, ∃ f, Comp x.l m f ∧
      (¬W.Bundle m.src → x.top = z ∧ (Sheet.Arr.comp f x.p) = p) := by
  by_cases h : W.Bundle m.src
  · obtain ⟨x,_,g⟩ := exists_bundle m h
    exact ⟨x,_,g,fun nb => (nb h).elim⟩
  let r : Req W := ⟨m,z.l,p,t,e,b,normal_bundle b,fun hm => (h hm).elim⟩
  obtain ⟨r',n,u,f,g,s⟩ := exists_normal Req.equiv r
  exact ⟨⟨r',fun _ => n⟩,f,g,fun _ => ⟨ext_bundle r'.bundle u,s⟩⟩

theorem exists_label (m : W.η.Link) : ∃ x : Label W, ∃ f, Comp x.l m f := by
  obtain ⟨p,t,b,e⟩ := W.exists_cover m.src
  obtain ⟨z,f,h⟩ := exists_bundle (W.η.link p.src) (by (focus (rewrite [Map.src_link]; rotate_left; exact Map.dom_all W.η p.src; try with_reducible rfl)); exact b)
  have s := h.on
  have i := h.iso
  obtain ⟨x,_,g,_⟩ := rename m z ((Sheet.Arr.comp p f)) (by exact on_iff.mpr ⟨Eq.trans (src_comp p f) (on_iff.mp s).left, Eq.trans (tgt_comp p f) t⟩)
    (h.bundle.mpr (by (focus (rewrite [Map.src_link]; rotate_left; exact Map.dom_all W.η p.src; try with_reducible rfl)); exact b)) (by exact Epi.comp e (Iso.epi i) (Eq.trans (on_iff.mp s).right (Map.src_link W.η (Map.dom_all W.η p.src))))
  exact ⟨x,_,g⟩

theorem comp_unique {m : W.η.Link} {g : W.C.Arr}
    (h : Comp x.l m f) (k : Comp y.l m g)
    (s : ¬W.Bundle m.src → x.top = y.top ∧ (Sheet.Arr.comp f x.p) = (Sheet.Arr.comp g y.p)) :
    x = y ∧ f = g := by
  have hf := h.on
  have hg := k.on
  obtain ⟨e,q⟩ := compare (x := x) (y := y) (h.trans k.inv) (by
    intro nb
    obtain ⟨u,v⟩ := s (h.bundle.not.mp nb)
    exact ⟨u, by (focus (rewrite [comp_assoc, v, ← comp_assoc, k.iso.inv_comp, id_comp]; rotate_left; exact Eq.trans (tgt_p y) (Eq.symm (on_iff.mp hg).left); try with_reducible rfl))⟩)
  refine ⟨e, ?_⟩
  calc
    f = (Sheet.Arr.comp g ((Sheet.Arr.comp g.inv f))) := by (focus (rewrite [← comp_assoc, k.iso.comp_inv, id_comp]; rotate_left; exact Eq.trans (on_iff.mp hf).right (Eq.symm (on_iff.mp hg).right); try with_reducible rfl))
    _ = g := by (focus (rewrite [q, e, comp_id]; rotate_left; exact (on_iff.mp hg).left; try with_reducible rfl))
end Label
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.SF
end
end
end

-- C03.Strict.Draft.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.SF
open Sheet Sheet.Ob Sheet.Arr

structure Draft (W : Coh) (D : Sheet) [D.Tensor] where
  J : D.Map W.C
  [J_total : J.Total]
  [J_pp : J.PP]
  [J_sym : J.Sym]
  [J_equiv : J.IsEquiv]
  eta : D.Map W.G
  [eta_total : eta.Total]
  [eta_pp : eta.PP]
  [eta_sym : eta.Sym]
  [eta_add : eta.StrictAdd]
  [eta_mul : eta.StrictMul]
  bridge : (W.η.comp J).Trans eta
  bridge_iso : bridge.IsIso
  roof : D.Ob → D.Arr
  roof_tgt (A) : (roof A).tgt = A
  roof_src (A) : W.Bundle (J.ob (roof A).src)
  roof_epi (A) : (roof A).Epi
  roof_id {A} : W.Bundle (J.ob A) → roof A = A.id
  rename {p : D.Arr} {i : W.G.Arr} :
    p.Epi → W.Bundle (J.ob p.src) → i.Iso → i.src = eta.ob p.tgt →
    ∃ f : D.Arr, f.src = p.tgt ∧ f.Iso ∧ eta.arr f = i ∧
      (¬ W.Bundle (J.ob p.tgt) → (Sheet.Arr.comp f p) = roof f.tgt)
  compare {f : D.Arr} :
    f.Iso → eta.arr f = (eta.ob f.src).id →
    (¬ W.Bundle (J.ob f.src) → (Sheet.Arr.comp f (roof f.src)) = roof f.tgt) →
    f = f.src.id
  roof_mul {A B} :
    ¬ W.Bundle (J.ob (A * B)) → roof (A * B) = roof A * roof B
  roof_plus (A B) : roof ((Sheet.HasPlus.plus A B)) = (Sheet.HasPlus.plus (roof A) (roof B))
namespace Draft
instance instJ_totalPort {W : Coh} {D : Sheet} [D.Tensor] (z : Draft W D) : z.J.Total := z.J_total
instance instJ_ppPort {W : Coh} {D : Sheet} [D.Tensor] (z : Draft W D) : z.J.PP := z.J_pp
instance instJ_symPort {W : Coh} {D : Sheet} [D.Tensor] (z : Draft W D) : z.J.Sym := z.J_sym
instance instJ_equivPort {W : Coh} {D : Sheet} [D.Tensor] (z : Draft W D) : z.J.IsEquiv := z.J_equiv
instance insteta_totalPort {W : Coh} {D : Sheet} [D.Tensor] (z : Draft W D) : z.eta.Total := z.eta_total
instance insteta_ppPort {W : Coh} {D : Sheet} [D.Tensor] (z : Draft W D) : z.eta.PP := z.eta_pp
instance insteta_symPort {W : Coh} {D : Sheet} [D.Tensor] (z : Draft W D) : z.eta.Sym := z.eta_sym
instance insteta_addPort {W : Coh} {D : Sheet} [D.Tensor] (z : Draft W D) : z.eta.StrictAdd := z.eta_add
instance insteta_mulPort {W : Coh} {D : Sheet} [D.Tensor] (z : Draft W D) : z.eta.StrictMul := z.eta_mul
variable {W : Coh} {D : Sheet} [D.Tensor] (R : Draft W D)

def Good (X : D.Ob) : Prop := W.Bundle (R.J.ob X)

theorem roof_good (X : D.Ob) : R.Good (R.roof X).src := R.roof_src X
variable {X Y : D.Ob} [Std W]

theorem sub_good {f : D.Arr} (t : (Sheet.Arr.On f X Y)) (m : f.Mono) :
    R.Good Y → R.Good X :=
  Std.sub (f := R.J.arr f) (by exact on_iff.mpr ⟨Eq.trans (R.J.src_arr f) (congrArg (fun x => R.J.5 x) (on_iff.mp t).left), Eq.trans (R.J.tgt_arr f) (congrArg (fun x => R.J.5 x) (on_iff.mp t).right)⟩) (by exact Map.mono_arr R.J m (Map.dom_all R.J f.src) (Map.dom_all R.J f.tgt))

theorem good_iso {f : D.Arr} (t : (Sheet.Arr.On f X Y)) (i : f.Iso) :
    R.Good X ↔ R.Good Y :=
  bundle_iso (f := R.J.arr f) (by exact on_iff.mpr ⟨Eq.trans (R.J.src_arr f) (congrArg (fun x => R.J.5 x) (on_iff.mp t).left), Eq.trans (R.J.tgt_arr f) (congrArg (fun x => R.J.5 x) (on_iff.mp t).right)⟩) (by exact Map.iso_arr R.J i (Map.dom_all R.J f.src))

theorem good_mul (x : R.Good X) (y : R.Good Y) : R.Good (X * Y) :=
  (bundle_iso (R.J.splits.split_on X Y) (R.J.splits.split_iso X Y (by exact Map.dom_all R.J X) (by exact Map.dom_all R.J Y))).mpr
    (Bundle.mul x y)

include R in
theorem eq_zero (h : X.full = ⊥) : X = 0 := by
  have i : (X.zero 0).Iso := ⟨by simp [Mono,h], by simp [Epi]⟩
  have b : R.Good X := Std.of_zero (by (focus (rewrite [← Map.cut_full, h, Map.cut_bot]; rotate_left; exact Map.dom_all R.J X; try with_reducible rfl)))
  have z : R.eta.ob X = 0 := StrictZero.eq_zero _ (by (focus (rewrite [← Map.cut_full, h, Map.cut_bot]; rotate_left; exact Map.dom_all R.eta X; try with_reducible rfl)))
  have j : R.eta.arr (X.zero 0) = (R.eta.ob (X.zero 0).src).id := by
    (focus (rewrite [Map.arr_zero,Map.ob_zero,src_zero,z]; rotate_left; exact Map.dom_all R.eta X; exact R.eta.dom_zero; try with_reducible rfl))
    refine Arr.ext rfl rfl (fun x => ?_)
    symm
    simpa using (0 : W.G.Ob).id_mem x
  simpa using congrArg Arr.tgt (R.compare i j (fun nb => (nb b).elim)).symm

omit [Std W] in
theorem rename_iso {X : D.Ob} {i : W.G.Arr}
    (s : i.src = R.eta.ob X) (hi : i.Iso) :
    ∃ f : D.Arr, f.src = X ∧ f.Iso ∧ R.eta.arr f = i := by
  obtain ⟨f,t,g,h,_⟩ := R.rename (R.roof_epi X) (R.roof_src X) hi (by exact Eq.trans s (Eq.symm (congrArg (fun x => R.eta.5 x) (R.roof_tgt X))))
  exact ⟨f,t.trans (R.roof_tgt _),g,h⟩

theorem good_unique {f g : D.Arr}
    (s : f.src = g.src) (i : f.Iso) (j : g.Iso)
    (h : R.eta.arr f = R.eta.arr g) (b : R.Good f.src) :
    f = g := by
  have k : R.eta.arr ((Sheet.Arr.comp g f.inv)) = (R.eta.ob ((Sheet.Arr.comp g f.inv)).src).id := by
    (focus (rewrite [Map.arr_comp, Map.arr_inv, ← h, Iso.comp_inv, src_comp, src_inv, Map.tgt_arr]; rotate_left; exact Map.iso_arr R.eta i (Map.dom_all R.eta f.src); exact i; exact Map.dom_all R.eta f.src; exact Eq.trans (tgt_inv f) s; exact Map.dom_all R.eta f.inv.src; exact Map.dom_all R.eta f.inv.tgt; exact Map.dom_all R.eta g.tgt; try with_reducible rfl))
  have b' : R.Good ((Sheet.Arr.comp g f.inv)).src := by
    rw [src_comp, src_inv]
    exact (R.good_iso (by exact on_iff.mpr ⟨Eq.refl f.src, Eq.refl f.tgt⟩) i).mp b
  have e := R.compare (by exact Iso.comp j (Iso.inv i) (Eq.trans (tgt_inv f) s)) k (fun nb => (nb b').elim)
  calc
    f = (Sheet.Arr.comp (((Sheet.Arr.comp g f.inv))) f) := by (focus (rewrite [e, id_comp]; rotate_left; exact Eq.symm (Eq.trans (src_comp g f.inv) (src_inv f)); try with_reducible rfl))
    _ = g := by (focus (rewrite [comp_assoc, i.inv_comp, comp_id]; rotate_left; exact Eq.symm s; try with_reducible rfl))
end Draft
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.SF
end
end
end

-- Cat.SubTransfer.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Ob
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
open Arr Ob
variable {C D : Sheet} (F : C.Map D)

structure SubData where
  sub : C.Ob → D.Cut → C.Ob
  incl : C.Ob → D.Cut → D.Arr
  on_incl {X U} : U ≤ (F.ob X).full → (Sheet.Arr.On (incl X U) (F.ob (sub X U)) (F.ob X))
  mono_incl {X U} : U ≤ (F.ob X).full → (incl X U).Mono
  im_incl {X U} : U ≤ (F.ob X).full → (incl X U).im = U

structure QuotData where
  quot : C.Ob → D.Cut → C.Ob
  proj : C.Ob → D.Cut → D.Arr
  on_proj {X U} : U ≤ (F.ob X).full → (Sheet.Arr.On (proj X U) (F.ob X) (F.ob (quot X U)))
  epi_proj {X U} : U ≤ (F.ob X).full → (proj X U).Epi
  ker_proj {X U} : U ≤ (F.ob X).full → (proj X U).ker = U

def SubData.ofStrict [D.Reg] (s : C.Ob → D.Cut → C.Ob)
    (h : ∀ X U, U ≤ (F.ob X).full → F.ob (s X U) = (F.ob X).sub U) :
    F.SubData where
  sub := s
  incl X U := (F.ob X).incl U
  on_incl hu := (h _ _ hu).symm ▸ incl_on ..
  mono_incl _ := Ob.mono_incl ..
  im_incl hu := Ob.im_incl hu

def QuotData.ofStrict [D.Coker] (q : C.Ob → D.Cut → C.Ob)
    (h : ∀ X U, U ≤ (F.ob X).full → F.ob (q X U) = (F.ob X).quot U) :
    F.QuotData where
  quot := q
  proj X U := (F.ob X).proj U
  on_proj hu := (h _ _ hu).symm ▸ proj_on ..
  epi_proj _ := Ob.epi_proj ..
  ker_proj hu := Ob.ker_proj hu

theorem exists_normal_subData [D.Reg] [F.EssSurj] :
    ∃ d : F.SubData, ∀ X, d.sub X (F.ob X).full = X ∧
      d.incl X (F.ob X).full = (F.ob X).id := by
  have h (X : C.Ob) (U : D.Cut) : ∃ Y i,
      (U ≤ (F.ob X).full →
        ((Sheet.Arr.On i (F.ob Y) (F.ob X))) ∧ i.Mono ∧ i.im = U) ∧
      (U = (F.ob X).full → Y = X ∧ i = (F.ob X).id) := by
    by_cases e : U = (F.ob X).full
    · subst U
      exact ⟨X, (F.ob X).id, fun _ => ⟨by exact on_iff.mpr ⟨src_id (F.ob X), tgt_id (F.ob X)⟩, by exact Iso.mono (iso_id (F.ob X)), im_id _⟩, fun _ => ⟨rfl,rfl⟩⟩
    obtain ⟨l,hl⟩ := EssSurj.ess_surj (F := F) ((F.ob X).sub U)
    have hi := l.iso_on
    have hh := l.isIso
    refine ⟨l.src, (Sheet.Arr.comp ((F.ob X).incl U) l.iso), fun hu => ⟨by exact on_iff.mpr ⟨Eq.trans (src_comp ((F.ob X).incl U) l.iso) (Link.src_iso l), Eq.trans (tgt_comp ((F.ob X).incl U) l.iso) (tgt_incl (F.ob X) U)⟩, by exact Mono.comp (mono_incl (F.ob X) U) (Iso.mono hh) (Eq.trans (Eq.trans (Link.tgt_iso l) hl) (Eq.symm (src_incl (F.ob X) U))),
      (hh.epi.im_comp (by exact Eq.trans (Eq.trans (Link.tgt_iso l) hl) (Eq.symm (src_incl (F.ob X) U)))).trans (im_incl hu)⟩, fun e' => (e e').elim⟩
  choose s i h using h
  exact ⟨⟨s,i, fun hu => ((h _ _).1 hu).1, fun hu => ((h _ _).1 hu).2.1,
    fun hu => ((h _ _).1 hu).2.2⟩, fun X => (h X _).2 rfl⟩

theorem exists_normal_quotData [D.Coker] [F.EssSurj] :
    ∃ d : F.QuotData, ∀ X, d.quot X ⊥ = X ∧ d.proj X ⊥ = (F.ob X).id := by
  have h (X : C.Ob) (U : D.Cut) : ∃ Y i,
      (U ≤ (F.ob X).full →
        ((Sheet.Arr.On i (F.ob X) (F.ob Y))) ∧ i.Epi ∧ i.ker = U) ∧
      (U = ⊥ → Y = X ∧ i = (F.ob X).id) := by
    by_cases e : U = ⊥
    · subst U
      exact ⟨X, (F.ob X).id, fun _ => ⟨by exact on_iff.mpr ⟨src_id (F.ob X), tgt_id (F.ob X)⟩, by exact Iso.epi (iso_id (F.ob X)), ker_id _⟩, fun _ => ⟨rfl,rfl⟩⟩
    obtain ⟨l,hl⟩ := EssSurj.ess_surj (F := F) ((F.ob X).quot U)
    have hi := l.iso_on
    have hh := l.isIso
    refine ⟨l.src, (Sheet.Arr.comp l.iso.inv ((F.ob X).proj U)), fun hu => ⟨by exact on_iff.mpr ⟨Eq.trans (src_comp l.iso.inv ((F.ob X).proj U)) (src_proj (F.ob X) U), Eq.trans (tgt_comp l.iso.inv ((F.ob X).proj U)) (Eq.trans (tgt_inv l.iso) (Link.src_iso l))⟩, by exact Epi.comp (Iso.epi (Iso.inv hh)) (epi_proj (F.ob X) U) (Eq.trans (tgt_proj (F.ob X) U) (Eq.symm (Eq.trans (src_inv l.iso) (Eq.trans (Link.tgt_iso l) hl)))),
      (hh.inv.mono.ker_comp (by exact Eq.trans (tgt_proj (F.ob X) U) (Eq.symm (Eq.trans (src_inv l.iso) (Eq.trans (Link.tgt_iso l) hl))))).trans (ker_proj hu)⟩, fun e' => (e e').elim⟩
  choose s i h using h
  exact ⟨⟨s,i, fun hu => ((h _ _).1 hu).1, fun hu => ((h _ _).1 hu).2.1,
    fun hu => ((h _ _).1 hu).2.2⟩, fun X => (h X _).2 rfl⟩
section Aux
variable [F.PP] [F.Total]

private theorem leFull {X : C.Ob} {U : C.Cut} (hu : U ≤ X.full) :
    F.cut U ≤ (F.ob X).full := by
  change PP.cut (F := F) U ≤ _
  rw [← PP.full X (F.dom_all _), ← sup_eq_right, ← PP.sup, sup_of_le_right hu]

private theorem injCut [F.Reflects] {X : C.Ob} {U V : C.Cut}
    (hu : U ≤ X.full) (hv : V ≤ X.full) (e : F.cut U = F.cut V) : U = V :=
  le_antisymm (Reflects.le_of (F.dom_all _) hu hv e.le)
    (Reflects.le_of (F.dom_all _) hv hu e.ge)

private theorem imCut (f : C.Arr) : F.cut f.im = (F.arr f).im := by
  unfold cut Arr.im
  rw [PP.map f _ (F.dom_all _) (F.dom_all _) le_rfl, PP.full _ (F.dom_all _), F.src_arr]

private theorem kerCut (f : C.Arr) : F.cut f.ker = (F.arr f).ker := by
  unfold cut Arr.ker
  rw [PP.comap f _ (F.dom_all _) (F.dom_all _) bot_le, PP.bot]
end Aux
variable {F} [F.PP] [F.Total] [F.Reflects] [F.Full]
namespace SubData
variable (d : F.SubData)

theorem exists_incl {X : C.Ob} {U : C.Cut} (hu : U ≤ X.full) :
    ∃ f : C.Arr, ((Sheet.Arr.On f (d.sub X (F.cut U)) X)) ∧ F.arr f = d.incl X (F.cut U) ∧
      f.Mono ∧ f.im = U := by
  have hv := leFull F hu
  obtain ⟨f,hf,e⟩ := Full.surj _ _ (F.dom_all _) (F.dom_all _) _ (d.on_incl hv)
  refine ⟨f,hf,e,injCut F (f.ker_le_full) bot_le ?_,injCut F (by exact le_trans (im_le_full f) (Eq.mpr (congrArg (fun x => x.full ≤ X.full) (on_iff.mp hf).right) (le_refl X.full))) hu ?_⟩
  · rw [kerCut, e, (d.mono_incl hv).ker]
    exact PP.bot.symm
  · rw [imCut, e, d.im_incl hv]

abbrev reg : C.Reg where
  incl _ _ hu := (d.exists_incl hu).choose
  incl_tgt _ _ hu := (d.exists_incl hu).choose_spec.1.tgt
  incl_mono _ _ hu := (d.exists_incl hu).choose_spec.2.2.1
  incl_im _ _ hu := (d.exists_incl hu).choose_spec.2.2.2

theorem sub_eq {X : C.Ob} {U : C.Cut} (hu : U ≤ X.full) :
    letI := d.reg; X.sub U = d.sub X (F.cut U) :=
  ((d.exists_incl inf_le_right).choose_spec.1.src).trans
    (congrArg (fun W => d.sub X (F.cut W)) (inf_of_le_left hu))

theorem incl_eq {X : C.Ob} {U : C.Cut} (hu : U ≤ X.full) :
    letI := d.reg; F.arr (X.incl U) = d.incl X (F.cut U) :=
  ((d.exists_incl inf_le_right).choose_spec.2.1).trans
    (congrArg (fun W => d.incl X (F.cut W)) (inf_of_le_left hu))

theorem strictSub [D.Reg]
    (h : ∀ X V, V ≤ (F.ob X).full → d.incl X V = (F.ob X).incl V) :
    letI := d.reg; F.StrictSub := by
  let := d.reg
  exact ⟨fun _ _ _ _ hu => (d.incl_eq hu).trans (h _ _ (leFull F hu))⟩

theorem incl_full [F.Faithful] (X : C.Ob)
    (h : d.sub X (F.ob X).full = X) (g : d.incl X (F.ob X).full = (F.ob X).id) :
    letI := d.reg; X.incl X.full = X.id := by
  let := d.reg
  have he : F.cut X.full = (F.ob X).full := PP.full _ (F.dom_all _)
  have s : X.sub X.full = X := by rw [d.sub_eq le_rfl, he, h]
  exact Faithful.inj (by exact par_iff.mpr ⟨Eq.trans (Eq.trans (src_incl X X.full) s) (Eq.symm (src_id X)), Eq.trans (tgt_incl X X.full) (Eq.symm (tgt_id X))⟩) (F.dom_all _) (F.dom_all _)
    (by rw [d.incl_eq le_rfl, he, g, F.arr_id (F.dom_all _)])
end SubData
namespace QuotData
variable (d : F.QuotData)

theorem exists_proj {X : C.Ob} {U : C.Cut} (hu : U ≤ X.full) :
    ∃ f : C.Arr, ((Sheet.Arr.On f X (d.quot X (F.cut U)))) ∧ F.arr f = d.proj X (F.cut U) ∧
      f.Epi ∧ f.ker = U := by
  have hv := leFull F hu
  obtain ⟨f,hf,e⟩ := Full.surj _ _ (F.dom_all _) (F.dom_all _) _ (d.on_proj hv)
  refine ⟨f,hf,e,injCut F (f.im_le_full) le_rfl ?_,injCut F (by exact le_trans (ker_le_full f) (Eq.mpr (congrArg (fun x => x.full ≤ X.full) (on_iff.mp hf).left) (le_refl X.full))) hu ?_⟩
  · have epi : (F.arr f).Epi := e.symm ▸ d.epi_proj hv
    rw [imCut, epi.im, F.tgt_arr]
    exact (PP.full _ (F.dom_all _)).symm
  · rw [kerCut, e, d.ker_proj hv]

abbrev coker : C.Coker where
  proj _ _ hu := (d.exists_proj hu).choose
  proj_src _ _ hu := (d.exists_proj hu).choose_spec.1.src
  proj_epi _ _ hu := (d.exists_proj hu).choose_spec.2.2.1
  proj_ker _ _ hu := (d.exists_proj hu).choose_spec.2.2.2

theorem quot_eq {X : C.Ob} {U : C.Cut} (hu : U ≤ X.full) :
    letI := d.coker; X.quot U = d.quot X (F.cut U) :=
  ((d.exists_proj inf_le_right).choose_spec.1.tgt).trans
    (congrArg (fun W => d.quot X (F.cut W)) (inf_of_le_left hu))

theorem proj_eq {X : C.Ob} {U : C.Cut} (hu : U ≤ X.full) :
    letI := d.coker; F.arr (X.proj U) = d.proj X (F.cut U) :=
  ((d.exists_proj inf_le_right).choose_spec.2.1).trans
    (congrArg (fun W => d.proj X (F.cut W)) (inf_of_le_left hu))

theorem strictQuot [D.Coker]
    (h : ∀ X V, V ≤ (F.ob X).full → d.proj X V = (F.ob X).proj V) :
    letI := d.coker; F.StrictQuot := by
  let := d.coker
  exact ⟨fun _ _ _ _ hu => (d.proj_eq hu).trans (h _ _ (leFull F hu))⟩

theorem proj_bot [F.Faithful] (X : C.Ob)
    (h : d.quot X ⊥ = X) (g : d.proj X ⊥ = (F.ob X).id) :
    letI := d.coker; X.proj ⊥ = X.id := by
  let := d.coker
  have he : F.cut ⊥ = ⊥ := PP.bot
  have s : X.quot ⊥ = X := by rw [d.quot_eq bot_le, he, h]
  exact Faithful.inj (by exact par_iff.mpr ⟨Eq.trans (src_proj X ⊥) (Eq.symm (src_id X)), Eq.trans (Eq.trans (tgt_proj X ⊥) s) (Eq.symm (tgt_id X))⟩) (F.dom_all _) (F.dom_all _)
    (by rw [d.proj_eq bot_le, he, g, F.arr_id (F.dom_all _)])
end QuotData
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
end
end
end
