import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC14C15
import Conjectures.Bsd.ClosureP03TowerExistence.TowerAlgebra
import Conjectures.Bsd.ClosureRadcomJoinVocabW28Reserve

/- SPDX-License-Identifier: Apache-2.0
   openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
   Stage 3 compact reserve. -/

section
/- SPDX-License-Identifier: Apache-2.0
   Port of the merged `Conjectures.Bsd.ClosureMixEnergyService` (openai/math
   commit 25d68c071b4859f800ddbe07a3d51f37830104d2, `Mix/Energy*.lean`) from the
   `RadcomC14C15A` world onto the `MegaC14C15` world. -/

/-!
# Energy port, part 0: vocabulary

The merged energy proof lives over `SeedC06.Tower`, `SeedC03.HMat` and the
`SeedC10C13` frames. The `MegaC14C15` mixed systems used by `S3V_64` live over
`SeedEcTower.Tower`, `SeedEcTower.HMat` and `MegaC14C15.Mix.Frame`, with the
lane axes `Mix.mu`. This file restates the few objects the proof uses, in a
form that is definitionally the Mega one.
-/

noncomputable section

namespace Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort

open Conjectures.Bsd.SeedC03 (Coh Sheet)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15 Conjectures.Bsd.MegaC14C15.Mix

variable {a : ℕ}

/-- Incidence matrix of a frame, as `Frame.incidence`. -/
def frameIncidence (b : Frame a) : QMat ℕ (Fin a × Fin 4) :=
  ∑ l ∈ b.slots, ∑ j : Fin 4, QMat.single (mu l j) (l.1, j) 1

/-- Gram matrix of a frame, as `Frame.gram`. -/
def frameGram (b : Frame a) : HMat ℕ := (frameIncidence b).cov

/-- Energy of a frame, as `Frame.energy`. -/
def frameEnergy (b : Frame a) (Q : HMat ℕ) : ℝ :=
  hmatInner (hmatElimOn Q b.mark) (frameGram b)

theorem frameGram_eq (b : Frame a) : frameGram b = b.gram := rfl

theorem frameEnergy_eq (b : Frame a) (Q : HMat ℕ) : frameEnergy b Q = b.energy Q := rfl

/-- The unsigned determinant of the Mega layer is the tower determinant. -/
theorem hmatDet_eq {ι : Type} [Finite ι] (A : HMat ι) : hmatDet A = A.det := rfl

theorem hmat_mat_adj {ι : Type} (A : HMat ι) : A.mat.adj = A.mat := A.adj_mat

/-- Width-order small-step decomposition (`Pencil/Core.lean`), over `SeedEcTower.HMat`. -/
structure PenStepsE : Prop where
  walk {S : Finset ℕ} {a b : HMat ℕ} (ha : a.Width S) (hb : b.Width S)
      (h : a ≤ b) {q : ℚ} (hq : 0 < q) {P : HMat ℕ → Prop} (base : P a)
      (step : ∀ u d : HMat ℕ, u.Width S → d.On S → d.Step →
        d ≤ q • HMat.diagId S → a ≤ u → u + d ≤ b → P u → P (u + d)) : P b
  bound {S : Finset ℕ} {a : HMat ℕ} (ha : a.On S) :
    ∃ q : ℚ, 0 < q ∧ a ≤ q • HMat.diagId S

section energy

variable {T : Tower} {W : Coh} (M : Mix T W a)

/-- `Mix.MarkerEnergy`, with `HMat.det`. -/
structure MarkerEnergyD : Prop where
  rank {b Q} : Frame.OK b Q → b.slots = ∅ → W.r (M.obj b Q) = (Q.restr b.mark).det
  neutral {b Q} : Frame.OK b Q → b.slots = ∅ → W.Neutral (M.obj b Q)

/-- `Mix.AuxEnergy`, with `frameGram`. -/
structure AuxEnergyD : Prop where
  rank {b Q} : Frame.OK b Q → b.mark = ∅ → W.r (M.obj b Q) = 1
  semi {b Q} : Frame.OK b Q → b.mark = ∅ → W.Semi (M.obj b Q) (hmatInner Q (frameGram b))

/-- `Mix.Energy`, with `HMat.det` and `frameEnergy`. -/
structure EnergyD : Prop where
  rank {b Q} : Frame.OK b Q → W.r (M.obj b Q) = (Q.restr b.mark).det
  semi {b Q} : Frame.OK b Q → W.Semi (M.obj b Q) (frameEnergy b Q)

variable {M}

theorem MarkerEnergyD.of (h : Mix.MarkerEnergy M) : MarkerEnergyD M :=
  ⟨fun hb hs => (h.rank hb hs).trans (hmatDet_eq _), fun hb hs => h.neutral hb hs⟩

theorem AuxEnergyD.of (h : Mix.AuxEnergy M) : AuxEnergyD M :=
  ⟨fun hb hs => h.rank hb hs, fun hb hs => h.semi hb hs⟩

theorem EnergyD.to (h : EnergyD M) : Mix.Energy M :=
  ⟨fun hb => (h.rank hb).trans (hmatDet_eq _).symm, fun hb => h.semi hb⟩

end energy

/-! ## Frame lemmas (`SeedC10C13.Mix.Frame`, for `MegaC14C15.Mix.Frame`) -/

namespace Frame

variable {b c : Mix.Frame a}

theorem ext {b c : Mix.Frame a} (hm : b.mark = c.mark) (hs : b.slots = c.slots) : b = c := by
  cases b
  cases c
  cases hm
  cases hs
  rfl

@[simp] theorem mark_mk (I : Finset ℕ) (s : Finset (Lane a)) :
    (Mix.Frame.mk I s).mark = I := rfl
@[simp] theorem slots_mk (I : Finset ℕ) (s : Finset (Lane a)) :
    (Mix.Frame.mk I s).slots = s := rfl
@[simp] theorem mark_sup (b c : Mix.Frame a) : (b ⊔ c).mark = b.mark ∪ c.mark := rfl
@[simp] theorem slots_sup (b c : Mix.Frame a) : (b ⊔ c).slots = b.slots ∪ c.slots := rfl
@[simp] theorem mark_bot : (⊥ : Mix.Frame a).mark = ∅ := rfl
@[simp] theorem slots_bot : (⊥ : Mix.Frame a).slots = ∅ := rfl

@[simp] theorem muSupp_empty : muSupp (a := a) ∅ = ∅ := by simp [muSupp]

@[simp] theorem muSupp_union (s t : Finset (Lane a)) :
    muSupp (s ∪ t) = muSupp s ∪ muSupp t := by
  simp only [muSupp, Finset.union_biUnion]

@[simp] theorem aux_mk (I : Finset ℕ) (s : Finset (Lane a)) :
    (Mix.Frame.mk I s).aux = muSupp s := rfl
@[simp] theorem axes_mk (I : Finset ℕ) (s : Finset (Lane a)) :
    (Mix.Frame.mk I s).axes = I ∪ muSupp s := rfl

@[simp] theorem aux_sup (b c : Mix.Frame a) : (b ⊔ c).aux = b.aux ∪ c.aux :=
  muSupp_union _ _

@[simp] theorem axes_sup (b c : Mix.Frame a) : (b ⊔ c).axes = b.axes ∪ c.axes := by
  simp only [Mix.Frame.axes, mark_sup, aux_sup]
  ext x
  simp only [Finset.mem_union]
  tauto

@[simp] theorem aux_bot : (⊥ : Mix.Frame a).aux = ∅ := muSupp_empty
@[simp] theorem axes_bot : (⊥ : Mix.Frame a).axes = ∅ := by
  simp [Mix.Frame.axes]

theorem mu_mem_muSupp {s : Finset (Lane a)} {l : Lane a} {j : Fin 4} :
    mu l j ∈ muSupp s ↔ l ∈ s := by
  constructor
  · intro h
    simp only [muSupp, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and] at h
    obtain ⟨m, hm, k, hk⟩ := h
    unfold mu at hk
    have hj := j.isLt
    have hk4 := k.isLt
    have hl := l.1.isLt
    have hml := m.1.isLt
    have e : a * m.2 + m.1.val = a * l.2 + l.1.val ∧ k.val = j.val := by omega
    have ha : 0 < a := by omega
    have d1 : (a * m.2 + m.1.val) / a = m.2 := by
      rw [Nat.mul_add_div ha, Nat.div_eq_of_lt hml, add_zero]
    have m1 : (a * m.2 + m.1.val) % a = m.1.val := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hml]
    have d2 : (a * l.2 + l.1.val) / a = l.2 := by
      rw [Nat.mul_add_div ha, Nat.div_eq_of_lt hl, add_zero]
    have m2 : (a * l.2 + l.1.val) % a = l.1.val := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hl]
    rw [e.1] at d1 m1
    have : m = l := Prod.ext (Fin.ext (by rw [← m1, m2])) (by rw [← d1, d2])
    exact this ▸ hm
  · intro h
    simp only [muSupp, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨l, h, j, rfl⟩

@[simp] theorem mu_mem_aux {l : Lane a} {j : Fin 4} : mu l j ∈ b.aux ↔ l ∈ b.slots :=
  mu_mem_muSupp

theorem mark_sub (b : Mix.Frame a) : b.mark ⊆ b.axes := Finset.subset_union_left
theorem aux_sub (b : Mix.Frame a) : b.aux ⊆ b.axes := Finset.subset_union_right

theorem aux_mono (h : c ≤ b) : c.aux ⊆ b.aux := by
  intro x hx
  simp only [Mix.Frame.aux, muSupp, Finset.mem_biUnion] at hx ⊢
  obtain ⟨l, hl, hx⟩ := hx
  exact ⟨l, h.2 hl, hx⟩

theorem axes_mono (h : c ≤ b) : c.axes ⊆ b.axes :=
  Finset.union_subset_union h.1 (aux_mono h)

theorem validMono (h : b.Valid) (hc : c ≤ b) : c.Valid :=
  ⟨fun i hi => h.color_mark i (hc.1 hi), h.disj.mono hc.1 (aux_mono hc)⟩

end Frame

end Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort

/-! ## Projection-style frame API on the Mega frames

The merged proof uses these as projections, so they must live in the
`MegaC14C15.Mix.Frame` namespace. They are restatements of the `SeedC10C13`
frame lemmas of the same names. -/

namespace Conjectures.Bsd.MegaC14C15.Mix.Frame

open Conjectures.Bsd.SeedEcTower

variable {a : ℕ} {b c : Conjectures.Bsd.MegaC14C15.Mix.Frame a} {Q : HMat ℕ}

theorem mark_sub (b : Conjectures.Bsd.MegaC14C15.Mix.Frame a) : b.mark ⊆ b.axes :=
  Finset.subset_union_left

theorem aux_sub (b : Conjectures.Bsd.MegaC14C15.Mix.Frame a) : b.aux ⊆ b.axes :=
  Finset.subset_union_right

theorem Valid.mono (h : b.Valid) (hc : c ≤ b) : c.Valid :=
  Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort.Frame.validMono h hc

theorem OK.dom (h : b.OK Q) : Q ∈ b.dom := by
  refine ⟨h.width, ?_⟩
  rw [sub_zero]
  exact h.pd

theorem OK.on (h : b.OK Q) : Q.On b.axes := h.width.on

theorem OK.allowed (h : b.OK Q) : Q.Allowed := h.width.allowed

end Conjectures.Bsd.MegaC14C15.Mix.Frame

end

/- SPDX-License-Identifier: Apache-2.0
   Port of the merged `Conjectures.Bsd.ClosureMixEnergyService` (openai/math
   commit 25d68c071b4859f800ddbe07a3d51f37830104d2) onto `MegaC14C15`. -/

/-!
# Energy port, part 1: pure frames, block splitting, pencil midpoints, rank walk (`generalRank`)
-/

noncomputable section

namespace Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
section
open Conjectures.Bsd.SeedC03 (Coh Sheet SLaw KB Deg)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15 Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
namespace ExactFrame
variable {a : ℕ} {T : Tower} {W : Coh} {M : Mix T W a}
variable {b : Frame a} {Q : HMat ℕ}
theorem pureMark (h : MarkerEnergyD M) (hk : b.OK Q) (hs : b.slots = ∅) :
    W.r (M.obj b Q) = (Q.restr b.mark).det ∧ W.Semi (M.obj b Q) (frameEnergy b Q) := by
  have zero : frameIncidence b = 0 := by simp [frameIncidence,hs]
  have ez : frameEnergy b Q = 0 := by
    simp [frameEnergy,frameGram,zero,hmatInner]
  rw [ez]
  exact ⟨h.rank hk hs,h.neutral hk hs⟩
theorem emptyElim (R : HMat ℕ) : hmatElimOn R ∅ = R := by
  have ze : QMat.select (Subtype.val : (∅ : Finset ℕ) → ℕ) = 0 := by
    apply QMat.ext
    intro i _
    exact False.elim (Finset.notMem_empty _ i.2)
  apply HMat.ext
  simp [hmatElimOn,hmatSchur,ze]
theorem emptyDet (R : HMat ℕ) : (R.restr ∅).det = 1 := by
  let _ : Subsingleton (QMat (∅ : Finset ℕ) Unit) :=
    ⟨fun _ _ => QMat.ext fun i _ => False.elim (Finset.notMem_empty _ i.2)⟩
  have h : QMat.colMap (R.restr ∅).mat = LinearMap.id := by
    exact LinearMap.ext fun _ => Subsingleton.elim _ _
  rw [HMat.det,QMat.gdet,h,LinearMap.det_id]
  simp
theorem pureAux (h : AuxEnergyD M) (hk : b.OK Q) (hs : b.mark = ∅) :
    W.r (M.obj b Q) = (Q.restr b.mark).det ∧ W.Semi (M.obj b Q) (frameEnergy b Q) := by
  unfold frameEnergy
  rw [hs,emptyElim,emptyDet]
  exact ⟨h.rank hk hs,h.semi hk hs⟩
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 (Coh Sheet SLaw KB Deg)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15 Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
namespace ExactFrame
variable {a : ℕ} {T : Tower} {W : Coh} {M : Mix T W a}
variable {b c : Frame a} {Q R : HMat ℕ}
theorem prodRank [W.Strict] (A B : W.C.Ob) :
    W.r (A * B) = W.r A * W.r B := by
  have s : Sheet.Arr.On (W.η.split A B) (W.η.ob (A * B)) (W.η.ob A * W.η.ob B) :=
    W.η.splits.split_on A B
  rw [Sheet.Map.StrictMul.split_id (F := W.η) A B (Sheet.Map.Total.all _) (Sheet.Map.Total.all _)] at s
  unfold Coh.r
  rw [show W.η.ob (A * B) = W.η.ob A * W.η.ob B from s.src.symm]
  unfold Sheet.Ob.rk
  rw [Sheet.Rectangle.full_mul]
  exact Sheet.ProductLength.len_mul (le_refl _) (le_refl _)
theorem splitData [W.Strict] [M.Laws] (hm : MarkerEnergyD M) (ha : AuxEnergyD M)
    (hc : Frame.Apart b c) (hb : b.OK Q) (hk : c.OK R) (hs : b.slots = ∅) (he : c.mark = ∅) :
    let X := M.obj (b ⊔ c) (Q+R)
    W.Bundle X ∧ W.r X = (Q.restr b.mark).det ∧ W.d X = hmatInner R (frameGram c) * W.r X := by
  have m := (hm.neutral hb hs).semi
  have u := ha.semi hk he
  have hm0 : W.d (M.obj b Q) = 0 := by simpa using m.eq
  have hu : W.d (M.obj c R) = hmatInner R (frameGram c) := by
    rw [u.eq,ha.rank hk he,mul_one]
  dsimp only
  rw [Mix.Laws.obj_add hc hb hk,prodRank,ha.rank hk he,mul_one]
  refine ⟨W.over.mul m.bundle u.bundle,hm.rank hb hs,?_⟩
  have d : W.d (M.obj b Q * M.obj c R) = W.r (M.obj b Q) * W.d (M.obj c R) +
      W.d (M.obj b Q) * W.r (M.obj c R) := W.over.d_mul m.bundle _
  rw [d,hm0,hu,zero_mul,add_zero,mul_comm]
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 (Coh Sheet SLaw KB Deg)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15 Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
open Finset
namespace ExactFrame
variable {a : ℕ} {b c : Frame a} {Q R : HMat ℕ}
theorem off {ι κ : Type} {U V : Finset ℕ} {A : QMat ι ℕ} {B : QMat ℕ κ}
    (h : Disjoint U V) (ha : A.Cols U) (hb : B.Rows V) : A * B = 0 := by
  apply QMat.ext
  intro i j
  rw [QMat.mul_apply_of_cols ha,QMat.zero_apply]
  exact sum_eq_zero fun k hk => by rw [hb.eq_zero (disjoint_left.mp h hk) j,mul_zero]
theorem picker (b : Frame a) :
    (QMat.select (Subtype.val : b.mark → ℕ)).Cols b.axes := by
  intro i j h
  by_cases e : i.val = j
  · exact mem_union_left _ (e ▸ i.property)
  exact (h (by simp [QMat.select_apply,e])).elim
theorem sumRows {ι κ : Type} {u : Finset ℕ} {t : Finset κ} {f : κ → QMat ℕ ι}
    (h : ∀ k ∈ t, (f k).Rows u) : (∑ k ∈ t, f k).Rows u := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact fun _ _ a => (a rfl).elim
  | @insert i t hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))
theorem incRows (b : Frame a) : (frameIncidence b).Rows b.axes := by
  apply sumRows
  intro l hl
  apply sumRows
  intro j _ i y h
  by_cases he : i = mu l j
  · subst i
    exact mem_union_right _ (EnergyPort.Frame.mu_mem_aux.mpr hl)
  exact (h (by simp [QMat.single_apply,he])).elim
theorem restrictAdd (s : Finset ℕ) (hz : QMat.select (Subtype.val : s → ℕ) * R.mat = 0) :
    (Q+R).restr s = Q.restr s := by
  apply HMat.ext
  simp only [HMat.restr,HMat.mat_select,HMat.mat_add,QMat.mul_add,hz,add_zero]
theorem blockInner (s : Finset ℕ) (F : HMat ℕ)
    (hz : QMat.select (Subtype.val : s → ℕ) * R.mat = 0)
    (hg : Q.mat * F.mat = 0) :
    hmatInner (hmatElimOn (Q+R) s) F = hmatInner R F := by
  unfold hmatInner hmatElimOn hmatSchur
  rw [HMat.mat_sub,HMat.mat_pull,HMat.mat_add,QMat.mul_add,hz,add_zero,
      QMat.sub_mul,QMat.add_mul,hg,zero_add,QMat.mul_assoc _ (_ * Q.mat) _,
      QMat.mul_assoc _ Q.mat _,hg,QMat.mul_zero,QMat.mul_zero,sub_zero]
theorem block (hc : Frame.Apart b c) (hb : b.OK Q) (hk : c.OK R)
    (hs : b.slots = ∅) (he : c.mark = ∅) :
    ((Q+R).restr (b ⊔ c).mark).det = (Q.restr b.mark).det ∧
    frameEnergy (b ⊔ c) (Q+R) = hmatInner R (frameGram c) := by
  have hz := off hc.disj (picker b) hk.width.on.1
  have hg : Q.mat * (frameGram c).mat = 0 := off hc.disj hb.width.on.2 ((incRows c).mul _)
  have gm : frameGram (b ⊔ c) = frameGram c := by
    simp [frameGram,frameIncidence,hs]
  have mm : (b ⊔ c).mark = b.mark := by simp [he]
  constructor
  · rw [mm,restrictAdd (Q := Q) b.mark hz]
  · unfold frameEnergy
    rw [mm,gm]
    exact blockInner b.mark _ hz hg
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 (Coh Sheet SLaw KB Deg)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15 Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace ExactFrame
variable {a : ℕ} {T : Tower} {W : Coh} {M : Mix T W a}
variable {b c : Frame a} {Q R : HMat ℕ}
theorem split [W.Strict] [M.Laws] (hm : MarkerEnergyD M) (ha : AuxEnergyD M)
    (hc : Frame.Apart b c) (hb : b.OK Q) (hk : c.OK R) (hs : b.slots = ∅) (he : c.mark = ∅) :
    let X := M.obj (b ⊔ c) (Q+R)
    W.r X = ((Q+R).restr (b ⊔ c).mark).det ∧
    W.d X = frameEnergy (b ⊔ c) (Q+R) * W.r X ∧
    (W.Semi X (frameEnergy (b ⊔ c) (Q+R)) ↔ ∀ U, W.Reg X U → W.deg X U ≤ frameEnergy (b ⊔ c) (Q+R) * len U) := by
  intro X
  obtain ⟨bundle,rank,deg⟩ := splitData hm ha hc hb hk hs he
  obtain ⟨det,e⟩ := block hc hb hk hs he
  rw [det,e]
  exact ⟨rank,deg,fun h _ hU=>h.le hU,fun h => ⟨bundle,deg,fun {U} => h U⟩⟩
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 (Coh Sheet SLaw KB Deg)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15 Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
namespace ExactFrame
variable {a : ℕ} {T : Tower} {W : Coh} {M : Mix T W a}
variable {b : Frame a} {u d : HMat ℕ}
theorem penExact [T.Laws] [W.Strict] (M : Mix T W a) [M.Laws]
    (hb : b.OK u) (hd : d.On b.axes) (hs : d.Step) :
    ∃ s t, Sheet.ShortExact ((M.pen b).col u d s t) ((M.pen b).row u d s t) := by
  obtain ⟨s,t,h⟩ := T.exists_pencil hs
  have hu : u ∈ (M.pen b).dom := by rw [Mix.Laws.dom hb.valid]; exact hb.dom
  have hv : d.On (M.pen b).supp := by rw [Mix.Laws.supp hb.valid]; exact hd
  have hl := Mix.Laws.ex (M := M) hb.valid
  have hx := hl.lexAt hu hv hs h
  exact ⟨s,t,hx.exact,hx.mono,hl.epi hu hv hs h⟩
theorem chargeSum {C : Sheet} (q : C.Charge) {f g : C.Arr} (h : Sheet.ShortExact f g) :
    q.obj f.tgt = q.obj f.src + q.obj g.tgt := by
  have hf := q.map f (le_refl _)
  have hg := q.map g (le_refl _)
  have hk : g.ker ≤ g.src.full := fun _ hx => hx.1
  change q f.im + q (f.src.full ⊓ f.ker) = _ at hf
  change q g.im + q (g.src.full ⊓ g.ker) = _ at hg
  rw [h.mono,inf_bot_eq,q.zero,add_zero,h.eq] at hf
  rw [h.epi,inf_eq_right.mpr hk,hf] at hg
  rw [Sheet.Charge.obj,h.mid,←hg,add_comm]
  rfl
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 (Coh Sheet SLaw KB Deg)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15 Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
namespace ExactFrame
theorem plusSEQ {C : Sheet} (X Y : C.Ob) : Sheet.ShortExact (X.inl Y) (X.snd Y) := by
  refine ⟨⟨rfl, le_antisymm ?_ ?_⟩, le_antisymm ?_ bot_le, le_antisymm ?_ ?_⟩
  · rintro _ ⟨x,_,rfl⟩
    refine ⟨C.tgt_rule (C.inl_rule X Y) x,?_⟩
    change C.snd X Y (C.inl X Y x) = 0
    simpa using C.snd_pair X Y x 0
  · rintro z ⟨hz,h⟩
    change C.snd X Y z = 0 at h
    refine ⟨C.fst X Y z, C.tgt_rule (C.fst_rule X Y) z,?_⟩
    change C.inl X Y (C.fst X Y z) = z
    simpa [h,C.pr_self (C.plus X Y) hz] using C.pair_fst_snd X Y z
  · rintro x ⟨hx,h⟩
    change C.inl X Y x = 0 at h
    change x = 0
    simpa [h,C.pr_self X hx] using (C.fst_pair X Y x 0).symm
  · rintro _ ⟨z,_,rfl⟩
    exact C.tgt_rule (C.snd_rule X Y) z
  · intro y hy
    refine ⟨C.inr X Y y, C.tgt_rule (C.inr_rule X Y) y,?_⟩
    change C.snd X Y (C.inr X Y y) = y
    simpa [C.pr_self Y hy] using C.snd_pair X Y 0 y
theorem plusAdd {C : Sheet} (q : C.Charge) (X Y : C.Ob) :
    q.obj (Sheet.HasPlus.plus X Y) = q.obj X + q.obj Y := chargeSum q (plusSEQ X Y)
end ExactFrame

namespace ExactFrame
variable {C D : Sheet} (F : C.Map D) [F.Total] [F.PP]
theorem sendImage (f : C.Arr) : F.cut f.im = (F.arr f).im := by
  unfold Sheet.Arr.im Sheet.Map.cut
  rw [Sheet.Map.PP.map (F := F) f _ (Sheet.Map.Total.all _) (Sheet.Map.Total.all _) (le_refl _),
    Sheet.Map.PP.full (F := F) _ (Sheet.Map.Total.all _),F.src_arr]
theorem sendKer (f : C.Arr) : F.cut f.ker = (F.arr f).ker := by
  unfold Sheet.Arr.ker Sheet.Map.cut
  rw [Sheet.Map.PP.comap (F := F) f _ (Sheet.Map.Total.all _) (Sheet.Map.Total.all _) bot_le,
    Sheet.Map.PP.bot (F := F)]
theorem sendExact {f g : C.Arr} (h : Sheet.ShortExact f g) :
    Sheet.ShortExact (F.arr f) (F.arr g) := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rw [F.tgt_arr,F.src_arr,h.mid]
  · rw [←sendImage,←sendKer,h.eq]
  · unfold Sheet.Arr.Mono
    rw [←sendKer,h.mono]
    exact Sheet.Map.PP.bot (F := F)
  · unfold Sheet.Arr.Epi
    rw [←sendImage,h.epi,F.tgt_arr]
    exact Sheet.Map.PP.full (F := F) _ (Sheet.Map.Total.all _)
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 (Coh Sheet SLaw KB Deg)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15 Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
namespace ExactFrame
variable {a : ℕ} {T : Tower} {W : Coh} {M : Mix T W a}
variable {b : Frame a} {u d : HMat ℕ}
theorem radd {f g : W.C.Arr} (h : Sheet.ShortExact f g) :
    W.r f.tgt = W.r f.src + W.r g.tgt := by
  have e := chargeSum (Sheet.Length.charge W.G) (sendExact W.η h)
  rw [W.η.tgt_arr,W.η.tgt_arr,W.η.src_arr] at e
  exact e
theorem midpoint [T.Laws] [W.Strict] (M : Mix T W a) [M.Laws]
    (hb : b.OK u) (hd : d.On b.axes) (hs : d.Step) :
    let X := M.obj b u
    let Y := M.obj b (u + d)
    let Z := M.obj b (u + d + d)
    2 * W.r Y = W.r X + W.r Z ∧ 2 * W.d Y = W.d X + W.d Z := by
  intro X Y Z
  obtain ⟨s,t,h⟩ := penExact M hb hd hs
  have src : ((M.pen b).col u d s t).src = X := ((M.pen b).map_on u (u + d) s).src
  have tgt : ((M.pen b).row u d s t).tgt = Z :=
    ((M.pen b).map_on (u+d) (u+d+d) t).tgt
  have mid : ((M.pen b).col u d s t).tgt = Sheet.HasPlus.plus Y Y := by
    change Sheet.HasPlus.plus ((M.pen b).map u (u+d) s).tgt ((M.pen b).map u (u+d) t).tgt = _
    rw [Pen.tgt_map,Pen.tgt_map]
  have p : W.r (Sheet.HasPlus.plus Y Y) = W.r Y + W.r Y := radd (W:=W) (plusSEQ Y Y)
  have r := radd (W:=W) h
  have e := chargeSum W.charge h
  rw [src,tgt,mid,p,←two_mul] at r
  rw [src,tgt,mid,plusAdd,←two_mul] at e
  exact ⟨r,e⟩
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 (Coh Sheet SLaw KB Deg)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15 Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
namespace ExactFrame
variable {a : ℕ} {T : Tower} {W : Coh}
variable {b : Frame a} {u d : HMat ℕ}
theorem seqAffine (f : ℕ → ℝ) (h : ∀ n : ℕ, 2 * f (n+1) = f n + f (n+2)) (n : ℕ) :
    f n = f 0 + (n:ℝ) * (f 1 - f 0) := by
  suffices f n = f 0 + (n:ℝ) * (f 1 - f 0) ∧ f (n+1) = f n + (f 1 - f 0) from this.1
  induction n with
  | zero => simp
  | succ n ih =>
    constructor
    · push_cast
      linarith [ih.1,ih.2]
    · linarith [h n,ih.2]
theorem along [T.Laws] [W.Strict] (M : Mix T W a) [M.Laws]
    (hok : ∀ n : ℕ, b.OK (u + n • d)) (hd : d.On b.axes) (hs : d.Step) (n : ℕ) :
    let X := M.obj b u
    let Y := M.obj b (u+d)
    let Z := M.obj b (u+n • d)
    W.r Z = W.r X + (n:ℝ) * (W.r Y - W.r X) ∧
    W.d Z = W.d X + (n:ℝ) * (W.d Y - W.d X) := by
  let P := fun i : ℕ => M.obj b (u+i • d)
  have h (i : ℕ) : 2 * W.r (P (i+1)) = W.r (P i) + W.r (P (i+2)) ∧
      2 * W.d (P (i+1)) = W.d (P i) + W.d (P (i+2)) := by
    simpa only [P,show i+2 = (i+1)+1 from rfl,add_smul,one_smul,←add_assoc]
      using midpoint M (hok i) hd hs
  exact ⟨by simpa [P] using seqAffine (fun i => W.r (P i)) (fun i => (h i).1) n,
         by simpa [P] using seqAffine (fun i => W.d (P i)) (fun i => (h i).2) n⟩
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 (Coh Sheet SLaw KB Deg)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15 Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
namespace ExactFrame
variable {a : ℕ} {T : Tower} {W : Coh}
variable {b : Frame a} {u d : HMat ℕ}
theorem affineSlope (x y c : ℝ) (h : ∀ n : ℕ, x + (n:ℝ) * y ≤ c) : y ≤ 0 := by
  by_contra! hy
  obtain ⟨n,hn⟩ := exists_nat_gt ((c-x)/y)
  have := (div_lt_iff₀ hy).mp hn
  linarith [h n]
theorem rankStep [T.Laws] [W.Strict] (M : Mix T W a) [M.Laws]
    (hok : ∀ n : ℕ, b.OK (u + n • d)) (hd : d.On b.axes) (hs : d.Step) :
    W.r (M.obj b u) ≤ W.r (M.obj b (u+d)) ∧
    ((∃ c, ∀ n : ℕ, W.r (M.obj b (u+n • d)) ≤ c) ↔
      ∀ n : ℕ, W.r (M.obj b (u+n • d)) = W.r (M.obj b u)) := by
  have e := fun n => (along M hok hd hs n).1
  have lo : -(W.r (M.obj b (u+d)) - W.r (M.obj b u)) ≤ 0 := by
    apply affineSlope (-W.r (M.obj b u)) _ 0
    intro n
    have h : 0 ≤ W.r (M.obj b (u+n • d)) := Sheet.Ob.rk_nonneg _
    rw [e n] at h
    rw [mul_neg]
    linarith
  refine ⟨by linarith,?_,?_⟩
  · rintro ⟨c,h⟩
    have hi := affineSlope (W.r (M.obj b u)) (W.r (M.obj b (u+d)) - W.r (M.obj b u)) c
      (fun n => (e n) ▸ h n)
    intro n
    rw [e n,le_antisymm hi (neg_nonpos.mp lo),mul_zero,add_zero]
  · exact fun h => ⟨_, fun n => (h n).le⟩
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 (Coh Sheet SLaw KB Deg)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15 Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
namespace ExactFrame
variable {a : ℕ} {b : Frame a} {S : Finset ℕ} {u d : HMat ℕ}
theorem stepData (T : Tower) [T.Laws] (hs : d.Step) : d.Allowed ∧ 0 ≤ d := by
  obtain ⟨s,t,h⟩ := T.exists_pencil hs
  have pt : T.pts.Nonempty := by
    by_contra bad
    exact one_ne_zero (T.pts_ext (s := 1) (t := 0) fun p hp => (bad ⟨p,hp⟩).elim)
  obtain ⟨p,hp⟩ := pt
  rcases h.bpf p hp with hl|hr
  · have hn : s ≠ 0 := fun eq => hl (by rw [eq, map_zero])
    exact ⟨T.allowed h.left hn,T.nonneg h.left hn⟩
  · have hn : t ≠ 0 := fun eq => hr (by rw [eq, map_zero])
    exact ⟨T.allowed h.right hn,T.nonneg h.right hn⟩
theorem widthSum (hu : u.Width S) (hd : d.Width S) : (u+d).Width S := by
  constructor
  · constructor
    · intro i j he
      by_contra hn
      rw [HMat.mat_add,QMat.add_apply,hu.allowed.mat.eq_zero hn,hd.allowed.mat.eq_zero hn,add_zero] at he
      exact he rfl
    · intro i j
      rw [HMat.mat_add,QMat.add_apply]
      exact add_mem (hu.allowed.mat.mem i j) (hd.allowed.mat.mem i j)
  · unfold HMat.On
    rw [HMat.mat_add]
    refine ⟨hu.on.1.add hd.on.1,?_⟩
    intro i j hij
    by_contra hj
    have h1 : u.mat i j = 0 := Classical.byContradiction fun hh => hj (hu.on.2 hh)
    have h2 : d.mat i j = 0 := Classical.byContradiction fun hh => hj (hd.on.2 hh)
    simp [QMat.add_apply,h1,h2] at hij
theorem rayOK (T : Tower) [T.Laws] (hb : b.OK u) (hd : d.On b.axes) (hs : d.Step)
    (n : ℕ) : b.OK (u+n • d) := by
  obtain ⟨ha,hp⟩ := stepData T hs
  induction n with
  | zero => simpa using hb
  | succ n ih =>
    rw [succ_nsmul,← add_assoc]
    refine ⟨hb.valid,widthSum ih.width ⟨ha,hd⟩,?_⟩
    intro x hx hn
    rw [HMat.add_quad]
    exact add_pos_of_pos_of_nonneg (ih.pd hx hn) (HMat.quad_nonneg hp x)
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 (Coh Sheet SLaw KB Deg)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15 Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
namespace ExactFrame
variable {a : ℕ} {T : Tower} {W : Coh}
variable {b : Frame a} {u v : HMat ℕ}
theorem upperOK (hu : b.OK u) (hv : v.Width b.axes) (h : u ≤ v) : b.OK v :=
    ⟨hu.valid,hv,fun {_} hx ne => (hu.pd hx ne).trans_le (HMat.quad_le h _)⟩
theorem monotone [T.Laws] [W.Strict] (ps : PenStepsE) (M : Mix T W a) [M.Laws]
    (hu : b.OK u) (hv : v.Width b.axes) (h : u ≤ v) :
    W.r (M.obj b u) ≤ W.r (M.obj b v) := by
  apply ps.walk hu.width hv h (q:=1) one_pos
    (P:=fun q => W.r (M.obj b u) ≤ W.r (M.obj b q)) (le_refl _)
  intro z d hz hd hs _ hl _ ih
  exact ih.trans (rankStep M (rayOK T (upperOK hu hz hl) hd hs) hd hs).1
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 (Coh Sheet SLaw KB Deg)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15 Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
namespace ExactFrame
variable {a : ℕ} {T : Tower} {W : Coh} {M : Mix T W a}
variable {b c : Frame a} {u d Q R : HMat ℕ}
theorem widthMono {S V : Finset ℕ} (h : u.Width S) (hle : S ⊆ V) : u.Width V :=
  ⟨h.allowed,h.on.1.mono hle,h.on.2.mono hle⟩
theorem auxFlat (ps : PenStepsE) [T.Laws] [W.Strict] [M.Laws] (hm : MarkerEnergyD M) (ha : AuxEnergyD M)
    (hc : Frame.Apart b c) (hb : b.OK Q) (hk : c.OK R) (hs : b.slots = ∅) (he : c.mark = ∅)
    (hu : (b ⊔ c).OK u) (h : u ≤ Q+R) (hd : d.On c.axes) (ht : d.Step) :
    ∀ n : ℕ, W.r (M.obj (b ⊔ c) (u+n • d)) = W.r (M.obj (b ⊔ c) u) := by
  let _ : PenStepsE := ps
  have cx : c.axes ⊆ (b ⊔ c).axes := by rw [Frame.axes_sup];exact Finset.subset_union_right
  have bx : b.axes ⊆ (b ⊔ c).axes := by rw [Frame.axes_sup];exact Finset.subset_union_left
  have dx : d.On (b ⊔ c).axes := ⟨hd.1.mono cx,hd.2.mono cx⟩
  have rays := rayOK T hu dx ht
  apply (rankStep M rays dx ht).2.mp
  refine ⟨(Q.restr b.mark).det,fun n => ?_⟩
  have ok := rayOK T hk hd ht n
  have hi : u + n • d ≤ Q + (R + n • d) := by rw [←add_assoc];exact add_le_add_left h _
  have hw := widthSum (widthMono hb.width bx) (widthMono ok.width cx)
  exact (monotone ps M (rays n) hw hi).trans_eq (splitData hm ha hc hb ok hs he).2.1
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 (Coh Sheet SLaw KB Deg)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15 Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
namespace ExactFrame
variable {a : ℕ} {T : Tower} {W : Coh} {M : Mix T W a}
variable {b c : Frame a} {u v Q R : HMat ℕ}
theorem auxAll (ps : PenStepsE) [T.Laws] [W.Strict] [M.Laws] (hm : MarkerEnergyD M) (ha : AuxEnergyD M)
    (hc : Frame.Apart b c) (hb : b.OK Q) (hk : c.OK R) (hs : b.slots = ∅) (he : c.mark = ∅)
    (hu : (b ⊔ c).OK u) (h : u ≤ Q+R) (hv : v.Width c.axes) (hp : 0 ≤ v) :
    W.r (M.obj (b ⊔ c) (u+v)) = W.r (M.obj (b ⊔ c) u) := by
  have cx : c.axes ⊆ (b ⊔ c).axes := by rw [Frame.axes_sup];exact Finset.subset_union_right
  let P := fun z : HMat ℕ => (b ⊔ c).OK (u + (z-R)) ∧ u + (z-R) ≤ Q+z ∧
    W.r (M.obj (b ⊔ c) (u+(z-R))) = W.r (M.obj (b ⊔ c) u)
  have goal : P (R+v) := by
    refine @PenStepsE.walk ps _ _ _ hk.width (widthSum hk.width hv) (le_add_of_nonneg_right hp)
      1 one_pos P (by simpa [P] using And.intro hu h) ?_
    intro z d hz hd ht _ hl _ ih
    have dx : d.On (b ⊔ c).axes := ⟨hd.1.mono cx,hd.2.mono cx⟩
    have hz' := upperOK hk hz hl
    have ok := rayOK T ih.1 dx ht 1
    have eq := auxFlat ps hm ha hc hb hz' hs he ih.1 ih.2.1 hd ht 1
    simp only [one_smul] at eq ok
    unfold P
    rw [show u + (z+d-R) = u + (z-R) + d by abel,←add_assoc Q z d]
    exact ⟨ok,add_le_add_left ih.2.1 d,eq.trans ih.2.2⟩
  simpa using goal.2.2
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 (Coh Sheet SLaw KB Deg)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15 Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
open scoped Quaternion
namespace PenRoute
open Finset
variable {s : Finset ℕ} {a : HMat ℕ}
theorem qcast (q : ℚ) (A : HMat ℕ) : q • A = (q : ℝ) • A := by
  apply HMat.ext_apply
  intro i j
  simp only [HMat.mat_rat_smul,HMat.mat_smul,QMat.rat_smul_apply,QMat.smul_apply]
  exact (Rat.cast_smul_eq_qsmul ℝ q _).symm
theorem ns (x : ℍ) : 0 ≤ Quaternion.normSq x := by
  rw [Quaternion.normSq_def']
  positivity
theorem real_sum (f : ℕ → ℍ) (u : Finset ℕ) :
    (∑ i ∈ u, f i).re = ∑ i ∈ u, (f i).re := by
  induction u using Finset.induction_on with
  | empty => simp
  | @insert i u h ih => simp [h,ih]
theorem qexp (ha : a.On s) (x : QCol ℕ) :
    a.quad x = ∑ j ∈ s, ∑ i ∈ s, (star (x i ()) * a i j * x j ()).re := by
  rw [HMat.quad,QMat.tr_fintype,Fintype.sum_unique]
  change ((x.adj * a.mat * x) () ()).re = _
  rw [QMat.mul_apply_of_cols (ha.2.mul _),real_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [QMat.mul_apply_of_rows _ ha.1,sum_mul,real_sum]
  simp only [QMat.adj_apply]
theorem onDiag (u : Finset ℕ) : (HMat.diagId u).On u := by
  constructor
  · intro i j h
    by_contra hi
    exact h (by simp [QMat.diagId_apply,hi])
  · intro i j h
    by_contra hj
    exact h (by by_cases he : i = j <;> simp [QMat.diagId_apply,he,hj])
theorem diag (u : Finset ℕ) (x : QCol ℕ) :
    (HMat.diagId u).quad x = ∑ i ∈ u, Quaternion.normSq (x i ()) := by
  rw [qexp (onDiag u)]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_eq_single_of_mem j hj]
  · simp [QMat.diagId_apply,hj,Quaternion.star_mul_self]
  · intro i hi h
    simp [QMat.diagId_apply,h]
theorem term (u v t : ℍ) {M : ℝ} (hu : Quaternion.normSq u ≤ M)
    (hv : Quaternion.normSq v ≤ M) :
    (star u * t * v).re ≤ (Quaternion.normSq t + 1)*M := by
  have h := ns t
  have hm := (ns u).trans hu
  have sq (d : ℍ) : d.re ^ 2 ≤ Quaternion.normSq d := by
    rw [Quaternion.normSq_def']
    nlinarith [sq_nonneg d.imI,sq_nonneg d.imJ,sq_nonneg d.imK]
  apply le_of_sq_le_sq _ (by positivity)
  refine (sq _).trans ?_
  rw [map_mul,map_mul,show Quaternion.normSq (star u) = Quaternion.normSq u by
    simp [Quaternion.normSq_def']]
  calc
    _ ≤ M * (Quaternion.normSq t + 1)^2 * M :=
      mul_le_mul (mul_le_mul hu (by nlinarith [sq_nonneg (Quaternion.normSq t)]) h hm)
        hv (ns v) (by positivity)
    _ = _ := by ring
theorem upper (ha : a.On s) : ∃ q : ℚ, 0 < q ∧ a ≤ q • HMat.diagId s := by
  let m := ∑ j ∈ s, ∑ i ∈ s, (Quaternion.normSq (a i j) + 1)
  obtain ⟨r,hr⟩ := exists_nat_gt (max m 0)
  have m1 := (le_max_left m 0).trans hr.le
  have m2 := (le_max_right m 0).trans_lt hr
  refine ⟨r,by exact_mod_cast m2,?_⟩
  rw [qcast,HMat.le_iff]
  intro x
  rw [qexp ha,HMat.smul_quad,diag,Rat.cast_natCast]
  let M := ∑ i ∈ s, Quaternion.normSq (x i ())
  have h (i) (hi : i ∈ s) : Quaternion.normSq (x i ()) ≤ M :=
    single_le_sum (f := fun i => Quaternion.normSq (x i ())) (fun _ _ => ns _) hi
  refine le_trans ?_ (mul_le_mul_of_nonneg_right m1 (show 0 ≤ M from sum_nonneg fun _ _ => ns _))
  unfold m
  rw [sum_mul]
  refine sum_le_sum fun j hj => ?_
  rw [sum_mul]
  exact sum_le_sum fun i hi => term _ _ _ (h i hi) (h j hj)
end PenRoute
end

section
open Conjectures.Bsd.SeedC03 (Coh Sheet SLaw KB Deg)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15 Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
open scoped Quaternion
namespace ExactFrame
variable {a : ℕ} {b : Frame a} {q : ℚ}
theorem diagWidth (S : Finset ℕ) (q : ℚ) : (q • HMat.diagId S).Width S := by
  constructor
  · constructor
    · intro i j h
      by_cases e : i = j
      · rw [e]
      · simp [HMat.mat_rat_smul,QMat.rat_smul_apply,QMat.diagId_apply,e] at h
    · intro i j
      rw [HMat.mat_rat_smul,HMat.mat_diagId,QMat.rat_smul_apply,QMat.diagId_apply]
      split
      · rw [Rat.smul_def,mul_one]
        rw [Rat.cast_def]
        exact div_mem (intCast_mem _ _) (natCast_mem _ _)
      · rw [smul_zero]
        exact zero_mem _
  · rw [PenRoute.qcast]
    unfold HMat.On
    rw [HMat.mat_smul]
    refine ⟨(PenRoute.onDiag S).1.smul _,?_⟩
    intro i j h
    by_contra hn
    have e : (HMat.diagId S).mat i j = 0 := Classical.byContradiction fun hh => hn ((PenRoute.onDiag S).2 hh)
    exact h (by rw [QMat.smul_apply,e,smul_zero])
theorem diagOK (hv : b.Valid) (hq : 0 < q) : b.OK (q • HMat.diagId b.axes) := by
  refine ⟨hv,diagWidth _ _,?_⟩
  intro x hx hn
  rw [PenRoute.qcast,HMat.smul_quad,PenRoute.diag]
  apply mul_pos (by exact_mod_cast hq : 0 < (q:ℝ))
  have nex : ∃ i, x i () ≠ 0 := by
    by_contra! h
    apply hn
    apply QMat.ext
    intro i j
    cases j
    exact h i
  obtain ⟨i,hi⟩ := nex
  exact Finset.sum_pos' (fun _ _ => PenRoute.ns _) ⟨i,b.mark_sub (hx hi),lt_of_le_of_ne (PenRoute.ns _) (fun e => hi (Quaternion.normSq_eq_zero.mp e.symm))⟩
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 (Coh Sheet SLaw KB Deg)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15 Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
namespace ExactFrame
variable {a : ℕ} {T : Tower} {W : Coh} {M : Mix T W a}
variable {b c : Frame a} {u v : HMat ℕ}
theorem diagUnion (hc : Frame.Apart b c) :
    HMat.diagId (b ⊔ c).axes = HMat.diagId b.axes + HMat.diagId c.axes := by
  apply HMat.ext_apply
  intro i j
  by_cases h : i ∈ b.axes
  · have h' : i ∉ c.axes := Finset.disjoint_left.mp hc.disj h
    simp [QMat.diagId_apply,h,h']
  · simp [QMat.diagId_apply,h]
theorem uncondAux (ps : PenStepsE) [T.Laws] [W.Strict] [M.Laws] (hm : MarkerEnergyD M) (ha : AuxEnergyD M)
    (hc : Frame.Apart b c) (hs : b.slots = ∅) (he : c.mark = ∅)
    (hu : (b ⊔ c).OK u) (hv : v.Width c.axes) (hp : 0 ≤ v) :
    W.r (M.obj (b ⊔ c) (u+v)) = W.r (M.obj (b ⊔ c) u) := by
  obtain ⟨q,hq,h⟩ := @PenStepsE.bound ps _ _ hu.on
  rw [diagUnion hc,smul_add] at h
  exact auxAll ps hm ha hc (diagOK (hu.valid.mono le_sup_left) hq) (diagOK (hu.valid.mono le_sup_right) hq) hs he hu h hv hp
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 (Coh Sheet SLaw KB Deg)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15 Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
namespace ExactFrame
variable {a : ℕ} {T : Tower} {W : Coh} {M : Mix T W a}
variable {b : Frame a} {u v : HMat ℕ}
theorem auxInvariant (ps : PenStepsE) [T.Laws] [W.Strict] [M.Laws] (hm : MarkerEnergyD M) (ha : AuxEnergyD M)
    (hu : b.OK u) (hv : v.Width b.aux) (hp : 0 ≤ v) :
    W.r (M.obj b (u+v)) = W.r (M.obj b u) := by
  let L : Frame a := ⟨b.mark,∅⟩
  let R : Frame a := ⟨∅,b.slots⟩
  have eq : L ⊔ R = b := by apply Frame.ext <;> simp [L,R]
  have hL : L.Valid := hu.valid.mono (by rw [←eq];exact le_sup_left)
  have hR : R.Valid := hu.valid.mono (by rw [←eq];exact le_sup_right)
  have x : L.axes = b.mark := by simp [Frame.axes,Frame.aux,L]
  have y : R.axes = b.aux := by simp [Frame.axes,Frame.aux,R]
  have apart : L.Apart R := ⟨by rw [x,y];exact hu.valid.disj⟩
  have h := uncondAux ps hm ha apart rfl rfl (show (L ⊔ R).OK u by rw [eq];exact hu)
    (show v.Width R.axes by rw [y];exact hv) hp
  rwa [eq] at h
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 (Coh Sheet SLaw KB Deg)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15 Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
open scoped Quaternion
namespace ExactFrame
variable {a : ℕ} {T : Tower} {W : Coh} {M : Mix T W a}
variable {b : Frame a} {u v : HMat ℕ} {S : Finset ℕ} {q r : ℚ} {i : ℕ}

theorem diagStep (i : ℕ) (hq : 0 < q) : (q • HMat.diagId {i}).Step := by
  refine ⟨color i,QMat.unitRow i,q,?_,hq,?_⟩
  · constructor
    · intro l j h
      by_cases h' : j = i
      · rw [h']
      · simp [QMat.unitRow,QMat.single_apply,h'] at h
    · intro l j
      simp only [QMat.unitRow,QMat.single_apply]
      split <;> [exact one_mem _;exact zero_mem _]
  · rw [PenRoute.qcast]
    congr 1
    apply HMat.ext_apply
    intro j k
    by_cases hj : j = i <;> by_cases hk : k = i <;>
      simp [QMat.diagId_apply,QMat.mul_apply_fintype,QMat.unitRow,QMat.single_apply,hj,hk,eq_comm]
    grind
theorem diagLe (S : Finset ℕ) (h : q ≤ r) : q • HMat.diagId S ≤ r • HMat.diagId S := by
  rw [PenRoute.qcast,PenRoute.qcast,HMat.le_iff]
  intro x
  rw [HMat.smul_quad,HMat.smul_quad,PenRoute.diag]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (Finset.sum_nonneg fun _ _ => PenRoute.ns _)
theorem diagPlus (h : i ∉ S) :
    HMat.diagId (insert i S) = HMat.diagId {i} + HMat.diagId S := by
  apply HMat.ext_apply
  intro j k
  by_cases he : j = i
  · simp [QMat.diagId_apply,he,h]
  · simp [QMat.diagId_apply,he]
theorem addDiag (hu : b.OK u) (h : S ⊆ b.axes) (hq : 0 ≤ q) : b.OK (u + q • HMat.diagId S) := by
  refine upperOK hu (widthSum hu.width (widthMono (diagWidth _ _) h)) (le_add_of_nonneg_right ?_)
  simpa using diagLe S hq
theorem removeOne [T.Laws] [W.Strict] (M : Mix T W a) [M.Laws]
    (hu : b.OK u) (hi : i ∈ b.axes) {c : ℝ} 
    (h : ∀ t : ℚ, 0 < t → c ≤ W.r (M.obj b (u + t • HMat.diagId {i}))) :
    c ≤ W.r (M.obj b u) := by
  by_contra! lt
  obtain ⟨n,hn⟩ := exists_nat_gt (max ((W.r (M.obj b (u+HMat.diagId {i})) - W.r (M.obj b u)) /
      (c-W.r (M.obj b u))) 0)
  have hpos : 0 < n := by exact_mod_cast (lt_of_le_of_lt (le_max_right _ 0) hn)
  have ha := (div_lt_iff₀ (sub_pos.mpr lt)).mp (lt_of_le_of_lt (le_max_left _ _) hn)
  let t := (n:ℚ)⁻¹
  have ht : 0 < t := by unfold t; positivity
  have hd := (widthMono (diagWidth {i} t) (Finset.singleton_subset_iff.mpr hi)).on
  have hs := diagStep i ht
  have hsum := (along M (rayOK T hu hd hs) hd hs n).1
  have ee : n • (t • HMat.diagId {i}) = HMat.diagId {i} := by
    unfold t
    rw [← Nat.cast_smul_eq_nsmul ℚ,smul_smul, mul_inv_cancel₀ (by positivity : (n:ℚ) ≠ 0),one_smul]
  rw [ee] at hsum
  linarith [mul_le_mul_of_nonneg_left (h t ht) (Nat.cast_nonneg (α:=ℝ) n)]
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 (Coh Sheet SLaw KB Deg)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15 Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
open scoped Quaternion
namespace ExactFrame
variable {a : ℕ} {T : Tower} {W : Coh} {M : Mix T W a}
variable {b : Frame a} {u v : HMat ℕ} {S : Finset ℕ} {q r : ℚ} {i : ℕ}

theorem removeMany (ps : PenStepsE) [T.Laws] [W.Strict] (M : Mix T W a) [M.Laws]
    (hu : b.OK u) (hS : S ⊆ b.axes) {c : ℝ} 
    (h : ∀ t : ℚ, 0 < t → c ≤ W.r (M.obj b (u + t • HMat.diagId S))) :
    c ≤ W.r (M.obj b u) := by
  let _ : PenStepsE := ps
  induction S using Finset.induction_on with
  | empty =>
    have ez : HMat.diagId (∅ : Finset ℕ) = 0 := by
      apply HMat.ext_apply
      intro i j
      simp
    simpa only [ez, smul_zero,add_zero] using h 1 one_pos
  | @insert i s hi ih =>
    have hc := Finset.insert_subset_iff.mp hS
    apply ih hc.2
    intro t ht
    refine removeOne M (addDiag hu hc.2 ht.le) hc.1 ?_
    intro r hr
    have hv := addDiag (addDiag hu hc.2 ht.le) (Finset.singleton_subset_iff.mpr hc.1) hr.le
    refine (h (min t r) (lt_min ht hr)).trans
      (monotone ps M (addDiag hu hS (lt_min ht hr).le) hv.width ?_)
    rw [diagPlus hi,smul_add,add_comm (_ • HMat.diagId {i}),add_assoc]
    exact add_le_add le_rfl (add_le_add (diagLe s (min_le_left t r)) (diagLe _ (min_le_right t r)))
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 (Coh Sheet SLaw KB Deg)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15 Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
open scoped Quaternion
namespace ExactFrame
variable {a : ℕ} {T : Tower} {W : Coh} {M : Mix T W a}
variable {b : Frame a} {u v : HMat ℕ} {S : Finset ℕ} {q r : ℚ} {i : ℕ}

theorem smallTerm (p t z : ℍ) {δ D A : ℝ} (hd : 0 < δ) (hA : 0 ≤ A)
    (hp : Quaternion.normSq p ≤ D) (hz : Quaternion.normSq z ≤ D)
    (h : t = 0 ∨ Quaternion.normSq p ≤ A ∨ Quaternion.normSq z ≤ A) :
    (star p * t * z).re ≤ δ*D + (Quaternion.normSq t / δ)*A := by
  have nd := (PenRoute.ns _).trans hp
  have nt := PenRoute.ns t
  have sqre (x : ℍ) : x.re ^ 2 ≤ Quaternion.normSq x := by
    rw [Quaternion.normSq_def']
    nlinarith [sq_nonneg x.imI,sq_nonneg x.imJ,sq_nonneg x.imK]
  apply le_of_sq_le_sq _ (by positivity)
  refine (sqre _).trans ?_
  rw [map_mul,map_mul,show Quaternion.normSq (star p) = Quaternion.normSq p by
    simp [Quaternion.normSq_def']]
  rw [mul_right_comm]
  have pq : Quaternion.normSq p * Quaternion.normSq z * Quaternion.normSq t ≤ D*A*Quaternion.normSq t := by
    rcases h with e|e|e
    · simp [e]
    · rw [mul_comm D A]
      exact mul_le_mul_of_nonneg_right (mul_le_mul e hz (PenRoute.ns _) hA) nt
    · exact mul_le_mul_of_nonneg_right (mul_le_mul hp e (PenRoute.ns _) nd) nt
  refine pq.trans ?_
  rw [show D*A*Quaternion.normSq t = (δ*D)*((Quaternion.normSq t / δ)*A) by field_simp]
  rw [pow_two]
  exact mul_le_mul (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity))
    (by positivity) (by positivity)
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 (Coh Sheet SLaw KB Deg)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15 Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
open scoped Quaternion
namespace ExactFrame
variable {a : ℕ} {T : Tower} {W : Coh} {M : Mix T W a}
variable {b : Frame a} {u v : HMat ℕ} {S : Finset ℕ} {q r : ℚ} {i : ℕ}

open Finset
theorem crossBound (hu : u.On b.axes) (hz : ∀ i ∈ b.mark, ∀ j ∈ b.mark, u i j = 0)
    (hq : 0 < q) : ∃ r : ℚ, 0 < r ∧
    u ≤ q • HMat.diagId b.axes + r • HMat.diagId b.aux := by
  let n : ℝ := b.axes.card
  let δ := (q:ℝ) / (n*n+1)
  have hqp : 0 < (q:ℝ) := by exact_mod_cast hq
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hd : 0 < δ := by unfold δ; positivity
  let M := ∑ j ∈ b.axes, ∑ i ∈ b.axes, Quaternion.normSq (u i j) / δ
  obtain ⟨m,hm⟩ := exists_nat_gt (max M 0)
  have hM := (le_max_left M 0).trans hm.le
  have hm0 := (le_max_right M 0).trans_lt hm
  refine ⟨m,by exact_mod_cast hm0,?_⟩
  rw [PenRoute.qcast,PenRoute.qcast,HMat.le_iff]
  intro x
  rw [PenRoute.qexp hu,HMat.add_quad,HMat.smul_quad,HMat.smul_quad,
    PenRoute.diag,PenRoute.diag,Rat.cast_natCast]
  let D := ∑ k ∈ b.axes, Quaternion.normSq (x k ())
  let A := ∑ k ∈ b.aux, Quaternion.normSq (x k ())
  have d0 : 0 ≤ D := sum_nonneg fun _ _ => PenRoute.ns _
  have a0 : 0 ≤ A := sum_nonneg fun _ _ => PenRoute.ns _
  have dx (k) (hk : k ∈ b.axes) : Quaternion.normSq (x k ()) ≤ D :=
    single_le_sum (f:=fun i => Quaternion.normSq (x i ())) (fun _ _ => PenRoute.ns _) hk
  have ax (k) (hk : k ∈ b.aux) : Quaternion.normSq (x k ()) ≤ A :=
    single_le_sum (f:=fun i => Quaternion.normSq (x i ())) (fun _ _ => PenRoute.ns _) hk
  have he : (n*n+1)*δ = (q:ℝ) := mul_div_cancel₀ _ (by positivity)
  have hδ : n*n*δ ≤ (q:ℝ) := by linarith
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right hδ d0) (mul_le_mul_of_nonneg_right hM a0))
  have mulsum : n*n*δ*D = ∑ _ ∈ b.axes, ∑ _ ∈ b.axes, δ*D := by
    simp [n]; ring
  rw [mulsum]
  unfold M
  rw [sum_mul,←sum_add_distrib]
  apply sum_le_sum
  intro j hj
  rw [sum_mul,←sum_add_distrib]
  apply sum_le_sum
  intro i hi
  apply smallTerm _ _ _ hd a0 (dx i hi) (dx j hj)
  rcases mem_union.mp hi with him|hia
  · rcases mem_union.mp hj with hjm|hja
    · exact Or.inl (hz i him j hjm)
    · exact Or.inr (Or.inr (ax j hja))
  · exact Or.inr (Or.inl (ax i hia))
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 (Coh Sheet SLaw KB Deg)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15 Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
open scoped Quaternion
namespace ExactFrame
variable {a : ℕ} {T : Tower} {W : Coh} {M : Mix T W a}
variable {b : Frame a} {u v : HMat ℕ} {S : Finset ℕ} {q r : ℚ} {i : ℕ}

theorem rankCompare (ps : PenStepsE) [T.Laws] [W.Strict] [M.Laws]
    (hm : MarkerEnergyD M) (ha : AuxEnergyD M) (hu : b.OK u) (hv : b.OK v)
    (hz : ∀ i ∈ b.mark, ∀ j ∈ b.mark, u i j = v i j) :
    W.r (M.obj b u) ≤ W.r (M.obj b v) := by
  let _ : PenStepsE := ps
  apply removeMany ps M hv (Finset.Subset.refl b.axes)
  intro t ht
  have hh : (u-v).On b.axes := by
    unfold HMat.On
    rw [HMat.mat_sub]
    constructor
    · intro i j hij
      by_contra h
      have e : u i j = 0 := Classical.byContradiction fun hh => h (hu.on.1 hh)
      have f : v i j = 0 := Classical.byContradiction fun hh => h (hv.on.1 hh)
      exact hij (by rw [QMat.sub_apply,e,f,sub_zero])
    · intro i j hij
      by_contra h
      have e : u i j = 0 := Classical.byContradiction fun hh => h (hu.on.2 hh)
      have f : v i j = 0 := Classical.byContradiction fun hh => h (hv.on.2 hh)
      exact hij (by rw [QMat.sub_apply,e,f,sub_zero])
  obtain ⟨r,hr,he⟩ := crossBound (b:=b) hh
    (by intro i hi j hj;rw [HMat.mat_sub,QMat.sub_apply,hz i hi j hj,sub_self]) ht
  have hb := addDiag hv (Finset.Subset.refl _) ht.le
  have hy := addDiag hb b.aux_sub hr.le
  have ne : 0 ≤ r • HMat.diagId b.aux := by simpa using diagLe b.aux hr.le
  rw [←auxInvariant ps hm ha hb (diagWidth _ r) ne]
  apply monotone ps M hu hy.width
  rw [add_assoc]
  exact sub_le_iff_le_add'.mp he
end ExactFrame
end

section
open Conjectures.Bsd.SeedC03 (Coh Sheet SLaw KB Deg)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15 Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
open scoped Quaternion
namespace ExactFrame
variable {a : ℕ} {T : Tower} {W : Coh} {M : Mix T W a}
variable {b : Frame a} {u v : HMat ℕ} {S : Finset ℕ} {q r : ℚ} {i : ℕ}

open Finset
noncomputable abbrev clip (u : HMat ℕ) (S : Finset ℕ) : HMat ℕ := hmatOnSet (↑S) u
theorem clipApply (i j : ℕ) : (clip u S) i j = if i ∈ S ∧ j ∈ S then u i j else 0 := by
  unfold clip hmatOnSet
  simp only [QMat.of_apply, Finset.mem_coe]
theorem clipWidth (hu : u.Allowed) (S : Finset ℕ) : (clip u S).Width S := by
  constructor
  · constructor
    · intro i j h
      rw [clipApply] at h
      split at h
      · exact hu.color h
      · contradiction
    · intro i j
      rw [clipApply]
      split
      · exact hu.mem i j
      · exact zero_mem _
  · constructor <;> intro i j h <;> rw [clipApply] at h <;> split at h <;> simp_all
theorem sandwich {ι : Type} {P : QMat ι ℕ} (hp : P.Cols S)
    (he : ∀ i ∈ S, ∀ j ∈ S, u i j = v i j) :
    P * u.mat * P.adj = P * v.mat * P.adj := by
  apply QMat.ext
  intro i j
  rw [QMat.mul_apply_of_rows _ hp.adj,QMat.mul_apply_of_rows _ hp.adj]
  refine sum_congr rfl fun k hk => ?_
  rw [QMat.mul_apply_of_cols hp,QMat.mul_apply_of_cols hp]
  congr 1
  exact sum_congr rfl fun l hl => by rw [he l hl k hk]
theorem clipPd (h : u.PosDefOn S) : (clip u S).PosDefOn S := by
  intro x hx hn
  have ht := sandwich (u:=clip u S) (v:=u) hx.adj (by
    intro i hi j hj
    simp [clipApply,hi,hj])
  rw [QMat.adj_adj] at ht
  rw [HMat.quad,ht]
  exact h hx hn
theorem clipRestr (u : HMat ℕ) (S : Finset ℕ) : (clip u S).restr S = u.restr S := by
  have hp : (QMat.select (Subtype.val : S → ℕ)).Cols S := by
    intro i j h
    by_cases e : i.val = j
    · exact e ▸ i.property
    exact (h (by simp [QMat.select_apply,e])).elim
  apply HMat.ext
  exact sandwich hp (by intro i hi j hj; simp [clipApply,hi,hj])
end ExactFrame


open Conjectures.Bsd.SeedC03 (Coh Sheet SLaw KB Deg)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.MegaC14C15 Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort
open scoped Quaternion
namespace ExactFrame
variable {a : ℕ} {T : Tower} {W : Coh} {M : Mix T W a}
variable {b : Frame a} {u v : HMat ℕ} {S : Finset ℕ} {q r : ℚ} {i : ℕ}

theorem generalRank (ps : PenStepsE) [T.Laws] [W.Strict] [M.Laws] (hm : MarkerEnergyD M)
    (ha : AuxEnergyD M) (hu : b.OK u) : W.r (M.obj b u) = (u.restr b.mark).det := by
  let L : Frame a := ⟨b.mark,∅⟩
  let R : Frame a := ⟨∅,b.slots⟩
  have eq : L ⊔ R = b := by apply Frame.ext <;> simp [L,R]
  have hL : L.Valid := hu.valid.mono (by rw [←eq];exact le_sup_left)
  have hR : R.Valid := hu.valid.mono (by rw [←eq];exact le_sup_right)
  have x : L.axes = b.mark := by simp [Frame.axes,Frame.aux,L]
  have y : R.axes = b.aux := by simp [Frame.axes,Frame.aux,R]
  have apart : L.Apart R := ⟨by rw [x,y];exact hu.valid.disj⟩
  have ok : L.OK (clip u b.mark) :=
    ⟨hL,by rw [x];exact clipWidth hu.allowed _,clipPd hu.pd⟩
  have ok' : R.OK 0 := by
    refine ⟨hR, by simpa using diagWidth R.axes 0,?_⟩
    intro z hz hn
    exfalso
    apply hn
    apply QMat.ext
    intro i j
    exact hz.eq_zero (Finset.notMem_empty i) j
  have okb : b.OK (clip u b.mark) :=
    ⟨hu.valid,widthMono (clipWidth hu.allowed _) b.mark_sub,clipPd hu.pd⟩
  have main := (splitData hm ha apart ok ok' rfl rfl).2.1
  rw [eq,add_zero,show L.mark = b.mark from rfl,clipRestr] at main
  refine Eq.trans (le_antisymm (rankCompare ps hm ha hu okb ?_) (rankCompare ps hm ha okb hu ?_)) main
  all_goals intro i hi j hj; simp [clipApply,hi,hj]
end ExactFrame
end

end Conjectures.Bsd.RankLowerIndependentRational.C13Verbatim.EnergyPort

end
end

section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
   RADCOM, C13 to C15. -/

noncomputable section
namespace Conjectures.Bsd.RankLowerIndependentRational.PlaceLeaves
open Filter
open Conjectures.Bsd.SeedC03 (Coh)
open Conjectures.Bsd.SeedC03.Sheet (Cut Ob Arr Map Tensor Rectangle ProductLength)
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04 (GoodSet Box)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.MegaC14C15
open Conjectures.Bsd.MegaC14C15.Sheet (Back obBack obOrth arrBack arrFront backKit)
open Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.MegaC14C15.Endpoint.W32
open Conjectures.Bsd.MegaC14C15.Endpoint.W32.L
open Conjectures.Bsd.SpineP677
open Conjectures.Bsd.RankLowerIndependentRational.PlaceAtClose
open Conjectures.Bsd.RankLowerIndependentRational.MixStage

variable {T : Tower} {W : Coh} {a : ℕ} {gs : GaugeSpec T.E}

/- Frame and tensor arguments adapted from the fixed gauge C14 seat,
   S3V_69FrameAudit, lines 82 to 170. All fields below use the p709 types. -/

theorem post_valid_iff (p : Post a) :
    p.fr.Valid ↔ p.idx ≠ a * p.lane.2 + p.lane.1.val + 1 := by
  constructor
  · intro ok eq
    apply Finset.disjoint_left.mp ok.disj (Finset.mem_singleton_self (xi p.idx))
    apply Finset.mem_biUnion.mpr
    refine ⟨p.lane, Finset.mem_singleton_self _, Finset.mem_image.mpr ⟨3, Finset.mem_univ _, ?_⟩⟩
    simp only [mu, xi, eq]
    omega
  · intro h
    constructor
    · intro x hx
      rw [show p.fr.mark = {xi p.idx} from rfl, Finset.mem_singleton] at hx
      subst x
      unfold SeedEcTower.color xi
      exact ite_eq_left (by omega)
    · apply Finset.disjoint_left.mpr
      intro x hx hy
      simp only [Post.fr,Frame.unary,Frame.aux,muSupp,Finset.mem_singleton,
        Finset.mem_biUnion,Finset.mem_image] at hx hy
      obtain ⟨l,hl,j,_,eq⟩ := hy
      subst l
      simp only [xi,mu] at hx eq
      omega

def row (i : Fin a) (n : ℕ) : Post a := ⟨a*n+i.val+1, (i,n)⟩

theorem row_invalid (i : Fin a) (n : ℕ) : ¬ (row i n).fr.Valid :=
  fun h => (post_valid_iff _).mp h rfl

theorem row_apart (i : Fin a) {n m : ℕ} (hne : n ≠ m) :
    (row i n).Apart (row i m) := by
  have diff : a*n+i.val ≠ a*m+i.val :=
    fun e => hne (Nat.eq_of_mul_eq_mul_left i.pos (Nat.add_right_cancel e))
  refine ⟨Finset.disjoint_left.mpr ?_⟩
  intro x hx hy
  simp only [row,Post.fr,Frame.axes,Frame.aux,Frame.unary,muSupp,Finset.mem_union,
    Finset.mem_singleton,Finset.mem_biUnion,Finset.mem_image] at hx hy
  rcases hx with hx | ⟨l,hl,j,_,hx⟩ <;> rcases hy with hy | ⟨k,hk,t,_,hy⟩
  all_goals
    try subst l
    try subst k
    simp only [xi,mu] at hx hy
    omega

theorem valid_left {b c : Frame a} (v : (b ⊔ c).Valid) : b.Valid := by
  refine ⟨fun i hi => v.color_mark i (Finset.mem_union_left _ hi), ?_⟩
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨l,hl,hm⟩ := Finset.mem_biUnion.mp hy
  exact Finset.disjoint_left.mp v.disj (Finset.mem_union_left _ hx)
    (Finset.mem_biUnion.mpr ⟨l, Finset.mem_union_left _ hl, hm⟩)

private theorem supValid {b c : Frame a} (ap : b.Apart c) (u : b.Valid) (v : c.Valid) :
    (b ⊔ c).Valid := by
  constructor
  · intro x h
    rcases Finset.mem_union.mp h with h | h
    · exact u.color_mark _ h
    · exact v.color_mark _ h
  · apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨l,hl,hm⟩ := Finset.mem_biUnion.mp hy
    rcases Finset.mem_union.mp hx with hx | hx <;>
      rcases Finset.mem_union.mp hl with hl | hl
    · exact Finset.disjoint_left.mp u.disj hx (Finset.mem_biUnion.mpr ⟨l,hl,hm⟩)
    · exact Finset.disjoint_left.mp ap.disj (Finset.mem_union_left _ hx)
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨l,hl,hm⟩))
    · exact Finset.disjoint_left.mp ap.disj
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨l,hl,hm⟩))
        (Finset.mem_union_left _ hx)
    · exact Finset.disjoint_left.mp v.disj hx (Finset.mem_biUnion.mpr ⟨l,hl,hm⟩)


variable (M : Mix T W a) (A : Frame a → W.C.Ob)

def dualMap (b : Frame a) : (Back W.G).Arr :=
  let X := Coh.H W (A b)
  if b.mark.card = 1 then X.id else X.zero X

theorem dualTyped (b : Frame a) :
    Arr.On (arrFront (dualMap A b)) (W.η.ob (A b)) (W.η.ob (A b)) := by
  have g := (WavebC14BackRules.mirror_laws W.G).arr_on (arrFront (dualMap A b))
  have e : arrBack (arrFront (dualMap A b)) = dualMap A b :=
    (backKit W.G).arr.apply_symm_apply _
  have h : Arr.On (dualMap A b) (Coh.H W (A b)) (Coh.H W (A b)) := by
    unfold dualMap
    dsimp only
    split <;> exact ⟨rfl,rfl⟩
  change Arr.On (arrBack _) _ _ at g
  rw [e] at g
  exact ⟨(backKit W.G).ob.injective (g.tgt.symm.trans h.tgt),
    (backKit W.G).ob.injective (g.src.symm.trans h.src)⟩

/- Extend the original system outside its valid frames. -/
open scoped Classical in
def extend : Mix T W a where
  pen b := if b.Valid then M.pen b else
    { supp := b.axes
      dom := b.dom
      obj := fun _ => A b
      map := fun _ _ _ => (A b).id
      map_on := fun _ _ _ => ⟨rfl,rfl⟩ }
  act b Q R m := if b.Valid then M.act b Q R m else arrFront (dualMap A b)
  act_typed b Q R m := by
    by_cases h : b.Valid
    · simpa only [ite_eq_left h] using M.act_typed b Q R m
    · simpa only [ite_eq_right h] using dualTyped A b

theorem extend_obj {b : Frame a} (bad : ¬ b.Valid) (Q) :
    (extend M A).obj b Q = A b := by
  simp only [Mix.obj, extend, ite_eq_right bad]

theorem extend_short {b : Frame a} (bad : ¬ b.Valid) (Q D t) :
    (extend M A).short b Q D t = dualMap A b := by
  simp only [Mix.short, Mix.mult, extend, ite_eq_right bad]
  exact (backKit W.G).arr.apply_symm_apply _

theorem laws [W.Strict] [u : Laws M] : Laws (extend M A) where
  supp h := by simpa only [extend, ite_eq_left h] using u.supp h
  dom h := by simpa only [extend, ite_eq_left h] using u.dom h
  ex h := by simpa only [extend, ite_eq_left h] using u.ex h
  bundle h := by simpa only [Mix.obj, extend, ite_eq_left h.valid] using u.bundle h
  colors h := by simpa only [Mix.obj, extend, ite_eq_left h.valid] using u.colors h
  unit := by
    have h : (⊥ : Frame a).Valid :=
      ⟨fun i hi => (Finset.notMem_empty i hi).elim, Finset.disjoint_empty_left _⟩
    simpa only [Mix.obj,extend,ite_eq_left h] using u.unit
  obj_add ap f g := by
    simpa only [Mix.obj,extend,ite_eq_left f.valid,ite_eq_left g.valid,ite_eq_left (supValid ap f.valid g.valid)]
      using u.obj_add ap f g
  map_mul ap f f' g g' s t := by
    simpa only [extend,ite_eq_left f.valid,ite_eq_left g.valid,ite_eq_left (supValid ap f.valid g.valid)]
      using u.map_mul ap f f' g g' s t

theorem action [W.Here] [u : Action M gs] : Action (extend M A) gs where
  integral f h := by
    simpa only [Mix.obj,Mix.mult,extend,ite_eq_left f.ok.valid] using u.integral f h
  mult_congr f h e := by
    simpa only [Mix.mult,extend,ite_eq_left f.ok.valid] using u.mult_congr f h e
  mult_one f := by
    simpa only [Mix.obj,Mix.mult,extend,ite_eq_left f.valid] using u.mult_one f
  mult_mul f g h k := by
    simpa only [Mix.mult,extend,ite_eq_left f.ok.valid] using u.mult_mul f g h k
  mult_zero f := by
    simpa only [Mix.obj,Mix.mult,extend,ite_eq_left f.ok.valid] using u.mult_zero f
  mult_add f h k := by
    simpa only [Mix.mult,extend,ite_eq_left f.ok.valid] using u.mult_add f h k
  mult_natural f g h k := by
    simpa only [Mix.mult,extend,ite_eq_left f.ok.valid] using u.mult_natural f g h k
  mult_tensor ap f g h k := by
    simpa only [Mix.mult,extend,ite_eq_left f.ok.valid,ite_eq_left g.ok.valid,
      ite_eq_left (supValid ap f.ok.valid g.ok.valid)] using u.mult_tensor ap f g h k

theorem energy [u : Energy M] : Energy (extend M A) where
  rank h := by simpa only [Mix.obj,extend,ite_eq_left h.valid] using u.rank h
  semi h := by simpa only [Mix.obj,extend,ite_eq_left h.valid] using u.semi h

theorem transfer [Coh.Zonal W] [u : Transfer M gs] : Transfer (extend M A) gs where
  im_le f h g k le := by
    simpa only [Mix.mult,extend,ite_eq_left f.ok.valid] using u.im_le f h g k le
  wall_mono P row h f := by
    simpa only [Mix.wallMult,Mix.mult,extend,ite_eq_left f.ok.valid] using u.wall_mono P row h f
  im_le_at hp hh f h g k le := by
    simpa only [Mix.redMult,Mix.obj,Mix.mult,extend,ite_eq_left f.ok.valid]
      using u.im_le_at hp hh f h g k le
  wall_red_mono P hp hh row h f := by
    simpa only [Mix.redMult,Mix.obj,Mix.mult,extend,ite_eq_left f.ok.valid]
      using u.wall_red_mono P hp hh row h f


theorem core [T.CoreBridge] [Coh.Coords W] {hd : HorizontalData W T.E} {bm : BaseMultSpec T}
    [u : Core M gs hd bm] : Core (extend M A) gs hd bm where
  toLaws := laws M A
  toLinear := ⟨fun h => by simpa only [extend, ite_eq_left h] using u.linear h⟩
  toAction := action M A
  pen_marker h e := by simpa only [extend, ite_eq_left h] using u.pen_marker h e
  mult_marker f e adm := by
    simpa only [Mix.mult, extend, ite_eq_left f.ok.valid] using u.mult_marker f e adm
  mult_baseMult f h := by
    simpa only [Mix.mult, extend, ite_eq_left f.ok.valid] using u.mult_baseMult f h

theorem copies (hc : Copies M) : Copies (extend M A) := by
  intro l m e f hf
  have ok (j : Lane a) : (Frame.mk ∅ {j}).Valid :=
    ⟨fun i hi => (Finset.notMem_empty i hi).elim, Finset.disjoint_empty_left _⟩
  simpa only [extend, ite_eq_left (ok l), ite_eq_left (ok m)] using hc e hf

end Conjectures.Bsd.RankLowerIndependentRational.PlaceLeaves
end
end

section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
   RADCOM, C13 to C15. -/

noncomputable section
namespace Conjectures.Bsd.RankLowerIndependentRational.PlaceLeaves
open Filter
open Conjectures.Bsd.SeedC03 (Coh)
open Conjectures.Bsd.SeedC03.Sheet (Cut Ob Arr Map Tensor Rectangle ProductLength)
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04 (GoodSet Box)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.MegaC14C15
open Conjectures.Bsd.MegaC14C15.Sheet (Back obBack obOrth arrBack arrFront backKit)
open Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.MegaC14C15.Endpoint.W32
open Conjectures.Bsd.MegaC14C15.Endpoint.W32.L
open Conjectures.Bsd.SpineP677
open Conjectures.Bsd.RankLowerIndependentRational.PlaceAtClose
open Conjectures.Bsd.RankLowerIndependentRational.MixStage

variable {T : Tower} {W : Coh} {a : ℕ} {gs : GaugeSpec T.E}

/- C13/Coordinates, C13/Translation and Mix/Many.
   The coordinate statements below refer to the original p709 posts. -/

open Translation
variable {d : ℕ} {i : Fin a} {p : Fin d → Post a}

theorem axes_eq (p : Fin d → Post a) :
    frames p = ⟨Finset.univ.image (fun j => (p j).z),
      Finset.univ.image (fun j => (p j).lane)⟩ := by
  apply le_antisymm
  · apply Finset.sup_le
    intro j hj
    exact ⟨Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem _ hj),
      Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem _ hj)⟩
  · have le (j) : (p j).fr ≤ frames p :=
      Finset.le_sup (f := fun l => (p l).fr) (Finset.mem_univ j)
    constructor
    · intro z hz
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
      exact (le j).1 (Finset.mem_singleton_self _)
    · intro l hl
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hl
      exact (le j).2 (Finset.mem_singleton_self _)

theorem frames_mark (p : Fin d → Post a) :
    (frames p).mark = Finset.univ.image (fun j => (p j).z) := by rw [axes_eq]

theorem frames_slots (p : Fin d → Post a) :
    (frames p).slots = Finset.univ.image (fun j => (p j).lane) := by rw [axes_eq]

theorem y_injective : Function.Injective (@y d) := by
  intro j k e
  unfold y at e
  omega

theorem card_markers (d : ℕ) : (Y d).card = d := by
  simp [Y, Finset.card_image_of_injective _ y_injective]

theorem mate_y (p : Fin d → Post a) (j : Fin d) : mate p (y j) = (p j).z :=
  y_injective.extend_apply _ _ _

theorem mate_image (p : Fin d → Post a) : (Y d).image (mate p) = (frames p).mark := by
  rw [Y, Finset.image_image, frames_mark]
  exact congrArg (Finset.image · Finset.univ) (funext fun j => mate_y p j)

theorem mark_injective (h : Spread p) : Function.Injective (fun j => (p j).z) := by
  intro j k e
  by_contra ne
  apply Finset.disjoint_left.mp (h ne).disj
    (Finset.mem_union_left _ (Finset.mem_singleton_self (p j).z))
  exact Finset.mem_union_left _ (Finset.mem_singleton.mpr e)

theorem mate_inj (hp : Spread p) : Set.InjOn (mate p) (Y d) := by
  intro j hj k hk e
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hj
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hk
  rw [mate_y, mate_y] at e
  exact congrArg y (mark_injective hp e)

theorem mate_bij (hp : Spread p) : Set.BijOn (mate p) (Y d) (frames p).mark := by
  rw [← mate_image, Finset.coe_image]
  exact (mate_inj hp).bijOn_image

theorem offset_valid {G : Type*} [Add G] (hp : Spread p) (τ : ℕ → G) :
    (Cones.Pairing.offset (Y d) (mate p) τ).Valid (Y d) (frames p).mark :=
  ⟨Finset.Subset.refl _, fun _ h => (mate_bij hp).1 h, mate_inj hp⟩

theorem offset_bij {G : Type*} [AddGroup G] (τ : ℕ → G) (n : ℕ) :
    Function.Bijective ((Cones.Pairing.offset (Y d) (mate p) τ).tag n) :=
  (Equiv.addRight (τ (mate p n))).bijective

/-- Uniformity suffices for every offset of the same pair of grids. -/
theorem law_of_uniform [W.Here] {G : Type*} [AddGroup G] {l : Cones.Loom W G}
    {Ps : GoodSet} {w A : ℚ} (hp : Spread p)
    (gen : ∀ B u, (l.net B u).Uniform B (shape p w A) len l.mult)
    (loc : ∀ B u, ∀ q ∈ Ps, ∀ r, 0 ≤ r →
      (l.locNet B u q r).Uniform B (shape p w A) W.charge (r*l.mult)) (τ : ℕ → G) :
    l.Law Ps (shape p w A) (.offset (Y d) (mate p) τ) where
  generic B u := ⟨gen B u, offset_valid hp τ, fun n _ => offset_bij τ n⟩
  loc B u {q} {r} hq hr := ⟨loc B u q hq r hr, offset_valid hp τ, fun n _ => offset_bij τ n⟩

theorem law_same [Coh.Zonal W] {M : Mix T W a} {Ps : GoodSet} {C : ℝ}
    {l : Cones.Loom W (Ec.dyadic T.E)} {w A : ℚ}
    (h : Joint gs M Ps C l p w A) :
    l.Law Ps (shape p w A) (.same (Y d) (mate p)) := by
  simpa only [Cones.Pairing.offset, Cones.Pairing.same, Pi.zero_apply, add_zero] using h.law 0

/-- In p709, spread takes care of every cross term. This leaves exactly the
    internal test of each post in the frame validity check. -/
theorem frames_valid_iff (h : Spread p) :
    (frames p).Valid ↔ ∀ j, (p j).fr.Valid := by
  constructor
  · intro v j
    have le : (p j).fr ≤ frames p := Finset.le_sup
      (f := fun k => (p k).fr) (Finset.mem_univ j)
    refine ⟨fun n hn => v.color_mark n (le.1 hn), Finset.disjoint_left.mpr ?_⟩
    intro z hz hu
    obtain ⟨l,hl,hm⟩ := Finset.mem_biUnion.mp hu
    exact Finset.disjoint_left.mp v.disj (le.1 hz) (Finset.mem_biUnion.mpr ⟨l,le.2 hl,hm⟩)
  · intro ok
    constructor
    · intro z hz
      rw [frames_mark] at hz
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
      exact (ok j).color_mark _ (Finset.mem_singleton_self _)
    · apply Finset.disjoint_left.mpr
      intro z hz hu
      rw [frames_mark] at hz
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
      rw [Frame.aux,frames_slots] at hu
      obtain ⟨l,hl,hm⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hl
      have hu' : (p j).z ∈ (p k).fr.aux :=
        Finset.mem_biUnion.mpr ⟨_, Finset.mem_singleton_self _, hm⟩
      have hj : (p j).z ∈ (p j).fr.mark := Finset.mem_singleton_self _
      by_cases e : j = k
      · subst k
        exact Finset.disjoint_left.mp (ok j).disj hj hu'
      · exact Finset.disjoint_left.mp (h e).disj
          (Finset.mem_union_left _ hj) (Finset.mem_union_right _ hu')

/- Strengthen the disjoint family construction in S3V_69Returns
   by retaining its internal validity estimate. -/
theorem fresh_valid_posts (i : Fin a) (s : Finset ℕ) (d : ℕ) :
    ∃ k : Fin d → Post a, Translation.PostsOK k i ∧
      (∀ j, (k j).fr.Valid) ∧ ∀ j, Disjoint s (k j).fr.axes := by
  let n := s.sup id + 1
  let ix (j : Fin d) := n + j.val
  let addr (j : Fin d) := a * (n + d + j.val) + i.val
  let k (j : Fin d) : Post a := ⟨ix j, i, n + d + j.val⟩
  have bounds (j : Fin d) : n ≤ ix j ∧ ix j < n+d ∧ n+d ≤ addr j := by
    have b := Nat.le_mul_of_pos_left (n+d+j.val) i.pos
    unfold ix addr
    omega
  have cells (j : Fin d) {x : ℕ} (hx : x ∈ (k j).fr.axes) :
      x = 8 * ix j ∨ (8 * addr j < x ∧ x ≤ 8 * addr j + 8) := by
    simp only [k, Post.fr, Frame.axes, Frame.unary, Frame.aux, muSupp, Finset.mem_union,
      Finset.mem_singleton, Finset.mem_biUnion, Finset.mem_image] at hx
    rcases hx with hx | ⟨l, hl, z, _, hz⟩
    · exact Or.inl hx
    · subst l
      change 8 * addr j + 2 * z.val + 2 = x at hz
      right
      omega
  refine ⟨k, ⟨?_, fun _ => rfl⟩, ?_, ?_⟩
  · intro j l ne
    refine ⟨Finset.disjoint_left.mpr ?_⟩
    intro x hx hy
    have hi : ix j ≠ ix l := fun h => ne (Fin.ext (Nat.add_left_cancel h))
    have ha : addr j ≠ addr l := fun h =>
      ne (Fin.ext (Nat.add_left_cancel (Nat.mul_left_cancel i.pos (Nat.add_right_cancel h))))
    have bj := bounds j
    have bl := bounds l
    rcases cells j hx with e | e <;> rcases cells l hy with f | f <;> omega
  · intro j
    apply (post_valid_iff _).mpr
    change ix j ≠ addr j + 1
    have := bounds j
    omega
  · intro j
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    have h : x < n := Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)
    have bj := bounds j
    rcases cells j hy with e | e <;> omega


theorem exists_coordinates (i : Fin a) (s : Finset ℕ) (d : ℕ) :
    ∃ k : Fin d → Post a, PostsOK k i ∧ (frames k).Valid ∧
      Disjoint (s ∪ Y d ∪ {va}) (frames k).axes ∧
      Set.BijOn (mate k) (Y d) (frames k).mark := by
  obtain ⟨k,h,ok,away⟩ := fresh_valid_posts i (s ∪ Y d ∪ {va}) d
  refine ⟨k,h,(frames_valid_iff h.spread).mpr ok,?_,mate_bij h.spread⟩
  refine Finset.disjoint_left.mpr ?_
  intro z hz hu
  rw [Frame.axes,Frame.aux,frames_mark,frames_slots] at hu
  rcases Finset.mem_union.mp hu with hm | ha
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hm
    exact Finset.disjoint_left.mp (away j) hz
      (Finset.mem_union_left _ (Finset.mem_singleton_self _))
  · obtain ⟨l,hl,hm⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hl
    exact Finset.disjoint_left.mp (away j) hz
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_,Finset.mem_singleton_self _,hm⟩))

end Conjectures.Bsd.RankLowerIndependentRational.PlaceLeaves
end
end

section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
   RADCOM, C13 to C15. -/

noncomputable section
namespace Conjectures.Bsd.RankLowerIndependentRational.PlaceLeaves
open Filter
open Conjectures.Bsd.SeedC03 (Coh)
open Conjectures.Bsd.SeedC03.Sheet (Cut Ob Arr Map Tensor Rectangle ProductLength)
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04 (GoodSet Box)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.MegaC14C15
open Conjectures.Bsd.MegaC14C15.Sheet (Back obBack obOrth arrBack arrFront backKit)
open Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.MegaC14C15.Endpoint.W32
open Conjectures.Bsd.MegaC14C15.Endpoint.W32.L
open Conjectures.Bsd.SpineP677
open Conjectures.Bsd.RankLowerIndependentRational.PlaceAtClose
open Conjectures.Bsd.RankLowerIndependentRational.MixStage

variable {T : Tower} {W : Coh} {a : ℕ} {gs : GaugeSpec T.E}

/- C13/Coordinates. The auxiliary axes of the two imported modules
   are compared on the same horizontal posts and vertical markers. -/
open Translation
open Conjectures.Bsd.SeedC10C13.C13 (Marks)
open Conjectures.Bsd.SeedC10C13.Mix (μ μ_inj)

variable {d : ℕ} {p : Fin d → Post a}

theorem aux_mem (p : Fin d → Post a) (j : Fin d) (k : Fin 4) :
    mu (p j).lane k ∈ (frames p).aux := by
  rw [Frame.aux,frames_slots]
  exact Finset.mem_biUnion.mpr
    ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ j),Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩

theorem lanes_injective (hp : Spread p) : Function.Injective (fun j => (p j).lane) := by
  intro i j e
  by_contra ne
  have mem (k : Fin d) : mu (p k).lane 0 ∈ (p k).fr.axes :=
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨_,Finset.mem_singleton_self _,Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩)
  apply Finset.disjoint_left.mp (hp ne).disj (mem i)
  change (p i).lane = (p j).lane at e
  rw [e]
  exact mem j

theorem mu_injective {l t : Lane a} {j k : Fin 4} (h : mu l j = mu t k) :
    l = t ∧ j = k := by
  unfold mu at h
  have e : a * l.2 + l.1.val = a * t.2 + t.1.val := by omega
  have le (u v : Lane a) (he : a * u.2 + u.1.val = a * v.2 + v.1.val) : v.2 ≤ u.2 := by
    by_contra! lt
    have ineq := Nat.mul_le_mul_left a (Nat.succ_le_of_lt lt)
    rw [Nat.mul_succ] at ineq
    omega
  have e₂ := le_antisymm (le t l e.symm) (le l t e)
  rw [e₂] at e
  exact ⟨Prod.ext (Fin.ext (Nat.add_left_cancel e)) e₂, Fin.ext (by omega)⟩

set_option maxHeartbeats 1000000 in
theorem marks_criterion (hp : Spread p) (f : Fin d → Fin 4 → ℕ)
    (hinj : Function.Injective (Function.uncurry f))
    (hcol : ∀ j k, SeedC03.color (f j k) = .E) :
    (Marks.mk y (fun j => (p j).z) va f).Valid ↔
      (∀ (i : Fin d) j k, y i ≠ f j k) ∧ (∀ j k, va ≠ f j k) ∧
      (∀ i j k, (p i).z ≠ f j k) := by
  let m := Marks.mk y (fun j => (p j).z) va f
  have mem (j k) : f j k ∈ m.refs :=
    Finset.mem_image_of_mem (Function.uncurry f) (Finset.mem_univ (j,k))
  constructor
  · intro ok
    refine ⟨fun i j k => ?_,fun j k e => ok.notMem (e.symm ▸ mem j k),fun i j k => ?_⟩
    · intro e
      apply Finset.disjoint_left.mp ok.disjoint
        (Finset.mem_union_left _ (Finset.mem_image_of_mem y (Finset.mem_univ i)))
      rw [e]
      exact Finset.mem_union_right _ (mem j k)
    · intro e
      apply Finset.disjoint_left.mp ok.disjoint
        (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun l => (p l).z) (Finset.mem_univ i)))
      rw [e]
      exact Finset.mem_union_right _ (mem j k)
  · rintro ⟨hy,hv,hz⟩
    refine ⟨y_injective,mark_injective hp,?_,hinj,?_,?_,?_⟩
    · apply Finset.disjoint_left.mpr
      intro n hn en
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨j,_,e⟩ := Finset.mem_image.mp en
      change (p j).z = y i at e
      unfold Post.z xi y at e
      omega
    · intro h
      obtain ⟨⟨j,k⟩,_,e⟩ := Finset.mem_image.mp h
      exact hv j k e.symm
    · apply Finset.disjoint_left.mpr
      intro n hn en
      simp only [Marks.markers,Marks.Ys,Marks.Zs,Marks.free,Marks.refs,
        Finset.mem_union,Finset.mem_image,Finset.mem_singleton] at hn en
      rcases hn with ⟨i,_,rfl⟩ | ⟨i,_,rfl⟩ <;> rcases en with e | ⟨⟨j,k⟩,_,e⟩
      · unfold y va at e
        omega
      · exact hy i j k e.symm
      · unfold Post.z xi va at e
        omega
      · exact hz i j k e.symm
    · intro n hn
      simp only [Marks.all,Marks.markers,Marks.Ys,Marks.Zs,Marks.free,Marks.refs,
        Finset.mem_union,Finset.mem_image,Finset.mem_singleton] at hn
      rcases hn with (⟨i,_,rfl⟩ | ⟨i,_,rfl⟩) | (rfl | ⟨⟨j,k⟩,_,rfl⟩)
      · unfold SeedC03.color y
        exact ite_eq_left (by omega)
      · unfold SeedC03.color Post.z xi
        exact ite_eq_left (by omega)
      · decide
      · exact hcol j k

/-- The upstream mark theorem holds with the merged C10 to C13 encoding
    on all spread families of the actual p709 posts. -/
theorem marks_valid (hp : Spread p) :
    (Marks.mk y (fun j => (p j).z) va (fun j => μ (p j).lane)).Valid := by
  refine (marks_criterion hp _ ?_ (fun j k => SeedC10C13.Mix.color_μ _ _)).mpr ?_
  · rintro ⟨i,r⟩ ⟨j,s⟩ e
    exact Prod.ext (lanes_injective hp (μ_inj.mp e).1) (μ_inj.mp e).2
  · refine ⟨?_,?_,?_⟩
    · intro i j k
      unfold y μ
      omega
    · intro j k
      unfold va μ
      omega
    · intro i j k
      exact SeedC10C13.Mix.ξ_ne_μ _ _ _

/-- Exact simultaneous coordinate test using the auxiliary axes actually
    referenced by the mixed frame and its incidence matrix. -/
theorem pinned_valid_iff (hp : Spread p) :
    (Marks.mk y (fun j => (p j).z) va (fun j => mu (p j).lane)).Valid ↔
      (frames p).Valid ∧ (∀ j, d ≤ a * (p j).lane.2 + (p j).lane.1.val) := by
  have inj : Function.Injective (Function.uncurry (fun j => mu (p j).lane)) := by
    rintro ⟨i,r⟩ ⟨j,s⟩ e
    exact Prod.ext (lanes_injective hp (mu_injective e).1) (mu_injective e).2
  have col (i : Fin d) (j : Fin 4) : SeedC03.color (mu (p i).lane j) = .E := by
    unfold SeedC03.color mu
    exact ite_eq_left (by omega)
  rw [marks_criterion hp _ inj col]
  constructor
  · rintro ⟨hy,_,hz⟩
    constructor
    · apply (frames_valid_iff hp).mpr
      intro i
      apply (post_valid_iff _).mpr
      intro e
      apply hz i i 3
      simp only [Post.z,xi,mu,e]
      omega
    · intro j
      by_contra! h
      apply hy ⟨_,h⟩ j 1
      simp only [y,mu]
      omega
  · rintro ⟨ok,h⟩
    refine ⟨?_,?_,?_⟩
    · intro i j k
      have := h j
      unfold y mu
      omega
    · intro j k
      have hd := j.isLt
      have := h j
      unfold va mu
      omega
    · intro i j k eq
      have hi : (p i).z ∈ (frames p).mark := by
        rw [frames_mark]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      rw [eq] at hi
      exact Finset.disjoint_left.mp ok.disj hi (aux_mem p j k)


/-- Simultaneous validity for both coordinate conventions with arbitrary
    additional finite exclusions, on a common family in direction i. -/
theorem exists_valid_marks (i : Fin a) (s : Finset ℕ) (d : ℕ) :
    ∃ k : Fin d → Post a, PostsOK k i ∧ (frames k).Valid ∧
      Disjoint (s ∪ Y d ∪ {va}) (frames k).axes ∧
      Set.BijOn (mate k) (Y d) (frames k).mark ∧
      (Marks.mk y (fun j => (k j).z) va (fun j => μ (k j).lane)).Valid ∧
      (Marks.mk y (fun j => (k j).z) va (fun j => mu (k j).lane)).Valid := by
  obtain ⟨k,ok,v,away,bij⟩ := exists_coordinates i s d
  refine ⟨k,ok,v,away,bij,marks_valid ok.spread,
    (pinned_valid_iff ok.spread).mpr ⟨v,?_⟩⟩
  intro j
  by_contra! h
  have e : mu (k j).lane 1 = y (d := d) ⟨_,h⟩ := by
    simp only [mu,y]
    omega
  have hm : mu (k j).lane 1 ∈ Y d :=
    Finset.mem_image.mpr ⟨_,Finset.mem_univ _,e.symm⟩
  exact Finset.disjoint_left.mp away
    (Finset.mem_union_left _ (Finset.mem_union_right _ hm))
    (Finset.mem_union_right _ (aux_mem k j 1))

end Conjectures.Bsd.RankLowerIndependentRational.PlaceLeaves
end
end

section
/- SPDX-License-Identifier: Apache-2.0 Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
   RADCOM/C03/Loc/Reduction, C14/Back, C14/Returns and C15/Propagation.
   The reduction and charge lemmas through charge use the p709 compatible
   arguments of S3V_69Bar. The single marker calculation follows
   Mix/PacketLength and the rational wall argument follows Mix/RatPacket.
   The length estimates apply to the two different gap conventions. -/

noncomputable section
namespace Conjectures.Bsd.RankLowerIndependentRational.SupplyPrices
open Filter
open Conjectures.Bsd.SeedC03 (Coh)
open Conjectures.Bsd.SeedC03.Sheet (Cut)
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.MegaC14C15
open Conjectures.Bsd.MegaC14C15.Sheet (Back)
open Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.MegaC14C15.LitMult
open Conjectures.Bsd.SeedC03.Sheet (Map Ob Arr Rectangle ProductLength)
open Conjectures.Bsd.MegaC14C15.Sheet (backKit obOrth obPerp obBack)
variable {W : Coh} {v : W.Place} {h : ℝ} {A : W.C.Ob}
private theorem im (f : W.C.Arr) : W.η.cut f.im = (W.η.arr f).im := by
  have e := Map.PP.map (F := W.η) f f.src.full (Map.Total.all _) (Map.Total.all _) le_rfl
  rw [Map.PP.full _ (Map.Total.all _), ← W.η.src_arr] at e
  exact e

private theorem ker (f : W.C.Arr) : W.η.cut f.ker = (W.η.arr f).ker := by
  have e := Map.PP.comap (F := W.η) f ⊥ (Map.Total.all _) (Map.Total.all _) bot_le
  rw [Map.PP.bot] at e
  exact e

private theorem band_tor {B : W.C.Ob} (hAB : W.Below A B) : W.Tor (W.band A B) := by
  have e : W.η.arr (W.incl A B) = (W.η.ob A).id := by
    unfold SeedC03.Coh.incl SeedC03.Coh.lift
    rw [dite_eq_left hAB.toIntegral]
    exact hAB.lift.choose_spec.2
  have onB : (W.incl A B).tgt = B := by
    unfold SeedC03.Coh.incl SeedC03.Coh.lift
    rw [dite_eq_left hAB.toIntegral]
    exact hAB.lift.choose_spec.1.tgt
  have small : (W.incl A B).im ≤ B.full := by
    have l := (W.incl A B).im_le_full
    rwa [onB] at l
  let f := B.proj (W.incl A B).im
  have ep : (W.η.arr f).im = (W.η.ob (W.band A B)).full := by
    rw [← im, show f.im = f.tgt.full from Ob.epi_proj B _]
    exact Map.PP.full (F := W.η) _ (Map.Total.all _)
  have k : (W.η.arr f).ker = (W.η.arr f).src.full := by
    rw [← ker, show f.ker = (W.incl A B).im from Ob.ker_proj small, im, e, Ob.im_id,
      W.η.src_arr, show f.src = B from Ob.src_proj B _]
    exact congrArg Ob.full hAB.on.tgt
  have eq := Arr.len_add_ker (W.η.arr f)
  change len (W.η.arr f).im + len (W.η.arr f).ker = len (W.η.arr f).src.full at eq
  rw [ep,k] at eq
  exact add_right_cancel (eq.trans (zero_add _).symm)

theorem tor_red [W.Strict] (v : W.Place) (hp : 0 ≤ h) (A : W.C.Ob) : W.Tor (v.red h A) := by
  have below : W.Below (v.line (-h)) 1 := by
    rw [← v.zero]
    exact v.mono (neg_nonpos.mpr hp)
  have hz : len (W.η.ob (v.tape h)).full = 0 := band_tor below
  have eq : W.η.ob (v.tape h * A) = W.η.ob (v.tape h) * W.η.ob A := by
    have onPair := W.η.splits.split_on (v.tape h) A
    rw [show W.η.splits.split (v.tape h) A = (W.η.ob (v.tape h) * W.η.ob A).id from
      Map.StrictMul.split_id (F := W.η) _ _ (Map.Total.all _) (Map.Total.all _)] at onPair
    exact onPair.src.symm
  change len (W.η.ob (v.tape h * A)).full = 0
  rw [eq, Rectangle.full_mul, ProductLength.len_mul le_rfl le_rfl, hz, zero_mul]

private theorem mass_orth {X : (Back W.C).Cut} (le : X ≤ (obBack A).full) :
    Coh.bmass W X = W.d A - W.charge (obOrth A X) := by
  have L := WavebC14BackRules.mirror_laws W.C
  have e := (L.perp_orth A X).trans (inf_eq_left.mpr le)
  refine (congrArg (fun Z : (Back W.C).Cut => Coh.bmass W Z) e).symm.trans ?_
  exact L.charge_perp W.charge (L.orth_le A X)

theorem mono [W.Strict] [W.TorComplete] (hp : 0 ≤ h)
    {X Y : (Back W.C).Cut} (small : X ≤ Y) (le : Y ≤ (Coh.Place.bred v h A).full) :
    Coh.bmass W X ≤ Coh.bmass W Y := by
  have L := WavebC14BackRules.mirror_laws W.C
  rw [mass_orth (A := v.red h A) (small.trans le), mass_orth (A := v.red h A) le]
  have st := (SeedC03.Coh.TorComplete.completeOn (tor_red v hp A)).strict
  exact sub_le_sub_left (StrictMonoOn.monotoneOn st (L.orth_le _ Y) (L.orth_le _ X) (L.orth_anti _ small)) _

theorem bar_le (v : W.Place) (h : ℝ) (A : W.C.Ob) (X : (Back W.G).Cut) :
    Coh.Place.bar v h A X ≤ (Coh.Place.bred v h A).full :=
  (WavebC14BackRules.mirror_laws W.C).perp_le _ _

theorem charge (ev : v.Extended) (wt : v.weight = 1) (hp : 0 ≤ h) {X : (Back W.G).Cut} (host : Coh.BHost W A X) :
    Coh.bmass W (Coh.Place.bar v h A X) = W.d (v.red h A) - h * (W.r A - len X) := by
  have g := WavebC14BackRules.mirror_laws W.G
  have b : W.Host A (obOrth (W.η.ob A) X) := ⟨host.bundle,g.orth_le _ _⟩
  have e := (g.perp_orth (W.η.ob A) X).trans (inf_eq_left.mpr host.le)
  have eq := (congrArg (fun Z : (Back W.G).Cut => len Z) e).symm.trans (g.len_perp (g.orth_le _ _))
  change len X = W.r A - len (obOrth (W.η.ob A) X) at eq
  have l : len (obOrth (W.η.ob A) X) = W.r A - len X := by linarith only [eq]
  refine ((WavebC14BackRules.mirror_laws W.C).charge_perp W.charge (ev.spec_le hp b)).trans ?_
  rw [ev.charge_spec hp b, wt, one_mul, l]
  rfl
open Conjectures.Bsd.RankLowerIndependentRational.MixStage
open Conjectures.Bsd.RankLowerIndependentRational.PlaceAtClose
open Conjectures.Bsd.MegaC14C15.Endpoint.W32
open Conjectures.Bsd.MegaC14C15.Endpoint.W32.L
open Conjectures.Bsd.SeedC04 (GoodSet)
open Conjectures.Bsd.SpineP677
section LocalLengths
variable {U V : (Back W.G).Cut}
/-- The common term in the two specializations cancels at the same place.
    No absolute formula for the degree of the reduction is needed. -/
theorem bar_difference (ev : v.Extended) (wt : v.weight = 1) (hh : 0 ≤ h)
    (u : Coh.BHost W A U) (b : Coh.BHost W A V) :
    Coh.bmass W (Coh.Place.bar v h A U) - Coh.bmass W (Coh.Place.bar v h A V) = h * (len U - len V) := by
  rw [charge ev wt hh u, charge ev wt hh b]
  ring

/-- Express the symmetric convention in terms of the directed estimate
    used by propagation and the actual difference of generic lengths. -/
theorem two_directions (ev : v.Extended) (wt : v.weight = 1) (hh : 0 ≤ h)
    (u : Coh.BHost W A U) (b : Coh.BHost W A V) : let X := Coh.Place.bar v h A U
    let Y := Coh.Place.bar v h A V
    Coh.bmass W (X ⊔ Y) - Coh.bmass W (X ⊓ Y) = 2 * (Coh.bmass W).gap X Y + h * (len V - len U) := by
  intro X Y
  have diff := bar_difference ev wt hh b u
  change Coh.bmass W Y - Coh.bmass W X = _ at diff
  change _ = 2 * (Coh.bmass W X - Coh.bmass W (X ⊓ Y)) + _
  linarith only [diff, (Coh.bmass W).val X Y]
variable [W.Strict] [W.TorComplete]
/-- A lower estimate for the directed loss, valid also for an empty packet. -/
theorem length_le_gap (ev : v.Extended) (wt : v.weight = 1) (hh : 0 ≤ h)
    (u : Coh.BHost W A U) (b : Coh.BHost W A V) : h * (len U - len V) ≤ (Coh.bmass W).gap
      (Coh.Place.bar v h A U) (Coh.Place.bar v h A V) := by
  rw [← bar_difference ev wt hh u b]
  exact sub_le_sub_left (mono hh inf_le_right (bar_le v h A V)) _

theorem gap_le_total (v : W.Place) (hh : 0 ≤ h) (A : W.C.Ob) (U V : (Back W.G).Cut) :
    let X := Coh.Place.bar v h A U
    let Y := Coh.Place.bar v h A V
    (Coh.bmass W).gap X Y ≤ Coh.bmass W (X ⊔ Y) - Coh.bmass W (X ⊓ Y) := by
  intro X Y
  exact sub_le_sub_right (mono hh le_sup_left (sup_le (bar_le v h A U) (bar_le v h A V))) _

/-- Every directed loss budget below one forces the packet to retain a
    fixed fraction of the length of the chosen cut. -/
theorem retained (ev : v.Extended) (wt : v.weight = 1) (hh : 0 < h)
    (u : Coh.BHost W A U) (b : Coh.BHost W A V) {ε : ℝ}
    (bill : (Coh.bmass W).gap (Coh.Place.bar v h A U) (Coh.Place.bar v h A V) ≤ ε * (h * len U)) :
    (1-ε) * len U ≤ len V := by
  have d := (length_le_gap ev wt hh.le u b).trans bill
  apply le_of_mul_le_mul_left _ hh
  linarith only [d]

theorem packet_window (ev : v.Extended) (wt : v.weight = 1) (hh : 0 < h)
    (u : Coh.BHost W A U) (b : Coh.BHost W A V) {ε : ℝ} (bill : let X := Coh.Place.bar v h A U
            let Y := Coh.Place.bar v h A V
            Coh.bmass W (X ⊔ Y) - Coh.bmass W (X ⊓ Y) ≤ ε * (h * len U)) :
    (1-ε) * len U ≤ len V ∧ len V ≤ (1+ε) * len U := by
  refine ⟨retained ev wt hh u b ((gap_le_total v hh.le A U V).trans bill), ?_⟩
  have d := (length_le_gap ev wt hh.le b u).trans (gap_le_total v hh.le A V U)
  rw [sup_comm, inf_comm] at d
  have m := d.trans bill
  apply le_of_mul_le_mul_left _ hh
  linarith only [m]
end LocalLengths
variable {T : Tower} {a : ℕ} {gs : GaugeSpec T.E} {M : Mix T W a}
  {c w : ℚ} {p : Post a} {R r : ℝ} {U : (Back W.G).Cut}

theorem origin_host (gs : GaugeSpec T.E) (r : ℝ) (u : W.Bundle (M.host c p w)) :
    Coh.BHost W (M.host c p w) (M.origin gs c p w r) :=
  ⟨u, (WavebC14BackRules.mirror_laws W.G).perp_le _ _⟩

/-- A nonzero origin uses an actual allowed rational wall. -/
theorem origin_fits (nz : M.origin gs c p w r ≠ ⊥) : ∃ s : ℚ, 0 ≤ s ∧ (s : ℝ) ≤ r ∧
      p.fr.Fits (w • p.ray c) (s • (QMat.unitRow p.z).sq) := by
  by_contra empty
  let Q := w • p.ray c
  let e := QMat.unitRow p.z
  let P : Ec.dyadic T.E := 0
  have noWalls : ((fun s : {s : ℚ // 0 ≤ s ∧ (s : ℝ) ≤ r ∧ p.fr.Fits Q (s • e.sq)} =>
        (M.wallMult gs p.fr Q e P s.val).im) '' Set.univ) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨s,_,_⟩
    exact empty ⟨s.val, s.property⟩
  have full : M.packet gs p.fr Q e P r = (W.η.ob (M.obj p.fr Q)).full := by
    rw [Mix.packet, noWalls]
    rw [insert_empty_eq]
    let Z := (W.η.ob (M.obj p.fr Q)).full
    have h : IsGLB ({Z} : Set W.G.Cut) (sInf ({Z} : Set W.G.Cut)) := Classical.epsilon_spec ⟨Z, isGLB_singleton⟩
    exact h.unique isGLB_singleton
  apply nz
  change obPerp (W.η.ob (M.obj p.fr Q)) (M.packet gs p.fr Q e P r) = ⊥
  rw [full]
  exact (WavebC14BackRules.mirror_laws W.G).toLaws.perp_full _

theorem valid_of_length (pos : 0 < len (M.origin gs c p w r)) : p.fr.Valid := by
  have nz : M.origin gs c p w r ≠ ⊥ := by
    intro eq
    rw [eq, Cut.len_bot] at pos
    exact (lt_irrefl _) pos
  obtain ⟨_,_,_,fit⟩ := origin_fits nz
  exact fit.ok.valid

section Detection
theorem precision_lt_one : returnPrecision < 1 := by
  rw [returnPrecision, show 300 = 100+100+100 from rfl, pow_add, pow_add]
  norm_num
variable [W.Strict] [W.TorComplete]
/-- The return at a positive scale sees a packet of nearly the same length
    as the supplied nonzero regular cut, on both sides. -/
theorem return_lengths (ev : v.Extended) (wt : v.weight = 1) (pos : 0 < R) (ret : M.Return gs v R c p w U) :
    (1-returnPrecision) * len U ≤ len (M.origin gs c p w (returnPrecision*w)) ∧
    len (M.origin gs c p w (returnPrecision*w)) ≤ (1+returnPrecision) * len U := by
  have hw : 0 < (w : ℝ) := by exact_mod_cast ret.pos
  exact packet_window ev wt (mul_pos pos hw) ret.toBHost (origin_host gs _ ret.bundle) ret.gap

set_option maxRecDepth 4096 in
theorem valid_of_return (ev : v.Extended) (wt : v.weight = 1) (pos : 0 < R)
    (ret : M.Return gs v R c p w U) : p.fr.Valid := by
  have hu := strictMono_len (bot_lt_iff_ne_bot.mpr ret.ne_bot)
  rw [Cut.len_bot] at hu
  exact valid_of_length ((mul_pos (sub_pos.mpr precision_lt_one) hu).trans_le (return_lengths ev wt pos ret).1)

set_option maxRecDepth 4096 in
/-- Read a single signed echo before choosing an integer direction. -/
theorem valid_of_output (ev : v.Extended) (wt : v.weight = 1) {time : ℝ} (ht : 0 < time) (hw : 0 < w)
    (out : Detect.Output gs M v time w p c) : p.fr.Valid := by
  obtain ⟨_,_,ret⟩ := Detect.read_return hw out
  have hp : 0 < (w:ℝ) := by exact_mod_cast hw
  exact valid_of_return ev wt (div_pos ht hp) ret

/-- At every requested post the universal supply forces an actual fit,
    including when the post was selected before the scale and center. -/
theorem valid_of_supply (ev : v.Extended) (wt : v.weight = 1)
    (supply : Detect.SignedSupply gs M v) (x : Post a) : x.fr.Valid := by
  obtain ⟨R,hR,c,ret⟩ := Detect.simultaneous supply 0 (fun _ => x)
  obtain ⟨w,U,r⟩ := (ret x.lane.1).2
  exact valid_of_return ev wt hR r
end Detection

/-- A fixed lane contains a post in which the marker coincides with
    the fourth auxiliary coordinate. The post may be chosen past any given finite set of other axes. -/
theorem fresh_coincidence (i : Fin a) (s : Finset ℕ) :
    ∃ x : Post a, x.lane.1 = i ∧ Disjoint x.fr.axes s ∧ ¬ x.fr.Valid := by
  let n := s.sup id + 1
  let t := a*n + i.val
  let x : Post a := ⟨t+1, (i,n)⟩
  have hi : n ≤ t := (Nat.le_mul_of_pos_left n i.pos).trans (Nat.le_add_right _ _)
  have eq : mu (i,n) 3 = xi (t+1) := by
    change 8*t + 2*3 + 2 = 8*(t+1)
    omega
  refine ⟨x,rfl, Finset.disjoint_left.mpr ?_, ?_⟩
  · intro y hy hs
    have lt : y < n := Nat.lt_succ_of_le (Finset.le_sup (f := id) hs)
    simp only [x, Post.fr, Frame.axes, Frame.aux, Frame.unary, muSupp, Finset.mem_union,
      Finset.mem_singleton, Finset.mem_biUnion, Finset.mem_image] at hy
    rcases hy with e | ⟨l,hl,j,_,e⟩
    · change y = 8*(t+1) at e
      omega
    · subst l
      change 8*t + 2*j.val + 2 = y at e
      omega
  · intro ok
    apply Finset.disjoint_left.mp ok.disj (Finset.mem_singleton_self (xi (t+1)))
    exact Finset.mem_biUnion.mpr ⟨(i,n), Finset.mem_singleton_self _,
      Finset.mem_image.mpr ⟨3,Finset.mem_univ _,eq⟩⟩

theorem twin_coincidence (x : Post a) : ∃ y, Post.Twin y x ∧ ¬ y.fr.Valid := by
  obtain ⟨y,eq,disj,bad⟩ := fresh_coincidence x.lane.1 x.fr.axes
  exact ⟨y,⟨⟨disj⟩,eq⟩,bad⟩

theorem supply_dimension [W.Strict] [W.TorComplete] (ev : v.Extended)
    (wt : v.weight = 1) (supply : Detect.SignedSupply gs M v) : a = 0 := by
  by_contra hn
  obtain ⟨x,_,_,bad⟩ := fresh_coincidence ⟨0,Nat.pos_of_ne_zero hn⟩ ∅
  exact bad (valid_of_supply ev wt supply x)

section Pricing
variable [Coh.Zonal W] [W.TorComplete] {S : Market gs M}
/-- The directed price law alone gives a positive lower bound on the
    length of the origin at any twin, without invoking comparison targets. -/
theorem offer_retained (P : S.Prices) (tw : p.Twin S.r) (hw : 0 < w) (far : S.b ≤ Market.δ*w) :
    (1-1/10^27) * (Market.β/2*w) ≤ len (M.origin gs S.c p w (1/10^8*w)) := by
  obtain ⟨reg,_,_,gap⟩ := P.forward_offer tw hw far
  have pos := S.pos
  have hh : 0 < 1/10^13 * S.R * w := by positivity
  have le : 0 ≤ (1:ℝ)-1/10^27 := by norm_num
  exact (mul_le_mul_of_nonneg_left (P.offer_rank tw hw far) le).trans
    (retained S.ext S.weight hh reg.toBHost (origin_host gs _ reg.bundle) gap)

theorem valid_of_offer (P : S.Prices) (tw : p.Twin S.r) : p.fr.Valid := by
  have hw := S.pos_width (N := S.base) le_rfl
  have hb := Market.β_pos
  have h : (0:ℝ) < 1-1/10^27 := by norm_num
  exact valid_of_length ((mul_pos h (by positivity)).trans_le (offer_retained P tw hw (S.far le_rfl)))

theorem prices_empty (S : Market gs M) : IsEmpty S.Prices := by
  obtain ⟨y,tw,bad⟩ := twin_coincidence S.r
  exact ⟨fun P => bad (valid_of_offer P tw)⟩

theorem prices_iff_empty : Market.HasPrices gs M ↔ IsEmpty (Market gs M) := by
  constructor
  · intro prices
    refine ⟨fun S => ?_⟩
    obtain ⟨P,_⟩ := prices S
    exact (prices_empty S).false P
  · intro empty S
    exact (empty.false S).elim
end Pricing

section OneMarker
/- The following positive calculation uses only the energy of an actual
   valid post. It keeps the auxiliary axes in the ambient form. Only the
   restriction to the singleton marker is scalar. -/
open scoped Quaternion
theorem marker_mem (x : Post a) : x.z ∈ x.fr.axes :=
  Finset.mem_union_left _ (Finset.mem_singleton_self _)

theorem aux_mem (x : Post a) : x.u ∈ x.fr.aux :=
  Finset.mem_biUnion.mpr ⟨x.lane, Finset.mem_singleton_self _, Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩⟩

theorem center_width (x : Post a) (c : ℚ) : (x.ray c).Width x.fr.axes := by
  let v := QMat.unitRow x.z - c • QMat.unitRow x.u
  have ray : v.Ray .E := by
    have m := QMat.Graded.unitRow (K := Color.coeff) (c := color) x.z
    have u := QMat.Graded.unitRow (K := Color.coeff) (c := color) x.u
    have hm : color x.z = .E := by
      unfold color Post.z xi
      exact ite_eq_left (by omega)
    have hu : color x.u = .E := by
      unfold color Post.u mu
      exact ite_eq_left (by omega)
    rw [hm] at m
    rw [hu] at u
    exact m.sub (u.rat_smul c)
  have col : v.Cols x.fr.axes := by
    intro i j nz
    by_contra off
    have hz : j ≠ x.z := fun e => off (e.symm ▸ marker_mem x)
    have hu : j ≠ x.u := fun e => off (e.symm ▸ Finset.mem_union_right _ (aux_mem x))
    apply nz
    simp [v,QMat.sub_apply,QMat.rat_smul_apply,QMat.unitRow,QMat.single_apply,hz,hu]
  exact ⟨ray.sq, col.adj.mul v, col.mul v.adj⟩

theorem ray_marker (x : Post a) (c : ℚ) : (x.ray c).restr x.fr.mark = (1 : HMat x.fr.mark) := by
  have eq : x.z ≠ x.u := by
    simp only [Post.z,Post.u,xi,mu]
    omega
  have diag : (QMat.unitRow x.z).sq.restr x.fr.mark = (1 : HMat x.fr.mark) := by
    rw [QMat.sq_unitRow]
    exact HMat.restr_diagId _
  rw [← diag]
  apply HMat.ext
  apply QMat.ext
  intro i j
  rw [HMat.restr_apply, HMat.restr_apply]
  have hi : i.val = x.z := Finset.mem_singleton.mp i.property
  have hj : j.val = x.z := Finset.mem_singleton.mp j.property
  rw [hi,hj]
  change (x.ray c).mat x.z x.z = (QMat.unitRow x.z).sq.mat x.z x.z
  rw [Post.ray, squareEntry, squareEntry, QMat.sub_apply, QMat.rat_smul_apply]
  simp [QMat.unitRow, QMat.single_apply, eq]

theorem marker_restriction (x : Post a) (c w s : ℚ) : (w • x.ray c - s • x.sq).restr x.fr.mark =
      ((w : ℝ) - s) • (1 : HMat x.fr.mark) := by
  have diag : x.sq.restr x.fr.mark = (1 : HMat x.fr.mark) := by
    rw [Post.sq,QMat.sq_unitRow]
    exact HMat.restr_diagId _
  rw [HMat.sub_restr, ← Rat.cast_smul_eq_qsmul ℝ w, ← Rat.cast_smul_eq_qsmul ℝ s,
    HMat.smul_restr, HMat.smul_restr, ray_marker, diag, sub_smul]

theorem ok_shortened (ok : p.fr.Valid) (c : ℚ) {s : ℚ} (hs : s < w) : p.fr.OK (w • p.ray c - s • p.sq) := by
  refine ⟨ok, ((center_width p c).rat_smul w).sub ?_, ?_⟩
  · rw [Post.sq, QMat.sq_unitRow]
    exact ((HMat.Width.diagId _).mono (Finset.singleton_subset_iff.mpr (marker_mem p))).rat_smul _
  · apply HMat.posDef_restr_iff.mp
    rw [marker_restriction]
    have ht : 0 < (w : ℝ) - s := sub_pos.mpr (by exact_mod_cast hs)
    rw [← HMat.restr_diagId p.fr.mark, ← HMat.smul_restr]
    exact ((HMat.posDefOn_diagId _).smul ht).restr

theorem ok_ray (ok : p.fr.Valid) (c : ℚ) (hw : 0 < w) : p.fr.OK (w • p.ray c) := by
  simpa only [zero_smul, sub_zero] using ok_shortened ok c hw

theorem fits_wall (ok : p.fr.Valid) (c : ℚ) (hw : 0 < w) {s : ℚ} (hs : s < w) :
    p.fr.Fits (w • p.ray c) (s • p.sq) := by
  refine ⟨ok_ray ok c hw, ok_shortened ok c hs, ?_⟩
  rw [Post.sq, QMat.sq_unitRow]
  exact ((HMat.Width.diagId _).rat_smul s).on

theorem rank_shortened [en : Energy M] (ok : p.fr.Valid) (c : ℚ) {s : ℚ} (hs : s < w) :
    W.r (M.obj p.fr (w • p.ray c - s • p.sq)) = (w : ℝ) - s := by
  rw [en.rank (ok_shortened ok c hs), marker_restriction]
  change HMat.det (((w : ℝ) - s) • (1 : HMat p.fr.mark)) = _
  rw [HMat.det_smul, HMat.det_one, mul_one, abs_of_pos (sub_pos.mpr (by exact_mod_cast hs))]
  simp [Post.fr, Frame.unary]

theorem rank_host [Energy M] (ok : p.fr.Valid) (c : ℚ) (hw : 0 < w) : W.r (M.host c p w) = (w : ℝ) := by
  simpa only [zero_smul, sub_zero, Rat.cast_zero] using rank_shortened (M := M) ok c hw
end OneMarker

section PacketDepth
/- At a legal post, an allowed rational wall bounds the primal image
   from above and hence the dual length from below. No assumption about
   equality of the infimum to a specific image is used. -/
variable [W.Metric]
theorem packet_le_full (M : Mix T W a) (gs : GaugeSpec T.E) (b : Frame a)
    (Q : HMat ℕ) (e : QRow ℕ) (P : Ec.dyadic T.E) (r : ℝ) : M.packet gs b Q e P r ≤ (W.η.ob (M.obj b Q)).full := by
  unfold Mix.packet
  exact csInf_le ⟨⊥, fun _ _ => bot_le⟩ (Set.mem_insert ..)

theorem packet_le_image (M : Mix T W a) (gs : GaugeSpec T.E) (P : Ec.dyadic T.E)
    {b : Frame a} {Q : HMat ℕ} {e : QRow ℕ} {s : ℚ} (hs : 0 ≤ s) (le : (s:ℝ) ≤ r) (fit : b.Fits Q (s • e.sq)) :
    M.packet gs b Q e P r ≤ (M.wallMult gs b Q e P s).im := by
  unfold Mix.packet
  apply csInf_le ⟨⊥, fun _ _ => bot_le⟩
  exact Set.mem_insert_of_mem _ ⟨⟨s,hs,le,fit⟩,Set.mem_univ _,rfl⟩

theorem length_of_origin (M : Mix T W a) (gs : GaugeSpec T.E) (p : Post a) (c w : ℚ) (r : ℝ) :
    len (M.origin gs c p w r) = W.r (M.host c p w) - len (M.packet gs p.fr (w • p.ray c) (QMat.unitRow p.z) 0 r) :=
  (WavebC14BackRules.mirror_laws W.G).len_perp (packet_le_full M gs _ _ _ _ _)

omit [W.Metric] in
theorem wall_rank_bound [Energy M] (gs : GaugeSpec T.E) (ok : p.fr.Valid) (c : ℚ) {s : ℚ} (hs : s < w) :
    len (M.wallMult gs p.fr (w • p.ray c) (QMat.unitRow p.z) 0 s).im ≤ (w:ℝ) - s := by
  let f := M.wallMult gs p.fr (w • p.ray c) (QMat.unitRow p.z) 0 s
  have src : f.src = W.η.ob (M.obj p.fr (w • p.ray c - s • p.sq)) := (M.act_typed ..).src
  have u := Arr.len_add_ker f
  change len f.im + len f.ker = len f.src.full at u
  have upper : len f.im ≤ len f.src.full := (le_add_of_nonneg_right (Cut.len_nonneg _)).trans_eq u
  rw [src] at upper
  exact upper.trans_eq (rank_shortened (M := M) ok c hs)

theorem rational_depth [Energy M] (ok : p.fr.Valid) (c : ℚ) (hw : 0 < w)
    {s : ℚ} (hs : 0 ≤ s) (sw : s < w) (le : (s:ℝ) ≤ r) : (s : ℝ) ≤ len (M.origin gs c p w r) := by
  rw [length_of_origin, rank_host ok c hw]
  have fit := fits_wall ok c hw sw
  have small := len_mono (packet_le_image M gs 0 hs le (e := QMat.unitRow p.z) fit)
  exact le_sub_comm.mp (small.trans (wall_rank_bound gs ok c sw))

theorem depth_bounds [Energy M] (ok : p.fr.Valid) (c : ℚ) (hw : 0 < w) (r : ℝ) :
    min r (w:ℝ) ≤ len (M.origin gs c p w r) ∧ len (M.origin gs c p w r) ≤ w := by
  constructor
  · by_contra! bad
    obtain ⟨s,low,high⟩ := exists_rat_btwn bad
    have hs : 0 ≤ (s:ℝ) := (Cut.len_nonneg _).trans low.le
    obtain ⟨sr,sw⟩ := lt_min_iff.mp high
    exact low.not_ge (rational_depth ok c hw (by exact_mod_cast hs) (by exact_mod_cast sw) sr.le)
  · rw [length_of_origin, rank_host ok c hw]
    exact sub_le_self _ (Cut.len_nonneg _)

theorem origin_positive_iff [Energy M] (c : ℚ) (hw : 0 < w) (hr : 0 < r) :
    0 < len (M.origin gs c p w r) ↔ p.fr.Valid := by
  refine ⟨fun pos => valid_of_length pos, fun ok => ?_⟩
  exact (lt_min hr (by exact_mod_cast hw : 0 < (w:ℝ))).trans_le (depth_bounds ok c hw r).1
end PacketDepth

section LocalConstruction
/- Produce a return at a valid post at every sufficiently large rate.
   The regularity input here refers to the one actual dual packet.
   It is distinct from uniformly choosing a scale for all signed tests. -/

theorem self_breach (gs : GaugeSpec T.E) (M : Mix T W a) (v : W.Place) (p : Post a) (c w : ℚ) (h r : ℝ) :
    M.breach gs v c p w h r (M.origin gs c p w r) = 0 := by
  unfold Mix.breach
  rw [sup_idem,inf_idem,sub_self]

theorem valid_axis (i : Fin a) (n : Fin 5) : (post n i).fr.Valid := by
  constructor
  · intro j hj
    have he : j = xi (post n i).idx := Finset.mem_singleton.mp hj
    rw [he]
    unfold color xi
    exact ite_eq_left (by omega)
  · apply Finset.disjoint_left.mpr
    intro j hj hu
    simp only [post, Post.fr, Frame.unary, Frame.aux, muSupp, Finset.mem_singleton,
      Finset.mem_biUnion, Finset.mem_image] at hj hu
    obtain ⟨l,hl,k,_,he⟩ := hu
    subst l
    rw [hj] at he
    simp only [xi,mu,Nat.mul_add] at he
    omega

theorem eventually_affordable {A : W.C.Ob} {X : (Back W.G).Cut} {d : ℝ} (hd : 0 < d) (hx : 0 < len X) :
    ∀ᶠ R : ℝ in atTop, Coh.cost W A X < d * R * len X := by
  filter_upwards [eventually_gt_atTop (Coh.cost W A X / (d * len X))] with R hR
  rw [mul_comm d R, mul_assoc]
  exact (div_lt_iff₀ (mul_pos hd hx)).mp hR
variable [W.Metric] [Energy M]
set_option maxRecDepth 4096 in
theorem positive_at_precision (gs : GaugeSpec T.E) (ok : p.fr.Valid) (c : ℚ) (hw : 0 < w) :
    0 < len (M.origin gs c p w (returnPrecision*w)) :=
  (origin_positive_iff c hw (mul_pos precision_pos (by exact_mod_cast hw))).mpr ok

set_option maxRecDepth 4096 in
/-- The echo from a regular packet at its own depth. The threshold
    can depend on the chosen center and post, but is independent of v. -/
theorem output_at_origin (ok : p.fr.Valid) (hw : 0 < w)
    (reg : Coh.Regular W (M.host c p w) (M.origin gs c p w (returnPrecision*w)))
    (cost : 0 ≤ Coh.cost W (M.host c p w) (M.origin gs c p w (returnPrecision*w))) :
    ∀ᶠ time : ℝ in atTop, ∀ v : W.Place, Detect.Output gs M v time w p c := by
  have pos := positive_at_precision (M := M) gs ok c hw
  filter_upwards [eventually_affordable (A := M.host c p w) precision_pos pos] with time h
  intro v
  refine ⟨_,reg,pos,cost,?_,?_⟩
  · exact le_of_eq (self_breach gs M v p c w time _).symm
  · rw [self_breach,add_zero]
    exact h

set_option maxRecDepth 4096 in
theorem return_at_origin (ok : p.fr.Valid) (hw : 0 < w)
    (reg : Coh.Regular W (M.host c p w) (M.origin gs c p w (returnPrecision*w))) :
    ∀ᶠ R : ℝ in atTop, ∀ v : W.Place, M.Return gs v R c p w (M.origin gs c p w (returnPrecision*w)) := by
  have hu := positive_at_precision (M := M) gs ok c hw
  have cast : 0 < (w:ℝ) := by exact_mod_cast hw
  filter_upwards [eventually_gt_atTop 0,
    eventually_affordable (A := M.host c p w) (mul_pos precision_pos cast) hu] with R hr h
  intro v
  refine ⟨reg,hw,?_,?_,?_⟩
  · intro eq
    rw [eq,Cut.len_bot] at hu
    exact lt_irrefl _ hu
  · rw [mul_comm R, ← mul_assoc]
    exact h.le
  · rw [self_breach]
    exact (mul_pos precision_pos (mul_pos (mul_pos hr cast) hu)).le

/-- Simultaneous returns for any fixed finite family of regular origins,
    with the centers fixed before taking a common rate. -/
theorem finite_returns {ι : Type} [Fintype ι] (gs : GaugeSpec T.E) (M : Mix T W a)
    [Energy M] (posts : ι → Post a) (centers widths : ι → ℚ)
    (ok : ∀ i, (posts i).fr.Valid) (pos : ∀ i, 0 < widths i)
    (reg : ∀ i, Coh.Regular W (M.host (centers i) (posts i) (widths i))
      (M.origin gs (centers i) (posts i) (widths i) (returnPrecision * widths i))) :
    ∀ᶠ R : ℝ in atTop, ∀ i, ∀ v : W.Place, M.Returns gs v R (centers i) (posts i) := by
  refine eventually_all.mpr fun i => ?_
  filter_upwards [return_at_origin (ok i) (pos i) (reg i)] with R h
  exact fun v => ⟨_,_,h v⟩

/-- The origin at the comparison depth already has enough rank for
    comparison on valid posts. Its own gap vanishes exactly. -/
theorem admissible_at_origin (ok : p.fr.Valid) (hw : 0 < w)
    (reg : Coh.Regular W (M.host c p w) (M.origin gs c p w (1/10^8*w))) : ∀ᶠ R : ℝ in atTop, ∀ v : W.Place,
      M.Admissible gs v R c p w (M.origin gs c p w (1/10^8*w)) := by
  have cast : 0 < (w:ℝ) := by exact_mod_cast hw
  have lower : 1/10^41 * W.r (M.host c p w) ≤ len (M.origin gs c p w (1/10^8*w)) := by
    rw [rank_host ok c hw]
    refine le_trans (le_min ?_ ?_) (depth_bounds ok c hw _).1
    · exact mul_le_mul_of_nonneg_right (by norm_num) cast.le
    · exact mul_le_of_le_one_left cast.le (by norm_num)
  have hu := (origin_positive_iff (M := M) (gs := gs) c hw (by positivity : (0:ℝ) < 1/10^8*w)).mpr ok
  filter_upwards [eventually_gt_atTop 0, eventually_affordable (A := M.host c p w)
    (show (0:ℝ) < 1/10^40*w by positivity) hu] with R hr h
  intro v
  refine ⟨reg,hw,lower,?_,?_⟩
  · rw [mul_comm R, ← mul_assoc]
    exact h.le
  · rw [self_breach]
    positivity

theorem markets_at_origin (ev : v.Extended) (wt : v.weight = 1) (ok : p.fr.Valid) (hw : 0 < w)
    (reg : Coh.Regular W (M.host c p w) (M.origin gs c p w (returnPrecision*w))) :
    ∀ᶠ R : ℝ in atTop, ∃ S : Market gs M, S.v = v ∧ S.R = R ∧ S.c = c ∧ S.r = p ∧ S.b = w ∧
        S.X = M.origin gs c p w (returnPrecision*w) := by
  have hd : 0 < (Market.δ : ℝ) := by exact_mod_cast Market.δ_pos
  filter_upwards [return_at_origin ok hw reg, eventually_gt_atTop 0,
    eventually_ge_atTop (gs.wallCost / (Market.δ:ℝ))] with R ret hr h
  exact ⟨⟨v,wt,ev,R,hr,(div_le_iff₀ hd).mp h,c,p,w,_,ret v⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩
end LocalConstruction

section PriceConsequences
variable [Coh.Zonal W] [W.TorComplete] [Energy M]
theorem prices_exclude_regular (prices : Market.HasPrices gs M) (ok : p.fr.Valid) (c : ℚ) (hw : 0 < w) :
    ¬ Coh.Regular W (M.host c p w) (M.origin gs c p w (returnPrecision*w)) := by
  intro reg
  obtain ⟨_,S,_⟩ := (markets_at_origin (W.extended none) (W.place_weight none) ok hw reg).exists
  exact (prices_iff_empty.mp prices).false S

theorem price_axis (prices : Market.HasPrices gs M) (i : Fin a) (n : Fin 5) (c : ℚ) (hw : 0 < w) :
    ¬ Coh.Regular W (M.host c (post n i) w) (M.origin gs c (post n i) w (returnPrecision*w)) :=
  prices_exclude_regular prices (valid_axis i n) c hw
end PriceConsequences

section RationalWalls
/- The rational calculation in Mix/RatPacket uses two arithmetic facts
   for the chosen wall. Here they are stated at the fixed gauge, on the
   interval actually needed. No wall law at another gauge is used. -/
open Conjectures.Bsd.SeedC03.Sheet (Tensor)
open Conjectures.Bsd.LowerMixFixP461RestorationFixed
private theorem eta_mul [W.Strict] (A B : W.C.Ob) : W.η.ob (A*B) = W.η.ob A * W.η.ob B := by
  have onPair := W.η.splits.split_on A B
  have eq : W.η.splits.split A B = (W.η.ob A * W.η.ob B).id :=
    Map.StrictMul.split_id A B (Map.Total.all _) (Map.Total.all _)
  rw [eq] at onPair
  exact onPair.src.symm

private theorem eta_product [W.Strict] (f g : W.C.Arr) : W.η.arr (f*g) = W.η.arr f * W.η.arr g := by
  have nat := Map.Sym.natural (F := W.η) f g (Map.Total.all _) (Map.Total.all _)
    (Map.Total.all _) (Map.Total.all _)
  have hs : (inferInstance : W.η.Sym).split f.src g.src = (W.η.ob f.src * W.η.ob g.src).id :=
    Map.StrictMul.split_id _ _ (Map.Total.all _) (Map.Total.all _)
  have ht : (inferInstance : W.η.Sym).split f.tgt g.tgt = (W.η.ob f.tgt * W.η.ob g.tgt).id :=
    Map.StrictMul.split_id _ _ (Map.Total.all _) (Map.Total.all _)
  rw [hs, ht, SheetAux.comp_id (f := W.η.arr f * W.η.arr g) (X := W.η.ob f.src * W.η.ob g.src)
    (by rw [Tensor.src_mul,W.η.src_arr,W.η.src_arr]),
    SheetAux.id_comp (f := W.η.arr (f * g)) (X := W.η.ob f.tgt * W.η.ob g.tgt)
      (by rw [W.η.tgt_arr,Tensor.tgt_mul,eta_mul])] at nat
  exact nat.symm

/-- A lift with a shifted target gives a rational image in the original
    target. Tensor the arrow with the identity of the inverse line. -/
theorem regular_image [W.Strict] {B : W.C.Ob} {f : W.G.Arr} {t : ℝ}
    (bundle : W.Bundle A) (int : W.Integral B (v.shift t A) f) : W.Reg A f.im := by
  obtain ⟨g,onG,eq⟩ := int.lift
  let k := (v.line (-t)).id * g
  have tgt : k.tgt = A := by
    unfold k
    rw [Tensor.tgt_mul, Ob.tgt_id, onG.tgt,
      SeedC03.Coh.Place.shift, ← mul_assoc, ← v.add, neg_add_cancel, v.zero, one_mul]
  have same : W.η.arr k = f := by
    unfold k
    rw [eta_product, W.η.arr_id' _ (Map.Total.all _), (v.isLine _).eta, Tensor.id_one, one_mul, eq]
  refine ⟨⟨bundle,?_⟩,k.im,?_,(im k).trans (congrArg Arr.im same)⟩
  · rw [← same]
    have le := (W.η.arr k).im_le_full
    rwa [W.η.tgt_arr,tgt] at le
  · have le := k.im_le_full
    rwa [tgt] at le
variable [Coh.Zonal W] [act : Action M gs]
private theorem wall_rest (ok : p.fr.Valid) (c : ℚ) (hw : 0 < w) {t s : ℚ} (le : t ≤ s) (lt : s < w) :
    p.fr.Fits (w • p.ray c - t • p.sq) ((s-t) • p.sq) := by
  refine ⟨(fits_wall ok c hw (le.trans_lt lt)).sub, ?_, ?_⟩
  · rw [sub_sub, ← add_smul, show t+(s-t)=s by ring]
    exact ok_shortened ok c lt
  · rw [Post.sq, QMat.sq_unitRow]
    exact ((HMat.Width.diagId _).rat_smul _).on

/-- Factor one rational wall through each shallower wall on the same
    marker. The hypothesis on sections is eventual equality on the
    divisibility filter, as in the mixed action itself. -/
theorem wall_factor (ok : p.fr.Valid) (c : ℚ) (hw : 0 < w) {t s : ℚ} (le : t ≤ s) (lt : s < w)
    (deep : Adm gs (s • p.sq) (wall T.E gs .E (QMat.unitRow p.z) 0 s))
    (shallow : Adm gs (t • p.sq) (wall T.E gs .E (QMat.unitRow p.z) 0 t))
    (rest : Adm gs ((s-t) • p.sq) (wall T.E gs .E (QMat.unitRow p.z) 0 (s-t)))
    (split : wall T.E gs .E (QMat.unitRow p.z) 0 s =ᶠ[divFilter]
      wall T.E gs .E (QMat.unitRow p.z) 0 t * wall T.E gs .E (QMat.unitRow p.z) 0 (s-t)) :
    M.wallMult gs p.fr (w • p.ray c) (QMat.unitRow p.z) 0 s =
      Arr.comp (M.wallMult gs p.fr (w • p.ray c) (QMat.unitRow p.z) 0 t)
        (M.wallMult gs p.fr (w • p.ray c - t • p.sq) (QMat.unitRow p.z) 0 (s-t)) := by
  have f := fits_wall ok c hw lt
  have g := fits_wall ok c hw (le.trans_lt lt)
  have h := act.mult_mul g (wall_rest ok c hw le lt) shallow rest
  rw [← add_smul, show t+(s-t)=s by ring] at h
  exact (act.mult_congr f deep split).trans h

theorem rational_packet (ok : p.fr.Valid) (c : ℚ) (hw : 0 < w) {s : ℚ} (hs : 0 ≤ s) (lt : s < w)
    (adm : ∀ t : ℚ, 0 ≤ t → t ≤ s → Adm gs (t • p.sq) (wall T.E gs .E (QMat.unitRow p.z) 0 t))
    (split : ∀ t : ℚ, 0 ≤ t → t ≤ s → wall T.E gs .E (QMat.unitRow p.z) 0 s =ᶠ[divFilter]
      wall T.E gs .E (QMat.unitRow p.z) 0 t * wall T.E gs .E (QMat.unitRow p.z) 0 (s-t)) :
    M.packet gs p.fr (w • p.ray c) (QMat.unitRow p.z) 0 s =
      (M.wallMult gs p.fr (w • p.ray c) (QMat.unitRow p.z) 0 s).im := by
  refine le_antisymm (packet_le_image M gs 0 hs le_rfl (fits_wall ok c hw lt)) ?_
  unfold Mix.packet
  apply le_csInf (Set.insert_nonempty ..)
  rintro Y hy
  rcases Set.mem_insert_iff.mp hy with rfl | ⟨⟨t,ht,le,_⟩,_,rfl⟩
  · let f := M.wallMult gs p.fr (w • p.ray c) (QMat.unitRow p.z) 0 s
    have dest : f.tgt = W.η.ob (M.host c p w) := (M.act_typed ..).tgt
    exact f.im_le_full.trans_eq (congrArg Ob.full dest)
  · have ts : t ≤ s := by exact_mod_cast le
    rw [wall_factor (M := M) ok c hw ts lt (adm _ hs le_rfl) (adm _ ht ts)
      (adm _ (sub_nonneg.mpr ts) (sub_le_self _ ht)) (split t ht ts)]
    exact Arr.im_comp_le_im ..

theorem regular_origin [laws : Laws M] (ok : p.fr.Valid) (c : ℚ) (hw : 0 < w) {s : ℚ} (hs : 0 ≤ s) (lt : s < w)
    (adm : ∀ t : ℚ, 0 ≤ t → t ≤ s → Adm gs (t • p.sq) (wall T.E gs .E (QMat.unitRow p.z) 0 t))
    (split : ∀ t : ℚ, 0 ≤ t → t ≤ s → wall T.E gs .E (QMat.unitRow p.z) 0 s =ᶠ[divFilter]
      wall T.E gs .E (QMat.unitRow p.z) 0 t * wall T.E gs .E (QMat.unitRow p.z) 0 (s-t)) :
    Coh.Regular W (M.host c p w) (M.origin gs c p w s) := by
  have hb := laws.bundle (ok_ray ok c hw)
  have hp := packet_le_full M gs p.fr (w • p.ray c) (QMat.unitRow p.z) 0 s
  have e := (WavebC14BackRules.mirror_laws W.G).orth_perp (W.η.ob (M.host c p w))
    (M.packet gs p.fr (w • p.ray c) (QMat.unitRow p.z) 0 s)
  refine ⟨origin_host gs _ hb, ?_⟩
  have eq : obOrth (W.η.ob (M.host c p w)) (M.origin gs c p w s) =
      (M.wallMult gs p.fr (w • p.ray c) (QMat.unitRow p.z) 0 s).im :=
    e.trans ((inf_eq_left.mpr hp).trans (rational_packet ok c hw hs lt adm split))
  rw [eq]
  obtain ⟨_,good⟩ := adm s hs le_rfl
  exact regular_image hb (act.integral (fits_wall ok c hw lt) good)

set_option maxRecDepth 4096 in
/-- At the return precision a rational packet gives actual returns
    simultaneously at all places, including a market at the chosen
    extended place. Only the fixed section and its divisors enter. -/
theorem rational_market [laws : Laws M] [Energy M]
    (ev : v.Extended) (wt : v.weight = 1) (ok : p.fr.Valid) (c : ℚ) (hw : 0 < w)
    {s : ℚ} (depth : (s:ℝ) = returnPrecision*w) (adm : ∀ t : ℚ, 0 ≤ t → t ≤ s → Adm gs (t • p.sq)
      (wall T.E gs .E (QMat.unitRow p.z) 0 t)) (split : ∀ t : ℚ, 0 ≤ t → t ≤ s →
      wall T.E gs .E (QMat.unitRow p.z) 0 s =ᶠ[divFilter]
      wall T.E gs .E (QMat.unitRow p.z) 0 t * wall T.E gs .E (QMat.unitRow p.z) 0 (s-t)) :
    ∀ᶠ R : ℝ in atTop, (∀ u : W.Place, M.Returns gs u R c p) ∧
      ∃ S : Market gs M, S.v = v ∧ S.R = R ∧ S.c = c ∧ S.r = p ∧ S.b = w ∧
        S.X = M.origin gs c p w (returnPrecision*w) := by
  have pos : 0 < (w:ℝ) := by exact_mod_cast hw
  have hs : 0 ≤ (s:ℝ) := by
    rw [depth]
    exact (mul_pos precision_pos pos).le
  have lt : (s:ℝ) < w := by
    rw [depth]
    exact mul_lt_of_lt_one_left pos precision_lt_one
  have reg := regular_origin (M := M) ok c hw (by exact_mod_cast hs : 0 ≤ s) (by exact_mod_cast lt) adm split
  rw [depth] at reg
  filter_upwards [return_at_origin ok hw reg, markets_at_origin ev wt ok hw reg] with R ret ex
  exact ⟨fun u => ⟨_,_,ret u⟩,ex⟩
end RationalWalls

section PublicTask
open Conjectures.Bsd.RadcomJoinW28 (SupplyPricesLeaf)
open Conjectures.Bsd.LowerMixFixV1 (RestoresAt)
/-- This use of the supply projection keeps the very same gs, hd, M,
    instances, arithmetic hypotheses, and restoration witness. -/
theorem dimension_of_leaf (s : SupplyLeaf) {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [Coh.Coords W] [W.TorComplete] [W.Scaled] {Ps : GoodSet} [Coh.RRegular W Ps]
    {a : ℕ} (gs : GaugeSpec T.E) (hd : HorizontalData W T.E) (M : Mix T W a)
    [Core M gs hd (canonical T)] [Energy M] [Transfer M gs] (cp : Copies M) (cfg : C15.Final T W Ps a)
    (ar : AdmissibleRules gs (canonical T)) (cb : CenterBounds T a gs)
    (test : TestAdmissible a gs) (restore : RestoresAt gs M) : a = 0 := by
  obtain ⟨q,hq⟩ := Ps.exists_mem
  have localSupply := s gs hd M cp cfg ar cb test restore q hq
  exact supply_dimension (W.extended _) (W.place_weight _) localSupply

theorem no_supply_at_input {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [Coh.Coords W] [W.TorComplete] [W.Scaled] {Ps : GoodSet} [Coh.RRegular W Ps]
    {a : ℕ} (gs : GaugeSpec T.E) (hd : HorizontalData W T.E) (M : Mix T W a)
    [Core M gs hd (canonical T)] [Energy M] [Transfer M gs] (cp : Copies M) (cfg : C15.Final T W Ps a)
    (ar : AdmissibleRules gs (canonical T)) (cb : CenterBounds T a gs)
    (test : TestAdmissible a gs) (restore : RestoresAt gs M) : ¬ SupplyPricesLeaf := by
  intro h
  exact cfg.pos.ne' (dimension_of_leaf h.1 gs hd M cp cfg ar cb test restore)

/-- Exact consequence at the output of the public calibration interface.
    This uses the same canonical multiplier and the actual two good reduction hypotheses as the p709 spine. -/
theorem supply_excludes_mixed (h : SupplyLeaf) {T : Tower} [T.Laws] [T.Levels] [T.Bridge] {Ps : GoodSet} {a : ℕ}
    (ha : 0 < a) (good : ∀ q ∈ Ps, CurveGood T.E q)
    (aux : ∀ q ∈ Ps, CurveGood Conjectures.Bsd.SeedEC.Curve.aux q) : ¬ MixedCopies T Ps a := by
  rintro ⟨W,cw,tw,sw,rw,g,hd,N,core,en,tr,cp,sat,book,scalars,ar,cb,test⟩
  have cfg : C15.Final T W Ps a := ⟨ha,sat,book,scalars,fun {q} hq => good q hq,fun {q} hq => aux q hq⟩
  let : Laws N := core.toLaws
  let : Action N g := core.toAction
  have restore : RestoresAt g N := restored scalars
  exact ha.ne' (dimension_of_leaf h g hd N cp cfg ar cb test restore)

/-- Characterization of the frozen task itself. The reverse direction
    explicitly records the empty input case. It supplies no witness of
    that case and is not a construction of returns or prices. -/
theorem supplyPrices_iff : SupplyPricesLeaf ↔ ∀ (T : Tower) [T.Laws] [T.Levels] [T.Bridge] (Ps : GoodSet) (a : ℕ),
        0 < a → (∀ q ∈ Ps, CurveGood T.E q) → (∀ q ∈ Ps, CurveGood Conjectures.Bsd.SeedEC.Curve.aux q) →
        ¬ MixedCopies T Ps a := by
  constructor
  · intro h T _ _ _ Ps a ha good aux
    exact supply_excludes_mixed h.1 ha good aux
  · intro empty
    constructor
    · intro T _ _ _ W cw tw sw Ps rw a g hd N core en tr cp cfg ar cb test _
      exact (empty T Ps a cfg.pos (fun _ hq => cfg.good hq) (fun _ hq => cfg.good_aux hq)
        ⟨W,cw,tw,sw,rw,g,hd,N,core,en,tr,cp,cfg.sat,cfg.book,cfg.scalars,ar,cb,test⟩).elim
    · intro T _ _ _ W cw tw sw Ps rw a g hd N core en tr cp cfg ar cb test _
      exact (empty T Ps a cfg.pos (fun _ hq => cfg.good hq) (fun _ hq => cfg.good_aux hq)
        ⟨W,cw,tw,sw,rw,g,hd,N,core,en,tr,cp,cfg.sat,cfg.book,cfg.scalars,ar,cb,test⟩).elim

/-- Validate the upstream caller up to the exact calibration output.
    No translation, beam, test-service, or place theorem is invoked. -/
theorem mixed_of_order (front : FrontTask) (trace : TraceTask) (rooms : RoomTask) (calibration : CalibrationTask)
    (T : Tower) [T.Laws] [T.Levels] [T.Bridge] {a : ℕ}
    (ha : 0 < a) (ord : Conjectures.Bsd.BridgeLowerMega.HasOrder T.E.a T.E.b a) :
    ∃ Ps : GoodSet, (∀ q ∈ Ps, CurveGood T.E q) ∧
      (∀ q ∈ Ps, CurveGood Conjectures.Bsd.SeedEC.Curve.aux q) ∧ MixedCopies T Ps a := by
  obtain ⟨ev,up,supply,_,law,_,_⟩ := front
  have ramp := rampOfOrder trace (E := T.E) ord
  have data := realizeRoom law rooms ha ramp (prepare supply T)
  obtain ⟨W,coords,dense,trimmed,monster,tor,scaled,P,reg,Y,K,G,R,F,r,
    book,sep,input,full,haar,trc,ready,unit,fixed,tapes,same,good⟩ := data
  exact ⟨P, input.primes .E, input.primes .M,
    @calibration ev up T _ _ _ a ha W coords dense trimmed monster tor scaled
      P reg Y K book sep input G R F full haar trc ready unit fixed tapes r same good⟩

theorem supplyPrices_at_order (front : FrontTask) (trace : TraceTask)
    (rooms : RoomTask) (calibration : CalibrationTask) (T : Tower) [T.Laws] [T.Levels] [T.Bridge] {a : ℕ}
    (ha : 0 < a) (ord : Conjectures.Bsd.BridgeLowerMega.HasOrder T.E.a T.E.b a) : ¬ SupplyPricesLeaf := by
  obtain ⟨Ps,good,aux,mixed⟩ := mixed_of_order front trace rooms calibration T ha ord
  exact fun h => supplyPrices_iff.mp h T Ps a ha good aux mixed
end PublicTask
end Conjectures.Bsd.RankLowerIndependentRational.SupplyPrices
end
end
