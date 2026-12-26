import Mathlib
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.SheetRectangles
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.GridLength
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.Replicate
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.StageFee

/- Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
HW denotes OAI/NumberTheory/HeckeWeil. The other modules are under
OAI/NumberTheory/BSD/RADCOM. Operations use the verified BSD signatures. -/

open Conjectures.Bsd.SeedC03

/- C03.StageRef.Typed -/
noncomputable section FromC03StageRefTyped

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.G.Stage
open AR Filter Set Topology

variable {P : Type} {ν : P → ℝ} (S : Stage ν) {A : S.F}
variable [RecognitionAPI.{1}]

def D (z : S.Ref A) : Conjectures.Bsd.SeedC03.Deg (Obj (S.X A)) ℝ where
  Reg x := S.h (ind x) ≠ ⊤
  deg x := S.val z (ind x)

theorem D_reg {z : S.Ref A} {x} : (S.D z).Reg x ↔ S.h (ind x) ≠ ⊤ := Iff.rfl

theorem D_deg (z : S.Ref A) (x) : (S.D z).deg x = S.val z (ind x) := rfl

variable [CutAPI.{1}]

theorem full_D {z : S.Ref A} (hz : S.Valid z) : (S.D z).Full where
  inf hx hy := by
    rw [D_reg, ind_inf]
    exact (S.h_inf_sup_finite hx hy).1
  sup hx hy := by
    rw [D_reg, ind_sup]
    exact (S.h_inf_sup_finite hx hy).2
  bot := by rw [D_reg, ind_bot, show S.h (0 : S.X A) = 0 from S.h_zero]; simp
  deg_bot := by rw [D_deg, ind_bot, val_at_zero]
  supermod hx hy := by
    simp only [D_deg, ind_inf, ind_sup]
    exact S.val_supermod hz hx hy
  top := by rw [D_reg, ind_top, h_anchor]; simp
  closed := by
    simp_rw [D_reg, D_deg, ← S.expense_le]
    exact (S.expense_cost hz).lsc.isClosed_epigraph.preimage
      ((continuous_ind.comp continuous_fst).prodMk (WithTop.continuous_coe.comp continuous_snd.neg))
  bdd := by
    obtain ⟨C, hC, hc⟩ := S.prize_sub_le hz
    refine ⟨C, fun {x} _ => (S.val_le_prize ..).trans ?_⟩
    specialize hc (ind x) 0
    rw [prize_at_zero, sub_zero] at hc
    refine hc.trans (mul_le_of_le_one_right hC ?_)
    have : size (ind x) ^ 2 ≤ 1 := by
      rw [size_sq_ind]
      simpa [total_obj, Lat.rate_one] using len_le_total x
    change size (ind x) ≤ 1
    nlinarith

private theorem approx {x : S.X A} (hx : S.h x ≠ ⊤) (ε : ℝ) (hε : 0 < ε) :
    ∃ y : S.X A, dist x y < ε ∧ ∀ t, S.h (ind (cut y t)) ≠ ⊤ := by
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hx
  obtain ⟨a, ha, ha'⟩ : ∃ a : ℝ, 0 < a ∧ a * r < ε ^ 2 := by
    have h : Tendsto (fun t => t * r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using ((tendsto_id (α := ℝ) (x := 𝓝 0)).mul_const r).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have ev : ∀ᶠ t in (𝓝[>] (0 : ℝ)), 0 < t := self_mem_nhdsWithin
    exact (ev.and (h.eventually (gt_mem_nhds (pow_pos hε 2)))).exists
  let f (p : S.X A) : WithTop ℝ := ↑a * S.h p + ↑(-pair p x : ℝ)
  have hf : BTCost f := (S.arith.btCost.mul ha.le).add (btCost_neg_pair x)
  let y := hn f
  refine ⟨y, ?_, fun t => ?_⟩
  · have h₁ : -pair x y ≤ a * r + -size x ^ 2 := by
      have h : (↑(-pair x y : ℝ) : WithTop ℝ) ≤ f x := hf.support x
      dsimp only [f] at h
      rwa [← hr, pair_self, ← WithTop.coe_mul, ← WithTop.coe_add, WithTop.coe_le_coe] at h
    have h₂ : -pair x y ≤ -size y ^ 2 := by
      rw [AR.pair_comm]
      apply WithTop.coe_le_coe.mp
      calc
        _ ≤ f y := le_add_of_nonneg_left (by simpa using WT.mul_le ha.le (S.h_nonneg y))
        _ = _ := hf.value
    have : dist x y ^ 2 ≤ a * r := by linarith only [dist_sq_eq x y, h₁, h₂]
    nlinarith
  · intro e
    have h : f (ind (cut y t)) ≠ ⊤ := (hf.cut_value t).trans_ne WithTop.coe_ne_top
    apply h
    dsimp only [f]
    rw [e, WithTop.mul_top (by simpa using ha.ne'), WithTop.top_add]

theorem dense_finite_levels (hs : S.Trimmed) :
    Dense {y : S.X A | ∀ t, S.h (ind (cut y t)) ≠ ⊤} := by
  intro x
  refine closure_minimal ?_ isClosed_closure (hs A x)
  intro y hy
  rw [Metric.mem_closure_iff]
  intro ε he
  obtain ⟨z, hz, hg⟩ := S.approx hy ε he
  exact ⟨z, hg, hz⟩

theorem dense_D (hs : S.Trimmed) (z : S.Ref A) :
    Dense {x | (S.D z).Reg x} := by
  intro x
  let t : ℝ := 1/2
  have ct : ContinuousAt (cut (ind x)) t := by
    refine (continuousAt_const (y := x)).congr ?_
    filter_upwards [Ioo_mem_nhds (show 0 < t by norm_num [t])
      (show t < 1 by norm_num [t])] with r hr
    exact (cut_ind_of_mem x hr.1 hr.2.le).symm
  have ht : Tendsto (fun y => cut y t) (𝓝 (ind x)) (𝓝 x) := by
    have h := (continuousAt_cut ct).tendsto.comp (tendsto_id.prodMk_nhds tendsto_const_nhds)
    simpa [Function.comp_def, cut_ind_of_mem x (show 0 < t by norm_num [t])
      (show t ≤ 1 by norm_num [t])] using h
  rw [mem_closure_iff_nhds]
  intro s h
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff_nhds.mp (S.dense_finite_levels hs (ind x)) _ (ht h)
  exact ⟨cut y t, hy, hy' t⟩

omit [RecognitionAPI.{1}] [CutAPI.{1}] in
theorem val_lip {z w : S.Ref A} (hz : S.Valid z) (hw : S.Valid w)
    {t : P → ℝ} (ht : Set.Finite {v | t v ≠ 0})
    (h : ∀ v, z v ≤ shift (w v) (t v)) (h' : ∀ v, w v ≤ shift (z v) (t v))
    (x y : S.X A) :
    |(S.val w x - S.val z x) - (S.val w y - S.val z y)| ≤
      (∑ᶠ v, ν v * t v) * d1 x y := by
  have hx : x ⊓ y ≤ x := inf_le_left
  have hy : x ⊓ y ≤ y := inf_le_right
  rw [d1_eq, gap_eq, gap_eq, inf_comm y]
  rw [abs_le]
  constructor
  · linarith only [S.val_inc_le hw hz ht h hx, S.val_inc_le hz hw ht h' hy]
  · linarith only [S.val_inc_le hz hw ht h' hx, S.val_inc_le hw hz ht h hy]

theorem D_lip {z w : S.Ref A} (hz : S.Valid z) (hw : S.Valid w)
    {t : P → ℝ} (ht : Set.Finite {v | t v ≠ 0})
    (h : ∀ v, z v ≤ shift (w v) (t v)) (h' : ∀ v, w v ≤ shift (z v) (t v))
    (x y) :
    |((S.D w).deg x - (S.D z).deg x) - ((S.D w).deg y - (S.D z).deg y)| ≤
      (∑ᶠ v, ν v * t v) * dist x y := by
  simpa only [D_deg, dist_eq_d1, d1_eq, gap_ind] using S.val_lip hz hw ht h h' (ind x) (ind y)

end Conjectures.Bsd.SeedC03.HeckeWeil.G.Stage

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G.Stage
open AR
variable {P : Type} {ν : P → ℝ} (S : Stage ν) {A B : S.F}

theorem h_grid_finite {x : S.X A} {y : S.X B}
    (hx : S.h x ≠ ⊤) (hy : S.h y ≠ ⊤) :
    let X := (Web.ten _ x (0 : S.X B))
    let Y := (Web.ten _ (0 : S.X A) y)
    S.h (X ⊓ Y) ≠ ⊤ ∧ S.h (X ⊔ Y) ≠ ⊤ :=
  S.h_inf_sup_finite
    (by rw [h_ten, show S.h (0 : S.X B) = 0 from S.h_zero, add_zero]; exact hx)
    (by rw [h_ten, show S.h (0 : S.X A) = 0 from S.h_zero, zero_add]; exact hy)

class GridTheory : Prop where
  val_grid {P : Type} {ν : P → ℝ} (S : Stage ν) {A B : S.F}
    (hr : Robust S)
    {z : S.Ref A} {w : S.Ref B} (hz : S.Valid z) (hw : S.Valid w)
    {x : S.X A} {y : S.X B} (ix : IsInd x) (iy : IsInd y)
    (hx : S.h x ≠ ⊤) (hy : S.h y ≠ ⊤) :
    let d := S.val (fun v => (Web.ten _ (z v) (w v)))
    let X := (Web.ten _ x (0 : S.X B))
    let Y := (Web.ten _ (0 : S.X A) y)
    d (X ⊓ Y) = S.val z x * len y + len x * S.val w y ∧
      d (X ⊔ Y) = d X + d Y - d (X ⊓ Y)

alias val_grid := GridTheory.val_grid

end Conjectures.Bsd.SeedC03.HeckeWeil.G.Stage

end
end
end FromC03StageRefTyped

/- HW.G.Needle -/
noncomputable section FromHWGNeedle

section

noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G.Screen

open AR Web
open Dup (Pad)
open scoped unitInterval

variable {F : Frame} {A : F} {W : Web F} {n : ℕ}

def needle (A : F) : {n : ℕ} → Fin n → Pad A (powReg A n)
  | 0 => Fin.elim0
  | n + 1 => Fin.cases (Pad.left A (powReg A n))
      (fun i => (needle A i).trans (Pad.right A (powReg A n)))

def pin (x : W A) (i : Fin n) := (needle A i).flow x

lemma pin_zero (x : W A) (n : ℕ) :
    pin x (0 : Fin (n + 1)) = (Web.ten _ x (W.o (powReg A n))) :=
  Pad.flow_left ..

lemma pin_succ (x : W A) (i : Fin n) :
    pin x i.succ = (Web.ten _ (W.o A) (pin x i)) := by
  rw [pin, needle]
  simp only []
  rw [Fin.cases_succ, Pad.flow_trans, Pad.flow_right]; rfl

variable [Lat W]

lemma len_pin (x : W A) (i : Fin n) : len (pin x i) = len x := Pad.len_flow ..

lemma pair_pin [TrivialCenter W] (x : W A) (i j : Fin n) (hij : i ≠ j) :
    pair (pin x i) (pin x j) = (len x) ^ 2 := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (hij rfl).elim
    · rw [pin_zero, pin_succ, pair_ten]; simp [o, len_pin, sq]
    · rw [pin_zero, pin_succ, pair_ten]; simp [o, len_pin, sq]
    · rw [pin_succ, pin_succ, pair_ten, ih _ _ (mt (congrArg Fin.succ) hij)]
      simp [o]

variable [Conic W]

lemma pin_flat [TrivialCenter W] (x : W A) (n : ℕ) :
    ∃ S, ConeFlat S ∧ ∀ i : Fin n, pin x i ∈ S := by
  induction n with
  | zero => exact ⟨_, coneFlat_zero, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨S, hs, hx, -⟩ := exists_maxFlat_pair x x
    obtain ⟨T, ht, hm⟩ := ih
    refine ⟨_, ten_flat hs.flat ht, fun i => ?_⟩
    cases i using Fin.cases
    · exact ⟨_, hx, _, ht.zero_mem, (pin_zero _ _).symm⟩
    · exact ⟨_, hs.flat.zero_mem, _, hm _, (pin_succ _ _).symm⟩

omit [Lat W] [Conic W] in

def row : {n : ℕ} → (Fin n → W A) → W (powReg A n)
  | 0, _ => 0
  | _ + 1, x => (Web.ten _ (x 0) (row (fun i => x i.succ)))

omit [Lat W] [Conic W] in
lemma row_zero : row (fun _ : Fin n => W.o A) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [row, ih]; exact W.ten_zero ..

omit [Lat W] [Conic W] in
lemma pin_row (x : W A) (i : Fin n) :
    pin x i = row (fun j => if i = j then x else 0) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases
    · rw [pin_zero, row]
      simp only [Ne.symm (Fin.succ_ne_zero _), ↓reduceIte]
      rw [row_zero]
    · rw [pin_succ, ih, row]
      simp [o]

variable {ι : Type*} [Fintype ι] [Nonempty ι]

omit [Conic W] in
lemma bar_row (x : ι → Fin n → W A) (z : W A)
    (h : ∀ j, bar (fun i => x i j) = z) :
    bar (fun i => row (x i)) = powPt z n := by
  induction n with
  | zero => simp [row]
  | succ n ih =>
    simp only [row]
    rw [bar_ten, h, ih _ (fun j => h j.succ), powPt_succ]

lemma bar_pin [NeZero n] (x : W A) :
    bar (fun i : Fin n => pin x i) = powPt (dil (n : ℝ)⁻¹ x) n := by
  simp only [pin_row]
  apply bar_row
  intro j
  let t : I := ⟨(n : ℝ)⁻¹, by positivity,
    inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n))⟩
  have h := bar_chord 0 x (fun i => if i = j then 1 else 0) t (by
    rw [Fintype.expect_eq_sum_div_card]; simp [apply_ite, t])
  simp only [apply_ite (chord 0 x), chord_zero, chord_one] at h
  rw [h, chord_zero_left]

section
variable {κ Z : Type*} [Fintype κ] [Nonempty κ] [Cat Z]

omit [Nonempty ι] in
lemma bar_fst (x : ι → Z) : bar (fun i : ι × κ => x i.1) = bar x := by
  apply bar_eq_of_test
  intro f; rw [← Finset.univ_product_univ, Finset.expect_product]; simp

omit [Nonempty κ] in
lemma bar_snd (x : κ → Z) : bar (fun i : ι × κ => x i.2) = bar x := by
  apply bar_eq_of_test
  intro f; rw [← Finset.univ_product_univ, Finset.expect_product]; simp

end

end Conjectures.Bsd.SeedC03.HeckeWeil.G.Screen

end
end
end FromHWGNeedle

/- HW.G.GridMean -/
noncomputable section FromHWGGridMean

section

noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G.Screen

open AR Web
open Dup (Pad)

variable {F : Frame} {A B : F} {W : Web F} [Lat W] [Conic W]

def average (x : W A) (y : W B) (b : Bool) (n : ℕ) :=
  dil n (bar (fun i : Fin n × Fin n => event b (pin x i.1) (pin y i.2)))

def prediction (x : W A) (y : W B) (b : Bool) (n : ℕ) :=
  dil n (bar (fun i : Fin n × Fin n => fit b (pin x i.1) (pin y i.2)))

lemma prediction_eq (x : W A) (y : W B) (b : Bool) (n : ℕ) [NeZero n] :
    (Web.act _ ((powRecode F n).zip A B) (prediction x y b n)) = powPt (fit b x y) n := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  simp only [prediction, fit, len_pin]
  rw [← (shift_isometry _).map_bar, bar_ten, ← dil_bar, ← dil_bar,
    bar_fst (pin x), bar_snd (pin y), bar_pin, bar_pin, dil_shift hn.le, ← ten_dil,
    dil_comm n (rateAt b (len y)), dil_comm n (rateAt b (len x))]
  simp only [← powPt_dil, dil_inv_dil hn]
  rw [powPt_shift, powPt_ten, Lat.act_shift]

variable [AllTight W] [TrivialCenter W] {x : W A} {y : W B} {n : ℕ}

lemma cells (hx : IsInd x) (hy : IsInd y) (n : ℕ) :
    ∃ S, MaxFlat S ∧ ∀ i j : Fin n, Cell S (pin x i) (pin y j) := by
  obtain ⟨_, hs, hi⟩ := pin_flat x n
  obtain ⟨_, ht, hj⟩ := pin_flat y n
  obtain ⟨S, hsub, hS⟩ := (ten_flat hs ht).exists_max
  refine ⟨S, hS, fun i j =>
    ⟨hS, Pad.flow_ind _ hx, Pad.flow_ind _ hy,
      hsub ⟨_, hi i, _, ht.zero_mem, rfl⟩, hsub ⟨_, hs.zero_mem, _, hj j, rfl⟩⟩⟩

lemma centered_pin (hx : IsInd x) (i j : Fin n) :
    pair (pin x i) (pin x j) - len (pin x i) * len (pin x j) =
      if i = j then len x - (len x) ^ 2 else 0 := by
  rw [len_pin, len_pin]; split
  · subst j; rw [pin, Pad.pair_flow, hx.pair_len hx, inf_idem, sq]
  · rw [pair_pin _ _ _ ‹_›, sq, sub_self]

lemma avg_error (hx : IsInd x) (hy : IsInd y) (b : Bool) (n : ℕ) [NeZero n] :
    dist ((Web.act _ ((powRecode F n).zip A B) (average x y b n))) (powPt (fit b x y) n) =
      Real.sqrt ((len x - (len x) ^ 2) * (len y - (len y) ^ 2)) := by
  obtain ⟨S, hS, h⟩ := cells hx hy n
  rw [← Real.sqrt_sq dist_nonneg, ← prediction_eq, dist_act, average, prediction,
    dist_dil (by positivity), mul_pow]
  congr 1
  rw [dist_sq_bar hS (fun i => (h _ _).mem_event b) (fun i => (h _ _).mem_fit b)
    ((len x - (len x) ^ 2) * (len y - (len y) ^ 2))]
  · rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    rw [← sq, mul_div_cancel₀ _ (by positivity)]
  intro i j
  rw [(h _ _).orth (h ..), centered_pin hx, centered_pin hy]
  by_cases h₁ : i.1 = j.1 <;> by_cases h₂ : i.2 = j.2 <;> simp [Prod.ext_iff, h₁, h₂]

end Conjectures.Bsd.SeedC03.HeckeWeil.G.Screen

end
end
end FromHWGGridMean

/- C03.StageRef.Grid -/
noncomputable section FromC03StageRefGrid

noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.G.Stage
open AR Web Screen
open Dup (Pad)
variable {P : Type} {ν : P → ℝ} {S : Stage ν} {A B C D : S.F}
variable {z : S.Ref A} {w : S.Ref B}

abbrev tenRef (z : S.Ref A) (w : S.Ref B) : S.Ref ((Frame.box _ A B)) := fun v => (Web.ten _ (z v) (w v))

def powRef (z : S.Ref A) (n : ℕ) : S.Ref (powReg A n) := fun v => powPt (z v) n

lemma Valid.powRef (hz : S.Valid z) (n : ℕ) : S.Valid (powRef z n) := by
  induction n with
  | zero => exact S.valid_zero
  | succ n ih => exact hz.ten ih

def adj (z : S.Ref A) (x : S.X A) := S.prize z x - S.vol z * len x

def bill (z : S.Ref A) (x : S.X A) := S.h x + ↑(-adj z x : ℝ)

lemma bill_cost (hz : S.Valid z) : BTCost (bill z) := by
  have : bill z = (fun x => S.expense z x + ↑(-pair x (anchor (-S.vol z)) : ℝ)) := by
    funext x
    rw [bill, expense, add_assoc, ← WithTop.coe_add, pair_anchor, adj]
    congr 2
    ring
  rw [this]
  exact (S.expense_cost hz).add (btCost_neg_pair _)

lemma bill_eq (z : S.Ref A) {x} (hx : S.h x ≠ ⊤) :
    bill z x = ↑(len x * S.vol z - S.val z x : ℝ) := by
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hx
  rw [bill, adj, val, ← ht, ← WithTop.coe_add, WithTop.untopD_coe]
  congr 1
  ring

lemma adj_ten (hz : S.Valid z) (hw : S.Valid w) (x : S.X A) (y : S.X B) :
    adj (tenRef z w) (Web.ten _ x y) = adj z x + adj w y := by
  unfold adj tenRef
  rw [prize_ten S hz hw, vol_ten S hz hw, len_ten]
  ring

lemma adj_pow (hz : S.Valid z) (x : S.X A) (n : ℕ) :
    adj (powRef z n) (powPt x n) = n * adj z x := by
  induction n with
  | zero => simp [adj]
  | succ n ih =>
    rw [show powRef z (n+1) = tenRef z (powRef z n) from rfl, powPt_succ,
      adj_ten hz (hz.powRef n), ih, Nat.cast_succ]
    ring

lemma bill_zero (z : S.Ref A) : bill z 0 = 0 := by
  rw [bill, S.h_zero]
  simp [adj]

lemma bill_ten (hz : S.Valid z) (hw : S.Valid w) (x : S.X A) (y : S.X B) :
    bill (tenRef z w) (Web.ten _ x y) = bill z x + bill w y := by
  rw [bill, bill, bill, h_ten, adj_ten hz hw, neg_add, WithTop.coe_add, add_add_add_comm]

lemma bill_act (g : (Frame.Gate _ A B)) (z : S.Ref A) (x : S.X A) :
    bill (fun v => (Web.act _ g (z v))) ((Web.act _ g x)) = bill z x := by
  simp only [bill, adj, h_act, prize_act, vol, len_act]

lemma bill_shift (hz : S.Valid z) (x : S.X A) (t : ℝ) :
    bill z (shift x t) = bill z x := by
  unfold bill adj
  rw [h_shift, len_shift, Lat.rate_one, prize_shift S hz]
  congr 3
  ring

lemma arm {F : Frame} {E : F} {W : Web F} [CompleteCat W] (z : W E) (n : ℕ) :
    dist ((Web.ten _ (powPt z n) ((0 : W (powReg E n))))) ((Web.ten _ 0 (powPt z n))) =
      √n * dist ((Web.ten _ z (0 : W E))) ((Web.ten _ 0 z)) := by
  have h : drift ((Web.ten _ z (0 : W E))) ((Web.ten _ 0 z)) ^ 2 = 0 := by
    rw [drift_sq_ten, drift_comm 0 z, (short z 0).drift_sq, coupling, coupling,
      dist_comm (0 : W E) z]
    linarith only [(short z 0).box z 0]
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
  have t := dist_sq_pow ((Web.ten _ z (0 : W E))) ((Web.ten _ 0 z)) n
  rw [powPt_ten, powPt_ten, dist_act, h, mul_zero, add_zero] at t
  simpa using t

lemma centered_bound (v : P) (x y : S.X A) (z : S.Y v A) :
    charge (S.R v) x z - len z * len x - (charge (S.R v) y z - len z * len y) ≤
      dist x y * dist ((Web.ten _ z (0 : S.Y v A))) ((Web.ten _ 0 z)) := by
  have h := (S.solar v).four_point_charge
    ((Web.ten _ x (0 : S.X A))) ((Web.ten _ y 0)) ((Web.ten _ z 0)) ((Web.ten _ 0 z))
  simp only [dist_ten_r, Bare.charge_ten, (S.solar v).charge_zero_left,
    (S.solar v).charge_zero_right, len_zero] at h
  linarith only [h]

open Finset in
lemma adj_robust (hz : S.Valid z) :
    ∃ C : ℝ, ∀ n : ℕ, ∀ x y : S.X (powReg A n),
      adj (powRef z n) x - adj (powRef z n) y ≤ C * √n * dist x y := by
  classical
  obtain ⟨s, hs⟩ := hz.supp.exists
  refine ⟨∑ v ∈ s, ν v * dist ((Web.ten _ (z v) (0 : S.Y v A))) ((Web.ten _ 0 (z v))), fun n x y => ?_⟩
  have hs' : ∀ v ∉ s, powRef z n v = 0 := fun v hv => by simp [powRef, hs v hv]
  simp only [adj, S.prize_eq hs', S.vol_eq hs', sum_mul, ← sum_sub_distrib]

  apply sum_le_sum
  intro v _
  unfold powRef
  have h := mul_le_mul_of_nonneg_left (centered_bound v x y (powPt (z v) n)) (S.pos v).le
  rw [arm] at h
  linarith only [h]

lemma bill_robust (hr : Robust S) (hz : S.Valid z)
    (x : S.X A) (a : ℝ) (ha : ↑a < bill z x) :
    ∃ C : ℝ, ∀ n : ℕ, ∀ y : S.X (powReg A n),
      ↑(n*a - C * √n * dist y (powPt x n) : ℝ) ≤ bill (powRef z n) y := by
  have : ↑(a + adj z x : ℝ) < S.h x := by
    apply (WithTop.add_lt_add_iff_right (WithTop.coe_ne_top (a := -adj z x))).mp
    rw [← WithTop.coe_add, add_neg_cancel_right]
    exact ha
  obtain ⟨C, hC⟩ := hr x _ this
  obtain ⟨K, hK⟩ := adj_robust hz
  refine ⟨C + K, fun n y => le_trans ?_ (add_le_add (hC n y) le_rfl)⟩
  specialize hK n y (powPt x n)
  rw [adj_pow hz] at hK
  rw [← WithTop.coe_add, WithTop.coe_le_coe]
  linarith only [hK]

def PadRef (p : Pad A B) (z : S.Ref A) (w : S.Ref B) : Prop :=
  ∃ r : S.Ref p.rest, S.Valid r ∧ w = (fun v => (Web.act _ p.via (((Web.ten _ (z v) (r v))))))

lemma PadRef.flow {p : Pad A B} (h : PadRef p z w) (hz : S.Valid z) (x : S.X A) :
    bill w (p.flow x) = bill z x := by
  obtain ⟨r, hr, hw⟩ := h
  rw [Pad.flow, hw, bill_act p.via (tenRef z r), bill_ten hz hr, bill_zero, add_zero]

lemma PadRef.par {p : Pad A C} {q : Pad B D} {r s}
    (hp : PadRef p z r) (hq : PadRef q w s) :
    PadRef (p.par q) (tenRef z w) (tenRef r s) := by
  obtain ⟨r, hr, rfl⟩ := hp
  obtain ⟨s, hs, rfl⟩ := hq
  refine ⟨tenRef r s, hr.ten hs, ?_⟩
  funext v
  simp only [Pad.par, tenRef, act_seq, act_shuffle, act_par]

lemma PadRef.trans {p : Pad A B} {q : Pad B C} {r}
    (hp : PadRef p z w) (hq : PadRef q w r) :
    PadRef (p.trans q) z r := by
  obtain ⟨r, hr, rfl⟩ := hp
  obtain ⟨s, hs, rfl⟩ := hq
  refine ⟨tenRef r s, hr.ten hs, ?_⟩
  funext v
  simp only [Pad.trans, tenRef, act_seq, inv_assoc_act, act_par, act_id]

lemma padRef_needle (hz : S.Valid z) {n : ℕ} (i : Fin n) :
    PadRef (needle A i) z (powRef z n) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases <;> rw [needle]
    · exact ⟨_, hz.powRef n, funext fun v => ((S.Y v).act_id _).symm⟩
    · simp only [Fin.cases_succ]
      exact (ih _).trans ⟨_, hz, funext fun v => ((S.Y v).act_swap _ _).symm⟩

variable {x : S.X A} {y : S.X B}

lemma bill_average (hz : S.Valid z) (hw : S.Valid w) (b : Bool)
    (n : ℕ) [NeZero n] {a : ℝ} (he : ↑a = bill (tenRef z w) (event b x y)) :
    bill (powRef (tenRef z w) n) (Web.act _ ((powRecode S.F n).zip A B) (average x y b n)) ≤
      ↑(n * a : ℝ) := by
  let r := tenRef (powRef z n) (powRef w n)
  have er : powRef (tenRef z w) n = (fun v => Web.act _ ((powRecode S.F n).zip A B) (r v)) :=
    funext fun _ => powPt_ten ..
  have cr : BTCost (bill r) := bill_cost ((hz.powRef n).ten (hw.powRef n))
  rw [er, bill_act, average, dil_bar]
  apply le_trans (bar_jensen cr.lsc cr.convex (b := fun _ => n * a) _)
  · simp

  · intro i
    have ph := (padRef_needle hz i.1).par (padRef_needle hw i.2)
    rw [cr.homog (by positivity), pin, pin, event_flow,
      ph.flow (hz.ten hw), ← he, WithTop.coe_mul]

lemma bill_fit (hr : Robust S) (hz : S.Valid z) (hw : S.Valid w)
    (hx : IsInd x) (hy : IsInd y) (b : Bool) :
    bill (tenRef z w) (fit b x y) ≤ bill (tenRef z w) (event b x y) := by
  by_contra! h
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt h)
  obtain ⟨u, hau, hu⟩ := exists_between h
  obtain ⟨c, rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hu)
  rw [← ha, WithTop.coe_lt_coe] at hau
  obtain ⟨C, hC⟩ := bill_robust hr (hz.ten hw) _ _ hu
  let d := Real.sqrt ((len x - (len x) ^ 2) * (len y - (len y) ^ 2))
  obtain ⟨m, hm⟩ := exists_nat_gt (max (C * d / (c - a)) 0)
  rw [max_lt_iff, div_lt_iff₀ (sub_pos.mpr hau)] at hm
  have hm' : 0 < m := by exact_mod_cast hm.2
  have : NeZero (m ^ 2) := ⟨by positivity⟩
  specialize hC (m ^ 2) (Web.act _ ((powRecode S.F _).zip A B) (average x y b (m ^ 2)))
  rw [avg_error hx hy] at hC

  have hle := WithTop.coe_le_coe.mp (hC.trans (bill_average hz hw _ _ ha))
  rw [Nat.cast_pow, Real.sqrt_sq hm.2.le] at hle
  change _ - C * m * d ≤ _ at hle
  linarith only [hle, mul_lt_mul_of_pos_left hm.1 hm.2]

lemma event_cost (hr : Robust S) (hz : S.Valid z) (hw : S.Valid w)
    (ix : IsInd x) (iy : IsInd y) (hx : S.h x ≠ ⊤) (hy : S.h y ≠ ⊤) (b : Bool) :
    S.val (tenRef z w) (event b x y) ≤
      len (event b x y) * (S.vol z + S.vol w) +
        rateAt b (len y) * (S.val z x - len x * S.vol z) +
        rateAt b (len x) * (S.val w y - len y * S.vol w) := by
  have hf : S.h (event b x y) ≠ ⊤ := by
    obtain ⟨h1, h2⟩ := S.h_grid_finite hx hy
    cases b
    · exact h1
    · exact h2
  have h := bill_fit hr hz hw ix iy b
  rw [fit, bill_shift (hz.ten hw), bill_ten hz hw,
    (bill_cost hz).homog (rate_nonneg iy _), (bill_cost hw).homog (rate_nonneg ix _),
    bill_eq z hx, bill_eq w hy, bill_eq _ hf, S.vol_ten hz hw,
    ← WithTop.coe_mul, ← WithTop.coe_mul, ← WithTop.coe_add, WithTop.coe_le_coe] at h
  linarith only [h]

theorem gridTheory : GridTheory where
  val_grid := by
    intro P ν S A B hr z w hz hw x y ix iy hx hy d X Y
    have za : S.h (0 : S.X A) ≠ ⊤ := by rw [S.h_zero]; simp
    have zb : S.h (0 : S.X B) ≠ ⊤ := by rw [S.h_zero]; simp
    have lm : len (X ⊓ Y) = len x * len y := len_rect ix iy
    have lj : len (X ⊔ Y) = len x + len y - len x * len y := by
      rw [← lm, eq_sub_iff_add_eq, add_comm, len_val]
      simp [X, Y]
    let r := S.val z x * len y + len x * S.val w y
    have m : d (X ⊓ Y) ≤ r := by
      apply (event_cost hr hz hw ix iy hx hy false).trans
      rw [len_rect ix iy]
      simp only [r, rateAt, Bool.false_eq_true, ↓reduceIte]
      exact le_of_eq (by ring)
    have j : d (X ⊔ Y) ≤ d X + d Y - r := by
      apply (event_cost hr hz hw ix iy hx hy true).trans
      dsimp only [d, X, Y]
      rw [show event true x y = X ⊔ Y from rfl, lj, S.val_ten hz hw hx zb,
        S.val_ten hz hw za hy]
      simp only [r, rateAt, ↓reduceIte, val_at_zero, len_zero]
      exact le_of_eq (by ring)
    have t : d X + d Y ≤ d (X ⊓ Y) + d (X ⊔ Y) := by
      apply S.val_supermod (hz.ten hw) <;> simp [X, Y, h_ten, hx, hy, za, zb]
    constructor
    · change _ = r
      linarith only [m, j, t]
    · linarith only [m, j, t]

end Conjectures.Bsd.SeedC03.HeckeWeil.G.Stage

end
end FromC03StageRefGrid
