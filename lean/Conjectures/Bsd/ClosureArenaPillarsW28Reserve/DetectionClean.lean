import Mathlib
import Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.M20Edge
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.ConvexAndProd
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.TerminalAndTail

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-!
# ArenaTopClean.DetectionClean — Clean `SF/Assembly` (`LayoutV` through `contradictionV`)

Verbatim port of `OAI.NumberTheory.ShaAV.SF.Layout`, `ShaFiniteness.Assembly.Joint`,
and `OAI.NumberTheory.ShaAV.SF.Assembly.{Trial,Code,Rounds,Batch,MeterAux,Geometry,
Schedule,Identity,Detection}` over `Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.M20Edge`
and `ArenaTopClean.{ConvexAndProd,TerminalAndTail}`.

Clean self-contained proof stack over merged `M20Edge`.
-/

noncomputable section

namespace Conjectures.Bsd.ArenaTopClean.EdgeCtx.Asm

open Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR
open Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.ShaFiniteness
open Conjectures.Bsd.ArenaTopClean.EdgeCtx
open Conjectures.Bsd.ArenaTopClean.EdgeCtx.Term
open Filter MeasureTheory Set Topology
open scoped unitInterval ENNReal

/-! ## 1. `LayoutV` (`OAI/ShaAV/SF/Layout.lean`) -/

structure LayoutV (u : ParamV) (M : Type) where
  y : Reg u.Γ
  mark : Reg M
  disj : Disjoint y.bits mark.bits

namespace LayoutV

variable {u : ParamV} {M : Type} (l : LayoutV u M)

def bits : Finset ℕ := l.y.bits ∪ l.mark.bits

def shift (f : M → u.Γ) : Gate :=
  (l.y.prod l.mark l.disj).gate {
    toFun := fun p => (p.1 - f p.2, p.2)
    invFun := fun p => (p.1 + f p.2, p.2)
    left_inv := fun _ => by simp
    right_inv := fun _ => by simp
  }

def perm : Equiv.Perm u.Γ →* Gate := l.y.gate

theorem shift_on (f : M → u.Γ) : (l.shift f).On l.bits :=
  Reg.gate_on (l.y.prod l.mark l.disj) _

theorem shift_eq (f : M → u.Γ) (w : TapeBits) :
    l.shift f w = l.y.put w (l.y w - f (l.mark w)) := by
  rw [shift, Reg.gate_eq, Reg.prod_put, Reg.prod_apply]
  simp

theorem shift_out (f : M → u.Γ) (w : TapeBits) {i : ℕ} (hi : i ∉ l.y.bits) :
    l.shift f w i = w i := by rw [shift_eq, Reg.put_out _ _ _ hi]

@[simp] theorem y_shift (f : M → u.Γ) (w : TapeBits) :
    l.y (l.shift f w) = l.y w - f (l.mark w) := by rw [shift_eq, Reg.put_apply]

@[simp] theorem mark_shift (f : M → u.Γ) (w : TapeBits) :
    l.mark (l.shift f w) = l.mark w := by rw [shift_eq, Reg.put_disjoint _ l.disj.symm]

@[simp] theorem shift_zero : l.shift 0 = 1 :=
  Gate.ext fun _ => by simp [shift_eq]

theorem shift_add (f g : M → u.Γ) : l.shift (f + g) = l.shift f * l.shift g :=
  Gate.ext fun w => by
    rw [Gate.mul_apply, shift_eq, shift_eq, y_shift, mark_shift, shift_eq, Reg.put_put,
        sub_sub, Pi.add_apply, add_comm]

theorem shift_neg (f : M → u.Γ) : l.shift (-f) = (l.shift f)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← shift_add, neg_add_cancel, shift_zero])

@[simp] theorem y_inv_shift (f : M → u.Γ) (w : TapeBits) :
    l.y ((l.shift f)⁻¹ w) = l.y w + f (l.mark w) := by
  rw [← shift_neg, y_shift, Pi.neg_apply, sub_neg_eq_add]

@[simp] theorem mark_inv_shift (f : M → u.Γ) (w : TapeBits) :
    l.mark ((l.shift f)⁻¹ w) = l.mark w := by rw [← shift_neg, mark_shift]

end LayoutV

/-! ## 2. `pair_phi_joint` (`ShaFiniteness/Assembly/Joint.lean`) -/

section JointSec

variable {ι : Type} (Idx : ι → Set ℕ)

private def jmask (J : Finset ι) : Set ℕ := ⋃ i ∈ J, Idx i

variable (hd : Pairwise (fun i j => Disjoint (Idx i) (Idx j)))

include hd in
private lemma jdisj {J : Finset ι} {i} (hi : i ∉ J) : Disjoint (Idx i) (jmask Idx J) := by
  simp only [jmask, disjoint_iUnion_right]
  exact fun _ hj => hd (ne_of_mem_of_not_mem hj hi).symm

section
variable {A : ι → Type} (r : ∀ i, TapeBits → A i)

private def jointR (J : Finset ι) (x : TapeBits) (i : J) := r i x

private structure LocalFamily : Prop where
  bal : ∀ i, Balanced (r i)
  dep : ∀ i, DependsOn (r i) (Idx i)

namespace LocalFamily
variable {Idx r}

private lemma js (h : LocalFamily Idx r) (J) :
    DependsOn (jointR r J) (jmask Idx J) :=
  fun _ _ a => funext fun i => h.dep i (fun _ hk =>
    a _ (mem_iUnion₂.mpr ⟨i, i.prop, hk⟩))

include hd

private lemma jb (h : LocalFamily Idx r) (J) : Balanced (jointR r J) :=
  Balanced.pi (fun i => h.bal i.val) (fun i => h.dep i.val)
    (fun _ _ ne => hd (fun e => ne (Subtype.ext e)))

variable [FlagTheory.{1}] {L : Type 1} [RankLat L] (m : Meter (F L))

private lemma add [DecidableEq ι] (h : LocalFamily Idx r)
    {i} {J : Finset ι} (hi : i ∉ J) :
    m.read (jointR r (insert i J)) = cadd (m.read (r i)) (m.read (jointR r J)) := by
  have both := (h.bal i).prod (h.jb hd J) (h.dep i) (h.js _) (jdisj Idx hd hi)
  rw [← m.read_prod both]
  apply m.read_congr (h.jb hd _) both
  intro x y
  simp only [funext_iff, Subtype.forall, jointR, Finset.mem_insert, Prod.mk.injEq]
  constructor
  · intro e
    exact ⟨e _ (.inl rfl), fun _ hj => e _ (.inr hj)⟩
  · rintro ⟨a, b⟩ j (rfl | hj)
    · exact a
    · exact b _ hj

private lemma all [Fintype ι] (h : LocalFamily Idx r) :
    m.read (fun x i => r i x) = m.read (jointR r Finset.univ) := by
  apply m.read_congr (Balanced.pi h.bal h.dep hd) (h.jb hd _)
  intro x y
  simp [funext_iff, jointR, Subtype.forall]

end LocalFamily
end

variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ} {s : Ops.Site w B}
  (T : TensorModel s)

include hd

theorem pair_phi_joint [Fintype ι] {A C : ι → Type}
    (r : V → ∀ i, TapeBits → A i) (q : ∀ i, TapeBits → C i)
    (rb : ∀ v i, Balanced (r v i)) (rd : ∀ v i, DependsOn (r v i) (Idx i))
    (qb : ∀ i, Balanced (q i)) (qd : ∀ i, DependsOn (q i) (Idx i)) :
    pair (T.phi (fun v => s.meter.read (fun x i => r v i x)))
        (s.meter.read (fun x i => q i x)) =
      ∑ i, pair (T.phi (fun v => s.meter.read (r v i))) (s.meter.read (q i)) := by
  classical
  have hr (v) : LocalFamily Idx (r v) := ⟨rb v, rd v⟩
  have hq : LocalFamily Idx q := ⟨qb, qd⟩
  simp_rw [fun v => (hr v).all hd s.meter, hq.all hd s.meter]
  generalize (Finset.univ : Finset ι) = J
  induction J using Finset.induction_on with
  | empty => rw [s.meter.read_subsingleton (jointR q ∅), pair_zero_right, Finset.sum_empty]
  | @insert i J hi ih =>
    simp_rw [fun v => (hr v).add hd s.meter hi, hq.add hd s.meter hi]
    have h := jdisj Idx hd hi
    have f v := s.meter.ch_read (rb v i) (rd v i)
    have g v := s.meter.ch_read ((hr v).jb hd J) ((hr v).js _)
    have a := T.ch_on (s.meter.ch_read (qb i) (qd i))
    have b := T.ch_on (s.meter.ch_read (hq.jb hd J) (hq.js _))
    rw [T.phi_add h f g, T.block.pair_rect h (T.phi_on f) (T.phi_on g) a b, ih, Finset.sum_insert hi]
    simp

end JointSec

/-! ## 3. Parameter helper inequalities (replacing `money`) -/

lemma paramV_Y_ge_exp (u : ParamV) : (1e100 : ℝ) ≤ (u.Y : ℝ) :=
  (by linarith [Real.add_one_le_exp (1e100 : ℝ)] : (1e100 : ℝ) ≤ Real.exp 1e100).trans u.y_big

lemma paramV_Y_ge_one (u : ParamV) : (1 : ℝ) ≤ (u.Y : ℝ) :=
  (by norm_num : (1 : ℝ) ≤ 1e100).trans (paramV_Y_ge_exp u)

lemma paramV_Y_le_X (u : ParamV) : (u.Y : ℝ) ≤ u.X := by
  have ht1 : (1 : ℝ) ≤ u.t := by exact_mod_cast u.t_pos
  have h1 : (u.Y : ℝ) ≤ (u.t : ℝ) ^ (1e-8 : ℝ) := u.y_small
  have h2 : (u.t : ℝ) ^ (1e-8 : ℝ) ≤ (u.t : ℝ) ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
  rw [Real.rpow_one] at h2
  have htX : (u.t : ℝ) ≤ u.X := by
    change (u.t : ℝ) ≤ u.r
    rw [u.r_eq]
    exact_mod_cast (Nat.lt_two_pow_self (n := u.t)).le
  exact (h1.trans h2).trans htX

/-! ## 4. `Trial` (`OAI/ShaAV/SF/Assembly/Trial.lean`) -/

structure DimensionsV (u : ParamV) (n k : ℕ) : Prop where
  blocks : (n : ℝ) = (u.Y : ℝ) ^ 40
  digits : (k : ℝ) = u.steps

def targetV (u : ParamV) : ℝ := (u.Y : ℝ) ^ 31
def multiplierV (u : ParamV) : ℝ := u.P * u.L / √u.h
def shrinkV (u : ParamV) : ℝ := 1 / (u.Y : ℝ) ^ 4
def normerV (u : ParamV) : ℝ := shrinkV u * (√u.g)⁻¹

lemma shrinkV_pos {u : ParamV} : 0 < shrinkV u := by
  unfold shrinkV; have := u.Y_pos; positivity

lemma shrinkV_le_one {u : ParamV} : shrinkV u ≤ 1 := by
  unfold shrinkV
  have hY1 : (1 : ℝ) ≤ (u.Y : ℝ) := paramV_Y_ge_one u
  have hY4 : (1 : ℝ) ≤ (u.Y : ℝ) ^ 4 := one_le_pow₀ hY1
  exact div_le_one_of_le₀ hY4 (by linarith)

lemma multiplierV_pos {u : ParamV} : 0 < multiplierV u := by
  unfold multiplierV
  have := u.P_pos; have := u.L_pos; have := u.h_pos; positivity

lemma normer_posV {u : ParamV} : 0 < normerV u := by
  unfold normerV
  have := shrinkV_pos (u := u); have := u.g_pos; positivity

section
variable (u : ParamV) (n k : ℕ)
abbrev WordV := Step n k → (u.Box × u.Γ) × Fin u.r
abbrev TagsV := Step n k → u.Γ
variable {u n k}

def tagsV (q : Fin u.d → u.Γ) (e : Fin u.d → ℤ) (w : WordV u n k) : TagsV u n k :=
  fun step => tagV q e (w step).1.1 (w step).1.2 (w step).2

def offsetV (τ : Fin k → u.Γ) (step : Step n k) (ℓ : Bool)
    (f : u.Box → u.Γ) (w : WordV u n k) : u.Γ :=
  f (w step).1.1 + (if ℓ then ((w step).2 : ℕ) • τ step.2 else 0)

def movesV (l : LayoutV u (WordV u n k)) (τ : Fin k → u.Γ) : Moves n k :=
  fun step ℓ => range fun f => l.shift (offsetV τ step ℓ f)

end

variable {u : ParamV} {n k : ℕ}

section TrialSite
variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}

def testRV (s : Ops.Site w B) (q : V → Fin u.d → u.Γ)
    (l : LayoutV u (WordV u n k)) (e : Fin u.d → ℤ) (v : V) : s.X :=
  dil (multiplierV u) (s.meter.read (tagsV (q v) e ∘ l.mark))

def signalV (s : Ops.Site w B) {M : Type} (l : LayoutV u M) : s.X :=
  dil (normerV u) (s.meter.read l.y)

def ReadyV (s : Ops.Site w B) (q : V → Fin u.d → u.Γ)
    (bill : ℚ → (B → ℝ) → ℝ) : Prop :=
  ∀ n k, DimensionsV u n k →
  ∀ (l : LayoutV u (WordV u n k)) (τ : Fin k → u.Γ) (e : Fin u.d → ℤ),
    IsEdgeV e → (∀ v, Balanced (tagsV (q v) e ∘ l.mark)) →
      Winnable s.meter (movesV l τ) (signalV s l)
        (s.leaf (testRV s q l e)) (fun a => bill a s.budget ≤ 21) (targetV u)

end TrialSite

/-! ## 5. `CodeV` (`OAI/ShaAV/SF/Assembly/Code.lean`) -/

structure CodeV (u : ParamV) (k : ℕ) where
  τ : Fin k → u.Γ
  encode : (Fin k → Fin u.r) ≃ u.Γ
  eq (b) : encode b = ∑ i, ((b i : Fin u.r) : ℕ) • τ i

private theorem place_valuesV (u : ParamV) {m : ℕ} (h : u.D = u.r ^ m) :
    Nonempty (CodeV u (m * (2 * u.dim))) := by
  let p (i : Fin m) : ZMod u.D := (u.r : ZMod u.D) ^ i.val
  let e₀ : Fin u.D ≃ ZMod u.D :=
    ⟨fun i => (i.val : ZMod u.D), fun z => ⟨z.val, z.val_lt⟩,
      fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt), ZMod.natCast_zmod_val⟩
  let e : (Fin m → Fin u.r) ≃ ZMod u.D :=
    finFunctionFinEquiv.trans ((finCongr h.symm).trans e₀)
  have e_apply (b) : e b = ∑ i, ((b i : Fin u.r) : ℕ) • p i := by
    change ((finFunctionFinEquiv b).val : ZMod u.D) = _
    rw [finFunctionFinEquiv_apply]
    simp [p, nsmul_eq_mul]
  let f : Fin (2 * u.dim) × Fin m ≃ Fin (m * (2 * u.dim)) :=
    (Equiv.prodComm _ _).trans finProdFinEquiv
  let value (i : Fin (2 * u.dim) × Fin m) : u.Γ :=
    fun j => if i.1 = j then p i.2 else 0
  refine ⟨⟨value ∘ f.symm,
    ((Equiv.arrowCongr f.symm (Equiv.refl _)).trans (Equiv.curry ..)).trans
      (Equiv.piCongrRight fun _ => e), fun b => ?_⟩⟩
  rw [← Equiv.sum_comp f, Fintype.sum_prod_type]
  funext j
  change e (fun i => b (f (j, i))) = _
  simp [e_apply, value, Finset.sum_apply]

theorem exists_dimensions_codeV (u : ParamV) :
    ∃ n k, DimensionsV u n k ∧ Nonempty (CodeV u k) :=
  ⟨u.Y ^ 40, u.steps, ⟨Nat.cast_pow .., rfl⟩, place_valuesV u u.D_eq⟩

namespace CodeV
variable (c : CodeV u k)

def partialSum (t : Fin (k + 1)) (b : Fin k → Fin u.r) : u.Γ :=
  ∑ i, if i.castSucc < t then (b i).val • c.τ i else 0

@[simp] theorem partialSum_zero (b) : c.partialSum 0 b = 0 := by
  simp [partialSum]

@[simp] theorem partialSum_last (b) : c.partialSum (Fin.last k) b = c.encode b := by
  simp [partialSum, c.eq]

theorem partialSum_succ (j : Fin k) (b : Fin k → Fin u.r) :
    c.partialSum j.succ b = c.partialSum j.castSucc b + (b j).val • c.τ j := by
  rw [← sub_eq_iff_eq_add', partialSum, partialSum, ← Finset.sum_sub_distrib,
    Fintype.sum_eq_single j]
  · simp
  · intro i h
    have hj : i.castSucc < j.succ ↔ i.castSucc < j.castSucc := by
      have hn : i.val ≠ j.val := fun e => h (Fin.ext e)
      change i.val < j.val + 1 ↔ i.val < j.val
      omega
    simp only [hj, sub_self]

end CodeV

/-! ## 6. `Rounds` (`OAI/ShaAV/SF/Assembly/Rounds.lean`) -/

def locsV (m : WordV u n k) (step : Step n k) : u.Box × u.Γ := (m step).1
def digitsV (m : WordV u n k) (j : Fin n) (i : Fin k) := (m (j, i)).2

namespace CodeV
variable (c : CodeV u k) (l : LayoutV u (WordV u n k))

abbrev Pref (u : ParamV) (n k : ℕ) (j : Fin (n + 1)) :=
  (Step n k → u.Box × u.Γ) × (Fin j.val → u.Γ)

def pref (j : Fin (n + 1)) (m : WordV u n k) : Pref u n k j :=
  (locsV m, fun a => c.encode (digitsV m (a.castLE (Nat.le_of_lt_succ j.isLt))))

def fullEquiv : WordV u n k ≃ Pref u n k (Fin.last n) :=
  (Equiv.arrowProdEquivProdArrow _ _ _).trans <|
  Equiv.prodCongr (Equiv.refl _) <|
  (Equiv.curry ..).trans (Equiv.piCongrRight fun _ => c.encode)

theorem pref_last (m : WordV u n k) : c.pref (Fin.last n) m = c.fullEquiv m := rfl

def split (u : ParamV) (k : ℕ) (j : Fin n) :
    Pref u n k j.succ ≃ Pref u n k j.castSucc × u.Γ :=
  (Equiv.prodCongr (Equiv.refl _) <|
    (Fin.snocEquiv (fun _ : Fin (j.val + 1) => u.Γ)).symm.trans (Equiv.prodComm ..)).trans
    (Equiv.prodAssoc ..).symm

theorem pref_zero_iff (m m' : WordV u n k) :
    c.pref 0 m = c.pref 0 m' ↔ locsV m = locsV m' :=
  ⟨fun h => congrArg Prod.fst h, fun h => Prod.ext h (show (_ : Fin 0 → _) = _
    from funext fun i => Fin.elim0 i)⟩

def r (j : Fin (n + 1)) := c.pref j ∘ l.mark

theorem dep_r (j) : DependsOn (c.r l j) l.mark.bits :=
  fun _ _ h => congrArg (c.pref j) (l.mark.dep h)

theorem balanced_r (j) : Balanced (c.r l j) := by
  induction j using Fin.reverseInduction with
  | last => exact l.mark.balanced.equiv c.fullEquiv
  | cast j ih => exact (ih.equiv (split u k j)).fst

def tRead (j) (w : TapeBits) := (c.r l j w, l.y w)

theorem balanced_t (j) : Balanced (c.tRead l j) :=
  (c.balanced_r l j).prod l.y.balanced (c.dep_r l j) l.y.dep
    (Finset.disjoint_coe.mpr l.disj.symm)

def minus (j : Fin n) (i : Fin (k + 1)) (w : TapeBits) :=
  l.y w - c.partialSum i (digitsV (l.mark w) j)

def midRead (j : Fin n) (i) (w : TapeBits) := (c.r l j.castSucc w, c.minus l j i w)

theorem mid_zero (j) : c.midRead l j 0 = c.tRead l j.castSucc := by
  funext w
  simp [midRead, minus, tRead]

theorem balanced_mid (j i) : Balanced (c.midRead l j i) := by
  let g := l.shift (fun m => c.partialSum i (digitsV m j))
  have e : c.midRead l j i = fun w => c.tRead l j.castSucc (g w) := by
    funext w
    simp [midRead, minus, tRead, g, r]
  rw [e]
  exact (c.balanced_t l _).gate g

theorem balanced_minus (j i) : Balanced (c.minus l j i) :=
  (c.balanced_mid l j i).snd

private def redistribute (u : ParamV) (k : ℕ) (j : Fin n) :
    (Pref u n k j.succ × u.Γ) ≃ (Pref u n k j.castSucc × u.Γ) × u.Γ :=
  (Equiv.prodCongr (split u k j) (Equiv.refl _)).trans {
    toFun := fun ((p, b), y) => ((p, y - b), y)
    invFun := fun ((p, z), y) => ((p, y - z), y)
    left_inv := by simp [Function.LeftInverse]
    right_inv := by simp [Function.RightInverse, Function.LeftInverse]
  }

theorem renewal (j : Fin n) :
    ∃ e : (Pref u n k j.succ × u.Γ) ≃ (Pref u n k j.castSucc × u.Γ) × u.Γ,
    ∀ w, e (c.tRead l j.succ w) = (c.midRead l j (Fin.last k) w, l.y w) := by
  refine ⟨redistribute u k j, fun w => ?_⟩
  rw [midRead, minus, partialSum_last]
  rfl

theorem fixed_r (j i b g) (hg : g ∈ movesV l c.τ (j, i) b) (w) :
    c.r l j.castSucc (g w) = c.r l j.castSucc w := by
  obtain ⟨f, rfl⟩ := hg
  simp [r]

theorem step_mid (j i b g) (hg : g ∈ movesV l c.τ (j, i) b) (x y) :
    c.midRead l j (side i b) x = c.midRead l j (side i b) y ↔
      c.midRead l j i.castSucc (g x) = c.midRead l j i.castSucc (g y) := by
  simp_rw [midRead, c.fixed_r l j i b g hg, Prod.mk.injEq]
  apply and_congr_right
  intro h
  have e : locsV (l.mark x) = locsV (l.mark y) := congrArg Prod.fst h
  obtain ⟨f, rfl⟩ := hg
  have shift (w) :
      c.minus l j i.castSucc (l.shift (offsetV c.τ (j, i) b f) w) =
        c.minus l j (side i b) w - f (locsV (l.mark w) (j, i)).1 := by
    cases b <;>
      simp [minus, offsetV, locsV, partialSum_succ, digitsV, side_false, side_true] <;> abel
  rw [shift, shift, e, sub_left_inj]

end CodeV

/-! ## 7. `BatchV` (`OAI/ShaAV/SF/Assembly/Batch.lean`) -/

structure BatchV (u : ParamV) (n k : ℕ) where
  packet : Step n k → PacketV u
  disj : Pairwise (fun i j => Disjoint (packet i).bits (packet j).bits)
  l : LayoutV u (WordV u n k)
  mark (x) : l.mark x = fun i => (packet i).full x

lemma BatchV.exists_batch (u : ParamV) (n k : ℕ) : Nonempty (BatchV u n k) := by
  obtain ⟨p, h, -⟩ := PacketV.exists_family u (Step n k) infinite_univ
  let r : Reg (WordV u n k) := Reg.pi (fun i => (p i).full) h
  have : ∃ a : ℕ, Nat.card u.Γ = 2 ^ a := by
    rw [u.card_Γ, u.D_dyadic, ← pow_mul]; exact ⟨_, rfl⟩
  obtain ⟨y, d⟩ := Reg.exists_disjoint this.choose_spec r.bits
  exact ⟨p, h, ⟨y, r, d⟩, fun _ => rfl⟩

namespace BatchV
variable (b : BatchV u n k)

abbrev bits (i : Step n k) : Set ℕ := (b.packet i).bits

lemma disjoint : Pairwise (fun i j => Disjoint (b.bits i) (b.bits j)) :=
  fun _ _ h => Finset.disjoint_coe.mpr (b.disj h)

lemma tag_eq (q e) :
    tagsV q e ∘ b.l.mark = fun x i => (b.packet i).tag q e x := by
  funext x i
  rw [Function.comp_apply, b.mark]
  rfl

lemma balanced (q e) : Balanced (tagsV q e ∘ b.l.mark) := by
  rw [b.tag_eq]
  exact Balanced.pi (fun _ => PacketV.balanced_tag ..) (fun _ => PacketV.tag_dep ..) b.disjoint

lemma locs_eq (x) : locsV (b.l.mark x) = fun i => (b.packet i).m x := by
  rw [b.mark]; rfl

lemma m_dep (i) : DependsOn (b.packet i).m (b.bits i) :=
  fun _ _ h => (b.packet i).m.dep (fun _ hj => h _ ((b.packet i).m_subset hj))

lemma m_bal : Balanced (fun x i => (b.packet i).m x) :=
  Balanced.pi (fun _ => Reg.balanced _) b.m_dep b.disjoint

lemma full_bal : Balanced (fun x i => (b.packet i).full x) :=
  Balanced.pi (fun _ => Reg.balanced _) (fun _ => Reg.dep _) b.disjoint

end BatchV

/-! ## 8. `MeterAux` (`OAI/ShaAV/SF/Assembly/MeterAux.lean`) -/

def tailV (u : ParamV) : ℝ := 1 / (u.Y : ℝ) ^ 15

lemma tailV_pos {u : ParamV} : 0 < tailV u := by
  unfold tailV; have := u.Y_pos; positivity

lemma tail_boundV : tailV u ≤ tail := by
  unfold tailV tail
  have hY : (1e100 : ℝ) ≤ (u.Y : ℝ) := paramV_Y_ge_exp u
  have h1 : (1e100 : ℝ) ≤ (u.Y : ℝ) ^ 15 :=
    hY.trans (le_self_pow₀ (paramV_Y_ge_one u) (by norm_num))
  rw [div_le_iff₀ (by have := u.Y_pos; positivity)]
  linarith

section MeterAuxSec
variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ} (s : Ops.Site w B)

theorem ch_signalV {M} (l : LayoutV u M) : s.meter.Ch l.y.bits (signalV s l) :=
  (s.meter.ch_read l.y.balanced l.y.dep).dil _

theorem len_signalV {M} (l : LayoutV u M) : len (signalV s l) = 0 := by
  simp [signalV, len_dil normer_posV.le]

theorem dist_trim_leV (a : s.X) {r : TapeBits → u.Γ} (hr : Balanced r) :
    let x := dil (normerV u) (s.meter.read r)
    dist (cadd a x) (trim a (cadd a x)) ≤ tailV u := by
  intro x
  have hcut : -cutoff ≤ cutoff := by linarith [cutoff_pos]
  let y := clip x (-cutoff) cutoff
  have test : cadd a y ∈ Icc (shift a (-cutoff)) (shift a cutoff) := by
    have hc := inCap_clip x hcut
    rw [← cadd_anchor, ← cadd_anchor]
    exact ⟨cadd_mono le_rfl hc.1, cadd_mono le_rfl hc.2⟩
  apply ((projects_Icc (cadd a x) (monotone_shift a hcut)).dist_le test).trans
  apply (dist_cadd_le ..).trans
  rw [dist_self, zero_add]
  apply (sq_le_sq₀ dist_nonneg tailV_pos.le).mp
  have h := s.meter.law_dil_read hr (normer_posV (u := u)).le
  rw [s.normalized, ENNReal.ofReal_one, one_smul] at h
  have hnorm : normerV u ^ 2 * u.g = shrinkV u ^ 2 := by
    unfold normerV
    rw [mul_pow, inv_pow, Real.sq_sqrt u.g_pos.le, mul_assoc, inv_mul_cancel₀ u.g_pos.ne', mul_one]
  change displ 0 x = ProbabilityTheory.gaussianReal 0 (Real.toNNReal (normerV u ^ 2 * u.g)) at h
  rw [hnorm] at h
  refine (gaussian_clip h cutoff_pos).trans ?_
  rw [Real.coe_toNNReal _ (sq_nonneg _)]
  unfold shrinkV tailV cutoff
  have hY1 : (1 : ℝ) ≤ (u.Y : ℝ) := paramV_Y_ge_one u
  have hYp : (0 : ℝ) < (u.Y : ℝ) := by linarith
  have hY30 : (u.Y : ℝ) ^ 30 ≤ (u.Y : ℝ) ^ 32 := pow_le_pow_right₀ hY1 (by norm_num)
  have hpow : (1 / (u.Y : ℝ) ^ 4) ^ 2 = 1 / (u.Y : ℝ) ^ 8 := by field_simp
  have hpow4 : (1 / (u.Y : ℝ) ^ 8) ^ 4 = 1 / (u.Y : ℝ) ^ 32 := by field_simp
  have hpowt : (1 / (u.Y : ℝ) ^ 15) ^ 2 = 1 / (u.Y : ℝ) ^ 30 := by field_simp
  rw [hpow, hpow4, hpowt]
  have hc6 : (1e6 : ℝ) ≤ (1e90 : ℝ) ^ 6 := by norm_num
  have hcpos : (0 : ℝ) < (1e90 : ℝ) ^ 6 := by norm_num
  calc (1e6 : ℝ) * (1 / (u.Y : ℝ) ^ 32) / (1e90 : ℝ) ^ 6
      = ((1e6 : ℝ) / (1e90 : ℝ) ^ 6) * (1 / (u.Y : ℝ) ^ 32) := by ring
    _ ≤ 1 * (1 / (u.Y : ℝ) ^ 32) := by
        gcongr; exact div_le_one_of_le₀ hc6 hcpos.le
    _ = 1 / (u.Y : ℝ) ^ 32 := one_mul _
    _ ≤ 1 / (u.Y : ℝ) ^ 30 := by gcongr

end MeterAuxSec

/-! ## 9. `Geometry` (`OAI/ShaAV/SF/Assembly/Geometry.lean`) -/

section GeomSec
variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}
variable (s : Ops.Site w B)
variable {q : V → Fin u.d → u.Γ} {l : LayoutV u (WordV u n k)} {e : Fin u.d → ℤ}
variable (hb : ∀ v, Balanced (tagsV (q v) e ∘ l.mark))
include hb

lemma ch_testRV (v) : s.meter.Ch l.mark.bits (testRV s q l e v) :=
  (s.meter.ch_read (hb v) (fun _ _ h => congrArg (tagsV (q v) e) (l.mark.dep h))).dil _

lemma shift_testRV (f : WordV u n k → u.Γ) (v) :
    s.meter.act (l.shift f) (testRV s q l e v) = testRV s q l e v := by
  unfold testRV
  rw [Meter.act, gateAct_dil, ← Meter.act, s.meter.act_read _ (hb v) (hb v) (by simp)]

lemma invariant_leafV (τ a) :
    Invariant s.meter (movesV l τ) (s.leaf (testRV s q l e) a) := by
  rintro _ _ _ ⟨f, rfl⟩
  rw [Ops.Site.leaf, Meter.act, gateAct_dil, ← Meter.act, ← s.law.act]
  refine congrArg (fun Q => dil _ (s.price Q)) (funext fun v => ?_)
  rw [Meter.act, gateAct_dil, ← Meter.act, shift_testRV s hb]

variable {s} (T : TensorModel s)

include T in
lemma orthogonal_leafV (a) :
    pair (s.leaf (testRV s q l e) a) (signalV s l) = 0 := by
  have h : T.block.On l.mark.bits (s.leaf (testRV s q l e) a) :=
    (T.price_on (fun v => (ch_testRV s hb v).dil _)).dil _
  rw [T.block.pair_eq (Finset.disjoint_coe.mpr l.disj.symm)
    h (T.ch_on (ch_signalV ..)), len_signalV, mul_zero]

lemma invariant_phiV (τ) :
    Invariant s.meter (movesV l τ) (T.phi (testRV s q l e)) := by
  rintro _ _ _ ⟨f, rfl⟩
  rw [← T.law.act]
  simp_rw [shift_testRV s hb]

end GeomSec

/-! ## 10. `Schedule` (`OAI/ShaAV/SF/Assembly/Schedule.lean`) -/

section SchedSec
variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}

namespace CodeV
variable (c : CodeV u k) (s : Ops.Site w B) (l : LayoutV u (WordV u n k))

def endpoint (j : Fin (n + 1)) : s.X :=
  dil (normerV u) (s.meter.read (c.tRead l j))

def moving (j : Fin n) (i : Fin (k + 1)) : s.X :=
  dil (normerV u) (s.meter.read (c.midRead l j i))

def base (j : Fin (n + 1)) : s.X :=
  dil (normerV u) (s.meter.read (c.r l j))

lemma endpoint_add (j) :
    c.endpoint s l j = cadd (c.base s l j) (signalV s l) := by
  unfold endpoint base signalV
  rw [← dil_cadd]
  exact congrArg _ (s.meter.read_prod (c.balanced_t l j))

lemma moving_tail (j i) :
    dist (c.moving s l j i) (trim (c.base s l j.castSucc) (c.moving s l j i)) ≤ tailV u := by
  have joint : s.meter.read (c.midRead l j i) =
      cadd (s.meter.read (c.r l j.castSucc)) (s.meter.read (c.minus l j i)) :=
    s.meter.read_prod (c.balanced_mid l j i)
  unfold moving base
  rw [joint, dil_cadd]
  exact dist_trim_leV s _ (c.balanced_minus l j i)

lemma span : dist (c.endpoint s l (Fin.last n)) (c.endpoint s l 0) = shrinkV u * √n := by
  have refines (x y) (h : c.tRead l (Fin.last n) x = c.tRead l (Fin.last n) y) :
      c.tRead l 0 x = c.tRead l 0 y := by
    simp only [tRead, r, Function.comp_apply, pref_last,
      Prod.mk.injEq, Equiv.apply_eq_iff_eq] at h ⊢
    rw [h.1, h.2]
    exact ⟨rfl, rfl⟩
  have card :
      (Nat.card (Pref u n k (Fin.last n) × u.Γ) : ℝ) =
        (Nat.card (Pref u n k 0 × u.Γ) : ℝ) * (Nat.card u.Γ : ℝ) ^ n := by
    unfold Pref
    simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin, Fin.val_last, Fin.val_zero,
      pow_zero, mul_one, Nat.cast_mul, Nat.cast_pow]
    ring
  have h₁ : (Nat.card (Pref u n k 0 × u.Γ) : ℝ) ≠ 0 := by
    exact_mod_cast (c.balanced_t l 0).card_pos.ne'
  have h₂ : (Nat.card u.Γ : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  unfold endpoint
  rw [dist_dil normer_posV.le, normerV, mul_assoc]
  congr 1
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, s.meter.dist_read_sq (c.balanced_t l _) (c.balanced_t l _) refines,
    card, Real.log_mul h₁ (pow_ne_zero _ h₂), Real.log_pow, add_sub_cancel_left, s.normalized,
    inv_pow, Real.sq_sqrt u.g_pos.le, ← ParamV.g, Real.sq_sqrt (by positivity)]
  rw [one_mul, mul_left_comm, inv_mul_cancel₀ u.g_pos.ne', mul_one]

lemma reset (j) :
    cadd (c.moving s l j (Fin.last k)) (signalV s l) = c.endpoint s l j.succ := by
  obtain ⟨e, he⟩ := c.renewal l j
  have joint := (c.balanced_t l j.succ).equiv e
  simp_rw [he] at joint
  have read := s.meter.read_equiv (c.balanced_t l j.succ) e
  simp_rw [he] at read
  rw [s.meter.read_prod joint] at read
  unfold moving signalV endpoint
  rw [← dil_cadd, read]

def schedule : Schedule s.meter (movesV l c.τ) (signalV s l) where
  T := c.endpoint s l
  D := c.moving s l
  A j := c.base s l j.castSucc
  ch_S := (ch_signalV s l).mono (subset_univ _)
  ch_D j i := (s.meter.ch_read (c.balanced_mid l j i) (dependsOn_univ _)).dil _
  start j := by rw [moving, mid_zero, endpoint]
  renew := c.reset s l
  span := by rw [c.span s l]; exact mul_le_of_le_one_left (by positivity) shrinkV_le_one
  tail_le j i := (c.moving_tail s l j i).trans tail_boundV
  exists_move _ _ _ := range_nonempty _
  step_D j i b g hg := by
    unfold moving
    rw [Meter.act, gateAct_dil, ← Meter.act, s.meter.act_read g
      (c.balanced_mid l _ _) (c.balanced_mid l _ _)
      (c.step_mid l j i b g hg)]
  step_A j i b g hg := by
    unfold base
    rw [Meter.act, gateAct_dil, ← Meter.act, s.meter.act_read g (c.balanced_r l _)
      (c.balanced_r l j.castSucc) (by simp [c.fixed_r l j i b g hg])]

/-! ## 11. `Identity` (`OAI/ShaAV/SF/Assembly/Identity.lean`) -/

variable (T : TensorModel s) (q : V → Fin u.d → u.Γ) (e : Fin u.d → ℤ)

lemma endpoint_pair (l : LayoutV u (WordV u n k))
    (hb : ∀ v, Balanced (tagsV (q v) e ∘ l.mark)) (j) :
    pair (T.phi (testRV s q l e)) (c.endpoint s l j) =
      (multiplierV u * normerV u) *
        pair (T.phi (fun v => s.meter.read (tagsV (q v) e ∘ l.mark)))
          (s.meter.read (c.r l j)) := by
  have hD := Finset.disjoint_coe.mpr l.disj.symm
  have hA : T.block.On l.mark.bits (c.base s l j) :=
    T.ch_on ((s.meter.ch_read (c.balanced_r l j) (c.dep_r l j)).dil _)
  have split := T.block.pair_rect hD (T.phi_on (ch_testRV s hb)) (T.block.on_zero _)
    hA (T.ch_on (ch_signalV ..))
  rw [len_signalV, len_zero, pair_zero_left, mul_zero, zero_mul] at split
  simp at split
  rw [endpoint_add, split]
  unfold testRV base
  rw [T.dilate, pair_dil_left multiplierV_pos.le, pair_dil_right normer_posV.le, mul_assoc]

variable (b : BatchV u n k)

lemma start_read :
    s.meter.read (c.r b.l 0) = s.meter.read (fun x i => (b.packet i).m x) :=
  s.meter.read_congr (c.balanced_r _ _) b.m_bal fun x y => by
    simp [r, pref_zero_iff, b.locs_eq]

lemma stop_read :
    s.meter.read (c.r b.l (Fin.last n)) = s.meter.read (fun x i => (b.packet i).full x) :=
  s.meter.read_congr (c.balanced_r _ _) b.full_bal fun x y => by
    simp [r, pref_last, b.mark]

theorem identity [EdgeCollisionV] (p : PacketV u) :
    pair (T.phi (testRV s q b.l e)) (c.endpoint s b.l (Fin.last n)) -
      pair (T.phi (testRV s q b.l e)) (c.endpoint s b.l 0) =
    (multiplierV u * normerV u) * (n * k * T.digitV q p e) := by
  have ep := c.endpoint_pair s T q e b.l (fun _ => b.balanced ..)
  rw [ep, ep, ← mul_sub, stop_read, start_read]
  congr 1
  simp_rw [b.tag_eq]
  rw [pair_phi_joint b.bits b.disjoint T _ _ (fun _ _ => PacketV.balanced_tag ..)
        (fun _ _ => PacketV.tag_dep ..) (fun _ => Reg.balanced _) (fun _ => Reg.dep _),
    pair_phi_joint b.bits b.disjoint T _ _ (fun _ _ => PacketV.balanced_tag ..)
        (fun _ _ => PacketV.tag_dep ..) (fun _ => Reg.balanced _) b.m_dep,
    ← Finset.sum_sub_distrib]
  change ∑ i, T.digitV q (b.packet i) e = _
  simp_rw [fun i => EdgeCollisionV.digit_eq T q (b.packet i) p e]
  simp [Step]

/-! ## 12. `Detection` (`OAI/ShaAV/SF/Assembly/Detection.lean`) -/

variable {s} {bill : ℚ → (B → ℝ) → ℝ} {q}

theorem gain_bound (approx : T.Approx bill)
    (ready : ReadyV s q bill) (b : BatchV u n k) (dim : DimensionsV u n k)
    {e} (he : IsEdgeV e) :
    (u.Y : ℝ) ^ 30 ≤ (c.schedule s b.l).gain (T.phi (testRV s q b.l e)) := by
  obtain ⟨tree, close, many⟩ := approx (testRV s q b.l e) 1 one_pos
  have hb := fun v => b.balanced (q v) e
  have htv : 0 < targetV u := by unfold targetV; have := u.Y_pos; positivity
  have sw := (c.schedule s b.l).switching_of_tail (c.moving_tail s b.l) _ _
    (invariant_leafV s hb c.τ) (orthogonal_leafV hb T) (invariant_phiV hb T c.τ)
    tree close many htv (ready _ _ dim _ _ _ he hb)
  have gap : (u.Y : ℝ) ^ 30 + n * k * (6 * tailV u) + 3 * √n ≤ 0.8 * targetV u := by
    have hY : (1e100 : ℝ) ≤ (u.Y : ℝ) := paramV_Y_ge_exp u
    have hY1 : (1 : ℝ) ≤ (u.Y : ℝ) := paramV_Y_ge_one u
    have hYp : (0 : ℝ) < (u.Y : ℝ) := by linarith
    have hk : (k : ℝ) ≤ (u.Y : ℝ) := by
      rw [dim.digits]; exact_mod_cast u.steps_bounds.2
    have hsqrt : √(n : ℝ) = (u.Y : ℝ) ^ 20 := by
      rw [dim.blocks, show (u.Y : ℝ) ^ 40 = ((u.Y : ℝ) ^ 20) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    have h1 : (n : ℝ) * k * (6 * tailV u) ≤ 6 * (u.Y : ℝ) ^ 26 := by
      rw [dim.blocks]
      unfold tailV
      calc (u.Y : ℝ) ^ 40 * (k : ℝ) * (6 * (1 / (u.Y : ℝ) ^ 15))
          ≤ (u.Y : ℝ) ^ 40 * (u.Y : ℝ) * (6 * (1 / (u.Y : ℝ) ^ 15)) := by gcongr
        _ = 6 * (u.Y : ℝ) ^ 26 := by field_simp
    have h2 : 6 * (u.Y : ℝ) ^ 26 ≤ 0.1 * (u.Y : ℝ) ^ 31 := by
      have : (60 : ℝ) ≤ (u.Y : ℝ) ^ 5 :=
        (by norm_num : (60 : ℝ) ≤ 1e100).trans (hY.trans (le_self_pow₀ hY1 (by norm_num)))
      calc 6 * (u.Y : ℝ) ^ 26 = 0.1 * (60 * (u.Y : ℝ) ^ 26) := by ring
        _ ≤ 0.1 * ((u.Y : ℝ) ^ 5 * (u.Y : ℝ) ^ 26) := by gcongr
        _ = 0.1 * (u.Y : ℝ) ^ 31 := by ring
    have h3 : 3 * √(n : ℝ) ≤ 0.1 * (u.Y : ℝ) ^ 31 := by
      rw [hsqrt]
      have : (30 : ℝ) ≤ (u.Y : ℝ) ^ 11 :=
        (by norm_num : (30 : ℝ) ≤ 1e100).trans (hY.trans (le_self_pow₀ hY1 (by norm_num)))
      calc 3 * (u.Y : ℝ) ^ 20 = 0.1 * (30 * (u.Y : ℝ) ^ 20) := by ring
        _ ≤ 0.1 * ((u.Y : ℝ) ^ 11 * (u.Y : ℝ) ^ 20) := by gcongr
        _ = 0.1 * (u.Y : ℝ) ^ 31 := by ring
    have h4 : (u.Y : ℝ) ^ 30 ≤ 0.6 * (u.Y : ℝ) ^ 31 := by
      calc (u.Y : ℝ) ^ 30 = 1 * (u.Y : ℝ) ^ 30 := (one_mul _).symm
        _ ≤ (0.6 * (u.Y : ℝ)) * (u.Y : ℝ) ^ 30 := by gcongr; linarith
        _ = 0.6 * (u.Y : ℝ) ^ 31 := by ring
    unfold targetV
    linarith only [h1, h2, h3, h4]
  linarith only [gap, sw]

end CodeV

variable [EdgeCollisionV] {s : Ops.Site w B} {T : TensorModel s}
  {bill : ℚ → (B → ℝ) → ℝ} {q : V → Fin u.d → u.Γ}

theorem detectionV (approx : T.Approx bill) (ready : ReadyV s q bill)
    (p : PacketV u) {e} (he : IsEdgeV e) :
    1 / ((u.Y : ℝ) ^ 20 * u.P) ≤ T.digitV q p e := by
  obtain ⟨n, k, dim, ⟨c⟩⟩ := exists_dimensions_codeV u
  obtain ⟨b⟩ := BatchV.exists_batch u n k
  have g := c.gain_bound T approx ready b dim he
  have low : (u.Y : ℝ) ^ 30 ≤
      (multiplierV u * normerV u * (n * k)) * T.digitV q p e := by
    rw [mul_assoc, ← c.identity s T q e b p]
    exact g
  rw [dim.blocks, dim.digits] at low
  have hY : (1e100 : ℝ) ≤ (u.Y : ℝ) := paramV_Y_ge_exp u
  have hY1 : (1 : ℝ) ≤ (u.Y : ℝ) := paramV_Y_ge_one u
  have hYp : (0 : ℝ) < (u.Y : ℝ) := by linarith
  have hcoef_pos : 0 < multiplierV u * normerV u * ((u.Y : ℝ) ^ 40 * (u.steps : ℝ)) := by
    have := multiplierV_pos (u := u); have := normer_posV (u := u)
    have : (0 : ℝ) < u.steps := by exact_mod_cast u.steps_pos
    positivity
  have hcoef_le :
      multiplierV u * normerV u * ((u.Y : ℝ) ^ 40 * (u.steps : ℝ)) ≤
        (u.Y : ℝ) ^ 50 * u.P := by
    have hL : u.L = 100 * u.h := by unfold ParamV.L Param.L; ring
    have hg_sqrt : √u.g = √(u.steps : ℝ) * √u.h := by
      rw [u.g_eq, Real.sqrt_mul (Nat.cast_nonneg _)]
    have hstep_pos : (0 : ℝ) < u.steps := by exact_mod_cast u.steps_pos
    have hstep_le : (u.steps : ℝ) ≤ u.Y := by exact_mod_cast u.steps_bounds.2
    have hsqrt_le : √(u.steps : ℝ) ≤ u.Y := by
      have : √(u.steps : ℝ) ≤ √((u.Y : ℝ) ^ 2) :=
        Real.sqrt_le_sqrt (hstep_le.trans (le_self_pow₀ hY1 (by norm_num)))
      rwa [Real.sqrt_sq hYp.le] at this
    have heq : multiplierV u * normerV u * ((u.Y : ℝ) ^ 40 * (u.steps : ℝ)) =
        100 * (u.Y : ℝ) ^ 36 * √(u.steps : ℝ) * u.P := by
      unfold multiplierV normerV shrinkV
      rw [hL, hg_sqrt]
      have hhne : √u.h ≠ 0 := (Real.sqrt_pos.mpr u.h_pos).ne'
      have hsne : √(u.steps : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hstep_pos).ne'
      have hsq : √(u.steps : ℝ) * √(u.steps : ℝ) = (u.steps : ℝ) :=
        Real.mul_self_sqrt hstep_pos.le
      field_simp [hhne, hsne, hYp.ne']
      rw [Real.sq_sqrt u.h_pos.le, Real.sq_sqrt hstep_pos.le]
    rw [heq]
    have h100 : (100 : ℝ) ≤ (u.Y : ℝ) ^ 13 :=
      (by norm_num : (100 : ℝ) ≤ 1e100).trans (hY.trans (le_self_pow₀ hY1 (by norm_num)))
    have hp := u.P_pos
    calc 100 * (u.Y : ℝ) ^ 36 * √(u.steps : ℝ) * u.P
        ≤ (u.Y : ℝ) ^ 13 * (u.Y : ℝ) ^ 36 * (u.Y : ℝ) * u.P := by gcongr
      _ = (u.Y : ℝ) ^ 50 * u.P := by ring
  have hmul :
      (multiplierV u * normerV u * ((u.Y : ℝ) ^ 40 * (u.steps : ℝ))) *
          (1 / ((u.Y : ℝ) ^ 20 * u.P)) ≤ (u.Y : ℝ) ^ 30 := by
    have hden : 0 < (u.Y : ℝ) ^ 20 * u.P := by have := u.P_pos; positivity
    calc (multiplierV u * normerV u * ((u.Y : ℝ) ^ 40 * (u.steps : ℝ))) *
            (1 / ((u.Y : ℝ) ^ 20 * u.P))
        ≤ ((u.Y : ℝ) ^ 50 * u.P) * (1 / ((u.Y : ℝ) ^ 20 * u.P)) := by gcongr
      _ = (u.Y : ℝ) ^ 30 := by
          have hp := u.P_pos.ne'
          field_simp [hYp.ne', hp]
  exact le_of_mul_le_mul_left (hmul.trans low) hcoef_pos

theorem contradictionV (approx : T.Approx bill) (ready : ReadyV s q bill) : False := by
  let p := Classical.ofNonempty (α := PacketV u)
  obtain ⟨e, he, small⟩ := EdgeCollisionV.collision T q p
  have large := detectionV approx ready p he
  have hY : (1e100 : ℝ) ≤ (u.Y : ℝ) := paramV_Y_ge_exp u
  have hY1 : (1 : ℝ) ≤ (u.Y : ℝ) := paramV_Y_ge_one u
  have hYp : (0 : ℝ) < (u.Y : ℝ) := by linarith
  have hYX : (u.Y : ℝ) ≤ u.X := paramV_Y_le_X u
  have hX1 : (1 : ℝ) ≤ u.X := hY1.trans hYX
  have hXP : u.X ^ 100 ≤ u.P := u.P_bounds.1
  have hlt : (u.Y : ℝ) ^ 20 < u.P ^ 3 := by
    have h1ltX : (1 : ℝ) < u.X :=
      lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by norm_num)) (u.y_big.trans hYX)
    have h1 : (u.Y : ℝ) ^ 20 ≤ u.X ^ 20 := pow_le_pow_left₀ hYp.le hYX 20
    have h2 : u.X ^ 20 < u.X ^ 21 := by
      rw [pow_succ]; exact lt_mul_of_one_lt_right (pow_pos u.X_pos 20) h1ltX
    have h3 : u.X ^ 21 ≤ u.P :=
      (pow_le_pow_right₀ hX1 (by omega : 21 ≤ 100)).trans hXP
    have h1P : (1 : ℝ) ≤ u.P := (le_trans hX1 (le_self_pow₀ hX1 (by omega : 100 ≠ 0))).trans hXP
    have h4 : u.P ≤ u.P ^ 3 := le_self_pow₀ h1P (by omega : 3 ≠ 0)
    exact ((h1.trans_lt h2).trans_le h3).trans_le h4
  have gap : 1 / u.P ^ 4 < 1 / ((u.Y : ℝ) ^ 20 * u.P) := by
    have hp := u.P_pos
    rw [div_lt_div_iff₀ (pow_pos hp 4) (mul_pos (pow_pos hYp 20) hp), one_mul, one_mul]
    rw [show u.P ^ 4 = u.P ^ 3 * u.P by rw [pow_succ]]
    exact mul_lt_mul_of_pos_right hlt hp
  exact gap.not_ge (large.trans ((le_abs_self _).trans small))

end SchedSec

end Conjectures.Bsd.ArenaTopClean.EdgeCtx.Asm
