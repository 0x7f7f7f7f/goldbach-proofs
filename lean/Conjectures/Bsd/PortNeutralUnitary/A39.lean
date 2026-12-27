import Conjectures.Bsd.PortNeutralUnitary.A38

-- Ported from openai/math (Apache-2.0), BSD/RADCOM at 25d68c071b48.
noncomputable section
open OAI.NumberTheory.BSD.RADCOM
open PortAuxPortNeutralUnitary
open Conjectures.Bsd.RadcomMegaC07C08.Label (event_univ event_nonmeas event_compl event_inter law_apply)
open Conjectures.Bsd.SeedC03
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03

-- C08.Split.SlotRank.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split.Slot
open Sheet Ob Arr Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped NNReal
variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength]
  {X Y Z : C.Ob} (s : Slot X Y) {U V : C.Cut}

private theorem scales :
    ∃ c : ℝ, 0 ≤ c ∧ Y.rk = X.rk * c ∧ ∀ U, U ≤ X.full → len (s.cut U) = len U * c := by
  obtain ⟨S, a, ha, ai, e, -⟩ := s.spec
  have l (U) (hU : U ≤ X.full) : len (s.cut U) = len U * S.rk := by
    (focus (rewrite [e, ai.mono.len_map, Cut.len_mul hU le_rfl, len_full]; rotate_left; exact Eq.mpr (congrArg (fun x => U * S.full ≤ x.full) (on_iff.mp ha).left) (Cut.mul_le_full hU (le_refl S.full)); exact hU; try with_reducible rfl))
  exact ⟨S.rk, S.rk_nonneg, by simpa using l X.full le_rfl, l⟩

include s in
theorem pos (hY : 0 < Y.rk) : 0 < X.rk := by
  obtain ⟨c, hc, e, -⟩ := s.scales
  rw [e] at hY
  exact pos_of_mul_pos_left hY hc

theorem len_cut (hU : U ≤ X.full) : len (s.cut U) = len U * (Y.rk / X.rk) := by
  obtain ⟨c, hc, e, l⟩ := s.scales
  rw [e, l U hU]
  by_cases hx : X.rk = 0
  · have : len U = 0 := le_antisymm ((len_mono hU).trans (le_of_eq hx)) U.len_nonneg
    simp [this]
  · rw [mul_div_cancel_left₀ _ hx]

theorem gap_cut (hU : U ≤ X.full) (hV : V ≤ X.full) :
    gap (s.cut U) (s.cut V) = gap U V * (Y.rk / X.rk) := by
  rw [gap_eq_sup, ← cut_sup, s.len_cut (sup_le hU hV), s.len_cut hV,
    gap_eq_sup, sub_mul]

theorem dist_cut (hU : U ≤ X.full) (hV : V ≤ X.full) :
    dist (s.cut U) (s.cut V) = dist U V * (Y.rk / X.rk) := by
  rw [Cut.dist_eq, d1_eq, s.gap_cut hU hV, s.gap_cut hV hU, Cut.dist_eq, d1_eq, add_mul]

theorem uniformContinuous_cut : UniformContinuous s.cut := by
  let c : ℝ≥0 := ⟨Y.rk / X.rk, div_nonneg Y.rk_nonneg X.rk_nonneg⟩
  apply LipschitzWith.uniformContinuous (K := c)
  refine LipschitzWith.of_dist_le_mul fun U V => ?_
  rw [← s.cut_restrict U, ← s.cut_restrict V, s.dist_cut inf_le_right inf_le_right, mul_comm]
  exact mul_le_mul_of_nonneg_left (d1_inf_right_le ..) c.2

theorem isClosed_range_cut [C.Complete] (hY : 0 < Y.rk) :
    IsClosed (Set.range s.cut) := by
  let := Complete.complete X.full
  let f (u : Set.Iic X.full) := s.cut u
  have hq : 0 < Y.rk / X.rk := div_pos hY (s.pos hY)
  have h : AntilipschitzWith ⟨(Y.rk / X.rk)⁻¹, (inv_pos.mpr hq).le⟩ f := by
    apply AntilipschitzWith.of_le_mul_dist
    intro U V
    change _ ≤ _⁻¹ * dist (s.cut U) (s.cut V)
    rw [s.dist_cut U.2 V.2, mul_comm, mul_assoc, mul_inv_cancel₀ hq.ne', mul_one, Subtype.dist_eq]
  rw [show Set.range s.cut = Set.range f by
    ext
    exact ⟨fun ⟨U, h⟩ => ⟨⟨_, Set.mem_Iic.mpr inf_le_right⟩, (s.cut_restrict U).trans h⟩,
      fun ⟨u, h⟩ => ⟨u, h⟩⟩]
  exact h.isClosed_range (s.uniformContinuous_cut.comp uniformContinuous_subtype_val)

theorem cut_inj [C.Ranked] (hY : 0 < Y.rk) (hU : U ≤ X.full) (hV : V ≤ X.full) :
    s.cut U = s.cut V ↔ U = V := by
  rw [← dist_eq_zero, s.dist_cut hU hV, mul_eq_zero,
    or_iff_left (div_pos hY (s.pos hY)).ne', dist_eq_zero]

theorem cut_le_iff [C.Ranked] (hY : 0 < Y.rk) (hU : U ≤ X.full) (hV : V ≤ X.full) :
    s.cut U ≤ s.cut V ↔ U ≤ V := by
  rw [← sup_eq_right, ← cut_sup, s.cut_inj hY (sup_le hU hV) hV, sup_eq_right]

theorem len_op (f : X.End) : len (s.op f).arr = len f.arr * (Y.rk / X.rk) := by
  (focus (rewrite [← len_im, ← cut_im, len_cut, len_im]; rotate_left; exact le_trans (im_le_full f.arr) (Eq.mpr (congrArg (fun x => x.full ≤ X.full) (Hom.tgt_arr f)) (le_refl X.full)); try with_reducible rfl))

theorem dist_op (f g : X.End) :
    dist (s.op f) (s.op g) = dist f g * (Y.rk / X.rk) := by
  rw [Hom.dist_eq, ← map_sub, len_op, Hom.dist_eq]

theorem continuous_op : Continuous s.op := by
  let c : ℝ≥0 := ⟨Y.rk / X.rk, div_nonneg Y.rk_nonneg X.rk_nonneg⟩
  apply LipschitzWith.continuous (K := c)
  refine LipschitzWith.of_dist_le_mul fun f g => ?_
  rw [dist_op, mul_comm]
  exact le_rfl

theorem inj [C.Ranked] (hY : 0 < Y.rk) : Function.Injective s.op := by
  intro f g e
  rwa [← dist_eq_zero, dist_op, mul_eq_zero, or_iff_left (div_pos hY (s.pos hY)).ne',
    dist_eq_zero] at e

theorem cancel [C.Ranked] (hY : 0 < Y.rk) : Function.Injective (s.comp (X := Z)) := by
  intro a b e
  apply ext
  · intro U _
    apply (s.cut_inj hY (by exact cut_le_full a U) (by exact cut_le_full b U)).mp
    rw [← comp_cut, e, comp_cut]
  · intro f
    have : a.op f = b.op f := by apply s.inj hY; rw [← comp_op, e, comp_op]
    rw [this]
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split.Slot
end
end
end

-- C08.Approx.Cylinder.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
open Split Sheet Ob Arr Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Classical
variable {C : Sheet} [C.Tensor] [C.Length] [C.Rectangle]

private def push (v w : Word C) (h : v ≤ w) : v.ob.End →+* w.ob.End :=
  (Word.embed h).op

private instance : DirectedSystem (fun v : Word C => v.ob.End) (push · · ·) where
  map_self := by intro v x; rw [push, Word.embed_refl]; exact Hom.ext (Slot.arr_ofEq_op ..)
  map_map := by intro _ _ _ h k x; unfold push; rw [Word.embed_trans h k, Slot.comp_op]
section

def Cyl (C : Sheet) [C.Tensor] [C.Length] [C.Rectangle] : Type 1 :=
  DirectLimit (fun v : Word C => v.ob.End) push

instance : Ring (Cyl C) := by unfold Cyl; infer_instance
namespace Word
variable {v w : Word C}

def cyl (v : Word C) : v.ob.End →+* Cyl C :=
  DirectLimit.Ring.of _ push v

lemma cyl_embed (h : v ≤ w) (x) : w.cyl ((embed h).op x) = v.cyl x :=
  DirectLimit.Ring.of_f (f := push) h x

lemma cyl_injective [C.ProductLength] [C.Ranked] (v : Word C) :
    Function.Injective v.cyl :=
  DirectLimit.mk_injective push (fun _ w h => (embed h).inj w.pos) v
end Word
namespace Cyl

lemma exists₁ (x : Cyl C) : ∃ v : Word C, ∃ f, x = v.cyl f :=
  DirectLimit.exists_eq_mk push x

lemma exists₂ (x y : Cyl C) : ∃ v : Word C, ∃ f g, x = v.cyl f ∧ y = v.cyl g :=
  DirectLimit.exists_eq_mk₂ push x y

lemma exists₃ (x y z : Cyl C) :
    ∃ v : Word C, ∃ f g h, x = v.cyl f ∧ y = v.cyl g ∧ z = v.cyl h :=
  DirectLimit.exists_eq_mk₃ push x y z

def shift (σ : Equiv.Perm ℕ) : Cyl C →+* Cyl C :=
  DirectLimit.Ring.lift _ push _ (fun v => (v.move σ).cyl) fun v w h x => by
    have t := Word.cyl_embed (Word.move_le σ h) x
    rw [Word.embed_move] at t
    exact t

lemma shift_cyl (σ) (v : Word C) (x) : shift σ (v.cyl x) = (v.move σ).cyl x := by rfl
variable [C.ProductLength]

def density : Cyl C → ℝ :=
  DirectLimit.lift push (fun v f => len f.arr / v.ob.rk) fun v w h f => by
    rw [push, Slot.len_op]
    rw [← mul_div_assoc, ← div_mul_eq_mul_div, mul_div_cancel_right₀ _ w.pos.ne']

lemma density_cyl (v : Word C) (x) :
    density (v.cyl x) = len x.arr / v.ob.rk := by rfl
end Cyl
end
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
end
end

-- C08.Approx.CylinderFacts.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
open Split Sheet Ob Arr Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Classical
variable {C : Sheet} [C.Tensor] [C.Length] [C.Rectangle]
namespace Word
variable {v w : Word C}

def has (v : Word C) := v.cyl.range

lemma has_cyl (v : Word C) (x) : v.cyl x ∈ v.has := ⟨_,rfl⟩

lemma has_mono (h : v ≤ w) : v.has ≤ w.has := by
  rintro _ ⟨x,rfl⟩
  erw [← cyl_embed h]
  apply has_cyl

lemma cyl_first (d : Disjoint v.set w.set) (x) :
    (v.join w d).cyl ((Slot.right _ _).op x) = v.cyl x := by
  rw [← embed_first d]; exact cyl_embed ..

lemma cyl_second (d : Disjoint v.set w.set) (x) :
    (v.join w d).cyl ((Slot.left _ _).op x) = w.cyl x := by
  rw [← embed_second d]; exact cyl_embed ..

lemma cyl_path {a} (r : path v w a) (x) :
    w.cyl ((Slot.ofIso a (path_on r) r.iso).op x) = v.cyl x := by
  rw [← embed_path (le_iff.mpr r.perm.subset) r]; exact cyl_embed ..

lemma cyl_eq (x : v.ob.End) (y : w.ob.End) (l : v.ls = w.ls) (a : x.arr = y.arr) :
    v.cyl x = w.cyl y := by
  have e : v = w := by
    cases v; cases w; cases l
    rename_i _ _ _ e _ _ e'
    cases e; cases e'; rfl
  subst w
  rw [Hom.ext a]

lemma cyl_mul (d : Disjoint v.set w.set) (x : v.ob.End) (y : w.ob.End) :
    v.cyl x * w.cyl y = (v.join w d).cyl ⟨x.arr * y.arr, x.on.mul y.on⟩ := by
  erw [← cyl_first d x, ← cyl_second d y, ← map_mul]
  congr 1
  apply Hom.ext
  change (((Slot.right v.ob w.ob).op x * (Slot.left v.ob w.ob).op y : (v.ob * w.ob).End).arr) = x.arr * y.arr
  (focus (rewrite [Hom.arr_mul, Slot.arr_right_op, Slot.arr_left_op, ← comp_mul_comp, comp_id, id_comp]; rotate_left; exact Hom.tgt_arr y; exact Hom.src_arr x; exact Eq.trans (tgt_id v.ob) (Eq.symm (Hom.src_arr x)); exact Eq.trans (Hom.tgt_arr y) (Eq.symm (src_id w.ob)); try with_reducible rfl))

lemma commute_cyl (d : Disjoint v.set w.set) (x y) : Commute (v.cyl x) (w.cyl y) := by
  erw [← cyl_first d x, ← cyl_second d y]
  exact (Slot.commute_op ..).map _

lemma independent_cyl [C.ProductLength] (d : Disjoint v.set w.set) (x y) :
    (v.cyl x * w.cyl y).density = (v.cyl x).density * (w.cyl y).density := by
  rw [cyl_mul d, Cyl.density_cyl, Cyl.density_cyl, Cyl.density_cyl]
  change len (x.arr * y.arr) / (v.ob*w.ob).rk = _
  rw [Arr.len_mul, rk_mul, div_mul_div_comm]
end Word
namespace Cyl
variable {s t : Set ℕ} {x y : Cyl C}

lemma shift_refl (x : Cyl C) : shift (Equiv.refl _) x = x := by
  obtain ⟨v,f,rfl⟩ := x.exists₁
  erw [shift_cyl]; exact Word.cyl_eq _ _ (List.map_id v.ls) rfl

lemma shift_trans (σ τ : Equiv.Perm ℕ) (x : Cyl C) :
    shift (σ.trans τ) x = shift τ (shift σ x) := by
  obtain ⟨v,f,rfl⟩ := x.exists₁
  erw [shift_cyl, shift_cyl]; exact Word.cyl_eq _ _ (by simp [Word.move]; intros; rfl) rfl

def shifting (σ : Equiv.Perm ℕ) : Cyl C ≃+* Cyl C where
  __ := shift σ
  invFun := shift σ.symm
  left_inv x := by
    change shift _ (shift _ _) = _
    rw [← shift_trans, Equiv.self_trans_symm, shift_refl]
  right_inv x := by
    change shift _ (shift _ _) = _
    rw [← shift_trans, Equiv.symm_trans_self, shift_refl]

lemma density_shift [C.ProductLength] (σ) (x : Cyl C) :
    (shift σ x).density = x.density := by
  obtain ⟨v,f,rfl⟩ := x.exists₁
  erw [shift_cyl, density_cyl] <;> rfl

def Local (s : Set ℕ) (x : Cyl C) : Prop :=
  ∃ w : Word C, w.colors ⊆ s ∧ x ∈ w.has

lemma local_cyl {w : Word C} (h : w.colors ⊆ s) (x) : Local s (w.cyl x) :=
  ⟨w,h,w.has_cyl x⟩

lemma local_univ (x : Cyl C) : Local Set.univ x := by
  obtain ⟨v,f,rfl⟩ := x.exists₁
  exact local_cyl (Set.subset_univ _) f

lemma local_nil (h : x ∈ Word.nil.has) : Local s x :=
  ⟨_, by simp [Word.colors, Word.set, Word.nil], h⟩
namespace Local

lemma mono (hx : Local s x) (h : s ⊆ t) : Local t x := by
  obtain ⟨v,hs,hx⟩ := hx
  exact ⟨v, hs.trans h, hx⟩

lemma shrink (hx : Local s x) : ∃ t ⊆ s, t.Finite ∧ Local t x := by
  obtain ⟨v,h,hx⟩ := hx
  exact ⟨_, h, v.fin.image _, v, Set.Subset.rfl, hx⟩

lemma pair (hx : Local s x) (hy : Local s y) :
    ∃ w : Word C, w.colors ⊆ s ∧ x ∈ w.has ∧ y ∈ w.has := by
  obtain ⟨u,hu,hx⟩ := hx
  obtain ⟨v,hv,hy⟩ := hy
  obtain ⟨w,e⟩ := Word.of_set (u.fin.union v.fin)
  refine ⟨w, ?_, Word.has_mono ?_ hx, Word.has_mono ?_ hy⟩
  · rw [Word.colors, e, Set.image_union]; exact Set.union_subset hu hv
  · rw [Word.le_iff, e]; exact Set.subset_union_left
  · rw [Word.le_iff, e]; exact Set.subset_union_right

lemma sub (hx : Local s x) (hy : Local s y) : Local s (x - y) := by
  obtain ⟨v,h,p,q⟩ := pair hx hy
  exact ⟨v,h,v.has.sub_mem p q⟩

lemma mul (hx : Local s x) (hy : Local s y) : Local s (x * y) := by
  obtain ⟨v,h,p,q⟩ := pair hx hy
  exact ⟨v,h,v.has.mul_mem p q⟩

lemma commute (hx : Local s x) (hy : Local t y) (d : Disjoint s t) : Commute x y := by
  obtain ⟨u,hu,a,rfl⟩ := hx
  obtain ⟨v,hv,b,rfl⟩ := hy
  exact Word.commute_cyl (Word.disjoint_colors (d.mono hu hv)) a b

lemma independent [C.ProductLength] (hx : Local s x) (hy : Local t y) (d : Disjoint s t) :
    (x * y).density = x.density * y.density := by
  obtain ⟨u,hu,a,rfl⟩ := hx
  obtain ⟨v,hv,b,rfl⟩ := hy
  exact Word.independent_cyl (Word.disjoint_colors (d.mono hu hv)) a b

lemma move (σ : Equiv.Perm ℕ) (hx : Local s x) : Local (σ '' s) (shift σ x) := by
  obtain ⟨v,h,a,rfl⟩ := hx
  erw [shift_cyl]
  exact local_cyl (by rw [Word.colors_move]; exact Set.image_mono h) _

lemma shift_eq {σ τ : Equiv.Perm ℕ} (hx : Local s x) (e : Set.EqOn σ τ s) :
    shift σ x = shift τ x := by
  obtain ⟨v,h,a,rfl⟩ := hx
  erw [shift_cyl, shift_cyl]
  refine Word.cyl_eq _ _ (List.map_congr_left ?_) rfl
  exact fun i hi => Letter.ext (e (h ⟨_,hi,rfl⟩)) rfl rfl
end Local
end Cyl
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
end
end
end

-- C08.Approx.Ring.lean
section
section
noncomputable section
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx

class Lab (R : Type*) [Ring R] where
  rk : R → ℝ
  rk_nn (f) : 0 ≤ rk f
  rk_zero : rk 0 = 0
  rk_one : rk 1 = 1
  rankSumLe (f g) : rk (f + g) ≤ rk f + rk g
  mul_le_l (f g) : rk (f * g) ≤ rk f
  mul_le_r (f g) : rk (f * g) ≤ rk g
  ker_le (f g x) : g * (f * x) = 0 → rk (g * f) + rk (f * x) ≤ rk f
  On : Set ℕ → R → Prop
  on_univ (f) : On Set.univ f
  on_zero (s) : On s 0
  on_one (s) : On s 1
  on_sub {s f g} : On s f → On s g → On s (f - g)
  on_mul {s f g} : On s f → On s g → On s (f * g)
  on_mono {s t f} : On s f → s ⊆ t → On t f
  shrink {s f} : On s f → ∃ t ⊆ s, t.Finite ∧ On t f
  pinv {s f} : On s f → s.Nonempty → ∃ y, On s y ∧ f * y * f = f
  commute {s t f g} : On s f → On t g → Disjoint s t → Commute f g
  independent {s t f g} : On s f → On t g → Disjoint s t →
    rk (f * g) = rk f * rk g
  ren : Equiv.Perm ℕ → R ≃+* R
  rk_ren (σ f) : rk (ren σ f) = rk f
  on_ren {s f} (σ : Equiv.Perm ℕ) : On s f → On (σ '' s) (ren σ f)
  ren_eq {s f} {σ τ : Equiv.Perm ℕ} : On s f → Set.EqOn σ τ s → ren σ f = ren τ f
  ren_refl (f) : ren (Equiv.refl _) f = f
  ren_trans (σ τ : Equiv.Perm ℕ) (f) : ren (σ.trans τ) f = ren τ (ren σ f)
export Lab (rk On ren)
@[simp] alias labZero := Lab.rk_zero
@[simp] alias labOne := Lab.rk_one
@[simp] alias labRen := Lab.rk_ren
variable {R : Type*} [Ring R] [Lab R]

structure Cells (R : Type*) [Ring R] [Lab R] (I : Type*) [Fintype I] (i : ℕ) where
  cell : I → R
  meas : CompleteOrthogonalIdempotents cell
  loc (j) : On {i} (cell j)
  mass (j) : rk (cell j) = (Fintype.card I : ℝ)⁻¹

structure Code (R : Type*) [Ring R] [Lab R] (t b i : ℕ) extends Cells R (Fin t) i where
  code : R
  code_loc : On {i} code
  code_idem : IsIdempotentElem code
  code_mass : rk code = b / (t : ℝ)
  mds (s : Finset (Fin t)) (hs : b ≤ s.card) (f : R)
    (hf : code * f = f) (hk : ∀ j ∈ s, cell j * f = 0) : f = 0

class HasCodes (R : Type*) [Ring R] [Lab R] : Prop where
  cells (I : Type) [Fintype I] [Nonempty I] (i : ℕ) : Nonempty (Cells R I i)
  code {t b : ℕ} (i : ℕ) : 0 < t → b ≤ t → Nonempty (Code R t b i)
variable {s t : Set ℕ} {f g : R}
namespace Lab.On

theorem mono (hf : On s f) (h : s ⊆ t) : On t f := on_mono hf h

theorem sub (hf : On s f) (hg : On s g) : On s (f - g) := on_sub hf hg

theorem mul (hf : On s f) (hg : On s g) : On s (f * g) := on_mul hf hg

theorem neg (hf : On s f) : On s (-f) := by
  simpa using on_sub (on_zero _) hf

theorem add (hf : On s f) (hg : On s g) : On s (f + g) := by
  simpa using hf.sub hg.neg

theorem comm (hf : On s f) (hg : On t g) (hd : Disjoint s t) : Commute f g :=
  commute hf hg hd

theorem rk_mul (hf : On s f) (hg : On t g) (hd : Disjoint s t) :
    rk (f * g) = rk f * rk g := independent hf hg hd

theorem pinv (hf : On s f) (hs : s.Nonempty) :
    ∃ y, On s y ∧ f * y * f = f := Lab.pinv hf hs

theorem rename (hf : On s f) (σ : Equiv.Perm ℕ) : On (σ '' s) (ren σ f) :=
  on_ren _ hf

theorem move (hf : On s f) {σ : Equiv.Perm ℕ} (h : Set.MapsTo σ s t) :
    On t (ren σ f) := (hf.rename σ).mono h.image_subset

theorem fixed (hf : On s f) {σ : Equiv.Perm ℕ} (h : Set.EqOn σ id s) : ren σ f = f :=
  (ren_eq hf (τ := Equiv.refl _) h).trans (ren_refl _)
end Lab.On
namespace Lab

theorem on_sum {I : Type*} {w : Finset I} {a : I → R}
    (h : ∀ i ∈ w, On s (a i)) : On s (∑ i ∈ w, a i) :=
  Finset.sum_induction a (On s) (fun _ _ => On.add) (on_zero _) h

theorem on_natCast (s : Set ℕ) (n : ℕ) : On s (n : R) := by
  induction n with
  | zero => simpa using (on_zero (R := R) s)
  | succ n ih => rw [Nat.cast_succ]; exact ih.add (on_one _)

theorem finite_on (f : R) : ∃ t : Set ℕ, t.Finite ∧ On t f := by
  obtain ⟨t, _, h⟩ := shrink (on_univ f)
  exact ⟨t, h⟩

@[simp] theorem symm_ren (σ : Equiv.Perm ℕ) (f : R) : ren σ.symm (ren σ f) = f := by
  rw [← ren_trans, Equiv.self_trans_symm, ren_refl]

@[simp] theorem ren_symm (σ : Equiv.Perm ℕ) (f : R) : ren σ (ren σ.symm f) = f := by
  rw [← ren_trans, Equiv.symm_trans_self, ren_refl]
end Lab

theorem pinv (f : R) : ∃ y, f * y * f = f :=
  let ⟨y, _, h⟩ := (Lab.on_univ f).pinv Set.univ_nonempty
  ⟨y, h⟩

theorem rk_le_one (f : R) : rk f ≤ 1 := by
  simpa using Lab.mul_le_l 1 f

@[simp] theorem rk_neg (f : R) : rk (-f) = rk f := by
  apply le_antisymm
  · simpa using Lab.mul_le_r (-1) f
  · simpa using Lab.mul_le_r (-1) (-f)

theorem rk_sub_comm (f g : R) : rk (f - g) = rk (g - f) := by
  rw [← rk_neg, neg_sub]

theorem rk_sub_le (f g : R) : rk (f - g) ≤ rk f + rk g := by
  simpa [sub_eq_add_neg] using Lab.rankSumLe f (-g)

theorem rk_triangle (f g h : R) : rk (f - h) ≤ rk (f - g) + rk (g - h) := by
  simpa using Lab.rankSumLe (f - g) (g - h)

theorem rk_sum_le {I : Type*} (w : Finset I) (a : I → R) :
    rk (∑ i ∈ w, a i) ≤ ∑ i ∈ w, rk (a i) := by
  classical
  induction w using Finset.induction_on with
  | empty => simp
  | @insert i w hi ih =>
    simp only [Finset.sum_insert hi]
    exact (Lab.rankSumLe _ _).trans (by gcongr)

omit [Lab R] in
theorem tail {a b c : R} (h : a * b = c) (d : R) : a * (b * d) = c * d := by
  rw [← mul_assoc, h]

omit [Lab R] in
theorem tail_zero {a b : R} (h : a * b = 0) (d : R) : a * (b * d) = 0 := by
  rw [tail h, zero_mul]

omit [Lab R] in
theorem cross {a b : R} (h : Commute a b) (d : R) : a * (b * d) = b * (a * d) := by
  rw [tail h.eq, mul_assoc]

omit [Lab R] in
theorem one_sub_zero {a b : R} : (1 - a) * b = 0 ↔ a * b = b := by
  rw [sub_mul, one_mul, sub_eq_zero, eq_comm]

omit [Lab R] in
theorem commute_idem {a b : R} (ha : IsIdempotentElem a) (hb : IsIdempotentElem b)
    (hc : Commute a b) : IsIdempotentElem (a * b) := by
  unfold IsIdempotentElem
  rw [mul_assoc, cross hc.symm, tail ha, hb.eq]

theorem rk_add_split (f g l r : R) (lf : l * f = f) (lg : l * g = 0)
    (fr : f * r = f) (gr : g * r = 0) :
    rk (f + g) = rk f + rk g := by
  have h₁ : l * (f + g) = f := by rw [mul_add, lf, lg, add_zero]
  have h₂ : (f + g) * (1 - r) = g := by
    rw [mul_sub, mul_one, add_mul, fr, gr, add_zero, add_sub_cancel_left]
  apply le_antisymm (Lab.rankSumLe _ _)
  simpa only [h₁, h₂] using Lab.ker_le (f + g) l (1 - r) (by rw [h₂, lg])
section
variable {I : Type*} {c : I → R}

theorem rk_sum_split (w : Finset I) (f c : I → R)
    (lf : ∀ i, c i * f i = f i)
    (lg : ∀ ⦃i j⦄, i ≠ j → c i * f j = 0)
    (fr : ∀ i, f i * c i = f i)
    (gr : ∀ ⦃i j⦄, i ≠ j → f i * c j = 0) :
    rk (∑ i ∈ w, f i) = ∑ i ∈ w, rk (f i) := by
  classical
  induction w using Finset.induction_on with
  | empty => simp
  | @insert i w hi ih =>
    simp only [Finset.sum_insert hi]
    rw [← ih]
    apply rk_add_split _ _ (c i) (c i) (lf i) _ (fr i)
    all_goals first | rw [Finset.sum_mul] | rw [Finset.mul_sum]
    · exact Finset.sum_eq_zero fun j hj => gr (by rintro rfl; contradiction)
    · exact Finset.sum_eq_zero fun j hj => lg (by rintro rfl; contradiction)

theorem rk_sum_blocks (w : Finset I) (hc : OrthogonalIdempotents c)
    (f : I → R) (h : ∀ i, Commute (c i) (f i)) :
    rk (∑ i ∈ w, c i * f i) = ∑ i ∈ w, rk (c i * f i) := by
  apply rk_sum_split _ _ c
  · exact fun i => tail (hc.idem i) _
  · exact fun _ _ ne => tail_zero (hc.ortho ne) _
  · intro i; rw [(h i).eq, mul_assoc, (hc.idem i).eq]
  · intro i j ne; rw [(h i).eq, mul_assoc, hc.ortho ne, mul_zero]
variable [Fintype I]

theorem rk_le_cells (hc : CompleteOrthogonalIdempotents c) (f : R) :
    rk f ≤ ∑ i, rk (c i * f) := by
  simpa [← Finset.sum_mul, hc.complete] using rk_sum_le Finset.univ (fun i => c i * f)

omit [Lab R] in
theorem cell_sum (hc : CompleteOrthogonalIdempotents c) (f : I → R) (i : I) :
    c i * (∑ j, c j * f j) = c i * f i := by
  rw [Finset.mul_sum, Fintype.sum_eq_single i]
  · exact tail (hc.idem i) _
  · exact fun j ne => tail_zero (hc.ortho ne.symm) _

structure As (cell f v : R) : Prop where
  eq : cell * f = cell * v
  comm : Commute cell v

omit [Lab R] in
theorem as_sum (hc : CompleteOrthogonalIdempotents c)
    (f : I → R) (i : I) (h : Commute (c i) (f i)) :
    As (c i) (∑ j, c j * f j) (f i) :=
  ⟨cell_sum hc f i, h⟩

omit [Lab R] in
theorem sum_of_as (hc : CompleteOrthogonalIdempotents c)
    (v : I → R) (h : ∀ i, As (c i) f (v i)) :
    ∑ i, c i * v i = f :=
  calc
    _ = ∑ i, c i * f := Finset.sum_congr rfl fun i _ => (h i).eq.symm
    _ = _ := by rw [← Finset.sum_mul, hc.complete, one_mul]

theorem rk_of_as (hc : CompleteOrthogonalIdempotents c)
    (v : I → R) (h : ∀ i, As (c i) f (v i)) :
    rk f = ∑ i, rk (c i * v i) := by
  rw [← sum_of_as hc v h]
  exact rk_sum_blocks _ hc.toOrthogonalIdempotents _ (fun i => (h i).comm)
end
namespace As
variable {p v w : R}
omit [Lab R]

theorem refl (h : Commute p f) : As p f f := ⟨rfl, h⟩

theorem mul (hf : As p f v) (hg : As p g w) : As p (f * g) (v * w) := by
  refine ⟨?_, hf.comm.mul_right hg.comm⟩
  rw [tail hf.eq, hf.comm.eq, mul_assoc, hg.eq, cross hf.comm]

theorem sub (hf : As p f v) (hg : As p g w) : As p (f - g) (v - w) := by
  refine ⟨?_, hf.comm.sub_right hg.comm⟩
  rw [mul_sub, mul_sub, hf.eq, hg.eq]
end As

theorem Cells.rk_of_as {I : Type*} [Fintype I] {j : ℕ} (C : Cells R I j)
    (v : I → R) (h : ∀ i, As (C.cell i) f (v i)) (hv : ∀ i, On {j}ᶜ (v i)) :
    rk f = (Fintype.card I : ℝ)⁻¹ * ∑ i, rk (v i) := by
  rw [Approx.rk_of_as C.meas v h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(C.loc i).rk_mul (hv i) disjoint_compl_right, C.mass]
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
end
end
end

-- C08.Approx.Lab.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
open Split Sheet Ob Arr Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Classical
variable {C : Sheet} [C.Tensor] [C.Length] [C.Rectangle]

class Ready (C : Sheet) [C.Tensor] [C.Length] : Prop where
  split : SplitEpi C
  scale : ∀ r : ℝ, 0 < r → ∃ X : C.Ob, X.rk = r
  rational : Nonempty (ℚ →+* (1 : C.Ob).End)

omit [C.Rectangle] in
private lemma spectator_lift [C.Ab] [Ready C] {f g : C.Arr}
    (e : f.tgt = g.tgt) (h : g.im ≤ f.im) :
    ∃ (S : C.Ob), 0 < S.rk ∧
      ∃ m, ((Sheet.Arr.On m (g.src * S) (f.src * S))) ∧ (Sheet.Arr.comp (f * S.id) m) = g * S.id := by
  let i := f.tgt.incl f.im
  have ti : i.tgt = f.tgt := tgt_incl ..
  have mi : i.Mono := mono_incl ..
  have ii : f.im = i.im := (im_incl (by exact im_le_full f)).symm
  have ef := comp_into mi ti.symm ii.le
  have eg := comp_into mi (ti.trans e).symm (h.trans ii.le)
  obtain ⟨S,p,s,ts,hs⟩ := Ready.split (f.into i) (epi_into mi ti.symm ii)
  refine ⟨S,p, (Sheet.Arr.comp s ((g.into i) * S.id)), by exact on_iff.mpr ⟨Eq.trans (src_comp s (g.into i * S.id)) (Eq.trans (src_mul (g.into i) S.id) (Eq.trans (congrArg (fun x => x * S.id.src) (src_into g i)) (congrArg (fun x => g.src * x) (src_id S)))), Eq.trans (tgt_comp s (g.into i * S.id)) (Eq.trans (on_iff.mp ts).right (congrArg (fun x => x * S) (src_into f i)))⟩, ?_⟩
  conv_lhs => lhs; lhs; rw [← ef]
  (focus (rewrite [comp_mul_id, comp_assoc, ← comp_assoc _ s, hs, id_comp, ← comp_mul_id, eg]; rotate_left; exact Eq.trans (Eq.trans (tgt_into g i) (Eq.trans (src_incl f.tgt f.im) (Eq.trans (congrArg (fun x => x.sub f.im) e) (congrArg (fun x => g.tgt.sub x) (Eq.trans ii (congrArg (fun x => x.im) (Eq.trans (congrArg (fun x => x.incl f.im) e) (congrArg (fun x => g.tgt.incl x) ii)))))))) (Eq.symm (Eq.trans (src_incl f.tgt f.im) (Eq.trans (congrArg (fun x => x.sub f.im) e) (congrArg (fun x => g.tgt.sub x) (Eq.trans ii (congrArg (fun x => x.im) (Eq.trans (congrArg (fun x => x.incl f.im) e) (congrArg (fun x => g.tgt.incl x) ii)))))))); exact Eq.trans (Eq.trans (tgt_mul (g.into i) S.id) (Eq.trans (congrArg (fun x => x * S.id.tgt) (Eq.trans (tgt_into g i) (Eq.trans (src_incl f.tgt f.im) (Eq.trans (congrArg (fun x => x.sub f.im) e) (congrArg (fun x => g.tgt.sub x) (Eq.trans ii (congrArg (fun x => x.im) (Eq.trans (congrArg (fun x => x.incl f.im) e) (congrArg (fun x => g.tgt.incl x) ii))))))))) (congrArg (fun x => g.tgt.sub (g.tgt.incl i.im).im * x) (tgt_id S)))) (Eq.symm (congrArg (fun x => x * S) (Eq.trans (tgt_into f i) (Eq.trans (src_incl f.tgt f.im) (Eq.trans (congrArg (fun x => x.sub f.im) e) (congrArg (fun x => g.tgt.sub x) (Eq.trans ii (congrArg (fun x => x.im) (Eq.trans (congrArg (fun x => x.incl f.im) e) (congrArg (fun x => g.tgt.incl x) ii)))))))))); exact Eq.trans (Eq.trans (tgt_into f i) (Eq.trans (src_incl f.tgt f.im) (Eq.trans (congrArg (fun x => x.sub f.im) e) (congrArg (fun x => g.tgt.sub x) (Eq.trans ii (congrArg (fun x => x.im) (Eq.trans (congrArg (fun x => x.incl f.im) e) (congrArg (fun x => g.tgt.incl x) ii)))))))) (Eq.symm (Eq.trans (src_incl f.tgt f.im) (Eq.trans (congrArg (fun x => x.sub f.im) e) (congrArg (fun x => g.tgt.sub x) (Eq.trans ii (congrArg (fun x => x.im) (Eq.trans (congrArg (fun x => x.incl f.im) e) (congrArg (fun x => g.tgt.incl x) ii)))))))); try with_reducible rfl))

omit [C.Tensor] [C.Length] [C.Rectangle] in
private lemma projection {f p s : C.Arr}
    (t : f.tgt = p.src) (h : f.im = p.ker)
    (ts : (Sheet.Arr.On s p.tgt p.src)) (hs : (Sheet.Arr.comp p s) = p.tgt.id) :
    ∃ g, ((Sheet.Arr.On g f.tgt f.tgt)) ∧ g.im ≤ f.im ∧ (Sheet.Arr.comp g f) = f := by
  refine ⟨f.tgt.id - (Sheet.Arr.comp s p), by exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_sub f.tgt.id (s.comp p)) (Eq.trans (src_id f.tgt) t)) (Eq.symm t), Eq.trans (Eq.trans (tgt_sub f.tgt.id (s.comp p)) (Eq.trans (tgt_id f.tgt) t)) (Eq.symm t)⟩, ?_, ?_⟩
  · rw [h]
    rintro _ ⟨x,hx,rfl⟩
    exact mem_ker.mpr ⟨by exact Cut.wt_mem (apply_mem (f.tgt.id - s.comp p) x) (Eq.mpr (congrArg (fun x => x.full ≤ p.src.full) (Eq.trans (tgt_sub f.tgt.id (s.comp p)) (Eq.trans (tgt_id f.tgt) t))) (le_refl p.src.full)), by (focus (rewrite [sub_apply, map_sub, apply_id, comp_apply, ← comp_apply, hs, id_apply, sub_self]; rotate_left; exact apply_mem p x; exact Eq.symm t; exact par_iff.mpr ⟨Eq.trans (Eq.trans (src_id f.tgt) t) (Eq.symm (src_comp s p)), Eq.trans (Eq.trans (tgt_id f.tgt) t) (Eq.symm (Eq.trans (tgt_comp s p) (on_iff.mp ts).right))⟩; try with_reducible rfl))⟩
  · refine Arr.ext (by exact src_comp (f.tgt.id - s.comp p) f) (by exact Eq.trans (Eq.trans (tgt_comp (f.tgt.id - s.comp p) f) (Eq.trans (tgt_sub f.tgt.id (s.comp p)) (Eq.trans (tgt_id f.tgt) t))) (Eq.symm t)) (fun x => ?_)
    have zero := (mem_ker.mp (h.le (f.apply_mem_im x))).2
    (focus (rewrite [comp_apply, sub_apply, comp_apply, zero, map_zero, sub_zero, id_apply]; rotate_left; exact apply_mem f x; exact par_iff.mpr ⟨Eq.trans (Eq.trans (src_id f.tgt) t) (Eq.symm (src_comp s p)), Eq.trans (Eq.trans (tgt_id f.tgt) t) (Eq.symm (Eq.trans (tgt_comp s p) (on_iff.mp ts).right))⟩; try with_reducible rfl))
variable [C.Ab] [C.FlatRects] [C.ProductLength] [Ready C]

omit [C.ProductLength] in
private lemma spectator_proj (f : C.Arr) :
    ∃ (S : C.Ob), 0 < S.rk ∧ ∃ g : C.Arr,
      ((Sheet.Arr.On g ((f * S.id).tgt) ((f * S.id).tgt))) ∧
      g.im ≤ (f * S.id).im ∧ (Sheet.Arr.comp g (f * S.id)) = f * S.id := by
  obtain ⟨S,h,s,ts,hs⟩ := Ready.split (f.tgt.proj f.im) (epi_proj ..)
  refine ⟨S,h, projection (s := s) (p := f.tgt.proj f.im * S.id) (by exact Eq.trans (Eq.trans (tgt_mul f S.id) (congrArg (fun x => f.tgt * x) (tgt_id S))) (Eq.symm (Eq.trans (src_mul (f.tgt.proj f.im) S.id) (Eq.trans (congrArg (fun x => x * S.id.src) (src_proj f.tgt f.im)) (congrArg (fun x => f.tgt * x) (src_id S)))))) ?_ (by exact on_iff.mpr ⟨Eq.trans (Eq.trans (on_iff.mp ts).left (congrArg (fun x => x * S) (tgt_proj f.tgt f.im))) (Eq.symm (Eq.trans (tgt_mul (f.tgt.proj f.im) S.id) (Eq.trans (congrArg (fun x => x * S.id.tgt) (tgt_proj f.tgt f.im)) (congrArg (fun x => f.tgt.quot f.im * x) (tgt_id S))))), Eq.trans (Eq.trans (on_iff.mp ts).right (congrArg (fun x => x * S) (src_proj f.tgt f.im))) (Eq.symm (Eq.trans (src_mul (f.tgt.proj f.im) S.id) (Eq.trans (congrArg (fun x => x * S.id.src) (src_proj f.tgt f.im)) (congrArg (fun x => f.tgt * x) (src_id S)))))⟩) (by rw [hs]; congr 1; exact Eq.trans (congrArg (fun x => x * S) (tgt_proj f.tgt f.im)) (Eq.symm (Eq.trans (tgt_mul (f.tgt.proj f.im) S.id) (Eq.trans (congrArg (fun x => x * S.id.tgt) (tgt_proj f.tgt f.im)) (congrArg (fun x => f.tgt.quot f.im * x) (tgt_id S))))))⟩
  (focus (rewrite [im_mul, im_id, ker_mul_id, ker_proj]; rotate_left; exact im_le_full f; try with_reducible rfl))

private lemma spectator_regular {X : C.Ob} (f : X.End) :
    ∃ S : C.Ob, 0 < S.rk ∧ let a := (Slot.right X S).op f; ∃ b, a*b*a = a := by
  obtain ⟨S,sp,g,t,h,m⟩ := spectator_proj f.arr
  obtain ⟨T,tp,b,u,k⟩ := spectator_lift t.tgt.symm h
  refine ⟨S*T, by rw [rk_mul]; exact mul_pos sp tp, ⟨b,by exact on_iff.mpr ⟨Eq.trans (on_iff.mp u).left (Eq.trans (congrArg (fun x => x * T) (Eq.trans (on_iff.mp t).left (Eq.trans (tgt_mul f.arr S.id) (Eq.trans (congrArg (fun x => x * S.id.tgt) (Hom.tgt_arr f)) (congrArg (fun x => X * x) (tgt_id S)))))) (mul_assoc X S T)), Eq.trans (on_iff.mp u).right (Eq.trans (congrArg (fun x => x * T) (Eq.trans (src_mul f.arr S.id) (Eq.trans (congrArg (fun x => x * S.id.src) (Hom.src_arr f)) (congrArg (fun x => X * x) (src_id S))))) (mul_assoc X S T))⟩⟩, Hom.ext ?_⟩
  change (Sheet.Arr.comp (((Sheet.Arr.comp (f.arr * (S*T).id) b))) (f.arr * (S*T).id)) = f.arr * (S*T).id
  (focus (rewrite [Ob.id_mul, ← mul_assoc, k, ← comp_mul_id, m]; rotate_left; exact Eq.trans (Eq.trans (tgt_mul f.arr S.id) (Eq.trans (congrArg (fun x => x * S.id.tgt) (Hom.tgt_arr f)) (congrArg (fun x => X * x) (tgt_id S)))) (Eq.symm (Eq.trans (on_iff.mp t).left (Eq.trans (tgt_mul f.arr S.id) (Eq.trans (congrArg (fun x => x * S.id.tgt) (Hom.tgt_arr f)) (congrArg (fun x => X * x) (tgt_id S)))))); try with_reducible rfl))

private lemma cyl_regular {s : Set ℕ} {x : Cyl C} (h : Cyl.Local s x) (hs : s.Nonempty) :
    ∃ y, Cyl.Local s y ∧ x*y*x = x := by
  obtain ⟨v,l,f,rfl⟩ := h
  obtain ⟨S,p,b,k⟩ := spectator_regular f
  obtain ⟨i,hi⟩ := hs
  obtain ⟨n,fresh⟩ := v.fresh S p i
  let w := Word.single (C := C) ⟨i,n,S,p⟩
  have d : Disjoint v.set w.set := by simpa [w]
  refine ⟨(v.join w d).cyl b, Cyl.local_cyl ?_ _, ?_⟩
  · rw [Word.colors_join]
    exact Set.union_subset l (by simpa [Word.colors,w])
  · erw [← Word.cyl_first d, ← map_mul, ← map_mul]
    exact congrArg _ k
section
omit [C.Tensor] [C.Rectangle] [C.Ab] [C.FlatRects] [C.ProductLength] [Ready C]

lemma nullity_end {X : C.Ob} (f g : X.End) :
    len (g*f).arr = len f.arr - len (f.arr.im ⊓ g.arr.ker) := by
  (focus (rewrite [← len_im, Hom.arr_mul, im_comp, len_map, gap_eq, len_im]; rotate_left; exact le_trans (im_le_full f.arr) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ g.arr.src.full) (Hom.tgt_arr f)) (congrArg (fun x => X.full ≤ x.full) (Hom.src_arr g))) (le_refl X.full)); try with_reducible rfl))

private lemma ker_end {X : C.Ob} (f g x : X.End) (h : g * (f*x) = 0) :
    len (g*f).arr + len (f*x).arr ≤ len f.arr := by
  have k : (f*x).arr.im ≤ f.arr.im ⊓ g.arr.ker := by
    refine le_inf (im_comp_le_im ..) ?_
    rintro _ ⟨z,_,rfl⟩
    exact mem_ker.mpr ⟨by exact Cut.wt_mem (apply_mem (f * x).arr z) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ g.arr.src.full) (Hom.tgt_arr (f * x))) (congrArg (fun x => X.full ≤ x.full) (Hom.src_arr g))) (le_refl X.full)), by
      rw [← comp_apply, ← Hom.arr_mul, h]; rfl⟩
  rw [nullity_end, ← len_im (f*x).arr]
  linarith only [len_mono k]
end
variable [C.Ranked]

instance : Lab (Cyl C) where
  rk := Cyl.density
  rk_nn x := by
    obtain ⟨v,f,rfl⟩ := x.exists₁
    rw [Cyl.density_cyl]
    exact div_nonneg f.arr.len_nonneg v.pos.le
  rk_zero := by
    rw [← map_zero Word.nil.cyl, Cyl.density_cyl]; simp
  rk_one := by
    rw [← map_one Word.nil.cyl, Cyl.density_cyl, Hom.arr_one, len_id,
      div_self Word.nil.pos.ne']
  rankSumLe x y := by
    obtain ⟨v,f,g,rfl,rfl⟩ := x.exists₂ y
    rw [← map_add, Cyl.density_cyl, Cyl.density_cyl, Cyl.density_cyl, ← add_div]
    exact div_le_div_of_nonneg_right (len_add_le ..) v.pos.le
  mul_le_l x y := by
    obtain ⟨v,f,g,rfl,rfl⟩ := x.exists₂ y
    rw [← map_mul, Cyl.density_cyl, Cyl.density_cyl]
    exact div_le_div_of_nonneg_right (len_comp_le_left ..) v.pos.le
  mul_le_r x y := by
    obtain ⟨v,f,g,rfl,rfl⟩ := x.exists₂ y
    rw [← map_mul, Cyl.density_cyl, Cyl.density_cyl]
    exact div_le_div_of_nonneg_right (len_comp_le_right ..) v.pos.le
  ker_le x y z h := by
    obtain ⟨v,f,g,k,rfl,rfl,rfl⟩ := x.exists₃ y z
    rw [← map_mul, ← map_mul, ← map_zero v.cyl] at h
    rw [← map_mul, ← map_mul, Cyl.density_cyl, Cyl.density_cyl, Cyl.density_cyl, ← add_div]
    exact div_le_div_of_nonneg_right (ker_end _ _ _ (v.cyl_injective h)) v.pos.le
  On := Cyl.Local
  on_univ := Cyl.local_univ
  on_zero _ := Cyl.local_nil Word.nil.has.zero_mem
  on_one _ := Cyl.local_nil Word.nil.has.one_mem
  on_sub := Cyl.Local.sub
  on_mul := Cyl.Local.mul
  on_mono := Cyl.Local.mono
  shrink := Cyl.Local.shrink
  pinv := by exact cyl_regular
  commute := Cyl.Local.commute
  independent := Cyl.Local.independent
  ren := Cyl.shifting
  rk_ren := Cyl.density_shift
  on_ren := Cyl.Local.move
  ren_eq := Cyl.Local.shift_eq
  ren_refl := Cyl.shift_refl
  ren_trans := Cyl.shift_trans

lemma Word.rk_cyl (v : Word C) (x) :
    Lab.rk (v.cyl x) = len x.arr / v.ob.rk :=
  Cyl.density_cyl ..

lemma Word.ren_cyl (σ : Equiv.Perm ℕ) (v : Word C) (x) :
    ren σ (v.cyl x) = (v.move σ).cyl x :=
  Cyl.shift_cyl σ v x

lemma Word.on_cyl (v : Word C) {s} (h : v.colors ⊆ s) (x) : Lab.On s (v.cyl x) :=
  Cyl.local_cyl h x
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
end
end
end

-- C08.Approx.Graph.lean
section
section
noncomputable section
open Finset
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
open Finset
open Finset
open scoped Classical BigOperators
variable {I J : Type*}

def mark (p : Prop) : ℝ := if p then 1 else 0

lemma mark.one {p} (hp : p) : mark p = 1 := ite_eq_left hp

lemma mark.zero {p} (hp : ¬p) : mark p = 0 := ite_eq_right hp

lemma mark.nn {p} : 0 ≤ mark p := by unfold mark; split <;> simp

lemma mark.le_one {p} : mark p ≤ 1 := by unfold mark; split <;> simp

lemma mark.or {p q r : Prop} (h : p → q ∨ r) : mark p ≤ mark q + mark r := by
  by_cases hp : p
  · rw [mark.one hp]
    rcases h hp with hq|hr
    · rw [mark.one hq]; exact le_add_of_nonneg_right mark.nn
    · rw [mark.one hr]; exact le_add_of_nonneg_left mark.nn
  rw [mark.zero hp]; exact add_nonneg mark.nn mark.nn

lemma mark.sum {p : Prop} {s : Finset I} {q : I → Prop}
    (h : p → ∃ i ∈ s, q i) :
    mark p ≤ ∑ i ∈ s, mark (q i) := by
  by_cases hp : p
  · obtain ⟨i, hi, hq⟩ := h hp
    rw [mark.one hp, ← mark.one hq]
    exact single_le_sum (f := fun i ↦ mark (q i)) (fun _ _ ↦ mark.nn) hi
  rw [mark.zero hp]
  exact sum_nonneg fun _ _ ↦ mark.nn

lemma sum_mark (s : Finset I) (p : I → Prop) [DecidablePred p] :
    ∑ i ∈ s, mark (p i) = #({i ∈ s | p i}) := by
  rw [← sum_boole]
  exact sum_congr rfl fun i _ ↦ by by_cases h : p i <;> simp [mark,h]

lemma mark.not (p : Prop) : mark (¬p) = 1 - mark p := by
  by_cases h : p <;> simp [mark,h]

lemma mark.mono {p q : Prop} (h : p → q) : mark p ≤ mark q := by
  by_cases hp : p
  · rw [mark.one (h hp)]; exact mark.le_one
  rw [mark.zero hp]; exact mark.nn

structure Web (I : Type*) (d : ℕ) where
  nb : I → Finset I
  refl : ∀ i, i ∈ nb i
  symm : ∀ {i j}, j ∈ nb i → i ∈ nb j
  degree : ∀ i, #(nb i) ≤ d
variable {d : ℕ} {τ : ℝ} [Fintype I]

def Web.Hits (G : Web I d) (τ : ℝ) : Prop :=
  ∀ (A B : I → Prop), (∀ i j, j ∈ G.nb i → ¬(A i ∧ B j)) →
    𝔼 i, 𝔼 j, mark (A i ∧ B j) ≤ τ
variable [Nonempty I]

lemma Web.Hits.bound {G : Web I d} (g : G.Hits τ) (A B : I → Prop) :
    𝔼 i, 𝔼 j, mark (A i ∧ B j) ≤ τ + 𝔼 i, ∑ j ∈ G.nb i, mark (A i ∧ B j) := by
  let bad i := ∃ j ∈ G.nb i, A i ∧ B j
  let ok i := A i ∧ ¬ bad i
  have h := g ok B fun i j hj ⟨⟨hi, h⟩, hb⟩ ↦ h ⟨j, hj, hi, hb⟩
  refine le_trans ?_ (add_le_add h (expect_le_expect fun i _ ↦
    mark.sum (p := bad i) (fun x ↦ x)))
  rw [← expect_add_distrib]
  refine expect_le_expect fun i _ ↦ ?_
  rw [← Fintype.expect_const (ι := I) (mark (bad i)), ← expect_add_distrib]
  refine expect_le_expect fun j _ ↦ mark.or fun ⟨hi, hj⟩ ↦ ?_
  exact or_iff_not_imp_right.mpr fun h ↦ ⟨⟨hi, h⟩, hj⟩

private lemma greedy (ok : I → J → Prop) (hτ : τ ≤ 1)
    (k : ℕ) (s : Finset J) (hs : ∀ j ∈ s, τ ≤ 𝔼 i, mark (ok i j))
    (hk : (1 - τ)^k * #s < 1) :
    ∃ t : Finset I, #t ≤ k ∧ ∀ j ∈ s, ∃ i ∈ t, ok i j := by
  induction k generalizing s with
  | zero =>
    have : #s < 1 := by exact_mod_cast (show (#s : ℝ) < 1 from by simpa using hk)
    have : s = ∅ := card_eq_zero.mp (by omega)
    exact ⟨∅, by simp [this]⟩
  | succ k ih =>
    have : 𝔼 i, ∑ j ∈ s, mark (¬ok i j) ≤ (1-τ) * #s := by
      rw [expect_sum_comm, mul_comm]
      refine (sum_le_card_nsmul _ _ (1-τ) ?_).trans_eq (nsmul_eq_mul ..)
      intro j hj
      simp only [mark.not, expect_sub_distrib, Fintype.expect_const]
      exact sub_le_sub_left (hs j hj) _
    obtain ⟨i, _, hi⟩ := exists_le_of_expect_le univ_nonempty this
    rw [sum_mark] at hi
    rw [pow_succ, mul_assoc] at hk
    obtain ⟨t, ht, hj⟩ := ih {j ∈ s | ¬ok i j} (fun j h ↦ hs j (mem_filter.mp h).1)
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hi (pow_nonneg (sub_nonneg.mpr hτ) _)) hk)
    refine ⟨insert i t, (card_insert_le ..).trans (by omega), fun j h ↦ ?_⟩
    by_cases hh : ok i j
    · exact ⟨i, mem_insert_self .., hh⟩
    obtain ⟨i', hi', hh'⟩ := hj j (mem_filter.mpr ⟨h,hh⟩)
    exact ⟨i', mem_insert_of_mem hi', hh'⟩

omit [Nonempty I] in
lemma pair_avg [Fintype J] (f : I × J → ℝ) :
    𝔼 x, f x = 𝔼 i, 𝔼 j, f (i,j) := by rw [← univ_product_univ, expect_product]
variable {b : ℕ}

private lemma sparse (hτ : τ ≤ 1) (hb : (1-τ)^b < (1/4 : ℝ)) :
    ∃ t : Finset (I × I), #t ≤ b * Fintype.card I ∧
      ∀ A B : I → Prop, (∀ i j, (i,j) ∈ t → ¬(A i ∧ B j)) →
        𝔼 i, 𝔼 j, mark (A i ∧ B j) ≤ τ := by
  let ok (x : I × I) (y : Set I × Set I) := x.1 ∈ y.1 ∧ x.2 ∈ y.2
  let s := {y | τ ≤ 𝔼 x, mark (ok x y)}.toFinset
  have miss : (1-τ)^(b * Fintype.card I) * #s < 1 := by
    have hn := s.card_le_univ
    rw [Fintype.card_prod, Fintype.card_set, ← mul_pow] at hn
    have hn' : (#s : ℝ) ≤ 4 ^ Fintype.card I := by exact_mod_cast hn
    have hp := sub_nonneg.mpr hτ
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hn' (pow_nonneg hp _)) ?_
    rw [pow_mul, ← mul_pow]
    exact pow_lt_one₀ (by positivity) (by linarith) Fintype.card_ne_zero
  obtain ⟨t, ht, hs⟩ := greedy ok hτ _ s (fun y h ↦ by simpa [s] using h) miss
  refine ⟨t, ht, fun A B h ↦ ?_⟩
  by_contra! hτ'
  let y : Set I × Set I := ({i | A i},{i | B i})
  have hy : τ ≤ 𝔼 x, mark (ok x y) := by rw [pair_avg]; exact hτ'.le
  obtain ⟨⟨i,j⟩, hij, hh⟩ := hs y (Set.mem_toFinset.mpr hy)
  exact h i j hij hh

omit [Nonempty I] in
lemma markov {p : I → Prop} {f : I → ℝ} {x y : ℝ}
    (hx : 0 < x) (hf : ∀ i, 0 ≤ f i) (hp : ∀ i, p i → x ≤ f i)
    (hy : 𝔼 i, f i ≤ x * y) :
    𝔼 i, mark (p i) ≤ y := by
  refine le_of_mul_le_mul_left ?_ hx
  rw [mul_expect]
  refine le_trans (expect_le_expect ?_) hy
  intro i _
  by_cases h : p i
  · simpa [mark.one h] using hp i h
  · simpa [mark.zero h] using hf i

private lemma web_aux (hτ : τ ≤ 1) (hb : (1-τ)^b < (1/4 : ℝ))
    (hd : 0 < d) (hd' : 2 * (b : ℝ) ≤ d * τ) :
    ∃ G : Web I (d+1), G.Hits (3*τ) := by
  obtain ⟨t, ht, hh⟩ := sparse (I := I) hτ hb
  let adj i j := (i,j) ∈ t ∨ (j,i) ∈ t
  let deg i := ∑ j, mark (adj i j)
  let bad i := (d : ℝ) < deg i
  have hb : 𝔼 i, mark (bad i) ≤ τ := by
    refine markov (x := d) (f := deg) (by positivity) (fun _ ↦ sum_nonneg fun _ _ ↦ mark.nn)
      (fun _ h ↦ le_of_lt h) (le_trans ?_ hd')
    rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ (by positivity)]
    have : ∑ i, ∑ j, mark ((i,j) ∈ t) = #t := by
      rw [← sum_product', univ_product_univ, sum_mark]
      simp
    refine le_trans (sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦
      mark.or (q := (i,j) ∈ t) (r := (j,i) ∈ t) id) ?_
    simp only [sum_add_distrib]
    rw [this, sum_comm, this, mul_assoc, two_mul]
    exact add_le_add (by exact_mod_cast ht) (by exact_mod_cast ht)
  let G : Web I (d+1) := {
    nb := fun i ↦ insert i ({j | ¬bad i ∧ ¬bad j ∧ adj i j} : Finset I)
    refl := fun _ ↦ mem_insert_self ..
    symm := by
      intro i j
      simp only [mem_insert, mem_filter_univ]
      rintro (h|⟨hi,hj,h⟩)
      · exact Or.inl h.symm
      · exact Or.inr ⟨hj,hi,or_comm.mp h⟩
    degree := by
      intro i
      refine (card_insert_le ..).trans (Nat.add_le_add_right ?_ _)
      by_cases h : bad i
      · simp [h]
      have hh : deg i ≤ d := le_of_not_gt h
      unfold deg at hh
      rw [sum_mark] at hh
      refine le_trans (card_le_card ?_) (Nat.cast_le.mp hh)
      intro j
      simp only [mem_filter_univ]
      exact fun hj ↦ hj.2.2
  }
  refine ⟨G, fun A B h ↦ ?_⟩
  let A' i := ¬bad i ∧ A i
  let B' i := ¬bad i ∧ B i
  have T := hh A' B' fun i j ht ⟨⟨hi,ha⟩,hj,hb⟩ ↦
    h i j (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,hi,hj,Or.inl ht⟩)) ⟨ha,hb⟩
  have point i j : mark (A i ∧ B j) ≤ mark (A' i ∧ B' j) + (mark (bad i) + mark (bad j)) := by
    refine le_trans ?_ (add_le_add le_rfl (mark.or id))
    exact mark.or fun ⟨ha,hb⟩ ↦ or_iff_not_imp_right.mpr fun h ↦
      ⟨⟨(not_or.mp h).1,ha⟩,(not_or.mp h).2,hb⟩
  refine le_trans (expect_le_expect fun i _ ↦ expect_le_expect fun j _ ↦ point i j) ?_
  simp only [expect_add_distrib, Fintype.expect_const]
  linarith only [T,hb]

theorem Web.exists_hits (hτ : 0 < τ) :
    ∃ d, ∀ (I : Type*) [Fintype I] [Nonempty I], ∃ G : Web I d, G.Hits τ := by
  let x := min (τ/3) 1
  have hx : 0 < x := by unfold x; positivity
  obtain ⟨b,hb⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < 1/4 by norm_num)
    (show 1 - x < 1 by linarith)
  obtain ⟨d,hd⟩ := exists_nat_gt (2 * b / x)
  have hd' : (0:ℝ) < d := lt_of_le_of_lt (by positivity) hd
  refine ⟨d+1, fun I _ _ ↦ ?_⟩
  obtain ⟨G,h⟩ := web_aux (I := I) (show x ≤ 1 from min_le_right ..) hb
    (Nat.cast_pos.mp hd') ((div_lt_iff₀ hx).mp hd).le
  exact ⟨G, fun A B he ↦ (h A B he).trans
    (by linarith only [show x ≤ τ/3 from min_le_left ..])⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
end
end
end

-- C08.Approx.Predict.lean
section
section
noncomputable section
open Finset
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
open Finset
open Finset
open scoped Classical BigOperators

structure Law (Ω : Type*) [Fintype Ω] where
  w : Ω → ℝ
  nn : ∀ x, 0 ≤ w x
  total : ∑ x, w x = 1
variable {Ω I C : Type*} [Fintype Ω]
namespace Law
variable (P : Law Ω)

def avg (f : Ω → ℝ) : ℝ := ∑ x, P.w x * f x

lemma mono {f g} (h : ∀ x, f x ≤ g x) : P.avg f ≤ P.avg g :=
  sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (h x) (P.nn x)

lemma nonneg {f} (h : ∀ x, 0 ≤ f x) : 0 ≤ P.avg f :=
  sum_nonneg fun x _ ↦ mul_nonneg (P.nn x) (h x)

lemma const (r : ℝ) : (P.avg fun _ ↦ r) = r := by rw [avg, ← sum_mul, P.total, one_mul]

lemma add (f g) : (P.avg fun x ↦ f x + g x) = P.avg f + P.avg g := by
  simp [avg, mul_add, sum_add_distrib]

lemma sum (s : Finset I) (f : Ω → I → ℝ) :
    (P.avg fun x ↦ ∑ i ∈ s, f x i) = ∑ i ∈ s, P.avg fun x ↦ f x i := by
  simp only [avg,mul_sum]; rw [sum_comm]

lemma expect [Fintype I] (f : Ω → I → ℝ) :
    (P.avg fun x ↦ 𝔼 i, f x i) = 𝔼 i, P.avg fun x ↦ f x i := by
  simp only [avg, mul_expect]; rw [expect_sum_comm]

lemma mul_right (f) (r : ℝ) :
    (P.avg fun x ↦ f x * r) = P.avg f * r := by
  simp only [avg, sum_mul, mul_assoc]

lemma event_not (p : Ω → Prop) :
    (P.avg fun x ↦ mark (¬p x)) = 1 - P.avg fun x ↦ mark (p x) := by
  rw [eq_sub_iff_add_eq, ← P.add]
  simp only [mark.not, sub_add_cancel, P.const]

lemma event_sum (p : Ω → Prop) [DecidablePred p] :
    (P.avg fun x ↦ mark (p x)) = ∑ x ∈ univ.filter p, P.w x := by
  rw [avg, sum_filter]
  exact sum_congr rfl fun x _ ↦ by by_cases h : p x <;> simp [mark,h]

lemma two {p : Ω → Ω → Prop} {safe : Ω → Prop} {r : ℝ}
    (hs : 1 - r ≤ P.avg fun x ↦ mark (safe x))
    (h : ∀ x y, safe x → safe y → ¬p x y) :
    (P.avg fun x ↦ P.avg fun y ↦ mark (p x y)) ≤ 2*r := by
  have a x y : mark (p x y) ≤ mark (¬safe x) + mark (¬safe y) := by
    refine mark.or fun hp ↦ ?_
    by_contra! hh
    exact h x y hh.1 hh.2 hp
  refine le_trans (P.mono fun x ↦ P.mono (a x)) ?_
  simp only [P.add, P.const, P.event_not]
  linarith

private lemma center [Nonempty Ω] (cell : Ω → Prop) (bad : Ω → Ω → Prop)
    (cost : Ω → Ω → Prop)
    (h : ∀ x y, cell x → cell y → bad x y → cost x y)
    (t : ℝ) :
    ∃ z, (P.avg fun y ↦ mark (cell y ∧ bad z y)) * t ≤
      t^2 + P.avg fun x ↦ P.avg fun y ↦ mark (cost x y) := by
  let err x := P.avg fun y ↦ mark (cell y ∧ bad x y)
  obtain ⟨z, _, hz⟩ := exists_min_image univ err univ_nonempty
  refine ⟨z, ?_⟩
  change err z * t ≤ _
  have b x : mark (cell x ∧ bad z x) * err z ≤ P.avg fun y ↦ mark (cost x y) := by
    by_cases hx : cell x ∧ bad z x
    · rw [mark.one hx, one_mul]
      exact (hz x (mem_univ _)).trans (P.mono fun y ↦ mark.mono fun ⟨hy,hb⟩ ↦ h x y hx.1 hy hb)
    · rw [mark.zero hx, zero_mul]
      exact P.nonneg fun y ↦ mark.nn
  have a := P.mono b
  rw [P.mul_right] at a
  change err z * err z ≤ _ at a
  refine le_trans ?_ (add_le_add le_rfl a)
  nlinarith only [sq_nonneg (t - err z), sq_nonneg t, sq_nonneg (err z)]
variable [Fintype I] [Nonempty I]

private lemma propagate {τ e : ℝ} {d : ℕ} {G : Web I d} (g : G.Hits τ)
    (A B : Ω → Ω → I → Prop) (he : 0 ≤ e)
    (edge : ∀ i j, j ∈ G.nb i →
      (P.avg fun x ↦ P.avg fun y ↦ mark (A x y i ∧ B x y j)) ≤ e) :
    𝔼 j, 𝔼 i, (P.avg fun x ↦ P.avg fun y ↦ mark (A x y i ∧ B x y j)) ≤ τ + d*e := by
  have h := P.mono fun x ↦ P.mono fun y ↦ g.bound (A x y) (B x y)
  simp only [P.expect, P.sum, P.add, P.const] at h
  rw [expect_comm]
  refine h.trans (add_le_add le_rfl (expect_le univ_nonempty fun i _ ↦ ?_))
  exact (sum_le_card_nsmul _ _ e (edge i)).trans
    ((nsmul_eq_mul ..).le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast G.degree i) he))
end Law

def Threshold (τ ξ ρ : ℝ) (d m : ℕ) : Prop :=
  ∃ t : ℝ, 0 < t ∧ t^2 < 1 ∧ 2*m*t ≤ ρ ∧ τ + d*(2*ξ) + ξ ≤ t^2
variable [Fintype I] [Nonempty I] [Fintype C]

theorem Law.predict [Nonempty Ω] (P : Law Ω)
    {τ ξ ρ : ℝ} {d : ℕ} {G : Web I d} (g : G.Hits τ)
    (hξ : 0 ≤ ξ) (ht : Threshold τ ξ ρ d (Fintype.card C))
    (good : I → Prop) (hg : 𝔼 i, mark (¬good i) ≤ ξ)
    (s : I → Ω → C) (bad : I → Ω → Ω → Prop)
    (edge : ∀ i j, good i → good j → j ∈ G.nb i →
      ∃ safe : Ω → Prop, (1 - ξ ≤ P.avg fun x ↦ mark (safe x)) ∧
        ∀ x y, safe x → safe y → s i x = s i y → ¬bad j x y) :
    ∃ j, good j ∧ ∃ guess : I → C → Ω,
      𝔼 i, (P.avg fun y ↦ mark (good i ∧ bad j (guess i (s i y)) y)) ≤ ρ := by
  obtain ⟨t, htp, ht1, hρ, ht⟩ := ht
  let A x y i := good i ∧ s i x = s i y
  let B x y j := good j ∧ bad j x y
  let c i j := P.avg fun x ↦ P.avg fun y ↦ mark (A x y i ∧ B x y j)
  have hc : 𝔼 j, ((𝔼 i, c i j) + mark (¬good j)) ≤ t^2 := by
    rw [expect_add_distrib]
    refine le_trans (add_le_add ?_ hg) ht
    refine P.propagate g A B (by positivity) fun i j hij ↦ ?_
    by_cases h : good i ∧ good j
    · obtain ⟨safe,hp,hs⟩ := edge i j h.1 h.2 hij
      exact P.two hp fun x y hx hy ⟨⟨_,he⟩,_,hb⟩ ↦ hs x y hx hy he hb
    · apply P.two (safe := fun _ ↦ True)
      · simp only [mark.one trivial, P.const]; linarith only [hξ]
      · exact fun _ _ _ _ ⟨⟨hi,_⟩,hj,_⟩ ↦ h ⟨hi,hj⟩
  obtain ⟨j,_,hj⟩ := exists_le_of_expect_le univ_nonempty hc
  have hjg : good j := by
    by_contra hn
    rw [mark.one hn] at hj
    have hnn : 0 ≤ 𝔼 i, c i j := expect_nonneg fun i _ ↦
      P.nonneg fun x ↦ P.nonneg fun y ↦ mark.nn
    linarith only [hj,ht1,hnn]
  rw [mark.zero (not_not.mpr hjg), add_zero] at hj
  choose guess hguess using fun i k ↦
    P.center (fun x ↦ good i ∧ s i x = k) (bad j)
      (fun x y ↦ A x y i ∧ B x y j)
      (fun x y hx hy hb ↦ ⟨⟨hx.1,hx.2.trans hy.2.symm⟩,hjg,hb⟩) t
  refine ⟨j, hjg, guess, ?_⟩
  refine le_trans ?_ hρ
  refine le_of_mul_le_mul_right ?_ htp
  rw [expect_mul]
  have a i :
      (P.avg fun y ↦ mark (good i ∧ bad j (guess i (s i y)) y)) * t ≤
      Fintype.card C * (t^2 + c i j) := by
    have b y : mark (good i ∧ bad j (guess i (s i y)) y) ≤
        ∑ k, mark ((good i ∧ s i y = k) ∧ bad j (guess i k) y) :=
      mark.sum fun ⟨hi,hb⟩ ↦ ⟨s i y, mem_univ _, ⟨hi,rfl⟩, hb⟩
    refine le_trans (mul_le_mul_of_nonneg_right (P.mono b) htp.le) ?_
    rw [P.sum, sum_mul, ← nsmul_eq_mul, ← card_univ]
    exact sum_le_card_nsmul _ _ _ fun k _ ↦ hguess i k
  refine le_trans (expect_le_expect fun i _ ↦ a i) ?_
  rw [← mul_expect, expect_add_distrib, Fintype.expect_const]
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hj) (by positivity)).trans_eq (by ring)

def Tiny (p : ℝ → Prop) : Prop := ∃ a : ℝ, 0 < a ∧ ∀ x : ℝ, 0 < x → x ≤ a → p x
namespace Tiny
variable {p q : ℝ → Prop} {a : ℝ}

lemma pick (h : Tiny p) : ∃ x, 0 < x ∧ p x :=
  let ⟨a,ha,h⟩ := h; ⟨a,ha,h a ha le_rfl⟩

lemma mono (h : Tiny p) (g : ∀ x, 0 < x → p x → q x) : Tiny q :=
  let ⟨a,ha,h⟩ := h; ⟨a,ha,fun x hx hxa ↦ g x hx (h x hx hxa)⟩

lemma and (h : Tiny p) (g : Tiny q) : Tiny fun x ↦ p x ∧ q x :=
  let ⟨a,ha,h⟩ := h; let ⟨b,hb,g⟩ := g
  ⟨min a b, lt_min ha hb, fun x hx hxab ↦
    let ⟨hxa,hxb⟩ := le_min_iff.mp hxab; ⟨h x hx hxa, g x hx hxb⟩⟩

lemma le (ha : 0 < a) : Tiny fun x ↦ x ≤ a := ⟨a,ha,fun _ _ h ↦ h⟩

lemma mul (c : ℝ) (ha : 0 < a) : Tiny fun x ↦ c * x ≤ a := by
  have hc : 0 < max c 1 := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  exact (le (div_pos ha hc)).mono fun x hx h ↦
    (mul_le_mul_of_nonneg_right (le_max_left ..) hx.le).trans ((le_div_iff₀' hc).mp h)
end Tiny

lemma threshold_exists {ρ : ℝ} (hρ : 0 < ρ) (m : ℕ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ d, Tiny fun ξ ↦ Threshold τ ξ ρ d m := by
  obtain ⟨t,ht,ht1,hm⟩ :=
    ((Tiny.le (show (0:ℝ) < 1/2 by norm_num)).and (Tiny.mul (2*m) hρ)).pick
  have hτ : 0 < t^2 / 2 := by positivity
  refine ⟨_, hτ, fun d ↦ (Tiny.mul (d*2 + 1) hτ).mono fun ξ _ h ↦ ?_⟩
  exact ⟨t, ht, by nlinarith only [ht,ht1], hm, by linarith only [h]⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
end
end
end

-- C08.Approx.Grid.lean
section
section
noncomputable section
open Finset
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
open Finset
open Finset
open scoped Classical BigOperators

structure Grid (K : Type) [MetricSpace K] where
  ε : ℝ
  n : ℕ
  pos : 0 < n
  v : Fin n → K
  δ : ℝ
  ρ : ℝ
  hδ : 0 < δ
  small : δ ≤ ε / 20
  hρ : 0 < ρ
  budget : ρ + (n : ℝ)^5 * (4 * (20 * ρ)) ≤ ε
  classify {Ω : Type} [Fintype Ω] (P : Law Ω) (f : Ω → K) :
    ∃ q : K → Fin n, (∀ x, dist x (v (q x)) ≤ ε / 10) ∧
      (P.avg fun w ↦ mark (∃ y, dist y (f w) ≤ 12*δ ∧ q y ≠ q (f w))) ≤ ρ
variable {K : Type} [MetricSpace K]

private lemma net [CompactSpace K] {r : ℝ} (hr : 0 < r) :
    ∃ n : ℕ, ∃ v : Fin n → K, ∀ x, ∃ i, dist x (v i) ≤ r := by
  obtain ⟨s,_,hf,h⟩ := Metric.finite_approx_of_totallyBounded
    (α := K) isCompact_univ.totallyBounded r hr
  let := hf.fintype
  let e := Fintype.equivFin s
  refine ⟨_, fun i ↦ e.symm i, fun x ↦ ?_⟩
  obtain ⟨y,hy,hm⟩ := Set.mem_iUnion₂.mp (h (Set.mem_univ x))
  refine ⟨e ⟨y,hy⟩, ?_⟩
  simpa using (Metric.mem_ball.mp hm).le

private lemma classify_aux {ε δ ρ : ℝ} {n b : ℕ}
    [Nonempty (Fin n)] [Nonempty (Fin b)]
    {v : Fin n → K} (cov : ∀ x, ∃ i, dist x (v i) ≤ ε / 20)
    (hb : (n : ℝ) ≤ ρ*b) (hδ : 0 < δ) (hs : b * (25 * δ) ≤ ε / 20)
    {Ω : Type} [Fintype Ω] (P : Law Ω) (f : Ω → K) :
    ∃ q : K → Fin n, (∀ x, dist x (v (q x)) ≤ ε / 10) ∧
      (P.avg fun w ↦ mark (∃ y, dist y (f w) ≤ 12*δ ∧ q y ≠ q (f w))) ≤ ρ := by
  let r (j : Fin b) := ε / 20 + j.val * (25 * δ)
  let near x i j := |dist x (v i) - r j| ≤ 12*δ
  have count x i : ∑ j, mark (near x i j) ≤ 1 := by
    rw [sum_mark]
    norm_cast
    apply card_le_one.mpr
    simp only [mem_filter_univ]
    have h (j k : Fin b) (hj : near x i j) (hk : near x i k) : ¬ j < k := by
      intro hjk
      have a : (j.val : ℝ) + 1 ≤ k.val := by exact_mod_cast (show j.val+1 ≤ k.val from hjk)
      have a' := mul_le_mul_of_nonneg_right a hδ.le
      have hj' := (abs_le.mp hj).2
      have hk' := (abs_le.mp hk).1
      unfold r at hj' hk'
      linarith only [a',hj',hk',hδ]
    exact fun j hj k hk ↦ le_antisymm (not_lt.mp (h k j hk hj)) (not_lt.mp (h j k hj hk))
  have frac x : 𝔼 j, mark (∃ i, near x i j) ≤ ρ := by
    rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ (by positivity), Fintype.card_fin]
    have a j : mark (∃ i, near x i j) ≤ ∑ i, mark (near x i j) :=
      mark.sum fun ⟨i,h⟩ ↦ ⟨i,mem_univ _,h⟩
    refine le_trans (sum_le_sum fun j _ ↦ a j) ?_
    rw [sum_comm]
    exact (sum_le_sum fun i _ ↦ count x i).trans (by simpa using hb)
  have h := P.mono (fun w ↦ frac (f w))
  rw [P.expect, P.const] at h
  obtain ⟨j,_,hj⟩ := exists_le_of_expect_le univ_nonempty h
  let ball x i := dist x (v i) ≤ r j
  refine ⟨fun x ↦ Classical.epsilon (ball x), fun x ↦ ?_, le_trans (P.mono ?_) hj⟩
  · have a : ∃ i, ball x i :=
      let ⟨i,hi⟩ := cov x; ⟨i, hi.trans (le_add_of_nonneg_right (by positivity))⟩
    have hr : r j ≤ ε / 10 := by
      have h : j.val * (25 * δ) ≤ ε / 20 :=
        le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast j.isLt.le) (by positivity)) hs
      unfold r; linarith only [h]
    exact le_trans (Classical.epsilon_spec a) hr
  intro w
  refine mark.mono fun ⟨y, hy, hne⟩ ↦ ?_
  by_contra! hnone
  apply hne
  apply congrArg Classical.epsilon
  funext i
  apply propext
  unfold ball
  have ha := abs_le.mp ((abs_dist_sub_le y (f w) (v i)).trans hy)
  constructor <;> intro h <;> by_contra! h'
  all_goals exact hnone i (abs_le.mpr ⟨by linarith only [h,h',ha], by linarith only [h,h',ha]⟩)

lemma Grid.exists_grid [CompactSpace K] [Nonempty K] {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Grid K, g.ε = ε := by
  have he : 0 < ε / 20 := by positivity
  obtain ⟨n,v,cov⟩ := net (K := K) he
  obtain ⟨i,_⟩ := cov (Classical.ofNonempty)
  have hn : 0 < n := i.pos
  obtain ⟨ρ,hρ,h⟩ := (Tiny.mul (1 + (n : ℝ)^5 * 80) hε).pick
  obtain ⟨b,hb⟩ := exists_nat_gt (n / ρ)
  have bp : (0:ℝ) < b := lt_of_le_of_lt (by positivity) hb
  obtain ⟨δ,hδ,hs,hb'⟩ := ((Tiny.le he).and (Tiny.mul (b * 25) he)).pick
  have : Nonempty (Fin n) := ⟨i⟩
  have : Nonempty (Fin b) := ⟨⟨0, Nat.cast_pos.mp bp⟩⟩
  rw [mul_assoc] at hb'
  have hc : (n : ℝ) ≤ ρ * b := (div_le_iff₀' hρ).mp hb.le
  exact ⟨⟨ε, n, hn, v, δ, ρ, hδ, hs, hρ, by linarith only [h],
    fun P f ↦ classify_aux cov hc hδ hb' P f⟩, rfl⟩

class Bi (K : Type) [MetricSpace K] [Group K] : Prop where
  left (a b c : K) : dist (a*b) (a*c) = dist b c
  right (a b c : K) : dist (a*c) (b*c) = dist a b
variable [Group K] [Bi K]
namespace Bi

lemma inv (a b : K) : dist a⁻¹ b⁻¹ = dist a b := by
  rw [← left a, ← right _ _ b, mul_inv_cancel, one_mul, inv_mul_cancel_right, dist_comm]

lemma mul {a b c d : K} {x y : ℝ} (h₁ : dist a b ≤ x) (h₂ : dist c d ≤ y) :
    dist (a*c) (b*d) ≤ x+y := by
  apply le_trans (dist_triangle _ (b*c) _)
  rw [right,left]
  exact add_le_add h₁ h₂

lemma glue {a a' b b' c c' u v g : K} {δ : ℝ}
    (h : dist (c*v) (u*c') ≤ 2*δ)
    (h₁ : dist (a*c) (g*b) ≤ 2*δ)
    (h₂ : dist (a'*c') (g*b') ≤ 2*δ) :
    dist (a*u*a'⁻¹) (g*(b*v*b'⁻¹)*g⁻¹) ≤ 6*δ := by
  let m := (a*c) * v * (a'*c')⁻¹
  rw [show 6*δ = 2*δ + (2*δ + 2*δ) by ring]
  refine (dist_triangle _ m _).trans (add_le_add ?_ ?_)
  · rw [show a*u*a'⁻¹ = a*(u*c')*(a'*c')⁻¹ by group]
    unfold m
    rw [right, mul_assoc a c, left, dist_comm]
    exact h
  · rw [show g*(b*v*b'⁻¹)*g⁻¹ = (g*b)*v*(g*b')⁻¹ by group]
    exact mul (by rw [right]; exact h₁) (by rw [inv]; exact h₂)

lemma jump {a b a' b' g : K} {δ : ℝ}
    (h : dist a (g*b*g⁻¹) ≤ 6*δ)
    (h' : dist a' (g*b'*g⁻¹) ≤ 6*δ) :
    (a = a' → dist b b' ≤ 12*δ) ∧
    (b = b' → dist a a' ≤ 12*δ) := by
  rw [show 12*δ = 6*δ + 6*δ by ring]
  constructor
  · rintro rfl
    rw [← left g, ← right _ _ g⁻¹]
    exact (dist_triangle _ a _).trans (add_le_add (by rw [dist_comm]; exact h) h')
  · rintro rfl
    exact (dist_triangle _ (g*b*g⁻¹) _).trans (add_le_add h (by rw [dist_comm]; exact h'))
end Bi

lemma Grid.decode (g : Grid K) {q : K → Fin g.n}
    (hq : ∀ x, dist x (g.v (q x)) ≤ g.ε / 10)
    {a a' b b' u v : K}
    (h : dist (a*u*a'⁻¹) (b*v*b'⁻¹) ≤ 6*g.δ) :
    dist u ((g.v (q a))⁻¹ * (g.v (q b) * g.v (q v) * (g.v (q b'))⁻¹) * g.v (q a')) ≤ g.ε := by
  rw [← Bi.left a⁻¹, ← Bi.right _ _ a', show a⁻¹ * (a*u*a'⁻¹) * a' = u by group] at h
  have hi (x) : dist x⁻¹ (g.v (q x))⁻¹ ≤ g.ε / 10 := by rw [Bi.inv]; exact hq _
  have err := Bi.mul (Bi.mul (hi a) (Bi.mul (Bi.mul (hq b) (hq v)) (hi b'))) (hq a')
  exact ((dist_triangle ..).trans (add_le_add h err)).trans (by linarith only [g.hδ,g.small])
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
end
end
end

-- C08.Approx.Tune.lean
section
section
noncomputable section
open Finset
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
open Finset
open Finset
open scoped Classical BigOperators

inductive Pin where
| x | y | r | s
deriving DecidableEq
instance : Fintype Pin where
  elems := {.x, .y, .r, .s}
  complete a := by cases a <;> simp

inductive Side where
| c | d | u | v
deriving DecidableEq
instance : Fintype Side where
  elems := {.c, .d, .u, .v}
  complete a := by cases a <;> simp

inductive Tag where
| link : Pin → Tag
| side : Side → Tag
deriving DecidableEq, Fintype

abbrev Obs (L : Type) := L × L × L

inductive Pen (L : Type) (d : ℕ) where
| fork : L → L → Pen L d
| chain : L → L → Pen L d
| join : L → L → Pen L d
| bad : Fin d → L → L → L → Pen L d
deriving Fintype

abbrev Sel (L : Type) (d : ℕ) := L ⊕ Pen L d

def size (L : Type) [Fintype L] : ℝ := Fintype.card L
namespace size
variable (L : Type) [Fintype L]

lemma nn : 0 ≤ size L := Nat.cast_nonneg _

lemma pos [Nonempty L] : 0 < size L := by unfold size; positivity

lemma one_le [Nonempty L] : 1 ≤ size L := by
  unfold size; exact_mod_cast (Fintype.card_pos (α := L))

lemma sel (d : ℕ) : size (Sel L d) = size L + size (Pen L d) := by
  simp [size,Sel]
variable {L}

lemma sum_le {f : L → ℝ} {r : ℝ} (h : ∀ i, f i ≤ r) :
    ∑ i, f i ≤ size L * r :=
  (sum_le_sum fun i _ ↦ h i).trans_eq (by simp [size])

lemma mul_avg (f : L → ℝ) : size L * (𝔼 i, f i) = ∑ i, f i :=
  Fintype.card_mul_expect _
end size
variable {K : Type} [MetricSpace K]

structure Tune (g : Grid K) (L : Type) [Fintype L] where
  τ : ℝ
  d : ℕ
  ξ : ℝ
  z : ℝ
  e : ℝ
  a : ℝ
  β : ℝ
  α : ℝ
  hξ : 0 < ξ
  hz : 0 < z
  he : 0 < e
  ha : 0 < a
  hβ : 0 < β
  hα : 0 < α
  web : ∀ (I : Type) [Fintype I] [Nonempty I], ∃ G : Web I d, G.Hits τ
  predict : Threshold τ ξ g.ρ d (Fintype.card (Obs L))
  fine : size (Sel L d) * ξ ≤ g.ρ
  floor : z ≤ ξ
  read : size (Tag → L) * ((size Tag)^2 + 1) * z ≤ ξ
  gap : size (Sel L d) * e ≤ z * ξ / 2
  condition : size L * e ≤ 1/4
  one : a ≤ e
  many : 4*d*a ≤ e
  outside : β ≤ z
  localize : (2 * size L)^(8*d) * β ≤ a
  base : α ≤ β
  square : size L * (4 * α) ≤ β
variable {g : Grid K} {L : Type} [Fintype L]

lemma Tune.exists_tune : Nonempty (Tune g L) := by
  obtain ⟨τ,hτ,h⟩ := threshold_exists g.hρ (Fintype.card (Obs L))
  obtain ⟨d,w⟩ := Web.exists_hits.{0} hτ
  obtain ⟨ξ,hξ,p,f⟩ :=
    ((h d).and (Tiny.mul (size (Sel L d)) g.hρ)).pick
  obtain ⟨z,hz,zf,zr⟩ :=
    ((Tiny.le hξ).and (Tiny.mul (size (Tag → L) * ((size Tag)^2+1)) hξ)).pick
  obtain ⟨e,he,eg,ec⟩ :=
    ((Tiny.mul (size (Sel L d)) (show 0 < z*ξ/2 by positivity)).and
      (Tiny.mul (size L) (show (0:ℝ) < 1/4 by norm_num))).pick
  obtain ⟨a,ha,o,m⟩ := ((Tiny.le he).and (Tiny.mul (4*d) he)).pick
  obtain ⟨β,hβ,ext,loc⟩ :=
    ((Tiny.le hz).and (Tiny.mul ((2*size L)^(8*d)) ha)).pick
  obtain ⟨α,hα,b,s⟩ := ((Tiny.le hβ).and (Tiny.mul (size L * 4) hβ)).pick
  rw [mul_assoc] at s
  exact ⟨⟨τ,d,ξ,z,e,a,β,α,hξ,hz,he,ha,hβ,hα,w,p,f,zf,zr,eg,ec,o,m,ext,loc,b,s⟩⟩

lemma Tune.xi_le [Nonempty L] (t : Tune g L) : t.ξ ≤ g.ρ :=
  (le_mul_of_one_le_left t.hξ.le (size.one_le _)).trans t.fine

structure Rule (g : Grid K) (L I : Type) where
  j : I
  q : K → Fin g.n
  close : ∀ x, dist x (g.v (q x)) ≤ g.ε / 10
  guess : I → Obs L → L → L → Fin g.n
variable {I : Type}

def Rule.error (D : Rule g L I) (k : L → K) (i : I) (x y : Obs L) : Prop :=
  D.guess i x y.2.1 y.2.2 ≠ D.q (k y.1)
variable [Group K]

def signal (k : L → K) (x : Obs L) := k x.1 * k x.2.2 * (k x.2.1)⁻¹

def Sync (g : Grid K) (k : L → K) (h : K) (x y : Obs L) : Prop :=
  dist (signal k x) (h * signal k y * h⁻¹) ≤ 6*g.δ
variable [Bi K] [Nonempty L] [LinearOrder I] [Fintype I] [Nonempty I]

theorem Tune.rule (t : Tune g L) {G : Web I t.d} (hits : G.Hits t.τ)
    (good : I → Prop) (hg : 𝔼 i, mark (¬good i) ≤ t.ξ)
    (P : Law (I → Obs L)) (k : L → K)
    (edge : ∀ i j, good i → good j → i < j → j ∈ G.nb i →
      ∃ h, 1 - t.ξ ≤ P.avg fun x ↦ mark (Sync g k h (x i) (x j))) :
    ∃ D : Rule g L I, good D.j ∧
      𝔼 i, (P.avg fun x ↦ mark (good i ∧ D.error k i (x i) (x D.j))) ≤ 2*g.ρ := by
  let bad j (x y : I → Obs L) :=
    ¬ dist (signal k (x j)) (signal k (y j)) ≤ 12*g.δ
  obtain ⟨j,hj,c,hc⟩ := P.predict hits t.hξ.le t.predict good hg (fun i x ↦ x i) bad (by
    intro i j hi hj hij
    rcases lt_trichotomy i j with h|rfl|h
    · obtain ⟨a,ha⟩ := edge i j hi hj h hij
      exact ⟨_,ha,fun x y hx hy he ↦ not_not.mpr ((Bi.jump hx hy).1 (congrArg _ he))⟩
    · refine ⟨fun _ ↦ True, ?_, fun x y _ _ he ↦ not_not.mpr ?_⟩
      · simp only [mark.one trivial, P.const]; linarith only [t.hξ]
      · rw [he, dist_self]; linarith only [g.hδ]
    · obtain ⟨a,ha⟩ := edge j i hj hi h (G.symm hij)
      exact ⟨_,ha,fun x y hx hy he ↦ not_not.mpr ((Bi.jump hx hy).2 (congrArg _ he))⟩)
  obtain ⟨q,hq,hb⟩ := g.classify P fun x ↦ k (x j).1
  let raw i x a v := signal k (c i x j) * k a * (k v)⁻¹
  let D : Rule g L I := ⟨j,q,hq,fun i x a v ↦ q (raw i x a v)⟩
  refine ⟨D,hj,?_⟩
  let fail (x : I → Obs L) := ∃ y,
    dist y (k (x j).1) ≤ 12*g.δ ∧ q y ≠ q (k (x j).1)
  have point i (x : I → Obs L) : mark (good i ∧ D.error k i (x i) (x D.j)) ≤
      mark (good i ∧ bad j (c i (x i)) x) + mark (fail x) := by
    refine mark.or fun ⟨hi,he⟩ ↦ ?_
    by_cases h : bad j (c i (x i)) x
    · exact Or.inl ⟨hi,h⟩
    refine Or.inr ⟨raw i (x i) (x j).2.1 (x j).2.2, ?_, he⟩
    unfold raw
    rw [show k (x j).1 = signal k (x j) * k (x j).2.1 * (k (x j).2.2)⁻¹ by
          simp [signal], Bi.right, Bi.right]
    exact not_not.mp h
  refine le_trans (expect_le_expect fun i _ ↦ P.mono (point i)) ?_
  simp only [P.add, expect_add_distrib, Fintype.expect_const]
  rw [two_mul]
  exact add_le_add hc hb
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
end
end
end

-- C08.Approx.Cut.lean
section
section
noncomputable section
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx

structure Cut (R : Type*) [Ring R] where
  carrier : Set R
  principal : ∃ f, carrier = Set.range (f * ·)
variable {R : Type*} [Ring R]
namespace Cut

instance : SetLike (Cut R) R where
  coe := carrier
  coe_injective := by rintro ⟨_, _⟩ ⟨_, _⟩ rfl; rfl

instance : PartialOrder (Cut R) := .ofSetLike (Cut R)
variable {U V : Cut R} {f g x : R}

theorem ext (h : ∀ x, x ∈ U ↔ x ∈ V) : U = V := SetLike.ext h
end Cut

def im (f : R) : Cut R := ⟨Set.range (f * ·), f, rfl⟩
variable {f g x y : R} {U V W : Cut R}

theorem mem_im : x ∈ im f ↔ ∃ y, f * y = x := Iff.rfl

theorem mul_mem_im (f x : R) : f * x ∈ im f := mem_im.mpr ⟨x, rfl⟩

theorem mem_im_self (f : R) : f ∈ im f := mem_im.mpr ⟨1, mul_one _⟩
namespace Cut

theorem exists_im (U : Cut R) : ∃ f, im f = U :=
  let ⟨f, h⟩ := U.principal
  ⟨f, SetLike.coe_injective h.symm⟩

@[simp] theorem zero_mem (U : Cut R) : (0 : R) ∈ U := by
  obtain ⟨f, rfl⟩ := U.exists_im
  exact mem_im.mpr ⟨0, mul_zero _⟩

theorem mul_mem (h : x ∈ U) (y : R) : x * y ∈ U := by
  obtain ⟨f, rfl⟩ := U.exists_im
  obtain ⟨a, rfl⟩ := mem_im.mp h
  rw [mul_assoc]
  exact mul_mem_im _ _

theorem add_mem (hx : x ∈ U) (hy : y ∈ U) : x + y ∈ U := by
  obtain ⟨f, rfl⟩ := U.exists_im
  obtain ⟨a, rfl⟩ := mem_im.mp hx
  obtain ⟨b, rfl⟩ := mem_im.mp hy
  rw [← mul_add]
  exact mul_mem_im _ _

theorem neg_mem (hx : x ∈ U) : -x ∈ U := by simpa using mul_mem hx (-1)

theorem sub_mem (hx : x ∈ U) (hy : y ∈ U) : x - y ∈ U := by
  rw [sub_eq_add_neg]
  exact add_mem hx (neg_mem hy)
end Cut

theorem im_le : im f ≤ U ↔ f ∈ U := by
  refine ⟨fun h => h (mem_im_self _), ?_⟩
  intro h x hx
  obtain ⟨a, rfl⟩ := mem_im.mp hx
  exact Cut.mul_mem h _

theorem test_im {g p q : R} (h : p * g = q * g) (hx : x ∈ im g) :
    p * x = q * x := by
  obtain ⟨a, rfl⟩ := mem_im.mp hx
  rw [tail h, mul_assoc]

theorem test_im_zero (h : f * g = 0) (hx : x ∈ im g) : f * x = 0 := by
  obtain ⟨a, rfl⟩ := mem_im.mp hx
  exact tail_zero h _

theorem mem_im_idem (hf : IsIdempotentElem f) : x ∈ im f ↔ f * x = x := by
  refine ⟨?_, fun h => mem_im.mpr ⟨_, h⟩⟩
  rw [mem_im]
  rintro ⟨a, rfl⟩
  exact tail hf _

instance : OrderTop (Cut R) where
  top := im 1
  le_top _ x _ := mem_im.mpr ⟨_, one_mul x⟩

instance : OrderBot (Cut R) where
  bot := im 0
  bot_le U := im_le.mpr U.zero_mem

@[simp] theorem im_one : im (1 : R) = ⊤ := rfl

@[simp] theorem im_zero : im (0 : R) = ⊥ := rfl
namespace Cut

@[simp] theorem mem_top (x : R) : x ∈ (⊤ : Cut R) := mem_im.mpr ⟨_, one_mul x⟩

@[simp] theorem mem_bot : x ∈ (⊥ : Cut R) ↔ x = 0 := by
  rw [← im_zero, mem_im]
  simp [eq_comm]

def map (f : R) (U : Cut R) : Cut R where
  carrier := (f * ·) '' (U : Set R)
  principal := by
    obtain ⟨g, rfl⟩ := U.exists_im
    use f * g
    change (f * ·) '' Set.range (g * ·) = _
    rw [← Set.range_comp]
    simp only [Function.comp_def, mul_assoc]

theorem mem_map : x ∈ map f U ↔ ∃ y ∈ U, f * y = x := Iff.rfl

theorem mem_map_of_mem (f : R) (h : x ∈ U) : f * x ∈ map f U :=
  mem_map.mpr ⟨x, h, rfl⟩

theorem map_mono (f : R) : Monotone (map f) := by
  intro U V h x hx
  obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
  exact mem_map_of_mem _ (h ha)

@[simp] theorem map_im (f g : R) : map f (im g) = im (f * g) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    obtain ⟨b, rfl⟩ := mem_im.mp ha
    rw [← mul_assoc]
    exact mul_mem_im _ _
  · exact im_le.mpr (mem_map_of_mem f (mem_im_self _))

def Fixed (U : Cut R) (p : R) : Prop := ∀ ⦃x⦄, x ∈ U → p * x = x

theorem fixed_im : (im g).Fixed f ↔ f * g = g := by
  refine ⟨fun h => h (mem_im_self _), ?_⟩
  intro h x hx
  obtain ⟨a, rfl⟩ := mem_im.mp hx
  exact tail h _

theorem Fixed.le (h : U.Fixed f) : U ≤ im f := fun _ hx => mem_im.mpr ⟨_, h hx⟩

structure Proj (U : Cut R) (p : R) : Prop where
  mem : p ∈ U
  fix : U.Fixed p

theorem Proj.idem (h : U.Proj f) : IsIdempotentElem f := h.fix h.mem

theorem Proj.im_eq (h : U.Proj f) : im f = U :=
  le_antisymm (im_le.mpr h.mem) h.fix.le

theorem Proj.test (h : U.Proj f) : x ∈ U ↔ f * x = x := by
  rw [← h.im_eq, mem_im_idem h.idem]

theorem proj_of_pinv (h : f * y * f = f) : (im f).Proj (f * y) :=
  ⟨mul_mem_im _ _, fixed_im.mpr h⟩

theorem mem_residual (h : f * g * y * (f * g) = f * g) :
    x ∈ im (g - g * y * f * g) ↔ x ∈ im g ∧ f * x = 0 := by
  constructor
  · intro hx
    obtain ⟨a, rfl⟩ := mem_im.mp hx
    refine ⟨mul_mem (sub_mem (mem_im_self _) ?_) _, ?_⟩
    · rw [mul_assoc, mul_assoc]
      exact mul_mem_im _ _
    · apply tail_zero
      rw [mul_sub, mul_assoc (g * y), ← mul_assoc f, ← mul_assoc f, h, sub_self]
  · rintro ⟨hx, he⟩
    obtain ⟨a, rfl⟩ := mem_im.mp hx
    exact mem_im.mpr ⟨a, by rw [sub_mul, mul_assoc, mul_assoc, he, mul_zero, sub_zero]⟩
end Cut
variable [Lab R] {s t : Set ℕ}
namespace Cut

theorem exists_proj (U : Cut R) : ∃ p, U.Proj p := by
  obtain ⟨f, rfl⟩ := U.exists_im
  obtain ⟨y, h⟩ := pinv f
  exact ⟨_, proj_of_pinv h⟩

def Local (U : Cut R) (s : Set ℕ) : Prop := ∃ f, On s f ∧ im f = U

end Cut
open Cut in
theorem Lab.On.im (hf : On s f) : (im f).Local s :=
  ⟨_, hf, rfl⟩

namespace Cut
theorem Local.mono (h : U.Local s) (hst : s ⊆ t) : U.Local t := by
  obtain ⟨_, hf, rfl⟩ := h; exact (hf.mono hst).im

theorem Local.map (h : U.Local s) (hf : On s f) : (map f U).Local s := by
  obtain ⟨_, hg, rfl⟩ := h; rw [map_im]; exact (hf.mul hg).im

theorem Local.proj (h : U.Local s) (hs : s.Nonempty) :
    ∃ p, On s p ∧ U.Proj p := by
  obtain ⟨_, hf, rfl⟩ := h
  obtain ⟨_, hy, he⟩ := hf.pinv hs
  exact ⟨_, hf.mul hy, proj_of_pinv he⟩

theorem local_top : (⊤ : Cut R).Local s := (Lab.on_one s).im

theorem local_bot : (⊥ : Cut R).Local s := (Lab.on_zero s).im

def impose (U : Cut R) (f : R) : Cut R where
  carrier := {x | x ∈ U ∧ f * x = 0}
  principal := by
    obtain ⟨g, rfl⟩ := U.exists_im
    obtain ⟨y, h⟩ := pinv (f * g)
    exact ⟨_, Set.ext fun _ => (mem_residual h).symm⟩

@[simp] theorem mem_impose : x ∈ U.impose f ↔ x ∈ U ∧ f * x = 0 := Iff.rfl

theorem residual_eq (h : f * g * y * (f * g) = f * g) :
    im (g - g * y * f * g) = (im g).impose f :=
  ext fun _ => mem_residual h

theorem Local.impose (hU : U.Local s) (hs : s.Nonempty) (hf : On s f) :
    (U.impose f).Local s := by
  obtain ⟨_, hg, rfl⟩ := hU
  obtain ⟨_, hy, he⟩ := (hf.mul hg).pinv hs
  rw [← residual_eq he]
  exact (hg.sub (((hg.mul hy).mul hf).mul hg)).im

instance : Min (Cut R) where
  min U V := {
    carrier := {x | x ∈ U ∧ x ∈ V}
    principal := by
      obtain ⟨p, hp⟩ := V.exists_proj
      have he : {x | x ∈ U ∧ x ∈ V} = (U.impose (1 - p)).carrier :=
        Set.ext fun x => and_congr Iff.rfl (hp.test.trans one_sub_zero.symm)
      rw [he]
      exact principal _
  }

instance : SemilatticeInf (Cut R) where
  inf := min
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ h k _ hx := ⟨h hx, k hx⟩

@[simp] theorem mem_inf : x ∈ U ⊓ V ↔ x ∈ U ∧ x ∈ V := Iff.rfl

theorem Proj.inf_eq (h : V.Proj f) (U : Cut R) : U ⊓ V = U.impose (1 - f) :=
  ext fun _ => and_congr Iff.rfl (h.test.trans one_sub_zero.symm)

theorem Local.inf (hU : U.Local s) (hV : V.Local s) (hs : s.Nonempty) :
    (U ⊓ V).Local s := by
  obtain ⟨_, hf, hp⟩ := hV.proj hs
  rw [hp.inf_eq]
  exact hU.impose hs ((Lab.on_one _).sub hf)

omit [Lab R] in
private theorem sum_gen (hp : U.Proj f) (hq : (map (1 - f) V).Proj g) :
    x ∈ im (f + g * (1 - f)) ↔ ∃ a ∈ U, ∃ b ∈ V, a + b = x := by
  constructor
  · intro hx
    obtain ⟨y, rfl⟩ := mem_im.mp hx
    rw [add_mul, mul_assoc]
    obtain ⟨b, hb, he⟩ := mem_map.mp (mul_mem hq.mem ((1 - f) * y))
    exact ⟨_, sub_mem (mul_mem hp.mem y) (mul_mem hp.mem b), b, hb, by
      rw [← he, sub_mul, one_mul]; abel⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    apply add_mem
    · exact mem_im.mpr ⟨a, by
        rw [add_mul, mul_assoc, one_sub_zero.mpr (hp.fix ha), mul_zero, hp.fix ha, add_zero]⟩
    · exact mem_im.mpr ⟨b, by
        rw [add_mul, mul_assoc, hq.fix (mem_map_of_mem _ hb),
          sub_mul, one_mul, add_sub_cancel]⟩

instance : Max (Cut R) where
  max U V := {
    carrier := {x | ∃ a ∈ U, ∃ b ∈ V, a + b = x}
    principal := by
      obtain ⟨p, hp⟩ := U.exists_proj
      obtain ⟨_, hq⟩ := (map (1 - p) V).exists_proj
      exact ⟨_, Set.ext fun _ => (sum_gen hp hq).symm⟩
  }

instance : Lattice (Cut R) where
  sup := max
  le_sup_left U V x hx := ⟨x, hx, 0, V.zero_mem, add_zero _⟩
  le_sup_right U V x hx := ⟨0, U.zero_mem, x, hx, zero_add _⟩
  sup_le _ _ _ h k _ := by
    rintro ⟨a, ha, b, hb, rfl⟩
    exact add_mem (h ha) (k hb)

theorem mem_sup : x ∈ U ⊔ V ↔ ∃ a ∈ U, ∃ b ∈ V, a + b = x := Iff.rfl

theorem Local.sup (hU : U.Local s) (hV : V.Local s) (hs : s.Nonempty) :
    (U ⊔ V).Local s := by
  obtain ⟨_, hf, hp⟩ := hU.proj hs
  have hc := (Lab.on_one s).sub hf
  obtain ⟨_, hg, hq⟩ := (hV.map hc).proj hs
  exact ⟨_, hf.add (hg.mul hc), ext fun _ => sum_gen hp hq⟩

theorem map_sup (f : R) (U V : Cut R) :
    map f (U ⊔ V) = map f U ⊔ map f V := by
  refine le_antisymm ?_ (sup_le (map_mono _ le_sup_left) (map_mono _ le_sup_right))
  intro x hx
  obtain ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩ := mem_map.mp hx
  exact mem_sup.mpr ⟨_, mem_map_of_mem f ha, _, mem_map_of_mem f hb, (mul_add ..).symm⟩
end Cut

def ker (f : R) : Cut R := (⊤ : Cut R).impose f

@[simp] theorem mem_ker : x ∈ ker f ↔ f * x = 0 := by simp [ker]

theorem Lab.On.ker (hf : On s f) (hs : s.Nonempty) : (ker f).Local s :=
  Cut.local_top.impose hs hf

theorem rk_mono (h : im f ≤ im g) : rk f ≤ rk g := by
  obtain ⟨x, rfl⟩ := mem_im.mp (im_le.mp h)
  exact Lab.mul_le_l _ _

def mass (U : Cut R) := rk U.exists_im.choose

theorem mass_nn (U : Cut R) : 0 ≤ mass U := Lab.rk_nn _

theorem mass_mono : Monotone (mass : Cut R → ℝ) := by
  intro U V h
  apply rk_mono
  rw [U.exists_im.choose_spec, V.exists_im.choose_spec]
  exact h

@[simp] theorem mass_im (f : R) : mass (im f) = rk f :=
  (rk_mono (im f).exists_im.choose_spec.le).antisymm
    (rk_mono (im f).exists_im.choose_spec.ge)

@[simp] theorem mass_top : mass (⊤ : Cut R) = 1 := by
  rw [← im_one, mass_im, Lab.rk_one]

@[simp] theorem mass_bot : mass (⊥ : Cut R) = 0 := by
  rw [← im_zero, mass_im, Lab.rk_zero]
namespace Cut

theorem inf_ker (U : Cut R) (f : R) : U ⊓ ker f = U.impose f := by apply Cut.ext; intro; simp

theorem mass_impose (U : Cut R) (f : R) :
    mass (U.impose f) + mass (map f U) = mass U := by
  obtain ⟨g, rfl⟩ := U.exists_im
  obtain ⟨y, h⟩ := pinv (f * g)
  rw [map_im, mass_im, mass_im]
  apply le_antisymm
  · obtain ⟨z, hz⟩ := ((im g).impose f).exists_im
    have ⟨hi, he⟩ := mem_impose.mp (im_le.mp hz.le)
    obtain ⟨x, rfl⟩ := mem_im.mp hi
    rw [← hz, mass_im, add_comm]
    exact Lab.ker_le g f x he
  · rw [← residual_eq h, mass_im, mul_assoc (g * y)]
    exact calc
      _ ≤ rk (g - g * y * (f * g)) + rk (g * y * (f * g)) := by
        simpa using Lab.rankSumLe (g - g * y * (f * g)) (g * y * (f * g))
      _ ≤ _ := add_le_add le_rfl (Lab.mul_le_r _ _)

theorem mass_map_le (U : Cut R) (f : R) : mass (map f U) ≤ mass U :=
  (le_add_of_nonneg_left (mass_nn _)).trans (U.mass_impose f).le
section
omit [Lab R]

@[simp] theorem map_top (f : R) : map f ⊤ = im f := by rw [← im_one, map_im, mul_one]

@[simp] theorem map_bot (f : R) : map f ⊥ = ⊥ := by rw [← im_zero, map_im, mul_zero]

theorem map_le_im (f : R) (U : Cut R) : map f U ≤ im f :=
  (map_mono f le_top).trans (map_top _).le

theorem map_eq_bot (h : ∀ x ∈ U, f * x = 0) : map f U = ⊥ := by
  refine le_bot_iff.mp ?_
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
  exact mem_bot.mpr (h y hy)

theorem map_map (g f : R) (U : Cut R) :
    map g (map f U) = map (g * f) U := by
  obtain ⟨_, rfl⟩ := U.exists_im
  rw [map_im, map_im, map_im, mul_assoc]
end

theorem mass_inf_sup (U V : Cut R) :
    mass (U ⊓ V) + mass (U ⊔ V) = mass U + mass V := by
  obtain ⟨p, hp⟩ := V.exists_proj
  have hz : map (1 - p) V = ⊥ :=
    map_eq_bot fun _ hx => one_sub_zero.mpr (hp.fix hx)
  have h := U.mass_impose (1 - p)
  have k := (U ⊔ V).mass_impose (1 - p)
  rw [← hp.inf_eq] at h
  rw [map_sup, hz, sup_bot_eq, ← hp.inf_eq, inf_eq_right.mpr le_sup_right] at k
  linarith only [h, k]

theorem mass_sup_le (U V : Cut R) : mass (U ⊔ V) ≤ mass U + mass V :=
  (le_add_of_nonneg_left (mass_nn _)).trans (mass_inf_sup ..).le

theorem Local.rk_map (hU : U.Local s) (hf : On t f) (hd : Disjoint t s) :
    mass (Cut.map f U) = rk f * mass U := by
  obtain ⟨_, hg, rfl⟩ := hU
  rw [map_im, mass_im, mass_im, hf.rk_mul hg hd]

theorem Local.preserved (hU : U.Local s) (hf : On t f) (hd : Disjoint t s) :
    Cut.map f U ≤ U := by
  obtain ⟨_, hg, rfl⟩ := hU
  rw [map_im, (hf.comm hg hd).eq]
  exact im_le.mpr (mul_mem_im ..)

theorem Local.inf_idem (hU : U.Local s) (hf : On t f)
    (hd : Disjoint t s) (he : IsIdempotentElem f) : U ⊓ im f = Cut.map f U := by
  refine le_antisymm ?_ (le_inf (hU.preserved hf hd) (map_le_im ..))
  intro x hx
  exact mem_map.mpr ⟨_, hx.1, (mem_im_idem he).mp hx.2⟩
variable {σ : Equiv.Perm ℕ}

theorem ren_mem_im : ren σ.symm x ∈ im f ↔ x ∈ im (ren σ f) := by
  rw [mem_im, mem_im]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨ren σ y, by rw [← map_mul, hy, Lab.ren_symm]⟩
  · rintro ⟨y, rfl⟩
    exact ⟨ren σ.symm y, by rw [map_mul, Lab.symm_ren]⟩

def move (σ : Equiv.Perm ℕ) (U : Cut R) : Cut R where
  carrier := {x | ren σ.symm x ∈ U}
  principal := by
    obtain ⟨_, rfl⟩ := U.exists_im
    exact ⟨_, Set.ext fun _ => ren_mem_im⟩

theorem mem_move : x ∈ move σ U ↔ ren σ.symm x ∈ U := Iff.rfl

@[simp] theorem move_im (σ : Equiv.Perm ℕ) (f : R) :
    move σ (im f) = im (ren σ f) := ext fun _ => ren_mem_im

@[simp] theorem mass_move (σ : Equiv.Perm ℕ) (U : Cut R) :
    mass (move σ U) = mass U := by
  obtain ⟨_, rfl⟩ := U.exists_im
  rw [move_im, mass_im, mass_im, Lab.rk_ren]

theorem move_mono (σ : Equiv.Perm ℕ) : Monotone (move σ (R := R)) :=
  fun _ _ h _ hx => mem_move.mpr (h (mem_move.mp hx))

theorem Local.fixed (h : U.Local s) (hs : Set.EqOn σ id s) :
    move σ U = U := by
  obtain ⟨_, hf, rfl⟩ := h
  rw [move_im, hf.fixed hs]

theorem move_map (σ : Equiv.Perm ℕ) (f : R) (U : Cut R) :
    move σ (map f U) = map (ren σ f) (move σ U) := by
  obtain ⟨_, rfl⟩ := U.exists_im
  rw [map_im, move_im, move_im, map_im, map_mul]
end Cut
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
end
end
end
