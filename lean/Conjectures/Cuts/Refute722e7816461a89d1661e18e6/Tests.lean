import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.TestsExt
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.C07PhaseV
import Conjectures.Bsd.ClosureRadcomJoinVocabW28Reserve.SpineFixed_01_Det
import Conjectures.Bsd.ClosureRadcomJoinVocabW28Reserve.C07JointV5

/- SPDX-License-Identifier: Apache-2.0
   Based on openai/math revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   RADCOM definitions from the frozen BSD spine and its verified dependencies. -/

noncomputable section
namespace Conjectures.Bsd.Front709.Cuts
open SeedC03 SeedC03.Sheet RadcomMegaC07C08 TowerUnified

variable {C : Sheet} {T : SeedEcTower.Tower}

theorem clipped {X M : C.Ob} {K : C.Cut} (V : C.Cut)
    (ne : X ≠ M) (hk : K ≤ M.full) :
    (V ⊔ K) ⊓ X.full = V ⊓ X.full := by
  refine le_antisymm ?_ (inf_le_inf le_sup_left le_rfl)
  intro x hx
  have hx' : x ∈ (V.sg ⊔ K.sg : AddSubgroup C.El) := hx.1
  have hxf : x ∈ C.fiber X := hx.2
  obtain ⟨a, ha, b, hb, hab⟩ := AddSubgroup.mem_sup.mp hx'
  have h : C.pr X a = x := by
    have eq := congrArg (C.pr X) hab
    rwa [map_add, C.pr_ne ne (show b ∈ C.fiber M from hk hb), add_zero,
      C.pr_self X hxf] at eq
  exact ⟨h ▸ C.adm_closed V.adm X a ha, hxf⟩

theorem clipped_kernel {X : C.Ob} (V : C.Cut) (f : C.Arr)
    (ne : X ≠ f.src) :
    (V ⊔ f.ker) ⊓ X.full = V ⊓ X.full :=
  clipped V ne (fun _ h => h.1)

theorem proj_of_clip [C.Coker] {X : C.Ob} {U V : C.Cut}
    (eq : U ⊓ X.full = V ⊓ X.full) : X.proj U = X.proj V := by
  unfold Ob.proj
  exact congrArg (fun a : Set.Iic X.full => Coker.proj X a.val a.property)
    (show (⟨U ⊓ X.full, (inf_le_right : U ⊓ X.full ≤ X.full)⟩ : Set.Iic X.full) =
        (⟨V ⊓ X.full, (inf_le_right : V ⊓ X.full ≤ X.full)⟩ : Set.Iic X.full)
      from Subtype.ext eq)

theorem quot_at [C.Coker] (F : Pen T C) (U V : SeedEcTower.HMat ℕ → C.Cut)
    (x : SeedEcTower.HMat ℕ)
    (e : U x ⊓ (F.obj x).full = V x ⊓ (F.obj x).full) :
    (PenExt.quot F U).obj x = (PenExt.quot F V).obj x :=
  congrArg Arr.tgt (proj_of_clip e)

theorem quot_map [C.Coker] (F : Pen T C) (U V : SeedEcTower.HMat ℕ → C.Cut)
    (x y : SeedEcTower.HMat ℕ) (a : T.A)
    (ex : U x ⊓ (F.obj x).full = V x ⊓ (F.obj x).full)
    (ey : U y ⊓ (F.obj y).full = V y ⊓ (F.obj y).full) :
    (PenExt.quot F U).map x y a = (PenExt.quot F V).map x y a := by
  let descend (p q : C.Arr) : C.Arr :=
    letI : Nonempty C.Arr := ⟨p.tgt.zero q.tgt⟩
    let g := Classical.epsilon fun g : C.Arr =>
      g.On p.tgt q.tgt ∧ g.comp p = q.comp (F.map x y a)
    letI := Classical.propDecidable (g.On p.tgt q.tgt)
    if g.On p.tgt q.tgt then g else p.tgt.zero q.tgt
  exact congrArg₂ descend (proj_of_clip ex) (proj_of_clip ey)

def selected [C.Tensor] (F G H : Pen T C) : Prop :=
  H.supp = F.supp ∪ G.supp ∧
  H.dom = Pen.hull (F.supp ∪ G.supp) (PenExt.boxDom F.dom G.dom) ∧
  (∀ u ∈ F.dom, ∀ v ∈ G.dom, H.obj (u + v) = F.obj u * G.obj v) ∧
  (∀ u ∈ F.dom, ∀ u' ∈ F.dom, ∀ v ∈ G.dom, ∀ v' ∈ G.dom,
    ∀ s ∈ T.H (u' - u), ∀ t ∈ T.H (v' - v),
      H.map (u + v) (u' + v') (s * t) = F.map u u' s * G.map v v' t)

theorem selected_quot [C.Coker] [C.Tensor] (F G H : Pen T C)
    (U V : SeedEcTower.HMat ℕ → C.Cut)
    (e : ∀ x ∈ F.dom, U x ⊓ (F.obj x).full = V x ⊓ (F.obj x).full)
    (h : selected (PenExt.quot F U) G H) : selected (PenExt.quot F V) G H := by
  refine ⟨h.1, h.2.1, ?_, ?_⟩
  · intro x hx y hy
    rw [← quot_at F U V x (e x hx)]
    exact h.2.2.1 x hx y hy
  · intro x hx y hy v hv z hz a ha b hb
    rw [← quot_map F U V x y a (e x hx) (e y hy)]
    exact h.2.2.2 x hx y hy v hv z hz a ha b hb

theorem product_quot [C.Coker] [C.Tensor] (F G : Pen T C)
    (U V : SeedEcTower.HMat ℕ → C.Cut)
    (e : ∀ x ∈ F.dom, U x ⊓ (F.obj x).full = V x ⊓ (F.obj x).full) :
    PenExt.prod (PenExt.quot F U) G = PenExt.prod (PenExt.quot F V) G := by
  letI : Nonempty (Pen T C) := ⟨F⟩
  have h : selected (PenExt.quot F U) G = selected (PenExt.quot F V) G := by
    funext H
    exact propext ⟨selected_quot F G H U V e, selected_quot F G H V U
      (fun x hx => (e x hx).symm)⟩
  exact congrArg (fun p : Pen T C → Prop => Classical.epsilon p) h

theorem gram_quot [C.Coker] [C.Tensor] (F : Pen T C) (Y : Tests T C)
    (ν : C.Ob → ℝ) (U V : SeedEcTower.HMat ℕ → C.Cut)
    (e : ∀ x ∈ F.dom, U x ⊓ (F.obj x).full = V x ⊓ (F.obj x).full)
    (A : SeedEcTower.HMat ℕ) :
    PenExt.gram (PenExt.quot F U) Y ν A = PenExt.gram (PenExt.quot F V) Y ν A := by
  have he : PenExt.extSys (PenExt.quot F U) Y ν =
      PenExt.extSys (PenExt.quot F V) Y ν := by
    funext S
    exact congrArg (fun H : Pen T C => PenExt.ep H ν) (product_quot F (Y S) U V e)
  change Eul.gram F.supp _ A = Eul.gram F.supp _ A
  rw [he]

end Conjectures.Bsd.Front709.Cuts
end

noncomputable section
namespace Conjectures.Bsd.Front709.RealGram

open SeedEcTower TowerUnified RadcomMegaC07C08 Eul Filter
open SeedC03 (Sheet)
open scoped Quaternion

theorem raw_entry (s : Finset ℕ) (P : PSys) (W : HMat ℕ)
    {i j : ℕ} (hi : i ∈ s) (hj : j ∈ s) :
    gramRaw s P W i j =
      (-(1 / 2 : ℝ)) • ∑ k : Fin 4,
        let e := gramEdge s (color i) (color j) k
        ((br i e.a * br j e.b) • P {e}) W • star (qBasisVec k) := by
  let L : QMat ℕ ℕ →+ ℍ := {
    toFun := fun M => M i j
    map_zero' := rfl
    map_add' := fun _ _ => rfl }
  change L (gramRaw s P W) = _
  unfold gramRaw
  rw [map_sum, Finset.sum_eq_single_of_mem i hi]
  · rw [map_sum, Finset.sum_eq_single_of_mem j hj]
    · change QMat.single i j _ i j = _
      rw [QMat.single_apply, if_pos ⟨rfl, rfl⟩]
    · intro b _ hb
      change QMat.single i b _ i j = 0
      rw [QMat.single_apply, if_neg (fun h => hb h.2.symm)]
  · intro a _ ha
    rw [map_sum]
    refine Finset.sum_eq_zero fun b _ => ?_
    change QMat.single a b _ i j = 0
    rw [QMat.single_apply, if_neg (fun h => ha h.1.symm)]

theorem zero_component (f : Fin 4 → ℝ) :
    (∑ k : Fin 4, f k • star (qBasisVec k)).re = f 0 := by
  simp [Fin.sum_univ_succ, qBasisVec, Quaternion.re_smul]

abbrev edge (s : Finset ℕ) := gramEdge s .E .E 0

def read (s : Finset ℕ) (i j : ℕ) (A : HMat ℕ) (p : Eul.Poly (HMat ℕ)) : ℝ :=
  let e := edge s
  (2 : ℝ)⁻¹ *
    (-(1 / 2 : ℝ) * ((br i e.a * br j e.b) • p) A +
     -(1 / 2 : ℝ) * ((br j e.a * br i e.b) • p) A)

theorem raw_re {s : Finset ℕ} {i j : ℕ} (hi : i ∈ s) (hj : j ∈ s)
    (ci : color i = .E) (cj : color j = .E) (P : PSys) (A : HMat ℕ) :
    (gramRaw s P A i j).re =
      -(1 / 2 : ℝ) * ((br i (edge s).a * br j (edge s).b) • P {edge s}) A := by
  rw [raw_entry s P A hi hj, ci, cj, Quaternion.re_smul, smul_eq_mul]
  exact congrArg (fun x : ℝ => -(1 / 2 : ℝ) * x)
    (zero_component (fun k =>
      let e := gramEdge s .E .E k
      ((br i e.a * br j e.b) • P {e}) A))

theorem gram_re {s : Finset ℕ} {i j : ℕ} (hi : i ∈ s) (hj : j ∈ s)
    (ci : color i = .E) (cj : color j = .E) (P : PSys) (A : HMat ℕ) :
    (gram s P A i j).re = read s i j A (P {edge s}) := by
  change ((gramRaw s P A).herm.mat i j).re = _
  rw [HMat.mat_herm, QMat.smul_apply, QMat.add_apply, QMat.adj_apply,
    Quaternion.re_smul, smul_eq_mul, Quaternion.re_add, Quaternion.re_star,
    raw_re hi hj ci cj, raw_re hj hi cj ci]
  rfl

theorem eventually_true {α : Type*} (f : ℕ → α) (inj : Function.Injective f)
    (p : ℕ → Prop) (h : ∀ m n, ¬ p m → ¬ p n → f m = f n) :
    ∀ᶠ n in atTop, p n := by
  by_cases all : ∀ n, p n
  · exact Eventually.of_forall all
  obtain ⟨m, hm⟩ := not_forall.mp all
  filter_upwards [eventually_gt_atTop m] with n hn
  by_contra hno
  exact hn.ne (inj (h m n hm hno))

variable {C : Sheet} {T : Tower} [C.Tensor]

def fits (ν : C.Ob → ℝ) (H : Pen T C) : Prop :=
  ∃ p : Eul.Poly (HMat ℕ), p.Shell H.supp ∧ Set.EqOn p (fun w => ν (H.obj w)) H.dom

def sample (F G : Pen T C) (ν : C.Ob → ℝ) := PenExt.ep (PenExt.prod F G) ν

theorem true_product (F : ℕ → Pen T C) (G : Pen T C) (ν : C.Ob → ℝ)
    (inj : Function.Injective (fun n => sample (F n) G ν)) :
    ∀ᶠ n in atTop,
      let H := PenExt.prod (F n) G
      let p := sample (F n) G ν
      Cuts.selected (F n) G H ∧ p.Shell H.supp ∧ Set.EqOn p (fun w => ν (H.obj w)) H.dom := by
  letI : Nonempty (Pen T C) := ⟨G⟩
  have hp : ∀ᶠ n in atTop, ∃ H, Cuts.selected (F n) G H := by
    refine eventually_true _ inj _ ?_
    intro m n hm hn
    have eq : Cuts.selected (F m) G = Cuts.selected (F n) G := by
      funext H
      exact propext ⟨fun h => (hm ⟨H, h⟩).elim, fun h => (hn ⟨H, h⟩).elim⟩
    exact congrArg (fun p : Pen T C → Prop => PenExt.ep (Classical.epsilon p) ν) eq
  have hf : ∀ᶠ n in atTop, fits ν (PenExt.prod (F n) G) := by
    refine eventually_true _ inj _ ?_
    intro m n hm hn
    let test (r : ℕ) (p : Eul.Poly (HMat ℕ)) :=
      let H := PenExt.prod (F r) G
      p.Shell H.supp ∧ Set.EqOn p (fun w => ν (H.obj w)) H.dom
    have eq : test m = test n := by
      funext p
      exact propext ⟨fun h => (hm ⟨p, h⟩).elim, fun h => (hn ⟨p, h⟩).elim⟩
    exact congrArg (fun p : Eul.Poly (HMat ℕ) → Prop => Classical.epsilon p) eq
  filter_upwards [hp, hf] with n hn hfit
  exact ⟨Classical.epsilon_spec hn, Classical.epsilon_spec hfit⟩

end Conjectures.Bsd.Front709.RealGram
end

/- SPDX-License-Identifier: Apache-2.0
   The lift into the commutative subalgebra follows the construction of
   Conjectures.Bsd.ClosureExportRadcomMegaC07C08.TestsExt (C06/EPoly/DiffOp,
   openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2). -/

namespace Conjectures.Bsd.Front709.Diff

open Conjectures.Bsd.SeedEcTower (HMat)
open Conjectures.Bsd.RadcomMegaC07C08
open Conjectures.Bsd.RadcomMegaC07C08.Eul
open Polynomial

open scoped IsMulCommutative in
theorem d_smul (x : HMat ℕ) (p : Eul.Poly (HMat ℕ)) :
    d x • p = Poly.directional x p := by
  -- Reprove the exact existential used to define the module action.
  -- Proof irrelevance then identifies the two applications of Exists.choose.
  have h : ∃ g : DiffOp (HMat ℕ) →ₐ[ℝ] Module.End ℝ (Eul.Poly (HMat ℕ)),
      ∀ v, g (d v) = Poly.directional v := by
    let f : HMat ℕ →ₗ[ℝ] Module.End ℝ (Eul.Poly (HMat ℕ)) :=
      { toFun := Poly.directional
        map_add' := Poly.directional_add
        map_smul' := fun r v => Poly.directional_smul v r }
    let S := Algebra.adjoin ℝ (Set.range f)
    have : IsMulCommutative S := by
      apply Algebra.isMulCommutative_adjoin
      rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩ _
      exact Poly.directional_commute v w
    let F : HMat ℕ →ₗ[ℝ] S :=
      f.codRestrict S.toSubmodule fun v => Algebra.subset_adjoin ⟨v, rfl⟩
    refine ⟨S.val.comp (DiffOp.lift (R := ↥S) F), fun v => ?_⟩
    rw [AlgHom.comp_apply, DiffOp.lift_d]
    rfl
  change h.choose (d x) p = Poly.directional x p
  rw [h.choose_spec x]

theorem d_smul_apply (x : HMat ℕ) (p : Eul.Poly (HMat ℕ)) (u : HMat ℕ) :
    (d x • p) u = Poly.directional x p u := by
  rw [d_smul]

theorem derivative_line (u x : HMat ℕ) (p : Eul.Poly (HMat ℕ)) :
    derivative (Poly.line u x p) = Poly.line u x (d x • p) := by
  rw [d_smul]
  induction p using Eul.Poly.induction with
  | algebraMap r => rw [Poly.line_const, derivative_C, Poly.directional_const, map_zero]
  | lin L =>
    rw [Poly.line_lin, derivative_add, derivative_C, zero_add, derivative_mul,
      derivative_X, one_mul, derivative_C, mul_zero, add_zero, Poly.directional_lin,
      Poly.line_const]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul p q hp hq => simp only [map_mul, derivative_mul, Poly.directional_mul, map_add, hp, hq]

variable {p : Eul.Poly (HMat ℕ)} {x y : HMat ℕ}

theorem along_apply (hx : p.Along x) (u : HMat ℕ) (t : ℝ) :
    p (u + t • x) = p u + t * (d x • p) u := by
  have h : derivative (derivative (Poly.line u x p)) = 0 := by
    rw [derivative_line, derivative_line, ← mul_smul, ← pow_two,
      show d x ^ 2 • p = 0 from hx, map_zero]
  rw [derivative_eq_zero, natDegree_derivative, Nat.sub_eq_zero_iff_le] at h
  rw [← Poly.eval_line, eq_X_add_C_of_natDegree_le_one h, eval_add, eval_mul,
    eval_C, eval_X, eval_C, Poly.coeff_zero_line, d_smul_apply, Poly.directional_apply,
    mul_comm, add_comm]

theorem d_smul_eq_sub (hx : p.Along x) (u : HMat ℕ) :
    (d x • p) u = p (u + x) - p u := by
  apply eq_sub_iff_add_eq'.mpr
  simpa only [one_smul, one_mul] using (along_apply hx u 1).symm

theorem along_smul (hx : p.Along x) (A : DiffOp (HMat ℕ)) : (A • p).Along x := by
  unfold Poly.Along at hx ⊢
  rw [← mul_smul, mul_comm, mul_smul, hx, smul_zero]

theorem four_point (hx : p.Along x) (hy : p.Along y) (u : HMat ℕ) :
    ((d x * d y) • p) u = p (u + x + y) - p (u + x) - p (u + y) + p u := by
  rw [mul_smul, d_smul_eq_sub (along_smul hx (d y)) u,
    d_smul_eq_sub hy (u + x), d_smul_eq_sub hy u]
  ring

end Conjectures.Bsd.Front709.Diff

noncomputable section
namespace Conjectures.Bsd.Front709.Geometry
open SeedEcTower RadcomMegaC07C08
open scoped Quaternion

theorem unit_quad (A : HMat ℕ) (i : ℕ) :
    A.quad (QMat.unitCol i) = A.diagonal i := by
  rw [HMat.quad, QMat.tr_fintype, Fintype.sum_unique,
    QMat.mul_apply, finsum_eq_single _ i]
  · rw [QMat.unitCol, QMat.single_apply, if_pos ⟨rfl,rfl⟩, mul_one,
      QMat.mul_apply, finsum_eq_single _ i]
    · rw [QMat.adj_apply, QMat.single_apply, if_pos ⟨rfl,rfl⟩, star_one, one_mul]
      rfl
    · intro k hk
      rw [QMat.adj_apply, QMat.single_apply, if_neg (fun h => hk h.1), star_zero, zero_mul]
  · intro k hk
    rw [QMat.unitCol, QMat.single_apply, if_neg (fun h => hk h.1), mul_zero]

theorem diagonal_pos {A : HMat ℕ} {s : Finset ℕ} {i : ℕ}
    (h : A.PosDefOn s) (hi : i ∈ s) : 0 < A.diagonal i := by
  rw [← unit_quad]
  refine h ?_ ?_
  · intro k l hkl
    by_contra hk
    have hn : k ≠ i := fun e => hk (e.symm ▸ hi)
    exact hkl (by simp [QMat.unitCol, QMat.single_apply, hn])
  · intro he
    have hn := congrArg (fun x : QCol ℕ => x i ()) he
    simp [QMat.unitCol, QMat.single_apply] at hn

theorem tail_pd {Λ : Type*} (m : Cones.Pairing Λ) (e : Cones.Event) (B : SeedC04.Box)
    (s : Finset ℕ) (D : HMat ℕ) (h : D ∈ e.tail s B m) : D ∈ PenExt.pdDom s := by
  obtain ⟨hw, A, ha, le⟩ := h
  exact ⟨hw, fun x hx hn => lt_of_lt_of_le (ha.1.2.1 hx hn) (HMat.quad_le le x)⟩

theorem width_whole {D : HMat ℕ} {j : ℕ} (h : D.Width {j}) : WidthBlocks.Whole D := by
  intro s t A B ha pa hb pb dis e
  have suba : s ⊆ ({j} : Finset ℕ) := by
    intro i hi
    have hz : B i i = 0 := by
      by_contra hn
      exact Finset.disjoint_left.mp dis hi (hb.on.1 hn)
    apply h.on.1 (j := i)
    change D i i ≠ 0
    rw [← e]
    change A i i + B i i ≠ 0
    rw [hz, add_zero]
    intro eq
    have pos := diagonal_pos pa hi
    simp [HMat.diagonal, eq] at pos
  have subb : t ⊆ ({j} : Finset ℕ) := by
    intro i hi
    have hz : A i i = 0 := by
      by_contra hn
      exact Finset.disjoint_left.mp dis (ha.on.1 hn) hi
    apply h.on.1 (j := i)
    change D i i ≠ 0
    rw [← e]
    change A i i + B i i ≠ 0
    rw [hz, zero_add]
    intro eq
    have pos := diagonal_pos pb hi
    simp [HMat.diagonal, eq] at pos
  by_cases hs : s = ∅
  · exact .inl hs
  right
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hs
  obtain rfl := Finset.mem_singleton.mp (suba hi)
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro k hk
  exact Finset.disjoint_left.mp dis hi ((Finset.mem_singleton.mp (subb hk)) ▸ hk)

theorem single_quad {j : ℕ} (x : QCol ℕ) (hx : x.Rows {j}) :
    (HMat.diagId {j}).quad x = Quaternion.normSq (x j ()) := by
  have e : (HMat.diagId {j}).mat * x = x := by
    apply QMat.ext
    intro i k
    rw [HMat.mat_diagId, QMat.mul_apply_of_rows _ hx, Finset.sum_singleton]
    by_cases hi : i = j
    · subst i
      simp [QMat.diagId_apply]
    · simp [QMat.diagId_apply, hi, hx.eq_zero (by simpa using hi : i ∉ ({j} : Finset ℕ))]
  rw [HMat.quad, QMat.mul_assoc, e, QMat.tr_fintype, Fintype.sum_unique,
    QMat.mul_apply_of_rows _ hx, Finset.sum_singleton, QMat.adj_apply,
    Quaternion.star_mul_self, Quaternion.re_coe]

theorem axis_dp {D : HMat ℕ} {s : Finset ℕ} {j : ℕ} (hc : color j = .E)
    (hd : D ∈ PenExt.pdDom s) (hj : j ∈ s) :
    hmatDP (diagOn {j} D.diagonal) {j} := by
  have rat : ∃ q : ℚ, (q : ℝ) = D.diagonal j := by
    have h := hd.1.allowed.mem j j
    rw [hc, Color.coeff_E] at h
    obtain ⟨q, hq⟩ := mem_qRat.mp h
    refine ⟨q, ?_⟩
    rw [HMat.diagonal, ← hq, ← Quaternion.coe_ratCast, Quaternion.re_coe]
  have pos := diagonal_pos hd.2 hj
  rw [diagOn, Finset.sum_singleton]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨q, hq⟩ := rat
    rw [← hq, Rat.cast_smul_eq_qsmul]
    exact HMat.Graded.rat_smul (HMat.Graded.diagId _) _
  · constructor
    · intro i k hik
      by_contra hi
      exact hik (by simp [QMat.diagId_apply, hi])
    · intro i k hik
      by_contra hk
      have hk' : k ≠ j := by simpa using hk
      by_cases hi : i = j
      · subst i
        exact hik (by simp [QMat.diagId_apply, hk'.symm])
      · exact hik (by simp [QMat.diagId_apply, hi])
  · intro x hx hn
    rw [HMat.smul_quad, single_quad x hx]
    refine mul_pos pos (lt_of_le_of_ne Quaternion.normSq_nonneg
      (Quaternion.normSq_ne_zero.mpr ?_).symm)
    intro he
    apply hn
    apply QMat.ext
    intro i k
    cases k
    by_cases h : i = j
    · subst i
      exact he
    exact hx.eq_zero (Finset.notMem_singleton.mpr h) ()
  · intro i k h
    simp [QMat.diagId_apply, h]

end Conjectures.Bsd.Front709.Geometry
end

noncomputable section

namespace Conjectures.Bsd.Front709.Integral

open MeasureTheory Filter Set
open scoped Quaternion Topology
open SeedC04 (Box)
open SeedC07 (QGroup Z kappa kappa_fromProd)
open SeedC08 (Intensity Profile)
open RadcomMegaC07C08

/-! Parameters shared by the two calibrations. -/

def e : ℝ := 1 / 8
def L : ℝ := Real.exp (1 / 2)
def h : ℝ := e / (4 * L)

theorem e_pos : 0 < e := by norm_num [e]
theorem e_lt_half : e < 1 / 2 := by norm_num [e]
theorem L_pos : 0 < L := Real.exp_pos _
theorem one_le_L : 1 ≤ L := by
  simpa only [L, Real.exp_zero] using Real.exp_le_exp.mpr (show (0 : ℝ) ≤ 1 / 2 by norm_num)

theorem h_pos : 0 < h := div_pos e_pos (mul_pos (by norm_num) L_pos)

def B : Box := ⟨⟨0, 1 / 2, by norm_num, by norm_num⟩, h, h_pos.le⟩

theorem B_h : B.h = h := rfl
theorem B_lo : B.band.lo = 0 := rfl
theorem B_hi : B.band.hi = 1 / 2 := rfl
theorem B_nuHi : B.band.nuHi = L := rfl
theorem B_nuLo : B.band.nuLo = 1 := Real.exp_zero
theorem B_mass_pos : 0 < B.mass := B.mass_pos.mpr h_pos
theorem B_slope : B.band.nuHi ≤ L := le_rfl
theorem B_slope_two : B.band.nuHi ≤ 2 * L := by rw [B_nuHi]; linarith [L_pos]

theorem four_L_h : 4 * L * h = e :=
  mul_div_cancel₀ e (mul_pos (by norm_num : (0 : ℝ) < 4) L_pos).ne'

theorem two_L_h : 2 * L * h = e / 2 := by rw [← four_L_h]; ring
theorem L_h : L * h = e / 4 := by rw [← four_L_h]; ring

theorem surplus_pos {l u : ℝ} (hl : l ≤ 2 * L) (hu : 0 ≤ u) (hh : u ≤ h) :
    0 < e - l * u := by
  have hle := mul_le_mul hl hh hu (mul_pos (by norm_num : (0 : ℝ) < 2) L_pos).le
  rw [two_L_h] at hle
  linarith [e_pos]

/-! The masks are nested open strips with a fixed open phase sector. -/

def τ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)

theorem τ_pos (n : ℕ) : 0 < τ n := by unfold τ; positivity

theorem τ_strictAnti : StrictAnti τ := by
  intro i j hij
  have hij' : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
  unfold τ
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

theorem τ_zero : τ 0 = 1 / 2 := by norm_num [τ]

theorem τ_le_half (n : ℕ) : τ n ≤ 1 / 2 :=
  (τ_strictAnti.antitone (Nat.zero_le n)).trans_eq τ_zero

theorem tendsto_τ : Tendsto τ atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => 1 / (↑(n + 2) : ℝ)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 2).2 tendsto_one_div_atTop_nhds_zero_nat
  unfold τ
  simpa only [Nat.cast_add, Nat.cast_ofNat] using ht

def sector (G : QGroup) : Set G := {g | (1 : ℝ) / 2 < (g : ℍ).re}

def slab (G : QGroup) (a b : ℝ) : Set (Z G) :=
  (Z.t ⁻¹' Ioo a b) ∩ (Z.g ⁻¹' sector G)

def m (G : QGroup) (n : ℕ) : Set (Z G) := slab G 0 (τ n)

variable {G : QGroup}

theorem mem_m {z : Z G} {n : ℕ} :
    z ∈ m G n ↔ 0 < z.t ∧ z.t < 1 / ((n : ℝ) + 2) ∧ (1 : ℝ) / 2 < (z.g : ℍ).re :=
  and_assoc

theorem sector_open (G : QGroup) : IsOpen (sector G) := by
  have hc : Continuous (fun g : G => (g : ℍ).re) :=
    Quaternion.continuous_re.comp continuous_subtype_val
  exact isOpen_lt continuous_const hc

theorem slab_open (G : QGroup) (a b : ℝ) : IsOpen (slab G a b) :=
  (isOpen_Ioo.preimage Z.continuous_t).inter ((sector_open G).preimage Z.continuous_g)

theorem m_open (G : QGroup) (n : ℕ) : IsOpen (m G n) := slab_open _ _ _

theorem m_measurable (G : QGroup) (n : ℕ) : MeasurableSet (m G n) :=
  (m_open G n).measurableSet

theorem m_antitone (G : QGroup) : Antitone (m G) := by
  intro i j hij z hz
  exact ⟨⟨hz.1.1, hz.1.2.trans_le (τ_strictAnti.antitone hij)⟩, hz.2⟩

theorem m_subset_strip (G : QGroup) (n : ℕ) : m G n ⊆ B.strip := by
  intro z hz
  exact ⟨hz.1.1, hz.1.2.trans_le (τ_le_half n)⟩

theorem hypo_eq (G : QGroup) (n : ℕ) :
    (B.profile.piece (m G n)).hypo = m G n ×ˢ Ico 0 h := by
  ext x
  rw [Profile.mem_hypo, Profile.piece_apply _ (m_measurable G n), mem_prod, mem_Ico]
  by_cases hz : x.1 ∈ m G n
  · rw [indicator_of_mem hz, B.profile_of_mem (m_subset_strip G n hz), B_h]
    exact (and_iff_right hz).symm
  · rw [indicator_of_notMem hz]
    exact iff_of_false (fun hu => hu.1.not_gt hu.2) (fun hu => hz hu.1)

theorem slab_preimage (G : QGroup) (a b : ℝ) :
    (Z.equivProd (G := G)).symm ⁻¹' slab G a b = Ioo a b ×ˢ sector G := rfl

theorem sector_pos (G : QGroup) : 0 < QGroup.haar G (sector G) := by
  apply (sector_open G).measure_pos (QGroup.haar G)
  refine ⟨1, ?_⟩
  change (1 : ℝ) / 2 < (1 : ℍ).re
  norm_num

theorem slab_pos (G : QGroup) {a b : ℝ} (hab : a < b) : 0 < kappa G (slab G a b) := by
  rw [← (kappa_fromProd G).measure_preimage
    (slab_open G a b).measurableSet.nullMeasurableSet, slab_preimage, Measure.prod_prod]
  exact ENNReal.mul_pos
    (isOpen_Ioo.measure_pos (volume : Measure ℝ) (nonempty_Ioo.mpr hab)).ne'
    (sector_pos G).ne'

theorem window_pos (G : QGroup) {a b : ℝ} (hab : a < b) :
    0 < (Intensity.haar G).μ (slab G a b ×ˢ Ioo 0 h) := by
  have hi : Ioo (0 : ℝ) h ⊆ Ici 0 := fun _ hx => hx.1.le
  rw [Intensity.μ_haar, Measure.prod_prod, Measure.restrict_apply measurableSet_Ioo,
    inter_eq_left.mpr hi]
  exact ENNReal.mul_pos (slab_pos G hab).ne'
    (isOpen_Ioo.measure_pos (volume : Measure ℝ) (nonempty_Ioo.mpr h_pos)).ne'

/-! This is exactly the mass appearing in PhaseRF.Base.len_proj. -/

theorem kappa_m (G : QGroup) (n : ℕ) :
    (kappa G).real (m G n) = τ n * (QGroup.haar G).real (sector G) := by
  rw [← (kappa_fromProd G).measureReal_preimage (m_measurable G n).nullMeasurableSet,
    m, slab_preimage, measureReal_prod_prod, Real.volume_real_Ioo_of_le (τ_pos n).le,
    sub_zero]

theorem tendsto_kappa_m (G : QGroup) :
    Tendsto (fun n => (kappa G).real (m G n)) atTop (𝓝 0) := by
  simp only [kappa_m]
  simpa only [zero_mul] using tendsto_τ.mul_const ((QGroup.haar G).real (sector G))

theorem mass_eq (G : QGroup) (n : ℕ) :
    (Intensity.haar G).m (B.profile.piece (m G n)) =
      τ n * (QGroup.haar G).real (sector G) * h := by
  have hi : Ico (0 : ℝ) h ⊆ Ici 0 := fun _ hx => hx.1
  rw [Intensity.m, hypo_eq, Intensity.μ_haar, measureReal_prod_prod, kappa_m,
    measureReal_restrict_apply measurableSet_Ico, inter_eq_left.mpr hi,
    Real.volume_real_Ico_of_le h_pos.le, sub_zero]

theorem tendsto_mass (G : QGroup) :
    Tendsto (fun n => (Intensity.haar G).m (B.profile.piece (m G n))) atTop (𝓝 0) := by
  simp only [mass_eq]
  simpa only [zero_mul] using
    (tendsto_τ.mul_const ((QGroup.haar G).real (sector G))).mul_const h

/-! Bare integral in the order of arguments used by cal_gram, with no diagonal factor. -/

def raw (G : QGroup) (l : ℝ) (n : ℕ) : ℍ :=
  ∫ x in (B.profile.piece (m G n)).hypo,
    Trials.D e l (x.1.t, x.2) • (Real.exp (x.1.t / 2) • (x.1.g : ℍ)) ∂(Intensity.haar G).μ

private def reCL : ℍ →L[ℝ] ℝ :=
  ⟨(show ℍ →ₗ[ℝ] ℝ from QuaternionAlgebra.reₗ _ _ _), Quaternion.continuous_re⟩

private def obs (l : ℝ) (x : Z G × ℝ) : ℍ :=
  Trials.D e l (x.1.t, x.2) • (Real.exp (x.1.t / 2) • (x.1.g : ℍ))

private def f (l : ℝ) (x : Z G × ℝ) : ℝ := (obs l x).re

private def S (G : QGroup) (n : ℕ) : Set (Z G × ℝ) := (B.profile.piece (m G n)).hypo

private theorem S_meas (G : QGroup) (n : ℕ) : MeasurableSet (S G n) :=
  (B.profile.piece (m G n)).measurableSet_hypo

private theorem S_mem {n : ℕ} {x : Z G × ℝ} :
    x ∈ S G n ↔ x.1 ∈ m G n ∧ x.2 ∈ Ico 0 h := by
  rw [S, hypo_eq, mem_prod]

private theorem S_anti (G : QGroup) : Antitone (S G) := by
  intro i j hij x hx
  obtain ⟨hm, hu⟩ := S_mem.mp hx
  exact S_mem.mpr ⟨m_antitone G hij hm, hu⟩

private theorem obs_integrable (G : QGroup) (l : ℝ) (n : ℕ) :
    IntegrableOn (obs l) (S G n) (Intensity.haar G).μ := by
  have ht : Continuous (fun x : Z G × ℝ => x.1.t) := Z.continuous_t.comp continuous_fst
  have hg : Continuous (fun x : Z G × ℝ => (x.1.g : ℍ)) :=
    continuous_subtype_val.comp (Z.continuous_g.comp continuous_fst)
  have hd : Continuous (fun x : Z G × ℝ => Trials.D e l (x.1.t, x.2)) := by
    change Continuous (fun x : Z G × ℝ => max (e - l * x.2) 0 / Real.exp x.1.t)
    exact ((continuous_const.sub (continuous_const.mul continuous_snd)).max continuous_const).div
      ht.rexp (fun _ => Real.exp_ne_zero _)
  have hc : Continuous (obs (G := G) l) := hd.smul ((ht.div_const 2).rexp.smul hg)
  exact (hc.continuousOn.integrableOn_compact
    (B.profile.piece (m G n)).isCompact_closure_hypo).mono_set subset_closure

private theorem f_integrable (G : QGroup) (l : ℝ) (n : ℕ) :
    IntegrableOn (f l) (S G n) (Intensity.haar G).μ :=
  reCL.integrable_comp (obs_integrable G l n)

private theorem re_raw (G : QGroup) (l : ℝ) (n : ℕ) :
    (raw G l n).re = ∫ x in S G n, f l x ∂(Intensity.haar G).μ :=
  (reCL.integral_comp_comm (obs_integrable G l n)).symm

private theorem f_eq (l : ℝ) (x : Z G × ℝ) :
    f l x = (max (e - l * x.2) 0 / Real.exp x.1.t) *
      (Real.exp (x.1.t / 2) * (x.1.g : ℍ).re) := by
  simp only [f, obs, Trials.D, Quaternion.re_smul, smul_eq_mul]

private theorem phase_pos {n : ℕ} {x : Z G × ℝ} (hx : x ∈ S G n) :
    0 < Real.exp (x.1.t / 2) * (x.1.g : ℍ).re :=
  mul_pos (Real.exp_pos _) (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) (S_mem.mp hx).1.2)

private theorem f_pos {n : ℕ} {x : Z G × ℝ} (hx : x ∈ S G n) : 0 < f L x := by
  have hu := (S_mem.mp hx).2
  have hp := surplus_pos (show L ≤ 2 * L by linarith [L_pos]) hu.1 hu.2.le
  rw [f_eq, max_eq_left hp.le]
  exact mul_pos (div_pos hp (Real.exp_pos _)) (phase_pos hx)

/-- The difference has the sign of the age, which is allowed to be zero. -/
private theorem slope_sub {n : ℕ} {x : Z G × ℝ} (hx : x ∈ S G n) :
    f L x - f (2 * L) x =
      (L * x.2 / Real.exp x.1.t) * (Real.exp (x.1.t / 2) * (x.1.g : ℍ).re) := by
  have hu := (S_mem.mp hx).2
  have hp := surplus_pos (show L ≤ 2 * L by linarith [L_pos]) hu.1 hu.2.le
  have hq := surplus_pos (le_refl (2 * L)) hu.1 hu.2.le
  rw [f_eq, f_eq, max_eq_left hp.le, max_eq_left hq.le, ← sub_mul, ← sub_div]
  ring

private theorem positive_of_window {a b : ℝ} {s : Set (Z G × ℝ)} {F : Z G × ℝ → ℝ}
    (hab : a < b) (hs : MeasurableSet s) (hi : IntegrableOn F s (Intensity.haar G).μ)
    (hn : ∀ x ∈ s, 0 ≤ F x)
    (hw : ∀ x ∈ slab G a b ×ˢ Ioo 0 h, x ∈ s ∧ 0 < F x) :
    0 < ∫ x in s, F x ∂(Intensity.haar G).μ := by
  have hn' : 0 ≤ᵐ[(Intensity.haar G).μ.restrict s] F := by
    filter_upwards [ae_restrict_mem (μ := (Intensity.haar G).μ) hs] with x hx
    exact hn x hx
  apply (setIntegral_pos_iff_support_of_nonneg_ae hn' hi).mpr
  apply (window_pos G hab).trans_le
  apply measure_mono
  intro x hx
  exact ⟨(hw x hx).2.ne', (hw x hx).1⟩

private theorem window_mem {n : ℕ} {x : Z G × ℝ}
    (hx : x ∈ slab G 0 (τ n) ×ˢ Ioo 0 h) : x ∈ S G n :=
  S_mem.mpr ⟨hx.1, hx.2.1.le, hx.2.2⟩

theorem raw_re_pos (G : QGroup) (n : ℕ) : 0 < (raw G L n).re := by
  rw [re_raw]
  exact positive_of_window (τ_pos n) (S_meas G n) (f_integrable G L n)
    (fun _ hx => (f_pos hx).le) (fun _ hx => ⟨window_mem hx, f_pos (window_mem hx)⟩)

/-- For i < j the open time gap (τ j, τ i) lies entirely in the larger mask only. -/
theorem raw_re_strictAnti (G : QGroup) : StrictAnti (fun n => (raw G L n).re) := by
  intro i j hij
  change (raw G L j).re < (raw G L i).re
  rw [re_raw, re_raw, ← sub_pos,
    ← setIntegral_sdiff (S_meas G j) (f_integrable G L i) (S_anti G hij.le)]
  refine positive_of_window (τ_strictAnti hij) ((S_meas G i).diff (S_meas G j))
    ((f_integrable G L i).mono_set sdiff_subset) (fun _ hx => (f_pos hx.1).le) ?_
  intro x hx
  have hxi : x ∈ S G i := S_mem.mpr
    ⟨⟨⟨(τ_pos j).trans hx.1.1.1, hx.1.1.2⟩, hx.1.2⟩, hx.2.1.le, hx.2.2⟩
  have hxj : x ∉ S G j := fun hj => hx.1.1.1.not_gt (S_mem.mp hj).1.1.2
  exact ⟨⟨hxi, hxj⟩, f_pos hxi⟩

theorem raw_re_injective (G : QGroup) : Function.Injective (fun n => (raw G L n).re) :=
  (raw_re_strictAnti G).injective

theorem raw_re_two_mul_lt (G : QGroup) (n : ℕ) : (raw G (2 * L) n).re < (raw G L n).re := by
  have hi := f_integrable G L n
  have hj := f_integrable G (2 * L) n
  rw [re_raw, re_raw, ← sub_pos, ← integral_sub hi hj]
  refine positive_of_window (τ_pos n) (S_meas G n) (hi.sub hj) ?_ ?_
  · intro x hx
    change 0 ≤ f L x - f (2 * L) x
    rw [slope_sub hx]
    exact mul_nonneg (div_nonneg (mul_nonneg L_pos.le (S_mem.mp hx).2.1)
      (Real.exp_pos _).le) (phase_pos hx).le
  · intro x hx
    have hs := window_mem hx
    refine ⟨hs, ?_⟩
    change 0 < f L x - f (2 * L) x
    rw [slope_sub hs]
    exact mul_pos (div_pos (mul_pos L_pos hx.2.1) (Real.exp_pos _)) (phase_pos hs)

theorem raw_re_ne (G : QGroup) : (raw G L 0).re ≠ (raw G (2 * L) 0).re :=
  (raw_re_two_mul_lt G 0).ne'

end Conjectures.Bsd.Front709.Integral
end

namespace Conjectures.Bsd.Front709.Propagate

open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.RadcomMegaC07C08
open Conjectures.Bsd.RadcomMegaC07C08.Eul
open scoped Quaternion

variable {J : Finset ℕ} {i j : ℕ} {x y : QRow ℕ}
variable {A W V : HMat ℕ} {p : Eul.Poly (HMat ℕ)}

/-! The support and Loewner estimates used below concern actual tower widths. -/

private theorem on_rows (h : W.mat.Rows J) : W.On J := by
  refine ⟨h, ?_⟩
  simpa only [HMat.adj_mat_simp] using h.adj

private theorem width_add (hW : W.Width J) (hV : V.Width J) : (W + V).Width J :=
  ⟨HMat.Graded.add hW.allowed hV.allowed, on_rows (hW.on.1.add hV.on.1)⟩

private theorem width_neg_eighth (hW : W.Width J) :
    ((-1 / 8 : ℝ) • W).Width J := by
  refine ⟨?_, on_rows (hW.on.1.smul _)⟩
  rw [show (-1 / 8 : ℝ) = ((-1 / 8 : ℚ) : ℝ) by norm_num, Rat.cast_smul_eq_qsmul]
  exact HMat.Graded.rat_smul hW.allowed _

private theorem diag_width (J : Finset ℕ) : (HMat.diagId J).Width J := by
  refine ⟨HMat.Graded.diagId J, on_rows ?_⟩
  intro i j hn
  by_contra hi
  exact hn (by simp [QMat.diagId_apply, hi])

private theorem row_nonneg (x : QRow ℕ) : 0 ≤ x.sq := by
  apply HMat.nonneg_iff.mpr
  intro z
  have he : z.adj * (x.adj * x) * z = (x * z).adj * (x * z) := by
    simp only [QMat.adj_mul, QMat.mul_assoc]
  rw [HMat.quad, HMat.mat_sq, he, QMat.tr_fintype, Fintype.sum_unique,
      QMat.mul_apply_fintype, Fintype.sum_unique, QMat.adj_apply,
      Quaternion.star_mul_self, Quaternion.re_coe]
  exact Quaternion.normSq_nonneg

theorem unit_sq (i : ℕ) : (QMat.unitRow i).sq = HMat.diagId {i} := by
  apply HMat.ext
  apply QMat.ext
  intro k l
  rw [HMat.mat_sq, QMat.mul_apply_fintype, Fintype.sum_unique, QMat.adj_apply,
      HMat.mat_diagId]
  by_cases hk : k = i
  · subst k
    by_cases hl : l = i
    · subst l
      simp [QMat.unitRow, QMat.single_apply, QMat.diagId_apply]
    · simp [QMat.unitRow, QMat.single_apply, QMat.diagId_apply, hl, Ne.symm hl]
  · simp [QMat.unitRow, QMat.single_apply, QMat.diagId_apply, hk]

theorem diag_insert (hi : i ∉ J) :
    HMat.diagId (insert i J) = (QMat.unitRow i).sq + HMat.diagId J := by
  rw [unit_sq]
  apply HMat.ext
  apply QMat.ext
  intro k l
  by_cases hk : k = i
  · subst k
    simp [QMat.diagId_apply, hi]
  · simp [QMat.diagId_apply, hk]

theorem diag_nonneg (J : Finset ℕ) : 0 ≤ HMat.diagId J := by
  induction J using Finset.induction_on with
  | empty =>
    have h : HMat.diagId (∅ : Finset ℕ) = 0 := by
      apply HMat.ext
      apply QMat.ext
      intro k l
      simp [QMat.diagId_apply]
    exact le_of_eq h.symm
  | insert i s hi ih =>
    rw [diag_insert hi]
    exact add_nonneg (row_nonneg _) ih

private theorem unit_le (hi : i ∈ J) : (QMat.unitRow i).sq ≤ HMat.diagId J := by
  have he := diag_insert (J := J.erase i) (i := i) (by simp)
  rw [Finset.insert_erase hi] at he
  rw [he]
  exact le_add_of_nonneg_right (diag_nonneg _)

private theorem parallelogram (x y : QRow ℕ) :
    (x - y).sq + (x + y).sq = x.sq + x.sq + (y.sq + y.sq) := by
  apply HMat.ext
  simp only [HMat.mat_add, HMat.mat_sq, QMat.adj_sub, QMat.adj_add,
    QMat.sub_mul, QMat.add_mul, QMat.mul_sub, QMat.mul_add]
  abel

/-- The bound 4I permits a uniform negative step of size 1/8.
    It does not need an inequality between the two indices. -/
private structure Dir (J : Finset ℕ) (x : QRow ℕ) : Prop where
  ray : x.Ray .E
  cols : x.Cols J
  bound : x.sq ≤ (4 : ℝ) • HMat.diagId J

private theorem dir_width (hx : Dir J x) : x.sq.Width J := by
  refine ⟨QMat.Graded.sq hx.ray, ?_⟩
  exact ⟨hx.cols.adj.mul x, hx.cols.mul x.adj⟩

private theorem unit_cols (hi : i ∈ J) : (QMat.unitRow i).Cols J := by
  intro k l hn
  by_contra hl
  have hne : l ≠ i := fun he => hl (he.symm ▸ hi)
  exact hn (by simp [QMat.unitRow, QMat.single_apply, hne])

private theorem unit_dir (hc : ∀ k ∈ J, color k = .E) (hi : i ∈ J) :
    Dir J (QMat.unitRow i) := by
  have ray : (QMat.unitRow i).Ray (color i) :=
    QMat.Graded.unitRow (K := Color.coeff) (c := color) i
  rw [hc i hi] at ray
  refine ⟨ray, unit_cols hi, HMat.le_iff.mpr ?_⟩
  intro z
  rw [HMat.smul_quad]
  linarith only [HMat.quad_le (unit_le hi) z, HMat.quad_nonneg (diag_nonneg J) z]

private theorem diff_dir (hc : ∀ k ∈ J, color k = .E) (hi : i ∈ J) (hj : j ∈ J) :
    Dir J (QMat.unitRow i - QMat.unitRow j) := by
  refine ⟨QMat.Graded.sub (unit_dir hc hi).ray (unit_dir hc hj).ray, ?_, ?_⟩
  · intro k l hn
    by_contra hl
    exact hn (by rw [QMat.sub_apply, (unit_cols hi).eq_zero hl k,
      (unit_cols hj).eq_zero hl k, sub_zero])
  · apply HMat.le_iff.mpr
    intro z
    have he := congrArg (fun M : HMat ℕ => M.quad z)
      (parallelogram (QMat.unitRow i) (QMat.unitRow j))
    simp only [HMat.add_quad] at he
    rw [HMat.smul_quad]
    linarith only [he, HMat.quad_le (unit_le hi) z, HMat.quad_le (unit_le hj) z,
      HMat.quad_nonneg (row_nonneg (QMat.unitRow i + QMat.unitRow j)) z]


/-! Propagate on rational widths above I, then extrapolate to the evaluation point. -/

private structure Setup (J : Finset ℕ) (p : Eul.Poly (HMat ℕ)) : Prop where
  shell : p.Shell J
  zero : p (HMat.diagId J) = 0
  nn : ∀ Z : HMat ℕ, Z.Width J → (1 / 2 : ℝ) • HMat.diagId J ≤ Z → 0 ≤ p Z

private structure Site (J : Finset ℕ) (p : Eul.Poly (HMat ℕ)) (W : HMat ℕ) : Prop where
  width : W.Width J
  above : HMat.diagId J ≤ W
  zero : p W = 0

private theorem initial (H : Setup J p) : Site J p (HMat.diagId J) :=
  ⟨diag_width J, le_rfl, H.zero⟩

private theorem step (H : Setup J p) (hW : Site J p W) (hx : Dir J x) :
    Site J p (W + x.sq) := by
  have hw := width_add hW.width (dir_width hx)
  have hlo : HMat.diagId J ≤ W + x.sq :=
    hW.above.trans (le_add_of_nonneg_right (row_nonneg x))
  refine ⟨hw, hlo, ?_⟩
  have hpos := H.nn _ hw (by
    apply HMat.le_iff.mpr
    intro z
    rw [HMat.smul_quad]
    linarith only [HMat.quad_le hlo z, HMat.quad_nonneg (diag_nonneg J) z])
  have hneg := H.nn _ (width_add hW.width (width_neg_eighth (dir_width hx))) (by
    apply HMat.le_iff.mpr
    intro z
    have hb := HMat.quad_le hx.bound z
    rw [HMat.smul_quad] at hb
    rw [HMat.smul_quad, HMat.add_quad, HMat.smul_quad]
    linarith only [HMat.quad_le hW.above z, hb])
  have hal : p.Along x.sq := H.shell.along (QMat.Graded.tint hx.ray)
  rw [Diff.along_apply hal, Diff.d_smul_eq_sub hal W, hW.zero] at hneg
  linarith only [hpos, hneg]

private theorem back (h : p.Along V) (hz : p W = 0) (hf : p (W + V) = 0) :
    p (W - V) = 0 := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ V, Diff.along_apply h,
    Diff.d_smul_eq_sub h W, hf, hz]
  ring

/-- No positivity premise is made after either axis is removed. -/
private theorem remove_two (H : Setup J p) (hW : Site J p W)
    (hx : Dir J x) (hy : Dir J y) : p (W - x.sq - y.sq) = 0 := by
  have drop : ∀ {Z : HMat ℕ}, Site J p Z → p (Z - x.sq) = 0 := by
    intro Z hZ
    exact back (H.shell.along (QMat.Graded.tint hx.ray)) hZ.zero (step H hZ hx).zero
  refine back (H.shell.along (QMat.Graded.tint hy.ray)) (drop hW) ?_
  rw [show W - x.sq + y.sq = W + y.sq - x.sq by abel]
  exact drop (step H hW hy)

private theorem mixed_zero {r s : QRow ℕ} (H : Setup J p)
    (hI : HMat.diagId J = A + r.sq + s.sq) (hr : Dir J r) (hs : Dir J s)
    (hx : Dir J x) (hy : Dir J y) : ((ux x * ux y) • p) A = 0 := by
  have readOff {Z : HMat ℕ} (hz : Site J p (HMat.diagId J + Z)) :
      p (A + Z) = 0 := by
    have h := remove_two H hz hr hs
    rw [hI, show A + r.sq + s.sq + Z - r.sq - s.sq = A + Z by abel] at h
    exact h
  have h0 : p A = 0 := by
    have h := remove_two H (initial H) hr hs
    rw [hI, show A + r.sq + s.sq - r.sq - s.sq = A by abel] at h
    exact h
  have hx0 := readOff (step H (initial H) hx)
  have hy0 := readOff (step H (initial H) hy)
  have hxy : p (A + x.sq + y.sq) = 0 := by
    rw [add_assoc]
    apply readOff
    rw [← add_assoc]
    exact step H (step H (initial H) hx) hy
  have ax : p.Along x.sq := H.shell.along (QMat.Graded.tint hx.ray)
  have ay : p.Along y.sq := H.shell.along (QMat.Graded.tint hy.ray)
  unfold ux
  rw [Diff.four_point ax ay A, hxy, hx0, hy0, h0]
  ring

/-- On an all-E block, nonnegativity above half the identity and a zero at the
    identity kill the double bracket at the point with two unit axes removed. -/
theorem br_mul_br_zero {u v a b : ℕ}
    (hshell : p.Shell J) (hzero : p (HMat.diagId J) = 0)
    (hnn : ∀ Z : HMat ℕ, Z.Width J → (1 / 2 : ℝ) • HMat.diagId J ≤ Z → 0 ≤ p Z)
    (hc : ∀ k ∈ J, color k = .E)
    (hI : HMat.diagId J = A + HMat.diagId {a} + HMat.diagId {b})
    (hu : u ∈ J) (hv : v ∈ J) (ha : a ∈ J) (hb : b ∈ J) :
    ((br u a * br v b) • p) A = 0 := by
  have H : Setup J p := ⟨hshell, hzero, hnn⟩
  rw [← unit_sq a, ← unit_sq b] at hI
  have da := unit_dir hc ha
  have db := unit_dir hc hb
  have right (w : QRow ℕ) (hw : Dir J w) : ((ux w * br v b) • p) A = 0 := by
    have h1 := mixed_zero H hI da db hw (diff_dir hc hv hb)
    have h2 := mixed_zero H hI da db hw (unit_dir hc hv)
    have h3 := mixed_zero H hI da db hw db
    simp only [br, bra, mul_sub, sub_smul, Eul.Poly.sub_apply, h1, h2, h3, sub_self]
  have h1 := right _ (diff_dir hc hu ha)
  have h2 := right _ (unit_dir hc hu)
  have h3 := right _ da
  rw [show br u a = ux (QMat.unitRow u - QMat.unitRow a) -
    ux (QMat.unitRow u) - ux (QMat.unitRow a) from rfl]
  simp only [sub_mul, sub_smul, Eul.Poly.sub_apply, h1, h2, h3, sub_self]


/-- Specialization to the two fresh endpoints of a test edge.
    The two old indices u and v may coincide. -/
theorem br_mul_br_diag {s : Finset ℕ} {u v a b : ℕ}
    (hshell : p.Shell J) (hzero : p (HMat.diagId J) = 0)
    (hnn : ∀ Z : HMat ℕ, Z.Width J → (1 / 2 : ℝ) • HMat.diagId J ≤ Z → 0 ≤ p Z)
    (hc : ∀ k ∈ J, color k = .E) (hJ : J = s ∪ {a, b})
    (hu : u ∈ s) (hv : v ∈ s) (ha : a ∉ s) (hb : b ∉ s) (hab : a ≠ b) :
    ((br u a * br v b) • p) (HMat.diagId s) = 0 := by
  have he : J = insert b (insert a s) := by
    rw [hJ]
    ext k
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hb' : b ∉ insert a s := by simp [Ne.symm hab, hb]
  have hI : HMat.diagId J = HMat.diagId s + HMat.diagId {a} + HMat.diagId {b} := by
    rw [he, diag_insert hb', diag_insert ha, unit_sq a, unit_sq b]
    abel
  refine br_mul_br_zero hshell hzero hnn hc hI ?_ ?_ ?_ ?_
  · rw [hJ]
    exact Finset.mem_union_left _ hu
  · rw [hJ]
    exact Finset.mem_union_left _ hv
  · simp [hJ]
  · simp [hJ]

end Conjectures.Bsd.Front709.Propagate

noncomputable section
namespace Conjectures.Bsd.Front709.Geometry
open SeedEcTower RadcomMegaC07C08 TowerUnified
open SeedC04 (WallDom)
open scoped Quaternion

theorem diag_entry (s : Finset ℕ) (f : ℕ → ℝ) (i j : ℕ) :
    (diagOn s f).mat i j = if i ∈ s ∧ i = j then (f i : ℍ) else 0 := by
  let L : HMat ℕ →+ ℍ := {
    toFun := fun M => M i j
    map_zero' := rfl
    map_add' := fun _ _ => rfl }
  change L (diagOn s f) = _
  rw [diagOn, map_sum]
  have hz (k : ℕ) (hk : k ≠ i) : L (f k • HMat.diagId {k}) = 0 := by
    change (f k • HMat.diagId {k}).mat i j = _
    simp [QMat.diagId_apply, hk.symm]
  by_cases h : i ∈ s
  · rw [Finset.sum_eq_single_of_mem i h (fun k _ hk => hz k hk)]
    change (f i • HMat.diagId {i}).mat i j = _
    simp [QMat.diagId_apply, h, ← Quaternion.coe_mul_eq_smul]
  · rw [Finset.sum_eq_zero (fun k hk => hz k (fun e => h (e ▸ hk))), if_neg (fun q => h q.1)]

theorem on_diag (s : Finset ℕ) (f : ℕ → ℝ) : (diagOn s f).On s := by
  have h (i j : ℕ) (n : (diagOn s f).mat i j ≠ 0) : i ∈ s ∧ i = j := by
    by_contra hf
    exact n (by rw [diag_entry, if_neg hf])
  exact ⟨fun i j n => (h i j n).1, fun i j n => (h i j n).2 ▸ (h i j n).1⟩

theorem dp_eq {s : Finset ℕ} {D : HMat ℕ}
    (h : hmatDP D s) (hs : ∀ i ∈ s, color i = .E) :
    diagOn s D.diagonal = D := by
  apply HMat.ext
  apply QMat.ext
  intro i j
  rw [diag_entry]
  by_cases hi : i ∈ s
  · by_cases e : i = j
    · subst j
      have hr := h.1.allowed.mem i i
      rw [hs i hi, Color.coeff_E] at hr
      obtain ⟨q, hq⟩ := mem_qRat.mp hr
      rw [if_pos ⟨hi, rfl⟩]
      change ((D i i).re : ℍ) = D i i
      rw [← hq, ← Quaternion.coe_ratCast, Quaternion.re_coe]
    · rw [if_neg (fun hh => e hh.2), h.2.2 i j e]
  · rw [if_neg (fun hh => hi hh.1)]
    symm
    by_contra hn
    exact hi (h.1.on.1 hn)

theorem dp_valid {s : Finset ℕ} {A : HMat ℕ} (h : A.Width s)
    (hs : ∀ i ∈ s, color i = .E) : (WallDom.rat s).Valid ((HMatEquiv ℕ).symm A) := by
  refine ⟨⟨fun _ _ n => h.on.1 n, fun _ _ n => h.on.2 n⟩, ?_⟩
  intro i j
  change A i j ∈ SeedC04.qRat
  by_cases hi : i ∈ s
  · have hr := h.allowed.mem i j
    rw [hs i hi, Color.coeff_E] at hr
    exact SeedC04.mem_qRat.mpr (mem_qRat.mp hr)
  · have hz : A i j = 0 := by
      by_contra hn
      exact hi (h.on.1 hn)
    rw [hz]
    exact zero_mem _

theorem restrict_dp {s t : Finset ℕ} {D : HMat ℕ} (h : hmatDP D s)
    (ht : t ⊆ s) (hs : ∀ i ∈ s, color i = .E) :
    hmatDP (diagOn t D.diagonal) t := by
  let A := diagOn t D.diagonal
  have ha (i j : ℕ) (hi : i ∈ t) : A.mat i j = D.mat i j := by
    have aux : (diagOn s D.diagonal).mat i j = D.mat i j :=
      congrArg (fun V : HMat ℕ => V.mat i j) (dp_eq h hs)
    rw [diag_entry] at aux
    unfold A
    rw [diag_entry]
    simpa only [hi, ht hi, true_and] using aux
  have ho : A.On t := on_diag _ _
  refine ⟨⟨⟨?_, ?_⟩, ho⟩, ?_, ?_⟩
  · intro i j n
    by_cases e : i = j
    · rw [e]
    · exact False.elim (n (by rw [diag_entry, if_neg (fun q => e q.2)]))
  · intro i j
    by_cases hi : i ∈ t
    · change A.mat i j ∈ _
      rw [ha i j hi]
      exact h.1.allowed.mem i j
    · rw [diag_entry, if_neg (fun q => hi q.1)]
      exact zero_mem _
  · intro x hx hn
    have eq : A.quad x = D.quad x := by
      rw [HMat.quad, HMat.quad, QMat.tr_fintype, QMat.tr_fintype]
      have aux : x.adj * A.mat = x.adj * D.mat := by
        apply QMat.ext
        intro i j
        rw [QMat.mul_apply_of_cols hx.adj, QMat.mul_apply_of_cols hx.adj]
        exact Finset.sum_congr rfl fun k hk => by rw [ha k j hk]
      rw [aux]
    exact lt_of_lt_of_eq (h.2.1 (fun _ _ n => ht (hx n)) hn) eq.symm
  · intro i j n
    rw [diag_entry, if_neg (fun q => n q.2)]

end Conjectures.Bsd.Front709.Geometry
end

noncomputable section
namespace Conjectures.Bsd.Front709.Compare

open SeedEcTower RadcomMegaC07C08 Eul Filter
open scoped Topology

theorem at_two (a : ℕ → ℝ) (h₀ : a 0 = 1) (h₂ : a 2 = 2 * a 1 - a 0)
    (h₃ : a 3 = 3 * a 1 - 2 * a 0) :
    ∃ i j : ℕ, i ≠ j ∧ a i ≠ ((i : ℝ) + 1) ^ 2 ∧ a j ≠ ((j : ℝ) + 1) ^ 2 := by
  by_cases h : a 1 = 4
  · refine ⟨2, 3, by decide +kernel, ?_, ?_⟩ <;>
      norm_num <;> linarith only [h₀, h₂, h₃, h]
  by_cases k : a 2 = 9
  · refine ⟨1, 3, by decide +kernel, ?_, ?_⟩ <;>
      norm_num <;> linarith only [h₀, h₂, h₃, h, k]
  refine ⟨1, 2, by decide +kernel, ?_, ?_⟩ <;> norm_num <;> assumption

theorem extrapolate (p q : Eul.Poly (HMat ℕ)) (R U : HMat ℕ) (hp : p.Along R) (hq : q.Along R)
    {i j : ℕ} (hne : i ≠ j)
    (hi : p (U + (i : ℝ) • R) = q (U + (i : ℝ) • R))
    (hj : p (U + (j : ℝ) • R) = q (U + (j : ℝ) • R)) :
    p U = q U := by
  rw [Diff.along_apply hp, Diff.along_apply hq] at hi hj
  have h : (i : ℝ) - j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  apply mul_left_cancel₀ h
  linear_combination (i : ℝ) * hj - (j : ℝ) * hi

theorem vanish (p : ℕ → Eul.Poly (HMat ℕ)) (R U : HMat ℕ)
    (hp : ∀ᶠ n in atTop, (p n).Along R)
    (hlim : Tendsto (fun n => p n U) atTop (𝓝 0))
    {i j : ℕ} (hne : i ≠ j) {x y : ℝ}
    (hi : ∀ᶠ n in atTop, p n (U + (i : ℝ) • R) = x)
    (hj : ∀ᶠ n in atTop, p n (U + (j : ℝ) • R) = y) :
    ∀ᶠ n in atTop, p n U = 0 := by
  have hx := (hp.and hi).and hj
  obtain ⟨k, hk⟩ := hx.exists
  have eq : ∀ᶠ n in atTop, p n U = p k U := by
    filter_upwards [hx] with n hn
    exact extrapolate _ _ R U hn.1.1 hk.1.1 hne
      (hn.1.2.trans hk.1.2.symm) (hn.2.trans hk.2.symm)
  have ht : Tendsto (fun _ : ℕ => p k U) atTop (𝓝 0) := hlim.congr' eq
  have hzero : p k U = 0 := tendsto_nhds_unique tendsto_const_nhds ht
  rwa [hzero] at eq

end Conjectures.Bsd.Front709.Compare
end

/- The restricted matrix acts on quaternionic columns of real dimension 4 * |s|.
   The norm-square argument is adapted from Padded/round2/Dom.lean, diag_pos. -/
noncomputable section
namespace Conjectures.Bsd.Front709.DiagRank

open SeedC03
open scoped Quaternion

/-- Compute the actual matrix after the two changes of vocabulary and restriction. -/
theorem restrict_smul_diagId_mat (s : Finset ℕ) (x : ℝ) :
    (SpineP677.restrictForm ((TowerUnified.HMatEquiv ℕ).symm
      (x • SeedEcTower.HMat.diagId s)) s).mat = x • (1 : QMat (↥s) (↥s)) := by
  rw [SpineP677.restrictForm, Equiv.apply_symm_apply]
  apply QMat.ext
  intro i j
  change ((x • SeedEcTower.HMat.diagId s).restr s).mat i j =
    (x • (1 : QMat (↥s) (↥s))) i j
  rw [SeedEcTower.HMat.restr, SeedEcTower.HMat.mat_select,
    SeedEcTower.QMat.mul_adj_select_apply, SeedEcTower.QMat.select_mul_apply,
    SeedEcTower.HMat.mat_smul, SeedEcTower.HMat.mat_diagId,
    SeedEcTower.QMat.smul_apply, SeedEcTower.QMat.diagId_apply,
    QMat.smul_apply, QMat.one_apply]
  by_cases h : i = j
  · subst j
    simp [i.property]
  · have hv : i.val ≠ j.val := fun e => h (Subtype.ext e)
    simp [h, hv]

/-- Show that the positive branch of the clipped determinant applies. -/
theorem restrict_smul_diagId_posDef (s : Finset ℕ) (x : ℝ) (hx : 0 < x) :
    (SpineP677.restrictForm ((TowerUnified.HMatEquiv ℕ).symm
      (x • SeedEcTower.HMat.diagId s)) s).PosDef := by
  intro v hv
  obtain ⟨i, hi⟩ : ∃ i : ↥s, v i () ≠ 0 := by
    by_contra! h
    apply hv
    apply QMat.ext
    intro j k
    cases k
    exact h j
  rw [HMat.quad, restrict_smul_diagId_mat, QMat.mul_assoc, QMat.smul_mul,
    QMat.one_mul, QMat.mul_smul, QMat.tr_smul]
  apply mul_pos hx
  rw [QMat.tr_fintype, Fintype.sum_unique]
  change 0 < ((v.adj * v) () ()).re
  rw [QMat.mul_apply_fintype, QMat.re_sum]
  refine Finset.sum_pos' ?_ ⟨i, Finset.mem_univ i, ?_⟩
  · intro j _
    rw [QMat.adj_apply, Quaternion.star_mul_self, Quaternion.re_coe]
    exact Quaternion.normSq_nonneg
  · rw [QMat.adj_apply, Quaternion.star_mul_self, Quaternion.re_coe]
    exact lt_of_le_of_ne Quaternion.normSq_nonneg (Quaternion.normSq_ne_zero.mpr hi).symm

private theorem finrank_col (s : Finset ℕ) :
    Module.finrank ℝ (QMat (↥s) Unit) = s.card * 4 := by
  let e : QMat (↥s) Unit ≃ₗ[ℝ] Matrix (↥s) Unit ℍ :=
    { toFun := QMat.toMatrix
      invFun := QMat.ofMatrix
      left_inv := QMat.ofMatrix_toMatrix
      right_inv := QMat.toMatrix_ofMatrix
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq, Module.finrank_matrix, Quaternion.finrank_eq_four,
    Fintype.card_unit, mul_one, Fintype.card_coe]

/-- Positive scalar diagonals have degree equal to the number of selected axes. -/
theorem hmatDetPFixed_smul_diagId (s : Finset ℕ) (x : ℝ) (hx : 0 < x) :
    SpineP677.hmatDetPFixed ((TowerUnified.HMatEquiv ℕ).symm
      (x • SeedEcTower.HMat.diagId s)) s = x ^ s.card := by
  have hcol : (x • (1 : QMat (↥s) (↥s))).colMap =
      x • (LinearMap.id : QCol (↥s) →ₗ[ℝ] QCol (↥s)) := by
    apply LinearMap.ext
    intro v
    change (x • (1 : QMat (↥s) (↥s))) * v = x • v
    rw [QMat.smul_mul, QMat.one_mul]
  rw [SpineP677.fixed_on (restrict_smul_diagId_posDef s x hx), HMat.det,
    restrict_smul_diagId_mat, QMat.gdet, hcol, LinearMap.det_smul, LinearMap.det_id,
    mul_one, finrank_col, pow_mul, abs_of_nonneg (pow_nonneg (pow_nonneg hx.le _) _),
    show (x ^ s.card) ^ 4 = ((x ^ s.card) ^ 2) ^ 2 by ring,
    Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq (pow_nonneg hx.le _)]

/-- The two vertical axes used for the four positive samples. -/
theorem diagRank_4_12 (x : ℝ) (hx : 0 < x) :
    SpineP677.hmatDetPFixed ((TowerUnified.HMatEquiv ℕ).symm
      (x • SeedEcTower.HMat.diagId {4, 12})) {4, 12} = x ^ 2 := by
  rw [hmatDetPFixed_smul_diagId _ x hx, Finset.card_pair (by norm_num : (4 : ℕ) ≠ 12)]

end Conjectures.Bsd.Front709.DiagRank
end

noncomputable section
namespace Conjectures.Bsd.Front709.Cal

open SeedEcTower RadcomMegaC07C08 SpineP677.ProdActV5
open SeedC03 (Coh)
open SeedC04 (GoodSet EvalTheory)
open SeedC07 (QGroup Rotation)
open SeedC08 (Intensity)
open RadcomC06Faithful (RRegular)
open scoped BigOperators Quaternion

def ys : Finset ℕ := {4, 12}
def A : HMat ℕ := HMat.diagId (ys ∪ {0})

theorem axes : PhaseV.Axes ys := by
  refine ⟨⟨4, by simp [ys]⟩, ?_⟩
  intro i hi
  simp only [ys, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl <;> rfl

/-- The same argument gives the vertical width for Ready and the joint width for CalPair.
    Adapted from FrontIndependent.diag_dp in CalibrationParameters. -/
theorem diag_dp (s : Finset ℕ) : hmatDP (HMat.diagId s) s := by
  have hentry : ∀ i j, QMat.diagId s i j ≠ 0 → i ∈ s ∧ i = j := by
    intro i j hn
    by_contra h
    exact hn (by rw [QMat.diagId_apply, if_neg h])
  have hon : (QMat.diagId s).On s := by
    constructor
    · intro i j h
      exact (hentry i j h).1
    · intro i j h
      exact (hentry i j h).2 ▸ (hentry i j h).1
  refine ⟨⟨HMat.Graded.diagId s, hon⟩, ?_, ?_⟩
  · intro x hx hne
    have hd : QMat.diagId s * x = x := by
      apply QMat.ext
      intro i j
      rw [QMat.mul_apply_of_rows _ hx]
      by_cases hi : i ∈ s
      · rw [Finset.sum_eq_single_of_mem i hi]
        · simp [QMat.diagId_apply, hi]
        · intro k _ hk
          simp [QMat.diagId_apply, hk.symm]
      · simp [QMat.diagId_apply, hi, hx.eq_zero hi]
    obtain ⟨i, hi⟩ : ∃ i, x i () ≠ 0 := by
      by_contra! h
      apply hne
      apply QMat.ext
      intro i j
      cases j
      exact h i
    rw [HMat.quad, HMat.mat_diagId, QMat.mul_assoc, hd, QMat.tr_fintype,
      Fintype.sum_unique]
    change 0 < ((x.adj * x) () ()).re
    rw [QMat.mul_apply_of_rows _ hx, QMat.re_sum]
    refine Finset.sum_pos' ?_ ⟨i, hx hi, ?_⟩
    · intro j _
      rw [QMat.adj_apply, Quaternion.star_mul_self, Quaternion.re_coe]
      exact Quaternion.normSq_nonneg
    · rw [QMat.adj_apply, Quaternion.star_mul_self, Quaternion.re_coe]
      exact lt_of_le_of_ne Quaternion.normSq_nonneg (Quaternion.normSq_ne_zero.mpr hi).symm
  · intro i j hij
    simp [QMat.diagId_apply, hij]

theorem A_diagonal {i : ℕ} (hi : i ∈ ys ∪ ({0} : Finset ℕ)) :
    A.diagonal i = 1 := by
  change (QMat.diagId (ys ∪ {0}) i i).re = 1
  have h : i ∈ ys ∪ ({0} : Finset ℕ) ∧ i = i := ⟨hi, rfl⟩
  rw [QMat.diagId_apply, if_pos h, Quaternion.re_one]

theorem prod_diagonal : (∏ k ∈ ys.erase 4, A.diagonal k) = 1 := by
  apply Finset.prod_eq_one
  intro k hk
  exact A_diagonal (Finset.mem_union.mpr (.inl (Finset.mem_erase.mp hk).2))

theorem calPair {l : ℝ} (hl : Integral.L ≤ l) :
    PhaseV.CalPair ys Integral.B 4 0 Integral.e l A := by
  refine ⟨by simp [ys], by simp [ys], rfl, Integral.e_pos.le,
    Integral.B_slope.trans hl, diag_dp (ys ∪ {0}), ?_⟩
  intro t ht
  have ht0 : 0 ≤ t := ht.1
  have ht1 : 1 ≤ Real.exp t := by
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr ht0
  rw [A_diagonal (i := 4) (by simp [ys]), A_diagonal (i := 0) (by simp),
    Cones.cap, Cones.harm, mul_one, mul_one]
  apply Integral.e_lt_half.trans_le
  rw [le_div_iff₀ (by positivity : 0 < Real.exp t + 1)]
  linarith only [ht1]

variable {T : Tower} [T.CoreBridge] {W : Coh} [Coords W]
  {P : GoodSet} [RRegular W P] {G : QGroup}
  {v : PhaseV T W P G} {Y : TowerUnified.Tests T (cohN W)}

theorem intensity_haar_of_ready [EvalTheory] {R : Rotation (W.evalBase P) G}
    {s : Finset ℕ}
    (ready : ∀ ⦃D : HMat ℕ⦄, hmatDP D s → (v.phase D).Ready R) :
    v.intensity = Intensity.haar G :=
  (ready (diag_dp s)).haar

/-- Calibration at tape width zero. The slope may vary while the mask stays fixed. -/
theorem gram_eq_raw (hc : CalibrationV5 v Y ys 1) (hh : v.intensity = Intensity.haar G)
    {l : ℝ} (hl : Integral.L ≤ l) (n : ℕ) :
    calGramV5 v Y Integral.B 0 4 0 Integral.e l (Integral.m G n) A 4 0 =
      Integral.raw G l n := by
  rw [hc.cross (calPair hl) (Integral.m_measurable G n) 0, prod_diagonal,
    one_mul, one_smul, hh, Integral.raw]

theorem gram_L (hc : CalibrationV5 v Y ys 1) (hh : v.intensity = Intensity.haar G)
    (n : ℕ) :
    calGramV5 v Y Integral.B 0 4 0 Integral.e Integral.L (Integral.m G n) A 4 0 =
      Integral.raw G Integral.L n :=
  gram_eq_raw hc hh le_rfl n

theorem gram_two_mul_L (hc : CalibrationV5 v Y ys 1) (hh : v.intensity = Intensity.haar G)
    (n : ℕ) :
    calGramV5 v Y Integral.B 0 4 0 Integral.e (2 * Integral.L) (Integral.m G n) A 4 0 =
      Integral.raw G (2 * Integral.L) n :=
  gram_eq_raw hc hh (Integral.B_nuHi.symm.le.trans Integral.B_slope_two) n

end Conjectures.Bsd.Front709.Cal
end

/- The row-square and diagonal identity arguments are adapted from the local
   FrontTask proofs in independent/Propagate and independent/CalibrationParameters. -/
noncomputable section
namespace Conjectures.Bsd.Front709.Ray

open SeedEcTower RadcomMegaC07C08
open scoped Quaternion

def ys : Finset ℕ := {4, 12}
def s : Finset ℕ := ys ∪ {0}
def x : QRow ℕ := QMat.unitRow 4 - QMat.unitRow 12
def d : HMat ℕ := x.sq
def V (r : ℕ) : HMat ℕ := HMat.diagId ys + (r : ℝ) • d
def C : HMat ℕ := HMat.diagId {0}
def A : HMat ℕ := HMat.diagId s
def D (r : ℕ) : HMat ℕ := V r + C

theorem x_ray : x.Ray .E := by
  have h4 : (QMat.unitRow (4 : ℕ)).Ray .E :=
    QMat.Graded.unitRow (K := Color.coeff) (c := color) 4
  have h12 : (QMat.unitRow (12 : ℕ)).Ray .E :=
    QMat.Graded.unitRow (K := Color.coeff) (c := color) 12
  exact QMat.Graded.sub h4 h12

theorem x_tint : x.TintRay .E := QMat.Graded.tint x_ray

theorem x_cols : x.Cols ys := by
  intro i j hn
  by_contra hj
  have h4 : j ≠ 4 := fun e => hj (by rw [e]; simp [ys])
  have h12 : j ≠ 12 := fun e => hj (by rw [e]; simp [ys])
  exact hn (by simp [x, QMat.unitRow, QMat.single_apply, h4, h12])

theorem d_eq : d = x.sq := rfl

theorem d_step : d.Step :=
  ⟨.E, x, 1, x_ray, zero_lt_one, (one_smul ℚ x.sq).symm⟩

theorem d_on : d.On ys := ⟨x_cols.adj.mul x, x_cols.mul x.adj⟩

theorem d_width : d.Width ys := ⟨QMat.Graded.sq x_ray, d_on⟩

theorem d_nonneg : 0 ≤ d := by
  apply HMat.nonneg_iff.mpr
  intro z
  have he : z.adj * (x.adj * x) * z = (x * z).adj * (x * z) := by
    simp only [QMat.adj_mul, QMat.mul_assoc]
  rw [d_eq, HMat.quad, HMat.mat_sq, he, QMat.tr_fintype, Fintype.sum_unique,
      QMat.mul_apply_fintype, Fintype.sum_unique, QMat.adj_apply,
      Quaternion.star_mul_self, Quaternion.re_coe]
  exact Quaternion.normSq_nonneg

private theorem diag_insert {i : ℕ} {t : Finset ℕ} (hi : i ∉ t) :
    HMat.diagId (insert i t) = HMat.diagId {i} + HMat.diagId t := by
  apply HMat.ext
  apply QMat.ext
  intro k l
  by_cases hk : k = i
  · subst k
    simp [QMat.diagId_apply, hi]
  · simp [QMat.diagId_apply, hk]

theorem A_eq : A = HMat.diagId ys + C := by
  have hu : s = insert 0 ys := by
    ext k
    simp [s, or_comm]
  rw [A, hu, diag_insert (by simp [ys] : (0 : ℕ) ∉ ys), C, add_comm]

theorem V_zero : V 0 = HMat.diagId ys := by simp [V]

theorem V_succ (r : ℕ) : V (r + 1) = V r + d := by
  simp only [V, Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_assoc]

theorem D_eq (r : ℕ) : D r = A + (r : ℝ) • d := by
  rw [D, V, A_eq, add_right_comm]

theorem D_zero : D 0 = A := by rw [D, V_zero, A_eq]

theorem D_succ (r : ℕ) : D (r + 1) = D r + d := by
  unfold D
  rw [V_succ, add_right_comm]

theorem A_le_D (r : ℕ) : A ≤ D r := by
  apply HMat.le_iff.mpr
  intro z
  rw [D_eq, HMat.add_quad, HMat.smul_quad]
  exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg r) (HMat.quad_nonneg d_nonneg z))

theorem A_dp : hmatDP A s := Cal.diag_dp s

theorem C_pd : C ∈ PenExt.pdDom {0} := ⟨(Cal.diag_dp {0}).1, (Cal.diag_dp {0}).2.1⟩

private theorem pd_step {t : Finset ℕ} {M : HMat ℕ}
    (ht : ys ⊆ t) (h : M ∈ PenExt.pdDom t) : M + d ∈ PenExt.pdDom t := by
  have hr : (M + d).mat.Rows t := h.1.on.1.add (d_on.1.mono ht)
  have hc : (M + d).mat.Cols t := by
    simpa only [HMat.adj_mat_simp] using hr.adj
  refine ⟨⟨HMat.Graded.add h.1.allowed d_width.allowed, ⟨hr, hc⟩⟩, ?_⟩
  intro z hz hn
  rw [HMat.add_quad]
  exact add_pos_of_pos_of_nonneg (h.2 hz hn) (HMat.quad_nonneg d_nonneg z)

theorem V_pd (r : ℕ) : V r ∈ PenExt.pdDom ys := by
  induction r with
  | zero =>
    rw [V_zero]
    exact ⟨(Cal.diag_dp ys).1, (Cal.diag_dp ys).2.1⟩
  | succ r ih =>
    change V (r + 1) ∈ PenExt.pdDom ys
    rw [V_succ]
    exact pd_step (t := ys) (fun _ hi => hi) ih

theorem D_pd (r : ℕ) : D r ∈ PenExt.pdDom s := by
  induction r with
  | zero =>
    rw [D_zero]
    exact ⟨A_dp.1, A_dp.2.1⟩
  | succ r ih =>
    change D (r + 1) ∈ PenExt.pdDom s
    rw [D_succ]
    exact pd_step (t := s) (fun _ hi => Finset.mem_union_left {0} hi) ih

/-- Taking the diagonal of the square retains both unit contributions. -/
theorem d_entry (i : ℕ) : d.mat i i = if i ∈ ys then 1 else 0 := by
  rw [d_eq, HMat.mat_sq, QMat.mul_apply_fintype, Fintype.sum_unique, QMat.adj_apply]
  by_cases h4 : i = 4
  · subst i
    simp [x, ys, QMat.unitRow, QMat.single_apply]
  by_cases h12 : i = 12
  · subst i
    simp [x, ys, QMat.unitRow, QMat.single_apply]
  · simp [x, ys, QMat.unitRow, QMat.single_apply, h4, h12]

theorem D_diagonal (r i : ℕ) : (D r).diagonal i =
    (if i ∈ s then 1 else 0) + (r : ℝ) * (if i ∈ ys then 1 else 0) := by
  rw [D_eq]
  change ((A + (r : ℝ) • d).mat i i).re = _
  rw [HMat.mat_add, QMat.add_apply, HMat.mat_smul, QMat.smul_apply,
    Quaternion.re_add, Quaternion.re_smul, smul_eq_mul, d_entry,
    A, HMat.mat_diagId, QMat.diagId_apply]
  by_cases hs : i ∈ s <;> by_cases hy : i ∈ ys <;> simp [hs, hy]

theorem diagOn_ys (r : ℕ) :
    diagOn ys (D r).diagonal = ((r : ℝ) + 1) • HMat.diagId ys := by
  have h : (4 : ℕ) ∉ ({12} : Finset ℕ) := by simp
  rw [diagOn, ys, Finset.sum_insert h, Finset.sum_singleton,
    D_diagonal, D_diagonal, diag_insert h, smul_add]
  simp [s, ys, add_comm]

theorem diagOn_zero (r : ℕ) : diagOn {0} (D r).diagonal = C := by
  rw [diagOn, Finset.sum_singleton, D_diagonal]
  simp [s, ys, C]

end Conjectures.Bsd.Front709.Ray
end

noncomputable section
namespace Conjectures.Bsd.Front709.Sample

open SeedEcTower TowerUnified RadcomMegaC07C08 Eul Filter
open SeedC03 (Sheet)
open SeedC03.Sheet
open SeedC06.Eul (Edge Batch Fresh)
open scoped Quaternion

variable {s t : Finset ℕ} {i j : ℕ}

theorem diag_union (hd : Disjoint s t) :
    HMat.diagId (s ∪ t) = HMat.diagId s + HMat.diagId t := by
  apply HMat.ext
  apply QMat.ext
  intro k l
  by_cases hk : k ∈ s
  · have ht : k ∉ t := Finset.disjoint_left.mp hd hk
    simp [QMat.diagId_apply, hk, ht]
  · simp [QMat.diagId_apply, hk]

private theorem diag_pair (e : Edge) :
    HMat.diagId e.supp = HMat.diagId {e.a} + HMat.diagId {e.b} := by
  have hd : Disjoint ({e.a} : Finset ℕ) {e.b} := by simp [e.ne]
  have he : e.supp = {e.a} ∪ {e.b} := by ext k; simp [Edge.supp]
  rw [he]
  exact diag_union hd

theorem diag_width (s : Finset ℕ) : (HMat.diagId s).Width s := by
  have hr : (HMat.diagId s).mat.Rows s := by
    intro i j hn
    by_contra hi
    exact hn (by simp [QMat.diagId_apply, hi])
  refine ⟨HMat.Graded.diagId s, ⟨hr, ?_⟩⟩
  simpa only [HMat.adj_mat_simp] using hr.adj

theorem half_width (s : Finset ℕ) :
    ((1 / 2 : ℝ) • HMat.diagId s).Width s := by
  refine ⟨?_, QMat.On.smul (diag_width s).on _⟩
  rw [show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num, hmat_rat_real_smul]
  exact HMat.Graded.rat_smul (diag_width s).allowed _

private theorem width_union {D V : HMat ℕ} (hD : D.Width s) (hV : V.Width t) :
    (D + V).Width (s ∪ t) := by
  have d : D.mat.On (s ∪ t) := QMat.On.mono hD.on Finset.subset_union_left
  have v : V.mat.On (s ∪ t) := QMat.On.mono hV.on Finset.subset_union_right
  exact ⟨HMat.Graded.add hD.allowed hV.allowed, d.add v⟩

/-- Event.tail reduces to this hull even after pushing and taking the quotient. -/
theorem widths_hull (s : Finset ℕ) (D : Set (HMat ℕ)) : Pen.Widths s (Pen.hull s D) :=
  ⟨fun {_} h => h.1⟩

structure EdgeInfo (s : Finset ℕ) (e : Edge) : Prop where
  fresh : Fresh s {e}
  disjoint : Disjoint s e.supp
  ca : color e.a = .E
  cb : color e.b = .E
  label : e.q = qBasisVec 0
  ha : e.a ∉ s
  hb : e.b ∉ s
  ne : e.a ≠ e.b
  allE : ∀ k ∈ s ∪ {e.a, e.b}, color k = .E
  diag : HMat.diagId (s ∪ {e.a, e.b}) = HMat.diagId s + HMat.diagId {e.a, e.b}

/-- As in independent/ProductObstruction.edge_spec, give the existential used by
    gramEdge another proof. Proof irrelevance identifies the two chosen edges. -/
theorem edge_info (hc : ∀ k ∈ s, color k = .E) : EdgeInfo s (RealGram.edge s) := by
  have outside (u : Finset ℕ) : ∃ k, color k = .E ∧ k ∉ u := by
    refine ⟨Color.axis .E (u.sup id + 1), color_axis _ _, fun h => ?_⟩
    have hle : Color.axis .E (u.sup id + 1) ≤ u.sup id := Finset.le_sup (f := id) h
    have hdiv := Color.axis_div_two .E (u.sup id + 1)
    omega
  have hex : ∃ e : Edge, Disjoint s e.supp ∧ color e.a = .E ∧ color e.b = .E ∧
      e.q = qBasisVec 0 := by
    obtain ⟨a, ca, ha⟩ := outside s
    obtain ⟨b, cb, hb⟩ := outside (insert a s)
    rw [Finset.mem_insert, not_or] at hb
    exact ⟨⟨a, b, qBasisVec 0, Ne.symm hb.1, qBasisVec_norm 0⟩,
      by simp [Edge.supp, ha, hb.2], ca, cb, rfl⟩
  let e := RealGram.edge s
  have he : Disjoint s e.supp ∧ color e.a = .E ∧ color e.b = .E ∧ e.q = qBasisVec 0 :=
    hex.choose_spec
  obtain ⟨hd, ca, cb, hq⟩ := he
  refine ⟨Fresh.singleton.mpr hd, hd, ca, cb, hq,
    fun h => Finset.disjoint_left.mp hd h e.a_mem,
    fun h => Finset.disjoint_left.mp hd h e.b_mem, e.ne, ?_, diag_union hd⟩
  intro k hk
  rcases Finset.mem_union.mp hk with h | h
  · exact hc k h
  · rcases Finset.mem_insert.mp h with h | h
    · exact (congrArg color h).trans ca
    · exact (congrArg color (Finset.mem_singleton.mp h)).trans cb

/-- Injectivity cannot occur at an entry outside the old support. -/
private theorem off_support (h : ¬ (i ∈ s ∧ j ∈ s)) (P : PSys) (A : HMat ℕ) :
    (gram s P A i j).re = 0 := by
  have raw {u v : ℕ} (huv : ¬ (u ∈ s ∧ v ∈ s)) : gramRaw s P A u v = 0 := by
    let L : QMat ℕ ℕ →+ ℍ := {
      toFun := fun M => M u v
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
    change L (gramRaw s P A) = 0
    unfold gramRaw
    rw [map_sum]
    refine Finset.sum_eq_zero fun a ha => ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun b hb => ?_
    change QMat.single a b _ u v = 0
    have hn : ¬ (u = a ∧ v = b) := fun he => huv ⟨he.1.symm ▸ ha, he.2.symm ▸ hb⟩
    rw [QMat.single_apply, if_neg hn]
  change ((gramRaw s P A).herm.mat i j).re = (0 : ℍ).re
  rw [HMat.mat_herm, QMat.smul_apply, QMat.add_apply, QMat.adj_apply, raw h,
    raw (u := j) (v := i) (fun h' => h ⟨h'.2, h'.1⟩), star_zero, add_zero, smul_zero]

variable {T : Tower} {B C : Sheet} [B.Tensor] [B.Linear SeedC03.KB]

theorem test_diag {Y : Tests T B} (hy : TestsExt.Valid Y) (e : Edge) :
    (Y {e}).supp = e.supp ∧ HMat.diagId e.supp ∈ (Y {e}).dom ∧
    (1 / 2 : ℝ) • HMat.diagId e.supp ∈ (Y {e}).dom := by
  refine ⟨(hy.supp (Batch.singleton e)).trans (SeedC06.Eul.footprint_singleton e), ?_, ?_⟩
  · rw [diag_pair]
    simpa only [one_smul] using hy.diag e (a := 1) (b := 1) (by norm_num)
  · rw [diag_pair, smul_add, show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num,
      hmat_rat_real_smul, hmat_rat_real_smul]
    exact hy.diag e (a := 1 / 2) (b := 1 / 2) (by norm_num)

variable [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength]

private theorem rank_mul (X Z : C.Ob) : (X * Z).rk = X.rk * Z.rk := by
  unfold Ob.rk
  rw [Rectangle.full_mul]
  exact ProductLength.len_mul le_rfl le_rfl

structure Values (s t : Finset ℕ) (F U : Pen T C) (p : Eul.Poly (HMat ℕ)) : Prop where
  shell : p.Shell (s ∪ t)
  nonneg : ∀ Z : HMat ℕ, Z.Width (s ∪ t) → (1 / 2 : ℝ) • HMat.diagId (s ∪ t) ≤ Z → 0 ≤ p Z
  split : ∀ D ∈ F.dom, p (D + HMat.diagId t) = (F.obj D).rk * (U.obj (HMat.diagId t)).rk

private theorem values_of_fit {F U H : Pen T C} {p : Eul.Poly (HMat ℕ)}
    (hd : Disjoint s t) (hs : F.supp = s) (ht : U.supp = t)
    (hw : Pen.Widths s F.dom) (hf : (1 / 2 : ℝ) • HMat.diagId s ∈ F.dom)
    (hu : HMat.diagId t ∈ U.dom) (hu' : (1 / 2 : ℝ) • HMat.diagId t ∈ U.dom)
    (sel : Cuts.selected F U H) (sh : p.Shell H.supp)
    (fit : Set.EqOn p (fun w => (H.obj w).rk) H.dom) : Values s t F U p := by
  have dom := sel.2.1
  rw [hs, ht] at dom
  refine ⟨?_, ?_, ?_⟩
  · rwa [sel.1, hs, ht] at sh
  · intro Z hz le
    have hm : Z ∈ H.dom := by
      rw [dom]
      rw [diag_union hd, smul_add] at le
      exact ⟨hz, _, ⟨_, hf, _, hu', rfl⟩, le⟩
    calc
      0 ≤ (H.obj Z).rk := (H.obj Z).rk_nonneg
      _ = p Z := (fit hm).symm
  · intro D hD
    have hm : D + HMat.diagId t ∈ H.dom := by
      rw [dom]
      exact ⟨width_union (hw.width hD) (diag_width t), _, ⟨_, hD, _, hu, rfl⟩, le_rfl⟩
    calc
      p (D + HMat.diagId t) = (H.obj (D + HMat.diagId t)).rk := fit hm
      _ = _ := by rw [sel.2.2.1 D hD _ hu, rank_mul]

/-- Use L = cohNuEta W and hy = good.toValid. The event tail gives hw by
    projection. For hf it suffices that the old half diagonal lies in each domain. -/
theorem extract (L : B.Map C) {Y : Tests T B} (hy : TestsExt.Valid Y)
    (F : ℕ → Pen T C) (hs : ∀ n, (F n).supp = s) (hc : ∀ k ∈ s, color k = .E)
    (hw : ∀ n, Pen.Widths s (F n).dom)
    (hf : ∀ n, (1 / 2 : ℝ) • HMat.diagId s ∈ (F n).dom)
    (hinj : Function.Injective (fun n =>
      (PenExt.gram (F n) (fun S => (Y S).push L) Ob.rk (HMat.diagId s) i j).re)) :
    let e := RealGram.edge s
    let U := (Y {e}).push L
    i ∈ s ∧ j ∈ s ∧ EdgeInfo s e ∧ U.supp = {e.a, e.b} ∧
    (∀ n, (PenExt.gram (F n) (fun S => (Y S).push L) Ob.rk (HMat.diagId s) i j).re =
      RealGram.read s i j (HMat.diagId s) (RealGram.sample (F n) U Ob.rk)) ∧
    ∀ᶠ n in atTop, Values s {e.a, e.b} (F n) U (RealGram.sample (F n) U Ob.rk) := by
  let e := RealGram.edge s
  let U := (Y {e}).push L
  let Y' : Tests T C := fun S => (Y S).push L
  have hij : i ∈ s ∧ j ∈ s := by
    by_contra h
    have hz (n : ℕ) : (PenExt.gram (F n) Y' Ob.rk (HMat.diagId s) i j).re = 0 := by
      unfold PenExt.gram
      rw [hs n]
      exact off_support h _ _
    exact Nat.zero_ne_one (hinj ((hz 0).trans (hz 1).symm))
  have read (n : ℕ) : (PenExt.gram (F n) Y' Ob.rk (HMat.diagId s) i j).re =
      RealGram.read s i j (HMat.diagId s) (RealGram.sample (F n) U Ob.rk) := by
    unfold PenExt.gram
    rw [hs n]
    exact RealGram.gram_re hij.1 hij.2 (hc i hij.1) (hc j hij.2)
      (PenExt.extSys (F n) Y' Ob.rk) (HMat.diagId s)
  have inj : Function.Injective (fun n => RealGram.sample (F n) U Ob.rk) := by
    intro m n eq
    exact hinj ((read m).trans ((congrArg (RealGram.read s i j (HMat.diagId s)) eq).trans
      (read n).symm))
  have he := edge_info hc
  obtain ⟨ht, hu, hu'⟩ := test_diag hy e
  refine ⟨hij.1, hij.2, he, ht, read, ?_⟩
  filter_upwards [RealGram.true_product F U Ob.rk inj] with n hn
  exact values_of_fit (H := PenExt.prod (F n) U) he.disjoint (hs n) (show U.supp = e.supp from ht)
    (hw n) (hf n) hu hu' hn.1 hn.2.1 hn.2.2

end Conjectures.Bsd.Front709.Sample
end
