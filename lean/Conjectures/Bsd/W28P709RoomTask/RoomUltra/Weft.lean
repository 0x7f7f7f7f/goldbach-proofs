import Conjectures.Bsd.W28P709RoomTask.RoomUltra.Livery

/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
-/

noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.RadcomC09C10
open Conjectures.Bsd.RadcomC06Faithful (Monster)

open Conjectures.Bsd.SeedC10C13b

namespace Conjectures.Bsd.SeedC03.Sheet.Map
variable {C D : Sheet} [Monoid C.Ob] [D.Tensor]
  (F : C.Map D) [F.Total]
  (one : F.ob 1 = 1) (mul : ∀ X Y, F.ob (X * Y) = F.ob X * F.ob Y)
theorem strictSplits_liftable
    (a : ∀ f g : C.Arr, ∃ h, (Arr.On h (f.src * g.src) (f.tgt * g.tgt)) ∧ F.arr h = F.arr f * F.arr g)
    (b : ∀ X Y, ∃ h, (Arr.On h (X * Y) (Y * X)) ∧ F.arr h = (F.ob X).swap (F.ob Y)) :
    (F.strictSplits one mul).Liftable := by
  have inv_id (Z : D.Ob) : Z.id.inv = Z.id :=
    (Ob.iso_id Z).inv_eq_of_right rfl (Arr.id_comp rfl)
  constructor
  · intro f g; simpa [strictSplits, inv_id] using a f g
  · intro X Y; simpa [strictSplits, inv_id] using b X Y

end Conjectures.Bsd.SeedC03.Sheet.Map

-- C03/Envelope/Weft
section
namespace Conjectures.Bsd.SeedC03.Envelope.Livery
open Sheet Sheet.Ob Sheet.Arr

variable {G B : Sheet} (L : Livery G)

structure Weft [G.Tensor] [Monoid L.Obj] : Prop where
  one : L.η 1 = 1
  mul (A B) : L.η (A * B) = L.η A * L.η B
  adm {A B C D f g} :
    L.Adm A B f → L.Adm C D g → L.Adm (A * C) (B * D) (f * g)
  swap (A B) : L.Adm (A * B) (B * A) ((L.η A).swap (L.η B))
  tight {A B f} : L.Tight A B f → ∀ C, L.Tight (A * C) (B * C) (f * (L.η C).id)

namespace Model
variable {L} [B.Reg] {Q : B.Map G} [Q.Total] [Q.Faithful]
  (m : L.Model Q) {f g : B.Arr}

abbrev Tight (f : B.Arr) :=
  L.Tight (m.label f.src) (m.label f.tgt) (Q.arr f)

private theorem im_ker (t : f.tgt = g.src) :
    (Q.arr f).im ≤ (Q.arr g).ker ↔ f.im ≤ g.ker := by
  rw [← comp_eq_zero_iff (by rw [Q.tgt_arr,Q.src_arr,t]), ← comp_eq_zero_iff t, ← Q.arr_compT t,
    Q.src_arr, Q.tgt_arr, ← Q.arr_zeroT, Q.arr_injT (f := Arr.comp g f) (g := f.src.zero g.tgt) ⟨rfl,rfl⟩]

private theorem mono (h : (Q.arr f).Mono) : f.Mono := by
  let i := f.src.incl f.ker
  have t : i.tgt = f.src := tgt_incl ..
  have e : i.im = f.ker := im_incl f.ker_le_full
  have z := (im_ker (Q := Q) t).mpr e.le
  rw [h.ker] at z
  have v : i.im ≤ i.tgt.id.ker :=
    (im_ker (Q := Q) (rfl)).mp (z.trans bot_le)
  rwa [ker_id, e, le_bot_iff] at v

theorem im_le {i : B.Arr} (h : m.Tight i) (s : (Q.arr i).Mono)
    (t : f.tgt = i.tgt) (p : (Q.arr f).im ≤ (Q.arr i).im) : f.im ≤ i.im := by
  obtain ⟨g,hg,e⟩ := (exists_comp_eq_iff s (by rw [Q.tgt_arr,Q.tgt_arr,t])).mpr p
  rw [Q.src_arr, Q.src_arr, ← m.eta, ← m.eta i.src] at hg
  have a := L.drop_mono h s hg (by rw [e, ← t]; exact m.adm f)
  obtain ⟨k,hk,rfl⟩ := m.lift a
  refine (exists_comp_eq_iff (mono s) t).mp ⟨_,hk,?_⟩
  exact (Q.arr_injT (f := Arr.comp i k) (g := f) ⟨hk.src,t.symm⟩).mp ((Q.arr_compT hk.tgt).trans e)

theorem exact {i : B.Arr} (h : m.Tight i) (s : (Q.arr i).Mono)
    (t : i.tgt = f.src) (e : Exact (Q.arr i) (Q.arr f)) : Exact i f := by
  refine ⟨t, le_antisymm ((im_ker t).mp e.eq.le) ?_⟩
  have k := im_incl f.ker_le_full
  refine k.ge.trans (m.im_le h s ((tgt_incl ..).trans t.symm) ?_)
  rw [e.eq]
  exact (im_ker (tgt_incl ..)).mpr k.le

theorem kernel (f : B.Arr) : ∃ i : B.Arr, m.Tight i ∧ (Q.arr i).Mono ∧ i.Mono ∧
    Exact (Q.arr i) (Q.arr f) ∧ Exact i f := by
  obtain ⟨K,k,h,s,e⟩ := L.kernel (m.adm f)
  obtain ⟨X,rfl⟩ := m.label.surjective K
  obtain ⟨i,hi,rfl⟩ := m.lift (L.adm h)
  have a : m.Tight i := by unfold Tight; rwa [hi.src, hi.tgt]
  exact ⟨i, a, s, mono s, e, m.exact a s hi.tgt e⟩

theorem cover (e : f.Epi) : m.Tight f ∧ (Q.arr f).Epi := by
  obtain ⟨X,p,i,h,v,w,s,u⟩ := L.factor (m.adm f)
  obtain ⟨A,rfl⟩ := m.label.surjective X
  obtain ⟨k,hk,rfl⟩ := m.lift (L.adm h)
  obtain ⟨j,hj,rfl⟩ := m.lift w
  have z : Arr.comp j k = f := (Q.arr_injT (f := Arr.comp j k) (g := f) ⟨hk.src,hj.tgt⟩).mp ((Q.arr_compT (hk.tgt.trans hj.src.symm)).trans u)
  have iso : j.Iso := ⟨mono s, Epi.of_comp (z.symm ▸ e)⟩
  have gen := Q.iso_arrT iso
  have a := m.adm j.inv
  rw [src_inv, tgt_inv, hj.src, hj.tgt, Q.arr_invT iso] at a
  rw [Tight, ← u]
  exact ⟨L.comp_cover h v w gen a, gen.epi.comp v (by rw [Q.tgt_arr,Q.src_arr,hk.tgt,hj.src])⟩

include m in
theorem mid : Q.MidExact := by
  apply Q.midExact_of_kernel (fun _ _ _ e => (m.cover e).2)
  intro f _ _
  obtain ⟨i,_,_,h,e,k⟩ := m.kernel f
  exact ⟨i, Q.dom_all _, h, k, e⟩

include m in
theorem strictAdd [G.Ab] [G.StrictZero] : Q.StrictAdd where
  zero := StrictZero.eq_zero _ Q.full_ob_zero
  fst X Y _ _ := m.fst X Y
  snd X Y _ _ := m.snd X Y

variable [G.Tensor] [Monoid L.Obj] (w : L.Weft)

structure Multiplicative [B.Tensor] : Prop where
  one : m.label 1 = 1
  mul (X Y) : m.label (X * Y) = m.label X * m.label Y

include w in
theorem tensor :
    ∃ (_ : B.Tensor) (_ : Q.Sym), m.Multiplicative ∧ Q.StrictMul := by
  let : Monoid B.Ob := m.label.monoid
  have o : m.label 1 = 1 := m.label.apply_symm_apply _
  have p (X Y) : m.label (X * Y) = m.label X * m.label Y :=
    m.label.apply_symm_apply _
  have u : Q.ob 1 = 1 := by rw [← m.eta, o, w.one]
  have v (X Y) : Q.ob (X * Y) = Q.ob X * Q.ob Y := by
    rw [← m.eta, p, w.mul, m.eta, m.eta]
  let s := Q.strictSplits u v
  have : s.Liftable := by
    apply Q.strictSplits_liftable
    · intro f g
      apply m.lift; rw [p,p]
      exact w.adm (m.adm f) (m.adm g)
    · intro X Y
      apply m.lift; rw [p,p,← m.eta, ← m.eta Y]
      exact w.swap _ _
  let := s.liftTensor
  exact ⟨s.liftTensor, s.liftSym, ⟨o,p⟩, Q.strictSplits_strictMul u v⟩

variable [B.Tensor] [Q.Sym] [Q.StrictMul]

include w

theorem tight_tensor (l : m.Multiplicative) (h : m.Tight f) (X : B.Ob) :
    m.Tight (f * X.id) := by
  rw [Tight, src_mul, tgt_mul, src_id, tgt_id, l.mul, l.mul, Q.arr_mulT,
    Q.arr_idT, ← m.eta]
  exact w.tight h _

theorem biexact [G.Biexact] (l : m.Multiplicative) : B.Biexact where
  flat X := by
    have b := Biexact.flat (Q.ob X)
    have : X.tensorRight.MidExact := by
      apply Map.midExact_of_kernel
      · intro f _ _ e
        obtain ⟨h,v⟩ := m.cover e
        apply m.epi (m.tight_tensor w l h X)
        rw [Q.arr_mulT, Q.arr_idT]
        exact b.epi_mul_id v
      · intro f _ _
        obtain ⟨i,h,s,t,e,k⟩ := m.kernel f
        refine ⟨i, X.tensorRight.dom_all _, t, k, ?_⟩
        apply m.exact (m.tight_tensor w l h X)
        · rw [Q.arr_mulT, Q.arr_idT]; exact b.mono_mul_id s
        · rw [tensorRight_arr, tgt_mul, src_mul, k.mid, tgt_id, src_id]
        · rw [tensorRight_arr, Q.arr_mulT, Q.arr_mulT, Q.arr_idT]; exact b e
    exact fun _ _ => X.tensorRight.exact_arrT

end Model

theorem realize [G.Ab] [G.StrictZero] [G.Tensor] [G.Biexact]
    [Monoid L.Obj] (w : L.Weft) :
    ∃ (B : Sheet) (_ : B.Reg) (_ : B.Tensor) (Q : B.Map G) (_ : Q.PP) (_ : Q.Sym)
      (m : L.Model Q),
      B.Biexact ∧ Q.Total ∧ Q.Faithful ∧ Q.StrictAdd ∧ Q.StrictMul ∧ m.Multiplicative := by
  obtain ⟨B, _, Q, _, _, ⟨m⟩⟩ := L.exists_model
  obtain ⟨_, _, mult, _⟩ := m.tensor w
  have := m.mid
  exact ⟨B, inferInstance, inferInstance, Q, Q.canonicalPP, inferInstance, m,
    m.biexact w mult, inferInstance, inferInstance, m.strictAdd, inferInstance, mult⟩

end Conjectures.Bsd.SeedC03.Envelope.Livery
end

end
