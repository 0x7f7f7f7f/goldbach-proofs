import Conjectures.Bsd.PortNeutralUnitary.A20

-- Ported from openai/math (Apache-2.0), BSD/RADCOM at 25d68c071b48.
noncomputable section
open OAI.NumberTheory.BSD.RADCOM
open PortAuxPortNeutralUnitary
open Conjectures.Bsd.SeedC03
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03

-- C03.Limit.TCmp.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Filter Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Ultra
open Sheet Filter Topology
variable {ι : Type*} [Small.{1} ι] [UPTheory]
variable {U : Ultrafilter ι} {W : ι → Coh} {V : Coh} {L : Ultra U W V}
namespace TLink
open Sheet.Arr
variable [L.FractionLaws]
variable {x y z w : L.TLink} {a b : L.BLink}
variable {f : ∀ i, (W i).C.Arr} {f' g' : V.C.Arr}

def cmp (x y : L.TLink) : V.C.Arr :=
  x.arr y (fun i => (x.src i).id)

structure Same (x y : L.TLink) : Prop where
  id : x.Arr y (fun i => (x.src i).id) x.tgt.id

theorem Same.src (h : x.Same y) : ∀ᶠ i in U, x.src i = y.src i :=
  h.id.host.mono fun _ hi => hi.tgt

theorem Same.tgt (h : x.Same y) : x.tgt = y.tgt := h.id.tgt
section
variable [L.ArrowLaws] (h : ∀ᶠ i in U, x.src i = y.src i)
include h

theorem arr_cmp : x.Arr y (fun i => (x.src i).id) (x.cmp y) :=
  x.arr_self y (h.mono fun _ hi => ⟨rfl,hi⟩)

theorem cmp_on : (Sheet.Arr.On (x.cmp y) x.tgt y.tgt) := (arr_cmp h).on
variable [L.CutLaws]

theorem iso_cmp : (x.cmp y).Iso := (arr_cmp h).iso (.of_forall fun _ => Ob.iso_id _)

theorem cmp_cmp (k : ∀ᶠ i in U, y.src i = z.src i) :
    (Sheet.Arr.comp (y.cmp z) (x.cmp y)) = x.cmp z :=
  ((arr_cmp k).comp (arr_cmp h)).eq_of
    (arr_cmp ((h.and k).mono fun _ ⟨hi,ki⟩ => hi.trans ki))
    (h.mono fun _ hi => by simp [hi])
end
variable [L.CutLaws]

@[simp] theorem cmp_self (x : L.TLink) : x.cmp x = x.tgt.id := (Arr.id x).eq

theorem Same.cmp (h : x.Same y) : x.cmp y = x.tgt.id := h.id.eq

theorem Same.refl (x : L.TLink) : x.Same x := ⟨Arr.id x⟩

theorem Same.of_pres (num : x.num.Same y.num)
    (p : ∀ᶠ i in U, x.p i = y.p i) (q : x.q = y.q) :
    x.Same y := by
  have k := (BLink.Arr.id x.num).same (.refl _) num
  have tx := x.q_on
  have ty := y.q_on
  rw [← q] at ty
  refine ⟨Arr.square k ?_ ⟨rfl, tx.tgt.symm.trans ty.tgt⟩ ?_⟩
  · filter_upwards [x.p_on,y.p_on,p] with i hx hy hi
    rw [← hi] at hy ⊢
    exact ⟨⟨rfl, hx.tgt.symm.trans hy.tgt⟩, by rw [id_comp hx.tgt, comp_id hx.src]⟩
  · rw [← q, id_comp tx.tgt, comp_id tx.src]
variable [L.ArrowLaws]

theorem inv_cmp (h : ∀ᶠ i in U, x.src i = y.src i) :
    (x.cmp y).inv = y.cmp x := by
  have k := h.mono fun _ hi => hi.symm
  apply (iso_cmp h).epi.cancel (by simp) ((cmp_on h).tgt.trans (cmp_on k).src.symm)
  rw [(iso_cmp h).inv_comp, cmp_cmp h k, cmp_self, (cmp_on h).src]

theorem Arr.cmp (h : x.Arr y f f') (k : z.Arr w f g') :
    (Sheet.Arr.comp g' (x.cmp z)) = (Sheet.Arr.comp (y.cmp w) f') := by
  have e := h.host.and k.host
  have s := e.mono fun _ ⟨hi,ki⟩ => hi.src.symm.trans ki.src
  have t := e.mono fun _ ⟨hi,ki⟩ => hi.tgt.symm.trans ki.tgt
  exact (k.comp (arr_cmp s)).eq_of ((arr_cmp t).comp h)
    (h.host.mono fun _ hi => by rw [comp_id hi.src, id_comp hi.tgt])
namespace Same

theorem trans (h : x.Same y) (k : y.Same z) : x.Same z := by
  have t := k.id.comp h.id
  rw [← h.tgt] at t
  rw [id_comp (show x.tgt.id.tgt = x.tgt from rfl)] at t
  exact ⟨t.congr (h.src.mono fun _ hi => by simp [hi])⟩

theorem symm (h : x.Same y) : y.Same x := by
  constructor
  refine h.id.of_epi (Ob.iso_id _).epi (h.src.mono fun _ hi => ⟨rfl, hi.symm⟩)
    ⟨rfl, h.tgt.symm⟩ ?_
  rw [← h.tgt, id_comp (show x.tgt.id.tgt = x.tgt from rfl)]
  exact (Arr.id x).congr (h.src.mono fun _ hi => by simp [hi])
omit [L.CutLaws]

theorem plus (h : x.Same z) (k : y.Same w) : (x.plus y).Same (z.plus w) :=
  ⟨by simpa only [src_plusP,tgt_plusP,id_plus_id] using h.id.plus k.id⟩

theorem mul (h : x.Same z) (k : y.Same w) : (x * y).Same (z * w) :=
  ⟨by simpa only [src_mul,tgt_mul,Pi.mul_apply,Ob.id_mul] using h.id.mul k.id⟩

theorem mulLeft (h : x.Same y) (k : a.Same b) :
    (x.mulLeft a).Same (y.mulLeft b) :=
  ⟨by simpa only [src_mulLeft,tgt_mulLeft,Pi.mul_apply,Ob.id_mul]
      using h.id.mulLeft ((BLink.Arr.id a).same (.refl _) k)⟩

theorem mulRight (h : x.Same y) (k : a.Same b) :
    (x.mulRight a).Same (y.mulRight b) :=
  ⟨by simpa only [src_mulRight,tgt_mulRight,Pi.mul_apply,Ob.id_mul]
      using h.id.mulRight ((BLink.Arr.id a).same (.refl _) k)⟩
end Same

theorem Arr.same (h : x.Arr y f f') (s : x.Same z) (t : y.Same w) :
    z.Arr w f f' := by
  have p := t.id.comp (h.comp s.symm.id)
  rw [comp_id (h.src.trans s.tgt), id_comp h.tgt] at p
  exact p.congr ((h.host.and s.src).mono fun _ ⟨hi,si⟩ => by
    rw [comp_id (hi.src.trans si), id_comp hi.tgt])
variable {A : ∀ i, (W i).C.Cut} {B : V.C.Cut}

theorem Cut.map_cmp (h : x.Cut A B) (s : ∀ᶠ i in U, x.src i = y.src i) :
    y.Cut A ((x.cmp y).map B) :=
  ((arr_cmp s).map h).congr
    (h.host.mono fun _ hi => by rw [Ob.map_id, inf_eq_left.mpr hi])

theorem Cut.same (h : x.Cut A B) (s : x.Same y) : y.Cut A B := by
  have p := h.map_cmp s.src
  rwa [s.cmp, Ob.map_id, inf_eq_left.mpr h.le] at p

theorem Same.cut (s : x.Same y) : x.cut = y.cut := funext fun A =>
  ((x.cut_restrict A).same s).eq_of (y.cut_restrict A)
    (s.src.mono fun _ hi => by rw [hi])
end TLink
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Ultra
end
end
end

-- C03.Loc.Subdivision.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Coh.Place
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Place
open Sheet Arr Ob
variable {W : Coh} [W.Strict] (v : W.Place)
variable (h k : ℝ) {A B : W.C.Ob} {f : W.C.Arr}

@[simp] theorem src_down (A) : (v.down h k A).src = v.red h A := v.src_reduce ..

theorem epi_down (A) : (v.down h k A).Epi := v.epi_reduce ..

theorem down_mul (A B : W.C.Ob) :
    v.down h k (A * B) = v.down h k A * B.id := by
  rw [down, red_mul, reduce_mul, down]

theorem mul_down (A B : W.C.Ob) :
    v.down h k (A * B) = A.id * v.down h k B := by
  rw [down, mul_red, mul_reduce, down]

@[simp] theorem down_self (A) :
    v.down h h A = (v.red h A).id := v.reduce_red_self ..

theorem ker_down (A) :
    (v.down h k A).ker = v.power k (v.red h A) := v.ker_reduce ..
variable {h k}

theorem tgt_down (p : 0 ≤ h) (le : h ≤ k) (A) :
    (v.down k h A).tgt = v.red h A := by
  rw [down, tgt_reduce, v.red_red_of_le p le]

theorem down_on (p : 0 ≤ h) (le : h ≤ k) (A) :
    (Sheet.Arr.On (v.down k h A) (v.red k A) (v.red h A)) :=
  ⟨v.src_down .., v.tgt_down p le _⟩

theorem down_reduce (p : 0 ≤ h) (le : h ≤ k) (A) :
    (Sheet.Arr.comp (v.down k h A) (v.reduce k A)) = v.reduce h A :=
  v.reduce_reduce_of_le p le A

theorem down_down (p : 0 ≤ h) (le : h ≤ k) {l} (le' : k ≤ l) (A) :
    (Sheet.Arr.comp (v.down k h A) (v.down l k A)) = v.down l h A := by
  apply (v.epi_reduce l A).cancel (by exact Eq.trans (tgt_reduce v l A) (Eq.symm (Eq.trans (src_comp (v.down k h A) (v.down l k A)) (src_down v l k A)))) (by exact Eq.trans (tgt_reduce v l A) (Eq.symm (src_down v l h A)))
  rw [comp_assoc, v.down_reduce (p.trans le) le', v.down_reduce p le,
    v.down_reduce p (le.trans le')]

theorem down_redArr (p : 0 ≤ h) (le : h ≤ k) (hf : (Sheet.Arr.On f A B)) :
    (Sheet.Arr.comp (v.down k h B) (v.redArr k f)) = (Sheet.Arr.comp (v.redArr h f) (v.down k h A)) := by
  rw [down, ← v.redArr_reduce h (v.redArr_on k hf),
      v.redArr_redArr_of_le p le, down]

theorem down_nat (h) (hf : (Sheet.Arr.On f (v.red k A) (v.red k B))) :
    (Sheet.Arr.comp (v.down k h B) f) = (Sheet.Arr.comp (v.redArr h f) (v.down k h A)) :=
  (v.redArr_reduce h hf).symm
variable (h k)

private theorem up_ker (A) :
    (v.shiftArr (h-k) (v.reduce h A)).ker ≤
      ((Sheet.Arr.comp (v.reduce k A) (v.incoming (k-h) A))).ker := by
  rw [← v.shiftCut_ker, ker_reduce]
  rcases lt_or_ge h 0 with n|p
  · rw [v.power_of_neg n, shiftCut_bot]
    exact bot_le
  have d : -(k-h) = h-k := neg_sub ..
  (focus (rewrite [ker_comp, ker_reduce, ← map_le_iff_le_comap, ← d,
      v.map_incoming_shift _ (v.power_le ..)]; rotate_left; exact Eq.mpr (congrArg (fun x => v.shiftCut (h - k) (v.power h A) ≤ x.full) (Eq.trans (src_incoming v (k - h) A) (congrArg (fun x => v.shift x A) d))) (shiftCut_le_full v (h - k) (power_le v h A)); exact Eq.trans (tgt_incoming v (k - h) A) (Eq.symm (src_reduce v k A)); try with_reducible rfl))
  rcases lt_or_ge k h with n|le
  · rw [v.power_of_neg (sub_neg.mpr n), Cut.bot_mul_cut]
    exact bot_le
  rw [← v.power_add (sub_nonneg.mpr le) p, sub_add_cancel]

omit [W.Strict] in
theorem epi_shiftArr_of_epi {f : W.C.Arr} (e : f.Epi) :
    (v.shiftArr h f).Epi := (v.epi_shiftArr h).mpr e

private theorem up_rule (A) :
    ((Sheet.Arr.On (v.up h k A) (v.shift (h-k) (v.red h A)) (v.red k A))) ∧
      (Sheet.Arr.comp (v.up h k A) (v.shiftArr (h-k) (v.reduce h A))) =
        (Sheet.Arr.comp (v.reduce k A) (v.incoming (k-h) A)) := by
  have d : -(k-h) = h-k := neg_sub ..
  unfold up
  exact Classical.epsilon_spec (show ∃ f,
      ((Sheet.Arr.On f (v.shift (h-k) (v.red h A)) (v.red k A))) ∧
      (Sheet.Arr.comp f (v.shiftArr (h-k) (v.reduce h A))) =
        (Sheet.Arr.comp (v.reduce k A) (v.incoming (k-h) A)) from
    ⟨_, by exact on_iff.mpr ⟨Eq.trans (src_outOf ((v.reduce k A).comp (v.incoming (k - h) A)) (v.shiftArr (h - k) (v.reduce h A))) (Eq.trans (tgt_shiftArr v (h - k) (v.reduce h A)) (congrArg (fun x => v.shift (h - k) x) (tgt_reduce v h A))), Eq.trans (tgt_outOf ((v.reduce k A).comp (v.incoming (k - h) A)) (v.shiftArr (h - k) (v.reduce h A))) (Eq.trans (tgt_comp (v.reduce k A) (v.incoming (k - h) A)) (tgt_reduce v k A))⟩, outOf_comp (by exact epi_shiftArr_of_epi v (h - k) (epi_reduce v h A)) (by exact Eq.trans (Eq.trans (src_comp (v.reduce k A) (v.incoming (k - h) A)) (Eq.trans (src_incoming v (k - h) A) (congrArg (fun x => v.shift x A) d))) (Eq.symm (Eq.trans (src_shiftArr v (h - k) (v.reduce h A)) (congrArg (fun x => v.shift (h - k) x) (src_reduce v h A))))) (v.up_ker ..)⟩)

theorem up_on (A) :
    (Sheet.Arr.On (v.up h k A) (v.shift (h-k) (v.red h A)) (v.red k A)) := (up_rule ..).1

@[simp] theorem src_up (A) :
    (v.up h k A).src = v.shift (h-k) (v.red h A) := (up_on ..).src

@[simp] theorem tgt_up (A) :
    (v.up h k A).tgt = v.red k A := (up_on ..).tgt

theorem up_reduce (A) :
    (Sheet.Arr.comp (v.up h k A) (v.shiftArr (h-k) (v.reduce h A))) =
      (Sheet.Arr.comp (v.reduce k A) (v.incoming (k-h) A)) := (up_rule ..).2

@[simp] theorem up_self (A) : v.up h h A = (v.red h A).id := by
  have z := v.up_reduce h h A
  (focus (rewrite [sub_self, shiftArr_zero, incoming_zero, comp_id] at z; rotate_left; exact src_reduce v h A; try with_reducible rfl))
  have m : h - h = 0 := sub_self _
  apply (v.epi_reduce h A).cancel (by exact Eq.trans (tgt_reduce v h A) (Eq.symm (Eq.trans (src_up v h h A) (Eq.trans (congrArg (fun x => v.shift x (v.red h A)) m) (shift_zero v (v.red h A)))))) (by exact Eq.trans (tgt_reduce v h A) (Eq.symm (src_id (v.red h A))))
  (focus (rewrite [z, id_comp]; rotate_left; exact tgt_reduce v h A; try with_reducible rfl))

theorem up_redArr (hf : (Sheet.Arr.On f A B)) :
    (Sheet.Arr.comp (v.up h k B) (v.shiftArr (h-k) (v.redArr h f))) =
      (Sheet.Arr.comp (v.redArr k f) (v.up h k A)) := by
  apply (v.epi_shiftArr_of_epi (h-k) (v.epi_reduce h A)).cancel (by exact Eq.trans (Eq.trans (tgt_shiftArr v (h - k) (v.reduce h A)) (congrArg (fun x => v.shift (h - k) x) (tgt_reduce v h A))) (Eq.symm (Eq.trans (src_comp (v.up h k B) (v.shiftArr (h - k) (v.redArr h f))) (Eq.trans (src_shiftArr v (h - k) (v.redArr h f)) (congrArg (fun x => v.shift (h - k) x) (Eq.trans (src_redArr v h f) (congrArg (fun x => v.red h x) (on_iff.mp hf).left))))))) (by exact Eq.trans (Eq.trans (tgt_shiftArr v (h - k) (v.reduce h A)) (congrArg (fun x => v.shift (h - k) x) (tgt_reduce v h A))) (Eq.symm (Eq.trans (src_comp (v.redArr k f) (v.up h k A)) (src_up v h k A))))
  (focus (rewrite [comp_assoc, ← shiftArr_comp, v.redArr_reduce _ hf,
    shiftArr_comp, ← comp_assoc, up_reduce, comp_assoc]; rotate_left; exact Eq.trans (on_iff.mp hf).right (Eq.symm (src_reduce v h B)); exact Eq.trans (tgt_reduce v h A) (Eq.symm (Eq.trans (src_redArr v h f) (congrArg (fun x => v.red h x) (on_iff.mp hf).left))); try with_reducible rfl))
  rw [← neg_sub k h, v.incoming_nat _ hf, ← comp_assoc,
    ← v.redArr_reduce _ hf, comp_assoc, neg_sub]
  rw [comp_assoc (v.redArr _ _) (v.up ..), up_reduce]

theorem up_mul (A B : W.C.Ob) :
    v.up h k (A * B) = v.up h k A * B.id := by
  apply (v.epi_shiftArr_of_epi (h-k) (v.epi_reduce h (A * B))).cancel (by exact Eq.trans (Eq.trans (tgt_shiftArr v (h - k) (v.reduce h (A * B))) (congrArg (fun x => v.shift (h - k) x) (tgt_reduce v h (A * B)))) (Eq.symm (src_up v h k (A * B)))) ?_
  · (focus (rewrite [up_reduce, reduce_mul, incoming_mul,
      reduce_mul, shiftArr_mul, ← comp_mul_comp, ← comp_mul_comp, up_reduce]; rotate_left; exact Eq.trans (Eq.trans (tgt_shiftArr v (h - k) (v.reduce h A)) (congrArg (fun x => v.shift (h - k) x) (tgt_reduce v h A))) (Eq.symm (src_up v h k A)); exact Eq.trans (tgt_id B) (Eq.symm (src_id B)); exact Eq.trans (tgt_incoming v (k - h) A) (Eq.symm (src_reduce v k A)); exact Eq.trans (tgt_id B) (Eq.symm (src_id B)); try with_reducible rfl))
  · rw [tgt_shiftArr, tgt_reduce, red_mul, shift_mul]; exact Eq.symm (Eq.trans (src_mul (v.up h k A) B.id) (Eq.trans (congrArg (fun x => x * B.id.src) (src_up v h k A)) (congrArg (fun x => v.shift (h - k) (v.red h A) * x) (src_id B))))

theorem mul_up (A B : W.C.Ob) :
    v.up h k (A * B) = A.id * v.up h k B := by
  apply (v.epi_shiftArr_of_epi (h-k) (v.epi_reduce h (A * B))).cancel (by exact Eq.trans (Eq.trans (tgt_shiftArr v (h - k) (v.reduce h (A * B))) (congrArg (fun x => v.shift (h - k) x) (tgt_reduce v h (A * B)))) (Eq.symm (src_up v h k (A * B)))) ?_
  · (focus (rewrite [up_reduce, mul_reduce, mul_incoming,
      mul_reduce, mul_shiftArr, ← comp_mul_comp, ← comp_mul_comp, up_reduce]; rotate_left; exact Eq.trans (tgt_id A) (Eq.symm (src_id A)); exact Eq.trans (Eq.trans (tgt_shiftArr v (h - k) (v.reduce h B)) (congrArg (fun x => v.shift (h - k) x) (tgt_reduce v h B))) (Eq.symm (src_up v h k B)); exact Eq.trans (tgt_id A) (Eq.symm (src_id A)); exact Eq.trans (tgt_incoming v (k - h) B) (Eq.symm (src_reduce v k B)); try with_reducible rfl))
  · rw [tgt_shiftArr, tgt_reduce, mul_red, mul_shift]; exact Eq.symm (Eq.trans (src_mul A.id (v.up h k B)) (Eq.trans (congrArg (fun x => x * (v.up h k B).src) (src_id A)) (congrArg (fun x => A * x) (src_up v h k B))))

theorem down_shift (k h) (w : W.Place) (t) (A) :
    v.down k h (w.shift t A) = w.shiftArr t (v.down k h A) :=
  v.mul_down ..

theorem up_shift (w : W.Place) (t) (A) :
    v.up h k (w.shift t A) = w.shiftArr t (v.up h k A) :=
  v.mul_up ..
variable {h k}

theorem up_down (p : 0 ≤ h) (le : h ≤ k) (A) :
    (Sheet.Arr.comp (v.up h k A) (v.shiftArr (h-k) (v.down k h A))) =
      v.incoming (k-h) (v.red k A) := by
  have d : -(k-h) = h-k := neg_sub ..
  apply (v.epi_shiftArr_of_epi (h-k) (v.epi_reduce k A)).cancel (by exact Eq.trans (Eq.trans (tgt_shiftArr v (h - k) (v.reduce k A)) (congrArg (fun x => v.shift (h - k) x) (tgt_reduce v k A))) (Eq.symm (Eq.trans (src_comp (v.up h k A) (v.shiftArr (h - k) (v.down k h A))) (Eq.trans (src_shiftArr v (h - k) (v.down k h A)) (congrArg (fun x => v.shift (h - k) x) (src_down v k h A)))))) (by exact Eq.trans (Eq.trans (tgt_shiftArr v (h - k) (v.reduce k A)) (congrArg (fun x => v.shift (h - k) x) (tgt_reduce v k A))) (Eq.symm (Eq.trans (src_incoming v (k - h) (v.red k A)) (congrArg (fun x => v.shift x (v.red k A)) d))))
  (focus (rewrite [comp_assoc, ← shiftArr_comp, v.down_reduce p le, up_reduce,
    ← v.incoming_nat (k-h) (v.reduce_on k A), d]; rotate_left; exact Eq.trans (tgt_reduce v k A) (Eq.symm (src_down v k h A)); try with_reducible rfl))

theorem im_up (p : 0 ≤ h) (le : h ≤ k) (A) :
    (v.up h k A).im = v.power (k-h) (v.red k A) := by
  (focus (rewrite [power, ← v.up_down p le,
    (v.epi_shiftArr_of_epi _ (v.epi_down ..)).im_comp]; rotate_left; exact Eq.trans (Eq.trans (tgt_shiftArr v (h - k) (v.down k h A)) (congrArg (fun x => v.shift (h - k) x) (tgt_down v p le A))) (Eq.symm (src_up v h k A)); try with_reducible rfl))

theorem exact_up_down (p : 0 ≤ h) (le : h ≤ k) (A) :
    Exact (v.up h k A) (v.down k (k-h) A) :=
  ⟨by exact Eq.trans (tgt_up v h k A) (Eq.symm (src_down v k (k - h) A)), (v.im_up p le A).trans (v.ker_down ..).symm⟩

theorem up_nat (p : 0 ≤ h) (le : h ≤ k)
    (hf : (Sheet.Arr.On f (v.red k A) (v.red k B))) :
    (Sheet.Arr.comp (v.up h k B) (v.shiftArr (h-k) (v.redArr h f))) =
      (Sheet.Arr.comp f (v.up h k A)) := by
  apply (v.epi_shiftArr_of_epi (h-k) (v.epi_down k h A)).cancel
  · rw [tgt_shiftArr, v.tgt_down p le, src_comp, src_shiftArr, src_redArr,
        hf.src, v.red_red_of_le p le]
  · exact Eq.trans (Eq.trans (tgt_shiftArr v (h - k) (v.down k h A)) (congrArg (fun x => v.shift (h - k) x) (tgt_down v p le A))) (Eq.symm (Eq.trans (src_comp f (v.up h k A)) (src_up v h k A)))
  · have m : (v.down k h A).tgt = (v.redArr h f).src := by
      rw [v.tgt_down p le, src_redArr, hf.src, v.red_red_of_le p le]
    (focus (rewrite [comp_assoc, ← v.shiftArr_comp _ m, ← v.down_nat h hf,
      shiftArr_comp, ← comp_assoc, v.up_down p le,
      comp_assoc, v.up_down p le,
      ← v.incoming_nat _ hf, neg_sub]; rotate_left; exact Eq.trans (on_iff.mp hf).right (Eq.symm (src_down v k h B)); try with_reducible rfl))

theorem mono_up (p : 0 ≤ h) (le : h ≤ k) (a : W.Bundle A) :
    (v.up h k A).Mono := by
  have ti := v.tor_red p A
  have t : W.Tor (v.up h k A).src := by exact Eq.mpr (congrArg (fun x => W.Tor x) (src_up v h k A)) (Tor.shift v (h - k) ti)
  by_contra n
  have pos := W.charge_pos (ker_le_full _) (t.cut (ker_le_full _)) n
  have e := W.d_epi_eq (v.down_on (sub_nonneg.mpr le) (sub_le_self _ p) A) (v.epi_down ..)
  rw [← (v.exact_up_down p le A).eq, W.charge.im,
    v.d_red (p.trans le) a, v.d_red (sub_nonneg.mpr le) a] at e
  have f := W.charge.arr_add_ker (v.up h k A)
  rw [src_up, W.charge_obj, ti.d_shift, v.d_red p a] at f
  linarith only [e, f, pos]

theorem shortExact_up_down (p : 0 ≤ h) (le : h ≤ k) (a : W.Bundle A) :
    ShortExact (v.up h k A) (v.down k (k-h) A) :=
  ⟨v.exact_up_down p le A, v.mono_up p le a, v.epi_down ..⟩

theorem up_up (le : h ≤ k) {l} (le' : k ≤ l) (A) :
    (Sheet.Arr.comp (v.up k l A) (v.shiftArr (k-l) (v.up h k A))) =
      v.up h l A := by
  have e : h-l = (k-l) + (h-k) := by ring
  apply (v.epi_shiftArr_of_epi (h-l) (v.epi_reduce h A)).cancel
  · rw [src_comp, src_shiftArr, src_up, tgt_shiftArr, tgt_reduce, e, shift_add]
  · exact Eq.trans (Eq.trans (tgt_shiftArr v (h - l) (v.reduce h A)) (Eq.trans (congrArg (fun x => v.shift x (v.reduce h A).tgt) e) (congrArg (fun x => v.shift (k - l + (h - k)) x) (tgt_reduce v h A)))) (Eq.symm (Eq.trans (src_up v h l A) (congrArg (fun x => v.shift x (v.red h A)) e)))
  · rw [v.up_reduce h l]
    rw [comp_assoc, e, shiftArr_add]
    (focus (rewrite [← shiftArr_comp, up_reduce]; rotate_left; exact Eq.trans (Eq.trans (tgt_shiftArr v (h - k) (v.reduce h A)) (congrArg (fun x => v.shift (h - k) x) (tgt_reduce v h A))) (Eq.symm (src_up v h k A)); try with_reducible rfl))
    (focus (rewrite [shiftArr_comp, ← comp_assoc, up_reduce, comp_assoc]; rotate_left; exact Eq.trans (tgt_incoming v (k - h) A) (Eq.symm (src_reduce v k A)); try with_reducible rfl))
    rw [← neg_sub l k, ← v.incoming_add (sub_nonneg.mpr le') (sub_nonneg.mpr le),
        sub_add_sub_cancel]
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Place
end
end

-- C03.Loc.RedPlus.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh.Place
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Arr Ob
variable {W : Coh} (v : W.Place)

def Place.Live (A : W.C.Ob) : Prop :=
  ∀ ⦃h⦄, 0 < h → v.red h A = 0 → A = 0
variable [W.Strict] {A B : W.C.Ob}

theorem Bundle.live (a : W.Bundle A) : v.Live A :=
  fun _ p e => by_contra fun n => v.red_ne_zero p a n e
namespace Place

theorem red_eq_zero_of_red_eq_zero {h} (p : 0 < h) (e : v.red h A = 0)
    {k} (q : 0 ≤ k) : v.red k A = 0 := by
  have iff (t) : v.red t A = 0 ↔ v.power t A = A.full := by
    rw [red_eq_quot, quot_eq_zero (v.power_le ..)]
  have mul (n : ℕ) : v.power (n*h) A = A.full := by
    induction n with
    | zero => rw [Nat.cast_zero, zero_mul, power_zero]
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, add_comm,
          v.power_add p.le (mul_nonneg (Nat.cast_nonneg n) p.le),
          ih, power_one_mul, (iff h).mp e]
  obtain ⟨n, hn⟩ := exists_nat_gt (k/h)
  rw [iff]
  apply le_antisymm (v.power_le ..)
  exact le_trans (mul n).ge (v.power_anti q ((div_lt_iff₀ p).mp hn).le A)

variable {v} in
theorem Local.live (a : v.Local A) : v.Live A := by
  intro h p e
  obtain ⟨_, k⟩ := a
  exact k.red_eq.symm.trans (v.red_eq_zero_of_red_eq_zero p e k.nonneg)

variable {v} in
theorem Live.roof_red (a : v.Live A) {h} (p : h ≠ 0) :
    W.roof (v.red h A) = (Sheet.Arr.comp (v.reduce h A) (W.roof A)) := by
  rcases p.lt_or_gt with n|p
  · (focus (rewrite [v.red_of_neg n, v.reduce_of_neg n, id_comp]; rotate_left; exact roof_tgt W A; try with_reducible rfl))
  by_cases z : A = 0
  · have k := v.killed_zero p.le
    (focus (rewrite [z, k.red_eq, k.reduce_eq, id_comp]; rotate_left; exact roof_tgt W 0; try with_reducible rfl))
  exact v.roof_red h (v.red_not_bundle p.le (fun e => z (a p e)))
variable (h : ℝ)

private theorem reduce_plus_aux (A B : W.C.Ob) :
    (Sheet.Arr.comp ((v.tape h).mulPlus A B) (v.reduce h ((Sheet.HasPlus.plus A B)))) =
      (Sheet.HasPlus.plus (v.reduce h A) (v.reduce h B)) := by
  (focus (rewrite [reduce, ← id_plus_id, mulPlus_nat_on (X := A) (Y := B)
    (by exact on_iff.mpr ⟨src_id A, tgt_id A⟩) (by exact on_iff.mpr ⟨src_id B, tgt_id B⟩) (v.tapeProj_on h),
    one_mulPlus, comp_id]; rotate_left; exact Eq.trans (src_plusP (v.tapeProj h * A.id) (v.tapeProj h * B.id)) (Eq.trans (congrArg (fun x => HasPlus.plus x (v.tapeProj h * B.id).src) (Eq.trans (src_mul (v.tapeProj h) A.id) (Eq.trans (Eq.trans (congrArg (fun x => x * A.id.src) (src_tapeProj v h)) (congrArg (fun x => 1 * x) (src_id A))) (one_mul A)))) (congrArg (fun x => HasPlus.plus A x) (Eq.trans (src_mul (v.tapeProj h) B.id) (Eq.trans (Eq.trans (congrArg (fun x => x * B.id.src) (src_tapeProj v h)) (congrArg (fun x => 1 * x) (src_id B))) (one_mul B))))); try with_reducible rfl))
  rfl

theorem tape_mulPlus (a : v.Live A) (b : v.Live B) :
    (v.tape h).mulPlus A B = (v.tape h * ((Sheet.HasPlus.plus A B))).id := by
  rcases lt_or_ge h 0 with n|p
  · rw [v.tape_of_neg n, one_mulPlus, one_mul]
  change (v.tape h).mulPlus A B = (v.red h ((Sheet.HasPlus.plus A B))).id
  have on : (Sheet.Arr.On ((v.tape h).mulPlus A B) (v.red h ((Sheet.HasPlus.plus A B))) ((Sheet.HasPlus.plus (v.red h A) (v.red h B)))) :=
    mulPlus_on ..
  apply W.compare on (iso_mulPlus ..)
  · have t := (v.tor_red p A).plus (v.tor_red p B)
    rw [t.eta_arr_zero on.tgt, on.src, (v.tor_red p _).eta]
    symm
    rw [eq_zero_iff_im (by exact on_iff.mpr ⟨src_id 0, tgt_id 0⟩), im_id, full_zero]
  · intro nb
    have ne : h ≠ 0 := by rintro rfl; simp at nb
    (focus (rewrite [v.roof_red h nb, ← comp_assoc, reduce_plus_aux,
      W.roof_plus A B, plus_comp_plus, W.roof_plus,
      ← a.roof_red ne, ← b.roof_red ne]; rotate_left; exact Eq.trans (roof_tgt W A) (Eq.symm (src_reduce v h A)); exact Eq.trans (roof_tgt W B) (Eq.symm (src_reduce v h B)); try with_reducible rfl))

theorem red_plus (a : v.Live A) (b : v.Live B) :
    v.red h ((Sheet.HasPlus.plus A B)) = (Sheet.HasPlus.plus (v.red h A) (v.red h B)) := by
  simpa only [red, tgt_id, tgt_mulPlus] using congrArg Arr.tgt (v.tape_mulPlus h a b).symm

private theorem tape_mulPlus_tgt (a : v.Live A) (b : v.Live B) :
    (v.tape h).mulPlus A B = ((Sheet.HasPlus.plus (v.tape h * A) (v.tape h * B))).id :=
  (v.tape_mulPlus h a b).trans (congrArg Ob.id (v.red_plus h a b))

theorem reduce_plus (a : v.Live A) (b : v.Live B) :
    v.reduce h ((Sheet.HasPlus.plus A B)) = (Sheet.HasPlus.plus (v.reduce h A) (v.reduce h B)) := by
  rw [← reduce_plus_aux, v.tape_mulPlus h a b]
  exact (id_comp (v.tgt_reduce h _)).symm

variable {v} in
theorem Live.plus (a : v.Live A) (b : v.Live B) : v.Live ((Sheet.HasPlus.plus A B)) := by
  have z (X Y : W.C.Ob) : (Sheet.HasPlus.plus X Y) = 0 ↔ X = 0 ∧ Y = 0 := by
    (focus (rewrite [← full_eq_bot, ← box_full_fullP, ← box_bot_botP X Y, box_inj,
      full_eq_bot, full_eq_bot]; rotate_left; exact le_refl X.full; exact le_refl Y.full; exact Cut.wt_bot_le X.full; exact Cut.wt_bot_le Y.full; try with_reducible rfl))
  intro k p e
  rw [v.red_plus k a b, z] at e
  exact (z ..).mpr ⟨a p e.1, b p e.2⟩

theorem redArr_fst (a : v.Live A) (b : v.Live B) :
    v.redArr h (A.fst B) = (v.red h A).fst (v.red h B) := by
  have e := (fst_mulPlus (v.tape h) A B).symm
  (focus (rewrite [v.tape_mulPlus_tgt h a b, comp_id] at e; rotate_left; exact src_fstP (v.tape h * A) (v.tape h * B); try with_reducible rfl))
  exact e

theorem redArr_snd (a : v.Live A) (b : v.Live B) :
    v.redArr h (A.snd B) = (v.red h A).snd (v.red h B) := by
  have e := (snd_mulPlus (v.tape h) A B).symm
  (focus (rewrite [v.tape_mulPlus_tgt h a b, comp_id] at e; rotate_left; exact src_sndP (v.tape h * A) (v.tape h * B); try with_reducible rfl))
  exact e

theorem redArr_inl (a : v.Live A) (b : v.Live B) :
    v.redArr h (A.inl B) = (v.red h A).inl (v.red h B) := by
  have e := (mulPlus_inl (v.tape h) A B)
  (focus (rewrite [v.tape_mulPlus h a b, id_comp] at e; rotate_left; exact Eq.trans (tgt_mul (v.tape h).id (A.inl B)) (Eq.trans (congrArg (fun x => x * (A.inl B).tgt) (tgt_id (v.tape h))) (congrArg (fun x => v.tape h * x) (tgt_inlP A B))); try with_reducible rfl))
  exact e

theorem redArr_inr (a : v.Live A) (b : v.Live B) :
    v.redArr h (A.inr B) = (v.red h A).inr (v.red h B) := by
  have e := (mulPlus_inr (v.tape h) A B)
  (focus (rewrite [v.tape_mulPlus h a b, id_comp] at e; rotate_left; exact Eq.trans (tgt_mul (v.tape h).id (A.inr B)) (Eq.trans (congrArg (fun x => x * (A.inr B).tgt) (tgt_id (v.tape h))) (congrArg (fun x => v.tape h * x) (tgt_inrP A B))); try with_reducible rfl))
  exact e
variable {f g : W.C.Arr}

theorem redArr_pair (a : v.Live f.tgt) (b : v.Live g.tgt) (s : f.src = g.src) :
    v.redArr h (f.pair g) = (v.redArr h f).pair (v.redArr h g) := by
  have e := mulPlus_pair (f := f) (g := g) rfl rfl (tgt_id (v.tape h)) s
  (focus (rewrite [v.tape_mulPlus h a b, id_comp] at e; rotate_left; exact Eq.trans (tgt_mul (v.tape h).id (f.pair g)) (Eq.trans (congrArg (fun x => x * (f.pair g).tgt) (tgt_id (v.tape h))) (congrArg (fun x => v.tape h * x) (tgt_pairP f g))); try with_reducible rfl))
  exact e

theorem redArr_copair (a : v.Live f.src) (b : v.Live g.src) (t : f.tgt = g.tgt) :
    v.redArr h (f.copair g) = (v.redArr h f).copair (v.redArr h g) := by
  have e := mul_copair (f := f) (g := g) rfl rfl (src_id (v.tape h)) t
  (focus (rewrite [v.tape_mulPlus_tgt h a b, comp_id] at e; rotate_left; exact Eq.trans (src_copairP ((v.tape h).id * f) ((v.tape h).id * g)) (Eq.trans (congrArg (fun x => HasPlus.plus x ((v.tape h).id * g).src) (Eq.trans (src_mul (v.tape h).id f) (congrArg (fun x => x * f.src) (src_id (v.tape h))))) (congrArg (fun x => HasPlus.plus (v.tape h * f.src) x) (Eq.trans (src_mul (v.tape h).id g) (congrArg (fun x => x * g.src) (src_id (v.tape h)))))); try with_reducible rfl))
  exact e

theorem redArr_plus (a : v.Live f.src) (b : v.Live g.src)
    (c : v.Live f.tgt) (d : v.Live g.tgt) :
    v.redArr h ((Sheet.HasPlus.plus f g)) = (Sheet.HasPlus.plus (v.redArr h f) (v.redArr h g)) := by
  have e := mulPlus_nat (v.tape h).id f g
  (focus (rewrite [tgt_id, src_id, v.tape_mulPlus h c d, v.tape_mulPlus_tgt h a b,
    id_comp, comp_id] at e; rotate_left; exact Eq.trans (src_plusP ((v.tape h).id * f) ((v.tape h).id * g)) (Eq.trans (congrArg (fun x => HasPlus.plus x ((v.tape h).id * g).src) (Eq.trans (src_mul (v.tape h).id f) (congrArg (fun x => x * f.src) (src_id (v.tape h))))) (congrArg (fun x => HasPlus.plus (v.tape h * f.src) x) (Eq.trans (src_mul (v.tape h).id g) (congrArg (fun x => x * g.src) (src_id (v.tape h)))))); exact Eq.trans (tgt_mul (v.tape h).id (HasPlus.plus f g)) (Eq.trans (congrArg (fun x => x * (HasPlus.plus f g).tgt) (tgt_id (v.tape h))) (congrArg (fun x => v.tape h * x) (tgt_plusP f g))); try with_reducible rfl))
  exact e

theorem map_reduce_graph (a : v.Live f.src) (b : v.Live f.tgt) :
    (v.reduce h ((Sheet.HasPlus.plus f.src f.tgt))).map f.graph = (v.redArr h f).graph := by
  (focus (rewrite [graph, ← v.im_redArr h, redArr_pair, redArr_id, graph, src_redArr]; rotate_left; exact Eq.mpr (congrArg (fun x => Live v x) (tgt_id f.src)) a; exact b; exact src_id f.src; exact Eq.trans (tgt_pairP f.src.id f) (congrArg (fun x => HasPlus.plus x f.tgt) (tgt_id f.src)); try with_reducible rfl))
end Place
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end

-- C03.Limit.PlaceArr.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Filter Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Ultra
open Sheet Filter Topology
variable {ι : Type*} [Small.{1} ι] [UPTheory]
variable {U : Ultrafilter ι} {W : ι → Coh} {V : Coh} {L : Ultra U W V}
variable {v : ∀ i, (W i).Place} {w : V.Place} (p : L.Lines v w)
variable {a b : L.BLink} {x y : L.TLink}
variable {f : ∀ i, (W i).C.Arr} {g : V.C.Arr} {h k s t l m u : ℝ}
section
variable [L.FractionLaws]

theorem TLink.Cut.shift [L.CutLaws] (t : ℝ) {A B} (c : x.Cut A B) :
    (p.shiftT t x).Cut (fun i => (v i).shiftCut t (A i)) (w.shiftCut t B) :=
  c.mulLeft _

theorem TLink.Arr.shift [L.ArrowLaws] (t : ℝ) (c : x.Arr y f g) :
    (p.shiftT t x).Arr (p.shiftT t y) (fun i => (v i).shiftArr t (f i)) (w.shiftArr t g) :=
  c.mulLeft (BLink.Arr.id _)
end
variable [∀ i, (W i).Strict] [V.Strict]

theorem BLink.Arr.shift (t : ℝ) (c : a.Arr b f g) :
    (p.shift t a).Arr (p.shift t b) (fun i => (v i).shiftArr t (f i)) (w.shiftArr t g) :=
  (BLink.Arr.id _).mul c
section
variable [L.BundleLaws]

theorem Lines.arr_step (e : s ≤ t) (a : L.BLink) :
    (p.shift s a).Arr (p.shift t a)
      (fun i => (v i).step s t (a.src i)) (w.step s t a.tgt) :=
  (BLink.Arr.incl (p.line s) (p.line t) rfl (.of_forall fun i => (v i).mono e)).mul
    (BLink.Arr.id a)

theorem Lines.arr_incoming (hh : 0 ≤ h) (a : L.BLink) :
    (p.shift (-h) a).Arr a
      (fun i => (v i).incoming h (a.src i)) (w.incoming h a.tgt) := by
  have k := p.arr_step (neg_nonpos.mpr hh) a
  simpa only [Lines.shift_zero, Place.step, Place.zero, Place.incoming] using k

theorem Lines.arr_outgoing (hh : 0 ≤ h) (a : L.BLink) :
    a.Arr (p.shift h a)
      (fun i => (v i).outgoing h (a.src i)) (w.outgoing h a.tgt) := by
  simpa only [Lines.shift_zero, Place.step, Place.zero, Place.outgoing] using p.arr_step hh a
end
variable [L.FractionLaws]

theorem BLink.Arr.red [L.CutLaws] (hh : 0 ≤ h) (c : a.Arr b f g) :
    (p.red hh a).Arr (p.red hh b)
      (fun i => (v i).redArr h (f i)) (w.redArr h g) :=
  TLink.Arr.square c
    (c.host.mono fun i hi => ⟨(v i).redArr_on h hi, (v i).redArr_reduce h hi⟩)
    (w.redArr_on h c.on) (w.redArr_reduce h c.on)

theorem BLink.Arr.win [L.CutLaws] [L.ArrowLaws] (e : l ≤ u) (c : a.Arr b f g) :
    (p.win e a).Arr (p.win e b)
      (fun i => (v i).winArr l u (f i)) (w.winArr l u g) :=
  (c.red p (sub_nonneg.mpr e)).shift p u
namespace Lines
section
variable [L.CutLaws]

theorem arr_down (hh : 0 ≤ h) (e : h ≤ k) (a : L.BLink) :
    (p.red (hh.trans e) a).Arr (p.red hh a)
      (fun i => (v i).down k h (a.src i)) (w.down k h a.tgt) := by
  refine TLink.Arr.square (BLink.Arr.id a) (.of_forall fun i =>
    ⟨(v i).down_on hh e _, ?_⟩) (w.down_on hh e _) ?_
  · rw [p_red,p_red,(v i).down_reduce hh e, Sheet.Arr.comp_id ((v i).src_reduce ..)]
  · rw [q_red,q_red,w.down_reduce hh e, Sheet.Arr.comp_id (w.src_reduce ..)]

theorem arr_up [L.BundleLaws] (hh : 0 ≤ h) (e : h ≤ k) (a : L.BLink) :
    (p.shiftT (h-k) (p.red hh a)).Arr (p.red (hh.trans e) a)
      (fun i => (v i).up h k (a.src i)) (w.up h k a.tgt) := by
  have c := p.arr_incoming (sub_nonneg.mpr e) a
  rw [neg_sub] at c
  exact TLink.Arr.square c
    (.of_forall fun i => ⟨(v i).up_on .., (v i).up_reduce ..⟩)
    (w.up_on ..) (w.up_reduce ..)

theorem arr_winDown [L.ArrowLaws] (e : l ≤ m) (j : m ≤ u) (a : L.BLink) :
    (p.win (e.trans j) a).Arr (p.win j a)
      (fun i => (v i).winDown l m u (a.src i)) (w.winDown l m u a.tgt) :=
  (p.arr_down (sub_nonneg.mpr j) (sub_le_sub_left e u) a).shift p u

theorem arr_winUp [L.ArrowLaws] [L.BundleLaws] (e : l ≤ m) (j : m ≤ u) (a : L.BLink) :
    (p.win e a).Arr (p.win (e.trans j) a)
      (fun i => (v i).winUp l m u (a.src i)) (w.winUp l m u a.tgt) := by
  have c := (p.arr_up (sub_nonneg.mpr e) (sub_le_sub_right j l) a).shift p u
  rw [← p.shiftT_add, show u + (m-l - (u-l)) = m by abel] at c
  exact c
end

theorem red_mul (hh : 0 ≤ h) (a b : L.BLink) :
    p.red hh (a * b) = (p.red hh a).mulRight b :=
  TLink.ext (funext fun i => (v i).red_mul h _ _) (w.red_mul h _ _) rfl
    (funext fun i => (v i).reduce_mul h _ _) (w.reduce_mul h _ _)

theorem mul_red (hh : 0 ≤ h) (a b : L.BLink) :
    p.red hh (a * b) = (p.red hh b).mulLeft a :=
  TLink.ext (funext fun i => (v i).mul_red h _ _) (w.mul_red h _ _) rfl
    (funext fun i => (v i).mul_reduce h _ _) (w.mul_reduce h _ _)

theorem red_mul_red (hh : 0 ≤ h) (a b : L.BLink) :
    p.red hh a * p.red hh b = p.red hh (a * b) :=
  TLink.ext (funext fun i => (v i).red_mul_red h _ _) (w.red_mul_red h _ _) rfl
    (funext fun i => (v i).reduce_mul_reduce h _ _) (w.reduce_mul_reduce h _ _)

theorem red_mul_red_min (hh : 0 ≤ h) (hk : 0 ≤ k) (a b : L.BLink) :
    p.red hh a * p.red hk b = p.red (le_min hh hk) (a * b) :=
  TLink.ext (funext fun i => (v i).red_mul_red_min hh hk _ _) (w.red_mul_red_min hh hk _ _) rfl
    (funext fun i => (v i).reduce_mul_reduce_min hh hk _ _) (w.reduce_mul_reduce_min hh hk _ _)

theorem red_shift (hh : 0 ≤ h) {v' w'} (q : L.Lines v' w') (t : ℝ) (a : L.BLink) :
    p.red hh (q.shift t a) = q.shiftT t (p.red hh a) :=
  p.mul_red hh _ _

theorem red_plus [L.CutLaws] (hh : 0 ≤ h) (a b : L.BLink) :
    (p.red hh (a.plus b)).Same ((p.red hh a).plus (p.red hh b)) :=
  TLink.Same.of_pres (.refl _)
    ((a.bundle_src.and b.bundle_src).mono fun i ⟨ha,hb⟩ =>
      (v i).reduce_plus h (ha.live _) (hb.live _))
    (w.reduce_plus h (a.bundle_tgt.live _) (b.bundle_tgt.live _))

theorem red_plus_eq (hh : 0 ≤ h) (ha : ∀ i, (W i).Bundle (a.src i))
    (hb : ∀ i, (W i).Bundle (b.src i)) :
    p.red hh (a.plus b) = (p.red hh a).plus (p.red hh b) :=
  TLink.ext (funext fun i => (v i).red_plus h ((ha i).live _) ((hb i).live _))
    (w.red_plus h (a.bundle_tgt.live _) (b.bundle_tgt.live _)) rfl
    (funext fun i => (v i).reduce_plus h ((ha i).live _) ((hb i).live _))
    (w.reduce_plus h (a.bundle_tgt.live _) (b.bundle_tgt.live _))
end Lines

theorem Lines.win_surj [L.PlaceLaws] (e : l ≤ u) (a : L.BLink)
    {B} (hB : B ≤ (p.win e a).tgt.full) :
    ∃ A, (p.win e a).Cut A B := by
  rw [win, ← p.red_shift] at hB ⊢
  exact p.red_surj _ _ hB
omit [∀ i, (W i).Strict] [V.Strict]
variable [L.CutLaws]

theorem BLink.Same.red (hh : 0 ≤ h) (s : a.Same b) : (p.red hh a).Same (p.red hh b) :=
  TLink.Same.of_pres s (s.src.mono fun i hi => congrArg ((v i).reduce h) hi)
    (congrArg (w.reduce h) s.tgt)

theorem Lines.winSpec_reg [L.PlaceLaws] (e : l ≤ u) (a : L.BLink) {X Y}
    (c : a.g.Cut X Y) (d : ∀ᶠ i in U, (v i).Dom (a.src i) (X i)) (r : V.Reg a.tgt Y) :
    (p.win e a).Cut
      (fun i => (v i).winSpec l u (a.src i) (X i)) (w.winSpec l u a.tgt Y) :=
  (p.spec_reg (sub_nonneg.mpr e) a c d r).shift p u

theorem Specializes.winSpec (q : L.Specializes v w) (e : l ≤ u)
    (a : L.BLink) {X Y} (c : a.g.Cut X Y) :
    (q.toLines.win e a).Cut
      (fun i => (v i).winSpec l u (a.src i) (X i)) (w.winSpec l u a.tgt Y) :=
  (q.spec (sub_nonneg.mpr e) a c).shift q.toLines u
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Ultra
end
end
end

-- C03.Limit.Interval.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Filter Conjectures.Bsd.SeedC03.Coh.Reg
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Filter Topology
namespace Reg
variable {W : Coh} [W.Strict] {A B : W.C.Ob} {X : W.G.Cut}

theorem below_pre_of (h : W.Reg A X) (i : W.Integral B A ((W.η.ob A).incl X)) :
    W.Below B (W.pre A X) := by
  constructor
  rw [← h.integral_incl_comp i.on.src.symm, Arr.comp_id i.on.src]
  exact i

theorem post_below_of (h : W.Reg A X) (i : W.Integral A B ((W.η.ob A).proj X)) :
    W.Below (W.post A X) B := by
  constructor
  rw [← h.integral_comp_proj h.eta_post, Arr.id_comp h.eta_post.symm]
  exact i
end Reg
namespace Ultra.BLink
variable {ι : Type*} [Small.{1} ι] [UPTheory]
variable {U : Ultrafilter ι} {W : ι → Coh} {V : Coh} {L : Ultra U W V}
variable {a b : L.BLink} {xs ys : ∀ i, (W i).G.Cut} {x y : V.G.Cut}
namespace Recover
variable (h : a.Recover xs x)
include h

theorem incl :
    (a.g.sub xs).Arr a.g (fun i => ((W i).η.ob (a.src i)).incl (xs i))
      ((V.η.ob a.tgt).incl x) := by
  rw [← h.cut.eq, a.eta_tgt]
  exact (Sheet.Map.UPLink.Arr.incl a.g xs).congr
    (a.eta_src.mono fun _ hi => by rw [hi])

theorem projG :
    a.g.Arr (a.g.quot xs) (fun i => ((W i).η.ob (a.src i)).proj (xs i))
      ((V.η.ob a.tgt).proj x) := by
  rw [← h.cut.eq, a.eta_tgt]
  exact (Sheet.Map.UPLink.Arr.proj a.g xs).congr
    (a.eta_src.mono fun _ hi => by rw [hi])
variable [∀ i, (W i).Strict] [V.Strict] [L.BundleLaws]

theorem pass_pre :
    L.Pass (fun i => (W i).pre (a.src i) (xs i)) (a.g.sub xs) (V.pre a.tgt x) := by
  let b := L.mkBLink h.adm_pre (a.g.sub xs) (by
    filter_upwards [h.ev, a.eta_src] with i hi he
    rw [hi.eta_pre, he]; rfl)
  have below : V.Below b.tgt (V.pre a.tgt x) :=
    h.reg.below_pre_of (b.integral a h.incl (h.ev.mono fun _ hi => hi.integral_incl))
  have d : V.d b.tgt = V.deg a.tgt x :=
    tendsto_nhds_unique b.d (h.lim.congr' (h.ev.mono fun _ hi => hi.d_pre.symm))
  rw [← below.eq_of_d (by rw [h.reg.d_pre, d])]
  exact b.pass

theorem pass_post :
    L.Pass (fun i => (W i).post (a.src i) (xs i)) (a.g.quot xs) (V.post a.tgt x) := by
  let b := L.mkBLink h.adm_post (a.g.quot xs) (by
    filter_upwards [h.ev, a.eta_src] with i hi he
    rw [hi.eta_post, he]; rfl)
  have below : V.Below (V.post a.tgt x) b.tgt :=
    h.reg.post_below_of (a.integral b h.projG (h.ev.mono fun _ hi => hi.integral_proj))
  have d : V.d b.tgt = V.d a.tgt - V.deg a.tgt x :=
    tendsto_nhds_unique b.d ((a.d.sub h.lim).congr' (h.ev.mono fun _ hi => hi.d_post.symm))
  rw [below.eq_of_d (by rw [h.reg.d_post, d])]
  exact b.pass

def pre : L.BLink := ⟨_,_,_,h.pass_pre⟩

def post : L.BLink := ⟨_,_,_,h.pass_post⟩

@[simp] theorem src_pre : h.pre.src = fun i => (W i).pre (a.src i) (xs i) := rfl

@[simp] theorem tgt_pre : h.pre.tgt = V.pre a.tgt x := rfl

@[simp] theorem g_pre : h.pre.g = a.g.sub xs := rfl

@[simp] theorem src_post : h.post.src = fun i => (W i).post (a.src i) (xs i) := rfl

@[simp] theorem tgt_post : h.post.tgt = V.post a.tgt x := rfl

@[simp] theorem g_post : h.post.g = a.g.quot xs := rfl

theorem inc :
    h.pre.Arr a (fun i => (W i).inc (a.src i) (xs i)) (V.inc a.tgt x) where
  host := .of_forall fun _ => inc_on ..
  on := inc_on ..
  eta := by
    rw [h.reg.eta_inc]
    exact h.incl.congr (h.ev.mono fun _ hi => hi.eta_inc.symm)

theorem proj :
    a.Arr h.post (fun i => (W i).proj (a.src i) (xs i)) (V.proj a.tgt x) where
  host := .of_forall fun _ => proj_on ..
  on := proj_on ..
  eta := by
    rw [h.reg.eta_proj]
    exact h.projG.congr (h.ev.mono fun _ hi => hi.eta_proj.symm)

theorem incl_map (k : h.pre.Recover ys y) :
    a.Recover
      (fun i => (((W i).η.ob (a.src i)).incl (xs i)).map (ys i))
      (((V.η.ob a.tgt).incl x).map y) where
  cut := h.incl.map k.cut
  reg := h.reg.reg_incl_map k.reg
  ev := (h.ev.and k.ev).mono fun _ hi => hi.1.reg_incl_map hi.2
  lim := by
    rw [h.reg.deg_incl_map k.reg]
    exact k.lim.congr' ((h.ev.and k.ev).mono fun _ hi => (hi.1.deg_incl_map hi.2).symm)

theorem proj_comap (k : h.post.Recover ys y) :
    a.Recover
      (fun i => (((W i).η.ob (a.src i)).proj (xs i)).comap (ys i))
      (((V.η.ob a.tgt).proj x).comap y) where
  cut := h.projG.comap k.cut
  reg := h.reg.reg_proj_comap k.reg
  ev := (h.ev.and k.ev).mono fun _ hi => hi.1.reg_proj_comap hi.2
  lim := by
    rw [h.reg.deg_proj_comap k.reg]
    exact (h.lim.add k.lim).congr'
      ((h.ev.and k.ev).mono fun _ hi => (hi.1.deg_proj_comap hi.2).symm)

theorem incl_comap (k : a.Recover ys y) (le : y ≤ x) :
    h.pre.Recover
      (fun i => (((W i).η.ob (a.src i)).incl (xs i)).comap (ys i))
      (((V.η.ob a.tgt).incl x).comap y) where
  cut := h.incl.comap k.cut
  reg := h.reg.reg_incl_comap k.reg
  ev := (h.ev.and k.ev).mono fun _ hi => hi.1.reg_incl_comap hi.2
  lim := by
    rw [tgt_pre, h.reg.deg_incl_comap k.reg le]
    have z : a.Recover (xs ⊓ ys) y := (inf_comm ys xs) ▸ (k.inf_sup h le).1
    exact z.lim.congr'
      ((h.ev.and k.ev).mono fun _ hi => (hi.1.deg_incl_comap_inf hi.2).symm)

theorem proj_map (k : a.Recover ys y) (le : x ≤ y) :
    h.post.Recover
      (fun i => (((W i).η.ob (a.src i)).proj (xs i)).map (ys i))
      (((V.η.ob a.tgt).proj x).map y) where
  cut := h.projG.map k.cut
  reg := h.reg.reg_proj_map k.reg
  ev := (h.ev.and k.ev).mono fun _ hi => hi.1.reg_proj_map hi.2
  lim := by
    rw [tgt_post, h.reg.deg_proj_map k.reg le]
    exact ((h.inf_sup k le).2.lim.sub h.lim).congr'
      ((h.ev.and k.ev).mono fun _ hi => (hi.1.deg_proj_map_sup hi.2).symm)
end Recover
namespace Arr
variable [∀ i, (W i).Strict] [V.Strict] [L.BundleLaws]
variable {f : ∀ i, (W i).C.Arr} {g : V.C.Arr}
variable (p : a.Arr b f g) (hx : a.Recover xs x) (hy : b.Recover ys y)
variable (le : ∀ᶠ i in U, ((W i).η.arr (f i)).map (xs i) ≤ ys i)
include p le

theorem preMap : hx.pre.Arr hy.pre
    (fun i => (W i).preMap (f i) (xs i) (ys i)) (V.preMap g x y) where
  host := p.host.mono fun i hi => (W i).preMap_on hi _ _
  on := V.preMap_on p.on _ _
  eta := by
    have le' := b.valCone.le (p.eta.map hx.cut) hy.cut le
    rw [V.eta_preMap p.on hx.reg hy.reg le']
    have h := p.eta.subMap le
    rw [hx.cut.eq, hy.cut.eq] at h
    apply h.congr
    filter_upwards [p.host, hx.ev, hy.ev, le] with i pi xi yi li using
      ((W i).eta_preMap pi xi yi li).symm

theorem postMap : hx.post.Arr hy.post
    (fun i => (W i).postMap (f i) (xs i) (ys i)) (V.postMap g x y) where
  host := p.host.mono fun i hi => (W i).postMap_on hi _ _
  on := V.postMap_on p.on _ _
  eta := by
    have le' := b.valCone.le (p.eta.map hx.cut) hy.cut le
    rw [V.eta_postMap p.on hx.reg hy.reg le']
    have h := p.eta.quotMap le
    rw [hx.cut.eq, hy.cut.eq] at h
    apply h.congr
    filter_upwards [p.host, hx.ev, hy.ev, le] with i pi xi yi li using
      ((W i).eta_postMap pi xi yi li).symm
end Arr
end Ultra.BLink
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end
end

-- C03.Limit.Span.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Filter Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Ultra
open Sheet Filter Topology
variable {ι : Type*} [Small.{1} ι] [UPTheory]
variable {U : Ultrafilter ι} {W : ι → Coh} {V : Coh} {L : Ultra U W V}
variable [L.BundleLaws] [∀ i, (W i).Strict] [V.Strict]

omit [UPTheory] in
private theorem projections {S : Sheet} [S.Reg] {A B : S.Ob} {f i : S.Arr}
    (on : (Sheet.Arr.On f A B)) (t : i.tgt = (Sheet.HasPlus.plus A B)) (m : i.Mono) (e : i.im = f.graph) :
    ((Sheet.Arr.comp (A.fst B) i)).Iso ∧ (Sheet.Arr.comp f (((Sheet.Arr.comp (A.fst B) i)))) = (Sheet.Arr.comp (A.snd B) i) := by
  rw [Arr.graph, on.src] at e
  have n : (A.id.pair f).Mono := A.mono_id.pair_left f
  have ti : i.tgt = (A.id.pair f).tgt := by exact Eq.trans t (Eq.symm (Eq.trans (Arr.tgt_pairP A.id f) (Eq.trans (congrArg (fun x => HasPlus.plus x f.tgt) (Ob.tgt_id A)) (congrArg (fun x => HasPlus.plus A x) (Arr.on_iff.mp on).right))))
  rw [← Arr.comp_into n ti e.le]
  constructor
  · (focus (rewrite [← Arr.comp_assoc, Arr.fst_comp_pairP, Arr.id_comp]; rotate_left; exact Eq.trans (Arr.tgt_into i (A.id.pair f)) (Eq.trans (Arr.src_pair A.id f) (Ob.src_id A)); exact Ob.tgt_id A; exact (Arr.on_iff.mp on).right; try with_reducible rfl))
    exact Arr.iso_into m n ti e
  · (focus (rewrite [← Arr.comp_assoc (g := A.id.pair f),
      Arr.fst_comp_pairP, Arr.id_comp, ← Arr.comp_assoc (g := A.id.pair f), Arr.snd_comp_pair]; rotate_left; exact Ob.tgt_id A; exact (Arr.on_iff.mp on).right; exact Eq.trans (Ob.src_id A) (Eq.symm (Arr.on_iff.mp on).left); exact Eq.trans (Arr.tgt_into i (A.id.pair f)) (Eq.trans (Arr.src_pair A.id f) (Ob.src_id A)); exact Ob.tgt_id A; exact (Arr.on_iff.mp on).right; try with_reducible rfl))

theorem BLink.span (a b : L.BLink) {f} (on : (Sheet.Arr.On f a.tgt b.tgt)) :
    ∃ c : L.BLink, ∃ g g' h, c.Arr a g g' ∧ c.Arr b h ((Sheet.Arr.comp f g')) ∧ g'.Iso := by
  have r := V.reg_graph on a.bundle_tgt b.bundle_tgt
  obtain ⟨X, k⟩ := (a.plus b).exists_recover r
  have p := projections on (V.tgt_inc ..) (V.mono_inc ..)
    (r.im_inc.trans (V.sat_graph on b.bundle_tgt))
  exact ⟨k.pre, _, _, _, (BLink.Arr.fst a b).comp k.inc,
    p.2.symm ▸ (BLink.Arr.snd a b).comp k.inc, p.1⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Ultra
end
end

-- C03.Coh.Wt.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh

theorem Host.of_le {W : Coh} {A X} (b : W.Bundle A) (h : X ≤ (W.η.ob A).full) :
    W.Host A X :=
  ⟨b, h⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end

-- Cat.LocLen.Defs.lean
section
section
noncomputable section
open Set Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.LocLen
open Conjectures.Bsd.SeedC03.Sheet.LocLen.Local
open Conjectures.Bsd.SeedC03.Sheet.LocLen.Dom
open Conjectures.Bsd.SeedC03.Sheet.Length
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
namespace LocLen
variable {C : Sheet} (ℓ : C.LocLen) {U V : C.Cut}

instance : CoeFun C.LocLen (fun _ => C.Cut → ℝ) := ⟨eval⟩
namespace Local
variable {ℓ}
end Local
@[simp] alias local_sup_iffPort := Conjectures.Bsd.SeedC03.Sheet.LocLen.local_sup_iff
variable {ℓ}
namespace Dom

instance : CoeOut ℓ.Dom C.Cut := ⟨val⟩

instance : Lattice ℓ.Dom where
  __ := PartialOrder.lift val (fun _ _ => Dom.ext)
  inf x y := ⟨x.val ⊓ y.val, x.isLocal.inf_left⟩
  sup x y := ⟨x.val ⊔ y.val, x.isLocal.sup y.isLocal⟩
  inf_le_left x y := @inf_le_left _ _ x.val y.val
  inf_le_right x y := @inf_le_right _ _ x.val y.val
  le_sup_left x y := @le_sup_left _ _ x.val y.val
  le_sup_right x y := @le_sup_right _ _ x.val y.val
  le_inf x y z := @le_inf _ _ x.val y.val z.val
  sup_le x y z := @sup_le _ _ x.val y.val z.val

instance : OrderBot ℓ.Dom where
  bot := ⟨⊥, ℓ.local_bot⟩
  bot_le x := bot_le (a := x.val)
@[simp] alias val_botPort := Conjectures.Bsd.SeedC03.Sheet.LocLen.Dom.val_bot
@[simp] alias val_infPort := Conjectures.Bsd.SeedC03.Sheet.LocLen.Dom.val_inf
@[simp] alias val_supPort := Conjectures.Bsd.SeedC03.Sheet.LocLen.Dom.val_sup

instance : ValLat ℓ.Dom where
  len x := ℓ x.val
  len_mono x y := ℓ.mono (U := x.val) y.isLocal
  len_val x y := ℓ.val x.isLocal y.isLocal

instance [ℓ.Strict] : Conjectures.Bsd.SeedC03.HeckeWeil.AR.Strict ℓ.Dom :=
  ⟨fun {x y} => Strict.strict (U := x.val) y.isLocal⟩

instance : PseudoMetricSpace ℓ.Dom where
  dist := Conjectures.Bsd.SeedC03.HeckeWeil.AR.d1
  dist_self := d1_self
  dist_comm := d1_comm
  dist_triangle := d1_triangle

instance [ℓ.Strict] : MetricSpace ℓ.Dom where
  eq_of_dist_eq_zero := d1_eq_zero.mp

instance [ℓ.Strict] : SortMetric ℓ.Dom := rankSortMetric _ (fun _ _ => rfl)

instance [ℓ.Strict] : OrderClosedTopology ℓ.Dom := SortMetric.closed
@[simp] alias len_botPort := Conjectures.Bsd.SeedC03.Sheet.LocLen.Dom.len_bot

instance (x : ℓ.Dom) : ValLat (Iic x) where
  len y := len (y : ℓ.Dom)
  len_mono _ _ h := len_mono h
  len_val y z := len_val (y : ℓ.Dom) z
end Dom
variable (ℓ)
variable {ℓ}

instance [ℓ.Strict] (x : ℓ.Dom) [Fact (ℓ.CompleteOn x.val)] : RankLat (Iic x) :=
  have : CompleteSpace (Iic x) :=
    (Fact.out (p := ℓ.CompleteOn x.val)).complete.completeSpace_coe
  RankLat.of _ Dom.len_bot (fun _ _ => rfl)
end LocLen
namespace Length
variable {C : Sheet} [C.Length]

instance [C.Ranked] : (loc C).Strict := ⟨fun _ h => strictMono_len h⟩
@[simp] alias loc_localPort := Conjectures.Bsd.SeedC03.Sheet.Length.loc_local
@[simp] alias loc_applyPort := Conjectures.Bsd.SeedC03.Sheet.Length.loc_apply
@[simp] alias loc_objPort := Conjectures.Bsd.SeedC03.Sheet.Length.loc_obj
@[simp] alias loc_arrPort := Conjectures.Bsd.SeedC03.Sheet.Length.loc_arr
@[simp] alias loc_gapPort := Conjectures.Bsd.SeedC03.Sheet.Length.loc_gap
@[simp] alias loc_d1Port := Conjectures.Bsd.SeedC03.Sheet.Length.loc_d1
end Length
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- Cat.LocLen.Charge.lean
section
section
noncomputable section
open Set Filter
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Charge
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Charge
variable {C : Sheet} {q : C.Charge} {U V : C.Cut}

@[simp] theorem strict_bot (q : C.Charge) : q.Strict ⊥ :=
  fun _ _ _ hy h => (not_lt_bot (h.trans_le hy)).elim
namespace Strict

theorem of_le (h : q.Strict V) (le : U ≤ V) : q.Strict U :=
  StrictMonoOn.mono h (Iic_subset_Iic.mpr le)

theorem mono_lt (h : q.Strict U) {x y : C.Cut} (hy : y ≤ U) (hxy : x < y) :
    q x < q y :=
  h (hxy.le.trans hy) hy hxy

theorem mono_le (h : q.Strict U) {x y : C.Cut} (hy : y ≤ U) (hxy : x ≤ y) :
    q x ≤ q y :=
  StrictMonoOn.monotoneOn h (hxy.trans hy) hy hxy

theorem of_strictMonoOn (h : q.Strict U) (le : U ≤ V)
    (h' : StrictMonoOn q (Icc U V)) : q.Strict V := by
  intro x hx y hy hxy
  rw [← add_lt_add_iff_right (q U), ← q.val x, ← q.val y]
  have hxs : x ⊔ U ∈ Icc U V := ⟨le_sup_right, sup_le hx le⟩
  have hys : y ⊔ U ∈ Icc U V := ⟨le_sup_right, sup_le hy le⟩
  rcases (show x ⊓ U ≤ y ⊓ U from inf_le_inf_right _ hxy.le).eq_or_lt with eq|lt
  · rw [eq]
    exact add_lt_add_right (h' hxs hys (sup_lt_sup_of_lt_of_inf_le_inf hxy eq.ge)) _
  · exact add_lt_add_of_lt_of_le (h.mono_lt inf_le_right lt)
      (h'.monotoneOn hxs hys (sup_le_sup_right hxy.le U))

theorem sup (hu : q.Strict U) (hv : q.Strict V) : q.Strict (U ⊔ V) := by
  apply hv.of_strictMonoOn le_sup_right
  intro x hx y hy hxy
  rw [← add_lt_add_iff_left (q U), ← q.val U x, ← q.val U y,
      show U ⊔ x = U ⊔ V from le_antisymm (sup_le le_sup_left hx.2) (sup_le_sup le_rfl hx.1),
      show U ⊔ y = U ⊔ V from le_antisymm (sup_le le_sup_left hy.2) (sup_le_sup le_rfl hy.1)]
  exact add_lt_add_left (hu.mono_lt inf_le_left (inf_strictMonoOn_Icc_sup hx hy hxy)) _

theorem map (hU : q.Strict U) (f : C.Arr) : q.Strict (f.map U) := by
  intro x hx y hy hxy
  rw [← add_lt_add_iff_right (q (U ⊓ f.ker))]
  have heq (z) (hz : z ≤ f.map U) : q z + q (U ⊓ f.ker) = q (U ⊓ f.comap z) := by
    have h := q.map f (inf_le_right.trans (f.comap_le_full z) (a := U ⊓ f.comap z))
    rwa [f.map_inf_comap, inf_eq_right.mpr hz, inf_assoc, inf_eq_right.mpr (f.ker_le_comap _)] at h
  rw [heq x hx, heq y hy]
  apply hU.mono_lt inf_le_left
  refine lt_of_le_of_ne (inf_le_inf le_rfl (f.comap_mono hxy.le)) (fun e => hxy.ne ?_)
  have e' := congrArg f.map e
  rwa [f.map_inf_comap, f.map_inf_comap, inf_eq_right.mpr hx, inf_eq_right.mpr hy] at e'

theorem comap_of_ker (hU : q.Strict U) {f : C.Arr} (hf : q.Strict f.ker) :
    q.Strict (f.comap U) := by
  apply hf.of_strictMonoOn (f.ker_le_comap _)
  intro x hx y hy hxy
  have hx' := hx.2.trans (f.comap_le_full U)
  have hy' := hy.2.trans (f.comap_le_full U)
  rw [← q.map f hx', ← q.map f hy', inf_eq_right.mpr hx.1, inf_eq_right.mpr hy.1]
  apply add_lt_add_left
  apply hU.mono_lt ((Arr.map_le_iff_le_comap hy').mpr hy.2)
  refine lt_of_le_of_ne (f.map_mono hxy.le) (fun e => hxy.ne ?_)
  have e' := congrArg f.comap e
  rwa [Arr.comap_map_of_le hx.1 hx', Arr.comap_map_of_le hy.1 hy'] at e'

theorem comap (hU : q.Strict U) {f : C.Arr} (hf : f.Mono) : q.Strict (f.comap U) :=
  hU.comap_of_ker (hf.symm ▸ q.strict_bot)
end Strict

def loc (q : C.Charge) : C.LocLen where
  eval := q
  Local := q.Strict
  local_bot := q.strict_bot
  local_mono := Strict.of_le
  local_sup := Strict.sup
  local_map _ := fun h => h.map _
  local_comap _ := fun hf h => h.comap hf
  zero := q.zero
  mono h := h.mono_le le_rfl
  val _ _ := q.val _ _
  map f _ _ := q.map f

theorem loc_local : q.loc.Local U ↔ q.Strict U := Iff.rfl

theorem loc_apply : q.loc U = q U := rfl

theorem loc_gap : q.loc.gap U V = q.gap U V := rfl

theorem loc_d1 : q.loc.d1 U V = q.d1 U V := rfl

instance : q.loc.Strict := ⟨fun h => (loc_local.mp h).mono_lt le_rfl⟩

theorem CompleteOn.loc (h : q.CompleteOn U) : q.loc.CompleteOn U where
  isLocal := loc_local.mpr h.strict
  complete := by
    apply completeSpace_coe_iff_isComplete.mp
    apply Metric.complete_of_cauchySeq_tendsto
    intro a ha
    obtain ⟨x,hx,h'⟩ := h.complete (fun n => (a n).val.val) (fun n => (a n).2)
      (Metric.cauchySeq_iff.mp ha)
    exact ⟨⟨⟨x,loc_local.mpr (h.strict.of_le hx)⟩,hx⟩,
      tendsto_iff_dist_tendsto_zero.mpr h'⟩

theorem loc_completeOn : q.loc.CompleteOn U ↔ q.CompleteOn U := by
  refine ⟨fun h => ⟨loc_local.mp h.isLocal, ?_⟩, CompleteOn.loc⟩
  intro a ha ha'
  let seq n : q.loc.Dom := ⟨_,h.isLocal.of_le (ha n)⟩
  have hc : CauchySeq seq := Metric.cauchySeq_iff.mpr ha'
  obtain ⟨x,hx,h⟩ := h.complete _ hc (le_principal_iff.mpr
    (show ∀ᶠ n in atTop, seq n ≤ (⟨_,h.isLocal⟩ : q.loc.Dom) from .of_forall ha))
  exact ⟨x.val, hx, tendsto_iff_dist_tendsto_zero.mp h⟩

theorem CompleteOn.of_le (h : q.CompleteOn V) (le : U ≤ V) : q.CompleteOn U :=
  loc_completeOn.mp (h.loc.of_le le)

theorem strict_full_iff (f : C.Arr) :
    q.Strict f.src.full ↔ q.Strict f.ker ∧ q.Strict f.im := by
  refine ⟨fun h => ⟨h.of_le f.ker_le_full, h.map f⟩, ?_⟩
  rintro ⟨hk,hi⟩
  rw [← f.comap_im]
  exact hi.comap_of_ker hk

theorem strict_of_shortExact {f g : C.Arr} (h : ShortExact f g) :
    q.Strict g.src.full ↔ q.Strict f.src.full ∧ q.Strict g.tgt.full := by
  rw [strict_full_iff g, strict_full_iff f, h.mono, h.epi, ← h.eq]
  simp only [strict_bot, true_and]
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Charge
end
end
end

-- C03.Loc.Spec.Basic.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh.Place
open Conjectures.Bsd.SeedC03.Coh.Place.Dom
open Conjectures.Bsd.SeedC03.Coh.Reg
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Ob Arr Cut Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {W : Coh} [W.Strict] {A B : W.C.Ob} {X Y : W.G.Cut} {U : W.C.Cut} {f : W.C.Arr}
  {h k : ℝ} {v : W.Place}
namespace Place.Dom

theorem inf (a : v.Dom A X) (b : v.Dom A Y) : v.Dom A (X ⊓ Y) :=
  ⟨⟨a.bundle, inf_le_left.trans a.le⟩, by
    by_cases e : v.Extended
    · exact .inl e
    · exact .inr ((a.ok.resolve_left e).inf (b.ok.resolve_left e))⟩

theorem sup (a : v.Dom A X) (b : v.Dom A Y) : v.Dom A (X ⊔ Y) :=
  ⟨⟨a.bundle, sup_le a.le b.le⟩, by
    by_cases e : v.Extended
    · exact .inl e
    · exact .inr ((a.ok.resolve_left e).sup (b.ok.resolve_left e))⟩

theorem mul (a : v.Dom A X) (b : v.Dom B Y) : v.Dom (A * B) (X * Y) :=
  ⟨a.toHost.mul b.toHost, by
    by_cases e : v.Extended
    · exact .inl e
    · exact .inr ((a.ok.resolve_left e).mul (b.ok.resolve_left e))⟩

theorem map (a : v.Dom A X) (b : W.Bundle B) (hf : (Sheet.Arr.On f A B)) :
    v.Dom B ((W.η.arr f).map X) :=
  ⟨⟨b, by exact le_trans (map_le_full (W.η.arr f) X) (Eq.mpr (congrArg (fun x => x.full ≤ (W.η.ob B).full) (Eq.trans (W.η.tgt_arr f) (congrArg (fun x => W.η.5 x) (on_iff.mp hf).right))) (le_refl (W.η.5 B).full))⟩, a.ok.imp_right (fun h => h.map b hf)⟩

theorem comap (b : v.Dom B Y) (a : W.Bundle A) (hf : (Sheet.Arr.On f A B)) :
    v.Dom A ((W.η.arr f).comap Y) :=
  ⟨⟨a, by exact le_trans (comap_le_full (W.η.arr f) Y) (Eq.mpr (congrArg (fun x => x.full ≤ (W.η.ob A).full) (Eq.trans (W.η.src_arr f) (congrArg (fun x => W.η.5 x) (on_iff.mp hf).left))) (le_refl (W.η.5 A).full))⟩, b.ok.imp_right (fun h => h.comap a hf)⟩
end Place.Dom

theorem Bundle.dom_full (a : W.Bundle A) (v : W.Place) : v.Dom A (W.η.ob A).full :=
  a.reg_full.dom v

theorem Bundle.dom_bot (a : W.Bundle A) (v : W.Place) : v.Dom A ⊥ :=
  a.reg_bot.dom v
namespace Reg
variable (a : W.Reg A X)
include a

theorem spec_eq (v : W.Place) (p : 0 ≤ h) :
    v.spec h A X = (v.tape h).full * W.sat A X :=
  v.spec_reg p a

theorem spec_eq_reduce (v : W.Place) (p : 0 ≤ h) :
    v.spec h A X = (v.reduce h A).map (W.sat A X) := by
  rw [v.map_reduce h a.sat_le, a.spec_eq v p]

theorem shortExact_red (v : W.Place) (h : ℝ) :
    ShortExact (v.redArr h (W.inc A X)) (v.redArr h (W.proj A X)) :=
  v.shortExact_redArr h (W.shortExact ..) (by rw [tgt_proj]; exact a.bundle_post)

theorem mono_red_inc (v : W.Place) (h : ℝ) : (v.redArr h (W.inc A X)).Mono :=
  (a.shortExact_red v h).mono

theorem im_red_inc (v : W.Place) (p : 0 ≤ h) :
    (v.redArr h (W.inc A X)).im = v.spec h A X := by
  rw [v.im_redArr h (W.tgt_inc ..), a.im_inc, a.spec_eq_reduce v p]

theorem ker_red_proj (v : W.Place) (p : 0 ≤ h) :
    (v.redArr h (W.proj A X)).ker = v.spec h A X :=
  (a.shortExact_red v h).eq.symm.trans (a.im_red_inc v p)

theorem spec_mul_killed (p : 0 ≤ h) (b : v.Killed h B) (u : U ≤ B.full) :
    v.spec h A X * U = W.sat A X * U := by
  rw [a.spec_eq v p, (v.central_tape h).full_comm, mul_assoc, b.tape_mul u]

theorem killed_mul_spec (p : 0 ≤ h) (b : v.Killed h B) (u : U ≤ B.full) :
    U * v.spec h A X = U * W.sat A X := by
  rw [a.spec_eq v p, ← mul_assoc, ← (v.central_tape h).full_comm, b.tape_mul u]
end Reg
namespace Place

theorem spec_full (v : W.Place) (p : 0 ≤ h) (a : W.Bundle A) :
    v.spec h A (W.η.ob A).full = (v.red h A).full := by
  rw [a.reg_full.spec_eq v p, sat_full, red, full_mul]

theorem spec_bot (v : W.Place) (p : 0 ≤ h) (a : W.Bundle A) :
    v.spec h A ⊥ = ⊥ := by
  rw [a.reg_bot.spec_eq v p, a.sat_bot]
  simp
namespace Dom

theorem spec_le (a : v.Dom A X) (p : 0 ≤ h) :
    v.spec h A X ≤ (v.red h A).full := by
  rcases a.ok with e | r
  · exact e.spec_le p a.toHost
  · rw [← r.im_red_inc v p]
    exact le_trans (im_le_full (v.redArr h (W.inc A X))) (Eq.mpr (congrArg (fun x => x.full ≤ (v.red h A).full) (Eq.trans (tgt_redArr v h (W.inc A X)) (congrArg (fun x => v.red h x) (tgt_inc W A X)))) (le_refl (v.red h A).full))

theorem charge_spec (a : v.Dom A X) (p : 0 ≤ h) :
    W.charge (v.spec h A X) = v.weight * h * len X := by
  rcases a.ok with e | r
  · exact e.charge_spec p a.toHost
  · (focus (rewrite [← r.im_red_inc v p,
      W.d_im (A := v.red h (W.pre A X)), v.d_red p r.bundle_pre, r.r_pre]; rotate_left; exact Eq.trans (src_redArr v h (W.inc A X)) (congrArg (fun x => v.red h x) (src_inc W A X)); exact Reg.mono_red_inc r v h; try with_reducible rfl))

theorem map_spec (a : v.Dom A X) (p : 0 ≤ h) (b : v.Dom B Y)
    (hf : (Sheet.Arr.On f A B)) (le : (W.η.arr f).map X ≤ Y) :
    (v.redArr h f).map (v.spec h A X) ≤ v.spec h B Y := by
  by_cases e : v.Extended
  · exact e.map_spec p a.toHost b.toHost hf le
  have r := a.ok.resolve_left e
  have s := b.ok.resolve_left e
  rw [r.spec_eq_reduce v p, s.spec_eq_reduce v p, v.map_redArr_reduce h hf]
  exact (v.reduce h B).map_mono (r.map_sat_le s hf le)

theorem mono (a : v.Dom A X) (p : 0 ≤ h) (b : v.Dom A Y) (le : X ≤ Y) :
    v.spec h A X ≤ v.spec h A Y := by
  have i : (W.η.arr A.id).map X ≤ Y := by
    rw [W.η.arr_idT, map_id, inf_of_le_left a.le]
    exact le
  have j := a.map_spec p b (by exact on_iff.mpr ⟨src_id A, tgt_id A⟩) i
  rwa [redArr_id, map_id, inf_of_le_left (a.spec_le p)] at j

theorem down_spec (a : v.Dom A X) (p : 0 ≤ k) (le : k ≤ h) :
    (v.down h k A).map (v.spec h A X) = v.spec k A X := by
  rcases a.ok with e | r
  · exact e.down_spec p le a.toHost
  · rw [down, r.spec_eq_reduce v (p.trans le), r.spec_eq_reduce v p, ← map_comp,
      v.reduce_reduce_of_le p le]

theorem spec_mul (a : v.Dom A X) (p : 0 ≤ h) (b : v.Dom B Y) :
    v.spec h (A * B) (X * Y) = v.spec h A X * v.spec h B Y := by
  by_cases e : v.Extended
  · exact e.spec_mul p a.toHost b.toHost
  have r := a.ok.resolve_left e
  have s := b.ok.resolve_left e
  (focus (rewrite [(r.mul s).spec_eq_reduce v p, r.spec_eq_reduce v p, s.spec_eq_reduce v p, r.sat_mul s,
    ← reduce_mul_reduce, map_mul_cut]; rotate_left; exact le_trans (Reg.sat_le r) (Eq.mpr (congrArg (fun x => A.full ≤ x.full) (src_reduce v h A)) (le_refl A.full)); exact le_trans (Reg.sat_le s) (Eq.mpr (congrArg (fun x => B.full ≤ x.full) (src_reduce v h B)) (le_refl B.full)); try with_reducible rfl))

theorem exchange (a : v.Dom A X) (p : 0 ≤ h) (b : W.Bundle B)
    (u : U ≤ (v.red h B).full) :
    v.spec h A X * (v.red h B).full ⊓ (v.red h A).full * U = v.spec h A X * U := by
  rcases a.ok with e | r
  · exact e.exchange p a.toHost b u
  · have t := v.killed_red p B
    rw [r.spec_mul_killed p t le_rfl, r.spec_mul_killed p t u, v.red_eq_right h A,
      full_mul, mul_assoc, t.tape_mul u]
    exact r.saturated.exchange u

theorem charge_mul (a : v.Dom A X) (p : 0 ≤ h) (b : W.Bundle B)
    (u : U ≤ (v.red h B).full) :
    W.charge (v.spec h A X * U) = len X * W.charge U := by
  rcases a.ok with e | r
  · exact e.charge_mul p a.toHost b u
  · rw [r.spec_mul_killed p (v.killed_red p B) u, r.saturated.charge_mul a.bundle u,
      r.eta_sat, (v.tor_red p B).cut u, Cut.len_bot, mul_zero, add_zero]

theorem exchange' (a : v.Dom A X) (p : 0 ≤ h) (b : W.Bundle B)
    (u : U ≤ (v.red h B).full) :
    U * (v.red h A).full ⊓ (v.red h B).full * v.spec h A X = U * v.spec h A X := by
  have t := congrArg ((v.red h A).swap (v.red h B)).map (a.exchange p b u)
  (focus (rewrite [(mono_swap ..).map_inf, map_swap_mul, map_swap_mul, map_swap_mul] at t; rotate_left; exact spec_le a p; exact u; exact le_refl (v.red h A).full; exact u; exact spec_le a p; exact le_refl (v.red h B).full; try with_reducible rfl))
  rwa [inf_comm]

theorem charge_mul' (a : v.Dom A X) (p : 0 ≤ h) (b : W.Bundle B)
    (u : U ≤ (v.red h B).full) :
    W.charge (U * v.spec h A X) = W.charge U * len X := by
  rw [W.charge_mul_comm u (a.spec_le p), a.charge_mul p b u, mul_comm]

theorem spec_mul_red_full (a : v.Dom A X) (p : 0 ≤ h) (b : W.Bundle B) :
    v.spec h (A * B) (X * (W.η.ob B).full) = v.spec h A X * (v.red h B).full := by
  rw [a.spec_mul p (b.dom_full v), v.spec_full p b]

theorem spec_red_full_mul (a : v.Dom A X) (p : 0 ≤ h) (b : W.Bundle B) :
    v.spec h (B * A) ((W.η.ob B).full * X) = (v.red h B).full * v.spec h A X := by
  rw [(b.dom_full v).spec_mul p a, v.spec_full p b]

theorem spec_mul_full (a : v.Dom A X) (p : 0 ≤ h) (b : W.Bundle B) :
    v.spec h (A * B) (X * (W.η.ob B).full) = v.spec h A X * B.full := by
  rw [a.spec_mul_red_full p b, red, full_mul, ← mul_assoc,
    ← (v.central_tape h).full_comm, (v.killed_red p A).tape_mul (a.spec_le p)]

theorem spec_full_mul (a : v.Dom A X) (p : 0 ≤ h) (b : W.Bundle B) :
    v.spec h (B * A) ((W.η.ob B).full * X) = B.full * v.spec h A X := by
  rw [a.spec_red_full_mul p b, red, full_mul, (v.central_tape h).full_comm,
    mul_assoc, (v.killed_red p A).tape_mul (a.spec_le p)]

theorem shift (a : v.Dom A X) (w : W.Place) (t : ℝ) :
    v.Dom (w.shift t A) X := by
  simpa only [eta_line, full_one, one_mul, Place.shift, shiftCut] using
    ((w.bundle_line t).dom_full v).mul a

theorem spec_shift (a : v.Dom A X) (p : 0 ≤ h) (w : W.Place) (t : ℝ) :
    v.spec h (w.shift t A) X = w.shiftCut t (v.spec h A X) := by
  simpa only [eta_line, full_one, one_mul, Place.shift, shiftCut] using
    a.spec_full_mul p (w.bundle_line t)

theorem spec_inf_le (a : v.Dom A X) (p : 0 ≤ h) (b : v.Dom A Y) :
    v.spec h A (X ⊓ Y) ≤ v.spec h A X ⊓ v.spec h A Y :=
  le_inf ((a.inf b).mono p a inf_le_left) ((a.inf b).mono p b inf_le_right)

theorem le_spec_sup (a : v.Dom A X) (p : 0 ≤ h) (b : v.Dom A Y) :
    v.spec h A X ⊔ v.spec h A Y ≤ v.spec h A (X ⊔ Y) :=
  sup_le (a.mono p (a.sup b) le_sup_left) (b.mono p (a.sup b) le_sup_right)

theorem gap_spec_le (a : v.Dom A X) (p : 0 ≤ h) (b : v.Dom A Y) :
    W.charge.gap (v.spec h A X) (v.spec h A Y) ≤ v.weight * h * gap X Y := by
  rw [Charge.gap, gap, mul_sub, ← a.charge_spec p, ← (a.inf b).charge_spec p]
  exact sub_le_sub_left
    ((v.tor_red p A).strict.mono_le (by exact le_trans inf_le_left (spec_le a p)) (a.spec_inf_le p b)) _

theorem d1_spec_le (a : v.Dom A X) (p : 0 ≤ h) (b : v.Dom A Y) :
    W.charge.d1 (v.spec h A X) (v.spec h A Y) ≤ v.weight * h * d1 X Y := by
  rw [Charge.d1, d1, mul_add]
  exact add_le_add (a.gap_spec_le p b) (b.gap_spec_le p a)

theorem map_spec_le (a : v.Dom A X) (p : 0 ≤ h) (b : W.Bundle B) (hf : (Sheet.Arr.On f A B)) :
    (v.redArr h f).map (v.spec h A X) ≤ v.spec h B ((W.η.arr f).map X) :=
  a.map_spec p (a.map b hf) hf le_rfl

theorem spec_comap_le (b : v.Dom B Y) (p : 0 ≤ h) (a : W.Bundle A) (hf : (Sheet.Arr.On f A B)) :
    v.spec h A ((W.η.arr f).comap Y) ≤ (v.redArr h f).comap (v.spec h B Y) := by
  have c := b.comap a hf
  (focus (rewrite [← map_le_iff_le_comap]; rotate_left; exact le_trans (spec_le c p) (Eq.mpr (congrArg (fun x => (v.red h A).full ≤ x.full) (Eq.trans (src_redArr v h f) (congrArg (fun x => v.red h x) (on_iff.mp hf).left))) (le_refl (v.red h A).full)); try with_reducible rfl))
  exact c.map_spec p b hf (by rw [map_comap]; exact inf_le_right)

theorem map_spec_eq (a : v.Dom A X) (p : 0 ≤ h) (b : v.Dom B Y)
    (hf : (Sheet.Arr.On f A B)) (m : (v.redArr h f).Mono)
    (le : (W.η.arr f).map X ≤ Y) (l : len Y ≤ len X) :
    (v.redArr h f).map (v.spec h A X) = v.spec h B Y := by
  have hle := a.map_spec p b hf le
  by_contra n
  have t := (v.tor_red p B).strict.mono_lt (b.spec_le p) (hle.lt_of_ne n)
  (focus (rewrite [W.charge.map_mono_arr m, a.charge_spec p, b.charge_spec p] at t; rotate_left; exact le_trans (spec_le a p) (Eq.mpr (congrArg (fun x => (v.red h A).full ≤ x.full) (Eq.trans (src_redArr v h f) (congrArg (fun x => v.red h x) (on_iff.mp hf).left))) (le_refl (v.red h A).full)); try with_reducible rfl))
  exact t.not_ge (mul_le_mul_of_nonneg_left l (mul_nonneg v.pos.le p))

theorem gap_spec_of_le (a : v.Dom A X) (p : 0 ≤ h) (b : v.Dom A Y) (le : Y ≤ X) :
    W.charge.gap (v.spec h A X) (v.spec h A Y) = v.weight * h * gap X Y := by
  rw [Charge.gap, gap, inf_of_le_right le, inf_of_le_right (b.mono p a le),
    a.charge_spec p, b.charge_spec p, mul_sub]

theorem gap_full_spec (a : v.Dom A X) (p : 0 ≤ h) :
    W.charge.gap (v.red h A).full (v.spec h A X) =
      v.weight * h * gap (W.η.ob A).full X := by
  rw [← v.spec_full p a.bundle]
  exact (a.bundle.dom_full v).gap_spec_of_le p a a.le

theorem spec_map_of_mono (a : v.Dom A X) (p : 0 ≤ h) (b : W.Bundle B)
    (hf : (Sheet.Arr.On f A B)) (m : (v.redArr h f).Mono) :
    v.spec h B ((W.η.arr f).map X) = (v.redArr h f).map (v.spec h A X) :=
  (a.map_spec_eq p (a.map b hf) hf m le_rfl (len_map_le ..)).symm

theorem spec_comap_of_epi (b : v.Dom B Y) (p : 0 ≤ h) (a : W.Bundle A)
    (hf : (Sheet.Arr.On f A B)) (e : (v.redArr h f).Epi) :
    v.spec h A ((W.η.arr f).comap Y) = (v.redArr h f).comap (v.spec h B Y) := by
  have le := b.spec_comap_le p a hf
  have c := b.comap a hf
  have gaple : W.charge.gap (v.red h A).full (v.spec h A ((W.η.arr f).comap Y)) ≤
      W.charge.gap (v.red h A).full ((v.redArr h f).comap (v.spec h B Y)) := by
    (focus (rewrite [← W.charge.gap_map, map_full, e.im, (v.redArr_on h hf).tgt,
      c.gap_full_spec p, b.gap_full_spec p, ← Arr.gap_map]; rotate_left; exact Eq.mpr (congrArg (fun x => (W.η.ob A).full ≤ x.full) (Eq.trans (W.η.src_arr f) (congrArg (fun x => W.η.5 x) (on_iff.mp hf).left))) (le_refl (W.η.ob A).full); exact Eq.trans (src_redArr v h f) (congrArg (fun x => v.red h x) (on_iff.mp hf).left); exact Eq.mpr (congrArg (fun x => (v.red h A).full ≤ x.full) (Eq.trans (src_redArr v h f) (congrArg (fun x => v.red h x) (on_iff.mp hf).left))) (le_refl (v.red h A).full); try with_reducible rfl))
    exact mul_le_mul_of_nonneg_left (gap_mono_left (by exact le_trans (map_le_full (W.η.arr f) (W.η.ob A).full) (Eq.mpr (congrArg (fun x => x.full ≤ (W.η.ob B).full) (Eq.trans (W.η.tgt_arr f) (congrArg (fun x => W.η.5 x) (on_iff.mp hf).right))) (le_refl (W.η.5 B).full))) _) (mul_nonneg v.pos.le p)
  (focus (rewrite [Charge.gap, Charge.gap, inf_of_le_right, inf_of_le_right, sub_le_sub_iff_left] at gaple; rotate_left; exact le_trans (comap_le_full (v.redArr h f) (v.spec h B Y)) (Eq.mpr (congrArg (fun x => x.full ≤ (v.red h A).full) (Eq.trans (src_redArr v h f) (congrArg (fun x => v.red h x) (on_iff.mp hf).left))) (le_refl (v.red h A).full)); exact spec_le c p; try with_reducible rfl))
  by_contra n
  exact ((v.tor_red p A).strict.mono_lt (by exact le_trans (comap_le_full (v.redArr h f) (v.spec h B Y)) (Eq.mpr (congrArg (fun x => x.full ≤ (v.red h A).full) (Eq.trans (src_redArr v h f) (congrArg (fun x => v.red h x) (on_iff.mp hf).left))) (le_refl (v.red h A).full))) (le.lt_of_ne n)).not_ge gaple
end Dom
end Place
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end
