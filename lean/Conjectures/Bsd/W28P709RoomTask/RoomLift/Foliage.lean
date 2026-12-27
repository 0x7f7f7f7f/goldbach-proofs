import Conjectures.Bsd.W28P709RoomTask.RoomLift.LiftTangent

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
   RADCOM C03/Slope/Neutral and C10/Foliage, canopy and shortening. -/
noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.LowerWaveFV1 (Packet Wave)
open Conjectures.Bsd.RadcomMegaC07C08 (cohN cohNuEta)
open Conjectures.Bsd.RadcomMegaC07C08.Narrow
open Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SpineP677.C09
open scoped Classical Quaternion


namespace Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.RadcomMegaC07C08 (CutNarrow cutNarrow_iff pullCharge_apply)

def nCut (W : Coh) (A : W.C.Ob) (X : W.G.Cut) : (cohN W).Cut :=
  if h : CutNarrow W.Neutral (W.sat A X) then narrowCut (W.sat A X) h else ⊥

variable {W : Coh} {A : W.C.Ob} {X : W.G.Cut}

lemma Clear.widen_nCut (h : W.Clear A X) : widenCut (W.nCut A X) = W.sat A X := by
  have hn : CutNarrow W.Neutral (W.sat A X) :=
    (cutNarrow_iff h.neutral h.reg.sat_le).mpr h.neutral_pre
  rw [nCut, dif_pos hn]
  rfl

lemma Clear.νη_nCut (h : W.Clear A X) : (cohNuEta W).cut (W.nCut A X) = X := by
  change W.η.cut (widenCut (W.nCut A X)) = X
  rw [h.widen_nCut, h.reg.eta_sat]

lemma Clear.nCut_le (h : W.Clear A X) :
    W.nCut A X ≤ (narrowOb A h.neutral).full := by
  change widenCut (W.nCut A X) ≤ A.full
  rw [h.widen_nCut]
  exact h.reg.sat_le

theorem etaN_le {A : (cohN W).Ob} {U V : (cohN W).Cut}
    (u : U ≤ A.full) (v : V ≤ A.full) :
    (cohNuEta W).cut U ≤ (cohNuEta W).cut V ↔ U ≤ V :=
  have t : W.Saturated A.val (widenCut V) := ⟨v, (A.quot V).property.bundle⟩
  (t.le_iff (V := widenCut U) u).symm

theorem etaN_len {A : (cohN W).Ob} {U : (cohN W).Cut} (u : U ≤ A.full) :
    len ((cohNuEta W).cut U) = len U :=
  (pullCharge_apply (cohNuEta W) (Length.charge W.G) u).symm

theorem r_widen (W : Coh) (A : (cohN W).Ob) : W.r A.val = A.rk := by
  rw [← show len A.full = A.rk from rfl, ← etaN_len (A := A) le_rfl,
    (cohNuEta W).cut_fullT]
  rfl

end Conjectures.Bsd.SeedC03.Coh

/- C10/Foliage/Pane -/
namespace Conjectures.Bsd.SpineP677.C09.Raw.Weaver
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Classical

structure Portion where
  l : ℝ
  r : ℝ

def Portion.seg (P : Portion) := Set.Ico P.l P.r
def Portion.size (P : Portion) := max (P.r - P.l) 0

def initial (r : ℝ) : Portion := ⟨0, r⟩

lemma Portion.nonneg (P : Portion) : 0 ≤ P.size := le_max_right ..
lemma size_initial {r : ℝ} (h : 0 ≤ r) : (initial r).size = r := by
  simp [Portion.size, initial, h]

variable {W : Coh} [W.Core] {G : QGroup}
variable (L : Weaver W G) [L.Ready] (c d e w : ℝ) (P Q : Portion)

/-- Pre-exit object. -/
def port : (cohN W).Ob := narrowOb (L.tape c w).obj (L.basic c w).neutral

lemma rk_port : (L.port c w).rk = max w 0 := by
  rw [← W.r_widen]
  exact (L.basic c w).rank.trans (one_mul _)

lemma port_colors : (L.port c w).Colors {c} := by
  have h : W.Neutral (L.spool w) :=
    (L.basic c w).neutral.of_iso (by constructor <;> simp [tape, Kernel.tag, base]) ((L.spool w).iso_enter c).inv
  exact .tag (narrowOb (L.spool w) h) (Set.mem_singleton c)

def tint : (cohN W).Arr :=
  narrowArr (L.retag c d w)
    ((L.retag_on c d w).src.symm ▸ (L.basic c w).neutral)
    ((L.retag_on c d w).tgt.symm ▸ (L.basic d w).neutral)

lemma tint_on : Arr.On (L.tint c d w) (L.port c w) (L.port d w) :=
  ⟨widenOb_inj (L.retag_on c d w).src, widenOb_inj (L.retag_on c d w).tgt⟩

lemma tint_self : L.tint c c w = (L.port c w).id :=
  widenArr_inj (L.retag_self c w)

lemma tint_comp : Arr.comp (L.tint d e w) (L.tint c d w) = L.tint c e w :=
  widenArr_inj (L.retag_comp c d e w)

def shoot : (cohN W).Arr :=
  if w ≤ P.size then (L.port c w).id else
    let f := (L.port c w).proj (W.nCut (L.tape c w).obj (L.mask c w P.l P.r))
    Arr.comp (f.tgt.enter c) f

def pane := (L.shoot c w P).tgt

lemma shoot_on : Arr.On (L.shoot c w P) (L.port c w) (L.pane c w P) := by
  refine ⟨?_, rfl⟩
  unfold shoot
  split <;> simp

lemma shoot_epi : (L.shoot c w P).Epi := by
  unfold shoot
  split
  · exact Ob.epi_id _
  · exact (Ob.iso_enter ..).epi.comp (Ob.epi_proj ..) (by simp)

lemma pane_full (h : w ≤ P.size) : L.pane c w P = L.port c w := by
  simp [pane, shoot, h]

lemma shoot_full (h : w ≤ P.size) : L.shoot c w P = (L.port c w).id :=
  ite_eq_left h

lemma pane_colors : (L.pane c w P).Colors {c} := by
  unfold pane shoot
  split <;> simp
  exact L.port_colors ..

def move : (cohN W).Arr :=
  (Arr.comp (L.shoot d w Q) (L.tint c d w)).outOf (L.shoot c w P)

lemma move_on : Arr.On (L.move c d w P Q) (L.pane c w P) (L.pane d w Q) := by
  constructor <;> simp [move, pane]

variable [L.Masked]

lemma shoot_ker : (cohNuEta W).cut (L.shoot c w P).ker = L.mask c w P.l P.r := by
  unfold shoot
  split
  · rename_i h
    rw [Ob.ker_id, (cohNuEta W).cut_bot]
    symm
    apply Cut.len_eq_zero.mp
    rw [L.len_mask]
    exact max_eq_right (sub_nonpos.mpr h)
  · dsimp only
    rw [(Ob.iso_enter ..).mono.ker_comp (by simp),
      port, Ob.ker_proj (L.clear_mask c w P.l P.r).nCut_le, (L.clear_mask ..).νη_nCut]

variable {P Q}

lemma move_shoot (h : Q.seg ⊆ P.seg) :
    Arr.comp (L.move c d w P Q) (L.shoot c w P) = Arr.comp (L.shoot d w Q) (L.tint c d w) := by
  have t := L.tint_on c d w
  refine Arr.outOf_comp (L.shoot_epi ..) (by rw [Arr.src_comp, t.src, (L.shoot_on ..).src]) ?_
  have u : (L.shoot c w P).ker ≤ (L.tint c d w).src.full := by
    rw [t.src, ← (L.shoot_on c w P).src]
    exact Arr.ker_le_full _
  have m := t.tgt.trans (L.shoot_on d w Q).src.symm
  rw [Arr.ker_comp m, ← Arr.map_le_iff_le_comap u, ← Coh.etaN_le (W := W)
     (by rw [←m]; exact Arr.map_le_full ..) (Arr.ker_le_full _),
    (cohNuEta W).cut_mapT u, L.shoot_ker, L.shoot_ker]
  change (L.retagG c d w).map _ ≤ _
  rw [L.retagG_mask]
  exact L.mask_anti _ _ h

lemma move_shoot_same (h : Q.seg ⊆ P.seg) :
    Arr.comp (L.move c c w P Q) (L.shoot c w P) = L.shoot c w Q := by
  rw [L.move_shoot _ _ _ h, L.tint_self, Arr.comp_id (L.shoot_on ..).src]

lemma move_epi (h : Q.seg ⊆ P.seg) : (L.move c d w P Q).Epi := by
  apply Arr.Epi.of_comp (f := L.shoot c w P)
  rw [L.move_shoot _ _ _ h]
  refine (L.shoot_epi ..).comp ?_ ((L.tint_on ..).tgt.trans (L.shoot_on ..).src.symm)
  apply Arr.Epi.of_comp (f := L.tint d c w)
  rw [L.tint_comp, L.tint_self]
  exact Ob.epi_id _

lemma move_self (P) : L.move c c w P P = (L.pane c w P).id := by
  refine (L.shoot_epi c w P).cancel (L.move_on ..).src.symm (Ob.src_id _).symm ?_
  rw [L.move_shoot_same _ _ le_rfl, Arr.id_comp (L.shoot_on ..).tgt]

lemma move_comp {R : Portion} (h : Q.seg ⊆ P.seg) (h' : R.seg ⊆ Q.seg) :
    Arr.comp (L.move d e w Q R) (L.move c d w P Q) = L.move c e w P R := by
  refine (L.shoot_epi c w P).cancel ?_ (L.move_on ..).src.symm ?_
  · rw [Arr.src_comp]; exact (L.move_on ..).src.symm
  rw [Arr.comp_assoc, L.move_shoot _ _ _ h, ← Arr.comp_assoc, L.move_shoot _ _ _ h',
    Arr.comp_assoc, L.tint_comp, L.move_shoot _ _ _ (h'.trans h)]

variable (P)

lemma pane_rank : (L.pane c w P).rk = min P.size (max w 0) := by
  have r := eq_sub_of_add_eq (L.shoot c w P).len_add_ker
  rw [(L.shoot_epi ..).len_eq, (L.shoot_on ..).src, L.rk_port,
    ← Coh.etaN_len (W := W) (Arr.ker_le_full _), L.shoot_ker, L.len_mask] at r
  apply r.trans
  change max w 0 - max (w - P.size) 0 = _
  have := P.nonneg
  grind

lemma pane_rank_le : (L.pane c w P).rk ≤ P.size := by
  rw [L.pane_rank]
  exact min_le_left ..

lemma pane_rank_eq (h : P.size ≤ w) : (L.pane c w P).rk = P.size := by
  rw [L.pane_rank]
  exact min_eq_left (le_max_of_le_left h)

end Conjectures.Bsd.SpineP677.C09.Raw.Weaver

/- C10/Foliage/Plug -/
namespace Conjectures.Bsd.SpineP677.C10
lemma PlugTo.trans {p q u : Plug} (h : PlugTo p q) (k : PlugTo q u) : PlugTo p u := by
  cases h with
  | refl => exact k
  | spr hp hq hr =>
    cases k with
    | refl => exact .spr hp hq hr
    | spr hl ht _ => exact .spr hl (ht.trans hq) hr
  | ind h =>
    cases k with
    | refl => exact .ind h
    | ind i => exact .ind (i.trans h)
end Conjectures.Bsd.SpineP677.C10

namespace Conjectures.Bsd.SpineP677.C10.Foliage
open C09 C09.Raw C09.Raw.Weaver Sheet
open scoped Classical

def hueCode : Hue ↪ ℕ ⊕ Shade ⊕ ℕ ⊕ ℕ where
  toFun
    | .anc i => .inl i
    | .spr i => .inr (.inl i)
    | .ind i => .inr (.inr (.inl i))
    | .extra i => .inr (.inr (.inr i))
  inj' := by rintro (_|_|_|_) (_|_|_|_) h <;> cases h <;> rfl

def palette : (Hue × ℕ) ⊕ ℕ ↪ ℝ := by
  have : Countable Hue := hueCode.injective.countable
  exact .trans ⟨_, (Countable.exists_injective_nat _).choose_spec⟩ (Infinite.natEmbedding ℝ)

def color (c : Hue) (k : ℕ) : ℝ := palette (.inl (c, k))

lemma color_inj {c d k l} (h : color c k = color d l) : c = d ∧ k = l := by
  cases palette.injective h; exact ⟨rfl, rfl⟩

def extra : ℕ ↪ ℝ := .trans .inr palette

variable {W : Coh} [W.Core] {G : QGroup}
variable (L : Weaver W G) [L.Ready] (a : ℕ) (x : NW)

def slots : Plug → Finset (Fin x.n)
  | .ind .. => {⟨0, x.n_pos⟩}
  | _ => .univ

def width : Plug → ℝ
  | .anc => 1
  | .ind w .. | .spr w .. => w x

def slice (r : ℝ) {n} (i : Fin n) : Portion :=
  initial (Sweep.length a (min r 1) i)

@[simp] lemma slice_one {n} (i : Fin n) : slice a 1 i = initial 1 := by simp [slice]

def shape : Plug → Fin x.n → Portion
  | .anc, _ => initial 1
  | .spr _ r, i => slice a r i
  | .ind _ l r, _ => ⟨l, r⟩

variable (c d e : Hue)

def plug (p : Plug) :=
  (slots x p).ten fun i => L.pane (color c i) (width x p) (shape a x p i)

def go (p q : Plug) :=
  if PlugTo p q then
    (slots x p).ten fun i =>
      L.move (color c i) (color d i) (width x p) (shape a x p i) (shape a x q i)
  else (plug L a x c p).zero (plug L a x d q)

variable {p q u : Plug}

lemma slots_to (h : PlugTo p q) : slots x p = slots x q := by cases h <;> rfl
lemma width_to (h : PlugTo p q) : width x p = width x q := by cases h <;> rfl

lemma shape_to (h : PlugTo p q) (i) : (shape a x q i).seg ⊆ (shape a x p i).seg := by
  cases h with
  | refl => exact le_rfl
  | ind h => exact h
  | spr hp h h' =>
    simp only [shape, slice, min_eq_left h', min_eq_left (h.trans h')]
    exact Set.Ico_subset_Ico_right (Sweep.length_mono a hp h i)

lemma go_on (p q) : Arr.On (go L a x c d p q) (plug L a x c p) (plug L a x d q) := by
  unfold go
  split
  · rename_i h
    unfold plug
    rw [slots_to x h, width_to x h]
    exact Arr.ten_on fun _ _ => L.move_on ..
  · constructor <;> simp

lemma colors (p) : (plug L a x c p).Colors (Set.range (color c)) :=
  Ob.colors_ten fun _ _ =>
    (L.pane_colors ..).mono (Set.singleton_subset_iff.mpr ⟨_, rfl⟩)

lemma apart (p q) (h : c ≠ d) :
    (plug L a x c p).Apart (plug L a x d q) := by
  apply (colors ..).apart (colors ..)
  apply Set.disjoint_left.mpr
  rintro _ ⟨_, rfl⟩ ⟨_, e⟩
  exact h (color_inj e.symm).1

lemma apart_extra (p) (Y : (cohN W).Ob) (k) :
    (plug L a x c p).Apart (Y.tag (extra k)) := by
  apply (colors ..).apart (.tag _ (Set.mem_singleton _))
  apply Set.disjoint_left.mpr
  rintro _ ⟨_, rfl⟩ h
  cases palette.injective (Set.mem_singleton_iff.mp h)

lemma plug_ind (w l r) :
    plug L a x c (.ind w l r) = L.pane (color c 0) (w x) ⟨l, r⟩ := by
  rw [plug, slots, Finset.ten_singleton]
  rfl

variable [L.Masked]

lemma go_self (p) : go L a x c c p p = (plug L a x c p).id := by
  simp [go, plug, PlugTo.refl, Ob.id_ten, L.move_self]

lemma go_epi (h : PlugTo p q) : (go L a x c d p q).Epi := by
  rw [go, ite_eq_left h]
  exact Arr.epi_ten fun i _ => L.move_epi _ _ _ (shape_to a x h i)

lemma go_comp (h : PlugTo p q) (h' : PlugTo q u) :
    Arr.comp (go L a x d e q u) (go L a x c d p q) = go L a x c e p u := by
  rw [go, go, go, ite_eq_left h, ite_eq_left h', ite_eq_left (h.trans h'), slots_to x h, width_to x h,
    Arr.ten_comp_ten]
  · exact Finset.ten_congr rfl fun i _ =>
      L.move_comp _ _ _ _ (shape_to a x h i) (shape_to a x h' i)
  · exact fun _ _ => (L.move_on ..).tgt.trans (L.move_on ..).src.symm

lemma go_natural (p q) :
    Arr.comp (go L a x c d q q) (go L a x c c p q) = Arr.comp (go L a x d d p q) (go L a x c d p p) := by
  by_cases h : PlugTo p q
  · rw [go_comp _ _ _ _ _ _ h (.refl _), go_comp _ _ _ _ _ _ (.refl _) h]
  · have z (i) : go L a x i i p q = (plug L a x i p).zero (plug L a x i q) := ite_eq_right h
    rw [z c, z d, Arr.zero_comp, Arr.comp_zero,
      (go_on ..).src, (go_on ..).tgt]

lemma rk_ten {ι} (s : Finset ι) (f : ι → (cohN W).Ob) :
    (s.ten f).rk = ∏ i ∈ s, (f i).rk := by
  let k : (cohN W).Ob →* ℝ := ⟨⟨Ob.rk, Ob.rk_one⟩, Ob.rk_mul⟩
  exact (Finset.map_ten k s f).trans (Finset.ten_eq_prod ..)

lemma rk_anc : (plug L a x c .anc).rk = 1 := by
  simp [plug, width, shape, rk_ten, L.pane_rank, size_initial zero_le_one]

lemma rk_spr_le (w r) : (plug L a x c (.spr w r)).rk ≤ 1 := by
  rw [plug, rk_ten]
  refine Finset.prod_le_one₀ (fun _ _ => Ob.rk_nonneg _) fun i _ => (L.pane_rank_le ..).trans ?_
  rw [shape, slice, size_initial (Sweep.length_pos ..).le]
  exact Sweep.length_le_one a (min_le_right ..) i

lemma rk_spr {w : NW → ℝ} {r : ℝ} (hw : 1 ≤ w) (hp : 0 < r) (hr : r ≤ 1) :
    (plug L a x c (.spr w r)).rk = r ^ a := by
  rw [plug, rk_ten, ← Sweep.prod_length a x.n_pos hp]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [width, shape, slice, min_eq_left hr, L.pane_rank, size_initial (Sweep.length_pos ..).le]
  exact min_eq_left (le_max_of_le_left ((Sweep.length_le_one a hr i).trans (hw x)))

lemma rk_ind_le (w l r) : (plug L a x c (.ind w l r)).rk ≤ max (r - l) 0 := by
  rw [plug_ind]
  exact L.pane_rank_le ..

lemma rk_ind {w : NW → ℝ} {l r : ℝ} (hl : l ≤ r) (hw : ∀ y, r - l ≤ w y) :
    (plug L a x c (.ind w l r)).rk = r - l := by
  rw [plug_ind, L.pane_rank]
  simp only [Portion.size, max_eq_left (sub_nonneg.mpr hl)]
  exact min_eq_left (le_max_of_le_left (hw _))

omit [L.Masked] in
lemma go_ind (w) {l r l' r' : ℝ} (h : Set.Ico l' r' ⊆ Set.Ico l r) :
    go L a x c d (.ind w l r) (.ind w l' r') =
      L.move (color c 0) (color d 0) (w x) ⟨l, r⟩ ⟨l', r'⟩ := by
  rw [go, ite_eq_left (PlugTo.ind h), slots, Finset.ten_singleton]
  rfl

end Conjectures.Bsd.SpineP677.C10.Foliage

end

noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.LowerWaveFV1 (Packet Wave)
open Conjectures.Bsd.RadcomMegaC07C08 (cohN cohNuEta)
open Conjectures.Bsd.RadcomMegaC07C08.Narrow
open Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SpineP677.C09
open scoped Classical Quaternion


namespace Conjectures.Bsd.SeedC03.Coh
variable (W : Coh) [W.Core]
theorem etaN_arr_mul (f g : (cohN W).Arr) :
    (cohNuEta W).arr (f * g) = (cohNuEta W).arr f * (cohNuEta W).arr g :=
  W.η.arr_mulT (widenArr f) (widenArr g)
theorem etaN_arr_one : (cohNuEta W).arr 1 = 1 := W.η.arr_one
theorem etaN_rk (A : (cohN W).Ob) : ((cohNuEta W).ob A).rk = A.rk := W.r_widen A
theorem etaN_epi {f : (cohN W).Arr} (e : f.Epi) : ((cohNuEta W).arr f).Epi := by
  change (W.η.arr (widenArr f)).Epi
  exact W.η.epi_arrT (show (widenArr f).Epi from congrArg widenCut e.im)
end Conjectures.Bsd.SeedC03.Coh

/- C10/Foliage/Canopy -/
namespace Conjectures.Bsd.SpineP677.C09.Raw.Weaver.Cloth
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Function

variable {W : Coh} [W.Core] {G : QGroup} {L : Weaver W G} [L.Ready]
variable {ι J K : Type} (c : L.Cloth ι)
variable (P Q : ι → Portion) (d : ι ↪ ℝ)

def paneAt (i : ι) := L.pane (c.color i) (c.width i) (P i)
def sprout (i : ι) := L.shoot (c.color i) (c.width i) (P i)
def shift (i : ι) := L.move (c.color i) (d i) (c.width i) (P i) (Q i)

lemma shift_on (i) : Arr.On (c.shift P Q d i) (c.paneAt P i) ((c.recolor d).paneAt Q i) :=
  L.move_on ..

lemma apart_pane {i j} (h : i ≠ j) : (c.paneAt P i).Apart (c.paneAt P j) :=
  (L.pane_colors ..).apart (L.pane_colors ..) (by simpa using h)

lemma commute_pane : Pairwise (Commute on c.paneAt P) :=
  fun _ _ h => (c.apart_pane P h).commute

lemma commute_shift : Pairwise (Commute on c.shift P Q d) := by
  intro i j h
  apply Arr.commute_of_apart
  · rw [(c.shift_on ..).src, (c.shift_on ..).src]
    exact c.apart_pane _ h
  · rw [(c.shift_on ..).tgt, (c.shift_on ..).tgt]
    exact (c.recolor d).apart_pane _ h

lemma commute_sprout : Pairwise (Commute on c.sprout P) := by
  intro i j h
  unfold sprout
  apply Arr.commute_of_apart
  · rw [(L.shoot_on ..).src, (L.shoot_on ..).src]
    exact (L.port_colors ..).apart (L.port_colors ..) (by simpa using h)
  · exact c.apart_pane _ h

lemma germ_on (i) : Arr.On ((cohNuEta W).arr (c.sprout P i)) (c.fiber i) ((cohNuEta W).ob (c.paneAt P i)) :=
  (cohNuEta W).arr_on (L.shoot_on ..)

lemma germ_ker [L.Masked] (i) :
    ((cohNuEta W).arr (c.sprout P i)).ker = c.mask i (P i).l (P i).r := by
  rw [← (cohNuEta W).cut_kerT]
  exact L.shoot_ker ..

variable [Finite ι] [Finite J] [Finite K]
variable {f : J ↪ ι} {g : K ↪ ι}

def canopy := batch (c.paneAt P)
def out := (cohNuEta W).arr (batch (c.sprout P))
def transfer := batch (c.shift P Q d)

lemma transfer_on : Arr.On (c.transfer P Q d) (c.canopy P) ((c.recolor d).canopy Q) :=
  Arr.ten_on fun _ _ => c.shift_on ..

lemma out_epi : (c.out P).Epi := W.etaN_epi (Arr.epi_ten fun _ _ => L.shoot_epi ..)

lemma out_integral : W.Integral c.obj (c.canopy P).val (c.out P) := by
  let x (i) := L.port (c.color i) (c.width i)
  have e : (batch x).val = c.obj := Finset.map_ten' (fun a : (cohN W).Ob => a.val) rfl (fun _ _ => rfl) _ _
  rw [← e]
  have t : Arr.On (batch (c.sprout P)) (batch x) (c.canopy P) := Arr.ten_on fun _ _ => L.shoot_on ..
  exact ⟨(batch x).property.bundle, (c.canopy P).property.bundle, (cohNuEta W).arr_on t,
    _, (Conjectures.Bsd.RadcomMegaC07C08.cohNIncl W).arr_on t, rfl⟩

lemma out_on : Arr.On (c.out P) c.baseOb ((cohNuEta W).ob (c.canopy P)) := (c.out_integral P).on

lemma canopy_split (h : Divides f g) :
    c.canopy P = (c.pull f).canopy (P ∘ f) * (c.pull g).canopy (P ∘ g) :=
  batch_split (c.commute_pane P) h

lemma canopy_peel {i} (h : Removes i f) :
    c.canopy P = c.paneAt P i * (c.pull f).canopy (P ∘ f) :=
  batch_peel (c.commute_pane P) h

lemma canopy_pair {i j} (h : i ≠ j) :
    c.canopy P = c.paneAt P i * c.paneAt P j * (c.erase₂ i j).canopy (P ∘ Subtype.val) :=
  batch_peel_pair (c.commute_pane P) h

lemma out_split (h : Divides f g) :
    c.out P = (c.pull f).out (P ∘ f) * (c.pull g).out (P ∘ g) := by
  rw [out, batch_split (c.commute_sprout P) h, W.etaN_arr_mul]
  rfl

lemma out_peel {i} (h : Removes i f) :
    c.out P = (cohNuEta W).arr (c.sprout P i) * (c.pull f).out (P ∘ f) := by
  rw [out, batch_peel (c.commute_sprout P) h, W.etaN_arr_mul]
  rfl

lemma out_pair {i j} (h : i ≠ j) :
    c.out P = (cohNuEta W).arr (c.sprout P i) * (cohNuEta W).arr (c.sprout P j) *
      (c.erase₂ i j).out (P ∘ Subtype.val) := by
  rw [out, batch_peel_pair (c.commute_sprout P) h, W.etaN_arr_mul, W.etaN_arr_mul]
  rfl

lemma out_batch :
    c.out P = batch (fun i => (cohNuEta W).arr (c.sprout P i)) :=
  Finset.map_ten' _ W.etaN_arr_one W.etaN_arr_mul _ _

lemma transfer_out [L.Masked] (h : ∀ i, (Q i).seg ⊆ (P i).seg) :
    Arr.comp ((cohNuEta W).arr (c.transfer P Q d)) (c.out P) =
      Arr.comp ((c.recolor d).out Q) (c.paintG d) := by
  rw [transfer, batch, Finset.map_ten' _ W.etaN_arr_one W.etaN_arr_mul, c.out_batch,
    (c.recolor d).out_batch, c.paintG_batch]
  unfold batch
  rw [Arr.ten_comp_ten, Arr.ten_comp_ten]
  · apply Finset.ten_congr rfl
    intro i _
    change Arr.comp ((cohNuEta W).arr (L.move ..)) ((cohNuEta W).arr (L.shoot ..)) =
      Arr.comp ((cohNuEta W).arr (L.shoot (d i) (c.width i) (Q i))) ((cohNuEta W).arr (L.tint _ _ _))
    rw [← (cohNuEta W).arr_compT (L.move_on ..).src.symm, L.move_shoot _ _ _ (h i)]
    exact (cohNuEta W).arr_compT ((L.tint_on ..).tgt.trans (L.shoot_on ..).src.symm)
  · exact fun i _ => (c.dyeG_on d i).tgt.trans ((c.recolor d).germ_on ..).src.symm
  · exact fun _ _ => (c.germ_on ..).tgt.trans ((cohNuEta W).arr_on (c.shift_on ..)).src.symm

lemma transfer_out_same [L.Masked] (h : ∀ i, (Q i).seg ⊆ (P i).seg) :
    Arr.comp ((cohNuEta W).arr (c.transfer P Q c.color)) (c.out P) = c.out Q := by
  rw [c.transfer_out _ _ _ h, paintG, c.paint_self, W.η.arr_idT]
  exact Arr.comp_id (c.out_on Q).src

lemma out_wide (h : ∀ i, c.width i ≤ (P i).size) :
    c.out P = c.baseOb.id := by
  rw [c.out_batch, c.base_batch, batch, batch, Ob.id_ten]
  refine Finset.ten_congr rfl fun i _ => ?_
  rw [sprout, L.shoot_full _ _ _ (h i)]
  exact (cohNuEta W).arr_idT _

variable (E : Edges ι (Profile G)) (F : ι → Profile G)

/-- Queried section after exits. -/
def qsec := (c.out P).map (c.sec E ⊓ c.kernels F)

lemma qsec_zero : c.qsec P E 0 = (c.out P).map (c.sec E) := by
  rw [qsec, c.kernels_zero, inf_eq_left.mpr (c.sec_le E)]

lemma qsec_le_zero : c.qsec P E F ≤ c.qsec P E 0 := by
  rw [c.qsec_zero]
  exact (c.out P).map_mono inf_le_left

lemma qsec_clear : W.Clear (c.canopy P).val (c.qsec P E 0) := by
  rw [c.qsec_zero]
  exact (c.clear_sec E).map (c.out_integral P) (c.canopy P).property

lemma qsec_le : c.qsec P E F ≤ ((cohNuEta W).ob (c.canopy P)).full :=
  (c.qsec_le_zero ..).trans (c.qsec_clear ..).le

lemma qsec_free : c.qsec P 0 0 = ((cohNuEta W).ob (c.canopy P)).full := by
  rw [c.qsec_zero, c.sec_zero, full, ← (c.out_integral P).on.src,
    Arr.map_full rfl, (c.out_epi P).im, (c.out_on P).tgt]

lemma qsec_reindex (h : Function.Surjective f) :
    c.qsec P E F = (c.pull f).qsec (P ∘ f) (E.submatrix f) (F ∘ f) := by
  rw [qsec, out, batch_reindex (c.commute_sprout P) h, c.sec_reindex h, c.kernels_reindex h]
  rfl

lemma transfer_qsec [L.Masked] (h : ∀ i, (Q i).seg ⊆ (P i).seg) :
    ((cohNuEta W).arr (c.transfer P Q d)).map (c.qsec P E F) = (c.recolor d).qsec Q E F := by
  rw [qsec, ← Arr.map_comp, c.transfer_out _ _ _ h, Arr.map_comp,
    (c.iso_paintG d).mono.map_inf, c.paintG_sec, c.paintG_kernels]
  rfl

lemma prod_qsec (h : Divides f g) :
    (c.pull f).qsec (P ∘ f) (E.submatrix f) (F ∘ f) *
      (c.pull g).qsec (P ∘ g) (E.submatrix g) (F ∘ g) =
    (c.out P).map (((c.pull f).sec (E.submatrix f) * (c.pull g).sec (E.submatrix g)) ⊓
      c.kernels F) := by
  rw [c.out_split _ h, c.kernels_split h]
  rw [Cut.mul_inf_mul_cut ((c.pull f).sec_le _) ((c.pull f).kernels_le _)
    ((c.pull g).sec_le _) ((c.pull g).kernels_le _)]
  symm
  apply Arr.map_mul_cut
  · rw [((c.pull f).out_on _).src]
    exact inf_le_left.trans ((c.pull f).sec_le _)
  · rw [((c.pull g).out_on _).src]
    exact inf_le_left.trans ((c.pull g).sec_le _)

lemma qsec_split (h : Divides f g) (e : ∀ i j, E (f i) (g j) = 0) :
    c.qsec P E F = (c.pull f).qsec (P ∘ f) (E.submatrix f) (F ∘ f) *
      (c.pull g).qsec (P ∘ g) (E.submatrix g) (F ∘ g) := by
  rw [c.prod_qsec _ _ _ h, ← c.sec_split h e]
  rfl

lemma qsec_le_split (h : Divides f g) :
    c.qsec P E F ≤ (c.pull f).qsec (P ∘ f) (E.submatrix f) (F ∘ f) *
      ((cohNuEta W).ob ((c.pull g).canopy (P ∘ g))).full := by
  refine le_trans ?_ (mul_le_mul' le_rfl ((c.pull g).qsec_le _ (E.submatrix g) (F ∘ g)))
  rw [c.prod_qsec _ _ _ h]
  exact (c.out P).map_mono (inf_le_inf (c.sec_le_split h E) le_rfl)

end Conjectures.Bsd.SpineP677.C09.Raw.Weaver.Cloth

/- C10/Foliage/Deletion -/
namespace Conjectures.Bsd.SpineP677.C09.Raw.Weaver.Cloth
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {W : Coh} [W.Core] {G : QGroup} {a : ℕ}
variable {L : Weaver W G} {R : Rotor W G} {S : Sky G a}
variable {ι J : Type} [Finite ι] [Finite J] (c : L.Cloth ι)

/-- Rank after imposing a single mask on the section. -/
structure Shortening (L : Weaver W G) (S : Sky G a) : Prop where
  mask {ι : Type} [Finite ι] (c : L.Cloth ι) (B : Edges ι Packet) (i : ι) (P : Portion) :
    len (c.sec (B.profile G) ⊓ c.cyl i (c.mask i P.l P.r)) =
      S.v B (c.width - B.fee - atOne i P.size)

omit [W.Core] in
private lemma single (A : W.C.Ob) (X : W.G.Cut) (p : Portion) (t : ℝ) :
    ((W.D A).restrict (· ≤ X)).P
      (fees (fun _ : Unit => p.l) (fun _ => p.r) (fun _ => ⊥)) t =
      W.cap A X (t - p.size) := by
  change ((W.D A).restrict (· ≤ X)).P (Pens.single p.size ⊥) t = _
  unfold Coh.cap Deg.cap
  rw [← Deg.P_empty]
  refine Deg.P_congr (fun _ => .rfl) (fun y _ => ?_)
  simp [Deg.pObj, gap]
  ring

variable [L.Masked]

lemma mask_capacity [L.Ready] (i : ι) (P : Portion)
    {E : Edges ι (Profile G)} (h : E.Lsc) :
    len (c.sec E ⊓ c.cyl i (c.mask i P.l P.r)) =
      W.cap (c.erase i).obj ((c.erase i).fieldCut (E.erase i) (E.out i))
        (c.width i - P.size) := by
  let b := c.erase i
  have k := L.pressure (c.color i) (c.width i)
    b (P := E.out i) (fun j => h _ _) W.neutral_one
    (M := b.sec (E.erase i)) (by rw [mul_one]; exact b.clear_sec _)
    (l := fun _ : Unit => P.l) (r := fun _ => P.r) (by simp [Pairwise])
    (C := fun _ => ⊥) (fun _ => by rw [mul_one]; exact b.neutral.clear_bot)
  rw [trialCut, ← meetsFin_univ, Finset.univ_unique, meetsFin_singleton,
    W.η.ob_one, Ob.full_one, mul_one, mul_one, mul_one, single] at k
  simp [Coh.cyl, Ob.cross] at k
  rw [c.sec_peel_incident (removesSubtype i)]
  exact k

lemma shortening [S.Basic] [W.Scaled] [R.Law] [HasTapes R]
    (h : L.Link R S) : Shortening L S := by
  have := h.ready
  constructor
  intro ι _ c B i P
  rw [sub_right_comm, ← S.raw_profile, S.raw_as_iris (B.profile_lsc G) _ i,
    show verase (c.width - atOne i P.size) i = verase c.width i -
      verase (atOne i P.size) i from rfl, verase_atOne, sub_zero, Pi.sub_apply, atOne_self,
    c.mask_capacity _ _ (B.profile_lsc G)]
  exact (c.erase i).cap_field h ((B.profile_lsc G).erase i) (fun j => B.profile_lsc G i j) _

end Conjectures.Bsd.SpineP677.C09.Raw.Weaver.Cloth

/- C10/Foliage/Peel -/
namespace Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {C : Sheet} [C.Length]

/-- Rank loss on a cut (intersection with kernel). -/
def dropLen (f : C.Arr) (U : C.Cut) : ℝ :=
  len (U ⊓ f.ker)

lemma dropLen_nonneg (f : C.Arr) (U) : 0 ≤ f.dropLen U := Cut.len_nonneg _

lemma dropLen_mono (f : C.Arr) : Monotone f.dropLen :=
  fun _ _ h => len_mono (inf_le_inf h le_rfl)

variable {f g : C.Arr} {X : C.Ob} {U : C.Cut}

lemma len_map_drop (h : U ≤ f.src.full) :
    len (f.map U) = len U - f.dropLen U := len_map h

lemma dropLen_of_le {V} (e : f.dropLen V = 0) (h : U ≤ V) : f.dropLen U = 0 :=
  le_antisymm ((f.dropLen_mono h).trans_eq e) (f.dropLen_nonneg _)

lemma dropLen_comp (h : U ≤ f.src.full) (m : f.tgt = g.src) :
    (Arr.comp g f).dropLen U = f.dropLen U + g.dropLen (f.map U) := by
  have := congrArg len (g.map_comp f U)
  rw [len_map_drop, len_map_drop, len_map_drop h] at this
  · linarith
  · rw [← m]; exact map_le_full ..
  · rw [src_comp]; exact h

lemma Mono.dropLen (m : f.Mono) (U) : f.dropLen U = 0 := by
  simp [Arr.dropLen, m.ker]

lemma recover [C.Ranked] (h : U ≤ f.src.full) (e : f.dropLen U = 0) {V} (v : V ≤ U) :
    U ⊓ f.comap (f.map V) = V := by
  rw [comap_map, inf_eq_left.mpr (v.trans h), ← inf_sup_assoc_of_le _ v,
    Cut.len_eq_zero.mp e, bot_sup_eq]

lemma map_inf_in [C.Ranked] (h : U ≤ f.src.full) (e : f.dropLen U = 0)
    {V V'} (v : V ≤ U) (v' : V' ≤ U) :
    f.map (V ⊓ V') = f.map V ⊓ f.map V' := by
  rw [← map_inf_comap]
  congr 1
  nth_rw 1 [← recover h e v']
  rw [← inf_assoc, inf_eq_left.mpr v]

variable [C.Tensor] [C.Rectangle] [C.ProductLength] [C.Biexact] [C.Ab]

lemma dropLen_id_mul (X : C.Ob) (h : U ≤ f.src.full) :
    (X.id * f).dropLen (X.full * U) = X.rk * f.dropLen U := by
  rw [dropLen, ker_id_mul, Cut.mul_inf_mul_cut le_rfl le_rfl h f.ker_le_full, inf_idem,
    Cut.len_mul le_rfl (inf_le_left.trans h)]
  rfl

lemma dropLen_mul_id (h : U ≤ f.src.full) (X : C.Ob) :
    (f * X.id).dropLen (U * X.full) = f.dropLen U * X.rk := by
  rw [dropLen, ker_mul_id, Cut.mul_inf_mul_cut h f.ker_le_full le_rfl le_rfl, inf_idem,
    Cut.len_mul (inf_le_left.trans h) le_rfl]
  rfl

/-- A two-stage exit estimate. Evaluate the left exit first. -/
lemma dropLen_mul {V} (v : V ≤ g.src.full) (h : U ≤ f.src.full * V) :
    let d := len (U ⊓ (f.ker * g.src.full))
    (f * g).dropLen U ∈ Set.Icc d (d + f.tgt.rk * g.dropLen V) := by
  dsimp only
  have eq : f * g = Arr.comp (f.tgt.id * g) (f * g.src.id) := by
    rw [← comp_mul_comp, id_comp rfl, comp_id rfl] <;> simp
  have l : U ≤ (f * g.src.id).src.full := by
    rw [src_mul, Ob.src_id, Ob.full_mul]
    exact h.trans (mul_le_mul' le_rfl v)
  rw [eq, dropLen_comp l (by simp), ← ker_mul_id, ← dropLen]
  refine ⟨le_add_of_nonneg_right (dropLen_nonneg ..), ?_⟩
  rw [← dropLen_id_mul _ v]
  exact add_le_add le_rfl (dropLen_mono _ (((f * g.src.id).map_mono h).trans (by
    rw [map_mul_id le_rfl v]; exact mul_le_mul' (map_le_full ..) le_rfl)))

end Conjectures.Bsd.SeedC03.Sheet.Arr

namespace Conjectures.Bsd.SpineP677.C09.Raw.Weaver.Cloth
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {W : Coh} [W.Core] {G : QGroup} {a : ℕ} {S : Sky G a} {L : Weaver W G}
variable {ι J A : Type} [Fintype A]
variable (c : L.Cloth ι) (P : ι → Portion) (B : Edges ι Packet)

/-- Fees to anchors alone ensure that each exit kills no sections.
The condition persists on any subsystem containing the anchors. -/
structure Covers (t : A ↪ ι) : Prop where
  wide (k) : c.width (t k) ≤ (P (t k)).size
  le (i) : c.width i - ∑ k, (B i (t k)).comass ≤ (P i).size

omit [W.Core] in
lemma Covers.pull {c : L.Cloth ι} {P B} {t : A ↪ ι} (h : c.Covers P B t)
    (f : J ↪ ι) (u : A ↪ J) (e : ∀ k, f (u k) = t k) :
    (c.pull f).Covers (P ∘ f) (B.submatrix f) u := by
  constructor
  · simpa [e] using h.wide
  · intro j; simpa [e] using h.le (f j)

variable [L.Ready] [Finite ι] [Finite J]

/-- Loss on section. -/
def loss := (c.out P).dropLen (c.sec (B.profile G))

lemma loss_reindex {f : J ↪ ι} (h : Function.Surjective f) :
    c.loss P B = (c.pull f).loss (P ∘ f) (B.submatrix f) := by
  rw [loss, out, batch_reindex (c.commute_sprout P) h, c.sec_reindex h]
  rfl

variable [L.Masked]

lemma loss_peel (s : Shortening L S) {i} {f : J ↪ ι} (h : Removes i f) :
    let d := S.v B (c.width - B.fee - atOne i (P i).size)
    c.loss P B ∈ Set.Icc d
      (d + (c.paneAt P i).rk * (c.pull f).loss (P ∘ f) (B.submatrix f)) := by
  have v : (c.pull f).sec ((B.profile G).submatrix f) ≤ ((c.pull f).out (P ∘ f)).src.full := by
    rw [((c.pull f).out_on ..).src]
    exact (c.pull f).sec_le _
  have u := c.sec_le_peel h (B.profile G)
  rw [← (c.germ_on P i).src] at u
  have q := Arr.dropLen_mul v u
  dsimp only at q ⊢
  rw [← c.out_peel _ h, c.germ_ker, (c.germ_on ..).tgt, W.etaN_rk,
    ((c.pull f).out_on ..).src] at q
  rw [← s.mask, c.cyl_peel h]
  exact q

omit [W.Core] [L.Masked] [L.Ready] in
lemma anchor_fee (t : A ↪ ι) (i : ι) : ∑ k, (B i (t k)).comass ≤ B.fee i := by
  let := Fintype.ofFinite ι
  rw [Edges.fee_eq_comass, ← Finset.sum_map _ t (fun j => (B i j).comass)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => Packet.comass_nonneg _)

variable [S.Basic]

lemma loss_zero (s : Shortening L S) {t : A ↪ ι} (h : c.Covers P B t) :
    c.loss P B = 0 := by
  classical
  induction hn : Nat.card ι using Nat.strong_induction_on generalizing ι with
  | ind n ih =>
    by_cases all : Function.Surjective t
    · rw [loss, c.out_wide]
      · exact (Ob.mono_id _).dropLen _
      · intro i; obtain ⟨k,rfl⟩ := all i; exact h.wide k
    obtain ⟨i, hi⟩ := not_forall.mp all
    let f := Function.Embedding.subtype (· ≠ i)
    let u := t.codRestrict {j | j ≠ i} (fun k e => hi ⟨k, e⟩)
    have lt : Nat.card {j // j ≠ i} < n := by
      let := Fintype.ofFinite ι
      rw [← hn, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_subtype_lt (x := i) (by simp)
    have v := ih _ lt _ _ _ (h.pull f u (fun _ => rfl)) rfl
    have z : S.v B (c.width - B.fee - atOne i (P i).size) = 0 := by
      apply S.v_vanish (i := i)
      rw [Pi.sub_apply, Pi.sub_apply, atOne_self]
      exact sub_nonpos.mpr ((sub_le_sub_left (anchor_fee B t i) _).trans (h.le _))
    have q := c.loss_peel P B s (removesSubtype i)
    dsimp only at q
    rw [v, z, mul_zero, add_zero] at q
    exact le_antisymm q.2 q.1

end Conjectures.Bsd.SpineP677.C09.Raw.Weaver.Cloth

/- C10/Foliage/Hut -/
namespace Conjectures.Bsd.SpineP677.C10
open Sheet C09 C09.Raw C09.Raw.Weaver

/-- Packaged inputs. -/
structure Hut (W : Coh) [W.Core] (G : QGroup) (a : ℕ) where
  R : Rotor W G
  L : Weaver W G
  S : C09.Raw.Sky G a
  [law : R.Law]
  [tapes : HasTapes R]
  [masked : L.Masked]
  [basic : S.Basic]
  link : L.Link R S
  short : Cloth.Shortening L S

namespace Hut

local instance hutLaw {W : Coh} [W.Core] {G : QGroup} {a : ℕ} (h : Hut W G a) : h.R.Law := h.law
local instance hutTapes {W : Coh} [W.Core] {G : QGroup} {a : ℕ} (h : Hut W G a) : HasTapes h.R := h.tapes
local instance hutMask {W : Coh} [W.Core] {G : QGroup} {a : ℕ} (h : Hut W G a) : h.L.Masked := h.masked
local instance hutBase {W : Coh} [W.Core] {G : QGroup} {a : ℕ} (h : Hut W G a) : h.S.Basic := h.basic

local instance {I : Type} (A : Atom I) : Fintype A.K := A.fin
local instance {I : Type} (P : Pins I) : Fintype P.J := P.fin
variable {W : Coh} [W.Core] {G : QGroup} {a : ℕ}
variable (h : Hut W G a) {I : Type} [Fintype I] (x : NW) (t : I ↪ ℕ) (A : Atom I)

instance : h.L.Ready := h.link.ready
instance : h.L.Shaded := h.link.shaded

/-- Leaf system. -/
def c : h.L.Cloth (A.Leaf x.n) where
  color := {
    toFun
      | .inl (.inl i, k) => Foliage.color (.anc (t i)) k
      | .inl (.inr j, k) => Foliage.color (.spr (A.tint j)) k
      | .inr k => Foliage.color (.ind (A.ink k)) 0
    inj' := by
      rintro (⟨(_|_),_⟩|_) (⟨(_|_),_⟩|_) e <;>
        simpa [Fin.ext_iff] using Foliage.color_inj e
  }
  width
    | .inl (.inl _, _) => 1
    | .inl (.inr j, _) => rate.sprWidth A.spr j x
    | .inr k => rate.indWidth (A.ind k) x

/-- Full exit prefixes. -/
def front {I : Type} (x : NW) (A : Atom I) : A.Leaf x.n → Portion
  | .inl _ => initial 1
  | .inr k => initial (A.ind k).h

def q (p : I → Pulse) :=
  (h.c x t A).qsec (front x A) ((A.leafEdges x).profile G) (fins G (A.probe x p))

def germ :=
  W.nCut ((h.c x t A).canopy (front x A)).val (h.q x t A 0)

def ochre (k : ℕ) := Foliage.color (.ind k) 0

def passive (k l : ℕ) (b b' : ℝ) (p : Packet) :=
  let u := h.L.tape (ochre k) b
  let v := h.L.tape (ochre l) b'
  W.nCut (u.obj * v.obj) (Conjectures.Bsd.RadcomMegaC07C08.KernelExt.diag u v (p.profile G))

abbrev room : Room W G a where
  Φ := h.R.action
  sky := h.S
  pos := h.S.pos
  extra := Foliage.extra
  fees := rate
  toll := toll
  plug := Foliage.plug h.L a
  retag x c d p := Foliage.go h.L a x c d p p
  exit x c := Foliage.go h.L a x c c
  atom := h.germ
  passive _ := h.passive
  query := h.q
  limExtra := Canonical.roomLim W

abbrev kit := h.room.kit x

theorem plugLaw : (h.room.kit x).PlugLaw where
  plug_apart := Foliage.apart h.L a x _ _ _ _
  plug_apart_extra := Foliage.apart_extra h.L a x
  retag_on c d p := Foliage.go_on h.L a x c d p p
  retag_self c := Foliage.go_self h.L a x c
  retag_comp c d e p := Foliage.go_comp h.L a x c d e (.refl p) (.refl p)
  exit_on c := Foliage.go_on h.L a x c c
  exit_self c := Foliage.go_self h.L a x c
  exit_epi c := Foliage.go_epi h.L a x c c
  exit_comp c := Foliage.go_comp h.L a x c c c
  retag_exit c d := Foliage.go_natural h.L a x c d
  rk_plug_anc c := Foliage.rk_anc h.L a x c
  rk_plug_spr_le c := Foliage.rk_spr_le h.L a x c
  rk_plug_spr c := Foliage.rk_spr h.L a x c
  rk_plug_ind_le c := Foliage.rk_ind_le h.L a x c
  rk_plug_ind c := Foliage.rk_ind h.L a x c

lemma passive_window (k b) : (h.kit x).passiveWindow k b = h.L.port (ochre k) b := by
  refine (Foliage.plug_ind h.L a x (.ind k) (fun _ => b) 0 b).trans ?_
  exact h.L.pane_full _ _ _ (by simp [Portion.size])

def stem {I : Type} (x : NW) (A : Atom I) : I × Fin x.n ↪ A.Leaf x.n where
  toFun z := .inl (.inl z.1, z.2)
  inj' := by rintro ⟨_,_⟩ ⟨_,_⟩ e; cases e; rfl

@[simp] lemma stem_apply (z : I × Fin x.n) :
    stem x A z = .inl (.inl z.1, z.2) := rfl

lemma covers : (h.c x t A).Covers (front x A) (A.leafEdges x) (stem x A) where
  wide _ := by simp [c, front, stem_apply, size_initial zero_le_one]
  le := by
    rintro (⟨(i|j),k⟩|k)
    · simp [c, front, size_initial zero_le_one]
      exact Finset.sum_nonneg fun _ _ => Packet.comass_nonneg _
    · simp [c, front, stem_apply, size_initial zero_le_one, Atom.leafEdges,
        Fintype.sum_prod_type, Atom.waves, Fees.sprWidth, rate]
    · simp [c, front, stem_apply, size_initial ((A.ind k).nonneg.trans (A.ind k).fits),
        Atom.leafEdges, Fintype.sum_prod_type, Atom.waves, Fees.indWidth, rate, toll,
        (A.ind k).fits]

lemma loss : (h.c x t A).loss (front x A) (A.leafEdges x) = 0 :=
  (h.c x t A).loss_zero _ _ h.short (h.covers x t A)

open Conjectures.Bsd.SeedC03.HeckeWeil.AR

def asked (p : I → Pulse) :=
  (h.c x t A).fieldCut ((A.leafEdges x).profile G) (fins G (A.probe x p))

lemma asked_zero : h.asked x t A 0 = (h.c x t A).sec ((A.leafEdges x).profile G) := by
  simp [asked]

lemma asked_le (p) : h.asked x t A p ≤ h.asked x t A 0 := by
  rw [h.asked_zero]
  exact inf_le_left

lemma loss_asked (p) :
    ((h.c x t A).out (front x A)).dropLen (h.asked x t A p) = 0 :=
  Arr.dropLen_of_le (h.loss x t A) inf_le_left

lemma len_asked (p) :
    len (h.asked x t A p) = h.S.v (A.leafEdges x) (A.leafWidths x p) := by
  rw [asked, (h.c x t A).len_field h.link ((A.leafEdges x).profile_lsc G)]
  exact volume x A h.S p

lemma q_map (p) :
    h.q x t A p = ((h.c x t A).out (front x A)).map (h.asked x t A p) := rfl

lemma q_clear : W.Clear ((h.c x t A).canopy (front x A)).val (h.q x t A 0) := by
  rw [q, Atom.probe_zero, fins_zero]
  exact (h.c x t A).qsec_clear ..

lemma atom : (cohNuEta W).cut ((h.kit x).atom t A) = h.q x t A 0 :=
  (h.q_clear x t A).νη_nCut

lemma len_q (p) : len (h.q x t A p) = len (h.asked x t A p) := by
  rw [h.q_map, Arr.len_map_drop, h.loss_asked, sub_zero]
  rw [((h.c x t A).out_on ..).src]
  exact (h.c x t A).field_le ..

lemma cap_asked [W.Scaled] (p) (u : ℝ) :
    W.cap (h.c x t A).obj (h.asked x t A p) (u + h.room.due x p) =
      h.S.v ((A.leafEdges x).aug (A.probe x p)) (vaug (A.leafWidths x p) u) := by
  rw [asked, (h.c x t A).cap_field h.link ((A.leafEdges x).profile_lsc G)]
  · exact capacity x A h.S p u
  · exact fun _ => Packet.lsc_profile _ _

end Hut
end Conjectures.Bsd.SpineP677.C10

end

noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.LowerWaveFV1 (Packet Wave)
open Conjectures.Bsd.RadcomMegaC07C08 (cohN cohNuEta)
open Conjectures.Bsd.RadcomMegaC07C08.Narrow
open Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SpineP677.C09
open scoped Classical Quaternion


open Conjectures.Bsd.SpineP677.C09.Raw
open Conjectures.Bsd.SpineP677.C09.Raw.Weaver

namespace Conjectures.Bsd.SeedC03.Coh
variable (W : Coh) [W.Core]
theorem etaN_mul (U V : (cohN W).Cut) :
    (cohNuEta W).cut (U * V) = (cohNuEta W).cut U * (cohNuEta W).cut V :=
  W.η.cut_mul (widenCut U) (widenCut V)

theorem nCut_νη {A : (cohN W).Ob} {U : (cohN W).Cut} (hu : U ≤ A.full) :
    W.nCut A.val ((cohNuEta W).cut U) = U := by
  have t : W.Saturated A.val (widenCut U) := ⟨hu, (A.quot U).property.bundle⟩
  have k : Conjectures.Bsd.RadcomMegaC07C08.CutNarrow W.Neutral (widenCut U) :=
    U.adm.choose_spec
  unfold nCut
  rw [t.sat_eq (X := (cohNuEta W).cut U) rfl, dite_eq_left k]
  rfl
end Conjectures.Bsd.SeedC03.Coh

namespace Conjectures.Bsd.SpineP677.C10
local instance {I : Type} (A : Atom I) : Fintype A.K := A.fin
local instance {I : Type} (P : Pins I) : Fintype P.J := P.fin
abbrev Atom.recolor {I : Type} (A : Atom I) (t : A.spr.J ↪ Shade) (k : A.K ↪ ℕ) : Atom I :=
  { A with tint := t, ink := k }

local instance indKitTen (s : Kit) : s.N.Tensor := s.tensor
local instance indKitRect (s : Kit) : s.N.Rectangle := s.rectangle
local instance indKitLen (s : Kit) : s.N.Length := s.length
local instance indKitTag (s : Kit) : s.N.Tag := s.tag
def Kit.boardRetag (s : Kit) {I : Type} [Fintype I] (t t' : I ↪ ℕ) (A : Atom I)
    (c' : A.spr.J ↪ Shade) (d' : A.K ↪ ℕ) :=
  s.ancRetag t t' * (s.plateRetag A.spr A.tint c' * s.trayRetag A d')

variable {I I' : Type}
lemma Ind.ask_map (v : Ind I) (f : I ↪ I') (i) :
    (v.map f).ask (f i) = v.ask i := f.injective.extend_apply v.ask (fun _ => Signal.zero) i
lemma Ind.ask_off (v : Ind I) (f : I ↪ I') {i} (h : i ∉ Set.range f) :
    (v.map f).ask i = 0 := Function.extend_apply' v.ask (fun _ => Signal.zero) _ h
@[simp] lemma Ind.b_map (v : Ind I) (f : I ↪ I') : (v.map f).b = v.b := rfl
@[simp] lemma Ind.h_map (v : Ind I) (f : I ↪ I') : (v.map f).h = v.h := rfl

namespace AtomEmb
variable [Finite I] {A : Atom I} {B : Atom I'} {f : I ↪ I'} (e : AtomEmb f A B)
theorem mat_at (i j) : B.spr.mat (f i) (e.spr j) = A.spr.mat i j := by
  letI := Fintype.ofFinite I
  have v := congrArg (fun M : QMat I' A.spr.J => M (f i) j) e.cols
  simpa [QMat.mul_apply_fintype, QMat.select_apply, apply_ite star, mul_ite, ite_mul] using v
theorem mat_off {i} (hi : i ∉ Set.range f) (j) : B.spr.mat i (e.spr j) = 0 := by
  have ne (i') : f i' ≠ i := fun p => hi ⟨_, p⟩
  letI := Fintype.ofFinite I
  have v := congrArg (fun M : QMat I' A.spr.J => M i j) e.cols
  simpa [QMat.mul_apply_fintype, QMat.select_apply, apply_ite star, mul_ite, ite_mul, ne] using v
end AtomEmb
end Conjectures.Bsd.SpineP677.C10

/- C10/Qry/Width -/
namespace Conjectures.Bsd.SpineP677.C10

open scoped Classical

private lemma sum_more {I I' R : Type} [Fintype I] [Fintype I'] [AddCommMonoid R]
    (f : I ↪ I') {a : I → R} {b : I' → R}
    (h : ∀ i, b (f i) = a i) (h0 : ∀ i ∉ Set.range f, b i = 0) :
    ∑ i, b i = ∑ i, a i := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map f))]
  · simp [h]
  · intro i _ hi
    exact h0 i (by rintro ⟨j,rfl⟩; exact hi (Finset.mem_map.mpr ⟨j,Finset.mem_univ j,rfl⟩))

variable {I I' : Type} [Fintype I] [Fintype I']

namespace Fees

variable (s : Fees)

lemma one_le_sprWidth (P : Pins I) (j) : 1 ≤ s.sprWidth P j :=
  le_add_of_nonneg_right <| Finset.sum_nonneg fun _ _ => s.sprFee_nonneg _

lemma le_indWidth (v : Ind I) (x) : v.b ≤ s.indWidth v x :=
  (le_add_of_nonneg_right <|
    (Finset.sum_nonneg fun i _ => s.indFee_nonneg (v.ask i)) x)

lemma indWidth_passive {v : Ind I} (h : v.ask = 0) : s.indWidth v = (fun _ => v.b) := by
  simp [indWidth, h, show s.indFee 0 = 0 from s.indFee_zero]

lemma indWidth_map (v : Ind I) (f : I ↪ I') :
    s.indWidth (v.map f) = s.indWidth v := by
  unfold indWidth
  rw [Ind.b_map]
  exact congrArg _ (sum_more f (fun _ => by rw [Ind.ask_map])
    fun _ h => by rw [Ind.ask_off _ _ h]; exact s.indFee_zero)

lemma indPlug_map (v : Ind I) (f : I ↪ I') (l r) :
    s.indPlug (v.map f) l r = s.indPlug v l r := by
  simp [indPlug, indWidth_map]

end Fees


namespace AtomEmb
variable {A : Atom I} {B : Atom I'} {f : I ↪ I'} (e : AtomEmb f A B) (s : Fees)
lemma sprWidth (j : A.spr.J) : s.sprWidth B.spr (e.spr j) = s.sprWidth A.spr j := by
  unfold Fees.sprWidth
  exact congrArg _ (sum_more f (fun _ => by rw [e.mat_at])
    fun _ h => by rw [e.mat_off h, Fees.sprFee_zero])

end AtomEmb
end Conjectures.Bsd.SpineP677.C10

/- C10/Foliage/Flatten -/
namespace Conjectures.Bsd.SpineP677.C10.Hut
local instance flatKitTen (s : Kit) : s.N.Tensor := s.tensor
local instance flatKitRect (s : Kit) : s.N.Rectangle := s.rectangle
local instance flatKitLen (s : Kit) : s.N.Length := s.length
local instance flatKitTag (s : Kit) : s.N.Tag := s.tag
open C09 C09.Raw C09.Raw.Weaver Sheet
open scoped Classical Function

local instance {I : Type} (A : Atom I) : Fintype A.K := A.fin
local instance {I : Type} (P : Pins I) : Fintype P.J := P.fin



section
open Finset
variable {I J K L R : Type} {M : Type*} [Fintype L] [Finite R] [Monoid M]

lemma flatten (s : Finset I) (v : Finset J) (u : Finset K)
    (f : R ↪ ((I ⊕ J) × L) ⊕ K)
    (r₁ : ∀ i l, Sum.inl (.inl i, l) ∈ Set.range f ↔ i ∈ s)
    (r₂ : ∀ j l, Sum.inl (.inr j, l) ∈ Set.range f ↔ j ∈ v)
    (r₃ : ∀ k, Sum.inr k ∈ Set.range f ↔ k ∈ u)
    {X : ((I ⊕ J) × L) ⊕ K → M} (hx : Pairwise (Commute on X)) :
    batch (X ∘ f) =
      s.ten (fun i => univ.ten fun l => X (.inl (.inl i, l))) *
      (v.ten (fun j => univ.ten fun l => X (.inl (.inr j, l))) *
        u.ten (fun k => X (.inr k))) := by
  let b (i : I ⊕ J) : L ↪ ((I ⊕ J) × L) ⊕ K := ⟨fun l => .inl (i,l), by simp [Function.Injective]⟩
  have b_apply (i) (l) : b i l = .inl (i,l) := rfl
  let y i := univ.map (b i)
  have e : (indices R).map f =
      (s.biUnion fun i => y (.inl i)) ∪ ((v.biUnion fun j => y (.inr j)) ∪ u.map .inr) := by
    ext z
    simp only [mem_map, mem_indices, true_and, ← Set.mem_range]
    rcases z with (⟨(i|j),l⟩|k)
    · rw [r₁]; simp [y,b_apply]
    · rw [r₂]; simp [y,b_apply]
    · rw [r₃]; simp [y,b_apply]
  have pw (s : Set _) : s.Pairwise (Commute on X) := fun _ _ _ _ h => hx h
  rw [batch_image hx, e, ten_union _ (pw _), ten_union _ (pw _),
    ten_biUnion _ (pw _), ten_biUnion _ (pw _)]
  · refine congrArg₂ _ (ten_congr rfl fun _ _ => ten_map_embedding _ _ hx fun _ _ => rfl)
      (congrArg₂ _ (ten_congr rfl fun _ _ => ten_map_embedding _ _ hx fun _ _ => rfl)
        (ten_map_embedding _ _ hx fun _ _ => rfl))
  · intro i _ j _ h; apply disjoint_left.mpr; simp [y,b_apply, Ne.symm h]
  · intro i _ j _ h; apply disjoint_left.mpr; simp [y,b_apply, Ne.symm h]
  · apply disjoint_left.mpr; simp [y,b_apply]
  · apply disjoint_left.mpr; simp [y,b_apply]

lemma flatten_all [Fintype I] [Fintype J] [Fintype K]
    {X : ((I ⊕ J) × L) ⊕ K → M} (hx : Pairwise (Commute on X)) :
    batch X =
      univ.ten (fun i => univ.ten fun l => X (.inl (.inl i, l))) *
      (univ.ten (fun j => univ.ten fun l => X (.inl (.inr j, l))) *
        univ.ten (fun k => X (.inr k))) :=
  flatten univ univ univ (.refl _) (by simp) (by simp) (by simp) hx

end

variable {W : Coh} [W.Core] {G : QGroup} {a : ℕ} (h : Hut W G a)
variable {I : Type} [Fintype I] (x : NW) (t : I ↪ ℕ) (A : Atom I)

lemma window (v : Ind I) (k : ℕ) (l r : ℝ) :
    (h.kit x).window v k l r = h.L.pane (ochre k) (rate.indWidth v x) ⟨l, r⟩ :=
  Foliage.plug_ind ..

lemma pane_ind (k : A.K) :
    (h.c x t A).paneAt (front x A) (.inr k) = (h.kit x).full (A.ind k) (A.ink k) :=
  (h.window ..).symm

lemma canopy_pull {R : Type} [Finite R] (f : R ↪ A.Leaf x.n)
    (s : Finset I) (v : Finset A.spr.J) (u : Finset A.K)
    (r₁ : ∀ i l, Sum.inl (.inl i, l) ∈ Set.range f ↔ i ∈ s)
    (r₂ : ∀ j l, Sum.inl (.inr j, l) ∈ Set.range f ↔ j ∈ v)
    (r₃ : ∀ k, Sum.inr k ∈ Set.range f ↔ k ∈ u) :
    ((h.c x t A).pull f).canopy (front x A ∘ f) =
      (h.kit x).ancOn t s *
        ((h.kit x).plateOn A.spr A.tint v * (h.kit x).trayOn A u) := by
  refine (flatten s v u f r₁ r₂ r₃ ((h.c x t A).commute_pane (front x A))).trans ?_
  refine congrArg₂ _ rfl (congrArg₂ _ (Finset.ten_congr rfl fun j _ => ?_)
    (Finset.ten_congr rfl fun k _ => h.pane_ind x t A k))
  change _ = Foliage.plug h.L a x _ (.spr _ 1)
  rw [Foliage.plug]
  refine Finset.ten_congr rfl fun i _ => ?_
  rw [Foliage.shape, Foliage.slice_one]
  rfl

lemma canopy : (h.c x t A).canopy (front x A) = ((h.kit x).board t A : (cohN W).Ob) :=
  h.canopy_pull x t A (.refl _) .univ .univ .univ (by simp) (by simp) (by simp)

lemma atom_le : (h.kit x).atom t A ≤ ((h.kit x).board t A).full := by
  rw [← h.canopy]
  exact (h.q_clear x t A).nCut_le

lemma project (v : Ind I) (k) {l r : ℝ} (j : Set.Ico l r ⊆ Set.Ico 0 v.h) :
    (h.kit x).project v k l r =
      h.L.move (ochre k) (ochre k) (rate.indWidth v x) (initial v.h) ⟨l, r⟩ :=
  Foliage.go_ind h.L a x _ _ _ j

lemma transfer_retag (t' : I ↪ ℕ) (s : A.spr.J ↪ Shade) (i : A.K ↪ ℕ) :
    (h.c x t A).transfer (front x A) (front x A) (h.c x t' (A.recolor s i)).color =
      (h.kit x).boardRetag t t' A s i := by
  rw [Cloth.transfer, flatten_all ((h.c x t A).commute_shift ..)]
  refine congrArg₂ _ (Finset.ten_congr rfl fun j _ => ?_) (congrArg₂ _
    (Finset.ten_congr rfl fun j _ => ?_) (Finset.ten_congr rfl fun k _ => ?_))
  · change _ = Foliage.go h.L a x _ _ .anc .anc
    rw [Foliage.go, ite_eq_left (PlugTo.refl _)]
    rfl
  · change _ = Foliage.go h.L a x _ _ (.spr _ 1) (.spr _ 1)
    rw [Foliage.go, ite_eq_left (PlugTo.refl _)]
    refine Finset.ten_congr rfl fun _ _ => ?_
    rw [Foliage.shape, Foliage.slice_one]
    rfl
  · change _ = Foliage.go h.L a x _ _ (.ind _ _ _) (.ind _ _ _)
    rw [Foliage.go_ind _ _ _ _ _ _ le_rfl]
    rfl

end Conjectures.Bsd.SpineP677.C10.Hut

/- C10/Foliage/Induced -/
namespace Conjectures.Bsd.SpineP677.C10.Hut
local instance embKitTen (s : Kit) : s.N.Tensor := s.tensor
local instance embKitRect (s : Kit) : s.N.Rectangle := s.rectangle
local instance embKitLen (s : Kit) : s.N.Length := s.length
local instance embKitTag (s : Kit) : s.N.Tag := s.tag
open Sheet C09 C09.Raw C09.Raw.Weaver

local instance {I : Type} (A : Atom I) : Fintype A.K := A.fin
local instance {I : Type} (P : Pins I) : Fintype P.J := P.fin



variable {W : Coh} [W.Core] {G : QGroup} {a : ℕ}
variable {I I' J : Type} [Fintype I] [Fintype I'] [Fintype J]
variable {A : Atom I} {A' : Atom I'} {B : Atom J} {f : I ↪ J} {f' : I' ↪ J}
variable (h : Hut W G a) (x : NW) (t : I ↪ ℕ) (u : J ↪ ℕ) (e : AtomEmb f A B)

/-- Inclusion of leaves. -/
def lift : A.Leaf x.n ↪ B.Leaf x.n :=
  ((f.sumMap e.spr).prodMap (.refl _)).sumMap e.ind

section
omit [Fintype J]

lemma range_lift_anc (i k) :
    Sum.inl (.inl i, k) ∈ Set.range (lift x e) ↔ i ∈ Set.range f := by
  simp [Set.mem_range, Sum.exists, lift]

lemma range_lift_spr (j k) :
    Sum.inl (.inr j, k) ∈ Set.range (lift x e) ↔ j ∈ Set.range e.spr := by
  simp [Set.mem_range, Sum.exists, lift]

lemma range_lift_ind (k) : Sum.inr k ∈ Set.range (lift x e) ↔ k ∈ Set.range e.ind := by
  simp [Set.mem_range, Sum.exists, lift]

lemma front_lift : front x B ∘ lift x e = front x A := by
  funext i
  rcases i with _|k
  · rfl
  change initial (B.ind (e.ind k)).h = _
  rw [e.verts]
  rfl

end

lemma width_lift : (h.c x u B).width ∘ lift x e = (h.c x t A).width := by
  funext i
  rcases i with (⟨(_|j),_⟩|k)
  · rfl
  · exact congrFun (e.sprWidth rate j) x
  change rate.indWidth (B.ind (e.ind k)) x = rate.indWidth (A.ind k) x
  rw [e.verts, rate.indWidth_map]

lemma pull_lift (p : e.Preserving) :
    (h.c x u B).pull (lift x e) = h.c x (f.trans u) A := by
  refine Cloth.ext _ ?_ (h.width_lift x (f.trans u) u e)
  ext i
  rcases i with (⟨(_|j),_⟩|k)
  · rfl
  · change Foliage.color (.spr (B.tint (e.spr j))) _ = _
    rw [p.tint]; rfl
  change Foliage.color (.ind (B.ink (e.ind k))) _ = _
  rw [p.ink]; rfl

omit [Fintype J] in
lemma edge_lift :
    ((B.leafEdges x).profile G).submatrix (lift x e) = (A.leafEdges x).profile G := by
  have m (i j) : B.spr.mat (f i) (e.spr j) = A.spr.mat i j := e.mat_at i j
  apply Edges.ext
  rintro (⟨(_|_),_⟩|_) (⟨(_|_),_⟩|_) <;>
    simp [lift, Atom.leafEdges, Atom.waves, e.edges, m, e.verts, Ind.ask_map]

omit [Fintype J] in
lemma fins_lift (p) :
    fins G (B.probe x p) ∘ lift x e = fins G (A.probe x (p ∘ f)) := by
  funext i
  rcases i with (⟨(_|_),_⟩|_) <;> rfl

lemma q_emb (p) (he : e.Preserving) :
    h.q x u B p ≤ h.q x (f.trans u) A (p ∘ f) * ((cohNuEta W).ob ((h.kit x).boardRest u e)).full := by
  let g := Function.Embedding.subtype (· ∉ Set.range (lift x e))
  have b : ((h.c x u B).pull g).canopy (front x B ∘ g) = (h.kit x).boardRest u e := by
    classical
    have rg z : z ∈ Set.range g ↔ z ∉ Set.range (lift x e) := by simp [g]
    apply h.canopy_pull
    · intros; rw [rg, range_lift_anc]; simp [offRange]
    · intros; rw [rg, range_lift_spr]; simp [offRange]
    · intros; rw [rg, range_lift_ind]; simp [offRange]
  have l := (h.c x u B).qsec_le_split (front x B) ((B.leafEdges x).profile G)
    (fins G (B.probe x p)) (dividesCompl (lift x e))
  rw [b, h.pull_lift x u e he, front_lift, edge_lift, fins_lift] at l
  exact l

lemma q_iso (p) (surj : Function.Surjective f) (he : e.Full) :
    h.q x u B p = ((cohNuEta W).arr ((h.kit x).boardMap t u e)).map (h.q x t A (p ∘ f)) := by
  let d : A.Leaf x.n ↪ ℝ :=
    (h.c x (f.trans u) (A.recolor (e.spr.trans B.tint) (e.ind.trans B.ink))).color
  have eq : (h.c x u B).pull (lift x e) = (h.c x t A).recolor d := by
    refine Cloth.ext _ ?_ (h.width_lift x t u e)
    ext i
    rcases i with (⟨(_|_),_⟩|_) <;> rfl
  have r : Function.Surjective (lift x e) := by
    rintro (⟨(i|j),_⟩|k)
    · exact (range_lift_anc ..).mpr (surj i)
    · exact (range_lift_spr ..).mpr (he.spr j)
    · exact (range_lift_ind ..).mpr (he.ind k)
  have tr : (h.c x t A).transfer (front x A) (front x A) d =
      (h.kit x).boardMap t u e :=
    h.transfer_retag ..
  have := h.masked
  rw [q, q, ← tr, (h.c x t A).transfer_qsec _ _ _ _ _ (fun _ => le_rfl),
    (h.c x u B).qsec_reindex _ _ _ r, eq, front_lift, edge_lift, fins_lift]

lemma atom_emb (he : e.Preserving) :
    (h.kit x).atom u B ≤ (h.kit x).atom (f.trans u) A * ((h.kit x).boardRest u e).full := by
  apply (Coh.etaN_le (W := W) (h.atom_le ..) ?_).mp
  · erw [W.etaN_mul, h.atom, h.atom, (cohNuEta W).cut_fullT]
    exact h.q_emb x u e 0 he
  · let g := Function.Embedding.subtype (· ∉ Set.range (lift x e))
    have b : ((h.c x u B).pull g).canopy (front x B ∘ g) = (h.kit x).boardRest u e := by
      have rg z : z ∈ Set.range g ↔ z ∉ Set.range (lift x e) := by simp [g]
      apply h.canopy_pull
      · intros; rw [rg, range_lift_anc]; simp [offRange]
      · intros; rw [rg, range_lift_spr]; simp [offRange]
      · intros; rw [rg, range_lift_ind]; simp [offRange]
    rw [← h.canopy, Cloth.canopy_split _ _ (dividesCompl (lift x e)),
      h.pull_lift x u _ he, front_lift, b, h.canopy]
    exact Cut.mul_le_full (h.atom_le x (f.trans u) A) (le_refl ((h.kit x).boardRest u e).full)

lemma eq_atom {C : (cohN W).Cut} (l : C ≤ ((h.kit x).board u B).full)
    (z : h.q x u B 0 = (cohNuEta W).cut C) :
    (h.kit x).atom u B = C := by
  rw [← h.atom] at z
  rw [← W.nCut_νη (h.atom_le ..), z, W.nCut_νη l]

lemma atom_iso (surj : Function.Surjective f) (he : e.Full) :
    (h.kit x).atom u B = ((h.kit x).boardMap t u e).map ((h.kit x).atom t A) := by
  let d := (h.c x (f.trans u) (A.recolor (e.spr.trans B.tint) (e.ind.trans B.ink))).color
  have eq : (h.c x u B).pull (lift x e) = (h.c x t A).recolor d := by
    refine Cloth.ext _ ?_ (h.width_lift x t u e)
    ext i
    rcases i with (⟨(_|_),_⟩|_) <;> rfl
  have r : Function.Surjective (lift x e) := by
    rintro (⟨(i|j),_⟩|k)
    · exact (range_lift_anc ..).mpr (surj i)
    · exact (range_lift_spr ..).mpr (he.spr j)
    · exact (range_lift_ind ..).mpr (he.ind k)
  have tr : (h.c x t A).transfer (front x A) (front x A) d =
      (h.kit x).boardMap t u e := h.transfer_retag ..
  have m : Arr.On ((h.kit x).boardMap t u e) ((h.kit x).board t A) ((h.kit x).board u B) := by
    have y : (h.c x u B).canopy (front x B) =
        ((h.c x u B).pull (lift x e)).canopy (front x B ∘ lift x e) :=
      batch_reindex ((h.c x u B).commute_pane _) r
    rw [← tr, ← h.canopy, ← h.canopy, y, eq, front_lift]
    exact Cloth.transfer_on ..
  apply h.eq_atom
  · rw [← m.tgt]
    exact Arr.map_le_full ..
  · erw [(cohNuEta W).cut_mapT, h.atom]
    · exact h.q_iso x t u e 0 surj he
    · rw [m.src]
      exact h.atom_le ..

variable (e' : AtomEmb f' A' B)

omit [Fintype J] in
private lemma sep_anc (s : AtomSplit e e') (i j) : f i ≠ f' j :=
  fun eq => Set.disjoint_left.mp s.disj_anc ⟨i, eq⟩ ⟨j,rfl⟩
omit [Fintype J] in
private lemma sep_spr (s : AtomSplit e e') (i j) : e.spr i ≠ e'.spr j :=
  fun eq => Set.disjoint_left.mp s.disj_spr ⟨i, eq⟩ ⟨j,rfl⟩
omit [Fintype J] in
private lemma sep_ind (s : AtomSplit e e') (i j) : e.ind i ≠ e'.ind j :=
  fun eq => Set.disjoint_left.mp s.disj_ind ⟨i, eq⟩ ⟨j,rfl⟩

omit [Fintype J] in
lemma divides_lift (s : AtomSplit e e') : Divides (lift x e) (lift x e') where
  disj := by
    rintro (⟨(_|_),_⟩|_) (⟨(_|_),_⟩|_) <;>
      simp [lift, sep_anc e e' s, sep_spr e e' s, sep_ind e e' s]
  cover := by
    rintro (⟨(i|i),_⟩|i)
    · rw [range_lift_anc, range_lift_anc]; exact s.cover_anc _
    · rw [range_lift_spr, range_lift_spr]; exact s.cover_spr _
    · rw [range_lift_ind, range_lift_ind]; exact s.cover_ind _

omit [Fintype J] in
lemma edge_cross (s : AtomSplit e e') (i j) :
    B.leafEdges x (lift x e i) (lift x e' j) = 0 := by
  have a i : f i ∉ Set.range f' := fun ⟨j,h⟩ => sep_anc e e' s i j h.symm
  have b j : f' j ∉ Set.range f := fun ⟨i,h⟩ => sep_anc e e' s i j h
  have m i j : B.spr.mat (f i) (e'.spr j) = 0 := e'.mat_off (a i) j
  have m' i j : B.spr.mat (f' i) (e.spr j) = 0 := e.mat_off (b i) j
  rcases i with (⟨(_|_),_⟩|_) <;> rcases j with (⟨(_|_),_⟩|_) <;>
    simp [Atom.leafEdges, Atom.waves, lift, s.bg_cross, m, m', e.verts, e'.verts,
      Ind.ask_off _ _ (a _), Ind.ask_off _ _ (b _)]

lemma q_split (p) (s : AtomSplit e e') (he : e.Preserving) (he' : e'.Preserving) :
    h.q x u B p = h.q x (f.trans u) A (p ∘ f) * h.q x (f'.trans u) A' (p ∘ f') := by
  rw [q, (h.c x u B).qsec_split _ _ _ (divides_lift x e e' s),
    h.pull_lift x u _ he, h.pull_lift x u _ he', front_lift, front_lift,
    edge_lift, edge_lift, fins_lift, fins_lift]
  · rfl
  · simp [edge_cross x e e' s]

lemma atom_split (s : AtomSplit e e') (he : e.Preserving) (he' : e'.Preserving) :
    (h.kit x).atom u B =
      (h.kit x).atom (f.trans u) A * (h.kit x).atom (f'.trans u) A' := by
  apply h.eq_atom
  · rw [← h.canopy, Cloth.canopy_split _ _ (divides_lift x e e' s),
      h.pull_lift x u _ he, h.pull_lift x u _ he', front_lift, front_lift, h.canopy, h.canopy]
    exact Cut.mul_le_full (h.atom_le x (f.trans u) A) (h.atom_le x (f'.trans u) A')
  · erw [W.etaN_mul, h.atom, h.atom]
    exact h.q_split x u e e' 0 s he he'

lemma atom_free (m : A.spr.mat = 0) (v : ∀ k, (A.ind k).ask = 0) (b : A.bg = 0) :
    (h.kit x).atom t A = ((h.kit x).board t A).full := by
  apply h.eq_atom x t le_rfl
  have E : (A.leafEdges x).profile G = 0 := by
    apply Edges.ext
    rintro (⟨(_|_),_⟩|_) (⟨(_|_),_⟩|_) <;>
      simp [Atom.leafEdges, Atom.waves, m, v, b]
  rw [q, E, Atom.probe_zero, fins_zero, Cloth.qsec_free, h.canopy]
  exact ((cohNuEta W).cut_fullT _).symm

end Conjectures.Bsd.SpineP677.C10.Hut

end
