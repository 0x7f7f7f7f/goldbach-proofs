import Conjectures.Bsd.PortNeutralUnitary.A35

-- Ported from openai/math (Apache-2.0), BSD/RADCOM at 25d68c071b48.
noncomputable section
open OAI.NumberTheory.BSD.RADCOM
open PortAuxPortNeutralUnitary
open Conjectures.Bsd.RadcomMegaC07C08.Label (event_univ event_nonmeas event_compl event_inter law_apply)
open Conjectures.Bsd.SeedC03
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03

-- C03.Carpet.Cylinder.lean
section
section
noncomputable section
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Carpet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
section
variable {L M : Type*} [RankLat L] [RankLat M]

def Scales (f : L → M) (k : ℝ) := ∀ x y, gap (f x) (f y) = gap x y * k
namespace Scales
variable {f : L → M} {k : ℝ}

lemma of_sup (len_eq : ∀ x, len (f x) = len x * k)
    (sup : ∀ x y, f (x ⊔ y) = f x ⊔ f y) : Scales f k := by
  intro x y
  rw [gap_eq_sup, ← sup, len_eq, len_eq, ← sub_mul, ← gap_eq_sup]

lemma of_inf (len_eq : ∀ x, len (f x) = len x * k)
    (inf : ∀ x y, f (x ⊓ y) = f x ⊓ f y) : Scales f k := by
  intro x y
  rw [gap_eq, ← inf, len_eq, len_eq, ← sub_mul, ← gap_eq]
variable (h : Scales f k)
include h

lemma dist_eq (x y) : dist (f x) (f y) = dist x y * k := by
  rw [dist_eq_d1, dist_eq_d1]
  simp only [d1, h x y, h y x, add_mul]

lemma mono : Monotone f := fun _ _ he => by
  rw [← gap_eq_zero, h, gap_of_le he, zero_mul]

lemma le_iff (hk : k ≠ 0) (x y) : f x ≤ f y ↔ x ≤ y := by
  rw [← gap_eq_zero, h, mul_eq_zero, or_iff_left hk, gap_eq_zero]

lemma lipschitz : LipschitzWith k.toNNReal f :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [h.dist_eq, mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal k) dist_nonneg

lemma inf (x y) : f (x ⊓ y) = f x ⊓ f y := by
  refine eq_of_len_eq (le_inf (h.mono inf_le_left) (h.mono inf_le_right)) ?_
  have g : gap (f x) (f (x ⊓ y)) = gap (f x) (f y) := by rw [h, gap_inf, h]
  rwa [gap_of_ge (h.mono inf_le_left), gap_eq, sub_right_inj] at g

lemma sup (x y) : f (x ⊔ y) = f x ⊔ f y := by
  symm
  refine eq_of_len_eq (sup_le (h.mono le_sup_left) (h.mono le_sup_right)) ?_
  have g : gap (f (x ⊔ y)) (f y) = gap (f x) (f y) := by rw [h, gap_sup, h]
  rw [gap_of_ge (h.mono le_sup_right), gap_eq_sup, sub_left_inj] at g
  exact g.symm
end Scales
end
variable {S : Studio} (P : Carpet S) {A B C D : S.Obj}

lemma Scales.comap {Q : Carpet S}
    {u : P.Cut A → Q.Cut C} {v : P.Cut B → Q.Cut D} {k}
    (hu : Scales u k) (hv : Scales v k)
    (utop : u ⊤ = ⊤) (f : S.Hom A B) (g : S.Hom C D)
    (comm : ∀ x, v (P.map f x) = Q.map g (u x)) (y) :
    u (P.comap f y) = Q.comap g (v y) := by
  apply eq_of_len_eq
  · rw [← Q.gc, ← comm]
    exact hv.mono (P.map_comap_le ..)
  · have h : gap ⊤ (u (P.comap f y)) = gap ⊤ (Q.comap g (v y)) := by
      rw [← utop, hu, ← P.gap_map, ← hv, comm, Q.gap_map]
    rwa [gap_of_ge le_top, gap_of_ge le_top, sub_right_inj] at h

lemma rk_mul (A B) : P.rk (A * B) = P.rk A * P.rk B := by
  rw [rk, ← P.right_top A B, len_right]

lemma scales_right (A B) : Scales (fun x : P.Cut A => P.right x B) (P.rk B) :=
  .of_sup (fun _ => P.len_right ..) (fun _ _ => P.right_sup ..)

lemma monotone_right (A B) : Monotone (fun x : P.Cut A => P.right x B) :=
  (P.scales_right A B).mono

@[simp] lemma right_bot (A B) : P.right (⊥ : P.Cut A) B = ⊥ := by
  rw [← len_eq_zero, P.len_right, len_bot_eq, zero_mul]

lemma right_inf (x y : P.Cut A) (B) : P.right (x ⊓ y) B = P.right x B ⊓ P.right y B :=
  (P.scales_right A B).inf x y

lemma dist_right (x y : P.Cut A) (B) :
    dist (P.right x B) (P.right y B) = dist x y * P.rk B :=
  (P.scales_right A B).dist_eq x y

lemma right_comap (f : S.Hom A B) (y) (C) :
    P.right (P.comap f y) C = P.comap (S.tensor f (S.id C)) (P.right y C) :=
  (P.scales_right A C).comap P (P.scales_right B C) (P.right_top A C)
    f _ (fun x => P.right_map f x C) y

lemma map_whisker_right {f : S.Hom B C} (h : S.IsIso f) (x : P.Cut A) :
    P.map (S.whisker A f) (P.right x B) = P.right x C := by
  refine eq_of_len_eq (P.map_whisker_right_le ..) ?_
  rw [P.len_map_iso (h.whisker A), P.len_right, P.len_right]
  exact congrArg (len x * ·) (P.rk_iso h)

lemma braid_braid (x : P.Cut (A * B)) :
    P.map (S.braid B A) (P.map (S.braid A B) x) = x :=
  P.map_cancel (S.braid_braid A B) x

lemma braid_right (x : P.Cut A) (B) :
    P.map (S.braid A B) (P.right x B) = P.left B x :=
  rfl

lemma braid_left (A) (y : P.Cut B) :
    P.map (S.braid A B) (P.left A y) = P.right y A :=
  P.braid_braid _

lemma left_top (A B) : P.left A (⊤ : P.Cut B) = ⊤ := by
  rw [left, right_top, P.map_top (S.braid_iso ..)]

@[simp] lemma left_bot (A B) : P.left A (⊥ : P.Cut B) = ⊥ := by simp [left]

lemma len_left (A) (y : P.Cut B) : len (P.left A y) = P.rk A * len y := by
  rw [left, P.len_map_iso (S.braid_iso ..), len_right, mul_comm]

lemma left_sup (A) (y z : P.Cut B) :
    P.left A (y ⊔ z) = P.left A y ⊔ P.left A z := by
  rw [left, right_sup, P.map_sup]
  rfl

lemma scales_left (A B) : Scales (fun y : P.Cut B => P.left A y) (P.rk A) :=
  .of_sup (fun _ => (P.len_left ..).trans (mul_comm ..)) (P.left_sup A)

lemma monotone_left (A B) : Monotone (fun y : P.Cut B => P.left A y) :=
  (P.scales_left A B).mono

lemma left_inf (A) (y z : P.Cut B) : P.left A (y ⊓ z) = P.left A y ⊓ P.left A z :=
  (P.scales_left A B).inf y z

lemma dist_left (A) (y z : P.Cut B) :
    dist (P.left A y) (P.left A z) = P.rk A * dist y z :=
  ((P.scales_left A B).dist_eq y z).trans (mul_comm ..)

lemma one_left (y : P.Cut B) : P.map (S.transport (one_mul B)) (P.left 1 y) = y := by
  rw [left, S.braid_one_right, P.map_transport_map_transport]
  exact P.right_one y

lemma braid_nat (f : S.Hom A C) (g : S.Hom B D) (x) :
    P.map (S.braid C D) (P.map (S.tensor f g) x) =
      P.map (S.tensor g f) (P.map (S.braid A B) x) := by
  rw [← P.map_comp, S.braid_nat, P.map_comp]

lemma left_map (A) (g : S.Hom B C) (y) :
    P.left A (P.map g y) = P.map (S.whisker A g) (P.left A y) := by
  rw [left, right_map, P.braid_nat]
  rfl

lemma left_comap (A) (g : S.Hom B C) (z) :
    P.left A (P.comap g z) = P.comap (S.whisker A g) (P.left A z) :=
  (P.scales_left A B).comap P (P.scales_left A C) (P.left_top A B)
    g _ (P.left_map A g) z

lemma map_tensor_left_le (f : S.Hom A C) (y : P.Cut B) :
    P.map (S.tensor f (S.id B)) (P.left A y) ≤ P.left C y := by
  rw [left, ← P.braid_nat]
  exact P.monotone_map _ (P.map_whisker_right_le ..)

lemma map_tensor_left {f : S.Hom A C} (h : S.IsIso f) (y : P.Cut B) :
    P.map (S.tensor f (S.id B)) (P.left A y) = P.left C y := by
  rw [left, ← P.braid_nat]
  exact congrArg _ (P.map_whisker_right h y)

lemma right_left (A) (y : P.Cut B) (C) :
    P.map (S.transport (mul_assoc A B C)) (P.right (P.left A y) C)
      = P.left A (P.right y C) := by
  symm
  rw [left, S.braid_mul]
  simp only [P.map_comp, right_mul]
  rw [← Studio.whisker, P.map_whisker_right (S.braid_iso C A) y,
    ← P.right_mul y A C, P.map_transport_map_transport, Studio.transport_refl, P.map_id,
    ← right_map]
  rfl

lemma map_transport_eq (e : A = B) (x y) :
    P.map (S.transport e) x = y ↔ P.map (S.transport e.symm) y = x := by
  subst e; simp [eq_comm]

lemma braid_eq (x : P.Cut (A * B)) (y) :
    P.map (S.braid A B) x = y ↔ P.map (S.braid B A) y = x :=
  ⟨by rintro rfl; exact P.braid_braid _, by rintro rfl; exact P.braid_braid _⟩

lemma mul_left (A B) (z : P.Cut C) :
    P.map (S.transport (mul_assoc A B C)) (P.left (A * B) z)
      = P.left A (P.left B z) := by
  rw [P.map_transport_eq]
  symm
  rw [left, P.braid_eq, S.braid_mul]
  simp only [P.map_comp, P.map_transport_map_transport, Studio.transport_refl, P.map_id]
  rw [← Studio.whisker, ← P.left_map, P.braid_left,
    (P.map_transport_eq ..).mpr (P.right_left A z B), ← right_map,
    P.braid_left, P.right_mul]

lemma right_block (i : S.Hom A C) (j : S.Hom B C) (x y) (D) :
    P.right (P.block i j x y) D =
      P.block (S.tensor i (S.id D)) (S.tensor j (S.id D)) (P.right x D) (P.right y D) := by
  rw [block, block, right_sup, right_map, right_map]

lemma left_block (D) (i : S.Hom A C) (j : S.Hom B C) (x y) :
    P.left D (P.block i j x y) =
      P.block (S.whisker D i) (S.whisker D j) (P.left D x) (P.left D y) := by
  rw [block, block, left_sup, left_map, left_map]
section
variable {i : S.Hom A C} {j : S.Hom B C} {p : S.Hom C A} {q : S.Hom C B}
variable (d : S.Double i j p q)
include d

lemma block_right (w : P.Cut D) :
    P.block (S.whisker D i) (S.whisker D j) (P.right w A) (P.right w B) =
      P.right w C :=
  le_antisymm (sup_le (P.map_whisker_right_le ..) (P.map_whisker_right_le ..))
    ((P.le_block (d.whisker D) ..).mpr ⟨P.map_whisker_right_le .., P.map_whisker_right_le ..⟩)

lemma block_left (w : P.Cut D) :
    P.block (S.tensor i (S.id D)) (S.tensor j (S.id D)) (P.left A w) (P.left B w) =
      P.left C w :=
  le_antisymm (sup_le (P.map_tensor_left_le ..) (P.map_tensor_left_le ..))
    ((P.le_block (d.tensor D) ..).mpr ⟨P.map_tensor_left_le .., P.map_tensor_left_le ..⟩)
end

lemma braid_box (x : P.Cut A) (y : P.Cut B) :
    P.map (S.braid A B) (P.box x y) = P.box y x := by
  rw [box, P.map_inf (S.braid_iso ..), braid_right, braid_left, inf_comm]
  rfl

lemma len_box_comm (x : P.Cut A) (y : P.Cut B) :
    len (P.box x y) = len (P.box y x) := by
  rw [← P.braid_box x y, P.len_map_iso (S.braid_iso ..)]

lemma box_top (x : P.Cut A) (B) : P.box x (⊤ : P.Cut B) = P.right x B := by
  rw [box, left_top, inf_top_eq]

lemma top_box (A) (y : P.Cut B) : P.box (⊤ : P.Cut A) y = P.left A y := by
  rw [box, right_top, top_inf_eq]

@[simp] lemma box_bot (x : P.Cut A) (B) : P.box x (⊥ : P.Cut B) = ⊥ := by simp [box]

@[simp] lemma bot_box (A) (y : P.Cut B) : P.box (⊥ : P.Cut A) y = ⊥ := by simp [box]

lemma box_mono {x x' : P.Cut A} {y y' : P.Cut B} (hx : x ≤ x') (hy : y ≤ y') :
    P.box x y ≤ P.box x' y' :=
  inf_le_inf (P.monotone_right A B hx) (P.monotone_left A B hy)

lemma box_inf_box (x x' : P.Cut A) (y y' : P.Cut B) :
    P.box x y ⊓ P.box x' y' = P.box (x ⊓ x') (y ⊓ y') := by
  simp only [box, right_inf, left_inf]
  exact inf_inf_inf_comm ..

lemma box_inf_right (x : P.Cut A) (y : P.Cut B) (x') :
    P.box x y ⊓ P.right x' B = P.box (x ⊓ x') y := by
  rw [← box_top, box_inf_box, inf_top_eq]

lemma box_inf_left (x : P.Cut A) (y y' : P.Cut B) :
    P.box x y ⊓ P.left A y' = P.box x (y ⊓ y') := by
  rw [← top_box, box_inf_box, inf_top_eq]

lemma box_inf (x : P.Cut A) (y y' : P.Cut B) :
    P.box x (y ⊓ y') = P.box x y ⊓ P.box x y' := by rw [box_inf_box, inf_idem]

lemma inf_box (x x' : P.Cut A) (y : P.Cut B) :
    P.box (x ⊓ x') y = P.box x y ⊓ P.box x' y := by rw [box_inf_box, inf_idem]

lemma box_assoc (x : P.Cut A) (y : P.Cut B) (z : P.Cut C) :
    P.map (S.transport (mul_assoc A B C)) (P.box (P.box x y) z) =
      P.box x (P.box y z) := by
  simp only [box, right_inf, left_inf, map_transport_inf, right_mul, right_left, mul_left,
    inf_assoc]

lemma map_whisker_box_le (g : S.Hom B D) (x : P.Cut A) (y) :
    P.map (S.whisker A g) (P.box x y) ≤ P.box x (P.map g y) :=
  le_inf ((P.monotone_map _ inf_le_left).trans (P.map_whisker_right_le ..))
    ((P.monotone_map _ inf_le_right).trans_eq (P.left_map ..).symm)

lemma map_whisker_box {g : S.Hom B D} (h : S.IsIso g) (x : P.Cut A) (y) :
    P.map (S.whisker A g) (P.box x y) = P.box x (P.map g y) := by
  rw [box, box, P.map_inf (h.whisker A), P.map_whisker_right h, left_map]

lemma len_map_whisker_box (g : S.Hom B D) (x : P.Cut A) (y) :
    len (P.map (S.whisker A g) (P.box x y)) =
      len (P.box x y) - len (P.box x (y ⊓ P.comap g ⊥)) := by
  rw [len_map, ← box_inf_left, left_comap, left_bot]

def Orth (x : P.Cut A) (y : P.Cut B) : Prop := len (P.box x y) = len x * len y

lemma orth_comm (x : P.Cut A) (y : P.Cut B) : P.Orth x y ↔ P.Orth y x := by
  rw [Orth, Orth, len_box_comm, mul_comm]

lemma orth_top (x : P.Cut A) (B) : P.Orth x (⊤ : P.Cut B) := by
  rw [Orth, box_top, len_right]

lemma map_whisker_box_of_orth (g : S.Hom B D) {x : P.Cut A} {y}
    (ho : P.Orth x y) (hk : P.Orth x (y ⊓ P.comap g ⊥)) (hi : P.Orth x (P.map g y)) :
    P.map (S.whisker A g) (P.box x y) = P.box x (P.map g y) := by
  refine eq_of_len_eq (P.map_whisker_box_le ..) ?_
  rw [len_map_whisker_box, ho, hk, hi, len_map, mul_sub]
namespace Pure
variable {P} (h : P.Pure)
include h

lemma orth (x : P.Cut A) (y : P.Cut B) : P.Orth x y := h.len_box ..

lemma map_whisker_box (g : S.Hom B D) (x : P.Cut A) (y) :
    P.map (S.whisker A g) (P.box x y) = P.box x (P.map g y) :=
  P.map_whisker_box_of_orth _ (h.orth ..) (h.orth ..) (h.orth ..)

lemma map_tensor_left_box (f : S.Hom A C) (x) (y : P.Cut B) :
    P.map (S.tensor f (S.id B)) (P.box x y) = P.box (P.map f x) y := by
  rw [← P.braid_box y x, ← P.braid_nat, ← Studio.whisker, h.map_whisker_box, braid_box]

lemma map_tensor_box (f : S.Hom A C) (g : S.Hom B D) (x y) :
    P.map (S.tensor f g) (P.box x y) = P.box (P.map f x) (P.map g y) := by
  rw [← S.id_comp_tensor, P.map_comp, h.map_tensor_left_box, ← Studio.whisker, h.map_whisker_box]

lemma scales_box_left (A) (y : P.Cut B) : Scales (fun x : P.Cut A => P.box x y) (len y) :=
  .of_inf (fun _ => h.orth ..) (fun _ _ => P.inf_box ..)

lemma scales_box_right (x : P.Cut A) (B) : Scales (fun y : P.Cut B => P.box x y) (len x) :=
  .of_inf (fun _ => (h.len_box ..).trans (mul_comm ..)) (P.box_inf x)

lemma box_sup (x : P.Cut A) (y y' : P.Cut B) :
    P.box x (y ⊔ y') = P.box x y ⊔ P.box x y' :=
  (h.scales_box_right x B).sup y y'

lemma sup_box (x x' : P.Cut A) (y : P.Cut B) :
    P.box (x ⊔ x') y = P.box x y ⊔ P.box x' y :=
  (h.scales_box_left A y).sup x x'
end Pure
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Carpet
end
end
end

-- C03.Carpet.RenderAPI.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Carpet.Render
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {S : Studio} {P : Carpet S} {G : Sheet} [G.Tensor] [G.Rectangle] [G.Length]
variable (R : P.Render G) {A B C D : S.Obj}

@[simp] lemma src (l : R.Link A) (m : R.Link B) (f) :
    (R.arr l m f).src = R.ob l := (R.arr_on l m f).src

@[simp] lemma tgt (l : R.Link A) (m : R.Link B) (f) :
    (R.arr l m f).tgt = R.ob m := (R.arr_on l m f).tgt
section
variable (l : R.Link A) (m : R.Link B)

def arrRun (x : G.El) : S.Hom A B →+ G.El :=
  AddMonoidHom.mk' (fun f => R.arr l m f x) (by
    intro f g
    rw [arr_add]
    exact Arr.add_apply ((R.arr_on ..).par (R.arr_on ..)) x)

lemma arr_zero : R.arr l m 0 = (R.ob l).zero (R.ob m) :=
  Arr.ext (R.src ..) (R.tgt ..) fun x => map_zero (R.arrRun l m x)

lemma arr_neg (f) : R.arr l m (-f) = - R.arr l m f :=
  Arr.ext (by simp) (by simp) fun x => map_neg (R.arrRun l m x) f

lemma arr_sub (f g) : R.arr l m (f - g) = R.arr l m f - R.arr l m g := by
  rw [sub_eq_add_neg, arr_add, arr_neg]; rfl

lemma arr_fst : R.arr (R.plus l m) l (S.fst A B) = (R.ob l).fst (R.ob m) := by
  apply Arr.src_plus_ext ((R.src ..).trans (R.ob_plus ..)) rfl
  · rw [Ob.fst_inl, ← R.arr_inl, ← R.arr_comp, S.fst_inl, R.arr_id]
  · rw [Ob.fst_inr, ← R.arr_inr, ← R.arr_comp, S.fst_inr, R.arr_zero]

lemma arr_snd : R.arr (R.plus l m) m (S.snd A B) = (R.ob l).snd (R.ob m) := by
  apply Arr.src_plus_ext ((R.src ..).trans (R.ob_plus ..)) rfl
  · rw [Ob.snd_inl, ← R.arr_inl, ← R.arr_comp, S.snd_inl, R.arr_zero]
  · rw [Ob.snd_inr, ← R.arr_inr, ← R.arr_comp, S.snd_inr, R.arr_id]
variable (n : R.Link C) (p : R.Link D)

lemma arr_pair (f g) :
    R.arr n (R.plus l m) (S.pair f g) = (R.arr n l f).pair (R.arr n m g) := by
  rw [Builder.Preadd.pair, arr_add, R.arr_comp l, R.arr_comp m, arr_inl, arr_inr,
    Arr.pair, tgt, tgt]

lemma arr_copair (f g) :
    R.arr (R.plus l m) n (S.copair f g) = (R.arr l n f).copair (R.arr m n g) := by
  rw [Builder.Preadd.copair, arr_add, R.arr_comp l, R.arr_comp m, arr_fst, arr_snd,
    Arr.copair, src, src]

lemma arr_plusMap (f g) :
    R.arr (R.plus l m) (R.plus n p) (S.plusMap f g) = (Sheet.HasPlus.plus (R.arr l n f) (R.arr m p g)) := by
  rw [Builder.Preadd.plusMap, arr_pair, R.arr_comp l, R.arr_comp m, arr_fst, arr_snd,
    Arr.plus_eq_pair, src, src]

lemma arr_whisker (g) :
    R.arr (R.mul l m) (R.mul l n) (S.whisker A g) = (R.ob l).id * R.arr m n g := by
  rw [Studio.whisker, arr_tensor, arr_id]

lemma arr_iso {f} (h : S.IsIso f) : (R.arr l m f).Iso := by
  constructor
  · apply Arr.mono_of_left_inv (g := R.arr m l h.inv)
    rw [← arr_comp, h.inv_comp, arr_id, src]
  · apply Arr.epi_of_right_inv (g := R.arr m l h.inv)
    rw [← arr_comp, h.comp_inv, arr_id, tgt]

lemma arr_inv {f : S.Hom A B} (h : S.IsIso f) : R.arr m l h.inv = (R.arr l m f).inv := by
  symm
  apply (R.arr_iso l m h).inv_eq_of_left (by simp)
  rw [← arr_comp, h.inv_comp, arr_id, src]

lemma link_ext {m m' : R.Link B} {f} (h : S.IsIso f)
    (e : R.arr l m f = R.arr l m' f) : m = m' := by
  apply R.ext_link
  rw [← h.comp_inv, R.arr_comp l, ← e, ← arr_comp, h.comp_inv, arr_id]

lemma lift_wire {f : S.Hom A B} (h : S.IsIso f) (g : G.Arr) (hg : g.Iso)
    (hs : g.src = R.ob l) :
    ∃ m, R.arr l m f = g := by
  let m := R.pick B
  obtain ⟨p, hp⟩ := R.lift_iso m ((Sheet.Arr.comp g (R.arr m l h.inv)))
    (hg.comp (R.arr_iso m l h.inv_iso) (by simp [hs])) (by simp)
  refine ⟨p, ?_⟩
  rw [← S.id_comp f, R.arr_comp m, hp, Arr.comp_assoc, ← arr_comp, h.inv_comp,
    arr_id, Arr.comp_id hs]

lemma lift_id {f : S.Hom A B} (h : S.IsIso f) :
    ∃ m, R.arr l m f = (R.ob l).id :=
  R.lift_wire l h _ (Ob.iso_id _) rfl
end
section
variable (l : R.Link A)

def castLink (e : A = B) : R.Link B := e ▸ l

lemma ob_castLink (e : A = B) : R.ob (R.castLink l e) = R.ob l := by
  subst e; rfl

lemma arr_castLink (e : A = B) :
    R.arr l (R.castLink l e) (S.transport e) = (R.ob l).id := by
  subst e
  exact R.arr_id l

lemma castLink_eq {m : R.Link B} (e : A = B)
    (h : R.arr l m (S.transport e) = (R.ob l).id) : R.castLink l e = m :=
  R.link_ext l (S.transport_iso e) ((R.arr_castLink l e).trans h.symm)

lemma cast_one_mul : R.castLink (R.mul R.one l) (one_mul A) = l := by
  apply castLink_eq; rw [coherence_one_mul, ob_mul, ob_one, one_mul]

lemma cast_mul_one : R.castLink (R.mul l R.one) (mul_one A) = l := by
  apply castLink_eq; rw [coherence_mul_one, ob_mul, ob_one, mul_one]

lemma cast_mul_assoc (m : R.Link B) (n : R.Link C) :
    R.castLink (R.mul (R.mul l m) n) (mul_assoc A B C) = R.mul l (R.mul m n) := by
  apply castLink_eq; rw [coherence_mul_assoc, ob_mul, ob_mul]
end
section
variable (l : R.Link A)

lemma cut_le (x) : R.cut l x ≤ (R.ob l).full := by
  rw [← cut_top, cut_le_cut]; exact le_top

lemma cut_injective : Function.Injective (R.cut l) :=
  fun _ _ h => le_antisymm ((R.cut_le_cut ..).mp h.le) ((R.cut_le_cut ..).mp h.ge)

def back (u : G.Cut) : P.Cut A := (R.cut_surj l (u := u ⊓ (R.ob l).full) inf_le_right).choose

lemma cut_back_eq (u : G.Cut) : R.cut l (R.back l u) = u ⊓ (R.ob l).full :=
  (R.cut_surj l inf_le_right).choose_spec

lemma cut_back {u : G.Cut} (h : u ≤ (R.ob l).full) : R.cut l (R.back l u) = u := by
  rw [cut_back_eq, inf_of_le_left h]

lemma back_cut (x) : R.back l (R.cut l x) = x :=
  R.cut_injective l (R.cut_back l (R.cut_le ..))

def cutEquiv : P.Cut A ≃o Set.Iic (R.ob l).full where
  toFun x := ⟨_, R.cut_le l x⟩
  invFun u := R.back l u
  left_inv := R.back_cut l
  right_inv u := Subtype.ext (R.cut_back l u.2)
  map_rel_iff' := R.cut_le_cut ..

lemma cut_le_iff (x u) : R.cut l x ≤ u ↔ x ≤ R.back l u := by
  rw [← R.cut_le_cut, cut_back_eq, le_inf_iff, and_iff_left (R.cut_le ..)]

lemma cut_bot : R.cut l ⊥ = ⊥ := bot_unique ((R.cut_le_iff ..).mpr bot_le)

lemma cut_sup (x y) : R.cut l (x ⊔ y) = R.cut l x ⊔ R.cut l y :=
  congrArg Subtype.val ((R.cutEquiv l).map_sup x y)

lemma cut_inf (x y) : R.cut l (x ⊓ y) = R.cut l x ⊓ R.cut l y :=
  congrArg Subtype.val ((R.cutEquiv l).map_inf x y)

lemma rk : (R.ob l).rk = P.rk A := by
  rw [Ob.rk, ← cut_top, len_cut]

lemma gap_cut (x y) : gap (R.cut l x) (R.cut l y) = gap x y := by
  rw [gap_eq, ← cut_inf, len_cut, len_cut, ← gap_eq]

lemma dist_cut (x y) : dist (R.cut l x) (R.cut l y) = dist x y := by
  rw [Cut.dist_eq, dist_eq_d1]
  simp only [d1, gap_cut]

lemma isometry_cut : Isometry (R.cut l) := .of_dist_eq (R.dist_cut l)

lemma lipschitz_back : LipschitzWith 1 (R.back l) :=
  .of_dist_le_mul fun u v => by
    rw [← R.dist_cut l, cut_back_eq, cut_back_eq, NNReal.coe_one, one_mul]
    exact d1_inf_right_le ..
variable (m : R.Link B)

lemma cut_comap (f : S.Hom A B) (y) :
    R.cut l (P.comap f y) = (R.arr l m f).comap (R.cut m y) := by
  obtain ⟨z, hz⟩ := R.cut_surj l (u := (R.arr l m f).comap (R.cut m y))
    (by rw [← R.src l m f]; exact Arr.comap_le_full ..)
  rw [← hz]
  apply congrArg (R.cut l)
  exact eq_of_forall_le_iff fun x => by
    rw [← P.gc, ← R.cut_le_cut m, R.cut_map l m, ← R.cut_le_cut l x z, hz,
      Arr.map_le_iff_le_comap (by rw [src]; exact R.cut_le ..)]

lemma cut_plus (x y) :
    R.cut (R.plus l m) (P.plus x y) = (R.ob l).box (R.ob m) (R.cut l x) (R.cut m y) := by
  rw [Carpet.plus, block, cut_sup, R.cut_map l, R.cut_map m, arr_inl, arr_inr]
  rfl

lemma cut_graph (f) :
    R.cut (R.plus l m) (P.graph f) = (R.arr l m f).graph := by
  rw [graph, R.cut_map l, cut_top, arr_pair, arr_id,
    Arr.graph, src, Arr.im]
  rfl

lemma cut_right (x) :
    R.cut (R.mul l m) (P.right x B) = R.cut l x * (R.ob m).full := by
  rw [← box_top, cut_box, cut_top]

lemma cut_left (y) :
    R.cut (R.mul l m) (P.left A y) = (R.ob l).full * R.cut m y := by
  rw [← top_box, cut_box, cut_top]

lemma cut_elbow (x x' y y') :
    R.cut (R.mul l m) (P.elbow x x' y y') =
      R.cut l x * R.cut m y' ⊔ R.cut l x' * R.cut m y := by
  rw [elbow, cut_sup, cut_box, cut_box]
end
section
variable (l : R.Link A) (m : R.Link B) (n : R.Link C)

lemma arr_flip :
    R.arr (R.plus l m) (R.plus m l) (S.flip A B) = (R.ob l).plusSwap (R.ob m) := by
  have e : S.flip A B = S.pair (S.snd A B) (S.fst A B) := by
    apply S.copair_ext <;> apply S.pair_ext <;>
      simp [Studio.flip, S.pair_comp]
  rw [e, arr_pair, arr_snd, arr_fst]
  rfl

lemma arr_tailFlip :
    R.arr (R.plus l (R.plus m n)) (R.plus l (R.plus n m)) (S.tailFlip A B C) =
      (Sheet.HasPlus.plus ((R.ob l).id) ((R.ob m).plusSwap (R.ob n))) := by
  rw [Studio.tailFlip, arr_plusMap, arr_id, arr_flip]

lemma arr_plusAssoc :
    R.arr (R.plus (R.plus l m) n) (R.plus l (R.plus m n)) (S.plusAssoc A B C) =
      (R.ob l).plusAssoc (R.ob m) (R.ob n) := by
  have e : S.plusAssoc A B C =
      S.pair (S.comp (S.fst ..) (S.fst ..))
        (S.pair (S.comp (S.snd ..) (S.fst ..)) (S.snd ..)) := by
    apply S.pair_ext
    case' h₂ => apply S.pair_ext
    all_goals
      simp [Studio.plusAssoc, S.comp_copair, ← S.comp_assoc]
      apply S.copair_ext
      · apply S.copair_ext <;> simp [S.comp_assoc]
      · simp [S.comp_assoc]
  rw [e, arr_pair, arr_pair, R.arr_comp (R.plus l m), R.arr_comp (R.plus l m)]
  simp only [arr_fst, arr_snd, ob_plus]
  rfl

private lemma copair_inv {i : S.Hom A C} {j : S.Hom B C} {p q} (d : S.Double i j p q) :
    d.copair_iso.inv = S.pair p q :=
  d.copair_iso.cancel_left (by rw [d.copair_iso.comp_inv, S.copair_pair, d.sum])

lemma arr_disLeft_inv :
    R.arr (R.mul l (R.plus m n)) (R.plus (R.mul l m) (R.mul l n))
        (S.disLeft_iso A B C).inv =
      (R.ob l).mulPlus (R.ob m) (R.ob n) := by
  have e : (S.disLeft_iso A B C).inv = _ := copair_inv ((S.double B C).whisker A)
  rw [e, arr_pair, arr_whisker, arr_whisker, arr_fst, arr_snd]
  rfl

lemma arr_disRight_inv :
    R.arr (R.mul (R.plus l m) n) (R.plus (R.mul l n) (R.mul m n))
        (S.disRight_iso A B C).inv =
      (R.ob l).plusMul (R.ob m) (R.ob n) := by
  have e : (S.disRight_iso A B C).inv = _ := copair_inv ((S.double A B).tensor C)
  rw [e, arr_pair, arr_tensor, arr_tensor, arr_fst, arr_snd, arr_id]
  rfl
end
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Carpet.Render
end
end
end

-- Hub.Compare.View.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Carpet
open Sheet Coh PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Log Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {I : Type 1} {W V : Coh}

structure View (P : Carpet (studio I)) (A : W.Anchors I) where
  cut {x : Expr I} : P.Cut x → W.G.Cut
  le {x} (u : P.Cut x) : cut u ≤ A.top x
  top (x) : cut (⊤ : P.Cut x) = A.top x
  bot (x) : cut (⊥ : P.Cut x) = ⊥
  inf {x} (u v : P.Cut x) : cut (u ⊓ v) = cut u ⊓ cut v
  sup {x} (u v : P.Cut x) : cut (u ⊔ v) = cut u ⊔ cut v
  map {x y} (f : PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Log.Hom x y) (u) : cut (P.map f u) = (A.arr f).map (cut u)
  comap {x y} (f : PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Log.Hom x y) (u) : cut (P.comap f u) = (A.arr f).comap (cut u)
  right {x} (u : P.Cut x) (y) : cut (P.right u y) = cut u * A.top y
  len_cut {x} (u : P.Cut x) : len (cut u) = len u
  reg {x} {u : P.Cut x} : P.Reg u → W.Reg (A.bun x) (cut u)
  deg {x} {u : P.Cut x} : P.Reg u → W.deg (A.bun x) (cut u) = P.deg u

structure Paint (P : Carpet (studio I)) (A : W.Anchors I) where
  cut (x : Expr I) : W.G.Cut → P.Cut x
  top (x) : cut x (A.top x) = ⊤
  bot (x) : cut x ⊥ = ⊥
  inf {x U V} : U ≤ A.top x → V ≤ A.top x →
    cut x (U ⊓ V) = cut x U ⊓ cut x V
  sup {x U V} : U ≤ A.top x → V ≤ A.top x →
    cut x (U ⊔ V) = cut x U ⊔ cut x V
  map {x y} (f : PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Log.Hom x y) {U} : U ≤ A.top x →
    cut y ((A.arr f).map U) = P.map f (cut x U)
  comap {x y} (f : PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Log.Hom x y) {U} : U ≤ A.top y →
    cut x ((A.arr f).comap U) = P.comap f (cut y U)
  right {x U} (y) : U ≤ A.top x → cut (x * y) (U * A.top y) = P.right (cut x U) y
  len_cut {x U} : U ≤ A.top x → len (cut x U) = len U
  reg {x U} : W.Reg (A.bun x) U → P.Reg (cut x U)
  deg {x U} : W.Reg (A.bun x) U → P.deg (cut x U) = W.deg (A.bun x) U
variable {P : Carpet (studio I)} {A : W.Anchors I} {B : V.Anchors I}

def Paint.comparison (p : P.Paint A) (v : P.View B) : Comparison A B where
  cut x U := v.cut (p.cut x U)
  le _ := v.le _
  top x := by rw [p.top, v.top]
  bot x := by rw [p.bot, v.bot]
  inf h k := by rw [p.inf h k, v.inf]
  sup h k := by rw [p.sup h k, v.sup]
  map f _ h := by rw [p.map _ h, v.map]
  comap f _ h := by rw [p.comap _ h, v.comap]
  right y h := by rw [p.right y h, v.right]
  len_cut h := by rw [v.len_cut, p.len_cut h]
  reg h := v.reg (p.reg h)
  deg h := by rw [v.deg (p.reg h), p.deg h]
namespace View

def push (v : P.View A) (c : Comparison A B) : P.View B where
  cut {x} u := c.cut x (v.cut u)
  le u := c.le (v.le u)
  top x := by rw [v.top, c.top]
  bot x := by rw [v.bot, c.bot]
  inf u w := by rw [v.inf, c.inf (v.le u) (v.le w)]
  sup u w := by rw [v.sup, c.sup (v.le u) (v.le w)]
  map f u := by rw [v.map, c.map _ (v.le u)]
  comap f u := by rw [v.comap, c.comap _ (v.le u)]
  right u y := by rw [v.right, c.right _ (v.le u)]
  len_cut u := by rw [c.len_cut (v.le u), v.len_cut]
  reg h := c.reg (v.reg h)
  deg h := by rw [c.deg (v.reg h), v.deg h]
variable (v : P.View A) {x y : Expr I}

lemma gap_cut (u w : P.Cut x) : gap (v.cut u) (v.cut w) = gap u w := by
  rw [gap_eq, ← v.inf, v.len_cut, v.len_cut, ← gap_eq]

lemma dist_cut (u w : P.Cut x) : dist (v.cut u) (v.cut w) = dist u w := by
  rw [Cut.dist_eq, dist_eq_d1]; simp [d1,v.gap_cut]

lemma injective : Function.Injective (v.cut (x := x)) := by
  intro u w h
  rwa [← dist_eq_zero, ← v.dist_cut, dist_eq_zero]

lemma cut_le_cut (u w : P.Cut x) : v.cut u ≤ v.cut w ↔ u ≤ w := by
  rw [← sup_eq_right, ← v.sup, v.injective.eq_iff, sup_eq_right]

lemma left [W.Strict] (x) (u : P.Cut y) : v.cut (P.left x u) = A.top x * v.cut u := by
  have eq : A.arr ((studio I).braid y x) = (A.host y).swap (A.host x) := by
    simp [A.arr_eq, A.host_eq]
  rw [Carpet.left, v.map, v.right, eq, Ob.map_swap_mul (v.le _) le_rfl]

lemma box [W.Strict] (u : P.Cut x) (w : P.Cut y) :
    v.cut (P.box u w) = v.cut u * v.cut w := by
  rw [Carpet.box, v.inf, v.right, v.left, Cut.exchange (v.le _) (v.le _)]
section
variable [W.Strict]

lemma graph (f : PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Log.Hom x y) :
    v.cut (P.graph f) = (A.arr f).graph := by
  rw [Carpet.graph, v.map, v.top, Arr.graph, Arr.im, A.arr_eq, A.arr_eq, Anchors.top, A.host_eq]
  simp

lemma plus (u : P.Cut x) (w : P.Cut y) :
    v.cut (P.plus u w) = (A.host x).box (A.host y) (v.cut u) (v.cut w) := by
  rw [Carpet.plus, Carpet.block, v.sup, v.map, v.map, A.arr_eq, A.arr_eq]
  simp [A.host_eq, Ob.box]
end

include v in
lemma rk (x) : P.rk x = W.r (A.bun x) := by
  rw [Carpet.rk, ← v.len_cut, v.top]
  rfl

include v in
lemma total (x) : P.total x = W.d (A.bun x) := by
  have h : P.Reg (⊤ : P.Cut x) := (P.full x).top
  rw [Carpet.total, ← v.deg h, v.top, Anchors.top, Anchors.host, W.deg_full]

def back (x : Expr I) : W.G.Cut → P.Cut x := Function.invFun v.cut

lemma back_cut (u : P.Cut x) : v.back x (v.cut u) = u :=
  Function.leftInverse_invFun v.injective u

structure Exact : Prop where
  surj {x : Expr I} {U} : U ≤ A.top x → ∃ u : P.Cut x, v.cut u = U
  reg {x : Expr I} (u : P.Cut x) : W.Reg (A.bun x) (v.cut u) → P.Reg u
namespace Exact
variable {v}

lemma cut_back (h : v.Exact) {U} (hu : U ≤ A.top x) : v.cut (v.back x U) = U := by
  obtain ⟨u,rfl⟩ := h.surj hu
  rw [v.back_cut]

lemma reg_back (h : v.Exact) {U} (hu : W.Reg (A.bun x) U) : P.Reg (v.back x U) :=
  h.reg _ (by rw [h.cut_back hu.le]; exact hu)

def paint (h : v.Exact) : P.Paint A where
  cut := v.back
  top x := by rw [← v.top x, v.back_cut]
  bot x := by rw [← v.bot x, v.back_cut]
  inf hu hw := by
    obtain ⟨u,rfl⟩ := h.surj hu
    obtain ⟨w,rfl⟩ := h.surj hw
    rw [← v.inf, v.back_cut, v.back_cut, v.back_cut]
  sup hu hw := by
    obtain ⟨u,rfl⟩ := h.surj hu
    obtain ⟨w,rfl⟩ := h.surj hw
    rw [← v.sup, v.back_cut, v.back_cut, v.back_cut]
  map f _ hu := by
    obtain ⟨u,rfl⟩ := h.surj hu
    rw [← v.map, v.back_cut, v.back_cut]
  comap f _ hu := by
    obtain ⟨u,rfl⟩ := h.surj hu
    rw [← v.comap, v.back_cut, v.back_cut]
  right y hu := by
    obtain ⟨u,rfl⟩ := h.surj hu
    rw [← v.right, v.back_cut, v.back_cut]
  len_cut hu := by rw [← v.len_cut, h.cut_back hu]
  reg := h.reg_back
  deg hu := by rw [← v.deg (h.reg_back hu), h.cut_back hu.le]
end Exact
end View
namespace Realization
variable (R : P.Realization W)

def anchors : W.Anchors I where
  val := R.colors
  ok := R.bundle_colors

lemma anchors_bun (x : Expr I) : R.anchors.bun x = R.bun (R.mark x) := (R.bun_mark x).symm

lemma anchors_host (x : Expr I) : R.anchors.host x = R.ob (R.mark x) := by
  rw [Anchors.host, R.anchors_bun, R.eta]

lemma anchors_top (x : Expr I) : R.anchors.top x = (R.ob (R.mark x)).full := by
  rw [Anchors.top, R.anchors_host]
variable [W.Strict]

lemma anchors_arr {x y} (f : PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Log.Hom x y) :
    R.anchors.arr f = R.arr (R.mark x) (R.mark y) f := by
  have e : R.anchors.fiber = R.hosts := funext fun i => R.eta_colors i
  rw [R.anchors.arr_eq, R.arr_mark, e]

def view : P.View R.anchors where
  cut {x} := R.cut (R.mark x)
  le u := by rw [R.anchors_top]; exact R.cut_le ..
  top x := by rw [R.anchors_top, R.cut_top]
  bot x := by exact R.cut_bot _
  inf u w := by exact R.cut_inf _ u w
  sup u w := by exact R.cut_sup _ u w
  map f u := by rw [R.anchors_arr, R.cut_map (R.mark _)]
  comap f u := by rw [R.anchors_arr, R.cut_comap _ (R.mark _)]
  right u y := by rw [R.anchors_top, R.mark_mul, R.cut_right]
  len_cut u := R.len_cut _ u
  reg h := by rw [R.anchors_bun, R.reg]; exact h
  deg h := by rw [R.anchors_bun, R.deg _ h]

lemma view_exact : R.view.Exact where
  surj h := by exact R.cut_surj _ ((R.anchors_top _) ▸ h)
  reg u h := by
    rw [← R.reg (R.mark _), ← R.anchors_bun]
    exact h
end Realization
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Carpet
end
end
end

-- C06.Split.Return.Tail.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Ob
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split.Tail
open Sheet Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Log
variable {I : Type 1} {W : Coh}
variable (A : W.Anchors I) (B : W.C.Ob)
section
variable {x y z : Expr I}

abbrev target (x : Expr I) : W.G.Ob := A.host x * gen B

abbrev arrow (f : PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Log.Hom x y) : W.G.Arr := A.arr f * (gen B).id

abbrev right (x : Expr I) (u : W.G.Cut) (y : Expr I) : W.G.Cut :=
  cyl (gen B) (A.host x) (A.host y) u
end

structure Stable (M : Expr I → Set W.G.Cut) : Prop where
  top (x) : (target A B x).full ∈ M x
  le {x u} : u ∈ M x → u ≤ (target A B x).full
  bot (x) : ⊥ ∈ M x
  sup {x u v} : u ∈ M x → v ∈ M x → u ⊔ v ∈ M x
  inf {x u v} : u ∈ M x → v ∈ M x → u ⊓ v ∈ M x
  map {x y u} (f : PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Log.Hom x y) : u ∈ M x → (arrow A B f).map u ∈ M y
  left {y u} (x) : u ∈ M y → A.top x * u ∈ M (x*y)

structure TailData where
  bundle : W.Bundle B
  rk : (gen B).rk = 1
  M : Expr I → Set W.G.Cut
  N : Expr I → Set W.G.Cut
  ms : Stable A B M
  ns : Stable A B N
  sub {x} : N x ⊆ M x
  closed (x) : IsClosed (M x)
  reg {x u} : u ∈ N x → W.Reg (A.bun x * B) u
  usc (x) : IsClosed {z : W.G.Cut × ℝ | z.1 ∈ N x ∧ z.2 ≤ W.deg (A.bun x * B) z.1}
variable {x y z : Expr I}

theorem on_arrow (f : PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Log.Hom x y) :
    (Sheet.Arr.On (arrow A B f) (target A B x) (target A B y)) := by exact Arr.on_iff.mpr ⟨Eq.trans (Arr.src_mul (A.arr f) (gen B).id) (Eq.trans (congrArg (fun x => x * (gen B).id.src) (Anchors.src_arr A f)) (congrArg (fun x_1 => A.host x * x_1) (Ob.src_id (gen B)))), Eq.trans (Arr.tgt_mul (A.arr f) (gen B).id) (Eq.trans (congrArg (fun x => x * (gen B).id.tgt) (Anchors.tgt_arr A f)) (congrArg (fun x => A.host y * x) (Ob.tgt_id (gen B))))⟩
variable [W.Strict]

theorem target_eq (x : Expr I) : target A B x = gen (A.bun x * B) := by
  simp [target, gen, Anchors.host, W.η.ob_mul]

theorem arrow_id (x : Expr I) : arrow A B (((studio I)).id x) = (target A B x).id := by
  simp [arrow, target, A.arr_eq, A.host_eq, Ob.id_mul]

theorem arrow_zero (x y : Expr I) :
    arrow A B (0 : ((studio I)).Hom x y) = (target A B x).zero (target A B y) := by
  simp [arrow, target, A.arr_eq, A.host_eq]

theorem arrow_comp (g : ((studio I)).Hom y z) (f : ((studio I)).Hom x y) :
    arrow A B (((studio I)).comp g f) = (Sheet.Arr.comp (arrow A B g) (arrow A B f)) := by
  simp [arrow, A.arr_eq, Arr.comp_mul_id]

theorem arrow_sub (f g : ((studio I)).Hom x y) :
    arrow A B (f - g) = arrow A B f - arrow A B g := by
  simp [arrow, A.arr_eq, sub_eq_add_neg]
  exact Arr.sub_mul_arr (f := Hom.eval A.fiber f) (g := Hom.eval A.fiber g)
    ⟨by simp, by simp⟩ _

theorem arrow_transport (h : x = y) :
    arrow A B (((studio I)).transport h) = (target A B x).id := by
  subst y; exact arrow_id ..

theorem arrow_braid (x y : Expr I) :
    arrow A B (((studio I)).braid x y) = (A.host x).swap (A.host y) * (gen B).id := by
  simp [arrow, A.arr_eq, A.host_eq]

theorem target_mul (x y : Expr I) :
    target A B (x*y) = A.host x * A.host y * gen B := by
  simp [target, A.host_mul]
open Sheet.Arr Sheet.Ob

private theorem kern (x y : Expr I) :
    (arrow A B (((studio I)).snd x y)).ker = (arrow A B (((studio I)).inl x y)).im := by
  simp [arrow, A.arr_eq]
  rw [ker_mul_id, ker_snd, im_mul, im_inl, im_id]
variable {A B} {M : Expr I → Set W.G.Cut} {u : W.G.Cut}
variable (h : Stable A B M)
namespace Stable
include h

omit [W.Strict] in
theorem im (f : ((studio I)).Hom x y) : (arrow A B f).im ∈ M y := by
  (focus (rewrite [← map_full (f := arrow A B f) (X := target A B x)]; rotate_left; exact Eq.trans (src_mul (A.arr f) (gen B).id) (Eq.trans (congrArg (fun x => x * (gen B).id.src) (Anchors.src_arr A f)) (congrArg (fun x_1 => A.host x * x_1) (src_id (gen B)))); try with_reducible rfl))
  exact h.map _ (h.top _)

private theorem comap_snd (x) (hu : u ∈ M y) :
    (arrow A B (((studio I)).snd x y)).comap u ∈ M ((Sheet.HasPlus.plus x y)) := by
  have E : (arrow A B (((studio I)).snd x y)).map ((arrow A B (((studio I)).inr x y)).map u) = u := by
    rw [← map_comp, ← arrow_comp, ((studio I)).snd_inr, arrow_id, map_id, inf_of_le_left (h.le hu)]
  rw [← E, comap_map, kern]
  rw [(on_arrow A B (((studio I)).snd x y)).src]
  exact h.sup (h.im _) (h.inf (h.map _ hu) (h.top _))

theorem comap (f : ((studio I)).Hom x y) (hu : u ∈ M y) : (arrow A B f).comap u ∈ M x := by
  have h' := h.map (((studio I)).fst x y) <| h.inf (h.im (((studio I)).pair (((studio I)).id x) f)) (h.comap_snd x hu)
  (focus (rewrite [← map_comap, ← map_comp, ← comap_comp, ← arrow_comp, ← arrow_comp,
    ((studio I)).fst_pair, ((studio I)).snd_pair, arrow_id, map_id, inf_of_le_left] at h'; rotate_left; exact le_trans (comap_le_full (arrow A B f) u) (Eq.mpr (congrArg (fun x_1 => (arrow A B f).src.full ≤ x_1.full) (Eq.symm (Eq.trans (src_mul (A.arr f) (gen B).id) (Eq.trans (congrArg (fun x => x * (gen B).id.src) (Anchors.src_arr A f)) (congrArg (fun x_1 => A.host x * x_1) (src_id (gen B))))))) (le_refl (arrow A B f).src.full)); exact Eq.trans (tgt_mul (A.arr ((studio I).pair ((studio I).id x) f)) (gen B).id) (Eq.symm (Eq.trans (src_mul (A.arr ((studio I).snd x y)) (gen B).id) (Eq.trans (congrArg (fun x => x * (gen B).id.src) (Eq.trans (Anchors.src_arr A ((studio I).snd x y)) (Eq.symm (Anchors.tgt_arr A ((studio I).pair ((studio I).id x) f))))) (congrArg (fun x_1 => (A.arr ((studio I).pair ((studio I).id x) f)).tgt * x_1) (Eq.trans (src_id (gen B)) (Eq.symm (tgt_id (gen B)))))))); try with_reducible rfl))
  exact h'

theorem right_mem (y) (hu : u ∈ M x) : right A B x u y ∈ M (x*y) := by
  have h' := h.map (((studio I)).braid y x) (h.left y hu)
  rw [arrow_braid] at h'
  exact h'
end Stable
namespace TailData
variable (s : TailData A B)

include s in
theorem bundle_mul (x : Expr I) : W.Bundle (A.bun x * B) := (A.bundle x).mul s.bundle
variable [W.Metric]

local instance rankLat (x : Expr I) : RankLat (s.M x) :=
  let : Lattice (s.M x) := Subtype.lattice (fun _ _ => s.ms.sup) (fun _ _ => s.ms.inf)
  let : BoundedOrder (s.M x) := {
    top := ⟨_, s.ms.top x⟩
    bot := ⟨_, s.ms.bot x⟩
    le_top u := s.ms.le u.property
    bot_le u := bot_le (a := u.val)
  }
  let : ValLat (s.M x) := {
    len u := len u.val
    len_mono _ _ h := len_mono h
    len_val u v := len_val u.val v.val
  }
  let := (Cut.isComplete ⟨_, fun _ h => s.ms.le h⟩ (s.closed x)).completeSpace_coe
  RankLat.of _ Cut.len_bot (fun _ _ => rfl)

def D (x : Expr I) : Deg (s.M x) ℝ where
  Reg u := u.val ∈ s.N x
  deg u := W.deg (A.bun x * B) u.val

theorem full (x) : (s.D x).Full where
  top := s.ns.top x
  sup := s.ns.sup
  inf := s.ns.inf
  bot := s.ns.bot x
  deg_bot := (s.bundle_mul x).deg_bot
  supermod hu hv := W.supermod (s.reg hu) (s.reg hv)
  closed := (s.usc x).preimage
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  bdd := let ⟨c, h⟩ := Coh.Metric.bdd (s.bundle_mul x)
         ⟨c, fun _ hu => h (s.reg hu)⟩

omit [W.Strict] [W.Metric] in
theorem bound (q : s.M x) : q.val ≤ (target A B x).full := s.ms.le q.property

omit [W.Strict] [W.Metric] in
theorem src_le (q : s.M x) (f : ((studio I)).Hom x y) :
    q.val ≤ (arrow A B f).src.full :=
  (on_arrow A B f).src.symm ▸ s.bound q

omit [W.Strict] in
theorem len_top (x) : len (⊤ : s.M x) = (A.host x).rk := by
  change (target A B x).rk = _
  rw [target, Ob.rk_mul, s.rk, mul_one]

def seed : Builder.Seed ((studio I)).toPreadd (fun x => s.M x) where
  map f q := ⟨_, s.ms.map f q.property⟩
  comap f q := ⟨_, s.ms.comap f q.property⟩
  gc f q _ := map_le_iff_le_comap (s.src_le q f)
  map_id q := Subtype.ext (show (arrow A B _).map q.val = _ from by
    rw [arrow_id, map_id, inf_of_le_left (s.bound q)])
  map_comp f g q := Subtype.ext (show (arrow A B _).map q.val = _ from by
    rw [arrow_comp, map_comp])
  map_zero _ _ q := Subtype.ext (show (arrow A B _).map q.val = _ from by
    rw [arrow_zero, map_zero_arr]; rfl)
  map_sub f g q := by
    change (arrow A B _).map q.val ≤ (arrow A B f).map q.val ⊔ (arrow A B g).map q.val
    rw [arrow_sub]
    exact map_sub_le _ _ _

def times (q : s.M x) (y : Expr I) : s.M (x*y) :=
  ⟨_, s.ms.right_mem y q.property⟩

theorem map_transport_val (h : x = y) (q : s.M x) :
    (s.seed.map (((studio I)).transport h) q).val = q.val := by
  rw [show (s.seed.map _ q).val = (arrow A B _).map q.val from rfl]
  rw [arrow_transport, map_id, inf_of_le_left (s.bound q)]

theorem times_one (q : s.M x) :
    s.seed.map (((studio I)).transport (mul_one x)) (s.times q 1) = q := by
  apply Subtype.ext; rw [s.map_transport_val]
  change right A B x q.val 1 = _
  rw [right, A.host_one, cyl_one (s.bound q)]

theorem times_mul (q : s.M x) (y z : Expr I) :
    s.seed.map (((studio I)).transport (mul_assoc x y z)) (s.times (s.times q y) z) =
      s.times q (y*z) := by
  apply Subtype.ext; rw [s.map_transport_val]
  change right A B _ (right A B _ _ _) _ = right A B _ _ _
  rw [right, right, right, A.host_mul, A.host_mul, cyl_cyl (s.bound q)]

theorem times_map (f : ((studio I)).Hom x y) (q : s.M x) (z : Expr I) :
    s.times (s.seed.map f q) z = s.seed.map (((studio I)).tensor f (((studio I)).id z)) (s.times q z) := by
  apply Subtype.ext
  change right A B _ ((arrow A B f).map _) _ = (arrow A B _).map (right A B _ _ _)
  have e : arrow A B (((studio I)).tensor f (((studio I)).id z)) = A.arr f * (A.host z).id * (gen B).id := by
    simp [arrow, A.arr_eq, A.host_eq]
  rw [e, right, right, map_cyl (A.on_arr f) (B' := gen B) (by exact on_iff.mpr ⟨src_id (gen B), tgt_id (gen B)⟩) (s.bound q)]

theorem map_whisker_times_le (q : s.M x) (g : ((studio I)).Hom y z) :
    s.seed.map (((studio I)).whisker x g) (s.times q y) ≤ s.times q z := by
  change (arrow A B _).map (right A B _ _ _) ≤ right A B _ _ _
  have e : arrow A B (((studio I)).whisker x g) = (A.host x).id * A.arr g * (gen B).id := by
    simp [arrow, A.arr_eq, A.host_eq]
  rw [e]
  exact map_spec_cyl (A.on_arr g) (s.bound q)

def carpet : Carpet (studio I) where
  Cut x := s.M x
  D := s.D
  full := s.full
  toSeed := s.seed
  rank_nullity f q v := ((arrow A B f).gap_map (s.src_le q f) v.val).symm
  rk_one := (s.len_top 1).trans (by rw [A.host_one, Ob.rk_one])
  right := s.times
  len_right q y := by
    change len (right A B _ _ y) = _ * len (⊤ : s.M y)
    rw [s.len_top, right, len_cyl (s.bound q)]
    rfl
  right_top x y := by
    apply Subtype.ext
    change right A B x (target A B x).full y = (target A B _).full
    rw [right, target_mul, target, cyl_full]
  right_sup _ _ _ := Subtype.ext (cyl_sup ..)
  right_one := s.times_one
  right_mul := s.times_mul
  right_map := s.times_map
  map_whisker_right_le := s.map_whisker_times_le
end TailData

structure View (s : TailData A B) (P : Carpet (studio I)) where
  cut {x : Expr I} : P.Cut x → W.G.Cut
  mem {x : Expr I} (q : P.Cut x) : cut q ∈ s.M x
  surj {x : Expr I} {u : W.G.Cut} : u ∈ s.M x → ∃ q : P.Cut x, cut q = u
  le {x : Expr I} (q r : P.Cut x) : cut q ≤ cut r ↔ q ≤ r
  top (x : Expr I) : cut (⊤ : P.Cut x) = (target A B x).full
  bot (x : Expr I) : cut (⊥ : P.Cut x) = ⊥
  inf {x : Expr I} (q r : P.Cut x) : cut (q ⊓ r) = cut q ⊓ cut r
  sup {x : Expr I} (q r : P.Cut x) : cut (q ⊔ r) = cut q ⊔ cut r
  map {x y : Expr I} (f : ((studio I)).Hom x y) (q) : cut (P.map f q) = (arrow A B f).map (cut q)
  comap {x y : Expr I} (f : ((studio I)).Hom x y) (q) : cut (P.comap f q) = (arrow A B f).comap (cut q)
  right {x : Expr I} (q : P.Cut x) (y : Expr I) : cut (P.right q y) = Tail.right A B x (cut q) y
  len_cut {x : Expr I} (q : P.Cut x) : len (cut q) = len q
  reg {x : Expr I} (q : P.Cut x) : P.Reg q ↔ cut q ∈ s.N x
  deg {x : Expr I} (q : P.Cut x) : P.deg q = W.deg (A.bun x * B) (cut q)

def TailData.view [W.Metric] (s : TailData A B) : View s s.carpet where
  cut := Subtype.val
  mem := Subtype.property
  surj h := ⟨⟨_, h⟩, rfl⟩
  le _ _ := Iff.rfl
  top _ := rfl
  bot _ := rfl
  inf _ _ := rfl
  sup _ _ := rfl
  map _ _ := rfl
  comap _ _ := rfl
  right _ _ := rfl
  len_cut _ := rfl
  reg _ := Iff.rfl
  deg _ := rfl
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split.Tail
end
end
end

-- C06.Split.Return.View.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split.Tail.View
open Sheet Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Log
variable {I : Type 1} {W : Coh}
variable {A : W.Anchors I} {B : W.C.Ob} {s : TailData A B}
variable [W.Strict] {P : Carpet (studio I)} (v : View s P) {x y : Expr I} {q : P.Cut x}

theorem bound (q : P.Cut x) : v.cut q ≤ (target A B x).full :=
  s.ms.le (v.mem q)

theorem regular (h : P.Reg q) : W.Reg (A.bun x * B) (v.cut q) :=
  s.reg ((v.reg _).mp h)

theorem cut_isometry (x : Expr I) : Isometry (fun q : P.Cut x => v.cut q) := by
  apply Isometry.of_dist_eq
  intro q r
  rw [Cut.dist_eq, dist_eq_d1, d1_eq_sub, d1_eq_sub, ← v.sup, ← v.inf,
    v.len_cut, v.len_cut]

theorem inj : Function.Injective (fun q : P.Cut x => v.cut q) :=
  (v.cut_isometry x).injective

theorem surj_reg {u} (h : u ∈ s.N x) :
    ∃ q : P.Cut x, P.Reg q ∧ v.cut q = u := by
  obtain ⟨q, rfl⟩ := v.surj (s.sub h)
  exact ⟨q, (v.reg q).mpr h, rfl⟩

theorem left (x : Expr I) (q : P.Cut y) :
    v.cut (P.left x q) = A.top x * v.cut q := by
  rw [Carpet.left, v.map, arrow_braid, v.right]
  exact map_swap_cyl (v.bound q) _

theorem box (q : P.Cut x) (r : P.Cut y) :
    v.cut (P.box q r) = Tail.right A B x (v.cut q) y ⊓ A.top x * v.cut r := by
  rw [Carpet.box, v.inf, v.right, v.left]
include v

theorem dense (x : Expr I) (d : s.M x ⊆ closure (s.N x)) :
    Dense {q : P.Cut x | P.Reg q} := by
  intro q
  rw [(v.cut_isometry x).isEmbedding.isInducing.closure_eq_preimage_closure_image]
  exact closure_mono (fun _ h => v.surj_reg h) (d (v.mem q))

theorem rk (x) : P.rk x = (A.host x).rk := by
  rw [Carpet.rk, ← v.len_cut, v.top, target, Ob.len_full, Ob.rk_mul, s.rk, mul_one]

theorem reg_map (f : ((studio I)).Hom x y) (h : P.Reg q) : P.Reg (P.map f q) := by
  rw [v.reg, v.map]
  exact s.ns.map f ((v.reg q).mp h)

theorem supermod (f : ((studio I)).Hom x y) {r : P.Cut y} (h : P.Reg q) (k : P.Reg r) :
    P.deg q + P.deg r ≤ P.deg (q ⊓ P.comap f r) + P.deg (r ⊔ P.map f q) := by
  let g := PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Log.Hom.eval A.val f
  have hg : (Sheet.Arr.On g (A.bun x) (A.bun y)) := Hom.on_eval ..
  have e : arrow A B f = W.η.arr (g * B.id) := by
    (focus (rewrite [W.η.arr_mul, W.η.arr_idT]; rotate_left; exact Map.dom_all W.η g.src; exact Map.dom_all W.η g.tgt; exact Map.dom_all W.η B.id.src; exact Map.dom_all W.η B.id.tgt; try with_reducible rfl))
  rw [v.deg, v.deg, v.deg, v.deg, v.inf, v.comap, v.sup, v.map, e]
  exact W.map_supermod (by exact Arr.on_iff.mpr ⟨Eq.trans (Arr.src_mul g B.id) (Eq.trans (congrArg (fun x => x * B.id.src) (Arr.on_iff.mp hg).left) (congrArg (fun x_1 => A.bun x * x_1) (Ob.src_id B))), Eq.trans (Arr.tgt_mul g B.id) (Eq.trans (congrArg (fun x => x * B.id.tgt) (Arr.on_iff.mp hg).right) (congrArg (fun x => A.bun y * x) (Ob.tgt_id B)))⟩) (v.regular h) (v.regular k)

theorem ker_image (f : ((studio I)).Hom x y) (h : P.Reg q) :
    P.deg q ≤ P.deg (q ⊓ P.comap f ⊥) + P.deg (P.map f q) := by
  simpa using v.supermod f h (P.reg_bot _)

theorem le_image (f : ((studio I)).Hom x y) (h : P.Reg q) (e : len (P.map f q) = len q) :
    P.deg q ≤ P.deg (P.map f q) := by
  have hz : q ⊓ P.comap f ⊥ = ⊥ := by
    rw [P.len_map] at e
    exact len_eq_zero.mp (by linarith only [e])
  simpa only [hz, P.deg_bot, zero_add] using v.ker_image f h

theorem deg_map_cancel {f : ((studio I)).Hom x y} {g : ((studio I)).Hom y x}
    (e : ((studio I)).comp g f = ((studio I)).id x) (h : P.Reg q) : P.deg (P.map f q) = P.deg q := by
  have hl := P.len_map_cancel e q
  have hl' := v.le_image g (v.reg_map f h) (by rw [P.map_cancel e, hl])
  rw [P.map_cancel e] at hl'
  exact le_antisymm hl' (v.le_image f h hl)

theorem integral (f : ((studio I)).Hom x y) : P.Integral f :=
  ⟨v.reg_map _ (P.reg_top _),
   (v.deg_map_cancel (((studio I)).fst_pair _ f) (P.reg_top x)).ge⟩

theorem standard : P.Standard :=
  ⟨fun _ => v.integral _, fun _ _ => v.integral _, fun _ _ _ => v.integral _,
   fun _ _ _ => v.integral _, fun _ _ => v.integral _, fun _ _ _ => v.integral _,
   fun _ _ _ => v.integral _⟩

private theorem split_of_double {z} {i : (studio I).Hom x z} {j : (studio I).Hom y z}
    {a : (studio I).Hom z x} {b : (studio I).Hom z y} (d : ((studio I)).Double i j a b) :
    P.Split i j where
  reg q r := by
    constructor
    · intro h
      exact ⟨P.map_block_fst d q r ▸ v.reg_map a h, P.map_block_snd d q r ▸ v.reg_map b h⟩
    · rintro ⟨h, k⟩
      exact P.reg_sup (v.reg_map i h) (v.reg_map j k)
  deg {q r} h k := by
    have hb : P.Reg (P.block i j q r) :=
      P.reg_sup (v.reg_map i h) (v.reg_map j k)
    apply le_antisymm
    · have hl := v.ker_image b hb
      rwa [P.map_block_snd d, ← P.block_top_left d, ← P.block_inf d,
        inf_top_eq, inf_bot_eq, P.block_bot_right, v.deg_map_cancel d.pi h] at hl
    · have ej : P.comap j (P.map i q) = ⊥ :=
        (P.block_bot_right (j := j) (i := i) q ▸ P.comap_right_block d q ⊥)
      have hl := v.supermod j k (v.reg_map i h)
      rw [ej, inf_bot_eq, P.deg_bot, zero_add, v.deg_map_cancel d.pi h, add_comm] at hl
      exact hl

theorem split (x y) : P.Split (((studio I)).inl x y) (((studio I)).inr x y) :=
  v.split_of_double (((studio I)).double x y)

theorem ready (p : P.Pure) (g : P.Grid) (d : ∀ x, s.M x ⊆ closure (s.N x)) : P.Ready where
  toPure := p
  toGrid := g
  toStandard := v.standard
  split := v.split
  dense x := v.dense x (d x)
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split.Tail.View
end
end
end

-- Cat.Length.ProductTopology.lean
section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Cut
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Cut
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {C : Sheet} [C.Length]

private theorem len_expand_aux (U : C.Cut) {s} (h : U.support ⊆ s) :
    len U = ∑ x ∈ s, len (U ⊓ x.full) :=
  (Length.charge C).eq_sum_subset h

private theorem gap_expand_aux (U V : C.Cut) :
    gap U V = ∑ x ∈ U.support, gap (U ⊓ x.full) (V ⊓ x.full) := by
  rw [gap_eq, len_expand_aux U (Finset.Subset.refl _),
      len_expand_aux (U ⊓ V) (support_mono (show U ⊓ V ≤ U from inf_le_left)),
      ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [gap_eq, inf_inf_inf_comm U x.full V, inf_idem]

private theorem lift_gap_mul (b : C.Cut → C.Cut → C.Cut)
    (hmono : ∀ ⦃U V W Z⦄, U ≤ V → W ≤ Z → b U W ≤ b V Z)
    (hL : ∀ s : Finset C.Ob, ∀ f W, b (s.sup f) W = s.sup (fun i => b (f i) W))
    (hR : ∀ s : Finset C.Ob, ∀ f U, b U (s.sup f) = s.sup (fun i => b U (f i)))
    (h : ∀ ⦃X Y : C.Ob⦄ ⦃U V W⦄, U ≤ X.full → V ≤ X.full → W ≤ Y.full →
      gap (b U W) (b V W) = gap U V * len W)
    (U V W) : gap (b U W) (b V W) ≤ gap U V * len W := by
  rw [gap_expand_aux U V, Finset.sum_mul]
  have eU := hL U.support (fun i => U ⊓ i.full) W
  rw [sup_inf_full_of_subset (Finset.Subset.refl _)] at eU
  rw [eU]
  refine (gap_sup_sum ..).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [len_expand_aux W (Finset.Subset.refl _), Finset.mul_sum]
  have eW := hR W.support (fun i => W ⊓ i.full) (U ⊓ x.full)
  rw [sup_inf_full_of_subset (Finset.Subset.refl _)] at eW
  rw [eW]
  refine (gap_sup_sum ..).trans (Finset.sum_le_sum fun y _ => ?_)
  have e := h (show U ⊓ x.full ≤ x.full from inf_le_right)
    (show V ⊓ x.full ≤ x.full from inf_le_right)
    (show W ⊓ y.full ≤ y.full from inf_le_right)
  exact le_trans (gap_anti_right _ (hmono inf_le_left inf_le_left)) e.le
variable [C.Tensor] [C.Rectangle] [C.ProductLength]

theorem gap_mul_right_le (U V W : C.Cut) :
    gap (U*W) (V*W) ≤ gap U V * len W :=
  lift_gap_mul (· * ·)
    (fun _ _ _ _ h g => mul_le_mul' h g)
    finset_sup_mul (fun s f U => mul_finset_sup U s f)
    (fun _ _ _ _ _ => gap_mul_right) ..

theorem gap_mul_left_le (U V W : C.Cut) :
    gap (U*V) (U*W) ≤ len U * gap V W := by
  rw [mul_comm]
  exact lift_gap_mul (fun x y => y * x)
    (fun _ _ _ _ h g => mul_le_mul' g h)
    (fun s f U => mul_finset_sup U s f) finset_sup_mul
    (fun _ _ _ _ _ h g i => (gap_mul_left i h g).trans (mul_comm ..)) V W U

theorem len_mul_le (U V : C.Cut) : len (U*V) ≤ len U * len V := by
  simpa [gap_eq] using gap_mul_right_le U ⊥ V

theorem gap_mul_mul_le (U V W Z : C.Cut) :
    gap (U*V) (W*Z) ≤ gap U W * len V + len W * gap V Z :=
  (gap_triangle _ (W*V) _).trans (add_le_add (gap_mul_right_le ..) (gap_mul_left_le ..))

theorem dist_mul_right_le (U V W : C.Cut) :
    dist (U*W) (V*W) ≤ dist U V * len W := by
  rw [dist_eq, d1_eq, dist_eq, d1_eq, add_mul]
  exact add_le_add (gap_mul_right_le ..) (gap_mul_right_le ..)

theorem dist_mul_left_le (U V W : C.Cut) :
    dist (U*V) (U*W) ≤ len U * dist V W := by
  rw [dist_eq, d1_eq, dist_eq, d1_eq, mul_add]
  exact add_le_add (gap_mul_left_le ..) (gap_mul_left_le ..)

theorem dist_mul_mul_le (U V W Z : C.Cut) :
    dist (U*V) (W*Z) ≤ dist U W * len V + len W * dist V Z :=
  (dist_triangle _ (W*V) _).trans (add_le_add (dist_mul_right_le ..) (dist_mul_left_le ..))

instance : ContinuousMul C.Cut where
  continuous_mul := by
    apply continuous_iff_continuousAt.mpr
    intro p
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg) (fun z => dist_mul_mul_le z.1 z.2 p.1 p.2) ?_
    have h : Continuous (fun z : C.Cut × C.Cut =>
        dist z.1 p.1 * len z.2 + len p.1 * dist z.2 p.2) :=
      ((continuous_fst.dist continuous_const).mul
        (len_lipschitz.continuous.comp continuous_snd)).add
        (continuous_const.mul (continuous_snd.dist continuous_const))
    simpa using h.tendsto p
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Cut
end

-- C06.Split.Return.Ready.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
open Sheet Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Log
namespace Cells
variable {S : Studio} (P : Carpet S)
section
variable {A : S.Obj} {x y : P.Cut A}

private theorem mass (hx : P.Reg x) (hy : P.Reg y) (h : x ≤ y) :
    (P.slopes x y).mass = len y - len x := by
  have : Fact (x ≤ y) := ⟨h⟩
  exact ((P.full A).toGood.full_interval hx hy).mass

private theorem moment (hx : P.Reg x) (hy : P.Reg y) (h : x ≤ y) :
    (P.slopes x y).moment = P.deg y - P.deg x := by
  have : Fact (x ≤ y) := ⟨h⟩
  exact ((P.full A).toGood.full_interval hx hy).moment
end

structure Spec : Prop where
  dense (A) : Dense {x : P.Cut A | P.Reg x}
  reg_box {A B} {x : P.Cut A} {y : P.Cut B} : P.Reg x → P.Reg y → P.Reg (P.box x y)
  cell {A B} {x x' : P.Cut A} {y y' : P.Cut B} :
    P.Reg x → P.Reg x' → x ≤ x' → P.Reg y → P.Reg y' → y ≤ y' →
    P.slopes (P.elbow x x' y y') (P.box x' y') = P.slopes x x' * P.slopes y y'
namespace Spec
variable {P} (h : Spec P) {A B : S.Obj} {x : P.Cut A} {y : P.Cut B}
include h

theorem upper : P.Upper where
  convol hx hx' lx hy hy' ly := by
    rw [h.cell hx hx' lx hy hy' ly]
    exact fun _ => le_rfl

private theorem cell_bot (hx : P.Reg x) (hy : P.Reg y) :
    P.slopes ⊥ (P.box x y) = P.slopes ⊥ x * P.slopes ⊥ y := by
  simpa [Carpet.elbow] using h.cell (P.reg_bot _) hx bot_le (P.reg_bot _) hy bot_le

private theorem len_box (hx : P.Reg x) (hy : P.Reg y) :
    len (P.box x y) = len x * len y := by
  have e := congrArg SLaw.mass (h.cell_bot hx hy)
  rw [SLaw.mass_mul, mass P (P.reg_bot _) (h.reg_box hx hy) bot_le,
    mass P (P.reg_bot _) hx bot_le, mass P (P.reg_bot _) hy bot_le] at e
  simpa using e

theorem pure : P.Pure where
  len_box {A B} x y := by
    refine eqOn_closure₂ (f := fun a b => len (P.box a b)) (g := fun a b => len a * len b)
      (fun _ ha _ hb => h.len_box ha hb) ?_ ?_ x (h.dense A x) y (h.dense B y)
    · exact continuous_len.comp
        (((P.scales_right A B).lipschitz.continuous.comp continuous_fst).inf
          ((P.scales_left A B).lipschitz.continuous.comp continuous_snd))
    · exact continuous_fst.len.mul continuous_snd.len

private theorem deg_box (hx : P.Reg x) (hy : P.Reg y) :
    P.deg (P.box x y) = P.prediction x y := by
  have e := congrArg SLaw.moment (h.cell_bot hx hy)
  rw [SLaw.moment_mul, moment P (P.reg_bot _) (h.reg_box hx hy) bot_le,
    mass P (P.reg_bot _) hx bot_le, mass P (P.reg_bot _) hy bot_le,
    moment P (P.reg_bot _) hx bot_le, moment P (P.reg_bot _) hy bot_le] at e
  simpa [Carpet.prediction] using e

theorem grid : P.Grid where
  reg_box := h.reg_box
  deg_box := h.deg_box
  deg_cylinders {A B x y} hx hy := by
    have a := P.reg_top A
    have b := P.reg_top B
    have e := congrArg SLaw.moment (h.cell hx a le_top hy b le_top)
    have el : P.elbow x ⊤ y ⊤ ≤ P.box ⊤ ⊤ := by rw [P.box_top, P.right_top]; exact le_top
    rw [Carpet.elbow, SLaw.moment_mul,
      moment P (P.reg_sup (h.reg_box hx b) (h.reg_box a hy)) (h.reg_box a b) el,
      moment P hx a le_top, moment P hy b le_top,
      mass P hx a le_top, mass P hy b le_top, h.deg_box a b] at e
    rw [← P.box_top, ← P.top_box, h.deg_box hx hy, h.deg_box hx b, h.deg_box a hy]
    unfold Carpet.prediction at *
    linear_combination -e
end Spec
end Cells
variable {I : Type 1} {W : Coh} {A : W.Anchors I} {B : W.C.Ob} {R : Retention B}

theorem Tail.Stable.closure_stable {M} (h : Stable A B M) :
    Stable A B (fun x => closure (M x)) where
  top x := subset_closure (h.top x)
  le hu := closure_minimal (fun _ a => h.le a) isClosed_Iic hu
  bot x := subset_closure (h.bot x)
  sup hu hv := map_mem_closure₂ continuous_sup hu hv fun _ a _ b => h.sup a b
  inf hu hv := map_mem_closure₂ continuous_inf hu hv fun _ a _ b => h.inf a b
  map f hu := map_mem_closure (Arr.continuous_map _) hu (fun _ => h.map f)
  left x hu := map_mem_closure (continuous_const.mul continuous_id) hu (fun _ => h.left x)
variable [W.Strict]
namespace Retention.Good
variable (h : R.Good)

include h in
theorem stable (A : W.Anchors I) :
    Tail.Stable A B (fun x => {u | R.Keep (A.bun x) u}) where
  top x := by
    rw [Tail.target, Ob.full_mul]
    exact h.old (A.bundle x).reg_full
  le hu := by
    rw [Tail.target_eq]
    exact (h.reg hu).le
  bot x := by
    simpa [Set.mem_ofPred_eq] using h.old (A.bundle x).reg_bot
  sup := h.sup
  inf := h.inf
  map f := h.map (A.integral f)
  left {y} _ x hu := by
    rw [A.bun_mul]
    exact h.left (A.bundle x) hu
variable [W.Metric]
include h

omit [W.Strict] in
theorem r : W.r B = 1 := by
  rw [← h.anchor.slope_mass, h.slope, SLaw.mass_one]

omit [W.Strict] in
theorem d : W.d B = 0 := by
  rw [← h.anchor.slope_moment, h.slope, SLaw.moment_one]

def system (A : W.Anchors I) : Tail.TailData A B where
  bundle := h.anchor
  rk := h.r
  M x := closure {u | R.Keep (A.bun x) u}
  N x := {u | R.Keep (A.bun x) u}
  ms := (h.stable A).closure_stable
  ns := h.stable A
  sub hu := subset_closure hu
  closed _ := isClosed_closure
  reg := h.reg
  usc x := h.closed (A.bundle x)
end Retention.Good
namespace Tail.View
variable [W.Metric] {h : R.Good} {P : Carpet (studio I)}
variable (v : View (h.system A) P)
variable {x : Expr I} {q q' : P.Cut x}

theorem keep (hq : P.Reg q) : R.Keep (A.bun x) (v.cut q) :=
  (v.reg q).mp hq

theorem cellLaw_eq (hq : P.Reg q) (hq' : P.Reg q') (lq : q ≤ q') :
    P.slopes q q' = cellLaw (A.bun x * B) (v.cut q) (v.cut q') := by
  have l := (v.le ..).mpr lq
  have : Fact (q ≤ q') := ⟨lq⟩
  have : Fact (v.cut q ≤ v.cut q') := ⟨l⟩
  have g := ((P.full x).toGood.full_interval hq hq').toGood
  have f := (((A.bundle x).mul h.anchor).fullOn.toGood.full_interval
    (v.regular hq) (v.regular hq')).toGood
  apply Deg.slope_congr
  intro t
  have e (z : Set.Icc q q') (u : Set.Icc (v.cut q) (v.cut q')) (he : v.cut z.val = u.val) :
      ((P.D x).interval q q').score t z =
        ((W.D (A.bun x * B)).interval (v.cut q) (v.cut q')).score t u := by
    change P.deg z.val - P.deg q - t * (len z.val - len q) =
      W.deg _ u.val - W.deg _ (v.cut q) - t * (len u.val - len (v.cut q))
    rw [← he, v.deg, v.deg, v.len_cut, v.len_cut]
  apply le_antisymm
  · rw [g.H_le_iff]
    intro z hz
    rw [e z ⟨v.cut z.val, (v.le ..).mpr z.property.1, (v.le ..).mpr z.property.2⟩ rfl]
    exact f.score_le_H t (v.regular hz)
  · obtain ⟨u, hu, opt⟩ := h.opt (v.keep hq) (v.keep hq') l t
    obtain ⟨z, hz, ez⟩ := v.surj_reg (x := x) hu
    have lz : q ≤ z ∧ z ≤ q' := by rw [← v.le, ← v.le z q', ez]; exact u.property
    rw [← opt.2, ← e ⟨z,lz⟩ u ez]
    exact g.score_le_H t hz
include v
variable {y : Expr I}

private theorem reg_box {r : P.Cut y} (hq : P.Reg q) (hr : P.Reg r) :
    P.Reg (P.box q r) := by
  rw [v.reg, v.box]
  let k := (h.system A).ns
  exact k.inf (k.right_mem y ((v.reg q).mp hq)) (k.left x ((v.reg r).mp hr))

private theorem cells : Cells.Spec P where
  dense x := v.dense x (fun _ => id)
  reg_box := v.reg_box
  cell {x y q q' r r'} hq hq' lq hr hr' lr := by
    have he : P.Reg (P.elbow q q' r r') :=
      P.reg_sup (v.reg_box hq hr') (v.reg_box hq' hr)
    have e : P.elbow q q' r r' ≤ P.box q' r' :=
      sup_le (P.box_mono lq le_rfl) (P.box_mono le_rfl lr)
    rw [v.cellLaw_eq he (v.reg_box hq' hr') e, v.cellLaw_eq hq hq' lq, v.cellLaw_eq hr hr' lr,
      Carpet.elbow, v.sup, v.box, v.box, v.box, A.bun_mul]
    exact h.grid (v.keep hq) (v.keep hq') ((v.le ..).mpr lq)
      (v.keep hr) (v.keep hr') ((v.le ..).mpr lr)

theorem ready_upper : P.Ready ∧ P.Upper :=
  ⟨v.ready v.cells.pure v.cells.grid (fun _ _ => id), v.cells.upper⟩
end Tail.View
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
end
end

-- C06.Split.Return.BuildMirror.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
open Sheet Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Log Mirror
variable {I : Type 1} {W V : Coh} [W.Strict] [W.Metric] {B : W.C.Ob} {R : Retention B}
variable {A : W.Anchors I} {A' : V.Anchors I} {h : R.Good}
variable {P : Carpet (studio I)} {x y : Expr I}
namespace Tail.View
variable (v : View (h.system A) P)

def ink (x : Expr I) (u : W.G.Cut) : P.Cut x :=
  Classical.epsilon fun q => v.cut q = u * (gen B).full

theorem uniq {p q : P.Cut x} (e : v.cut p = v.cut q) : p = q := v.inj e
variable [W.Dense]

theorem cut_ink {u} (hu : u ≤ A.top x) : v.cut (v.ink x u) = u * (gen B).full := by
  have c := (Coh.Dense.visible (show W.Host (A.bun x) u from ⟨A.bundle x, hu⟩)).mem_closure
  exact Classical.epsilon_spec (v.surj (x := x)
    (map_mem_closure (continuous_id.mul continuous_const) c (fun _ => h.old)))

def paint : P.Paint A where
  cut := v.ink
  top x := v.uniq (by rw [v.cut_ink le_rfl, v.top, target, Ob.full_mul])
  bot x := v.uniq (by rw [v.cut_ink bot_le, v.bot, Cut.bot_mul_cut])
  inf hu hw := v.uniq (by rw [v.cut_ink (inf_le_left.trans hu), v.inf, v.cut_ink hu,
    v.cut_ink hw, Cut.inf_mul_cut hu hw le_rfl])
  sup hu hw := v.uniq (by rw [v.cut_ink (sup_le hu hw), v.sup, v.cut_ink hu,
    v.cut_ink hw, Cut.sup_mul_cut])
  map f _ hu := v.uniq (by
    rw [v.cut_ink (A.map_le ..), v.map, v.cut_ink hu, arrow,
      Arr.map_mul_id (by rw [A.src_arr]; exact hu) le_rfl])
  comap f _ hu := v.uniq (by
    rw [v.cut_ink (A.comap_le ..), v.comap, v.cut_ink hu, arrow,
      Arr.comap_mul_id (by rw [A.tgt_arr]; exact hu)])
  right y hu := v.uniq (by
    rw [v.cut_ink (A.mul_le hu le_rfl), v.right, v.cut_ink hu, Tail.right,
      cyl_prod hu le_rfl])
  len_cut hu := by
    rw [← v.len_cut, v.cut_ink hu, Cut.len_mul hu le_rfl,
      Ob.len_full, (h.system A).rk, mul_one]
  reg hu := by
    rw [v.reg, v.cut_ink hu.le]
    exact h.old hu
  deg hu := by
    rw [v.deg, v.cut_ink hu.le, hu.deg_mul_full h.anchor, h.r, h.d]
    ring
end Tail.View
variable [V.Strict] [W.Dense] {F : W.Map V}
section
variable (h A A' P F)

structure Relay where
  v : Tail.View (h.system A) P
  w : P.View A'
  good : w.Exact
  via : (v.paint.comparison w).Via F
end
namespace Relay
variable (r : Relay A A' h P F)

def twist (x) := V.η.arr (r.via.iso x)

theorem src (x) : (r.twist x).src = fiber A F x :=
  (r.via.link x).iso_on.src

theorem tgt (x) : (r.twist x).tgt = A'.host x :=
  (r.via.link x).iso_on.tgt

theorem iso (x) : (r.twist x).Iso := (r.via.link x).isIso

theorem twist_mul (x y) : r.twist (x*y) = r.twist x * r.twist y := by
  (focus (rewrite [twist, r.via.mul, V.η.arr_mul, twist, twist]; rotate_left; exact Map.dom_all V.η (r.via.iso x).src; exact Map.dom_all V.η (r.via.iso x).tgt; exact Map.dom_all V.η (r.via.iso y).src; exact Map.dom_all V.η (r.via.iso y).tgt; try with_reducible rfl))

theorem twist_full (x) : (r.twist x).map (limitCut A F x) = A'.top x := by
  rw [limitCut, Arr.map_full (r.src x), (r.iso x).epi.im, r.tgt]

def read (x) (u : V.G.Cut) : P.Cut x := r.w.back x ((r.twist x).map u)

theorem cut_read (x u) : r.w.cut (r.read x u) = (r.twist x).map u :=
  r.good.cut_back (by rw [Anchors.top, ← r.tgt x]; exact Arr.map_le_full ..)
variable {u : V.G.Cut}

theorem typed (hu : u ≤ limitCut A F x) : u ≤ (r.twist x).src.full := by
  rw [r.src]
  exact hu

theorem inf (x u z) :
    r.read x (u ⊓ z) = r.read x u ⊓ r.read x z :=
  r.w.injective (by rw [r.w.inf, r.cut_read, r.cut_read, r.cut_read,
    (r.iso x).mono.map_inf])

theorem sup (x u z) : r.read x (u ⊔ z) = r.read x u ⊔ r.read x z :=
  r.w.injective (by rw [r.w.sup, r.cut_read, r.cut_read, r.cut_read, Arr.map_sup])

theorem length (hu : u ≤ limitCut A F x) : len (r.read x u) = len u := by
  rw [← r.w.len_cut, r.cut_read, (r.iso x).mono.len_map (r.typed hu)]

theorem left (x) (hu : u ≤ limitCut A F y) :
    r.read (x*y) (limitCut A F x * u) = P.left x (r.read y u) :=
  r.w.injective (by rw [r.w.left, r.cut_read, r.cut_read, r.twist_mul,
    Arr.map_mul_cut (r.typed le_rfl) (r.typed hu), r.twist_full])

theorem right (y) (hu : u ≤ limitCut A F x) :
    r.read (x*y) (u * limitCut A F y) = P.right (r.read x u) y :=
  r.w.injective (by rw [r.w.right, r.cut_read, r.cut_read, r.twist_mul,
    Arr.map_mul_cut (r.typed hu) (r.typed le_rfl), r.twist_full])

theorem reg (hu : V.Reg (image A F x) u) : P.Reg (r.read x u) :=
  r.good.reg _ (by rw [r.cut_read]; exact hu.map (A'.bundle x) (r.via.on x))

theorem deg (hu : V.Reg (image A F x) u) : P.deg (r.read x u) = V.deg (image A F x) u := by
  rw [← r.w.deg (r.reg hu), r.cut_read]
  exact hu.deg_map_of_iso (r.via.on x) (r.via.isIso x)

theorem surj {q : P.Cut x} (hq : P.Reg q) :
    ∃ u, V.Reg (image A F x) u ∧ r.read x u = q :=
  ⟨(r.twist x).comap (r.w.cut q), (r.w.reg hq).comap (bundle_image ..) (r.via.on x),
    r.w.injective (by rw [r.cut_read, (r.iso x).epi.map_comap (by rw [r.tgt]; exact r.w.le q)])⟩

theorem ink {p} (hp : p ≤ A.top x) : r.read x (F.g.cut p) = r.v.ink x p :=
  r.w.injective (by rw [r.cut_read]; exact r.via.cut hp)

def mirror : Mirror R A F where
  cut x u := r.v.cut (r.read x u)
  limit _ := r.v.bound _
  inf _ _ := by rw [r.inf, r.v.inf]
  sup _ _ := by rw [r.sup, r.v.sup]
  len_cut hu := by rw [r.v.len_cut, r.length hu]
  keep hu := r.v.keep (r.reg hu)
  surj {x _} hw := by
    obtain ⟨q,hq,rfl⟩ := r.v.surj_reg (x := x) hw
    obtain ⟨u,hu,rfl⟩ := r.surj hq
    exact ⟨_, hu, rfl⟩
  deg hu := by rw [← r.v.deg, r.deg hu]
  left x hu := by rw [r.left x hu, r.v.left]
  right y hu := by rw [r.right y hu, r.v.right]
  old hw := by rw [r.ink hw, r.v.cut_ink hw]
end Relay

theorem Retention.Good.integrate
    [ComparisonTheory] [W.Trimmed] [W.G.FreeShape]
    (h : R.Good) (covers : A.Covers) :
    ∃ P : Carpet (studio I), P.Ready ∧ P.Upper ∧
      ∀ (V : Coh) [V.Strict] [V.Metric] (A' : V.Anchors I) (w : P.View A'), w.Exact →
        ∃ F : W.Map V, Nonempty (Mirror R A F) ∧
          ∀ x, ∃ f, ((Sheet.Arr.On f (image A F x) (A'.bun x))) ∧ f.Iso := by
  let v := (h.system A).view
  refine ⟨_, v.ready_upper.1, v.ready_upper.2, ?_⟩
  intro V _ _ A' w hw
  obtain ⟨F,⟨via⟩⟩ := ComparisonTheory.extend (v.paint.comparison w) covers
  exact ⟨F, ⟨Relay.mirror ⟨v,w,hw,via⟩⟩, fun x => ⟨_, via.on x, via.isIso x⟩⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
end
end

-- Hub.Sat.Spans.lean
section
section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
open Sheet
namespace Coh
variable (W : Coh)
variable {A K B : W.C.Ob} {i p : W.C.Arr}

lemma via_prefix (h : W.Bundle A)
    (hi : (Sheet.Arr.On i K A)) (mi : i.Mono) (si : W.Saturated A i.im) :
    ∃ x, W.Reg A x ∧ ∃ f, ((Sheet.Arr.On f (W.pre A x) K)) ∧ f.Iso := by
  let x := W.η.cut i.im
  have hx : W.Reg A x := h.reg si.le
  refine ⟨x,hx,(W.inc A x).into i, by exact Arr.on_iff.mpr ⟨Eq.trans (Arr.src_into (W.inc A x) i) (src_inc W A x), Eq.trans (Arr.tgt_into (W.inc A x) i) (Arr.on_iff.mp hi).left⟩,
    Arr.iso_into (by exact mono_inc W A x) mi (by exact Eq.trans (tgt_inc W A x) (Eq.symm (Arr.on_iff.mp hi).right)) ?_⟩
  rw [inc, Ob.im_incl hx.sat_le]
  exact si.sat_eq rfl

lemma via_suffix (h : W.Bundle A) (b : W.Bundle B)
    (hp : (Sheet.Arr.On p A B)) (ep : p.Epi) :
    ∃ y, W.Reg A y ∧ ∃ f, ((Sheet.Arr.On f (W.post A y) B)) ∧ f.Iso := by
  let y := W.η.cut p.ker
  have s := b.saturated_ker hp
  have hy : W.Reg A y := h.reg s.le
  refine ⟨y,hy,p.outOf (W.proj A y), by exact Arr.on_iff.mpr ⟨Eq.trans (Arr.src_outOf p (W.proj A y)) (tgt_proj W A y), Eq.trans (Arr.tgt_outOf p (W.proj A y)) (Arr.on_iff.mp hp).right⟩,
    Arr.iso_outOf ep (by exact epi_proj W A y) (by exact Eq.trans (Arr.on_iff.mp hp).left (Eq.symm (src_proj W A y))) ?_⟩
  rw [proj, Ob.ker_proj hy.sat_le]
  exact (s.sat_eq rfl).symm

def IsInterval (A B : W.C.Ob) : Prop :=
  ∃ x y, W.Reg A x ∧ W.Reg (W.pre A x) y ∧
    ∃ f, ((Sheet.Arr.On f (W.post (W.pre A x) y) B)) ∧ f.Iso

lemma via_interval (h : W.Bundle A) (b : W.Bundle B)
    (hi : (Sheet.Arr.On i K A)) (mi : i.Mono) (si : W.Saturated A i.im)
    (hp : (Sheet.Arr.On p K B)) (ep : p.Epi) :
    W.IsInterval A B := by
  obtain ⟨x,hx,f,hf,h'f⟩ := W.via_prefix h hi mi si
  obtain ⟨y,hy,r⟩ := W.via_suffix hx.bundle_pre b (p := (Sheet.Arr.comp p f)) (by exact Arr.on_iff.mpr ⟨Eq.trans (Arr.src_comp p f) (Arr.on_iff.mp hf).left, Eq.trans (Arr.tgt_comp p f) (Arr.on_iff.mp hp).right⟩) (by exact Arr.Epi.comp ep (Arr.Iso.epi h'f) (Eq.trans (Arr.on_iff.mp hf).right (Eq.symm (Arr.on_iff.mp hp).left)))
  exact ⟨x,y,hx,hy,r⟩

lemma interval_of_iso (h : W.Bundle A)
    (hp : (Sheet.Arr.On p A B)) (ep : p.Iso) :
    W.IsInterval A B :=
  W.via_interval h (h.of_iso hp ep) (i := A.id) (by exact Arr.on_iff.mpr ⟨Ob.src_id A, Ob.tgt_id A⟩) (by exact Arr.Iso.mono (Ob.iso_id A))
    (by rw [Ob.im_id]; exact W.saturated_full A) hp ep.epi
open Cardinal hiding mk

def cutSize (A : W.C.Ob) : Cardinal.{1} := #(Set.Iic (W.η.ob A).full)

lemma cutSize_mono (hi : (Sheet.Arr.On i K A)) (mi : i.Mono) :
    W.cutSize K ≤ W.cutSize A := by
  have hm := W.η.mono_arrT mi
  let f := W.η.arr i
  have hs : f.src = W.η.ob K := by simp [f,hi.src]
  have ht : f.tgt = W.η.ob A := by simp [f,hi.tgt]
  unfold cutSize
  rw [← hs, ← ht]
  refine Cardinal.mk_le_of_injective (f := fun x => ⟨f.map x.val, f.map_le_full _⟩) ?_
  intro x y e
  exact Subtype.ext ((hm.map_inj x.property y.property).mp <| congrArg Subtype.val e)

lemma cutSize_epi (hp : (Sheet.Arr.On p A B)) (ep : p.Epi) :
    W.cutSize B ≤ W.cutSize A := by
  have hm := W.η.epi_arrT ep
  let f := W.η.arr p
  have hs : f.src = W.η.ob A := by simp [f,hp.src]
  have ht : f.tgt = W.η.ob B := by simp [f,hp.tgt]
  unfold cutSize
  rw [← hs, ← ht]
  refine Cardinal.mk_le_of_injective (f := fun x => ⟨f.comap x.val, f.comap_le_full _⟩) ?_
  intro x y e
  exact Subtype.ext ((hm.comap_inj x.property y.property).mp <| congrArg Subtype.val e)

lemma cutSize_pre (A x) :
    W.cutSize (W.pre A x) ≤ W.cutSize A :=
  W.cutSize_mono (W.inc_on A x) (by exact mono_inc W A x)

lemma cutSize_reg (A) : #{x // W.Reg A x} ≤ W.cutSize A :=
  Cardinal.mk_subtype_mono (fun _ hx => hx.le)

lemma IsInterval.cutSize_le {W : Coh} {A B} (h : W.IsInterval A B) :
    W.cutSize B ≤ W.cutSize A := by
  obtain ⟨x,y,hx,hy,f,hf,h'f⟩ := h
  exact (W.cutSize_epi hf h'f.epi).trans <|
    (W.cutSize_epi (W.proj_on (W.pre A x) y) (by exact epi_proj W (W.pre A x) y)).trans (W.cutSize_pre ..)
variable {k : Cardinal.{1}}

lemma weight_of_iso {I : Type 1}
    (g : I → W.C.Ob) (size : #I ≤ k) (b : ∀ i, W.Bundle (g i))
    (cut : ∀ i, W.cutSize (g i) ≤ k)
    (cover : ∀ B, W.Bundle B → ∃ i f, ((Sheet.Arr.On f (g i) B)) ∧ f.Iso) :
    W.Weight k where
  cut B h := by
    obtain ⟨i,f,hf,h'f⟩ := cover _ h
    exact (W.cutSize_epi hf h'f.epi).trans (cut i)
  bundle := by
    refine ⟨Set.range g, mk_range_le.trans size, Set.forall_mem_range.mpr b, ?_⟩
    intro B h
    obtain ⟨i,f,hf,h'f⟩ := cover _ h
    exact ⟨_,Set.mem_range_self i,f.inv, by exact Arr.on_iff.mpr ⟨Eq.trans (Arr.src_inv f) (Arr.on_iff.mp hf).right, Eq.trans (Arr.tgt_inv f) (Arr.on_iff.mp hf).left⟩,h'f.inv⟩

lemma weight_of_intervals (hk : ℵ₀ ≤ k) {I : Type 1}
    (g : I → W.C.Ob) (size : #I ≤ k) (cut : ∀ i, W.cutSize (g i) ≤ k)
    (cover : ∀ B, W.Bundle B → ∃ i, W.IsInterval (g i) B) :
    W.Weight k where
  cut B h := by
    obtain ⟨i,hi⟩ := cover _ h
    exact hi.cutSize_le.trans (cut i)
  bundle := by
    refine ⟨⋃ i, ⋃ x : {x // W.Reg (g i) x},
      Set.range (fun y : {y // W.Reg (W.pre (g i) x) y} => W.post (W.pre (g i) x) y),
      ?_, ?_, ?_⟩
    · have union {J : Type 1} (s : J → Set W.C.Ob) (a : #J ≤ k) (b : ∀ j, #(s j) ≤ k) :
          #(⋃ j, s j) ≤ k :=
        (mk_iUnion_le s).trans <| (mul_le_mul' a (ciSup_le' b)).trans (Cardinal.mul_eq_self hk).le
      apply union _ size
      intro i
      apply union _ ((W.cutSize_reg _).trans (cut i))
      intro x
      exact mk_range_le.trans <| (W.cutSize_reg _).trans <| (W.cutSize_pre ..).trans (cut i)
    · intro B h
      obtain ⟨i,h⟩ := Set.mem_iUnion.mp h
      obtain ⟨x,y,rfl⟩ := Set.mem_iUnion.mp h
      exact y.property.bundle_post
    · intro B h
      obtain ⟨i,x,y,hx,hy,f,hf,h'f⟩ := cover _ h
      refine ⟨_, Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨⟨x,hx⟩,⟨y,hy⟩,rfl⟩⟩,
        f.inv, by exact Arr.on_iff.mpr ⟨Eq.trans (Arr.src_inv f) (Arr.on_iff.mp hf).right, Eq.trans (Arr.tgt_inv f) (Arr.on_iff.mp hf).left⟩, h'f.inv⟩
end Coh
namespace Carpet.Realization
variable {S : Studio} {P : Carpet S} {W : Coh} (R : P.Realization W)

lemma alias_iso {a} (l m : R.Link a) :
    ∃ f, ((Sheet.Arr.On f (R.bun l) (R.bun m))) ∧ f.Iso ∧ W.η.arr f = R.arr l m (S.id a) := by
  have eq (l m : R.Link a) :
      (Sheet.Arr.comp (R.arr m l (S.id a)) (R.arr l m (S.id a))) = (R.ob l).id := by
    rw [← R.arr_comp, S.id_comp, R.arr_id]
  have hiso : (R.arr l m (S.id a)).Iso := by
    constructor
    · exact Arr.mono_of_left_inv ((eq l m).trans (by rw [(R.arr_on ..).src]))
    · exact Arr.epi_of_right_inv ((eq m l).trans (by rw [(R.arr_on ..).tgt]))
  have hid : P.Integral (S.id a) := by
    rw [← R.integral l l, R.arr_id, ← R.eta]
    exact ⟨R.bundle l, R.bundle l, by exact Arr.on_iff.mpr ⟨Ob.src_id (W.η.ob (R.bun l)), Ob.tgt_id (W.η.ob (R.bun l))⟩, _, by exact Arr.on_iff.mpr ⟨Ob.src_id (R.bun l), Ob.tgt_id (R.bun l)⟩, W.η.arr_idT (R.bun l)⟩
  obtain ⟨f,hf,e⟩ := ((R.integral l m _).mpr hid).lift
  exact ⟨f,hf,(R.bundle l).iso hf (e.symm ▸ hiso) (by rw [R.d, R.d]),e⟩
variable {R}
universe u

lemma Spans.interval_of_cover (h : R.Spans)
    {I : Type u} (g : I → W.C.Ob)
    (cover : ∀ a, ∃ l : R.Link a, ∃ j f, ((Sheet.Arr.On f (R.bun l) (g j))) ∧ f.Iso)
    {B} (b : W.Bundle B) :
    ∃ j, W.IsInterval (g j) B := by
  obtain ⟨a,l,K,i,p,_,hi,mi,si,hp,ep⟩ := h b
  obtain ⟨m,j,f,hf,h'f⟩ := cover a
  obtain ⟨f',hf',h'f',_⟩ := R.alias_iso l m
  have hm : (Sheet.Arr.On ((Sheet.Arr.comp f f')) (R.bun l) (g j)) := by exact Arr.on_iff.mpr ⟨Eq.trans (Arr.src_comp f f') (Arr.on_iff.mp hf').left, Eq.trans (Arr.tgt_comp f f') (Arr.on_iff.mp hf).right⟩
  have him : ((Sheet.Arr.comp f f')).Iso := by exact Arr.Iso.comp h'f h'f' (Eq.trans (Arr.on_iff.mp hf').right (Eq.symm (Arr.on_iff.mp hf).left))
  refine ⟨j, W.via_interval ((R.bundle l).of_iso hm him) b
    (i := (Sheet.Arr.comp (((Sheet.Arr.comp f f'))) i)) (by exact Arr.on_iff.mpr ⟨Eq.trans (Arr.src_comp (f.comp f') i) (Arr.on_iff.mp hi).left, Eq.trans (Arr.tgt_comp (f.comp f') i) (Eq.trans (Arr.tgt_comp f f') (Arr.on_iff.mp hf).right)⟩) (by exact Arr.Mono.comp (Arr.Mono.comp (Arr.Iso.mono h'f) (Arr.Iso.mono h'f') (Eq.trans (Arr.on_iff.mp hf').right (Eq.symm (Arr.on_iff.mp hf).left))) mi (Eq.trans (Arr.on_iff.mp hi).right (Eq.symm (Eq.trans (Arr.src_comp f f') (Arr.on_iff.mp hf').left)))) ?_ hp ep⟩
  rw [Arr.im_comp]
  exact si.map_of_iso hm him

lemma Spans.interval (h : R.Spans) (s : ∀ a, R.Link a)
    {B} (b : W.Bundle B) :
    ∃ a, W.IsInterval (R.bun (s a)) B :=
  h.interval_of_cover _ (fun a => ⟨s a,a,(R.bun (s a)).id, by exact Arr.on_iff.mpr ⟨Ob.src_id (R.bun (s a)), Ob.tgt_id (R.bun (s a))⟩, by exact Ob.iso_id (R.bun (s a))⟩) b

lemma Spans.induction (h : R.Spans) (s : ∀ a, R.Link a)
    (Q : W.C.Ob → Prop)
    (base : ∀ a, Q (R.bun (s a)))
    (pre : ∀ ⦃A x⦄, W.Reg A x → Q A → Q (W.pre A x))
    (post : ∀ ⦃A x⦄, W.Reg A x → Q A → Q (W.post A x))
    (iso : ∀ ⦃A B f⦄, W.Bundle A → ((Sheet.Arr.On f A B)) → f.Iso → Q A → Q B)
    {B} (b : W.Bundle B) : Q B := by
  obtain ⟨a,x,y,hx,hy,f,hf,h'f⟩ := h.interval s b
  exact iso hy.bundle_post hf h'f (post hy (pre hx (base a)))
open Cardinal hiding mk

lemma Spans.weight (h : R.Spans) {k} (hk : ℵ₀ ≤ k)
    {I : Type 1} (g : I → W.C.Ob) (size : #I ≤ k)
    (cut : ∀ j, W.cutSize (g j) ≤ k)
    (cover : ∀ a, ∃ l : R.Link a, ∃ j f, ((Sheet.Arr.On f (R.bun l) (g j))) ∧ f.Iso) :
    W.Weight k :=
  W.weight_of_intervals hk g size cut (fun _ b => h.interval_of_cover g cover b)

lemma cutSize_bun (R : P.Realization W) {a} (l : R.Link a) :
    W.cutSize (R.bun l) = #(P.Cut a) := by
  rw [Coh.cutSize, R.eta, ← R.cut_top]
  let f : P.Cut a → Set.Iic (R.cut l ⊤) :=
    fun x => ⟨R.cut l x,(R.cut_le_cut l x ⊤).mpr le_top⟩
  symm
  refine Cardinal.mk_congr (Equiv.ofBijective f ⟨?_,?_⟩)
  · intro x y e
    have e' : R.cut l x = R.cut l y := congrArg Subtype.val e
    exact le_antisymm ((R.cut_le_cut ..).mp e'.le) ((R.cut_le_cut ..).mp e'.ge)
  · rintro ⟨x,hx⟩
    replace hx : x ≤ (R.ob l).full := by rw [← R.cut_top]; exact hx
    obtain ⟨y,hy⟩ := R.cut_surj l hx
    exact ⟨y,Subtype.ext hy⟩

lemma Spans.weight_all (h : R.Spans) {k} (hk : ℵ₀ ≤ k)
    (size : #S.Obj ≤ k) (cut : ∀ a, #(P.Cut a) ≤ k) : W.Weight k :=
  W.weight_of_intervals hk _ size
    (fun a => by rw [R.cutSize_bun]; apply cut)
    (fun _ b => h.interval R.pick b)
end Carpet.Realization
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Log
open Cardinal hiding mk
open Sheet

lemma card_expr {I : Type 1} {k : Cardinal.{1}} (hk : ℵ₀ ≤ k) (h : #I ≤ k) :
    #(Expr I) ≤ k := by
  let step (s : Set (Expr I)) :=
    ({0,1} ∪ Set.range Expr.atom) ∪
      ((fun p => (Sheet.HasPlus.plus p.1 p.2)) '' (s ×ˢ s) ∪ (fun p => p.1 * p.2) '' (s ×ˢ s))
  have mono : Monotone step := by
    intro a b hab
    have prod : a ×ˢ a ⊆ b ×ˢ b := Set.prod_mono hab hab
    exact Set.union_subset_union Set.Subset.rfl (Set.union_subset_union
      (Set.image_mono prod) (Set.image_mono prod))
  let s (n : ℕ) := step^[n] ∅
  have ss (n) : s (n+1) = step (s n) := Function.iterate_succ_apply' ..
  have ms : Monotone s :=
    monotone_nat_of_le_succ (by
      intro n
      induction n with
      | zero => exact Set.empty_subset _
      | succ n ih => simpa only [ss] using mono ih)
  have size (n) : #(s n) ≤ k := by
    induction n with
    | zero => change #((∅ : Set (Expr I))) ≤ k; simp
    | succ n ih =>
      rw [ss]
      have union {a b : Set (Expr I)} (ha : #a ≤ k) (hb : #b ≤ k) : #↥(a ∪ b) ≤ k :=
        (mk_union_le ..).trans <| (add_le_add ha hb).trans (Cardinal.add_eq_self hk).le
      have prod : #↥(s n ×ˢ s n) ≤ k := by
        have e : #↥(s n ×ˢ s n) = #(s n) * #(s n) := by simp
        rw [e]
        exact (mul_le_mul' ih ih).trans (Cardinal.mul_eq_self hk).le
      exact union (union (mk_le_aleph0.trans hk) (mk_range_le.trans h))
        (union (mk_image_le.trans prod) (mk_image_le.trans prod))
  have hit (x : Expr I) : ∃ n, x ∈ s n := by
    induction x using Expr.induction with
    | atom i =>
      refine ⟨0+1, ?_⟩; rw [ss]; exact Or.inl (Or.inr ⟨i,rfl⟩)
    | zero | one =>
      refine ⟨0+1, ?_⟩; rw [ss]; exact Or.inl (Or.inl (by simp))
    | plus x y ih ig =>
      obtain ⟨m,hm⟩ := ih
      obtain ⟨n,hn⟩ := ig
      refine ⟨max m n + 1, ?_⟩
      rw [ss]
      exact Or.inr (Or.inl ⟨(x,y), ⟨ms (le_max_left ..) hm,ms (le_max_right ..) hn⟩,rfl⟩)
    | mul x y ih ig =>
      obtain ⟨m,hm⟩ := ih
      obtain ⟨n,hn⟩ := ig
      refine ⟨max m n + 1, ?_⟩
      rw [ss]
      exact Or.inr (Or.inr ⟨(x,y), ⟨ms (le_max_left ..) hm,ms (le_max_right ..) hn⟩,rfl⟩)
  have e : (⋃ n, s n) = Set.univ := Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr (hit x)
  have b := mk_iUnion_le_lift s
  rw [e] at b
  simp at b
  exact b.trans <| (mul_le_mul' hk (ciSup_le' size)).trans (Cardinal.mul_eq_self hk).le
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Log
end
end

-- Hub.Spect.Basic.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Cut
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Ob Arr Cut
variable {C : Sheet} [C.Tensor] [C.Rectangle] {n : ℕ}
variable {T P : C.Ob} {D : C.Cut} {K K' : Fin n → C.Cut} {r : ℝ}

def SpectAt [C.Length] (T P : C.Ob) (D : C.Cut) (K K' : Fin n → C.Cut) (r : ℝ) (X : C.Ob) : Prop :=
  ∀ M Z, M ≤ (P*X).full → (∀ j, Z j ≤ (P*X).full) →
    |len (spectCut T P D K X M Z) - len (spectCut T P D K' X M Z)| ≤ r * X.rk

theorem SpectBound.atObj [C.Length] (h : SpectBound T P D K K' r) (X : C.Ob) :
    SpectAt T P D K K' r X :=
  h.bound X

theorem spectCut_le (d : D ≤ (T * P).full) {X M Z} :
    spectCut T P D K X M Z ≤ (T * P * X).full := by
  unfold spectCut
  generalize (Finset.univ : Finset (Fin n)) = s
  induction s using Finset.cons_induction with
  | empty =>
    rw [Finset.fold_empty]
    exact le_trans inf_le_left (mul_le_full d le_rfl)
  | cons _ _ _ ih =>
    rw [Finset.fold_cons]
    exact le_trans inf_le_right ih

theorem spectFold_map {ι A B : Type*} [SemilatticeInf A] [SemilatticeInf B]
    {u : A} {v : B} {f : ι → A} {g : ι → B} {m : A → B} {s : Finset ι}
    (inf : ∀ a b, m (a ⊓ b) = m a ⊓ m b)
    (h1 : m u = v) (h2 : ∀ i, m (f i) = g i) :
    m (s.fold ((· ⊓ ·) : A → A → A) u f) = s.fold ((· ⊓ ·) : B → B → B) v g := by
  induction s using Finset.cons_induction with
  | empty => simpa only [Finset.fold_empty]
  | cons _ _ _ ih => rw [Finset.fold_cons, Finset.fold_cons, inf, ih, h2]
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end

-- Hub.Spect.On.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {C : Sheet} [C.Tensor] [C.Rectangle] {n : ℕ}

def spectSlice (T P : C.Ob) (D : C.Cut) (K : Fin n → C.Cut)
    (a b M : C.Cut) (Z : Fin n → C.Cut) : C.Cut :=
  Finset.univ.fold (· ⊓ ·) ((D*b ⊔ (T*P).full*a) ⊓ T.full*M)
    fun j => K j * (P.full*b) ⊔ T.full * Z j

def SpectOn [C.Length] (T P : C.Ob) (D : C.Cut) (K K' : Fin n → C.Cut) (r : ℝ) (Y : C.Ob) : Prop :=
  ∀ a b, a ≤ b → b ≤ Y.full →
    ∀ M Z, P.full*a ≤ M → M ≤ P.full*b → (∀ j, P.full*a ≤ Z j) → (∀ j, Z j ≤ P.full*b) →
    |len (spectSlice T P D K a b M Z) - len (spectSlice T P D K' a b M Z)| ≤ r*(len b - len a)
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
