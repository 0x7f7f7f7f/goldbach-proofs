import Mathlib
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.Carpet
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.Whisker

/- Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
HW denotes OAI/NumberTheory/HeckeWeil. The other modules are under
OAI/NumberTheory/BSD/RADCOM. Operations use the verified BSD signatures. -/

open Conjectures.Bsd.SeedC03

/- Cat.Builder.Relates -/
noncomputable section FromCatBuilderRelates

section

noncomputable section

namespace Conjectures.Bsd.SeedC03.Builder

namespace Seed.Display

universe u v w
variable {O : Type u} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]
  {P : Preadd O Hom} {Cut : O → Type w}
  [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]
  {s : Seed P Cut}
  {C D : Sheet} (F : Display s C)
  (G : Display s D)

structure Relates (H : C.Map D) [H.PP] : Prop where
  ob (A) : H.ob (F.obj A) = G.obj A
  arr {A B} (f : Hom A B) : H.arr (F.arr f) = G.arr f
  cut {A} (u : Cut A) : H.cut (F.cut u) = G.cut u

variable {F G} {H : C.Map D} [H.PP]

theorem Relates.ob_zero (h : F.Relates G H) {Z} (f : F.obj Z = 0) (g : G.obj Z = 0) :
    H.ob 0 = 0 := by rw [← f, h.ob, g]

theorem Relates.strictAdd (h : F.Relates G H) (f : F.Simulation) (g : G.Strict)
    (z : H.ob 0 = 0) : H.StrictAdd where
  zero := z
  fst X Y _ _ := by
    obtain ⟨A,rfl⟩ := f.obj_bij.2 X
    obtain ⟨B,rfl⟩ := f.obj_bij.2 Y
    rw [← f.arr_fst, h.arr, g.arr_fst, h.ob, h.ob]
  snd X Y _ _ := by
    obtain ⟨A,rfl⟩ := f.obj_bij.2 X
    obtain ⟨B,rfl⟩ := f.obj_bij.2 Y
    rw [← f.arr_snd, h.arr, g.arr_snd, h.ob, h.ob]

theorem Relates.embeds (h : F.Relates G H) (f : F.Simulation) (g : G.ExactCopy) :
    H.Embeds where
  le_of {X} _ _ _ hu hv := by
    obtain ⟨A,rfl⟩ := f.obj_bij.2 X
    obtain ⟨u,rfl⟩ := f.cut_surj hu
    obtain ⟨v,rfl⟩ := f.cut_surj hv
    rw [h.cut, h.cut, g.cut_le, f.cut_le]
    exact id
  cut_surj X _ V hv := by
    obtain ⟨A,rfl⟩ := f.obj_bij.2 X
    rw [h.ob] at hv
    obtain ⟨v,rfl⟩ := g.cut_surj hv
    refine ⟨_, ?_, h.cut v⟩
    rw [← F.cut_top, f.cut_le]
    exact le_top

end Seed.Display

end Conjectures.Bsd.SeedC03.Builder

end
end
end FromCatBuilderRelates

/- C03.Carpet.Simulate.Spec -/
noncomputable section FromC03CarpetSimulateSpec

section

noncomputable section

namespace Conjectures.Bsd.SeedC03.Carpet

open Builder Conjectures.Bsd.SeedC03.HeckeWeil.AR Sheet
variable {S : Studio} (P : Carpet S)
  {C D : Sheet}

structure Realizes (F : P.toSeed.Display C) [C.Tensor] [C.Rectangle] : Prop where
  obj_one : F.obj 1 = 1
  obj_mul (A B) : F.obj (A * B) = F.obj A * F.obj B
  arr_braid (A B) : F.arr (S.braid A B) = (F.obj A).swap (F.obj B)
  arr_tensor {A B C D} (f : S.Hom A B) (g : S.Hom C D) :
    F.arr (S.tensor f g) = F.arr f * F.arr g
  cut_right {A} (x : P.Cut A) (B) :
    F.cut (P.right x B) = F.cut x * (F.obj B).full

def PreservesLen (F : P.toSeed.Display C) [C.Length] : Prop :=
  ∀ ⦃A⦄ (x : P.Cut A), len (F.cut x) = len x

def HasSimulation : Prop :=
  ∃ (C : Sheet) (_ : C.Tensor) (_ : C.Rectangle) (_ : C.Length)
    (F : P.toSeed.Display C),
    C.PureRects ∧ C.Complete ∧ C.ProductLength ∧
    F.Simulation ∧ F.obj S.zero = 0 ∧ P.Realizes F ∧ P.PreservesLen F

def Universal : Prop :=
  ∀ {C D : Sheet}
    [C.Tensor] [C.Rectangle] [C.PureRects] [D.Tensor] [D.Rectangle] [D.PureRects]
    (F : P.toSeed.Display C) (G : P.toSeed.Display D),
    F.Simulation → P.Realizes F → P.Realizes G →
      ∃ (H : C.Map D) (_ : H.PP) (_ : H.Sym),
        H.Total ∧ H.StrictMul ∧ H.Rect ∧ F.Relates G H

class SimulationTheory : Prop where
  simulation {S : Studio} (P : Carpet S) : P.Pure → P.HasSimulation
  universal {S : Studio} (P : Carpet S) : P.Universal

theorem preservesLen_map
    [C.Length] [D.Length]
    {F : P.toSeed.Display C} {G : P.toSeed.Display D} {H : C.Map D} [H.PP]
    (h : F.Relates G H) (f : F.Simulation)
    (hf : P.PreservesLen F) (hg : P.PreservesLen G) :
    H.LengthPreserving where
  len_cut {X U} _ hu := by
    obtain ⟨A,rfl⟩ := f.obj_bij.2 X
    obtain ⟨x,rfl⟩ := f.cut_surj hu
    rw [h.cut, hf, hg]

end Conjectures.Bsd.SeedC03.Carpet

end
end
end FromC03CarpetSimulateSpec

/- C03.Carpet.Map -/
noncomputable section FromC03CarpetMap

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.Carpet

open Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {S : Studio} (P : Carpet S) {A B C : S.Obj}

lemma rk_nonneg (A) : 0 ≤ P.rk A := len_nonneg _
lemma len_le_rk (x : P.Cut A) : len x ≤ P.rk A := len_le_total _

@[simp] lemma rk_zero : P.rk S.zero = 0 := by
  rw [rk, ← P.map_id ⊤, S.id_zero, P.map_zero, len_bot_eq]

lemma reg_sup {x y : P.Cut A} (hx : P.Reg x) (hy : P.Reg y) : P.Reg (x ⊔ y) :=
  (P.full A).sup hx hy

lemma reg_inf {x y : P.Cut A} (hx : P.Reg x) (hy : P.Reg y) : P.Reg (x ⊓ y) :=
  (P.full A).inf hx hy

@[simp] lemma reg_top (A) : P.Reg (⊤ : P.Cut A) := (P.full A).top
@[simp] lemma reg_bot (A) : P.Reg (⊥ : P.Cut A) := (P.full A).bot
@[simp] lemma deg_bot (A) : P.deg (⊥ : P.Cut A) = 0 := (P.full A).deg_bot

lemma supermod {x y : P.Cut A} (hx : P.Reg x) (hy : P.Reg y) :
    P.deg x + P.deg y ≤ P.deg (x ⊓ y) + P.deg (x ⊔ y) :=
  (P.full A).supermod hx hy

section Wire
variable (f : S.Hom A B)

lemma gap_map (x y) : gap (P.map f x) y = gap x (P.comap f y) :=
  (P.rank_nullity f x y).symm

lemma map_comap_le (x) : P.map f (P.comap f x) ≤ x := (P.galois f).l_u_le _
lemma le_comap_map (x) : x ≤ P.comap f (P.map f x) := (P.galois f).le_u_l _

@[simp] lemma comap_id (x : P.Cut A) : P.comap (S.id A) x = x :=
  eq_of_forall_le_iff fun _ => by rw [← P.gc, P.map_id]

lemma comap_comp (g : S.Hom B C) (f : S.Hom A B) (x) :
    P.comap (S.comp g f) x = P.comap f (P.comap g x) :=
  eq_of_forall_le_iff fun _ => by rw [← P.gc, P.map_comp, P.gc, P.gc]

lemma comap_inf (x y) : P.comap f (x ⊓ y) = P.comap f x ⊓ P.comap f y :=
  (P.galois f).u_inf

lemma gap_map_le (x y) : gap (P.map f x) (P.map f y) ≤ gap x y := by
  rw [gap_map]
  exact gap_anti_right x (P.le_comap_map ..)

lemma gap_comap_le (x y) : gap (P.comap f x) (P.comap f y) ≤ gap x y := by
  rw [← gap_map]
  exact gap_mono_left (P.map_comap_le ..) y

lemma dist_map_le (x y) : dist (P.map f x) (P.map f y) ≤ dist x y := by
  rw [dist_eq_d1, dist_eq_d1]
  exact add_le_add (P.gap_map_le ..) (P.gap_map_le ..)

lemma dist_comap_le (x y) : dist (P.comap f x) (P.comap f y) ≤ dist x y := by
  rw [dist_eq_d1, dist_eq_d1]
  exact add_le_add (P.gap_comap_le ..) (P.gap_comap_le ..)

lemma lipschitz_map : LipschitzWith 1 (P.map f) :=
  LipschitzWith.of_dist_le_mul fun x y => by simpa using P.dist_map_le f x y

lemma lipschitz_comap : LipschitzWith 1 (P.comap f) :=
  LipschitzWith.of_dist_le_mul fun x y => by simpa using P.dist_comap_le f x y

lemma len_map (x) :
    len (P.map f x) = len x - len (x ⊓ P.comap f ⊥) := by
  simpa only [inf_bot_eq, len_bot_eq, sub_zero] using (P.rank_nullity f x ⊥).symm

lemma len_map_le (x) : len (P.map f x) ≤ len x := by
  rw [len_map]
  exact sub_le_self _ (len_nonneg _)

lemma map_inf_comap (x y) :
    P.map f (x ⊓ P.comap f y) = P.map f x ⊓ y := by
  refine eq_of_len_eq (le_inf (P.monotone_map f inf_le_left)
    ((P.gc ..).mpr inf_le_right)) ?_
  have h := P.rank_nullity f x y
  rw [P.len_map] at h ⊢
  rw [inf_assoc, inf_of_le_right (P.monotone_comap f bot_le)]
  linarith only [h]

lemma comap_sup_map (y x) :
    P.comap f (y ⊔ P.map f x) = P.comap f y ⊔ x := by
  symm
  refine eq_of_len (sup_le (P.monotone_comap f le_sup_left) ((P.gc ..).mp le_sup_right)) ?_
  have h := P.gap_comap_le f (y ⊔ P.map f x) y
  rw [gap_sup', gap_map, gap_eq_sup x, sup_comm x,
      gap_of_ge (P.monotone_comap f le_sup_left)] at h
  exact sub_le_sub_iff_right _ |>.mp h

lemma map_comap (y) : P.map f (P.comap f y) = P.map f ⊤ ⊓ y := by
  simpa using P.map_inf_comap f ⊤ y

lemma comap_map (x) : P.comap f (P.map f x) = P.comap f ⊥ ⊔ x := by
  simpa using P.comap_sup_map f ⊥ x

variable {f} {g : S.Hom B A}

lemma map_cancel (h : S.comp g f = S.id A) (x) : P.map g (P.map f x) = x := by
  rw [← P.map_comp, h, P.map_id]
lemma comap_cancel (h : S.comp g f = S.id A) (x) : P.comap f (P.comap g x) = x := by
  rw [← P.comap_comp, h, P.comap_id]

lemma len_map_cancel (h : S.comp g f = S.id A) (x) : len (P.map f x) = len x :=
  le_antisymm (P.len_map_le ..) (by nth_rw 1 [← P.map_cancel h x]; exact P.len_map_le ..)

lemma map_reflect (h : S.comp g f = S.id A) (x y) :
    P.map f x ≤ P.map f y ↔ x ≤ y :=
  ⟨fun he => by simpa only [P.map_cancel h] using P.monotone_map g he,
    fun he => P.monotone_map f he⟩

lemma comap_map_cancel (h : S.comp g f = S.id A) (x) :
    P.comap f (P.map f x) = x :=
  eq_of_forall_le_iff fun _ => by rw [← P.gc, P.map_reflect h]

lemma map_inf_cancel (h : S.comp g f = S.id A) (x y) :
    P.map f (x ⊓ y) = P.map f x ⊓ P.map f y := by
  rw [← P.map_inf_comap, P.comap_map_cancel h]

lemma len_map_iso (h : S.IsIso f) (x) : len (P.map f x) = len x :=
  P.len_map_cancel h.inv_comp x

lemma map_inf (h : S.IsIso f) (x y) :
    P.map f (x ⊓ y) = P.map f x ⊓ P.map f y := P.map_inf_cancel h.inv_comp x y

@[simp] lemma map_inv_map (h : S.IsIso f) (x) : P.map h.inv (P.map f x) = x :=
  P.map_cancel h.inv_comp x

@[simp] lemma map_map_inv (h : S.IsIso f) (x) : P.map f (P.map h.inv x) = x :=
  P.map_cancel h.comp_inv x

def mapEquiv (h : S.IsIso f) : P.Cut A ≃o P.Cut B where
  toFun := P.map f
  invFun := P.map h.inv
  left_inv := P.map_inv_map h
  right_inv := P.map_map_inv h
  map_rel_iff' := P.map_reflect h.inv_comp _ _

lemma map_top (h : S.IsIso f) : P.map f ⊤ = ⊤ :=
  (P.mapEquiv h).map_top

lemma rk_iso (h : S.IsIso f) : P.rk A = P.rk B := by
  rw [rk, rk, ← P.len_map_iso h, P.map_top h]

lemma comap_iso (h : S.IsIso f) (x) : P.comap f x = P.map h.inv x := by
  rw [← P.comap_map_cancel h.inv_comp (P.map h.inv x), P.map_map_inv]

lemma dist_map_iso (h : S.IsIso f) (x y) :
    dist (P.map f x) (P.map f y) = dist x y :=
  le_antisymm (P.dist_map_le ..) (by simpa using P.dist_map_le h.inv (P.map f x) (P.map f y))

end Wire

section Transport
variable (e : A = B)

@[simp] lemma map_transport_map_transport (e' : B = C) (x) :
    P.map (S.transport e') (P.map (S.transport e) x) =
      P.map (S.transport (e.trans e')) x := by
  rw [← P.map_comp, S.comp_transport_transport]

@[simp] lemma len_map_transport (x) : len (P.map (S.transport e) x) = len x :=
  P.len_map_iso (S.transport_iso e) x

@[simp] lemma reg_map_transport (x) : P.Reg (P.map (S.transport e) x) ↔ P.Reg x := by
  subst e
  simp

@[simp] lemma deg_map_transport (x) : P.deg (P.map (S.transport e) x) = P.deg x := by
  subst e
  simp

@[simp] lemma map_transport_top : P.map (S.transport e) ⊤ = ⊤ :=
  P.map_top (S.transport_iso e)

lemma map_transport_inf (x y) :
    P.map (S.transport e) (x ⊓ y) =
      P.map (S.transport e) x ⊓ P.map (S.transport e) y :=
  P.map_inf (S.transport_iso e) x y

@[simp] lemma comap_transport (x) :
    P.comap (S.transport e) x = P.map (S.transport e.symm) x := by
  subst e
  simp

end Transport

namespace Move

variable {P} {f : S.Hom A B} {k : ℝ}

lemma deg (h : P.Move f 0) {x : P.Cut A} (hx : P.Reg x) :
    P.deg (P.map f x) = P.deg x := by
  have h := h.lip hx (P.reg_bot A)
  simpa [sub_eq_zero] using h

lemma of_deg (reg : ∀ x, P.Reg (P.map f x) ↔ P.Reg x)
    (deg : ∀ x, P.Reg x → P.deg (P.map f x) = P.deg x) : P.Move f 0 where
  reg := reg
  lip hx hy := by simp only [deg _ hx, deg _ hy, sub_self, abs_zero, zero_mul, le_refl]

lemma cong (h : P.Move f k) {D} {g : S.Hom C D} (e : A = C) (e' : B = D)
    (comm : S.comp (S.transport e') f = S.comp g (S.transport e)) :
    P.Move g k := by
  subst e e'
  simp only [Studio.transport_refl, S.id_comp, S.comp_id] at comm
  exact comm ▸ h

end Move

namespace Glide
variable {P} {f : S.Hom A B} {k : ℝ}

lemma whisker (h : P.Glide f k) (H) : P.Glide (S.whisker H f) k where
  iso := h.iso.whisker H
  nonneg := h.nonneg
  move_whisker K := (h.move_whisker _).cong _ _ (S.whisker_assoc K H f)

lemma move (h : P.Glide f k) : P.Move f k :=
  (h.move_whisker 1).cong _ _ (S.whisker_one f)

end Glide

lemma Split.cong {P : Carpet S} {i : S.Hom A C} {j : S.Hom B C}
    (h : P.Split i j) {A' B' C'} {i' : S.Hom A' C'} {j' : S.Hom B' C'}
    (e₁ : A = A') (e₂ : B = B') (e : C = C')
    (comm₁ : S.comp (S.transport e) i = S.comp i' (S.transport e₁))
    (comm₂ : S.comp (S.transport e) j = S.comp j' (S.transport e₂)) :
    P.Split i' j' := by
  subst e₁ e₂ e
  simp only [Studio.transport_refl, S.id_comp, S.comp_id] at comm₁ comm₂
  subst i' j'
  exact h

namespace Sym
variable {P}

lemma split (h : P.Sym) (A B) :
    P.Split (S.inl A B) (S.inr A B) :=
  (h.split_ctx 1 A B).cong _ _ _ (S.whisker_one _) (S.whisker_one _)

lemma glide_braid (h : P.Sym) (A B) :
    P.Glide (S.braid A B) 0 :=
  ⟨S.braid_iso _ _, le_rfl, fun H => h.braid_ctx H A B⟩

end Sym

end Conjectures.Bsd.SeedC03.Carpet

end
end
end FromC03CarpetMap

/- C03.Carpet.Block -/
noncomputable section FromC03CarpetBlock

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.Carpet

open Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {S : Studio} (P : Carpet S) {A B C : S.Obj}

section
variable {i : S.Hom A C} {j : S.Hom B C} {p : S.Hom C A} {q : S.Hom C B}

lemma block_swap (x y) : P.block i j x y = P.block j i y x :=
  sup_comm ..

lemma block_mono {x x' y y'} (hx : x ≤ x') (hy : y ≤ y') :
    P.block i j x y ≤ P.block i j x' y' :=
  sup_le_sup (P.monotone_map i hx) (P.monotone_map j hy)

@[simp] lemma block_bot_right (x) : P.block i j x ⊥ = P.map i x := by simp [block]
@[simp] lemma block_bot_left (y) : P.block i j ⊥ y = P.map j y := by simp [block]

lemma block_sup (x x' y y') :
    P.block i j (x ⊔ x') (y ⊔ y') = P.block i j x y ⊔ P.block i j x' y' := by
  simp only [block, P.map_sup]
  exact sup_sup_sup_comm ..

variable (d : S.Double i j p q)
include d

lemma map_block_fst (x y) : P.map p (P.block i j x y) = x := by
  rw [block, P.map_sup, ← P.map_comp, ← P.map_comp, d.pi, d.pj]
  simp

lemma map_block_snd (x y) : P.map q (P.block i j x y) = y := by
  rw [P.block_swap, P.map_block_fst d.swap]

lemma le_block (z x y) :
    z ≤ P.block i j x y ↔ P.map p z ≤ x ∧ P.map q z ≤ y := by
  constructor
  · intro h
    exact ⟨(P.monotone_map p h).trans_eq (P.map_block_fst d x y),
      (P.monotone_map q h).trans_eq (P.map_block_snd d x y)⟩
  · rintro ⟨h₁, h₂⟩
    apply le_trans _ (P.block_mono h₁ h₂)
    simpa only [block, d.sum, P.map_id, P.map_comp] using
      P.map_add (S.comp i p) (S.comp j q) z

lemma block_le_block (x x' y y') :
    P.block i j x y ≤ P.block i j x' y' ↔ x ≤ x' ∧ y ≤ y' := by
  rw [P.le_block d, P.map_block_fst d, P.map_block_snd d]

lemma block_top : P.block i j ⊤ ⊤ = ⊤ :=
  top_unique ((P.le_block d ..).mpr ⟨le_top, le_top⟩)

lemma block_inf (x x' y y') :
    P.block i j (x ⊓ x') (y ⊓ y') = P.block i j x y ⊓ P.block i j x' y' :=
  eq_of_forall_le_iff fun z => by
    simp only [P.le_block d, le_inf_iff]
    exact and_and_and_comm

lemma block_top_right (x) : P.block i j x ⊤ = P.comap p x :=
  eq_of_forall_le_iff fun z => by rw [P.le_block d, P.gc]; simp

lemma block_top_left (y) : P.block i j ⊤ y = P.comap q y := by
  rw [P.block_swap, P.block_top_right d.swap]

lemma map_left_top : P.map i ⊤ = P.comap q ⊥ := by
  simpa only [block_bot_right] using P.block_top_left d ⊥

lemma map_right_top : P.map j ⊤ = P.comap p ⊥ :=
  P.map_left_top d.swap

lemma len_block (x y) : len (P.block i j x y) = len x + len y := by
  have h := len_val (P.block i j x ⊥) (P.block i j ⊥ y)
  rw [← P.block_inf d, ← P.block_sup, inf_bot_eq, bot_inf_eq, sup_bot_eq, bot_sup_eq,
    block_bot_right, block_bot_right, block_bot_left, P.map_bot, len_bot_eq, zero_add,
    P.len_map_cancel d.pi, P.len_map_cancel d.qj] at h
  exact h

omit d in
lemma axis_inf (z) :
    P.map i ⊤ ⊓ z = P.block i j (P.comap i z) ⊥ := by
  rw [block_bot_right, P.map_comap]

lemma axis_sup (z) :
    P.map i ⊤ ⊔ z = P.block i j ⊤ (P.map q z) := by
  rw [P.block_top_left d, P.comap_map, P.map_left_top d]

lemma comap_left_block (x y) : P.comap i (P.block i j x y) = x :=
  eq_of_forall_le_iff fun z => by
    rw [← P.gc, ← P.block_bot_right (j := j), P.block_le_block d]
    simp

lemma comap_right_block (x y) : P.comap j (P.block i j x y) = y := by
  rw [P.block_swap, P.comap_left_block d.swap]

lemma separate (hs : P.Split i j) {z : P.Cut C} (hz : P.Reg z) :
    P.Reg (P.comap i z) ∧ P.Reg (P.map q z) ∧
      P.deg z ≤ P.deg (P.comap i z) + P.deg (P.map q z) := by
  have ha : P.Reg (P.map i ⊤) := by
    rw [← P.block_bot_right (j := j), hs.reg]
    exact ⟨P.reg_top _, P.reg_bot _⟩
  have hu := P.reg_inf ha hz
  rw [P.axis_inf (j := j), hs.reg] at hu
  have hv := P.reg_sup ha hz
  rw [P.axis_sup d, hs.reg] at hv
  refine ⟨hu.1, hv.2, ?_⟩
  have h := P.supermod ha hz
  rw [P.axis_inf (j := j), P.axis_sup d, ← P.block_bot_right (j := j),
    hs.deg hv.1 hu.2, hs.deg hu.1 hu.2, hs.deg hv.1 hv.2] at h
  linarith only [h]

end

lemma Split.swap {P : Carpet S} {i : S.Hom A C} {j : S.Hom B C} (hs : P.Split i j) :
    P.Split j i where
  reg _ _ := by rw [P.block_swap, hs.reg, and_comm]
  deg hx hy := by rw [P.block_swap, hs.deg hy hx, add_comm]

lemma len_plus (x : P.Cut A) (y : P.Cut B) :
    len (P.plus x y) = len x + len y :=
  P.len_block (S.double A B) x y

lemma rk_plus (A B) : P.rk (S.plus A B) = P.rk A + P.rk B := by
  rw [rk, ← P.block_top (S.double A B), P.len_block (S.double ..)]

lemma total_block {i : S.Hom A C} {j : S.Hom B C} {p : S.Hom C A} {q : S.Hom C B}
    (d : S.Double i j p q) (hs : P.Split i j) : P.total C = P.total A + P.total B := by
  rw [total, ← P.block_top d, hs.deg (P.reg_top _) (P.reg_top _)]

section
variable (f : S.Hom A B)

lemma len_graph : len (P.graph f) = P.rk A :=
  P.len_map_cancel (S.fst_pair (S.id A) f) ⊤

lemma map_fst_graph : P.map (S.fst A B) (P.graph f) = ⊤ := by
  rw [graph, ← P.map_comp, S.fst_pair, P.map_id]
lemma map_snd_graph : P.map (S.snd A B) (P.graph f) = P.map f ⊤ := by
  rw [graph, ← P.map_comp, S.snd_pair]

lemma graph_snd (x) :
    P.map (S.snd A B) (P.graph f ⊓ P.comap (S.fst A B) x) = P.map f x := by
  rw [graph, ← P.map_comap, ← P.comap_comp, S.fst_pair, P.comap_id, ← P.map_comp, S.snd_pair]

lemma graph_fst (y) :
    P.map (S.fst A B) (P.graph f ⊓ P.comap (S.snd A B) y) = P.comap f y := by
  rw [graph, ← P.map_comap, ← P.comap_comp, S.snd_pair, ← P.map_comp, S.fst_pair, P.map_id]

lemma image_via_graph (x) :
    P.comap (S.inr A B) (P.comap (S.snd A B) ⊥ ⊔
      (P.graph f ⊓ P.comap (S.fst A B) x)) = P.map f x := by
  rw [← P.comap_map, ← P.comap_comp, S.snd_inr, P.comap_id, graph_snd]

lemma reg_map (hs : P.Split (S.inl A B) (S.inr A B))
    (hf : P.Reg (P.graph f)) {x : P.Cut A} (hx : P.Reg x) :
    P.Reg (P.map f x) := by
  have h : P.Reg (P.comap (S.fst A B) x) := by
    rw [← P.block_top_right (S.double A B), hs.reg]
    exact ⟨hx, P.reg_top _⟩
  rw [← graph_snd]
  exact (P.separate (S.double A B) hs (P.reg_inf hf h)).2.1

lemma reg_comap (hs : P.Split (S.inl A B) (S.inr A B))
    (hf : P.Reg (P.graph f)) {y : P.Cut B} (hy : P.Reg y) :
    P.Reg (P.comap f y) := by
  have h : P.Reg (P.comap (S.snd A B) y) := by
    rw [← P.block_top_left (S.double A B), hs.reg]
    exact ⟨P.reg_top _, hy⟩
  rw [← graph_fst]
  exact (P.separate (S.double A B).swap hs.swap (P.reg_inf hf h)).2.1

end

section
variable {i : S.Hom A C} {j : S.Hom B C} {p : S.Hom C A} {q : S.Hom C B}

lemma proj_bound (d : S.Double i j p q) (hs : P.Split i j)
    {z : P.Cut C} (hz : P.Reg z) (h : len (P.map q z) = len z) :
    P.deg z ≤ P.deg (P.map q z) := by
  rw [P.len_map, sub_eq_self] at h
  rw [← P.map_left_top d, inf_comm, ← P.map_comap, P.len_map_cancel d.pi, len_eq_zero] at h
  have h' := (P.separate d hs hz).2.2
  rwa [h, P.deg_bot, zero_add] at h'

private lemma via_relation (d : S.Double i j p q) (hs : P.Split i j)
    {r : P.Cut C} (hr : P.Reg r) (hd : P.total A ≤ P.deg r)
    (hp : P.map p r = ⊤) (hq : len (P.map q r) = len r)
    {x} (hx : P.Reg x) :
    P.deg x ≤ P.deg (P.map q (r ⊓ P.comap p x)) := by
  have hu : P.Reg (P.comap p x) := by
    rw [← P.block_top_right d, hs.reg]
    exact ⟨hx, P.reg_top _⟩
  have join : r ⊔ P.comap p x = ⊤ := by
    rw [sup_comm, ← P.comap_sup_map, hp, sup_top_eq, P.comap_top]
  have h := P.supermod hr hu
  rw [join] at h
  have h₁ : P.deg (P.comap p x) = P.deg x + P.total B := by
    rw [← P.block_top_right d]
    exact hs.deg hx (P.reg_top _)
  change _ ≤ _ + P.total C at h
  rw [h₁, P.total_block d hs] at h
  refine le_trans (by linarith only [hd, h]) (P.proj_bound d hs (P.reg_inf hr hu) ?_)
  rw [P.len_map, sub_eq_self, len_eq_zero] at hq ⊢
  exact bot_unique ((inf_le_inf inf_le_left le_rfl).trans hq.le)

end

lemma deg_graph_le {f : S.Hom A B} (hs : P.Split (S.inl A B) (S.inr A B))
    (hf : P.Reg (P.graph f)) : P.deg (P.graph f) ≤ P.total A := by
  rw [total, ← P.map_fst_graph f]
  exact P.proj_bound (S.double A B).swap hs.swap hf (by rw [map_fst_graph, len_graph])

lemma Integral.move {P : Carpet S} {f : S.Hom A B} (hf : P.Integral f)
    (hs : P.Split (S.inl A B) (S.inr A B))
    (h : S.IsIso f) (ht : P.total A = P.total B) : P.Move f 0 := by
  apply Move.of_deg
  · intro x
    refine ⟨fun hx => ?_, P.reg_map f hs hf.reg⟩
    rw [← P.comap_map_cancel h.inv_comp x]
    exact P.reg_comap f hs hf.reg hx
  intro x hx
  apply le_antisymm
  · have hi := P.via_relation (S.double A B).swap hs.swap hf.reg (ht.ge.trans hf.le)
      ((P.map_snd_graph f).trans (P.map_top h)) (by rw [map_fst_graph, len_graph])
      (P.reg_map f hs hf.reg hx)
    rwa [graph_fst, P.comap_map_cancel h.inv_comp] at hi
  · rw [← graph_snd]
    exact P.via_relation (S.double A B) hs hf.reg hf.le (P.map_fst_graph f)
      (by rw [map_snd_graph, P.len_map_iso h, len_graph]) hx

theorem weakPB : P.toSeed.WeakPB := by
  intro A B C f g x y hfg
  let w := S.comp f (S.fst A B) - S.comp g (S.snd A B)
  let z := P.block (S.inl A B) (S.inr A B) x y
  let v := P.map (S.inr A B) y
  refine ⟨_, S.fst A B, S.snd A B, z ⊓ P.comap w ⊥, ?_, ?_, ?_⟩
  · have wl : S.comp w (S.inl A B) = f := by simp [w, S.sub_comp, S.comp_assoc]
    have wr : S.comp w (S.inr A B) = -g := by simp [w, S.sub_comp, S.comp_assoc]
    have hw : z ≤ P.comap w ⊥ ⊔ v := by
      rw [← P.comap_map, ← P.gc]
      unfold v z block
      rw [P.map_sup, ← P.map_comp, ← P.map_comp, wl, wr, P.map_neg, sup_eq_right.mpr hfg]
    have hw' : z ⊓ P.comap w ⊥ ⊔ v = z := by
      rw [inf_sup_assoc_of_le _ (show v ≤ z from le_sup_right), inf_of_le_left hw]
    have hv : P.map (S.fst A B) v = ⊥ := by
      unfold v
      rw [← P.map_comp, S.fst_inr, P.map_zero]
    rw [← sup_bot_eq (P.map _ (_ ⊓ _)), ← hv, ← P.map_sup, hw']
    exact P.map_block_fst (S.double A B) x y
  · exact (P.monotone_map _ inf_le_left).trans_eq (P.map_block_snd (S.double A B) x y)
  · exact bot_unique ((P.gc ..).mpr inf_le_right)

end Conjectures.Bsd.SeedC03.Carpet

end
end
end FromC03CarpetBlock

/- C03.Carpet.Cylinder -/
noncomputable section FromC03CarpetCylinder

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.Carpet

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

end Conjectures.Bsd.SeedC03.Carpet

end
end
end FromC03CarpetCylinder

/- C03.Carpet.Simulate.Whiskers -/
noncomputable section FromC03CarpetSimulateWhiskers

section

noncomputable section

namespace Conjectures.Bsd.SeedC03.Carpet

open Builder Sheet Arr Ob
variable {S : Studio} {P : Carpet S} {C : Sheet} {F : P.toSeed.Display C}
variable {A B Z : S.Obj}

namespace Operations

section
variable (F)

theorem arr_shift_after {Z} (f : S.Hom A B) (e : B = Z) :
    F.arr (S.comp (S.transport e) f) = F.arr f := by
  subst Z
  change F.arr (S.comp (S.id _) f) = _
  rw [S.id_comp]

theorem arr_shift_before {Z} (e : Z = A) (f : S.Hom A B) :
    F.arr (S.comp f (S.transport e)) = F.arr f := by
  subst Z
  change F.arr (S.comp f (S.id _)) = _
  rw [S.comp_id]

theorem cut_shift (x : P.Cut A) (e : A = B) :
    F.cut (P.map (S.transport e) x) = F.cut x := by
  subst B
  change F.cut (P.map (S.id _) x) = _
  rw [P.map_id]

def translate (A : S.Obj) : P.toSeed.Display C where
  obj B := F.obj (A * B)
  arr f := F.arr (S.whisker A f)
  cut x := F.cut (P.left A x)
  arr_on f := F.arr_on (S.whisker A f)
  arr_id B := by rw [S.whisker_id, F.arr_id]
  arr_comp g f := by rw [S.whisker_comp, F.arr_comp]
  arr_add f g := by rw [S.whisker_add, F.arr_add]
  cut_top B := by rw [P.left_top, F.cut_top]
  cut_bot B := by rw [P.left_bot, F.cut_bot]
  cut_inf x y := by rw [P.left_inf, F.cut_inf]
  cut_map f x := by rw [P.left_map, F.cut_map]
  cut_comap f x := by rw [P.left_comap, F.cut_comap]

end

def ops (h : F.Simulation) : Whiskering C where
  unit := F.obj 1
  prod X Y := F.obj (h.label X * h.label Y)
  braid X Y := F.arr (S.braid (h.label X) (h.label Y))
  left X := h.push (translate F (h.label X))
  cyl X := h.carry (translate F (h.label X))

variable (h : F.Simulation)

theorem prod (A B) :
    (ops h).prod (F.obj A) (F.obj B) = F.obj (A*B) := by simp [ops]

theorem braid (A B) :
    (ops h).braid (F.obj A) (F.obj B) = F.arr (S.braid A B) := by
  dsimp only [ops]
  rw [h.label_obj, h.label_obj]

theorem left (A) (f : S.Hom B Z) :
    (ops h).left (F.obj A) (F.arr f) = F.arr (S.whisker A f) := by
  dsimp only [ops]
  rw [h.label_obj, h.push_arr]; rfl

theorem cyl (A) (x : P.Cut B) :
    (ops h).cyl (F.obj A) (F.obj B) (F.cut x) = F.cut (P.left A x) := by
  dsimp only [ops]
  rw [h.label_obj, h.carry_cut]; rfl

theorem right (f : S.Hom A Z) (B) :
    (ops h).right (F.arr f) (F.obj B) = F.arr (S.tensor f (S.id B)) := by
  rw [Whiskering.right, left, F.src_arr, F.tgt_arr, braid, braid,
    ← F.arr_comp, ← F.arr_comp, ← S.comp_assoc, Studio.whisker,
    S.braid_nat, S.comp_assoc, S.braid_braid, S.comp_id]

theorem cylR (x : P.Cut A) (B) :
    (ops h).cylR (F.obj A) (F.obj B) (F.cut x) = F.cut (P.right x B) := by
  rw [Whiskering.cylR, cyl, braid, ← F.cut_map, P.braid_left]

theorem rect (x : P.Cut A) (y : P.Cut B) :
    (ops h).rect (F.obj A) (F.obj B) (F.cut x) (F.cut y) = F.cut (P.box x y) := by
  rw [Whiskering.rect, cyl, cylR, box, F.cut_inf]

theorem unit : (ops h).unit = F.obj 1 := rfl

theorem laws : (ops h).Laws h.wires where
  unit_prod X := by
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    rw [unit, prod, one_mul]
  prod_unit X := by
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    rw [unit, prod, mul_one]
  prod_assoc X Y Z := by
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    obtain ⟨B,rfl⟩ := h.obj_bij.2 Y
    obtain ⟨D,rfl⟩ := h.obj_bij.2 Z
    rw [prod h A B, prod h B D, prod, prod, mul_assoc]
  act X := h.laws (translate F (h.label X))
  left_wire := by
    rintro X _ ⟨B,D,f,rfl⟩
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    rw [left]
    exact F.wire _
  left_unit := by
    rintro _ ⟨A,B,f,rfl⟩
    rw [unit, left, ← arr_shift_after F _ (one_mul B), S.whisker_one,
      arr_shift_before]
  left_prod := by
    rintro X Y _ ⟨D,E,f,rfl⟩
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    obtain ⟨B,rfl⟩ := h.obj_bij.2 Y
    rw [prod, left, left, left,
      ← arr_shift_after F _ (mul_assoc A B E), S.whisker_assoc, arr_shift_before]
  cyl_unit := by
    intro X U hu
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    obtain ⟨x,rfl⟩ := h.cut_surj hu
    rw [unit, cyl, ← cut_shift F _ (one_mul A), P.one_left]
  cyl_prod := by
    intro X Y Z U hu
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    obtain ⟨B,rfl⟩ := h.obj_bij.2 Y
    obtain ⟨D,rfl⟩ := h.obj_bij.2 Z
    obtain ⟨x,rfl⟩ := h.cut_surj hu
    rw [prod, prod, cyl, cyl, cyl, ← cut_shift F _ (mul_assoc A B D), P.mul_left]
  braid_on X Y := F.arr_on (S.braid (h.label X) (h.label Y))
  braid_wire X Y := F.wire (S.braid (h.label X) (h.label Y))
  braid_braid X Y := by
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    obtain ⟨B,rfl⟩ := h.obj_bij.2 Y
    rw [braid, braid, ← F.arr_comp, S.braid_braid, F.arr_id, prod]
  braid_prod X Y Z := by
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    obtain ⟨B,rfl⟩ := h.obj_bij.2 Y
    obtain ⟨D,rfl⟩ := h.obj_bij.2 Z
    rw [prod, braid, braid, braid, right, left, S.braid_mul,
      arr_shift_after, F.arr_comp, arr_shift_after, arr_shift_before]
    rfl
  interchange := by
    rintro _ _ ⟨A,B,f,rfl⟩ ⟨D,E,g,rfl⟩
    rw [F.src_arr, F.tgt_arr, F.src_arr, F.tgt_arr, left, left, right, right,
      Studio.whisker, Studio.whisker, ← F.arr_comp, ← F.arr_comp,
      S.id_comp_tensor, S.tensor_comp_id]
  slide := by
    rintro _ Y V ⟨A,B,f,rfl⟩ hv
    obtain ⟨D,rfl⟩ := h.obj_bij.2 Y
    obtain ⟨y,rfl⟩ := h.cut_surj hv
    rw [F.src_arr, F.tgt_arr, right, cyl, cyl, ← F.cut_map]
    exact F.cut_mono (P.map_tensor_left_le ..)

theorem rankTest [C.Length] (p : P.Pure) (v : P.PreservesLen F) :
    (ops h).RankTest Conjectures.Bsd.SeedC03.HeckeWeil.AR.len := by
  intro X Y U V hu hv
  obtain ⟨A,rfl⟩ := h.obj_bij.2 X
  obtain ⟨B,rfl⟩ := h.obj_bij.2 Y
  obtain ⟨x,rfl⟩ := h.cut_surj hu
  obtain ⟨y,rfl⟩ := h.cut_surj hv
  rw [rect, v, v, v, p.len_box]

end Operations

end Conjectures.Bsd.SeedC03.Carpet

end
end
end FromC03CarpetSimulateWhiskers

/- C03.Carpet.Simulate.Rank -/
noncomputable section FromC03CarpetSimulateRank

section

noncomputable section

namespace Conjectures.Bsd.SeedC03.Carpet

open Builder Sheet Arr Ob
variable {S : Studio} {P : Carpet S} {C : Sheet} {F : P.toSeed.Display C}
variable {A B Z : S.Obj}

open Conjectures.Bsd.SeedC03.HeckeWeil.AR

theorem PreservesLen.isometry [C.Length] (v : P.PreservesLen F) (A) :
    Isometry (fun x : P.Cut A => F.cut x) := by
  refine Isometry.of_dist_eq fun x y => ?_
  rw [Cut.dist_eq, RankLat.dist_eq_d1]
  unfold PreservesLen at v
  simp only [d1, gap, ← F.cut_inf, v]

theorem PreservesLen.complete [C.Length] [C.Ranked] (v : P.PreservesLen F)
    (h : F.Simulation) : C.Complete := by
  apply Complete.ofFiber
  intro X
  obtain ⟨A,rfl⟩ := h.obj_bij.2 X
  have e : Set.range (fun x : P.Cut A => F.cut x) = Set.Iic (F.obj A).full := by
    ext U
    constructor
    · rintro ⟨x,rfl⟩; exact F.cut_full x
    · exact fun hu => h.cut_surj hu
  rw [← e]
  exact (v.isometry A).isUniformInducing.isComplete_range

theorem simulateRank (P : Carpet S) :
    ∃ (C : Sheet) (_ : C.Length) (F : P.toSeed.Display C),
      F.Simulation ∧ F.obj S.zero = 0 ∧ P.PreservesLen F ∧ C.Complete := by
  obtain ⟨C,F,h,z,-⟩ := P.weakPB.exists_simulation S.zero
    (by rw [← P.map_id ⊤, S.id_zero, P.map_zero])
  let v : P.toSeed.Value := {
    val := len
    modular := len_val
    nullity := fun f x => by rw [P.len_map, sub_add_cancel]
  }
  obtain ⟨L,_,e⟩ := h.exists_length v (fun _ => strictMono_len)
  have p : P.PreservesLen F := fun {A} => e A
  exact ⟨C,L,F,h,z,p,p.complete h⟩

end Conjectures.Bsd.SeedC03.Carpet

end
end
end FromC03CarpetSimulateRank

/- C03.Carpet.Simulate.Simulation -/
noncomputable section FromC03CarpetSimulateSimulation

section

noncomputable section

namespace Conjectures.Bsd.SeedC03.Carpet

open Builder Sheet Arr Ob
variable {S : Studio} {P : Carpet S} {C : Sheet} {F : P.toSeed.Display C}
variable {A B Z : S.Obj}

namespace Operations

open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable (h : F.Simulation)

theorem realizes [C.Tensor] [C.Rectangle]
    (e : (ops h).Extended h.wires) : P.Realizes F where
  obj_one := e.one.symm
  obj_mul A B := by rw [e.mul, prod]
  arr_braid A B := by rw [e.swap, braid]
  arr_tensor f g := by
    rw [mul_eq_comp, F.tgt_arr, F.src_arr,
      e.right _ (F.wire f), e.left _ (F.wire g), right, left,
      Studio.whisker, ← F.arr_comp, S.tensor_comp_id]
  cut_right x B := by rw [e.cylR _ (F.cut_full x), cylR]

theorem productLength [C.Length] [C.Tensor] [C.Rectangle]
    (p : P.Pure) (v : P.PreservesLen F)
    (e : (ops h).Extended h.wires) : C.ProductLength where
  len_one := by
    rw [← Rectangle.full_one, e.one, unit, ← F.cut_top, v, P.rk_one]
  len_mul hu hv := by rw [e.rect hu hv, rankTest h p v hu hv]

end Operations

open Operations

theorem simulate [Whiskering.Available] (p : P.Pure) : P.HasSimulation := by
  obtain ⟨C,_,F,h,z,v,_⟩ := simulateRank P
  obtain ⟨t,r,u,e⟩ := Whiskering.Available.hasExtension (laws h) (rankTest h p v)
  exact ⟨C,t,r,inferInstance,F,u,inferInstance,productLength h p v e,h,z,realizes h e,v⟩

end Conjectures.Bsd.SeedC03.Carpet

end
end
end FromC03CarpetSimulateSimulation
