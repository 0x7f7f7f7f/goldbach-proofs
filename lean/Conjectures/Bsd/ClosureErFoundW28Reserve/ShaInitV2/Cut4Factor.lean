import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.Cut4Image

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- Port of openai/math RankCircuits/HX/Factor.lean,
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
   All constructions use the subquotients and graphs of W2cHxCore. -/

noncomputable section

namespace Conjectures.Bsd.ShaInitialV2.W2.HX

variable {G : W1.Scale} {kx : Sig G} {C : HXSys G kx} {s : Obs G}

namespace HXSys

variable {X Y Z : C.Obj}
open Obj

namespace Obj.Hom

def Injective (f : Hom X Y) : Prop :=
  ∀ ⦃s⦄ ⦃x x' : X.El s⦄, f x = f x' → x = x'

def Surjective (f : Hom X Y) : Prop :=
  ∀ ⦃s⦄ (y : Y.El s), ∃ x, f x = y

def Bijective (f : Hom X Y) : Prop := f.Injective ∧ f.Surjective

variable {f : Hom X Y}

theorem ker_eq_bot_iff : f.ker = ⊥ ↔ f.Injective := by
  constructor
  · intro h t x x' e
    rw [← sub_eq_zero, ← Sub.mem_bot, ← h,mem_ker,apply_sub,e,sub_self]
  · intro h
    apply le_antisymm _ bot_le
    intro t x hx
    exact Sub.mem_bot.mpr (h ((mem_ker.mp hx).trans f.apply_zero.symm))

theorem range_eq_top_iff : f.range = ⊤ ↔ f.Surjective := by
  rw [eq_top_iff]
  exact ⟨fun h _ _ => mem_range.mp (h Sub.mem_top),
    fun h _ _ _ => mem_range.mpr (h _)⟩

theorem injective_iff_top :
    f.Injective ↔ ∀ ⦃x x' : X.El ⊤⦄, f x = f x' → x = x' := by
  refine ⟨fun h _ _ => fun e => h e,fun h => ker_eq_bot_iff.mp ?_⟩
  apply Sub.ext
  intro x
  rw [mem_ker,Sub.mem_bot]
  exact ⟨fun e => h (e.trans f.apply_zero.symm),by rintro rfl; exact f.apply_zero⟩

theorem injective_iff :
    f.Injective ↔ ∀ x : X.El ⊤, f x = 0 → x = 0 := by
  rw [← ker_eq_bot_iff, ← le_bot_iff, Sub.le_iff]
  simp only [mem_ker,Sub.mem_bot]

theorem surjective_iff : f.Surjective ↔ ∀ y : Y.El ⊤, ∃ x, f x = y := by
  rw [← range_eq_top_iff, eq_top_iff, Sub.le_iff]
  simp only [Sub.mem_top,true_implies,mem_range]

theorem Injective.ker (h : f.Injective) : f.ker = ⊥ := ker_eq_bot_iff.mpr h
theorem Surjective.range (h : f.Surjective) : f.range = ⊤ := range_eq_top_iff.mpr h

theorem Injective.eq_iff (h : f.Injective) {x x' : X.El s} :
    f x = f x' ↔ x = x' := ⟨fun e => h e,by rintro rfl; rfl⟩

theorem Injective.preimage_image (h : f.Injective) (U : X.Sub) :
    f.preimage (f.image U) = U := by rw [Hom.preimage_image,h.ker,bot_sup_eq]

theorem Surjective.image_preimage (h : f.Surjective) (V : Y.Sub) :
    f.image (f.preimage V) = V := by rw [Hom.image_preimage,h.range,top_inf_eq]

theorem Injective.apply_mem_image (h : f.Injective) {U : X.Sub} {x : X.El s} :
    (f.image U).contains (f x) ↔ U.contains x := by rw [← mem_preimage,h.preimage_image]

theorem Injective.dim_image (h : f.Injective) (U : X.Sub) :
    (f.image U).dim = U.dim := by
  simpa only [h.ker,inf_bot_eq,Sub.dim_bot,zero_add] using f.dim_inf_ker_add_image U

theorem Injective.rank (h : f.Injective) : f.rank = X.dim := h.dim_image ⊤
theorem Surjective.rank (h : f.Surjective) : f.rank = Y.dim := by rw [Hom.rank,h.range,Sub.dim_top]

theorem injective_iff_dim_le_rank : f.Injective ↔ X.dim ≤ f.rank := by
  refine ⟨fun h => h.rank.ge, fun h => ker_eq_bot_iff.mp (Sub.dim_eq_zero.mp ?_)⟩
  unfold rank at h
  linarith only [h,f.dim_ker_add_range, f.ker.dim_nonneg]

theorem surjective_iff_dim_le_rank : f.Surjective ↔ Y.dim ≤ f.rank :=
  ⟨fun h => h.rank.ge,
    fun h => range_eq_top_iff.mp (Sub.eq_of_le_of_dim_ge le_top h)⟩

theorem Injective.bijective (h : f.Injective) (d : Y.dim ≤ X.dim) : f.Bijective :=
  ⟨h,surjective_iff_dim_le_rank.mpr (by rwa [h.rank])⟩

theorem Surjective.bijective (h : f.Surjective) (d : X.dim ≤ Y.dim) : f.Bijective :=
  ⟨injective_iff_dim_le_rank.mpr (by rwa [h.rank]),h⟩

theorem Bijective.dim_eq (h : f.Bijective) : X.dim = Y.dim := h.1.rank.symm.trans h.2.rank

theorem Injective.comp {g : Hom Y Z} (hg : g.Injective) (hf : f.Injective) :
    (g.comp f).Injective := by intro t x y; simp [hg.eq_iff,hf.eq_iff]

theorem Surjective.comp {g : Hom Y Z} (hg : g.Surjective) (hf : f.Surjective) :
    (g.comp f).Surjective := by
  intro t z
  obtain ⟨y,rfl⟩ := hg z
  obtain ⟨x,rfl⟩ := hf y
  exact ⟨x,by simp⟩

theorem Bijective.comp {g : Hom Y Z} (hg : g.Bijective) (hf : f.Bijective) :
    (g.comp f).Bijective := ⟨hg.1.comp hf.1,hg.2.comp hf.2⟩

private theorem mono_rel (f : Hom X Y) (g : Hom Z Y) (z : Z.El s) (x : X.El s) :
    (f.graph.inv.after g.graph).contains (pairEl z x) ↔ f x = g z := by
  rw [Sub.mem_after,El.fst_pair,El.snd_pair]
  simp only [Sub.mem_inv,El.snd_pair,El.fst_pair,pair_mem_graph,exists_eq_left']

def monoLift (f : Hom X Y) (g : Hom Z Y) (hf : f.Injective)
    (h : g.range ≤ f.range) : Hom Z X :=
  (f.graph.inv.after g.graph).toHom (by
    constructor
    · intro z
      obtain ⟨x,e⟩ := mem_range.mp (h (g.apply_mem_range z))
      exact ⟨x,(mono_rel ..).mpr e⟩
    · intro z x x' a b
      exact hf (((mono_rel ..).mp a).trans ((mono_rel ..).mp b).symm))

private theorem epi_rel (f : Hom X Y) (g : Hom X Z) (y : Y.El s) (z : Z.El s) :
    (g.graph.after f.graph.inv).contains (pairEl y z) ↔ ∃ x, f x = y ∧ g x = z := by
  rw [Sub.mem_after,El.fst_pair,El.snd_pair]
  simp only [Sub.mem_inv,El.snd_pair,El.fst_pair,pair_mem_graph]

def epiDesc (f : Hom X Y) (g : Hom X Z) (hf : f.Surjective)
    (h : f.ker ≤ g.ker) : Hom Y Z :=
  (g.graph.after f.graph.inv).toHom (by
    constructor
    · intro y
      obtain ⟨x,rfl⟩ := hf y
      exact ⟨g x,(epi_rel ..).mpr ⟨x,rfl,rfl⟩⟩
    · intro y z z' a b
      obtain ⟨x,e,rfl⟩ := (epi_rel ..).mp a
      obtain ⟨x',e',rfl⟩ := (epi_rel ..).mp b
      rw [← sub_eq_zero, ← apply_sub, ← mem_ker]
      exact h (by rw [mem_ker,apply_sub,e,e',sub_self]))

@[simp] theorem monoLift_spec {g : Hom Z Y} (hf h) (z : Z.El s) :
    f (f.monoLift g hf h z) = g z := by
  apply (mono_rel f g z _).mp
  exact pair_mem_graph.mpr (rfl : f.monoLift g hf h z = _)

@[simp] theorem epiDesc_spec {g : Hom X Z} (hf h) (x : X.El s) :
    f.epiDesc g hf h (f x) = g x := by
  rw [epiDesc,Sub.toHom_apply,epi_rel]
  exact ⟨x,rfl,rfl⟩

def inv (f : Hom X Y) (h : f.Bijective) : Hom Y X :=
  f.monoLift (id Y) h.1 (by rw [h.2.range]; exact le_top)

@[simp] theorem apply_inv (h : f.Bijective) (y : Y.El s) :
    f (f.inv h y) = y := by simp [inv]

@[simp] theorem inv_apply (h : f.Bijective) (x : X.El s) :
    f.inv h (f x) = x := h.1 (by simp)

theorem bijective_of_inverse (g : Hom Y X)
    (l : ∀ x : X.El ⊤, g (f x) = x)
    (r : ∀ y : Y.El ⊤, f (g y) = y) : f.Bijective := by
  constructor
  · rw [injective_iff_top]
    intro x x' h
    rw [← l x,← l x',h]
  · exact surjective_iff.mpr (fun y => ⟨_, r y⟩)

@[simp] theorem inv_bijective (h : f.Bijective) : (f.inv h).Bijective :=
  bijective_of_inverse f (by simp) (by simp)

end Obj.Hom

end HXSys

end Conjectures.Bsd.ShaInitialV2.W2.HX
