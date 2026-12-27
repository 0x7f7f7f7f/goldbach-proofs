import Conjectures.Cuts.Refute9e8c2ffb8ea7d326dff20041.Setup

/- Transport of vectors with bounded supports through linear tests. -/

noncomputable section

open P751 Module Filter
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open W1 (Scale)
open W2 W2.HX W2.ScaleExt
open scoped Classical

namespace WriteObstruction

namespace FiniteModel
open TensorProduct
open P751.Std (Flat)

/-- Identify every tensor product of two copies of the free rational
space with the same ambient space. -/
def decode : TensorProduct ℚ V V ≃ₗ[ℚ] V :=
  (Finsupp.basisSingleOne.tensorProduct Finsupp.basisSingleOne).equiv
    Finsupp.basisSingleOne Nat.pairEquiv

def dot (f g : E) : E :=
  decode.toLinearMap.comp ((TensorProduct.map f g).comp decode.symm.toLinearMap)

theorem dot_on (f g : E) (x y : V) :
    dot f g (decode (x ⊗ₜ[ℚ] y)) = decode (f x ⊗ₜ[ℚ] g y) := by
  simp [dot]

theorem dots_ext {f g : E}
    (h : ∀ x y : V, f (decode (x ⊗ₜ[ℚ] y)) = g (decode (x ⊗ₜ[ℚ] y))) : f = g := by
  apply LinearMap.ext
  intro u
  obtain ⟨w,rfl⟩ := decode.surjective u
  induction w using TensorProduct.inductionOn with
  | tmul x y => exact h x y
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]

theorem dot_mul (a b c d : E) : dot (a*b) (c*d) = dot a c * dot b d := by
  apply dots_ext
  intro x y
  simp only [dot_on,mul_apply_eq_comp]

theorem dot_add (a b c : E) : dot (a+b) c = dot a c + dot b c := by
  apply dots_ext
  intro x y
  simp only [dot_on,LinearMap.add_apply,add_tmul,map_add]

def copy (b : Flat) : E →+ E where
  toFun f := dot f (P751.Std.P b)
  map_zero' := by
    apply dots_ext
    intro x y
    simp [dot_on]
  map_add' a b := dot_add ..

theorem copy_mul (b : Flat) (a c : E) : copy b (a*c) = copy b a * copy b c := by
  have h : P751.Std.P b * P751.Std.P b = P751.Std.P b :=
    (P751.Std.fixed _ _).mpr le_rfl
  exact (congrArg (dot (a*c)) h.symm).trans (dot_mul ..)

def productMap (a b : Flat) : TensorProduct ℚ a.val b.val →ₗ[ℚ] V :=
  decode.toLinearMap.comp (TensorProduct.map a.val.subtype b.val.subtype)

theorem product_range (a b : Flat) :
    LinearMap.range (copy b (P751.Std.P a)) = LinearMap.range (productMap a b) := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    obtain ⟨w,rfl⟩ := decode.surjective v
    induction w using TensorProduct.inductionOn with
    | tmul x y =>
      refine ⟨(⟨_,P751.Std.pm a x⟩ : a.val) ⊗ₜ[ℚ] (⟨_,P751.Std.pm b y⟩ : b.val),?_⟩
      simpa [productMap,copy] using (dot_on (P751.Std.P a) (P751.Std.P b) x y).symm
    | add x y hx hy =>
      rw [map_add,map_add]
      exact Submodule.add_mem _ hx hy
  · rintro _ ⟨w,rfl⟩
    induction w using TensorProduct.inductionOn with
    | tmul x y =>
      refine ⟨decode (x.val ⊗ₜ[ℚ] y.val),?_⟩
      simpa [productMap,copy,P751.Std.pf a x.property,P751.Std.pf b y.property] using
        dot_on (P751.Std.P a) (P751.Std.P b) x.val y.val
    | add x y hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ hx hy

theorem copy_size (a b : Flat) :
    P751.Std.fin (copy b (P751.Std.P a)) ∧
    P751.Std.rk (copy b (P751.Std.P a)) ≤ P751.Std.dim a * P751.Std.dim b := by
  unfold P751.Std.fin P751.Std.rk P751.Std.dim
  rw [product_range]
  have h := (productMap a b).finrank_range_le
  rw [Module.finrank_tensorProduct] at h
  exact ⟨inferInstance,by exact_mod_cast h⟩

end FiniteModel

end WriteObstruction

end

noncomputable section

open P751 Module Filter
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open W1 (Scale)
open W2 W2.HX W2.ScaleExt
open scoped Classical

namespace WriteObstruction

namespace FiniteModel
open TensorProduct
open P751.Std (Flat)

def basePoint : V := Finsupp.single 0 1

def slot : E := decode.toLinearMap.comp (TensorProduct.mk ℚ V V basePoint)

theorem slot_inj : Function.Injective slot := by
  intro x y h
  have e := decode.injective (show decode (basePoint ⊗ₜ[ℚ] x) = decode (basePoint ⊗ₜ[ℚ] y) from h)
  have f := congrArg (TensorProduct.map (Finsupp.lapply 0 : V →ₗ[ℚ] ℚ) (LinearMap.id : E)) e
  simpa [basePoint] using congrArg (TensorProduct.lid ℚ V) f

theorem slot_map (g : E) (x : V) : dot 1 g (slot x) = slot (g x) :=
  dot_on _ _ _ _

def frame (U : Flat) : Flat := P751.Std.im U slot

theorem frame_dim (U : Flat) : P751.Std.dim (frame U) = P751.Std.dim U := by
  have h := (Submodule.equivMapOfInjective slot slot_inj U.val).finrank_eq
  exact congrArg Nat.cast h.symm

theorem frame_mem (U : Flat) (x : V) : slot x ∈ (frame U).val ↔ x ∈ U.val := by
  refine ⟨?_,fun hx => ⟨x,hx,rfl⟩⟩
  rintro ⟨a,ha,e⟩
  rwa [← slot_inj e]

theorem frame_range (U : Flat) :
    LinearMap.range (copy U (P751.Std.P P751.Std.unit)) = (frame U).val := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    obtain ⟨w,rfl⟩ := decode.surjective v
    induction w using TensorProduct.inductionOn with
    | tmul x y =>
      obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp
        (show P751.Std.P P751.Std.unit x ∈ Submodule.span ℚ ({basePoint} : Set V)
          from P751.Std.pm P751.Std.unit x)
      refine ⟨a • P751.Std.P U y,U.val.smul_mem a (P751.Std.pm U y),?_⟩
      change decode (basePoint ⊗ₜ[ℚ] (a • P751.Std.P U y)) = dot _ _ _
      rw [dot_on,← ha,smul_tmul]
    | add x y hx hy =>
      rw [map_add,map_add]
      exact Submodule.add_mem _ hx hy
  · rintro _ ⟨a,ha,rfl⟩
    refine ⟨slot a,?_⟩
    change dot _ _ (decode (basePoint ⊗ₜ[ℚ] a)) = _
    rw [dot_on,P751.Std.pf _ ha,P751.Std.pf _ (Submodule.subset_span (Set.mem_singleton basePoint))]
    rfl

end FiniteModel

end WriteObstruction

end

noncomputable section

open P751 Module Filter
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open W1 (Scale)
open W2 W2.HX W2.ScaleExt
open scoped Classical

namespace WriteObstruction

namespace FiniteModel
open TensorProduct
open P751.Std (Flat)

/-- Source and test representation, including the marked last input. -/
structure Board where
  p : Pattern
  c : Challenge p

abbrev boardD (z : Board) := z.p.D
abbrev boardB (z : Board) := z.c.B

theorem mark_le (p : Pattern) (i : ℕ) : p.mark i ≤ p.D.val := by
  rw [Pattern.mark]
  split
  · exact p.sub i
  · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr p.hv)

def trimFlat (A : Flat) (X : L) (h : X ≤ A.val) : Flat :=
  ⟨X,Submodule.finiteDimensional_of_le h⟩

def startD (z : Board) (i : ℕ) : Flat :=
  trimFlat _ (z.p.mark i) (mark_le _ i)

def startB (z : Board) (i : ℕ) : Flat :=
  trimFlat _ _ (z.c.sub i)

def valid (z : Board) (S : Finset V) (u : E) : Prop :=
  ∀ x ∈ Submodule.span ℚ (S : Set V), u x ∈ z.c.B.val ∧ z.c.π (u x) = x ∧
      ∀ i, x ∈ z.p.mark i → u x ∈ z.c.Y i

def cross (z : Board) (u : E) : E :=
  dot 1 (P751.Std.P z.c.B * u * P751.Std.P z.p.D)

theorem cross_slot {z : Board} {S : Finset V} {u : E} (h : valid z S u)
    {x : V} (hx : x ∈ z.p.D.val) (hs : x ∈ Submodule.span ℚ (S : Set V)) :
    cross z u (slot x) = slot (u x) := by
  rw [cross,slot_map,mul_apply_eq_comp,P751.Std.pf _ hx,mul_apply_eq_comp,
    P751.Std.pf _ (h x hs).1]

theorem commute (z : Board) (u f : E) :
    cross z u * copy z.p.D f = copy z.c.B f * cross z u := by
  change dot _ _ * dot _ _ = dot _ _ * dot _ _
  have h (a : Flat) : P751.Std.P a * P751.Std.P a = P751.Std.P a :=
    (P751.Std.fixed ..).mpr le_rfl
  rw [← dot_mul,← dot_mul,one_mul,mul_one,mul_assoc _ (P751.Std.P z.p.D),h,
    ← mul_assoc (P751.Std.P z.c.B),← mul_assoc,h]

theorem valid.mono {z : Board} {S T : Finset V} {u : E}
    (h : valid z T u) (sub : S ⊆ T) : valid z S u :=
  fun x hx => h x (Submodule.span_mono (show (S : Set V) ⊆ T from sub) hx)

/-- The cost measures the size of the finite set needed to transport one
vector. The same set must work for all linear extensions of a section. -/
def Guard (z : Board) (r : ℝ) (X Y : Flat) : Prop :=
  ∀ x ∈ X.val, ∃ S : Finset V, (S.card : ℝ) ≤ r ∧ (∀ y ∈ S, y ∈ z.p.D.val) ∧
    ∀ u, valid z S u → cross z u x ∈ Y.val

theorem Guard.enlarge {z : Board} {r s : ℝ} {X Y : Flat} (h : Guard z r X Y)
    (k : r ≤ s) : Guard z s X Y := by
  intro x hx
  obtain ⟨S,a,b,c⟩ := h x hx
  exact ⟨S,a.trans k,b,c⟩

theorem guard_zero (z : Board) : Guard z 0 P751.Std.zero P751.Std.zero := by
  intro x hx
  have e : x = 0 := hx
  exact ⟨∅,by simp,by simp,fun u _ => by rw [e,map_zero]; exact Submodule.zero_mem _⟩

theorem guard_input (z : Board) (i : ℕ) :
    Guard z 1 (frame (startD z i)) (frame (startB z i)) := by
  rintro _ ⟨x,hx,rfl⟩
  have hd := mark_le z.p i hx
  refine ⟨{x},by simp,by simpa using hd,?_⟩
  intro u h
  have hs : x ∈ Submodule.span ℚ (({x} : Finset V) : Set V) :=
    Submodule.subset_span (by simp)
  rw [cross_slot h hd hs,frame_mem]
  exact (h x hs).2.2 i hx

theorem guard_full (z : Board) : Guard z 1 (frame z.p.D) (frame z.c.B) := by
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨{x},by simp,by simpa using hx,?_⟩
  intro u h
  have hs : x ∈ Submodule.span ℚ (({x} : Finset V) : Set V) :=
    Submodule.subset_span (by simp)
  rw [cross_slot h hx hs,frame_mem]
  exact (h x hs).1

end FiniteModel

end WriteObstruction

end

noncomputable section

open P751 Module Filter
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open W1 (Scale)
open W2 W2.HX W2.ScaleExt
open scoped Classical

namespace WriteObstruction

namespace FiniteModel
open TensorProduct
open P751.Std (Flat)

variable {z : Board} {r : ℝ} {X Y : Flat}

theorem Guard.image (h : Guard z r X Y) (f : E) :
    Guard z r (P751.Std.im X (copy z.p.D f)) (P751.Std.im Y (copy z.c.B f)) := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨S,a,b,c⟩ := h x hx
  refine ⟨S,a,b,fun u hu => ⟨_,c u hu,?_⟩⟩
  rw [← mul_apply_eq_comp,← commute,mul_apply_eq_comp]

theorem Guard.cut (h : Guard z r X Y) (f : E) :
    Guard z r (P751.Std.cut X (copy z.p.D f)) (P751.Std.cut Y (copy z.c.B f)) := by
  rintro x ⟨hx,h0⟩
  obtain ⟨S,a,b,c⟩ := h x hx
  refine ⟨S,a,b,fun u hu => ⟨c u hu,?_⟩⟩
  change copy z.c.B f (cross z u x) = 0
  rw [← mul_apply_eq_comp,← commute,mul_apply_eq_comp,show copy z.p.D f x = 0 from h0,map_zero]

theorem Guard.join {s : ℝ} {U W : Flat} (h : Guard z r X Y) (k : Guard z s U W) :
    Guard z (r+s) (P751.Std.join X U) (P751.Std.join Y W) := by
  intro x hx
  obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp (show x ∈ X.val ⊔ U.val from hx)
  obtain ⟨S,a,b,c⟩ := h _ hv
  obtain ⟨T,g,e,f⟩ := k _ hw
  refine ⟨S ∪ T,?_,?_,?_⟩
  · exact (Nat.cast_le.mpr (Finset.card_union_le S T)).trans
      (by rw [Nat.cast_add]; exact add_le_add a g)
  · intro y hy
    exact (Finset.mem_union.mp hy).elim (b _) (e _)
  · intro u hu
    rw [map_add]
    exact Submodule.mem_sup.mpr ⟨_,c u (hu.mono Finset.subset_union_left),
      _,f u (hu.mono Finset.subset_union_right),rfl⟩

theorem Guard.inter {s : ℝ} {U W : Flat} (h : Guard z r X Y) (k : Guard z s U W) :
    Guard z (r+s)
      (trimFlat X (X.val ⊓ U.val) inf_le_left)
      (trimFlat Y (Y.val ⊓ W.val) inf_le_left) := by
  rintro x ⟨hx,hy⟩
  obtain ⟨S,a,b,c⟩ := h _ hx
  obtain ⟨T,g,e,f⟩ := k _ hy
  refine ⟨S ∪ T,?_,?_,?_⟩
  · exact (Nat.cast_le.mpr (Finset.card_union_le S T)).trans
      (by rw [Nat.cast_add]; exact add_le_add a g)
  · intro y hy'
    exact (Finset.mem_union.mp hy').elim (b _) (e _)
  · exact fun u hu => ⟨c u (hu.mono Finset.subset_union_left),
      f u (hu.mono Finset.subset_union_right)⟩

/-- One component of a compressed direct sum. Both the injection and
the evaluation act only on the first tensor factor. -/
def entry (b : Flat) (d e : E) (u : Flat) : E :=
  copy b e * P751.Std.P u * copy b d

variable {ι : Type} [Fintype ι]

def block (b : Flat) (d e : ι → E) (u : ι → Flat) : E :=
  ∑ i, entry b (d i) (e i) (u i)

theorem range_block (b : Flat) (d e : ι → E) (u : ι → Flat) :
    (part (block b d e u)).val = LinearMap.range (block b d e u) := by
  have hf (i : ι) : P751.Std.fin (entry b (d i) (e i) (u i)) :=
    (P751.Std.rk_r _ _ (P751.Std.rk_l _ _
      (show P751.Std.fin (P751.Std.P (u i)) by
        unfold P751.Std.fin; rw [P751.Std.rp]; infer_instance)).1).1
  have h : P751.Std.fin (block b d e u) := (rank_sum _ hf Finset.univ).1
  rw [part,dite_eq_left h]
  rfl

theorem member_block (b : Flat) (d e : ι → E) (u : ι → Flat)
    (eq : ∀ i j, d i * e j = if i = j then 1 else 0)
    (inside : ∀ i x, x ∈ (u i).val → copy b 1 x = x) (i : ι) {x : V} (hx : x ∈ (u i).val) :
    copy b (e i) x ∈ (part (block b d e u)).val := by
  rw [range_block]
  refine ⟨copy b (e i) x,?_⟩
  rw [block,LinearMap.sum_apply,Finset.sum_eq_single i]
  · rw [entry,mul_apply_eq_comp,← mul_apply_eq_comp (copy b (d i)),← copy_mul,eq,ite_eq_left rfl,
      inside i _ hx,mul_apply_eq_comp,P751.Std.pf _ hx]
  · intro j _ hj
    rw [entry,mul_apply_eq_comp,← mul_apply_eq_comp (copy b (d j)),← copy_mul,eq,ite_eq_right hj,
      map_zero,LinearMap.zero_apply,map_zero]
  · simp

end FiniteModel

end WriteObstruction

end

noncomputable section

open P751 Module Filter
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open W1 (Scale)
open W2 W2.HX W2.ScaleExt
open scoped Classical

namespace WriteObstruction

namespace FiniteModel
open TensorProduct
open P751.Std (Flat)

variable {ι : Type} [Fintype ι]

theorem guard_block (z : Board) (r : ℝ) (d e : ι → E) (X Y : ι → Flat)
    (eq : ∀ i j, d i * e j = if i = j then 1 else 0)
    (inside : ∀ i x, x ∈ (Y i).val → copy z.c.B 1 x = x)
    (h : ∀ i, Guard z r (X i) (Y i)) :
    Guard z (Fintype.card ι * r) (part (block z.p.D d e X)) (part (block z.c.B d e Y)) := by
  intro x hx
  rw [range_block] at hx
  obtain ⟨a,rfl⟩ := hx
  let v (i : ι) := P751.Std.P (X i) (copy z.p.D (d i) a)
  have exp : block z.p.D d e X a = ∑ i, copy z.p.D (e i) (v i) := by
    rw [block,LinearMap.sum_apply]
    rfl
  choose S c mem lifts using fun i => h i (v i) (P751.Std.pm _ _)
  refine ⟨Finset.univ.biUnion S,?_,?_,?_⟩
  · have le : ∑ i, ((S i).card : ℝ) ≤ ∑ _i : ι, r :=
      Finset.sum_le_sum fun i _ => c i
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.cast_sum] at le
    exact (Nat.cast_le.mpr Finset.card_biUnion_le).trans le
  · intro y hy
    obtain ⟨i,_,hy⟩ := Finset.mem_biUnion.mp hy
    exact mem _ _ hy
  · intro u hu
    rw [exp,map_sum]
    apply Submodule.sum_mem
    intro i _
    have hu' := hu.mono (S := S i) (fun _ he => Finset.mem_biUnion.mpr
      ⟨i,Finset.mem_univ _,he⟩)
    rw [← mul_apply_eq_comp,commute,mul_apply_eq_comp]
    exact member_block _ d e Y eq inside i (lifts i u hu')

end FiniteModel

end WriteObstruction

end

noncomputable section

open P751 Module Filter
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open W1 (Scale)
open W2 W2.HX W2.ScaleExt
open scoped Classical

namespace WriteObstruction

namespace FiniteModel
open TensorProduct
open P751.Std (Flat)

/-- A small support cannot distinguish the two output cuts: a section
over its span would give a forbidden lift of the marked vector. -/
theorem guard_deficit {z : Board} {r : ℝ} {X Y : Flat}
    (h : Guard z r X Y) (hx : slot z.p.v ∈ X.val)
    (hy : ∀ u, slot u ∈ Y.val → u ∈ stepCut z.c.B.val z.c.Y z.p.t z.p.k) :
    P751.Std.dim z.p.D ≤ r + 1 := by
  obtain ⟨S,small,sub,trans⟩ := h _ hx
  let T := insert z.p.v S
  let U := Submodule.span ℚ (T : Set V)
  have hT : U ≤ z.p.D.val := by
    apply Submodule.span_le.mpr
    intro x hx
    rcases Finset.mem_insert.mp (show x ∈ T from hx) with rfl|hm
    · exact z.p.hv
    · exact sub _ hm
  have rank : finrank ℚ U ≤ S.card + 1 :=
    (finrank_span_finset_le_card (R := ℚ) T).trans (Finset.card_insert_le ..)
  by_contra! gt
  have lt : finrank ℚ U < finrank ℚ z.p.D.val := by
    have g : ((S.card : ℝ) + 1) < (finrank ℚ z.p.D.val : ℝ) :=
      (add_le_add_left small _).trans_lt gt
    exact rank.trans_lt (by exact_mod_cast g)
  obtain ⟨u,hu⟩ := z.c.lift U hT lt
  have m : z.p.v ∈ U := Submodule.subset_span (by exact Finset.mem_insert_self ..)
  have e := hu z.p.v m
  have old : valid z S u := valid.mono (z := z) (T := T) hu (Finset.subset_insert ..)
  have t := trans u old
  rw [cross_slot (S := T) (z := z) hu z.p.hv m] at t
  refine z.c.gap _ (hy _ t) (e.2.2 _ ?_) e.2.1
  rw [Pattern.mark,ite_eq_right (lt_irrefl _)]
  exact Submodule.subset_span (Set.mem_singleton _)

end FiniteModel

end WriteObstruction

end
