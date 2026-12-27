import Conjectures.Cuts.Refute9e8c2ffb8ea7d326dff20041.Tables
import Conjectures.Cuts.Refute9e8c2ffb8ea7d326dff20041.Lengths

/- The lattice operations and their exact support costs at each coordinate. -/

noncomputable section

open P751 Module Filter
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open W1 (Scale)
open W2 W2.HX W2.ScaleExt
open GermKit
open scoped Classical

namespace WriteObstruction

namespace MergeProof

/-- Split the projection onto the sum by taking a section of the addition map
on its range. Both components depend linearly on the input. -/
theorem splitStd (u v : P751.Std.Flat) :
    ∃ f g : E, P751.Std.P (P751.Std.join u v) = P751.Std.P u * f + P751.Std.P v * g := by
  let T := (P751.Std.P u).coprod (P751.Std.P v)
  let p := P751.Std.P (P751.Std.join u v)
  have hp (x : V) : p x ∈ LinearMap.range T := by
    have hx : p x ∈ u.val ⊔ v.val := P751.Std.pm (P751.Std.join u v) x
    obtain ⟨y, hy, z, hz, he⟩ := Submodule.mem_sup.mp hx
    refine ⟨(y, z), ?_⟩
    change P751.Std.P u y + P751.Std.P v z = p x
    rw [P751.Std.pf u hy, P751.Std.pf v hz, he]
  obtain ⟨r, hr⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  let q := p.codRestrict (LinearMap.range T) hp
  let w := r.comp q
  refine ⟨(LinearMap.fst ℚ V V).comp w, (LinearMap.snd ℚ V V).comp w, ?_⟩
  apply LinearMap.ext
  intro x
  exact congrArg Subtype.val (DFunLike.congr_fun hr (q x)).symm

theorem splitJoin (u v : Z) :
    ∃ f g : M, P (joinZ u v) = P u * f + P v * g := by
  obtain ⟨j, a, b, rfl, rfl⟩ := hy_pair_germ u v
  choose f g h using fun n => splitStd (a n) (b n)
  refine ⟨germ j f, germ j g, ?_⟩
  simp only [P, joinZ, hyMap₂_germ, hyMap_germ, gmul, gadd, germ_eq]
  exact Eventually.of_forall h

theorem contains (u v : Z) :
    P (joinZ u v) * P u = P u ∧ P (joinZ u v) * P v = P v := by
  obtain ⟨j, a, b, rfl, rfl⟩ := hy_pair_germ u v
  simp only [P, joinZ, hyMap₂_germ, hyMap_germ, gmul, germ_eq]
  exact ⟨Eventually.of_forall fun _ => (P751.Std.fixed ..).mpr le_sup_left,
    Eventually.of_forall fun _ => (P751.Std.fixed ..).mpr le_sup_right⟩

theorem meetCut (u v : Z) : meetZ u v = P751.cut u (1 - P v) := by
  obtain ⟨j, a, b, rfl, rfl⟩ := hy_pair_germ u v
  rw [show (1 : M) = germ j (fun _ => 1) from (germ_const j _).symm]
  simp only [P, meetZ, P751.cut, hyMap_germ, gsub, hyMap₂_germ, germ_eq]
  refine Eventually.of_forall fun n => Subtype.ext ?_
  ext x
  change (x ∈ (a n).val ∧ x ∈ (b n).val) ↔
    (x ∈ (a n).val ∧ x - P751.Std.P (b n) x = 0)
  rw [sub_eq_zero]
  exact and_congr_right fun _ =>
    ⟨fun hx => (P751.Std.pf _ hx).symm, fun he => he.symm ▸ P751.Std.pm (b n) x⟩

end MergeProof

variable {H : Scale} {A : Wire H}

def merge (U V : Zone A) : Zone A :=
  ⟨joinZ U.z V.z, by
    obtain ⟨f, g, h⟩ := MergeProof.splitJoin U.z V.z
    rw [h, mul_add, ← mul_assoc, U.sub, ← mul_assoc, V.sub]⟩

def overlap (U V : Zone A) : Zone A :=
  ⟨meetZ U.z V.z, by
    rw [MergeProof.meetCut]
    exact P751.order _ _ _ (cut_le ..) U.sub⟩

theorem merge_repr (s : Obs H) (U V : Zone A) :
    P751.repr s (merge U V) = P751.repr s U ⊔ P751.repr s V := by
  apply le_antisymm
  · intro x hx
    have part (W : Zone A) (f : M) :
        ∃ y ∈ P751.repr s W, val y = obs s (P W.z * f) * val x := by
      let y := castPin s A (obs s (P W.z * f) * val x)
      have hy : val y = obs s (P W.z * f) * val x := by
        change obs s (P A.z) * (obs s (P W.z * f) * val x) = _
        rw [← mul_assoc, ← map_mul, ← mul_assoc, W.sub]
      refine ⟨y, ?_, hy⟩
      rw [P751.mem, hy, ← mul_assoc, ← map_mul, ← mul_assoc, idem]
    obtain ⟨f, g, h⟩ := MergeProof.splitJoin U.z V.z
    obtain ⟨y, hy, ey⟩ := part U f
    obtain ⟨z, hz, ez⟩ := part V g
    refine AddSubgroup.mem_sup.mpr ⟨y, hy, z, hz, pin_ext _ _ ?_⟩
    change val y + val z = val x
    change obs s (P (joinZ U.z V.z)) * val x = val x at hx
    rw [h, map_add, add_mul] at hx
    rwa [ey, ez]
  · obtain ⟨hu, hv⟩ := MergeProof.contains U.z V.z
    apply sup_le
    · rw [rep_le, ← map_mul]
      exact congrArg (obs s) hu
    · rw [rep_le, ← map_mul]
      exact congrArg (obs s) hv

theorem overlap_repr (s : Obs H) (U V : Zone A) :
    P751.repr s (overlap U V) = P751.repr s U ⊓ P751.repr s V := by
  apply SetLike.ext
  intro x
  change obs s (P (meetZ U.z V.z)) * val x = val x ↔
    obs s (P U.z) * val x = val x ∧ obs s (P V.z) * val x = val x
  rw [MergeProof.meetCut]
  constructor
  · intro hx
    constructor
    · rw [← hx, ← mul_assoc, ← map_mul, cut_le]
    · have hz : obs s (1 - P V.z) * val x = 0 := by
        rw [← hx, ← mul_assoc, ← map_mul, cut_zero, map_zero, zero_mul]
      rw [map_sub, map_one, sub_mul, one_mul, sub_eq_zero] at hz
      exact hz.symm
  · rintro ⟨hu, hv⟩
    have hc := congrArg (fun t => obs s t * val x) (cut_cover U.z (1 - P V.z))
    simp only [map_mul, map_sub, sub_mul, mul_assoc, one_mul, hu, hv,
      sub_self, mul_zero, sub_zero] at hc
    exact hc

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

open FiniteModel

def Guards (z : Hy Board) (r : Hy ℝ) (X Y : Z) :=
  hyPred₂ (fun a b => Guard a.1 a.2 b.1 b.2)
    (hyMap₂ Prod.mk z r) (hyMap₂ Prod.mk X Y)

namespace Guards

variable {z : Hy Board} {r s : Hy ℝ} {X Y U W : Z}

theorem enlarge (h : Guards z r X Y) (e : r ≤ s) : Guards z s X Y := by
  obtain ⟨j,a,b,c,d,f,rfl,rfl,rfl,rfl,rfl⟩ := rep5 z r X Y s
  simp only [Guards,hyMap₂_germ,hyPred₂_iff,gle] at h e ⊢
  exact (h.and e).mono fun _ h => h.1.enlarge h.2

theorem bottom (z : Hy Board) : Guards z 0 P751.zero P751.zero := by
  obtain ⟨j,a,rfl⟩ := hy_single_germ z
  change Guards _ (std 0) (std P751.Std.zero) (std P751.Std.zero)
  rw [← germ_const j 0,← germ_const j P751.Std.zero]
  simp only [Guards,hyMap₂_germ,hyPred₂_iff]
  exact Eventually.of_forall fun _ => guard_zero _

theorem complete (z : Hy Board) :
    Guards z 1 (hyMap frame (firstSpace z)) (hyMap frame (secondSpace z)) := by
  obtain ⟨j,a,rfl⟩ := hy_single_germ z
  change Guards _ (std 1) _ _
  rw [← germ_const j]
  simp only [Guards,firstSpace,secondSpace,hyMap₂_germ,hyMap_germ,hyPred₂_iff]
  exact Eventually.of_forall fun _ => guard_full _

theorem image (h : Guards z r X Y) (f : M) :
    Guards z r (im X (amp (firstSpace z) f)) (im Y (amp (secondSpace z) f)) := by
  obtain ⟨j,a,b,c,d,g,rfl,rfl,rfl,rfl,rfl⟩ := rep5 z r X Y f
  simp only [Guards,im,amp,firstSpace,secondSpace,hyMap_germ,hyMap₂_germ,hyPred₂_iff] at h ⊢
  exact h.mono fun k hk => hk.image (g k)

theorem kernel (h : Guards z r X Y) (f : M) :
    Guards z r (cut X (amp (firstSpace z) f)) (cut Y (amp (secondSpace z) f)) := by
  obtain ⟨j,a,b,c,d,g,rfl,rfl,rfl,rfl,rfl⟩ := rep5 z r X Y f
  simp only [Guards,cut,amp,firstSpace,secondSpace,hyMap_germ,hyMap₂_germ,hyPred₂_iff] at h ⊢
  exact h.mono fun k hk => hk.cut (g k)

theorem join (h : Guards z r X Y) (k : Guards z s U W) :
    Guards z (r+s) (joinZ X U) (joinZ Y W) := by
  obtain ⟨j,a,b,c,d,g,t,u,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := rep7 z r X Y s U W
  simp only [Guards,joinZ,gadd,hyMap₂_germ,hyPred₂_iff] at h k ⊢
  exact (h.and k).mono fun _ p => p.1.join p.2

theorem inter (h : Guards z r X Y) (k : Guards z s U W) :
    Guards z (r+s) (meetZ X U) (meetZ Y W) := by
  obtain ⟨j,a,b,c,d,g,t,u,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := rep7 z r X Y s U W
  simp only [Guards,meetZ,gadd,hyMap₂_germ,hyPred₂_iff] at h k ⊢
  exact (h.and k).mono fun _ p => p.1.inter p.2

end Guards

end WriteObstruction

end
