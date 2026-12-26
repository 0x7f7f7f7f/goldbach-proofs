import Mathlib
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Transverse
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.WebGeometry
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Windows2

/- Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
HW denotes OAI/NumberTheory/HeckeWeil. The other modules are under
OAI/NumberTheory/BSD/RADCOM. Operations use the verified BSD signatures. -/

open Conjectures.Bsd.SeedC03

/- HW.G.Replicate -/
noncomputable section FromHWGReplicate

section

noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G

variable {F : Frame}

namespace Recode

abbrev nil (F : Frame) : Recode F F where
  obj _ := F.unit
  map _ := F.id _
  zip _ _ := F.unitor _
  start := F.id _
  map_id _ := rfl
  map_seq _ _ := by simp
  zip_par _ _ := by simp
  zip_swap _ _ := F.faithful fun _ _ => Subsingleton.elim ..
  zip_assoc _ _ _ := F.faithful fun _ _ => Subsingleton.elim ..
  zip_unitor _ := F.faithful fun _ _ => Subsingleton.elim ..

abbrev cons (r : Recode F F) : Recode F F where
  obj A := (Frame.box _ A (r A))
  map g := (Frame.par _ g (r.map g))
  zip A B := (Frame.seq _ (F.shuffle _ _ _ _) (Frame.par _ (F.id ((Frame.box _ A B))) (r.zip A B)))
  start := (Frame.seq _ (Frame.inv _ (F.unitor F.unit)) (Frame.par _ (F.id _) r.start))
  map_id _ := by rw [map_id, Frame.par_id]
  map_seq _ _ := by rw [map_seq, Frame.par_seq]
  zip_par _ _ := by (apply Frame.faithful <;> simp [Frame.forall_pack, Frame.forall_dot, Recode.forall_zip, Recode.forall_start, Recode.map_par, Recode.map_assoc, Recode.map_unitor, Recode.map_swap, Recode.map_seq, Recode.map_id, Recode.map_inv])
  zip_swap _ _ := by (apply Frame.faithful <;> simp [Frame.forall_pack, Frame.forall_dot, Recode.forall_zip, Recode.forall_start, Recode.map_par, Recode.map_assoc, Recode.map_unitor, Recode.map_swap, Recode.map_seq, Recode.map_id, Recode.map_inv])
  zip_assoc _ _ _ := by (apply Frame.faithful <;> simp [Frame.forall_pack, Frame.forall_dot, Recode.forall_zip, Recode.forall_start, Recode.map_par, Recode.map_assoc, Recode.map_unitor, Recode.map_swap, Recode.map_seq, Recode.map_id, Recode.map_inv])
  zip_unitor _ := by (apply Frame.faithful <;> simp [Frame.forall_pack, Frame.forall_dot, Recode.forall_zip, Recode.forall_start, Recode.map_par, Recode.map_assoc, Recode.map_unitor, Recode.map_swap, Recode.map_seq, Recode.map_id, Recode.map_inv])

end Recode

namespace Replica

abbrev Fixed (f : F → F) := {r : Recode F F // r.obj = f}

abbrev rebuild (r : Recode F F) {f : F → F} (e : r.obj = f) : Recode F F where
  obj := f
  map g := e ▸ r.map g
  zip A B := e ▸ r.zip A B
  start := e ▸ r.start
  map_id _ := by subst f; exact r.map_id _
  map_seq _ _ := by subst f; exact r.map_seq ..
  zip_par _ _ := by subst f; exact r.zip_par ..
  zip_swap _ _ := by subst f; exact r.zip_swap ..
  zip_assoc _ _ _ := by subst f; exact r.zip_assoc ..
  zip_unitor _ := by subst f; exact r.zip_unitor ..

abbrev get {f : F → F} (r : Fixed f) := rebuild r.val r.property

abbrev go (F : Frame) : (n : ℕ) → Fixed (fun A : F => powReg A n) :=
  Nat.rec ⟨.nil F, rfl⟩ fun _ r => ⟨(get r).cons, rfl⟩

end Replica

abbrev powRecode (F : Frame) (n : ℕ) : Recode F F :=
  Replica.get (Replica.go F n)

lemma powRecode_obj (A : F) (n : ℕ) : powRecode F n A = powReg A n := rfl
lemma powRecode_zero : powRecode F 0 = .nil F := rfl
lemma powRecode_succ (n : ℕ) : powRecode F (n + 1) = (powRecode F n).cons := rfl

variable {W : Web F} {A B : F}

lemma powRecode_map_succ (n : ℕ) (g : (Frame.Gate _ A B)) :
    (powRecode F (n + 1)).map g = (Frame.par _ g ((powRecode F n).map g)) := rfl

lemma powRecode_zip_succ (n : ℕ) (A B : F) :
    (powRecode F (n + 1)).zip A B =
      (Frame.seq _ (F.shuffle _ _ _ _) (Frame.par _ (F.id _) ((powRecode F n).zip A B))) := rfl

lemma powPt_act (g : (Frame.Gate _ A B)) (x : W A) (n : ℕ) :
    powPt ((Web.act _ g x)) n = (Web.act _ ((powRecode F n).map g) (powPt x n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [powPt_succ, ih, powRecode_map_succ, powPt_succ]
    exact (W.act_par ..).symm

lemma powPt_ten (x : W A) (y : W B) (n : ℕ) :
    powPt ((Web.ten _ x y)) n =
      (Web.act _ ((powRecode F n).zip A B) (((Web.ten _ (powPt x n) (powPt y n))))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [powPt_succ, ih, powRecode_zip_succ, powPt_succ, powPt_succ,
      Web.act_seq, Web.act_shuffle, Web.act_par, Web.act_id]

end Conjectures.Bsd.SeedC03.HeckeWeil.G

end
end
end FromHWGReplicate

/- HW.G.TraBlocks -/
noncomputable section FromHWGTraBlocks

section
noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G

open Conjectures.Bsd.SeedC03.HeckeWeil.AR Tra Filter

variable {F : Frame} [Copies F] {A : F} {W : Web F} [Lat W] [Blocks W]

lemma stack_flow (I : Slots)
    {d : I → Tits (W A)} {e : Tits (W ((Frame.box _ (F.copy I) A)))}
    (h : ∀ t, stack I (fun i => d i t) = e t) (x : I → W A) (s : ℝ) :
    stack I (fun i => flow (d i) (x i) s) = flow e (stack I x) s :=
  tail_id (tendsto_stack I fun _ => tendsto_flow ..) (tendsto_flow ..)
    fun _ => by rw [stack_chord, h]

namespace Horizon
open scoped Topology BigOperators

class CopyZero (H : Horizon W) : Prop where
  zero (I : Slots) (t : ℝ) : H.D (F.copy I) t = 0

variable (H : Horizon W) [CopyZero H]

omit [Blocks W] in
lemma D_copy (I : Slots) (t : ℝ) : H.D (F.copy I) t = 0 :=
  CopyZero.zero I t

lemma D_stack (I : Slots) (A : F) (t : ℝ) :
    stack I (fun _ => H.D A t) = H.D ((Frame.box _ (F.copy I) A)) t := by
  rw [Blocks.stack_const, ← D_ten, D_copy]

lemma D_mix (I : Slots) (A : F) (g : I.GLQ) (t : ℝ) :
    mix I g (H.D ((Frame.box _ (F.copy I) A)) t) = H.D ((Frame.box _ (F.copy I) A)) t := by
  rw [← D_stack, Blocks.mix_const]

instance : BlockData H.web where
  stack I _ a := point _ (fun t => stack I (fun j => (a j).rep t))
  mix I _ g a := point _ (fun t => mix I g (a.rep t))

lemma good_stack (I : Slots)
    {x : ℝ → I → W A} (hx : ∀ j, Good (H.D A) (fun t => x t j)) :
    Good (H.D _) (fun t => stack I (x t)) := by
  intro ε h
  filter_upwards [eventually_all.mpr fun j => hx j _ (half_pos h)] with s hs t ht
  rw [← stack_flow I (H.D_stack I A)]
  exact (dist_stack_le I fun j => (hs j t ht).le).trans_lt (half_lt_self h)

lemma lim_stack (I : Slots) {a : I → H.web A} {x : ℝ → I → W A}
    (hx : ∀ j, Lim (fun t => x t j) (a j)) :
    Lim (fun t => stack I (x t)) (stack I a) := by
  refine (H.good_stack I fun j => (a j).lim_rep.good).lim_point.congr_dist ?_
  simp_rw [dist_stack_eq]
  simpa using (tendsto_avg fun j => ((a j).lim_rep.dist_zero (hx j)).pow 2).sqrt

lemma lim_gmix (I : Slots) (g : I.GLQ)
    {a : H.web ((Frame.box _ (F.copy I) A))} {x : ℝ → W ((Frame.box _ (F.copy I) A))} (hx : Lim x a) :
    Lim (fun t => mix I g (x t)) (mix I g a) :=
  tlim (isometry_mix I g) (H.D_mix I A g) hx

end Conjectures.Bsd.SeedC03.HeckeWeil.G.Horizon
alias Conjectures.Bsd.SeedC03.HeckeWeil.AR.Tra.Lim.gmix := Conjectures.Bsd.SeedC03.HeckeWeil.G.Horizon.lim_gmix
namespace Conjectures.Bsd.SeedC03.HeckeWeil.G.Horizon
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Tra Filter
open scoped Topology BigOperators
variable {F : Frame} [Copies F] {A : F} {W : Web F} [Lat W] [Blocks W]
variable (H : Horizon W) [CopyZero H]

lemma st (I : Slots) (a : I → H.web A) :
    Lim (fun i => stack I (fun j => (a j).rep i)) (stack I a) :=
  lim_stack H I (fun j => (a j).lim_rep)

section
variable {x y : ℝ → W A} {a b : H.web A}

private lemma lo (hx : Lim x a) (hy : Lim y b) (I : Slots) (j : I) :
    Lim (fun i => stack I (I.only j (x i) (y i))) (stack I (I.only j a b)) := by
  apply lim_stack
  intro k
  unfold Slots.only
  by_cases h : k = j
  · simpa [h] using hx
  · simpa [h] using hy

private lemma lp (hx : Lim x a) (hy : Lim y b) :
    Lim (fun i => (pairStack (x i) (y i))) ((pairStack a b)) := by
  apply lim_stack
  intro k
  cases k
  · exact hx
  · exact hy

private lemma ls (hx : Lim x a) (hy : Lim y b) :
    Lim (fun i => shear (x i) (y i)) (shear a b) :=
  (lp H hx hy).gmix H _ _
end

lemma elim_web (a b u v : H.web A)
    (h₁ : u ≤ a) (h₂ : u ≤ b) (h₃ : a ≤ v) (h₄ : b ≤ v) :
    shear a b ⊓ ((pairStack v u)) = ((pairStack (a ⊓ b) u)) ∧
    shear a b ⊔ ((pairStack v u)) = ((pairStack v (a ⊔ b))) := by
  let x := fun i => u.rep i ⊓ (a.rep i ⊓ b.rep i)
  let y := fun i => v.rep i ⊔ (a.rep i ⊔ b.rep i)
  have hx : Lim x u := by
    have e := u.lim_rep.inf (a.lim_rep.inf b.lim_rep)
    exact (inf_eq_left.mpr (le_inf h₁ h₂)) ▸ e
  have hy : Lim y v := by
    have e := v.lim_rep.sup (a.lim_rep.sup b.lim_rep)
    exact (sup_eq_left.mpr (sup_le h₃ h₄)) ▸ e
  have h := fun i => Blocks.shear_elim (a.rep i) (b.rep i) (x i) (y i)
    (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right)
    (le_sup_left.trans le_sup_right) (le_sup_right.trans le_sup_right)
  constructor
  · exact ((ls H a.lim_rep b.lim_rep).inf (lp H hy hx)).eq
      (lp H (a.lim_rep.inf b.lim_rep) hx) fun i => (h i).1
  · exact ((ls H a.lim_rep b.lim_rep).sup (lp H hy hx)).eq
      (lp H hy (a.lim_rep.sup b.lim_rep)) fun i => (h i).2

instance : Blocks (H.web) where
  stack_inf I _ a b := (lim_stack H I fun j => (a j).lim_rep.inf (b j).lim_rep).eq
    ((st H I a).inf (st H I b)) fun _ => Blocks.stack_inf ..
  stack_sup I _ a b := (lim_stack H I fun j => (a j).lim_rep.sup (b j).lim_rep).eq
    ((st H I a).sup (st H I b)) fun _ => Blocks.stack_sup ..
  stack_shift I _ a s := (lim_stack H I fun j => (a j).lim_rep.shift s).eq
    ((st H I a).shift s) fun _ => Blocks.stack_shift ..
  dist_stack I _ a b := by
    rw [← Fintype.expect_eq_sum_div_card]
    refine tail_id (((st H I a).dist (st H I b)).pow 2)
      (tendsto_avg (fun j => ((a j).lim_rep.dist (b j).lim_rep).pow 2)) ?_
    exact fun _ => dist_sq_stack ..
  stack_const I _ a := (lim_stack H I fun _ => a.lim_rep).eq
    (lim_zero.gten H a.lim_rep) fun _ => by rw [D_copy, Blocks.stack_const]
  stack_ten I _ _ a b := by
    exact (((st H I a).gten H b.lim_rep).gact H _).eq
      (lim_stack H I fun j => (a j).lim_rep.gten H b.lim_rep) fun _ => Blocks.stack_ten ..
  ctrl_stack I _ _ g a := ((st H I a).gact H _).eq
    (lim_stack H I fun j => (a j).lim_rep.gact H (g j)) fun _ => Blocks.ctrl_stack ..
  perm_stack I J _ e a := by
    exact ((st H I a).gact H _).eq
      (lim_stack H J fun j => (a (e.symm j)).lim_rep) fun _ => Blocks.perm_stack ..
  fuse_stack I J _ a := by
    exact ((lim_stack H I fun j => st H J (a j)).gact H _).eq
      (lim_stack H (I.prod J) fun jk => (a jk.1 jk.2).lim_rep) fun _ => Blocks.fuse_stack ..
  mix_id I _ a := (a.lim_rep.gmix H I _).eq a.lim_rep fun _ => Blocks.mix_id ..
  mix_trans I _ g h a := (a.lim_rep.gmix H I _).eq
    ((a.lim_rep.gmix H I g).gmix H I h) fun _ => Blocks.mix_trans ..
  mix_inf I _ g a b := ((a.lim_rep.inf b.lim_rep).gmix H I g).eq
    ((a.lim_rep.gmix H I g).inf (b.lim_rep.gmix H I g)) fun _ => Blocks.mix_inf ..
  mix_shift I _ g a s := ((a.lim_rep.shift s).gmix H I g).eq
    ((a.lim_rep.gmix H I g).shift s) fun _ => Blocks.mix_shift ..
  dist_mix I _ g a b := tail_id
    ((a.lim_rep.gmix H I g).dist (b.lim_rep.gmix H I g))
    (a.lim_rep.dist b.lim_rep) fun _ => Blocks.dist_mix ..
  mix_act I _ _ g e a := ((a.lim_rep.gact H _).gmix H I g).eq
    ((a.lim_rep.gmix H I g).gact H _) fun _ => Blocks.mix_act ..
  mix_ten I _ _ g a b := by
    exact (((a.lim_rep.gten H b.lim_rep).gact H _).gmix H I g).eq
      (((a.lim_rep.gmix H I g).gten H b.lim_rep).gact H _) fun _ => Blocks.mix_ten ..
  mix_const I _ g a := ((st H I fun _ => a).gmix H I g).eq
    (st H I fun _ => a) fun _ => Blocks.mix_const ..
  mix_only I _ g j k hg a b h := by
    have hb := b.lim_rep.inf a.lim_rep
    rw [inf_eq_left.mpr h] at hb
    exact ((lo H a.lim_rep hb I j).gmix H I g).eq (lo H a.lim_rep hb I k) fun _ =>
      Blocks.mix_only I g j k hg _ _ inf_le_right
  shear_elim := elim_web H

lemma project_stack (I : Slots) (x : I → W A) :
    H.project (stack I x) = stack I (fun i => H.project (x i)) :=
  ((H.lim_stack I (fun i => H.glim (x i))).eq (H.glim _)
    (stack_flow I (H.D_stack I A) _)).symm

lemma glide_stack (I : Slots) (a : I → H.web A) (s : ℝ) :
    H.glide (stack I a) s = stack I (fun i => H.glide (a i) s) :=
  ((H.st I a).slide s).unique (H.lim_stack I fun i => (a i).lim_rep.slide s)

lemma project_mix (I : Slots) (g : I.GLQ) (x : W ((Frame.box _ (F.copy I) A))) :
    H.project (mix I g x) = mix I g (H.project x) :=
  (((H.glim x).gmix H I g).eq (H.glim _) (gflow (isometry_mix I g) (H.D_mix I A g) x)).symm

lemma glide_mix (I : Slots) (g : I.GLQ) (a : H.web ((Frame.box _ (F.copy I) A))) (s : ℝ) :
    H.glide (mix I g a) s = mix I g (H.glide a s) :=
  ((a.lim_rep.gmix H I g).slide s).unique ((a.lim_rep.slide s).gmix H I g)

end Conjectures.Bsd.SeedC03.HeckeWeil.G.Horizon

end
end
end FromHWGTraBlocks
