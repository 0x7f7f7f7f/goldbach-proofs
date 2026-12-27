import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve


/-!
Copyright (c) 2025 OpenAI and 2026 Contributors.
SPDX-License-Identifier: Apache-2.0

The global station interface is the Goldbach p751 port of openai/math at
25d68c071b4859f800ddbe07a3d51f37830104d2, OAI/NumberTheory/BSD
EllipticRank/XTR and ShaFiniteness/Initial/Premiere. The NSA projection,
payload and residue lemmas are imported from that reserve. The internal
finite-rank construction and its compatibility proofs are supplied below.

Take moderate internal finite-dimensional subspaces of a countable free
rational vector space. At each observation take endomorphisms modulo the
two-sided ideal of finite maps of negligible rank. Zones act by projections.
Every guarded family has a joint internal table on the total index space.
This permits indexed direct sums, and the maximal-rank estimate prevents
negligible coordinate errors from accumulating at a small arity.
-/


/- SPDX-License-Identifier: Apache-2.0
   Candidate arithmetic station for the global HX interface in Goldbach p751,
   adapted from OpenAI math commit 25d68c071b4859f800ddbe07a3d51f37830104d2.
   The finite rank model and lifting arguments below are new. -/
noncomputable section
namespace P751
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
  Conjectures.Bsd.ShaAvArenaV2.ShelfModel Filter Module
open scoped Classical

abbrev V := ℕ →₀ ℚ
abbrev E := Module.End ℚ V
abbrev L := Submodule ℚ V

namespace Std
def Flat := {u : L // Module.Finite ℚ u}
instance (u : Flat) : Module.Finite ℚ u.val := u.property

def P (u : Flat) : E := u.val.projection _ u.val.exists_isCompl.choose_spec

theorem pm (u : Flat) (x : V) : P u x ∈ u.val :=
  Submodule.projection_apply_mem _ _

theorem pf (u : Flat) {x : V} (h : x ∈ u.val) : P u x = x :=
  Submodule.projection_apply_of_mem_left _ h

theorem rp (u : Flat) : LinearMap.range (P u) = u.val :=
  Submodule.range_projection _

theorem pfix (u : Flat) (f : E) : P u * f = f ↔ LinearMap.range f ≤ u.val := by
  constructor
  · rintro e _ ⟨x,rfl⟩
    rw [← e]
    exact pm u _
  · intro h
    exact LinearMap.ext fun x => pf u (h ⟨x,rfl⟩)

theorem fixed (u v : Flat) : P v * P u = P u ↔ u.val ≤ v.val := by
  rw [pfix,rp]

def zero : Flat := ⟨⊥,inferInstance⟩
def im (u : Flat) (f : E) : Flat := ⟨Submodule.map f u.val,inferInstance⟩
def cut (u : Flat) (f : E) : Flat :=
  ⟨u.val ⊓ LinearMap.ker f,Submodule.finiteDimensional_of_le inf_le_left⟩
def dim (u : Flat) : ℝ := finrank ℚ u.val
def rk (f : E) : ℝ := finrank ℚ (LinearMap.range f)
def fin (f : E) := Module.Finite ℚ (LinearMap.range f)
def join (u v : Flat) : Flat := ⟨u.val ⊔ v.val,inferInstance⟩

theorem rp0 : P zero = 0 := LinearMap.range_eq_bot.mp (rp _)
theorem p_inj : Function.Injective P := by
  intro u v e
  apply Subtype.ext
  rw [← rp u,← rp v,e]

theorem rkP (u : Flat) : rk (P u) = dim u := by rw [rk,rp]; rfl

theorem im_range (u : Flat) (f : E) : LinearMap.range (f * P u) = (im u f).val := by
  change LinearMap.range (f.comp (P u)) = _
  rw [LinearMap.range_comp,rp]
  rfl

theorem rkIm (u : Flat) (f : E) : rk (f * P u) = dim (im u f) := by
  rw [rk,im_range]; rfl

theorem dmono (u v : Flat) (h : P v * P u = P u) : dim u ≤ dim v := by
  unfold dim
  exact_mod_cast Submodule.finrank_mono ((fixed u v).mp h)

theorem rank (u : Flat) (f : E) : dim (cut u f) + dim (im u f) = dim u := by
  let g := f.domRestrict u.val
  have hk : (LinearMap.ker g).map u.val.subtype = (cut u f).val := by
    ext x
    exact ⟨by rintro ⟨y,hy,rfl⟩; exact ⟨y.property,hy⟩,
      fun h => ⟨⟨x,h.1⟩,h.2,rfl⟩⟩
  have hk' := (Submodule.equivMapOfInjective u.val.subtype u.val.subtype_injective
    (LinearMap.ker g)).finrank_eq
  rw [hk] at hk'
  have hi : LinearMap.range g = (im u f).val := LinearMap.range_domRestrict _ _
  have h := LinearMap.finrank_range_add_finrank_ker g
  rw [hi,hk',add_comm] at h
  unfold dim
  exact_mod_cast h

theorem residual (u v : Flat) (h : P v * P u = P u) :
    rk ((1-P u) * P v) = dim v - dim u := by
  have eq : cut v (1-P u) = u := by
    apply Subtype.ext
    ext x
    change (x ∈ v.val ∧ x - P u x = 0) ↔ x ∈ u.val
    constructor
    · rintro ⟨_,h'⟩
      exact (sub_eq_zero.mp h').symm ▸ (pm u x)
    · intro hu
      exact ⟨(fixed u v).mp h hu, sub_eq_zero.mpr (pf u hu).symm⟩
  rw [rkIm,eq_sub_iff_add_eq,add_comm]
  simpa only [eq] using rank v (1-P u)

theorem rk_add (f h : E) (hf : fin f) (hh : fin h) :
    fin (f+h) ∧ rk (f+h) ≤ rk f + rk h := by
  have : Module.Finite ℚ (LinearMap.range f) := hf
  have : Module.Finite ℚ (LinearMap.range h) := hh
  have ha := LinearMap.range_add_le f h
  have hb := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range f) (LinearMap.range h)
  refine ⟨Submodule.finiteDimensional_of_le ha,?_⟩
  unfold rk
  exact_mod_cast (Submodule.finrank_mono ha).trans ((Nat.le_add_right _ _).trans hb.le)

theorem rk_l (f h : E) (hh : fin h) : fin (f*h) ∧ rk (f*h) ≤ rk h := by
  have : Module.Finite ℚ (LinearMap.range h) := hh
  unfold fin rk
  change Module.Finite ℚ (LinearMap.range (f.comp h)) ∧
    (finrank ℚ (LinearMap.range (f.comp h)) : ℝ) ≤ _
  rw [LinearMap.range_comp]
  exact ⟨inferInstance, by exact_mod_cast Submodule.finrank_map_le _ _⟩

theorem rk_r (f h : E) (hf : fin f) : fin (f*h) ∧ rk (f*h) ≤ rk f := by
  have : Module.Finite ℚ (LinearMap.range f) := hf
  have hr : LinearMap.range (f*h) ≤ LinearMap.range f :=
    by rintro _ ⟨x,rfl⟩; exact ⟨h x,rfl⟩
  refine ⟨Submodule.finiteDimensional_of_le hr,?_⟩
  unfold rk
  exact_mod_cast Submodule.finrank_mono hr

theorem rk_zero (f : E) (h : fin f) : rk f = 0 ↔ f = 0 := by
  have : Module.Finite ℚ (LinearMap.range f) := h
  simp only [rk,Nat.cast_eq_zero,Submodule.finrank_eq_zero,LinearMap.range_eq_bot]

def inv (f : E) : E :=
  (f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict).choose.comp
    ((LinearMap.range f).projectionOnto _ (LinearMap.range f).exists_isCompl.choose_spec)

theorem inv_spec (f : E) (v : V) (h : v ∈ LinearMap.range f) :
    f (inv f v) = v := by
  let R := LinearMap.range f
  let q := R.projectionOnto _ R.exists_isCompl.choose_spec
  have ht := (f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict).choose_spec
  have hx := congrArg (fun g : R →ₗ[ℚ] R => (g (q v)).val) ht
  exact hx.trans (Submodule.projection_apply_of_mem_left _ h)

theorem im_eq (u : Flat) (f : E) : P (im u f) * (f*P u) = f*P u :=
  (pfix ..).mpr (im_range u f).le

theorem im_pre (u : Flat) (f : E) :
    f*P u*inv (f*P u)*P (im u f) = P (im u f) := by
  apply LinearMap.ext
  intro x
  refine inv_spec (f * P u) (P (im u f) x) ?_
  rw [im_range]
  exact pm _ _

theorem cut_le (u : Flat) (f : E) : P u * P (cut u f) = P (cut u f) :=
  (fixed ..).mpr inf_le_left

theorem cut_zero (u : Flat) (f : E) : f * P (cut u f) = 0 :=
  LinearMap.ext fun x => (pm (cut u f) x).2

theorem cut_cover (u : Flat) (f : E) :
    P (cut u f) * (P u - P u * inv (f * P u) * (f * P u)) =
      P u - P u * inv (f * P u) * (f * P u) := by
  apply (pfix ..).mpr
  rintro _ ⟨x,rfl⟩
  refine ⟨u.val.sub_mem (pm _ _) (pm _ _),?_⟩
  change f (P u x - P u (inv (f * P u) ((f * P u) x))) = 0
  rw [map_sub,sub_eq_zero]
  exact (inv_spec (f * P u) _ ⟨x,rfl⟩).symm

def unit : Flat := ⟨Submodule.span ℚ {Finsupp.single 0 1},inferInstance⟩

theorem dim_unit : dim unit = 1 := by
  have hn : (Finsupp.single 0 1 : V) ≠ 0 := by simp
  unfold dim unit
  simp [finrank_span_singleton hn]

end Std
end P751
end

noncomputable section
namespace P751
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
  Conjectures.Bsd.ShaAvArenaV2.ShelfModel Filter
open scoped Classical

abbrev Z := Hy Std.Flat
abbrev M := Hy E
variable {α : Type} {j : Stage}

lemma gadd [Add α] (x y : Sample → α) : germ j x + germ j y = germ j (fun i => x i + y i) :=
  hyMap₂_germ _ _ _ _
lemma gsub [Sub α] (x y : Sample → α) : germ j x - germ j y = germ j (fun i => x i - y i) :=
  hyMap₂_germ _ _ _ _
lemma gmul [Mul α] (x y : Sample → α) : germ j x * germ j y = germ j (fun i => x i * y i) :=
  hyMap₂_germ _ _ _ _
lemma gle [LE α] (x y : Sample → α) : germ j x ≤ germ j y ↔ ∀ᶠ i in base j, x i ≤ y i :=
  hyPred₂_iff _

instance ringM : Ring M where
  mul_assoc a b c := by
    obtain ⟨j,x,y,z,rfl,rfl,rfl⟩ := hy_triple_germ a b c
    simp only [gmul,germ_eq]; exact Eventually.of_forall fun _ => mul_assoc ..
  left_distrib a b c := by
    obtain ⟨j,x,y,z,rfl,rfl,rfl⟩ := hy_triple_germ a b c
    simp only [gmul,gadd,germ_eq]; exact Eventually.of_forall fun _ => left_distrib ..
  right_distrib a b c := by
    obtain ⟨j,x,y,z,rfl,rfl,rfl⟩ := hy_triple_germ a b c
    simp only [gmul,gadd,germ_eq]; exact Eventually.of_forall fun _ => right_distrib ..
  one_mul a := by
    obtain ⟨j,x,rfl⟩ := hy_single_germ a
    rw [show (1:M) = germ j (fun _ => 1) from (germ_const j _).symm,gmul,germ_eq]
    exact Eventually.of_forall fun _ => one_mul _
  mul_one a := by
    obtain ⟨j,x,rfl⟩ := hy_single_germ a
    rw [show (1:M) = germ j (fun _ => 1) from (germ_const j _).symm,gmul,germ_eq]
    exact Eventually.of_forall fun _ => mul_one _
  zero_mul a := by
    obtain ⟨j,x,rfl⟩ := hy_single_germ a
    rw [show (0:M) = germ j (fun _ => 0) from (germ_const j _).symm,gmul,germ_eq]
    exact Eventually.of_forall fun _ => zero_mul _
  mul_zero a := by
    obtain ⟨j,x,rfl⟩ := hy_single_germ a
    rw [show (0:M) = germ j (fun _ => 0) from (germ_const j _).symm,gmul,germ_eq]
    exact Eventually.of_forall fun _ => mul_zero _

def P : Z → M := hyMap Std.P
def dim : Z → Hy ℝ := hyMap Std.dim
def inv : M → M := hyMap Std.inv
def rk : M → Hy ℝ := hyMap Std.rk
def fin : M → Prop := hyPred Std.fin
def im : Z → M → Z := hyMap₂ Std.im
def cut : Z → M → Z := hyMap₂ Std.cut
def zero : Z := std Std.zero
def unit : Z := std Std.unit

lemma p_inj : Function.Injective P := by
  intro a b
  obtain ⟨j,x,y,rfl,rfl⟩ := hy_pair_germ a b
  simp only [P,hyMap_germ,germ_eq]
  exact fun h => h.mono fun _ he => Std.p_inj he

lemma rp0 : P zero = 0 := by rw [P,zero,hyMap_std,Std.rp0]; rfl
lemma dim_zero : dim zero = 0 := by
  rw [dim,zero,hyMap_std,show Std.dim Std.zero = 0 by unfold Std.dim Std.zero; exact_mod_cast (Submodule.finrank_eq_zero.mpr (rfl : (⊥:L) = ⊥))]
  rfl
lemma dim_unit : dim unit = 1 := by rw [dim,unit,hyMap_std,Std.dim_unit]; rfl
lemma finP (u : Z) : fin (P u) := by
  obtain ⟨j,x,rfl⟩ := hy_single_germ u
  rw [fin,P,hyMap_germ,hyPred_iff]
  refine Eventually.of_forall fun i => ?_
  unfold Std.fin
  rw [Std.rp]
  infer_instance

lemma idem (u : Z) : P u * P u = P u := by
  obtain ⟨j,x,rfl⟩ := hy_single_germ u
  simp only [P,hyMap_germ,gmul,germ_eq]
  exact Eventually.of_forall fun _ => (Std.fixed ..).mpr le_rfl

lemma order (u v w : Z) (h : P v * P u = P u) (k : P w * P v = P v) : P w * P u = P u := by
  rw [← h,← mul_assoc,k]

lemma anti (u v : Z) (h : P u * P v = P v) (k : P v * P u = P u) : u = v := by
  obtain ⟨j,x,y,rfl,rfl⟩ := hy_pair_germ u v
  simp only [P,hyMap_germ,gmul,germ_eq] at *
  exact (h.and k).mono fun i e => Subtype.ext (le_antisymm ((Std.fixed ..).mp e.2) ((Std.fixed ..).mp e.1))

lemma dmono (u v : Z) (h : P v * P u = P u) : dim u ≤ dim v := by
  obtain ⟨j,x,y,rfl,rfl⟩ := hy_pair_germ u v
  simp only [dim,P,hyMap_germ,gmul,germ_eq,gle] at *
  exact h.mono fun _ h => Std.dmono _ _ h

lemma dpos (u : Z) : 0 ≤ dim u := by
  rw [← dim_zero]
  apply dmono; rw [rp0,mul_zero]

lemma rkP (u : Z) : rk (P u) = dim u := by
  obtain ⟨j,x,rfl⟩ := hy_single_germ u
  simp only [rk,P,dim,hyMap_germ,Std.rkP]

lemma residual (u v : Z) (h : P v * P u = P u) :
    rk ((1-P u) * P v) = dim v - dim u := by
  obtain ⟨j,x,y,rfl,rfl⟩ := hy_pair_germ u v
  rw [show (1:M) = germ j (fun _ => 1) from (germ_const j _).symm]
  simp only [dim,P,rk,hyMap_germ,gmul,gsub,germ_eq] at *
  exact h.mono fun _ h => Std.residual _ _ h

lemma rank (u : Z) (f : M) : dim (cut u f) + dim (im u f) = dim u := by
  obtain ⟨j,x,y,rfl,rfl⟩ := hy_pair_germ u f
  simp only [dim,cut,im,hyMap₂_germ,hyMap_germ,gadd,germ_eq]
  exact Eventually.of_forall fun _ => Std.rank _ _

lemma im_eq (u : Z) (f : M) : P (im u f) * (f*P u) = f*P u := by
  obtain ⟨j,x,y,rfl,rfl⟩ := hy_pair_germ u f
  simp only [P,im,hyMap₂_germ,hyMap_germ,gmul,germ_eq]
  exact Eventually.of_forall fun _ => Std.im_eq _ _

lemma im_pre (u : Z) (f : M) : f*P u*inv (f*P u)*P (im u f) = P (im u f) := by
  obtain ⟨j,x,y,rfl,rfl⟩ := hy_pair_germ u f
  simp only [P,im,inv,hyMap₂_germ,hyMap_germ,gmul,germ_eq]
  exact Eventually.of_forall fun _ => Std.im_pre _ _

lemma cut_le (u : Z) (f : M) : P u * P (cut u f) = P (cut u f) := by
  obtain ⟨j,x,y,rfl,rfl⟩ := hy_pair_germ u f
  simp only [P,cut,hyMap₂_germ,hyMap_germ,gmul,germ_eq]
  exact Eventually.of_forall fun _ => Std.cut_le _ _

lemma cut_zero (u : Z) (f : M) : f * P (cut u f) = 0 := by
  obtain ⟨j,x,y,rfl,rfl⟩ := hy_pair_germ u f
  rw [show (0:M) = germ j (fun _ => 0) from (germ_const j _).symm]
  simp only [P,cut,hyMap₂_germ,hyMap_germ,gmul,germ_eq]
  exact Eventually.of_forall fun _ => Std.cut_zero _ _

lemma cut_cover (u : Z) (f : M) : P (cut u f) * (P u - P u * inv (f * P u) * (f * P u)) = P u - P u * inv (f * P u) * (f * P u) := by
  obtain ⟨j,x,y,rfl,rfl⟩ := hy_pair_germ u f
  simp only [P,cut,inv,hyMap₂_germ,hyMap_germ,gmul,gsub,germ_eq]
  exact Eventually.of_forall fun _ => Std.cut_cover _ _

lemma rk_nonneg (x : M) : 0 ≤ rk x := by
  obtain ⟨j,z,rfl⟩ := hy_single_germ x
  rw [show (0:Hy ℝ) = germ j (fun _ => 0) from (germ_const j _).symm,rk,hyMap_germ,gle]
  exact Eventually.of_forall fun _ => Nat.cast_nonneg _

lemma rk_add (f g : M) (h : fin f) (k : fin g) :
    fin (f+g) ∧ rk (f+g) ≤ rk f + rk g := by
  obtain ⟨j,x,y,rfl,rfl⟩ := hy_pair_germ f g
  simp only [fin,rk,hyMap_germ,gadd,hyPred_iff,gle] at *
  have he := (h.and k).mono fun _ h => Std.rk_add _ _ h.1 h.2
  exact ⟨he.mono fun _ t => t.1,he.mono fun _ t => t.2⟩

lemma rk_l (f g : M) (k : fin g) : fin (f*g) ∧ rk (f*g) ≤ rk g := by
  obtain ⟨j,x,y,rfl,rfl⟩ := hy_pair_germ f g
  simp only [fin,rk,hyMap_germ,gmul,hyPred_iff,gle] at *
  have he := k.mono fun i h => Std.rk_l (x i) _ h
  exact ⟨he.mono fun _ t => t.1,he.mono fun _ t => t.2⟩

lemma rk_r (f g : M) (k : fin f) : fin (f*g) ∧ rk (f*g) ≤ rk f := by
  obtain ⟨j,x,y,rfl,rfl⟩ := hy_pair_germ f g
  simp only [fin,rk,hyMap_germ,gmul,hyPred_iff,gle] at *
  have he := k.mono fun i h => Std.rk_r _ (y i) h
  exact ⟨he.mono fun _ t => t.1,he.mono fun _ t => t.2⟩

lemma discrete (x : M) (h : fin x) (hn : x ≠ 0) : 1 ≤ rk x := by
  obtain ⟨j,z,rfl⟩ := hy_single_germ x
  rw [ne_eq,show (0:M) = germ j (fun _ => 0) from (germ_const j _).symm,germ_eq] at hn
  rw [show (1:Hy ℝ) = germ j (fun _ => 1) from (germ_const j _).symm,rk,hyMap_germ,gle]
  rw [fin,hyPred_iff] at h
  have hn' : ∀ᶠ i in base j, z i ≠ 0 := by
    exact Ultrafilter.eventually_not.mpr hn
  filter_upwards [h,hn'] with i hf hi
  have hp : Std.rk (z i) ≠ 0 := mt (Std.rk_zero _ hf).mp hi
  unfold Std.rk at *
  norm_cast at hp ⊢
  exact Nat.one_le_iff_ne_zero.mpr hp
end P751
end

noncomputable section
namespace P751
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
  Conjectures.Bsd.ShaAvArenaV2.ShelfModel Filter
open scoped Classical
open Conjectures.Bsd.ShaInitialV2 W2 W2.HX W2.ScaleExt
open W1 (Scale)
variable {G : Scale}

def small (s : Obs G) (d : Hy ℝ) := s.q.Tiny (d / s.unit.val)

lemma vanish (s : Obs G) (r : G.R) : s.Vanish r ↔ small s r.val := by
  have hu : 0 < s.unit.val := s.pos
  change Growth.Much s.q.v r.val s.unit.val ↔ Growth.Much s.q.v (r.val / s.unit.val) 1
  unfold Growth.Much Growth.Grow
  simp only [abs_div,abs_of_pos hu,abs_one,← mul_div_assoc,le_div_iff₀ hu,one_mul]

lemma small_of_tiny (s : Obs G) {d : Hy ℝ} (h : G.Tiny d) : small s d := by
  have hinv : G.Mod s.unit.val⁻¹ := mod_mem (G.coefficient.inv_mem s.unit.property)
  have ht := tiny_mul_mod h hinv
  rw [← div_eq_mul_inv] at ht
  intro he
  apply ht
  obtain ⟨n,hn⟩ := he
  have le : G.Mod s.q.v := s.le
  obtain ⟨k,hk⟩ := mod_iff.mp le
  refine ⟨(k+1)*n, ?_⟩
  have hk' : max (2:Hy ℝ) |s.q.v| ≤ G.v ^ (k+1) := by
    have hg : 1 ≤ G.v := le_trans (by norm_num) (two_le_v G)
    refine max_le ((two_le_v _).trans (le_self_pow₀ hg (by omega))) ?_
    exact hk.trans (pow_le_pow_right₀ hg (Nat.le_succ k))
  rw [abs_of_pos (v_pos G),max_eq_right (two_le_v G),pow_mul]
  exact hn.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (le_max_of_le_left (by norm_num)) hk' _) (abs_nonneg _))

lemma small_add {s : Obs G} {x y : Hy ℝ} (hx : small s x) (hy : small s y) :
    small s (x+y) := by
  unfold small
  rw [add_div]
  exact tiny_add hx hy

lemma small_mono {s : Obs G} {x y : Hy ℝ} (hy : small s y) (hx : 0 ≤ x)
    (h : x ≤ y) : small s x := by
  apply tiny_of_abs_le hy
  rw [abs_div,abs_div,abs_of_nonneg hx,abs_of_nonneg (hx.trans h)]
  exact div_le_div_of_nonneg_right h (abs_nonneg _)

lemma small_eqMod (s : Obs G) {x y : Hy ℝ} (h : G.EqMod x y) :
    small s x ↔ small s y := by
  have h' : G.Tiny (y-x) := by rw [← neg_sub]; exact tiny_neg h
  constructor
  · intro k
    simpa using small_add (small_of_tiny s h') k
  · intro k
    simpa using small_add (small_of_tiny s (show G.Tiny (x-y) from h)) k

lemma res_add {x y : Hy ℝ} (hx : G.Mod x) (hy : G.Mod y) :
    res G (x+y) = res G x + res G y := by
  let z := res G x + res G y
  have h : G.EqMod (x+y) z.val := by
    change G.Tiny (x + y - ((res G x).val + (res G y).val))
    rw [add_sub_add_comm]
    exact tiny_add (res_approx hx) (res_approx hy)
  apply Subtype.ext
  by_contra hn
  apply nontiny_mem (G.coefficient.sub_mem (res G (x+y)).property z.property) (sub_ne_zero.mpr hn)
  change G.Tiny ((res G (x+y)).val - z.val)
  rw [show (res G (x+y)).val - z.val = x+y-z.val - (x+y-(res G (x+y)).val) by ring,sub_eq_add_neg]
  exact tiny_add h (tiny_neg (res_approx (mod_add hx hy)))

lemma compare {x y : Hy ℝ} (hx : G.Mod x) (hy : G.Mod y) (l : x ≤ y) :
    res G x ≤ res G y := by
  by_contra hn
  have h : 0 < (res G x).val - (res G y).val := sub_pos.mpr (lt_of_not_ge hn : res G y < res G x)
  apply nontiny_mem (G.coefficient.sub_mem (res G x).property (res G y).property) h.ne'
  apply tiny_of_abs_le (tiny_add (tiny_neg (show G.Tiny (x-(res G x).val) from res_approx hx))
    (show G.Tiny (y-(res G y).val) from res_approx hy))
  change |(res G x).val - (res G y).val| ≤ |-(x-(res G x).val) + (y-(res G y).val)|
  rw [abs_of_pos h]
  exact le_trans (by linarith only [l]) (le_abs_self _)

def null (s : Obs G) : Ideal M :=
  Submodule.mk
    (AddSubmonoid.mk
      (AddSubsemigroup.mk {x | fin x ∧ small s (rk x)} (by
          intro a b ha hb
          have h := rk_add a b ha.1 hb.1
          exact ⟨h.1,small_mono (small_add ha.2 hb.2) (rk_nonneg _) h.2⟩))
      (by
        change fin 0 ∧ small s (rk 0)
        rw [← rp0, rkP, dim_zero]
        exact ⟨finP _,small_of_tiny s (by simpa using (show G.Tiny (0 - 0) from eqMod_refl 0))⟩))
    (by
      intro a b hb
      have h := rk_l a b hb.1
      exact ⟨h.1,small_mono hb.2 (rk_nonneg _) h.2⟩)

instance two (s : Obs G) : (null s).IsTwoSided where
  mul_mem_of_left b ha :=
    ⟨(rk_r _ b ha.1).1,small_mono ha.2 (rk_nonneg _) (rk_r _ b ha.1).2⟩

abbrev R (s : Obs G) := M ⧸ null s
def obs (s : Obs G) : M →+* R s := Ideal.Quotient.mk (null s)

lemma kill (s : Obs G) (f : M) : obs s f = 0 ↔ fin f ∧ small s (rk f) :=
  Ideal.Quotient.eq_zero_iff_mem

lemma faithful (f : M) (h : obs (⊤ : Obs G) f = 0) : f = 0 := by
  obtain ⟨hf,hh⟩ := (kill _ _).mp h
  change G.Tiny (rk f / 1) at hh
  rw [div_one] at hh
  by_contra hn
  have k := tiny_iff.mp hh 0
  rw [pow_zero,inv_one,abs_of_nonneg (rk_nonneg _)] at k
  exact k.not_ge (discrete f hf hn)

lemma detected (s : Obs G) {u v : Z} (hu : G.Mod (dim u)) (hv : G.Mod (dim v))
    (h : P v * P u = P u) :
    (obs s (P u) * obs s (P v) = obs s (P v) ↔
      s.Vanish (res G (dim v) - res G (dim u))) := by
  have hx : G.EqMod (dim v - dim u) (res G (dim v) - res G (dim u)).val := by
    change G.Tiny (dim v - dim u - ((res G (dim v)).val - (res G (dim u)).val))
    rw [sub_sub_sub_comm,sub_eq_add_neg]
    exact tiny_add (res_approx hv) (tiny_neg (res_approx hu))
  have hh := kill s ((1-P u)*P v)
  rw [and_iff_right (rk_l (1-P u) (P v) (finP v)).1,residual u v h,
    map_mul,map_sub,map_one,sub_mul,one_mul,sub_eq_zero,eq_comm] at hh
  rw [vanish,← small_eqMod s hx]
  exact hh

end P751
end

noncomputable section
namespace P751
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
  Conjectures.Bsd.ShaAvArenaV2.ShelfModel Filter
open scoped Classical
open Conjectures.Bsd.ShaInitialV2 W2 W2.HX W2.ScaleExt
open W1 (Scale)
variable {G : Scale}

structure Wire (G : Scale) : Type 1 where
  z : Z
  mod : G.Mod (dim z)
structure Zone (A : Wire G) : Type 1 where
  z : Z
  sub : P A.z * P z = P z
variable {A B C : Wire G} {s : Obs G}

lemma mod_le {x y : Hy ℝ} (hy : G.Mod y) (hx : 0 ≤ x) (h : x ≤ y) : G.Mod x := by
  obtain ⟨n,hn⟩ := mod_iff.mp hy
  refine mod_iff.mpr ⟨n,?_⟩
  rw [abs_of_nonneg hx]
  exact h.trans ((le_abs_self _).trans hn)
lemma Zone.eq_of_z {U V : Zone A} (h : U.z = V.z) : U = V := by
  cases U
  cases V
  dsimp only at h
  cases h
  rfl
lemma Zone.mod (U : Zone A) : G.Mod (dim U.z) :=
  mod_le A.mod (dpos _) (dmono _ _ U.sub)
def len (U : Zone A) : G.R := res G (dim U.z)

def hom (A B : Wire G) : AddSubgroup M :=
  AddSubgroup.mk
    (AddSubmonoid.mk
      (AddSubsemigroup.mk {x | x * P A.z = x ∧ P B.z * x = x} (by
          rintro a b ⟨ha,ha'⟩ ⟨hb,hb'⟩
          exact ⟨by rw [add_mul,ha,hb],by rw [mul_add,ha',hb']⟩))
      (⟨zero_mul _,mul_zero _⟩))
    (by
      rintro a ⟨ha,ha'⟩
      exact ⟨by rw [neg_mul,ha],by rw [mul_neg,ha']⟩)
abbrev Hom (A B : Wire G) := ↥(hom A B)
def id (A : Wire G) : Hom A A := ⟨P A.z,idem _,idem _⟩
def comp (g : Hom B C) (f : Hom A B) : Hom A C :=
  ⟨g.val*f.val,by rw [mul_assoc,f.property.1],by rw [← mul_assoc,g.property.2]⟩
def fixedPin (s : Obs G) (z : Z) : AddSubgroup (R s) :=
  AddSubgroup.mk
    (AddSubmonoid.mk
      (AddSubsemigroup.mk {x | obs s (P z)*x = x} (by intro a b ha hb; exact (mul_add ..).trans (congrArg₂ (· + ·) ha hb)))
      (mul_zero _))
    (by intro a ha; exact (mul_neg ..).trans (congrArg Neg.neg ha))
abbrev Pin (s : Obs G) (A : Wire G) := ULift.{1} ↥(fixedPin s A.z)
def castPin (s : Obs G) (A : Wire G) (x : R s) : Pin s A :=
  ⟨⟨obs s (P A.z)*x,by
    change obs s (P A.z)*(obs s (P A.z)*x) = _
    rw [← mul_assoc,← map_mul,idem]⟩⟩
abbrev val (x : Pin s A) := x.down.val
theorem pin_ext (x y : Pin s A) (h : val x = val y) : x = y :=
  ULift.ext (Subtype.ext h)
lemma pin_fix (x : Pin s A) : obs s (P A.z)*val x = val x := x.down.property
def act (f : Hom A B) (x : Pin s A) : Pin s B :=
  ⟨⟨obs s f.val * val x,by
    change obs s (P B.z) * (obs s f.val * val x) = _
    rw [← mul_assoc,← map_mul,f.property.2]⟩⟩
lemma act_add (f : Hom A B) (x y : Pin s A) : act f (x+y) = act f x + act f y :=
  pin_ext _ _ (mul_add (obs s f.val) (val x) (val y))
lemma act_add_map (f g : Hom A B) (x : Pin s A) : act (f+g) x = act f x + act g x :=
  pin_ext _ _ ((congrArg (· * val x) (map_add (obs s) f.val g.val)).trans (add_mul ..))
lemma act_id (x : Pin s A) : act (id A) x = x := pin_ext _ _ (pin_fix x)
lemma act_comp (g : Hom B C) (f : Hom A B) (x : Pin s A) : act (comp g f) x = act g (act f x) :=
  pin_ext _ _ ((congrArg (· * val x) (map_mul (obs s) g.val f.val)).trans (mul_assoc ..))

def repr (s : Obs G) (U : Zone A) : AddSubgroup (Pin s A) :=
  AddSubgroup.mk
    (AddSubmonoid.mk
      (AddSubsemigroup.mk {x | obs s (P U.z) * val x = val x} (by intro a b ha hb; exact (mul_add ..).trans (congrArg₂ (· + ·) ha hb)))
      (mul_zero _))
    (by intro a ha; exact (mul_neg ..).trans (congrArg Neg.neg ha))

lemma mem (x : Pin s A) (U : Zone A) :
    x ∈ repr s U ↔ obs s (P U.z) * val x = val x := Iff.rfl

lemma rep_le (s : Obs G) (U W : Zone A) :
    repr s U ≤ repr s W ↔ obs s (P W.z) * obs s (P U.z) = obs s (P U.z) := by
  constructor
  · intro h
    let x : Pin s A := ⟨⟨obs s (P U.z),by
      change obs s (P A.z) * obs s (P U.z) = _
      rw [← map_mul,U.sub]⟩⟩
    have h' : x ∈ repr s U := by
      change obs s (P U.z)*obs s (P U.z) = _
      rw [← map_mul,idem]
    exact h h'
  · intro h x hx
    rw [mem] at hx ⊢
    rw [← hx,← mul_assoc,h]

lemma rep_top (U W : Zone A) :
    repr ⊤ U ≤ repr ⊤ W ↔ P W.z * P U.z = P U.z := by
  rw [rep_le,← map_mul]
  exact ⟨fun h => sub_eq_zero.mp (faithful (G:=G) _ (by rw [map_sub,h,sub_self])),congrArg _⟩

lemma ext (U W : Zone A) (h : repr ⊤ U = repr ⊤ W) : U = W :=
  Zone.eq_of_z (anti _ _ ((rep_top ..).mp h.ge) ((rep_top ..).mp h.le))

lemma len_mono (U W : Zone A) (h : repr ⊤ U ≤ repr ⊤ W) : len U ≤ len W :=
  compare U.mod W.mod (dmono _ _ ((rep_top ..).mp h))
lemma detect (s : Obs G) (U W : Zone A) (h : repr ⊤ U ≤ repr ⊤ W) :
    repr s W ≤ repr s U ↔ s.Vanish (len W - len U) :=
  (rep_le ..).trans (detected s U.mod W.mod ((rep_top ..).mp h))

def bot (A : Wire G) : Zone A := ⟨zero,by rw [rp0,mul_zero]⟩
def full (A : Wire G) : Zone A := ⟨A.z,idem _⟩
def image (U : Zone A) (f : Hom A B) : Zone B := by
  refine ⟨im U.z f.val,?_⟩
  have h := im_pre U.z f.val
  have k := congrArg (P B.z * ·) h
  rw [← mul_assoc,← mul_assoc,← mul_assoc,f.property.2,h] at k
  exact k.symm
def kernel (U : Zone A) (f : Hom A B) : Zone A :=
  ⟨cut U.z f.val,order _ _ _ (cut_le ..) U.sub⟩

lemma repr_bot (A : Wire G) (s : Obs G) : repr s (bot A) = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  rw [AddSubgroup.mem_bot]
  apply pin_ext
  change obs s (P zero) * val x = val x at hx
  rw [rp0,map_zero,zero_mul] at hx
  exact hx.symm

def recover (U : Zone A) (f : Hom A B) (y : Pin s B) : Pin s A :=
  ⟨⟨obs s (P U.z) * (obs s (inv (f.val * P U.z)) * val y),by
    change obs s (P A.z) * (obs s (P U.z) * _) = _
    rw [← mul_assoc,← map_mul,U.sub]⟩⟩

lemma recover_mem (U : Zone A) (f : Hom A B) (y : Pin s B) : recover U f y ∈ repr s U := by
  change obs s (P U.z) * (obs s (P U.z) * _) = _
  rw [← mul_assoc,← map_mul,idem]
  rfl

lemma recover_eq (U : Zone A) (f : Hom A B) (y : Pin s B) (hy : y ∈ repr s (image U f)) :
    act f (recover U f y) = y := by
  apply pin_ext
  let p := P U.z
  let b := inv (f.val*p)
  change obs s f.val * (obs s p * (obs s b * val y)) = val y
  change obs s (P (im U.z f.val)) * val y = val y at hy
  rw [← mul_assoc,← mul_assoc,← map_mul,← map_mul,← hy,← mul_assoc,← map_mul]
  exact congrArg (fun r => obs s r * val y) (im_pre U.z f.val)

lemma repr_image (U : Zone A) (f : Hom A B) (y : Pin s B) :
    y ∈ repr s (image U f) ↔ ∃ x ∈ repr s U, act f x = y := by
  refine ⟨fun h => ⟨_,recover_mem U f y,recover_eq U f y h⟩,?_⟩
  rintro ⟨x,hx,rfl⟩
  rw [mem] at hx
  change obs s (P (im U.z f.val)) * (obs s f.val * val x) = obs s f.val * val x
  rw [← hx,← mul_assoc (obs s f.val),← mul_assoc,← map_mul,← map_mul,im_eq]

lemma repr_cut (U : Zone A) (f : Hom A B) (x : Pin s A) :
    x ∈ repr s (kernel U f) ↔ x ∈ repr s U ∧ act f x = 0 := by
  change obs s (P (cut U.z f.val)) * val x = val x ↔ _ ∧ _
  constructor
  · intro h
    constructor
    · rw [mem,← h,← mul_assoc,← map_mul,cut_le]
    · apply pin_ext
      change obs s f.val * val x = 0
      rw [← h,← mul_assoc,← map_mul,cut_zero,map_zero,zero_mul]
  · rintro ⟨h,k⟩
    rw [mem] at h
    have he : obs s f.val * val x = 0 := congrArg val k
    have hh := congrArg (fun r => obs s r * val x) (cut_cover U.z f.val)
    simp only [map_mul,map_sub,sub_mul,mul_assoc,h,he,mul_zero,sub_zero] at hh
    exact hh

lemma rank_length (U : Zone A) (f : Hom A B) : len (kernel U f) + len (image U f) = len U := by
  unfold len
  rw [← res_add (kernel U f).mod (image U f).mod]
  exact congrArg (res G) (rank U.z f.val)

def line (G : Scale) : Wire G := ⟨unit,by rw [dim_unit]; exact mod_one _⟩
lemma normalized (G : Scale) : len (full (line G)) - len (bot (line G)) = 1 := by
  change res G (dim unit) - res G (dim zero) = 1
  rw [dim_unit,dim_zero,show res G 1 = 1 from res_val (1:G.R),
      show res G 0 = 0 from res_val (0:G.R),sub_zero]

end P751
end

/- Apache-2.0. Uses the p751 projection and payload lemmas adapted from
   openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
   The independent table presentation below handles dependent row selectors. -/
noncomputable section
namespace P751
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
  Conjectures.Bsd.ShaAvArenaV2.ShelfModel Filter GermKit
open Conjectures.Bsd.ShaInitialV2 W2 Conjectures.Bsd.ErXtrClean
open scoped Classical
universe u v w
variable {α : Type u} {β : Type v} {γ : Type w} {I J : Obj.{0}}

abbrev Dyn := D.{0}
abbrev T (α : Type u) := G (Dyn → α)
def ev (f : T α) (x : G Dyn) := G.map₂ (fun h t => h t) f x
lemma ev_g (j : Stage) (f : Sample → Dyn → α) (x : Sample → Dyn) :
    ev (g j f) (g j x) = g j (fun i => f i (x i)) := rfl
def Enc (x : I → G α) := ∃ f : T α, ∀ i, x i = ev f (payload i)

lemma ev_const (x : G α) (t : G Dyn) :
    ev (G.map (fun a _ => a) x) t = x := by
  obtain ⟨j,y,z,rfl,rfl⟩ := pair_surj x t
  rfl
lemma Enc.const (I : Obj.{0}) (x : G α) : Enc (fun _ : I => x) :=
  ⟨_,fun _ => (ev_const x _).symm⟩
lemma Enc.data (I : Obj.{0}) : Enc (fun i : I => payload i) := by
  refine ⟨gc _ (fun d => d),fun i => ?_⟩
  obtain ⟨j,z,hz⟩ := g_surj _ (payload i)
  dsimp only
  rw [← hz,show gc (Dyn → Dyn) (fun d => d) = g j (fun _ d => d) by
    exact Subtype.ext (Germ.coe_eq.mpr (Eventually.of_forall fun _ => rfl))]
  rfl

def joinT (f : α → β → γ) (a : T α) (b : T β) : T γ :=
  G.map₂ (fun h k t => f (h t) (k t)) a b
lemma ev_join (f : α → β → γ) (a : T α) (b : T β) (t : G Dyn) :
    ev (joinT f a b) t = G.map₂ f (ev a t) (ev b t) := by
  obtain ⟨j,x,y,rfl,rfl⟩ := pair_surj a b
  let r := Reidx.grow (Stage.le_joint_left j (support t))
  obtain ⟨z,hz⟩ := support_le (d := t) (j:=r.stage) (Stage.le_joint_right ..)
  rw [← hz,← g_reidx r x,← g_reidx r y]
  rfl

lemma Enc.map₂ {x : I → G α} {y : I → G β} (hx : Enc x) (hy : Enc y) (f : α → β → γ) :
    Enc (fun i => G.map₂ f (x i) (y i)) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  exact ⟨joinT f a b,fun i => by dsimp only; rw [ha,hb,ev_join]⟩
lemma Enc.map {x : I → G α} (hx : Enc x) (f : α → β) : Enc (fun i => G.map f (x i)) := by
  convert hx.map₂ hx (fun x _ => f x) using 1
  funext i
  obtain ⟨j,a,h⟩ := g_surj _ (x i)
  rw [← h]; rfl
lemma Enc.app {h : I → T α} {x : I → G Dyn} (ha : Enc h) (hx : Enc x) :
    Enc (fun i => ev (h i) (x i)) := ha.map₂ hx _
lemma Enc.pull {x : J → G α} (hx : Enc x) (u : I → J)
    (hu : Enc (fun i => payload (u i))) : Enc (fun i => x (u i)) := by
  obtain ⟨a,ha⟩ := hx
  simpa only [ha] using (Enc.const I a).app hu

def appD (B : Type) (f x : Dyn) : Dyn := if h : f.type = (x.type → B) then
  ⟨B,cast h f.val x.val⟩ else x
lemma eval_enc (u : Arr I J) : Enc (fun i : I => payload (ieval u i)) := by
  obtain ⟨j,a,b,ha,hb⟩ := obj_pair_tok I J
  obtain ⟨r,f,hf⟩ := exists_pay ((tok_payload u).trans (arrTok ha hb))
  refine ⟨G.map₂ appD J.token (payload u), fun i => ?_⟩
  obtain ⟨p,x,hx⟩ := exists_pay ((tok_payload i).trans (atStage ha r))
  have hB := atStage (atStage hb r) p
  have hF := payAt hf.symm p
  dsimp only
  rw [evalPay hB hF hx.symm,hB,hF,← hx]
  simp only [pay,G.map₂_g,ev_g,appD,dite_true,cast_eq]
lemma Enc.reidx {x : J → G α} (hx : Enc x) (u : Arr I J) :
    Enc (fun i => x (ieval u i)) := hx.pull _ (eval_enc u)

def decode (a : Dyn) : Prop := a = D.mk Prop True
lemma dtruth (x : Hy Prop) : Truth x ↔ G.map decode (payload x) = gc Prop True := by
  obtain ⟨j,v,rfl⟩ := hy_single_germ x
  rw [payFixed _ (show germ j v = germ j v from rfl),Truth,germ,Equiv.apply_symm_apply]
  have he : G.map decode (pay j v) = g j v := by
    change g j (fun i => decode (D.mk Prop (v i))) = g j v
    apply congrArg (g j)
    funext i
    simp [decode,(dyn_inj (α:=Prop)).eq_iff]
  rw [he]
  exact Subtype.val_injective.eq_iff

lemma iteG (p : G Prop) (x y : G α) :
    G.map₂ (fun b z => if b then z.1 else z.2) p (G.map₂ Prod.mk x y) =
      if p = gc Prop True then x else y := by
  obtain ⟨j,a,b,rfl,rfl⟩ := pair_surj x y
  let r := Reidx.grow (Stage.le_joint_left j (support p))
  obtain ⟨z,hz⟩ := support_le (d := p) (j:=r.stage) (Stage.le_joint_right ..)
  rw [← hz,← g_reidx r a,← g_reidx r b,show gc Prop True = g r.stage (fun _ => True) from
    Subtype.ext (Germ.coe_eq.mpr (Eventually.of_forall fun _ => rfl))]
  simp only [G.map₂_g,geq]
  split
  · rename_i h
    exact geq.mpr (h.mono fun _ hi => ite_eq_left (of_eq_true hi))
  · rename_i h
    exact geq.mpr ((Ultrafilter.eventually_not.mpr h).mono fun _ hi => ite_eq_right (fun h => hi (eq_true h)))

lemma Enc.patch (p : IPred I) {x y : I → G α} (hx : Enc x) (hy : Enc y) :
    Enc (fun i => if Truth (ieval p i) then x i else y i) := by
  have h := ((eval_enc p).map decode).map₂ (hx.map₂ hy Prod.mk)
    (fun b z => if b then z.1 else z.2)
  simpa only [dtruth,iteG] using h

lemma encData {Q : Probe} {α : Type 1} [Nonempty α] {x : Q → G α}
    (h : XTR.EnginePlot.Data (P:=Q) x) : Enc (I:=Q.obj) x := by
  obtain ⟨j,a,f,ha,hf⟩ := h
  let F (k : Sample) (d : Dyn) := if e : d.type = a k then f k (cast e d.val)
    else Classical.choice (inferInstance : Nonempty α)
  refine ⟨g j F,fun p => ?_⟩
  obtain ⟨r,v,hv,he⟩ := hf p
  rw [he,hv,← g_reidx r F]
  simp [ev,pay,F,G.map₂_g]

lemma allAt {j : Stage} {a : Sample → Type} (ha : I.token = g j a)
    {P : (i : Sample) → a i → Prop}
    (h : ∀ (x : I) (r : Reidx j) (v : ∀ i, a (r i)), payload x = pay r.stage v →
        ∀ᶠ i in base r.stage, P (r i) (v i)) :
    ∀ᶠ i in base j, ∀ t, P i t := by
  by_contra hn
  obtain ⟨r,_,hb⟩ := reindex_of_eventually (Ultrafilter.eventually_not.mpr hn)
  choose v hv using fun i => not_forall.mp (hb i)
  obtain ⟨i,hi⟩ := (h (pack (atStage ha r) v) r v (payPack _ _)).exists
  exact hv i hi

lemma move {j : Stage} (r : Reidx j) {p : Sample → Prop} (h : ∀ᶠ i in base j, p i) :
    ∀ᶠ i in base r.stage, p (r i) := by
  change ∀ᶠ w in ShelfModel.full, p (trim j w) at h
  change ∀ᶠ w in ShelfModel.full, p (r (trim r.stage w))
  exact (r.eqv.and h).mono fun w he => (congrArg p he.1).mpr he.2

lemma enc_arr {f : I → J} (h : Enc (fun i => payload (f i))) : IsInternal f := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨j,a,b,ha,hb⟩ := obj_pair_tok I J
  let r := Reidx.grow (Stage.le_joint_left j (support t))
  obtain ⟨g',hg⟩ := support_le (d:=t) (j:=r.stage) (Stage.le_joint_right ..)
  let a' i := a (r i)
  let b' i := b (r i)
  have H : ∀ᶠ i in base r.stage, ∀ x : a' i, (g' i (D.mk _ x)).type = b' i := by
    refine allAt (atStage ha r) ?_
    intro x p v hv
    have he := tok_payload (f x)
    have hz : payload (f x) = ev t (payload x) := ht x
    rw [hz,hv,← hg,← g_reidx p g',atStage (atStage hb r) p] at he
    exact geq.mp he
  obtain ⟨p,_,hp⟩ := reindex_of_eventually H
  let h' (i : Sample) (x : a' (p i)) := cast (hp i x) (g' (p i) (D.mk _ x)).val
  refine ⟨pack (arrTok (atStage (atStage ha r) p) (atStage (atStage hb r) p)) h',?_⟩
  funext x
  apply payload_inj
  obtain ⟨v,bx,he⟩ := exists_pay ((tok_payload x).trans (atStage (atStage ha r) p))
  have hy : payload (f x) = ev t (payload x) := ht x
  have hf := payAt (payPack (arrTok (atStage (atStage ha r) p) (atStage (atStage hb r) p)) h') v
  have hh := evalPay (atStage (atStage (atStage hb r) p) v) hf he.symm
  rw [hh,hy,← hg,← g_reidx (p.comp v) g',← he]
  simp only [Reidx.comp,pay,ev,G.map₂_g]
  apply geq.mpr
  refine Eventually.of_forall fun i => ?_
  dsimp only [h']
  exact (D.mk.injEq ..).mpr ⟨hp (v i) (bx i),(cast_heq ..).symm⟩

def Coded (x : I → Hy α) := Enc (fun i => germEquiv α (x i))
lemma Coded.map {δ : Type u} {x : I → Hy α} (hx : Coded x) (f : α → δ) :
    Coded (fun i => hyMap f (x i)) := by
  unfold Coded hyMap
  simpa only [Equiv.apply_symm_apply] using (show Enc _ from Enc.map hx f)
lemma Coded.map₂ {δ ε : Type u} {x : I → Hy α} {y : I → Hy δ}
    (hx : Coded x) (hy : Coded y) (f : α → δ → ε) :
    Coded (fun i => hyMap₂ f (x i) (y i)) := by
  unfold Coded hyMap₂
  simpa only [Equiv.apply_symm_apply] using (show Enc _ from Enc.map₂ hx hy f)
lemma Coded.const (I : Obj.{0}) (x : Hy α) : Coded (fun _ : I => x) :=
  Enc.const I (germEquiv _ x)
lemma Coded.pull {x : J → Hy α} (hx : Coded x) (u : Arr I J) :
    Coded (fun i => x (ieval u i)) := Enc.reidx hx u
lemma Coded.arr {α : Type} {x : I → Hy α} (h : Coded x) : IsInternal (B:=fixed α) x :=
  enc_arr (Enc.map h (D.mk α))

end P751
end

noncomputable section
namespace P751
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
  Conjectures.Bsd.ShaAvArenaV2.ShelfModel Filter GermKit
open Conjectures.Bsd.ShaInitialV2 W2 Conjectures.Bsd.ErXtrClean
open scoped Classical
universe u v w
variable {α : Type u} {β : Type v} {γ : Type w} {I J : Obj.{0}}
open W2.HX W2.ScaleExt
open W1 (Scale)
variable {H : Scale}

def Present {α : Type} (π : Hy α → β) (x : I → β) :=
  ∃ z : I → Hy α, Coded z ∧ ∀ i, π (z i) = x i

def space.{l} {α : Type} [Nonempty α] (π : Hy α → β) : Space.{max l v} where
  Carrier := ULift.{l} β
  plot := fun x => Present π (fun i => (x i).down)
  empty := by
    intro P h x
    exact ⟨_,Coded.const _ (std (Classical.choice (inferInstance : Nonempty α))),fun i => (h ⟨i⟩).elim⟩
  reindex := by
    rintro _ _ _ ⟨z,hz,he⟩ r
    exact ⟨_,hz.pull r,fun _ => he _⟩
  patch := by
    rintro I p x y z ⟨u,hu,eu⟩ ⟨v,hv,ev'⟩ hl hr
    refine ⟨(fun i => if Truth (ieval p i) then u i else v i),?_,?_⟩
    · unfold Coded
      simp only [apply_ite]
      exact Enc.patch p hu hv
    · intro i
      dsimp only
      split
      · rename_i h
        exact (eu i).trans (congrArg ULift.down (hl i h).symm)
      · rename_i h
        exact (ev' i).trans (congrArg ULift.down (hr i h).symm)

instance flatNE : Nonempty Std.Flat := ⟨Std.zero⟩
def wires : Space.{2} := space.{0,2} (fun x : Z => x)
def zones : Space.{2} := space.{0,2} (fun x : Z => x)
def arrows : Space.{1} := space.{0,1} (fun x : M => x)
def pins (s : Obs H) : Space.{2} := space.{0,2} (obs s)
instance wireLaw : Law (Wire H) wires := ⟨fun A => ULift.up A.z⟩
instance zoneLaw (A : Wire H) : Law (Zone A) zones := ⟨fun U => ULift.up U.z⟩
instance arrLaw (A B : Wire H) : Law (Hom A B) arrows := ⟨fun f => ULift.up f.val⟩
instance pinLaw (s : Obs H) (A : Wire H) : Law (Pin s A) (pins s) := ⟨fun x => ULift.up (val x)⟩

lemma iidPlot {α : Type} {x : I → Hy α} :
    Present (fun a => a) x ↔ Coded x := by
  refine ⟨?_,fun h => ⟨x,h,fun _ => rfl⟩⟩
  rintro ⟨z,hz,he⟩
  exact funext he ▸ hz

variable {Q : Probe}
lemma wirePlot (A : Q → Wire H) : Plot A ↔ Coded (fun i => (A i).z) := iidPlot
lemma zonePlot {A : Q → Wire H} (U : ∀ i, Zone (A i)) :
    Plot U ↔ Coded (fun i => (U i).z) := iidPlot
lemma arrPlot {A B : Q → Wire H} (f : ∀ i, Hom (A i) (B i)) :
    Plot f ↔ Coded (fun i => (f i).val) := iidPlot
lemma pinPlot {s : Obs H} {A : Q → Wire H} (x : ∀ i, Pin s (A i)) :
    Plot x ↔ Present (obs s) (fun i => val (x i)) := Iff.rfl

instance allWire : AllLegal (Wire H) := ⟨fun A _P => (wirePlot _).mpr (Coded.const _ A.z)⟩
instance allZone (A : Wire H) : AllLegal (Zone A) := ⟨fun U _P => (zonePlot _).mpr (Coded.const _ U.z)⟩
instance allArr (A B : Wire H) : AllLegal (Hom A B) := ⟨fun f _P => (arrPlot _).mpr (Coded.const _ f.val)⟩
instance allPin (s : Obs H) (A : Wire H) : AllLegal (Pin s A) where
  legal_all x Q := by
    obtain ⟨y,hy⟩ := Ideal.Quotient.mk_surjective (val x)
    exact ⟨_,Coded.const _ y,fun _ => hy⟩

theorem legalLen {A : Q → Wire H} {U : ∀ i, Zone (A i)} (h : Plot U) :
    Global (I:=Q.obj) (fun i => len (U i)) := by
  obtain ⟨z,hz⟩ := (((zonePlot U).mp h).map Std.dim).arr
  exact ⟨z,fun i => by rw [← hz]; exact res_approx (U i).mod⟩

theorem pinZero (s : Obs H) (A : Q → Wire H) :
    Plot (fun i => (0 : Pin s (A i))) :=
  ⟨_,Coded.const _ (0:M),fun _ => map_zero _⟩

theorem pinAdd {s : Obs H} {A : Q → Wire H} {x y : ∀ i, Pin s (A i)}
    (hx : Plot x) (hy : Plot y) : Plot (fun i => x i + y i) := by
  obtain ⟨u,hu,eu⟩ := (pinPlot x).mp hx
  obtain ⟨v,hv,ev'⟩ := (pinPlot y).mp hy
  refine ⟨_,hu.map₂ hv (· + ·),fun i => ?_⟩
  exact (map_add (obs s) (u i) (v i)).trans (congrArg₂ (·+·) (eu i) (ev' i))

theorem pinAct {s : Obs H} {A B : Q → Wire H} {f : ∀ i, Hom (A i) (B i)}
    {x : ∀ i, Pin s (A i)} (hf : Plot f) (hx : Plot x) : Plot (fun i => act (f i) (x i)) := by
  obtain ⟨u,hu,eu⟩ := (pinPlot x).mp hx
  refine ⟨_,((arrPlot f).mp hf).map₂ hu (· * ·),fun i => ?_⟩
  exact (map_mul (obs s) (f i).val (u i)).trans (congrArg (obs s (f i).val * ·) (eu i))

theorem pinRecover {s : Obs H} {A B : Q → Wire H} {f : ∀ i, Hom (A i) (B i)}
    {U : ∀ i, Zone (A i)} {y : ∀ i, Pin s (B i)}
    (hU : Plot U) (hf : Plot f) (hy : Plot y) : Plot (fun i => recover (U i) (f i) (y i)) := by
  obtain ⟨u,hu,eu⟩ := (pinPlot y).mp hy
  have hp := ((zonePlot U).mp hU).map Std.P
  have hk := (((arrPlot f).mp hf).map₂ hp (·*·)).map Std.inv
  refine ⟨_,hp.map₂ (hk.map₂ hu (·*·)) (·*·),fun i => ?_⟩
  change obs s (P (U i).z * (inv ((f i).val * P (U i).z) * u i)) = _
  rw [map_mul,map_mul,eu]
  rfl

theorem liftImage {s : Obs H} {A B : Q → Wire H} {f : ∀ i, Hom (A i) (B i)}
    {U : ∀ i, Zone (A i)} {y : ∀ i, Pin s (B i)}
    (hU : LegalFam U) (hf : LegalFam f) (hy : LegalFam y)
    (h : ∀ i, y i ∈ repr s (image (U i) (f i))) :
    ∃ x : ∀ i, Pin s (A i), LegalFam x ∧ ∀ i, x i ∈ repr s (U i) ∧ act (f i) (x i) = y i :=
  ⟨fun i => recover (U i) (f i) (y i),
    fun P r => pinRecover (Q:=P) (A:=fun j => A (ieval r j)) (B:=fun j => B (ieval r j))
      (U:=fun j => U (ieval r j)) (f:=fun j => f (ieval r j)) (y:=fun j => y (ieval r j))
      (hU P r) (hf P r) (hy P r),
    fun i => ⟨recover_mem ..,recover_eq _ _ _ (h i)⟩⟩

end P751
end

noncomputable section
namespace P751
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
  Conjectures.Bsd.ShaAvArenaV2.ShelfModel Filter GermKit
open Conjectures.Bsd.ShaInitialV2 W2 Conjectures.Bsd.ErXtrClean
open scoped Classical
universe u v w
variable {α : Type u} {β : Type v} {γ : Type w} {I J : Obj.{0}}
open W2.HX W2.ScaleExt
open W1 (Scale)
variable {H : Scale}
open XTR.EnginePlot XTR.Player XTR.Lab
variable {Q : Probe} {F : Q → Obj.{0}} {j : Stage} {a : Sample → Type}

lemma testSmall (h : H.Small I) : hcard I ≤ W1.horizonN :=
  real_le_iff.mp ((le_abs_self _).trans (mod_horizon h.2).le)

lemma test (h : H.Small I) : Testable I :=
  ⟨h.1,1,by rw [underN,pow_one]; exact testSmall h⟩

def dyn {X : Type} [Nonempty α] (f : X → α) (d : Dyn) : α :=
  if h : d.type = X then f (cast h d.val) else Classical.choice inferInstance
lemma dyn_mk {X : Type} [Nonempty α] (f : X → α) (i : X) :
    dyn f (D.mk X i) = f i := by simp [dyn]
def table [Nonempty α] (j : Stage) {a : Sample → Type} (b : ∀ k, a k → α) :
    T α := g j fun k => dyn (b k)
lemma table_pay [Nonempty α] (b : ∀ k, a k → α) (r : Reidx j) (x : ∀ k, a (r k)) :
    ev (table j b) (pay r.stage x) = g r.stage (fun k => b (r k) (x k)) := by
  rw [table,← g_reidx r (fun i => dyn (b i))]
  simp only [ev,pay,G.map₂_g,dyn_mk]
lemma Enc.toData {α : Type 1} {x : Q → G α} (h : Enc (I:=Q.obj) x) : Data (P:=Q) x := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨j,a,f,ha,hf⟩ := pair_surj Q.obj.token t
  refine ⟨j,a,fun k i => f k (D.mk _ i),ha.symm,?_⟩
  intro p
  obtain ⟨r,v,hv⟩ := exists_pay ((tok_payload p).trans ha.symm)
  refine ⟨r,v,hv.symm,?_⟩
  rw [ht,← hv,← hf,← g_reidx r f]
  rfl

lemma boxedOf {k : ∀ p, F p} (h : Enc (I:=Q.obj) (fun p => payload (k p))) :
    BoxedU (P:=Q) (I:=F) k := by
  refine ⟨h.toData,?_⟩
  intro p hc
  let f (q : Q) := fromPayload (F p) (payload (k q))
    ((tok_payload _).trans (congrArg Obj.token (hc q)))
  have he (q : Q) : payload (f q) = payload (k q) := payFrom ..
  have hi : IsInternal (A:=Q.obj) (B:=F p) f := enc_arr (by simp only [he]; exact h)
  obtain ⟨a,ha⟩ := hi
  exact ⟨a,fun q => by rw [← show f q = ieval a q from congrFun ha q,he]⟩

lemma indexAll {b : ∀ i, a i → Type} (ha : Q.obj.token = g j a)
    (h : ∀ p : Q, (F p).token = ev (table j b) (payload p))
    (sm : ∀ p : Q, H.Small (F p)) :
    ∀ᶠ i in base j, ∀ t, Finite (b i t) ∧ Nat.card (b i t) ≤ max i.idx (horizonCount i.idx) := by
  apply allAt ha
  intro p r v hv
  have he := h p
  rw [hv,table_pay] at he
  have hc := testSmall (sm p)
  have hℕ : W1.horizonN = germ j (fun i => max i.idx (horizonCount i.idx)) := by
    unfold W1.horizonN
    apply (germEquiv ℕ).injective
    simp only [germ,Equiv.apply_symm_apply]
    exact Subtype.ext (Germ.coe_eq.mpr (Eventually.of_forall fun _ => rfl))
  have hg : W1.horizonN = germ r.stage (fun i => max (r i).idx (horizonCount (r i).idx)) := by
    rw [hℕ]
    exact congrArg (germEquiv ℕ).symm (g_reidx r _).symm
  rw [cardAt he,hg,gle] at hc
  exact ((finiteAt he).mp (sm p).1).and hc

lemma graphTest {b : ∀ i, a i → Type} (ha : Q.obj.token = g j a)
    (h : ∀ p : Q, (F p).token = ev (table j b) (payload p))
    (sm : ∀ p : Q, H.Small (F p)) {J : Obj.{0}}
    (hj : J.token = g j (fun i => Σ t, b i t)) : Testable J := by
  have hb := indexAll ha h sm
  have hq := (finiteAt ha).mp Q.test.finite
  obtain ⟨m,hm⟩ := Q.test.card
  refine ⟨(finiteAt hj).mpr ?_,m+1,?_⟩
  · filter_upwards [hb,hq] with i hi hfin
    have : ∀ t, Finite (b i t) := fun t => (hi t).1
    infer_instance
  · unfold underN at *
    rw [pow_succ]
    have he : W1.horizonN = germ j (fun i => max i.idx (horizonCount i.idx)) := by
      apply (germEquiv ℕ).injective
      simp only [W1.horizonN,germ,Equiv.apply_symm_apply]
      exact Subtype.ext (Germ.coe_eq.mpr (Eventually.of_forall fun _ => rfl))
    apply le_trans (b := hcard Q.obj * W1.horizonN)
    · rw [cardAt ha,cardAt hj,he,gmul,gle]
      filter_upwards [hb,hq] with i hi hfin
      let _ := Fintype.ofFinite (a i)
      have : ∀ t, Finite (b i t) := fun t => (hi t).1
      let _ := fun t => Fintype.ofFinite (b i t)
      rw [Nat.card_eq_fintype_card,Fintype.card_sigma,Nat.card_eq_fintype_card]
      simpa using (Finset.sum_le_sum (s:=Finset.univ) (fun t _ =>
        show Fintype.card (b i t) ≤ max i.idx (horizonCount i.idx) by
          rw [← Nat.card_eq_fintype_card]; exact (hi t).2))
    · rw [← real_le_iff,real_mul_nat,real_mul_nat]
      exact mul_le_mul_of_nonneg_right (real_le_iff.mpr hm) (real_nat_nn _)

instance dne : Nonempty Dyn := ⟨⟨Unit,()⟩⟩
def glue {j : Stage} {a : Sample → Type} (b : ∀ k, a k → Type) (v : T α) : T (Dyn → α) :=
  G.map₂ (fun h f p t => f (h p t))
    (table j (fun k (p : a k) => dyn (fun t : b k p => D.mk (Σ t, b k t) ⟨p,t⟩))) v

lemma glue_pay {b : ∀ k, a k → Type} (r : Reidx j) (v : T α) (p : ∀ k, a (r k))
    (t : ∀ k, b (r k) (p k)) :
    ev (ev (glue (j:=j) b v) (pay r.stage p)) (pay r.stage t) =
    ev v (pay r.stage (fun k => (⟨p k,t k⟩ : Σ z, b (r k) z))) := by
  let h := Reidx.grow (Stage.le_joint_left r.stage (support v))
  obtain ⟨f,hf⟩ := support_le (d:=v) (j:=h.stage) (Stage.le_joint_right ..)
  rw [← hf,← pay_reidx h p,← pay_reidx h t,
    ← pay_reidx h (fun k => (⟨p k,t k⟩ : Σ z, b (r k) z))]
  unfold glue table
  rw [← g_reidx (r.comp h) (fun k => dyn (fun p : a k =>
    dyn (fun t : b k p => D.mk (Σ t, b k t) ⟨p,t⟩)))]
  simp only [Reidx.comp,G.map₂_g,pay,ev,dyn_mk]

lemma flatten {β : Type v} {α : Type} {b : ∀ i, a i → Type}
    (ha : Q.obj.token = g j a)
    (h : ∀ p : Q, (F p).token = ev (table j b) (payload p))
    (sm : ∀ p : Q, H.Small (F p)) (π : Hy α → β) (x : ∀ p, F p → β)
    (row : ∀ (L : Probe) (u : Arr L.obj Q.obj) (k : ∀ q, F (ieval u q)),
      BoxedU (P:=L) (I:=fun q => F (ieval u q)) k →
      Present (I:=L.obj) π (fun q => x (ieval u q) (k q))) :
    ∃ c : Q → T α, Enc (I:=Q.obj) c ∧
      ∀ p i, π ((germEquiv α).symm (ev (c p) (payload i))) = x p i := by
  let ab k := Σ t, b k t
  let J := Obj.ofToken (g j ab)
  have hj : J.token = g j ab := Obj.token_ofToken _
  let L : Probe := ⟨J,graphTest ha h sm hj⟩
  let u : Arr J Q.obj := pack (arrTok hj ha) (fun _ => Sigma.fst)
  have hu : payload u = pay j (fun k (z : ab k) => z.1) := payPack _ _
  let snd := table j (fun k (z : ab k) => D.mk _ z.2)
  have ht (q : J) : tok (ev snd (payload q)) = (F (ieval u q)).token := by
    obtain ⟨r,v,hv⟩ := exists_pay ((tok_payload q).trans hj)
    rw [h,evalPay (atStage ha r) (payAt hu r) hv.symm,← hv,table_pay,table_pay]
    rfl
  let k (q : J) := fromPayload (F (ieval u q)) _ (ht q)
  have hk (q : J) : payload (k q) = ev snd (payload q) := payFrom ..
  have hb : BoxedU (P:=L) (I:=fun q => F (ieval u q)) k :=
    boxedOf ⟨snd,hk⟩
  obtain ⟨z,⟨t,ht⟩,hz⟩ := row L u k hb
  let c p := ev (glue (j:=j) b t) (payload (I:=Q.obj) p)
  refine ⟨c,(Enc.const Q.obj (glue (j:=j) b t)).app (Enc.data Q.obj),?_⟩
  intro p i
  obtain ⟨r,v,hv⟩ := exists_pay ((tok_payload p).trans ha)
  have hp := h p
  rw [← hv,table_pay] at hp
  obtain ⟨l,w,hw⟩ := exists_pay ((tok_payload i).trans hp)
  let m := r.comp l
  let vw (n : Sample) : ab (m n) := ⟨v (l n),w n⟩
  let q := pack (atStage hj m) vw
  have hq : payload q = pay m.stage vw := payPack _ _
  have e : ieval u q = p := by
    apply payload_inj
    exact (evalPay (atStage ha m) (payAt hu m) hq).trans (payAt hv.symm l).symm
  have ke : payload (k q) = payload i := by
    rw [hk,hq]
    exact (table_pay (fun k (z : ab k) => D.mk _ z.2) m vw).trans hw
  have xx : x (ieval u q) (k q) = x p i := by
    generalize k q = y at ke ⊢
    revert y
    generalize ieval u q = p' at e ⊢
    subst p'
    intro y he
    rw [payload_inj he]
  have e' : ev (c p) (payload i) = germEquiv α (z q) := by
    have et : germEquiv α (z q) = ev t (payload q) := ht q
    unfold c
    rw [et,hq,payAt hv.symm l,← hw]
    exact glue_pay (b:=b) m t (fun n => v (l n)) w
  rw [e',Equiv.symm_apply_apply]
  exact (hz q).trans xx

lemma regroup {β : Type v} {α : Type} (h : IndexPlot F) (sm : ∀ p, H.Small (F p))
    (π : Hy α → β) (x : ∀ p, F p → β)
    (row : ∀ (L : Probe) (u : Arr L.obj Q.obj) (k : ∀ q, F (ieval u q)),
      BoxedU (P:=L) (I:=fun q => F (ieval u q)) k →
      Present (I:=L.obj) π (fun q => x (ieval u q) (k q))) :
    ∃ c : Q → T α, Enc (I:=Q.obj) c ∧
      ∀ p i, π ((germEquiv α).symm (ev (c p) (payload i))) = x p i := by
  obtain ⟨j,a,b,ha,hb⟩ := h
  refine flatten (b:=b) ha ?_ sm π x row
  intro p
  obtain ⟨r,v,hv,he⟩ := hb p
  rw [hv,table_pay]
  exact he
end P751
end

noncomputable section
namespace P751
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
  Conjectures.Bsd.ShaAvArenaV2.ShelfModel Filter GermKit
open Conjectures.Bsd.ShaInitialV2 W2 Conjectures.Bsd.ErXtrClean
open scoped Classical
universe u v w
variable {α : Type u} {β : Type v} {γ : Type w} {I J : Obj.{0}}
open W2.HX W2.ScaleExt
open W1 (Scale)
variable {H : Scale}
open XTR.EnginePlot XTR.Player XTR.Lab
variable {Q : Probe} {F : Q → Obj.{0}} {j : Stage} {a : Sample → Type}

def get (t : T α) (i : I) := (germEquiv α).symm (ev t (payload i))

lemma get_code (I : Obj.{0}) (t : T α) : Coded (fun i : I => get t i) := by
  unfold Coded get
  simp only [Equiv.apply_symm_apply]
  exact (Enc.const _ t).app (Enc.data I)

lemma get_rep {x : I → Hy α} (h : Coded x) : ∃ t : T α, ∀ i, get t i = x i := by
  obtain ⟨t,ht⟩ := h
  exact ⟨t,fun i => (germEquiv α).symm_apply_eq.mpr (ht i).symm⟩

lemma get_g {t : Sample → Dyn → α} {i : I} (r : Reidx j) (v : ∀ n, a (r n))
    (e : payload i = pay r.stage v) :
    get (g j t) i = germ r.stage (fun n => t (r n) (D.mk _ (v n))) := by
  rw [get,e,← g_reidx r t]; rfl

def addRow (A : Type) (f : Dyn → E) : E :=
  if h : Finite A then by
    let _ := Fintype.ofFinite A
    exact ∑ i : A, f (D.mk _ i)
  else 0
lemma addRow_eq (A : Type) [Fintype A] (f : Dyn → E) :
    addRow A f = ∑ i : A, f (D.mk _ i) := by
  unfold addRow
  rw [dite_eq_left (inferInstance : Finite A)]
  have e : Fintype.ofFinite A = (inferInstance : Fintype A) := Subsingleton.elim ..
  exact congrArg (fun (q : Fintype A) => @Finset.sum A E _ (@Finset.univ A q) (fun i => f (D.mk _ i))) e

def sumT (I : Obj.{0}) (t : T E) := (germEquiv E).symm (G.map₂ addRow I.token t)
lemma sumT_at (ha : I.token = g j a) (t : Sample → Dyn → E) :
    sumT I (g j t) = germ j (fun i => addRow (a i) (t i)) := by rw [sumT,ha]; rfl

lemma sumT_ext {t u : T E} (he : ∀ i : I, get t i = get u i) : sumT I t = sumT I u := by
  obtain ⟨k,b,f,hb,rfl⟩ := pair_surj I.token t
  let p := Reidx.grow (Stage.le_joint_left k (support u))
  obtain ⟨z,hz⟩ := support_le (d:=u) (j:=p.stage) (Stage.le_joint_right ..)
  rw [← hz,← g_reidx p f] at he ⊢
  have ha := atStage hb.symm p
  rw [sumT_at ha,sumT_at ha,germ_eq]
  have hh : ∀ᶠ i in base p.stage, ∀ x : b (p i),
      f (p i) (D.mk _ x) = z i (D.mk _ x) := by
    refine allAt ha ?_
    intro i r v hv
    specialize he i
    rwa [get_g (a:=fun i => b (p i)) r v hv,get_g (a:=fun i => b (p i)) r v hv,germ_eq] at he
  filter_upwards [hh] with i hi
  by_cases hf : Finite (b (p i))
  · let _ := Fintype.ofFinite (b (p i))
    simp only [addRow_eq,hi]
  · simp [addRow,hf]

def total (I : Obj.{0}) (x : I → M) :=
  if h : Coded x then sumT I (get_rep h).choose else 0

lemma total_get {x : I → M} {t : T E} (h : ∀ i, get t i = x i) : total I x = sumT I t := by
  have hx : Coded x := by rw [← funext h];exact get_code I t
  rw [total,dite_eq_left hx]
  exact sumT_ext fun i => ((get_rep hx).choose_spec i).trans (h i).symm

lemma total_code {x : I → M} (h : Coded x) :
    ∃ (j : Stage) (a : Sample → Type) (t : Sample → Dyn → E),
      I.token = g j a ∧ (∀ i : I, get (g j t) i = x i) ∧
      total I x = germ j (fun k => addRow (a k) (t k)) := by
  obtain ⟨t,ht⟩ := get_rep h
  obtain ⟨j,a,u,ha,rfl⟩ := pair_surj I.token t
  exact ⟨j,a,u,ha.symm,ht,(total_get ht).trans (sumT_at ha.symm u)⟩

lemma Coded.mul {x y : I → M} (h : Coded x) (k : Coded y) :
    Coded (fun i => x i * y i) := h.map₂ k (· * ·)
lemma Coded.add {x y : I → M} (h : Coded x) (k : Coded y) :
    Coded (fun i => x i + y i) := h.map₂ k (· + ·)
lemma Coded.sub {x y : I → M} (h : Coded x) (k : Coded y) :
    Coded (fun i => x i - y i) := h.map₂ k (· - ·)
lemma Coded.proj {x : I → Z} (h : Coded x) :
    Coded (fun i => P (x i)) := h.map Std.P

lemma total_add {x y : I → M} (hx : Coded x) (hy : Coded y) :
    total I (fun i => x i + y i) = total I x + total I y := by
  obtain ⟨t,ht⟩ := get_rep hx
  obtain ⟨u,hu⟩ := get_rep hy
  let v := joinT (· + ·) t u
  have hv (i : I) : get v i = x i + y i := by
    unfold v
    rw [← ht i,← hu i,get,ev_join]
    simp only [get,show ∀ a b : M, a+b = hyMap₂ (·+·) a b from fun _ _ => rfl,
      hyMap₂,Equiv.apply_symm_apply]
  rw [total_get hv,total_get ht,total_get hu]
  obtain ⟨j,a,b,rfl,rfl⟩ := pair_surj t u
  let p := Reidx.grow (Stage.le_joint_left j (support I.token))
  obtain ⟨c,hc⟩ := support_le (d:=I.token) (j:=p.stage) (Stage.le_joint_right ..)
  unfold v joinT
  rw [← g_reidx p a,← g_reidx p b,G.map₂_g,sumT_at hc.symm,sumT_at hc.symm,
    sumT_at hc.symm,gadd,germ_eq]
  refine Eventually.of_forall fun i => ?_
  by_cases h : Finite (c i)
  · let _ := Fintype.ofFinite (c i)
    simp only [addRow_eq,Finset.sum_add_distrib]
  · simp [addRow,h]

lemma total_dist (x : I → M) (hx : Coded x) (m : M) :
    total I (fun i => m*x i) = m * total I x ∧
    total I (fun i => x i*m) = total I x * m := by
  obtain ⟨t,ht⟩ := get_rep hx
  obtain ⟨j,a,b,rfl,hb⟩ := pair_surj t (germEquiv E m)
  have hm : m = germ j b := ((germEquiv E).symm_apply_eq.mpr hb).symm
  let p := Reidx.grow (Stage.le_joint_left j (support I.token))
  obtain ⟨c,hc⟩ := support_le (d:=I.token) (j:=p.stage) (Stage.le_joint_right ..)
  let l := joinT (· * ·) (G.map (fun e _ => e) (g j b)) (g j a)
  let r := joinT (· * ·) (g j a) (G.map (fun e _ => e) (g j b))
  have hl (i : I) : get l i = m * x i := by
    unfold l; rw [← ht i,get,ev_join,ev_const]
    change _ = hyMap₂ (·*·) m _
    rw [hyMap₂,← hb,get,Equiv.apply_symm_apply]
  have hr (i : I) : get r i = x i * m := by
    unfold r; rw [← ht i,get,ev_join,ev_const]
    change _ = hyMap₂ (·*·) _ m
    rw [hyMap₂,← hb,get,Equiv.apply_symm_apply]
  rw [total_get hl,total_get hr,total_get ht,hm,show germ j b = germ p.stage (fun k => b (p k))
    from congrArg (germEquiv E).symm (g_reidx p _).symm]
  unfold l r joinT
  rw [← g_reidx p a,← g_reidx p b,G.map_g,G.map₂_g,G.map₂_g,sumT_at hc.symm,sumT_at hc.symm,
    sumT_at hc.symm,gmul,gmul,germ_eq,germ_eq]
  constructor <;> refine Eventually.of_forall fun i => ?_
  all_goals
    by_cases h : Finite (c i)
    · let _ := Fintype.ofFinite (c i)
      simp [addRow_eq,Finset.mul_sum,Finset.sum_mul]
    · simp [addRow,h]

lemma total_zero (I : Obj.{0}) : total I (fun _ => 0) = 0 := by
  simpa only [zero_mul] using (total_dist _ (Coded.const I (0:M)) 0).1

lemma total_single {x : I → M} (hx : Coded x) (i : I) (h : ∀ j, j ≠ i → x j = 0)
    (hf : IsHFinite I) : total I x = x i := by
  obtain ⟨j,a,t,ha,ht,he⟩ := total_code hx
  obtain ⟨p,v,hv⟩ := exists_pay ((tok_payload i).trans ha)
  let a' k := a (p k)
  have hh : ∀ᶠ k in base p.stage, ∀ u : a' k, u ≠ v k → t (p k) (D.mk _ u) = 0 := by
    refine allAt (atStage ha p) ?_
    intro l r w hw
    by_cases hl : l = i
    · subst l
      have hu := pay_eq.mp (hw.symm.trans (payAt hv.symm r))
      exact hu.mono fun _ y u => (u y).elim
    · have hu := (ht l).trans (h l hl)
      rw [get_g (a:=a) (p.comp r) w hw,show (0:M) = germ r.stage (fun _ => 0) from
        (germ_const _ _).symm] at hu
      exact (germ_eq.mp hu).mono fun _ y _ => y
  rw [he,← ht i,get_g (a:=a) p v hv.symm]
  rw [show germ j (fun k => addRow (a k) (t k)) =
      germ p.stage (fun k => addRow (a (p k)) (t (p k))) from
      congrArg (germEquiv E).symm (g_reidx p (fun k => addRow (a k) (t k))).symm,germ_eq]
  filter_upwards [hh,(finiteAt (atStage ha p)).mp hf] with k hk hk'
  let _ := Fintype.ofFinite (a (p k))
  rw [addRow_eq]
  exact Finset.sum_eq_single_of_mem (v k) (Finset.mem_univ _) fun l _ hl => hk l hl

lemma totalRow (h : IndexPlot F) (sm : ∀ p, H.Small (F p)) (x : ∀ p, F p → M)
    (row : ∀ (L : Probe) (u : Arr L.obj Q.obj) (k : ∀ q, F (ieval u q)),
      BoxedU (P:=L) (I:=fun q => F (ieval u q)) k →
      Coded (I:=L.obj) (fun q => x (ieval u q) (k q))) :
    Coded (I:=Q.obj) (fun p => total (F p) (x p)) := by
  obtain ⟨c,hc,e⟩ := regroup h sm (fun z : M => z) x
    (fun _ u k b => iidPlot.mpr (row _ u k b))
  have he (p : Q) : total (F p) (x p) = sumT (F p) (c p) := total_get (e p)
  unfold Coded
  simp only [he,sumT,Equiv.apply_symm_apply]
  exact (encData h).map₂ hc addRow

end P751
end

noncomputable section
namespace P751
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
  Conjectures.Bsd.ShaAvArenaV2.ShelfModel Filter GermKit
open Conjectures.Bsd.ShaInitialV2 W2 Conjectures.Bsd.ErXtrClean
open scoped Classical
universe u v w
variable {α : Type u} {β : Type v} {γ : Type w} {I J : Obj.{0}}
open W2.HX W2.ScaleExt
open W1 (Scale)
variable {H : Scale}
open XTR.EnginePlot XTR.Player XTR.Lab
variable {Q : Probe} {F : Q → Obj.{0}} {j : Stage} {a : Sample → Type}

lemma rank_sum {A : Type} (f : A → E) (hf : ∀ i, Std.fin (f i)) (S : Finset A) :
    Std.fin (∑ i ∈ S, f i) ∧ Std.rk (∑ i ∈ S, f i) ≤ ∑ i ∈ S, Std.rk (f i) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,← Std.rp0,Std.rkP]
    exact ⟨by unfold Std.fin;rw [Std.rp];infer_instance,by
      unfold Std.dim Std.zero
      exact le_of_eq (by exact_mod_cast (Submodule.finrank_eq_zero.mpr (rfl : (⊥ : L)=⊥)))⟩
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    have h := Std.rk_add _ _ (hf i) ih.1
    exact ⟨h.1,h.2.trans (add_le_add le_rfl ih.2)⟩

lemma std_max {A : Type} [Finite A] [Nonempty A] (f : Dyn → E) (hf : ∀ i : A, Std.fin (f (D.mk _ i))) :
    ∃ i : A, Std.fin (addRow A f) ∧ Std.rk (addRow A f) ≤ Nat.card A * Std.rk (f (D.mk _ i)) := by
  let _ := Fintype.ofFinite A
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
    (fun j : A => Std.rk (f (D.mk _ j))) Finset.univ_nonempty
  rw [addRow_eq]
  obtain ⟨he,hl⟩ := rank_sum _ hf Finset.univ
  refine ⟨i,he,hl.trans ?_⟩
  simpa [Nat.card_eq_fintype_card] using Finset.sum_le_sum hi

lemma sum_bound {x : I → M} (hx : Coded x) (hi : IsHFinite I) (hf : ∀ i, fin (x i))
    (i : I) :
    ∃ k : I, fin (total I x) ∧ rk (total I x) ≤ hnatToReal (hcard I) * rk (x k) := by
  obtain ⟨j,a,t,ha,ht,he⟩ := total_code hx
  obtain ⟨p,v,hv⟩ := exists_pay ((tok_payload i).trans ha)
  have hh : ∀ᶠ k in base j, ∀ u : a k, Std.fin (t k (D.mk _ u)) := by
    refine allAt ha ?_
    intro l r w hw
    have hu := hf l
    rwa [← ht l,get_g (a:=a) r w hw,fin,hyPred_iff] at hu
  have b := (move p hh).and (move p ((finiteAt ha).mp hi))
  have hs : ∀ᶠ k in base p.stage, ∃ l : a (p k), Std.fin (addRow (a (p k)) (t (p k))) ∧
      Std.rk (addRow (a (p k)) (t (p k))) ≤ Nat.card (a (p k)) * Std.rk (t (p k) (D.mk _ l)) := by
    filter_upwards [b] with k h
    have := h.2
    have : Nonempty (a (p k)) := ⟨v k⟩
    exact std_max _ h.1
  obtain ⟨r,_,hr⟩ := reindex_of_eventually hs
  choose l hl using hr
  let m := p.comp r
  let k := pack (atStage ha m) l
  have hk : payload k = pay m.stage l := payPack _ _
  refine ⟨k,?_⟩
  have hk' := (get_g (a:=a) (t:=t) m l hk).symm.trans (ht k)
  rw [he,← hk',cardAt (atStage ha m),show germ j (fun k => addRow (a k) (t k)) =
      germ m.stage (fun k => addRow (a (m k)) (t (m k))) from
      congrArg (germEquiv E).symm (g_reidx m (fun k => addRow (a k) (t k))).symm]
  simp only [fin,hyPred_iff,rk,hnatToReal,hyMap_germ,gmul,gle]
  exact ⟨Eventually.of_forall fun n => (hl n).1,Eventually.of_forall fun n => (hl n).2⟩

lemma fin0 : fin 0 := rp0 ▸ finP zero

lemma summed {x : I → M} (hx : Coded x) (hi : H.Small I)
    (hf : ∀ i, fin (x i)) (hm : ∀ i, H.Mod (rk (x i))) :
    fin (total I x) ∧ H.Mod (rk (total I x)) := by
  by_cases h : Nonempty I
  · obtain ⟨k,hf',hk⟩ := sum_bound hx hi.1 hf h.some
    exact ⟨hf',mod_le (mod_mul hi.2 (hm k)) (rk_nonneg _) hk⟩
  · rw [show x = fun _ => 0 by exact funext fun i => (h ⟨i⟩).elim,total_zero]
    exact ⟨fin0,by rw [← rp0,rkP,dim_zero]; exact mod_zero _⟩

lemma obs_zero (s : Obs H) {x : I → M} (hx : Coded x) (hi : s.q.Small I)
    (hz : ∀ i, obs s (x i) = 0) : obs s (total I x) = 0 := by
  by_cases h : Nonempty I
  · have h' := fun i => (kill s _).mp (hz i)
    obtain ⟨k,hf',hk⟩ := sum_bound hx hi.1 (fun i => (h' i).1) h.some
    apply (kill ..).mpr
    refine ⟨hf',small_mono (x:=rk (total I x)) ?_ (rk_nonneg _) hk⟩
    unfold small
    rw [mul_comm,mul_div_right_comm]
    exact tiny_mul_mod (h' k).2 hi.2
  · rw [show x = fun _ => 0 by exact funext fun i => (h ⟨i⟩).elim,total_zero,map_zero]

def asFlat (f : E) (h : Std.fin f) : Std.Flat := ⟨LinearMap.range f,h⟩
def part (f : E) : Std.Flat := if h : Std.fin f then asFlat f h else Std.zero
def spaceOf : M → Z := hyMap part
lemma spaceDim (f : M) (hf : fin f) : dim (spaceOf f) = rk f := by
  obtain ⟨j,x,rfl⟩ := hy_single_germ f
  rw [fin,hyPred_iff] at hf
  rw [dim,spaceOf,rk,hyMap_germ,hyMap_germ,hyMap_germ,germ_eq]
  exact hf.mono fun i h => by dsimp only; rw [part,dite_eq_left h];rfl
lemma spaceFix (f : M) (hf : fin f) : P (spaceOf f)*f = f := by
  obtain ⟨j,x,rfl⟩ := hy_single_germ f
  rw [fin,hyPred_iff] at hf
  rw [P,spaceOf,hyMap_germ,hyMap_germ,gmul,germ_eq]
  exact hf.mono fun i h => by dsimp only; rw [part,dite_eq_left h];exact (Std.pfix ..).mpr le_rfl
lemma fixSpace (f : M) (hf : fin f) (hh : f*f=f) : f*P (spaceOf f) = P (spaceOf f) := by
  obtain ⟨j,x,rfl⟩ := hy_single_germ f
  rw [fin,hyPred_iff] at hf
  rw [gmul,germ_eq] at hh
  rw [P,spaceOf,hyMap_germ,hyMap_germ,gmul,germ_eq]
  filter_upwards [hh,hf] with i h h'
  rw [part,dite_eq_left h']
  apply LinearMap.ext
  intro v
  have hv := Std.pm ((asFlat (x i) h') : Std.Flat) v
  obtain ⟨w,hw⟩ := hv
  change x i (Std.P (asFlat (x i) h') v) = _
  rw [← hw]
  exact DFunLike.congr_fun h w

end P751
end

noncomputable section
namespace P751
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
  Conjectures.Bsd.ShaAvArenaV2.ShelfModel Filter GermKit
open Conjectures.Bsd.ShaInitialV2 W2 Conjectures.Bsd.ErXtrClean
open scoped Classical
universe u v w
variable {α : Type u} {β : Type v} {γ : Type w} {I J : Obj.{0}}
open W2.HX W2.ScaleExt
open W1 (Scale)
variable {H : Scale}
open XTR.EnginePlot XTR.Player XTR.Lab
variable {Q : Probe} {F : Q → Obj.{0}} {j : Stage} {a : Sample → Type}

namespace Std
lemma splitEx (A : Type) [Finite A] : ∃ l r : A → E,
    ∀ i k : A, l i * r k = if i = k then 1 else 0 := by
  obtain ⟨f,hf⟩ := exists_surjective_nat (A → V)
  let e := Finsupp.linearCombination ℚ f
  have h : LinearMap.range e = ⊤ :=
    LinearMap.range_eq_top.mpr (Finsupp.linearCombination_surjective _ hf)
  obtain ⟨g,hg⟩ := e.exists_rightInverse_of_surjective h
  refine ⟨fun i => (LinearMap.proj i).comp e,fun i => g.comp (LinearMap.single ℚ (fun _ => V) i),?_⟩
  intro i k
  apply LinearMap.ext
  intro v
  change e (g (Pi.single k v)) i = _
  have hv : e (g (Pi.single k v)) = Pi.single k v := DFunLike.congr_fun hg _
  rw [hv]
  split
  · rename_i h; subst k; exact Pi.single_eq_same _ _
  · rename_i h; exact Pi.single_eq_of_ne h _

def split (d : Dyn) : E × E :=
  if h : Finite d.type then
    let z := @splitEx d.type h
    (z.choose d.val,z.choose_spec.choose d.val)
  else (0,0)
lemma splits {A : Type} [Finite A] (i k : A) :
    (split (D.mk _ i)).1 * (split (D.mk _ k)).2 = if i=k then 1 else 0 := by
  simp only [split,dite_eq_left (inferInstance : Finite A)]
  exact (splitEx A).choose_spec.choose_spec _ _
end Std
def readD (f : Dyn → E) (i : I) : M := (germEquiv E).symm (G.map f (payload i))
def d (i : I) : M := readD (fun a => (Std.split a).1) i
def e (i : I) : M := readD (fun a => (Std.split a).2) i

lemma readCode {J : Obj.{0}} {F : J → Obj.{0}} {k : ∀ p, F p} (f : Dyn → E)
    (h : Enc (I:=J) (fun p => payload (k p))) :
    Coded (I:=J) (fun p => readD f (k p)) := by
  unfold Coded readD
  simp only [Equiv.apply_symm_apply]
  exact h.map f

lemma dc (I : Obj.{0}) : Coded (fun i : I => d i) :=
  readCode (F:=fun _ => I) (k:=fun i => i) _ (Enc.data I)
lemma ec (I : Obj.{0}) : Coded (fun i : I => e i) :=
  readCode (F:=fun _ => I) (k:=fun i => i) _ (Enc.data I)

lemma de (h : IsHFinite I) (i k : I) : d i * e k = if i=k then 1 else 0 := by
  obtain ⟨j,a,ha⟩ := obj_single_tok I
  obtain ⟨p,v,hv⟩ := exists_pay ((tok_payload i).trans ha)
  obtain ⟨r,y,hy⟩ := exists_pay ((tok_payload k).trans (atStage ha p))
  have hm := (finiteAt (atStage (atStage ha p) r)).mp h
  have he : i = k ↔ ∀ᶠ n in base r.stage, v (r n) = y n := by
    rw [← payload_inj.eq_iff,payAt hv.symm r,← hy,pay_eq]
  unfold d e readD
  rw [payAt hv.symm r,← hy]
  change germ r.stage (fun n => (Std.split (D.mk _ (v (r n)))).1) *
    germ r.stage (fun n => (Std.split (D.mk _ (y n))).2) = _
  rw [gmul]
  split
  · rename_i h'
    rw [show (1:M) = germ r.stage (fun _ => 1) from (germ_const _ _).symm,germ_eq]
    filter_upwards [hm,he.mp h'] with n hn hne
    rw [Std.splits,ite_eq_left hne]
  · rename_i h'
    rw [show (0:M) = germ r.stage (fun _ => 0) from (germ_const _ _).symm,germ_eq]
    filter_upwards [hm,Ultrafilter.eventually_not.mpr (mt he.mpr h')] with n hn hne
    rw [Std.splits,ite_eq_right hne]

def bundle (I : Obj.{0}) (x : I → M) : M := total I (fun i => e i * x i)
def gather (I : Obj.{0}) (x : I → M) : M := total I (fun i => x i * d i)

lemma unpack (h : IsHFinite I) {x : I → M} (hx : Coded x) (i : I) :
    d i * bundle I x = x i := by
  have hb := (ec I).mul hx
  rw [bundle,← (total_dist _ hb (d i)).1]
  rw [total_single ((Coded.const _ _).mul hb) i _ h]
  · rw [← mul_assoc,de h,ite_eq_left rfl,one_mul]
  · intro k hk
    rw [← mul_assoc,de h,ite_eq_right hk.symm,zero_mul]
lemma send (h : IsHFinite I) {x : I → M} (hx : Coded x) (i : I) :
    gather I x * e i = x i := by
  have hb := hx.mul (dc I)
  rw [gather,← (total_dist _ hb (e i)).2]
  rw [total_single (hb.mul (Coded.const _ _)) i _ h]
  · rw [mul_assoc,de h,ite_eq_left rfl,mul_one]
  · intro k hk
    rw [mul_assoc,de h,ite_eq_right hk,mul_zero]

def matrix (I : Obj.{0}) (w : I → Z) := bundle I (fun i => P (w i) * d i)
lemma matrix_d (h : IsHFinite I) {w : I → Z} (hw : Coded w) (i : I) :
    d i * matrix I w = P (w i) * d i := unpack h (hw.proj.mul (dc I)) i
lemma matrix_e (h : IsHFinite I) {w : I → Z} (hw : Coded w) (i : I) :
    matrix I w * e i = e i * P (w i) := by
  unfold matrix bundle
  simp_rw [← mul_assoc]
  exact send h ((ec I).mul hw.proj) i

lemma matrix_mul {w : I → Z} (hw : Coded w) (f : M) :
    matrix I w * f = total I (fun i => e i * (P (w i) * (d i * f))) := by
  rw [matrix,bundle,← (total_dist _ ((ec I).mul (hw.proj.mul (dc I))) f).2]
  simp only [mul_assoc]
lemma mul_matrix {w : I → Z} (hw : Coded w) (f : M) :
    f * matrix I w = total I (fun i => (f * e i * P (w i)) * d i) := by
  rw [matrix,bundle,← (total_dist _ ((ec I).mul (hw.proj.mul (dc I))) f).1]
  simp only [mul_assoc]
lemma nested (hf : IsHFinite I) {u v : I → Z} (hu : Coded u) (hv : Coded v)
    (h : ∀ i, P (u i) * P (v i) = P (v i)) :
    matrix I u * matrix I v = matrix I v := by
  rw [matrix_mul hu]
  simp only [matrix_d hf hv,← mul_assoc (P _) (P _),h]
  rfl

lemma matrix_bound (hs : H.Small I) {w : I → Z} (hw : Coded w) (hm : ∀ i, H.Mod (dim (w i))) :
    fin (matrix I w) ∧ H.Mod (rk (matrix I w)) := by
  have h (i : I) := rk_r (P (w i)) (d i) (finP _)
  have h' (i : I) := rk_l (e i) _ (h i).1
  refine summed ((ec I).mul (hw.proj.mul (dc I))) hs (fun i => (h' i).1) ?_
  intro i
  apply mod_le (hm i) (rk_nonneg _)
  rw [← rkP]
  exact (h' i).2.trans (h i).2

end P751
end

noncomputable section
namespace P751
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
  Conjectures.Bsd.ShaAvArenaV2.ShelfModel Filter GermKit
open Conjectures.Bsd.ShaInitialV2 W2 Conjectures.Bsd.ErXtrClean
open scoped Classical
universe u v w
variable {α : Type u} {β : Type v} {γ : Type w} {I J : Obj.{0}}
open W2.HX W2.ScaleExt
open W1 (Scale)
variable {H : Scale}
open XTR.EnginePlot XTR.Player XTR.Lab
variable {Q : Probe} {F : Q → Obj.{0}} {j : Stage} {a : Sample → Type}

variable {A B C : Wire H} {W : I → Wire H} {s : Obs H}

def good (W : I → Wire H) := Coded (fun i => (W i).z)

lemma good_of (hi : H.Small I) {W : I → Wire H} (hw : LegalFam W) : good W := by
  have h := (wirePlot (Q:=⟨I,test hi⟩) (fun i => W (ieval (iid I) i))).mp
    (hw ⟨I,test hi⟩ (iid I))
  simpa only [idEval,good] using h
lemma arr_of (hi : H.Small I) {U W : I → Wire H} {f : ∀ i, Hom (U i) (W i)}
    (hf : LegalFam f) : Coded (fun i => (f i).val) := by
  have h := (arrPlot (Q:=⟨I,test hi⟩) (fun i => f (ieval (iid I) i))).mp
    (hf ⟨I,test hi⟩ (iid I))
  change Coded (I:=I) ((fun i => (f i).val) ∘ ieval (iid I)) at h
  rw [show ieval (iid I) = fun j => j from funext (idEval I)] at h
  exact h
lemma zone_of (hi : H.Small I) {U : ∀ i, Zone (W i)} (hu : LegalFam U) :
    Coded (fun i => (U i).z) := by
  have h := (zonePlot (Q:=⟨I,test hi⟩) (fun i => U (ieval (iid I) i))).mp
    (hu ⟨I,test hi⟩ (iid I))
  change Coded (I:=I) ((fun i => (U i).z) ∘ ieval (iid I)) at h
  rw [show ieval (iid I) = fun j => j from funext (idEval I)] at h
  exact h
lemma pin_of (hi : H.Small I) {x : ∀ i, Pin s (W i)} (hx : LegalFam x) :
    Present (obs s) (fun i => val (x i)) := by
  have h := (pinPlot (Q:=⟨I,test hi⟩) (fun i => x (ieval (iid I) i))).mp
    (hx ⟨I,test hi⟩ (iid I))
  change Present (I:=I) (obs s) ((fun i => val (x i)) ∘ ieval (iid I)) at h
  rw [show ieval (iid I) = fun j => j from funext (idEval I)] at h
  exact h

def rect (A B : Wire H) (m : M) : Hom A B :=
  ⟨P B.z * m * P A.z,by rw [mul_assoc,idem],by rw [← mul_assoc,← mul_assoc,idem]⟩
abbrev mat (W : I → Wire H) := matrix I (fun i => (W i).z)
def box (W : I → Wire H) : Wire H :=
  if h : H.Small I ∧ good W then
    ⟨spaceOf (mat W),by
      have hb := matrix_bound h.1 h.2 (fun i => (W i).mod)
      rw [spaceDim _ hb.1]
      exact hb.2⟩
  else line H
lemma box_eq (hi : H.Small I) (hw : good W) : (box W).z = spaceOf (mat W) := by
  rw [box,dite_eq_left (And.intro hi hw)]
lemma box_l (hi : H.Small I) (hw : good W) : P (box W).z * mat W = mat W := by
  rw [box_eq hi hw]
  exact spaceFix _ (matrix_bound hi hw (fun i => (W i).mod)).1
lemma box_r (hi : H.Small I) (hw : good W) : mat W * P (box W).z = P (box W).z := by
  rw [box_eq hi hw]
  exact fixSpace _ (matrix_bound hi hw (fun i => (W i).mod)).1
    (nested hi.1 hw hw (fun _ => idem _))
lemma db (hi : H.Small I) (hw : good W) (i : I) :
    P (W i).z * (d i * P (box W).z) = d i * P (box W).z := by
  rw [← mul_assoc,← matrix_d hi.1 hw i,mul_assoc,box_r hi hw]
lemma be (hi : H.Small I) (hw : good W) (i : I) :
    P (box W).z * (e i * P (W i).z) = e i * P (W i).z := by
  rw [← matrix_e hi.1 hw i,← mul_assoc,box_l hi hw]

def eval (W : I → Wire H) (i : I) := rect (box W) (W i) (d i)
def single (W : I → Wire H) (i : I) := rect (W i) (box W) (e i)
def tup (f : ∀ i, Hom A (W i)) := rect A (box W) (bundle I (fun i => (f i).val))
def diag (I : Obj.{0}) (A : Wire H) := tup (I:=I) (W:=fun _ => A) (fun _ => id A)

lemma eval_eq (hi : H.Small I) (hw : good W) (i : I) :
    (eval W i).val = d i * P (box W).z := by
  change P (W i).z * d i * P (box W).z = _
  rw [mul_assoc,db hi hw]
lemma single_eq (hi : H.Small I) (hw : good W) (i : I) :
    (single W i).val = e i * P (W i).z := by
  change P (box W).z * e i * P (W i).z = _
  rw [mul_assoc,be hi hw]

lemma tup_eq (hi : H.Small I) (hw : good W) {f : ∀ i, Hom A (W i)}
    (hf : Coded (fun i => (f i).val)) :
    (tup f).val = bundle I (fun i => (f i).val) := by
  let t := bundle I (fun i => (f i).val)
  have h : mat W * t = t := by
    rw [mat,matrix_mul hw]
    have ha (i : I) : d i * t = (f i).val := unpack hi.1 hf i
    simp only [ha,(fun i => (f i).property.2 : ∀ i, P (W i).z * (f i).val = (f i).val)]
    rfl
  have ht : P (box W).z * t = t := by rw [← h,← mul_assoc,box_l hi hw]
  change P (box W).z * t * P A.z = t
  rw [ht]
  unfold t bundle
  rw [← (total_dist _ ((ec I).mul hf) (P A.z)).2]
  simp only [mul_assoc,(fun i => (f i).property.1 : ∀ i, (f i).val * P A.z = (f i).val)]

lemma eval_tup (hi : H.Small I) (hw : good W) {f : ∀ i, Hom A (W i)}
    (hf : Coded (fun i => (f i).val)) (i : I) :
    comp (eval W i) (tup f) = f i := by
  apply Subtype.ext
  change (eval W i).val * (tup f).val = _
  rw [eval_eq hi hw,mul_assoc,(tup f).property.2,tup_eq hi hw hf,unpack hi.1 hf]

lemma eval_single (hi : H.Small I) (hw : good W) (i j : I) :
    (eval W i).val * (single W j).val = if i=j then P (W j).z else 0 := by
  rw [eval_eq hi hw,mul_assoc,(single W j).property.2,single_eq hi hw,← mul_assoc,de hi.1]
  split <;> simp

lemma ext_out (hi : H.Small I) (hw : good W) {x y : M}
    (hx : x * P (box W).z = x) (hy : y * P (box W).z = y)
    (h : ∀ i, x * (single W i).val = y * (single W i).val) : x=y := by
  have e' : x * mat W = y * mat W := by
    rw [mat,mul_matrix hw,mul_matrix hw]
    apply congrArg (total I)
    funext i
    specialize h i
    rw [single_eq hi hw,← mul_assoc,← mul_assoc] at h
    rw [h]
  have e'' := congrArg (· * P (box W).z) e'
  simpa only [mul_assoc,box_r hi hw,hx,hy] using e''

lemma const_good (A : Wire H) (I : Obj.{0}) : good (fun _ : I => A) := Coded.const _ _
end P751
end

noncomputable section
namespace P751
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
  Conjectures.Bsd.ShaAvArenaV2.ShelfModel Filter GermKit
open Conjectures.Bsd.ShaInitialV2 W2 Conjectures.Bsd.ErXtrClean
open scoped Classical
universe u v w
variable {α : Type u} {β : Type v} {γ : Type w} {I J : Obj.{0}}
open W2.HX W2.ScaleExt
open W1 (Scale)
variable {H : Scale}
open XTR.EnginePlot XTR.Player XTR.Lab
variable {Q : Probe} {F : Q → Obj.{0}} {j : Stage} {a : Sample → Type}

variable {A B C : Wire H} {W : I → Wire H} {s : Obs H}

lemma coarse (s : Obs H) (hi : s.q.Small I) : H.Small I := by
  obtain ⟨n,hn⟩ := mod_iff.mp hi.2
  obtain ⟨m,hm⟩ := mod_iff.mp (show H.Mod s.q.v from s.le)
  refine ⟨hi.1,mod_iff.mpr ⟨m*n,?_⟩⟩
  rw [pow_mul]
  exact hn.trans (pow_le_pow_left₀ (v_pos _).le ((le_abs_self _).trans hm) _)

def subwire (U : Zone A) : Wire H := ⟨U.z,U.mod⟩

lemma subbox (hi : H.Small I) (hw : good W) {U : ∀ i, Zone (W i)}
    (hu : Coded (fun i => (U i).z)) :
    P (box W).z * P (box (fun i => subwire (U i))).z = P (box (fun i => subwire (U i))).z := by
  let T := fun i => subwire (U i)
  have ht : good T := hu
  have h : mat W * mat T = mat T := nested hi.1 hw hu (fun i => (U i).sub)
  have hh : P (box W).z * mat T = mat T := by rw [← h,← mul_assoc,box_l hi hw]
  change P (box W).z * P (box T).z = P (box T).z
  rw [← box_r hi ht,← mul_assoc,hh]

def piZone (hi : H.Small I) (U : ∀ i, Zone (W i)) : Zone (box W) :=
  if h : good W ∧ Coded (fun i => (U i).z) then
    ⟨(box (fun i => subwire (U i))).z,subbox hi h.1 h.2⟩
  else bot _

lemma piZone_eq (hi : H.Small I) (hw : good W) {U : ∀ i, Zone (W i)}
    (hu : Coded (fun i => (U i).z)) :
    (piZone hi U).z = (box (fun i => subwire (U i))).z := by
  rw [piZone,dite_eq_left (And.intro hw hu)]

lemma mat_zero (hi : s.q.Small I) (hw : good W) {y : R s}
    (h : ∀ i : I, obs s (d i) * y = 0) : obs s (mat W) * y = 0 := by
  obtain ⟨m,hm⟩ := Ideal.Quotient.mk_surjective y
  change obs s m = y at hm
  subst y
  rw [← map_mul,mat,matrix_mul hw]
  refine obs_zero s ((ec I).mul ((Coded.proj hw).mul ((dc I).mul (Coded.const _ m)))) hi ?_
  intro i
  simp only [map_mul,h,mul_zero]

lemma mat_ext (hi : s.q.Small I) (hw : good W) {x y : R s}
    (hx : obs s (mat W) * x = x) (hy : obs s (mat W) * y = y)
    (h : ∀ i : I, obs s (d i) * x = obs s (d i) * y) : x=y := by
  have hh : obs s (mat W) * (x-y) = 0 := mat_zero hi hw
    (fun i => by rw [mul_sub,h i,sub_self])
  rwa [mul_sub,hx,hy,sub_eq_zero] at hh

lemma mat_fix (hi : H.Small I) (hw : good W) {x : R s} :
    obs s (P (box W).z) * x = x ↔ obs s (mat W) * x = x := by
  constructor
  · intro h; rw [← h,← mul_assoc,← map_mul,box_r hi hw]
  · intro h; rw [← h,← mul_assoc,← map_mul,box_l hi hw]

lemma eval_act (hi : H.Small I) (hw : good W) (i : I) (x : Pin s (box W)) :
    val (act (eval W i) x) = obs s (d i) * val x := by
  change obs s (eval W i).val * val x = _
  rw [eval_eq hi hw,map_mul,mul_assoc,pin_fix]

lemma unique (hi : s.q.Small I) (hw : good W) (x y : Pin s (box W))
    (h : ∀ i, act (eval W i) x = act (eval W i) y) : x = y := by
  have hg := coarse s hi
  refine pin_ext _ _ (mat_ext hi hw ((mat_fix hg hw).mp (pin_fix x))
    ((mat_fix hg hw).mp (pin_fix y)) ?_)
  intro i
  rw [← eval_act hg hw,← eval_act hg hw,h]

lemma repr_pi (hs : s.q.Small I) (hi : H.Small I) (hw : good W)
    {U : ∀ i, Zone (W i)} (hu : Coded (fun i => (U i).z)) (x : Pin s (box W)) :
    x ∈ repr s (piZone hi U) ↔ ∀ i, act (eval W i) x ∈ repr s (U i) := by
  let T := fun i => subwire (U i)
  have ht : good T := hu
  rw [mem,piZone_eq hi hw hu,mat_fix hi ht]
  have hv (i : I) : obs s (d i) * (obs s (mat T) * val x) =
      obs s (P (U i).z) * val (act (eval W i) x) := by
    rw [← mul_assoc,← map_mul,mat,matrix_d hi.1 ht,map_mul,mul_assoc,eval_act hi hw]
    rfl
  constructor
  · intro h i
    rw [mem,← hv i,h,eval_act hi hw]
  · intro h
    have hm : mat W * mat T = mat T := nested hi.1 hw hu (fun i => (U i).sub)
    apply mat_ext hs hw _ ((mat_fix hi hw).mp (pin_fix x))
    · intro i
      rw [hv,(mem ..).mp (h i),eval_act hi hw]
    · rw [← mul_assoc,← map_mul,hm]

def tuple (_hs : s.q.Small I) (x : ∀ i, Pin s (W i)) : Pin s (box W) :=
  if h : Present (obs s) (fun i => val (x i)) then
    castPin s _ (obs s (bundle I h.choose))
  else 0

lemma tuple_from (hs : s.q.Small I) (hw : good W) (x : ∀ i, Pin s (W i))
    {u : I → M} (hu : Coded u) (he : ∀ i, obs s (u i) = val (x i)) (i : I) :
    act (eval W i) (castPin s (box W) (obs s (bundle I u))) = x i := by
  have hg := coarse s hs
  have h : obs s (mat W) * obs s (bundle I u) = obs s (bundle I u) := by
    rw [← map_mul,mat,matrix_mul hw]
    simp only [unpack hs.1 hu]
    have h' : obs s (total I (fun i => e i * (P (W i).z * u i))) =
        obs s (total I (fun i => e i * u i)) := by
      have hc := (ec I).mul ((Coded.proj hw).mul hu)
      have hc' := (ec I).mul hu
      have hz := total_add (x:=fun i => e i * (P (W i).z * u i) - e i * u i)
        (y:=fun i => e i * u i) (hc.sub hc') hc'
      simp only [sub_add_cancel] at hz
      rw [hz,map_add,obs_zero s (hc.sub hc') hs,zero_add]
      intro k
      simp only [map_sub,map_mul,he,pin_fix,sub_self]
    exact h'
  apply pin_ext
  rw [eval_act hg hw]
  change obs s (d i) * (obs s (P (box W).z) * obs s (bundle I u)) = _
  rw [(mat_fix hg hw).mpr h,← map_mul,unpack hs.1 hu,he]

lemma tuple_eval (hs : s.q.Small I) (hw : good W) {x : ∀ i, Pin s (W i)}
    (hx : Present (obs s) (fun i => val (x i))) (i : I) :
    act (eval W i) (tuple hs x) = x i := by
  rw [tuple,dite_eq_left hx]
  exact tuple_from hs hw x hx.choose_spec.1 hx.choose_spec.2 i

end P751
end

noncomputable section
namespace P751
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
  Conjectures.Bsd.ShaAvArenaV2.ShelfModel Filter GermKit
open Conjectures.Bsd.ShaInitialV2 W2 Conjectures.Bsd.ErXtrClean
open scoped Classical
universe u v w
variable {α : Type u} {β : Type v} {γ : Type w} {I J : Obj.{0}}
open W2.HX W2.ScaleExt
open W1 (Scale)
variable {H : Scale}
open XTR.EnginePlot XTR.Player XTR.Lab
variable {Q : Probe} {F : Q → Obj.{0}} {j : Stage} {a : Sample → Type}

variable {A B C : Wire H} {W : I → Wire H} {s : Obs H}

def d0 : M := d (std false)
def d1 : M := d (std true)
def e0 : M := e (std false)
def e1 : M := e (std true)
lemma nebit : (std false : Hy Bool) ≠ std true := by
  intro h
  exact Bool.false_ne_true (gc_inj _ (congrArg (germEquiv _) h))
lemma d00 : d0 * e0 = 1 := (de (smallFixed Bool).finite _ _).trans (ite_eq_left rfl)
lemma d11 : d1 * e1 = 1 := (de (smallFixed Bool).finite _ _).trans (ite_eq_left rfl)
lemma d01 : d0 * e1 = 0 := (de (smallFixed Bool).finite _ _).trans (ite_eq_right nebit)
lemma d10 : d1 * e0 = 0 := (de (smallFixed Bool).finite _ _).trans (ite_eq_right nebit.symm)

def pairM (A B : Wire H) := e0 * P A.z * d0 + e1 * P B.z * d1

lemma pair_bound (A B : Wire H) : fin (pairM A B) ∧ H.Mod (rk (pairM A B)) := by
  have h (U : Wire H) (l r : M) : fin (l * P U.z * r) ∧ rk (l * P U.z * r) ≤ dim U.z := by
    have h := rk_l l _ (finP U.z)
    have k := rk_r _ r h.1
    rw [← rkP]; exact ⟨k.1,k.2.trans h.2⟩
  have ha := h A e0 d0
  have hb := h B e1 d1
  have hc := rk_add _ _ ha.1 hb.1
  exact ⟨hc.1,mod_le (mod_add A.mod B.mod) (rk_nonneg _) (hc.2.trans (add_le_add ha.2 hb.2))⟩

def pair (A B : Wire H) : Wire H :=
  ⟨spaceOf (pairM A B),by
    rw [spaceDim _ (pair_bound A B).1]
    exact (pair_bound A B).2⟩

lemma pair0 (A B : Wire H) : d0 * pairM A B = P A.z * d0 := by
  simp only [pairM,mul_add,← mul_assoc,d00,d01,zero_mul,one_mul,add_zero]
lemma pair1 (A B : Wire H) : d1 * pairM A B = P B.z * d1 := by
  simp only [pairM,mul_add,← mul_assoc,d11,d10,zero_mul,one_mul,zero_add]
lemma pair_e0 (A B : Wire H) : pairM A B * e0 = e0 * P A.z := by
  simp only [pairM,add_mul,mul_assoc,d00,d10,mul_zero,mul_one,add_zero]
lemma pair_e1 (A B : Wire H) : pairM A B * e1 = e1 * P B.z := by
  simp only [pairM,add_mul,mul_assoc,d11,d01,mul_zero,mul_one,zero_add]
lemma pair_sub {D : Wire H} (a : P A.z * P C.z = P C.z) (b : P B.z * P D.z = P D.z) :
    pairM A B * pairM C D = pairM C D := by
  conv_lhs => rhs; unfold pairM
  rw [mul_add,← mul_assoc,← mul_assoc,← mul_assoc (pairM A B) (e1 * _),← mul_assoc (pairM A B) e1,
    pair_e0,pair_e1,mul_assoc e0,mul_assoc e1,a,b]
  rfl
lemma pair_l (A B : Wire H) : P (pair A B).z * pairM A B = pairM A B :=
  spaceFix _ (pair_bound A B).1
lemma pair_r (A B : Wire H) : pairM A B * P (pair A B).z = P (pair A B).z :=
  fixSpace _ (pair_bound A B).1 (pair_sub (idem _) (idem _))

def fst (A B : Wire H) : Hom (pair A B) A :=
  ⟨d0 * P (pair A B).z,by rw [mul_assoc,idem],
    by rw [← mul_assoc,← pair0 A B,mul_assoc,pair_r]⟩
def snd (A B : Wire H) : Hom (pair A B) B :=
  ⟨d1 * P (pair A B).z,by rw [mul_assoc,idem],
    by rw [← mul_assoc,← pair1 A B,mul_assoc,pair_r]⟩
def inl (A B : Wire H) : Hom A (pair A B) :=
  ⟨e0 * P A.z,by rw [mul_assoc,idem],by rw [← pair_e0 A B,← mul_assoc,pair_l]⟩
def inr (A B : Wire H) : Hom B (pair A B) :=
  ⟨e1 * P B.z,by rw [mul_assoc,idem],by rw [← pair_e1 A B,← mul_assoc,pair_l]⟩

def couple (x : Hom C A) (y : Hom C B) : Hom C (pair A B) := comp (inl A B) x + comp (inr A B) y

lemma c0 (x : Hom C (pair A B)) : (comp (fst A B) x).val = d0 * x.val := by
  change d0 * P (pair A B).z * x.val = _
  rw [mul_assoc,x.property.2]
lemma c1 (x : Hom C (pair A B)) : (comp (snd A B) x).val = d1 * x.val := by
  change d1 * P (pair A B).z * x.val = _
  rw [mul_assoc,x.property.2]

lemma pair_total (A B : Wire H) : comp (inl A B) (fst A B) + comp (inr A B) (snd A B) =
    id (pair A B) := by
  apply Subtype.ext
  change e0 * P A.z * (d0 * P (pair A B).z) + e1 * P B.z * (d1 * P (pair A B).z) = P (pair A B).z
  simpa only [pairM,add_mul,mul_assoc] using pair_r A B

lemma couple_0 (x : Hom C A) (y : Hom C B) : comp (fst A B) (couple x y) = x := by
  apply Subtype.ext
  rw [c0]
  change d0 * (e0 * P A.z * x.val + e1 * P B.z * y.val) = _
  simp only [mul_add,← mul_assoc,d00,d01,zero_mul,one_mul,add_zero,x.property.2]
lemma couple_1 (x : Hom C A) (y : Hom C B) : comp (snd A B) (couple x y) = y := by
  apply Subtype.ext
  rw [c1]
  change d1 * (e0 * P A.z * x.val + e1 * P B.z * y.val) = _
  simp only [mul_add,← mul_assoc,d11,d10,zero_mul,one_mul,zero_add,y.property.2]

def prodZ (U : Zone A) (Y : Zone B) : Zone (pair A B) := by
  let X := subwire U
  let W := subwire Y
  have h : pairM A B * pairM X W = pairM X W := pair_sub U.sub Y.sub
  have k : P (pair A B).z * pairM X W = pairM X W := by
    rw [← h,← mul_assoc,pair_l]
  exact ⟨(pair X W).z,by rw [← pair_r X W,← mul_assoc,k]⟩

lemma pair_mem (U : Zone A) (Y : Zone B) (z : Pin s (pair A B)) :
    z ∈ repr s (prodZ U Y) ↔ act (fst A B) z ∈ repr s U ∧ act (snd A B) z ∈ repr s Y := by
  let X := subwire U
  let W := subwire Y
  have h0 : val (act (fst A B) z) = obs s d0 * val z := by
    change obs s (d0 * P (pair A B).z) * val z = _
    rw [map_mul,mul_assoc,pin_fix]
  have h1 : val (act (snd A B) z) = obs s d1 * val z := by
    change obs s (d1 * P (pair A B).z) * val z = _
    rw [map_mul,mul_assoc,pin_fix]
  have hz : obs s (pairM A B)*val z = val z := by
    rw [← pin_fix z,← mul_assoc,← map_mul,pair_r]
  rw [mem,mem,mem,h0,h1]
  change obs s (P (pair X W).z)*val z = val z ↔ _
  constructor
  · intro h
    have hh : obs s (pairM X W)*val z = val z := by rw [← h,← mul_assoc,← map_mul,pair_r]
    constructor
    · have h := congrArg (obs s d0 * ·) hh
      rw [← mul_assoc,← map_mul,pair0,map_mul,mul_assoc] at h
      exact h
    · have h := congrArg (obs s d1 * ·) hh
      rw [← mul_assoc,← map_mul,pair1,map_mul,mul_assoc] at h
      exact h
  · rintro ⟨l,r⟩
    have h : obs s (pairM X W)*val z = val z := by
      simp only [pairM,map_mul,map_add,add_mul,mul_assoc] at hz ⊢
      change obs s (P X.z) * _ = _ at l
      change obs s (P W.z) * _ = _ at r
      rw [l,r]
      have a : obs s (P A.z) * (obs s d0 * val z) = obs s d0 * val z := by
        rw [← h0]; exact pin_fix _
      have b : obs s (P B.z) * (obs s d1 * val z) = obs s d1 * val z := by
        rw [← h1]; exact pin_fix _
      rwa [a,b] at hz
    rw [← h,← mul_assoc,← map_mul,pair_l]

lemma legs0 (A B : Wire H) : comp (fst A B) (inl A B) = id A := by
  apply Subtype.ext; rw [c0]; change d0 * (e0*P A.z) = P A.z; rw [← mul_assoc,d00,one_mul]
lemma legs1 (A B : Wire H) : comp (snd A B) (inr A B) = id B := by
  apply Subtype.ext; rw [c1]; change d1 * (e1*P B.z) = P B.z; rw [← mul_assoc,d11,one_mul]
lemma legs01 (A B : Wire H) : comp (fst A B) (inr A B) = 0 := by
  apply Subtype.ext; rw [c0]; change d0 * (e1*P B.z) = 0; rw [← mul_assoc,d01,zero_mul]
lemma legs10 (A B : Wire H) : comp (snd A B) (inl A B) = 0 := by
  apply Subtype.ext; rw [c1]; change d1 * (e0*P A.z) = 0; rw [← mul_assoc,d10,zero_mul]
end P751
end

noncomputable section
namespace P751
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
  Conjectures.Bsd.ShaAvArenaV2.ShelfModel Filter GermKit
open Conjectures.Bsd.ShaInitialV2 W2 Conjectures.Bsd.ErXtrClean
open scoped Classical
universe u v w
variable {α : Type u} {β : Type v} {γ : Type w} {I J : Obj.{0}}
open W2.HX W2.ScaleExt
open W1 (Scale)
variable {H : Scale}
open XTR.EnginePlot XTR.Player XTR.Lab
variable {Q : Probe} {F : Q → Obj.{0}} {j : Stage} {a : Sample → Type}

variable {A B C : Wire H} {W : I → Wire H} {s : Obs H}

lemma truth_at {p : IPred I} {i : I} {t : ∀ n, a n → Prop} {v : ∀ n, a n}
    (hp : payload p = pay j t) (hi : payload i = pay j v) :
    Truth (ieval p i) ↔ ∀ᶠ n in base j, t n (v n) := by
  have he := fixedPay (evalPay (fixedTok Prop j) hp hi)
  rw [Truth,he,germ,Equiv.apply_symm_apply]
  change (↑((fun n => t n (v n)) ∘ trim j) : Germ ShelfModel.full Prop) =
    ↑((fun _ => True) ∘ trim Stage.first) ↔ _
  rw [Germ.coe_eq]
  change (∀ᶠ n in base j, t n (v n) = True) ↔ _
  simp

lemma empty_no (i : I) : ¬ Truth (ieval (Knobs.emptyIPred I) i) := by
  let j := (obj_single_tok I).choose
  let a := (obj_single_tok I).choose_spec.choose
  have ha : I.token = g j a := (obj_single_tok I).choose_spec.choose_spec
  have hp : payload (Knobs.emptyIPred I) = pay j (fun k (_ : a k) => False) := by
    exact payFrom _ _
  obtain ⟨r,v,hv⟩ := exists_pay ((tok_payload i).trans ha)
  rw [truth_at (payAt hp r) hv.symm]
  exact fun h => h.exists.choose_spec

lemma full_yes (i : I) : Truth (ieval (Knobs.fullIPred I) i) := by
  let j := (obj_single_tok I).choose
  let a := (obj_single_tok I).choose_spec.choose
  have ha : I.token = g j a := (obj_single_tok I).choose_spec.choose_spec
  have hp : payload (Knobs.fullIPred I) = pay j (fun k (_ : a k) => True) := by
    exact payFrom _ _
  obtain ⟨r,v,hv⟩ := exists_pay ((tok_payload i).trans ha)
  rw [truth_at (payAt hp r) hv.symm]
  simp

lemma plus_yes (p : IPred I) (i k : I) :
    Truth (ieval (Knobs.plusIPred i p) k) ↔ k = i ∨ Truth (ieval p k) := by
  let j := (obj_single_tok I).choose
  let a := (obj_single_tok I).choose_spec.choose
  have ha : I.token = g j a := (obj_single_tok I).choose_spec.choose_spec
  let vi := exists_pay ((tok_payload i).trans ha)
  let r := vi.choose
  let v := vi.choose_spec.choose
  have hv : payload i = pay r.stage v := vi.choose_spec.choose_spec.symm
  have ha' := atStage ha r
  have hp : (IPred I).token = g r.stage (fun m => a (r m) → Prop) :=
    arrTok ha' (fixedTok _ _)
  let pt := exists_pay ((tok_payload p).trans hp)
  let b := pt.choose
  let t := pt.choose_spec.choose
  have ht : payload p = pay b.stage t := pt.choose_spec.choose_spec.symm
  have he : payload (Knobs.plusIPred i p) =
      pay b.stage (fun m (x : a (r (b m))) => x = v (b m) ∨ t m x) := payFrom _ _
  obtain ⟨l,w,hw⟩ := exists_pay ((tok_payload k).trans (atStage ha' b))
  rw [truth_at (payAt he l) hw.symm,truth_at (payAt ht l) hw.symm,
    ← payload_inj.eq_iff,← hw,payAt (payAt hv b) l,pay_eq]
  exact Ultrafilter.eventually_or

def mask (p : IPred I) (i : I) : M := if Truth (ieval p i) then 1 else 0
lemma maskCode (p : IPred I) : Coded (fun i => mask p i) := by
  unfold Coded mask
  simp only [apply_ite]
  exact Enc.patch p (Enc.const _ _) (Enc.const _ _)
def subtotal (A : Wire H) (p : IPred I) : Hom (box (fun _ : I => A)) A :=
  rect _ _ (gather I (mask p))

lemma sub_single (hi : H.Small I) (A : Wire H) (p : IPred I) (i : I) :
    (subtotal A p).val * (single (fun _ : I => A) i).val =
      if Truth (ieval p i) then P A.z else 0 := by
  let W := fun _ : I => A
  change P A.z * gather I (mask p) * P (box W).z * (single W i).val = _
  rw [mul_assoc (P A.z * _),(single W i).property.2,single_eq hi (const_good _ _),
    ← mul_assoc, mul_assoc (P A.z),send hi.1 (maskCode p)]
  unfold mask
  split <;> simp only [mul_zero,zero_mul,mul_one,idem]

lemma ext_out' (hi : H.Small I) (hw : good W) {x y : Hom (box W) A}
    (h : ∀ i, x.val * (single W i).val = y.val * (single W i).val) : x=y :=
  Subtype.ext (ext_out hi hw x.property.1 y.property.1 h)

lemma sub_empty (hi : H.Small I) (A : Wire H) : subtotal A (Knobs.emptyIPred I) = 0 := by
  apply ext_out' hi (const_good A I)
  intro i
  rw [sub_single hi,ite_eq_right (empty_no i)]
  exact (zero_mul _).symm

lemma sub_plus (hi : H.Small I) (A : Wire H) {p : IPred I} {i : I}
    (hp : ¬ Truth (ieval p i)) :
    subtotal A (Knobs.plusIPred i p) = eval (fun _ : I => A) i + subtotal A p := by
  apply ext_out' hi (const_good A I)
  intro k
  rw [AddSubgroup.coe_add,add_mul,sub_single hi,sub_single hi,eval_single hi (const_good A I),plus_yes]
  by_cases h : i=k
  · subst k; simp [hp]
  · simp [h,Ne.symm h]

lemma codiag_single (hi : H.Small I) (A : Wire H) (i : I) :
    comp (subtotal A (Knobs.fullIPred I)) (single (fun _ : I => A) i) = id A :=
  Subtype.ext ((sub_single hi A _ i).trans (ite_eq_left (full_yes i)))

lemma comp_sum (hi : H.Small I) (f : Hom A B) :
    comp f (subtotal A (Knobs.fullIPred I)) =
      comp (subtotal B (Knobs.fullIPred I))
        (tup (W:=fun _ : I => B) (fun i => comp f (eval (fun _ : I => A) i))) := by
  let X := fun _ : I => A
  let Y := fun _ : I => B
  let u := fun i => comp f (eval X i)
  let v := tup u
  let p := Knobs.fullIPred I
  have hc : Coded (fun i => (u i).val) := by
    change Coded (fun i => f.val * (eval X i).val)
    have he (i : I) : (eval X i).val = d i * P (box X).z := eval_eq hi (const_good A I) i
    simp only [he]
    exact (Coded.const _ _).mul ((dc I).mul (Coded.const _ _))
  have hv (k : I) : v.val * (single X k).val = (single Y k).val * f.val := by
    unfold v
    rw [tup_eq hi (const_good B I) hc]
    rw [bundle,← (total_dist _ ((ec I).mul hc) _).2]
    rw [total_single (((ec I).mul hc).mul (Coded.const _ _)) k _ hi.1]
    · change (e k * (f.val * (eval X k).val)) * (single X k).val = _
      rw [mul_assoc,mul_assoc,eval_single hi (const_good A I),ite_eq_left rfl,
        single_eq hi (const_good B I)]
      change e k * (f.val * P A.z) = e k * P B.z * f.val
      rw [f.property.1,mul_assoc,f.property.2]
    · intro l hl
      change (e l * (f.val * (eval X l).val)) * (single X k).val = _
      rw [mul_assoc,mul_assoc,eval_single hi (const_good A I),ite_eq_right hl,mul_zero,mul_zero]
  apply ext_out' hi (const_good A I)
  intro k
  change f.val * (subtotal A p).val * (single X k).val =
    (subtotal B p).val * v.val * (single X k).val
  rw [mul_assoc,mul_assoc,hv,← mul_assoc (subtotal B p).val,
    sub_single hi,sub_single hi,ite_eq_left (full_yes k),ite_eq_left (full_yes k),
    f.property.1,f.property.2]
end P751
end

noncomputable section
namespace P751
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
  Conjectures.Bsd.ShaAvArenaV2.ShelfModel Filter GermKit
open Conjectures.Bsd.ShaInitialV2 W2 Conjectures.Bsd.ErXtrClean
open scoped Classical
universe u v w
variable {α : Type u} {β : Type v} {γ : Type w} {I J : Obj.{0}}
open W2.HX W2.ScaleExt
open W1 (Scale)
variable {H : Scale}
open XTR.EnginePlot XTR.Player XTR.Lab
variable {Q : Probe} {F : Q → Obj.{0}} {j : Stage} {a : Sample → Type}

variable {A B C : Wire H} {W : I → Wire H} {s : Obs H}

def knobs (H : Scale) : Knobs where
  Wire := Wire H
  Arr := Hom
  ar := H.Small
  wireSpace := wires
  arrSpace := arrows
  wireLaw := wireLaw
  arrLaw := arrLaw
  allWire := allWire
  allArr := allArr
  group := fun A B => inferInstanceAs (AddCommGroup (Hom A B))
  prodCore := pair
  idCore := id
  compCore := comp
  pairCore := couple
  fstCore := fst
  sndCore := snd
  inlCore := inl
  inrCore := inr
  piCore := box
  tupleCore := tup
  evalCore := eval
  diagCore := diag
  singleCore := single
  subtotalCore := subtotal

lemma ok {H : Scale} (a : (knobs H).Ar I) : H.Small I := a.size
lemma diag_ok (hi : H.Small I) (A : Wire H) (i : I) :
    comp (eval (fun _ : I => A) i) (diag I A) = id A :=
  eval_tup hi (const_good A I) (f:=fun _ => id A) (Coded.const I _) i

theorem coherent (H : Scale) : (knobs H).Coherent where
  fst_inl := legs0
  fst_inr := legs01
  snd_inl := legs10
  snd_inr := legs1
  sum_id := pair_total
  fst_pair := couple_0
  snd_pair := couple_1
  eval_diag := fun {_} a A i => diag_ok (ok a) A i
  subtotal_empty := fun {_} a {_} => sub_empty (ok a) _
  subtotal_plus := fun {_} a A {_ _} h => sub_plus (ok a) A h
  eval_tuple := fun {_} a {_ W f i} h k =>
    eval_tup (ok a) (W:=W) (f:=f) (good_of (ok a) h) (arr_of (ok a) k) i
  eval_single_self := by
    intro I a W i hw
    exact Subtype.ext ((eval_single (ok a) (W:=W) (good_of (ok a) hw) i i).trans
      (ite_eq_left rfl))
  eval_single_of_ne := by
    intro I a W i j h hw
    exact Subtype.ext ((eval_single (ok a) (W:=W) (good_of (ok a) hw) j i).trans
      (ite_eq_right h))
  codiag_single := fun {_} a A i => codiag_single (ok a) A i
  comp_codiag := fun {_} a {_ _} f => comp_sum (ok a) f

def sig (H : Scale) : Sig H where
  toKnobs := knobs H
  coherent := coherent H
  arity := fun h => ⟨h⟩

lemma appD_eq (p : IPred I) (k : I) :
    payload (ieval p k) = G.map₂ (appD Prop) (payload p) (payload k) := by
  obtain ⟨j,a,ha⟩ := obj_single_tok I
  obtain ⟨r,t,ht⟩ := exists_pay ((tok_payload p).trans (arrTok ha (fixedTok _ _)))
  obtain ⟨l,v,hv⟩ := exists_pay ((tok_payload k).trans (atStage ha r))
  have hp := payAt ht.symm l
  rw [evalPay (fixedTok Prop _) hp hv.symm,hp,← hv]
  simp [pay,G.map₂_g,appD]

lemma maskAt {p : ∀ q, IPred (F q)} {k : ∀ q, F q}
    (hp : Enc (I:=Q.obj) (fun q => payload (p q))) (hk : Enc (I:=Q.obj) (fun q => payload (k q))) :
    Coded (I:=Q.obj) (fun q => mask (p q) (k q)) := by
  let a := germEquiv E 1
  let b := germEquiv E 0
  have h := ((hp.map₂ hk (appD Prop)).map decode).map₂
    ((Enc.const Q.obj a).map₂ (Enc.const Q.obj b) Prod.mk) (fun t v => if t then v.1 else v.2)
  unfold Coded mask
  simpa only [← appD_eq,dtruth,iteG,apply_ite] using h

end P751
end

noncomputable section
namespace P751
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
  Conjectures.Bsd.ShaAvArenaV2.ShelfModel Filter GermKit
open Conjectures.Bsd.ShaInitialV2 W2 Conjectures.Bsd.ErXtrClean
open scoped Classical
universe u v w
variable {α : Type u} {β : Type v} {γ : Type w} {I J : Obj.{0}}
open W2.HX W2.ScaleExt
open W1 (Scale)
variable {H : Scale}
open XTR.EnginePlot XTR.Player XTR.Lab
variable {Q : Probe} {F : Q → Obj.{0}} {j : Stage} {a : Sample → Type}

variable {A B C : Wire H} {W : I → Wire H} {s : Obs H}


def Rows {α : Type} (z : ∀ p, F p → Hy α) :=
  ∀ (L : Probe) (u : Arr L.obj Q.obj) (k : ∀ q, F (ieval u q)),
      BoxedU (P:=L) (I:=fun q => F (ieval u q)) k →
      Coded (I:=L.obj) (fun q => z (ieval u q) (k q))

variable {W' : ∀ p, F p → Wire H}
lemma rwires (h : Row (P:=Q) (I:=F) W') :
    Rows (Q:=Q) (F:=F) (fun p i => (W' p i).z) :=
  fun L u k hk => iidPlot.mp (h L u k hk)
lemma rzones {U : ∀ p i, Zone (W' p i)} (h : Row (P:=Q) (I:=F) U) :
    Rows (Q:=Q) (F:=F) (fun p i => (U p i).z) :=
  fun L u k hk => iidPlot.mp (h L u k hk)
lemma rarrows {B : Q → Wire H} {f : ∀ p i, Hom (B p) (W' p i)} (h : Row (P:=Q) (I:=F) f) :
    Rows (Q:=Q) (F:=F) (fun p i => (f p i).val) :=
  fun L u k hk => iidPlot.mp (h L u k hk)

variable (h : IndexPlot F) (sm : ∀ p, H.Small (F p))
include h sm

lemma Rows.each {α : Type} {z : ∀ p, F p → Hy α} (hz : Rows (Q:=Q) (F:=F) z) (p : Q) :
    Coded (z p) := by
  obtain ⟨c,_,he⟩ := regroup h sm (fun a : Hy α => a) z
      (fun L u k hk => iidPlot.mpr (hz L u k hk))
  have e : (fun i : F p => get (c p) i) = z p := funext (he p)
  rw [← e]
  exact get_code _ _

lemma mcoded {z : ∀ p, F p → Z} (hz : Rows (Q:=Q) (F:=F) z) :
    Coded (I:=Q.obj) (fun p => matrix (F p) (z p)) := by
  unfold matrix bundle
  apply totalRow h sm
  intro L u k hk
  have hx := encData hk.1
  let T := fun q => F (ieval u q)
  have hc (f : Dyn → E) := readCode (J:=L.obj) (F:=T) (k:=k) f hx
  exact (hc (fun a => (Std.split a).2)).mul ((hz L u k hk).proj.mul (hc (fun a => (Std.split a).1)))

lemma bcoded (hw : Row (P:=Q) (I:=F) W') :
    Coded (I:=Q.obj) (fun p => (box (W' p)).z) := by
  have ha := rwires hw
  have he (p : Q) : (box (W' p)).z = spaceOf (mat (W' p)) :=
    box_eq (sm p) (Rows.each h sm ha p)
  simp only [he]
  exact (mcoded h sm ha).map part

lemma bzone {U : ∀ p i, Zone (W' p i)} (hw : Row (P:=Q) (I:=F) W')
    (hu : Row (P:=Q) (I:=F) U) :
    Coded (I:=Q.obj) (fun p => (piZone (sm p) (U p)).z) := by
  have ha := rwires hw
  have hb := rzones hu
  have he (p : Q) : (piZone (sm p) (U p)).z = spaceOf (matrix (F p) (fun i => (U p i).z)) := by
    have hh := Rows.each h sm hb p
    rw [piZone_eq (sm p) (Rows.each h sm ha p) hh]
    exact box_eq (sm p) hh
  simp only [he]
  exact (mcoded h sm hb).map part

lemma bcBundle {x : ∀ p, F p → M} (hx : Rows (Q:=Q) (F:=F) x) :
    Coded (I:=Q.obj) (fun p => bundle (F p) (x p)) := by
  unfold bundle
  apply totalRow h sm
  intro L u k hk
  exact (readCode (F:=fun q => F (ieval u q)) (k:=k) (fun a => (Std.split a).2)
    (encData hk.1)).mul (hx L u k hk)

lemma bpin {x : ∀ p i, Pin s (W' p i)} (hs : ∀ p, s.q.Small (F p))
    (hw : Row (P:=Q) (I:=F) W') (hx : Row (P:=Q) (I:=F) x) :
    Plot (I:=Q) (fun p => tuple (hs p) (x p)) := by
  have ha := rwires hw
  obtain ⟨c,hc,he⟩ := regroup h sm (obs s) (fun p i => val (x p i))
      (fun L u k hk => hx L u k hk)
  let z p (i : F p) := get (c p) i
  have hz : Rows (Q:=Q) (F:=F) z := by
    intro L u k hk
    unfold Coded z get
    simp only [Equiv.apply_symm_apply]
    exact (hc.reidx u).app (encData hk.1)
  refine (pinPlot _).mpr ⟨_,(bcoded h sm hw).proj.mul (bcBundle h sm hz),fun p => ?_⟩
  have gw : good (W' p) := Rows.each h sm ha p
  have q : tuple (hs p) (x p) =
      castPin s (box (W' p)) (obs s (bundle (F p) (z p))) := by
    apply unique (hs p) gw
    intro i
    rw [tuple_eval (hs p) gw (x:=x p) ⟨z p,get_code _ _,he p⟩,
      tuple_from (hs p) gw (x p) (get_code _ (c p)) (he p)]
  change obs s (P (box (W' p)).z * bundle (F p) (z p)) = val (tuple (hs p) (x p))
  rw [map_mul,q]
  rfl

lemma bsub {p : ∀ q, IPred (F q)}
    (hp : BoxedU (P:=Q) (I:=fun q => IPred (F q)) p) :
    Coded (I:=Q.obj) (fun q => gather (F q) (mask (p q))) := by
  unfold gather
  apply totalRow h sm
  intro L u k hk
  exact (maskAt (Q:=L) (F:=fun q => F (ieval u q)) (p:=fun q => p (ieval u q)) (k:=k)
    ((encData hp.1).reidx u) (encData hk.1)).mul
    (readCode (F:=fun q => F (ieval u q)) (k:=k) (fun a => (Std.split a).1) (encData hk.1))
end P751
end

noncomputable section
namespace P751
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
  Conjectures.Bsd.ShaAvArenaV2.ShelfModel Filter GermKit
open Conjectures.Bsd.ShaInitialV2 W2 Conjectures.Bsd.ErXtrClean
open scoped Classical
universe u v w
variable {α : Type u} {β : Type v} {γ : Type w} {I J : Obj.{0}}
open W2.HX W2.ScaleExt
open W1 (Scale)
variable {H : Scale}
open XTR.EnginePlot XTR.Player XTR.Lab
variable {Q : Probe} {F : Q → Obj.{0}} {j : Stage} {a : Sample → Type}

variable {A B C : Wire H} {W : I → Wire H} {s : Obs H}

lemma constRow {A : Q → Wire H} (F : Q → Obj.{0}) (h : Plot A) :
    Row (P:=Q) (I:=F) (fun p _ => A p) :=
  fun _ u _ _ => iidPlot.mpr (((wirePlot _).mp h).pull u)

lemma pairCode {A B : Q → Wire H}
    (ha : Coded (I:=Q.obj) (fun i => (A i).z)) (hb : Coded (I:=Q.obj) (fun i => (B i).z)) :
    Coded (I:=Q.obj) (fun i => (pair (A i) (B i)).z) := by
  have f {X : Q → Wire H} (hx : Coded (I:=Q.obj) (fun i => (X i).z)) (l r : M) :=
    ((Coded.const _ l).mul hx.proj).mul (Coded.const _ r)
  exact ((f (X:=A) ha e0 d0).add (f (X:=B) hb e1 d1)).map part

lemma codeOf {A : Q → Wire H} (h : Plot A) : Coded (I:=Q.obj) (fun i => (A i).z) :=
  iidPlot.mp h
lemma coding {A B : Q → Wire H} {f : ∀ i, Hom (A i) (B i)} (h : Plot f) :
    Coded (I:=Q.obj) (fun i => (f i).val) := iidPlot.mp h

lemma legalCouple {A B C : Q → Wire H}
    {x : ∀ i, Hom (C i) (A i)} {y : ∀ i, Hom (C i) (B i)}
    (ha : Plot A) (hb : Plot B) (hx : Plot x) (hy : Plot y) :
    Plot (I:=Q) (fun p => couple (x p) (y p)) := by
  exact iidPlot.mpr ((((Coded.const Q.obj e0).mul (codeOf ha).proj).mul (coding hx)).add
    (((Coded.const Q.obj e1).mul (codeOf hb).proj).mul (coding hy)))

lemma codeRect {A B : Q → Wire H} {x : Q → M}
    (ha : Coded (I:=Q.obj) (fun i => (A i).z)) (hb : Coded (I:=Q.obj) (fun i => (B i).z))
    (hx : Coded (I:=Q.obj) x) : Plot (I:=Q) (fun p => rect (A p) (B p) (x p)) :=
  iidPlot.mpr ((hb.proj.mul hx).mul ha.proj)

lemma rowSelect {W : ∀ p, F p → Wire H} (hw : Row (P:=Q) (I:=F) W)
    {k : ∀ q, F q} (hk : BoxedU (P:=Q) (I:=F) k) :
    Coded (I:=Q.obj) (fun p => (W p (k p)).z) := by
  have hs := (rwires hw) Q
  have hh : ∀ u : Q → Q, IsInternal (A:=Q.obj) (B:=Q.obj) u →
      ∀ k : ∀ p, F (u p), BoxedU (P:=Q) (I:=fun p => F (u p)) k →
        Coded (I:=Q.obj) (fun p => (W (u p) (k p)).z) := by
    rintro u ⟨u,rfl⟩ k h
    exact hs u k h
  exact hh (fun x => x) (internalId Q.obj) k hk

lemma diagCode {A : Q → Wire H} (hi : IndexPlot F) (hs : ∀ p, H.Small (F p)) (ha : Plot A) :
    Plot (I:=Q) (fun p => diag (F p) (A p)) := by
  have hh := bcoded hi hs (constRow F ha)
  refine codeRect (A:=A) (B:=fun p => box (fun _ : F p => A p))
    (x:=fun p => bundle (F p) (fun _ => P (A p).z)) (codeOf ha) hh ?_
  exact bcBundle hi hs (fun _ u _ _ => (codeOf ha).proj.pull u)

lemma wrapCoherent (H : Scale) : XTR.EnginePlot.Coherent (knobs H) where
  legal_zero := fun {P _ _} _ _ => iidPlot.mpr (Coded.const P.obj (0 : M))
  legal_hadd := fun {P A B f g} _ _ hf hg =>
    iidPlot.mpr ((coding (Q:=P) (A:=A) (B:=B) (f:=f) hf).add
      (coding (Q:=P) (A:=A) (B:=B) (f:=g) hg))
  legal_neg := fun {P A B f} _ _ hf =>
    iidPlot.mpr ((coding (Q:=P) (A:=A) (B:=B) (f:=f) hf).map Neg.neg)
  legal_hsub := fun {P A B f g} _ _ hf hg =>
    iidPlot.mpr ((coding (Q:=P) (A:=A) (B:=B) (f:=f) hf).sub
      (coding (Q:=P) (A:=A) (B:=B) (f:=g) hg))
  legal_prod := fun {P A B} ha hb =>
    iidPlot.mpr (pairCode (Q:=P) (A:=A) (B:=B) (iidPlot.mp ha) (iidPlot.mp hb))
  legal_id := fun {P A} ha => iidPlot.mpr (codeOf (Q:=P) (A:=A) ha).proj
  legal_comp := fun {P A B D g f} _ _ _ hg hf =>
    iidPlot.mpr ((coding (Q:=P) (A:=B) (B:=D) (f:=g) hg).mul
      (coding (Q:=P) (A:=A) (B:=B) (f:=f) hf))
  legal_pair := fun {P A B D f g} ha hb _ hf hg =>
    legalCouple (Q:=P) (A:=A) (B:=B) (C:=D) (x:=f) (y:=g) ha hb hf hg
  legal_fst := fun {P A B} ha hb => iidPlot.mpr ((Coded.const P.obj d0).mul
    (pairCode (Q:=P) (A:=A) (B:=B) (iidPlot.mp ha) (iidPlot.mp hb)).proj)
  legal_snd := fun {P A B} ha hb => iidPlot.mpr ((Coded.const P.obj d1).mul
    (pairCode (Q:=P) (A:=A) (B:=B) (iidPlot.mp ha) (iidPlot.mp hb)).proj)
  legal_inl := fun {P A _B} ha _ => iidPlot.mpr ((Coded.const P.obj e0).mul
    (codeOf (Q:=P) (A:=A) ha).proj)
  legal_inr := fun {P _A B} _ hb => iidPlot.mpr ((Coded.const P.obj e1).mul
    (codeOf (Q:=P) (A:=B) hb).proj)
  legal_pi := fun {P I A} hi hs hw =>
    iidPlot.mpr (bcoded (Q:=P) (F:=I) (W':=A) hi (fun p => ok (hs p)) hw)
  legal_tuple := fun {P B I A f} hb hi hs hw hf =>
    codeRect (Q:=P) (A:=B) (B:=fun p => box (A p)) (x:=fun p => bundle (I p) (fun i => (f p i).val))
      (iidPlot.mp hb) (bcoded (W':=A) hi (fun p => ok (hs p)) hw)
      (bcBundle hi (fun p => ok (hs p)) (rarrows (B:=B) (W':=A) (f:=f) hf))
  legal_eval := fun {P I A k} hi hs hw hk =>
    codeRect (Q:=P) (A:=fun p => box (A p)) (B:=fun p => A p (k p)) (x:=fun p => d (k p))
      (bcoded (W':=A) hi (fun p => ok (hs p)) hw) (rowSelect (W:=A) hw hk)
      (readCode (F:=I) (k:=k) (fun a => (Std.split a).1) (encData hk.1))
  legal_diag := fun {P I A} hi hs ha =>
    diagCode (Q:=P) (F:=I) (A:=A) hi (fun p => ok (hs p)) ha
  legal_single := fun {P I A k} hi hs hw hk =>
    codeRect (Q:=P) (B:=fun p => box (A p)) (A:=fun p => A p (k p)) (x:=fun p => e (k p))
      (rowSelect (W:=A) hw hk) (bcoded (W':=A) hi (fun p => ok (hs p)) hw)
      (readCode (F:=I) (k:=k) (fun a => (Std.split a).2) (encData hk.1))
  legal_subtotal := fun {P I A b} hi hs ha hb =>
    codeRect (Q:=P) (A:=fun p => box (fun _ : I p => A p)) (B:=A)
      (x:=fun p => gather (I p) (mask (b p)))
      (bcoded hi (fun p => ok (hs p)) (constRow (Q:=P) (A:=A) I ha))
      (iidPlot.mp ha) (bsub hi (fun p => ok (hs p)) hb)

end P751
end

noncomputable section
namespace P751
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
  Conjectures.Bsd.ShaAvArenaV2.ShelfModel Filter GermKit
open Conjectures.Bsd.ShaInitialV2 W2 Conjectures.Bsd.ErXtrClean
open scoped Classical
universe u v w
variable {α : Type u} {β : Type v} {γ : Type w} {I J : Obj.{0}}
open W2.HX W2.ScaleExt
open W1 (Scale)
variable {H : Scale}
open XTR.EnginePlot XTR.Player XTR.Lab
variable {Q : Probe} {F : Q → Obj.{0}} {j : Stage} {a : Sample → Type}

variable {A B C : Wire H} {W : I → Wire H} {s : Obs H}

open Conjectures.Bsd.RcPortalVerbatim.HXGlobal (HXSysGlobal)
open Conjectures.Bsd.R12EngineLift (EngineHxLaws)

def carrier (H : Scale) : HXSysGlobal H (sig H) where
  Pin := Pin
  Zone := Zone
  group := fun s A => inferInstanceAs (AddCommGroup (Pin s (G:=H) A))
  repr := repr
  length := len
  act := act
  act_add := act_add
  act_id := act_id
  act_comp := act_comp
  act_add_map := act_add_map
  ext := ext
  length_mono := len_mono
  detect := detect
  botZone := bot
  imageZone := image
  cutZone := kernel
  prodZone := prodZ
  repr_bot := repr_bot
  repr_image := fun {_ _} U f {_} => repr_image U f
  repr_cut := fun {_ _} U f {_} => repr_cut U f
  repr_prod := fun {_ _} U W {_} => pair_mem U W
  rank_length := rank_length
  pinSpace := pins
  zoneSpace := zones
  pinLaw := pinLaw
  zoneLaw := zoneLaw
  pinAll := allPin
  zoneAll := allZone
  legal_zero := fun s {P} A _ => pinZero (Q:=P) s A
  legal_add := fun s {P} A x y _ hx hy => pinAdd (Q:=P) (s:=s) (A:=A) (x:=x) (y:=y) hx hy
  legal_act := fun s {P} A B f x _ _ hf hx =>
    pinAct (Q:=P) (s:=s) (A:=A) (B:=B) (f:=f) (x:=x) hf hx
  legal_length := fun {P} A U _ hU => legalLen (Q:=P) (A:=A) (U:=U) hU
  legal_botZone := fun {P} _ _ => iidPlot.mpr (Coded.const P.obj zero)
  legal_imageZone := fun {P} A B U f _ _ hU hf => iidPlot.mpr
    (((zonePlot (Q:=P) (A:=A) U).mp hU).map₂ ((arrPlot (Q:=P) (A:=A) (B:=B) f).mp hf) Std.im)
  legal_cutZone := fun {P} A B U f _ _ hU hf => iidPlot.mpr
    (((zonePlot (Q:=P) (A:=A) U).mp hU).map₂ ((arrPlot (Q:=P) (A:=A) (B:=B) f).mp hf) Std.cut)
  legal_prodZone := fun {P} A B U V _ _ hU hV => iidPlot.mpr
    (pairCode (Q:=P) (A:=fun p => subwire (U p)) (B:=fun p => subwire (V p))
      ((zonePlot (Q:=P) (A:=A) U).mp hU) ((zonePlot (Q:=P) (A:=B) V).mp hV))
  lift_image := fun {s P A B U f y} _ _ hU hf hy =>
    liftImage (Q:=P) (s:=s) (A:=A) (B:=B) (U:=U) (f:=f) (y:=y) hU hf hy
  tuple := fun {_ _} hs {_} x => tuple hs x
  piZone := fun {_} hi {_} U => piZone hi U
  legal_tuple := fun {s P I} hi hs {A x} hA hx =>
    bpin (Q:=P) (F:=I) (W':=A) (x:=x) hi (fun p => coarse s (hs p)) hs hA hx
  legal_piZone := fun {P I} hi hs {A U} hA hU =>
    iidPlot.mpr (bzone (Q:=P) (F:=I) (W':=A) (U:=U) hi hs hA hU)
  tuple_eval := fun {s _I} hs {A} hA {x} hx =>
    tuple_eval hs (good_of (coarse s hs) (W:=A) hA)
      (pin_of (coarse s hs) (W:=A) (x:=x) hx)
  tuple_ext := fun {s _I} hs {A} hA => unique hs (good_of (coarse s hs) (W:=A) hA)
  repr_pi := fun {_ _} hs hi {A} hA {U} hU =>
    repr_pi hs hi (good_of hi (W:=A) hA) (zone_of hi (W:=A) (U:=U) hU)

theorem laws (H : Scale) : EngineHxLaws (carrier H) :=
  EngineHxLaws.ofCoherent (wrapCoherent H)

def axis (H : Scale) : (carrier H).Obj where
  wire := line H
  num := full (line H)
  den := bot (line H)
  le := by
    intro s
    change repr s (bot (line H)) ≤ repr s (full (line H))
    rw [repr_bot]; exact bot_le

theorem axis_dim (H : Scale) : (axis H).dim = 1 := normalized H
end P751
end

theorem Conjectures.Bsd.S1P751HxUnitObject :
    (Conjectures.Bsd.R12ArenaStation.HxUnitObjectTask) := by
  let H := Conjectures.Bsd.ErXtrClean.XTR.ledgerD
  exact ⟨H, P751.sig H, P751.carrier H, P751.laws H,
    Conjectures.Bsd.R12ArenaStation.scale_le_refl H, P751.axis H, P751.axis_dim H⟩
