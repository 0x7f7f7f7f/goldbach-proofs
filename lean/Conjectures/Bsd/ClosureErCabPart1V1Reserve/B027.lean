import Conjectures.Bsd.ClosureP03TowerExistence.Cohomology
import Conjectures.Bsd.LfunctionRational.Part65
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.SharedCompound
import Conjectures.Bsd.ClosureErVerbatimHxArchiveW28Reserve
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2

open OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
-- OAI.NumberTheory.EllipticRank.Brief.Def
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Growth

structure Budget where

  seed : (fixed ℕ)

  q : Scale

namespace Budget

def Small (b : Budget) (n : (fixed ℕ)) : Prop := b.q.Mod (hlog (n+1 : (fixed ℝ)))

def Has (b : Budget) {α : Type u} (x : Hy α) : Prop :=
  ∃ n : (fixed ℕ), b.Small n ∧ ∃ f : ℕ → ℕ → ℕ → α, x = (OAI.NumberTheory.RankCircuits.NSA.Lift.map₂ (fun η n => f η.1 η.2 n) (OAI.NumberTheory.RankCircuits.NSA.Lift.map₂ Prod.mk idx b.seed) n)

end Budget

def Brief (b : Budget) {X : Obj.{u}} (x : X) : Prop := b.Has (ibox x)

instance : LE Budget := ⟨fun b c => b.q ≤ c.q ∧ Brief c b.seed⟩

variable {b c : Budget}
variable {α : Type u} {β : Type v} {γ : Type w}
variable {X : Obj.{u}}

namespace Budget
open Filter Lift
theorem le_def : b ≤ c ↔ b.q ≤ c.q ∧ Brief c b.seed := .rfl

theorem small_lt {n k : (fixed ℕ)} (hk : b.q.Mod (hlog k)) (h : n < k) : b.Small n := by
  obtain ⟨j,a,d,hn,hk'⟩ := pair_rep_hy n k
  have x := rep_map Real.log (pa (phnat (α := ℝ) hn) (po j))
  have y := rep_map Real.log (phnat (α := ℝ) hk')
  refine hk.of_between ((ple (pz j) x).mpr ?_) ((ple x y).mpr ?_)
  · exact Eventually.of_forall fun _ => Real.log_nonneg (by simp)
  · refine ((plt hn hk').mp h).mono fun i hi => Real.log_le_log (by positivity) ?_
    exact_mod_cast Nat.succ_le_of_lt hi





theorem small_zero (b : Budget) : b.Small 0 := by
  unfold Small
  have : hlog ((0:(fixed ℕ))+1 : (fixed ℝ)) = 0 := by
    apply ((rep_map Real.log (pa (phnat (α := ℝ) (pz .first)) (po _))).eq_iff (pz _)).mpr
    exact Eventually.of_forall fun _ => by simp
  rw [this]
  exact Scale.mod_zero _

theorem Small.pair {m n : (fixed ℕ)} (hm : b.Small m) (hn : b.Small n) :
    b.Small (OAI.NumberTheory.RankCircuits.NSA.Lift.map₂ (fun m n => m.pair n) m n) := by
  have ltMax : b.Small (max m n) := by
    rcases le_total m n with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  obtain ⟨j,a,d,hm',hn'⟩ := pair_rep_hy m n
  have u := pa (pmax hm' hn') (po j)
  apply small_lt (k := (max m n + 1)^2)
  · have e : hlog (((max m n + 1)^2 : Hy ℕ) : Hy ℝ) =
        2 * hlog ((max m n : Hy ℕ) + 1 : Hy ℝ) := by
      apply ((rep_map Real.log (phnat (α := ℝ) (pnp 2 u))).eq_iff
        (pm (rep_std j (2 : ℝ)) (rep_map Real.log (pa (phnat (α := ℝ) (pmax hm' hn')) (po j))))).mpr
      exact Eventually.of_forall fun _ => by simp [Real.log_pow]
    rw [e]
    exact (b.q.mod_std 2).mul ltMax
  · apply (plt (rep_map₂ Nat.pair hm' hn') (pnp 2 u)).mpr
    exact Eventually.of_forall fun _ => Nat.pair_lt_max_add_one_sq ..








theorem has_seed (b : Budget) : b.Has b.seed :=
  by
    refine ⟨0,small_zero _,fun _ s _ => s,?_⟩
    obtain ⟨j,a,c,i,h⟩ := pair_rep_hy idx b.seed
    exact Rep.unique h (rep_map₂ (fun v (_ : ℕ) => v.2) (rep_map₂ Prod.mk i h) (pz j))
set_option maxHeartbeats 800000 in
theorem Has.map (f : α → β) {x : Hy α} (hx : b.Has x) : b.Has (OAI.NumberTheory.RankCircuits.NSA.Lift.map (fun x => f x) x) := by
  obtain ⟨n,hn,d,rfl⟩ := hx
  refine ⟨n,hn,fun i s t => f (d i s t),?_⟩
  obtain ⟨j,_,_,_,i,h,u⟩ := reps3 idx b.seed n
  have p := rep_map₂ Prod.mk i h
  exact Rep.unique (rep_map f (rep_map₂ (fun v => d v.1 v.2) p u))
    (rep_map₂ (fun v t => f (d v.1 v.2 t)) p u)

theorem Has.map₂ (f : α → β → γ) {x : Hy α} {y : Hy β}
    (hx : b.Has x) (hy : b.Has y) : b.Has (OAI.NumberTheory.RankCircuits.NSA.Lift.map₂ (fun x y => f x y) x y) := by
  obtain ⟨m,hm,d,rfl⟩ := hx
  obtain ⟨n,hn,e,rfl⟩ := hy
  refine ⟨_,hm.pair hn,fun i s t => f (d i s t.unpair.1) (e i s t.unpair.2),?_⟩
  obtain ⟨j,_,_,_,i,h,u⟩ := reps3 idx b.seed m
  obtain ⟨r,_,v⟩ := (rep_std j ℕ).exists_rep n
  have p := rep_map₂ Prod.mk (i.reidx r) (h.reidx r)
  have w := u.reidx r
  have a := rep_map₂ (fun z => d z.1 z.2) p w
  have b' := rep_map₂ (fun z => e z.1 z.2) p v
  apply ((rep_map₂ f a b').eq_iff (rep_map₂
    (fun z t => f (d z.1 z.2 t.unpair.1) (e z.1 z.2 t.unpair.2)) p (rep_map₂ Nat.pair w v))).mpr
  exact Eventually.of_forall fun _ => by simp


open GermKit in
theorem Has.brief {x : Hy α} (h : b.Has x) : Brief b x := by
  unfold Brief
  convert h.map (D.mk α) using 1
  obtain ⟨j,_,hx⟩ := exists_rep_hy x
  exact Rep.unique (rep_ibox hx.type hx) (rep_map (D.mk α) hx)

end Budget

namespace Brief
open Budget GermKit Lift Filter

theorem has {x : Hy α} (h : Brief b x) : b.Has x := by
  classical
  obtain ⟨j,a,k⟩ := exists_rep_hy x
  obtain ⟨_,⟨z⟩⟩ := ((tr_nonempty _ _ k.type).mp ⟨x⟩).exists
  let f (a : D) : α := if h : a.type = α then cast h a.val else z
  unfold Brief at h
  convert h.map f using 1
  apply (k.eq_iff (rep_map f (rep_ibox k.type k))).mpr
  exact Eventually.of_forall fun _ => by simp [f]

theorem type {x : X} (h : Brief b x) : Brief b X := by
  unfold Brief at h
  apply Has.brief
  convert h.map D.type using 1
  obtain ⟨j,_,t⟩ := exists_rep_hy X
  obtain ⟨r,_,k⟩ := t.exists_rep x
  exact Rep.unique k.type (rep_map D.type (rep_ibox k.type k))

theorem standard (b : Budget) (x : α) : Brief b (std x) :=
  by
    refine Has.brief ⟨0,small_zero _,fun _ _ _ => x,?_⟩
    obtain ⟨j,_,_,i,h⟩ := pair_rep_hy idx b.seed
    exact Rep.unique (rep_std j x) (rep_map₂ (fun _ (_ : ℕ) => x) (rep_map₂ Prod.mk i h) (pz j))

theorem of_small {n : (fixed ℕ)} (h : b.Small n) : Brief b n :=
  by
    refine Has.brief ⟨n,h,fun _ _ t => t,?_⟩
    obtain ⟨j,_,_,_,i,u,v⟩ := reps3 idx b.seed n
    exact Rep.unique v (rep_map₂ (fun _ t => t) (rep_map₂ Prod.mk i u) v)

theorem idx (b : Budget) : Brief b idx :=
  by
    refine Has.brief ⟨0,small_zero _,fun i _ _ => i,?_⟩
    obtain ⟨j,_,_,i,h⟩ := pair_rep_hy OAI.NumberTheory.RankCircuits.NSA.idx b.seed
    exact Rep.unique i (rep_map₂ (fun v (_ : ℕ) => v.1) (rep_map₂ Prod.mk i h) (pz j))

end Brief
namespace Budget
open Lift Filter
theorem brief_seed (b : Budget) : Brief b b.seed := b.has_seed.brief

theorem Has.mono {x : Hy α} (h : b ≤ c) (hx : b.Has x) : c.Has x := by
  obtain ⟨f,g⟩ := le_def.mp h
  obtain ⟨n,hn,d,rfl⟩ := hx
  obtain ⟨m,hm,e,E⟩ := g.has
  have hn' : c.Small n := Scale.Mod.mono hn f
  refine ⟨_,hm.pair hn',fun i s t => d i (e i s t.unpair.1) t.unpair.2,?_⟩
  rw [E]
  obtain ⟨j,_,_,_,i,h,u⟩ := reps3 idx c.seed m
  obtain ⟨r,_,v⟩ := (rep_std j ℕ).exists_rep n
  have l := i.reidx r
  have p := rep_map₂ Prod.mk l (h.reidx r)
  have w := u.reidx r
  have q := rep_map₂ (fun z => e z.1 z.2) p w
  apply ((rep_map₂ (fun z => d z.1 z.2) (rep_map₂ Prod.mk l q) v).eq_iff
    (rep_map₂ (fun z t => d z.1 (e z.1 z.2 t.unpair.1) t.unpair.2) p (rep_map₂ Nat.pair w v))).mpr
  exact Eventually.of_forall fun _ => by simp


end Budget

theorem Brief.mono {x : X} (h : b ≤ c) (hx : Brief b x) : Brief c x :=
  Budget.Has.mono h hx

instance : Preorder Budget where
  le_refl b := ⟨le_rfl,b.brief_seed⟩
  le_trans _ _ _ f g := ⟨f.1.trans g.1,f.2.mono g⟩

theorem Budget.q_le (h : b ≤ c) : b.q ≤ c.q := (le_def.mp h).1

structure BriefArrow (b : Budget) {A : Obj.{u}} {B : Obj.{v}} (f : (OAI.NumberTheory.RankCircuits.NSA.Arr A B)) : Prop where
  dom : Brief b A
  cod : Brief b B
  plain : Brief b f

theorem BriefArrow.mono {A : Obj.{u}} {B : Obj.{v}} {f : (OAI.NumberTheory.RankCircuits.NSA.Arr A B)}
    (a : BriefArrow b f) (h : b ≤ c) : BriefArrow c f :=
  ⟨a.dom.mono h,a.cod.mono h,a.plain.mono h⟩
end OAI.NumberTheory.RankCircuits.NSA
end
end

-- OAI.NumberTheory.RankCircuits.EC.Biquad
-- Reused 22 checked declarations from Conjectures.Bsd.LfunctionRational.Part58

-- OAI.NumberTheory.RankCircuits.EC.Euclidean
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

variable {r : ℕ} {G H : Type*} [AddCommGroup G] [AddCommGroup H]

abbrev Steps (r : ℕ) := Fin r → ℤ

lemma extends_hom {i : G →+ H} (hi : Function.Injective i)
    {A : Type*} [AddCommGroup A] [DivisibleBy A ℤ] (f : G →+ A) :
    ∃ g : H →+ A, ∀ x, g (i x) = f x := by
  obtain ⟨g,h⟩ := (Module.Baer.of_divisible A).extension_property_addMonoidHom i hi f
  exact ⟨g,DFunLike.congr_fun h⟩

namespace Steps

def step (i : Fin r) : Steps r := Pi.single i 1

@[simp] lemma step_self (i : Fin r) : step i i = 1 := Pi.single_eq_same ..

lemma expand (x : Steps r) : ∑ i, x i • step i = x := by
  ext
  simp [step,Finset.sum_apply,Pi.single_apply]

def combine (b : Fin r → G) : Steps r →+ G where
  toFun x := ∑ i, x i • b i
  map_zero' := by simp
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]

@[simp] lemma combine_step (b : Fin r → G) (i) : combine b (step i) = b i := by
  simp [combine,step,Pi.single_apply]

lemma injective {b : Fin r → G} (hb : LinearIndependent ℤ b) :
    Function.Injective (combine b) := by
  rw [injective_iff_map_eq_zero]
  exact fun x hx => funext (Fintype.linearIndependent_iff.mp hb x hx)

lemma induction {motive : Steps r → Prop}
    (basis : ∀ i, motive (step i))
    (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x+y))
    (neg : ∀ x, motive x → motive (-x))
    (x : Steps r) : motive x := by
  let S : AddSubgroup (Steps r) :=
    { carrier := {x | motive x}
      zero_mem' := zero, add_mem' := add _ _
      neg_mem' := neg _ }
  change x ∈ S
  rw [← expand x]
  exact S.sum_mem (fun i _ => S.zsmul_mem (basis i) _)

def tail : Steps (r+1) →+ Steps r where
  toFun x i := x i.succ
  map_zero' := rfl
  map_add' _ _ := rfl

def push : Steps r →+ Steps (r+1) where
  toFun x := Fin.cons 0 x
  map_zero' := by funext i; cases i using Fin.cases <;> simp
  map_add' _ _ := by funext i; cases i using Fin.cases <;> simp

lemma split (x : Steps (r+1)) : push (tail x) + x 0 • step 0 = x := by
  ext i; cases i using Fin.cases <;> simp [push,tail,step]

@[simp] lemma tail_push (x : Steps r) : tail (push x) = x := by
  ext; simp [tail,push]

@[simp] lemma tail_head : tail (r:=r) (step 0) = 0 := by
  ext; simp [tail,step]

end Steps

namespace Quadratic

variable {f : G → ℝ}

lemma comp (h : Quadratic f) (u : H →+ G) : Quadratic (fun x => f (u x)) := by
  intro x y; simp only [map_add,map_sub]; exact h _ _

lemma project (h : Quadratic f) {a : G} (ha : 0 < f a) :
    ∃ q : G → ℝ, ∃ l : G →+ ℝ, Quadratic q ∧ 0 < l a ∧
      (∀ x, f x = l x ^ 2 + q x) ∧ ∀ x (m : ℤ), q (x + m • a) = q x := by
  let s := Real.sqrt (f a)
  have pos : 0 < s := Real.sqrt_pos.mpr ha
  have sq : s^2 = f a := Real.sq_sqrt ha.le
  let l := (2*s)⁻¹ • h.diff a
  have rel (x) : h.diff a x = 2 * s * l x := by
    simp [l,← mul_assoc,pos.ne']
  have la : l a = s := by
    apply mul_left_cancel₀ (show 2*s ≠ 0 by positivity)
    rw [← rel,diff_apply,h.dbl,← sq]
    ring
  refine ⟨fun x => f x - l x ^ 2, l, ?_, by rwa [la], fun _ => by ring, ?_⟩
  · intro x y
    simp only [map_add,map_sub]
    linear_combination h x y
  · intro x m
    have e := h.diff_apply x (m • a)
    rw [map_zsmul,h.symm x,rel,h.zsmul,← sq] at e
    simp only [map_add,map_zsmul,la]
    simp only [zsmul_eq_mul] at *
    linear_combination -e

open Steps

variable {f : Steps r → ℝ}

lemma vanishes (h : Quadratic f)
    (h₁ : ∀ i, f (step i) = 0)
    (h₂ : ∀ i j, i ≠ j → f (step i + step j) = 0)
    (x) : f x = 0 := by
  have aux (u) (hd : ∀ i, h.diff u (step i) = 0) (v) : h.diff u v = 0 := by
    rw [← expand v]
    simp only [map_sum,map_zsmul,hd,smul_zero,Finset.sum_const_zero]
  have e : h.diff x x = 0 := by
    apply aux
    intro i; rw [h.symm]; apply aux
    intro j; rw [diff_apply]
    rcases eq_or_ne i j with rfl|ne
    · rw [h.dbl,h₁]; ring
    · rw [h₂ i j ne,h₁,h₁]; ring
  rw [diff_apply,h.dbl] at e
  linarith

lemma step_pos (h : Quadratic f)
    (hf : ∀ C, {x | f x ≤ C}.Finite) (i : Fin r) :
    0 < f (step i) := by
  by_contra! ne
  apply Set.infinite_univ (α:=ℤ)
  refine ((hf 0).image (fun x => x i)).subset fun m _ => ?_
  exact ⟨m • step i, (show f _ ≤ 0 by
    rw [h.zsmul]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ne), by simp⟩

lemma coordinates (h : Quadratic f)
    (hf : ∀ C, {x | f x ≤ C}.Finite) :
    ∃ v : Fin r → Steps r →+ ℝ, ∃ C,
      (∀ x, f x = ∑ i, v i x ^ 2) ∧
      ∀ t : Fin r → ℝ, ∃ x, ∑ i, (v i x - t i) ^ 2 ≤ C := by
  induction r with
  | zero =>
    exact ⟨0,0,fun x => by rw [Subsingleton.elim x 0,h.zero]; simp,
      fun _ => ⟨0,by simp⟩⟩
  | succ r ih =>
    obtain ⟨q,l,hq,pos,eq,per⟩ := h.project (h.step_pos hf 0)
    have desc (x) : q (push (tail x)) = q x := by
      rw [← per _ (x 0), Steps.split]
    have lift (y : Steps r) (s : ℝ) :
        ∃ x, tail x = y ∧ (l x - s)^2 ≤ l (step 0)^2 := by
      obtain ⟨m,⟨lo,hi⟩,_⟩ := existsUnique_add_zsmul_mem_Ico pos (l (push y)) s
      refine ⟨push y + m • step 0,?_,?_⟩
      · rw [map_add,map_zsmul,tail_push,tail_head,smul_zero,add_zero]
      · rw [map_add,map_zsmul]
        exact pow_le_pow_left₀ (by linarith) (by linarith) _
    obtain ⟨v,C,hv,hC⟩ := ih (hq.comp push) (by
      intro B
      refine ((hf (l (step 0)^2 + B)).image tail).subset ?_
      intro y hy
      obtain ⟨x,rfl,hx⟩ := lift y 0
      refine ⟨x,?_,rfl⟩
      change f x ≤ _
      rw [eq,← desc]
      exact add_le_add (by simpa using hx) hy)
    refine ⟨Fin.cons l (fun i => (v i).comp tail),l (step 0)^2 + C, ?_, ?_⟩
    · intro x
      rw [eq,← desc, hv, Fin.sum_univ_succ]
      simp
    · intro t
      obtain ⟨y,hy⟩ := hC (fun i => t i.succ)
      obtain ⟨x,rfl,hx⟩ := lift y (t 0)
      refine ⟨x, ?_⟩
      rw [Fin.sum_univ_succ]
      simpa only [Fin.cons_zero, Fin.cons_succ, AddMonoidHom.comp_apply] using add_le_add hx hy

lemma euclidean (h : Quadratic f)
    (hf : ∀ C, {x | f x ≤ C}.Finite)
    {a : Steps r →+ G} (ha : Function.Injective a) :
    ∃ u : G →+ EuclideanSpace ℝ (Fin r), ∃ C,
      (∀ x, f x = ‖u (a x)‖ ^ 2) ∧ ∀ t, ∃ x, dist (u (a x)) t ≤ C := by
  obtain ⟨v,C,hv,hC⟩ := h.coordinates hf
  choose w hw using fun i => extends_hom ha (v i)
  let u : G →+ EuclideanSpace ℝ (Fin r) :=
    { toFun := fun y => WithLp.toLp 2 (fun i => w i y)
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  have coord (x i) : u (a x) i = v i x := hw i x
  refine ⟨u, Real.sqrt C, ?_, ?_⟩
  · intro x; rw [hv, EuclideanSpace.norm_sq_eq]; simp [coord]
  · intro t
    obtain ⟨x,hx⟩ := hC t.ofLp
    refine ⟨x,Real.le_sqrt_of_sq_le ?_⟩
    rw [EuclideanSpace.dist_sq_eq]
    simpa [Real.dist_eq,coord] using hx

end Quadratic
end OAI.NumberTheory.RankCircuits.EC
end
end

-- OAI.NumberTheory.RankCircuits.EC.FiniteMetric
-- Proofs adapted from Conjectures.Bsd.ClosureEcExistence.EcFiniteMetric
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Model

variable (E : Model) (w : World)


section

variable [Mist.Ultra (World.v w)]

private lemma fm_add_le (x y : ℂ) : w.v (x+y) ≤ max (w.v x) (w.v y) := by
  simpa only [World.loss_ultra w 2,one_mul] using w.v_add x y

private lemma fm_sub_le (x y : ℂ) : w.v (x-y) ≤ max (w.v x) (w.v y) := by
  simpa only [World.loss_ultra w 2,one_mul] using w.v_sub x y

private lemma fm_scale (r : ℝ) (hr : 0 < r) (k : ℕ) (a : ℝ)
    (e : r^k * max 1 a = 1) : max 1 a = r⁻¹^k := by
  rw [inv_pow,inv_eq_one_div]
  exact (eq_div_iff (pow_ne_zero k hr.ne')).mpr (by simpa only [mul_comm] using e)

private lemma fm_xmax {P} (hp : P ≠ 0) :
    max 1 (w.v (E.T.x P)) = (E.rho w P)⁻¹^2 :=
  fm_scale (E.rho w P) (E.rho_pos w hp) 2 _ (E.rho_x w hp)

private lemma fm_ymax {P} (hp : P ≠ 0) :
    max 1 (w.v (E.T.y P)) = (E.rho w P)⁻¹^3 :=
  fm_scale (E.rho w P) (E.rho_pos w hp) 3 _ (E.rho_y w hp)

private lemma fm_mul_max_le (a b c e : ℝ) (hab : a*b ≤ e) (hac : a*c ≤ e) :
    a * max b c ≤ e := by
  rcases le_total b c with h|h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

private lemma fm_inv_cancel_le (a r e : ℝ) (hr : 0 < r)
    (h : a * r⁻¹ ≤ e) : a ≤ e * r :=
  (div_le_iff₀ hr).mp (by simpa only [div_eq_mul_inv] using h)

private lemma fm_pow_cancel (r : ℝ) (hr : r ≠ 0) (k : ℕ) :
    r^k * r⁻¹^k = 1 := by
  rw [←mul_pow,mul_inv_cancel₀ hr,one_pow]

lemma slope_norm {P Q} (hp : P ≠ 0) (hq : Q ≠ 0) (hn : P+Q ≠ 0) (eq : (Model.rho E w) P = (Model.rho E w) Q) :
    ((Model.rho E w) (P+Q))⁻¹ = max ((Model.rho E w) P)⁻¹ ((World.v w) (E.T.slope P Q)) := by
  have r := E.rho_pos w hp
  have s := E.rho_pos w hn
  have hsr : E.rho w (P+Q) ≤ E.rho w P := by simpa only [←eq,max_self] using E.rho_ultra w P Q
  have hri : (E.rho w P)⁻¹ ≤ (E.rho w (P+Q))⁻¹ := inv_anti₀ s hsr
  have hri2 := pow_le_pow_left₀ (inv_nonneg.mpr r.le) hri 2
  have xp : w.v (E.T.x P) ≤ (E.rho w P)⁻¹^2 := (le_max_right _ _).trans_eq (E.fm_xmax w hp)
  have xq : w.v (E.T.x Q) ≤ (E.rho w P)⁻¹^2 := (le_max_right _ _).trans_eq ((E.fm_xmax w hq).trans (by rw [eq]))
  have xs : w.v (E.T.x (P+Q)) ≤ (E.rho w (P+Q))⁻¹^2 := (le_max_right _ _).trans_eq (E.fm_xmax w hn)
  have one : 1 ≤ (E.rho w P)⁻¹^2 := (le_max_left _ _).trans_eq (E.fm_xmax w hp)
  have em : E.T.slope P Q ^2 = E.T.x (P+Q) + E.T.x P + E.T.x Q := by
    linear_combination -(E.chord hp hq hn).sum
  have hm : w.v (E.T.slope P Q)^2 ≤ (E.rho w (P+Q))⁻¹^2 := by
    rw [←map_pow,em]
    exact (fm_add_le w _ _).trans (max_le
      ((fm_add_le w _ _).trans (max_le xs (xp.trans hri2))) (xq.trans hri2))
  have hslope : w.v (E.T.slope P Q) ≤ (E.rho w (P+Q))⁻¹ := by
    by_contra! h
    exact (not_lt_of_ge hm) (pow_lt_pow_left₀ h (inv_nonneg.mpr s.le) (by decide : 2 ≠ 0))
  have hh : w.v (E.T.x (P+Q)) ≤ max ((E.rho w P)⁻¹^2) (w.v (E.T.slope P Q)^2) := by
    rw [(E.chord hp hq hn).sum]
    exact (fm_sub_le w _ _).trans (max_le
      ((fm_sub_le w _ _).trans (max_le
        (by rw [map_pow]; exact le_max_right _ _) (xp.trans (le_max_left _ _))))
      (xq.trans (le_max_left _ _)))
  have H : (E.rho w (P+Q))⁻¹^2 ≤ max ((E.rho w P)⁻¹^2) (w.v (E.T.slope P Q)^2) := by
    rw [←E.fm_xmax w hn]
    exact max_le (one.trans (le_max_left _ _)) hh
  apply le_antisymm ?_ (max_le hri hslope)
  by_contra! h
  have h1 : (E.rho w P)⁻¹ < (E.rho w (P+Q))⁻¹ := (le_max_left _ _).trans_lt h
  have h2 : w.v (E.T.slope P Q) < (E.rho w (P+Q))⁻¹ := (le_max_right _ _).trans_lt h
  exact (not_lt_of_ge H) (max_lt
    (pow_lt_pow_left₀ h1 (inv_nonneg.mpr r.le) (by decide : 2 ≠ 0))
    (pow_lt_pow_left₀ h2 (w.v.nonneg _) (by decide : 2 ≠ 0)))

lemma dx_mul {P Q} (hp : P ≠ 0) (hq : Q ≠ 0) (hn : P+Q ≠ 0) (eq : (Model.rho E w) P = (Model.rho E w) Q) :
    (World.v w) ((Theta.x (Model.T E)) P - (Theta.x (Model.T E)) Q) * (Model.rho E w) P ^ 3 ≤ (Model.rho E w) (P+Q) ∧
    (World.v w) ((Theta.y (Model.T E)) P + (Theta.y (Model.T E)) Q) * (Model.rho E w) P ^ 4 ≤ (Model.rho E w) (P+Q) := by
  let r := E.rho w P
  let m := w.v (E.T.slope P Q)
  have hr : 0 < r := E.rho_pos w hp
  have hs := E.rho_pos w hn
  have xp : w.v (E.T.x P) ≤ r⁻¹^2 := (le_max_right _ _).trans_eq (E.fm_xmax w hp)
  have xq : w.v (E.T.x Q) ≤ r⁻¹^2 := (le_max_right _ _).trans_eq ((E.fm_xmax w hq).trans (by rw [← eq]))
  have yp : w.v (E.T.y P) ≤ r⁻¹^3 := (le_max_right _ _).trans_eq (E.fm_ymax w hp)
  have yq : w.v (E.T.y Q) ≤ r⁻¹^3 := (le_max_right _ _).trans_eq ((E.fm_ymax w hq).trans (by rw [← eq]))
  have rone : 1 ≤ r⁻¹ := by
    exact (one_le_inv₀ hr).mpr (E.rho_le_one w P)
  have one4 : 1 ≤ r⁻¹^4 := by
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one rone 4
  have hx : w.v (E.T.x P - E.T.x Q) ≤ r⁻¹^2 := (fm_sub_le w _ _).trans (max_le xp xq)
  have hy : w.v (E.T.y P + E.T.y Q) ≤ r⁻¹^3 := (fm_add_le w _ _).trans (max_le yp yq)
  have c := E.chord hp hq hn
  have es : m * w.v (E.T.x P - E.T.x Q) = w.v (E.T.y P - E.T.y Q) := by
    simpa only [m,map_mul] using congrArg w.v c.slope
  have ed : m * w.v (E.T.y P + E.T.y Q) = w.v (E.T.x P^2 + E.T.x P*E.T.x Q + E.T.x Q^2 + E.a) := by
    simpa only [m,map_mul] using congrArg w.v c.dual
  have hys : m * w.v (E.T.x P - E.T.x Q) ≤ r⁻¹^3 := es.le.trans
    ((fm_sub_le w _ _).trans (max_le yp yq))
  have h4 (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
      (ha' : a ≤ r⁻¹^2) (hb' : b ≤ r⁻¹^2) : a*b ≤ r⁻¹^4 := by
    calc
      a*b ≤ r⁻¹^2 * r⁻¹^2 := mul_le_mul ha' hb' hb (by positivity)
      _ = _ := by ring
  have ha : w.v (E.a:ℂ) ≤ 1 := Mist.Ultra.int w.v _
  have hxd : m * w.v (E.T.y P + E.T.y Q) ≤ r⁻¹^4 := by
    rw [ed]
    exact (fm_add_le w _ _).trans (max_le
      ((fm_add_le w _ _).trans (max_le
        ((fm_add_le w _ _).trans (max_le
          (by rw [map_pow,sq]; exact h4 _ _ (w.v.nonneg _) (w.v.nonneg _) xp xp)
          (by rw [map_mul]; exact h4 _ _ (w.v.nonneg _) (w.v.nonneg _) xp xq)))
        (by rw [map_pow,sq]; exact h4 _ _ (w.v.nonneg _) (w.v.nonneg _) xq xq)))
      (ha.trans one4))
  have mx : (E.rho w (P+Q))⁻¹ = max r⁻¹ m := E.slope_norm w hp hq hn eq
  have pair (a : ℝ) (k : ℕ) (h : a ≤ r⁻¹^k) (hm : m*a ≤ r⁻¹^(k+1)) :
      a*r^(k+1) ≤ E.rho w (P+Q) := by
    rw [← one_mul (E.rho w (P+Q))]; apply fm_inv_cancel_le _ _ _ hs
    rw [mx]
    apply fm_mul_max_le
    · calc
        a*r^(k+1)*r⁻¹ = a*r^k := by rw [pow_succ]; field_simp [hr.ne']
        _ ≤ r⁻¹^k * r^k := mul_le_mul_of_nonneg_right h (by positivity)
        _ = 1 := by rw [mul_comm,fm_pow_cancel r hr.ne' k]
    · calc
        a*r^(k+1)*m = (m*a)*r^(k+1) := by ring
        _ ≤ r⁻¹^(k+1)*r^(k+1) := mul_le_mul_of_nonneg_right hm (by positivity)
        _ = 1 := by rw [mul_comm,fm_pow_cancel r hr.ne' (k+1)]
  exact ⟨pair _ 2 hx hys,pair _ 3 hy hxd⟩

private lemma fm_rho_add_right {P Q : Pt} (h : E.rho w P < E.rho w Q) : E.rho w (P+Q) = E.rho w Q := by
  have upper := E.rho_ultra w P Q
  rw [max_eq_right h.le] at upper
  have lower := E.rho_ultra w (-P) (P+Q)
  rw [neg_add_cancel_left,rho_neg] at lower
  exact le_antisymm upper (by
    rcases le_total (E.rho w P) (E.rho w (P+Q)) with hh|hh
    · simpa only [max_eq_right hh] using lower
    · rw [max_eq_left hh] at lower
      exact (not_lt_of_ge lower h).elim)

lemma chordal_upper {P Q} (hp : P ≠ 0) (hq : Q ≠ 0) (h1 : P+Q ≠ 0) (h2 : P-Q ≠ 0) :
    (World.v w) ((Theta.x (Model.T E)) P - (Theta.x (Model.T E)) Q) * (Model.rho E w) P ^ 2 * (Model.rho E w) Q ^ 2 ≤ (Model.rho E w) (P+Q) * (Model.rho E w) (P-Q) := by
  have ltcase (P Q : Pt) (hp : P ≠ 0) (hq : Q ≠ 0) (h : E.rho w P < E.rho w Q) :
      w.v (E.T.x P - E.T.x Q) * E.rho w P ^ 2 * E.rho w Q ^ 2 ≤ E.rho w (P+Q) * E.rho w (P-Q) := by
    have hn : E.rho w (P-Q) = E.rho w Q := by
      simpa [←sub_eq_add_neg] using E.fm_rho_add_right w (P := P) (Q := -Q)
        (by simpa using h)
    rw [E.fm_rho_add_right w h,hn]
    have hi := inv_anti₀ (E.rho_pos w hp) h.le
    have hi2 := pow_le_pow_left₀ (inv_nonneg.mpr (E.rho_nonneg w Q)) hi 2
    have hx : w.v (E.T.x P - E.T.x Q) ≤ (E.rho w P)⁻¹^2 := (fm_sub_le w _ _).trans
      (max_le ((le_max_right _ _).trans_eq (E.fm_xmax w hp))
        (((le_max_right _ _).trans_eq (E.fm_xmax w hq)).trans hi2))
    calc
      _ ≤ ((E.rho w P)⁻¹^2 * E.rho w P^2) * E.rho w Q^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx (by positivity)) (by positivity)
      _ = _ := by rw [mul_comm ((E.rho w P)⁻¹^2),fm_pow_cancel (E.rho w P) (E.rho_pos w hp).ne' 2,one_mul]; ring
  rcases lt_trichotomy (E.rho w P) (E.rho w Q) with h|eq|h
  · exact ltcase P Q hp hq h
  · let r := E.rho w P
    have hr : 0 < r := E.rho_pos w hp
    have hs := E.rho_pos w h1
    have h2' : P + -Q ≠ 0 := by rwa [←sub_eq_add_neg]
    obtain ⟨dx,dy⟩ := E.dx_mul w hp (neg_ne_zero.mpr hq) h2' (by simpa)
    rw [Theta.x_neg,←sub_eq_add_neg] at dx
    rw [Theta.y_neg,←sub_eq_add_neg,←sub_eq_add_neg] at dy
    have es : w.v (E.T.slope P Q)*w.v (E.T.x P-E.T.x Q) = w.v (E.T.y P-E.T.y Q) := by
      simpa only [map_mul] using congrArg w.v (E.chord hp hq h1).slope
    have hA : (w.v (E.T.x P-E.T.x Q)*r^4) * (E.rho w (P+Q))⁻¹ ≤ E.rho w (P-Q) := by
      rw [E.slope_norm w hp hq h1 eq]
      apply fm_mul_max_le
      · calc
          _ = w.v (E.T.x P-E.T.x Q)*r^3 := by change _ * r⁻¹ = _; field_simp [hr.ne']
          _ ≤ _ := dx
      · calc
          _ = (w.v (E.T.slope P Q)*w.v (E.T.x P-E.T.x Q))*r^4 := by ring
          _ ≤ _ := by rw [es]; exact dy
    calc
      _ = w.v (E.T.x P-E.T.x Q)*r^4 := by
        change w.v (E.T.x P-E.T.x Q)*E.rho w P^2*E.rho w Q^2 = w.v (E.T.x P-E.T.x Q)*E.rho w P^4
        rw [←eq]; ring
      _ ≤ _ := by simpa only [mul_comm] using fm_inv_cancel_le _ _ _ hs hA
  · have hh := ltcase Q P hq hp h
    rw [←neg_sub (E.T.x P),w.v.map_neg,add_comm Q P,E.rho_sub_swap w Q P] at hh
    calc
      _ = w.v (E.T.x P-E.T.x Q)*E.rho w Q^2*E.rho w P^2 := by ring
      _ ≤ _ := hh

/-- The normalized Jacobian, which gives the doubling correction. -/
def correction (P) :=
  max ((World.v w) (3*(Theta.x (Model.T E)) P^2+E.a) * (Model.rho E w) P ^ 4) ((World.v w) (2 * (Theta.y (Model.T E)) P) * (Model.rho E w) P ^ 3)

private lemma fm_v_three (P : Pt) (hp : P ≠ 0) :
    w.v (3*E.T.x P^2+E.a) ≤ (E.rho w P)⁻¹^4 := by
  let r := E.rho w P
  have hr : 0 < r := E.rho_pos w hp
  have xp : w.v (E.T.x P) ≤ r⁻¹^2 := (le_max_right _ _).trans_eq (E.fm_xmax w hp)
  have rone : 1 ≤ r⁻¹ := (one_le_inv₀ hr).mpr (E.rho_le_one w P)
  have one4 : 1 ≤ r⁻¹^4 := by
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one rone 4
  have h3 : w.v (3:ℂ) ≤ 1 := Mist.Ultra.num w.v 3
  have ha : w.v (E.a:ℂ) ≤ 1 := Mist.Ultra.int w.v _
  have hx : w.v (3*E.T.x P^2) ≤ r⁻¹^4 := by
    rw [map_mul,map_pow]
    calc
      _ ≤ 1 * (r⁻¹^2)^2 := mul_le_mul h3
        (pow_le_pow_left₀ (w.v.nonneg _) xp 2) (by positivity) zero_le_one
      _ = _ := by ring
  exact (fm_add_le w _ _).trans (max_le hx (ha.trans one4))

private lemma fm_v_two (P : Pt) (hp : P ≠ 0) :
    w.v (2*E.T.y P) ≤ (E.rho w P)⁻¹^3 := by
  have h2 : w.v (2:ℂ) ≤ 1 := Mist.Ultra.num w.v 2
  rw [map_mul]
  calc
    _ ≤ 1 * ((E.rho w P)⁻¹^3) := mul_le_mul h2
      ((le_max_right _ _).trans_eq (E.fm_ymax w hp)) (w.v.nonneg _) zero_le_one
    _ = _ := one_mul _

lemma correction_upper {P} (hp : P ≠ 0) : E.correction w P ≤ 1 := by
  unfold correction
  refine max_le ?_ ?_
  · calc
      _ ≤ (E.rho w P)⁻¹^4 * E.rho w P^4 := mul_le_mul_of_nonneg_right (E.fm_v_three w P hp) (by positivity)
      _ = 1 := by rw [mul_comm,fm_pow_cancel _ (E.rho_pos w hp).ne' 4]
  · calc
      _ ≤ (E.rho w P)⁻¹^3 * E.rho w P^3 := mul_le_mul_of_nonneg_right (E.fm_v_two w P hp) (pow_nonneg (E.rho_nonneg w P) 3)
      _ = 1 := by rw [mul_comm,fm_pow_cancel _ (E.rho_pos w hp).ne' 3]

private lemma fm_add_eq_left {x y : ℂ} (h : w.v y < w.v x) :
    w.v (x+y) = w.v x := by
  have u := fm_add_le w x y
  rw [max_eq_left h.le] at u
  have l := fm_sub_le w (x+y) y
  rw [add_sub_cancel_right] at l
  exact le_antisymm u (by
    rcases le_total (w.v y) (w.v (x+y)) with hh|hh
    · simpa only [max_eq_left hh] using l
    · rw [max_eq_right hh] at l
      exact (not_lt_of_ge l h).elim)

lemma correction_exact {P} (hp : P ≠ 0) (small : (Model.rho E w) P < 1) : E.correction w P = 1 := by
  have hr := E.rho_pos w hp
  have ri : 1 < (E.rho w P)⁻¹ := (one_lt_inv₀ hr).mpr small
  have one2 : 1 < (E.rho w P)⁻¹^2 := by
    simpa only [one_pow] using pow_lt_pow_left₀ ri zero_le_one (by decide : 2 ≠ 0)
  have one3 : 1 < (E.rho w P)⁻¹^3 := by
    simpa only [one_pow] using pow_lt_pow_left₀ ri zero_le_one (by decide : 3 ≠ 0)
  have one4 : 1 < (E.rho w P)⁻¹^4 := by
    simpa only [one_pow] using pow_lt_pow_left₀ ri zero_le_one (by decide : 4 ≠ 0)
  have hx : w.v (E.T.x P) = (E.rho w P)⁻¹^2 := by
    have e := E.fm_xmax w hp
    rcases le_total 1 (w.v (E.T.x P)) with h|h
    · rwa [max_eq_right h] at e
    · rw [max_eq_left h] at e
      exact (ne_of_lt one2 e).elim
  have hy : w.v (E.T.y P) = (E.rho w P)⁻¹^3 := by
    have e := E.fm_ymax w hp
    rcases le_total 1 (w.v (E.T.y P)) with h|h
    · rwa [max_eq_right h] at e
    · rw [max_eq_left h] at e
      exact (ne_of_lt one3 e).elim
  have h2 : w.v (2:ℂ) ≤ 1 := Mist.Ultra.num w.v 2
  have h3 : w.v (3:ℂ) ≤ 1 := Mist.Ultra.num w.v 3
  apply le_antisymm (E.correction_upper w hp)
  unfold correction
  rcases eq_or_lt_of_le h2 with h2|h2
  · have hh : w.v (2*E.T.y P)*E.rho w P^3 = 1 := by
      rw [map_mul,h2,one_mul,hy,mul_comm,fm_pow_cancel _ hr.ne' 3]
    exact hh.ge.trans (le_max_right _ _)
  · have he := fm_sub_le w (3:ℂ) 2
    rw [show (3:ℂ)-2=1 by norm_num,map_one] at he
    have h3' : w.v (3:ℂ) = 1 := le_antisymm h3 (by
      rcases le_total (w.v (2:ℂ)) (w.v (3:ℂ)) with h|h
      · simpa only [max_eq_left h] using he
      · rw [max_eq_right h] at he
        exact (not_lt_of_ge he h2).elim)
    have hvx : w.v (3*E.T.x P^2) = (E.rho w P)⁻¹^4 := by rw [map_mul,map_pow,h3',one_mul,hx]; ring
    have ha : w.v (E.a:ℂ) ≤ 1 := Mist.Ultra.int w.v _
    have hv : w.v (E.a:ℂ) < w.v (3*E.T.x P^2) := by rw [hvx]; exact ha.trans_lt one4
    have h := fm_add_eq_left w hv
    have hh : w.v (3*E.T.x P^2+E.a) * E.rho w P^4 = 1 := by
      rw [h,hvx,mul_comm,fm_pow_cancel _ hr.ne' 4]
    exact hh.ge.trans (le_max_left _ _)

lemma correction_lower {P} (hp : P ≠ 0) : (World.v w) ((discriminant (Model.a E) (Model.b E)):ℂ) ≤ E.correction w P := by
  rcases lt_or_eq_of_le (E.rho_le_one w P) with small|big
  · rw [E.correction_exact w hp small]
    exact Mist.Ultra.int w.v _
  · have hc := E.correction_upper w hp
    have hnon : 0 ≤ E.correction w P := by
      unfold correction
      exact (mul_nonneg (w.v.nonneg _) (pow_nonneg (E.rho_nonneg w P) 4)).trans (le_max_left _ _)
    have hj := E.jac w big
    have he : E.correction w P =
        max (w.v (3*E.T.x P^2+E.a)) (w.v (2*E.T.y P)) := by simp only [correction,big,one_pow,mul_one]
    rw [←he] at hj
    exact hj.trans (by nlinarith [mul_nonneg hnon (sub_nonneg.mpr hc)])

lemma correction_of_ne {P} (hp : P ≠ 0) (hn : P+P ≠ 0) :
    E.correction w P * (Model.rho E w) (P+P) = (World.v w) (2 * (Theta.y (Model.T E)) P) * (Model.rho E w) P ^ 4 := by
  have dual : E.T.slope P P * (2 * E.T.y P) = 3*E.T.x P^2 + E.a := by
    linear_combination (E.chord hp hp hn).dual
  have ed := congrArg w.v dual
  rw [map_mul] at ed
  let a := w.v (2*E.T.y P)*E.rho w P^4
  let r := E.rho w P
  have hr : 0 < r := E.rho_pos w hp
  have ha : 0 ≤ a := mul_nonneg (w.v.nonneg _) (pow_nonneg hr.le 4)
  have hs := E.rho_pos w hn
  have eq : E.correction w P = a * max r⁻¹ (w.v (E.T.slope P P)) := by
    unfold correction
    rw [←ed]
    have ex : w.v (E.T.slope P P)*w.v (2*E.T.y P)*E.rho w P^4 = a*w.v (E.T.slope P P) := by unfold a; ring
    have ey : w.v (2*E.T.y P)*E.rho w P^3 = a*r⁻¹ := by unfold a r; field_simp [hr.ne']
    rw [ex,ey,←mul_max_of_nonneg _ _ ha,max_comm]
  rw [eq,←E.slope_norm w hp hp hn rfl,mul_assoc,inv_mul_cancel₀ hs.ne',mul_one]

end

def raw (P : Pt) := Real.log ((World.v w) (E.T.sigma P.up) / (Model.rho E w) P)

@[simp] lemma raw_zero : E.raw w 0 = 0 := by simp [raw]

@[simp] lemma raw_neg (P) : E.raw w (-P) = E.raw w P := by
  rw [raw,E.v_sigma_congr w (show pr (-P).up = pr (-P.up) by simp),Theta.sigma_neg]
  simp [raw]

lemma sigma_raw {P : Pt} {z} (hz : pr z = P) :
    (World.v w) (E.T.sigma z) = (Model.rho E w) P * Real.exp (E.raw w P) := by
  rw [raw, E.v_sigma_congr w ((pr_up P).trans hz.symm)]
  rcases eq_or_ne P 0 with rfl|hp
  · rw [(E.T.sigma_eq_zero _).mpr hz,map_zero,rho_zero,zero_mul]
  · have hn : E.T.sigma z ≠ 0 := by rw [Ne,Theta.sigma_eq_zero,hz]; exact hp
    have hpos : 0 < w.v (E.T.sigma z) :=
      lt_of_le_of_ne (w.v.nonneg _) (Ne.symm (fun h ↦ hn ((w.v.eq_zero).mp h)))
    rw [Real.exp_log (div_pos hpos (E.rho_pos w hp))]
    field_simp [(E.rho_pos w hp).ne']


section

variable [Mist.Ultra (World.v w)]

lemma raw_double {P} (hp : P ≠ 0) :
    Real.exp ((Model.raw E w) (P+P) - 4*(Model.raw E w) P) = E.correction w P := by
  have s := E.sigma_raw w (pr_up P)
  have hz : pr (P.up+P.up) = P+P := by simp
  rw [Real.exp_sub,show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.exp_nat_mul]
  apply (div_eq_iff (pow_ne_zero 4 (Real.exp_pos _).ne')).mpr
  rcases ne_or_eq (P+P) 0 with hn|h
  · have q := E.sigma_raw w hz
    rw [Theta.sigma_double,pr_up,map_mul,show (-2:ℂ)*E.T.y P = -(2*E.T.y P) by ring,
      w.v.map_neg,map_pow,s] at q
    have hc := E.correction_of_ne w hp hn
    apply mul_left_cancel₀ (E.rho_pos w hn).ne'
    calc
      _ = w.v (2*E.T.y P)*(E.rho w P*Real.exp (E.raw w P))^4 := q.symm
      _ = (w.v (2*E.T.y P)*E.rho w P^4)*Real.exp (E.raw w P)^4 := by ring
      _ = _ := by rw [←hc]; ring
  · have q := w.v_eps (hz.trans h)
    rw [E.T.eps_double (by simpa) (by simpa),pr_up,E.fits.A,map_mul,w.v.map_neg,map_pow,s] at q
    rw [h,raw_zero,Real.exp_zero,correction,(E.T.y_eq_zero _).mpr h,mul_zero,map_zero,zero_mul]
    have hc : 0 ≤ w.v (3*E.T.x P^2+E.a)*E.rho w P^4 :=
      mul_nonneg (w.v.nonneg _) (pow_nonneg (E.rho_nonneg w P) 4)
    rw [max_eq_left hc]
    calc
      _ = w.v (3*E.T.x P^2+E.a)*(E.rho w P*Real.exp (E.raw w P))^4 := q.symm
      _ = _ := by ring

lemma raw_le_double (P) : (Model.raw E w) (P+P) ≤ 4*(Model.raw E w) P := by
  rcases eq_or_ne P 0 with rfl|ne
  · simp
  have h : Real.exp (E.raw w (P+P)-4*E.raw w P) ≤ Real.exp 0 := by
    rw [E.raw_double w ne,Real.exp_zero]
    exact E.correction_upper w ne
  have hh := Real.exp_le_exp.mp h
  linarith

lemma raw_add (P Q) : (Model.raw E w) (P+Q) + (Model.raw E w) (P-Q) ≤ 2*((Model.raw E w) P + (Model.raw E w) Q) := by
  rcases eq_or_ne P 0 with rfl|hp
  · simp; linarith
  rcases eq_or_ne Q 0 with rfl|hq
  · simp; linarith
  rcases eq_or_ne (P+Q) 0 with h|h1
  · rw [h, eq_neg_of_add_eq_zero_right h, sub_neg_eq_add, raw_zero, raw_neg]
    linarith [E.raw_le_double w P]
  rcases eq_or_ne (P-Q) 0 with h|h2
  · rw [h, sub_eq_zero.mp h,raw_zero]
    linarith [E.raw_le_double w Q]
  have a := congrArg w.v (E.T.add_sigma' (u := P.up) (v := Q.up) (by simpa) (by simpa))
  rw [map_mul, map_mul w.v _ (_-_),map_mul w.v (_^_), map_pow, map_pow,
    E.sigma_raw w (pr_up P),E.sigma_raw w (pr_up Q),
    E.sigma_raw w (show pr (P.up+Q.up) = P+Q by simp),
    E.sigma_raw w (show pr (P.up-Q.up) = P-Q by simp),
    pr_up,pr_up,←neg_sub (E.T.x P),AbsoluteValue.map_neg] at a
  have ch := E.chordal_upper w hp hq h1 h2
  have hh : E.rho w (P+Q) * E.rho w (P-Q) * (Real.exp (E.raw w (P+Q))*Real.exp (E.raw w (P-Q))) ≤
      E.rho w (P+Q) * E.rho w (P-Q) * (Real.exp (E.raw w P)^2 * Real.exp (E.raw w Q)^2) := by
    calc
      _ = (E.rho w (P+Q) * Real.exp (E.raw w (P+Q))) * (E.rho w (P-Q) * Real.exp (E.raw w (P-Q))) := by ring
      _ = (E.rho w P * Real.exp (E.raw w P))^2 * (E.rho w Q * Real.exp (E.raw w Q))^2 * w.v (E.T.x P-E.T.x Q) := a
      _ = (w.v (E.T.x P-E.T.x Q) * E.rho w P^2 * E.rho w Q^2) *
          (Real.exp (E.raw w P)^2 * Real.exp (E.raw w Q)^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ch (by positivity)
  have he := le_of_mul_le_mul_left hh (mul_pos (E.rho_pos w h1) (E.rho_pos w h2))
  have e : Real.exp (E.raw w (P+Q)+E.raw w (P-Q)) ≤ Real.exp (2*(E.raw w P+E.raw w Q)) := by
    rw [Real.exp_add,show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_add,mul_pow]
    exact he
  exact Real.exp_le_exp.mp e

omit [Mist.Ultra w.v] in
lemma exact_or (P) (hex : E.ExactAt w P) : (Model.rho E w) P < 1 ∨ (World.v w) ((discriminant (Model.a E) (Model.b E)):ℂ) = 1 := by
  cases w with
  | inf => exact hex.elim
  | fin => exact hex.elim (fun h ↦ .inr (Good.unit h _)) Or.inl

lemma finite_metric : ∃ q D, E.MetricAt w (|((discriminant (Model.a E) (Model.b E)):ℝ)|^2) q D := by
  let safe (P) := E.rho w P < 1 ∨ w.v ((discriminant E.a E.b):ℂ) = 1
  obtain ⟨one,low,-⟩ := w.v_int_both _ E.disc_ne
  have stable (P) : safe P → safe (P+P) := by
    intro h
    rcases h with h|h
    · left
      have e := E.rho_ultra w P P
      rw [max_self] at e
      exact e.trans_lt h
    · exact Or.inr h
  have sharp (P) (hs : safe P) : E.raw w (P+P) = 4*E.raw w P := by
    rcases eq_or_ne P 0 with rfl|hp
    · simp
    have corr : E.correction w P = 1 := hs.elim (E.correction_exact w hp)
      (fun h ↦ le_antisymm (E.correction_upper w hp) (h.ge.trans (E.correction_lower w hp)))
    have he := E.raw_double w hp
    rw [corr,←Real.exp_zero] at he
    have e := Real.exp_injective he
    linarith
  have blog : 0 ≤ Real.log |((discriminant E.a E.b):ℝ)| := Real.log_nonneg one
  have lo (P) : 4*E.raw w P - Real.log |((discriminant E.a E.b):ℝ)| ≤ E.raw w (P+P) := by
    rcases eq_or_ne P 0 with rfl|hp
    · simp only [zero_add,raw_zero,mul_zero]; linarith
    have ha : 0 < |((discriminant E.a E.b):ℝ)| := zero_lt_one.trans_le one
    have h : Real.exp (- Real.log |((discriminant E.a E.b):ℝ)|) ≤ Real.exp (E.raw w (P+P)-4*E.raw w P) := by
      rw [Real.exp_neg,Real.exp_log ha,E.raw_double w hp]
      exact low.trans (E.correction_lower w hp)
    have he := Real.exp_le_exp.mp h
    linarith
  obtain ⟨q,quad,b,ex⟩ := Quadratic.exists_of_upper (E.raw_zero w) (E.raw_add w)
    safe stable sharp _ lo
  have ha : 0 < |((discriminant E.a E.b):ℝ)| := zero_lt_one.trans_le one
  have hs : 1 ≤ |((discriminant E.a E.b):ℝ)|^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr one) (abs_nonneg ((discriminant E.a E.b):ℝ))]
  have loexp (P : Pt) : 1 ≤ Real.exp (E.raw w P-q P) := by
    rw [←Real.exp_zero]
    exact Real.exp_le_exp.mpr (sub_nonneg.mpr (b P).2)
  have hiexp (P : Pt) : Real.exp (E.raw w P-q P) ≤ |((discriminant E.a E.b):ℝ)| := by
    rw [←Real.exp_log ha]
    exact Real.exp_le_exp.mpr (by linarith [(b P).1])
  refine ⟨q,fun P ↦ E.rho w P * Real.exp (E.raw w P-q P),hs,quad,?_,?_,?_,?_,?_⟩
  · intro z
    rw [E.sigma_raw w (z := z) rfl,mul_assoc,←Real.exp_add,sub_add_cancel]
  · intro P
    have hd := E.rho_nonneg w P
    calc
      _ = 1*E.rho w P := by ring
      _ ≤ |((discriminant E.a E.b):ℝ)|^2 * (E.rho w P * Real.exp (E.raw w P-q P)) := by
        apply mul_le_mul hs _ hd (zero_le_one.trans hs)
        rw [mul_comm]
        exact le_mul_of_one_le_left hd (loexp P)
  · intro P
    calc
      _ ≤ E.rho w P * |((discriminant E.a E.b):ℝ)| := mul_le_mul_of_nonneg_left (hiexp P) (E.rho_nonneg w P)
      _ ≤ _ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg (sub_nonneg.mpr one) (abs_nonneg ((discriminant E.a E.b):ℝ))])
          (E.rho_nonneg w P)
  · intro P hp
    rw [Set.mem_Icc]
    have e : (E.rho w P * Real.exp (E.raw w P-q P))^2 * max 1 (w.v (E.T.x P)) =
        Real.exp (E.raw w P-q P)^2 := by
      rw [mul_pow,mul_right_comm,E.rho_x w hp,one_mul]
    rw [e]
    constructor
    · exact ((div_le_one (show 0 < |((discriminant E.a E.b):ℝ)|^2 by positivity)).mpr hs).trans
        (by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one (loexp P) 2)
    · exact pow_le_pow_left₀ (Real.exp_pos _).le (hiexp P) 2
  · intro P hex
    rw [ex P (E.exact_or w P hex),sub_self,Real.exp_zero,mul_one]

end

end OAI.NumberTheory.RankCircuits.EC.Model
end
end

-- OAI.NumberTheory.RankCircuits.EC.Fix
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC
namespace Aut

abbrev G := ℂ ≃+* ℂ

def fixes (S : Subfield ℂ) : Subgroup G where
  carrier := {g | ∀ x ∈ S, g x = x}
  mul_mem' a b x h := (congrArg _ (b x h)).trans (a x h)
  one_mem' _ _ := rfl
  inv_mem' {g} h x hx := g.symm_apply_eq.mpr (h x hx).symm

variable {S : Subfield ℂ}

def Stable (S : Subfield ℂ) : Prop :=
  ∀ (g : G) x, x ∈ S → g x ∈ S

namespace Stable

def restrict (h : Stable S) : G →* Gal(S/ℚ) where
  toFun g := {
    toFun x := ⟨g x,h g x x.property⟩
    invFun x := ⟨g.symm x,h g.symm x x.property⟩
    left_inv _ := Subtype.ext (g.symm_apply_apply _)
    right_inv _ := Subtype.ext (g.apply_symm_apply _)
    map_mul' _ _ := Subtype.ext (map_mul g _ _)
    map_add' _ _ := Subtype.ext (map_add g _ _)
    commutes' q := Subtype.ext (map_ratCast g q) }
  map_one' := AlgEquiv.ext fun _ => rfl
  map_mul' _ _ := AlgEquiv.ext fun _ => rfl

lemma index (h : Stable S) :
    (fixes S).index = Nat.card h.restrict.range := by
  rw [← Subgroup.index_ker]
  congr 1
  ext g
  rw [MonoidHom.mem_ker, AlgEquiv.ext_iff]
  simp only [Subtype.forall, Subtype.ext_iff]
  rfl

open IntermediateField in
lemma fixedField (h : Stable S) :
    fixedField h.restrict.range = ⊥ := by
  refine le_bot_iff.mp fun x hx => ?_
  obtain ⟨q,hq⟩ := exists_of_fixed (algebraMap ℚ ℂ) (z := x)
    (fun g _ => congrArg Subtype.val (hx ⟨_,g,rfl⟩))
  exact ⟨q,Subtype.ext hq⟩

lemma arithmetic (h : Stable S) (hi : (fixes S).index ≠ 0) :
    NumberField S ∧ IsGalois ℚ S ∧ Module.finrank ℚ S = (fixes S).index := by
  rw [h.index] at *
  have := Nat.finite_of_card_ne_zero hi
  let := Fintype.ofFinite h.restrict.range
  have e : Module.finrank ℚ S = Nat.card h.restrict.range := by
    rw [← IntermediateField.finrank_bot', ← h.fixedField, Nat.card_eq_fintype_card]
    exact FixedPoints.finrank_eq_card _ _
  have := Module.finite_of_finrank_pos (e.symm ▸ Nat.pos_of_ne_zero hi :
    0 < Module.finrank ℚ S)
  refine ⟨.mk,?_,e⟩
  rw [← isGalois_iff_isGalois_bot, ← h.fixedField]
  exact IsGalois.of_fixed_field S h.restrict.range

end Stable

lemma stable_closure {s : Set ℂ} (h : ∀ (g : G) x, x ∈ s → g x ∈ Subfield.closure s) :
    Stable (Subfield.closure s) := by
  intro g x hx
  have : Subfield.closure s ≤ (Subfield.closure s).comap g.toRingHom :=
    Subfield.closure_le.mpr fun x hx => h g x hx
  exact this hx

lemma fixes_closure {s : Set ℂ} {g : G} (h : ∀ x ∈ s, g x = x) :
    g ∈ fixes (Subfield.closure s) :=
  fun _ hx => RingHom.eqOn_field_closure (f:=g.toRingHom) (g:=RingHom.id _) (fun x => h x) hx

lemma fixes_finite {s : Set ℂ} (hs : s.Finite) (h : ∀ (g : G) x, x ∈ s → g x ∈ s) :
    ∃ H : Subgroup G, H.index ≠ 0 ∧ ∀ g ∈ H, ∀ x ∈ s, g x = x := by
  let := hs.fintype
  let f : G →* Equiv.Perm s := MonoidHom.mk' (fun g =>
    { toFun := fun x => ⟨g x,h _ _ x.property⟩
      invFun := fun x => ⟨g.symm x,h _ _ x.property⟩
      left_inv := fun _ => Subtype.ext (g.symm_apply_apply _)
      right_inv := fun _ => Subtype.ext (g.apply_symm_apply _) })
    fun _ _ => Equiv.ext fun _ => rfl
  refine ⟨f.ker,by rw [Subgroup.index_ker]; exact Nat.card_pos.ne',?_⟩
  intro g hg x hx
  exact congrArg (fun e : Equiv.Perm s => (e ⟨x,hx⟩).val) (MonoidHom.mem_ker.mp hg)

lemma kill {A : Type*} [Group A] {H : Subgroup G} (f : H → A)
    (hf : ∀ g h, f (g*h) = f g * f h) :
    ∃ K : Subgroup G, ∃ e : K ≤ H, K.index ∣ H.index * Nat.card A ∧
      ∀ g hg, f ⟨g,e hg⟩ = 1 := by
  let F := MonoidHom.mk' f hf
  refine ⟨F.ker.map H.subtype, ?le, ?_, ?_⟩
  case le => rintro _ ⟨x,_,rfl⟩; exact x.property
  · rw [Subgroup.index_map_subtype,Subgroup.index_ker,mul_comm]

    exact mul_dvd_mul_left _ F.range.card_subgroup_dvd_card
  · rintro _ ⟨x,h,rfl⟩
    exact h

lemma radicals {ι : Type*} [Finite ι] {n : ℕ} [NeZero n] {H : Subgroup G}
    (μ : ∀ g ∈ H, ∀ z : ℂ, z ^ n = 1 → g z = z)
    (x : ι → ℂ)
    (hx : ∀ g ∈ H, ∀ i, (g (x i) / x i) ^ n = 1) :
    ∃ K : Subgroup G, K ≤ H ∧ K.index ∣ H.index * n ^ Nat.card ι ∧
      ∀ g ∈ K, ∀ i, g (x i) = x i := by
  let f (g : H) (i) := rootsOfUnity.mkOfPowEq _ (hx _ g.property i)
  have nz (i) : x i ≠ 0 := by
    intro he
    simpa [he,zero_pow (NeZero.ne n)] using hx 1 H.one_mem i
  obtain ⟨K,hK,d,F⟩ := kill f (by
    intro g h
    funext i
    apply Subtype.ext
    apply Units.ext
    change g.val (h.val (x i)) / _ = _ * (h.val (x i) / _)
    rw [← μ _ g.property _ (hx _ h.property i), map_div₀]
    change _ = (g.val (x i) / _) * _
    have : g.val (x i) ≠ 0 := by simpa using nz i
    field_simp)
  rw [Nat.card_fun, Complex.card_rootsOfUnity] at d
  exact ⟨K,hK,d,fun g hg i => (div_eq_one_iff_eq (nz i)).mp
    (congrArg (fun y => (y i).val.val) (F g hg))⟩

end Aut
end OAI.NumberTheory.RankCircuits.EC
end
end

-- OAI.NumberTheory.RankCircuits.EC.Ratio
noncomputable section
namespace OAI_S2Pin.NumberTheory.RankCircuits.EC.Model
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.RankCircuits.EC.Model
variable (E : Model) {g : ℂ ≃+* ℂ}

lemma cross_period (x : E.Match g) {l} (hl : E.point l = 0) :
    E.cross x l = g (phase (E.first l) (E.first x)) / phase (E.second l) (E.second x) := by
  rw [cross,E.ratio_period hl]
  ((apply (Monomial.prove (Monomial.div (Monomial.mul (Monomial.mul (Monomial.atom (E.ratio x)) (Monomial.atom (E.ratio l))) (Monomial.div (Monomial.atom (g (phase (E.first l) (E.first x)))) (Monomial.atom (phase (E.second l) (E.second x))))) (Monomial.mul (Monomial.atom (E.ratio x)) (Monomial.atom (E.ratio l)))) (Monomial.div (Monomial.atom (g (phase (E.first l) (E.first x)))) (Monomial.atom (phase (E.second l) (E.second x)))))) <;> first | (intro; ring1) | simp [div_eq_zero_iff, pow_eq_zero_iff', Monomial.int_pow_eq_zero, or_and_right, or_assoc, or_left_comm, or_comm])

lemma ratio_add (x y : E.Match g) :
    E.ratio (x+y) = E.ratio x * E.ratio y * E.polar g x y := by
  change _ = _ * E.cross x y
  unfold cross; ((apply (Monomial.prove (Monomial.atom (E.ratio (x + y))) (Monomial.mul (Monomial.mul (Monomial.atom (E.ratio x)) (Monomial.atom (E.ratio y))) (Monomial.div (Monomial.atom (E.ratio (x + y))) (Monomial.mul (Monomial.atom (E.ratio x)) (Monomial.atom (E.ratio y))))))) <;> first | (intro; ring1) | simp [div_eq_zero_iff, pow_eq_zero_iff', Monomial.int_pow_eq_zero, or_and_right, or_assoc, or_left_comm, or_comm])

lemma polar_self (x : E.Match g) : E.polar g x x = E.ratio x ^ 2 := by
  change E.cross _ _ = _
  rw [cross,ratio_double]
  ((apply (Monomial.prove (Monomial.div (Monomial.nat_pow (Monomial.atom (E.ratio x)) 4) (Monomial.mul (Monomial.atom (E.ratio x)) (Monomial.atom (E.ratio x)))) (Monomial.nat_pow (Monomial.atom (E.ratio x)) 2))) <;> first | (intro; ring1) | simp [div_eq_zero_iff, pow_eq_zero_iff', Monomial.int_pow_eq_zero, or_and_right, or_assoc, or_left_comm, or_comm])

end OAI_S2Pin.NumberTheory.RankCircuits.EC.Model
end

-- OAI.NumberTheory.RankCircuits.EC.Regular
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

namespace Theta

open Filter

variable {T : Theta} {d e : ℤ} {z w : Z} {S S' : Set Z} {f g : Z → ℂ}

lemma Regular.restrict (hf : T.Regular d z S f) (h : S' ⊆ S) :
    T.Regular d z S' f := by
  obtain ⟨_,_,_,_,a,b,c⟩ := hf
  exact ⟨_,_,_,_,a,b,fun x hx ↦ c x (h hx)⟩

lemma Regular.congr (hf : T.Regular d z S f) (h : ∀ x ∈ S, f x = g x) :
    T.Regular d z S g := by
  obtain ⟨_,_,_,_,a,b,c⟩ := hf
  exact ⟨_,_,_,_,a,b,fun x hx ↦ by rw [←h x hx]; exact c x hx⟩

lemma Sec.regular (hf : T.Sec d z f) : T.Regular d z S f :=
  ⟨0,0,_,_,hf.adjust (add_zero _).symm (add_zero _).symm,T.sec_const 1,by simp⟩

lemma Regular.add (hf : T.Regular d z S f) (hg : T.Regular d z S g) :
    T.Regular d z S (fun x ↦ f x + g x) := by
  obtain ⟨_,_,_,_,a,b,c⟩ := hf
  obtain ⟨_,_,_,_,a',b',c'⟩ := hg
  refine ⟨_,_,_,_, ((a.mul b').adjust (add_assoc ..) (add_assoc ..)).add
    ((a'.mul b).adjust (by abel) (by abel)), b.mul b',fun x hx ↦ ?_⟩

  exact ⟨mul_ne_zero (c x hx).1 (c' x hx).1, by rw [(c x hx).2,(c' x hx).2]; ring⟩

lemma Regular.neg (hf : T.Regular d z S f) : T.Regular d z S (fun x ↦ -f x) := by
  obtain ⟨_,_,_,_,a,b,c⟩ := hf
  exact ⟨_,_,_,_,a.neg,b,fun x hx ↦ ⟨(c x hx).1, by rw [(c x hx).2,neg_mul]⟩⟩

lemma Regular.sub (hf : T.Regular d z S f) (hg : T.Regular d z S g) :
    T.Regular d z S (fun x ↦ f x - g x) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

lemma Regular.mul (hf : T.Regular d z S f) (hg : T.Regular e w S g) :
    T.Regular (d+e) (z+w) S (fun x ↦ f x * g x) := by
  obtain ⟨_,_,_,_,a,b,c⟩ := hf
  obtain ⟨_,_,_,_,a',b',c'⟩ := hg
  exact ⟨_,_,_,_, (a.mul a').adjust (add_add_add_comm ..) (add_add_add_comm ..), b.mul b',
    fun x hx ↦ ⟨mul_ne_zero (c x hx).1 (c' x hx).1,
      by rw [(c x hx).2,(c' x hx).2]; ring⟩⟩

lemma Regular.inv (hf : T.Regular d z S f) (h : ∀ x ∈ S, f x ≠ 0) :
    T.Regular (-d) (-z) S (fun x ↦ (f x)⁻¹) := by
  obtain ⟨_,_,_,_,a,b,c⟩ := hf
  refine ⟨_,_,_,_, b.adjust ?_ ?_, a, fun x hx ↦ ?_⟩

  · simp
  · simp
  · rw [(c x hx).2]
    simp [h x hx,(c x hx).1]

lemma Regular.div (hf : T.Regular d z S f) (hg : T.Regular e w S g) (h : ∀ x ∈ S, g x ≠ 0) :
    T.Regular (d-e) (z-w) S (fun x ↦ f x / g x) := by
  simpa [sub_eq_add_neg,div_eq_mul_inv] using hf.mul (hg.inv h)

lemma Regular.translate (hf : T.Regular d z S f) (u : Z) (h : ∀ x ∈ S', x+u ∈ S) :
    T.Regular d (z+d • u) S' fun x ↦ f (x+u) * phase (d • u) x := by
  obtain ⟨_,_,_,_,a,b,c⟩ := hf
  refine ⟨_,_,_,_,(a.translate u).adjust rfl ?_, b.translate u,fun x hx ↦ ?_⟩
  · rw [add_smul]; exact add_add_add_comm ..
  · obtain ⟨ne,e⟩ := c _ (h x hx)
    exact ⟨mul_ne_zero ne (phase.ne_zero _ _),by rw [e,add_smul,phase.add_left]; ring⟩

lemma Regular.pull (hf : T.Regular d z S f) (n : ℤ) (h : ∀ x ∈ S', n • x ∈ S) :
    T.Regular (n^2*d) (n • z) S' fun x ↦ f (n • x) := by
  obtain ⟨_,_,_,_,a,b,c⟩ := hf
  exact ⟨_,_,_,_,(a.pull n).adjust (mul_add ..) (smul_add ..),b.pull n,
    fun x hx ↦ c _ (h x hx)⟩

def Ell (T : Theta) (s : Set Pt) (f : Pt → ℂ) :=
  T.Regular 0 0 (pr ⁻¹' s) (fun x ↦ f (pr x))

variable {s s' : Set Pt} {f g : Pt → ℂ}

lemma Ell.regular (hf : T.Ell s f) : T.Regular 0 0 (pr ⁻¹' s) (fun x ↦ f (pr x)) := hf

lemma Ell.restrict (hf : T.Ell s f) (h : s' ⊆ s) : T.Ell s' f :=
  hf.regular.restrict fun _ hx ↦ h hx

lemma Ell.congr (hf : T.Ell s f) (h : ∀ x ∈ s, f x = g x) : T.Ell s g :=
  hf.regular.congr (fun _ hx ↦ h _ hx)

lemma ell_const (T : Theta) (c : ℂ) : T.Ell s fun _ ↦ c := (T.sec_const c).regular

lemma Ell.neg (hf : T.Ell s f) : T.Ell s fun x ↦ -f x := hf.regular.neg

lemma Ell.add (hf : T.Ell s f) (hg : T.Ell s g) :
    T.Ell s fun x ↦ f x + g x := hf.regular.add hg.regular

lemma Ell.sub (hf : T.Ell s f) (hg : T.Ell s g) :
    T.Ell s fun x ↦ f x - g x := hf.regular.sub hg.regular

lemma Ell.mul (hf : T.Ell s f) (hg : T.Ell s g) :
    T.Ell s fun x ↦ f x * g x := by simpa [Ell] using hf.regular.mul hg.regular

lemma Ell.div (hf : T.Ell s f) (hg : T.Ell s g) (h : ∀ x ∈ s, g x ≠ 0) :
    T.Ell s fun x ↦ f x / g x := by
  simpa [Ell] using hf.regular.div hg.regular (fun _ hx ↦ h _ hx)

lemma Ell.pow (hf : T.Ell s f) (n : ℕ) : T.Ell s fun x ↦ f x ^ n := by
  induction n with
  | zero => simpa using T.ell_const (s := s) 1
  | succ n ih => simpa [pow_succ] using ih.mul hf

lemma Ell.sum {ι : Type*} {t : Finset ι} {f : ι → Pt → ℂ}
    (h : ∀ i ∈ t, T.Ell s (f i)) : T.Ell s fun x ↦ ∑ i ∈ t, f i x := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using T.ell_const (s := s) 0
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj ↦ h _ (by simp [hj]))

lemma Ell.prod {ι : Type*} {t : Finset ι} {f : ι → Pt → ℂ}
    (h : ∀ i ∈ t, T.Ell s (f i)) : T.Ell s fun x ↦ ∏ i ∈ t, f i x := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using T.ell_const (s := s) 1
  | @insert i t hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih fun j hj ↦ h _ (by simp [hj]))

lemma Ell.translate (hf : T.Ell s f) (P : Pt) (h : ∀ x ∈ s', x+P ∈ s) :
    T.Ell s' fun x ↦ f (x+P) := by
  simpa [Ell] using hf.regular.translate P.up (S' := pr ⁻¹' s') (fun x hx ↦ by
    rw [Set.mem_preimage,map_add,pr_up]; exact h _ hx)

lemma Ell.pull (hf : T.Ell s f) (n : ℤ) (h : ∀ x ∈ s', n • x ∈ s) :
    T.Ell s' fun x ↦ f (n • x) := by
  simpa [Ell] using hf.regular.pull n (S' := pr ⁻¹' s') (fun x hx ↦ by
    rw [Set.mem_preimage,map_zsmul]; exact h _ hx)

lemma ell_of_sections {N D : Z → ℂ} (hn : T.Sec d z N) (hd : T.Sec d z D)
    (h : ∀ x, pr x ∈ s → D x ≠ 0 ∧ N x = f (pr x) * D x) : T.Ell s f :=
  ⟨_,_,_,_,hn.adjust (zero_add _).symm (zero_add _).symm,hd,h⟩

lemma Ell.sections (hf : T.Ell s f) :
    ∃ d z N D, T.Sec d z N ∧ T.Sec d z D ∧
      ∀ x, pr x ∈ s → D x ≠ 0 ∧ N x = f (pr x) * D x := by
  simpa [Ell,Regular] using hf

variable (T)

lemma ell_x (h : ∀ x ∈ s, x ≠ 0) : T.Ell s T.x := by
  refine ell_of_sections T.sec_X ((T.sec_sigma.pow 2).adjust (by simp) (by simp)) ?_
  intro u hu
  have hn := h _ hu
  exact ⟨pow_ne_zero _ (by simpa), (T.X_of_ne hn).trans (mul_comm ..)⟩

lemma ell_y (h : ∀ x ∈ s, x ≠ 0) : T.Ell s T.y := by
  refine ell_of_sections T.sec_Y ((T.sec_sigma.pow 3).adjust (by simp) (by simp)) ?_
  intro u hu
  have hn := h _ hu
  exact ⟨pow_ne_zero _ (by simpa), (T.Y_of_ne hn).trans (mul_comm ..)⟩

lemma ell_zeta (n : ℤ) (p q : Pt) (hp : ∀ x ∈ s, n • x+p ≠ 0)
    (hq : ∀ x ∈ s, x+q ≠ 0) :
    T.Ell s fun x ↦ T.zeta (n • x+p) - n * T.zeta (x+q) := by
  have hd := ((T.sec_psi p.up).pull n).mul (T.sec_psi q.up)
  refine ell_of_sections
    (((hd.withZeta n p (by intro u h; simp [h])).sub
      ((hd.residue q (by intro u h; simp [h])).const_mul n)).sec (fun _ ↦ sub_self _))
    hd (fun u hu ↦ ?_)
  constructor
  · simp [hp _ hu,hq _ hu]
  rw [T.withZeta_of_ne _ _ _ (hp _ hu),residue_eq,ite_eq_right (hq _ hu)]
  ring

lemma ell_zeta_sub (p q : Pt) (hp : ∀ x ∈ s, x+p ≠ 0) (hq : ∀ x ∈ s, x+q ≠ 0) :
    T.Ell s fun x ↦ T.zeta (x+p) - T.zeta (x+q) := by
  simpa using T.ell_zeta 1 p q (by simpa) hq

lemma ell_slope (p : Pt) (h : ∀ x ∈ s, x ≠ 0) (hp : ∀ x ∈ s, x+p ≠ 0) :
    T.Ell s fun x ↦ T.slope x p := by
  simpa [slope] using
    (T.ell_zeta_sub p 0 hp (by simpa)).sub (T.ell_const (T.zeta p))

end Theta
end OAI.NumberTheory.RankCircuits.EC
end
end

-- OAI.NumberTheory.RankCircuits.EC.Weierstrass
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

open Filter Function Module

def weights (d : ℕ) : Finset ℕ := (Finset.range (d+1)).erase 1

lemma mem_weights {d i} : i ∈ weights d ↔ i ≤ d ∧ i ≠ 1 := by
  simp [weights,and_comm]

lemma card_weights {d} (hd : 0 < d) : (weights d).card = d := by
  rw [weights,Finset.card_erase_of_mem (by simpa),Finset.card_range]; omega

abbrev Weight (d : ℕ) := ↥(weights d)

def xpow (i : ℕ) := (i - 3*(i % 2))/2
def ypow (i : ℕ) := i % 2

lemma weight_eq {i} (hi : i ≠ 1) : 2*xpow i + 3*ypow i = i := by
  unfold xpow ypow; omega

namespace Theta

variable (T : Theta) {d : ℕ}

def mono (i : ℕ) (P : Pt) : ℂ := T.x P ^ xpow i * T.y P ^ ypow i

def mon (d i : ℕ) (u : Z) : ℂ :=
  T.sigma u ^ (d-i) * T.X u ^ xpow i * T.Y u ^ ypow i

lemma sec_mon {i} (hi : i ∈ weights d) : T.Sec d 0 (T.mon d i) := by
  obtain ⟨le,h⟩ := mem_weights.mp hi
  have := weight_eq h
  exact (((T.sec_sigma.pow _).mul (T.sec_X.pow _)).mul (T.sec_Y.pow _)).adjust
    (by omega) (by simp)

lemma mon_of_ne {i} (hi : i ∈ weights d) {u} (hu : pr u ≠ 0) :
    T.mon d i u = T.sigma u ^ d * T.mono i (pr u) := by
  obtain ⟨le,h⟩ := mem_weights.mp hi
  rw [mon,T.X_of_ne hu,T.Y_of_ne hu,mono,mul_pow,mul_pow,
      ←pow_mul,←pow_mul]
  trans T.sigma u ^ (d-i+(2*xpow i+3*ypow i)) *
    (T.x (pr u) ^ xpow i * T.y (pr u) ^ ypow i)
  · rw [pow_add,pow_add]; ring
  · rw [weight_eq h,Nat.sub_add_cancel le]

lemma mon_top (d) : T.mon d d 0 = (-1) ^ ypow d := by simp [mon]

lemma mon_lower {d i} (h : i < d) : T.mon d i 0 = 0 := by
  simp [mon,show d-i ≠ 0 by omega]

section Leading
variable {ι : Type*} (s : Finset ι) (i : ι → ℕ) (c : ι → ℂ)

lemma leading (hi : Set.InjOn i s) (h : ∀ j ∈ s, i j ≠ 1) (hn : ∃ j ∈ s, c j ≠ 0) :
    ∃ j ∈ s, c j ≠ 0 ∧ ∃ f, T.Sec (i j) 0 f ∧
      f 0 = c j * (-1) ^ ypow (i j) ∧
      ∀ u, pr u ≠ 0 → f u = T.sigma u ^ (i j) *
        ∑ l ∈ s, c l * T.mono (i l) (pr u) := by

  classical
  let t := s.filter fun j ↦ c j ≠ 0
  have nt : t.Nonempty := by simpa [t,Finset.Nonempty]
  obtain ⟨j,hj,max⟩ := t.exists_max_image i nt
  obtain ⟨js,nj⟩ := Finset.mem_filter.mp hj
  have w (l) (hl : l ∈ t) : i l ∈ weights (i j) :=
    mem_weights.mpr ⟨max _ hl,h _ (Finset.mem_filter.mp hl).1⟩
  refine ⟨j,js,nj,_, Sec.sum (s := t) (fun l hl ↦ (T.sec_mon (w l hl)).const_mul (c l)),
    ?_, fun u hu ↦ ?_⟩
  · rw [Finset.sum_eq_single_of_mem j hj,mon_top]
    intro l hl ne
    rw [mon_lower _ ((max _ hl).lt_of_ne (mt (hi (Finset.mem_filter.mp hl).1 js) ne)),mul_zero]
  · rw [←Finset.sum_subset (s₁ := t) (Finset.filter_subset _ s), Finset.mul_sum]
    · refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [T.mon_of_ne (w l hl) hu,mul_left_comm]
    · intro l hl not
      have : c l = 0 := by by_contra e; exact not (Finset.mem_filter.mpr ⟨hl,e⟩)
      rw [this,zero_mul]

lemma mono_indep (hi : Set.InjOn i s) (h : ∀ j ∈ s, i j ≠ 1)
    (eq : ∀ᶠ u in generic, ∑ l ∈ s, c l * T.mono (i l) (pr u) = 0) :
    ∀ j ∈ s, c j = 0 := by
  by_contra! ne
  obtain ⟨j,_,nj,f,hf,f0,e⟩ := T.leading s i c hi h ne
  have fne : f 0 ≠ 0 := by simp [f0,nj]
  refine fne (congrFun (hf.ext_generic (T.sec_zero _ _) ?_) 0)
  filter_upwards [generic_ne 0, eq] with u hu he
  rw [e u hu,he,mul_zero]

end Leading

def monMap (d : ℕ) : (Weight d → ℂ) →ₗ[ℂ] T.space d 0 where
  toFun c := ⟨_, Sec.sum (s := Finset.univ) (fun i _ ↦ (T.sec_mon i.property).const_mul (c i))⟩
  map_add' a b := Subtype.ext (funext fun u ↦ by simp [add_mul,Finset.sum_add_distrib])
  map_smul' c a := Subtype.ext (funext fun u ↦ by simp [Finset.mul_sum,mul_assoc])

lemma monMap_apply (c : Weight d → ℂ) (u) :
    (T.monMap d c).val u = ∑ i, c i * T.mon d i u := rfl

lemma sum_mon_of_ne (c : Weight d → ℂ) {u} (hu : pr u ≠ 0) :
    (∑ i, c i * T.mon d i u) = T.sigma u ^ d * ∑ i, c i * T.mono i (pr u) := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [T.mon_of_ne i.property hu,mul_left_comm]

lemma monMap_bijective (d) : Bijective (T.monMap d) := by
  have inj : Injective (T.monMap d) := by
    rw [injective_iff_map_eq_zero]
    intro c e
    funext j
    refine T.mono_indep Finset.univ Subtype.val c Subtype.val_injective.injOn
      (fun i _ ↦ (mem_weights.mp i.property).2) ?_ j (Finset.mem_univ _)
    filter_upwards [generic_ne 0] with u hu
    have h : (T.monMap d c).val u = 0 := by rw [e]; rfl
    rw [monMap_apply,T.sum_mon_of_ne _ hu] at h
    exact (mul_eq_zero.mp h).resolve_left (by simp [hu])
  refine ⟨inj,?_⟩
  rcases Nat.eq_zero_or_pos d with rfl|pos
  · intro f
    let i : Weight 0 := ⟨0,by simp [mem_weights]⟩
    refine ⟨Pi.single i (f.val 0), Subtype.ext (funext fun u ↦ ?_)⟩
    rw [monMap_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · have h : T.Sec 0 0 f.val := f.property
      rw [Pi.single_eq_same,h.constant 0 u]
      simp [i,mon,xpow,ypow]
    · intro j _ ne
      simp [ne]

  · refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp inj
    have h := T.rr 0 (show (0:ℤ)<d by omega)
    simp [Weight,card_weights pos]
    omega

def coeff (d : ℕ) : T.space d 0 ≃ₗ[ℂ] (Weight d → ℂ) :=
  (LinearEquiv.ofBijective _ (T.monMap_bijective d)).symm

lemma coeff_expansion (f : T.space d 0) (u) :
    f.val u = ∑ i, T.coeff d f i * T.mon d i u :=
  congrArg (fun x ↦ x.val u) ((T.coeff d).symm_apply_apply f).symm

lemma Sec.expansion {T : Theta} {f} (hf : T.Sec d 0 f) :
    ∃ c : Weight d → ℂ, ∀ u, f u = ∑ i, c i * T.mon d i u := ⟨_, T.coeff_expansion ⟨f,hf⟩⟩

end Theta
end OAI.NumberTheory.RankCircuits.EC
end
end

-- OAI.NumberTheory.RankCircuits.EC.Weight
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Geo

variable (E : Geo) (w : World)

def polarN (P) := (E.quad w).diff P

lemma polarN_def (P Q) :
    E.polarN w P Q = E.logN w (P+Q) - E.logN w P - E.logN w Q := rfl

lemma polarN_swap (P Q) : E.polarN w P Q = E.polarN w Q P := (E.quad w).symm P Q

lemma polarN_tors {P} (hp : IsOfFinAddOrder P) (Q) : E.polarN w P Q = 0 := by
  rw [polarN_swap,polarN_def,E.logN_add_tors w Q hp,E.logN_tors w hp]; ring

def weight (d : ℤ) (z x : Z) := Real.exp (d * E.logN w (pr x) + E.polarN w (pr x) (pr z))

lemma weight_pos (d z x) : 0 < E.weight w d z x := Real.exp_pos _

lemma weight_add (d e z t x) :
    E.weight w (d+e) (z+t) x = E.weight w d z x * E.weight w e t x := by
  simp only [weight,Int.cast_add,map_add,←Real.exp_add]; congr 1; ring

lemma weight_zero (d x) : E.weight w d 0 x = Real.exp (d * E.logN w (pr x)) := by simp [weight]

@[simp] lemma weight_zero_zero (x) : E.weight w 0 0 x = 1 := by simp [weight_zero]

lemma weight_tors (d z) {x} (hx : IsOfFinAddOrder (pr x)) : E.weight w d z x = 1 := by
  simp [weight,E.polarN_tors w hx,E.logN_tors w hx]

@[simp] lemma weight_at_zero (d z) : E.weight w d z 0 = 1 := E.weight_tors w d z (by simp)

lemma weight_sub (d e z t x) :
    E.weight w (d-e) (z-t) x = E.weight w d z x / E.weight w e t x := by
  rw [eq_div_iff (E.weight_pos ..).ne',←weight_add,sub_add_cancel,sub_add_cancel]

lemma weight_relabel {z t} (h : pr z = pr t) (d x) :
    E.weight w d z x = E.weight w d t x := by rw [weight,weight,h]

lemma weight_translate (d z x y) :
    E.weight w d z (x+y) = E.weight w d (z+d • y) x * E.weight w d z y := by
  simp only [weight,map_add,map_zsmul,zsmul_eq_mul,←Real.exp_add]
  rw [polarN_swap,map_add,←E.polarN_swap w (pr x),←E.polarN_swap w (pr y),
    E.polarN_def w (pr x) (pr y)]
  congr 1; ring

lemma weight_pull (m : ℤ) (d z x) :
    E.weight w d z (m • x) = E.weight w (m^2*d) (m • z) x := by
  simp only [weight,map_zsmul,(E.quad w).zsmul]
  rw [polarN_swap,map_zsmul,polarN_swap]; push_cast; ring_nf

lemma weight_pow (n : ℕ) (d z x) :
    E.weight w (n*d) (n • z) x = E.weight w d z x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,←ih,←weight_add,succ_nsmul,Nat.cast_succ,add_mul,one_mul]

lemma cost_psi (z x) :
    w.v (E.T.psi z x) / E.weight w 1 z x =
    Real.exp (E.logN w (pr z)) * E.delta w (pr x + pr z) := by
  rw [E.v_psi,weight,polarN_def,Int.cast_one,one_mul]
  have he : Real.exp (E.logN w (pr x + pr z)) =
      Real.exp (E.logN w (pr z)) *
      Real.exp (E.logN w (pr x) + (E.logN w (pr x + pr z) -
        E.logN w (pr x) - E.logN w (pr z))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he, ← mul_assoc, mul_div_cancel_right₀ _ (Real.exp_ne_zero _)]
  exact mul_comm _ _

lemma cost_psi_ratio {z} (nz : pr z ≠ 0) (x) :
    w.v (E.T.psi z x / E.T.sigma z) / E.weight w 1 z x =
    E.delta w (pr x + pr z) / E.delta w (pr z) := by
  rw [map_div₀, div_right_comm, E.cost_psi, E.metric,
    mul_comm (E.delta w (pr z)), mul_div_mul_left _ _ (Real.exp_ne_zero _)]

lemma weight_prod_psi {n} (a : Fin n → Z) (x) :
    E.weight w n (∑ i, a i) x = ∏ i, E.weight w 1 (a i) x := by
  simp [weight,map_sum, ←Real.exp_sum, Finset.sum_add_distrib]

lemma cost_factor {d z f} (hf : E.T.Sec d z f) (ne : f ≠ 0) :
    ∃ (n : ℕ) (P : Fin n → Pt) (c : ℝ), d = n ∧ 0 < c ∧
      ∀ x, w.v (f x) / E.weight w d z x = c * ∏ i, E.delta w (pr x - P i) := by
  obtain ⟨n,a,l,c,rfl,h,rfl,hc,e⟩ := hf.factor ne
  refine ⟨n, fun i ↦ -pr (a i), w.v c * ∏ i, Real.exp (E.logN w (pr (a i))), rfl,
    mul_pos (w.v.pos hc) (Finset.prod_pos fun _ _ ↦ Real.exp_pos _),fun x ↦ ?_⟩
  rw [E.weight_relabel w (show pr (l + ∑ i, a i) = pr (∑ i, a i) by rw [map_add,h,zero_add]),
    weight_prod_psi,e,map_mul,map_mul,map_pow,OAI_S2Pin.NumberTheory.RankCircuits.EC.World.v_phase,one_pow,mul_one,map_prod,
    mul_div_assoc,←Finset.prod_div_distrib]
  simp only [cost_psi,Finset.prod_mul_distrib,sub_neg_eq_add,mul_assoc]

lemma cost_zero (d z x) (v : ℂ) :
    w.v v / E.weight w d z x = 0 ↔ v = 0 := by
  simp [weight]

lemma cost_bound_factor {d z f} (hf : E.T.Sec d z f) :
    ∃ (P : Fin d.toNat → Pt) (c : ℝ), 0 ≤ c ∧
      ∀ x, w.v (f x) / E.weight w d z x = c * ∏ i, E.delta w (pr x - P i) := by
  by_cases ne : f = 0
  · exact ⟨0,0,le_rfl,by simp [ne]⟩
  · obtain ⟨n,P,c,rfl,h,e⟩ := E.cost_factor w hf ne
    rw [Int.toNat_natCast]
    exact ⟨P,c,h.le,e⟩

end OAI.NumberTheory.RankCircuits.EC.Geo
end
end

-- OAI.NumberTheory.RankCircuits.Torque.Stairs.Tooth
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Stairs

open Tally NSA Growth ScaleSeq HX HX.Obj

variable (G : Scale)

open Classical in
set_option synthInstance.maxSize 2048 in
def count : (fixed ℕ) := if G.Mod (Q 400000) then QN 400000 else 1

set_option synthInstance.maxSize 2048 in
lemma count_of (h : G.Mod (Q 400000)) : count G = QN 400000 := by simp [count,h]

set_option synthInstance.maxSize 2048 in
lemma count_pos : 0 < count G := by unfold count; split; exact QN_pos _; simp

set_option synthInstance.maxSize 2048 in
lemma count_spec : 1 ≤ (count G : (fixed ℝ)) ∧ G.Mod (count G : (fixed ℝ)) := by
  constructor
  · simpa using (hnatCast_le (α:=ℝ)).mpr (hnat_lt.mp (count_pos G))
  · unfold count
    split
    · exact ‹G.Mod (Q 400000)›
    · rw [hnatCast_one]
      exact G.mod_one

set_option synthInstance.maxSize 2048 in
def step : (fixed ℝ) := (count G : (fixed ℝ))⁻¹

set_option synthInstance.maxSize 2048 in
lemma step_of (h : G.Mod (Q 400000)) : step G = (Q 400000)⁻¹ := by
  rw [step,count_of G h]; rfl

set_option synthInstance.maxSize 2048 in
private lemma stepPos (G : Scale) : 0 < step G :=
  inv_pos.mpr (lt_of_lt_of_le zero_lt_one (count_spec G).1)

private lemma stepMod (G : Scale) : G.Mod (step G) :=
  G.mod_one.of_between (stepPos G).le (inv_le_one_of_one_le₀ (count_spec G).1)

def grid : Grain G := .line G (-(1/2)) (step G) (count G)
  (G.mod_one.of_between (x:=1/2) (by norm_num) (by norm_num)).neg
  (stepMod G) (count_spec G).2

set_option synthInstance.maxSize 2048 in
lemma grid_mesh : (grid G).HasMesh (-(1/2)) (1/2) (step G) (step G) := by
  have h : (count G : Hy ℝ) * step G = 1 :=
    mul_inv_cancel₀ (lt_of_lt_of_le zero_lt_one (count_spec G).1).ne'
  have e : (1/2 : Hy ℝ) = -(1/2) + count G * step G := by rw [h]; ring
  nth_rw 2 [e]
  exact Grain.line_mesh (stepPos G).le

set_option synthInstance.maxSize 2048 in
@[simp] lemma lo : (grid G).lo = -(1/2) := (grid_mesh G).lo

set_option synthInstance.maxSize 2048 in
@[simp] lemma hi : (grid G).hi = 1/2 := (grid_mesh G).hi

variable {G} (i : (grid G).cell)

set_option synthInstance.maxSize 2048 in
lemma width : (grid G).width i = step G :=
  le_antisymm ((grid_mesh G).upper i) ((grid_mesh G).lower i)

set_option synthInstance.maxSize 2048 in
lemma mass : (grid G).mass i = G.res (step G) := by rw [Grain.mass_eq,width]

set_option synthInstance.maxSize 2048 in
def frac : (fixed ℝ) :=
  ((grid G).left i + (grid G).right i)/2 + 1/2

set_option synthInstance.maxSize 2048 in
def StairFrac (r : (fixed ℝ)) := 0 < r ∧ r < 1

set_option synthInstance.maxSize 2048 in
lemma frac_spec :
    frac i = (grid G).right i + 1/2 - step G / 2 ∧
    step G / 2 ≤ frac i ∧ frac i ≤ 1 - step G / 2 := by
  have w := width i
  unfold Grain.width at w
  have l := (grid G).lo_le_left i
  have r := (grid G).right_le_hi i
  rw [lo] at l; rw [hi] at r
  unfold frac; constructor
  · linarith
  · constructor <;> linarith

set_option synthInstance.maxSize 2048 in
lemma part : StairFrac (frac i) := by
  obtain ⟨_,l,r⟩ := frac_spec i
  have := stepPos G
  constructor <;> linarith

set_option synthInstance.maxSize 2048 in
lemma frac_mono {i j : (grid G).cell} (h : (grid G).right i ≤ (grid G).right j) :
    frac i ≤ frac j := by rw [(frac_spec i).1,(frac_spec j).1]; gcongr

set_option synthInstance.maxSize 2048 in
lemma minus_mem {t} (h : t ∈ grid G) : -t ∈ grid G := by
  obtain ⟨j,le,rfl⟩ := Grain.line_mem.mp h
  apply Grain.line_mem.mpr
  obtain ⟨k,a,b,u,v⟩ := pair_rep_hy (count G) j
  refine ⟨count G - j, (ple (ps u v) u).mpr (Filter.Eventually.of_forall fun _ => Nat.sub_le ..), ?_⟩
  have e : ((count G - j : Hy ℕ) : Hy ℝ) = count G - (j : Hy ℝ) := by
    apply ((phnat (α:=ℝ) (ps u v)).eq_iff (ps (phnat u) (phnat v))).mpr
    exact ((ple v u).mp le).mono fun i hi => Nat.cast_sub hi
  have h : (count G : Hy ℝ) * step G = 1 :=
    mul_inv_cancel₀ (lt_of_lt_of_le zero_lt_one (count_spec G).1).ne'
  rw [e,sub_mul,h]
  ring

set_option synthInstance.maxSize 2048 in
def mirror : (grid G).cell :=
  (grid G).cellAt (-(grid G).left i) (by
    unfold Grain.Inside
    constructor <;> linarith [lo G,hi G,(grid G).cell_bounds i])

set_option synthInstance.maxSize 2048 in
lemma legal_mirror : Legal (@mirror G) := by
  refine legal_fun fun P a ha => ?_
  have g := legal_auto (grid G) P
  exact ((Grain.legal_cellAt.map g).app
    (Lift.plot_map (fun x : ℝ => -x) (Grain.plot_left g ha))).app (plot_proof _)

set_option synthInstance.maxSize 2048 in
lemma mirror_right : (grid G).right (mirror i) = -(grid G).left i := by
  exact (Grain.right_cellAt (s:=grid G) (t:= -(grid G).left i)
    (by unfold Grain.Inside; constructor <;> linarith [lo G,hi G,(grid G).cell_bounds i])).trans
      (Grain.ceil_of_mem (minus_mem ((grid G).left_mem i)))

set_option synthInstance.maxSize 2048 in
lemma mirror_left : (grid G).left (mirror i) = -(grid G).right i := by
  have a := width i
  have b := width (mirror i)
  unfold Grain.width at a b
  linarith [mirror_right i]

set_option synthInstance.maxSize 2048 in
lemma mirror_invol : Function.Involutive (@mirror G) := by
  intro j; apply Grain.right_injective; rw [mirror_right,mirror_left,neg_neg]

set_option synthInstance.maxSize 2048 in
lemma mirror_frac : frac (mirror i) = 1 - frac i := by
  rw [frac,frac,mirror_left,mirror_right]
  ring

set_option synthInstance.maxSize 2048 in
private lemma fm (i : (grid G).cell) : G.Mod (frac i) :=
  G.mod_one.of_between (part i).1.le (part i).2.le

def wish : G.R := 1 - G.res' (frac i) (fm i)

set_option synthInstance.maxSize 2048 in
lemma legal_wish : Legal (@wish G) := by
  refine legal_fun fun P a ha => ?_
  have g := legal_auto (grid G) P
  have t := Lift.plot_map₂ (fun x y : ℝ => x+y) (Grain.plot_left g ha) (Grain.plot_right g ha)
  have b := Lift.plot_map₂ (fun x y : ℝ => x/y) t (legal_auto (2 : Hy ℝ) P)
  have c := Lift.plot_map₂ (fun x y : ℝ => x+y) b (legal_auto (1/2 : Hy ℝ) P)
  exact (Scale.legal_sub.map (legal_auto (1 : G.R) P)).app
    ((G.legal_res'.map c).app (plot_proof fun j => fm (a j)))

set_option synthInstance.maxSize 2048 in
def avg (f : (grid G).cell → G.R) : G.R := Scale.sum (fun i => (grid G).mass i * f i)

set_option synthInstance.maxSize 2048 in
lemma legal_avg : Legal (@avg G) := by
  refine legal_fun fun P f hf => ?_
  refine ((Scale.legal_sum.map (legal_auto (grid G).cell P)).app
    (plot_proof fun _ => (inferInstance : G.Small (grid G).cell))).app ?_
  exact plot_fun fun W r _ h => (Scale.legal_mul.map
    ((Grain.legal_mass.map (legal_auto (grid G) W)).app h)).app ((hf.reindex r).app h)

set_option synthInstance.maxSize 2048 in
lemma wish_eq : wish i = 1 - G.res (frac i) := rfl

set_option synthInstance.maxSize 2048 in
lemma mirror_wish : wish (mirror i) = 1 - wish i := by
  rw [wish_eq,wish_eq,mirror_frac,Scale.res_sub G.mod_one (fm i),Scale.res_one]

set_option synthInstance.maxSize 2048 in
@[simp] lemma res_lo : G.res (grid G).lo = -(1/2) := by
  rw [lo]
  exact Scale.res_val (-(1/2) : G.R)

set_option synthInstance.maxSize 2048 in
@[simp] lemma res_hi : G.res (grid G).hi = 1/2 := by
  rw [hi]
  exact Scale.res_val (1/2 : G.R)

set_option synthInstance.maxSize 2048 in
lemma avg_const (c : G.R) : avg (fun _ => c) = c := by
  have h : Scale.sum (grid G).mass = 1 := by
    rw [Grain.sum_mass,res_hi,res_lo]; ring
  calc
    _ = Scale.sum (grid G).mass * c := by
      rw [avg,mul_comm _ c,← Scale.sum_mul c (Grain.legal_mass.app (legal_auto (grid G)))]
      exact congrArg Scale.sum (funext fun j => mul_comm _ _)
    _ = c := by rw [h,one_mul]

set_option synthInstance.maxSize 2048 in
lemma avg_mul (f : (grid G).cell → G.R) (c : G.R) (hf : Legal f := by solve_by_elim [legal_all,legal_ieval_const,Legal.app,Legal.map,Legal.plot,Plot.app,legal_fun,plot_fun]) :
    avg (fun i => f i * c) = avg f * c := by
  unfold avg
  rw [mul_comm _ c,← Scale.sum_mul c (legal_bin Scale.legal_mul
    (Grain.legal_mass.app (legal_auto (grid G))) hf)]
  apply congrArg Scale.sum
  funext j
  ring

set_option synthInstance.maxSize 2048 in
lemma avg_sub (f g : (grid G).cell → G.R)
    (hf : Legal f := by solve_by_elim [legal_all,legal_ieval_const,Legal.app,Legal.map,Legal.plot,Plot.app,legal_fun,plot_fun]) (hg : Legal g := by solve_by_elim [legal_all,legal_ieval_const,Legal.app,Legal.map,Legal.plot,Plot.app,legal_fun,plot_fun]) :
    avg (fun i => f i - g i) = avg f - avg g := by
  unfold avg
  have l := Grain.legal_mass.app (legal_auto (grid G))
  rw [← Scale.sum_sub (legal_bin Scale.legal_mul l hf) (legal_bin Scale.legal_mul l hg)]
  exact congrArg Scale.sum (funext fun j => mul_sub _ _ _)

set_option synthInstance.maxSize 2048 in
lemma avg_wish : avg (@wish G) = 1/2 := by
  have e : avg (fun i => 1 - wish i) = avg (@wish G) := by
    unfold avg
    refine Scale.sum_bij mirror legal_mirror mirror_invol.bijective
      (legal_bin Scale.legal_mul (Grain.legal_mass.app (legal_auto (grid G))) legal_wish) ?_
    intro i
    rw [mirror_wish,mass,mass]
  rw [avg_sub (fun _ => 1) wish (legal_fun fun P _ _ => legal_auto _ P) legal_wish,avg_const] at e
  linarith

set_option synthInstance.maxSize 2048 in
lemma avg_mono {f g : (grid G).cell → G.R} (h : ∀ i, f i ≤ g i)
    (hf : Legal f := by solve_by_elim [legal_all,legal_ieval_const,Legal.app,Legal.map,Legal.plot,Plot.app,legal_fun,plot_fun]) (hg : Legal g := by solve_by_elim [legal_all,legal_ieval_const,Legal.app,Legal.map,Legal.plot,Plot.app,legal_fun,plot_fun]) : avg f ≤ avg g := by
  unfold avg
  have l := Grain.legal_mass.app (legal_auto (grid G))
  refine Scale.sum_mono (legal_bin Scale.legal_mul l hf) (legal_bin Scale.legal_mul l hg) ?_
  exact fun i => mul_le_mul_of_nonneg_left (h i) (Grain.mass_nonneg _ _)

set_option synthInstance.maxSize 2048 in
lemma avg_abs {f : (grid G).cell → G.R} {d : G.R} (h : ∀ i, |f i| ≤ d)
    (hf : Legal f := by solve_by_elim [legal_all,legal_ieval_const,Legal.app,Legal.map,Legal.plot,Plot.app,legal_fun,plot_fun]) : |avg f| ≤ d := by
  rw [abs_le]
  have c (x : G.R) : Legal (fun _ : (grid G).cell => x) := legal_fun fun P _ _ => legal_auto x P
  exact ⟨(avg_const _).symm.le.trans (avg_mono (fun i => neg_le_of_abs_le (h i)) (c _) hf),
    (avg_mono (g := fun _ => d) (fun i => le_of_abs_le (h i)) hf (c d)).trans (avg_const _).le⟩

end OAI.NumberTheory.RankCircuits.Stairs
end
end

-- OAI.NumberTheory.EllipticRank.Brief.Star
section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Growth

namespace Transfer.Prog
open Budget GermKit

variable {b : Budget}

theorem brief_empty : Brief b empty := .standard ..

theorem brief_push (Γ : Type u) (α : Γ → Type v) (A : Obj) (e : Env Γ) (x : A)
    (he : Brief b e) (hx : Brief b x) : Brief b (push Γ α A e x) := by
  apply Has.brief
  have eq : push Γ α A e x = Lift.map₂ (pushDyn α) e (ibox x) := by
    rw [push_impl, pushImpl, Lift.map₂, germEquiv_ibox]
  rw [eq]
  exact he.has.map₂ (pushDyn α) hx

theorem brief_assumeProof (Γ : Type u) (P : Γ → Prop) (p : Prop) (e : Env Γ) (x : p)
    (he : Brief b e) : Brief b (assumeProof Γ P p e x) := by
  apply Has.brief
  rw [assumeProof_impl]
  change b.Has (Lift.map (assertDyn P) e)

  exact he.has.map (assertDyn P)

theorem brief_readType (Γ : Type u) (F : Γ → Type v) (e : Env Γ) (he : Brief b e) :
    Brief b (readType Γ F e) := by
  apply Has.brief
  rw [readType_impl]
  change b.Has (Lift.map (fun γ => Option.elim γ PEmpty F) e)

  exact he.has.map (fun γ => Option.elim γ PEmpty F)

theorem brief_read (Γ : Type u) (α : Γ → Type v) (f : ∀ γ, α γ)
    (e : Env Γ) (A : Obj) (h : Fits Γ α f e A) (he : Brief b e) :
    Brief b (read Γ α f e A h) := by
  let g (o : Option Γ) : D := o.elim ⟨PUnit,PUnit.unit⟩ (fun γ => ⟨_,f γ⟩)
  have eq : ibox (read Γ α f e A h) = Lift.map g e := by
    apply (germEquiv _).injective
    rw [germEquiv_ibox,read_impl,readImpl,Lift.map,Equiv.apply_symm_apply]
    exact payload_fromPayload A (result f e) h
  rw [Brief,eq]
  exact he.has.map g

end Transfer.Prog

theorem Brief.standard₀ (b : Budget) (α : Type u) (x : α) :
    @Brief b (fixed α) (GermKit.U.standard x) := standard b x

theorem Brief.rewrite (b : Budget) (A : Obj) (x y : A) (h : x = y) (p : Brief b y) :
    Brief b x := h.symm ▸ p

open ShelfModel GermKit Transfer.Prog in
theorem Brief.rebuild (j : Stage) (b : Budget) (A : Obj.{u}) (x : A)
    (Γ : Type v) (e : Env Γ) (he : Brief b e)
    (α : Γ → Type u) (f : ∀ γ, α γ) (s : Sample → Γ)
    (h : Models j e s) (hx : Rep j x (fun i => f (s i))) : Brief b x := by
  let g (o : Option Γ) : D := o.elim ⟨PUnit,PUnit.unit⟩ (fun γ => ⟨_,f γ⟩)
  have eq : ibox x = Lift.map g e := by
    apply (germEquiv _).injective
    rw [germEquiv_ibox, Lift.map,Equiv.apply_symm_apply,hx,h]
    rfl
  rw [Brief,eq]
  exact he.has.map g

theorem Budget.refl (b : Budget) : b ≤ b := le_rfl
theorem Budget.trans (a b c : Budget) (h : a ≤ b) (f : b ≤ c) : a ≤ c := le_trans h f
end OAI.NumberTheory.RankCircuits.NSA
end
end

-- OAI.NumberTheory.EllipticRank.Oscillator.Terse
section
namespace OAI.NumberTheory.RankCircuits.Igneous
noncomputable section
open NSA ScaleSeq

def terseBudget : Budget := ⟨0, QS 30000⟩

abbrev Terse {I : Obj} (x : I) := Brief terseBudget x

abbrev ThinArrow {I J : Obj} (f : (OAI.NumberTheory.RankCircuits.NSA.Arr I J)) := BriefArrow terseBudget f
end
end OAI.NumberTheory.RankCircuits.Igneous
end

-- OAI.NumberTheory.RankCircuits.EC.Head
-- Reused 26 checked declarations from Conjectures.Bsd.LfunctionRational.Part58

-- OAI.NumberTheory.RankCircuits.Torque.Stairs.Ramp
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Stairs

open NSA Growth ScaleSeq HX HX.Obj

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj}
variable (tail : (fixed ℝ) → V.Sub) (P : V.Flag)

set_option synthInstance.maxSize 2048 in
structure Follows : Prop where
  on : P.On (grid G)
  right (i) : P.cut ((grid G).right i) = tail (frac i)

set_option synthInstance.maxSize 2048 in
structure Fair : Prop extends Follows tail P where
  bell (i) : (tail (frac i)).dim = wish i * V.dim

set_option synthInstance.maxSize 2048 in
def Nested :=
  ∀ ⦃r q⦄, StairFrac r → StairFrac q → r ≤ q → tail q ≤ tail r

open Classical in
set_option synthInstance.maxSize 2048 in
def nest (i : (grid G).cell) : V.Sub :=
  OAI.NumberTheory.RankCircuits.HX.Obj.Sub.join (fun j : (grid G).cell => if frac i ≤ frac j then tail (frac j) else ⊥)

set_option synthInstance.maxSize 2048 in
private lemma lfrac : Legal (@frac G) := by
  refine legal_fun fun P a ha => ?_
  have g := legal_auto (grid G) P
  exact Lift.plot_map₂ (fun x y : ℝ => x+y)
    (Lift.plot_map₂ (fun x y : ℝ => x/y)
      (Lift.plot_map₂ (fun x y : ℝ => x+y) (Grain.plot_left g ha) (Grain.plot_right g ha))
      (legal_auto (2 : Hy ℝ) P)) (legal_auto (1/2 : Hy ℝ) P)

open Classical in
private lemma lbranch : Legal (fun (V : C.Obj) (a : Hy ℝ → V.Sub) (i j : (grid G).cell) =>
    if frac i ≤ frac j then a (frac j) else ⊥) := by
  refine legal_fun fun _ _ v => plot_fun fun _ r _ h =>
    plot_fun fun _ q _ x => plot_fun fun P u _ y => ?_
  have t := lfrac.map y
  exact plot_ite (legal_truth.map (Lift.plot_map₂ (fun a b : ℝ => a ≤ b)
    (lfrac.map (x.reindex u)) t)) (((h.reindex q).reindex u).app t)
    (Sub.legal_bot.map (((v.reindex r).reindex q).reindex u))

lemma legal_nest : Legal (@nest G _ C) := by
  refine legal_fun fun _ _ v => plot_fun fun _ r _ h => plot_fun fun P q _ i => ?_
  have a := (v.reindex r).reindex q
  exact (((Sub.legal_join.map (legal_auto (grid G).cell P)).app
    (plot_proof fun _ => (inferInstance : G.Small (grid G).cell))).app a).app
    (((lbranch.map a).app (h.reindex q)).app i)

set_option synthInstance.maxSize 2048 in
lemma nest_le {i : (grid G).cell} {u}
    (l : Legal tail := by solve_by_elim [legal_all,legal_ieval_const,Legal.app,Legal.map,Legal.plot,Plot.app,legal_fun,plot_fun]) :
    nest tail i ≤ u ↔ ∀ j : (grid G).cell, frac i ≤ frac j → tail (frac j) ≤ u := by
  rw [nest,Sub.join_le_iff (((lbranch.app (legal_auto V)).app l).app (legal_auto i))]
  refine forall_congr' fun j => ?_
  split <;> simp_all

set_option synthInstance.maxSize 2048 in
lemma nest_nested (l : Legal tail) : Flag.Nested (nest tail) := by
  intro i j h
  apply (nest_le tail).mpr
  intro k hk
  exact (nest_le tail (i := i)).mp le_rfl k ((frac_mono h.le).trans hk)

set_option synthInstance.maxSize 2048 in
def ramp (l : Legal tail := by solve_by_elim [legal_all,legal_ieval_const,Legal.app,Legal.map,Legal.plot,Plot.app,legal_fun,plot_fun]) : V.Flag :=
  Flag.steps (grid G) (nest tail) (nest_nested tail l) ((legal_nest.app (legal_auto V)).app l)

set_option synthInstance.maxSize 2048 in
lemma legal_ramp : Legal (@ramp G _ C) := by
  refine legal_fun fun _ _ v => plot_fun fun _ r _ h => plot_fun fun P q _ l => ?_
  have a := (v.reindex r).reindex q
  exact ((((Flag.legal_steps.map a).app (legal_auto (grid G) P)).app
    ((legal_nest.map a).app (h.reindex q))).app (plot_proof _)).app (plot_proof _)

set_option synthInstance.maxSize 2048 in
lemma on_ramp (l) : (ramp tail l).On (grid G) := Flag.steps_on ..

variable {tail P}

set_option synthInstance.maxSize 2048 in
lemma Nested.follows (h : Nested tail) (l : Legal tail := by solve_by_elim [legal_all,legal_ieval_const,Legal.app,Legal.map,Legal.plot,Plot.app,legal_fun,plot_fun]) :
    Follows tail (ramp tail l) := by
  refine ⟨on_ramp .., fun i => ?_⟩
  rw [ramp,Flag.steps_cut_right]
  exact le_antisymm ((nest_le tail).mpr fun j => h (part i) (part j))
    ((nest_le tail (i := i)).mp le_rfl i le_rfl)

set_option synthInstance.maxSize 2048 in
lemma Nested.fair (h : Nested tail)
    (d : ∀ r, StairFrac r → (tail r).dim = (1-G.res r)*V.dim)
    (l : Legal tail := by solve_by_elim [legal_all,legal_ieval_const,Legal.app,Legal.map,Legal.plot,Plot.app,legal_fun,plot_fun]) : Fair tail (ramp tail l) :=
  ⟨h.follows, fun i => d _ (part i)⟩

set_option synthInstance.maxSize 2048 in
lemma Follows.cell (h : Follows tail P) {i t} (m : (grid G).Has i t) :
    P.cut t = tail (frac i) := (h.on.cell m).trans (h.right i)

set_option synthInstance.maxSize 2048 in
lemma box_of_on (h : P.On (grid G)) : P.box (1/2) := by simpa using h.within

set_option synthInstance.maxSize 2048 in
lemma Follows.box (h : Follows tail P) : P.box (1/2) := box_of_on h.on

set_option synthInstance.maxSize 2048 in
lemma box_ramp {l} : (ramp tail l).box (1/2) := box_of_on (on_ramp ..)

variable (G) (x y : (fixed ℝ))

open Classical in
set_option synthInstance.maxSize 2048 in
def point : (fixed ℝ) :=
  if h : (grid G).Inside x then frac ((grid G).cellAt x h)
  else if x ≤ (grid G).lo then 0 else 1

variable {G x y}

set_option synthInstance.maxSize 2048 in
lemma point_of {i} (h : (grid G).Has i x) : point G x = frac i := by
  simp [point,dite_eq_left h.inside,h.cellAt]

set_option synthInstance.maxSize 2048 in
lemma point_low (h : x ≤ (grid G).lo) : point G x = 0 := by
  have n : ¬(grid G).Inside x := fun k => h.not_gt k.1
  rw [point,dite_eq_right n,ite_eq_left h]

set_option synthInstance.maxSize 2048 in
lemma point_high (h : (grid G).hi < x) : point G x = 1 := by
  have n : ¬(grid G).Inside x := fun k => h.not_ge k.2
  rw [point,dite_eq_right n,ite_eq_right (((grid G).lo_le_hi.trans_lt h).not_ge)]

set_option synthInstance.maxSize 2048 in
lemma point_mem (G : Scale) (x : (fixed ℝ)) : 0 ≤ point G x ∧ point G x ≤ 1 := by
  unfold point; split
  · exact ⟨(part _).1.le,(part _).2.le⟩
  · split <;> simp

set_option synthInstance.maxSize 2048 in
lemma point_mono (G : Scale) : Monotone (point G) := by
  intro x y e
  rcases (grid G).cases x with h|h|⟨i,h⟩
  · rw [point_low h]; exact (point_mem ..).1
  · rw [point_high h,point_high (h.trans_le e)]
  rw [point_of h]
  rcases (grid G).cases y with k|k|⟨j,k⟩
  · exact (h.inside.1.not_ge (e.trans k)).elim
  · rw [point_high k]
    exact (part i).2.le
  rw [point_of k]
  exact frac_mono (h.mono k e)

set_option synthInstance.maxSize 2048 in
lemma point_speed (G : Scale) (x : (fixed ℝ)) :
    (point G x < 1 → x + 1/2 - step G/2 ≤ point G x) ∧
    (0 < point G x → point G x ≤ x + 1/2 + step G/2) := by
  have pos := stepPos G
  rcases (grid G).cases x with h|h|⟨i,h⟩
  · rw [point_low h]; rw [lo] at h
    constructor <;> intro p <;> linarith
  · rw [point_high h]; rw [hi] at h
    constructor <;> intro p <;> linarith
  rw [point_of h]
  have w := width i
  unfold Grain.width at w
  constructor <;> intro <;> linarith [(frac_spec i).1,h.1,h.2]

set_option synthInstance.maxSize 2048 in
lemma speed (h : point G x < point G y) :
    x < y ∧ point G y - point G x ≤ y - x + step G := by
  exact ⟨(point_mono G).reflect_lt h, by
    linarith [(point_speed G x).1 (h.trans_le (point_mem ..).2),
      (point_speed G y).2 ((point_mem ..).1.trans_lt h)]⟩

set_option synthInstance.maxSize 2048 in
lemma Follows.cases (h : Follows tail P) (x : (fixed ℝ)) :
    (point G x = 0 ∧ P.cut x = ⊤) ∨ (point G x = 1 ∧ P.cut x = ⊥) ∨
    (StairFrac (point G x) ∧ P.cut x = tail (point G x)) := by
  rcases (grid G).cases x with k|k|⟨i,k⟩
  · exact .inl ⟨point_low k,h.on.low k⟩
  · exact .inr (.inl ⟨point_high k,h.on.high k⟩)
  rw [point_of k]
  exact .inr (.inr ⟨part i,h.cell k⟩)

set_option synthInstance.maxSize 2048 in
lemma Follows.used (h : Follows tail P) (i) : tail (frac i) = P.cut ((grid G).right i) :=
  (h.right i).symm

end OAI.NumberTheory.RankCircuits.Stairs
end
end

-- OAI.NumberTheory.RankCircuits.Torque.Stairs.Thin
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth ScaleSeq Stairs HX HX.Obj

namespace Slot

variable (s : Slot)

set_option synthInstance.maxSize 2048 in
def thin (r : (fixed ℝ)) : Slot :=
  if h : 0 < r ∧ r ≤ 1 then Slot.mk s.I (r*s.t) (mul_pos h.1 s.t_pos) s.b_le else s

set_option synthInstance.maxSize 2048 in
@[simp] lemma thin_I (r) : (s.thin r).I = s.I := by unfold thin; split <;> simp

set_option synthInstance.maxSize 2048 in
lemma thin_le (r) : s.thin r ≤ s := by
  unfold thin; split
  · rw [le_def, I_mk,t_mk,HB.subset]
    rename_i h
    exact ⟨⟨le_rfl,le_rfl⟩, mul_le_of_le_one_left s.t_pos.le h.2⟩
  · exact le_rfl

set_option synthInstance.maxSize 2048 in
@[simp] lemma thin_one : s.thin 1 = s := by
  refine Slot.ext (thin_I ..) ?_
  simp [thin]

variable {r q : (fixed ℝ)} (hr : StairFrac r)
include hr

set_option synthInstance.maxSize 2048 in
lemma thin_t : (s.thin r).t = r*s.t := by
  rw [thin,dite_eq_left (show 0 < r ∧ r ≤ 1 from ⟨hr.1,hr.2.le⟩),t_mk]

set_option synthInstance.maxSize 2048 in
lemma thin_mu : (s.thin r).mu = r*s.mu := by
  simp only [mu,ell,s.thin_t hr,thin_I,mul_assoc]

set_option synthInstance.maxSize 2048 in
lemma thin_nu : (s.thin r).nu = r*s.nu := by
  simp only [nu,a,b,s.thin_t hr,thin_I,mul_assoc]

set_option synthInstance.maxSize 2048 in
lemma thin_mono (hq : StairFrac q) (h : r ≤ q) : s.thin r ≤ s.thin q := by
  rw [le_def, thin_I, thin_I, HB.subset, thin_t s hr, thin_t s hq]
  exact ⟨⟨le_rfl,le_rfl⟩,mul_le_mul_of_nonneg_right h s.t_pos.le⟩

set_option synthInstance.maxSize 2048 in
lemma res_thin {G : Scale} (m : G.Mod s.mu) :
    G.res (s.thin r).mu = G.res r * G.res s.mu := by
  rw [s.thin_mu hr]
  exact Scale.res_mul (G.mod_one.of_between hr.1.le hr.2.le) m

variable {s}
omit hr

set_option synthInstance.maxSize 2048 in
lemma thin_both {u : Slot} (le : s ≤ u) (r) : s.thin r ≤ u.thin r := by
  unfold thin; split
  · rw [le_def] at le
    rw [le_def,I_mk,I_mk,t_mk,t_mk]
    rename_i h
    exact ⟨le.1,mul_le_mul_of_nonneg_left le.2 h.1.le⟩
  · exact le

end Slot

end OAI.NumberTheory.RankCircuits.Square

end
end

-- OAI.NumberTheory.EllipticRank.Brief.Rules
-- Proof automation only. See the separate dependency ledger.

-- OAI.NumberTheory.RankCircuits.EC.Kummer
-- Reused 14 checked declarations from Conjectures.Bsd.LfunctionRational.Part58

-- OAI.NumberTheory.RankCircuits.Torque.Stairs.Stats
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Stairs

open NSA Growth ScaleSeq HX HX.Obj

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj}
variable {tail : (fixed ℝ) → V.Sub} {P : V.Flag}

set_option synthInstance.maxSize 2048 in
lemma Follows.lift (h : Follows tail P) (f : V.Sub → G.R) (b : f ⊥ = 0)
    (l : Legal f := by solve_by_elim [legal_all,legal_ieval_const,Legal.app,Legal.map,Legal.plot,Plot.app,legal_fun,plot_fun]) :
    P.lift f = avg (fun i => f (tail (frac i)) - wish i * f ⊤) := by
  rw [h.on.lift _,b,mul_zero,sub_zero,res_lo]
  simp only [h.used]
  have c : Legal (fun i : (grid G).cell => f (P.cut ((grid G).right i))) :=
    legal_fun fun W _ t => l.map (P.legal.map (Grain.plot_right (legal_auto (grid G) W) t))
  have w : Legal (fun i : (grid G).cell => wish i * f ⊤) :=
    legal_fun fun W _ t => (Scale.legal_mul.map (legal_wish.map t)).app (legal_auto _ W)
  rw [avg_sub _ _ c w, avg_mul wish _ legal_wish, avg_wish]
  unfold avg
  ring

set_option synthInstance.maxSize 2048 in
lemma Fair.tr (h : Fair tail P) : P.tr = 0 := by
  rw [Flag.tr,h.toFollows.lift _ (by simp) (Sub.legal_dim.app (legal_auto V))]
  simp only [h.bell,Sub.dim_top,sub_self,avg_const]

set_option synthInstance.maxSize 2048 in
def profile (tail : (fixed ℝ) → V.Sub) (X : V.Flag) (i) :=
  X.moment (tail (frac i)) - wish i * X.tr

set_option synthInstance.maxSize 2048 in
lemma Follows.profile_legal (h : Follows tail P) (X : V.Flag) : Legal (profile tail X) := by
  refine legal_fun fun W a ha => ?_
  simp only [profile,h.used]
  have r := Grain.plot_right (legal_auto (grid G) W) ha
  exact (Scale.legal_sub.map (((Flag.legal_moment.app (legal_auto V)).app
    (legal_auto X)).map (P.legal.map r))).app
    ((Scale.legal_mul.map (legal_wish.map ha)).app (legal_auto X.tr W))

set_option synthInstance.maxSize 2048 in
lemma Follows.pair (h : Follows tail P) (X : V.Flag) :
    P.pair X = avg (profile tail X) := by
  rw [Flag.pair,h.lift _ (by simp)
    ((Flag.legal_moment.app (legal_auto V)).app (legal_auto X))]
  simp only [Flag.moment_top]; rfl

set_option synthInstance.maxSize 2048 in
lemma Follows.probe {κD : HX.Sig G} {D : HX G κD} {W : D.Obj} {side : (fixed ℝ) → W.Sub} {R : W.Flag}
    (h : Follows tail P) (k : Follows side R)
    (X : V.Flag) (Y : W.Flag) {d : G.R}
    (e : ∀ r, StairFrac r →
      |X.moment (tail r) - Y.moment (side r) - (1-G.res r) * (X.tr - Y.tr)| ≤ d) :
    |P.pair X - R.pair Y| ≤ d := by
  have lx : Legal (profile tail X) := h.profile_legal X
  have ly : Legal (profile side Y) := k.profile_legal Y
  rw [h.pair,k.pair,←avg_sub _ _ lx ly]
  refine avg_abs ?_ (legal_bin Scale.legal_sub lx ly)
  intro i
  unfold profile
  rw [wish_eq]
  convert e _ (part i) using 2
  ring

set_option synthInstance.maxSize 2048 in
lemma Follows.neutral (h : Follows tail P) (X Y : V.Flag)
    (e : ∀ r, StairFrac r →
      X.moment (tail r) - Y.moment (tail r) = (1-G.res r) * (X.tr - Y.tr)) :
    P.pair X = P.pair Y := by
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  apply h.probe h
  intro r hr; rw [e r hr,sub_self,abs_zero]

set_option synthInstance.maxSize 2048 in
lemma Follows.moment (h : Follows tail P) (u : V.Sub) :
    P.moment u = avg (fun i => (u ⊓ tail (frac i)).dim - wish i * u.dim) := by
  have l : Legal (fun a : V.Sub => (u ⊓ a).dim) :=
    legal_fun fun W _ ha => (Sub.legal_dim.map (legal_auto V W)).app
      (((Sub.legal_inf.map (legal_auto V W)).app (legal_auto u W)).app ha)
  rw [Flag.moment,h.lift _ (by simp) l]
  simp only [inf_top_eq]

set_option synthInstance.maxSize 2048 in
lemma Follows.neutral_moment (h : Follows tail P) (u : V.Sub)
    (e : ∀ r, StairFrac r → (u ⊓ tail r).dim = (1-G.res r) * u.dim) :
    P.moment u = 0 := by
  rw [h.moment]
  simp only [fun i => e _ (part i),wish_eq,sub_self,avg_const]

set_option synthInstance.maxSize 2048 in
lemma Fair.orth {side : (fixed ℝ) → V.Sub} {R : V.Flag}
    (h : Fair tail P) (k : Follows side R)
    (e : ∀ r t, StairFrac r → StairFrac t →
      (side t ⊓ tail r).dim = (1-G.res r) * (side t).dim) :
    P.pair R = 0 := by
  rw [Flag.pair_comm,k.pair]
  have : profile side P = fun _ => 0 := by
    funext i
    rw [profile,h.tr,mul_zero,sub_zero]
    exact h.toFollows.neutral_moment _ (fun r hr => e r _ hr (part i))
  rw [this,avg_const]

set_option synthInstance.maxSize 2048 in
def kernel (i j : (grid G).cell) :=
  if (grid G).right j ≤ (grid G).right i then wish i else wish j

set_option synthInstance.maxSize 2048 in
def edge (i : (grid G).cell) :=
  avg (fun j => kernel i j - wish j * wish i)

set_option synthInstance.maxSize 2048 in
def spread (G : Scale) := avg (@edge G)

set_option synthInstance.maxSize 2048 in
lemma legal_kernel : Legal (@kernel G) := by
  refine legal_fun fun _ _ hi => plot_fun fun W r _ hj => ?_
  have g := legal_auto (grid G) W
  exact plot_ite (legal_truth.map (Lift.plot_map₂ (fun x y : ℝ => x ≤ y)
    (Grain.plot_right g hj) (Grain.plot_right g (hi.reindex r))))
    (legal_wish.map (hi.reindex r)) (legal_wish.map hj)

set_option synthInstance.maxSize 2048 in
lemma legal_edge : Legal (@edge G) := by
  refine legal_fun fun _ _ hi => legal_avg.map (plot_fun fun W r _ hj => ?_)
  exact (Scale.legal_sub.map ((legal_kernel.map (hi.reindex r)).app hj)).app
    ((Scale.legal_mul.map (legal_wish.map hj)).app (legal_wish.map (hi.reindex r)))

set_option synthInstance.maxSize 2048 in
lemma Fair.corner (h : Fair tail P) (i j) :
    (tail (frac i) ⊓ tail (frac j)).dim = kernel i j * V.dim := by
  unfold kernel
  split
  case isTrue e =>
    rw [inf_of_le_left,h.bell]
    simpa only [h.right] using P.antitone e
  case isFalse e =>
    rw [inf_of_le_right,h.bell]
    simpa only [h.right] using P.antitone (le_of_not_ge e)

set_option synthInstance.maxSize 2048 in
lemma Fair.profile (h : Fair tail P) (i) :
    Stairs.profile tail P i = edge i * V.dim := by
  rw [Stairs.profile,h.tr,mul_zero,sub_zero,h.toFollows.moment,edge,
    ←avg_mul (fun j => kernel i j - wish j * wish i) _
      (legal_bin Scale.legal_sub (legal_kernel.app (legal_auto i))
        (legal_fun fun W _ t => (Scale.legal_mul.map (legal_wish.map t)).app
          (legal_auto (wish i) W)))]
  congr 1
  funext j
  rw [h.corner,h.bell]
  ring

set_option synthInstance.maxSize 2048 in
lemma Fair.spread (h : Fair tail P) :
    P.pair P = Stairs.spread G * V.dim := by
  rw [h.toFollows.pair,Stairs.spread,←avg_mul edge _ legal_edge]
  exact congrArg avg (funext h.profile)

end OAI.NumberTheory.RankCircuits.Stairs

end
end

-- OAI.NumberTheory.RankCircuits.Torque.Stairs.Track
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Stairs

open NSA Growth ScaleSeq HX HX.Obj

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κD : HX.Sig G} {D : HX G κD} {V : C.Obj} {W : D.Obj}
variable {tail : (fixed ℝ) → V.Sub} {side : (fixed ℝ) → W.Sub} {P : V.Flag} {Q : W.Flag}

set_option synthInstance.maxSize 2048 in
lemma Follows.through (h : Follows tail P) (k : Follows side Q)
    (R : V.Sub → W.Sub → Prop)
    (l : R ⊤ ⊤) (r : R ⊥ ⊥)
    (m : ∀ x, StairFrac x → R (tail x) (side x))
    (t) : R (P.cut t) (Q.cut t) := by
  rcases (grid G).cases t with g|g|⟨i,g⟩
  · rwa [h.on.low g,k.on.low g]
  · rwa [h.on.high g,k.on.high g]
  · rw [h.cell g,k.cell g]
    exact m _ (part i)

set_option synthInstance.maxSize 2048 in
lemma Follows.all (h : Follows tail P)
    (R : V.Sub → Prop) (l : R ⊤) (r : R ⊥)
    (m : ∀ x, StairFrac x → R (tail x))
    (t) : R (P.cut t) :=
  h.through h (fun a _ => R a) l r m t

variable {U : C.Obj} {wing : (fixed ℝ) → U.Sub} {B : U.Flag}

set_option synthInstance.maxSize 2048 in
lemma Follows.via (h : Follows tail P) (k : Follows wing B)
    {f : Hom V U}
    (e : ∀ r, StairFrac r → f.image (tail r) ≤ wing r) : P.Via f B :=
  h.through k (fun a b => f.image a ≤ b) le_top (by simp) e

set_option synthInstance.maxSize 2048 in
lemma ker_le {f : Hom V U} {Z : C.Obj} {g : Hom U Z} {k : Hom V Z}
    (e : g.comp f = k) : f.ker ≤ k.ker := by
  intro _ x hx
  rw [Hom.mem_ker, ←e, Hom.comp_apply,Hom.mem_ker.mp hx,Hom.apply_zero]

set_option synthInstance.maxSize 2048 in
lemma move_ker {f : Hom V U} {Z A : C.Obj} {g : Hom Z A} {k : Hom V Z} {v : Hom U A}
    (e : g.comp k = v.comp f) : k.image f.ker ≤ g.ker := by
  intro _ x hx
  obtain ⟨y,hy,rfl⟩ := Hom.mem_image.mp hx
  rw [Hom.mem_ker, ← Hom.comp_apply,e,Hom.comp_apply,Hom.mem_ker.mp hy,Hom.apply_zero]

set_option synthInstance.maxSize 2048 in
lemma ker_dim {f : Hom V U} (e : f.Surjective) : f.ker.dim = V.dim - U.dim := by
  rw [eq_sub_iff_add_eq]
  simpa [e.range] using f.dim_ker_add_range

end OAI.NumberTheory.RankCircuits.Stairs

end
end

-- OAI.NumberTheory.EllipticRank.Brief.Match
-- Proof automation only. See the separate dependency ledger.

-- OAI.NumberTheory.RankCircuits.EC.Start
-- Reused 6 checked declarations from Conjectures.Bsd.LfunctionRational.Part60

-- OAI.NumberTheory.RankCircuits.Torque.Stairs.Cold
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth ScaleSeq Stairs HX HX.Obj

namespace Station
open Params Chassis Sheets Plates Trial Factory
variable (z : Station) (s : Slot)

set_option synthInstance.maxSize 2048 in
def suffixX (r : (fixed ℝ)) : (z.X s).Sub := (z.res s (s.thin r)).ker

private def thinStamp (a : Stamp) (b : ℝ) : Stamp :=
  if h : 0 < b ∧ b ≤ 1 then ⟨a.toBand,b*a.t,mul_pos h.1 a.t_pos,a.b_le⟩ else a

private lemma thinMap (a : Slot) (b : Hy ℝ) :
    a.thin b = Lift.map₂ thinStamp a b := by
  obtain ⟨j,x,y,u,v⟩ := pair_rep_hy a b
  have w := Lift.rep_map₂ thinStamp u v
  apply Slot.ext
  · rw [Slot.thin_I]
    apply ((Lift.rep_map Stamp.toBand u).eq_iff (Lift.rep_map Stamp.toBand w)).mpr
    exact Filter.Eventually.of_forall fun i => by unfold thinStamp; split <;> rfl
  · have t := tr_and _ _ _ _ (plt (pz j) v) (ple v (po j))
    unfold Slot.thin
    split
    · rename_i h
      rw [Slot.t_mk]
      apply ((pm v (Lift.rep_map Stamp.t u)).eq_iff (Lift.rep_map Stamp.t w)).mpr
      exact (t.mp h).mono fun i hi => by simp [thinStamp,hi]
    · rename_i h
      apply ((Lift.rep_map Stamp.t u).eq_iff (Lift.rep_map Stamp.t w)).mpr
      exact ((tr_not _ _ t).mp h).mono fun i hi => by simp [thinStamp,hi]

private lemma stair_thin : Legal Slot.thin := by
  rw [show Slot.thin = Lift.map₂ thinStamp from funext fun a => funext (thinMap a)]
  exact legal_fun fun _ _ v => plot_fun fun _ q _ y => Lift.plot_map₂ thinStamp (v.reindex q) y

set_option synthInstance.maxSize 2048 in
lemma legal_suffixX : Legal z.suffixX := by
  refine legal_fun fun _ _ h => plot_fun fun P q _ x => ?_
  have S := h.reindex q
  have T := (stair_thin.map S).app x
  exact ((Hom.legal_ker.map (z.legal_X.map S)).app (z.legal_X.map T)).app
    ((z.legal_res.map S).app T)

set_option synthInstance.maxSize 2048 in
def rampX := ramp (z.suffixX s) (z.legal_suffixX.app (legal_auto s))

set_option synthInstance.maxSize 2048 in
lemma legal_rampX : Legal z.rampX := by
  refine legal_fun fun P a h => ?_
  exact ((legal_ramp.map (z.legal_X.map h)).app (z.legal_suffixX.map h)).app
    (plot_proof fun j => z.legal_suffixX.app (legal_auto (a j)))

set_option synthInstance.maxSize 2048 in
lemma rampX_box : (z.rampX s).box (1/2) := box_ramp

-- Restriction identities from the pinned rectangle evaluation proof.
private lemma stair_eq {s t : Slot} (hs : z.Live s) (ht : t ≤ s) :
    z.res s t = z.ev t s.mu := by
  rw [← z.res_ev hs ht hs.mu,z.ev_self hs,Hom.comp_id]

private lemma stair_comp {s t u : Slot} (hs : z.Live s) (ht : t ≤ s) (hu : u ≤ t) :
    (z.res t u).comp (z.res s t) = z.res s u := by
  rw [z.stair_eq hs ht,z.stair_eq hs (hu.trans ht)]
  exact z.res_ev (hs.mono ht) hu hs.mu

private lemma stair_surj {s t : Slot} (hs : z.Live s) (ht : t ≤ s) :
    (z.res s t).Surjective := by
  intro _ a
  have e := z.res_ev hs ht (hs.mono ht).mu
  rw [z.ev_self (hs.mono ht)] at e
  exact ⟨_,by simpa using Hom.congr e a⟩

variable {s} (hs : z.Live s)
include hs

set_option synthInstance.maxSize 2048 in
lemma suffixX_nested : Nested (z.suffixX s) := by
  intro r q hr hq e
  exact ker_le (z.stair_comp hs (s.thin_le q) (s.thin_mono hr hq e))

set_option synthInstance.maxSize 2048 in
lemma rampX_follows : Follows (z.suffixX s) (z.rampX s) :=
  (z.suffixX_nested hs).follows (z.legal_suffixX.app (legal_auto s))

set_option synthInstance.maxSize 2048 in
lemma suffixX_dim {r} (hr : Stairs.StairFrac r) :
    (z.suffixX s r).dim = (1-z.G.res r)*(z.X s).dim := by
  have e : z.d < z.r := by
    by_contra! l
    exact z.gaps_d.2 (Scale.Mod.mono z.on_r.2 l)
  have m : z.G.Mod s.mu := hs.mu.2.mono (e.trans (z.on_h.2.trans z.on_G.2.1)).le
  rw [suffixX,ker_dim (z.stair_surj hs (s.thin_le r)), z.dim_X hs,
    z.dim_X (hs.mono (s.thin_le r)), s.res_thin hr m]
  ring

set_option synthInstance.maxSize 2048 in
lemma rampX_fair : Fair (z.suffixX s) (z.rampX s) :=
  (z.suffixX_nested hs).fair (fun _ => z.suffixX_dim hs)
    (z.legal_suffixX.app (legal_auto s))

set_option synthInstance.maxSize 2048 in
lemma rampX_res {t} (e : t ≤ s) :
    (z.rampX s).Via (z.res s t) (z.rampX t) := by
  refine (z.rampX_follows hs).via (z.rampX_follows (hs.mono e)) fun r _ => ?_
  exact move_ker ((z.stair_comp hs e (t.thin_le r)).trans
    (z.stair_comp hs (s.thin_le r) (Slot.thin_both e r)).symm)

set_option synthInstance.maxSize 2048 in
lemma rampX_br {A} (a : z.CheapB A) :
    (z.rampX s).Via (z.br s A) (z.rampX s) :=
  (z.rampX_follows hs).via (z.rampX_follows hs) fun r _ =>
    move_ker (z.res_br hs (s.thin_le r) a)

set_option synthInstance.maxSize 2048 in
lemma rampX_ver {A} (a : z.Cheap A) :
    (z.rampX s).Via (z.ver s A) (z.rampX s) :=
  z.rampX_br hs (by simpa)

set_option synthInstance.maxSize 2048 in
lemma rampX_rad (x) :
    (z.rampX s).Via (z.rad s x) (z.rampX s) :=
  (z.rampX_follows hs).via (z.rampX_follows hs) fun r _ =>
    move_ker (z.res_rad hs (s.thin_le r) x)

end Station
end OAI.NumberTheory.RankCircuits.Square

end
end
