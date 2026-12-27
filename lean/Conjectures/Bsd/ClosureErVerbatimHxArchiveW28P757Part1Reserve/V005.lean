import Conjectures.Bsd.ClosureErVerbatimHxArchiveW28P757Part1Reserve.V004
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Tactic.Linarith
import Mathlib.Order.ModularLattice
import Mathlib.GroupTheory.QuotientGroup.Defs

/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
-/
/- Explicit proof references from cadamcat/tate-shafarevich-finiteness-lean4
   at 7f684fc5d47bc2c0db67b59a84d9485c237994bf, adapted to the pinned declarations. -/

-- OAI.NumberTheory.RankCircuits.NSA.REval
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter ShelfModel Transfer Transfer.Prog

open Growth HMeasure

variable {I : Obj.{u}} {J : Obj.{v}} {G : Scale}

class Scale.ModMass (G : Scale) (μ : HMeasure I) : Prop where
  bound : G.Mod (mass μ)

theorem Scale.mod_mass (G : Scale) (μ : HMeasure I) [G.ModMass μ] : G.Mod (mass μ) :=
  ModMass.bound

instance (G : Scale) (P : HDist I) : G.ModMass (HDist.measure P) :=
  ⟨by rw [HDist.mass_eq]; exact G.mod_one⟩

instance (G : Scale) (i : I) : G.ModMass (dirac i) :=
  ⟨by rw [mass_dirac]; exact G.mod_one⟩

instance (μ : HMeasure I) (ν : HMeasure J) [G.ModMass μ] [G.ModMass ν] :
    G.ModMass (prod μ ν) :=
  ⟨by rw [mass_prod]; exact (G.mod_mass μ).mul (G.mod_mass ν)⟩

instance (μ : HMeasure I) [G.ModMass μ] (k : I → J) : G.ModMass (HMeasure.map μ k) :=
  ⟨by rw [mass_map]; exact G.mod_mass μ⟩

section

variable (μ : HMeasure I) [SlimSupport μ] {f g : I → (fixed Real)}

omit [SlimSupport μ] in
private theorem bounds_aux (f : (Arr I (fixed Real))) :
    (mass μ = 0 ∧ eval μ f = 0) ∨
    (0 < mass μ ∧ ∃ i ∈ supp μ, ∃ j ∈ supp μ,
      mass μ * f i ≤ eval μ f ∧ eval μ f ≤ mass μ * f j) := by
  obtain ⟨j,a,hi⟩ := exists_rep_hy I
  obtain ⟨r,m,hm⟩ := (rep_hMeasure hi).exists_rep μ
  obtain ⟨t,b,hb⟩ := (rep_arr (hi.reidx r) (rep_std _ ℝ)).exists_rep f
  have u := (hi.reidx r).reidx t
  have v := hm.reidx t
  have w := rep_mass u v
  have e := rep_eval u v hb
  rcases (mass_nonneg μ).eq_or_lt with z|z
  · left
    refine ⟨z.symm,(e.eq_iff (pz _)).mpr ?_⟩
    filter_upwards [(w.eq_iff (pz _)).mp z.symm] with i h
    have q : (m (t i)).supp = ∅ := Finset.not_nonempty_iff_eq_empty.mp
      (by rw [FMeasure.supp_nonempty_iff,h]; simp)
    simp [FMeasure.eval_eq,q]
  right
  obtain ⟨s,_,hs⟩ := reindex_of_eventually ((plt (pz _) w).mp z)
  have hi := u.reidx s
  have hu := (rep_supp u v).reidx s
  have ne i := (m (t (s i))).supp_nonempty_iff.mpr (hs i)
  choose x hx hmin using fun i => Finset.exists_min_image _ (b (s i)) (ne i)
  choose y hy hmax using fun i => Finset.exists_max_image _ (b (s i)) (ne i)
  obtain ⟨l,hl⟩ := hi.exists_represented x
  obtain ⟨k,hk⟩ := hi.exists_represented y
  refine ⟨z,l,(HFinset.rep_mem hi hu hl).mpr (Eventually.of_forall hx),
    k,(HFinset.rep_mem hi hu hk).mpr (Eventually.of_forall hy),?_,?_⟩
  · apply (ple (pm (w.reidx s) (rep_ieval hi (rep_std _ ℝ) (hb.reidx s) hl)) (e.reidx s)).mpr
    exact Eventually.of_forall fun i => by
      rw [← FMeasure.eval_const]
      exact FMeasure.mono_on _ (hmin i)
  · apply (ple (e.reidx s) (pm (w.reidx s) (rep_ieval hi (rep_std _ ℝ) (hb.reidx s) hk))).mpr
    exact Eventually.of_forall fun i => by
      rw [← FMeasure.eval_const]
      exact FMeasure.mono_on _ (hmax i)

theorem heval_bounds (hf : Legal f) :
    (mass μ = 0 ∧ heval μ f = 0) ∨
    (0 < mass μ ∧ ∃ i ∈ supp μ, ∃ j ∈ supp μ,
      mass μ * f i ≤ heval μ f ∧ heval μ f ≤ mass μ * f j) := by
  obtain ⟨a,ha⟩ := hf.on_supp μ
  rw [heval_eq_eval _ _ ha]
  rcases bounds_aux μ a with h | ⟨p,i,hi,j,hj,k⟩
  · exact Or.inl h
  · right
    exact ⟨p,i,hi,j,hj,by rwa [← ha i hi, ← ha j hj]⟩

theorem heval_mod [G.ModMass μ] (hf : Legal f) (h : ∀ i ∈ supp μ, G.Mod (f i)) :
    G.Mod (heval μ f) := by
  rcases heval_bounds μ hf with h₀ | ⟨_,i,hi,j,hj,hb⟩
  · rw [h₀.2]; exact G.mod_zero
  · have u := (G.mod_mass μ).mul (h i hi)
    have v := (G.mod_mass μ).mul (h j hj)
    rcases le_total (heval μ f) 0 with e|e
    · exact Grow.trans (Grow.of_abs_le (by rw [abs_of_nonpos e,abs_of_nonpos (hb.1.trans e)]
                                           exact neg_le_neg hb.1)) u
    · exact Grow.trans (Grow.of_abs_le (by rw [abs_of_nonneg e,abs_of_nonneg (e.trans hb.2)]
                                           exact hb.2)) v

theorem heval_ale {s : (fixed Real)} (hm : Grow s (mass μ) 1)
    (hf : Legal f) (hg : Legal g) (h : ∀ i ∈ supp μ, AlmostLE s (f i) (g i)) :
    AlmostLE s (heval μ f) (heval μ g) := by
  have b := heval_bounds μ (f:=fun i => f i - g i) (legalR₂ (· - ·) hf hg)
  rw [heval_sub μ hf hg] at b
  rcases b with h₀ | ⟨p,_,_,j,hj,_,hb⟩
  · exact AlmostLE.of_le (sub_nonpos.mp h₀.2.le)
  · have w := (h j hj).mul_left_nonneg p.le hm
    apply Grow.trans_much _ w
    apply Grow.of_abs_le
    rw [abs_of_nonneg (le_max_right ..),abs_of_nonneg (le_max_right ..),← mul_sub]
    exact max_le_max_right _ hb

theorem heval_aeq {s : (fixed Real)} (hm : Grow s (mass μ) 1)
    (hf : Legal f) (hg : Legal g) (h : ∀ i ∈ supp μ, AlmostEq s (f i) (g i)) :
    AlmostEq s (heval μ f) (heval μ g) := by
  exact (heval_ale μ hm hf hg (fun i hi => (h i hi).le)).antisymm
    (heval_ale μ hm hg hf (fun i hi => (h i hi).symm.le))

end

def reval (μ : HMeasure I) [G.ModMass μ] (f : I → G.R) : G.R := by
  classical
  exact if h : ∃ g : I → (fixed Real), Legal g ∧ ∀ i ∈ supp μ, AlmostEq G.v (g i) (f i).val
    then G.res (heval μ h.choose) else 0

abbrev rexpect (P : HDist I) (f : I → G.R) : G.R :=
  reval (HDist.measure P) f

section

variable (μ : HMeasure I) [SlimSupport μ] [G.ModMass μ]

theorem reval_approx_on {f : I → G.R} {g : I → (fixed Real)} (hg : Legal g)
    (h : ∀ i ∈ supp μ, AlmostEq G.v (g i) (f i).val) :
    AlmostEq G.v (heval μ g) (reval μ f).val := by
  have e := Exists.intro g (And.intro hg h) (p:=fun g : I → (fixed Real) =>
    Legal g ∧ ∀ i ∈ supp μ, AlmostEq G.v (g i) (f i).val)
  have t := heval_aeq μ (G.mod_mass μ) hg e.choose_spec.1
    (fun i hi => (h i hi).trans (e.choose_spec.2 i hi).symm)
  have b := heval_mod μ (G:=G) e.choose_spec.1 (fun i hi =>
    AlmostEq.bounded (e.choose_spec.2 i hi) (f i).mod)
  have q : reval μ f = G.res (heval μ e.choose) := dif_pos e
  rw [q]
  exact t.trans (Scale.res_approx b)

theorem reval_approx {f : I → G.R} {g : I → (fixed Real)} (hg : Legal g)
    (h : ∀ i, AlmostEq G.v (g i) (f i).val) :
    AlmostEq G.v (heval μ g) (reval μ f).val :=
  reval_approx_on μ hg fun i _ => h i

theorem reval_res_on {g : I → (fixed Real)} (hg : Legal g) (hm : ∀ i ∈ supp μ, G.Mod (g i)) :
    reval μ (fun i => G.res (g i)) = G.res (heval μ g) :=
  (Scale.res_eq (reval_approx_on μ hg (fun i hi => Scale.res_approx (hm i hi)))).symm

theorem reval_res {g : I → (fixed Real)} (hg : Legal g) (hm : ∀ i, G.Mod (g i)) :
    reval μ (fun i => G.res (g i)) = G.res (heval μ g) :=
  reval_res_on μ hg (fun i _ => hm i)

end

theorem plot_reval {P : Probe} {K : P → Obj} {μ : ∀ i, HMeasure (K i)}
    [∀ i, SlimSupport (μ i)] {f : ∀ i, K i → G.R} {mass : ∀ i, G.ModMass (μ i)}
    (lK : Plot K) (lμ : Plot μ) (lf : Plot f) :
    Plot (fun i => reval (μ i) (f i)) := by
  have : ∀ i, Testable (SupportObj (μ i)) := fun _ => SlimSupport.test
  have sk := plot_support lK lμ
  have lp : Plot (fun i => fun x : SupportObj (μ i) => f i (ival x)) :=
    plot_fun fun _ r _ hx => (lf.reindex r).app
      (plot_ival (lK.reindex r) ((plot_pred lK (plot_supp lK lμ)).reindex r) hx)
  obtain ⟨g,hg,h⟩ := Legal.approxRes2 (J:=fun i => SupportObj (μ i))
    (plot_iff_legal.mp lp) (plot_iff_legal.mp sk)
  have e := plot_pad lK lμ (plot_iff_legal.mpr hg)
  have w := ((legal_ieval.map lK).app (legal_auto (fixed ℝ) P)).app e
  apply plot_iff_legal.mpr (legal_of_approx (fun i => heval (μ i) (pad (μ i) (g i)))
    (plot_iff_legal.mp (plot_heval lK lμ w)) ?_)
  intro i
  apply reval_approx_on (μ i) (legal_ieval_const _)
  intro x hx
  have t := HFinset.mem_pred.mpr hx
  rw [pad_apply _ _ _ t]
  simpa only [ival_isub] using h i (isub x t)

theorem Legal.innerReval (n : HMeasure J) [SlimSupport n] [G.ModMass n]
    {f : I → J → G.R} (hf : Legal f) : Legal (fun i => reval n (f i)) :=
  legal_fun fun W _ h => plot_reval (legal_auto J W) (legal_auto n W) (hf.map h)

theorem legal_bin {A : Type v} {Y : Space} [Law A Y] {f g : I → A} {b : A → A → A}
    (l : Legal b) (hf : Legal f) (hg : Legal g) : Legal (fun i => b (f i) (g i)) :=
  legal_fun fun _ _ h => (l.map (hf.map h)).app (hg.map h)

theorem Legal.approxRes_on (μ : HMeasure I) [SlimSupport μ] {f : I → G.R} (hf : Legal f) :
    ∃ g : (Arr I (fixed Real)), ∀ x ∈ supp μ, AlmostEq G.v (g x) (f x).val := by
  have : Testable (SupportObj μ) := SlimSupport.test
  obtain ⟨g,h⟩ := Legal.approxRes (f := fun x : SupportObj μ => f (ival x)) (legal_subfun hf)
  refine ⟨pad μ g, fun x hx => ?_⟩
  have e := HFinset.mem_pred.mpr hx
  rw [pad_apply _ _ _ e]
  simpa only [ival_isub] using h (isub x e)

section

variable (μ : HMeasure I) [SlimSupport μ] [G.ModMass μ] {f g : I → G.R}

theorem reval_mono_on (hf : Legal f) (hg : Legal g) (h : ∀ i ∈ supp μ, f i ≤ g i) :
    reval μ f ≤ reval μ g := by
  obtain ⟨a,ha⟩ := hf.approxRes_on μ
  obtain ⟨b,hb⟩ := hg.approxRes_on μ
  have la := legal_ieval_const a
  have lb := legal_ieval_const b
  have s := reval_approx_on μ la ha
  have t := reval_approx_on μ lb hb
  have u := heval_ale μ (G.mod_mass μ) la lb
    (fun i hi => ((ha i hi).congr_le (hb i hi)).mpr (Scale.R.le_iff.mp (h i hi)))
  exact Scale.R.le_iff.mpr ((s.congr_le t).mp u)

theorem reval_mono (hf : Legal f) (hg : Legal g) (h : ∀ i, f i ≤ g i) :
    reval μ f ≤ reval μ g := reval_mono_on μ hf hg fun i _ => h i

theorem reval_congr (hf : Legal f) (hg : Legal g) (h : ∀ i ∈ supp μ, f i = g i) :
    reval μ f = reval μ g :=
  (reval_mono_on μ hf hg fun i hi => (h i hi).le).antisymm
    (reval_mono_on μ hg hf fun i hi => (h i hi).ge)

theorem reval_const (c : G.R) : reval μ (fun _ => c) = G.res (mass μ) * c := by
  simpa only [Scale.res_val, heval_const, Scale.res_mul (G.mod_mass μ) c.mod] using
    reval_res μ (g:=fun _ => c.val) (legalK c.val) (fun _ => c.mod)

@[simp] theorem reval_zero : reval μ (fun _ => (0:G.R)) = 0 := by rw [reval_const,mul_zero]

@[simp] theorem reval_one : reval μ (fun _ => (1:G.R)) = G.res (mass μ) := by
  rw [reval_const,mul_one]

@[simp] theorem rexpect_const (P : HDist I) [SlimSupport (HDist.measure P)] (c : G.R) :
    rexpect P (fun _ => c) = c := by
  rw [rexpect, reval_const, HDist.mass_eq, Scale.res_one, one_mul]

theorem reval_add (hf : Legal f) (hg : Legal g) :
    reval μ (fun i => f i + g i) = reval μ f + reval μ g := by
  obtain ⟨a,ha⟩ := hf.approxRes_on μ
  obtain ⟨b,hb⟩ := hg.approxRes_on μ
  have la := legal_ieval_const a
  have lb := legal_ieval_const b
  have t := reval_approx_on μ (f:=fun i => f i + g i) (g:=fun i => a i + b i)
    (legalR₂ (· + ·) la lb) (fun i hi => (ha i hi).add (hb i hi))
  rw [heval_add μ la lb] at t
  exact Scale.R.eq_iff.mpr (t.symm.trans ((reval_approx_on μ la ha).add (reval_approx_on μ lb hb)))

theorem reval_sub (hf : Legal f) (hg : Legal g) :
    reval μ (fun i => f i - g i) = reval μ f - reval μ g := by
  rw [eq_sub_iff_add_eq, ← reval_add μ (f:=fun i => f i - g i) (legal_bin Scale.legal_sub hf hg) hg]
  simp

private theorem mulval {x y : G.R} {a b : (fixed Real)}
    (h : AlmostEq G.v a x.val) (k : AlmostEq G.v b y.val) :
    AlmostEq G.v (a*b) (x*y).val := by
  rw [Scale.R.val_mul]
  exact (h.symm.mul k.symm x.mod y.mod).symm

private theorem sqval {x : G.R} {a : (fixed Real)}
    (h : AlmostEq G.v a x.val) :
    AlmostEq G.v (a^2) (x^2).val := by
  rw [pow_two,pow_two]
  exact mulval h h

theorem reval_mul (c : G.R) (hf : Legal f) :
    reval μ (fun i => c * f i) = c * reval μ f := by
  obtain ⟨a,ha⟩ := hf.approxRes_on μ
  have l := legal_ieval_const a
  have t := reval_approx_on μ (f:=fun i => c * f i) (g:=fun i => c.val * a i)
    (legalR₂ (· * ·) (legalK c.val) l) (fun i hi => mulval (.refl _) (ha i hi))
  rw [heval_mul μ _ l] at t
  exact Scale.R.eq_iff.mpr (t.symm.trans (mulval (x:=c) (.refl _) (reval_approx_on μ l ha)))

theorem reval_nonneg (hf : Legal f) (h : ∀ i, 0 ≤ f i) : 0 ≤ reval μ f := by
  rw [← reval_zero μ]
  exact reval_mono μ (legalK 0) hf h

theorem reval_cs (hf : Legal f) (hg : Legal g) :
    reval μ (fun i => f i * g i) ^ 2 ≤
      reval μ (fun i => f i ^ 2) * reval μ (fun i => g i ^ 2) := by
  obtain ⟨a,ha⟩ := hf.approxRes_on μ
  obtain ⟨b,hb⟩ := hg.approxRes_on μ
  have la := legal_ieval_const a
  have lb := legal_ieval_const b
  have ma := reval_approx_on μ (f:=fun i => f i ^ 2) (g:=fun i => a i ^ 2) (legalR_sq la)
    (fun i hi => sqval (ha i hi))
  have mb := reval_approx_on μ (f:=fun i => g i ^ 2) (g:=fun i => b i ^ 2) (legalR_sq lb)
    (fun i hi => sqval (hb i hi))
  have m := reval_approx_on μ (f:=fun i => f i * g i) (g:=fun i => a i * b i)
    (legalR₂ (· * ·) la lb) (fun i hi => mulval (ha i hi) (hb i hi))
  exact Scale.R.le_iff.mpr (((sqval m).congr_le (mulval ma mb)).mp
    (AlmostLE.of_le (heval_cs μ la lb)))

end


variable {K : Obj.{v}}

theorem plot_mass {W : Probe} {A : W → Obj.{u}} {m : ∀ i, HMeasure (A i)}
    (ha : Plot A) (hm : Plot m) : Plot (fun i => mass (m i)) :=
  plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty W) ha) hm)

theorem plot_measure {W : Probe} {A : W → Obj.{u}} {m : ∀ i, HDist (A i)}
    (ha : Plot A) (hm : Plot m) : Plot (fun i => HDist.measure (m i)) :=
  plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty W) ha) hm)

theorem Legal.integral {X : Type w} {Y : Space} [Law X Y]
    {m : X → HMeasure I} [∀ i, SlimSupport (m i)] (hm : Legal m)
    {f : I → fixed ℝ} (hf : Legal f) : Legal (fun i => heval (m i) f) :=
  legal_fun fun W _ hx => plot_heval (legal_auto I W) (hm.map hx) (hf W)

section
variable [Testable I] [Testable K] (μ : HMeasure I) [G.ModMass μ]

theorem reval_dirac (i : I) {f : I → G.R} (hf : Legal f) :
    reval (dirac i) f = f i := by
  obtain ⟨a,h,rfl⟩ := hf.liftRes
  rw [reval_res _ (legal_ieval_const a) h, heval_dirac _ (legal_ieval_const a)]

theorem reval_map {g : I → K} {f : K → G.R} (hg : Legal g) (hf : Legal f) :
    reval (HMeasure.map μ g) f = reval μ (fun i => f (g i)) := by
  obtain ⟨a,h,rfl⟩ := hf.liftRes
  have la := legal_ieval_const a
  rw [reval_res _ la h, heval_map μ hg la,
    reval_res _ (g:=fun i => a (g i)) (legal_fun fun _ _ hi => la.map (hg.map hi)) (fun i => h (g i))]

omit [Testable K] in
theorem modMass_bind {ν : I → HMeasure K} [∀ i, G.ModMass (ν i)] (hν : Legal ν) :
    G.ModMass (bind μ ν) := by
  obtain ⟨b,rfl⟩ := hν.internal
  constructor
  have e : mass (bind μ b) = heval μ (fun i => mass (b i)) := by
    rw [HMeasure.bind,opack_arr]
    obtain ⟨j, aI, hI⟩ := exists_rep_hy I
    obtain ⟨r1, aK, hK⟩ := (rep_std j (Type v)).exists_rep K
    obtain ⟨r2, am, hm⟩ := (rep_hMeasure (hI.reidx r1)).exists_rep μ
    obtain ⟨r3, ab, hb⟩ := (rep_arr ((hI.reidx r1).reidx r2) (rep_hMeasure (hK.reidx r2))).exists_rep b
    have hI := (((hI.reidx r1).reidx r2).reidx r3)
    have hK := ((hK.reidx r2).reidx r3)
    have hm := (hm.reidx r3)
    apply (rep_mass hK (rep_bindArr hI hK hm hb)).unique
    exact rep_heval hI hm _ (fun i x => (ab i x).mass)
      (fun _ r _ hx => rep_mass (hK.reidx r)
        (rep_ieval (hI.reidx r) (rep_hMeasure (hK.reidx r)) (hb.reidx r) hx))
  rw [e]
  exact heval_mod μ (legal_fun fun W _ h =>
    plot_mass (legal_auto K W) ((legal_ieval_const b).map h)) (fun i _ => G.mod_mass _)

theorem reval_bind {ν : I → HMeasure K} [∀ i, G.ModMass (ν i)]
    [G.ModMass (bind μ ν)] {f : K → G.R} (hν : Legal ν) (hf : Legal f) :
    reval (bind μ ν) f = reval μ (fun i => reval (ν i) f) := by
  obtain ⟨a,ha⟩ := hf.approxRes
  have l := legal_ieval_const a
  have h := reval_approx (bind μ ν) l ha
  rw [heval_bind μ hν l] at h
  exact Scale.R.eq_iff.mpr (h.symm.trans (reval_approx μ (hν.integral l)
    (fun i => reval_approx (ν i) l ha)))

omit [Testable I] [Testable K]
variable [SlimSupport μ]

theorem reval_prod (ν : HMeasure K) [G.ModMass ν] [SlimSupport ν]
    {f : ProdObj I K → G.R} (hf : Legal f) :
    reval (prod μ ν) f = reval μ (fun i => reval ν (fun j => f (ipair i j))) := by
  obtain ⟨a,ha⟩ := hf.approxRes_on (prod μ ν)
  have l := legal_ieval_const a
  have h := reval_approx_on (prod μ ν) l ha
  rw [heval_prod μ ν l] at h
  exact Scale.R.eq_iff.mpr (h.symm.trans (reval_approx_on μ (l.curryPair.innerEval ν)
    (fun i hi => reval_approx_on ν (l.curryPair.app (legal_auto i)) (fun j hj => ha _ (prod_mem hi hj)))))

theorem reval_comm (ν : HMeasure K) [G.ModMass ν] [SlimSupport ν]
    {f : I → K → G.R} (hf : Legal f) :
    reval μ (fun i => reval ν (f i)) = reval ν (fun j => reval μ (fun i => f i j)) := by
  obtain ⟨a,h⟩ := hf.uncurryPair.approxRes_on (prod μ ν)
  have ha i j (hi : i ∈ supp μ) (hj : j ∈ supp ν) :
      AlmostEq G.v (a (ipair i j)) (f i j).val :=
    by simpa using h _ (prod_mem hi hj)
  have l := (legal_ieval_const a).curryPair
  have t := reval_approx_on μ (f:=fun i => reval ν (f i)) (l.innerEval ν)
    (fun i hi => reval_approx_on ν (l.app (legal_auto i)) (fun j hj => ha i j hi hj))
  rw [heval_comm μ ν l] at t
  exact Scale.R.eq_iff.mpr (t.symm.trans (reval_approx_on ν (l.flipPair.innerEval μ)
    (fun j hj => reval_approx_on μ (l.flipPair.app (legal_auto j)) (fun i hi => ha i j hi hj))))

end

section
variable [Testable I] [Testable K] (P : HDist I)

theorem rexpect_dirac (i : I) {f : I → G.R} (hf : Legal f) :
    rexpect (HDist.dirac i) f = f i := by
  have e : HDist.measure (HDist.dirac i) = dirac i := by
    obtain ⟨j, aI, hI⟩ := exists_rep_hy I
    obtain ⟨r1, ak, hk⟩ := hI.exists_rep i
    have hI := (hI.reidx r1)
    exact (HDist.rep_measure hI (HDist.rep_dirac hI hk)).unique (rep_dirac hI hk)
  simp only [rexpect,e]
  exact reval_dirac i hf

theorem rexpect_map {g : I → K} {f : K → G.R} (hg : Legal g) (hf : Legal f) :
    rexpect (HDist.map P g) f = rexpect P (fun i => f (g i)) := by
  have e : HDist.measure (HDist.map P g) = HMeasure.map (HDist.measure P) g := by
    obtain ⟨j, aI, hI⟩ := exists_rep_hy I
    obtain ⟨r1, aK, hK⟩ := (rep_std j (Type v)).exists_rep K
    obtain ⟨r2, aP, hP⟩ := (rep_hDist (hI.reidx r1)).exists_rep P
    obtain ⟨r3, ag, hg⟩ := (rep_arr ((hI.reidx r1).reidx r2) (hK.reidx r2)).exists_rep (opack g)
    have hI := (((hI.reidx r1).reidx r2).reidx r3)
    have hK := ((hK.reidx r2).reidx r3)
    have hP := (hP.reidx r3)
    exact (HDist.rep_measure hK (HDist.rep_mapArr hI hK hP hg)).unique
      (rep_mapArr hI hK (HDist.rep_measure hI hP) hg)
  simp only [rexpect,e]
  exact reval_map _ hg hf

theorem rexpect_bind {Q : I → HDist K} {f : K → G.R} (hQ : Legal Q) (hf : Legal f) :
    rexpect (HDist.bind P Q) f = rexpect P (fun i => rexpect (Q i) f) := by
  obtain ⟨b,rfl⟩ := hQ.internal
  have e : HDist.measure (HDist.bind P b) =
      bind (HDist.measure P) (fun i => HDist.measure (b i)) := by
    rw [HDist.bind,opack_arr]
    obtain ⟨j, aI, hI⟩ := exists_rep_hy I
    obtain ⟨r1, aK, hK⟩ := (rep_std j (Type v)).exists_rep K
    obtain ⟨r2, aP, hP⟩ := (rep_hDist (hI.reidx r1)).exists_rep P
    obtain ⟨r3, ab, hb⟩ := (rep_arr ((hI.reidx r1).reidx r2) (rep_hDist (hK.reidx r2))).exists_rep b
    have hI := (((hI.reidx r1).reidx r2).reidx r3)
    have hK := ((hK.reidx r2).reidx r3)
    have hP := (hP.reidx r3)
    apply (HDist.rep_measure hK (HDist.rep_bindArr hI hK hP hb)).unique
    apply rep_bindArr hI hK (HDist.rep_measure hI hP)
    exact opack_rep _ _ _ _ _ _ hI (rep_hMeasure hK)
      (fun _ r _ h => HDist.rep_measure (hK.reidx r)
        (rep_ieval (hI.reidx r) (rep_hDist (hK.reidx r)) (hb.reidx r) h))
  have l : Legal (fun i => HDist.measure (b i)) :=
    legal_fun fun W _ h => plot_measure (legal_auto K W) ((legal_ieval_const b).map h)
  have := modMass_bind (G:=G) (HDist.measure P) l
  simp only [rexpect,e]
  exact reval_bind _ l hf

theorem rexpect_prod (Q : HDist K) [Testable (ProdObj I K)]
    {f : ProdObj I K → G.R} (hf : Legal f) :
    rexpect (HDist.prod P Q) f = rexpect P (fun i => rexpect Q (fun j => f (ipair i j))) := by
  have e : HDist.measure (HDist.prod P Q) = prod (HDist.measure P) (HDist.measure Q) := by
    obtain ⟨j, aI, hI⟩ := exists_rep_hy I
    obtain ⟨r1, aK, hK⟩ := (rep_std j (Type v)).exists_rep K
    obtain ⟨r2, aP, hP⟩ := (rep_hDist (hI.reidx r1)).exists_rep P
    obtain ⟨r3, aQ, hQ⟩ := (rep_hDist (hK.reidx r2)).exists_rep Q
    have hI := (((hI.reidx r1).reidx r2).reidx r3)
    have hK := ((hK.reidx r2).reidx r3)
    have hP := (hP.reidx r3)
    exact (HDist.rep_measure (rep_prod hI hK) (HDist.rep_distProd hI hK hP hQ)).unique
      (rep_measureProd hI hK (HDist.rep_measure hI hP) (HDist.rep_measure hK hQ))
  simp only [rexpect,e]
  exact reval_prod _ _ hf

end

end OAI.NumberTheory.RankCircuits.NSA
end
end

-- OAI.NumberTheory.RankCircuits.NSA.RSum
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter ShelfModel Transfer Transfer.Prog

open Growth HMeasure

variable {I : Obj.{u}} {J : Obj.{v}} {G : Scale}

namespace Scale


theorem Mod.of_between {x y : Hy ℝ} (hy : G.Mod y) (hx : 0 ≤ x) (h : x ≤ y) : G.Mod x :=
  Grow.trans (Grow.of_abs_le (by rw [abs_of_nonneg hx,abs_of_nonneg (hx.trans h)]; exact h)) hy

theorem small_of_card_le [HFinite I] [G.Small J] (h : hcard I ≤ hcard J) : G.Small I :=
  ⟨inferInstance,(G.small_mod J).of_between (trop_hnatCast _) (hnatCast_le.mpr h)⟩

theorem small_of_injection [G.Small J] (f : Arr I J)
    (hf : ∀ x y, f x = f y → x = y) : G.Small I := by
  have hj := G.small_hFinite J
  obtain ⟨j,a,b,ha,hb⟩ := pair_rep_hy I J
  obtain ⟨r,F,e⟩ := (rep_arr ha hb).exists_rep f
  have u := ha.reidx r
  have v := hb.reidx r
  have inj : ∀ᶠ i in base r.stage, Function.Injective (F i) := by
    have p := tr_all _ _ (fun x => ∀ y, f x = f y → x = y)
      (fun i x => ∀ y, F i x = F i y → x = y) u (by
        intro x s X hx
        have w := u.reidx s
        have h := rep_ieval w (v.reidx s) (e.reidx s) hx
        apply tr_all _ _ _ _ w
        intro y t Y hy
        exact tr_arrow _ _ _ _ ((h.reidx t).eq_iff
          (rep_ieval (w.reidx t) ((v.reidx s).reidx t) ((e.reidx s).reidx t) hy))
          ((hx.reidx t).eq_iff hy))
    exact (p.mp hf).mono fun _ h _ _ => h _ _
  have both := ((rep_finite v).mp hj.out).and inj
  have : HFinite I := ⟨(rep_finite u).mpr (both.mono fun i h => by
    have := h.1
    exact Finite.of_injective _ h.2)⟩
  exact small_of_card_le (J:=J) ((ple (rep_hcard u) (rep_hcard v)).mpr (both.mono fun i h => by
    have := h.1
    exact Nat.card_le_card_of_injective _ h.2))

instance [G.Small I] (p : IPred I) : G.Small (ISub p) := by
  have := Small.testable G I
  refine small_of_injection (J:=I) (opack ival) ?_
  intro x y h
  rw [opack_apply (legal_ival (p:=p)),opack_apply (legal_ival (p:=p))] at h
  exact ival_inj h

instance [G.Small I] [G.Small J] : G.Small (ProdObj I J) := by
  have := G.small_hFinite I
  have := G.small_hFinite J
  refine ⟨inferInstance,?_⟩
  rw [hcard_prod,hnatCast_mul]
  exact (G.small_mod I).mul (G.small_mod J)

instance (α : Type u) [Finite α] : G.Small (fixed α) := by
  refine ⟨inferInstance,?_⟩
  have h : (hcard (fixed α) : fixed ℝ) = std (Nat.card α : ℝ) :=
    (phnat (α:=ℝ) (rep_hcard (rep_std .first α))).unique (rep_std .first _)
  rw [h]; exact G.mod_std _

theorem Small.mono {H : Scale} (h : G.Small I) (e : G ≤ H) : H.Small I :=
  ⟨h.finite,h.mod.mono e⟩

theorem small_hFin {n : (fixed Nat)} (h : G.Mod n) : G.Small (HFin n) :=
  ⟨inferInstance,by rwa [hcard_hFin]⟩

class Light (G : Scale) (s : HFinset I) : Prop where
  bound : G.Mod (HFinset.card s)

theorem light_mod (G : Scale) (s : HFinset I) [G.Light s] : G.Mod (HFinset.card s) :=
  Light.bound

instance [G.Small I] (s : HFinset I) : G.Light s := by
  have := G.small_hFinite I
  exact ⟨(G.small_mod I).of_between (trop_hnatCast _) (hnatCast_le.mpr (HFinset.card_le s))⟩

instance (s : HFinset I) [G.Light s] : G.ModMass (count s) :=
  ⟨by rw [mass_count]; exact G.light_mod _⟩

instance (priority := low) light_small (G : Scale) (s : HFinset I) [G.Light s] : G.Small (ISub (HFinset.pred s)) :=
  ⟨inferInstance,by rw [HFinset.hcard_sub]; exact G.light_mod s⟩

theorem light_of_subset {s t : HFinset I} [G.Light t] (h : s ⊆ t) : G.Light s := by
  obtain ⟨j,a,hi⟩ := exists_rep_hy I
  obtain ⟨r,S,hs⟩ := (rep_hFinset hi).exists_rep s
  obtain ⟨q,T,ht⟩ := (rep_hFinset (hi.reidx r)).exists_rep t
  have hi := (hi.reidx r).reidx q
  have hs := hs.reidx q
  have d := tr_all _ _ (fun k => k ∈ s → k ∈ t) (fun i k => k ∈ S (q i) → k ∈ T i) hi
    (fun _ u _ hx => tr_arrow _ _ _ _ (HFinset.rep_mem (hi.reidx u) (hs.reidx u) hx)
      (HFinset.rep_mem (hi.reidx u) (ht.reidx u) hx))
  refine ⟨(G.light_mod t).of_between (trop_hnatCast _) (hnatCast_le.mpr ?_)⟩
  apply (ple (HFinset.rep_card hi hs) (HFinset.rep_card hi ht)).mpr
  exact (d.mp fun _ hx => h hx).mono fun i e => Finset.card_le_card fun _ => e _

instance (i : I) (s : HFinset I) [G.Light s] : G.Light (insert i s) := by
  refine ⟨((G.light_mod s).add G.mod_one).of_between (trop_hnatCast _) ?_⟩
  obtain ⟨j, aI, hI⟩ := exists_rep_hy I
  obtain ⟨r1, ak, hk⟩ := hI.exists_rep i
  obtain ⟨r2, as, hs⟩ := (rep_hFinset (hI.reidx r1)).exists_rep s
  have hI := ((hI.reidx r1).reidx r2)
  have hk := (hk.reidx r2)
  apply (ple (phnat (α:=ℝ) (HFinset.rep_card hI (HFinset.rep_ins hI hk hs)))
    (pa (phnat (α:=ℝ) (HFinset.rep_card hI hs)) (po _))).mpr
  exact Eventually.of_forall fun j => by
    classical
    exact_mod_cast Finset.card_insert_le _ _

instance : G.Light (∅ : HFinset I) := by
  obtain ⟨_,_,h⟩ := exists_rep_hy I
  have e : (HFinset.card (∅ : HFinset I) : fixed ℝ) = 0 :=
    ((phnat (α:=ℝ) (HFinset.rep_card h (HFinset.rep_emptySet h))).eq_iff (pz _)).mpr
      (Eventually.of_forall fun _ => by simp)
  exact ⟨e.symm ▸ G.mod_zero⟩

instance (i : I) : G.Light ({i} : HFinset I) := by
  obtain ⟨_,_,h⟩ := exists_rep_hy I
  obtain ⟨r,_,hi⟩ := h.exists_rep i
  have h := h.reidx r
  have e : (HFinset.card ({i} : HFinset I) : fixed ℝ) = 1 :=
    ((phnat (α:=ℝ) (HFinset.rep_card h (HFinset.rep_sing h hi))).eq_iff (po _)).mpr
      (Eventually.of_forall fun _ => by simp)
  exact ⟨e.symm ▸ G.mod_one⟩

instance (s : HFinset I) [t : Testable (ISub (HFinset.pred s))] : SlimSupport (count s) :=
  ⟨by unfold SupportObj; rwa [supp_count]⟩

abbrev sumOn (s : HFinset I) [G.Light s] (f : I → G.R) : G.R := reval (count s) f

abbrev sum [G.Small I] (f : I → G.R) : G.R :=
  letI := G.small_hFinite I
  sumOn (HFinset.univ I) f

theorem count_slim (G : Scale) (s : HFinset I) [G.Light s] : SlimSupport (count s) := by
  have := Small.testable G (ISub (HFinset.pred s))
  exact inferInstance

theorem plot_count {W : Probe} {A : W → Obj.{u}} {s : ∀ i, HFinset (A i)}
    (ha : Plot A) (hs : Plot s) : Plot (fun i => count (s i)) :=
  plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty W) ha) hs)

theorem plot_univ {W : Probe} {A : W → Obj.{u}} [∀ i, HFinite (A i)]
    (ha : Plot A) : Plot (fun i => HFinset.univ (A i)) :=
  plot_read _ _ _ (plot_assumeProof _ _ (plot_push _ _ (legal_auto empty W) ha))

theorem legal_sumOn :
    Legal (fun (K : Obj.{u}) (s : HFinset K) [G.Light s] => sumOn (G:=G) s) := by
  apply legal_fun
  intro W A h
  apply plot_fun
  intro T r s hs
  apply plot_fun
  intro U q d _
  apply plot_fun
  intro V l f hf
  have : ∀ i, G.Light (s (q (l i))) := fun i => d _
  have : ∀ i, SlimSupport (count (s (q (l i)))) := fun _ => count_slim G _
  exact plot_reval (((h.reindex r).reindex q).reindex l)
    (((plot_count (h.reindex r) hs).reindex q).reindex l) hf

theorem legal_sum :
    Legal (fun (K : Obj.{u}) [G.Small K] => sum (G:=G) (I:=K)) := by
  apply legal_fun
  intro W A h
  apply plot_fun
  intro V r d _
  have : ∀ i, G.Small (A (r i)) := d
  have : ∀ i, HFinite (A (r i)) := fun _ => G.small_hFinite _
  have q := h.reindex r
  exact ((legal_sumOn.map q).app (plot_univ q)).app
    (plot_proof (fun i => inferInstanceAs (G.Light (HFinset.univ (A (r i))))))

section

variable (s : HFinset I) [G.Light s] {f g : I → G.R}

theorem sumOn_const (c : G.R) :
    sumOn s (fun _ => c) = G.res (HFinset.card s) * c := by
  have := count_slim G s
  rw [sumOn,reval_const,mass_count]

theorem sumOn_add (hf : Legal f) (hg : Legal g) :
    sumOn s (fun i => f i + g i) = sumOn s f + sumOn s g :=
  let _ := count_slim G s
  reval_add _ hf hg

theorem sumOn_sub (hf : Legal f) (hg : Legal g) :
    sumOn s (fun i => f i - g i) = sumOn s f - sumOn s g :=
  let _ := count_slim G s
  reval_sub _ hf hg

theorem sumOn_mul (c : G.R) (hf : Legal f) :
    sumOn s (fun i => c * f i) = c * sumOn s f :=
  let _ := count_slim G s
  reval_mul _ _ hf

theorem sumOn_mono (hf : Legal f) (hg : Legal g) (h : ∀ i ∈ s, f i ≤ g i) :
    sumOn s f ≤ sumOn s g :=
  let _ := count_slim G s
  reval_mono_on _ hf hg (by simpa using h)

theorem sumOn_congr (hf : Legal f) (hg : Legal g) (h : ∀ i ∈ s, f i = g i) :
    sumOn s f = sumOn s g :=
  let _ := count_slim G s
  reval_congr _ hf hg (by simpa using h)

theorem sumOn_nonneg (hf : Legal f) (h : ∀ i ∈ s, 0 ≤ f i) : 0 ≤ sumOn s f := by
  have := count_slim G s
  rw [← reval_zero (count s)]
  exact sumOn_mono _ (legalK 0) hf h

theorem sumOn_approx {g : I → (fixed Real)} (hg : Legal g)
    (h : ∀ i ∈ s, AlmostEq G.v (g i) (f i).val) :
    AlmostEq G.v (hsumOn s g) (sumOn s f).val :=
  let _ := count_slim G s
  reval_approx_on _ hg (by simpa using h)

theorem sumOn_res {g : I → (fixed Real)} (hg : Legal g) (h : ∀ i ∈ s, G.Mod (g i)) :
    sumOn s (fun i => G.res (g i)) = G.res (hsumOn s g) :=
  let _ := count_slim G s
  reval_res_on _ hg (by simpa using h)


theorem sumOn_insert {i : I} (hi : i ∉ s) (hf : Legal f) :
    sumOn (insert i s) f = f i + sumOn s f := by
  have := count_slim G (insert i s)
  obtain ⟨a,h⟩ := hf.approxRes_on (count (insert i s))
  rw [supp_count] at h
  have e : hsumOn (insert i s) a = a i + hsumOn s a := by
    rw [hsumOn,hsumOn,heval_arr,heval_arr]
    obtain ⟨j, aI, hI⟩ := exists_rep_hy I
    obtain ⟨r1, as, hs⟩ := (rep_hFinset hI).exists_rep s
    obtain ⟨r2, ak, hk⟩ := ((hI.reidx r1)).exists_rep i
    obtain ⟨r3, af, hf⟩ := (rep_arr ((hI.reidx r1).reidx r2) (rep_std r2.stage ℝ)).exists_rep a
    have hI := (((hI.reidx r1).reidx r2).reidx r3)
    have hs := ((hs.reidx r2).reidx r3)
    have hk := (hk.reidx r3)
    have t := rep_eval hI (rep_count hI (HFinset.rep_ins hI hk hs)) hf
    apply (t.eq_iff (pa (rep_ieval hI (rep_std _ ℝ) hf hk) (rep_eval hI (rep_count hI hs) hf))).mpr
    filter_upwards [(tr_not _ _ (HFinset.rep_mem hI hs hk)).mp hi] with j hj
    classical
    simpa only [FMeasure.eval_count] using Finset.sum_insert (f:=af j) hj
  have l := legal_ieval_const a
  have v := sumOn_approx (insert i s) l h
  rw [e] at v
  exact R.eq_iff.mpr (v.symm.trans ((h i (by simp)).add
    (sumOn_approx s (f:=f) l (fun j hj => h j (by simp [hj])))))

theorem sumOn_empty (hf : Legal f) : sumOn ∅ f = 0 := by
  have empty : ∀ k : I, k ∉ (∅ : HFinset I) := by
    intro k
    obtain ⟨_,_,hi⟩ := exists_rep_hy I
    obtain ⟨r,_,hk⟩ := hi.exists_rep k
    have h := hi.reidx r
    exact (tr_not _ _ (HFinset.rep_mem h (HFinset.rep_emptySet h) hk)).mpr
      (Eventually.of_forall fun _ => Finset.notMem_empty _)
  rw [sumOn_congr _ hf (g:=fun _ => 0) (legalK 0) (fun i hi => (empty i hi).elim)]
  have := count_slim G (∅ : HFinset I)
  exact reval_zero _

open Classical in
theorem legal_spike {A : Type v} {Y : Space} [Law A Y] [AllLegal A] [Zero A]
    (i : I) (c : A) : Legal (fun j : I => if i = j then c else 0) :=
  legal_fun fun W _ hj => plot_ite (((legal_internal_eq.map (legal_auto I W)).app
    (legal_auto i W)).app hj) (legal_auto c W) (legal_auto 0 W)

open Classical in
theorem sumOn_spike {i : I} (hi : i ∈ s) (c : G.R) :
    sumOn s (fun j => if i = j then c else 0) = c := by
  have h := sumOn_approx s (legal_spike i c.val)
    (f:=fun j => if i = j then c else 0) (fun j _ => by
      by_cases hij : i = j
      · rw [if_pos hij,if_pos hij]; exact AlmostEq.refl _
      · rw [if_neg hij,if_neg hij,R.val_zero]; exact AlmostEq.refl _)
  have e : hsumOn s (fun j => if i = j then c.val else 0) = c.val := by
    let x := c.val
    obtain ⟨j, aI, hI⟩ := exists_rep_hy I
    obtain ⟨r1, as, hs⟩ := (rep_hFinset hI).exists_rep s
    obtain ⟨r2, ak, hk⟩ := ((hI.reidx r1)).exists_rep i
    obtain ⟨r3, ax, hx⟩ := (rep_std r2.stage ℝ).exists_rep x
    have hI := (((hI.reidx r1).reidx r2).reidx r3)
    have hs := ((hs.reidx r2).reidx r3)
    have hk := (hk.reidx r3)
    have t := rep_heval hI (rep_count hI hs) (fun j => if i = j then x else 0)
      (fun j l => if ak (r3 j) = l then ax j else 0) (by
        intro l u Y hy
        rw [ite_internal]
        exact rep_icond (rep_std _ ℝ) (rep_truthData _ _ ((hk.reidx u).eq_iff hy)) (hx.reidx u) (pz _))
    apply (t.eq_iff hx).mpr
    filter_upwards [(HFinset.rep_mem hI hs hk).mp hi] with j hj
    simp [hj]
  rw [e] at h
  exact R.eq_iff.mpr h.symm

theorem single_le_sumOn (hf : Legal f) (h : ∀ i ∈ s, 0 ≤ f i) {i : I} (hi : i ∈ s) :
    f i ≤ sumOn s f := by
  rw [← sumOn_spike s hi (f i)]
  apply sumOn_mono _ (legal_spike i (f i)) hf
  intro j hj; split
  · exact le_of_eq (congrArg _ ‹_›)
  · exact h j hj

theorem sumOn_lt (hf : Legal f) (hg : Legal g)
    (h : ∀ i ∈ s, f i ≤ g i) (e : ∃ i ∈ s, f i < g i) :
    sumOn s f < sumOn s g := by
  obtain ⟨i,hi,hlt⟩ := e
  rw [← sub_pos, ← sumOn_sub s hg hf]
  exact lt_of_lt_of_le (sub_pos.mpr hlt) (single_le_sumOn _ (legal_bin legal_sub hg hf)
    (fun i hi => sub_nonneg.mpr (h i hi)) hi)

end

section

variable [G.Small I] {f g : I → G.R}

theorem sum_const (c : G.R) :
    sum (fun _ : I => c) = G.res (hcard I) * c := by
  have := G.small_hFinite I
  simpa only [HFinset.card_univ] using sumOn_const (HFinset.univ I) c

theorem sum_add (hf : Legal f) (hg : Legal g) :
    sum (fun i => f i + g i) = sum f + sum g :=
  sumOn_add _ hf hg

theorem sum_sub (hf : Legal f) (hg : Legal g) :
    sum (fun i => f i - g i) = sum f - sum g :=
  sumOn_sub _ hf hg

theorem sum_mul (c : G.R) (hf : Legal f) :
    sum (fun i => c * f i) = c * sum f :=
  sumOn_mul _ _ hf

theorem sum_mono (hf : Legal f) (hg : Legal g) (h : ∀ i, f i ≤ g i) :
    sum f ≤ sum g :=
  sumOn_mono _ hf hg (fun i _ => h i)

theorem sum_nonneg (hf : Legal f) (h : ∀ i, 0 ≤ f i) : 0 ≤ sum f :=
  sumOn_nonneg _ hf (fun i _ => h i)

open Classical in
theorem sum_spike (i : I) (c : G.R) :
    sum (fun j => if i = j then c else 0) = c :=
  let _ := G.small_hFinite I
  sumOn_spike _ (HFinset.mem_univ i) c

theorem single_le_sum (hf : Legal f) (h : ∀ i, 0 ≤ f i) (i : I) : f i ≤ sum f :=
  let _ := G.small_hFinite I
  single_le_sumOn _ hf (fun i _ => h i) (HFinset.mem_univ _)

theorem sum_lt (hf : Legal f) (hg : Legal g)
    (h : ∀ i, f i ≤ g i) (e : ∃ i, f i < g i) :
    sum f < sum g :=
  let _ := G.small_hFinite I
  sumOn_lt _ hf hg (fun i _ => h i)
    (let ⟨i,hi⟩ := e; ⟨i,HFinset.mem_univ _,hi⟩)

theorem sum_approx [HFinite I] {g : I → (fixed Real)} (hg : Legal g)
    (h : ∀ i, AlmostEq G.v (g i) (f i).val) :
    AlmostEq G.v (hsum g) (sum f).val :=
  sumOn_approx _ hg fun i _ => h i

theorem sum_res [HFinite I] {g : I → (fixed Real)} (hg : Legal g) (h : ∀ i, G.Mod (g i)) :
    sum (fun i => G.res (g i)) = G.res (hsum g) :=
  sumOn_res _ hg fun i _ => h i

end
end Scale
end OAI.NumberTheory.RankCircuits.NSA
end
end

-- OAI.NumberTheory.RankCircuits.NSA.IPredTelescope
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA
open NSA Filter ShelfModel Transfer Transfer.Prog
universe u

variable {I : Obj.{u}}

namespace IPred


def fullP {I : Obj.{u}} : IPred I :=
  Prog.read ((_ : PUnit.{1}) × (Type u)) (fun ρ => ρ.2 → Prop) (fun ρ => fun _ : ρ.2 => True) (push _ _ (fixed (Type u)) empty I) (IPred I) (by
    obtain ⟨j, aI, hI⟩ := exists_rep_hy I
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hI) (rep_arr hI (rep_std j Prop)))

set_option maxHeartbeats 1500000 in
theorem rep_fullP {j : Stage}
    {I : Obj.{u}} {aI : (i : Sample) → Type u} (hI : Rep j I aI) :
    Rep j (fullP (I:=I)) (fun i => fun _ : (aI i) => True) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hI)

def emptyP {I : Obj.{u}} : IPred I :=
  Prog.read ((_ : PUnit.{1}) × (Type u)) (fun ρ => ρ.2 → Prop) (fun ρ => fun _ : ρ.2 => False) (push _ _ (fixed (Type u)) empty I) (IPred I) (by
    obtain ⟨j, aI, hI⟩ := exists_rep_hy I
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hI) (rep_arr hI (rep_std j Prop)))

set_option maxHeartbeats 1500000 in
theorem rep_emptyP {j : Stage}
    {I : Obj.{u}} {aI : (i : Sample) → Type u} (hI : Rep j I aI) :
    Rep j (emptyP (I:=I)) (fun i => fun _ : (aI i) => False) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hI)

def plus (k : I) (s : IPred I) : IPred I :=
  Prog.read ((ρ : ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2))) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 → Prop) (fun ρ => fun l => l = ρ.1.2 ∨ ρ.2 l) (push _ _ (IPred I) (push _ _ I (push _ _ (fixed (Type u)) empty I) k) s) (IPred I) (by
    obtain ⟨j, aI, hI⟩ := exists_rep_hy I
    obtain ⟨r1, ak, hk⟩ := hI.exists_rep k
    obtain ⟨r2, as, hs⟩ := (rep_arr (hI.reidx r1) (rep_std r1.stage Prop)).exists_rep s
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r2.stage)) ((hI.reidx r1).reidx r2)) (hk.reidx r2)) hs) (rep_arr ((hI.reidx r1).reidx r2) (rep_std r2.stage Prop)))

set_option maxHeartbeats 1500000 in
theorem rep_plus {j : Stage}
    {I : Obj.{u}} {aI : (i : Sample) → Type u} (hI : Rep j I aI)
    {k : I} {ak : (i : Sample) → (aI i)} (hk : Rep j k ak)
    {s : IPred I} {as : (i : Sample) → (aI i) → Prop} (hs : Rep j s as) :
    Rep j (plus k s) (fun i => fun l => l = (ak i) ∨ (as i) l) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hI) hk) hs)

@[simp] theorem mem_fullP (i : I) : i ∈ (fullP : IPred I) := by
  obtain ⟨j,a,h⟩ := exists_rep_hy I
  obtain ⟨r,x,hx⟩ := h.exists_rep i
  have h := h.reidx r
  exact (rep_truth (rep_ieval h (rep_std _ Prop) (rep_fullP h) hx)).mpr
    (Eventually.of_forall fun _ => trivial)

@[simp] theorem mem_emptyP (i : I) : i ∉ (emptyP : IPred I) := by
  obtain ⟨j,a,h⟩ := exists_rep_hy I
  obtain ⟨r,x,hx⟩ := h.exists_rep i
  have h := h.reidx r
  exact (tr_not _ _ (rep_truth (rep_ieval h (rep_std _ Prop) (rep_emptyP h) hx))).mpr
    (Eventually.of_forall fun _ => not_false)

@[simp] theorem mem_plus {s : IPred I} {k l : I} : l ∈ plus k s ↔ l = k ∨ l ∈ s := by
  obtain ⟨j, aI, hI⟩ := exists_rep_hy I
  obtain ⟨r1, ak, hk⟩ := hI.exists_rep k
  obtain ⟨r2, al, hl⟩ := ((hI.reidx r1)).exists_rep l
  obtain ⟨r3, as, hs⟩ := (rep_arr ((hI.reidx r1).reidx r2) (rep_std r2.stage Prop)).exists_rep s
  have hI := (((hI.reidx r1).reidx r2).reidx r3)
  have hk := ((hk.reidx r2).reidx r3)
  have hl := (hl.reidx r3)
  exact (rep_truth (rep_ieval hI (rep_std _ Prop) (rep_plus hI hk hs) hl)).trans
    (tr_or _ _ _ _ (hl.eq_iff hk) (rep_truth (rep_ieval hI (rep_std _ Prop) hs hl))).symm

theorem legal_plus : Legal (fun k : I => fun s => plus k s) :=
  legal_fun fun _ _ hk => plot_fun fun W r _ hs =>
    plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty W)
      (legal_auto I W)) (hk.reindex r)) hs)

end IPred

open IPred Growth HMeasure

private theorem tr_lt {j : Stage} {a : Sample → Type u} (hi : Rep j I a)
    {p : Arr I (IPred I)} {P : ∀ i, a i → a i → Prop} (hp : Rep j p P)
    {x y : I} {X Y : ∀ i, a i} (hx : Rep j x X) (hy : Rep j y Y) :
    Tr j (x ∈ p y) (fun i => P i (Y i) (X i)) :=
  rep_truth (rep_ieval hi (rep_std _ Prop) (rep_ieval hi (rep_arr hi (rep_std _ Prop)) hp hy) hx)

private theorem tr_sto {j : Stage} {a : Sample → Type u} (hi : Rep j I a)
    {p : Arr I (IPred I)} {P : ∀ i, a i → a i → Prop} (hp : Rep j p P) :
    Tr j ((∀ i, i ∉ p i) ∧ (∀ i j k, i ∈ p j → j ∈ p k → i ∈ p k) ∧
        ∀ i j, i ∉ p j → j ∉ p i → i = j)
      (fun n => (∀ i, ¬ P n i i) ∧ (∀ i j k, P n j i → P n k j → P n k i) ∧
        ∀ i j, ¬ P n j i → ¬ P n i j → i = j) := by
  refine tr_and _ _ _ _ ?_ (tr_and _ _ _ _ ?_ ?_)
  · apply tr_all _ _ _ _ hi
    exact fun _ r _ h => tr_not _ _ (tr_lt (hi.reidx r) (hp.reidx r) h h)
  · apply tr_all _ _ _ _ hi
    intro x r X hx
    apply tr_all _ _ _ _ (hi.reidx r)
    intro y s Y hy
    apply tr_all _ _ _ _ ((hi.reidx r).reidx s)
    intro z t Z hz
    have a := ((hi.reidx r).reidx s).reidx t
    have b := ((hp.reidx r).reidx s).reidx t
    have e := (hx.reidx s).reidx t
    have f := hy.reidx t
    exact tr_arrow _ _ _ _ (tr_lt a b e f) (tr_arrow _ _ _ _ (tr_lt a b f hz) (tr_lt a b e hz))
  · apply tr_all _ _ _ _ hi
    intro x r X hx
    apply tr_all _ _ _ _ (hi.reidx r)
    intro y s Y hy
    have a := (hi.reidx r).reidx s
    have b := (hp.reidx r).reidx s
    have e := hx.reidx s
    exact tr_arrow _ _ _ _ (tr_not _ _ (tr_lt a b e hy))
      (tr_arrow _ _ _ _ (tr_not _ _ (tr_lt a b hy e)) (e.eq_iff hy))

private theorem exists_sto (I : Obj.{u}) : ∃ p : Arr I (IPred I), (∀ i, i ∉ p i) ∧
      (∀ i j k, i ∈ p j → j ∈ p k → i ∈ p k) ∧
      ∀ i j, i ∉ p j → j ∉ p i → i = j := by
  obtain ⟨j,a,h⟩ := exists_rep_hy I
  let o (i : Sample) : LinearOrder (a i) := WellOrderingRel.isWellOrder.linearOrder
  let P (i : Sample) (x y : a i) := (o i).lt y x
  obtain ⟨p,hp⟩ := (rep_arr h (rep_arr h (rep_std j Prop))).exists_represented P
  refine ⟨p,(tr_sto h hp).mpr (Eventually.of_forall fun i => ?_)⟩
  letI := o i
  exact ⟨lt_irrefl,fun _ _ _ => lt_trans,fun _ _ a b => le_antisymm (le_of_not_gt b) (le_of_not_gt a)⟩

private theorem sum_chain₀ {I : Type*} [LinearOrder I] (f : (I → Prop) → ℝ)
    (s : Finset I) (down : ∀ i j, i < j → j ∈ s → i ∈ s) :
    ∑ j ∈ s, (f (fun i => i = j ∨ i < j) - f (fun i => i < j)) =
      f (fun i => i ∈ s) - f (fun _ => False) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | @insert a s h ih =>
    have e (i) : i ∈ s ↔ i < a :=
      ⟨h i, fun l => Finset.mem_of_mem_insert_of_ne
        (down _ _ l (Finset.mem_insert_self ..)) l.ne⟩
    rw [Finset.sum_insert (by simp [e]), ih (fun i j k m => (e i).mpr (k.trans (h j m)))]
    simp only [Finset.mem_insert,e]
    ring


private theorem chain_set₀ {I : Type u} [Finite I] (p : I → I → Prop) :
    ∃ s : Finset (I → Prop), (fun _ => True) ∈ s ∧ (fun _ => False) ∈ s ∧
      (∀ i, p i ∈ s ∧ (fun j => j = i ∨ p i j) ∈ s) ∧
      (s.card : ℝ) ≤ (Nat.card I : ℝ) + Nat.card I + 1 + 1 := by
    classical
    let := Fintype.ofFinite I
    let q (i : I) := fun j => j = i ∨ p i j
    refine ⟨insert _ (insert _ ((Finset.univ.image p) ∪ (Finset.univ.image q))),
      Finset.mem_insert_self .., Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
      fun i => ?_,?_⟩
    · constructor <;> apply Finset.mem_insert_of_mem <;> apply Finset.mem_insert_of_mem
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem p (Finset.mem_univ i))
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem q (Finset.mem_univ i))
    · rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
      norm_cast
      apply (Finset.card_insert_le ..).trans (Nat.succ_le_succ _)
      apply (Finset.card_insert_le ..).trans (Nat.succ_le_succ _)
      exact (Finset.card_union_le ..).trans
        (Nat.add_le_add Finset.card_image_le Finset.card_image_le)

private theorem chain_set [fin : HFinite I] (p : Arr I (IPred I)) :
    ∃ s : HFinset (IPred I), fullP ∈ s ∧ emptyP ∈ s ∧
      (∀ i, p i ∈ s ∧ plus i (p i) ∈ s) ∧
      (HFinset.card s : fixed ℝ) ≤ (hcard I : fixed ℝ) + hcard I + 1 + 1 := by
  obtain ⟨j,a,hi⟩ := exists_rep_hy I
  obtain ⟨r,P,hp⟩ := (rep_arr hi (rep_arr hi (rep_std j Prop))).exists_rep p
  obtain ⟨q,_,hfin⟩ := reindex_of_eventually ((rep_finite (hi.reidx r)).mp fin.out)
  have hi := (hi.reidx r).reidx q
  have hp := hp.reidx q
  have u := rep_arr hi (rep_std _ Prop)
  choose S hf he ht hc using fun i => @chain_set₀ _ (hfin i) (P (q i))
  obtain ⟨s,hs⟩ := (rep_hFinset u).exists_represented S
  refine ⟨s,(HFinset.rep_mem u hs (rep_fullP hi)).mpr (Eventually.of_forall hf),
    (HFinset.rep_mem u hs (rep_emptyP hi)).mpr (Eventually.of_forall he),?_,?_⟩
  · intro i
    obtain ⟨l,x,hx⟩ := hi.exists_rep i
    have t := rep_ieval (hi.reidx l) (u.reidx l) (hp.reidx l) hx
    exact ⟨(HFinset.rep_mem (u.reidx l) (hs.reidx l) t).mpr
        (Eventually.of_forall fun n => (ht (l n) (x n)).1),
      (HFinset.rep_mem (u.reidx l) (hs.reidx l) (rep_plus (hi.reidx l) hx t)).mpr
        (Eventually.of_forall fun n => (ht (l n) (x n)).2)⟩
  · have b := phnat (α:=ℝ) (rep_hcard hi)
    exact (ple (phnat (α:=ℝ) (HFinset.rep_card u hs))
      (pa (pa (pa b b) (po _)) (po _))).mpr (Eventually.of_forall hc)

private theorem chain_eval [fin : HFinite I] (p : Arr I (IPred I)) (ir : ∀ i, i ∉ p i)
    (tr : ∀ i j k, i ∈ p j → j ∈ p k → i ∈ p k)
    (tot : ∀ i j, i ∉ p j → j ∉ p i → i = j) (g : Arr (IPred I) (fixed ℝ)) :
    hsum (fun j => g (plus j (p j)) - g (p j)) = g fullP - g emptyP := by
  classical
  obtain ⟨j,a,hi⟩ := exists_rep_hy I
  have u := rep_arr hi (rep_std _ Prop)
  obtain ⟨r,P,hp⟩ := (rep_arr hi u).exists_rep p
  obtain ⟨t,F,hf⟩ := (rep_arr (u.reidx r) (rep_std _ ℝ)).exists_rep g
  have hi := (hi.reidx r).reidx t
  obtain ⟨q,_,finq⟩ := reindex_of_eventually ((rep_finite hi).mp fin.out)
  have hi := hi.reidx q
  have u := rep_arr hi (rep_std _ Prop)
  have hp := (hp.reidx t).reidx q
  have hf := hf.reidx q
  have h := rep_count hi (HFinset.rep_allS hi fin.out finq)
  have e := rep_heval hi h (fun k => g (plus k (p k)) - g (p k))
    (fun i k => F (q i) (fun x => x = k ∨ P (t (q i)) k x) - F (q i) (P (t (q i)) k)) (by
      intro k l K hk
      have a := hi.reidx l
      have b := u.reidx l
      have r := rep_ieval a b (hp.reidx l) hk
      exact ps (rep_ieval b (rep_std _ ℝ) (hf.reidx l) (rep_plus a hk r))
        (rep_ieval b (rep_std _ ℝ) (hf.reidx l) r))
  apply (e.eq_iff (ps (rep_ieval u (rep_std _ ℝ) hf (rep_fullP hi))
    (rep_ieval u (rep_std _ ℝ) hf (rep_emptyP hi)))).mpr
  filter_upwards [(tr_sto hi hp).mp ⟨ir,tr,tot⟩] with i hw
  let A := a (r (t (q i)))
  let R (x y : A) := P (t (q i)) y x
  have : IsStrictTotalOrder A R := { irrefl := hw.1, trans := hw.2.1, trichotomous := hw.2.2 }
  letI := linearOrderOfSTO R
  letI : Finite A := finq i
  letI := Fintype.ofFinite A
  simpa only [FMeasure.eval_count,Finset.mem_univ] using! sum_chain₀ (F (q i)) Finset.univ (by simp)

theorem sum_chain {I : Obj} {G : Scale} [G.Small I]
    (p : I → IPred I) (ir : ∀ i, i ∉ p i)
    (tr : ∀ i j k, i ∈ p j → j ∈ p k → i ∈ p k)
    (tot : ∀ i j, i ∉ p j → j ∉ p i → i = j)
    (f : IPred I → G.R) (lp : Legal p := by assumption) (lf : Legal f := by assumption) :
    Scale.sum (fun j => f (plus j (p j)) - f (p j)) = f fullP - f emptyP := by
  have := G.small_hFinite I
  have := Scale.Small.testable G I
  obtain ⟨p,rfl⟩ := lp.internal
  obtain ⟨s,hf,he,hs,k⟩ := chain_set p
  have d := G.small_mod I
  have : G.Light s := ⟨(((d.add d).add G.mod_one).add G.mod_one).of_between (trop_hnatCast _) k⟩
  have := G.count_slim s
  obtain ⟨g,h⟩ := lf.approxRes_on (count s)
  rw [supp_count] at h
  have lg := legal_ieval_const g
  have lp := legal_ieval_const p
  have l : Legal (fun j => g (plus j (p j)) - g (p j)) :=
    legalR₂ (· - ·)
      (legal_fun fun _ _ w => lg.map ((legal_plus.map w).app (lp.map w)))
      (legal_fun fun _ _ w => lg.map (lp.map w))
  have e := Scale.sum_approx (f:=fun j => f (plus j (p j)) - f (p j))
    l (fun j => (h _ (hs j).2).sub (h _ (hs j).1))
  rw [chain_eval p ir tr tot g] at e
  exact Scale.R.eq_iff.mpr (e.symm.trans ((h _ hf).sub (h _ he)))

theorem Scale.sum_nonpos_thru {G g : Scale} (hg : g ≤ G) [g.Small I] [G.Small I]
    (f : I → G.R) (lf : Legal f) (h : ∀ i, AlmostLE g.v (f i) 0) :
    AlmostLE g.v (Scale.sum f) 0 := by
  have := G.small_hFinite I
  have := Scale.Small.testable G I
  obtain ⟨a,ha⟩ := lf.approxRes
  have la := legal_ieval_const a
  have z := Scale.sum_approx la ha
  have e : AlmostLE g.v (hsum a) (hsum (fun _ : I => 0)) :=
    heval_ale _ (g.mod_mass _) la (legalK 0)
      (fun i _ => (AlmostEq.le (Scale.Tiny.mono (G:=G) (ha i) hg)).trans (h i))
  have t : hsum (fun _ : I => 0) = 0 := heval_zero _
  rw [t] at e
  have b : AlmostEq g.v (hsum a) (Scale.sum f).val := Scale.Tiny.mono (G:=G) z hg
  exact b.symm.le.trans e

theorem ipred_telescope_thru {G g : Scale} (hg : g ≤ G)
    [g.Small I]
    (μ : IPred I → G.R) (h : ∀ s i, i ∉ s → AlmostLE g.v (μ (plus i s)) (μ s))
    (hμ : Legal μ := by assumption) :
    AlmostLE g.v (μ fullP) (μ emptyP) := by
  have : G.Small I := Scale.Small.mono (by infer_instance) hg
  obtain ⟨p,ir,tr,tot⟩ := exists_sto I
  have lp := legal_ieval_const p
  have e := Scale.sum_nonpos_thru hg (fun j => μ (plus j (p j)) - μ (p j))
    (legal_bin Scale.legal_sub (legal_fun fun _ _ w => hμ.map ((legal_plus.map w).app (lp.map w)))
      (legal_fun fun _ _ w => hμ.map (lp.map w))) (fun j => by
        rw [Scale.R.val_sub]
        unfold AlmostLE
        rw [sub_zero]
        exact h _ _ (ir j))
  rw [sum_chain p ir tr tot μ lp hμ,Scale.R.val_sub] at e
  unfold AlmostLE at e
  rwa [sub_zero] at e

theorem ipred_telescope {G : Scale} [G.Small I]
    (μ : IPred I → G.R) (h : ∀ s i, i ∉ s → μ (plus i s) ≤ μ s)
    (hμ : Legal μ := by assumption) :
    μ fullP ≤ μ emptyP :=
  Scale.R.le_iff.mpr (ipred_telescope_thru (le_refl G) μ
    (fun s i hi => Scale.R.le_iff.mp (h s i hi)) hμ)

end OAI.NumberTheory.RankCircuits.NSA
end
end

-- OAI.NumberTheory.RankCircuits.NSA.Sections
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA
universe u v
open Filter ShelfModel Transfer Transfer.Prog

variable {I : Obj.{u}}

def ISections (A : I → Obj.{v}) : Obj := DArr (opack A)

variable {A : I → Obj.{v}}

def evalSec [Testable I] (x : ISections A) (h : Legal A) (i : I) : A i :=
  itransport _ _ (opack_apply h i)
    (deval (B := opack A) x i)


def Dyn.type (x : Dyn.{v}) : Obj.{v} :=
  readType ((_ : PUnit.{1}) × (GermKit.D.{v})) (fun ρ => ρ.2.type) (push _ _ Dyn.{v} empty x)

set_option maxHeartbeats 1500000 in
theorem rep_dyn {j : Stage}
    {x : Dyn.{v}} {ax : (i : Sample) → GermKit.D.{v}} (hx : Rep j x ax) :
    Rep j (Dyn.type x) (fun i => (ax i).type) :=
  rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hx)

@[simp] theorem Dyn.type_ibox {B : Obj} (x : B) : type (ibox x) = B := by
  obtain ⟨j,a,h⟩ := exists_rep_hy B
  obtain ⟨r,_,hx⟩ := h.exists_rep x
  exact (rep_dyn (rep_ibox (h.reidx r) hx)).unique (h.reidx r)

theorem Legal.boxed {x : ∀ i, A i} (hx : Legal x) : Legal (fun i => ibox (x i)) :=
  legal_fun fun _ _ hi => plot_ibox (hx.map hi)

theorem legal_dyn_type : Legal (@Dyn.type.{v}) :=
  legal_fun fun W _ h => plot_readType _ _ (plot_push _ _ (legal_auto empty W) h)

theorem Legal.family {x : ∀ i, A i} (hx : Legal x) : Legal A := by
  have t : Legal (fun i => Dyn.type (ibox (x i))) :=
    legal_fun fun _ _ h => legal_dyn_type.map (hx.boxed.map h)
  simpa using t

theorem tr_dyn {j : Stage} {a : Sample → Type u} (hi : Rep j I a)
    {A : Arr I (fixed (Type v))} {b : ∀ i, a i → Type v} (hb : Rep j A b)
    {f : Arr I Dyn.{v}} {F : ∀ i, a i → GermKit.D.{v}} (hf : Rep j f F) :
    Tr j (∀ i, Dyn.type (f i) = A i) (fun i => ∀ l, (F i l).type = b i l) := by
  apply tr_all _ _ _ _ hi
  intro i r X hx
  exact (rep_dyn (rep_ieval (hi.reidx r) (rep_std _ GermKit.D.{v}) (hf.reidx r) hx)).eq_iff
    (rep_ieval (hi.reidx r) (rep_std _ (Type v)) (hb.reidx r) hx)

def Dyn.unpack (A : Arr I (fixed (Type v))) (f : Arr I Dyn.{v}) (h : ∀ i, Dyn.type (f i) = A i) : DArr A :=
  Prog.read { ρ : ((ρ : ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Type v))) × (ρ.1.2 → GermKit.D.{v})) // ∀ l, (ρ.2 l).type = ρ.1.2 l } (fun ρ => (l : ρ.1.1.1.2) → ρ.1.1.2 l) (fun ρ => fun l => cast (ρ.2 l) (ρ.1.2 l).val) (assumeProof ((ρ : ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Type v))) × (ρ.1.2 → GermKit.D.{v})) (fun ρ => ∀ l, (ρ.2 l).type = ρ.1.2 l) (∀ i, Dyn.type (f i) = A i) (push _ _ (Arr I Dyn.{v}) (push _ _ (Arr I (fixed (Type v))) (push _ _ (fixed (Type u)) empty I) A) f) h) (DArr A) (by
    obtain ⟨j, aI, hI⟩ := exists_rep_hy I
    obtain ⟨r1, aA, hA⟩ := (rep_arr hI (rep_std j (Type v))).exists_rep A
    obtain ⟨r2, af, hf⟩ := (rep_arr (hI.reidx r1) (rep_std r1.stage GermKit.D.{v})).exists_rep f
    obtain ⟨r3, _, ah⟩ := reindex_of_eventually ((tr_dyn ((hI.reidx r1).reidx r2) (hA.reidx r2) hf).mp h)
    exact fits _ _ _ _ _ _ (models_assumeProof ((ρ : ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Type v))) × (ρ.1.2 → GermKit.D.{v})) (fun ρ => ∀ l, (ρ.2 l).type = ρ.1.2 l) (∀ i, Dyn.type (f i) = A i) _ h _ ah (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r3.stage)) (((hI.reidx r1).reidx r2).reidx r3)) ((hA.reidx r2).reidx r3)) (hf.reidx r3))) (rep_darr (((hI.reidx r1).reidx r2).reidx r3) ((hA.reidx r2).reidx r3)))

set_option maxHeartbeats 1500000 in
theorem rep_unpack {j : Stage}
    {I : Obj.{u}} {aI : (i : Sample) → Type u} (hI : Rep j I aI)
    {A : Arr I (fixed (Type v))} {aA : (i : Sample) → (aI i) → Type v} (hA : Rep j A aA)
    {f : Arr I Dyn.{v}} {af : (i : Sample) → (aI i) → GermKit.D.{v}} (hf : Rep j f af)
    (h : ∀ i, Dyn.type (f i) = A i) (ah : ∀ i, ∀ l, ((af i) l).type = (aA i) l) :
    Rep j (Dyn.unpack A f h) (fun i => fun l => cast ((ah i) l) ((af i) l).val) :=
  rep_read _ _ _ _ _ _ _ (models_assumeProof ((ρ : ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Type v))) × (ρ.1.2 → GermKit.D.{v})) (fun ρ => ∀ l, (ρ.2 l).type = ρ.1.2 l) (∀ i, Dyn.type (f i) = A i) _ h _ ah (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hI) hA) hf))

theorem Dyn.unpack_apply (A : Arr I (fixed (Type v))) (f : Arr I Dyn.{v})
    (h : ∀ i, Dyn.type (f i) = A i) (i : I) : ibox (unpack A f h i) = f i := by
  obtain ⟨j, aI, hI⟩ := exists_rep_hy I
  obtain ⟨r1, aA, hA⟩ := (rep_arr hI (rep_std j (Type v))).exists_rep A
  obtain ⟨r2, af, hf⟩ := (rep_arr (hI.reidx r1) (rep_std r1.stage GermKit.D.{v})).exists_rep f
  obtain ⟨r3, ak, hk⟩ := (((hI.reidx r1).reidx r2)).exists_rep i
  obtain ⟨r4, _, ah⟩ := reindex_of_eventually ((tr_dyn (((hI.reidx r1).reidx r2).reidx r3) ((hA.reidx r2).reidx r3) (hf.reidx r3)).mp h)
  have hI := ((((hI.reidx r1).reidx r2).reidx r3).reidx r4)
  have hA := (((hA.reidx r2).reidx r3).reidx r4)
  have hf := ((hf.reidx r3).reidx r4)
  have hk := (hk.reidx r4)
  apply ((rep_ibox (rep_ieval hI (rep_std _ (Type v)) hA hk)
    (rep_deval hI hA (rep_unpack hI hA hf h ah) hk)).eq_iff
      (rep_ieval hI (rep_std _ GermKit.D.{v}) hf hk)).mpr
  have e (x : GermKit.D.{v}) (T : Type v) (h : x.type = T) : GermKit.D.mk T (cast h x.val) = x := by
    subst T; rfl
  exact Eventually.of_forall fun j => e _ _ (ah j _)

@[simp] theorem ibox_itransport (A B : Obj) (h : A = B) (x : A) :
    ibox (itransport _ _ h x) = ibox x := by subst B; rw [itransport_eq]

variable [Testable I]

def packSec (x : ∀ i, A i) (hx : Legal x) : ISections A :=
  Dyn.unpack (opack A) (opack fun i => ibox (x i)) fun i => by
    rw [opack_apply hx.boxed, opack_apply hx.family, Dyn.type_ibox]

@[simp] theorem eval_pack_sec (x : ∀ i, A i) (hx : Legal x) (h : Legal A) (i : I) :
    evalSec (packSec x hx) h i = x i := by
  apply ibox_inj
  unfold evalSec packSec
  rw [ibox_itransport, Dyn.unpack_apply, opack_apply hx.boxed]

theorem evalSec_ext (h : Legal A) {x y : ISections A}
    (e : ∀ i, evalSec x h i = evalSec y h i) : x = y := by
  refine darr_ext (B := opack A) fun i => ibox_inj ?_
  simpa [evalSec] using congrArg ibox (e i)

theorem Legal.sections {x : ∀ i, A i} (hx : Legal x) :
    ∃ y : ISections A, ∃ h, x = evalSec y h :=
  ⟨packSec x hx, hx.family, funext fun _ => (eval_pack_sec ..).symm⟩


theorem plot_deval {W : Probe} {B : W → Obj.{u}} {C : ∀ i, Arr (B i) (fixed (Type v))}
    {x : ∀ i, DArr (C i)} {k : ∀ i, B i} (hb : Plot B) (hc : Plot C) (hx : Plot x)
    (hk : Plot k) : Plot (fun i => deval (x i) (k i)) :=
  plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _
    (legal_auto empty W) hb) hc) hx) hk)

theorem plot_dyn_unpack {W : Probe} {B : W → Obj.{u}} {C : ∀ i, Arr (B i) (fixed (Type v))}
    {f : ∀ i, Arr (B i) Dyn.{v}} {h : ∀ i k, Dyn.type (f i k) = C i k}
    (hb : Plot B) (hc : Plot C) (hf : Plot f) :
    Plot (fun i => Dyn.unpack (C i) (f i) (h i)) :=
  plot_read _ _ _ (plot_assumeProof _ _ (plot_push _ _ (plot_push _ _
    (plot_push _ _ (legal_auto empty W) hb) hc) hf))

set_option maxHeartbeats 1500000 in
theorem legal_evalSec : Legal (@evalSec.{u,v}) := by
  apply legal_fun
  intro W B hb
  apply plot_fun
  intro T r C hc
  apply plot_fun
  intro X s d _
  have h := (hb.reindex r).reindex s
  have : ∀ i, Testable (B (r (s i))) := d
  have ho := plot_opack h (legal_auto (fixed (Type v)) X) (hc.reindex s)
  apply plot_fun
  intro Y t x hx
  apply plot_fun
  intro Z q H _
  apply plot_fun
  intro U l k hk
  have hd := plot_deval ((((h.reindex t).reindex q).reindex l))
    (((ho.reindex t).reindex q).reindex l) ((hx.reindex q).reindex l) hk
  have e : ∀ i, ieval (opack (C (s (t (q (l i)))))) (k i) = C (s (t (q (l i)))) (k i) :=
    fun i => opack_apply (H (l i)) _
  have eq : ∀ (W : Probe) (A B : W → Obj.{v}) (x : ∀ i, A i) (e : ∀ i, A i = B i),
      Plot x → Plot (fun i => itransport _ _ (e i) (x i)) := by
    intro W A B x e a
    obtain rfl := funext e
    simpa [itransport_eq]
  exact eq _ _ _ _ e hd

set_option maxHeartbeats 1500000 in
theorem legal_packSec : Legal (@packSec.{u,v}) := by
  apply legal_fun
  intro W B hb
  apply plot_fun
  intro T r C hc
  apply plot_fun
  intro X s d _
  have h := (hb.reindex r).reindex s
  have : ∀ i, Testable (B (r (s i))) := d
  have ho := plot_opack h (legal_auto (fixed (Type v)) X) (hc.reindex s)
  apply plot_fun
  intro Y t x hx
  have : ∀ i, Testable (B (r (s (t i)))) := fun _ => d _
  have hu := plot_opack (h.reindex t) (legal_auto Dyn.{v} Y)
    (f:=fun i j => ibox (x i j)) (plot_fun fun _ e _ hk => plot_ibox ((hx.reindex e).app hk))
  apply plot_fun
  intro Z q H _
  exact plot_dyn_unpack ((h.reindex t).reindex q) ((ho.reindex t).reindex q) (hu.reindex q)

end OAI.NumberTheory.RankCircuits.NSA
end
end

-- OAI.NumberTheory.RankCircuits.HX.Signature
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX

open NSA

structure Knobs where
  Wire : Type 1
  Arr : Wire → Wire → Type
  ar : NSA.Obj.{0} → Prop

  [wireLaw : Law Wire (internalSpace Dyn.{1})]
  [arrLaw : ∀ A B, Law (Arr A B) (internalSpace Dyn.{0})]
  [allWire : AllLegal Wire]
  [allArr : ∀ A B, AllLegal (Arr A B)]
  [group : ∀ A B, AddCommGroup (Arr A B)]

  prodCore : Wire → Wire → Wire
  idCore : ∀ A, Arr A A
  compCore : ∀ {A B D}, Arr B D → Arr A B → Arr A D
  pairCore : ∀ {A B D}, Arr D A → Arr D B → Arr D (prodCore A B)
  fstCore : ∀ A B, Arr (prodCore A B) A
  sndCore : ∀ A B, Arr (prodCore A B) B
  inlCore : ∀ A B, Arr A (prodCore A B)
  inrCore : ∀ A B, Arr B (prodCore A B)
  piCore : ∀ {I : NSA.Obj.{0}}, (I → Wire) → Wire
  tupleCore : ∀ {A} {I : NSA.Obj.{0}} {W : I → Wire}, (∀ i, Arr A (W i)) → Arr A (piCore W)
  evalCore : ∀ {I : NSA.Obj.{0}} (W : I → Wire) (i : I), Arr (piCore W) (W i)
  diagCore : ∀ (I : NSA.Obj.{0}) (A : Wire), Arr A (piCore (fun _ : I => A))
  singleCore : ∀ {I : NSA.Obj.{0}} (W : I → Wire) (i : I), Arr (W i) (piCore W)
  subtotalCore : ∀ {I : NSA.Obj.{0}} (A : Wire), IPred I → Arr (piCore (fun _ : I => A)) A

namespace Knobs

instance (K : Knobs) : Law K.Wire (internalSpace Dyn.{1}) := K.wireLaw
instance (K : Knobs) (A B : K.Wire) : Law (K.Arr A B) (internalSpace Dyn.{0}) := K.arrLaw A B
instance (K : Knobs) : AllLegal K.Wire := K.allWire
instance (K : Knobs) (A B : K.Wire) : AllLegal (K.Arr A B) := K.allArr A B
instance (K : Knobs) (A B : K.Wire) : AddCommGroup (K.Arr A B) := K.group A B

class Ar (K : Knobs) (I : NSA.Obj.{0}) : Prop where
  size : K.ar I

variable {K : Knobs} {A B D E : K.Wire} {I : NSA.Obj.{0}}

def prod : K.Wire → K.Wire → K.Wire :=
  @prodCore K

def id : ∀ A, K.Arr A A :=
  @idCore K

def Arr.comp : ∀ {A B D}, K.Arr B D → K.Arr A B → K.Arr A D :=
  @compCore K

def Arr.pair : ∀ {A B D}, K.Arr D A → K.Arr D B → K.Arr D (prod A B) :=
  @pairCore K

def fst : ∀ A B, K.Arr (prod A B) A :=
  @fstCore K

def snd : ∀ A B, K.Arr (prod A B) B :=
  @sndCore K

def inl : ∀ A B, K.Arr A (prod A B) :=
  @inlCore K

def inr : ∀ A B, K.Arr B (prod A B) :=
  @inrCore K

def pi : ∀ {I : NSA.Obj.{0}}, (I → K.Wire) → K.Wire :=
  @piCore K

def tuple : ∀ {A} {I : NSA.Obj.{0}} {W : I → K.Wire}, (∀ i, K.Arr A (W i)) → K.Arr A (pi W) :=
  @tupleCore K

def eval : ∀ {I : NSA.Obj.{0}} (W : I → K.Wire) (i : I), K.Arr (pi W) (W i) :=
  @evalCore K

def diag : ∀ (I : NSA.Obj.{0}) (A : K.Wire), K.Arr A (pi (fun _ : I => A)) :=
  @diagCore K

def single : ∀ {I : NSA.Obj.{0}} (W : I → K.Wire) (i : I), K.Arr (W i) (pi W) :=
  @singleCore K

def subtotal : ∀ {I : NSA.Obj.{0}} (A : K.Wire), IPred I → K.Arr (pi (fun _ : I => A)) A :=
  @subtotalCore K

def Arr.prod (f : K.Arr A B) (g : K.Arr D E) :
    K.Arr (prod A D) (prod B E) :=
  (f.comp (fst _ _)).pair (g.comp (snd _ _))

def swap (A B : K.Wire) : K.Arr (prod A B) (prod B A) :=
  (snd _ _).pair (fst _ _)

def add (A : K.Wire) : K.Arr (prod A A) A := fst _ _ + snd _ _
def sub (A : K.Wire) : K.Arr (prod A A) A := fst _ _ - snd _ _

def block {W Z : I → K.Wire} (f : ∀ i, K.Arr (W i) (Z i)) :
    K.Arr (pi W) (pi Z) :=
  tuple (fun i => (f i).comp (eval W i))

def codiag (I : NSA.Obj.{0}) (A : K.Wire) :
    K.Arr (pi (fun _ : I => A)) A :=
  subtotal A IPred.fullP

class Coherent (K : Knobs) : Prop where
  legal_zero : Legal (fun A B => (0 : K.Arr A B))
  legal_hadd : Legal (fun A B (f g : K.Arr A B) => f+g)
  legal_neg : Legal (fun A B (f : K.Arr A B) => -f)
  legal_hsub : Legal (fun A B (f g : K.Arr A B) => f-g)
  legal_prod : Legal (@prod K)
  legal_id : Legal (@id K)
  legal_comp : Legal (@Arr.comp K)
  legal_pair : Legal (@Arr.pair K)
  legal_fst : Legal (@fst K)
  legal_snd : Legal (@snd K)
  legal_inl : Legal (@inl K)
  legal_inr : Legal (@inr K)
  legal_pi : Legal (fun I [K.Ar I] => @pi K I)
  legal_tuple : Legal (fun A I [K.Ar I] => @tuple K A I)
  legal_eval : Legal (fun I [K.Ar I] => @eval K I)
  legal_diag : Legal (fun I [K.Ar I] => @diag K I)
  legal_single : Legal (fun I [K.Ar I] => @single K I)
  legal_subtotal : Legal (fun I [K.Ar I] => @subtotal K I)

  fst_inl (A B : K.Wire) : (fst A B).comp (inl ..) = id A
  fst_inr (A B : K.Wire) : (fst A B).comp (inr ..) = 0
  snd_inl (A B : K.Wire) : (snd A B).comp (inl ..) = 0
  snd_inr (A B : K.Wire) : (snd A B).comp (inr ..) = id B
  sum_id (A B : K.Wire) :
    (inl A B).comp (fst ..) + (inr A B).comp (snd ..) = id _
  fst_pair {A B D : K.Wire} (f : K.Arr D A) (g : K.Arr D B) : (fst ..).comp (f.pair g) = f
  snd_pair {A B D : K.Wire} (f : K.Arr D A) (g : K.Arr D B) : (snd ..).comp (f.pair g) = g

  eval_diag {I : NSA.Obj.{0}} [K.Ar I] (A : K.Wire) (i : I) :
    (eval (fun _ => A) i).comp (diag _ _) = id A
  subtotal_empty {I : NSA.Obj.{0}} [K.Ar I] {A : K.Wire} :
    subtotal (I := I) A IPred.emptyP = 0
  subtotal_plus {I : NSA.Obj.{0}} [K.Ar I] (A : K.Wire) {p : IPred I} {i : I} (hi : i ∉ p) :
    subtotal A (IPred.plus i p) = eval (fun _ => A) i + subtotal A p
  eval_tuple {I : NSA.Obj.{0}} [K.Ar I] {A : K.Wire} {W : I → K.Wire} {f : ∀ i, K.Arr A (W i)} {i : I}
      (hW : Legal W) (hf : Legal f) :
    (eval W i).comp (tuple f) = f i
  eval_single_self {I : NSA.Obj.{0}} [K.Ar I] {W : I → K.Wire} {i : I} (hW : Legal W) :
    (eval W i).comp (single W i) = id _
  eval_single_of_ne {I : NSA.Obj.{0}} [K.Ar I] {W : I → K.Wire} {i j : I} (h : j ≠ i) (hW : Legal W) :
    (eval W j).comp (single W i) = 0
  codiag_single {I : NSA.Obj.{0}} [K.Ar I] (A : K.Wire) (i : I) :
    (codiag I A).comp (single (fun _ => A) i) = id _
  comp_codiag {I : NSA.Obj.{0}} [K.Ar I] {A B : K.Wire} (f : K.Arr A B) :
    f.comp (codiag I A) = (codiag I B).comp (block (fun _ => f))

variable [K.Coherent]

set_option maxHeartbeats 1500000 in
theorem legal_Arr_prod : Legal (@Arr.prod K) := by
  exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => plot_fun fun J_5 r_4 x_5 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Coherent.legal_pair J_5) (Plot.app (Plot.asLegal ‹Plot x_1› J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))) (Plot.app (Plot.app (Coherent.legal_prod J_5) (Plot.app (Plot.asLegal ‹Plot x› J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Coherent.legal_comp J_5) (Plot.app (Plot.app (Coherent.legal_prod J_5) (Plot.app (Plot.asLegal ‹Plot x› J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))) (Plot.app (Plot.asLegal ‹Plot x› J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))) (Plot.app (Plot.asLegal ‹Plot x_4› J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))) (Plot.app (Plot.app (Coherent.legal_fst J_5) (Plot.app (Plot.asLegal ‹Plot x› J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Coherent.legal_comp J_5) (Plot.app (Plot.app (Coherent.legal_prod J_5) (Plot.app (Plot.asLegal ‹Plot x› J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))) ‹Plot x_5›) (Plot.app (Plot.app (Coherent.legal_snd J_5) (Plot.app (Plot.asLegal ‹Plot x› J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))
set_option maxHeartbeats 1500000 in
theorem legal_swap : Legal (@swap K) := by
  exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Coherent.legal_pair J_1) ‹Plot x_1›) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (Plot.app (Plot.app (Coherent.legal_prod J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)) (Plot.app (Plot.app (Coherent.legal_snd J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)) (Plot.app (Plot.app (Coherent.legal_fst J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)
set_option maxHeartbeats 1500000 in
theorem legal_add : Legal (@add K) := by
  exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Coherent.legal_hadd J) (Plot.app (Plot.app (Coherent.legal_prod J) ‹Plot x›) ‹Plot x›)) ‹Plot x›) (Plot.app (Plot.app (Coherent.legal_fst J) ‹Plot x›) ‹Plot x›)) (Plot.app (Plot.app (Coherent.legal_snd J) ‹Plot x›) ‹Plot x›)
set_option maxHeartbeats 1500000 in
theorem legal_sub : Legal (@sub K) := by
  exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Coherent.legal_hsub J) (Plot.app (Plot.app (Coherent.legal_prod J) ‹Plot x›) ‹Plot x›)) ‹Plot x›) (Plot.app (Plot.app (Coherent.legal_fst J) ‹Plot x›) ‹Plot x›)) (Plot.app (Plot.app (Coherent.legal_snd J) ‹Plot x›) ‹Plot x›)
set_option maxHeartbeats 1500000 in
theorem legal_block : Legal (fun I [K.Ar I] => @block K I) := by
  exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Coherent.legal_tuple J_4) (Plot.app (Plot.app (Plot.app (Coherent.legal_pi J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))) (plot_fun fun J_5 r_4 x_5 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Coherent.legal_comp J_5) (Plot.app (Plot.app (Plot.app (Coherent.legal_pi J_5) (Plot.app (Plot.asLegal ‹Plot x› J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i)))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_2› J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))) ‹Plot x_5›)) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_3› J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))) ‹Plot x_5›)) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_4› J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))) ‹Plot x_5›)) (Plot.app (Plot.app (Plot.app (Plot.app (Coherent.legal_eval J_5) (Plot.app (Plot.asLegal ‹Plot x› J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i)))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))) ‹Plot x_5›))
set_option maxHeartbeats 1500000 in
theorem legal_codiag : Legal (fun I [K.Ar I] => @codiag K I) := by
  exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Plot.app (Plot.app (Coherent.legal_subtotal J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (plot_proof fun i => x_1 (ieval r_1 i))) ‹Plot x_2›) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (fun ρ x => True) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type) (legal_auto Transfer.Prog.empty J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))))


end Knobs

structure Sig (G : Scale) extends Knobs where
  [coherent : toKnobs.Coherent]
  arity {I : NSA.Obj.{0}} [G.Small I] : toKnobs.Ar I

variable {G : Scale}
instance instSigCoherent (K : Sig G) : K.toKnobs.Coherent := K.coherent

instance instSigArity (K : Sig G) {I : NSA.Obj.{0}}
    [NSA.Scale.Small G I] : K.toKnobs.Ar I := K.arity

end OAI.NumberTheory.RankCircuits.HX
end
end

-- OAI.NumberTheory.RankCircuits.HX.Simp
section
end

-- OAI.NumberTheory.RankCircuits.Place.Frobenius
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NumberField Module

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

def Unram (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) : Prop :=
  ¬ (p.val : ℤ) ∣ discr K

def IsInertia (v : FinEmb K p) (σ : Gal(K/ℚ)) : Prop :=
  ∀ x, ‖v x‖ ≤ 1 → ‖v (σ x) - v x‖ < 1

def IsFrobenius (v : FinEmb K p) (σ : Gal(K/ℚ)) : Prop :=
  ∀ x, ‖v x‖ ≤ 1 → ‖v (σ x) - v x ^ p.val‖ < 1

def frobeniusAt (v : FinEmb K p) : Gal(K/ℚ) :=
  Classical.epsilon (IsFrobenius v)

def diffLog (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) : ℝ :=
  -Real.log ‖(discr K : Cp p)‖ / finrank ℚ K

end OAI.NumberTheory.RankCircuits
end
end

