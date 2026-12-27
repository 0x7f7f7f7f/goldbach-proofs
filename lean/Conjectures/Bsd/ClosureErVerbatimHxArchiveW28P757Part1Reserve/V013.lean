import Conjectures.Bsd.ClosureErVerbatimHxArchiveW28P757Part1Reserve.V012

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

-- OAI.NumberTheory.RankCircuits.Rich.Space
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w


open Filter ShelfModel Transfer Lift

def otherSide {I : Obj} (p : IPred I) : IPred I := arrLift (fun a _ => ¬a) p p

theorem mem_other {I : Obj} {p : IPred I} {i : I} : i ∈ otherSide p ↔ i ∉ p := by
  change Truth (ieval (otherSide p) i) ↔ ¬Truth (p i)
  rw [otherSide,arrLift_apply]
  obtain ⟨j,A,h⟩ := exists_rep_hy (p i)
  exact (rep_truth (rep_map₂ (fun a _ => ¬a) h h)).trans
    (tr_not _ _ (rep_truth h)).symm

theorem predicate_lift {I J : Obj} {p : IPred I} (f : Arr J I)
    (h : ∀ j, f j ∈ p) : IsInternal (fun j => isub _ (h j)) := by
  obtain ⟨k,A,B,a,b⟩ := pair_rep_hy I J
  obtain ⟨r,F,hf⟩ := (rep_arr b a).exists_rep f
  obtain ⟨q,P,hp⟩ := (rep_arr (a.reidx r) (rep_std _ Prop)).exists_rep p
  have a := (a.reidx r).reidx q
  have b := (b.reidx r).reidx q
  have hf := hf.reidx q
  have u := (tr_all J _ (fun j => f j ∈ p) (fun i j => P i (F (q i) j)) b
    (fun _ z _ hx => rep_truth (rep_ieval (a.reidx z) (rep_std _ Prop) (hp.reidx z)
      (rep_ieval (b.reidx z) (a.reidx z) (hf.reidx z) hx)))).mp h
  obtain ⟨w,_,e⟩ := reindex_of_eventually u
  have a := a.reidx w
  have b := b.reidx w
  have hf := hf.reidx w
  have hp := hp.reidx w
  have d := rep_isubtype a hp
  obtain ⟨g,hg⟩ := (rep_arr b d).exists_represented
    (fun i j => ⟨F (q (w i)) j,e i j⟩)
  refine ⟨g,funext fun j => ?_⟩
  obtain ⟨z,X,hx⟩ := b.exists_rep j
  have m := rep_ieval (b.reidx z) (a.reidx z) (hf.reidx z) hx
  apply ival_inj
  rw [ival_isub]
  exact m.unique (rep_ival (a.reidx z) (hp.reidx z)
    (rep_ieval (b.reidx z) (d.reidx z) (hg.reidx z) hx))

private theorem sub_internal {I J : Obj} {p : IPred I} {f : J → I}
    (hf : IsInternal f) (h : ∀ j, f j ∈ p) : IsInternal (fun j => isub _ (h j)) := by
  obtain ⟨f,rfl⟩ := hf
  exact predicate_lift f h

theorem Legal.split {I : Obj} {α : I → Type u} {S : Space} [∀ i, Law (α i) S]
    (p : IPred I) {x : ∀ i, α i}
    (l : Legal (fun j : ISub p => x (ival j)))
    (r : Legal (fun j : ISub (otherSide p) => x (ival j))) : Legal x := by
  refine legal_fun fun P f hf => ?_
  obtain ⟨f,rfl⟩ := hf.internal
  have aux {p : IPred I} (l : Legal (fun j : ISub p => x (ival j))) (g : (Arr P P))
      (h : ∀ j, f (g j) ∈ p) : Plot (fun j => x (f (g j))) := by
    have k := l.map (x := fun j => isub _ (h j)) ((plot_internal _).mpr (sub_internal ((isInternal_arr f).comp (isInternal_arr g)) h))
    exact (congrArg (fun t : P → I => Plot (fun j => x (t j)))
      (show (fun j => ival (isub _ (h j))) = fun j => f (g j) from
       funext fun _ => ival_isub ..)).mp k
  apply plot_locality (icomp p f)
  · intro g h; exact aux l g (fun i => by
      have u := h i
      change Truth (ieval (icomp p f) (g i)) at u
      rwa [icomp_apply] at u)
  · intro g h; exact aux r g (fun i => by
      apply mem_other.mpr
      have u := h i
      change ¬Truth (ieval (icomp p f) (g i)) at u
      rwa [icomp_apply] at u)

structure RSpace where
  carrier : Type u
  live : ∀ {I : Obj.{3}}, (I → carrier) → Prop
  pull {I J : Obj.{3}} {x : I → carrier} (f : J → I) :
    live x → IsInternal f → live (fun j => x (f j))
  split {I : Obj.{3}} (p : IPred I) {x : I → carrier} :
    live (fun j : ISub p => x (ival j)) →
    live (fun j : ISub (otherSide p) => x (ival j)) → live x

class RLaw (α : Type u) (U : outParam RSpace.{v}) where
  mark : α → U.carrier

structure Richly {I : Obj.{3}} {α : I → Type u} {S : Space} [∀ i, Law (α i) S]
    {U : RSpace} [∀ i, RLaw (α i) U] (x : ∀ i, α i) : Prop where
  legal : Legal x
  live : U.live (fun i => RLaw.mark (x i))

section
variable {I J : Obj.{3}} {α : I → Type u} {S : Space} [∀ i, Law (α i) S]
    {U : RSpace} [∀ i, RLaw (α i) U] {x : ∀ i, α i}

theorem Richly.pull (h : Richly x) (f : J → I) (hf : IsInternal f := by assumption) :
    Richly (fun j => x (f j)) := by
  exact ⟨legal_fun fun _ _ v => h.legal.map (hf.legal.map v), U.pull f h.live hf⟩

theorem Richly.split (p : IPred I)
    (l : Richly (fun j : ISub p => x (ival j)))
    (r : Richly (fun j : ISub (otherSide p) => x (ival j))) : Richly x :=
  ⟨.split p l.legal r.legal,U.split p l.live r.live⟩

end

def RLaw.pull {α : Type u} {β : Type v} {U : RSpace}
    [RLaw β U] (f : α → β) : RLaw α U :=
  ⟨fun x => RLaw.mark (f x)⟩

instance {α : Type u} {U : RSpace} [RLaw α U] (p : α → Prop) :
    RLaw (Subtype p) U := RLaw.pull Subtype.val

end OAI.NumberTheory.RankCircuits.NSA

namespace OAI.NumberTheory.RankCircuits.NSA
universe u


private theorem part_kernel {I : Obj} {R : I → I → Prop} (p : IPred I)
    (l : OnKernel (fun i j : ISub p => R (ival i) (ival j))) :
    OnKernel (fun i j => i ∈ p → j ∈ p → R i j) := by
  by_cases ne : ∃ i, i ∈ p
  · obtain ⟨k,hk⟩ := ne
    obtain ⟨a,e,g⟩ := switch_exists p (iid I) (iconst I k)
    have m (i : I) (h : i ∈ p) : a i = i := (e i h).trans (iid_apply _)
    have t (i : I) : a i ∈ p := by
      by_cases h : i ∈ p
      · rwa [m i h]
      rw [g i h,iconst_apply]; exact hk
    apply (l.pull (predicate_lift a t)).mp
    intro i j r hi hj
    simpa only [ival_isub,m i hi,m j hj] using r
  · exact OnKernel.all fun i _ hi _ => (ne ⟨i,hi⟩).elim

theorem OnKernel.split {I : Obj} {R : I → I → Prop} (p : IPred I)
    (l : OnKernel (fun i j : ISub p => R (ival i) (ival j)))
    (r : OnKernel (fun i j : ISub (otherSide p) => R (ival i) (ival j))) :
    OnKernel R := by
  have a := OnKernel.test (isInternal_arr p)
  apply (a.and ((part_kernel p l).and (part_kernel (otherSide p) r))).mp
  intro i j k
  have e : i ∈ p ↔ j ∈ p := iff_of_eq (congrArg Truth k.1)
  by_cases h : i ∈ p
  · exact k.2.1 h (e.mp h)
  · exact k.2.2 (mem_other.mpr h) (mem_other.mpr (mt e.mpr h))

theorem Petit.split {I : Obj} {α : I → Type u} {S : Space} [∀ i, Law (α i) S]
    (p : IPred I) {x : ∀ i, α i}
    (l : Petit (fun j : ISub p => x (ival j)))
    (r : Petit (fun j : ISub (otherSide p) => x (ival j))) : Petit x :=
  ⟨.split p l.legal r.legal,.split p l.small r.small⟩

end OAI.NumberTheory.RankCircuits.NSA
end
end

-- OAI.NumberTheory.RankCircuits.Rich.Tokens
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w
variable {G : Scale} {I J : Obj}

def Penalty (f : I → G.R) := Reward (fun i => - f i)
def TwoWay (f : I → G.R) := Reward f ∧ Penalty f

section
variable (α : I → Type u) {S : Space} [∀ i, Law (α i) S] {U : RSpace} [∀ i, RLaw (α i) U]

structure TokenRack where
  T : Obj.{3}
  ne : Nonempty T
  get : ∀ i, T → α i
  rich {J : Obj.{3}} (f : J → I) (t : J → T) :
    IsInternal f → IsInternal t → Richly (fun j => get (f j) (t j))
  surj (i) : Function.Surjective (get i)

def Stocked := Nonempty (TokenRack α)

structure TokenMint extends TokenRack α where
  lift {J : Obj.{3}} (f : J → I) (x : ∀ j, α (f j)) :
    IsInternal f → Richly x → ∃ t : J → T, IsInternal t ∧ x = fun j => get (f j) (t j)

def Minted := Nonempty (TokenMint α)

variable {α}

theorem Minted.stocked (h : Minted α) : Stocked α := h.map TokenMint.toTokenRack

def TokenRack.pull (h : TokenRack α) (f : J → I) (hf : IsInternal f := by assumption) :
    TokenRack (fun j => α (f j)) where
  T := h.T
  ne := h.ne
  get j := h.get (f j)
  rich _ t hg ht := h.rich _ t (IsInternal.comp hf hg) ht
  surj _ := h.surj _

theorem Stocked.pull (h : Stocked α) (f : J → I) (hf : IsInternal f := by assumption) :
    Stocked (fun j => α (f j)) := Nonempty.map (fun q => q.pull f hf) h

def TokenMint.pull (h : TokenMint α) (f : J → I) (hf : IsInternal f := by assumption) :
    TokenMint (fun j => α (f j)) where
  toTokenRack := h.toTokenRack.pull f hf
  lift _ x hg := h.lift _ x (IsInternal.comp hf hg)

theorem Minted.pull (h : Minted α) (f : J → I) (hf : IsInternal f := by assumption) :
    Minted (fun j => α (f j)) := Nonempty.map (fun q => q.pull f hf) h

theorem Minted.of_probe [Testable I] (h : ∀ (P : Probe) (r : (Arr P I)),
    Minted (fun i => α (r i))) : Minted α := by
  obtain ⟨P,r,s,e⟩ := Testable.exists_retract (A := I)
  exact Eq.mp (congrArg (fun g : I → I => Minted (fun i => α (g i))) (funext e))
    ((h P r).pull s (isInternal_arr s))

end
end OAI.NumberTheory.RankCircuits.NSA
end
end

-- OAI.NumberTheory.RankCircuits.Rich.Optimization
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA
universe u
variable {G : Scale} {I J : Obj}


open Filter ShelfModel Transfer

theorem first_internal {A B : Obj} : IsInternal (fun x : ProdObj A B => ifst x) := by
  obtain ⟨j,X,Y,h,k⟩ := pair_rep_hy A B
  have d := rep_prod h k
  obtain ⟨g,e⟩ := (rep_arr d h).exists_represented (fun _ z => z.1)
  refine ⟨g,funext fun x => ?_⟩
  obtain ⟨r,F,t⟩ := d.exists_rep x
  exact (rep_ifst (h.reidx r) (k.reidx r) t).unique
    (rep_ieval (d.reidx r) (h.reidx r) (e.reidx r) t)

theorem second_internal {A B : Obj} : IsInternal (fun x : ProdObj A B => isnd x) := by
  obtain ⟨j,X,Y,h,k⟩ := pair_rep_hy A B
  have d := rep_prod h k
  obtain ⟨g,e⟩ := (rep_arr d k).exists_represented (fun _ z => z.2)
  refine ⟨g,funext fun x => ?_⟩
  obtain ⟨r,F,t⟩ := d.exists_rep x
  exact (rep_isnd (h.reidx r) (k.reidx r) t).unique
    (rep_ieval (d.reidx r) (k.reidx r) (e.reidx r) t)

theorem internal_equality {A B : Obj} {f g : A → B} (hf : IsInternal f) (hg : IsInternal g) :
    IsPredicate (fun a => f a = g a) := by
  obtain ⟨f,rfl⟩ := hf
  obtain ⟨g,rfl⟩ := hg
  obtain ⟨j,X,Y,h,k⟩ := pair_rep_hy A B
  obtain ⟨u,F,s⟩ := (rep_arr h k).exists_rep f
  obtain ⟨v,H,t⟩ := ((rep_arr h k).reidx u).exists_rep g
  have a := (h.reidx u).reidx v
  have b := (k.reidx u).reidx v
  obtain ⟨q,d⟩ := (rep_arr a (rep_std _ Prop)).exists_represented (fun i x => F (v i) x = H i x)
  refine ⟨q,fun x => ?_⟩
  obtain ⟨r,Z,e⟩ := a.exists_rep x
  have a := a.reidx r
  have b := b.reidx r
  exact ((rep_ieval a b ((s.reidx v).reidx r) e).eq_iff
    (rep_ieval a b (t.reidx r) e)).trans
      (rep_truth (rep_ieval a (rep_std _ Prop) (d.reidx r) e)).symm

private theorem fst_predicate (I J : Obj) :
    IsPredicate (fun z : ProdObj I (ProdObj I J) => ifst (isnd z) = ifst z) :=
  internal_equality (first_internal.comp second_internal) first_internal

theorem Reward.which_max [Testable I] {f : I → J → G.R} (ne : Nonempty J)
    (hf : Reward (fun p : (ProdObj I J) => f (ifst p) (isnd p))) :
    ∃ t : (Arr I J), ∀ i y, f i y ≤ f i (t i) := by
  obtain ⟨s,h⟩ := hf.maximize (fun i p => ifst p = i) (fun i => ⟨ipair i ne.some,by simp⟩) (fst_predicate I J)
  obtain ⟨t,e⟩ : IsInternal (fun i => isnd (s i)) := second_internal.comp (isInternal_arr s)
  refine ⟨t,fun i y => ?_⟩
  simpa only [ifst_ipair,isnd_ipair,(h i).1,congrFun e] using
    (h i).2 (ipair i y) (by simp)

theorem Reward.is_max {f : I → J → G.R} {g : I → G.R}
    (le : ∀ i j, f i j ≤ g i) (eq : ∀ i, ∃ j, f i j = g i)
    (hf : Reward (fun p : (ProdObj I J) => f (ifst p) (isnd p))) : Reward g :=
  hf.of_max (fun i p => ifst p = i)
    (by rintro _ _ rfl; apply le)
    (fun i => let ⟨j,e⟩ := eq i; ⟨ipair i j,by simp,by simpa using e⟩) (fst_predicate I J)

section
variable {α : I → Type u} {S : Space} [∀ i, Law (α i) S] {U : RSpace} [∀ i, RLaw (α i) U]

def RewardOn (f : ∀ i, α i → G.R) :=
  ∀ (J : Obj.{3}) (u : J → I), IsInternal u → ∀ x : (j : J) → α (u j), Richly x →
    Reward (fun j => f (u j) (x j))

def PenaltyOn (f : ∀ i, α i → G.R) :=
  ∀ (J : Obj.{3}) (u : J → I), IsInternal u → ∀ x : (j : J) → α (u j), Richly x →
    Penalty (fun j => f (u j) (x j))

theorem Stocked.max [Testable I] (s : Stocked α) (f : ∀ i, α i → G.R) (hf : RewardOn f) :
    ∃ x : (i : I) → α i, Legal x ∧ ∀ i y, f i y ≤ f i (x i) := by
  obtain ⟨z⟩ := s
  obtain ⟨P,r,u,e⟩ := Testable.exists_retract (A := I)
  let g (p : P) (t : z.T) := f (r p) (z.get _ t)
  have a : IsInternal (fun p : ProdObj P z.T => r (ifst p)) :=
    (isInternal_arr r).comp first_internal
  obtain ⟨t,h⟩ := Reward.which_max (f := g) z.ne
    (hf _ _ a _ (z.rich _ _ a second_internal))

  have lz : Legal z.get := by
    refine legal_fun fun W a ha => plot_fun fun K b d hd => ?_
    exact plot_iff_legal.mpr (z.rich _ _ (ha.reindex b).internal hd.internal).legal
  refine ⟨fun i => z.get i (t (u i)),?_,fun i y => ?_⟩
  · exact legal_fun fun _ _ w =>
      (lz.map w).app ((legal_ieval_const t).map ((legal_ieval_const u).map w))
  obtain ⟨v,rfl⟩ := z.surj i y
  have w := h (u i) v
  unfold g at w
  rwa [e] at w

theorem Stocked.min [Testable I] (s : Stocked α) (f : ∀ i, α i → G.R) (hf : PenaltyOn f) :
    ∃ x : (i : I) → α i, Legal x ∧ ∀ i y, f i (x i) ≤ f i y := by
  simpa only [neg_le_neg_iff] using s.max (fun i y => -f i y) hf
end

section
variable {I : Obj.{3}}
variable {α : I → Type u} {S : Space} [∀ i, Law (α i) S] {U : RSpace} [∀ i, RLaw (α i) U]

theorem Stocked.reward (s : Stocked α) (f : ∀ i, α i → G.R) {g : I → G.R}
    (le : ∀ i x, f i x ≤ g i)
    (eq : ∀ i, ∃ x, f i x = g i) (hf : RewardOn f) : Reward g := by
  obtain ⟨z⟩ := s
  refine Reward.is_max (f := fun i t => f i (z.get i t)) (fun _ _ => le _ _) (fun i => ?_)
    (hf _ _ first_internal _ (z.rich _ _ first_internal second_internal))
  exact (z.surj i).exists.mp (eq i)

theorem Stocked.penalty (s : Stocked α) (f : ∀ i, α i → G.R) {g : I → G.R}
    (le : ∀ i x, g i ≤ f i x)
    (eq : ∀ i, ∃ x, f i x = g i) (hf : PenaltyOn f) : Penalty g :=
  s.reward (fun i x => -f i x) (fun i x => neg_le_neg (le i x))
    (by simpa only [neg_inj]) hf
end

end OAI.NumberTheory.RankCircuits.NSA
end
end

-- OAI.NumberTheory.RankCircuits.NSA.MaxRange
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
open Growth Filter ShelfModel Transfer Transfer.Prog Lift

variable {g : Scale} {f : g.R → g.R}

theorem interval_legal {a b : g.R} (h : a ≤ b) :
    ∃ p : (fixed Real) → g.R, Legal p ∧ (∀ x, a ≤ p x ∧ p x ≤ b) ∧
      ∀ y : g.R, a ≤ y → y ≤ b → p y.val = y := by
  let r (x : (fixed Real)) := max a.val (min x b.val)

  have hm x : g.Mod (r x) := by
    rcases le_total (min x b.val) a.val with e|e
    · unfold r; rw [max_eq_left e]; exact a.mod
    unfold r; rw [max_eq_right e]
    rcases le_total 0 (min x b.val) with t|t
    · exact Scale.Mod.of_between b.mod t (min_le_right ..)
    exact Grow.trans (Grow.of_abs_le (by
      rw [abs_of_nonpos t,abs_of_nonpos (e.trans t)]
      exact neg_le_neg e)) a.mod
  have l : Legal r := legal_fun fun P _ hx =>
    Lift.plot_map₂ Max.max (legal_auto a.val P) (Lift.plot_map₂ Min.min hx (legal_auto b.val P))
  refine ⟨(fun x => g.res (r x)), Scale.legal_res_of_mod l hm, ?_, ?_⟩
  · intro x
    have l := (Scale.res_le_iff a.mod (hm x)).mpr (AlmostLE.of_le (le_max_left ..))
    have t := (Scale.res_le_iff (hm x) b.mod).mpr
      (AlmostLE.of_le (max_le (show a.val ≤ b.val from h) (min_le_right ..)))
    rw [Scale.res_val] at l t
    exact ⟨l,t⟩
  · intro y ya yb
    change g.res (max a.val (min y.val b.val)) = y
    rw [min_eq_left (show y.val ≤ b.val from yb),max_eq_right (show a.val ≤ y.val from ya),Scale.res_val]

abbrev MeshIndex := HFin horizonN

instance : Nonempty MeshIndex := by
  obtain ⟨j,N,h⟩ := exists_rep_hy horizonN
  exact (tr_nonempty _ _ (rep_hfin h)).mpr
    (((plt (pz _) h).mp (horizonN_gt 0)).mono fun _ e => ⟨⟨0,e⟩⟩)

def meshWeight (i : MeshIndex) : Hy ℝ := hval i / horizonH

private theorem mesh_rep {j : Stage} {N : Sample → ℕ} {i : MeshIndex}
    {F : ∀ k, Fin (N k)} (h : Rep j horizonN N) (e : Rep j i F) :
    Rep j (meshWeight i) (fun k => ((F k).val : ℝ) / (N k : ℝ)) :=
  pd (phnat (α:=ℝ) (rep_hval h e)) (phnat (α:=ℝ) h)

theorem meshWeight_bounds (i : MeshIndex) : 0 ≤ meshWeight i ∧ meshWeight i ≤ 1 := by
  obtain ⟨j,N,h⟩ := exists_rep_hy horizonN
  obtain ⟨r,F,e⟩ := (rep_hfin h).exists_rep i
  have d := mesh_rep (h.reidx r) e
  constructor
  · exact (ple (pz _) d).mpr (Eventually.of_forall fun _ => by positivity)
  · exact (ple d (po _)).mpr (Eventually.of_forall fun k =>
      div_le_one_of_le₀ (Nat.cast_le.mpr (F k).isLt.le) (Nat.cast_nonneg _))

private theorem approx_fin {x : ℝ} {n : ℕ} (hx : 0 ≤ x) (hx' : x ≤ 1) (h : 0 < n) :
    ∃ i : Fin n, |(i.val : ℝ)/n - x| ≤ (n : ℝ)⁻¹ := by
  rcases hx'.eq_or_lt with e|e
  · subst x
    cases n with
    | zero => exact (lt_irrefl _ h).elim
    | succ k =>
      refine ⟨⟨k,Nat.lt_succ_self k⟩,?_⟩
      simp only [Nat.cast_succ]
      rw [div_sub_one (by positivity : (k : ℝ)+1 ≠ 0)]
      simp [abs_div, abs_of_pos (show 0 < (k : ℝ)+1 by positivity)]
  · have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr h
    have z := Nat.floor_le (mul_nonneg hx hn.le)
    have t := Nat.lt_floor_add_one (x*n)
    have k : x*n < (n : ℝ) := by nlinarith

    refine ⟨⟨_,Nat.cast_lt.mp (z.trans_lt k)⟩,?_⟩
    dsimp
    rw [div_sub' hn.ne', abs_div, abs_of_pos hn, inv_eq_one_div]
    gcongr
    exact abs_le.mpr ⟨by linarith, by linarith⟩


theorem approx_meshWeight {x : Hy ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    ∃ i : MeshIndex, |meshWeight i - x| ≤ horizonH⁻¹ := by
  obtain ⟨j,N,X,h,e⟩ := pair_rep_hy horizonN x
  refine (tr_ex MeshIndex _ (fun i => |meshWeight i - x| ≤ horizonH⁻¹)
    (fun k i => |((i : Fin (N k)).val : ℝ) / N k - X k| ≤ (N k : ℝ)⁻¹)
    (rep_hfin h) ?_).mpr ?_
  · intro i r F a
    have d := ps (mesh_rep (h.reidx r) a) (e.reidx r)
    simpa only [horizonH,abs_eq_max_neg] using
      ple (pmax d (pn d)) (pii (phnat (α:=ℝ) (h.reidx r)))
  · filter_upwards [(ple (pz _) e).mp hx,(ple e (po _)).mp hx',
      (plt (pz _) h).mp (horizonN_gt 0)] with k a b c
    exact approx_fin a b c

open Scale

private theorem mesh_mod (i : MeshIndex) : g.Mod (meshWeight i) :=
  Mod.of_between g.mod_one (meshWeight_bounds i).1 (meshWeight_bounds i).2

def Scale.probeDial (g : Scale) (i : MeshIndex) : g.R := g.res' (meshWeight i) (mesh_mod i)

theorem Scale.legal_probeDial : Legal g.probeDial := by
  apply legal_res_of_mod (G:=g) (f:=meshWeight) _ mesh_mod
  refine legal_fun fun W x h => ?_
  have e : Plot (fun i => hval (x i)) :=
    plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty W) (legal_auto horizonN W)) h)
  exact Lift.plot_map₂ (fun a b : ℝ => a/b)
    (Lift.plot_map (fun n : ℕ => (n : ℝ)) e) (legal_auto horizonH W)

theorem Scale.probeDial_bounds (i : MeshIndex) : 0 ≤ g.probeDial i ∧ g.probeDial i ≤ 1 := by
  have a := (res_le_iff g.mod_zero (mesh_mod i)).mpr (AlmostLE.of_le (meshWeight_bounds i).1)
  have b := (res_le_iff (mesh_mod i) g.mod_one).mpr (AlmostLE.of_le (meshWeight_bounds i).2)
  rw [res_zero] at a
  rw [res_one] at b
  exact ⟨a,b⟩

theorem Scale.probeDial_surject {x : g.R} (hp : 0 ≤ x) (hq : x ≤ 1) : ∃ i, g.probeDial i = x := by
  obtain ⟨i,h⟩ := approx_meshWeight (x:=x.val) hp hq
  refine ⟨i,res_eq ?_⟩
  have t : g.Tiny horizonH⁻¹ := by
    intro e
    have d := e.mul (Grow.refl horizonH)
    rw [one_mul,inv_mul_cancel₀ horizon_inf.1.ne'] at d
    exact g.below d
  exact Grow.trans_much (Grow.of_abs_le (h.trans (le_abs_self _))) t

def Scale.probeMesh (a b : g.R) (i : MeshIndex) : g.R := a + g.probeDial i * (b-a)

theorem Scale.legal_probeMesh : Legal (@Scale.probeMesh g) :=
  legal_fun fun _ _ ha => plot_fun fun _ r _ hb => plot_fun fun _ s _ hi =>
    (legal_add.map ((ha.reindex r).reindex s)).app
      ((legal_mul.map (legal_probeDial.map hi)).app
        ((legal_sub.map (hb.reindex s)).app ((ha.reindex r).reindex s)))

theorem Scale.probeMesh_bounds {a b : g.R} (h : a ≤ b) (i : MeshIndex) :
    a ≤ probeMesh a b i ∧ probeMesh a b i ≤ b := by
  obtain ⟨l,u⟩ := g.probeDial_bounds i
  unfold probeMesh
  constructor <;> nlinarith

theorem Scale.probeMesh_surject {a x b : g.R} (l : a ≤ x) (u : x ≤ b) :
    ∃ i, probeMesh a b i = x := by

  rcases (l.trans u).eq_or_lt with e|e
  · subst b
    exact ⟨Classical.ofNonempty,by simp [probeMesh]; exact le_antisymm l u⟩
  obtain ⟨i,h⟩ := probeDial_surject (x := (x-a)/(b-a))
    (div_nonneg (by linarith) (by linarith))
    (div_le_one_of_le₀ (by linarith) (by linarith))
  exact ⟨i, by rw [probeMesh,h,div_mul_cancel₀ _ (sub_pos.mpr e).ne']; ring⟩

theorem Legal.max_interval (hf : Legal f) {a b : g.R} (h : a ≤ b) :
    ∃ x, a ≤ x ∧ x ≤ b ∧ ∀ y, a ≤ y → y ≤ b → f y ≤ f x := by
  obtain ⟨i,t⟩ := Legal.exists_max (f := fun i => f (probeMesh a b i)) (legal_fun fun _ _ k => hf.map (((legal_probeMesh.map (legal_auto a _)).app (legal_auto b _)).app k))
  refine ⟨_,(probeMesh_bounds h i).1,(probeMesh_bounds h i).2, fun y u v => ?_⟩
  obtain ⟨j,rfl⟩ := probeMesh_surject u v
  exact t j


theorem Legal.cut (hf : Legal f) (h : ∀ x : g.R, 0 ≤ x → Much 2 1 x → Much 2 (f x) 1)
    (e : ∃ b, 0 ≤ b ∧ f b ≤ 0) {r : g.R} (rp : 0 < r) (ra : Grow 2 1 r) :
    ∃ x, 0 ≤ x ∧ Grow 2 x 1 ∧ f x ≤ r := by
  obtain ⟨b,bp,fb⟩ := e
  by_cases bl : Grow 2 b 1
  · exact ⟨_,bp,bl, fb.trans rp.le⟩
  by_contra! k
  let d := r / 2 / b
  have bn : b ≠ 0 := by rintro e; rw [e] at bl; exact bl (Grow.zero _)
  have dp : 0 < d := div_pos (half_pos rp) (lt_of_le_of_ne bp (Ne.symm bn))
  have fee : d * b = r / 2 := div_mul_cancel₀ _ bn
  have t : Legal (fun x => min r (f x) + d*x) :=
    legal_fun fun W _ hx =>
      (legal_add.map ((legal_min.map (legal_auto r W)).app (hf.map hx))).app
        ((legal_mul.map (legal_auto d W)).app hx)
  obtain ⟨x,xp,xb,m⟩ := t.max_interval bp
  have u := k 0 le_rfl (Grow.zero _)
  have ux := m 0 le_rfl bp
  simp only [min_eq_left u.le,mul_zero,add_zero] at ux
  have dx := mul_le_mul_of_nonneg_left xb dp.le
  have xl : Grow 2 x 1 := by
    by_contra z
    have a := (h x xp z).trans_grow ra
    have q := Much.abs_lt (Grow.trans_much (Grow.add (Grow.refl _) (Grow.refl _)) a)
    rw [abs_of_pos rp] at q
    linarith only [ux,dx,fee,(le_abs_self _).trans_lt q,min_le_right r (f x)]
  have l := xl.add (Grow.refl 1)
  have p := add_nonneg xp zero_le_one
  have y : x+1 ≤ b := (le_abs_self _).trans ((Much.abs_lt (Grow.trans_much l bl)).le.trans_eq
    (abs_of_nonneg bp))
  have v := k (x+1) p l
  have vx := m (x+1) p y
  simp only [min_eq_left v.le,mul_add,mul_one] at vx
  linarith only [vx,dp,min_le_left r (f x)]

end OAI.NumberTheory.RankCircuits.NSA
end
end

-- OAI.NumberTheory.RankCircuits.Rich.Tactic.Knotted
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w

def Knotted {I : Obj.{u}} {α : I → Sort v} (x : ∀ i, α i) :=
  OnKernel (fun i j => x i ≍ x j)

variable {I : Obj} {α : I → Sort u} {x : ∀ i, α i}

theorem Knotted.pull {J : Obj} (h : Knotted x)
    (f : J → I) (hf : IsInternal f) :
    Knotted (fun j => x (f j)) := OnKernel.pull h hf

theorem Knotted.const {A : Sort u} (x : A) :
    Knotted (fun _ : I => x) := OnKernel.all fun _ _ => .refl _

theorem Knotted.domain [Testable I] : Knotted x :=
  (OnKernel.test (f := fun i : I => i) ⟨iid I,funext fun _ => (iid_apply _).symm⟩).mp (by rintro i _ rfl; rfl)

namespace RichMeta.Knot

theorem plug {R Q : I → I → Prop} (h : OnKernel fun i j => R i j → Q i j)
    (a : OnKernel R) : OnKernel Q :=
  (h.and a).mp fun _ _ hh => hh.1 hh.2

theorem proof {p q : Prop} (a : p) (b : q) : a ≍ b :=
  proof_irrel_heq ..

theorem cod (A B : Sort u) (C : A → Sort v) (D : B → Sort v)
    (h : A ≍ B) (H : ∀ x y, x ≍ y → C x ≍ D y) :
    C ≍ D := by
  obtain rfl := eq_of_heq h
  exact heq_of_eq (funext fun _ => eq_of_heq (H _ _ (.refl _)))

theorem piEq (A B : Sort u) (C : A → Sort v) (D : B → Sort v)
    (h : A ≍ B) (H : ∀ x y, x ≍ y → C x ≍ D y) :
    (∀ x, C x) ≍ (∀ y, D y) := by
  have e := cod _ _ _ _ h H
  obtain rfl := eq_of_heq h
  obtain rfl := eq_of_heq e
  rfl

theorem applyEq (A B : Sort u) (C : A → Sort v) (D : B → Sort v)
    (f : ∀ x, C x) (g : ∀ y, D y) (a : A) (b : B)
    (fg : f ≍ g) (ab : a ≍ b) (H : ∀ x y, x ≍ y → C x ≍ D y) :
    f a ≍ g b := by
  cases ab
  obtain rfl := eq_of_heq (cod _ _ _ _ (.refl _) H)
  obtain rfl := eq_of_heq fg
  rfl

theorem lambdaEq (A B : Sort u) (C : A → Sort v) (D : B → Sort v)
    (f : ∀ x, C x) (g : ∀ y, D y)
    (h : A ≍ B) (fg : ∀ x y, x ≍ y → f x ≍ g y) :
    f ≍ g := by
  exact Function.hfunext (eq_of_heq h) fg

def Open (R : I → I → Prop) : Prop := OnKernel R
end RichMeta.Knot
end OAI.NumberTheory.RankCircuits.NSA
end
end

-- OAI.NumberTheory.RankCircuits.Rich.Tactic.Small
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w

variable {I : Obj}

section
variable {α : I → Type u} {S : Space} [∀ i, Law (α i) S] {x : ∀ i, α i}

theorem Petit.knotted (h : Petit x) : Knotted x := h.small

theorem Petit.of_knotted (s : Knotted x) (h : Legal x) : Petit x :=
  ⟨h,s⟩

end

theorem Petit.boxed {D : I → Obj} {x : ∀ i, D i} (h : Petit x) (hd : Knotted D) :
    Boxed x := by
  have aux {A B : Obj} {a : A} {b : B} (e : A = B) (h : HEq a b) :
      HEq (ibox a) (ibox b) := by
    subst B; rw [eq_of_heq h]
  have k : Petit (fun i => ibox (x i)) :=
    ⟨h.legal.boxed, (OnKernel.and hd h.small).mp fun i j z => aux (eq_of_heq z.1) z.2⟩
  exact k.internal

private theorem small_test {P : Probe} (B : P → Obj) (hb : IsInternal B)
    [∀ p, Testable (B p)] (r : (Arr I P))
    (x : ∀ i, B (r i)) (h : Boxed x) : Knotted x := by
  have := hb.testable_extend
  apply (OnKernel.test (hb.pair_internal (isInternal_arr r) h)).mp
  intro i j e
  have he : (⟨r i, x i⟩ : Σ p, B p) = ⟨r j, x j⟩ := by
    rw [← hb.slot_pair (r i) (x i), ← hb.slot_pair (r j) (x j), e]
  exact (Sigma.mk.inj he).2

theorem Boxed.knotted {D : I → Obj} [∀ i, Testable (D i)]
    {x : ∀ i, D i} (h : Boxed x) (hd : Knotted D) : Knotted x := by
  obtain ⟨_,u,r,e⟩ := OnKernel.factor hd
  have t := h.family.comp (isInternal_arr u)
  have H : D = fun i => D (u (r i)) := funext fun i => (eq_of_heq (e i)).symm
  revert x
  rw [H]
  intro x hx
  exact small_test _ t r x hx

theorem Boxed.petit {D : I → Obj} [∀ i, Testable (D i)]
    {x : ∀ i, D i} (h : Boxed x) (hd : Knotted D) : Petit x :=
  ⟨h.legal,h.knotted hd⟩

theorem IsInternal.id : IsInternal (fun i : I => i) := ⟨iid I,funext fun _ => (iid_apply _).symm⟩

theorem IsPredicate.pull {J : Obj} {p : I → Prop} (h : IsPredicate p)
    {f : J → I} (hf : IsInternal f) :
    IsPredicate (fun j => p (f j)) :=
  (predicate_iff _).mpr (((predicate_iff _).mp h).comp hf)

theorem IsPredicate.petit {p : I → Prop} (h : IsPredicate p) : Petit p := by
  refine ⟨h.legal,?_⟩
  obtain ⟨q,h⟩ := h
  apply OnKernel.split q
  · apply OnKernel.all
    intro i j
    rw [h, h, eq_true (ival_mem i), eq_true (ival_mem j)]
  · apply OnKernel.all
    intro i j
    rw [h, h, eq_false (mem_other.mp (ival_mem i)), eq_false (mem_other.mp (ival_mem j))]

theorem Petit.predicate {p : I → Prop} (h : Petit p) : IsPredicate p := by
  obtain ⟨_,r,q,l,rfl⟩ := h.factor
  exact l.predicate.pull (isInternal_arr r)

theorem Boxed.isInternal_ibox {D : I → Obj} {x : ∀ i, D i}
    (h : Boxed x) : IsInternal (fun i => ibox (x i)) := h
end OAI.NumberTheory.RankCircuits.NSA
end
end

-- OAI.NumberTheory.RankCircuits.Rich.Tactic.Primitives
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

namespace RichMeta
universe u v w

open GermKit
open Transfer.Prog

variable {I : Obj}
variable {α : Type u} {β : Type v} {γ : Type w}

theorem internal_map (f : α → β) {x : I → Hy α} (h : IsInternal x) :
    IsInternal (fun i => Lift.map f (x i)) := by
  obtain ⟨x,rfl⟩ := h
  refine ⟨arrLift (fun a _ => f a) x x,funext fun i => ?_⟩
  rw [arrLift_apply]
  obtain ⟨j,A,h⟩ := exists_rep_hy (x i)
  exact (Lift.rep_map f h).unique (Lift.rep_map₂ (fun a _ => f a) h h)

theorem internal_map₂ (f : α → β → γ) {x : I → Hy α} {y : I → Hy β}
    (hx : IsInternal x) (hy : IsInternal y) :
    IsInternal (fun i => Lift.map₂ f (x i) (y i)) := by
  obtain ⟨x,rfl⟩ := hx
  obtain ⟨y,rfl⟩ := hy
  exact ⟨arrLift f x y,funext fun i => (arrLift_apply f x y i).symm⟩

theorem internal_push (Γ : Type u) (A : Γ → Type v)
    {D : I → Obj} {e : I → Env Γ} {x : ∀ i, D i}
    (he : IsInternal e) (hx : Boxed x) :
    IsInternal (fun i => push Γ A (D i) (e i) (x i)) := by
  rw [push_impl]
  simpa only [pushImpl, Lift.map₂, germEquiv_ibox] using internal_map₂ (pushDyn A) he hx

theorem internal_assumeProof (Γ : Type u) (P : Γ → Prop)
    {p : I → Prop} {e : I → Env Γ} {x : ∀ i, p i} (he : IsInternal e) :
    IsInternal (fun i => assumeProof Γ P (p i) (e i) (x i)) := by
  rw [assumeProof_impl]
  exact internal_map (assertDyn P) he

theorem internal_readType (Γ : Type u) (F : Γ → Type v)
    {e : I → Env Γ} (he : IsInternal e) :
    IsInternal (fun i => readType Γ F (e i)) := by
  rw [readType_impl]
  exact internal_map (fun γ => Option.elim γ PEmpty F) he

theorem predicate_truth {x : I → Hy Prop} (hx : IsInternal x) :
    IsPredicate (fun i => Truth (x i)) := by
  obtain ⟨x,rfl⟩ := hx
  exact ⟨x,fun _ => .rfl⟩

theorem predicate_readProp (Γ : Type u) (F : Γ → Prop)
    {e : I → Env Γ} (he : IsInternal e) :
    IsPredicate (fun i => readProp Γ F (e i)) := by
  rw [readProp_impl]
  simp only [readPropImpl,Lift.liftPred_eq]
  exact predicate_truth (internal_map _ he)

theorem boxed_read (Γ : Type u) (A : Γ → Type v) (f : ∀ g, A g)
    {e : I → Env Γ} {D : I → Obj} {h : ∀ i, Fits Γ A f (e i) (D i)}
    (he : IsInternal e) :
    Boxed (fun i => read Γ A f (e i) (D i) (h i)) := by
  let g (o : Option Γ) : GermKit.D := o.elim ⟨PUnit,PUnit.unit⟩ (fun x => ⟨_,f x⟩)
  unfold Boxed
  convert internal_map g he using 1
  ext i
  apply (germEquiv _).injective
  rw [germEquiv_ibox, read_impl]
  unfold Transfer.Prog.readImpl
  dsimp only
  refine (payload_fromPayload (D i) (result f (e i)) (h i)).trans ?_
  rw [
    Lift.map, Equiv.apply_symm_apply]
  rfl
end RichMeta
end OAI.NumberTheory.RankCircuits.NSA
end
end

-- OAI.NumberTheory.RankCircuits.Rich.Tactic.Families
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u
variable {I : Obj.{3}}
variable {α : I → Type u} {S : Space} [∀ i, Law (α i) S] {U : RSpace} [∀ i, RLaw (α i) U]
variable {p : ∀ i, α i → Prop}

theorem Richly.subtype {x : ∀ i, α i} (hx : Richly x) (h : ∀ i, p i (x i)) :
    Richly (fun i => (⟨x i,h i⟩ : Subtype (p i))) := ⟨hx.legal,hx.live⟩

theorem Richly.subtype_val {x : ∀ i, Subtype (p i)} (hx : Richly x) :
    Richly (fun i => (x i).val) := ⟨hx.legal,hx.live⟩

theorem Richly.of_subtype_val {x : ∀ i, Subtype (p i)}
    (h : Richly (fun i => (x i).val)) :
    Richly x := ⟨h.legal,h.live⟩
end OAI.NumberTheory.RankCircuits.NSA
end
end

-- OAI.NumberTheory.EllipticRank.Oracle.Ops
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Growth

variable {G : Scale}

namespace Oracle
variable {S : Site}

variable {r s : Read} {m n : Menu} {x y : G.R}


open Filter Transfer ShelfModel Lift

theorem gap_of_base {a b c : Hy ℝ} (h : Much b 1 c) (u : Grow b a 1) :
    Much a 1 c := fun k => h (Grow.change k u)

theorem gap_combine {a b c : Hy ℝ} (h : Much a 1 c) (k : Much b 1 c) :
    Much (a+b) 1 c ∧ Much (a*b) 1 c := by
  have aux {d : Hy ℝ} (l : Much d 1 c) (u : Grow d a 1) (v : Grow d b 1) :
      Much (a+b) 1 c ∧ Much (a*b) 1 c :=
    ⟨gap_of_base l (Grow.add u v), gap_of_base l (by simpa only [mul_one] using Grow.mul u v)⟩
  rcases le_total |a| |b| with e|e
  · exact aux k (Grow.base_of_le e) (Grow.base_of_le le_rfl)
  · exact aux h (Grow.base_of_le le_rfl) (Grow.base_of_le e)

theorem Guarded.add {a b : Hy ℝ} (h : Guarded a) (k : Guarded b) :
    Guarded (a+b) := by
  refine ⟨(gap_combine h.1 k.1).1, gap_of_base (gap_combine h.2 k.2).1 (Grow.base_of_le ?_)⟩
  rw [abs_of_nonneg (le_max_right _ _),abs_of_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _))]
  exact max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
    (add_nonneg (le_max_right _ _) (le_max_right _ _))

theorem Guarded.mul {a b : Hy ℝ} (h : Guarded a) (k : Guarded b) (p : 0 ≤ a) :
    Guarded (a*b) := by
  refine ⟨(gap_combine h.1 k.1).2, gap_of_base (gap_combine h.2 k.2).2 (Grow.base_of_le ?_)⟩
  rw [max_eq_left p,abs_of_nonneg (le_max_right _ _),
    abs_of_nonneg (mul_nonneg p (le_max_right _ _))]
  exact max_le (mul_le_mul_of_nonneg_left (le_max_left _ _) p)
    (mul_nonneg p (le_max_right _ _))

theorem binary_internal {A : Obj.{u}} {B : Obj.{v}} {C : Obj.{w}}
    {X : Type u} {Y : Type v} {Z : Type w}
    (a : ∀ j, Rep j A (fun _ => X)) (b : ∀ j, Rep j B (fun _ => Y))
    (c : ∀ j, Rep j C (fun _ => Z)) (f : A → B → C) (F : X → Y → Z)
    (p : ∀ {j : Stage} {x : A} {y : B} {L : Sample → X} {N : Sample → Y},
      Rep j x L → Rep j y N → Rep j (f x y) (fun i => F (L i) (N i)))
    {I : Obj} (r : Arr I A) (s : Arr I B) :
    IsInternal (fun i => f (r i) (s i)) := by
  have d := fixed_internal (fun j => rep_prod (a j) (b j)) c
    (fun z => f (ifst z) (isnd z)) (fun z => F z.1 z.2)
    (fun h => p (rep_ifst (a _) (b _) h) (rep_isnd (a _) (b _) h))
  simpa only [ifst_ipair,isnd_ipair] using d.comp (pair_internal r s)

theorem menu_truth {j : Stage} {M : Sample → Reader → Prop} {R : Sample → Reader}
    (hm : Rep j m M) (hr : Rep j r R) : Tr j (r ∈ m) (fun i => M i (R i)) :=
  rep_truth (rep_ieval (rep_read _) (rep_std _ Prop) hm hr)
theorem Safe.add (hr : Safe S G r) (hs : Safe S G s) : Safe S G (r+s) where
  guard l ω hw := by rw [Observer.eval_add]; exact (hr.guard l ω hw).add (hs.guard l ω hw)
  const h w := by rw [Observer.eval_add,hr.const h w,hs.const h w,Arr.add_apply]

theorem Safe.smul (hr : Safe S G r) {a : (fixed Real)} (nn : 0 ≤ a) (ha : Low G → Guarded a) :
    Safe S G (a • r) where
  guard l ω hw := by rw [Observer.eval_smul]; exact (ha l).mul (hr.guard l ω hw) nn
  const h w := by rw [Observer.eval_smul,hr.const h w,Arr.smul_apply]


def plusFn (M : Reader → Prop) (N : Reader → Prop) (r : Reader) := ∃ a b, M a ∧ N b ∧ a+b = r

def plus (m : Menu) (n : Menu) : Menu :=
  itransport _ _ menu_type.symm (Lift.map₂ plusFn (asMenu m) (asMenu n))

theorem plus_rep {j : Stage} {m : Menu} {n : Menu} {M : Sample → Reader → Prop}
    {N : Sample → Reader → Prop} (hm : Rep j m M) (hn : Rep j n N) :
    Rep j (plus m n) (fun i => plusFn (M i) (N i)) :=
  rep_itransport (rep_std _ (Reader → Prop)) (rep_menu j) menu_type.symm (fun _ => rfl)
    (rep_map₂ plusFn (repr_menu hm) (repr_menu hn))

theorem plus_internal {I : Obj} (c : Arr I (Menu)) (d : Arr I Menu) :
    IsInternal (fun i => plus (c i) (d i)) :=
  binary_internal rep_menu rep_menu rep_menu plus plusFn (fun h g => plus_rep h g) c d

theorem mem_plus : r ∈ plus m n ↔ ∃ a b, a ∈ m ∧ b ∈ n ∧ a+b = r := by
  obtain ⟨u,M,hm⟩ := (rep_menu .first).exists_rep m
  obtain ⟨v,N,hn⟩ := (rep_menu u.stage).exists_rep n
  obtain ⟨w,R,hr⟩ := (rep_read v.stage).exists_rep r
  have hm := (hm.reidx v).reidx w
  have hn := hn.reidx w
  refine (menu_truth (plus_rep hm hn) hr).trans (Iff.symm ?_)
  unfold plusFn
  refine tr_ex Read _ _ _ (rep_read _) ?_
  intro a z A ha
  refine tr_ex Read _ _ _ (rep_read _) ?_
  intro b y B hb
  have ha := ha.reidx y
  have d : Rep y.stage (a+b) (fun i => A (y i) + B i) :=
    rep_arrLift (rep_std _ World) (fun x y : ℝ => x+y) ha hb
  exact tr_and _ _ _ _ (menu_truth ((hm.reidx z).reidx y) ha)
    (tr_and _ _ _ _ (menu_truth ((hn.reidx z).reidx y) hb)
      (d.eq_iff ((hr.reidx z).reidx y)))

theorem Offers.plus (om : Offers S m x) (on : Offers S n y) :
    Offers S (plus m n) (x+y) where
  safe _ h :=
    let ⟨a,b,ha,hb,e⟩ := mem_plus.mp h
    e ▸ (om.safe a ha).add (on.safe b hb)
  le _ h := by
    obtain ⟨a,b,ha,hb,rfl⟩ := mem_plus.mp h
    rw [Observer.eval_add]
    exact (om.le a ha).add (on.le b hb)
  attain := by
    obtain ⟨a,ha,ea⟩ := om.attain
    obtain ⟨b,hb,eb⟩ := on.attain
    exact ⟨a+b, mem_plus.mpr ⟨_,_,ha,hb,rfl⟩, by rw [Observer.eval_add]; exact ea.add eb⟩


def timesFn (M : ℝ) (N : Reader → Prop) (r : Reader) := ∃ b, N b ∧ M • b = r

def times (a : Hy ℝ) (n : Menu) : Menu :=
  itransport _ _ menu_type.symm (Lift.map₂ timesFn a (asMenu n))

theorem times_rep {j : Stage} {a : Hy ℝ} {n : Menu} {M : Sample → ℝ}
    {N : Sample → Reader → Prop} (hm : Rep j a M) (hn : Rep j n N) :
    Rep j (times a n) (fun i => timesFn (M i) (N i)) :=
  rep_itransport (rep_std _ (Reader → Prop)) (rep_menu j) menu_type.symm (fun _ => rfl)
    (rep_map₂ timesFn hm (repr_menu hn))

theorem times_internal {I : Obj} (c : Arr I (fixed ℝ)) (d : Arr I Menu) :
    IsInternal (fun i => times (c i) (d i)) :=
  binary_internal (fun j => rep_std j ℝ) rep_menu rep_menu times timesFn (fun h g => times_rep h g) c d

theorem mem_times {a : (fixed Real)} : r ∈ times a m ↔ ∃ s ∈ m, a • s = r := by
  obtain ⟨u,M,hm⟩ := (rep_std .first ℝ).exists_rep a
  obtain ⟨v,N,hn⟩ := (rep_menu u.stage).exists_rep m
  obtain ⟨w,R,hr⟩ := (rep_read v.stage).exists_rep r
  have hm := (hm.reidx v).reidx w
  have hn := hn.reidx w
  refine (menu_truth (times_rep hm hn) hr).trans (Iff.symm ?_)
  unfold timesFn
  refine tr_ex Read _ _ _ (rep_read _) ?_
  intro b z B hb
  have d : Rep z.stage (a • b) (fun i => M (v (w (z i))) • B i) :=
    rep_arrLift (rep_std _ World) (fun x y : ℝ => x*y)
      (rep_iconst (rep_std _ World) (rep_std _ ℝ) (hm.reidx z)) hb
  exact tr_and _ _ _ _ (menu_truth (hn.reidx z) hb) (d.eq_iff (hr.reidx z))

theorem Offers.times (om : Offers S m x) {a : (fixed Real)} (ha : 0 ≤ a)
    (e : AlmostEq G.v a y.val) :
    Offers S (times a m) (y*x) where
  safe _ h :=
    let ⟨s,hs,es⟩ := mem_times.mp h
    es ▸ (om.safe s hs).smul ha (fun l => l.guarded (e.bounded y.mod))
  le _ h := by
    obtain ⟨s,hs,rfl⟩ := mem_times.mp h
    rw [Observer.eval_smul]
    exact ((om.le s hs).mul_left_nonneg ha (e.bounded y.mod)).trans (e.mul_right x.mod).le
  attain := by
    obtain ⟨s,hs,es⟩ := om.attain
    refine ⟨a • s, mem_times.mpr ⟨_,hs,rfl⟩, ?_⟩
    rw [Observer.eval_smul]
    exact e.mul es (e.bounded y.mod) (es.bounded x.mod)


def eitherFn (M : Reader → Prop) (N : Reader → Prop) (r : Reader) := M r ∨ N r

def either (m : Menu) (n : Menu) : Menu :=
  itransport _ _ menu_type.symm (Lift.map₂ eitherFn (asMenu m) (asMenu n))

theorem either_rep {j : Stage} {m : Menu} {n : Menu} {M : Sample → Reader → Prop}
    {N : Sample → Reader → Prop} (hm : Rep j m M) (hn : Rep j n N) :
    Rep j (either m n) (fun i => eitherFn (M i) (N i)) :=
  rep_itransport (rep_std _ (Reader → Prop)) (rep_menu j) menu_type.symm (fun _ => rfl)
    (rep_map₂ eitherFn (repr_menu hm) (repr_menu hn))

theorem either_internal {I : Obj} (c : Arr I (Menu)) (d : Arr I Menu) :
    IsInternal (fun i => either (c i) (d i)) :=
  binary_internal rep_menu rep_menu rep_menu either eitherFn (fun h g => either_rep h g) c d

theorem mem_either : r ∈ either m n ↔ r ∈ m ∨ r ∈ n := by
  obtain ⟨u,M,hm⟩ := (rep_menu .first).exists_rep m
  obtain ⟨v,N,hn⟩ := (rep_menu u.stage).exists_rep n
  obtain ⟨w,R,hr⟩ := (rep_read v.stage).exists_rep r
  have hm := (hm.reidx v).reidx w
  have hn := hn.reidx w
  refine (menu_truth (either_rep hm hn) hr).trans (Iff.symm ?_)
  unfold eitherFn
  exact tr_or _ _ _ _ (menu_truth hm hr) (menu_truth hn hr)

theorem Offers.either (om : Offers S m x) (on : Offers S n y) :
    Offers S (either m n) (max x y) where
  safe r h := (mem_either.mp h).elim (om.safe r) (on.safe r)
  le r h := by
    rw [Scale.R.val_max]
    rcases mem_either.mp h with h|h
    · exact (om.le r h).trans (.of_le (le_max_left ..))
    · exact (on.le r h).trans (.of_le (le_max_right ..))
  attain := by
    rcases le_total x y with h|h
    · rw [max_eq_right h]
      obtain ⟨r,hr,e⟩ := on.attain
      exact ⟨r, mem_either.mpr (.inr hr), e⟩
    · rw [max_eq_left h]
      obtain ⟨r,hr,e⟩ := om.attain
      exact ⟨r, mem_either.mpr (.inl hr), e⟩

end Oracle

namespace Reward
open Oracle

variable {I : Obj} {f g : I → G.R}

theorem add (hf : Reward f) (hg : Reward g) : Reward (fun i => f i + g i) :=
  let ⟨S,m,om⟩ := hf
  let ⟨T,n,on⟩ := hg
  of_menus (S.inter T) (fun i => plus (m i) (n i))
    (fun i => ((om i).left T).plus ((on i).right S))
    (plus_internal m n)

theorem sub (hf : Reward f) (hg : Global g) : Reward (fun i => f i - g i) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg.reward

theorem mul_left (hf : Reward f) (hg : Global g) (nn : ∀ i, 0 ≤ g i) :
    Reward (fun i => g i * f i) :=
  let ⟨S,m,om⟩ := hf
  let ⟨r,hr,e⟩ := hg.lift_nonneg nn
  of_menus S (fun i => times (r i) (m i))
    (fun i => (om i).times (hr i) (e i))
    (times_internal r m)

theorem mul_right (hf : Reward f) (hg : Global g) (nn : ∀ i, 0 ≤ g i) :
    Reward (fun i => f i * g i) :=
  (hf.mul_left hg nn).congr fun _ => mul_comm ..

theorem const_mul (hf : Reward f) {x : G.R} (hx : 0 ≤ x) :
    Reward (fun i => x * f i) :=
  hf.mul_left (.const _) fun _ => hx

theorem mul_const (hf : Reward f) {x : G.R} (hx : 0 ≤ x) :
    Reward (fun i => f i * x) :=
  hf.mul_right (.const _) fun _ => hx

theorem max (hf : Reward f) (hg : Reward g) : Reward (fun i => max (f i) (g i)) :=
  let ⟨S,m,om⟩ := hf
  let ⟨T,n,on⟩ := hg
  of_menus (S.inter T) (fun i => either (m i) (n i))
    (fun i => ((om i).left T).either ((on i).right S))
    (either_internal m n)

end Reward

open Oracle
variable {H : Scale} {I : Obj} {f : I → H.R} {g : I → G.R}

theorem Global.coarsen (hf : Global f) (le : G ≤ H)
    (h : ∀ i, AlmostEq G.v (f i).val (g i).val) :
    Global g :=
  let ⟨r,hr⟩ := hf
  ⟨r,fun i => (AlmostEq.trans (fun k => hr i (Grow.change k le)) (h i))⟩

theorem Reward.coarsen (hf : Reward f) (le : G ≤ H)
    (h : ∀ i, AlmostEq G.v (f i).val (g i).val) :
    Reward g := by
  by_cases l : Low H
  swap
  · exact ((hf.global_of_high l).coarsen le h).reward
  have l' : Low G := gap_of_base l le
  obtain ⟨S,m,o⟩ := hf
  refine ⟨S,m,fun i => ⟨fun r hr => ?_,fun r hr => ?_,?_⟩⟩
  · exact ⟨fun _ => ((o i).safe r hr).guard l, fun n => (n l').elim⟩
  · exact AlmostLE.trans (fun k => (o i).le r hr (Grow.change k le)) (h i).le
  · obtain ⟨r,hr,e⟩ := (o i).attain
    exact ⟨r,hr,AlmostEq.trans (fun k => e (Grow.change k le)) (h i)⟩

end OAI.NumberTheory.RankCircuits.NSA
end
end

-- OAI.NumberTheory.RankCircuits.Rich.Tactic.Arithmetic
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

variable {G : Scale} {I J : Obj} {f g : I → G.R}

theorem Penalty.pull (h : Penalty f) (u : J → I)
    (hu : IsInternal u := by assumption) :
    Penalty (fun j => f (u j)) :=
  Reward.pull h u hu

theorem TwoWay.pull (h : TwoWay f) (u : J → I)
    (hu : IsInternal u := by assumption) :
    TwoWay (fun j => f (u j)) :=
  ⟨h.1.pull u hu,h.2.pull u hu⟩

theorem Penalty.legal (h : Penalty f) : Legal f := by
  let m := fun i => -f i
  have : Legal m := Reward.legal h
  have : Legal (fun i => - m i) := legal_fun fun _ _ e => Scale.legal_neg.map (this.map e)
  simpa only [m,neg_neg] using this

theorem TwoWay.legal (h : TwoWay f) : Legal f :=
  h.1.legal

theorem Penalty.congr (h : Penalty f) (e : ∀ i, f i = g i) : Penalty g :=
  funext e ▸ h

theorem TwoWay.congr (h : TwoWay f) (e : ∀ i, f i = g i) : TwoWay g :=
  funext e ▸ h

theorem TwoWay.reward (h : TwoWay f) : Reward f := h.1

theorem TwoWay.penalty (h : TwoWay f) : Penalty f := h.2

theorem Global.penalty (h : Global f) : Penalty f := h.neg.reward

theorem Global.twoWay (h : Global f) : TwoWay f := ⟨h.reward,h.penalty⟩

theorem TwoWay.mk (h : Reward f) (k : Penalty f) : TwoWay f := ⟨h,k⟩

theorem Petit.global (h : Petit f) : Global f := by
  obtain ⟨_,r,x,l,rfl⟩ := h.factor
  exact l.global.pull r (isInternal_arr r)

theorem TwoWay.const (x : G.R) : TwoWay (fun _ : I => x) :=
  (Global.const _).twoWay

theorem Reward.penalty_neg (h : Reward f) : Penalty (fun i => -f i) := by
  simpa only [Penalty,neg_neg]

theorem Penalty.reward_neg (h : Penalty f) : Reward (fun i => -f i) := h

theorem TwoWay.neg (h : TwoWay f) : TwoWay (fun i => -f i) :=
  ⟨h.2.reward_neg,h.1.penalty_neg⟩

theorem Penalty.add (h : Penalty f) (k : Penalty g) : Penalty (fun i => f i + g i) := by
  simp only [Penalty,neg_add]
  exact Reward.add h k

theorem TwoWay.add (h : TwoWay f) (k : TwoWay g) : TwoWay (fun i => f i + g i) :=
  ⟨h.1.add k.1,h.2.add k.2⟩

theorem Reward.sub_penalty (h : Reward f) (k : Penalty g) :
    Reward (fun i => f i - g i) := by
  simpa only [sub_eq_add_neg] using h.add k.reward_neg

theorem Penalty.sub_reward (h : Penalty f) (k : Reward g) :
    Penalty (fun i => f i - g i) := by
  simpa only [sub_eq_add_neg] using h.add k.penalty_neg

theorem TwoWay.sub (h : TwoWay f) (k : TwoWay g) : TwoWay (fun i => f i - g i) :=
  ⟨h.1.sub_penalty k.2,h.2.sub_reward k.1⟩

theorem Penalty.min (h : Penalty f) (k : Penalty g) :
    Penalty (fun i => min (f i) (g i)) := by
  simpa only [Penalty, neg_inf] using Reward.max h k

theorem TwoWay.reward_abs (h : TwoWay f) : Reward (fun i => |f i|) :=
  h.1.max h.2.reward_neg

theorem Penalty.mul_left (h : Penalty f) (k : Global g) (nn : ∀ i, 0 ≤ g i) :
    Penalty (fun i => g i * f i) := by
  simpa only [Penalty,mul_neg] using h.reward_neg.mul_left k nn

theorem Penalty.mul_right (h : Penalty f) (k : Global g) (nn : ∀ i, 0 ≤ g i) :
    Penalty (fun i => f i * g i) :=
  (h.mul_left k nn).congr fun _ => mul_comm ..

theorem TwoWay.mul_left (h : TwoWay f) (k : Global g) : TwoWay (fun i => g i * f i) := by
  let a i := max (g i) 0
  have ha : Global a := k.max (.const _)
  have n : ∀ i, 0 ≤ a i := fun _ => le_max_right ..
  have m : ∀ i, 0 ≤ a i - g i := fun _ => sub_nonneg.mpr (le_max_left ..)
  have b : TwoWay (fun i => a i * f i) :=
    ⟨h.1.mul_left ha n,h.2.mul_left ha n⟩
  have c : TwoWay (fun i => (a i - g i)* f i) :=
    ⟨h.1.mul_left (ha.sub k) m,h.2.mul_left (ha.sub k) m⟩
  exact (b.sub c).congr fun i => by rw [← sub_mul, sub_sub_cancel]

theorem TwoWay.mul_right (h : TwoWay f) (k : Global g) : TwoWay (fun i => f i * g i) :=
  (h.mul_left k).congr fun _ => mul_comm ..

namespace RichRules

theorem mul_reward_left (n : ∀ i, 0 ≤ g i) (k : Global g)
    (h : Reward f) : Reward (fun i => g i * f i) :=
  h.mul_left k n

theorem mul_reward_right (n : ∀ i, 0 ≤ g i) (k : Global g)
    (h : Reward f) : Reward (fun i => f i * g i) :=
  h.mul_right k n

theorem div_reward (n : ∀ i, 0 ≤ g i)
    (k : Global (fun i => (g i)⁻¹))
    (h : Reward f) : Reward (fun i => f i / g i) := by
  simpa only [div_eq_mul_inv] using h.mul_right k (fun i => inv_nonneg.mpr (n i))

theorem mul_penalty_left (n : ∀ i, 0 ≤ g i) (k : Global g)
    (h : Penalty f) : Penalty (fun i => g i * f i) :=
  h.mul_left k n

theorem mul_penalty_right (n : ∀ i, 0 ≤ g i) (k : Global g)
    (h : Penalty f) : Penalty (fun i => f i * g i) :=
  h.mul_right k n

theorem div_penalty (n : ∀ i, 0 ≤ g i)
    (k : Global (fun i => (g i)⁻¹))
    (h : Penalty f) : Penalty (fun i => f i / g i) := by
  simpa only [div_eq_mul_inv] using h.mul_right k (fun i => inv_nonneg.mpr (n i))

theorem mul_twoway_left (k : Global g)
    (h : TwoWay f) : TwoWay (fun i => g i * f i) :=
  h.mul_left k

theorem mul_twoway_right (k : Global g)
    (h : TwoWay f) : TwoWay (fun i => f i * g i) :=
  h.mul_right k

theorem div_twoway (k : Global (fun i => (g i)⁻¹))
    (h : TwoWay f) : TwoWay (fun i => f i / g i) := by
  simpa only [div_eq_mul_inv] using h.mul_right k

theorem mul_reward_left_nonpos (n : ∀ i, g i ≤ 0) (k : Global g)
    (h : Penalty f) : Reward (fun i => g i * f i) := by
  simpa only [neg_mul_neg] using h.reward_neg.mul_left k.neg (fun i => neg_nonneg.mpr (n i))

theorem mul_reward_right_nonpos (n : ∀ i, g i ≤ 0) (k : Global g)
    (h : Penalty f) : Reward (fun i => f i * g i) := by
  simpa only [neg_mul_neg] using h.reward_neg.mul_right k.neg (fun i => neg_nonneg.mpr (n i))

theorem mul_penalty_left_nonpos (n : ∀ i, g i ≤ 0) (k : Global g)
    (h : Reward f) : Penalty (fun i => g i * f i) := by
  simpa only [neg_mul_neg] using h.penalty_neg.mul_left k.neg (fun i => neg_nonneg.mpr (n i))

theorem mul_penalty_right_nonpos (n : ∀ i, g i ≤ 0) (k : Global g)
    (h : Reward f) : Penalty (fun i => f i * g i) := by
  simpa only [neg_mul_neg] using h.penalty_neg.mul_right k.neg (fun i => neg_nonneg.mpr (n i))

theorem div_reward_nonpos (n : ∀ i, g i ≤ 0)
    (k : Global (fun i => (g i)⁻¹))
    (h : Penalty f) : Reward (fun i => f i / g i) := by
  simp only [div_eq_mul_inv]
  exact mul_reward_right_nonpos (fun i => inv_nonpos.mpr (n i)) k h

theorem div_penalty_nonpos (n : ∀ i, g i ≤ 0)
    (k : Global (fun i => (g i)⁻¹))
    (h : Reward f) : Penalty (fun i => f i / g i) := by
  simp only [div_eq_mul_inv]
  exact mul_penalty_right_nonpos (fun i => inv_nonpos.mpr (n i)) k h
end RichRules
end OAI.NumberTheory.RankCircuits.NSA
end
end

-- OAI.NumberTheory.RankCircuits.Rich.Tactic.Signs
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

namespace RichRules

variable {G : Scale} {a b : G.R}

theorem sub_nn (h : a ≤ b) : 0 ≤ b - a := sub_nonneg.mpr h
theorem neg_np (h : 0 ≤ a) : -a ≤ 0 := neg_nonpos.mpr h
theorem neg_nn (h : a ≤ 0) : 0 ≤ -a := neg_nonneg.mpr h
theorem inv_nn (h : 0 ≤ a) : 0 ≤ a⁻¹ := inv_nonneg.mpr h
theorem inv_p (h : 0 < a) : 0 < a⁻¹ := inv_pos.mpr h

theorem neg_p (h : a < 0) : 0 < -a := neg_pos.mpr h
theorem neg_n (h : 0 < a) : -a < 0 := neg_neg_of_pos h
end RichRules
end OAI.NumberTheory.RankCircuits.NSA
end
end

-- OAI.NumberTheory.RankCircuits.Rich.Tactic.Convex
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

variable {G : Scale} {I J : Obj} {f : I → G.R}

theorem Reward.of_max_pair (h : I → J → G.R)
    (ub : ∀ i j, h i j ≤ f i)
    (eq : ∀ i, ∃ j, h i j = f i)
    (reward : Reward (fun z : (ProdObj I J) => h (ifst z) (isnd z)) := by assumption) :
    Reward f := by
  refine reward.of_max (fun i z => ifst z = i) (by rintro _ _ rfl; exact ub ..) ?_
    (internal_equality (first_internal.comp second_internal) first_internal)
  intro i
  obtain ⟨j,e⟩ := eq i
  exact ⟨ipair i j,by simp,by simpa⟩

theorem Reward.bdd_above (hf : Reward f) : ∃ b, ∀ i, f i ≤ b := by
  cases isEmpty_or_nonempty I
  · exact ⟨0,isEmptyElim⟩
  obtain ⟨i,h⟩ := hf.exists_max
  exact ⟨_,h⟩

theorem Reward.of_tangent (hf : Reward f)
    (g s : G.R → G.R)
    (a b : G.R) (ab : a ≤ b) (bound : ∀ i, f i ∈ Set.Icc a b)
    (nn : ∀ x ∈ Set.Icc a b, 0 ≤ s x)
    (tan : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, g x + s x * (y - x) ≤ g y)
    (lg : Legal (fun j => g (Scale.probeMesh a b j)) := by assumption)
    (ls : Legal (fun j => s (Scale.probeMesh a b j)) := by assumption) :
    Reward (fun i => g (f i)) := by
  let t := Scale.probeMesh a b
  have ht j : t j ∈ Set.Icc a b := Scale.probeMesh_bounds ab j
  have tg : Global t := ((Scale.legal_probeMesh.app (legal_auto a)).app (legal_auto b)).global
  have gg : Global (fun j => g (t j)) := lg.global
  have sg : Global (fun j => s (t j)) := ls.global
  have sn j := nn (t j) (ht j)
  refine of_max_pair (fun i j => g (t j) + s (t j) * (f i - t j))
    (fun i j => tan _ (ht j) _ (bound i)) ?_ ?_
  intro i
  obtain ⟨j,hj⟩ := Scale.probeMesh_surject (bound i).1 (bound i).2
  exact ⟨j,by simp [t,hj]⟩
  exact (gg.pull isnd second_internal).reward.add
    (((hf.pull ifst first_internal).sub (tg.pull isnd second_internal)).mul_left
      (sg.pull isnd second_internal) (fun z => sn (isnd z)))

private theorem pow_tangent {x y : G.R} (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    x ^ (n+1) + (n+1 : G.R) * x^n * (y-x) ≤ y ^ (n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    calc
      _ ≤ (x ^ (n+1) + (n+1 : G.R) * x^n * (y-x)) * y := by
        have p : 0 ≤ (n+1 : G.R) * x^n * (y-x)^2 := mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hx n)) (sq_nonneg _)
        apply sub_nonneg.mp
        convert p using 1
        ring
      _ ≤ y ^ (n+1+1) := by
        rw [pow_succ y (n+1)]
        exact mul_le_mul_of_nonneg_right ih hy

theorem Reward.pow (nn : ∀ i, 0 ≤ f i) (hf : Reward f) (n : ℕ) :
    Reward (fun i => f i ^ n) := by
  cases n with
  | zero => simp only [pow_zero]; exact (Global.const _).reward
  | succ n =>
    obtain ⟨b,h⟩ := hf.bdd_above
    exact hf.of_tangent (fun x => x ^ (n+1)) (fun x => (n+1 : G.R) * x ^ n)
      0 (b ⊔ 0) (le_max_right ..) (fun i => ⟨nn i,le_max_of_le_left (h i)⟩)
      (fun _ hx => mul_nonneg (by positivity) (pow_nonneg hx.1 n))
      (fun _ hx _ hy => pow_tangent hx.1 hy.1 n)
      (legal_fun fun _ _ z => (Scale.legal_pow _).map
        ((((Scale.legal_probeMesh.app (legal_auto _)).app (legal_auto _))).map z))
      (legal_fun fun W _ z => (Scale.legal_mul.map (legal_auto _ W)).app
        ((Scale.legal_pow _).map (((Scale.legal_probeMesh.app (legal_auto _)).app (legal_auto _)).map z)))

theorem TwoWay.reward_pow {n : ℕ} (hn : Even n) (hf : TwoWay f) :
    Reward (fun i => f i ^ n) :=
  (hf.reward_abs.pow (fun _ => abs_nonneg _) n).congr fun _ => hn.pow_abs _
end OAI.NumberTheory.RankCircuits.NSA
end
end

section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
universe u
open Filter ShelfModel Transfer

theorem sub_val_internal {I : Obj.{u}} {q : IPred I} :
    IsInternal (fun z : ISub q => ival z) := by
  obtain ⟨j,X,h⟩ := exists_rep_hy I
  obtain ⟨r,Q,t⟩ := (rep_arr h (rep_std _ Prop)).exists_rep q
  have a := h.reidx r
  have b := rep_isubtype a t
  obtain ⟨g,e⟩ := (rep_arr b a).exists_represented (fun _ z => z.val)
  refine ⟨g,funext fun i => ?_⟩
  obtain ⟨v,Y,k⟩ := b.exists_rep i
  exact (rep_ival (a.reidx v) (t.reidx v) k).unique
    (rep_ieval (b.reidx v) (a.reidx v) (e.reidx v) k)

end OAI.NumberTheory.RankCircuits.NSA
end
end

-- OAI.NumberTheory.EllipticRank.Oracle.Blend
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Growth Filter ShelfModel Transfer Transfer.Prog Lift

namespace Oracle

open HMeasure hiding eval

variable {S : Site} {full : Prop} (ω : Observer full)
variable {G : Scale} {I : Obj} (μ : HMeasure I) (r : (Arr I Read))


def blendStd {A : Type u} (m : FMeasure A) (t : A → Reader) : Reader :=
  fun w => m.eval (fun i => t i w)

def blendTable (A : Obj.{u}) :
    Arr (HMeasure A) (Arr (Arr A Read) Read) :=
  Prog.read ((_ : PUnit.{1}) × (Type u))
    (fun ρ => FMeasure ρ.2 → (ρ.2 → Reader) → Reader)
    (fun _ => blendStd) (push _ _ (fixed (Type u)) empty A)
    (Arr (HMeasure A) (Arr (Arr A Read) Read)) (by
      obtain ⟨j,X,h⟩ := exists_rep_hy A
      exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) h)
        (rep_arr (rep_hMeasure h) (rep_arr (rep_arr h (rep_read _)) (rep_read _))))

theorem blend_table_rep {j : Stage} {A : Obj.{u}} {X : Sample → Type u} (h : Rep j A X) :
    Rep j (blendTable A) (fun i => @blendStd (X i)) :=
  Prog.rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) h)

def blend (μ : HMeasure I) (t : Arr I Read) : Read := blendTable I μ t

theorem blend_rep {j : Stage} {A : Sample → Type u} {U : Obj.{u}} (h : Rep j U A)
    {m : HMeasure U} {M : ∀ i, FMeasure (A i)} (hm : Rep j m M)
    {t : Arr U Read} {T : ∀ i, A i → Reader} (ht : Rep j t T) :
    Rep j (blend m t) (fun i => blendStd (M i) (T i)) :=
  rep_ieval (rep_arr h (rep_read _)) (rep_read _)
    (rep_ieval (rep_hMeasure h) (rep_arr (rep_arr h (rep_read _)) (rep_read _))
      (blend_table_rep h) hm) ht

@[simp] theorem blend_apply (w : Worlds) :
    blend μ r w = heval μ (fun i => r i w) := by
  obtain ⟨j,A,h⟩ := exists_rep_hy I
  obtain ⟨u,M,hm⟩ := (rep_hMeasure h).exists_rep μ
  obtain ⟨v,R,hr⟩ := (rep_arr (h.reidx u) (rep_read _)).exists_rep r
  obtain ⟨z,W,hw⟩ := (rep_std v.stage World).exists_rep w
  have h := ((h.reidx u).reidx v).reidx z
  have hm := (hm.reidx v).reidx z
  have hr := hr.reidx z
  exact (rep_ieval (rep_std _ World) (rep_std _ ℝ) (blend_rep h hm hr) hw).unique
    (rep_heval h hm _ (fun i a => R (z i) a (W i)) fun _ p _ e =>
      rep_ieval (rep_std _ World) (rep_std _ ℝ)
        (rep_ieval (h.reidx p) (rep_read _) (hr.reidx p) e) (hw.reidx p))

theorem apply_blend (σ : Hy Form) :
    applyForm σ (blend μ r) = heval μ (fun i => applyForm σ (r i)) := by
  obtain ⟨j,A,h⟩ := exists_rep_hy I
  obtain ⟨u,M,hm⟩ := (rep_hMeasure h).exists_rep μ
  obtain ⟨v,R,hr⟩ := (rep_arr (h.reidx u) (rep_read _)).exists_rep r
  obtain ⟨z,F,hf⟩ := (rep_std v.stage Form).exists_rep σ
  have h := ((h.reidx u).reidx v).reidx z
  have hm := (hm.reidx v).reidx z
  have hr := hr.reidx z
  apply ((apply_rep hf (blend_rep h hm hr)).eq_iff
    (rep_heval h hm _ (fun i a => F i (R (z i) a)) (fun _ p _ e =>
      apply_rep (hf.reidx p) (rep_ieval (h.reidx p) (rep_read _) (hr.reidx p) e)))).mpr
  refine Eventually.of_forall fun i => ?_
  have e : blendStd (M (v (z i))) (R (z i)) =
      ∑ a ∈ (M (v (z i))).supp, (M (v (z i))).weight a • R (z i) a := by
    funext w
    rw [blendStd, FMeasure.eval_eq, Finset.sum_apply]
    rfl
  rw [e, map_sum, FMeasure.eval_eq]
  exact Finset.sum_congr rfl fun _ _ => (F i).map_smul _ _

theorem observer_legal : Legal (fun i => ω.eval (r i)) :=
  legal_fun fun _ _ t => ω.legal_eval.map ((legal_ieval_const r).map t)

theorem reader_legal (w : Worlds) : Legal (fun i => r i w) :=
  legal_fun fun P _ t => (((legal_ieval.app (legal_auto Worlds)).app
    (legal_auto (fixed ℝ))).map ((legal_ieval_const r).map t)).app (legal_auto w P)

theorem form_legal (σ : Hy Form) : Legal (fun i => applyForm σ (r i)) := by
  refine legal_fun fun P x t => ?_
  have h : Plot (fun i => asReader (r (x i))) := by
    simp_rw [← asReaders_apply]
    exact (legal_ieval_const (asReaders r)).map t
  exact Lift.plot_map₂ (fun (a : Form) (r : Reader) => a r) (legal_auto σ P) h

theorem Guarded.between {x y z : Hy ℝ} (l : Guarded x) (u : Guarded y)
    (b : x ≤ z ∧ z ≤ y) : Guarded z := by
  have e : max z 0 ≤ max y 0 := max_le_max b.2 le_rfl
  refine ⟨?_,gap_of_base u.2 (Grow.base_of_le (by
    rw [abs_of_nonneg (le_max_right _ _),abs_of_nonneg (le_max_right _ _)]; exact e))⟩
  rcases le_total z 0 with hz|hz
  · exact gap_of_base l.1 (Grow.base_of_le (by
      rw [abs_of_nonpos hz,abs_of_nonpos (b.1.trans hz)]; exact neg_le_neg b.1))
  · exact gap_of_base u.1 (Grow.base_of_le (by
      rw [abs_of_nonneg hz,abs_of_nonneg (hz.trans b.2)]; exact b.2))

variable [SlimSupport μ]

@[simp] theorem Observer.eval_blend :
    ω.eval (blend μ r) = heval μ (fun i => ω.eval (r i)) := by
  have := SlimSupport.test (μ := μ)
  obtain ⟨s,rfl'⟩ : IsInternal (fun x : SupportObj μ => r (ival x)) := (isInternal_arr r).comp sub_val_internal
  obtain ⟨σ,e,h⟩ := ((ω.see (blend μ r)).and (ω.seeAll s)).exists
  rw [← rfl'] at h
  have e' : heval μ (fun i => ω.eval (r i)) = heval μ (fun i => applyForm σ (r i)) := by
    refine heval_congr _ (observer_legal ω r) (form_legal r σ) (fun i hi => ?_)
    simpa using h (isub i (HFinset.mem_pred.mpr hi))
  rw [e,e']
  exact apply_blend μ r σ

theorem safe_blend [G.ModMass μ] (h : ∀ i ∈ supp μ, Safe S G (r i)) :
    Safe S G (blend μ r) where
  guard l ω hw := by
    rw [Observer.eval_blend]
    rcases heval_bounds μ (f:=fun i => ω.eval (r i)) (observer_legal ω r) with b|⟨pos,i,hi,j,hj,b⟩
    · rw [b.2]; exact l.guarded G.mod_zero
    · have d := l.guarded (G.mod_mass μ)
      exact Guarded.between (d.mul ((h i hi).guard l ω hw) pos.le)
        (d.mul ((h j hj).guard l ω hw) pos.le) b
  const n w := by
    rw [Observer.eval_blend, blend_apply]
    exact heval_congr _ (observer_legal master r) (reader_legal r w) fun i hi => (h i hi).const n w


def mixStd {A : Type u} (m : FMeasure A) (t : A → Reader → Prop) : Reader → Prop :=
  fun s => ∃ r : A → Reader, (∀ i ∈ m.supp, t i (r i)) ∧ blendStd m r = s

def mixTable (A : Obj.{u}) :
    Arr (HMeasure A) (Arr (Arr A Menu) Menu) :=
  Prog.read ((_ : PUnit.{1}) × (Type u))
    (fun ρ => FMeasure ρ.2 → (ρ.2 → Reader → Prop) → Reader → Prop)
    (fun _ => mixStd) (push _ _ (fixed (Type u)) empty A)
    (Arr (HMeasure A) (Arr (Arr A Menu) Menu)) (by
      obtain ⟨j,X,h⟩ := exists_rep_hy A
      exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) h)
        (rep_arr (rep_hMeasure h) (rep_arr (rep_arr h (rep_menu _)) (rep_menu _))))

theorem mix_table_rep {j : Stage} {A : Obj.{u}} {X : Sample → Type u} (h : Rep j A X) :
    Rep j (mixTable A) (fun i => @mixStd (X i)) :=
  Prog.rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) h)

def mix (μ : HMeasure I) (t : Arr I Menu) : Menu := mixTable I μ t

theorem mix_rep {j : Stage} {A : Sample → Type u} {U : Obj.{u}} (h : Rep j U A)
    {m : HMeasure U} {M : ∀ i, FMeasure (A i)} (hm : Rep j m M)
    {t : Arr U Menu} {T : ∀ i, A i → Reader → Prop} (ht : Rep j t T) :
    Rep j (mix m t) (fun i => mixStd (M i) (T i)) :=
  rep_ieval (rep_arr h (rep_menu _)) (rep_menu _)
    (rep_ieval (rep_hMeasure h) (rep_arr (rep_arr h (rep_menu _)) (rep_menu _))
      (mix_table_rep h) hm) ht
omit [SlimSupport μ] in
theorem mem_mix {m : (Arr I Menu)} {s : Read} :
    s ∈ mix μ m ↔ ∃ r : (Arr I Read), (∀ i ∈ supp μ, r i ∈ m i) ∧ blend μ r = s := by
  obtain ⟨j,A,h⟩ := exists_rep_hy I
  obtain ⟨u,D,hd⟩ := (rep_hMeasure h).exists_rep μ
  obtain ⟨v,N,hn⟩ := (rep_arr (h.reidx u) (rep_menu _)).exists_rep m
  obtain ⟨w,F,hf⟩ := (rep_read v.stage).exists_rep s
  have h := ((h.reidx u).reidx v).reidx w
  have hd := (hd.reidx v).reidx w
  have hn := hn.reidx w
  refine (menu_truth (mix_rep h hd hn) hf).trans (Iff.symm ?_)
  unfold mixStd
  refine tr_ex (Arr I Read) _ _ _ (rep_arr h (rep_read _)) ?_
  intro r p R hr
  have a := h.reidx p
  have t := hd.reidx p
  refine tr_and _ _ _ _ ?_ ((blend_rep a t hr).eq_iff (hf.reidx p))
  refine tr_all I _ _ _ a ?_
  intro i z X hx
  have e := a.reidx z
  exact tr_arrow _ _ _ _ (HFinset.rep_mem e (rep_supp e (t.reidx z)) hx)
    (menu_truth (rep_ieval e (rep_menu _) ((hn.reidx p).reidx z) hx)
      (rep_ieval e (rep_read _) (hr.reidx z) hx))

variable {m : (Arr I Menu)} {x : I → G.R}

theorem attain_supp (o : ∀ i ∈ supp μ, Offers S (m i) (x i)) :
    ∃ p : (Arr I Read), ∀ i ∈ supp μ, p i ∈ m i ∧ AlmostEq G.v (master.eval (p i)) (x i).val := by
  have := SlimSupport.test (μ := μ)
  obtain ⟨n,en⟩ : IsInternal (fun j : SupportObj μ => m (ival j)) := (isInternal_arr m).comp sub_val_internal
  obtain ⟨s,hs⟩ := select (S:=S) n (fun j => by
    rw [← en]
    exact (o _ (HFinset.mem_pred.mp (ival_mem j))).viable)
  rw [← en] at hs
  refine ⟨icomp s m,fun i hi => ?_⟩
  have w : Winner G (m i) (s (m i)) := by
    simpa using hs (isub i (HFinset.mem_pred.mpr hi))
  rw [icomp_apply]
  exact ⟨w.mem,w.attains (o i hi)⟩

theorem offers_mix [G.ModMass μ] (o : ∀ i ∈ supp μ, Offers S (m i) (x i)) :
    Offers S (mix μ m) (reval μ x) := by
  obtain ⟨p,hp⟩ := attain_supp μ o
  have e := reval_approx_on μ (g:=fun i => master.eval (p i)) (observer_legal master p)
    (fun i hi => (hp i hi).2)
  constructor
  · intro s hs
    obtain ⟨r,hr,rfl⟩ := (mem_mix μ).mp hs
    exact safe_blend _ _ (fun i hi => (o i hi).safe _ (hr i hi))
  · intro s hs
    obtain ⟨r,hr,rfl⟩ := (mem_mix μ).mp hs
    rw [Observer.eval_blend]
    refine AlmostLE.trans (heval_ale _ (G.mod_mass μ) (observer_legal master r) (observer_legal master p) ?_) e.le
    exact fun i hi => ((o i hi).le _ (hr i hi)).trans (hp i hi).2.symm.le
  · exact ⟨blend μ p, (mem_mix μ).mpr ⟨p,fun i hi => (hp i hi).1,rfl⟩,
      by rw [Observer.eval_blend]; exact e⟩

end Oracle
end OAI.NumberTheory.RankCircuits.NSA
end
end
-- OAI.NumberTheory.RankCircuits.Rich.Tactic.Split
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

namespace RichRules
universe u v

section

variable {I : Obj.{u}} (α : I → Sort v)

def IfRule (P : (∀ i, α i) → Prop) :=
  ∀ (p : I → Prop) [∀ i, Decidable (p i)] (x y : ∀ i, α i),
    IsPredicate p → P x → P y →
    P (fun i => if p i then x i else y i)

variable (P : ∀ (J : Obj.{u}) (r : J → I), (∀ j, α (r j)) → Prop)

def DifRule :=
  ∀ (p : I → Prop) [∀ i, Decidable (p i)]
    (x : ∀ i, p i → α i) (y : ∀ i, ¬p i → α i),
    IsPredicate p →
    (∀ (J : Obj.{u}) (r : J → I), IsInternal r → ∀ h : ∀ j, p (r j),
      P J r (fun j => x (r j) (h j))) →
    (∀ (J : Obj.{u}) (r : J → I), IsInternal r → ∀ h : ∀ j, ¬p (r j),
      P J r (fun j => y (r j) (h j))) →
    P I (fun i => i) (fun i => if h : p i then x i h else y i h)

variable {α P}

theorem DifRule.of_split (split : ∀ (q : IPred I) {x : ∀ i, α i},
    P (ISub q) ival (fun a => x (ival a)) →
    P (ISub (otherSide q)) ival (fun a => x (ival a)) →
    P I (fun i => i) x) : DifRule α P := by
  rintro p _ x y ⟨q,hq⟩ l r
  apply split q
  · have h : ∀ a : ISub q, p (ival a) := fun a => (hq _).mpr (ival_mem a)
    simpa only [dite_eq_left (h _)] using l _ ival sub_val_internal h
  · have h : ∀ a : ISub (otherSide q), ¬p (ival a) :=
      fun a => mt (hq _).mp (mem_other.mp (ival_mem a))
    simpa only [dite_eq_right (h _)] using r _ ival sub_val_internal h

theorem DifRule.ifRule (rule : DifRule α P)
    (pull : ∀ {x}, P I (fun i => i) x →
      ∀ (J : Obj.{u}) (r : J → I), IsInternal r → P J r (fun j => x (r j))) :
    IfRule α (P I (fun i => i)) := by
  intro p _ x y hp hx hy
  exact rule p (fun i _ => x i) (fun i _ => y i) hp
    (fun _ _ h _ => pull hx _ _ h) (fun _ _ h _ => pull hy _ _ h)

end

theorem split_of_ifRule {I : Obj.{u}} {α : Sort v}
    (P : ∀ J : Obj.{u}, (J → α) → Prop)
    (hi : IfRule (fun _ => α) (P I))
    (pull : ∀ {J x}, P J x → ∀ r : (Arr I J), P I (fun i => x (r i)))
    (q : IPred I) {x : I → α}
    (l : P (ISub q) (fun a => x (ival a))) (r : P (ISub (otherSide q)) (fun a => x (ival a))) :
    P I x := by
  classical
  have full {p : IPred I} (h : P (ISub p) (fun a => x (ival a))) (e : ∀ i, i ∈ p) :
      P I x := by
    obtain ⟨r,er⟩ : ∃ r : Arr I (ISub p), ∀ i, ival (r i) = i := by
      have d i : iid I i ∈ p := e _
      obtain ⟨t,w⟩ := predicate_lift (iid I) d
      refine ⟨t,fun i => ?_⟩
      have ee := congrFun w i
      rw [← ee,ival_isub,iid_apply]
    simpa only [er] using pull h r
  by_cases h : ∀ i, i ∈ q
  · exact full l h
  by_cases g : ∀ i, i ∈ otherSide q
  · exact full r g
  obtain ⟨a,b,ha,hb⟩ :
      ∃ a : Arr I (ISub q), ∃ b : Arr I (ISub (otherSide q)),
        (∀ i, i ∈ q → ival (a i) = i) ∧ (∀ i, i ∉ q → ival (b i) = i) := by
    have liftSide {p : IPred I} (z : I) (hz : z ∈ p) :
        ∃ a : Arr I (ISub p), ∀ i, i ∈ p → ival (a i) = i := by
      obtain ⟨t,ht,et⟩ := switch_exists p (iid I) (iconst I z)
      have d i : t i ∈ p := by
        by_cases e : i ∈ p
        · rwa [ht i e,iid_apply]
        · rwa [et i e,iconst_apply]
      obtain ⟨f,w⟩ := predicate_lift t d
      refine ⟨f,fun i hi => ?_⟩
      have ee := congrFun w i
      rw [← ee,ival_isub,ht i hi,iid_apply]
    obtain ⟨j,hj⟩ := not_forall.mp g
    obtain ⟨k,hk⟩ := not_forall.mp h
    obtain ⟨a,ha⟩ := liftSide j (not_not.mp (mt mem_other.mpr hj))
    obtain ⟨b,hb⟩ := liftSide k (mem_other.mpr hk)
    exact ⟨a,b,ha,fun i e => hb i (mem_other.mpr e)⟩
  have eq : (fun i => if i ∈ q then x (ival (a i)) else x (ival (b i))) = x := by
    funext i; split
    · exact congrArg x (ha i ‹_›)
    · exact congrArg x (hb i ‹_›)
  exact eq ▸ hi (fun i => i ∈ q) _ _ ⟨q, fun _ => .rfl⟩ (pull l a) (pull r b)

end RichRules

open RichRules
universe u v
variable {I : Obj} {G : Scale}

theorem Reward.split (q : IPred I) {x : I → G.R}
    (l : Reward (fun a : ISub q => x (ival a)))
    (r : Reward (fun a : ISub (otherSide q) => x (ival a))) : Reward x :=
  split_of_ifRule (fun _ => Reward)
    (fun _ _ _ _ hp ha hb => Reward.ite ha hb hp)
    (fun h r => Reward.pull h r (isInternal_arr r)) q l r

theorem Global.split (q : IPred I) {x : I → G.R}
    (l : Global (fun a : ISub q => x (ival a)))
    (r : Global (fun a : ISub (otherSide q) => x (ival a))) : Global x :=
  split_of_ifRule (fun _ => Global)
    (fun _ _ _ _ hp ha hb => Global.ite ha hb hp)
    (fun h r => Global.pull h r (isInternal_arr r)) q l r

theorem Penalty.split (q : IPred I) {x : I → G.R}
    (l : Penalty (fun a : ISub q => x (ival a)))
    (r : Penalty (fun a : ISub (otherSide q) => x (ival a))) : Penalty x :=
  Reward.split q l r

theorem TwoWay.split (q : IPred I) {x : I → G.R}
    (l : TwoWay (fun a : ISub q => x (ival a)))
    (r : TwoWay (fun a : ISub (otherSide q) => x (ival a))) : TwoWay x :=
  ⟨.split q l.1 r.1,.split q l.2 r.2⟩

theorem Knotted.split {α : I → Sort u} (q : IPred I) {x : ∀ i, α i}
    (l : Knotted (fun a : ISub q => x (ival a)))
    (r : Knotted (fun a : ISub (otherSide q) => x (ival a))) : Knotted x :=
  OnKernel.split q l r

theorem IsInternal.split {M : Obj} (q : IPred I) {x : I → M}
    (l : IsInternal (fun a : ISub q => x (ival a)))
    (r : IsInternal (fun a : ISub (otherSide q) => x (ival a))) : IsInternal x := by
  refine split_of_ifRule (fun _ => IsInternal) ?_
    (fun h r => IsInternal.comp h (isInternal_arr r)) q l r
  rintro p _ _ _ ⟨p',hp⟩ ⟨a,rfl⟩ ⟨b,rfl⟩
  classical
  obtain ⟨d,hd,ed⟩ := switch_exists p' a b
  refine ⟨d,funext fun i => ?_⟩
  by_cases e : p i
  · exact (if_pos e).trans (hd i ((hp i).mp e)).symm
  · exact (if_neg e).trans (ed i (mt (hp i).mpr e)).symm

theorem Boxed.split {D : I → Obj} (q : IPred I) {x : ∀ i, D i}
    (l : Boxed (fun a : ISub q => x (ival a)))
    (r : Boxed (fun a : ISub (otherSide q) => x (ival a))) : Boxed x :=
  IsInternal.split q l r

theorem IsPredicate.split (q : IPred I) {x : I → Prop}
    (l : IsPredicate (fun a : ISub q => x (ival a)))
    (r : IsPredicate (fun a : ISub (otherSide q) => x (ival a))) : IsPredicate x :=
  (predicate_iff x).mpr
    (IsInternal.split q ((predicate_iff _).mp l) ((predicate_iff _).mp r))

section

theorem Reward.difRule : DifRule (fun _ : I => G.R) (fun _ _ => Reward) :=
  DifRule.of_split Reward.split

theorem Reward.ifRule : IfRule (fun _ : I => G.R) Reward :=
  (Reward.difRule (I := I) (G := G)).ifRule (fun h _ r hr => h.pull r hr)

end

section

theorem Penalty.difRule : DifRule (fun _ : I => G.R) (fun _ _ => Penalty) :=
  DifRule.of_split Penalty.split

theorem Penalty.ifRule : IfRule (fun _ : I => G.R) Penalty :=
  (Penalty.difRule (I := I) (G := G)).ifRule (fun h _ r hr => h.pull r hr)

end

section

theorem TwoWay.difRule : DifRule (fun _ : I => G.R) (fun _ _ => TwoWay) :=
  DifRule.of_split TwoWay.split

theorem TwoWay.ifRule : IfRule (fun _ : I => G.R) TwoWay :=
  (TwoWay.difRule (I := I) (G := G)).ifRule (fun h _ r hr => h.pull r hr)

end

section

theorem Global.difRule : DifRule (fun _ : I => G.R) (fun _ _ => Global) :=
  DifRule.of_split Global.split

theorem Global.ifRule : IfRule (fun _ : I => G.R) Global :=
  (Global.difRule (I := I) (G := G)).ifRule (fun h _ r hr => h.pull r hr)

end

section

theorem IsPredicate.difRule : DifRule (fun _ : I => Prop) (fun _ _ => IsPredicate) :=
  DifRule.of_split IsPredicate.split

theorem IsPredicate.ifRule : IfRule (fun _ : I => Prop) IsPredicate :=
  (IsPredicate.difRule (I := I)).ifRule (fun h _ _ hr => h.pull hr)

end

section
variable {D : I → Obj}

theorem Boxed.difRule : DifRule (fun i => (D i).El) (fun _ _ => Boxed) :=
  DifRule.of_split Boxed.split

theorem Boxed.ifRule : IfRule (fun i => (D i).El) Boxed :=
  (Boxed.difRule (D := D)).ifRule (fun h _ _ hr => h.pull hr)

end

section
variable {α : I → Sort u}

theorem Knotted.difRule : DifRule α (fun _ _ => Knotted) :=
  DifRule.of_split Knotted.split

theorem Knotted.ifRule : IfRule α Knotted :=
  (Knotted.difRule (α := α)).ifRule (fun h _ r hr => h.pull r hr)

end

section
variable {α : I → Type u} {S : Space} [∀ i, Law (α i) S]

theorem Petit.difRule : DifRule α (fun _ _ => Petit) :=
  DifRule.of_split Petit.split

theorem Petit.ifRule : IfRule α Petit :=
  (Petit.difRule (α := α)).ifRule (fun h _ r hr => h.pull r hr)

end

section
variable {I : Obj.{3}} {α : I → Type u} {S : Space} [∀ i, Law (α i) S]
  {U : RSpace} [∀ i, RLaw (α i) U]

theorem Richly.difRule : DifRule α (fun _ _ => Richly) :=
  DifRule.of_split (fun q => Richly.split q)

theorem Richly.ifRule : IfRule α Richly :=
  (Richly.difRule (α := α)).ifRule (fun h _ r hr => h.pull r hr)

end
end OAI.NumberTheory.RankCircuits.NSA
end
end

-- OAI.NumberTheory.EllipticRank.Oracle.Sum
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Growth

open Oracle HMeasure

variable {G : Scale} {I J : Obj} {f : I → J → G.R}


open Filter ShelfModel Transfer

theorem internal_heval_pair (m : Arr I (HMeasure J)) (r : Arr (ProdObj I J) (fixed ℝ)) :
    IsInternal (fun i => heval (m i) (fun k => r (ipair i k))) := by
  obtain ⟨j,A,B,a,b⟩ := pair_rep_hy I J
  obtain ⟨u,M,hm⟩ := (rep_arr a (rep_hMeasure b)).exists_rep m
  obtain ⟨v,R,hr⟩ := (rep_arr (rep_prod (a.reidx u) (b.reidx u)) (rep_std _ ℝ)).exists_rep r
  have a := (a.reidx u).reidx v
  have b := (b.reidx u).reidx v
  obtain ⟨t,ht⟩ := (rep_arr a (rep_std _ ℝ)).exists_represented
    (fun n i => (M (v n) i).eval (fun k => R n (i,k)))
  refine ⟨t,funext fun i => ?_⟩
  obtain ⟨z,X,hx⟩ := a.exists_rep i
  have e := rep_ieval (a.reidx z) (rep_hMeasure (b.reidx z)) ((hm.reidx v).reidx z) hx
  refine (rep_heval (b.reidx z) e _ (fun n k => R (z n) (X n,k)) ?_).unique
    (rep_ieval (a.reidx z) (rep_std _ ℝ) (ht.reidx z) hx)
  intro k p K hk
  have g := (a.reidx z).reidx p
  have h := (b.reidx z).reidx p
  exact rep_ieval (rep_prod g h) (rep_std _ ℝ) ((hr.reidx z).reidx p) (rep_ipair g h (hx.reidx p) hk)

theorem curry_arrow {C : Obj} (m : Arr (ProdObj I J) C) :
    ∃ n : Arr I (Arr J C), ∀ i j, n i j = m (ipair i j) := by
  obtain ⟨j,A,B,a,b⟩ := pair_rep_hy I J
  obtain ⟨w,Y,c⟩ := (rep_std j (Type _)).exists_rep C
  obtain ⟨u,M,h⟩ := (rep_arr (rep_prod (a.reidx w) (b.reidx w)) c).exists_rep m
  have a := (a.reidx w).reidx u
  have b := (b.reidx w).reidx u
  have c := c.reidx u
  obtain ⟨n,t⟩ := (rep_arr a (rep_arr b c)).exists_represented (fun i x y => M i (x,y))
  refine ⟨n,fun i k => ?_⟩
  obtain ⟨p,X,hx⟩ := a.exists_rep i
  obtain ⟨v,Z,hz⟩ := (b.reidx p).exists_rep k
  have a := (a.reidx p).reidx v
  have b := (b.reidx p).reidx v
  have c := (c.reidx p).reidx v
  exact (rep_ieval b c (rep_ieval a (rep_arr b c) ((t.reidx p).reidx v) (hx.reidx v)) hz).unique
    (rep_ieval (rep_prod a b) c ((h.reidx p).reidx v) (rep_ipair a b (hx.reidx v) hz))

theorem internal_mix (m : Arr I (HMeasure J)) (r : Arr I (Arr J Menu)) :
    IsInternal (fun i => Oracle.mix (m i) (r i)) := by
  obtain ⟨j,A,B,a,b⟩ := pair_rep_hy I J
  obtain ⟨u,M,hm⟩ := (rep_arr a (rep_hMeasure b)).exists_rep m
  obtain ⟨v,R,hr⟩ := (rep_arr (a.reidx u) (rep_arr (b.reidx u) (rep_menu _))).exists_rep r
  have a := (a.reidx u).reidx v
  have b := (b.reidx u).reidx v
  obtain ⟨t,ht⟩ := (rep_arr a (rep_menu _)).exists_represented
    (fun n i => mixStd (M (v n) i) (R n i))
  refine ⟨t,funext fun i => ?_⟩
  obtain ⟨z,X,hx⟩ := a.exists_rep i
  have e := rep_ieval (a.reidx z) (rep_hMeasure (b.reidx z)) ((hm.reidx v).reidx z) hx
  have d := rep_ieval (a.reidx z) (rep_arr (b.reidx z) (rep_menu _)) (hr.reidx z) hx
  exact (mix_rep (b.reidx z) e d).unique (rep_ieval (a.reidx z) (rep_menu _) (ht.reidx z) hx)

theorem internal_prob_measure (p : Arr I (HDist J)) :
    IsInternal (fun i => HDist.measure (p i)) := by
  obtain ⟨j,A,B,a,b⟩ := pair_rep_hy I J
  obtain ⟨u,M,hm⟩ := (rep_arr a (rep_hDist b)).exists_rep p
  have a := a.reidx u
  have b := b.reidx u
  obtain ⟨t,ht⟩ := (rep_arr a (rep_hMeasure b)).exists_represented (fun i x => (M i x).toFMeasure)
  refine ⟨t,funext fun i => ?_⟩
  obtain ⟨z,X,hx⟩ := a.exists_rep i
  exact (HDist.rep_measure (b.reidx z) (rep_ieval (a.reidx z) (rep_hDist (b.reidx z)) (hm.reidx z) hx)).unique
    (rep_ieval (a.reidx z) (rep_hMeasure (b.reidx z)) (ht.reidx z) hx)

theorem internal_count_measure (p : Arr I (HFinset J)) :
    IsInternal (fun i => HMeasure.count (p i)) := by
  obtain ⟨j,A,B,a,b⟩ := pair_rep_hy I J
  obtain ⟨u,M,hm⟩ := (rep_arr a (rep_hFinset b)).exists_rep p
  have a := a.reidx u
  have b := b.reidx u
  obtain ⟨t,ht⟩ := (rep_arr a (rep_hMeasure b)).exists_represented (fun i x => FMeasure.count (M i x))
  refine ⟨t,funext fun i => ?_⟩
  obtain ⟨z,X,hx⟩ := a.exists_rep i
  exact (HMeasure.rep_count (b.reidx z) (rep_ieval (a.reidx z) (rep_hFinset (b.reidx z)) (hm.reidx z) hx)).unique
    (rep_ieval (a.reidx z) (rep_hMeasure (b.reidx z)) (ht.reidx z) hx)

theorem Global.reval {μ : I → HMeasure J}
    [∀ i, G.ModMass (μ i)] [∀ i, SlimSupport (μ i)]
    (hf : Global (fun z : (ProdObj I J) => f (ifst z) (isnd z)))
    (hμ : IsInternal μ := by assumption) :
    Global (fun i => reval (μ i) (f i)) := by
  obtain ⟨μ,rfl⟩ := hμ
  obtain ⟨r,hr⟩ := hf
  refine of_approx (fun i => heval (μ i) (fun j => r (ipair i j))) (fun i => ?_) (internal_heval_pair μ r)
  exact reval_approx _ (legal_fun fun _ _ z => (legal_ieval_const r).map ((legal_ipair.app (legal_auto i)).map z)) (fun j => by simpa using hr (ipair i j))

theorem Reward.reval {μ : I → HMeasure J}
    [∀ i, G.ModMass (μ i)] [∀ i, SlimSupport (μ i)]
    (hf : Reward (fun z : (ProdObj I J) => f (ifst z) (isnd z)))
    (hμ : IsInternal μ := by assumption) :
    Reward (fun i => reval (μ i) (f i)) := by
  obtain ⟨μ,rfl⟩ := hμ
  obtain ⟨S,m,o⟩ := hf
  obtain ⟨n,en⟩ : ∃ n : (Arr I (Arr J Menu)), ∀ i j, n i j = m (ipair i j) := curry_arrow m
  refine of_menus S (fun i => Oracle.mix (μ i) (n i)) (fun i => offers_mix _ (fun j _ => ?_)) (internal_mix μ n)
  rw [en]
  simpa using o (ipair i j)

theorem Global.rexpect {P : I → HDist J}
    [∀ i, SlimSupport (HDist.measure (P i))]
    (hf : Global (fun z : (ProdObj I J) => f (ifst z) (isnd z)))
    (hP : IsInternal P := by assumption) :
    Global (fun i => rexpect (P i) (f i)) := by
  obtain ⟨P,rfl⟩ := hP
  exact .reval hf (internal_prob_measure P)

theorem Global.sumOn {s : I → HFinset J} [∀ i, G.Light (s i)]
    (hf : Global (fun z : (ProdObj I J) => f (ifst z) (isnd z)))
    (hs : IsInternal s := by assumption) :
    Global (fun i => G.sumOn (s i) (f i)) := by
  obtain ⟨s,rfl⟩ := hs
  have : ∀ i, SlimSupport (count (s i)) := fun i => G.count_slim (s i)
  exact .reval hf (internal_count_measure s)

theorem Global.sum [G.Small J]
    (hf : Global (fun z : (ProdObj I J) => f (ifst z) (isnd z))) :
    Global (fun i => G.sum (f i)) :=
  have := G.small_hFinite J
  .sumOn hf ⟨iconst I (HFinset.univ J), funext fun i => (iconst_apply _ _).symm⟩

theorem Reward.rexpect {P : I → HDist J}
    [∀ i, SlimSupport (HDist.measure (P i))]
    (hf : Reward (fun z : (ProdObj I J) => f (ifst z) (isnd z)))
    (hP : IsInternal P := by assumption) :
    Reward (fun i => rexpect (P i) (f i)) := by
  obtain ⟨P,rfl⟩ := hP
  exact .reval hf (internal_prob_measure P)

theorem Reward.sumOn {s : I → HFinset J} [∀ i, G.Light (s i)]
    (hf : Reward (fun z : (ProdObj I J) => f (ifst z) (isnd z)))
    (hs : IsInternal s := by assumption) :
    Reward (fun i => G.sumOn (s i) (f i)) := by
  obtain ⟨s,rfl⟩ := hs
  have : ∀ i, SlimSupport (count (s i)) := fun i => G.count_slim (s i)
  exact .reval hf (internal_count_measure s)

theorem Reward.sum [G.Small J]
    (hf : Reward (fun z : (ProdObj I J) => f (ifst z) (isnd z))) :
    Reward (fun i => G.sum (f i)) :=
  have := G.small_hFinite J
  .sumOn hf ⟨iconst I (HFinset.univ J), funext fun i => (iconst_apply _ _).symm⟩

end OAI.NumberTheory.RankCircuits.NSA
end
end

-- OAI.NumberTheory.RankCircuits.Rich.Tactic.Internal
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
variable {I : Obj.{u}}

variable {D : I → Obj.{v}}

theorem IsInternal.boxed_slot_pullback (h : IsInternal D)
    {J : Obj} {r : J → Extend D} (hr : IsInternal r) :
    Boxed (fun j => h.slot (r j)) :=
  h.boxed_slot.pull hr

theorem IsInternal.index_pullback (h : IsInternal D)
    {J : Obj} {r : J → Extend D} (hr : IsInternal r) :
    IsInternal (fun j => Extend.index (D := D) (r j)) :=
  h.index_internal.comp hr


open Filter ShelfModel Transfer

theorem extend_rep {j : Stage} {A : Sample → Type u} (a : Rep j I A)
    {d : Arr I (fixed (Type v))} {T : ∀ n, A n → Type v} (hd : Rep j d T) :
    Rep j (Extend (fun i => d i)) (fun n => Sigma (T n)) := by
  unfold Extend
  rw [opack_arr]
  exact rep_sigma a hd

theorem pair_extend_rep {j : Stage} {A : Sample → Type u} (a : Rep j I A)
    {d : Arr I (fixed (Type v))} {T : ∀ n, A n → Type v} (hd : Rep j d T)
    {i : I} {X : ∀ n, A n} (hi : Rep j i X)
    {k : d i} {K : ∀ n, T n (X n)} (hk : Rep j k K) :
    Rep j ((isInternal_arr d).pair i k) (fun n => (⟨X n,K n⟩ : Sigma (T n))) := by
  have hd' : Rep j (opack (fun i => d i)) T := by rw [opack_arr]; exact hd
  exact rep_smk a hd' hi
    (rep_itransport (rep_ieval a (rep_std _ (Type v)) hd hi)
      (rep_ieval a (rep_std _ (Type v)) hd' hi) ((isInternal_arr d).opack_apply i).symm
      (fun _ => rfl) hk)

namespace Boxed
variable {E : I → Obj.{w}}
variable {f : ∀ i, D i → E i}

theorem packed_exists (hD : IsInternal D) (hE : IsInternal E)
    (hf : Boxed (fun p : Extend D => f (Extend.index p) (hD.slot p))) :
    ∃ g : ∀ i, Arr (D i) (E i), Boxed g ∧ ∀ i k, g i k = f i k := by
  obtain ⟨D,rfl⟩ := hD
  obtain ⟨E,rfl⟩ := hE
  let h := isInternal_arr D
  obtain ⟨a,ea⟩ := hf

  have ea' (i) (k : ieval D i) : a (h.pair i k) = ibox (f i k) :=
    (congrFun ea _).symm.trans (h.apply_pair (fun i k => ibox (f i k)) i k)
  have m : ∀ i k, ∃ x : ieval E i, a (h.pair i k) = ibox x := fun i k => ⟨_,ea' i k⟩
  obtain ⟨b,hb⟩ : ∃ b : (Arr I Dyn), ∀ i, ∃ g : Arr (ieval D i) (ieval E i),
      ibox g = b i ∧ ∀ k, a (h.pair i k) = ibox (g k) := by
    obtain ⟨j,A,t⟩ := exists_rep_hy I
    obtain ⟨p,U,hU⟩ := (rep_arr t (rep_std _ (Type v))).exists_rep D
    obtain ⟨r,V,hV⟩ := (rep_arr (t.reidx p) (rep_std _ (Type w))).exists_rep E
    have t := (t.reidx p).reidx r
    have d := hU.reidx r
    obtain ⟨z,B,hB⟩ := (rep_arr (extend_rep t d) (rep_std _ GermKit.D.{w})).exists_rep a
    have t := t.reidx z
    have d := d.reidx z
    have e := hV.reidx z
    have valid := (tr_all I _ (fun i => ∀ k, ∃ x : ieval E i, a (h.pair i k) = ibox x)
      (fun n i => ∀ k, ∃ x : V (z n) i, B n ⟨i,k⟩ = GermKit.D.mk _ x) t (by
      intro i u X hi
      have t := t.reidx u
      have d := d.reidx u
      have v := rep_ieval t (rep_std _ (Type w)) (e.reidx u) hi
      refine tr_all _ _ _ _ (rep_ieval t (rep_std _ (Type v)) d hi) ?_
      intro k b K hk
      refine tr_ex _ _ _ _ (v.reidx b) ?_
      intro x c Y hx
      have t := (t.reidx b).reidx c
      have d := (d.reidx b).reidx c
      exact (rep_ieval (extend_rep t d) (rep_std _ GermKit.D.{w})
        (((hB.reidx u).reidx b).reidx c)
        (pair_extend_rep t d ((hi.reidx b).reidx c) (hk.reidx c))).eq_iff
          (rep_ibox ((v.reidx b).reidx c) hx))).mp m
    obtain ⟨w',_,good⟩ := reindex_of_eventually valid
    choose W hW using good
    have t := t.reidx w'
    have d := d.reidx w'
    have e := e.reidx w'
    obtain ⟨b,hb⟩ := (rep_arr t (rep_std _ GermKit.D.{max v w})).exists_represented
      (fun n i => GermKit.D.mk _ (W n i))
    refine ⟨b,fun i => ?_⟩
    obtain ⟨q,X,hi⟩ := t.exists_rep i
    have di := rep_ieval (t.reidx q) (rep_std _ (Type v)) (d.reidx q) hi
    have ei := rep_ieval (t.reidx q) (rep_std _ (Type w)) (e.reidx q) hi
    obtain ⟨g,hg⟩ := (rep_arr di ei).exists_represented (fun n => W (q n) (X n))
    refine ⟨g,(rep_ibox (rep_arr di ei) hg).unique
      (rep_ieval (t.reidx q) (rep_std _ GermKit.D.{max v w}) (hb.reidx q) hi),?_⟩
    intro k
    obtain ⟨l,K,hk⟩ := di.exists_rep k
    have t := (t.reidx q).reidx l
    have d := (d.reidx q).reidx l
    apply ((rep_ieval (extend_rep t d) (rep_std _ GermKit.D.{w})
      (((hB.reidx w').reidx q).reidx l) (pair_extend_rep t d (hi.reidx l) hk)).eq_iff
      (rep_ibox (ei.reidx l) (rep_ieval (di.reidx l) (ei.reidx l) (hg.reidx l) hk))).mpr
    exact Eventually.of_forall fun _ => hW _ _ _
  choose g box spec using hb
  exact ⟨g,⟨b,funext box⟩,fun i k => ibox_inj ((spec i k).symm.trans (ea' i k))⟩

theorem pack (hD : IsInternal D) (hE : IsInternal E)
    (hf : Boxed (fun p : Extend D => f (Extend.index p) (hD.slot p))) :
    Boxed (fun i => ipack (f i)) := by
  obtain ⟨g,hg,e⟩ := packed_exists hD hE hf
  convert hg using 1
  exact funext fun i => by rw [← funext (e i)]; exact opack_arr ..

theorem packed (hD : IsInternal D) (hE : IsInternal E)
    (hf : ∀ (J : Obj.{max u v}) (r : J → I), IsInternal r →
      ∀ k : ∀ j, D (r j), Boxed k → Boxed (fun j => f (r j) (k j))) :
    Boxed (fun i => ipack (f i)) :=
  pack hD hE (hf _ _ hD.index_internal _ hD.boxed_slot)

theorem opacked (hD : IsInternal D) (hE : IsInternal E)
    (hf : ∀ (J : Obj.{max u v}) (r : J → I), IsInternal r →
      ∀ k : ∀ j, D (r j), Boxed k → Boxed (fun j => f (r j) (k j))) :
    Boxed (fun i => opack (f i)) :=
  packed hD hE hf

theorem opackedOn (hD : IsInternal D) (hE : IsInternal E)
    (p : ∀ i, IPred (D i))
    (hf : ∀ (J : Obj.{max u v}) (r : J → I), IsInternal r →
      ∀ k : ∀ j, D (r j), Boxed k → Boxed (fun j => f (r j) (k j))) :
    Boxed (fun i => opackOn (p i) (f i)) := by
  obtain ⟨g,hg,e⟩ := packed_exists hD hE (hf _ _ hD.index_internal _ hD.boxed_slot)
  convert hg using 1
  exact funext fun i => by
    rw [← funext (e i),opackOn,ite_eq_left (isInternal_arr _)]
    exact opack_arr ..

theorem eq_pred {x y : ∀ i, D i} (hx : Boxed x) (hy : Boxed y) :
    IsPredicate (fun i => x i = y i) := by
  obtain ⟨x',hx⟩ := hx
  obtain ⟨y',hy⟩ := hy
  have e : (fun i => x i = y i) = fun i => x' i = y' i :=
    funext fun i => by
      rw [← congrFun hx i, ← congrFun hy i]
      exact propext ⟨congrArg _,ibox_inj⟩
  rw [e]
  exact internal_equality (isInternal_arr x') (isInternal_arr y')

end Boxed

namespace IsPredicate

variable {p q : I → Prop}

theorem unary (hp : IsPredicate p) (f : Prop → Prop) :
    IsPredicate (fun i => f (p i)) :=
  Petit.predicate ⟨legal_fun fun _ _ h => (legal_truth_unary f).map (hp.legal.map h),
    hp.petit.small.mp fun _ _ e => heq_of_eq (congrArg f (eq_of_heq e))⟩

theorem binary (hp : IsPredicate p) (hq : IsPredicate q) (f : Prop → Prop → Prop) :
    IsPredicate (fun i => f (p i) (q i)) :=
  Petit.predicate ⟨legal_fun fun _ _ h => ((legal_truth_binary f).map (hp.legal.map h)).app (hq.legal.map h),
    (hp.petit.small.and hq.petit.small).mp fun _ _ e =>
      heq_of_eq (congrArg₂ f (eq_of_heq e.1) (eq_of_heq e.2))⟩

theorem neg (hp : IsPredicate p) : IsPredicate (fun i => ¬ p i) := hp.unary _

theorem and (hp : IsPredicate p) (hq : IsPredicate q) :
    IsPredicate (fun i => p i ∧ q i) := hp.binary hq _

theorem or (hp : IsPredicate p) (hq : IsPredicate q) :
    IsPredicate (fun i => p i ∨ q i) := hp.binary hq _

theorem iff (hp : IsPredicate p) (hq : IsPredicate q) :
    IsPredicate (fun i => p i ↔ q i) := hp.binary hq _

theorem imp (hp : IsPredicate p) (hq : IsPredicate q) :
    IsPredicate (fun i => p i → q i) := hp.binary hq (fun a b => a → b)

variable {p : ∀ i, D i → Prop}

theorem exists_ (hD : IsInternal D)
    (h : ∀ (J : Obj.{max u v}) (r : J → I), IsInternal r →
      ∀ k : ∀ j, D (r j), Boxed k → IsPredicate (fun j => p (r j) (k j))) :
    IsPredicate (fun i => ∃ k, p i k) := by
  obtain ⟨D,rfl⟩ := hD
  let hD := isInternal_arr D
  obtain ⟨q,e⟩ := h _ _ hD.index_internal _ hD.boxed_slot
  have eq : p = fun i k => hD.pair i k ∈ q :=
    funext fun i => funext fun k =>
      (hD.apply_pair p i k).symm.trans (propext (e _))
  rw [eq]
  obtain ⟨j,A,a⟩ := exists_rep_hy I
  obtain ⟨r,T,d⟩ := (rep_arr a (rep_std _ (Type v))).exists_rep D
  obtain ⟨u,Q,t⟩ := (rep_arr (extend_rep (a.reidx r) d) (rep_std _ Prop)).exists_rep q
  have a := (a.reidx r).reidx u
  have d := d.reidx u
  obtain ⟨w,s⟩ := (rep_arr a (rep_std _ Prop)).exists_represented
    (fun n i => ∃ k, Q n ⟨i,k⟩)
  refine ⟨w,fun i => ?_⟩
  obtain ⟨z,X,hx⟩ := a.exists_rep i
  refine Iff.trans ?_ (rep_truth (rep_ieval (a.reidx z) (rep_std _ Prop) (s.reidx z) hx)).symm
  refine tr_ex _ _ _ _ (rep_ieval (a.reidx z) (rep_std _ (Type v)) (d.reidx z) hx) ?_
  intro k b Y hy
  have a := (a.reidx z).reidx b
  have d := (d.reidx z).reidx b
  exact rep_truth (rep_ieval (extend_rep a d) (rep_std _ Prop) ((t.reidx z).reidx b)
    (pair_extend_rep a d (hx.reidx b) hy))

theorem forall_ (hD : IsInternal D)
    (h : ∀ (J : Obj.{max u v}) (r : J → I), IsInternal r →
      ∀ k : ∀ j, D (r j), Boxed k → IsPredicate (fun j => p (r j) (k j))) :
    IsPredicate (fun i => ∀ k, p i k) := by
  simpa using (exists_ (p := fun i k => ¬p i k) hD
    (fun _ _ hr _ hk => (h _ _ hr _ hk).neg)).neg

end IsPredicate
end OAI.NumberTheory.RankCircuits.NSA
end
end

-- OAI.NumberTheory.RankCircuits.Rich.Tactic.Sums
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v
open Growth Oracle HMeasure

variable {G : Scale} {I : Obj.{u}} {D : I → Obj.{v}} {f : ∀ i, D i → G.R}
variable {μ : ∀ i, HMeasure (D i)} [∀ i, G.ModMass (μ i)] [∀ i, SlimSupport (μ i)]

def UnderBox (D : I → Obj.{v}) (f : ∀ i, D i → G.R)
    (P : ∀ J : Obj.{max u v}, (J → G.R) → Prop) :=
  ∀ (J : Obj.{max u v}) (r : J → I), IsInternal r →
    ∀ k : ∀ j, D (r j), Boxed k → P J (fun j => f (r j) (k j))

theorem UnderBox.onExtend {P} (hf : UnderBox D f P)
    (h : IsInternal D) : P _ (fun p : Extend D => f (Extend.index p) (h.slot p)) :=
  hf _ _ h.index_internal _ h.boxed_slot

namespace RichRules


open ShelfModel Transfer Filter

theorem prove_internal {j : Stage} {A : Sample → Type u} {B : Sample → Type v}
    {J : Obj.{v}} {g : I → J} (a : Rep j I A) (b : Rep j J B) (H : ∀ n, A n → B n)
    (p : ∀ (i : I) (z : Reidx j) (X : ∀ n, A (z n)), Rep z.stage i X →
      Rep z.stage (g i) (fun n => H (z n) (X n))) : IsInternal g := by
  obtain ⟨d,e⟩ := (rep_arr a b).exists_represented H
  refine ⟨d,funext fun i => ?_⟩
  obtain ⟨z,X,h⟩ := a.exists_rep i
  exact (p i z X h).unique (rep_ieval (a.reidx z) (b.reidx z) (e.reidx z) h)

theorem sec_rep {j : Stage} {A : Sample → Type u} {T : ∀ n, A n → Type v}
    {c : ISections D} {C : ∀ n, ∀ i, T n i} {i : I} {X : ∀ n, A n}
    (b : IsInternal D) (a : Rep j I A) (d : Rep j (opack D) T) (hd : Rep j (D i) (fun n => T n (X n)))
    (t : Rep j c C) (hi : Rep j i X) : Rep j (b.sec c i) (fun n => C n (X n)) :=
  rep_itransport (rep_ieval a (rep_std _ (Type v)) d hi) hd (b.opack_apply i)
    (fun _ => rfl) (rep_deval a d t hi)

theorem pair_at (h : IsInternal D) (i : I) : IsInternal (h.pair i) :=
  h.pair_internal (f := fun _ : D i => i)
    ⟨iconst _ i,funext fun _ => (iconst_apply _ _).symm⟩
    (k := fun k => k) IsInternal.id.boxed

theorem heval_section (d : Arr I (fixed (Type v)))
    (b : IsInternal (fun i => HMeasure (ieval d i))) (c : ISections (fun i => HMeasure (ieval d i)))
    (g : Arr (Extend (fun i => d i)) (fixed ℝ)) :
    IsInternal (fun i => heval (b.sec c i) (fun k => g ((isInternal_arr d).pair i k))) := by
  obtain ⟨j,A,a⟩ := exists_rep_hy I
  obtain ⟨p,T,h⟩ := (rep_arr a (rep_std _ (Type v))).exists_rep d
  obtain ⟨w,F,r⟩ := (rep_arr (extend_rep (a.reidx p) h) (rep_std _ ℝ)).exists_rep g
  have a := (a.reidx p).reidx w
  have h := h.reidx w
  have u := opack_rep I (fixed (Type v)) (fun i => HMeasure (ieval d i)) _ _
    (fun n i => FMeasure (T (w n) i)) a (rep_std _ (Type v))
    (fun _ z _ hi => rep_hMeasure (rep_ieval (a.reidx z) (rep_std _ (Type v)) (h.reidx z) hi))
  obtain ⟨q,C,t⟩ := (rep_darr a u).exists_rep c
  have a := a.reidx q
  have h := h.reidx q
  refine prove_internal a (rep_std _ ℝ) (fun n i => (C n i).eval (fun k => F (q n) ⟨i,k⟩)) ?_
  intro i z X hx
  have a := a.reidx z
  have h := h.reidx z
  have l := rep_ieval a (rep_std _ (Type v)) h hx
  have m := sec_rep b a ((u.reidx q).reidx z) (rep_hMeasure l) (t.reidx z) hx
  refine rep_heval l m _ (fun n k => F (q (z n)) ⟨X n,k⟩) ?_
  intro k y K hk
  exact rep_ieval (extend_rep (a.reidx y) (h.reidx y)) (rep_std _ ℝ) (((r.reidx q).reidx z).reidx y)
    (pair_extend_rep (a.reidx y) (h.reidx y) (hx.reidx y) hk)

theorem mix_section (d : Arr I (fixed (Type v)))
    (b : IsInternal (fun i => HMeasure (ieval d i))) (c : ISections (fun i => HMeasure (ieval d i)))
    (g : Arr (Extend (fun i => d i)) (Menu)) :
    IsInternal (fun i => mix (b.sec c i) (opack (fun k => g ((isInternal_arr d).pair i k)))) := by
  obtain ⟨j,A,a⟩ := exists_rep_hy I
  obtain ⟨p,T,h⟩ := (rep_arr a (rep_std _ (Type v))).exists_rep d
  obtain ⟨w,F,r⟩ := (rep_arr (extend_rep (a.reidx p) h) (rep_menu _)).exists_rep g
  have a := (a.reidx p).reidx w
  have h := h.reidx w
  have u := opack_rep I (fixed (Type v)) (fun i => HMeasure (ieval d i)) _ _
    (fun n i => FMeasure (T (w n) i)) a (rep_std _ (Type v))
    (fun _ z _ hi => rep_hMeasure (rep_ieval (a.reidx z) (rep_std _ (Type v)) (h.reidx z) hi))
  obtain ⟨q,C,t⟩ := (rep_darr a u).exists_rep c
  have a := a.reidx q
  have h := h.reidx q
  refine prove_internal a (rep_menu _) (fun n i => mixStd (C n i) (fun k => F (q n) ⟨i,k⟩)) ?_
  intro i z X hx
  have a := a.reidx z
  have h := h.reidx z
  have l := rep_ieval a (rep_std _ (Type v)) h hx
  have m := sec_rep b a ((u.reidx q).reidx z) (rep_hMeasure l) (t.reidx z) hx
  refine mix_rep l m (opack_rep _ _ _ _ _ (fun n k => F (q (z n)) ⟨X n,k⟩) l (rep_menu _) ?_)
  intro k y K hk
  exact rep_ieval (extend_rep (a.reidx y) (h.reidx y)) (rep_menu _) (((r.reidx q).reidx z).reidx y)
    (pair_extend_rep (a.reidx y) (h.reidx y) (hx.reidx y) hk)

theorem reval_global (hD : IsInternal D) (hμ : Boxed μ)
    (hf : UnderBox D f (fun _ => Global)) :
    Global (fun i => reval (μ i) (f i)) := by
  obtain ⟨D,rfl⟩ := hD
  obtain ⟨c,u,rfl⟩ := hμ.sections
  let hD := isInternal_arr D
  obtain ⟨r,hr⟩ := hf.onExtend hD
  refine Global.of_approx (fun i => heval (u.sec c i) (fun k => r (hD.pair i k)))
    (fun i => reval_approx _ ((isInternal_arr r).comp (pair_at hD i)).legal (fun k => ?_))
    (heval_section D u c r)
  simpa only [hD.apply_pair f] using hr (hD.pair i k)

theorem reval_reward (hD : IsInternal D) (hμ : Boxed μ)
    (hf : UnderBox D f (fun _ => Reward)) :
    Reward (fun i => reval (μ i) (f i)) := by
  obtain ⟨D,rfl⟩ := hD
  obtain ⟨c,u,rfl⟩ := hμ.sections
  let hD := isInternal_arr D
  obtain ⟨S,m,o⟩ := hf.onExtend hD
  refine Reward.of_menus S (fun i => mix (u.sec c i) (opack (fun k => m (hD.pair i k))))
    (fun i => offers_mix _ (fun k _ => ?_)) (mix_section D u c m)
  have e : opack (fun j => m (hD.pair i j)) k = m (hD.pair i k) :=
    ((isInternal_arr m).comp (pair_at hD i)).opack_apply k
  simpa only [e,hD.apply_pair f] using o (hD.pair i k)

theorem reval_penalty (hD : IsInternal D) (hμ : Boxed μ)
    (hf : UnderBox D f (fun _ => Penalty)) :
    Penalty (fun i => reval (μ i) (f i)) := by
  refine (reval_reward (f := fun i k => -f i k) hD hμ hf).congr (fun i => ?_)
  have p : Penalty (f i) := by
    simpa only [hD.apply_pair f] using
      (hf.onExtend hD).pull (hD.pair i) (pair_at hD i)
  simpa using reval_sub (μ i) (f := fun _ => 0) (legal_fun fun W _ _ => legal_auto _ W) p.legal

theorem reval_twoway (hD : IsInternal D) (hμ : Boxed μ)
    (hf : UnderBox D f (fun _ => TwoWay)) :
    TwoWay (fun i => reval (μ i) (f i)) := by
  exact ⟨reval_reward hD hμ (fun J r e k h => (hf J r e k h).1),
    reval_penalty hD hμ (fun J r e k h => (hf J r e k h).2)⟩

variable {P : ∀ i, HDist (D i)} {s : ∀ i, HFinset (D i)}

theorem measure_boxed (hD : IsInternal D) (hP : Boxed P) :
    Boxed (fun i => HDist.measure (P i)) := by
  obtain ⟨d,rfl⟩ := hD
  obtain ⟨c,b,rfl⟩ := hP.sections
  obtain ⟨j,A,a⟩ := exists_rep_hy I
  obtain ⟨p,T,h⟩ := (rep_arr a (rep_std _ (Type v))).exists_rep d
  have a := a.reidx p
  have u := opack_rep I (fixed (Type v)) (fun i => HDist (ieval d i)) _ _
    (fun n i => FProb (T n i)) a (rep_std _ (Type v))
    (fun _ z _ hi => rep_hDist (rep_ieval (a.reidx z) (rep_std _ (Type v)) (h.reidx z) hi))
  obtain ⟨q,C,t⟩ := (rep_darr a u).exists_rep c
  have a := a.reidx q
  have h := h.reidx q
  unfold Boxed
  refine prove_internal a (rep_std _ GermKit.D.{v})
    (fun n i => GermKit.D.mk _ ((C n i).toFMeasure)) ?_
  intro i z X hx
  have a := a.reidx z
  have l := rep_ieval a (rep_std _ (Type v)) (h.reidx z) hx
  have m := sec_rep b a ((u.reidx q).reidx z) (rep_hDist l) (t.reidx z) hx
  exact rep_ibox (rep_hMeasure l) (HDist.rep_measure l m)

theorem count_boxed (hD : IsInternal D) (hs : Boxed s) :
    Boxed (fun i => count (s i)) := by
  obtain ⟨d,rfl⟩ := hD
  obtain ⟨c,b,rfl⟩ := hs.sections
  obtain ⟨j,A,a⟩ := exists_rep_hy I
  obtain ⟨p,T,h⟩ := (rep_arr a (rep_std _ (Type v))).exists_rep d
  have a := a.reidx p
  have u := opack_rep I (fixed (Type v)) (fun i => HFinset (ieval d i)) _ _
    (fun n i => Finset (T n i)) a (rep_std _ (Type v))
    (fun _ z _ hi => rep_hFinset (rep_ieval (a.reidx z) (rep_std _ (Type v)) (h.reidx z) hi))
  obtain ⟨q,C,t⟩ := (rep_darr a u).exists_rep c
  have a := a.reidx q
  have h := h.reidx q
  unfold Boxed
  refine prove_internal a (rep_std _ GermKit.D.{v})
    (fun n i => GermKit.D.mk _ (FMeasure.count (C n i))) ?_
  intro i z X hx
  have a := a.reidx z
  have l := rep_ieval a (rep_std _ (Type v)) (h.reidx z) hx
  have m := sec_rep b a ((u.reidx q).reidx z) (rep_hFinset l) (t.reidx z) hx
  exact rep_ibox (rep_hMeasure l) (rep_count l m)

theorem univ_boxed [∀ i, HFinite (D i)] (hD : IsInternal D) :
    Boxed (fun i => HFinset.univ (D i)) := by
  obtain ⟨d,rfl⟩ := hD
  obtain ⟨j,A,a⟩ := exists_rep_hy I
  obtain ⟨p,T,h⟩ := (rep_arr a (rep_std _ (Type v))).exists_rep d
  have a := a.reidx p
  have e := (tr_all I _ (fun i => IsHFinite (ieval d i)) (fun n i => Finite (T n i)) a
    (fun _ z _ hi => rep_finite (rep_ieval (a.reidx z) (rep_std _ (Type v)) (h.reidx z) hi))).mp
      (fun i => (inferInstance : HFinite (ieval d i)).out)
  obtain ⟨q,_,w⟩ := reindex_of_eventually e
  have a := a.reidx q
  have h := h.reidx q
  unfold Boxed
  refine prove_internal a (rep_std _ GermKit.D.{v})
    (fun n i => letI := w n i
                letI := Fintype.ofFinite (T (q n) i)
                GermKit.D.mk _ (Finset.univ : Finset (T (q n) i))) ?_
  intro i z X hx
  have l := rep_ieval (a.reidx z) (rep_std _ (Type v)) (h.reidx z) hx
  exact rep_ibox (rep_hFinset l) (HFinset.rep_allS l (inferInstance : HFinite (ieval d i)).out
    (fun n => w (z n) (X n)))

theorem rexpect_global [∀ i, SlimSupport (HDist.measure (P i))]
    (hD : IsInternal D) (hP : Boxed P)
    (hf : UnderBox D f (fun _ => Global)) :
    Global (fun i => rexpect (P i) (f i)) :=
  reval_global hD (measure_boxed hD hP) hf

theorem sumOn_global [∀ i, G.Light (s i)]
    (hD : IsInternal D) (hs : Boxed s)
    (hf : UnderBox D f (fun _ => Global)) :
    Global (fun i => G.sumOn (s i) (f i)) :=
  have : ∀ i, SlimSupport (count (s i)) := fun i => G.count_slim (s i)
  reval_global hD (count_boxed hD hs) hf

theorem sum_global [∀ i, G.Small (D i)]
    (hD : IsInternal D)
    (hf : UnderBox D f (fun _ => Global)) :
    Global (fun i => G.sum (f i)) :=
  have : ∀ i, HFinite (D i) := fun _ => G.small_hFinite _
  sumOn_global hD (univ_boxed hD) hf

theorem rexpect_reward [∀ i, SlimSupport (HDist.measure (P i))]
    (hD : IsInternal D) (hP : Boxed P)
    (hf : UnderBox D f (fun _ => Reward)) :
    Reward (fun i => rexpect (P i) (f i)) :=
  reval_reward hD (measure_boxed hD hP) hf

theorem sumOn_reward [∀ i, G.Light (s i)]
    (hD : IsInternal D) (hs : Boxed s)
    (hf : UnderBox D f (fun _ => Reward)) :
    Reward (fun i => G.sumOn (s i) (f i)) :=
  have : ∀ i, SlimSupport (count (s i)) := fun i => G.count_slim (s i)
  reval_reward hD (count_boxed hD hs) hf

theorem sum_reward [∀ i, G.Small (D i)]
    (hD : IsInternal D)
    (hf : UnderBox D f (fun _ => Reward)) :
    Reward (fun i => G.sum (f i)) :=
  have : ∀ i, HFinite (D i) := fun _ => G.small_hFinite _
  sumOn_reward hD (univ_boxed hD) hf

theorem rexpect_penalty [∀ i, SlimSupport (HDist.measure (P i))]
    (hD : IsInternal D) (hP : Boxed P)
    (hf : UnderBox D f (fun _ => Penalty)) :
    Penalty (fun i => rexpect (P i) (f i)) :=
  reval_penalty hD (measure_boxed hD hP) hf

theorem sumOn_penalty [∀ i, G.Light (s i)]
    (hD : IsInternal D) (hs : Boxed s)
    (hf : UnderBox D f (fun _ => Penalty)) :
    Penalty (fun i => G.sumOn (s i) (f i)) :=
  have : ∀ i, SlimSupport (count (s i)) := fun i => G.count_slim (s i)
  reval_penalty hD (count_boxed hD hs) hf

theorem sum_penalty [∀ i, G.Small (D i)]
    (hD : IsInternal D)
    (hf : UnderBox D f (fun _ => Penalty)) :
    Penalty (fun i => G.sum (f i)) :=
  have : ∀ i, HFinite (D i) := fun _ => G.small_hFinite _
  sumOn_penalty hD (univ_boxed hD) hf

theorem rexpect_twoway [∀ i, SlimSupport (HDist.measure (P i))]
    (hD : IsInternal D) (hP : Boxed P)
    (hf : UnderBox D f (fun _ => TwoWay)) :
    TwoWay (fun i => rexpect (P i) (f i)) :=
  reval_twoway hD (measure_boxed hD hP) hf

theorem sumOn_twoway [∀ i, G.Light (s i)]
    (hD : IsInternal D) (hs : Boxed s)
    (hf : UnderBox D f (fun _ => TwoWay)) :
    TwoWay (fun i => G.sumOn (s i) (f i)) :=
  have : ∀ i, SlimSupport (count (s i)) := fun i => G.count_slim (s i)
  reval_twoway hD (count_boxed hD hs) hf

theorem sum_twoway [∀ i, G.Small (D i)]
    (hD : IsInternal D)
    (hf : UnderBox D f (fun _ => TwoWay)) :
    TwoWay (fun i => G.sum (f i)) :=
  have : ∀ i, HFinite (D i) := fun _ => G.small_hFinite _
  sumOn_twoway hD (univ_boxed hD) hf
end RichRules
end OAI.NumberTheory.RankCircuits.NSA
end
end

-- OAI.NumberTheory.RankCircuits.Rich.Tactic
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA
end OAI.NumberTheory.RankCircuits.NSA
end
end

-- OAI.NumberTheory.RankCircuits.Rich.Hoist
section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u

theorem hoistAux {I : Obj} {α β : I → Sort u} {x : ∀ i, α i} {y : ∀ i, β i}
    (h : ∀ i, x i ≍ y i) : x ≍ y :=
  Function.hfunext rfl (by rintro i _ e; obtain rfl := eq_of_heq e; exact h i)

example {I : Obj} (D : I → Obj) (x : ∀ i, D i) (h : Petit D) (hx : Petit x) :
    Nonempty (∀ i, Subtype (· = x i)) := by
  exact ⟨fun _ => ⟨_,rfl⟩⟩

theorem Knotted.proofs {I : Obj} {p : I → Prop} (x : ∀ i, p i) :
    Knotted x := OnKernel.all fun _ _ => proof_irrel_heq ..

end OAI.NumberTheory.RankCircuits.NSA
end

-- OAI.NumberTheory.RankCircuits.Flags.Arena
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA

variable {g : Scale}

structure Arena.Joint {P : Type 1} [Lattice P] [Add P] [SMul g.R P]
    (mass : g.R) (const : g.R → P) (pair : P → P → g.R) (X Y : P) where
  Rep : P → (g.R → g.R → g.R) → Prop
  Stat : g.R → (g.R → g.R → g.R) → Prop
  AE : (g.R → g.R → Prop) → Prop
  of_all {p} : (∀ x y, p x y) → AE p
  mp {p q} : AE p → AE (fun x y => p x y → q x y) → AE q
  rep_X : Rep X (fun x _ => x)
  rep_Y : Rep Y (fun _ y => y)
  rep_const (t) : Rep (const t) (fun _ _ => t)
  rep_inf {Z f U k} : Rep Z f → Rep U k → Rep (Z ⊓ U) (fun x y => min (f x y) (k x y))
  rep_sup {Z f U k} : Rep Z f → Rep U k → Rep (Z ⊔ U) (fun x y => max (f x y) (k x y))
  rep_add {Z f U k} : Rep Z f → Rep U k → Rep (Z + U) (fun x y => f x y + k x y)
  rep_smul (t) {Z f} : Rep Z f → Rep (t • Z) (fun x y => max t 0 * f x y)
  rep_le {Z f U k} : Rep Z f → Rep U k → (Z ≤ U ↔ AE (fun x y => f x y ≤ k x y))
  stat_pair {Z f U k} : Rep Z f → Rep U k → Stat (pair Z U) (fun x y => f x y * k x y)
  stat_mass : Stat mass (fun _ _ => 1)
  stat_add {a f b k} : Stat a f → Stat b k → Stat (a+b) (fun x y => f x y + k x y)
  stat_mul (a) {b k} : Stat b k → Stat (a*b) (fun x y => a * k x y)
  stat_le {a f b k} : Stat a f → Stat b k → AE (fun x y => f x y ≤ k x y) → a ≤ b
  strict {a f b k} : Stat a f → Stat b k → AE (fun x y => f x y ≤ k x y) →
    b ≤ a → AE (fun x y => f x y = k x y)

structure Arena (g : Scale) where
  Obj : Type 1
  Pt : Obj → Type 1
  objSpace : Space.{2}
  ptSpace : Space.{2}
  [lawObj : Law Obj objSpace]
  [lawPt : ∀ V, Law (Pt V) ptSpace]
  [allObj : AllLegal Obj]
  [allPt : ∀ V, AllLegal (Pt V)]
  [lattice : ∀ V, Lattice (Pt V)]
  [add : ∀ V, Add (Pt V)]
  [smul : ∀ V, SMul g.R (Pt V)]
  weight : Obj → g.R
  constant : ∀ V, g.R → Pt V
  pairing : ∀ {V}, Pt V → Pt V → g.R
  legal_weight : Legal weight
  legal_constant : Legal constant
  legal_pairing : Legal (@pairing)
  legal_sup : Legal (fun V (X Y : Pt V) => X ⊔ Y)
  legal_inf : Legal (fun V (X Y : Pt V) => X ⊓ Y)
  legal_add : Legal (fun V (X Y : Pt V) => X + Y)
  legal_smul : Legal (fun V (a : g.R) (X : Pt V) => a • X)
  joint_nonempty {V} (X Y : Pt V) :
    Nonempty (Arena.Joint (weight V) (constant V) pairing X Y)
  /-- Addition preserves both inequalities. -/ add_mono {V} {X Y Z U : Pt V} : X ≤ Y → Z ≤ U → X + Z ≤ Y + U
  superadd {V} (X Y Z : Pt V) :
    pairing X Z + pairing Y Z ≤ pairing (X + Y) Z
  sort_mono {V} (X Y Z U : Pt V) :
    pairing X Y + pairing Z U ≤
      pairing (X ⊓ Z) (Y ⊓ U) + pairing (X ⊔ Z) (Y ⊔ U)
  bounded {I : Probe} {V : I → Obj} {X : ∀ i, Pt (V i)} :
    Legal V → Legal X → ∃ b, 0 ≤ b ∧ ∀ i,
      constant _ (-b) ≤ X i ∧ X i ≤ constant _ b

  rSpace : RSpace.{1}
  [rLaw : ∀ V, RLaw (Pt V) rSpace]
  petit_ambient {I : NSA.Obj.{3}} {v : I → Obj} {x : ∀ i, Pt (v i)} :
    Richly x → Petit v
  rich_petit {I : NSA.Obj.{3}} {v : I → Obj} {x : ∀ i, Pt (v i)} :
    Petit v → Petit x → Richly x
  rich_add {I : NSA.Obj.{3}} {v : I → Obj} {x y : ∀ i, Pt (v i)} :
    Richly x → Richly y → Richly (fun i => x i + y i)
  rich_inf {I : NSA.Obj.{3}} {v : I → Obj} {x y : ∀ i, Pt (v i)} :
    Richly x → Richly y → Richly (fun i => x i ⊓ y i)
  rich_sup {I : NSA.Obj.{3}} {v : I → Obj} {x y : ∀ i, Pt (v i)} :
    Richly x → Richly y → Richly (fun i => x i ⊔ y i)
  rich_smul {I : NSA.Obj.{3}} {v : I → Obj} {x : ∀ i, Pt (v i)} {a : I → g.R} :
    Petit a → Richly x → Richly (fun i => a i • x i)
  twoway_pairing {I : NSA.Obj.{3}} {v : I → Obj} {x y : ∀ i, Pt (v i)} :
    Richly x → Richly y → TwoWay (fun i => pairing (x i) (y i))

namespace Arena
instance instObjLaw (A : Arena g) : Law A.Obj A.objSpace := A.lawObj
instance instPtLaw (A : Arena g) (V : A.Obj) : Law (A.Pt V) A.ptSpace := A.lawPt V
instance instObjAll (A : Arena g) : AllLegal A.Obj := A.allObj
instance instPtAll (A : Arena g) (V : A.Obj) : AllLegal (A.Pt V) := A.allPt V
instance instLattice (A : Arena g) (V : A.Obj) : Lattice (A.Pt V) := A.lattice V
instance instAdd (A : Arena g) (V : A.Obj) : Add (A.Pt V) := A.add V
instance instSmul (A : Arena g) (V : A.Obj) : SMul g.R (A.Pt V) := A.smul V
instance instRichLaw (A : Arena g) (V : A.Obj) : RLaw (A.Pt V) A.rSpace := A.rLaw V

namespace Obj
export Arena (Pt)
variable {A : Arena g} (V : A.Obj)

def mass := A.weight V

def const (a : g.R) : V.Pt := A.constant V a

theorem legal_mass : Legal (mass (A := A)) := A.legal_weight

theorem legal_const : Legal (const (A := A)) := A.legal_constant

end Obj

namespace Pt

variable {A : Arena g} {V : A.Obj} (X Y : V.Pt)

instance : Zero V.Pt := ⟨V.const 0⟩
instance : Inhabited V.Pt := ⟨0⟩

def pair := A.pairing X Y
def tr := X.pair (V.const 1)

def box (a : g.R) : Prop := V.const (-a) ≤ X ∧ X ≤ V.const a

def shift (a : g.R) := X + V.const a

def clip (b : g.R) := (X ⊔ V.const (-b)) ⊓ V.const b

def seg (t : g.R) := (1 - min (max t 0) 1) • X + min (max t 0) 1 • Y

def d := (X.pair X + Y.pair Y - 2 * X.pair Y).sqrt

def norm := X.d 0

def owe (a : g.R) := (X.shift a ⊔ Y).tr - Y.tr

def tail (a : g.R) := (X.shift a ⊔ Y).d Y

def d₁ := X.owe Y 0 + Y.owe X 0

theorem legal_zero : Legal (fun V : A.Obj => (0 : V.Pt)) := by
  change Legal (fun V : A.Obj => V.const 0)
  exact legal_fun fun W _ v => (A.legal_constant.map v).app (legal_auto 0 W)

theorem legal_pair : Legal (@pair _ A) := A.legal_pairing
theorem legal_tr : Legal (@tr _ A) :=
  legal_fun fun W _ v => plot_fun fun W r0 _ x =>
    (((legal_pair.map (v.reindex r0)).app x).app ((A.legal_constant.map (v.reindex r0)).app (legal_auto (1 : g.R) W)))
theorem legal_shift : Legal (@shift _ A) :=
  legal_fun fun W _ v => plot_fun fun W r0 _ x => plot_fun fun W r1 _ t =>
    (((A.legal_add.map ((v.reindex r0).reindex r1)).app (x.reindex r1)).app ((A.legal_constant.map ((v.reindex r0).reindex r1)).app t))
theorem legal_clip : Legal (@clip _ A) :=
  legal_fun fun W _ v => plot_fun fun W r0 _ x => plot_fun fun W r1 _ t =>
    (((A.legal_inf.map ((v.reindex r0).reindex r1)).app (((A.legal_sup.map ((v.reindex r0).reindex r1)).app (x.reindex r1)).app ((A.legal_constant.map ((v.reindex r0).reindex r1)).app (Scale.legal_neg.map t)))).app ((A.legal_constant.map ((v.reindex r0).reindex r1)).app t))
theorem legal_seg : Legal (@seg _ A) :=
  legal_fun fun W _ v => plot_fun fun W r0 _ x => plot_fun fun W r1 _ y => plot_fun fun W r2 _ t =>
    (((A.legal_add.map (((v.reindex r0).reindex r1).reindex r2)).app (((A.legal_smul.map (((v.reindex r0).reindex r1).reindex r2)).app ((Scale.legal_sub.map (legal_auto (1 : g.R) W)).app ((Scale.legal_min.map ((Scale.legal_max.map t).app (legal_auto (0 : g.R) W))).app (legal_auto (1 : g.R) W)))).app ((x.reindex r1).reindex r2))).app (((A.legal_smul.map (((v.reindex r0).reindex r1).reindex r2)).app ((Scale.legal_min.map ((Scale.legal_max.map t).app (legal_auto (0 : g.R) W))).app (legal_auto (1 : g.R) W))).app (y.reindex r2)))
theorem legal_d : Legal (@d _ A) :=
  legal_fun fun W _ v => plot_fun fun W r0 _ x => plot_fun fun W r1 _ y =>
    (Scale.legal_sqrt.map ((Scale.legal_sub.map ((Scale.legal_add.map (((legal_pair.map ((v.reindex r0).reindex r1)).app (x.reindex r1)).app (x.reindex r1))).app (((legal_pair.map ((v.reindex r0).reindex r1)).app y).app y))).app ((Scale.legal_mul.map (legal_auto (2 : g.R) W)).app (((legal_pair.map ((v.reindex r0).reindex r1)).app (x.reindex r1)).app y))))
theorem legal_norm : Legal (@norm _ A) :=
  legal_fun fun W _ v => plot_fun fun W r0 _ x =>
    (((legal_d.map (v.reindex r0)).app x).app (legal_zero.map (v.reindex r0)))
theorem legal_owe : Legal (@owe _ A) :=
  legal_fun fun W _ v => plot_fun fun W r0 _ x => plot_fun fun W r1 _ y => plot_fun fun W r2 _ t =>
    ((Scale.legal_sub.map ((legal_tr.map (((v.reindex r0).reindex r1).reindex r2)).app (((A.legal_sup.map (((v.reindex r0).reindex r1).reindex r2)).app (((legal_shift.map (((v.reindex r0).reindex r1).reindex r2)).app ((x.reindex r1).reindex r2)).app t)).app (y.reindex r2)))).app ((legal_tr.map (((v.reindex r0).reindex r1).reindex r2)).app (y.reindex r2)))
theorem legal_tail : Legal (@tail _ A) :=
  legal_fun fun W _ v => plot_fun fun W r0 _ x => plot_fun fun W r1 _ y => plot_fun fun W r2 _ t =>
    (((legal_d.map (((v.reindex r0).reindex r1).reindex r2)).app (((A.legal_sup.map (((v.reindex r0).reindex r1).reindex r2)).app (((legal_shift.map (((v.reindex r0).reindex r1).reindex r2)).app ((x.reindex r1).reindex r2)).app t)).app (y.reindex r2))).app (y.reindex r2))
theorem legal_d₁ : Legal (@d₁ _ A) :=
  legal_fun fun W _ v => plot_fun fun W r0 _ x => plot_fun fun W r1 _ y =>
    ((Scale.legal_add.map ((((legal_owe.map ((v.reindex r0).reindex r1)).app (x.reindex r1)).app y).app (legal_auto (0 : g.R) W))).app ((((legal_owe.map ((v.reindex r0).reindex r1)).app y).app (x.reindex r1)).app (legal_auto (0 : g.R) W)))

theorem add_le_add_pt {X Y Z U : V.Pt} : X ≤ Y → Z ≤ U → X + Z ≤ Y + U := A.add_mono

theorem pair_superadd (Z : V.Pt) : X.pair Z + Y.pair Z ≤ (X + Y).pair Z :=
  A.superadd ..

theorem pair_sort (Z U : V.Pt) :
    X.pair Y + Z.pair U ≤ (X ⊓ Z).pair (Y ⊓ U) + (X ⊔ Z).pair (Y ⊔ U) :=
  A.sort_mono ..

theorem bounded {I : NSA.Obj} [Testable I] {v : I → A.Obj} {x : ∀ i, (v i).Pt}
    (lv : Legal v) (lx : Legal x) : ∃ b, 0 ≤ b ∧ ∀ i, (x i).box b := by
  obtain ⟨P,r,s,e⟩ := Testable.exists_retract (A := I)
  obtain ⟨b,p,h⟩ := A.bounded (V := fun i => v (r i)) (X := fun i => x (r i))
    (legal_fun fun _ _ t => lv.map ((legal_ieval_const r).map t))
    (legal_fun fun _ _ t => lx.map ((legal_ieval_const r).map t))
  exact ⟨b,p,fun i => by rw [← e i]; exact h _⟩

theorem exists_box : ∃ b, 0 ≤ b ∧ X.box b :=
  let ⟨b,p,h⟩ := A.bounded (I := Probe.solo) (V := fun _ => V) (X := fun _ => X)
    (legal_fun fun W _ _ => legal_auto V W) (legal_fun fun W _ _ => legal_auto X W)
  ⟨b,p,h (std .unit)⟩

abbrev Apt := Joint V.mass V.const pair X Y

def joint : Apt X Y := (A.joint_nonempty X Y).some

end Pt
end Arena
end OAI.NumberTheory.RankCircuits
end
end

-- OAI.NumberTheory.RankCircuits.Flags.Joint
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena.Joint

open NSA
variable {g : Scale} {A : Arena g} {V : A.Obj} {X Y : V.Pt} (j : X.Apt Y)
variable {Z U : V.Pt} {a b : g.R} {f k : g.R → g.R → g.R} {p q : g.R → g.R → Prop}

theorem ae_mono (h : j.AE p) (imp : ∀ x y, p x y → q x y) : j.AE q :=
  j.mp h (j.of_all imp)

theorem ae_and : j.AE (fun x y => p x y ∧ q x y) ↔ j.AE p ∧ j.AE q :=
  ⟨fun h => ⟨j.ae_mono h (fun _ _ => And.left), j.ae_mono h (fun _ _ => And.right)⟩,
    fun h => j.mp h.2 (j.ae_mono h.1 (fun _ _ => And.intro))⟩

theorem rep_eq (hf : j.Rep Z f) (hk : j.Rep U k) :
    Z = U ↔ j.AE (fun x y => f x y = k x y) := by
  simp only [le_antisymm_iff,j.ae_and,j.rep_le hf hk,j.rep_le hk hf]

theorem rep_box (a : g.R) (hf : j.Rep Z f) :
    Z.box a ↔ j.AE (fun x y => |f x y| ≤ a) := by
  simp only [Pt.box,abs_le,j.ae_and,j.rep_le (j.rep_const _) hf,j.rep_le hf (j.rep_const _)]

theorem rep_zero : j.Rep 0 (fun _ _ => 0) := j.rep_const _

theorem rep_shift (a : g.R) (hf : j.Rep Z f) :
    j.Rep (Z.shift a) (fun x y => f x y + a) :=
  j.rep_add hf (j.rep_const a)

theorem rep_clip (a : g.R) (hf : j.Rep Z f) :
    j.Rep (Z.clip a) (fun x y => min (max (f x y) (-a)) a) :=
  j.rep_inf (j.rep_sup hf (j.rep_const _)) (j.rep_const _)

theorem rep_seg (t : g.R) (hf : j.Rep Z f) (hk : j.Rep U k) :
    j.Rep (Z.seg U t) (fun x y =>
      (1 - min (max t 0) 1) * f x y + min (max t 0) 1 * k x y) := by
  let s := min (max t 0) 1
  have pos : 0 ≤ s := le_min (le_max_right ..) zero_le_one
  have aux := j.rep_add (j.rep_smul (1-s) hf) (j.rep_smul s hk)
  rw [max_eq_left pos,max_eq_left (sub_nonneg.mpr (min_le_right ..))] at aux
  exact aux

theorem stat_eq (hf : j.Stat a f) (hk : j.Stat b k)
    (h : j.AE (fun x y => f x y = k x y)) : a = b :=
  (j.stat_le hf hk (j.ae_mono h (fun _ _ => Eq.le))).antisymm
    (j.stat_le hk hf (j.ae_mono h (fun _ _ => Eq.ge)))

theorem stat_zero : j.Stat 0 (fun _ _ => 0) := by
  simpa using j.stat_mul 0 j.stat_mass

theorem stat_const (m : V.mass = 1) (t : g.R) : j.Stat t (fun _ _ => t) := by
  simpa only [m,mul_one] using j.stat_mul t j.stat_mass

theorem stat_mul_right (b : g.R) (hf : j.Stat a f) :
    j.Stat (a*b) (fun x y => f x y * b) := by
  simpa only [mul_comm b] using j.stat_mul b hf

theorem stat_div (b : g.R) (hf : j.Stat a f) :
    j.Stat (a/b) (fun x y => f x y / b) := by
  simpa only [div_eq_mul_inv] using j.stat_mul_right b⁻¹ hf

theorem stat_neg (hf : j.Stat a f) : j.Stat (-a) (fun x y => -f x y) := by
  simpa using j.stat_mul (-1) hf

theorem stat_sub (hf : j.Stat a f) (hk : j.Stat b k) :
    j.Stat (a-b) (fun x y => f x y - k x y) := by
  simpa only [sub_eq_add_neg] using j.stat_add hf (j.stat_neg hk)

theorem stat_tr (hf : j.Rep Z f) : j.Stat Z.tr f := by
  simpa only [mul_one,Pt.tr] using j.stat_pair hf (j.rep_const 1)

theorem stat_d (hf : j.Rep Z f) (hk : j.Rep U k) :
    j.Stat (Z.d U ^ 2) (fun x y => (f x y - k x y)^2) := by
  let a := Z.pair Z + U.pair U - 2 * Z.pair U
  have s : j.Stat a (fun x y => (f x y - k x y)^2) := by
    have := j.stat_sub (j.stat_add (j.stat_pair hf hf) (j.stat_pair hk hk))
      (j.stat_mul 2 (j.stat_pair hf hk))
    convert this using 1
    ext
    ring
  have n := j.stat_le j.stat_zero s (j.of_all (fun _ _ => sq_nonneg _))
  change j.Stat (a.sqrt ^ 2) _
  rwa [a.sqrt_props.2,max_eq_left n]

theorem stat_norm (hf : j.Rep Z f) :
    j.Stat (Z.norm ^ 2) (fun x y => f x y ^ 2) := by
  simpa only [sub_zero,Pt.norm] using j.stat_d hf j.rep_zero

private theorem hinge (x y a : g.R) :
    max (x+a) y - y = max (x-y+a) 0 := by
  by_cases h : x+a ≤ y
  · rw [max_eq_right h,max_eq_right (by linarith : x-y+a ≤ 0),sub_self]
  · rw [max_eq_left (le_of_not_ge h),max_eq_left (by linarith : 0 ≤ x-y+a)]; ring

theorem stat_owe (a : g.R) (hf : j.Rep Z f) (hk : j.Rep U k) :
    j.Stat (Z.owe U a) (fun x y => max (f x y - k x y + a) 0) := by
  simpa only [hinge,Pt.owe] using
    j.stat_sub (j.stat_tr (j.rep_sup (j.rep_shift a hf) hk)) (j.stat_tr hk)

theorem stat_tail (a : g.R) (hf : j.Rep Z f) (hk : j.Rep U k) :
    j.Stat (Z.tail U a ^ 2) (fun x y => max (f x y - k x y + a) 0 ^ 2) := by
  simpa only [hinge,Pt.tail] using j.stat_d (j.rep_sup (j.rep_shift a hf) hk) hk

theorem stat_d₁ (hf : j.Rep Z f) (hk : j.Rep U k) :
    j.Stat (Z.d₁ U) (fun x y => |f x y - k x y|) := by
  unfold Pt.d₁
  convert j.stat_add (j.stat_owe 0 hf hk) (j.stat_owe 0 hk hf) using 1
  funext x y
  simp only [add_zero]
  rcases le_total (f x y) (k x y) with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),max_eq_right (sub_nonpos.mpr h),
      max_eq_left (sub_nonneg.mpr h)]; ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h),max_eq_left (sub_nonneg.mpr h),
      max_eq_right (sub_nonpos.mpr h)]; ring

end OAI.NumberTheory.RankCircuits.Arena.Joint
end
end

-- OAI.NumberTheory.RankCircuits.Flags.Flat
section

namespace OAI.NumberTheory.RankCircuits
namespace Arena.Joint

open NSA
variable {g : Scale} {A : Arena g} {V : A.Obj} {X Y : V.Pt} (j : X.Apt Y)

theorem peel (q : g.R → g.R → Prop) {p} (hp : j.AE p) :
    j.AE (fun x y => p x y → q x y) → j.AE q :=
  j.mp hp

theorem last (q : g.R → g.R → Prop) :
    (∀ x y, q x y) → j.AE q :=
  j.of_all

theorem scalarLE {a f b k} (hf : j.Stat a f) (hk : j.Stat b k) (h : a ≤ b) :
    j.AE (fun x y => k x y ≤ f x y) → j.AE (fun x y => f x y = k x y) :=
  fun gt => j.ae_mono (j.strict hk hf gt h) (fun _ _ => Eq.symm)

theorem scalarEq {a f b k} (hf : j.Stat a f) (hk : j.Stat b k) (h : a = b) :
    j.AE (fun x y => k x y ≤ f x y) → j.AE (fun x y => f x y = k x y) :=
  j.scalarLE hf hk h.le

end Arena.Joint

end OAI.NumberTheory.RankCircuits
end
