import Mathlib.Tactic.Abel
import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.Index
import Conjectures.LanglandsBridges.OrthogonalInertDescentBothWittCases.Spherical
import Conjectures.LanglandsBridges.OrthogonalInertDescentBothWittCases.Witt
import Conjectures.LanglandsBridges.OrthogonalInertDescentBothWittCases.Flags

/- 标架的传递性、字符核中的旗标及抛物子群的权重。 -/

namespace LiuInert

noncomputable section
namespace Inert

variable {n : ℕ}

def first (i : Fin n) : J n := ⟨2*i.val,by omega⟩
def skip (i : Fin (n-1)) : Fin n := ⟨i.val,by omega⟩
def nextP (i : Fin (n-1)) : Fin n := ⟨i.val+1,by omega⟩

theorem first_skip (i : Fin (n-1)) : first (skip i) = lft i := rfl
theorem first_last (hn : 2 ≤ n) : first (lastP hn) = lo hn := by
  apply Fin.ext;dsimp [first,lastP,lo];omega

theorem fin_cases (hn : 2 ≤ n) (i : Fin n) : (∃ j : Fin (n-1),i=skip j) ∨ i=lastP hn := by
  by_cases h : i.val < n-1
  · exact Or.inl ⟨⟨i.val,h⟩,rfl⟩
  right;apply Fin.ext;dsimp [lastP];omega

def wBase (hn : 2 ≤ n) (l : J n) : I n :=
  if h : l.val<n then f (first ⟨l.val,h⟩)
  else if h' : l.val+1<2*n then e (rgt (n:=n) ⟨l.val-n,by omega⟩) else e (hi hn)

def wBoth (hn : 2 ≤ n) : I n → I n :=
  Sum.elim (wBase hn) (Sum.elim (fun l => bar (wBase hn l)) (fun _ => z))

theorem wpre (hn : 2 ≤ n) (i : Fin n) : wBoth hn (e (pre i)) = f (first i) :=
  dite_eq_left i.isLt

theorem wtail (hn : 2 ≤ n) (i : Fin (n-1)) : wBoth hn (e (tail i)) = e (rgt i) := by
  change wBase hn (tail i) = _
  rw [wBase,dite_eq_right (by dsimp [tail];omega),dite_eq_left (by dsimp [tail];omega)]
  congr 2
  apply Fin.ext
  dsimp [tail];omega

theorem whi (hn : 2 ≤ n) : wBoth hn (e (hi hn)) = e (hi hn) := by
  change wBase hn (hi hn) = _
  rw [wBase,dite_eq_right (by dsimp [hi];omega),dite_eq_right (by dsimp [hi];omega)]

theorem wbar (hn : 2 ≤ n) (l : I n) : wBoth hn (bar l) = bar (wBoth hn l) := by
  rcases l with l|l|⟨⟩
  · rfl
  · exact (bar_bar _).symm
  rfl

theorem wSurj (hn : 2 ≤ n) : Function.Surjective (wBoth hn) := by
  have he (i : J n) : ∃ l, wBoth hn l = e i := by
    rcases jcases hn i with ⟨j,rfl|rfl⟩|rfl|rfl
    · exact ⟨bar (e (pre (skip j))),by rw [wbar,wpre,first_skip];rfl⟩
    · exact ⟨e (tail j),wtail hn j⟩
    · exact ⟨bar (e (pre (lastP hn))),by rw [wbar,wpre,first_last];rfl⟩
    exact ⟨e (hi hn),whi hn⟩
  rintro (i|i|⟨⟩)
  · exact he i
  · obtain ⟨l,hl⟩ := he i
    exact ⟨bar l,by rw [wbar,hl];rfl⟩
  exact ⟨z,rfl⟩

def wStd (hn : 2 ≤ n) : Equiv.Perm (I n) :=
  Equiv.ofBijective (wBoth hn) (Finite.surjective_iff_bijective.mp (wSurj hn))

theorem signed_std (hn : 2 ≤ n) : Signed (wStd hn) := wbar hn

theorem level_first (i : Fin n) : level n (e (first i)) = i.val := by
  change blockN (first i) = _
  unfold blockN first
  dsimp;split <;> omega

theorem level_bar (i : I n) : level n (bar i) = 2*n-level n i := by
  have := level_axis n i
  omega

theorem level_w (hn : 2 ≤ n) : level n ∘ wStd hn = τ n := by
  have he (i : J n) : level n (wBoth hn (e i)) = τ n (e i) := by
    rcases pt_cases hn i with ⟨j,rfl⟩|⟨j,rfl⟩|rfl
    · rw [wpre,tau_pre]
      exact (level_bar (e (first j))).trans (by rw [level_first])
    · rw [wtail,level_r,tau_tail]
    rw [whi,level_hi,tau_hi]
  funext l
  rcases l with i|i|⟨⟩
  · exact he i
  · change level n (wBoth hn (bar (e i))) = τ n (bar (e i))
    rw [wbar,level_bar,he]
    have := tau_axis n (e i)
    omega
  rfl

theorem wStd_pre (hn : 2 ≤ n) (i : Fin n) : wStd hn (e (pre i)) = f (first i) := wpre hn i
theorem wStd_tail (hn : 2 ≤ n) (j : Fin (n-1)) : wStd hn (e (tail j)) = e (rgt j) := wtail hn j
theorem wStd_hi (hn : 2 ≤ n) : wStd hn (e (hi hn)) = e (hi hn) := whi hn

end Inert
end

noncomputable section
namespace IW
open Inert

variable {n : ℕ}

theorem level_swap (x y : Fin n → I n)
    (hx : ∀ i, level n (x i) = i.val) (hy : ∀ i, level n (y i) = i.val) :
    ∃ u : Equiv.Perm (I n), Signed u ∧ (∀ i, level n (u i) = level n i) ∧
      ∀ i, u (x i) = y i := by
  let t : ℕ → Equiv.Perm (I n) := fun r =>
    if h : r < n then Equiv.swap (x ⟨r,h⟩) (y ⟨r,h⟩) else 1
  have ht (r : ℕ) (i : I n) : level n (t r i) = level n i := by
    unfold t
    split
    · rw [Equiv.swap_apply_def]
      split
      · subst i
        rw [hx,hy]
      split
      · subst i
        rw [hx,hy]
      rfl
    rfl
  have ht' (r : ℕ) (i : I n) : t r (t r i) = i := by
    unfold t
    split
    · exact Equiv.swap_apply_self _ _ _
    rfl
  let u : I n → I n := fun i =>
    if level n i < n then t (level n i) i else bar (t (level n (bar i)) (bar i))
  have hu (i) : level n (u i) = level n i := by
    unfold u
    split
    · exact ht _ _
    rw [level_bar,ht,level_bar]
    have := level_axis n i
    omega
  have hi : Function.Involutive u := by
    intro i
    change (if level n (u i) < n then t (level n (u i)) (u i)
      else bar (t (level n (bar (u i))) (bar (u i)))) = i
    rw [hu i,level_bar,hu i,← level_bar]
    by_cases h : level n i < n
    · rw [ite_eq_left h,show u i = t (level n i) i from ite_eq_left h,ht']
    rw [ite_eq_right h,show u i = bar (t (level n (bar i)) (bar i)) from ite_eq_right h,
      bar_bar,ht',bar_bar]
  refine ⟨Equiv.ofBijective u hi.bijective,?_,hu,?_⟩
  · intro i
    change u (bar i) = bar (u i)
    have he := level_axis n i
    rcases lt_trichotomy (level n i) n with h|h|h
    · unfold u
      rw [ite_eq_left h,ite_eq_right (show ¬level n (bar i) < n by omega),bar_bar]
    · have hi' : level n (bar i) = n := by omega
      unfold u
      simp only [bar_bar,h,hi',lt_self_iff_false,ite_false,t,dite_eq_right (lt_irrefl n),
        Equiv.Perm.one_apply]
    unfold u
    rw [ite_eq_right h.not_gt,ite_eq_left (show level n (bar i) < n by omega),bar_bar]
  intro i
  change u (x i) = y i
  unfold u
  rw [hx,ite_eq_left i.isLt]
  unfold t
  rw [dite_eq_left i.isLt]
  exact Equiv.swap_apply_left _ _

theorem align_perm (hn : 2 ≤ n) {w : Equiv.Perm (I n)} (hw : Signed w)
    (hp : ∀ i : Fin n, level n (w (e (pre i))) = 2*n-i.val) :
    ∃ u : Equiv.Perm (I n), Signed u ∧ (∀ i, level n (u i) = level n i) ∧
      ∀ i, lev n i ≠ n → u (wStd hn i) = w i := by
  have hx (i : Fin n) : level n (wStd hn (f (pre i))) = i.val := by
    exact (congrFun (level_w hn) (f (pre i))).trans (tau_pre_f i)
  have hy (i : Fin n) : level n (w (f (pre i))) = i.val := by
    have he : w (f (pre i)) = bar (w (e (pre i))) := hw (e (pre i))
    rw [he,level_bar,hp]
    omega
  obtain ⟨u,hu,hl,ht⟩ := level_swap _ _ hx hy
  refine ⟨u,hu,hl,?_⟩
  rintro (i|i|⟨⟩) hi
  · change lev n (e i) ≠ n at hi
    rcases pt_cases hn i with ⟨j,rfl⟩|⟨j,rfl⟩|rfl
    · change u (wStd hn (bar (f (pre j)))) = w (bar (f (pre j)))
      rw [signed_std hn,hu,ht,hw]
    · exact (hi (lev_tail j)).elim
    exact (hi (lev_hi hn)).elim
  · change lev n (f i) ≠ n at hi
    rcases pt_cases hn i with ⟨j,rfl⟩|⟨j,rfl⟩|rfl
    · exact ht j
    · exact (hi (lev_tail_f j)).elim
    exact (hi (lev_hi_f hn)).elim
  exact (hi rfl).elim

end IW
end

noncomputable section
namespace IW
open Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ}
    {g : G →* M k n} {r l r₀ : G} {w u w₀ : Equiv.Perm (I n)}

theorem par_rep (hl : MonoRep g u l) (he : ∀ i, level n (u i) = level n i) :
    Par g l := by
  intro i j hij
  obtain ⟨i,rfl⟩ := u.surjective i
  rw [hl.eval,ite_eq_right]
  rintro rfl
  exact hij.not_ge (he _).le

theorem diag_rep (hl : MonoRep g u l) (hr : MonoRep g w r) (hr₀ : MonoRep g w₀ r₀)
    (he : ∀ i, lev n i ≠ n → u (w₀ i) = w i) : Diag g ((l*r₀)⁻¹*r) := by
  intro i j hij
  have hn : i ≠ j := fun e => hij (congrArg _ e)
  have hp : u (w₀ i) ≠ w j := by
    intro h
    by_cases hi : lev n i = n
    · have hj : lev n j ≠ n := fun e => hij (hi.trans e.symm)
      exact hn (w₀.injective (u.injective (h.trans (he _ hj).symm)))
    exact hn (w.injective ((he _ hi).symm.trans h))
  obtain ⟨c,_,_,hc⟩ := hr j
  change (g r).mulVec (std j) = Pi.single (w j) c at hc
  rw [← mul_std (g ((l*r₀)⁻¹*r)) i j,mul_inv_rev,map_mul,map_mul,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
    hr₀.back,hl.back,hc,Pi.single_eq_of_ne hp,mul_zero,mul_zero]

theorem align (hn : 2 ≤ n) (hg : model g) {w : Equiv.Perm (I n)} (hw : Signed w)
    {r r₀ : G} (hr : MonoRep g w r) (hr₀ : MonoRep g (wStd hn) r₀)
    (hp : ∀ i : Fin n, level n (w (e (pre i))) = 2*n-i.val) :
    ∃ l d : G, Par g l ∧ Diag g d ∧ r = l*r₀*d := by
  obtain ⟨u,hu,he,hp'⟩ := align_perm hn hw hp
  obtain ⟨l,hl⟩ := represent g hg u hu
  exact ⟨l,(l*r₀)⁻¹*r,par_rep hl he,diag_rep hl hr hr₀ hp',(mul_inv_cancel_left _ _).symm⟩

end IW
end

noncomputable section
namespace IW
open Inert Module

variable {k : Type} [Field k] {n m : ℕ}
    {T : Submodule k (P k n)} {X : Fin m → P k n}

def Clean (T : Submodule k (P k n)) : Prop :=
  ∀ x ∈ T, Q x = 0 → (∀ y ∈ T, pol x y = 0) → x = 0

theorem clean_middle : Clean (middle k n) := by
  intro x hx hq hp
  have hs (i : I n) : pol (Pi.single i 1) x = 0 := by
    by_cases h : grade n n i = n
    · rw [pol_swap]
      apply hp
      refine (mid_eq _).mpr fun j hj => ?_
      have hne : j ≠ i := fun e => hj (e.symm ▸ h)
      exact Pi.single_eq_of_ne hne _
    exact orth_single h hx
  have he (i : J n) : x (e i) = 0 := by
    simpa [pol_eq,polar_apply,half,e,f,z,Pi.single_apply] using hs (f i)
  have hf (i : J n) : x (f i) = 0 := by
    simpa [pol_eq,polar_apply,half,e,f,z,Pi.single_apply] using hs (e i)
  have hz : x z = 0 := by simpa [Q,he] using hq
  funext i
  rcases i with j | j | ⟨⟩
  · exact he j
  · exact hf j
  exact hz

def pairing (T : Submodule k (P k n)) : P k n →ₗ[k] Dual k T :=
  T.subtype.dualMap.comp (polar half)

theorem clean_aniso (hc : Clean T) (hd : 2*m < finrank k T) (Y : Fin m → P k n) :
    ∃ b ∈ T, Q b ≠ 0 ∧ ∀ i, pol b (Y i) = 0 := by
  let R : T →ₗ[k] Vec k m := LinearMap.pi fun i => (polar half (Y i)).comp T.subtype
  let K := LinearMap.ker R
  have hr := R.finrank_range_add_finrank_ker
  have hle := (LinearMap.range R).finrank_le
  simp only [Vec,finrank_fintype_fun_eq_card,Fintype.card_fin] at hle
  have hd' : finrank k T < 2 * finrank k K := by
    have aux (a b d : ℕ) (h : a + b = d) (hl : a ≤ m) (hd : 2*m < d) :
        d < 2*b := by omega
    exact aux _ _ _ hr hle hd
  by_contra! h
  have hq (x : K) : Q x.val.val = 0 := by
    by_contra hx
    obtain ⟨i,hi⟩ := h x.val.val x.val.property hx
    apply hi
    rw [pol_eq,polar_swap]
    exact congrFun (LinearMap.mem_ker.mp x.property) i
  let l := (pairing T).comp (T.subtype.comp K.subtype)
  have hi : Function.Injective l := by
    intro a b hab
    apply sub_eq_zero.mp
    let x := a-b
    have hx : l x = 0 := (map_sub l a b).trans (sub_eq_zero.mpr hab)
    apply Subtype.ext
    apply Subtype.ext
    apply hc _ x.val.property (hq x)
    intro y hy
    rw [pol_eq]
    exact DFunLike.congr_fun hx ⟨y,hy⟩
  have hsub : LinearMap.range l ≤ K.dualAnnihilator := by
    rintro _ ⟨a,rfl⟩
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro y hy
    have hq' := hq (a+⟨y,hy⟩)
    change Q (a.val.val+y.val) = 0 at hq'
    rw [← half_diag,diag_add,half_diag,half_diag,hq a,hq ⟨y,hy⟩,zero_add,zero_add] at hq'
    exact hq'
  have hl := Submodule.finrank_mono hsub
  rw [LinearMap.finrank_range_of_inj hi] at hl
  have hh := Subspace.finrank_add_finrank_dualAnnihilator_eq K
  exact hd'.not_ge (by rw [← hh,two_mul];exact Nat.add_le_add_left hl _)

theorem sum_iso (hxq : ∀ i, Q (X i) = 0) (hxp : ∀ i j, pol (X i) (X j) = 0)
    (a : Fin m → k) : Q (Fintype.linearCombination k X a) = 0 := by
  let S (s : Finset (Fin m)) := ∑ i ∈ s, a i • X i
  have h (s : Finset (Fin m)) : Q (S s) = 0 ∧ ∀ j, pol (S s) (X j) = 0 := by
    induction s using Finset.induction_on with
    | empty => simp [S,Q,pol]
    | @insert i s hi ih =>
      have he : S (insert i s) = a i • X i + S s := Finset.sum_insert hi
      rw [he]
      constructor
      · rw [← half_diag,diag_add,half_diag,half_diag,← pol_eq,Q_smul,hxq,ih.1,
          pol_smul,pol_swap,ih.2]
        simp
      intro j
      rw [pol_add,pol_smul,hxp,ih.2,mul_zero,add_zero]
  exact (h Finset.univ).1

theorem clean_dual (hc : Clean T) (hx : ∀ i, X i ∈ T)
    (hi : LinearIndependent k X) (hxq : ∀ i, Q (X i) = 0)
    (hxp : ∀ i j, pol (X i) (X j) = 0) (i : Fin m) :
    ∃ a ∈ T, ∀ j, pol a (X j) = if i = j then 1 else 0 := by
  let E := Fintype.linearCombination k X
  have he : Function.Injective E := linearIndependent_iff_injective_fintypeLinearCombination.mp hi
  let l := (pairing T).comp E
  have hl : Function.Injective l := by
    apply (LinearMap.ker_eq_bot (f:=l)).mp
    apply le_bot_iff.mp
    intro a ha
    have hm : E a ∈ T := by
      change ∑ j, a j • X j ∈ T
      exact T.sum_mem fun j _ => T.smul_mem (a j) (hx j)
    have hz : E a = 0 := by
      apply hc _ hm (sum_iso hxq hxp a)
      intro y hy
      rw [pol_eq]
      exact DFunLike.congr_fun (LinearMap.mem_ker.mp ha) ⟨y,hy⟩
    exact he (hz.trans (map_zero E).symm)
  obtain ⟨f,hf⟩ := LinearMap.dualMap_surjective_of_injective hl (LinearMap.proj i)
  obtain ⟨a,rfl⟩ := (Module.evalEquiv k T).surjective f
  refine ⟨a.val,a.property,fun j => ?_⟩
  have eq : polar half (E (Pi.single j 1)) a.val = (Pi.single j 1 : Fin m → k) i :=
    DFunLike.congr_fun hf (Pi.single j 1)
  rw [pol_eq,polar_swap]
  simpa only [E,Fintype.linearCombination_apply_single,one_smul,Pi.single_apply] using eq

end IW
end

noncomputable section
namespace IW
open Inert Module

variable {k G : Type} [Field k] [Group G] {n : ℕ}
    {x a b : P k n} {L : P k n →ₗ[k] k} {g : G →* M k n} {H : Subgroup G}

def FreePair (a b : P k n) : Prop :=
  ∀ s t : k, s • a + t • b = 0 → s = 0 ∧ t = 0

def pairMap (a b : P k n) : (k × k) →ₗ[k] P k n :=
  (LinearMap.id.smulRight a).coprod (LinearMap.id.smulRight b)

theorem pair_hi (hi : FreePair a b) : Function.Injective (pairMap a b) := by
  apply LinearMap.ker_eq_bot.mp
  apply le_bot_iff.mp
  rintro ⟨s,t⟩ h
  exact Prod.ext (hi s t h).1 (hi s t h).2

theorem pair_dual (hZ : ∀ x ∈ Z L, (∀ y ∈ Z L, pol x y = 0) → x = 0)
    (ha : a ∈ Z L) (hb : b ∈ Z L) (hi : FreePair a b) (s t : k) :
    ∃ x, pol x a = s ∧ pol x b = t := by
  let φ : (k × k) →ₗ[k] k := s • LinearMap.fst k k k + t • LinearMap.snd k k k
  obtain ⟨l,hl⟩ := LinearMap.dualMap_surjective_of_injective (pair_hi hi) φ
  obtain ⟨x,hx⟩ := form_onto hZ ((space L).subtype.dualMap l)
  have he (y : P k n) (hy : y ∈ Z L) : pol x.val y = l y :=
    (form_polar x ⟨y,hy⟩).symm.trans (DFunLike.congr_fun hx ⟨y,hy⟩)
  refine ⟨x.val,?_,?_⟩
  · rw [he a ha]
    have e : l ((1:k) • a + (0:k) • b) = s*1+t*0 := DFunLike.congr_fun hl (1,0)
    simpa using e
  rw [he b hb]
  have e : l ((0:k) • a + (1:k) • b) = s*0+t*1 := DFunLike.congr_fun hl (0,1)
  simpa using e

theorem pair_rank (hZ : ∀ x ∈ Z L, (∀ y ∈ Z L, pol x y = 0) → x = 0)
    (ha : a ∈ Z L) (hb : b ∈ Z L) (hi : FreePair a b)
    (ha' : Q a ≠ 0) (hb' : Q b ≠ 0) : (reflM b * reflM a - 1).rank = 2 := by
  let R := (reflM b * reflM a - 1).mulVecLin
  have he (x : P k n) : R x = (reflM b).mulVec ((reflM a).mulVec x) - x := by
    change (reflM b * reflM a - 1).mulVec x = _
    rw [Matrix.sub_mulVec,← Matrix.mulVec_mulVec,Matrix.one_mulVec]
  have hr : LinearMap.range R = LinearMap.range (pairMap a b) := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      refine ⟨(-(pol x a / Q a),-(pol ((reflM a).mulVec x) b / Q b)),?_⟩
      change (-(pol x a / Q a)) • a + (-(pol ((reflM a).mulVec x) b / Q b)) • b = R x
      rw [he,refl_apply b,refl_apply a,neg_smul,neg_smul]
      abel
    rintro _ ⟨⟨s,t⟩,rfl⟩
    obtain ⟨x,hs,ht⟩ := pair_dual hZ ha hb hi (s*Q a) (-t*Q b)
    refine ⟨(reflM a).mulVec x,?_⟩
    change R ((reflM a).mulVec x) = s • a + t • b
    rw [he,refl_twice ha',refl_apply b,refl_apply a,hs,ht,mul_div_cancel_right₀ _ ha',
      mul_div_cancel_right₀ _ hb',neg_smul]
    abel
  change finrank k (LinearMap.range R) = _
  rw [hr,LinearMap.finrank_range_of_inj (pair_hi hi),finrank_prod,finrank_self]

theorem pair_lift (hg : model g) (ha : Q a ≠ 0) (hb : Q b ≠ 0) :
    ∃ j, g j = reflM b * reflM a := by
  apply (hg _).mpr
  constructor
  · rw [Matrix.det_mul,refl_det ha,refl_det hb,neg_mul_neg,one_mul]
  intro x
  rw [← Matrix.mulVec_mulVec,refl_iso hb,refl_iso ha]

theorem pair_mem (hg : model g) (hZ : ∀ x ∈ Z L, (∀ y ∈ Z L, pol x y = 0) → x = 0)
    (hh : Hspec g L H) (ha : a ∈ Z L) (hb : b ∈ Z L) (hi : FreePair a b)
    (ha' : Q a ≠ 0) (hb' : Q b ≠ 0) :
    ∃ j ∈ H, g j = reflM b * reflM a := by
  obtain ⟨j,hj⟩ := pair_lift hg ha' hb'
  refine ⟨j,(hh _).mpr ?_,hj⟩
  rw [hj]
  refine ⟨fun x hx => ?_,fun x hx => ?_,fun _ => ?_⟩
  · rw [← Matrix.mulVec_mulVec,refl_apply b,refl_apply a]
    exact (space L).sub_mem ((space L).sub_mem hx ((space L).smul_mem _ ha))
      ((space L).smul_mem _ hb)
  · rw [← Matrix.mulVec_mulVec,refl_fix (hx a ha),refl_fix (hx b hb)]
  rw [pair_rank hZ ha hb hi ha' hb']
  exact ⟨1,rfl⟩

end IW
end

noncomputable section
namespace IW
open Inert

variable {k : Type} [Field k] {n : ℕ}
    {x y a b : P k n} {T : Submodule k (P k n)} {S : Set (P k n)}

theorem norm_ne (ha : Q a ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact ha (by simp [Q])

theorem refl_scale (ha : Q a ≠ 0) (x : P k n) {c : k} (hc : c ≠ 0) :
    (reflM (c • a)).mulVec x = (reflM a).mulVec x := by
  rw [refl_apply,refl_apply,pol_swap x (c • a),pol_smul,pol_swap a x,Q_smul,smul_smul]
  have he : c * pol x a / (c * (c * Q a)) * c = pol x a / Q a := by field_simp
  rw [he]

theorem free_of_motion (ha : Q a ≠ 0) (hb : Q b ≠ 0)
    (hm : (reflM b).mulVec ((reflM a).mulVec x) ≠ x) : FreePair a b := by
  intro s t he
  by_cases ht : t = 0
  · rw [ht,zero_smul,add_zero] at he
    exact ⟨(smul_eq_zero.mp he).resolve_right (norm_ne ha),ht⟩
  have he' : b = (-(t⁻¹*s)) • a := by
    calc
      _ = t⁻¹ • (t • b) := (inv_smul_smul₀ ht b).symm
      _ = _ := by rw [eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans he),smul_neg,
        smul_smul,neg_smul]
  have hc : -(t⁻¹*s) ≠ 0 := by
    intro hz
    rw [hz,zero_smul] at he'
    exact norm_ne hb he'
  exact (hm (by rw [he',refl_scale ha _ hc,refl_twice ha])).elim

def Perp (x : P k n) (S : Set (P k n)) := ∀ z ∈ S, pol x z = 0

theorem Perp.sub (hx : Perp x S) (hy : Perp y S) : Perp (x-y) S :=
  fun z hz => by rw [pol_sub,hx z hz,hy z hz,sub_self]

theorem Perp.add (hx : Perp x S) (hy : Perp y S) : Perp (x+y) S :=
  fun z hz => by rw [pol_add,hx z hz,hy z hz,add_zero]

theorem Perp.smul (hx : Perp x S) (c : k) : Perp (c • x) S :=
  fun z hz => by rw [pol_smul,hx z hz,mul_zero]

theorem move_vectors (hx : x ∈ T) (hy : y ∈ T)
    (hxq : Q x = 0) (hyq : Q y = 0) (hxs : Perp x S) (hys : Perp y S)
    (hb : ∃ b ∈ T, Q b ≠ 0 ∧ Perp b S ∧ pol b y = 0)
    (hw : ∃ w ∈ T, pol w x ≠ 0 ∧ pol w y ≠ 0 ∧ Perp w S) :
    ∃ a ∈ T, ∃ b ∈ T, Q a ≠ 0 ∧ Q b ≠ 0 ∧ Perp a S ∧ Perp b S ∧
      (reflM b).mulVec ((reflM a).mulVec x) = y := by
  by_cases hxy : pol x y = 0
  · obtain ⟨w,hw,hwx,hwy,hws⟩ := hw
    let d := Q w / pol w x
    let r := w - d • x
    have hr : r ∈ T := T.sub_mem hw (T.smul_mem d hx)
    have hrs := hws.sub (hxs.smul d)
    have hrq : Q r = 0 := by
      unfold r
      rw [Q_sub,Q_smul,hxq,mul_zero,mul_zero,add_zero,pol_swap w (d • x),pol_smul,
        pol_swap x w,show d * pol w x = Q w from div_mul_cancel₀ _ hwx,sub_self]
    have hrx : pol x r ≠ 0 := by
      unfold r
      rwa [pol_swap x,pol_sub,pol_smul,pol_self,hxq,zero_add,mul_zero,sub_zero]
    have hry : pol r y ≠ 0 := by unfold r;rwa [pol_sub,pol_smul,hxy,mul_zero,sub_zero]
    obtain ⟨ha,hax⟩ := refl_send hxq hrq hrx
    obtain ⟨hb,hbr⟩ := refl_send hrq hyq hry
    exact ⟨x-r,T.sub_mem hx hr,r-y,T.sub_mem hr hy,ha,hb,hxs.sub hrs,hrs.sub hys,
      by rw [hax,hbr]⟩
  obtain ⟨b,hb,hbq,hbs,hby⟩ := hb
  obtain ⟨ha,hax⟩ := refl_send hxq hyq hxy
  exact ⟨x-y,T.sub_mem hx hy,b,hb,ha,hbq,hxs.sub hys,hbs,
    by rw [hax,refl_fix ((pol_swap y b).trans hby)]⟩

end IW
end

noncomputable section
namespace IW
open Inert Module

variable {k : Type} [Field k] {n m : ℕ} {L : P k n →ₗ[k] k}

theorem large_aniso {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (B : V →ₗ[k] V →ₗ[k] k) (hs : Function.Surjective (polar B))
    (S : Submodule k V) (hd : finrank k V < 2 * finrank k S) :
    ∃ x ∈ S, B x x ≠ 0 := by
  by_contra! h
  let R := S.subtype.dualMap.comp (polar B)
  have hon : Function.Surjective R :=
    (LinearMap.dualMap_surjective_of_injective S.injective_subtype).comp hs
  have hl : S ≤ LinearMap.ker R := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro y
    have he := h (x+y.val) (S.add_mem hx y.property)
    rw [diag_add,h x hx,h y.val y.property,zero_add,zero_add] at he
    exact he
  have he := R.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hon,finrank_top,Subspace.dual_finrank_eq] at he
  have hle := Submodule.finrank_mono hl
  omega

theorem space_dim_ge (L : P k n →ₗ[k] k) : 2*n ≤ finrank k (space L) := by
  by_cases h : ∃ x, mid x = x ∧ L x ≠ 0
  · exact (space_dim L h).ge
  push Not at h
  have he : space L = middle k n := by
    apply le_antisymm inf_le_left
    intro x hx
    exact ⟨hx,h x hx⟩
  rw [he,middle_dim]
  omega

theorem orth_aniso (hZ : ∀ x ∈ Z L, (∀ y ∈ Z L, pol x y = 0) → x = 0)
    (hm : m < n) (Y : Fin m → P k n) :
    ∃ b ∈ Z L, Q b ≠ 0 ∧ ∀ i, pol b (Y i) = 0 := by
  let R : space L →ₗ[k] Vec k m :=
    LinearMap.pi (fun i => (polar half (Y i)).comp (space L).subtype)
  have hdim := R.finrank_range_add_finrank_ker
  have hle := (LinearMap.range R).finrank_le
  simp only [Vec,finrank_fintype_fun_eq_card,Fintype.card_fin] at hle
  have aux (a b d : ℕ) (h : a + b = d) (hl : a ≤ m) (hd : 2*n ≤ d) :
      d < 2*b := by omega
  obtain ⟨b,hb,hq⟩ := large_aniso (form L) (form_onto hZ) (LinearMap.ker R)
    (aux _ _ _ hdim hle (space_dim_ge L))
  refine ⟨b.val,b.property,?_,fun i => ?_⟩
  · rwa [← form_diag]
  rw [pol_eq,polar_swap]
  exact congrFun (LinearMap.mem_ker.mp hb) i

theorem dual_frame {X : Fin m → P k n} (hx : ∀ i, X i ∈ Z L)
    (hi : LinearIndependent k X) (hZ : ∀ x ∈ Z L, (∀ y ∈ Z L, pol x y = 0) → x = 0)
    (i : Fin m) : ∃ a ∈ Z L, ∀ j, pol a (X j) = if i = j then 1 else 0 := by
  let E := Fintype.linearCombination k X
  have he : Function.Injective E :=
    linearIndependent_iff_injective_fintypeLinearCombination.mp hi
  obtain ⟨l,hl⟩ := LinearMap.dualMap_surjective_of_injective he (LinearMap.proj i)
  obtain ⟨a,ha⟩ := form_onto hZ ((space L).subtype.dualMap l)
  refine ⟨a.val,a.property,fun j => ?_⟩
  have hval : l (E (Pi.single j 1)) = (Pi.single j 1 : Fin m → k) i :=
    DFunLike.congr_fun hl (Pi.single j 1)
  have eq : pol a.val (X j) = l (X j) :=
    (form_polar a ⟨X j,hx j⟩).symm.trans (DFunLike.congr_fun ha ⟨X j,hx j⟩)
  rw [eq]
  simpa only [E,Fintype.linearCombination_apply_single,one_smul,Pi.single_apply] using hval

end IW
end

noncomputable section
namespace IW
open Inert

variable {k G : Type} [Field k] [Group G] {n m : ℕ}
    {L : P k n →ₗ[k] k} {g : G →* M k n} {H : Subgroup G}
    {X Y : Fin m → P k n} {s : Finset (Fin m)} {i : Fin m}

theorem joint_dual {S : Set (P k n)} {T : Submodule k (P k n)} {x y : P k n}
    (hx : ∃ a ∈ T, pol a x ≠ 0 ∧ Perp a S) (hy : ∃ b ∈ T, pol b y ≠ 0 ∧ Perp b S) :
    ∃ w ∈ T, pol w x ≠ 0 ∧ pol w y ≠ 0 ∧ Perp w S := by
  obtain ⟨a,ha,hax,has⟩ := hx
  obtain ⟨b,hb,hby,hbs⟩ := hy
  by_cases hay : pol a y = 0
  · by_cases hbx : pol b x = 0
    · exact ⟨a+b,T.add_mem ha hb,by rwa [pol_add,hbx,add_zero],
        by rwa [pol_add,hay,zero_add],has.add hbs⟩
    exact ⟨b,hb,hbx,hby,hbs⟩
  exact ⟨a,ha,hax,hay,has⟩

theorem frame_perp (hZ : ∀ x ∈ Z L, (∀ y ∈ Z L, pol x y = 0) → x = 0)
    (hx : ∀ i, X i ∈ Z L) (hxi : LinearIndependent k X) (hi : i ∉ s)
    (hfix : ∀ j ∈ s, X j = Y j) :
    ∃ a ∈ space L, pol a (X i) ≠ 0 ∧ Perp a (Y '' (s : Set (Fin m))) := by
  obtain ⟨a,ha,hav⟩ := dual_frame hx hxi hZ i
  refine ⟨a,ha,by rw [hav,ite_eq_left rfl];exact one_ne_zero,?_⟩
  rintro _ ⟨j,hj,rfl⟩
  rw [← hfix j hj,hav]
  exact ite_eq_right (fun e : i = j => hi (e.symm ▸ hj))

theorem one_step (hg : model g) (hm : m < n)
    (hZ : ∀ x ∈ Z L, (∀ y ∈ Z L, pol x y = 0) → x = 0) (hh : Hspec g L H)
    (hx : ∀ i, X i ∈ Z L) (hy : ∀ i, Y i ∈ Z L)
    (hxi : LinearIndependent k X) (hyi : LinearIndependent k Y)
    (hxq : ∀ i, Q (X i) = 0) (hyq : ∀ i, Q (Y i) = 0)
    (hxp : ∀ i j, pol (X i) (X j) = 0) (hyp : ∀ i j, pol (Y i) (Y j) = 0)
    (hi : i ∉ s) (hfix : ∀ j ∈ s, X j = Y j) :
    ∃ h ∈ H, (g h).mulVec (X i) = Y i ∧ ∀ j ∈ s, (g h).mulVec (Y j) = Y j := by
  by_cases he : X i = Y i
  · exact ⟨1,H.one_mem,by simp [he],fun j _ => by simp⟩
  let S := Y '' (s : Set (Fin m))
  have hx' : Perp (X i) S := by
    rintro _ ⟨j,hj,rfl⟩
    rw [← hfix j hj,hxp]
  have hy' : Perp (Y i) S := by rintro _ ⟨j,_,rfl⟩;exact hyp i j
  obtain ⟨c,hc,hcn,hcp⟩ := orth_aniso hZ hm Y
  have hc' : Perp c S := by rintro _ ⟨j,_,rfl⟩;exact hcp j
  have hw := joint_dual (frame_perp hZ hx hxi hi hfix)
    (frame_perp (Y:=Y) hZ hy hyi hi (fun _ _ => rfl))
  obtain ⟨a,ha,b,hb,haq,hbq,has,hbs,hmv⟩ :=
    move_vectors (T:=space L) (hx i) (hy i) (hxq i) (hyq i) hx' hy'
      ⟨c,hc,hcn,hc',hcp i⟩ hw
  have hf := free_of_motion haq hbq (hmv.trans_ne (Ne.symm he))
  obtain ⟨j,hj,hg'⟩ := pair_mem hg hZ hh ha hb hf haq hbq
  refine ⟨j,hj,by rw [hg',← Matrix.mulVec_mulVec,hmv],?_⟩
  intro r hr
  have hr' : Y r ∈ S := ⟨r,hr,rfl⟩
  rw [hg',← Matrix.mulVec_mulVec,refl_fix ((pol_swap _ _).trans (has _ hr')),
    refl_fix ((pol_swap _ _).trans (hbs _ hr'))]

end IW
end

noncomputable section
namespace IW
open Inert

variable {k G : Type} [Field k] [Group G] {n m : ℕ}
    {g : G →* M k n} {X : Fin m → P k n}

theorem model_Q (hg : model g) (h : G) (x : P k n) : Q ((g h).mulVec x) = Q x :=
  ((hg _).mp ⟨h,rfl⟩).2 x

theorem model_pol (hg : model g) (h : G) (x y : P k n) :
    pol ((g h).mulVec x) ((g h).mulVec y) = pol x y := by
  rw [pol,← Matrix.mulVec_add,model_Q hg,model_Q hg,model_Q hg,pol]

theorem model_independent (g : G →* M k n) (h : G) (hx : LinearIndependent k X) :
    LinearIndependent k (fun i => (g h).mulVec (X i)) := by
  have he : IsUnit (g h) := (Group.isUnit h).map g
  exact hx.map' (g h).mulVecLin (LinearMap.ker_eq_bot.mpr
    (Matrix.mulVec_injective_of_isUnit he))

theorem frame_transitive (hm : m < n) (g : G →* M k n) (hg : model g)
    (L : P k n →ₗ[k] k) (H : Subgroup G)
    (hZ : ∀ x ∈ Z L, (∀ y ∈ Z L, pol x y = 0) → x = 0) (hh : Hspec g L H)
    (X Y : Fin m → P k n) (hx : ∀ i, X i ∈ Z L) (hy : ∀ i, Y i ∈ Z L)
    (hxi : LinearIndependent k X) (hyi : LinearIndependent k Y)
    (hxq : ∀ i, Q (X i) = 0) (hyq : ∀ i, Q (Y i) = 0)
    (hxp : ∀ i j, pol (X i) (X j) = 0) (hyp : ∀ i j, pol (Y i) (Y j) = 0) :
    ∃ h ∈ H, ∀ i, (g h).mulVec (X i) = Y i := by
  have aux (s : Finset (Fin m)) : ∃ h ∈ H, ∀ j ∈ s, (g h).mulVec (X j) = Y j := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,H.one_mem,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨a,ha,he⟩ := ih
      let W (j : Fin m) := (g a).mulVec (X j)
      have hw (j) : W j ∈ Z L := ((hh a).mp ha).1 _ (hx j)
      have hwq (j) : Q (W j) = 0 := (model_Q hg a _).trans (hxq j)
      have hwp (j l) : pol (W j) (W l) = 0 := (model_pol hg a _ _).trans (hxp j l)
      obtain ⟨b,hb,hbi,hbs⟩ := one_step hg hm hZ hh hw hy
        (model_independent g a hxi) hyi hwq hyq hwp hyp hi he
      refine ⟨b*a,H.mul_mem hb ha,?_⟩
      intro j hj
      rw [map_mul,← Matrix.mulVec_mulVec]
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hbi
      rw [he _ hj,hbs _ hj]
  obtain ⟨h,hh',he⟩ := aux Finset.univ
  exact ⟨h,hh',fun i => he i (Finset.mem_univ _)⟩

theorem transitive (hn : 2 ≤ n) (g : G →* M k n) (hg : model g)
    (L : P k n →ₗ[k] k) (H : Subgroup G)
    (hZ : ∀ x ∈ Z L, (∀ y ∈ Z L, pol x y = 0) → x = 0) (hh : Hspec g L H)
    (X Y : Fin (n-1) → P k n) (hx : ∀ i, X i ∈ Z L) (hy : ∀ i, Y i ∈ Z L)
    (hxi : LinearIndependent k X) (hyi : LinearIndependent k Y)
    (hxq : ∀ i, Q (X i) = 0) (hyq : ∀ i, Q (Y i) = 0)
    (hxp : ∀ i j, pol (X i) (X j) = 0) (hyp : ∀ i j, pol (Y i) (Y j) = 0) :
    ∃ h ∈ H, ∀ i, (g h).mulVec (X i) = Y i :=
  frame_transitive (by omega) g hg L H hZ hh X Y hx hy hxi hyi hxq hyq hxp hyp

end IW
end

noncomputable section
namespace IW
open Inert Module

variable {k G : Type} [Field k] [Group G] {n : ℕ}
    {L : P k n →ₗ[k] k} {g : G →* M k n} {H : Subgroup G} {h : G} {a b : M k n}

def MiddleIso (a : M k n) : Prop :=
  (∀ x, Q (a.mulVec x) = Q x) ∧
  ∀ i : I n, grade n n i ≠ n → a.mulVec (Pi.single i 1) = Pi.single i 1

theorem middle_of_H (hg : model g) (hs : Hspec g L H) (hh : h ∈ H) :
    MiddleIso (g h) :=
  ⟨model_Q hg h,fun _ hi => h_fix hs hh hi⟩

theorem MiddleIso.mul (ha : MiddleIso a) (hb : MiddleIso b) : MiddleIso (a*b) := by
  constructor
  · intro x
    rw [← Matrix.mulVec_mulVec,ha.1,hb.1]
  intro i hi
  rw [← Matrix.mulVec_mulVec,hb.2 i hi,ha.2 i hi]

theorem MiddleIso.preserve (ha : MiddleIso a) (x y : P k n) :
    pol (a.mulVec x) (a.mulVec y) = pol x y := by
  rw [pol,← Matrix.mulVec_add,ha.1,ha.1,ha.1,pol]

theorem MiddleIso.displacement (ha : MiddleIso a) (x : P k n) :
    a.mulVec x - x ∈ middle k n := by
  refine (mid_eq _).mpr fun i hi => ?_
  have he : grade n n (bar i) ≠ n := by
    have h := grade_bar n i
    omega
  have hp := ha.preserve (Pi.single (bar i) 1) x
  rw [ha.2 _ he] at hp
  apply sub_eq_zero.mpr
  rcases i with i|i|⟨⟩
  · simpa [bar,pol_eq,polar_apply,half,Pi.single_apply,e,f,z] using hp
  · simpa [bar,pol_eq,polar_apply,half,Pi.single_apply,e,f,z] using hp
  exact (hi rfl).elim

theorem MiddleIso.square (ha : MiddleIso a) (hq : ∀ x, Q (a.mulVec x - x) = 0) :
    (a-1)^2 = 0 := by
  have hp (x y) : pol (a.mulVec x - x) (a.mulVec y - y) = 0 := by
    have he : a.mulVec (x+y) - (x+y) = (a.mulVec x - x) + (a.mulVec y - y) := by
      rw [Matrix.mulVec_add,add_sub_add_comm]
    rw [pol,← he,hq,hq,hq,sub_zero,sub_zero]
  have hp' (x y) : pol (a.mulVec x - x) (a.mulVec y) = pol (a.mulVec x - x) y := by
    have h := hp x y
    rw [pol_swap,pol_sub,sub_eq_zero,pol_swap,pol_swap y] at h
    exact h
  apply Matrix.mulVec_injective
  funext x
  rw [pow_two,← Matrix.mulVec_mulVec,Matrix.sub_mulVec,Matrix.sub_mulVec,
    Matrix.one_mulVec,Matrix.one_mulVec,Matrix.zero_mulVec]
  apply clean_middle _ (ha.displacement _) (hq _)
  intro y _
  rw [← hp',pol_sub,ha.preserve,hp',sub_self]

theorem MiddleIso.reflect (ha : MiddleIso a) {x : P k n} (hq : Q (a.mulVec x - x) ≠ 0) :
    MiddleIso (reflM (a.mulVec x - x)) :=
  ⟨refl_iso hq,fun _ hi => refl_fix (orth_single hi (ha.displacement x))⟩

def fixedSpace (a : M k n) := LinearMap.ker (a-1).mulVecLin

theorem fixedSpace_iff {x : P k n} : x ∈ fixedSpace a ↔ a.mulVec x = x := by
  change (a-1).mulVec x = 0 ↔ _
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,sub_eq_zero]

theorem MiddleIso.drop (ha : MiddleIso a) {x : P k n} (hq : Q (a.mulVec x - x) ≠ 0) :
    (reflM (a.mulVec x - x)*a - 1).rank < (a-1).rank := by
  let v := a.mulVec x - x
  let b := reflM v * a
  have he : fixedSpace a < fixedSpace b := by
    constructor
    · intro y hy
      have hp : pol y v = 0 := by
        have h := ha.preserve x y
        rw [fixedSpace_iff.mp hy] at h
        change pol y (a.mulVec x - x) = 0
        rw [pol_swap,pol_sub,h,sub_self]
      apply fixedSpace_iff.mpr
      rw [show b = reflM v * a from rfl,← Matrix.mulVec_mulVec,fixedSpace_iff.mp hy,refl_fix hp]
    intro h
    have hm : x ∈ fixedSpace b := by
      have hp : pol (a.mulVec x) (a.mulVec x - x) = Q (a.mulVec x - x) := by
        rw [pol_swap,pol_sub,pol_self,Q_sub,pol_swap x,ha.1]
      apply fixedSpace_iff.mpr
      change (reflM (a.mulVec x - x) * a).mulVec x = x
      rw [← Matrix.mulVec_mulVec,refl_apply,hp,div_self hq,one_smul,sub_sub_cancel]
    apply hq
    rw [fixedSpace_iff.mp (h hm),sub_self]
    simp [Q]
  have ht (m : M k n) : (m-1).rank + finrank k (fixedSpace m) = finrank k (P k n) :=
    (m-1).mulVecLin.finrank_range_add_finrank_ker
  have aux (i j r s d : ℕ) (hi : i+r=d) (hj : j+s=d) (h : r < s) : j < i := by omega
  exact aux _ _ _ _ _ (ht a) (ht b) (Submodule.finrank_lt_finrank_of_lt he)

theorem middle_induction (R : M k n → Prop)
    (hm : ∀ a b, MiddleIso a → MiddleIso b → R a → R b → R (a*b))
    (hr : ∀ a, MiddleIso a → a*a = 1 → R a)
    (hu : ∀ a, MiddleIso a → (a-1)^2 = 0 → R a)
    (a : M k n) (ha : MiddleIso a) : R a := by
  by_cases h : ∀ x, Q (a.mulVec x - x) = 0
  · exact hu a ha (ha.square h)
  obtain ⟨x,hx⟩ := not_forall.mp h
  let b := reflM (a.mulVec x - x)
  have hb : MiddleIso b := ha.reflect hx
  have hi : b*b = 1 := by
    apply Matrix.mulVec_injective
    funext y
    rw [← Matrix.mulVec_mulVec,Matrix.one_mulVec]
    exact refl_twice hx y
  have hba := middle_induction R hm hr hu (b*a) (hb.mul ha)
  have he := hm b (b*a) hb (hb.mul ha) (hr _ hb hi) hba
  rwa [← mul_assoc,hi,one_mul] at he
termination_by (a-1).rank
decreasing_by exact ha.drop hx

end IW
end

noncomputable section
namespace IW
open Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ}
    {g : G →* M k n} {a : G} {i j : I n}

def frame (g : G →* M k n) (a : G) (i : Fin (n-1)) : P k n :=
  (g a⁻¹).mulVec (std (e (tail i)))

theorem middle_diag (hg : model g) (ha : MiddleIso (g a)) : Diag g a := by
  have ha : MiddleIso (g a) := ⟨mq hg a,ha.2⟩
  intro i j h
  have hn : i ≠ j := fun e => h (congrArg _ e)
  rw [← mul_std (g a) i j]
  by_cases hj : lev n j = n
  · have hi : lev n i ≠ n := fun e => h (e.trans hj.symm)
    have he := (mid_eq _).mp (ha.displacement (std j)) i hi
    rwa [Pi.sub_apply,std_ap,ite_eq_right hn,sub_zero] at he
  have hq : (g a).mulVec (std j) = std j := ha.2 j hj
  rw [hq,std_ap,ite_eq_right hn]

theorem tau_low (hn : 2 ≤ n) (hj : τ n j < n) :
    (∃ l, j = f (pre l)) ∨ ∃ l, j = e (tail l) := by
  rcases j with l|l|⟨⟩
  · change τ n (e l) < n at hj
    rcases pt_cases hn l with ⟨l,rfl⟩|⟨l,rfl⟩|rfl
    · rw [tau_pre] at hj
      omega
    · exact Or.inr ⟨l,rfl⟩
    rw [tau_hi] at hj
    omega
  · change τ n (f l) < n at hj
    rcases pt_cases hn l with ⟨l,rfl⟩|⟨l,rfl⟩|rfl
    · exact Or.inl ⟨l,rfl⟩
    · rw [tau_tail_f] at hj
      omega
    rw [tau_hi_f] at hj
    omega
  exact (lt_irrefl _ hj).elim

theorem tau_cut (hn : 2 ≤ n) (ha : Diag g a)
    (htail : ∀ j : Fin (n-1), ∀ l : I n,
      (∀ t : Fin (n-1), t ≤ j → l ≠ e (tail t)) → g a l (e (tail j)) = 0) :
    (g a).BlockTriangular (fun l => min (τ n l) n) := by
  intro i j hij
  change min (τ n j) n < min (τ n i) n at hij
  have hj : τ n j < n := by omega
  rcases tau_low hn hj with ⟨l,rfl⟩|⟨l,rfl⟩
  · apply ha
    intro he
    have h : lev n (f (pre l)) ≠ n := by rw [lev_pre_f];omega
    have eq := lev_unique h he.symm
    rw [eq] at hij
    exact lt_irrefl _ hij
  apply htail
  intro t ht he
  rw [he,tau_tail,tau_tail] at hij
  omega

theorem pol_std_zero {x : P k n} (hx : x (bar i) = 0) : pol (std i) x = 0 := by
  rcases i with i|i|⟨⟩
  · exact (epol _ _).trans hx
  · exact (fpol _ _).trans hx
  change x z = 0 at hx
  change pol (Pi.single z 1) x = _
  rw [zpol,hx,zero_add]

theorem model_entry (hg : model g) (a : G) (hi : i ≠ z) (j : I n) :
    g a i j = pol (std j) ((g a⁻¹).mulVec (std (bar i))) := by
  rw [← ppol hg a,Matrix.mulVec_mulVec,← map_mul,mul_inv_cancel,map_one,Matrix.one_mulVec,
    pol_swap]
  rcases i with i|i|⟨⟩
  · exact ((fpol _ i).trans (mul_std _ _ _)).symm
  · exact ((epol _ i).trans (mul_std _ _ _)).symm
  exact (hi rfl).elim

theorem tau_tri (hn : 2 ≤ n) (hg : model g) (ha : Diag g a)
    (htail : ∀ j : Fin (n-1), ∀ l : I n,
      (∀ t : Fin (n-1), t ≤ j → l ≠ e (tail t)) → g a l (e (tail j)) = 0) :
    (g a).BlockTriangular (τ n) := by
  have ht := tau_cut hn ha htail
  intro i j h
  by_cases hj : τ n j < n
  · apply ht
    change min (τ n j) n < min (τ n i) n
    omega
  have hi : i ≠ z := by
    rintro rfl
    rw [(tau_axis n).z] at h
    omega
  rw [model_entry hg a hi j]
  apply pol_std_zero
  rw [mul_std]
  apply tri_inv hg ht
  change min (τ n (bar i)) n < min (τ n (bar j)) n
  have he := tau_axis n i
  have he' := tau_axis n j
  omega

end IW
end

noncomputable section
namespace IW
open Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ}
    {g : G →* M k n} {a b h r : G} {L : P k n →ₗ[k] k}

theorem frame_mid (hg : model g) (ha : Diag g a) (i : Fin (n-1)) :
    mid (frame g a i) = frame g a i := by
  apply (ha.inv hg).mid
  apply (mid_eq _).mpr
  intro j hj
  rw [std_ap,ite_eq_right]
  exact fun e => hj (e.symm ▸ lev_tail i)

theorem frame_independent (g : G →* M k n) (a : G) :
    LinearIndependent k (frame g a) := by
  apply model_independent g a⁻¹ (X:=fun i : Fin (n-1) => std (e (tail i)))
  have hi : Function.Injective (fun i : Fin (n-1) => e (tail i)) := by
    intro i j he
    have h : tail i = tail j := Sum.inl.inj he
    have ht := congrArg Fin.val h
    dsimp only [tail] at ht
    exact Fin.ext (by omega)
  exact (Pi.linearIndependent_single_one (I n) k).comp _ hi

theorem frame_Q (hg : model g) (a : G) (i : Fin (n-1)) :
    Q (frame g a i) = 0 := by
  rw [frame,mq hg,Qstd,ite_eq_right (show e (tail i) ≠ z by intro h;cases h)]

theorem frame_pol (hg : model g) (a : G) (i j : Fin (n-1)) :
    pol (frame g a i) (frame g a j) = 0 := by
  rw [frame,frame,ppol hg]
  apply pol_std_zero
  exact Pi.single_eq_of_ne (show f (tail i) ≠ e (tail j) by intro h;cases h) _

theorem par_of_frame (hn : 2 ≤ n) (hg : model g) (ha : Diag g a)
    (hf : ∀ i, (g a).mulVec (std (e (tail i))) = std (e (tail i)))
    (hr : MonoRep g (wStd hn) r) : Par g (r*a*r⁻¹) := by
  apply (hr.ftri a (level n)).mpr
  rw [level_w hn]
  apply tau_tri hn hg ha
  intro j l ht
  rw [← mul_std (g a) l _,hf,std_ap,ite_eq_right (ht j le_rfl)]

theorem frame_orbit (hn : 2 ≤ n) (hg : model g) (H : Subgroup G)
    (hZ : ∀ x ∈ Z L, (∀ y ∈ Z L, pol x y = 0) → x = 0) (hh : Hspec g L H)
    (ha : Diag g a) (hb : Diag g b)
    (hfa : ∀ i, L (frame g a i) = 0) (hfb : ∀ i, L (frame g b i) = 0)
    (hr : MonoRep g (wStd hn) r) :
    ∃ l ∈ parSub hg, ∃ h ∈ H, r*a = l*(r*b)*h := by
  have hxa (i) : frame g a i ∈ Z L := ⟨frame_mid hg ha i,hfa i⟩
  have hxb (i) : frame g b i ∈ Z L := ⟨frame_mid hg hb i,hfb i⟩
  obtain ⟨h,hh',he⟩ := transitive hn g hg L H hZ hh (frame g a) (frame g b)
    hxa hxb (frame_independent g a) (frame_independent g b) (frame_Q hg a) (frame_Q hg b)
    (frame_pol hg a) (frame_pol hg b)
  let d := a*h⁻¹*b⁻¹
  have hd : Diag g d :=
    (ha.mul (middle_diag hg (middle_of_H hg hh (H.inv_mem hh')))).mul (hb.inv hg)
  have hf (i) : (g d).mulVec (std (e (tail i))) = std (e (tail i)) := by
    rw [show d = a*h⁻¹*b⁻¹ from rfl,map_mul,← Matrix.mulVec_mulVec]
    change (g (a*h⁻¹)).mulVec (frame g b i) = _
    rw [← he i,Matrix.mulVec_mulVec,← map_mul,inv_mul_cancel_right,frame,Matrix.mulVec_mulVec,
      ← map_mul,mul_inv_cancel,map_one,Matrix.one_mulVec]
  refine ⟨r*d*r⁻¹,par_of_frame hn hg hd hf hr,h,hh',?_⟩
  simp only [d,mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one]

end IW
end

noncomputable section
namespace IW
open Inert Module

variable {k G : Type} [Field k] [Group G] {n m : ℕ}
    {g : G →* M k n} {X Y : Fin m → P k n} {s : Finset (Fin m)} {i : Fin m}

def MidAction (g : G →* M k n) (h : G) : Prop :=
  (∀ i : I n, grade n n i ≠ n → (g h).mulVec (Pi.single i 1) = Pi.single i 1) ∧
  ∀ x, mid x = x → mid ((g h).mulVec x) = (g h).mulVec x

theorem MidAction.one (g : G →* M k n) : MidAction g 1 :=
  ⟨fun _ _ => by rw [map_one,Matrix.one_mulVec],fun _ hx => by simpa using hx⟩

theorem MidAction.mul {a b : G} (ha : MidAction g a) (hb : MidAction g b) :
    MidAction g (a*b) := by
  constructor
  · intro j hj
    rw [map_mul,← Matrix.mulVec_mulVec,hb.1 j hj,ha.1 j hj]
  intro x hx
  rw [map_mul,← Matrix.mulVec_mulVec]
  exact ha.2 _ (hb.2 _ hx)

theorem MidAction.realize (hg : model g) {a b : P k n}
    (ha : a ∈ middle k n) (hb : b ∈ middle k n) (ha' : Q a ≠ 0) (hb' : Q b ≠ 0) :
    ∃ j, MidAction g j ∧ g j = reflM b * reflM a := by
  obtain ⟨j,hj⟩ := pair_lift hg ha' hb'
  refine ⟨j,⟨?_,?_⟩,hj⟩
  · intro i hi
    rw [hj,← Matrix.mulVec_mulVec,refl_fix (orth_single hi ha),refl_fix (orth_single hi hb)]
  intro x hx
  rw [hj,← Matrix.mulVec_mulVec,refl_apply b,refl_apply a]
  exact (middle k n).sub_mem ((middle k n).sub_mem hx ((middle k n).smul_mem _ ha))
    ((middle k n).smul_mem _ hb)

theorem middle_perp (hx : ∀ i, mid (X i) = X i) (hxi : LinearIndependent k X)
    (hxq : ∀ i, Q (X i) = 0) (hxp : ∀ i j, pol (X i) (X j) = 0)
    (hi : i ∉ s) (hfix : ∀ j ∈ s, X j = Y j) :
    ∃ a ∈ middle k n, pol a (X i) ≠ 0 ∧ Perp a (Y '' (s : Set (Fin m))) := by
  obtain ⟨a,ha,hav⟩ := clean_dual clean_middle hx hxi hxq hxp i
  refine ⟨a,ha,by rw [hav,ite_eq_left rfl];exact one_ne_zero,?_⟩
  rintro _ ⟨j,hj,rfl⟩
  rw [← hfix j hj,hav]
  exact ite_eq_right (fun e : i = j => hi (e.symm ▸ hj))

theorem mid_step (hg : model g) (hm : m ≤ n)
    (hx : ∀ i, mid (X i) = X i) (hy : ∀ i, mid (Y i) = Y i)
    (hxi : LinearIndependent k X) (hyi : LinearIndependent k Y)
    (hxq : ∀ i, Q (X i) = 0) (hyq : ∀ i, Q (Y i) = 0)
    (hxp : ∀ i j, pol (X i) (X j) = 0) (hyp : ∀ i j, pol (Y i) (Y j) = 0)
    (hi : i ∉ s) (hfix : ∀ j ∈ s, X j = Y j) :
    ∃ h, MidAction g h ∧ (g h).mulVec (X i) = Y i ∧
      ∀ j ∈ s, (g h).mulVec (Y j) = Y j := by
  let S := Y '' (s : Set (Fin m))
  have hx' : Perp (X i) S := by
    rintro _ ⟨j,hj,rfl⟩
    rw [← hfix j hj,hxp]
  have hy' : Perp (Y i) S := by rintro _ ⟨j,_,rfl⟩;exact hyp i j
  have hdim : 2*m < finrank k (middle k n) := by rw [middle_dim]; omega
  obtain ⟨c,hc,hcn,hcp⟩ := clean_aniso clean_middle hdim Y
  have hc' : Perp c S := by rintro _ ⟨j,_,rfl⟩;exact hcp j
  have hw := joint_dual (middle_perp hx hxi hxq hxp hi hfix)
    (middle_perp (Y:=Y) hy hyi hyq hyp hi (fun _ _ => rfl))
  obtain ⟨a,ha,b,hb,haq,hbq,has,hbs,hmv⟩ :=
    move_vectors (T:=middle k n) (hx i) (hy i) (hxq i) (hyq i) hx' hy'
      ⟨c,hc,hcn,hc',hcp i⟩ hw
  obtain ⟨j,hj,hg'⟩ := MidAction.realize hg ha hb haq hbq
  refine ⟨j,hj,by rw [hg',← Matrix.mulVec_mulVec,hmv],?_⟩
  intro r hr
  have hr' : Y r ∈ S := ⟨r,hr,rfl⟩
  rw [hg',← Matrix.mulVec_mulVec,refl_fix ((pol_swap _ _).trans (has _ hr')),
    refl_fix ((pol_swap _ _).trans (hbs _ hr'))]

end IW
end

noncomputable section
namespace IW
open Inert

variable {k G : Type} [Field k] [Group G] {n m : ℕ}

theorem middle_action_transitive (hm : m ≤ n) (g : G →* M k n) (hg : model g)
    (X Y : Fin m → P k n)
    (hx : ∀ i, mid (X i) = X i) (hy : ∀ i, mid (Y i) = Y i)
    (hxi : LinearIndependent k X) (hyi : LinearIndependent k Y)
    (hxq : ∀ i, Q (X i) = 0) (hyq : ∀ i, Q (Y i) = 0)
    (hxp : ∀ i j, pol (X i) (X j) = 0) (hyp : ∀ i j, pol (Y i) (Y j) = 0) :
    ∃ a : G, MidAction g a ∧ ∀ i, (g a).mulVec (X i) = Y i := by
  have aux (s : Finset (Fin m)) : ∃ h, MidAction g h ∧ ∀ j ∈ s, (g h).mulVec (X j) = Y j := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,MidAction.one g,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨a,ha,he⟩ := ih
      let W (j : Fin m) := (g a).mulVec (X j)
      have hw (j) : mid (W j) = W j := ha.2 _ (hx j)
      have hwq (j) : Q (W j) = 0 := (model_Q hg a _).trans (hxq j)
      have hwp (j l) : pol (W j) (W l) = 0 := (model_pol hg a _ _).trans (hxp j l)
      obtain ⟨b,hb,hbi,hbs⟩ := mid_step hg hm hw hy
        (model_independent g a hxi) hyi hwq hyq hwp hyp hi he
      refine ⟨b*a,hb.mul ha,?_⟩
      intro j hj
      rw [map_mul,← Matrix.mulVec_mulVec]
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hbi
      rw [he _ hj,hbs _ hj]
  obtain ⟨h,hh,he⟩ := aux Finset.univ
  exact ⟨h,hh,fun i => he i (Finset.mem_univ _)⟩

theorem middle_transitive (hm : m ≤ n) (g : G →* M k n) (hg : model g)
    (X Y : Fin m → P k n)
    (hx : ∀ i, mid (X i) = X i) (hy : ∀ i, mid (Y i) = Y i)
    (hxi : LinearIndependent k X) (hyi : LinearIndependent k Y)
    (hxq : ∀ i, Q (X i) = 0) (hyq : ∀ i, Q (Y i) = 0)
    (hxp : ∀ i j, pol (X i) (X j) = 0) (hyp : ∀ i j, pol (Y i) (Y j) = 0) :
    ∃ a : G, (∀ i : I n, grade n n i ≠ n → (g a).mulVec (Pi.single i 1) = Pi.single i 1) ∧
      ∀ i, (g a).mulVec (X i) = Y i := by
  obtain ⟨a,ha,h⟩ := middle_action_transitive hm g hg X Y hx hy hxi hyi hxq hyq hxp hyp
  exact ⟨a,ha.1,h⟩

end IW
end

noncomputable section
namespace IW
open Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ}
    {g : G →* M k n} {a : G} {L : P k n →ₗ[k] k} {pr : P k n →ₗ[k] A k n}

abbrev WittMap (k : Type) [Field k] (n : ℕ) :=
  (A k n × A k n × (Fin 2 → k)) →ₗ[k] P k n

def leftMap (D : WittMap k n) : A k n →ₗ[k] P k n :=
  D.comp (LinearMap.inl k (A k n) (A k n × (Fin 2 → k)))

theorem select_frame (hg : model g) (D : WittMap k n)
    (hD : Function.Injective D) (hZ : Set.range D = Z L)
    (hQ : ∀ x y u, Q (D (x,y,u)) = (∑ i, x i * y i) + Q (D (0,0,u)) ∧
      pr (D (x,y,u)) = x) :
    ∃ a : G, MiddleIso (g a) ∧ ∀ i, frame g a i = D (Pi.single i 1,0,0) := by
  let X (i : Fin (n-1)) := leftMap D (Pi.single i 1)
  have hx (i) : X i ∈ Z L := by
    rw [← hZ]
    exact ⟨(Pi.single i 1,0,0),rfl⟩
  have hi : Function.Injective (leftMap D) := fun _ _ h => (Prod.mk.inj (hD h)).1
  have hx' : LinearIndependent k X :=
    (Pi.linearIndependent_single_one (Fin (n-1)) k).map' (leftMap D) (LinearMap.ker_eq_bot.mpr hi)
  have hq (x) : Q (leftMap D x) = 0 := by
    change Q (D (x,0,0)) = 0
    rw [(hQ x 0 0).1,show ((0,0,0) : A k n × A k n × (Fin 2 → k)) = 0 from rfl,map_zero]
    simp [Q]
  have hp (i j) : pol (X i) (X j) = 0 := by
    unfold X
    rw [pol,← map_add,hq,hq,hq,sub_zero,sub_zero]
  obtain ⟨a,ha,he⟩ := middle_transitive (Nat.sub_le _ _) g hg X (frame g 1)
    (fun i => (hx i).1) (frame_mid hg (Diag.one g)) hx' (frame_independent g 1)
    (fun i => hq _) (frame_Q hg 1) hp (frame_pol hg 1)
  refine ⟨a,⟨mq hg a,ha⟩,fun i => ?_⟩
  have hh := congrArg (g a⁻¹).mulVec (he i)
  rw [Matrix.mulVec_mulVec,← map_mul,inv_mul_cancel,map_one,Matrix.one_mulVec,frame,inv_one,
    map_one,Matrix.one_mulVec] at hh
  exact hh.symm

theorem frame_expansion {D : WittMap k n}
    (hf : ∀ i, frame g a i = D (Pi.single i 1,0,0)) (u : A k n) :
    (g a).mulVec (D (u,0,0)) = ∑ i, u i • std (e (Inert.tail i)) := by
  have he : leftMap D u = ∑ i, u i • frame g a i := by
    have hu : (∑ i, u i • (Pi.single i 1 : A k n)) = u := by
      funext i
      simp [Finset.sum_apply,Pi.single_apply]
    calc
      leftMap D u = leftMap D (∑ i, u i • (Pi.single i 1 : A k n)) := congrArg _ hu.symm
      _ = _ := by simp only [map_sum,map_smul,hf];rfl
  change (g a).mulVec (leftMap D u) = _
  rw [he,Matrix.mulVec_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mulVec_smul,frame,Matrix.mulVec_mulVec,← map_mul,mul_inv_cancel,map_one,
    Matrix.one_mulVec]

end IW
end

noncomputable section
namespace IT

variable {G : Type} [Group G]

def pull (b : G) (B : Subgroup G) : Subgroup G :=
  B.comap (MulAut.conj b).toMonoidHom

def Modulus (A : ℕ → Subgroup G) (b : G) (μ : ℂ) : Prop :=
  ∃ i j, A i ≤ A j ∧ pull b (A i) ≤ A j ∧
    μ = ((pull b (A i)).relIndex (A j) : ℂ) / ((A i).relIndex (A j) : ℂ)

theorem mem_pull {b a : G} {B : Subgroup G} : a ∈ pull b B ↔ b*a*b⁻¹ ∈ B := Iff.rfl

theorem pull_mono (b : G) : Monotone (pull b) :=
  fun _ _ h _ hx => h (mem_pull.mp hx)

theorem pull_mul (b c : G) (B : Subgroup G) : pull (b*c) B = pull c (pull b B) := by
  ext a
  simp only [mem_pull,mul_inv_rev,mul_assoc]

theorem pull_one (B : Subgroup G) : pull 1 B = B := by
  ext a
  simp only [mem_pull,one_mul,inv_one,mul_one]

theorem pull_inf (b : G) (B C : Subgroup G) : pull b (B ⊓ C) = pull b B ⊓ pull b C := rfl

theorem pull_index (b : G) (B C : Subgroup G) :
    (pull b B).relIndex (pull b C) = B.relIndex C := by
  unfold pull
  rw [Subgroup.relIndex_comap,Subgroup.map_comap_eq_self_of_surjective]
  exact (MulAut.conj b).surjective

theorem pull_index_ne {A : ℕ → Subgroup G} (b : G)
    (hf : ∀ i j, (A i).relIndex (A j) ≠ 0)
    (hi : ∀ i, ∃ j, pull b⁻¹ (A i) ≤ A j) (i j : ℕ) :
    (pull b (A i)).relIndex (A j) ≠ 0 := by
  obtain ⟨l,hl⟩ := hi j
  have h := pull_mono b hl
  rw [← pull_mul,inv_mul_cancel,pull_one] at h
  have hf' := hf i l
  rw [← pull_index b] at hf'
  exact fun hz => hf' (Subgroup.relIndex_eq_zero_of_le_right h hz)

theorem index_tower {B C D : Subgroup G} (h : B ≤ C) (h' : C ≤ D) :
    (B.relIndex D : ℂ) = (B.relIndex C : ℂ) * (C.relIndex D : ℂ) := by
  rw [← Nat.cast_mul,Subgroup.relIndex_mul_relIndex _ _ _ h h']

theorem Modulus.ne_zero {A : ℕ → Subgroup G} {b : G} {μ : ℂ} (h : Modulus A b μ)
    (hf : ∀ i j, (A i).relIndex (A j) ≠ 0)
    (hi : ∀ i, ∃ j, pull b⁻¹ (A i) ≤ A j) : μ ≠ 0 := by
  obtain ⟨i,j,_,_,rfl⟩ := h
  exact div_ne_zero (Nat.cast_ne_zero.mpr (pull_index_ne b hf hi i j))
    (Nat.cast_ne_zero.mpr (hf i j))

end IT
end

noncomputable section
namespace IW
open Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ}
    {g : G →* M k n} {a b c : G} {D : WittMap k n} {pr : P k n →ₗ[k] A k n}

theorem tri_frame (hQ : ∀ x y u, Q (D (x,y,u)) = (∑ i, x i * y i) + Q (D (0,0,u)) ∧
      pr (D (x,y,u)) = x)
    (hf : ∀ i, frame g a i = D (Pi.single i 1,0,0))
    (hbor : ∀ i, ∃ u : A k n,
      (g b).mulVec (D (Pi.single i 1,0,0)) = D (u,0,0) ∧ ∀ j, i < j → u j = 0) :
    let c := a*b*a⁻¹
    (∀ j : Fin (n-1), ∀ l : I n, (∀ t : Fin (n-1), t ≤ j → l ≠ e (Inert.tail t)) →
      g c l (e (Inert.tail j)) = 0) ∧
    ∀ j, g c (e (Inert.tail j)) (e (Inert.tail j)) =
      pr ((g b).mulVec (D (Pi.single j 1,0,0))) j := by
  let c := a*b*a⁻¹
  choose u hu hzero using hbor
  have he (j : Fin (n-1)) (l : I n) :
      g c l (e (Inert.tail j)) = ∑ t, u j t * std (k:=k) (e (Inert.tail t)) l := by
    rw [← mul_std (g c) l _,show c = a*b*a⁻¹ from rfl,map_mul,← Matrix.mulVec_mulVec]
    change (g (a*b)).mulVec (frame g a j) l = _
    rw [hf,map_mul,← Matrix.mulVec_mulVec,hu,frame_expansion hf,Finset.sum_apply]
    rfl
  constructor
  · intro j l hl
    change g c l _ = 0
    rw [he]
    apply Finset.sum_eq_zero
    intro t _
    rcases le_or_gt t j with ht|ht
    · rw [std_ap,ite_eq_right (hl _ ht),mul_zero]
    rw [hzero j t ht,zero_mul]
  intro j
  change g c (e (Inert.tail j)) _ = _
  rw [he,hu,(hQ _ _ _).2,Finset.sum_eq_single j]
  · rw [std_ap,ite_eq_left rfl,mul_one]
  · intro i _ hi
    rw [std_ap,ite_eq_right,mul_zero]
    intro h
    have he : Inert.tail j = Inert.tail i := Sum.inl.inj h
    have ht := congrArg Fin.val he
    dsimp only [Inert.tail] at ht
    omega
  simp

theorem normal_S (hg : model g) (hc : Diag g c) (ht : (g c).BlockTriangular (τ n)) :
    IT.pull c (Szero hg) = Szero hg := by
  ext x
  change (U g (c*x*c⁻¹) ∧ (g (c*x*c⁻¹)).BlockTriangular (τ n)) ↔
    U g x ∧ (g x).BlockTriangular (τ n)
  rw [left_u_iff hg hc.tri]
  apply and_congr_right
  intro _
  constructor
  · intro h
    have he := tri_mul (tri_mul (tri_inv hg ht) h) ht
    simpa only [← mul_assoc,inv_mul_cancel_left,inv_mul_cancel,one_mul,inv_mul_cancel_right]
      using he
  intro h
  exact tri_mul (tri_mul ht h) (tri_inv hg ht)

theorem frame_normal (hn : 2 ≤ n) (hg : model g)
    (hQ : ∀ x y u, Q (D (x,y,u)) = (∑ i, x i * y i) + Q (D (0,0,u)) ∧
      pr (D (x,y,u)) = x)
    (ha : MiddleIso (g a)) (hf : ∀ i, frame g a i = D (Pi.single i 1,0,0))
    (hb : MiddleIso (g b))
    (hbor : ∀ i, ∃ u : A k n,
      (g b).mulVec (D (Pi.single i 1,0,0)) = D (u,0,0) ∧ ∀ j, i < j → u j = 0) :
    IT.pull (a*b*a⁻¹) (Szero hg) = Szero hg := by
  have hd := middle_diag hg ha
  have hc := (hd.mul (middle_diag hg hb)).mul (hd.inv hg)
  exact normal_S hg hc (tau_tri hn hg hc (tri_frame hQ hf hbor).1)

end IW
end

noncomputable section
namespace IW
open Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ}
    {g : G →* M k n} {a c : G}

theorem MiddleIso.inv (hg : model g) (ha : MiddleIso (g a)) : MiddleIso (g a⁻¹) := by
  refine ⟨mq hg _,?_⟩
  intro i hi
  have e := congrArg (g a⁻¹).mulVec (ha.2 i hi)
  rw [Matrix.mulVec_mulVec,← map_mul,inv_mul_cancel,map_one,Matrix.one_mulVec] at e
  exact e.symm

theorem MiddleIso.pre (ha : MiddleIso (g a)) (i : Fin n) :
    (g a).mulVec (std (e (Inert.pre i))) = std (e (Inert.pre i)) :=
  ha.2 _ (show lev n (e (Inert.pre i)) ≠ n by rw [lev_pre];omega)

theorem MiddleIso.conj (hg : model g) (ha : MiddleIso (g a)) (hc : MiddleIso (g c)) :
    MiddleIso (g (a*c*a⁻¹)) := by
  rw [map_mul,map_mul]
  exact (ha.mul hc).mul (ha.inv hg)

theorem Diag.pull_S (hg : model g) (ha : Diag g a) :
    IT.pull a (Szero hg) ≤ IT.unip g := by
  intro x hx
  exact (left_u_iff hg ha.tri).mp (IT.mem_pull.mp hx).1

theorem lev_tau_unique (hn : 2 ≤ n) {i : I n} (j : Fin (n-1)) (hi : lev n i = n)
    (ht : τ n i = τ n (e (Inert.tail j))) : i = e (Inert.tail j) := by
  rw [tau_tail] at ht
  rcases tau_low hn (show τ n i < n by omega) with ⟨l,rfl⟩|⟨l,rfl⟩
  · rw [lev_pre_f] at hi
    omega
  rw [tau_tail] at ht
  rw [Fin.ext ht]

theorem Diag.tail_inv (hn : 2 ≤ n) (hg : model g) (hc : Diag g c)
    (ht : (g c).BlockTriangular (τ n)) (j : Fin (n-1)) :
    g c⁻¹ (e (Inert.tail j)) (e (Inert.tail j)) *
      g c (e (Inert.tail j)) (e (Inert.tail j)) = 1 := by
  let i := e (Inert.tail j)
  have he : (g c⁻¹ * g c) i i = 1 := by
    rw [← map_mul,inv_mul_cancel,map_one,Matrix.one_apply_eq]
  rw [Matrix.mul_apply,Finset.sum_eq_single i] at he
  · exact he
  · intro l _ hl
    by_cases h : lev n l = lev n i
    · rcases lt_trichotomy (τ n l) (τ n i) with h'|h'|h'
      · rw [tri_inv hg ht h',zero_mul]
      · exact (hl (lev_tau_unique hn j (h.trans (lev_tail j)) h')).elim
      rw [ht h',mul_zero]
    rw [hc l i h,mul_zero]
  simp

theorem Diag.tail_ne (hn : 2 ≤ n) (hg : model g) (hc : Diag g c)
    (ht : (g c).BlockTriangular (τ n)) (j : Fin (n-1)) :
    g c (e (Inert.tail j)) (e (Inert.tail j)) ≠ 0 :=
  right_ne_zero_of_mul_eq_one (hc.tail_inv hn hg ht j)

end IW
end

noncomputable section
namespace Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ}
    {g : G →* M k n} {a b : G}

def uL (i : Fin (n-1)) := e (lft i)
def uR (i : Fin (n-1)) := e (rgt i)
theorem ul_ne (i : Fin (n-1)) : uL i ≠ uR i := by
  intro h
  have he := congrArg (grad n) h
  change grade n (2*n) (e (lft i)) = grade n (2*n) (e (rgt i)) at he
  rw [ge,ge] at he
  dsimp only [lft,rgt] at he
  omega

def blockDet (g : G →* M k n) (a : G) (i : Fin (n-1)) :=
  g a (uL i) (uL i) * g a (uR i) (uR i) - g a (uL i) (uR i) * g a (uR i) (uL i)

theorem entry_mul (ha : Par g a) (hb : Par g b) (i : Fin (n-1))
    (x y : I n) (hx : level n x = i.val) (hy : level n y = i.val) :
    g (a*b) x y = g a x (uL i)*g b (uL i) y + g a x (uR i)*g b (uR i) y := by
  rw [map_mul,Matrix.mul_apply,← Finset.add_sum_erase _ _ (Finset.mem_univ (uL i))]
  have ht : uR i ∈ Finset.univ.erase (uL i) :=
    Finset.mem_erase.mpr ⟨(ul_ne i).symm,Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ ht]
  have hz (l : I n) (hl : l ∈ (Finset.univ.erase (uL i)).erase (uR i)) :
      g a x l * g b l y = 0 := by
    rcases lt_trichotomy (level n l) i.val with hl'|hl'|hl'
    · rw [ha (hl'.trans_eq hx.symm),zero_mul]
    · rcases level_pair i l hl' with he|he
      · exact (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl) he).elim
      exact (Finset.ne_of_mem_erase hl he).elim
    rw [hb (hy.trans_lt hl'),mul_zero]
  rw [Finset.sum_eq_zero hz,add_zero]

theorem blockDet_mul (ha : Par g a) (hb : Par g b) (i : Fin (n-1)) :
    blockDet g (a*b) i = blockDet g a i * blockDet g b i := by
  rw [blockDet,blockDet,blockDet,
    entry_mul ha hb i (uL i) (uL i) (level_l i) (level_l i),entry_mul ha hb i (uR i) (uR i) (level_r i) (level_r i),
    entry_mul ha hb i (uL i) (uR i) (level_l i) (level_r i),entry_mul ha hb i (uR i) (uL i) (level_r i) (level_l i)]
  ring

theorem lone_mul (hn : 2 ≤ n) (ha : Par g a) (hb : Par g b) :
    g (a*b) (e (lo hn)) (e (lo hn)) =
      g a (e (lo hn)) (e (lo hn)) * g b (e (lo hn)) (e (lo hn)) := by
  rw [map_mul,Matrix.mul_apply,Finset.sum_eq_single (e (lo hn))]
  · intro j _ hj
    rcases lt_trichotomy (level n j) (n-1) with h|h|h
    · rw [ha (h.trans_eq (level_lo hn).symm),zero_mul]
    · exact (hj (level_single hn j h)).elim
    rw [hb ((level_lo hn).trans_lt h),mul_zero]
  simp

theorem blockDet_b (ha : B g a) (i : Fin (n-1)) :
    blockDet g a i = g a (uL i) (uL i) * g a (uR i) (uR i) := by
  have he : g a (uR i) (uL i) = 0 :=
    bentry ha (rgt i) (lft i) (by dsimp [rgt,lft];omega)
  rw [blockDet,he,mul_zero,sub_zero]

theorem blockDet_one (g : G →* M k n) (i : Fin (n-1)) : blockDet g 1 i = 1 := by
  rw [blockDet_b (bone g),map_one,Matrix.one_apply_eq,Matrix.one_apply_eq,one_mul]

theorem blockDet_ne (hg : model g) (ha : Par g a) (i : Fin (n-1)) :
    blockDet g a i ≠ 0 := by
  apply left_ne_zero_of_mul_eq_one (b:=blockDet g a⁻¹ i)
  rw [← blockDet_mul ha (tri_inv hg ha),mul_inv_cancel,blockDet_one]

theorem lone_ne (hg : model g) (hn : 2 ≤ n) (ha : Par g a) :
    g a (e (lo hn)) (e (lo hn)) ≠ 0 := by
  apply left_ne_zero_of_mul_eq_one (b:=g a⁻¹ (e (lo hn)) (e (lo hn)))
  rw [← lone_mul hn ha (tri_inv hg ha),mul_inv_cancel,map_one,Matrix.one_apply_eq]

theorem blockDet_int (hu : ∀ x y : k, ‖x+y‖ ≤ max ‖x‖ ‖y‖) (ha : K g a)
    (i : Fin (n-1)) : ‖blockDet g a i‖ ≤ 1 := by
  have hh (x y j l : I n) : ‖g a x y * g a j l‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (ha j l)).trans (ha x y)
  rw [blockDet,sub_eq_add_neg]
  exact (hu _ _).trans (max_le (hh _ _ _ _) (by rw [norm_neg];apply hh))

end Inert
end

noncomputable section
namespace Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n q : ℕ}
    {g : G →* M k n} {a b : G} {ord : k → ℤ} {π : k}
    {hn : 2 ≤ n} {α : J n → ℂ}

abbrev PairIx (n : ℕ) := ((Fin (n-1) ⊕ Fin (n-1)) ⊕ (Unit ⊕ Unit))
def pairIx (hn : 2 ≤ n) : PairIx n → J n :=
  Sum.elim (Sum.elim lft rgt) (Sum.elim (fun _ => lo hn) (fun _ => hi hn))

theorem pairBij (hn : 2 ≤ n) : Function.Bijective (pairIx hn) := by
  constructor
  · rintro ((i|i)|⟨⟩|⟨⟩) ((j|j)|⟨⟩|⟨⟩) h <;>
      have he := congrArg Fin.val h <;>
      simp only [pairIx,Sum.elim_inl,Sum.elim_inr,lft,rgt,lo,hi] at he
    all_goals first | rfl | omega | (have h' : i=j := Fin.ext (by omega);rw [h'])
  intro j
  rcases jcases hn j with ⟨i,rfl|rfl⟩|rfl|rfl
  · exact ⟨Sum.inl (Sum.inl i),rfl⟩
  · exact ⟨Sum.inl (Sum.inr i),rfl⟩
  · exact ⟨Sum.inr (Sum.inl ()),rfl⟩
  · exact ⟨Sum.inr (Sum.inr ()),rfl⟩

theorem split_prod {R : Type} [CommMonoid R] (hn : 2 ≤ n) (u : J n → R) :
    (∏ j, u j) = (∏ i : Fin (n-1), u (lft i) * u (rgt i)) * (u (lo hn)*u (hi hn)) := by
  have h := (Equiv.prod_comp (Equiv.ofBijective (pairIx hn) (pairBij hn)) u).symm
  simpa only [Equiv.ofBijective_apply,pairIx,Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr,
    Fintype.prod_unique,Finset.prod_mul_distrib] using h

def pwt (g : G →* M k n) (ord : k → ℤ) (q : ℕ) (hn : 2 ≤ n) (α : J n → ℂ) (a : G) :=
  (∏ i : Fin (n-1), fac q α i ^ ord (blockDet g a i)) * (-(q:ℂ)⁻¹) ^ dv g ord a (lo hn)

theorem pwt_b (s : Scale k q ord π) (hg : model g) (p : Parameters hn α)
    (ha : B g a) : pwt g ord q hn α a = chi g ord (par q hn α) a := by
  rw [chi,ev,split_prod hn]
  have h := par_end s.qnz p
  rw [h.1,h.2,one_zpow,mul_one]
  apply congrArg (· * _)
  apply Finset.prod_congr rfl
  intro i _
  have he := par_eq s.qnz p i
  have hnz : fac q α i ≠ 0 := he.1 ▸ par_ne s.qnz p (lft i)
  rw [he.1,he.2,blockDet_b ha,s.ord_mul (bne hg ha _) (bne hg ha _),zpow_add₀ hnz]
  rfl

theorem pwt_mul (s : Scale k q ord π) (hg : model g) (p : Parameters hn α)
    (ha : Par g a) (hb : Par g b) :
    pwt g ord q hn α (a*b) = pwt g ord q hn α a * pwt g ord q hn α b := by
  have he (i : Fin (n-1)) :
      fac q α i ^ ord (blockDet g (a*b) i) =
      fac q α i ^ ord (blockDet g a i) * fac q α i ^ ord (blockDet g b i) := by
    have hnz : fac q α i ≠ 0 := div_ne_zero (p.ne _) (pow_ne_zero _ s.qnz)
    rw [blockDet_mul ha hb,s.ord_mul (blockDet_ne hg ha i) (blockDet_ne hg hb i),zpow_add₀ hnz]
  unfold pwt
  simp_rw [he]
  rw [Finset.prod_mul_distrib,dv,lone_mul hn ha hb,
    s.ord_mul (lone_ne hg hn ha) (lone_ne hg hn hb),zpow_add₀ (neg_ne_zero.mpr (inv_ne_zero s.qnz)),
    mul_mul_mul_comm]
  rfl

theorem pwt_int (s : Scale k q ord π) (hg : model g) (hn : 2 ≤ n) (α : J n → ℂ)
    (ha : Par g a) (hk : K g a) : pwt g ord q hn α a = 1 := by
  have hb := tri_inv hg ha
  have hi := kinv s.ds.na hg hk
  have he (x y : k) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h : x*y = 1) : ord x = 0 := by
    apply s.ord_norm
    apply le_antisymm hx
    exact (show 1 = ‖x‖ * ‖y‖ by rw [← norm_mul,h,norm_one]).le.trans
      (mul_le_of_le_one_right (norm_nonneg _) hy)
  have hd (i : Fin (n-1)) : ord (blockDet g a i) = 0 :=
    he _ _ (blockDet_int s.ds.na hk i) (blockDet_int s.ds.na hi i)
      (by rw [← blockDet_mul ha hb,mul_inv_cancel,blockDet_one])
  have hl : dv g ord a (lo hn) = 0 :=
    he _ _ (hk _ _) (hi (e (lo hn)) (e (lo hn)))
      (by rw [← lone_mul hn ha hb,mul_inv_cancel,map_one,Matrix.one_apply_eq])
  simp [pwt,hd,hl]

theorem pwt_phi (s : Scale k q ord π) (hg : model g) (h : BK g) (p : Parameters hn α)
    (ha : Par g a) : phi h ord (par q hn α) a = pwt g ord q hn α a := by
  obtain ⟨b,hb,hk⟩ := h a
  rw [phi_at s hg h _ _ hb hk,← pwt_b s hg p hb]
  have hh := bpar hb
  have hx := pwt_mul s hg p hh (tri_mul (tri_inv hg hh) ha)
  rw [mul_inv_cancel_left,pwt_int s hg _ _ (tri_mul (tri_inv hg hh) ha) hk,mul_one] at hx
  exact hx.symm

theorem phi_par (s : Scale k q ord π) (hg : model g) (h : BK g) (p : Parameters hn α)
    (ha : Par g a) (x : G) :
    phi h ord (par q hn α) (a*x) = pwt g ord q hn α a * phi h ord (par q hn α) x := by
  obtain ⟨b,hb,hk⟩ := h x
  have he := phi_k s hg h (par q hn α) (a*b) _ hk
  rw [mul_assoc,mul_inv_cancel_left] at he
  rw [he,pwt_phi s hg h p (tri_mul ha (bpar hb)),pwt_mul s hg p ha (bpar hb),
    phi_at s hg h _ x hb hk,pwt_b s hg p hb]

end Inert
end

noncomputable section
namespace Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n q : ℕ}
    {g : G →* M k n} {a b u r : G} {ord : k → ℤ} {π : k}
    {hn : 2 ≤ n} {α : J n → ℂ} {X : Submodule ℂ (G → ℂ)}

def Covariant (g : G →* M k n) (ord : k → ℤ) (q : ℕ) (hn : 2 ≤ n) (α : J n → ℂ)
    (X : Submodule ℂ (G → ℂ)) :=
  ∀ x : ↥X, ∀ a, Par g a → ∀ y, x.val (a*y) = pwt g ord q hn α a * x.val y

theorem covariant (s : Scale k q ord π) (hg : model g) (h : BK g) (p : Parameters hn α)
    (hx : X = Submodule.span ℂ (Set.range fun a x => phi h ord (par q hn α) (x*a))) :
    Covariant g ord q hn α X := by
  intro x a ha y
  have H (u : G → ℂ) (hu : u ∈ X) : u (a*y) = pwt g ord q hn α a * u y := by
    rw [hx] at hu
    induction hu using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨b,rfl⟩ := hf
      dsimp only
      rw [mul_assoc,phi_par s hg h p ha]
    | zero => simp
    | add u v _ _ hu hv => simp only [Pi.add_apply,hu,hv,mul_add]
    | smul c u _ hu => simp only [Pi.smul_apply,smul_eq_mul,hu,mul_left_comm]
  exact H x.val x.property

theorem Covariant.zeros (h : Covariant g ord q hn α X) (x : ↥X) (a : G) (ha : Par g a)
    (y : G) (hy : x.val y = 0) : x.val (a*y) = 0 := by rw [h x a ha y,hy,mul_zero]

theorem Covariant.nonzero (h : Covariant g ord q hn α X) (x : ↥X) (a : G) (ha : Par g a)
    (y : G) (hy : x.val (a*y) ≠ 0) : x.val y ≠ 0 := fun h' => hy (h.zeros x a ha y h')

theorem pwt_trivial (s : Scale k q ord π) (hn : 2 ≤ n) (α : J n → ℂ)
    (hd : ∀ i, g a i i = 1)
    (hoff : ∀ i j, i ≠ j → g a i j = 0 ∨ g a j i = 0) :
    pwt g ord q hn α a = 1 := by
  have he (i : Fin (n-1)) : blockDet g a i = 1 := by
    rw [blockDet,hd,hd,one_mul,mul_eq_zero.mpr (hoff _ _ (ul_ne i)),sub_zero]
  simp [pwt,dv,he,hd,s.ord_one]

theorem pwt_mono (s : Scale k q ord π) (hn : 2 ≤ n) (α : J n → ℂ)
    {w : Equiv.Perm (I n)} (hr : MonoRep g w r) (hu : U g u) :
    pwt g ord q hn α (r*u*r⁻¹) = 1 := by
  apply pwt_trivial s
  · intro i
    obtain ⟨j,rfl⟩ := w.surjective i
    rw [hr.fdiag,hu _ _ le_rfl,ite_eq_left rfl]
  intro i j hij
  obtain ⟨l,rfl⟩ := w.surjective i
  obtain ⟨m,rfl⟩ := w.surjective j
  have hl : l ≠ m := fun h => hij (congrArg _ h)
  rw [hr.forward,hr.forward]
  rcases le_total (lev n m) (lev n l) with h|h
  · exact Or.inl ((hu l m h).trans (ite_eq_right hl))
  exact Or.inr ((hu m l h).trans (ite_eq_right hl.symm))

theorem MonoRep.invariant (s : Scale k q ord π) {w : Equiv.Perm (I n)} (hr : MonoRep g w r)
    (hc : Covariant g ord q hn α X) (x : ↥X) (hu : U g u)
    (hb : (g u).BlockTriangular (level n ∘ w)) (a : G) :
    x.val (r*u*a) = x.val (r*a) := by
  have h := hc x _ ((hr.ftri _ _).mpr hb) (r*a)
  rw [pwt_mono s hn α hr hu,one_mul,mul_assoc (r*u),inv_mul_cancel_left] at h
  exact h

end Inert
end

noncomputable section
namespace IW
open Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n q : ℕ}
    {g : G →* M k n} {r c : G} {ord : k → ℤ} {π : k} {α : J n → ℂ}

theorem par_member (hg : model g) (hn : 2 ≤ n) (hr : MonoRep g (wStd hn) r)
    (ht : (g c).BlockTriangular (τ n)) : r*c*r⁻¹ ∈ parSub hg := by
  apply (hr.ftri c (level n)).mpr
  rwa [level_w hn]

theorem w_first (hn : 2 ≤ n) (i : Fin n) :
    wStd hn (f (Inert.pre i)) = e (first i) := by
  change wStd hn (bar (e (Inert.pre i))) = e (first i)
  rw [signed_std hn,wStd_pre]
  rfl

theorem fixed_fpre (hc : MiddleIso (g c)) (i : Fin n) :
    (g c).mulVec (std (f (Inert.pre i))) = std (f (Inert.pre i)) :=
  hc.2 _ (show lev n (f (Inert.pre i)) ≠ n by rw [lev_pre_f];omega)

theorem first_diag (hn : 2 ≤ n) (hr : MonoRep g (wStd hn) r)
    (hc : MiddleIso (g c)) (i : Fin n) :
    g (r*c*r⁻¹) (e (first i)) (e (first i)) = 1 := by
  rw [← w_first hn,hr.fdiag,← mul_std (g c) _ _,fixed_fpre hc,std_ap,ite_eq_left rfl]

theorem block_weight (hn : 2 ≤ n) (hr : MonoRep g (wStd hn) r)
    (hc : MiddleIso (g c)) (j : Fin (n-1)) :
    blockDet g (r*c*r⁻¹) j = g c (e (Inert.tail j)) (e (Inert.tail j)) := by
  have he : g (r*c*r⁻¹) (uL j) (uL j) = 1 := first_diag hn hr hc (skip j)
  have hR : uR j = wStd hn (e (Inert.tail j)) := (wStd_tail hn _).symm
  have hL : uL j = wStd hn (f (Inert.pre (skip j))) := (w_first hn (skip j)).symm
  have hz : g (r*c*r⁻¹) (uR j) (uL j) = 0 := by
    rw [hR,hL,hr.forward,← mul_std (g c) _ _,fixed_fpre hc,std_ap,ite_eq_right]
    intro h
    cases h
  rw [blockDet,he,hz,mul_zero,sub_zero,one_mul,hR,hr.fdiag]

theorem par_weight (s : Scale k q ord π) (_hg : model g) (hn : 2 ≤ n)
    (_ha : Parameters hn α) (hr : MonoRep g (wStd hn) r)
    (hc : MiddleIso (g c)) (_ht : (g c).BlockTriangular (τ n)) :
    pwt g ord q hn α (r*c*r⁻¹) =
      ∏ j : Fin (n-1), fac q α j ^ ord (g c (e (Inert.tail j)) (e (Inert.tail j))) := by
  have he := first_diag hn hr hc (lastP hn)
  rw [first_last] at he
  rw [pwt,dv,he,s.ord_one,zpow_zero,mul_one]
  exact Finset.prod_congr rfl (fun j _ => by rw [block_weight hn hr hc])

theorem scalar_weight (s : Scale k q ord π) (α : J n → ℂ) (d : Fin (n-1) → k) :
    (∏ j : Fin (n-1), fac q α j ^ ord (d j)) *
      (1 / ∏ j : Fin (n-1), (q : ℂ) ^ (-((n-j.val : ℕ) : ℤ) * ord (d j))) =
      ∏ j : Fin (n-1), (α (lft j) / (q : ℂ)^(n-1-j.val)) ^ ord (d j) := by
  rw [one_div,← Finset.prod_inv_distrib,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rw [neg_mul,zpow_neg,inv_inv,zpow_mul,zpow_natCast,← mul_zpow,fac,
    show 2*n-2*j.val-1 = n-1-j.val + (n-j.val) by omega,pow_add,← div_div,
    div_mul_cancel₀ _ (pow_ne_zero _ s.qnz)]

end IW
end

end LiuInert
