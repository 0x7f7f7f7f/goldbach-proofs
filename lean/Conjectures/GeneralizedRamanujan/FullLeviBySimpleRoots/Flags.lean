import Conjectures.GeneralizedRamanujan.FullLeviBySimpleRoots.ProjectiveOrbits
import Conjectures.GeneralizedRamanujan.FullLeviBySimpleRoots.Reflections
import Conjectures.GeneralizedRamanujan.FullLeviBySimpleRoots.Semisimple

/- SPDX-License-Identifier: Apache-2.0 -/

section
namespace FL
noncomputable section
open ResearchSupport.Defs.Ramanujan.C3
open PI PI.SS Module
open scoped commutatorElement
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]

abbrev PForm (K V I : Type) [Field K] [AddCommGroup V] [Module K V] :=
  AlternatingMap K (Dual K V) K I

abbrev FlagPairs (n : ℕ) := Σ j : Fin n, Fin j.val

abbrev FP (K : Type) [Field K] (n : ℕ) :=
  PForm K (Module.End K (Fin n → K)) (FlagPairs n)

variable {I : Type}

theorem pform_finite [Fintype I] : Module.Finite K (PForm K V I) := by
  classical
  let u : PForm K V I →ₗ[K] ((I → Dual K V) →ₘₗ[K] K) :=
    AlternatingMap.toMultilinearMapLM
  exact Module.Finite.of_injective u fun x y h =>
    AlternatingMap.ext fun t => DFunLike.congr_fun h t

theorem fp_finite (K : Type) [Field K] (n : ℕ) : Module.Finite K (FP K n) :=
  pform_finite

theorem pair_card (n : ℕ) : Fintype.card (FlagPairs n) = n*(n-1)/2 := by
  change Fintype.card (Σ j : Fin n, Fin j.val) = _
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i),Finset.sum_range_id]

def wedgeAct (I : Type) : End K V →* End K (PForm K V I) where
  toFun x := {
    toFun := fun f => f.compLinearMap x.dualMap
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  map_one' := by
    apply LinearMap.ext
    intro x
    apply AlternatingMap.ext
    intro u
    rfl
  map_mul' x y := by
    apply LinearMap.ext
    intro f
    apply AlternatingMap.ext
    intro u
    rfl

def value (u : I → Dual K V) : Dual K (PForm K V I) where
  toFun p := p u
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [DecidableEq I]

def contract (f : I → Dual K V) (i : I) : PForm K V I →ₗ[K] V where
  toFun p := (evalEquiv K V).symm (p.toMultilinearMap.toLinearMap f i)
  map_add' a b := by rw [← map_add];rfl
  map_smul' c a := by rw [RingHom.id_apply,← map_smul];rfl

theorem contract_val (p : PForm K V I) (f : I → Dual K V) (i : I) (l : Dual K V) :
    l (contract f i p) = p (Function.update f i l) := by
  have he := (evalEquiv K V).apply_symm_apply (p.toMultilinearMap.toLinearMap f i)
  exact DFunLike.congr_fun he l

theorem contract_wedge (p : PForm K V I) (X : End K V) (f : I → Dual K V) (i : I) :
    contract f i (wedgeAct I X p) = X (contract (fun j => X.dualMap (f j)) i p) := by
  apply (evalEquiv K V).injective
  apply LinearMap.ext
  intro l
  change l (contract f i _) = (X.dualMap l) (contract _ i p)
  rw [contract_val,contract_val]
  change p (fun j => X.dualMap (Function.update f i l j)) = _
  congr 1
  funext j
  by_cases hj : j = i
  · subst j; simp
  simp [Function.update_of_ne hj]

def imageSpace (p : PForm K V I) : Submodule K V :=
  Submodule.span K (Set.range fun j : (I → Dual K V) × I => contract j.1 j.2 p)

theorem in_image (p : PForm K V I) (f : I → Dual K V) (i : I) :
    contract f i p ∈ imageSpace p := Submodule.subset_span ⟨(f,i),rfl⟩

theorem image_lower [Fintype I] (p : PForm K V I) (hp : p ≠ 0) :
    Fintype.card I ≤ finrank K (imageSpace p) := by
  obtain ⟨f,hf⟩ : ∃ f, p f ≠ 0 := by
    by_contra! h
    exact hp (AlternatingMap.ext h)
  let x : I → imageSpace p := fun i => ⟨_,in_image p f i⟩
  let y : I → Dual K (imageSpace p) :=
    fun i => (p f)⁻¹ • ((f i).comp (imageSpace p).subtype)
  suffices hi : LinearIndependent K x from hi.fintype_card_le_finrank
  apply LinearIndependent.of_pairwise_dual_eq_zero_one x y
  · intro i j h
    change (p f)⁻¹ * f i (contract f j p) = 0
    rw [contract_val,AlternatingMap.map_update_self p f h.symm,mul_zero]
  · intro i
    change (p f)⁻¹ * f i (contract f i p) = 1
    rw [contract_val,Function.update_eq_self,inv_mul_cancel₀ hf]

end
end FL
end

section
namespace FL
noncomputable section
open ResearchSupport.Defs.Ramanujan.C3
open PI PI.SS Module
open scoped commutatorElement
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]

variable {X J I : Type} (c : X → J → K)

theorem detect_regular (q : X → V) (L : I → Dual K V)
    (h : ∀ x : V, (∀ i, L i x = 0) → x = 0)
    (reg : ∀ i, RegOn c fun g => L i (q g)) (l : Dual K V) :
    RegOn c fun g => l (q g) := by
  let m : Dual K V →ₗ[K] (X → K) :=
    ⟨⟨fun z g => z (q g),fun _ _ => rfl⟩,fun _ _ => rfl⟩
  let S := (regAlg c).toSubmodule.comap m
  have hs : S = ⊤ := by
    apply Submodule.dualAnnihilator_eq_bot_iff.mp
    apply eq_bot_iff.mpr
    intro l' hl
    obtain ⟨x,rfl⟩ := (evalEquiv K V).surjective l'
    have hx : x = 0 := h x (fun i => ((Submodule.mem_dualCoannihilator x (Φ:=S)).mp hl) _ (show L i ∈ S from
      (mem_regAlg _ _).mpr (reg i)))
    rw [hx,map_zero]
    exact Submodule.zero_mem _
  apply (mem_regAlg _ _).mp
  exact show l ∈ S from hs.symm ▸ Submodule.mem_top

theorem alternating_regular [Fintype I] (p : PForm K V I)
    (x : X → I → Dual K V) (hx : ∀ i v, RegOn c fun g => x g i v) :
    RegOn c fun g => p (x g) := by
  classical
  let b := Module.finBasis K (Dual K V)
  have e (g : X) : p (x g) =
      ∑ f : I → Fin (finrank K (Dual K V)),
        (∏ i, b.coord (f i) (x g i)) * p (fun i => b (f i)) := by
    have hm : x g = fun i => ∑ j, b.coord j (x g i) • b j :=
      funext fun i => (b.sum_repr _).symm
    conv => lhs; rw [hm]
    change p.toMultilinearMap (fun i => ∑ j, _) = _
    rw [MultilinearMap.map_sum p.toMultilinearMap
      (fun i j => b.coord j (x g i) • b j)]
    refine Finset.sum_congr rfl fun f _ => ?_
    exact p.map_smul_univ (fun i => b.coord (f i) (x g i)) (fun i => b (f i))
  let R := regAlg c
  rw [funext e]
  apply (mem_regAlg _ _).mp
  have hprod (f : I → Fin (finrank K (Dual K V))) :
      (∏ i, (fun g => b.coord (f i) (x g i))) ∈ R := by
    apply R.prod_mem
    intro i _
    obtain ⟨v,hv⟩ := (evalEquiv K V).surjective (b.coord (f i))
    rw [← hv]
    exact (mem_regAlg _ _).mpr (hx i v)
  have H : (∑ f : I → Fin (finrank K (Dual K V)),
        (∏ i, (fun g => b.coord (f i) (x g i))) * (fun _ : X => p (fun i => b (f i)))) ∈ R :=
    R.sum_mem fun f _ => R.mul_mem (hprod f) (R.algebraMap_mem _)
  simpa only [Finset.sum_apply,Finset.prod_apply,Pi.mul_apply] using
    (show (fun g => (∑ f : I → Fin (finrank K (Dual K V)),
      (∏ i, (fun g => b.coord (f i) (x g i))) * (fun _ : X => p (fun i => b (f i)))) g) ∈ R from H)

variable {G : Type} [Group G] (q : G → J → K) (ρ : G →* End K V)

theorem wedge_regular (I : Type) [Fintype I] (h : Regular q ρ) :
    Regular q ((wedgeAct I).comp ρ) := by
  let _ : Module.Finite K (PForm K V I) := pform_finite
  have zero (f : PForm K V I) (hf : ∀ u, value u f = 0) : f = 0 :=
    AlternatingMap.ext hf
  intro p l
  constructor
  · refine detect_regular q (fun g => wedgeAct I (ρ g) p) value zero (fun u => ?_) l
    exact alternating_regular q p (fun g i => (ρ g).dualMap (u i)) fun i v => (h v (u i)).1
  · refine detect_regular q (fun g => wedgeAct I (ρ g⁻¹) p) value zero (fun u => ?_) l
    exact alternating_regular q p (fun g i => (ρ g⁻¹).dualMap (u i)) fun i v => (h v (u i)).2

end
end FL
end

section
namespace FL
noncomputable section
open ResearchSupport.Defs.Ramanujan.C3
open PI PI.SS Module
open scoped commutatorElement
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]

namespace Nil
variable (L : Submodule K (End K V))

def flag : ℕ → Submodule K V
  | 0 => ⊥
  | i+1 => ⨅ a : L, (flag i).comap a.val

omit [Module.Finite K V] in
theorem mem {i : ℕ} {x : V} :
    x ∈ flag L (i+1) ↔ ∀ a ∈ L, a x ∈ flag L i := by
  simp only [flag,Submodule.mem_iInf,Submodule.mem_comap,Subtype.forall]

omit [Module.Finite K V] in
theorem mono : Monotone (flag L) := by
  apply monotone_nat_of_le_succ
  intro i
  induction i with
  | zero => exact bot_le
  | succ i ih =>
    intro x hx
    exact (mem L).mpr fun a ha => ih ((mem L).mp hx a ha)

omit [Module.Finite K V] in
theorem persist {i : ℕ} (h : flag L i = flag L (i+1)) :
    ∀ j, i ≤ j → flag L i = flag L j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ j _ ih =>
    refine h.trans ?_
    conv => rhs;rw [flag,← ih]
    rfl

abbrev common := flag L 1

omit [Module.Finite K V] in
theorem kills (u : L) : common L ≤ LinearMap.ker u.val := by
  intro x hx
  exact (mem L).mp hx u.val u.property

def reduce : L →ₗ[K] End K (V ⧸ common L) where
  toFun u := (common L).mapQ (common L) u.val (fun {x} hx => by
    rw [Submodule.mem_comap,LinearMap.mem_ker.mp (kills L u hx)]
    exact Submodule.zero_mem _)
  map_add' u w := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := (common L).mkQ_surjective y
    change (common L).mkQ (u.val x + w.val x) = (common L).mkQ (u.val x) + (common L).mkQ (w.val x)
    exact map_add _ _ _
  map_smul' a u := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := (common L).mkQ_surjective y
    exact map_smul (common L).mkQ a (u.val x)

omit [Module.Finite K V] in
theorem reduce_apply (u : L) (v : V) :
    reduce L u ((common L).mkQ v) = (common L).mkQ (u.val v) := rfl

omit [Module.Finite K V] in
theorem kernel_val (u : LinearMap.ker (reduce L)) (x : V) : u.val.val x ∈ common L := by
  apply (Submodule.ker_mkQ (common L)).le
  rw [LinearMap.mem_ker,← reduce_apply,
      LinearMap.mem_ker.mp u.property,LinearMap.zero_apply]

def lower : LinearMap.ker (reduce L) →ₗ[K] ((V ⧸ common L) →ₗ[K] common L) where
  toFun u := (common L).liftQ (u.val.val.codRestrict (common L) (kernel_val L u)) (by
    intro x hx
    exact Subtype.ext (LinearMap.mem_ker.mp (kills L u.val hx)))
  map_add' u w := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := (common L).mkQ_surjective y
    rfl
  map_smul' a u := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := (common L).mkQ_surjective y
    rfl

omit [Module.Finite K V] in
theorem lower_inj : Function.Injective (lower L) := by
  intro u w he
  apply Subtype.ext
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  exact congrArg Subtype.val (LinearMap.congr_fun he ((common L).mkQ x))

theorem rank_ker : finrank K (LinearMap.ker (reduce L)) ≤
    finrank K (V ⧸ common L) * finrank K (common L) := by
  rw [← Module.finrank_linearMap K K]
  exact LinearMap.finrank_le_finrank_of_injective (lower_inj L)

omit [Module.Finite K V] in
theorem descend_mem (k : ℕ) (x : V) (hx : x ∈ flag L (k+1)) :
    (common L).mkQ x ∈ flag (LinearMap.range (reduce L)) k := by
  induction k generalizing x with
  | zero =>
    change (common L).mkQ x ∈ (⊥ : Submodule K _)
    rw [Submodule.mem_bot,← LinearMap.mem_ker,Submodule.ker_mkQ]
    exact hx
  | succ k ih =>
    apply (mem _).mpr
    rintro _ ⟨u,rfl⟩
    exact ih _ ((mem L).mp hx u.val u.property)

omit [Module.Finite K V] in
theorem descend_top (k : ℕ) (ht : flag L (k+1) = ⊤) :
    flag (LinearMap.range (reduce L)) k = ⊤ := by
  apply top_unique
  intro y _
  obtain ⟨x,rfl⟩ := (common L).mkQ_surjective y
  exact descend_mem L k x (by rw [ht];trivial)

end Nil
end
end FL
end

section
namespace FL
noncomputable section
open ResearchSupport.Defs.Ramanujan.C3
open PI PI.SS Module
open scoped commutatorElement
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]

namespace Nil

theorem combine_rank {u v d a b c : ℕ} (e : u+v=d)
    (h : b+c=a) (hb : 2*b+u ≤ u*u) (hc : c ≤ u*v) :
    2*a+d ≤ d*d ∧ (d*d ≤ 2*a+d → v ≤ 1 ∧ u*u ≤ 2*b+u) := by
  subst d a
  have hv : v ≤ v*v := by nlinarith
  refine ⟨by nlinarith,fun h' => ⟨?_,?_⟩⟩
  · by_contra! bad
    have : v < v*v := by nlinarith
    nlinarith
  · nlinarith

theorem nil_bound (k : ℕ) :
    ∀ {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]
      (L : Submodule K (End K V)), flag L k = ⊤ →
      2*finrank K L + finrank K V ≤ finrank K V*finrank K V ∧
      (finrank K V*finrank K V ≤ 2*finrank K L + finrank K V → finrank K V ≤ k) := by
  induction k with
  | zero =>
    intro V _ _ _ L h
    have hd : finrank K V = 0 := by
      have e : (⊥ : Submodule K V) = ⊤ := h
      simpa using (congrArg (fun s : Submodule K V => finrank K s) e).symm
    have hL := L.finrank_le
    change finrank K L ≤ finrank K (V →ₗ[K] V) at hL
    rw [Module.finrank_linearMap,hd] at hL
    simp [hd,show finrank K L = 0 by omega]
  | succ k ih =>
    intro V _ _ _ L h
    have hq := ih _ (descend_top L k h)
    have e := combine_rank (common L).finrank_quotient_add_finrank
      (reduce L).finrank_range_add_finrank_ker hq.1 (rank_ker L)
    refine ⟨e.1,fun ha => ?_⟩
    have hv := (e.2 ha).1
    have hu := hq.2 (e.2 ha).2
    have hx := (common L).finrank_quotient_add_finrank
    omega

theorem full_rank (L : Submodule K (End K V))
    (h : flag L (finrank K V) = ⊤)
    (hr : finrank K V*finrank K V ≤ 2*finrank K L + finrank K V) :
    ∀ i ≤ finrank K V, finrank K (flag L i) = i := by
  have hs (i : ℕ) (hi : i < finrank K V) :
      finrank K (flag L i) < finrank K (flag L (i+1)) := by
    apply Submodule.finrank_lt_finrank_of_lt
    apply lt_of_le_of_ne (mono L (Nat.le_succ _))
    intro he
    have e := (persist L he _ hi.le).trans h
    exact (not_le_of_gt hi) ((nil_bound (K:=K) i L e).2 hr)
  have ge (i j : ℕ) (hij : i ≤ j) (hj : j ≤ finrank K V) :
      finrank K (flag L i) + j ≤ finrank K (flag L j) + i := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih =>
      have h₁ := ih (by omega)
      have h₂ := hs j hj
      omega
  intro i hi
  have h₁ := ge 0 i (Nat.zero_le _) hi
  have h₂ := ge i (finrank K V) hi le_rfl
  rw [h,finrank_top] at h₂
  omega

end Nil
end
end FL
end

section
namespace FL
noncomputable section
open ResearchSupport.Defs.Ramanujan.C3
open PI PI.SS Module
open scoped commutatorElement
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]

variable {G J : Type} [Group G] (ρ : G →* End K V)

def adjointAction : G →* End K (End K V) where
  toFun g := {
    toFun := fun A => ρ g * A * ρ g⁻¹
    map_add' := by intro X Y; rw [mul_add,add_mul]
    map_smul' := by intro a X; rw [RingHom.id_apply,mul_smul_comm,smul_mul_assoc] }
  map_one' := by
    apply LinearMap.ext
    intro X
    change ρ 1 * X * ρ (1:G)⁻¹ = X
    rw [map_one,inv_one,map_one,one_mul,mul_one]
  map_mul' g h := by
    apply LinearMap.ext
    intro X
    change ρ (g*h) * X * ρ ((g*h)⁻¹) = ρ g * (ρ h * X * ρ h⁻¹) * ρ g⁻¹
    rw [map_mul,mul_inv_rev,map_mul]
    simp only [mul_assoc]

omit [Module.Finite K V] in
theorem adjoint_apply (g : G) (X : End K V) (v : V) :
    adjointAction ρ g X v = ρ g (X (ρ g⁻¹ v)) := rfl

def matrixProbe (u : V × Dual K V) : Dual K (End K V) where
  toFun f := u.2 (f u.1)
  map_add' _ _ := map_add _ _ _
  map_smul' _ _ := map_smul _ _ _

theorem adjoint_reg (q : G → J → K) (h : Regular q ρ) : Regular q (adjointAction ρ) := by
  let b := Module.finBasis K V
  let R := regAlg q
  have basic (u w : G → End K V)
      (hu : ∀ v l, RegOn q fun g => (l : Dual K V) (u g v))
      (hw : ∀ v l, RegOn q fun g => (l : Dual K V) (w g v))
      (X : End K V) (v : V) (l : Dual K V) :
      RegOn q (fun g => l (u g (X (w g v)))) := by
    have e (g : G) : l (u g (X (w g v))) =
        ∑ i, b.coord i (w g v) * l (u g (X (b i))) := by
      conv => lhs;rw [← b.sum_repr (w g v)]
      simp only [map_sum,map_smul,smul_eq_mul,Basis.coord_apply]
    rw [funext e]
    apply (mem_regAlg _ _).mp
    have hh : (∑ i, (fun g => b.coord i (w g v)) * (fun g => l (u g (X (b i))))) ∈ R :=
      R.sum_mem fun i _ => R.mul_mem ((mem_regAlg _ _).mpr (hw v (b.coord i)))
        ((mem_regAlg _ _).mpr (hu (X (b i)) l))
    rw [show (fun g => ∑ i, b.coord i (w g v) * l (u g (X (b i)))) =
        ∑ i, (fun g => b.coord i (w g v)) * (fun g => l (u g (X (b i)))) by
          funext g;rw [Finset.sum_apply];rfl]
    exact hh
  have zero (A : End K V) (hh : ∀ t, matrixProbe t A = 0) : A = 0 := by
    apply LinearMap.ext
    intro x
    apply (evalEquiv K V).injective
    rw [LinearMap.zero_apply,map_zero]
    exact LinearMap.ext fun l => hh (x,l)
  intro X l
  constructor
  · apply detect_regular q (fun g => adjointAction ρ g X) matrixProbe zero _ l
    rintro ⟨x,j⟩
    exact basic ρ (fun g => ρ g⁻¹) (fun v t => (h v t).1) (fun v t => (h v t).2) X x j
  · apply detect_regular q (fun g => adjointAction ρ g⁻¹ X) matrixProbe zero _ l
    rintro ⟨x,j⟩
    change RegOn q (fun g => j (ρ g⁻¹ (X (ρ g⁻¹⁻¹ x))))
    simp only [inv_inv]
    exact basic (fun g => ρ g⁻¹) ρ (fun v t => (h v t).2) (fun v t => (h v t).1) X x j

end
end FL
end

section
namespace FL
noncomputable section
open ResearchSupport.Defs.Ramanujan.C3
open PI PI.SS Module
open scoped commutatorElement
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]

variable {I : Type} [DecidableEq I]

abbrev kernelFlag (p : PForm K (End K V) I) := Nil.flag (imageSpace p)
abbrev flags (K V I : Type) [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] [DecidableEq I] :=
  {p : PForm K (End K V) I | kernelFlag p (finrank K V) = ⊤}

theorem kernel_succ (p : PForm K (End K V) I) {i : ℕ} {x : V} :
    x ∈ kernelFlag p (i+1) ↔
    ∀ (f : I → Dual K (End K V)) (j : I), contract f j p x ∈ kernelFlag p i := by
  rw [kernelFlag,Nil.mem]
  constructor
  · exact fun h f j => h _ (in_image p f j)
  intro h X hX
  unfold imageSpace at hX
  induction hX using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨⟨f,j⟩,rfl⟩ := ha
    exact h f j
  | zero => exact Submodule.zero_mem _
  | add u v _ _ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂
  | smul a v _ h' => exact Submodule.smul_mem _ a h'

theorem kernel_scale (p : PForm K (End K V) I) (a : K) (i : ℕ) :
    kernelFlag p i ≤ kernelFlag (a • p) i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    intro x hx
    rw [kernel_succ] at hx ⊢
    intro f j
    rw [map_smul,LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ (ih (hx f j))

def vc (K : Type) [Field K] {Y : Type} [AddCommGroup Y] [Module K Y] :
    Y → (Y →ₗ[K] K) → K := fun p l => l p

theorem contract_regular {q : PForm K (End K V) I → V}
    (hq : ∀ l : Dual K V, RegOn (vc K) fun p => l (q p))
    (f : I → Dual K (End K V)) (j : I) (l : Dual K V) :
    RegOn (vc K) fun p => l (contract f j p (q p)) := by
  let T := PForm K (End K V) I
  let b := Module.finBasis K V
  let R := regAlg (vc K (Y := T))
  let L (i) := (matrixProbe (b i,l)).comp (contract f j)
  have hr (i) : (fun p => L i p) ∈ R := (regGen (vc K) (L i)).property
  have e : (fun p => l (contract f j p (q p))) =
      ∑ i, (fun p => b.coord i (q p)) * (fun p => L i p) := by
    funext p
    conv => lhs;rw [← b.sum_repr (q p)]
    simp only [Finset.sum_apply,Pi.mul_apply,map_sum,map_smul,smul_eq_mul,Basis.coord_apply]
    rfl
  rw [e]
  exact (mem_regAlg _ _).mp (R.sum_mem fun i _ =>
    R.mul_mem ((mem_regAlg _ _).mpr (hq (b.coord i))) (hr i))

theorem kernel_specialize (s : Set (PForm K (End K V) I)) (p : PForm K (End K V) I)
    (hp : ∀ r : MvPolynomial (Dual K (PForm K (End K V) I)) K,
      (∀ w ∈ s, MvPolynomial.eval (vc K w) r = 0) → MvPolynomial.eval (vc K p) r = 0)
    (i : ℕ) (q : PForm K (End K V) I → V)
    (hq : ∀ l : Dual K V, RegOn (vc K) fun w => l (q w))
    (hm : ∀ w ∈ s, q w ∈ kernelFlag w i) :
    q p ∈ kernelFlag p i := by
  induction i generalizing q with
  | zero =>
    change q p = 0
    apply (evalEquiv K V).injective
    rw [map_zero]
    apply LinearMap.ext
    intro l
    obtain ⟨r,hr⟩ := hq l
    change l (q p) = 0
    change ∀ x, l (q x) = MvPolynomial.eval (vc K x) r at hr
    rw [hr]
    refine hp r fun w hw => ?_
    rw [← hr,show q w = 0 from hm w hw,map_zero]
  | succ i ih =>
    rw [kernel_succ]
    intro f j
    exact ih _ (contract_regular hq f j) (fun w hw => (kernel_succ w).mp (hm w hw) f j)

theorem closed_flags (K V I : Type) [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] [DecidableEq I] : ClosedCone K (flags K V I) := by
  constructor
  · intro a p hp
    exact top_unique ((show ⊤ ≤ kernelFlag p (finrank K V) from le_of_eq (Eq.symm hp)).trans
      (kernel_scale p a _))
  intro p hp
  apply top_unique
  intro x _
  exact kernel_specialize (flags K V I) p hp _ (fun _ => x)
    (fun l => ⟨MvPolynomial.C (l x),fun _ => MvPolynomial.eval_C _ |>.symm⟩)
    (fun w hw => (show ⊤ ≤ kernelFlag w (finrank K V) from le_of_eq (Eq.symm hw)) (Submodule.mem_top (x:=x)))

variable {G : Type} [Group G] (ρ : G →* End K V)
def flagAction (I : Type) : G →* End K (PForm K (End K V) I) :=
  (wedgeAct I).comp (adjointAction ρ)

theorem kernel_action (g : G) (p : PForm K (End K V) I) (i : ℕ) :
    ∀ x ∈ kernelFlag p i, ρ g x ∈ kernelFlag (flagAction ρ I g p) i := by
  induction i with
  | zero =>
    intro x hx
    change x = 0 at hx
    change ρ g x = 0
    rw [hx,map_zero]
  | succ i ih =>
    intro x hx
    rw [kernel_succ] at hx ⊢
    intro f j
    rw [flagAction,MonoidHom.comp_apply,contract_wedge,adjoint_apply,
      ← mul_apply_eq_comp (ρ g⁻¹),← map_mul,inv_mul_cancel,map_one,one_apply_eq_self]
    exact ih _ (hx _ _)

theorem stable_flags (g : G) (p : PForm K (End K V) I) (hp : p ∈ flags K V I) :
    flagAction ρ I g p ∈ flags K V I := by
  apply top_unique
  intro x _
  have h : ρ g⁻¹ x ∈ kernelFlag p (finrank K V) := by
    rw [show kernelFlag p _ = ⊤ from hp]
    trivial
  simpa only [←mul_apply_eq_comp,←map_mul,mul_inv_cancel,map_one,one_apply_eq_self] using
    kernel_action ρ g p _ _ h

theorem stable_line (g : G) (p : PForm K (End K V) I) (hp : p ≠ 0)
    (h : ∃ c : K, flagAction ρ I g p = c • p) :
    ∀ i, ∀ x ∈ kernelFlag p i, ρ g x ∈ kernelFlag p i := by
  obtain ⟨c,he⟩ := h
  have hn : c ≠ 0 := by
    intro hc
    apply hp
    rw [hc,zero_smul] at he
    simpa only [←mul_apply_eq_comp,←map_mul,inv_mul_cancel,map_one,one_apply_eq_self,map_zero] using
      congrArg (flagAction ρ I g⁻¹) he
  intro i x hx
  have hm := kernel_scale _ c⁻¹ i (kernel_action ρ g p i x hx)
  rwa [he,inv_smul_smul₀ hn] at hm

end
end FL
end

section
namespace FL
noncomputable section
open ResearchSupport.Defs.Ramanujan.C3
open PI PI.SS Module
open scoped commutatorElement
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]

section
variable {n : ℕ}

theorem flag_scale (F : ℕ → Submodule K V) (hm : Monotone F)
    (hd : ∀ i ≤ n, finrank K (F i) = i)
    (S : End K V) (hS : ∀ i, ∀ x ∈ F i, S x ∈ F i)
    (i : ℕ) (hi : i < n) (x : V) (hx : x ∈ F (i+1)) :
    ∃ a : K, S x - a • x ∈ F i := by
  by_cases h : x ∈ F i
  · exact ⟨0,by simpa using hS i x h⟩
  have hle : F i ⊔ (K ∙ x) ≤ F (i+1) :=
    sup_le (hm (Nat.le_succ i)) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx))
  have hlt : F i < F i ⊔ (K ∙ x) := by
    refine lt_of_le_not_ge le_sup_left fun e => h ?_
    exact e (show x ∈ F i ⊔ (K ∙ x) from Submodule.mem_sup_right
      (Submodule.subset_span (Set.mem_singleton x)))
  have hdim := Submodule.finrank_lt_finrank_of_lt hlt
  rw [hd i hi.le] at hdim
  have eq := Submodule.eq_of_le_of_finrank_eq hle
    (le_antisymm (Submodule.finrank_mono hle) ((hd _ hi).le.trans hdim))
  obtain ⟨u,hu,w,hw,e⟩ := Submodule.mem_sup.mp (show S x ∈ F i ⊔ (K ∙ x) by
    rw [eq];exact hS _ x hx)
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hw
  exact ⟨a,by rw [← e,add_sub_cancel_right];exact hu⟩

variable {G : Type} [Group G] (ρ : G →* End K V)
    (F : ℕ → Submodule K V) (hm : Monotone F)
    (hd : ∀ i ≤ n, finrank K (F i) = i)
    (hs : ∀ g : G, ∀ i, ∀ x ∈ F i, ρ g x ∈ F i)

include hm hd hs

theorem flag_first (g h : G) (i : ℕ) (hi : i < n) (x : V) (hx : x ∈ F (i+1)) :
    ρ g (ρ h x) - ρ h (ρ g x) ∈ F i := by
  obtain ⟨a,ha⟩ := flag_scale F hm hd (ρ g) (hs g) i hi x hx
  obtain ⟨b,hb⟩ := flag_scale F hm hd (ρ h) (hs h) i hi x hx
  have hg := hs g i _ hb
  have hh := hs h i _ ha
  rw [map_sub,map_smul] at hg hh
  have e := (F i).sub_mem ((F i).add_mem hg ((F i).smul_mem b ha))
    ((F i).add_mem hh ((F i).smul_mem a hb))
  simpa only [smul_sub,smul_smul,mul_comm b a,sub_add_sub_cancel,sub_sub_sub_cancel_right] using e

theorem flag_derived (t : ℕ) (g : G) (hg : g ∈ Subgroup.derivedSeries G t) :
    ∀ i, i+t ≤ n → ∀ x ∈ F (i+t), ρ g x - x ∈ F i := by
  induction t generalizing g with
  | zero =>
    intro i _ x hx
    exact (F i).sub_mem (hs g i x hx) hx
  | succ t ih =>
    let D := Subgroup.derivedSeries G t
    change g ∈ Subgroup.closure {z | ∃ a ∈ D, ∃ b ∈ D, ⁅a,b⁆ = z} at hg
    induction hg using Subgroup.closure_induction with
    | mem z hz =>
      obtain ⟨a,ha,b,hb,rfl⟩ := hz
      intro i hi x hx
      let y := ρ ((b*a)⁻¹) x
      have hy := hs (b*a)⁻¹ _ x hx
      have eq₁ : ρ ⁅a,b⁆ x = ρ a (ρ b y) := by
        dsimp only [y]
        rw [← mul_apply_eq_comp,← mul_apply_eq_comp,← map_mul,← map_mul]
        simp only [commutatorElement_def,mul_inv_rev,mul_assoc]
      have eq₂ : ρ b (ρ a y) = x := by
        dsimp only [y]
        rw [← mul_apply_eq_comp,← mul_apply_eq_comp,← map_mul,← map_mul,
            mul_inv_cancel,map_one,one_apply_eq_self]
      rw [eq₁,← eq₂]
      by_cases ht : t = 0
      · subst t
        exact flag_first ρ F hm hd hs a b i hi y hy
      have h1 : ρ a y - y ∈ F (i+t) := by
        apply hm (show i+1 ≤ i+t by omega)
        exact ih a ha _ (by omega) y (by rw [show i+1+t=i+t.succ by omega];exact hy)
      have h2 : ρ b y - y ∈ F (i+t) := by
        apply hm (show i+1 ≤ i+t by omega)
        exact ih b hb _ (by omega) y (by rw [show i+1+t=i+t.succ by omega];exact hy)
      have he := (F i).sub_mem (ih a ha i (by omega) _ h2) (ih b hb i (by omega) _ h1)
      rw [map_sub,map_sub] at he
      convert he using 1
      abel
    | one => intro i _ x _; simp
    | mul a b _ _ pa pb =>
      intro i hi x hx
      rw [map_mul,mul_apply_eq_comp]
      simpa using (F i).add_mem (pa i hi _ (hs b _ _ hx)) (pb i hi _ hx)
    | inv a _ pa =>
      intro i hi x hx
      have h := pa i hi _ (hs a⁻¹ _ _ hx)
      rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one,one_apply_eq_self] at h
      simpa using (F i).neg_mem h
end

theorem flag_solvable {n : ℕ} (L : Subgroup (MatGroup n K))
    (F : ℕ → Submodule K (Fin n → K)) (hm : Monotone F)
    (hd : ∀ i ≤ n, Module.finrank K (F i) = i)
    (hs : ∀ g ∈ L, ∀ i, ∀ x ∈ F i, Matrix.toLin' g.val x ∈ F i) :
    Group.IsSolvable L := by
  let ρ : L →* End K (Fin n → K) :=
    (Matrix.toLinAlgEquiv'.toMonoidHom.comp (Units.coeHom _)).comp L.subtype
  have hs' : ∀ g : L, ∀ i, ∀ x ∈ F i, ρ g x ∈ F i :=
    fun g => hs g.val g.property
  have h0 : F 0 = ⊥ := Submodule.finrank_eq_zero.mp (hd _ (Nat.zero_le _))
  have hn : F n = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [hd n le_rfl,finrank_pi,Fintype.card_fin])
  refine ⟨n,eq_bot_iff.mpr ?_⟩
  intro g hg
  have he : ρ g = ρ 1 := by
    apply LinearMap.ext
    intro x
    have h := flag_derived ρ F hm hd hs' n g hg 0 (by omega) x (by rw [zero_add,hn];trivial)
    rw [h0,Submodule.mem_bot,sub_eq_zero] at h
    rw [map_one,one_apply_eq_self,h]
  exact Subtype.ext (Units.ext (Matrix.toLin'.injective he))

end
end FL
end

section
namespace FL
noncomputable section
open ResearchSupport.Defs.Ramanujan.C3
open PI PI.SS Module
open scoped commutatorElement
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]

namespace Seed

variable {n : ℕ} (K : Type) [Field K]

abbrev singleOp (u : FlagPairs n) : Module.End K (Fin n → K) :=
  (LinearMap.proj u.1).smulRight (Pi.single (⟨u.2.val,u.2.isLt.trans u.1.isLt⟩ : Fin n) (1 : K))

def cell (i j : Fin n) : Dual K (Module.End K (Fin n → K)) :=
  matrixProbe (Pi.single j (1:K),LinearMap.proj i)

theorem on_cell (i j : Fin n) (u : FlagPairs n) :
    cell K i j (singleOp K u) = (if u.1 = j then 1 else 0) *
      (if i.val = u.2.val then 1 else 0) := by
  change (Pi.single j (1:K) : Fin n → K) u.1 * (Pi.single (⟨u.2.val,u.2.isLt.trans u.1.isLt⟩:Fin n)
    (1:K) : Fin n → K) i = _
  simp [Pi.single_apply,Fin.ext_iff]

def probe (n : ℕ) :
    Dual K (Module.End K (Fin n → K)) →ₗ[K] (FlagPairs n → K) where
  toFun f i := f (singleOp K i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def seed (n : ℕ) : FP K n := Matrix.detRowAlternating.compLinearMap (probe K n)

theorem seed_ne (n : ℕ) : seed K n ≠ 0 := by
  let f := fun u : FlagPairs n => cell K (⟨u.2.val,u.2.isLt.trans u.1.isLt⟩ : Fin n) u.1
  have h : Matrix.of (fun i => probe K n (f i)) = (1 : Matrix (FlagPairs n) (FlagPairs n) K) := by
    apply Matrix.ext
    rintro ⟨a,i⟩ ⟨b,j⟩
    rw [Matrix.of_apply,Matrix.one_apply]
    change cell K (⟨i.val,i.isLt.trans a.isLt⟩ : Fin n) a (singleOp K ⟨b,j⟩) = _
    rw [on_cell]
    by_cases hab : a = b
    · subst b
      simp [Fin.ext_iff]
    simp [hab,Ne.symm hab]
  have he : seed K n f = 1 :=
    show Matrix.det (Matrix.of (fun i => probe K n (f i))) = 1 by rw [h,Matrix.det_one]
  intro e
  simp [e] at he

theorem seed_low (f : FlagPairs n → Dual K (Module.End K (Fin n → K))) (j : FlagPairs n)
    (i l : Fin n) (hil : l.val ≤ i.val) :
    contract f j (seed K n) (Pi.single l (1:K)) i = 0 := by
  change cell K i l (contract f j (seed K n)) = 0
  rw [contract_val,seed,AlternatingMap.compLinearMap_apply]
  apply Matrix.detRowAlternating.map_coord_zero j
  rw [Function.update_self]
  funext u
  change cell K i l (singleOp K u) = 0
  rw [on_cell]
  by_cases hu : u.1 = l
  · have hj : i.val ≠ u.2.val := ne_of_gt ((u.2.isLt.trans_eq (congrArg Fin.val hu)).trans_le hil)
    simp [hj]
  simp [hu]

theorem seed_filter (k : ℕ) (x : Fin n → K) (hx : ∀ i, k ≤ i.val → x i = 0) :
    x ∈ kernelFlag (seed K n) k := by
  induction k generalizing x with
  | zero => exact show x = 0 from funext (fun i => hx _ (Nat.zero_le _))
  | succ k ih =>
    rw [kernel_succ]
    intro f j
    apply ih
    intro i hi
    have ex : x = ∑ v, x v • Pi.single v (1:K) := by
      funext t
      simp [Pi.single_apply]
    conv => lhs;rw [ex,map_sum,Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro v _
    rw [map_smul,Pi.smul_apply]
    by_cases hv : k+1 ≤ v.val
    · rw [hx _ hv,zero_smul]
    rw [seed_low K f j i v (by omega),smul_zero]

theorem seed_good (n : ℕ) : seed K n ∈ flags K (Fin n → K) (FlagPairs n) := by
  show kernelFlag (seed K n) (finrank K (Fin n → K)) = ⊤
  rw [finrank_pi,Fintype.card_fin]
  apply top_unique
  intro x _
  exact seed_filter K _ _ (fun i hi => False.elim ((not_le_of_gt i.isLt) hi))

end Seed
end
end FL
end

section
namespace FL
noncomputable section
open ResearchSupport.Defs.Ramanujan.C3
open PI PI.SS Module
open scoped commutatorElement
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]

theorem flag_numbers (n : ℕ) : n*n = 2* Fintype.card (FlagPairs n) + n := by
  rw [pair_card,← Finset.sum_range_id, mul_comm 2, Finset.sum_range_id_mul_two]
  cases n
  · simp
  rename_i n
  simp only [Nat.add_sub_cancel]
  ring

theorem flag_model {n : ℕ} (G : Subgroup (MatGroup n K)) :
    ∃ (ρ : G →* End K (FP K n)) (C : Set (FP K n)),
      Regular (ST.coords G) ρ ∧ ClosedCone K C ∧
      (∃ v ∈ C, v ≠ 0) ∧ (∀ g : G, ∀ v ∈ C, ρ g v ∈ C) ∧
      ∀ v ∈ C, v ≠ 0 → ∃ flag : ℕ → Submodule K (Fin n → K),
        Monotone flag ∧ (∀ i ≤ n, finrank K (flag i) = i) ∧
        ∀ g : G, (∃ c : K, ρ g v = c • v) → ∀ i, ∀ x ∈ flag i,
          Matrix.toLin' g.val.val x ∈ flag i := by
  let A := standard G
  refine ⟨flagAction A (FlagPairs n), flags K (Fin n → K) (FlagPairs n),
    wedge_regular _ _ _ (adjoint_reg A _ (standard_regular G)),closed_flags _ _ _,
    ⟨_,Seed.seed_good K n,Seed.seed_ne K n⟩,stable_flags A,?_⟩
  intro v hv hn
  refine ⟨kernelFlag v,Nil.mono _,?_,fun g h => stable_line A g v hn h⟩
  have he : finrank K (Fin n → K) = n := by rw [finrank_pi,Fintype.card_fin]
  have hr : finrank K (Fin n → K) * finrank K (Fin n → K) ≤
       2*finrank K (imageSpace v)+finrank K (Fin n → K) := by
    rw [he,flag_numbers]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (image_lower v hn)) _
  have h := Nil.full_rank (imageSpace v) hv hr
  rw [he] at h
  exact h

end
end FL
end

section
namespace FL
noncomputable section
open ResearchSupport.Defs.Ramanujan.C3
open PI PI.SS Module
open scoped commutatorElement
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]

namespace Invis
variable {n : ℕ} {G D : Subgroup (MatGroup n K)}

def lin : MatGroup n K →* End K (Fin n → K) :=
  Matrix.toLinAlgEquiv'.toMonoidHom.comp (Units.coeHom _)

variable (F : ℕ → Submodule K (Fin n → K)) (hm : Monotone F)
  (hd : ∀ i ≤ n, finrank K (F i) = i)

def falls (x : MatGroup n K) : Prop :=
  ∀ i, i<n → ∀ v ∈ F (i+1), lin x v - v ∈ F i

include hm hd in
theorem falls_inv {x : MatGroup n K} (hx : falls F x) : falls F x⁻¹ := by
  have h0 : F 0 = ⊥ := Submodule.finrank_eq_zero.mp (hd _ (Nat.zero_le _))
  have stable (i : ℕ) (hi : i ≤ n) : ∀ v ∈ F i, lin x⁻¹ v ∈ F i := by
    induction i with
    | zero => simp [h0]
    | succ i ih =>
      intro v hv
      have e := ih (Nat.le_of_succ_le hi) (lin x v - v) (hx i hi v hv)
      rw [map_sub,←mul_apply_eq_comp,←map_mul,inv_mul_cancel,map_one,one_apply_eq_self] at e
      simpa using (F (i+1)).sub_mem hv ((hm (Nat.le_succ _)) e)
  intro i hi v hv
  have h := stable i hi.le _ (hx i hi v hv)
  rwa [map_sub,←mul_apply_eq_comp,←map_mul,inv_mul_cancel,map_one,one_apply_eq_self,
       ← neg_sub (lin x⁻¹ v),Submodule.neg_mem_iff] at h

include hm in
theorem falls_mul {x y : MatGroup n K} (hx : falls F x) (hy : falls F y) :
    falls F (x*y) := by
  intro i hi v hv
  have hy' := hy i hi v hv
  have h : lin y v ∈ F (i+1) := by
    simpa using (F (i+1)).add_mem ((hm (Nat.le_succ i)) hy') hv
  rw [map_mul,mul_apply_eq_comp]
  simpa using (F i).add_mem (hx i hi _ h) hy'

include hd in
theorem falls_nil {x : MatGroup n K} (hx : falls F x) : IsNilpotent (x.val - 1) := by
  have h0 : F 0 = ⊥ := Submodule.finrank_eq_zero.mp (hd _ (Nat.zero_le _))
  have hn : F n = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [hd n le_rfl,finrank_pi,Fintype.card_fin])
  have hz (i : ℕ) (hi : i ≤ n) (v : Fin n → K) (hv : v ∈ F i) :
      ((lin x - 1)^i) v = 0 := by
    induction i generalizing v with
    | zero =>
      rw [h0,Submodule.mem_bot] at hv
      simp [hv]
    | succ i ih =>
      rw [pow_succ,mul_apply_eq_comp,LinearMap.sub_apply,one_apply_eq_self]
      exact ih (Nat.le_of_succ_le hi) _ (hx i hi v hv)
  refine ⟨n,Matrix.toLinAlgEquiv'.injective ?_⟩
  rw [map_pow,map_sub,map_one,map_zero]
  exact LinearMap.ext fun v => hz n le_rfl v (by rw [hn];trivial)

theorem conjugate_nil (g x : MatGroup n K) (h : IsNilpotent (x.val-1)) :
    IsNilpotent ((g*x*g⁻¹).val-1) := by
  have eq : (g*x*g⁻¹).val-1 = g.val * (x.val-1) * (g⁻¹).val := by
    rw [Units.val_mul,Units.val_mul,mul_sub,mul_one,sub_mul,show g.val * (g⁻¹).val = 1 from g.val_inv]
  have he (m : ℕ) : ((g*x*g⁻¹).val - 1)^m = g.val * (x.val-1)^m * (g⁻¹).val := by
    induction m with
    | zero => rw [pow_zero,pow_zero,mul_one,show g.val * (g⁻¹).val = 1 from g.val_inv]
    | succ m ih =>
      rw [pow_succ,ih,eq,pow_succ]
      simp only [mul_assoc]
      rw [← mul_assoc (g⁻¹).val g.val,show (g⁻¹).val * g.val = 1 from g.inv_val,one_mul]
  obtain ⟨m,hm⟩ := h
  exact ⟨m,by rw [he,hm,mul_zero,zero_mul]⟩

include hm hd in
theorem nil_falls {x : MatGroup n K} (h : IsNilpotent (x.val - 1))
    (hs : ∀ i, ∀ v ∈ F i, lin x v ∈ F i) : falls F x := by
  intro i hi v hv
  let R := lin x - 1
  have hR (j) (u) (hu : u ∈ F j) : R u ∈ F j := (F j).sub_mem (hs j _ hu) hu
  obtain ⟨a,ha⟩ := flag_scale F hm hd R hR i hi v hv
  by_cases h0 : a = 0
  · simpa [h0,R] using ha
  have aux (m : ℕ) : (R^m) v - (a^m) • v ∈ F i := by
    induction m with
    | zero => simp
    | succ m ih =>
      have e := hR i _ ih
      rw [map_sub,map_smul] at e
      have h' := (F i).add_mem e ((F i).smul_mem (a^m) ha)
      rw [smul_sub,smul_smul,sub_add_sub_cancel] at h'
      rw [pow_succ' R,mul_apply_eq_comp,pow_succ a]
      exact h'
  have hnil : IsNilpotent R := by
    have h' := h.map (Matrix.toLinAlgEquiv' (R:=K) (n:=Fin n))
    rw [map_sub,map_one] at h'
    exact h'
  obtain ⟨m,hm⟩ := hnil
  have h' := aux m
  rw [hm,LinearMap.zero_apply,zero_sub,Submodule.neg_mem_iff] at h'
  have hv' : v ∈ F i := by
    have hc := (F i).smul_mem ((a^m)⁻¹) h'
    rwa [inv_smul_smul₀ (pow_ne_zero m h0)] at hc
  exact (F i).sub_mem (hs i _ hv') hv'

end Invis
end
end FL
end

section
namespace FL
noncomputable section
open ResearchSupport.Defs.Ramanujan.C3
open PI PI.SS Module
open scoped commutatorElement
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]

namespace Invis
variable {n : ℕ} {G D : Subgroup (MatGroup n K)}
  (F : ℕ → Submodule K (Fin n → K)) (hm : Monotone F)
  (hd : ∀ i ≤ n, finrank K (F i) = i)

def core (G : Subgroup (MatGroup n K)) (hm : Monotone F)
    (hd : ∀ i ≤ n, finrank K (F i) = i) : Subgroup (MatGroup n K) where
  carrier := {x | x ∈ G ∧ ∀ g ∈ G, falls F (g*x*g⁻¹)}
  one_mem' := by
    refine ⟨G.one_mem,fun g _ => ?_⟩
    rw [mul_one,mul_inv_cancel]
    intro i _ v _
    simp
  mul_mem' := by
    rintro x y ⟨hx,hfx⟩ ⟨hy,hfy⟩
    refine ⟨G.mul_mem hx hy,fun g hg => ?_⟩
    rw [show g*(x*y)*g⁻¹ = (g*x*g⁻¹)*(g*y*g⁻¹) by group]
    exact falls_mul F hm (hfx g hg) (hfy g hg)
  inv_mem' := by
    rintro x ⟨hx,hfx⟩
    refine ⟨G.inv_mem hx,fun g hg => ?_⟩
    rw [show g*x⁻¹*g⁻¹ = (g*x*g⁻¹)⁻¹ by group]
    exact falls_inv F hm hd (hfx g hg)

theorem normal_core (G : Subgroup (MatGroup n K)) :
    NormalIn (core F G hm hd) G := by
  refine ⟨fun _ hx => hx.1,?_⟩
  intro g hg x hx
  refine ⟨G.mul_mem (G.mul_mem hg hx.1) (G.inv_mem hg),fun a ha => ?_⟩
  rw [show a*(g*x*g⁻¹)*a⁻¹ = (a*g)*x*(a*g)⁻¹ by group]
  exact hx.2 _ (G.mul_mem ha hg)

theorem core_nil (G : Subgroup (MatGroup n K)) :
    AllUnipotent (core F G hm hd) := by
  intro x hx
  apply falls_nil F hd
  simpa using hx.2 1 G.one_mem

theorem lower_test (g : MatGroup n K) (v : Fin n → K) (l : (Fin n → K) →ₗ[K] K) :
    ∃ p : Reg n K, ∀ x : MatGroup n K, l (lin (g*x*g⁻¹) v - v) = MvPolynomial.eval (entriesInv x) p := by
  let T : Subgroup (MatGroup n K) := ⊤
  let a : T := ⟨g,Subgroup.mem_top _⟩
  have h : Morph T (fun y => a*y*a⁻¹) :=
    ((morph_const T a).mul (morph_id T)).mul (morph_const T a⁻¹)
  have h₁ := h.precomp ((mem_regAlg _ _).mpr ((standard_regular T) v l).1)
  obtain ⟨p,hp⟩ := (mem_regAlg _ _).mp ((Rg T).sub_mem h₁ (scalar_reg T (l v)))
  refine ⟨p,fun x => ?_⟩
  rw [map_sub]
  exact hp ⟨x,Subgroup.mem_top x⟩

theorem core_closed (hG : ZClosed G) : ZClosed (core F G hm hd) := by
  intro x hx
  refine ⟨hG x (fun p hp => hx p (fun y hy => hp y hy.1)),?_⟩
  intro g hg i hi v hv
  by_contra hno
  obtain ⟨l,hl,he⟩ := Submodule.exists_le_ker_of_notMem hno
  obtain ⟨p,hp⟩ := lower_test g v l
  apply hl
  rw [hp]
  refine hx p fun y hy => ?_
  rw [← hp]
  exact he (hy.2 g hg i hi _ hv)

theorem core_finite (hG : GeomReductive G) : Finite (core F G hm hd) :=
  finite_unipotent _ _ hG (core_closed F hm hd hG.1) (normal_core F hm hd G) (core_nil F hm hd G)

theorem finite_constant_op {u : D → D} (hi : ZIrreducible D) (hu : Morph D u)
    (E : Subgroup (MatGroup n K)) [Finite E] (h : ∀ x : D, (u x).val ∈ E) (x : D) :
    (u x).val = (u 1).val := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  let t : Slot n := (true,i,j)
  have hf : (Set.range (fun y => ST.coords D (u y) t)).Finite := by
    refine (Set.finite_range (fun z : E => coord z.val t)).subset ?_
    rintro _ ⟨y,rfl⟩
    exact ⟨⟨_,h y⟩,rfl⟩
  exact finite_const D hi _ (hu t) hf x

end Invis

open Invis in
theorem no_invisible [IsAlgClosed K] {n : ℕ} {G D : Subgroup (MatGroup n K)}
    (hG : GeomReductive G) (hD : ZIrreducible D) (hd : D ≤ G)
    (F : ℕ → Submodule K (Fin n → K)) (hm : Monotone F)
    (hd' : ∀ i ≤ n, finrank K (F i) = i)
    (hst : ∀ x ∈ D, ∀ i, ∀ v ∈ F i, Matrix.toLin' x.val v ∈ F i)
    (hcomm : ∀ g ∈ G, ∀ x ∈ D, ∀ y ∈ D, ∀ i, ∀ v ∈ F i,
       Matrix.toLin' (g*(x*y*x⁻¹*y⁻¹)*g⁻¹).val v ∈ F i) :
    ∀ x ∈ D, ∀ y ∈ D, Commute x y := by
  have hs : ∀ x : D, ∀ i, ∀ v ∈ F i, standard D x v ∈ F i := fun x => hst x.val x.property
  let U := core F G hm hd'
  let _ : Finite U := core_finite F hm hd' hG
  intro x hx y hy
  let b : D := ⟨y,hy⟩
  let u : D → D := fun a => ⁅a,b⁆
  have hu : Morph D u := (((morph_id D).mul (morph_const D b)).mul (morph_id D).inv).mul
    (morph_const D b).inv
  have h (a : D) : (u a).val ∈ U := by
    refine ⟨hd (u a).property,fun g hg => ?_⟩
    refine nil_falls F hm hd' (conjugate_nil g (u a).val ?_) (hcomm g hg _ a.property y hy)
    apply falls_nil F hd'
    intro i hi v hv
    have he : u a ∈ Subgroup.derivedSeries D 1 :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
    exact flag_derived (standard D) F hm hd' hs 1 (u a) he i hi v hv
  apply commutatorElement_eq_one_iff_commute.mp
  have he := finite_constant_op hD hu U h ⟨x,hx⟩
  rw [show u 1 = 1 from commutatorElement_one_left b] at he
  exact he

end
end FL
end
