import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Conjectures.LanglandsBridges.OrthogonalInertDescentBothWittCases.Flags

/- 极化与特征二反射、双曲对的分裂和非分裂核的各向异性余平面。 -/

namespace LiuInert

noncomputable section
namespace IW
open Inert Module

variable {k : Type} [Field k] {n : ℕ}

def higher (i : Fin n) : J n := ⟨n + i.val,by omega⟩

def upper (x : Vec k n) (j : J n) : k :=
  if h : n ≤ j.val then x ⟨j.val-n,by omega⟩ else 0

theorem upper_higher (x : Vec k n) (i : Fin n) : upper x (higher i) = x i := by
  simp [upper,higher]

def put : (Vec k n × Vec k n × k) →ₗ[k] P k n where
  toFun p := Sum.elim (upper p.1) (Sum.elim (upper p.2.1) (fun _ => p.2.2))
  map_add' x y := by
    funext i
    rcases i with j | j | a
    · by_cases h : n ≤ j.val <;> simp [upper,h]
    · by_cases h : n ≤ j.val <;> simp [upper,h]
    rfl
  map_smul' c x := by
    funext i
    rcases i with j | j | a
    · by_cases h : n ≤ j.val <;> simp [upper,h]
    · by_cases h : n ≤ j.val <;> simp [upper,h]
    rfl

def get (x : P k n) : Vec k n × Vec k n × k :=
  (fun i => x (e (higher i)),fun i => x (f (higher i)),x z)

theorem get_put (p : Vec k n × Vec k n × k) : get (put p) = p := by
  exact Prod.ext (funext (upper_higher p.1)) (Prod.ext (funext (upper_higher p.2.1)) rfl)

theorem put_get (x : P k n) : put (get x) = mid x := by
  have hu (a : J n → k) (j : J n) :
      upper (fun i => a (higher i)) j = if n ≤ j.val then a j else 0 := by
    by_cases h : n ≤ j.val
    · have he : higher (n:=n) ⟨j.val-n,by omega⟩ = j := by
        ext
        simp only [higher]
        omega
      rw [upper,dite_eq_left h,he,ite_eq_left h]
    rw [upper,dite_eq_right h,ite_eq_right h]
  funext i
  rcases i with j | j | a
  · change upper (fun i => x (e (higher i))) j = _
    rw [hu (fun j => x (e j))]
    by_cases h : n ≤ j.val
    · simp [mid,grade,e,h]
    have hs := not_le.mp h
    simp [mid,grade,h,min_eq_left hs.le,hs.ne]
  · change upper (fun i => x (f (higher i))) j = _
    rw [hu (fun j => x (f j))]
    by_cases h : n ≤ j.val
    · have he : 2*n-n = n := by omega
      simp [mid,grade,f,h,he]
    have hs := not_le.mp h
    have he : 2*n-j.val ≠ n := by omega
    simp [mid,grade,h,min_eq_left hs.le,he]
  cases a
  simp [put,get,mid,grade,z]

theorem put_injective : Function.Injective (put (k:=k) (n:=n)) :=
  Function.LeftInverse.injective get_put

theorem put_middle (x : Vec k n × Vec k n × k) : mid (put x) = put x := by
  rw [← put_get,get_put]

theorem middle_dim : finrank k (middle k n) = 2*n+1 := by
  have hr : LinearMap.range (put (k:=k) (n:=n)) = middle k n := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact put_middle x
    intro x hx
    exact ⟨get x,(put_get x).trans hx⟩
  rw [← hr,LinearMap.finrank_range_of_inj put_injective]
  simp only [finrank_prod,Vec,finrank_fintype_fun_eq_card,Fintype.card_fin,finrank_self]
  omega

theorem space_dim (L : P k n →ₗ[k] k) (hL : ∃ x, mid x = x ∧ L x ≠ 0) :
    finrank k (space L) = 2*n := by
  let l := L.comp (middle k n).subtype
  have hs : Function.Surjective l := by
    obtain ⟨x,hx,hn⟩ := hL
    intro y
    refine ⟨(y/L x) • (⟨x,hx⟩ : middle k n),?_⟩
    rw [map_smul,smul_eq_mul]
    exact div_mul_cancel₀ _ hn
  have he := l.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,finrank_self,middle_dim] at he
  let t := (middle k n).subtype.comp (LinearMap.ker l).subtype
  have hi : Function.Injective t := Subtype.val_injective.comp Subtype.val_injective
  have hr : LinearMap.range t = space L := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact ⟨x.val.property,x.property⟩
    intro x hx
    exact ⟨⟨⟨x,hx.1⟩,hx.2⟩,rfl⟩
  rw [← hr,LinearMap.finrank_range_of_inj hi]
  omega

def epart : Vec k n →ₗ[k] P k n :=
  put.comp (LinearMap.inl k _ (Vec k n × k))

theorem epart_iso (x : Vec k n) : Q (epart x) = 0 := by
  simp [epart,put,Q,e,f,z,upper]

theorem epart_inj : Function.Injective (epart (k:=k) (n:=n)) := by
  intro x y h
  exact congrArg Prod.fst (put_injective h)

theorem initial_iso (L : P k n →ₗ[k] k) :
    ∃ E : Vec k (n-1) →ₗ[k] space L, Function.Injective E ∧
      ∀ x, form L (E x) (E x) = 0 := by
  let l := L.comp epart
  have hdim := l.finrank_range_add_finrank_ker
  have hle := (LinearMap.range l).finrank_le
  rw [finrank_self] at hle
  have hbound : finrank k (Vec k (n-1)) ≤ finrank k (LinearMap.ker l) := by
    simp only [Vec,finrank_fintype_fun_eq_card,Fintype.card_fin] at hdim ⊢
    omega
  obtain ⟨a,ha⟩ := finrank_le_iff_exists_linearMap.mp hbound
  let E := (epart.comp ((LinearMap.ker l).subtype.comp a)).codRestrict (space L)
    (fun x => ⟨put_middle _,(a x).property⟩)
  refine ⟨E,fun x y he => ?_,fun x => ?_⟩
  · apply ha
    exact Subtype.ext (epart_inj (congrArg Subtype.val he))
  rw [form_diag]
  exact epart_iso _

end IW
end

noncomputable section
namespace IW
open Module

variable {k X : Type} [Field k] [AddCommGroup X] [Module k X] {m : ℕ}
    (B : X →ₗ[k] X →ₗ[k] k)

def readOff (E : Vec k m →ₗ[k] X) : X →ₗ[k] Vec k m :=
  (dotProductEquiv k (Fin m)).symm.toLinearMap.comp (E.dualMap.comp (polar B))

theorem readOff_apply (E : Vec k m →ₗ[k] X) (u : X) (x : Vec k m) :
    readOff B E u ⬝ᵥ x = polar B u (E x) := by
  let J := dotProductEquiv k (Fin m)
  have eq : J (readOff B E u) = E.dualMap (polar B u) := J.apply_symm_apply _
  exact DFunLike.congr_fun eq x

theorem vec_ext {u v : Vec k m} (h : ∀ a, u ⬝ᵥ a = v ⬝ᵥ a) : u = v :=
  (dotProductEquiv k (Fin m)).injective (LinearMap.ext h)

theorem plane (hs : Function.Surjective (polar B))
    (E : Vec k m →ₗ[k] X) (hi : Function.Injective E) (he : ∀ x, B (E x) (E x) = 0) :
    ∃ (D : (Vec k m × Vec k m) →ₗ[k] X) (C : X →ₗ[k] (Vec k m × Vec k m)),
      (∀ p, C (D p) = p) ∧
      ∀ p u, C u = 0 → B (D p + u) (D p + u) = p.1 ⬝ᵥ p.2 + B u u := by
  obtain ⟨F,hf,hp⟩ := dual_isotropic B hs E hi he
  let D := E.coprod F
  let C := (readOff B F).prod (readOff B E)
  refine ⟨D,C,?_,?_⟩
  · rintro ⟨x,y⟩
    apply Prod.ext
    · apply vec_ext
      intro a
      change readOff B F (E x + F y) ⬝ᵥ a = x ⬝ᵥ a
      rw [readOff_apply,map_add (polar B),LinearMap.add_apply,hp,
        polar_isotropic B F hf,add_zero]
    · apply vec_ext
      intro a
      change readOff B E (E x + F y) ⬝ᵥ a = y ⬝ᵥ a
      rw [readOff_apply,map_add (polar B),LinearMap.add_apply,
        polar_isotropic B E he,zero_add,polar_swap,hp,dotProduct_comm]
  rintro ⟨x,y⟩ u hu
  have hF : readOff B F u = 0 := congrArg Prod.fst hu
  have hE : readOff B E u = 0 := congrArg Prod.snd hu
  change B (E x + F y + u) (E x + F y + u) = x ⬝ᵥ y + B u u
  rw [diag_add,diag_add,he,hf,zero_add,zero_add,hp,polar_swap,map_add,
    ← readOff_apply,← readOff_apply,hE,hF,zero_dotProduct,zero_dotProduct,add_zero,add_zero]

end IW
end

noncomputable section
namespace IW
open Inert Module

variable {k : Type} [Field k] {n : ℕ} {L : P k n →ₗ[k] k}

theorem onto_space {X : Type} [AddCommGroup X] [Module k X]
    (D : X →ₗ[k] space L) (hs : Function.Surjective D) :
    Set.range ((space L).subtype.comp D) = Z L := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x,rfl⟩
    exact (D x).property
  intro x hx
  obtain ⟨a,ha⟩ := hs ⟨x,hx⟩
  exact ⟨a,congrArg Subtype.val ha⟩

theorem full_plane (hd : finrank k (space L) = 2*n)
    (hs : Function.Surjective (polar (form L)))
    (E : Vec k n →ₗ[k] space L) (hi : Function.Injective E)
    (he : ∀ x, form L (E x) (E x) = 0) : hyper L := by
  obtain ⟨D,C,hr,hq⟩ := plane (form L) hs E hi he
  have hinj : Function.Injective D := Function.LeftInverse.injective hr
  have hsurj : Function.Surjective D := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hinj
    rw [hd,finrank_prod]
    simp [Vec,two_mul]
  refine ⟨(space L).subtype.comp D,Subtype.val_injective.comp hinj,onto_space D hsurj,?_⟩
  intro x
  have h := hq x 0 (map_zero C)
  rw [add_zero,map_zero (form L),LinearMap.zero_apply,add_zero,form_diag] at h
  exact h

theorem no_isotropic (hn : 2 ≤ n) (hd : finrank k (space L) = 2*n)
    (hs : Function.Surjective (polar (form L))) (hne : ¬hyper L)
    (D : (A k n × A k n) →ₗ[k] space L) (C : space L →ₗ[k] (A k n × A k n))
    (hr : ∀ p, C (D p) = p)
    (hq : ∀ p u, C u = 0 →
      form L (D p + u) (D p + u) = p.1 ⬝ᵥ p.2 + form L u u)
    {u : space L} (hu : C u = 0) (hz : form L u u = 0) : u = 0 := by
  by_contra hnu
  let E := (D.comp (LinearMap.inl k (A k n) (A k n))).coprod
    ((LinearMap.id : k →ₗ[k] k).smulRight u)
  have he (x : A k n) (b : k) : E (x,b) = D (x,0) + b • u := rfl
  have hi : Function.Injective E := by
    apply LinearMap.ker_eq_bot.mp
    apply le_bot_iff.mp
    rintro ⟨x,b⟩ hy
    have hy' := LinearMap.mem_ker.mp hy
    rw [he] at hy'
    have h := congrArg C hy'
    rw [map_add,hr,map_smul,hu,smul_zero,add_zero,map_zero] at h
    have hx : x = 0 := congrArg Prod.fst h
    subst x
    change D 0 + b • u = 0 at hy'
    rw [map_zero,zero_add] at hy'
    exact Prod.ext rfl ((smul_eq_zero.mp hy').resolve_right hnu)
  have hiso (p : A k n × k) : form L (E p) (E p) = 0 := by
    obtain ⟨x,b⟩ := p
    rw [he,hq _ _ (by rw [map_smul,hu,smul_zero])]
    change x ⬝ᵥ (0 : A k n) + _ = _
    rw [dotProduct_zero,zero_add,map_smul (form L),LinearMap.smul_apply,map_smul,hz,
      smul_zero,smul_zero]
  let T : Vec k n ≃ₗ[k] (A k n × k) := LinearEquiv.ofFinrankEq _ _ (by
    simp only [Vec,A,finrank_prod,finrank_self,finrank_fintype_fun_eq_card,Fintype.card_fin]
    omega)
  exact hne (full_plane hd hs (E.comp T.toLinearMap) (hi.comp T.injective)
    (fun x => hiso (T x)))

end IW
end

noncomputable section
namespace IW
open Inert Module

variable {k : Type} [Field k] {n : ℕ} {L : P k n →ₗ[k] k}

theorem remainder (hn : 2 ≤ n) (hd : finrank k (space L) = 2*n)
    (D : (A k n × A k n) →ₗ[k] space L) (C : space L →ₗ[k] (A k n × A k n))
    (hr : ∀ p, C (D p) = p) :
    ∃ t : Vec k 2 →ₗ[k] space L, Function.Injective t ∧ ∀ u, C (t u) = 0 := by
  have hs : Function.Surjective C := fun p => ⟨D p,hr p⟩
  have hk := C.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,hd] at hk
  let _ : Module.Free k (LinearMap.ker C) := Module.Free.of_divisionRing k (LinearMap.ker C)
  let T : Vec k 2 ≃ₗ[k] LinearMap.ker C := LinearEquiv.ofFinrankEq _ _ (by
    simp only [Vec,A,finrank_prod,finrank_fintype_fun_eq_card,Fintype.card_fin] at hk ⊢
    omega)
  exact ⟨(LinearMap.ker C).subtype.comp T.toLinearMap,
    Subtype.val_injective.comp T.injective,fun u => (T u).property⟩

theorem witt (hn : 2 ≤ n) (L : P k n →ₗ[k] k) (hL : ∃ x, mid x = x ∧ L x ≠ 0)
    (hZ : ∀ x ∈ Z L, (∀ y ∈ Z L, pol x y = 0) → x = 0) (hne : ¬hyper L) :
    ∃ (D : (A k n × A k n × (Fin 2 → k)) →ₗ[k] P k n) (pr : P k n →ₗ[k] A k n),
      Function.Injective D ∧ Set.range D = Z L ∧
      (∀ x y u, Q (D (x,y,u)) = (∑ i, x i * y i) + Q (D (0,0,u)) ∧
        pr (D (x,y,u)) = x) ∧
      ∀ u, Q (D (0,0,u)) = 0 → u = 0 := by
  have hd := space_dim L hL
  have hs := form_onto hZ
  obtain ⟨E,he,he'⟩ := initial_iso L
  obtain ⟨D,C,hr,hq⟩ := plane (form L) hs E he he'
  obtain ⟨t,ht,ht'⟩ := remainder hn hd D C hr
  let R := (D.comp (LinearMap.inl k (A k n) (A k n))).coprod
    ((D.comp (LinearMap.inr k (A k n) (A k n))).coprod t)
  have heq (x y : A k n) (u : Vec k 2) : R (x,y,u) = D (x,y) + t u := by
    change D (x,0) + (D (0,y) + t u) = _
    rw [← add_assoc,← map_add]
    simp
  have h0 (u) : R (0,0,u) = t u := by
    rw [heq,show ((0,0) : A k n × A k n) = 0 from rfl,map_zero,zero_add]
  have coord (x y u) : C (R (x,y,u)) = (x,y) := by
    rw [heq,map_add,hr,ht',add_zero]
  have hi : Function.Injective R := by
    rintro ⟨x,y,u⟩ ⟨x',y',u'⟩ he
    have hxy := congrArg C he
    rw [coord,coord,Prod.mk.injEq] at hxy
    obtain ⟨rfl,rfl⟩ := hxy
    rw [heq,heq,add_right_inj] at he
    rw [ht he]
  have hon : Function.Surjective R := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hi
    rw [hd]
    simp only [A,Vec,finrank_prod,finrank_fintype_fun_eq_card,Fintype.card_fin]
    omega
  obtain ⟨l,hl⟩ := (space L).subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (space L).injective_subtype)
  let pr := (LinearMap.fst k (A k n) (A k n)).comp (C.comp l)
  refine ⟨(space L).subtype.comp R,pr,Subtype.val_injective.comp hi,onto_space R hon,?_,?_⟩
  · intro x y u
    constructor
    · change Q (R (x,y,u)).val = _ + Q (R (0,0,u)).val
      rw [heq,h0,← form_diag,← form_diag,hq _ _ (ht' u)]
      rfl
    have e : l (R (x,y,u)).val = R (x,y,u) := DFunLike.congr_fun hl (R (x,y,u))
    change (C (l (R (x,y,u)).val)).1 = x
    rw [e,coord]
  intro u hu
  change Q (R (0,0,u)).val = 0 at hu
  rw [h0,← form_diag] at hu
  exact ht ((no_isotropic hn hd hs hne D C hr hq (ht' u) hu).trans (map_zero t).symm)

end IW
end

noncomputable section
namespace IW
open Inert

variable {k G : Type} [Field k] [Group G] {n : ℕ}
    {L : P k n →ₗ[k] k} {H : Subgroup G} {g : G →* M k n} {h : G}

theorem h_delta (hZ : ∀ x ∈ Z L, (∀ y ∈ Z L, pol x y = 0) → x = 0)
    (hs : Hspec g L H) (hh : h ∈ H) (x : P k n) : (g h).mulVec x - x ∈ Z L := by
  obtain ⟨a,ha,hp⟩ := split_space hZ x
  obtain ⟨hz,hf,_⟩ := (hs h).mp hh
  have he := hf (x-a) hp
  rw [Matrix.mulVec_sub] at he
  have eq : (g h).mulVec x - x = (g h).mulVec a - a := by
    rw [sub_eq_sub_iff_add_eq_add] at he ⊢
    exact he.trans (add_comm _ _)
  rw [eq]
  exact (space L).sub_mem (hz _ ha) ha

theorem h_L (hZ : ∀ x ∈ Z L, (∀ y ∈ Z L, pol x y = 0) → x = 0)
    (hs : Hspec g L H) (hh : h ∈ H) (x : P k n) :
    L (mid ((g h).mulVec x)) = L (mid x) := by
  obtain ⟨he,hl⟩ := h_delta hZ hs hh x
  rw [mid_sub] at he
  rw [← sub_eq_zero,← map_sub,he,hl]

theorem h_mid (hZ : ∀ x ∈ Z L, (∀ y ∈ Z L, pol x y = 0) → x = 0)
    (hs : Hspec g L H) (hh : h ∈ H) {x : P k n} (hx : mid x = x) :
    mid ((g h).mulVec x) = (g h).mulVec x := by
  have he := (h_delta hZ hs hh x).1
  rw [mid_sub,hx,sub_left_inj] at he
  exact he

theorem h_row (hZ : ∀ x ∈ Z L, (∀ y ∈ Z L, pol x y = 0) → x = 0)
    (hs : Hspec g L H) (hh : h ∈ H) (x : P k n)
    {i : I n} (hi : grade n n i ≠ n) : (g h).mulVec x i = x i :=
  sub_eq_zero.mp ((mid_eq _).mp (h_delta hZ hs hh x).1 i hi)

theorem orth_single {i : I n} (hi : grade n n i ≠ n) {y : P k n} (hy : mid y = y) :
    pol (Pi.single i 1) y = 0 := by
  rw [pol_eq,polar_apply]
  rcases i with j|j|a
  · have hf : y (f j) = 0 := by
      apply (mid_eq _).mp hy
      simp only [grade,f,Sum.elim_inl,Sum.elim_inr] at hi ⊢
      omega
    simpa [half,e,f,z,Pi.single_apply] using hf
  · have he : y (e j) = 0 := by
      apply (mid_eq _).mp hy
      simp only [grade,e,Sum.elim_inl,Sum.elim_inr] at hi ⊢
      omega
    simpa [half,e,f,z,Pi.single_apply] using he
  exact (hi rfl).elim

theorem h_fix (hs : Hspec g L H) (hh : h ∈ H) {i : I n} (hi : grade n n i ≠ n) :
    (g h).mulVec (Pi.single i 1) = Pi.single i 1 :=
  ((hs h).mp hh).2.1 _ (fun _ hy => orth_single hi hy.1)

theorem h_entry (hZ : ∀ x ∈ Z L, (∀ y ∈ Z L, pol x y = 0) → x = 0)
    (hs : Hspec g L H) (hh : h ∈ H) {i j : I n} (he : grade n n i ≠ grade n n j) :
    g h i j = 0 := by
  have hi : i ≠ j := fun h => he (congrArg _ h)
  by_cases hj : grade n n j = n
  · have h' := h_row hZ hs hh (Pi.single j 1) (i := i) (fun e => he (e.trans hj.symm))
    simpa [Matrix.mulVec_single_one,Pi.single_apply,hi] using h'
  have h' := congrFun (h_fix hs hh hj) i
  simpa [Matrix.mulVec_single_one,Pi.single_apply,hi] using h'

end IW
end

noncomputable section
namespace IW
open Inert

variable {k G : Type} [Field k] [Group G] {n : ℕ}
    {L : P k n →ₗ[k] k} {H : Subgroup G} {g : G →* M k n} {h u : G}

theorem h_U (hZ : ∀ x ∈ Z L, (∀ y ∈ Z L, pol x y = 0) → x = 0)
    (hs : Hspec g L H) (hh : h ∈ H) (hu : U g u) : U g (h*u*h⁻¹) := by
  intro i j hij
  rw [map_mul,map_mul]
  have he : (g h * g u * g h⁻¹) i j = (g h * (1 : M k n) * g h⁻¹) i j := by
    rw [Matrix.mul_apply,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hs' : grade n n s = grade n n j
    · rw [Matrix.mul_apply,Matrix.mul_apply]
      congr 1
      apply Finset.sum_congr rfl
      intro r _
      by_cases hr : grade n n i = grade n n r
      · rw [hu r s (by omega),Matrix.one_apply]
      rw [h_entry hZ hs hh hr,zero_mul,zero_mul]
    rw [h_entry hZ hs (H.inv_mem hh) hs',mul_zero,mul_zero]
  rw [he,Matrix.mul_one,← map_mul,mul_inv_cancel,map_one,Matrix.one_apply]

theorem h_column (hs : Hspec g L H) (hh : h ∈ H) (u : G)
    {j : I n} (hj : grade n n j ≠ n) :
    (fun i => g (h*u*h⁻¹) i j) = (g h).mulVec (fun i => g u i j) := by
  have e := h_fix hs (H.inv_mem hh) hj
  change (g (h*u*h⁻¹)).col j = (g h).mulVec ((g u).col j)
  rw [← Matrix.mulVec_single_one,← Matrix.mulVec_single_one,map_mul,map_mul,
    ← Matrix.mulVec_mulVec,e,← Matrix.mulVec_mulVec]

theorem conjugate (hn : 2 ≤ n) (g : G →* M k n) (ψ : k → ℂ)
    (L : P k n →ₗ[k] k) (c : A k n) (H : Subgroup G)
    (hZ : ∀ x ∈ Z L, (∀ y ∈ Z L, pol x y = 0) → x = 0) (hh : Hspec g L H) :
    ∀ h ∈ H, ∀ u, U g u →
      U g (h*u*h⁻¹) ∧ ζ hn g ψ L c (h*u*h⁻¹) = ζ hn g ψ L c u := by
  intro h hmem u hu
  refine ⟨h_U hZ hh hmem hu,?_⟩
  unfold ζ
  apply congrArg ψ
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    let a : J n := ⟨i.val,by omega⟩
    let b : J n := ⟨i.val+1,by omega⟩
    have ha : grade n n (e a) ≠ n := by simp [grade,e,a];omega
    have hb : grade n n (e b) ≠ n := by simp [grade,e,b];omega
    exact congrArg (fun t => c i * t) ((congrFun (h_column hh hmem u hb) (e a)).trans
      (h_row hZ hh hmem _ ha))
  · have hf : grade n n (f ⟨n-1,by omega⟩) ≠ n := by simp [grade,f];omega
    rw [h_column hh hmem u hf,h_L hZ hh hmem]

end IW
end

noncomputable section
namespace IW
open Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ}
    {g : G →* M k n} {a b : G} {i j : I n}

def Diag (g : G →* M k n) (a : G) : Prop :=
  ∀ i j, lev n i ≠ lev n j → g a i j = 0

theorem lev_axis (n : ℕ) : Axis (lev n) n := grade_bar n

theorem lev_unique (hi : lev n i ≠ n) (he : lev n i = lev n j) : i = j := by
  rcases i with i|i|⟨⟩ <;> rcases j with j|j|⟨⟩ <;>
    simp only [lev,grade,Sum.elim_inl,Sum.elim_inr] at hi he
  all_goals first | rfl | omega | (simp only [Sum.inl.injEq,Sum.inr.injEq]; apply Fin.ext;omega)

theorem Diag.tri (ha : Diag g a) : (g a).BlockTriangular (lev n) :=
  fun i j h => ha i j h.ne'

theorem Diag.one (g : G →* M k n) : Diag g 1 := by
  intro i j h
  rw [map_one,Matrix.one_apply,ite_eq_right (fun he => h (congrArg _ he))]

theorem Diag.mul (ha : Diag g a) (hb : Diag g b) : Diag g (a*b) := by
  intro i j h
  rw [map_mul,Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro l _
  by_cases e : lev n i = lev n l
  · rw [hb l j (fun hl => h (e.trans hl)),mul_zero]
  rw [ha i l e,zero_mul]

theorem Diag.inv (hg : model g) (ha : Diag g a) : Diag g a⁻¹ := by
  intro i j h
  rcases lt_or_gt_of_ne h with l|l
  · have ht : (g a).BlockTriangular (fun i => lev n (bar i)) := by
      intro r s hrs
      apply ha
      change lev n (bar s) < lev n (bar r) at hrs
      have hr := lev_axis n r
      have hs := lev_axis n s
      omega
    apply tri_inv hg ht
    change lev n (bar j) < lev n (bar i)
    have hi := lev_axis n i
    have hj := lev_axis n j
    omega
  exact tri_inv hg ha.tri l

theorem Diag.row (ha : Diag g a) (hi : lev n i ≠ n) (x : P k n) :
    (g a).mulVec x i = g a i i * x i := by
  rw [Matrix.mulVec,dotProduct,Finset.sum_eq_single i]
  · intro j _ hj
    rw [ha i j (fun e => hj (lev_unique hi e).symm),zero_mul]
  simp

theorem Diag.col (ha : Diag g a) (hi : lev n i ≠ n) :
    (g a).mulVec (std i) = g a i i • std i := by
  funext j
  rw [mul_std,Pi.smul_apply,smul_eq_mul,std_ap]
  by_cases he : j = i
  · subst j
    rw [ite_eq_left rfl,mul_one]
  rw [ha j i (fun e => he (lev_unique hi e.symm).symm),ite_eq_right he,mul_zero]

theorem Diag.diag_ne (ha : Diag g a) (hi : lev n i ≠ n) : g a i i ≠ 0 := by
  intro he
  have h := congrArg (g a⁻¹).mulVec (ha.col hi)
  rw [Matrix.mulVec_mulVec,← map_mul,inv_mul_cancel,map_one,Matrix.one_mulVec,he,
    zero_smul,Matrix.mulVec_zero] at h
  have ht := congrFun h i
  rw [std_ap,ite_eq_left rfl,Pi.zero_apply] at ht
  exact one_ne_zero ht

theorem Diag.mid (ha : Diag g a) {x : P k n} (hx : Inert.mid x = x) :
    Inert.mid ((g a).mulVec x) = (g a).mulVec x := by
  apply (mid_eq _).mpr
  intro l hl
  rw [ha.row hl,(mid_eq _).mp hx l hl,mul_zero]

end IW
end

noncomputable section
namespace IW
open Inert

variable {k : Type} [Field k] {n : ℕ}
    {x y a b : P k n}

theorem pol_swap (x y : P k n) : pol x y = pol y x := by
  rw [pol_eq,pol_eq,polar_swap]

theorem pol_self (x : P k n) : pol x x = Q x + Q x := by
  rw [pol_eq,polar_apply,half_diag]

theorem pol_sub (x y z : P k n) : pol (x-y) z = pol x z - pol y z := by
  rw [pol_eq,pol_eq,pol_eq,map_sub,LinearMap.sub_apply]

theorem pol_add (x y z : P k n) : pol (x+y) z = pol x z + pol y z := by
  rw [pol_eq,pol_eq,pol_eq,map_add,LinearMap.add_apply]

theorem pol_smul (c : k) (x y : P k n) : pol (c • x) y = c * pol x y := by
  rw [pol_eq,pol_eq,map_smul,LinearMap.smul_apply,smul_eq_mul]

theorem Q_sub (x y : P k n) : Q (x-y) = Q x + Q y - pol x y := by
  rw [← half_diag,diag_sub,half_diag,half_diag,pol_eq]

theorem Q_smul (c : k) (x : P k n) : Q (c • x) = c * (c * Q x) := by
  rw [← half_diag,map_smul, map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,half_diag]

def refRow (a : P k n) : P k n :=
  (dotProductEquiv k (I n)).symm ((Q a)⁻¹ • polar half a)

def reflM (a : P k n) : M k n := 1 - Matrix.vecMulVec a (refRow a)

theorem refRow_apply (a x : P k n) : refRow a ⬝ᵥ x = pol x a / Q a := by
  have he : dotProductEquiv k (I n) (refRow a) = (Q a)⁻¹ • polar half a :=
    (dotProductEquiv k (I n)).apply_symm_apply _
  have hh := DFunLike.congr_fun he x
  rw [LinearMap.smul_apply,smul_eq_mul] at hh
  rw [pol_swap,pol_eq,div_eq_inv_mul]
  exact hh

theorem refl_apply (a x : P k n) :
    (reflM a).mulVec x = x - (pol x a / Q a) • a := by
  rw [reflM,Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.vecMulVec_mulVec,refRow_apply]
  congr 1
  ext i
  exact mul_comm _ _

theorem refl_det (ha : Q a ≠ 0) : (reflM a).det = -1 := by
  rw [reflM,Matrix.vecMulVec_eq Unit,Matrix.det_one_sub_mul_comm,Matrix.det_unique,
    Matrix.sub_apply,Matrix.one_apply_eq,Matrix.replicateRow_mul_replicateCol_apply,
    refRow_apply,pol_self,add_div,div_self ha]
  ring

theorem refl_iso (ha : Q a ≠ 0) (x : P k n) : Q ((reflM a).mulVec x) = Q x := by
  rw [refl_apply,Q_sub,Q_smul,pol_swap x (_ • a),pol_smul,pol_swap a x,div_mul_cancel₀ _ ha]
  ring

theorem refl_twice (ha : Q a ≠ 0) (x : P k n) :
    (reflM a).mulVec ((reflM a).mulVec x) = x := by
  have he : pol (x - (pol x a / Q a) • a) a = -pol x a := by
    rw [pol_sub,pol_smul,pol_self,mul_add,div_mul_cancel₀ _ ha]
    ring
  rw [refl_apply,refl_apply,he,neg_div,neg_smul,sub_neg_eq_add,sub_add_cancel]

theorem refl_fix (h : pol x a = 0) : (reflM a).mulVec x = x := by
  rw [refl_apply,h,zero_div,zero_smul,sub_zero]

theorem refl_send (hx : Q x = 0) (hy : Q y = 0) (h : pol x y ≠ 0) :
    Q (x-y) ≠ 0 ∧ (reflM (x-y)).mulVec x = y := by
  have hn : Q (x-y) ≠ 0 := by rw [Q_sub,hx,hy,zero_add,zero_sub];exact neg_ne_zero.mpr h
  have he : pol x (x-y) = Q (x-y) := by
    rw [pol_swap,pol_sub,pol_self,Q_sub,pol_swap y x,hx,hy]
  exact ⟨hn,by rw [refl_apply,he,div_self hn,one_smul,sub_sub_cancel]⟩

end IW
end

noncomputable section
namespace IW
open Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ}
    {g : G →* M k n} {L : P k n →ₗ[k] k}

theorem covector (hg : model g)
    (hL : ∃ x, mid x = x ∧ L x ≠ 0)
    (hZ : ∀ x ∈ Z L, (∀ y ∈ Z L, pol x y = 0) → x = 0)
    {a : G} (ha : Diag g a) {p : I n → ℕ} (hp : Axis p n) :
    ∃ i : I n, lev n i = n ∧ p i ≤ n ∧ L ((g a).mulVec (std i)) ≠ 0 := by
  by_contra! h
  let v (i : I n) := if lev n i = n then L ((g a).mulVec (std i)) else 0
  have hv (i : I n) (hi : p i ≤ n) : v i = 0 := by
    unfold v
    split
    · exact h i ‹lev n i = n› hi
    rfl
  let x (i : I n) := v (bar i)
  have hx : mid x = x := by
    apply (mid_eq x).mpr
    intro i hi
    change lev n i ≠ n at hi
    exact ite_eq_right (show lev n (bar i) ≠ n by have := lev_axis n i;omega)
  have hz : x z = 0 := hv z hp.z.le
  have hq : Q x = 0 := by
    rw [Q,hz,Finset.sum_eq_zero]
    · simp
    intro i _
    have he : p (e i) + p (f i) = 2*n := hp (e i)
    by_cases hi : p (e i) ≤ n
    · exact mul_eq_zero_of_right _ (hv (e i) hi)
    exact mul_eq_zero_of_left (hv (f i) (by omega)) _
  have he (i : I n) : pol (std i) x = v i := by
    rcases i with i|i|⟨⟩
    · exact epol _ i
    · exact fpol _ i
    change pol (Pi.single z 1) x = v z
    rw [zpol,hz,hv z hp.z.le,zero_add]
  have hy (y : P k n) (hy : mid y = y) : pol x y = L ((g a).mulVec y) := by
    rw [← expand_std y,Matrix.mulVec_sum,map_sum,pol_eq,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← pol_eq,pol_swap,pol_smul,he,Matrix.mulVec_smul,map_smul,smul_eq_mul]
    by_cases hi : lev n i = n
    · simp only [v,ite_eq_left hi]
    rw [(mid_eq _).mp hy i hi,zero_mul,zero_mul]
  have ht (y : P k n) (hy' : mid y = y) : pol ((g a).mulVec x) y = L y := by
    have hi := hy _ ((ha.inv hg).mid hy')
    rw [Matrix.mulVec_mulVec,← map_mul,mul_inv_cancel,map_one,Matrix.one_mulVec] at hi
    have hj := ppol hg a x ((g a⁻¹).mulVec y)
    rw [Matrix.mulVec_mulVec,← map_mul,mul_inv_cancel,map_one,Matrix.one_mulVec] at hj
    exact hj.trans hi
  have hw : (g a).mulVec x ∈ Z L := by
    refine ⟨ha.mid hx,?_⟩
    rw [← hy x hx,pol_self,hq,zero_add]
  have h0 := hZ _ hw (fun y hy' => (ht y hy'.1).trans hy'.2)
  obtain ⟨y,hy',hly⟩ := hL
  apply hly
  rw [← ht y hy',h0,pol_eq,map_zero,LinearMap.zero_apply]

end IW
end

end LiuInert
