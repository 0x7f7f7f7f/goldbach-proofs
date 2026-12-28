import Mathlib

noncomputable section
open Finset Module
open scoped Classical
namespace RegPair

theorem core : ∀ (F E:Type) [NontriviallyNormedField F] [IsUltrametricDist F]
  [AddCommGroup E] [Module F E] [FiniteDimensional F E]
  (br:E →ₗ[F] E →ₗ[F] E) (B:E →ₗ[F] E →ₗ[F] F)
  (e:E) (N b:Submodule F E) (L:ℤ → Submodule F E)
  (r:ℕ) (v:Module.Basis (Fin r) F N) (h:Fin r → ℤ),
  let z:=LinearMap.ker (br.flip e)
  let ω:=fun x y => B e (br x y)
  IsCompl N b → z≤b → (∀ x,br x x=0) →
  e∈L (-1) → iSupIndep L →
  (∀ x y z,B (br x y) z=B x (br y z)) →
  (∀ x,(∀ y,B x y=0) → x=0) →
  (∀ i,0<h i ∧ (v i).val∈L (h i)) →
  (∀ i j,∀ x∈L i,∀ y∈L j,br x y∈L (i+j)) →
  (∀ j:ℤ,j≠1 → ∀ x∈L j,B e x=0) →
  b=⨆ j:{j:ℤ // j≤0},L j.val →
  (∀ x∈N,∀ y∈N,ω x y=0) ∧ (∀ x∈b,∀ y∈b,ω x y=0) ∧
  (∀ x,(∀ y,ω x y=0) ↔ x∈z) ∧ Module.finrank F (LinearMap.range (br.flip e))=2*r ∧
  (∀ j : Fin r, ∃ x ∈ b, ∀ i, ω (v i) x = if i=j then 1 else 0) := by
  intro F E _ _ _ _ _ br B e N b L r v h z ω hc hz hal _ _ hi hnd hv hg hb hh
  let T := br.compr₂ (B e)
  have skew (x y : E) : T x y = -T y x := by
    have hxy : br x y = -br y x := by
      have aux := hal (x+y)
      simp only [map_add, LinearMap.add_apply,hal,zero_add,add_zero] at aux
      exact eq_neg_of_add_eq_zero_right aux
    change B e (br x y) = -B e (br y x)
    rw [hxy,map_neg]
  have crit (x : E) : (∀ y, ω x y = 0) ↔ x ∈ z := by
    have hxe : br e x = -br x e := by
      have aux := hal (e+x)
      simp only [map_add, LinearMap.add_apply,hal,zero_add,add_zero] at aux
      exact eq_neg_of_add_eq_zero_right aux
    change (∀ y, B e (br x y) = 0) ↔ br x e = 0
    simp_rw [← hi e x,hxe,map_neg,LinearMap.neg_apply,neg_eq_zero]
    exact ⟨hnd _,fun hx y => by rw [hx,map_zero,LinearMap.zero_apply]⟩
  have van (i j : Fin r) : T (v i) (v j) = 0 :=
    hb _ (by have := (hv i).1; have := (hv j).1; omega) _ (hg _ _ _ (hv i).2 _ (hv j).2)
  have isoN (x : E) (hx : x ∈ N) (y : E) (hy : y ∈ N) : T x y = 0 := by
    let S := T.compl₁₂ N.subtype N.subtype
    have hzero : S = 0 := by
      apply v.ext
      intro i
      apply v.ext
      exact fun j => van i j
    change S ⟨x,hx⟩ ⟨y,hy⟩ = 0
    rw [hzero]
    rfl
  have isoB (x : E) (hx : x ∈ b) (y : E) (hy : y ∈ b) : T x y = 0 := by
    rw [hh] at hx hy
    refine Submodule.iSup_induction _ (motive := fun a => T a y = 0) hx ?_ ?_ ?_
    · intro i x hx
      refine Submodule.iSup_induction _ (motive := fun a => T x a = 0) hy ?_ ?_ ?_
      · intro j y hy
        exact hb (i.val+j.val) (by have := i.property; have := j.property; omega) _ (hg _ _ _ hx _ hy)
      · rw [map_zero]
      · intro _ _ h₁ h₂; rw [map_add,h₁,h₂,zero_add]
    · simp
    · intro _ _ h₁ h₂; rw [map_add,LinearMap.add_apply,h₁,h₂,zero_add]
  let P := T.compl₁₂ N.subtype b.subtype
  have split (x : E) : ∃ n ∈ N, ∃ t ∈ b, n+t=x :=
    Submodule.mem_sup.mp (show x ∈ N ⊔ b by rw [hc.sup_eq_top]; trivial)
  have hsur : Function.Surjective P.flip := by
    apply LinearMap.flip_surjective_iff₁.mpr
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have hxz : x.val ∈ z := by
      apply (crit x.val).mp
      intro y
      obtain ⟨n,hn,t,ht,rfl⟩ := split y
      change T x.val (n+t) = 0
      rw [map_add,isoN _ x.property _ hn,zero_add]
      exact DFunLike.congr_fun hx (⟨t,ht⟩ : b)
    exact Subtype.ext (Submodule.disjoint_def.mp hc.disjoint x.val x.property (hz hxz))
  have hker : LinearMap.ker P.flip = z.comap b.subtype := by
    ext x
    rw [LinearMap.mem_ker,Submodule.mem_comap, ← crit]
    constructor
    · intro hx y
      obtain ⟨n,hn,t,ht,rfl⟩ := split y
      change T x.val (n+t) = 0
      rw [map_add,isoB _ x.property _ ht, add_zero,skew]
      have hm : T n x.val = 0 := DFunLike.congr_fun hx (⟨n,hn⟩ : N)
      rw [hm,neg_zero]
    · intro hx
      ext n
      change T n.val x.val = 0
      rw [skew]
      exact neg_eq_zero.mpr (hx n.val)
  refine ⟨isoN,isoB,crit,?_,?_⟩
  · have hP := P.flip.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsur, finrank_top, hker,
      (Submodule.comapSubtypeEquivOfLe hz).finrank_eq] at hP
    have hvf : finrank F N = r := by rw [finrank_eq_card_basis v,Fintype.card_fin]
    have hd : finrank F (N →ₗ[F] F) = finrank F N := Subspace.dual_finrank_eq
    have hdim := Submodule.finrank_add_eq_of_isCompl hc
    have htot := (br.flip e).finrank_range_add_finrank_ker
    change finrank F (LinearMap.range (br.flip e)) + finrank F z = _ at htot
    omega
  · intro j
    obtain ⟨x,hx⟩ := hsur (v.coord j)
    refine ⟨x,x.property,fun i => ?_⟩
    change P.flip x (v i) = _
    rw [hx]
    simp [Module.Basis.coord_apply,Finsupp.single_apply]

end RegPair
