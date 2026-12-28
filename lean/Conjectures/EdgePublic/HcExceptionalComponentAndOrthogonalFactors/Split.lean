import Mathlib

namespace ExFactor

private theorem stable_closure {G : Type} [Group G] {s : Set G} (e : MulAut G)
    (hs : ∀ x ∈ s, e x ∈ s) (x : G) (hx : x ∈ Subgroup.closure s) :
    e x ∈ Subgroup.closure s := by
  induction hx using Subgroup.closure_induction with
  | mem y hy => exact Subgroup.subset_closure (hs y hy)
  | one => rw [map_one]; exact Subgroup.one_mem _
  | mul y z _ _ hy hz => rw [map_mul]; exact Subgroup.mul_mem _ hy hz
  | inv y _ hy => rw [map_inv]; exact Subgroup.inv_mem _ hy

theorem split : (∀ (Γ G I:Type) [Group Γ] [Group G] [Fintype I]
 (σ:Γ →* MulAut G) (perm:Γ →* Equiv.Perm I)
 (U:I → Subgroup G) (Z:Subgroup G) (b:I),
 (∀ i,(U i).Normal) → Z≤Subgroup.center G →
 (∀ i j,i≠j → ∀ x∈U i,∀ y∈U j,x*y=y*x) →
 Z⊔Subgroup.closure {x | ∃ i,x∈U i}=⊤ →
 (∀ g,perm g b=b) →
 (∀ g x,x∈Z ↔ σ g x∈Z) →
 (∀ g i x,x∈U i ↔ σ g x∈U (perm g i)) →
 let H := Subgroup.closure {x | ∃ i,i≠b ∧ x∈U i}
 let J := Z⊔U b
 H.Normal ∧ J.Normal ∧ H⊔J=⊤ ∧
 (∀ h∈H,∀ j∈J,h*j=j*h) ∧
 (∀ g x,(x∈H ↔ σ g x∈H) ∧ (x∈J ↔ σ g x∈J)) ∧
 ∃ f:H×J →* G,(∀ x,f x=x.1.val*x.2.val) ∧ Function.Surjective f ∧
 (∀ x∈f.ker,x.1.val=x.2.val⁻¹ ∧ x.1.val∈H⊓J ∧
 ∀ h:H,x.1*h=h*x.1)) := by
  intro Γ G I _ _ _ σ perm U Z b hN hZ hc hgen hfix hz hu H J
  have : Z.Normal := Subgroup.normal_of_le_center hZ
  have : (U b).Normal := hN b
  have hJ : J.Normal := by unfold J; infer_instance
  have hH : H.Normal := by
    constructor
    intro x hx g
    apply stable_closure (MulAut.conj g) _ x hx
    rintro y ⟨i, hi, hy⟩
    exact ⟨i, hi, (hN i).conj_mem y hy g⟩
  have htop : H ⊔ J = ⊤ := by
    apply top_unique
    rw [← hgen]
    refine sup_le (le_trans (show Z ≤ J from le_sup_left) le_sup_right)
      ((Subgroup.closure_le _).mpr ?_)
    rintro y ⟨i, hy⟩
    by_cases hi : i = b
    · subst i
      exact Subgroup.mem_sup_right (Subgroup.mem_sup_right hy)
    · exact Subgroup.mem_sup_left (Subgroup.subset_closure ⟨i, hi, hy⟩)
  have hcent : H ≤ Subgroup.centralizer (J : Set G) := by
    apply (Subgroup.closure_le _).mpr
    rintro x ⟨i, hi, hx⟩
    apply Subgroup.mem_centralizer_iff.mpr
    intro y hy
    obtain ⟨z, hz', u, hu', rfl⟩ := Subgroup.mem_sup_of_normal_right.mp
      (show y ∈ Z ⊔ U b from hy)
    rw [mul_assoc, ← hc i b hi x hx u hu', ← mul_assoc,
      ← Subgroup.mem_center_iff.mp (hZ hz') x, mul_assoc]
  have hcomm : ∀ h ∈ H, ∀ j ∈ J, h*j = j*h :=
    fun h hh j hj => (Subgroup.mem_centralizer_iff.mp (hcent hh) j hj).symm
  have stableH : ∀ g x, x ∈ H → σ g x ∈ H := by
    intro g
    apply stable_closure
    rintro x ⟨i, hi, hx⟩
    exact ⟨perm g i, fun he => hi ((perm g).injective (he.trans (hfix g).symm)),
      (hu g i x).mp hx⟩
  have stableJ : ∀ g x, x ∈ J → σ g x ∈ J := by
    intro g x hx
    obtain ⟨z, hz', u, hu', rfl⟩ := Subgroup.mem_sup_of_normal_right.mp
      (show x ∈ Z ⊔ U b from hx)
    rw [map_mul]
    have h := (hu g b u).mp hu'
    rw [hfix] at h
    exact J.mul_mem (Subgroup.mem_sup_left ((hz g z).mp hz')) (Subgroup.mem_sup_right h)
  have both (K : Subgroup G) (s : ∀ g x, x ∈ K → σ g x ∈ K) (g : Γ) (x : G) :
      x ∈ K ↔ σ g x ∈ K := by
    refine ⟨s g x, fun hx => ?_⟩
    have := s g⁻¹ _ hx
    rwa [map_inv, MulAut.inv_apply_self] at this
  refine ⟨hH, hJ, htop, hcomm, fun g x => ⟨both H stableH g x, both J stableJ g x⟩, ?_⟩
  let f : H × J →* G :=
    { toFun := fun x => x.1.val * x.2.val
      map_one' := one_mul (1 : G)
      map_mul' := by
        intro x y
        change (x.1.val * y.1.val) * (x.2.val * y.2.val) =
          (x.1.val * x.2.val) * (y.1.val * y.2.val)
        rw [mul_assoc, ← mul_assoc y.1.val, hcomm _ y.1.property _ x.2.property,
          mul_assoc x.2.val, mul_assoc] }
  refine ⟨f, fun _ => rfl, ?_, ?_⟩
  · intro y
    have hy : y ∈ H ⊔ J := by rw [htop]; exact Subgroup.mem_top _
    obtain ⟨h, hh, j, hj, he⟩ := Subgroup.mem_sup_of_normal_right.mp hy
    exact ⟨(⟨h, hh⟩, ⟨j, hj⟩), he⟩
  · intro x hx
    have he : x.1.val = x.2.val⁻¹ := eq_inv_of_mul_eq_one_left (MonoidHom.mem_ker.mp hx)
    have hj : x.1.val ∈ J := he.symm ▸ J.inv_mem x.2.property
    exact ⟨he, ⟨x.1.property, hj⟩, fun h =>
      Subtype.ext (hcomm _ h.property _ hj).symm⟩

end ExFactor
