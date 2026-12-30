import Mathlib

namespace LiuPairCount
noncomputable section
open scoped Classical
variable {G : Type} [Group G] (Γ K : Subgroup G)
abbrev Q := DoubleCoset.Quotient (Γ : Set G) (K : Set G)
abbrev cls (x : G) := DoubleCoset.mk Γ K x
abbrev Stab (y : G) := {γ : Γ // y⁻¹ * γ.val * y ∈ K}
abbrev Trans (a x y : G) := {γ : Γ // x⁻¹ * γ.val * y ∈ DoubleCoset.doubleCoset a K K}
abbrev Hit {d : ℕ} (b : Fin d → G) (x y : G) :=
  {i : Fin d // cls Γ K (x * b i) = cls Γ K y}
def Reps (a : G) {d : ℕ} (b : Fin d → G) : Prop :=
  (∀ z : G, z ∈ DoubleCoset.doubleCoset a K K ↔ ∃ i, (b i)⁻¹ * z ∈ K) ∧
  (∀ i l, (b i)⁻¹ * b l ∈ K → i = l)

lemma transport_iff (r y : G) :
    cls Γ K r = cls Γ K y ↔ ∃ g : Γ, r⁻¹ * g.val * y ∈ K := by
  rw [cls,cls,DoubleCoset.eq]
  constructor
  · rintro ⟨u,hu,w,hw,rfl⟩
    exact ⟨⟨u⁻¹,Γ.inv_mem hu⟩, by change r⁻¹ * u⁻¹ * (u * r * w) ∈ K; simpa [mul_assoc]⟩
  · rintro ⟨g,hg⟩
    exact ⟨g.val⁻¹,Γ.inv_mem g.property,_,hg,by group⟩

lemma trans_card {a : G} {d : ℕ} {b : Fin d → G} (hb : Reps K a b) (x y : G) :
    Nat.card (Hit Γ K b x y) * Nat.card (Stab Γ K y) = Nat.card (Trans Γ K a x y) := by
  have h : ∀ i : Hit Γ K b x y, ∃ g : Γ, (x * b i.val)⁻¹ * g.val * y ∈ K :=
    fun i => (transport_iff Γ K _ _).mp i.property
  choose t ht using h
  have hmul (i : Hit Γ K b x y) (u : Stab Γ K y) :
      (b i.val)⁻¹ * (x⁻¹ * (t i * u.val).val * y) ∈ K := by
    convert K.mul_mem (ht i) u.property using 1
    simp only [Subgroup.coe_mul]
    group
  let e : Hit Γ K b x y × Stab Γ K y → Trans Γ K a x y :=
    fun z => ⟨t z.1 * z.2.val, (hb.1 _).mpr ⟨z.1.val, hmul z.1 z.2⟩⟩
  have hinj : Function.Injective e := by
    rintro ⟨i,u⟩ ⟨l,v⟩ eq
    have he : t i * u.val = t l * v.val := congrArg Subtype.val eq
    have h1 := hmul i u
    rw [he] at h1
    have hil : i = l := by
      apply Subtype.ext
      apply hb.2
      convert K.mul_mem h1 (K.inv_mem (hmul l v)) using 1
      group
    subst l
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel he))
  have hsur : Function.Surjective e := by
    intro γ
    obtain ⟨i,hi⟩ := (hb.1 _).mp γ.property
    have h1 : (x * b i)⁻¹ * γ.val.val * y ∈ K := by
      simpa only [mul_inv_rev, mul_assoc] using hi
    let j : Hit Γ K b x y := ⟨i,(transport_iff Γ K _ _).mpr ⟨γ.val,h1⟩⟩
    have h2 : y⁻¹ * ((t j)⁻¹ * γ.val).val * y ∈ K := by
      convert K.mul_mem (K.inv_mem (ht j)) h1 using 1
      simp only [Subgroup.coe_mul,Subgroup.coe_inv]
      change _ = ((x * b i)⁻¹ * (t j).val * y)⁻¹ * _
      group
    refine ⟨(j,⟨_,h2⟩),Subtype.ext ?_⟩
    exact mul_inv_cancel_left (t j) γ.val
  rw [← Nat.card_prod]
  exact Nat.card_congr (Equiv.ofBijective e ⟨hinj,hsur⟩)

lemma trans_inv (a x y : G) : Nat.card (Trans Γ K a x y) =
    Nat.card (Trans Γ K a⁻¹ y x) := by
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.inv Γ) ?_)
  intro g
  change x⁻¹ * g.val * y ∈ DoubleCoset.doubleCoset a K K ↔
    y⁻¹ * g.val⁻¹ * x ∈ DoubleCoset.doubleCoset a⁻¹ K K
  rw [DoubleCoset.mem_doubleCoset,DoubleCoset.mem_doubleCoset]
  constructor
  · rintro ⟨r,hr,s,hs,h⟩
    refine ⟨s⁻¹,K.inv_mem hs,r⁻¹,K.inv_mem hr,?_⟩
    simpa [mul_assoc] using congrArg Inv.inv h
  · rintro ⟨r,hr,s,hs,h⟩
    refine ⟨s⁻¹,K.inv_mem hs,r⁻¹,K.inv_mem hr,?_⟩
    simpa [mul_assoc] using congrArg Inv.inv h

lemma balance {a : G} {d e : ℕ} {b : Fin d → G} {c : Fin e → G}
    (hb : Reps K a b) (hc : Reps K a⁻¹ c) (x y : G) :
    Nat.card (Hit Γ K b x y) * Nat.card (Stab Γ K y) =
    Nat.card (Hit Γ K c y x) * Nat.card (Stab Γ K x) := by
  rw [trans_card Γ K hb,trans_card Γ K hc,trans_inv]

def wt (x : Q Γ K) := Nat.card (Stab Γ K x.out)
def InvFn (f : G → ℂ) : Prop := ∀ γ : Γ, ∀ k : K, ∀ g : G, f (γ.val * g * k.val) = f g

lemma on_out {f : G → ℂ} (hf : InvFn Γ K f) (g : G) :
    f (cls Γ K g).out = f g := by
  obtain ⟨h,hh,k,hk,hg⟩ := DoubleCoset.mk_out_eq_mul Γ K g
  exact (congrArg f hg).trans (hf ⟨h,hh⟩ ⟨k,hk⟩ g)

section
variable [TopologicalSpace G] [IsTopologicalGroup G]

lemma wt_pos [T2Space G] [DiscreteTopology Γ] (hK : IsCompact (K : Set G)) (x : Q Γ K) :
    0 < wt Γ K x := by
  apply Nat.card_pos_iff.mpr
  refine ⟨⟨⟨1,?_⟩⟩,?_⟩
  · simp
  · have hc : IsClosed (Γ : Set G) := Subgroup.isClosed_of_discreteTopology
    have h : IsCompact ((fun z : G => x.out * z * x.out⁻¹) '' (K : Set G)) :=
      hK.image (by fun_prop)
    have hh := (hc.isClosedEmbedding_subtypeVal.isCompact_preimage h).finite_of_discrete
    change Finite ↥{γ : Γ | x.out⁻¹ * γ.val * x.out ∈ K}
    apply Set.finite_coe_iff.mpr
    apply hh.subset
    intro γ hγ
    exact ⟨x.out⁻¹ * γ.val * x.out,hγ,by dsimp;group⟩

lemma finite_support {f : G → ℂ} (hf : InvFn Γ K f) (hn : f ≠ 0)
    (ho : IsOpen (K : Set G)) {C : Set G} (hc : IsCompact C)
    (hs : ∀ g, f g ≠ 0 → ∃ γ : Γ, ∃ z ∈ C, g = γ.val * z) :
    ∃ S : Finset (Q Γ K), S.Nonempty ∧ (∀ x : Q Γ K, x ∈ S ↔ f x.out ≠ 0) := by
  let U : G → Set G := fun a => {z | a⁻¹ * z ∈ K}
  have hu : ∀ a, IsOpen (U a) := fun a =>
    ho.preimage (show Continuous (fun z => a⁻¹ * z) from continuous_const.mul continuous_id)
  have hU : C ⊆ ⋃ a, U a := by
    intro z _
    exact Set.mem_iUnion.mpr ⟨z,by change z⁻¹ * z ∈ K;simp⟩
  obtain ⟨R,hR⟩ := hc.elim_finite_subcover U hu hU
  let S := (R.image (cls Γ K)).filter (fun x => f x.out ≠ 0)
  have hS : ∀ x : Q Γ K, x ∈ S ↔ f x.out ≠ 0 := by
    intro x
    refine ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨?_,h⟩⟩
    obtain ⟨γ,z,hz,e⟩ := hs x.out h
    obtain ⟨r,hr,hrz⟩ := Set.mem_iUnion₂.mp (hR hz)
    refine Finset.mem_image.mpr ⟨r,hr,?_⟩
    change DoubleCoset.mk Γ K r = x
    rw [← DoubleCoset.out_eq' x,DoubleCoset.eq]
    exact ⟨γ.val,γ.property,r⁻¹*z,hrz,by rw [e]; group⟩
  refine ⟨S,?_,hS⟩
  obtain ⟨g,hg⟩ := Function.ne_iff.mp hn
  exact ⟨cls Γ K g,(hS _).mpr (by rw [on_out Γ K hf];exact hg)⟩
end

def pairing (S : Finset (Q Γ K)) (f : G → ℂ) : (G → ℂ) →ₗ[ℂ] ℂ where
  toFun h := ∑ x ∈ S, h x.out * f x.out / (wt Γ K x : ℂ)
  map_add' h l := by simp only [Pi.add_apply, add_mul, add_div, Finset.sum_add_distrib]
  map_smul' c h := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

lemma pairing_ne {S : Finset (Q Γ K)} {f : G → ℂ} (hs : S.Nonempty)
    (hf : ∀ x : Q Γ K, x ∈ S ↔ f x.out ≠ 0) (hw : ∀ x, 0 < wt Γ K x) :
    pairing Γ K S f (fun g => star (f g)) ≠ 0 := by
  have h : 0 < (∑ x ∈ S, star (f x.out) * f x.out / (wt Γ K x : ℂ)).re := by
    rw [Complex.re_sum]
    apply Finset.sum_pos _ hs
    intro i hi
    change 0 < ((starRingEnd ℂ) (f i.out) * f i.out / (wt Γ K i : ℂ)).re
    rw [← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_natCast, Complex.div_ofReal_re,
      Complex.ofReal_re]
    exact div_pos (Complex.normSq_pos.mpr ((hf i).mp hi)) (by exact_mod_cast hw i)
  intro h0
  change (∑ x ∈ S, star (f x.out) * f x.out / (wt Γ K x : ℂ)) = 0 at h0
  rw [h0,Complex.zero_re] at h
  exact (lt_irrefl _ h)


lemma fiber_sum {d : ℕ} (b : Fin d → G) (x : Q Γ K) (S : Finset (Q Γ K))
    {f : G → ℂ} (hf : InvFn Γ K f)
    (hs : ∀ i, f (x.out * b i) ≠ 0 → cls Γ K (x.out * b i) ∈ S) :
    (∑ i, f (x.out * b i)) = ∑ y ∈ S, (Nat.card (Hit Γ K b x.out y.out) : ℂ) * f y.out := by
  let u := fun i => cls Γ K (x.out * b i)
  calc
    _ = ∑ i, ∑ y ∈ S, if u i = y then f y.out else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_ite_eq]
      by_cases h : u i ∈ S
      · rw [ite_eq_left h]
        exact (on_out Γ K hf _).symm
      · rw [ite_eq_right h]
        exact Classical.byContradiction (fun h0 => h (hs i h0))
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      rw [← Finset.sum_filter, Finset.sum_const,nsmul_eq_mul]
      have h : cls Γ K y.out = y := DoubleCoset.out_eq' y
      unfold Hit
      rw [h,Nat.card_eq_fintype_card,Fintype.card_subtype]

lemma transpose {S : Finset (Q Γ K)} {f h : G → ℂ} (hf : InvFn Γ K f) (hh : InvFn Γ K h)
    (hs : ∀ x : Q Γ K, x ∈ S ↔ f x.out ≠ 0)
    (hw : ∀ x, 0 < wt Γ K x)
    {a : G} {d e : ℕ} {p : Fin d → G} {q : Fin e → G} (hp : Reps K a p)
    (hq : Reps K a⁻¹ q) (c : ℂ) (he : ∀ y, ∑ i, f (y * q i) = c * f y) :
    pairing Γ K S f (fun g => ∑ i, h (g * p i)) = c * pairing Γ K S f h := by
  let R := S ∪ S.biUnion (fun x => Finset.univ.image (fun i => cls Γ K (x.out * p i)))
  have hR : S ⊆ R := Finset.subset_union_left
  have hT : ∀ x ∈ S, (∑ i, h (x.out * p i)) =
      ∑ y ∈ R, (Nat.card (Hit Γ K p x.out y.out) : ℂ) * h y.out := by
    intro x hx
    apply fiber_sum Γ K p x R hh
    intro i _
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨x,hx,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩)
  have hQ (y : Q Γ K) : (∑ i, f (y.out * q i)) =
      ∑ x ∈ S, (Nat.card (Hit Γ K q y.out x.out) : ℂ) * f x.out := by
    apply fiber_sum Γ K q y S hf
    intro i hi
    apply (hs _).mpr
    rw [on_out Γ K hf]
    exact hi
  have hbal (x y : Q Γ K) :
      ((Nat.card (Hit Γ K p x.out y.out) : ℂ) * h y.out) * f x.out / (wt Γ K x : ℂ) =
      h y.out * ((Nat.card (Hit Γ K q y.out x.out) : ℂ) * f x.out) / (wt Γ K y : ℂ) := by
    have hcross : (Nat.card (Hit Γ K p x.out y.out) : ℂ) * (wt Γ K y : ℂ) =
        (Nat.card (Hit Γ K q y.out x.out) : ℂ) * (wt Γ K x : ℂ) := by
      exact_mod_cast balance Γ K hp hq x.out y.out
    apply (div_eq_div_iff (by exact_mod_cast (hw x).ne') (by exact_mod_cast (hw y).ne')).mpr
    linear_combination h y.out * f x.out * hcross
  change ∑ x ∈ S, (∑ i, h (x.out * p i)) * f x.out / (wt Γ K x : ℂ) =
    c * ∑ y ∈ S, h y.out * f y.out / (wt Γ K y : ℂ)
  calc
    _ = ∑ x ∈ S, ∑ y ∈ R, h y.out *
        ((Nat.card (Hit Γ K q y.out x.out) : ℂ) * f x.out) / (wt Γ K y : ℂ) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [hT x hx, Finset.sum_mul, Finset.sum_div]
      exact Finset.sum_congr rfl fun y _ => hbal x y
    _ = ∑ y ∈ R, c * (h y.out * f y.out / (wt Γ K y : ℂ)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      rw [← Finset.sum_div, ← Finset.mul_sum, ← hQ y,he]
      ring
    _ = _ := by
      rw [Finset.mul_sum]
      symm
      refine Finset.sum_subset hR ?_
      intro y _ hy
      have h0 := not_ne_iff.mp (mt (hs y).mpr hy)
      rw [h0,mul_zero,zero_div,mul_zero]

end
end LiuPairCount

theorem Conjectures.LanglandsBridges.AssemblyInverseCosetFunctional :
  (by
  classical
  exact
    ∀ (G J : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      (Γ K : Subgroup G) [DiscreteTopology Γ] (A : Submodule ℂ (G → ℂ))
      (f : G → ℂ) (a : J → G) (c : J → ℂ) (n m : J → ℕ)
      (p : ∀ j, Fin (n j) → G) (q : ∀ j, Fin (m j) → G),
      let reps := fun (h : G) (d : ℕ) (b : Fin d → G) =>
        (∀ z : G, z ∈ DoubleCoset.doubleCoset h K K ↔ ∃ i, (b i)⁻¹ * z ∈ K) ∧
        (∀ i l, (b i)⁻¹ * b l ∈ K → i = l)
      let X := DoubleCoset.Quotient (Γ : Set G) (K : Set G)
      let wt := fun x : X => Nat.card {γ : Γ // x.out⁻¹ * γ.val * x.out ∈ K}
      let T := fun (j : J) (h : G → ℂ) (g : G) => ∑ i, h (g * p j i)
      IsOpen (K : Set G) → IsCompact (K : Set G) →
      (∀ h ∈ A, ∀ γ : Γ, ∀ k : K, ∀ g : G, h (γ.val * g * k.val) = h g) →
      (∀ h ∈ A, (fun g => star (h g)) ∈ A) →
      (∀ j, reps (a j) (n j) (p j) ∧ reps (a j)⁻¹ (m j) (q j)) →
      f ∈ A → f ≠ 0 → (∃ C : Set G, IsCompact C ∧
        ∀ g, f g ≠ 0 → ∃ γ : Γ, ∃ z ∈ C, g = γ.val * z) →
      (∀ j g, ∑ i, f (g * q j i) = c j * f g) →
      ∃ S : Finset X, (∀ x : X, x ∈ S ↔ f x.out ≠ 0) ∧
        ∃ φ : (G → ℂ) →ₗ[ℂ] ℂ,
          (∀ h, φ h = ∑ x ∈ S, h x.out * f x.out / (wt x : ℂ)) ∧
          (∃ h ∈ A, φ h ≠ 0) ∧
          ∀ j, ∀ h ∈ A, φ (T j h) = c j * φ h) := by
  classical
  intro G J _ _ _ _ Γ K _ A f a c n m p q reps X wt T ho hk hA hstar hreps hf hn hs he
  obtain ⟨C,hc,hC⟩ := hs
  obtain ⟨S,hne,hS⟩ := LiuPairCount.finite_support Γ K (hA f hf) hn ho hc hC
  have hw := LiuPairCount.wt_pos Γ K hk
  exact ⟨S,hS,LiuPairCount.pairing Γ K S f,fun _ => rfl,
    ⟨_,hstar f hf,LiuPairCount.pairing_ne Γ K hne hS hw⟩,
    fun j h hh => LiuPairCount.transpose Γ K (hA f hf) (hA h hh) hS hw
      (hreps j).1 (hreps j).2 (c j) (he j)⟩
