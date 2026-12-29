import Mathlib

namespace Fix156

theorem cosets {E D : Type} [Group E] (f : E → D) (W P : Set E)
    (hf : (f '' W).Finite) (hp : P.Finite)
    (hd : ∀ x ∈ W, ∀ y ∈ W, f x = f y → x * y⁻¹ ∈ P) : W.Finite := by
  apply Set.Finite.of_finite_fibers f hf
  rintro _ ⟨y, hy, rfl⟩
  apply (hp.image (fun t : E => t * y)).subset
  rintro x ⟨hx, he⟩
  exact ⟨_, hd x hx y hy he, inv_mul_cancel_right x y⟩

theorem fixed (Γ J E : Type) [Group Γ] [Group J] [Group E]
    (σ : Γ →* J) (ι : E →* J) (r : Γ →* MulAut E) (A : Subgroup J)
    (hr : ∀ g x, ι (r g x) = σ g * ι x * (σ g)⁻¹)
    (ha : Set.Finite {x : E | ι x ∈ A})
    (hs : ∃ S : Finset J, ∀ x ∈ Subgroup.centralizer (Set.range σ),
      ∃ s ∈ S, x*s⁻¹ ∈ A) :
    Set.Finite {x : E | ∀ g, r g x = x} := by
  classical
  obtain ⟨S, hs⟩ := hs
  let W : Set E := {x : E | ∀ g, r g x = x}
  have aux (x : E) (hx : x ∈ W) : ∃ s ∈ S, ι x * s⁻¹ ∈ A := by
    apply hs
    rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨g,rfl⟩
    have eq := hr g x
    rw [show r g x = x from hx g] at eq
    exact (mul_inv_eq_iff_eq_mul.mp eq.symm)
  choose f hf he using aux
  let F (x : E) := if h : x ∈ W then f x h else 1
  have hu (x : E) (hx : x ∈ W) : F x = f x hx := dite_eq_left hx
  apply cosets F W _ _ ha
  · intro x hx y hy eq
    rw [hu x hx, hu y hy] at eq
    have h := A.mul_mem (he x hx) (A.inv_mem (he y hy))
    rw [eq, mul_inv_rev, inv_inv, ← mul_assoc, inv_mul_cancel_right] at h
    change ι (x * y⁻¹) ∈ A
    rwa [map_mul, map_inv]
  · apply S.finite_toSet.subset
    rintro _ ⟨x,hx,rfl⟩
    rw [hu x hx]
    exact hf x hx

theorem finiteFibres (Γ E I B : Type) [Group Γ] [Group E] [Group B]
    (Q : E →* (I → B)) (r : Γ →* MulAut E)
    (hk : Set.Finite (Q.ker : Set E))
    (hs : ∃ S : Finset Γ, ∀ x : E, (∀ g ∈ S, r g x = x) → ∀ g, r g x = x)
    (hf : Set.Finite {x : E | ∀ g, r g x = x}) :
    Set.Finite {x : E | ∀ g, Q (r g x) = Q x} := by
  classical
  obtain ⟨S, hs⟩ := hs
  let F (x : E) (g : ↥S) := x⁻¹ * r g.val x
  let W : Set E := {x : E | ∀ g, Q (r g x) = Q x}
  have finite : (F '' W).Finite := by
    have : Finite ↥Q.ker := Set.finite_coe_iff.mpr hk
    apply (Set.finite_range (fun h : ↥S → ↥Q.ker => fun g => (h g).val)).subset
    rintro _ ⟨x,hx,rfl⟩
    have aux (g : ↥S) : F x g ∈ Q.ker := by
      rw [MonoidHom.mem_ker, show F x g = x⁻¹ * r g.val x from rfl, map_mul, map_inv, hx g.val,
        inv_mul_cancel]
    exact ⟨fun g => ⟨_,aux g⟩,rfl⟩
  apply cosets F W _ finite hf
  intro x _ y _ he
  apply hs (x * y⁻¹)
  intro g hg
  have eq : x⁻¹ * r g x = y⁻¹ * r g y := congrFun he ⟨g,hg⟩
  have hh : r g x = x * (y⁻¹ * r g y) := by rw [← eq, mul_inv_cancel_left]
  rw [map_mul, map_inv, hh, ← mul_assoc, mul_inv_cancel_right]

end Fix156

namespace Orbit156

theorem orbit :
    (∀ (Γ I G : Type) [Group Γ] [Fintype I] [Group G]
      (a : Γ →* Equiv.Perm I) (r : Γ → I → MulAut G)
      (S : Set I) (K : I → Subgroup G) (N : Subgroup Γ),
      let fixed := {x : I → G | ∀ g i, x (a g i) = r g i (x i)}
      let atRep := {y : ↥S → G | ∀ i g, a g i.val = i.val → r g i.val (y i) = y i}
      let ev := fun (x : I → G) (i : ↥S) => x i.val
      (∀ g h i, r (g*h) i = r g (a h i) * r h i) →
      (∀ i, ∃! j : ↥S, ∃ g, a g j.val = i) →
      (∀ g i x, x ∈ K i ↔ r g i x ∈ K (a g i)) →
      (∀ g ∈ N, ∀ i, a g i = i ∧ r g i = 1) →
      Set.BijOn ev fixed atRep ∧ (∀ x y, ev (x*y) = ev x * ev y) ∧
      (∀ x ∈ fixed, (∀ i, x i ∈ K i) ↔ ∀ i, ev x i ∈ K i.val) ∧
      (∀ i, ∀ g ∈ N, a g i = i ∧ r g i = 1)) := by
  intro Γ I G _ _ _ a r S K N fixed atRep ev hr hrep hK hN
  have hex : ∀ i, ∃ j : ↥S, ∃ g, a g j.val = i := fun i => (hrep i).exists
  choose rep v hv using hex
  refine ⟨⟨?_, ?_, ?_⟩, fun _ _ => rfl, ?_, fun i g hg => hN g hg i⟩
  · intro x hx j g hg
    change r g j.val (x j.val) = x j.val
    exact (hx g j.val).symm.trans (congrArg x hg)
  · intro x hx y hy heq
    funext i
    have hxy : x (rep i).val = y (rep i).val := congrFun heq (rep i)
    have hxi := hx (v i) (rep i).val
    have hyi := hy (v i) (rep i).val
    rw [hv] at hxi hyi
    rw [hxi, hyi, hxy]
  · intro y hy
    let x := fun i => r (v i) (rep i).val (y (rep i))
    have hval (i : I) (j : ↥S) (g : Γ) (hg : a g j.val = i) :
        x i = r g j.val (y j) := by
      have he : rep i = j := (hrep i).unique ⟨v i, hv i⟩ ⟨g, hg⟩
      have hi : a (v i) j.val = i := he ▸ hv i
      have hk : a (g⁻¹ * v i) j.val = j.val := by
        apply (a g).injective
        rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel_left, hi, hg]
      have hm := hr g (g⁻¹ * v i) j.val
      rw [mul_inv_cancel_left, hk] at hm
      dsimp only [x]
      rw [he, hm, MulAut.mul_apply, hy j _ hk]
    refine ⟨x, ?_, ?_⟩
    · intro g i
      have hit : a (g * v i) (rep i).val = a g i := by
        rw [map_mul, Equiv.Perm.mul_apply, hv]
      rw [hval _ _ _ hit, hr, hv, MulAut.mul_apply]
    · funext j
      exact (hval j.val j 1 (by simp)).trans (hy j 1 (by simp))
  · intro x hx
    refine ⟨fun hall j => hall j.val, ?_⟩
    intro hall i
    have hm := (hK (v i) (rep i).val (x (rep i).val)).mp (hall (rep i))
    rw [← hx, hv] at hm
    exact hm

theorem lift (Γ I B : Type) [Group Γ] [Group B] (a : Γ →* Equiv.Perm I) (o : I)
    (Γ₁ : Subgroup Γ) (t : ↥Γ₁ →* B) (H : Subgroup B) (u : Γ → I → B)
    (hfix : ∀ g, g ∈ Γ₁ ↔ a g o = o) (htr : ∀ i, ∃ g, a g o = i)
    (hu : ∀ g h i, u (g*h) i = u g (a h i) * u h i)
    (ht : ∀ g : ↥Γ₁, t g = u g.val o)
    (hh : ∀ g i, ∀ x ∈ H, u g i * x * (u g i)⁻¹ ∈ H)
    (x : B) (hx : x ∈ H) (hc : ∀ g, Commute x (t g)) :
    ∃ f : I → B, (∀ i, f i ∈ H) ∧ f o = x ∧
      ∀ g i, f (a g i) = u g i * f i * (u g i)⁻¹ := by
  choose v hv using htr
  have hbase (g : Γ) (hg : a g o = o) : u g o * x * (u g o)⁻¹ = x := by
    have hcg := hc ⟨g, (hfix g).mpr hg⟩
    rw [ht] at hcg
    rw [← hcg.eq, mul_inv_cancel_right]
  let f := fun i => u (v i) o * x * (u (v i) o)⁻¹
  have hmul (b c : B) : b * c * x * (b * c)⁻¹ = b * (c * x * c⁻¹) * b⁻¹ := by
    simp only [mul_inv_rev, mul_assoc]
  have hval (i : I) (g : Γ) (hg : a g o = i) : f i = u g o * x * (u g o)⁻¹ := by
    have hk : a (g⁻¹ * v i) o = o := by
      apply (a g).injective
      rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel_left, hv, hg]
    have hm := hu g (g⁻¹ * v i) o
    rw [mul_inv_cancel_left, hk] at hm
    dsimp only [f]
    rw [hm, hmul, hbase _ hk]
  refine ⟨f, fun i => hh (v i) o x hx, hbase (v o) (hv o), ?_⟩
  intro g i
  have hit : a (g * v i) o = a g i := by rw [map_mul, Equiv.Perm.mul_apply, hv]
  rw [hval _ _ hit, hu, hv, hmul]

end Orbit156

namespace Poly156

theorem transfer (Γ J B k K : Type) [Group Γ] [TopologicalSpace Γ] [Group J] [Group B]
    [Field K] [Field k] [TopologicalSpace k] [IsTopologicalRing k]
    [Algebra K k] [Algebra.IsAlgebraic K k]
    (σ : Γ →* J) (Γ₁ : Subgroup Γ) (L : Subgroup J) (p : ↥L →* B) (ρ : ↥Γ₁ →* ↥L)
    (m n : ℕ) (X : J →* Matrix (Fin m) (Fin m) k) (Y : B →* Matrix (Fin n) (Fin n) k)
    (hr : ∀ g : ↥Γ₁, (ρ g).val = σ g.val) :
      let t := p.comp ρ
      (∀ i j, Continuous fun g => X (σ g) i j) →
      (∃ F : Subalgebra K k, FiniteDimensional K ↥F ∧
        ∀ g i j, X (σ g) i j ∈ F) →
      (∀ i j, ∃ f : MvPolynomial (Fin m × Fin m) k, ∀ x : ↥L,
        Y (p x) i j = MvPolynomial.eval (fun d => X x.val d.1 d.2) f) →
      (∀ i j, Continuous fun g => Y (t g) i j) ∧
      (∃ F : Subalgebra K k, FiniteDimensional K ↥F ∧
        ∀ g i j, Y (t g) i j ∈ F) := by
  classical
  intro t hcont hfin hpoly
  choose f hf using hpoly
  let v := fun (g : ↥Γ₁) (d : Fin m × Fin m) => X (σ g.val) d.1 d.2
  have he (g : ↥Γ₁) (i j : Fin n) : Y (t g) i j = MvPolynomial.eval (v g) (f i j) := by
    change Y (p (ρ g)) i j = _
    rw [hf, hr]
  constructor
  · intro i j
    have hc : Continuous v := continuous_pi fun d =>
      (hcont d.1 d.2).comp continuous_subtype_val
    simp_rw [he]
    exact (MvPolynomial.continuous_eval (f i j)).comp hc
  obtain ⟨F, hF, hX⟩ := hfin
  have hfg : F.FG :=
    Subalgebra.fg_of_fg_toSubmodule (Module.Finite.iff_fg (N := F.toSubmodule) |>.mp hF)
  obtain ⟨s, hs⟩ := hfg
  let c : Finset k := Finset.univ.biUnion fun i =>
    Finset.univ.biUnion fun j => (f i j).support.image (f i j).coeff
  let A := Algebra.adjoin K (↑(s ∪ c) : Set k)
  have hle : F ≤ A := by
    rw [← hs]
    exact Algebra.adjoin_mono (by intro z hz; exact Finset.mem_union_left _ hz)
  refine ⟨A, ?_, ?_⟩
  · exact Algebra.finite_adjoin_of_finite_of_isIntegral (Finset.finite_toSet _)
      (fun z _ => Algebra.IsIntegral.isIntegral z)
  intro g i j
  rw [he]
  apply MvPolynomial.eval_mem
  · intro b hb
    apply Algebra.subset_adjoin
    apply Finset.mem_union_right
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr
      ⟨j, Finset.mem_univ _, Finset.mem_image.mpr ⟨b, hb, rfl⟩⟩⟩
  · intro d
    exact hle (hX g.val d.1 d.2)

end Poly156

namespace Conn156

def fi {G : Type} [Group G] (V W : Subgroup G) : Prop :=
  ∃ S : Finset G, ∀ x ∈ V, ∃ s ∈ S, x*s⁻¹ ∈ W

def conn {G : Type} [Group G] (V : Subgroup G) : Subgroup G :=
  V ⊓ ⨅ W : {W : Subgroup G // fi V W}, W.val

def der {G : Type} [Group G] (V : Subgroup G) : Subgroup G :=
  Subgroup.closure {x | ∃ b ∈ V, ∃ c ∈ V, x = b*c*b⁻¹*c⁻¹}

theorem bridge (J B : Type) [Group J] [Group B] (M L : Subgroup J) (p : ↥L →* B)
    (hle : L ≤ M) (hfi : fi M L) (hfc : fi M (conn M)) :
    conn p.range = ((conn M).comap L.subtype).map p ∧
    (conn M = der (conn M) → conn p.range = der (conn p.range)) := by
  classical
  have hconn {G : Type} [Group G] {V W : Subgroup G} (h : fi V W) : conn V ≤ W :=
    inf_le_right.trans (iInf_le (fun U : {U : Subgroup G // fi V U} => U.val) ⟨W, h⟩)
  have hCL := hconn hfi
  let D := (conn M).comap L.subtype
  have hforward : fi p.range (D.map p) := by
    obtain ⟨S, hS⟩ := hfc
    let f : J → ↥L := fun s => if h : s ∈ L then ⟨s, h⟩ else 1
    refine ⟨S.image (fun s => p (f s)), ?_⟩
    rintro _ ⟨x, rfl⟩
    obtain ⟨s, hs, hx⟩ := hS x.val (hle x.property)
    have hsL : s ∈ L := by
      have h := L.mul_mem (L.inv_mem (hCL hx)) x.property
      simpa using h
    refine ⟨p (f s), Finset.mem_image_of_mem _ hs, x * (f s)⁻¹, ?_, ?_⟩
    · change x.val * (f s).val⁻¹ ∈ conn M
      simpa [f, hsL] using hx
    · rw [map_mul, map_inv]
  have hback (W : Subgroup B) (hW : fi p.range W) :
      fi M ((W.comap p).map L.subtype) := by
    obtain ⟨S, hS⟩ := hfi
    obtain ⟨T, hT⟩ := hW
    have hrep (t : B) : ∃ z : ↥L, ∀ x : ↥L, p x * t⁻¹ ∈ W → p z * t⁻¹ ∈ W := by
      by_cases h : ∃ z : ↥L, p z * t⁻¹ ∈ W
      · obtain ⟨z, hz⟩ := h
        exact ⟨z, fun _ _ => hz⟩
      · exact ⟨1, fun x hx => (h ⟨x, hx⟩).elim⟩
    choose f hf using hrep
    refine ⟨(T ×ˢ S).image (fun z => (f z.1).val * z.2), ?_⟩
    intro x hx
    obtain ⟨s, hs, hxs⟩ := hS x hx
    let y : ↥L := ⟨x * s⁻¹, hxs⟩
    obtain ⟨t, ht, hyt⟩ := hT (p y) ⟨y, rfl⟩
    refine ⟨(f t).val * s, Finset.mem_image.mpr ⟨(t,s), Finset.mem_product.mpr ⟨ht, hs⟩, rfl⟩,
      y * (f t)⁻¹, ?_, ?_⟩
    · change p (y * (f t)⁻¹) ∈ W
      rw [map_mul, map_inv]
      simpa [mul_assoc] using W.mul_mem hyt (W.inv_mem (hf t y hyt))
    · change x * s⁻¹ * (f t).val⁻¹ = x * ((f t).val * s)⁻¹
      rw [mul_inv_rev, mul_assoc]
  have heq : conn p.range = D.map p := by
    apply le_antisymm (hconn hforward)
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨⟨x, rfl⟩, Subgroup.mem_iInf.mpr ?_⟩
    intro W
    have hm : x.val ∈ conn M := hx
    obtain ⟨y, hy, hyx⟩ := hconn (hback W.val W.property) hm
    have hxy : y = x := Subtype.ext hyx
    subst y
    exact hy
  refine ⟨heq, ?_⟩
  intro hd
  have comm {G : Type} [Group G] (V : Subgroup G) : der V = ⁅V,V⁆ := by
    rw [der, Subgroup.commutator_def]
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq, commutatorElement_def]
    simp only [eq_comm]
  have hD : D.map L.subtype = conn M := by
    exact Subgroup.map_comap_eq_self (by rw [L.range_subtype]; exact hCL)
  have hperfect : D = ⁅D,D⁆ := by
    apply Subgroup.map_injective L.subtype_injective
    rw [Subgroup.map_commutator, hD, ← comm]
    exact hd
  rw [heq, comm, ← Subgroup.map_commutator]
  exact congrArg (Subgroup.map p) hperfect

end Conn156

theorem Conjectures.LanglandsBridges.V22Part7DescentToAbsoluteSimpleFactors : (by
  classical
  exact
    (∀ (Γ I G : Type) [Group Γ] [Fintype I] [Group G]
      (a : Γ →* Equiv.Perm I) (r : Γ → I → MulAut G)
      (S : Set I) (K : I → Subgroup G) (N : Subgroup Γ),
      let fixed := {x : I → G | ∀ g i, x (a g i) = r g i (x i)}
      let atRep := {y : ↥S → G | ∀ i g, a g i.val = i.val → r g i.val (y i) = y i}
      let ev := fun (x : I → G) (i : ↥S) => x i.val
      (∀ g h i, r (g*h) i = r g (a h i) * r h i) →
      (∀ i, ∃! j : ↥S, ∃ g, a g j.val = i) →
      (∀ g i x, x ∈ K i ↔ r g i x ∈ K (a g i)) →
      (∀ g ∈ N, ∀ i, a g i = i ∧ r g i = 1) →
      Set.BijOn ev fixed atRep ∧ (∀ x y, ev (x*y) = ev x * ev y) ∧
      (∀ x ∈ fixed, (∀ i, x i ∈ K i) ↔ ∀ i, ev x i ∈ K i.val) ∧
      (∀ i, ∀ g ∈ N, a g i = i ∧ r g i = 1)) ∧
    ∀ (Γ I J E B k K : Type) [Group Γ] [TopologicalSpace Γ]
      [Group J] [Group E] [Group B] [Fintype I]
      [Field K] [Field k] [TopologicalSpace k] [IsTopologicalRing k]
      [Algebra K k] [Algebra.IsAlgebraic K k]
      (σ : Γ →* J) (a : Γ →* Equiv.Perm I) (o : I)
      (Γ₁ : Subgroup Γ) (M L : Subgroup J) (p : ↥L →* B)
      (ρ : ↥Γ₁ →* ↥L) (H : Subgroup B)
      (u : Γ → I → B) (Q : E →* (I → B))
      (ι : E →* J) (r : Γ →* MulAut E)
      (A : Subgroup J) (m n : ℕ)
      (X : J →* Matrix (Fin m) (Fin m) k)
      (Y : B →* Matrix (Fin n) (Fin n) k),
      let fi := fun {G : Type} [Group G] (V W : Subgroup G) =>
        ∃ S : Finset G, ∀ x ∈ V, ∃ s ∈ S, x*s⁻¹ ∈ W
      let conn := fun {G : Type} [Group G] (V : Subgroup G) =>
        V ⊓ ⨅ W : {W : Subgroup G // fi V W}, W.val
      let der := fun {G : Type} [Group G] (V : Subgroup G) =>
        Subgroup.closure {x | ∃ b ∈ V, ∃ c ∈ V, x = b*c*b⁻¹*c⁻¹}
      let C := conn M
      let t := p.comp ρ
      let Z := Subgroup.centralizer (Set.range σ)
      let Z₁ := {x : B | x ∈ H ∧ ∀ g, Commute x (t g)}
      (∀ g, g ∈ Γ₁ ↔ a g o = o) →
      (∀ i, ∃ g, a g o = i) →
      (∀ g h i, u (g*h) i = u g (a h i) * u h i) →
      (∀ g : ↥Γ₁, (ρ g).val = σ g.val ∧ t g = u g.val o) →
      L ≤ M → fi M L → fi M C →
      (∀ i j, Continuous fun g => X (σ g) i j) →
      (∃ F : Subalgebra K k, FiniteDimensional K ↥F ∧
        ∀ g i j, X (σ g) i j ∈ F) →
      (∀ i j, ∃ f : MvPolynomial (Fin m × Fin m) k, ∀ x : ↥L,
        Y (p x) i j = MvPolynomial.eval (fun d => X x.val d.1 d.2) f) →
      (∀ x ∈ M, ∀ g ∈ C, x*g*x⁻¹ ∈ C) →
      (∀ g x, ι (r g x) = σ g * ι x * (σ g)⁻¹) →
      (∀ g x i, Q (r g x) (a g i) = u g i * Q x i * (u g i)⁻¹) →
      (∀ g i, ∀ x ∈ H, u g i * x * (u g i)⁻¹ ∈ H) →
      (∀ h : I → B, (∀ i, h i ∈ H) → ∃ x, Q x = h) →
      Set.Finite (Q.ker : Set E) →
      Set.Finite {x : E | ι x ∈ A} → fi Z (conn Z) →
      (∃ S : Finset Γ, ∀ x : E, (∀ g ∈ S, r g x = x) → ∀ g, r g x = x) →
      (∀ i j, Continuous fun g => Y (t g) i j) ∧
      (∃ F : Subalgebra K k, FiniteDimensional K ↥F ∧
        ∀ g i j, Y (t g) i j ∈ F) ∧
      (∀ g : ↥Γ₁, σ g.val = 1 → t g = 1) ∧
      (conn p.range = (C.comap L.subtype).map p) ∧
      (C = der C → conn Z ≤ A →
        conn p.range = der (conn p.range) ∧ Z₁.Finite)) := by
  classical
  refine ⟨Orbit156.orbit, ?_⟩
  intro Γ I J E B k K _ _ _ _ _ _ _ _ _ _ _ _ σ a o Γ₁ M L p ρ H u Q ι r A m n X Y
    fi conn der C t Z Z₁ hfix htr hu hρ hle hfi hfc hcont hfin hpoly _hn hi hQ hh hsur hk ha hz hs
  obtain ⟨hc,hd⟩ := Poly156.transfer Γ J B k K σ Γ₁ L p ρ m n X Y
    (fun g => (hρ g).1) hcont hfin hpoly
  obtain ⟨he,hperfect⟩ := Conn156.bridge J B M L p hle hfi hfc
  refine ⟨hc, hd, ?_, he, ?_⟩
  · intro g hg
    have eq : ρ g = 1 := Subtype.ext ((hρ g).1.trans hg)
    exact (congrArg p eq).trans (map_one p)
  intro hder hza
  refine ⟨hperfect hder, ?_⟩
  have hsz : ∃ S : Finset J, ∀ x ∈ Z, ∃ s ∈ S, x*s⁻¹ ∈ A := by
    obtain ⟨S,hS⟩ := hz
    refine ⟨S, ?_⟩
    intro x hx
    obtain ⟨s,hs',hu'⟩ := hS x hx
    exact ⟨s,hs',hza hu'⟩
  have hf := Fix156.fixed Γ J E σ ι r A hi ha hsz
  have hb := Fix156.finiteFibres Γ E I B Q r hk hs hf
  apply (hb.image fun x => Q x o).subset
  rintro x ⟨hx,hcx⟩
  obtain ⟨f,hH,hfo,hfu⟩ := Orbit156.lift Γ I B a o Γ₁ t H u hfix htr hu
    (fun g => (hρ g).2) hh x hx hcx
  obtain ⟨y,hy⟩ := hsur f hH
  refine ⟨y, ?_, (congrFun hy o).trans hfo⟩
  intro g
  funext j
  obtain ⟨i,rfl⟩ := (a g).surjective j
  rw [hQ, hy, hfu]
