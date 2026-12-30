import Mathlib
import Conjectures.LanglandsBridges.AdelicUniformBadLevel
import Conjectures.LanglandsBridges.PrescribedJointEigenvector
import Conjectures.LanglandsBridges.GlobalFunctorialityAllGoodPlaces

section
namespace LiuDualBase
open Conjectures.LanglandsBridges
/-- Occurrence, smoothness and admissibility, with the same fields as the imported criterion. -/
def Occurs {G A : Type} [Group G] [TopologicalSpace G] [AddCommGroup A] [Module ℂ A]
    (ρ : Representation ℂ G A) {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ G V) : Prop :=
  (∃ B : Submodule ℂ A, (∀ a, ∀ x ∈ B, ρ a x ∈ B) ∧
    ∃ q : B →ₗ[ℂ] V, Function.Surjective q ∧
      ∀ a (x y : B), y.val = ρ a x.val → q y = π a (q x)) ∧
  (∀ x : V, IsLocallyConstant (fun a => π a x)) ∧
  ∀ L : Subgroup G, IsOpen (L : Set G) → IsCompact (L : Set G) →
    ∃ D : Submodule ℂ V, FiniteDimensional ℂ D ∧
      ∀ x, Iff (x ∈ D) (∀ a ∈ L, π a x = x)

def CyclicSimple {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ G V) : Prop :=
  ∀ x : V, x ≠ 0 → Submodule.span ℂ (Set.range (fun a => π a x)) = ⊤

section Places
variable {I : Type} (G : I → Type) [∀ i, Group (G i)] (K : ∀ i, Subgroup (G i))

abbrev Adeles := RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite

/-- No condition on the size of U. Outside U the subgroup is trivial. -/
def level (U : Set I) : Subgroup (Adeles G K) where
  carrier := {a | (∀ i ∈ U, a i ∈ K i) ∧ ∀ i ∉ U, a i = 1}
  one_mem' := ⟨fun i _ => (K i).one_mem, fun _ _ => rfl⟩
  mul_mem' := by
    intro a b ha hb
    exact ⟨fun i hi => (K i).mul_mem (ha.1 i hi) (hb.1 i hi),
      fun i hi => show a i * b i = 1 by rw [ha.2 i hi, hb.2 i hi, one_mul]⟩
  inv_mem' := by
    intro a ha
    exact ⟨fun i hi => (K i).inv_mem (ha.1 i hi),
      fun i hi => show (a i)⁻¹ = 1 by rw [ha.2 i hi, inv_one]⟩

def Reps {H : Type} [Group H] (L : Subgroup H) (a : H) (n : ℕ) (b : Fin n → H) : Prop :=
  (∀ z : H, z ∈ DoubleCoset.doubleCoset a L L ↔ ∃ j, (b j)⁻¹ * z ∈ L) ∧
  (∀ j k, (b j)⁻¹ * b k ∈ L → j = k)

variable [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
  [Fact (∀ i, IsOpen (K i : Set (G i)))]
  [DecidableEq I]

/-- Local spherical parameter expressed by its action on the entire local fixed space. -/
def Spherical {H X J : Type} [Group H] [CommGroup X] (L : Subgroup H)
    (a : J → H) (ev : J → (X →* ℂˣ) → ℂ) {P : Type} [AddCommGroup P] [Module ℂ P]
    (π : H → Module.End ℂ P) (t : X →* ℂˣ) : Prop :=
  ∀ y : P, (∀ k ∈ L, π k y = y) →
    ∀ (j : J) (d : ℕ) (p : Fin d → H), Reps L (a j) d p →
      ∑ i, π (p i) y = ev j t • y

omit [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)] [Fact (∀ i, IsOpen (K i : Set (G i)))] in
lemma fixedSingle (U : Set I) (v : U) (k : G v.val) (hk : k ∈ K v.val) :
    RestrictedProduct.mulSingle K v.val k ∈ level G K U := by
  constructor
  · intro i _
    by_cases h : i = v.val
    · subst i
      simpa using hk
    · simp [h]
  · intro i hi
    have h : i ≠ v.val := fun e => hi (e.symm ▸ v.property)
    simp [h]


end Places
end LiuDualBase

end

section


open MeasureTheory LiuDualBase

namespace LiuDualTransfer

section Average
variable {K V : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [T2Space K] [AddCommGroup V] [Module ℂ V]

/-- Average in the algebraic dual. The representation space needs no topology. -/
theorem invariant_extension (ρ : Representation ℂ K V)
    (hl : ∀ v, IsLocallyConstant fun k => ρ k v)
    (ℓ : V →ₗ[ℂ] ℂ) :
    ∃ av : V →ₗ[ℂ] ℂ, (∀ k z, av (ρ k z) = av z) ∧
      ∀ z, (∀ k, ρ k z = z) → av z = ℓ z := by
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  let μ : Measure K := Measure.haar
  let f (z : V) (k : K) := ℓ (ρ k⁻¹ z)
  have hi (z : V) : Integrable (f z) μ := by
    have hc : Continuous (f z) := (((hl z).comp_continuous continuous_inv).comp ℓ).continuous
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let L : V →ₗ[ℂ] ℂ := {
    toFun := fun z => ∫ k, f z k ∂μ
    map_add' := fun a b => by
      have h : f (a+b) = fun k => f a k + f b k := by ext k; simp [f]
      rw [h, integral_add (hi a) (hi b)]
    map_smul' := fun a z => by
      have h : f (a • z) = fun k => a • f z k := by ext k; simp [f]
      rw [h, integral_smul]; rfl }
  have hpos : 0 < μ.real Set.univ := measureReal_univ_pos
  refine ⟨(μ.real Set.univ)⁻¹ • L, ?_, ?_⟩
  · intro k z
    simp only [LinearMap.smul_apply]
    congr 1
    change (∫ u, f (ρ k z) u ∂μ) = ∫ u, f z u ∂μ
    have h : f (ρ k z) = fun u => f z (k⁻¹ * u) := by
      funext u
      simp only [f, mul_inv_rev, inv_inv, map_mul, mul_apply_eq_comp]
    rw [h, integral_mul_left_eq_self]
  · intro z hz
    have h : f z = fun _ => ℓ z := by funext k; simp [f, hz]
    change (μ.real Set.univ)⁻¹ • (∫ u, f z u ∂μ) = ℓ z
    rw [h, integral_const, inv_smul_smul₀ hpos.ne']

end Average

section Local
variable {G H V : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]
  (ι : H →* G) (π : Representation ℂ G V) (L : Subgroup H)

lemma rep_mul (g h : G) (x : V) : π (g*h) x = π g (π h x) := by
  rw [map_mul]; rfl

/-- A cyclic vector satisfying the double coset eigenvalue equations detects
the restriction of a compact-invariant linear functional to the whole module. -/
theorem detect (x : V) (fix : ∀ k ∈ L, π (ι k) x = x)
    (cyc : Submodule.span ℂ (Set.range fun g => π g x) = ⊤)
    (split : ∀ g, ∃ (h : H) (c : G), g = ι h * c ∧ ∀ k, Commute c (ι k))
    (eig : ∀ h : H, ∃ (n : ℕ) (p : Fin n → H) (a : ℂ), Reps L h n p ∧
      ∑ i, π (ι (p i)) x = a • x)
    (ℓ : V →ₗ[ℂ] ℂ) (inv : ∀ k ∈ L, ∀ z, ℓ (π (ι k) z) = ℓ z)
    (hz : ∀ c : G, (∀ k, Commute c (ι k)) → ℓ (π c x) = 0) :
    ℓ = 0 := by
  have top : ⊤ ≤ LinearMap.ker ℓ := by
    rw [← cyc, Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    obtain ⟨h,c,rfl,hc⟩ := split g
    obtain ⟨n,p,a,hp,he⟩ := eig h
    have hD : h ∈ DoubleCoset.doubleCoset h L L := by
      exact DoubleCoset.mem_doubleCoset.mpr ⟨1,L.one_mem,1,L.one_mem,by simp⟩
    obtain ⟨j,_⟩ := (hp.1 h).mp hD
    have hne : (n : ℂ) ≠ 0 := by exact_mod_cast ((Nat.zero_le j.val).trans_lt j.isLt).ne'
    have same (i : Fin n) : ℓ (π c (π (ι (p i)) x)) = ℓ (π (ι h * c) x) := by
      have hmem := (hp.1 (p i)).mpr ⟨i, by simp⟩
      obtain ⟨u,hu,v,hv,e⟩ := DoubleCoset.mem_doubleCoset.mp hmem
      rw [e, map_mul ι, map_mul ι,
        rep_mul, rep_mul, fix v hv, ← rep_mul, (hc _).eq, rep_mul,
        inv u hu, ← rep_mul, (hc _).eq]
    apply LinearMap.mem_ker.mpr
    apply (mul_eq_zero.mp ?_).resolve_left hne
    calc
      (n : ℂ) * ℓ (π (ι h * c) x) = ∑ _i : Fin n, ℓ (π (ι h * c) x) := by simp
      _ = ℓ (π c (∑ i, π (ι (p i)) x)) := by simp only [map_sum, same]
      _ = 0 := by rw [he, map_smul, map_smul, hz c hc, smul_zero]
  exact LinearMap.ker_eq_top.mp (top_unique top)

/-- Propagation from one cyclic eigenvector to all local fixed vectors for the
same double cosets. No local classification of representations is used. -/
theorem propagate [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    (hc : IsCompact (L : Set H)) (smooth : ∀ z, IsLocallyConstant fun k : L => π (ι k) z)
    (x : V) (fix : ∀ k ∈ L, π (ι k) x = x)
    (cyc : Submodule.span ℂ (Set.range fun g => π g x) = ⊤)
    (split : ∀ g, ∃ (h : H) (c : G), g = ι h * c ∧ ∀ k, Commute c (ι k))
    (eig : ∀ h : H, ∃ (n : ℕ) (p : Fin n → H) (a : ℂ), Reps L h n p ∧
      ∑ i, π (ι (p i)) x = a • x)
    (n : ℕ) (p : Fin n → H) (a : ℂ)
    (hx : ∑ i, π (ι (p i)) x = a • x)
    (y : V) (hy : ∀ k ∈ L, π (ι k) y = y) :
    ∑ i, π (ι (p i)) y = a • y := by
  let : CompactSpace L := isCompact_iff_compactSpace.mp hc
  let ρ : Representation ℂ L V := MonoidHom.comp π (ι.comp L.subtype)
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro φ
  let D : V →ₗ[ℂ] ℂ := {
    toFun := fun z => φ ((∑ i, π (ι (p i)) z) - a • z)
    map_add' := fun u v => by simp [Finset.sum_add_distrib, add_sub_add_comm]
    map_smul' := fun b z => by
      simp only [map_smul, ← Finset.smul_sum, RingHom.id_apply]
      rw [smul_comm a b, ← smul_sub, map_smul] }
  obtain ⟨av, hinv, hkeep⟩ := invariant_extension ρ smooth D
  have hz (c : G) (hcomm : ∀ k, Commute c (ι k)) : av (π c x) = 0 := by
    have e (h : H) : π (ι h) (π c x) = π c (π (ι h) x) := by
      rw [← rep_mul, ← rep_mul, (hcomm h).eq]
    rw [hkeep _ (fun k => (e k).trans (by rw [fix k k.property]))]
    change φ ((∑ i, π (ι (p i)) (π c x)) - a • π c x) = 0
    simp only [e, ← map_sum, hx, map_smul, sub_self, map_zero]
  have hav : av = 0 := detect ι π L x fix cyc split eig av
    (fun k hk => hinv ⟨k,hk⟩) hz
  change D y = 0
  rw [← hkeep y (fun k => hy k k.property), hav, LinearMap.zero_apply]

end Local
end LiuDualTransfer



end

section

open LiuDualBase Conjectures.LanglandsBridges

namespace LiuDualTransfer

/-- Change representatives or even the indexing of a double coset. -/
lemma sum_unique {H V : Type} [Group H] [AddCommMonoid V]
    (L : Subgroup H) (f : H → V) (hf : ∀ g k, k ∈ L → f (g * k) = f g)
    {h : H} {n m : ℕ} {p : Fin n → H} {q : Fin m → H}
    (hp : Reps L h n p) (hq : Reps L h m q) :
    ∑ i, f (p i) = ∑ j, f (q j) := by
  classical
  have rel (i : Fin n) : ∃ j, (q j)⁻¹ * p i ∈ L :=
    (hq.1 (p i)).mp ((hp.1 (p i)).mpr ⟨i, by simp⟩)
  choose σ hσ using rel
  have rel' (j : Fin m) : ∃ i, (p i)⁻¹ * q j ∈ L :=
    (hp.1 (q j)).mp ((hq.1 (q j)).mpr ⟨j, by simp⟩)
  choose τ hτ using rel'
  refine Finset.sum_nbij' σ τ (by simp) (by simp) ?_ ?_ ?_
  · intro i _
    apply hp.2
    simpa [mul_assoc] using L.mul_mem (hτ (σ i)) (hσ i)
  · intro j _
    apply hq.2
    simpa [mul_assoc] using L.mul_mem (hσ (τ j)) (hτ j)
  · intro i _
    simpa using hf (q (σ i)) _ (hσ i)

section Adelic
variable {I : Type} (G : I → Type) [∀ i, Group (G i)] (K : ∀ i, Subgroup (G i))
  [DecidableEq I]

lemma splitAt (v : I) (g : Adeles G K) :
    ∃ (h : G v) (c : Adeles G K), g = RestrictedProduct.mulSingle K v h * c ∧
      ∀ k, Commute c (RestrictedProduct.mulSingle K v k) := by
  let c := (RestrictedProduct.mulSingle K v (g v))⁻¹ * g
  refine ⟨g v, c, by simp [c], ?_⟩
  intro k
  show c * _ = _ * c
  ext i
  by_cases hi : i = v
  · subst i; simp [c]
  · simp [hi]

variable [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]

omit [∀ i, IsTopologicalGroup (G i)] in
lemma continuousOnLevel (v : I) :
    Continuous (fun k : K v => RestrictedProduct.mulSingle K v k.val) := by
  let f : K v → RestrictedProduct G (fun i => (K i : Set (G i))) ⊤ :=
    fun k => ⟨RestrictedProduct.mulSingle K v k.val, fun i => by
      by_cases hi : i = v
      · subst i; simp
      · simp [hi]⟩
  have cf : Continuous f := by
    apply RestrictedProduct.continuous_rng_of_top.mpr
    apply continuous_pi
    intro i
    change Continuous fun k : K v => RestrictedProduct.mulSingle K v k.val i
    by_cases hi : i = v
    · subst i; simpa using (continuous_subtype_val : Continuous (fun x : K v => x.val))
    · simp [hi, continuous_const]
  exact (RestrictedProduct.continuous_inclusion (𝓕 := Filter.cofinite) le_top).comp cf

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- On the restricted product, a cyclic eigenvector for a set of double
cosets covering the entire local group gives the spherical action on
the full local fixed space. -/
theorem localAction (v : I) [T2Space (G v)] (hc : IsCompact (K v : Set (G v)))
    (π : Representation ℂ (Adeles G K) V)
    (hs : ∀ z : V, IsLocallyConstant fun g => π g z)
    (x : V) (fix : ∀ k ∈ K v, π (RestrictedProduct.mulSingle K v k) x = x)
    (cyc : Submodule.span ℂ (Set.range fun g => π g x) = ⊤)
    (J X : Type) [CommGroup X] (a : J → G v)
    (cover : ∀ h, ∃ j, h ∈ DoubleCoset.doubleCoset (a j) (K v) (K v))
    (n : J → ℕ) (b : ∀ j, Fin (n j) → G v)
    (hb : ∀ j, Reps (K v) (a j) (n j) (b j))
    (ev : J → (X →* ℂˣ) → ℂ) (t : X →* ℂˣ)
    (he : ∀ j, ∑ i, π (RestrictedProduct.mulSingle K v (b j i)) x = ev j t • x) :
    Spherical (K v) a ev (fun h => π (RestrictedProduct.mulSingle K v h)) t := by
  let ι := RestrictedProduct.mulSingleMonoidHom K v
  have allH (h : G v) : ∃ (d : ℕ) (p : Fin d → G v) (c : ℂ), Reps (K v) h d p ∧
        ∑ i, π (ι (p i)) x = c • x := by
    obtain ⟨j,hj⟩ := cover h
    refine ⟨n j,b j,ev j t,?_,he j⟩
    have same : DoubleCoset.doubleCoset h (K v) (K v) =
        DoubleCoset.doubleCoset (a j) (K v) (K v) := by
      obtain ⟨u,hu,w,hw,rfl⟩ := DoubleCoset.mem_doubleCoset.mp hj
      ext z
      rw [DoubleCoset.mem_doubleCoset, DoubleCoset.mem_doubleCoset]
      constructor
      · rintro ⟨r,hr,s,hss,rfl⟩
        exact ⟨r*u, (K v).mul_mem hr hu, w*s, (K v).mul_mem hw hss, by group⟩
      · rintro ⟨r,hr,s,hss,rfl⟩
        exact ⟨r*u⁻¹, (K v).mul_mem hr ((K v).inv_mem hu),
          w⁻¹*s, (K v).mul_mem ((K v).inv_mem hw) hss, by group⟩
    exact ⟨fun z => same ▸ (hb j).1 z, (hb j).2⟩
  intro y hy j d p hp
  have lem := propagate ι π (K v) hc
    (fun z => (hs z).comp_continuous (continuousOnLevel G K v)) x fix cyc (splitAt G K v)
    allH (n j) (b j) (ev j t) (he j) y hy
  refine Eq.trans (sum_unique (K v) (fun g => π (ι g) y) ?_ hp (hb j)) lem
  intro g k hk
  have hk' : π (ι k) y = y := hy k hk
  rw [map_mul ι, rep_mul, hk']
end Adelic
end LiuDualTransfer




end

section





namespace LiuDualBase

open Conjectures.LanglandsBridges

variable {I : Type} (G : I → Type) [∀ i, Group (G i)] (K : ∀ i, Subgroup (G i))
  [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
  [Fact (∀ i, IsOpen (K i : Set (G i)))]
  [DecidableEq I]

omit [∀ i, IsTopologicalGroup (G i)] [Fact (∀ i, IsOpen (K i : Set (G i)))] in
/-- In a smooth representation, invariance under each coordinate implies invariance
under the entire good-place product, including when infinitely many coordinates occur. -/
lemma fixedProduct (U : Set I) {V : Type} [AddCommGroup V] [Module ℂ V]
    (τ : Representation ℂ (Adeles G K) V) (x : V)
    (hsm : IsLocallyConstant (fun a => τ a x))
    (hx : ∀ i ∈ U, ∀ k ∈ K i, τ (RestrictedProduct.mulSingle K i k) x = x) :
    ∀ g ∈ level G K U, τ g x = x := by
  intro g hg
  let lift : (∀ i, K i) → Adeles G K :=
    RestrictedProduct.structureMap G (fun i => (K i : Set (G i))) Filter.cofinite
  have hcont : Continuous lift := RestrictedProduct.isEmbedding_structureMap.continuous
  have hin (i : I) : g i ∈ K i := by
    by_cases hi : i ∈ U
    · exact hg.1 i hi
    · rw [hg.2 i hi]; exact (K i).one_mem
  let b : ∀ i, K i := fun i => ⟨g i, hin i⟩
  have hnear : ∀ᶠ z in nhds b, τ (lift z) x = τ g x :=
    (hcont.continuousAt (x := b)).eventually (hsm.eventually_eq (lift b))
  rw [nhds_pi] at hnear
  obtain ⟨S, t, ht, hs⟩ := Filter.mem_pi'.mp hnear
  let cut (T : Finset I) : ∀ i, K i := fun i => if i ∈ T then b i else 1
  have hfix (T : Finset I) : τ (lift (cut T)) x = x := by
    induction T using Finset.induction_on with
    | empty =>
      have h : lift (cut ∅) = 1 := by
        ext i
        change ((cut ∅ i).val : G i) = 1
        simp [cut]
      simp [h]
    | @insert i T hi ih =>
      have h : lift (cut (insert i T)) =
          RestrictedProduct.mulSingle K i (g i) * lift (cut T) := by
        ext j
        change (cut (insert i T) j).val =
          RestrictedProduct.mulSingle K i (g i) j * (cut T j).val
        by_cases he : j = i
        · subst j; simp [cut, hi, b]
        · simp [cut, he]
      rw [h, map_mul, mul_apply_eq_comp, ih]
      by_cases hu : i ∈ U
      · exact hx i hu (g i) (hin i)
      · rw [hg.2 i hu]; simp
  have hmem : cut S ∈ Set.pi (↑S) t := by
    intro i hi
    rw [show cut S i = b i by exact ite_eq_left hi]
    exact mem_of_mem_nhds (ht i)
  exact (show τ (lift (cut S)) x = τ g x from hs hmem).symm.trans (hfix S)

/-- A cofinite set of good places and one common bad level produce the
finite-dimensional subspace needed for the passage from finite tests to all tests. -/
theorem existsFixedSpace [∀ i, T2Space (G i)]
    (U : Set I) {A : Type} [AddCommGroup A] [Module ℂ A]
    (ρ : Representation ℂ (Adeles G K) A)
    {V : Type} [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ (Adeles G K) V)
    (hτ : Occurs ρ τ) (hK : ∀ i, IsCompact (K i : Set (G i))) (hU : (Uᶜ).Finite)
    (L : ∀ i, Subgroup (G i)) (hgood : ∀ i ∈ U, L i = K i)
    (hbad : ∀ i ∉ U, IsOpen (L i : Set (G i)) ∧ IsCompact (L i : Set (G i))) :
    ∃ E : Submodule ℂ V, FiniteDimensional ℂ E ∧
      (∀ x, x ∈ E ↔ ∀ i, ∀ k ∈ L i, τ (RestrictedProduct.mulSingle K i k) x = x) ∧
      ∀ x ∈ E, ∀ g ∈ level G K U, τ g x = x := by
  have hop : ∀ i, IsOpen (K i : Set (G i)) := Fact.out
  obtain ⟨_, _, _, _, E, hE, he⟩ := AdelicUniformBadLevel I G K U V τ
    (fun i => ⟨hop i, hK i⟩) hU hτ.2.1 hτ.2.2 L hgood hbad
  rw [Subsingleton.elim (α := DecidableEq I)
    (fun a b => Classical.propDecidable (a = b)) (inferInstance : DecidableEq I)] at he
  refine ⟨E, hE, he, ?_⟩
  intro x hx
  apply fixedProduct G K U τ x (hτ.2.1 x)
  intro i hi k hk
  exact (he x).mp hx i k (by rwa [hgood i hi])

end LiuDualBase




end

section



open LiuDualBase Conjectures.LanglandsBridges

namespace LiuDualTransfer
section
variable {I : Type} (G : I → Type) [∀ i, Group (G i)] (K : ∀ i, Subgroup (G i))
  [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
  [Fact (∀ i, IsOpen (K i : Set (G i)))]
  [DecidableEq I]
  (U : Set I) {A : Type} [AddCommGroup A] [Module ℂ A]
  (ρ : Representation ℂ (Adeles G K) A)
  (J X : U → Type) [∀ v, CommGroup (X v)]
  (a : ∀ v, J v → G v.val)
  (ev : ∀ v, J v → (X v →* ℂˣ) → ℂ)
  (t : ∀ v, X v →* ℂˣ)

/-- One irreducible subquotient, one full-level vector, every good place,
every local fixed vector and every choice of coset representatives. -/
def Realizes : Prop :=
  ∃ (P : Type) (_ : AddCommGroup P) (_ : Module ℂ P)
    (π : Representation ℂ (Adeles G K) P), Occurs ρ π ∧ CyclicSimple π ∧
    (∃ x : P, x ≠ 0 ∧ ∀ g ∈ level G K U, π g x = x) ∧
    ∀ v : U, Spherical (K v.val) (a v) (ev v)
      (fun h => π (RestrictedProduct.mulSingle K v.val h)) (t v)

variable (n : ∀ v, J v → ℕ) (b : ∀ v j, Fin (n v j) → G v.val)

/-- The level and subquotient are chosen before the finite set of tests.
The vectors need only be invariant one coordinate at a time. -/
def SolvableAtOneLevel : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
    (τ : Representation ℂ (Adeles G K) V), Occurs ρ τ ∧
    ∃ L : ∀ i, Subgroup (G i), (∀ i ∈ U, L i = K i) ∧
      (∀ i ∉ U, IsOpen (L i : Set (G i)) ∧ IsCompact (L i : Set (G i))) ∧
      ∀ F : Finset (Σ v : U, J v), ∃ x : V, x ≠ 0 ∧
        (∀ i, ∀ k ∈ L i, τ (RestrictedProduct.mulSingle K i k) x = x) ∧
        ∀ z ∈ F, ∑ i, τ (RestrictedProduct.mulSingle K z.1.val (b z.1 z.2 i)) x =
          ev z.1 z.2 (t z.1) • x

theorem realize [∀ i, T2Space (G i)] (hK : ∀ i, IsCompact (K i : Set (G i)))
    (hU : (Uᶜ).Finite)
    (cover : ∀ (v : U) h, ∃ j, h ∈ DoubleCoset.doubleCoset (a v j) (K v.val) (K v.val))
    (hb : ∀ v j, Reps (K v.val) (a v j) (n v j) (b v j))
    (h : SolvableAtOneLevel G K U ρ J X ev t n b) :
    Realizes G K U ρ J X a ev t := by
  classical
  obtain ⟨V,iV,mV,τ,hτ,L,hgood,hbad,hF⟩ := h
  obtain ⟨E,hE,hmem,hprod⟩ := existsFixedSpace G K U ρ τ hτ hK hU L hgood hbad
  let g (v : U) (j : J v) (i : Fin (n v j)) := RestrictedProduct.mulSingle K v.val (b v j i)
  let T (v : U) := X v →* ℂˣ
  have hf := GlobalFunctorialityAllGoodPlaces (Adeles G K) A U ρ (level G K U)
    J n g (fun _ _ _ => 1) T T t (fun _ => id) ev
  obtain ⟨P,iP,mP,π,hπ,hirr,x,hx,hfix,hxev⟩ := hf.mpr
    ⟨V,iV,mV,τ,hτ,E,hE,by
      intro F
      obtain ⟨y,hy,hyfix,hyF⟩ := hF F
      have hyE := (hmem y).mpr hyfix
      exact ⟨y,hyE,hy,hprod y hyE,fun z hz => by simpa only [one_smul, g, id_eq] using hyF z hz⟩⟩
  refine ⟨P,iP,mP,π,hπ,hirr,⟨x,hx,hfix⟩,?_⟩
  intro v
  exact localAction G K v.val (hK v.val) π hπ.2.1 x
    (fun k hk => hfix _ (fixedSingle G K U v k hk)) (hirr x hx)
    (J v) (X v) (a v) (cover v) (n v) (b v) (hb v) (ev v) (t v)
    (fun j => by simpa only [one_smul, g, id_eq] using hxev v j)

/-- The reverse implication chooses the coordinate stabilizers inside the
initial compact open subgroups. This also handles the everywhere good case. -/
theorem solve (hK : ∀ i, IsCompact (K i : Set (G i)))
    (hb : ∀ v j, Reps (K v.val) (a v j) (n v j) (b v j))
    (h : Realizes G K U ρ J X a ev t) :
    SolvableAtOneLevel G K U ρ J X ev t n b := by
  obtain ⟨P,iP,mP,π,hπ,_,⟨x,hx,hfix⟩,hs⟩ := h
  let L (i : I) : Subgroup (G i) := {
    carrier := {k | k ∈ K i ∧ π (RestrictedProduct.mulSingle K i k) x = x}
    one_mem' := ⟨(K i).one_mem,by simp⟩
    mul_mem' := fun {k l} hk hl => ⟨(K i).mul_mem hk.1 hl.1, by
      rw [RestrictedProduct.mulSingle_mul, rep_mul, hl.2, hk.2]⟩
    inv_mem' := fun {k} hk => ⟨(K i).inv_mem hk.1, by
      rw [RestrictedProduct.mulSingle_inv]
      exact (congrArg (π (RestrictedProduct.mulSingle K i k)⁻¹) hk.2).symm.trans
        (by rw [← rep_mul, inv_mul_cancel, map_one]; rfl)⟩ }
  have hgood (i) (hi : i ∈ U) : L i = K i := by
    ext k
    exact ⟨fun h => h.1, fun hk => ⟨hk,hfix _ (fixedSingle G K U ⟨i,hi⟩ k hk)⟩⟩
  have hop : ∀ i, IsOpen (K i : Set (G i)) := Fact.out
  have ho (i) : IsOpen (L i : Set (G i)) := by
    have hcont := (hπ.2.1 x).comp_continuous (continuousOnLevel G K i)
    have ho' := (hop i).isOpenMap_subtype_val _ (hcont.isOpen_fiber x)
    have eq : (L i : Set (G i)) =
        Subtype.val '' {k : K i | π (RestrictedProduct.mulSingle K i k.val) x = x} := by
      ext k
      constructor
      · intro hk; exact ⟨⟨k,hk.1⟩,hk.2,rfl⟩
      · rintro ⟨z,hz,rfl⟩; exact ⟨z.property,hz⟩
    rw [eq]
    exact ho'
  refine ⟨P,iP,mP,π,hπ,L,hgood,fun i _ => ⟨ho i,?_⟩,fun _ => ⟨x,hx,fun _ _ hk => hk.2,?_⟩⟩
  · exact (hK i).of_isClosed_subset ((L i).isClosed_of_isOpen (ho i)) (fun _ hk => hk.1)
  · rintro ⟨v,j⟩ _
    exact hs v x (fun k hk => hfix _ (fixedSingle G K U v k hk)) j _ _ (hb v j)

theorem realizes_iff [∀ i, T2Space (G i)] (hK : ∀ i, IsCompact (K i : Set (G i)))
    (hU : (Uᶜ).Finite)
    (cover : ∀ (v : U) h, ∃ j, h ∈ DoubleCoset.doubleCoset (a v j) (K v.val) (K v.val))
    (hb : ∀ v j, Reps (K v.val) (a v j) (n v j) (b v j)) :
    Realizes G K U ρ J X a ev t ↔ SolvableAtOneLevel G K U ρ J X ev t n b :=
  ⟨solve G K U ρ J X a ev t n b hK hb, realize G K U ρ J X a ev t n b hK hU cover hb⟩

end
end LiuDualTransfer



end

section



open Conjectures.LanglandsBridges LiuDualTransfer

namespace LiuDualBase

/-- Left multiplication by a subgroup element permutes the represented cosets. -/
lemma reps_left {H : Type} [Group H] (K : Subgroup H) (h k : H) (hk : k ∈ K)
    {n : ℕ} {p : Fin n → H} (hp : Reps K h n p) :
    Reps K h n (fun i => k * p i) := by
  have shift (u : H) (hu : u ∈ K) (z : H)
      (hz : z ∈ DoubleCoset.doubleCoset h K K) :
      u*z ∈ DoubleCoset.doubleCoset h K K := by
    obtain ⟨a, ha, b, hb, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hz
    exact DoubleCoset.mem_doubleCoset.mpr ⟨u*a, K.mul_mem hu ha, b, hb, by group⟩
  constructor
  · intro z
    constructor
    · intro hz
      obtain ⟨i, hi⟩ := (hp.1 _).mp (shift k⁻¹ (K.inv_mem hk) z hz)
      exact ⟨i, by simpa [mul_assoc] using hi⟩
    · rintro ⟨i, hi⟩
      have hs := (hp.1 (k⁻¹*z)).mpr ⟨i, by simpa [mul_assoc] using hi⟩
      simpa using shift k hk _ hs
  · intro i j hij
    exact hp.2 _ _ (by simpa [mul_assoc] using hij)

section
variable {I : Type} (G : I → Type) [∀ i, Group (G i)] (K : ∀ i, Subgroup (G i))
  [DecidableEq I] {V : Type} [AddCommGroup V] [Module ℂ V]
  (τ : Representation ℂ (Adeles G K) V)

/-- Coordinates with distinct indices commute without a commutativity assumption on the groups. -/
lemma coor_comm {i j : I} (h : i ≠ j) (a : G i) (b : G j) (x : V) :
    τ (RestrictedProduct.mulSingle K i a) (τ (RestrictedProduct.mulSingle K j b) x) =
    τ (RestrictedProduct.mulSingle K j b) (τ (RestrictedProduct.mulSingle K i a) x) := by
  have hmul : RestrictedProduct.mulSingle K i a * RestrictedProduct.mulSingle K j b =
      RestrictedProduct.mulSingle K j b * RestrictedProduct.mulSingle K i a := by
    ext k
    by_cases hk : k = i
    · subst k; simp [h]
    · simp [hk]
  simpa only [map_mul, mul_apply_eq_comp] using congrArg (fun g => τ g x) hmul

/-- The unweighted Hecke operator indexed by a complete set of right cosets. -/
noncomputable def heckeSum (v : I) {n : ℕ} (p : Fin n → G v) : Module.End ℂ V :=
  ∑ j, τ (RestrictedProduct.mulSingle K v (p j))

def LevelFixed (L : ∀ i, Subgroup (G i)) (x : V) : Prop :=
  ∀ i, ∀ k ∈ L i, τ (RestrictedProduct.mulSingle K i k) x = x

lemma heckeSum_apply (v : I) {n : ℕ} (p : Fin n → G v) (x : V) :
    heckeSum G K τ v p x = ∑ j, τ (RestrictedProduct.mulSingle K v (p j)) x := by
  simp [heckeSum, LinearMap.sum_apply]

lemma heckeSum_comm {v w : I} (h : v ≠ w) {m n : ℕ} (p : Fin m → G v) (q : Fin n → G w) :
    Function.Commute (heckeSum G K τ v p) (heckeSum G K τ w q) := by
  intro x
  simp only [heckeSum_apply, map_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    coor_comm G K τ h (p i) (q j) x

lemma heckeSum_fixed (v : I) (h : G v) {n : ℕ} (p : Fin n → G v)
    (hp : Reps (K v) h n p) (L : ∀ i, Subgroup (G i)) (hv : L v = K v)
    (x : V) (hx : LevelFixed G K τ L x) :
    LevelFixed G K τ L (heckeSum G K τ v p x) := by
  intro i k hk
  rw [heckeSum_apply, map_sum]
  by_cases hi : i = v
  · subst i
    rw [hv] at hk
    let ι := RestrictedProduct.mulSingleMonoidHom K v
    have aux (z k' : G v) (hk' : k' ∈ K v) : τ (ι (z * k')) x = τ (ι z) x := by
      have eq : τ (ι k') x = x := hx v k' (by rwa [hv])
      rw [map_mul ι, map_mul, mul_apply_eq_comp, eq]
    calc
      _ = ∑ j, τ (ι (k * p j)) x := by
        exact Finset.sum_congr rfl fun j _ => by
          rw [map_mul ι, map_mul, mul_apply_eq_comp]; rfl
      _ = _ := sum_unique (K v) (fun z => τ (ι z) x) aux (reps_left (K v) h k hk hp) hp
  · exact Finset.sum_congr rfl fun j _ => by
      rw [coor_comm G K τ hi, hx i k hk]

end


variable {I : Type} (G : I → Type) [∀ i, Group (G i)] (K : ∀ i, Subgroup (G i))
  [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)]
  [Fact (∀ i, IsOpen (K i : Set (G i)))] [DecidableEq I]

/-- A nonzero joint eigenfunctional on a single level supplies a joint
eigenvector for all spherical operators. Only commutation at the same
place, on that level, is a hypothesis. -/
theorem eigenvectorAtLevel
    (U : Set I) {A : Type} [AddCommGroup A] [Module ℂ A]
    (ρ : Representation ℂ (Adeles G K) A)
    {V : Type} [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ (Adeles G K) V)
    (hτ : Occurs ρ τ) (hK : ∀ i, IsCompact (K i : Set (G i))) (hU : (Uᶜ).Finite)
    (L : ∀ i, Subgroup (G i)) (hgood : ∀ i ∈ U, L i = K i)
    (hbad : ∀ i ∉ U, IsOpen (L i : Set (G i)) ∧ IsCompact (L i : Set (G i)))
    (J : U → Type) (a : ∀ v, J v → G v.val) (n : ∀ v, J v → ℕ)
    (b : ∀ v j, Fin (n v j) → G v.val)
    (hb : ∀ v j, Reps (K v.val) (a v j) (n v j) (b v j))
    (hcomm : ∀ v j k x, LevelFixed G K τ L x →
      heckeSum G K τ v.val (b v j) (heckeSum G K τ v.val (b v k) x) =
      heckeSum G K τ v.val (b v k) (heckeSum G K τ v.val (b v j) x))
    (c : ∀ v, J v → ℂ) (φ : V →ₗ[ℂ] ℂ)
    (hφ : ∃ x, LevelFixed G K τ L x ∧ φ x ≠ 0)
    (heigen : ∀ v j x, LevelFixed G K τ L x →
      φ (heckeSum G K τ v.val (b v j) x) = c v j * φ x) :
    ∃ x : V, x ≠ 0 ∧ LevelFixed G K τ L x ∧ (∀ g ∈ level G K U, τ g x = x) ∧
      ∀ v j, ∑ i, τ (RestrictedProduct.mulSingle K v.val (b v j i)) x = c v j • x := by
  obtain ⟨E, hE, he, hk⟩ := existsFixedSpace G K U ρ τ hτ hK hU L hgood hbad
  let T : (Σ v, J v) → Module.End ℂ E := fun t =>
    (heckeSum G K τ t.1.val (b t.1 t.2)).restrict
      (fun x hx => (he _).mpr (heckeSum_fixed G K τ t.1.val _ _ (hb t.1 t.2)
        L (hgood _ t.1.property) x ((he x).mp hx)))
  have hT : ∀ i j, Function.Commute (T i) (T j) := by
    rintro ⟨v,j⟩ ⟨w,k⟩ x
    apply Subtype.ext
    by_cases hv : v = w
    · subst w
      exact hcomm v j k x.val ((he x.val).mp x.property)
    · exact heckeSum_comm G K τ (fun h => hv (Subtype.ext h)) (b v j) (b w k) x.val
  have hne : φ.comp E.subtype ≠ 0 := by
    obtain ⟨x,hx,h⟩ := hφ
    intro heq
    exact h (DFunLike.congr_fun heq ⟨x, (he x).mpr hx⟩)
  obtain ⟨x,hx,hxT⟩ := (PrescribedJointEigenvector ℂ E (Σ v, J v) T
    (fun t => c t.1 t.2) (φ.comp E.subtype) hT hne
    (fun t y => heigen t.1 t.2 y.val ((he y.val).mp y.property))).1
  refine ⟨x.val, fun h => hx (Subtype.ext h), (he _).mp x.property, hk _ x.property, ?_⟩
  intro v j
  rw [← heckeSum_apply G K τ]
  exact congrArg Subtype.val (hxT ⟨v,j⟩)

end LiuDualBase




end

section


open LiuDualTransfer

namespace LiuDualBase

variable {I : Type} (G : I → Type) [∀ i, Group (G i)] (K : ∀ i, Subgroup (G i))
  [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)]
  [Fact (∀ i, IsOpen (K i : Set (G i)))] [DecidableEq I]

omit [∀ i, T2Space (G i)] in
/-- A single vector fixed at the good places supplies suitable bad levels.
The levels may depend on that vector but not on any test operator. -/
theorem vectorLevel (U : Set I)
    {V : Type} [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ (Adeles G K) V)
    (hK : ∀ i, IsCompact (K i : Set (G i)))
    (x : V) (hx : IsLocallyConstant (fun g => τ g x))
    (hfix : ∀ i ∈ U, ∀ k ∈ K i, τ (RestrictedProduct.mulSingle K i k) x = x) :
    ∃ L : ∀ i, Subgroup (G i), (∀ i ∈ U, L i = K i) ∧
      (∀ i, IsOpen (L i : Set (G i)) ∧ IsCompact (L i : Set (G i))) ∧
      LevelFixed G K τ L x := by
  let f (i : I) := RestrictedProduct.mulSingleMonoidHom K i
  let L : ∀ i, Subgroup (G i) := fun i =>
    { carrier := {g | g ∈ K i ∧ τ (f i g) x = x}
      one_mem' := ⟨(K i).one_mem, by simp⟩
      mul_mem' := by
        intro g h hg hh
        refine ⟨(K i).mul_mem hg.1 hh.1, ?_⟩
        rw [map_mul, map_mul, mul_apply_eq_comp, hh.2, hg.2]
      inv_mem' := by
        intro g hg
        refine ⟨(K i).inv_mem hg.1, ?_⟩
        have h := congrArg (τ (f i g⁻¹)) hg.2
        rw [← mul_apply_eq_comp, ← map_mul, ← map_mul, inv_mul_cancel] at h
        simpa using h.symm }
  refine ⟨L, ?_, ?_, fun _ _ hk => hk.2⟩
  · intro i hi
    ext g
    exact ⟨fun hg => hg.1, fun hg => ⟨hg,hfix i hi g hg⟩⟩
  · intro i
    have ho : ∀ i, IsOpen (K i : Set (G i)) := Fact.out
    have hsub : ∀ i, L i ≤ K i := fun _ _ h => h.1
    have hl : IsOpen (L i : Set (G i)) := by
      let D := {g : K i | τ (f i g.val) x = x}
      have hd : IsOpen D := (hx.comp_continuous (continuousOnLevel G K i)).isOpen_fiber x
      have hr : Subtype.val '' D = (L i : Set (G i)) := by
        ext z
        constructor
        · rintro ⟨g,hg,rfl⟩
          exact ⟨g.property, hg⟩
        · intro hz
          exact ⟨⟨z,hz.1⟩,hz.2,rfl⟩
      rw [← hr]
      exact (ho i).isOpenMap_subtype_val _ hd
    exact ⟨hl, (hK i).of_isClosed_subset ((L i).isClosed_of_isOpen hl) (hsub i)⟩

/-- Transfer from the contragredient without a prescribed bad level.
The only commutativity requirement is local, on the good-level fixed vectors. -/
theorem fromEigenfunctional
    (U : Set I) {A : Type} [AddCommGroup A] [Module ℂ A]
    (ρ : Representation ℂ (Adeles G K) A)
    {V : Type} [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ (Adeles G K) V)
    (hτ : Occurs ρ τ) (hK : ∀ i, IsCompact (K i : Set (G i))) (hU : (Uᶜ).Finite)
    (J : U → Type) (a : ∀ v, J v → G v.val) (n : ∀ v, J v → ℕ)
    (b : ∀ v j, Fin (n v j) → G v.val)
    (hb : ∀ v j, Reps (K v.val) (a v j) (n v j) (b v j))
    (hcomm : ∀ v j k x, (∀ g ∈ level G K U, τ g x = x) →
      heckeSum G K τ v.val (b v j) (heckeSum G K τ v.val (b v k) x) =
      heckeSum G K τ v.val (b v k) (heckeSum G K τ v.val (b v j) x))
    (c : ∀ v, J v → ℂ) (φ : V →ₗ[ℂ] ℂ)
    (hφ : ∃ x, (∀ g ∈ level G K U, τ g x = x) ∧ φ x ≠ 0)
    (heigen : ∀ v j x, (∀ g ∈ level G K U, τ g x = x) →
      φ (heckeSum G K τ v.val (b v j) x) = c v j * φ x) :
    ∃ x : V, x ≠ 0 ∧ (∀ g ∈ level G K U, τ g x = x) ∧
      ∀ v j, ∑ i, τ (RestrictedProduct.mulSingle K v.val (b v j i)) x = c v j • x := by
  obtain ⟨x,hx,hne⟩ := hφ
  obtain ⟨L,hgood,hbad,hfixed⟩ := vectorLevel G K U τ hK x (hτ.2.1 x)
    (fun i hi k hk => hx _ (fixedSingle G K U ⟨i,hi⟩ k hk))
  have toGood (y : V) (hy : LevelFixed G K τ L y) :
      ∀ g ∈ level G K U, τ g y = y :=
    fixedProduct G K U τ y (hτ.2.1 y) fun i hi k hk => hy i k (by rwa [hgood i hi])
  obtain ⟨z,hz,_,hf,he⟩ := eigenvectorAtLevel G K U ρ τ hτ hK hU L hgood
    (fun i _ => hbad i) J a n b hb (fun v j k y hy => hcomm v j k y (toGood y hy))
    c φ ⟨x,hfixed,hne⟩ (fun v j y hy => heigen v j y (toGood y hy))
  exact ⟨z,hz,hf,he⟩

end LiuDualBase




end

section




open LiuDualBase

namespace LiuDualTransfer
variable {I : Type} (G : I → Type) [∀ i, Group (G i)] (K : ∀ i, Subgroup (G i))
  [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)]
  [Fact (∀ i, IsOpen (K i : Set (G i)))] [DecidableEq I]
  (U : Set I) {A : Type} [AddCommGroup A] [Module ℂ A]
  (ρ : Representation ℂ (Adeles G K) A)
  (J X : U → Type) [∀ v, CommGroup (X v)]
  (a : ∀ v, J v → G v.val)
  (ev : ∀ v, J v → (X v →* ℂˣ) → ℂ)
  (t : ∀ v, X v →* ℂˣ)
  (n : ∀ v, J v → ℕ) (b : ∀ v j, Fin (n v j) → G v.val)

/-- A dual criterion supplying a single irreducible subquotient. -/
theorem realizeFromDual
    (hK : ∀ i, IsCompact (K i : Set (G i))) (hU : (Uᶜ).Finite)
    (cover : ∀ (v : U) h, ∃ j, h ∈ DoubleCoset.doubleCoset (a v j) (K v.val) (K v.val))
    (hb : ∀ v j, Reps (K v.val) (a v j) (n v j) (b v j))
    {V : Type} [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ (Adeles G K) V)
    (hτ : Occurs ρ τ)
    (hcomm : ∀ v j k x, (∀ g ∈ level G K U, τ g x = x) →
      heckeSum G K τ v.val (b v j) (heckeSum G K τ v.val (b v k) x) =
      heckeSum G K τ v.val (b v k) (heckeSum G K τ v.val (b v j) x))
    (φ : V →ₗ[ℂ] ℂ)
    (hφ : ∃ x, (∀ g ∈ level G K U, τ g x = x) ∧ φ x ≠ 0)
    (heigen : ∀ v j x, (∀ g ∈ level G K U, τ g x = x) →
      φ (heckeSum G K τ v.val (b v j) x) = ev v j (t v) * φ x) :
    Realizes G K U ρ J X a ev t := by
  obtain ⟨x,hx,hne⟩ := hφ
  obtain ⟨L,hgood,hbad,hfixed⟩ := vectorLevel G K U τ hK x (hτ.2.1 x)
    (fun i hi k hk => hx _ (fixedSingle G K U ⟨i,hi⟩ k hk))
  have toGood (y : V) (hy : LevelFixed G K τ L y) :
      ∀ g ∈ level G K U, τ g y = y :=
    fixedProduct G K U τ y (hτ.2.1 y) fun i hi k hk => hy i k (by rwa [hgood i hi])
  obtain ⟨z,hz,hf,_,he⟩ := eigenvectorAtLevel G K U ρ τ hτ hK hU L hgood
    (fun i _ => hbad i) J a n b hb (fun v j k y hy => hcomm v j k y (toGood y hy))
    (fun v j => ev v j (t v)) φ ⟨x,hfixed,hne⟩ (fun v j y hy => heigen v j y (toGood y hy))
  apply realize G K U ρ J X a ev t n b hK hU cover hb
  exact ⟨V, inferInstance, inferInstance, τ, hτ, L, hgood, fun i _ => hbad i,
    fun _ => ⟨z, hz, hf, fun j _ => he j.1 j.2⟩⟩


end LiuDualTransfer
end

theorem Conjectures.LanglandsBridges.AssemblyDualSphericalRealization :
  (by
  classical
  exact
    ∀ (I : Type) (G : I → Type) [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
      [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)]
      (K : ∀ i, Subgroup (G i)) [Fact (∀ i, IsOpen (K i : Set (G i)))]
      (U : Set I) (A V : Type) [AddCommGroup A] [Module ℂ A] [AddCommGroup V] [Module ℂ V],
      let D := RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite
      ∀ (ρ : Representation ℂ D A) (τ : Representation ℂ D V)
        (J : U → Type) (a : ∀ v, J v → G v.val) (n : ∀ v, J v → ℕ)
        (b : ∀ v j, Fin (n v j) → G v.val) (c : ∀ v, J v → ℂ) (φ : V →ₗ[ℂ] ℂ),
        let occurs := fun (P : Type) [AddCommGroup P] [Module ℂ P] (π : Representation ℂ D P) =>
          (∃ B : Submodule ℂ A, (∀ g, ∀ y ∈ B, ρ g y ∈ B) ∧
            ∃ q : B →ₗ[ℂ] P, Function.Surjective q ∧
              ∀ g (y z : B), z.val = ρ g y.val → q z = π g (q y)) ∧
          (∀ y : P, IsLocallyConstant (fun g => π g y)) ∧
          ∀ L : Subgroup D, IsOpen (L : Set D) → IsCompact (L : Set D) →
            ∃ E : Submodule ℂ P, FiniteDimensional ℂ E ∧
              ∀ y, Iff (y ∈ E) (∀ g ∈ L, π g y = y)
        let good := fun g : D => (∀ i ∈ U, g i ∈ K i) ∧ ∀ i ∉ U, g i = 1
        let reps := fun (v : U) j d (p : Fin d → G v.val) =>
          (∀ z, z ∈ DoubleCoset.doubleCoset (a v j) (K v.val) (K v.val) ↔
            ∃ i, (p i)⁻¹ * z ∈ K v.val) ∧
          (∀ i l, (p i)⁻¹ * p l ∈ K v.val → i = l)
        let T := fun (v : U) j => ∑ i, τ (RestrictedProduct.mulSingle K v.val (b v j i))
        (∀ i, IsCompact (K i : Set (G i))) → (Uᶜ).Finite →
        (∀ (v : U) h, ∃ j, h ∈ DoubleCoset.doubleCoset (a v j) (K v.val) (K v.val)) →
        (∀ v j, reps v j (n v j) (b v j)) → occurs V τ →
        (∀ v j l x, (∀ g, good g → τ g x = x) → T v j (T v l x) = T v l (T v j x)) →
        (∃ x, (∀ g, good g → τ g x = x) ∧ φ x ≠ 0) →
        (∀ v j x, (∀ g, good g → τ g x = x) → φ (T v j x) = c v j * φ x) →
        ∃ (P : Type) (_ : AddCommGroup P) (_ : Module ℂ P)
          (π : Representation ℂ D P), occurs P π ∧
          (∀ x : P, x ≠ 0 → Submodule.span ℂ (Set.range (fun g => π g x)) = ⊤) ∧
          (∃ x : P, x ≠ 0 ∧ ∀ g, good g → π g x = x) ∧
          ∀ (v : U) (y : P), (∀ k ∈ K v.val, π (RestrictedProduct.mulSingle K v.val k) y = y) →
            ∀ j d (p : Fin d → G v.val), reps v j d p →
              ∑ i, π (RestrictedProduct.mulSingle K v.val (p i)) y = c v j • y) := by
  classical
  intro I G _ _ _ _ K _ U A V _ _ _ _ D ρ τ J a n b c φ occ good reps T hK hU cover hb hτ hcomm hφ he
  exact LiuDualTransfer.realizeFromDual G K U ρ J (fun _ => Unit) a
    (fun v j _ => c v j) (fun _ => 1) n b hK hU cover hb τ hτ hcomm φ hφ he
