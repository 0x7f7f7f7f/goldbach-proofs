import Mathlib

/-!
# Faithfulness from one finite observation

First separate the algebra of nested windows from the Fourier calculation.
The ambient space can have arbitrary dimension. Even the changes of scale
between the observations need only give injections of their ranges.
-/
noncomputable section
namespace NullconeWindow

open LinearMap

variable {𝕜 X Y : Type*} [Field 𝕜] [AddCommGroup X] [Module 𝕜 X]
  [AddCommGroup Y] [Module 𝕜 Y]

/-- A restriction is injective when the two ranges have equal finite
dimension. We do not suppose the common domain finite dimensional. -/
lemma same_kernel (A B : X →ₗ[𝕜] Y) [Module.Finite 𝕜 (range A)]
    [Module.Finite 𝕜 (range B)] (e : Module.finrank 𝕜 (range A) = Module.finrank 𝕜 (range B))
    (g : Y →ₗ[𝕜] Y) (h : ∀ x, g (A x) = B x) : ker A = ker B := by
  let L : range A →ₗ[𝕜] range B := (g.domRestrict (range A)).codRestrict _ (by
    rintro ⟨_,x,rfl⟩
    exact ⟨x,(h x).symm⟩)
  have eq (x : X) : L (A.rangeRestrict x) = B.rangeRestrict x := Subtype.ext (h x)
  have hs : Function.Surjective L := by
    intro y
    obtain ⟨x,rfl⟩ := B.surjective_rangeRestrict y
    exact ⟨_,eq x⟩
  have hi : Function.Injective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank e).mpr hs
  ext x
  rw [mem_ker,mem_ker]
  constructor
  · intro hx
    rw [← h,hx,map_zero]
  intro hx
  have hl : L (A.rangeRestrict x) = L 0 := by
    rw [eq,map_zero]
    exact Subtype.ext hx
  exact congrArg Subtype.val (hi hl)

theorem faithful {I : Type*} [LinearOrder I] (R : I → X →ₗ[𝕜] Y)
    (i₀ : I) (hf : Module.Finite 𝕜 (range (R i₀)))
    (move : ∀ a b, ∃ f : range (R a) →ₗ[𝕜] range (R b), Function.Injective f)
    (shrink : ∀ a b, a ≤ b → ∃ g : Y →ₗ[𝕜] Y, ∀ x, g (R a x) = R b x)
    (sep : ∀ x, (∀ a, R a x = 0) → x = 0) :
    (∀ a b, Nonempty (range (R a) ≃ₗ[𝕜] range (R b))) ∧
    (∀ a, Module.Finite 𝕜 (range (R a))) ∧
    (∀ a b, ker (R a) = ker (R b)) ∧
    (∀ a, Function.Injective (R a)) ∧ Module.Finite 𝕜 X := by
  have fin (a) : Module.Finite 𝕜 (range (R a)) := by
    obtain ⟨f,hf'⟩ := move a i₀
    exact FiniteDimensional.of_injective f hf'
  have le (a b) : Module.finrank 𝕜 (range (R a)) ≤ Module.finrank 𝕜 (range (R b)) := by
    obtain ⟨_,hi⟩ := move a b
    exact LinearMap.finrank_le_finrank_of_injective hi
  have eq (a b) := le_antisymm (le a b) (le b a)
  have ord (a b) (hab : a ≤ b) : ker (R a) = ker (R b) := by
    obtain ⟨g,hg⟩ := shrink a b hab
    exact same_kernel _ _ (eq a b) g hg
  have ke (a b) : ker (R a) = ker (R b) :=
    (le_total a b).elim (ord a b) (fun h => (ord b a h).symm)
  have inj (a) : Function.Injective (R a) := by
    intro x y h
    apply sub_eq_zero.mp
    apply sep
    intro b
    rw [← mem_ker, ke b a, mem_ker, map_sub, h, sub_self]
  refine ⟨fun a b => ⟨LinearEquiv.ofFinrankEq _ _ (eq a b)⟩,fin,ke,inj,?_⟩
  exact FiniteDimensional.of_injective (R i₀).rangeRestrict
    (fun _ _ h => inj _ (congrArg Subtype.val h))

/-- A single index excludes the supports of all tests in a finite family.
The exact support is closed by local constancy. -/
lemma miss_finite {E T : Type*} [TopologicalSpace E] (f : T → LocallyConstant E ℂ)
    (hc : ∀ t, HasCompactSupport (f t : E → ℂ))
    (U : ℕ → Set E) (ho : ∀ i, IsClosed (U i)) (hm : Antitone U)
    (S : Finset T) (hz : ∀ t ∈ S, ∀ x ∈ ⋂ i, U i, f t x = 0) :
    ∃ i, ∀ t ∈ S, ∀ x ∈ U i, f t x = 0 := by
  let W (t : T) := Function.support (f t : E → ℂ)
  have hW (t : T) : IsCompact (W t) := by
    have h : IsClosed (W t) := by
      rw [← isOpen_compl_iff]
      simpa [W,Function.support,Set.compl_ofPred] using
        (f t).isLocallyConstant.isOpen_fiber 0
    exact (hc t).isCompact.of_isClosed_subset h subset_closure
  have hcomp : IsCompact (⋃ t ∈ (S : Set T), W t) :=
    S.finite_toSet.isCompact_biUnion (fun t _ => hW t)
  have cov : (⋃ t ∈ (S : Set T), W t) ⊆ ⋃ i, (U i)ᶜ := by
    intro x hx
    obtain ⟨t,ht,hxt⟩ := Set.mem_iUnion₂.mp hx
    by_contra h
    have hn : x ∈ ⋂ i, U i := Set.mem_iInter.mpr fun i =>
      by_contra fun hi => h (Set.mem_iUnion.mpr ⟨i,hi⟩)
    exact hxt (hz t ht x hn)
  obtain ⟨i,hi⟩ := hcomp.elim_directed_cover (fun i => (U i)ᶜ)
    (fun i => (ho i).isOpen_compl) cov
    (fun i j => ⟨max i j,Set.compl_subset_compl.mpr (hm (le_max_left _ _)),
      Set.compl_subset_compl.mpr (hm (le_max_right _ _))⟩)
  exact ⟨i,fun t ht x hx => by_contra fun h =>
    hi (Set.mem_iUnion₂.mpr ⟨t,ht,h⟩) hx⟩

section Windows
variable {F E : Type*} [NontriviallyNormedField F] [NormedAddCommGroup E] [NormedSpace F E]
  {π : F} {C : Set E}

def window (π : F) (C : Set E) (a : ℤ) := (fun x : E => π^a • x) '' C

lemma nested (hp : π ≠ 0) (h : (fun x : E => π • x) '' C ⊆ C) :
    Antitone (window π C) := by
  apply antitone_int_of_succ_le
  rintro a _ ⟨x,hx,rfl⟩
  refine ⟨π • x,h ⟨x,hx,rfl⟩,?_⟩
  simp only [zpow_add₀ hp,zpow_one,mul_smul]

lemma shift (hp : π ≠ 0) (x : E) (a t : ℤ) :
    π^t • x ∈ window π C (a+t) ↔ x ∈ window π C a := by
  have eq : window π C (a+t) = (fun y : E => π^t • y) '' window π C a := by
    unfold window
    rw [Set.image_image,add_comm a t,zpow_add₀ hp]
    simp only [mul_smul]
  rw [eq]
  exact (Homeomorph.smulOfNeZero (π^t) (zpow_ne_zero t hp) : E ≃ₜ E).injective.mem_set_image

lemma captures (hp : π ≠ 0) (ho : IsOpen C) (h : Antitone (window π C))
    (all : ⋃ i, window π C i = Set.univ) {K : Set E} (hK : IsCompact K) :
    ∃ i, K ⊆ window π C i := by
  exact hK.elim_directed_cover _ (fun i => isOpenMap_smul₀ (zpow_ne_zero i hp) _ ho)
    (all.symm ▸ Set.subset_univ _) fun i j =>
      ⟨min i j,h (min_le_left _ _),h (min_le_right _ _)⟩

end Windows
end NullconeWindow

open NullconeWindow in
theorem Conjectures.EdgePublic.HcNullconeRestrictionsAndFiniteSystems : (by
  classical
  exact (∀ (F E G : Type) [NontriviallyNormedField F] [NormedAddCommGroup E]
 [NormedSpace F E] [FiniteDimensional F E] [MeasurableSpace E] [BorelSpace E]
 [Group G] (π:F) (μ:MeasureTheory.Measure E) [μ.IsAddHaarMeasure] (B:E →ₗ[F] E →ₗ[F] F)
 (ψ:F → ℂ) (act:G → E → E) (C:Set E) (U:ℤ → Set E),
 ψ 0=1 → (∀ x y, ψ (x+y)=ψ x*ψ y) → (∃ x, ψ x≠1) →
 π≠0 → ‖π‖<1 → IsCompact C → IsOpen C → 0∈C →
 ((fun x:E => π • x) '' C)⊆C → (⋃ a:ℤ, ((fun x:E => π^a • x) '' C))=Set.univ →
 (∀ k, IsClosed (U k) ∧ IsOpen (U k)) →
 (∀ k l, k≤l → U k⊆U l) →
 (∀ k a, U (k-a)=((fun x:E => π^a • x) '' U k)) →
 let N:=⋂ j:ℕ, U (-(j:ℤ))
 (∀ a:ℤ, ((fun x:E => π^a • x) '' N)=N) →
 ∀ (T:Submodule ℂ (LocallyConstant E ℂ)),
 (∀ f, f∈T ↔ HasCompactSupport (f:E → ℂ)) →
 ∀ (ft:T ≃ₗ[ℂ] T) (δ:ℤ → T ≃ₗ[ℂ] T)
 (pull:G → T ≃ₗ[ℂ] T) (cut:ℤ → T →ₗ[ℂ] T) (j:ℤ → ℝ),
 (∀ a, 0<j a) →
 (∀ a f x, ((δ a f).val:E → ℂ) x=f.val (π^a • x)) →
 (∀ g f x, ((pull g f).val:E → ℂ) x=f.val (act g x)) →
 (∀ a f x, (x∈((fun x:E => π^a • x) '' C) → (cut a f).val x=f.val x) ∧
   (x∉((fun x:E => π^a • x) '' C) → (cut a f).val x=0)) →
 (∀ f x, ((ft f).val:E → ℂ) x=
   ∫ y, f.val y*ψ (B x y) ∂μ) →
 (∀ (a:ℤ) (x:E) (f:T), MeasureTheory.Integrable
   (fun y => f.val y*ψ (B (π^(-a) • x) y)) μ) →
 (∀ (a:ℤ) (h:E → ℂ), MeasureTheory.Integrable h μ →
   (∫ x, h (π^a • x) ∂μ)=(j a:ℂ)⁻¹*(∫ x, h x ∂μ)) →
 (∀ x y, B x y=B y x) →
 let inv:=fun D:T →ₗ[ℂ] ℂ => ∀ g f, D (pull g f)=D f
 let supported:=fun (S:Set E) (D:T →ₗ[ℂ] ℂ) =>
   ∀ f:T, (∀ x∈S, f.val x=0) → D f=0
 let Space := fun S:Set E =>
  /- space -/({ carrier := {D | inv D ∧ supported S D}
  /- zero  -/   zero_mem' := by simp [inv,supported]
  /- sum   -/   add_mem' := by
  /- pair  -/     intro D H hD hH
  /- inv   -/     exact ⟨fun g f => by simp [hD.1 g f,hH.1 g f],
  /- supp  -/       fun f hf => by simp [hD.2 f hf,hH.2 f hf]⟩
  /- scale -/   smul_mem' := by
  /- term  -/     intro c D hD
  /- inv   -/     exact ⟨fun g f => by simp [hD.1 g f],
  /- supp  -/       fun f hf => by simp [hD.2 f hf]⟩ } : Submodule ℂ (T →ₗ[ℂ] ℂ))
 let DN:=Space N
 let DK:=fun k:ℤ => Space (U k)
 let R:=fun (S:Submodule ℂ (T →ₗ[ℂ] ℂ)) (a:ℤ) =>
   ({toFun:=fun D => D.val.comp (ft.toLinearMap.comp (cut a)),
     map_add':=by intro D H; rfl,
     map_smul':=by intro c D; rfl} : S →ₗ[ℂ] (T →ₗ[ℂ] ℂ))
 (∀ a g, (δ a).trans (pull g)=(pull g).trans (δ a)) →
 Module.Finite ℂ (LinearMap.range (R (DK 0) 0)) →
 (∀ a f, ft (δ a f)=((j a:ℂ)⁻¹) • δ (-a) (ft f)) ∧
 (∀ a b, Nonempty (LinearMap.range (R DN a) ≃ₗ[ℂ] LinearMap.range (R DN b))) ∧
 (∀ a, Module.Finite ℂ (LinearMap.range (R DN a))) ∧
 (∀ a b, LinearMap.ker (R DN a)=LinearMap.ker (R DN b)) ∧
 (∀ a, Function.Injective (R DN a)) ∧ Module.Finite ℂ DN ∧
 (∀ D H:DN, (∃ a, R DN a D=R DN a H) → D=H) ∧
 ∀ v:T →ₗ[ℂ] ℂ, (∀ j:ℕ, v∈LinearMap.range (R (DK (-(j:ℤ))) 0)) →
 ∀ (A:Finset T) (Q:Finset (G×T)) (S:Finset T),
 (∀ f∈S, ∀ x∈N, f.val x=0) →
 ∃ (j:ℕ) (D:DK (-(j:ℤ))),
   (∀ f∈A, D.val (ft (cut 0 f))=v f) ∧
   (∀ q∈Q, D.val (pull q.1 q.2)=D.val q.2) ∧
   (∀ f∈S, D.val f=0))) := by
  classical
  intro F E G _ _ _ _ _ _ _ π μ _ B ψ act C U
    _ _ _ hp _ _ hCo _ hC hcover hU hmU _ N hN T hT ft δ pull cut j
    _ hδ _ hc hft hint hJ _ inv supported Space DN DK R hcomm hfin
  have scale (a : ℤ) (f : T) :
      ft (δ a f) = ((j a:ℂ)⁻¹) • δ (-a) (ft f) := by
    apply Subtype.ext
    apply LocallyConstant.ext
    intro x
    have eq (y : E) : B (π^(-a) • x) (π^a • y) = B x y := by
      rw [map_smul B, LinearMap.smul_apply, map_smul, smul_smul, zpow_neg,
        inv_mul_cancel₀ (zpow_ne_zero a hp),one_smul]
    have hs := hJ a (fun y => f.val y * ψ (B (π^(-a) • x) y)) (hint a x f)
    change (ft (δ a f)).val x = (j a:ℂ)⁻¹ * (δ (-a) (ft f)).val x
    rw [hft,hδ,hft]
    simpa only [hδ,eq] using hs
  have mono := nested hp hC
  have both (a b : ℤ) (hab : a ≤ b) (f : T) : cut a (cut b f) = cut b f := by
    apply Subtype.ext
    apply LocallyConstant.ext
    intro x
    by_cases hx : x ∈ window π C a
    · exact (hc _ _ _).1 hx
    rw [(hc _ _ _).2 hx,(hc _ _ _).2 (fun h => hx (mono hab h))]
  have transport (a t : ℤ) (f : T) : cut a (δ t f) = δ t (cut (a+t) f) := by
    apply Subtype.ext
    apply LocallyConstant.ext
    intro x
    rw [hδ]
    by_cases hx : x ∈ window π C a
    · rw [(hc _ _ _).1 hx,hδ,(hc _ _ _).1 ((shift hp _ _ _).mpr hx)]
    · rw [(hc _ _ _).2 hx,(hc _ _ _).2 (mt (shift hp _ _ _).mp hx)]
  let V := T →ₗ[ℂ] ℂ
  let obs := R DN
  have F₀ : Module.Finite ℂ (LinearMap.range (obs 0)) := by
    have sub : LinearMap.range (obs 0) ≤ LinearMap.range (R (DK 0) 0) := by
      rintro _ ⟨D,rfl⟩
      have incl : N ⊆ U 0 := by simpa using (Set.iInter_subset (fun j : ℕ => U (-(j:ℤ))) 0)
      exact ⟨⟨D.val,D.property.1,fun f h => D.property.2 f (fun x hx => h x (incl hx))⟩,rfl⟩
    exact FiniteDimensional.of_injective (Submodule.inclusion sub)
      (Submodule.inclusion_injective _)
  have move (a b : ℤ) :
      ∃ f : LinearMap.range (obs a) →ₗ[ℂ] LinearMap.range (obs b),
        Function.Injective f := by
    obtain ⟨t,rfl⟩ : ∃ t, b = a+t := ⟨b-a,by ring⟩
    let L := (δ t).dualMap
    have lift (D : DN) : D.val.comp (δ (-t)).toLinearMap ∈ DN := by
      refine ⟨?_,?_⟩
      · intro g f
        have e := DFunLike.congr_fun (hcomm (-t) g) f
        change pull g (δ (-t) f) = δ (-t) (pull g f) at e
        change D.val (δ (-t) (pull g f)) = D.val (δ (-t) f)
        rw [← e]
        exact D.property.1 _ _
      · intro f hf
        apply D.property.2
        intro x hx
        change (δ (-t) f).val x = 0
        rw [hδ]
        exact hf _ ((congrArg ((π^(-t) • x) ∈ ·) (hN (-t))).mp ⟨x,hx,rfl⟩)
    have into (v : LinearMap.range (obs a)) : L v.val ∈ LinearMap.range (obs (a+t)) := by
      obtain ⟨D,hD⟩ := v.property
      rw [← hD]
      refine ⟨(j t:ℂ)⁻¹ • (⟨_,lift D⟩ : DN),?_⟩
      apply LinearMap.ext
      intro f
      change (j t:ℂ)⁻¹ * D.val (δ (-t) (ft (cut (a+t) f))) = D.val (ft (cut a (δ t f)))
      rw [transport,scale,map_smul,smul_eq_mul]
    refine ⟨(L.toLinearMap.domRestrict _).codRestrict _ into,?_⟩
    intro x y h
    exact Subtype.ext (L.injective (congrArg Subtype.val h))
  have shrink (a b : ℤ) (h : a ≤ b) : ∃ g : V →ₗ[ℂ] V, ∀ D, g (obs a D) = obs b D := by
    refine ⟨(cut b).dualMap,fun D => ?_⟩
    apply LinearMap.ext
    intro f
    change D.val (ft (cut a (cut b f))) = D.val (ft (cut b f))
    rw [both a b h]
  have sep (D : DN) (h : ∀ a, obs a D = 0) : D = 0 := by
    apply Subtype.ext
    apply LinearMap.ext
    intro f
    obtain ⟨g,rfl⟩ := ft.surjective f
    obtain ⟨a,ha⟩ := captures hp hCo mono hcover ((hT _).mp g.property).isCompact
    have eq : cut a g = g := by
      apply Subtype.ext
      apply LocallyConstant.ext
      intro x
      by_cases hx : x ∈ window π C a
      · exact (hc _ _ _).1 hx
      rw [(hc _ _ _).2 hx]
      exact Eq.symm (by_contra fun h' => hx (ha (subset_closure h')))
    have hh := DFunLike.congr_fun (h a) g
    change D.val (ft (cut a g)) = 0 at hh
    rw [eq] at hh
    exact hh
  obtain ⟨e,hf,hker,hi,hD⟩ := faithful obs 0 F₀ move shrink sep
  refine ⟨scale,e,hf,hker,hi,hD,?_,?_⟩
  · rintro D H ⟨a,h⟩
    exact hi a h
  intro v hv A Q S hS
  have hn : Antitone (fun j : ℕ => U (-(j:ℤ))) := fun i k hik =>
    hmU _ _ (neg_le_neg (by exact_mod_cast hik))
  obtain ⟨k,hk⟩ := miss_finite (fun f : T => f.val) (fun f => (hT _).mp f.property)
    _ (fun k => (hU _).1) hn S hS
  obtain ⟨D,hD'⟩ := hv k
  exact ⟨k,D,fun f _ => DFunLike.congr_fun hD' f,fun q _ => D.property.1 _ _,
    fun f hf' => D.property.2 _ (hk f hf')⟩
