import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace NilChart

theorem core {K E G I : Type} [Field K] [Group G] [AddCommGroup E] [Module K E]
    {n m : ℕ} (s : Fin n ↪ Fin m) (θ : G → E) (U : I → Subgroup G) (L : I → Submodule K E)
    (u : I → I → (Fin n → K) → G) (e : I → I → (Fin m → K) ≃ₗ[K] E)
    (S : I → I → Finset (Fin n)) (f : I → I → (Fin n → K) → Fin n → K)
    (closed : I → I → Finset (Fin n) → Prop) :
    let face := fun A : Finset (Fin n) => {x : Fin n → K | ∀ i,i ∉ A → x i = 0}
    let emb := fun x : Fin n → K => fun j : Fin m => ∑ i,if s i=j then x i else 0
    let pos := fun b c x => e b c (emb x)
    (∀ b c,Function.Injective (u b c) ∧ Set.range (u b c)=(U b:Set G)) →
    (∀ b c,Set.range (pos b c)=(L b:Set E)) →
    (∀ b c x, θ (u b c x)=pos b c (f b c x)) →
    (∀ b c,closed b c univ) →
    (∀ b c,closed b c (S b c)) →
    (∀ b c,u b c '' face (S b c)=(U b:Set G)∩U c ∧
       pos b c '' face (S b c)=(L b:Set E)∩L c) →
    (∀ b c A,closed b c A → Set.BijOn (f b c) (face A) (face A)) →
    (∀ b X,X∈L b → ∃! g:U b,θ g.val=X) ∧
    (∀ b c X,X∈(L b:Set E)∩L c →
      ∃! g:{g:G // g∈(U b:Set G)∩U c},θ g.val=X) ∧
    ∃ γ:(⋃ b,(L b:Set E)) → G,
    (∀ X,γ X∈⋃ b,(U b:Set G)) ∧ (∀ X,θ (γ X)=X.val) ∧
    (∀ X g,g∈⋃ b,(U b:Set G) → θ g=X.val → g=γ X) ∧
    ∀ b c A,closed b c A → ∀ x∈face A,
      ∃! g:{g:G // g∈u b c '' face A},θ g.val=pos b c x := by
  intro face emb pos hu hl hf ha hs hi hb
  have pinj (b c:I) : Function.Injective (pos b c) := by
    intro x y hxy
    have he := (e b c).injective hxy
    funext i
    have eq := congrFun he (s i)
    simpa [emb,s.injective.eq_iff] using eq
  have iso (b c:I) (A) (hA : closed b c A) :
      Set.BijOn θ (u b c '' face A) (pos b c '' face A) := by
    have h := hb b c A hA
    constructor
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨_,h.mapsTo hx,(hf b c x).symm⟩
    constructor
    · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hxy
      rw [hf,hf] at hxy
      exact congrArg _ (h.injOn hx hy (pinj b c hxy))
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨y,hy,rfl⟩ := h.surjOn hx
      exact ⟨_,⟨y,hy,rfl⟩,hf b c y⟩
  have single (b:I) : Set.BijOn θ (U b) (L b) := by
    have h := iso b b _ (ha b b)
    have hU : face univ = Set.univ := by ext; simp [face]
    rwa [hU,Set.image_univ,Set.image_univ,(hu b b).2,hl] at h
  have overlap (b c:I) : Set.BijOn θ ((U b:Set G) ∩ U c) ((L b:Set E) ∩ L c) := by
    have h := iso b c _ (hs b c)
    rwa [(hi b c).1,(hi b c).2] at h
  have uniq {D:Set G} {R:Set E} (h:Set.BijOn θ D R) (x:E) (hx:x ∈ R) :
      ∃! y : D, θ y.val=x := by
    obtain ⟨y,hy,hxy⟩ := h.surjOn hx
    exact ⟨⟨y,hy⟩,hxy,fun z hz => Subtype.ext (h.injOn z.2 hy (hz.trans hxy.symm))⟩
  have lift (x : (⋃ b,(L b:Set E))) : ∃ y, y ∈ ⋃ b,(U b:Set G) ∧ θ y=x.val := by
    obtain ⟨b,hb⟩ := Set.mem_iUnion.mp x.2
    obtain ⟨y,hy,hxy⟩ := (single b).surjOn hb
    exact ⟨y,Set.mem_iUnion.mpr ⟨b,hy⟩,hxy⟩
  choose γ hg he using lift
  refine ⟨fun b => uniq (single b),fun b c => uniq (overlap b c),γ,hg,he,?_,?_⟩
  · intro x y hy hxy
    obtain ⟨b,hb⟩ := Set.mem_iUnion.mp hy
    obtain ⟨c,hc⟩ := Set.mem_iUnion.mp (hg x)
    obtain ⟨z,hz,hxz⟩ := (overlap b c).surjOn
      (show x.val ∈ (L b:Set E) ∩ L c from
        ⟨hxy ▸ (single b).mapsTo hb, he x ▸ (single c).mapsTo hc⟩)
    exact ((single b).injOn hb hz.1 (hxy.trans hxz.symm)).trans
      ((single c).injOn hz.2 hc (hxz.trans (he x).symm))
  · exact fun b c A hA x hx => uniq (iso b c A hA) _ ⟨x,hx,rfl⟩
