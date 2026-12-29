import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Coords
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.StandardIndep
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Straight
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.StraightSpan
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Model
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.PieceBij

noncomputable section
open scoped Classical
open EIC
namespace ACG

variable {K : Type} [Field K]

private def toAxes (K : Type) [Field K] : Space K ≃ₗ[K] (Letter → K) where
  toFun v i := axis K i v
  invFun t := (fun i => t (.inr i), fun a => t (.inl a))
  left_inv _ := rfl
  right_inv t := by funext i; cases i <;> rfl
  map_add' _ _ := by funext i; apply map_add
  map_smul' _ _ := by funext i; apply map_smul

private theorem model_cone {f : V8 K →ₗ[K] Space K} (hf : Model K f)
    (hb : Function.Bijective f) (x : V8 K) : x ∈ X8 K ↔ f x ∈ Cone K := by
  constructor
  · rintro ⟨hx,h⟩
    refine ⟨fun he => hx (hb.1 (he.trans (map_zero f).symm)), ?_⟩
    intro z
    obtain ⟨y,rfl⟩ := hb.2 z
    obtain ⟨a,ha⟩ := h y
    exact ⟨a, by rw [← hf.2.2.2, ← hf.2.2.2, ha, map_smul]⟩
  · rintro ⟨hx,h⟩
    refine ⟨fun he => hx (by rw [he,map_zero]), fun y => ?_⟩
    obtain ⟨a,ha⟩ := h (f y)
    exact ⟨a, hb.1 (by rw [hf.2.2.2, hf.2.2.2, map_smul, ha])⟩

private theorem pull_basis {A X Y : Type} {N : A → A → Prop} {b : A → ℕ}
    {q : A → X → K} (h : BasisOK N b q) (p : Y → X) (hs : Function.Surjective p) :
    BasisOK N b (fun i => q i ∘ p) := by
  let L := LinearMap.funLeft K K p
  have hm (w : List A) : L (mon q w) = mon (fun i => q i ∘ p) w := rfl
  constructor
  · intro n
    have H := (h.1 n).map' L
      (LinearMap.ker_eq_bot.mpr (LinearMap.funLeft_injective_of_surjective K K p hs))
    exact H
  · intro w
    rw [← hm]
    have hw : L (mon q w) ∈ Submodule.map L
        (Submodule.span K {f | ∃ u : List A, u.length = w.length ∧ standard N u ∧
          (costW b w < costW b u ∨ w.Perm u) ∧ f = mon q u}) :=
      Submodule.mem_map_of_mem (h.2 w)
    rw [Submodule.map_span] at hw
    refine (Submodule.span_le.mpr ?_) hw
    rintro f ⟨_,⟨u,hu,hsu,hc,rfl⟩,rfl⟩
    exact Submodule.subset_span ⟨u,hu,hsu,hc,hm u⟩

theorem cone_basis (K : Type) [Field K] [CharZero K] :
    ∃ B : Module.Basis Letter K (V8 K), BasisOK Std cost (ax B (X8 K)) := by
  obtain ⟨f,hf⟩ := exists_model K
  have hb := model_bijective hf
  let p : ↥(X8 K) → ↥(Cone K) := fun x => ⟨f x.val,(model_cone hf hb _).mp x.property⟩
  have hs : Function.Surjective p := by
    rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := hb.2 y
    exact ⟨⟨x,(model_cone hf hb x).mpr hy⟩, rfl⟩
  let E := (LinearEquiv.ofBijective f hb).trans (toAxes K)
  let B := Module.Basis.ofEquivFun E
  let q : Letter → ↥(Cone K) → K := fun i v => axis K i v.val
  have hax : ax B (X8 K) = fun i => q i ∘ p := by
    funext i x
    exact Module.Basis.ofEquivFun_repr_apply E x.val i
  refine ⟨B,?_⟩
  rw [hax]
  apply pull_basis _ p hs
  apply basis_ok std_poset (standard_indep K)
  intro i j hi hj
  have hm (a b : Letter) : mon q [a,b] = pairV K a b := by
    funext v
    simp [mon,q,pairV]
  change mon q [i,j] ∈ Submodule.span K {f | ∃ u v, cost i + cost j < cost u + cost v ∧ f = mon q [u,v]}
  simp only [hm]
  exact get_straight K i j hi hj

end ACG
