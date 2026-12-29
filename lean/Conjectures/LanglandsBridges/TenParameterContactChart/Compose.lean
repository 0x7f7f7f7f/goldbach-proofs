import Conjectures.LanglandsBridges.TenParameterContactChart.ChangeComp
import Conjectures.LanglandsBridges.TenParameterContactChart.Normal
import Conjectures.LanglandsBridges.TenParameterContactChart.Residual

noncomputable section
open scoped Classical
open MvPolynomial
namespace TC
variable {R : Type} [CommRing R]
variable {F G f g : I → A R} {wt : I → ℕ}

theorem cancel_pairs (h : ∀ i, bind₁ F (G i) = X i) (k : ∀ i, bind₁ f (g i) = X i)
    (i : I) :
    bind₁ (fun j => bind₁ F (f j)) (bind₁ g (G i)) = X i := by
  rw [← bind₁_bind₁ f F,bind₁_bind₁ g f,
    show (fun j => bind₁ f (g j)) = X from funext k,bind₁_X_left,AlgHom.id_apply,h]

theorem fixes_residual (hfix : ∀ i, i ∉ Set.range tail → F i = X i)
    {T : A R} (he : bind₁ (Split.drop tail) T = T) :
    bind₁ F T = T := by
  have hd : (fun j => bind₁ F (Split.drop tail j)) = Split.drop tail := by
    funext j
    by_cases hj : j ∈ Set.range tail
    · obtain ⟨k,rfl⟩ := hj
      rw [Split.drop_hit,map_zero]
    rw [Split.drop_miss j hj,bind₁_X_right,hfix j hj]
  rw [← he,bind₁_bind₁,hd]

set_option maxHeartbeats 1000000 in
theorem assemble {H T : A R} (hx : wt xi = 6) (hy : wt yi = 10)
    (M : Matrix (Fin 55) (Fin 55) R) (hm : IsUnit M.det) (hsym : M.transpose = M)
    (hfix : ∀ i, i ∉ Set.range tail → F i = X i ∧ G i = X i)
    (hF : ∀ i, Hom wt (F i) 0 (wt i)) (hG : ∀ i, Hom wt (G i) 0 (wt i))
    (hFG : ∀ i, bind₁ F (G i) = X i ∧ bind₁ G (F i) = X i)
    (hH : H = Split.quad (M.map C) (fun j => F (tail j)) + T)
    (he : bind₁ (Split.drop tail) T = T)
    (c : Fin 10 → Fin 128) (hi : Function.Injective c)
    (hc : ∀ j, wt (.inl (c j)) + 6 * a j + 10 * b j = 30)
    (hf : weight wt f) (hg : weight wt g)
    (hfg : ∀ i, bind₁ f (g i) = X i ∧ bind₁ g (f i) = X i)
    (hu : ∀ j, f (tail j) = X (tail j))
    (ht : T = poly (-1) 1 (fun j => f (.inl (c j))) (f xi) (f yi)) :
    Normal wt H := by
  have hwF : weight wt F :=
    (Change.Preserves.of_inl hF id (fun i => (hfix _ (base_free i)).1)).weight
  have hwG : weight wt G :=
    (Change.Preserves.of_inl hG id (fun i => (hfix _ (base_free i)).2)).weight
  let L := fun i => bind₁ F (f i)
  let K := fun i => bind₁ g (G i)
  refine ⟨L,K,finSumFinEquiv,c,-1,1,M,Change.weight_comp wt F f hwF hf,
    Change.weight_comp wt g G hg hwG,isUnit_one.neg,isUnit_one,hm,hsym,?_,hx,hy,hi,hc,?_⟩
  · intro i
    exact ⟨cancel_pairs (fun j => (hFG j).1) (fun j => (hfg j).1) i,
      cancel_pairs (fun j => (hfg j).2) (fun j => (hFG j).2) i⟩
  dsimp only
  have hresult : H = Split.quad (M.map C) (fun j => L (tail j)) +
    poly (C (-1 : R)) (C (1 : R)) (fun j => L (.inl (c j))) (L xi) (L yi) := by
    have hU : (fun j => L (tail j)) = (fun j => F (tail j)) := by
      funext j
      dsimp only [L]
      rw [hu,bind₁_X_right]
    rw [hH,hU]
    refine congrArg (fun t => Split.quad (M.map C) (fun j => F (tail j)) + t) ?_
    have ht' := (fixes_residual (fun i h => (hfix i h).1) he).symm.trans
      (congrArg (bind₁ F) ht)
    simpa only [poly,L,map_add,map_mul,map_neg,map_one,map_sum,map_pow] using ht'
  exact hresult

end TC
