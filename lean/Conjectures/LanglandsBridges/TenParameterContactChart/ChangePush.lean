import Conjectures.LanglandsBridges.TenParameterContactChart.ChangeOrder

noncomputable section
open scoped Classical
open MvPolynomial
open EIC (Rt x coord Space rv)
namespace TC.Change

variable {R : Type} [CommRing R]

-- Apply a substitution to every component in the root representation.
def push (f : I → A R) (p : Space (A R)) : Space (A R) :=
  (fun i => bind₁ f (p.1 i), fun b => bind₁ f (p.2 b))

theorem coord_push (f : I → A R) (p : Space (A R)) (a : L) :
    coord (push f p) a = bind₁ f (coord p a) := by
  by_cases h : Rt a
  · rw [EIC.coord_rt _ h, EIC.coord_rt _ h]
    rfl
  · rw [EIC.coord_not _ h, EIC.coord_not _ h, map_zero]

private theorem rv_push (f : I → A R) (a : L) : push f (rv (A R) a) = rv (A R) a := by
  refine Prod.ext (funext ?_) (funext ?_)
  · intro i
    exact map_zero _
  · intro b
    simp only [push, rv, apply_ite (bind₁ f), map_one, map_zero]

private theorem x_first {S : Type} [CommRing S] (p : Space S) (a : L) (z : S) (i : Fin 8) :
    (x a z p).1 i = p.1 i + z * -(coord p (-a) * (a i : S)) + z ^ 2 * (coord p (-a) * 0) :=
  rfl

private theorem push_first (f : I → A R) (p : Space (A R)) (i : Fin 8) :
    (push f p).1 i = bind₁ f (p.1 i) := rfl

private theorem x_push (f : I → A R) (p : Space (A R)) (a : L) (z : A R) :
    push f (x a z p) = x a (bind₁ f z) (push f p) := by
  apply EIC.space_ext
  · intro i
    rw [push_first, x_first, x_first, coord_push, push_first]
    simp only [map_add, map_mul, map_zero, map_neg, map_pow, map_intCast]
  · intro b hb
    rw [EIC.x_apply, EIC.x_apply, coord_push]
    simp only [EIC.coord_add, EIC.coord_smul, EIC.coord_rootOp _ _ hb, EIC.coord_rv _ _ hb,
      EIC.sign, EIC.charge, coord_push, map_add, map_mul, map_zero, map_one, map_neg, map_pow,
      map_intCast, map_sum, apply_ite (bind₁ f), push_first]

private theorem actions_push (f : I → A R) (γ : Fin 57 → L) (z : Fin 57 → A R)
    (l : List (Fin 57)) (p : Space (A R)) :
    push f (actions γ z l p) = actions γ (fun i => bind₁ f (z i)) l (push f p) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [actions_cons, actions_cons, mul_apply_eq_comp, mul_apply_eq_comp, x_push, ih]

private theorem actions_map (γ γ₀ : Fin 57 → L) (z z₀ : Fin 57 → A R)
    (π : Fin 57 ≃ Fin 57) (l : List (Fin 57))
    (hγ : ∀ i, γ (π i) = γ₀ i) (hz : ∀ i, z (π i) = z₀ i) :
    actions γ z (l.map π) = actions γ₀ z₀ l := by
  simp only [actions, List.map_map, Function.comp_def, hγ, hz]

theorem act_push (γ γ₀ : Fin 57 → L)
    (hγ : ∀ i, pos (γ i) ∧ 0 < γ i 7) (hγ₀ : ∀ i, pos (γ₀ i) ∧ 0 < γ₀ i 7)
    (π : Fin 57 ≃ Fin 57) (he : ∀ i, γ (π i) = γ₀ i) (t : Fin 57) (htop : γ t = θ)
    {half : A R} (h2 : half * 2 = 1) (c : A R) (f : I → A R)
    (hf : ∀ i, f (.inr i) = shift t c (.inr (π i)))
    (hc : actions γ v (List.finRange 57) =
      x θ c * actions γ v ((List.finRange 57).map π)) :
    proj (act (R := R) γ) = push f (proj (act γ₀)) := by
  have hm := Equiv.Perm.map_finRange_perm π
  have ht : t ∈ (List.finRange 57).map π := hm.mem_iff.mpr (List.mem_finRange _)
  have hn : ((List.finRange 57).map π).Nodup := (List.nodup_finRange _).map π.injective
  rw [← actions_shift h2 hγ htop c hn ht] at hc
  have hz (i : Fin 57) : shift t c (.inr (π i)) = bind₁ f (v i) := by
    rw [v, bind₁_X_right, hf]
  rw [actions_map γ γ₀ _ _ π _ he hz] at hc
  rw [proj_act γ (fun i => (hγ i).1), proj_act γ₀ (fun i => (hγ₀ i).1)]
  change actions γ v (List.finRange 57) (rv (A R) (-θ)) =
    push f (actions γ₀ v (List.finRange 57) (rv (A R) (-θ)))
  rw [actions_push, rv_push, hc]

end TC.Change
