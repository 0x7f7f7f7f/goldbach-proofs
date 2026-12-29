import Conjectures.LanglandsBridges.TenParameterContactChart.Basic
import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.Operators
import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.Lattice

noncomputable section
open scoped Classical
open MvPolynomial
open EIC (Rt coord Space rv x)

namespace TC.Change

theorem e_eq (i : Fin 8) : e i = EIC.e i := by
  funext j
  simp only [e, EIC.e, eq_comm]

def proj {S : Type} (p : (Fin 8 → S) × (L → S)) : Space S :=
  (p.1, fun b => p.2 b.val)

theorem coord_proj {S : Type} [CommRing S] (p : (Fin 8 → S) × (L → S)) {a : L}
    (ha : Rt a) : coord (proj p) a = p.2 a :=
  EIC.coord_rt _ ha

variable {R : Type} [CommRing R]

theorem proj_step (γ : Fin 57 → L) (p : (Fin 8 → A R) × (L → A R)) (i : Fin 57)
    (hi : Rt (γ i)) : proj (step γ p i) = x (γ i) (v i) (proj p) := by
  let a := γ i
  let z := v (R := R) i
  rw [EIC.x_apply, coord_proj p (EIC.rt_neg hi)]
  apply EIC.space_ext
  · intro j
    change p.1 j - z * p.2 (-a) * (a j : A R) =
      p.1 j + z * -(coord (proj p) (-a) * (a j : A R)) + z ^ 2 * (p.2 (-a) * 0)
    rw [coord_proj p (EIC.rt_neg hi)]
    ring
  · intro b hb
    rw [coord_proj _ hb, EIC.coord_add, EIC.coord_add, EIC.coord_smul, EIC.coord_smul,
      EIC.coord_smul, EIC.coord_rootOp _ _ hb, EIC.coord_rv _ _ hb, coord_proj _ hb]
    have hz : (if Rt (b - a) then
          (if EIC.D a (b - a) % 2 = 0 then z else -z) * p.2 (b - a) else 0) =
        z * (EIC.sign (A R) a (b - a) * coord (proj p) (b - a)) := by
      by_cases h : Rt (b - a)
      · rw [ite_eq_left h, coord_proj p h, EIC.sign]
        split <;> ring
      · rw [ite_eq_right h, EIC.coord_not _ h, mul_zero, mul_zero]
    simp only [step, show B = EIC.D from rfl, e_eq]
    change (if Rt b then p.2 b +
      (if b = a then z ^ 2 * p.2 (-a) - z * EIC.charge a (proj p).1 else 0) +
      (if Rt (b - a) then
        (if EIC.D a (b - a) % 2 = 0 then z else -z) * p.2 (b - a)
       else 0) else 0) = _
    rw [ite_eq_left hb, hz]
    dsimp only [a, z]
    split <;> ring

theorem proj_fold (γ : Fin 57 → L) (hγ : ∀ i, pos (γ i)) (l : List (Fin 57))
    (p : (Fin 8 → A R) × (L → A R)) :
    proj (l.reverse.foldl (step γ) p) =
      (l.map (fun i => x (γ i) (v (R := R) i))).prod (proj p) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
      proj_step _ _ _ (hγ i).1, ih, List.map_cons, List.prod_cons]
    rfl

theorem proj_act (γ : Fin 57 → L) (hγ : ∀ i, pos (γ i)) :
    proj (act (R := R) γ) =
      ((List.finRange 57).map (fun i => x (γ i) (v (R := R) i))).prod (rv (A R) (-θ)) :=
  by
    have h : proj (0, fun t => if t = -θ then (1 : A R) else 0) = rv (A R) (-θ) := rfl
    rw [act, proj_fold γ hγ, h]

end TC.Change
