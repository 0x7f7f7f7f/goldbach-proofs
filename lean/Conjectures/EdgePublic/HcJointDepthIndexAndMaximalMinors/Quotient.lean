import Mathlib

noncomputable section
open Finset Matrix
open scoped Classical
namespace JumpMax

variable {p r : ℕ} [Fact p.Prime]

def incl (p r : ℕ) [Fact p.Prime] : (Fin r → ℤ_[p]) →ₗ[ℤ_[p]] (Fin r → ℚ_[p]) where
  toFun x i := (x i : ℚ_[p])
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem std (x : Fin r → ℚ_[p]) :
    x ∈ Submodule.span ℤ_[p] (Set.range fun i : Fin r =>
        (Pi.single i 1 : Fin r → ℚ_[p])) ↔ ∀ i, ∃ z : ℤ_[p], (z : ℚ_[p]) = x i := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  have aux (c : Fin r → ℤ_[p]) : ∑ i, c i • (Pi.single i 1 : Fin r → ℚ_[p]) = incl p r c := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply]
    change (c i : ℚ_[p]) * 1 = (c i : ℚ_[p])
    exact mul_one _
  simp_rw [aux]
  exact ⟨fun ⟨c,hc⟩ i => ⟨c i,congrFun hc i⟩,fun h => ⟨fun i => (h i).choose,funext fun i => (h i).choose_spec⟩⟩

theorem quotient (S T : Submodule ℤ_[p] (Fin r → ℚ_[p]))
    (D : Matrix (Fin r) (Fin r) ℤ_[p]) (H : Matrix (Fin r) (Fin r) ℚ_[p])
    (hl : (D.map PadicInt.Coe.ringHom) * H = 1)
    (hr : H * D.map PadicInt.Coe.ringHom = 1)
    (g : (Fin r → ℤ_[p]) →ₗ[ℤ_[p]] (Fin r → ℚ_[p]))
    (hs : ∀ x, g x ∈ S) (hs' : ∀ z ∈ S, ∃ x, g x = z)
    (ht : ∀ x, g x ∈ T ↔ ∀ i, ∃ z : ℤ_[p], (z : ℚ_[p]) = (H *ᵥ incl p r x) i) :
    Nat.card (↥S ⧸ T.comap S.subtype) =
      Nat.card ((Fin r → ℤ_[p]) ⧸ LinearMap.range D.mulVecLin) := by
  let q := (T.comap S.subtype).mkQ.comp (g.codRestrict S hs)
  have sur : Function.Surjective q := by
    intro y
    obtain ⟨z,rfl⟩ := (T.comap S.subtype).mkQ_surjective y
    obtain ⟨x,hx⟩ := hs' z z.property
    exact ⟨x,congrArg (T.comap S.subtype).mkQ (Subtype.ext hx)⟩
  have mapD (y : Fin r → ℤ_[p]) :
      incl p r (D.mulVecLin y) = (D.map PadicInt.Coe.ringHom) *ᵥ incl p r y :=
    funext fun i => RingHom.map_mulVec PadicInt.Coe.ringHom D y i
  have hk : LinearMap.ker q = LinearMap.range D.mulVecLin := by
    ext x
    rw [LinearMap.mem_ker]
    change Submodule.Quotient.mk (p := T.comap S.subtype) ((g.codRestrict S hs) x) = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero]
    change g x ∈ T ↔ _
    rw [ht]
    constructor
    · intro h
      choose y hy using h
      have eq : incl p r y = H *ᵥ incl p r x := funext hy
      refine ⟨y,?_⟩
      have : incl p r (D.mulVecLin y) = incl p r x := by
        rw [mapD,eq,mulVec_mulVec,hl,one_mulVec]
      exact funext fun i => Subtype.ext (congrFun this i)
    · rintro ⟨y,rfl⟩
      rw [mapD,mulVec_mulVec,hr,one_mulVec]
      exact fun i => ⟨y i,rfl⟩
  have := Nat.card_congr (q.quotKerEquivOfSurjective sur).toEquiv
  rw [hk] at this
  exact this.symm

end JumpMax
