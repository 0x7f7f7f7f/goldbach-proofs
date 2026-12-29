import Mathlib
import Conjectures.Bsd.W28JetPaysSupply

open Conjectures.Bsd
open Conjectures.Bsd.RadcomMegaC07C08
open Conjectures.Bsd.RadcomMegaC07C08.CohExt
open Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet
open Conjectures.Bsd.RadcomMegaC07C08.Budget
open Conjectures.Bsd.SeedEcTower
theorem Conjectures.Bsd.W28JetCoeffFieldPaysBandsec : ((∀ (E : Conjectures.Bsd.SeedEcTower.Curve) (P : E.Proj Conjectures.Bsd.SeedEcTower.KB) (n : ℕ) (c : Fin n → Conjectures.Bsd.SeedEcTower.KB) (i : ℕ), PowerSeries.coeff i (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.taylor E P (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.bandSec E Conjectures.Bsd.SeedEcTower.KB n c)) = ∑ j, c j * PowerSeries.coeff i (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.taylor E P (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.band E Conjectures.Bsd.SeedEcTower.KB n j))) ∧ (∀ (E : Conjectures.Bsd.SeedEcTower.Curve) (P : E.Proj Conjectures.Bsd.SeedEcTower.KB), (∃ F : IntermediateField ℚ Conjectures.Bsd.SeedEcTower.KB, FiniteDimensional ℚ F ∧ ∀ (n : ℕ) (j : Fin n) (i : ℕ), PowerSeries.coeff i (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.taylor E P (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.band E Conjectures.Bsd.SeedEcTower.KB n j)) ∈ F) ↔ (∃ F : IntermediateField ℚ Conjectures.Bsd.SeedEcTower.KB, FiniteDimensional ℚ F ∧ ∀ (n : ℕ) (c : Fin n → Conjectures.Bsd.SeedEcTower.KB), (∀ j, c j ∈ F) → ∀ (i : ℕ), PowerSeries.coeff i (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.taylor E P (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.bandSec E Conjectures.Bsd.SeedEcTower.KB n c)) ∈ F)) ∧ (∀ (E : Conjectures.Bsd.SeedEcTower.Curve) (P : E.Proj Conjectures.Bsd.SeedEcTower.KB) (N : ℕ), ∃ F : IntermediateField ℚ Conjectures.Bsd.SeedEcTower.KB, FiniteDimensional ℚ F ∧ ∀ (n : ℕ), n ≤ N → ∀ (j : Fin n) (i : ℕ), i ≤ N → PowerSeries.coeff i (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.taylor E P (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.band E Conjectures.Bsd.SeedEcTower.KB n j)) ∈ F) ∧ (∀ (E : Conjectures.Bsd.SeedEcTower.Curve) (P : E.Proj Conjectures.Bsd.SeedEcTower.KB) (w b : ℝ) (d : Conjectures.Bsd.RadcomMegaC07C08.Bill), Conjectures.Bsd.RadcomMegaC07C08.Budget.Pays d (Conjectures.Bsd.RadcomMegaC07C08.Budget.entries (fun (D : ℕ) (i : Fin (Conjectures.Bsd.RadcomMegaC07C08.usize b D)) (j : Fin (Conjectures.Bsd.RadcomMegaC07C08.usize w D)) => Conjectures.Bsd.RadcomMegaC07C08.CohExt.kbEquiv.symm (PowerSeries.coeff i.val (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.taylor E P (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.band E Conjectures.Bsd.SeedEcTower.KB (Conjectures.Bsd.RadcomMegaC07C08.usize w D) j))))) ↔ ∀ (ε : ℝ), 0 < ε → ∀ᶠ (D : ℕ) in Conjectures.Bsd.SeedEcTower.divFilter, ∃ e : Conjectures.Bsd.RadcomMegaC07C08.Bill, 0 ≤ e ∧ e.deg ≤ ε ∧ ∀ (i : Fin (Conjectures.Bsd.RadcomMegaC07C08.usize b D)) (j : Fin (Conjectures.Bsd.RadcomMegaC07C08.usize w D)), Conjectures.Bsd.RadcomMegaC07C08.Budget.Covers (Conjectures.Bsd.RadcomMegaC07C08.Budget.dsq D • (d + e)) (Conjectures.Bsd.RadcomMegaC07C08.CohExt.kbEquiv.symm (PowerSeries.coeff i.val (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.taylor E P (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.band E Conjectures.Bsd.SeedEcTower.KB (Conjectures.Bsd.RadcomMegaC07C08.usize w D) j))))) ∧ (∀ (E : Conjectures.Bsd.SeedEcTower.Curve) (P : E.Proj Conjectures.Bsd.SeedEcTower.KB) (w b : ℝ), (∃ d : Conjectures.Bsd.RadcomMegaC07C08.Bill, ∀ (D : ℕ) (i : Fin (Conjectures.Bsd.RadcomMegaC07C08.usize b D)) (j : Fin (Conjectures.Bsd.RadcomMegaC07C08.usize w D)), Conjectures.Bsd.RadcomMegaC07C08.Budget.Covers (Conjectures.Bsd.RadcomMegaC07C08.Budget.dsq D • d) (Conjectures.Bsd.RadcomMegaC07C08.CohExt.kbEquiv.symm (PowerSeries.coeff i.val (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.taylor E P (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.band E Conjectures.Bsd.SeedEcTower.KB (Conjectures.Bsd.RadcomMegaC07C08.usize w D) j))))) → ∃ d : Conjectures.Bsd.RadcomMegaC07C08.Bill, Conjectures.Bsd.RadcomMegaC07C08.Budget.Pays d (Conjectures.Bsd.RadcomMegaC07C08.Budget.entries (fun (D : ℕ) (i : Fin (Conjectures.Bsd.RadcomMegaC07C08.usize b D)) (j : Fin (Conjectures.Bsd.RadcomMegaC07C08.usize w D)) => Conjectures.Bsd.RadcomMegaC07C08.CohExt.kbEquiv.symm (PowerSeries.coeff i.val (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.taylor E P (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.band E Conjectures.Bsd.SeedEcTower.KB (Conjectures.Bsd.RadcomMegaC07C08.usize w D) j)))))) ∧ (∀ (E : Conjectures.Bsd.SeedEcTower.Curve) (P : E.Proj Conjectures.Bsd.SeedEcTower.KB) (w b : ℝ), (∀ᶠ (D : ℕ) in Conjectures.Bsd.SeedEcTower.divFilter, ∀ (i : Fin (Conjectures.Bsd.RadcomMegaC07C08.usize b D)) (j : Fin (Conjectures.Bsd.RadcomMegaC07C08.usize w D)) (r : Conjectures.Bsd.SeedC03.RP) (v : Conjectures.Bsd.SeedC03.Abs r), v.abs (Conjectures.Bsd.RadcomMegaC07C08.CohExt.kbEquiv.symm (PowerSeries.coeff i.val (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.taylor E P (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.band E Conjectures.Bsd.SeedEcTower.KB (Conjectures.Bsd.RadcomMegaC07C08.usize w D) j)))) ≤ 1) → ∃ d : Conjectures.Bsd.RadcomMegaC07C08.Bill, Conjectures.Bsd.RadcomMegaC07C08.Budget.Pays d (Conjectures.Bsd.RadcomMegaC07C08.Budget.entries (fun (D : ℕ) (i : Fin (Conjectures.Bsd.RadcomMegaC07C08.usize b D)) (j : Fin (Conjectures.Bsd.RadcomMegaC07C08.usize w D)) => Conjectures.Bsd.RadcomMegaC07C08.CohExt.kbEquiv.symm (PowerSeries.coeff i.val (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.taylor E P (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.band E Conjectures.Bsd.SeedEcTower.KB (Conjectures.Bsd.RadcomMegaC07C08.usize w D) j)))))) ∧ (∀ (E : Conjectures.Bsd.SeedEcTower.Curve) (P : E.Proj Conjectures.Bsd.SeedEcTower.KB) (n : ℕ) (c : Fin n → Conjectures.Bsd.SeedEcTower.KB) (d : Conjectures.Bsd.RadcomMegaC07C08.Bill) (b : Fin n → Conjectures.Bsd.RadcomMegaC07C08.Bill), (∀ j, 0 ≤ b j) → (∀ j, Conjectures.Bsd.RadcomMegaC07C08.Budget.Covers (b j) (Conjectures.Bsd.RadcomMegaC07C08.CohExt.kbEquiv.symm (c j))) → (∀ j, Conjectures.Bsd.RadcomMegaC07C08.Budget.Pays d (fun _ => {y | ∃ i : ℕ, Conjectures.Bsd.RadcomMegaC07C08.CohExt.kbEquiv.symm (PowerSeries.coeff i (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.taylor E P (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.band E Conjectures.Bsd.SeedEcTower.KB n j))) = y})) → Conjectures.Bsd.RadcomMegaC07C08.Budget.Pays (d + ∑ j, b j) (fun _ => {y | ∃ i : ℕ, Conjectures.Bsd.RadcomMegaC07C08.CohExt.kbEquiv.symm (PowerSeries.coeff i (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.taylor E P (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.bandSec E Conjectures.Bsd.SeedEcTower.KB n c))) = y}))) := by
  have coeff (E : Curve) (P : E.Proj KB) (n : ℕ) (c : Fin n → KB) (i : ℕ) :
      PowerSeries.coeff i (taylor E P (bandSec E KB n c)) =
        ∑ j, c j * PowerSeries.coeff i (taylor E P (band E KB n j)) := by
    let L : (E.X KB).Fn →ₗ[KB] PowerSeries KB :=
      ⟨⟨taylor E P, fun _ _ => rfl⟩,fun _ _ => rfl⟩
    change PowerSeries.coeff i (L (∑ j, c j • band E KB n j)) = _
    rw [map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul,PowerSeries.coeff_smul,smul_eq_mul]
    rfl
  refine ⟨coeff,?_,?_,?_,?_,?_,?_⟩
  · intro E P
    constructor
    · rintro ⟨F,hF,h⟩
      refine ⟨F,hF,fun n c hc i => ?_⟩
      rw [coeff]
      exact F.sum_mem (fun j _ => F.mul_mem (hc j) (h n j i))
    rintro ⟨F,hF,h⟩
    refine ⟨F,hF,fun n j i => ?_⟩
    have a := h n (fun k => if k = j then 1 else 0)
      (by intro k;split;exact F.one_mem;exact F.zero_mem) i
    simpa [coeff] using a
  · intro E P N
    let Z := (Σ n : Fin (N+1), Fin n.val × Fin (N+1))
    let f : Z → KB := fun t =>
      PowerSeries.coeff t.2.2.val (taylor E P (band E KB t.1.val t.2.1))
    have : Finite (Set.range f) := (Set.finite_range f).to_subtype
    refine ⟨IntermediateField.adjoin ℚ (Set.range f),
      IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x),?_⟩
    intro n hn j i hi
    exact IntermediateField.subset_adjoin ℚ _ ⟨⟨⟨n,by omega⟩,j,⟨i,by omega⟩⟩,rfl⟩
  · intro E P w b d
    constructor
    · intro h ε he
      filter_upwards [h ε he] with D a
      obtain ⟨e,hp,hl,q⟩ := a
      exact ⟨e,hp,hl,fun i j => q _ ⟨i,j,rfl⟩⟩
    intro h ε he
    filter_upwards [h ε he] with D a
    obtain ⟨e,hp,hl,q⟩ := a
    exact ⟨e,hp,hl,by rintro _ ⟨i,j,rfl⟩;exact q i j⟩
  · rintro E P w b ⟨d,hd⟩
    refine ⟨d,fun ε he => Filter.Eventually.of_forall fun D => ⟨0,le_rfl,?_,?_⟩⟩
    · rw [Bill.deg_zero];exact he.le
    rintro _ ⟨i,j,rfl⟩
    rw [add_zero]
    exact hd D i j
  · intro E P w b h
    refine ⟨0,W28JetPaysSupply.2.2.1 _ ?_⟩
    filter_upwards [h] with D a
    rintro _ ⟨i,j,rfl⟩
    exact a i j
  · intro E P n c d b hb hc hp
    obtain ⟨mono,sub,_,_,_,_,_,scale,plus,_⟩ := W28JetPaysSupply
    let f := fun j i => kbEquiv.symm (PowerSeries.coeff i (taylor E P (band E KB n j)))
    let term := fun j i => kbEquiv.symm (c j) * f j i
    let cost := d + ∑ j, b j
    have single (j : Fin n) : Budget.Pays cost (fun _ => {y | ∃ i : ℕ, term j i = y}) := by
      have t : d + b j ≤ cost := add_le_add_right (Finset.single_le_sum (fun i _ => hb i)
        (Finset.mem_univ j)) _
      apply mono (d+b j) _ _ (fun _ v => t v)
      apply sub _ _ _ _ (scale d (b j) _ _ (hb j) (hc j) (hp j))
      exact Filter.Eventually.of_forall fun _ _ ⟨i,h⟩ => ⟨f j i,⟨i,rfl⟩,h⟩
    have total (s : Finset (Fin n)) :
        Budget.Pays cost (fun _ => {y | ∃ i : ℕ, (∑ j ∈ s, term j i) = y}) := by
      induction s using Finset.induction_on with
      | empty =>
        intro ε h
        refine Filter.Eventually.of_forall (fun D => ⟨0,le_rfl,by rw [Bill.deg_zero];exact h.le,?_⟩)
        rintro _ ⟨i,rfl⟩ r v
        rw [Finset.sum_empty,map_zero]
        exact (Real.exp_pos _).le
      | @insert j s hj ih =>
        have p := plus _ _ _ _ (single j) ih
        rw [sup_idem] at p
        apply sub _ _ _ _ p
        refine Filter.Eventually.of_forall (fun D y hy => ?_)
        obtain ⟨i,rfl⟩ := hy
        exact ⟨term j i,⟨i,rfl⟩,∑ k ∈ s, term k i,⟨i,rfl⟩,(Finset.sum_insert hj).symm⟩
    apply sub _ _ _ _ (total Finset.univ)
    refine Filter.Eventually.of_forall fun _ y hy => ?_
    obtain ⟨i,rfl⟩ := hy
    refine ⟨i,?_⟩
    simp only [coeff,map_sum,map_mul,term,f]
