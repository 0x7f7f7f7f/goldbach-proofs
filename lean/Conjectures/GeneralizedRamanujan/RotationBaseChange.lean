import Mathlib
import Conjectures.GeneralizedRamanujan.EtaleLegDescent


open CategoryTheory
open ResearchSupport.Defs.Ramanujan.C3.LegGeometry
open ResearchSupport.Defs.Ramanujan.C3.GlobalShtuka

theorem Conjectures.GeneralizedRamanujan.RotationBaseChange : (by
  classical
  exact ∀ (k : Type) [Field k] [Fintype k] (A B : Type) [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] (f : A →ₐ[k] B) (X : CategoryTheory.Over (ResearchSupport.Defs.Ramanujan.C3.LegGeometry.base k)) (n : ℕ) (x : ResearchSupport.Defs.Ramanujan.C3.GlobalShtuka.Positions X A n) (I : Finset (Fin n)) (L : List (Finset (Fin n))), (I :: L).Pairwise Disjoint → (∀ i, ∃ J ∈ I :: L, i ∈ J) → let pull : ResearchSupport.Defs.Ramanujan.C3.GlobalShtuka.Positions X A n → ResearchSupport.Defs.Ramanujan.C3.GlobalShtuka.Positions X B n := fun z a => CategoryTheory.CategoryStruct.comp (ResearchSupport.Defs.Ramanujan.C3.LegGeometry.specOver f) (z a); pull (ResearchSupport.Defs.Ramanujan.C3.GlobalShtuka.shift x I) = ResearchSupport.Defs.Ramanujan.C3.GlobalShtuka.shift (pull x) I ∧ (L ++ [I]).map (ResearchSupport.Defs.Ramanujan.C3.GlobalShtuka.away (pull (ResearchSupport.Defs.Ramanujan.C3.GlobalShtuka.shift x I))) = L.map (ResearchSupport.Defs.Ramanujan.C3.GlobalShtuka.away (pull x)) ++ [(ResearchSupport.Defs.Ramanujan.C3.GlobalShtuka.away (pull x) I).pull (ResearchSupport.Defs.Ramanujan.C3.GlobalShtuka.frobenius X B)]) := by
  classical
  intro k _ _ A B _ _ _ _ f X n x I L hd _ pull
  have comm : specOver f ≫ arithmetic k A = arithmetic k B ≫ specOver f := by
    rw [show arithmetic k A = specOver (FiniteField.frobeniusAlgHom k A) from rfl,
      show arithmetic k B = specOver (FiniteField.frobeniusAlgHom k B) from rfl,
      spec_comp, spec_comp]
    apply congrArg specOver
    ext a
    simp
  have hs : pull (shift x I) = shift (pull x) I := by
    funext i
    by_cases hi : i ∈ I
    · simp only [pull,shift,if_pos hi]
      rw [← Category.assoc,comm,Category.assoc]
    · simp [pull,shift,hi]
  refine ⟨hs,?_⟩
  have hl : L.map (away (shift (pull x) I)) = L.map (away (pull x)) := by
    apply List.map_congr_left
    intro J hJ
    apply Window.ext
    intro Y y
    simp only [away]
    apply forall_congr'
    intro i
    apply forall_congr'
    intro hi
    have hn : i ∉ I := fun h => Finset.disjoint_left.mp ((List.pairwise_cons.mp hd).1 J hJ) h hi
    simp [shift,hn]
  rw [hs,List.map_append,hl,away_pull]
  rfl
