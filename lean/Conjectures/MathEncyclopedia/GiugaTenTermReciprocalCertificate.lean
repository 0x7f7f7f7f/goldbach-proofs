import Mathlib

theorem Conjectures.MathEncyclopedia.GiugaTenTermReciprocalCertificate : ((∃ S : Finset ℕ, S.card = 10 ∧ (∀ x ∈ S, 1 < x) ∧ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → Nat.Coprime x y) ∧ (∑ x ∈ S, (x : ℚ)⁻¹) - (∏ x ∈ S, (x : ℚ))⁻¹ = 1)) := by
  refine ⟨{2,3,7,43,1807,3263443,10650056950807,113423713055421844361000443,12864938683278671740537145998360961546653259485195807,165506647324519964198468195444439180017513152706377497841851388766535868639572406808911988131737645185441},by decide,by decide,by decide,?_⟩
  norm_num [Finset.sum_insert,Finset.prod_insert]
