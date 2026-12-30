import Conjectures.CaccettaHaggkvist.LinearWedgeDenseFourTargetElimination.Flow
import Conjectures.CaccettaHaggkvist.LinearWedgeDenseFourTargetElimination.Cascade


noncomputable section
open Finset
open scoped Classical
namespace FourD
variable {V : Type} [Fintype V] {D : V → V → Prop} {q r T H K : ℕ}
  {M : Finset (Finset V)} {w : Finset V → ℕ → Option (Finset V)}

theorem edge {F E G : Finset V} {a b : ℕ}
    (hv : validWit D M w)
    (bE : (extOut D E).card < r)
    (h : presc D w T F E a) (k : presc D w T E G b) :
    ∀ x ∈ S D F a, row D x ⊆ S D F a ∪ S D E b ∧ (row D x \ S D F a).card < r := by
  intro x hx
  have he : extOut D E ⊆ S D E b := by
    intro z hz
    exact mem_filter.mpr ⟨mem_univ _,0,k.1,z,hz,fun _ => z,rfl,rfl,by simp⟩
  have m := outgoing hv h x hx
  refine ⟨m.trans (union_subset_union (Subset.refl _) he), lt_of_le_of_lt (card_le_card ?_) bE⟩
  exact fun y hy => (mem_union.mp (m (mem_sdiff.mp hy).1)).resolve_left (mem_sdiff.mp hy).2

theorem circle (R : rules D M w T q) (ht : 1 ≤ T) (hk : T+K ≤ q)
    {O A B C E : Finset V} {p₁ p₂ p₃ p₄ : ℕ}
    (ha : A ∈ M) (hb : B ∈ M) (hc : C ∈ M) (he : E ∈ M)
    (xab : A ≠ B) (xac : A ≠ C) (xae : A ≠ E)
    (xbc : B ≠ C) (xbe : B ≠ E) (xce : C ≠ E)
    (l : presc D w T O A p₁) (m : presc D w T O B p₂)
    (n : presc D w T O C p₃) (o : presc D w T O E p₄)
    (u : p₁ < p₂) (v : p₂+K+1 < p₃) (z : p₃ < p₄)
    (com : ∀ F ∈ [A,B,C,E], ∀ G ∈ [A,B,C,E], F ≠ G →
      (∃ t, presc D w T F G t) ∨ (∃ t, presc D w T G F t ∧ t ≤ K+1)) :
    ∃ a b c d, presc D w T A B a ∧ presc D w T B C b ∧ presc D w T C E c ∧
       presc D w T E A d ∧ a+b ≤ T ∧ b+c ≤ T ∧ c+d ≤ T ∧ d+a ≤ T ∧ q < a+b+c+d := by
  have ab := forced R hk ha hb l m u (com _ (by simp) _ (by simp) xab)
  have bc := forced R hk hb hc m n (by omega) (com _ (by simp) _ (by simp) xbc)
  have ce := forced R hk hc he n o z (com _ (by simp) _ (by simp) xce)
  obtain ⟨d,ea⟩ := backward R he l o (by omega) (com _ (by simp) _ (by simp) xae.symm)
  obtain ⟨j,ca⟩ := backward R hc l n (by omega) (com _ (by simp) _ (by simp) xac.symm)
  obtain ⟨i,eb⟩ := backward R he m o (by omega) (com _ (by simp) _ (by simp) xbe.symm)
  have h1 := R.2.2.2 ha he (suffix R l o (by omega)) (R.2.1 ea)
  have h2 := R.2.2.2 ha hc (suffix R l n (by omega)) (R.2.1 ca)
  have h3 := R.2.2.2 hb he (suffix R m o (by omega)) (R.2.1 eb)
  have hp := o.2.1
  have ha' := l.1
  have hj := ca.2.1
  have hi := eb.2.1
  have hd := ea.2.1
  have hj' : j - (p₄-p₃) = d := unique (R.1 A ha) (suffix R ce ca (by omega)) (R.2.1 ea)
  have lt : d < i := by
    rcases lt_trichotomy d i with e | e | e
    · exact e
    · subst i
      exact (xab (Option.some.inj (ea.2.2.symm.trans eb.2.2))).elim
    · have := R.2.2.2 ha hb (R.2.1 ab) (suffix R eb ea e)
      omega
  have hi' : i - d = p₂-p₁ := unique (R.1 B hb) (suffix R ea eb lt) (R.2.1 ab)
  exact ⟨_, _, _, _, ab,bc,ce,ea, by omega, by omega, by omega, by omega, by omega⟩
