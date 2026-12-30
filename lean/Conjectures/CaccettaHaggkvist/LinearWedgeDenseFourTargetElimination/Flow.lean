import Conjectures.CaccettaHaggkvist.LinearWedgeDenseFourTargetElimination.Defs

noncomputable section
open Finset
open scoped Classical
namespace FourD
variable {V : Type} [Fintype V] {D : V → V → Prop} {q r T H K : ℕ}
  {M : Finset (Finset V)} {w : Finset V → ℕ → Option (Finset V)}

def hit (D : V → V → Prop) (F G : Finset V) (a : ℕ) : Prop :=
  1 ≤ a ∧ ∀ x ∈ G, x ∈ S D F a ∧ x ∉ S D F (a-1)

def rules (D : V → V → Prop) (M : Finset (Finset V))
    (w : Finset V → ℕ → Option (Finset V)) (T q : ℕ) : Prop :=
  (∀ F ∈ M, F.Nonempty) ∧
  (∀ {F E a}, presc D w T F E a → hit D F E a) ∧
  (∀ {F E a}, presc D w T F E a → ∀ d, S D F (a+d) = S D F a ∪ S D E d) ∧
  (∀ {F E}, F ∈ M → E ∈ M → ∀ {a b}, hit D F E a → hit D E F b → q < a + b)

variable {F E G : Finset V} {a b c : ℕ}

private theorem smaller (D : V → V → Prop) (F : Finset V) {a b : ℕ} (h : a ≤ b) :
    S D F a ⊆ S D F b := by
  intro x hx
  obtain ⟨_,t,ht,w⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem_univ _, t, lt_of_lt_of_le ht h, w⟩

theorem unique (h : E.Nonempty) (l : hit D F E a) (r : hit D F E b) : a = b := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨u,v⟩ := l.2 x hx
  obtain ⟨i,j⟩ := r.2 x hx
  rcases lt_trichotomy a b with m | m | m
  · exact (j (smaller D F (by omega : a ≤ b-1) u)).elim
  · exact m
  · exact (v (smaller D F (by omega : b ≤ a-1) i)).elim

theorem suffix (R : rules D M w T q) (l : presc D w T F E a) (r : presc D w T F G b)
    (h : a < b) : hit D E G (b-a) := by
  refine ⟨by omega, fun x hx => ?_⟩
  obtain ⟨u,v⟩ := (R.2.1 r).2 x hx
  have s := R.2.2.1 l (b-a)
  rw [Nat.add_sub_of_le h.le] at s
  rw [s] at u
  refine ⟨(mem_union.mp u).resolve_left (fun i => v (smaller D F (by omega : a ≤ b-1) i)), fun i => ?_⟩
  apply v
  have t := R.2.2.1 l (b-a-1)
  rw [show a+(b-a-1) = b-1 by omega] at t
  rw [t]
  exact mem_union_right _ i

theorem forced (R : rules D M w T q) (hK : T+K ≤ q)
    (e : E ∈ M) (g : G ∈ M) (l : presc D w T F E a) (r : presc D w T F G b)
    (h : a < b)
    (com : (∃ c, presc D w T E G c) ∨ (∃ c, presc D w T G E c ∧ c ≤ K+1)) :
    presc D w T E G (b-a) := by
  have s := suffix R l r h
  rcases com with ⟨c,u⟩|⟨c,u,v⟩
  · rwa [unique (R.1 G g) s (R.2.1 u)]
  · have := R.2.2.2 e g s (R.2.1 u)
    have := l.1
    have := r.2.1
    omega

theorem backward (R : rules D M w T q)
    (g : G ∈ M) (l : presc D w T F E a) (r : presc D w T F G b)
    (h : a+K+1 < b)
    (com : (∃ c, presc D w T G E c) ∨ (∃ c, presc D w T E G c ∧ c ≤ K+1)) :
    ∃ c, presc D w T G E c := by
  exact com.resolve_right (by
    rintro ⟨c,u,v⟩
    have eq := unique (R.1 G g) (suffix R l r (by omega)) (R.2.1 u)
    omega)
