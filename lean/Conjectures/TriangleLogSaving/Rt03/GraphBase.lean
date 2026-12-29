import Conjectures.TriangleLogSaving.Rq10.Positive

open Finset
open scoped Classical
namespace RTThree

def Hit (g : ℕ → ℕ) (J : Finset ℕ) : Prop :=
  RQTenData.turn (RQTenData.sourceF false) g ∧
    RQTenPub.short g (RQTenPub.bSet ∪ J)

def Cover (W : Finset (Finset ℕ)) (n : ℕ) : Prop :=
  ∃ G : ℕ → ℕ → ℕ, ∀ J ∈ W, ∃ j ∈ range n, Hit (G j) J

def Pack (W : Finset (Finset ℕ)) (n : ℕ) : Prop :=
  ∃ A ∈ W.powerset, A.card = n ∧
    ∀ g : ℕ → ℕ, (A.filter (Hit g)).card ≤ 1

end RTThree
