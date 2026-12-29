import Conjectures.TriangleLogSaving.Rt06.Reject

noncomputable section
namespace RT6
open Finset

abbrev Entry := Exchange × Bool × Bool

def Result (e : Exchange) (l r : Bool) : Prop :=
  attempt e (rowsOf 0) ∧
  (attempt e (rowsOf 1) ↔ l = true) ∧
  (attempt e (rowsOf 2) ↔ r = true) ∧
  ¬ attempt e (rowsOf 3)

def Good (ds : List Entry) := ∀ d ∈ ds, Result d.1 d.2.1 d.2.2

variable {e : Exchange} {l r : Bool}

lemma restrictTest {J K : Finset ℕ} (s : J ⊆ K) (h : attempt e K) : attempt e J := by
  obtain ⟨g,ht,m,valid,fees⟩ := h
  exact ⟨g,ht,m,valid,fun i hi => fees i (s hi)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma edgesLeft : rowsOf 0 ⊆ rowsOf 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma edgesRight : rowsOf 0 ⊆ rowsOf 2 := by decide +kernel

lemma leftBoth : rowsOf 1 ⊆ rowsOf 3 := Finset.subset_union_left
lemma rightBoth : rowsOf 2 ⊆ rowsOf 3 := Finset.subset_union_right

lemma bothGood (w₁ : attempt e (rowsOf 1)) (w₂ : attempt e (rowsOf 2)) (h : Sealed e 3) :
    Result e true true :=
  ⟨restrictTest edgesLeft w₁,⟨fun _ => rfl,fun _ => w₁⟩,
   ⟨fun _ => rfl,fun _ => w₂⟩,reject (by decide) h⟩

lemma onlyLeft (w₁ : attempt e (rowsOf 1)) (h₂ : Sealed e 2) :
    Result e true false := by
  have no := reject (by decide) h₂
  exact ⟨restrictTest edgesLeft w₁,⟨fun _ => rfl,fun _ => w₁⟩,
    ⟨fun h => (no h).elim,fun h => False.elim (Bool.false_ne_true h)⟩,
    fun h => no (restrictTest rightBoth h)⟩

lemma onlyRight (h₁ : Sealed e 1) (w₂ : attempt e (rowsOf 2)) :
    Result e false true := by
  have no := reject (by decide) h₁
  exact ⟨restrictTest edgesRight w₂,⟨fun h => (no h).elim,fun h => False.elim (Bool.false_ne_true h)⟩,
    ⟨fun _ => rfl,fun _ => w₂⟩,fun h => no (restrictTest leftBoth h)⟩

lemma neitherGood (w : attempt e (rowsOf 0)) (h₁ : Sealed e 1) (h₂ : Sealed e 2) :
    Result e false false := by
  have no₁ := reject (by decide) h₁
  have no₂ := reject (by decide) h₂
  exact ⟨w,⟨fun h => (no₁ h).elim,fun h => False.elim (Bool.false_ne_true h)⟩,
    ⟨fun h => (no₂ h).elim,fun h => False.elim (Bool.false_ne_true h)⟩,
    fun h => no₁ (restrictTest leftBoth h)⟩

theorem consGood {xs : List Entry} (a : Result e l r) (t : Good xs) :
    Good ((e,l,r) :: xs) := by
  intro d hd
  rcases List.mem_cons.mp hd with rfl|hd
  · exact a
  exact t _ hd

theorem appendGood {xs ys : List Entry} (a : Good xs) (t : Good ys) :
    Good (xs ++ ys) := by
  intro d hd
  exact (List.mem_append.mp hd).elim (a _) (t _)

theorem nilGood : Good [] := by simp [Good]

end RT6
end
