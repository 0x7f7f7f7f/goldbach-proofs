import Conjectures.TriangleLogSaving.Er04.Walk
import Conjectures.TriangleLogSaving.Er04.Bound
import Mathlib.Tactic.Choose

/-!
Keep each original cycle whose cofactor signatures are stable. A discarded
cycle provides an unstable edge, with no reuse between cycles. The two signs
along the walk give the coprimality needed to count these edges. A minimal
new divisor is a large prime, a crossing prime square, or the product of
the two old prime labels. All three costs are small uniformly in the packing.
-/

theorem Conjectures.TriangleLogSaving.Er04 : (open scoped Classical in
∀ B ε : ℝ, 1 ≤ B → 0 < ε → ∃ α : ℝ, 0 < α ∧ α < 1 ∧
 ∃ N : ℕ, 4 ≤ N ∧ ∀ n : ℕ, N ≤ n → Even n →
let L := 1 + Real.log n
let m := ⌊(n:ℝ)/L^12⌋₊
let J := Finset.Icc 1 n
let E := ((J ×ˢ J) ×ˢ (J ×ˢ J)).filter fun e =>
  let a := e.1.1
  let b := e.1.2
  let p := e.2.1
  let q := e.2.2
  a*p+b*q = n ∧ p ≠ q ∧ p.Prime ∧ q.Prime ∧ n < p^2 ∧ n < q^2 ∧
  m < a*p ∧ a*p+m < n ∧ n < a^4 ∧ b^3 ≤ n ∧
  (a:ℝ)*Real.exp (L^(3/50:ℝ)) < b
let c := fun a : ℕ => -(∑ d ∈ (Finset.Icc 1 a).filter (fun d => d ∣ a ∧ d^16 ≤ n),
  (ArithmeticFunction.moebius d : ℝ))
let sig := fun u : ℕ => (Finset.Icc 1 n).filter fun d => d^16 ≤ n ∧ d ∣ u
let sr := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => (e.2.1, sig e.1.1)
let sc := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => (e.2.2, sig e.1.2)
let pos := fun x : ℕ => c x = 1 ∧ ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ sig x = {1,u,v}
let neg := fun x : ℕ => c x = -1 ∧ sig x = {1}
let allowed := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => e ∈ E ∧ Odd e.1.1 ∧ Odd e.1.2 ∧
 (pos e.1.1 ∨ neg e.1.1) ∧ (pos e.1.2 ∨ neg e.1.2)
let T := ((Finset.Icc 1 n).filter fun j => j^16 ≤ n).card
let σ : ℝ := ∏ l ∈ (Finset.Icc 3 T).filter (fun l => l.Prime ∧ l ∣ n),
 ((l:ℝ)-1)/((l:ℝ)-2)
let walk12 := fun r : (Fin 12 → ((ℕ × ℕ) × (ℕ × ℕ))) =>
 ∀ i : Fin 12, allowed (r i) ∧
  (if i.val % 4 = 0 ∨ i.val % 4 = 3 then pos (r i).1.1 else neg (r i).1.1) ∧
  (if i.val % 4 < 2 then pos (r i).1.2 else neg (r i).1.2) ∧
  (if i.val % 2 = 0 then sc (r i) = sc (r (i+1)) else sr (r i) = sr (r (i+1)))
let ring12 := fun r : (Fin 12 → ((ℕ × ℕ) × (ℕ × ℕ))) => walk12 r ∧
 Function.Injective (fun j : Fin 6 => sr (r ⟨2*j.val, by omega⟩)) ∧
 Function.Injective (fun j : Fin 6 => sc (r ⟨2*j.val, by omega⟩))
let edges12 := fun r : (Fin 12 → ((ℕ × ℕ) × (ℕ × ℕ))) => Finset.univ.image r
let pack12 := fun R : Finset (Fin 12 → ((ℕ × ℕ) × (ℕ × ℕ))) =>
 (∀ r ∈ R, ring12 r) ∧ ∀ r ∈ R, ∀ t ∈ R, r ≠ t → Disjoint (edges12 r) (edges12 t)
σ ≤ B → ∀ R, pack12 R →
 let stable := fun x : ℕ => ∀ d : ℕ, 1 ≤ d → (d:ℝ) ≤ (T:ℝ)^(1+α) → d ∣ x → d ∈ sig x
 ∃ A, A ⊆ R ∧ ((R \ A).card:ℝ) ≤ ε*n/L^2 ∧
  ∀ r ∈ A, ∀ i : Fin 12, stable (r i).1.1 ∧ stable (r i).1.2) := by
  classical
  intro B ε hB hε
  obtain ⟨α,hα,hα',N,hN,h⟩ := ER4.unstable_bound B ε hB hε
  refine ⟨α,hα,hα',N,hN,?_⟩
  intro n hn _ L m J E c sig sr sc pos neg allowed T σ walk12 ring12 edges12 pack12 hs R hR stable
  let A := R.filter fun r => ∀ i, stable (r i).1.1 ∧ stable (r i).1.2
  refine ⟨A,Finset.filter_subset _ _,?_,fun _ hr => (Finset.mem_filter.mp hr).2⟩
  have bad : ∀ r ∈ R \ A, ∃ i : Fin 12, ¬ (stable (r i).1.1 ∧ stable (r i).1.2) := by
    intro r hr
    obtain ⟨hrR,hrA⟩ := Finset.mem_sdiff.mp hr
    exact not_forall.mp (fun ha => hrA (Finset.mem_filter.mpr ⟨hrR,ha⟩))
  choose! f hf using bad
  let edge := fun r : Fin 12 → ER4.Edge => r (f r)
  have member (r : Fin 12 → ER4.Edge) : edge r ∈ edges12 r :=
    Finset.mem_image_of_mem r (Finset.mem_univ (f r))
  have hinj : Set.InjOn edge (↑(R \ A) : Set (Fin 12 → ER4.Edge)) := by
    intro r hr t ht he
    by_contra hne
    have hdis := hR.2 r (Finset.mem_sdiff.mp hr).1 t (Finset.mem_sdiff.mp ht).1 hne
    exact Finset.disjoint_left.mp hdis (member r) (he.symm ▸ member t)
  rw [← Finset.card_image_of_injOn hinj]
  apply h n hn hs
  · intro e he
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp he
    exact ER4.walk_fit n r (hR.1 r (Finset.mem_sdiff.mp hr).1).1 (f r)
  · intro e he
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp he
    exact hf r hr
