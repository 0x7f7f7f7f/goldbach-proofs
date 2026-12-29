import Conjectures.LanglandsBridges.ExceptionalCoadjointIntegralPositions.IPFinish
import Conjectures.LanglandsBridges.ExceptionalCoadjointIntegralPositions.IPDetection
import Conjectures.LanglandsBridges.ExceptionalCoadjointIntegralPositions.IPSeparation

/-!
Liu Jihao, Theorem 27.6 (2)–(4), in the coordinates of the problem.
The proof separates root words at an arbitrary node cut, then uses
the minimum weighted valuation and a Cartan projection test.
Community results used under Apache-2.0 from Goldbach Proofs include
blhqqqqq's E8IntegralCartanObstruction and root table in
ExceptionalCoadjointOrbit.EBlocks, wcwishson's E8IntegralHistoryDistance
operators, and uctpexx-hs's LatticeCosetBoxCount.
-/

theorem Conjectures.LanglandsBridges.ExceptionalCoadjointIntegralPositions : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 2]
      (n : ℕ) (adj : Bool), 6 ≤ n → n ≤ 8 → (adj = true → n = 7) →
      let R := PowerSeries k
      let T : R := PowerSeries.X
      let N := Fin 8
      let D := N → ℤ
      let V := N → ℕ
      let rootsys := Finset.univ.filter (fun i : Fin 8 => i.val < n)
      let J0 : Finset N := {0,1,2,4}
      let S0 : Finset N := {1,4,6}
      let F0 : Finset N := {0,1,2,4,5,6}
      let L0 := insert (3 : N) F0
      let Q0 := insert (7 : N) F0
      ∀ I : Finset N, I ⊆ rootsys →
        (I = ∅ ∨ I = J0 ∨
         (n = 7 ∧ (I = F0 ∨ I = L0 ∨ (adj = false ∧ (I = S0 ∨ I = S0 ∪ J0)))) ∨
         (n = 8 ∧ (I = F0 ∨ I = Q0 ∨ I = L0 ∨ I = rootsys))) →
      let J := rootsys \ I
      let H : ℕ := if n = 6 then 12 else if n = 7 then 18 else 30
      let e : N → D := fun i j => if i = j then 1 else 0
      let vec := fun a : ℕ => fun i : N => Int.ofNat (a / 10 ^ (7-i.val) % 10)
      let C : D → D := fun r =>
        ![2*r 0-r 1-r 2-r 4, 2*r 1-r 0, 2*r 2-r 0-r 3, 2*r 3-r 2,
          2*r 4-r 0-r 5, 2*r 5-r 4-r 6, 2*r 6-r 5-r 7, 2*r 7-r 6]
      let supp := fun r : D => ∀ i, i ∉ rootsys → r i = 0
      ∀ pos : D → Prop, pos = (fun r => supp r ∧ (∀ i, 0 ≤ r i) ∧
        (∑ i, r i * C r i) = 2) →
      let inside := fun r : D => ∀ i ∈ J, r i = 0
      let top := fun r : D => pos r ∧ inside r ∧
        ∀ s, pos s → inside s → r ≤ s → s = r
      let rows := (D → R) × (N → R)
      let init : D → R := fun s => if ∃ i ∈ rootsys, s = -e i then 1 else 0
      ∀ A : rows, (∀ s, pos s ∨ pos (-s) → T ∣ A.1 s - init s) →
        (∀ i ∈ rootsys, T ∣ A.2 i) →
        (∀ s, pos s → ¬ inside s → A.1 s = 0) →
        (∀ s, top s → PowerSeries.coeff 1 (A.1 s) ≠ 0) →
      let word := List (D × R)
      let good := fun w : word => ∀ g ∈ w, pos g.1 ∧ T ∣ g.2
      ∀ act : rows → (D × R) → rows, act = (fun f g =>
        let r := g.1
        let z := g.2
        (fun s => f.1 s +
          (if pos (s-r) ∨ pos (r-s) then z * f.1 (s-r) else 0) +
          (if s = r then z * (∑ i, (r i : R) * f.2 i) + z ^ 2 * f.1 (-r) else 0),
         fun i => f.2 i + (C r i : R) * z * f.1 (-r))) →
      ∀ (p : ℕ) (hp : p ≠ 0) (v : word), good v →
        (v.map Prod.fst).Nodup → (∀ g ∈ v, inside g.1) →
        (∀ i ∈ I, ∃ g ∈ v, g.1 i ≠ 0 ∧ ¬ T ^ p ∣ g.2) →
      let expand : R → R := fun f => PowerSeries.expand p hp f
      let B := v.foldl act (fun r => expand (A.1 r), fun i => expand (A.2 i))
      (∀ r, pos r → B.1 r = 0) → (∀ i ∈ rootsys, B.2 i = 0) →
      let grade : V → D → ℕ := fun d r => ∑ i, d i * (r i).toNat
      let valid := fun d : V => ∀ i, i ∉ rootsys → d i = 0
      ∀ feasible : V → Prop, feasible = (fun d =>
        ∃ w : word, good w ∧ ∀ r, pos r → T ^ grade d r ∣ (w.foldl act A).1 r) →
      let small := fun d : V => ∀ r, top r → grade d r ≤ 1
      let lat : D → Prop := fun x => adj = true ∨
        ∃ y : D, supp y ∧ ∀ i ∈ rootsys, C y i = x i
      let cast : V → D := fun d i => (d i : ℤ)
      let box := fun m : ℕ => Nat.card {x : N → Fin (m+1) //
        let d : V := fun i => (x i).val
        valid d ∧ lat (cast d) ∧ feasible d}
      let num := Nat.card {x : N → Fin 2 //
        let d : V := fun i => (x i).val
        (∀ i, i ∉ I → d i = 0) ∧ small d ∧
        ∃ y : D, supp y ∧ lat y ∧ ∀ i ∈ I, y i = cast d i}
      let idx : ℕ := if ∀ j ∈ J, lat (e j) then 1 else if n = 6 then 3 else 2
      let slice := (∀ i ∈ rootsys, A.2 i = 0) ∧ ∃ c b : R, T ∣ c ∧ T ∣ b ∧
        ∀ r, pos r ∨ pos (-r) → A.1 r = init r +
          (if r = vec 21101000 then c else 0) + (if r = vec 21102210 then b else 0)
      let list : List ℕ := if n = 6 then [21101000, 11101100, 11111000]
        else if n = 7 then [21102210, 21112110, 21211110] else [42323210, 42313211]
      (∀ d, valid d → (small d → feasible d) ∧
        ((∀ j ∈ J, H < d j) → (feasible d ↔ small d))) ∧
      (0 < J.card → ∃ K : ℕ, ∀ m : ℕ,
        |(idx : ℤ) * (box m : ℤ) - (num : ℤ) * ((m : ℤ) + 1) ^ J.card| ≤
          (K : ℤ) * ((m : ℤ) + 1) ^ (J.card - 1)) ∧
      (∀ d, valid d → lat (cast d) →
        (I = ∅ → feasible d) ∧
        ((if n = 6 then I = J0 else if n = 7 then I = F0 else I = L0) →
          (adj = true → slice) →
          (feasible d ↔ ∃ r ∈ list, grade d (vec r) ≤ 1)))) := by
  classical
  intro k _ _ _ n adj h6 h8 _ R T N D V rootsys J0 S0 F0 L0 Q0 I hI _ J H e vec C supp pos hpos
  change pos = IP.pos n at hpos
  subst pos
  intro inside top rows init A red tor out lead word good act hact
  change act = IP.act n at hact
  subst act
  intro p hp v ok unique levi active expand B pos_zero tor_zero grade valid feasible hfeas
  change feasible = IP.feasible n A at hfeas
  subst feasible
  intro small lat cast box num idx slice list
  have hidx : idx = IP.idx n adj I := by
    have hi : (∀ j ∈ J, lat (e j)) ↔ (∀ j ∈ IP.J n I, IP.lat n adj (IP.e j)) := Iff.rfl
    by_cases hy : ∀ j ∈ J, lat (e j)
    · exact (ite_eq_left hy).trans (ite_eq_left (hi.mp hy)).symm
    · exact (ite_eq_right hy).trans (ite_eq_right (mt hi.mpr hy)).symm
  rw [hidx]
  have ha : IP.Start n I A := ⟨red,tor,out,lead⟩
  have hv : IP.Adapted n I A p hp v := ⟨ok,unique,levi,active,pos_zero,tor_zero⟩
  refine IP.conclude n adj h6 h8 I hI A ha ?_ ?_
  · rintro d _ hd ⟨w,hw,hdiv⟩
    exact IP.small_of_drop ha hv hw hdiv (IP.drops_high h6 h8 ha hv hw hdiv hd)
  · rintro d _ ⟨w,hw,hdiv⟩ i hi
    by_contra! h
    have high : ∀ j ∈ ({i} : Finset IP.N), IP.H n < d j := by simpa using h
    have drop := IP.drops_high h6 h8 ha hv hw hdiv high
    obtain ⟨g,hg,hne,hbad⟩ := hv.active _ hi
    exact hbad (IP.no_active hp hv.ok hv.unique hw drop g hg ⟨i,Finset.mem_singleton_self _,hne⟩)
