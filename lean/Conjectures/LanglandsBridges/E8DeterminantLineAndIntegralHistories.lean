import Mathlib

namespace EHist
abbrev D := Fin 8 → ℤ
def B := fun x y : D => (∑ i, x i * y i) -
        (x 0 * (y 1 + y 2 + y 4) + x 2 * y 3 + x 4 * y 5 + x 5 * y 6 + x 6 * y 7)
def pair := fun x y : D => B x y + B y x
def e := fun (i j : Fin 8) => if i = j then (1 : ℤ) else 0
def θ : D := ![6,3,4,2,5,4,3,2]
def η : D := ![4,2,3,2,3,2,1,0]
def θ₆ : D := ![3,2,2,1,2,1,0,0]
def ν := θ + η
def μ : D := ![12,6,8,4,10,8,6,3]


def roots (i : Fin 240) : D :=
  (![![![-6,-3,-4,-2,-5,-4,-3,-2],![-6,-3,-4,-2,-5,-4,-3,-1],![-6,-3,-4,-2,-5,-4,-2,-1],![-6,-3,-4,-2,-5,-3,-2,-1],![-6,-3,-4,-2,-4,-3,-2,-1],![-5,-3,-4,-2,-4,-3,-2,-1],![-5,-3,-3,-2,-4,-3,-2,-1],![-5,-3,-3,-1,-4,-3,-2,-1],![-5,-2,-4,-2,-4,-3,-2,-1],![-5,-2,-3,-2,-4,-3,-2,-1],![-5,-2,-3,-1,-4,-3,-2,-1],![-4,-2,-3,-2,-4,-3,-2,-1],![-4,-2,-3,-2,-3,-3,-2,-1],![-4,-2,-3,-2,-3,-2,-2,-1],![-4,-2,-3,-2,-3,-2,-1,-1],![-4,-2,-3,-2,-3,-2,-1,0]],
     ![![-4,-2,-3,-1,-4,-3,-2,-1],![-4,-2,-3,-1,-3,-3,-2,-1],![-4,-2,-3,-1,-3,-2,-2,-1],![-4,-2,-3,-1,-3,-2,-1,-1],![-4,-2,-3,-1,-3,-2,-1,0],![-4,-2,-2,-1,-4,-3,-2,-1],![-4,-2,-2,-1,-3,-3,-2,-1],![-4,-2,-2,-1,-3,-2,-2,-1],![-4,-2,-2,-1,-3,-2,-1,-1],![-4,-2,-2,-1,-3,-2,-1,0],![-3,-2,-2,-1,-3,-3,-2,-1],![-3,-2,-2,-1,-3,-2,-2,-1],![-3,-2,-2,-1,-3,-2,-1,-1],![-3,-2,-2,-1,-3,-2,-1,0],![-3,-2,-2,-1,-2,-2,-2,-1],![-3,-2,-2,-1,-2,-2,-1,-1]],
     ![![-3,-2,-2,-1,-2,-2,-1,0],![-3,-2,-2,-1,-2,-1,-1,-1],![-3,-2,-2,-1,-2,-1,-1,0],![-3,-2,-2,-1,-2,-1,0,0],![-3,-1,-2,-1,-3,-3,-2,-1],![-3,-1,-2,-1,-3,-2,-2,-1],![-3,-1,-2,-1,-3,-2,-1,-1],![-3,-1,-2,-1,-3,-2,-1,0],![-3,-1,-2,-1,-2,-2,-2,-1],![-3,-1,-2,-1,-2,-2,-1,-1],![-3,-1,-2,-1,-2,-2,-1,0],![-3,-1,-2,-1,-2,-1,-1,-1],![-3,-1,-2,-1,-2,-1,-1,0],![-3,-1,-2,-1,-2,-1,0,0],![-2,-1,-2,-1,-2,-2,-2,-1],![-2,-1,-2,-1,-2,-2,-1,-1]],
     ![![-2,-1,-2,-1,-2,-2,-1,0],![-2,-1,-2,-1,-2,-1,-1,-1],![-2,-1,-2,-1,-2,-1,-1,0],![-2,-1,-2,-1,-2,-1,0,0],![-2,-1,-2,-1,-1,-1,-1,-1],![-2,-1,-2,-1,-1,-1,-1,0],![-2,-1,-2,-1,-1,-1,0,0],![-2,-1,-2,-1,-1,0,0,0],![-2,-1,-1,-1,-2,-2,-2,-1],![-2,-1,-1,-1,-2,-2,-1,-1],![-2,-1,-1,-1,-2,-2,-1,0],![-2,-1,-1,-1,-2,-1,-1,-1],![-2,-1,-1,-1,-2,-1,-1,0],![-2,-1,-1,-1,-2,-1,0,0],![-2,-1,-1,-1,-1,-1,-1,-1],![-2,-1,-1,-1,-1,-1,-1,0]],
     ![![-2,-1,-1,-1,-1,-1,0,0],![-2,-1,-1,-1,-1,0,0,0],![-2,-1,-1,0,-2,-2,-2,-1],![-2,-1,-1,0,-2,-2,-1,-1],![-2,-1,-1,0,-2,-2,-1,0],![-2,-1,-1,0,-2,-1,-1,-1],![-2,-1,-1,0,-2,-1,-1,0],![-2,-1,-1,0,-2,-1,0,0],![-2,-1,-1,0,-1,-1,-1,-1],![-2,-1,-1,0,-1,-1,-1,0],![-2,-1,-1,0,-1,-1,0,0],![-2,-1,-1,0,-1,0,0,0],![-1,-1,-1,-1,-1,-1,-1,-1],![-1,-1,-1,-1,-1,-1,-1,0],![-1,-1,-1,-1,-1,-1,0,0],![-1,-1,-1,-1,-1,0,0,0]],
     ![![-1,-1,-1,-1,0,0,0,0],![-1,-1,-1,0,-1,-1,-1,-1],![-1,-1,-1,0,-1,-1,-1,0],![-1,-1,-1,0,-1,-1,0,0],![-1,-1,-1,0,-1,0,0,0],![-1,-1,-1,0,0,0,0,0],![-1,-1,0,0,-1,-1,-1,-1],![-1,-1,0,0,-1,-1,-1,0],![-1,-1,0,0,-1,-1,0,0],![-1,-1,0,0,-1,0,0,0],![-1,-1,0,0,0,0,0,0],![-1,0,-1,-1,-1,-1,-1,-1],![-1,0,-1,-1,-1,-1,-1,0],![-1,0,-1,-1,-1,-1,0,0],![-1,0,-1,-1,-1,0,0,0],![-1,0,-1,-1,0,0,0,0]],
     ![![-1,0,-1,0,-1,-1,-1,-1],![-1,0,-1,0,-1,-1,-1,0],![-1,0,-1,0,-1,-1,0,0],![-1,0,-1,0,-1,0,0,0],![-1,0,-1,0,0,0,0,0],![-1,0,0,0,-1,-1,-1,-1],![-1,0,0,0,-1,-1,-1,0],![-1,0,0,0,-1,-1,0,0],![-1,0,0,0,-1,0,0,0],![-1,0,0,0,0,0,0,0],![0,-1,0,0,0,0,0,0],![0,0,-1,-1,0,0,0,0],![0,0,-1,0,0,0,0,0],![0,0,0,-1,0,0,0,0],![0,0,0,0,-1,-1,-1,-1],![0,0,0,0,-1,-1,-1,0]],
     ![![0,0,0,0,-1,-1,0,0],![0,0,0,0,-1,0,0,0],![0,0,0,0,0,-1,-1,-1],![0,0,0,0,0,-1,-1,0],![0,0,0,0,0,-1,0,0],![0,0,0,0,0,0,-1,-1],![0,0,0,0,0,0,-1,0],![0,0,0,0,0,0,0,-1],![0,0,0,0,0,0,0,1],![0,0,0,0,0,0,1,0],![0,0,0,0,0,0,1,1],![0,0,0,0,0,1,0,0],![0,0,0,0,0,1,1,0],![0,0,0,0,0,1,1,1],![0,0,0,0,1,0,0,0],![0,0,0,0,1,1,0,0]],
     ![![0,0,0,0,1,1,1,0],![0,0,0,0,1,1,1,1],![0,0,0,1,0,0,0,0],![0,0,1,0,0,0,0,0],![0,0,1,1,0,0,0,0],![0,1,0,0,0,0,0,0],![1,0,0,0,0,0,0,0],![1,0,0,0,1,0,0,0],![1,0,0,0,1,1,0,0],![1,0,0,0,1,1,1,0],![1,0,0,0,1,1,1,1],![1,0,1,0,0,0,0,0],![1,0,1,0,1,0,0,0],![1,0,1,0,1,1,0,0],![1,0,1,0,1,1,1,0],![1,0,1,0,1,1,1,1]],
     ![![1,0,1,1,0,0,0,0],![1,0,1,1,1,0,0,0],![1,0,1,1,1,1,0,0],![1,0,1,1,1,1,1,0],![1,0,1,1,1,1,1,1],![1,1,0,0,0,0,0,0],![1,1,0,0,1,0,0,0],![1,1,0,0,1,1,0,0],![1,1,0,0,1,1,1,0],![1,1,0,0,1,1,1,1],![1,1,1,0,0,0,0,0],![1,1,1,0,1,0,0,0],![1,1,1,0,1,1,0,0],![1,1,1,0,1,1,1,0],![1,1,1,0,1,1,1,1],![1,1,1,1,0,0,0,0]],
     ![![1,1,1,1,1,0,0,0],![1,1,1,1,1,1,0,0],![1,1,1,1,1,1,1,0],![1,1,1,1,1,1,1,1],![2,1,1,0,1,0,0,0],![2,1,1,0,1,1,0,0],![2,1,1,0,1,1,1,0],![2,1,1,0,1,1,1,1],![2,1,1,0,2,1,0,0],![2,1,1,0,2,1,1,0],![2,1,1,0,2,1,1,1],![2,1,1,0,2,2,1,0],![2,1,1,0,2,2,1,1],![2,1,1,0,2,2,2,1],![2,1,1,1,1,0,0,0],![2,1,1,1,1,1,0,0]],
     ![![2,1,1,1,1,1,1,0],![2,1,1,1,1,1,1,1],![2,1,1,1,2,1,0,0],![2,1,1,1,2,1,1,0],![2,1,1,1,2,1,1,1],![2,1,1,1,2,2,1,0],![2,1,1,1,2,2,1,1],![2,1,1,1,2,2,2,1],![2,1,2,1,1,0,0,0],![2,1,2,1,1,1,0,0],![2,1,2,1,1,1,1,0],![2,1,2,1,1,1,1,1],![2,1,2,1,2,1,0,0],![2,1,2,1,2,1,1,0],![2,1,2,1,2,1,1,1],![2,1,2,1,2,2,1,0]],
     ![![2,1,2,1,2,2,1,1],![2,1,2,1,2,2,2,1],![3,1,2,1,2,1,0,0],![3,1,2,1,2,1,1,0],![3,1,2,1,2,1,1,1],![3,1,2,1,2,2,1,0],![3,1,2,1,2,2,1,1],![3,1,2,1,2,2,2,1],![3,1,2,1,3,2,1,0],![3,1,2,1,3,2,1,1],![3,1,2,1,3,2,2,1],![3,1,2,1,3,3,2,1],![3,2,2,1,2,1,0,0],![3,2,2,1,2,1,1,0],![3,2,2,1,2,1,1,1],![3,2,2,1,2,2,1,0]],
     ![![3,2,2,1,2,2,1,1],![3,2,2,1,2,2,2,1],![3,2,2,1,3,2,1,0],![3,2,2,1,3,2,1,1],![3,2,2,1,3,2,2,1],![3,2,2,1,3,3,2,1],![4,2,2,1,3,2,1,0],![4,2,2,1,3,2,1,1],![4,2,2,1,3,2,2,1],![4,2,2,1,3,3,2,1],![4,2,2,1,4,3,2,1],![4,2,3,1,3,2,1,0],![4,2,3,1,3,2,1,1],![4,2,3,1,3,2,2,1],![4,2,3,1,3,3,2,1],![4,2,3,1,4,3,2,1]],
     ![![4,2,3,2,3,2,1,0],![4,2,3,2,3,2,1,1],![4,2,3,2,3,2,2,1],![4,2,3,2,3,3,2,1],![4,2,3,2,4,3,2,1],![5,2,3,1,4,3,2,1],![5,2,3,2,4,3,2,1],![5,2,4,2,4,3,2,1],![5,3,3,1,4,3,2,1],![5,3,3,2,4,3,2,1],![5,3,4,2,4,3,2,1],![6,3,4,2,4,3,2,1],![6,3,4,2,5,3,2,1],![6,3,4,2,5,4,2,1],![6,3,4,2,5,4,3,1],![6,3,4,2,5,4,3,2]]] : Fin 15 → Fin 16 → D)
  ⟨i.val / 16, by omega⟩ ⟨i.val % 16, by omega⟩

def code (x : D) : ℤ := x 0 * 268435456 + x 1 * 16777216 + x 2 * 1048576 + x 3 * 65536 + x 4 * 4096 + x 5 * 256 + x 6 * 16 + x 7 * 1

set_option maxRecDepth 6000 in
set_option maxHeartbeats 400000 in
theorem inj : Function.Injective roots := by
  have h : StrictMono (fun i => code (roots i)) := by
    apply Fin.strictMono_iff_lt_succ.mpr
    decide +kernel
  exact fun i j e => h.injective (congrArg code e)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 400000 in
theorem rel : ∀ i, B (roots i) (roots i) = 1 := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 400000 in
theorem sum : ∑ i, roots i 6 * (roots i 3 - roots i 7) = 60 := by decide +kernel


def Orbit := Relation.ReflTransGen
   (fun x y : D => ∃ i : Fin 8, y = x - pair x (e i) • e i) ν
def v1 : D := ![8,4,5,2,7,6,4,2]
def v2 : D := ![6,3,4,2,5,4,4,2]
def step (i : ℕ) := if i % 3 = 0 then ν else if i % 3 = 1 then v1 else v2
def state (i : ℕ) : D := ((i / 3 : ℕ) : ℤ) • (2 • μ) +
  (if i % 3 = 0 then 0 else if i % 3 = 1 then ν else ν + v1)

set_option maxHeartbeats 400000 in
theorem orbit (j : ℕ) : Orbit (step j) := by
  have h0 : Orbit ν := Relation.ReflTransGen.refl
  have h1 : Orbit ![10,5,7,3,8,6,4,2] := Relation.ReflTransGen.tail h0 ⟨3, by decide +kernel⟩
  have h2 : Orbit ![10,5,6,3,8,6,4,2] := Relation.ReflTransGen.tail h1 ⟨2, by decide +kernel⟩
  have h3 : Orbit ![9,5,6,3,8,6,4,2] := Relation.ReflTransGen.tail h2 ⟨0, by decide +kernel⟩
  have h4 : Orbit ![9,4,6,3,8,6,4,2] := Relation.ReflTransGen.tail h3 ⟨1, by decide +kernel⟩
  have h5 : Orbit ![9,4,6,3,7,6,4,2] := Relation.ReflTransGen.tail h4 ⟨4, by decide +kernel⟩
  have h6 : Orbit ![8,4,6,3,7,6,4,2] := Relation.ReflTransGen.tail h5 ⟨0, by decide +kernel⟩
  have h7 : Orbit ![8,4,5,3,7,6,4,2] := Relation.ReflTransGen.tail h6 ⟨2, by decide +kernel⟩
  have h8 : Orbit ![8,4,5,2,7,6,4,2] := Relation.ReflTransGen.tail h7 ⟨3, by decide +kernel⟩
  have h9 : Orbit ![8,4,5,2,7,5,4,2] := Relation.ReflTransGen.tail h8 ⟨5, by decide +kernel⟩
  have h10 : Orbit ![8,4,5,2,6,5,4,2] := Relation.ReflTransGen.tail h9 ⟨4, by decide +kernel⟩
  have h11 : Orbit ![7,4,5,2,6,5,4,2] := Relation.ReflTransGen.tail h10 ⟨0, by decide +kernel⟩
  have h12 : Orbit ![7,3,5,2,6,5,4,2] := Relation.ReflTransGen.tail h11 ⟨1, by decide +kernel⟩
  have h13 : Orbit ![7,3,4,2,6,5,4,2] := Relation.ReflTransGen.tail h12 ⟨2, by decide +kernel⟩
  have h14 : Orbit ![6,3,4,2,6,5,4,2] := Relation.ReflTransGen.tail h13 ⟨0, by decide +kernel⟩
  have h15 : Orbit ![6,3,4,2,5,5,4,2] := Relation.ReflTransGen.tail h14 ⟨4, by decide +kernel⟩
  have h16 : Orbit ![6,3,4,2,5,4,4,2] := Relation.ReflTransGen.tail h15 ⟨5, by decide +kernel⟩
  unfold step
  split_ifs
  · exact h0
  · exact h8
  · exact h16

set_option maxHeartbeats 400000 in
theorem trans (i : ℕ) : step i + state i = state (i+1) := by
  have h : (i+1) % 3 = 0 ∧ i % 3 = 2 ∨ (i+1) % 3 = 1 ∧ i % 3 = 0 ∨
     (i+1) % 3 = 2 ∧ i % 3 = 1 := by omega
  rcases h with ⟨h,h'⟩|⟨h,h'⟩|⟨h,h'⟩
  all_goals
    funext j
    fin_cases j <;> norm_num [step,state,h,h',ν,μ,v1,v2,θ,η] <;> omega

theorem pre (m l : ℕ) (hl : l ≤ m) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < l), step j.val = state l := by
  induction l with
  | zero => simp [state]
  | succ l ih =>
    let j : Fin m := ⟨l,hl⟩
    have he : Finset.univ.filter (fun i : Fin m => i.val < l+1) =
        insert j (Finset.univ.filter (fun i : Fin m => i.val < l)) := by
      ext i
      simp [j, Fin.ext_iff]
      omega
    rw [he,Finset.sum_insert (by simp [j]),ih (by omega)]
    exact trans l


theorem muP (x : D) : pair μ x = x 6 := by
  simp [pair,B,μ,Fin.sum_univ_succ]
  ring
theorem nuP (x : D) : pair ν x = x 3 := by
  simp [pair,B,ν,θ,η,Fin.sum_univ_succ]
  ring
theorem thP (x : D) : pair θ x = x 7 := by
  simp [pair,B,θ,Fin.sum_univ_succ]
  ring
theorem comm (x y : D) : pair x y = pair y x := add_comm _ _
theorem lin (x y z : D) (a : ℤ) : pair (a • x + y) z = a * pair x z + pair y z := by
  simp [pair,B,Fin.sum_univ_succ]
  ring

theorem good (l : ℕ) :
    (∀ i : Fin 8, 0 ≤ pair (state l) (e i)) ∧ pair (state l) θ₆ ≤ 1 := by
  let y : D := if l % 3 = 0 then 0 else if l % 3 = 1 then ν else ν + v1
  have hy : (∀ i : Fin 8, 0 ≤ pair y (e i)) ∧ pair y θ₆ ≤ 1 := by
    unfold y
    split_ifs <;> decide +kernel
  have hu : (∀ i : Fin 8, 0 ≤ pair (2 • μ) (e i)) ∧ pair (2 • μ) θ₆ = 0 := by decide +kernel
  constructor
  · intro i
    unfold state
    rw [lin]
    exact add_nonneg (mul_nonneg (by positivity) (hu.1 i)) (hy.1 i)
  · unfold state
    rw [lin,hu.2,mul_zero,zero_add]
    exact hy.2

theorem endpt (l : ℕ) :
    pair ν (state l) = 2 * (l : ℤ) + 2 * (((l + 2) / 3 : ℕ) : ℤ) ∧
    2 * pair θ (state l) = 4 * (l : ℤ) := by
  rw [nuP,thP]
  unfold state
  split_ifs <;> norm_num [μ,ν,θ,η,v1] <;> omega


theorem weight (r : Fin 240 → D) (hr : Function.Injective r)
    (hs : ∀ x, x ∈ Set.range r ↔ B x x = 1) :
    pair μ (∑ i, pair (r i) ν • r i) - pair μ (∑ i, pair (r i) θ • r i) = 60 := by
  choose f hf using fun i => (hs (roots i)).mpr (rel i)
  have fi : Function.Injective f := fun i j h => inj <| by rw [← hf, ← hf, h]
  let E := Equiv.ofBijective f ⟨fi, Finite.surjective_of_injective fi⟩
  rw [muP,muP,Finset.sum_apply,Finset.sum_apply,← Finset.sum_sub_distrib,← sum]
  refine Fintype.sum_equiv E.symm _ _ ?_
  intro i
  have eq : roots (E.symm i) = r i := by
    rw [← hf]
    exact congrArg r (E.apply_symm_apply i)
  rw [eq,comm _ ν,comm _ θ,nuP,thP]
  simp
  ring

theorem const {k : Type} [Field k] [IsAlgClosed k] (p : Polynomial k)
    (hp : ∀ z : k, p.eval z ≠ 0) (x y : k) : p.eval x = p.eval y := by
  have hd : p.degree = 0 := by
    by_contra h
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_root p h
    exact hp z hz
  rw [Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.natDegree_eq_of_degree_eq_some hd)]
  simp
end EHist


theorem Conjectures.LanglandsBridges.E8DeterminantLineAndIntegralHistories : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 3],
      let D := Fin 8 → ℤ
      let B := fun x y : D => (∑ i, x i * y i) -
        (x 0 * (y 1 + y 2 + y 4) + x 2 * y 3 + x 4 * y 5 + x 5 * y 6 + x 6 * y 7)
      let pair := fun x y : D => B x y + B y x
      let e := fun (i j : Fin 8) => if i = j then (1 : ℤ) else 0
      let θ : D := ![6,3,4,2,5,4,3,2]
      let η : D := ![4,2,3,2,3,2,1,0]
      let θ₆ : D := ![3,2,2,1,2,1,0,0]
      let ν := θ + η
      let μ : D := ![12,6,8,4,10,8,6,3]
      ∀ roots : Fin 240 → D, Function.Injective roots →
        (∀ x : D, x ∈ Set.range roots ↔ B x x = 1) →
        let wt := fun d : D => ∑ i, pair (roots i) d • roots i
        let glue := fun f : kˣ → kˣ =>
          f 1 = 1 ∧ ∀ x a : kˣ,
            f (x ^ pair μ η * a) * x ^ pair μ (wt θ) = f a * x ^ pair μ (wt ν)
        let nowhere := fun P : Polynomial k => ∀ z : k, P.eval z ≠ 0
        let orbit := Relation.ReflTransGen
          (fun x y : D => ∃ i : Fin 8, y = x - pair x (e i) • e i) ν
        let passes := fun d : D =>
          (∀ i : Fin 8, 0 ≤ pair d (e i)) ∧ pair d θ₆ ≤ 1
        (({f : kˣ → kˣ | glue f} : Set (kˣ → kˣ)) = {fun z => z ^ (60 : ℕ)}) ∧
        (∀ f, glue f → ¬∃ P Q : Polynomial k,
          nowhere P ∧ nowhere Q ∧
          ∀ z : kˣ, P.eval (z : k) = (f z : k) * Q.eval (↑(z⁻¹) : k)) ∧
        ∀ m : ℕ, 1 ≤ m → ∃ v : Fin m → D,
          (∀ j, orbit (v j)) ∧
          (∀ l : ℕ, l ≤ m → passes (∑ j ∈ Finset.univ.filter
            (fun j : Fin m => j.val < l), v j)) ∧
          let ζ := ∑ j, v j
          pair ν ζ = 2 * (m : ℤ) + 2 * (((m + 2) / 3 : ℕ) : ℤ) ∧
          2 * pair θ ζ = 4 * (m : ℤ)) := by
  intro k _ _ _ D B pair e θ η θ₆ ν μ r hr hs wt glue nowhere orbit passes
  have h : pair μ (wt ν) - pair μ (wt θ) = 60 := EHist.weight r hr hs
  have hu : pair μ η = 1 := by
    change EHist.pair EHist.μ EHist.η = 1
    decide +kernel
  have eq : pair μ (wt ν) = 60 + pair μ (wt θ) := by omega
  have hg (f : kˣ → kˣ) : glue f ↔ f = fun z => z ^ (60:ℕ) := by
    unfold glue
    have hh (x : kˣ) : x^(60:ℤ) = x^(60:ℕ) := by norm_num
    simp only [hu,zpow_one,eq,zpow_add,hh]
    constructor
    · rintro ⟨h1,h2⟩
      funext x
      simpa [h1] using h2 x 1
    · rintro rfl
      refine ⟨one_pow _,fun x a => ?_⟩
      simp only [mul_pow]
      ac_rfl
  refine ⟨Set.ext fun f => hg f, ?_, ?_⟩
  · intro f hf
    rintro ⟨P,Q,hP,hQ,hPQ⟩
    rw [(hg f).mp hf] at hPQ
    have h2 : (-1:k) ≠ 1 := by
      intro h
      have he : (2:k) = 0 := by rw [← one_add_one_eq_two,← neg_eq_iff_add_eq_zero]; exact h
      have he' : (↑(2:ℕ) : k) = 0 := by simpa using he
      have hd := (CharP.cast_eq_zero_iff k 3 2).mp he'
      omega
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (-1:k) (show 0 < (60:ℕ) by decide)
    have hn : x ≠ 0 := by intro h; simp [h] at hx
    let z := Units.mk0 x hn
    have hz := hPQ z
    change P.eval x = x ^ (60:ℕ) * Q.eval (↑(z⁻¹) : k) at hz
    rw [EHist.const P hP _ 1, EHist.const Q hQ _ 1,hx] at hz
    have h1 := hPQ 1
    simp at h1
    rw [h1] at hz
    exact h2 (mul_right_cancel₀ (hQ 1) (hz.symm.trans (one_mul _).symm))
  · intro m _
    refine ⟨fun j => EHist.step j.val,fun j => EHist.orbit _,?_,?_⟩
    · intro l hl
      rw [EHist.pre m l hl]
      exact EHist.good l
    · intro ζ
      have he : ζ = EHist.state m := by
        have hf : Finset.univ.filter (fun i : Fin m => i.val < m) = Finset.univ := Finset.filter_true_of_mem (fun i _ => i.isLt)
        simpa only [ζ,hf] using EHist.pre m m le_rfl
      rw [he]
      exact EHist.endpt m
