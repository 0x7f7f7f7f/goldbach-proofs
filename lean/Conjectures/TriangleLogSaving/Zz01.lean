import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Finset
namespace ZzBinary

abbrev B := ZMod 2

variable {V : Type} [AddCommGroup V] [Module B V] {d R : ℕ}

lemma prescribe (x : Fin d → V) (hi : LinearIndependent B x) (y : Fin d → B) :
    ∃ f : Module.Dual B V, (fun i => f (x i)) = y := by
  obtain ⟨g,hg⟩ := (Finsupp.linearCombination B x).exists_leftInverse_of_injective
    (linearIndependent_iff_ker.mp hi)
  refine ⟨(Finsupp.linearCombination B y).comp g, ?_⟩
  funext i
  have e : g (x i) = Finsupp.single i (1:B) := by
    simpa using LinearMap.congr_fun hg (Finsupp.single i (1:B))
  simp [e]

lemma scan (e : Fin R ≃ Module.Dual B V) (x : Fin d → V)
    (hi : LinearIndependent B x) (y : Fin d → B)
    (P : Fin R → Prop) [DecidablePred P]
    (hit : ∀ r, P r ↔ (fun i => e r (x i)) = y) :
    2^d * (univ.filter P).card = R := by
  classical
  let : Fintype (Module.Dual B V) := Fintype.ofEquiv (Fin R) e
  let obs := fun (f : Module.Dual B V) i => f (x i)
  have fibers (z : Fin d → B) :
      (univ.filter (fun f => obs f = z)).card = (univ.filter P).card := by
    symm
    obtain ⟨g,hg⟩ := prescribe x hi (z-y)
    refine Finset.card_equiv (e.trans (Equiv.addRight g)) ?_
    intro r
    simp only [mem_filter,mem_univ,true_and,hit]
    change obs (e r) = y ↔ obs (e r) + obs g = z
    have h : y + obs g = z := by
      change obs g = z-y at hg
      rw [hg,add_comm,sub_add_cancel]
    exact ⟨fun a => by rw [a,h], fun a => add_right_cancel (a.trans h.symm)⟩
  have h := card_eq_sum_card_fiberwise (f := obs)
    (s := univ) (t := univ) (fun _ _ => mem_univ _)
  simp_rw [fibers] at h
  rw [sum_const, smul_eq_mul, card_univ, card_univ, Fintype.card_fun,
    Fintype.card_fin, ← Fintype.card_congr e, Fintype.card_fin] at h
  simpa only [B,ZMod.card] using h.symm

end ZzBinary

namespace ZzBinary
variable {K : Type} [Field K] [CharP K 2] [Module B K]

lemma indicesTwo (i : Fin 2) : i = 0 ∨ i = 1 := by
  revert i
  decide

lemma indicesFour (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  revert i
  decide

lemma bit (u : B) : u = 0 ∨ u = 1 := by
  revert u
  decide

lemma edge {a b : K} (ab : a ≠ b) :
    LinearIndependent B (![(a,(1:B)), (b,1)] : Fin 2 → K × B) := by
  rw [Fintype.linearIndependent_iff]
  intro w h
  rw [Fin.sum_univ_two] at h
  have eq : w 0 • a + w 1 • b = 0 := congrArg Prod.fst h
  have parity : w 0 + w 1 = 0 := by
    have q : w 0 • (1:B) + w 1 • (1:B) = 0 := congrArg Prod.snd h
    simpa only [smul_eq_mul,mul_one] using q
  have z : w 0 = 0 ∧ w 1 = 0 := by
    rcases bit (w 0) with h0|h0 <;> rcases bit (w 1) with h1|h1 <;>
      simp only [h0,h1,zero_smul,one_smul,zero_add,add_zero,CharTwo.add_eq_zero] at eq parity ⊢ <;>
      first | exact ⟨True.intro,True.intro⟩ | exact (one_ne_zero parity).elim | contradiction
  intro i
  rcases (indicesTwo i) with rfl|rfl
  · exact z.1
  · exact z.2

set_option maxHeartbeats 1200000 in
lemma twoEdges {a b c d : K} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) (different : a+b ≠ c+d) :
    LinearIndependent B (![(a,(1:B)), (b,1), (c,1), (d,1)] : Fin 4 → K × B) := by
  rw [Fintype.linearIndependent_iff]
  intro w h
  rw [Fin.sum_univ_four] at h
  have eq : w 0 • a + w 1 • b + w 2 • c + w 3 • d = 0 := congrArg Prod.fst h
  have parity : w 0 + w 1 + w 2 + w 3 = 0 := by
    have q : w 0 • (1:B) + w 1 • (1:B) + w 2 • (1:B) + w 3 • (1:B) = 0 :=
      congrArg Prod.snd h
    simpa only [smul_eq_mul,mul_one] using q
  have four : a+b+c ≠ d := by
    intro t
    exact different ((CharTwo.add_eq_iff_eq_add.mp t).trans (add_comm d c))
  have z : w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 ∧ w 3 = 0 := by
    rcases bit (w 0) with h0|h0 <;> rcases bit (w 1) with h1|h1 <;>
      rcases bit (w 2) with h2|h2 <;> rcases bit (w 3) with h3|h3 <;>
      simp only [h0,h1,h2,h3,zero_smul,one_smul,zero_add,add_zero,
        CharTwo.add_self_eq_zero,CharTwo.add_eq_zero] at eq parity ⊢ <;>
      first | exact ⟨True.intro,True.intro,True.intro,True.intro⟩ | exact (one_ne_zero parity).elim | contradiction
  intro i
  rcases (indicesFour i) with rfl|rfl|rfl|rfl
  · exact z.1
  · exact z.2.1
  · exact z.2.2.1
  · exact z.2.2.2

end ZzBinary

namespace ZzBinary

def Design (n R : ℕ) (M : Fin R → Finset ℕ) : Prop :=
  0 < R ∧ (∀ r, M r ⊆ Icc 1 n) ∧
  (∀ r j, j ∈ M r → j+1 ∉ M r) ∧
  (∀ j ∈ Icc 1 n, 4 * (univ.filter (fun r => j ∈ M r)).card = R) ∧
  (∀ j ∈ Icc 1 n, ∀ k ∈ Icc 1 n, j+1 < k →
    16 * (univ.filter (fun r => j ∈ M r ∧ k ∈ M r)).card = R)

variable {K : Type} [Field K] [CharP K 2] [Module B K] [Fintype K] {n : ℕ}

lemma build (v : ℕ → K)
    (inj : ∀ i j : ℕ, i < j → j ≤ n+1 → v i ≠ v j)
    (step : ∀ i j : ℕ, i < j → j ≤ n → v i + v (i+1) ≠ v j + v (j+1)) :
    ∃ M, Design n (Fintype.card (K × B)) M := by
  classical
  let R := Fintype.card (K × B)
  let e : Fin R ≃ Module.Dual B (K × B) :=
    (Fintype.equivFin (K × B)).symm.trans
      (Module.Basis.ofVectorSpace B (K × B)).toDualEquiv.toEquiv
  let M := fun r => (Icc 1 n).filter (fun j =>
    e r (v j,1) = 0 ∧ e r (v (j+1),1) = 1)
  refine ⟨M, Fintype.card_pos, fun _ => filter_subset _ _, ?_, ?_, ?_⟩
  · intro r j a b
    exact zero_ne_one ((mem_filter.mp b).2.1.symm.trans (mem_filter.mp a).2.2)
  · intro j hj
    have jn := (mem_Icc.mp hj).2
    have ind := edge (inj j (j+1) (by omega) (by omega))
    refine scan e _ ind ![0,1] (fun r => j ∈ M r) ?_
    intro r
    constructor
    · intro h
      obtain ⟨_,u,w⟩ := mem_filter.mp h
      funext i
      rcases (indicesTwo i) with rfl|rfl
      · exact u
      · exact w
    · intro h
      exact mem_filter.mpr ⟨hj,congrFun h 0,congrFun h 1⟩
  · intro j hj k hk hlt
    have kn := (mem_Icc.mp hk).2
    have ind := twoEdges (inj j (j+1) (by omega) (by omega))
      (inj j k (by omega) (by omega)) (inj j (k+1) (by omega) (by omega))
      (inj (j+1) k hlt (by omega)) (inj (j+1) (k+1) (by omega) (by omega))
      (inj k (k+1) (by omega) (by omega)) (step j k (by omega) kn)
    refine scan e _ ind ![0,1,0,1] (fun r => j ∈ M r ∧ k ∈ M r) ?_
    intro r
    constructor
    · rintro ⟨a,b⟩
      obtain ⟨_,p,q⟩ := mem_filter.mp a
      obtain ⟨_,u,w⟩ := mem_filter.mp b
      funext i
      rcases (indicesFour i) with rfl|rfl|rfl|rfl
      · exact p
      · exact q
      · exact u
      · exact w
    · intro h
      exact ⟨mem_filter.mpr ⟨hj,congrFun h 0,congrFun h 1⟩,
        mem_filter.mpr ⟨hk,congrFun h 2,congrFun h 3⟩⟩

end ZzBinary

namespace ZzBinary

set_option maxHeartbeats 1000000 in
lemma upper (n : ℕ) :
    ∃ R : ℕ, R ≤ 8*(n+1) ∧ ∃ M, Design n R M := by
  classical
  let m := Nat.succ (Nat.log 2 (n+2))
  have a : n+2 < 2^m := Nat.lt_pow_succ_log_self (by decide) (n+2)
  have b : 2^m ≤ 2*(n+2) := by
    have h := Nat.pow_log_le_self 2 (show n+2 ≠ 0 by omega)
    unfold m
    rw [pow_succ]
    omega
  let K := GaloisField 2 m
  let : Fintype K := Fintype.ofFinite K
  have card : Fintype.card K = 2^m := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 (n := m) (Nat.succ_ne_zero _)
  obtain ⟨u,hu⟩ := (isCyclic_iff_exists_orderOf_eq_natCard (α := Kˣ)).mp inferInstance
  have ord : orderOf (u:K) = 2^m-1 := by
    rw [orderOf_units,hu,Nat.card_units,Nat.card_eq_fintype_card,card]
  let v := fun j : ℕ => (u:K)^j
  have inj (i j : ℕ) (ij : i < j) (jn : j ≤ n+1) : v i ≠ v j := by
    intro he
    have h1 : i < orderOf (u:K) := by omega
    have h2 : j < orderOf (u:K) := by omega
    exact ij.ne (pow_injOn_Iio_orderOf (x := (u:K)) h1 h2 he)
  have factor : 1 + (u:K) ≠ 0 := by
    intro hz
    apply inj 0 1 (by decide) (by omega)
    simpa [v] using CharTwo.add_eq_zero.mp hz
  have delta (i : ℕ) : v i + v (i+1) = v i * (1 + (u:K)) := by
    unfold v
    rw [pow_succ,mul_add,mul_one]
  have step (i j : ℕ) (ij : i < j) (jn : j ≤ n) : v i + v (i+1) ≠ v j + v (j+1) := by
    intro eq
    rw [delta,delta] at eq
    exact inj i j ij (by omega) (mul_right_cancel₀ factor eq)
  refine ⟨Fintype.card (K × B), ?_, build v inj step⟩
  rw [Fintype.card_prod,card,show Fintype.card B = 2 from ZMod.card 2]
  omega

end ZzBinary

namespace ZzRank

variable {R : ℕ} {J : Finset ℕ} {M : Fin R → Finset ℕ}

lemma extendSum {s t : Finset ℕ} (h : s ⊆ t) (f : ℕ → ℝ) :
    (∑ i ∈ s, f i) = ∑ i ∈ t, if i ∈ s then f i else 0 := by
  have e : t.filter (fun i => i ∈ s) = s := by
    ext i
    rw [mem_filter]
    exact ⟨fun a => a.2, fun a => ⟨h a, a⟩⟩
  rw [← sum_filter, e]

lemma weight (k : ℕ) (P : Fin R → Prop) [DecidablePred P] (x : ℝ)
    (h : k * (univ.filter P).card = R) :
    (k:ℝ) * (∑ r, if P r then x else 0) = (R:ℝ) * x := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul, h]

lemma once (sub : ∀ r, M r ⊆ J)
    (ht : ∀ j ∈ J, 4 * (univ.filter (fun r => j ∈ M r)).card = R)
    (f : ℕ → ℝ) :
    4 * (∑ r, ∑ j ∈ M r, f j) = (R:ℝ) * ∑ j ∈ J, f j := by
  have e (r) := extendSum (sub r) f
  simp_rw [e]
  rw [sum_comm, mul_sum, mul_sum]
  refine sum_congr rfl ?_
  intro j hj
  simpa only [Nat.cast_ofNat] using weight 4 (fun r => j ∈ M r) (f j) (ht j hj)

lemma separate {s : Finset ℕ} (hs : s ⊆ J)
    (hn : ∀ j ∈ s, j+1 ∉ s) (f : ℕ → ℕ → ℝ) :
    (∑ j ∈ s, ∑ k ∈ s, if j < k then f j k else 0) =
      ∑ j ∈ J, ∑ k ∈ J.filter (fun k => j+1 < k),
        if j ∈ s ∧ k ∈ s then f j k else 0 := by
  rw [extendSum hs]
  refine sum_congr rfl ?_
  intro j _
  by_cases a : j ∈ s
  · rw [ite_eq_left a, extendSum hs, sum_filter]
    refine sum_congr rfl ?_
    intro k _
    by_cases b : k ∈ s
    · have n : k ≠ j+1 := fun e => hn _ a (e ▸ b)
      have eq : j < k ↔ j+1 < k := by omega
      simp [a,b,eq]
    · simp [b]
  · simp [a]

lemma twice (sub : ∀ r, M r ⊆ J) (hn : ∀ r j, j ∈ M r → j+1 ∉ M r)
    (ht : ∀ j ∈ J, ∀ k ∈ J, j+1 < k →
      16 * (univ.filter (fun r => j ∈ M r ∧ k ∈ M r)).card = R)
    (f : ℕ → ℕ → ℝ) :
    16 * (∑ r, ∑ j ∈ M r, ∑ k ∈ M r, if j < k then f j k else 0) =
      (R:ℝ) * ∑ j ∈ J, ∑ k ∈ J.filter (fun k => j+1 < k), f j k := by
  have e (r) := separate (sub r) (hn r) f
  simp_rw [e]
  rw [sum_comm, mul_sum, mul_sum]
  refine sum_congr rfl ?_
  intro j hj
  rw [sum_comm, mul_sum, mul_sum]
  refine sum_congr rfl ?_
  intro k hk
  obtain ⟨hk,lt⟩ := mem_filter.mp hk
  simpa only [Nat.cast_ofNat] using
    weight 16 (fun r => j ∈ M r ∧ k ∈ M r) (f j k) (ht _ hj _ hk lt)

end ZzRank

namespace ZzRank
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (J : Finset ℕ) (v : ℕ → E)

lemma expand :
    ‖∑ j ∈ J, v j‖^2 =
      (∑ j ∈ J, ‖v j‖^2) +
      2 * (∑ j ∈ J, ∑ k ∈ J, if j < k then inner ℝ (v j) (v k) else 0) := by
  let g (j k : ℕ) := if j < k then inner ℝ (v j) (v k) else 0
  have pair (j k : ℕ) : inner ℝ (v j) (v k) =
      (if j = k then ‖v j‖^2 else 0) + g j k + g k j := by
    rcases lt_trichotomy j k with h|rfl|h
    · simp [g, h, h.ne, h.not_gt]
    · simp [g]
    · simp [g, h, h.ne', h.not_gt, real_inner_comm]
  have diag : (∑ j ∈ J, ∑ k ∈ J, if j = k then ‖v j‖^2 else 0) =
      ∑ j ∈ J, ‖v j‖^2 := by
    refine sum_congr rfl ?_
    intro j hj
    simp [hj]
  have swap : (∑ j ∈ J, ∑ k ∈ J, g k j) = ∑ j ∈ J, ∑ k ∈ J, g j k := sum_comm
  change _ = _ + 2 * (∑ j ∈ J, ∑ k ∈ J, g j k)
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp_rw [inner_sum, pair, sum_add_distrib]
  rw [diag, swap]
  ring

lemma total :
    ‖∑ j ∈ J, v j‖^2 =
      (∑ j ∈ J, ‖v j‖^2) +
      2 * ((∑ j ∈ J, ∑ k ∈ J.filter (fun k => j+1 < k), inner ℝ (v j) (v k)) +
        (∑ j ∈ J, inner ℝ (v j) (if j+1 ∈ J then v (j+1) else 0))) := by
  rw [expand, ← sum_add_distrib]
  congr 2
  refine sum_congr rfl ?_
  intro j _
  have splitPair (k : ℕ) : (if j < k then inner ℝ (v j) (v k) else 0) =
      (if j+1 < k then inner ℝ (v j) (v k) else 0) +
      (if j+1 = k then inner ℝ (v j) (v k) else 0) := by
    by_cases e : j+1 = k
    · subst k
      simp
    · have s : j < k ↔ j+1 < k := by omega
      simp [e,s]
  simp_rw [splitPair]
  rw [sum_add_distrib, sum_filter, sum_ite_eq]
  by_cases e : j+1 ∈ J <;> simp [e]

lemma adjacent :
    (∑ j ∈ J, inner ℝ (v j) (if j+1 ∈ J then v (j+1) else 0)) ≤
      ∑ j ∈ J, ‖v j‖^2 := by
  let w := fun j : ℕ => if j+1 ∈ J then v (j+1) else 0
  have nextSq : (∑ j ∈ J, ‖w j‖^2) ≤ ∑ j ∈ J, ‖v j‖^2 := by
    let D := J.filter fun j => j+1 ∈ J
    have imageSub : D.image (fun j => j+1) ⊆ J := by
      intro k hk
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
      exact (mem_filter.mp hj).2
    have hj : Set.InjOn (fun j : ℕ => j+1) (↑D : Set ℕ) := by
      intro i _ k _ e
      exact Nat.succ.inj e
    calc
      _ = ∑ j ∈ D, ‖v (j+1)‖^2 := by
        rw [show D = J.filter (fun j => j+1 ∈ J) from rfl, sum_filter]
        refine sum_congr rfl ?_
        intro j _
        by_cases e : j+1 ∈ J <;> simp [w,e]
      _ = ∑ k ∈ D.image (fun j => j+1), ‖v k‖^2 := by rw [sum_image hj]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg imageSub (fun _ _ _ => sq_nonneg _)
  have bound := sum_nonneg (s := J) (f := fun j => ‖v j - w j‖ ^ 2)
    (fun j _ => sq_nonneg _)
  simp_rw [norm_sub_sq_real, sum_add_distrib, sum_sub_distrib] at bound
  rw [← mul_sum] at bound
  change (∑ j ∈ J, inner ℝ (v j) (w j)) ≤ _
  linarith

end ZzRank

namespace ZzRank

lemma moment : (∀ n : ℕ, 1 ≤ n →
let J := Finset.Icc 1 n
let design := fun (R : ℕ) (M : Fin R → Finset ℕ) =>
  0 < R ∧ (∀ r, M r ⊆ J) ∧
  (∀ r j, j ∈ M r → j+1 ∉ M r) ∧
  (∀ j ∈ J, 4 * (Finset.univ.filter (fun r => j ∈ M r)).card = R) ∧
  (∀ j ∈ J, ∀ k ∈ J, j+1 < k →
    16 * (Finset.univ.filter (fun r => j ∈ M r ∧ k ∈ M r)).card = R)
∀ (R : ℕ) (M : Fin R → Finset ℕ), design R M →
∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : ℕ → E),
let A := ∑ j ∈ J, ‖v j‖^2
let F := ∑ j ∈ J, ∑ k ∈ J.filter (fun k => j+1 < k), inner ℝ (v j) (v k)
let N := ∑ j ∈ J, inner ℝ (v j) (if j+1 ∈ J then v (j+1) else 0)
let S := ∑ j ∈ J, v j
let Y := fun r => (4:ℝ) • (∑ j ∈ M r, v j)
(∑ r, ‖Y r‖^2) = (R:ℝ)*(4*A+2*F) ∧
(∑ r, ‖Y r-S‖^2) = (R:ℝ)*(3*A-2*N)) := by
  intro n _ J design R M hd E inst grp v A F N S Y
  obtain ⟨_,sub,hn,ho,ht⟩ := hd
  have first : (∑ r, ‖Y r‖^2) = (R:ℝ)*(4*A+2*F) := by
    have point (r : Fin R) : ‖Y r‖^2 =
        16 * (∑ j ∈ M r, ‖v j‖^2) +
        32 * (∑ j ∈ M r, ∑ k ∈ M r, if j < k then inner ℝ (v j) (v k) else 0) := by
      change ‖(4:ℝ) • (∑ j ∈ M r, v j)‖^2 = _
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 4),
        mul_pow, ZzRank.expand]
      ring
    simp_rw [point, sum_add_distrib, ← Finset.mul_sum]
    have a := ZzRank.once sub ho (fun j => ‖v j‖^2)
    have b := ZzRank.twice sub hn ht (fun j k => inner ℝ (v j) (v k))
    unfold A F
    linarith only [a,b]
  have mean : (∑ r, inner ℝ (Y r) S) = (R:ℝ) * ‖S‖^2 := by
    have a := ZzRank.once sub ho (fun j => inner ℝ (v j) S)
    rw [← sum_inner J v S, real_inner_self_eq_norm_sq] at a
    simp only [Y, real_inner_smul_left, sum_inner]
    rw [← Finset.mul_sum]
    exact a
  have full : ‖S‖^2 = A + 2 * (F+N) := ZzRank.total J v
  have second : (∑ r, ‖Y r-S‖^2) = (R:ℝ)*(3*A-2*N) := by
    simp_rw [norm_sub_sq_real, sum_add_distrib, sum_sub_distrib]
    rw [← Finset.mul_sum, mean, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, first, full]
    ring
  exact ⟨first, second⟩

variable {n R : ℕ} (M : Fin R → Finset ℕ)

noncomputable def pad (x : Fin (n+1) → ℝ) (j : ℕ) : ℝ :=
  if h : j < n+1 then x ⟨j,h⟩ else 0

noncomputable def coord : (Fin (n+1) → ℝ) →ₗ[ℝ] (Fin R → ℝ) where
  toFun x r := x 0 + ∑ j ∈ M r, pad x j
  map_add' x y := by
    have e (j : ℕ) : pad (x+y) j = pad x j + pad y j := by
      unfold pad
      split <;> simp
    funext r
    simp only [Pi.add_apply, e, sum_add_distrib]
    ring
  map_smul' c x := by
    have e (j : ℕ) : pad (c • x) j = c * pad x j := by
      unfold pad
      split <;> simp
    funext r
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, e, ← Finset.mul_sum]
    ring

lemma lower (hn : 1 ≤ n) (hR : 0 < R) (sub : ∀ r, M r ⊆ Icc 1 n)
    (gap : ∀ r j, j ∈ M r → j+1 ∉ M r)
    (ho : ∀ j ∈ Icc 1 n, 4 * (univ.filter (fun r => j ∈ M r)).card = R)
    (ht : ∀ j ∈ Icc 1 n, ∀ k ∈ Icc 1 n, j+1 < k →
      16 * (univ.filter (fun r => j ∈ M r ∧ k ∈ M r)).card = R) : n+1 ≤ R := by
  have pos : (0 : ℝ) < R := by exact_mod_cast hR
  have inj : Function.Injective (coord (n := n) M) := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro x hx
    let v := pad x
    let J := Icc 1 n
    have fixed (r : Fin R) : (∑ j ∈ M r, v j) = -x 0 := by
      have h : x 0 + (∑ j ∈ M r, v j) = 0 := congrFun hx r
      linarith
    have S : (∑ j ∈ J, v j) = 4 * (-x 0) := by
      have h := once sub ho v
      simp_rw [fixed] at h
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
      apply mul_left_cancel₀ pos.ne'
      unfold J
      linarith
    have eq := (moment n hn R M ⟨hR,sub,gap,ho,ht⟩ ℝ v).2
    change (∑ r, ‖(4:ℝ) • (∑ j ∈ M r, v j) - (∑ j ∈ J, v j)‖^2) =
      (R:ℝ) * (3 * (∑ j ∈ J, ‖v j‖^2) -
       2 * (∑ j ∈ J, inner ℝ (v j) (if j+1 ∈ J then v (j+1) else 0))) at eq
    have vanish : (∑ r, ‖(4:ℝ) • (∑ j ∈ M r, v j) - (∑ j ∈ J, v j)‖^2) = 0 := by
      apply sum_eq_zero
      intro r _
      rw [fixed, S, smul_eq_mul, sub_self, norm_zero]
      norm_num
    rw [vanish] at eq
    have z := (mul_eq_zero.mp eq.symm).resolve_left pos.ne'
    have A : (∑ j ∈ J, ‖v j‖^2) = 0 := by
      have h : 0 ≤ ∑ j ∈ J, ‖v j‖^2 := sum_nonneg (fun _ _ => sq_nonneg _)
      linarith only [z,h,adjacent J v]
    have van (j) (hj : j ∈ J) : v j = 0 := by
      have low : ‖v j‖^2 ≤ ∑ k ∈ J, ‖v k‖^2 :=
        single_le_sum (f := fun k => ‖v k‖^2) (fun _ _ => sq_nonneg _) hj
      rw [A] at low
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm low (sq_nonneg _)))
    have zS := sum_eq_zero van
    funext i
    by_cases hi : i.val = 0
    · have e : i = 0 := Fin.ext hi
      rw [e]
      change x 0 = 0
      linarith
    · have h : i.val ∈ J := mem_Icc.mpr ⟨by omega,by omega⟩
      simpa [v,pad,i.isLt] using van _ h
  have h := LinearMap.finrank_le_finrank_of_injective inj
  simpa only [Module.finrank_pi, Fintype.card_fin] using h

end ZzRank

theorem Conjectures.TriangleLogSaving.Zz01 : (∀ n : ℕ, 1 ≤ n →
let J := Finset.Icc 1 n
let design := fun (R : ℕ) (M : Fin R → Finset ℕ) =>
  0 < R ∧ (∀ r, M r ⊆ J) ∧
  (∀ r j, j ∈ M r → j+1 ∉ M r) ∧
  (∀ j ∈ J, 4 * (Finset.univ.filter (fun r => j ∈ M r)).card = R) ∧
  (∀ j ∈ J, ∀ k ∈ J, j+1 < k →
    16 * (Finset.univ.filter (fun r => j ∈ M r ∧ k ∈ M r)).card = R)
(∃ R : ℕ, R ≤ 8*(n+1) ∧ ∃ M : Fin R → Finset ℕ, design R M) ∧
(∀ (R : ℕ) (M : Fin R → Finset ℕ), design R M → n+1 ≤ R)) := by
  intro n hn J design
  refine ⟨ZzBinary.upper n, ?_⟩
  intro R M h
  obtain ⟨a,b,c,d,e⟩ := h
  exact ZzRank.lower M hn a b c d e
