import Conjectures.LanglandsBridges.MinusculeResidueProfileIsomorphism.Coordinates

/- The sparse cubic, its trace constraint and the adjoint identity. -/

namespace MinRes.Sparse

abbrev Link := U × U × Bool

def links (i : U) : List Link :=
  match i.val with
  | 0 => [(15,26,true), (17,24,true), (20,22,true), (16,25,false), (19,23,false)]
  | 1 => [(12,25,true), (14,24,true), (18,23,true), (10,26,false), (20,21,false)]
  | 2 => [(9,26,true), (19,21,true), (11,25,false), (13,24,false), (18,22,false)]
  | 3 => [(8,25,true), (13,23,true), (7,26,false), (14,22,false), (17,21,false)]
  | 4 => [(6,26,true), (11,23,true), (16,21,true), (8,24,false), (12,22,false)]
  | 5 => [(7,24,true), (10,22,true), (6,25,false), (9,23,false), (15,21,false)]
  | 6 => [(4,26,true), (14,19,true), (17,18,true), (5,25,false), (13,20,false)]
  | 7 => [(5,24,true), (12,19,true), (3,26,false), (11,20,false), (16,18,false)]
  | 8 => [(3,25,true), (9,20,true), (15,18,true), (4,24,false), (10,19,false)]
  | 9 => [(2,26,true), (8,20,true), (5,23,false), (12,17,false), (14,16,false)]
  | 10 => [(5,22,true), (11,17,true), (13,16,true), (1,26,false), (8,19,false)]
  | 11 => [(4,23,true), (10,17,true), (14,15,true), (2,25,false), (7,20,false)]
  | 12 => [(1,25,true), (7,19,true), (4,22,false), (9,17,false), (13,15,false)]
  | 13 => [(3,23,true), (10,16,true), (2,24,false), (6,20,false), (12,15,false)]
  | 14 => [(1,24,true), (6,19,true), (11,15,true), (3,22,false), (9,16,false)]
  | 15 => [(0,26,true), (8,18,true), (11,14,true), (5,21,false), (12,13,false)]
  | 16 => [(4,21,true), (10,13,true), (0,25,false), (7,18,false), (9,14,false)]
  | 17 => [(0,24,true), (6,18,true), (10,11,true), (3,21,false), (9,12,false)]
  | 18 => [(1,23,true), (6,17,true), (8,15,true), (2,22,false), (7,16,false)]
  | 19 => [(2,21,true), (6,14,true), (7,12,true), (0,23,false), (8,10,false)]
  | 20 => [(0,22,true), (8,9,true), (1,21,false), (6,13,false), (7,11,false)]
  | 21 => [(2,19,true), (4,16,true), (1,20,false), (3,17,false), (5,15,false)]
  | 22 => [(0,20,true), (5,10,true), (2,18,false), (3,14,false), (4,12,false)]
  | 23 => [(1,18,true), (3,13,true), (4,11,true), (0,19,false), (5,9,false)]
  | 24 => [(0,17,true), (1,14,true), (5,7,true), (2,13,false), (4,8,false)]
  | 25 => [(1,12,true), (3,8,true), (0,16,false), (2,11,false), (5,6,false)]
  | _ => [(0,15,true), (2,9,true), (4,6,true), (1,10,false), (3,7,false)]

def faces : List (U × U × U) :=
  [
    (0,15,26), (0,17,24), (0,20,22), (1,12,25), (1,14,24),
    (1,18,23), (2,9,26), (2,19,21), (3,8,25), (3,13,23),
    (4,6,26), (4,11,23), (4,16,21), (5,7,24), (5,10,22),
    (6,14,19), (6,17,18), (7,12,19), (8,9,20), (8,15,18),
    (10,11,17), (10,13,16), (11,14,15), (0,16,25), (0,19,23),
    (1,10,26), (1,20,21), (2,11,25), (2,13,24), (2,18,22),
    (3,7,26), (3,14,22), (3,17,21), (4,8,24), (4,12,22),
    (5,6,25), (5,9,23), (5,15,21), (6,13,20), (7,11,20),
    (7,16,18), (8,10,19), (9,12,17), (9,14,16), (12,13,15)]

def pos : List ℕ := [431,483,562,1078,1131,1238,1727,1992,2428,2561,3104,3236,3369,3858,
    3937,4771,4851,5446,6095,6255,7604,7657,8412]

def neg : List ℕ := [457,536,1025,1290,1780,1833,1966,2402,2587,2667,3156,3262,
    3832,3911,4071,4745,5420,5553,6121,6902,6955,9114]

def code (i j k : U) : ℕ :=
  let u := min i (min j k)
  let v := max i (max j k)
  729*u.val + 27*(i.val+j.val+k.val-u.val-v.val) + v.val

def cInt (i j k : U) : ℤ :=
  if (pos.contains (code i j k)) then 1
  else if (neg.contains (code i j k)) then -1 else 0

def entry (j k : U) (p : Link) : ℤ :=
  (if p.1 = j ∧ p.2.1 = k then (if p.2.2 then 1 else -1) else 0) +
  (if p.1 = k ∧ p.2.1 = j then (if p.2.2 then 1 else -1) else 0)

def slice (i j k : U) : ℤ := ((links i).map (entry j k)).sum

def ord (a b c : U) : Prop :=
  slice a b c = cInt a b c ∧ slice a c b = cInt a c b ∧
  slice b c a = cInt b c a ∧ slice b a c = cInt b a c ∧
  slice c a b = cInt c a b ∧ slice c b a = cInt c b a

instance ordDec (a b c : U) : Decidable (ord a b c) := by unfold ord; infer_instance

def digit (z : ℕ) : U := ⟨z % 27, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem ord_check : (pos ++ neg).all (fun z =>
    decide (ord (digit (z/729)) (digit (z/27)) (digit z))) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem link_check : ∀ i : U, (links i).all (fun p =>
    decide (slice i p.1 p.2.1 = cInt i p.1 p.2.1 ∧
      slice i p.2.1 p.1 = cInt i p.2.1 p.1)) = true := by
  decide +kernel

theorem C_tag {K : Type} [Field K] (i j k : U) : (C i j k : K) = (cInt i j k : K) := by
  simp only [C, cInt, List.contains_iff_mem, pos, neg, code, Int.cast_ite,
    Int.cast_neg, Int.cast_one, Int.cast_zero]

theorem order_of_code (a b c : U) (hz : 729 * a.val + 27 * b.val + c.val ∈ pos ++ neg) :
    ord a b c := by
  have h := of_decide_eq_true (List.all_eq_true.mp ord_check _ hz)
  rw [show digit ((729 * a.val + 27 * b.val + c.val) / 729) = a by
        apply Fin.ext; simp only [digit]; omega,
      show digit ((729 * a.val + 27 * b.val + c.val) / 27) = b by
        apply Fin.ext; simp only [digit]; omega,
      show digit (729 * a.val + 27 * b.val + c.val) = c by
        apply Fin.ext; simp only [digit]; omega] at h
  exact h

theorem perm_order (i j k : U) (hz : code i j k ∈ pos ++ neg) :
    slice i j k = cInt i j k := by
  unfold code at hz
  have h (a b c : U) (he : 729 * (min i (min j k)).val +
      27 * (i.val+j.val+k.val-(min i (min j k)).val-(max i (max j k)).val) +
      (max i (max j k)).val = 729*a.val + 27*b.val + c.val) :
      ord a b c := order_of_code a b c (he ▸ hz)
  rcases le_total i j with h₁ | h₁
  · rcases le_total j k with h₂ | h₂
    · exact (h i j k (by
        rw [min_eq_left h₂, max_eq_right h₂, min_eq_left h₁, max_eq_right (le_trans h₁ h₂)]
        omega)).1
    · rcases le_total i k with h₃ | h₃
      · exact (h i k j (by
        rw [min_eq_right h₂, max_eq_left h₂, min_eq_left h₃, max_eq_right h₁]
        omega)).2.1
      · exact (h k i j (by
        rw [min_eq_right h₂, max_eq_left h₂, min_eq_right h₃, max_eq_right h₁]
        omega)).2.2.1
  · rcases le_total i k with h₂ | h₂
    · exact (h j i k (by
        rw [min_eq_left (le_trans h₁ h₂), max_eq_right (le_trans h₁ h₂), min_eq_right h₁, max_eq_right h₂]
        omega)).2.2.2.1
    · rcases le_total j k with h₃ | h₃
      · exact (h j k i (by
        rw [min_eq_left h₃, max_eq_right h₃, min_eq_right h₁, max_eq_left h₂]
        omega)).2.2.2.2.1
      · exact (h k j i (by
        rw [min_eq_right h₃, max_eq_left h₃, min_eq_right h₂, max_eq_left h₁]
        omega)).2.2.2.2.2

theorem slice_eq (i j k : U) : slice i j k = cInt i j k := by
  by_cases hz : code i j k ∈ pos ++ neg
  · exact perm_order i j k hz
  have hn : cInt i j k = 0 := by
    simp only [List.mem_append, not_or] at hz
    simp [cInt, hz.1, hz.2]
  by_cases hq : ∃ p ∈ links i, (p.1 = j ∧ p.2.1 = k) ∨ (p.1 = k ∧ p.2.1 = j)
  · obtain ⟨⟨a,b,s⟩, hp, hab⟩ := hq
    have h := of_decide_eq_true (List.all_eq_true.mp (link_check i) _ hp)
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h.1
    · exact h.2
  rw [hn]
  unfold slice
  apply List.sum_eq_zero
  intro z hm
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
  have h := not_or.mp (fun h => hq ⟨p, hp, h⟩)
  simp [entry, h.1, h.2]

end MinRes.Sparse

/- Each supporting triangle has diagonal sum d, and each index lies on five triangles. -/
noncomputable section
namespace MinRes

variable {K : Type} [Field K]

namespace Sparse

def isolates (i j k : U) : Bool :=
  (links i).all (fun p => decide ((p.1 = j → p.2.1 = k) ∧ (p.2.1 = j → p.1 = k)))

def validFace (p : U × U × U) : Bool :=
  let i := p.1
  let j := p.2.1
  let k := p.2.2
  isolates i j k && isolates i k j && isolates j k i && (cInt i j k != 0)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
theorem check_faces : faces.all validFace = true := by decide +kernel

theorem isolated {i j k : U} (hi : isolates i j k = true) {t : U} (ht : t ≠ k) :
    (C i j t : K) = 0 := by
  rw [C_tag, ← slice_eq]
  suffices h : slice i j t = 0 by rw [h, Int.cast_zero]
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
  have h := of_decide_eq_true (List.all_eq_true.mp hi _ hp)
  have h₁ : ¬(p.1 = j ∧ p.2.1 = t) := fun he => ht (he.2.symm.trans (h.1 he.1))
  have h₂ : ¬(p.1 = t ∧ p.2.1 = j) := fun he => ht (he.1.symm.trans (h.2 he.2))
  simp only [entry, ite_eq_right h₁, ite_eq_right h₂, add_zero]

theorem face_diag [CharZero K] (A : U → U → K) (d : K)
    (ha : ∀ i j k : U, (∑ t, (A i t * C t j k + A j t * C i t k +
      A k t * C i j t)) = d * C i j k)
    {i j k : U} (hijk : (i,j,k) ∈ faces) :
    A i i + A j j + A k k = d := by
  have h := List.all_eq_true.mp check_faces _ hijk
  simp only [validFace, Bool.and_eq_true, bne_iff_ne] at h
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := h
  have hc : (C i j k : K) ≠ 0 := by
    rw [C_tag]
    exact_mod_cast h₄
  apply mul_right_cancel₀ hc
  rw [← ha i j k, Finset.sum_add_distrib, Finset.sum_add_distrib, add_mul, add_mul]
  have hx : (∑ t, A i t * C t j k) = A i i * C i j k := by
    apply Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
    intro t _ ht
    rw [C₁₂ t j k, C₂₃ j t k, isolated h₃ ht, mul_zero]
  have hy : (∑ t, A j t * C i t k) = A j j * C i j k := by
    apply Finset.sum_eq_single_of_mem j (Finset.mem_univ _)
    intro t _ ht
    rw [C₂₃ i t k, isolated h₂ ht, mul_zero]
  have hz : (∑ t, A k t * C i j t) = A k k * C i j k := by
    apply Finset.sum_eq_single_of_mem k (Finset.mem_univ _)
    intro t _ ht
    rw [isolated h₁ ht, mul_zero]
  rw [hx, hy, hz]

def verts (p : U × U × U) : List U := [p.1, p.2.1, p.2.2]

def indices : List U := List.ofFn (fun i : U => i)

def five : List U := indices ++ indices ++ indices ++ indices ++ indices

/- A structurally recursive merge with an explicit depth. Only the permutation law is
   needed. Equality of outputs is checked by kernel reduction in the certificates. -/
def combine {α : Type} (le : α → α → Bool) : ℕ → List α → List α → List α
  | 0, l, r => l ++ r
  | _+1, [], r => r
  | _+1, l, [] => l
  | n+1, a::l, b::r =>
    if le a b then a :: combine le n l (b::r) else b :: combine le n (a::l) r

theorem combine_perm {α : Type} (le : α → α → Bool) (n : ℕ) (l r : List α) :
    (combine le n l r).Perm (l ++ r) := by
  induction n generalizing l r with
  | zero => simp only [combine, List.Perm.refl]
  | succ n ih =>
    cases l with
    | nil => simp [combine]
    | cons a l =>
      cases r with
      | nil => simp [combine]
      | cons b r =>
        rw [combine]
        split
        · exact (ih l (b::r)).cons a
        · exact ((ih (a::l) r).cons b).trans List.perm_middle.symm

def arrange {α : Type} (le : α → α → Bool) : ℕ → List α → List α
  | 0, l => l
  | _+1, [] => []
  | _+1, [a] => [a]
  | n+1, a::b::l =>
    let k := (l.length + 2) / 2
    combine le (l.length + 2) (arrange le n ((a::b::l).take k)) (arrange le n ((a::b::l).drop k))

theorem arrange_perm {α : Type} (le : α → α → Bool) (n : ℕ) (l : List α) :
    (arrange le n l).Perm l := by
  induction n generalizing l with
  | zero => simp only [arrange, List.Perm.refl]
  | succ n ih =>
    match l with
    | [] => simp [arrange]
    | [a] => simp [arrange]
    | a::b::l =>
      rw [arrange]
      apply (combine_perm _ _ _ _).trans
      apply ((ih _).append (ih _)).trans
      rw [List.take_append_drop]

def leV (i j : U) : Bool := decide (i.val ≤ j.val)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
theorem incidences : (faces.flatMap verts).Perm five := by
  have h : arrange leV 8 (faces.flatMap verts) = arrange leV 8 five := by decide +kernel
  exact ((arrange_perm leV 8 _).symm.trans (h ▸ arrange_perm leV 8 five))

theorem sum_inc (u : U → K) (d : K) (l : List (U × U × U))
    (hl : ∀ i j k, (i,j,k) ∈ l → u i + u j + u k = d) :
    ((l.flatMap verts).map u).sum = l.length * d := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨i,j,k⟩ := p
    have he := ih (fun a b c hp => hl a b c (List.mem_cons_of_mem _ hp))
    simp only [List.flatMap_cons, List.map_append, List.sum_append, he, verts,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, Nat.cast_add,
      Nat.cast_one, add_zero]
    linear_combination hl i j k (by simp)

end Sparse

open Sparse in
theorem tr_stab [CharZero K] (A : U → U → K) (d : K)
    (ha : ∀ i j k : U, (∑ t, (A i t * C t j k + A j t * C i t k +
      A k t * C i j t)) = d * C i j k) : (∑ i, A i i) = 9 * d := by
  have e := sum_inc (fun i => A i i) d faces (fun _ _ _ hp => face_diag A d ha hp)
  rw [(incidences.map _).sum_eq, show faces.length = 45 by rfl] at e
  simp only [five, indices, List.map_append, List.sum_append, List.map_ofFn, List.sum_ofFn,
    Function.comp_apply] at e
  norm_num at e
  linear_combination e / 5

end MinRes
end

/- A signed monomial list represents an ordinary commutative polynomial. Sorting
   is used only to witness equality of the positive and negative multisets. -/
noncomputable section
namespace MinRes.Sparse

abbrev Atom := Bool × List U
abbrev Poly := List Atom

def negPoly (p : Poly) : Poly := p.map fun a => (!a.1, a.2)

def times (s : Bool) (p q : Poly) : Poly :=
  p.flatMap fun a => q.map fun b => ((s == a.1) == b.1, a.2 ++ b.2)

def adj (x : U → Poly) (i : U) : Poly :=
  (links i).flatMap fun p => times p.2.2 (x p.1) (x p.2.1)

def vx (i : U) : Poly := [(true,[i])]

def total : Poly :=
  indices.flatMap fun i => times true (vx i) (adj vx i)

def key (l : List U) : ℕ := l.foldl (fun a i => 27 * a + i.val) 0

def leM (l r : List U) : Bool := decide (key l ≤ key r)

def terms (s : Bool) (p : Poly) : List (List U) :=
  p.filterMap fun a => if a.1 == s then some (arrange leV 2 a.2) else none

def balanced (p : Poly) : Prop :=
  arrange leM 8 (terms true p) = arrange leM 8 (terms false p)

instance balancedDec (p : Poly) : Decidable (balanced p) := by unfold balanced; infer_instance

def cub : Poly :=
  [
    (true,[0,15,26]), (true,[0,17,24]), (true,[0,20,22]),
    (true,[1,12,25]), (true,[1,14,24]), (true,[1,18,23]),
    (true,[2,9,26]), (true,[2,19,21]), (true,[3,8,25]),
    (true,[3,13,23]), (true,[4,6,26]), (true,[4,11,23]),
    (true,[4,16,21]), (true,[5,7,24]), (true,[5,10,22]),
    (true,[6,14,19]), (true,[6,17,18]), (true,[7,12,19]),
    (true,[8,9,20]), (true,[8,15,18]), (true,[10,11,17]),
    (true,[10,13,16]), (true,[11,14,15]), (false,[0,16,25]),
    (false,[0,19,23]), (false,[1,10,26]), (false,[1,20,21]),
    (false,[2,11,25]), (false,[2,13,24]), (false,[2,18,22]),
    (false,[3,7,26]), (false,[3,14,22]), (false,[3,17,21]),
    (false,[4,8,24]), (false,[4,12,22]), (false,[5,6,25]),
    (false,[5,9,23]), (false,[5,15,21]), (false,[6,13,20]),
    (false,[7,11,20]), (false,[7,16,18]), (false,[8,10,19]),
    (false,[9,12,17]), (false,[9,14,16]), (false,[12,13,15])]

def diff (i : U) : Poly := adj (adj vx) i ++ times false (vx i) cub

def normDiff : Poly := total ++ negPoly (cub ++ cub ++ cub)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem norm_check : balanced normDiff := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 300000000 in
theorem diff_check : ∀ i : U, balanced (diff i) := by decide +kernel

end MinRes.Sparse
end

noncomputable section
namespace MinRes

variable {K : Type} [Field K]

namespace Sparse

def coeff (s : Bool) : K := if s then 1 else -1

def mono (x : V K) (l : List U) : K := (l.map x).prod

def atomVal (x : V K) (a : Atom) : K := coeff a.1 * mono x a.2

def value (x : V K) (p : Poly) : K := (p.map (atomVal x)).sum

def P (x : V K) (i : U) : K :=
  ((links i).map (fun p => coeff p.2.2 * x p.1 * x p.2.1)).sum

theorem value_append (x : V K) (p q : Poly) :
    value x (p ++ q) = value x p + value x q := by
  simp only [value, List.map_append, List.sum_append]

theorem value_flat {α : Type} (x : V K) (p : List α) (f : α → Poly) :
    value x (p.flatMap f) = (p.map (fun a => value x (f a))).sum := by
  induction p with
  | nil => simp [value]
  | cons a p ih => simp only [List.flatMap_cons, value_append, ih, List.map_cons, List.sum_cons]

theorem atom_mul (x : V K) (s : Bool) (a b : Atom) :
    atomVal x ((s == a.1) == b.1, a.2 ++ b.2) =
      coeff s * atomVal x a * atomVal x b := by
  have hc : (coeff ((s == a.1) == b.1) : K) = coeff s * coeff a.1 * coeff b.1 := by
    cases s <;> cases ha : a.1 <;> cases hb : b.1 <;> simp [coeff]
  simp only [atomVal, mono, List.map_append, List.prod_append, hc]
  ring

theorem value_times (x : V K) (s : Bool) (p q : Poly) :
    value x (times s p q) = coeff s * value x p * value x q := by
  rw [times, value_flat]
  simp only [value, List.map_map, Function.comp_def, atom_mul,
    List.sum_map_mul_left, List.sum_map_mul_right]

theorem value_neg (x : V K) (p : Poly) : value x (negPoly p) = -value x p := by
  induction p with
  | nil => simp [value, negPoly]
  | cons a l ih =>
    obtain ⟨s,m⟩ := a
    unfold value negPoly at ih
    cases s <;> simp only [value, negPoly, List.map_cons, List.sum_cons, ih] <;>
      simp [atomVal, coeff] <;> ring

theorem mono_arrange (x : V K) (m : List U) : mono x (arrange leV 2 m) = mono x m :=
  ((arrange_perm leV 2 m).map x).prod_eq

theorem value_parts (x : V K) (p : Poly) :
    value x p = ((terms true p).map (mono x)).sum - ((terms false p).map (mono x)).sum := by
  induction p with
  | nil => simp [value, terms]
  | cons a l ih =>
    obtain ⟨s,m⟩ := a
    unfold value terms at ih
    cases s <;> simp only [value, terms, List.map_cons, List.sum_cons, ih, List.filterMap_cons] <;>
      simp [atomVal, coeff, mono_arrange] <;> ring

theorem balanced_zero (x : V K) (p : Poly) (hp : balanced p) : value x p = 0 := by
  rw [value_parts]
  apply sub_eq_zero.mpr
  have ht := arrange_perm leM 8 (terms true p)
  have hf := arrange_perm leM 8 (terms false p)
  unfold balanced at hp
  rw [hp] at ht
  exact ((ht.symm.trans hf).map (mono x)).sum_eq

theorem value_var (x : V K) (i : U) : value x (vx i) = x i := by
  simp [value, vx, atomVal, coeff, mono]

theorem value_adj (x : V K) (y : U → Poly) (i : U) :
    value x (adj y i) = P (fun j => value x (y j)) i := by
  simp only [adj, value_flat, value_times, P]

theorem value_total (x : V K) : value x total = ∑ i, x i * P x i := by
  simp only [total, value_flat, value_times, value_var, value_adj, coeff, ↓reduceIte,
    one_mul, indices, List.map_ofFn, List.sum_ofFn, Function.comp_apply]

theorem compose_P (x : V K) (i : U) : P (P x) i = x i * value x cub := by
  have he := balanced_zero x (diff i) (diff_check i)
  simp only [diff, value_append, value_adj, value_var, value_times, coeff, Bool.false_eq_true,
    ↓reduceIte] at he
  linear_combination he

theorem total_P (x : V K) : (∑ i, x i * P x i) = 3 * value x cub := by
  have he := balanced_zero x normDiff norm_check
  rw [normDiff, value_append, value_neg, value_append, value_append, value_total] at he
  linear_combination he

theorem single_pair (x : V K) (a b : U) (s : ℤ) :
    (∑ j, ∑ k, x k * ((if a = j ∧ b = k then s else 0 : ℤ) : K) * x j) =
      x b * s * x a := by
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
    · simp
    · intro k _ hk
      simp [Ne.symm hk]
  · intro j _ hj
    simp [Ne.symm hj]

theorem entry_sum (x : V K) (p : Link) :
    (∑ j, ∑ k, x k * (entry j k p : K) * x j) = 2 * (coeff p.2.2 * x p.1 * x p.2.1) := by
  simp only [entry, Int.cast_add, mul_add, add_mul, Finset.sum_add_distrib]
  rw [single_pair]
  simp_rw [and_comm (a := p.1 = _) (b := p.2.1 = _)]
  rw [single_pair]
  simp only [coeff, Int.cast_ite, Int.cast_neg, Int.cast_one]
  ring

theorem list_sum (x : V K) (l : List Link) :
    (∑ j, ∑ k, x k * ((l.map (entry j k)).sum : K) * x j) =
      2 * (l.map (fun p => coeff p.2.2 * x p.1 * x p.2.1)).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons, Int.cast_add, mul_add, add_mul,
      Finset.sum_add_distrib, entry_sum, ih]

theorem h_eq (x : V K) (i : U) : h x i = 2 * P x i := by
  unfold h b P
  simp only [Finset.sum_mul]
  rw [← list_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [C₁₂ k i j, C₂₃ i k j, C_tag, ← slice_eq]
  rfl

theorem norm_eq (x : V K) : N x = 6 * value x cub := by
  calc
    N x = 2 * ∑ i, x i * P x i := by simp only [N, h_eq, Finset.mul_sum, mul_left_comm _ (2 : K)]
    _ = 6 * value x cub := by rw [total_P]; ring

end Sparse

open Sparse in
theorem h_h (x : V K) (i : U) : 3 * h (h x) i = 4 * N x * x i := by
  have hh : h x = (2 : K) • P x := funext (h_eq x)
  rw [hh, h_smul, h_eq, compose_P, norm_eq]
  ring

end MinRes
end
