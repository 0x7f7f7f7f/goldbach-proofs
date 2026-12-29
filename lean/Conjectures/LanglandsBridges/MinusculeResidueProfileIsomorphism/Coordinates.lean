import Mathlib

/- The frozen coordinates, the four grades and reconstruction from central entries. -/

/- Definitions transcribed from the frozen Langlands Bridges minuscule residue profile task.
   J. Liu, Global Langlands functoriality over function fields, liuxiv 2612.0205v1,
   Theorem 32.12(2), with the edge rules of 32.11 and 30.3.
   https://jihaoliu.org/abs/2612.0205v1/ -/
noncomputable section
open scoped Classical
namespace MinRes

abbrev U := Fin 27
abbrev W := Fin 56
abbrev I (r : ℕ) := Fin r
abbrev G (r : ℕ) := I r × I r
abbrev V (K : Type) := U → K
abbrev M (K : Type) := W → W → K
abbrev Y (K : Type) (r : ℕ) := (I r → W) → List (G r) → K

variable {K : Type} {r : ℕ}

def g (i : W) : ℕ :=
  if i = 0 then 0 else if i.val ≤ 27 then 1 else if i.val ≤ 54 then 2 else 3

def idx (i : W) : U := ⟨(i.val - 1) % 27, Nat.mod_lt _ (by decide)⟩

def test (X : Y K r) (P : G r → M K → Prop) : Prop :=
  ∀ p : G r, p.1 ≠ p.2 → ∀ (c : I r → W) (H : List (G r)), P p (fun i j =>
    X (Function.update (Function.update c p.1 i) p.2 j) (p :: H))

variable [Field K]

def C (i j k : U) : K :=
  let u := min i (min j k)
  let v := max i (max j k)
  let z := 729*u.val + 27*(i.val+j.val+k.val-u.val-v.val) + v.val
  if z ∈ [431,483,562,1078,1131,1238,1727,1992,2428,2561,3104,3236,3369,3858,
    3937,4771,4851,5446,6095,6255,7604,7657,8412] then (1 : K)
  else if z ∈ [457,536,1025,1290,1780,1833,1966,2402,2587,2667,3156,3262,
    3832,3911,4071,4745,5420,5553,6121,6902,6955,9114] then -1 else 0

def b (v : V K) (i j : U) : K := ∑ k, v k * C k i j

def ev (x : V K) (a : W) : K :=
  let h := fun i : U => ∑ j, b x i j * x j
  if g a = 0 then ∑ i, x i * h i
  else if g a = 1 then 3 * h (idx a)
  else if g a = 2 then 3 * x (idx a) else 1

def cart (F : M K) : Prop := ∀ x : V K, (∑ i, ∑ j, F i j * ev x i * ev x j) = 0

def B (v l : V K) (A : U → U → K) (i j : W) : K :=
  let p := idx i
  let q := idx j
  if g i = 0 ∧ g j = 2 then -l q / 5
  else if g i = 0 ∧ g j = 3 then -(∑ t, A t t) / 3
  else if g i = 1 ∧ g j = 1 then b l p q / 10
  else if g i = 1 ∧ g j = 2 then A q p
  else if g i = 1 ∧ g j = 3 then -3 * v p / 2
  else if g i = 2 ∧ g j = 2 then b v p q else 0

def raw (s : W → W → Prop) (F : M K) : Prop :=
  ∃ (v l : V K) (A : U → U → K) (d : K),
    (∀ i j k : U, (∑ t, (A i t * C t j k + A j t * C i t k +
      A k t * C i j t)) = d * C i j k) ∧
    ∀ i j, s i j → F i j = if g i ≤ g j then B v l A i j else B v l A j i

def drop (p : G r) (f : List (G r) → K) (w : List (G r)) : K :=
  let h := fun i : I r => if i = p.2 then p.1 else i
  ∑ j : Fin w.length,
    if p.1 ≠ p.2 ∧ (w.get j = p ∨ w.get j = p.swap) then
      (-1 : K) ^ j.val * f ((w.eraseIdx j.val).map (Prod.map h h)) else 0

def eval (w H : List (G r)) : K :=
  H.foldr drop (fun a => if a = [] then 1 else 0) w

def edge (j : ℕ) : Submodule K (List (G r) → K) :=
  Submodule.span K {f : List (G r) → K | ∃ w : List (G r), w.length = j ∧ f = eval w}

def base (j : ℕ) (s : Equiv.Perm (I r) → Prop) (X : Y K r) : Prop :=
  (∀ c, X c ∈ edge j) ∧
  ∀ σ : Equiv.Perm (I r), s σ → ∀ (c : I r → W) (H : List (G r)),
    X (c ∘ σ.symm) (H.map (Prod.map σ σ)) = X c H

def full (_ : G r) : M K → Prop := raw (fun _ _ => True)

def top (n : ℕ) (X : Y K r) : Prop :=
  base (r-1) (fun _ => True) X ∧ test X full ∧
  ∀ c : I r → W, (∑ i, g (c i)) ≠ n → X c = 0

def cut (d : I r → ℕ) (X : Y K r) (c : I r → W) : List (G r) → K :=
  if g ∘ c = d then X c else 0

def mixed (d : I r → ℕ) (X : Y K r) : Prop :=
  cut d X = X ∧ base (r-1) (fun σ => d ∘ σ = d) X ∧
  test X (fun p => raw (fun i j => g i = d p.1 ∧ g j = d p.2))

end MinRes
end

namespace MinRes

def w₁ (i : U) : W := (i.castAdd 27).succ.castSucc
def w₂ (i : U) : W := (Fin.natAdd 27 i).succ.castSucc

@[simp] theorem g_zero : g 0 = 0 := rfl
@[simp] theorem g_last : g 55 = 3 := rfl

@[simp] theorem g_w₁ (i : U) : g (w₁ i) = 1 := by
  have h : (w₁ i).val = i.val + 1 := rfl
  have hi : i.val < 27 := i.isLt
  have hn : w₁ i ≠ 0 := by
    intro he
    have hz : i.val + 1 = 0 := congrArg Fin.val he
    omega
  rw [g, ite_eq_right hn, ite_eq_left (by omega)]

@[simp] theorem g_w₂ (i : U) : g (w₂ i) = 2 := by
  have h : (w₂ i).val = 27 + i.val + 1 := rfl
  have hi : i.val < 27 := i.isLt
  have hn : w₂ i ≠ 0 := by
    intro he
    have hz : 27 + i.val + 1 = 0 := congrArg Fin.val he
    omega
  rw [g, ite_eq_right hn, ite_eq_right (by omega), ite_eq_left (by omega)]

@[simp] theorem idx_w₁ (i : U) : idx (w₁ i) = i := by
  apply Fin.ext
  change (i.val + 1 - 1) % 27 = i.val
  rw [Nat.add_sub_cancel, Nat.mod_eq_of_lt i.isLt]

@[simp] theorem idx_w₂ (i : U) : idx (w₂ i) = i := by
  apply Fin.ext
  change (27 + i.val + 1 - 1) % 27 = i.val
  rw [Nat.add_sub_cancel, Nat.add_mod_left, Nat.mod_eq_of_lt i.isLt]

theorem sum_W {A : Type} [AddCommMonoid A] (f : W → A) :
    (∑ i, f i) = f 0 + (∑ i, f (w₁ i)) + (∑ i, f (w₂ i)) + f 55 := by
  rw [Fin.sum_univ_castSucc (n := 55), Fin.sum_univ_succ (n := 54),
    Fin.sum_univ_add (a := 27) (b := 27), ← add_assoc]
  rfl

theorem g_le (i : W) : g i ≤ 3 := by
  unfold g
  split_ifs <;> decide

theorem W_cases (a : W) : a = 0 ∨ (∃ i, a = w₁ i) ∨ (∃ i, a = w₂ i) ∨ a = 55 := by
  have ha : a.val < 56 := a.isLt
  by_cases h : a.val = 0
  · exact Or.inl (Fin.ext h)
  by_cases h1 : a.val ≤ 27
  · refine Or.inr (Or.inl ⟨⟨a.val-1, by omega⟩, Fin.ext ?_⟩)
    change a.val = a.val - 1 + 1
    omega
  by_cases h2 : a.val ≤ 54
  · refine Or.inr (Or.inr (Or.inl ⟨⟨a.val-28, by omega⟩, Fin.ext ?_⟩))
    change a.val = 27 + (a.val - 28) + 1
    omega
  · exact Or.inr (Or.inr (Or.inr (Fin.ext (show a.val = 55 by omega))))

end MinRes

namespace MinRes

private def cTag (i j k : U) : ℤ :=
  let u := min i (min j k)
  let v := max i (max j k)
  let z := 729*u.val + 27*(i.val+j.val+k.val-u.val-v.val) + v.val
  if z ∈ [431,483,562,1078,1131,1238,1727,1992,2428,2561,3104,3236,3369,3858,
    3937,4771,4851,5446,6095,6255,7604,7657,8412] then (1 : ℤ)
  else if z ∈ [457,536,1025,1290,1780,1833,1966,2402,2587,2667,3156,3262,
    3832,3911,4071,4745,5420,5553,6121,6902,6955,9114] then -1 else 0

def recL : U → U := ![15, 12, 9, 8, 6, 7, 4, 5, 3, 2, 5, 4, 1, 3, 1, 0, 4, 0, 1, 2, 0, 2, 0, 1, 0, 1, 0]
def recR : U → U := ![26, 25, 26, 25, 26, 24, 26, 24, 25, 26, 22, 23, 25, 23, 24, 26, 21, 24, 23, 21, 22, 19, 20, 18, 17, 12, 15]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem cTag_rec : ∀ i j : U, cTag j (recL i) (recR i) = if j = i then 1 else 0 := by
  decide +kernel

variable {K : Type} [Field K]

private theorem C_tag (i j k : U) : (C i j k : K) = (cTag i j k : K) := by
  simp only [C, cTag, apply_ite Int.cast, Int.cast_one, Int.cast_neg, Int.cast_zero]

theorem C_rec (i j : U) : (C j (recL i) (recR i) : K) = if j = i then 1 else 0 := by
  rw [C_tag, cTag_rec]
  split <;> simp

theorem b_rec (v : V K) (i : U) : b v (recL i) (recR i) = v i := by
  simp [b, C_rec]

theorem b_injective : Function.Injective (b (K := K)) := by
  intro v w he
  funext i
  rw [← b_rec v i, ← b_rec w i, he]

end MinRes

noncomputable section
open scoped Classical
namespace MinRes

variable {K : Type} {r : ℕ}

def mid (a : W) : Prop := g a = 1 ∨ g a = 2

@[simp] theorem mid_w₁ (i : U) : mid (w₁ i) := Or.inl (g_w₁ i)
@[simp] theorem mid_w₂ (i : U) : mid (w₂ i) := Or.inr (g_w₂ i)
@[simp] theorem not_mid_zero : ¬ mid 0 := by simp [mid]
@[simp] theorem not_mid_last : ¬ mid 55 := by simp [mid]

def recolor (c : I r → W) (p : G r) (i j : W) : I r → W :=
  Function.update (Function.update c p.1 i) p.2 j

def residue (X : Y K r) (c : I r → W) (p : G r) (H : List (G r)) : M K :=
  fun i j => X (recolor c p i j) (p :: H)

@[simp] theorem recolor_left (c : I r → W) {p : G r} (hp : p.1 ≠ p.2) (i j : W) :
    recolor c p i j p.1 = i := by simp [recolor, hp]

@[simp] theorem recolor_right (c : I r → W) (p : G r) (i j : W) :
    recolor c p i j p.2 = j := by simp [recolor]

theorem recolor_else (c : I r → W) (p : G r) (i j : W) (a : I r)
    (ha : a ≠ p.1) (hb : a ≠ p.2) : recolor c p i j a = c a := by
  simp [recolor, ha, hb]

@[simp] theorem recolor_self (c : I r → W) (p : G r) :
    recolor c p (c p.1) (c p.2) = c := by
  simp only [recolor, Function.update_eq_self]

variable [Field K]

theorem raw_zero (s : W → W → Prop) : raw s (0 : M K) := by
  refine ⟨0, 0, 0, 0, ?_, ?_⟩
  · intros; simp
  · intros; simp [B, b]

theorem raw_restrict {s t : W → W → Prop} {F D : M K}
    (hf : raw s F) (sub : ∀ i j, t i j → s i j)
    (he : ∀ i j, t i j → D i j = F i j) : raw t D := by
  obtain ⟨v, l, A, δ, hA, hm⟩ := hf
  exact ⟨v, l, A, δ, hA, fun i j h => (he i j h).trans (hm i j (sub i j h))⟩

def pack (v l : V K) (A : U → U → K) (i j : W) : K :=
  if g i ≤ g j then B v l A i j else B v l A j i

variable (v l : V K) (A : U → U → K) (i j : U)

theorem pack_11 : pack v l A (w₁ i) (w₁ j) = b l i j / 10 := by
  norm_num [pack, B]

theorem pack_12 : pack v l A (w₁ i) (w₂ j) = A j i := by
  norm_num [pack, B]

theorem pack_22 : pack v l A (w₂ i) (w₂ j) = b v i j := by
  norm_num [pack, B]

theorem pack_02 : pack v l A 0 (w₂ j) = -l j / 5 := by
  norm_num [pack, B]

theorem pack_13 : pack v l A (w₁ i) 55 = -3 * v i / 2 := by
  norm_num [pack, B]

theorem pack_03 : pack v l A 0 55 = -(∑ t, A t t) / 3 := by
  norm_num [pack, B]

theorem raw_iff_pack {F : M K} : raw (fun _ _ => True) F ↔
    ∃ (u w : V K) (D : U → U → K) (d : K),
      (∀ a b c : U, (∑ t, (D a t * C t b c + D b t * C a t c +
        D c t * C a b t)) = d * C a b c) ∧ F = pack u w D := by
  constructor
  · rintro ⟨u, w, D, d, hD, hF⟩
    exact ⟨u, w, D, d, hD, funext fun a => funext fun b => hF a b trivial⟩
  · rintro ⟨u, w, D, d, hD, rfl⟩
    exact ⟨u, w, D, d, hD, fun _ _ _ => rfl⟩

variable [CharZero K]

theorem raw_ext {F D : M K} (hf : raw (fun _ _ => True) F)
    (hd : raw (fun _ _ => True) D) (he : ∀ a b, mid a → mid b → F a b = D a b) :
    F = D := by
  obtain ⟨v₁, l₁, A₁, _, _, hf⟩ := hf
  obtain ⟨v₂, l₂, A₂, _, _, hd⟩ := hd
  have h : ∀ a b, mid a → mid b → pack v₁ l₁ A₁ a b = pack v₂ l₂ A₂ a b :=
    fun a b ha hb => (hf a b trivial).symm.trans ((he a b ha hb).trans (hd a b trivial))
  have hv : v₁ = v₂ := by
    apply b_injective
    funext a b
    simpa only [pack_22] using h (w₂ a) (w₂ b) (mid_w₂ a) (mid_w₂ b)
  have hl : l₁ = l₂ := by
    apply b_injective
    funext a b
    have eq := h (w₁ a) (w₁ b) (mid_w₁ a) (mid_w₁ b)
    rw [pack_11, pack_11] at eq
    exact (div_left_inj₀ (by norm_num : (10 : K) ≠ 0)).mp eq
  have hA : A₁ = A₂ := by
    funext a b
    simpa only [pack_12] using h (w₁ b) (w₂ a) (mid_w₁ b) (mid_w₂ a)
  subst v₂ l₂ A₂
  funext a b
  exact (hf a b trivial).trans (hd a b trivial).symm

theorem raw_02 {F : M K} (hF : raw (fun _ _ => True) F) (a : U) :
    F 0 (w₂ a) = -2 * F (w₁ (recL a)) (w₁ (recR a)) := by
  obtain ⟨v, l, A, _, _, h⟩ := hF
  have h' : ∀ x y, F x y = pack v l A x y := fun x y => h x y trivial
  rw [h', h', pack_02, pack_11, b_rec]
  ring

omit [CharZero K] in
theorem raw_13 {F : M K} (hF : raw (fun _ _ => True) F) (a : U) :
    F (w₁ a) 55 = -3 * F (w₂ (recL a)) (w₂ (recR a)) / 2 := by
  obtain ⟨v, l, A, _, _, h⟩ := hF
  have h' : ∀ x y, F x y = pack v l A x y := fun x y => h x y trivial
  rw [h', h', pack_13, pack_22, b_rec]

omit [CharZero K] in
theorem raw_03 {F : M K} (hF : raw (fun _ _ => True) F) :
    F 0 55 = -(∑ a, F (w₁ a) (w₂ a)) / 3 := by
  obtain ⟨v, l, A, _, _, h⟩ := hF
  have h' : ∀ x y, F x y = pack v l A x y := fun x y => h x y trivial
  simp_rw [h', pack_03, pack_12]

end MinRes
end

noncomputable section
open scoped Classical
namespace MinRes

variable {K : Type} [Field K]

def h (x : V K) (i : U) : K := ∑ j, b x i j * x j

def N (x : V K) : K := ∑ i, x i * h x i

theorem C₁₂ (i j k : U) : (C i j k : K) = C j i k := by
  unfold C
  rw [min_left_comm i j k, max_left_comm i j k, Nat.add_comm i.val j.val]

theorem C₂₃ (i j k : U) : (C i j k : K) = C i k j := by
  unfold C
  rw [min_comm j k, max_comm j k, Nat.add_right_comm i.val j.val k.val]

theorem b_comm (v : V K) (i j : U) : b v i j = b v j i := by
  unfold b
  exact Finset.sum_congr rfl fun t _ => by rw [C₂₃ t i j]

theorem h_smul (a : K) (x : V K) (i : U) :
    h (a • x) i = a ^ 2 * h x i := by
  simp only [h, b, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem N_smul (a : K) (x : V K) : N (a • x) = a ^ 3 * N x := by
  simp only [N, h_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem b_contract (v x : V K) :
    (∑ i, ∑ j, b v i j * x i * x j) = ∑ t, v t * h x t := by
  simp only [h, b, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [show ∀ j : U, (∑ i, ∑ k, v k * C k i j * x i * x j) =
    ∑ k, ∑ i, v k * C k i j * x i * x j from fun _ => Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [C₂₃ k i j, C₁₂ k j i]
  ring

end MinRes
end
