import Mathlib

/-!
Root data, signed words and their positive coordinates.

Splitting a word between opposite Borels reduces the vanishing condition
to a positive translate. Collection in the supplied order raises the
minimum height of the error after every pass.

The signed word reduction adapts the Apache-2.0 Goldbach modules
E8IntegralCartanObstruction.BruhatDefs and .Bruhat to arbitrary ranks and
higher commutator factors.
-/

section

noncomputable section
open scoped Classical
namespace Jet

def lengthAt (p : ℕ) {r : ℕ} (i : Fin r) : ℤ :=
  if p = 2 ∧ i.val < 2 then 2 else 1

def edgeAt (p : ℕ) {r : ℕ} (i j : Fin r) : Prop :=
  if p = 2 then i.val + 1 = j.val else
  (i.val = 0 ∧ j.val ∈ ([1, 2, 4] : List ℕ)) ∨
  (i.val = 2 ∧ j.val = 3) ∨ (4 ≤ i.val ∧ i.val + 1 = j.val)

def form (p : ℕ) {r : ℕ} (x y : Fin r → ℤ) : ℤ :=
  (∑ i, lengthAt p i * x i * y i) -
  (∑ i : Fin r, ∑ j : Fin r, if edgeAt p i j then lengthAt p i * x i * y j else 0)

structure Data where
  p : ℕ
  r : ℕ
  n : ℕ
  cases : (p = 2 ∧ r = 4 ∧ n = 24) ∨
    (p = 3 ∧ ((r = 7 ∧ n = 63) ∨ (r = 8 ∧ n = 120)))
  a : Fin n → Fin r → ℤ
  inj : Function.Injective a
  arr : ∀ v : Fin r → ℤ, (v ∈ Set.range a ↔
    (∀ i, 0 ≤ v i) ∧ (form p v v = 1 ∨ (p = 2 ∧ form p v v = 2)))

namespace Data
variable (D : Data)
abbrev I := Fin D.n
abbrev V := Fin D.r → ℤ
abbrev J := Fin D.r ⊕ (Bool × D.I)
abbrev len (i : Fin D.r) := lengthAt D.p i
abbrev B (x y : D.V) := form D.p x y
def ht (x : D.V) := ∑ i, x i
def root : D.J → D.V := Sum.elim (fun _ => 0)
  (fun t => if t.1 then D.a t.2 else -(D.a t.2))
def rt (v : D.V) := v ∈ Set.range D.a ∨ -v ∈ Set.range D.a
def e (i j : Fin D.r) : ℤ := if i = j then 1 else 0
def lev (v : D.V) := ∀ i : Fin D.r, (if D.p = 2 then i.val = 0 else 6 ≤ i.val) → v i = 0
def wt (i : D.I) := (D.ht (D.a i)).toNat
def step {S : Type} [CommRing S] (u : D.V) (t : S) : Matrix D.J D.J S :=
  Matrix.of fun l j : D.J =>
    let v := D.root j
    (if l = j then (1 : S) else 0) +
    match j with
    | Sum.inl q =>
        let z := (D.B u (D.e q) + D.B (D.e q) u) / D.len q
        if D.root l = u then -(z : S) * t else 0
    | Sum.inr _ =>
        if v = -u then
          (match l with
          | Sum.inl q =>
              let z := u q * D.len q / D.B u u
              (-(z : S) * t)
          | Sum.inr _ => if D.root l = u then t ^ 2 else 0)
        else
          let b := ((Finset.range 3).filter (fun i =>
            D.rt (v - (i + 1) • u))).card
          let sign : S := if D.B u v % 2 = 0 then 1 else -1
          ∑ d ∈ Finset.Icc (1 : ℕ) 3,
            if D.root l = v + d • u then sign * (Nat.choose (b + d) d : S) * t ^ d
            else 0
def g {S : Type} [CommRing S] (x : D.I → S) : Matrix D.J D.J S :=
  (List.ofFn fun i => D.step (D.a i) (x i)).prod
def ξ {S : Type} [CommRing S] (j : D.J) : S := if D.ht (D.root j) = 1 then 1 else 0
def F {k : Type} [CommRing k] (x : D.I → k) : D.J → k := Matrix.vecMul D.ξ (D.g x)
def X {k : Type} [Field k] : Set (D.J → k) := {f |
  (∀ j : D.J, 0 < D.ht (D.root j) → f j = D.ξ j) ∧
  ∃ w : List (D.V × k), (∀ y ∈ w, D.rt y.1) ∧
    ∀ j : D.J, D.ht (D.root j) ≤ 0 →
      Matrix.vecMul f (w.map (fun y => D.step y.1 y.2)).prod j = 0}

end Data
end Jet

end
end

section

/-!
Bruhat reduction for the mixed pair of opposite Borels. Adapted from the
Goldbach modules Conjectures.LanglandsBridges.E8IntegralCartanObstruction.
BruhatDefs and .Bruhat, Apache-2.0. The left group is positive, the right
group is negative and the commutator may be an arbitrary higher root word.
-/
noncomputable section
open scoped Classical

namespace Jet.Data

variable (D : Jet.Data) {k : Type} [Field k]

def refl (i : Fin D.r) (u : D.V) :=
  u - ((D.B u (D.e i) + D.B (D.e i) u) / D.len i) • D.e i

def nRep (i : Fin D.r) (t : k) :=
  D.step (D.e i) t * D.step (-(D.e i)) t⁻¹ * D.step (D.e i) t

def upper : Submonoid (Matrix D.J D.J k) :=
  Submonoid.closure {g | ∃ v : D.V, D.rt v ∧ 0 < D.ht v ∧ ∃ t : k, g = D.step v t}

def lower : Submonoid (Matrix D.J D.J k) :=
  Submonoid.closure {g | ∃ v : D.V, D.rt v ∧ D.ht v < 0 ∧ ∃ t : k, g = D.step v t}

def normalizer : Submonoid (Matrix D.J D.J k) :=
  Submonoid.closure {g | ∃ i : Fin D.r, ∃ t : k, t ≠ 0 ∧ g = D.nRep i t}

structure WordLaws (k : Type) [Field k] : Prop where
  plus : ∀ a, D.rt a → ∀ z u : k, D.step a z * D.step a u = D.step a (z + u)
  swap : ∀ a b, D.rt a → D.rt b → 0 < D.ht a → 0 < D.ht b → b ≠ a → ∀ z u : k,
    ∃ c ∈ Submonoid.closure {g : Matrix D.J D.J k |
      ∃ v, D.rt v ∧ D.ht a + D.ht b ≤ D.ht v ∧ ∃ t : k, g = D.step v t},
      D.step a z * D.step b u = D.step b u * c * D.step a z
  slide : ∀ i (t : k), t ≠ 0 → ∀ a, D.rt a → ∀ z : k, ∃ u : k,
    D.nRep i t * D.step a z = D.step (D.refl i a) u * D.nRep i t
  monomial : ∀ i (t : k), t ≠ 0 → ∀ j : Bool × D.I,
    ∃ l : Bool × D.I, D.root (.inr l) = D.refl i (D.root (.inr j)) ∧
      ∃ c : k, c ≠ 0 ∧ ∀ f : D.J → k, Matrix.vecMul f (D.nRep i t) (.inr j) = c * f (.inr l)

end Jet.Data

namespace Jet.Data

variable (D : Jet.Data)

theorem step_zero {S : Type} [CommRing S] (u : D.V) : D.step u (0 : S) = 1 := by
  ext l j
  simp only [step, Matrix.of_apply, Matrix.one_apply]
  rw [add_eq_left]
  cases j with
  | inl q => simp
  | inr j =>
    dsimp only
    split
    · cases l <;> simp
    · apply Finset.sum_eq_zero
      intro d hd
      have hn : d ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hd).1
      simp [zero_pow hn]

theorem ht_e (i : Fin D.r) : D.ht (D.e i) = 1 := by
  simp [ht, e]

theorem ht_neg (a : D.V) : D.ht (-a) = -D.ht a := by
  simp [ht, Finset.sum_neg_distrib]

theorem ht_add (a b : D.V) : D.ht (a+b) = D.ht a + D.ht b := by
  simp [ht, Finset.sum_add_distrib]

theorem ht_smul (t : ℤ) (a : D.V) : D.ht (t • a) = t * D.ht a := by
  simp [ht, Finset.mul_sum]

theorem rt_neg {a : D.V} (ha : D.rt a) : D.rt (-a) := by
  simpa only [rt, neg_neg, or_comm] using ha

theorem rt_root (j : Bool × D.I) : D.rt (D.root (.inr j)) := by
  rcases j with ⟨b,j⟩
  cases b <;> simp [rt, root]

theorem rt_exists {a : D.V} (ha : D.rt a) : ∃ j : Bool × D.I, D.root (.inr j) = a := by
  rcases ha with ⟨i,rfl⟩ | ⟨i,hi⟩
  · exact ⟨(true,i), rfl⟩
  · exact ⟨(false,i), by simp [root, hi]⟩

end Jet.Data

namespace Jet.Data

variable (D : Jet.Data)

theorem ht_pos_a (i : D.I) : 0 < D.ht (D.a i) := by
  obtain ⟨hn,hnorm⟩ := (D.arr _).mp (Set.mem_range_self i)
  have ha : D.a i ≠ 0 := by
    intro he
    simp [he, form] at hnorm
  apply lt_of_le_of_ne (Finset.sum_nonneg (fun j _ => hn j))
  intro hz
  apply ha
  exact funext fun j => (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp
    hz.symm j (Finset.mem_univ _)

theorem rt_ht_ne {a : D.V} (ha : D.rt a) : D.ht a ≠ 0 := by
  rcases ha with ⟨i,rfl⟩ | ⟨i,hi⟩
  · exact (D.ht_pos_a i).ne'
  · have hp := D.ht_pos_a i
    rw [hi, ht_neg] at hp
    omega

theorem rt_pos {a : D.V} (ha : D.rt a) (hp : 0 < D.ht a) (i : Fin D.r) : 0 ≤ a i := by
  rcases ha with ha | ⟨i,hi⟩
  · exact ((D.arr _).mp ha).1 i
  · have hm := D.ht_pos_a i
    rw [hi, ht_neg] at hm
    omega

theorem root_inr_injective : Function.Injective (fun j : Bool × D.I => D.root (.inr j)) := by
  rintro ⟨b,i⟩ ⟨c,j⟩
  have hi := D.ht_pos_a i
  have hj := D.ht_pos_a j
  cases b <;> cases c <;> simp [root, D.inj.eq_iff] <;> intro h
  all_goals
    have hh := congrArg D.ht h
    rw [ht_neg] at hh
    omega

end Jet.Data

namespace Jet.Data
variable (D : Jet.Data)

theorem len_pos (i : Fin D.r) : 0 < D.len i := by
  unfold len lengthAt
  split <;> norm_num

theorem edge_irrefl (i : Fin D.r) : ¬edgeAt D.p i i := by
  unfold edgeAt
  split <;> simp
  omega

theorem B_e_e (i : Fin D.r) : D.B (D.e i) (D.e i) = D.len i := by
  simp only [B, form, e]
  rw [Finset.sum_eq_single i, Finset.sum_eq_single i,
      Finset.sum_eq_single i]
  · simp [D.edge_irrefl, len]
  · intro j _ h
    simp [Ne.symm h]
  · simp
  · intro j _ h
    simp [Ne.symm h]
  · simp
  · intro j _ h
    simp [Ne.symm h]
  · simp

theorem rt_e (i : Fin D.r) : D.rt (D.e i) := by
  apply Or.inl
  rw [D.arr]
  refine ⟨fun j => by simp [e]; split <;> omega, ?_⟩
  change D.B (D.e i) (D.e i) = 1 ∨ (D.p = 2 ∧ D.B (D.e i) (D.e i) = 2)
  rw [B_e_e]
  unfold len lengthAt
  split <;> simp_all

end Jet.Data

end
end

section

noncomputable section
open scoped Classical
namespace Jet.Data

variable (D : Jet.Data)

theorem B_add_left (a b c : D.V) : D.B (a + b) c = D.B a c + D.B b c := by
  have h (p : Prop) [Decidable p] (x y : ℤ) :
      (if p then x + y else 0) = (if p then x else 0) + (if p then y else 0) := by
    split <;> simp
  simp only [B, form, Pi.add_apply, mul_add, add_mul, h, Finset.sum_add_distrib]
  ring

theorem B_add_right (a b c : D.V) : D.B a (b + c) = D.B a b + D.B a c := by
  have h (p : Prop) [Decidable p] (x y : ℤ) :
      (if p then x + y else 0) = (if p then x else 0) + (if p then y else 0) := by
    split <;> simp
  simp only [B, form, Pi.add_apply, mul_add, h, Finset.sum_add_distrib]
  ring

theorem B_smul_left (t : ℤ) (a b : D.V) : D.B (t • a) b = t * D.B a b := by
  let f : D.V →+ ℤ := ⟨⟨fun x => D.B x b, by simp [B, form]⟩, fun x y => D.B_add_left x y b⟩
  exact map_zsmul f t a

theorem B_smul_right (t : ℤ) (a b : D.V) : D.B a (t • b) = t * D.B a b := by
  let f : D.V →+ ℤ := ⟨⟨fun x => D.B a x, by simp [B, form]⟩, D.B_add_right a⟩
  exact map_zsmul f t b

theorem len_dvd_edge (i j : Fin D.r) (h : edgeAt D.p i j) : D.len j ∣ D.len i := by
  unfold len lengthAt
  split
  · rename_i h'
    rw [edgeAt, ite_eq_left h'.1] at h
    rw [ite_eq_left (show D.p = 2 ∧ i.val < 2 by omega)]
  · exact one_dvd _

theorem len_dvd_left (i : Fin D.r) (a : D.V) : D.len i ∣ D.B (D.e i) a := by
  apply dvd_sub
  · apply Finset.dvd_sum
    intro j _
    by_cases h : i = j
    · subst j
      exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    · simp [e, h]
  · apply Finset.dvd_sum
    intro j _
    apply Finset.dvd_sum
    intro l _
    split
    · by_cases h : i = j
      · subst j
        exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
      · simp [e, h]
    · exact dvd_zero _

theorem len_dvd_right (i : Fin D.r) (a : D.V) : D.len i ∣ D.B a (D.e i) := by
  apply dvd_sub
  · apply Finset.dvd_sum
    intro j _
    by_cases h : i = j
    · subst j
      exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    · simp [e, h]
  · apply Finset.dvd_sum
    intro j _
    apply Finset.dvd_sum
    intro l _
    split
    · rename_i he
      by_cases h : i = l
      · subst l
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (D.len_dvd_edge j i he) _) _
      · simp [e, h]
    · exact dvd_zero _

def charge (i : Fin D.r) (a : D.V) : ℤ :=
  (D.B a (D.e i) + D.B (D.e i) a) / D.len i

theorem charge_mul_len (i : Fin D.r) (a : D.V) :
    D.charge i a * D.len i = D.B a (D.e i) + D.B (D.e i) a :=
  Int.ediv_mul_cancel (dvd_add (D.len_dvd_right i a) (D.len_dvd_left i a))

theorem charge_add (i : Fin D.r) (a b : D.V) :
    D.charge i (a + b) = D.charge i a + D.charge i b := by
  apply mul_right_cancel₀ (D.len_pos i).ne'
  rw [add_mul, charge_mul_len, charge_mul_len, charge_mul_len, B_add_left, B_add_right]
  ring

theorem charge_e (i : Fin D.r) : D.charge i (D.e i) = 2 := by
  apply mul_right_cancel₀ (D.len_pos i).ne'
  rw [charge_mul_len, B_e_e, two_mul]

def reflHom (i : Fin D.r) : D.V →+ D.V where
  toFun := D.refl i
  map_zero' := by simp [refl, B, form]
  map_add' a b := by
    change a + b - D.charge i (a + b) • D.e i =
      a - D.charge i a • D.e i + (b - D.charge i b • D.e i)
    rw [charge_add, add_smul]
    abel

theorem refl_neg (i : Fin D.r) (a : D.V) : D.refl i (-a) = -D.refl i a :=
  map_neg (D.reflHom i) a

theorem refl_e (i : Fin D.r) : D.refl i (D.e i) = -D.e i := by
  change D.e i - D.charge i (D.e i) • D.e i = _
  rw [charge_e, two_smul]
  abel

theorem refl_refl (i : Fin D.r) (a : D.V) : D.refl i (D.refl i a) = a := by
  change D.reflHom i (a - D.charge i a • D.e i) = a
  rw [map_sub, map_zsmul]
  change (a - D.charge i a • D.e i) - D.charge i a • D.refl i (D.e i) = a
  rw [refl_e, smul_neg]
  abel

theorem ht_refl (i : Fin D.r) (a : D.V) :
    D.ht (D.refl i a) = D.ht a - D.charge i a := by
  change D.ht (a - D.charge i a • D.e i) = _
  rw [sub_eq_add_neg, ht_add, ht_neg, ht_smul, ht_e, mul_one, sub_eq_add_neg]

theorem simple_expansion (a : D.V) : ∑ i, a i • D.e i = a := by
  funext j
  simp [Finset.sum_apply, e, mul_ite]

theorem charge_norm (a : D.V) : ∑ i, a i * (D.charge i a * D.len i) = 2 * D.B a a := by
  let f : D.V →+ ℤ := ⟨⟨fun x => D.B a x + D.B x a, by simp [B, form]⟩,
    fun x y => by dsimp only; rw [B_add_right, B_add_left]; ring⟩
  calc
    _ = ∑ i, f (a i • D.e i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul, charge_mul_len]
      rfl
    _ = f (∑ i, a i • D.e i) := (map_sum f _ _).symm
    _ = 2 * D.B a a := by rw [simple_expansion, two_mul]; rfl

end Jet.Data

namespace Jet.Data
variable (D : Jet.Data)

theorem rt_norm {a : D.V} (ha : D.rt a) :
    D.B a a = 1 ∨ (D.p = 2 ∧ D.B a a = 2) := by
  rcases ha with ha | ha
  · exact ((D.arr _).mp ha).2
  · have hn := ((D.arr _).mp ha).2
    have he : D.B (-a) (-a) = D.B a a := by
      rw [← neg_one_smul ℤ a, B_smul_left, B_smul_right]
      ring
    change D.B (-a) (-a) = 1 ∨ (D.p = 2 ∧ D.B (-a) (-a) = 2) at hn
    rwa [he] at hn

theorem rt_reflect {k : Type} [Field k] (h : D.WordLaws k) (i : Fin D.r)
    {a : D.V} (ha : D.rt a) : D.rt (D.refl i a) := by
  obtain ⟨j,rfl⟩ := D.rt_exists ha
  obtain ⟨l,hl,_⟩ := h.monomial i 1 one_ne_zero j
  rw [← hl]
  exact D.rt_root l

theorem rt_refl_positive {a : D.V} (ha : D.rt a) (i : Fin D.r)
    (hp : 0 < D.ht a) (hne : a ≠ D.e i) (hr : D.rt (D.refl i a)) :
    0 < D.ht (D.refl i a) := by
  by_contra! hn
  have hneg := D.rt_neg hr
  have hpn : 0 < D.ht (-D.refl i a) := by
    have hz := D.rt_ht_ne hr
    rw [ht_neg]
    omega
  have hs : a = a i • D.e i := by
    funext j
    by_cases h : i = j
    · subst j
      simp [e]
    · have h₁ := D.rt_pos ha hp j
      have h₂ := D.rt_pos hneg hpn j
      simp [refl, e, h] at h₂ ⊢
      omega
  have hh : 0 < a i := by
    have h := congrArg D.ht hs
    rw [ht_smul, ht_e, mul_one] at h
    omega
  have he : D.B a a = a i * (a i * D.len i) := by
    calc
      _ = D.B (a i • D.e i) (a i • D.e i) := congrArg (fun x => D.B x x) hs
      _ = _ := by rw [B_smul_left, B_smul_right, B_e_e]
  have hn' := D.rt_norm ha
  have hs' : a i = 1 := by
    have hl := D.len_pos i
    have hli := mul_le_mul_of_nonneg_left (show 1 ≤ D.len i by omega) hh.le
    have hli' := mul_le_mul_of_nonneg_left hli hh.le
    have hlb : a i * a i ≤ 2 := by rw [mul_one] at hli'; omega
    by_contra h
    have htwo : 2 ≤ a i := by omega
    nlinarith
  rw [hs', one_smul] at hs
  exact hne hs

theorem rt_refl_descend {a : D.V} (ha : D.rt a) (hp : 0 < D.ht a) :
    ∃ i, D.ht (D.refl i a) < D.ht a := by
  by_contra! hn
  have hs : ∑ i, a i * (D.charge i a * D.len i) ≤ 0 := by
    refine Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (D.rt_pos ha hp i) ?_
    apply mul_nonpos_of_nonpos_of_nonneg _ (D.len_pos i).le
    have h := hn i
    rw [ht_refl] at h
    omega
  rw [charge_norm] at hs
  have hn' := D.rt_norm ha
  omega

end Jet.Data

end
end

section

/-!
Mixed Bruhat factorization. Adapted from Conjectures.LanglandsBridges.
E8IntegralCartanObstruction.Bruhat of the Goldbach project, Apache-2.0.
The two outside submonoids are opposite. The argument uses the full
height-filtered commutator, allowing a two-root correction in type F₄.
-/
noncomputable section
open scoped Classical
namespace Jet.Data

variable {k : Type} [Field k] {D : Jet.Data}

theorem WordLaws.step_inv (h : D.WordLaws k) {a : D.V} (ha : D.rt a) (t : k) :
    D.step a t * D.step a (-t) = 1 := by
  rw [h.plus _ ha, add_neg_cancel, step_zero]

theorem WordLaws.rep_inverse (h : D.WordLaws k) (i : Fin D.r) (t : k) :
    D.nRep i t * D.nRep i (-t) = 1 := by
  have ha := D.rt_e i
  have hb := D.rt_neg ha
  unfold nRep
  rw [inv_neg]
  calc
    _ = D.step (D.e i) t * (D.step (-D.e i) t⁻¹ *
          (D.step (D.e i) t * D.step (D.e i) (-t)) * D.step (-D.e i) (-t⁻¹)) *
        D.step (D.e i) (-t) := by simp only [mul_assoc]
    _ = 1 := by
      rw [h.step_inv ha, mul_one, h.step_inv hb, mul_one, h.step_inv ha]

theorem WordLaws.rep_left_inverse (h : D.WordLaws k) (i : Fin D.r) (t : k) :
    D.nRep i (-t) * D.nRep i t = 1 := by
  simpa only [neg_neg] using h.rep_inverse i (-t)

namespace Word

private def Split (g : Matrix D.J D.J k) : Prop :=
  ∃ b ∈ D.upper, ∃ n ∈ D.normalizer, ∃ c ∈ D.lower, g = b * n * c

theorem mem_upper {a : D.V} (ha : D.rt a) (hl : 0 < D.ht a) (z : k) :
    D.step a z ∈ D.upper :=
  Submonoid.subset_closure ⟨a, ha, hl, z, rfl⟩

theorem mem_lower {a : D.V} (ha : D.rt a) (hl : D.ht a < 0) (z : k) :
    D.step a z ∈ D.lower :=
  Submonoid.subset_closure ⟨a, ha, hl, z, rfl⟩

theorem mem_normalizer {t : k} (i : Fin D.r) (ht' : t ≠ 0) :
    D.nRep i t ∈ D.normalizer :=
  Submonoid.subset_closure ⟨i, t, ht', rfl⟩

private theorem split_left {b g : Matrix D.J D.J k} (hb : b ∈ D.upper) (hg : Split (D := D) g) :
    Split (D := D) (b * g) := by
  obtain ⟨b', hb', n, hn, c, hc, rfl⟩ := hg
  exact ⟨b * b', D.upper.mul_mem hb hb', n, hn, c, hc, by simp only [mul_assoc]⟩

private theorem split_right {c g : Matrix D.J D.J k} (hg : Split (D := D) g) (hc : c ∈ D.lower) :
    Split (D := D) (g * c) := by
  obtain ⟨b, hb, n, hn, c', hc', rfl⟩ := hg
  exact ⟨b, hb, n, hn, c' * c, D.lower.mul_mem hc' hc, mul_assoc _ _ _⟩

private theorem slide_right (h : D.WordLaws k) (i : Fin D.r) {t : k} (ht' : t ≠ 0)
    (a : D.V) (ha : D.rt a) (z : k) :
    ∃ u, D.step a z * D.nRep i t = D.nRep i t * D.step (D.refl i a) u := by
  obtain ⟨u, hu⟩ := h.slide i (-t) (neg_ne_zero.mpr ht') a ha z
  refine ⟨u, ?_⟩
  calc
    _ = D.nRep i t * (D.nRep i (-t) * D.step a z) * D.nRep i t := by
      rw [← mul_assoc, h.rep_inverse, one_mul]
    _ = _ := by
      rw [hu, mul_assoc, mul_assoc, h.rep_left_inverse, mul_one]

/-- Factor a positive simple step between negative steps. -/
private theorem simple_factor (h : D.WordLaws k) (i : Fin D.r) {z : k} (hz : z ≠ 0) :
    ∃ v : k, D.step (D.e i) z =
      D.step (-D.e i) v * D.nRep i z * D.step (-D.e i) (-z⁻¹) := by
  have ha := D.rt_e i
  have hb := D.rt_neg ha
  obtain ⟨v, hv⟩ := h.slide i z hz _ ha (-z)
  rw [refl_e] at hv
  refine ⟨v, ?_⟩
  rw [← hv, nRep, mul_assoc _ (D.step (D.e i) z) (D.step (D.e i) (-z)),
    h.step_inv ha, mul_one, mul_assoc, h.step_inv hb, mul_one]

private theorem cross_positive (h : D.WordLaws k) (i : Fin D.r) {t : k} (ht' : t ≠ 0)
    {a : D.V} (ha : D.rt a) (hl : 0 < D.ht a) (hne : a ≠ D.e i) (z : k) :
    ∃ p ∈ D.upper, D.nRep i t * D.step a z = p * D.nRep i t := by
  obtain ⟨u, hu⟩ := h.slide i t ht' a ha z
  have hr := D.rt_reflect h i ha
  exact ⟨_, mem_upper hr (D.rt_refl_positive ha i hl hne hr) u, hu⟩

private theorem cross_high (h : D.WordLaws k) (i : Fin D.r) {t : k} (ht' : t ≠ 0)
    (n : ℤ) (hn : 1 < n) {c : Matrix D.J D.J k}
    (hc : c ∈ Submonoid.closure {g : Matrix D.J D.J k |
      ∃ v, D.rt v ∧ n ≤ D.ht v ∧ ∃ t : k, g = D.step v t}) :
    ∃ q ∈ D.upper, D.nRep i t * c = q * D.nRep i t := by
  induction hc using Submonoid.closure_induction_right with
  | one => exact ⟨1, D.upper.one_mem, by rw [one_mul, mul_one]⟩
  | mul_right b _ y hy ih =>
    obtain ⟨a, ha, hl, u, rfl⟩ := hy
    have hne : a ≠ D.e i := by
      intro he
      rw [he, ht_e] at hl
      omega
    obtain ⟨p, hp, ep⟩ := ih
    obtain ⟨q, hq, eq⟩ := cross_positive h i ht' ha (by omega) hne u
    exact ⟨p * q, D.upper.mul_mem hp hq, by rw [← mul_assoc, ep, mul_assoc, eq, mul_assoc]⟩

private theorem cross_pair (h : D.WordLaws k) (i : Fin D.r) {t : k} (ht' : t ≠ 0)
    {a : D.V} (ha : D.rt a) (hl : 0 < D.ht a) (z u : k) :
    ∃ p ∈ D.upper, ∃ w : k, D.nRep i t * (D.step (D.e i) z * D.step a u) =
      p * (D.nRep i t * D.step (D.e i) w) := by
  have hb := D.rt_e i
  by_cases hne : a = D.e i
  · subst a
    exact ⟨1, D.upper.one_mem, z + u, by rw [h.plus _ hb, one_mul]⟩
  obtain ⟨p, hp, ep⟩ := cross_positive h i ht' ha hl hne u
  have hei := D.ht_e i
  obtain ⟨c, hc, he⟩ := h.swap _ _ hb ha (by omega) hl hne z u
  obtain ⟨q, hq, eq⟩ := cross_high h i ht' (D.ht (D.e i) + D.ht a) (by omega) hc
  refine ⟨p * q, D.upper.mul_mem hp hq, z, ?_⟩
  rw [he, ← mul_assoc, ← mul_assoc, ep, mul_assoc p, eq]
  simp only [mul_assoc]

private theorem cross_upper (h : D.WordLaws k) (i : Fin D.r) {t : k} (ht' : t ≠ 0)
    {b : Matrix D.J D.J k} (hb : b ∈ D.upper) :
    ∃ p ∈ D.upper, ∃ z : k, D.nRep i t * b = p * (D.nRep i t * D.step (D.e i) z) := by
  unfold upper at hb
  induction hb using Submonoid.closure_induction_right with
  | one =>
    exact ⟨1, D.upper.one_mem, 0, by rw [D.step_zero, one_mul]⟩
  | mul_right b _ y hy ih =>
    obtain ⟨a, ha, hl, u, rfl⟩ := hy
    obtain ⟨p, hp, z, ep⟩ := ih
    obtain ⟨q, hq, w, eq⟩ := cross_pair h i ht' ha hl z u
    refine ⟨p * q, D.upper.mul_mem hp hq, w, ?_⟩
    rw [← mul_assoc, ep, mul_assoc p, mul_assoc (D.nRep i t), eq, mul_assoc]

end Word
end Jet.Data

namespace Jet.Data.Word

variable {k : Type} [Field k] {D : Jet.Data}

private theorem cross_normalizer (h : D.WordLaws k) {m : Matrix D.J D.J k} (hm : m ∈ D.normalizer)
    {a : D.V} (ha : D.rt a) :
    ∃ b : D.V, D.rt b ∧ (∀ z, ∃ u, D.step a z * m = m * D.step b u) ∧
      (∀ z, ∃ u, D.step (-a) z * m = m * D.step (-b) u) := by
  unfold normalizer at hm
  induction hm using Submonoid.closure_induction_right with
  | one =>
    exact ⟨a, ha, fun z => ⟨z, by rw [mul_one, one_mul]⟩,
      fun z => ⟨z, by rw [mul_one, one_mul]⟩⟩
  | mul_right m _ y hy ih =>
    obtain ⟨i, t, ht', rfl⟩ := hy
    obtain ⟨b, hb, hp, hn⟩ := ih
    refine ⟨_, D.rt_reflect h i hb, ?_, ?_⟩
    · intro z
      obtain ⟨u, hu⟩ := hp z
      obtain ⟨v, hv⟩ := slide_right h i ht' b hb u
      exact ⟨v, by rw [← mul_assoc, hu, mul_assoc, hv, mul_assoc]⟩
    · intro z
      obtain ⟨u, hu⟩ := hn z
      obtain ⟨v, hv⟩ := slide_right h i ht' (-b) (D.rt_neg hb) u
      rw [refl_neg] at hv
      exact ⟨v, by rw [← mul_assoc, hu, mul_assoc, hv, mul_assoc]⟩

private theorem split_middle (h : D.WordLaws k) (i : Fin D.r) {t : k} (ht' : t ≠ 0)
    (z : k) {m : Matrix D.J D.J k} (hm : m ∈ D.normalizer) :
    Split (D := D) (D.nRep i t * D.step (D.e i) z * m) := by
  have ha := D.rt_e i
  have hb := D.rt_neg ha
  have htN : D.nRep i t ∈ D.normalizer := mem_normalizer i ht'
  by_cases hz : z = 0
  · subst z
    exact ⟨1, D.upper.one_mem, _, D.normalizer.mul_mem htN hm, 1, D.lower.one_mem, by
      rw [D.step_zero, mul_one, one_mul, mul_one]⟩
  obtain ⟨a, hra, hp, hn⟩ := cross_normalizer h hm ha
  rcases lt_or_gt_of_ne (D.rt_ht_ne hra) with hl | hl
  · obtain ⟨u, hu⟩ := hp z
    exact ⟨1, D.upper.one_mem, _, D.normalizer.mul_mem htN hm, _, mem_lower hra hl u, by
      rw [one_mul, mul_assoc, hu, mul_assoc]⟩
  · obtain ⟨s, hs⟩ := simple_factor h i hz
    obtain ⟨v, hv⟩ := h.slide i t ht' _ hb s
    rw [refl_neg, refl_e, neg_neg] at hv
    obtain ⟨u, hu⟩ := hn (-z⁻¹)
    have hzN : D.nRep i z ∈ D.normalizer := mem_normalizer i hz
    refine ⟨_, mem_upper ha (by rw [ht_e]; omega) v,
      _, D.normalizer.mul_mem (D.normalizer.mul_mem htN hzN) hm,
      _, mem_lower (D.rt_neg hra) (by rw [ht_neg]; omega) u, ?_⟩
    calc
      _ = (D.nRep i t * D.step (-D.e i) s) * D.nRep i z * (D.step (-D.e i) (-z⁻¹) * m) := by
        rw [hs]
        simp only [mul_assoc]
      _ = _ := by rw [hv, hu]; simp only [mul_assoc]

private theorem split_rep (h : D.WordLaws k) (i : Fin D.r) {t : k} (ht' : t ≠ 0)
    {g : Matrix D.J D.J k} (hg : Split (D := D) g) : Split (D := D) (D.nRep i t * g) := by
  obtain ⟨b, hb, m, hm, c, hc, rfl⟩ := hg
  obtain ⟨p, hp, z, ep⟩ := cross_upper h i ht' hb
  rw [← mul_assoc, ← mul_assoc, ep, mul_assoc p]
  exact split_right (split_left hp (split_middle h i ht' z hm)) hc

private theorem split_root (h : D.WordLaws k) (a : D.V) (ha : D.rt a) (z : k)
    {g : Matrix D.J D.J k} (hg : Split (D := D) g) : Split (D := D) (D.step a z * g) := by
  suffices haux : ∀ n : ℕ, ∀ b, D.rt b → (-D.ht b).toNat < n →
      ∀ (u : k) (y : Matrix D.J D.J k), Split (D := D) y → Split (D := D) (D.step b u * y)
      from haux _ a ha (Nat.lt_succ_self _) z g hg
  intro n
  induction n with
  | zero => intro b _ hlt; omega
  | succ n ih =>
    intro b hb hlt u y hy
    rcases lt_or_gt_of_ne (D.rt_ht_ne hb) with hl | hl
    · obtain ⟨i, hi⟩ := D.rt_refl_descend (D.rt_neg hb) (by rw [ht_neg]; omega)
      rw [refl_neg, ht_neg, ht_neg] at hi
      obtain ⟨v, hv⟩ := h.slide i 1 one_ne_zero b hb u
      have h₁ := split_rep h i (one_ne_zero : (1 : k) ≠ 0) hy
      have h₂ := ih _ (D.rt_reflect h i hb) (by omega) v _ h₁
      have h₃ := split_rep h i (neg_ne_zero.mpr (one_ne_zero : (1 : k) ≠ 0)) h₂
      rw [← mul_assoc (D.step _ v), ← hv, ← mul_assoc, ← mul_assoc,
        h.rep_left_inverse, one_mul] at h₃
      exact h₃
    · exact split_left (mem_upper hb hl u) hy

/-- Every signed word has a factorization with positive left factor and
negative right factor, with no restriction on its length. -/
theorem bruhat (h : D.WordLaws k) (w : List (D.V × k)) (hw : ∀ y ∈ w, D.rt y.1) :
    ∃ b ∈ D.upper, ∃ m ∈ D.normalizer, ∃ c ∈ D.lower,
      (w.map (fun y => D.step y.1 y.2)).prod = b * m * c := by
  change Split (D := D) (w.map (fun y => D.step y.1 y.2)).prod
  induction w with
  | nil => exact ⟨1, D.upper.one_mem, 1, D.normalizer.one_mem, 1, D.lower.one_mem, by simp⟩
  | cons y w ih =>
    rw [List.map_cons, List.prod_cons]
    exact split_root h _ (hw y List.mem_cons_self) _ (ih fun z hz => hw z (List.mem_cons.mpr (Or.inr hz)))

end Jet.Data.Word

end
end

section

noncomputable section
open scoped Classical
namespace Jet.Data

variable (D : Jet.Data) {S : Type} [CommRing S]

theorem ht_nsmul (n : ℕ) (a : D.V) : D.ht (n • a) = (n : ℤ) * D.ht a := by
  simp [ht, Finset.mul_sum]

/-- Every off-identity matrix entry raises the column root by a strictly
positive multiple of the acting root. -/
theorem step_support (a : D.V) (t : S) (l j : D.J)
    (h : D.step a t l j ≠ (1 : Matrix D.J D.J S) l j) :
    ∃ d : ℕ, 0 < d ∧ D.root l = D.root j + d • a := by
  simp only [step, Matrix.of_apply, Matrix.one_apply, ne_eq, add_eq_left] at h
  cases j with
  | inl q =>
    by_cases he : D.root l = a
    · exact ⟨1, by omega, by simp [root, ← he]⟩
    · simp [he] at h
  | inr j =>
    dsimp only at h
    split at h
    · rename_i he
      cases l with
      | inl q => exact ⟨1, by omega, by rw [he, one_smul, neg_add_cancel]; rfl⟩
      | inr l =>
        by_cases hl : D.root (.inr l) = a
        · exact ⟨2, by omega, by rw [hl, he, two_smul, neg_add_cancel_left]⟩
        · simp [hl] at h
    · obtain ⟨d,hd,hd'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      exact ⟨d, (Finset.mem_Icc.mp hd).1, by by_contra hn; exact hd' (ite_eq_right hn)⟩

theorem vecMul_step_eq (a : D.V) (t : S) (f : D.J → S) (j : D.J)
    (hz : ∀ (l : D.J) (d : ℕ), 0 < d → D.root l = D.root j + d • a → f l = 0) :
    Matrix.vecMul f (D.step a t) j = f j := by
  calc
    _ = Matrix.vecMul f 1 j := by
      simp only [Matrix.vecMul, dotProduct]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases he : D.step a t l j = (1 : Matrix D.J D.J S) l j
      · rw [he]
      · obtain ⟨d,hd,he'⟩ := D.step_support a t l j he
        rw [hz l d hd he', zero_mul, zero_mul]
    _ = f j := by rw [Matrix.vecMul_one]

namespace Word

variable {k : Type} [Field k]

def regular (f : D.J → k) : Prop := ∀ j : D.J,
  0 < D.ht (D.root j) → f j = D.ξ j

def killed (f : D.J → k) : Prop := ∀ j : D.J,
  D.ht (D.root j) ≤ 0 → f j = 0

theorem regular_step {a : D.V} (ha : 0 < D.ht a) (t : k) (f : D.J → k) (hf : regular D f) :
    regular D (Matrix.vecMul f (D.step a t)) := by
  intro j hj
  rw [D.vecMul_step_eq, hf j hj]
  intro l d hd he
  have hmul := mul_pos (show (0 : ℤ) < d by omega) ha
  have hh : 1 < D.ht (D.root l) := by rw [he, ht_add, ht_nsmul]; omega
  rw [hf l (by omega), ξ, ite_eq_right hh.ne']

theorem killed_step {a : D.V} (ha : D.ht a < 0) (t : k) (f : D.J → k) (hf : killed D f) :
    killed D (Matrix.vecMul f (D.step a t)) := by
  intro j hj
  rw [D.vecMul_step_eq, hf j hj]
  intro l d hd he
  apply hf
  rw [he, ht_add, ht_nsmul]
  have hm := mul_neg_of_pos_of_neg (show (0 : ℤ) < d by omega) ha
  omega

theorem regular_upper {b : Matrix D.J D.J k} (hb : b ∈ D.upper) (f : D.J → k) (hf : regular D f) :
    regular D (Matrix.vecMul f b) := by
  unfold upper at hb
  induction hb using Submonoid.closure_induction_right with
  | one => rwa [Matrix.vecMul_one]
  | mul_right b _ y hy ih =>
    obtain ⟨a, _, ha, t, rfl⟩ := hy
    rw [← Matrix.vecMul_vecMul]
    exact regular_step D ha t _ ih

theorem killed_lower (h : D.WordLaws k) {b : Matrix D.J D.J k} (hb : b ∈ D.lower)
    (f : D.J → k) (hf : killed D (Matrix.vecMul f b)) : killed D f := by
  unfold lower at hb
  induction hb using Submonoid.closure_induction_right with
  | one => rwa [Matrix.vecMul_one] at hf
  | mul_right b _ y hy ih =>
    obtain ⟨a, hr, ha, t, rfl⟩ := hy
    have he := killed_step D ha (-t) _ hf
    rw [Matrix.vecMul_vecMul, mul_assoc, h.step_inv hr, mul_one] at he
    exact ih he

end Word
end Jet.Data

end
end

section

noncomputable section
open scoped Classical
namespace Jet.Data
variable (D : Jet.Data) {S : Type} [CommRing S]

theorem root_eq_inr_iff (l : D.J) (j : Bool × D.I) :
    D.root l = D.root (.inr j) ↔ l = .inr j := by
  cases l with
  | inl q =>
    have hn := D.rt_ht_ne (D.rt_root j)
    constructor
    · intro he
      have he' := congrArg D.ht he
      rw [← he'] at hn
      simp [ht, root] at hn
    · simp
  | inr l => exact D.root_inr_injective.eq_iff.trans (Sum.inr.injEq _ _).symm.to_iff

theorem vecMul_cart (f : D.J → S) (a : D.V) (t : S) (j : Bool × D.I)
    (hj : D.root (.inr j) = a) (q : Fin D.r) :
    Matrix.vecMul f (D.step a t) (.inl q) =
      f (.inl q) - (D.charge q a : S) * t * f (.inr j) := by
  have he (l : D.J) : D.root l = a ↔ l = .inr j := hj ▸ D.root_eq_inr_iff l j
  simp only [Matrix.vecMul, dotProduct, step, Matrix.of_apply, he, mul_add, Finset.sum_add_distrib,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_one]
  unfold charge
  ring

theorem vecMul_neg_simple (f : D.J → S) (i : Fin D.r) (t : S) (j m : Bool × D.I)
    (hj : D.root (.inr j) = D.e i) (hm : D.root (.inr m) = -D.e i) :
    Matrix.vecMul f (D.step (-D.e i) t) (.inr j) =
      f (.inr j) + t * f (.inl i) + t ^ 2 * f (.inr m) := by
  have he (l : D.J) : D.root l = -D.e i ↔ l = .inr m := hm ▸ D.root_eq_inr_iff l m
  have hnn : D.B (-D.e i) (-D.e i) = D.len i := by
    rw [← neg_one_smul ℤ (D.e i), B_smul_left, B_smul_right, B_e_e]
    ring
  have hc (l : D.J) : D.step (-D.e i) t l (.inr j) =
      (if l = .inr j then 1 else 0) + (if l = .inl i then t else 0) +
      (if l = .inr m then t ^ 2 else 0) := by
    simp only [step, Matrix.of_apply, neg_neg, hj, ite_true, hnn]
    cases l with
    | inl q =>
      by_cases h : i = q
      · subst q
        simp [e, Int.ediv_self (D.len_pos i).ne', Int.neg_ediv_of_dvd (dvd_refl (D.len i))]
      · simp [e, h, Ne.symm h]
    | inr l => simp [he]
  simp only [Matrix.vecMul, dotProduct, hc, mul_add, Finset.sum_add_distrib, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_one]
  ring

theorem vecMul_pos_simple (f : D.J → S) (i : Fin D.r) (t : S) (j : Bool × D.I)
    (hj : D.root (.inr j) = D.e i) :
    Matrix.vecMul f (D.step (D.e i) t) (.inr j) = f (.inr j) := by
  apply D.vecMul_step_eq
  intro l d hd he
  exfalso
  have h : D.root l = ((d : ℤ) + 1) • D.e i := by
    rw [he, hj, add_smul, one_smul, natCast_zsmul, add_comm]
  have hn : D.B (D.root l) (D.root l) ≤ 2 := by
    cases l with
    | inl q => simp [root, B, form]
    | inr l =>
      have hn := D.rt_norm (D.rt_root l)
      omega
  rw [h, B_smul_left, B_smul_right, B_e_e] at hn
  have ht : 2 ≤ (d : ℤ) + 1 := by omega
  have hp := D.len_pos i
  have ht' := mul_le_mul_of_nonneg_left (show 1 ≤ D.len i by omega) (show 0 ≤ (d : ℤ) + 1 by omega)
  rw [mul_one] at ht'
  nlinarith

theorem charge_neg (i : Fin D.r) (a : D.V) : D.charge i (-a) = -D.charge i a := by
  have hh := D.charge_add i a (-a)
  have hz : D.charge i 0 = 0 := by simp [charge, B, form]
  rw [add_neg_cancel, hz] at hh
  omega

theorem vecMul_rep_cart {k : Type} [Field k] (f : D.J → k) (i : Fin D.r) (t : k)
    (ht' : t ≠ 0) (q : Fin D.r) :
    Matrix.vecMul f (D.nRep i t) (.inl q) =
      f (.inl q) - (D.charge q (D.e i) : k) * f (.inl i) := by
  obtain ⟨j,hj⟩ := D.rt_exists (D.rt_e i)
  obtain ⟨m,hm⟩ := D.rt_exists (D.rt_neg (D.rt_e i))
  rw [nRep, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul,
    D.vecMul_cart _ _ _ _ hj, D.vecMul_cart _ _ _ _ hm,
    D.vecMul_neg_simple _ _ _ _ _ hj hm, D.vecMul_cart _ _ _ _ hj,
    D.vecMul_cart _ _ _ _ hj, D.vecMul_pos_simple _ _ _ _ hj, charge_e, charge_neg,
    Int.cast_neg, Int.cast_ofNat]
  field_simp
  ring

end Jet.Data

end
end

section

noncomputable section
open scoped Classical
namespace Jet.Data.Word

variable {k : Type} [Field k] {D : Jet.Data}

/-- Specify preimages of columns in the monomial action. The same additive
map of the root lattice governs all of the columns. -/
theorem rep_columns (h : D.WordLaws k) (i : Fin D.r) (t : k) (ht' : t ≠ 0)
    (l : Bool × D.I) :
    ∃ j : Bool × D.I, D.root (.inr j) = D.reflHom i (D.root (.inr l)) ∧
      ∃ u : k, u ≠ 0 ∧ ∀ f : D.J → k, Matrix.vecMul f (D.nRep i t) (.inr j) = u * f (.inr l) := by
  obtain ⟨j,hj⟩ := D.rt_exists (D.rt_reflect h i (D.rt_root l))
  obtain ⟨l',hl',u,hu,he⟩ := h.monomial i t ht' j
  rw [hj, refl_refl] at hl'
  have hl : l' = l := D.root_inr_injective hl'
  subst l'
  exact ⟨j, hj, u, hu, he⟩

theorem normalizer_columns (h : D.WordLaws k) {m : Matrix D.J D.J k} (hm : m ∈ D.normalizer) :
    ∃ σ : D.V →+ D.V, ∀ l : Bool × D.I,
      ∃ j : Bool × D.I, D.root (.inr j) = σ (D.root (.inr l)) ∧
        ∃ u : k, u ≠ 0 ∧ ∀ f : D.J → k, Matrix.vecMul f m (.inr j) = u * f (.inr l) := by
  unfold normalizer at hm
  induction hm using Submonoid.closure_induction_right with
  | one =>
    exact ⟨AddMonoidHom.id _, fun l => ⟨l, rfl, 1, one_ne_zero, fun f => by
      rw [Matrix.vecMul_one, one_mul]⟩⟩
  | mul_right m _ y hy ih =>
    obtain ⟨i,t,ht',rfl⟩ := hy
    obtain ⟨σ,hσ⟩ := ih
    refine ⟨(D.reflHom i).comp σ, fun l => ?_⟩
    obtain ⟨j,hj,u,hu,he⟩ := hσ l
    obtain ⟨j',hj',v,hv,hf⟩ := rep_columns h i t ht' j
    refine ⟨j', by rw [hj', hj]; rfl, v * u, mul_ne_zero hv hu, fun f => ?_⟩
    rw [← Matrix.vecMul_vecMul, hf, he, mul_assoc]

theorem normalizer_cart (h : D.WordLaws k) {m : Matrix D.J D.J k} (hm : m ∈ D.normalizer)
    (f : D.J → k) (hf : ∀ q, Matrix.vecMul f m (.inl q) = 0) : ∀ q, f (.inl q) = 0 := by
  unfold normalizer at hm
  induction hm using Submonoid.closure_induction_right with
  | one => rwa [Matrix.vecMul_one] at hf
  | mul_right m _ y hy ih =>
    obtain ⟨i,t,ht',rfl⟩ := hy
    apply ih
    intro q
    have he := D.vecMul_rep_cart (Matrix.vecMul f (m * D.nRep i t)) i (-t)
      (neg_ne_zero.mpr ht') q
    rw [hf, hf, mul_zero, sub_zero, Matrix.vecMul_vecMul, mul_assoc, h.rep_inverse, mul_one] at he
    exact he

theorem chamber_negative (σ : D.V →+ D.V) (hs : ∀ i, 0 < D.ht (σ (D.e i)))
    {a : D.V} (ha : D.rt a) (hn : D.ht a ≤ 0) : D.ht (σ a) ≤ 0 := by
  have hn' : 0 < D.ht (-a) := by
    have he := D.rt_ht_ne ha
    rw [ht_neg]
    omega
  let ht : D.V →+ ℤ := ⟨⟨D.ht, by simp [Data.ht]⟩, D.ht_add⟩
  calc
    _ = ht (σ (∑ i, a i • D.e i)) := by rw [simple_expansion]; rfl
    _ = ∑ i, a i * D.ht (σ (D.e i)) := by
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul, map_zsmul]
      rfl
    _ ≤ 0 := by
      refine Finset.sum_nonpos fun i _ => mul_nonpos_of_nonpos_of_nonneg ?_ (hs i).le
      have hp := D.rt_pos (D.rt_neg ha) hn' i
      simpa using hp

/-- The simple root readings force every negative root to have a negative
preimage. Hence vanishing on the conjugated lower Borel gives ξ itself. -/
theorem normalizer_flag (h : D.WordLaws k) {m : Matrix D.J D.J k} (hm : m ∈ D.normalizer)
    (f : D.J → k) (hf : regular D f) (hn : killed D (Matrix.vecMul f m)) : f = D.ξ := by
  obtain ⟨σ, hσ⟩ := normalizer_columns h hm
  have hs (i : Fin D.r) : 0 < D.ht (σ (D.e i)) := by
    obtain ⟨l,hl⟩ := D.rt_exists (D.rt_e i)
    obtain ⟨j,hj,u,hu,he⟩ := hσ l
    rw [hl] at hj
    by_contra! hneg
    have hz := hn (.inr j) (by rw [hj]; exact hneg)
    rw [he, hf _ (by rw [hl, ht_e]; omega), ξ, hl, ht_e, ite_eq_left rfl, mul_one] at hz
    exact hu hz
  funext l
  rcases lt_or_ge 0 (D.ht (D.root l)) with hp | hp
  · exact hf l hp
  rw [ξ, ite_eq_right (show D.ht (D.root l) ≠ 1 by omega)]
  cases l with
  | inl q => exact normalizer_cart h hm f (fun i => hn (.inl i) (by simp [ht, root])) q
  | inr l =>
    obtain ⟨j,hj,u,hu,he⟩ := hσ l
    have hz := hn (.inr j) (by rw [hj]; exact chamber_negative σ hs (D.rt_root l) hp)
    rw [he] at hz
    exact (mul_eq_zero.mp hz).resolve_left hu

end Jet.Data.Word

end
end

section

noncomputable section
open scoped Classical
namespace Jet.Data

namespace Word

variable {D : Jet.Data} {k : Type} [Field k]

theorem upper_right_inv (h : D.WordLaws k) {b : Matrix D.J D.J k} (hb : b ∈ D.upper) :
    ∃ b' ∈ D.upper, b * b' = 1 := by
  unfold upper at hb
  induction hb using Submonoid.closure_induction_right with
  | one => exact ⟨1, D.upper.one_mem, one_mul _⟩
  | mul_right b _ y hy ih =>
    obtain ⟨a,hr,ha,t,rfl⟩ := hy
    obtain ⟨b',hb',he⟩ := ih
    refine ⟨_, D.upper.mul_mem (mem_upper hr ha (-t)) hb', ?_⟩
    rw [← mul_assoc, mul_assoc b, h.step_inv hr, mul_one, he]

theorem upper_word {b : Matrix D.J D.J k} (hb : b ∈ D.upper) :
    ∃ w : List (D.V × k), (∀ y ∈ w, D.rt y.1) ∧
      (w.map (fun y => D.step y.1 y.2)).prod = b := by
  unfold upper at hb
  induction hb using Submonoid.closure_induction_left with
  | one => exact ⟨[], by simp, rfl⟩
  | mul_left y hy b _ ih =>
    obtain ⟨a,hr,_,t,rfl⟩ := hy
    obtain ⟨w,hw,he⟩ := ih
    refine ⟨(a,t) :: w, ?_, ?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hr
      · exact hw z hz
    · rw [List.map_cons, List.prod_cons, he]

theorem g_upper (D : Jet.Data) (x : D.I → k) : D.g x ∈ D.upper := by
  apply D.upper.list_prod_mem
  intro b hb
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
  exact mem_upper (D := D) (Or.inl (Set.mem_range_self _)) (D.ht_pos_a i) _

/-- A criterion for the specified set of covectors, independent of any
choice of order on the positive roots. -/
theorem mem_X_iff (h : D.WordLaws k) (f : D.J → k) :
    f ∈ D.X ↔ ∃ b ∈ D.upper, Matrix.vecMul D.ξ b = f := by
  constructor
  · rintro ⟨hf, w, hw, hw'⟩
    obtain ⟨b,hb,m,hm,c,hc,he⟩ := bruhat h w hw
    have he' : killed D (Matrix.vecMul (Matrix.vecMul (Matrix.vecMul f b) m) c) := by
      rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, ← mul_assoc, ← he]
      exact hw'
    have hu := regular_upper D hb f hf
    have heq := normalizer_flag h hm _ hu (killed_lower D h hc _ he')
    obtain ⟨b',hb',hb''⟩ := upper_right_inv h hb
    exact ⟨b', hb', by rw [← heq, Matrix.vecMul_vecMul, hb'', Matrix.vecMul_one]⟩
  · rintro ⟨b,hb,rfl⟩
    obtain ⟨b',hb',hb''⟩ := upper_right_inv h hb
    obtain ⟨w,hw,he⟩ := upper_word hb'
    refine ⟨regular_upper D hb _ (fun _ _ => rfl), w, hw, ?_⟩
    intro j hj
    rw [he, Matrix.vecMul_vecMul, hb'', Matrix.vecMul_one, ξ, ite_eq_right (by omega)]

end Word

theorem range_F_eq_X (D : Jet.Data) {k : Type} [Field k] (h : D.WordLaws k)
    (collect : ∀ g ∈ D.upper (k := k), ∃ x : D.I → k, D.g x = g) :
    Set.range (D.F (k := k)) = D.X := by
  ext f
  rw [Word.mem_X_iff h]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨D.g x, Word.g_upper D x, rfl⟩
  · rintro ⟨b,hb,rfl⟩
    obtain ⟨x,rfl⟩ := collect b hb
    exact ⟨x,rfl⟩

end Jet.Data

end
end

section

noncomputable section
open scoped Classical
namespace Jet.Data

variable (D : Jet.Data) {k : Type} [Field k]

def layer (m : ℤ) : Submonoid (Matrix D.J D.J k) :=
  Submonoid.closure {g | ∃ v : D.V, D.rt v ∧ m ≤ D.ht v ∧ ∃ t : k, g = D.step v t}

theorem layer_le {m n : ℤ} (h : m ≤ n) : D.layer (k := k) n ≤ D.layer m := by
  apply Submonoid.closure_le.mpr
  rintro _ ⟨v,hv,hn,t,rfl⟩
  exact Submonoid.subset_closure ⟨v,hv,h.trans hn,t,rfl⟩

theorem in_layer {m : ℤ} {a : D.V} (ha : D.rt a) (hm : m ≤ D.ht a) (z : k) :
    D.step a z ∈ D.layer m :=
  Submonoid.subset_closure ⟨a,ha,hm,z,rfl⟩

theorem a_rt (i : D.I) : D.rt (D.a i) := Or.inl ⟨i,rfl⟩

theorem pos_index {a : D.V} (ha : D.rt a) (hp : 0 < D.ht a) : ∃ i, D.a i = a := by
  rcases ha with ha | ⟨i,h⟩
  · exact ha
  · have h' := D.ht_pos_a i
    rw [h,D.ht_neg] at h'
    omega

theorem move_layer (H : D.WordLaws k) {m : ℤ} (hm : 0 < m) {a : D.V}
    (ha : D.rt a) (hp : 0 < D.ht a) (z : k)
    {B : Matrix D.J D.J k} (hB : B ∈ D.layer m) :
    ∃ C ∈ D.layer m, D.step a z * B = C * D.step a z := by
  unfold layer at hB
  induction hB using Submonoid.closure_induction_left with
  | one => exact ⟨1, (D.layer m).one_mem, by simp⟩
  | mul_left x hx y _ ih =>
    obtain ⟨b,hb,hm',u,rfl⟩ := hx
    obtain ⟨c,hc,e⟩ := ih
    have hbu := D.in_layer hb hm' u
    by_cases he : b = a
    · subst b
      refine ⟨D.step a u * c, (D.layer m).mul_mem hbu hc, ?_⟩
      rw [← mul_assoc, H.plus a ha, add_comm z, ← H.plus a ha, mul_assoc, e, mul_assoc]
    obtain ⟨v,hv,h⟩ := H.swap a b ha hb hp (hm.trans_le hm') he z u
    have hv' : v ∈ D.layer m := D.layer_le (n := D.ht a + D.ht b) (by omega) hv
    refine ⟨D.step b u * v * c, (D.layer m).mul_mem ((D.layer m).mul_mem hbu hv') hc, ?_⟩
    rw [← mul_assoc, h, mul_assoc _ _ y, e, ← mul_assoc]

def product {S : Type} [CommRing S] (is : List D.I) (x : D.I → S) :=
  (is.map (fun i => D.step (D.a i) (x i))).prod

theorem g_product {S : Type} [CommRing S] (x : D.I → S) :
    D.g x = D.product (List.finRange D.n) x := by
  rw [product, ← List.ofFn_id, List.map_ofFn]
  rfl

theorem product_cons {S : Type} [CommRing S] (j : D.I) (is : List D.I) (x : D.I → S) :
    D.product (j :: is) x = D.step (D.a j) (x j) * D.product is x := by
  simp only [product, List.map_cons, List.prod_cons]

theorem product_congr {S : Type} [CommRing S] (is : List D.I) {x y : D.I → S}
    (e : ∀ i ∈ is, x i = y i) : D.product is x = D.product is y := by
  unfold product
  exact congrArg List.prod (List.map_congr_left (fun i hi => by rw [e i hi]))

theorem insert_step (H : D.WordLaws k) {m : ℤ} (hm : 0 < m) (i : D.I)
    (hi : m ≤ D.ht (D.a i)) (z : k) (is : List D.I) (hn : is.Nodup) (him : i ∈ is)
    (x : D.I → k) :
    ∃ C ∈ D.layer (m+1), D.step (D.a i) z * D.product is x =
      C * D.product is (Function.update x i (z + x i)) := by
  induction is with
  | nil => simp at him
  | cons j is ih =>
    rw [List.nodup_cons] at hn
    rw [product_cons, product_cons]
    by_cases hij : i = j
    · subst j
      refine ⟨1, (D.layer _).one_mem, ?_⟩
      rw [one_mul, Function.update_self, ← mul_assoc, H.plus _ (D.a_rt i)]
      exact congrArg (_ * ·) (D.product_congr is (fun t ht =>
        (Function.update_of_ne (show t ≠ i by rintro rfl; exact hn.1 ht) (z+x i) x).symm))
    have hmj := D.ht_pos_a j
    have hi' : i ∈ is := (List.mem_cons.mp him).resolve_left hij
    obtain ⟨C,hC,e⟩ := ih hn.2 hi'
    obtain ⟨v,hv,h⟩ := H.swap _ _ (D.a_rt i) (D.a_rt j) (D.ht_pos_a i) hmj
      (fun e => hij (D.inj e).symm) z (x j)
    have hv' : v ∈ D.layer (m+1) :=
      D.layer_le (n := D.ht (D.a i) + D.ht (D.a j)) (by omega) hv
    obtain ⟨B,hB,E⟩ := D.move_layer H (by omega : 0 < m+1) (D.a_rt j) hmj (x j)
      ((D.layer _).mul_mem hv' hC)
    refine ⟨B,hB,?_⟩
    rw [Function.update_of_ne (Ne.symm hij), ← mul_assoc, h, mul_assoc _ _ (D.product is x), e]
    simp only [← mul_assoc]
    rw [mul_assoc _ v C, E]

theorem layer_step (H : D.WordLaws k) {m : ℤ} (hm : 0 < m) {B : Matrix D.J D.J k}
    (hB : B ∈ D.layer m) (x : D.I → k) :
    ∃ C ∈ D.layer (m+1), ∃ y : D.I → k, B * D.g x = C * D.g y := by
  unfold layer at hB
  induction hB using Submonoid.closure_induction_left with
  | one => exact ⟨1, (D.layer _).one_mem, x, rfl⟩
  | mul_left b hb c _ ih =>
    obtain ⟨v,hv,hmv,z,rfl⟩ := hb
    obtain ⟨i,rfl⟩ := D.pos_index hv (hm.trans_le hmv)
    obtain ⟨A,hA,y,eq⟩ := ih
    obtain ⟨T,hT,et⟩ := D.move_layer H (by omega : 0 < m+1) hv (D.ht_pos_a i) z hA
    obtain ⟨U,hU,eu⟩ := D.insert_step H hm i hmv z _ (List.nodup_finRange D.n) (List.mem_finRange i) y
    refine ⟨T * U,(D.layer _).mul_mem hT hU,Function.update y i (z + y i),?_⟩
    rw [mul_assoc, eq, ← mul_assoc, et, mul_assoc, g_product, eu, ← mul_assoc, g_product]

theorem g_zero {S : Type} [CommRing S] : D.g (0 : D.I → S) = 1 := by
  apply List.prod_eq_one
  intro b hb
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
  exact D.step_zero _

theorem collect (H : D.WordLaws k) (B : Matrix D.J D.J k) (hB : B ∈ D.upper) :
    ∃ x : D.I → k, D.g x = B := by
  have aux (n : ℕ) : ∃ C ∈ D.layer ((n:ℤ)+1), ∃ x : D.I → k, B = C * D.g x := by
    induction n with
    | zero =>
      refine ⟨B,?_,0,by rw [g_zero,mul_one]⟩
      suffices h : D.upper (k := k) ≤ D.layer 1 by simpa using h hB
      apply Submonoid.closure_le.mpr
      rintro _ ⟨v,hv,hp,z,rfl⟩
      exact D.in_layer hv (by omega) z
    | succ n ih =>
      obtain ⟨C,hC,x,e⟩ := ih
      obtain ⟨A,hA,y,eq⟩ := D.layer_step H (by omega : (0:ℤ) < n+1) hC x
      rw [Nat.cast_succ]
      exact ⟨A,hA,y,e.trans eq⟩
  let n := Finset.univ.sup D.wt
  obtain ⟨C,hC,x,e⟩ := aux n
  have hc : D.layer (k := k) ((n:ℤ)+1) ≤ ⊥ := by
    apply Submonoid.closure_le.mpr
    rintro _ ⟨v,hv,hp,z,rfl⟩
    obtain ⟨i,rfl⟩ := D.pos_index hv (by omega)
    have hi : D.wt i ≤ n := Finset.le_sup (Finset.mem_univ i)
    unfold wt at hi
    omega
  have ec : C = 1 := hc hC
  exact ⟨x,by rw [e,ec,one_mul]⟩

end Jet.Data

end
end

section

noncomputable section
open scoped Classical
namespace Jet.Data
variable (D : Jet.Data)

def pairing (a : D.V) (j : Fin D.r) : ℤ :=
  (D.B a (D.e j) + D.B (D.e j) a) / D.len j

def tangent {k : Type} [CommRing k] (i : D.I) (j : D.J) : k :=
  let a := D.a i
  let v := D.root j
  match j with
  | Sum.inl q => if D.ht a = 1 then -(D.pairing a q : k) else 0
  | Sum.inr _ =>
    if D.rt (v + a) ∧ D.ht (v + a) = 1 then
      (if D.B a v % 2 = 0 then (1 : k) else -1) *
        (((Finset.range 3).filter (fun n => D.rt (v - (n + 1) • a))).card + 1 : ℕ)
    else 0

def lowSlot {k : Type} [CommRing k] (u : k) (j : D.J) :=
  if D.lev (D.root j) ∧ D.ht (D.root j) = 1 - (↑(D.p*(D.p+1)) : ℤ) then u else 0

def highSlot {k : Type} [CommRing k] (v : k) (j : D.J) :=
  if D.ht (D.root j) = -29 then v else 0

def fixedT {k : Type} [CommRing k] (q l : D.I) (u v : k) (i : D.I) (j : D.J) :=
  if i = q then D.lowSlot u j else if i = l then D.highSlot v j else D.tangent i j

abbrev Arc (k : Type) := List (D.I × ℕ × k)

def arc {k : Type} [CommRing k] (A : D.Arc k) (t : k) : Matrix D.J D.J k :=
  (A.map (fun e => D.step (D.a e.1) (e.2.2 * t ^ e.2.1))).prod

def arcLin {k : Type} [CommRing k] (A : D.Arc k) (i : D.I) : k :=
  (A.map (fun e => if e.1 = i ∧ e.2.1 = 1 then e.2.2 else 0)).sum

structure Spec (k : Type) [Field k] where
  q : D.I
  l : D.I
  u : k
  v : k
  A : D.Arc k
  B : D.Arc k
  wq : D.wt q = D.p + 1
  wl : if D.r = 8 then D.wt l = 10 else l = q
  hu : u ≠ 0
  hv : if D.r = 8 then v ≠ 0 else v = 0
  reg : ∀ i : D.I, ∃ j : Fin D.r, (D.pairing (D.a i) j : k) ≠ 0
  rank : ∀ x : D.I → k, (∀ j, ∑ i, x i * D.fixedT q l u v i j = 0) → x = 0
  Aw : ∀ e ∈ A, D.wt e.1 = (D.p + 1) * e.2.1 ∧ D.lev (D.a e.1)
  Bw : ∀ e ∈ B, D.wt e.1 = 10 * e.2.1
  Aq : D.arcLin A q = 1
  Bl : if D.r = 8 then D.arcLin B l = 1 else B = []
  actA : ∀ (t : k) (j : D.J), Matrix.vecMul D.ξ (D.arc A t) j =
    D.ξ j + D.lowSlot (t ^ D.p * u) j
  actB : ∀ (t : k) (j : D.J), Matrix.vecMul D.ξ (D.arc B t) j =
    D.ξ j + D.highSlot (t ^ D.p * v) j
  bottom : ∀ i : D.I, D.wt i ≤ 29

end Jet.Data

end
end
