import Conjectures.LanglandsBridges.ExceptionalCoadjointIntegralPositions.IPCoordinates
import Conjectures.LanglandsBridges.LatticeCosetBoxCount

/-! Projection to a fixed set of coordinates and its residue homomorphism. -/

noncomputable section
open scoped Classical
namespace IP.Count

variable {G : Type} [AddCommGroup G]

/-- Coset boxes indexed by possible values on the complementary coordinates. -/
abbrev Family {r : ℕ} {A : Type} (f : (Fin r → ℤ) →+ G) (t : A → G) (m : ℕ) :=
  Σ a : A, {z : Fin r → Fin (m+1) // f (fun i => ((z i).val : ℤ)) = t a}

def enum (S : Finset N) : Fin S.card ≃ ↥S :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm

def pack (S : Finset N) {α : Type} [Zero α] (x : Fin S.card → α) : N → α :=
  fun i => if h : i ∈ S then x ((enum S).symm ⟨i, h⟩) else 0

theorem pack_zero (S : Finset N) {α : Type} [Zero α] (x : Fin S.card → α)
    {i : N} (hi : i ∉ S) : pack S x i = 0 := by
  simp [pack, hi]

theorem pack_enum (S : Finset N) {α : Type} [Zero α] (x : Fin S.card → α)
    (i : Fin S.card) : pack S x (enum S i).val = x i := by
  simp [pack]

theorem pack_on (S : Finset N) {α : Type} [Zero α] (x : N → α) {i : N} (hi : i ∈ S) :
    pack S (fun j => x (enum S j).val) i = x i := by
  simp [pack, hi]

def imageOn (S : Finset N) (φ : D →+ G) : AddSubgroup G := by
  refine ⟨⟨⟨{g | ∃ y : D, (∀ i, i ∉ S → y i = 0) ∧ φ y = g},?_⟩,?_⟩,?_⟩
  · rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    refine ⟨x + y, fun i hi => ?_, map_add _ _ _⟩
    rw [Pi.add_apply, hx i hi, hy i hi, add_zero]
  · exact ⟨0, fun _ _ => rfl, map_zero _⟩
  · rintro _ ⟨x,hx,rfl⟩
    refine ⟨-x, fun i hi => ?_, map_neg _ _⟩
    rw [Pi.neg_apply, hx i hi, neg_zero]

def residue (S : Finset N) (φ : D →+ G) : (Fin S.card → ℤ) →+ imageOn S φ where
  toFun x := ⟨φ (pack S x), pack S x, fun _ hi => pack_zero S x hi, rfl⟩
  map_zero' := by
    apply Subtype.ext
    change φ (pack S 0) = 0
    have h : pack S (0 : Fin S.card → ℤ) = 0 := by
      funext i
      simp [pack]
    rw [h, map_zero]
  map_add' := by
    intro x y
    apply Subtype.ext
    change φ (pack S (x+y)) = φ (pack S x) + φ (pack S y)
    rw [← map_add]
    congr 1
    funext i
    by_cases hi : i ∈ S <;> simp [pack,hi]

theorem surjective_residue (S : Finset N) (φ : D →+ G) :
    Function.Surjective (residue S φ) := by
  rintro ⟨_, y, hy, rfl⟩
  refine ⟨fun i => y (enum S i).val, Subtype.ext ?_⟩
  change φ (pack S (fun i => y (enum S i).val)) = φ y
  congr 1
  funext i
  by_cases hi : i ∈ S
  · exact pack_on S y hi
  · rw [pack_zero S _ hi, hy i hi]

theorem card_bound {A B T : Type} [Finite B] (f : A → T) (g : B → T)
    (hf : Function.Injective f) (h : ∀ a, ∃ b, g b = f a) :
    Nat.card A ≤ Nat.card B := by
  choose t ht using h
  apply Nat.card_le_card_of_injective t
  intro a b hab
  apply hf
  rw [← ht, ← ht, hab]

end IP.Count
end

/-! Each binary corner with an integral extension determines a coset in
the image of the unrestricted coordinates. -/

noncomputable section
open scoped Classical
namespace IP.Count

structure Model (G : Type) [AddCommGroup G] where
  n : ℕ
  adj : Bool
  I : Finset N
  sub : I ⊆ rootsys n
  F : V → Prop
  box_rule : ∀ d, valid n d → (small n I d → F d) ∧
    ((∀ j ∈ J n I, H n < d j) → (F d ↔ small n I d))
  B : ℕ
  bounded : ∀ d, valid n d → F d → ∀ i ∈ I, d i ≤ B
  binary : ∀ d, valid n d → small n I d → ∀ i ∈ I, d i ≤ 1
  fixed : ∀ d d', (∀ i ∈ I, d i = d' i) → (small n I d ↔ small n I d')
  φ : D →+ G
  lattice : ∀ x, lat n adj x ↔ φ x = 0

def vals {m : ℕ} (x : N → Fin m) : V := fun i => (x i).val

namespace Model

variable {G : Type} [AddCommGroup G] (P : Model G)

abbrev S := J P.n P.I

abbrev Corner := {x : N → Fin 2 //
  (∀ i, i ∉ P.I → vals x i = 0) ∧ small P.n P.I (vals x) ∧
    ∃ y, supp P.n y ∧ lat P.n P.adj y ∧ ∀ i ∈ P.I, y i = IP.cast (vals x) i}

abbrev Points (m : ℕ) := {x : N → Fin (m+1) //
  valid P.n (vals x) ∧ lat P.n P.adj (IP.cast (vals x)) ∧ P.F (vals x)}

theorem separate {i : N} (hi : i ∈ P.I) : i ∉ P.S :=
  fun h => (Finset.mem_sdiff.mp h).2 hi

theorem outside {i : N} (hi : i ∉ rootsys P.n) : i ∉ P.S :=
  fun h => hi (Finset.mem_sdiff.mp h).1

def target (a : P.Corner) : imageOn P.S P.φ := by
  refine ⟨-P.φ (IP.cast (vals a.val)), ?_⟩
  obtain ⟨y, hy, hl, ha⟩ := a.property.2.2
  refine ⟨y - IP.cast (vals a.val), ?_, ?_⟩
  · intro i hi
    rw [Pi.sub_apply, sub_eq_zero]
    by_cases h : i ∈ P.I
    · exact ha i h
    · have hout : i ∉ rootsys P.n := fun hm => hi (Finset.mem_sdiff.mpr ⟨hm,h⟩)
      rw [hy i hout]
      simp [IP.cast, a.property.1 i h]
  · rw [map_sub, (P.lattice y).mp hl, zero_sub]

abbrev Pairs (m : ℕ) := Family (residue P.S P.φ) P.target m

variable {m : ℕ}

def join (a : P.Corner) (z : Fin P.S.card → Fin (m+1)) : V :=
  vals a.val + pack P.S (fun i => (z i).val)

theorem join_out (a : P.Corner) (z : Fin P.S.card → Fin (m+1))
    {i : N} (hi : i ∉ P.S) : P.join a z i = vals a.val i := by
  rw [join, Pi.add_apply, pack_zero P.S _ hi, add_zero]

theorem join_enum (a : P.Corner) (z : Fin P.S.card → Fin (m+1))
    (i : Fin P.S.card) : P.join a z (enum P.S i).val = (z i).val := by
  have hi := (Finset.mem_sdiff.mp (enum P.S i).property).2
  rw [join, Pi.add_apply, pack_enum, a.property.1 _ hi, zero_add]

theorem join_valid (a : P.Corner) (z : Fin P.S.card → Fin (m+1)) :
    valid P.n (P.join a z) := by
  intro i hi
  rw [P.join_out a z (P.outside hi)]
  exact a.property.1 _ (fun h => hi (P.sub h))

theorem join_small (a : P.Corner) (z : Fin P.S.card → Fin (m+1)) :
    small P.n P.I (P.join a z) :=
  (P.fixed _ _ (fun _ hi => P.join_out a z (P.separate hi))).mpr a.property.2.1

theorem join_lat (a : P.Corner) (z : Fin P.S.card → Fin (m+1)) :
    lat P.n P.adj (IP.cast (P.join a z)) ↔
      residue P.S P.φ (fun i => ((z i).val : ℤ)) = P.target a := by
  have he : IP.cast (P.join a z) =
      IP.cast (vals a.val) + pack P.S (fun i => ((z i).val : ℤ)) := by
    funext i
    by_cases hi : i ∈ P.S <;> simp [IP.cast, join, pack, hi]
  rw [P.lattice, he, map_add, add_comm, add_eq_zero_iff_eq_neg]
  rw [Subtype.ext_iff]
  rfl

def decode (x : P.Pairs m) : V := P.join x.1 x.2.val

theorem decode_injective (m : ℕ) : Function.Injective (P.decode (m := m)) := by
  rintro ⟨a,u⟩ ⟨b,v⟩ he
  change P.join a u.val = P.join b v.val at he
  have hab : a = b := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    change vals a.val i = vals b.val i
    by_cases hi : i ∈ P.I
    · rw [← P.join_out a u.val (P.separate hi), ← P.join_out b v.val (P.separate hi), he]
    · rw [a.property.1 i hi, b.property.1 i hi]
  subst b
  have huv : u = v := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    rw [← P.join_enum a u.val i, ← P.join_enum a v.val i, he]
  subst v
  rfl

end Model
end IP.Count
end

/-! The small points are exactly the contributions from the binary corners
as soon as the box contains both zero and one. -/

noncomputable section
open scoped Classical
namespace IP.Count.Model

variable {G : Type} [AddCommGroup G] (P : Model G) {m : ℕ}

theorem join_on (a : P.Corner) (z : Fin P.S.card → Fin (m+1)) {i : N} (hi : i ∈ P.S) :
    P.join a z i = (z ((enum P.S).symm ⟨i,hi⟩)).val := by
  rw [join, Pi.add_apply, a.property.1 i (Finset.mem_sdiff.mp hi).2, zero_add]
  simp [pack,hi]

theorem lower (m : ℕ) (hm : 0 < m) : Nat.card (P.Pairs m) ≤ Nat.card (P.Points m) := by
  apply card_bound P.decode (fun q : P.Points m => vals q.val) (P.decode_injective m)
  rintro ⟨a, z, hz⟩
  have hbound (i : N) : P.join a z i < m+1 := by
    by_cases hi : i ∈ P.S
    · rw [P.join_on a z hi]
      exact Fin.isLt _
    · rw [P.join_out a z hi]
      exact lt_of_lt_of_le (a.val i).isLt (by omega)
  let q : N → Fin (m+1) := fun i => ⟨P.join a z i, hbound i⟩
  have hv := P.join_valid a z
  have hf := (P.box_rule _ hv).1 (P.join_small a z)
  exact ⟨⟨q, hv, (P.join_lat a z).mpr hz, hf⟩, rfl⟩

theorem small_decode (q : P.Points m) (hs : small P.n P.I (vals q.val)) :
    ∃ x : P.Pairs m, P.decode x = vals q.val := by
  let y : N → Fin 2 := fun i => if hi : i ∈ P.I then
    ⟨vals q.val i, Nat.lt_succ_of_le (P.binary _ q.property.1 hs i hi)⟩ else 0
  have hsame (i) (hi : i ∈ P.I) : vals y i = vals q.val i := by simp [vals, y, hi]
  have hy : ∀ i, i ∉ P.I → vals y i = 0 := by
    intro i hi
    simp [vals,y,hi]
  have hu : supp P.n (IP.cast (vals q.val)) := by
    intro i hi
    simp [IP.cast, q.property.1 i hi]
  have hres (i) (hi : i ∈ P.I) : IP.cast (vals q.val) i = IP.cast (vals y) i := by
    rw [IP.cast, IP.cast, hsame i hi]
  let a : P.Corner := ⟨y, hy, (P.fixed _ _ hsame).mpr hs,
    IP.cast (vals q.val), hu, q.property.2.1, hres⟩
  let z : Fin P.S.card → Fin (m+1) := fun j => q.val (enum P.S j).val
  have he : P.join a z = vals q.val := by
    funext i
    by_cases hi : i ∈ P.S
    · rw [P.join_on a z hi]
      simp [z, vals]
    rw [P.join_out a z hi]
    by_cases h : i ∈ P.I
    · exact hsame i h
    · have hout : i ∉ rootsys P.n := fun hm => hi (Finset.mem_sdiff.mpr ⟨hm,h⟩)
      rw [q.property.1 i hout]
      exact hy i h
  refine ⟨⟨a,z,(P.join_lat a z).mp ?_⟩, he⟩
  rw [he]
  exact q.property.2.1

end IP.Count.Model
end

/-! A nonsmall point can be encoded by a bounded vector, a choice of a
free coordinate of size at most H, and all the other free coordinates. -/

noncomputable section
open scoped Classical
namespace IP.Count.Model

variable {G : Type} [AddCommGroup G] (P : Model G) {m : ℕ}

abbrev Edge (m : ℕ) :=
  Σ j : ↥P.S, (N → Fin (P.B+1)) × Fin (H P.n+1) × (↥(P.S.erase j.val) → Fin (m+1))

def budget : ℕ := P.S.card * (P.B+1)^8 * (H P.n+1)

theorem card_edge (m : ℕ) :
    Nat.card (P.Edge m) = P.budget * (m+1)^(P.S.card-1) := by
  have he (j : ↥P.S) : (P.S.erase j.val).card = P.S.card-1 :=
    Finset.card_erase_of_mem j.property
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
    he, Finset.sum_const, Finset.card_univ, smul_eq_mul, budget, N, mul_assoc]

def edge_val (b : P.Edge m) : V := fun i =>
  if i = b.1.val then b.2.2.1.val
  else if hi : i ∈ P.S.erase b.1.val then (b.2.2.2 ⟨i, hi⟩).val else (b.2.1 i).val

theorem nonsmall_edge (q : P.Points m) (hs : ¬ small P.n P.I (vals q.val)) :
    ∃ b : P.Edge m, P.edge_val b = vals q.val := by
  have he : ∃ j ∈ P.S, vals q.val j ≤ H P.n := by
    by_contra! h
    exact hs (((P.box_rule _ q.property.1).2 h).mp q.property.2.2)
  obtain ⟨j, hj, hjb⟩ := he
  let y : N → Fin (P.B+1) := fun i => if hi : i ∈ P.I then
    ⟨vals q.val i, Nat.lt_succ_of_le (P.bounded _ q.property.1 q.property.2.2 i hi)⟩ else 0
  let t : Fin (H P.n+1) := ⟨vals q.val j, Nat.lt_succ_of_le hjb⟩
  let z : ↥(P.S.erase j) → Fin (m+1) := fun i => q.val i.val
  refine ⟨⟨⟨j,hj⟩,y,t,z⟩, ?_⟩
  funext i
  by_cases hij : i = j
  · subst i
    simp [edge_val,t]
  by_cases hi : i ∈ P.S
  · simp [edge_val, hij, hi, z, vals]
  by_cases hm : i ∈ P.I
  · simp [edge_val, hij, hi, hm, y]
  have hout : i ∉ rootsys P.n := fun h => hi (Finset.mem_sdiff.mpr ⟨h,hm⟩)
  rw [q.property.1 i hout]
  simp [edge_val, hij, hi, hm, y]

theorem upper (m : ℕ) :
    Nat.card (P.Points m) ≤ Nat.card (P.Pairs m) + P.budget * (m+1)^(P.S.card-1) := by
  rw [← P.card_edge, ← Nat.card_sum]
  apply card_bound (fun q : P.Points m => vals q.val)
    (Sum.elim P.decode P.edge_val)
  · intro q q' he
    apply Subtype.ext
    funext i
    exact Fin.ext (congrFun he i)
  · intro q
    by_cases hs : small P.n P.I (vals q.val)
    · obtain ⟨x,hx⟩ := P.small_decode q hs
      exact ⟨Sum.inl x, hx⟩
    · obtain ⟨b,hb⟩ := P.nonsmall_edge q hs
      exact ⟨Sum.inr b, hb⟩

end IP.Count.Model
end

/-! Summing the bounds of `Conjectures.LanglandsBridges.LatticeCosetBoxCount`
over a finite family of cosets and allowing a boundary term. -/

noncomputable section
open scoped Classical
namespace IP.Count

private theorem power_bound (r p : ℕ) (hr : 0 < r) :
    ∃ C : ℕ, ∀ n b a : ℕ, 0 < n → b ≤ n → a ≤ b + p →
      a ^ r ≤ b ^ r + C * n ^ (r - 1) := by
  cases r with
  | zero => omega
  | succ r =>
    induction r with
    | zero => exact ⟨p, fun _ _ _ _ _ h => by simpa using h⟩
    | succ r ih =>
      obtain ⟨C,hC⟩ := ih (Nat.succ_pos _)
      refine ⟨C + (1+p)^(r+1) * p, ?_⟩
      intro n b a hn hb ha
      have he := hC n b a hn hb ha
      simp only [Nat.add_sub_cancel] at he ⊢
      have hm : a ≤ (1+p)*n := by
        rw [add_mul, one_mul]
        exact ha.trans (Nat.add_le_add hb (Nat.le_mul_of_pos_right p hn))
      calc
        a ^ (r+1+1) ≤ a ^ (r+1) * (b+p) := by rw [pow_succ]; gcongr
        _ = a^(r+1) * b + a^(r+1) * p := by rw [mul_add]
        _ ≤ (b^(r+1) + C*n^r)*b + ((1+p)*n)^(r+1)*p := by gcongr
        _ ≤ b^(r+1)*b + C*n^r*n + ((1+p)*n)^(r+1)*p := by
          rw [add_mul]
          gcongr
        _ = b^(r+1+1) + (C + (1+p)^(r+1)*p)*n^(r+1) := by rw [mul_pow]; ring

variable {r : ℕ} {A G : Type} [Finite A] [AddCommGroup G] [Fintype G]

private theorem family_bounds (hr : 0 < r) (f : (Fin r → ℤ) →+ G)
    (hf : Function.Surjective f) (t : A → G) :
    ∃ C : ℕ, ∀ m : ℕ,
      Nat.card G * Nat.card (Family f t m) ≤ Nat.card A * (m+1)^r + C*(m+1)^(r-1) ∧
      Nat.card A * (m+1)^r ≤ Nat.card G * Nat.card (Family f t m) + C*(m+1)^(r-1) := by
  let _ := Fintype.ofFinite A
  let p := Fintype.card G
  obtain ⟨C,hC⟩ := power_bound r p hr
  refine ⟨Nat.card A * C, ?_⟩
  intro m
  let n := m+1
  let b := p * (n/p)
  let c (a : A) := Fintype.card {z : Fin r → Fin n // f (fun i => ((z i).val : ℤ)) = t a}
  have hb : b ≤ n := Nat.mul_div_le n p
  have hn : n ≤ b+p := by
    have hp : 0 < p := Fintype.card_pos
    have hm : n % p + b = n := Nat.mod_add_div n p
    have hl := Nat.mod_lt n hp
    omega
  have hc (a : A) :
      p * c a ≤ n^r + C*n^(r-1) ∧ n^r ≤ p * c a + C*n^(r-1) := by
    obtain ⟨lo,hi,_⟩ := Conjectures.LanglandsBridges.LatticeCosetBoxCount r G f hf n (t a)
    exact ⟨hi.trans (hC n n (b+p) (Nat.succ_pos _) le_rfl (Nat.add_le_add_right hb _)),
      (hC n b n (Nat.succ_pos _) hb hn).trans (Nat.add_le_add_right lo _)⟩
  have hcard : Nat.card (Family f t m) = ∑ a, c a := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  rw [hcard, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hu := Finset.sum_le_sum (s := Finset.univ) fun a _ => (hc a).1
  have hl := Finset.sum_le_sum (s := Finset.univ) fun a _ => (hc a).2
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_assoc, mul_left_comm, mul_comm, p, n] using And.intro hu hl

theorem estimate (hr : 0 < r) (f : (Fin r → ℤ) →+ G)
    (hf : Function.Surjective f) (t : A → G) (u : ℕ → ℕ) (B : ℕ)
    (hl : ∀ m, 0 < m → Nat.card (Family f t m) ≤ u m)
    (hu : ∀ m, u m ≤ Nat.card (Family f t m) + B*(m+1)^(r-1)) :
    ∃ K : ℕ, ∀ m : ℕ,
      |(Nat.card G : ℤ) * u m - (Nat.card A : ℤ) * ((m:ℤ)+1)^r| ≤
        (K : ℤ) * ((m:ℤ)+1)^(r-1) := by
  obtain ⟨C,hC⟩ := family_bounds hr f hf t
  refine ⟨C + Nat.card G * B + Nat.card A, ?_⟩
  intro m
  obtain ⟨hhi,hlo⟩ := hC m
  have h1 : Nat.card G * u m ≤ Nat.card A * (m+1)^r +
      (C + Nat.card G * B + Nat.card A) * (m+1)^(r-1) := by
    have h := Nat.mul_le_mul_left (Nat.card G) (hu m)
    rw [mul_add, ← mul_assoc] at h
    rw [add_mul, add_mul]
    omega
  have h2 : Nat.card A * (m+1)^r ≤ Nat.card G * u m +
      (C + Nat.card G * B + Nat.card A) * (m+1)^(r-1) := by
    rw [add_mul, add_mul]
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst m
      simp only [zero_add, one_pow, mul_one]
      omega
    · have h := Nat.mul_le_mul_left (Nat.card G) (hl m hm)
      omega
  rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  exact_mod_cast And.intro h1 h2

end IP.Count
end

/-! The box asymptotic for an integrality condition given by a finite group. -/

namespace IP

theorem count_estimate {G : Type} [AddCommGroup G] [Fintype G]
    (n : ℕ) (adj : Bool) (I : Finset N) (hI : I ⊆ rootsys n) (F : V → Prop)
    (hbox : ∀ d, valid n d → (small n I d → F d) ∧
      ((∀ j ∈ J n I, H n < d j) → (F d ↔ small n I d)))
    (hb : ∃ B : ℕ, ∀ d, valid n d → F d → ∀ i ∈ I, d i ≤ B)
    (hs : ∀ d, valid n d → small n I d → ∀ i ∈ I, d i ≤ 1)
    (hsmall : ∀ d d', (∀ i ∈ I, d i = d' i) → (small n I d ↔ small n I d'))
    (φ : D →+ G) (hlat : ∀ x, lat n adj x ↔ φ x = 0)
    (hidx : Nat.card {g : G // ∃ y : D, (∀ i, i ∉ J n I → y i = 0) ∧ φ y = g} =
      idx n adj I) :
    0 < (J n I).card → ∃ K : ℕ, ∀ m : ℕ,
      |(idx n adj I : ℤ) * (box n adj F m : ℤ) -
        (num n adj I : ℤ) * ((m:ℤ) + 1) ^ (J n I).card| ≤
          (K : ℤ) * ((m:ℤ) + 1) ^ ((J n I).card - 1) := by
  classical
  intro hJ
  obtain ⟨B,hB⟩ := hb
  let P : Count.Model G := ⟨n, adj, I, hI, F, hbox, B, hB, hs, hsmall, φ, hlat⟩
  have hi : Nat.card ↥(Count.imageOn P.S P.φ) = idx n adj I := hidx
  have hn : Nat.card P.Corner = num n adj I := rfl
  have he := Count.estimate hJ (Count.residue P.S P.φ) (Count.surjective_residue P.S P.φ)
    P.target (fun m => Nat.card (P.Points m)) P.budget P.lower P.upper
  rw [hi, hn] at he
  exact he

end IP
