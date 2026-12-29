import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.Common

noncomputable section
open scoped Classical Matrix
namespace UPEC

variable {k H : Type} [Field k] [Group H] {n m : ℕ}

def On (r : H → Mat k n) (E : Mat k n) (a : H → Mat k m) :
    Submodule k (RecMat k n m) := by
  refine closedSubspace k {X | X ∈ HomSpace r a ∧ E * X = X} ?_ ?_ ?_
  · exact ⟨(HomSpace r a).zero_mem, Matrix.mul_zero E⟩
  · intro X Y hX hY
    exact ⟨(HomSpace r a).add_mem hX.1 hY.1, by rw [Matrix.mul_add, hX.2, hY.2]⟩
  · intro c X hX
    exact ⟨(HomSpace r a).smul_mem c hX.1, by rw [Matrix.mul_smul, hX.2]⟩

def MultOn (r : H → Mat k n) (E : Mat k n) (a : H → Mat k m) :=
  Module.finrank k (On r E a)

def BalanceOn (τ : H →* H) (u : H) (r : H → Mat k n) (ε : k) (E : Mat k n) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ a : H →* Mat k m, Irr a →
    MultOn r E a = MultOn r E (Dual τ a) ∧ (Sign τ u a (-ε) → Even (MultOn r E a))

structure Proj (r : H → Mat k n) (E : Mat k n) : Prop where
  hom : E ∈ HomSpace r r
  sq : E * E = E

structure Cut (r : H → Mat k n) (E : Mat k n) (a : H → Mat k m)
    (i : RecMat k n m) (p : RecMat k m n) : Prop where
  incl : i ∈ On r E a
  proj : p ∈ HomSpace a r
  supp : p * E = p
  retract : p * i = 1

structure PairOn (τ : H →* H) (u : H) (r : H → Mat k n) (ε : k)
    (E B : Mat k n) : Prop where
  inv (h : H) : (r h)ᵀ * B * r (τ h) = B
  sym : Bᵀ = ε • (B * r u)
  supp : B * E = B
  left : ∃ C, C * B = E

variable {τ : H →* H} {u : H} {ε : k} {r : H → Mat k n} {a : H → Mat k m}
  {E B : Mat k n} {i : RecMat k n m} {p : RecMat k m n}

omit [Group H] in
theorem mem_on : i ∈ On r E a ↔ i ∈ HomSpace r a ∧ E * i = i := Iff.rfl

omit [Group H] in
theorem multOn_ne_zero_iff : MultOn r E a ≠ 0 ↔ ∃ i ∈ On r E a, i ≠ 0 := by
  unfold MultOn
  rw [Ne, Submodule.finrank_eq_zero, ← ne_eq, Submodule.ne_bot_iff]

omit [Group H] in
@[simp] theorem on_one (r : H → Mat k n) (a : H → Mat k m) :
    On r 1 a = HomSpace r a := by
  ext X
  simp [mem_on]

omit [Group H] in
@[simp] theorem multOn_one (r : H → Mat k n) (a : H → Mat k m) :
    MultOn r 1 a = Mult r a := by
  unfold MultOn Mult
  rw [on_one]

@[simp] theorem balanceOn_one : BalanceOn τ u r ε 1 ↔ Balance τ u r ε := by
  simp only [BalanceOn, Balance, multOn_one]

omit [Group H] in
@[simp] theorem multOn_zero (r : H → Mat k n) (a : H → Mat k m) :
    MultOn r 0 a = 0 := by
  rw [← not_ne_iff, multOn_ne_zero_iff]
  rintro ⟨X, hX, hn⟩
  exact hn (by simpa using (mem_on.mp hX).2.symm)

@[simp] theorem balanceOn_zero : BalanceOn τ u r ε 0 := by
  intro m hm a ha
  simp

@[simp] theorem pairOn_one : PairOn τ u r ε 1 B ↔ Pair τ u r ε B := by
  constructor
  · intro h
    exact ⟨isUnit_iff_exists_inv'.mpr h.left, h.inv, h.sym⟩
  · intro h
    exact ⟨h.inv, h.sym, Matrix.mul_one B, isUnit_iff_exists_inv'.mp h.unit⟩

theorem Proj.one (r : H → Mat k n) : Proj r 1 := by
  exact ⟨mem_homSpace.mpr fun h => by simp, one_mul _⟩

theorem PairOn.transpose_supp (hB : PairOn τ u r ε E B) (hE : Proj r E) : Eᵀ * B = B := by
  apply Matrix.transpose_injective
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, hB.sym, Matrix.smul_mul,
    Matrix.mul_assoc, mem_homSpace.mp hE.hom, ← Matrix.mul_assoc, hB.supp]

omit [Group H] in
theorem Cut.incl_hom (hc : Cut r E a i p) : i ∈ HomSpace r a :=
  (mem_on.mp hc.incl).1

omit [Group H] in
theorem Cut.fixed (hc : Cut r E a i p) : E * i = i :=
  (mem_on.mp hc.incl).2

omit [Group H] in
theorem Cut.left_rem (hc : Cut r E a i p) (hE : Proj r E) :
    E * (E - i * p) = E - i * p := by
  rw [Matrix.mul_sub, hE.sq, ← Matrix.mul_assoc, hc.fixed]

omit [Group H] in
theorem Cut.right_rem (hc : Cut r E a i p) (hE : Proj r E) :
    (E - i * p) * E = E - i * p := by
  rw [Matrix.sub_mul, hE.sq, Matrix.mul_assoc, hc.supp]

omit [Group H] in
theorem Cut.rem_incl (hc : Cut r E a i p) : (E - i * p) * i = 0 := by
  rw [Matrix.sub_mul, hc.fixed, Matrix.mul_assoc, hc.retract, Matrix.mul_one, sub_self]

omit [Group H] in
theorem Cut.proj_rem (hc : Cut r E a i p) : p * (E - i * p) = 0 := by
  rw [Matrix.mul_sub, hc.supp, ← Matrix.mul_assoc, hc.retract, Matrix.one_mul, sub_self]

theorem Cut.rem (hc : Cut r E a i p) (hE : Proj r E) : Proj r (E - i * p) := by
  constructor
  · refine (HomSpace r r).sub_mem hE.hom (mem_homSpace.mpr ?_)
    intro h
    rw [← Matrix.mul_assoc, mem_homSpace.mp hc.incl_hom h, Matrix.mul_assoc,
      mem_homSpace.mp hc.proj h, Matrix.mul_assoc]
  · rw [Matrix.mul_sub, hc.right_rem hE, ← Matrix.mul_assoc, hc.rem_incl,
      Matrix.zero_mul, sub_zero]

omit [Group H] in
theorem Cut.lt (hc : Cut r E a i p) (hE : Proj r E) (hm : 0 < m) :
    MultOn r (E - i * p) r < MultOn r E r := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_not_ge ?_ ?_
  · intro X hX
    obtain ⟨h, hx⟩ := mem_on.mp hX
    refine mem_on.mpr ⟨h, ?_⟩
    calc E * X = E * ((E - i * p) * X) := by rw [hx]
         _ = X := by rw [← Matrix.mul_assoc, hc.left_rem hE, hx]
  · intro h
    have h' := (mem_on.mp (h (mem_on.mpr ⟨hE.hom, hE.sq⟩))).2
    rw [hc.right_rem hE] at h'
    have hi := hc.rem_incl
    rw [h', hc.fixed] at hi
    have hf := hc.retract
    rw [hi, Matrix.mul_zero] at hf
    have : NeZero m := ⟨hm.ne'⟩
    exact zero_ne_one hf

end UPEC
