import Mathlib
namespace NC
abbrev G (p : ℕ) := (Fin 2 → ZMod p) ≃ₗ[ZMod p] (Fin 2 → ZMod p)
def D {p : ℕ} (g : G p) : Prop := ∃ a b : ZMod p, a ≠ 0 ∧ b ≠ 0 ∧
  ∀ v : Fin 2 → ZMod p, g v = ![a * v 0, b * v 1]
def S {p : ℕ} (g : G p) : Prop := ∃ a b : ZMod p, a ≠ 0 ∧ b ≠ 0 ∧
  ∀ v : Fin 2 → ZMod p, g v = ![a * v 1, b * v 0]
end NC


namespace NC
variable {p : ℕ} [Fact p.Prime]

theorem dd {g h : G p} (hg : D g) (hh : D h) : D (g*h) := by
  obtain ⟨a,b,ha,hb,hg⟩ := hg
  obtain ⟨c,d,hc,hd,hh⟩ := hh
  refine ⟨a*c, b*d, mul_ne_zero ha hc, mul_ne_zero hb hd, ?_⟩
  intro v
  change g (h v) = _
  rw [hh, hg]
  simp [mul_assoc]

theorem ds {g h : G p} (hg : D g) (hh : S h) : S (g*h) := by
  obtain ⟨a,b,ha,hb,hg⟩ := hg
  obtain ⟨c,d,hc,hd,hh⟩ := hh
  refine ⟨a*c, b*d, mul_ne_zero ha hc, mul_ne_zero hb hd, ?_⟩
  intro v
  change g (h v) = _
  rw [hh, hg]
  simp [mul_assoc]

theorem sd {g h : G p} (hg : S g) (hh : D h) : S (g*h) := by
  obtain ⟨a,b,ha,hb,hg⟩ := hg
  obtain ⟨c,d,hc,hd,hh⟩ := hh
  refine ⟨a*d, b*c, mul_ne_zero ha hd, mul_ne_zero hb hc, ?_⟩
  intro v
  change g (h v) = _
  rw [hh, hg]
  simp [mul_assoc]

theorem ss {g h : G p} (hg : S g) (hh : S h) : D (g*h) := by
  obtain ⟨a,b,ha,hb,hg⟩ := hg
  obtain ⟨c,d,hc,hd,hh⟩ := hh
  refine ⟨a*d, b*c, mul_ne_zero ha hd, mul_ne_zero hb hc, ?_⟩
  intro v
  change g (h v) = _
  rw [hh, hg]
  simp [mul_assoc]

theorem invD {g : G p} (hg : D g) : D g⁻¹ := by
  obtain ⟨a,b,ha,hb,hg⟩ := hg
  refine ⟨a⁻¹, b⁻¹, inv_ne_zero ha, inv_ne_zero hb, ?_⟩
  intro v
  apply g.injective
  change g (g.symm v) = _
  rw [g.apply_symm_apply, hg]
  funext i
  fin_cases i <;> simp [ha, hb]

theorem invS {g : G p} (hg : S g) : S g⁻¹ := by
  obtain ⟨a,b,ha,hb,hg⟩ := hg
  refine ⟨b⁻¹, a⁻¹, inv_ne_zero hb, inv_ne_zero ha, ?_⟩
  intro v
  apply g.injective
  change g (g.symm v) = _
  rw [g.apply_symm_apply, hg]
  funext i
  fin_cases i <;> simp [ha, hb]

end NC



namespace NC
variable {p : ℕ} [Fact p.Prime]

theorem axes (g : G p) : (D g ∨ S g) ↔
    ((∀ v : Fin 2 → ZMod p, v 1 = 0 → (g v) 1 = 0) ∧
      (∀ v : Fin 2 → ZMod p, v 0 = 0 → (g v) 0 = 0)) ∨
    ((∀ v : Fin 2 → ZMod p, v 1 = 0 → (g v) 0 = 0) ∧
      (∀ v : Fin 2 → ZMod p, v 0 = 0 → (g v) 1 = 0)) := by
  constructor
  · rintro (⟨a,b,_,_,he⟩|⟨a,b,_,_,he⟩)
    · left
      constructor <;> intro v h <;> simp [he,h]
    · right
      constructor <;> intro v h <;> simp [he,h]
  let u : Fin 2 → ZMod p := ![1,0]
  let w : Fin 2 → ZMod p := ![0,1]
  have nu : g u 0 = 0 → g u 1 = 0 → False := by
    intro h k
    have he : g u = g 0 := by
      rw [map_zero]
      funext i
      fin_cases i
      · exact h
      · exact k
    have hu := congrFun (g.injective he) 0
    simp [u] at hu
  have nw : g w 0 = 0 → g w 1 = 0 → False := by
    intro h k
    have he : g w = g 0 := by
      rw [map_zero]
      funext i
      fin_cases i
      · exact h
      · exact k
    have hw := congrFun (g.injective he) 1
    simp [w] at hw
  have expand (v : Fin 2 → ZMod p) : g v = v 0 • g u + v 1 • g w := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    funext i
    fin_cases i <;> simp [u,w]
  rintro (⟨h,k⟩|⟨h,k⟩)
  · have h₁ := h u rfl
    have h₀ := k w rfl
    refine Or.inl ⟨g u 0, g w 1, fun z => nu z h₁, nw h₀, ?_⟩
    intro v
    rw [expand]
    funext i
    fin_cases i <;> simp [h₀,h₁,mul_comm]
  · have h₀ := h u rfl
    have h₁ := k w rfl
    refine Or.inr ⟨g w 0, g u 1, fun z => nw z h₁, nu h₀, ?_⟩
    intro v
    rw [expand]
    funext i
    fin_cases i <;> simp [h₀,h₁,mul_comm]

end NC



theorem smallIndex {G : Type*} [Group G] (C N : Subgroup G)
    (h : ∀ x ∈ N, ∀ y ∈ N, x ∉ C → y ∉ C → x⁻¹ * y ∈ C) :
    (C.subgroupOf N).index ≤ 2 := by
  classical
  let q : N → (N ⧸ C.subgroupOf N) := QuotientGroup.mk
  let b : (N ⧸ C.subgroupOf N) → Bool := fun u => decide (q 1 = u)
  have inj : Function.Injective b := by
    intro u v
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective u
    obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective v
    have mem (z : N) : q 1 = q z ↔ (z : G) ∈ C := by
      rw [show q 1 = q z ↔ (1 : N)⁻¹ * z ∈ C.subgroupOf N from QuotientGroup.eq]
      simp only [inv_one, one_mul, Subgroup.mem_subgroupOf]
    change decide (q 1 = q x) = decide (q 1 = q y) → q x = q y
    intro hb
    have he : q 1 = q x ↔ q 1 = q y := by simpa using hb
    by_cases hx : q 1 = q x
    · exact hx.symm.trans (he.mp hx)
    · exact QuotientGroup.eq.mpr (Subgroup.mem_subgroupOf.mpr
        (h x x.property y y.property (mt (mem x).mpr hx) (mt (mem y).mpr (mt he.mpr hx))))
  exact (Nat.card_le_card_of_injective b inj).trans (by rw [Nat.card_eq_fintype_card]; decide)


open NC


theorem Conjectures.Goldbach.SplitCartanNormalizerSubgroups : (∀ p : ℕ, p.Prime →
    ∃ Cs Ns : Subgroup ((Fin 2 → ZMod p) ≃ₗ[ZMod p] (Fin 2 → ZMod p)),
      (∀ g, g ∈ Cs ↔ ∃ a b : ZMod p, a ≠ 0 ∧ b ≠ 0 ∧
        ∀ v : Fin 2 → ZMod p, g v = ![a * v 0, b * v 1]) ∧
      (∀ g, g ∈ Ns ↔
        (∃ a b : ZMod p, a ≠ 0 ∧ b ≠ 0 ∧
          ∀ v : Fin 2 → ZMod p, g v = ![a * v 0, b * v 1]) ∨
        (∃ a b : ZMod p, a ≠ 0 ∧ b ≠ 0 ∧
          ∀ v : Fin 2 → ZMod p, g v = ![a * v 1, b * v 0])) ∧
      Cs ≤ Ns ∧
      (∀ n ∈ Ns, ∀ c ∈ Cs, n * c * n⁻¹ ∈ Cs) ∧
      (Cs.subgroupOf Ns).index ≤ 2 ∧
      (∀ g, g ∈ Ns ↔
        ((∀ v : Fin 2 → ZMod p, v 1 = 0 → (g v) 1 = 0) ∧
          (∀ v : Fin 2 → ZMod p, v 0 = 0 → (g v) 0 = 0)) ∨
        ((∀ v : Fin 2 → ZMod p, v 1 = 0 → (g v) 0 = 0) ∧
          (∀ v : Fin 2 → ZMod p, v 0 = 0 → (g v) 1 = 0)))) := by
  intro p hp
  let : Fact p.Prime := ⟨hp⟩
  have e : D (1 : G p) := by
    refine ⟨1,1,one_ne_zero,one_ne_zero,?_⟩
    intro v
    change v = ![1 * v 0, 1 * v 1]
    funext i
    fin_cases i <;> simp
  let C : Subgroup (G p) := {
    carrier := {g | D g}
    one_mem' := e
    mul_mem' := fun hu hv => dd hu hv
    inv_mem' := fun h => invD h }
  let N : Subgroup (G p) := {
    carrier := {g | D g ∨ S g}
    one_mem' := Or.inl e
    mul_mem' := by
      intro x y hx hy
      rcases hx with hx|hx <;> rcases hy with hy|hy
      · exact Or.inl (dd hx hy)
      · exact Or.inr (ds hx hy)
      · exact Or.inr (sd hx hy)
      · exact Or.inl (ss hx hy)
    inv_mem' := by
      intro x hx
      exact Or.imp (fun h => invD h) (fun h => invS h) hx }
  refine ⟨C,N,fun _ => Iff.rfl,fun _ => Iff.rfl,fun _ h => Or.inl h,?_,?_,fun g => axes g⟩
  · intro n hn c hc
    rcases hn with hn|hn
    · exact dd (dd hn hc) (invD hn)
    · exact ss (sd hn hc) (invS hn)
  · apply smallIndex
    intro x hx y hy hcx hcy
    change D x ∨ S x at hx
    change D y ∨ S y at hy
    exact ss (invS (hx.resolve_left hcx)) (hy.resolve_left hcy)

