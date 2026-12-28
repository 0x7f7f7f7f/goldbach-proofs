import Conjectures.EdgePublic.HcDeepProPLayersAndBothBigCellOrders.Algebra
import Conjectures.EdgePublic.HcDeepProPLayersAndBothBigCellOrders.Factor

noncomputable section
open Finset MeasureTheory Set Filter Topology
open scoped Classical
namespace Deep

theorem layer : ∀ (F G : Type) [Field F] [TopologicalSpace F] [IsTopologicalRing F]
      [T2Space F] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [MeasurableSpace G] [BorelSpace G]
      (v : AddValuation F (WithTop ℝ)) (n d p _e : ℕ) [Fact p.Prime]
      (ρ : G →* (Matrix (Fin n) (Fin n) F)ˣ)
      (b : Fin n → ℚ) (mu : Fin n → (Fin d → ℝ) →ₗ[ℝ] ℝ)
      (N I : Subgroup G) [MulAction N (Fin d → ℝ)]
      (C : Set (Fin d → ℝ)) (ord : (Fin d → ℚ) → Fin n → Fin n)
      (Up Levi Down : (Fin n → Fin n) → Subgroup G),
    let X := Fin d → ℝ
    let Mat := Matrix (Fin n) (Fin n) F
    let r := fun g : G => (↑(ρ g):Mat)
    let w := fun (x : X) (M : Mat) => Finset.univ.inf
      (fun ij : Fin n × Fin n => v (M ij.1 ij.2)+
        (((b ij.1:ℝ)+mu ij.1 x-((b ij.2:ℝ)+mu ij.2 x):ℝ):WithTop ℝ))
    let small := fun (m : ℕ) (x : X) => {g : G | (m:WithTop ℝ)<w x (r g-1)}
    (∀ a : N, ∀ x g, w (a • x) (r a.val*(r g-1)*r a.val⁻¹)=w x (r g-1)) →
    (∀ a ∈ I, ∀ x ∈ C, ∀ g, w x (r a*(r g-1)*r a⁻¹)=w x (r g-1)) →
    (∀ o g, (g ∈ Up o ↔ (∀ i j, o i≤o j → r g i j=if i=j then 1 else 0)) ∧
      (g ∈ Levi o ↔ (∀ i j, o i≠o j → r g i j=0)) ∧
      (g ∈ Down o ↔ (∀ i j, o j≤o i → r g i j=if i=j then 1 else 0))) →
    ∀ m : ℕ, 0 < m → ∃ J : X → Subgroup G, (∀ x, (J x:Set G)=small m x) ∧
      (∀ a : N, ∀ x g, g ∈ J x ↔ a.val*g*a.val⁻¹ ∈ J (a • x)) ∧
      (∀ a ∈ I, ∀ x ∈ C, ∀ g, g ∈ J x ↔ a*g*a⁻¹ ∈ J x) ∧
      (∀ x q, ∀ u ∈ Up (ord q), ∀ l ∈ Levi (ord q), ∀ z ∈ Down (ord q),
        u*l*z ∈ J x ↔ u ∈ J x ∧ l ∈ J x ∧ z ∈ J x) ∧
      (∀ x q, ∀ z ∈ Down (ord q), ∀ l ∈ Levi (ord q), ∀ u ∈ Up (ord q),
        z*l*u ∈ J x ↔ z ∈ J x ∧ l ∈ J x ∧ u ∈ J x) ∧
      (∀ x (A B : Mat), (m:WithTop ℝ)<w x A → (m:WithTop ℝ)<w x B →
        ((2*m:ℕ):WithTop ℝ)<w x (A*B)) ∧
      (∀ x (A : Matˣ), (m:WithTop ℝ)<w x ((A:Mat)-1) →
        (m:WithTop ℝ)<w x ((↑A⁻¹:Mat)-1) ∧
        ((2*m:ℕ):WithTop ℝ)<w x ((↑A⁻¹:Mat)-1+((A:Mat)-1))) := by
  intro F G _ _ _ _ _ _ _ _ _ _ v n d p e _ ρ b mu N I _ C ord Up Levi Down X Mat r w small
    hN hI htri m hm
  have mt : 0 < (m:ℝ) := by exact_mod_cast hm
  have alg := Deep.algebra F G v n d p e ρ b mu N I C ord Up Levi Down
  have hr (a b : G) : r (a*b) = r a*r b := by simp [r]
  have hone (x : X) : (m:WithTop ℝ) < w x (r 1 - 1) := by
    simp [w,r]
  have hmul (x) (a b : G) (ha : (m:WithTop ℝ)<w x (r a-1))
      (hb : (m:WithTop ℝ)<w x (r b-1)) : (m:WithTop ℝ)<w x (r (a*b)-1) := by
    have e : r (a*b)-1 = (r a-1)+(r b-1)+(r a-1)*(r b-1) := by rw [hr]; noncomm_ring
    rw [e]
    apply alg.1 x m _ _ (alg.1 x m _ _ ha hb)
    apply lt_trans _ (alg.2.1 x m m _ _ ha hb)
    exact WithTop.coe_lt_coe.mpr (lt_add_of_pos_right (m:ℝ) mt)
  have hi (x) (a : G) (ha : (m:WithTop ℝ)<w x (r a-1)) :
      (m:WithTop ℝ)<w x (r a⁻¹-1) := by
    unfold r
    rw [map_inv]
    exact (alg.2.2.1 x m mt (ρ a) ha).1
  let J : X → Subgroup G := fun x =>
    { carrier := small m x
      one_mem' := hone x
      mul_mem' := fun {a b} => hmul x a b
      inv_mem' := fun {a} => hi x a }
  have he (a g) : r (a*g*a⁻¹)-1 = r a*(r g-1)*r a⁻¹ := by
    rw [hr,hr,mul_sub,mul_one,sub_mul]
    simp [r]
  have hab (x) (a : G) (ha : a ∈ J x) (b : G)
      (h : (∀ i j, (r b-1) i j = 0 ∨ (r (b*a)-1) i j = 0) ∨
           (∀ i j, (r b-1) i j = 0 ∨ (r (a*b)-1) i j = 0)) : b ∈ J x := by
    refine alg.2.2.2 x m mt (r a-1) (r b-1) ha ?_
    have h1 : r b-1+(r a-1)+(r b-1)*(r a-1) = r (b*a)-1 := by rw [hr]; noncomm_ring
    have h2 : r b-1+(r a-1)+(r a-1)*(r b-1) = r (a*b)-1 := by rw [hr]; noncomm_ring
    rwa [h1,h2]
  refine ⟨J,fun _ => rfl,?_,?_,?_,?_,?_,?_⟩
  · intro a x g
    change (m:WithTop ℝ) < w x (r g-1) ↔ (m:WithTop ℝ) < w _ (r _-1)
    rw [he,hN a x g]
  · intro a ha x hx g
    change (m:WithTop ℝ) < w x (r g-1) ↔ (m:WithTop ℝ) < w _ (r _-1)
    rw [he,hI a ha x hx g]
  · intro x q
    exact Deep.factor ρ (J x) _ _ _ (ord q)
      (fun g => (htri _ g).1.mp) (fun g => (htri _ g).2.1.mp)
      (fun g => (htri _ g).2.2.mp) (hab x)
  · intro x q
    exact Deep.factor ρ (J x) _ _ _ (D := (Fin n)ᵒᵈ) (fun i => OrderDual.toDual (ord q i))
      (fun g => (htri _ g).2.2.mp) (fun g => (htri _ g).2.1.mp)
      (fun g => (htri _ g).1.mp) (hab x)
  · intro x A B hA hB
    simpa only [two_mul,Nat.cast_add, WithTop.coe_add,WithTop.coe_natCast] using
      alg.2.1 x m m A B hA hB
  · intro x A hA
    simpa only [two_mul,Nat.cast_add, WithTop.coe_add,WithTop.coe_natCast] using
      alg.2.2.1 x m mt A hA

end Deep
