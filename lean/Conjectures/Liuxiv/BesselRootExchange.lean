import Mathlib

namespace BEMul

theorem mul : ∀ (k : Type) [Field k] [Fintype k] [DecidableEq k] (l : ℕ), (2 : k) ≠ 0 →
    let E := Fin (l + 1)
    let M := Fin (2 * l + 6)
    let I := E ⊕ (M ⊕ E)
    let G := Matrix.GeneralLinearGroup I k
    ∀ [Fintype G] [DecidableEq G] [∀ U : Subgroup G, DecidablePred (fun g => g ∈ U)] (S : Matrix M M k) (v : M → k)
      (ψ : k → ℂˣ) (N H : Subgroup G),
      S.transpose = S → S.det ≠ 0 →
      let lin := fun x : M → k => dotProduct v (S.mulVec x)
      lin v ≠ 0 → (∀ a b, ψ (a+b) = ψ a * ψ b) → (∃ a, ψ a ≠ 1) →
      let J : Matrix I I k :=
        Matrix.fromBlocks 0 (Matrix.fromCols 0 1) (Matrix.fromRows 0 1)
          (Matrix.fromBlocks S 0 0 0)
      (∀ g : G, g ∈ N ↔ g.val.transpose * J * g.val = J ∧
        ∃ (a d : Matrix E E k) (x : Matrix E M k) (y : Matrix E E k)
          (z : Matrix M E k),
          (∀ i, a i i = 1 ∧ d i i = 1) ∧
          (∀ i j, i < j → a j i = 0 ∧ d i j = 0) ∧
          g.val = Matrix.fromBlocks a (Matrix.fromCols x y) 0 (Matrix.fromBlocks 1 z 0 d)) →
      (∀ g : G, g ∈ H ↔ ∃ h : Matrix M M k, h.transpose * S * h = S ∧ h.det = 1 ∧
        h.mulVec v = v ∧ g.val = Matrix.fromBlocks 1 0 0 (Matrix.fromBlocks h 0 0 1)) →
      let χ := fun g : G => ψ ((∑ i : Fin l, g.val (.inl i.castSucc) (.inl i.succ)) +
        lin (fun j => g.val (.inr (.inl j)) (.inr (.inr (Fin.last l)))))
      let proj := fun (U : Subgroup G) (c : G → ℂˣ) (f : G → ℂ) (g : G) =>
        (Nat.card U : ℂ)⁻¹ * ∑ u ∈ (Finset.univ.filter (fun u => u ∈ U)),
          ((c u)⁻¹).val * f (u * g)
      let _D := fun (f : G → ℂ) (h : H) => proj N χ f h.val
      (∀ x ∈ N, ∀ y ∈ N, χ (x * y) = χ x * χ y) := by
  intro k _ _ _ l _ E M I G _ _ _ S v ψ N H _ _ lin _ hψ _ J hN _ χ proj D x hx y hy
  obtain ⟨_, a, d, x₁, y₁, z₁, h₁, hu₁, e₁⟩ := (hN x).mp hx
  obtain ⟨_, b, f, x₂, y₂, z₂, h₂, hu₂, e₂⟩ := (hN y).mp hy
  have ha (i : Fin l) : (a * b) i.castSucc i.succ =
      a i.castSucc i.succ + b i.castSucc i.succ := by
    rw [Matrix.mul_apply]
    have he : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i.castSucc)]
    rw [Finset.sum_eq_single i.succ]
    · rw [(h₁ i.castSucc).1, (h₂ i.succ).1, one_mul, mul_one, add_comm]
    · intro j hj hne
      have hn := (Finset.mem_erase.mp hj).1
      rcases lt_or_gt_of_ne hn with hj' | hj'
      · rw [(hu₁ _ _ hj').1, zero_mul]
      · have hh : i.succ < j := lt_of_le_of_ne (show i.succ ≤ j from hj') hne.symm
        rw [(hu₂ _ _ hh).1, mul_zero]
    · exact fun h => (h (Finset.mem_erase.mpr ⟨he.symm, Finset.mem_univ _⟩)).elim
  have hz : (fun j => (z₂ + z₁ * f) j (Fin.last l)) =
      (fun j => z₁ j (Fin.last l)) + (fun j => z₂ j (Fin.last l)) := by
    funext j
    rw [Pi.add_apply, Matrix.add_apply, Matrix.mul_apply,
      Finset.sum_eq_single (Fin.last l)]
    · rw [(h₂ _).2, mul_one, add_comm]
    · intro i _ hi
      rw [(hu₂ i _ (lt_of_le_of_ne (Fin.le_last i) hi)).2, mul_zero]
    · exact fun h => (h (Finset.mem_univ _)).elim
  have hxy : (x * y).val = x.val * y.val := rfl
  dsimp only [χ, lin]
  rw [hxy, e₁, e₂, Matrix.fromBlocks_multiply]
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero,
    Matrix.zero_mul, Matrix.one_mul, add_zero, zero_add, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₂, ha, hz, Finset.sum_add_distrib,
    Matrix.mulVec_add, dotProduct_add]
  rw [← hψ]
  congr 1
  abel

end BEMul

namespace BEConj
open Matrix

section
variable {k : Type} [Field k] {E M I : Type}
  [Fintype E] [Fintype M] [DecidableEq E] [DecidableEq M]
  [Fintype I]

lemma orth_mul {A B J : Matrix I I k}
    (ha : Aᵀ * J * A = J) (hb : Bᵀ * J * B = J) :
    (A * B)ᵀ * J * (A * B) = J := by
  rw [transpose_mul, Matrix.mul_assoc Bᵀ Aᵀ J, ← Matrix.mul_assoc _ A B,
    Matrix.mul_assoc Bᵀ (Aᵀ * J) A, ha, hb]

omit [DecidableEq M] in
lemma orth_block {S h : Matrix M M k} (hh : hᵀ * S * h = S) :
    let J : Matrix (E ⊕ (M ⊕ E)) (E ⊕ (M ⊕ E)) k :=
      fromBlocks 0 (fromCols 0 1) (fromRows 0 1) (fromBlocks S 0 0 0)
    let g : Matrix (E ⊕ (M ⊕ E)) (E ⊕ (M ⊕ E)) k :=
      fromBlocks 1 0 0 (fromBlocks h 0 0 1)
    gᵀ * J * g = J := by
  intro J g
  simp only [J, g, fromBlocks_transpose, transpose_one, transpose_zero,
    fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero, zero_add, fromCols_mul_fromBlocks, fromBlocks_mul_fromRows, hh]

lemma inv_block {h g : Matrix M M k}
    (hi : (fromBlocks 1 0 0 (fromBlocks h 0 0 1) :
       Matrix (E ⊕ (M ⊕ E)) (E ⊕ (M ⊕ E)) k) *
      fromBlocks 1 0 0 (fromBlocks g 0 0 1) = 1) :
    h * g = 1 := by
  have ho : (1 : Matrix (E ⊕ (M ⊕ E)) (E ⊕ (M ⊕ E)) k) =
       fromBlocks 1 0 0 (fromBlocks 1 0 0 1) := by rw [fromBlocks_one, fromBlocks_one]
  rw [ho] at hi
  have h' := congrArg (fun m : Matrix (E ⊕ (M ⊕ E)) (E ⊕ (M ⊕ E)) k =>
    m.toBlocks₂₂.toBlocks₁₁) hi
  simpa only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
    Matrix.one_mul, zero_add, add_zero, toBlocks_fromBlocks₂₂, toBlocks_fromBlocks₁₁] using h'

lemma conjugate_block (h g : Matrix M M k) (hi : h * g = 1)
    (a d : Matrix E E k) (x : Matrix E M k) (y : Matrix E E k) (z : Matrix M E k) :
    fromBlocks 1 0 0 (fromBlocks h 0 0 1) *
      fromBlocks a (fromCols x y) 0 (fromBlocks 1 z 0 d) *
      fromBlocks 1 0 0 (fromBlocks g 0 0 1) =
    fromBlocks a (fromCols (x * g) y) 0 (fromBlocks 1 (h * z) 0 d) := by
  simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
    Matrix.one_mul, add_zero, zero_add, fromCols_mul_fromBlocks, hi]

omit [DecidableEq M] in
lemma lin_fixed (h S : Matrix M M k) (v w : M → k)
    (hS : hᵀ * S * h = S) (hv : h.mulVec v = v) :
    dotProduct v (S.mulVec (h.mulVec w)) = dotProduct v (S.mulVec w) := by
  calc
    _ = dotProduct (h.mulVec v) (S.mulVec (h.mulVec w)) := by rw [hv]
    _ = dotProduct v ((hᵀ * S * h).mulVec w) := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec v hᵀ, vecMul_transpose]
    _ = _ := by rw [hS]

end

theorem conj : ∀ (k : Type) [Field k] [Fintype k] [DecidableEq k] (l : ℕ), (2 : k) ≠ 0 →
    let E := Fin (l + 1)
    let M := Fin (2 * l + 6)
    let I := E ⊕ (M ⊕ E)
    let G := Matrix.GeneralLinearGroup I k
    ∀ [Fintype G] [DecidableEq G] [∀ U : Subgroup G, DecidablePred (fun g => g ∈ U)] (S : Matrix M M k) (v : M → k)
      (ψ : k → ℂˣ) (N H : Subgroup G),
      S.transpose = S → S.det ≠ 0 →
      let lin := fun x : M → k => dotProduct v (S.mulVec x)
      lin v ≠ 0 → (∀ a b, ψ (a+b) = ψ a * ψ b) → (∃ a, ψ a ≠ 1) →
      let J : Matrix I I k :=
        Matrix.fromBlocks 0 (Matrix.fromCols 0 1) (Matrix.fromRows 0 1)
          (Matrix.fromBlocks S 0 0 0)
      (∀ g : G, g ∈ N ↔ g.val.transpose * J * g.val = J ∧
        ∃ (a d : Matrix E E k) (x : Matrix E M k) (y : Matrix E E k)
          (z : Matrix M E k),
          (∀ i, a i i = 1 ∧ d i i = 1) ∧
          (∀ i j, i < j → a j i = 0 ∧ d i j = 0) ∧
          g.val = Matrix.fromBlocks a (Matrix.fromCols x y) 0 (Matrix.fromBlocks 1 z 0 d)) →
      (∀ g : G, g ∈ H ↔ ∃ h : Matrix M M k, h.transpose * S * h = S ∧ h.det = 1 ∧
        h.mulVec v = v ∧ g.val = Matrix.fromBlocks 1 0 0 (Matrix.fromBlocks h 0 0 1)) →
      let χ := fun g : G => ψ ((∑ i : Fin l, g.val (.inl i.castSucc) (.inl i.succ)) +
        lin (fun j => g.val (.inr (.inl j)) (.inr (.inr (Fin.last l)))))
      let proj := fun (U : Subgroup G) (c : G → ℂˣ) (f : G → ℂ) (g : G) =>
        (Nat.card U : ℂ)⁻¹ * ∑ u ∈ (Finset.univ.filter (fun u => u ∈ U)),
          ((c u)⁻¹).val * f (u * g)
      let _D := fun (f : G → ℂ) (h : H) => proj N χ f h.val
      (∀ h ∈ H, ∀ x ∈ N, h * x * h⁻¹ ∈ N ∧ χ (h * x * h⁻¹) = χ x) := by
  intro k _ _ _ l _ E M I G _ _ _ S v ψ N H _ _ lin _ _ _ J hN hH χ proj D h hh x hx
  obtain ⟨u, hu, _, hv, he⟩ := (hH h).mp hh
  obtain ⟨w, hw, _, _, hi⟩ := (hH h⁻¹).mp (H.inv_mem hh)
  obtain ⟨ho, a, d, b, y, z, hd, ht, hx'⟩ := (hN x).mp hx
  have ht' : u * w = 1 := by
    have hm : h.val * (h⁻¹).val = 1 := h.val_inv
    rw [he, hi] at hm
    exact inv_block hm
  have eq : (h * x * h⁻¹).val =
      fromBlocks a (fromCols (b * w) y) 0 (fromBlocks 1 (u * z) 0 d) := by
    change h.val * x.val * (h⁻¹).val = _
    rw [he, hi, hx']
    exact conjugate_block u w ht' a d b y z
  constructor
  · apply (hN _).mpr
    refine ⟨?_, a, d, b * w, y, u * z, hd, ht, eq⟩
    change (h.val * x.val * (h⁻¹).val)ᵀ * J * (h.val * x.val * (h⁻¹).val) = J
    rw [he, hi]
    exact orth_mul (orth_mul (orth_block (E := E) hu) ho) (orth_block (E := E) hw)
  · dsimp only [χ, lin]
    rw [eq, hx']
    simp only [fromBlocks_apply₁₁, fromBlocks_apply₂₂, fromBlocks_apply₁₂]
    rw [show (fun j => (u * z) j (Fin.last l)) =
      u.mulVec (fun j => z j (Fin.last l)) from rfl, lin_fixed u S v _ hu hv]

end BEConj

open Filter Finset
namespace BE
noncomputable section
variable {G : Type} [Group G] [Fintype G]
  [∀ U : Subgroup G, DecidablePred (fun g => g ∈ U)]
def P (N : Subgroup G) (χ : G → ℂˣ) (f : G → ℂ) (g : G) :=
  (Nat.card N : ℂ)⁻¹ * ∑ u ∈ (Finset.univ.filter (fun u => u ∈ N)),
    ((χ u)⁻¹).val * f (u * g)

lemma equivP (N : Subgroup G) (χ : G → ℂˣ)
    (hm : ∀ x ∈ N, ∀ y ∈ N, χ (x * y) = χ x * χ y)
    (f : G → ℂ) (x : G) (hx : x ∈ N) (g : G) :
    P N χ f (x * g) = (χ x).val * P N χ f g := by
  unfold P
  rw [mul_left_comm (χ x).val, Finset.mul_sum _ _ (χ x).val]
  congr 1
  refine sum_bij (fun u _ => u*x) ?_ ?_ ?_ ?_
  · intro u hu
    exact mem_filter.mpr ⟨mem_univ _, N.mul_mem (mem_filter.mp hu).2 hx⟩
  · intro a _ b _ e
    exact mul_right_cancel e
  · intro b hb
    exact ⟨b*x⁻¹, mem_filter.mpr ⟨mem_univ _,N.mul_mem (mem_filter.mp hb).2 (N.inv_mem hx)⟩,by simp⟩
  · intro u hu
    rw [hm u (mem_filter.mp hu).2 x hx, ← mul_assoc (χ x).val, mul_inv_rev,
        Units.val_mul, ← mul_assoc (χ x).val, Units.mul_inv, one_mul, mul_assoc u]

lemma limitP (N : Subgroup G) (χ : G → ℂˣ)
    (L a : ℂ → ℂ) (b : ℂ) (f : ℂ → G → ℂ) (R : G → ℂ)
    (hb : Tendsto (fun z => z * L z) (nhdsWithin (0:ℂ) {0}ᶜ) (nhds b))
    (ha : ContinuousAt a 0)
    (hf : ∀ g, Tendsto (fun z => z * f z g) (nhdsWithin (0:ℂ) {0}ᶜ) (nhds (R g)))
    (he : ∀ᶠ z in nhdsWithin (0:ℂ) {0}ᶜ, P N χ (f z) 1 = L z * a z) :
    P N χ R 1 = b * a 0 := by
  have h : Tendsto (fun z => z * P N χ (f z) 1) (nhdsWithin (0:ℂ) {0}ᶜ) (nhds (P N χ R 1)) := by
    unfold P
    simp_rw [show ∀ z : ℂ, ∀ a : ℂ, z * ((Nat.card N : ℂ)⁻¹ * a) = (Nat.card N : ℂ)⁻¹ * (z * a) from fun z a => mul_left_comm z _ a]
    apply Tendsto.const_mul
    conv => arg 1; intro z; rw [Finset.mul_sum]
    apply tendsto_finsetSum
    intro g _
    have aux := (hf (g*1)).const_mul ((χ g)⁻¹).val
    refine aux.congr' (Filter.Eventually.of_forall fun z => ?_)
    exact mul_left_comm _ _ _
  refine tendsto_nhds_unique h ((hb.mul (ha.tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_)
  filter_upwards [he] with z hz
  simp [hz, mul_assoc]

end
end BE

open Finset Filter
namespace BE
variable {G : Type} [Group G] [Fintype G]
  [∀ U : Subgroup G, DecidablePred (fun g => g ∈ U)]
lemma product (N W U : Subgroup G) (χ c : G → ℂˣ) (F : G → ℂ)
    (hm : ∀ x ∈ U, ∀ y ∈ U, c (x*y) = c x * c y)
    (hi : N ⊓ W = ⊥)
    (hu : ∀ g, g ∈ U ↔ ∃ x ∈ N, ∃ w ∈ W, g = x * w)
    (hc : ∀ x ∈ N, c x = χ x)
    (h : (∑ u ∈ univ.filter (fun u => u ∈ U), ((c u)⁻¹).val * F u) ≠ 0) :
    P W c (P N χ F) 1 ≠ 0 := by
  let T := fun R : Subgroup G => univ.filter (fun u => u ∈ R)
  have mem {R : Subgroup G} {x : G} : x ∈ T R ↔ x ∈ R := by simp [T]
  have eq : (∑ w ∈ T W, ∑ x ∈ T N, ((c w)⁻¹).val * (((χ x)⁻¹).val * F (x*w))) =
      ∑ u ∈ T U, ((c u)⁻¹).val * F u := by
    rw [← Finset.sum_product']
    refine sum_bij (fun z _ => z.2*z.1) ?_ ?_ ?_ ?_
    · rintro ⟨w,x⟩ hz
      obtain ⟨hw,hx⟩ := mem_product.mp hz
      exact mem.mpr ((hu _).mpr ⟨x, mem.mp hx, w, mem.mp hw, rfl⟩)
    · rintro ⟨w,x⟩ ha ⟨b,y⟩ hb he
      obtain ⟨hw,hx⟩ := mem_product.mp ha
      obtain ⟨hb,hy⟩ := mem_product.mp hb
      change x*w = y*b at he
      have hxy : y⁻¹*x = b*w⁻¹ := by
        rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← he]
        group
      have h1 : y⁻¹*x ∈ N ⊓ W :=
        ⟨N.mul_mem (N.inv_mem (mem.mp hy)) (mem.mp hx), hxy.symm ▸ W.mul_mem (mem.mp hb) (W.inv_mem (mem.mp hw))⟩
      rw [hi, Subgroup.mem_bot, inv_mul_eq_one] at h1
      subst y
      exact Prod.ext (mul_left_cancel he) rfl
    · intro u h
      obtain ⟨x,hx,w,hw,rfl⟩ := (hu u).mp (mem.mp h)
      exact ⟨(w,x), mem_product.mpr ⟨mem.mpr hw,mem.mpr hx⟩,rfl⟩
    · rintro ⟨w,x⟩ hz
      obtain ⟨hw,hx⟩ := mem_product.mp hz
      have xn : x ∈ U := (hu x).mpr ⟨x,mem.mp hx,1,W.one_mem,(mul_one x).symm⟩
      have wn : w ∈ U := (hu w).mpr ⟨1,N.one_mem,w,mem.mp hw,(one_mul w).symm⟩
      dsimp
      rw [hm x xn w wn,hc x (mem.mp hx),mul_inv_rev,Units.val_mul,mul_assoc]
  have nn (A : Subgroup G) : (Nat.card A : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  unfold P
  refine mul_ne_zero (nn W) ?_
  have hk := mul_ne_zero (nn N) (mt (fun he => eq.symm.trans he) h)
  rw [Finset.mul_sum] at hk
  convert hk using 1
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [mul_one, mul_left_comm ((c w)⁻¹).val, Finset.mul_sum _ _ ((c w)⁻¹).val]
end BE

namespace BEExchange
open Finset

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
  [∀ U : Subgroup G, DecidablePred (fun g => g ∈ U)]

noncomputable def S (U : Subgroup G) (c : G → ℂˣ) (f : G → ℂ) :=
  ∑ u ∈ (Finset.univ.filter (fun u => u ∈ U)), ((c u)⁻¹).val * f u

def el (U : Subgroup G) := Finset.univ.filter fun u => u ∈ U

lemma mel {U : Subgroup G} {x : G} : x ∈ el U ↔ x ∈ U := by
  simp [el]

lemma pos (U : Subgroup G) : ((el U).card : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨1, mel.mpr U.one_mem⟩).ne'

lemma leftSum (U : Subgroup G) (x : G) (hx : x ∈ U) (f : G → ℂ) :
    (∑ y ∈ el U, f (x * y)) = ∑ y ∈ el U, f y := by
  exact sum_bij' (fun y _ => x * y) (fun y _ => x⁻¹ * y)
    (fun _ hy => mel.mpr (U.mul_mem hx (mel.mp hy)))
    (fun _ hy => mel.mpr (U.mul_mem (U.inv_mem hx) (mel.mp hy)))
    (fun _ _ => inv_mul_cancel_left _ _) (fun _ _ => mul_inv_cancel_left _ _) (fun _ _ => rfl)

lemma rightSum (U : Subgroup G) (x : G) (hx : x ∈ U) (f : G → ℂ) :
    (∑ y ∈ el U, f (y * x)) = ∑ y ∈ el U, f y := by
  exact sum_bij' (fun y _ => y * x) (fun y _ => y * x⁻¹)
    (fun _ hy => mel.mpr (U.mul_mem (mel.mp hy) hx))
    (fun _ hy => mel.mpr (U.mul_mem (mel.mp hy) (U.inv_mem hx)))
    (fun _ _ => mul_inv_cancel_right _ _) (fun _ _ => inv_mul_cancel_right _ _) (fun _ _ => rfl)

lemma subvanish (C U : Subgroup G) (c : G → ℂˣ) (f : G → ℂ)
    (le : C ≤ U) (hc : ∀ x ∈ U, ∀ y ∈ U, c (x*y) = c x * c y)
    (h : ∀ g ∈ U, S C c (fun y => f (y*g)) = 0) : S U c f = 0 := by
  apply (mul_eq_zero.mp (show ((el C).card : ℂ) * S U c f = 0 from ?_)).resolve_left (pos C)
  calc
    _ = ∑ b ∈ el C, S U c f := by rw [sum_const, nsmul_eq_mul]
    _ = ∑ b ∈ el C, ∑ g ∈ el U, ((c g)⁻¹).val * (((c b)⁻¹).val * f (b*g)) := by
      refine sum_congr rfl ?_
      intro b hb
      have hb' := le (mel.mp hb)
      change (∑ g ∈ el U, ((c g)⁻¹).val * f g) = _
      rw [← leftSum U b hb' (fun g => ((c g)⁻¹).val * f g)]
      refine sum_congr rfl ?_
      intro g hg
      rw [hc b hb' g (mel.mp hg), mul_inv_rev, Units.val_mul, mul_assoc]
    _ = 0 := by
      rw [sum_comm]
      refine sum_eq_zero ?_
      intro g hg
      rw [← mul_sum]
      exact mul_eq_zero_of_right _ (h g (mel.mp hg))

structure Data (U V C X Y : Subgroup G) (c d : G → ℂˣ) : Prop where
  mu : ∀ x ∈ U, ∀ y ∈ U, c (x*y) = c x * c y
  mv : ∀ x ∈ V, ∀ y ∈ V, d (x*y) = d x * d y
  cu : C ≤ U
  cv : C ≤ V
  xu : X ≤ U
  yv : Y ≤ V
  dec : ∀ g ∈ V, ∃ y ∈ Y, ∃ b ∈ C, g = y*b
  norm : ∀ x ∈ X, ∀ b ∈ C, x * b * x⁻¹ ∈ C
  same : ∀ b ∈ C, c b = d b
  comm : ∀ x ∈ X, ∀ y ∈ Y, x * y * x⁻¹ * y⁻¹ ∈ C
  sep : ∀ y ∈ Y, y ≠ 1 → ∃ x ∈ X, c (x * y * x⁻¹ * y⁻¹) ≠ 1

namespace Data
variable {U V C X Y : Subgroup G} {c d : G → ℂˣ} (s : Data U V C X Y c d)
include s
lemma invC {x b : G} (hx : x ∈ X) (hb : b ∈ C) :
    d (x*b*x⁻¹) = d b := by
  have xu := s.xu hx
  have ix := U.inv_mem xu
  have h1 : c 1 = 1 := by
    have he := s.mu 1 U.one_mem 1 U.one_mem
    rw [one_mul] at he
    exact (mul_left_cancel (show c 1 * c 1 = c 1 * 1 by rw [← he, mul_one]))
  rw [← s.same _ (s.norm x hx b hb), ← s.same _ hb,
      s.mu _ (U.mul_mem xu (s.cu hb)) _ ix, s.mu _ xu _ (s.cu hb),
      mul_right_comm, ← s.mu _ xu _ ix, mul_inv_cancel, h1, one_mul]

lemma normV {x g : G} (hx : x ∈ X) (hg : g ∈ V) : x*g*x⁻¹ ∈ V := by
  obtain ⟨y,hy,b,hb,rfl⟩ := s.dec g hg
  have h := s.cv (s.comm x hx y hy)
  have k := V.mul_mem (V.mul_mem h (s.yv hy)) (s.cv (s.norm x hx b hb))
  convert k using 1
  group

lemma offC {g : G} (hg : g ∈ V) (hgc : g ∉ C) :
    (∑ x ∈ el X, ((d (x*g*x⁻¹))⁻¹).val) = 0 := by
  obtain ⟨y,hy,b,hb,rfl⟩ := s.dec g hg
  obtain ⟨z,hz,hz'⟩ := s.sep y hy (by intro r; rw [r, one_mul] at hgc; exact hgc hb)
  let t := z*y*z⁻¹*y⁻¹
  have ht : t ∈ C := s.comm z hz y hy
  have nt : ((d t)⁻¹).val ≠ 1 := by
    intro h
    have h1 : (d t)⁻¹ = 1 := Units.ext h
    exact hz' ((s.same t ht).trans (inv_eq_one.mp h1))
  let F (x : G) := ((d (x*(y*b)*x⁻¹))⁻¹).val
  have splitY (x : G) (hx : x ∈ X) :
      d (x*(y*b)*x⁻¹) = d (x*y*x⁻¹) * d b := by
    rw [show x*(y*b)*x⁻¹ = (x*y*x⁻¹)*(x*b*x⁻¹) by group,
      s.mv _ (s.normV hx (s.yv hy)) _ (s.cv (s.norm x hx b hb)), s.invC hx hb]
  have mult (x : G) (hx : x ∈ X) : F (x*z) = ((d t)⁻¹).val * F x := by
    have he : d (x*z*(y*b)*(x*z)⁻¹) = d t * d (x*(y*b)*x⁻¹) := by
      rw [splitY (x*z) (X.mul_mem hx hz), splitY x hx,
        show x*z*y*(x*z)⁻¹ = (x*t*x⁻¹)*(x*y*x⁻¹) by unfold t; group,
        s.mv _ (s.cv (s.norm x hx t ht)) _ (s.normV hx (s.yv hy)), s.invC hx ht, mul_assoc]
    dsimp only [F]
    rw [he, mul_inv_rev, Units.val_mul, mul_comm]
  have eq : ((d t)⁻¹).val * (∑ x ∈ el X, F x) = ∑ x ∈ el X, F x := by
    rw [mul_sum]
    exact (sum_congr rfl (fun x hx => (mult x (mel.mp hx)).symm)).trans (rightSum X z hz F)
  exact (mul_eq_zero.mp (show (((d t)⁻¹).val - 1) * (∑ x ∈ el X, F x) = 0 by
    rw [sub_mul, eq, one_mul, sub_self])).resolve_left (sub_ne_zero.mpr nt)

lemma average (f : G → ℂ) :
    (∑ x ∈ el X, S V d (fun z => f (x⁻¹*z*x))) = ((el X).card : ℂ) * S C c f := by
  calc
    _ = ∑ x ∈ el X, ∑ g ∈ el V, ((d (x*g*x⁻¹))⁻¹).val * f g := by
      refine sum_congr rfl ?_
      intro x hx
      symm
      refine sum_bij' (fun g _ => x*g*x⁻¹) (fun g _ => x⁻¹*g*x) ?_ ?_ ?_ ?_ ?_
      · exact fun g hg => mel.mpr (s.normV (mel.mp hx) (mel.mp hg))
      · intro g hg
        have hh := s.normV (X.inv_mem (mel.mp hx)) (mel.mp hg)
        rw [inv_inv] at hh
        exact mel.mpr hh
      · intro g hg
        group
      · intro g hg
        group
      · intro g hg
        dsimp
        rw [show x⁻¹*(x*g*x⁻¹)*x = g by group]
    _ = ∑ g ∈ el V, (∑ x ∈ el X, ((d (x*g*x⁻¹))⁻¹).val) * f g := by
      rw [sum_comm]
      simp_rw [sum_mul]
    _ = ∑ g ∈ el C, (∑ x ∈ el X, ((d (x*g*x⁻¹))⁻¹).val) * f g := by
      symm
      refine sum_subset (fun g hg => mel.mpr (s.cv (mel.mp hg))) ?_
      intro g hg hn
      rw [s.offC (mel.mp hg) (fun hh => hn (mel.mpr hh)), zero_mul]
    _ = _ := by
      change _ = _ * ∑ g ∈ el C, ((c g)⁻¹).val * f g
      rw [mul_sum]
      refine sum_congr rfl ?_
      intro g hg
      have eq : ∀ x ∈ el X, ((d (x*g*x⁻¹))⁻¹).val = ((c g)⁻¹).val := by
        intro x hx
        rw [s.invC (mel.mp hx) (mel.mp hg), s.same g (mel.mp hg)]
      rw [sum_congr rfl eq, sum_const, nsmul_eq_mul, mul_assoc]

lemma step (f : G → ℂ) (h : S U c f ≠ 0) :
    ∃ g ∈ U, ∃ a ∈ U, S V d (fun y => f (g*y*a)) ≠ 0 := by
  by_contra! hn
  apply h
  apply subvanish C U c f s.cu s.mu
  intro a ha
  apply (mul_eq_zero.mp (show ((el X).card : ℂ) * S C c (fun y => f (y*a)) = 0 from ?_)).resolve_left (pos X)
  rw [← s.average (fun y => f (y*a))]
  refine sum_eq_zero ?_
  intro x hx
  have hu := s.xu (mel.mp hx)
  simp only [mul_assoc]
  simpa only [mul_assoc] using hn x⁻¹ (U.inv_mem hu) (x*a) (U.mul_mem hu ha)

end Data

theorem exchange (r : ℕ) (U : ℕ → Subgroup G) (c : ℕ → G → ℂˣ) (R : G → ℂ) :
    (∀ i ≤ r, ∀ x ∈ U i, ∀ y ∈ U i, c i (x*y) = c i x * c i y) →
    (∀ i < r, ∃ C X Y : Subgroup G,
      (∀ g, g ∈ U i ↔ ∃ x ∈ X, ∃ b ∈ C, g = x * b) ∧
      (∀ g, g ∈ U (i+1) ↔ ∃ y ∈ Y, ∃ b ∈ C, g = y * b) ∧
      C ⊓ X = ⊥ ∧ C ⊓ Y = ⊥ ∧
      (∀ x ∈ X, ∀ b ∈ C, x * b * x⁻¹ ∈ C) ∧
      (∀ b ∈ C, c i b = c (i+1) b) ∧
      (∀ x ∈ X, ∀ y ∈ Y, x * y * x⁻¹ * y⁻¹ ∈ C) ∧
      (∀ y ∈ Y, y ≠ 1 → ∃ x ∈ X, c i (x * y * x⁻¹ * y⁻¹) ≠ 1)) →
    S (U 0) (c 0) R ≠ 0 →
    let A := ⨆ i : Fin r, U i.val
    ∃ g ∈ A, ∃ h ∈ A, S (U r) (c r) (fun y => R (g * y * h)) ≠ 0 := by
  intro hmul hstep h0 A
  have aux (i : ℕ) (hi : i ≤ r) :
      ∃ g ∈ A, ∃ h ∈ A, S (U i) (c i) (fun y => R (g * y * h)) ≠ 0 := by
    induction i with
    | zero =>
      refine ⟨1,A.one_mem,1,A.one_mem,?_⟩
      simpa only [one_mul,mul_one] using h0
    | succ i ih =>
      obtain ⟨g,hg,h,hh,hn⟩ := ih (Nat.le_of_succ_le hi)
      obtain ⟨C,X,Y,ex,ey,_,_,hnorm,hsame,hcomm,hsep⟩ := hstep i hi
      have s : Data (U i) (U (i+1)) C X Y (c i) (c (i+1)) :=
        { mu := hmul i (Nat.le_of_succ_le hi)
          mv := hmul (i+1) hi
          cu := fun b hb => (ex b).mpr ⟨1,X.one_mem,b,hb,(one_mul b).symm⟩
          cv := fun b hb => (ey b).mpr ⟨1,Y.one_mem,b,hb,(one_mul b).symm⟩
          xu := fun x hx => (ex x).mpr ⟨x,hx,1,C.one_mem,(mul_one x).symm⟩
          yv := fun y hy => (ey y).mpr ⟨y,hy,1,C.one_mem,(mul_one y).symm⟩
          dec := fun g => (ey g).mp
          norm := hnorm
          same := hsame
          comm := hcomm
          sep := hsep }
      obtain ⟨x,hx,z,hz,hs⟩ := s.step (fun y => R (g*y*h)) hn
      have hu : U i ≤ A := le_iSup (fun i : Fin r => U i.val) ⟨i,hi⟩
      refine ⟨g*x,A.mul_mem hg (hu hx),z*h,A.mul_mem (hu hz) hh,?_⟩
      simpa only [mul_assoc] using hs
  exact aux r le_rfl

end BEExchange

theorem Conjectures.Liuxiv.BesselRootExchange : (∀ (k : Type) [Field k] [Fintype k] [DecidableEq k] (l : ℕ), (2 : k) ≠ 0 →
    let E := Fin (l + 1)
    let M := Fin (2 * l + 6)
    let I := E ⊕ (M ⊕ E)
    let G := Matrix.GeneralLinearGroup I k
    ∀ [Fintype G] [DecidableEq G] [∀ U : Subgroup G, DecidablePred (fun g => g ∈ U)] (S : Matrix M M k) (v : M → k)
      (ψ : k → ℂˣ) (N H : Subgroup G),
      S.transpose = S → S.det ≠ 0 →
      let lin := fun x : M → k => dotProduct v (S.mulVec x)
      lin v ≠ 0 → (∀ a b, ψ (a+b) = ψ a * ψ b) → (∃ a, ψ a ≠ 1) →
      let J : Matrix I I k :=
        Matrix.fromBlocks 0 (Matrix.fromCols 0 1) (Matrix.fromRows 0 1)
          (Matrix.fromBlocks S 0 0 0)
      (∀ g : G, g ∈ N ↔ g.val.transpose * J * g.val = J ∧
        ∃ (a d : Matrix E E k) (x : Matrix E M k) (y : Matrix E E k)
          (z : Matrix M E k),
          (∀ i, a i i = 1 ∧ d i i = 1) ∧
          (∀ i j, i < j → a j i = 0 ∧ d i j = 0) ∧
          g.val = Matrix.fromBlocks a (Matrix.fromCols x y) 0 (Matrix.fromBlocks 1 z 0 d)) →
      (∀ g : G, g ∈ H ↔ ∃ h : Matrix M M k, h.transpose * S * h = S ∧ h.det = 1 ∧
        h.mulVec v = v ∧ g.val = Matrix.fromBlocks 1 0 0 (Matrix.fromBlocks h 0 0 1)) →
      let χ := fun g : G => ψ ((∑ i : Fin l, g.val (.inl i.castSucc) (.inl i.succ)) +
        lin (fun j => g.val (.inr (.inl j)) (.inr (.inr (Fin.last l)))))
      let proj := fun (U : Subgroup G) (c : G → ℂˣ) (f : G → ℂ) (g : G) =>
        (Nat.card U : ℂ)⁻¹ * ∑ u ∈ (Finset.univ.filter (fun u => u ∈ U)),
          ((c u)⁻¹).val * f (u * g)
      let D := fun (f : G → ℂ) (h : H) => proj N χ f h.val
      (∀ x ∈ N, ∀ y ∈ N, χ (x * y) = χ x * χ y) ∧
      (∀ h ∈ H, ∀ x ∈ N, h * x * h⁻¹ ∈ N ∧ χ (h * x * h⁻¹) = χ x) ∧
      (∀ f : G → ℂ, ∀ h a : H, D (fun g => f (g * a.val)) h = D f (h * a)) ∧
      (∀ f : G → ℂ, ∀ x ∈ N, ∀ g, proj N χ f (x * g) = (χ x).val * proj N χ f g) ∧
      ∀ (r : ℕ) (U : ℕ → Subgroup G) (c : ℕ → G → ℂˣ) (W : Subgroup G),
        (∀ i ≤ r, ∀ x ∈ U i, ∀ y ∈ U i, c i (x*y) = c i x * c i y) →
        (∀ i < r, ∃ C X Y : Subgroup G,
          (∀ g, g ∈ U i ↔ ∃ x ∈ X, ∃ b ∈ C, g = x * b) ∧
          (∀ g, g ∈ U (i+1) ↔ ∃ y ∈ Y, ∃ b ∈ C, g = y * b) ∧
          C ⊓ X = ⊥ ∧ C ⊓ Y = ⊥ ∧
          (∀ x ∈ X, ∀ b ∈ C, x * b * x⁻¹ ∈ C) ∧
          (∀ b ∈ C, c i b = c (i+1) b) ∧
          (∀ x ∈ X, ∀ y ∈ Y, x * y * x⁻¹ * y⁻¹ ∈ C) ∧
          (∀ y ∈ Y, y ≠ 1 → ∃ x ∈ X, c i (x * y * x⁻¹ * y⁻¹) ≠ 1)) →
        W ≤ H → N ⊓ W = ⊥ →
        (∀ g, g ∈ U r ↔ ∃ x ∈ N, ∃ w ∈ W, g = x * w) →
        (∀ x ∈ N, c r x = χ x) →
        ∀ (L a : ℂ → ℂ) (b : ℂ) (f : ℂ → G → ℂ) (R : G → ℂ),
          let punct := nhdsWithin (0 : ℂ) {0}ᶜ
          b ≠ 0 → Filter.Tendsto (fun z => z * L z) punct (nhds b) →
          ContinuousAt a 0 → a 0 ≠ 0 →
          (∀ g, Filter.Tendsto (fun z => z * f z g) punct (nhds (R g))) →
          (∀ᶠ z in punct, proj (U 0) (c 0) (f z) 1 = L z * a z) →
          proj (U 0) (c 0) R 1 = b * a 0 ∧
            (let A := ⨆ i : Fin r, U i.val
             ∃ g ∈ A, ∃ h ∈ A,
               let F := fun y => R (g * y * h)
               D F ≠ 0 ∧ proj W (c r) (proj N χ F) 1 ≠ 0)) := by
  intro k _ _ _ l h2 E M I G _ _ _ S v ψ N H hS hdet lin hlin hψ hψn J hN hH χ proj D
  have hm := BEMul.mul k l h2 S v ψ N H hS hdet hlin hψ hψn hN hH
  refine ⟨hm, BEConj.conj k l h2 S v ψ N H hS hdet hlin hψ hψn hN hH, ?_,
    BE.equivP N χ hm, ?_⟩
  · intro f h a
    simp only [D, proj, Subgroup.coe_mul, mul_assoc]
  · intro r U c W hmul hstep hWH hi hu hc L a b f R punct hb ht ha han hf he
    have e := BE.limitP (U 0) (c 0) L a b f R ht ha hf he
    refine ⟨e,?_⟩
    have h0 : BEExchange.S (U 0) (c 0) R ≠ 0 := by
      intro hz
      apply mul_ne_zero hb han
      rw [← e]
      unfold BE.P
      unfold BEExchange.S at hz
      simp only [mul_one,hz,mul_zero]
    obtain ⟨g,hg,t,ht,hn⟩ := BEExchange.exchange r U c R hmul hstep h0
    refine ⟨g,hg,t,ht,?_⟩
    intro F
    have nz : BE.P W (c r) (BE.P N χ F) 1 ≠ 0 :=
      BE.product N W (U r) χ (c r) F (hmul r le_rfl) hi hu hc hn
    refine ⟨?_,nz⟩
    intro hD
    apply nz
    unfold BE.P
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun w hw => ?_)
    have hw' : w ∈ W := (Finset.mem_filter.mp hw).2
    have h1 := congrFun hD (⟨w,hWH hw'⟩ : H)
    change BE.P N χ F w = 0 at h1
    rw [mul_one]
    exact mul_eq_zero_of_right _ h1

