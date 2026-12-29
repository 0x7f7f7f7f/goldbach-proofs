import Conjectures.LanglandsBridges.OrthogonalBoundedWidthWitness.Extremal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.Order.Minimal
import Conjectures.LanglandsBridges.OrthogonalBoundedWidthWitness.Dimension
import Conjectures.LanglandsBridges.OrthogonalBoundedWidthWitness
import Conjectures.LanglandsBridges.OrthogonalSpectralSurvival.Branching

/- 抽取不可约子表示。用杨算子的矩阵系数证明维数下界，再用第 (1) 条的矩形测试控制所有限制的最低次数。 -/

section
noncomputable section
namespace OS.Young
open Finset Equiv OW

variable {r : ℕ} {l : Fin r → ℕ}

def pair (g : Perm (Box l)) (x : Box l) : Fin r × ℕ := ((g x).1, x.2.val)

theorem pair_one_injective (l : Fin r → ℕ) : Function.Injective (pair (l := l) 1) := by
  rintro ⟨i,j⟩ ⟨i',j'⟩ h
  change (i,j.val) = (i',j'.val) at h
  obtain ⟨rfl, h⟩ := Prod.mk.inj h
  rw [Fin.ext h]

-- Changing the row of each cell preserves the sum of its signed distance to the row end.
theorem pair_bound (g : Perm (Box l)) (hg : Function.Injective (pair g)) (x : Box l) :
    x.2.val < l (g x).1 := by
  let A := univ.image (pair g)
  let B := univ.image (pair (l := l) 1)
  let w : Fin r × ℕ → ℤ := fun p => p.2 + 1 - (l p.1 : ℤ)
  have hB (p : Fin r × ℕ) : p ∈ B ↔ p.2 < l p.1 := by
    constructor
    · intro hp
      obtain ⟨y, _, rfl⟩ := mem_image.mp hp
      exact y.2.isLt
    · intro hp
      exact mem_image.mpr ⟨⟨p.1, p.2, hp⟩, mem_univ _, rfl⟩
  have ht : ∑ p ∈ A, w p = ∑ p ∈ B, w p := by
    unfold A B
    rw [sum_image hg.injOn, sum_image (pair_one_injective l).injOn]
    simp only [w, pair, Perm.one_apply, sum_sub_distrib]
    exact congrArg (fun u => (∑ x : Box l, ((x.2.val : ℤ) + 1)) - u)
      (Equiv.sum_comp g (fun y : Box l => (l y.1 : ℤ)))
  have he := sum_sdiff_eq_sum_sdiff_iff.mpr ht
  have hle : ∑ p ∈ A \ B, w p ≤ 0 := by
    rw [he]
    refine sum_nonpos fun p hp => ?_
    have hh := (hB p).mp (mem_sdiff.mp hp).1
    dsimp only [w]
    omega
  by_contra hx
  have hn : (A \ B).Nonempty := ⟨pair g x, mem_sdiff.mpr
    ⟨mem_image.mpr ⟨x, mem_univ _, rfl⟩, mt (hB _).mp hx⟩⟩
  refine (not_lt_of_ge hle) (sum_pos (fun p hp => ?_) hn)
  have hh := mt (hB p).mpr (mem_sdiff.mp hp).2
  dsimp only [w]
  omega

theorem decompose (g : Perm (Box l)) (hg : Function.Injective (pair g)) :
    ∃ s t : Perm (Box l), (∀ x, (s x).1 = x.1) ∧
      (∀ x, (t x).2.val = x.2.val) ∧ s * t = g := by
  let f : Box l → Box l := fun x => ⟨(g x).1, x.2.val, pair_bound g hg x⟩
  have hf : Function.Injective f := by
    intro x y h
    exact hg (congrArg (pair (l := l) 1) h)
  let t := Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩
  refine ⟨g * t⁻¹, t, ?_, fun _ => rfl, inv_mul_cancel_right g t⟩
  intro x
  obtain ⟨z, rfl⟩ := t.surjective x
  change (g (t.symm (t z))).1 = _
  rw [t.symm_apply_apply]
  rfl

end OS.Young
end
end

section
noncomputable section
namespace OS.Young
open Finset Equiv OW

variable {E : Type} [Field E] {n L r : ℕ} {l : Fin r → ℕ}
variable (B : Perm (Box l) →* OS.Mat E L)

def P : OS.Mat E L := ∑ s ∈ blocks (fun x : Box l => x.1), B s
def Q : OS.Mat E L := ∑ t ∈ blocks (fun x : Box l => x.2.val), sgn E t • B t

theorem row_mul {s : Perm (Box l)} (hs : s ∈ blocks (fun x : Box l => x.1)) :
    P B * B s = P B := by
  rw [P, Matrix.sum_mul]
  refine sum_bij' (fun t _ => t * s) (fun t _ => t * s⁻¹)
    (fun _ ht => blocks_mul ht hs) (fun _ ht => blocks_mul ht (blocks_inv hs))
    (fun t _ => mul_inv_cancel_right t s) (fun t _ => inv_mul_cancel_right t s) ?_
  exact fun t _ => (map_mul B t s).symm

theorem mul_col {s : Perm (Box l)} (hs : s ∈ blocks (fun x : Box l => x.2.val)) :
    B s * Q B = sgn E s • Q B := by
  rw [Q, Matrix.mul_sum, Finset.smul_sum]
  refine sum_bij' (fun t _ => s * t) (fun t _ => s⁻¹ * t)
    (fun _ ht => blocks_mul hs ht) (fun _ ht => blocks_mul (blocks_inv hs) ht)
    (fun t _ => inv_mul_cancel_left s t) (fun t _ => mul_inv_cancel_left s t) ?_
  intro t _
  rw [Matrix.mul_smul, map_mul, smul_smul, sgn_mul, ← mul_assoc, sgn_sq, one_mul]

variable [CharZero E]

theorem clash (g : Perm (Box l)) {x z : Box l} (h : x ≠ z) (he : pair g x = pair g z) :
    P B * B g * Q B = 0 := by
  have hs : sgn E (swap x z) = -1 := by simp [sgn, Perm.sign_swap h]
  have hp : P B * B g * B (swap x z) = P B * B g := by
    rw [Matrix.mul_assoc, ← map_mul, Equiv.mul_swap_eq_swap_mul, map_mul, ← Matrix.mul_assoc,
      row_mul B (swap_in_blocks (congrArg Prod.fst he))]
  have hm : P B * B g * Q B = -(P B * B g * Q B) := by
    calc
      _ = P B * B g * B (swap x z) * Q B := by rw [hp]
      _ = _ := by
        rw [Matrix.mul_assoc, mul_col B (swap_in_blocks (congrArg Prod.snd he)),
          hs, neg_one_smul, Matrix.mul_neg]
  ext i j
  have hv := congrArg (fun X => X i j) hm
  rw [Matrix.neg_apply] at hv
  have hz := eq_neg_iff_add_eq_zero.mp hv
  rw [← two_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left two_ne_zero

-- Every left translate of y is a linear combination of the L entries of one column.
omit [CharZero E] in
theorem rank_bound (hcoef : ∀ g, P B * B g * Q B = y E l g • (P B * Q B))
    (hn : P B * Q B ≠ 0) : dimSpecht E l ≤ L := by
  classical
  obtain ⟨i,j,hij⟩ : ∃ i j, (P B * Q B) i j ≠ 0 := by
    by_contra! hz
    exact hn (Matrix.ext hz)
  let v : Fin L → Perm (Box l) → E := fun k g => (B g * Q B) k j
  let W := Submodule.span E (Set.range v)
  have hw : ∀ s : Perm (Box l), (fun g => y E l (s⁻¹ * g)) ∈ W := by
    intro s
    have he : (fun g => y E l (s⁻¹ * g)) =
        ((P B * Q B) i j)⁻¹ • (∑ k, (P B * B s⁻¹) i k • v k) := by
      funext g
      simp only [Pi.smul_apply, Finset.sum_apply, v, smul_eq_mul]
      rw [← Matrix.mul_apply, ← Matrix.mul_assoc, Matrix.mul_assoc (P B) (B s⁻¹), ← map_mul,
        hcoef, Matrix.smul_apply, smul_eq_mul, mul_comm (y E l _), inv_mul_cancel_left₀ hij]
    rw [he]
    exact W.smul_mem _ (W.sum_mem fun k _ => W.smul_mem _
      (Submodule.subset_span (Set.mem_range_self k)))
  unfold dimSpecht
  refine (Submodule.finrank_mono (t := W) (Submodule.span_le.mpr ?_)).trans ?_
  · rintro _ ⟨s,rfl⟩
    exact hw s
  · exact (finrank_range_le_card (R := E) v).trans_eq (Fintype.card_fin L)

end OS.Young
end
end

section
noncomputable section
namespace OS.Young

variable {E : Type} [Field E] [CharZero E] {n d : ℕ}
variable (R : S n →* Mat E d)

def Invariant (U : Submodule E (Fin d → E)) : Prop :=
  ∀ g, ∀ x ∈ U, (R g).mulVec x ∈ U

theorem average (W : Submodule E (Fin d → E)) (hW : Invariant R W) :
    ∃ p : (Fin d → E) →ₗ[E] (Fin d → E),
      (∀ v, p v ∈ W) ∧ (∀ v ∈ W, p v = v) ∧
      ∀ g v, p ((R g).mulVec v) = (R g).mulVec (p v) := by
  classical
  obtain ⟨T,hT⟩ := W.exists_isCompl
  let c : E := Fintype.card (S n)
  have hc : c ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let q := W.projection T hT
  let p := c⁻¹ • ∑ g : S n, (R g).toLin'.comp (q.comp (R g⁻¹).toLin')
  have hp (v : Fin d → E) : p v =
      c⁻¹ • ∑ g : S n, (R g).mulVec (q ((R g⁻¹).mulVec v)) := by
    simp only [p, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      Matrix.toLin'_apply]
  refine ⟨p, ?_, ?_, ?_⟩
  · intro v
    rw [hp]
    exact W.smul_mem _ (W.sum_mem fun g _ => hW g _ (Submodule.projection_apply_mem hT _))
  · intro v hv
    have he (g : S n) : (R g).mulVec (q ((R g⁻¹).mulVec v)) = v := by
      rw [show q ((R g⁻¹).mulVec v) = (R g⁻¹).mulVec v from
        Submodule.projection_apply_of_mem_left hT (hW g⁻¹ v hv),
        Matrix.mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, Matrix.one_mulVec]
    simp only [hp, he, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul E, inv_smul_smul₀ hc]
  · intro s v
    rw [hp, hp v, Matrix.mulVec_smul, Matrix.mulVec_sum]
    apply congrArg (fun x : Fin d → E => c⁻¹ • x)
    symm
    refine Fintype.sum_equiv (Equiv.mulLeft s) _ _ ?_
    intro g
    rw [show Equiv.mulLeft s g = s * g from rfl, Matrix.mulVec_mulVec, ← map_mul, Matrix.mulVec_mulVec,
      ← map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]

theorem simple_submodule (Y : Mat E d) (hn : Y ≠ 0) :
    ∃ U : Submodule E (Fin d → E), Invariant R U ∧ (∃ v ∈ U, Y.mulVec v ≠ 0) ∧
      ∀ W : Submodule E (Fin d → E), Invariant R W → W ≤ U → W = ⊥ ∨ W = U := by
  classical
  let A := fun U : Submodule E (Fin d → E) => Invariant R U ∧ ∃ v ∈ U, Y.mulVec v ≠ 0
  have ha : ∃ U, A U := by
    refine ⟨⊤, fun _ _ _ => Submodule.mem_top, ?_⟩
    by_contra! h
    refine hn (Matrix.mulVec_injective ?_)
    funext v
    rw [h v Submodule.mem_top, Matrix.zero_mulVec]
  obtain ⟨U,⟨hU,v,hv,hY⟩,hm⟩ :=
    exists_minimalFor_of_wellFoundedLT A (fun U => Module.finrank E U) ha
  have kill (W : Submodule E (Fin d → E)) (hW : Invariant R W) (h : W < U) :
      ∀ w ∈ W, Y.mulVec w = 0 := by
    intro w hw
    by_contra he
    have ht := Submodule.finrank_lt_finrank_of_lt h
    exact (not_le_of_gt ht) (hm (show A W from ⟨hW,w,hw,he⟩) ht.le)
  refine ⟨U,hU,⟨v,hv,hY⟩,?_⟩
  intro W hW hWU
  by_cases hb : W = ⊥
  · exact Or.inl hb
  right
  by_contra hne
  obtain ⟨p,hp,hfix,hcom⟩ := average R W hW
  have hK : Invariant R (U ⊓ LinearMap.ker p) := by
    intro g x hx
    refine ⟨hU g x hx.1, LinearMap.mem_ker.mpr ?_⟩
    rw [hcom, LinearMap.mem_ker.mp hx.2, Matrix.mulVec_zero]
  have hlt : U ⊓ LinearMap.ker p < U := by
    refine lt_iff_le_not_ge.mpr ⟨inf_le_left, ?_⟩
    intro h
    obtain ⟨x,hx,hx0⟩ := W.exists_mem_ne_zero_of_ne_bot hb
    exact hx0 ((hfix x hx).symm.trans (LinearMap.mem_ker.mp (h (hWU hx)).2))
  have hm : v - p v ∈ U ⊓ LinearMap.ker p := by
    refine ⟨U.sub_mem hv (hWU (hp v)), LinearMap.mem_ker.mpr ?_⟩
    rw [map_sub, hfix _ (hp v), sub_self]
  have he := kill _ hK hlt _ hm
  rw [Matrix.mulVec_sub, kill W hW (lt_of_le_of_ne hWU hne) _ (hp v), sub_zero] at he
  exact hY he

end OS.Young
end
end

section
noncomputable section
namespace OS.Young

variable {E : Type} [Field E] {n d L r : ℕ} {l : Fin r → ℕ}
variable (R : S n →* Mat E d)

theorem intertwine (Z : S n →* Mat E L) (T : Matrix (Fin d) (Fin L) E)
    (hT : ∀ g, R g * T = T * Z g) (e : OW.Box l ≃ Fin n) :
    young e R * T = T * young e Z := by
  let a := fun x : OW.Box l => x.1
  let b := fun x : OW.Box l => x.2.val
  have ha : (∑ s ∈ OW.blocks a, R (e.permCongr s)) * T =
      T * (∑ s ∈ OW.blocks a, Z (e.permCongr s)) := by
    rw [Matrix.sum_mul, Matrix.mul_sum]
    exact Finset.sum_congr rfl fun s _ => hT _
  have hb : (∑ s ∈ OW.blocks b, OW.sgn E s • R (e.permCongr s)) * T =
      T * (∑ s ∈ OW.blocks b, OW.sgn E s • Z (e.permCongr s)) := by
    rw [Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, hT]
  unfold young symmAlt
  rw [Matrix.mul_assoc, hb, ← Matrix.mul_assoc, ha, Matrix.mul_assoc]

theorem restrict_matrix (U : Submodule E (Fin d → E)) (hU : Invariant R U)
    (J : (Fin L → E) ≃ₗ[E] U) :
    ∃ Z : S n →* Mat E L, ∀ g v, (J ((Z g).mulVec v) : Fin d → E) =
      (R g).mulVec (J v : Fin d → E) := by
  let A (g : S n) : U →ₗ[E] U := (R g).toLin'.restrict (p := U) (q := U) (hU g)
  let B (g : S n) := LinearMap.toMatrix'
    (J.symm.toLinearMap.comp ((A g).comp J.toLinearMap))
  have hB (g : S n) (v : Fin L → E) :
      (J ((B g).mulVec v) : Fin d → E) = (R g).mulVec (J v : Fin d → E) := by
    simp only [B, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    rfl
  refine ⟨{ toFun := B, map_one' := ?_, map_mul' := ?_ }, hB⟩
  · apply Matrix.mulVec_injective
    funext v
    apply J.injective
    apply Subtype.ext
    rw [hB, map_one, Matrix.one_mulVec, Matrix.one_mulVec]
  · intro s t
    apply Matrix.mulVec_injective
    funext v
    apply J.injective
    apply Subtype.ext
    rw [← Matrix.mulVec_mulVec, hB, hB, hB, Matrix.mulVec_mulVec, map_mul]

theorem transfer_simple (U : Submodule E (Fin d → E))
    (hm : ∀ W : Submodule E (Fin d → E), Invariant R W → W ≤ U → W = ⊥ ∨ W = U)
    (J : (Fin L → E) ≃ₗ[E] U) (Z : S n →* Mat E L)
    (hZ : ∀ g v, (J ((Z g).mulVec v) : Fin d → E) = (R g).mulVec (J v : Fin d → E))
    (hL : 0 < L) : Irr Z := by
  refine ⟨hL, ?_⟩
  intro W hW
  let T := U.subtype.comp J.toLinearMap
  have hTin : Function.Injective T := fun _ _ h => J.injective (Subtype.ext h)
  have hle : W.map T ≤ U := by
    rintro _ ⟨v,_,rfl⟩
    exact (J v).property
  have hinv : Invariant R (W.map T) := by
    rintro g _ ⟨v,hv,rfl⟩
    exact ⟨_,hW g v hv,hZ g v⟩
  rcases hm _ hinv hle with h | h
  · left
    refine W.eq_bot_iff.mpr fun v hv => hTin ?_
    rw [map_zero]
    exact (W.map T).eq_bot_iff.mp h _ (Submodule.mem_map_of_mem hv)
  · right
    refine Submodule.eq_top_iff'.mpr fun v => ?_
    have hv : T v ∈ W.map T := h.symm ▸ (show T v ∈ U from (J v).property)
    obtain ⟨x,hx,he⟩ := Submodule.mem_map.mp hv
    exact hTin he ▸ hx

theorem witness [CharZero E] (e : OW.Box l ≃ Fin n) (hn : young e R ≠ 0) :
    ∃ (L : ℕ) (Z : S n →* Mat E L), Irr Z ∧ 0 < Mult Z R ∧ young e Z ≠ 0 := by
  obtain ⟨U,hU,⟨v,hv,hY⟩,hm⟩ := simple_submodule R (young e R) hn
  let L := Module.finrank E U
  let J : (Fin L → E) ≃ₗ[E] U := (Module.finBasis E U).equivFun.symm
  obtain ⟨Z,hZ⟩ := restrict_matrix R U hU J
  have hv0 : v ≠ 0 := fun he => hY (by rw [he, Matrix.mulVec_zero])
  have hL : 0 < L := Submodule.one_le_finrank_iff.mpr (U.ne_bot_iff.mpr ⟨v,hv,hv0⟩)
  let T := LinearMap.toMatrix' (U.subtype.comp J.toLinearMap)
  have he (x) : T.mulVec x = (J x : Fin d → E) := LinearMap.toMatrix'_mulVec _ x
  have hT (g : S n) : R g * T = T * Z g := by
    apply Matrix.mulVec_injective
    funext x
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, he, he, hZ]
  obtain ⟨x,hx⟩ := J.surjective ⟨v,hv⟩
  have ht : T.mulVec x = v := (he _).trans (congrArg Subtype.val hx)
  have ht0 : T ≠ 0 := by
    intro h
    exact hv0 (ht.symm.trans (by rw [h, Matrix.zero_mulVec]))
  refine ⟨L,Z,transfer_simple R U hm J Z hZ hL, ?_, ?_⟩
  · unfold Mult
    exact Submodule.one_le_finrank_iff.mpr
      ((Submodule.ne_bot_iff _).mpr ⟨T, Submodule.subset_span hT, ht0⟩)
  · intro h
    apply hY
    rw [← ht, Matrix.mulVec_mulVec, intertwine R Z T hT e, h, Matrix.mul_zero,
      Matrix.zero_mulVec]

end OS.Young
end
end

section
noncomputable section
namespace OS.Young
open Finset Equiv OW

variable {E : Type} [Field E] [CharZero E] {n L r : ℕ} {l : Fin r → ℕ}
variable (B : Perm (Box l) →* OS.Mat E L)

theorem coefficient (g : Perm (Box l)) :
    P B * B g * Q B = y E l g • (P B * Q B) := by
  by_cases hg : Function.Injective (pair g)
  · obtain ⟨s,t,hs,ht,rfl⟩ := decompose g hg
    rw [map_mul, ← Matrix.mul_assoc, row_mul B ((mem_blocks _ _).mpr hs), Matrix.mul_assoc,
      mul_col B ((mem_blocks _ _).mpr ht), Matrix.mul_smul, y_row_col hs ht]
    rfl
  have hy : y E l g = 0 := by
    by_contra hn
    obtain ⟨s,t,hs,ht,rfl⟩ := y_support hn
    apply hg
    intro x z he
    apply t.injective
    exact box_eq_of_coords ((hs _).symm.trans ((congrArg Prod.fst he).trans (hs _)))
      ((ht _).trans ((congrArg Prod.snd he).trans (ht _).symm))
  unfold Function.Injective at hg
  push Not at hg
  obtain ⟨x,z,he,h⟩ := hg
  rw [hy, zero_smul]
  exact clash B g h he

theorem young_bound (e : Box l ≃ Fin n) (R : S n →* OS.Mat E L) (hn : young e R ≠ 0) :
    dimSpecht E l ≤ L :=
  rank_bound (R.comp e.permCongrHom.toMonoidHom) (coefficient _) hn

end OS.Young

namespace OS

theorem young_simple {E : Type} [Field E] [CharZero E] [IsAlgClosed E] {n d r : ℕ}
    {l : Fin r → ℕ} (_hl : Antitone l) (e : OW.Box l ≃ Fin n)
    (R : S n →* Mat E d) (hn : young e R ≠ 0) :
    ∃ (L : ℕ) (Z : S n →* Mat E L), Irr Z ∧ OW.dimSpecht E l ≤ L ∧
      0 < Mult Z R ∧ young e Z ≠ 0 := by
  obtain ⟨L,Z,hZ,hM,hy⟩ := Young.witness R e hn
  exact ⟨L,Z,hZ,Young.young_bound e Z hy,hM,hy⟩

end OS
end
end

section
noncomputable section
namespace OS

variable {E G : Type} [Field E] [CharZero E] [Group G] {r M C : ℕ}
variable {ρ : G →* Matrix (Fin (2*r)) (Fin (2*r)) E} {d : ℕ → ℤ → ℕ}

-- Any contribution from the restriction produces a row and column test in the same rectangle.
theorem restriction_degree (hr : 2 ≤ r) (hm : r < M)
    (B : Matrix (Fin (2*r)) (Fin (2*r)) E)
    (hs : B.transpose = B) (hd : B.det ≠ 0) (hi : ∀ g, (ρ g).transpose * B * ρ g = B)
    (T : Grades (⇑ρ) d) {b : ℤ}
    (hb : ∀ (l : Fin r → ℕ) (j : ℤ), OW.Fits M l →
      T.boxes l l j (OW.Y E (Fin (2*r)) l) ≠ 0 → b ≤ j)
    {n m L : ℕ} {l : Fin r → ℕ} (hl : OW.Fits M l) (e : OW.Box l ≃ Fin n)
    (Z : S n →* Mat E L) (hir : Irr Z) (hy : young e Z ≠ 0) (hmn : m ≤ n)
    (t : ℤ) (F : Matrix (Fin (d m t)) (Fin L) E) (hf : F ≠ 0)
    (hF : ∀ (g : S n) (h : S m), extendsPerm h g → T.action m t h * F = F * Z g) :
    b ≤ t := by
  obtain ⟨a,c,hc,hac⟩ := restrict_detect hmn hl.2 e Z hir hy (T.action m t) F hf hF
  rw [T.symmAlt_eq] at hac
  have hdet : OW.Detect (⇑ρ) (T.t m m t) M a := by
    refine ⟨c,1,1,hc,OW.Maps.one,OW.Maps.one,?_⟩
    rwa [Matrix.one_mul,Matrix.mul_one]
  obtain ⟨k,hk,_,U,V,hu,hv,hn⟩ := OW.near_witness hr hm ρ B hs hd hi (T.t m m t) hdet
  exact hb _ _ hk (T.through k t U V hu hv hn)

-- Choose the least degree for each width. The exponent depends only on r.
theorem select_witness [IsAlgClosed E] (hr : 2 ≤ r)
    (hC : ∀ (M : ℕ) (l : Fin r → ℕ), r < M → Antitone l → (∀ i, l i ≤ M) →
      (∀ i : Fin r, M ≤ l i + (i.val + 1)) →
      r ^ (∑ i, l i) ≤ Nat.card (OW.Tableau l) * ((∑ i, l i) + 1) ^ C)
    (B : Matrix (Fin (2*r)) (Fin (2*r)) E)
    (hs : B.transpose = B) (hd : B.det ≠ 0) (hi : ∀ g, (ρ g).transpose * B * ρ g = B)
    (T : Grades (⇑ρ) d) (hf : ∀ n : ℕ, Set.Finite {j : ℤ | d n j ≠ 0})
    (hz : ∃ j : ℤ, d 0 j ≠ 0) (bound : ℕ) :
    ∃ (n L : ℕ) (b : ℤ) (Z : S n →* Mat E L), bound ≤ n ∧ Irr Z ∧
      r ^ n ≤ L * (n+1) ^ C ∧ 0 < Mult Z (T.action n b) ∧
      ∀ m ≤ n, ∀ (t : ℤ) (F : Matrix (Fin (d m t)) (Fin L) E), F ≠ 0 →
        (∀ (g : S n) (h : S m), extendsPerm h g → T.action m t h * F = F * Z g) → b ≤ t := by
  let M := bound + r + 1
  have hm : r < M := by unfold M; omega
  let d' := fun l : Fin r → ℕ => d (∑ i, l i)
  have hz' : ∃ j : ℤ, d' 0 j ≠ 0 := by simpa [d'] using hz
  obtain ⟨b,hb,l,hl,hn,hnear⟩ :=
    OW.degree_witness hr hm ρ B hs hd hi d' T.boxes (fun l => hf _) hz' T.boxes_one T.boxes_comp
  rw [← T.young_eq] at hn
  obtain ⟨L,Z,hZ,hL,hpos,hy⟩ :=
    young_simple hl.1 (labels l) (T.action _ b) hn
  refine ⟨∑ i, l i,L,b,Z,?_,hZ,?_,hpos,?_⟩
  · let i : Fin r := ⟨0, by omega⟩
    have hh := hnear i
    have hi0 : i.val = 0 := rfl
    have hsum := Finset.single_le_sum (f := l) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    unfold M at hh
    omega
  · exact le_trans (hC M l hm hl.1 hl.2 hnear)
      (Nat.mul_le_mul_right _ ((OW.tableau_le_dimSpecht r E l hl.1).trans hL))
  · intro m hm'
    exact restriction_degree hr hm B hs hd hi T hb hl (labels l) Z hZ hy hm'
end OS
end
end
