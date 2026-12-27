import Conjectures.Bsd.ClosureErVerbatimHxArchiveW28Reserve.V023

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2. -/

open OAI.NumberTheory.RankCircuits.NSA.Pin21

-- OAI.NumberTheory.RankCircuits.Spectral.Descend

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectral

open Divisor Matrix

variable {K N : Type*} [Field K]

section bill

variable [NumberField K]

omit [NumberField K] in
lemma cost_prod (s : Finset N) (x : N → K) (d : N → Divisor K)
    (h : ∀ i, (d i).Cost (x i)) :
    (∑ i ∈ s, d i).Cost (∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction with
  | empty => intro v; simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i).mul ih

variable [DecidableEq N] [Fintype N]

lemma cost_det (A : Matrix N N K) (d : N → Divisor K)
    (h : ∀ i j, (d j).Cost (A i j)) :
    ((∑ j, d j) + arch (Real.log (Fintype.card N).factorial)).Cost A.det := by
  rw [Matrix.det_apply', ← Fintype.card_perm, ← Finset.card_univ]
  apply cost_sum
  intro σ _
  have hprod := cost_prod Finset.univ (fun i => A (σ i) i) d (fun _ => h _ _)
  rcases Int.units_eq_one_or σ.sign with e | e <;> simpa [e]

lemma log_fact_le (n : ℕ) : Real.log n.factorial ≤ (n : ℝ)^2 := by
  apply le_trans (Real.log_le_log
    (by exact_mod_cast n.factorial_pos)
    (show (n.factorial:ℝ) ≤ (n:ℝ)^n by exact_mod_cast n.factorial_le_pow))
  rw [Real.log_pow, sq]
  gcongr
  exact Real.log_le_self (by positivity)

lemma ht_det (A : Matrix N N K) {B : ℝ} (h : ∀ i j, ht (A i j) ≤ B) :
    ht A.det ≤ (Fintype.card N:ℝ)^2 * (B+1) := by
  let d j := ∑ i, bill (A i j)
  calc
    _ ≤ _ := (cost_det A d fun i j => (cost_bill _).mono <|
      Finset.single_le_sum (f:=fun i => bill (A i j)) (fun _ _ => bill_nonneg _) <|
        Finset.mem_univ _).ht_le <| add_nonneg
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => bill_nonneg _)
          (by rw [← map_zero arch]; exact arch_mono (log_nat_nonneg _))
    _ ≤ ∑ _ : N, ∑ _ : N, B + (Fintype.card N:ℝ)^2 := by
      simp only [deg_add, deg_sum, deg_arch, d, ← ht_eq]
      gcongr
      · apply h
      · apply log_fact_le
    _ = _ := by simp; ring

end bill

variable {J : Type*} [Fintype N] [Fintype J]

lemma exists_small_point [CharZero K] (L : J → N → K) (s : Finset N) :
    ∃ b : N → K, (∀ i, i ∉ s → b i = 0) ∧
      (∀ i, ∃ k : ℕ, k ≤ Fintype.card J ∧ b i = k) ∧
      (∀ j, (∃ i ∈ s, L j i ≠ 0) → L j ⬝ᵥ b ≠ 0) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp, fun _ => ⟨0, by simp⟩, by simp⟩
  | insert i s hi ih =>
    obtain ⟨b, bs, br, bn⟩ := ih
    have ex : ∃ k : Fin (Fintype.card J + 1), ∀ j, L j i ≠ 0 →
        L j ⬝ᵥ b + L j i * (k.val:K) ≠ 0 := by
      by_contra! h
      choose j hn hz using h
      have inj : Function.Injective j := by
        intro k l e
        have ez := (hz k).trans (hz l).symm
        rw [e] at ez
        have := mul_left_cancel₀ (hn l) (add_left_cancel ez)
        ext; exact_mod_cast this
      simpa using Fintype.card_le_of_injective j inj
    obtain ⟨k, hk⟩ := ex
    refine ⟨b + Pi.single i (k.val:K), ?_, ?_, ?_⟩
    · intro i' h
      simp at h
      simp [bs _ h.2, h.1]
    · intro i'
      by_cases e : i' = i
      · exact ⟨_, Nat.le_of_lt_succ k.isLt, by simp [e, bs _ hi]⟩
      · simpa [e] using br i'
    · rintro j ⟨i', hi', ne⟩
      rw [dotProduct_add, dotProduct_single]
      by_cases nz : L j i ≠ 0
      · exact hk j nz
      · rcases Finset.mem_insert.mp hi' with rfl|hm
        · exact (nz ne).elim
        · simp [not_ne_iff.mp nz, bn j ⟨_, hm, ne⟩]

private lemma duality [DecidableEq N] (A : Matrix N N K) (h : A.det ≠ 0)
    (v b : N → K) :
    v ⬝ᵥ A.cramer b = Aᵀ.cramer v ⬝ᵥ b := by
  have ht := mulVec_cramer Aᵀ v
  rw [mulVec_transpose, det_transpose] at ht
  apply smul_right_injective _ h
  dsimp only
  rw [← smul_dotProduct, ← ht, ← dotProduct_mulVec, mulVec_cramer, dotProduct_smul]

variable {I : Type*} [NumberField K]

private lemma chooseBasis [DecidableEq N] {H : ℝ} (hH : 0 ≤ H)
    (u : I → N → K) (hu : ∀ i k, ht (u i k) ≤ H) :
    ∃ (A : Matrix N N K) (s : Finset N),
      A.det ≠ 0 ∧ (∀ k l, ht (A k l) ≤ H) ∧
      (∀ k ∉ s, A k ∈ Set.range u) ∧ (∀ i k, k ∈ s → Aᵀ.cramer (u i) k = 0) := by
  classical
  have h : ∃ r, ∃ (A : Matrix N N K) (s : Finset N), s.card = r ∧
      A.det ≠ 0 ∧ (∀ k l, ht (A k l) ≤ H) ∧ (∀ k ∉ s, A k ∈ Set.range u) := by
    refine ⟨_, 1, Finset.univ, rfl, by simp, ?_, by simp⟩
    intro k l
    rw [Matrix.one_apply]
    split <;> simpa
  obtain ⟨A, s, hr, hd, ha, hm⟩ := Nat.find_spec h
  refine ⟨A, s, hd, ha, hm, fun i k hk => ?_⟩
  rw [cramer_transpose_apply]
  by_contra hn
  apply (hr ▸ Finset.card_erase_lt_of_mem hk).not_ge
  refine Nat.find_min' h ⟨_, s.erase k, rfl, hn, ?_, ?_⟩
  · intro k' l
    rw [updateRow_apply]
    split
    · apply hu
    · apply ha
  · intro k' hk'
    by_cases e : k' = k
    · exact ⟨i, funext fun l => by simp [updateRow_apply, e]⟩
    · have he : A.updateRow k (u i) k' = A k' :=
        funext fun l => by simp [updateRow_apply, e]
      rw [he]
      exact hm _ (fun h' => hk' (Finset.mem_erase.mpr ⟨e, h'⟩))

lemma descend {C : Type*} [Field C] (φ : K →+* C)
    (u : I → N → K) (w : J → N → K)
    {H : ℝ} (hH : 0 ≤ H) (hu : ∀ i k, ht (u i k) ≤ H)
    (x : N → C)
    (hz : ∀ i, (φ ∘ u i) ⬝ᵥ x = 0)
    (hn : ∀ j, (φ ∘ w j) ⬝ᵥ x ≠ 0) :
    ∃ y : N → K, (∀ i, u i ⬝ᵥ y = 0) ∧ (∀ j, w j ⬝ᵥ y ≠ 0) ∧
      (∀ k, ht (y k) ≤
        (Fintype.card N:ℝ)^2 * (H + Real.log (Fintype.card J) + 1)) := by
  classical
  obtain ⟨A, s, hd, ha, hm, he⟩ := chooseBasis hH u hu
  obtain ⟨b, hb, hr, hg⟩ := exists_small_point (fun j => Aᵀ.cramer (w j)) s
  refine ⟨A.cramer b, ?_, ?_, ?_⟩
  · intro i
    rw [duality _ hd]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k ∈ s
    · rw [he _ _ hk, zero_mul]
    · rw [hb _ hk, mul_zero]
  · intro j
    rw [duality _ hd]
    apply hg
    let v := Aᵀ.cramer (w j)
    change ∃ k ∈ s, v k ≠ 0
    by_contra! h
    apply smul_ne_zero ((map_ne_zero φ).mpr hd) (hn j)
    have ht : v ᵥ* A = A.det • w j := by
      rw [← mulVec_transpose, show v = Aᵀ.cramer (w j) from rfl, mulVec_cramer, det_transpose]
    have ht' : φ ∘ v ᵥ* (A.map φ) = φ A.det • (φ ∘ w j) := funext fun l => by
      rw [← RingHom.map_vecMul, ht]
      simp
    rw [← smul_dotProduct, ← ht', ← dotProduct_mulVec]
    apply Finset.sum_eq_zero
    intro k _
    change φ (v k) * ((φ ∘ A k) ⬝ᵥ x) = 0
    by_cases hk : k ∈ s
    · rw [h k hk, map_zero, zero_mul]
    · obtain ⟨i, eq⟩ := hm k hk
      rw [← eq, hz, mul_zero]
  · intro k
    rw [cramer_apply]
    apply ht_det
    intro l k'
    rw [updateCol_apply]
    split
    · obtain ⟨n, le, eq⟩ := hr l
      rw [eq, ht_natCast]
      refine le_add_of_nonneg_of_le hH ?_
      rcases Nat.eq_zero_or_pos n with rfl | hp
      · simpa using log_nat_nonneg (Fintype.card J)
      · exact Real.log_le_log (by positivity) (by exact_mod_cast le)
    · exact le_add_of_le_of_nonneg (ha _ _) (log_nat_nonneg _)

end OAI.NumberTheory.RankCircuits.Spectral

end
end

-- OAI.NumberTheory.RankCircuits.Frames.Size

section

namespace OAI.NumberTheory.RankCircuits.Frames

def radius (d : ℕ) : ℕ := ((8*d^4)^Nat.clog 2 d) * (2048 * (2*d+6))

theorem radius_pos {d} (hd : 0 < d) : 0 < radius d := by unfold radius; positivity

def bins (d : ℕ) : ℕ := 2 * radius d * 256 ^ d + 1

def length (d : ℕ) : ℕ :=
  (bins d ^ (d*d)) ^ 2 * 256 ^ d

theorem length_pos (d : ℕ) : 0 < length d := by unfold length bins; positivity

end OAI.NumberTheory.RankCircuits.Frames

end

-- OAI.NumberTheory.RankCircuits.Marker.Col

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous

open NSA

instance : HIdx Col := ⟨(by refine (im (ad start rack) _).pick ?_; rintro ⟨_,rk⟩; exact inferInstance), (by refine (im (ad start rack) _).pick ?_; rintro ⟨_,rk⟩; exact inferInstance)⟩

end OAI.NumberTheory.RankCircuits.Igneous

end
end

-- OAI.NumberTheory.RankCircuits.HGridArray2

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

open NSA
open NSA.Transfer NSA.Transfer.Prog NSA.ShelfModel
universe u v w
private abbrev gridImg24 {Γ:Type u} {C:Context Γ}
    {n:fixed ℕ} {d:Γ→ℕ} {I:Obj.{v}} {J:Obj.{w}}
    {i:Γ→Type v} {j:Γ→Type w}
    (hn:Val C n (a:=fun _=>ℕ) d) (hi:Val C I i) (hj:Val C J j) :
    Image C (Arr I (Arr J (HGrid n))) := by
  constructor
  apply typeV
  apply pushV
  · apply pushV
    · exact emptyV
    · exact hi
  apply typeV
  apply pushV
  · apply pushV
    · exact emptyV
    · exact hj
  apply typeV
  apply pushV
  · exact emptyV
  · exact hn

variable {n : (fixed ℕ)} {I : Obj} {J : Obj}

instance : Zero ((Arr I (Arr J (HGrid n)))) := ⟨(by refine (im (ad (ad (ad start n ⟨_,constV⟩) I ⟨_,constV⟩) J ⟨_,constV⟩) _ (gridImg24 here2 here1 here)).pick ?_; rintro ⟨⟨⟨_,n⟩,I⟩,J⟩; change I → J → Grid n; exact 0)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
instance : Add ((Arr I (Arr J (HGrid n)))) := ⟨fun x y => (by refine (im (ad (ad (ad (ad (ad start n ⟨_,constV⟩) I ⟨_,constV⟩) J ⟨_,constV⟩) x (gridImg24 here2 here1 here)) y (gridImg24 (prev here2) here2 here1)) _ (gridImg24 (prev (prev here2)) (prev here2) here2)).pick ?_; rintro ⟨⟨⟨⟨⟨_,n⟩,I⟩,J⟩,x⟩,y⟩; change I → J → Grid n at x; change I → J → Grid n at y; change I → J → Grid n; exact x+y)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
instance : Sub ((Arr I (Arr J (HGrid n)))) := ⟨fun x y => (by refine (im (ad (ad (ad (ad (ad start n ⟨_,constV⟩) I ⟨_,constV⟩) J ⟨_,constV⟩) x (gridImg24 here2 here1 here)) y (gridImg24 (prev here2) here2 here1)) _ (gridImg24 (prev (prev here2)) (prev here2) here2)).pick ?_; rintro ⟨⟨⟨⟨⟨_,n⟩,I⟩,J⟩,x⟩,y⟩; change I → J → Grid n at x; change I → J → Grid n at y; change I → J → Grid n; exact x-y)⟩

instance : Neg ((Arr I (Arr J (HGrid n)))) := ⟨fun x => (by refine (im (ad (ad (ad (ad start n ⟨_,constV⟩) I ⟨_,constV⟩) J ⟨_,constV⟩) x (gridImg24 here2 here1 here)) _ (gridImg24 (prev here2) here2 here1)).pick ?_; rintro ⟨⟨⟨⟨_,n⟩,I⟩,J⟩,x⟩; change I → J → Grid n at x; change I → J → Grid n; exact -x)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
instance : SMul (fixed ℤ) ((Arr I (Arr J (HGrid n)))) := ⟨fun x y => (by refine (im (ad (ad (ad (ad (ad start n ⟨_,constV⟩) I ⟨_,constV⟩) J ⟨_,constV⟩) x ⟨_,constV⟩) y (gridImg24 (prev here2) here2 here1)) _ (gridImg24 (prev (prev here2)) (prev here2) here2)).pick ?_; rintro ⟨⟨⟨⟨⟨_,n⟩,I⟩,J⟩,x⟩,y⟩; change ℤ at x; change I → J → Grid n at y; change I → J → Grid n; exact x • y)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
instance : SMul (fixed ℕ) ((Arr I (Arr J (HGrid n)))) := ⟨fun x y => (by refine (im (ad (ad (ad (ad (ad start n ⟨_,constV⟩) I ⟨_,constV⟩) J ⟨_,constV⟩) x ⟨_,constV⟩) y (gridImg24 (prev here2) here2 here1)) _ (gridImg24 (prev (prev here2)) (prev here2) here2)).pick ?_; rintro ⟨⟨⟨⟨⟨_,n⟩,I⟩,J⟩,x⟩,y⟩; change ℕ at x; change I → J → Grid n at y; change I → J → Grid n; exact x • y)⟩

instance : Nonempty ((Arr I (Arr J (HGrid n)))) := ⟨0⟩

end OAI.NumberTheory.RankCircuits.EC

end
end

-- OAI.NumberTheory.RankCircuits.Spectral.Codes

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectral

variable {X Y : Type*}
    {U V W : Submodule ℂ (X → ℂ)}

def pull (p : Y → X) : Submodule ℂ (X → ℂ) →+* Submodule ℂ (Y → ℂ) :=
  Submodule.mapHom (AlgHom.pi (fun y => Pi.evalAlgHom ℂ (fun _ => ℂ) (p y)))

theorem mem_pull {p : Y → X} {u} :
    u ∈ pull p U ↔ ∃ f ∈ U, (fun y => f (p y)) = u := Iff.rfl

theorem pull_mem (p : Y → X) {f} (hf : f ∈ U) :
    (fun y => f (p y)) ∈ pull p U := mem_pull.mpr ⟨_, hf, rfl⟩

theorem pull_mono (p : Y → X) (h : U ≤ V) : pull p U ≤ pull p V := by
  intro u hu
  obtain ⟨f,hf,rfl⟩ := mem_pull.mp hu
  exact pull_mem p (h hf)

theorem pull_pull {Z : Type*} (q : Z → Y) (p : Y → X) (U : Submodule ℂ (X → ℂ)) :
    pull q (pull p U) = pull (p ∘ q) U := by
  ext
  simp only [mem_pull]
  constructor
  · rintro ⟨_, ⟨f,hf,rfl⟩, rfl⟩
    exact ⟨f,hf,rfl⟩
  · rintro ⟨f,hf,rfl⟩
    exact ⟨_, ⟨f,hf,rfl⟩, rfl⟩

private def pullFn (p : Y → X) : (X → ℂ) →ₗ[ℂ] (Y → ℂ) where
  toFun f := f ∘ p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pull_span (p : Y → X) (s : Set (X → ℂ)) :
    pull p (Submodule.span ℂ s) = Submodule.span ℂ ((fun f => f ∘ p) '' s) := by
  calc
    _ = Submodule.map (pullFn p) (Submodule.span ℂ s) := by ext; rfl
    _ = _ := Submodule.map_span _ _

def Below (U V : Submodule ℂ (X → ℂ)) : Prop :=
  ∃ k, (∀ x, k x ≠ 0) ∧ ∀ u ∈ U, k*u ∈ V

namespace Below

theorem of_le (h : U ≤ V) : Below U V :=
  ⟨1, fun _ => one_ne_zero, fun u hu => by rw [one_mul]; exact h hu⟩

theorem refl (U : Submodule ℂ (X → ℂ)) : Below U U := of_le le_rfl

theorem trans (h : Below U V) (h' : Below V W) : Below U W := by
  obtain ⟨k,n,e⟩ := h
  obtain ⟨k',n',e'⟩ := h'
  exact ⟨k'*k, fun x => mul_ne_zero (n' x) (n x), fun u hu =>
    by rw [mul_assoc]; exact e' _ (e u hu)⟩

theorem pullback (h : Below U V) (p : Y → X) : Below (pull p U) (pull p V) := by
  obtain ⟨k,n,e⟩ := h
  refine ⟨k ∘ p, fun y => n _, fun u hu => ?_⟩
  obtain ⟨f,hf,rfl⟩ := mem_pull.mp hu
  exact pull_mem p (e _ hf)

theorem mul {U' V' : Submodule ℂ (X → ℂ)} (h : Below U V) (h' : Below U' V') :
    Below (U * U') (V * V') := by
  obtain ⟨k,n,e⟩ := h
  obtain ⟨k',n',e'⟩ := h'
  refine ⟨k*k', fun x => mul_ne_zero (n x) (n' x), fun u hu => ?_⟩
  induction hu using Submodule.mul_induction_on' with
  | mem_mul_mem _ h₁ _ h₂ =>
    rw [mul_mul_mul_comm]
    exact Submodule.mul_mem_mul (e _ h₁) (e' _ h₂)
  | add _ _ _ _ h₁ h₂ =>
    rw [mul_add]
    exact Submodule.add_mem _ h₁ h₂

theorem pow (h : Below U V) (n : ℕ) : Below (U^n) (V^n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact refl _
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem prod {I : Type*} {s : Finset I} {U V : I → Submodule ℂ (X → ℂ)}
    (h : ∀ i ∈ s, Below (U i) (V i)) :
    Below (∏ i ∈ s, U i) (∏ i ∈ s, V i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty]; exact refl _
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih (fun j hj => h j (by simp [hj])))

theorem of_span {s : Set (X → ℂ)} {k : X → ℂ}
    (n : ∀ x, k x ≠ 0) (h : ∀ u ∈ s, k*u ∈ V) :
    Below (Submodule.span ℂ s) V := by
  refine ⟨k, n, fun u hu => ?_⟩
  induction hu using Submodule.span_induction with
  | mem u hu => exact h u hu
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [mul_add]; exact V.add_mem h₁ h₂
  | smul c _ _ h₁ => rw [mul_smul_comm]; exact V.smul_mem c h₁

end Below

def cell (u : X → ℂ) := Submodule.span ℂ {1,u}

theorem one_mem_cell (u : X → ℂ) : 1 ∈ cell u := Submodule.subset_span (by simp)

theorem mem_cell (u : X → ℂ) : u ∈ cell u := Submodule.subset_span (by simp)

theorem below_cell {u : X → ℂ} :
    Below (cell u) V ↔ ∃ k : X → ℂ, (∀ x, k x ≠ 0) ∧ k ∈ V ∧ k*u ∈ V := by
  constructor
  · rintro ⟨k, n, h⟩
    exact ⟨k, n, by simpa using h _ (one_mem_cell u), h _ (mem_cell u)⟩
  · rintro ⟨k, n, h₁, h₂⟩
    exact Below.of_span n (by simp [h₁, h₂])

theorem pull_cell (p : Y → X) (u : X → ℂ) :
    pull p (cell u) = cell (u ∘ p) := by
  rw [cell, pull_span, Set.image_pair]; rfl

end OAI.NumberTheory.RankCircuits.Spectral

end
end

-- OAI.NumberTheory.RankCircuits.Spectral.Monomials

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectral

variable {X I J : Type*}

def cards (f : I → X → ℂ) := Submodule.span ℂ (Set.range f)

variable {f : I → X → ℂ}

theorem cards_le {U : Submodule ℂ (X → ℂ)} :
    cards f ≤ U ↔ ∀ i, f i ∈ U := by simp [cards, Submodule.span_le, Set.range_subset_iff]

theorem mem_cards (f : I → X → ℂ) (i) : f i ∈ cards f :=
  Submodule.subset_span (Set.mem_range_self _)

theorem cards_mul (f : I → X → ℂ) (g : J → X → ℂ) :
    cards f * cards g = cards (fun p : I × J => f p.1 * g p.2) := by
  unfold cards
  rw [Submodule.span_mul_span]
  congr 1
  ext
  rw [Set.mem_mul]
  constructor
  · rintro ⟨_, ⟨i,rfl⟩, _, ⟨j,rfl⟩, rfl⟩
    exact ⟨(i,j), rfl⟩
  · rintro ⟨⟨i,j⟩,rfl⟩
    exact ⟨_, ⟨i,rfl⟩, _, ⟨j,rfl⟩, rfl⟩

theorem cards_prod [Fintype I] {J : I → Type*} (f : (i : I) → J i → X → ℂ) :
    ∏ i, cards (f i) = cards (fun s : (i : I) → J i => ∏ i, f i (s i)) := by
  unfold cards
  rw [Submodule.prod_span]
  congr 1
  ext
  rw [Set.mem_finsetProd]
  constructor
  · rintro ⟨g,hg,rfl⟩
    choose s hs using fun i => hg (Finset.mem_univ i)
    exact ⟨s, Finset.prod_congr rfl (fun i _ => hs i)⟩
  · rintro ⟨s,rfl⟩
    exact ⟨fun i => f i (s i), fun {_} _ => ⟨_,rfl⟩, rfl⟩

theorem cell_cards (u : X → ℂ) :
    cell u = cards (fun b : Bool => if b then u else 1) := by
  unfold cell cards
  congr 1
  ext
  simp [eq_comm]

theorem mem_cards_iff [Fintype I] {u} :
    u ∈ cards f ↔ ∃ c : I → ℂ, ∀ x, u x = ∑ i, c i * f i x := by
  simp [cards, Submodule.mem_span_range_iff_exists_fun, funext_iff,
    Finset.sum_apply, eq_comm]

theorem cell_pow_le (u : X → ℂ) (n : ℕ) :
    cell u ^ n ≤ cards (fun i : Fin (n+1) => u ^ i.val) := by
  induction n with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using mem_cards (fun i : Fin 1 => u ^ i.val) 0
  | succ n ih =>
    let f := fun i : Fin (n+2) => u ^ i.val
    rw [pow_succ]
    refine (mul_le_mul_left ih _).trans ?_
    rw [cell_cards, cards_mul, cards_le]
    rintro ⟨i,_|_⟩
    · simpa [f] using mem_cards f i.castSucc
    · simpa [f, pow_succ] using mem_cards f i.succ

abbrev PairBound (n : ℕ) :=
  {p : Fin (n+1) × Fin (n+1) // p.1.val + p.2.val ≤ n}

theorem cell_pair_pow_le (u v : X → ℂ) (n : ℕ) :
    (cell u ⊔ cell v) ^ n ≤
      cards (fun p : PairBound n => u ^ p.val.1.val * v ^ p.val.2.val) := by
  let f (m : ℕ) (p : PairBound m) := u ^ p.val.1.val * v ^ p.val.2.val
  have h (m i j) (e : i+j ≤ m) : u ^ i * v ^ j ∈ cards (f m) :=
    mem_cards (f m) ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), e⟩
  induction n with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa only [pow_zero, one_mul] using h 0 0 0 le_rfl
  | succ n ih =>
    rw [pow_succ]
    refine (mul_le_mul_left ih _).trans ?_
    rw [Submodule.mul_sup, cell_cards, cell_cards, cards_mul, cards_mul]
    apply sup_le
    · rw [cards_le]
      rintro ⟨⟨⟨i,j⟩,e⟩,_|_⟩
      · simpa using h (n+1) i j (Nat.le_succ_of_le e)
      · change i.val + j.val ≤ n at e
        change (u ^ i.val * v ^ j.val) * u ∈ _
        rw [mul_right_comm, ← pow_succ]
        exact h _ _ _ (by omega)
    · rw [cards_le]
      rintro ⟨⟨⟨i,j⟩,e⟩,_|_⟩
      · simpa using h (n+1) i j (Nat.le_succ_of_le e)
      · change i.val + j.val ≤ n at e
        change (u ^ i.val * v ^ j.val) * v ∈ _
        rw [mul_assoc, ← pow_succ]
        exact h _ _ _ (by omega)

end OAI.NumberTheory.RankCircuits.Spectral

end
end

-- OAI.NumberTheory.RankCircuits.Spectral.Fund

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectral

variable {K S I D N : Type*} [Field K]
    [Fintype S] [Fintype I] [Fintype D] [Fintype N]

def ReadsWith (φ : K →+* ℂ)
    (u : I → S → K) (d : D → S → K) (n : N → S → K) : Prop :=
  ∃ k : S → ℂ, (∀ p, k p ≠ 0) ∧
    k ∈ cards (fun r => φ ∘ d r) ∧ ∀ i, k * (φ ∘ u i) ∈ cards (fun j => φ ∘ n j)

variable {φ : K →+* ℂ} {u : I → S → K} {d : D → S → K} {n : N → S → K}

omit [Fintype S] [Fintype I] [Fintype D] in
theorem ReadsWith.of_below (h₀ : 1 ∈ cards (fun i => φ ∘ u i))
    (h : Below (cards (fun i => φ ∘ u i)) (cards (fun r => φ ∘ d r))) :
    ReadsWith φ u d d := by
  obtain ⟨k, hk, h⟩ := h
  exact ⟨k, hk, by simpa using h 1 h₀, fun i => h _ (mem_cards _ i)⟩

set_option maxHeartbeats 1600000 in
theorem ReadsWith.descend [NumberField K]
    (h : ReadsWith φ u d n) {H : ℝ} (hH : 1 ≤ H)
    (hS : Real.log (Fintype.card S) ≤ H)
    (hu : ∀ i p, ht (u i p) ≤ H)
    (hd : ∀ r p, ht (d r p) ≤ H)
    (hn : ∀ j p, ht (n j p) ≤ H) :
    let bill := ((Fintype.card D:ℝ) + Fintype.card I * Fintype.card N)^2 * (4*H)
    ∃ (a : D → K) (b : I → N → K),
      (∀ p, ∑ r, a r * d r p ≠ 0) ∧
      (∀ i p, (∑ r, a r * d r p) * u i p = ∑ j, b i j * n j p) ∧
      (∀ r, ht (a r) ≤ bill) ∧ (∀ i j, ht (b i j) ≤ bill) := by
  classical
  obtain ⟨k, hk, hk', hk''⟩ := h
  obtain ⟨a, ha⟩ := mem_cards_iff.mp hk'
  choose b hb using fun i => mem_cards_iff.mp (hk'' i)
  let x := Sum.elim a (Function.uncurry b)
  let A : I × S → D ⊕ (I × N) → K := fun (i,p) =>
    Sum.elim (fun r => d r p * u i p) (fun (i',j) => if i'=i then -(n j p) else 0)
  let W : S → D ⊕ (I × N) → K := fun p =>
    Sum.elim (fun r => d r p) (fun _ => 0)
  refine Exists.elim (Spectral.descend φ A W (H:=2*H) (by linarith) ?_ x ?_ ?_) ?_
  rotate_left 3
  · rintro y ⟨hz, hne, hty⟩ bill
    have bound c : ht (y c) ≤ bill := by
      apply (hty c).trans
      simp only [bill, Fintype.card_sum, Fintype.card_prod, Nat.cast_add, Nat.cast_mul]
      gcongr
      linarith
    refine ⟨fun r => y (.inl r), fun i j => y (.inr (i,j)), ?_, ?_,
      fun _ => bound _, fun _ _ => bound _⟩
    · intro p
      specialize hne p
      rw [dotProduct_comm] at hne
      simpa [W, dotProduct, Fintype.sum_sum_type] using hne
    · intro i p
      specialize hz (i,p)
      rw [dotProduct_comm] at hz
      rw [← sub_eq_zero]
      simpa [A, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
        ← mul_assoc, ← Finset.sum_mul, apply_ite, sub_eq_add_neg] using hz
  · rintro ⟨i,p⟩ (r|⟨i',j⟩)
    · exact (ht_mul_le _ _).trans (by linarith [hd r p, hu i p])
    · change ht (if _ then _ else _) ≤ _
      split
      · rw [ht_neg]
        linarith [hn j p]
      · rw [ht_zero]
        linarith
  · rintro ⟨i,p⟩
    specialize hb i p
    rw [dotProduct_comm]
    rw [Pi.mul_apply, ha p, ← sub_eq_zero] at hb
    simpa [A, x, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      ← mul_assoc, ← Finset.sum_mul, apply_ite, sub_eq_add_neg, Finset.sum_comm (f := fun x y ↦ if x = i then -(b x y * φ (n y p)) else 0)] using hb
  · intro p
    specialize hk p
    rw [dotProduct_comm]
    rw [ha p] at hk
    simpa [W, x, dotProduct, Fintype.sum_sum_type] using hk

end OAI.NumberTheory.RankCircuits.Spectral

end
end

-- OAI.NumberTheory.RankCircuits.Freeze.Cards
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC Square Spectral
open scoped Surf
variable {E:Env}
variable {I:Type} [Fintype I]
lemma Keys.deck {j:Job E} {u v:Board j→j.K} (d:I→Board j→j.K)
    (h:Below (cell (j.incl ∘ (u/v))) (cards (fun i=>j.incl ∘ d i)))
    {H:ℝ} (hH:1≤H) (hS:Real.log (Fintype.card (Board j))≤H)
    (hu: ∀ p,ht ((u/v) p)≤H) (hv: ∀ p,v p ≠ 0)
    (hd: ∀ i p,ht (d i p)≤H) :
    let toll:=((Fintype.card I:ℝ)+Fintype.card Unit*Fintype.card I)^2*(4*H)
    ∃ a b:I→j.K,
      (∀ i,ht (a i)≤toll)∧(∀ i,ht (b i)≤toll) ∧
      (∀ p,∑ i,a i*d i p ≠ 0) ∧
      ∀ p,u p*(∑ i,a i*d i p)=v p*(∑ i,b i*d i p):=by
  have r:ReadsWith j.incl (fun _:Unit=>u/v) d d:=by
    rw [below_cell] at h
    obtain ⟨k,hk,r,t⟩ :=h
    exact ⟨k,hk,r,fun _=>t⟩
  obtain ⟨a,b,n,x,f,g⟩ :=r.descend hH hS (fun _=>hu) hd hd
  refine ⟨a,b (),f,g (),n,fun p => ?_⟩
  rw [← x,Pi.div_apply]
  field_simp [hv p]
def Dealt (d:(Arr (fixed I) (Wave E))) (u v:Wave E):Prop:=
  (pred (ad (ad (ad (ad start (job E)) u) v) d) (by rintro ⟨⟨⟨⟨_,uJob⟩,u⟩,v⟩,d⟩;exact Below (cell (uJob.incl ∘ (u/v))) (cards (fun i=>uJob.incl ∘ d i))))
private def pile (s:Finset I) (d:(Arr (fixed I) (Wave E)))
    (a:(Arr (fixed I) ((field E).K))):Wave E:=
  (by refine (im (ad (ad (ad start (job E)) d) a) _).pick ?_;rintro ⟨⟨⟨_,uJob⟩,d⟩,a⟩;exact fun p => ∑ i ∈ s,a i*d i p)
omit [Fintype I] in
private lemma pile_eq (s:Finset I) (d:(Arr (fixed I) (Wave E)))
    (a:(Arr (fixed I) ((field E).K))) :
    pile s d a = ∑ i ∈ s,foam (a (std i))*d (std i):=by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty]
    refine (ask (ad (ad (ad start (job E)) d) a) _).use ?_;rintro ⟨⟨⟨_,uJob⟩,d⟩,a⟩;funext;simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,← ih]
    apply arr_ext;intro p
    rw [NF.row_add,NF.row_mul,foam,iconst_apply]
    refine (ask (ad (ad (ad (ad start (job E)) d) a) p) _).use ?_
    rintro ⟨⟨⟨⟨_,uJob⟩,d⟩,a⟩,p⟩
    exact Finset.sum_insert hi
lemma std_covers {α:Type*} [Finite α] (i:Hy α): ∃ x,std x=i:=by
  classical
  cases nonempty_fintype α
  suffices ∀ s:Finset α,(pred (ad start i) (by rintro ⟨_,i⟩;exact i ∈ s)) → ∃ x,std x=i from
    this Finset.univ (by refine (ask (ad start i) _).use ?_;rintro ⟨_,i⟩;simp)
  intro s
  induction s using Finset.induction with
  | empty =>
    intro h
    exfalso
    revert h;refine (ask (ad start i) _).use ?_;rintro ⟨_,i⟩ h
    simp at h
  | insert x s _ ih =>
    intro h
    have e:i=std x ∨ (pred (ad start i) (by rintro ⟨_,i⟩;exact i ∈ s)):=by revert h;refine (ask (ad start i) _).use ?_;rintro ⟨_,i⟩ h;simpa using h
    exact e.elim (fun j=>⟨_,j.symm⟩) ih
variable [Nonempty I] {d:(Arr (fixed I) (Wave E))} {u v:Wave E}
private lemma ceiling (hu:Thin u) (hv:Thin v) (hd: ∀ i,Thin (d (std i))) :
    ∃ H:(fixed ℝ),OAI.NumberTheory.RankCircuits.Growth.Grow (2) (H) (allot)∧1≤H∧hlog (groupOrder E)≤H ∧
      (∀ p,NF.weil ((u/v) p)≤H) ∧ ∀ i p,NF.weil (d i p)≤H:=by
  have mxw (t:Wave E): ∃ p,∀ q,NF.weil (t q)≤NF.weil (t p):=by
    refine (askM (ad (ad start (job E)) t) _).use ?_
    rintro ⟨⟨_,uJob⟩,t⟩;exact Finite.exists_max (fun p:Keys.Board uJob=>ht (t p))
  have f:=mxw (u/v)
  have g: ∃ i p,∀ k q,NF.weil (d k q)≤NF.weil (d i p):=by
    choose p hp using fun i:I=>mxw (d (std i))
    obtain ⟨i,hi⟩:=Finite.exists_max fun i:I=>NF.weil (d (std i) (p i))
    refine ⟨std i,p i,?_⟩
    intro k q
    obtain ⟨t,rfl⟩:=std_covers k
    exact (hp t q).trans (hi t)
  obtain ⟨p,f⟩ :=f
  obtain ⟨i,q,g⟩ :=g
  obtain ⟨i,rfl⟩ :=std_covers i
  have b:Light ((u/v) p):=by
    rw [NF.row_div];exact (hu.light p).div (hv.light p)
  refine ⟨max (max 1 _) (max _ _),?_,
    le_sup_of_le_left le_sup_left,le_sup_of_le_left le_sup_right,
    fun x=>(f x).trans (le_sup_of_le_right le_sup_left),
    fun k y=>(g k y).trans (le_sup_of_le_right le_sup_right)⟩
  have mx {x y:(fixed ℝ)} (a:Grow 2 x allot) (c:Grow 2 y allot) :
      Grow 2 (max x y) allot:=by rcases max_choice x y with e|e <;> rw [e] <;> assumption
  have w:pencilWidth≤allot:=le_mul_of_one_le_right (Q_pos _).le (qlow _)
  have f0:=(fee_size E).2.abs_lt
  rw [abs_of_nonneg (fee_size E).1,abs_of_pos (Q_pos _)] at f0
  have fg:hlog (groupOrder E)≤fee E:=by
    unfold fee
    linarith only [groupOrder_cost E,(apron_eq E watchN).1]
  exact mx (mx (bn zero_le_one ((qlow _).trans w)) (bn (groupOrder_cost E)
    (fg.trans (f0.le.trans ((Q_strictMono.monotone (by decide:211≤1000000000)).trans w)))))
    (mx b ((hd i).light q))
def ink (d:I→Wave E) (a:I→(field E).K):Wave E:=
  ∑ i,foam (a i)*d i
omit [Nonempty I] in
lemma Thin.ink {d:I→Wave E} {a:I→(field E).K}
    (hd: ∀ i,Thin (d i)) (ha: ∀ i,Light (a i)) :
    Thin (ink d a):=
  sum (fun i=>(salt (ha i)).mul (hd i)) _
private abbrev inc24 {Γ:Type*} {C:Context Γ} {X Y:Obj.{0}} {x:X} {a:Γ→Type}
    {h:Val C X a} (z:Image C Y):Image (extend C x h) Y:=⟨_,prev z.val⟩
private abbrev wav24 (E:Env):Image (ad start (job E)) (Wave E):=im _ _
private abbrev dat24 (E:Env) (I:Type):Image (ad start (job E)) (Arr (fixed I) (Wave E)):=im _ _
private abbrev vec24 (E:Env) (I:Type):Image (ad start (job E)) (Arr (fixed I) (field E).K):=im _ _
private abbrev sen24 (E:Env):Image (ad start (job E)) (Sensor E):=im _ _
private def up24 (u v:Wave E) (H:fixed ℝ):Prop:=
  pred (ad (ad (ad (ad start (job E)) u (wav24 E)) v (inc24 (wav24 E))) H ⟨_,constV⟩) (by
    rintro ⟨⟨⟨⟨_,J⟩,u⟩,v⟩,H⟩;exact ∀ p,ht (u p / v p)≤H)
private def down24 (d:Arr (fixed I) (Wave E)) (H:fixed ℝ):Prop:=
  pred (ad (ad (ad start (job E)) d (dat24 E I)) H ⟨_,constV⟩) (by
    rintro ⟨⟨⟨_,J⟩,d⟩,H⟩;exact ∀ i p,ht (d i p)≤H)
private def nz24 (u:Wave E):Prop:=
  pred (ad (ad start (job E)) u (wav24 E)) (by rintro ⟨⟨_,J⟩,u⟩;exact ∀ p,u p ≠ 0)
private lemma flat24 (u:Wave E) (h:Lit u):nz24 u:=by
  revert h;refine (askM (ad (ad start (job E)) u (wav24 E)) _).use ?_
  rintro ⟨⟨_,J⟩,u⟩ h;exact h
set_option maxHeartbeats 85000 in
private lemma two24 {H:fixed ℝ} (h:∀ p,NF.weil ((u/v) p)≤H):up24 u v H:=by
  simp only [NF.row_div] at h
  revert h;refine (askM (ad (ad (ad (ad start (job E)) u (wav24 E)) v (inc24 (wav24 E))) H ⟨_,constV⟩) _).use ?_
  rintro ⟨⟨⟨⟨_,J⟩,u⟩,v⟩,H⟩ h;exact h
set_option maxHeartbeats 85000 in
private lemma many24 {H:fixed ℝ} (h:∀ i p,NF.weil (d i p)≤H):down24 d H:=by
  revert h;refine (askM (ad (ad (ad start (job E)) d (dat24 E I)) H ⟨_,constV⟩) _).use ?_
  rintro ⟨⟨⟨_,J⟩,d⟩,H⟩ h;exact h
private def weight24 (a:Arr (fixed I) (field E).K) (T:fixed ℝ):Prop:=
 pred (ad (ad (ad start (job E)) a) T)
 (by rintro ⟨⟨⟨_,J⟩,a⟩,T⟩;exact ∀ i,ht (a i)≤T)
private lemma weighed24 {a:Arr (fixed I) (field E).K} {T:fixed ℝ}
 (h:weight24 (E:=E) a T) (i:fixed I):NF.weil (a i)≤T:=by
 revert h
 refine (askM (ad (ad (ad (ad start (job E)) a) T) i) _).use ?_
 rintro ⟨⟨⟨⟨_,J⟩,a⟩,T⟩,i⟩ h;exact h i
private def cross24 (u v x y:Wave E):Prop:=
 pred (ad (ad (ad (ad (ad start (job E)) u) v) x) y)
 (by rintro ⟨⟨⟨⟨⟨_,J⟩,u⟩,v⟩,x⟩,y⟩;exact ∀ p,u p*x p=v p*y p)
private lemma nonzero24 (u:Wave E) (h:nz24 u):Lit u:=by
 revert h;refine (askM (ad (ad start (job E)) u) _).use ?_
 rintro ⟨⟨_,J⟩,u⟩ h;exact h
set_option maxHeartbeats 460000 in
private lemma equal24 {x y:Wave E} (h:cross24 u v x y):u*x=v*y:=by
 apply arr_ext;intro p;rw [NF.row_mul,NF.row_mul];revert h
 refine (askM (ad (ad (ad (ad (ad (ad start (job E)) u) v) x) y) p) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨_,J⟩,u⟩,v⟩,x⟩,y⟩,p⟩ h;exact h p
private def fare24 (E:Env) (I:Type) [Fintype I] (H T:fixed ℝ):Prop:=
 pred (ad (ad (ad start (job E)) H) T) (by
  rintro ⟨⟨⟨_,J⟩,H⟩,T⟩
  exact 1≤H∧Real.log (Nat.card (Keys.Board J))≤H ∧
    T=((Fintype.card I:ℝ)+Fintype.card Unit*Fintype.card I)^2*(4*H))
private lemma payment24 (E:Env) (I:Type) [Fintype I] {H:fixed ℝ}
    (hp:1≤H) (hS:hlog (groupOrder E)≤H):
    fare24 E I H (std (((Fintype.card I:ℝ)+Fintype.card Unit*Fintype.card I)^2)*(4*H)):=by
  revert hp hS;refine (askM (ad (ad start (job E)) H) _).use ?_
  rintro ⟨⟨_,J⟩,H⟩ p q;exact ⟨p,q,rfl⟩
private lemma twice24 {Γ:Type*} {C:Context Γ} {X:Obj.{0}} (A:Image C X)
    (W:∀ t,A.ty t→A.ty t→Prop) {p:X→X→Prop}
    (h:∀ a b,Rel (extend (extend C a A.val) b (prev A.val)) (p a b)
      (fun t=>W t.1.1 t.1.2 t.2)):
    Rel C (∃ a b,p a b) (fun t=>∃ a b,W t a b):=
  someV (q:=fun t=>∃ b,W t.1 t.2 b) A.val fun a=>
    someV (q:=fun t=>W t.1.1 t.1.2 t.2) (prev A.val) fun b=>h a b
private def spec24 (J:Job E) (u v:Keys.Board J→J.K) (d:I→Keys.Board J→J.K)
    (T:ℝ) (a b:I→J.K):Prop:=
  (∀ i,ht (a i)≤T)∧(∀ i,ht (b i)≤T) ∧
  (∀ p,∑ i,a i*d i p≠0)∧(∀ p,∑ i,b i*d i p≠0) ∧
  ∀ p,u p*(∑ i,a i*d i p)=v p*(∑ i,b i*d i p)
set_option maxHeartbeats 160000 in
private lemma take24 {H T:fixed ℝ} (hs:fare24 E I H T)
    (hU:up24 u v H) (hD:down24 d H) (h:Dealt d u v) (hvL:nz24 v) (huL:nz24 u):
    ∃ a b:Arr (fixed I) (field E).K,weight24 (E:=E) a T∧weight24 (E:=E) b T ∧
      nz24 (pile Finset.univ d a)∧nz24 (pile Finset.univ d b) ∧
      cross24 u v (pile Finset.univ d a) (pile Finset.univ d b):=by
  revert hs hU hD h hvL huL
  refine (askM (ad (ad (ad (ad (ad (ad start (job E)) u (wav24 E)) v (inc24 (wav24 E))) d (inc24 (inc24 (dat24 E I)))) H ⟨_,constV⟩) T ⟨_,constV⟩) _ (by
    constructor
    apply impV
    · exact propV (pushV (pushV (pushV emptyV (prev (prev (prev here2)))) here1) here)
    apply impV
    · exact propV (pushV (pushV (pushV (pushV emptyV (prev (prev (prev here2)))) (prev (prev here2))) (prev here2)) here1)
    apply impV
    · exact propV (pushV (pushV (pushV emptyV (prev (prev (prev here2)))) here2) here1)
    apply impV
    · exact propV (pushV (pushV (pushV (pushV emptyV (prev (prev (prev here2)))) (prev (prev here2))) (prev here2)) here2)
    apply impV
    · exact propV (pushV (pushV emptyV (prev (prev (prev here2)))) (prev here2))
    apply impV
    · exact propV (pushV (pushV emptyV (prev (prev (prev here2)))) (prev (prev here2)))
    apply twice24 (inc24 (inc24 (inc24 (inc24 (inc24 (vec24 E I)))))) (fun t=>spec24 t.1.1.1.1.1.2 t.1.1.1.1.2 t.1.1.1.2 t.1.1.2 t.2)
    intro a b;apply laterV
    apply andV
    · exact propV (pushV (pushV (pushV emptyV (prev (prev (prev (prev (prev here2)))))) here1) here2)
    apply andV
    · exact propV (pushV (pushV (pushV emptyV (prev (prev (prev (prev (prev here2)))))) here) here2)
    apply andV
    · exact propV (pushV (pushV emptyV (prev (prev (prev (prev (prev here2)))))) (dataD (pushV (pushV (pushV emptyV (prev (prev (prev (prev (prev here2)))))) (prev (prev here2))) here1) rfl (HEq.refl _)))
    apply andV
    · exact propV (pushV (pushV emptyV (prev (prev (prev (prev (prev here2)))))) (dataD (pushV (pushV (pushV emptyV (prev (prev (prev (prev (prev here2)))))) (prev (prev here2))) here) rfl (HEq.refl _)))
    exact propV (pushV (pushV (pushV (pushV (pushV emptyV (prev (prev (prev (prev (prev here2)))))) (prev (prev (prev (prev here2))))) (prev (prev (prev here2)))) (dataD (pushV (pushV (pushV emptyV (prev (prev (prev (prev (prev here2)))))) (prev (prev here2))) here1) rfl (HEq.refl _))) (dataD (pushV (pushV (pushV emptyV (prev (prev (prev (prev (prev here2)))))) (prev (prev here2))) here) rfl (HEq.refl _)))
    all_goals rfl)).use ?_
  rintro ⟨⟨⟨⟨⟨⟨_,J⟩,u⟩,v⟩,d⟩,H⟩,T⟩ ⟨hp,hS,hT⟩ hU hD h hvL huL
  change T=((Fintype.card I:ℝ)+Fintype.card Unit*Fintype.card I)^2*(4*H) at hT
  subst T
  change Real.log (Nat.card (Keys.Board J))≤H at hS
  rw [Nat.card_eq_fintype_card] at hS
  obtain ⟨a,b,f,g,n,e⟩:=Keys.deck (u:=u) (v:=v) d h hp hS hU hvL hD
  refine ⟨a,b,f,g,n,?_,e⟩
  intro p h0
  exact mul_ne_zero (huL p) (n p) ((e p).trans (mul_eq_zero_of_right _ h0))
lemma Dealt.print
    (h:Dealt d u v) (hu:Buoy u) (hv:Buoy v) (hd: ∀ i,Thin (d (std i))) :
    ∃ a b:I→(field E).K,(∀ i,Light (a i))∧(∀ i,Light (b i)) ∧
      Buoy (ink (fun i=>d (std i)) a)∧Buoy (ink (fun i=>d (std i)) b) ∧
      u*ink (fun i=>d (std i)) a=v*ink (fun i=>d (std i)) b:=by
  obtain ⟨H,hm,hp,hS,hU,hD⟩ :=ceiling hu.thin hv.thin hd
  have hvL:=hv.lit
  have huL:=hu.lit
  let toll:=std (((Fintype.card I:ℝ)+Fintype.card Unit*Fintype.card I)^2)*(4*H)
  have m:OAI.NumberTheory.RankCircuits.Growth.Grow (2) (toll) (allot):=by
    unfold toll
    have f4:Bnd 2 4:=by simpa using smallNat 2 4
    simpa only [one_mul] using (grow_std (((Fintype.card I:ℝ) +
      Fintype.card Unit*Fintype.card I)^2)).mul (Grow.mul f4 hm)
  obtain ⟨a,b,wa,wb,na,nb,eq⟩:=take24 (payment24 E I hp hS) (two24 hU) (many24 hD) h (flat24 _ hvL) (flat24 _ huL)
  have f (i):NF.weil (a i)≤toll:=weighed24 wa i
  have g (i):NF.weil (b i)≤toll:=weighed24 wb i
  have n:=nonzero24 _ na
  have o:=nonzero24 _ nb
  have e:=equal24 eq
  have f' (i):Light (a (std i)):=(bn (NF.weil_nonneg _) (f (std i))).trans m
  have g' (i):Light (b (std i)):=(bn (NF.weil_nonneg _) (g (std i))).trans m
  rw [pile_eq] at n o
  rw [pile_eq,pile_eq] at e
  exact ⟨_,_,f',g',⟨Thin.ink hd f',n⟩,⟨Thin.ink hd g',o⟩,e⟩
end OAI.NumberTheory.RankCircuits.Igneous.Freeze
end
end

-- OAI.NumberTheory.RankCircuits.Freeze.Cut
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC Square Spectral
open scoped Surf
variable {E:Env}
abbrev Face (k:ℕ):=Fin (k+1) × Fin 2
abbrev Recto (k:ℕ):=Face k × Face k
namespace Keys
variable {j:Job E}
def duo (k:ℕ) (a b:Board j→j.K):=
  cell (j.incl ∘ a)^k*cell (j.incl ∘ b)
def Cuts (k:ℕ) (a b c d u v:Board j→j.K):Prop:=
  Below (cell (j.incl ∘ (u/v))) (duo k a b*duo k c d)
lemma cuts_unary {k:ℕ} {a b u v:Board j→j.K}
    (h:Below (cell (j.incl ∘ (u/v))) (duo k a b)) :
    Cuts k a b 1 1 u v:=by
  have e:cell (j.incl ∘ (1:Board j→j.K))=1:=by
    rw [show j.incl ∘ (1:Board j→j.K)=1 from funext fun _=>map_one _]
    apply le_antisymm
    · simp [cell,Submodule.span_le]
    · rw [Submodule.one_le];exact one_mem_cell _
  simpa only [Cuts,duo,e,one_pow,mul_one]
def page (k:ℕ) (a b:Board j→j.K) (i:Face k):=
  a^i.1.val*b^i.2.val
lemma duo_cards (k:ℕ) (a b:Board j→j.K) :
    duo k a b≤cards (fun i=>j.incl ∘ page k a b i):=by
  unfold duo
  rw [← pow_one (cell (j.incl ∘ b))]
  refine (mul_le_mul' (cell_pow_le _ _) (cell_pow_le _ _)).trans_eq ?_
  rw [cards_mul]
  congr 1
def pages (k:ℕ) (a b c d:Board j→j.K) (i:Recto k):=
  page k a b i.1*page k c d i.2
lemma Cuts.pages {k:ℕ} {a b c d u v:Board j→j.K} (h:Cuts k a b c d u v) :
    Below (cell (j.incl ∘ (u/v))) (cards (fun i=>j.incl ∘ pages k a b c d i)):=by
  refine Below.trans h (.of_le ((mul_le_mul' (duo_cards ..) (duo_cards ..)).trans_eq ?_))
  rw [cards_mul]
  congr 1
end Keys
def Cut (k:ℕ) (a b c d u v:Wave E):Prop:=
  (pred (ad (ad (ad (ad (ad (ad (ad start (job E)) a) b) c) d) u) v) (by rintro ⟨⟨⟨⟨⟨⟨⟨_,uJob⟩,a⟩,b⟩,c⟩,d⟩,u⟩,v⟩;exact Keys.Cuts (j:=uJob) k a b c d u v))
def paper (k:ℕ) (a b c d:Wave E):(Arr (fixed (Recto k)) (Wave E)):=
  (by refine (im (ad (ad (ad (ad (ad start (job E)) a) b) c) d) _).pick ?_;rintro ⟨⟨⟨⟨⟨_,uJob⟩,a⟩,b⟩,c⟩,d⟩;exact Keys.pages (j:=uJob) k a b c d)
variable {k:ℕ} {a b c d u v:Wave E}
lemma Cut.dealt (h:Cut k a b c d u v) :
    Dealt (paper k a b c d) u v:=by
  revert h;refine (ask (ad (ad (ad (ad (ad (ad (ad start (job E)) a) b) c) d) u) v) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨⟨_,uJob⟩,a⟩,b⟩,c⟩,d⟩,u⟩,v⟩ h
  exact h.pages
lemma paper_eq (i:Recto k) :
    paper k a b c d (std i) =
      (a ^ i.1.1.val*b ^ i.1.2.val)*(c ^ i.2.1.val*d ^ i.2.2.val):=by
  apply arr_ext;intro p
  simp only [NF.row_mul]
  refine (ask (ad (ad (ad (ad (ad (ad start (job E)) a) b) c) d) p) _).use ?_
  rintro ⟨⟨⟨⟨⟨⟨_,uJob⟩,a⟩,b⟩,c⟩,d⟩,p⟩;rfl
lemma paper_buoy (ha:Buoy a) (hb:Buoy b) (hc:Buoy c) (hd:Buoy d) (i:Recto k) :
    Buoy (paper k a b c d (std i)):=by
  rw [paper_eq]
  exact ((ha.pow _).mul (hb.pow _)).mul ((hc.pow _).mul (hd.pow _))
end OAI.NumberTheory.RankCircuits.Igneous.Freeze
end
end

-- OAI.NumberTheory.RankCircuits.Freeze.Reef
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC Square Arena
open scoped Surf
variable {E:Env}
variable {g:Scale} {A:Arena g} {V:A.Obj}
structure Reef (E:Env) (V:A.Obj) where
  act:Wave E→V.Aut
  thru:Wave E→V.Pt→V.Pt→g.R
  legal:Legal act
  one:act 1=1
  mul {u v}:Buoy u→Buoy v→act (u*v)=act u*act v
  cost {u}:Buoy u → ∀ X Y,thru u X Y=(act u X).owe Y 0
  zero (X Y):thru 0 X Y=0
  sum {u v}:Thin u→Thin v → ∀ X Y,thru (u+v) X Y≤thru u X Y+thru v X Y
  comp {u v}:Thin u→Thin v → ∀ X Y Z,thru (u*v) X Z≤thru v X Y+thru u Y Z
namespace Reef
variable (R:Reef E V) (X:V.Pt)
def spray (u v:Wave E):=(R.act u X).owe (R.act v X) 0
def splash (u:Wave E):=R.spray X u 1
lemma legal_spray:Legal R.spray:=by
  have ha:Legal R.act:=by cases R;assumption
  unfold spray
  apply legal_fun
  intro I x hx
  apply plot_fun
  intro J r u hu
  apply plot_fun
  intro K s v hv
  have ow:Legal (@Pt.owe g A V):=Pt.legal_owe.app (legal_all V)
  have xu:Plot (fun k=>R.act (u (s k)) (x (r (s k)))):=
    Plot.app (f:=fun k=>(R.act (u (s k))).toFun)
      (ha.map (hu.reindex s)).1.1 ((hx.reindex r).reindex s)
  have xv:Plot (fun k=>R.act (v k) (x (r (s k)))):=
    Plot.app (f:=fun k=>(R.act (v k)).toFun) (ha.map hv).1.1 ((hx.reindex r).reindex s)
  exact ((ow.map xu).app xv).app (legal_all (0:g.R)).plot
lemma legal_splash:Legal R.splash:=by
  unfold splash
  apply legal_fun
  intro I x hx
  apply plot_fun
  intro J r u hu
  exact ((R.legal_spray.map (hx.reindex r)).app hu).app (legal_all (1:Wave E)).plot
variable (u v w:Wave E)
lemma spray_nonneg:0≤R.spray X u v:=Pt.owe_nonneg ..
lemma spray_comm:R.spray X u v=R.spray X v u:=by
  apply sub_eq_zero.mp
  unfold spray
  simpa using (R.act u X).owe_neg (R.act v X) 0
lemma spray_self:R.spray X u u=0:=by simp [spray]
lemma triangle:R.spray X u w≤R.spray X u v+R.spray X v w:=
  by simpa [spray] using Pt.owe_triangle (R.act u X) (R.act v X) (R.act w X) 0 0
lemma splash_eq:R.splash X u=(R.act u X).owe X 0:=by simp [splash,spray,R.one]
lemma splash_nonneg:0≤R.splash X u:=R.spray_nonneg ..
lemma splash_one:R.splash X 1=0:=R.spray_self ..
lemma d₁_eq:(R.act u X).d₁ (R.act v X)=2*R.spray X u v:=by
  change R.spray X _ _+R.spray X _ _=_
  rw [R.spray_comm _ v,two_mul]
variable {u v w}
lemma cancel (hw:Buoy w) (hu:Buoy u) (hv:Buoy v) :
    R.spray X (w*u) (w*v)=R.spray X u v:=by
  unfold spray;rw [R.mul hw hu,R.mul hw hv,Obj.Iso.mul_apply,Obj.Iso.mul_apply,Obj.Iso.owe]
lemma replace {a b} (hu:Buoy u) (hv:Buoy v) (ha:Buoy a) (hb:Buoy b)
    (e:u*a=v*b) :
    R.spray X u v=R.spray X b a:=by
  rw [← R.cancel X ha hu hv,mul_comm a u,e,mul_comm a v,R.cancel X hv hb ha]
lemma spray_mul {a b} (hu:Buoy u) (hv:Buoy v) (ha:Buoy a) (hb:Buoy b) :
    R.spray X (u*v) (a*b)≤R.spray X u a+R.spray X v b:=by
  refine (R.triangle X _ (a*v) _).trans_eq ?_
  rw [R.cancel X ha hv hb,mul_comm a v,mul_comm u v,R.cancel X hv hu ha]
lemma splash_mul (hu:Buoy u) (hv:Buoy v) :
    R.splash X (u*v)≤R.splash X u+R.splash X v:=by
  unfold splash
  simpa using R.spray_mul X hu hv .one .one
lemma spray_prod {I:Type*} {f g:I→Wave E} (hf: ∀ i,Buoy (f i)) (hg: ∀ i,Buoy (g i))
    (s:Finset I) :
    R.spray X (∏ i ∈ s,f i) (∏ i ∈ s,g i) ≤ ∑ i ∈ s,R.spray X (f i) (g i):=by
  classical
  induction s using Finset.induction with
  | empty=>simp [spray_self]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi,Finset.prod_insert hi]
    exact (R.spray_mul X (hf _) (.prod hf _) (hg _) (.prod hg _)).trans (add_le_add le_rfl ih)
lemma pow (hu:Buoy u) (n:ℕ):R.act (u^n)=(R.act u)^n:=by
  induction n with
  | zero=>simpa using R.one
  | succ n ih=>rw [pow_succ,R.mul (hu.pow _) hu,ih,pow_succ]
lemma splash_pow (hu:Buoy u) (n:ℕ):R.splash X (u^n)≤n*R.splash X u:=by
  induction n with
  | zero=>simp [splash_one]
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact (R.splash_mul X (hu.pow _) hu).trans (add_le_add ih le_rfl)
lemma thru_self (hu:Buoy u):R.thru u X X=R.splash X u:=by
  rw [R.cost hu,splash_eq]
lemma thru_sum {I:Type*} {f:I→Wave E} (hf: ∀ i,Thin (f i)) (s:Finset I) (Y) :
    R.thru (∑ i ∈ s,f i) X Y ≤ ∑ i ∈ s,R.thru (f i) X Y:=by
  classical
  induction s using Finset.induction with
  | empty=>simp [R.zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (R.sum (hf _) (.sum hf _) X Y).trans (add_le_add le_rfl ih)
def Calm (δ:g.R):=
  ∀ a,Light a→R.thru (foam a) X X≤δ
lemma Calm.nonneg {R:Reef E V} {X} {δ:g.R} (h:R.Calm X δ):0≤δ:=by
  simpa [foam_zero,R.zero] using h 0 .zero
lemma calm_iff {δ:g.R}:R.Calm X δ ↔
    ∀ a,Light a→a ≠ 0→R.splash X (foam a)≤δ:=by
  constructor
  · intro h a l n
    rw [← R.thru_self X (.salt l n)]
    exact h a l
  · intro h a l
    by_cases n:a=0
    · rw [n,foam_zero,R.zero]
      have nz:(1:(field E).K) ≠ 0:=by refine (ask (ad start (job E)) _).use ?_;rintro ⟨_,uJob⟩;exact one_ne_zero
      simpa [foam_one,splash_one] using h 1 .one nz
    rw [R.thru_self X (.salt l n)]
    exact h _ l n
lemma spray_le_of_scalar {δ:g.R} (h:R.Calm X δ) (hu:Buoy u) (hv:Buoy v)
    (e: ∃ b:(field E).K,u=v*foam b) :
    R.spray X u v≤δ:=by
  obtain ⟨b,e⟩ :=e
  have up:=hu.lit 0;have vp:=hv.lit 0
  have eb:b=u 0 / v 0:=by
    rw [e,NF.row_mul,foam,iconst_apply]
    revert vp;refine (ask (ad (ad (ad start (job E)) v) b) _).use ?_;rintro ⟨⟨⟨_,uJob⟩,v⟩,b⟩ vp
    field_simp
  have nz:b ≠ 0:=by rw [eb];revert up vp;refine (ask (ad (ad (ad start (job E)) u) v) _).use ?_;rintro ⟨⟨⟨_,uJob⟩,u⟩,v⟩ up vp;exact div_ne_zero up vp
  have l:Light b:=by rw [eb];exact (hu.thin.light _).div (hv.thin.light _)
  rw [R.replace X hu hv .one (.salt l nz) ((mul_one _).trans e)]
  exact (R.calm_iff X).mp h _ l nz
end Reef
end OAI.NumberTheory.RankCircuits.Igneous.Freeze
end
end

-- OAI.NumberTheory.RankCircuits.Freeze.Erosion
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC Square Arena
open scoped Surf
variable {E:Env}
variable {g:Scale} {A:Arena g} {V:A.Obj}
namespace Reef
private lemma expand (X:V.Pt) (T:V.Aut) (k:ℕ) :
    ∃ Z:V.Pt,Z.tr - X.tr≤k*(T X).owe X 0 ∧ ∀ i≤k,(T^i) X≤Z:=by
  induction k with
  | zero=>exact ⟨X,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨Z,p,h⟩ :=ih
    refine ⟨X ⊔ T Z,?_,?_⟩
    · have le:T X≤T Z:=by simpa using h 0 (Nat.zero_le k)
      have r:=X.owe_antitone _ _ le 0
      have e:=X.owe_neg (T X) 0
      rw [neg_zero,T.tr] at e
      rw [Pt.owe_eq] at r
      rw [Nat.cast_succ,add_mul]
      simp at r
      linarith
    · rintro (_|i) h'
      · simp
      rw [pow_succ',Obj.Iso.mul_apply]
      exact le_sup_of_le_right ((T.le_iff ..).mpr (h i (by omega)))
private lemma erode (X:V.Pt) (T:V.Aut) :
    ∃ W:V.Pt,X.owe W 0=(T X).owe X 0 ∧ ∀ i≤1,(T^i) W≤X:=by
  let Y:=T⁻¹ X
  refine ⟨X ⊓ Y,?_,?_⟩
  · have e:X.owe (X ⊓ Y) 0=X.owe Y 0:=by
      rw [Pt.owe_eq,Pt.owe_eq,Pt.shift_zero,sup_inf_self]
      linarith only [X.tr_inf_add_tr_sup Y]
    simpa [Y] using e.trans (T.owe X Y 0).symm
  · intro i h
    interval_cases i
    · simp
    · simp [T.map_inf,Y]
variable (R:Reef E V) (X:V.Pt) {k:ℕ} {a b c d u v:Wave E} {δ:g.R}
private lemma arm (ha:Buoy a)
    {W Z:V.Pt} (h:(R.act a) W≤Z) :
    R.thru a W Z=0:=by
  rw [R.cost ha,Pt.owe_eq_zero,Pt.shift_zero]
  exact h
private lemma flank (ha:Buoy a) (hb:Buoy b) (hc:Buoy c) (hd:Buoy d)
    (h:R.Calm X δ) {W Z:V.Pt}
    (hw: ∀ i≤1,((R.act b)^i) W≤X) (hz: ∀ i≤k,((R.act a)^i) X≤Z)
    (m:Recto k) {x} (hx:Light x) :
    R.thru (foam x*paper k a b c d (std m)) W Z ≤
      δ+(k*R.splash X c+R.splash X d):=by
  rcases m with ⟨⟨⟨i,hi⟩,⟨j,hj⟩⟩,⟨⟨r,hr⟩,⟨s,hs⟩⟩⟩
  rw [paper_eq]
  change R.thru (foam x*((a^i*b^j)*(c^r*d^s))) W Z≤_
  let m:=c^r*d^s
  let e:=foam x*m
  rw [show foam x*((a^i*b^j)*m)=a^i*(e*b^j) by unfold e;ac_rfl]
  have mB:Buoy m:=(hc.pow _).mul (hd.pow _)
  have eT:Thin e:=(Thin.salt hx).mul mB.thin
  have aB:=ha.pow i
  have bB:=hb.pow j
  apply (R.comp aB.thin (eT.mul bB.thin) W X Z).trans
  rw [R.arm aB (by rw [R.pow ha];exact hz i (by omega)),add_zero]
  apply (R.comp eT bB.thin W X X).trans
  rw [R.arm bB (by rw [R.pow hb];exact hw j (by omega)),zero_add]
  apply (R.comp (.salt hx) mB.thin X X X).trans
  rw [add_comm,R.thru_self X mB]
  refine add_le_add (h x hx) ((R.splash_mul X (hc.pow r) (hd.pow s)).trans ?_)
  apply add_le_add ((R.splash_pow X hc r).trans _) ((R.splash_pow X hd s).trans _)
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ hr) (R.splash_nonneg ..)
  · exact mul_le_of_le_one_left (R.splash_nonneg ..) (by exact_mod_cast Nat.le_of_lt_succ hs)
private lemma side (ha:Buoy a) (hb:Buoy b) (hc:Buoy c) (hd:Buoy d)
    (h:R.Calm X δ) {Z:V.Pt} (hz: ∀ i≤k,((R.act a)^i) X≤Z)
    {f:Recto k→(field E).K} (hf: ∀ i,Light (f i))
    (bf:Buoy (ink (fun i=>paper k a b c d (std i)) f)) :
    (R.act (ink (fun i=>paper k a b c d (std i)) f) X).owe Z 0 ≤
      R.splash X b+Fintype.card (Recto k) *
        (δ+(k*R.splash X c+R.splash X d)):=by
  obtain ⟨W,p,hw⟩ :=erode X (R.act b)
  rw [← R.cost bf,← mul_one (ink _ _)]
  apply (R.comp bf.thin .one X W Z).trans
  rw [R.cost .one,R.one,Obj.Iso.one_apply,p,splash_eq]
  refine add_le_add le_rfl ((R.thru_sum W (fun i=>(Thin.salt (hf i)).mul
    (paper_buoy ha hb hc hd i).thin) _ Z).trans ?_)
  simpa only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ] using Finset.sum_le_sum (s:=Finset.univ)
    (fun i _=>R.flank X ha hb hc hd h hw hz i (hf i))
private lemma spray_bound (u v:Wave E) (Z:V.Pt) :
    R.spray X u v≤Z.tr-X.tr +
      ((R.act u X).owe Z 0+(R.act v X).owe Z 0):=by
  have t:=Pt.owe_triangle (R.act u X) Z (R.act v X) 0 0
  have e:=Z.owe_neg (R.act v X) 0
  rw [Obj.Iso.tr,neg_zero] at e
  rw [zero_add] at t
  unfold spray;linarith
lemma cut_bound (ha:Buoy a) (hb:Buoy b) (hc:Buoy c) (hd:Buoy d)
    (h:R.Calm X δ) (hu:Buoy u) (hv:Buoy v) (cut:Cut k a b c d u v) :
    R.spray X u v≤k*R.splash X a+2 *
      (R.splash X b+Fintype.card (Recto k) *
        (δ+(k*R.splash X c+R.splash X d))):=by
  obtain ⟨f,g,hf,hg,bf,bg,e⟩ :=cut.dealt.print hu hv
    (fun i=>(paper_buoy ha hb hc hd i).thin)
  obtain ⟨Z,p,hz⟩ :=expand X (R.act a) k
  rw [← R.splash_eq] at p
  rw [R.replace X hu hv bf bg e,two_mul]
  exact (R.spray_bound X _ _ Z).trans (add_le_add p (add_le_add
    (R.side X ha hb hc hd h hz hg bg)
    (R.side X ha hb hc hd h hz hf bf)))
lemma cut_bound_unary (ha:Buoy a) (hb:Buoy b)
    (h:R.Calm X δ) (hu:Buoy u) (hv:Buoy v) (cut:Cut k a b 1 1 u v) :
    R.spray X u v≤k*R.splash X a+2 *
      (R.splash X b+Fintype.card (Recto k)*δ):=by
  simpa [splash_one] using R.cut_bound X ha hb .one .one h hu hv cut
end Reef
end OAI.NumberTheory.RankCircuits.Igneous.Freeze
end
end

-- OAI.NumberTheory.RankCircuits.SPD.Basic
-- Provided by ClosureDotPort02.SPDBasic via part 1.
-- OAI.NumberTheory.RankCircuits.SPD.Chord
-- Provided by ClosureDotPort02.SPDChord via part 1.
-- OAI.NumberTheory.RankCircuits.SPD.Block
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SPD
open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

variable {m : Type*} [Fintype m] [DecidableEq m]

section
variable {R : Type*} [Ring R]

def glBlock (g : GL n R) (h : GL m R) : GL (n ⊕ m) R where
  val := fromBlocks g.val 0 0 h.val
  inv := fromBlocks g⁻¹.val 0 0 h⁻¹.val
  val_inv := by simp [fromBlocks_multiply]
  inv_val := by simp [fromBlocks_multiply]

theorem val_glBlock (g : GL n R) (h : GL m R) :
    (glBlock g h).val = fromBlocks g.val 0 0 h.val := rfl

theorem inv_glBlock (g : GL n R) (h : GL m R) :
    (glBlock g h)⁻¹ = glBlock g⁻¹ h⁻¹ := Units.ext rfl

def upperGL (X : Matrix n m R) : GL (n ⊕ m) R where
  val := fromBlocks 1 X 0 1
  inv := fromBlocks 1 (-X) 0 1
  val_inv := by simp [fromBlocks_multiply]
  inv_val := by simp [fromBlocks_multiply]

theorem val_upperGL (X : Matrix n m R) :
    (upperGL X).val = fromBlocks 1 X 0 1 := rfl

theorem upperGL_add (X Y : Matrix n m R) :
    upperGL (X + Y) = upperGL X * upperGL Y :=
  Units.ext (by simp [val_upperGL, fromBlocks_multiply, add_comm])

@[simp] theorem upperGL_zero : upperGL (0 : Matrix n m R) = 1 :=
  Units.ext (by simp [val_upperGL])

theorem inv_upperGL (X : Matrix n m R) : (upperGL X)⁻¹ = upperGL (-X) := Units.ext rfl

theorem upperGL_glBlock (X : Matrix n m R) (g : GL n R) (h : GL m R) :
    upperGL X * glBlock g h = glBlock g h * upperGL (g⁻¹.val * X * h.val) := by
  apply Units.ext
  simp [val_upperGL, val_glBlock, fromBlocks_multiply, ← Matrix.mul_assoc]

def lowerGL (X : Matrix m n R) : GL (n ⊕ m) R where
  val := fromBlocks 1 0 X 1
  inv := fromBlocks 1 0 (-X) 1
  val_inv := by simp [fromBlocks_multiply]
  inv_val := by simp [fromBlocks_multiply]

theorem val_lowerGL (X : Matrix m n R) :
    (lowerGL X).val = fromBlocks 1 0 X 1 := rfl

def glReindex (e : n ≃ m) : GL n R ≃* GL m R :=
  Units.mapEquiv (reindexRingEquiv R e).toMulEquiv

theorem val_glReindex (e : n ≃ m) (g : GL n R) :
    (glReindex e g).val = g.val.submatrix e.symm e.symm := rfl
end

/-! ## Principal submatrices; equivalences -/
section

omit [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

def restrict (p : SPD n) (e : m ↪ n) : SPD m :=
  ⟨p.mat.submatrix e e, p.posDef.submatrix e.injective⟩

theorem mat_restrict (p : SPD n) (e : m ↪ n) :
    (p.restrict e).mat = p.mat.submatrix e e := rfl

def relabel (p : SPD n) (e : n ≃ m) : SPD m := p.restrict e.symm.toEmbedding

theorem mat_relabel (p : SPD n) (e : n ≃ m) :
    (p.relabel e).mat = p.mat.submatrix e.symm e.symm := rfl

@[simp] theorem relabel_symm (p : SPD n) (e : n ≃ m) : (p.relabel e).relabel e.symm = p := by
  apply SPD.ext; ext; simp [mat_relabel]
end

section
variable (p q : SPD n) (e : n ≃ m)

omit [DecidableEq n] [DecidableEq m] in
theorem eval_relabel (x : m → ℝ) : (p.relabel e).eval x = p.eval (x ∘ e) := by
  rw [eval, eval, mat_relabel, submatrix_mulVec_equiv, e.symm_symm]
  unfold dotProduct
  rw [← e.sum_comp]
  simp

theorem relabel_pull (g : GL n ℝ) :
    (p.pull g).relabel e = (p.relabel e).pull (glReindex e g) := by
  apply ext_eval
  intro x
  rw [eval_relabel, eval_pull, eval_pull, eval_relabel, val_glReindex, submatrix_mulVec_equiv]
  simp [Function.comp_def]

theorem gl_relabel : (p.relabel e).gl = glReindex e p.gl := Units.ext rfl

theorem inv_relabel : (p.relabel e)⁻¹ = p⁻¹.relabel e :=
  gl_injective (by simp [gl_relabel])

omit [Fintype n] [Fintype m] in
theorem relabel_diagE (a : n → ℝ) : (diagE a).relabel e = diagE (a ∘ e.symm) := by
  apply SPD.ext; ext; simp [mat_relabel, mat_diagE, diagonal_apply]

theorem relabel_flat (g : GL n ℝ) (a : n → ℝ) :
    (flat g a).relabel e = flat (glReindex e g) (a ∘ e.symm) := by
  rw [flat, flat, relabel_pull, relabel_diagE]

theorem logdet_relabel : (p.relabel e).logdet = p.logdet := by
  simp [logdet, mat_relabel]

theorem chord_relabel (t : ℝ) :
    (p.relabel e).chord (q.relabel e) t = (p.chord q t).relabel e := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  simp only [relabel_flat, chord_flat]
  rfl

theorem dsq_relabel :
    (p.relabel e).dsq (q.relabel e) = p.dsq q := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  rw [relabel_flat, relabel_flat, dsq_flat, dsq_flat, ← e.sum_comp]
  simp
end

/-! ## Orthogonal blocks -/
variable (p : SPD n) (q : SPD m)

def block : SPD (n ⊕ m) := by
  refine ⟨fromBlocks p.mat 0 0 q.mat, ?_⟩
  obtain ⟨g,rfl⟩ := exists_pull_one p
  obtain ⟨h,rfl⟩ := exists_pull_one q
  simpa [mat_pull, val_glBlock, fromBlocks_transpose, fromBlocks_multiply] using
    ((1 : SPD (n ⊕ m)).pull (glBlock g h)).posDef

theorem mat_block : (p.block q).mat = fromBlocks p.mat 0 0 q.mat := rfl

theorem gl_block : (p.block q).gl = glBlock p.gl q.gl := Units.ext rfl

theorem inv_block : (p.block q)⁻¹ = p⁻¹.block q⁻¹ :=
  gl_injective (by simp [gl_block, inv_glBlock])

@[simp] theorem block_one : (1 : SPD n).block (1 : SPD m) = 1 :=
  SPD.ext (by simp [mat_block])

theorem eval_block (x : n → ℝ) (y : m → ℝ) :
    (p.block q).eval (Sum.elim x y) = p.eval x + q.eval y := by
  simp [eval, mat_block, fromBlocks_mulVec, dotProduct, Function.comp_def]

theorem pull_block (g : GL n ℝ) (h : GL m ℝ) :
    (p.block q).pull (glBlock g h) = (p.pull g).block (q.pull h) :=
  SPD.ext (by simp [mat_block, mat_pull, val_glBlock, fromBlocks_transpose, fromBlocks_multiply])

theorem block_diagE (a : n → ℝ) (b : m → ℝ) :
    (diagE a).block (diagE b) = diagE (Sum.elim a b) := by
  apply SPD.ext
  simp only [mat_block, mat_diagE, fromBlocks_diagonal]
  congr 1; ext (_|_) <;> rfl

theorem block_flat (g : GL n ℝ) (h : GL m ℝ) (a : n → ℝ) (b : m → ℝ) :
    (flat g a).block (flat h b) = flat (glBlock g h) (Sum.elim a b) := by
  unfold flat; rw [← pull_block, block_diagE]

theorem chord_block (p' : SPD n) (q' : SPD m) (t : ℝ) :
    (p.block q).chord (p'.block q') t = (p.chord p' t).block (q.chord q' t) := by
  obtain ⟨g,a,a',rfl,rfl⟩ := exists_flat p p'
  obtain ⟨h,b,b',rfl,rfl⟩ := exists_flat q q'
  simp only [block_flat, chord_flat]
  congr 1
  ext (_|_) <;> rfl

theorem dsq_block (p' : SPD n) (q' : SPD m) :
    (p.block q).dsq (p'.block q') = p.dsq p' + q.dsq q' := by
  obtain ⟨g,a,a',rfl,rfl⟩ := exists_flat p p'
  obtain ⟨h,b,b',rfl,rfl⟩ := exists_flat q q'
  simp [block_flat, dsq_flat]

theorem logdet_block : (p.block q).logdet = p.logdet + q.logdet := by
  unfold logdet
  rw [mat_block, det_fromBlocks_zero₂₁, Real.log_mul p.det_pos.ne' q.det_pos.ne']

/-! ## Upper block coordinates -/
variable (E : SPD (n ⊕ m))

section
omit [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

def first : SPD n := E.restrict .inl
def second : SPD m := E.restrict .inr

theorem mat_first : E.first.mat = E.mat.toBlocks₁₁ := rfl
theorem mat_second : E.second.mat = E.mat.toBlocks₂₂ := rfl

theorem mat_blocks :
    fromBlocks E.first.mat E.mat.toBlocks₁₂ E.mat.toBlocks₁₂ᵀ E.second.mat = E.mat := by
  have e : E.mat.toBlocks₁₂ᵀ = E.mat.toBlocks₂₁ :=
    Matrix.ext fun _ _ => E.symm ..
  rw [e]
  exact E.mat.fromBlocks_toBlocks
end

omit [DecidableEq n] [DecidableEq m] in
theorem eval_first (x : n → ℝ) : E.first.eval x = E.eval (Sum.elim x 0) := by
  simp [eval, dotProduct, mulVec, first, mat_restrict]

omit [DecidableEq n] [DecidableEq m] in
theorem eval_second (y : m → ℝ) : E.second.eval y = E.eval (Sum.elim 0 y) := by
  simp [eval, dotProduct, mulVec, second, mat_restrict]

variable (C : Matrix n m ℝ)

def upper : SPD (n ⊕ m) := (p.block q).pull (upperGL C)

theorem eval_upper (x : n → ℝ) (y : m → ℝ) :
    (p.upper q C).eval (Sum.elim x y) = p.eval (x + C *ᵥ y) + q.eval y := by
  simp [upper, eval_pull, val_upperGL, fromBlocks_mulVec, eval_block, Function.comp_def]

theorem eval_upper_inv (x : n → ℝ) (y : m → ℝ) :
    (p.upper q C)⁻¹.eval (Sum.elim x y) = p⁻¹.eval x + q⁻¹.eval (y - Cᵀ *ᵥ x) := by
  rw [upper, inv_pull, inv_block, eval_pull, val_star, inv_upperGL, val_upperGL]
  simp [fromBlocks_transpose, fromBlocks_mulVec, Function.comp_def, eval_block,
    neg_mulVec, sub_eq_add_neg, add_comm]

@[simp] theorem first_upper : (p.upper q C).first = p :=
  ext_eval fun x => by simp [eval_first, eval_upper]

@[simp] theorem second_upper_inv : (p.upper q C)⁻¹.second = q⁻¹ :=
  ext_eval fun y => by simp [eval_second, eval_upper_inv]

theorem pull_upper_upper (D : Matrix n m ℝ) :
    (p.upper q C).pull (upperGL D) = p.upper q (C+D) := by
  rw [upper, upper, pull_pull, upperGL_add]

theorem pull_upper_block (g : GL n ℝ) (h : GL m ℝ) :
    (p.upper q C).pull (glBlock g h) =
      (p.pull g).upper (q.pull h) (g⁻¹.val * C * h.val) := by
  rw [upper, upper, pull_pull, upperGL_glBlock, ← pull_pull, pull_block]

theorem mat_upper :
    (p.upper q C).mat = fromBlocks p.mat (p.mat * C) (Cᵀ * p.mat) (Cᵀ * p.mat * C + q.mat) := by
  simp [upper, mat_pull, mat_block, val_upperGL, fromBlocks_transpose, fromBlocks_multiply]

theorem exists_upper : ∃ p q C, E = upper p q C := by
  let C := E.first.gl⁻¹.val * E.mat.toBlocks₁₂
  have e : E.first.mat * C = E.mat.toBlocks₁₂ := by
    unfold C
    rw [← val_gl, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  let F := E.pull (upperGL C)⁻¹
  have off : F.mat.toBlocks₁₂ = 0 := by
    unfold F
    rw [mat_pull, inv_upperGL, val_upperGL]
    conv_lhs => arg 1; lhs; rhs; rw [← E.mat_blocks]
    simp [fromBlocks_transpose, fromBlocks_multiply, e]
  have block_eq : F.first.block F.second = F := by
    apply SPD.ext
    simpa [off, mat_block] using F.mat_blocks
  exact ⟨F.first, F.second, C, by rw [upper, block_eq, inv_pull_cancel]⟩

end OAI.NumberTheory.RankCircuits.SPD
end
end
-- OAI.NumberTheory.RankCircuits.Frames.Cast
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Frames
open SPD Matrix

variable {m n : Type*}

def zv (x : n → ℤ) : n → ℝ := fun i => (x i : ℝ)

@[simp] theorem zv_apply (x : n → ℤ) (i : n) : zv x i = (x i : ℝ) := rfl

@[simp] theorem zv_zero : zv (0 : n → ℤ) = 0 := by ext; simp

@[simp] theorem zv_add (x y : n → ℤ) : zv (x+y) = zv x + zv y := by ext; simp
@[simp] theorem zv_sub (x y : n → ℤ) : zv (x-y) = zv x - zv y := by ext; simp
@[simp] theorem zv_neg (x : n → ℤ) : zv (-x) = -zv x := by ext; simp

@[simp] theorem zv_zsmul (a : ℤ) (x : n → ℤ) :
    zv (a • x) = (a : ℝ) • zv x := by ext; simp

@[simp] theorem zv_nsmul (a : ℕ) (x : n → ℤ) :
    zv (a • x) = (a : ℝ) • zv x := by ext; simp

theorem zv_injective : Function.Injective (zv (n := n)) := by
  intro x y h
  ext i
  simpa using congrFun h i

@[simp] theorem zv_eq_zero (x : n → ℤ) : zv x = 0 ↔ x = 0 :=
  by rw [← zv_zero, zv_injective.eq_iff]

theorem dot_zv [Fintype n] (x y : n → ℤ) : zv x ⬝ᵥ zv y = ((x ⬝ᵥ y : ℤ) : ℝ) := by
  simp [dotProduct]

@[simp] theorem zv_elim (x : n → ℤ) (y : m → ℤ) :
    zv (Sum.elim x y) = Sum.elim (zv x) (zv y) := by ext (_|_) <;> rfl

def zm (A : Matrix n m ℤ) : Matrix n m ℝ := A.map (Int.castRingHom ℝ)

@[simp] theorem zm_apply (A : Matrix n m ℤ) (i : n) (j : m) :
    zm A i j = (A i j : ℝ) := rfl

theorem zm_injective : Function.Injective (zm (n := n) (m := m)) := by
  intro X Y h
  ext i j
  have : (X i j : ℝ) = _ := congr($h i j)
  simpa using this

theorem zm_vecMulVec (x : n → ℤ) (y : m → ℤ) :
    zm (vecMulVec x y) = vecMulVec (zv x) (zv y) := by
  ext; simp [vecMulVec]

theorem zv_mulVec [Fintype m] (A : Matrix n m ℤ) (x : m → ℤ) :
    zv (A *ᵥ x) = zm A *ᵥ zv x := by
  ext; simp [mulVec, dotProduct]

variable [Fintype n] [DecidableEq n]

def zg : GL n ℤ →* GL n ℝ :=
  GeneralLinearGroup.map (Int.castRingHom ℝ)

theorem val_zg (g : GL n ℤ) : (zg g).val = zm g.val := rfl

theorem zg_injective : Function.Injective (zg (n := n)) := by
  intro g h e
  exact Units.ext (zm_injective congr(($e).val))

theorem zg_star (g : GL n ℤ) : zg (star g) = star (zg g) := by
  apply Units.ext
  rw [val_star, val_zg, val_zg, Units.coe_star, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial]
  rfl

theorem det_zg (g : GL n ℤ) : |(zg g).val.det| = 1 := by
  have hx : (zg g).val.det = (g.val.det : ℝ) :=
    (RingHom.map_det (Int.castRingHom ℝ) g.val).symm
  rw [hx]
  exact abs_unit_intCast (GeneralLinearGroup.det g)

variable [Fintype m] [DecidableEq m]

theorem zg_glReindex (e : n ≃ m) (g : GL n ℤ) :
    zg (glReindex e g) = glReindex e (zg g) := Units.ext rfl

theorem zg_glBlock (g : GL n ℤ) (h : GL m ℤ) :
    zg (glBlock g h) = glBlock (zg g) (zg h) := by
  apply Units.ext
  simp [val_zg, val_glBlock, zm, fromBlocks_map]

theorem zg_upperGL (C : Matrix n m ℤ) : zg (upperGL C) = upperGL (zm C) := by
  apply Units.ext
  simp [val_zg, val_upperGL, zm, fromBlocks_map]

theorem zg_lowerGL (C : Matrix m n ℤ) : zg (lowerGL C) = lowerGL (zm C) := by
  apply Units.ext
  simp [val_zg, val_lowerGL, zm, fromBlocks_map]

open Topology

omit [Fintype n] [DecidableEq n] in
theorem closedEmbedding_zv : IsClosedEmbedding (zv (n := n)) :=
  IsClosedEmbedding.piMap (fun _ => Int.isClosedEmbedding_coe_real)

omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] in
theorem closedEmbedding_zm : IsClosedEmbedding (zm (n := n) (m := m)) :=
  IsClosedEmbedding.piMap (fun _ => closedEmbedding_zv)

theorem closedEmbedding_zg : IsClosedEmbedding (zg (n := n)) :=
  IsClosedEmbedding.units_map (α := Matrix n n ℤ) (β := Matrix n n ℝ)
    (f := (Int.castRingHom ℝ).mapMatrix.toMonoidHom)
    closedEmbedding_zm

end OAI.NumberTheory.RankCircuits.Frames
end
end
-- OAI.NumberTheory.RankCircuits.SPD.Metric
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SPD
open Matrix Filter Topology

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.Frobenius
open Real (exp)
variable (p q : SPD n)

instance : Dist (SPD n) := ⟨fun p q => √(p.dsq q)⟩

theorem dist_eq : dist p q = √(p.dsq q) := rfl

theorem dist_sq : dist p q ^ 2 = p.dsq q := Real.sq_sqrt (p.dsq_nonneg _)

theorem dist_pull (g : GL n ℝ) : dist (p.pull g) (q.pull g) = dist p q := by
  simp [dist_eq, dsq_pull]

theorem dist_inv : dist p⁻¹ q⁻¹ = dist p q := by simp [dist_eq, dsq_inv]

theorem dist_chord (s t : ℝ) :
    dist (p.chord q s) (p.chord q t) = |t-s| * dist p q := by
  rw [dist_eq, dist_eq, dsq_chord, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

theorem dist_chord_right (t : ℝ) : dist p (p.chord q t) = |t| * dist p q := by
  simpa using p.dist_chord q 0 t

theorem coord_le_dist (g : GL n ℝ) (a b : n → ℝ) (i : n) :
    |b i - a i| ≤ dist (flat g a) (flat g b) := by
  rw [dist_eq, dsq_flat, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum
    (f := fun j => (b j - a j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

/-! ## Defect -/

def defect : ℝ := ((q.mat⁻¹ - p.mat⁻¹) * (p.mat - q.mat)).trace

@[simp] theorem inv_mul_mat : p.mat⁻¹ * p.mat = 1 := by
  rw [← val_gl, ← GeneralLinearGroup.coe_inv, Units.inv_mul]

@[simp] theorem mat_mul_inv : p.mat * p.mat⁻¹ = 1 := by
  rw [← val_gl, ← GeneralLinearGroup.coe_inv, Units.mul_inv]

theorem defect_trace :
    p.defect q = (p.ratio q).trace + (q.ratio p).trace - 2 * Fintype.card n := by
  simp [defect, sub_mul, mul_sub, ratio]; ring

theorem defect_quadratic :
    p.defect q = (p.mat⁻¹ * (p.mat - q.mat) * q.mat⁻¹ * (p.mat - q.mat)).trace := by
  have e : p.mat⁻¹ * (p.mat - q.mat) * q.mat⁻¹ = q.mat⁻¹ - p.mat⁻¹ := by
    rw [mul_sub, inv_mul_mat, sub_mul, mul_assoc, mat_mul_inv, mul_one, one_mul]
  rw [e]; rfl

theorem defect_flat (g : GL n ℝ) (a b : n → ℝ) :
    (flat g a).defect (flat g b) =
      ∑ i, (exp (b i - a i) + exp (-(b i - a i)) - 2) := by
  simp [defect_trace, ratio_flat, trace_flatOp, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, mul_comm]

private theorem exp_bounds (x : ℝ) :
    x^2 ≤ exp x + exp (-x) - 2 ∧ exp x + exp (-x) - 2 ≤ exp |x| * x^2 := by
  wlog hx : 0 ≤ x
  · simpa [add_comm] using this (-x) (by linarith)
  constructor
  · have h := Real.self_le_sinh_iff.mpr (show 0 ≤ x/2 by positivity)
    rw [Real.sinh_eq] at h
    calc x^2
      _ ≤ (exp (x/2) - exp (-(x/2)))^2 := pow_le_pow_left₀ hx (by linarith) 2
      _ = _ := by rw [sub_sq, mul_assoc]; simp only [sq, ← Real.exp_add]; ring_nf; simp; ring
  · rw [abs_of_nonneg hx]
    calc
      _ = exp x * (1 - exp (-x))^2 := by
        rw [sub_sq, sq, sq]
        simp only [mul_add, mul_sub, mul_one]
        have e : exp x * exp (-x) = 1 := by rw [← Real.exp_add]; simp
        linear_combination (2 - exp (-x)) * e
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        apply pow_le_pow_left₀
        · simp [hx]
        · linarith [Real.add_one_le_exp (-x)]

theorem dsq_le_defect : p.dsq q ≤ p.defect q := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  rw [dsq_flat, defect_flat]
  exact Finset.sum_le_sum fun _ _ => (exp_bounds _).1

theorem defect_le : p.defect q ≤ exp (dist p q) * p.dsq q := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  rw [defect_flat, dsq_flat, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (exp_bounds _).2.trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (coord_le_dist g a b i)) (sq_nonneg _))

theorem defect_pull (h : GL n ℝ) : (p.pull h).defect (q.pull h) = p.defect q := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  simp only [pull_flat, defect_flat]

/-! ## Spectral functions at the identity -/

def specFn (f : ℝ → ℝ) : Matrix n n ℝ := (1 : SPD n).relative p f

theorem specFn_flat {g : GL n ℝ} (hg : 1 = flat g 0) (a : n → ℝ) (f : ℝ → ℝ) :
    (flat g a).specFn f = flatOp g (fun i => f (a i)) := by
  simp [specFn, hg, relative_flat]

theorem orth_of_flat {g : GL n ℝ} (hg : 1 = flat g 0) : g.valᵀ = g⁻¹.val := by
  have e := congr(gl $hg)
  rw [flat_zero, gl_pull, gl_one, mul_one] at e
  rw [← val_star, show star g = g⁻¹ from by rw [eq_inv_iff_mul_eq_one]; exact e.symm]

theorem transpose_specFn (f : ℝ → ℝ) : (p.specFn f)ᵀ = p.specFn f := by
  obtain ⟨g,a,h,rfl⟩ := spectral p
  simp [specFn_flat h, flatOp, ← orth_of_flat h, mul_assoc]

theorem specFn_exp : p.specFn exp = p.mat := by
  obtain ⟨g,a,h,rfl⟩ := spectral p
  rw [specFn_flat h, flatOp, flat, mat_pull, orth_of_flat h, mat_diagE]

theorem specFn_negExp :
    p.specFn (fun x => -exp (-x)) = -p.mat⁻¹ := by
  obtain ⟨g,a,h,rfl⟩ := spectral p
  have e := ratio_flat g a 0
  rw [← h, ratio, mat_one, mul_one] at e
  rw [specFn_flat h, e]
  simp only [Pi.zero_apply, zero_sub, flatOp]
  rw [← diagonal_neg, mul_neg, neg_mul]

private theorem trace_cross (A B : Matrix n n ℝ) (g h : GL n ℝ) :
    (A * B).trace =
      ((g.val * A * h⁻¹.val) * (h.val * B * g⁻¹.val)).trace := by
  simp only [mul_assoc, Units.inv_mul_cancel_left]
  rw [← mul_assoc A, ← mul_assoc, trace_mul_cycle _ _ g⁻¹.val, Units.inv_mul, one_mul]

private theorem cross_coord (g h : GL n ℝ) (v w : n → ℝ) (i j : n) :
    (g.val * (flatOp g v - flatOp h w) * h⁻¹.val) i j =
      (v i - w j) * (g.val * h⁻¹.val) i j := by
  simp only [flatOp, mul_sub, sub_mul, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one]
  rw [← mul_assoc _ _ (diagonal w), Matrix.sub_apply, diagonal_mul, mul_diagonal]
  ring

theorem overlap {g h : GL n ℝ} (hg : 1 = flat g 0) (hh : 1 = flat h 0)
    (a b : n → ℝ) (f k : ℝ → ℝ) :
    (((flat g a).specFn f - (flat h b).specFn f) *
      ((flat g a).specFn k - (flat h b).specFn k)).trace =
    ∑ i, ∑ j, ((f (a i)-f (b j)) * (k (a i)-k (b j))) * (g.val * h⁻¹.val) i j ^ 2 := by
  let A := (flat g a).specFn k - (flat h b).specFn k
  have sym : Aᵀ = A := by simp [A, transpose_specFn]
  have e : h.val * A * g⁻¹.val = (g.val * A * h⁻¹.val)ᵀ := by
    rw [transpose_mul, transpose_mul, sym, ← orth_of_flat hh, transpose_transpose,
      orth_of_flat hg, mul_assoc]
  unfold A at e
  rw [trace_cross _ _ g h, e]
  simp only [specFn_flat hg, specFn_flat hh]
  unfold trace
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [transpose_apply, cross_coord, cross_coord]
  ring

omit [DecidableEq n] in
theorem frob_sq {m : Type*} [Fintype m] (A : Matrix n m ℝ) :
    ‖A‖^2 = ∑ i, ∑ j, A i j ^ 2 := by
  rw [frobenius_norm_def]
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp

omit [DecidableEq n] in
theorem frob_sq_trace {m : Type*} [Fintype m] (A : Matrix n m ℝ) :
    ‖A‖^2 = (A * Aᵀ).trace := by
  rw [frob_sq]
  simp [trace, Matrix.mul_apply, sq]

def logm : Matrix n n ℝ := p.specFn id

theorem norm_logm : ‖p.logm‖ = dist 1 p := by
  rw [dist_eq, ← Real.sqrt_sq (norm_nonneg _)]
  congr 1
  rw [logm, frob_sq_trace, transpose_specFn]
  obtain ⟨g,a,h,rfl⟩ := spectral p
  rw [specFn_flat h, mul_flatOp, trace_flatOp, h, dsq_flat]
  simp [sq]

private theorem scalar_step (x y : ℝ) :
    (x-y)*(x-y) ≤ (-exp (-x) - -exp (-y)) * (exp x - exp y) := by
  rw [← sq]
  apply (exp_bounds (x-y)).1.trans
  apply le_of_eq
  rw [mul_sub, sub_mul, sub_mul]
  simp only [neg_mul, ← Real.exp_add]; ring_nf; simp; ring

theorem logm_le_defect : ‖p.logm - q.logm‖^2 ≤ p.defect q := by
  have e : q.mat⁻¹ - p.mat⁻¹ = p.specFn (fun x => -exp (-x)) - q.specFn (fun x => -exp (-x)) := by
    rw [specFn_negExp, specFn_negExp]; abel
  rw [frob_sq_trace, transpose_sub, logm, logm, transpose_specFn, transpose_specFn,
    defect, e, ← specFn_exp, ← specFn_exp]
  obtain ⟨g,a,hg,rfl⟩ := spectral p
  obtain ⟨h,b,hh,rfl⟩ := spectral q
  rw [overlap hg hh, overlap hg hh]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (scalar_step ..) (sq_nonneg _)

/-- Improve an exponential-loss bound along geodesics by repeated bisection. -/
theorem sharpen_dist_bound {F : SPD n → SPD n → ℝ}
    (triangle : ∀ x y z, F x z ≤ F x y + F y z) (c : ℝ)
    (bound : ∀ x y, F x y ≤ exp (dist x y * c) * dist x y) :
    F p q ≤ dist p q := by
  have step : ∀ (n : ℕ) x y, F x y ≤ exp (dist x y * c / 2^n) * dist x y := by
    intro n
    induction n with
    | zero => simpa using bound
    | succ n ih =>
      intro x y
      let z := x.chord y (1/2)
      apply (triangle x z y).trans
      apply (add_le_add (ih x z) (ih z y)).trans
      have hx : dist x z = dist x y / 2 := by
        dsimp [z]
        rw [dist_chord_right, abs_of_pos (by norm_num)]; ring
      have hy : dist z y = dist x y / 2 := by
        have e := dist_chord x y (1/2) 1
        rw [chord_one, abs_of_pos (by norm_num)] at e
        exact e.trans (by ring)
      rw [hx, hy, pow_succ, show dist x y / 2 * c / 2^n = dist x y * c / (2^n*2) by ring]
      exact le_of_eq (by ring)
  have lim : Tendsto (fun k : ℕ => exp (dist p q * c / 2^k) * dist p q) atTop (𝓝 (dist p q)) := by
    have l : Tendsto (fun k : ℕ => dist p q * c / 2^k) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    simpa using (Real.continuous_exp.tendsto 0 |>.comp l).mul_const (dist p q)
  exact ge_of_tendsto' lim (fun k => step k p q)

theorem norm_logm_sub_le : ‖p.logm - q.logm‖ ≤ dist p q := by
  refine sharpen_dist_bound p q (F := fun x y => ‖x.logm - y.logm‖)
    (fun _ _ _ => norm_sub_le_norm_sub_add_norm_sub ..) (1/2) ?_
  intro x y
  have d : 0 ≤ dist x y := Real.sqrt_nonneg _
  apply le_of_sq_le_sq _ (mul_nonneg (Real.exp_pos _).le d)
  rw [mul_pow, dist_sq, sq (exp _), ← Real.exp_add, show dist x y * (1/2) + _ = dist x y by ring]
  exact (x.logm_le_defect y).trans (x.defect_le y)

theorem triangle (r : SPD n) :
    dist p r ≤ dist p q + dist q r := by
  obtain ⟨g,rfl⟩ := exists_pull_one p
  rw [← dist_pull _ _ g⁻¹, ← dist_pull _ q g⁻¹, ← dist_pull q r g⁻¹, pull_inv_cancel,
    ← norm_logm, ← norm_logm]
  generalize q.pull g⁻¹ = x
  generalize r.pull g⁻¹ = y
  calc
    _ ≤ ‖x.logm‖ + ‖x.logm - y.logm‖ := by
      simpa using norm_sub_le x.logm (x.logm - y.logm)
    _ ≤ _ := by gcongr; exact norm_logm_sub_le ..

instance : MetricSpace (SPD n) where
  dist_self p := by simp [dist_eq]
  dist_comm p q := by rw [dist_eq, dist_eq, dsq_comm]
  dist_triangle := triangle
  eq_of_dist_eq_zero {p q} h := by rwa [dist_eq, Real.sqrt_eq_zero (dsq_nonneg ..), dsq_eq_zero] at h

theorem lipschitz_logm : LipschitzWith 1 (logm (n := n)) :=
  LipschitzWith.of_dist_le_mul fun p q => by
    simpa [dist_eq_norm] using norm_logm_sub_le p q

/-! ## Diagonal support and CAT -/

theorem logm_diagE (a : n → ℝ) : (diagE a).logm = diagonal a := by
  rw [logm, ← flat_one, specFn_flat (by simp)]
  simp [flatOp]

theorem transpose_logm : p.logmᵀ = p.logm := transpose_specFn ..

theorem diagonal_support (a : n → ℝ) :
    (1 : SPD n).dsq p + a ⬝ᵥ a - 2 * (a ⬝ᵥ p.logm.diag) ≤ (diagE a).dsq p := by
  calc
    _ = ‖(diagE a).logm - p.logm‖^2 := by
      rw [logm_diagE, frob_sq_trace, transpose_sub, transpose_logm,
        ← dist_sq, ← norm_logm, frob_sq_trace, transpose_logm,
        diagonal_transpose, sub_mul, mul_sub, mul_sub, trace_sub, trace_sub, trace_sub]
      simp [trace, dotProduct, mul_comm]
      ring
    _ ≤ _ := by rw [← dist_sq]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_logm_sub_le ..) _

theorem exists_flat_at (t : ℝ) :
    ∃ g v, p = flat g ((-t) • v) ∧ q = flat g ((1-t) • v) := by
  obtain ⟨g,b,rfl,rfl⟩ := exists_flat_zero p q
  refine ⟨(diagE ((1/2 : ℝ) • (t • b))).gl * g, b, ?_, ?_⟩
  · rw [flat_shift, neg_smul, add_neg_cancel]
  · rw [flat_shift, ← add_smul, add_sub_cancel, one_smul]

theorem dsq_cat (r : SPD n) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (p.chord q t).dsq r ≤ (1-t)*p.dsq r + t*q.dsq r - t*(1-t)*p.dsq q := by
  obtain ⟨g,v,rfl,rfl⟩ := exists_flat_at p q t
  obtain ⟨x,rfl⟩ : ∃ x : SPD n, r = x.pull g := ⟨_, (inv_pull_cancel r g).symm⟩
  have d : (flat g ((-t) • v)).dsq (flat g ((1-t) • v)) = v ⬝ᵥ v := by
    rw [dsq_flat, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [d, chord_flat, smul_smul, smul_smul, ← add_smul,
    show (1-t)* -t + t*(1-t) = 0 by ring, zero_smul, flat_zero]
  simp only [flat, dsq_pull]
  have a := mul_le_mul_of_nonneg_left (x.diagonal_support ((-t) • v)) (sub_nonneg.mpr ht.2)
  have b := mul_le_mul_of_nonneg_left (x.diagonal_support ((1-t) • v)) ht.1
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul] at a b
  linear_combination a+b

end OAI.NumberTheory.RankCircuits.SPD
end
end
-- OAI.NumberTheory.RankCircuits.SPD.Topology
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SPD
open Matrix Filter Topology

variable {n : Type*} [Fintype n] [DecidableEq n]

open Real (exp)
variable (p q : SPD n)

theorem eval_le : ∀ x, q.eval x ≤ exp (dist p q) * p.eval x := by
  intro x
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  rw [eval_flat, eval_flat, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr <|
    sub_le_iff_le_add.mp ((le_abs_self _).trans (coord_le_dist g a b i))) (sq_nonneg _)

theorem eval_ge (x : n → ℝ) : exp (-dist p q) * p.eval x ≤ q.eval x := by
  rw [dist_comm, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  exact eval_le ..

theorem continuous_eval_const (x : n → ℝ) : Continuous fun p : SPD n => p.eval x := by
  apply continuous_iff_continuousAt.mpr
  intro p
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ ?_
    (fun q => p.eval_ge q x) (fun q => p.eval_le q x)
  · simpa using (show Continuous fun q => exp (-dist p q) * p.eval x by fun_prop).tendsto p
  · simpa using (show Continuous fun q => exp (dist p q) * p.eval x by fun_prop).tendsto p

theorem entry_eq_eval (i j : n) :
    p.mat i j = (p.eval (Pi.single i 1 + Pi.single j 1)
      - p.eval (Pi.single i 1) - p.eval (Pi.single j 1)) / 2 := by
  simp [eval_add]; ring

theorem continuous_mat : Continuous (mat (n := n)) :=
  continuous_matrix fun i j => by
    simp_rw [entry_eq_eval]
    exact (((continuous_eval_const _).sub (continuous_eval_const _)).sub
      (continuous_eval_const _)).div_const _

variable {p q}

theorem tendsto_of_dsq {α : Type*} {l : Filter α} {f : α → SPD n}
    (h : Tendsto (fun i => (f i).dsq p) l (𝓝 0)) : Tendsto f l (𝓝 p) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simpa [dist_eq] using h.sqrt

theorem tendsto_mat_iff {α : Type*} {l : Filter α} {f : α → SPD n} :
    Tendsto (fun i => (f i).mat) l (𝓝 p.mat) ↔ Tendsto f l (𝓝 p) := by
  refine ⟨fun h => ?_, fun h => (continuous_mat.tendsto p).comp h⟩
  apply tendsto_of_dsq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun i => (f i).dsq_nonneg p) (fun i => (f i).dsq_le_defect p)
  have hi : ContinuousAt (fun A : Matrix n n ℝ => A⁻¹) p.mat := by
    apply continuousAt_matrix_inv
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ p.det_pos.ne'
  have H : ContinuousAt
      (fun A => ((p.mat⁻¹ - A⁻¹) * (A - p.mat)).trace) p.mat := by fun_prop
  simpa [defect, Function.comp_def] using H.tendsto.comp h

variable {α : Type*} [TopologicalSpace α]

theorem continuous_mat_iff {f : α → SPD n} :
    Continuous (fun i => (f i).mat) ↔ Continuous f := by
  simp only [continuous_iff_continuousAt, ContinuousAt, tendsto_mat_iff]

instance : ContinuousInv (SPD n) where
  continuous_inv :=
    (show LipschitzWith 1 (fun p : SPD n => p⁻¹) from
      LipschitzWith.of_dist_le_mul fun p q => by simp [dist_inv]).continuous

theorem continuous_eval {f : α → SPD n} {x : α → n → ℝ} (hf : Continuous f) (hx : Continuous x) :
    Continuous fun i => (f i).eval (x i) := by
  unfold eval
  exact hx.dotProduct ((continuous_mat.comp hf).matrix_mulVec hx)

theorem continuous_pull {f : α → SPD n} {g : α → GL n ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun i => (f i).pull (g i) := by
  have h1 : Continuous fun i => (f i).mat := continuous_mat.comp hf
  have h2 : Continuous fun i => (g i).val := Units.continuous_val.comp hg
  rw [← continuous_mat_iff]; simp only [mat_pull]; fun_prop

theorem continuous_gl : Continuous (gl (n := n)) := by
  rw [Units.continuous_iff]
  exact ⟨continuous_mat, by simp_rw [← gl_inv, val_gl]; exact continuous_mat.comp continuous_inv⟩

theorem continuous_scale {f : α → SPD n} {r : α → ℝ} (hf : Continuous f) (hr : Continuous r) :
    Continuous fun i => (f i).scale (r i) := by
  have h1 : Continuous fun i => (f i).mat := continuous_mat.comp hf
  rw [← continuous_mat_iff]; simp only [mat_scale]; fun_prop

theorem continuous_diagE : Continuous (diagE (n := n)) := by
  rw [← continuous_mat_iff]; simp only [mat_diagE]; fun_prop

theorem continuous_flat {g : α → GL n ℝ} {a : α → n → ℝ}
    (hg : Continuous g) (ha : Continuous a) :
    Continuous fun i => flat (g i) (a i) := continuous_pull (continuous_diagE.comp ha) hg

theorem continuous_logdet : Continuous (logdet (n := n)) := by
  unfold logdet
  exact Continuous.log ((continuous_mat (n := n)).matrix_det) (fun p => p.det_pos.ne')

theorem continuous_dsq {f g : α → SPD n} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun i => (f i).dsq (g i) := by
  simp only [← dist_sq]; fun_prop
/-! ## Lines -/

theorem chord_two (p q : SPD n) :
    p.chord q 2 = p⁻¹.pull q.gl := by
  obtain ⟨g,b,rfl,rfl⟩ := exists_flat_zero p q
  rw [chord_flat, smul_zero, zero_add]
  apply gl_injective
  rw [gl_pull, star_gl, gl_inv]
  simp only [flat, gl_pull, diagE_zero, gl_one, two_smul ℝ b, gl_diagE_add]
  simp [mul_assoc]

private theorem continuous_chord_seg {f g : α → SPD n} (hf : Continuous f) (hg : Continuous g)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Continuous fun i => (f i).chord (g i) t := by
  apply continuous_iff_continuousAt.mpr
  intro i
  apply tendsto_of_dsq
  let x := (f i).chord (g i) t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun j => dsq_nonneg ..) (fun j => dsq_cat (f j) (g j) x ht)
  have e : (1-t)*(f i).dsq x + t*(g i).dsq x - t*(1-t)*(f i).dsq (g i) = 0 := by
    unfold x
    rw [dsq_chord_right, chord_comm, dsq_chord_right, dsq_comm (g i)]
    ring
  rw [← e]
  have hc : Continuous fun j =>
      (1-t)*(f j).dsq x + t*(g j).dsq x - t*(1-t)*(f j).dsq (g j) :=
    ((continuous_const.mul (continuous_dsq hf continuous_const)).add
      (continuous_const.mul (continuous_dsq hg continuous_const))).sub
      (continuous_const.mul (continuous_dsq hf hg))
  exact hc.tendsto i

private theorem continuous_chord_const {f g : α → SPD n} (hf : Continuous f) (hg : Continuous g)
    (t : ℝ) : Continuous fun i => (f i).chord (g i) t := by
  wlog ht : 0 ≤ t generalizing t f g
  · simp_rw [fun i => chord_comm (f i) (g i) t]
    exact this hg hf _ (by linarith)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt t (by norm_num : (1:ℝ) < 2)
  induction k generalizing t with
  | zero => exact continuous_chord_seg hf hg ⟨ht, by simpa using hk.le⟩
  | succ k ih =>
    have e (i) : (f i).chord (g i) t = (f i)⁻¹.pull ((f i).chord (g i) (t/2)).gl := by
      have h := chord_chord (f i) (g i) 0 (t/2) 2
      rw [chord_zero, chord_two, show (1-(2:ℝ))*0 + 2*(t/2) = t by ring] at h
      exact h.symm
    rw [pow_succ] at hk
    simp_rw [e]
    exact continuous_pull hf.inv (continuous_gl.comp (ih (t/2) (by positivity) (by linarith)))

theorem continuous_chord {f g : α → SPD n} {t : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) (ht : Continuous t) :
    Continuous fun i => (f i).chord (g i) (t i) := by
  apply continuous_iff_continuousAt.mpr
  intro i
  refine ((continuous_chord_const hf hg (t i)).tendsto i).congr_dist ?_
  simp only [dist_chord]
  simpa using (show Continuous fun j => |t j - t i| * dist (f j) (g j) by fun_prop).tendsto i

/-! ## Properness -/
open scoped Matrix.Norms.Frobenius

theorem compact_frame_box (R : ℝ) :
    IsCompact {g : GL n ℝ | ‖g.val‖ ≤ R ∧ ‖g⁻¹.val‖ ≤ R} := by
  let S := {A : Matrix n n ℝ | ‖A‖ ≤ R}
  have h : IsCompact S := by
    simpa [Metric.closedBall, S] using! isCompact_closedBall (0 : Matrix n n ℝ) R
  have h' : IsCompact (MulOpposite.unop ⁻¹' S) :=
    MulOpposite.opHomeomorph.symm.isCompact_preimage.mpr h
  exact Units.isClosedEmbedding_embedProduct.isCompact_preimage (h.prod h')

theorem norm_of_orth {g : GL n ℝ} (h : g.valᵀ = g⁻¹.val) :
    ‖g.val‖ = √(Fintype.card n) := by
  rw [← Real.sqrt_sq (norm_nonneg _), frob_sq_trace, h, Units.mul_inv, trace_one]

theorem compact_closedBall_one (R : ℝ) :
    IsCompact (Metric.closedBall (1 : SPD n) R) := by
  have H := ((compact_frame_box (n := n) (√(Fintype.card n))).prod
    (isCompact_Icc (a := fun _ : n => -R) (b := fun _ => R))).image
    (continuous_flat continuous_fst continuous_snd)
  refine H.of_isClosed_subset Metric.isClosed_closedBall ?_
  intro p hp
  rw [Metric.mem_closedBall, dist_comm] at hp
  obtain ⟨g,a,hg,rfl⟩ := spectral p
  refine ⟨(g,a), ⟨?_, ?_⟩, rfl⟩
  · have e := orth_of_flat hg
    exact ⟨(norm_of_orth e).le, by rw [← e, frobenius_norm_transpose]; exact (norm_of_orth e).le⟩
  · have h (i) : |a i| ≤ R := by
      apply le_trans _ hp
      simpa [← hg] using coord_le_dist g 0 a i
    exact ⟨fun i => (abs_le.mp (h i)).1, fun i => (abs_le.mp (h i)).2⟩

instance : ProperSpace (SPD n) :=
  ProperSpace.of_seq_closedBall tendsto_id (Eventually.of_forall compact_closedBall_one)

theorem continuous_logm : Continuous (logm (n := n)) := lipschitz_logm.continuous

end OAI.NumberTheory.RankCircuits.SPD
end
end
-- OAI.NumberTheory.RankCircuits.Frames.Minimum
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Frames
open SPD Matrix

variable {n : Type*} [Fintype n]

/-- Coordinate ideal is the unit ideal, in Bézout form. -/
def Prim (x : n → ℤ) : Prop := ∃ u : n → ℤ, x ⬝ᵥ u = 1

theorem Prim.ne_zero {x : n → ℤ} (h : Prim x) : x ≠ 0 := by
  rintro rfl
  obtain ⟨u,h⟩ := h; simp at h

theorem prim_smul_unique {x y : n → ℤ} (hx : Prim x) (hy : Prim y)
    {a b : ℤ} (ha : 0 < a) (hb : 0 < b) (e : a • x = b • y) :
    a = b ∧ x = y := by
  have dvd (x y : n → ℤ) (h : Prim x) (a b : ℤ) (e : a • x = b • y) : b ∣ a := by
    obtain ⟨u,hu⟩ := h
    have h' := congr($e ⬝ᵥ u)
    rw [smul_dotProduct, smul_dotProduct, hu, smul_eq_mul, smul_eq_mul, mul_one] at h'
    exact ⟨_,h'⟩
  have ab := le_antisymm (Int.le_of_dvd hb (dvd y x hy b a e.symm))
    (Int.le_of_dvd ha (dvd x y hx a b e))
  subst b
  exact ⟨rfl, smul_right_injective _ ha.ne' e⟩

theorem exists_prim {x : n → ℤ} (hx : x ≠ 0) :
    ∃ (y : n → ℤ) (d : ℤ), Prim y ∧ 0 < d ∧ x = d • y := by
  classical
  have pos : 0 < x ⬝ᵥ x := lt_of_le_of_ne
    (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
    (Ne.symm (dotProduct_self_eq_zero.not.mpr hx))
  obtain ⟨d,⟨hd,u,hu⟩,least⟩ := Int.exists_least_of_bdd
    (P := fun d => 0 < d ∧ ∃ u, x ⬝ᵥ u = d)
    ⟨0,fun _ h => h.1.le⟩
    ⟨_,pos,x,rfl⟩
  let y := fun i => x i / d
  have e : x = d • y := by
    ext i
    have mod : x i % d ≤ 0 := by
      by_contra! h
      apply (Int.emod_lt_of_pos _ hd).not_ge
      refine least _ ⟨h, Pi.single i 1 - (y i) • u, ?_⟩
      rw [dotProduct_sub, dotProduct_smul, hu, dotProduct_single, Int.emod_def,
        smul_eq_mul, mul_comm _ d, mul_one]
    have r := le_antisymm mod (Int.emod_nonneg _ hd.ne')
    exact (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero r)).symm
  refine ⟨y,d,⟨u,?_⟩,hd,e⟩
  rw [e, smul_dotProduct, smul_eq_mul] at hu
  exact mul_left_cancel₀ hd.ne' (hu.trans (mul_one d).symm)

theorem sup_le_sqrt_dot (x : n → ℝ) : ‖x‖ ≤ √(x ⬝ᵥ x) := by
  rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, sq]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => x i * x i)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i))

theorem sup_sq_le_dot (x : n → ℝ) : ‖x‖^2 ≤ x ⬝ᵥ x := by
  have h : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rw [← Real.sq_sqrt h]
  exact pow_le_pow_left₀ (norm_nonneg _) (sup_le_sqrt_dot x) _

theorem dot_le_sup_sq (x : n → ℝ) : x ⬝ᵥ x ≤ Fintype.card n * ‖x‖^2 := by
  rw [show Fintype.card n * ‖x‖^2 = ∑ _ : n, ‖x‖^2 by simp]
  apply Finset.sum_le_sum; intro i _
  rw [← sq, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm x i) _

theorem finite_z_sublevel (p : SPD n) (B : ℝ) :
    {x : n → ℤ | p.eval (zv x) ≤ B}.Finite := by
  classical
  have k := isCompact_closedBall (0 : n → ℝ) (√(Real.exp (dist p 1) * B))
  apply (closedEmbedding_zv.isCompact_preimage k).finite_of_discrete.subset
  intro x hx
  rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
  apply (sup_le_sqrt_dot _).trans
  rw [← eval_one]
  exact Real.sqrt_le_sqrt ((p.eval_le 1 _).trans
    (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le))

/-- Squared first minimum of the marked lattice. -/
def minSq (p : SPD n) : ℝ := ⨅ x : {x : n → ℤ // x ≠ 0}, p.eval (zv x.1)

theorem minSq_le (p : SPD n) {x : n → ℤ} (hx : x ≠ 0) : minSq p ≤ p.eval (zv x) :=
  ciInf_le (f := fun x : {x : n → ℤ // x ≠ 0} => p.eval (zv x.1))
    ⟨0, Set.forall_mem_range.mpr (fun _ => p.eval_nonneg _)⟩ ⟨x,hx⟩

variable [Nonempty n]

theorem le_minSq (p : SPD n) {b : ℝ} (h : ∀ x, x ≠ 0 → b ≤ p.eval (zv x)) :
    b ≤ minSq p := by
  have : Nonempty {x : n → ℤ // x ≠ 0} := ⟨⟨1,one_ne_zero⟩⟩
  exact le_ciInf fun x => h x x.property

theorem exists_prim_min (p : SPD n) : ∃ x, Prim x ∧ p.eval (zv x) = minSq p := by
  let s := {x | p.eval (zv x) ≤ p.eval (zv 1)} ∩ {x | x ≠ 0}
  obtain ⟨v,⟨hv,hv0⟩,h⟩ := Set.exists_min_image s (fun x => p.eval (zv x))
    ((finite_z_sublevel p _).inter_of_left _) ⟨1, by simp, by simp⟩
  have b : p.eval (zv v) ≤ minSq p := by
    apply le_minSq
    intro x hx
    rcases le_total (p.eval (zv x)) (p.eval (zv 1)) with le|le
    · exact h x ⟨le,hx⟩
    · exact le_trans hv le
  obtain ⟨x,d,hx,hd,rfl⟩ := exists_prim hv0
  refine ⟨x,hx, le_antisymm (le_trans ?_ b) (minSq_le p hx.ne_zero)⟩
  rw [zv_zsmul, eval_smul]
  exact le_mul_of_one_le_left (p.eval_nonneg _) (one_le_pow₀ (by exact_mod_cast hd))

theorem minSq_pos (p : SPD n) : 0 < minSq p := by
  obtain ⟨x,hx,e⟩ := exists_prim_min p
  exact e ▸ p.eval_pos ((zv_eq_zero _).not.mpr hx.ne_zero)

variable [DecidableEq n]

private theorem minSq_le_pull (p : SPD n) (g : GL n ℤ) :
    minSq p ≤ minSq (p.pull (zg g)) := by
  apply le_minSq
  intro x hx
  rw [eval_pull, val_zg, ← zv_mulVec]
  apply minSq_le
  intro e
  apply hx
  have h := congr(g⁻¹.val *ᵥ $e)
  rwa [mulVec_mulVec, Units.inv_mul, one_mulVec, mulVec_zero] at h

@[simp] theorem minSq_pull_zg (p : SPD n) (g : GL n ℤ) :
    minSq (p.pull (zg g)) = minSq p := by
  refine le_antisymm ?_ (minSq_le_pull p g)
  simpa using minSq_le_pull (p.pull (zg g)) g⁻¹

@[simp] theorem minSq_inv_pull_zg (p : SPD n) (g : GL n ℤ) :
    minSq ((p.pull (zg g))⁻¹) = minSq (p⁻¹) := by
  rw [inv_pull, ← map_inv, ← zg_star, minSq_pull_zg]

section
omit [DecidableEq n]

variable {m : Type*} [Fintype m] [Nonempty m]

omit [Nonempty n] in
private theorem minSq_le_relabel (p : SPD n) (e : n ≃ m) :
    minSq p ≤ minSq (p.relabel e) := by
  apply le_minSq
  intro x hx
  rw [eval_relabel]
  refine minSq_le p (x := x ∘ e) ?_
  exact fun h => hx (funext fun j => by simpa using congrFun h (e.symm j))

theorem minSq_relabel (p : SPD n) (e : n ≃ m) :
    minSq (p.relabel e) = minSq p := by
  refine le_antisymm ?_ (minSq_le_relabel p e)
  simpa using minSq_le_relabel (p.relabel e) e.symm

omit [Nonempty m] in
theorem minSq_le_first (E : SPD (n ⊕ m)) : minSq E ≤ minSq E.first := by
  apply le_minSq
  intro x hx
  have e : Sum.elim (zv x) (0 : m → ℝ) = zv (Sum.elim x 0) := by simp
  rw [eval_first, e]
  exact minSq_le E (fun h => hx (funext fun i => congrFun h (.inl i)))

omit [Nonempty n] in
theorem minSq_le_second (E : SPD (n ⊕ m)) : minSq E ≤ minSq E.second := by
  apply le_minSq
  intro x hx
  have e : Sum.elim (0 : n → ℝ) (zv x) = zv (Sum.elim 0 x) := by simp
  rw [eval_second, e]
  exact minSq_le E (fun h => hx (funext fun i => congrFun h (.inr i)))

end

end OAI.NumberTheory.RankCircuits.Frames
end
end
-- OAI.NumberTheory.RankCircuits.Freeze.Tile

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous

open NSA Growth ScaleSeq

def Rack.tileCount (r : Rack) := Frames.length (Fintype.card r.Marker)

abbrev Rack.Tile (r : Rack) := Fin r.tileCount

def tileCount : (fixed ℕ) := (by refine (im (ad start rack) _).pick ?_; rintro ⟨_,rk⟩; exact rk.tileCount)

abbrev Tile := HFin tileCount

theorem tileCount_pos : 0 < tileCount := by refine (ask (ad start rack) _).use ?_; rintro ⟨_,rk⟩; exact Frames.length_pos _

def frameRadius : (fixed ℝ) :=
  (by refine (im (ad start markerCount) _).pick ?_; rintro ⟨_,mrk⟩; exact (Frames.radius mrk : ℝ))

private def markerBits : (fixed ℕ) := Qbits 500 * 1000

private theorem marker_dyadic : markerCount = 2 ^ markerBits := by
  rw [markerCount_eq]
  unfold markerBits mN powerN
  rw [QN_pow_two]
  refine (ask (ad start (Qbits 500)) _).use ?_; rintro ⟨_,bits5⟩
  simp only [pow_mul,Nat.cast_id]

private theorem bits_bound : (markerBits : (fixed ℝ)) = Qbits 500 * 1000 := by
  unfold markerBits
  refine (ask (ad start (Qbits 500)) _).use ?_; rintro ⟨_,bits5⟩
  norm_cast

private theorem std_radius {d n : ℕ} (h : d = 2 ^ n) :
    Frames.radius d ≤ 2 ^ ((3 + n*4)*n + 14 + n) := by
  rw [Frames.radius,h,Nat.clog_pow _ _ (by decide),add_assoc _ 14]
  rw [pow_add 2 ((3 + _)*_), pow_mul 2 (3 + _), pow_add 2 3,pow_mul 2 n 4]
  apply Nat.mul_le_mul le_rfl
  rw [pow_add]
  have : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by decide)
  omega

private theorem std_length {d b : ℕ} (h : Frames.radius d ≤ 2 ^ b) :
    Frames.length d ≤ 2 ^ ((b + 8*d + 2) * (d*d) * 2 + 8*d) := by
  have bin : Frames.bins d ≤ 2 ^ (b + 8*d + 2) := by
    rw [Frames.bins,pow_add,pow_add,pow_mul 2 8]
    change _ ≤ (2 ^ b * 256 ^ d) * 4
    rw [mul_assoc]
    have p : 0 < 2 ^ b * 256 ^ d := by positivity
    have := Nat.mul_le_mul_right (256 ^ d) h
    omega
  rw [Frames.length,pow_add,pow_mul 2,pow_mul 2,pow_mul 2 8]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.pow_le_pow_left bin _) _) le_rfl

private theorem frame_bits_numeric :
    (3 + markerBits * 4) * markerBits + 14 + markerBits ≤ Qbits 501 := by
  have h : (3 + (markerBits : (fixed ℝ)) * 4) * markerBits + 14 + markerBits ≤ Qbits 501 := by
    let g := hlog (Q 500)
    have c : Bnd g 2 := bsmall (selfB 2)
    have b : Bnd g markerBits := by
      rw [bits_bound]
      exact ((c.times (selfB g)).down (trop_hnatCast _) (Qbits_cmp 500).2).times
        (by simpa using smallNat g 1000)
    have t : Bnd g 3 := by simpa using smallNat g 3
    have u : Bnd g 4 := by simpa using smallNat g 4
    have z : Bnd g 14 := by simpa using smallNat g 14
    exact (((((t.plus (b.times u)).times b).plus z).plus b).drop
      (logQ_large 501).1 (logQ_gap (by decide : 500 < 501))).le.trans (Qbits_cmp 501).1
  revert h; refine (ask (ad (ad start markerBits) (Qbits 501)) _).use ?_; rintro ⟨⟨_,bMk⟩,mBits⟩ h
  norm_cast at *

private theorem frame_bits :
    (pred (ad (ad start markerCount) (Qbits 501)) (by rintro ⟨⟨_,mrk⟩,mBits⟩; exact Frames.radius mrk ≤ 2 ^ mBits)) := by
  have h := frame_bits_numeric; have h' := marker_dyadic
  revert h h'; refine (ask (ad (ad (ad start markerCount) markerBits) (Qbits 501)) _).use ?_; rintro ⟨⟨⟨_,mrk⟩,bMk⟩,mBits⟩ h h'
  norm_cast at *
  exact (std_radius h').trans (Nat.pow_le_pow_right (by decide) h)

theorem frameRadius_bound : 1 ≤ frameRadius ∧ frameRadius ≤ Q 501 := by
  rw [Q_pow_two]
  have h := frame_bits; have p := markerCount_pos
  revert h p; refine (ask (ad (ad start markerCount) (Qbits 501)) _).use ?_; rintro ⟨⟨_,mrk⟩,mBits⟩ h p
  change 1 ≤ (Frames.radius mrk : ℝ) ∧ (Frames.radius mrk : ℝ) ≤ (2 : ℝ)^mBits
  change Frames.radius mrk ≤ 2^mBits at h
  constructor
  · exact_mod_cast (show 1 ≤ Frames.radius mrk from Frames.radius_pos p)
  · have t : (Frames.radius mrk : ℝ) ≤ ((2^mBits : ℕ) : ℝ) := Nat.cast_le.mpr h
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using t

theorem tileCount_bound : tileCount ≤ 2 ^ (markerCount ^ 4) := by
  have h : ((Qbits 501 : (fixed ℝ)) + 8*markerCount + 2) *
      ((markerCount : (fixed ℝ)) * markerCount) * 2 + 8*markerCount ≤ (markerCount : (fixed ℝ))^4 := by
    rw [markerCount_cast]
    have a : hlog (Q 501) < Q 0 :=
      (selfB _).drop (Q_pos 0) (logQ_large 501).2.2
    have b : (Qbits 501 : (fixed ℝ)) ≤ m := by
      have b : Bnd (Q 0) 2 := bsmall (selfB 2)
      exact (Qbits_cmp 501).2.trans ((mul_le_mul_of_nonneg_left a.le zero_le_two).trans
        ((b.times (selfB _)).drop (Q_pos 500) (Q_gap (by decide : 0 < 500)) |>.le.trans
          (le_self_pow₀ (qlow _) (by decide : 1000 ≠ 0))))
    have t : 40 ≤ m := by
      have c : Bnd 2 40 := by simpa using smallNat 2 40
      exact (c.drop (Q_pos 500) (Q_large _).2).le.trans
        (le_self_pow₀ (qlow _) (by decide : 1000 ≠ 0))
    have p : 1 ≤ m := by linarith
    have f := mul_le_mul_of_nonneg_right (show (Qbits 501 : (fixed ℝ))+8*m+2 ≤ 11*m by
      linarith) (mul_self_nonneg m)
    have z := le_self_pow₀ p (by decide : 3 ≠ 0)
    have j := mul_le_mul_of_nonneg_right t (pow_nonneg (zero_le_one.trans p) 3)
    nlinarith only [f,z,j,t]
  have h' := frame_bits
  revert h h'; refine (ask (ad (ad start rack) (Qbits 501)) _).use ?_; rintro ⟨⟨_,rk⟩,mBits⟩ h h'
  change Frames.length (Fintype.card (Fin rk.markers)) ≤ (2:ℕ)^(rk.markers^4)
  change Frames.radius rk.markers ≤ 2^mBits at h'
  change ((mBits:ℝ)+8*rk.markers+2)*((rk.markers:ℝ)*rk.markers)*2+8*rk.markers ≤ (rk.markers:ℝ)^4 at h
  rw [Fintype.card_fin]
  norm_cast at h
  exact (std_length h').trans (Nat.pow_le_pow_right (by decide) h)

theorem tileCount_log :
    0 ≤ hlog tileCount ∧ hlog tileCount ≤ m ^ 4 := by
  rw [←markerCount_cast]
  have p := tileCount_pos; have h := tileCount_bound; have q := hlog_two.2
  revert p h q; refine (ask (ad (ad start tileCount) markerCount) _).use ?_; rintro ⟨⟨_,nTl⟩,mrk⟩ p h q
  norm_cast at *
  refine ⟨Real.log_nonneg (by exact_mod_cast p), ?_⟩
  apply (Real.log_le_log (by positivity) (Nat.cast_le.mpr h)).trans
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_pow]
  exact mul_le_of_le_one_right (by positivity) q

theorem tileCount_sparse : (tileCount : (fixed ℝ)) ≤ Cloud 700000000 := by
  unfold Cloud
  have h : hlog tileCount ≤ Slack 700000000 := by
    exact tileCount_log.2.trans (((qB (by decide : 500 ≤ 509999999)).power 1000).power 4
      |>.drop (Slack_positive _) (Q_Slack_gap _) |>.le)
  have p := tileCount_pos
  revert h p; refine (ask (ad (ad start tileCount) (Slack 700000000)) _).use ?_; rintro ⟨⟨_,nTl⟩,slk⟩ h p
  exact (Real.log_le_iff_le_exp (by positivity)).mp h

instance : Testable Tile := by
  rw [testable_iff_card, show hcard Tile = tileCount by refine (ask (ad start tileCount) _).use ?_; rintro ⟨_,nTl⟩; simp]
  have : 0 ≤ (tileCount : (fixed ℝ)) := by refine (ask (ad start tileCount) _).use ?_; rintro ⟨_,nTl⟩; positivity
  exact (selfB horizonH).down this (tileCount_sparse.trans
    ((selfB _).drop horizon_inf.1 (Cloud_below (by decide : 0 < 700000000))).le)

end OAI.NumberTheory.RankCircuits.Igneous

end
end

-- OAI.NumberTheory.RankCircuits.Grid.GL

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

open Matrix

universe u v w

def HGL (I : Obj) (R : Type*) [HIdx I] [Semiring R] : Obj :=
  (obj (ad (ad (ad start I) (idxFin (I := I))) (idxDec (I := I))) (by rintro ⟨⟨⟨_,I⟩,fiI⟩,deI⟩; letI : Fintype I := fiI; letI : DecidableEq I := deI; exact GL I R))

variable {I : Obj} {R : Type*} [HIdx I] [Semiring R]

open ShelfModel Transfer Transfer.Prog
abbrev glImage24 {Γ:Type v} {C:Context Γ} {S:Obj.{u}} [HIdx S] {s:Γ → Type u}
    (R:Type w) [Semiring R] (hs:Val C S s)
    {f:∀ t,Fintype (s t)} {d:∀ t,DecidableEq (s t)}
    (hf:Val C (idxFin (I:=S)) (a:=fun t=>Fintype (s t)) f)
    (hd:Val C (idxDec (I:=S)) (a:=fun t=>DecidableEq (s t)) d) :
    Image C (HGL S R):=by
  constructor
  apply typeV
  apply pushV
  · apply pushV
    · apply pushV
      · exact emptyV
      · exact hs
    · exact hf
  · exact hd

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
def hm (g : HGL I R) : HMatrix I I R := (by refine (im (ad (ad (ad (ad start I ⟨_,constV⟩) (idxFin (I:=I)) (HMatrix.finImage here)) (idxDec (I:=I)) (HMatrix.decImage here1)) g (glImage24 R here2 here1 here)) _ (HMatrix.matImage R (prev here2) (prev here2))).pick ?_; rintro ⟨⟨⟨⟨_,I⟩,fiI⟩,deI⟩,g⟩; letI : Fintype I := fiI; letI : DecidableEq I := deI; change GL I R at g; exact g.val)

namespace HGL

instance : One (HGL I R) := ⟨(by refine (im (ad (ad (ad start I ⟨_,constV⟩) (idxFin (I:=I)) (HMatrix.finImage here)) (idxDec (I:=I)) (HMatrix.decImage here1)) _ (glImage24 R here2 here1 here)).pick ?_; rintro ⟨⟨⟨_,I⟩,fiI⟩,deI⟩; letI : Fintype I := fiI; letI : DecidableEq I := deI;  change GL I R; exact 1)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
instance : Mul (HGL I R) := ⟨fun a b => (by refine (im (ad (ad (ad (ad (ad start I ⟨_,constV⟩) (idxFin (I:=I)) (HMatrix.finImage here)) (idxDec (I:=I)) (HMatrix.decImage here1)) a (glImage24 R here2 here1 here)) b (glImage24 R (prev here2) (prev here1) (prev here))) _ (glImage24 R (prev (prev here2)) (prev (prev here1)) (prev (prev here)))).pick ?_; rintro ⟨⟨⟨⟨⟨_,I⟩,fiI⟩,deI⟩,a⟩,b⟩; letI : Fintype I := fiI; letI : DecidableEq I := deI; change GL I R at a; change GL I R at b; change GL I R; exact a*b)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
instance : Inv (HGL I R) := ⟨fun a => (by refine (im (ad (ad (ad (ad start I ⟨_,constV⟩) (idxFin (I:=I)) (HMatrix.finImage here)) (idxDec (I:=I)) (HMatrix.decImage here1)) a (glImage24 R here2 here1 here)) _ (glImage24 R (prev here2) (prev here1) (prev here))).pick ?_; rintro ⟨⟨⟨⟨_,I⟩,fiI⟩,deI⟩,a⟩; letI : Fintype I := fiI; letI : DecidableEq I := deI; change GL I R at a; change GL I R; exact a⁻¹)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
instance : Group (HGL I R) where
  mul_assoc := by
    intro x y z
    refine (askM (ad (ad (ad (ad (ad (ad start I ⟨_,constV⟩) (idxFin (I:=I)) (HMatrix.finImage here)) (idxDec (I:=I)) (HMatrix.decImage here1)) x (glImage24 R here2 here1 here)) y (glImage24 R (prev here2) (prev here1) (prev here))) z (glImage24 R (prev (prev here2)) (prev (prev here1)) (prev (prev here)))) _).use ?_
    rintro ⟨⟨⟨⟨⟨⟨_,I⟩,fiI⟩,deI⟩,x⟩,y⟩,z⟩; letI : Fintype I := fiI; letI : DecidableEq I := deI; exact mul_assoc x y z
  one_mul := by
    intro x
    refine (askM (ad (ad (ad (ad start I ⟨_,constV⟩) (idxFin (I:=I)) (HMatrix.finImage here)) (idxDec (I:=I)) (HMatrix.decImage here1)) x (glImage24 R here2 here1 here)) _).use ?_
    rintro ⟨⟨⟨⟨_,I⟩,fiI⟩,deI⟩,x⟩; letI : Fintype I := fiI; letI : DecidableEq I := deI; exact one_mul x
  mul_one := by
    intro x
    refine (askM (ad (ad (ad (ad start I ⟨_,constV⟩) (idxFin (I:=I)) (HMatrix.finImage here)) (idxDec (I:=I)) (HMatrix.decImage here1)) x (glImage24 R here2 here1 here)) _).use ?_
    rintro ⟨⟨⟨⟨_,I⟩,fiI⟩,deI⟩,x⟩; letI : Fintype I := fiI; letI : DecidableEq I := deI; exact mul_one x
  npow k a := (by refine (im (ad (ad (ad (ad start I ⟨_,constV⟩) (idxFin (I:=I)) (HMatrix.finImage here)) (idxDec (I:=I)) (HMatrix.decImage here1)) a (glImage24 R here2 here1 here)) _ (glImage24 R (prev here2) (prev here1) (prev here))).pick ?_; rintro ⟨⟨⟨⟨_,I⟩,fiI⟩,deI⟩,a⟩; letI : Fintype I := fiI; letI : DecidableEq I := deI; change GL I R at a; change GL I R; exact a ^ k)
  npow_zero := by
    intro x
    refine (askM (ad (ad (ad (ad start I ⟨_,constV⟩) (idxFin (I:=I)) (HMatrix.finImage here)) (idxDec (I:=I)) (HMatrix.decImage here1)) x (glImage24 R here2 here1 here)) _).use ?_
    rintro ⟨⟨⟨⟨_,I⟩,fiI⟩,deI⟩,x⟩; letI : Fintype I := fiI; letI : DecidableEq I := deI; exact pow_zero x
  npow_succ k := by
    intro x
    refine (askM (ad (ad (ad (ad start I ⟨_,constV⟩) (idxFin (I:=I)) (HMatrix.finImage here)) (idxDec (I:=I)) (HMatrix.decImage here1)) x (glImage24 R here2 here1 here)) _).use ?_
    rintro ⟨⟨⟨⟨_,I⟩,fiI⟩,deI⟩,x⟩; letI : Fintype I := fiI; letI : DecidableEq I := deI; exact pow_succ x k
  div a b := (by refine (im (ad (ad (ad (ad (ad start I ⟨_,constV⟩) (idxFin (I:=I)) (HMatrix.finImage here)) (idxDec (I:=I)) (HMatrix.decImage here1)) a (glImage24 R here2 here1 here)) b (glImage24 R (prev here2) (prev here1) (prev here))) _ (glImage24 R (prev (prev here2)) (prev (prev here1)) (prev (prev here)))).pick ?_; rintro ⟨⟨⟨⟨⟨_,I⟩,fiI⟩,deI⟩,a⟩,b⟩; letI : Fintype I := fiI; letI : DecidableEq I := deI; change GL I R at a; change GL I R at b; change GL I R; exact a / b)
  div_eq_mul_inv := by
    intro x y
    refine (askM (ad (ad (ad (ad (ad start I ⟨_,constV⟩) (idxFin (I:=I)) (HMatrix.finImage here)) (idxDec (I:=I)) (HMatrix.decImage here1)) x (glImage24 R here2 here1 here)) y (glImage24 R (prev here2) (prev here1) (prev here))) _).use ?_
    rintro ⟨⟨⟨⟨⟨_,I⟩,fiI⟩,deI⟩,x⟩,y⟩; letI : Fintype I := fiI; letI : DecidableEq I := deI; exact div_eq_mul_inv x y
  zpow k a := (by refine (im (ad (ad (ad (ad start I ⟨_,constV⟩) (idxFin (I:=I)) (HMatrix.finImage here)) (idxDec (I:=I)) (HMatrix.decImage here1)) a (glImage24 R here2 here1 here)) _ (glImage24 R (prev here2) (prev here1) (prev here))).pick ?_; rintro ⟨⟨⟨⟨_,I⟩,fiI⟩,deI⟩,a⟩; letI : Fintype I := fiI; letI : DecidableEq I := deI; change GL I R at a; change GL I R; exact a ^ k)
  zpow_zero' := by
    intro x
    refine (askM (ad (ad (ad (ad start I ⟨_,constV⟩) (idxFin (I:=I)) (HMatrix.finImage here)) (idxDec (I:=I)) (HMatrix.decImage here1)) x (glImage24 R here2 here1 here)) _).use ?_
    rintro ⟨⟨⟨⟨_,I⟩,fiI⟩,deI⟩,x⟩; letI : Fintype I := fiI; letI : DecidableEq I := deI; exact zpow_zero x
  zpow_succ' k := by
    intro x
    refine (askM (ad (ad (ad (ad start I ⟨_,constV⟩) (idxFin (I:=I)) (HMatrix.finImage here)) (idxDec (I:=I)) (HMatrix.decImage here1)) x (glImage24 R here2 here1 here)) _).use ?_
    rintro ⟨⟨⟨⟨_,I⟩,fiI⟩,deI⟩,x⟩; letI : Fintype I := fiI; letI : DecidableEq I := deI; exact DivInvMonoid.zpow_succ' k x
  zpow_neg' k := by
    intro x
    refine (askM (ad (ad (ad (ad start I ⟨_,constV⟩) (idxFin (I:=I)) (HMatrix.finImage here)) (idxDec (I:=I)) (HMatrix.decImage here1)) x (glImage24 R here2 here1 here)) _).use ?_
    rintro ⟨⟨⟨⟨_,I⟩,fiI⟩,deI⟩,x⟩; letI : Fintype I := fiI; letI : DecidableEq I := deI; exact DivInvMonoid.zpow_neg' k x
  inv_mul_cancel := by
    intro x
    refine (askM (ad (ad (ad (ad start I ⟨_,constV⟩) (idxFin (I:=I)) (HMatrix.finImage here)) (idxDec (I:=I)) (HMatrix.decImage here1)) x (glImage24 R here2 here1 here)) _).use ?_
    rintro ⟨⟨⟨⟨_,I⟩,fiI⟩,deI⟩,x⟩; letI : Fintype I := fiI; letI : DecidableEq I := deI; exact inv_mul_cancel x

end HGL

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem hm_injective : Function.Injective (hm (I := I) (R := R)) := by
  intro x y
  refine (askM (ad (ad (ad (ad (ad start I ⟨_,constV⟩) (idxFin (I:=I)) (HMatrix.finImage here)) (idxDec (I:=I)) (HMatrix.decImage here1)) x (glImage24 R here2 here1 here)) y (glImage24 R (prev here2) (prev here1) (prev here))) _).use ?_; rintro ⟨⟨⟨⟨⟨_,I⟩,fiI⟩,deI⟩,x⟩,y⟩; letI := fiI; letI := deI
  exact Units.ext

@[simp] theorem hm_one : hm (1 : HGL I R) = 1 := by refine (askM (ad (ad (ad start I ⟨_,constV⟩) (idxFin (I:=I)) (HMatrix.finImage here)) (idxDec (I:=I)) (HMatrix.decImage here1)) _).use ?_; rintro ⟨⟨⟨_,I⟩,fiI⟩,deI⟩; letI : Fintype I := fiI; letI : DecidableEq I := deI; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem hm_mul (x y : HGL I R) : hm (x*y) = hm x * hm y := by refine (askM (ad (ad (ad (ad (ad start I ⟨_,constV⟩) (idxFin (I:=I)) (HMatrix.finImage here)) (idxDec (I:=I)) (HMatrix.decImage here1)) x (glImage24 R here2 here1 here)) y (glImage24 R (prev here2) (prev here1) (prev here))) _).use ?_; rintro ⟨⟨⟨⟨⟨_,I⟩,fiI⟩,deI⟩,x⟩,y⟩; letI : Fintype I := fiI; letI : DecidableEq I := deI; rfl

open ShelfModel Transfer Transfer.Prog
private theorem plotImg24 {Γ:Type u} {J:Probe} {C:J→Context Γ} {T:J→Obj.{v}}
    {b:Γ→Type v} (h:∀ i,Val (C i) (T i) b) (f:∀ t,b t) (e:Plot (fun i=>(C i).e)) :
    Plot (fun i => Image.pick (C:=C i) (I:=T i) ⟨b,h i⟩ f) :=
  plot_read Γ b f (A:=T) (e:=fun i=>(C i).e) (h:=fun i=>by
    obtain ⟨j,s,g⟩:=(C i).ok
    exact fits _ _ _ _ _ _ ((C i).sound g) ((h i).get g)) e


private abbrev iCtx24 (I : Obj.{0}) (_h : HIdx I) :=
  ad start I ⟨_,constV⟩
private abbrev fCtx24 (I : Obj.{0}) (h : HIdx I) :=
  ad (iCtx24 I h) (@idxFin I h) (HMatrix.finImage here)
private abbrev dCtx24 (I : Obj.{0}) (h : HIdx I) :=
  ad (fCtx24 I h) (@idxDec I h) (HMatrix.decImage here1)

private theorem pi24 {J:Probe} {t:J→Obj.{0}} (ht:Plot t) {j:∀ i,HIdx (t i)} (_hj:Plot j) :
    Plot (fun i => (iCtx24 (t i) (j i)).e) :=
  plot_push Unit (fun _ => Type) (A:=fun _ : J => fixed (Type))
    (e:=fun _=>Transfer.Prog.empty) (x:=t) (legal_all Transfer.Prog.empty).plot ht

private theorem pf24 {J:Probe} {t:J→Obj.{0}} (ht:Plot t) {j:∀ i,HIdx (t i)} (hj:Plot j) :
    Plot (fun i => (fCtx24 (t i) (j i)).e) :=
  plot_push (Σ _ : Unit, Type) (fun r => Fintype r.2)
    (A:=fun i => FintObj (t i)) (x:=fun i=>@idxFin (t i) (j i)) (pi24 ht hj) hj.1

private theorem pd24 {J:Probe} {t:J→Obj.{0}} (ht:Plot t) {j:∀ i,HIdx (t i)} (hj:Plot j) :
    Plot (fun i => (dCtx24 (t i) (j i)).e) :=
  plot_push (Σ r : (Σ _ : Unit, Type), Fintype r.2) (fun r => DecidableEq r.1.2)
    (A:=fun i=>DecEqObj (t i)) (x:=fun i=>@idxDec (t i) (j i)) (pf24 ht hj) hj.2

private abbrev q24 := Σ r : (Σ s : (Σ _ : Unit, Type), Fintype s.2), DecidableEq r.1.2
private abbrev m24 (S:Type w) (r:q24) := Matrix r.1.1.2 r.1.1.2 S
private def unit24 (S:Type w) [Semiring S] : ∀ r, m24 S r := by
  rintro ⟨⟨⟨_,I⟩,fiI⟩,deI⟩
  letI : Fintype I := fiI
  letI : DecidableEq I := deI
  exact (1 : Matrix I I S)
private theorem shape24 (S:Type w) (I:Obj.{0}) (h:HIdx I) :
    Val (dCtx24 I h) (HMatrix I I S) (m24 S) :=
  (HMatrix.matImage S (C:=dCtx24 I h) (S:=I) (T:=I) here2 here2).val

private def asId24 (S:Type w) [Semiring S] (I:Obj.{0}) (h:HIdx I) : HMatrix I I S :=
  Image.pick (C:=dCtx24 I h) (I:=HMatrix I I S) ⟨m24 S,shape24 S I h⟩ (unit24 S)
private theorem id24_eq (S:Type w) [Semiring S] (I:Obj.{0}) (h:HIdx I) :
    asId24 S I h = (letI := h; (1 : HMatrix I I S)) := rfl

set_option maxHeartbeats 650000 in
private theorem plotId24 (S : Type w) [Semiring S] {J : Probe} {t : J → Obj.{0}}
    (ht : Plot t) {j : ∀ i, HIdx (t i)} (hj : Plot j) :
    Plot (fun i => letI := j i; (1 : HMatrix (t i) (t i) S)) := by
  have a := @plotImg24 q24 J (fun i=>dCtx24 (t i) (j i))
    (fun i=>HMatrix (t i) (t i) S) (m24 S) (fun i=>shape24 S (t i) (j i))
    (unit24 S) (@pd24 J t ht j hj)
  have h : (fun i=>asId24 S (t i) (j i)) =
      (fun i=>letI := j i; (1 : HMatrix (t i) (t i) S)) :=
    funext fun i => id24_eq S (t i) (j i)
  rw [← h]
  exact a

set_option maxHeartbeats 1000000 in
example : Legal (fun (I : Obj.{0}) [HIdx I] (x : HGL I R) => hm (x⁻¹*x)) := by
  have h : (fun (I : Obj.{0}) [HIdx I] (x : HGL I R) => hm (x⁻¹*x)) =
      (fun (I : Obj.{0}) [HIdx I] (_ : HGL I R) => (1 : HMatrix I I R)) := by
    funext I hI x
    exact (congrArg hm (inv_mul_cancel x)).trans hm_one
  rw [h]
  exact legal_fun fun _ t ht => plot_fun fun _ r j hj => plot_fun fun _ s _ _ =>
    (plotId24 R (ht.reindex r) hj).reindex s

end OAI.NumberTheory.RankCircuits.NSA

end
end

-- OAI.NumberTheory.RankCircuits.Grid.KArray3

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA

namespace NF

variable {k : NF} {I : Obj} {J : Obj} {L : Obj}

instance:Zero (Arr I (Arr J (Arr L k.K))):=⟨iconst I 0⟩
instance:One (Arr I (Arr J (Arr L k.K))):=⟨iconst I 1⟩
instance:Add (Arr I (Arr J (Arr L k.K))):=⟨tabOp (tabOp (I:=J) (tabOp (I:=L) (fun x y:k.K=>x+y)))⟩
instance:Sub (Arr I (Arr J (Arr L k.K))):=⟨tabOp (tabOp (I:=J) (tabOp (I:=L) (fun x y:k.K=>x - y)))⟩
instance:Neg (Arr I (Arr J (Arr L k.K))):=⟨fun x=>tabOp (tabOp (I:=J) (tabOp (I:=L) (fun x y:k.K => -x))) x x⟩
instance:Mul (Arr I (Arr J (Arr L k.K))):=⟨tabOp (tabOp (I:=J) (tabOp (I:=L) (fun x y:k.K=>x*y)))⟩
instance:Div (Arr I (Arr J (Arr L k.K))):=⟨tabOp (tabOp (I:=J) (tabOp (I:=L) (fun x y:k.K=>x/y)))⟩
instance:Inv (Arr I (Arr J (Arr L k.K))):=⟨fun x=>tabOp (tabOp (I:=J) (tabOp (I:=L) (fun x y:k.K=>x⁻¹))) x x⟩
variable (x y:(Arr I (Arr J (Arr L k.K)))) (a:I)
theorem stack_zero:(0:(Arr I (Arr J (Arr L k.K)))) a=0:=iconst_apply _ _
theorem stack_one:(1:(Arr I (Arr J (Arr L k.K)))) a=1:=iconst_apply _ _
theorem stack_add:(x+y) a=(x a)+(y a) :=
 (tabLaw _ (tabLaw (I:=J) _ (tabLaw (I:=L) _ (cellAdd k)).1).1).2 x y a
theorem stack_sub:(x - y) a=(x a) - (y a) :=
 (tabLaw _ (tabLaw (I:=J) _ (tabLaw (I:=L) _ (cellSub k)).1).1).2 x y a
theorem stack_neg:(-x) a = -(x a) :=
 (tabLaw _ (tabLaw (I:=J) _ (tabLaw (I:=L) _ (cellNeg k)).1).1).2 x x a
theorem stack_mul:(x*y) a=(x a)*(y a) :=
 (tabLaw _ (tabLaw (I:=J) _ (tabLaw (I:=L) _ (cellMul k)).1).1).2 x y a
theorem stack_div:(x/y) a=(x a)/(y a) :=
 (tabLaw _ (tabLaw (I:=J) _ (tabLaw (I:=L) _ (cellDiv k)).1).1).2 x y a
theorem stack_inv:(x⁻¹) a=(x a)⁻¹ :=
 (tabLaw _ (tabLaw (I:=J) _ (tabLaw (I:=L) _ (cellInv k)).1).1).2 x x a
end NF

end OAI.NumberTheory.RankCircuits.Square

end
end
