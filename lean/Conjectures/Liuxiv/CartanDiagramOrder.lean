import Mathlib

namespace ClassifyCt
open Finset Matrix
open scoped Classical
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℤ
variable {n : ℕ} {A : Mat n}
def Same {r : ℕ} (A : Mat n) (B : Mat r) :=
  ∃ e : Fin n ≃ Fin r, ∀ i j, A i j = B (e i) (e j)
def Aut (A : Mat n) (σ : Equiv.Perm (Fin n)) := ∀ i j, A (σ i) (σ j) = A i j
def Stats (A : Mat n) (c : ℕ) (b : Prop) :=
  Nat.card {σ : Equiv.Perm (Fin n) // Aut A σ} = c ∧
    (∀ σ, Aut A σ → orderOf σ ∣ 2 ∨ orderOf σ = 3) ∧
    ((∃ σ, Aut A σ ∧ orderOf σ = 3) ↔ b)
def TypeList (A : Mat n) :=
  Same A (CartanMatrix.A n) ∨
  (2 ≤ n ∧ Same A (CartanMatrix.B n)) ∨
  (3 ≤ n ∧ Same A (CartanMatrix.C n)) ∨
  (4 ≤ n ∧ Same A (CartanMatrix.D n)) ∨
  Same A (CartanMatrix.E 6) ∨ Same A (CartanMatrix.E 7) ∨ Same A (CartanMatrix.E 8) ∨
  Same A CartanMatrix.F₄ ∨ Same A CartanMatrix.G₂
def edge (A : Mat n) (u v : Fin n) : ℕ := if u = v then 0 else (-A u v).toNat
def Flow (A : Mat n) (w : Fin n → ℤ) :=
  (∀ i, 0 < w i) ∧ ∀ i, ∑ j, (edge A i j : ℤ) * w j < 2 * w i

structure Arms (A : Mat n) (r : ℕ) (p : Fin n) (l c : ℕ → ℕ) (v : ℕ → ℕ → Fin n) : Prop where
  len : ∀ i, i < r → 0 < l i
  coef : ∀ i, i < r → 0 < c i
  cover : ∀ x, x = p ∨ ∃ i j, i < r ∧ j < l i ∧ x = v i j
  ne : ∀ i j, i < r → j < l i → v i j ≠ p
  inj : ∀ i j a b, i < r → j < l i → a < r → b < l a → v i j = v a b → i = a ∧ j = b
  out : ∀ i j, i < r → j < l i → A p (v i j) = if j = 0 then -(c i : ℤ) else 0
  back : ∀ i j, i < r → j < l i → A (v i j) p = if j = 0 then -1 else 0
  on : ∀ i j a b, i < r → j < l i → a < r → b < l a →
    A (v i j) (v a b) = if i = a ∧ j = b then 2 else if i = a ∧ (j+1=b ∨ b+1=j) then -1 else 0

theorem makeFlow (h : A.IsFiniteCartan) : ∃ w, Flow A w := by
  let w : Fin n → ℤ := A.adjugate *ᵥ (fun _ => 1)
  have he (i) : (A *ᵥ w) i = A.det := by
    simp [w, mulVec_mulVec, mul_adjugate]
  let z : Fin n → ℤ := fun i => min (w i) 0
  obtain ⟨d,hd,hpd⟩ := h.exists_posDef
  have hz : z = 0 := by
    by_contra hn
    have hp := hpd.dotProduct_mulVec_pos hn
    rw [star_trivial, ← mulVec_mulVec] at hp
    refine (not_le.mpr hp) (Finset.sum_nonpos ?_)
    intro i _
    rw [mulVec_diagonal]
    by_cases hi : w i < 0
    · have hle : (A *ᵥ w) i ≤ (A *ᵥ z) i := by
        change ∑ j, A i j * w j ≤ ∑ j, A i j * z j
        apply sum_le_sum
        intro j hj
        by_cases hij : i = j
        · subst j
          simp [z,min_eq_left hi.le]
        · exact mul_le_mul_of_nonpos_left (min_le_left _ _) (h.offDiag_nonpos i j hij)
      rw [he] at hle
      exact mul_nonpos_of_nonpos_of_nonneg (min_le_right _ _)
        (mul_nonneg (hd i).le (h.det_pos.le.trans hle))
    · simp [z,min_eq_right (not_lt.mp hi)]
  have hw (i) : 0 ≤ w i := (show z i = 0 from congrFun hz i) ▸ (min_le_left (w i) 0)
  have hrow (i) : ∑ j, (edge A i j : ℤ) * w j < 2 * w i := by
    have hsum : (∑ j, (edge A i j : ℤ) * w j) + (A *ᵥ w) i = 2 * w i := by
      change _ + ∑ j, A i j * w j = _
      rw [← sum_add_distrib, sum_eq_single i]
      · simp [edge, h.diag]
      · intro j _ hn
        simp [edge, Ne.symm hn, Int.toNat_of_nonneg (neg_nonneg.mpr (h.offDiag_nonpos i j (Ne.symm hn)))]
      · simp
    rw [← hsum, he]
    exact lt_add_of_pos_right _ h.det_pos
  refine ⟨w, ?_, hrow⟩
  intro i
  have hh : 0 < 2 * w i := lt_of_le_of_lt
    (sum_nonneg fun j _ => mul_nonneg (Int.natCast_nonneg _) (hw j)) (hrow i)
  omega

def Shape (r : ℕ) (l c : ℕ → ℕ) : Prop :=
  (r = 0) ∨ (r = 1 ∧ (c 0 = 1 ∨ c 0 = 2 ∨ (c 0 = 3 ∧ l 0 = 1))) ∨
  (r = 2 ∧ c 1 = 1 ∧ (c 0 = 1 ∨ (c 0 = 2 ∧ (l 0 = 1 ∨ (l 0 = 2 ∧ l 1 = 1))))) ∨
  (r = 3 ∧ c 0 = 1 ∧ c 1 = 1 ∧ c 2 = 1 ∧ l 0 = 1 ∧
    (l 1 = 1 ∨ (l 1 = 2 ∧ 2 ≤ l 2 ∧ l 2 ≤ 4)))

section
variable {r : ℕ} {p : Fin n} {l c : ℕ → ℕ} {v : ℕ → ℕ → Fin n}
theorem armSwitch (a : Arms A r p l c v) (e : Equiv.Perm ℕ) (he : ∀ i, e i < r ↔ i < r) :
    Arms A r p (l ∘ e) (c ∘ e) (v ∘ e) := by
  refine ⟨fun i hi => a.len _ ((he i).mpr hi), fun i hi => a.coef _ ((he i).mpr hi),
    ?_, fun i j hi hj => a.ne _ _ ((he i).mpr hi) hj, ?_, ?_, ?_, ?_⟩
  · intro x
    rcases a.cover x with h|⟨i,j,hi,hj,rfl⟩
    · exact Or.inl h
    obtain ⟨k,rfl⟩ := e.surjective i
    exact Or.inr ⟨k,j,(he _).mp hi,hj,rfl⟩
  · intro i j u b hi hj hu hb hx
    obtain ⟨h1,h2⟩ := a.inj _ _ _ _ ((he i).mpr hi) hj ((he u).mpr hu) hb hx
    exact ⟨e.injective h1,h2⟩
  · exact fun i j hi hj => a.out _ _ ((he i).mpr hi) hj
  · exact fun i j hi hj => a.back _ _ ((he i).mpr hi) hj
  · intro i j u b hi hj hu hb
    simpa only [Function.comp_apply, e.injective.eq_iff] using
      a.on _ _ _ _ ((he i).mpr hi) hj ((he u).mpr hu) hb

theorem armBound (a : Arms A r p l c v) (w : Fin n → ℤ) (hw : Flow A w) :
    ∑ i ∈ range r, (c i : ℤ) * w (v i 0) < 2 * w p := by
  let f := fun j => (edge A p j : ℤ) * w j
  have hs : ∑ i ∈ range r, (c i : ℤ) * w (v i 0) = ∑ x ∈ (range r).image (fun i => v i 0), f x := by
    rw [sum_image]
    · apply sum_congr rfl
      intro i hi
      have h := mem_range.mp hi
      simp [f,edge,(a.ne i 0 h (a.len i h)).symm,a.out i 0 h (a.len i h)]
    · intro i hi j hj h
      have i' := mem_range.mp hi
      have j' := mem_range.mp hj
      exact (a.inj i 0 j 0 i' (a.len i i') j' (a.len j j') h).1
  rw [hs]
  exact lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun x _ _ => mul_nonneg (Int.natCast_nonneg _) (hw.1 x).le)) (hw.2 p)

end

section
variable {r : ℕ} {l c : ℕ → ℕ} {M : ℤ} {x : ℕ → ℤ}

theorem armLinear (hl : ∀ i, i < r → (l i : ℤ) * M < (l i + 1 : ℤ) * x i)
    (hx : ∀ i, x i ≤ M) (i : ℕ) (hi : i < r) (d : ℕ) (hd : d ≤ l i) :
    (d : ℤ) * M < ((d : ℤ) + 1) * x i := by
  have h : (d : ℤ) ≤ (l i : ℤ) := by exact_mod_cast hd
  nlinarith only [hl i hi, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hx i))]

theorem armTotal (a : ∀ i, i < r → 0 < l i) (b : ∀ i, i < r → 0 < c i)
    (hM : 0 < M) (hs : ∑ i ∈ range r, (c i : ℤ) * x i < 2 * M)
    (hl : ∀ i, i < r → (l i : ℤ) * M < (l i + 1 : ℤ) * x i)
    (hx : ∀ i, x i ≤ M) :
    r ≤ 3 ∧ ∑ i ∈ range r, c i ≤ 3 := by
  have h : ((∑ i ∈ range r, c i : ℕ) : ℤ) * M ≤ 2 * ∑ i ∈ range r, (c i : ℤ) * x i := by
    rw [Nat.cast_sum, Finset.sum_mul, Finset.mul_sum]
    apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    have hh := armLinear hl hx i hi' 1 (a i hi')
    norm_num at hh
    linarith only [mul_le_mul_of_nonneg_left hh.le (Int.natCast_nonneg (c i))]
  have hc : ∑ i ∈ range r, c i ≤ 3 := by
    by_contra! ht
    have h1 : (4 : ℤ) ≤ ↑(∑ i ∈ range r, c i) := by omega
    linarith only [h,hs,mul_le_mul_of_nonneg_right h1 hM.le]
  refine ⟨le_trans ?_ hc,hc⟩
  simpa using (sum_le_sum (s:=range r) (f:=fun _ => 1) (g:=c) fun i hi => b i (mem_range.mp hi))

theorem armShape (a : ∀ i, i < r → 0 < l i) (b : ∀ i, i < r → 0 < c i)
    (hM : 0 < M) (hs : ∑ i ∈ range r, (c i : ℤ) * x i < 2 * M)
    (hl : ∀ i, i < r → (l i : ℤ) * M < (l i + 1 : ℤ) * x i)
    (hx : ∀ i, x i ≤ M) (h2 : r = 2 → c 1 ≤ c 0)
    (h3 : r = 3 → l 0 ≤ l 1 ∧ l 1 ≤ l 2) : Shape r l c := by
  obtain ⟨hr,hc⟩ := armTotal a b hM hs hl hx
  have lin := armLinear hl hx
  interval_cases r
  · exact Or.inl rfl
  · refine Or.inr (Or.inl ⟨rfl, ?_⟩)
    simp at hc hs
    have h := b 0 (by decide)
    have k := a 0 (by decide)
    by_cases c3 : c 0 = 3
    · refine Or.inr (Or.inr ⟨c3,?_⟩)
      rw [c3] at hs
      by_contra hle
      have := lin 0 (by decide) 2 (by omega)
      norm_num at hs this
      omega
    · omega
  · have h := h2 rfl
    have u := b 1 (by decide)
    have v := a 0 (by decide)
    have z := a 1 (by decide)
    simp [sum_range_succ] at hc hs
    have c1 : c 1 = 1 := by omega
    refine Or.inr (Or.inr (Or.inl ⟨rfl,c1,?_⟩))
    by_cases c2 : c 0 = 2
    · refine Or.inr ⟨c2,?_⟩
      rw [c2,c1] at hs
      norm_num at hs
      have hle : l 0 ≤ 2 := by
        by_contra! hg
        have hh := lin 0 (by decide) 3 hg
        have hk := lin 1 (by decide) 1 z
        norm_num at hh hk
        omega
      by_cases hl1 : 2 ≤ l 1
      · by_cases h0 : 2 ≤ l 0
        · have hh := lin 0 (by decide) 2 h0
          have hk := lin 1 (by decide) 2 hl1
          norm_num at hh hk
          omega
        · omega
      · omega
    · omega
  · obtain ⟨le1,le2⟩ := h3 rfl
    have h0 := b 0 (by decide)
    have h1 := b 1 (by decide)
    have h2' := b 2 (by decide)
    have m0 := a 0 (by decide)
    simp [sum_range_succ] at hc hs
    have c0 : c 0 = 1 := by omega
    have c1 : c 1 = 1 := by omega
    have c2 : c 2 = 1 := by omega
    rw [c0,c1,c2] at hs
    norm_num at hs
    have l0 : l 0 = 1 := by
      by_contra hle
      have u := lin 0 (by decide) 2 (by omega)
      have v := lin 1 (by decide) 2 (by omega)
      have w := lin 2 (by decide) 2 (by omega)
      norm_num at u v w
      omega
    refine Or.inr (Or.inr (Or.inr ⟨rfl,c0,c1,c2,l0,?_⟩))
    have u := lin 0 (by decide) 1 m0
    norm_num at u
    have hx1 : l 1 ≤ 2 := by
      by_contra! hle
      have v := lin 1 (by decide) 3 hle
      have w := lin 2 (by decide) 3 (by omega)
      norm_num at v w
      omega
    by_cases hx2 : 2 ≤ l 1
    · by_contra! hg
      have v := lin 1 (by decide) 2 hx2
      have w := lin 2 (by decide) 5 (by omega)
      norm_num at v w
      omega
    · omega

end

theorem statsMove {r c : ℕ} {B : Mat r} {b : Prop} (e : Same A B)
    (h : Stats B c b) : Stats A c b := by
  obtain ⟨f,hf⟩ := e
  have hiff (σ : Equiv.Perm (Fin n)) : Aut A σ ↔ Aut B (f.permCongrHom σ) := by
    change Aut A σ ↔ Aut B (f.permCongr σ)
    constructor
    · intro u i j
      obtain ⟨x,rfl⟩ := f.surjective i
      obtain ⟨y,rfl⟩ := f.surjective j
      simpa only [Equiv.permCongr_apply, Equiv.symm_apply_apply, ← hf] using
        (show A (σ x) (σ y) = A x y from u x y)
    · intro u i j
      simpa only [Equiv.permCongr_apply, Equiv.symm_apply_apply, ← hf] using u (f i) (f j)
  refine ⟨(Nat.card_congr (f.permCongrHom.toEquiv.subtypeEquiv (p:=Aut A) (q:=Aut B) hiff)).trans h.1, ?_, ?_⟩
  · intro σ hσ
    simpa only [MulEquiv.orderOf_eq] using h.2.1 _ ((hiff σ).mp hσ)
  · rw [← h.2.2]
    constructor
    · rintro ⟨σ,hσ,ho⟩
      exact ⟨_,(hiff σ).mp hσ, (f.permCongrHom.orderOf_eq σ).trans ho⟩
    · rintro ⟨τ,hτ,ho⟩
      obtain ⟨σ,rfl⟩ := f.permCongrHom.surjective τ
      exact ⟨σ,(hiff σ).mpr hτ, (f.permCongrHom.orderOf_eq σ).symm.trans ho⟩

theorem invariantW (A : Mat n) (hd : A.det ≠ 0)
    (w : Fin n → ℤ) (d : ℤ) (he : ∀ i, (A *ᵥ w) i = d)
    (σ : Equiv.Perm (Fin n)) (hσ : Aut A σ) (i : Fin n) : w (σ i) = w i := by
  suffices (fun j => w (σ j)) = w from congrFun this i
  apply mulVec_injective_of_det_ne_zero hd
  funext j
  rw [he, ← he (σ j)]
  change ∑ a, A j a * w (σ a) = ∑ a, A (σ j) a * w a
  exact Fintype.sum_equiv σ _ _ (fun a => by rw [hσ j a])


section

theorem wsOne (h : ∀ σ, Aut A σ → σ = 1) : Stats A 1 False := by
  have hid : Aut A 1 := fun _ _ => rfl
  refine ⟨Nat.card_eq_one_iff_unique.mpr ⟨⟨?_⟩,⟨⟨1,hid⟩⟩⟩, ?_, ?_⟩
  · intro x y
    exact Subtype.ext ((h _ x.property).trans (h _ y.property).symm)
  · intro σ hσ
    simp [h σ hσ]
  · simp only [iff_false, not_exists, not_and]
    intro σ hσ
    simp [h σ hσ]

theorem wsTwo (τ : Equiv.Perm (Fin n)) (hne : τ ≠ 1) (hτ : Aut A τ)
    (hsq : τ ^ 2 = 1) (h : ∀ σ, Aut A σ → σ = 1 ∨ σ = τ) : Stats A 2 False := by
  have hid : Aut A 1 := fun _ _ => rfl
  have hdiv (σ : Equiv.Perm (Fin n)) (hσ : Aut A σ) : orderOf σ ∣ 2 := by
    rcases h σ hσ with rfl|rfl
    · simp
    · exact orderOf_dvd_of_pow_eq_one hsq
  refine ⟨Nat.card_eq_two_iff.mpr ⟨⟨1,hid⟩,⟨τ,hτ⟩,?_,?_⟩,
    (fun σ hσ => Or.inl (hdiv σ hσ)), ?_⟩
  · exact fun he => hne (congrArg Subtype.val he.symm)
  · apply Set.eq_univ_of_forall
    intro x
    exact (h _ x.property).imp Subtype.ext Subtype.ext
  · rw [iff_false]
    rintro ⟨σ,hσ,ho⟩
    exact (by decide : ¬ (3:ℕ) ∣ 2) (ho ▸ hdiv σ hσ)

theorem wsRise (h : 2 ≤ n) (σ : Equiv.Perm (Fin n))
    (hstep : ∀ i j, i.val+1 = j.val →
      (σ i).val + 1 = (σ j).val ∨ (σ j).val + 1 = (σ i).val)
    (h0 : σ ⟨0,by omega⟩ < σ ⟨1,by omega⟩) : σ = 1 := by
  have hs (k : ℕ) (hk : k+1<n) : σ ⟨k,by omega⟩ < σ ⟨k+1,hk⟩ := by
    induction k with
    | zero => exact h0
    | succ k ih =>
      have hle := ih (by omega)
      have h1 := hstep ⟨k,by omega⟩ ⟨k+1,by omega⟩ rfl
      have h2 := hstep ⟨k+1,by omega⟩ ⟨k+1+1,by omega⟩ rfl
      have hne : σ ⟨k,by omega⟩ ≠ σ ⟨k+1+1,by omega⟩ := σ.injective.ne (by simp only [Ne, Fin.ext_iff]; omega)
      omega
  have hmono : StrictMono σ := by
    cases n with
    | zero => omega
    | succ n =>
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      exact hs i.val (by omega)
  exact Equiv.Perm.ext (fun i => congrFun hmono.eq_id i)

theorem wsChain (h : 2 ≤ n) (σ : Equiv.Perm (Fin n))
    (hstep : ∀ i j, i.val+1 = j.val →
      (σ i).val + 1 = (σ j).val ∨ (σ j).val + 1 = (σ i).val) :
    σ = 1 ∨ σ = Fin.revPerm := by
  by_cases h0 : σ ⟨0,by omega⟩ < σ ⟨1,by omega⟩
  · exact Or.inl (wsRise h σ hstep h0)
  have he : Fin.revPerm * σ = 1 := by
    apply wsRise h
    · intro i j hij
      have := hstep i j hij
      simp only [Equiv.Perm.mul_apply,Fin.revPerm_apply, Fin.val_rev]
      omega
    · have := hstep ⟨0,by omega⟩ ⟨1,by omega⟩ rfl
      simp only [Equiv.Perm.mul_apply,Fin.revPerm_apply, Fin.lt_def, Fin.val_rev]
      omega
  right
  have hh : Fin.revPerm * Fin.revPerm = (1 : Equiv.Perm (Fin n)) :=
    Equiv.Perm.ext fun i => Fin.rev_involutive i
  exact mul_left_cancel (he.trans hh.symm)

theorem wsA (n : ℕ) (h : 0 < n) :
    Stats (CartanMatrix.A n) (if n=1 then 1 else 2) False := by
  split
  next hn =>
    subst n
    exact wsOne (fun _ _ => Subsingleton.elim _ _)
  next hn =>
    have hn2 : 2 ≤ n := by omega
    apply wsTwo Fin.revPerm
    · intro he
      have h0 := Equiv.congr_fun he (⟨0,by omega⟩ : Fin n)
      simp only [Fin.revPerm_apply, Equiv.Perm.one_apply, Fin.ext_iff, Fin.val_rev] at h0
      omega
    · intro i j
      simp only [CartanMatrix.A, of_apply, Fin.revPerm_apply, Fin.ext_iff, Fin.val_rev]
      split_ifs <;> omega
    · rw [sq]
      exact Equiv.Perm.ext fun i => Fin.rev_involutive i
    · intro σ hσ
      apply wsChain hn2
      intro i j hij
      have he := hσ i j
      simp only [CartanMatrix.A, of_apply] at he
      split_ifs at he <;> omega

theorem wsBOne (n : ℕ) (h : 2 ≤ n) (σ : Equiv.Perm (Fin n))
    (hσ : Aut (CartanMatrix.B n) σ) : σ = 1 := by
  have step (i j : Fin n) (hij : i.val + 1 = j.val) :
      (σ i).val + 1 = (σ j).val ∨ (σ j).val + 1 = (σ i).val := by
    have he := hσ i j
    simp only [CartanMatrix.B, of_apply] at he
    split_ifs at he <;> omega
  rcases wsChain h σ step with he|he
  · exact he
  · subst σ
    have he := hσ ⟨n-2,by omega⟩ ⟨n-1,by omega⟩
    simp only [CartanMatrix.B, of_apply, Fin.revPerm_apply, Fin.ext_iff, Fin.val_rev] at he
    split_ifs at he <;> omega

theorem wsB (n : ℕ) (h : 2 ≤ n) : Stats (CartanMatrix.B n) 1 False :=
  wsOne (wsBOne n h)

theorem wsC (n : ℕ) (h : 3 ≤ n) : Stats (CartanMatrix.C n) 1 False := by
  rw [← CartanMatrix.B_transpose]
  exact wsOne (fun σ hσ => wsBOne n (by omega) σ (fun i j => hσ j i))

def wsEdge (n i j : ℕ) : Prop :=
  (i+1=j ∧ j+1<n) ∨ (j+1=i ∧ i+1<n) ∨ (i+3=n ∧ j+1=n) ∨ (j+3=n ∧ i+1=n)

theorem wsDCoeff (h : 4 ≤ n) (i j : Fin n) :
    CartanMatrix.D n i j = if i = j then 2 else if wsEdge n i.val j.val then -1 else 0 := by
  simp only [CartanMatrix.D, of_apply, wsEdge]
  split_ifs <;> omega

theorem wsDAut (h : 4 ≤ n) (σ : Equiv.Perm (Fin n)) :
    Aut (CartanMatrix.D n) σ ↔
      ∀ i j, wsEdge n (σ i).val (σ j).val ↔ wsEdge n i.val j.val := by
  constructor
  · intro hσ i j
    have he := hσ i j
    simp only [wsDCoeff h, σ.injective.eq_iff] at he
    by_cases hij : i = j
    · subst j
      unfold wsEdge
      omega
    · simp only [hij, ↓reduceIte] at he
      split_ifs at he <;> simp_all
  · intro hσ i j
    simp only [wsDCoeff h, σ.injective.eq_iff, hσ]

theorem wsTwin (h : 5 ≤ n) (i j : Fin n) (hne : i ≠ j)
    (he : ∀ k : Fin n, wsEdge n i.val k.val ↔ wsEdge n j.val k.val) :
    n ≤ i.val + 2 := by
  by_contra! hlt
  have h1 : wsEdge n j.val (i.val + 1) :=
    (he ⟨i.val+1,by omega⟩).mp (Or.inl ⟨rfl, by omega⟩)
  simp only [Fin.ext_iff, ne_eq] at hne
  unfold wsEdge at h1
  by_cases hz : i.val = 0
  · have hj : j.val = 2 := by omega
    have h3 : wsEdge n i.val 3 :=
      (he ⟨3,by omega⟩).mpr (Or.inl ⟨by simp [hj], by simp; omega⟩)
    unfold wsEdge at h3
    omega
  · have h2 : wsEdge n j.val (i.val - 1) :=
      (he ⟨i.val-1,by omega⟩).mp (Or.inr (Or.inl ⟨by simp; omega, by omega⟩))
    unfold wsEdge at h2
    omega

theorem wsDFix (h : 5 ≤ n) (σ : Equiv.Perm (Fin n)) (ha : Aut (CartanMatrix.D n) σ)
    (hf : ∀ i, n ≤ i.val + 2 → σ i = i) : σ = 1 := by
  have he := (wsDAut (by omega) σ).mp ha
  let fixed (k : ℕ) := ∀ i : Fin n, k ≤ i.val → σ i = i
  have init : fixed (n-2) := fun i hi => hf i (by omega)
  have step (k : ℕ) (hk : k < n-2) (_ : 0 ≤ k) (ih : fixed (k+1)) : fixed k := by
    intro i hi
    by_cases hii : k+1 ≤ i.val
    · exact ih i hii
    let j : Fin n := ⟨k+1,by omega⟩
    have hj : j.val = k+1 := rfl
    have he' := (he i j).mpr (by unfold wsEdge; omega)
    rw [ih j (by omega)] at he'
    by_cases heq : k+1 ≤ (σ i).val
    · exact σ.injective (ih (σ i) heq)
    · apply Fin.ext
      unfold wsEdge at he'
      omega
  have all := Nat.decreasingInduction' (motive := fixed) step (Nat.zero_le _) init
  exact Equiv.Perm.ext (fun i => all i (Nat.zero_le _))


theorem wsDLong (h : 5 ≤ n) : Stats (CartanMatrix.D n) 2 False := by
  let u : Fin n := ⟨n-2, by omega⟩
  let v : Fin n := ⟨n-1, by omega⟩
  have hu : u.val = n-2 := rfl
  have hv : v.val = n-1 := rfl
  have huv : u ≠ v := by omega
  let τ := Equiv.swap u v
  have ht : Aut (CartanMatrix.D n) τ := by
    apply (wsDAut (by omega) τ).mpr
    intro i j
    simp only [τ, Equiv.swap_apply_def]
    split_ifs <;> unfold wsEdge <;> omega
  have hn : τ ≠ 1 := by
    intro he
    have he' := Equiv.congr_fun he u
    simp [τ, Ne.symm huv] at he'
  apply wsTwo τ hn ht (by rw [sq]; exact Equiv.swap_mul_self _ _)
  intro σ hσ
  have he := (wsDAut (by omega) σ).mp hσ
  have hh (k : Fin n) : wsEdge n (σ u).val k.val ↔ wsEdge n (σ v).val k.val := by
    obtain ⟨l,rfl⟩ := σ.surjective k
    rw [he,he]
    unfold wsEdge
    omega
  have hne := σ.injective.ne huv
  have h1 := wsTwin h _ _ hne hh
  have h2 := wsTwin h _ _ hne.symm (fun k => (hh k).symm)
  by_cases h3 : σ u = u
  · left
    have h4 : σ v = v := by omega
    apply wsDFix h σ hσ
    intro i hi
    rcases (show i = u ∨ i = v by omega) with rfl | rfl
    · exact h3
    · exact h4
  · right
    have h4 : σ u = v := by omega
    have h5 : σ v = u := by omega
    have hm : Aut (CartanMatrix.D n) (τ*σ) := fun i j => (ht _ _).trans (hσ i j)
    have heq : τ*σ = 1 := by
      apply wsDFix h _ hm
      intro i hi
      rcases (show i = u ∨ i = v by omega) with hi|hi
      · rw [hi, Equiv.Perm.mul_apply, h4]
        exact Equiv.swap_apply_right _ _
      · rw [hi, Equiv.Perm.mul_apply, h5]
        exact Equiv.swap_apply_left _ _
    exact mul_left_cancel (heq.trans (Equiv.swap_mul_self u v).symm)

theorem wsD4Aut (σ : Equiv.Perm (Fin 4)) :
    Aut (CartanMatrix.D 4) σ ↔ σ 1 = 1 := by
  have hchar : ∀ i j : Fin 4,
      CartanMatrix.D 4 i j = if i = j then 2 else if i = 1 ∨ j = 1 then -1 else 0 := by
    intro i j
    simp only [CartanMatrix.D, of_apply, Fin.ext_iff, Fin.val_one]
    split_ifs <;> omega
  constructor
  · intro h
    have he (i : Fin 4) (hi : i ≠ 1) : σ 1 = 1 ∨ σ i = 1 := by
      have hh := h i 1
      simp only [hchar, σ.injective.eq_iff, hi, ↓reduceIte, or_true] at hh
      by_contra! hne
      simp [hne.1,hne.2] at hh
    by_contra hn
    have heq := σ.injective (((he 0 (by decide)).resolve_left hn).trans
      ((he 2 (by decide)).resolve_left hn).symm)
    exact (by decide : (0 : Fin 4) ≠ 2) heq
  · intro h i j
    have hh (k : Fin 4) : σ k = 1 ↔ k = 1 := by
      simpa only [h] using (show σ k = σ 1 ↔ k = 1 from σ.injective.eq_iff)
    simp only [hchar, hh, σ.injective.eq_iff]

theorem wsD4Order (σ : Equiv.Perm (Fin 4)) (h : σ 1 = 1) :
    orderOf σ ∣ 2 ∨ orderOf σ = 3 := by
  have he : ∀ a b c : Fin 4, a ≠ 1 → b ≠ 1 → c ≠ 1 → a ≠ b → a ≠ c → b ≠ c →
      let f : Fin 4 → Fin 4 := ![a,1,b,c]
      (∀ i, f (f i) = i) ∨ ((∀ i, f (f (f i)) = i) ∧ a ≠ 0) := by decide
  have h0 (i : Fin 4) (hi : i ≠ 1) : σ i ≠ 1 := fun hh =>
    hi (σ.injective (hh.trans h.symm))
  have hf : (fun i => σ i) = ![σ 0,1,σ 2,σ 3] := by
    funext i
    fin_cases i <;> simp [h]
  have hit := he (σ 0) (σ 2) (σ 3) (h0 _ (by decide)) (h0 _ (by decide)) (h0 _ (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
  rw [← hf] at hit
  rcases hit with hh|⟨hh,hne⟩
  · left
    apply orderOf_dvd_of_pow_eq_one
    rw [sq]
    exact Equiv.Perm.ext hh
  · right
    refine orderOf_eq_prime ?_ ?_
    · rw [pow_succ, sq]
      exact Equiv.Perm.ext hh
    · intro heq
      exact hne (Equiv.congr_fun heq 0)

theorem wsD4 : Stats (CartanMatrix.D 4) 6 True := by
  refine ⟨?_, (fun σ h => wsD4Order σ ((wsD4Aut σ).mp h)), ?_⟩
  · let e := Equiv.Perm.subtypeEquivSubtypePerm (fun i : Fin 4 => i ≠ 1)
    have h (σ : Equiv.Perm (Fin 4)) :
        Aut (CartanMatrix.D 4) σ ↔ ∀ i : Fin 4, ¬i ≠ 1 → σ i = i := by simp [wsD4Aut]
    rw [Nat.card_congr ((Equiv.subtypeEquivRight h).trans e.symm), Nat.card_perm,
      Nat.card_eq_fintype_card]
    decide
  · rw [iff_true]
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 2 3
    refine ⟨σ, (wsD4Aut _).mpr (by decide), orderOf_eq_prime ?_ ?_⟩
    · exact Equiv.Perm.ext (by decide)
    · exact fun he => (by decide : σ 0 ≠ 0) (Equiv.congr_fun he 0)

theorem wsD (n : ℕ) (h : 4 ≤ n) :
    Stats (CartanMatrix.D n) (if n=4 then 6 else 2) (n=4) := by
  by_cases he : n=4
  · subst n
    simpa using wsD4
  · simpa [he] using (wsDLong (n:=n) (by omega))

end

section avChains

variable {w : Fin n → ℤ} {x y z a : Fin n}

lemma avFlip (hf : A.IsFiniteCartan) (h : A x y < 0) : A y x < 0 := by
  have hne : y ≠ x := by rintro rfl; rw [hf.diag] at h; omega
  exact lt_of_le_of_ne (hf.offDiag_nonpos _ _ hne) (mt (hf.zero_comm _ _).mp h.ne)

lemma avPos (hw : Flow A w) (x y : Fin n) : 0 ≤ (edge A x y : ℤ) * w y :=
  mul_nonneg (by omega) (hw.1 y).le

lemma avWt (hf : A.IsFiniteCartan) (h : A x y < 0) : (edge A x y : ℤ) = -A x y := by
  have hne : x ≠ y := by rintro rfl; rw [hf.diag] at h; omega
  rw [edge, ite_eq_right hne, Int.toNat_of_nonneg (by omega)]

lemma avOne (hf : A.IsFiniteCartan) (hw : Flow A w) (h : A x y < 0) :
    w y < 2 * w x ∧ (w x ≤ w y → A x y = -1) := by
  have h1 := lt_of_le_of_lt
    (single_le_sum (s := univ) (fun j _ => avPos hw x j) (mem_univ y)) (hw.2 x)
  rw [avWt hf h] at h1
  have h2 := hw.1 y
  constructor
  · nlinarith
  · intro hxy
    by_contra hbad
    have h3 : 2 ≤ -A x y := by omega
    nlinarith

lemma avTail (hf : A.IsFiniteCartan) (hw : Flow A w) (ha : A x a < 0) (hwa : w x ≤ w a)
    (hy : A x y < 0) (hya : y ≠ a) :
    w a + w y < 2 * w x ∧ A x y = -1 ∧
      ∀ z, A x z < 0 → z ≠ a → z = y := by
  let f := fun j => (edge A x j : ℤ) * w j
  have hf0 : ∀ j, 0 ≤ f j := avPos hw x
  have hsum : ∑ j, f j < 2 * w x := hw.2 x
  have hfa : f a = w a := by
    dsimp only [f]
    rw [avWt hf ha, (avOne hf hw ha).2 hwa, neg_neg, one_mul]
  have hfy : w y ≤ f y := by
    dsimp only [f]
    rw [avWt hf hy]
    nlinarith [hw.1 y]
  rw [← add_sum_erase _ _ (mem_univ a), hfa,
    ← add_sum_erase _ _ (show y ∈ univ.erase a from mem_erase.mpr ⟨hya, mem_univ _⟩)] at hsum
  have hrem : 0 ≤ ∑ j ∈ (univ.erase a).erase y, f j := sum_nonneg fun j _ => hf0 j
  have hy2 := (avOne hf hw (avFlip hf hy)).1
  refine ⟨by omega, ?_, ?_⟩
  · have hlt : f y < 2 * w y := by omega
    dsimp only [f] at hlt
    rw [avWt hf hy] at hlt
    by_contra hbad
    have h3 : 2 ≤ -A x y := by omega
    nlinarith [hw.1 y]
  · intro z hz hza
    by_contra hzy
    have hzt := single_le_sum (s := (univ.erase a).erase y) (fun j _ => hf0 j)
      (mem_erase.mpr ⟨hzy, mem_erase.mpr ⟨hza, mem_univ _⟩⟩)
    have hfz : w z ≤ f z := by
      dsimp only [f]
      rw [avWt hf hz]
      nlinarith [hw.1 z]
    have hz2 := (avOne hf hw (avFlip hf hz)).1
    omega

def avPath (A : Mat n) (w : Fin n → ℤ) (a x : Fin n) (l : ℕ) (v : ℕ → Fin n) : Prop :=
  0 < l ∧ v 0 = x ∧ (l : ℤ) * w a < (l + 1 : ℤ) * w x ∧
  ∀ j, j < l →
    let u := if j = 0 then a else v (j-1)
    A (v j) u = -1 ∧ w (v j) ≤ w u ∧ (j ≠ 0 → w (v j) < w u) ∧
    ∀ y, A (v j) y < 0 → y ≠ u → j+1 < l ∧ v (j+1) = y ∧ A (v j) y = -1

lemma avMake (hf : A.IsFiniteCartan) (hw : Flow A w) (N : ℕ)
    (ha : A x a < 0) (hwa : w x ≤ w a) (hn : w x ≤ N) :
    ∃ l v, avPath A w a x l v := by
  induction N generalizing x a with
  | zero => have := hw.1 x; omega
  | succ N ih =>
    obtain ⟨hx,he⟩ := avOne hf hw ha
    by_cases hy : ∃ y, A x y < 0 ∧ y ≠ a
    · obtain ⟨y,hy,hya⟩ := hy
      obtain ⟨hsmall,hm,hu⟩ := avTail hf hw ha hwa hy hya
      have hdec : w y < w x := by omega
      obtain ⟨l,v,hl,hv,hineq,hstep⟩ := ih (avFlip hf hy) hdec.le (by omega)
      let V : ℕ → Fin n := fun j => Nat.casesOn j x v
      refine ⟨l+1, V, by omega, rfl, ?_, ?_⟩
      · push_cast
        nlinarith [mul_lt_mul_of_pos_left hsmall (show 0 < (l : ℤ)+1 by omega)]
      · intro j hj
        cases j with
        | zero =>
          refine ⟨he hwa, hwa, fun hn => (hn rfl).elim, ?_⟩
          intro z hz hza
          obtain rfl := hu z hz hza
          exact ⟨by omega,hv,hm⟩
        | succ j =>
          have ho := hstep j (by omega)
          have hu' : V (j+1-1) = (if j = 0 then x else v (j-1)) := by
            cases j <;> simp [V]
          simp only [Nat.succ_ne_zero, ↓reduceIte, hu']
          exact ⟨ho.1, ho.2.1, fun _ => by
            by_cases h : j = 0
            · subst j
              change w (v 0) < w (if 0 = (0:ℕ) then x else v (0-1))
              simpa [hv] using hdec
            exact ho.2.2.1 h, fun z hz hza => by
              obtain ⟨h1,h2,h3⟩ := ho.2.2.2 z hz hza
              exact ⟨by omega,h2,h3⟩⟩
    · refine ⟨1, fun _ => x, by omega, rfl, by simpa using hx, ?_⟩
      intro j hj
      have : j = 0 := by omega
      subst j
      exact ⟨he hwa, hwa, fun hn => (hn rfl).elim, fun z hz hza => (hy ⟨z,hz,hza⟩).elim⟩

lemma avNeg (hf : A.IsFiniteCartan) (hne : x ≠ y) (hn : A x y ≠ 0) :
    A x y < 0 := lt_of_le_of_ne (hf.offDiag_nonpos _ _ hne) hn

lemma avUni (hf : A.IsFiniteCartan) (hw : Flow A w) (ha : A x a < 0) (hwa : w x ≤ w a)
    (hy : A x y < 0) (hwy : w x ≤ w y) : y = a := by
  by_contra h
  have := (avTail hf hw ha hwa hy h).1
  omega

lemma avAssemble (hf : A.IsFiniteCartan) (hi : A.IsIndecomposable) (hw : Flow A w)
    (p : Fin n) (hm : ∀ i, w i ≤ w p) (r : ℕ) (g : ℕ → Fin n)
    (len : ℕ → ℕ) (v : ℕ → ℕ → Fin n) (hg : ∀ i, i < r → A p (g i) < 0)
    (hgi : ∀ i a, i < r → a < r → g i = g a → i = a)
    (hgs : ∀ x, A p x < 0 → ∃ i, i < r ∧ g i = x)
    (hpath : ∀ i, i < r → avPath A w p (g i) (len i) (v i)) :
    Arms A r p len (fun i => edge A p (g i)) v := by
  let U := fun i j => if j = 0 then p else v i (j-1)
  have step (i j : ℕ) (hi : i < r) (hj : j < len i) :
      A (v i j) (U i j) = -1 ∧ w (v i j) ≤ w (U i j) ∧
      (j ≠ 0 → w (v i j) < w (U i j)) ∧
      ∀ y, A (v i j) y < 0 → y ≠ U i j → j+1 < len i ∧ v i (j+1) = y ∧ A (v i j) y = -1 :=
    (hpath i hi).2.2.2 j hj
  have hne (i j : ℕ) (hi : i < r) (hj : j < len i) : v i j ≠ p := by
    intro h
    by_cases h0 : j = 0
    · subst j
      rw [(hpath i hi).2.1] at h
      have := hg i hi
      rw [h, hf.diag] at this
      omega
    have hs := (step i j hi hj).2.2.1 h0
    rw [h] at hs
    exact not_lt_of_ge (hm _) hs
  have hinj (i j a b : ℕ) (hi : i < r) (hj : j < len i) (ha : a < r) (hb : b < len a)
      (he : v i j = v a b) : i = a ∧ j = b := by
    induction j generalizing b with
    | zero =>
      cases b with
      | zero =>
        rw [(hpath i hi).2.1, (hpath a ha).2.1] at he
        exact ⟨hgi i a hi ha he,rfl⟩
      | succ b =>
        obtain ⟨h1,h2,_⟩ := step i 0 hi hj
        rw [he] at h1 h2
        obtain ⟨h3,h4,_⟩ := step a (b+1) ha hb
        have hu := avUni hf hw (by rw [h1]; omega : A (v a (b+1)) (U i 0) < 0) h2
          (by rw [h3]; omega) h4
        exact (hne a b ha (by omega) (by simpa [U] using hu)).elim
    | succ j ih =>
      obtain ⟨h1,h2,_⟩ := step i (j+1) hi hj
      rw [he] at h1 h2
      obtain ⟨h3,h4,_⟩ := step a b ha hb
      have hu := avUni hf hw (by rw [h1]; omega : A (v a b) (U i (j+1)) < 0) h2
        (by rw [h3]; omega) h4
      cases b with
      | zero => exact (hne i j hi (by omega) (by simpa [U] using hu.symm)).elim
      | succ b =>
        obtain ⟨h1,h2⟩ := ih b (by omega) (by omega) (by simpa [U] using hu.symm)
        exact ⟨h1, congrArg Nat.succ h2⟩
  have back (i j : ℕ) (hi : i < r) (hj : j < len i) :
      A (v i j) p = if j = 0 then -1 else 0 := by
    obtain ⟨h1,h2,_⟩ := step i j hi hj
    cases j with
    | zero => exact h1
    | succ j =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      by_contra he
      have hu := avUni hf hw (by rw [h1]; omega : A (v i (j+1)) (U i (j+1)) < 0) h2
        (avNeg hf (hne i _ hi hj) he) (hm _)
      exact hne i j hi (by omega) (by simpa [U] using hu.symm)
  refine ⟨fun i h => (hpath i h).1, ?_, ?_, hne, hinj, ?_, back, ?_⟩
  · intro i hi
    have := avWt hf (hg i hi)
    have := hg i hi
    omega
  · intro z
    have hr := (isIndecomposable_iff_reflTransGen A).mp hi p z
    induction hr with
    | refl => exact Or.inl rfl
    | @tail x y _ hxy ih =>
      by_cases he : x = y
      · exact he ▸ ih
      have ha := avNeg hf he hxy
      rcases ih with rfl | ⟨i,j,hi,hj,rfl⟩
      · obtain ⟨i,hi,hg⟩ := hgs y ha
        exact Or.inr ⟨i,0,hi,(hpath i hi).1,hg.symm.trans (hpath i hi).2.1.symm⟩
      · by_cases hy : y = U i j
        · by_cases hj0 : j = 0
          · exact Or.inl (by simpa [U, hj0] using hy)
          · exact Or.inr ⟨i,j-1,hi,by omega,by simpa [U,hj0] using hy⟩
        obtain ⟨hlt,hy,_⟩ := (step i j hi hj).2.2.2 y ha hy
        exact Or.inr ⟨i,j+1,hi,hlt,hy.symm⟩
  · intro i j hi hj
    by_cases hj0 : j = 0
    · subst j
      rw [(hpath i hi).2.1, avWt hf (hg i hi)]
      simp
    rw [ite_eq_right hj0, hf.zero_comm]
    simpa [hj0] using back i j hi hj
  · intro i j a b hi hj ha hb
    obtain ⟨h1,h2,h3,h4⟩ := step i j hi hj
    by_cases he : i = a ∧ j = b
    · rw [ite_eq_left he, he.1, he.2, hf.diag]
    rw [ite_eq_right he]
    have hdiff : v i j ≠ v a b := fun h => he (hinj _ _ _ _ hi hj ha hb h)
    by_cases hy : v a b = U i j
    · have hj0 : j ≠ 0 := by
        intro hj0
        exact hne a b ha hb (by simpa [U,hj0] using hy)
      have hr : v i (j-1) = v a b := by simpa [U,hj0] using hy.symm
      obtain ⟨he1,he2⟩ := hinj _ _ _ _ hi (by omega) ha hb hr
      rw [ite_eq_left (show i = a ∧ (j + 1 = b ∨ b + 1 = j) from ⟨he1,Or.inr (by omega)⟩), hy]
      exact h1
    by_cases ht : A (v i j) (v a b) < 0
    · obtain ⟨hlt,hh,hc⟩ := h4 _ ht hy
      obtain ⟨he1,he2⟩ := hinj _ _ _ _ hi hlt ha hb hh
      rw [ite_eq_left (show i = a ∧ (j + 1 = b ∨ b + 1 = j) from ⟨he1,Or.inl he2⟩)]
      exact hc
    have hz : A (v i j) (v a b) = 0 := by
      have := hf.offDiag_nonpos _ _ hdiff
      omega
    rw [hz, ite_eq_right]
    rintro ⟨rfl, hab | hab⟩
    · subst b
      have hrev := (step i (j+1) hi hb).1
      rw [hf.zero_comm] at hz
      simp only [U, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hrev
      omega
    · subst j
      exact hy (by simp [U])

theorem avArms (A : Mat n) (hf : A.IsFiniteCartan) (hi : A.IsIndecomposable)
    (w : Fin n → ℤ) (hw : Flow A w) (p : Fin n) (hm : ∀ i, w i ≤ w p) :
    ∃ (r : ℕ) (l c : ℕ → ℕ) (v : ℕ → ℕ → Fin n),
      Arms A r p l c v ∧
      (∀ i, i < r → (l i : ℤ) * w p < (l i + 1 : ℤ) * w (v i 0)) := by
  let T := univ.filter (fun x => A p x < 0)
  let g := fun i : ℕ => if h : i < T.card then (T.equivFin.symm ⟨i,h⟩).val else p
  have hg (i : ℕ) (hi : i < T.card) : A p (g i) < 0 := by
    dsimp only [g]
    rw [dite_eq_left hi]
    exact (mem_filter.mp (T.equivFin.symm ⟨i,hi⟩).property).2
  have hi' (i a : ℕ) (hi : i < T.card) (ha : a < T.card) (he : g i = g a) : i = a := by
    dsimp only [g] at he
    rw [dite_eq_left hi, dite_eq_left ha] at he
    exact congrArg Fin.val (T.equivFin.symm.injective (Subtype.ext he))
  have hs (x : Fin n) (hx : A p x < 0) : ∃ i, i < T.card ∧ g i = x := by
    let y : T := ⟨x, mem_filter.mpr ⟨mem_univ _,hx⟩⟩
    refine ⟨(T.equivFin y).val,(T.equivFin y).isLt,?_⟩
    dsimp only [g]
    rw [dite_eq_left (T.equivFin y).isLt, Fin.eta, Equiv.symm_apply_apply]
  have hex (i : ℕ) : ∃ l v, i < T.card → avPath A w p (g i) l v := by
    by_cases hi : i < T.card
    · obtain ⟨l,v,h⟩ := avMake hf hw (w p).toNat (avFlip hf (hg i hi)) (hm _) (by
        have := hm (g i)
        omega)
      exact ⟨l,v,fun _ => h⟩
    exact ⟨0,fun _ => p,fun h => (hi h).elim⟩
  choose l v hpath using hex
  refine ⟨T.card,l,fun i => edge A p (g i),v,
    avAssemble hf hi hw p hm T.card g l v hg hi' hs hpath,?_⟩
  intro i hi
  rw [(hpath i hi).2.1]
  exact (hpath i hi).2.2.1

end avChains

section

variable {r : ℕ} {p : Fin n} {l c : ℕ → ℕ} {v : ℕ → ℕ → Fin n}

theorem ocShape (hf : A.IsFiniteCartan) (a : Arms A r p l c v)
    (N : ℕ) (B : Mat N) (D : ℕ → ℕ → ℤ) (q : ℕ) (w : ℕ → ℕ → ℕ)
    (he : ∀ i j, B i j = D i.val j.val)
    (hq : q < N)
    (hbound : ∀ i j, i < r → j < l i → w i j < N)
    (hs : ∀ k < N, k = q ∨ ∃ i j, i < r ∧ j < l i ∧ k = w i j)
    (hdiag : D q q = 2)
    (hout : ∀ i j, i < r → j < l i →
      D q (w i j) = (if j = 0 then -(c i : ℤ) else 0) ∧
      D (w i j) q = (if j = 0 then -1 else 0))
    (hon : ∀ i j u b, i < r → j < l i → u < r → b < l u →
      D (w i j) (w u b) =
        if i = u ∧ j = b then 2 else if i = u ∧ (j+1=b ∨ b+1=j) then -1 else 0) :
    n = N ∧ Same A B := by
  have hex (x : Fin n) : ∃ y : Fin N, (x = p ∧ y.val = q) ∨
      ∃ i j, i < r ∧ j < l i ∧ x = v i j ∧ y.val = w i j := by
    rcases a.cover x with h | ⟨i, j, hi, hj, h⟩
    · exact ⟨⟨q, hq⟩, .inl ⟨h, rfl⟩⟩
    · exact ⟨⟨w i j, hbound i j hi hj⟩, .inr ⟨i, j, hi, hj, h, rfl⟩⟩
  choose g hg using hex
  have gp : (g p).val = q := by
    rcases hg p with h | ⟨i, j, hi, hj, h, _⟩
    · exact h.2
    · exact (a.ne i j hi hj h.symm).elim
  have gv (i j : ℕ) (hi : i < r) (hj : j < l i) : (g (v i j)).val = w i j := by
    rcases hg (v i j) with h | ⟨u, b, hu, hb, h, hw⟩
    · exact (a.ne i j hi hj h.1).elim
    · obtain ⟨rfl, rfl⟩ := a.inj i j u b hi hj hu hb h
      exact hw
  have hm (x y : Fin n) : A x y = B (g x) (g y) := by
    rw [he]
    rcases a.cover x with rfl | ⟨i, j, hi, hj, rfl⟩ <;>
      rcases a.cover y with rfl | ⟨u, b, hu, hb, rfl⟩
    · rw [gp, hdiag, hf.diag]
    · rw [gp, gv u b hu hb, (hout u b hu hb).1, a.out u b hu hb]
    · rw [gp, gv i j hi hj, (hout i j hi hj).2, a.back i j hi hj]
    · rw [gv i j hi hj, gv u b hu hb, hon i j u b hi hj hu hb, a.on i j u b hi hj hu hb]
  have hi : Function.Injective g := by
    intro x y h
    by_contra hxy
    have hn := hf.offDiag_nonpos x y hxy
    rw [hm, h, ← hm, hf.diag] at hn
    omega
  have hu : Function.Surjective g := by
    intro y
    rcases hs y.val y.isLt with h | ⟨i, j, hi, hj, h⟩
    · exact ⟨p, Fin.ext (gp.trans h.symm)⟩
    · exact ⟨v i j, Fin.ext ((gv i j hi hj).trans h.symm)⟩
  let e := Equiv.ofBijective g ⟨hi, hu⟩
  exact ⟨by simpa using Fintype.card_congr e, e, hm⟩

def ocA (i j : ℕ) : ℤ :=
  if i = j then 2 else if i + 1 = j ∨ j + 1 = i then -1 else 0

theorem ocA0 (hf : A.IsFiniteCartan) (a : Arms A 0 p l c v) :
    Same A (CartanMatrix.A n) := by
  have h := ocShape hf a 1 (CartanMatrix.A 1) ocA 0 (fun _ _ => 0)
    (by intros; simp [CartanMatrix.A, ocA, Fin.ext_iff])
    (by decide) (by intros; omega) (by intros; left; omega)
    (by decide) (by intros; omega) (by intros; omega)
  exact h.1.symm ▸ h.2

theorem ocA1 (hf : A.IsFiniteCartan) (a : Arms A 1 p l c v) (h : c 0 = 1) :
    Same A (CartanMatrix.A n) := by
  have he : n = l 0 + 1 ∧ Same A (CartanMatrix.A (l 0 + 1)) := by
    apply ocShape hf a _ _ ocA 0 (fun _ j => j+1)
    · intros; simp [CartanMatrix.A, ocA, Fin.ext_iff]
    · omega
    · intro i j hi hj
      have : i = 0 := by omega
      subst i
      omega
    · intro k hk
      by_cases h0 : k = 0
      · exact .inl h0
      · exact .inr ⟨0, k-1, by omega, by omega, by omega⟩
    · rfl
    · intro i j hi hj
      have : i = 0 := by omega
      subst i
      simp [ocA, h]
    · intro i j u b hi hj hu hb
      simp only [ocA]
      split_ifs <;> omega
  rw [← he.1] at he
  exact he.2

theorem ocA2 (hf : A.IsFiniteCartan) (a : Arms A 2 p l c v) (h : c 0 = 1) (h' : c 1 = 1) :
    Same A (CartanMatrix.A n) := by
  have he : n = l 0 + l 1 + 1 ∧ Same A (CartanMatrix.A (l 0 + l 1 + 1)) := by
    apply ocShape hf a _ _ ocA (l 1) (fun i j => if i = 0 then l 1+j+1 else l 1-(j+1))
    · intros; simp [CartanMatrix.A, ocA, Fin.ext_iff]
    · omega
    · intro i j hi hj
      split
      · subst i; omega
      · omega
    · intro k hk
      rcases lt_trichotomy k (l 1) with h0 | h0 | h0
      · exact .inr ⟨1, l 1-(k+1), by omega, by omega, by simp; omega⟩
      · exact .inl h0
      · exact .inr ⟨0, k-(l 1+1), by omega, by omega, by simp; omega⟩
    · simp [ocA]
    · intro i j hi hj
      interval_cases i <;> simp [ocA, h, h'] <;> grind
    · intro i j u b hi hj hu hb
      interval_cases i <;> interval_cases u <;> simp [ocA] <;> grind
  rw [← he.1] at he
  exact he.2

def ocB (N i j : ℕ) : ℤ :=
  if i = j then 2 else if i+1 = j then if j = N-1 then -2 else -1
  else if j+1 = i then -1 else 0

theorem ocB2 (hf : A.IsFiniteCartan) (a : Arms A 2 p l c v)
    (h : c 0 = 2) (h' : c 1 = 1) (hl : l 0 = 1) :
    2 ≤ n ∧ Same A (CartanMatrix.B n) := by
  have he : n = l 1 + 2 ∧ Same A (CartanMatrix.B (l 1 + 2)) := by
    apply ocShape hf a _ _ (ocB (l 1+2)) (l 1) (fun i j => if i = 0 then l 1+1 else l 1-(j+1))
    · intros; simp [CartanMatrix.B, ocB, Fin.ext_iff]
    · omega
    · intro i j hi hj
      split <;> omega
    · intro k hk
      rcases lt_trichotomy k (l 1) with h0 | h0 | h0
      · exact .inr ⟨1, l 1-(k+1), by omega, by omega, by simp; omega⟩
      · exact .inl h0
      · exact .inr ⟨0, 0, by omega, by omega, by simp; omega⟩
    · simp [ocB]
    · intro i j hi hj
      interval_cases i <;> simp [ocB, h, h'] <;> grind
    · intro i j u b hi hj hu hb
      interval_cases i <;> interval_cases u <;> simp [ocB] <;> grind
  exact ⟨by omega, he.1.symm ▸ he.2⟩

def ocC (N i j : ℕ) : ℤ :=
  if i = j then 2 else if i+1 = j then -1
  else if j+1 = i then if i = N-1 then -2 else -1 else 0

theorem ocC1 (hf : A.IsFiniteCartan) (a : Arms A 1 p l c v)
    (h : c 0 = 2) (hl : 2 ≤ l 0) : 3 ≤ n ∧ Same A (CartanMatrix.C n) := by
  have he : n = l 0 + 1 ∧ Same A (CartanMatrix.C (l 0 + 1)) := by
    apply ocShape hf a _ _ (ocC (l 0+1)) (l 0) (fun _ j => l 0-(j+1))
    · intros; simp [CartanMatrix.C, ocC, Fin.ext_iff]
    · omega
    · intros; omega
    · intro k hk
      by_cases h0 : k = l 0
      · exact .inl h0
      · exact .inr ⟨0, l 0-(k+1), by omega, by omega, by omega⟩
    · simp [ocC]
    · intro i j hi hj
      interval_cases i; simp [ocC, h]; grind
    · intro i j u b hi hj hu hb
      interval_cases i; interval_cases u; simp [ocC]; grind
  exact ⟨by omega, he.1.symm ▸ he.2⟩

def ocD (N i j : ℕ) : ℤ :=
  if i = j then 2 else if N ≤ 2 then 0
  else if i+1 = j ∧ j+2 < N then -1
  else if j+1 = i ∧ i+2 < N then -1
  else if i+3 = N ∧ (j+2 = N ∨ j+1 = N) then -1
  else if j+3 = N ∧ (i+2 = N ∨ i+1 = N) then -1 else 0

theorem ocD3 (hf : A.IsFiniteCartan) (a : Arms A 3 p l c v)
    (h0 : c 0 = 1) (h1 : c 1 = 1) (h2 : c 2 = 1) (hl : l 0 = 1) (hl' : l 1 = 1) :
    4 ≤ n ∧ Same A (CartanMatrix.D n) := by
  have hp : 0 < l 2 := a.len 2 (by decide)
  have he : n = l 2 + 3 ∧ Same A (CartanMatrix.D (l 2 + 3)) := by
    apply ocShape hf a _ _ (ocD (l 2+3)) (l 2)
      (fun i j => if i = 2 then l 2-(j+1) else l 2+i+1)
    · intros; simp [CartanMatrix.D, ocD, Fin.ext_iff]
    · omega
    · intro i j hi hj
      split <;> omega
    · intro k hk
      rcases lt_trichotomy k (l 2) with hk' | hk' | hk'
      · exact .inr ⟨2, l 2-(k+1), by omega, by omega, by simp; omega⟩
      · exact .inl hk'
      · by_cases h : k = l 2 + 1
        · exact .inr ⟨0, 0, by omega, by omega, by simp; omega⟩
        · exact .inr ⟨1, 0, by omega, by omega, by simp; omega⟩
    · simp [ocD]
    · intro i j hi hj
      interval_cases i <;> simp [ocD, h0, h1, h2] <;> grind
    · intro i j u b hi hj hu hb
      interval_cases i <;> interval_cases u <;> simp [ocD] <;> grind
  exact ⟨by omega, he.1.symm ▸ he.2⟩

def ocE (i j : ℕ) : ℤ :=
  if i = j then 2
  else if (i = 0 ∧ j = 2) ∨ (j = 0 ∧ i = 2) ∨
    (i = 1 ∧ j = 3) ∨ (j = 1 ∧ i = 3) ∨
    (2 ≤ i ∧ i+1 = j) ∨ (2 ≤ j ∧ j+1 = i) then -1 else 0

theorem ocE3 (hf : A.IsFiniteCartan) (a : Arms A 3 p l c v)
    (h0 : c 0 = 1) (h1 : c 1 = 1) (h2 : c 2 = 1) (hl : l 0 = 1) (hl' : l 1 = 2) :
    Same A (CartanMatrix.E (l 2+4)) := by
  refine (ocShape hf a (l 2+4) (CartanMatrix.E (l 2+4)) ocE 3
    (fun i j => if i = 2 then j+4 else if i = 0 then 1 else if j = 0 then 2 else 0)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_).2
  · intros; simp only [CartanMatrix.E, Matrix.of_apply, ocE, Fin.ext_iff]
  · omega
  · intro i j hi hj
    split_ifs <;> grind
  · intro k hk
    by_cases h : k < 4
    · interval_cases k
      · exact .inr ⟨1, 1, by omega, by omega, rfl⟩
      · exact .inr ⟨0, 0, by omega, by omega, rfl⟩
      · exact .inr ⟨1, 0, by omega, by omega, rfl⟩
      · exact .inl rfl
    · exact .inr ⟨2, k-4, by omega, by omega, by simp; omega⟩
  · rfl
  · intro i j hi hj
    interval_cases i <;> simp [ocE, h0, h1, h2] <;> grind
  · intro i j u b hi hj hu hb
    interval_cases i <;> interval_cases u <;> simp [ocE] <;> grind

theorem ocB1 (hf : A.IsFiniteCartan) (a : Arms A 1 p l c v)
    (h : c 0 = 2) (hl : l 0 = 1) : 2 ≤ n ∧ Same A (CartanMatrix.B n) := by
  have he : n = 2 ∧ Same A (CartanMatrix.B 2) := by
    apply ocShape hf a _ _ (ocB 2) 0 (fun _ _ => 1)
    · intro i j; fin_cases i <;> fin_cases j <;> rfl
    · decide
    · intros; decide
    · intro k hk
      interval_cases k
      · exact .inl rfl
      · exact .inr ⟨0, 0, by omega, by omega, rfl⟩
    · rfl
    · intro i j hi hj
      interval_cases i
      simp [ocB, h]
      grind
    · intro i j u b hi hj hu hb
      interval_cases i
      interval_cases u
      simp [ocB]
      grind
  exact ⟨by omega, he.1.symm ▸ he.2⟩

def ocF (i j : ℕ) : ℤ :=
  if i = j then 2 else if i = 1 ∧ j = 2 then -2 else if i+1 = j ∨ j+1 = i then -1 else 0

theorem ocF2 (hf : A.IsFiniteCartan) (a : Arms A 2 p l c v)
    (h : c 0 = 2) (h' : c 1 = 1) (hl : l 0 = 2) (hl' : l 1 = 1) :
    Same A CartanMatrix.F₄ := by
  refine (ocShape hf a 4 CartanMatrix.F₄ ocF 1
    (fun i j => if i = 0 then j+2 else 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_).2
  · intro i j; fin_cases i <;> fin_cases j <;> rfl
  · decide
  · intro i j hi hj
    split <;> grind
  · intro k hk
    interval_cases k
    · exact .inr ⟨1, 0, by omega, by omega, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨0, 0, by omega, by omega, rfl⟩
    · exact .inr ⟨0, 1, by omega, by omega, rfl⟩
  · rfl
  · intro i j hi hj
    interval_cases i <;> simp [ocF, h, h'] <;> grind
  · intro i j u b hi hj hu hb
    interval_cases i <;> interval_cases u <;> simp [ocF]
    grind

def ocG (i j : ℕ) : ℤ :=
  if i = j then 2 else if i = 0 then -3 else -1

theorem ocG1 (hf : A.IsFiniteCartan) (a : Arms A 1 p l c v)
    (h : c 0 = 3) (hl : l 0 = 1) : Same A CartanMatrix.G₂ := by
  refine (ocShape hf a 2 CartanMatrix.G₂ ocG 0
    (fun _ _ => 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_).2
  · intro i j; fin_cases i <;> fin_cases j <;> rfl
  · decide
  · intros; decide
  · intro k hk
    interval_cases k
    · exact .inl rfl
    · exact .inr ⟨0, 0, by omega, by omega, rfl⟩
  · rfl
  · intro i j hi hj
    interval_cases i
    simp [ocG, h]
    grind
  · intro i j u b hi hj hu hb
    interval_cases i
    interval_cases u
    simp [ocG]
    grind

theorem ocList (A : Mat n) (hf : A.IsFiniteCartan) (r : ℕ) (p : Fin n)
    (l c : ℕ → ℕ) (v : ℕ → ℕ → Fin n) (a : Arms A r p l c v)
    (h : (r = 0) ∨ (r = 1 ∧ (c 0 = 1 ∨ c 0 = 2 ∨ (c 0 = 3 ∧ l 0 = 1))) ∨
      (r = 2 ∧ c 1 = 1 ∧ (c 0 = 1 ∨ (c 0 = 2 ∧ (l 0 = 1 ∨ (l 0 = 2 ∧ l 1 = 1))))) ∨
      (r = 3 ∧ c 0 = 1 ∧ c 1 = 1 ∧ c 2 = 1 ∧ l 0 = 1 ∧
        (l 1 = 1 ∨ (l 1 = 2 ∧ 2 ≤ l 2 ∧ l 2 ≤ 4)))) : TypeList A := by
  unfold TypeList
  rcases h with rfl | ⟨rfl, h⟩ | ⟨rfl, h1, h⟩ | ⟨rfl, h0, h1, h2, hl, h⟩
  · exact .inl (ocA0 hf a)
  · rcases h with h | h | ⟨h, hl⟩
    · exact .inl (ocA1 hf a h)
    · by_cases hl : l 0 = 1
      · exact .inr (.inl (ocB1 hf a h hl))
      · have := a.len 0 (by decide)
        exact .inr (.inr (.inl (ocC1 hf a h (by omega))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (ocG1 hf a h hl))))))))
  · rcases h with h | ⟨h, hl | ⟨hl, hl'⟩⟩
    · exact .inl (ocA2 hf a h h1)
    · exact .inr (.inl (ocB2 hf a h h1 hl))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (ocF2 hf a h h1 hl hl'))))))))
  · right; right; right
    rcases h with h | ⟨h, hmin, hmax⟩
    · exact .inl (ocD3 hf a h0 h1 h2 hl h)
    · right
      have ht := ocE3 hf a h0 h1 h2 hl h
      have he : l 2 + 4 = 6 ∨ l 2 + 4 = 7 ∨ l 2 + 4 = 8 := by omega
      rcases he with he | he | he
      · rw [he] at ht
        exact .inl ht
      · rw [he] at ht
        exact .inr (.inl ht)
      · rw [he] at ht
        exact .inr (.inr (.inl ht))

end

section

theorem ocKeep (e : Equiv.Perm ℕ) (r : ℕ) (he : ∀ i, r ≤ i → e i = i) :
    ∀ i, e i < r ↔ i < r := by
  intro i
  constructor
  · intro h
    by_contra! hi
    rw [he i hi] at h
    omega
  · intro h
    by_contra! hi
    have := e.injective (he _ hi)
    omega

theorem ocSort (r : ℕ) (l c : ℕ → ℕ) (hr : r ≤ 3) :
    ∃ e : Equiv.Perm ℕ, (∀ i, e i < r ↔ i < r) ∧ (r = 2 → c (e 1) ≤ c (e 0)) ∧
      (r = 3 → l (e 0) ≤ l (e 1) ∧ l (e 1) ≤ l (e 2)) := by
  by_cases h2 : r = 2
  · subst r
    by_cases h : c 1 ≤ c 0
    · exact ⟨1, fun _ => Iff.rfl, fun _ => h, by omega⟩
    · refine ⟨Equiv.swap 0 1, ocKeep _ _ ?_, ?_, by omega⟩
      · intro i hi
        exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
      · simp; omega
  by_cases h3 : r = 3
  · subst r
    have hs (i j : ℕ) (hi : i < 3) (hj : j < 3) (x : ℕ) (hx : 3 ≤ x) :
        Equiv.swap i j x = x := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
    have h : l 0 ≤ l 1 ∧ l 1 ≤ l 2 ∨ l 0 ≤ l 2 ∧ l 2 ≤ l 1 ∨
        l 1 ≤ l 0 ∧ l 0 ≤ l 2 ∨ l 1 ≤ l 2 ∧ l 2 ≤ l 0 ∨
        l 2 ≤ l 0 ∧ l 0 ≤ l 1 ∨ l 2 ≤ l 1 ∧ l 1 ≤ l 0 := by omega
    rcases h with h | h | h | h | h | h
    · exact ⟨1, fun _ => Iff.rfl, by omega, fun _ => h⟩
    · exact ⟨Equiv.swap 1 2, ocKeep _ _ (hs _ _ (by decide) (by decide)), by omega,
        fun _ => by simpa [Equiv.swap_apply_def] using h⟩
    · exact ⟨Equiv.swap 0 1, ocKeep _ _ (hs _ _ (by decide) (by decide)), by omega,
        fun _ => by simpa [Equiv.swap_apply_def] using h⟩
    · refine ⟨Equiv.swap 0 1 * Equiv.swap 1 2, ocKeep _ _ ?_, by omega,
        fun _ => by simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_def] using h⟩
      intro i hi
      rw [Equiv.Perm.mul_apply, hs 1 2 (by decide) (by decide) i hi,
        hs 0 1 (by decide) (by decide) i hi]
    · refine ⟨Equiv.swap 1 2 * Equiv.swap 0 1, ocKeep _ _ ?_, by omega,
        fun _ => by simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_def] using h⟩
      intro i hi
      rw [Equiv.Perm.mul_apply, hs 0 1 (by decide) (by decide) i hi,
        hs 1 2 (by decide) (by decide) i hi]
    · exact ⟨Equiv.swap 0 2, ocKeep _ _ (hs _ _ (by decide) (by decide)), by omega,
        fun _ => by simpa [Equiv.swap_apply_def] using h⟩
  · exact ⟨1, fun _ => Iff.rfl, by omega, by omega⟩

end

theorem avFinish (A : Mat n) (_hn : 0 < n) (h : TypeList A)
    (hm : ∀ {r c : ℕ} {B : Mat r} {b : Prop}, Same A B → Stats B c b → Stats A c b)
    (a : Stats (CartanMatrix.A n) (if n=1 then 1 else 2) False)
    (bb : 2 ≤ n → Stats (CartanMatrix.B n) 1 False)
    (cc : 3 ≤ n → Stats (CartanMatrix.C n) 1 False)
    (dd : 4 ≤ n → Stats (CartanMatrix.D n) (if n=4 then 6 else 2) (n=4))
    (four : Stats (CartanMatrix.D 4) 6 True)
    (six : Stats (CartanMatrix.E 6) 2 False)
    (seven : Stats (CartanMatrix.E 7) 1 False)
    (eight : Stats (CartanMatrix.E 8) 1 False)
    (ff : Stats CartanMatrix.F₄ 1 False)
    (gg : Stats CartanMatrix.G₂ 1 False) :
      let same := fun {r : ℕ} (B : Matrix (Fin r) (Fin r) ℤ) =>
        ∃ e : Fin n ≃ Fin r, ∀ i j, A i j = B (e i) (e j)
      let aut := fun σ : Equiv.Perm (Fin n) => ∀ i j, A (σ i) (σ j) = A i j
      let size := Nat.card { σ : Equiv.Perm (Fin n) // aut σ }
      ((same (CartanMatrix.A n) ∧ size = (if n = 1 then 1 else 2)) ∨
       (2 ≤ n ∧ same (CartanMatrix.B n) ∧ size = 1) ∨
       (3 ≤ n ∧ same (CartanMatrix.C n) ∧ size = 1) ∨
       (4 ≤ n ∧ same (CartanMatrix.D n) ∧ size = (if n = 4 then 6 else 2)) ∨
       (same (CartanMatrix.E 6) ∧ size = 2) ∨
       (same (CartanMatrix.E 7) ∧ size = 1) ∨
       (same (CartanMatrix.E 8) ∧ size = 1) ∨
       (same CartanMatrix.F₄ ∧ size = 1) ∨
       (same CartanMatrix.G₂ ∧ size = 1)) ∧
      (∀ σ, aut σ → orderOf σ ∣ 2 ∨ orderOf σ = 3) ∧
      ((∃ σ, aut σ ∧ orderOf σ = 3) ↔ same (CartanMatrix.D 4)) := by
  have rev (ht : Same A (CartanMatrix.D 4)) := (hm ht four).2.2.mpr trivial
  have hh {c : ℕ} (st : Stats A c False) :
      (∀ σ, Aut A σ → orderOf σ ∣ 2 ∨ orderOf σ = 3) ∧
      ((∃ σ, Aut A σ ∧ orderOf σ = 3) ↔ Same A (CartanMatrix.D 4)) :=
    ⟨st.2.1, fun he => (st.2.2.mp he).elim, rev⟩
  rcases h with ha | ⟨hn,hb⟩ | ⟨hn,hc⟩ | ⟨hn,hd⟩ | h6 | h7 | h8 | hf | hg
  · exact ⟨.inl ⟨ha,(hm ha a).1⟩, hh (hm ha a)⟩
  · have st := hm hb (bb hn)
    exact ⟨.inr (.inl ⟨hn,hb,st.1⟩), hh st⟩
  · have st := hm hc (cc hn)
    exact ⟨.inr (.inr (.inl ⟨hn,hc,st.1⟩)), hh st⟩
  · have st := hm hd (dd hn)
    refine ⟨.inr (.inr (.inr (.inl ⟨hn,hd,st.1⟩))), st.2.1, ?_, rev⟩
    intro hx
    have he := st.2.2.mp hx
    subst n
    exact hd
  · have st := hm h6 six
    exact ⟨.inr (.inr (.inr (.inr (.inl ⟨h6,st.1⟩)))), hh st⟩
  · have st := hm h7 seven
    exact ⟨.inr (.inr (.inr (.inr (.inr (.inl ⟨h7,st.1⟩))))), hh st⟩
  · have st := hm h8 eight
    exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨h8,st.1⟩)))))), hh st⟩
  · have st := hm hf ff
    exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨hf,st.1⟩))))))), hh st⟩
  · have st := hm hg gg
    exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨hg,st.1⟩))))))), hh st⟩
section
open CartanMatrix

def six (i : Fin 6) : Fin 6 := ![5,1,4,3,2,0] i

def sixE : Equiv.Perm (Fin 6) :=
  ⟨six, six, show ∀ i, six (six i) = i by decide, show ∀ i, six (six i) = i by decide⟩

theorem excSix : Stats (E 6) 2 False := by
  let w : Fin 6 → ℤ := ![24,33,45,63,45,24]
  have he : ∀ i, ((E 6) *ᵥ w) i = 3 := by unfold w; decide
  have hg : ∀ i j, E 6 (six i) (six j) = E 6 i j := by intro i; fin_cases i <;> decide
  refine wsTwo sixE (fun heq => (by decide : six 0 ≠ 0) (DFunLike.congr_fun heq 0)) hg ?_ ?_
  · rw [sq]
    apply Equiv.ext
    intro i
    exact (show ∀ x, six (six x) = x by decide) i
  intro σ hσ
  have hh := invariantW (E 6) (by rw [E₆_det]; decide) w 3 he σ hσ
  have htest : ∀ i j u : Fin 6, w u = w 0 → w j = w i → E 6 j u = E 6 i 0 →
      (u = 0 → j = i) ∧ (u ≠ 0 → j = six i) := by
    unfold w
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  have eq (i) := htest i (σ i) (σ 0) (hh 0) (hh i) (hσ i 0)
  by_cases h : σ 0 = 0
  · exact Or.inl (Equiv.ext fun i => (eq i).1 h)
  · exact Or.inr (Equiv.ext fun i => (eq i).2 h)

theorem excE₇ : Stats (E 7) 1 False := by
  let w : Fin 7 → ℤ := ![34,49,66,96,75,52,27]
  have he : ∀ i, ((E 7) *ᵥ w) i = 2 := by unfold w; decide
  have hu : ∀ i j, w i = w j → i = j := by unfold w; decide
  exact wsOne fun σ hσ => Equiv.ext fun i => hu _ i
    (invariantW (E 7) (by rw [E₇_det]; decide) w 2 he σ hσ i)

theorem excE₈ : Stats (E 8) 1 False := by
  let w : Fin 8 → ℤ := ![46,68,91,135,110,84,57,29]
  have he : ∀ i, ((E 8) *ᵥ w) i = 1 := by unfold w; decide
  have hu : ∀ i j, w i = w j → i = j := by unfold w; decide
  exact wsOne fun σ hσ => Equiv.ext fun i => hu _ i
    (invariantW (E 8) (by rw [E₈_det]; decide) w 1 he σ hσ i)

theorem excF₄ : Stats (F₄) 1 False := by
  let w : Fin 4 → ℤ := ![11,21,15,8]
  have he : ∀ i, ((F₄) *ᵥ w) i = 1 := by unfold w; decide
  have hu : ∀ i j, w i = w j → i = j := by unfold w; decide
  exact wsOne fun σ hσ => Equiv.ext fun i => hu _ i
    (invariantW (F₄) (by rw [F₄_det]; decide) w 1 he σ hσ i)

theorem excG₂ : Stats (G₂) 1 False := by
  let w : Fin 2 → ℤ := ![5,3]
  have he : ∀ i, ((G₂) *ᵥ w) i = 1 := by unfold w; decide
  have hu : ∀ i j, w i = w j → i = j := by unfold w; decide
  exact wsOne fun σ hσ => Equiv.ext fun i => hu _ i
    (invariantW (G₂) (by rw [G₂_det]; decide) w 1 he σ hσ i)

end
theorem classifyNow (A : Mat n) (hn : 0 < n) (hf : A.IsFiniteCartan) (hi : A.IsIndecomposable) :
    TypeList A := by
  obtain ⟨w,hw⟩ := makeFlow hf
  obtain ⟨p,_,hp⟩ := exists_max_image univ w ⟨⟨0,hn⟩,mem_univ _⟩
  have hm (i) := hp i (mem_univ _)
  obtain ⟨r,l,c,v,a,hw'⟩ := avArms A hf hi w hw p hm
  have h := armTotal a.len a.coef (hw.1 p) (armBound a w hw) hw' (fun i => hm (v i 0))
  obtain ⟨e,he,h2,h3⟩ := ocSort r l c h.1
  have a' := armSwitch a e he
  apply ocList A hf r p (l ∘ e) (c ∘ e) (v ∘ e) a'
  exact armShape a'.len a'.coef (hw.1 p) (armBound a' w hw)
    (fun i hi => hw' (e i) ((he i).mpr hi)) (fun i => hm (v (e i) 0)) h2 h3

end ClassifyCt

theorem Conjectures.Liuxiv.CartanDiagramOrder : (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ), 0 < n →
      A.IsFiniteCartan → A.IsIndecomposable →
      let same := fun {r : ℕ} (B : Matrix (Fin r) (Fin r) ℤ) =>
        ∃ e : Fin n ≃ Fin r, ∀ i j, A i j = B (e i) (e j)
      let aut := fun σ : Equiv.Perm (Fin n) => ∀ i j, A (σ i) (σ j) = A i j
      let size := Nat.card { σ : Equiv.Perm (Fin n) // aut σ }
      ((same (CartanMatrix.A n) ∧ size = (if n = 1 then 1 else 2)) ∨
       (2 ≤ n ∧ same (CartanMatrix.B n) ∧ size = 1) ∨
       (3 ≤ n ∧ same (CartanMatrix.C n) ∧ size = 1) ∨
       (4 ≤ n ∧ same (CartanMatrix.D n) ∧ size = (if n = 4 then 6 else 2)) ∨
       (same (CartanMatrix.E 6) ∧ size = 2) ∨
       (same (CartanMatrix.E 7) ∧ size = 1) ∨
       (same (CartanMatrix.E 8) ∧ size = 1) ∨
       (same CartanMatrix.F₄ ∧ size = 1) ∨
       (same CartanMatrix.G₂ ∧ size = 1)) ∧
      (∀ σ, aut σ → orderOf σ ∣ 2 ∨ orderOf σ = 3) ∧
      ((∃ σ, aut σ ∧ orderOf σ = 3) ↔ same (CartanMatrix.D 4))) := by
  intro n A hn hf hi
  exact ClassifyCt.avFinish A hn (ClassifyCt.classifyNow A hn hf hi)
    ClassifyCt.statsMove (ClassifyCt.wsA n hn) (ClassifyCt.wsB n) (ClassifyCt.wsC n)
    (ClassifyCt.wsD n) ClassifyCt.wsD4 ClassifyCt.excSix ClassifyCt.excE₇
    ClassifyCt.excE₈ ClassifyCt.excF₄ ClassifyCt.excG₂
