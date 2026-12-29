import Mathlib

section
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

private theorem cuNil (S : Submodule ℂ (Module.End ℂ V)) (hm : S * S ≤ S)
    (ht : ∀ z ∈ S, LinearMap.trace ℂ V z = 0) (a : Module.End ℂ V) (ha : a ∈ S) :
    IsNilpotent a := by
  classical
  let C := S ⊓ (Subalgebra.centralizer ℂ ({a} : Set (Module.End ℂ V))).toSubmodule
  have hac : a ∈ C := ⟨ha, (Subalgebra.mem_centralizer_iff ℂ).mpr (by
    intro g hg
    rw [Set.mem_singleton_iff.mp hg])⟩
  have hac' (b : Module.End ℂ V) (hb : b ∈ C) : Commute a b :=
    (Subalgebra.mem_centralizer_iff ℂ).mp hb.2 a rfl
  have mul (b c : Module.End ℂ V) (hb : b ∈ C) (hc : c ∈ C) : b * c ∈ C := by
    refine ⟨hm (Submodule.mul_mem_mul hb.1 hc.1), (Subalgebra.mem_centralizer_iff ℂ).mpr ?_⟩
    intro g hg
    rw [Set.mem_singleton_iff.mp hg]
    exact (hac' b hb).mul_right (hac' c hc)
  let F := fun n : ℕ => C * Submodule.span ℂ ({a ^ n} : Set (Module.End ℂ V))
  have hdec : Antitone F := by
    apply antitone_nat_of_succ_le
    intro n x hx
    obtain ⟨b,hb,rfl⟩ := Submodule.mem_mul_span_singleton.mp hx
    exact Submodule.mem_mul_span_singleton.mpr ⟨b*a,mul b a hb hac, by rw [pow_succ',mul_assoc]⟩
  obtain ⟨n,hn⟩ := IsArtinian.monotone_stabilizes (R := ℂ) (M := Module.End ℂ V) ⟨F,hdec⟩
  have he : F n = F (n+1+(n+1)) := hn _ (by omega)
  have hpow : a ^ (n+1) ∈ F n :=
    Submodule.mem_mul_span_singleton.mpr ⟨a,hac,(pow_succ' a n).symm⟩
  rw [he] at hpow
  obtain ⟨b,hb,hb'⟩ := Submodule.mem_mul_span_singleton.mp hpow
  let x := a ^ (n+1)
  rw [pow_add, ← mul_assoc] at hb'
  change b*x*x = x at hb'
  have hx : x ∈ C := by
    suffices ∀ k : ℕ, a ^ (k+1) ∈ C from this n
    intro k
    induction k with
    | zero => simpa using hac
    | succ m ih => rw [pow_succ]; exact mul _ _ ih hac
  have hcomm : x * b = b * x := (hac' b hb).pow_left (n+1)
  have hi : IsIdempotentElem (b*x) := by
    change b*x*(b*x) = b*x
    rw [← mul_assoc, mul_assoc b x b, hcomm, mul_assoc, hb']
  have hz : b*x = 0 := (LinearMap.IsIdempotentElem.trace_eq_zero_iff hi).mp (ht _ (mul b x hb hx).1)
  rw [hz, zero_mul] at hb'
  exact ⟨n+1,hb'.symm⟩


private theorem cuRad (S : Submodule ℂ (Module.End ℂ V)) (hm : S * S ≤ S)
    (nil : ∀ a ∈ S, IsNilpotent a) : ∃ n : ℕ, S ^ (n+1) = ⊥ := by
  classical
  let F := fun n : ℕ => S ^ (n+1)
  have dec : Antitone F := by
    apply antitone_nat_of_succ_le
    intro n
    unfold F
    rw [pow_succ S (n+1),pow_succ S n,mul_assoc]
    exact mul_le_mul_right hm _
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes (R := ℂ) (M := Module.End ℂ V) ⟨F,dec⟩
  have he : S * F n = F n := by
    change S * S ^ (n+1) = _
    rw [← pow_succ' S (n+1)]
    exact (hn (n+1) (by omega)).symm
  refine ⟨n, ?_⟩
  by_contra hne
  obtain ⟨N, ⟨eq,ne⟩, hmin⟩ := wellFounded_lt.has_min
    {N : Submodule ℂ (Module.End ℂ V) | S * N = N ∧ N ≠ ⊥} ⟨F n,he,hne⟩
  have powN (k : ℕ) : S ^ k * N = N := by
    induction k with
    | zero => rw [pow_zero S, one_mul]
    | succ k ih => rw [pow_succ S k, mul_assoc, eq, ih]
  let I := fun x : Module.End ℂ V => F n * Submodule.span ℂ {x}
  have hgood : ∃ x ∈ N, I x ≠ ⊥ := by
    by_contra! hbad
    apply ne
    rw [← le_bot_iff]
    apply le_trans (le_of_eq (powN (n+1)).symm)
    apply Submodule.mul_le.mpr
    intro a ha x hx
    rw [← hbad x hx]
    exact Submodule.mem_mul_span_singleton.mpr ⟨a,ha,rfl⟩
  obtain ⟨x,hx,hI⟩ := hgood
  have le : I x ≤ N := by
    have he' : F n * N = N := powN _
    exact (mul_le_mul_right (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx)) (F n)).trans he'.le
  have ee : I x = N := by
    refine le.eq_of_not_lt (hmin _ ⟨?_,hI⟩)
    unfold I
    rw [← mul_assoc,he]
  have hx' : x ∈ I x := ee.symm ▸ hx
  obtain ⟨a,ha,hax⟩ := Submodule.mem_mul_span_singleton.mp hx'
  have sub : F n ≤ S := by simpa [F] using dec (Nat.zero_le n)
  obtain ⟨k,hk⟩ := nil a (sub ha)
  have hp (j : ℕ) : a ^ j * x = x := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, mul_assoc, hax, ih]
  have h0 := hp k
  rw [hk,zero_mul] at h0
  apply hI
  unfold I
  rw [← h0]
  simp

end



theorem cuCenter {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (U : Subgroup (Module.End ℂ V)ˣ) (hU : U ≠ ⊥)
    (S : Submodule ℂ (Module.End ℂ V)) (hm : S * S ≤ S)
    (hs : ∀ g ∈ U, g.val - 1 ∈ S) (hn : ∃ n : ℕ, S ^ (n+1) = ⊥) :
    ∃ z ∈ U, z ≠ 1 ∧ ∀ g ∈ U, Commute g z := by
  classical
  by_contra h
  have step (z : (Module.End ℂ V)ˣ) (hz : z ∈ U) (hz1 : z ≠ 1) :
      ∃ g ∈ U, ¬ Commute g z := by
    by_contra! hh
    exact h ⟨z, hz, hz1, hh⟩
  have hex (i : ℕ) : ∃ z ∈ U, z ≠ 1 ∧ z.val - 1 ∈ S ^ (i+1) := by
    induction i with
    | zero =>
      obtain ⟨z, hz, hz1⟩ := U.bot_or_exists_ne_one.resolve_left hU
      exact ⟨z, hz, hz1, by rw [pow_succ S 0, pow_zero, one_mul]; exact hs z hz⟩
    | succ i ih =>
      obtain ⟨z, hz, hz1, hzi⟩ := ih
      obtain ⟨g, hg, hg1⟩ := step z hz hz1
      let w := (z * g)⁻¹
      have hw : w ∈ U := U.inv_mem (U.mul_mem hz hg)
      refine ⟨g * z * w, U.mul_mem (U.mul_mem hg hz) hw, ?_, ?_⟩
      · intro he
        exact hg1 (mul_inv_eq_one.mp he)
      have hl : (g.val - 1) * (z.val - 1) ∈ S ^ (i+1+1) := by
        rw [pow_succ' S (i+1)]
        exact Submodule.mul_mem_mul (hs _ hg) hzi
      have hr : (z.val - 1) * (g.val - 1) ∈ S ^ (i+1+1) := by
        rw [pow_succ S (i+1)]
        exact Submodule.mul_mem_mul hzi (hs _ hg)
      let T := S ^ (i+1+1)
      have hdiff : g.val * z.val - z.val * g.val ∈ T := by
        convert T.sub_mem hl hr using 1
        noncomm_ring
      have ht : T * S ≤ T := by
        unfold T
        rw [pow_succ S (i+1), mul_assoc]
        exact mul_le_mul' le_rfl hm
      have hp := T.add_mem (ht (Submodule.mul_mem_mul hdiff (hs w hw))) hdiff
      rw [mul_sub, mul_one, sub_add_cancel, sub_mul] at hp
      have hone : z.val * g.val * w.val = 1 := (z * g).val_inv
      rw [hone] at hp
      exact hp
  obtain ⟨n, hnil⟩ := hn
  obtain ⟨z, _, hz1, hzn⟩ := hex n
  rw [hnil, Submodule.mem_bot, sub_eq_zero] at hzn
  exact hz1 (Units.ext hzn)



section
open Polynomial
variable {A : Type} [Ring A] [Algebra ℂ A]

theorem cuNat (z : A) (k : ℕ) (hk : (z - 1) ^ k = 0) (n : ℕ) :
    (∑ b ∈ Finset.range k, ((descPochhammer ℂ b * C (b.factorial : ℂ)⁻¹).eval (n : ℂ)) •
      (z - 1) ^ b) = z ^ n := by
  have hx := (Commute.one_right (z - 1)).add_pow n
  rw [sub_add_cancel] at hx
  rw [hx]
  simp only [eval_mul, eval_C, one_pow, mul_one, ← nsmul_eq_mul']
  simp_rw [← div_eq_mul_inv, ← Nat.cast_choose_eq_descPochhammer_div, Nat.cast_smul_eq_nsmul]
  apply Finset.sum_congr_of_eq_on_inter
  · intro b _ h
    rw [Nat.choose_eq_zero_of_lt (show n < b by simp at h; omega), zero_smul]
  · intro b _ h
    rw [pow_eq_zero_of_le (show k ≤ b by simpa using h) hk, smul_zero]
  · intros; rfl

theorem cuInverse (z : Aˣ) (f : ℂ → A)
    (h : ∀ n : ℕ, f (n : ℂ) = z.val ^ n)
    (hp : ∀ l : Module.Dual ℂ A, ∃ p : ℂ[X], ∀ t : ℂ, p.eval t = l (f t))
    (n : ℕ) : f (-(n : ℂ)) = ((z ^ n)⁻¹).val := by
  have h0 : f 0 = 1 := by simpa using h 0
  have h1 : z.val ^ n * f (-(n : ℂ)) = 1 := by
    apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
    intro l
    let L : Module.Dual ℂ A := l.comp (Algebra.lmul ℂ A (z.val ^ n))
    obtain ⟨p, hp'⟩ := hp l
    obtain ⟨q, hq'⟩ := hp L
    have hq (t : ℂ) : q.eval t = l (z.val ^ n * f t) := hq' t
    have he : q = p.comp (C (n : ℂ) + X) := by
      apply Polynomial.eq_of_infinite_eval_eq
      apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono
      rintro _ ⟨m, rfl⟩
      simp only [Set.mem_ofPred_eq, eval_comp, eval_add, eval_C, eval_X, hq, hp',
        ← Nat.cast_add, h, pow_add]
    rw [map_sub, ← hq, he, eval_comp, eval_add, eval_C, eval_X, add_neg_cancel, hp', h0, sub_self]
  rw [← Units.val_pow_eq_pow_val] at h1
  calc
    _ = ((z ^ n)⁻¹).val * ((z ^ n).val * f (-(n : ℂ))) :=
      (Units.inv_mul_cancel_left _ _).symm
    _ = _ := by rw [h1, mul_one]

theorem cuDual (k : ℕ) (N : A) (B : ℕ → ℂ[X])
    (l : Module.Dual ℂ A) :
    (∃ p : ℂ[X], ∀ t : ℂ, p.eval t =
        l (∑ b ∈ Finset.range k, (B b).eval t • N ^ b)) ∧
    HasDerivAt (fun t : ℂ => l (∑ b ∈ Finset.range k, (B b).eval t • N ^ b))
      (l (∑ b ∈ Finset.range k, (B b).derivative.eval 0 • N ^ b)) 0 := by
  constructor
  · refine ⟨∑ b ∈ Finset.range k, B b * C (l (N ^ b)), ?_⟩
    intro t
    simp only [eval_finsetSum, eval_mul, eval_C, map_sum, map_smul, smul_eq_mul]
  · simp only [map_sum, map_smul, smul_eq_mul]
    exact HasDerivAt.fun_sum (A := fun b (t : ℂ) => (B b).eval t * l (N ^ b))
      (fun b _ => ((B b).hasDerivAt 0).mul_const _)

theorem cuPair (f : ℂ → A) (v : A)
    (h : ∀ l : Module.Dual ℂ A, (∃ p : ℂ[X], ∀ t : ℂ, p.eval t = l (f t)) ∧
      HasDerivAt (fun t => l (f t)) (l v) 0)
    (l : Module.Dual ℂ (A × A)) :
    (∃ p : ℂ[X], ∀ t : ℂ, p.eval t = l (f t, f (-t))) ∧
    HasDerivAt (fun t => l (f t, f (-t))) (l (v, -v)) 0 := by
  let L := l.comp (LinearMap.inl ℂ A A)
  let R := l.comp (LinearMap.inr ℂ A A)
  have hs (x y : A) : l (x,y) = L x + R y := by
    change l (x,y) = l (x, 0) + l (0, y)
    rw [← map_add]
    simp
  obtain ⟨⟨p, hp⟩, hL⟩ := h L
  obtain ⟨⟨q, hq⟩, hR⟩ := h R
  constructor
  · refine ⟨p + q.comp (-X), ?_⟩
    intro t
    rw [eval_add, eval_comp, eval_neg, eval_X, hp, hq, hs]
  · have hn : HasDerivAt (fun t : ℂ => R (f (-t))) (-(R v)) 0 := by
      have he := hR.comp_of_eq (0 : ℂ) (hasDerivAt_neg' (x := (0 : ℂ))) (by simp)
      simpa only [Function.comp_def, mul_neg, mul_one] using he
    simp only [hs, map_neg]
    exact hL.add hn

theorem cuMv {D : Type} [AddCommGroup D] [Module ℂ D] (f : ℂ → D)
    (h : ∀ l : Module.Dual ℂ D, ∃ p : ℂ[X], ∀ t : ℂ, p.eval t = l (f t))
    (p : MvPolynomial (Module.Dual ℂ D) ℂ)
    (hp : ∀ n : ℕ, MvPolynomial.eval (fun l => l (f (n : ℂ))) p = 0) :
    ∀ t, MvPolynomial.eval (fun l => l (f t)) p = 0 := by
  classical
  have H : ∃ q : ℂ[X], ∀ t, q.eval t = MvPolynomial.eval (fun l => l (f t)) p := by
    clear hp
    induction p using MvPolynomial.induction_on with
    | C c => exact ⟨C c, by intro t; simp⟩
    | add v w hv hw =>
      obtain ⟨q, hq⟩ := hv
      obtain ⟨r, hr⟩ := hw
      exact ⟨q + r, by intro t; rw [eval_add, map_add, hq, hr]⟩
    | mul_X v l hv =>
      obtain ⟨q, hq⟩ := hv
      obtain ⟨r, hr⟩ := h l
      exact ⟨q * r, by intro t; rw [eval_mul, map_mul, MvPolynomial.eval_X, hq, hr]⟩
  obtain ⟨q, hq⟩ := H
  have he : q = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono
    rintro _ ⟨n,rfl⟩
    simp only [Set.mem_ofPred_eq, hq, hp, eval_zero]
  intro t
  rw [← hq, he, eval_zero]

end



theorem cuTransfer {A : Type} [AddCommGroup A] [Module ℂ A] (f : ℂ → A) (X : A)
    (hf : ∀ l : Module.Dual ℂ A, HasDerivAt (fun t => l (f t)) (l X) 0)
    (p : MvPolynomial (Module.Dual ℂ A) ℂ)
    (hp : ∀ t, MvPolynomial.eval (fun l => l (f t)) p = 0) :
    HasDerivAt (fun t : ℂ => MvPolynomial.eval (fun l => l (f 0 + t • X)) p) 0 0 := by
  have hs : ∃ c : ℂ,
      HasDerivAt (fun t => MvPolynomial.eval (fun l => l (f t)) p) c 0 ∧
      HasDerivAt (fun t : ℂ => MvPolynomial.eval (fun l => l (f 0 + t • X)) p) c 0 := by
    clear hp
    induction p using MvPolynomial.induction_on with
    | C c =>
      simp only [MvPolynomial.eval_C]
      exact ⟨0, hasDerivAt_const _ _, hasDerivAt_const _ _⟩
    | add p q hp hq =>
      obtain ⟨a, ha, ha'⟩ := hp
      obtain ⟨b, hb, hb'⟩ := hq
      simp only [map_add] at ha' hb' ⊢
      exact ⟨a+b, ha.add hb, ha'.add hb'⟩
    | mul_X p l hp =>
      obtain ⟨a, ha, ha'⟩ := hp
      have hl : HasDerivAt (fun t : ℂ => l (f 0 + t • X)) (l X) 0 := by
        simp only [map_add, map_smul, smul_eq_mul]
        exact (hasDerivAt_mul_const (l X)).const_add (l (f 0))
      simp only [map_mul, MvPolynomial.eval_X]
      refine ⟨_, ha.mul (hf l), ?_⟩
      have h := ha'.mul hl
      simp only [zero_smul, add_zero] at h
      exact h
  obtain ⟨c, hc, hc'⟩ := hs
  simp only [hp] at hc
  have hh := hc.unique (hasDerivAt_const _ _)
  rwa [hh] at hc'



theorem cuNonzero {V : Type} [AddCommGroup V] [Module ℂ V]
    (N : Module.End ℂ V) (k : ℕ) (hN : N ≠ 0) (hk : N ^ k = 0)
    (c : ℕ → ℂ) (hc0 : c 0 = 0) (hc1 : c 1 = 1) :
    let X := ∑ b ∈ Finset.range k, c b • N ^ b
    X ≠ 0 ∧ IsNilpotent X := by
  classical
  intro X
  haveI : Nontrivial (Module.End ℂ V) := ⟨⟨N, 0, hN⟩⟩
  have hn : IsNilpotent N := ⟨k, hk⟩
  have h2 : 2 ≤ nilpotencyClass N := by
    have hp := pos_nilpotencyClass_iff.mpr hn
    have hne : nilpotencyClass N ≠ 1 := mt nilpotencyClass_eq_one.mp hN
    omega
  have hk2 : 1 < k := by
    by_contra! h
    exact hN (by simpa only [pow_one] using pow_eq_zero_of_le h hk)
  constructor
  · have he : X * N ^ (nilpotencyClass N - 2) = N ^ (nilpotencyClass N - 1) := by
      unfold X
      rw [Finset.sum_mul, Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr hk2)]
      · rw [hc1, one_smul, ← pow_add, show 1 + (nilpotencyClass N - 2) =
          nilpotencyClass N - 1 by omega]
      intro i _ hi
      by_cases h0 : i = 0
      · rw [h0, hc0, zero_smul, zero_mul]
      rw [smul_mul_assoc, ← pow_add, pow_eq_zero_of_le (by omega) (pow_nilpotencyClass hn),
        smul_zero]
    intro hz
    rw [hz, zero_mul] at he
    exact pow_pred_nilpotencyClass hn he.symm
  · unfold X
    apply Commute.isNilpotent_sum
    · intro i _
      by_cases h0 : i = 0
      · rw [h0, hc0, zero_smul]
        exact IsNilpotent.zero
      exact (hn.pow_of_pos h0).smul _
    intro i j _ _
    exact (((Commute.refl N).pow_left i).pow_right j).smul_left _ |>.smul_right _


open Polynomial in
theorem cuPoly {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (U : Subgroup (Module.End ℂ V)ˣ) (hu : ∀ g ∈ U, IsNilpotent (g.val - 1))
    (z : (Module.End ℂ V)ˣ) (hz : z ∈ U) (hne : z ≠ 1) (hc : ∀ g ∈ U, Commute g z) :
    ∃ X : Module.End ℂ V, X ≠ 0 ∧ IsNilpotent X ∧ (∀ g ∈ U, Commute g.val X) ∧
      ∀ p : MvPolynomial (Module.Dual ℂ (Module.End ℂ V × Module.End ℂ V)) ℂ,
        (∀ g ∈ U, MvPolynomial.eval (fun l => l (g.val, (g⁻¹).val)) p = 0) →
        HasDerivAt (fun t : ℂ => MvPolynomial.eval
          (fun l => l ((1, 1) + t • (X, -X))) p) 0 0 := by
  classical
  obtain ⟨k, hk⟩ := hu z hz
  let N := z.val - 1
  have hN : N ≠ 0 := fun h0 => hne (Units.ext (sub_eq_zero.mp h0))
  let B := fun b : ℕ => descPochhammer ℂ b * C (b.factorial : ℂ)⁻¹
  let c := fun b : ℕ => (B b).derivative.eval 0
  let X := ∑ b ∈ Finset.range k, c b • N ^ b
  have hX : X ≠ 0 ∧ IsNilpotent X := cuNonzero N k hN hk c (by simp [c, B]) (by simp [c, B])
  refine ⟨X, hX.1, hX.2, ?_, ?_⟩
  · intro g hg
    have hg' : Commute g.val z.val := congrArg Units.val (hc g hg).eq
    have hgN : Commute g.val N := hg'.sub_right (Commute.one_right _)
    exact Commute.sum_right _ _ _ (fun b _ => (hgN.pow_right b).smul_right (c b))
  intro p hp
  let f := fun t : ℂ => ∑ b ∈ Finset.range k, (B b).eval t • N ^ b
  have hn (n : ℕ) : f (n : ℂ) = z.val ^ n := cuNat z.val k hk n
  have h0 : f 0 = 1 := by simpa using hn 0
  have hi := cuInverse z f hn (fun l => (cuDual k N B l).1)
  have hpair := cuPair f X (cuDual k N B)
  let F := fun t : ℂ => (f t, f (-t))
  have hF : F 0 = (1, 1) := by simp [F, h0]
  have hMv := cuMv F (fun l => (hpair l).1) p (by
    intro n
    dsimp only [F]
    rw [hn, hi, ← Units.val_pow_eq_pow_val]
    exact hp (z ^ n) (U.pow_mem hz n))
  have hres := cuTransfer F (X, -X) (fun l => (hpair l).2) p hMv
  rw [hF] at hres
  exact hres


set_option maxHeartbeats 400000 in

theorem Conjectures.GeneralizedRamanujan.CentralUnipotentDirection : (by
  classical
  exact ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (U : Subgroup (Module.End ℂ V)ˣ), U ≠ ⊥ →
    (∀ g ∈ U, IsNilpotent (g.val - 1)) →
    ∃ X : Module.End ℂ V, X ≠ 0 ∧ IsNilpotent X ∧ (∀ g ∈ U, Commute g.val X) ∧
      ∀ p : MvPolynomial (Module.Dual ℂ (Module.End ℂ V × Module.End ℂ V)) ℂ,
        (∀ g ∈ U, MvPolynomial.eval (fun l => l (g.val, (g⁻¹).val)) p = 0) →
        HasDerivAt (fun t : ℂ => MvPolynomial.eval
          (fun l => l ((1, 1) + t • (X, -X))) p) 0 0) := by
  classical
  intro V _ _ _ U hU hu
  let S := Submodule.span ℂ (Set.range fun g : U => g.val.val - 1)
  have hs (g : (Module.End ℂ V)ˣ) (hg : g ∈ U) : g.val - 1 ∈ S :=
    Submodule.subset_span ⟨⟨g,hg⟩,rfl⟩
  have ht : ∀ z ∈ S, LinearMap.trace ℂ V z = 0 := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g,rfl⟩ := hx
      exact (LinearMap.isNilpotent_trace_of_isNilpotent (hu _ g.property)).eq_zero
    | zero => exact map_zero _
    | add _ _ _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | smul r _ _ ha => rw [map_smul, ha, smul_zero]
  have hm : S * S ≤ S := by
    apply Submodule.mul_le.mpr
    intro a ha b hb
    induction ha using Submodule.span_induction with
    | zero => rw [zero_mul]; exact S.zero_mem
    | add x y _ _ hx hy => rw [add_mul]; exact S.add_mem hx hy
    | smul r x _ hx => rw [smul_mul_assoc]; exact S.smul_mem r hx
    | mem x hx =>
      obtain ⟨g,rfl⟩ := hx
      induction hb using Submodule.span_induction with
      | zero => rw [mul_zero]; exact S.zero_mem
      | add x y _ _ hx hy => rw [mul_add]; exact S.add_mem hx hy
      | smul r x _ hx => rw [mul_smul_comm]; exact S.smul_mem r hx
      | mem y hy =>
        obtain ⟨k,rfl⟩ := hy
        change (g.val.val - 1) * (k.val.val - 1) ∈ S
        rw [show (g.val.val - 1) * (k.val.val - 1) =
          ((g.val * k.val).val - 1) - (g.val.val - 1) - (k.val.val - 1) by
            rw [Units.val_mul]; noncomm_ring]
        exact S.sub_mem (S.sub_mem (hs _ (U.mul_mem g.property k.property)) (hs _ g.property)) (hs _ k.property)
  obtain ⟨z,hz,hne,hc⟩ := cuCenter U hU S hm hs (cuRad S hm (cuNil S hm ht))
  exact cuPoly U hu z hz hne hc

