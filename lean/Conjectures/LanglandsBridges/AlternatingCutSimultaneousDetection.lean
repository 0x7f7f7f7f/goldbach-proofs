import Mathlib

set_option maxHeartbeats 900000 in
theorem Conjectures.LanglandsBridges.AlternatingCutSimultaneousDetection : (by
  classical
  exact
    ∀ (E : Type) [Field E] [CharZero E],
      (∀ (n m : ℕ), 2 ≤ n → 1 ≤ m → m ≤ n →
        let G := Equiv.Perm (Fin n)
        let sign := fun g : G => (((Equiv.Perm.sign g : ℤˣ) : ℤ) : E)
        let preserves := fun (p : Fin n → Fin m) (g : G) => ∀ i, p (g i) = p i
        ∀ (H T O Z Z' : Type) [AddCommGroup H] [Module E H] [AddCommGroup T] [Module E T]
          [AddCommGroup O] [Module E O] [AddCommGroup Z] [Module E Z]
          [AddCommGroup Z'] [Module E Z']
          (A : G →* Module.End E H) (B : G →* Module.End E T) (R : G →* Module.End E O)
          (C : T ≃ₗ[E] H) (u : H →ₗ[E] T) (v : Z →ₗ[E] Z')
          (f : H →ₗ[E] Z) (h : T →ₗ[E] Z') (j : O →ₗ[E] T),
          (∀ g y, A g (C y) = sign g • C (B g y)) →
          (∀ x, C (u x) = x) →
          h.comp u = v.comp f →
          LinearMap.ker h = LinearMap.range j →
          (∀ g x, B g (j x) = j (R g x)) →
          (∀ p x, (∀ g, preserves p g → R g x = x) → x = 0) →
          let D := Submodule.span E {x : H |
            ∃ p, ∀ g, (preserves p g → A g x = sign g • x)}
          Set.InjOn f D) ∧
      (∀ ε : ℝ, 0 < ε → ε < 1/5 - 1/26 →
        ∃ N : ℕ, ∀ n t : ℕ, N ≤ n → 2 ≤ n →
          let m := ⌈(n : ℝ)/26 + ε * n⌉₊
          let M := if 5*m < n then m else m+2
          let b := min (2*n) (n+M)
          let W := Fin t × (Fin n → Fin 26)
          let D := Submodule.span E {f : W → E |
            ∃ p : Fin n → Fin m, ∀ g : Equiv.Perm (Fin n),
              (∀ i, p (g i) = p i) → ∀ i x,
                f (i,x ∘ g) = (((Equiv.Perm.sign g : ℤˣ) : ℤ) : E) * f (i,x)}
          1 ≤ m ∧ m ≤ n ∧
          (Module.finrank E ((W → E) ⧸ D) : ℝ) ≤
            (Nat.choose (n+25) 25 : ℝ) * Real.exp (-(ε^2)*n/4) *
            (Module.finrank E (W → E) : ℝ) ∧
          (∀ z : ℝ, z ≤ 3*(b : ℝ)/4 + 5/4 →
            z ≤ (81/104 + 3*ε/4)*n + 2))) := by
  classical
  intro E _ _
  constructor
  · intro n m _ _ _ G sign preserves H T O Z Z' _ _ _ _ _ _ _ _ _ _ A B R C u v f h j
      act inv sq ker intertw nofix D
    obtain ⟨s₀, hs₀⟩ := j.rangeRestrict.exists_rightInverse_of_surjective j.range_rangeRestrict
    obtain ⟨s, hs⟩ := s₀.exists_extend
    have section_on (y : T) (hy : y ∈ LinearMap.range j) : j (s y) = y := by
      let z : LinearMap.range j := ⟨y, hy⟩
      have e : s y = s₀ z := LinearMap.congr_fun hs z
      rw [e]
      exact congrArg Subtype.val (LinearMap.congr_fun hs₀ z)
    let P : H →ₗ[E] O := ∑ g : G, (R g).comp (s.comp ((B g⁻¹).comp u))
    have form (x : H) : P x = ∑ g : G, R g (s (B g⁻¹ (u x))) := by
      simp only [P, LinearMap.sum_apply, LinearMap.comp_apply]
    have vanish : D ≤ LinearMap.ker P := by
      apply Submodule.span_le.mpr
      rintro x ⟨p, hx⟩
      apply LinearMap.mem_ker.mpr
      apply nofix p
      intro k hk
      have stable (g : G) (hg : preserves p g) : B g (u x) = u x := by
        have eq := act g (u x)
        rw [inv x, hx g hg] at eq
        have nz : sign g ≠ 0 := by
          unfold sign
          exact_mod_cast (Equiv.Perm.sign g).ne_zero
        apply C.injective
        rw [inv x]
        exact smul_right_injective H nz eq.symm
      have ik : preserves p k⁻¹ := by
        intro i
        exact (hk (k⁻¹ i)).symm.trans (congrArg p (k.apply_symm_apply i))
      rw [form, map_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft k) _ _ ?_
      intro g
      change R k (R g (s (B g⁻¹ (u x)))) = R (k*g) (s (B (k*g)⁻¹ (u x)))
      rw [mul_inv_rev, map_mul, map_mul]
      change _ = R k (R g (s (B g⁻¹ (B k⁻¹ (u x)))))
      rw [stable k⁻¹ ik]
    intro x hx y hy eq
    let z := x - y
    have hz : z ∈ D := D.sub_mem hx hy
    have zero : P z = 0 := LinearMap.mem_ker.mp (vanish hz)
    have mem : u z ∈ LinearMap.range j := by
      rw [← ker, LinearMap.mem_ker]
      change h.comp u z = 0
      rw [sq, LinearMap.comp_apply]
      simp [z, eq]
    have value (g : G) : j (R g (s (B g⁻¹ (u z)))) = u z := by
      have mg : B g⁻¹ (u z) ∈ LinearMap.range j := by
        obtain ⟨a, ha⟩ := mem
        exact ⟨R g⁻¹ a, ((intertw g⁻¹ a).symm.trans (congrArg (B g⁻¹) ha))⟩
      rw [← intertw, section_on _ mg]
      change (B g * B g⁻¹) (u z) = _
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl
    have e := congrArg j zero
    rw [form, map_sum, map_zero] at e
    simp only [value, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul E] at e
    have uz : u z = 0 := (smul_eq_zero.mp e).resolve_left (by exact_mod_cast Fintype.card_ne_zero)
    exact sub_eq_zero.mp ((inv z).symm.trans ((congrArg C uz).trans (map_zero C)))
  · intro ε he gap
    have pos : 0 < 1/5 - 1/26 - ε := sub_pos.mpr gap
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (1/5 - 1/26 - ε))
    refine ⟨N, ?_⟩
    intro n t hn hn2 m M b W D
    have he1 : ε ≤ 1 := by linarith only [gap]
    have room := (div_lt_iff₀ pos).mp
      (hN.trans_le (show (N:ℝ) ≤ n by exact_mod_cast hn))
    have estimate : (m:ℝ) < (n:ℝ)/26 + ε*n + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have small : 5*m < n := by
      have h : 5*(m:ℝ) < (n:ℝ) := by linarith only [room, estimate]
      exact_mod_cast h
    have mpos : 1 ≤ m := Nat.ceil_pos.mpr (by positivity)
    refine ⟨mpos, by omega, ?_, ?_⟩
    swap
    · intro z hz
      have ub : (b:ℝ) ≤ n + (m:ℝ) := by
        have bd : b ≤ n + m := (min_le_right _ (n+M)).trans (by simp [M, small])
        exact_mod_cast bd
      linarith only [ub, estimate, hz]
    let lim (j : ℕ) := ⌈(j:ℝ)/26 + ε*n⌉₊
    let cuts (j : ℕ) := Finset.univ.filter (fun s : Fin j → Fin 26 => Monotone s)
    let hits (j : ℕ) (s x : Fin j → Fin 26) := Finset.univ.filter fun i => x i = s i
    let good (j : ℕ) := Finset.univ.filter (fun x : Fin j → Fin 26 =>
      ∀ s ∈ cuts j, (hits j s x).card ≤ lim j)
    have layers (j : ℕ) (x : Fin j → Fin 26) (hx : x ∈ good j) :
        ∃ p : Fin j → Fin (lim j), ∀ i k, i < k → p i = p k → x k < x i := by
      let prev (i : Fin j) (s : Fin j → Fin 26) :=
        (hits j s x).filter fun l => l < i ∧ x l ≤ x i
      have ne : (cuts j).Nonempty :=
        ⟨fun _ => 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, monotone_const⟩⟩
      have best (i : Fin j) := Finset.exists_max_image (cuts j) (fun s => (prev i s).card) ne
      choose s hmem hmax using best
      let p (i : Fin j) := (prev i (s i)).card
      have extend (i : Fin j) : p i < lim j ∧
          ∀ k, i < k → x i ≤ x k → p i < p k := by
        let u (l : Fin j) := if l < i then min (s i l) (x i) else x i
        have hu : u ∈ cuts j := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have mono : Monotone (s i) := (Finset.mem_filter.mp (hmem i)).2
          intro l r le
          dsimp [u]
          split_ifs with h1 h2 h3
          · exact min_le_min_right _ (mono le)
          · exact min_le_right _ _
          · exact (h1 (lt_of_le_of_lt le h3)).elim
          · exact le_rfl
        let S := insert i (prev i (s i))
        have hc : p i < S.card := by
          have hh : i ∉ prev i (s i) := by simp [prev]
          simp [S, hh, p]
        have hs : ∀ l ∈ S, l ∈ hits j u x ∧ l ≤ i ∧ x l ≤ x i := by
          intro l hl
          rcases Finset.mem_insert.mp hl with rfl | h
          · simp [hits, u]
          obtain ⟨hm, hl, hv⟩ := Finset.mem_filter.mp h
          have eq : x l = s i l := (Finset.mem_filter.mp hm).2
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simp [u, hl, ← eq, min_eq_left hv]⟩, hl.le, hv⟩
        constructor
        · exact hc.trans_le ((Finset.card_le_card (show S ⊆ hits j u x from
            fun l hl => (hs l hl).1)).trans ((Finset.mem_filter.mp hx).2 u hu))
        · intro k hk hv
          have sub : S ⊆ prev k u := by
            intro l hl
            obtain ⟨hm, hli, hvl⟩ := hs l hl
            exact Finset.mem_filter.mpr ⟨hm, hli.trans_lt hk, hvl.trans hv⟩
          exact hc.trans_le ((Finset.card_le_card sub).trans (hmax k u hu))
      refine ⟨fun i => ⟨p i, (extend i).1⟩, ?_⟩
      intro i k hik eq
      exact lt_of_not_ge fun h => ((extend i).2 k hik h).ne (congrArg Fin.val eq)
    have alt (j : ℕ) (x : Fin j → Fin 26) (hx : x ∈ good j) :
        ∃ (p : Fin j → Fin (lim j)) (f : (Fin j → Fin 26) → E),
          f x = 1 ∧ (∀ y, f y ≠ 0 → y = x ∨ toLex y < toLex x) ∧
          ∀ (σ : Equiv.Perm (Fin j)), (∀ i, p (σ i) = p i) →
            ∀ y, f (y ∘ σ) = (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : E) * f y := by
      obtain ⟨p, desc⟩ := layers j x hx
      let R (y : Fin j → Fin 26) := ∃ σ : Equiv.Perm (Fin j),
        (∀ i, p (σ i) = p i) ∧ y = x ∘ σ
      let f (y : Fin j → Fin 26) : E :=
        if h : R y then (((Equiv.Perm.sign h.choose : ℤˣ) : ℤ) : E) else 0
      have inj (i k) (hp : p i = p k) (hv : x i = x k) : i = k := by
        rcases lt_trichotomy i k with h|h|h
        · exact ((desc i k h hp).ne hv.symm).elim
        · exact h
        · exact ((desc k i h hp.symm).ne hv).elim
      have val (σ : Equiv.Perm (Fin j)) (hs : ∀ i, p (σ i) = p i) :
          f (x ∘ σ) = (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : E) := by
        have hr : R (x ∘ σ) := ⟨σ, hs, rfl⟩
        have eq : hr.choose = σ := by
          apply Equiv.ext
          intro i
          exact inj _ _ ((hr.choose_spec.1 i).trans (hs i).symm)
            (congrFun hr.choose_spec.2.symm i)
        unfold f
        rw [dite_eq_left hr, eq]
      refine ⟨p, f, ?_, ?_, ?_⟩
      · simpa using val 1 (fun _ => rfl)
      · intro y hy
        have hr : R y := by
          by_contra no
          exact hy (dite_eq_right no)
        obtain ⟨σ, hs, rfl⟩ := hr
        by_cases h : ∃ i, σ i ≠ i
        · right
          let T := Finset.univ.filter (fun i => σ i ≠ i)
          have ne : T.Nonempty := by simpa [T, Finset.Nonempty] using h
          let k := T.min' ne
          have hk : σ k ≠ k := (Finset.mem_filter.mp (T.min'_mem ne)).2
          have fix (i) (hi : i < k) : σ i = i := by
            by_contra bad
            exact (not_le.mpr hi) (T.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, bad⟩))
          have lt : k < σ k := lt_of_le_of_ne
            (le_of_not_gt fun hl => hk (σ.injective (fix _ hl))) (Ne.symm hk)
          exact ⟨k, fun i hi => congrArg x (fix i hi), desc k _ lt (hs k).symm⟩
        · left
          exact funext fun i => congrArg x (not_ne_iff.mp fun hi => h ⟨i, hi⟩)
      · intro σ hs y
        by_cases hr : R y
        · obtain ⟨τ, ht, rfl⟩ := hr
          change f (x ∘ (τ * σ : Equiv.Perm (Fin j))) = _
          rw [val (τ * σ) (fun i => (ht (σ i)).trans (hs i)), val τ ht, map_mul]
          simp [mul_comm]
        · have no : ¬ R (y ∘ σ) := by
            rintro ⟨τ, ht, e⟩
            refine hr ⟨τ * σ⁻¹, ?_, ?_⟩
            · intro i
              change p (τ (σ.symm i)) = _
              rw [ht, ← hs (σ.symm i), σ.apply_symm_apply]
            · funext i
              simpa using congrFun e (σ.symm i)
          simp [f, hr, no]
    have dims : t * (good n).card ≤ Module.finrank E D := by
      let I := Fin t × ↥(good n)
      let pt (i : I) : W := (i.1, i.2.val)
      let key (i : I) := toLex i.2.val
      have make (i : I) : ∃ f : D, f.val (pt i) = 1 ∧
          ∀ l : I, f.val (pt l) ≠ 0 → l = i ∨ key l < key i := by
        obtain ⟨v, ⟨x, hx⟩⟩ := i
        obtain ⟨p, F, Fx, Fl, Fa⟩ := alt n x hx
        let f (u : W) := if u.1 = v then F u.2 else 0
        have mem : f ∈ D := by
          apply Submodule.subset_span
          refine ⟨p, ?_⟩
          intro σ hs w y
          by_cases hw : w = v
          · simp only [f, ite_eq_left hw, Fa σ hs]
          · simp [f, hw]
        refine ⟨⟨f, mem⟩, ?_, ?_⟩
        · simp [f, pt, Fx]
        · rintro ⟨w, ⟨y, hy⟩⟩ nz
          change (if w = v then F y else 0) ≠ 0 at nz
          obtain rfl : w = v := by by_contra h; exact nz (ite_eq_right h)
          rw [ite_eq_left rfl] at nz
          rcases Fl y nz with rfl|hl
          · exact Or.inl rfl
          · exact Or.inr hl
      choose F diag upper using make
      have independent : LinearIndependent E F := by
        apply Fintype.linearIndependent_iff.mpr
        intro c hc i
        by_contra hi
        let T := Finset.univ.filter (fun i => c i ≠ 0)
        have ne : T.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
        obtain ⟨j, hj, maxj⟩ := Finset.exists_max_image T key ne
        have eq := congrArg D.subtype hc
        rw [map_sum, map_zero] at eq
        have ev := congrFun eq (pt j)
        simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul,
          Submodule.subtype_apply, Pi.zero_apply] at ev
        rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _), diag, mul_one] at ev
        · exact (Finset.mem_filter.mp hj).2 ev
        · intro l _ hne
          by_cases hl : c l = 0
          · rw [hl, zero_mul]
          · apply mul_eq_zero_of_right
            by_contra nz
            exact (not_lt.mpr (maxj l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩)))
              ((upper l j nz).resolve_left (Ne.symm hne))
      simpa [I] using independent.fintype_card_le_finrank
    clear alt layers
    let err := -(ε^2) * n / 4
    let rare (j : ℕ) (s : Fin j → Fin 26) := Finset.univ.filter
      (fun x : Fin j → Fin 26 => lim j < (hits j s x).card)
    have tail (j : ℕ) (hj : j ≤ n) (s : Fin j → Fin 26) :
        ((rare j s).card : ℝ) ≤ Real.exp err * 26^j := by
      let β := ε/2
      let μ := (β + ε^2/2) / 26
      let cutoff := β * ((j:ℝ)/26 + ε*n)
      let v (i : Fin j) (l : Fin 26) : ℝ := if l = s i then Real.exp β else 1
      have single (i : Fin j) : ∑ l, v i l = 25 + Real.exp β := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (s i))]
        have ones : ∑ l ∈ Finset.univ.erase (s i), v i l =
            ∑ _l ∈ Finset.univ.erase (s i), (1:ℝ) := by
          refine Finset.sum_congr rfl fun l hl => ?_
          exact ite_eq_right (Finset.ne_of_mem_erase hl)
        rw [ones]
        norm_num [Finset.card_erase_of_mem, v]
      have all : (∑ x : Fin j → Fin 26, ∏ i, v i (x i)) = (25 + Real.exp β)^j := by
        rw [← Fintype.prod_sum v]
        simp [single]
      have mark (x : Fin j → Fin 26) (hx : x ∈ rare j s) :
          Real.exp cutoff ≤ ∏ i, v i (x i) := by
        have lt : lim j < (hits j s x).card := (Finset.mem_filter.mp hx).2
        have big : ⌈(j:ℝ)/26 + ε*n⌉₊ ≤ (hits j s x).card := lt.le
        have thresh := (Nat.le_ceil ((j:ℝ)/26 + ε*n)).trans (Nat.cast_le.mpr big)
        change Real.exp cutoff ≤ ∏ i, if x i = s i then Real.exp β else 1
        rw [← Finset.prod_filter, Finset.prod_const, ← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left thresh (show 0 ≤ β by unfold β; positivity)
      have ep : 25 + Real.exp β ≤ 26 * Real.exp μ := by
        have hh : Real.exp β ≤ 1 + β + ε^2/2 := by
          refine (Real.exp_bound_div_one_sub_of_interval
            (show 0 ≤ β by unfold β; positivity) (by unfold β; linarith)).trans ?_
          rw [div_le_iff₀ (show 0 < 1-β by unfold β; linarith)]
          unfold β
          nlinarith [mul_le_mul_of_nonneg_right he1 (sq_nonneg ε)]
        have eμ := Real.add_one_le_exp μ
        unfold μ at eμ ⊢
        linarith
      have hc : (j:ℝ) * μ ≤ err + cutoff := by
        have le : (j:ℝ) ≤ n := by exact_mod_cast hj
        unfold μ cutoff err β
        nlinarith [mul_le_mul_of_nonneg_left le (sq_nonneg ε), mul_nonneg (sq_nonneg ε)
          (show (0:ℝ) ≤ n by positivity)]
      apply le_of_mul_le_mul_right _ (Real.exp_pos cutoff)
      calc
        _ = ∑ _x ∈ rare j s, Real.exp cutoff := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ rare j s, ∏ i, v i (x i) := Finset.sum_le_sum mark
        _ ≤ ∑ x : Fin j → Fin 26, ∏ i, v i (x i) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_
          intro x _ _
          exact Finset.prod_nonneg fun i _ => by unfold v; split <;> positivity
        _ = _ := all
        _ ≤ (26 * Real.exp μ)^j := pow_le_pow_left₀ (by positivity) ep _
        _ = 26^j * Real.exp (j * μ) := by rw [mul_pow, Real.exp_nat_mul]
        _ ≤ 26^j * Real.exp (err + cutoff) := by
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hc) (by positivity)
        _ = _ := by rw [Real.exp_add]; ring
    let δ := (Nat.choose (n+25) 25 : ℝ) * Real.exp err
    have count (j : ℕ) (hj : j ≤ n) :
        (26:ℝ)^j ≤ ((good j).card : ℝ) + δ * (26:ℝ)^j := by
      have hc : (cuts j).card ≤ (n+25).choose 25 := by
        let u (s : ↥(cuts j)) (i : Fin j) : Fin (j+25) := ⟨i.val + (s.val i).val, by omega⟩
        have mono (s : ↥(cuts j)) : StrictMono (u s) := by
          intro i k hik
          have hs : Monotone s.val := (Finset.mem_filter.mp s.property).2
          exact Nat.add_lt_add_of_lt_of_le hik (hs hik.le)
        let emb (s : ↥(cuts j)) := OrderEmbedding.ofStrictMono (u s) (mono s)
        have hin : Function.Injective emb := by
          intro s y eq
          apply Subtype.ext
          funext i
          have hi : u s i = u y i := congrArg (fun f : Fin j ↪o Fin (j+25) => f i) eq
          exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val hi))
        have hcard := Nat.card_le_card_of_injective (Set.powersetCard.ofFinEmbEquiv ∘ emb)
          (Set.powersetCard.ofFinEmbEquiv.injective.comp hin)
        rw [Set.powersetCard.card] at hcard
        have hcj : (cuts j).card ≤ (j+25).choose j := by
          simpa [Nat.card_eq_fintype_card] using hcard
        rw [← Nat.choose_symm (show j ≤ j+25 by omega), Nat.add_sub_cancel_left] at hcj
        exact hcj.trans (Nat.choose_le_choose _ (by omega))
      have cover : (Finset.univ : Finset (Fin j → Fin 26)) ⊆
          good j ∪ (cuts j).biUnion (rare j) := by
        intro x hx
        by_cases hy : x ∈ good j
        · exact Finset.mem_union_left _ hy
        · have hn' : ¬ ∀ s ∈ cuts j, (hits j s x).card ≤ lim j :=
            fun h => hy (Finset.mem_filter.mpr ⟨hx, h⟩)
          push Not at hn'
          obtain ⟨s, hs, lt⟩ := hn'
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨s, hs, Finset.mem_filter.mpr ⟨hx, lt⟩⟩)
      have bound : 26^j ≤ (good j).card + ∑ s ∈ cuts j, (rare j s).card := by
        have h := (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_left Finset.card_biUnion_le _))
        simpa [Fintype.card_fun] using h
      calc
        _ ≤ ((good j).card : ℝ) + ∑ s ∈ cuts j, ((rare j s).card : ℝ) := by exact_mod_cast bound
        _ ≤ ((good j).card : ℝ) + ∑ _s ∈ cuts j, Real.exp err * 26^j :=
          by
            gcongr _ + ?_
            exact Finset.sum_le_sum (fun s _ => tail j hj s)
        _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
          gcongr _ + ?_
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (Real.exp_pos err).le) (by positivity)
    let total := (Module.finrank E (W → E) : ℝ)
    have dim : total = (t:ℝ)*26^n := by simp [total, W]
    have bd : total ≤ (Module.finrank E D : ℝ) + δ * total := by
      rw [dim]
      calc
        _ ≤ (t:ℝ) * ((good n).card + δ * (26:ℝ)^n) :=
          mul_le_mul_of_nonneg_left (count n le_rfl) (by positivity)
        _ = (t:ℝ) * (good n).card + δ * (t * 26^n) := by ring
        _ ≤ _ := by
          gcongr ?_ + _
          exact_mod_cast dims
    have eq : (Module.finrank E ((W → E) ⧸ D) : ℝ) + Module.finrank E D = total := by
      unfold total
      exact_mod_cast D.finrank_quotient_add_finrank
    change (Module.finrank E ((W → E) ⧸ D) : ℝ) ≤ δ * total
    linarith only [eq, bd]
