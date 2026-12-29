import Mathlib

set_option maxHeartbeats 2800000 in

theorem Conjectures.LanglandsBridges.BoundedPureProjectiveBettiSum : (by
  classical
  exact
    ∀ (E : Type) [Field E] [CharZero E] (w p₀ C : ℕ)
      (S : ℕ → Type) (good : ∀ m, Set (S m))
      (aff sign proj : ∀ m, S m → Finset (Fin m) → ℕ),
      0 < w → 0 < C →
      let bound := fun (c m : ℕ) => c * (1+m)^c * 65^m
      let vec := fun d : ℕ => Fin d → E
      let rows := fun (m : ℕ) (V : ℤ → ℕ) (d : ℕ) =>
        ∃ (n : ℕ) (T L : ℕ → ℕ), T 0 = 0 ∧ T n = d ∧
          Nonempty (((j : Fin n) → vec (L j.val)) ≃ₗ[E]
            ((i : Fin (8*m+5)) → vec (V i.val))) ∧
          ∀ j : Fin n, ∃ (a : vec (T j.val) →ₗ[E] vec (T (j.val+1)))
            (b : vec (T (j.val+1)) →ₗ[E] vec (L j.val)),
            LinearMap.range a = LinearMap.ker b
      let signs := fun d r : ℕ =>
        ∃ (a b : Module.End E (vec d)),
          a*a = 1 ∧ b*b = 1 ∧ a*b = b*a ∧
          r = Module.finrank E ↥(LinearMap.ker (a+1) ⊓ LinearMap.ker (b+1))
      (∀ m (x : S m) (I : Finset (Fin m)), (I.card ≤ p₀ →
        ∃ A : ℤ → ℕ,
          (∀ i, (8*(m : ℤ)+4 < i → A i = 0)) ∧
          (∑ i : Fin (8*m+5), A i.val) ≤ bound C m ∧
          rows m A (aff m x I) ∧ signs (aff m x I) (sign m x I) ∧
          (30*w < m → x ∈ good m →
            ∃ (h : ℕ) (B F : ℤ → ℕ),
              rows m B (proj m x I) ∧
              (∀ i, (i < 0 → B i = 0)) ∧
              ∀ i : ℤ, (0 ≤ i →
                ∃ (cup : vec (B (i-2)) →ₗ[E] vec (B i))
                  (δ : vec (B i) →ₗ[E] vec (F (i+1)))
                  (u : vec (F (i+1)) →ₗ[E] vec (A (i+1+2*(h : ℤ)))),
                  LinearMap.range cup = LinearMap.ker δ ∧ Function.Injective u)))) →
      let combined := fun (m : ℕ) (x : S m) =>
        ∑ I ∈ (Finset.univ : Finset (Finset (Fin m))).filter (fun I => I.card ≤ p₀),
          proj m x I
      (∀ m (x : S m) (I : Finset (Fin m)), (I.card ≤ p₀ →
        aff m x I ≤ bound C m ∧ sign m x I ≤ bound C m)) ∧
      (∃ c : ℕ, C ≤ c ∧ ∀ m (x : S m),
        (30*w < m → x ∈ good m → combined m x ≤ bound c m)) ∧
      ∀ ε : ℝ, (0 < ε → ∃ m₀ : ℕ, ∀ m (x : S m),
        (m₀ ≤ m → 30*w < m → x ∈ good m →
          (combined m x : ℝ) < ε * 248^m))) := by
  classical
  intro E _ _ w p₀ C S good aff sign proj hw hC bound vec rows signs H combined
  have exactDim {a b c : ℕ} (f : vec a →ₗ[E] vec b) (g : vec b →ₗ[E] vec c)
      (he : LinearMap.range f = LinearMap.ker g) : b ≤ a+c := by
    have h1 := g.finrank_range_add_finrank_ker
    rw [← he] at h1
    have h2 := f.finrank_range_le
    have h3 := (LinearMap.range g).finrank_le
    simp only [vec,Module.finrank_pi,Fintype.card_fin] at h1 h2 h3
    omega
  have rowDim (m : ℕ) (V : ℤ → ℕ) (d : ℕ) (h : rows m V d) :
      d ≤ ∑ i : Fin (8*m+5), V i.val := by
    obtain ⟨n,T,L,h0,hT,⟨e⟩,hex⟩ := h
    have hd := e.finrank_eq
    rw [Module.finrank_pi_fintype,Module.finrank_pi_fintype] at hd
    simp only [vec,Module.finrank_pi,Fintype.card_fin] at hd
    have aux (k : ℕ) (hk : k ≤ n) : T k ≤ ∑ i : Fin k, L i.val := by
      induction k with
      | zero => simp [h0]
      | succ k ih =>
        obtain ⟨f,g,hfg⟩ := hex ⟨k,hk⟩
        rw [Fin.sum_univ_castSucc]
        exact (exactDim f g hfg).trans (Nat.add_le_add_right (ih (by omega)) _)
    rw [← hd,← hT]
    exact aux n le_rfl
  have part : ∀ m (x : S m) (I : Finset (Fin m)), I.card ≤ p₀ →
      aff m x I ≤ bound C m ∧ sign m x I ≤ bound C m := by
    intro m x I hI
    obtain ⟨A,_,ha,hr,⟨a,b,_,_,_,hs⟩,_⟩ := H m x I hI
    have hd := (rowDim _ _ _ hr).trans ha
    refine ⟨hd,le_trans ?_ hd⟩
    rw [hs]
    have h := (LinearMap.ker (a+1) ⊓ LinearMap.ker (b+1)).finrank_le
    simpa only [vec,Module.finrank_pi,Fintype.card_fin] using h
  have project (m : ℕ) (x : S m) (I : Finset (Fin m)) (hI : I.card ≤ p₀)
      (hm : 30*w < m) (hx : x ∈ good m) :
      proj m x I ≤ (8*m+5)*((8*m+5)*bound C m) := by
    obtain ⟨A,ha,hs,_,_,hp⟩ := H m x I hI
    obtain ⟨h,B,F,hr,hb,hf⟩ := hp hm hx
    have each (i : ℤ) (hi : 0 ≤ i) : A i ≤ bound C m := by
      by_cases he : 8*(m:ℤ)+4 < i
      · rw [ha i he]
        exact Nat.zero_le _
      let j : Fin (8*m+5) := ⟨i.toNat,by omega⟩
      have hle := Finset.single_le_sum (s := Finset.univ)
        (f := fun k : Fin (8*m+5) => A k.val) (fun k _ => Nat.zero_le _) (Finset.mem_univ j)
      have hj : (j.val : ℤ) = i := Int.toNat_of_nonneg hi
      rw [hj] at hle
      exact hle.trans hs
    have bounded (n : ℕ) (i : ℤ) (hi : i < n) : B i ≤ n*bound C m := by
      induction n generalizing i with
      | zero =>
        rw [hb _ (by omega)]
        exact Nat.zero_le _
      | succ n ih =>
        by_cases hneg : i < 0
        · rw [hb i hneg]
          exact Nat.zero_le _
        obtain ⟨cup,δ,u,he,hu⟩ := hf i (by omega)
        have hdim := LinearMap.finrank_le_finrank_of_injective hu
        simp only [vec,Module.finrank_pi,Fintype.card_fin] at hdim
        rw [Nat.succ_mul]
        exact (exactDim cup δ he).trans (Nat.add_le_add (ih (i-2) (by omega))
          (hdim.trans (each _ (by omega))))
    apply (rowDim _ _ _ hr).trans
    calc
      _ ≤ ∑ _i : Fin (8*m+5), (8*m+5)*bound C m :=
        Finset.sum_le_sum (fun i _ => bounded _ i.val (by omega))
      _ = _ := by simp
  let small (m : ℕ) :=
    (Finset.univ : Finset (Finset (Fin m))).filter (fun I => I.card ≤ p₀)
  have cardSmall (m : ℕ) : (small m).card ≤ (p₀+1)*(1+m)^p₀ := by
    let P (i : ℕ) := Finset.powersetCard i (Finset.univ : Finset (Fin m))
    have sub : small m ⊆ (Finset.range (p₀+1)).biUnion P := by
      intro I hi
      refine Finset.mem_biUnion.mpr ⟨I.card,?_,?_⟩
      · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2)
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,rfl⟩
    calc
      _ ≤ _ := Finset.card_le_card sub
      _ ≤ ∑ i ∈ Finset.range (p₀+1), (P i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ Finset.range (p₀+1), (1+m)^p₀ := by
        refine Finset.sum_le_sum ?_
        intro i hi
        simp only [P,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
        exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left (by omega : m ≤ 1+m) i).trans
          (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ (Finset.mem_range.mp hi))))
      _ = _ := by simp
  let c := 64*(p₀+1)*C + p₀+2+C
  have hc : C ≤ c := by unfold c; omega
  have total (m : ℕ) (x : S m) (hm : 30*w < m) (hx : x ∈ good m) :
      combined m x ≤ bound c m := by
    let q := (8*m+5)*((8*m+5)*bound C m)
    change (∑ I ∈ small m, proj m x I) ≤ bound c m
    calc
      _ ≤ ∑ _I ∈ small m, q := Finset.sum_le_sum
        (fun I hi => project m x I (Finset.mem_filter.mp hi).2 hm hx)
      _ = (small m).card*q := by simp
      _ ≤ (p₀+1)*(1+m)^p₀*(8*(1+m)*(8*(1+m)*bound C m)) := by
        have he : 8*m+5 ≤ 8*(1+m) := by omega
        exact Nat.mul_le_mul (cardSmall m) (Nat.mul_le_mul he (Nat.mul_le_mul_right _ he))
      _ = (64*(p₀+1)*C)*(1+m)^(p₀+2+C)*65^m := by
        unfold bound
        rw [pow_add,pow_add]
        ring
      _ ≤ bound c m := by
        have h1 : 64*(p₀+1)*C ≤ c := by unfold c; omega
        have h2 : p₀+2+C ≤ c := by unfold c; omega
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h1
          (Nat.pow_le_pow_right (by omega) h2))
  refine ⟨part,⟨c,hc,total⟩,?_⟩
  intro ε hε
  have hl := (tendsto_pow_const_mul_const_pow_of_lt_one c
    (by norm_num : (0:ℝ) ≤ 65/248) (by norm_num)).const_mul ((c:ℝ)*2^c)
  rw [mul_zero] at hl
  obtain ⟨m₀,hm₀⟩ := Filter.eventually_atTop.1 (hl.eventually (gt_mem_nhds hε))
  refine ⟨m₀+1,?_⟩
  intro m x hm hw' hx
  have hsmall : (c:ℝ)*2^c*((m:ℝ)^c*(65/248:ℝ)^m) < ε := hm₀ m (by omega)
  have hbase : 1+(m:ℝ) ≤ 2*m := by
    have h1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    linarith
  have hbound := total m x hw' hx
  unfold bound at hbound
  calc
    _ ≤ (c:ℝ)*(1+(m:ℝ))^c*65^m := by exact_mod_cast hbound
    _ ≤ (c:ℝ)*(2*(m:ℝ))^c*65^m := by gcongr
    _ = ((c:ℝ)*2^c*((m:ℝ)^c*(65/248:ℝ)^m))*248^m := by
      rw [mul_pow,div_pow]
      have hn : (248:ℝ)^m ≠ 0 := by positivity
      field_simp
      <;> ring
    _ < _ := mul_lt_mul_of_pos_right hsmall (by positivity)

