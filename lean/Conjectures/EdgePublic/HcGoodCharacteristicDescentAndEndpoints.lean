import Mathlib

private lemma ehGeom {q x : ℝ} (hq : 1 < q) (hx : 0 < x) :
    Summable (fun j : ℕ => q ^ (-x * j)) := by
  have hq0 : 0 < q := by linarith
  simp_rw [Real.rpow_mul hq0.le, Real.rpow_natCast]
  exact summable_geometric_of_lt_one (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith))

private lemma ehDescend {I : Type} (N : I → ℕ) (sub : I → Finset I)
    (lower : ∀ i, ∀ c ∈ sub i, N c < N i) (P : I → Prop)
    (step : ∀ i, (∀ c ∈ sub i, P c) → P i) : ∀ i, P i := by
  intro i
  induction i using WellFounded.induction (measure N).wf with
  | h i ih => exact step i fun c hc => ih c (lower i c hc)

private lemma ehRing {R I : Type} [CommRing R] [Fintype I] (A : Subring R)
    (N : I → ℕ) (Z fac : I → R) (extra : R) (sub : I → Finset I)
    (hf : ∀ i, fac i ∈ A) (he : extra ∈ A)
    (lower : ∀ i, ∀ c ∈ sub i, N c < N i)
    (hz : ∀ i, N i = 0 → Z i ∈ A)
    (hs : ∀ i, N i ≠ 0 → ∃ (x : A) (y : I → A) (u : Bool),
      fac i*(if u then extra else 1)*Z i=(x:R)+∑ c ∈ sub i, (y c:R)*Z c) :
    ∀ i k, N i ≤ k → ((∏ j, fac j)*extra)^k * Z i ∈ A := by
  classical
  let E := (∏ j, fac j)*extra
  have hE : E ∈ A := A.mul_mem (A.prod_mem fun j _ => hf j) he
  apply ehDescend N sub lower
  intro i ih k hk
  by_cases hi : N i = 0
  · exact A.mul_mem (A.pow_mem hE _) (hz i hi)
  obtain ⟨x,y,u,hu⟩ := hs i hi
  cases k with
  | zero => omega
  | succ k =>
    let B := (∏ j ∈ Finset.univ.erase i, fac j)*(if u then 1 else extra)
    have hb : B ∈ A := A.mul_mem (A.prod_mem fun j _ => hf j)
      (by split <;> first | exact A.one_mem | exact he)
    have eq : E = B * (fac i*(if u then extra else 1)) := by
      unfold E B
      rw [← Finset.mul_prod_erase Finset.univ fac (Finset.mem_univ i)]
      cases u <;> simp <;> ring
    change E^(k+1)*Z i ∈ A
    rw [pow_succ, mul_assoc, show E*Z i = B*((x:R)+∑ c ∈ sub i, (y c:R)*Z c) by
      rw [eq, mul_assoc, hu], mul_left_comm, mul_add, Finset.mul_sum]
    refine A.mul_mem hb (A.add_mem (A.mul_mem (A.pow_mem hE _) x.property)
      (A.sum_mem fun c hc => ?_))
    rw [mul_left_comm]
    exact A.mul_mem (y c).property (ih c hc k (by have := lower i c hc; omega))

set_option maxHeartbeats 4000000 in
private theorem part2 : (by
  classical
  exact (∀ (R I : Type) [CommRing R] [Fintype I] (A : Subring R) (q T : Rˣ)
      (p b k m : ℕ) (N r : I → ℕ) (Z : I → R) (sub : I → Finset I),
      5 ≤ p → 0 < b → (q:R) ∈ A → (↑q⁻¹:R) ∈ A → (T:R) ∈ A → (↑T⁻¹:R) ∈ A →
      (∀ i, 2*N i ≤ m) → (∀ i, ∀ c ∈ sub i, N c < N i) →
      let extra := 1-(↑q⁻¹:R)^(p-1)*(T:R)^p
      let fac := fun i => if N i=0 then (1:R) else
        ∏ j : Fin (N i+1), ∏ v : Fin k → Fin (N i+1),
          let L : ℤ := (r i:ℤ)+2*N i-j.val-(∑ t, ((v t).val:ℤ))
          1-(↑(q^(-((b:ℤ)*L))):R)*(T:R)^(2*N i*b)
      (∀ i, N i=0 → Z i ∈ A) →
      (∀ i, N i ≠ 0 → ∃ (x : A) (y : I → A) (u : Bool),
        fac i*(if u then extra else 1)*Z i=(x:R)+∑ c ∈ sub i, (y c:R)*Z c) →
      let D := (∏ i, (fac i)^m)*extra^m
      (∀ i, D*Z i ∈ A) ∧
      (∀ (x : A) (y : I → A), D*((x:R)+∑ i, (y i:R)*Z i) ∈ A))) := by
  classical
  intro R I _ _ A q T p b k m N r Z sub _ _ hq hqi ht _ hm hl extra fac hz hs D
  have he : extra ∈ A := A.sub_mem A.one_mem (A.mul_mem (A.pow_mem hqi _) (A.pow_mem ht _))
  have hpow (l : ℤ) : (↑(q^l) : R) ∈ A := by
    cases l with
    | ofNat n => simpa using A.pow_mem hq n
    | negSucc n =>
      rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]
      exact A.pow_mem hqi _
  have hf (i : I) : fac i ∈ A := by
    unfold fac
    split
    · exact A.one_mem
    exact A.prod_mem fun j _ => A.prod_mem fun v _ =>
      A.sub_mem A.one_mem (A.mul_mem (hpow _) (A.pow_mem ht _))
  have hd : D ∈ A := A.mul_mem (A.prod_mem fun i _ => A.pow_mem (hf i) _) (A.pow_mem he _)
  have hdz (i : I) : D*Z i ∈ A := by
    have e := ehRing A N Z fac extra sub hf he hl hz hs i m (by have := hm i; omega)
    rw [mul_pow, ← Finset.prod_pow] at e
    exact e
  refine ⟨hdz, fun x y => ?_⟩
  rw [mul_add, Finset.mul_sum]
  refine A.add_mem (A.mul_mem hd x.property) (A.sum_mem fun i _ => ?_)
  rw [mul_left_comm]
  exact A.mul_mem (y i).property (hdz i)

set_option maxHeartbeats 4000000 in
private theorem part5 : (by
  classical
  exact ∀ p : ℕ, Nat.Prime p →
      ∀ r w : ℕ, (r=2 ∧ w=12 ∨ r=4 ∧ w=1152 ∨ r=6 ∧ w=51840 ∨
        r=7 ∧ w=2903040 ∨ r=8 ∧ w=696729600) →
        (if r=8 then 7 else 5) ≤ p →
        Nat.Coprime p w ∨ (5 ≤ p ∧ r ≤ 2*p-3)) := by
  classical
  intro p _ r w h hp
  right
  split at hp <;> rcases h with h|h|h|h|h <;> omega

set_option maxHeartbeats 4000000 in
private theorem part0 : (by
  classical
  exact (∀ (I : Type) [Fintype I] [Nonempty I] (b t : I → ℕ) (r N h a : ℕ),
      0<h → (∀ i, 0 < b i ∧ 0 < t i ∧ t i ≤ h) → (∃ i, t i=h) →
      r=∑ i, b i → 2*N=∑ i, b i*t i → a=(Finset.univ.filter (fun i => t i=h)).card →
      let l := (1:ℝ)/2+1/(h:ℝ)
      0<a ∧ (2:ℝ)*N*l ≤ (r:ℝ)+N ∧
      ((2:ℝ)*N*l=(r:ℝ)+N ↔ a=Fintype.card I))) := by
  classical
  intro I _ _ b t r N h a hh ht hex hr hn ha l
  have hpos : (0:ℝ) < h := by exact_mod_cast hh
  have hle (i : I) : b i*t i ≤ b i*h := Nat.mul_le_mul_left _ (ht i).2.2
  have le : 2*N ≤ r*h := by
    rw [hn, hr, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => hle i
  have eq : 2*N = r*h ↔ a = Fintype.card I := by
    rw [hn, hr, Finset.sum_mul, ha, Finset.sum_eq_sum_iff_of_le (fun i _ => hle i),
      ← Finset.card_univ, Finset.card_filter_eq_iff]
    simp only [Finset.mem_univ, forall_const]
    exact forall_congr' fun i => Nat.mul_right_inj (ht i).1.ne'
  have le' : 2*(N:ℝ) ≤ r*(h:ℝ) := by exact_mod_cast le
  obtain ⟨i,hi⟩ := hex
  refine ⟨ha.symm ▸ Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩, ?_, ?_⟩
  · unfold l
    field_simp
    linarith
  rw [← eq, ← Nat.cast_inj (R := ℝ)]
  push_cast
  unfold l
  field_simp
  constructor <;> intro e <;> linarith

set_option maxHeartbeats 4000000 in
private theorem part3 : (by
  classical
  exact (∀ (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] (n r : ℕ)
      (α : Fin r → (Fin n → F) →ₗ[F] F) (m : ℕ) (c : Fin m → Fin r → F),
      LinearIndependent F α → (∀ i, c i ≠ 0) →
      ∃ O : Set (Fin n → F), IsOpen O ∧ O.Nonempty ∧
        ∀ x ∈ O, ∀ y ∈ O, (∀ j, α j x ≠ 0 ∧ ‖α j x‖=‖α j y‖) ∧
          ∀ i, (∑ j, c i j*α j x) ≠ 0 ∧ ‖∑ j, c i j*α j x‖=‖∑ j, c i j*α j y‖)) := by
  classical
  intro F _ _ n r α m c hi hc
  let β : Fin r ⊕ Fin m → (Fin n → F) →ₗ[F] F :=
    Sum.elim α (fun i => ∑ j, c i j • α j)
  have nz (s) : β s ≠ 0 := by
    cases s with
    | inl j => exact hi.ne_zero j
    | inr i =>
      intro h
      exact hc i (funext (Fintype.linearIndependent_iff.mp hi (c i) h))
  obtain ⟨x,hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun s => LinearMap.ker (β s)) (fun s => mt LinearMap.ker_eq_top.mp (nz s))
  have h (s) : β s x ≠ 0 := fun e => hx s (LinearMap.mem_ker.mpr e)
  let U := fun s => {y | ‖β s y - β s x‖ < ‖β s x‖}
  have cont (s) : Continuous (β s) := by
    have e : ⇑(β s) = fun y => ∑ i, y i • β s (Pi.single i 1) := by
      funext y
      have hy : (∑ i, y i • (Pi.single i 1 : Fin n → F)) = y := by
        ext i
        simp [Finset.sum_apply, Pi.single_apply]
      conv => lhs; rw [← hy, map_sum]
      simp only [map_smul]
    rw [e]
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const
  have op (s) : IsOpen (U s) :=
    isOpen_lt (((cont s).sub continuous_const).norm) continuous_const
  have mem : x ∈ ⋂ s, U s := Set.mem_iInter.mpr fun s => by
    change ‖β s x - β s x‖ < _
    rw [sub_self, norm_zero]
    exact norm_pos_iff.mpr (h s)
  refine ⟨_, isOpen_iInter_of_finite op, ⟨x,mem⟩, ?_⟩
  intro y hy z hz
  have eq (w) (hw : w ∈ ⋂ s, U s) (s) : ‖β s w‖ = ‖β s x‖ := by
    have lt : ‖β s w - β s x‖ < ‖β s x‖ := Set.mem_iInter.mp hw s
    have e := IsUltrametricDist.dist_triangle_max (β s w) (β s x) 0
    have f := IsUltrametricDist.dist_triangle_max (β s x) (β s w) 0
    rw [dist_comm (β s x) (β s w)] at f
    simp only [dist_eq_norm] at e f
    simp only [sub_zero] at e f
    exact le_antisymm (e.trans (max_le lt.le le_rfl)) ((le_max_iff.mp f).resolve_left lt.not_ge)
  have allS (s) : β s y ≠ 0 ∧ ‖β s y‖ = ‖β s z‖ :=
    ⟨norm_pos_iff.mp ((eq y hy s).symm ▸ norm_pos_iff.mpr (h s)),
      (eq y hy s).trans (eq z hz s).symm⟩
  refine ⟨fun j => allS (.inl j), fun i => ?_⟩
  simpa [β, LinearMap.sum_apply] using allS (.inr i)

set_option maxHeartbeats 4000000 in
private theorem part4 : (by
  classical
  exact (∀ (a h j₀ L : ℕ) (n r : Fin a → ℕ) (q c W : ℝ),
      0<a → 0<h → 0<L → 1<q → 0<c → 0<W →
      (∀ i, 0<n i ∧ n i=h*r i ∧ n i ∣ L) →
      let J := fun (b : Fin a → ℕ) i => j₀+L/n i*b i
      let level := fun k => (∑ i, n i*j₀)+L*k
      let lam := (1:ℝ)/2+1/(h:ℝ)
      ∀ (blocks : ℕ → Finset (Fin a → ℕ)) (vol : (Fin a → ℕ) → ℝ) (mass : ℕ → ℝ),
      (∀ k b, b ∈ blocks k ↔ ∑ i, b i=k) →
      (∀ b, c*q^(-(∑ i, (r i:ℝ)*J b i)-(∑ i, (n i:ℝ)*J b i)/2) ≤ vol b) →
      (∀ k, (∑ b ∈ blocks k, vol b) ≤ W*mass k) →
      (∀ k, (blocks k).card=Nat.choose (k+a-1) (a-1) ∧
        ∀ b ∈ blocks k, ∑ i, n i*J b i=level k) ∧
      (∃ C : ℝ, 0<C ∧ ∀ k : ℕ, C*(1+(k:ℝ))^(a-1)*q^(-lam*level k) ≤ mass k) ∧
      ¬Summable (fun k => mass k*q^(lam*level k)) ∧
      (1<a → ¬BddAbove (Set.range (fun k => mass k*q^(lam*level k)))))) := by
  classical
  intro a h j L n r q c W ha hh _ hq hc hw hn J level lam blocks vol mass hb hv hm
  have q0 : 0 < q := by linarith
  have card (k) : (blocks k).card = Nat.choose (k+a-1) (a-1) := by
    let e := (Finsupp.equivFunOnFinite : (Fin a →₀ ℕ) ≃ (Fin a → ℕ))
    have eq : blocks k = ((Finset.univ : Finset (Fin a)).finsuppAntidiag k).map e.toEmbedding := by
      ext b
      rw [hb, Finset.mem_map]
      constructor
      · intro H
        refine ⟨e.symm b, Finset.mem_finsuppAntidiag.mpr ⟨?_, Finset.subset_univ _⟩, e.apply_symm_apply b⟩
        change ∑ i, e (e.symm b) i = k
        rwa [e.apply_symm_apply]
      rintro ⟨f,hf,rfl⟩
      exact (Finset.mem_finsuppAntidiag.mp hf).1
    rw [eq, Finset.card_map, Finset.card_finsuppAntidiag_nat_eq_choose,
      Finset.card_univ, Fintype.card_fin, add_comm a k, ← Nat.choose_symm (show k ≤ k+a-1 by omega)]
    congr 1
    omega
  have lev (k b) (H : b ∈ blocks k) : ∑ i, n i*J b i = level k := by
    unfold J level
    simp_rw [mul_add, ← mul_assoc, Nat.mul_div_cancel' (hn _).2.2]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, (hb k b).mp H]
  refine ⟨fun k => ⟨card k, lev k⟩, ?_⟩
  let C := c / ((a-1).factorial * (W:ℝ))
  have cp : 0 < C := by unfold C; positivity
  have bound (k : ℕ) : C*(1+(k:ℝ))^(a-1)*q^(-lam*level k) ≤ mass k := by
    have h1 : (1+(k:ℝ))^(a-1) ≤ ((a-1).factorial:ℝ)*(blocks k).card := by
      rw [card, add_comm 1, show k+a-1 = k+(a-1) by omega]
      exact_mod_cast (Nat.ascFactorial_eq_factorial_mul_choose k (a-1)) ▸
        Nat.pow_succ_le_ascFactorial (k+1) (a-1)
    have low (b) (H : b ∈ blocks k) : c*q^(-lam*level k) ≤ vol b := by
      have e : ∑ i, (n i:ℝ)*J b i = level k := by exact_mod_cast lev k b H
      have f : (h:ℝ)*(∑ i, (r i:ℝ)*J b i) = level k := by
        rw [← e, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, ← Nat.cast_mul, ← (hn i).2.1]
      apply le_trans (le_of_eq ?_) (hv b)
      congr 2
      unfold lam
      have hp : (0:ℝ) < h := by positivity
      field_simp
      linarith [congrArg (fun x : ℝ => (h:ℝ)*x) e]
    have H := (Finset.sum_le_sum low).trans (hm k)
    rw [Finset.sum_const, nsmul_eq_mul] at H
    apply le_of_mul_le_mul_left _ hw
    apply le_trans _ H
    calc
      _ ≤ W*(C*(((a-1).factorial:ℝ)*(blocks k).card)*q^(-lam*level k)) := by gcongr
      _ = _ := by unfold C; field_simp
  have normed (k : ℕ) : C*(1+(k:ℝ))^(a-1) ≤ mass k*q^(lam*level k) := by
    have H := bound k
    rw [neg_mul, Real.rpow_neg q0.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at H
    exact H
  refine ⟨⟨C,cp,bound⟩, ?_, ?_⟩
  · intro hs
    obtain ⟨k,hk⟩ := (hs.tendsto_atTop_zero.eventually (gt_mem_nhds cp)).exists
    exact hk.not_ge ((le_mul_of_one_le_right cp.le (one_le_pow₀ (by simp))).trans (normed k))
  intro ha' H
  obtain ⟨B,hB⟩ := H
  obtain ⟨k,hk⟩ := exists_nat_gt (B/C)
  have H1 : (1:ℝ)+k ≤ (1+(k:ℝ))^(a-1) := le_self_pow₀ (by simp) (by omega)
  exact (div_lt_iff₀' cp |>.mp hk).not_ge ((mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_left zero_le_one).trans H1) cp.le).trans
      ((normed k).trans (hB (Set.mem_range_self k))))

private def Decays (q L : ℝ) (k : ℕ) (f : ℤ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℤ, 0 ≤ f n ∧ f n ≤ C ∧
    f n * q^(L*n) ≤ C*(1+(n.toNat:ℝ))^k

private lemma soften {q L U : ℝ} {k : ℕ} {f : ℤ → ℝ}
    (hq : 1 < q) (hl : 0 < L) (hu : L < U) (hf : Decays q U k f) :
    Decays q L 0 f := by
  obtain ⟨C,hC,h⟩ := hf
  have q0 : 0 < q := by linarith
  let x := q^(L-U)
  have xp : 0 < x := by unfold x; positivity
  have sx := summable_pow_mul_geometric_of_norm_lt_one k (r := x) (by
    rw [Real.norm_eq_abs, abs_of_pos xp]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith))
  let B := ∑' j : ℕ, (j:ℝ)^k*x^j
  have bp : 0 ≤ B := tsum_nonneg fun _ => by positivity
  refine ⟨C+C*B/x, by positivity, fun n => ⟨(h n).1,
    (h n).2.1.trans (le_add_of_nonneg_right (by positivity)), ?_⟩⟩
  rw [pow_zero, mul_one]
  by_cases hn : n < 0
  · exact (mul_le_of_le_one_right (h n).1 (Real.rpow_le_one_of_one_le_of_nonpos hq.le
      (mul_nonpos_of_nonneg_of_nonpos hl.le (by exact_mod_cast hn.le)))).trans
        ((h n).2.1.trans (le_add_of_nonneg_right (by positivity)))
  lift n to ℕ using le_of_not_gt hn
  have b : ((↑(n+1:ℕ):ℝ)^k*x^(n+1)) ≤ B := sx.le_tsum _ (fun _ _ => by positivity)
  rw [pow_succ, Nat.cast_add, Nat.cast_one, add_comm (n:ℝ)] at b
  have e : q^(L*((n:ℤ):ℝ)) = q^(U*((n:ℤ):ℝ))*x^n := by
    unfold x
    rw [← Real.rpow_natCast, ← Real.rpow_mul q0.le, ← Real.rpow_add q0]
    push_cast
    ring_nf
  rw [e, ← mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_right (h n).2.2 (pow_nonneg xp.le n))
  simp only [Int.toNat_natCast]
  apply le_trans _ (le_add_of_nonneg_left hC.le)
  rw [le_div_iff₀ xp]
  convert mul_le_mul_of_nonneg_left b hC.le using 1; ring

private lemma shiftBound {q L M : ℝ} {k : ℕ} {f : ℤ → ℝ}
    (hq : 1 < q) (hl : 0 < L) (hm : 1 ≤ M) (hf : Decays q L k f)
    (D : ℕ) (R : ℝ) (gap : L*D < R) (δ : ℕ → ℤ) (hd : ∀ j, |(δ j:ℝ)| ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℤ, ∀ s : Finset ℕ,
    let S := ∑ j ∈ s, q^(-R*j)*f (n-((D*j:ℕ):ℤ)-δ j)
    S ≤ C ∧ S*q^(L*n) ≤ C*(1+(n.toNat:ℝ))^k := by
  obtain ⟨C,hC,h⟩ := hf
  have q0 : 0 < q := by linarith
  have mp : 0 < M := by linarith
  let G := fun j : ℕ => q^(-(R-L*D)*j)
  have sg : Summable G := ehGeom hq (by linarith)
  have gp (j) : 0 ≤ G j := by unfold G; positivity
  let B := C+C*(1+M)^k*q^(L*M)
  have bp : 0 < B := by unfold B; positivity
  have sp : 0 ≤ ∑' j, G j := tsum_nonneg gp
  refine ⟨B*(1+∑' j, G j), by positivity, fun n s => ?_⟩
  have ub : ∑ j ∈ s, G j ≤ 1+∑' j, G j :=
    (sg.sum_le_tsum s fun j _ => gp j).trans (le_add_of_nonneg_left zero_le_one)
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_left ub bp.le)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [mul_comm B]
    apply mul_le_mul _ ((h _).2.1.trans (show C ≤ B from le_add_of_nonneg_right (by positivity))) (h _).1 (gp j)
    exact Real.rpow_le_rpow_of_exponent_le hq.le (by nlinarith [show 0 ≤ L*D*(j:ℝ) by positivity])
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ub bp.le) (by positivity))
  rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  let t := n-((D*j:ℕ):ℤ)-δ j
  have ht : (t:ℝ) = n-(D:ℝ)*j-δ j := by unfold t; push_cast; rfl
  have tp : 1+(t.toNat:ℝ) ≤ (1+M)*(1+(n.toNat:ℝ)) := by
    have nt : (n:ℝ) ≤ (n.toNat:ℝ) := by exact_mod_cast Int.self_le_toNat n
    have h1 : (t.toNat:ℝ) = max (t:ℝ) 0 := by
      by_cases H : 0 ≤ t
      · rw [max_eq_left (by exact_mod_cast H)]; exact_mod_cast Int.toNat_of_nonneg H
      rw [max_eq_right (by exact_mod_cast le_of_not_ge H), Int.toNat_of_nonpos (le_of_not_ge H), Nat.cast_zero]
    rw [h1]
    have h2 := (abs_le.mp (hd j)).1
    rcases le_total (t:ℝ) 0 with H|H
    · rw [max_eq_right H]; nlinarith [show 0 ≤ M*n.toNat by positivity]
    rw [max_eq_left H]
    nlinarith [show 0 ≤ M*n.toNat by positivity, show 0 ≤ (D:ℝ)*j by positivity]
  have eq : q^(-R*j)*f t*q^(L*n) = f t*q^(L*t)*G j*q^(L*(δ j:ℝ)) := by
    unfold G
    rw [mul_comm _ (f t), mul_assoc, mul_assoc (f t) _ _, mul_assoc (f t) _ _,
      ← Real.rpow_add q0, ← Real.rpow_add q0, ← Real.rpow_add q0, ht]
    ring_nf
  rw [eq]
  calc
    _ ≤ C*((1+M)*(1+(n.toNat:ℝ)))^k*G j*q^(L*M) := by
      apply mul_le_mul _ (Real.rpow_le_rpow_of_exponent_le hq.le
        (mul_le_mul_of_nonneg_left (abs_le.mp (hd j)).2 hl.le)) (by positivity) (by have := gp j; positivity)
      exact mul_le_mul_of_nonneg_right ((h t).2.2.trans (by gcongr)) (gp j)
    _ = C*(1+M)^k*q^(L*M)*G j*(1+(n.toNat:ℝ))^k := by rw [mul_pow]; ring
    _ ≤ _ := by have := gp j; unfold B; gcongr; exact le_add_of_nonneg_left hC.le

private lemma pieceDecay {q L M : ℝ} {k : ℕ} {f : ℤ → ℝ}
    (hq : 1 < q) (hl : 0 < L) (hm : 1 ≤ M) (hf : Decays q L k f)
    (p : ℕ) (w : Bool) (gap : w = true → L*p < (p:ℝ)-1) (δ : ℕ → ℤ)
    (hd : ∀ j, |(δ j:ℝ)| ≤ M) :
    Decays q L k (fun n => if w then ∑' j : ℕ, q^(-((p:ℝ)-1)*j)*
        f (n-((p*j:ℕ):ℤ)-δ j) else f (n-δ 0)) := by
  have q0 : 0 < q := by linarith
  have nn (n) : 0 ≤ f n := by obtain ⟨_,_,h⟩ := hf; exact (h n).1
  cases w with
  | false =>
    obtain ⟨C,hC,h⟩ := shiftBound hq hl hm hf 0 1 (by simp) δ hd
    refine ⟨C,hC,fun n => ⟨nn _, ?_⟩⟩
    simpa using h n {0}
  | true =>
    obtain ⟨C,hC,h⟩ := shiftBound hq hl hm hf p _ (gap rfl) δ hd
    simp only [ite_true]
    refine ⟨C,hC,fun n => ?_⟩
    let g := fun j : ℕ => q^(-((p:ℝ)-1)*j)*f (n-((p*j:ℕ):ℤ)-δ j)
    have ng : 0 ≤ g := fun j => mul_nonneg (by positivity) (nn _)
    refine ⟨tsum_nonneg ng, Real.tsum_le_of_sum_le ng (fun s => (h n s).1), ?_⟩
    rw [← tsum_mul_right]
    apply Real.tsum_le_of_sum_le (fun j => mul_nonneg (ng j) (by positivity))
    intro s
    rw [← Finset.sum_mul]
    exact (h n s).2

private lemma criticalBound {q L U : ℝ} {k b : ℕ} {f : ℤ → ℝ}
    (hq : 1 < q) (hl : 0 < L) (hf : Decays q U k f)
    (hcase : (L = U ∧ k < b) ∨ (L < U ∧ k = 0)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (s : Finset ℤ), (∀ t ∈ s, t ≤ (n:ℤ)) →
      (∑ t ∈ s, f t*q^(L*t)) ≤ C*(1+(n:ℝ))^b := by
  have q0 : 0 < q := by linarith
  obtain ⟨C,hC,h⟩ := hf
  let x := if L < U then min L (U-L) else L
  have xp : 0 < x := by unfold x; split; exact lt_min hl (by linarith); exact hl
  have xl : x ≤ L := by unfold x; split; exact min_le_left _ _; exact le_rfl
  let G := fun t : ℤ => q^(-x*|(t:ℝ)|)
  have sg : Summable G := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> simpa [G, Function.comp_def] using ehGeom hq xp
  have gp (t) : 0 ≤ G t := by unfold G; positivity
  have sp : 0 ≤ ∑' t, G t := tsum_nonneg gp
  refine ⟨C*(∑' t, G t)+C, by positivity, fun n s hs => ?_⟩
  let H := fun t : ℤ => if 0 ≤ t ∧ L = U then C*(1+(n:ℝ))^k else 0
  have hi (t) (ht : t ∈ s) : f t*q^(L*t) ≤ C*G t + H t := by
    by_cases ht0 : t < 0
    · have tn : (t:ℝ) < 0 := by exact_mod_cast ht0
      apply le_trans _ (le_add_of_nonneg_right (by unfold H; split <;> positivity))
      unfold G
      rw [abs_of_neg tn]
      exact mul_le_mul (h t).2.1 (Real.rpow_le_rpow_of_exponent_le hq.le
        (by nlinarith)) (by positivity) hC.le
    have tp : 0 ≤ t := le_of_not_gt ht0
    rcases hcase with ⟨e,_⟩|⟨e,hk⟩
    · rw [show H t = C*(1+(n:ℝ))^k by simp [H,tp,e], e]
      have bound : t.toNat ≤ n := by have := hs t ht; omega
      exact ((h t).2.2.trans (by gcongr : C*(1+(t.toNat:ℝ))^k ≤ C*(1+(n:ℝ))^k)).trans
        (le_add_of_nonneg_left (mul_nonneg hC.le (gp t)))
    have xu : x ≤ U-L := by simp [x,e]
    have tn : 0 ≤ (t:ℝ) := by exact_mod_cast tp
    have a := (h t).2.2
    rw [hk, pow_zero, mul_one] at a
    apply le_trans _ (le_add_of_nonneg_right (by unfold H; split <;> positivity))
    unfold G
    rw [abs_of_nonneg tn, show L*(t:ℝ) = U*t+(L-U)*t by ring, Real.rpow_add q0, ← mul_assoc]
    exact mul_le_mul a (Real.rpow_le_rpow_of_exponent_le hq.le (by nlinarith)) (by positivity) hC.le
  apply le_trans (Finset.sum_le_sum hi)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, add_mul]
  apply add_le_add
  · exact (mul_le_mul_of_nonneg_left (sg.sum_le_tsum s fun i _ => gp i) hC.le).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by simp)))
  rcases hcase with ⟨e,hk⟩|⟨e,_⟩
  · unfold H
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have card : (s.filter (fun t => 0 ≤ t ∧ L = U)).card ≤ n+1 := by
      have incl : s.filter (fun t => 0 ≤ t ∧ L = U) ⊆ Finset.Icc 0 (n:ℤ) := by
        intro t ht
        obtain ⟨ht,h0,_⟩ := Finset.mem_filter.mp ht
        exact Finset.mem_Icc.mpr ⟨h0,hs t ht⟩
      apply (Finset.card_le_card incl).trans
      rw [Int.card_Icc]; omega
    calc
      _ ≤ (↑(n+1:ℕ):ℝ)*(C*(1+(n:ℝ))^k) := by gcongr
      _ = C*(1+(n:ℝ))^(k+1) := by push_cast; ring
      _ ≤ _ := by gcongr <;> first | exact hk | simp
  simp [H,e.ne]
  positivity

private lemma annBound {q L U R : ℝ} {D k b : ℕ} {f : ℤ → ℝ}
    (hq : 1 < q) (hl : 0 < L) (hd : 0 < D) (hr : L*D ≤ R)
    (hf : Decays q U k f)
    (hcase : (L = U ∧ k ≤ b ∧ (L*D = R → k < b)) ∨ (L < U ∧ k = 0)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (s : Finset ℕ),
      (∑ j ∈ s, q^(-R*j)*f ((n:ℤ)-((D*j:ℕ):ℤ)))*q^(L*n) ≤ C*(1+(n:ℝ))^b := by
  have q0 : 0 < q := by linarith
  rcases hr.eq_or_lt with he|he
  · obtain ⟨C,cp,h⟩ := criticalBound (b := b) hq hl hf
      (hcase.imp_left fun a => ⟨a.1,a.2.2 he⟩)
    refine ⟨C,cp,fun n s => ?_⟩
    let t := fun j : ℕ => (n:ℤ)-((D*j:ℕ):ℤ)
    have inj : Function.Injective t := by
      intro i j e
      simp only [t, sub_right_inj, Nat.cast_inj] at e
      exact Nat.eq_of_mul_eq_mul_left hd e
    have H := h n (s.image t) (by
      intro a ha
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
      unfold t; omega)
    rw [Finset.sum_image inj.injOn] at H
    rw [Finset.sum_mul]
    apply le_trans (le_of_eq _) H
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm _ (f _), mul_assoc, ← Real.rpow_add q0, ← he]
    unfold t
    push_cast
    ring_nf
  have aux : ∃ k' ≤ b, Decays q L k' f := by
    rcases hcase with ⟨rfl,hk,_⟩|⟨e,_⟩
    · exact ⟨k,hk,hf⟩
    exact ⟨0,Nat.zero_le _,soften hq hl e hf⟩
  obtain ⟨k',hk',hf'⟩ := aux
  obtain ⟨C,cp,h⟩ := shiftBound hq hl (le_refl 1) hf' D R he (fun _ => 0) (by simp)
  refine ⟨C,cp,fun n s => ?_⟩
  have H := (h n s).2
  simp only [sub_zero, Int.cast_natCast, Int.toNat_natCast] at H
  exact H.trans (by gcongr; simp)

private lemma toTail {q L : ℝ} {k : ℕ} {f : ℤ → ℝ}
    (hq : 1 < q) (hl : 0 < L) (hf : Decays q L k f)
    (tail : ℝ → ℝ) (B : ℝ) (hb : 0 ≤ B)
    (H : ∀ t : ℝ, 2 ≤ t → ∃ n : ℤ,
          2*Real.log t/Real.log q-B ≤ n ∧ (n:ℝ) ≤ 2*Real.log t/Real.log q+B ∧
          tail t ≤ f n) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 2 ≤ t →
          tail t ≤ C*t^(-2*L)*(1+Real.log t)^k := by
  obtain ⟨C,cp,h⟩ := hf
  have q0 : 0 < q := by linarith
  have logq := Real.log_pos hq
  let A := 1+B+2/Real.log q
  have ap : 0 < A := by unfold A; positivity
  refine ⟨C*A^k*q^(L*B), by positivity, fun t ht => ?_⟩
  obtain ⟨n,lo,hi,le⟩ := H t ht
  have tp : 0 < t := by linarith
  have lt := Real.log_pos (show 1 < t by linarith)
  have nt : 1+(n.toNat:ℝ) ≤ A*(1+Real.log t) := by
    have e : (n.toNat:ℝ) ≤ 2*Real.log t/Real.log q+B := by
      rcases le_total 0 n with hn|hn
      · rwa [← Int.cast_natCast, Int.toNat_of_nonneg hn]
      rw [Int.toNat_of_nonpos hn, Nat.cast_zero]; positivity
    unfold A
    rw [show 2*Real.log t/Real.log q = 2/Real.log q*Real.log t by ring] at e
    nlinarith [show 0 ≤ 2/Real.log q by positivity, mul_nonneg hb lt.le]
  have exp : q^(-(L*n)) ≤ q^(L*B)*t^(-2*L) := by
    rw [Real.rpow_def_of_pos q0, Real.rpow_def_of_pos q0, Real.rpow_def_of_pos tp,
      ← Real.exp_add, Real.exp_le_exp]
    have lo' := (div_le_iff₀ logq).mp (sub_le_iff_le_add.mp lo)
    nlinarith [mul_le_mul_of_nonneg_left lo' hl.le]
  apply le.trans
  calc
    _ ≤ C*(1+(n.toNat:ℝ))^k*q^(-(L*n)) := by
      rw [Real.rpow_neg q0.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact (h n).2.2
    _ ≤ C*(A*(1+Real.log t))^k*(q^(L*B)*t^(-2*L)) := by gcongr
    _ = _ := by rw [mul_pow]; ring

private lemma aggregate {I : Type} {q L R M A : ℝ} {b D : ℕ}
    (hq : 1 < q) (hr : 0 < R) (hm : 1 ≤ M) (ha : 0 ≤ A)
    (s : Finset I) (piece : I → ℤ → ℝ) (ann : ℤ → ℕ → ℝ) (V : ℤ → ℝ)
    (hv : ∀ n, 0 ≤ V n ∧ V n ≤ M)
    (hl : 0 < L)
    (hV : ∀ n : ℕ, V n ≤ M*∑' j, ann n j)
    (hann : ∀ n j, 0 ≤ ann n j ∧ ann n j ≤
      A*(q^(-R*j)*(∑ c ∈ s, piece c (n-((D*j:ℕ):ℤ)))))
    (hp : ∀ c ∈ s, ∃ B : ℝ, 0 < B ∧ (∀ t, piece c t ≤ B) ∧
      ∀ (n : ℕ) (u : Finset ℕ), (∑ j ∈ u, q^(-R*j)*piece c ((n:ℤ)-((D*j:ℕ):ℤ)))*
        q^(L*n) ≤ B*(1+(n:ℝ))^b) :
    (∀ n, Summable (ann n)) ∧ Decays q L b V := by
  classical
  have q0 : 0 < q := by linarith
  have mp : 0 < M := by linarith
  choose! B bp bu bw using hp
  let K := ∑ c ∈ s, B c
  have kp : 0 ≤ K := Finset.sum_nonneg fun c hc => (bp c hc).le
  have hs (n) : Summable (ann n) := by
    apply Summable.of_nonneg_of_le (fun j => (hann n j).1) _
      (((ehGeom hq hr).mul_right K).mul_left A)
    intro j
    apply (hann n j).2.trans
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun c hc => bu c hc _) (by positivity)) ha
  refine ⟨hs, M+M*(A*K), by positivity, fun n => ⟨(hv n).1,
    (hv n).2.trans (le_add_of_nonneg_right (by positivity)), ?_⟩⟩
  rcases lt_or_ge n 0 with hn|hn
  · apply le_trans (mul_le_of_le_one_right (hv n).1
      (Real.rpow_le_one_of_one_le_of_nonpos hq.le
        (mul_nonpos_of_nonneg_of_nonpos hl.le (by exact_mod_cast hn.le))))
    exact ((hv n).2.trans (le_add_of_nonneg_right (by positivity))).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by simp)))
  lift n to ℕ using hn
  simp only [Int.toNat_natCast, Int.cast_natCast]
  apply le_trans (mul_le_mul_of_nonneg_right (hV n) (by positivity))
  rw [mul_assoc, ← tsum_mul_right]
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left mp.le) (by positivity))
  rw [mul_assoc M]
  apply mul_le_mul_of_nonneg_left _ mp.le
  apply Real.tsum_le_of_sum_le (fun j => mul_nonneg (hann _ j).1 (by positivity))
  intro u
  apply le_trans (Finset.sum_le_sum fun j hj =>
    mul_le_mul_of_nonneg_right (hann (n:ℤ) j).2 (show 0 ≤ q^(L*n) by positivity))
  rw [← Finset.sum_mul, ← Finset.mul_sum, mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ha
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_mul]
  unfold K
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun c hc => bw c hc n u


set_option maxHeartbeats 4000000 in
private theorem part1 : (by
  classical
  exact (∀ (I : Type) [Fintype I] (q : ℝ) (p : ℕ)
      (N r z h a : I → ℕ) (sub : I → Finset I) (wild : I → I → Bool)
      (V : I → ℤ → ℝ) (δ : I → I → ℕ → ℤ) (M : ℝ),
      1 < q → 5 ≤ p → 1 ≤ M →
      let lam := fun i => (1:ℝ)/2+1/(h i:ℝ)
      (∀ i n, 0 ≤ V i n ∧ V i n ≤ M) →
      (∀ i, N i=0 → ∀ n : ℤ, M < (n:ℝ) → V i n=0) →
      (∀ i, N i ≠ 0 → 0 < h i ∧ 0 < a i ∧ 0 < r i ∧
        (2:ℝ)*N i*lam i ≤ (r i:ℝ)+N i) →
      (∀ i, ∀ c ∈ sub i, N c < N i ∧ (wild i c=true → p ≤ h i) ∧
        (∀ m, |(δ i c m:ℝ)| ≤ M) ∧
        (N c ≠ 0 → h c ≤ h i ∧ (h c=h i → a c ≤ a i ∧
          ((2:ℝ)*N i*lam i=(r i:ℝ)+N i → a c<a i)))) →
      let piece := fun i c (l : ℤ) =>
        if wild i c then ∑' m : ℕ, q^(-((p:ℝ)-1)*m)*
          V c (l-((p*m:ℕ):ℤ)-δ i c m)
        else V c (l-δ i c 0)
      ∀ (T : I → ℤ → ℕ → ℝ) (d : ℕ) (probe : I → ℤ → Fin d → ℂ),
      (∀ i l j, 0 ≤ T i l j ∧ T i l j ≤ M*q^((N i:ℝ)*j)*(∑ u, ‖probe i l u‖)) →
      (∀ i l u, ‖probe i l u‖ ≤ M*(∑ c ∈ sub i, piece i c l)) →
      let ann := fun i (n : ℤ) (j : ℕ) =>
        q^(-((r i+2*N i+z i:ℕ):ℝ)*j)*q^((z i:ℝ)*j)*
          T i (n-((2*N i*j:ℕ):ℤ)) j
      (∀ i, N i ≠ 0 → ∀ n : ℕ, V i n ≤ M*∑' j : ℕ, ann i n j) →
      ∀ i, N i ≠ 0 →
        (∀ j : ℕ, q^(-((r i+2*N i+z i:ℕ):ℝ)*j)*q^((z i:ℝ)*j)*q^((N i:ℝ)*j)=
          q^(-((r i+N i:ℕ):ℝ)*j)) ∧
        (∀ n : ℤ, Summable (ann i n)) ∧
        (∀ l j, T i l j ≤ d*M^2*q^((N i:ℝ)*j)*(∑ c ∈ sub i, piece i c l)) ∧
        (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, V i n ≤ C*(1+(n:ℝ))^(a i-1)*q^(-lam i*n)) ∧
        ∀ (tail : ℝ → ℝ) (B : ℝ), 0 ≤ B →
        (∀ t : ℝ, 2 ≤ t → ∃ n : ℤ,
          2*Real.log t/Real.log q-B ≤ n ∧ (n:ℝ) ≤ 2*Real.log t/Real.log q+B ∧
          tail t ≤ V i n) →
        ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 2 ≤ t →
          tail t ≤ C*t^(-2*lam i)*(1+Real.log t)^(a i-1))) := by
  classical
  intro I _ q p N r z h a sub wild V δ M hq hp hm lam hv hz hr hs piece T d probe ht hprobe ann hV
  have q0 : 0 < q := by linarith
  have mp : 0 < M := by linarith
  have lower (i) (c) (hc : c ∈ sub i) := (hs i c hc).1
  have lp (i) : 0 < lam i := by unfold lam; positivity
  have cancel (i) (j : ℕ) :
      q^(-((r i+2*N i+z i:ℕ):ℝ)*j)*q^((z i:ℝ)*j)*q^((N i:ℝ)*j)=
          q^(-((r i+N i:ℕ):ℝ)*j) := by
    rw [← Real.rpow_add q0, ← Real.rpow_add q0]
    push_cast
    ring_nf
  have test (i l j) : T i l j ≤ d*M^2*q^((N i:ℝ)*j)*(∑ c ∈ sub i, piece i c l) := by
    apply (ht i l j).2.trans
    have H := Finset.sum_le_sum (s := Finset.univ) (fun u _ => hprobe i l u)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at H
    apply (mul_le_mul_of_nonneg_left H (show 0 ≤ M*q^((N i:ℝ)*j) by positivity)).trans
    exact le_of_eq (by ring)
  have inductionStep : ∀ i, N i ≠ 0 →
      (∀ n, Summable (ann i n)) ∧ Decays q (lam i) (a i-1) (V i) := by
    apply ehDescend N sub lower
    intro i ih hi
    obtain ⟨hiH,hiA,hiR,hiL⟩ := hr i hi
    let D := 2*N i
    let R : ℝ := (↑(r i+N i:ℕ):ℝ)
    have dp : 0 < D := by unfold D; omega
    have rp : 0 < R := by unfold R; positivity
    have le : lam i*D ≤ R := by unfold R D; push_cast; linarith
    apply aggregate (D := D) hq rp hm (show 0 ≤ (d:ℝ)*M^2 by positivity)
      (sub i) (piece i) (ann i) (V i) (hv i) (lp i) (hV i hi)
    · intro n j
      unfold ann
      constructor
      · exact mul_nonneg (by positivity) (ht _ _ _).1
      apply le_trans (mul_le_mul_of_nonneg_left (test i _ j) (by positivity))
      apply le_of_eq
      unfold R D
      rw [← cancel i j]
      ring
    intro c hc
    obtain ⟨_,hw,hd,hcN⟩ := hs i c hc
    have pp : (5:ℝ) ≤ p := by exact_mod_cast hp
    have pp' : (0:ℝ) < p := by linarith
    have wildgap (w : wild i c = true) : lam i*p < (p:ℝ)-1 := by
      have hi' : (0:ℝ) < h i := by positivity
      have ph : (p:ℝ) ≤ h i := by exact_mod_cast hw w
      have small : 1/(h i:ℝ)*p ≤ 1 := by
        rw [one_div, inv_mul_le_iff₀ hi']; simpa using ph
      unfold lam
      linarith
    have margin : ∃ U : ℝ, lam i < U ∧ (wild i c = true → U*p < (p:ℝ)-1) := by
      by_cases w : wild i c = true
      · obtain ⟨U,hU,hU'⟩ := exists_between ((lt_div_iff₀ pp').mpr (wildgap w))
        exact ⟨U,hU,fun _ => (lt_div_iff₀ pp').mp hU'⟩
      exact ⟨lam i+1,by linarith,fun e => (w e).elim⟩
    obtain ⟨U,hu,gu⟩ := margin
    have child : ∃ (L : ℝ) (k : ℕ), 0 < L ∧ Decays q L k (V c) ∧
        (wild i c = true → L*p < (p:ℝ)-1) ∧
        ((lam i = L ∧ k ≤ a i-1 ∧ (lam i*D = R → k < a i-1)) ∨
          (lam i < L ∧ k = 0)) := by
      by_cases h0 : N c = 0
      · have up := (lp i).trans hu
        refine ⟨U,0,up,?_,gu,Or.inr ⟨hu,rfl⟩⟩
        refine ⟨M+M*q^(U*M), by positivity, fun n => ⟨(hv c n).1,
          (hv c n).2.trans (le_add_of_nonneg_right (by positivity)), ?_⟩⟩
        rw [pow_zero, mul_one]
        rcases lt_or_ge M (n:ℝ) with hn|hn
        · rw [hz c h0 n hn, zero_mul]; positivity
        exact (mul_le_mul (hv c n).2 (Real.rpow_le_rpow_of_exponent_le hq.le
          (mul_le_mul_of_nonneg_left hn up.le)) (by positivity) mp.le).trans
            (le_add_of_nonneg_left mp.le)
      have decay := (ih c hc h0).2
      obtain ⟨hh,ha⟩ := hcN h0
      obtain ⟨ch,ca,_,_⟩ := hr c h0
      rcases hh.eq_or_lt with e|e
      · obtain ⟨a1,a2⟩ := ha e
        have eq : lam i = lam c := by unfold lam; rw [e]
        refine ⟨lam i,a c-1,lp i,eq.symm ▸ decay,wildgap,Or.inl ⟨rfl,by omega,?_⟩⟩
        intro eq'
        unfold R D at eq'
        push_cast at eq'
        have := a2 (by linarith)
        omega
      have lt : lam i < lam c := by
        unfold lam
        exact add_lt_add_right (one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast e)) _
      obtain ⟨L,lo,high⟩ := exists_between (lt_min hu lt)
      have pos := (lp i).trans lo
      refine ⟨L,0,pos,soften hq pos (lt_min_iff.mp high).2 decay,?_,Or.inr ⟨lo,rfl⟩⟩
      exact fun w => (mul_lt_mul_of_pos_right (lt_min_iff.mp high).1 pp').trans (gu w)
    obtain ⟨L,k,pos,dec,gap,mode⟩ := child
    have pdec : Decays q L k (piece i c) := pieceDecay hq pos hm dec p (wild i c) gap (δ i c) hd
    obtain ⟨B,bp,bw⟩ := annBound hq (lp i) dp le pdec mode
    obtain ⟨C,cp,ch⟩ := pdec
    refine ⟨C+B,by positivity,fun t => (ch t).2.1.trans (le_add_of_nonneg_right bp.le),fun n u => ?_⟩
    exact (bw n u).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left cp.le) (by positivity))
  intro i hi
  obtain ⟨summ,dec⟩ := inductionStep i hi
  refine ⟨cancel i,summ,test i,?_,toTail hq (lp i) dec⟩
  obtain ⟨C,cp,ch⟩ := dec
  refine ⟨C,cp,fun n => ?_⟩
  rw [neg_mul, Real.rpow_neg q0.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  simpa using (ch n).2.2

set_option maxHeartbeats 4000000 in
theorem Conjectures.EdgePublic.HcGoodCharacteristicDescentAndEndpoints : (by
  classical
  exact ((∀ (I : Type) [Fintype I] [Nonempty I] (b t : I → ℕ) (r N h a : ℕ),
      0<h → (∀ i, 0 < b i ∧ 0 < t i ∧ t i ≤ h) → (∃ i, t i=h) →
      r=∑ i, b i → 2*N=∑ i, b i*t i → a=(Finset.univ.filter (fun i => t i=h)).card →
      let l := (1:ℝ)/2+1/(h:ℝ)
      0<a ∧ (2:ℝ)*N*l ≤ (r:ℝ)+N ∧
      ((2:ℝ)*N*l=(r:ℝ)+N ↔ a=Fintype.card I)) ∧
    (∀ (I : Type) [Fintype I] (q : ℝ) (p : ℕ)
      (N r z h a : I → ℕ) (sub : I → Finset I) (wild : I → I → Bool)
      (V : I → ℤ → ℝ) (δ : I → I → ℕ → ℤ) (M : ℝ),
      1 < q → 5 ≤ p → 1 ≤ M →
      let lam := fun i => (1:ℝ)/2+1/(h i:ℝ)
      (∀ i n, 0 ≤ V i n ∧ V i n ≤ M) →
      (∀ i, N i=0 → ∀ n : ℤ, M < (n:ℝ) → V i n=0) →
      (∀ i, N i ≠ 0 → 0 < h i ∧ 0 < a i ∧ 0 < r i ∧
        (2:ℝ)*N i*lam i ≤ (r i:ℝ)+N i) →
      (∀ i, ∀ c ∈ sub i, N c < N i ∧ (wild i c=true → p ≤ h i) ∧
        (∀ m, |(δ i c m:ℝ)| ≤ M) ∧
        (N c ≠ 0 → h c ≤ h i ∧ (h c=h i → a c ≤ a i ∧
          ((2:ℝ)*N i*lam i=(r i:ℝ)+N i → a c<a i)))) →
      let piece := fun i c (l : ℤ) =>
        if wild i c then ∑' m : ℕ, q^(-((p:ℝ)-1)*m)*
          V c (l-((p*m:ℕ):ℤ)-δ i c m)
        else V c (l-δ i c 0)
      ∀ (T : I → ℤ → ℕ → ℝ) (d : ℕ) (probe : I → ℤ → Fin d → ℂ),
      (∀ i l j, 0 ≤ T i l j ∧ T i l j ≤ M*q^((N i:ℝ)*j)*(∑ u, ‖probe i l u‖)) →
      (∀ i l u, ‖probe i l u‖ ≤ M*(∑ c ∈ sub i, piece i c l)) →
      let ann := fun i (n : ℤ) (j : ℕ) =>
        q^(-((r i+2*N i+z i:ℕ):ℝ)*j)*q^((z i:ℝ)*j)*
          T i (n-((2*N i*j:ℕ):ℤ)) j
      (∀ i, N i ≠ 0 → ∀ n : ℕ, V i n ≤ M*∑' j : ℕ, ann i n j) →
      ∀ i, N i ≠ 0 →
        (∀ j : ℕ, q^(-((r i+2*N i+z i:ℕ):ℝ)*j)*q^((z i:ℝ)*j)*q^((N i:ℝ)*j)=
          q^(-((r i+N i:ℕ):ℝ)*j)) ∧
        (∀ n : ℤ, Summable (ann i n)) ∧
        (∀ l j, T i l j ≤ d*M^2*q^((N i:ℝ)*j)*(∑ c ∈ sub i, piece i c l)) ∧
        (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, V i n ≤ C*(1+(n:ℝ))^(a i-1)*q^(-lam i*n)) ∧
        ∀ (tail : ℝ → ℝ) (B : ℝ), 0 ≤ B →
        (∀ t : ℝ, 2 ≤ t → ∃ n : ℤ,
          2*Real.log t/Real.log q-B ≤ n ∧ (n:ℝ) ≤ 2*Real.log t/Real.log q+B ∧
          tail t ≤ V i n) →
        ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 2 ≤ t →
          tail t ≤ C*t^(-2*lam i)*(1+Real.log t)^(a i-1)) ∧
    (∀ (R I : Type) [CommRing R] [Fintype I] (A : Subring R) (q T : Rˣ)
      (p b k m : ℕ) (N r : I → ℕ) (Z : I → R) (sub : I → Finset I),
      5 ≤ p → 0 < b → (q:R) ∈ A → (↑q⁻¹:R) ∈ A → (T:R) ∈ A → (↑T⁻¹:R) ∈ A →
      (∀ i, 2*N i ≤ m) → (∀ i, ∀ c ∈ sub i, N c < N i) →
      let extra := 1-(↑q⁻¹:R)^(p-1)*(T:R)^p
      let fac := fun i => if N i=0 then (1:R) else
        ∏ j : Fin (N i+1), ∏ v : Fin k → Fin (N i+1),
          let L : ℤ := (r i:ℤ)+2*N i-j.val-(∑ t, ((v t).val:ℤ))
          1-(↑(q^(-((b:ℤ)*L))):R)*(T:R)^(2*N i*b)
      (∀ i, N i=0 → Z i ∈ A) →
      (∀ i, N i ≠ 0 → ∃ (x : A) (y : I → A) (u : Bool),
        fac i*(if u then extra else 1)*Z i=(x:R)+∑ c ∈ sub i, (y c:R)*Z c) →
      let D := (∏ i, (fac i)^m)*extra^m
      (∀ i, D*Z i ∈ A) ∧
      (∀ (x : A) (y : I → A), D*((x:R)+∑ i, (y i:R)*Z i) ∈ A)) ∧
    (∀ (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] (n r : ℕ)
      (α : Fin r → (Fin n → F) →ₗ[F] F) (m : ℕ) (c : Fin m → Fin r → F),
      LinearIndependent F α → (∀ i, c i ≠ 0) →
      ∃ O : Set (Fin n → F), IsOpen O ∧ O.Nonempty ∧
        ∀ x ∈ O, ∀ y ∈ O, (∀ j, α j x ≠ 0 ∧ ‖α j x‖=‖α j y‖) ∧
          ∀ i, (∑ j, c i j*α j x) ≠ 0 ∧ ‖∑ j, c i j*α j x‖=‖∑ j, c i j*α j y‖) ∧
    (∀ (a h j₀ L : ℕ) (n r : Fin a → ℕ) (q c W : ℝ),
      0<a → 0<h → 0<L → 1<q → 0<c → 0<W →
      (∀ i, 0<n i ∧ n i=h*r i ∧ n i ∣ L) →
      let J := fun (b : Fin a → ℕ) i => j₀+L/n i*b i
      let level := fun k => (∑ i, n i*j₀)+L*k
      let lam := (1:ℝ)/2+1/(h:ℝ)
      ∀ (blocks : ℕ → Finset (Fin a → ℕ)) (vol : (Fin a → ℕ) → ℝ) (mass : ℕ → ℝ),
      (∀ k b, b ∈ blocks k ↔ ∑ i, b i=k) →
      (∀ b, c*q^(-(∑ i, (r i:ℝ)*J b i)-(∑ i, (n i:ℝ)*J b i)/2) ≤ vol b) →
      (∀ k, (∑ b ∈ blocks k, vol b) ≤ W*mass k) →
      (∀ k, (blocks k).card=Nat.choose (k+a-1) (a-1) ∧
        ∀ b ∈ blocks k, ∑ i, n i*J b i=level k) ∧
      (∃ C : ℝ, 0<C ∧ ∀ k : ℕ, C*(1+(k:ℝ))^(a-1)*q^(-lam*level k) ≤ mass k) ∧
      ¬Summable (fun k => mass k*q^(lam*level k)) ∧
      (1<a → ¬BddAbove (Set.range (fun k => mass k*q^(lam*level k))))) ∧
    ∀ p : ℕ, Nat.Prime p →
      ∀ r w : ℕ, (r=2 ∧ w=12 ∨ r=4 ∧ w=1152 ∨ r=6 ∧ w=51840 ∨
        r=7 ∧ w=2903040 ∨ r=8 ∧ w=696729600) →
        (if r=8 then 7 else 5) ≤ p →
        Nat.Coprime p w ∨ (5 ≤ p ∧ r ≤ 2*p-3))) := by
  exact ⟨part0, part1, part2, part3, part4, part5⟩
