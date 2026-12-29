import Mathlib

namespace SpectralDeletion

variable {a t : ℕ} {S E U : Type*} [Fintype S] [Field E]
  [AddCommGroup U] [Module E U]

lemma mixed (p : S → Fin a → E) (M : S → U)
    (mom : ∀ J : Finset (Fin a), t < J.card → ∑ s, (∏ i ∈ J, p s i) • M s = 0)
    (J K : Finset (Fin a)) (large : t < J.card)
    (dis : ∀ i ∈ K, i ∉ J) :
    ∑ s, ((∏ i ∈ J, p s i) * ∏ i ∈ K, (1 - p s i)) • M s = 0 := by
  induction K using Finset.induction_on generalizing J with
  | empty => simpa using mom J large
  | @insert i K ni ih =>
    have h : i ∉ J := dis i (Finset.mem_insert_self _ _)
    have d : ∀ j ∈ K, j ∉ J := fun j hj => dis j (Finset.mem_insert_of_mem hj)
    have d' : ∀ j ∈ K, j ∉ insert i J := by
      intro j hj he
      rcases Finset.mem_insert.mp he with rfl | hj'
      · exact ni hj
      · exact d j hj hj'
    have large' : t < (insert i J).card := by rw [Finset.card_insert_of_notMem h];omega
    have term (s : S) :
        (∏ j ∈ J, p s j) * (∏ j ∈ insert i K, (1-p s j)) =
        (∏ j ∈ J, p s j) * (∏ j ∈ K, (1-p s j)) -
        (∏ j ∈ insert i J, p s j) * (∏ j ∈ K, (1-p s j)) := by
      rw [Finset.prod_insert ni,Finset.prod_insert h]
      ring
    simp_rw [term,sub_smul]
    rw [Finset.sum_sub_distrib,ih J large d,ih _ large' d',sub_zero]

open Classical in
lemma deleted (p : S → Fin a → E) (M : S → U)
    (mom : ∀ J : Finset (Fin a), t < J.card → ∑ s, (∏ i ∈ J, p s i) • M s = 0)
    (u : Fin a → E) (hu : ∀ i, u i ≠ 0) :
    ∃ c : S → E, (∀ s, t < (Finset.univ.filter (fun i => p s i = u i)).card → c s = 0) ∧
      (∑ s, M s) = ∑ s, c s • M s := by
  classical
  let w := fun s i => p s i / u i
  let weight := fun (s : S) (J : Finset (Fin a)) =>
    (∏ i ∈ J, w s i) * ∏ i ∈ Finset.univ \ J, (1-w s i)
  let sums := (Finset.univ : Finset (Fin a)).powerset
  let low := sums.filter fun J => J.card ≤ t
  have scaled (J : Finset (Fin a)) (hj : t < J.card) : ∑ s, (∏ i ∈ J, w s i) • M s = 0 := by
    calc
      _ = (∏ i ∈ J, u i)⁻¹ • ∑ s, (∏ i ∈ J, p s i) • M s := by
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro s _
        unfold w
        rw [Finset.prod_div_distrib,div_eq_mul_inv,mul_comm,mul_smul]
      _ = 0 := by rw [mom _ hj,smul_zero]
  have total (s : S) : ∑ J ∈ sums, weight s J = 1 := by
    unfold sums weight
    rw [← Finset.prod_add (w s) (fun i => 1 - w s i)]
    simp
  refine ⟨fun s => ∑ J ∈ low, weight s J, ?_, ?_⟩
  · intro s hs
    apply Finset.sum_eq_zero
    intro J hj
    obtain ⟨i,hi,hij⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (lt_of_le_of_lt (Finset.mem_filter.mp hj).2 hs)
    unfold weight
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,hij⟩)
    exact sub_eq_zero.mpr (by unfold w; rw [(Finset.mem_filter.mp hi).2, div_self (hu i)])
  · calc
      ∑ s, M s = ∑ s, (∑ J ∈ sums, weight s J) • M s := by simp [total]
      _ = ∑ s, (∑ J ∈ low, weight s J) • M s := by
        simp_rw [Finset.sum_smul]
        conv_lhs => rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro J hJ hnot
        have hj : t < J.card := lt_of_not_ge fun h => hnot (Finset.mem_filter.mpr ⟨hJ,h⟩)
        exact mixed w M scaled J _ hj fun _ hi => (Finset.mem_sdiff.mp hi).2

def initial (a b : ℕ) := (Finset.univ : Finset (Fin a)).filter fun i => i.val < b

lemma cardPrefix {a b : ℕ} (h : b ≤ a) : (initial a b).card = b := by
  rcases h.eq_or_lt with rfl | h
  · simp [initial]
  · have he : initial a b = Finset.Iio (⟨b,h⟩ : Fin a) := by
      ext i
      simp [initial, Fin.lt_def]
    rw [he,Fin.card_Iio]

/-- Each quotient of two distinct initial weights is a high-degree
squarefree monomial, so it kills the corresponding moment. -/
lemma triangular (p : S → Fin a → E) (nz : ∀ s i, p s i ≠ 0)
    (M : S → U)
    (mom : ∀ J : Finset (Fin a), t < J.card → ∑ s, (∏ i ∈ J, p s i) • M s = 0) :
    ∃ w : Fin (1+a/(t+1)) → S → E, (∀ i s, w i s ≠ 0) ∧
      ∀ i j, i < j → ∑ s, ((w i s)⁻¹ * w j s) • M s = 0 := by
  let N := 1+a/(t+1)
  let P := fun i : Fin N => initial a (i.val*(t+1))
  have card (i : Fin N) : (P i).card = i.val*(t+1) :=
    cardPrefix ((Nat.le_div_iff_mul_le (show 0 < t+1 by omega)).mp (by unfold N at i;omega))
  have pn (i : Fin N) (s : S) : (∏ j ∈ P i, p s j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => nz s j
  refine ⟨fun i s => ∏ j ∈ P i, p s j,pn,?_⟩
  intro i j ij
  have hji := Nat.mul_le_mul_right (t+1) (show i.val+1 ≤ j.val from ij)
  rw [Nat.succ_mul] at hji
  have sub : P i ⊆ P j := by
    intro x hx
    have hx' : x.val < i.val*(t+1) := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
  have large : t < (P j \ P i).card := by rw [Finset.card_sdiff_of_subset sub,card,card];omega
  rw [← mom _ large]
  apply Finset.sum_congr rfl
  intro s _
  dsimp only
  rw [mul_comm,← Finset.prod_sdiff sub (f := p s),mul_inv_cancel_right₀ (pn i s)]

variable {X Y : Type*} [AddCommGroup X] [Module E X] [AddCommGroup Y] [Module E Y]
  [FiniteDimensional E Y]

/-- Recover the first nonzero input by testing against reciprocal weights.
No division by a dimension or use of a trace is needed. -/
lemma packing {N : ℕ} (A : S → X →ₗ[E] Y)
    (d : S → ℕ) (R : ∀ s, X →ₗ[E] (Fin (d s) → E))
    (G : ∀ s, (Fin (d s) → E) →ₗ[E] Y)
    (fac : ∀ s, A s = (G s).comp (R s))
    (w : Fin N → S → E) (nz : ∀ i s, w i s ≠ 0)
    (tri : ∀ i j, i < j → ∑ s, ((w i s)⁻¹ * w j s) • A s = 0) :
    N * Module.finrank E (LinearMap.range (∑ s, A s)) ≤ ∑ s, d s := by
  classical
  let B := ∑ s, A s
  obtain ⟨L,hL⟩ := B.rangeRestrict.exists_rightInverse_of_surjective B.range_rangeRestrict
  have sec (x : B.range) : B (L x) = x.val :=
    congrArg Subtype.val (DFunLike.congr_fun hL x)
  let F : (Fin N → B.range) →ₗ[E] (∀ s, Fin (d s) → E) :=
    { toFun := fun x s => ∑ j, w j s • R s (L (x j))
      map_add' := by
        intro x y
        funext s
        simp only [Pi.add_apply,map_add,smul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        funext s
        simp only [Pi.smul_apply,map_smul,RingHom.id_apply,Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _ }
  have inj : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    by_contra xn
    obtain ⟨i,hi⟩ := Function.ne_iff.mp xn
    obtain ⟨j,hj,least⟩ := Finset.exists_min_image
      (Finset.univ.filter (fun i => x i ≠ 0)) id ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    have term (i : Fin N) (ne : i ≠ j) :
        ∑ s, ((w j s)⁻¹ * w i s) • A s (L (x i)) = 0 := by
      rcases lt_or_gt_of_ne ne with lt | gt
      · have zi : x i = 0 := by
          by_contra en
          exact lt.not_ge (least i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,en⟩))
        simp [zi]
      · have he := DFunLike.congr_fun (tri j i gt) (L (x i))
        simpa only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.zero_apply] using he
    have sum0 : (∑ s, (w j s)⁻¹ • G s (F x s)) = 0 := by simp [hx]
    have isolate : (∑ s, (w j s)⁻¹ • G s (F x s)) = (x j).val := by
      change (∑ s, (w j s)⁻¹ • G s (∑ i, w i s • R s (L (x i)))) = _
      have applyA (s : S) (z : X) : G s (R s z) = A s z := by rw [fac];rfl
      simp_rw [map_sum,map_smul,Finset.smul_sum,←mul_smul,applyA]
      rw [Finset.sum_comm,Finset.sum_eq_single j]
      · simp_rw [inv_mul_cancel₀ (nz j _),one_smul]
        rw [←LinearMap.sum_apply]
        exact sec (x j)
      · exact fun i _ ne => term i ne
      · exact fun h => (h (Finset.mem_univ j)).elim
    exact (Finset.mem_filter.mp hj).2 (Subtype.ext (isolate.symm.trans sum0))
  have le := LinearMap.finrank_le_finrank_of_injective inj
  simpa [Module.finrank_pi_fintype,B] using le
end SpectralDeletion

theorem Conjectures.LanglandsBridges.GysinSpectralDeletionRank : (by
  classical
  exact
    ∀ (E : Type*) [Field E] [CharZero E] (a t : ℕ), 1 ≤ a →
      let I := Fin a
      ∀ (S : Type*) [Fintype S] (m b : I → ℕ) (arm : I → Bool)
        (ω : S → I → ℤ) (cart : I → ℤ),
        (∀ i, ¬ 3 ∣ m i) → (∀ i, 1 ≤ b i) →
        let n := fun i => (if arm i then 8 else 4) + 6 * b i
        let val := fun i (z : ℤ) =>
          (m i : E) * (n i : E) / 2 - 3 * (z : E)
        let p := fun s i => val i (ω s i)
        let hits := fun (s : S) (u : I → E) =>
          (Finset.univ.filter (fun i => p s i = u i)).card
        ∀ (U : Type*) [AddCommGroup U] [Module E U] (M : S → U),
          (∀ J : Finset I, t < J.card →
            (∑ s, (∏ i ∈ J, p s i) • M s) = 0) →
          let sectionMap := ∑ s, M s
          (∀ i (z : ℤ), val i z ≠ 0) ∧
          (∀ u : I → E, (∀ i, u i ≠ 0) →
            ∃ c : S → E, (∀ s, (t < hits s u → c s = 0)) ∧
              sectionMap = ∑ s, c s • M s) ∧
          (∃ c : S → E,
            (∀ s, (t < (Finset.univ.filter (fun i => ω s i = cart i)).card → c s = 0)) ∧
              sectionMap = ∑ s, c s • M s) ∧
          (∀ (X Y : Type*) [AddCommGroup X] [Module E X] [FiniteDimensional E X]
            [AddCommGroup Y] [Module E Y] [FiniteDimensional E Y]
            (H : U →+ (X →ₗ[E] Y)) (d : S → ℕ)
            (R : ∀ s, X →ₗ[E] (Fin (d s) → E))
            (G : ∀ s, (Fin (d s) → E) →ₗ[E] Y),
            (∀ s, H (M s) = (G s).comp (R s)) →
            (1 + a / (t+1)) * Module.finrank E ↥(LinearMap.range (H sectionMap)) ≤
              ∑ s, d s)) := by
  classical
  intro E _ _ a t _ I S _ m b arm ω cart hm _ n val p hits U _ _ M mom sectionMap
  let half := fun i => (if arm i then 4 else 2) + 3 * b i
  let z := fun (i : I) (x : ℤ) => (m i : ℤ) * (half i : ℤ) - 3*x
  have asInt (i : I) (x : ℤ) : val i x = (z i x : E) := by
    have two : n i = 2 * half i := by unfold n half; split <;> omega
    unfold val z
    rw [two]
    push_cast
    ring
  have nonzero (i : I) (x : ℤ) : val i x ≠ 0 := by
    rw [asInt]
    apply Int.cast_ne_zero.mpr
    intro he
    have gap : ¬ 3 ∣ half i := by unfold half;split <;> omega
    have h : (3 : ℤ) ∣ (m i : ℤ) * (half i : ℤ) := ⟨x,sub_eq_zero.mp he⟩
    have hn : 3 ∣ m i * half i := by exact_mod_cast h
    exact ((Nat.prime_three.dvd_mul.mp hn).elim (hm i) gap)
  refine ⟨nonzero,SpectralDeletion.deleted p M mom,?_,?_⟩
  · obtain ⟨c,hc,eq⟩ := SpectralDeletion.deleted p M mom
      (fun i => val i (cart i)) (fun i => nonzero _ _)
    refine ⟨c,?_,eq⟩
    intro s hs
    apply hc
    refine lt_of_lt_of_le hs (Finset.card_le_card ?_)
    intro i hi
    obtain ⟨ine,ei⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨ine,congrArg (val i) ei⟩
  · intro X Y _ _ _ _ _ _ H d R G fac
    let A := fun s => H (M s)
    have transfer (J : Finset I) (hj : t < J.card) :
        ∑ s, (∏ i ∈ J, p s i) • A s = 0 := by
      have eq (s : S) : (∏ i ∈ J, p s i) • A s = H ((∏ i ∈ J, p s i) • M s) := by
        have he : (∏ i ∈ J, p s i) = ((∏ i ∈ J, z i (ω s i) : ℤ) : E) := by
          rw [Int.cast_prod]
          exact Finset.prod_congr rfl fun i _ => asInt i _
        rw [he,Int.cast_smul_eq_zsmul,Int.cast_smul_eq_zsmul,map_zsmul]
      simp_rw [eq]
      rw [←map_sum,mom J hj,map_zero]
    obtain ⟨w,hw,tri⟩ := SpectralDeletion.triangular p
      (fun _ _ => nonzero _ _) A transfer
    unfold sectionMap
    rw [map_sum]
    exact SpectralDeletion.packing A d R G fac w hw tri
