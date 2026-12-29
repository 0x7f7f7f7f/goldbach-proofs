import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Counts

noncomputable section
open scoped Classical Topology
namespace ACG
namespace MatrixGap

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

private theorem pow_entries {M : Matrix I I ℝ} (h0 : ∀ i j, 0 ≤ M i j)
    (n : ℕ) (i j : I) : 0 ≤ (M ^ n) i j := by
  induction n generalizing j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split <;> simp
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (ih k) (h0 k j)

private theorem pow_restrict {M : Matrix I I ℝ} (h0 : ∀ i j, 0 ≤ M i j)
    (e : J ↪ I) (n : ℕ) (i j : J) :
    (M.submatrix e e ^ n) i j ≤ (M ^ n) (e i) (e j) := by
  induction n generalizing j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, e.injective.eq_iff, le_refl]
  | succ n ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    let f := fun k => (M ^ n) (e i) k * M k (e j)
    calc
      _ ≤ ∑ k : J, f (e k) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (ih k) (h0 _ _)
      _ = ∑ k ∈ Finset.univ.map e, f k := (Finset.sum_map _ _ _).symm
      _ ≤ ∑ k : I, f k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun k _ _ => mul_nonneg (pow_entries h0 n _ _) (h0 _ _))

private theorem pow_eigen {M : Matrix I I ℝ} {u : I → ℝ} {R : ℝ}
    (he : M.mulVec u = R • u) (d : ℕ) :
    (M ^ d).mulVec u = R ^ d • u := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, he, smul_smul, pow_succ]

private theorem drop_strict {M : Matrix I I ℝ} {u : I → ℝ} {R : ℝ}
    (h0 : ∀ i j, 0 ≤ M i j) (hu : ∀ i, 0 < u i) (he : M.mulVec u = R • u)
    (e : J ↪ I) (p : I) (hmiss : ∀ i, e i ≠ p)
    {d : ℕ} (hp : ∀ i j, 0 < (M ^ d) i j) (i : J) :
    ∑ j, (M.submatrix e e ^ d) i j * u (e j) < R ^ d * u (e i) := by
  let f := fun j => (M ^ d) (e i) j * u j
  have hpos (j : I) : 0 < f j := mul_pos (hp _ _) (hu _)
  have hnot : p ∉ Finset.univ.map e := by
    intro h
    obtain ⟨a, _, ha⟩ := Finset.mem_map.1 h
    exact hmiss a ha
  calc
    _ ≤ ∑ j : J, f (e j) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
        (pow_restrict h0 e d i j) (hu _).le
    _ = ∑ j ∈ Finset.univ.map e, f j := (Finset.sum_map _ _ _).symm
    _ < ∑ j ∈ insert p (Finset.univ.map e), f j := by
      rw [Finset.sum_insert hnot]
      exact lt_add_of_pos_left _ (hpos p)
    _ ≤ ∑ j : I, f j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => (hpos j).le
    _ = R ^ d * u (e i) := congrFun (pow_eigen he d) (e i)

omit [DecidableEq I] in
private theorem choose_base {R : ℝ} (hR : 0 < R) {d : ℕ} {f v : I → ℝ}
    (hf : ∀ i, f i < R ^ d * v i) :
    ∃ t : ℝ, 0 < t ∧ t < R ∧ ∀ i, f i < t ^ d * v i := by
  have hall : ∀ᶠ t : ℝ in 𝓝 R, ∀ i, f i < t ^ d * v i := by
    apply Filter.eventually_all.2
    intro i
    exact continuousAt_const.eventually_lt
      ((continuous_pow d).continuousAt.mul continuousAt_const) (hf i)
  have hpos : ∀ᶠ t : ℝ in 𝓝 R, 0 < t := Ioi_mem_nhds hR
  have hlt : ∀ᶠ t : ℝ in 𝓝[<] R, t < R := self_mem_nhdsWithin
  exact ((hpos.filter_mono nhdsWithin_le_nhds).and
    (hlt.and (hall.filter_mono nhdsWithin_le_nhds))).exists

omit [DecidableEq I] in
private theorem finite_upper (f : I → ℝ) : ∃ b : ℝ, 0 < b ∧ ∀ i, f i ≤ b := by
  have h : 0 ≤ ∑ i, |f i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  refine ⟨(∑ i, |f i|) + 1, by positivity, fun i => (le_abs_self _).trans ?_⟩
  exact (Finset.single_le_sum (f := fun i => |f i|) (fun i _ => abs_nonneg _)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_right zero_le_one)

private theorem block_bound {Q : Matrix I I ℝ} {t : ℝ} {v : I → ℝ}
    (h0 : ∀ i j, 0 ≤ Q i j) (ht : 0 < t) (hv : ∀ i, 0 < v i)
    {d : ℕ} (hd : 0 < d) (hblock : ∀ i, ∑ j, (Q ^ d) i j * v j < t ^ d * v i) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) i j, (Q ^ n) i j ≤ C * t ^ n := by
  obtain ⟨B, hB, hb⟩ := finite_upper fun z : Fin d × I × I =>
    (Q ^ z.1.val) z.2.1 z.2.2 / (t ^ z.1.val * v z.2.1)
  have hw (n : ℕ) : ∀ i j, (Q ^ n) i j ≤ B * (t ^ n * v i) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i j
      by_cases hn : n < d
      · exact (div_le_iff₀ (mul_pos (pow_pos ht n) (hv i))).1 (hb (⟨n, hn⟩, i, j))
      let k := n - d
      have hnk : n = d + k := (Nat.add_sub_of_le (not_lt.1 hn)).symm
      have hk : k < n := by omega
      calc
        _ = ∑ a, (Q ^ d) i a * (Q ^ k) a j := by rw [hnk, pow_add, Matrix.mul_apply]
        _ ≤ ∑ a, (Q ^ d) i a * (B * (t ^ k * v a)) :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
            (ih k hk a j) (pow_entries h0 d i a)
        _ = B * t ^ k * (∑ a, (Q ^ d) i a * v a) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by ring
        _ ≤ B * t ^ k * (t ^ d * v i) :=
          mul_le_mul_of_nonneg_left (hblock i).le (mul_pos hB (pow_pos ht k)).le
        _ = B * (t ^ n * v i) := by rw [hnk, pow_add]; ring
  obtain ⟨U, hU, hub⟩ := finite_upper v
  refine ⟨B * U, mul_pos hB hU, fun n i j => (hw n i j).trans ?_⟩
  calc
    _ ≤ B * (t ^ n * U) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hub i) (pow_pos ht n).le) hB.le
    _ = B * U * t ^ n := by ring

end MatrixGap

open MatrixGap

theorem erase_bound {A : Type} [Fintype A] [DecidableEq A] {N : A → A → Prop}
    {S : Finset A} (h0 : ∀ i j, 0 ≤ matN N S i j)
    (hp : ∃ d : ℕ, 0 < d ∧ ∀ i j, 0 < (matN N S ^ d) i j)
    {R : ℝ} (hR : 0 < R) {u : ↥S → ℝ} (hu : ∀ i, 0 < u i)
    (he : (matN N S).mulVec u = R • u) {x : A} (hx : x ∈ S) :
    ∃ t : ℝ, 0 < t ∧ t < R ∧ ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) i j,
      (matN N (S.erase x) ^ n) i j ≤ C * t ^ n := by
  let e : ↥(S.erase x) ↪ ↥S :=
    ⟨fun i => ⟨i.val, (Finset.mem_erase.1 i.property).2⟩,
      fun _ _ h => Subtype.ext (congrArg (fun i : ↥S => i.val) h)⟩
  let p : ↥S := ⟨x, hx⟩
  have hmiss (i) : e i ≠ p := fun h =>
    (Finset.mem_erase.1 i.property).1 (congrArg Subtype.val h)
  obtain ⟨d, hd, hpow⟩ := hp
  obtain ⟨t, ht, htR, hblock⟩ := choose_base hR (drop_strict h0 hu he e p hmiss hpow)
  refine ⟨t, ht, htR, ?_⟩
  exact block_bound (Q := (matN N S).submatrix e e) (v := u ∘ e)
    (fun i j => h0 _ _) ht (fun i => hu _) hd hblock

end ACG
