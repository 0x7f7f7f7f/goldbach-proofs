import Conjectures.Erdos.P1020.Avg2

-- SPDX-License-Identifier: Apache-2.0
/- Adapted from Rasmus Hjulskov, erdos-1020-lean, for v4.36.
   Files combined, proof steps updated, certificate storage revised.
   Attribution and notices in this proof's entry file. -/
-- Averages.Partition
section
open Finset EMC EMC.Spec Erdos1020.Slice
noncomputable section
namespace Erdos1020.Averages
open Checker Checker.Moment
open FixedLayer (Triple)
theorem triple_psd {α : Type} {n r : ℕ} {W : Row n → Row n → Row n → ℝ} (F : α → Row n → Row n → ℝ)
    (hW : ∀ X ∈ space r (Fin n), ∀ Z ∈ layer r (univ \ X), 0 ≤ W X Z ((univ \ X) \ Z)) :
    Psd fun a b => Triple r fun X Z Y => W X Z Y * (F a X Z * F b X Z) where
  symm a b := FixedLayer.triple_congr fun X _ Z _ => by rw [mul_comm (F a X Z)]
  pos k a :=
    Positive.avg _ (fun X i j => avg (layer r (univ \ X)) fun Z =>
      W X Z ((univ \ X) \ Z) * (F (a i) X Z * F (a j) X Z)) fun X hX =>
      positive_gram _ (fun Z => W X Z ((univ \ X) \ Z)) (fun i Z => F (a i) X Z) fun Z hZ => hW X hX Z hZ
theorem triple_add {n r : ℕ} (p q : Row n → Row n → Row n → ℝ) :
    Triple r (fun X Z Y => p X Z Y + q X Z Y) = Triple r p + Triple r q := by
  unfold Triple
  simp only [avg_add]
theorem triple_sub {n r : ℕ} (p q : Row n → Row n → Row n → ℝ) :
    Triple r (fun X Z Y => p X Z Y - q X Z Y) = Triple r p - Triple r q := by
  unfold Triple
  simp only [avg_sub]
namespace World
variable {w : World} {far three : Bool}
variable (w) in
def Small : Prop := w.m = 2
theorem Small.pair (h : w.Small) : Pair 3 w.r w.G w.H := by
  have p := w.pair.toPair
  rwa [show w.m = 2 from h] at p
theorem Small.pop (h : w.Small) : w.n = 3 * w.r - 1 := by
  have p := w.pop
  rwa [show w.m = 2 from h] at p
theorem left_eq (h : w.Small) (v : Word) {X Z : Row w.n} (hZ : Z ∈ layer w.r (univ \ X)) :
    w.left v X ((univ \ X) \ Z) = w.wd v Z := by
  have two : 2 * w.x = 1 := by rw [x, show w.m = 2 from h]; norm_num
  induction v with
  | nil => rfl
  | cons i v ih =>
    rw [left, List.map_cons, List.prod_cons, ← left, ih]
    refine congrArg (· * w.wd v Z) ?_
    have t : M w.c i Z = _ - M w.c i X - M w.c i ((univ \ X) \ Z) :=
      FixedLayer.triple_mark (fun a => w.c a ^ i) hZ
    refine Eq.trans ?_ t.symm
    rw [← mul_assoc, two, one_mul]; rfl
theorem apart_triple (h : w.Small) (b : Bool) (v z : Word) : w.apart b v [] z =
    Triple w.r fun X Z Y => sel b (w.P X) 1 * w.wd v X * (w.Q Y * w.wd z Z) := by
  rw [apart, mean, Triple]
  refine avg_congr fun X hX => ?_
  have size : w.r + (w.r - 1) = (univ \ X).card := by
    rw [w.off_card hX, h.pop]
    have := w.hr
    omega
  have k : K w.r univ (nested (w.r - 1) fun Y => w.Q Y * w.wd [] Y * w.left z X Y) X =
      avg (layer (w.r - 1) (univ \ X)) fun Y => w.Q Y * w.wd [] Y * w.left z X Y := K_nested (by omega) _
  have c : avg (layer w.r (univ \ X)) (fun Z => w.Q ((univ \ X) \ Z) * w.wd [] ((univ \ X) \ Z) *
      w.left z X ((univ \ X) \ Z)) = avg (layer (w.r - 1) (univ \ X)) fun Y => w.Q Y * w.wd [] Y * w.left z X Y :=
    complement size fun Y => w.Q Y * w.wd [] Y * w.left z X Y
  rw [k, ← c, ← avg_mul_left]
  refine avg_congr fun Z hZ => ?_
  rw [left_eq h z hZ]
  change _ * (_ * 1 * _) = _
  ring
theorem far_triple {k : Fn} (hk : k ≠ .H) (v u : Word) : w.far k [] u v =
    Triple w.r fun X Z _ => w.col (k, v) X * w.wd u Z := by
  rw [far_up _ _ _ _ hk, FixedLayer.triple_upper]
  refine avg_congr fun X _ => congrArg _ ?_
  exact avg_congr fun Z _ => one_mul _
variable (w) in
def scheme (i : ℕ) (X Z Y : Row w.n) : ℝ := match i with
  | 0 => (1 - w.P X) * (w.P Z * w.Q Y)
  | 1 => w.P X * (w.P Z * (1 - w.Q Y))
  | 2 => w.P X * (w.P Z * w.Q Y)
  | 3 => (1 - w.P X) * (1 - w.P Z)
  | _ => (1 - w.P X) * (1 - w.Q Y)
theorem scheme_nonneg (i : ℕ) (X Z Y : Row w.n) : 0 ≤ w.scheme i X Z Y := by
  have p (X : Row w.n) : 0 ≤ w.P X ∧ 0 ≤ 1 - w.P X := by
    have h := ind_range w.G X
    change 0 ≤ 1 - ind w.G X ∧ 0 ≤ 1 - (1 - ind w.G X)
    constructor <;> linarith only [h.1, h.2]
  have q : 0 ≤ w.Q Y ∧ 0 ≤ 1 - w.Q Y := by
    have h := w.pair.toPair.range Y
    change 0 ≤ 1 - w.H Y ∧ 0 ≤ 1 - (1 - w.H Y)
    constructor <;> linarith only [h.1, h.2]
  unfold scheme
  split
  · exact mul_nonneg (p X).2 (mul_nonneg (p Z).1 q.1)
  · exact mul_nonneg (p X).1 (mul_nonneg (p Z).1 q.2)
  · exact mul_nonneg (p X).1 (mul_nonneg (p Z).1 q.1)
  · exact mul_nonneg (p X).2 (p Z).2
  · exact mul_nonneg (p X).2 q.2
variable (w) in
def triple (φ : Row w.n → Row w.n → Row w.n → ℝ) (v u : Word) : ℝ :=
  Triple w.r fun X Z Y => φ X Z Y * (w.wd v X * w.wd u Z)
theorem one_triple (v u : Word) : w.far .one [] u v = w.triple (fun _ _ _ => 1) v u := by
  rw [far_triple (by simp)]
  exact FixedLayer.triple_congr fun X hX Z _ => by rw [w.col_one v hX, one_mul]
theorem first_triple (v u : Word) : w.far .P [] u v = w.triple (fun X _ _ => w.P X) v u := by
  rw [far_triple (by simp)]
  exact FixedLayer.triple_congr fun X hX Z _ => by rw [w.col_P v hX, mul_assoc]
theorem layer_space {X Z : Row w.n} (hZ : Z ∈ layer w.r (univ \ X)) : Z ∈ space w.r (Fin w.n) :=
  mem_powersetCard.2 ⟨subset_univ _, (mem_powersetCard.1 hZ).2⟩
theorem second_triple (v u : Word) : w.far .P [] v u = w.triple (fun _ Z _ => w.P Z) v u := by
  rw [far_triple (by simp), FixedLayer.triple_symm]
  exact FixedLayer.triple_congr fun X _ Z hZ => by rw [w.col_P u (layer_space hZ)]; ring
theorem last_triple (h : w.Small) (v u : Word) : w.apart false v [] u = w.triple (fun _ _ Y => w.Q Y) v u := by
  rw [apart_triple h]
  exact FixedLayer.triple_congr fun X _ Z _ => by simp only [sel]; ring
theorem uppers_triple (v u : Word) : ip w.r (K w.r univ (w.col (.P, v))) (w.col (.P, u)) =
    w.triple (fun X Z _ => w.P X * w.P Z) v u := by
  rw [FixedLayer.K_symm, show ip w.r _ _ = ip w.r _ _ from EMC.Spec.comm _ _ _, ← FixedLayer.triple_upper]
  exact FixedLayer.triple_congr fun X hX Z hZ => by
    rw [w.col_P v hX, w.col_P u (layer_space hZ)]; ring
theorem ends_triple (h : w.Small) (v u : Word) : w.apart true v [] u =
    w.triple (fun X _ Y => w.P X * w.Q Y) v u := by
  rw [apart_triple h]
  exact FixedLayer.triple_congr fun X _ Z _ => by simp only [sel]; ring
theorem tails_triple (h : w.Small) (v u : Word) : w.apart true u [] v =
    w.triple (fun _ Z Y => w.P Z * w.Q Y) v u := by
  rw [apart_triple h, FixedLayer.triple_symm]
  exact FixedLayer.triple_congr fun X _ Z _ => by simp only [sel]; ring
theorem all_triple (h : w.Small) (v u : Word) : w.V far three (.pt v u) =
    w.triple (fun X Z Y => w.P X * (w.P Z * w.Q Y)) v u := by
  rw [w.first_rule rfl rfl]
  simp only [rule, value_add, value_sub, value_key, V_Sg, V_Tr, V_ds]
  rw [one_triple v u, first_triple v u, second_triple v u, last_triple h v u, uppers_triple v u, ends_triple h v u,
    tails_triple h v u]
  simp only [triple, ← triple_sub, ← triple_add]
  refine FixedLayer.triple_congr fun X _ Z hZ => ?_
  have e := FixedLayer.fail_identity h.pair w.r1 hZ
  change w.P X * w.P Z * w.Q ((univ \ X) \ Z) = 1 - w.P X - w.P Z - w.Q ((univ \ X) \ Z) + w.P X * w.P Z +
    w.P X * w.Q ((univ \ X) \ Z) + w.P Z * w.Q ((univ \ X) \ Z) at e
  linear_combination -(w.wd v X * w.wd u Z) * e
theorem pattern_value (h : w.Small) (i : ℕ) (v u : Word) :
    (Moment.pattern i v u).value (w.V far three) = w.triple (w.scheme i) v u := by
  unfold Moment.pattern scheme
  dsimp only
  split <;> simp only [value_add, value_sub, value_key, V_Sg, V_Tr, V_ds, all_triple h v u,
    one_triple v u, first_triple v u, second_triple v u, last_triple h v u, uppers_triple v u, ends_triple h v u,
    tails_triple h v u, triple, ← triple_sub, ← triple_add] <;>
    exact FixedLayer.triple_congr fun X _ Z _ => by ring
theorem pattern_good (h : w.Small) (i : ℕ) (cols : List (Word × Word)) : Good (w.V far three)
    (gram cols fun a b => Moment.pattern i (merge a.1 b.1) (merge a.2 b.2)) := by
  refine gram_good (triple_psd (r := w.r) (W := w.scheme i) (fun (a : Word × Word) X Z => w.wd a.1 X * w.wd a.2 Z)
    fun X _ Z _ => scheme_nonneg i X Z _) fun a _ b _ => ?_
  rw [pattern_value h, triple]
  refine FixedLayer.triple_congr fun X _ Z _ => ?_
  rw [wd, wd, word_merge, word_merge]; ring
end World
end Erdos1020.Averages
end
end

-- Averages.Positive
section
open Finset EMC EMC.Spec Erdos1020.Slice
noncomputable section
namespace Erdos1020.Averages.World
open Checker Checker.Moment
variable {w : World} {far three : Bool}
theorem two_pos {a b d : ℝ} (h : ∀ s t : ℝ, 0 ≤ s ^ 2 * a + 2 * s * t * b + t ^ 2 * d) : PosSemi 2 [a, b, d] := by
  intro c
  refine (h (c 0) (c 1)).trans_eq ?_
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change _ = c 0 * c 0 * a + c 0 * c 1 * b + (c 1 * c 0 * b + c 1 * c 1 * d)
  ring
theorem V_zp : w.V far three .zp = mean w.r fun X => w.P X * w.S X ^ 2 := rfl
theorem fail_ed (g : Row w.n → ℝ) (v : Word) :
    w.edgeOf g .P v [] 0 = mean w.r fun X => w.P X * (g X * w.wd v X) := by
  rw [edge_P]
  exact mean_congr fun X _ => by rw [push_zero, mul_assoc]
theorem square_value (a b d : ℝ) :
    (mean w.r fun X => w.P X * (a + b * (M w.c 1 X - 1 / w.N) + d * w.S X) ^ 2) =
      a * a * mean w.r w.P +
      b * b * ((w.edge .P [1, 1] [] 0 - 1 / w.N * w.edge .P [1] [] 0) -
        1 / w.N * (w.edge .P [1] [] 0 - 1 / w.N * w.edge .P [] [] 0)) +
      d * d * (mean w.r fun X => w.P X * w.S X ^ 2) +
      2 * (a * b * (w.edge .P [1] [] 0 - 1 / w.N * w.edge .P [] [] 0) + a * d * w.edgeOf w.S .P [] [] 0 +
        b * d * (w.edgeOf w.S .P [1] [] 0 - 1 / w.N * w.edgeOf w.S .P [] [] 0)) := by
  simp only [edge_eq, fail_ed, ← mean_smul, ← mean_add, ← mean_sub]
  refine mean_congr fun X _ => ?_
  simp only [wd, word_cons, word_nil]; ring
theorem opposite_good (h : w.Small) : Good (w.V far three) opposite := by
  have sq := fun s t => FixedLayer.three_square h.pair w.r2 h.pop s t
  have hB : w.A = 1 / 2 := by
    change upWeight w.m w.r = _
    rw [show w.m = 2 from h, upWeight, Weights.two_eq w.r2]; norm_num
  have im := FixedLayer.imbalance_mean (r := w.r) (G := w.G) (H := w.H)
  have up : ∀ X ∈ space w.r (Fin w.n), w.col (.P, []) X = FixedLayer.upFail w.G X := fun X hX => by
    rw [w.col_P [] hX]; exact mul_one _
  have room : ∀ X ∈ space w.r (Fin w.n), (layer w.r (univ \ X)).Nonempty := fun X hX =>
    FixedLayer.layer_room half hX
  have kP : ∀ X ∈ space w.r (Fin w.n), K w.r univ (w.col (.P, [])) X = 1 - K w.r univ (ind w.G) X := fun X hX => by
    rw [K_congr up, K, show FixedLayer.upFail w.G = fun X => 1 - ind w.G X from rfl, avg_sub,
      avg_const (room X hX)]; rfl
  have kH : ∀ X ∈ space w.r (Fin w.n), K w.r univ (w.col (.H, [])) X =
      1 - K w.r univ (nested (w.r - 1) w.H) X := fun X hX => by
    rw [K_congr fun Z hZ => col_low hZ, K, avg_sub, avg_const (room X hX)]; rfl
  have mP : mean w.r (FixedLayer.upFail w.G) = mean w.r w.P := rfl
  have ph : w.pair₂ (.P, []) (.H, []) = mean w.r w.P -
      ip w.r (FixedLayer.upFail w.G) (K w.r univ (nested (w.r - 1) w.H)) := by
    rw [w.pair₂_symm, ← mP]
    refine Eq.trans (mean_congr fun X hX => ?_) (mean_sub _ fun X => FixedLayer.upFail w.G X *
      K w.r univ (nested (w.r - 1) w.H) X)
    rw [kH X hX, up X hX]; ring
  have pp : w.pair₂ (.P, []) (.P, []) = mean w.r w.P -
      ip w.r (FixedLayer.upFail w.G) (K w.r univ (ind w.G)) := by
    rw [← mP]
    refine Eq.trans (mean_congr fun X hX => ?_) (mean_sub _ fun X => FixedLayer.upFail w.G X *
      K w.r univ (ind w.G) X)
    rw [kP X hX, up X hX]; ring
  have kmean : mean w.r (K w.r univ (nested (w.r - 1) w.H)) = 1 - mean (w.r - 1) w.Q := by
    rw [w.K_mean, ← mean_low, ← w.mean_one w.rn.le 1, ← mean_sub]
    exact mean_congr fun X hX => by rw [col_low hX]; ring
  have both : ip w.r (ind w.G) (K w.r univ (nested (w.r - 1) w.H)) =
      1 - mean w.r w.P - mean (w.r - 1) w.Q + w.pair₂ (.P, []) (.H, []) := by
    have : ip w.r (ind w.G) (K w.r univ (nested (w.r - 1) w.H)) =
        mean w.r (K w.r univ (nested (w.r - 1) w.H)) -
          ip w.r (FixedLayer.upFail w.G) (K w.r univ (nested (w.r - 1) w.H)) := by
      refine Eq.trans (mean_congr fun X hX => ?_) (mean_sub _ fun X => FixedLayer.upFail w.G X *
        K w.r univ (nested (w.r - 1) w.H) X)
      unfold FixedLayer.upFail; ring
    rw [this, kmean, ph]; ring
  have gate : (mean w.r fun X => FixedLayer.upFail w.G X *
      (1 / 2 - rate w.n w.r * FixedLayer.gate 2 w.r w.G w.H X) ^ 2) =
      mean w.r fun X => w.P X * ((w.A + rate w.n w.r * w.tau) + -(rate w.n w.r * w.lam) * (M w.c 1 X - 1 / w.N) +
        -(rate w.n w.r * rate w.n w.r) * w.S X) ^ 2 := by
    refine mean_congr fun X hX => ?_
    have g : FixedLayer.gate 2 w.r w.G w.H X = w.gate X := by
      change _ = FixedLayer.gate w.m w.r w.G w.H X
      rw [show w.m = 2 from h]
    rw [g, w.gate_eq hX, ← hB]
    change w.P X * _ = _
    congr 2
    ring
  rw [gate, square_value, im, both, mP] at sq
  refine ⟨rfl, two_pos (fun s t => (sq s t).trans_eq ?_)⟩
  simp only [Moment.L, Moment.ed, Moment.ef, sc, value_add, value_sub, value_mul, value_neg, value_key, value_frac,
    value_ofNat, value_one, V_p, V_s, V_A, V_rho, V_tau, V_lam, V_mean, V_ds, V_ed, V_ef, V_zp]
  change _ = s ^ 2 * mean w.r w.P + 2 * s * t * (((1 : ℕ) : ℝ) / (2 : ℕ) * (w.pair₂ (.P, []) (.H, []) -
    w.pair₂ (.P, []) (.P, []))) + t ^ 2 * (_ - (1 - mean w.r w.P - mean (w.r - 1) w.Q + w.pair₂ (.P, []) (.H, [])))
  rw [show ins 1 [] = [1] from rfl, show ins 1 [1] = [1, 1] from rfl, pp]
  nth_rw 2 [ph]
  push_cast
  ring
theorem three_good (h : w.Small) : ∀ M ∈ threeRows, Good (w.V far three) M := by
  intro M hM
  rcases List.mem_cons.1 hM with rfl | hM
  · exact opposite_good h
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hM
    exact pattern_good h i _
variable {K : Case}
theorem all_matrices (fit : w.Fits (Case.eq K .far)) (σ : w.Sigma) (ls : Known w) (b : w.Bounds K three)
    (small : three = true → w.Small) : ∀ M ∈ matrices K three, Good (w.V (Case.eq K .far) three) M := by
  have weight : ∀ k ∈ [Fn.P, .D, .h], Weight k := by simp [Weight]
  have usual := usual_cols (three := three)
  have flat : ∀ a ∈ (cols three).tail.map (Sum.inl : Col → Col ⊕ Word) ++ [[1], [2], [3]].map .inr, Flat a := by
    intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · obtain ⟨c, -, rfl⟩ := List.mem_map.1 ha; trivial
    · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  have ypos : 0 ≤ (sc .ypos).value (w.V (Case.eq K .far) three) := ypos_nonneg ls
  have gpos : 0 ≤ (sc .gpos).value (w.V (Case.eq K .far) three) := gpos_nonneg fit ls
  have vol : 0 ≤ (sc .vol).value (w.V (Case.eq K .far) three) := vol_nonneg fit ls
  have var : 0 ≤ (sc .var - sc .v1).value (w.V (Case.eq K .far) three) := by
    rw [value_sub]; exact var_nonneg
  have one : 0 ≤ (1 : Expr).value (w.V (Case.eq K .far) three) := by rw [value_one]; exact zero_le_one
  have prod {a b : Expr} (ha : 0 ≤ a.value (w.V (Case.eq K .far) three))
      (hb : 0 ≤ b.value (w.V (Case.eq K .far) three)) : 0 ≤ (a * b).value (w.V (Case.eq K .far) three) := by
    rw [value_mul]; exact mul_nonneg ha hb
  intro M hM
  simp only [matrices, List.mem_append, or_assoc] at hM
  rcases hM with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 h
    exact gram_good (deletion_psd σ (weight k hk)) fun _ _ _ _ => rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact gram_good (pivot_psd fit ls true) fun _ _ _ _ => rfl
    · exact gram_good band_psd.1 fun a ha b hb => above_value (usual a ha) (usual b hb)
    · exact gram_good band_psd.2 fun a ha b hb => below_value (usual a ha) (usual b hb)
    · exact gram_good linear_psd fun a ha b hb => linear_value (flat a ha) (flat b hb)
  · cases three with
    | true => exact three_good (small rfl) M h
    | false => exact absurd h (List.not_mem_nil)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact one_good ypos
    · exact one_good gpos
    · exact one_good cov_nonneg
    · exact squares_good _ one
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 h
    exact scaled_good σ (weight k hk) _
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 h
    exact gram_good (support_psd ls (by simpa using hk)) fun _ _ _ _ => rfl
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact squares_good _ vol
    · exact squares_good _ ypos
    · exact squares_good _ gpos
    · exact squares_good _ var
  · exact localized_good fit σ ls b.lowW M h
  · exact localized_good fit σ ls b.highW M h
  · exact localized_good fit σ ls b.lowU M h
  · exact localized_good fit σ ls b.highU M h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact squares_good _ one
    · exact squares_good _ (prod b.lowW b.highW)
    · exact squares_good _ (prod b.lowU b.highU)
    · exact squares_good _ (fourth_cap b)
    · exact squares_good _ fourth_nonneg
    · exact powers_good _ _
    · exact capped_good b _ _
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 h
    exact squares_good _ (b.cuts z hz)
  · rw [List.mem_singleton.1 h]
    exact one_good var
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 h
    exact gram_good (swap_psd (by simpa using hk)) fun _ _ _ _ => rfl
theorem all_positive (fit : w.Fits (Case.eq K .far)) (σ : w.Sigma) (ls : Known w) (b : w.Bounds K three)
    (small : three = true → w.Small) : AllPosSemi ((matrices K three).map (·.size))
      ((entries K three).map (·.value (w.V (Case.eq K .far) three))) :=
  all_good _ (all_matrices fit σ ls b small)
end Erdos1020.Averages.World
end
end

-- Averages.Feasible
section
open Finset EMC EMC.Spec Erdos1020.Slice
noncomputable section
namespace Erdos1020.Averages
open Checker Checker.Moment
structure Model (K : Case) (three : Bool) (S : Sys) where
  table : Table Key
  radii : List (ℕ × ℕ)
  given : table.given = (List.range 8).map .inp
  entries : table.entries = Moment.entries K three
  ins : S.ins.length = 8
  sizes : S.sizes = (matrices K three).map (·.size)
  rules : Fast.check names (rule (Case.eq K .far) three) table S = true
  monomials : Radius.check (Case.eq K .far) radii table S = true
variable {K : Case} {three : Bool} {S : Sys} {w : World}
theorem Model.feasible (M : Model K three S) {s : Scalars}
    (input : ∀ i, w.input i = (inputs w.m w.r s).getD i 0) (fit : w.Fits (Case.eq K .far)) (σ : w.Sigma)
    (ls : World.Known w) (b : w.Bounds K three) (small : three = true → w.Small) : Feasible S w.m w.r s := by
  refine ⟨M.table.moments (w.V (Case.eq K .far) three), fun i hi => b.monomials fit M.monomials i hi, ?_⟩
  have h := M.table.fast_spec (V := w.V (Case.eq K .far) three) M.rules
    (by rw [M.given, M.ins]; rfl) fun k _ => World.follows w fit k
  have g : M.table.given.map (w.V (Case.eq K .far) three) = inputs w.m w.r s := by
    rw [M.given, List.map_map]
    have e : (w.V (Case.eq K .far) three ∘ Key.inp) = fun i => (inputs w.m w.r s).getD i 0 :=
      funext fun i => (World.V_inp w i).trans (input i)
    rw [e]
    rfl
  rw [g, M.entries] at h
  rw [h, M.sizes]
  exact World.all_positive fit σ ls b small
end Erdos1020.Averages
end
end

-- Averages.Passes
section
open Finset EMC EMC.Spec Erdos1020.Slice
noncomputable section
namespace Erdos1020.Averages
open Checker Checker.Moment FixedLayer
variable {m r : ℕ}
theorem lower_mass (hm : 1 ≤ m) (hr : 2 ≤ r) : lowerFail (m + 1) r = Checker.mass m r := target_mass hm hr
theorem far_scale (hm : 1 ≤ m) (hr : 2 ≤ r) : farScale m r = markScale true m r := by
  rw [farScale, markScale, lower_mass hm hr]
  exact congrArg (· / _) (add_zero _).symm
theorem near_scale (hm : 2 ≤ m) (hr : 3 ≤ r) : nearScale m r = markScale false m r := by
  have h : 0 < farScale m r := Score.far_pos hm hr
  have e : lowerFail (m + 1) r * FixedLayer.spread m r ≠ 0 := by
    intro z
    rw [farScale, z, zero_div] at h
    exact lt_irrefl _ h
  rw [nearScale, boost, farScale, markScale, ← lower_mass (by omega) (by omega)]
  change _ = (lowerFail (m + 1) r * FixedLayer.spread m r + 13 / 100 * (lowWeight m r - lowWeight (m + 1) r)) / _
  generalize lowerFail (m + 1) r * FixedLayer.spread m r = a at e
  rw [mul_div_assoc', add_mul, one_mul, div_mul_cancel₀ _ e]
theorem gap_le {sys : Case → Bool → Sys} {g : ℝ} (h : (plan sys).Gap m r g) : g ≤ gapOf m r := by
  obtain ⟨-, t, ht, h₁, h₂, h₃⟩ := h
  refine h₃.trans ?_
  unfold gapOf
  change t ∈ [(5, 5, 100), (0, 3, 60), (0, 4, 70), (0, 7, 80)] at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> dsimp only at h₁ h₂ ⊢ <;> split_ifs <;>
    first | omega | norm_num
section
variable {G : Family ((m + 1) * r - 1)} {H : Row ((m + 1) * r - 1) → ℝ}
  (o : Balanced (m + 1) r G H) (hm : 2 ≤ m) (hr : 3 ≤ r) (s : Scalars)
def bend (m r : ℕ) (G : Family ((m + 1) * r - 1)) (H : Row ((m + 1) * r - 1) → ℝ) : ℝ :=
  2 * moment m r G H (nearScale m r) 2 - moment m r G H (nearScale m r) 4
variable {o hm hr s} {far three : Bool} {h : ℝ} {pos : 0 < h}
theorem W_moment (j : ℕ) : (Moment.W j).value ((World.of o hm hr pos s).V far three) = moment m r G H h j :=
  one_div_mul_eq_div _ _
theorem u_above : u.value ((World.of o hm hr pos s).V far three) = FixedLayer.above m r G H := by
  change excess r G H - 1 / (r : ℝ) * Checker.mass m r = _
  rw [FixedLayer.above, eMin, ← target_mass (by omega) (by omega)]
theorem low_value (pos : 0 < markScale far m r) (three : Bool) (t : three = (m == 2)) :
    (sc .low).value ((World.of o hm hr pos s).V far three) =
      (m : ℝ) / ((m + 1) * r - 1 : ℕ) + (if 3 ≤ m then 3 / 100 else 0) := by
  have h := World.follows (three := three) _ (World.fits o hm hr pos s) (.sc .low)
  change (World.of o hm hr pos s).V far three (.sc .low) = _
  rw [h]
  change (sc .theta + sel three 0 (Rule.frac 3 100)).value _ = _
  rw [value_add, value_sel, value_zero, value_frac, t]
  congr 1
  rcases Nat.lt_or_ge 2 m with (a : 3 ≤ m) | a
  · rw [ite_eq_left a, beq_false_of_ne (by omega)]; norm_num [sel]
  · rw [ite_eq_right (by omega), show m = 2 by omega]; rfl
theorem second_bounds (pos : 0 < markScale far m r) (t : three = (m == 2))
    (b : SecondMoment m r G H (markScale far m r)) :
    0 ≤ (Moment.W 2 - sc .low).value ((World.of o hm hr pos s).V far three) ∧
      0 ≤ (upperW - Moment.W 2).value ((World.of o hm hr pos s).V far three) := by
  constructor
  · rw [value_sub, W_moment, low_value pos three t]
    exact sub_nonneg.2 b.1
  · rw [value_sub, W_moment]
    refine sub_nonneg.2 (b.2.trans (le_of_eq ?_))
    simp only [upperW, value_sub, value_mul, value_frac, Nat.cast_ofNat, Nat.cast_one]
    change _ = 7 / 4 - 2 / 5 * (1 / (m : ℝ)) - 1 / (r : ℝ) * (1 / 2)
    ring
theorem near_bounds (b : ScoreBounds m r G H) (hu : FixedLayer.above m r G H ≤ 13 / 100)
    (pos : 0 < markScale false m r) {K : Case} (hK : Case.eq K .far = false)
    (hc : ∀ z ∈ cuts K, 0 ≤ z.value ((World.of o hm hr pos s).V false (m == 2))) :
    (World.of o hm hr pos s).Bounds K (m == 2) := by
  have e := near_scale hm hr
  have w := second_bounds (o := o) (hm := hm) (hr := hr) (s := s) pos rfl (e ▸ b.nearMoment hu)
  have r' := b.nearRange hu
  rw [e] at r'
  have low : 0 ≤ FixedLayer.above m r G H := sub_nonneg.2 (o.edge (by omega) (by omega) rfl)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hK]
  · intro i
    refine ⟨le_trans (le_of_eq ?_) (r' i).1, (r' i).2⟩
    by_cases h : m = 2
    · subst h; norm_num [World.least, sel]
    · rw [ite_eq_right h, beq_false_of_ne h]; rfl
  · exact w.1
  · exact w.2
  · rw [value_sub, u_above, lowU, value_sel, value_zero]
    simpa [sel] using low
  · rw [value_sub, u_above, highU, value_sel, value_frac, value_frac]
    simpa [sel] using hu
  · exact hc
theorem far_bounds (b : ScoreBounds m r G H) (hu : 13 / 100 ≤ FixedLayer.above m r G H)
    (pos : 0 < markScale true m r) : (World.of o hm hr pos s).Bounds .far (m == 2) := by
  have e := far_scale (m := m) (r := r) (by omega) (by omega)
  have w := second_bounds (o := o) (hm := hm) (hr := hr) (s := s) pos rfl (e ▸ b.farMoment hu)
  have r' := b.farRange hu
  rw [e] at r'
  have cap : FixedLayer.above m r G H ≤ 59 / 100 := by
    refine le_trans (sub_le_self _ ?_) b.small.le
    have z : 0 < Checker.mass m r := lower_mass (m := m) (r := r) (by omega) (by omega) ▸ Score.lower_pos (by omega) (by omega)
    rw [eMin, target_mass (by omega) (by omega)]
    exact mul_nonneg (by positivity) z.le
  refine ⟨?_, w.1, w.2, ?_, ?_, ?_⟩
  · intro i
    refine ⟨le_trans (le_of_eq ?_) (r' i).1, (r' i).2⟩
    change -131 / 100 = -(131 / 100 : ℝ)
    norm_num
  · change 0 ≤ (u - lowU true).value ((World.of o hm hr pos s).V true (m == 2))
    rw [value_sub, u_above, lowU, value_sel, value_frac]
    simpa [sel] using hu
  · change 0 ≤ (highU true - u).value ((World.of o hm hr pos s).V true (m == 2))
    rw [value_sub, u_above, highU, value_sel, value_frac, value_frac]
    simpa [sel] using cap
  · intro z hz
    exact absurd hz List.not_mem_nil
theorem sigma_of (pos : 0 < h) (hs : s.Scale r) : (World.of o hm hr pos s).Sigma := ⟨hs.nonneg, hs.le⟩
theorem small_of_two (pos : 0 < h) (t : (m == 2) = true) : (World.of o hm hr pos s).Small := beq_iff_eq.1 t
theorem passes {sys : Case → Bool → Sys} (M : ∀ K t, Model K t (sys K t)) (o : Balanced (m + 1) r G H)
    (hm : 2 ≤ m) (hr : 3 ≤ r) (ls : LSStatement m r) (b : ScoreBounds m r G H) :
    (plan sys).Passes m r (FixedLayer.above m r G H) (bend m r G H) := by
  have split : quot (plan sys).split = 13 / 100 := by
    change ((13 : ℕ) : ℝ) / (100 : ℕ) = _
    norm_num
  have near := near_scale hm hr
  have pn : 0 < markScale false m r := near ▸ Score.near_pos hm hr
  have pf : 0 < markScale true m r := far_scale (m := m) (r := r) (by omega) (by omega) ▸ Score.far_pos hm hr
  have value {s : Scalars} (j : ℕ) : (Moment.W j).value ((World.of o hm hr pn s).V false (m == 2)) =
      moment m r G H (nearScale m r) j := by rw [W_moment, near]
  have gap {s : Scalars} : (inp 5).value ((World.of o hm hr pn s).V false (m == 2)) = s.g := rfl
  constructor
  · intro s hs hu hg hC hV
    rw [split] at hu
    have hC : s.C = 0 := hC
    rw [hC, div_zero, add_zero] at hV
    have t := b.threshold hu
    change _ ≤ (1 - gapOf m r) * max 1 (bend m r G H) at t
    rw [max_eq_left hV, mul_one] at t
    refine (M .low (m == 2)).feasible (w := World.of o hm hr pn s) (fun _ => rfl) (World.fits o hm hr pn s)
      (sigma_of pn hs) ls (near_bounds b hu pn rfl fun z hz => ?_) (small_of_two pn)
    simp only [cuts, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> simp only [value_sub, value_mul, value_one, value_ofNat, value, gap]
    · linarith only [t, gap_le hg]
    · exact sub_nonneg.2 hV
  · intro s hs hu hg hC hV
    rw [split] at hu
    have hC : s.C = 0 := hC
    rw [hC, div_zero, add_zero] at hV
    have t := b.threshold hu
    change _ ≤ (1 - gapOf m r) * max 1 (bend m r G H) at t
    rw [max_eq_right hV] at t
    refine (M .high (m == 2)).feasible (w := World.of o hm hr pn s) (fun _ => rfl) (World.fits o hm hr pn s)
      (sigma_of pn hs) ls (near_bounds b hu pn rfl fun z hz => ?_) (small_of_two pn)
    simp only [cuts, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> simp only [value_sub, value_mul, value_one, value_ofNat, value, gap]
    · refine sub_nonneg.2 (t.trans (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hV)))
      linarith only [gap_le hg]
    · exact sub_nonneg.2 hV
  · intro s hs hu
    rw [split] at hu
    exact (M .far (m == 2)).feasible (w := World.of o hm hr pf s) (fun _ => rfl) (World.fits o hm hr pf s)
      (sigma_of pf hs) ls (far_bounds b hu pf) (small_of_two pf)
end
def Excluded (sys : Case → Bool → Sys) : Prop :=
  ∀ t ∈ (plan sys).tiles, ∀ m r, t.R.Mem m r → ¬ Feasible ((plan sys).system t) m r (t.R.scalars r)
theorem step {sys : Case → Bool → Sys} (M : ∀ K t, Model K t (sys K t)) (E : Excluded sys) :
    FixedLayer.Step := fun m r hm hr ls lu lo G H s =>
  (plan sys).not_passes (plan_complete sys) E hm hr _ _
    (passes M s.toBalanced hm hr ls (score_bounds m r hm hr ls lu lo G H s))
theorem statement_of {sys : Case → Bool → Sys} (M : ∀ K t, Model K t (sys K t)) (E : Excluded sys) :
    FixedLayer.Statement := (step M E).statement
end Erdos1020.Averages
end
end

