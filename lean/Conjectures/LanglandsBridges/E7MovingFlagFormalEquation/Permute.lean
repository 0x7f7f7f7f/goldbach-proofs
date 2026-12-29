import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.Chart

noncomputable section
open scoped Classical
namespace EMF
namespace Permute

private abbrev Rt (a : L) := D a a = 1

private theorem D_add_left (a b c : L) : D (a + b) c = D a c + D b c := by
  simp only [D, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  abel

private theorem D_add_right (a b c : L) : D a (b + c) = D a b + D a c := by
  simp only [D, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  abel

private theorem D_smul_left (z : ℤ) (a b : L) : D (z • a) b = z * D a b := by
  simp only [D, Pi.smul_apply, zsmul_eq_mul, Int.cast_id, mul_sub, Finset.mul_sum, mul_assoc]

private theorem D_smul_right (z : ℤ) (a b : L) : D a (z • b) = z * D a b := by
  simp only [D, Pi.smul_apply, zsmul_eq_mul, Int.cast_id, mul_sub, Finset.mul_sum, mul_left_comm _ z]

private theorem D_neg_left (a b : L) : D (-a) b = -D a b := by
  simpa using D_smul_left (-1) a b

private theorem D_neg_right (a b : L) : D a (-b) = -D a b := by
  simpa using D_smul_right (-1) a b

private theorem D_sub_right (a b c : L) : D a (b - c) = D a b - D a c := by
  rw [sub_eq_add_neg, D_add_right, D_neg_right, sub_eq_add_neg]

private theorem D_zero_left (a : L) : D 0 a = 0 := by simp [D]

private theorem D_zero_right (a : L) : D a 0 = 0 := by simp [D]

private theorem ip_comm (a b : L) : ip a b = ip b a := by
  exact add_comm _ _

private theorem ip_add_left (a b c : L) : ip (a + b) c = ip a c + ip b c := by
  simp only [ip, D_add_left, D_add_right]
  abel

private theorem ip_add_right (a b c : L) : ip a (b + c) = ip a b + ip a c := by
  rw [ip_comm, ip_add_left, ip_comm b, ip_comm c]

private theorem ip_smul_left (z : ℤ) (a b : L) : ip (z • a) b = z * ip a b := by
  rw [ip, D_smul_left, D_smul_right, ip, mul_add]

private theorem ip_smul_right (z : ℤ) (a b : L) : ip a (z • b) = z * ip a b := by
  rw [ip_comm, ip_smul_left, ip_comm b]

private theorem ip_neg_left (a b : L) : ip (-a) b = -ip a b := by
  simpa using ip_smul_left (-1) a b

private theorem ip_neg_right (a b : L) : ip a (-b) = -ip a b := by
  simpa using ip_smul_right (-1) a b

private theorem ip_sub_left (a b c : L) : ip (a - b) c = ip a c - ip b c := by
  rw [sub_eq_add_neg, ip_add_left, ip_neg_left, sub_eq_add_neg]

private theorem ip_zero_left (a : L) : ip 0 a = 0 := by
  rw [ip, D_zero_left, D_zero_right, zero_add]

private theorem ip_zero_right (a : L) : ip a 0 = 0 := by rw [ip_comm, ip_zero_left]

-- Completing squares along the three arms leaves a positive multiple of the central square.
private theorem norm_squares (a : L) : 24 * D a a =
    (a 0) ^ 2 + 6 * (2 * a 1 - a 0) ^ 2 +
    2 * (3 * a 2 - 2 * a 0) ^ 2 + 6 * (2 * a 3 - a 2) ^ 2 +
    (4 * a 4 - 3 * a 0) ^ 2 +
    2 * (3 * a 5 - 2 * a 4) ^ 2 + 6 * (2 * a 6 - a 5) ^ 2 := by
  simp [D, Fin.sum_univ_succ]
  ring

private theorem norm_pos (a : L) (ha : a ≠ 0) : 0 < D a a := by
  by_contra hn
  have hz :
      (a 0) ^ 2 = 0 ∧ (2 * a 1 - a 0) ^ 2 = 0 ∧
      (3 * a 2 - 2 * a 0) ^ 2 = 0 ∧ (2 * a 3 - a 2) ^ 2 = 0 ∧
      (4 * a 4 - 3 * a 0) ^ 2 = 0 ∧ (3 * a 5 - 2 * a 4) ^ 2 = 0 ∧
      (2 * a 6 - a 5) ^ 2 = 0 := by
    have h := norm_squares a
    have h₀ := sq_nonneg (a 0)
    have h₁ := sq_nonneg (2 * a 1 - a 0)
    have h₂ := sq_nonneg (3 * a 2 - 2 * a 0)
    have h₃ := sq_nonneg (2 * a 3 - a 2)
    have h₄ := sq_nonneg (4 * a 4 - 3 * a 0)
    have h₅ := sq_nonneg (3 * a 5 - 2 * a 4)
    have h₆ := sq_nonneg (2 * a 6 - a 5)
    omega
  simp only [sq_eq_zero_iff] at hz
  have hall : a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 0 ∧
      a 4 = 0 ∧ a 5 = 0 ∧ a 6 = 0 := by omega
  apply ha
  rcases hall with ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆⟩
  funext i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄
  · exact h₅
  · exact h₆

private theorem rt_neg {a : L} (h : Rt a) : Rt (-a) := by
  rw [Rt, D_neg_left, D_neg_right, neg_neg]
  exact h

private theorem ip_self {a : L} (h : Rt a) : ip a a = 2 := by
  unfold Rt at h
  norm_num [ip, h]

private theorem D_root_add {a b : L} (ha : Rt a) (hb : Rt b) :
    D (a + b) (a + b) = 2 + ip a b := by
  unfold Rt at ha hb
  rw [D_add_left, D_add_right, D_add_right, ha, hb, ip]
  omega

private theorem D_root_sub {a b : L} (ha : Rt a) (hb : Rt b) :
    D (a - b) (a - b) = 2 - ip a b := by
  rw [sub_eq_add_neg, D_root_add ha (rt_neg hb), ip_neg_right, sub_eq_add_neg]

private theorem rt_add_iff {a b : L} (ha : Rt a) (hb : Rt b) : Rt (a + b) ↔ ip a b = -1 := by
  rw [Rt, D_root_add ha hb]
  omega

private theorem rt_sub_iff {a b : L} (ha : Rt a) (hb : Rt b) : Rt (a - b) ↔ ip a b = 1 := by
  rw [Rt, D_root_sub ha hb]
  omega

private theorem distinct_ip {a b : L} (ha : Rt a) (hb : Rt b) (hne : a ≠ b) :
    ip a b ≤ 1 := by
  have h := norm_pos (a - b) (sub_ne_zero.mpr hne)
  rw [D_root_sub ha hb] at h
  omega

private theorem no_opp {a b : L} (ha : Rt a) (hip : 0 ≤ ip a b) : -b ≠ a := by
  intro he
  have h := ip_neg_right a b
  rw [he, ip_self ha] at h
  omega

private theorem no_sum {a b c : L} (ha : Rt a) (hb : Rt b)
    (hip : 0 ≤ ip a b) (hc : Rt c) : c - a ≠ b := by
  intro h
  rw [sub_eq_iff_eq_add.mp h, add_comm, rt_add_iff ha hb] at hc
  omega

private theorem chart_roots (i : J) :
    Rt (tangent i - e 6) ∧ Rt (-tangent i) := by
  revert i
  decide +kernel

private theorem chart_ip (i j : J) :
    0 ≤ ip (tangent i - e 6) (tangent j - e 6) ∧ 0 ≤ ip (-tangent i) (-tangent j) := by
  revert i j
  decide +kernel

variable {A : Type} [CommRing A] {a b c : L}

private theorem sign_path (A : Type) [CommRing A] (hip : ip a b = 0) (c : L) :
    sign A a (c-a) * sign A b (c-a-b) = sign A b (c-b) * sign A a (c-a-b) := by
  unfold ip at hip
  simp only [sign, D_sub_right]
  split_ifs <;> first | omega | ring

private theorem sign_end (A : Type) [CommRing A] (hb : Rt b) (hip : ip a b = 1) :
    sign A b (a-b) * sign A a (-b) = 1 := by
  unfold Rt at hb
  unfold ip at hip
  simp only [sign, D_sub_right, D_neg_right, hb]
  split_ifs <;> first | omega | ring

private def weight (a : L) (v : V A) : A :=
  ∑ i, (ip a (e i) : A) * v.1 i

private theorem ad_coord (a : L) (v : V A) (c : L) :
    (ad a v).2 c = (if c = a then -weight a v else 0) +
      if Rt c ∧ Rt (c-a) then sign A a (c-a) * v.2 (c-a) else 0 := rfl

private theorem ad_weight (a b : L) (v : V A) :
    -weight a (ad b v) = (ip a b : A) * v.2 (-b) := by
  let f : L →+ ℤ := ⟨⟨ip a, ip_zero_right a⟩, ip_add_right a⟩
  have hb : ∑ i, b i • e i = b := by
    funext j
    simp [Finset.sum_apply, e]
  have hip := congrArg f hb
  rw [map_sum] at hip
  change ∑ i, ip a (b i • e i) = ip a b at hip
  simp_rw [ip_smul_right] at hip
  rw [← hip]
  simp [weight, ad, Int.cast_sum, Finset.sum_mul, ← Finset.sum_neg_distrib,
    mul_assoc, mul_left_comm]

private theorem ad_add (a : L) (u v : V A) : ad a (u + v) = ad a u + ad a v := by
  apply Prod.ext
  · funext i
    simp [ad, mul_add]
  · funext c
    simp only [Prod.snd_add, Pi.add_apply, ad_coord, weight, Prod.fst_add, mul_add,
      Finset.sum_add_distrib]
    split_ifs <;> ring

private theorem ad_smul (a : L) (s : A) (v : V A) : ad a (s • v) = s • ad a v := by
  apply Prod.ext
  · funext i
    simp [ad, mul_left_comm]
  · funext c
    simp only [Prod.smul_snd, Pi.smul_apply, ad_coord, weight, Prod.smul_fst, smul_eq_mul,
      mul_left_comm _ s, ← Finset.mul_sum]
    split_ifs <;> ring

private theorem ad_opp (ha : Rt a) (hb : Rt b) (hip : 0 ≤ ip a b) (v : V A) :
    (ad a v).2 (-b) = 0 := by
  have hn : ¬ Rt (-b - a) := by
    rw [rt_sub_iff (rt_neg hb) ha, ip_neg_left, ip_comm]
    omega
  rw [ad_coord, ite_eq_right (no_opp ha hip)]
  simp [hn]

private theorem ad_E (A : Type) [CommRing A] (ha : Rt a) (hb : Rt b) (hip : 0 ≤ ip a b) :
    ad a (E A b) = 0 := by
  apply Prod.ext
  · funext i
    have hn : -a ≠ b := no_opp hb (by rw [ip_comm]; exact hip)
    simp [ad, E, hn]
  · funext c
    have hz : weight a (E A b) = 0 := by simp [weight, E]
    rw [ad_coord, hz, neg_zero, ite_self, zero_add]
    split
    · next h => simp [E, no_sum ha hb hip h.1]
    · rfl

-- A two-step path has a separate Cartan contribution at the endpoint.
private theorem ad_two (ha : Rt a) (hb : Rt b) (hip : 0 ≤ ip a b) (v : V A) (c : L) :
    (ad a (ad b v)).2 c =
      (if c = a then (ip a b : A) * v.2 (-b) else 0) +
      if Rt c ∧ Rt (c-a) ∧ Rt (c-a-b) then
        sign A a (c-a) * sign A b (c-a-b) * v.2 (c-a-b)
      else 0 := by
  rw [ad_coord, ad_weight]
  by_cases h : Rt c ∧ Rt (c-a)
  · rw [ite_eq_left h, ad_coord, ite_eq_right (no_sum ha hb hip h.1)]
    by_cases hk : Rt (c-a-b)
    · rw [ite_eq_left (And.intro h.2 hk), ite_eq_left (And.intro h.1 (And.intro h.2 hk)),
        zero_add, mul_assoc]
    · have hn : ¬ (Rt (c-a) ∧ Rt (c-a-b)) := fun h => hk h.2
      have hm : ¬ (Rt c ∧ Rt (c-a) ∧ Rt (c-a-b)) := fun h => hn h.2
      rw [ite_eq_right hn, ite_eq_right hm, zero_add, mul_zero]
  · have hn : ¬ (Rt c ∧ Rt (c-a) ∧ Rt (c-a-b)) := fun k => h ⟨k.1,k.2.1⟩
    rw [ite_eq_right h, ite_eq_right hn]

private theorem path_swap (hb : Rt b) (hip : 0 ≤ ip a b) (hne : c ≠ b)
    (h : Rt c ∧ Rt (c-a) ∧ Rt (c-a-b)) :
    ip a b = 0 ∧ (Rt c ∧ Rt (c-b) ∧ Rt (c-b-a)) := by
  have he := (rt_sub_iff h.2.1 hb).mp h.2.2
  rw [ip_sub_left] at he
  have hle := distinct_ip h.1 hb hne
  refine ⟨by omega, h.1, (rt_sub_iff h.1 hb).mpr (by omega), ?_⟩
  rw [sub_right_comm]
  exact h.2.2

private theorem ad_two_at (ha : Rt a) (hb : Rt b) (hip : 0 ≤ ip a b) (hne : a ≠ b)
    (v : V A) : (ad a (ad b v)).2 a = (ad b (ad a v)).2 a := by
  have hba : 0 ≤ ip b a := by rw [ip_comm]; exact hip
  have hn : ¬ Rt 0 := by simp [Rt, D_zero_left]
  rw [ad_two ha hb hip, ad_two hb ha hba, sub_right_comm a b a]
  have hm : ¬ (Rt a ∧ Rt 0 ∧ Rt (-b)) := fun h => hn h.2.1
  rw [sub_self, zero_sub, ite_eq_right hm, ite_eq_left rfl,
    ite_eq_right hne, add_zero, zero_add]
  by_cases he : ip a b = 1
  · have hp : Rt a ∧ Rt (a-b) ∧ Rt (-b) := ⟨ha, (rt_sub_iff ha hb).mpr he, rt_neg hb⟩
    rw [ite_eq_left hp, sign_end A hb he, he, Int.cast_one]
  · have hle := distinct_ip ha hb hne
    have hp : ¬ (Rt a ∧ Rt (a-b) ∧ Rt (-b)) := fun h => he ((rt_sub_iff ha hb).mp h.2.1)
    rw [ite_eq_right hp, show ip a b = 0 by omega, Int.cast_zero, zero_mul]

private theorem ad_comm (ha : Rt a) (hb : Rt b) (hip : 0 ≤ ip a b) (v : V A) :
    ad a (ad b v) = ad b (ad a v) := by
  by_cases h : a = b
  · rw [h]
  have hba : 0 ≤ ip b a := by rw [ip_comm]; exact hip
  apply Prod.ext
  · funext i
    change -(a i : A) * (ad b v).2 (-a) = -(b i : A) * (ad a v).2 (-b)
    rw [ad_opp ha hb hip, ad_opp hb ha hba, mul_zero, mul_zero]
  · funext c
    by_cases hc : c = a
    · rw [hc]
      exact ad_two_at ha hb hip h v
    by_cases hc' : c = b
    · rw [hc']
      exact (ad_two_at hb ha hba (Ne.symm h) v).symm
    rw [ad_two ha hb hip, ad_two hb ha hba, ite_eq_right hc, ite_eq_right hc']
    by_cases hp : Rt c ∧ Rt (c-a) ∧ Rt (c-a-b)
    · obtain ⟨he,hq⟩ := path_swap hb hip hc' hp
      rw [ite_eq_left hp, ite_eq_left hq, sub_right_comm c b a, sign_path A he]
    · have hq : ¬ (Rt c ∧ Rt (c-b) ∧ Rt (c-b-a)) :=
        fun ht => hp (path_swap ha hba hc ht).2
      rw [ite_eq_right hp, ite_eq_right hq]

private theorem step_comm (ha : Rt a) (hb : Rt b) (hip : 0 ≤ ip a b)
    (t u : A) (v : V A) : step (step v (a,t)) (b,u) = step (step v (b,u)) (a,t) := by
  have hba : 0 ≤ ip b a := by rw [ip_comm]; exact hip
  have hz : (E A a).2 (-b) = 0 := by simp [E, no_opp ha hip]
  have hz' : (E A b).2 (-a) = 0 := by simp [E, no_opp hb hba]
  simp only [step, ad_add, ad_smul, ad_E A ha hb hip, ad_E A hb ha hba,
    Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, ad_opp ha hb hip, ad_opp hb ha hba,
    hz, hz', smul_zero, add_zero, ad_comm ha hb hip]
  module

private theorem block_perm (p : Equiv.Perm J) (r : J → L) (t : J → A) (v : V A)
    (hr : ∀ i, Rt (r i)) (hip : ∀ i j, 0 ≤ ip (r i) (r j)) :
    ((List.finRange 16).map fun i => (r (p i), t (p i))).foldl step v =
      ((List.finRange 16).map fun i => (r i, t i)).foldl step v := by
  have h := p.map_finRange_perm.foldl_eq' (f := fun u i => step u (r i, t i))
    (fun i _ j _ u => step_comm (hr i) (hr j) (hip i j) (t i) (t j) u) v
  simpa only [List.foldl_map] using h

end Permute

open Permute

theorem word_perm {A : Type} [CommRing A] (p : Equiv.Perm J) (x y : T → A) :
    (((List.finRange 16).map (fun i => (tangent (p i) - e 6, x (p i).castSucc))) ++
      (List.finRange 16).map (fun i => (-tangent (p i), y (p i).castSucc)) ++
      [(-(e 6),y 16)]).foldl step (E A (e 6)) = (chartWord x y).foldl step (E A (e 6)) := by
  simp only [chartWord, List.foldl_append]
  rw [block_perm p (fun i => tangent i - e 6) (fun i => x i.castSucc) _
    (fun i => (chart_roots i).1) (fun i j => (chart_ip i j).1)]
  rw [block_perm p (fun i => -tangent i) (fun i => y i.castSucc) _
    (fun i => (chart_roots i).2) (fun i j => (chart_ip i j).2)]

end EMF
