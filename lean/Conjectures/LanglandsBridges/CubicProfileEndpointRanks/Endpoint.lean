import Conjectures.LanglandsBridges.CubicProfileEndpointRanks.Coordinates
import Conjectures.LanglandsBridges.CubicProfileEndpointRanks.Profile

section
/- An elementary raising and lowering argument on a graded vector space.
   The grading is bounded below. No finite-dimensionality of the ambient
   space or invariance of a chosen subspace under lowering is required. -/
noncomputable section
namespace EPR

variable {K T : Type} [Field K] [AddCommGroup T] [Module K T] {d : ℕ}

theorem rank_chain_formula (E L : T →ₗ[K] T) (P : ℕ → T → Prop)
    (up : ∀ {n X}, P n X → P (n+1) (E X))
    (bracket : ∀ {n X}, P n X →
      L (E X) = E (L X) + ((d : K) - 2 * (n : K)) • X)
    {n : ℕ} {X : T} (hp : P n X) (m : ℕ) :
    L ((E^(m+1)) X) =
      (E^(m+1)) (L X) + (((m : K)+1) * ((d : K) - 2 * (n : K) - m)) • ((E^m) X) := by
  induction m generalizing n X with
  | zero => simpa using bracket hp
  | succ m ih =>
    rw [pow_succ (E : Module.End K T) (m+1), mul_apply_eq_comp,
      mul_apply_eq_comp, ih (up hp), bracket hp, map_add, map_smul,
      ← mul_apply_eq_comp, ← pow_succ, ← mul_apply_eq_comp (E^m) E X, ← pow_succ E m, add_assoc, ← add_smul]
    congr 2
    push_cast
    ring

theorem rank_chain_zero [CharZero K] (E L : T →ₗ[K] T) (P : ℕ → T → Prop)
    (up : ∀ {n X}, P n X → P (n+1) (E X))
    (down_zero : ∀ {X}, P 0 X → L X = 0)
    (down : ∀ {n X}, P (n+1) X → P n (L X))
    (bracket : ∀ {n X}, P n X →
      L (E X) = E (L X) + ((d : K) - 2 * (n : K)) • X)
    {n m : ℕ} {X : T} (hp : P n X) (hm : 2*n + m ≤ d) (hz : (E^m) X = 0) :
    X = 0 := by
  induction n using Nat.strong_induction_on generalizing m X with
  | ind n ih =>
    induction m with
    | zero => simpa using hz
    | succ m im =>
      have hb := rank_chain_formula E L P up bracket hp m
      rw [hz, map_zero] at hb
      have hx : (E^(m+2)) (L X) = 0 := by
        have he := congrArg E hb
        rw [map_zero, map_add, map_smul, ← mul_apply_eq_comp E (E^(m+1)) (L X), ← mul_apply_eq_comp E (E^m) X,
          ← pow_succ', ← pow_succ', hz, smul_zero, add_zero] at he
        exact he.symm
      have hl : L X = 0 := by
        cases n with
        | zero => exact down_zero hp
        | succ j => exact ih j (Nat.lt_succ_self j) (down hp) (by omega) hx
      rw [hl, map_zero, zero_add] at hb
      have hc : ((m : K)+1) * ((d : K) - 2 * (n : K) - m) ≠ 0 := by
        apply mul_ne_zero
        · exact_mod_cast (Nat.succ_ne_zero m)
        · rw [sub_sub]
          apply sub_ne_zero.mpr
          exact_mod_cast (show d ≠ 2*n + m by omega)
      exact im (by omega) ((smul_eq_zero.mp hb.symm).resolve_left hc)

end EPR
end
end

section
/- The sum of the single-position actions on functions of colourings.
   An edge list is an extra, unchanged argument throughout. -/
noncomputable section
namespace EPR
open Function
variable {K : Type} [Field K] {r : ℕ}

def rankPure (n : ℕ) (X : Y K r) : Prop :=
  ∀ c : I r → W, (∑ i, g (c i)) ≠ n → X c = 0

def rankAct (A : M K) (i : I r) : Y K r →ₗ[K] Y K r where
  toFun X c H := ∑ z : W, A (c i) z * X (update c i z) H
  map_add' X Z := by
    funext c H
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a X := by
    funext c H
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => mul_left_comm _ _ _

def rankTotal (A : M K) : Y K r →ₗ[K] Y K r where
  toFun X := ∑ i : I r, rankAct A i X
  map_add' X Z := by simp only [map_add, Finset.sum_add_distrib]
  map_smul' a X := by simp only [map_smul, RingHom.id_apply, Finset.smul_sum]

theorem rankAct_apply (A : M K) (i : I r) (X : Y K r) (c : I r → W) (H : List (G r)) :
    rankAct A i X c H = ∑ z : W, A (c i) z * X (update c i z) H := rfl

theorem rankTotal_apply (A : M K) (X : Y K r) (c : I r → W) (H : List (G r)) :
    rankTotal A X c H = ∑ i : I r, ∑ z : W, A (c i) z * X (update c i z) H := by
  change (∑ i : I r, rankAct A i X) c H = _
  simp only [Finset.sum_apply, rankAct_apply]

theorem rankTotal_raise (x : V K) (X : Y K r) : rankTotal (R x) X = raise x X := by
  funext c H
  exact rankTotal_apply _ _ _ _

theorem rank_update_weight (c : I r → W) (i : I r) (z : W) :
    (∑ j, g (update c i z j)) + g (c i) = (∑ j, g (c j)) + g z := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add _ (fun j => g (c j)) (Finset.mem_univ i), update_self]
  have he : (∑ j ∈ Finset.univ.erase i, g (update c i z j)) =
      ∑ j ∈ Finset.univ.erase i, g (c j) := by
    exact Finset.sum_congr rfl fun j hj => by rw [update_of_ne (Finset.mem_erase.mp hj).1]
  rw [he, add_right_comm]

theorem rankAct_comm (A B : M K) {i j : I r} (h : i ≠ j) (X : Y K r) :
    rankAct A i (rankAct B j X) = rankAct B j (rankAct A i X) := by
  funext c H
  simp only [rankAct_apply, update_of_ne h, update_of_ne h.symm, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun t _ => ?_
  rw [update_comm h, mul_left_comm]

theorem rankAct_same (A B : M K) (i : I r) (X : Y K r) (c : I r → W)
    (H : List (G r)) :
    rankAct A i (rankAct B i X) c H =
      ∑ z : W, (∑ t, A (c i) t * B t z) * X (update c i z) H := by
  simp only [rankAct_apply, update_self, update_idem, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

theorem rankTotal_double (A B : M K) (X : Y K r) (c : I r → W) (H : List (G r)) :
    rankTotal A (rankTotal B X) c H =
      ∑ i : I r, ∑ j : I r, rankAct A i (rankAct B j X) c H := by
  change (∑ i : I r, rankAct A i (∑ j : I r, rankAct B j X)) c H = _
  simp only [map_sum, Finset.sum_apply]

def rankBracket (A B : M K) : Prop :=
  ∀ a z : W, (∑ t, A a t * B t z) - (∑ t, B a t * A t z) =
    if a = z then (3 : K) - 2 * g a else 0

theorem rankAct_bracket {A B : M K} (h : rankBracket A B)
    (X : Y K r) (c : I r → W) (H : List (G r)) (i j : I r) :
    rankAct A i (rankAct B j X) c H - rankAct B j (rankAct A i X) c H =
      if i = j then ((3 : K) - 2 * g (c i)) * X c H else 0 := by
  by_cases he : i = j
  · subst j
    rw [rankAct_same, rankAct_same, ← Finset.sum_sub_distrib]
    unfold rankBracket at h
    simp only [← sub_mul, h]
    simp
  · rw [rankAct_comm A B he, sub_self, ite_eq_right he]

theorem rankTotal_bracket {A B : M K} (h : rankBracket A B)
    {n : ℕ} {X : Y K r} (hp : rankPure n X) :
    rankTotal A (rankTotal B X) =
      rankTotal B (rankTotal A X) + (((3*r : ℕ) : K) - 2 * (n : K)) • X := by
  funext c H
  rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, ← sub_eq_iff_eq_add',
    rankTotal_double, rankTotal_double, Finset.sum_comm (f := fun i j => rankAct B i (rankAct A j X) c H),
    ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib, rankAct_bracket h]
  simp only [Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum]
  by_cases ht : (∑ i, g (c i)) = n
  · simp [ht, I, mul_comm]
  · rw [hp c ht, Pi.zero_apply, mul_zero, mul_zero]

end EPR
end
end

section
/- The face coded by 431 admits an especially simple lowering operator.
   The two-bit table stores the integral entries of b x shifted by one.
   Every entry is checked against the given cubic before its square is used. -/
noncomputable section
namespace EPR

def rankRow (i j : U) : ℤ :=
  (↑((0x15555595555556555551555555555555955555555555455555555555565555555555555555555545555655555555555545555555555555555555565555595555555555551555555555555955555555555595555555955555555555515555555555551555555555555955555555555555555551555555555555955556555555555555555555554555555555555655554555555555555555555556555555555555455555555555595555555555551555565555595555555 >>> (2*(27*i.val+j.val))) % 4) : ℤ) - 1

def rankMask (i : U) : ℤ :=
  (if i = 0 then 1 else 0) + (if i = 15 then 1 else 0) + (if i = 26 then 1 else 0)

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem rank_tag (i j : U) :
    cTag 0 i j + cTag 15 i j + cTag 26 i j = rankRow i j := by
  revert i j
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem rank_square_int (i j : U) :
    (∑ a, rankRow i a * rankRow a j) =
      (if i = j then 1 else 0) + rankMask i * rankMask j := by
  revert j
  fin_cases i <;> decide +kernel

def rankFace (K : Type) [Field K] : V K := fun i => (rankMask i : K)

variable {K : Type} [Field K]

theorem rank_face_sum (v : V K) : (∑ i, rankFace K i * v i) = v 0 + v 15 + v 26 := by
  simp [rankFace, rankMask, add_mul, Finset.sum_add_distrib]

theorem rank_face_norm (K : Type) [Field K] :
    (∑ i, rankFace K i * rankFace K i) = 3 := by
  rw [rank_face_sum]
  norm_num [rankFace, rankMask]

theorem rank_face_b (i j : U) :
    b (rankFace K) i j = (rankRow i j : K) := by
  rw [b, rank_face_sum (fun k => C k i j)]
  simp only [C_tag, ← Int.cast_add, rank_tag]

theorem rank_face_square (i j : U) :
    (∑ a, b (rankFace K) i a * b (rankFace K) a j) =
      (if i = j then 1 else 0) + rankFace K i * rankFace K j := by
  simp only [rank_face_b, ← Int.cast_mul, ← Int.cast_sum, rank_square_int, rankFace]
  split <;> simp

end EPR
end
end

section
/- On the four grades the lowering matrix has successive blocks
   x-transpose, b(x)/2, x/3. Its commutator with the prescribed raising
   matrix acts by the scalars 3, 1, -1, -3. -/
noncomputable section
namespace EPR
variable {K : Type} [Field K]

def rankLower (x : V K) (a z : W) : K :=
  if g a = 0 ∧ g z = 1 then x (idx z)
  else if g a = 1 ∧ g z = 2 then b x (idx a) (idx z) / 2
  else if g a = 2 ∧ g z = 3 then x (idx a) / 3
  else 0

theorem rank_lower_step {x : V K} {a z : W} (h : rankLower x a z ≠ 0) :
    g z = g a + 1 := by
  unfold rankLower at h
  split_ifs at h <;> first | contradiction | omega

theorem rank_raise_step {x : V K} {a z : W} (h : R x a z ≠ 0) :
    g a = g z + 1 := by
  unfold R at h
  split_ifs at h <;> first | contradiction | omega

lemma rank_local_ne (x : V K) {a z : W} (h : g a ≠ g z) :
    (∑ t, rankLower x a t * R x t z) - (∑ t, R x a t * rankLower x t z) =
      if a = z then (3 : K) - 2 * g a else 0 := by
  rw [ite_eq_right (fun e => h (congrArg g e)), ← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero
  intro t _
  have hz : rankLower x a t * R x t z = 0 := by
    by_contra he
    have hi := rank_lower_step (left_ne_zero_of_mul he)
    have hj := rank_raise_step (right_ne_zero_of_mul he)
    omega
  have hy : R x a t * rankLower x t z = 0 := by
    by_contra he
    have hi := rank_raise_step (left_ne_zero_of_mul he)
    have hj := rank_lower_step (right_ne_zero_of_mul he)
    omega
  rw [hz, hy, sub_zero]

lemma rank_w₁_eq (i j : U) : w₁ i = w₁ j ↔ i = j := by
  constructor
  · intro e
    simpa only [idx_w₁] using congrArg idx e
  · exact congrArg w₁

lemma rank_w₂_eq (i j : U) : w₂ i = w₂ j ↔ i = j := by
  constructor
  · intro e
    simpa only [idx_w₂] using congrArg idx e
  · exact congrArg w₂

variable [CharZero K]

lemma rank_div_two (a b : K) : (a / 2) * (2*b) = a*b := by ring
lemma rank_two_div (a b : K) : (2*a) * (b / 2) = a*b := by ring
lemma rank_div_three (a b : K) : (a / 3) * (3*b) = a*b := by ring

set_option maxHeartbeats 1000000 in
theorem rank_local (K : Type) [Field K] [CharZero K] :
    rankBracket (rankLower (rankFace K)) (R (rankFace K)) := by
  intro a z
  by_cases h : g a = g z
  · rcases W_cases a with rfl|⟨i,rfl⟩|⟨i,rfl⟩|rfl <;>
      rcases W_cases z with rfl|⟨j,rfl⟩|⟨j,rfl⟩|rfl <;>
      norm_num at h
    · rw [sum_W, sum_W]
      simp [rankLower, R, rank_face_norm]
    · rw [sum_W, sum_W]
      simp [rankLower, R, rank_div_two, rank_face_square, rank_w₁_eq]
      split <;> ring
    · rw [sum_W, sum_W]
      simp [rankLower, R, rank_div_three, rank_two_div, rank_face_square, rank_w₂_eq]
      split <;> ring
    · rw [sum_W, sum_W]
      have ha (x : K) : 3*x*(x/3) = x*x := by ring
      simp [rankLower, R, ha, rank_face_norm]
      ring
  · exact rank_local_ne _ h

end EPR
end
end

section
/- The r-fold tensor action on total grade r has an injective raising
   chain through grade 2r. We only apply the lowering operator in the
   full vector space of functions on colourings and edge lists. -/
noncomputable section
namespace EPR
open Function
variable {K : Type} [Field K] {r n m t : ℕ} {X : Y K r}

lemma rank_pure_up (x : V K) (hp : rankPure n X) :
    rankPure (n+1) (rankTotal (R x) X) := by
  intro c hc
  funext H
  rw [rankTotal_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun z _ => ?_
  by_cases h : R x (c i) z = 0
  · rw [h, zero_mul]
  · have hz := rank_raise_step h
    have hw := rank_update_weight c i z
    rw [hp _ (by omega), Pi.zero_apply, mul_zero]

lemma rank_pure_down_zero (x : V K) (hp : rankPure 0 X) :
    rankTotal (rankLower x) X = 0 := by
  funext c H
  rw [rankTotal_apply, Pi.zero_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun z _ => ?_
  by_cases h : rankLower x (c i) z = 0
  · rw [h, zero_mul]
  · have hz := rank_lower_step h
    have hw := rank_update_weight c i z
    rw [hp _ (by omega), Pi.zero_apply, mul_zero]

lemma rank_pure_down (x : V K) (hp : rankPure (n+1) X) :
    rankPure n (rankTotal (rankLower x) X) := by
  intro c hc
  funext H
  rw [rankTotal_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun z _ => ?_
  by_cases h : rankLower x (c i) z = 0
  · rw [h, zero_mul]
  · have hz := rank_lower_step h
    have hw := rank_update_weight c i z
    rw [hp _ (by omega), Pi.zero_apply, mul_zero]

def rankPower (K : Type) [Field K] (r m : ℕ) : Y K r →ₗ[K] Y K r :=
  (rankTotal (R (rankFace K))) ^ m

theorem rank_climb_zero [CharZero K] (hp : rankPure r X) (hm : m ≤ r)
    (hz : rankPower K r m X = 0) : X = 0 := by
  refine rank_chain_zero (d := 3*r) (m := m) (rankTotal (R (rankFace K)))
    (rankTotal (rankLower (rankFace K))) rankPure (fun h => rank_pure_up _ h)
    (fun h => rank_pure_down_zero _ h) (fun h => rank_pure_down _ h)
    (fun h => rankTotal_bracket (rank_local K) h) hp (by omega) hz

theorem rank_climb_mem (S : ℕ → Submodule K (Fin t → Y K r))
    (hup : ∀ n, ∀ X ∈ S n, ∀ x : V K, (fun k => raise x (X k)) ∈ S (n+1))
    {Z : Fin t → Y K r} (hz : Z ∈ S r) (m : ℕ) :
    (fun k => rankPower K r m (Z k)) ∈ S (r+m) := by
  induction m with
  | zero => simpa [rankPower] using hz
  | succ m ih =>
    have h := hup _ _ ih (rankFace K)
    simpa only [rankPower, pow_succ', mul_apply_eq_comp, rankTotal_raise,
      Nat.add_succ] using h

theorem rank_climb_le [CharZero K] (S : ℕ → Submodule K (Fin t → Y K r))
    (fin : ∀ n, Module.Finite K ↥(S n))
    (htop : ∀ n, ∀ X ∈ S n, ∀ k, top n (X k))
    (hup : ∀ n, ∀ X ∈ S n, ∀ x : V K, (fun k => raise x (X k)) ∈ S (n+1))
    (hlo : r ≤ n) (hhi : n ≤ 2*r) :
    Module.finrank K ↥(S r) ≤ Module.finrank K ↥(S n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hlo
  have := fin (r+m)
  let f : ↥(S r) →ₗ[K] ↥(S (r+m)) := {
    toFun z := ⟨fun k => rankPower K r m (z.val k), rank_climb_mem S hup z.property m⟩
    map_add' a b := Subtype.ext (funext fun k => map_add (rankPower K r m) (a.val k) (b.val k))
    map_smul' a b := Subtype.ext (funext fun k => map_smul (rankPower K r m) a (b.val k)) }
  apply LinearMap.finrank_le_finrank_of_injective (f := f)
  intro u v huv
  apply sub_eq_zero.mp
  apply Subtype.ext
  funext k
  have hz : f (u-v) = 0 := by rw [map_sub, huv, sub_self]
  exact rank_climb_zero (htop r _ (u-v).property k).2.2 (by omega)
    (congrFun (congrArg Subtype.val hz) k)

end EPR
end
end

section
/- The list argument ranges over an infinite type, but the edge space in
   any fixed length is spanned by finitely many evaluations. -/
noncomputable section
namespace EPR

variable {K : Type} [Field K] {r n : ℕ} {d : I r → ℕ}

theorem rank_edge_finite (K : Type) [Field K] (r j : ℕ) :
    Module.Finite K ↥(edge (K := K) (r := r) j) := by
  apply Module.Finite.span_of_finite
  refine ((List.finite_length_eq (G r) j).image (eval (K := K))).subset ?_
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨w, hw, rfl⟩

theorem rank_linear_top {X Z : Y K r} (hx : top n X) (hz : top n Z) (a b : K) :
    top n (a • X + b • Z) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro c
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hx.1.1 c))
      (Submodule.smul_mem _ _ (hz.1.1 c))
  · intro σ h c H
    simp only [Pi.add_apply, Pi.smul_apply, hx.1.2 σ h, hz.1.2 σ h]
  · intro p h c H
    exact raw_add (raw_smul a (hx.2.1 p h c H)) (raw_smul b (hz.2.1 p h c H))
  · intro c h
    simp only [Pi.add_apply, Pi.smul_apply, hx.2.2 c h, hz.2.2 c h, smul_zero, zero_add]

def rankSpace (K : Type) [Field K] (r n : ℕ) : Submodule K (Y K r) :=
  Submodule.ofLinearComb {X | top n X} ⟨0, top_zero K r n⟩
    fun _ hx _ hz a b => rank_linear_top hx hz a b

def rankDim (K : Type) [Field K] (r n : ℕ) := Module.finrank K ↥(rankSpace K r n)

theorem rank_finite (K : Type) [Field K] (r n : ℕ) :
    Module.Finite K ↥(rankSpace K r n) := by
  have := rank_edge_finite K r (r-1)
  let f : ↥(rankSpace K r n) →ₗ[K] ((I r → W) → ↥(edge (K := K) (r := r) (r-1))) := {
    toFun X c := ⟨X.val c, X.property.1.1 c⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  apply Module.Finite.of_injective f
  intro x y h
  exact Subtype.ext (funext fun c => congrArg Subtype.val (congrFun h c))

def rankCut (K : Type) [Field K] (n : ℕ) (d : I r → ℕ) :
    ↥(rankSpace K r n) →ₗ[K] Y K r where
  toFun X := cut d X.val
  map_add' x y := by
    funext c
    by_cases h : g ∘ c = d
    · simp [cut, h]
    · simp [cut, h]
  map_smul' a x := by
    funext c
    by_cases h : g ∘ c = d
    · simp [cut, h]
    · simp [cut, h]

theorem rank_detect [CharZero K] (hr : 2 ≤ r) : FirstTest K r :=
  fun {_} hf i h => edge_first_zero hr hf i h

theorem rank_cut_injective [CharZero K] (hr : 2 ≤ r) (hd : central d)
    (hn : ∑ i, d i = n) : Function.Injective (rankCut K n d) := by
  intro X Z h
  exact Subtype.ext (top_unique (rank_detect hr) X.property Z.property hd hn h)

theorem rank_cut_range [CharZero K] (hr : 2 ≤ r) (hd : central d)
    (hn : ∑ i, d i = n) : LinearMap.range (rankCut K n d) = mixedSpace K d := by
  apply le_antisymm
  · rintro _ ⟨X, rfl⟩
    exact Submodule.subset_span (cut_mixed d X.property)
  · apply Submodule.span_le.mpr
    intro Z hz
    obtain ⟨X, hx, hcut⟩ := profile_lift hr hd hn hz
    exact ⟨⟨X, hx⟩, hcut⟩

theorem rank_profile_dim (K : Type) [Field K] [CharZero K] (hr : 2 ≤ r)
    (hd : central d) (hn : ∑ i, d i = n) :
    rankDim K r n = Module.finrank K ↥(mixedSpace K d) := by
  rw [← rank_cut_range hr hd hn]
  exact (LinearEquiv.ofInjective _ (rank_cut_injective hr hd hn)).finrank_eq

theorem rank_ones_central (r : ℕ) : central (ones r) := fun _ => Or.inl rfl

theorem rank_ones_sum (r : ℕ) : ∑ i, ones r i = r := by
  simp [ones, I]

theorem rank_diag (K : Type) [Field K] [CharZero K] {r : ℕ} (hr : 2 ≤ r) :
    rankDim K r r = dims K r :=
  rank_profile_dim K hr (rank_ones_central r) (rank_ones_sum r)

end EPR
end
end

section
/- Reversing just the two middle colours interchanges the two constant
   profiles. Their raw tests differ by the invertible factor ten. -/
noncomputable section
namespace EPR

def rankReverse (i : W) : W :=
  if g i = 1 then w₂ (idx i) else if g i = 2 then w₁ (idx i) else i

theorem rank_rev_one (i : U) : rankReverse (w₁ i) = w₂ i := by simp [rankReverse]
theorem rank_rev_two (i : U) : rankReverse (w₂ i) = w₁ i := by simp [rankReverse]

theorem rank_reverse_twice (i : W) : rankReverse (rankReverse i) = i := by
  rcases W_cases i with rfl|⟨i,rfl⟩|⟨i,rfl⟩|rfl <;> simp [rankReverse]

def rankOpp (m n : ℕ) : Prop := (m = 1 ∧ n = 2) ∨ (m = 2 ∧ n = 1)

lemma rankOpp.grade {m n : ℕ} (h : rankOpp m n) (i : W) :
    g (rankReverse i) = m ↔ g i = n := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases W_cases i with rfl|⟨i,rfl⟩|⟨i,rfl⟩|rfl <;> simp [rankReverse]

lemma rank_w_of_one {i : W} (h : g i = 1) : ∃ j, i = w₁ j := by
  rcases W_cases i with rfl|h'|⟨j,rfl⟩|rfl <;> first | exact h' | simp at h

lemma rank_w_of_two {i : W} (h : g i = 2) : ∃ j, i = w₂ j := by
  rcases W_cases i with rfl|⟨j,rfl⟩|h'|rfl <;> first | exact h' | simp at h

variable {K : Type} [Field K] {r m n : ℕ}

def rankFlip (K : Type) [Field K] (r : ℕ) : Y K r →ₗ[K] Y K r where
  toFun X c := X (rankReverse ∘ c)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rankFlip_twice (X : Y K r) : rankFlip K r (rankFlip K r X) = X := by
  funext c
  exact congrArg X (funext fun i => rank_reverse_twice (c i))

lemma rank_b_smul (a : K) (v : V K) (i j : U) : b (a • v) i j = a * b v i j := by
  simp only [b, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem rank_reverse_raw [CharZero K] (h : rankOpp m n) {F : M K}
    (hf : raw (fun i j => g i = m ∧ g j = m) F) :
    raw (fun i j => g i = n ∧ g j = n) (fun i j => F (rankReverse i) (rankReverse j)) := by
  obtain ⟨v,l,A,δ,hA,hf⟩ := hf
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine ⟨(10 : K)⁻¹ • l, l, A, δ, hA, ?_⟩
    rintro i j ⟨hi,hj⟩
    obtain ⟨u,rfl⟩ := rank_w_of_two hi
    obtain ⟨w,rfl⟩ := rank_w_of_two hj
    dsimp only
    rw [rank_rev_two, rank_rev_two, hf _ _ ⟨g_w₁ _,g_w₁ _⟩]
    change pack v l A (w₁ u) (w₁ w) = pack ((10 : K)⁻¹ • l) l A (w₂ u) (w₂ w)
    rw [pack_11, pack_22, rank_b_smul]
    ring
  · refine ⟨v, (10 : K) • v, A, δ, hA, ?_⟩
    rintro i j ⟨hi,hj⟩
    obtain ⟨u,rfl⟩ := rank_w_of_one hi
    obtain ⟨w,rfl⟩ := rank_w_of_one hj
    dsimp only
    rw [rank_rev_one, rank_rev_one, hf _ _ ⟨g_w₂ _,g_w₂ _⟩]
    change pack v l A (w₂ u) (w₂ w) = pack v ((10 : K) • v) A (w₁ u) (w₁ w)
    rw [pack_22, pack_11, rank_b_smul]
    ring

theorem rank_reverse_mixed [CharZero K] (h : rankOpp m n) {X : Y K r}
    (hx : mixed (fun _ => m) X) : mixed (fun _ => n) (rankFlip K r X) := by
  refine ⟨?_, ⟨fun c => hx.2.1.1 _, ?_⟩, ?_⟩
  · funext c
    have e := congrFun hx.1 (rankReverse ∘ c)
    change cut (fun _ => n) (rankFlip K r X) c = X (rankReverse ∘ c)
    have he : g ∘ (rankReverse ∘ c) = (fun _ => m) ↔ g ∘ c = (fun _ => n) := by
      rw [funext_iff, funext_iff]
      exact forall_congr' fun i => h.grade (c i)
    simp only [cut, he] at e
    exact e
  · intro σ _ c H
    exact hx.2.1.2 σ rfl (rankReverse ∘ c) H
  · intro p hp c H
    have he := rank_reverse_raw h (hx.2.2 p hp (rankReverse ∘ c) H)
    simpa only [rankFlip, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_update] using he

theorem rank_reverse_mem [CharZero K] (h : rankOpp m n) {X : Y K r}
    (hx : X ∈ mixedSpace K (fun _ => m)) : rankFlip K r X ∈ mixedSpace K (fun _ => n) := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (rank_reverse_mixed h hx)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

theorem rank_const_equal (K : Type) [Field K] [CharZero K] (r : ℕ) :
    Module.finrank K ↥(mixedSpace K (r := r) (fun _ => 2)) = dims K r := by
  have h : rankOpp 2 1 := Or.inr ⟨rfl,rfl⟩
  have h' : rankOpp 1 2 := Or.inl ⟨rfl,rfl⟩
  let f : ↥(mixedSpace K (r := r) (fun _ => 2)) ≃ₗ[K] ↥(mixedSpace K (ones r)) := {
    toFun X := ⟨rankFlip K r X.val, rank_reverse_mem h X.property⟩
    invFun X := ⟨rankFlip K r X.val, rank_reverse_mem h' X.property⟩
    left_inv X := Subtype.ext (rankFlip_twice X.val)
    right_inv X := Subtype.ext (rankFlip_twice X.val)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  exact f.finrank_eq

theorem rank_endpoint_equal (K : Type) [Field K] [CharZero K] {r : ℕ} (hr : 2 ≤ r) :
    rankDim K r (2*r) = rankDim K r r := by
  have hd : central (r := r) (fun _ => 2) := fun _ => Or.inr rfl
  have hn : (∑ _ : I r, (2 : ℕ)) = 2*r := by simp [I, Nat.mul_comm]
  rw [rank_profile_dim K hr hd hn, rank_const_equal, rank_diag K hr]

end EPR
end
end

section
/- The coordinate map from a family into the full product is injective.
   In the first grade, surjectivity of the prescribed profile makes this
   coordinate map surjective as well. -/
noncomputable section
namespace EPR

variable {K : Type} [Field K] {r t n : ℕ}
variable {S : Submodule K (Fin t → Y K r)}

def rankCoords (ht : ∀ X ∈ S, ∀ k, top n (X k)) :
    ↥S →ₗ[K] (Fin t → ↥(rankSpace K r n)) where
  toFun X k := ⟨X.val k, ht X.val X.property k⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma rank_coords_inj (ht : ∀ X ∈ S, ∀ k, top n (X k)) :
    Function.Injective (rankCoords ht) := by
  intro X Z e
  exact Subtype.ext (funext fun k => congrArg Subtype.val (congrFun e k))

lemma rank_product_dim (K : Type) [Field K] (r n t : ℕ) :
    Module.finrank K (Fin t → ↥(rankSpace K r n)) = rankDim K r n * t := by
  have := rank_finite K r n
  rw [Module.finrank_pi_fintype]
  simp [rankDim, Nat.mul_comm]

theorem rank_image_upper (ht : ∀ X ∈ S, ∀ k, top n (X k)) :
    Module.finrank K ↥S ≤ rankDim K r n * t := by
  have := rank_finite K r n
  rw [← rank_product_dim]
  exact LinearMap.finrank_le_finrank_of_injective (rank_coords_inj ht)

variable [CharZero K]

theorem rank_image_first (hr : 2 ≤ r) (ht : ∀ X ∈ S, ∀ k, top r (X k))
    (hs : ∀ Z : Fin t → Y K r, (∀ k, mixed (ones r) (Z k)) →
      ∃ X ∈ S, ∀ k, cut (ones r) (X k) = Z k) :
    Module.finrank K ↥S = rankDim K r r * t := by
  have he : Function.Surjective (rankCoords ht) := by
    intro Z
    obtain ⟨X,hX,hc⟩ := hs (fun k => cut (ones r) (Z k).val)
      (fun k => cut_mixed _ (Z k).property)
    refine ⟨⟨X,hX⟩, ?_⟩
    funext k
    exact Subtype.ext (top_unique (rank_detect hr) (ht X hX k) (Z k).property
      (rank_ones_central r) (rank_ones_sum r) (hc k))
  rw [← rank_product_dim]
  exact (LinearEquiv.ofBijective (rankCoords ht) ⟨rank_coords_inj ht, he⟩).finrank_eq

theorem rank_image_outside (hr : 2 ≤ r) (ht : ∀ X ∈ S, ∀ k, top n (X k))
    (hn : n < r ∨ 2*r < n) : Module.finrank K ↥S = 0 := by
  have he : S = ⊥ := by
    apply eq_bot_iff.mpr
    intro X hX
    change X = 0
    exact funext fun k => top_outside (rank_detect hr) hn (ht X hX k)
  rw [he]
  simp

end EPR
end
end

section
/- Dimensions, endpoint equalities and the intervening rank bounds. -/
noncomputable section
namespace EPR

def RankConclusion (K : Type) [Field K] (h : ℕ → ℕ → ℕ) (r : ℕ) : Prop :=
  (∀ d : I r → ℕ, (∀ i, d i = 1 ∨ d i = 2) →
    h r (∑ i, d i) = Module.finrank K (Submodule.span K {f : Y K r | mixed d f})) ∧
  ∀ (t : ℕ) (s : ℕ → ℕ) (F : (n : ℕ) → Fin (s n) → Fin t → Y K r),
    let image := fun n => Submodule.span K (Set.range (F n))
    let rank := fun n => Module.finrank K (image n)
    let oneProfile := fun _ : I r => (1 : ℕ)
    (∀ n, ∀ X ∈ image n, ∀ k, top n (X k)) →
    (∀ n, ∀ X ∈ image n, ∀ x : V K, (fun k => raise x (X k)) ∈ image (n+1)) →
    (∀ Z : Fin t → Y K r, (∀ k, mixed oneProfile (Z k)) →
      ∃ X ∈ image r, ∀ k, cut oneProfile (X k) = Z k) →
    rank r = h r r * t ∧ rank (2*r) = h r r * t ∧
    h r (2*r) = h r r ∧
    ∀ n : ℕ,
      ((n < r ∨ 2*r < n) → rank n = 0) ∧
      (r ≤ n → n ≤ 2*r →
        h r r * t ≤ rank n ∧ rank n ≤ h r n * t ∧ rank n ≤ s n)

theorem rank_conclusion (K : Type) [Field K] [CharZero K] {r : ℕ} (hr : 2 ≤ r) :
    RankConclusion K (rankDim K) r := by
  refine ⟨fun d hd => rank_profile_dim K hr (d := d) hd rfl, ?_⟩
  intro t s F image rank oneProfile ht hup hs
  have hfin (n : ℕ) : Module.Finite K ↥(image n) :=
    Module.Finite.span_of_finite K (Set.finite_range (F n))
  have hlo : rank r = rankDim K r r * t := rank_image_first hr (ht r) hs
  have hends := rank_endpoint_equal K hr
  have hle (n : ℕ) (hn : r ≤ n) (hn' : n ≤ 2*r) : rankDim K r r * t ≤ rank n :=
    hlo.ge.trans (rank_climb_le image hfin ht hup hn hn')
  have hhi (n : ℕ) : rank n ≤ rankDim K r n * t := rank_image_upper (ht n)
  refine ⟨hlo, ?_, hends, ?_⟩
  · exact le_antisymm ((hhi _).trans_eq (congrArg (· * t) hends))
      (hle _ (by omega) le_rfl)
  · intro n
    refine ⟨rank_image_outside hr (ht n), fun hn hn' => ⟨hle n hn hn', hhi n, ?_⟩⟩
    have hb := finrank_range_le_card (R := K) (F n)
    rw [Fintype.card_fin] at hb
    exact hb

theorem rank_endpoints (K : Type) [Field K] [CharZero K] :
    ∃ h : ℕ → ℕ → ℕ, (∀ r, 2 ≤ r → h r r = dims K r) ∧
      ∀ r, 2 ≤ r → RankConclusion K h r :=
  ⟨rankDim K, fun _ hr => rank_diag K hr, fun _ hr => rank_conclusion K hr⟩

end EPR
end
end
