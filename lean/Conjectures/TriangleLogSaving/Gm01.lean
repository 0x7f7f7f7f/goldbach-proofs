import Mathlib
import Conjectures.TriangleLogSaving.Mbr15
import Conjectures.TriangleLogSaving.X10.InterpX
open Conjectures.TriangleLogSaving.Mbr15Proof
open scoped Classical
noncomputable section
namespace GMlocal
open Finset Polynomial X10.Intp
abbrev δ := Conjectures.TriangleLogSaving.Mbr15Proof.fwdDiff

lemma localDiff (n q : ℕ) (hn : 1 ≤ n) (hnq : n ≤ q) (T h : ℕ) (hT : 1000000*q ≤ T)
    (p : ℝ[X]) (hp : p.natDegree ≤ q)
    (hb : ∀ x ∈ Set.Icc (0:ℝ) 1, |p.eval x| ≤ 1)
    (x : ℝ) (hx : (T:ℝ)/4 ≤ x+(h:ℝ)/2) (hy : x+(h:ℝ)/2 ≤ 3*(T:ℝ)/4) :
    |(δ^[n] (fun y => p.eval ((2*y+h)/(2*(T:ℝ))))) x| ≤
      2*(2*(q:ℝ)+1)*(1/4)^n := by
  have ht : (0:ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have htn : 1000000*(q:ℝ) ≤ T := by exact_mod_cast hT
  let c := (x+(h:ℝ)/2)/T
  let H := 512/(T:ℝ)
  let P := p.comp (C c + C H * X)
  have hm : mass n P ≤ 2*(2*(q:ℝ)+1)*48^n * 1 := by
    apply centered q n p hp hn hnq c H 1 zero_le_one
    intro i hi
    have hi' : (i:ℝ) ≤ q := by exact_mod_cast hi
    have hw : ∀ s : ℝ, |s| ≤ (q:ℝ) → c+s*H ∈ Set.Icc (0:ℝ) 1 := by
      intro s hs
      rw [abs_le] at hs
      dsimp only [c,H]
      rw [← mul_div_assoc, ← add_div]
      exact ⟨div_nonneg (by linarith) ht.le, (div_le_one ht).mpr (by linarith)⟩
    refine ⟨hb _ (hw i (by rw [abs_of_nonneg (Nat.cast_nonneg i)]; exact hi')), hb _ ?_⟩
    simpa only [neg_mul, ← sub_eq_add_neg] using hw (-(i:ℝ)) (by rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg i)]; exact hi')
  let R : ℝ[X] := ∑ i ∈ P.support.filter (· < n), C (P.coeff i) * X^i
  have hR : R.natDegree ≤ n-1 := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    have hi' := (mem_filter.mp hi).2
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; omega)
  let S := R.comp (C (-x/512) + C (1/512) * X)
  have hS : S.natDegree < n := lt_of_le_of_lt ((shift_deg (p := R) (-x/512) (1/512)).trans hR) (by omega)
  have hz : δ^[n] S.eval = 0 := by
    exact Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hS
  let A := (1/512:ℝ)^n * (2*(2*(q:ℝ)+1)*48^n * 1)
  let F := fun y : ℝ => p.eval ((2*y+h)/(2*(T:ℝ)))
  have he (k : ℕ) (hk : k ≤ n) : |F (x+k) - S.eval (x+k)| ≤ A := by
    have hk' : (k:ℝ) ≤ n := by exact_mod_cast hk
    have he := mass_tail P n (Nat.cast_nonneg n) (by norm_num : (0:ℝ) ≤ 1/512)
      (by norm_num) (z := (k:ℝ)/512) (by rw [abs_of_nonneg (by positivity)]; linarith)
    have heq : F (x+k) = P.eval ((k:ℝ)/512) := by
      simp only [P,eval_comp,eval_add,eval_C,eval_mul,eval_X,F,c,H]
      congr 1
      ring
    rw [heq]
    simp only [S,eval_comp,eval_add,eval_C,eval_mul,eval_X,
      show -x/512+1/512*(x+(k:ℝ)) = (k:ℝ)/512 by ring,R,eval_finsetSum,eval_pow]
    exact he.trans (mul_le_mul_of_nonneg_left hm (by positivity))
  have aux (m : ℕ) (y : ℝ) (hy : ∀ k : ℕ, k ≤ m → |F (y+k)-S.eval (y+k)| ≤ A) :
      |(δ^[m] F) y - (δ^[m] S.eval) y| ≤ 2^m*A := by
    induction m generalizing y with
    | zero => simpa using hy 0 le_rfl
    | succ m ih =>
      have h1 := ih (y+1) (fun k hk => by
        simpa only [Nat.cast_add,Nat.cast_one,← add_assoc,add_right_comm y (k:ℝ) 1] using hy (k+1) (by omega))
      have h0 := ih y (fun k hk => hy k (by omega))
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      change |((δ^[m] F) (y+1) - (δ^[m] F) y) - ((δ^[m] S.eval) (y+1) - (δ^[m] S.eval) y)| ≤ 2^(m+1)*A
      rw [abs_le] at h1 h0 ⊢
      rw [pow_succ]
      constructor <;> linarith
  have hfinal := aux n x he
  rw [hz,Pi.zero_apply,sub_zero] at hfinal
  refine hfinal.trans ?_
  dsimp only [A]
  calc
    _ = 2*(2*(q:ℝ)+1)*(2*(1/512)*48)^n := by rw [mul_pow,mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) n) (by positivity)

def osc (N : ℕ) (z : ℂ) (F W : ℝ → ℝ) :=
  ∑ j ∈ range N, ((F j * W j : ℝ):ℂ) * z^j

lemma prodEst (N : ℕ) (z : ℂ) (hz : ‖z‖ = 1) (hz1 : 1 ≤ ‖1-z‖)
    (F W : ℝ → ℝ) (A : ℝ) (ha : 0 ≤ A) (B : ℝ) (hb : 0 ≤ B)
    (m d : ℕ) (H : ∀ k l : ℕ, k+l = m → l ≤ d → ∀ r : ℕ, r ≤ m →
      ‖osc N z (δ^[k] F) (fun x => (δ^[l] W) (x+r))‖ ≤ (1/4:ℝ)^k * A)
    (Z : d ≤ m → ∀ r : ℕ, r ≤ m → ∀ k : ℕ, k ≤ m →
      ‖osc N z (δ^[k] F) (fun x => (δ^[d] W) (x+r))‖ ≤ (1/4:ℝ)^k * B)
    (bd : ∀ j : ℕ, j < m → W j = 0 ∧ W ((N:ℝ)+j) = 0) :
    ‖osc N z F W‖ ≤ (1/2:ℝ)^m * 4^d * A + 4^d * B := by
  induction m generalizing F W d A B with
  | zero =>
    have hh := H 0 0 rfl (Nat.zero_le _) 0 le_rfl
    simp only [Function.iterate_zero_apply,Nat.cast_zero,add_zero,pow_zero,one_mul] at hh ⊢
    exact hh.trans (le_add_of_le_of_nonneg (le_mul_of_one_le_left ha (one_le_pow₀ (by norm_num))) (by positivity))
  | succ m ih =>
    cases d with
    | zero =>
      have e := Z (by omega) 0 (by omega) 0 (by omega)
      simp only [Function.iterate_zero_apply,Nat.cast_zero,add_zero,pow_zero,one_mul] at e ⊢
      exact e.trans (le_add_of_nonneg_left (by positivity))
    | succ d =>
      have hs (n : ℕ) (y : ℝ) : (δ^[n] (fun t => W (t+1))) y = (δ^[n] W) (y+1) := by
        induction n generalizing y with
        | zero => rfl
        | succ n im =>
          rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
          exact congrArg₂ (· - ·) (im (y+1)) (im y)
      have hbd (j : ℕ) (hj : j < m) : W ((j:ℝ)+1) = 0 ∧ W ((N:ℝ)+j+1) = 0 := by
        simpa only [Nat.cast_add,Nat.cast_one,← add_assoc] using bd (j+1) (by omega)
      have h1 := ih (δ F) (fun t => W (t+1)) (A/4) (by positivity) (B/4) (by positivity) (d+1) (by
        intro k l kl hl r hr
        have e := H (k+1) l (by omega) hl (r+1) (by omega)
        simp only [Function.iterate_succ_apply δ k,Nat.cast_add,Nat.cast_one,← add_assoc,pow_succ] at e
        simp only [hs]
        exact e.trans_eq (by ring)) (by
          intro hd r hr k hk
          have e := Z (by omega) (r+1) (by omega) (k+1) (by omega)
          simp only [Function.iterate_succ_apply δ k,Nat.cast_add,Nat.cast_one,← add_assoc,pow_succ] at e
          simp only [hs]
          exact e.trans_eq (by ring)) hbd
      have h2 := ih F (δ W) A ha B hb d (by
        intro k l kl hl r hr
        simpa only [Function.iterate_succ_apply δ l] using H k (l+1) (by omega) (by omega) r (by omega)) (by
          intro hd r hr k hk
          simpa only [Function.iterate_succ_apply δ d] using Z (by omega) r (by omega) k (by omega)) (by
            intro j hj
            obtain ⟨u,v⟩ := hbd j hj
            obtain ⟨u',v'⟩ := bd j (by omega)
            simp only [Conjectures.TriangleLogSaving.Mbr15Proof.fwdDiff,u,v,u',v',sub_zero,true_and])
      have e : (1-z)*osc N z F W = z*(osc N z (δ F) (fun t => W (t+1)) + osc N z F (δ W)) := by
        have b0 := bd 0 (by omega)
        simp only [Nat.cast_zero,add_zero] at b0
        unfold osc
        rw [abel_sum_zero_boundary_step (fun t => F t * W t) z N (by rw [b0.1,mul_zero]) (by rw [b0.2,mul_zero]),
          ← sum_add_distrib,mul_sum]
        refine sum_congr rfl fun j _ => ?_
        simp only [Conjectures.TriangleLogSaving.Mbr15Proof.fwdDiff,Complex.ofReal_sub,Complex.ofReal_mul,pow_succ]
        ring
      have he := congrArg norm e
      rw [norm_mul,norm_mul,hz,one_mul] at he
      refine (le_mul_of_one_le_left (norm_nonneg _) hz1).trans (he.le.trans ((norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)))
      rw [pow_succ,pow_succ]
      nlinarith only [show 0 ≤ (4:ℝ)^d*B by positivity]

lemma grow (D : ℕ) : ∃ L : ℕ, ∀ q : ℕ, L ≤ q →
    (q:ℝ)^(D+1)*(1/2:ℝ)^q ≤ 1 := by
  have h := tendsto_pow_const_mul_const_pow_of_lt_one (D+1)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  exact Filter.eventually_atTop.1 (h.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1)))

lemma weighted (D : ℕ) : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ T h : ℕ, 1000000 ≤ T → h < T →
    ∀ p : ℝ[X], p.natDegree ≤ ⌊(1/1000000:ℝ)*T⌋₊ →
    (∀ x ∈ Set.Icc (0:ℝ) 1, |p.eval x| ≤ 1) →
    ∀ z : ℂ, ‖z‖ = 1 → 1 ≤ ‖1-z‖ →
    ‖osc (T-h) z (fun y => p.eval ((2*y+h)/(2*(T:ℝ))))
      (fun y => ψ (y/T)*ψ ((y+h)/T))‖ ≤ (T:ℝ)*(C₀/(T:ℝ)^D) := by
  choose U hu hw using window_iteratedDeriv_bound
  let d := D+1
  let V := 1 + ∑ i ∈ range (d+1), U i
  have hv : 0 < V := add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun i _ => hu i)
  obtain ⟨L,hL⟩ := grow D
  let R := (L:ℝ)^(D+1)+1
  have hr : 0 < R := by dsimp [R]; positivity
  refine ⟨4^d*6*V*((2000000:ℝ)^D*R+1),by positivity,?_⟩
  intro T h hT hh p hp hb z hz hz1
  let q := ⌊(1/1000000:ℝ)*T⌋₊
  have ht : (1000000:ℝ) ≤ T := by exact_mod_cast hT
  have ht0 : (0:ℝ) < T := by linarith
  have hq : 1000000*(q:ℝ) ≤ T := by
    have e : (q:ℝ) ≤ (1/1000000:ℝ)*T := Nat.floor_le (by positivity)
    linarith
  have hq1 : 1 ≤ q := Nat.le_floor (by push_cast; linarith)
  have hqr : (1:ℝ) ≤ q := by exact_mod_cast hq1
  have htq : (T:ℝ) ≤ 2000000*q := by
    have e : (1/1000000:ℝ)*T < (q:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have hg : (q:ℝ)^(D+1)*(1/2:ℝ)^q ≤ R := by
    by_cases h : L ≤ q
    · exact (hL q h).trans (le_add_of_nonneg_left (by positivity))
    · have h' : (q:ℝ) ≤ L := by exact_mod_cast (by omega : q ≤ L)
      exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))).trans
        ((pow_le_pow_left₀ (by positivity) h' _).trans (le_add_of_nonneg_right one_pos.le))
  let F := fun y : ℝ => p.eval ((2*y+h)/(2*(T:ℝ)))
  let W := fun y : ℝ => ψ (y/T)*ψ ((y+h)/T)
  have win (l : ℕ) (hl : l ≤ d) (y : ℝ) : |(δ^[l] W) y| ≤ V/(T:ℝ)^l := by
    have e := hw l T h 0 (by omega) hh (by omega)
    simp only [pow_zero,one_mul] at e
    have eu : U l ≤ V := by
      have := single_le_sum (f := U) (fun i _ => hu i) (mem_range.mpr (show l < d+1 by omega))
      dsimp only [V]; linarith
    exact (abs_fwdDiff_iter_le l W e.1 (div_nonneg (hu l) (by positivity)) e.2 y).trans
      (div_le_div_of_nonneg_right eu (by positivity))
  have left (y : ℝ) (hy : y ≤ (49/100:ℝ)*T) : W y = 0 := by
    dsimp only [W]
    rw [ψ_eq_zero_of_le ((div_le_iff₀ ht0).mpr hy),zero_mul]
  have right (y : ℝ) (hy : (51/100:ℝ)*T ≤ y+h) : W y = 0 := by
    dsimp only [W]
    rw [ψ_eq_zero_of_ge ((le_div_iff₀ ht0).mpr hy),mul_zero]
  have est (k l r : ℕ) (hk : k ≤ q) (hl : l ≤ d) (hr' : r ≤ q) (hlarge : l ≤ q) :
      ‖osc (T-h) z (δ^[k] F) (fun x => (δ^[l] W) (x+r))‖ ≤
      (1/4:ℝ)^k * ((T:ℝ)*(6*(q:ℝ))*(V/(T:ℝ)^l)) := by
    · have hrq : (r:ℝ) ≤ q := by exact_mod_cast hr'
      have hpt (j : ℕ) : |(δ^[k] F) j * (δ^[l] W) ((j:ℝ)+r)| ≤
          (1/4:ℝ)^k * (6*(q:ℝ))*(V/(T:ℝ)^l) := by
        by_cases he : (δ^[l] W) ((j:ℝ)+r) = 0
        · rw [he,mul_zero,abs_zero]; positivity
        have hx : (T:ℝ)/4 ≤ (j:ℝ)+(h:ℝ)/2 := by
          by_contra! hbad
          apply he
          apply fwdDiff_iter_eq_zero_of_eq_zero
          intro i hi
          have hi' : (i:ℝ) ≤ q := by exact_mod_cast hi.trans hlarge
          apply left
          linarith [Nat.cast_nonneg (α:=ℝ) h]
        have hy : (j:ℝ)+(h:ℝ)/2 ≤ 3*(T:ℝ)/4 := by
          by_contra! hbad
          apply he
          apply fwdDiff_iter_eq_zero_of_eq_zero
          intro i hi
          apply right
          linarith [Nat.cast_nonneg (α:=ℝ) h,Nat.cast_nonneg (α:=ℝ) r,Nat.cast_nonneg (α:=ℝ) i]
        rw [abs_mul]
        refine mul_le_mul ?_ (win l hl _) (abs_nonneg _) (by positivity)
        by_cases hk0 : k = 0
        · subst k
          rw [Function.iterate_zero_apply,pow_zero,one_mul]
          apply (hb _ ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩).trans
          linarith
        · have e := localDiff k q (by omega) hk T h (by exact_mod_cast hq) p hp hb j hx hy
          rw [mul_comm ((1/4:ℝ)^k)]
          exact e.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      unfold osc
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _j ∈ range (T-h), (1/4:ℝ)^k * (6*(q:ℝ))*(V/(T:ℝ)^l) := by
          refine sum_le_sum fun j _ => ?_
          rw [norm_mul,norm_pow,hz,one_pow,mul_one,Complex.norm_real,Real.norm_eq_abs]
          exact hpt j
        _ ≤ (T:ℝ)*((1/4:ℝ)^k * (6*(q:ℝ))*(V/(T:ℝ)^l)) := by
          rw [sum_const,card_range,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le T h) (by positivity)
        _ = _ := by ring
  have e := prodEst (T-h) z hz hz1 F W ((T:ℝ)*(6*(q:ℝ))*V) (by positivity)
    ((T:ℝ)*(6*(q:ℝ))*(V/(T:ℝ)^d)) (by positivity) q d (by
      intro k l kl hl r hr'
      refine (est k l r (by omega) hl hr' (by omega)).trans ?_
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (div_le_self hv.le (one_le_pow₀ (by linarith))) (by positivity)) (by positivity)) (by
      intro hd r hr' k hk
      exact est k d r hk le_rfl hr' hd) (by
      intro j hj
      have hj' : (j:ℝ) ≤ q := by exact_mod_cast hj.le
      constructor
      · apply left; linarith
      · apply right
        rw [Nat.cast_sub hh.le]
        linarith [Nat.cast_nonneg (α:=ℝ) j])
  refine e.trans ?_
  have h1 : (1/2:ℝ)^q * q * (T:ℝ)^D ≤ 2000000^D * R := by
    calc
      _ ≤ (1/2:ℝ)^q * q * (2000000*(q:ℝ))^D := by gcongr
      _ = 2000000^D*((q:ℝ)^(D+1)*(1/2:ℝ)^q) := by rw [mul_pow,pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hg (by positivity)
  have h2 : (q:ℝ)/T ≤ 1 := (div_le_one ht0).mpr (by linarith)
  calc
    _ = (T:ℝ)*(4^d*6*V*(((1/2:ℝ)^q*q*(T:ℝ)^D)+q/(T:ℝ))/(T:ℝ)^D) := by
      dsimp only [d]; rw [pow_succ (T:ℝ)]; field_simp
    _ ≤ _ := by gcongr

end GMlocal
theorem Conjectures.TriangleLogSaving.Gm01 : (open scoped Classical in
let ρ := fun y : ℝ => (1/2:ℂ)+(y:ℂ)*Complex.I
let e := fun x : ℝ => Complex.exp (Complex.I * (x:ℂ))
let K := fun (t y z : ℝ) => Complex.Gamma (ρ y)*Complex.Gamma (ρ z)*
 e ((y+z)*t)/Complex.Gamma (1+ρ y+ρ z)
let Q := fun (T : ℕ) (a : ℕ → ℝ) =>
 ∑ j ∈ Finset.range T, ∑ k ∈ Finset.range T,
 (a j:ℂ)*a k*K (3*Real.log T) ((T:ℝ)+j) ((T:ℝ)+k)
let M := fun (T : ℕ) (a : ℕ → ℝ) (h : ℕ) (p : Polynomial ℝ) =>
 (∑ j ∈ Finset.range (T-h), p.eval ((2*(j:ℝ)+h)/(2*T))*a j*a (j+h))/(T:ℝ)
∃ c α : ℝ, 0 < c ∧ 0 < α ∧ α < 1 ∧
∃ t : ℕ → ℕ, StrictMono t ∧ ∃ a b : ℕ → ℕ → ℝ,
(∀ i, 100 ≤ t i ∧ (∀ j < t i, |a i j| ≤ 1 ∧ |b i j| ≤ 1) ∧
 c ≤ ‖Q (t i) (a i)-Q (t i) (b i)‖) ∧
∀ D : ℕ, 1 ≤ D → ∃ C : ℝ, 0 < C ∧ ∀ i : ℕ,
let T := t i
∀ h : ℕ, h < T → ∀ p : Polynomial ℝ, p.natDegree ≤ ⌊α*T⌋₊ →
 (∀ x ∈ Set.Icc (0:ℝ) 1, |p.eval x| ≤ 1) →
 |M T (a i) h p - M T (b i) h p| ≤ C*(T:ℝ)^(-(D:ℝ))) := by
  intro ρ e ker Q M
  obtain ⟨M1, hM1_nn, hM1_bd⟩ := ψ_iteratedDeriv_bound 1
  set K0 : ℝ := max 1000 (10 ^ 8 * (M1 + 1) ^ 2)
  have hK0_lo : 1000 ≤ K0 := le_max_left _ _
  have hK0_M1 : 10 ^ 8 * (M1 + 1) ^ 2 ≤ K0 := le_max_right _ _
  -- Choose shift N0 so that Tseq N0 dominates both 10^10 * K0^3 and 10^8 * (M1 + 15000)^2
  set T_thresh : ℕ := ⌈max (10 ^ 10 * K0 ^ 3) (10 ^ 8 * (M1 + 15000) ^ 2)⌉₊
  -- Since Tseq is StrictMono, Tseq T_thresh >= T_thresh
  have hTseq_id : ∀ n : ℕ, n ≤ Tseq n := Tseq_strictMono.id_le
  set t : ℕ → ℕ := fun i => Tseq (i + T_thresh)
  have ht_mono : StrictMono t := fun i j hij => Tseq_strictMono (by omega)
  let a : ℕ → ℕ → ℝ := fun i j =>
    ψ ((j : ℝ) / (t i : ℝ)) * Real.cos ((3 * Real.log (t i : ℝ) - Real.log 2) * (j : ℝ))
  let b : ℕ → ℕ → ℝ := fun i j =>
    ψ ((j : ℝ) / (t i : ℝ)) * Real.sin ((3 * Real.log (t i : ℝ) - Real.log 2) * (j : ℝ))
  refine ⟨1 / 10 ^ 6, 1/1000000, by norm_num, by norm_num, by norm_num, t, ht_mono, a, b, ?_, ?_⟩
  · -- Part 1: 100 <= t i, |a|, |b| <= 1, and 1 / 10^6 <= ‖V (t i) (a i) - V (t i) (b i)‖
    intro i
    have hT_big : (10 : ℝ) ^ 20 ≤ (t i : ℝ) := Tseq_ge (i + T_thresh)
    have hTpos : (0 : ℝ) < (t i : ℝ) := by linarith only [hT_big, (by norm_num : (0 : ℝ) < (10 : ℝ) ^ 20)]
    have hT100 : 100 ≤ t i := by
      have : (100 : ℝ) ≤ (t i : ℝ) := by linarith only [hT_big, (by norm_num : (100 : ℝ) ≤ (10 : ℝ) ^ 20)]
      exact_mod_cast this
    have hT_ge_thresh : max (10 ^ 10 * K0 ^ 3) (10 ^ 8 * (M1 + 15000) ^ 2) ≤ (t i : ℝ) := by
      have h1 : (T_thresh : ℝ) ≤ (t i : ℝ) := by
        have hnat : T_thresh ≤ t i := (Nat.le_add_left T_thresh i).trans (hTseq_id (i + T_thresh))
        exact_mod_cast hnat
      exact (Nat.le_ceil _).trans h1
    have hT_K0 : 10 ^ 10 * K0 ^ 3 ≤ (t i : ℝ) := (le_max_left _ _).trans hT_ge_thresh
    have hT_M1 : 10 ^ 8 * (M1 + 15000) ^ 2 ≤ (t i : ℝ) := (le_max_right _ _).trans hT_ge_thresh
    refine ⟨hT100, fun j _ => ⟨?_, ?_⟩, ?_⟩
    · dsimp only [a]; rw [abs_mul, abs_of_nonneg (ψ_nonneg ((j : ℝ) / (t i : ℝ)))]
      have hm := mul_le_mul (ψ_le_one ((j : ℝ) / (t i : ℝ)))
        (Real.abs_cos_le_one ((3 * Real.log (t i : ℝ) - Real.log 2) * (j : ℝ))) (abs_nonneg _) (by norm_num)
      linarith only [hm]
    · dsimp only [b]; rw [abs_mul, abs_of_nonneg (ψ_nonneg ((j : ℝ) / (t i : ℝ)))]
      have hm := mul_le_mul (ψ_le_one ((j : ℝ) / (t i : ℝ)))
        (Real.abs_sin_le_one ((3 * Real.log (t i : ℝ) - Real.log 2) * (j : ℝ))) (abs_nonneg _) (by norm_num)
      linarith only [hm]
    · let V := fun (T : ℕ) (f : ℕ → ℝ) =>
        ∑ j ∈ Finset.range T, ∑ k ∈ Finset.range T,
          (f j:ℂ)*f k*ker (Real.log ((T:ℝ)^3)) ((T:ℝ)+j) ((T:ℝ)+k)
      have hV (f : ℕ → ℝ) : Q (t i) f = V (t i) f := by
        simp only [Q,V,Real.log_pow,Nat.cast_ofNat]
      rw [hV,hV]
      set T : ℕ := t i
      set ω : ℝ := 3 * Real.log (T : ℝ) - Real.log 2
      set w_neg : ℕ → ℂ := fun j => (ψ ((j : ℝ) / (T : ℝ)) : ℂ) * E (-(ω * (j : ℝ)))
      set w_pos : ℕ → ℂ := fun j => (ψ ((j : ℝ) / (T : ℝ)) : ℂ) * E (ω * (j : ℝ))
      -- Exact decomposition (a j)*(a k) - (b j)*(b k) = (1/2) * (w_neg j * w_neg k + w_pos j * w_pos k)
      have hab_decomp : ∀ j k : ℕ,
          ((a i j : ℝ) : ℂ) * ((a i k : ℝ) : ℂ) - ((b i j : ℝ) : ℂ) * ((b i k : ℝ) : ℂ) =
          (1 / 2 : ℂ) * (w_neg j * w_neg k + w_pos j * w_pos k) := by
        intro j k
        have hreal : a i j * a i k - b i j * b i k =
            ψ ((j : ℝ) / (T : ℝ)) * ψ ((k : ℝ) / (T : ℝ)) * Real.cos (ω * (j : ℝ) + ω * (k : ℝ)) := by
          have ha_j : a i j = ψ ((j : ℝ) / (T : ℝ)) * Real.cos (ω * (j : ℝ)) := rfl
          have ha_k : a i k = ψ ((k : ℝ) / (T : ℝ)) * Real.cos (ω * (k : ℝ)) := rfl
          have hb_j : b i j = ψ ((j : ℝ) / (T : ℝ)) * Real.sin (ω * (j : ℝ)) := rfl
          have hb_k : b i k = ψ ((k : ℝ) / (T : ℝ)) * Real.sin (ω * (k : ℝ)) := rfl
          rw [ha_j, ha_k, hb_j, hb_k, Real.cos_add]; ring
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, hreal,
          Complex.ofReal_mul, Complex.ofReal_mul]
        have hcs : ((Real.cos (ω * (j : ℝ) + ω * (k : ℝ)) : ℝ) : ℂ) =
            (E (ω * (j : ℝ) + ω * (k : ℝ)) + E (-(ω * (j : ℝ) + ω * (k : ℝ)))) / 2 := by
          unfold E
          have h1 : Complex.exp (Complex.I * ((ω * (j : ℝ) + ω * (k : ℝ) : ℝ) : ℂ)) =
              Complex.exp (((ω * (j : ℝ) + ω * (k : ℝ) : ℝ) : ℂ) * Complex.I) := by congr 1; ring
          have h2 : Complex.exp (Complex.I * ((-(ω * (j : ℝ) + ω * (k : ℝ)) : ℝ) : ℂ)) =
              Complex.exp (-((ω * (j : ℝ) + ω * (k : ℝ) : ℝ) : ℂ) * Complex.I) := by
            congr 1; push_cast; ring
          rw [Complex.ofReal_cos, Complex.cos, h1, h2]
        rw [hcs, E_add, show -(ω * (j : ℝ) + ω * (k : ℝ)) = -(ω * (j : ℝ)) + -(ω * (k : ℝ)) by ring, E_add]
        dsimp only [w_neg, w_pos]; ring
      have hV_eq :
          (∑ j ∈ Finset.range T, ∑ k ∈ Finset.range T, ((a i j : ℝ) : ℂ) * ((a i k : ℝ) : ℂ) * K ((T : ℝ) ^ 3) ((T : ℝ) + j) ((T : ℝ) + k)) -
          (∑ j ∈ Finset.range T, ∑ k ∈ Finset.range T, ((b i j : ℝ) : ℂ) * ((b i k : ℝ) : ℂ) * K ((T : ℝ) ^ 3) ((T : ℝ) + j) ((T : ℝ) + k)) =
          (1 / 2 : ℂ) * (midTermW T 0 w_neg +
            ((∑ j ∈ Finset.range T, ∑ k ∈ Finset.range T, w_neg j * w_neg k * K_mid T ((T : ℝ) + j) ((T : ℝ) + k)) - midTermW T 0 w_neg) +
            (∑ j ∈ Finset.range T, ∑ k ∈ Finset.range T, w_pos j * w_pos k * K_mid T ((T : ℝ) + j) ((T : ℝ) + k)) +
            (∑ j ∈ Finset.range T, ∑ k ∈ Finset.range T, (w_neg j * w_neg k + w_pos j * w_pos k) * K_tail T ((T : ℝ) + j) ((T : ℝ) + k))) := by
        rw [← Finset.sum_sub_distrib]
        have h1 : (∑ j ∈ Finset.range T, ((∑ k ∈ Finset.range T, ((a i j : ℝ) : ℂ) * ((a i k : ℝ) : ℂ) * K ((T : ℝ) ^ 3) ((T : ℝ) + j) ((T : ℝ) + k)) -
              (∑ k ∈ Finset.range T, ((b i j : ℝ) : ℂ) * ((b i k : ℝ) : ℂ) * K ((T : ℝ) ^ 3) ((T : ℝ) + j) ((T : ℝ) + k)))) =
            (1 / 2 : ℂ) * ∑ j ∈ Finset.range T, ∑ k ∈ Finset.range T,
              (w_neg j * w_neg k + w_pos j * w_pos k) * (K_tail T ((T : ℝ) + j) ((T : ℝ) + k) + K_mid T ((T : ℝ) + j) ((T : ℝ) + k)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← sub_mul, hab_decomp j k, K_eq_tail_add_mid hT100]; ring
        rw [h1]; congr 1
        simp_rw [mul_add, Finset.sum_add_distrib, add_mul, Finset.sum_add_distrib]
        ring
      change 1 / 10 ^ 6 ≤ ‖(∑ j ∈ Finset.range T, ∑ k ∈ Finset.range T, ((a i j : ℝ) : ℂ) * ((a i k : ℝ) : ℂ) * K ((T : ℝ) ^ 3) ((T : ℝ) + j) ((T : ℝ) + k)) -
          (∑ j ∈ Finset.range T, ∑ k ∈ Finset.range T, ((b i j : ℝ) : ℂ) * ((b i k : ℝ) : ℂ) * K ((T : ℝ) ^ 3) ((T : ℝ) + j) ((T : ℝ) + k))‖
      rw [hV_eq, norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
      have hm0 := resonant_m0_lower hT_big hM1_nn hM1_bd hK0_lo hK0_M1 hT_K0
      have hm1 := resonant_mge1_bound hT100 hT_big
      have hpos := antiresonant_mid_bound (i + T_thresh) hM1_nn hM1_bd
      have hpos_small : 4 * (M1 + 15000) ^ 2 / (T : ℝ) ≤ 1 / 10 ^ 6 := by
        rw [div_le_iff₀ hTpos]
        have h1 : (4 : ℝ) * (M1 + 15000) ^ 2 ≤ (1 / 10 ^ 6 : ℝ) * (10 ^ 8 * (M1 + 15000) ^ 2) := by
          have hnn : 0 ≤ (M1 + 15000) ^ 2 := sq_nonneg _; linarith only [hnn]
        have h2 := mul_le_mul_of_nonneg_left hT_M1 (by positivity : 0 ≤ (1 / 10 ^ 6 : ℝ))
        linarith only [h1, h2]
      have htail_bd : ‖∑ j ∈ Finset.range T, ∑ k ∈ Finset.range T,
          (w_neg j * w_neg k + w_pos j * w_pos k) * K_tail T ((T : ℝ) + j) ((T : ℝ) + k)‖ ≤ 1 / 10 ^ 6 := by
        have hjk : ∀ j ∈ Finset.range T, ∀ k ∈ Finset.range T,
            ‖(w_neg j * w_neg k + w_pos j * w_pos k) * K_tail T ((T : ℝ) + j) ((T : ℝ) + k)‖ ≤
            24000 / (T : ℝ) ^ 3 := by
          intro j hj k hk
          rw [norm_mul]
          have hw1 : ‖w_neg j * w_neg k + w_pos j * w_pos k‖ ≤ 2 := by
            have hwn : ∀ n : ℕ, ‖w_neg n‖ ≤ 1 := fun n => by
              dsimp only [w_neg]; rw [norm_mul, norm_E, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ψ_nonneg _)]; exact ψ_le_one _
            have hwp : ∀ n : ℕ, ‖w_pos n‖ ≤ 1 := fun n => by
              dsimp only [w_pos]; rw [norm_mul, norm_E, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ψ_nonneg _)]; exact ψ_le_one _
            refine (norm_add_le _ _).trans ?_
            have ha : ‖w_neg j * w_neg k‖ ≤ 1 := by
              rw [norm_mul]
              have h := mul_le_mul (hwn j) (hwn k) (norm_nonneg _) (by norm_num)
              linarith only [h]
            have hb : ‖w_pos j * w_pos k‖ ≤ 1 := by
              rw [norm_mul]
              have h := mul_le_mul (hwp j) (hwp k) (norm_nonneg _) (by norm_num)
              linarith only [h]
            linarith only [ha, hb]
          have hj_m : (T : ℝ) + (j : ℝ) ∈ Set.Ico (T : ℝ) (2 * T) :=
            ⟨by linarith only [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)],
             by have hlt : (j : ℝ) < (T : ℝ) := by exact_mod_cast Finset.mem_range.mp hj
                linarith only [hlt]⟩
          have hk_m : (T : ℝ) + (k : ℝ) ∈ Set.Ico (T : ℝ) (2 * T) :=
            ⟨by linarith only [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)],
             by have hlt : (k : ℝ) < (T : ℝ) := by exact_mod_cast Finset.mem_range.mp hk
                linarith only [hlt]⟩
          have hkt := K_tail_le hT100 hj_m hk_m
          have hm := mul_le_mul hw1 hkt (norm_nonneg _) (by norm_num)
          linarith only [hm, show (2 : ℝ) * (12000 / (T : ℝ) ^ 3) = 24000 / (T : ℝ) ^ 3 by ring]
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j hj => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun k hk => hjk j hj k hk)).trans ?_)
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have heq : (T : ℝ) * ((T : ℝ) * (24000 / (T : ℝ) ^ 3)) = 24000 / (T : ℝ) := by field_simp [hTpos.ne']
        rw [heq, div_le_iff₀ hTpos]
        linarith only [hT_big, (by norm_num : (24000 : ℝ) ≤ (1 / 10 ^ 6 : ℝ) * (10 : ℝ) ^ 20)]
      set E1 := (∑ j ∈ Finset.range T, ∑ k ∈ Finset.range T, w_neg j * w_neg k * K_mid T ((T : ℝ) + j) ((T : ℝ) + k)) - midTermW T 0 w_neg
      set E2 := ∑ j ∈ Finset.range T, ∑ k ∈ Finset.range T, w_pos j * w_pos k * K_mid T ((T : ℝ) + j) ((T : ℝ) + k)
      set E3 := ∑ j ∈ Finset.range T, ∑ k ∈ Finset.range T, (w_neg j * w_neg k + w_pos j * w_pos k) * K_tail T ((T : ℝ) + j) ((T : ℝ) + k)
      have htri := norm_sub_norm_le (midTermW T 0 w_neg) (-(E1 + E2 + E3))
      rw [sub_neg_eq_add, norm_neg] at htri
      have hE_sum : ‖E1 + E2 + E3‖ ≤ 3 / 10 ^ 6 := by
        have h1 := norm_add_le (E1 + E2) E3
        have h2 := norm_add_le E1 E2
        linarith only [h1, h2, hm1, hpos, hpos_small, htail_bd]
      have hrew : midTermW T 0 w_neg + E1 + E2 + E3 = midTermW T 0 w_neg + (E1 + E2 + E3) := by ring
      rw [hrew]
      linarith only [htri, hm0, hE_sum]
  · intro D hD
    obtain ⟨C₀,hC₀,H⟩ := GMlocal.weighted D
    refine ⟨C₀,hC₀,?_⟩
    intro i T h hh p hp hb
    have hT_big : (10:ℝ)^20 ≤ (T:ℝ) := Tseq_ge (i+T_thresh)
    have hTpos : (0:ℝ) < T := by linarith only [hT_big]
    have hT : 1000000 ≤ T := by exact_mod_cast (show (1000000:ℝ) ≤ T by linarith only [hT_big])
    let ω := 3 * Real.log (T : ℝ) - Real.log 2
    let g := fun x : ℝ => p.eval ((2*x+h)/(2*T)) * (ψ (x/T)*ψ ((x+h)/T))
    have hdiff_eq :
        M T (a i) h p - M T (b i) h p =
        (E (ω * (h : ℝ)) * ∑ j ∈ Finset.range (T - h), (g (j : ℝ) : ℂ) * (E (2 * ω)) ^ j).re / (T : ℝ) := by
      dsimp only [M]
      rw [← sub_div, ← Finset.sum_sub_distrib]
      congr 1
      rw [Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hcos_add : Real.cos (ω * (j : ℝ)) * Real.cos (ω * ((j + h : ℕ) : ℝ)) -
          Real.sin (ω * (j : ℝ)) * Real.sin (ω * ((j + h : ℕ) : ℝ)) =
          Real.cos (ω * (h : ℝ) + (j : ℝ) * (2 * ω)) := by
        rw [← Real.cos_add]; congr 1; push_cast; ring
      have hEre : (E (ω * (h : ℝ)) * ((g (j : ℝ) : ℂ) * (E (2 * ω)) ^ j)).re =
          g (j : ℝ) * Real.cos (ω * (h : ℝ) + (j : ℝ) * (2 * ω)) := by
        have hpow : (E (2 * ω)) ^ j = E ((j : ℝ) * (2 * ω)) := by
          unfold E; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
        rw [hpow, show E (ω * (h : ℝ)) * ((g (j : ℝ) : ℂ) * E ((j : ℝ) * (2 * ω))) =
            (g (j : ℝ) : ℂ) * (E (ω * (h : ℝ)) * E ((j : ℝ) * (2 * ω))) by ring,
            ← E_add, Complex.re_ofReal_mul]
        congr 1; unfold E; rw [mul_comm, Complex.exp_ofReal_mul_I_re]
      rw [hEre]
      have ha_j : a i j = ψ ((j : ℝ) / (T : ℝ)) * Real.cos (ω * (j : ℝ)) := rfl
      have ha_jh : a i (j + h) = ψ (((j + h : ℕ) : ℝ) / (T : ℝ)) * Real.cos (ω * ((j + h : ℕ) : ℝ)) := rfl
      have hb_j : b i j = ψ ((j : ℝ) / (T : ℝ)) * Real.sin (ω * (j : ℝ)) := rfl
      have hb_jh : b i (j + h) = ψ (((j + h : ℕ) : ℝ) / (T : ℝ)) * Real.sin (ω * ((j + h : ℕ) : ℝ)) := rfl
      rw [ha_j, ha_jh, hb_j, hb_jh]
      dsimp only [g]
      rw [show ((j + h : ℕ) : ℝ) = (j : ℝ) + (h : ℝ) by push_cast; rfl] at hcos_add ⊢
      linear_combination (p.eval ((2 * (j : ℝ) + (h : ℝ)) / (2 * (T : ℝ)))) * ψ ((j : ℝ) / (T : ℝ)) * ψ (((j : ℝ) + (h : ℝ)) / (T : ℝ)) * hcos_add
    rw [hdiff_eq, abs_div, abs_of_pos hTpos]
    have hre_le : |(E (ω * (h : ℝ)) * ∑ j ∈ Finset.range (T - h), (g (j : ℝ) : ℂ) * (E (2 * ω)) ^ j).re| ≤
        ‖∑ j ∈ Finset.range (T - h), (g (j : ℝ) : ℂ) * (E (2 * ω)) ^ j‖ := by
      have h := Complex.abs_re_le_norm (E (ω * (h : ℝ)) * ∑ j ∈ Finset.range (T - h), (g (j : ℝ) : ℂ) * (E (2 * ω)) ^ j)
      rwa [norm_mul, norm_E, one_mul] at h
    have h1mz : 1 ≤ ‖(1 : ℂ) - E (2 * ω)‖ := by
      have h := norm_one_sub_E_two_omega_ge (i + T_thresh) (θ := 0) (by norm_num) (by norm_num)
      simpa only [add_zero] using h
    have he := H T h hT hh p hp hb (E (2*ω)) (norm_E _) h1mz
    rw [Real.rpow_neg (by positivity),Real.rpow_natCast,← div_eq_mul_inv]
    refine (div_le_div_of_nonneg_right hre_le hTpos.le).trans ?_
    rw [div_le_iff₀ hTpos,mul_comm (C₀/(T:ℝ)^D)]
    exact he

