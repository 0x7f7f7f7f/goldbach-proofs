import Mathlib
import Conjectures.CenterManuscripts.HqqDenominatorGuard.LocalCorrections
import Conjectures.CenterManuscripts.HqqDenominatorGuard.PrimePairs

section
namespace HqqTwin.Lift

open Finset

/-- A difference of entries of the first difference set. -/
def Gap (D : Finset ℤ) (x : ℤ) : Prop := ∃ a ∈ D, ∃ b ∈ D, a - b = x

private lemma orient {m : ℕ} {D : Finset ℤ} {i j : ℕ} {x y : Fin m → ℤ}
    (v : Fin m → ℤ) (hi : i < j) (hx : ∀ t, x t ∈ D) (hy : ∀ t, y t ∈ D)
    (he : ∀ t, x t + i * v t = y t + j * v t) :
    ∀ t, Gap D ((↑(j-i) : ℤ) * v t) := by
  intro t
  refine ⟨x t, hx t, y t, hy t, ?_⟩
  rw [Nat.cast_sub hi.le, sub_mul]
  linarith [he t]

/-- If the shifts fit in a box of side 6N, two copies of the Cartesian
power meet. The same multiplier is obtained in every coordinate. -/
lemma collide {N K m : ℕ} {D : Finset ℤ} (hN : 0 < N)
    (hD : ∀ x ∈ D, |x| ≤ 2 * (N : ℤ)) (hK : N ≤ K * D.card)
    (v : Fin m → ℤ) (hv : ∀ t, ((7*K)^m : ℕ) * |v t| ≤ (N : ℤ)) :
    ∃ h : ℕ, 0 < h ∧ h ≤ (7*K)^m ∧ ∀ t, Gap D ((h : ℤ) * v t) := by
  classical
  let B := (7*K)^m
  let A := Fintype.piFinset (fun _ : Fin m => D)
  let I := Finset.Icc (-3*(N:ℤ)) (3*(N:ℤ))
  let box := Fintype.piFinset (fun _ : Fin m => I)
  let source := Finset.range (B+1) ×ˢ A
  let shift (z : ℕ × (Fin m → ℤ)) := fun t => z.2 t + (z.1 : ℤ) * v t
  have hc : I.card ≤ 7*K*D.card := by
    have h : I.card ≤ 7*N := by
      dsimp only [I]
      rw [Int.card_Icc]
      omega
    exact h.trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hK)
  have hpos : 0 < D.card := Nat.pos_of_ne_zero fun he => by simp [he] at hK; omega
  have hsize : box.card < source.card := by
    dsimp only [source, box, A, B]
    rw [card_product, card_range, Fintype.card_piFinset_const, Fintype.card_piFinset_const]
    calc
      _ ≤ (7*K*D.card)^m := Nat.pow_le_pow_left hc _
      _ < _ := by rw [mul_pow (7*K) D.card, add_mul, one_mul]; exact Nat.lt_add_of_pos_right (pow_pos hpos _)
  have hmaps : Set.MapsTo shift (↑source) (↑box) := by
    rintro ⟨i,x⟩ hz
    obtain ⟨hi,hx⟩ := Finset.mem_product.mp hz
    have hi' : i ≤ (7*K)^m := Nat.le_of_lt_succ (mem_range.mp hi)
    apply Fintype.mem_piFinset.mpr
    intro t
    have hshift : |(i : ℤ) * v t| ≤ (N : ℤ) := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
      exact (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hi') (abs_nonneg _)).trans (hv t)
    have hsum := (abs_add_le (x t) ((i:ℤ) * v t)).trans
      (add_le_add (hD _ (Fintype.mem_piFinset.mp hx t)) hshift)
    change x t + (i : ℤ) * v t ∈ I
    dsimp only [I]
    rw [mem_Icc]
    have hb := abs_le.mp hsum
    omega
  obtain ⟨⟨i,x⟩,hi,⟨j,y⟩,hj,hne,he⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hsize hmaps
  obtain ⟨hi,hx⟩ := mem_product.mp hi
  obtain ⟨hj,hy⟩ := mem_product.mp hj
  have hi' : i ≤ (7*K)^m := Nat.le_of_lt_succ (mem_range.mp hi)
  have hj' : j ≤ (7*K)^m := Nat.le_of_lt_succ (mem_range.mp hj)
  have he' : ∀ t, x t + (i:ℤ) * v t = y t + (j:ℤ) * v t := congrFun he
  have hx' := Fintype.mem_piFinset.mp hx
  have hy' := Fintype.mem_piFinset.mp hy
  rcases lt_trichotomy i j with hij | hij | hij
  · exact ⟨j-i, by omega, by omega, orient v hij hx' hy' he'⟩
  · subst j
    have hxy : x = y := funext fun t => add_right_cancel (he' t)
    exact (hne (by rw [hxy])).elim
  · exact ⟨i-j, by omega, by omega, orient v hij hy' hx' (fun t => (he' t).symm)⟩

def step (K : ℕ) : ℕ := (7*K).factorial * ((7*K)^(7*K)).factorial

def loss (K : ℕ) : ℕ := (7*K)^(7*K) * (7*K).factorial

lemma step_pos (K : ℕ) : 0 < step K :=
  Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)

lemma loss_pos {K : ℕ} (hK : 0 < K) : 0 < loss K := by
  unfold loss
  exact Nat.mul_pos (pow_pos (by omega) _) (Nat.factorial_pos _)

/-- Two applications of the box argument give the same step at every scale. -/
lemma product_gaps {K N : ℕ} {D : Finset ℤ}
    (hN : 0 < N) (hbig : 7*K*((7*K)^(7*K)).factorial ≤ N)
    (hD : ∀ x ∈ D, |x| ≤ 2 * (N : ℤ)) (hK : N ≤ K * D.card)
    (n : ℤ) (hn : (loss K : ℤ) * |n| ≤ N) :
    ∃ x y : ℤ, Gap D x ∧ Gap D y ∧ x*y = (step K : ℤ)*n := by
  let J := 7*K
  let L := J.factorial
  let T := J^J
  let v := fun i : Fin J => (↑(L/(i.val+1)) : ℤ) * n
  have hv (i : Fin J) : (↑((7*K)^J) : ℤ) * |v i| ≤ N := by
    dsimp only [v]
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _), ← mul_assoc, ← Nat.cast_mul]
    have hle : (7*K)^J * (L/(i.val+1)) ≤ loss K := Nat.mul_le_mul_left _ (Nat.div_le_self _ _)
    exact (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hle) (abs_nonneg _)).trans hn
  obtain ⟨h,hpos,hbound,hg⟩ := collide hN hD hK v hv
  have hv' (_i : Fin 1) : (↑((7*K)^1 : ℕ) : ℤ) * |(↑(T.factorial/h) : ℤ)| ≤ N := by
    rw [pow_one, abs_of_nonneg (Int.natCast_nonneg _), ← Nat.cast_mul]
    exact Int.ofNat_le.mpr ((Nat.mul_le_mul_left _ (Nat.div_le_self _ _)).trans hbig)
  obtain ⟨j,jpos,jbound,jg⟩ := collide hN hD hK (fun _ : Fin 1 => (↑(T.factorial/h) : ℤ)) hv'
  rw [pow_one] at jbound
  let i : Fin J := ⟨j-1, by change j ≤ J at jbound; omega⟩
  have hi : i.val + 1 = j := Nat.sub_add_cancel jpos
  have hL : j * (L/j) = L := Nat.mul_div_cancel' (Nat.dvd_factorial jpos jbound)
  have hT : h * (T.factorial/h) = T.factorial :=
    Nat.mul_div_cancel' (Nat.dvd_factorial hpos hbound)
  refine ⟨_,_,hg i,jg 0,?_⟩
  dsimp only [v]
  rw [hi]
  change _ = (↑(L*T.factorial) : ℤ)*n
  calc
    _ = (↑(j*(L/j)) : ℤ) * (↑(h*(T.factorial/h)) : ℤ) * n := by push_cast; ring
    _ = _ := by rw [hL,hT,Nat.cast_mul]

end HqqTwin.Lift
end

section
namespace HqqTwin.Lift

open Finset

variable {p a N : ℕ}

private lemma mesh (hp : 0 < p) (ha : 0 < a) :
    ∃ k M : ℕ, 0 < M ∧ M ≤ 3*p*a ∧ M + p*k^2 = a^2 := by
  have h : ∃ k : ℕ, a^2 ≤ p*k^2 :=
    ⟨a,Nat.le_mul_of_pos_left _ hp⟩
  have hf := Nat.find_spec h
  have hz : Nat.find h ≠ 0 := by
    intro he
    rw [he] at hf
    simp [ha.ne'] at hf
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hz
  have hlo : p*k^2 < a^2 := lt_of_not_ge (Nat.find_min h (show k < Nat.find h by omega))
  have hka : k < a := by
    by_contra! hab
    exact (hlo.not_ge ((Nat.pow_le_pow_left hab 2).trans (Nat.le_mul_of_pos_left _ hp)))
  rw [hk] at hf
  refine ⟨k,a^2-p*k^2,Nat.sub_pos_of_lt hlo,?_,Nat.sub_add_cancel hlo.le⟩
  have hu : p*(k+1)^2 ≤ 3*p*a + p*k^2 := by
    calc
      _ = p*(2*k+1) + p*k^2 := by ring
      _ ≤ p*(3*a) + p*k^2 := Nat.add_le_add_right (Nat.mul_le_mul_left p (by omega)) _
      _ = _ := by ring
  exact Nat.sub_le_iff_le_add.mpr (hf.trans hu)

lemma lambda_ratio (a k M : ℕ) (ha : 0 < a) (hM : 0 < M)
    (he : M + p*k^2 = a^2) :
    Lambda (p : ℚ) ((a:ℚ)^2/M) := by
  have ha' : (a : ℚ) ≠ 0 := by positivity
  have he' : (M:ℚ) + p*(k:ℚ)^2 = (a:ℚ)^2 := by exact_mod_cast he
  have hden : 1 - p*((k:ℚ)/a)^2 = (M:ℚ)/a^2 := by
    field_simp
    linarith
  refine ⟨(k:ℚ)/a,?_,?_⟩
  · rw [hden]; positivity
  · rw [hden, one_div, inv_div]

def differences (C : Finset ℤ) := (C ×ˢ C).image (fun z => z.1-z.2)

private lemma gap_delta {C : Finset ℤ} {x : ℤ}
    (hc : ∀ b ∈ C, |b| ≤ N ∧ Slopes (p : ℚ) ((b:ℚ)/a)) (hx : Gap (differences C) x) :
    Delta p ((x:ℚ)/a) := by
  obtain ⟨i,hi,j,hj,rfl⟩ := hx
  obtain ⟨⟨b,c⟩,hbc,rfl⟩ := mem_image.mp hi
  obtain ⟨⟨d,e⟩,hde,rfl⟩ := mem_image.mp hj
  obtain ⟨hb,hc'⟩ := mem_product.mp hbc
  obtain ⟨hd,he⟩ := mem_product.mp hde
  refine ⟨_,_,_,_,(hc b hb).2,(hc c hc').2,(hc d hd).2,(hc e he).2,?_⟩
  simp only [Int.cast_sub, sub_div]

/-- A band of multiples with a denominator at most linear in the row length. -/
def Band (p d H : ℕ) : Prop :=
  ∀ N₀ : ℕ, ∃ N M : ℕ, N₀ ≤ N ∧ 0 < M ∧ M ≤ 3*p*N ∧
    ∀ n : ℤ, (H:ℤ)*|n| ≤ N → Scale p ((p:ℚ)*d*n/M)

lemma band_of_rows (hp : 0 < p) (hr : Rows p) :
    ∃ d H : ℕ, 0 < d ∧ 0 < H ∧ Band p d H := by
  obtain ⟨K,hk,rows⟩ := hr
  refine ⟨step K,loss K,step_pos _,loss_pos hk,?_⟩
  intro N₀
  obtain ⟨N,a,C,hlarge,ha,haN,hc,hK⟩ := rows (N₀ + 7*K*((7*K)^(7*K)).factorial)
  have hN : 0 < N := ha.trans_le haN
  obtain ⟨k,M,hM,hbound,he⟩ := mesh hp ha
  refine ⟨N,M,by omega,hM,hbound.trans (Nat.mul_le_mul_left _ haN),?_⟩
  intro n hn
  have hD (x : ℤ) (hx : x ∈ differences C) : |x| ≤ 2 * (N:ℤ) := by
    obtain ⟨⟨u,v⟩,huv,rfl⟩ := mem_image.mp hx
    obtain ⟨hu,hv⟩ := mem_product.mp huv
    have h₁ := abs_le.mp (hc u hu).1
    have h₂ := abs_le.mp (hc v hv).1
    change |u-v| ≤ _
    rw [abs_le]
    omega
  obtain ⟨x,y,hx,hy,hxy⟩ := product_gaps (K := K) hN (by omega) hD hK n hn
  refine ⟨_,_,_,lambda_ratio a k M ha hM he,gap_delta hc hx,gap_delta hc hy,?_⟩
  have heq : (x:ℚ)*y = (step K : ℚ)*n := by exact_mod_cast hxy
  rw [mul_assoc (p:ℚ) (step K : ℚ), ← heq]
  field_simp

end HqqTwin.Lift
end

section
namespace HqqTwin.Lift

/-- Pick the first integer in a prescribed class strictly above the square root. -/
private lemma mesh_mod {b : ℕ} (hb : 0 < b) (x : ℤ) (c : ℕ) :
    ∃ T : ℕ, c < T ∧ T ≤ c+b ∧ (T:ℤ) ≡ x [ZMOD b] := by
  let u := x-((c:ℤ)+1)
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  have hlo := Int.emod_nonneg u hb'.ne'
  have hhi := Int.emod_lt_of_pos u hb'
  refine ⟨c+1+(u % b).toNat, by omega, by omega, ?_⟩
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, Int.toNat_of_nonneg hlo]
  exact ((Int.mod_modEq u b).add_left ((c:ℤ)+1)).trans
    (show (c:ℤ)+1+u ≡ x [ZMOD b] from by rw [show (c:ℤ)+1+u = x by unfold u; ring])

private lemma mesh_bound {T c b m : ℕ} (h₁ : c < T) (h₂ : T ≤ c+b)
    (h₃ : c^2 ≤ m) : T^2-m ≤ 2*b*T := by
  have hdiff : (T-c)*(T+c) ≤ b*(T+T) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hcast : ((T:ℤ)-c)*(T+c) ≤ (b:ℤ)*(T+T) := by
    rw [← Nat.cast_sub h₁.le]
    exact_mod_cast hdiff
  have hc : (c:ℤ)^2 ≤ m := by exact_mod_cast h₃
  apply Nat.sub_le_iff_le_add.mpr
  have hh : (T:ℤ)^2 ≤ 2*b*T+m := by nlinarith
  exact_mod_cast hh

private lemma ratio_denom {p b T S M : ℕ} (hs : Safe p b)
    (hT : (b:ℤ) ∣ (T:ℤ)^2-p)
    (hS : (S:ℤ) ≡ 1 [ZMOD b]) (he : M+p*S^2 = T^2) (hm : 0 < M) :
    b ∣ ((T:ℚ)^2/M).den := by
  have hc : b.Coprime (T^2) := by
    apply Nat.coprime_of_dvd
    intro q hq hqb hqt
    have hqt' : (q:ℤ) ∣ (T:ℤ)^2 := by exact_mod_cast hqt
    have hqb' : (q:ℤ) ∣ (b:ℤ) := by exact_mod_cast hqb
    have hqT := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hqt'
    have heq := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr (hqb'.trans hT)
    apply (hs q hq ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hqb')).2.1
    rwa [Int.cast_sub,hqT,Int.cast_natCast,zero_sub,neg_eq_zero] at heq
  have hM : (b:ℤ) ∣ (M:ℤ) := by
    have ht := (ZMod.intCast_zmod_eq_zero_iff_dvd _ b).mpr hT
    have hs' := (ZMod.intCast_eq_intCast_iff _ _ b).mpr hS
    have he' := congrArg (fun n : ℕ => (n : ZMod b)) he
    push_cast at ht hs' he'
    rw [hs',one_pow,mul_one] at he'
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_natCast]
    have hv : (M:ZMod b) + p = 0 + p := by rw [he',zero_add]; exact sub_eq_zero.mp ht
    exact add_right_cancel hv
  let l := (T:ℚ)^2/M
  have hrat : (l.num:ℚ) * M = (T:ℚ)^2 * l.den := by
    have h₁ := l.num_div_den
    change _ = (T:ℚ)^2/M at h₁
    exact (div_eq_div_iff (show (l.den:ℚ) ≠ 0 by positivity)
      (show (M:ℚ) ≠ 0 by positivity)).mp h₁
  have hi : l.num * M = ((↑(T^2:ℕ)):ℤ) * l.den := by exact_mod_cast hrat
  have hd : (b:ℤ) ∣ (l.den:ℤ) := by
    apply hc.isCoprime.dvd_of_dvd_mul_left
    rw [← hi]
    exact dvd_mul_of_dvd_right hM _
  exact_mod_cast hd

/-- The outer multiplier can be chosen before selecting a row, with both
a large archimedean value and any required split denominator. -/
lemma large_lambda {p b : ℕ} (hp : 0 < p) (hb : 0 < b) (hs : Safe p b)
    (L : ℕ) : ∃ l : ℚ, Lambda p l ∧ (L:ℚ) < l ∧ b ∣ l.den := by
  obtain ⟨x,hx⟩ := sqrt_mod p b hb.ne' hs
  let S := 2*L*b+1
  let c := Nat.sqrt (p*S^2)
  obtain ⟨T,hlo,hhi,ht⟩ := mesh_mod hb x c
  have hsle : S ≤ c := Nat.le_sqrt'.mpr (Nat.le_mul_of_pos_left _ hp)
  have htpos : 0 < T := by omega
  have hpos : p*S^2 < T^2 := Nat.sqrt_lt'.mp hlo
  let M := T^2-p*S^2
  have hm : 0 < M := Nat.sub_pos_of_lt hpos
  have he : M + p*S^2 = T^2 := Nat.sub_add_cancel hpos.le
  have hM : M ≤ 2*b*T := mesh_bound hlo hhi (Nat.sqrt_le' _)
  have hlarge : L*M < T^2 := calc
    _ ≤ L*(2*b*T) := Nat.mul_le_mul_left L hM
    _ = (2*L*b)*T := by ring
    _ < T*T := Nat.mul_lt_mul_of_pos_right (by unfold S at hsle; omega) htpos
    _ = _ := (pow_two _).symm
  refine ⟨_,lambda_ratio T S M htpos hm he,?_,ratio_denom hs ?_ ?_ he hm⟩
  · rw [lt_div_iff₀ (by positivity)]
    exact_mod_cast hlarge
  · exact ((ht.pow 2).sub_right _).dvd_iff.mpr hx
  · rw [Int.modEq_iff_dvd]
    refine ⟨-(2*(L:ℤ)),?_⟩
    unfold S
    push_cast
    ring

end HqqTwin.Lift
end

section
namespace HqqTwin.Lift

/-- Solve the integer linear equation, reducing the coefficient of 1
modulo the positive numerator of the multiplier. -/
private lemma represent {l z : ℚ} (hl : 0 < l) (hd : z.den ∣ l.den) (M : ℕ) :
    ∃ u v : ℤ, |u| ≤ l.num ∧ (M:ℚ)*z = u + l*v := by
  have hpos := Rat.num_pos.mpr hl
  obtain ⟨t,ht⟩ := hd
  let c : ℤ := M * z.num * t
  have hc : (M:ℚ)*z*l.den = c := by
    rw [ht,Nat.cast_mul,← mul_assoc,mul_assoc (M:ℚ),Rat.mul_den_eq_num]
    simp [c]
  obtain ⟨x,y,hxy⟩ := l.isCoprime_num_den
  let u := (y*c) % l.num
  let v := x*c + (l.den:ℤ)*(y*c/l.num)
  have he : u*l.den + l.num*v = c := by
    unfold u v
    have hmod := Int.emod_add_mul_ediv (y*c) l.num
    linear_combination (l.den:ℤ) * hmod + c * hxy
  refine ⟨u,v,?_,?_⟩
  · rw [abs_of_nonneg (Int.emod_nonneg _ hpos.ne')]
    exact (Int.emod_lt_of_pos _ hpos).le
  · apply mul_right_cancel₀ (show (l.den:ℚ) ≠ 0 by positivity)
    rw [hc,add_mul,mul_right_comm l,Rat.mul_den_eq_num]
    exact_mod_cast he.symm

private lemma small_coefficients {N M H p : ℕ} {l z : ℚ}
    (hM : M ≤ 3*p*N) (hl : 3*(p:ℚ)*H*|z|+1 < l) (hd : z.den ∣ l.den)
    (hn : (H:ℤ)*l.num ≤ N) :
    ∃ u v : ℤ, (H:ℤ)*|u| ≤ N ∧ (H:ℤ)*|v| ≤ N ∧ (M:ℚ)*z = u + l*v := by
  have hpos : 0 < l := lt_trans (by positivity) hl
  obtain ⟨u,v,hu,he⟩ := represent hpos hd M
  have h₁ := (mul_le_mul_of_nonneg_left hu (Int.natCast_nonneg H)).trans hn
  refine ⟨u,v,h₁,?_,he⟩
  have h₂ : (H:ℚ)*|(u:ℚ)| ≤ N := by exact_mod_cast h₁
  have h₃ : (M:ℚ) ≤ 3*(p:ℚ)*N := by exact_mod_cast hM
  have hv : l*|(v:ℚ)| ≤ 3*(p:ℚ)*N*|z| + |(u:ℚ)| := by
    calc
      _ = |l*v| := by rw [abs_mul,abs_of_pos hpos]
      _ = |(M:ℚ)*z + (-u:ℚ)| := by rw [he]; ring_nf
      _ ≤ |(M:ℚ)*z| + |(-u:ℚ)| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_neg,abs_mul,abs_of_nonneg (Nat.cast_nonneg M)]
        exact add_le_add (mul_le_mul_of_nonneg_right h₃ (abs_nonneg _)) le_rfl
  have hv' : (H:ℚ)*|(v:ℚ)| ≤ N := by
    apply le_of_mul_le_mul_left _ hpos
    calc
      _ = (H:ℚ)*(l*|(v:ℚ)|) := by ring
      _ ≤ H*(3*(p:ℚ)*N*|z| + |(u:ℚ)|) :=
        mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _)
      _ ≤ (3*(p:ℚ)*H*|z|+1)*N := by linarith
      _ ≤ l*N := mul_le_mul_of_nonneg_right hl.le (Nat.cast_nonneg _)
  exact_mod_cast hv'

/-- Pick the multiplier first, then take a row long enough to absorb its
fixed numerator. This order of quantifiers permits arbitrary split denominators. -/
theorem scale_sum {p d H : ℕ} (hp : 0 < p) (hband : Band p d H)
    (z : ℚ) (hs : Safe p z.den) :
    ∃ U V l : ℚ, Scale p U ∧ Scale p V ∧ Lambda p l ∧
      (p:ℚ)*d*z = U+l*V := by
  obtain ⟨L,hL⟩ := exists_nat_gt (3*(p:ℚ)*H*|z|+1)
  obtain ⟨l,hl,hlt,hd⟩ := large_lambda hp z.den_pos hs L
  obtain ⟨N,M,hn,hM,hm,hrow⟩ := hband ((H:ℤ)*l.num).toNat
  obtain ⟨u,v,hu,hv,he⟩ := small_coefficients (H := H) hm (hL.trans hlt) hd (by omega)
  refine ⟨_,_,l,hrow u hu,hrow v hv,hl,?_⟩
  apply (mul_right_cancel₀ (show (M:ℚ) ≠ 0 by positivity))
  rw [add_mul, mul_assoc l, div_mul_cancel₀ _ (by positivity), div_mul_cancel₀ _ (by positivity)]
  linear_combination (p:ℚ)*d*he

end HqqTwin.Lift
end

section
namespace HqqTwin.Lift

private lemma safe_simple {p : ℕ} {u : ℤ} (hu : 2 ∣ u) :
    Safe p (den (p:ℤ) u) := by
  intro q hq h
  let _ : Fact q.Prime := ⟨hq⟩
  unfold den at h
  push_cast at h
  have hq2 : q ≠ 2 := by
    intro he
    subst q
    have h0 : (u : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd u 2).mpr (by simpa using hu)
    simp [h0] at h
  have hpq : (p:ZMod q) ≠ 0 := by intro he; simp [he] at h
  exact ⟨hq2,hpq,not_not.mp (fun hn => denom_ne hn (u:ZMod q) h)⟩

private lemma simple_int (p : ℕ) {u : ℤ} (hu : 2 ∣ u) :
    Simple p ((u:ℚ)/(↑(den (p:ℤ) u) : ℚ)) := by
  have hn : (↑(den (p:ℤ) u) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (safe_simple hu).ne_zero
  refine ⟨(u:ℚ),by simpa [den] using hn,by simp [den]⟩

private lemma safe_quotient {p : ℕ} {a b : ℤ} (hb : Safe p b) :
    Safe p ((a:ℚ)/b).den := by
  rw [Rat.intCast_div_eq_divInt]
  exact hb.of_dvd (Rat.den_dvd a b)

/-- Correct the two simple terms simultaneously at the nonsplit divisors of pd. -/
theorem simple_remainder {p d : ℕ} (hp : 0 < p) (hd : 0 < d) {A B : ℤ}
    (ha : 2 ∣ A) (hb : Safe p B) :
    ∃ a b z : ℚ, Simple p a ∧ Simple p b ∧ Safe p z.den ∧
      (A:ℚ)/B = a+b+p*d*z := by
  obtain ⟨x,y,s,hs,hr,h2⟩ := adjust ha hb (2*(p*d)) (by positivity)
  obtain ⟨hx,hy⟩ := h2 (by simp)
  have hdiv : (p:ℤ)*d ∣ s*residual (p:ℤ) A B x y := by
    exact dvd_trans (by push_cast; exact dvd_mul_left _ _) hr
  obtain ⟨k,hk⟩ := hdiv
  have dx : Safe p (den (p:ℤ) x) := safe_simple hx
  have dy : Safe p (den (p:ℤ) y) := safe_simple hy
  let e := s*B*den (p:ℤ) x*den (p:ℤ) y
  have he : Safe p e := ((hs.mul hb).mul dx).mul dy
  refine ⟨_,_,(k:ℚ)/e,simple_int p hx,simple_int p hy,safe_quotient he,?_⟩
  have hn : (s:ℚ) ≠ 0 := Int.cast_ne_zero.mpr hs.ne_zero
  have hB : (B:ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb.ne_zero
  have hx' : (↑(den (p:ℤ) x):ℚ) ≠ 0 := Int.cast_ne_zero.mpr dx.ne_zero
  have hy' : (↑(den (p:ℤ) y):ℚ) ≠ 0 := Int.cast_ne_zero.mpr dy.ne_zero
  have hq := congrArg (fun n : ℤ => (n:ℚ)) hk
  unfold residual at hq
  unfold e
  push_cast at hq ⊢
  field_simp
  linear_combination hq

end HqqTwin.Lift

namespace HqqTwin

open Lift

theorem test_of_rows {p : ℕ} (hp : p.Prime) (hl : 25 < p) (hm : p % 8 = 5)
    (hr : Rows p) {w : ℚ} (hw : w ≠ 0) (hv : padicValRat p w = 0) : Test p w := by
  have hp' : 0 < p := by omega
  obtain ⟨hden,A,B,hA,hB,he⟩ := test_input hp hm hw hv
  obtain ⟨d,H,hd,_,hband⟩ := band_of_rows hp' hr
  obtain ⟨a,b,z,ha,hb,hs,hz⟩ := simple_remainder hp' hd hA hB
  obtain ⟨u,v,l,hu,hv',hl',he'⟩ := scale_sum hp' hband z hs
  refine ⟨hden,a,b,u,v,l,ha,hb,hu,hv',hl',?_⟩
  rw [he,hz,he']
  ring

end HqqTwin
end
