import Mathlib

open Finset
namespace Intrinsic
variable {m : ℕ}
def idx (m k : ℕ) := (univ : Finset (Fin m)).filter (fun i => i.val < k)
lemma inc {k : ℕ} (hk : k < m) (f : Fin m → ℝ) :
    ∑ i ∈ idx m (k+1), f i = ∑ i ∈ idx m k, f i + f ⟨k,hk⟩ := by
  have h : idx m (k+1) = insert (⟨k,hk⟩ : Fin m) (idx m k) := by
    ext i
    simp [idx, Fin.ext_iff]
    omega
  rw [h,sum_insert (by simp [idx]),add_comm]
lemma major (a v : Fin m → ℝ) (ha : Antitone a)
    (h : ∀ k, k ≤ m → 0 ≤ ∑ i ∈ idx m k, v i)
    (eq : ∑ i, v i = 0) : 0 ≤ ∑ i, a i * v i := by
  have aux (k : ℕ) (hk : k ≤ m) (z : ℝ) (hz : ∀ i : Fin m, i.val < k → z ≤ a i) :
      z * (∑ i ∈ idx m k, v i) ≤ ∑ i ∈ idx m k, a i * v i := by
    induction k generalizing z with
    | zero => simp [idx]
    | succ k ih =>
      rw [inc hk, inc hk]
      have w := ih (by omega) (a ⟨k,hk⟩) (fun i hi => ha (show i ≤ ⟨k,hk⟩ from Nat.le_of_lt hi))
      have u := mul_le_mul_of_nonneg_right (hz ⟨k,hk⟩ (by simp)) (h (k+1) hk)
      rw [inc hk] at u
      linarith
  obtain ⟨z,hz⟩ := (Set.finite_range a).bddBelow
  have f : idx m m = univ := Finset.filter_true_of_mem (fun i _ => i.isLt)
  have e := aux m le_rfl z (fun i _ => hz (Set.mem_range_self i))
  rwa [f,eq,mul_zero] at e

lemma sqstep (a b : Fin m → ℝ) (ha : Antitone a)
    (h : ∀ k, k ≤ m → ∑ i ∈ idx m k, a i ≤ ∑ i ∈ idx m k, b i)
    (eq : ∑ i, b i = ∑ i,a i) : ∑ i, a i^2 ≤ ∑ i, b i^2 := by
  have le := major a (fun i => b i-a i) ha
    (fun k hk => by rw [sum_sub_distrib]; exact sub_nonneg.mpr (h k hk))
    (by rw [sum_sub_distrib,eq,sub_self])
  have g : ∑ i, b i^2 = ∑ i,a i^2 + 2*(∑ i,a i*(b i-a i)) + ∑ i, (b i-a i)^2 := by
    rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  linarith [show 0 ≤ ∑ i,(b i-a i)^2 from sum_nonneg fun _ _ => sq_nonneg _]

set_option maxHeartbeats 1200000 in
lemma chord (x y z b c : Fin m → ℝ) (D l t r L R : ℝ)
    (hy : Antitone y)
    (h : ∀ k, k ≤ m → 0 ≤ ∑ i ∈ idx m k, (L*x i+R*z i-y i))
    (eq : ∑ i,(L*x i+R*z i-y i) = 0)
    (s1 : ∑ i,b i^2 = D) (s2 : ∑ i,c i^2 = D)
    (hb : ∀ i, x i-y i=(l-t)*b i) (hc : ∀ i,z i-y i=(r-t)*c i)
    (e : L+R=1) (ex : L*l+R*r=t) :
    (∑ i,y i^2)-t^2*D ≤ L*((∑ i,x i^2)-l^2*D)+R*((∑ i,z i^2)-r^2*D) := by
  have hm := major y _ hy h eq
  have a : ∑ i, (x i-y i)^2 = (l-t)^2*D := by
    rw [← s1, mul_sum]
    exact sum_congr rfl fun i _ => by rw [hb, mul_pow]
  have v : ∑ i, (z i-y i)^2 = (r-t)^2*D := by
    rw [← s2, mul_sum]
    exact sum_congr rfl fun i _ => by rw [hc, mul_pow]
  have lin : L*(∑ i,x i^2)+R*(∑ i,z i^2) =
      (∑ i,y i^2) + 2*(∑ i,y i*(L*x i+R*z i-y i)) +
      L*(∑ i,(x i-y i)^2)+R*(∑ i,(z i-y i)^2) := by
    simp only [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    linear_combination -(y i)^2 * e
  rw [a,v] at lin
  have w : L*(l-t)^2*D+R*(r-t)^2*D = L*l^2*D+R*r^2*D-t^2*D := by
    linear_combination t^2*D*e-2*t*D*ex
  linarith only [hm,lin,w]

set_option maxHeartbeats 1200000 in
lemma bound {n : ℕ} (hn : 0 < n) (τ : Fin (n+1) → ℝ)
    (h0 : τ 0 = 0) (h1 : τ (Fin.last n) = 1) (ht : StrictMono τ)
    (F : ℝ → ℝ) (f0 : F 0 = 0) (f1 : F 1 = 0)
    (localI : ∀ l t r : ℝ, 0 ≤ l → l < t → t < r → r ≤ 1 →
      (∃ i : Fin n, τ i.castSucc ≤ l ∧ t ≤ τ i.succ) →
      (∃ i : Fin n, τ i.castSucc ≤ t ∧ r ≤ τ i.succ) →
      F t ≤ (r-t)/(r-l)*F l + (t-l)/(r-l)*F r)
    (t : ℝ) (hl : 0 ≤ t) (hu : t ≤ 1) : F t ≤ 0 := by
  have rng (i) : 0 ≤ τ i ∧ τ i ≤ 1 :=
    ⟨h0 ▸ ht.monotone (Fin.zero_le i), h1 ▸ ht.monotone (Fin.le_last i)⟩
  have step (l t r : ℝ) (lo : 0 ≤ l) (lt : l < t) (tr : t < r) (hi : r≤1)
      (a : ∃ i : Fin n, τ i.castSucc ≤ l ∧ t ≤ τ i.succ)
      (b : ∃ i : Fin n, τ i.castSucc ≤ t ∧ r ≤ τ i.succ)
      (M : ℝ) (x : F l ≤ M) (z : F r ≤ M) : F t ≤ M ∧ (F l < M → F t < M) := by
    have u := localI l t r lo lt tr hi a b
    have pos : 0 < r-l := by linarith
    have w : (r-t)/(r-l)+(t-l)/(r-l)=1 := by rw [← add_div]; field_simp; ring
    have p : 0 < (r-t)/(r-l) := div_pos (by linarith) pos
    have q : 0 < (t-l)/(r-l) := div_pos (by linarith) pos
    have e := congrArg (· * M) w
    change (_+_)*M=1*M at e
    constructor
    · nlinarith only [u,e,mul_le_mul_of_nonneg_left x p.le,mul_le_mul_of_nonneg_left z q.le]
    · intro v
      nlinarith only [u,e,mul_lt_mul_of_pos_left v p,mul_le_mul_of_nonneg_left z q.le]
  have knots (i) : F (τ i) ≤ 0 := by
    obtain ⟨j,_,hm⟩ := univ.exists_max_image (fun k => F (τ k)) univ_nonempty
    let S := univ.filter fun k => F (τ k) = F (τ j)
    have ne : S.Nonempty := ⟨j, by simp [S]⟩
    let k := S.min' ne
    have ke := (mem_filter.mp (S.min'_mem ne)).2
    refine le_trans (hm i (mem_univ _)) ?_
    by_contra! g
    have a : k ≠ 0 := by intro e; change F (τ k) = _ at ke; rw [e,h0,f0] at ke; linarith
    have b : k ≠ Fin.last n := by intro e; change F (τ k) = _ at ke; rw [e,h1,f1] at ke; linarith
    have ap : k.val ≠ 0 := fun he => a (Fin.ext he)
    have bp : k.val ≠ n := fun he => b (Fin.ext he)
    let u : Fin n := ⟨k.val-1,by omega⟩
    let v : Fin n := ⟨k.val,by omega⟩
    have eq1 : u.succ = k := Fin.ext (by simp [u]; omega)
    have eq2 : v.castSucc = k := Fin.ext rfl
    have uk : u.castSucc < k := eq1 ▸ Fin.castSucc_lt_succ
    have kv : k < v.succ := by rw [← eq2]; exact Fin.castSucc_lt_succ
    have g' : F (τ u.castSucc) < F (τ j) :=
      lt_of_le_of_ne (hm _ (mem_univ _)) fun h =>
        uk.not_ge (S.min'_le _ (mem_filter.mpr ⟨mem_univ _,h⟩))
    have z := (step _ _ _ (rng _).1 (ht uk) (ht kv) (rng _).2
      ⟨u,le_rfl,by rw [eq1]⟩ ⟨v,by rw [eq2],le_rfl⟩ _ g'.le (hm _ (mem_univ _))).2 g'
    exact z.ne ke
  let S := univ.filter fun i => t ≤ τ i
  have ne : S.Nonempty := ⟨Fin.last n,mem_filter.mpr ⟨mem_univ _,by rw [h1]; exact hu⟩⟩
  let i := S.min' ne
  have g : t ≤ τ i := (mem_filter.mp (S.min'_mem ne)).2
  rcases g.eq_or_lt with e|lt
  · rw [e]; exact knots _
  have az : i ≠ 0 := by intro e; rw [e,h0] at lt; linarith
  have ap : i.val ≠ 0 := fun he => az (Fin.ext he)
  let v : Fin n := ⟨i.val-1,by omega⟩
  have q : v.succ=i := Fin.ext (by simp [v]; omega)
  have p : v.castSucc < i := q ▸ Fin.castSucc_lt_succ
  have b : τ v.castSucc < t :=
    lt_of_not_ge fun he => p.not_ge (S.min'_le _ (mem_filter.mpr ⟨mem_univ _,he⟩))
  exact (step _ _ _ (rng _).1 b lt (rng _).2 ⟨v,le_rfl,by rw [q];exact lt.le⟩
    ⟨v,b.le,by rw [q]⟩ 0 (knots _) (knots _)).1
end Intrinsic
open Intrinsic
set_option maxHeartbeats 1200000 in

theorem Conjectures.EdgePublic.HcFullIntrinsicNormMetricFourPoint : (by
  classical
  exact (∀ (G X : Type*) [Group G] [MulAction G X] (m : ℕ)
      (S : X → X → ℕ → ℝ) (seg : X → X → ℝ → X),
    let u : X → X → Fin m → ℝ := fun A B i => S A B (i.val+1) - S A B i.val
    let δ : X → X → ℝ := fun A B =>
      Finset.univ.sum (fun i : Fin m => (u A B i)^2)
    let d : X → X → ℝ := fun A B => Real.sqrt (δ A B)
    (∀ A B, S A B 0 = 0 ∧ S A B m = 0) →
    (∀ A k, k ≤ m → S A A k = 0) →
    (∀ A B k, k ≤ m → S B A k = S A B (m-k)) →
    (∀ A B, Antitone (u A B)) →
    (∀ A B, (∀ i, u A B i = 0) → A = B) →
    (∀ (g : G) A B k, k ≤ m → S (g • A) (g • B) k = S A B k) →
    (∀ A B C k, k ≤ m → S A C k ≤ S A B k + S B C k) →
    (∀ A C, seg A C 0 = A ∧ seg A C 1 = C) →
    (∀ B A C t k, 0 ≤ t → t ≤ 1 → k ≤ m →
      S B (seg A C t) k ≤ (1-t)*S B A k + t*S B C k) →
    (∀ B A C, ∃ N : ℕ, 0 < N ∧ ∃ τ : Fin (N+1) → ℝ,
      τ 0 = 0 ∧ τ (Fin.last N) = 1 ∧ StrictMono τ ∧
      ∃ α β : Fin N → Fin m → ℝ,
        (∀ i : Fin N, Finset.univ.sum (fun j : Fin m => (β i j)^2) = δ A C) ∧
        (∀ (i : Fin N) t, τ i.castSucc ≤ t → t ≤ τ i.succ →
          ∀ j : Fin m, u B (seg A C t) j = α i j + t*β i j)) →
    (∀ A B k, k ≤ m →
      (Finset.univ.filter (fun i : Fin m => i.val < k)).sum (u A B) = S A B k) ∧
    (∀ A B (v : Fin m → ℝ),
      (∀ k : ℕ, k ≤ m →
        (Finset.univ.filter (fun i : Fin m => i.val < k)).sum v = S A B k) →
      v = u A B) ∧
    (∀ A B, 0 ≤ d A B ∧ (d A B = 0 ↔ A = B) ∧ d A B = d B A) ∧
    (∀ (g : G) A B, d (g • A) (g • B) = d A B) ∧
    (∀ A B C, d A C ≤ d A B + d B C) ∧
    (∀ B A C t, 0 ≤ t → t ≤ 1 →
      δ B (seg A C t) ≤ (1-t)*δ B A + t*δ B C - t*(1-t)*δ A C) ∧
    (∀ A B C D, δ A C + δ B D ≤ δ A B + δ B C + δ C D + δ D A))) := by
  classical
  intro G X _ _ m S seg u δ d h0 self sym anti sep inv tr en cv vel
  have pre (A B : X) (k : ℕ) (hk : k ≤ m) : ∑ i ∈ idx m k, u A B i = S A B k := by
    induction k with
    | zero => simp [idx,(h0 A B).1]
    | succ k ih =>
      rw [inc hk, ih (by omega)]
      change S A B k + (S A B (k+1)-S A B k) = _
      ring
  have tot (A B : X) : ∑ i,u A B i = 0 := by
    have p := pre A B m le_rfl
    have f : idx m m = univ := Finset.filter_true_of_mem (fun i _ => i.isLt)
    rwa [f,(h0 A B).2] at p
  have nn (A B : X) : 0 ≤ δ A B := sum_nonneg fun _ _ => sq_nonneg _
  have ds (A B : X) : δ A B = δ B A := by
    have e (i : Fin m) : u A B i = -u B A i.rev := by
      unfold u
      rw [sym A B _ (by omega),sym A B _ (by omega),Fin.val_rev,
        show m-(m-(i.val+1)+1)=i.val by omega,show m-(m-(i.val+1))=i.val+1 by omega]
      ring
    unfold δ
    refine Eq.trans ?_ (Equiv.sum_comp (Fin.revPerm (n:=m)) (fun i => (u B A i)^2))
    exact sum_congr rfl fun i _ => by rw [e];simp
  have zz (A B : X) : δ A B = 0 ↔ A = B := by
    constructor
    · intro he
      apply sep
      intro i
      have h := (sum_eq_zero_iff_of_nonneg (s:=univ) (f:=fun j => u A B j ^ 2)
        (fun j _ => sq_nonneg _)).mp he i (mem_univ _)
      nlinarith
    · rintro rfl
      refine sum_eq_zero (fun i _ => ?_)
      unfold u
      rw [self _ _ (by omega),self _ _ (by omega)]
      norm_num
  have ip (A B) : d A B^2 = δ A B := Real.sq_sqrt (nn A B)
  have pos (A B) : 0 ≤ d A B := Real.sqrt_nonneg _
  have tri (A B C) : d A C ≤ d A B + d B C := by
    have v := sqstep (u A C) (fun i => u A B i + u B C i) (anti A C)
      (fun k hk => by rw [sum_add_distrib,pre _ _ k hk,pre _ _ k hk,pre _ _ k hk]; exact tr A B C k hk)
      (by rw [sum_add_distrib,tot,tot,tot,zero_add])
    have e : (∑ i, (u A B i+u B C i)^2) =
        δ A B + 2*(∑ i, u A B i*u B C i) + δ B C := by
      unfold δ
      simp only [mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    rw [e] at v
    have z : (∑ i,u A B i*u B C i) ≤ d A B*d B C :=
      Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    change δ A C ≤ _ at v
    nlinarith only [v,z,ip A B,ip B C,ip A C,pos A B,pos B C,pos A C]
  have pin (A C Y : X) (t : ℝ)
      (f : ∀ k, k ≤ m → S A Y k ≤ t*S A C k)
      (g : ∀ k, k ≤ m → S C Y k ≤ (1-t)*S C A k) :
      ∀ k, k ≤ m → S A Y k = t*S A C k := by
    intro k hk
    have l := g (m-k) (by omega)
    rw [sym Y C _ (by omega),sym A C _ (by omega),show m-(m-k)=k by omega] at l
    linarith [tr A Y C k hk,f k hk]
  have unique (A C Y Z : X) (t : ℝ)
      (f : ∀ k, k ≤ m → S A Y k ≤ t*S A C k)
      (g : ∀ k, k ≤ m → S C Y k ≤ (1-t)*S C A k)
      (f' : ∀ k, k ≤ m → S A Z k ≤ t*S A C k)
      (g' : ∀ k, k ≤ m → S C Z k ≤ (1-t)*S C A k) : Y = Z := by
    have fixed (s : ℝ) (lo : 0 ≤ s) (hi : s ≤ 1) :
        ∀ k, k ≤ m → S A (seg Y Z s) k = t*S A C k := by
      apply pin
      · intro k hk
        nlinarith only [cv A Y Z s k lo hi hk, mul_le_mul_of_nonneg_left (f k hk) (sub_nonneg.mpr hi),
          mul_le_mul_of_nonneg_left (f' k hk) lo]
      · intro k hk
        nlinarith only [cv C Y Z s k lo hi hk,mul_le_mul_of_nonneg_left (g k hk) (sub_nonneg.mpr hi),
          mul_le_mul_of_nonneg_left (g' k hk) lo]
    obtain ⟨N,hN,τ,t0,t1,tm,α,β,ss,hβ⟩ := vel A Y Z
    let i : Fin N := ⟨0,hN⟩
    have q := tm (Fin.castSucc_lt_succ (i:=i))
    have ql := t0.symm.trans_le (tm.monotone (Fin.zero_le i.castSucc))
    have qh := (tm.monotone (Fin.le_last i.succ)).trans_eq t1
    apply (zz Y Z).mp
    rw [← ss i]
    refine sum_eq_zero fun j _ => ?_
    have he : u A (seg Y Z (τ i.castSucc)) j = u A (seg Y Z (τ i.succ)) j := by
      unfold u
      rw [fixed _ ql (q.le.trans qh) _ (by omega), fixed _ ql (q.le.trans qh) _ (by omega),
        fixed _ (ql.trans q.le) qh _ (by omega),fixed _ (ql.trans q.le) qh _ (by omega)]
    rw [hβ i _ le_rfl q.le,hβ i _ q.le le_rfl] at he
    have h : β i j = 0 := (mul_eq_zero.mp (show (τ i.succ - τ i.castSucc)*β i j = 0 by linarith)).resolve_left
        (sub_pos.mpr q).ne'
    simp [h]
  have left (A C t) (lo : 0 ≤ t) (hi : t ≤ 1) (k) (hk : k ≤ m) :
      S A (seg A C t) k ≤ t*S A C k := by
    simpa only [self _ k hk,mul_zero,zero_add] using cv A A C t k lo hi hk
  have right (A C t) (lo : 0 ≤ t) (hi : t ≤ 1) (k) (hk : k ≤ m) :
      S C (seg A C t) k ≤ (1-t)*S C A k := by
    simpa only [self _ k hk,mul_zero,add_zero] using cv C A C t k lo hi hk
  have cat (B A C t) (lo : 0 ≤ t) (hi : t ≤ 1) :
      δ B (seg A C t) ≤ (1-t)*δ B A + t*δ B C - t*(1-t)*δ A C := by
    obtain ⟨N,hN,τ,t0,t1,tm,α,β,ss,hβ⟩ := vel B A C
    let F := fun x : ℝ => δ B (seg A C x)-x^2*δ A C-((1-x)*δ B A+x*(δ B C-δ A C))
    have fn : F t ≤ 0 := by
      apply Intrinsic.bound hN τ t0 t1 tm F (by simp [F,(en A C).1]) (by simp [F,(en A C).2]) _ t lo hi
      rintro l y r hl ly yr hr ⟨i,li,yi⟩ ⟨j,yj,rj⟩
      let L := (r-y)/(r-l)
      let R := (y-l)/(r-l)
      have p : 0 < r-l := by linarith
      have lp : 0 < L := div_pos (by linarith) p
      have rp : 0 < R := div_pos (by linarith) p
      have e : L+R=1 := by unfold L R; field_simp; ring
      have ex : L*l+R*r=y := by unfold L R; field_simp; ring
      have lr : 1-R=L := by linarith
      have ly' := hl.trans ly.le
      have yr' := yr.le.trans hr
      have ll := ly.le.trans yr'
      have rr := ly'.trans yr.le
      have rh : R ≤ 1 := by linarith
      have mid : seg (seg A C l) (seg A C r) R = seg A C y := by
        apply unique A C _ _ y _ _ (left A C y ly' yr') (right A C y ly' yr')
        · intro k hk
          have z := cv A (seg A C l) (seg A C r) R k rp.le rh hk
          rw [lr] at z
          refine le_trans z (le_trans (add_le_add (mul_le_mul_of_nonneg_left (left A C l hl ll k hk) lp.le)
            (mul_le_mul_of_nonneg_left (left A C r rr hr k hk) rp.le)) ?_)
          exact le_of_eq (by linear_combination S A C k*ex)
        · intro k hk
          have z := cv C (seg A C l) (seg A C r) R k rp.le rh hk
          rw [lr] at z
          refine le_trans z (le_trans (add_le_add (mul_le_mul_of_nonneg_left (right A C l hl ll k hk) lp.le)
            (mul_le_mul_of_nonneg_left (right A C r rr hr k hk) rp.le)) ?_)
          exact le_of_eq (by linear_combination S C A k*e - S C A k*ex)
      have z : δ B (seg A C y)-y^2*δ A C ≤
          L*(δ B (seg A C l)-l^2*δ A C)+R*(δ B (seg A C r)-r^2*δ A C) := by
        refine Intrinsic.chord (u B (seg A C l)) (u B (seg A C y)) (u B (seg A C r))
          (β i) (β j) _ _ _ _ _ _ (anti _ _) ?_ ?_ (ss i) (ss j) ?_ ?_ e ex
        · intro k hk
          rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,
            pre _ _ _ hk,pre _ _ _ hk,pre _ _ _ hk]
          have b := cv B (seg A C l) (seg A C r) R k rp.le rh hk
          rw [mid,lr] at b
          exact sub_nonneg.mpr b
        · rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,tot,tot,tot]; ring
        · intro k
          rw [hβ i _ li (ly.le.trans yi),hβ i _ (li.trans ly.le) yi]
          ring
        · intro k
          rw [hβ j _ (yj.trans yr.le) rj,hβ j _ yj (yr.le.trans rj)]
          ring
      change F y ≤ L*F l + R*F r
      unfold F
      linear_combination z + δ B A*e + (δ B C-δ A C-δ B A)*ex
    unfold F at fn
    linarith
  refine ⟨pre,?_,?_,?_,tri,cat,?_⟩
  · intro A B v hv
    funext i
    have h : ∑ x ∈ idx m (i.val+1), v x = S A B (i.val+1) := hv _ i.isLt
    rw [inc i.isLt,show ∑ x ∈ idx m i.val,v x = S A B i.val from hv _ (by omega)] at h
    unfold u
    change S A B i.val + v i = _ at h
    linarith
  · intro A B
    exact ⟨pos A B,by unfold d; rw [Real.sqrt_eq_zero (nn A B),zz],by unfold d; rw [ds]⟩
  · intro g A B
    have h : u (g • A) (g • B) = u A B := by
      funext i
      unfold u
      rw [inv _ _ _ _ i.isLt,inv _ _ _ _ (by omega)]
    simp only [d,δ,h]
  · intro A B C D
    let M := seg A C (1/2)
    have v : δ B M ≤ _ := cat B A C (1/2) (by norm_num) (by norm_num)
    have w : δ D M ≤ _ := cat D A C (1/2) (by norm_num) (by norm_num)
    rw [ds B A] at v
    rw [ds D C] at w
    have x : δ B D ≤ 2*δ B M + 2*δ D M := by
      rw [ds D M]
      nlinarith only [ip B D,ip B M,ip M D, sq_nonneg (d B M-d M D),
        pow_le_pow_left₀ (pos B D) (tri B M D) 2]
    linarith

