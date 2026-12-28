import Mathlib

section
section
open scoped Classical
noncomputable section
namespace TOF
abbrev X (d : ℕ) := Fin d → ℤ
abbrev E (d : ℕ) := X d × Fin d
variable {d : ℕ}
def ρ:=fun x y:(X d) => ‖fun i => (x i:ℝ)-(y i:ℝ)‖
def edgeTip:=fun e:(E d) => Function.update e.1 e.2 (e.1 e.2+1)
def prev:=fun (x:(X d)) (i:Fin d) => Function.update x i (x i-1)
def nn:=fun x y:(X d) => ∑ i,(x i-y i).natAbs=1
def div:=fun (f:(E d) → ℝ) (x:(X d)) => ∑ i,(f (x,i)-f (prev x i,i))
def env:=fun x y:(X d) => (1+ρ x y)^((1:ℝ)-(d:ℝ))
def F:=fun (y:(X d)) (e:(E d)) => if ∀ i,y i ≤ e.1 i then
     let n:=∑ i,(e.1 i-y i).toNat
     (((e.1 e.2-y e.2).toNat+1:ℕ):ℝ)/
       ((n+d:ℕ):ℝ)/((Nat.choose (n+d-1) (d-1):ℕ):ℝ)
   else 0
def sign:=fun (e:(E d)) (u v:(X d)) => if u=e.1 ∧ v=edgeTip e then (1:ℝ) else if v=e.1 ∧ u=edgeTip e then -1 else 0
def signedUse:=fun (n:(E d) → ℕ) (r:(E d) → ℕ → (X d)) (e b:(E d)) => ∑ k∈Finset.range (n b),sign e (r b k) (r b (k+1))
end TOF
end
end

section
open scoped Classical
namespace TOF
namespace Count
variable {d : ℕ}
def cube (x : X d) (n : ℕ) : Finset (E d) :=
  Finset.Icc (fun i => x i-(n:ℤ)) (fun i => x i+(n:ℤ)) ×ˢ Finset.univ
lemma mem_cube (x : X d) (e : E d) (n : ℕ) :
    e ∈ cube x n ↔ ⌈ρ e.1 x⌉₊ ≤ n := by
  rw [cube,Finset.mem_product,Finset.mem_Icc,and_iff_left (Finset.mem_univ _),
    Nat.ceil_le,ρ,pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)]
  constructor
  · rintro ⟨h,h'⟩ i
    rw [Real.norm_eq_abs,abs_le]
    have hl : (x i:ℝ) - n ≤ e.1 i := by exact_mod_cast (h i)
    have hu : (e.1 i:ℝ) ≤ x i + (n:ℝ) := by exact_mod_cast (h' i)
    constructor <;> linarith
  · intro h
    simp only [Real.norm_eq_abs,abs_le] at h
    constructor
    · intro i
      have hh : (x i:ℝ) - n ≤ e.1 i := by linarith [(h i).1]
      exact_mod_cast hh
    · intro i
      have hh : (e.1 i:ℝ) ≤ x i + (n:ℝ) := by linarith [(h i).2]
      exact_mod_cast hh
lemma cube_card (x : X d) (n : ℕ) :
    (cube x n).card = (2*n+1)^d*d := by
  rw [cube,Finset.card_product,Pi.card_Icc,Finset.card_univ,Fintype.card_fin]
  congr 1
  have h (i : Fin d) : (Finset.Icc (x i - (n:ℤ)) (x i + (n:ℤ))).card = 2*n+1 := by
    rw [Int.card_Icc];omega
  simp only [h,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

lemma dif (a b : ℝ) (hb : 0 ≤ b) (hab : a = b+2) (d : ℕ) :
    a^(d+1)-b^(d+1) ≤ 2*(d+1:ℝ)*a^d := by
  have ha : 0 ≤ a := by linarith
  induction d with
  | zero => simp;linarith
  | succ d ih =>
    have hm := mul_le_mul_of_nonneg_left ih hb
    have hh := (mul_le_mul_of_nonneg_right (show b ≤ a by linarith)
      (show 0 ≤ 2*(d+1:ℝ)*a^d by positivity))
    rw [pow_succ a (d+1),pow_succ b (d+1)]
    push_cast
    rw [pow_succ a d] at *
    subst a
    linarith

theorem count (k : ℕ) (x : X (k+1)) (s : Finset (E (k+1))) (n : ℕ) :
    ((s.filter (fun e => ⌈ρ e.1 x⌉₊ = n)).card : ℝ) ≤
      (2*(k+1:ℝ)*3^k*(k+1:ℝ))*((n:ℝ)+1)^k := by
  let S := s.filter (fun e => ⌈ρ e.1 x⌉₊ = n)
  cases n with
  | zero =>
    have h : S ⊆ cube x 0 := fun e he => (mem_cube x e 0).mpr (Finset.mem_filter.mp he).2.le
    have hc := Finset.card_le_card h
    rw [cube_card] at hc
    simp at hc
    simp only [Nat.cast_zero,zero_add,one_pow,mul_one]
    have hc' : (S.card:ℝ) ≤ (k:ℝ)+1 := by exact_mod_cast hc
    refine hc'.trans ?_
    exact le_mul_of_one_le_left (by positivity)
      (one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α:=ℝ) k])
        (one_le_pow₀ (by norm_num)))
  | succ n =>
    have h : S ⊆ cube x (n+1) \ cube x n := by
      intro e he
      rw [Finset.mem_sdiff,mem_cube,mem_cube,(Finset.mem_filter.mp he).2]
      omega
    have hu : cube x n ⊆ cube x (n+1) := fun e he =>
      (mem_cube x e _).mpr (((mem_cube x e n).mp he).trans (Nat.le_succ _))
    have hh : (S.card:ℝ) ≤ ((cube x (n+1) \ cube x n).card:ℝ) := by
      exact_mod_cast Finset.card_le_card h
    rw [Finset.card_sdiff_of_subset hu,Nat.cast_sub (Finset.card_le_card hu),
      cube_card,cube_card] at hh
    push_cast at hh ⊢
    rw [← sub_mul] at hh
    refine hh.trans ?_
    have hd := dif (2*((n:ℝ)+1)+1) (2*(n:ℝ)+1) (by positivity) (by ring) k
    calc
      _ ≤ 2*(k+1:ℝ)*(2*((n:ℝ)+1)+1)^k*(k+1:ℝ) := by gcongr
      _ ≤ 2*(k+1:ℝ)*(3*((n:ℝ)+1+1))^k*(k+1:ℝ) := by gcongr;linarith
      _ = _ := by rw [mul_pow]; ring
end Count
end TOF
end

section
open scoped Classical
noncomputable section
namespace TOF
namespace Count
def wt (k : ℕ) (R : ℝ) (n : ℕ) : ℝ :=
  8^(k+1)/(((n:ℝ)+1)^(k+1)*(R+n+1)^(k+1))
def cst (k : ℕ) : ℝ :=
  (2*((k:ℝ)+1+1)*3^(k+1)*(k+1+1))*8^(k+1)
lemma wt_le_aux (k : ℕ) (hk : 0 < k) (t : ℝ) (ht : 0 < t) :
    1/(t+1)^(k+1) ≤ 1/t^k-1/(t+1)^k := by
  cases k with
  | zero => omega
  | succ m =>
    have ha := pow_le_pow_left₀ ht.le (show t ≤ t+1 by linarith) m
    have hb := pow_le_pow_left₀ ht.le (show t ≤ t+1 by linarith) (m+1)
    have hc : (t+1)^m ≤ (t+1)^(m+1)-t^(m+1) := by
      rw [pow_succ,pow_succ]
      linarith [mul_le_mul_of_nonneg_left ha ht.le]
    have he := mul_le_mul_of_nonneg_left hc (show 0 ≤ t+1 by linarith)
    have hp : 0 < t+1 := by linarith
    rw [pow_succ (t+1) (m+1)]
    field_simp
    simp only [pow_succ] at hb he ⊢
    linarith
lemma wt_sum (k : ℕ) (hk : 0 < k) (R : ℝ) (hR : 0 < R)
    (x : X (k+2)) (s : Finset (E (k+2))) :
    ∑ e ∈ s,wt k R ⌈ρ e.1 x⌉₊ ≤ cst k * (1/R^k) := by
  let t := fun e : E (k+2) => ⌈ρ e.1 x⌉₊
  let N := s.sup t + 1
  let φ := fun n : ℕ => 1/(R+(n:ℝ))^k
  have h : ∀ e ∈ s,t e ∈ Finset.range N :=
    fun e he => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup he))
  have hp : 0 < cst k := by unfold cst;positivity
  change ∑ e ∈ s,wt k R (t e) ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to' h (wt k R)]
  calc
    _ ≤ ∑ n ∈ Finset.range N,cst k*(φ n-φ (n+1)) := by
      refine Finset.sum_le_sum fun n _ => ?_
      rw [Finset.sum_const,nsmul_eq_mul]
      have hw : 0 ≤ wt k R n := by unfold wt;positivity
      refine (mul_le_mul_of_nonneg_right (count (k+1) x s n) hw).trans ?_
      have hu : 1/(R+n+1)^(k+1) ≤ φ n-φ (n+1) := by
        simpa only [φ,Nat.cast_add,Nat.cast_one,← add_assoc] using
          wt_le_aux k hk (R+n) (by positivity)
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hu hp.le)
      unfold wt cst
      push_cast
      field_simp
    _ = cst k*(φ 0-φ N) := by rw [←Finset.mul_sum,Finset.sum_range_sub']
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ hp.le
      simp only [φ,Nat.cast_zero,add_zero]
      exact sub_le_self _ (by positivity)
lemma wt_ge (k : ℕ) (a b R : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hR : 0 < R)
    (h : R ≤ 1+a+b) : 1/(1+a)^(k+1) * (1/(1+b)^(k+1)) ≤ wt k R ⌈a⌉₊ := by
  have hb : 0 ≤ b := ha.trans hab
  have hn := Nat.ceil_lt_add_one ha
  have hn1 : (⌈a⌉₊:ℝ)+1 ≤ (1+a)*2 := by linarith
  have hn2 : R+⌈a⌉₊+1 ≤ (1+b)*4 := by linarith
  have hm := mul_le_mul hn1 hn2 (by positivity) (by positivity)
  unfold wt
  rw [div_mul_div_comm,one_mul,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    ←mul_pow,←mul_pow,←mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith) _
end Count
open TOF.Count
lemma env_eq (k : ℕ) (x y : X (k+2)) :
    env x y = 1/(1+ρ x y)^(k+1) := by
  unfold env
  rw [show (1:ℝ)-((k+2:ℕ):ℝ) = -((k+1:ℕ):ℝ) by push_cast;ring,
    Real.rpow_neg (by unfold ρ;positivity),Real.rpow_natCast,one_div]
lemma rho_tri {d : ℕ} (x y z : X d) : ρ x y ≤ ρ z x + ρ z y := by
  let f := fun a : X d => fun i => (a i:ℝ)
  change ‖f x-f y‖ ≤ ‖f z-f x‖ + ‖f z-f y‖
  rw [norm_sub_rev (f z) (f x)]
  simpa only [dist_eq_norm] using dist_triangle (f x) (f z) (f y)
theorem conv (d : ℕ) (hd : 3 ≤ d) :
 ∃ D:ℝ, 0 < D ∧
   ∀ x y:(X d),Summable (fun e:(E d) => env e.1 x*env e.1 y) ∧
     (∑' e:(E d),env e.1 x*env e.1 y) ≤ D*(1+ρ x y)^((2:ℝ)-(d:ℝ)) := by
  classical
  obtain ⟨k,rfl⟩ : ∃ k:ℕ,d=k+2 := ⟨d-2,by omega⟩
  have hk : 0 < k := by omega
  refine ⟨cst k+cst k,by unfold cst;positivity,?_⟩
  intro x y
  let R := 1+ρ x y
  have hR : 0 < R := by unfold R ρ;positivity
  have ht (s : Finset (E (k+2))) :
      ∑ e ∈ s,env e.1 x * env e.1 y ≤
        (cst k+cst k)*(1+ρ x y)^((2:ℝ)-((k+2:ℕ):ℝ)) := by
    rw [show (2:ℝ)-((k+2:ℕ):ℝ) = -(k:ℝ) by push_cast;ring,
      Real.rpow_neg hR.le,Real.rpow_natCast,← one_div,add_mul]
    refine le_trans ?_ (add_le_add (wt_sum k hk R hR x s) (wt_sum k hk R hR y s))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    rw [env_eq,env_eq]
    have hxy : R ≤ 1+ρ e.1 x+ρ e.1 y := by unfold R;linarith [rho_tri x y e.1]
    rcases le_total (ρ e.1 x) (ρ e.1 y) with h|h
    · exact (wt_ge k _ _ R (norm_nonneg _) h hR hxy).trans
        (le_add_of_nonneg_right (by unfold wt;positivity))
    · rw [mul_comm]
      exact (wt_ge k (ρ e.1 y) (ρ e.1 x) R (norm_nonneg _) h hR (by linarith)).trans
        (le_add_of_nonneg_left (by unfold wt;positivity))
  have hp : 0 ≤ (fun e:E (k+2) => env e.1 x*env e.1 y) := by
    intro e
    change 0 ≤ env e.1 x*env e.1 y
    unfold env ρ
    positivity
  exact ⟨summable_of_sum_le hp ht,Real.tsum_le_of_sum_le hp ht⟩
end TOF
end
end

section
open scoped Classical
namespace TOF

private def level {d:ℕ} (x y:X d) := ∑ i,(x i-y i).toNat

private lemma coordLevel {d:ℕ} (x y:X d) (i:Fin d) : (x i-y i).toNat ≤ level x y :=
  Finset.single_le_sum (f:=fun j => (x j-y j).toNat)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

private lemma flowIn {d:ℕ} (x y:X d) (h:∀ i,y i ≤ x i) (i:Fin d) :
    F y (prev x i,i) = ((x i-y i).toNat:ℝ) / ((level x y-1+d:ℕ):ℝ) /
      ((Nat.choose (level x y-1+d-1) (d-1):ℕ):ℝ) := by
  by_cases hi : y i < x i
  · have hp : ∀ j,y j ≤ prev x i j := by
      intro j
      by_cases hj : j=i
      · subst j
        simp only [prev,Function.update_self]
        omega
      · simpa only [prev,Function.update_of_ne hj] using h j
    have he : (prev x i i-y i).toNat + 1 = (x i-y i).toNat := by
      simp only [prev,Function.update_self]
      omega
    have hs : level (prev x i) y = level x y - 1 := by
      unfold level
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase Finset.univ (fun j => (x j-y j).toNat) (Finset.mem_univ i)]
      have ha : (∑ j ∈ Finset.univ.erase i, (prev x i j-y j).toNat) =
          ∑ j ∈ Finset.univ.erase i, (x j-y j).toNat :=
        Finset.sum_congr rfl fun j hj => by
          rw [show prev x i j=x j from Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _]
      omega
    simp only [F,he]
    rw [ite_eq_left hp]
    unfold level at hs ⊢
    rw [hs]
  · have hp : ¬∀ j,y j ≤ prev x i j := by
      intro ht
      have hh := ht i
      simp only [prev,Function.update_self] at hh
      omega
    simp [F,hp,show (x i-y i).toNat=0 by omega]

private lemma flowCoeff (n d:ℕ) (hd:3≤d) (hn:0<n) :
    (n:ℝ)/((n-1+d:ℕ):ℝ)/((Nat.choose (n-1+d-1) (d-1):ℕ):ℝ) =
    1/((Nat.choose (n+d-1) (d-1):ℕ):ℝ) := by
  have h₁ : (n-1+d-1).choose (d-1) * (n-1+d) = (n+d-1).choose (d-1) * n := by
    have h := Nat.choose_mul_succ_eq (n-1+d-1) (d-1)
    rw [show n-1+d-1+1=n+d-1 by omega,show n+d-1-(d-1)=n by omega] at h
    rw [show n-1+d=n+d-1 by omega] at h ⊢
    exact h
  have h₂ : 0 < ((n-1+d:ℕ):ℝ) := by exact_mod_cast (show 0<n-1+d by omega)
  have h₃ : 0 < ((n-1+d-1).choose (d-1):ℝ) :=
    by exact_mod_cast Nat.choose_pos (show d-1 ≤ n-1+d-1 by omega)
  have h₄ : 0 < ((n+d-1).choose (d-1):ℝ) :=
    by exact_mod_cast Nat.choose_pos (show d-1 ≤ n+d-1 by omega)
  rw [div_div,div_eq_div_iff (by positivity) h₄.ne']
  rw [one_mul,mul_comm (n:ℝ),mul_comm ((n-1+d:ℕ):ℝ)]
  exact_mod_cast h₁.symm

private lemma divF {d:ℕ} (hd:3≤d) (y x:X d) :
    div (F y) x = if x=y then 1 else 0 := by
  by_cases h : ∀ i,y i ≤ x i
  · let n := level x y
    have hsum : (∑ i, ((x i-y i).toNat:ℝ)) = n := by simp [n,level]
    have hsum' : (∑ i, (((x i-y i).toNat+1:ℕ):ℝ)) = ((n+d:ℕ):ℝ) := by
      simp [Finset.sum_add_distrib,hsum]
    have hout : (∑ i, F y (x,i)) = 1/((n+d-1).choose (d-1):ℝ) := by
      have hh : 0 < ((n+d:ℕ):ℝ) := by exact_mod_cast (show 0 < n+d by omega)
      have hf (i:Fin d) : F y (x,i) = (((x i-y i).toNat+1:ℕ):ℝ)/
          ((n+d:ℕ):ℝ)/((n+d-1).choose (d-1):ℝ) := by
        simp [F,h,n,level]
      simp_rw [hf]
      rw [← Finset.sum_div,← Finset.sum_div,hsum',div_self hh.ne']
    have hin : (∑ i, F y (prev x i,i)) =
        (n:ℝ)/((n-1+d:ℕ):ℝ)/((n-1+d-1).choose (d-1):ℝ) := by
      simp_rw [flowIn x y h]
      rw [← Finset.sum_div,← Finset.sum_div,hsum]
    unfold div
    rw [Finset.sum_sub_distrib,hout,hin]
    by_cases hxy : x=y
    · have hn : n=0 := by simp [n,level,hxy]
      simp [hxy,hn]
    have hn : 0 < n := by
      by_contra! hz
      apply hxy
      funext i
      have hi : (x i-y i).toNat ≤ n := coordLevel x y i
      have := h i
      omega
    rw [flowCoeff n d hd hn,sub_self,ite_eq_right hxy]
  · have hx : x ≠ y := fun hxy => h (by simp [hxy])
    have hp (i:Fin d) : ¬∀ j,y j ≤ prev x i j := by
      intro hv
      apply h
      intro j
      apply (hv j).trans
      by_cases he : j=i
      · subst j
        simp [prev]
      · simp [prev,he]
    have h₁ (i : Fin d) : F y (x,i) = 0 := by simp [F,h]
    have h₂ (i : Fin d) : F y (prev x i,i) = 0 := by simp [F,hp i]
    simp [div,h₁,h₂,hx]

theorem flow (d : ℕ) (hd : 3 ≤ d) :
 ∃ C:ℝ,0 < C ∧ (∀ y x:(X d),div (F y) x=if x=y then 1 else 0) ∧
   (∀ y:(X d),∀ e:(E d),0 ≤ F y e ∧ F y e ≤ C*env e.1 y) := by
  classical
  have hf : (0:ℝ) < (d-1).factorial := by exact_mod_cast Nat.factorial_pos _
  refine ⟨((d-1).factorial:ℝ),hf,divF hd,?_⟩
  rintro y ⟨x,i⟩
  have hρ : 0 ≤ ρ x y := norm_nonneg _
  by_cases h : ∀ j,y j ≤ x j
  · let n := level x y
    have hρn : ρ x y ≤ n := by
      refine (pi_norm_le_iff_of_nonneg (by positivity : (0:ℝ) ≤ n)).mpr fun j => ?_
      have hj := h j
      have hz : ((x j-y j).toNat:ℝ) = (x j:ℝ)-y j := by
        exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hj)
      rw [Real.norm_eq_abs,← hz,abs_of_nonneg (by positivity)]
      exact_mod_cast (coordLevel x y j)
    have hc : (0:ℝ) < (n+d-1).choose (d-1) :=
      by exact_mod_cast Nat.choose_pos (show d-1 ≤ n+d-1 by omega)
    have hnd : (0:ℝ) < ((n+d:ℕ):ℝ) := by exact_mod_cast (show 0<n+d by omega)
    have hF : F y (x,i) = (((x i-y i).toNat+1:ℕ):ℝ)/
        ((n+d:ℕ):ℝ)/((n+d-1).choose (d-1):ℝ) := by simp [F,h,n,level]
    rw [hF]
    refine ⟨by positivity,?_⟩
    have hrat : (((x i-y i).toNat+1:ℕ):ℝ)/((n+d:ℕ):ℝ) ≤ 1 := by
      rw [div_le_one hnd]
      exact_mod_cast Nat.add_le_add (coordLevel x y i) (show 1 ≤ d by omega)
    have hpow : (1+ρ x y)^(d-1) ≤ ((d-1).factorial:ℝ) * (n+d-1).choose (d-1) := by
      calc
        _ ≤ ((n:ℝ)+1)^(d-1) := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ ≤ _ := by
          have hb := Nat.pow_succ_le_ascFactorial (n+1) (d-1)
          rw [Nat.ascFactorial_eq_factorial_mul_choose,show n+(d-1)=n+d-1 by omega] at hb
          exact_mod_cast hb
    refine (div_le_div_of_nonneg_right hrat hc.le).trans ?_
    change _ ≤ ((d-1).factorial:ℝ)*(1+ρ x y)^((1:ℝ)-d)
    rw [show (1:ℝ)-d = -((d-1:ℕ):ℝ) by rw [Nat.cast_sub (by omega : 1 ≤ d)]; norm_num,
      Real.rpow_neg (by positivity),Real.rpow_natCast,← div_eq_mul_inv,
      div_le_div_iff₀ hc (by positivity),one_mul]
    exact hpow
  · have hz : F y (x,i) = 0 := by simp [F,h]
    rw [hz]
    exact ⟨le_rfl,mul_nonneg hf.le (Real.rpow_nonneg (by dsimp; positivity) _)⟩

end TOF
end

section
open scoped Classical
namespace TOF
section
variable {d : ℕ}
private noncomputable def impulse (z w : X d) := if z=w then (1:ℝ) else 0

private theorem routeAtom (f : E d → ℝ) (z : X d) :
    HasSum (fun a : E d => f a * (impulse z a.1 - impulse z (edgeTip a))) (div f z) := by
  let g (x : Fin d → X d) (i : Fin d) (a : E d) :=
    if a = (x i,i) then f (x i,i) else 0
  have key (x : Fin d → X d) (a : E d) :
      (∑ i, g x i a) = f a * impulse (x a.2) a.1 := by
    obtain ⟨w,j⟩ := a
    rw [Finset.sum_eq_single j]
    · by_cases hx : x j = w
      · simp [g,impulse,hx]
      · simp [g,impulse,hx,Ne.symm hx]
    · intro i _ hi
      simp [g, Ne.symm hi]
    · simp
  have hp (w : X d) (i : Fin d) : prev z i = w ↔ z = edgeTip (w,i) := by
    constructor
    · rintro rfl
      simp [edgeTip,prev]
    · rintro rfl
      simp [edgeTip,prev]
  have hs : HasSum (fun a => ∑ i, (g (fun _ => z) i a - g (prev z) i a)) (div f z) :=
    hasSum_sum (fun i _ => (hasSum_ite_eq (z,i) (f (z,i))).sub
      (hasSum_ite_eq (prev z i,i) (f (prev z i,i))))
  apply hs.congr_fun
  intro a
  rw [Finset.sum_sub_distrib, key, key, mul_sub]
  simp [impulse, hp]

private theorem routeAdj (u v : X d) (h : nn u v) :
    ∃ i, v = edgeTip (u,i) ∨ u = edgeTip (v,i) := by
  unfold nn at h
  obtain ⟨i,hi,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_eq_of_ne h one_ne_zero)
  rw [← Finset.add_sum_erase _ _ hi] at h
  have hz : ∑ j ∈ Finset.univ.erase i, (u j-v j).natAbs = 0 := by omega
  have he (j : Fin d) (hj : j ≠ i) : u j = v j := by
    have hj' := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz j
      (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)
    omega
  refine ⟨i,?_⟩
  rcases (show v i = u i + 1 ∨ u i = v i + 1 by omega) with ha | ha
  · left
    funext j
    by_cases hj : j = i
    · simpa [edgeTip,hj] using ha
    · simp [edgeTip,hj,he j hj]
  · right
    funext j
    by_cases hj : j = i
    · simpa [edgeTip,hj] using ha
    · simp [edgeTip,hj,he j hj]

private theorem routeSigns (u : X d) (i : Fin d) (a : E d) :
    sign a u (edgeTip (u,i)) = (if a=(u,i) then 1 else 0) ∧
    sign a (edgeTip (u,i)) u = (if a=(u,i) then -1 else 0) := by
  obtain ⟨w,j⟩ := a
  have ha : (u=w ∧ edgeTip (u,i) = edgeTip (w,j)) ↔ (w,j)=(u,i) := by
    constructor
    · rintro ⟨rfl,h⟩
      by_cases hi : i=j
      · rw [hi]
      have hh := congrFun h i
      simp [edgeTip,hi] at hh
    · rintro h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact ⟨rfl,rfl⟩
  have hb : ¬ (edgeTip (u,i) = w ∧ u = edgeTip (w,j)) := by
    rintro ⟨rfl,h⟩
    have hh := congrFun h i
    by_cases hi : i=j
    · subst j
      simp [edgeTip] at hh
      omega
    · simp [edgeTip,hi] at hh
  simp only [sign,ha,hb,ite_false,and_self]

private theorem routeStep (u v z : X d) (h : nn u v) :
    div (fun e => sign e u v) z = impulse z u - impulse z v := by
  obtain ⟨i,hi|hi⟩ := routeAdj u v h
  · subst v
    rw [← (routeAtom (fun e => sign e u (edgeTip (u,i))) z).tsum_eq, tsum_eq_single (u,i)]
    · simp [(routeSigns u i _).1]
    · intro a ha
      simp [(routeSigns u i a).1,ha]
  · subst u
    rw [← (routeAtom (fun e => sign e (edgeTip (v,i)) v) z).tsum_eq, tsum_eq_single (v,i)]
    · simp [(routeSigns v i _).2]
    · intro a ha
      simp [(routeSigns v i a).2,ha]

private theorem routePath (b : ℕ → X d) (l : ℕ) (z : X d)
    (hb : ∀ k < l, nn (b k) (b (k+1))) :
    div (fun e => ∑ k ∈ Finset.range l, sign e (b k) (b (k+1))) z =
      impulse z (b 0) - impulse z (b l) := by
  unfold div
  simp only [← Finset.sum_sub_distrib]
  rw [Finset.sum_comm, ← Finset.sum_range_sub' (fun k => impulse z (b k)) l]
  exact Finset.sum_congr rfl fun k hk => routeStep _ _ _ (hb k (Finset.mem_range.mp hk))

private theorem routePush (f : E d → ℝ) (ψ : X d → X d) (z : X d)
    (hf : Set.Finite {w | ψ w=z}) :
    HasSum (fun a : E d => f a * (impulse z (ψ a.1) - impulse z (ψ (edgeTip a))))
      (∑ w ∈ hf.toFinset, div f w) := by
  have h (u : X d) : (∑ w ∈ hf.toFinset, impulse w u) = impulse z (ψ u) := by
    simp [impulse, eq_comm]
  apply (hasSum_sum (s := hf.toFinset) (fun w _ => routeAtom f w)).congr_fun
  intro a
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, h, h]
end

theorem route (d : ℕ) (hd : 3 ≤ d)
    (hdiv : ∀ y x:(X d),div (F y) x=if x=y then 1 else 0) (C : ℝ) (hC : 1 ≤ C) :
 ∀ (B:Finset (X d)) (x y:(X d)) (A:ℝ) (ψ:(X d) → (X d))
 (n:(E d) → ℕ) (r:(E d) → ℕ → (X d)) (l:ℕ) (b:ℕ → (X d)),
 C ≤ A → ρ y x ≤ A → y∉B →
 (∀ z:(X d),Set.Finite {w:(X d) | ψ w=z}) →
 (∀ e:(E d),r e 0=ψ e.1 ∧ r e (n e)=ψ (edgeTip e) ∧
   (∀ k ≤ n e,r e k∉B) ∧ (∀ k < n e,nn (r e k) (r e (k+1))) ∧
   Set.InjOn (r e) (Set.Iic (n e))) →
 (∀ e:(E d),Set.Finite {a:(E d) | signedUse n r e a≠0}) →
 b 0=y → b l=ψ y → (l:ℝ) ≤ C →
 (∀ k ≤ l,b k∉B ∧ ρ (b k) y ≤ C) → (∀ k < l,nn (b k) (b (k+1))) →
 (∀ e:(E d),ρ e.1 x ≤ 4*A → (Nat.card {a:(E d) // signedUse n r e a≠0}:ℝ) ≤ C) →
 (∀ e a:(E d),signedUse n r e a≠0 →
   (ρ e.1 x ≤ 4*A → 1+ρ e.1 y ≤ C*(1+ρ a.1 y)) ∧
   (4*A < ρ e.1 x → 1+ρ e.1 x ≤ C*(1+ρ a.1 y))) →
 let J:=fun e:(E d) => (∑' a:(E d),F y a*signedUse n r e a)+
   ∑ k∈Finset.range l,sign e (b k) (b (k+1))
 (∀ z:(X d),div J z=if z=y then 1 else 0) := by
  classical
  intro B x y A ψ n r l b _ _ _ hψ hr hfin hb0 hbl _ _ hb _ _ J z
  let f := fun e a : E d => F y a * signedUse n r e a
  let v := fun e => ∑' a, f e a
  let g := fun e => ∑ k ∈ Finset.range l, sign e (b k) (b (k+1))
  have hs (e : E d) : Summable (f e) := by
    apply summable_of_hasFiniteSupport
    apply (hfin e).subset
    intro a ha h0
    apply ha
    simp [f,h0]
  have ht : HasSum (fun a => div (fun e => f e a) z) (div v z) :=
    hasSum_sum (fun i _ => (hs (z,i)).hasSum.sub (hs (prev z i,i)).hasSum)
  have he : div v z = ∑ w ∈ (hψ z).toFinset, div (F y) w := by
    apply ht.unique
    apply (routePush (F y) ψ z (hψ z)).congr_fun
    intro a
    have hp : div (fun e => signedUse n r e a) z =
        impulse z (ψ a.1) - impulse z (ψ (edgeTip a)) := by
      have h := routePath (r a) (n a) z (hr a).2.2.2.1
      rw [(hr a).1, (hr a).2.1] at h
      exact h
    rw [← hp]
    simp only [div, f, Finset.mul_sum, mul_sub]
  have hv : div v z = impulse z (ψ y) := by
    rw [he]
    simp [hdiv,impulse,eq_comm]
  have hg : div g z = impulse z y - impulse z (ψ y) := by
    have h := routePath b l z hb
    rw [hb0,hbl] at h
    exact h
  have hadd : div J z = div v z + div g z := by
    change div (fun e => v e + g e) z = _
    simp only [div,add_sub_add_comm,Finset.sum_add_distrib]
  rw [hadd,hv,hg,add_sub_cancel]
  rfl

end TOF
end

section
open scoped Classical
namespace TOF
theorem decay (d : ℕ) (hd : 3 ≤ d) (D : ℝ) (hD : 0 < D)
    (hb : ∀ y:(X d),∀ e:(E d),0 ≤ F y e ∧ F y e ≤ D*env e.1 y) :
 ∀ C:ℝ,1 ≤ C → ∃ K:ℝ,0 < K ∧
 ∀ (B:Finset (X d)) (x y:(X d)) (A:ℝ) (ψ:(X d) → (X d))
 (n:(E d) → ℕ) (r:(E d) → ℕ → (X d)) (l:ℕ) (b:ℕ → (X d)),
 C ≤ A → ρ y x ≤ A → y∉B →
 (∀ z:(X d),Set.Finite {w:(X d) | ψ w=z}) →
 (∀ e:(E d),r e 0=ψ e.1 ∧ r e (n e)=ψ (edgeTip e) ∧
   (∀ k ≤ n e,r e k∉B) ∧ (∀ k < n e,nn (r e k) (r e (k+1))) ∧
   Set.InjOn (r e) (Set.Iic (n e))) →
 (∀ e:(E d),Set.Finite {a:(E d) | signedUse n r e a≠0}) →
 b 0=y → b l=ψ y → (l:ℝ) ≤ C →
 (∀ k ≤ l,b k∉B ∧ ρ (b k) y ≤ C) → (∀ k < l,nn (b k) (b (k+1))) →
 (∀ e:(E d),ρ e.1 x ≤ 4*A → (Nat.card {a:(E d) // signedUse n r e a≠0}:ℝ) ≤ C) →
 (∀ e a:(E d),signedUse n r e a≠0 →
   (ρ e.1 x ≤ 4*A → 1+ρ e.1 y ≤ C*(1+ρ a.1 y)) ∧
   (4*A < ρ e.1 x → 1+ρ e.1 x ≤ C*(1+ρ a.1 y))) →
 let J:=fun e:(E d) => (∑' a:(E d),F y a*signedUse n r e a)+
   ∑ k∈Finset.range l,sign e (b k) (b (k+1))
 (∀ e:(E d),e.1∈B ∨ edgeTip e∈B → J e=0) ∧
 (∀ e:(E d),ρ e.1 x ≤ 4*A → |J e| ≤ K*env e.1 y) ∧
 ∀ e:(E d),4*A < ρ e.1 x → |J e| ≤ K*(1+(Nat.card {a:(E d) // signedUse n r e a≠0}:ℝ))*env e.1 x := by
  classical
  intro C hC
  have hc : 0 < C := by linarith
  let R := (1+C)^((d:ℝ)-1)
  have hR : 0 < R := by unfold R; positivity
  let K := C*(D+1)*R
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K,hK,?_⟩
  intro B x y A ψ n r l b hA hxy _ _ hr hfin _ _ hl hpb _ hcard hdist J
  have hρ (u v : X d) : 0 ≤ ρ u v := norm_nonneg _
  have henv (u v : X d) : 0 < env u v :=
    Real.rpow_pos_of_pos (by linarith [hρ u v]) _
  have hcmp (u v : X d) (z : ℝ) (hz : 0 < z) (hu : 1+ρ u v ≤ (1+C)*z) :
      z^((1:ℝ)-(d:ℝ)) ≤ R*env u v := by
    have hneg : (1:ℝ)-(d:ℝ) ≤ 0 := by
      have : (3:ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have h0 : 0 < 1+ρ u v := by linarith [hρ u v]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos h0 hu hneg) hR.le)
    rw [Real.mul_rpow (by linarith) hz.le,← mul_assoc,show (1:ℝ)-(d:ℝ) = -((d:ℝ)-1) by ring,
      Real.rpow_neg (by linarith : 0 ≤ 1+C),show (1+C)^((d:ℝ)-1) = R from rfl,
      mul_inv_cancel₀ hR.ne',one_mul]
  have hs (e : E d) (u v : X d) : |sign e u v| ≤ 1 := by
    unfold sign
    split_ifs <;> norm_num
  have hn (e : E d) (u v : X d) (h : sign e u v ≠ 0) :
      u=e.1 ∧ v=edgeTip e ∨ v=e.1 ∧ u=edgeTip e := by
    unfold sign at h
    split_ifs at h <;> tauto
  have huse (e a : E d) : |signedUse n r e a| ≤ 1 := by
    by_cases h : signedUse n r e a = 0
    · simp [h]
    unfold signedUse at h ⊢
    obtain ⟨k,hk,hk'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [Finset.sum_eq_single_of_mem k hk]
    · exact hs _ _ _
    intro j hj hjk
    by_contra hj'
    have hi (u v : ℕ) (hu : u ≤ n a) (hv : v ≤ n a) (he : r a u = r a v) : u=v :=
      (hr a).2.2.2.2 hu hv he
    have h₁ := Finset.mem_range.mp hk
    have h₂ := Finset.mem_range.mp hj
    rcases hn _ _ _ hk' with ⟨hku,hkv⟩ | ⟨hku,hkv⟩ <;>
      rcases hn _ _ _ hj' with ⟨hju,hjv⟩ | ⟨hju,hjv⟩ <;>
      have hu := hi _ _ (by omega) (by omega) (hku.trans hju.symm) <;>
      have hv := hi _ _ (by omega) (by omega) (hkv.trans hjv.symm) <;>
      omega
  have hs0 (e : E d) (he : e.1 ∈ B ∨ edgeTip e ∈ B) (u v : X d)
      (hu : u ∉ B) (hv : v ∉ B) : sign e u v = 0 := by
    by_contra h
    rcases hn _ _ _ h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> grind
  have hmain (e : E d) (w : X d)
      (hh : ∀ a, signedUse n r e a ≠ 0 → 1+ρ e.1 w ≤ C*(1+ρ a.1 y)) :
      |∑' a:E d,F y a*signedUse n r e a| ≤
        (Nat.card {a:E d // signedUse n r e a ≠ 0}:ℝ) * (D*(R*env e.1 w)) := by
    have hz (a : E d) (ha : a ∉ (hfin e).toFinset) : F y a * signedUse n r e a = 0 := by
      have he : signedUse n r e a = 0 := by simpa using ha
      rw [he,mul_zero]
    have hco : Nat.card {a:E d // signedUse n r e a ≠ 0} = (hfin e).toFinset.card :=
      Set.ncard_eq_toFinset_card _ (hfin e)
    rw [tsum_eq_sum hz,hco]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← nsmul_eq_mul,← Finset.sum_const]
    apply Finset.sum_le_sum
    intro a ha
    have hu : signedUse n r e a ≠ 0 := (Set.Finite.mem_toFinset _).mp ha
    have he : env a.1 y ≤ R*env e.1 w :=
      hcmp _ _ _ (by linarith [hρ a.1 y]) (by linarith [hh a hu,hρ a.1 y])
    rw [abs_mul,abs_of_nonneg (hb y a).1]
    refine (mul_le_of_le_one_right (hb y a).1 (huse e a)).trans ?_
    exact (hb y a).2.trans (mul_le_mul_of_nonneg_left he hD.le)
  have hbnd (e : E d) (k : ℕ) (hk : k < l)
      (he : sign e (b k) (b (k+1)) ≠ 0) : ρ e.1 y ≤ C := by
    rcases hn _ _ _ he with ⟨h,_⟩ | ⟨h,_⟩ <;> rw [← h]
    · exact (hpb k hk.le).2
    exact (hpb (k+1) hk).2
  refine ⟨?_,?_,?_⟩
  · intro e he
    have hz (a : E d) : signedUse n r e a = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have h := Finset.mem_range.mp hk
      exact hs0 e he _ _ ((hr a).2.2.1 k h.le) ((hr a).2.2.1 (k+1) h)
    unfold J
    simp only [hz,mul_zero,tsum_zero,zero_add]
    apply Finset.sum_eq_zero
    intro k hk
    have h := Finset.mem_range.mp hk
    exact hs0 e he _ _ (hpb k h.le).1 (hpb (k+1) h).1
  · intro e he
    have h₁ := (hmain e y (fun a h => (hdist e a h).1 he)).trans
      (mul_le_mul_of_nonneg_right (hcard e he) (by have := henv e.1 y; positivity))
    have h₂ : |∑ k∈Finset.range l,sign e (b k) (b (k+1))| ≤ C*(R*env e.1 y) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hl (by have := henv e.1 y; positivity))
      rw [← nsmul_eq_mul,← Finset.card_range l,← Finset.sum_const,Finset.card_range]
      apply Finset.sum_le_sum
      intro k hk
      by_cases hn' : sign e (b k) (b (k+1)) = 0
      · rw [hn',abs_zero]; have := henv e.1 y; positivity
      refine (hs e _ _).trans ?_
      simpa only [Real.one_rpow] using hcmp e.1 y 1 one_pos (by linarith [hbnd e k (Finset.mem_range.mp hk) hn'])
    exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by unfold K; ring))
  intro e he
  have hz : (∑ k∈Finset.range l,sign e (b k) (b (k+1))) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    by_contra hn'
    have h := hbnd e k (Finset.mem_range.mp hk) hn'
    have ht : ρ e.1 x ≤ ρ e.1 y + ρ y x := by
      unfold ρ
      have heq : (fun i => (e.1 i:ℝ)-(x i:ℝ)) =
          (fun i => (e.1 i:ℝ)-(y i:ℝ)) + (fun i => (y i:ℝ)-(x i:ℝ)) := by
        funext i; simp [sub_add_sub_cancel]
      rw [heq]
      exact norm_add_le _ _
    linarith
  unfold J
  rw [hz,add_zero]
  refine (hmain e x (fun a h => (hdist e a h).2 he)).trans ?_
  have hkd : D*R ≤ K := by unfold K; nlinarith [mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ D*R)]
  let m := (Nat.card {a:E d // signedUse n r e a ≠ 0}:ℝ)
  have hm : 0 ≤ m := by unfold m; positivity
  calc
    _ = D*R*m*env e.1 x := by unfold m; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul hkd (by linarith : m ≤ 1 + m)
      hm hK.le) (henv e.1 x).le
end TOF
end

section
set_option maxHeartbeats 1200000 in
open scoped Classical in
private theorem hct7p0 : (∀ d:ℕ,3 ≤ d →
 let X:=Fin d → ℤ
 let E:=X×Fin d
 let ρ:=fun x y:X => ‖fun i => (x i:ℝ)-(y i:ℝ)‖
 let edgeTip:=fun e:E => Function.update e.1 e.2 (e.1 e.2+1)
 let prev:=fun (x:X) (i:Fin d) => Function.update x i (x i-1)
 let nn:=fun x y:X => ∑ i,(x i-y i).natAbs=1
 let div:=fun (f:E → ℝ) (x:X) => ∑ i,(f (x,i)-f (prev x i,i))
 let env:=fun x y:X => (1+ρ x y)^((1:ℝ)-(d:ℝ))
 let F:=fun (y:X) (e:E) => if ∀ i,y i ≤ e.1 i then
     let n:=∑ i,(e.1 i-y i).toNat
     (((e.1 e.2-y e.2).toNat+1:ℕ):ℝ)/
       ((n+d:ℕ):ℝ)/((Nat.choose (n+d-1) (d-1):ℕ):ℝ)
   else 0
 let sign:=fun (e:E) (u v:X) => if u=e.1 ∧ v=edgeTip e then (1:ℝ) else if v=e.1 ∧ u=edgeTip e then -1 else 0
 let signedUse:=fun (n:E → ℕ) (r:E → ℕ → X) (e b:E) => ∑ k∈Finset.range (n b),sign e (r b k) (r b (k+1))
 (∃ C:ℝ,0 < C ∧ (∀ y x:X,div (F y) x=if x=y then 1 else 0) ∧
   (∀ y:X,∀ e:E,0 ≤ F y e ∧ F y e ≤ C*env e.1 y) ∧
   ∀ x y:X,Summable (fun e:E => env e.1 x*env e.1 y) ∧
     (∑' e:E,env e.1 x*env e.1 y) ≤ C*(1+ρ x y)^((2:ℝ)-(d:ℝ))) ∧
 ∀ C:ℝ,1 ≤ C → ∃ K:ℝ,0 < K ∧
 ∀ (B:Finset X) (x y:X) (A:ℝ) (ψ:X → X)
 (n:E → ℕ) (r:E → ℕ → X) (l:ℕ) (b:ℕ → X),
 C ≤ A → ρ y x ≤ A → y∉B →
 (∀ z:X,Set.Finite {w:X | ψ w=z}) →
 (∀ e:E,r e 0=ψ e.1 ∧ r e (n e)=ψ (edgeTip e) ∧
   (∀ k ≤ n e,r e k∉B) ∧ (∀ k < n e,nn (r e k) (r e (k+1))) ∧
   Set.InjOn (r e) (Set.Iic (n e))) →
 (∀ e:E,Set.Finite {a:E | signedUse n r e a≠0}) →
 b 0=y → b l=ψ y → (l:ℝ) ≤ C →
 (∀ k ≤ l,b k∉B ∧ ρ (b k) y ≤ C) → (∀ k < l,nn (b k) (b (k+1))) →
 (∀ e:E,ρ e.1 x ≤ 4*A → (Nat.card {a:E // signedUse n r e a≠0}:ℝ) ≤ C) →
 (∀ e a:E,signedUse n r e a≠0 →
   (ρ e.1 x ≤ 4*A → 1+ρ e.1 y ≤ C*(1+ρ a.1 y)) ∧
   (4*A < ρ e.1 x → 1+ρ e.1 x ≤ C*(1+ρ a.1 y))) →
 let J:=fun e:E => (∑' a:E,F y a*signedUse n r e a)+
   ∑ k∈Finset.range l,sign e (b k) (b (k+1))
 (∀ z:X,div J z=if z=y then 1 else 0) ∧
 (∀ e:E,e.1∈B ∨ edgeTip e∈B → J e=0) ∧
 (∀ e:E,ρ e.1 x ≤ 4*A → |J e| ≤ K*env e.1 y) ∧
 ∀ e:E,4*A < ρ e.1 x → |J e| ≤ K*(1+(Nat.card {a:E // signedUse n r e a≠0}:ℝ))*env e.1 x) := by
  classical
  intro d hd X E ρ edgeTip prev nn div env F sign signedUse
  obtain ⟨B,hB,hdiv,hb⟩ := TOF.flow d hd
  obtain ⟨D,hD,hconv⟩ := TOF.conv d hd
  constructor
  · refine ⟨max B D,hB.trans_le (le_max_left _ _),hdiv,?_,?_⟩
    · intro y e
      refine ⟨(hb y e).1,(hb y e).2.trans ?_⟩
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by unfold TOF.env TOF.ρ;positivity)
    · intro x y
      refine ⟨(hconv x y).1,(hconv x y).2.trans ?_⟩
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by unfold TOF.ρ;positivity)
  intro C hC
  obtain ⟨K,hK,hdec⟩ := TOF.decay d hd B hB hb C hC
  refine ⟨K,hK,?_⟩
  intro S x y A ψ n r l b h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  exact ⟨TOF.route d hd hdiv C hC S x y A ψ n r l b h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13,
    hdec S x y A ψ n r l b h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13⟩
end
end

theorem Conjectures.EdgePublic.TothOrthantUnitFlowAndRoutedDivergence : (by
  classical
  exact (∀ d:ℕ,3 ≤ d →
 let X:=Fin d → ℤ
 let E:=X×Fin d
 let ρ:=fun x y:X => ‖fun i => (x i:ℝ)-(y i:ℝ)‖
 let edgeTip:=fun e:E => Function.update e.1 e.2 (e.1 e.2+1)
 let prev:=fun (x:X) (i:Fin d) => Function.update x i (x i-1)
 let nn:=fun x y:X => ∑ i,(x i-y i).natAbs=1
 let div:=fun (f:E → ℝ) (x:X) => ∑ i,(f (x,i)-f (prev x i,i))
 let env:=fun x y:X => (1+ρ x y)^((1:ℝ)-(d:ℝ))
 let F:=fun (y:X) (e:E) => if ∀ i,y i ≤ e.1 i then
     let n:=∑ i,(e.1 i-y i).toNat
     (((e.1 e.2-y e.2).toNat+1:ℕ):ℝ)/
       ((n+d:ℕ):ℝ)/((Nat.choose (n+d-1) (d-1):ℕ):ℝ)
   else 0
 let sign:=fun (e:E) (u v:X) => if u=e.1 ∧ v=edgeTip e then (1:ℝ) else if v=e.1 ∧ u=edgeTip e then -1 else 0
 let signedUse:=fun (n:E → ℕ) (r:E → ℕ → X) (e b:E) => ∑ k∈Finset.range (n b),sign e (r b k) (r b (k+1))
 (∃ C:ℝ,0 < C ∧ (∀ y x:X,div (F y) x=if x=y then 1 else 0) ∧
   (∀ y:X,∀ e:E,0 ≤ F y e ∧ F y e ≤ C*env e.1 y) ∧
   ∀ x y:X,Summable (fun e:E => env e.1 x*env e.1 y) ∧
     (∑' e:E,env e.1 x*env e.1 y) ≤ C*(1+ρ x y)^((2:ℝ)-(d:ℝ))) ∧
 ∀ C:ℝ,1 ≤ C → ∃ K:ℝ,0 < K ∧
 ∀ (B:Finset X) (x y:X) (A:ℝ) (ψ:X → X)
 (n:E → ℕ) (r:E → ℕ → X) (l:ℕ) (b:ℕ → X),
 C ≤ A → ρ y x ≤ A → y∉B →
 (∀ z:X,Set.Finite {w:X | ψ w=z}) →
 (∀ e:E,r e 0=ψ e.1 ∧ r e (n e)=ψ (edgeTip e) ∧
   (∀ k ≤ n e,r e k∉B) ∧ (∀ k < n e,nn (r e k) (r e (k+1))) ∧
   Set.InjOn (r e) (Set.Iic (n e))) →
 (∀ e:E,Set.Finite {a:E | signedUse n r e a≠0}) →
 b 0=y → b l=ψ y → (l:ℝ) ≤ C →
 (∀ k ≤ l,b k∉B ∧ ρ (b k) y ≤ C) → (∀ k < l,nn (b k) (b (k+1))) →
 (∀ e:E,ρ e.1 x ≤ 4*A → (Nat.card {a:E // signedUse n r e a≠0}:ℝ) ≤ C) →
 (∀ e a:E,signedUse n r e a≠0 →
   (ρ e.1 x ≤ 4*A → 1+ρ e.1 y ≤ C*(1+ρ a.1 y)) ∧
   (4*A < ρ e.1 x → 1+ρ e.1 x ≤ C*(1+ρ a.1 y))) →
 let J:=fun e:E => (∑' a:E,F y a*signedUse n r e a)+
   ∑ k∈Finset.range l,sign e (b k) (b (k+1))
 (∀ z:X,div J z=if z=y then 1 else 0) ∧
 (∀ e:E,e.1∈B ∨ edgeTip e∈B → J e=0) ∧
 (∀ e:E,ρ e.1 x ≤ 4*A → |J e| ≤ K*env e.1 y) ∧
 ∀ e:E,4*A < ρ e.1 x → |J e| ≤ K*(1+(Nat.card {a:E // signedUse n r e a≠0}:ℝ))*env e.1 x)) := by
  exact hct7p0
