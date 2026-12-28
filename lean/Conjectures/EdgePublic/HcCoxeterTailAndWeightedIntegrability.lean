import Mathlib

section
section

namespace CX

private lemma geo {q c:ℝ} (hq:1<q) (hc:0<c) :
    ∃ A:ℝ, 0<A ∧ ∀ S:Finset ℕ, (∑ j ∈ S, q^(-c*(j:ℝ))) ≤ A := by
  have hq0 := zero_lt_one.trans hq
  have h : Summable (fun j:ℕ => q^(-c*(j:ℝ))) := by
    simp_rw [Real.rpow_mul_natCast hq0.le]
    exact summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith))
  refine ⟨|∑' j:ℕ, q^(-c*(j:ℝ))|+1, by positivity, fun S => ?_⟩
  exact (h.sum_le_tsum S (fun _ _ => by positivity)).trans
    ((le_abs_self _).trans (by linarith))

private lemma poly_sum {q R l₀:ℝ} {a N:ℕ}
    (hq:1<q) (ha:0<a) (hN:0<N) (hR:l₀≤R) :
    let E := fun l:ℕ => if R=l₀ ∧ a=1 then (0:ℝ) else
      (1+(l:ℝ))^(if R=l₀ then a-2 else a-1)
    let δ := (R-l₀)*(2*(N:ℝ))
    ∃ B:ℝ, 0<B ∧ ∀ n:ℕ, (∑ j∈Finset.range (n/(2*N)+1),
      E (n-2*N*j) * q^(-δ*(j:ℝ))) ≤ B*(1+(n:ℝ))^(a-1) := by
  intro E δ
  have hq0 := zero_lt_one.trans hq
  by_cases h : R=l₀
  · refine ⟨1,zero_lt_one,fun n => ?_⟩
    by_cases h1 : a=1
    · simp [E,h,h1]
    have hd : δ = 0 := by simp [δ,h]
    calc
      _ ≤ ∑ _j∈Finset.range (n/(2*N)+1), (1+(n:ℝ))^(a-2) := by
        refine Finset.sum_le_sum fun j _ => ?_
        simp only [E,h,h1,hd,neg_zero,zero_mul,Real.rpow_zero,mul_one,
          and_false,↓reduceIte]
        gcongr
        exact Nat.sub_le _ _
      _ = ((n/(2*N):ℕ)+1:ℝ) * (1+(n:ℝ))^(a-2) := by simp
      _ ≤ (1+(n:ℝ)) * (1+(n:ℝ))^(a-2) := by
        rw [add_comm 1]
        gcongr
        exact Nat.div_le_self _ _
      _ = _ := by rw [one_mul, show a-1=a-2+1 by omega,pow_succ']
  · have hδ : 0 < δ := mul_pos (sub_pos.mpr (lt_of_le_of_ne hR (Ne.symm h))) (by positivity)
    obtain ⟨B,hB,hb⟩ := geo hq hδ
    refine ⟨B,hB,fun n => ?_⟩
    rw [mul_comm B]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hb (Finset.range (n/(2*N)+1))) (by positivity))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [E,h,false_and,↓reduceIte]
    gcongr
    exact Nat.sub_le _ _

set_option maxHeartbeats 500000 in
theorem headBound (q l₀ R : ℝ) (a d N : ℕ) (V : ℤ → ℝ) (hq:1<q) (ha:0<a)
    (hN:0<N) (hR:l₀≤R) (hr:R=((d:ℝ)-N)/(2*N))
    (hb:∃ C c:ℝ,0<C ∧ 0<c ∧ ∀ l:ℕ,V l≤C*(q^(-(l₀+c)*l)+
      (if R=l₀ ∧ a=1 then 0 else (1+(l:ℝ))^(if R=l₀ then a-2 else a-1)*q^(-l₀*l)))) :
    let tail:=fun (n j:ℕ) => q^(-((d:ℝ)-N)*j)*V ((n:ℤ)-2*N*j)
    ∃ C:ℝ,0<C ∧ ∀ n:ℕ, (∑ j∈Finset.range (n/(2*N)+1),tail n j)≤
      C*(1+(n:ℝ))^(a-1)*q^(-l₀*n) := by
  intro tail
  obtain ⟨C,c,hC,hc,hV⟩ := hb
  obtain ⟨A,hA,hg⟩ := geo hq hc
  obtain ⟨B,hB,hp⟩ := poly_sum hq ha hN hR
  refine ⟨C*(A+B),by positivity,fun n => ?_⟩
  let E := fun l:ℕ => if R=l₀ ∧ a=1 then (0:ℝ) else
    (1+(l:ℝ))^(if R=l₀ then a-2 else a-1)
  let δ := (R-l₀)*(2*(N:ℝ))
  let J := Finset.range (n/(2*N)+1)
  let m := fun j:ℕ => n-2*N*j
  have hq0 := zero_lt_one.trans hq
  have hδ : 0 ≤ δ := mul_nonneg (sub_nonneg.mpr hR) (by positivity)
  have hR' : (d:ℝ)-N = R*(2*N) := (eq_div_iff (by positivity)).mp hr |>.symm
  have hle (j) (hj:j∈J) : 2*N*j ≤ n := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le (by positivity)).mp (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  have hinj : Set.InjOn m (J:Set ℕ) := by
    intro j hj k hk he
    have hj' := hle j hj
    have hk' := hle k hk
    unfold m at he
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0<2*N) (by omega)
  have hsum : (∑ j∈J, q^(-c*(m j:ℝ))) ≤ A := by
    have h := hg (J.image m)
    rwa [Finset.sum_image hinj] at h
  have hpt (j) (hj:j∈J) : tail n j ≤
      C*q^(-l₀*(n:ℝ))*(q^(-c*(m j:ℝ)) + E (m j)*q^(-δ*(j:ℝ))) := by
    have hm : (m j:ℝ) = (n:ℝ)-2*N*j := by
      unfold m
      rw [Nat.cast_sub (hle j hj)]
      push_cast
      rfl
    have hmi : (m j:ℤ) = (n:ℤ)-2*N*j := by
      unfold m
      rw [Nat.cast_sub (hle j hj)]
      push_cast
      rfl
    have hrel : q^(-((d:ℝ)-N)*j)*q^(-l₀*(m j:ℝ)) = q^(-l₀*(n:ℝ))*q^(-δ*(j:ℝ)) := by
      rw [← Real.rpow_add hq0,← Real.rpow_add hq0,hR',hm]
      unfold δ
      congr 1
      ring
    have hu : V (m j) ≤ C*(q^(-l₀*(m j:ℝ)) * (q^(-c*(m j:ℝ))+E (m j))) := by
      refine (hV _).trans_eq ?_
      rw [mul_add (q^(-l₀*(m j:ℝ))),← Real.rpow_add hq0,show -l₀*(m j:ℝ)+ -c*(m j:ℝ) = -(l₀+c)*(m j:ℝ) by ring]
      unfold E
      split <;> ring
    unfold tail
    rw [← hmi]
    refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_
    calc
      _ = C*q^(-l₀*(n:ℝ))*(q^(-δ*(j:ℝ))*q^(-c*(m j:ℝ))+E (m j)*q^(-δ*(j:ℝ))) := by
        rw [mul_left_comm,← mul_assoc _ (q^(-l₀*(m j:ℝ))),hrel]
        ring
      _ ≤ _ := by
        have hsmall : q^(-δ*(j:ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hq.le
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ) (by positivity))
        exact mul_le_mul_of_nonneg_left
          (add_le_add_left (mul_le_of_le_one_left (by positivity) hsmall) _) (by positivity)
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib]
  have hA' : A ≤ A*(1+(n:ℝ))^(a-1) :=
    le_mul_of_one_le_right hA.le (one_le_pow₀ (by simp))
  exact (mul_le_mul_of_nonneg_left (add_le_add (hsum.trans hA') (hp n))
    (by positivity : 0 ≤ C*q^(-l₀*(n:ℝ)))).trans_eq (by ring)

end CX

end

section
namespace CX
open MeasureTheory Set Filter

private theorem locDecay {q C γ θ : ℝ} (hq : 1 < q) (hC : 0 < C) (h : θ < γ) (b : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ,
      C*(1+(n:ℝ))^b*q^(-γ*(n:ℝ)) ≤ A*q^(-θ*(n:ℝ)) := by
  have hq0 := zero_lt_one.trans hq
  have ht : Tendsto (fun n:ℕ => 1+(n:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => by simp) tendsto_natCast_atTop_atTop
  obtain ⟨A,hA⟩ := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (b:ℝ)
    ((γ-θ)*Real.log q) (mul_pos (sub_pos.mpr h) (Real.log_pos hq))).comp ht).bddAbove_range
  refine ⟨C*(|A|+1)*q^(γ-θ),by positivity,?_⟩
  intro n
  have hA' : (1+(n:ℝ))^b * q^(-(γ-θ)*(1+(n:ℝ))) ≤ |A|+1 := by
    rw [← Real.rpow_natCast,Real.rpow_def_of_pos hq0,
      show Real.log q * (-(γ-θ)*(1+(n:ℝ))) = -((γ-θ)*Real.log q)*(1+(n:ℝ)) by ring]
    exact (hA (Set.mem_range_self n)).trans ((le_abs_self _).trans (by linarith))
  calc
    _ = C*((1+(n:ℝ))^b * q^(-(γ-θ)*(1+(n:ℝ))))*q^(γ-θ)*q^(-θ*(n:ℝ)) := by
      rw [← mul_assoc C,mul_assoc (C*_ * _) _,mul_assoc (C * (1+(n:ℝ))^b),
        ← Real.rpow_add hq0,← Real.rpow_add hq0]
      congr 2
      ring
    _ ≤ _ := by gcongr

private theorem locCombine {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y]
    (ν : Measure Y) (K : Set Y) (hK : IsCompact K)
    (S : ℕ → Set Y) (q e : ℝ) (hq : 1 < q) (T : ℕ → ℝ) (hT : ∀ n, 0 ≤ T n)
    (h : ∀ x ∈ K, ∃ (U : Set Y) (C c : ℝ), IsOpen U ∧ x ∈ U ∧ 0 < C ∧ 0 < c ∧
      ∀ n : ℕ, ν.real ((K ∩ U) ∩ S n) ≤ C*(q^(-(e+c)*n)+T n)) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ n : ℕ, ν.real (K ∩ S n) ≤ C*(q^(-(e+c)*n)+T n) := by
  classical
  choose U A b ho hx hA hb hm using fun x : K => h x x.property
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover U ho (fun x hy =>
    mem_iUnion.mpr ⟨⟨x,hy⟩,hx ⟨x,hy⟩⟩)
  have hmin (t : Finset K) : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ t, c ≤ b x := by
    induction t using Finset.induction_on with
    | empty => exact ⟨1,by norm_num,by simp⟩
    | @insert i t _ ih =>
      obtain ⟨c,hc,hc'⟩ := ih
      refine ⟨min c (b i),lt_min hc (hb i),?_⟩
      intro x hx'
      rcases Finset.mem_insert.mp hx' with rfl | ht
      · exact min_le_right _ _
      exact (min_le_left _ _).trans (hc' x ht)
  obtain ⟨c,hc,hc'⟩ := hmin s
  have hsum : 0 ≤ ∑ i ∈ s, A i := Finset.sum_nonneg (fun i _ => (hA i).le)
  refine ⟨(∑ i ∈ s, A i)+1,c,by positivity,hc,?_⟩
  intro n
  let F := fun i : K => (K ∩ U i) ∩ S n
  have heq : K ∩ S n = ⋃ i ∈ s, F i := by
    ext y
    constructor
    · rintro ⟨hy,hn⟩
      obtain ⟨i,hi,hy'⟩ := mem_iUnion₂.mp (hs hy)
      exact mem_iUnion₂.mpr ⟨i,hi,⟨hy,hy'⟩,hn⟩
    · intro hy
      obtain ⟨i,_,⟨hy,_⟩,hn⟩ := mem_iUnion₂.mp hy
      exact ⟨hy,hn⟩
  have hq' := zero_lt_one.trans hq
  rw [heq]
  refine (measureReal_biUnion_finset_le s F).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (add_nonneg (Real.rpow_nonneg hq'.le _) (hT n)))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  apply (hm i n).trans
  exact mul_le_mul_of_nonneg_left (add_le_add_left
    (Real.rpow_le_rpow_of_exponent_le hq.le
      (mul_le_mul_of_nonneg_right (by linarith [hc' i hi]) (Nat.cast_nonneg n))) _) (hA i).le

open scoped Classical in
theorem localBound : ∀ (I Y:Type) [Fintype I] [Nonempty I] [TopologicalSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] (ν:MeasureTheory.Measure Y)
  (K:Set Y) (D:Y → ℝ) (q h:ℝ) (r t:I → ℕ) (N:ℕ),
  let d:ℕ:=(∑ i,r i)+2*N
  let H:=fun i => (t i:ℝ)/r i
  let M:={i | H i=h}
  let a:=M.ncard
  let l₀:ℝ:=1/2+1/h
  let R:=((d:ℝ)-N)/(2*N)
  let mass:=fun (B:Set Y) (l:ℤ) => (ν (B∩{x | |D x| ≤q^(-(l:ℝ))})).toReal
  let V:=mass K
  let _tail:=fun (n j:ℕ) => q^(-((d:ℝ)-N)*j)*V ((n:ℤ)-2*N*j)
  1<q → 0<h → 0<N → (∑ i,t i)=2*N →
  (∀ i,0<r i ∧ 0<t i ∧ H i≤h) → M.Nonempty →
  IsCompact K → ν K<⊤ → Measurable D →
  (∀ x∈K,∃ (U:Set Y) (C h':ℝ) (b:ℕ),
    IsOpen U ∧ x∈U ∧ 0<C ∧ 0≤h' ∧ h'≤h ∧
    (h'=0 → ∃ m:ℕ,∀ l:ℕ,m≤l → mass (K∩U) l=0) ∧
    (0<h' → 0<b ∧ ∀ l:ℕ,mass (K∩U) l≤C*(1+(l:ℝ))^(b-1)*q^(-(1/2+1/h')*l)) ∧
    (h'=h → ∃ J:Set I,J⊆M ∧ J.ncard=b ∧ (M=Set.univ → J≠M))) →
  l₀≤R → (R=l₀ ↔ ∀ i,H i=h) → 0<a →
  (∃ C c:ℝ,0<C ∧ 0<c ∧ ∀ l:ℕ,
     V l≤C*(q^(-(l₀+c)*l)+
       (if R=l₀ ∧ a=1 then 0 else
        (1+(l:ℝ))^(if R=l₀ then a-2 else a-1)*q^(-l₀*l)))) := by
  classical
  intro I Y _ _ _ _ _ ν K D q h r t N d H M a l₀ R mass V tail
    hq hh _ _ _ _ hK hν _ hloc _ hR _
  let T := fun n : ℕ => if R=l₀ ∧ a=1 then (0:ℝ) else
    (1+(n:ℝ))^(if R=l₀ then a-2 else a-1)*q^(-l₀*n)
  have hq' := zero_lt_one.trans hq
  have hT (n : ℕ) : 0 ≤ T n := by unfold T;split <;> positivity
  apply locCombine ν K hK (fun n : ℕ => {x | |D x| ≤ q^(-(((n:ℤ):ℝ)))}) q l₀ hq T hT
  intro x hx
  obtain ⟨U,C,h',b,ho,hxU,hC,hh',hle,hz,hp,he⟩ := hloc x hx
  rcases hh'.eq_or_lt with hzero|hpos
  · obtain ⟨m,hm⟩ := hz hzero.symm
    let A := (ν.real K + 1) / q^(-(l₀+1)*(m:ℝ))
    have hA : 0 < A := by unfold A; positivity
    refine ⟨U,A,1,ho,hxU,hA,one_pos,?_⟩
    intro n
    change mass (K ∩ U) n ≤ A * (q^(-(l₀+1)*(n:ℝ))+T n)
    rcases le_total m n with hmn|hnm
    · rw [hm n hmn]
      exact mul_nonneg hA.le (add_nonneg (Real.rpow_nonneg hq'.le _) (hT _))
    have hl : 0 ≤ l₀ + 1 := by unfold l₀; positivity
    have hmon : q^(-(l₀+1)*(m:ℝ)) ≤ q^(-(l₀+1)*(n:ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hq.le
        (mul_le_mul_of_nonpos_left (by exact_mod_cast hnm) (neg_nonpos.mpr hl))
    have hb : mass (K ∩ U) n ≤ ν.real K :=
      measureReal_mono (inter_subset_left.trans inter_subset_left) hν.ne
    apply (hb.trans (le_add_of_nonneg_right zero_le_one)).trans
    have heq : A * q^(-(l₀+1)*(m:ℝ)) = ν.real K + 1 := div_mul_cancel₀ _ (by positivity)
    exact heq.ge.trans (mul_le_mul_of_nonneg_left
      (hmon.trans (le_add_of_nonneg_right (hT _))) hA.le)
  obtain ⟨hb,hb'⟩ := hp hpos
  rcases hle.lt_or_eq with hlt|heq
  · let γ := 1/2 + 1/h'
    have hlt' : l₀ < γ := by
      unfold l₀ γ
      exact add_lt_add_right (one_div_lt_one_div_of_lt hpos hlt) _
    let c := (γ-l₀)/2
    have hc : 0 < c := by unfold c;linarith
    obtain ⟨A,hA,hA'⟩ := locDecay hq hC (show l₀+c < γ by unfold c;linarith) (b-1)
    refine ⟨U,A,c,ho,hxU,hA,hc,?_⟩
    intro n
    exact (hb' n).trans ((hA' n).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (hT n)) hA.le))
  obtain ⟨J,hJ,hJb,hJ'⟩ := he heq
  have hba : b ≤ a := hJb ▸ ncard_le_ncard hJ
  have hlt (hr : R = l₀) : b < a := by
    have hM : M = univ := eq_univ_of_forall (hR.mp hr)
    rw [← hJb]
    exact ncard_lt_ncard (ssubset_of_subset_of_ne hJ (hJ' hM))
  have hn : ¬(R=l₀ ∧ a=1) := by rintro ⟨hr,ha⟩;have := hlt hr;omega
  have hpow : b-1 ≤ if R=l₀ then a-2 else a-1 := by
    split
    · have := hlt (by assumption)
      omega
    omega
  refine ⟨U,C,1,ho,hxU,hC,one_pos,?_⟩
  intro n
  refine (hb' n).trans ?_
  rw [heq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC.le
  refine le_trans ?_ (le_add_of_nonneg_left (Real.rpow_nonneg hq'.le _))
  unfold T
  rw [ite_eq_right hn]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by simp) hpow)
    (Real.rpow_nonneg hq'.le _)

end CX

end

section
namespace CX

theorem series (q L:ℝ) (a d N:ℕ) (V:ℤ→ℝ) (hq:1<q) :
    let tail:=fun (n j:ℕ) => q^(-((d:ℝ)-N)*j)*V ((n:ℤ)-2*N*j)
    (∀ n:ℕ,Summable (tail n)) →
    (∃ C:ℝ,0<C ∧ ∀ n:ℕ,
      (∑' j:ℕ,tail n (n/(2*N)+1+j))≤C*q^(-L*n) ∧
      (∑ j∈Finset.range (n/(2*N)+1),tail n j)≤C*(1+(n:ℝ))^(a-1)*q^(-L*n)) →
    ∀ (g:ℕ → ℕ → ℝ) (B:ℕ → ℝ) (M:ℝ),0<M →
    (∀ n,HasSum (fun j:ℕ => q^(-((d*j:ℕ):ℝ))*g n j) (B n)) →
    (∀ n j,|g n j| ≤M*q^((N*j:ℕ):ℝ)*V ((n:ℤ)-2*N*j)) →
    ∃ C:ℝ,0<C ∧ ∀ n,|B n| ≤C*(1+(n:ℝ))^(a-1)*q^(-L*n) := by
  intro tail hs hc g B M hM hb hg
  obtain ⟨C,hC,hc⟩ := hc
  have hq' : 0 < q := by linarith
  refine ⟨2*M*C,by positivity,fun n => ?_⟩
  let f := fun j:ℕ => q^(-((d*j:ℕ):ℝ))*g n j
  have h (j:ℕ) : ‖f j‖ ≤ M * tail n j := by
    unfold f
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hq' _)]
    refine (mul_le_mul_of_nonneg_left (hg n j) (by positivity)).trans_eq ?_
    unfold tail
    push_cast
    rw [show -((d:ℝ)-N)*j = -(d*j:ℝ) + (N*j:ℝ) by ring, Real.rpow_add hq']
    ring
  have hm := (hs n).mul_left M
  have hn := Summable.of_nonneg_of_le (fun j => norm_nonneg _) h hm
  have htot : |B n| ≤ M*(∑' j, tail n j) := by
    rw [← (hb n).tsum_eq,← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm hn).trans ((hn.tsum_le_tsum h hm).trans_eq tsum_mul_left)
  obtain ⟨hr,hf⟩ := hc n
  let k := n/(2*N)+1
  have eq := (hs n).sum_add_tsum_nat_add k
  rw [show (fun i => tail n (i+k)) = fun i => tail n (k+i) from funext fun i => by rw [add_comm i]] at eq
  have h1 : C*q^(-L*n) ≤ C*(1+(n:ℝ))^(a-1)*q^(-L*n) := by
    gcongr
    exact le_mul_of_one_le_right hC.le (one_le_pow₀ (by simp))
  rw [← eq] at htot
  refine htot.trans ((mul_le_mul_of_nonneg_left (add_le_add hf (hr.trans h1)) hM.le).trans_eq ?_)
  ring
end CX

end

section

namespace CX
open Finset

theorem slope {I:Type} [Fintype I] (h:ℝ) (r t:I → ℕ) (N:ℕ)
    (hh:0<h) (hN:0<N) (ht:(∑ i,t i)=2*N)
    (hr : ∀ i, 0<r i ∧ 0<t i ∧ (t i:ℝ)/r i≤h) :
    let d:ℕ := (∑ i,r i)+2*N
    let L:ℝ := 1/2+1/h
    let R := ((d:ℝ)-N)/(2*N)
    L≤R ∧ (R=L ↔ ∀ i, (t i:ℝ)/r i=h) := by
  intro d L R
  have H (i:I) : (0:ℝ)<r i := by exact_mod_cast (hr i).1
  have hw (i:I) (_ : i ∈ (univ:Finset I)) : (t i:ℝ) ≤ h*r i :=
    (div_le_iff₀ (H i)).mp (hr i).2.2
  have ht' : ∑ i,(t i:ℝ) = 2*N := by exact_mod_cast ht
  have hd : (d:ℝ) = (∑ i,(r i:ℝ)) + 2*N := by unfold d;push_cast;rfl
  have he : (2*(N:ℝ)*h)*(R-L) = (∑ i,h*r i) - ∑ i,(t i:ℝ) := by
    unfold R L
    rw [hd,← Finset.mul_sum,ht']
    field_simp
    ring
  have hp : 0 < 2*(N:ℝ)*h := by positivity
  refine ⟨sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hp).mp
    (he.ge.trans' (sub_nonneg.mpr (Finset.sum_le_sum hw)))),?_⟩
  have hz : R=L ↔ (∑ i,(t i:ℝ)) = ∑ i,h*r i := by
    rw [← sub_eq_zero,← mul_eq_zero_iff_right hp.ne',mul_comm (R-L),he,sub_eq_zero,eq_comm]
  rw [hz,Finset.sum_eq_sum_iff_of_le hw]
  exact ⟨fun eq i => (div_eq_iff (H i).ne').mpr (eq i (mem_univ _)),
    fun eq i _ => (div_eq_iff (H i).ne').mp (eq i)⟩

theorem rearBound (q L:ℝ) (d N:ℕ) (V:ℤ→ℝ) (hq:1<q) (hL:0<L) (hN:0<N)
    (hr:L≤((d:ℝ)-N)/(2*N)) (hv:∀ m,0≤V m)
    (hb:∃ C:ℝ,0<C ∧ ∀ l:ℤ,l<0 → V l≤C) :
    let tail:=fun (n j:ℕ) => q^(-((d:ℝ)-N)*j)*V ((n:ℤ)-2*N*j)
    ∃ C:ℝ,0<C ∧ ∀ n:ℕ,Summable (tail n) ∧
      (∑' j:ℕ,tail n (n/(2*N)+1+j))≤C*q^(-L*n) := by
  intro tail
  obtain ⟨B,hB,hb'⟩ := hb
  have hq' : 0<q := by linarith
  have hN' : 0 < 2*(N:ℝ) := by positivity
  have hD := (le_div_iff₀ hN').mp hr
  have hd : 0 < (d:ℝ)-N := (mul_pos hL hN').trans_le hD
  let v := q^(-((d:ℝ)-N))
  have hp : 0<v := Real.rpow_pos_of_pos hq' _
  have hv' : v<1 := Real.rpow_lt_one_of_one_lt_of_neg hq (neg_neg_of_pos hd)
  refine ⟨B*(1-v)⁻¹,by have : 0<1-v := by linarith
                       positivity,fun n => ?_⟩
  let k := n/(2*N)+1
  have hk : n < 2*N*k := Nat.lt_mul_div_succ n (by positivity)
  have hk' : (n:ℝ) < 2*N*k := by exact_mod_cast hk
  have h0 (j:ℕ) : 0 ≤ tail n (k+j) :=
    mul_nonneg (Real.rpow_nonneg hq'.le _) (hv _)
  have h1 (j:ℕ) : tail n (k+j) ≤ B*q^(-L*n)*v^j := by
    have hj : n < 2*N*(k+j) := hk.trans_le (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
    have hneg : (n:ℤ)-2*N*(↑(k+j):ℤ) < 0 := sub_neg.mpr (by exact_mod_cast hj)
    have hpw : q^(-((d:ℝ)-N)*k) ≤ q^(-L*n) := by
      apply Real.rpow_le_rpow_of_exponent_le hq.le
      linarith only [mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg (α:=ℝ) k),
        mul_le_mul_of_nonneg_left hk'.le hL.le]
    unfold tail
    rw [Nat.cast_add,mul_add, Real.rpow_add hq', Real.rpow_mul_natCast hq'.le _ j]
    calc
      _ ≤ q^(-L*n)*v^j*B :=
        mul_le_mul (mul_le_mul_of_nonneg_right hpw (by positivity)) (hb' _ hneg)
          (hv _) (by positivity)
      _ = _ := by ring
  have hs := (summable_geometric_of_lt_one hp.le hv').mul_left (B*q^(-L*n))
  have hs' := Summable.of_nonneg_of_le h0 h1 hs
  constructor
  · apply (summable_nat_add_iff k).mp
    simpa only [Nat.add_comm k] using hs'
  refine (hs'.tsum_le_tsum h1 hs).trans_eq ?_
  rw [tsum_mul_left,tsum_geometric_of_lt_one hp.le hv']
  ring
end CX

end

open MeasureTheory

open scoped Classical in
private theorem hc27p0 : ((∀ (I Y:Type) [Fintype I] [Nonempty I] [TopologicalSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] (ν:MeasureTheory.Measure Y)
  (K:Set Y) (D:Y → ℝ) (q h:ℝ) (r t:I → ℕ) (N:ℕ),
  let d:ℕ:=(∑ i,r i)+2*N
  let H:=fun i => (t i:ℝ)/r i
  let M:={i | H i=h}
  let a:=M.ncard
  let l₀:ℝ:=1/2+1/h
  let R:=((d:ℝ)-N)/(2*N)
  let mass:=fun (B:Set Y) (l:ℤ) => (ν (B∩{x | |D x| ≤q^(-(l:ℝ))})).toReal
  let V:=mass K
  let tail:=fun (n j:ℕ) => q^(-((d:ℝ)-N)*j)*V ((n:ℤ)-2*N*j)
  1<q → 0<h → 0<N → (∑ i,t i)=2*N →
  (∀ i,0<r i ∧ 0<t i ∧ H i≤h) → M.Nonempty →
  IsCompact K → ν K<⊤ → Measurable D →
  (∀ x∈K,∃ (U:Set Y) (C h':ℝ) (b:ℕ),
    IsOpen U ∧ x∈U ∧ 0<C ∧ 0≤h' ∧ h'≤h ∧
    (h'=0 → ∃ m:ℕ,∀ l:ℕ,m≤l → mass (K∩U) l=0) ∧
    (0<h' → 0<b ∧ ∀ l:ℕ,mass (K∩U) l≤C*(1+(l:ℝ))^(b-1)*q^(-(1/2+1/h')*l)) ∧
    (h'=h → ∃ J:Set I,J⊆M ∧ J.ncard=b ∧ (M=Set.univ → J≠M))) →
  l₀≤R ∧ (R=l₀ ↔ ∀ i,H i=h) ∧
  (∃ C:ℝ,0<C ∧ ∀ l:ℤ,l<0 → V l≤C) ∧
  (∃ C c:ℝ,0<C ∧ 0<c ∧ ∀ l:ℕ,
     V l≤C*(q^(-(l₀+c)*l)+
       (if R=l₀ ∧ a=1 then 0 else
        (1+(l:ℝ))^(if R=l₀ then a-2 else a-1)*q^(-l₀*l)))) ∧
  (∀ n:ℕ,Summable (tail n)) ∧
  (∃ C:ℝ,0<C ∧ ∀ n:ℕ,
     (∑' j:ℕ,tail n (n/(2*N)+1+j))≤C*q^(-l₀*n) ∧
     (∑ j∈Finset.range (n/(2*N)+1),tail n j)≤C*(1+(n:ℝ))^(a-1)*q^(-l₀*n)) ∧
  ∀ (g:ℕ → ℕ → ℝ) (B:ℕ → ℝ) (L:ℝ),0<L →
    (∀ n,HasSum (fun j:ℕ => q^(-((d*j:ℕ):ℝ))*g n j) (B n)) →
    (∀ n j,|g n j| ≤L*q^((N*j:ℕ):ℝ)*V ((n:ℤ)-2*N*j)) →
    ∃ C:ℝ,0<C ∧ ∀ n,|B n| ≤C*(1+(n:ℝ))^(a-1)*q^(-l₀*n))) := by
  classical
  intro I Y _ _ _ _ _ ν K D q h r t N d H M a l₀ R mass V tail hq hh hN ht hr hm hK hν hmD hl
  have ha : 0<a := hm.ncard_pos
  have hl₀ : 0<l₀ := by unfold l₀;positivity
  have hq' : 0<q := by linarith
  obtain ⟨hR,heq⟩ := CX.slope h r t N hh hN ht hr
  have hneg : ∃ C:ℝ,0<C ∧ ∀ l:ℤ,l<0 → V l≤C := by
    refine ⟨ν.real K+1,by positivity,fun l _ => ?_⟩
    exact (measureReal_mono Set.inter_subset_left hν.ne).trans (by linarith)
  have hlc := CX.localBound I Y ν K D q h r t N hq hh hN ht hr hm hK hν hmD hl hR heq ha
  obtain ⟨C,hC,hhead⟩ := CX.headBound q l₀ R a d N V hq ha hN hR rfl hlc
  obtain ⟨B,hB,hrear⟩ := CX.rearBound q l₀ d N V hq hl₀ hN hR
    (fun _ => ENNReal.toReal_nonneg) hneg
  have hs : ∀ n:ℕ,Summable (tail n) := fun n => (hrear n).1
  have hc : ∃ C:ℝ,0<C ∧ ∀ n:ℕ,
     (∑' j:ℕ,tail n (n/(2*N)+1+j))≤C*q^(-l₀*n) ∧
     (∑ j∈Finset.range (n/(2*N)+1),tail n j)≤C*(1+(n:ℝ))^(a-1)*q^(-l₀*n) := by
    refine ⟨max C B,lt_max_of_lt_left hC,fun n => ⟨(hrear n).2.trans ?_,(hhead n).trans ?_⟩⟩
    · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        (by positivity)
  exact ⟨hR,heq,hneg,hlc,hs,hc,CX.series q l₀ a d N V hq hs hc⟩
end

section
namespace Cx1
open MeasureTheory Set Filter

private theorem geom {q γ : ℝ} (hq : 1 < q) (hg : 0 < γ) (m : ℕ) :
    Summable (fun j : ℕ => (1+(j:ℝ))^m * q^(-γ*(j:ℝ))) := by
  have hq' : 0 < q := by linarith
  let r := q^(-γ)
  have hr : 0 < r := by unfold r; positivity
  have gs : Summable (fun j : ℕ => (j:ℝ)^m * r^j) := by
    apply summable_pow_mul_geometric_of_norm_lt_one
    rw [Real.norm_of_nonneg hr.le]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
  have hs := ((summable_nat_add_iff 1).mpr gs).mul_right r⁻¹
  refine hs.congr (fun j => ?_)
  simp only [Nat.cast_add,Nat.cast_one,pow_succ r j,mul_assoc,mul_inv_cancel₀ hr.ne',mul_one,
    Real.rpow_mul_natCast hq'.le,add_comm (j:ℝ) 1]
  rfl

private theorem stage {q x : ℝ} (hq : 1 < q) (hx : 0 < x) (hx' : x ≤ 1) :
    ∃ n : ℕ, x ≤ q^(-(n:ℝ)) ∧ q^(-(n:ℝ)-1) ≤ x ∧ (n:ℝ)*Real.log q ≤ -Real.log x := by
  have hq' : 0 < q := by linarith
  have hl := Real.log_pos hq
  let n := ⌊-Real.log x / Real.log q⌋₊
  have h1 : (n:ℝ)*Real.log q ≤ -Real.log x :=
    (le_div_iff₀ hl).mp (Nat.floor_le (div_nonneg
      (neg_nonneg.mpr (Real.log_nonpos hx.le hx')) hl.le))
  have h2 : -Real.log x < ((n:ℝ)+1)*Real.log q :=
    (div_lt_iff₀ hl).mp (Nat.lt_floor_add_one _)
  refine ⟨n,?_,?_,h1⟩
  · rw [Real.rpow_def_of_pos hq', ← Real.log_le_iff_le_exp hx]
    linarith
  rw [Real.rpow_def_of_pos hq', ← Real.le_log_iff_exp_le hx]
  linarith

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {C : Set X} {D : X → ℝ}
    {θ : X → ℂ} {q l M : ℝ} {m : ℕ}

private theorem zeroSet (hq : 1 < q) (hl : 0 < l)
    (h : ∀ n : ℕ, μ (C∩{x | |D x| ≤ q^(-(n:ℝ))}) ≤
      ENNReal.ofReal (M*(1+(n:ℝ))^m*q^(-l*n))) :
    μ (C∩{x | D x=0}) = 0 := by
  have ht := ((geom hq hl m).mul_left M).tendsto_atTop_zero
  have hz := ENNReal.tendsto_ofReal ht
  rw [ENNReal.ofReal_zero] at hz
  apply nonpos_iff_eq_zero.mp
  refine ge_of_tendsto hz (Eventually.of_forall fun n => ?_)
  simp only [← mul_assoc]
  apply le_trans _ (h n)
  apply measure_mono
  rintro x ⟨hx,he⟩
  refine ⟨hx,?_⟩
  change D x = 0 at he
  change |D x| ≤ _
  rw [he,abs_zero]
  exact (Real.rpow_pos_of_pos (by linarith : 0 < q) _).le

private theorem negative (hq : 1 < q) (hl : 0 < l) (hM : 0 < M)
    (hfin : μ C < ⊤) (hD : Measurable D) (hd : ∀ x ∈ C, |D x| ≤ M)
    (hC : MeasurableSet C)
    (h : ∀ n : ℕ, μ (C∩{x | |D x| ≤ q^(-(n:ℝ))}) ≤
      ENNReal.ofReal (M*(1+(n:ℝ))^m*q^(-l*n)))
    (α : ℝ) (hα : α < l) : IntegrableOn (fun x => |D x| ^ (-α)) C μ := by
  have hq' : 0 < q := by linarith
  have hf : Measurable (fun x => |D x| ^ (-α)) := by fun_prop
  rcases le_total α 0 with ha|ha
  · apply (integrableOn_const (C := M^(-α)) hfin.ne).mono' hf.aestronglyMeasurable
    filter_upwards [ae_restrict_mem hC] with x hx
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ |D x| ^ (-α))]
    exact Real.rpow_le_rpow (abs_nonneg _) (hd x hx) (by linarith)
  refine ⟨hf.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal
    (ae_of_all _ fun x => by dsimp; positivity)).mpr ?_⟩
  let f := fun x => ENNReal.ofReal (|D x| ^ (-α))
  let U := C ∩ {x | 1 ≤ |D x|}
  let S := fun n : ℕ => C ∩ {x | |D x| ≤ q^(-(n:ℝ)) ∧ q^(-(n:ℝ)-1) ≤ |D x|}
  have hsub : C ≤ᵐ[μ] U ∪ ⋃ n, S n := by
    have hz : ∀ᵐ x ∂μ, x ∉ C∩{x | D x=0} := ae_iff.mpr (by simp only [not_not]; exact zeroSet hq hl h)
    filter_upwards [hz] with x hx
    intro he
    rcases le_total 1 |D x| with h1|h1
    · exact Or.inl ⟨he,h1⟩
    have hx' : D x ≠ 0 := fun hh => hx ⟨he,hh⟩
    obtain ⟨n,hu,hl',_⟩ := stage hq (abs_pos.mpr hx') h1
    exact Or.inr (mem_iUnion.mpr ⟨n,he,hu,hl'⟩)
  have hU : (∫⁻ x in U, f x ∂μ) < ⊤ := by
    apply lt_of_le_of_lt (setLIntegral_mono (measurable_const (a := (1:ENNReal)))
      (fun x hx => ?_))
    · rw [setLIntegral_const,one_mul]
      exact (measure_mono inter_subset_left).trans_lt hfin
    exact ENNReal.ofReal_le_one.mpr (Real.rpow_le_one_of_one_le_of_nonpos hx.2 (by linarith))
  have hb (n : ℕ) : (∫⁻ x in S n, f x ∂μ) ≤ ENNReal.ofReal
      ((M*q^α) * ((1+(n:ℝ))^m * q^(-(l-α)*(n:ℝ)))) := by
    let b := (q^(-(n:ℝ)-1))^(-α)
    have hbp : 0 < b := by unfold b; positivity
    have hc : μ (S n) ≤ ENNReal.ofReal (M*(1+(n:ℝ))^m*q^(-l*n)) :=
      by
        apply le_trans _ (h n)
        apply measure_mono
        exact fun x hx => ⟨hx.1,hx.2.1⟩
    calc
      _ ≤ ∫⁻ _ in S n, ENNReal.ofReal b ∂μ :=
        setLIntegral_mono measurable_const fun x hx => ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow_of_nonpos (by positivity) hx.2.2 (by linarith))
      _ ≤ ENNReal.ofReal b * ENNReal.ofReal (M*(1+(n:ℝ))^m*q^(-l*n)) := by
        rw [setLIntegral_const]
        exact mul_le_mul_right hc _
      _ = _ := by
        rw [← ENNReal.ofReal_mul hbp.le]
        congr 1
        change (q^(-(n:ℝ)-1))^(-α) * _ = _
        rw [← Real.rpow_mul hq'.le,show (-(n:ℝ)-1)*(-α) = α+α*n by ring,
          Real.rpow_add hq',show -(l-α)*(n:ℝ) = α*n+ -l*n by ring,Real.rpow_add hq']
        ring
  apply lt_of_le_of_lt ((lintegral_mono_set' hsub).trans (lintegral_union_le f _ _))
  apply ENNReal.add_lt_top.mpr
  refine ⟨hU,lt_of_le_of_lt ((lintegral_iUnion_le S f).trans (tsum_le_tsum hb)) ?_⟩
  have hs := (geom hq (sub_pos.mpr hα) m).mul_left (M*q^α)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs]
  exact ENNReal.ofReal_lt_top

private theorem weighted (hq : 1 < q) (hl : 0 < l) (hM : 0 < M)
    (hfin : μ C < ⊤) (hD : Measurable D) (hθ : Measurable θ)
    (hd : ∀ x ∈ C, |D x| ≤ M) (hC : MeasurableSet C)
    (ht : ∀ x ∈ C, D x ≠ 0 → ‖θ x‖ * Real.sqrt |D x| ≤ M)
    (h : ∀ n : ℕ, μ (C∩{x | |D x| ≤ q^(-(n:ℝ))}) ≤
      ENNReal.ofReal (M*(1+(n:ℝ))^m*q^(-l*n)))
    (u δ : ℝ) (hu : 0 ≤ u) (hud : u/2+δ < l) :
    IntegrableOn (fun x => ‖θ x‖^u * |D x| ^ (-δ)) C μ := by
  have hi := (negative hq hl hM hfin hD hd hC h _ hud).integrable.const_mul (M^u)
  have hf : Measurable (fun x => ‖θ x‖^u * |D x| ^ (-δ)) := by fun_prop
  apply hi.mono' hf.aestronglyMeasurable
  have hz : ∀ᵐ x ∂μ.restrict C, D x ≠ 0 := by
    rw [ae_iff]
    simp only [not_not]
    rw [Measure.restrict_apply (measurableSet_eq_fun hD measurable_const),inter_comm]
    exact zeroSet hq hl h
  filter_upwards [hz,ae_restrict_mem hC] with x hx hxc
  have hdx := abs_pos.mpr hx
  have hm := Real.rpow_le_rpow (by positivity) (ht x hxc hx) hu
  rw [Real.mul_rpow (norm_nonneg _) (by positivity),← Real.rpow_div_two_eq_sqrt u hdx.le] at hm
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖θ x‖^u * |D x| ^ (-δ))]
  calc
    _ = (‖θ x‖^u * |D x|^(u/2)) * |D x|^(-(u/2+δ)) := by
      rw [mul_assoc,← Real.rpow_add hdx,show u/2 + -(u/2+δ) = -δ by ring]
    _ ≤ _ := mul_le_mul_of_nonneg_right hm (by positivity)

private theorem tails (hq : 1 < q) (hl : 0 < l) (hM : 0 < M) (hfin : μ C < ⊤)
    (ht : ∀ x ∈ C, D x ≠ 0 → ‖θ x‖ * Real.sqrt |D x| ≤ M)
    (h : ∀ n : ℕ, μ (C∩{x | |D x| ≤ q^(-(n:ℝ))}) ≤
      ENNReal.ofReal (M*(1+(n:ℝ))^m*q^(-l*n))) :
    ∃ A : ℝ, 0 < A ∧ ∀ t : ℝ, 0 < t → μ (C ∩ {x | t < ‖θ x‖}) ≤
      ENNReal.ofReal (A*t^(-2*l)*(1+max (Real.log t) 0)^m) := by
  let T := max 1 M
  have hT : 1 ≤ T := le_max_left _ _
  have hTM : M ≤ T := le_max_right _ _
  have hT' : 0 < T := hM.trans_le hTM
  have hq' : 0 < q := by linarith
  have hqL := Real.log_pos hq
  let P := 1+2/Real.log q
  have hP : 0 < P := by unfold P; positivity
  let U := μ.real C*T^(2*l)
  let V := M*P^m*(q^l*T^(2*l))
  have hU : 0 ≤ U := by unfold U; positivity
  have hV : 0 < V := by unfold V; positivity
  refine ⟨U+V,by positivity,fun t ht' => ?_⟩
  have hpol : 1 ≤ 1+max (Real.log t) 0 := by simp
  rcases le_total t T with hsmall | hlarge
  · apply (measure_mono inter_subset_left).trans
    rw [← ENNReal.ofReal_toReal hfin.ne]
    apply ENNReal.ofReal_le_ofReal
    change μ.real C ≤ _
    calc
      μ.real C = μ.real C * t^(2*l)*t^(-2*l) := by
        rw [neg_mul,Real.rpow_neg ht'.le,mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]
      _ ≤ U*t^(-2*l) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht'.le hsmall (by positivity))
          measureReal_nonneg) (by positivity)
      _ ≤ (U+V)*t^(-2*l) := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hV.le)
        (by positivity)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hpol)
  have hx : 0 < (T/t)^2 := by positivity
  have hx' : (T/t)^2 ≤ 1 :=
    pow_le_one₀ (by positivity) ((div_le_one ht').mpr hlarge)
  obtain ⟨n,h1,h2,h3⟩ := stage hq hx hx'
  have hset : C ∩ {x | t < ‖θ x‖} ⊆ C ∩ {x | |D x| ≤ q^(-(n:ℝ))} := by
    rintro x ⟨hc,hh⟩
    refine ⟨hc,le_trans ?_ h1⟩
    by_cases hd : D x = 0
    · rw [hd,abs_zero]; exact hx.le
    rw [← Real.sq_sqrt (abs_nonneg (D x))]
    apply pow_le_pow_left₀ (Real.sqrt_nonneg _)
    rw [le_div_iff₀ ht',mul_comm]
    exact (mul_le_mul_of_nonneg_right (le_of_lt hh) (Real.sqrt_nonneg _)).trans
      ((ht x hc hd).trans hTM)
  have hn : 1+(n:ℝ) ≤ P*(1+max (Real.log t) 0) := by
    rw [Real.log_pow,Real.log_div hT'.ne' ht'.ne'] at h3
    norm_num at h3
    have h4 : (n:ℝ) ≤ 2/Real.log q * Real.log t := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hqL]
      linarith only [h3,Real.log_nonneg hT]
    rw [max_eq_left (Real.log_nonneg (hT.trans hlarge))]
    unfold P
    linarith only [h4,Real.log_nonneg (hT.trans hlarge),
      show 0 ≤ 2/Real.log q by positivity]
  have hm : q^(-(n:ℝ)) ≤ q*(T/t)^2 := by
    have hp := mul_le_mul_of_nonneg_left h2 hq'.le
    rw [mul_comm q (q^(-(n:ℝ)-1)),← Real.rpow_add_one hq'.ne'] at hp
    simpa only [sub_add_cancel] using hp
  have hb : q^(-l*n) ≤ q^l * T^(2*l) * t^(-2*l) := by
    calc
      _ = (q^(-(n:ℝ)))^l := by rw [← Real.rpow_mul hq'.le]; ring_nf
      _ ≤ (q*(T/t)^2)^l := Real.rpow_le_rpow (by positivity) hm hl.le
      _ = _ := by
        rw [Real.mul_rpow hq'.le hx.le,← Real.rpow_natCast_mul (by positivity) 2 l,
          Real.div_rpow hT'.le ht'.le, neg_mul,Real.rpow_neg ht'.le]
        push_cast
        ring
  apply ((measure_mono hset).trans (h n)).trans
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ M*(P*(1+max (Real.log t) 0))^m * (q^l*T^(2*l)*t^(-2*l)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn m)
        hM.le) hb (by positivity) (by positivity)
    _ = V*t^(-2*l)*(1+max (Real.log t) 0)^m := by unfold V; rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hU) (by positivity)) (by positivity)

end Cx1
open scoped Classical in
private theorem hc27p1 : (∀ (X:Type) [MeasurableSpace X] (μ:MeasureTheory.Measure X)
 (C:Set X) (θ:X → ℂ) (D:X → ℝ) (q h M:ℝ) (a:ℕ),
 let l₀:ℝ:=1/2+1/h
 let tail:=fun t:ℝ => μ (C∩{x | t<‖θ x‖})
 1<q → 0<h → 0<M → 0<a → MeasurableSet C → μ C<⊤ →
 Measurable D → Measurable θ →
 (∀ x∈C,|D x| ≤M) →
 (∀ x∈C,D x≠0 → ‖θ x‖*Real.sqrt |D x| ≤M) →
 (∀ n:ℕ,μ (C∩{x | |D x| ≤q^(-(n:ℝ))})≤
   ENNReal.ofReal (M*(1+(n:ℝ))^(a-1)*q^(-l₀*n))) →
 μ (C∩{x | D x=0})=0 ∧
 (∃ A:ℝ,0<A ∧ ∀ t:ℝ,2≤t →
   tail t≤ENNReal.ofReal (A*t^(-1-2/h)*(1+Real.log t)^(a-1))) ∧
 (a=1 → ∃ A:ℝ,0<A ∧ ∀ t:ℝ,0<t → tail t≤ENNReal.ofReal (A*t^(-1-2/h))) ∧
 (∀ u:ℝ,1≤u → u<1+2/h → MeasureTheory.IntegrableOn (fun x => ‖θ x‖^u) C μ) ∧
 ∀ u δ:ℝ,0≤u → u/2+δ<l₀ →
   MeasureTheory.IntegrableOn (fun x => ‖θ x‖^u * |D x| ^(-δ)) C μ) := by
  classical
  intro X _ μ C θ D q h M a l₀ tail hq hh hM _ hC hfin hD hθ hd ht hs
  have hl : 0 < l₀ := by unfold l₀; positivity
  obtain ⟨A,hA,ha⟩ := Cx1.tails hq hl hM hfin ht hs
  have he : -2*l₀ = -1-2/h := by unfold l₀; ring
  rw [he] at ha
  have hw := Cx1.weighted hq hl hM hfin hD hθ hd hC ht hs
  refine ⟨Cx1.zeroSet hq hl hs,⟨A,hA,?_⟩,?_,?_,hw⟩
  · intro t h2
    simpa only [max_eq_left (Real.log_nonneg (by linarith : 1 ≤ t))] using ha t (by linarith)
  · intro h1
    refine ⟨A,hA,fun t ht' => ?_⟩
    simpa only [h1,Nat.sub_self,pow_zero,mul_one] using ha t ht'
  · intro u hu hu'
    have hh' : u/2+0 < l₀ := by
      unfold l₀
      linarith [show 2/h = 2*(1/h) by ring]
    simpa only [neg_zero,Real.rpow_zero,mul_one] using hw u 0 (by linarith) hh'
end

theorem Conjectures.EdgePublic.HcCoxeterTailAndWeightedIntegrability : (by
  classical
  exact ((∀ (I Y:Type) [Fintype I] [Nonempty I] [TopologicalSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] (ν:MeasureTheory.Measure Y)
  (K:Set Y) (D:Y → ℝ) (q h:ℝ) (r t:I → ℕ) (N:ℕ),
  let d:ℕ:=(∑ i,r i)+2*N
  let H:=fun i => (t i:ℝ)/r i
  let M:={i | H i=h}
  let a:=M.ncard
  let l₀:ℝ:=1/2+1/h
  let R:=((d:ℝ)-N)/(2*N)
  let mass:=fun (B:Set Y) (l:ℤ) => (ν (B∩{x | |D x| ≤q^(-(l:ℝ))})).toReal
  let V:=mass K
  let tail:=fun (n j:ℕ) => q^(-((d:ℝ)-N)*j)*V ((n:ℤ)-2*N*j)
  1<q → 0<h → 0<N → (∑ i,t i)=2*N →
  (∀ i,0<r i ∧ 0<t i ∧ H i≤h) → M.Nonempty →
  IsCompact K → ν K<⊤ → Measurable D →
  (∀ x∈K,∃ (U:Set Y) (C h':ℝ) (b:ℕ),
    IsOpen U ∧ x∈U ∧ 0<C ∧ 0≤h' ∧ h'≤h ∧
    (h'=0 → ∃ m:ℕ,∀ l:ℕ,m≤l → mass (K∩U) l=0) ∧
    (0<h' → 0<b ∧ ∀ l:ℕ,mass (K∩U) l≤C*(1+(l:ℝ))^(b-1)*q^(-(1/2+1/h')*l)) ∧
    (h'=h → ∃ J:Set I,J⊆M ∧ J.ncard=b ∧ (M=Set.univ → J≠M))) →
  l₀≤R ∧ (R=l₀ ↔ ∀ i,H i=h) ∧
  (∃ C:ℝ,0<C ∧ ∀ l:ℤ,l<0 → V l≤C) ∧
  (∃ C c:ℝ,0<C ∧ 0<c ∧ ∀ l:ℕ,
     V l≤C*(q^(-(l₀+c)*l)+
       (if R=l₀ ∧ a=1 then 0 else
        (1+(l:ℝ))^(if R=l₀ then a-2 else a-1)*q^(-l₀*l)))) ∧
  (∀ n:ℕ,Summable (tail n)) ∧
  (∃ C:ℝ,0<C ∧ ∀ n:ℕ,
     (∑' j:ℕ,tail n (n/(2*N)+1+j))≤C*q^(-l₀*n) ∧
     (∑ j∈Finset.range (n/(2*N)+1),tail n j)≤C*(1+(n:ℝ))^(a-1)*q^(-l₀*n)) ∧
  ∀ (g:ℕ → ℕ → ℝ) (B:ℕ → ℝ) (L:ℝ),0<L →
    (∀ n,HasSum (fun j:ℕ => q^(-((d*j:ℕ):ℝ))*g n j) (B n)) →
    (∀ n j,|g n j| ≤L*q^((N*j:ℕ):ℝ)*V ((n:ℤ)-2*N*j)) →
    ∃ C:ℝ,0<C ∧ ∀ n,|B n| ≤C*(1+(n:ℝ))^(a-1)*q^(-l₀*n)) ∧
 ∀ (X:Type) [MeasurableSpace X] (μ:MeasureTheory.Measure X)
 (C:Set X) (θ:X → ℂ) (D:X → ℝ) (q h M:ℝ) (a:ℕ),
 let l₀:ℝ:=1/2+1/h
 let tail:=fun t:ℝ => μ (C∩{x | t<‖θ x‖})
 1<q → 0<h → 0<M → 0<a → MeasurableSet C → μ C<⊤ →
 Measurable D → Measurable θ →
 (∀ x∈C,|D x| ≤M) →
 (∀ x∈C,D x≠0 → ‖θ x‖*Real.sqrt |D x| ≤M) →
 (∀ n:ℕ,μ (C∩{x | |D x| ≤q^(-(n:ℝ))})≤
   ENNReal.ofReal (M*(1+(n:ℝ))^(a-1)*q^(-l₀*n))) →
 μ (C∩{x | D x=0})=0 ∧
 (∃ A:ℝ,0<A ∧ ∀ t:ℝ,2≤t →
   tail t≤ENNReal.ofReal (A*t^(-1-2/h)*(1+Real.log t)^(a-1))) ∧
 (a=1 → ∃ A:ℝ,0<A ∧ ∀ t:ℝ,0<t → tail t≤ENNReal.ofReal (A*t^(-1-2/h))) ∧
 (∀ u:ℝ,1≤u → u<1+2/h → MeasureTheory.IntegrableOn (fun x => ‖θ x‖^u) C μ) ∧
 ∀ u δ:ℝ,0≤u → u/2+δ<l₀ →
   MeasureTheory.IntegrableOn (fun x => ‖θ x‖^u * |D x| ^(-δ)) C μ)) := by
  exact ⟨hc27p0, hc27p1⟩
