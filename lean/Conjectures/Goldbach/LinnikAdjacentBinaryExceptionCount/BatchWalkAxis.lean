import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchWalkCollide

section FileWalkAxis

namespace AdjacentPair.Long
open Finset Projective
open scoped Classical
noncomputable section

namespace Grid

lemma sum_gcd_positive {T : Finset ℕ} {P : ℝ} (hp : 0 ≤ P)
    (hs : ∀ r ∈ T, 0 < r ∧ (r:ℝ) ≤ P) {v : ℕ} (hv : 0 < v) :
    (∑ r ∈ T, (r.gcd v:ℝ)) ≤ v.divisors.card * P := by
  have hh (r : ℕ) (_hr : r ∈ T) : r.gcd v ∈ v.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hv.ne'⟩
  rw [← sum_fiberwise_of_maps_to hh]
  apply le_trans (b := ∑ _d ∈ v.divisors, P)
  · apply sum_le_sum
    intro d hd
    have hd' := Nat.pos_of_mem_divisors hd
    have h1 : T.filter (fun r => r.gcd v = d) ⊆ T.filter (fun r => d ∣ r) := by
      intro r hr
      obtain ⟨hr,hg⟩ := mem_filter.mp hr
      exact mem_filter.mpr ⟨hr,hg ▸ Nat.gcd_dvd_left r v⟩
    have h2 := (Nat.cast_le.mpr (card_le_card h1)).trans (mult_count hd' hp hs)
    rw [sum_congr rfl (g := fun _ => (d:ℝ)) (fun r hr => by rw [(mem_filter.mp hr).2]),
      sum_const,nsmul_eq_mul]
    exact (le_div_iff₀ (by positivity : (0:ℝ) < d)).mp h2
  rw [sum_const,nsmul_eq_mul]

def mass (l : ℕ) (i : ℤ) : ℝ := if i = 0 then 0 else (i.natAbs.gcd l:ℝ)

lemma mass_nn (l : ℕ) (i : ℤ) : 0 ≤ mass l i := by unfold mass;split <;> positivity

lemma mass_sum {J : ℝ} (hJ : 0 < J) {l : ℕ} (hl : 0 < l) :
    (∑ i ∈ band (2*J), mass l i) ≤ (l.divisors.card:ℝ) * (4*J) := by
  let T := Icc 1 ⌊2*J⌋₊
  let S := band (2*J)
  have hs := sum_gcd_positive (T := T) (by positivity : (0:ℝ) ≤ 2*J)
    (fun i hi => ⟨(mem_Icc.mp hi).1,(Nat.cast_le.mpr (mem_Icc.mp hi).2).trans
      (Nat.floor_le (by positivity))⟩) hl
  have hsum (ε : ℤ) (hε : |ε| = 1) :
      (∑ i ∈ T.image (fun n : ℕ => ε*n), mass l i) ≤ (l.divisors.card:ℝ) * (2*J) := by
    have h0 : ε ≠ 0 := by intro h;rw [h,abs_zero] at hε;omega
    rw [sum_image (fun _ _ _ _ h => Int.ofNat_inj.mp (mul_left_cancel₀ h0 h))]
    apply le_trans _ hs
    apply sum_le_sum;intro i hi
    have hi' : 0 < i := (mem_Icc.mp hi).1
    have he : ε.natAbs = 1 := by rw [← Int.ofNat_inj,Int.natCast_natAbs,hε];rfl
    simp [mass,h0,hi'.ne',Int.natAbs_mul,he]
  have hset : S.erase 0 ⊆ T.image (fun n : ℕ => (1:ℤ)*n) ∪ T.image (fun n : ℕ => (-1:ℤ)*n) := by
    intro i hi
    obtain ⟨hn,hm⟩ := mem_erase.mp hi
    unfold S at hm
    rw [band,mem_Icc] at hm
    have ht : i.natAbs ∈ T := by rw [mem_Icc];omega
    by_cases h : 0 ≤ i
    · exact mem_union_left _ (mem_image.mpr ⟨_,ht,by rw [one_mul,Int.natCast_natAbs,abs_of_nonneg h]⟩)
    exact mem_union_right _ (mem_image.mpr ⟨_,ht,by rw [neg_one_mul,Int.natCast_natAbs,
      abs_of_nonpos (le_of_not_ge h),neg_neg]⟩)
  rw [show (∑ i ∈ band (2*J), mass l i) = ∑ i ∈ S.erase 0, mass l i by
    rw [sum_erase_eq_sub (show (0:ℤ) ∈ S from mem_Icc.mpr ⟨by simp,by simp⟩)]
    simp [mass,S]]
  apply (sum_le_sum_of_subset_of_nonneg hset (fun _ _ _ => mass_nn _ _)).trans
  refine (le_add_of_nonneg_right (sum_nonneg (s := (T.image (fun n : ℕ => (1:ℤ)*n)) ∩ (T.image (fun n : ℕ => (-1:ℤ)*n))) (fun i _ => mass_nn l i))).trans ?_
  rw [sum_union_inter]
  linarith [hsum 1 (by norm_num),hsum (-1) (by norm_num)]


lemma gcd_mul {a b v : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (((a*b).gcd v):ℝ) ≤ (a.gcd v:ℝ) * (b.gcd v:ℝ) := by
  let c := (a*b).gcd v
  have h1 : c ∣ c.gcd a * c.gcd b := Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr (Nat.gcd_dvd_left _ _)
  have h2 (s : ℕ) : c.gcd s ∣ s.gcd v :=
    Nat.dvd_gcd (Nat.gcd_dvd_right _ _) ((Nat.gcd_dvd_left c s).trans (Nat.gcd_dvd_right _ _))
  exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left v ha)
    (Nat.gcd_pos_of_pos_left v hb)) (h1.trans (Nat.mul_dvd_mul (h2 a) (h2 b)))

lemma gcd_det {l l' f : ℕ} {i j : ℤ} (hc : l.Coprime l') (hf : f.Coprime l) :
    l.gcd ((f:ℤ)*det l l' i j).natAbs ∣ i.natAbs.gcd l := by
  let z := l.gcd ((f:ℤ)*det l l' i j).natAbs
  have hz : z ∣ l := Nat.gcd_dvd_left _ _
  have ht : z ∣ ((f:ℤ)*det l l' i j).natAbs := Nat.gcd_dvd_right _ _
  rw [Int.natAbs_mul,Int.natAbs_natCast] at ht
  have hd : (z:ℤ) ∣ det l l' i j :=
    Int.natCast_dvd.mpr ((hf.symm.of_dvd_left hz).dvd_of_dvd_mul_left ht)
  rw [det] at hd
  have h1 : (z:ℤ) ∣ (j:ℤ)*l := (Int.natCast_dvd_natCast.mpr hz).trans (dvd_mul_left _ _)
  have h2 := Int.natCast_dvd.mp ((dvd_sub_left h1).mp hd)
  rw [Int.natAbs_mul,Int.natAbs_natCast] at h2
  exact Nat.dvd_gcd ((hc.of_dvd_left hz).dvd_of_dvd_mul_right h2) hz

lemma gcd_det' {l l' f : ℕ} {i j : ℤ} (hc : l.Coprime l') (hf : f.Coprime l') :
    l'.gcd ((f:ℤ)*det l l' i j).natAbs ∣ j.natAbs.gcd l' := by
  have h := gcd_det (i := j) (j := i) hc.symm hf
  rw [show det l' l j i = -det l l' i j by unfold det;ring,mul_neg,Int.natAbs_neg] at h
  exact h


lemma gcd_ratio {V : ℝ} (hv : 0 < V) {l l' f : ℕ} {i j : ℤ}
    (hl : V ≤ l) (hl' : V ≤ l') (hc : l.Coprime l')
    (hf : f.Coprime (l*l')) (hn : det l l' i j ≠ 0) :
    ((l*l').gcd ((f:ℤ)*det l l' i j).natAbs:ℝ) / (↑(l*l':ℕ):ℝ) ≤
      (mass l i + mass l' j) / V := by
  have h1 := Nat.cast_pos.mp (hv.trans_le hl)
  have h2 := Nat.cast_pos.mp (hv.trans_le hl')
  let v := ((f:ℤ)*det l l' i j).natAbs
  have hh := div_le_div_of_nonneg_right (gcd_mul (v := v) h1 h2) (Nat.cast_nonneg (l*l') : (0:ℝ) ≤ _)
  rw [Nat.cast_mul,mul_div_mul_comm] at hh
  apply le_trans (le_trans (le_of_eq (by rw [Nat.cast_mul])) hh)
  by_cases hi : i = 0
  · have hj : j ≠ 0 := by intro hj;apply hn;simp [det,hi,hj]
    have hr : ((l.gcd v):ℝ)/l ≤ 1 := (div_le_one (by positivity)).mpr
      (Nat.cast_le.mpr (Nat.gcd_le_left _ h1))
    apply (mul_le_of_le_one_left (by positivity) hr).trans
    simp only [mass,hi,hj,↓reduceIte,zero_add]
    exact div_le_div₀ (by positivity) (Nat.cast_le.mpr (Nat.le_of_dvd
      (Nat.gcd_pos_of_pos_right _ h2) (gcd_det' hc (Nat.coprime_mul_iff_right.mp hf).2))) hv hl'
  have hr : ((l'.gcd v):ℝ)/l' ≤ 1 := (div_le_one (by positivity)).mpr
    (Nat.cast_le.mpr (Nat.gcd_le_left _ h2))
  apply (mul_le_of_le_one_right (by positivity) hr).trans
  apply div_le_div₀ (add_nonneg (mass_nn _ _) (mass_nn _ _)) _ hv hl
  apply le_add_of_le_of_nonneg _ (mass_nn _ _)
  rw [mass,ite_eq_right hi]
  exact Nat.cast_le.mpr (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ h1)
    (gcd_det hc (Nat.coprime_mul_iff_right.mp hf).1))

lemma dualTerm_bound {H : ℝ} (hh : 0 < H) (q : ℕ) (b v m : ℤ) :
    ‖dualTerm H q b v m‖ ≤ ‖kl q m v / (q:ℂ)‖ * (5*H) := by
  rw [dualTerm,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply le_trans _ (slab_card hh)
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _d ∈ slab H, (1:ℝ))
  · apply sum_le_sum;intro d _
    rw [norm_mul,wave_norm,mul_one,oscillation,bend,norm_mul,wave_norm,mul_one]
    exact side_norm _
  simp

lemma zero_slice {H P Y : ℝ} (hh : 0 < H) (hp : 0 < P) {L : ℕ} (hl : 0 < L)
    {v : ℤ} (hv : v ≠ 0) (hy : (v.natAbs.divisors.card:ℝ) ≤ Y) (b : ℤ) :
    ∑ r ∈ slab P, ‖dualTerm H (r*L) b v 0‖ ≤ 50*H*Y*((L.gcd v.natAbs:ℝ)/L) := by
  have hs := sum_gcd_positive (T := slab P) (by positivity : (0:ℝ) ≤ 5*P)
    (fun _ hr => ⟨slab_pos hr,(slab_bounds hp hr).2⟩) (Int.natAbs_pos.mpr hv)
  let A := ((L.gcd v.natAbs:ℝ)/L) * (5*H)
  have ha : 0 ≤ A := by unfold A;positivity
  apply le_trans (b := ∑ r ∈ slab P, ((r.gcd v.natAbs:ℝ)/(P/2))*A)
  · apply sum_le_sum;intro r hr
    have hrp := slab_pos hr
    apply (dualTerm_bound hh _ _ _ _).trans
    rw [norm_div,Complex.norm_natCast]
    have h1 := ((kl_ramanujan_left _ v).trans (gcd_mul hrp hl))
    rw [Nat.cast_mul]
    apply (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right h1 (by positivity : (0:ℝ) ≤ (r:ℝ)*L)) (by positivity : 0 ≤ 5*H)).trans
    rw [mul_div_mul_comm,mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (slab_bounds hp hr).1) ha
  rw [← sum_mul,← sum_div]
  apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (hs.trans (mul_le_mul_of_nonneg_right hy (by positivity))) (by positivity : 0 ≤ P/2)) ha).trans_eq
  unfold A
  field_simp
  ring


lemma zero_pair {H P V J Y : ℝ}
    (hh : 0 < H) (hp : 0 < P) (hv : 0 < V) (hj : 1 ≤ J)
    {l l' f : ℕ} (hl : V ≤ l) (hl' : V ≤ l') (hc : l.Coprime l')
    (hf : f.Coprime (l*l')) (hf' : 0 < f)
    (ht : (l.divisors.card:ℝ) ≤ Y) (ht' : (l'.divisors.card:ℝ) ≤ Y)
    (hy : ∀ i ∈ band (2*J), ∀ j ∈ band (2*J), det l l' i j ≠ 0 →
      (((f:ℤ) * det l l' i j).natAbs.divisors.card:ℝ) ≤ Y) (n n' : ℤ) :
    (∑ i ∈ band (2*J), ∑ j ∈ band (2*J) with det l l' i j ≠ 0,
      ∑ r ∈ slab P, ‖dualTerm H (r*(l*l')) (numer n n' l l' i j) (f*det l l' i j) 0‖)
      ≤ 2000*H*Y^2*J^2/V := by
  let I := band (2*J)
  have h1 := Nat.cast_pos.mp (hv.trans_le hl)
  have h2 := Nat.cast_pos.mp (hv.trans_le hl')
  have hy' : 0 ≤ Y := (Nat.cast_nonneg _).trans ht
  have hj' := zero_lt_one.trans_le hj
  have hi : (I.card:ℝ) ≤ 5*J := (card_band (by positivity : 0 ≤ 2*J)).trans (by linarith)
  apply le_trans (b := ∑ i ∈ I, ∑ j ∈ I,
    50*H*Y*((mass l i + mass l' j)/V))
  · apply sum_le_sum;intro i hI
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun j => det l l' i j ≠ 0) I)
      (fun j _ _ => mul_nonneg (by positivity)
        (div_nonneg (add_nonneg (mass_nn _ _) (mass_nn _ _)) hv.le)))
    apply sum_le_sum;intro j hJ
    obtain ⟨hj0,hd⟩ := mem_filter.mp hJ
    exact (zero_slice hh hp (Nat.mul_pos h1 h2) (mul_ne_zero (by positivity) hd)
      (hy i hI j hj0 hd) _).trans
        (mul_le_mul_of_nonneg_left (gcd_ratio hv hl hl' hc hf hd) (by positivity))
  simp only [← mul_sum,← sum_div,sum_add_distrib,sum_const,nsmul_eq_mul]
  have he : ∀ m : ℕ, 0 < m → (m.divisors.card:ℝ) ≤ Y →
      (I.card:ℝ) * (∑ i ∈ I, mass m i) ≤ 5*J*(Y*(4*J)) :=
    fun m hm h => mul_le_mul hi ((mass_sum hj' hm).trans
      (mul_le_mul_of_nonneg_right h (by positivity))) (sum_nonneg fun _ _ => mass_nn _ _)
      (by positivity)
  exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (add_le_add (he _ h1 ht) (he _ h2 ht')) hv.le) (by positivity : 0 ≤ 50*H*Y)).trans_eq
      (by ring)

def modes (M : ℝ) := (band M).erase 0

def physical (H : ℝ) (q : ℕ) (b v : ℤ) :=
  ∑ d ∈ slab H with d.Coprime q, oscillation H q b d * phase q v d

lemma tail_term {H B C M T : ℝ} {q k : ℕ} {m b : ℤ}
    (hc : Series.Budget k C) (hh : 1 ≤ H) (hk : (k:ℝ) ≤ 5*H)
    (hb : 1 ≤ B) (hb' : |source H q b| ≤ B)
    (hm : 0 < M) (ht : B * q ≤ T * (H*M))
    (hi : m ∈ centered q) (ho : m ∉ band M) (v : ℤ) :
    ‖dualTerm H q b v m‖ ≤ 100*H*C*T^k := by
  have hx : M < |(m:ℝ)| := lt_of_not_ge fun h => ho ((mem_band hm.le).mpr h)
  have h2 : 2*|(m:ℝ)| ≤ q := by exact_mod_cast centered_size hi
  have hq : (0:ℝ) < q := by linarith
  have h1 : 0 < |(m:ℝ)| := hm.trans hx
  have ht0 : 0 ≤ T := nonneg_of_mul_nonneg_left
    ((by positivity : (0:ℝ) ≤ B*q).trans ht) (by positivity)
  have ht1 : 0 < |(m:ℝ)/q| := by rw [abs_div];positivity
  have ht2 : |(m:ℝ)/q| ≤ 1/2 := by
    rw [abs_div,abs_of_pos hq,div_le_iff₀ hq];linarith
  rw [dualTerm,norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (kl_basic _ _ _)).trans
  apply (bend_decay hc hb hb' hh hk ht1 ht2).trans
  have hC := hc.large
  gcongr
  rw [div_le_iff₀ (by positivity),abs_div,abs_of_pos hq,mul_div_assoc',mul_div_assoc',
    le_div_iff₀ hq]
  exact ht.trans (by gcongr)


lemma physical_error {H B C M T : ℝ} {q k : ℕ} {b : ℤ}
    (hc : Series.Budget k C) (hh : 1 ≤ H) (hk : (k:ℝ) ≤ 5*H)
    (hb : 1 ≤ B) (hb' : |source H q b| ≤ B) (hm : 0 < M)
    (hq : 2*M < q) (ht : B * q ≤ T * (H*M)) (v : ℤ) :
    ‖physical H q b v - dual (modes M) H q b v‖ ≤
      ‖dualTerm H q b v 0‖ + q*(100*H*C*T^k) := by
  have hq' : (0:ℝ) < q := by linarith
  have hn : NeZero q := ⟨(Nat.cast_pos.mp hq').ne'⟩
  have hw : (0:ℤ) ∈ band M := mem_Icc.mpr ⟨by simp,by simp⟩
  have he : physical H q b v - dual (modes M) H q b v =
      dualTerm H q b v 0 + ∑ m ∈ centered q \ band M, dualTerm H q b v m := by
    rw [physical,kl_poisson,dual,modes,sum_erase_eq_sub hw,sum_sdiff_eq_sub (band_sub_centered hm.le hq)]
    unfold dualTerm
    ring
  rw [he]
  apply (norm_add_le _ _).trans
  apply add_le_add le_rfl
  have ht0 : 0 ≤ T := nonneg_of_mul_nonneg_left
    ((by positivity : (0:ℝ) ≤ B*q).trans ht) (by positivity)
  have hc0 := hc.large
  have hs := sum_major (centered q) (by positivity : 0 ≤ 100*H*C*T^k)
    (f := dualTerm H q b v) (sdiff_subset (t := band M)) (fun _ hi =>
      tail_term hc hh hk hb hb' hm ht (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2 v)
  rwa [centered_card] at hs

lemma short_dual {H M Y : ℝ} {q : ℕ}
    (hh : 0 < H) (hq : H/2 ≤ q) (hm : 1 ≤ M) (hy : (q.divisors.card:ℝ) ≤ Y) (b v : ℤ) :
    ‖dual (modes M) H q b v‖ ≤ 30*H*Y*M^2 / Real.sqrt H := by
  have hq0 : (0:ℝ) < q := by linarith
  have hy0 := (Nat.cast_nonneg _).trans hy
  have hs : Real.sqrt H ≤ 2*Real.sqrt q := by
    nlinarith [Real.sq_sqrt hh.le,Real.sq_sqrt hq0.le,Real.sqrt_nonneg H,Real.sqrt_nonneg q]
  have ht (m : ℤ) (hi : m ∈ modes M) :
      ‖dualTerm H q b v m‖ ≤ Y*M*(2/Real.sqrt H)*(5*H) := by
    obtain ⟨hm0,hm1⟩ := mem_erase.mp hi
    have ha : (q.gcd m.natAbs:ℝ) ≤ M := by
      apply (Nat.cast_le.mpr (Nat.gcd_le_right q (Int.natAbs_pos.mpr hm0))).trans
      simpa using (mem_band (by positivity : 0 ≤ M)).mp hm1
    apply (dualTerm_bound hh _ _ _ _).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [norm_div,Complex.norm_natCast]
    have hg := (kl_weil_left q m v).trans (mul_le_mul_of_nonneg_right (mul_le_mul hy
      (Real.sqrt_le_iff.mpr ⟨(by positivity : 0 ≤ M),ha.trans (by nlinarith)⟩) (by positivity) hy0)
      (by positivity))
    apply (div_le_div_of_nonneg_right hg hq0.le).trans
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_le_div_iff₀ hq0 (by positivity)]
    nlinarith [Real.sq_sqrt hq0.le,mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg q)]
  have hr := sum_major (band M) (by positivity) (erase_subset 0 _) ht
  apply hr.trans
  have ht' : ((band M).card:ℝ) ≤ 3*M := (card_band (by positivity)).trans (by linarith)
  exact (mul_le_mul_of_nonneg_right ht' (by positivity : 0 ≤ Y*M*(2/Real.sqrt H)*(5*H))).trans_eq
    (by ring)

end Grid
end
end AdjacentPair.Long

end FileWalkAxis

section FileWalkComplete

namespace AdjacentPair.Long
open Finset Projective
open scoped Classical
noncomputable section

namespace Grid

lemma contract {ι : Type*} {s : Finset ι} {w z : ι → ℂ}
    (hw : ∀ i ∈ s, ‖w i‖ ≤ 1) :
    ‖∑ i ∈ s, w i * z i‖ ≤ ∑ i ∈ s, ‖z i‖ :=
  (norm_sum_le _ _).trans (sum_le_sum fun i hi => by
    rw [norm_mul];exact mul_le_of_le_one_left (norm_nonneg _) (hw i hi))

lemma average {ι : Type*} {s : Finset ι} {w z : ι → ℂ} {E : ℝ}
    (hw : ∑ i ∈ s, ‖w i‖ ≤ 1) (he : 0 ≤ E) (hz : ∀ i ∈ s, ‖z i‖ ≤ E) :
    ‖∑ i ∈ s, w i * z i‖ ≤ E := by
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ i ∈ s, ‖w i‖ * E)
  · apply sum_le_sum
    intro i hi
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hz i hi) (norm_nonneg _)
  rw [← sum_mul]
  exact mul_le_of_le_one_left he hw

variable {g : Grid} {H B C M T Y E : ℝ} {k : ℕ} {n n' : ℤ}

abbrev Six := ℕ → ℕ → ℕ → ℤ → ℤ → ℕ → ℂ

def inner (g : Grid) (z : Six) (l l' f : ℕ) :=
  ∑ i ∈ g.I, ∑ j ∈ g.I with det l l' i j ≠ 0, ∑ r ∈ slab g.P, ‖z l l' f i j r‖

lemma weigh_bound (h : g.Shape) (hw : ∑ f ∈ g.F, ‖g.ω f‖ ≤ 1)
    {z : Six} (he : 0 ≤ E)
    (hz : ∀ l ∈ g.L, ∀ l' ∈ g.L, l.Coprime l' → ∀ f ∈ g.F, f.Coprime (l*l') →
      g.inner z l l' f ≤ E) :
    ‖g.weigh z‖ ≤ (g.L.card:ℝ)^2 * E := by
  rw [sq,mul_assoc]
  unfold weigh
  apply sum_major _ (by positivity) Subset.rfl;intro l hl
  apply sum_major _ he (filter_subset _ _);intro l' hl'
  obtain ⟨hl',hc⟩ := mem_filter.mp hl'
  rw [norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (h.cp l hl l' hl' hc)).trans
  apply average _ he
  · intro f hf
    apply le_trans _ (hz _ hl _ hl' hc f (mem_filter.mp hf).1 (mem_filter.mp hf).2)
    apply (contract (fun i _ => chi_norm _)).trans
    apply sum_le_sum;intro i _
    apply (contract (fun j _ => chi_norm _)).trans
    exact sum_le_sum fun j _ => contract (fun r _ => side_norm _)
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => norm_nonneg _)).trans hw

def middle (g : Grid) (n n' : ℤ) (H : ℝ) :=
  g.weigh fun l l' f i j r =>
    physical H (r*(l*l')) (numer n n' l l' i j) (f*det l l' i j)

structure DualControl (H B M T E : ℝ) (k : ℕ) (C : ℝ) : Prop where
  budget : Series.Budget k C
  big : 1 ≤ H
  order : (k:ℝ) ≤ 5*H
  high : 1 ≤ B
  extent : 1 ≤ M
  tail : 0 ≤ T
  cost : 0 ≤ E

def Ready (H B M T E : ℝ) (k : ℕ) (C : ℝ) (q : ℕ) (b : ℤ) :=
  |source H q b| ≤ B ∧ 2*M < q ∧ B*q ≤ T*(H*M) ∧ q*(100*H*C*T^k) ≤ E

lemma error_ready (h : DualControl H B M T E k C)
    {q : ℕ} {b : ℤ} (hh : Ready H B M T E k C q b) (v : ℤ) :
    ‖physical H q b v - dual (modes M) H q b v‖ ≤ ‖dualTerm H q b v 0‖ + E :=
  (physical_error h.budget h.big h.order h.high hh.1 (zero_lt_one.trans_le h.extent)
    hh.2.1 hh.2.2.1 v).trans (add_le_add le_rfl hh.2.2.2)

def pairCost (H P V J Y E : ℝ) := 2000*H*Y^2*J^2/V + 125*J^2*P*E

lemma middle_error (h : g.Shape) (hw : ∑ f ∈ g.F, ‖g.ω f‖ ≤ 1)
    (hj : 1 ≤ g.J) (hm : g.M = modes M)
    (hc : DualControl H B M T E k C)
    (hf : ∀ f ∈ g.F, 0 < f)
    (ht : ∀ l ∈ g.L, (l.divisors.card:ℝ) ≤ Y)
    (hr : ∀ l ∈ g.L, ∀ l' ∈ g.L, ∀ i ∈ g.I, ∀ j ∈ g.I, ∀ r ∈ slab g.P,
        Ready H B M T E k C (r*(l*l')) (numer n n' l l' i j))
    (hy : ∀ l ∈ g.L, ∀ l' ∈ g.L, ∀ f ∈ g.F, ∀ i ∈ g.I, ∀ j ∈ g.I, det l l' i j ≠ 0 →
      (((f:ℤ) * det l l' i j).natAbs.divisors.card:ℝ) ≤ Y) :
    ‖g.middle n n' H - g.dualSum n n' H‖ ≤
      (g.L.card:ℝ)^2 * pairCost H g.P g.V g.J Y E := by
  have hh := zero_lt_one.trans_le hc.big
  have hp := h.p
  have hv := h.v
  have he := hc.cost
  have hsub (z w : Six) : g.weigh z - g.weigh w =
      g.weigh (fun l l' f i j r => z l l' f i j r - w l l' f i j r) := by
    simp only [weigh,sum_sub_distrib,mul_sub]
  rw [middle,dualSum,hsub,hm]
  apply weigh_bound h hw (by unfold pairCost;positivity)
  intro l hl l' hl' hc' f hf' hfc
  apply le_trans (b := ∑ i ∈ g.I, ∑ j ∈ g.I with det l l' i j ≠ 0,
    ∑ r ∈ slab g.P, (‖dualTerm H (r*(l*l')) (numer n n' l l' i j) (f*det l l' i j) 0‖ + E))
  · exact sum_le_sum fun i hi => sum_le_sum fun j hj' => sum_le_sum fun r hr' =>
      error_ready hc (hr _ hl _ hl' i hi j (mem_filter.mp hj').1 r hr') _
  simp only [sum_add_distrib]
  apply add_le_add (zero_pair hh hp hv hj (h.box _ hl).1 (h.box _ hl').1 hc' hfc
    (hf _ hf') (ht _ hl) (ht _ hl') (hy _ hl _ hl' f hf') _ _)
  have hi : (g.I.card:ℝ) ≤ 5*g.J := (card_band (by positivity : 0 ≤ 2*g.J)).trans (by linarith)
  simp only [sum_const,nsmul_eq_mul]
  apply le_trans (b := ∑ _i ∈ g.I, 5*g.J*(5*g.P*E))
  · exact sum_le_sum fun _ _ => mul_le_mul
      ((Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans hi)
      (mul_le_mul_of_nonneg_right (slab_card hp) he) (by positivity) (by positivity)
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hi (by positivity)).trans_eq (by ring)

def single (P J H : ℝ) (l f : ℕ) (n : ℤ) :=
  ∑ i ∈ band (2*J) with i ≠ 0, chi (i/J) *
    ∑ r ∈ slab P, side (r/P) * physical H (r*l) (-n*i) (f*i)

def axisCost (H P J M Y E : ℝ) :=
  5*J*(50*H*Y + 5*P*(E + 30*H*Y*M^2 / Real.sqrt H))

lemma single_bound {P J : ℝ} (hp : 0 < P) (hj : 1 ≤ J)
    {l f : ℕ} (hl : 0 < l) (hf : 0 < f) (hY : 0 ≤ Y)
    (hc : DualControl H B M T E k C)
    (hs : ∀ r ∈ slab P, H/2 ≤ (↑(r*l:ℕ):ℝ))
    (hr : ∀ i ∈ band (2*J), ∀ r ∈ slab P, Ready H B M T E k C (r*l) (-n*i))
    (ht : ∀ r ∈ slab P, ((r*l).divisors.card:ℝ) ≤ Y)
    (hv : ∀ i ∈ band (2*J), i ≠ 0 → (((f:ℤ)*i).natAbs.divisors.card:ℝ) ≤ Y) :
    ‖single P J H l f n‖ ≤ axisCost H P J M Y E := by
  have hh := zero_lt_one.trans_le hc.big
  have he := hc.cost
  have hi : ((band (2*J)).card:ℝ) ≤ 5*J := (card_band (by positivity)).trans (by linarith)
  unfold single axisCost
  apply le_trans _ (mul_le_mul_of_nonneg_right hi (by positivity))
  apply sum_major _ (by positivity) (filter_subset _ _)
  intro i hI
  obtain ⟨hI,h0⟩ := mem_filter.mp hI
  let v := (f:ℤ)*i
  have hv' : v ≠ 0 := mul_ne_zero (by positivity) h0
  rw [norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (chi_norm _)).trans
  apply (contract (fun r _ => side_norm _)).trans
  apply le_trans (b := ∑ r ∈ slab P,
    (‖dualTerm H (r*l) (-n*i) v 0‖ + (E + 30*H*Y*M^2 / Real.sqrt H)))
  · apply sum_le_sum;intro r hR
    apply (norm_le_norm_add_norm_sub (dual (modes M) H (r*l) (-n*i) v) _).trans
    rw [norm_sub_rev]
    linarith [error_ready hc (hr i hI r hR) v,short_dual hh (hs r hR) hc.extent
      (ht r hR) (-n*i) v]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  apply add_le_add _ (mul_le_mul_of_nonneg_right (slab_card hp) (by positivity))
  apply (zero_slice hh hp hl hv' (hv i hI h0) _).trans
  exact mul_le_of_le_one_right (by positivity)
    ((div_le_one (by positivity)).mpr (Nat.cast_le.mpr (Nat.gcd_le_left _ hl)))


lemma middle_le {G : ℝ} (h : g.Shape) (hh : 0 < H) (hg : 0 ≤ G)
    (he : ‖g.middle n n' H - g.dualSum n n' H‖ ≤ E)
    (hf : ∀ d ∈ slab H, ‖g.visit (g.direct n n' d)‖ ≤ G) :
    ‖g.middle n n' H‖ ≤ 5*H*G+E := by
  apply (norm_le_norm_add_norm_sub (g.dualSum n n' H) _).trans
  rw [norm_sub_rev]
  apply add_le_add _ he
  rw [h.dual_eq n n' hh]
  apply le_trans _ (mul_le_mul_of_nonneg_right (slab_card hh) hg)
  apply sum_major _ hg Subset.rfl
  intro d hd
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (side_norm _)).trans (hf d hd)

end Grid
end
end AdjacentPair.Long

end FileWalkComplete

section FileWalkFirst

namespace AdjacentPair.Long
open Finset Projective
open scoped Classical
noncomputable section

namespace Pane

def volume (P : Pane) : ℂ := ∑ n ∈ P.span, (P.w n:ℂ)

def full (P : Pane) (d e f : ℕ) : ℂ := (d:ℂ)*e*P.paired d e f

def low (P : Pane) (J : ℝ) (d e f : ℕ) : ℂ :=
  ∑ i ∈ band (2*J), chi (i/J) * P.spectrum d e f i

def line (J : ℝ) (d e f : ℕ) (n i : ℤ) :=
  chi (i/J) * wave ((n:ℝ)*(-i / ((d:ℝ)*e))) * phase e (f*i) d

def product (P : Pane) (J : ℝ) (d r f l l' : ℕ) : ℂ :=
  P.low J d (r*l) f * star (P.low J d (r*l') f) - P.volume^2

def straight (P : Pane) (J : ℝ) (d r f l : ℕ) : ℂ :=
  (P.low J d (r*l) f - P.volume) * P.volume

variable {P : Pane} {J E T : ℝ} {d e r f l l' : ℕ}

lemma volume_bound (P : Pane) : ‖P.volume‖ ≤ P.span.card := by
  simpa [volume,emit] using P.emit_size 0

lemma full_bound (P : Pane) (d e f : ℕ) :
    ‖P.full d e f‖ ≤ (d:ℝ)*e*P.span.card := by
  rw [full,norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_natCast,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (P.paired_nn _ _ _)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans (b := ∑ _n ∈ P.span, (1:ℝ))
  · apply sum_le_sum;intro n _
    apply (mul_le_of_le_one_left (step_nonneg _ _) _).trans (step_le _ _)
    exact (mul_le_of_le_one_left (step_nonneg _ _) (P.cap _)).trans (step_le _ _)
  simp

lemma full_low {L k : ℕ} {a b : ℤ} (hL : 0 < L) (hd : 0 < d) (he : 0 < e)
    (hc : d.Coprime e) (hj : 0 < J) (hq : 4*J < d*(e:ℝ))
    (ht : 0 ≤ T) (hdq : (d:ℝ)*e ≤ T*(L*J)) (f : ℕ) :
    ‖(blur a b hL k).full d e f - (blur a b hL k).low J d e f‖ ≤
      (d:ℝ)*e * (2 * (Icc a b).card * T^k) := by
  have hd' : NeZero d := ⟨hd.ne'⟩
  have he' : NeZero e := ⟨he.ne'⟩
  let P := blur a b hL k
  let Q := centered (d*e)
  have hs : band (2*J) ⊆ Q := band_sub_centered (by positivity)
    (by rw [Nat.cast_mul];linarith)
  have hw : P.low J d e f = ∑ i ∈ Q, chi (i/J) * P.spectrum d e f i := by
    apply sum_subset hs;intro i _ hi
    rw [chi_off,zero_mul]
    intro hx
    apply hi
    rw [mem_band (by positivity),mul_comm]
    rw [Set.mem_Icc,← abs_le,abs_div,abs_of_pos hj,div_le_iff₀ hj,mul_comm] at hx
    exact hx
  change ‖P.full d e f - P.low J d e f‖ ≤ _
  rw [full,← spectrum_sum P hc,hw,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _i ∈ Q, 2 * (Icc a b).card * T^k)
  · apply sum_le_sum;intro i hi
    by_cases hu : |(i:ℝ)| ≤ J
    · rw [chi_one (by rw [abs_div,abs_of_pos hj,div_le_one hj];exact hu),one_mul,sub_self,norm_zero]
      positivity
    have hi0 : i ≠ 0 := by intro h;apply hu;rw [h,Int.cast_zero,abs_zero];exact hj.le
    have hu' := hj.trans (lt_of_not_ge hu)
    have hh := blur_decay (a := a) (b := b) hL k (q := d*e) (j := -i)
      (by rw [abs_neg];exact centered_size hi) (neg_ne_zero.mpr hi0)
    rw [Int.cast_neg,abs_neg,Nat.cast_mul] at hh
    have ht' : (d:ℝ)*e / (L*|(i:ℝ)|) ≤ T := by
      rw [div_le_iff₀ (by positivity)]
      exact hdq.trans (by gcongr;linarith)
    apply (norm_sub_le _ _).trans
    rw [norm_mul]
    apply (add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) (chi_norm _))).trans
    unfold spectrum
    rw [norm_mul,phase_norm,mul_one]
    apply le_trans (b := 2*((Icc a b).card:ℝ)*((d:ℝ)*e/(L*|(i:ℝ)|))^k)
    · unfold P;linarith
    gcongr
  rw [sum_const,nsmul_eq_mul,centered_card,Nat.cast_mul]

lemma line_zero (J : ℝ) (d e f : ℕ) (n : ℤ) : line J d e f n 0 = 1 := by
  simp [line,chi_one (show |(0:ℝ)| ≤ 1 by norm_num)]

lemma low_expand (P : Pane) (J : ℝ) (d e f : ℕ) :
    P.low J d e f =
      ∑ n ∈ P.span, (P.w n:ℂ) * ∑ i ∈ band (2*J), line J d e f n i := by
  unfold low spectrum emit line
  simp only [mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl;intro n _
  apply sum_congr rfl;intro i _
  ring

lemma det_zero_iff (hc : l.Coprime l') (hj : 0 < J) (hl : 2*J < l)
    {i j : ℤ} (hi : i ∈ band (2*J)) : det l l' i j = 0 ↔ i = 0 ∧ j = 0 := by
  constructor
  · intro h
    have h0 : 0 < l := Nat.cast_pos.mp (by linarith : (0:ℝ) < l)
    have hd : (l:ℤ) ∣ i*l' := ⟨j,(sub_eq_zero.mp h).trans (mul_comm _ _)⟩
    have hd' := Int.natCast_dvd.mp hd
    rw [Int.natAbs_mul,Int.natAbs_natCast] at hd'
    have hi' : i.natAbs < l := by
      exact_mod_cast (show (i.natAbs:ℝ) < l by
        simpa using ((mem_band (by positivity : 0 ≤ 2*J)).mp hi).trans_lt hl)
    have he : i = 0 := by
      by_contra hi0
      exact hi'.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hi0) (hc.dvd_of_dvd_mul_right hd'))
    rw [det,he,zero_mul,zero_sub,neg_eq_zero] at h
    exact ⟨he,(mul_eq_zero.mp h).resolve_right (by positivity)⟩
  rintro ⟨rfl,rfl⟩;simp [det]

lemma nonzero_pair {I : Finset ℤ} (h0 : 0 ∈ I) (hdet : ∀ i ∈ I, ∀ j ∈ I,
    det l l' i j = 0 ↔ i = 0 ∧ j = 0) (a b : ℤ → ℂ) (ha : a 0 = 1) (hb : b 0 = 1) :
    (∑ i ∈ I, a i) * (∑ j ∈ I, b j) - 1 =
      ∑ i ∈ I, ∑ j ∈ I with det l l' i j ≠ 0, a i * b j := by
  have hz : (∑ i ∈ I, ∑ j ∈ I with det l l' i j = 0, a i*b j) = 1 := by
    rw [sum_eq_single_of_mem 0 h0]
    · rw [sum_eq_single_of_mem (s := I.filter fun j => det l l' 0 j = 0) 0 (mem_filter.mpr ⟨h0,(hdet _ h0 _ h0).mpr ⟨rfl,rfl⟩⟩),ha,hb,one_mul]
      intro j hj h
      exact (h ((hdet _ h0 j (mem_filter.mp hj).1).mp (mem_filter.mp hj).2).2).elim
    intro i hi h
    apply sum_eq_zero;intro j hj
    exact (h ((hdet _ hi j (mem_filter.mp hj).1).mp (mem_filter.mp hj).2).1).elim
  rw [← hz,sub_eq_iff_eq_add',← sum_add_distrib,sum_mul]
  apply sum_congr rfl;intro i _
  rw [mul_sum,sum_filter_add_sum_filter_not]

open Grid

lemma line_pair {H : ℝ} (hh : 0 < H) (hd : d ∈ slab H) (hr : 0 < r)
    (hl : 0 < l) (hl' : 0 < l') (h : d.Coprime (r*(l*l')))
    (J : ℝ) (f : ℕ) (n n' i j : ℤ) :
    side (d/H) * (line J d (r*l) f n i * star (line J d (r*l') f n' j)) =
      chi (i/J) * (chi (j/J) *
        (oscillation H (r*(l*l')) (numer n n' l l' i j) d *
          phase (r*(l*l')) (f*det l l' i j) d)) := by
  have h1 : NeZero r := ⟨hr.ne'⟩
  have h2 : NeZero l := ⟨hl.ne'⟩
  have h3 : NeZero l' := ⟨hl'.ne'⟩
  have h4 := slab_pos hd
  rw [line,line,star_mul,star_mul,chi_star,wave_star,oscillation_eq hh hd,← phase_join h]
  have he :
      wave ((numer n n' l l' i j:ℝ)/((d:ℝ)*(↑(r*(l*l'):ℕ):ℝ))) =
      wave ((n:ℝ)*(-i / ((d:ℝ)*(↑(r*l:ℕ):ℝ)))) *
        wave (-((n':ℝ)*(-j / ((d:ℝ)*(↑(r*l':ℕ):ℝ))))) := by
    rw [← wave_add,numer]
    congr 1
    push_cast
    field_simp
    ring
  rw [he]
  ring

lemma product_expand (P : Pane) {H : ℝ} (hh : 0 < H) (hd : d ∈ slab H)
    (hr : 0 < r) (hl : 2*J < l) (hl' : 2*J < l') (hc : l.Coprime l')
    (hj : 0 < J) (h : d.Coprime (r*(l*l'))) (f : ℕ) :
    side (d/H) * P.product J d r f l l' =
      ∑ n ∈ P.span, ∑ n' ∈ P.span, ((P.w n:ℂ)*P.w n') *
        ∑ i ∈ band (2*J), chi (i/J) *
          ∑ j ∈ band (2*J) with det l l' i j ≠ 0, chi (j/J) *
            (oscillation H (r*(l*l')) (numer n n' l l' i j) d *
              phase (r*(l*l')) (f*det l l' i j) d) := by
  have h1 := Nat.cast_pos.mp (by linarith : (0:ℝ) < l)
  have h2 := Nat.cast_pos.mp (by linarith : (0:ℝ) < l')
  let I := band (2*J)
  have h0 : 0 ∈ I := mem_Icc.mpr ⟨by simp,by simp⟩
  have hdet : ∀ i ∈ I, ∀ j ∈ I, det l l' i j = 0 ↔ i = 0 ∧ j = 0 :=
    fun _ hi _ _ => det_zero_iff hc hj hl hi
  rw [product,low_expand,low_expand,volume,sq,star_sum]
  simp only [star_mul,Complex.star_def,Complex.conj_ofReal]
  rw [sum_mul,sum_mul (s := P.span) (f := fun n => (P.w n:ℂ)),← sum_sub_distrib,mul_sum]
  apply sum_congr rfl;intro n _
  rw [mul_sum,mul_sum (s := P.span),← sum_sub_distrib,mul_sum]
  apply sum_congr rfl;intro n' _
  let a := line J d (r*l) f n
  let b (j : ℤ) := star (line J d (r*l') f n' j)
  have hb : b 0 = 1 := by unfold b;rw [line_zero,star_one]
  have he := nonzero_pair h0 hdet a b (line_zero _ _ _ _ _) hb
  have hh' : (star (∑ j ∈ I, line J d (r*l') f n' j)) = ∑ j ∈ I, b j := by rw [star_sum]
  change side (d/H)*((P.w n:ℂ)*(∑ i ∈ I, a i) *
    ((star (∑ j ∈ I, line J d (r*l') f n' j)) * P.w n') - (P.w n:ℂ)*P.w n') = _
  rw [hh',show (P.w n:ℂ)*(∑ i ∈ I, a i)*((∑ j ∈ I, b j)*P.w n') - P.w n*P.w n' =
    (P.w n:ℂ)*P.w n'*((∑ i ∈ I, a i)*(∑ j ∈ I, b j) - 1) by ring,he,mul_left_comm]
  congr 1
  simp only [mul_sum]
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _
  exact line_pair hh hd hr h1 h2 h J f n n' i j


set_option maxHeartbeats 600000 in
lemma straight_expand (P : Pane) {H : ℝ} (hh : 0 < H) (hd : d ∈ slab H)
    (J : ℝ) (r f l : ℕ) :
    side (d/H) * P.straight J d r f l =
      P.volume * ∑ n ∈ P.span, (P.w n:ℂ) *
        ∑ i ∈ band (2*J) with i ≠ 0, chi (i/J) *
          (oscillation H (r*l) (-n*i) d * phase (r*l) (f*i) d) := by
  have h0 : (0:ℤ) ∈ band (2*J) := mem_Icc.mpr ⟨by simp,by simp⟩
  have hs : P.low J d (r*l) f - P.volume =
      ∑ n ∈ P.span, (P.w n:ℂ) * ∑ i ∈ band (2*J) with i ≠ 0, line J d (r*l) f n i := by
    rw [low_expand,volume,← sum_sub_distrib]
    apply sum_congr rfl;intro n _
    rw [show (band (2*J)).filter (· ≠ 0) = (band (2*J)).erase 0 by ext i;simp [and_comm],
      sum_erase_eq_sub h0,line_zero,mul_sub,mul_one]
  rw [straight,hs,← mul_assoc,mul_comm _ P.volume]
  apply congrArg (P.volume * ·)
  rw [mul_sum]
  apply sum_congr rfl;intro n _
  rw [mul_left_comm,mul_sum]
  apply congrArg ((P.w n:ℂ) * ·)
  apply sum_congr rfl;intro i _
  rw [line,oscillation_eq hh hd,Int.cast_mul,Int.cast_neg,
    show -(n:ℝ)*i / (((d:ℝ)*↑(r*l:ℕ))) = n * (-(i:ℝ)/((d:ℝ)*↑(r*l:ℕ))) by ring]
  ring

def main (P : Pane) (d r f l : ℕ) := P.full d (r*l) f

def raw (P : Pane) (axis : Bool) (d r f l l' : ℕ) :=
  P.main d r f l * (if axis then P.volume else star (P.main d r f l')) - P.volume^2

def smooth (P : Pane) (axis : Bool) (J : ℝ) (d r f l l' : ℕ) :=
  if axis then P.straight J d r f l else P.product J d r f l l'

lemma raw_error (axis : Bool)
    (h1 : ‖P.main d r f l - P.low J d (r*l) f‖ ≤ E)
    (h2 : ‖P.main d r f l' - P.low J d (r*l') f‖ ≤ E)
    (h3 : ‖P.main d r f l‖ ≤ T) (h4 : ‖P.main d r f l'‖ ≤ T)
    (h5 : ‖P.volume‖ ≤ T) :
    ‖P.raw axis d r f l l' - P.smooth axis J d r f l l'‖ ≤ E * (2*T+E) := by
  have he := (norm_nonneg _).trans h1
  have ht := (norm_nonneg _).trans h5
  unfold raw smooth
  cases axis
  · simp only [Bool.false_eq_true,↓reduceIte,product,sub_sub_sub_cancel_right]
    rw [show P.main d r f l * star (P.main d r f l') -
        P.low J d (r*l) f * star (P.low J d (r*l') f) =
      (P.main d r f l - P.low J d (r*l) f) * star (P.main d r f l') +
      P.low J d (r*l) f * star (P.main d r f l' - P.low J d (r*l') f) by
        rw [star_sub];ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,norm_star,norm_star]
    have hg := (norm_le_norm_add_norm_sub (P.main d r f l) _).trans (add_le_add h3 h1)
    exact (add_le_add (mul_le_mul h1 h4 (norm_nonneg _) he)
      (mul_le_mul hg h2 (norm_nonneg _) (by positivity))).trans_eq (by ring)
  simp only [↓reduceIte,straight]
  rw [show P.main d r f l * P.volume - P.volume^2 -
      (P.low J d (r*l) f - P.volume) * P.volume =
      (P.main d r f l - P.low J d (r*l) f)*P.volume by ring,norm_mul]
  exact mul_le_mul h1 (by linarith) (norm_nonneg _) he

end Pane
end
end AdjacentPair.Long

end FileWalkFirst
