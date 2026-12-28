import Conjectures.Erdos.P1020.Layer7

-- SPDX-License-Identifier: Apache-2.0
/- Adapted from Rasmus Hjulskov, erdos-1020-lean, for v4.36.
   Files combined, proof steps updated, certificate storage revised.
   Attribution and notices in this proof's entry file. -/
-- Erdos1020General.FixedLayerScorePoint
section
open Finset EMC EMC.Spec Erdos1020.K5M2
noncomputable section
namespace Erdos1020.FixedLayer.Score
open Slice
variable {n m r s : ℕ} {M T : Row n} {G : Family n} {H f : Row n → ℝ} {l h : ℝ}
theorem ip_point (s : ℕ) (f : Row n → ℝ) (j : Fin n) : ip s f (point j) = site s f j := by
  unfold site ip dot
  simp only [point_apply,atLabel]
theorem fail_nn (hf : ∀ X, 0 ≤ f X ∧ f X ≤ 1) (X : Row n) : 0 ≤ 1-f X := sub_nonneg.mpr (hf X).2
theorem sum_avg {ι : Type*} (I : Finset ι) (S : Finset (Row n)) (f : ι → Row n → ℝ) :
    ∑ i ∈ I, avg S (f i) = avg S (fun X => ∑ i ∈ I, f i X) := by
  unfold avg
  rw [← sum_div,sum_comm]
theorem hit_total (dis : Disjoint M T) (all : M ∪ T = univ)
    (hf : ∀ X, 0 ≤ f X ∧ f X ≤ 1) :
    Score.loss s T.card M f T ≤ ∑ j ∈ M, site s (fun X => 1-f X) j := by
  let g := fun X : Row n => (1-f X)*(X ∩ M).card
  have e : ∑ j ∈ M, site s (fun X => 1-f X) j = avg (space s (Fin n)) g := by
    unfold site ip dot
    rw [sum_avg]
    refine avg_congr fun X _ => ?_
    unfold g atLabel
    rw [← mul_sum,sum_boole,filter_mem_eq_inter,inter_comm]
  have a := sampling dis s g
  have z : avg (layer s T) g = 0 := by
    rw [avg,sum_eq_zero,zero_div]
    intro X hx
    have : X ∩ M = ∅ := disjoint_iff_inter_eq_empty.mp
      (dis.symm.mono_left (mem_powersetCard.mp hx).1)
    simp [g,this]
  rw [e,space,← all,a,z,mul_zero,zero_add,Score.loss]
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (chance_nn _ _ _ _)
  refine avg_mono fun J hj => avg_mono fun Y _ => ?_
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hj
  refine le_mul_of_one_le_right (fail_nn hf _) ?_
  have : J ⊆ (J ∪ Y) ∩ M := subset_inter subset_union_left sub
  have := card_le_card this
  exact_mod_cast (show 1 ≤ ((J ∪ Y) ∩ M).card by have := (mem_Icc.mp hi).1; omega)
theorem Frame.mark_loss (p : Frame m r M T) (o : Balanced (m+1) r G H) (l0 : 0 ≤ l)
    (up : l*upWeight (m+1) r ≤ upWeight m r)
    (low : l*lowWeight (m+1) r ≤ lowWeight m r*wide m r) :
    l*(lowWeight (m+1) r*mass m r G H T) ≤ ∑ j ∈ M, FixedLayer.loss m r G H j := by
  have b := p.balance o
  unfold charge Slice.Score at b
  have u := hit_total (s := r) p.order.disjoint p.all (ind_range G)
  have v := hit_total (s := r-1) p.order.disjoint p.all o.range
  have u0 := loss_nn (ind_range G) M T r T.card
  have v0 := loss_nn o.range M T (r-1) T.card
  rw [← b]
  unfold FixedLayer.loss
  simp only [ip_point,sum_add_distrib,← mul_sum]
  have w : 0 ≤ upWeight m r := up_nonneg p.hm (by have := p.hr; omega)
  have w' : 0 ≤ lowWeight m r*wide m r := by
    refine le_trans (mul_nonneg l0 (low_pos (by have := p.hm; omega)
      (by have := p.hr; omega)).le) low
  have a1 := mul_le_mul_of_nonneg_left u w
  have a2 := mul_le_mul_of_nonneg_left v w'
  have a3 := mul_le_mul_of_nonneg_right up u0
  have a4 := mul_le_mul_of_nonneg_right low v0
  change _ ≤ _*∑ j ∈ M, site r (fun X => 1-ind G X) j+_*∑ j ∈ M, site (r-1) (fun X => 1-H X) j
  linarith only [a1,a2,a3,a4]
theorem loss_nonneg (p : Pair (m+1) r G H) (hm : 2 ≤ m) (hr : 2 ≤ r) (j : Fin n)
    (d0 : 0 ≤ wide m r) : 0 ≤ FixedLayer.loss m r G H j := by
  have t (s : ℕ) (f : Row n → ℝ) (hf : ∀ X, 0 ≤ f X ∧ f X ≤ 1) :
      0 ≤ ip s (fun X => 1-f X) (point j) := by
    rw [ip_point]
    refine div_nonneg (sum_nonneg fun X _ => mul_nonneg (fail_nn hf X) ?_) (Nat.cast_nonneg _)
    unfold atLabel
    split_ifs <;> norm_num
  exact add_nonneg (mul_nonneg (up_nonneg hm hr) (t r _ (ind_range G)))
    (mul_nonneg (mul_nonneg (low_pos hm hr).le d0) (t (r-1) _ p.range))
theorem site_fail (hr : r ≤ n) (f : Row n → ℝ) (j : Fin n) :
    site r (fun X => 1-f X) j = (r:ℝ)/n-site r f j := by
  have c := avg_coord (k := r) (show r ≤ Fintype.card (Fin n) by simpa) j
  rw [Fintype.card_fin] at c
  unfold site ip dot
  rw [← c,← avg_sub]
  exact avg_congr fun X _ => by unfold atLabel; ring
theorem site_insert (p : Pair (m+1) r G H) (hr : 2 ≤ r) (hn : r ≤ n) (j : Fin n) :
    (r:ℝ)*(mean (r-1) H-site (r-1) H j) ≤ ((n:ℝ)-(r-1))*site r (ind G) j := by
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have rp : (0:ℝ) < r := by positivity
  have qp : (0:ℝ) < (r-1:ℕ) := by exact_mod_cast (show 0 < r-1 by omega)
  have c := condition (mem_univ j) (by omega : 1 ≤ r-1) H
  have g := siteMean_link (by omega : 1 ≤ r) (ind G) j
  have h := siteMean_link (by omega : 1 ≤ r-1) H j
  have le : avg (layer (r-1) (univ.erase j)) H ≤ link r (ind G) univ j := by
    refine avg_mono fun Y hy => ?_
    have out : j ∉ Y := fun hj => notMem_erase j univ ((mem_powersetCard.mp hy).1 hj)
    by_cases pos : 0 < H Y
    · have := p.insert pos out
      simp only [ind,this,↓reduceIte]
      exact (p.range Y).2
    · exact (not_lt.mp pos).trans (ind_range G _).1
  rw [← h,card_univ,Fintype.card_fin] at c
  rw [← g] at le
  unfold siteMean at c le
  rw [mul_div_cancel₀ _ (div_pos qp np).ne'] at c
  have cast : ((r-1:ℕ):ℝ) = r-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  have t0 : 0 ≤ (n:ℝ)-(r-1) := by
    have : (r:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [le_div_iff₀ (div_pos rp np)] at le
  have e : (r:ℝ)*(mean (r-1) H-site (r-1) H j) =
      ((n:ℝ)-(r-1))*(avg (layer (r-1) (univ.erase j)) H*(r/n)) := by
    change mean (r-1) H = _ at c
    rw [c,cast]
    field_simp
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_left le t0
end Erdos1020.FixedLayer.Score
end
end

-- Erdos1020General.FixedLayerMarks
section
open Finset
noncomputable section
namespace Erdos1020.FixedLayer.Marks
def low (g C v : ℝ) := 1 - g/(1+C*g) + C*g/(1+C*g)*(v-1)
theorem weight_range {z : ℝ} (h : -1 ≤ z) (k : z ≤ 1) :
    0 ≤ z^2*(2-z^2) ∧ z^2*(2-z^2) ≤ 1 := by
  have s : z^2 ≤ 1 := by nlinarith only [h,k]
  exact ⟨mul_nonneg (sq_nonneg z) (by linarith only [s]),by
    linarith only [sq_nonneg (z^2-1)]⟩
theorem select {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) (c : ι → ℝ) {l : ℝ}
    (lo : ∀ i, -1 ≤ c i) (hi : ∀ i, c i ≤ 1) (inside : ∀ i ∈ S, l ≤ c i)
    (outside : ∀ i ∉ S, c i ≤ l) :
    ∑ i, (c i-l)*(c i^2*(2-c i^2)) ≤ ∑ i ∈ S, c i - S.card*l := by
  have e : ∑ i ∈ S, c i - S.card*l = ∑ i, if i ∈ S then c i-l else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_sub_distrib,sum_const,nsmul_eq_mul]
  rw [e]
  refine sum_le_sum fun i _ => ?_
  have w := weight_range (lo i) (hi i)
  split_ifs with h
  · exact mul_le_of_le_one_right (sub_nonneg.mpr (inside i h)) w.2
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (outside i h)) w.1
structure Bound (V M q l : ℝ) : Prop where
  first : M-l*V ≤ q-l
  second : M ≤ V
  order : l ≤ q
theorem last_positive {n m : ℕ} (hm : 0 < m) (c : Fin n → ℝ) (anti : Antitone c)
    (room : m < n) (total : ∑ i, c i = m)
    (cap : ∑ i ∈ univ.filter (fun i : Fin n => i.val < m), c i < m) :
    0 < c ⟨m-1,by omega⟩ := by
  by_contra! le
  have split := sum_filter_add_sum_filter_not univ (fun i : Fin n => i.val < m) c
  have neg : ∑ i ∈ univ.filter (fun i : Fin n => ¬ i.val < m), c i ≤ 0 :=
    sum_nonpos fun i hi => (anti (show (⟨m-1,by omega⟩ : Fin n) ≤ i from by
      have h := (mem_filter.mp hi).2
      rw [Fin.le_def]
      change m-1 ≤ i.val
      omega)).trans le
  linarith only [split,neg,total,cap]
theorem bound {n m : ℕ} (hm : 0 < m) (c : Fin n → ℝ) (anti : Antitone c)
    (lo : ∀ i, -1 ≤ c i) (hi : ∀ i, c i ≤ 1) (room : m < n)
    (positive : 0 ≤ c ⟨m-1,by omega⟩) :
    let W := fun p : ℕ => (∑ i, c i^p)/(m:ℝ)
    let q := (∑ i ∈ univ.filter (fun i : Fin n => i.val < m), c i)/(m:ℝ)
    let l := max 0 (c ⟨m,room⟩)
    Bound (2*W 2-W 4) (2*W 3-W 5) q l := by
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  let S := univ.filter (fun i : Fin n => i.val < m)
  let l := max 0 (c ⟨m,room⟩)
  have sz : S.card = m := by
    have e : S = Iio (⟨m,room⟩ : Fin n) := by
      ext i
      simp [S,Fin.lt_def]
    rw [e,Fin.card_Iio]
  have inside : ∀ i ∈ S, l ≤ c i := by
    intro i hi
    have lt := (mem_filter.mp hi).2
    apply max_le
    · exact positive.trans (anti (show i ≤ ⟨m-1,_⟩ from by
        rw [Fin.le_def]
        change i.val ≤ m-1
        omega))
    exact anti (show i ≤ ⟨m,room⟩ from by
      rw [Fin.le_def]
      exact lt.le)
  have h := select S c (l := l) lo hi inside (fun i hi => by
      have ge : m ≤ i.val := by
        by_contra! lt
        exact hi (mem_filter.mpr ⟨mem_univ _,lt⟩)
      exact (anti (show (⟨m,room⟩ : Fin n) ≤ i from ge)).trans (le_max_right _ _))
  have total : ∑ i, (c i-l)*(c i^2*(2-c i^2)) =
      2*∑ i, c i^3 - ∑ i, c i^5 - l*(2*∑ i, c i^2 - ∑ i, c i^4) := by
    simp only [mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have dom : 2*∑ i, c i^3 - ∑ i, c i^5 ≤ 2*∑ i, c i^2 - ∑ i, c i^4 := by
    simp only [mul_sum,← sum_sub_distrib]
    refine sum_le_sum fun i _ => ?_
    have w := weight_range (lo i) (hi i)
    linarith only [mul_nonneg (sub_nonneg.mpr (hi i)) w.1]
  rw [total,sz] at h
  dsimp only
  refine ⟨?_,?_,?_⟩
  · have a := div_le_div_of_nonneg_right h mp.le
    refine le_trans (le_of_eq ?_) (a.trans (le_of_eq ?_))
    · dsimp only [l]
      field_simp
    dsimp only [S,l]
    field_simp
  · have a := div_le_div_of_nonneg_right dom mp.le
    refine le_trans (le_of_eq ?_) (a.trans (le_of_eq ?_)) <;> field_simp
  rw [le_div_iff₀ mp]
  have a := card_nsmul_le_sum S c l inside
  rw [sz,nsmul_eq_mul] at a
  linarith only [a]
variable {V M q l g C : ℝ}
theorem case_low (h : Bound V M q l) (hg : 0 ≤ g) (hC : 0 < C) (l0 : 0 ≤ l)
    (cap : q ≤ 1-g) (next : l ≤ C*(1-q)) (hV : V ≤ 1+1/C) : M ≤ low g C V := by
  obtain ⟨a,b,_⟩ := h
  have k0 : 0 ≤ C*g := mul_nonneg hC.le hg
  have den : 0 < 1+C*g := by positivity
  have form : low g C V = (1-g + C*g*V)/(1+C*g) := by
    unfold low
    field_simp
    ring
  rw [form,le_div_iff₀ den]
  have edge : C*(V-1) ≤ 1 := by
    have k := mul_le_mul_of_nonneg_left hV hC.le
    rw [mul_add,mul_one,mul_one_div_cancel hC.ne'] at k
    linarith only [k]
  rcases le_total V 1 with less | more
  · have t : M ≤ 1-g := by linarith only [a,mul_nonneg l0 (sub_nonneg.mpr less),cap]
    linarith only [t,mul_le_mul_of_nonneg_left b k0]
  have w := mul_le_mul_of_nonneg_right next (sub_nonneg.mpr more)
  have u := mul_le_mul_of_nonneg_right cap (sub_nonneg.mpr edge)
  have t : M ≤ 1-g + C*g*(V-1) := by linarith only [a,w,u]
  linarith only [mul_le_mul_of_nonneg_right t den.le,
    mul_le_mul_of_nonneg_left edge (mul_nonneg k0 hg)]
theorem case_high (h : Bound V M q l) (hC : 0 < C)
    (next : l ≤ C*(1-q)) (hV : 1+1/C ≤ V) : M ≤ C/(1+C)*V := by
  obtain ⟨a,_,c⟩ := h
  have edge : 1 ≤ C*(V-1) := by
    have k := mul_le_mul_of_nonneg_left hV hC.le
    rw [mul_add,mul_one,mul_one_div_cancel hC.ne'] at k
    linarith only [k]
  have den : 0 < 1+C := by positivity
  have pos : 0 ≤ V-1 := by
    have : 0 < 1/C := by positivity
    linarith only [hV,this]
  rw [div_mul_eq_mul_div,le_div_iff₀ den]
  rcases le_total (q*(1+C)) C with less | more
  · have t : M ≤ q*V := by linarith only [a,mul_le_mul_of_nonneg_right c pos]
    linarith only [mul_le_mul_of_nonneg_right t den.le,
      mul_le_mul_of_nonneg_right less (by linarith only [pos] : 0 ≤ V)]
  have t : M ≤ q + C*(1-q)*(V-1) := by linarith only [a,mul_le_mul_of_nonneg_right next pos]
  have z := mul_nonneg (sub_nonneg.mpr edge) (sub_nonneg.mpr more)
  linarith only [mul_le_mul_of_nonneg_right t den.le,z]
theorem covered {A F : ℝ} (hA : 0 < A) (order : A ≤ F) (V : ℝ) :
    V ≤ 1+1/A ∨ 1+1/F ≤ V := by
  have h := one_div_le_one_div_of_le hA order
  rcases le_total V (1+1/A) with a | a
  · exact .inl a
  exact .inr (by linarith only [h,a])
theorem split {A F : ℝ} (h : Bound V M q l) (hg : 0 ≤ g) (hA : 0 < A) (order : A ≤ F)
    (l0 : 0 ≤ l) (cap : q ≤ 1-g) (nextA : l ≤ A*(1-q)) (nextF : l ≤ F*(1-q)) :
    (V ≤ 1+1/A ∧ M ≤ low g A V) ∨ (1+1/F ≤ V ∧ M ≤ F/(1+F)*V) := by
  rcases covered hA order V with a | a
  · exact .inl ⟨a,case_low h hg hA l0 cap nextA a⟩
  exact .inr ⟨a,case_high h (hA.trans_le order) nextF a⟩





end Erdos1020.FixedLayer.Marks
end
end

-- Erdos1020General.FixedLayerScoreValues
section
open Finset EMC EMC.Spec Erdos1020.K5M2
noncomputable section
namespace Erdos1020.FixedLayer.Score
open Slice
variable {n m r s : ℕ} {M T : Row n} {G : Family n} {H f : Row n → ℝ} {l h e : ℝ}
def ground (m r : ℕ) := 1+1/(m:ℝ)-1/(m:ℝ)*(1/(r:ℝ))
def meanCost (m r : ℕ) (e : ℝ) := upWeight m r*(lowWeight (m+1) r*(1-e))+
  lowWeight m r*wide m r*((1-1/(r:ℝ))*(lowWeight (m+1) r+upWeight (m+1) r*e))
def worstCost (m r : ℕ) (e : ℝ) :=
  upWeight m r*(1-ground m r*(upWeight (m+1) r*(1-e)))+lowWeight m r*wide m r*(1-1/(r:ℝ))
def peak (m r : ℕ) (e h : ℝ) := 1/(r:ℝ)/ground m r+meanCost m r e/(ground m r*(m*h))
def pit (m r : ℕ) (e h : ℝ) := peak m r e h-worstCost m r e/(ground m r*(m*h))
theorem ground_eq (hm : 2 ≤ m) (hr : 2 ≤ r) (pop : n = (m+1)*r-1) :
    (n:ℝ) = m*r*ground m r ∧ 0 < ground m r := by
  have big : 1 ≤ (m+1)*r := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have mp : (0:ℝ) < m := by positivity
  have rp : (2:ℝ) ≤ r := by exact_mod_cast hr
  have e : (n:ℝ) = (m+1)*r-1 := by
    rw [pop,Nat.cast_sub big]
    push_cast
    ring
  have g : (n:ℝ) = m*r*ground m r := by
    rw [e,ground]
    field_simp
  refine ⟨g,?_⟩
  have : 0 < (n:ℝ) := by
    rw [e]
    linarith only [mul_pos mp (by linarith : (0:ℝ) < r),rp]
  rw [g] at this
  exact pos_of_mul_pos_right this (by positivity)
theorem site_sum (s : ℕ) (f : Row n → ℝ) : ∑ j, site s f j = s*mean s f := by
  unfold site ip dot
  rw [sum_avg,mean,← avg_mul_left]
  refine avg_congr fun X hx => ?_
  unfold atLabel
  rw [← mul_sum,sum_boole,filter_mem_eq_inter,univ_inter,(mem_powersetCard.mp hx).2]
  ring
theorem mean_loss (o : Balanced (m+1) r G H) (hm : 2 ≤ m) (hr : 2 ≤ r)
    (pop : n = (m+1)*r-1) :
    meanLoss m r G H = meanCost m r (excess r G H)/(ground m r*m) := by
  obtain ⟨g,g0⟩ := ground_eq hm hr pop
  obtain ⟨_,lt,_⟩ := off_size hm hr pop
  have mp : (0:ℝ) < m := by positivity
  have rp : (0:ℝ) < r := by positivity
  have a := site_sum r (fun X => 1-ind G X)
  have b := site_sum (r-1) (fun X => 1-H X)
  have one (s : ℕ) (hs : s ≤ n) (f : Row n → ℝ) : mean s (fun X => 1-f X) = 1-mean s f := by
    unfold mean
    rw [avg_sub,avg_const (powersetCard_nonempty.mpr (by simpa))]
  rw [one r lt.le,o.densities.1] at a
  rw [one (r-1) (by omega),o.densities.2,Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one] at b
  have t : ∑ j, FixedLayer.loss m r G H j =
      upWeight m r*∑ j, site r (fun X => 1-ind G X) j +
        lowWeight m r*wide m r*∑ j, site (r-1) (fun X => 1-H X) j := by
    unfold FixedLayer.loss
    simp only [ip_point,sum_add_distrib,← mul_sum]
    rfl
  have w : upWeight (m+1) r = 1-lowWeight (m+1) r := rfl
  rw [meanLoss,t,a,b,g,meanCost,w]
  field_simp
  ring
theorem loss_top (o : Balanced (m+1) r G H) (hm : 2 ≤ m) (hr : 2 ≤ r)
    (pop : n = (m+1)*r-1) (share : upWeight m r*(1/(m:ℝ)) ≤ lowWeight m r*wide m r)
    (j : Fin n) :
    FixedLayer.loss m r G H j ≤ worstCost m r (excess r G H)/(ground m r*m) := by
  obtain ⟨g,g0⟩ := ground_eq hm hr pop
  obtain ⟨rest,lt,_⟩ := off_size hm hr pop
  have mp : (0:ℝ) < m := by positivity
  have rp : (0:ℝ) < r := by positivity
  have ins := site_insert o.toPair hr lt.le j
  have size : (n:ℝ)-(r-1) = m*r := by
    rw [g,ground]
    have : (m:ℝ)*r*ground m r = m*r+r-1 := by unfold ground; field_simp
    rw [ground] at this
    linarith only [this]
  rw [size] at ins
  have ins' : (mean (r-1) H-site (r-1) H j)*(1/(m:ℝ)) ≤ site r (ind G) j := by
    rw [mul_one_div,div_le_iff₀ mp]
    apply le_of_mul_le_mul_left _ rp
    linarith only [ins]
  have s0 : 0 ≤ site (r-1) H j := by
    refine div_nonneg (sum_nonneg fun X _ => mul_nonneg (o.range X).1 ?_) (Nat.cast_nonneg _)
    unfold atLabel
    split_ifs <;> norm_num
  have a := mul_le_mul_of_nonneg_left ins' (up_nonneg hm hr)
  have b := mul_le_mul_of_nonneg_right share s0
  unfold FixedLayer.loss
  change _*ip r (fun X => 1-ind G X) (point j)+_*ip (r-1) (fun X => 1-H X) (point j) ≤ _
  rw [ip_point,ip_point,site_fail lt.le,site_fail (by omega)]
  rw [o.densities.2] at a
  have e1 : (r:ℝ)/n = 1/(ground m r*m) := by rw [g]; field_simp
  have e2 : ((r-1:ℕ):ℝ)/n = (1-1/(r:ℝ))/(ground m r*m) := by
    rw [g,Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one]; field_simp
  rw [e1,e2]
  have t : worstCost m r (excess r G H)/(ground m r*m) =
      upWeight m r*(1/(ground m r*m))-
        upWeight m r*(upWeight (m+1) r*(1-excess r G H)*(1/(m:ℝ)))+
      lowWeight m r*wide m r*((1-1/(r:ℝ))/(ground m r*m)) := by
    unfold worstCost
    field_simp
  rw [t]
  linarith only [a,b]
theorem low_two (hr : 2 ≤ r) : lowWeight 2 r = 1/2 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hr
  apply inv_injective
  rw [← one_div,Weights.inv_b (by decide) (by omega),Weights.by_marks (m := 1) (by decide) (by omega)]
  norm_num [Weights.ratioM,prod_range_succ]
  ring_nf
  field_simp
  ring
theorem share_le (hm : 2 ≤ m) (hr : 2 ≤ r) :
    upWeight m r*(1/(m:ℝ)) ≤ lowWeight m r*wide m r := by
  have mp : (2:ℝ) ≤ m := by exact_mod_cast hm
  have rp : (2:ℝ) ≤ r := by exact_mod_cast hr
  have x : 1/(m:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) mp
  have x0 : 0 < 1/(m:ℝ) := by positivity
  have y : 1/(r:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) rp
  have y0 : 0 < 1/(r:ℝ) := by positivity
  have x' : 2 < m → 1/(m:ℝ) ≤ 1/3 := fun lt =>
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 3 ≤ m by omega))
  unfold upWeight wide
  generalize 1/(m:ℝ) = u at *
  generalize 1/(r:ℝ) = v at *
  rcases hm.eq_or_lt with e | lt
  · subst e
    rw [low_two hr]
    nlinarith only [x,y,x0,y0]
  have third := Weights.third hm hr
  nlinarith only [third,x' lt,y,x0,y0,mul_nonneg x0.le (sub_nonneg.mpr third)]
variable (o : Balanced (m+1) r G H) (hm : 2 ≤ m) (hr : 2 ≤ r) (pop : n = (m+1)*r-1)
include o hm hr pop
theorem mark_form (h0 : 0 < h) (j : Fin n) :
    mark m r G H h j = peak m r (excess r G H) h-FixedLayer.loss m r G H j/h := by
  obtain ⟨g,g0⟩ := ground_eq hm hr pop
  have mp : (0:ℝ) < m := by positivity
  have rp : (0:ℝ) < r := by positivity
  rw [mark,mean_loss o hm hr pop,peak,g]
  field_simp
  ring
theorem mark_range (h0 : 0 < h) (j : Fin n) :
    pit m r (excess r G H) h ≤ mark m r G H h j ∧
      mark m r G H h j ≤ peak m r (excess r G H) h := by
  obtain ⟨g,g0⟩ := ground_eq hm hr pop
  have mp : (0:ℝ) < m := by positivity
  rw [mark_form o hm hr pop h0 j]
  have d0 : 0 ≤ wide m r := by
    have a := share_le hm hr
    have b := mul_nonneg (up_nonneg hm hr) (by positivity : 0 ≤ 1/(m:ℝ))
    exact nonneg_of_mul_nonneg_right (b.trans a) (low_pos hm hr)
  have a := div_le_div_of_nonneg_right (loss_top o hm hr pop (share_le hm hr) j) h0.le
  rw [div_div,mul_assoc] at a
  have b := div_nonneg (loss_nonneg o.toPair hm hr j d0) h0.le
  exact ⟨sub_le_sub_left a _,sub_le_self _ b⟩
theorem prefix_gap (hr3 : 3 ≤ r) (h0 : 0 < h) (top : peak m r (excess r G H) h ≤ 1)
    (l0 : 0 ≤ l) (up : l*upWeight (m+1) r ≤ upWeight m r)
    (low : l*lowWeight (m+1) r ≤ lowWeight m r*wide m r)
    (w : gapOf m r*(m*h) ≤ l*(lowWeight (m+1) r*mass m r G H (ext n (m+1)))) :
    PrefixGap m r G H h := by
  have mp : (0:ℝ) < m := by positivity
  have p := initial hm hr3 pop
  have b := w.trans (p.mark_loss o l0 up low)
  have e : univ.filter (fun i : Fin n => i.val < m) = marks n m := by
    ext i
    simp [marks,ext]
  rw [PrefixGap,e,div_le_iff₀ mp]
  simp only [mark_form o hm hr pop h0,sum_sub_distrib,sum_const,p.size,nsmul_eq_mul,← sum_div]
  have c := (le_div_iff₀ h0).mpr (by linarith only [b] :
    gapOf m r*m*h ≤ ∑ j ∈ marks n m, FixedLayer.loss m r G H j)
  linarith only [c,mul_le_mul_of_nonneg_left top mp.le]
theorem threshold (h0 : 0 < h) (gp : 0 < gapOf m r)
    (range : ∀ i, -1 ≤ mark m r G H h i ∧ mark m r G H h i ≤ 1)
    (gap : PrefixGap m r G H h) : Threshold m r G H h := by
  have mp : (0:ℝ) < m := by positivity
  have room : m < n := by
    have := Nat.mul_le_mul_left (m+1) hr
    omega
  let c := mark m r G H h
  have anti : Antitone c := mark_antitone o.toPair hm hr pop h0.le
  have cap := gap
  rw [PrefixGap,div_le_iff₀ mp] at cap
  have pos := Marks.last_positive (by omega : 0 < m) c anti room (mark_sum hm hr pop)
    (lt_of_le_of_lt cap (by linarith only [mul_pos gp mp]))
  have b := Marks.bound (by omega : 0 < m) c anti (fun i => (range i).1) (fun i => (range i).2)
    room pos.le
  obtain ⟨f,_,ord⟩ := b
  dsimp only at f ord
  have l0 : 0 ≤ max 0 (c ⟨m,room⟩) := le_max_left _ _
  unfold Threshold
  change (∑ i ∈ _,c i)/_ ≤ _ at gap
  change 2*moment m r G H h 3-moment m r G H h 5-_*(2*moment m r G H h 2-moment m r G H h 4) ≤
    _ at f
  generalize max 0 (c ⟨m,room⟩) = l at *
  generalize (∑ i ∈ univ.filter (fun i : Fin n => i.val < m), c i)/(m:ℝ) = q at *
  generalize 2*moment m r G H h 2-moment m r G H h 4 = V at *
  rcases le_total V 1 with v | v
  · rw [max_eq_left v]
    linarith only [f,gap,mul_nonneg l0 (sub_nonneg.mpr v)]
  rw [max_eq_right v]
  have a := mul_le_mul_of_nonneg_right ord (sub_nonneg.mpr v)
  have b := mul_le_mul_of_nonneg_right gap (zero_le_one.trans v)
  linarith only [f,a,b]
end Erdos1020.FixedLayer.Score
end
end

-- Erdos1020General.FixedLayerScoreSecond
section
open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.FixedLayer.Score
open Slice
variable {n m r : ℕ} {G : Family n} {H f g : Row n → ℝ} {h e s : ℝ}
def bulk (m r : ℕ) (e : ℝ) :=
  upWeight (m+1) r*lowWeight (m+1) r+(lowWeight m r-lowWeight (m+1) r)^2*e-
    lowWeight m r^2*(1-(1-1/(r:ℝ))*wide m r)*upWeight (m+1) r*
      (lowWeight (m+1) r+upWeight (m+1) r*e)
def second (m r : ℕ) := (1/(m:ℝ))*(1-1/(r:ℝ))/(1-2*(1/(m:ℝ)*(1/(r:ℝ))))
def third (m r : ℕ) :=
  second m r*(1/(m:ℝ)*(1-2*(1/(r:ℝ))))/(1-3*(1/(m:ℝ)*(1/(r:ℝ))))
def pay (m r : ℕ) := wide m r*upWeight m r^2*
  (1-1/(m:ℝ)/wide m r*second m r)/(1-1/(m:ℝ))
def force (m r : ℕ) (e : ℝ) := pay m r*e+
  (1-lowWeight (m+1) r-(lowWeight m r-lowWeight (m+1) r)*e)*wide m r*
    ((lowWeight m r-lowWeight (m+1) r)*m)
def space₁ (m r : ℕ) := wide m r/(ground m r*(ground m r-1/(m:ℝ)*(1/(r:ℝ))))
theorem small_parts (hm : 2 ≤ m) (hr : 3 ≤ r) : 0 < 1/(m:ℝ) ∧ 1/(m:ℝ) ≤ 1/2 ∧
    0 < 1/(r:ℝ) ∧ 1/(r:ℝ) ≤ 1/3 ∧ 1/(m:ℝ)*(1/(r:ℝ)) ≤ 1/6 ∧ 0 < wide m r := by
  have a : 1/(m:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm)
  have b : 1/(r:ℝ) ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hr)
  have a0 : 0 < 1/(m:ℝ) := by positivity
  have b0 : 0 < 1/(r:ℝ) := by positivity
  have c := mul_le_mul a b b0.le (by norm_num)
  refine ⟨a0,a,b0,b,by linarith only [c],?_⟩
  unfold wide
  linarith only [c]
theorem rates (hm : 2 ≤ m) (hr : 3 ≤ r) (pop : n = (m+1)*r-1) :
    rate n r*wide m r = 1/(m:ℝ) ∧ rate n r*capTwo n r = second m r ∧
      rate n r*capThree n r = third m r ∧ push n m r = pay m r := by
  obtain ⟨_,_,_,_,_,d0⟩ := small_parts hm hr
  have q : rate n r*wide m r = 1/(m:ℝ) := (rate_share hm (by omega) pop).symm
  have t : rate n r*capTwo n r = second m r := by
    rw [capTwo_form hm hr pop,second,← q]
    ring
  refine ⟨q,t,?_,?_⟩
  · rw [capThree_form hm hr pop,third,← t]
    ring
  · rw [push,pay,← t,← q,mul_div_cancel_right₀ _ d0.ne']
    ring
theorem bulk_eq (hm : 2 ≤ m) (hr : 3 ≤ r) (pop : n = (m+1)*r-1) (e : ℝ) :
    varLimit n m r e (upWeight (m+1) r*(1-e)) = (1-e)*bulk m r e := by
  dsimp only [varLimit]
  rw [lift_eq hm (by omega) pop,bulk,wide,xParam,upWeight]
  ring
theorem line_var (hm : 2 ≤ m) (hr : 3 ≤ r) (pop : n = (m+1)*r-1) :
    (m:ℝ)*kap n r = space₁ m r ∧ 0 < space₁ m r ∧ (m:ℝ)/n = 1/(r:ℝ)/ground m r := by
  obtain ⟨g,g0⟩ := ground_eq hm (by omega : 2 ≤ r) pop
  obtain ⟨x0,x1,y0,y1,xy,d0⟩ := small_parts hm hr
  have mp : (0:ℝ) < m := by positivity
  have rp : (0:ℝ) < r := by positivity
  have u : 0 < ground m r-1/(m:ℝ)*(1/(r:ℝ)) := by
    unfold ground
    linarith only [x0,xy]
  refine ⟨?_,div_pos d0 (mul_pos g0 u),by rw [g]; field_simp⟩
  have a : (n:ℝ)-r = m*r*wide m r := by
    rw [g,ground,wide]
    field_simp
    ring
  have b : (n:ℝ)-1 = m*r*(ground m r-1/(m:ℝ)*(1/(r:ℝ))) := by
    rw [g]
    field_simp
  unfold kap space₁
  rw [a,b,g]
  field_simp
theorem moment_eq (hm : 2 ≤ m) (hr : 3 ≤ r) (pop : n = (m+1)*r-1) (h0 : 0 < h) :
    moment m r G H h 2 = 1/(r:ℝ)/ground m r+
      linearGram r (mix m r G H) (mix m r G H)*space₁ m r/(m*h)^2 := by
  obtain ⟨a,b,c⟩ := line_var hm hr pop
  have mp : (0:ℝ) < m := by positivity
  have e := linear_energy (G := G) (H := H) hm (by omega : 2 ≤ r) pop h0.ne'
  rw [← a] at b ⊢
  have k := pos_of_mul_pos_right b mp.le
  rw [e,← c]
  field_simp
  ring
section
variable (o : Balanced (m+1) r G H) (hm : 2 ≤ m) (hr : 3 ≤ r) (pop : n = (m+1)*r-1)
include o hm hr pop
theorem energy_upper : linearGram r (mix m r G H) (mix m r G H) ≤
    (1-excess r G H)*bulk m r (excess r G H) := by
  have lt := (off_size hm (by omega : 2 ≤ r) pop).2.1
  rw [← bulk_eq hm hr pop,← o.densities.2]
  exact (linear_size (by omega) lt _).2.trans (mix_variance o (by omega) lt.le)
theorem energy_lower (ls : LSStatement m r) :
    (1-excess r G H)*force m r (excess r G H) ≤
      (1-third m r)*linearGram r (mix m r G H) (mix m r G H)+
        third m r*((1-excess r G H)*bulk m r (excess r G H)) := by
  obtain ⟨a,_,b,c⟩ := rates hm hr pop
  obtain ⟨x0,_⟩ := small_parts hm hr
  have q := rate_pos (by omega : 2 ≤ r) (off_size hm (by omega : 2 ≤ r) pop).2.1
  have v := volume o hm hr pop ls
  rw [b,c,o.densities.2,bulk_eq hm hr pop] at v
  refine le_trans (le_of_eq ?_) v
  have t : tail m r G H = (1-excess r G H)*wide m r*
      ((lowWeight m r-lowWeight (m+1) r)*m) := by
    rw [tail,div_eq_iff q.ne',middle]
    have : rate n r*wide m r*m = 1 := by rw [a]; field_simp
    linear_combination -(1-excess r G H)*(lowWeight m r-lowWeight (m+1) r)*this
  rw [t,force,middle]
  ring
theorem excess_small (ls : LSStatement m r) (t1 : third m r ≤ 1)
    (left : bulk m r (59/100) < force m r (59/100)) (right : bulk m r 1 < force m r 1) :
    excess r G H < 59/100 := by
  have a := energy_lower o hm hr pop ls
  have b := energy_upper o hm hr pop
  have c := (o.nontrivial (by omega) (by omega)).1
  by_contra! large
  have d : force m r (excess r G H) ≤ bulk m r (excess r G H) := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr c)
    linarith only [a,mul_le_mul_of_nonneg_left b (sub_nonneg.mpr t1)]
  unfold force bulk at *
  generalize excess r G H = e at *
  have u := mul_nonneg (sub_nonneg.mpr large) (sub_nonneg.mpr right.le)
  have w := mul_nonneg (sub_nonneg.mpr c.le) (sub_nonneg.mpr left.le)
  have w' := mul_pos (sub_pos.mpr c) (sub_pos.mpr left)
  nlinarith only [d,u,w']
omit o pop in
theorem bulk_mono (one : 0 < bulk m r 1)
    (start : (lowWeight m r-lowWeight (m+1) r)^2 < bulk m r 0)
    (hs : 0 ≤ s) (le : s ≤ e) (he : e ≤ 1) : (1-e)*bulk m r e ≤ (1-s)*bulk m r s := by
  have q0 : 0 ≤ lowWeight m r^2*(1-(1-1/(r:ℝ))*wide m r)*upWeight (m+1) r^2 := by
    obtain ⟨x0,x1,y0,y1,xy,d0⟩ := small_parts hm hr
    have d1 : wide m r ≤ 1 := by unfold wide; linarith only [mul_pos x0 y0]
    have : (1-1/(r:ℝ))*wide m r ≤ 1 := by
      exact (mul_le_of_le_one_left d0.le (by linarith only [y0])).trans d1
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr this)) (sq_nonneg _)
  let σ := (lowWeight m r-lowWeight (m+1) r)^2-
    lowWeight m r^2*(1-(1-1/(r:ℝ))*wide m r)*upWeight (m+1) r^2
  have form (e : ℝ) : bulk m r e = bulk m r 0+σ*e := by unfold bulk σ; ring
  rw [form] at one ⊢
  rw [form s]
  have σ1 : σ < bulk m r 0 := by unfold σ; linarith only [start,q0]
  have key : 0 ≤ bulk m r 0-σ*(1-e-s) := by
    rcases le_total 0 σ with p | p
    · nlinarith only [p,σ1,hs,le]
    · nlinarith only [p,one,hs,le,he]
  have := mul_nonneg (sub_nonneg.mpr le) key
  linarith only [this]
theorem second_upper (h0 : 0 < h) (one : 0 < bulk m r 1)
    (start : (lowWeight m r-lowWeight (m+1) r)^2 < bulk m r 0) :
    moment m r G H h 2 ≤ 1/(r:ℝ)/ground m r+
      (1-eMin (m+1) r)*bulk m r (eMin (m+1) r)*space₁ m r/(m*h)^2 := by
  have e0 : 0 ≤ eMin (m+1) r := mul_nonneg (by positivity)
    (lower_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)).le
  have a := (energy_upper o hm hr pop).trans
    (bulk_mono hm hr one start e0 (o.edge (by omega) (by omega) pop)
      (o.nontrivial (by omega) (by omega)).1.le)
  rw [moment_eq hm hr pop h0]
  have v := (line_var hm hr pop).2.1
  have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right a v.le) (sq_nonneg (m*h))
  linarith only [this]
theorem second_lower {l : ℝ} (ls : LSStatement m r) (h0 : 0 < h)
    (t1 : third m r < 1) (small : excess r G H ≤ 59/100)
    (slope : force m r 0-third m r*bulk m r 0 ≤ force m r 1-third m r*bulk m r 1)
    (left : l*((1-third m r)*(m*h)^2) ≤ (1-eMin (m+1) r)*
      (force m r (eMin (m+1) r)-third m r*bulk m r (eMin (m+1) r))*space₁ m r)
    (right : l*((1-third m r)*(m*h)^2) ≤ (1-59/100)*
      (force m r (59/100)-third m r*bulk m r (59/100))*space₁ m r) :
    1/(r:ℝ)/ground m r+l ≤ moment m r G H h 2 := by
  have v := (line_var hm hr pop).2.1
  have mp : (0:ℝ) < m := by positivity
  have a := energy_lower o hm hr pop ls
  have start := o.edge (by omega) (by omega) pop
  rw [moment_eq hm hr pop h0]
  refine add_le_add_right ?_ _
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr t1)
  have b : l*((1-third m r)*(m*h)^2) ≤ (1-excess r G H)*
      (force m r (excess r G H)-third m r*bulk m r (excess r G H))*space₁ m r := by
    let F := fun e => force m r e-third m r*bulk m r e
    let σ := F 1-F 0
    have form (e : ℝ) : force m r e-third m r*bulk m r e = F 0+σ*e := by
      unfold σ F force bulk
      ring
    have σ0 : 0 ≤ σ := sub_nonneg.mpr slope
    rw [form] at left right ⊢
    generalize excess r G H = e at *
    generalize eMin (m+1) r = s at *
    generalize l*((1-third m r)*(m*h)^2) = L at *
    rcases start.eq_or_lt with q | q
    · rwa [← q]
    have width : 0 < 59/100-s := by linarith only [q,small]
    have p1 := mul_le_mul_of_nonneg_left left (sub_nonneg.mpr small)
    have p2 := mul_le_mul_of_nonneg_left right (sub_nonneg.mpr q.le)
    have p3 := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg σ0 (sub_nonneg.mpr small))
      (sub_nonneg.mpr q.le)) width.le) v.le
    apply le_of_mul_le_mul_left _ width
    linarith only [p1,p2,p3]
  have c := mul_le_mul_of_nonneg_right a v.le
  linarith only [b,c]
end
end Erdos1020.FixedLayer.Score
end
end

-- Erdos1020General.FixedLayerScoreCornerRates
section
open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.FixedLayer.Score
open Slice
variable {n k r j i : ℕ} {G : Family n} {H f : Row n → ℝ} {e a b x M : ℝ} {c : Fin n → ℝ}
structure Corner (k r : ℕ) (G : Family n) (H : Row n → ℝ) : Prop
    extends Balanced (k+1) r G H where
  middle : excess r G H ≤ 59/100
theorem Corner.excess_nonneg (p : Corner k r G H) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (pop : n = (k+1)*r-1) : 0 ≤ excess r G H :=
  (mul_nonneg (by positivity) (lower_pos (by omega : 2 ≤ k+1) hr).le).trans
    (p.edge (by omega) hr pop)
theorem Corner.test_average (p : Corner k r G H) (hn : r ≤ n) :
    mean r (upperTest k r G H) =
      upWeight k r + (lowWeight k r - lowWeight (k+1) r) * (1 - excess r G H) := by
  rw [test_mean hn,Score,p.densities.1,p.densities.2]
  unfold upWeight
  ring
theorem Corner.slack_mean (p : Corner k r G H) (hn : r ≤ n) :
    avgSlack k r G H = -(lowWeight k r - lowWeight (k+1) r) * (1-excess r G H) /
      (rate n r * lowWeight (k+1) r) := by
  rw [avgSlack,p.test_average hn]
  ring
theorem Corner.energy_test (p : Corner k r G H) (hk : 3 ≤ k)
    (hr : 3 ≤ r) (pop : n = (k+1)*r-1) (ls : LSStatement k r) :
    let e := excess r G H
    let d := lowWeight k r - lowWeight (k+1) r
    let mu := upWeight k r + d*(1-e)
    mixBound k r e + ((k:ℝ)-1/(r:ℝ))*mu*d*(1-e) ≤
      lowWeight (k+1) r^2 * energy k r G H + xParam k ^ 2/4 := by
  have a : 2 ≤ k := by omega
  have t : 2 ≤ r := by omega
  have hn := (off_size a t pop).2.1
  obtain ⟨l,u⟩ := p.sandwich hk hr pop ls
  have pb := low_pos (by omega : 2 ≤ k+1) t
  have pr := rate_pos t hn
  have eq : lowWeight (k+1) r * mean r (upperTest k r G H) * avgSlack k r G H =
      -(mean r (upperTest k r G H) / rate n r) *
        (lowWeight k r - lowWeight (k+1) r) * (1-excess r G H) := by
    rw [p.slack_mean hn.le]
    field_simp
  rw [eq,div_rate a t pop,p.test_average hn.le] at u
  dsimp only
  linarith only [l,u]
def cost (k r : ℕ) (e : ℝ) :=
  let d := lowWeight k r - lowWeight (k+1) r
  ((k:ℝ)-1/(r:ℝ))*(upWeight k r+d*(1-e))*d
theorem loss_base (hk : 3 ≤ k) (hr : 3 ≤ r) (eu : e ≤ 1) {a d : ℝ}
    (l : 0 ≤ a) (a0 : a ≤ upWeight k r) (pos : 0 ≤ d)
    (dl : d ≤ lowWeight k r - lowWeight (k+1) r) :
    ((k:ℝ)-1/(r:ℝ))*a*d ≤ cost k r e := by
  have y : (1:ℝ)/r ≤ 1/3 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hr)
  have f : 0 ≤ (k:ℝ)-1/(r:ℝ) := by linarith only [y,show (3:ℝ) ≤ k by exact_mod_cast hk]
  have z := a0.trans (le_add_of_nonneg_right (mul_nonneg (pos.trans dl) (sub_nonneg.mpr eu)))
  exact mul_le_mul (mul_le_mul_of_nonneg_left z f) dl pos (mul_nonneg f (l.trans z))
theorem mix_base (hk : 3 ≤ k) (hr : 3 ≤ r) (ep : 0 ≤ e) (el : e ≤ 1) {a : ℝ}
    (ap : 0 ≤ a) (la : a ≤ upWeight k r) :
    a^2 * e * (1-e) ≤ mixBound k r e := by
  have y : (1:ℝ)/r ≤ 1/3 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hr)
  have xp := (x_pos (by omega : 2 ≤ k)).le
  have s : 1 ≤ (1-xParam k*(1/(r:ℝ)))*(1+xParam k) := by
    have q := mul_le_mul y (add_le_add_right (x_half (by omega : 2 ≤ k)) 1)
      (by positivity) (by norm_num)
    linarith only [mul_le_mul_of_nonneg_left q xp,xp]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ ap la 2).trans (le_mul_of_one_le_left (sq_nonneg _) s)) ep) (sub_nonneg.mpr el)
def inflation (n r : ℕ) := ((n:ℝ)-1)/(n-r)
theorem inv24 (hk : 24 ≤ k) : 1/(k:ℝ) ≤ 1/24 :=
  one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk)
theorem corner_weights (hk : 24 ≤ k) (hr : 24 ≤ r) :
    351/1000 ≤ lowWeight (k+1) r ∧ lowWeight (k+1) r ≤ lowWeight k r ∧
    lowWeight k r ≤ 377/1000 := by
  have t : 2 ≤ r := by omega
  have kp : (24:ℝ) ≤ k := by exact_mod_cast hk
  have u := Weights.delta (by omega : 2 ≤ k) t
  refine ⟨le_trans ?_ (Weights.tail (by omega) t),?_,?_⟩
  · linarith only [inv24 hr]
  · linarith only [u,show 0 ≤ 1/(6*(k:ℝ)*(k+1)) by positivity]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  refine (Weights.affine (by omega) t).trans ?_
  have jp : (23:ℝ) ≤ j := by exact_mod_cast (show 23 ≤ j by omega)
  unfold Weights.linear
  field_simp
  linarith only [jp]
theorem corner_inflation (hk : 24 ≤ k) (hr : 24 ≤ r) (pop : n = (k+1)*r-1) :
    inflation n r ≤ 521/500 := by
  have kp : (24:ℝ) ≤ k := by exact_mod_cast hk
  have rp : (24:ℝ) ≤ r := by exact_mod_cast hr
  have hn := (off_size (by omega : 2 ≤ k) (by omega : 2 ≤ r) pop).2.1
  have pos : 0 < (n:ℝ)-r := sub_pos.mpr (by exact_mod_cast hn)
  have f : (n:ℝ) = ((k:ℝ)+1)*r - 1 := by
    rw [pop,Nat.cast_sub (show 1 ≤ (k+1)*r by omega),Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  rw [inflation,div_le_iff₀ pos]
  linarith only [f,rp,mul_le_mul_of_nonneg_right kp (Nat.cast_nonneg (α := ℝ) r)]
theorem corner_loss (hk : 24 ≤ k) (hr : 24 ≤ r) (eu : e ≤ 1) :
    199/2000 * xParam k ≤ cost k r e := by
  have a : 623/1000 ≤ upWeight k r := by
    rw [upWeight]
    linarith only [(corner_weights hk hr).2.2]
  refine le_trans ?_ (loss_base (by omega) (by omega) eu (by norm_num) a (by positivity)
    (Weights.delta (by omega) (by omega)))
  have kp : (24:ℝ) ≤ k := by exact_mod_cast hk
  have rp : (24:ℝ) ≤ r := by exact_mod_cast hr
  unfold xParam
  field_simp
  linarith only [rp,mul_le_mul_of_nonneg_right kp (Nat.cast_nonneg (α := ℝ) r)]
theorem corner_mix (hk : 24 ≤ k) (hr : 24 ≤ r) (ep : 0 ≤ e) (eu : e ≤ 1) :
    (623/1000)^2*e*(1-e) ≤ mixBound k r e := by
  refine mix_base (by omega) (by omega) ep eu (by norm_num) ?_
  rw [upWeight]
  linarith only [(corner_weights hk hr).2.2]
theorem corner_base (p : Corner k r G H) (hk : 24 ≤ k) (hr : 24 ≤ r)
    (pop : n = (k+1)*r-1) (ls : LSStatement k r) :
    3/100*xParam k+3/20*excess r G H ≤ lowWeight (k+1) r^2*energy k r G H := by
  have e := p.middle
  have ep := p.excess_nonneg (by omega) (by omega) pop
  have x := mul_le_mul_of_nonneg_left (inv24 hk) (x_pos (by omega : 2 ≤ k)).le
  change xParam k * xParam k ≤ _ at x
  have g := (add_le_add (corner_mix hk hr ep (by linarith))
    (mul_le_mul_of_nonneg_right (corner_loss hk hr (by linarith : excess r G H ≤ 1))
      (by linarith : 0 ≤ 1-excess r G H))).trans (p.energy_test (by omega) (by omega) pop ls)
  linarith only [g,x,mul_le_mul_of_nonneg_left e ep,ep,x_pos (by omega : 2 ≤ k),
    mul_le_mul_of_nonneg_left e (x_pos (by omega : 2 ≤ k)).le]
theorem Corner.energy_pos (p : Corner k r G H) (hk : 24 ≤ k) (hr : 24 ≤ r)
    (pop : n = (k+1)*r-1) (ls : LSStatement k r) : 0 < energy k r G H := by
  have a := corner_base p hk hr pop ls
  have b := p.excess_nonneg (by omega) (by omega) pop
  exact pos_of_mul_pos_right (by linarith only [a,b,x_pos (by omega : 2 ≤ k)] :
    0 < lowWeight (k+1) r^2 * energy k r G H) (sq_nonneg _)
theorem Corner.small_rates (p : Corner k r G H) (hk : 24 ≤ k) (hr : 24 ≤ r)
    (pop : n = (k+1)*r-1) (ls : LSStatement k r) (small : energy k r G H ≤ 1/16) :
    xParam k ≤ 2*energy k r G H ∧ excess r G H ≤ 2/5*energy k r G H ∧
    excess r G H ≤ 1/40 ∧ 607/1000 ≤ mean (r-1) H := by
  have s : 3 ≤ k := by omega
  have t : 3 ≤ r := by omega
  have lt := (p.nontrivial (by omega) (by omega)).1
  have ep := p.excess_nonneg (by omega) (by omega) pop
  have v := p.energy_pos hk hr pop ls
  have xp := (x_pos (by omega : 2 ≤ k)).le
  obtain ⟨bl,bb,bu⟩ := corner_weights hk hr
  have b2 := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by linarith : 0 ≤ lowWeight (k+1) r) (bb.trans bu) 2) v.le
  have e : excess r G H ≤ 81/1000 := by
    linarith only [(corner_base p hk hr pop ls).trans b2,xp,small]
  have mm := add_le_add (corner_mix hk hr ep lt.le)
    (mul_le_mul_of_nonneg_right (corner_loss hk hr lt.le) (sub_nonneg.mpr lt.le))
  have g := mm.trans (p.energy_test s t pop ls)
  have x := mul_le_mul_of_nonneg_left (inv24 hk) xp
  change xParam k * xParam k ≤ _ at x
  have a : (199/2000*(919/1000)-1/96)*xParam k + (623/1000)^2*(919/1000)*excess r G H ≤
      (377/1000)^2 * energy k r G H := by
    linarith only [g,x,b2,mul_le_mul_of_nonneg_left e xp,mul_le_mul_of_nonneg_left e ep]
  have z : excess r G H ≤ 2/5*energy k r G H := by linarith only [a,xp,v]
  have j : excess r G H ≤ 1/40 := by linarith only [z,small]
  refine ⟨by linarith only [a,ep,v],z,j,?_⟩
  rw [p.densities.2,upWeight]
  linarith only [mul_le_mul (by linarith : 623/1000 ≤ 1-lowWeight (k+1) r)
    (by linarith : 39/40 ≤ 1-excess r G H) (by norm_num) (by linarith)]
def supportMass (k r : ℕ) (G : Family n) (H : Row n → ℝ) :=
  ip r (nested (r-1) H) (slack k r G H)
theorem Corner.mass_le (p : Corner k r G H) (hk : 3 ≤ k) (hr : 3 ≤ r)
    (pop : n = (k+1)*r-1) (ls : LSStatement k r) :
    lowWeight (k+1) r * supportMass k r G H ≤ totalSlack k r G H := by
  rw [totalSlack,split_pair]
  have u := p.gap_slack (by omega) (by omega) pop ls
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (mul_nonneg (up_nonneg (by omega) (by omega)) u)) (low_pos (by omega) (by omega)).le
theorem Corner.mean_cost (p : Corner k r G H) (hk : 3 ≤ k) (hr : 3 ≤ r)
    (pop : n = (k+1)*r-1) :
    lowWeight (k+1) r * mean r (upperTest k r G H) * avgSlack k r G H =
      -(cost k r (excess r G H) * (1-excess r G H)) := by
  have a : 2 ≤ k := by omega
  have t : 2 ≤ r := by omega
  have hn := (off_size a t pop).2.1
  have pb := low_pos (by omega : 2 ≤ k+1) t
  have pr := rate_pos t hn
  have eq : lowWeight (k+1) r * mean r (upperTest k r G H) * avgSlack k r G H =
      -(mean r (upperTest k r G H) / rate n r) *
        (lowWeight k r - lowWeight (k+1) r) * (1-excess r G H) := by
    rw [p.slack_mean hn.le]
    field_simp
  rw [eq,div_rate a t pop,p.test_average hn.le,cost]
  ring
theorem Corner.mean_sign (p : Corner k r G H)
    (hk : 3 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1) : avgSlack k r G H ≤ 0 := by
  have hn := (off_size (by omega : 2 ≤ k) (by omega : 2 ≤ r) pop).2.1
  have b := low_pos (by omega : 2 ≤ k+1) (by omega : 2 ≤ r)
  have s := rate_pos (by omega : 2 ≤ r) hn
  have d := Weights.delta (by omega : 2 ≤ k) (by omega : 2 ≤ r)
  have a := (p.nontrivial (by omega) (by omega)).1
  rw [p.slack_mean hn.le]
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr ((by positivity : 0 ≤ 1/(6*(k:ℝ)*(k+1))).trans d))
    (sub_nonneg.mpr a.le)) (mul_pos s b).le
theorem Corner.mass_bound (p : Corner k r G H) (hk : 24 ≤ k) (hr : 24 ≤ r)
    (pop : n = (k+1)*r-1) (ls : LSStatement k r) (small : energy k r G H ≤ 1/16) :
    supportMass k r G H ≤ 377/1000*energy k r G H - 227/1000*xParam k := by
  have v := p.energy_pos hk hr pop ls
  have e := (p.small_rates hk hr pop ls small).2.2.1
  have xp := (x_pos (by omega : 2 ≤ k)).le
  have lt := (p.nontrivial (by omega) (by omega)).1
  have w := (corner_weights hk hr).2
  have b := w.1.trans w.2
  have pos := low_pos (by omega : 2 ≤ k+1) (by omega : 2 ≤ r)
  have u := (p.mass_le (by omega) (by omega) pop ls).trans
    (p.sandwich (by omega) (by omega) pop ls).2
  rw [p.mean_cost (by omega) (by omega) pop] at u
  have g := mul_le_mul (corner_loss hk hr lt.le)
    (by linarith : 39/40 ≤ 1-excess r G H) (by norm_num)
    ((by positivity : 0 ≤ 199/2000*xParam k).trans (corner_loss hk hr lt.le))
  have x : xParam k * xParam k ≤ (1/24)*xParam k :=
    mul_le_mul_of_nonneg_right (inv24 hk) xp
  apply le_of_mul_le_mul_left _ pos
  linarith only [u,g,x,xp,mul_le_mul_of_nonneg_right b xp,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b pos.le) v.le]
end Erdos1020.FixedLayer.Score
end
end

-- Erdos1020General.FixedLayerScoreCornerField
section
open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.FixedLayer.Score
open Slice
variable {n k r j i : ℕ} {G : Family n} {H f : Row n → ℝ} {e a b x M : ℝ} {c : Fin n → ℝ}
def higherSlack (k r : ℕ) (G : Family n) (H : Row n → ℝ) (X : Row n) :=
  slack k r G H X - avgSlack k r G H - lin (label k r G H) X
theorem lin_blend (r : ℕ) (G : Family n) (H : Row n → ℝ) (a b : ℝ) :
    linPart r (blend r G H a b) =
      fun X => a * linPart r (ind G) X + b * linPart r (nested (r-1) H) X := by
  ext X
  unfold linPart lin
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold coeff blend
  simp only [add_mul,mul_assoc,avg_add,avg_mul_left]
  ring
theorem gram_blend (r : ℕ) (G : Family n) (H : Row n → ℝ) (a b : ℝ) :
    let V := nested (r-1) H
    linearGram r (blend r G H a b) (blend r G H a b) =
      a^2 * linearGram r (ind G) (ind G) + 2*a*b*linearGram r (ind G) V + b^2 * linearGram r V V := by
  dsimp only [linearGram,ip]
  rw [lin_blend]
  simp only [dot,← avg_mul_left,← avg_add]
  refine avg_congr fun X _ => ?_
  ring
theorem Corner.lift_energy (p : Corner k r G H) (hk : 3 ≤ k) (hr : 3 ≤ r) (hn : r < n) :
    linearGram r (nested (r-1) H) (nested (r-1) H) ≤ energy k r G H := by
  have a : 2 ≤ k := by omega
  have t : 2 ≤ r := by omega
  have e := scaled_energy a t hn G H
  rw [upperTest,gram_blend] at e
  have c := mul_nonneg (sq_nonneg (upWeight k r)) (linear_size (by omega) hn (ind G)).1
  have d := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (up_nonneg a t)) (low_pos a t).le) (p.cross t hn)
  have f := (linear_size (by omega) hn (nested (r-1) H)).1
  have g : lowWeight (k+1) r ≤ lowWeight k r := sub_nonneg.mp
    (le_trans (by positivity) (Weights.delta a t))
  have b := low_pos (by omega : 2 ≤ k+1) t
  apply le_of_mul_le_mul_left _ (pow_pos b 2)
  linarith only [e,c,d,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ b.le g 2) f]
theorem Corner.second_bound (p : Corner k r G H) (hk : 3 ≤ k)
    (hr : 3 ≤ r) (pop : n = (k+1)*r-1) :
    ip r (secondField r H) (secondField r H) ≤ energy k r G H + xParam k ^ 2/4 := by
  have hn := (off_size (by omega : 2 ≤ k) (by omega : 2 ≤ r) pop).2.1
  have l : Probability r (nested (r-1) H) := fun X _ => avg_range fun Y _ => p.range Y
  rw [second_eq hn.le]
  exact (l.first_bound hk hr pop).2.2.trans (add_le_add_left (p.lift_energy hk hr hn) _)
theorem higher_rep (hk : 2 ≤ k) (hr : 2 ≤ r) (hn : r < n)
    (G : Family n) (H : Row n → ℝ) :
    Drest r (upperTest k r G H) = fun X => lowWeight (k+1) r * higherSlack k r G H X := by
  ext X
  have pb := low_pos (by omega : 2 ≤ k+1) hr
  have pr := rate_pos hr hn
  rw [Drest,D,Fintype.card_fin,ratio_one,label_lin hk hr,higherSlack,slack,avgSlack]
  change (_ - _)/rate n r - 0 - _ = _
  field_simp
  ring
theorem Corner.higher_bound (p : Corner k r G H) (hk : 3 ≤ k)
    (hr : 3 ≤ r) (pop : n = (k+1)*r-1) :
    lowWeight (k+1) r ^ 2 * ip r (higherSlack k r G H) (higherSlack k r G H) ≤ xParam k^2 / 4 := by
  have a : 2 ≤ k := by omega
  have t : 2 ≤ r := by omega
  have hn := off_size a t pop
  have b := ((p.blend_prob t k a).first_bound hk hr pop).2.2
  rw [add_comm,← sub_le_iff_le_add,← second_pair (by omega : 0 < r)
    (by simpa using hn.2.2 : 2*r ≤ Fintype.card (Fin n)),higher_rep a t hn.2.1,ip,
    scale,comm,scale,← mul_assoc,← sq] at b
  exact b
theorem Corner.small_higher (p : Corner k r G H) (hk : 24 ≤ k)
    (hr : 24 ≤ r) (pop : n = (k+1)*r-1) :
    ip r (higherSlack k r G H) (higherSlack k r G H) ≤ 203/100 * xParam k ^ 2 := by
  have a := (corner_weights hk hr).1
  have b := p.higher_bound (by omega) (by omega) pop
  have c := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 351/1000) a 2
  have d : 0 ≤ ip r (higherSlack k r G H) (higherSlack k r G H) := EMC.Spec.nonneg _ _
  linarith only [b,d,mul_le_mul_of_nonneg_right c d,sq_nonneg (xParam k)]
theorem Corner.small_second (p : Corner k r G H) (hk : 24 ≤ k) (hr : 24 ≤ r)
    (pop : n = (k+1)*r-1) (ls : LSStatement k r) (small : energy k r G H ≤ 1/16) :
    ip r (secondField r H) (secondField r H) ≤ (1011/1000)^2*energy k r G H := by
  have v := p.energy_pos hk hr pop ls
  have a := (p.small_rates hk hr pop ls small).1
  have b := p.second_bound (by omega) (by omega) pop
  have t : xParam k ≤ 1/24 := inv24 hk
  linarith only [b,v,mul_le_mul t a (x_pos (by omega)).le (by norm_num)]
theorem Corner.weighted_norm (p : Corner k r G H) (hk : 24 ≤ k) (hr : 24 ≤ r)
    (hn : r < n) :
    let T := upperTest k r G H
    let L := lin (label k r G H)
    let f := fun X => (upWeight k r - T X) * L X
    ip r f f ≤ (649/1000)^2 * energy k r G H := by
  obtain ⟨bl,bb,bu⟩ := corner_weights hk hr
  have a : 351/1000 ≤ lowWeight k r := bl.trans bb
  rw [energy,variance_eq (by omega) hn (label_zero _ _ _ _)]
  dsimp only [ip,dot,mean]
  rw [← avg_mul_left]
  refine avg_mono fun X hx => ?_
  have h := p.blend_prob (by omega) k (by omega) X hx
  have s : (upWeight k r - upperTest k r G H X)^2 ≤ (649/1000)^2 := by
    unfold upWeight
    exact sq_le_sq' (by linarith only [bu,h.2]) (by linarith only [a,h.1])
  rw [← sq,mul_pow]
  exact mul_le_mul_of_nonneg_right s (sq_nonneg _)
theorem mixed_young {v : ℝ} {f g : Row n → ℝ}
    (a : ip r f f ≤ (1011/1000)^2*v) (b : ip r g g ≤ (649/1000)^2*v) :
    -(1011/1000)*(649/1000)*v ≤ ip r f g := by
  have z := EMC.Spec.nonneg (space r (Fin n)) (fun X => 649*f X + 1011*g X)
  have e : ip r (fun X => 649*f X + 1011*g X) (fun X => 649*f X + 1011*g X) =
      649^2 * ip r f f + 2*649*1011 * ip r f g + 1011^2 * ip r g g := by
    simp only [ip,dot,← avg_mul_left,← avg_add]
    refine avg_congr fun X _ => ?_
    ring
  change 0 ≤ ip _ _ _ at z
  linarith only [e,a,b,z]
theorem Corner.mixed_loss (p : Corner k r G H) (hk : 24 ≤ k)
    (hr : 24 ≤ r) (pop : n = (k+1)*r-1) (ls : LSStatement k r)
    (small : energy k r G H ≤ 1/16) :
    -(117/1000) ≤ mixed k r G H H (label k r G H) := by
  have hn := (off_size (by omega : 2 ≤ k) (by omega : 2 ≤ r) pop).2.1
  have e := mixed_young (p.small_second hk hr pop ls small) (p.weighted_norm hk hr hn)
  rw [mixed,le_div_iff₀ (low_pos (by omega) (by omega))]
  linarith only [small,e,(corner_weights hk hr).1]
theorem Corner.boundary_min (p : Corner k r G H) (hk : 24 ≤ k) (hr : 24 ≤ r)
    (pop : n = (k+1)*r-1) (ls : LSStatement k r) (small : energy k r G H ≤ 1/16) :
    (1-(1/24)^2)*(607/1000)*energy k r G H-117/1000*xParam k ≤
      Slice.moment r H (label k r G H) (slack k r G H) (xParam k) := by
  have h := (p.small_rates hk hr pop ls small).2.2.2
  have v := p.energy_pos hk hr pop ls
  have w : 1-((1:ℝ)/24)^2 ≤ 1-1/(k:ℝ)*(1/(r:ℝ)) := by
    rw [sq]
    exact sub_le_sub_left (mul_le_mul (inv24 hk) (inv24 hr) (by positivity) (by positivity)) 1
  have a := mul_le_mul_of_nonneg_right (mul_le_mul w h (by norm_num)
    ((by norm_num : (0:ℝ) ≤ 1-(1/24)^2).trans w)) v.le
  have b := mul_le_mul_of_nonneg_left (p.mixed_loss hk hr pop ls small) (x_pos (by omega : 2 ≤ k)).le
  refine le_trans ?_ (p.first_lower (by omega) (by omega) pop ls)
  unfold xParam energy at *
  linarith only [a,b]
end Erdos1020.FixedLayer.Score
end
end

-- Erdos1020General.FixedLayerScoreCornerLabels
section
open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.FixedLayer.Score
open Slice
variable {n k r j i : ℕ} {G : Family n} {H f : Row n → ℝ} {e a b x M : ℝ} {c : Fin n → ℝ}
  {g : Row n → Row n → ℝ}
def diff (c : Fin n → ℝ) (X Y : Row n) := lin c X - lin c Y
def reduced (c : Fin n → ℝ) (x : ℝ) (X Y : Row n) := lin c X - x*diff c X Y
theorem JointAvg.mono {f g : Row n → Row n → ℝ} (h : ∀ X ∈ space r (Fin n), ∀ Y ∈ layer (r-1) X, f X Y ≤ g X Y) :
    JointAvg r f ≤ JointAvg r g :=
  avg_mono fun X hx => avg_mono fun Y hy => h X hx Y hy
theorem JointAvg.congr {f g : Row n → Row n → ℝ} (h : ∀ X ∈ space r (Fin n), ∀ Y ∈ layer (r-1) X, f X Y = g X Y) :
    JointAvg r f = JointAvg r g :=
  avg_congr fun X hx => avg_congr fun Y hy => h X hx Y hy
theorem JointAvg.add (r : ℕ) (f g : Row n → Row n → ℝ) :
    JointAvg r (fun X Y => f X Y + g X Y) = JointAvg r f + JointAvg r g := by
  simp only [JointAvg,avg_add]
theorem JointAvg.sub (r : ℕ) (f g : Row n → Row n → ℝ) :
    JointAvg r (fun X Y => f X Y - g X Y) = JointAvg r f - JointAvg r g := by
  simp only [JointAvg,avg_sub]
theorem JointAvg.scale (r : ℕ) (z : ℝ) (f : Row n → Row n → ℝ) :
    JointAvg r (fun X Y => z * f X Y) = z * JointAvg r f := by
  simp only [JointAvg,avg_mul_left]
theorem JointAvg.upper (r : ℕ) (f : Row n → ℝ) : JointAvg r (fun X _ => f X) = mean r f := by
  refine avg_congr fun X hx => avg_const (powersetCard_nonempty.mpr ?_) _
  rw [(mem_powersetCard.mp hx).2]
  exact Nat.sub_le _ _
theorem JointAvg.lower (hn : r ≤ n) (f : Row n → ℝ) :
    JointAvg r (fun _ Y => f Y) = mean (r-1) f := lower_identity hn f
theorem diff_erase (c : Fin n → ℝ) {X : Row n} {i : Fin n} (hi : i ∈ X) :
    diff c X (X.erase i) = c i := by
  rw [diff,lin,lin,sum_erase_eq_sub hi]
  ring
theorem JointAvg.deleted (hr : 1 ≤ r) (hn : r ≤ n) (f : ℝ → ℝ) (c : Fin n → ℝ) :
    JointAvg r (fun X Y => f (diff c X Y)) = (1/(n:ℝ)) * ∑ i, f (c i) := by
  have pos : (0:ℝ) < r := by positivity
  have e : JointAvg r (fun X Y => f (diff c X Y)) =
      (1/(r:ℝ)) * mean r (lin (fun i => f (c i))) := by
    unfold mean
    rw [← avg_mul_left]
    refine avg_congr fun X hx => ?_
    rw [delete_avg hr (mem_powersetCard.mp hx).2,lin,mul_comm (1/(r:ℝ)),← div_eq_mul_one_div]
    congr 1
    exact sum_congr rfl fun i hi => congrArg f (diff_erase c hi)
  rw [e,linear_mean hn,lin]
  field_simp
theorem inflation_pos (hr : 1 ≤ r) (hn : r < n) : 0 < inflation n r := by
  have a : (r:ℝ) < n := by exact_mod_cast hn
  have b : (1:ℝ) ≤ r := by exact_mod_cast hr
  exact div_pos (by linarith) (by linarith)
theorem inflate_kap (hr : 1 ≤ r) (hn : r < n) :
    inflation n r * kap n r = (r:ℝ)/n := by
  have a : (r:ℝ) < n := by exact_mod_cast hn
  have b : (1:ℝ) ≤ r := by exact_mod_cast hr
  have h : 0 < (n:ℝ)-1 := by linarith
  have h' : 0 < (n:ℝ)-r := by linarith
  unfold inflation kap
  field_simp
theorem deleted_square (hr : 1 ≤ r) (hn : r < n) (c : Fin n → ℝ) :
    JointAvg r (fun X Y => diff c X Y ^ 2) = 1/(r:ℝ) * inflation n r * variance r c := by
  rw [JointAvg.deleted hr hn.le (fun t => t^2),variance,← mul_assoc, mul_assoc (1/(r:ℝ)),
    inflate_kap hr hn]
  field_simp
theorem site_delete (hr : 1 ≤ r) (f : Row n → ℝ) (i : Fin n) :
    JointAvg r (fun X Y => f X * (atLabel i X-atLabel i Y)) = site r f i/r := by
  rw [site,ip,dot,div_eq_mul_inv,← avg_mul_right]
  refine avg_congr fun X hx => ?_
  rw [delete_avg hr (mem_powersetCard.mp hx).2,← div_eq_mul_inv]
  congr 1
  have a {j : Fin n} (hj : j ∈ X) :
      atLabel i X-atLabel i (X.erase j) = if j=i then 1 else 0 := by
    rw [atLabel_lin]
    exact diff_erase (fun z => if z=i then 1 else 0) hj
  rw [sum_congr rfl (fun j hj => congrArg (f X * ·) (a hj))]
  simp [atLabel]
theorem Corner.site_insert (p : Corner k r G H) (hr : 1 ≤ r) (hn : r ≤ n) (i : Fin n) :
    (mean (r-1) H-site (r-1) H i)/extensions n r ≤ site r (ind G) i / r := by
  have eq : JointAvg r (fun X Y => H Y * (atLabel i X-atLabel i Y)) =
      site r (nested (r-1) H) i - site (r-1) H i := by
    rw [show site (r-1) H i = JointAvg r (fun _ Y => H Y * atLabel i Y)
      from (JointAvg.lower hn _).symm]
    simp only [JointAvg,site,ip,dot,nested,mul_sub,avg_sub,avg_mul_right]
  rw [site_lift hr hn,add_sub_cancel_left] at eq
  rw [← eq,← site_delete hr]
  refine JointAvg.mono fun X hx Y hy => ?_
  obtain ⟨sub,sy⟩ := mem_powersetCard.mp hy
  have lower : H Y ≤ ind G X := by
    by_cases g : X ∈ G
    · simpa [ind,g] using (p.range Y).2
    have le : H Y ≤ 0 := le_of_not_gt fun h => g
      (completes_superset (G := G) (H := Positives H)
        (fun _ e _ v => p.insert (mem_filter.mp e).2 v) (mem_filter.mpr ⟨mem_univ _,h⟩) sub
        (by rw [sy,(mem_powersetCard.mp hx).2]; omega))
    simpa [ind,g] using le
  refine mul_le_mul_of_nonneg_right lower (sub_nonneg.mpr ?_)
  by_cases a : i ∈ Y
  · simp [atLabel,a,sub a]
  simp [atLabel,a]
  split <;> norm_num
theorem weight_room (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1) :
    (r:ℝ) ≤ lowWeight k r * n := by
  have q : (k:ℝ)*r ≤ n := by
    exact_mod_cast (show k*r ≤ n by rw [Nat.succ_mul] at pop; omega)
  have e : (1:ℝ)/k ≤ lowWeight k r := point_share hk hr
  have t := mul_le_mul e q (by positivity) (low_pos hk hr).le
  rwa [show (1:ℝ)/k*((k:ℝ)*r) = r by field_simp] at t
theorem site_test (k r : ℕ) (G : Family n) (H : Row n → ℝ) (i : Fin n) :
    site r (upperTest k r G H) i = upWeight k r * site r (ind G) i +
      lowWeight k r * site r (nested (r-1) H) i := by
  unfold site ip upperTest blend
  rw [EMC.Spec.add,scale,scale]
theorem Corner.site_lower (p : Corner k r G H) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (pop : n = (k+1)*r-1) (i : Fin n) :
    (upWeight k r*r+lowWeight k r)*mean (r-1) H ≤
      extensions n r * site r (upperTest k r G H) i := by
  have hn := (off_size hk hr pop).2.1
  have w := weight_room hk hr pop
  have pos := extensions_pos hn.le
  have t := p.site_insert (by omega) hn.le i
  rw [div_le_div_iff₀ pos (by positivity)] at t
  have l := mul_le_mul_of_nonneg_left t (up_nonneg hk hr)
  have h : Probability (r-1) H := fun Y _ => p.range Y
  have z := (site_range h ((Nat.sub_le r 1).trans hn.le) i).1
  rw [site_test,site_lift (by omega) hn.le]
  have e := mul_nonneg (sub_nonneg.mpr w) z
  have c := mul_div_cancel₀ (mean (r-1) H - site (r-1) H i) pos.ne'
  simp only [extensions,upWeight] at l c ⊢
  linarith only [l,e,congrArg (lowWeight k r * ·) c]
theorem Corner.site_min (p : Corner k r G H) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (pop : n = (k+1)*r-1) (i : Fin n) :
    ((r:ℝ)/n)*(upWeight k r*mean (r-1) H) ≤ site r (upperTest k r G H) i := by
  have hn := (off_size hk hr pop).2.1
  have e := p.site_lower hk hr pop i
  have f : Probability (r-1) H := fun Y _ => p.range Y
  have h := f.mean_range.1
  have t : extensions n r ≤ (n:ℝ) := by
    rw [extensions]
    linarith only [show (2:ℝ) ≤ r by exact_mod_cast hr]
  have b := mul_le_mul_of_nonneg_right t
    (mul_nonneg (by positivity : 0 ≤ (r:ℝ)/n) (mul_nonneg (up_nonneg hk hr) h))
  have nz : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [← mul_assoc (n:ℝ),mul_div_cancel₀ _ nz.ne'] at b
  apply le_of_mul_le_mul_left _ (extensions_pos hn.le)
  linarith only [e,b,mul_nonneg (low_pos hk hr).le h]
theorem label_formula (hr : 1 ≤ r) (hn : r < n)
    (k : ℕ) (G : Family n) (H : Row n → ℝ) (i : Fin n) :
    let T := upperTest k r G H
    label k r G H i = inflation n r * (siteMean r T i - mean r T) / lowWeight (k+1) r := by
  have nz : 0 < n := by omega
  have pos : 0 < (r:ℝ)/n := by positivity
  dsimp only [siteMean]
  rw [site_eq hr hn,← inflate_kap hr hn,label,Slice.price,← show
    upperTest k r G H = blend r G H (upWeight k r) (lowWeight k r) from rfl]
  congr 1
  have u := inflation_pos hr hn
  have v := kap_pos_nat hr hn
  field_simp
  ring
theorem Corner.mean_interval (p : Corner k r G H) (hk : 3 ≤ k)
    (hr : 3 ≤ r) (hn : r ≤ n) :
    upWeight k r ≤ mean r (upperTest k r G H) ∧
    mean r (upperTest k r G H) ≤ upWeight (k+1) r := by
  have a := (p.gap_prob (by omega)).mean_range
  rw [gap_mean hn] at a
  have b : 0 ≤ lowWeight k r - lowWeight (k+1) r :=
    le_trans (by positivity) (Weights.delta (by omega) (by omega))
  rw [p.test_average hn]
  exact ⟨le_add_of_nonneg_right (mul_nonneg b (sub_nonneg.mpr a.2)),
    by unfold upWeight; linarith only [mul_nonneg b a.1]⟩
theorem Corner.small_labels (p : Corner k r G H) (hk : 24 ≤ k)
    (hr : 24 ≤ r) (pop : n = (k+1)*r-1) (ls : LSStatement k r)
    (small : energy k r G H ≤ 1/16) (i : Fin n) : |label k r G H i| ≤ 209/200 := by
  have s : 2 ≤ k := by omega
  have t : 2 ≤ r := by omega
  have hn := (off_size s t pop).2.1
  have nz : 0 < n := by omega
  obtain ⟨bl,_,bu⟩ := corner_weights hk hr
  have h := (p.small_rates hk hr pop ls small).2.2.2
  have siteMin : upWeight k r * mean (r-1) H ≤ siteMean r (upperTest k r G H) i := by
    rw [siteMean,le_div_iff₀ (by positivity),mul_comm]
    exact p.site_min s t pop i
  have lower : (623/1000)*(607/1000) ≤ siteMean r (upperTest k r G H) i :=
    le_trans (mul_le_mul (by unfold upWeight; linarith only [bu] : 623/1000 ≤ upWeight k r)
      h (by norm_num) (up_nonneg s t)) siteMin
  have cap := (siteMean_range (p.blend_prob t k s) (by omega : 1 ≤ r) hn.le i).2
  obtain ⟨mu,ma⟩ := p.mean_interval (by omega) (by omega) hn.le
  unfold upWeight at mu ma
  have b := low_pos (by omega : 2 ≤ k+1) t
  have f := inflation_pos (by omega) hn
  have g := corner_inflation hk hr pop
  have d := Weights.delta_cap (by omega : 4 ≤ k) t
  have u := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (inv24 hk) 2) b.le
  rw [label_formula (by omega) hn,abs_le,le_div_iff₀ b,div_le_iff₀ b]
  constructor
  · have e : mean r (upperTest k r G H) - siteMean r (upperTest k r G H) i ≤ 3/10 :=
      by linarith only [ma,bl,lower]
    linarith only [bl,mul_le_mul e g f.le (by norm_num)]
  have l : siteMean r (upperTest k r G H) i - mean r (upperTest k r G H) ≤
      (1+(1/24)^2)*lowWeight (k+1) r := by linarith only [cap,mu,d,u]
  linarith only [mul_le_mul l g f.le (by positivity),b]
theorem Corner.deleted_bound (p : Corner k r G H) (hk : 24 ≤ k)
    (hr : 24 ≤ r) (pop : n = (k+1)*r-1) (ls : LSStatement k r)
    (small : energy k r G H ≤ 1/16) :
    JointAvg r (fun X Y => diff (label k r G H) X Y ^ 2) ≤ 3/1000 := by
  have hn := (off_size (by omega : 2 ≤ k) (by omega : 2 ≤ r) pop).2.1
  have f := inflation_pos (by omega) hn
  have v := p.energy_pos hk hr pop ls
  rw [deleted_square (by omega) hn]
  refine le_trans (mul_le_mul (mul_le_mul (inv24 hr) (corner_inflation hk hr pop)
    f.le (by norm_num)) small v.le (by norm_num)) ?_
  norm_num
theorem inclusion_step (hn : j < n) (hi : i ≤ j) :
    inclusionProb n j (i+1) = inclusionProb n j i * (((j:ℝ)-i)/(n-i)) := by
  rw [inclusionProb,inclusionProb,Nat.descFactorial_succ,Nat.descFactorial_succ,
    Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hi,Nat.cast_sub (hi.trans hn.le),div_mul_div_comm]
  ring
theorem inclusion_bound (hn : j < n) (hi : i ≤ j) :
    inclusionProb n j (i+1) ≤ inclusionProb n j i * ((j:ℝ)/n) := by
  rw [inclusion_step hn hi]
  have nj : (j:ℝ) < n := by exact_mod_cast hn
  have a : (i:ℝ) ≤ j := by exact_mod_cast hi
  refine mul_le_mul_of_nonneg_left ?_ (by unfold inclusionProb; positivity)
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith only [mul_le_mul_of_nonneg_left nj.le (Nat.cast_nonneg (α := ℝ) i)]
theorem fourth_coeff (hj : 3 ≤ j) (hn : 2*j ≤ n) :
    let p := inclusionProb n j
    p 2-2*p 3+p 4 ≤ ((j:ℝ)/n)^2 ∧ p 1-7*p 2+12*p 3-6*p 4 ≤ (j:ℝ)/n := by
  have h : j < n := by omega
  have nz : 0 < n := by omega
  have cap : (j:ℝ)/n ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [show 2*(j:ℝ) ≤ n by exact_mod_cast hn]
  have t (i : ℕ) : 0 ≤ inclusionProb n j i := by unfold inclusionProb; positivity
  have a := inclusion_bound h (by omega : 1 ≤ j)
  have b := (inclusion_bound h (by omega : 2 ≤ j)).trans (mul_le_mul_of_nonneg_left cap (t 2))
  have d := (inclusion_bound h hj).trans (mul_le_mul_of_nonneg_left cap (t 3))
  dsimp only
  rw [inclusionProb_one] at a ⊢
  constructor
  · linarith only [a,d,t 3]
  linarith only [b,t 4,t 2]
theorem capped_fourth (hj : 3 ≤ j) (hn : 2*j ≤ n)
    (zero : ∑ i, c i = 0) (cap : ∀ i, |c i| ≤ M) :
    let z := (j:ℝ)/n * ∑ i, c i^2
    mean j (fun X => lin c X ^ 4) ≤ 3*z^2+M^2*z := by
  have room : j ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  have t : ∑ i, c i ^ 4 ≤ M^2 * ∑ i, c i ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have a := pow_le_pow_left₀ (abs_nonneg _) (cap i) 2
    rw [sq_abs] at a
    linarith only [mul_le_mul_of_nonneg_right a (sq_nonneg (c i))]
  have e := fourth_coeff hj hn
  have p := mul_le_mul_of_nonneg_right e.1 (sq_nonneg (∑ i, c i ^ 2))
  have u := mul_le_mul_of_nonneg_right e.2 (by positivity : 0 ≤ ∑ i, c i ^ 4)
  have v := mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ (j:ℝ)/n)
  dsimp only [mean,space]
  rw [lin_fourth room zero,Fintype.card_fin]
  linarith only [p,u,v]
theorem fourth_rounded (hr : 4 ≤ r) (hn : 2*r ≤ n) (hj : 3 ≤ j) (le : j ≤ r)
    (zero : ∑ i, c i = 0) (cap : ∀ i, |c i| ≤ 209/200)
    (f : inflation n r ≤ 521/500) (v : variance r c ≤ 1/16) :
    mean j (fun X => lin c X ^ 4) ≤ 1343/1000 * variance r c := by
  have lt : r < n := by omega
  have pos : 0 ≤ variance r c :=
    mul_nonneg (kap_pos_nat (by omega) lt).le (by positivity)
  have h : (j:ℝ)/n * (∑ i, c i^2) ≤ 521/500 * variance r c := calc
    _ ≤ (r:ℝ)/n * (∑ i, c i ^ 2) := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by exact_mod_cast le) (by positivity)) (by positivity)
    _ = inflation n r * variance r c := by rw [variance,← mul_assoc,inflate_kap (by omega) lt]
    _ ≤ _ := mul_le_mul_of_nonneg_right f pos
  have sq := pow_le_pow_left₀ (by positivity) h 2
  refine (capped_fourth hj (by omega) zero cap).trans ?_
  linarith only [sq,h,mul_le_mul_of_nonneg_left v pos,pos]
end Erdos1020.FixedLayer.Score
end
end

-- Erdos1020General.FixedLayerScoreCorner
section
open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.FixedLayer.Score
open Slice
variable {n k r j i : ℕ} {G : Family n} {H f : Row n → ℝ} {e a b x M : ℝ} {c : Fin n → ℝ}
theorem convex_sq (lo : 0 ≤ x) (hi : x ≤ 1) (a b : ℝ) :
    (a-x*(a-b))^2 ≤ (1-x)*a^2+x*b^2 := by
  linarith only [mul_nonneg (mul_nonneg lo (sub_nonneg.mpr hi)) (sq_nonneg (a-b))]
theorem convex_four (lo : 0 ≤ x) (hi : x ≤ 1) (a b : ℝ) :
    (a-x*(a-b))^4 ≤ (1-x)*a^4+x*b^4 := by
  have t := pow_le_pow_left₀ (sq_nonneg _) (convex_sq lo hi a b) 2
  linarith only [t,convex_sq lo hi (a^2) (b^2)]
theorem Corner.reduced_bound (p : Corner k r G H) (hk : 24 ≤ k)
    (hr : 24 ≤ r) (pop : n = (k+1)*r-1) (ls : LSStatement k r)
    (small : energy k r G H ≤ 1/16) :
    JointAvg r (fun X Y => reduced (label k r G H) (xParam k) X Y ^ 4) ≤
      1343/1000 * energy k r G H := by
  have s : 2 ≤ k := by omega
  have hn := (off_size s (by omega) pop).2.2
  have x := (x_pos s).le
  have xl : xParam k ≤ 1 := by linarith only [x_half s]
  let c := label k r G H
  have f (j : ℕ) (hj : 3 ≤ j) (le : j ≤ r) :
      mean j (fun X => lin c X ^ 4) ≤ 1343/1000 * energy k r G H :=
    fourth_rounded (by omega) hn hj le (label_zero _ _ _ _)
      (p.small_labels hk hr pop ls small) (corner_inflation hk hr pop) small
  have test : JointAvg r (fun X Y => reduced c (xParam k) X Y ^ 4) ≤
      JointAvg r (fun X Y => (1-xParam k)*lin c X ^ 4+xParam k*lin c Y ^ 4) :=
    JointAvg.mono fun X _ Y _ => convex_four x xl (lin c X) (lin c Y)
  rw [JointAvg.add,JointAvg.scale,JointAvg.scale,JointAvg.upper,
    JointAvg.lower (show r ≤ n by omega)] at test
  refine test.trans ?_
  linarith only [mul_le_mul_of_nonneg_left (f r (by omega) le_rfl) (sub_nonneg.mpr xl),
    mul_le_mul_of_nonneg_left (f (r-1) (by omega) (by omega)) x]
theorem excess_tail (a : ℝ) (h : 1 ≤ a) : a*(a-1) ≤ 4/27*a^4 ∧ (a-1)^2 ≤ a^4/16 := by
  have u : 0 ≤ a := by linarith
  constructor
  · linarith only [mul_nonneg (mul_nonneg u (show 0 ≤ a+3 by linarith)) (sq_nonneg (2*a-3))]
  have z : a-1 ≤ a^2/4 := by linarith only [sq_nonneg (a-2)]
  linarith only [pow_le_pow_left₀ (sub_nonneg.mpr h) z 2]
theorem tail_pay {H U R u W q : ℝ} (xp : 0 ≤ x) (h : 0 ≤ H) (h' : H ≤ 1)
    (hu : 0 ≤ H*U) (mean : u ≤ 0) (e : U = R+u+W+x*q) :
    x*(H*R*U-H*U) ≤ (4/27*x+83/128*x^2)*R^4 + 1/40*W^2 + (2/3*x^2)*q^2 := by
  have pay : 0 ≤ (4/27*x+83/128*x^2)*R^4 + 1/40*W^2 + (2/3*x^2)*q^2 := by positivity
  rcases le_total R 1 with a | b
  · refine le_trans ?_ pay
    linarith only [mul_nonneg (mul_nonneg xp hu) (sub_nonneg.mpr a)]
  by_cases z : 0 < H
  · have pu := nonneg_of_mul_nonneg_right hu z
    have le : x*(H*R*U-H*U) ≤ x*(U*(R-1)) := by
      linarith only [mul_nonneg (mul_nonneg xp (mul_nonneg pu (sub_nonneg.mpr b)))
        (sub_nonneg.mpr h')]
    refine le.trans ?_
    obtain ⟨l,t⟩ := excess_tail R b
    rw [e]
    linarith only [mul_le_mul_of_nonneg_left l xp,
      mul_le_mul_of_nonneg_left t (sq_nonneg x),sq_nonneg (W-20*x*(R-1)),
      mul_nonneg (sq_nonneg x) (sq_nonneg (4*q-3*(R-1))),
      mul_nonpos_of_nonpos_of_nonneg mean (mul_nonneg xp (sub_nonneg.mpr b))]
  have t := le_antisymm (le_of_not_gt z) h
  simpa [t] using pay
theorem Corner.active (p : Corner k r G H) (hr : 1 ≤ r)
    {X Y : Row n} (hx : X ∈ space r (Fin n)) (hy : Y ∈ layer (r-1) X)
    (pos : 0 < H Y) : X ∈ G := by
  obtain ⟨sub,sy⟩ := mem_powersetCard.mp hy
  exact completes_superset (G := G) (H := Positives H)
    (fun _ e _ v => p.insert (mem_filter.mp e).2 v) (mem_filter.mpr ⟨mem_univ _,pos⟩) sub
    (by rw [sy,(mem_powersetCard.mp hx).2]; omega)
theorem Corner.tail_integral (p : Corner k r G H) (hk : 24 ≤ k)
    (hr : 24 ≤ r) (pop : n = (k+1)*r-1) (ls : LSStatement k r)
    (small : energy k r G H ≤ 1/16) :
    Slice.moment r H (label k r G H) (slack k r G H) (xParam k) ≤
      supportMass k r G H + 4/27*(1343/1000)*energy k r G H + 108/1000*xParam k := by
  let c := label k r G H
  let x := xParam k
  let U := slack k r G H
  let u := avgSlack k r G H
  let W := higherSlack k r G H
  have xp : 0 < x := x_pos (by omega)
  have eq : JointAvg r (fun X Y => H Y * U X) = supportMass k r G H := by
    simp only [JointAvg,supportMass,ip,dot,nested,avg_mul_right,U]
  have z : JointAvg r (fun X Y => x * (H Y*reduced c x X Y*U X - H Y*U X)) ≤
      JointAvg r (fun X Y => (4/27*x+83/128*x^2)*reduced c x X Y^4 +
        1/40*W X^2+(2/3*x^2)*diff c X Y^2) := by
    refine JointAvg.mono fun X hx Y hy => tail_pay xp.le (p.range Y).1 (p.range Y).2 ?_
      (p.mean_sign (by omega) (by omega) pop) ?_
    · rcases (p.range Y).1.eq_or_lt with a | b
      · simp [← a]
      exact mul_nonneg b.le (p.localizes (by omega) (by omega) pop ls X
        (p.active (by omega) hx hy b)).1
    unfold reduced W higherSlack U c
    ring
  rw [JointAvg.scale,JointAvg.sub,eq,JointAvg.add,JointAvg.add,JointAvg.scale,
    JointAvg.scale,JointAvg.scale,JointAvg.upper] at z
  rw [show mean r (fun X => W X^2) = ip r W W by simp only [mean,sq,ip,dot]] at z
  change x * (Slice.moment r H c U x - supportMass k r G H) ≤ _ at z
  have a := mul_le_mul_of_nonneg_left (p.reduced_bound hk hr pop ls small)
    (show 0 ≤ 4/27*x+83/128*x^2 by positivity)
  have b := p.small_higher hk hr pop
  have d := mul_le_mul_of_nonneg_left (p.deleted_bound hk hr pop ls small) (sq_nonneg x)
  apply le_of_mul_le_mul_left _ xp
  unfold c U W x at *
  linarith only [z,a,b,d,mul_le_mul_of_nonneg_left small (sq_nonneg (xParam k)),
    sq_nonneg (xParam k)]
theorem Corner.corner (p : Corner k r G H) (hk : 24 ≤ k)
    (hr : 24 ≤ r) (pop : n = (k+1)*r-1) (ls : LSStatement k r) :
    1/16 < energy k r G H := by
  by_contra! h
  linarith only [p.boundary_min hk hr pop ls h,p.mass_bound hk hr pop ls h,
    p.tail_integral hk hr pop ls h,p.energy_pos hk hr pop ls,
    x_pos (by omega : 2 ≤ k)]
end Erdos1020.FixedLayer.Score
end
end

-- Erdos1020General.FixedLayerScoreRange
section
open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.FixedLayer.Score
open Slice
variable {n m r k : ℕ} {G : Family n} {H f : Row n → ℝ} {h e s t C : ℝ}
theorem weight_form (hk : 2 ≤ k) (hr : 2 ≤ r) :
    lowWeight k r*(1-1/(r:ℝ)*lowerFail k r) = (1-1/(r:ℝ))*lowerFail k r := by
  have a := failure_ratio hk hr
  have pos := add_pos (target_pos hk hr) (failure_pos hk hr)
  rw [lowWeight,div_mul_eq_mul_div,div_eq_iff pos.ne']
  unfold eMin at a
  unfold lowerFail
  linear_combination (-target k r)*a
theorem drop_nonneg (hm : 2 ≤ m) (hr : 2 ≤ r) : lowWeight (m+1) r ≤ lowWeight m r :=
  sub_nonneg.mp ((by positivity : 0 ≤ 1/(6*(m:ℝ)*(m+1))).trans (Weights.delta hm hr))
theorem spread_pos (hm : 2 ≤ m) (hr : 3 ≤ r) : 0 < spread m r := add_pos_of_pos_of_nonneg (up_pos hm (by omega))
    (mul_nonneg (low_pos hm (by omega)).le (small_parts hm hr).2.2.2.2.2.le)
theorem far_pos (hm : 2 ≤ m) (hr : 3 ≤ r) : 0 < farScale m r :=
  div_pos (mul_pos (lower_pos (by omega) (by omega)) (spread_pos hm hr)) (by positivity)
theorem boost_one (hm : 2 ≤ m) (hr : 3 ≤ r) : 1 ≤ boost m r := by
  have a := sub_nonneg.mpr (drop_nonneg hm (by omega : 2 ≤ r))
  have b := mul_pos (lower_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)) (spread_pos hm hr)
  unfold boost
  have : 0 ≤ 13/100*(lowWeight m r-lowWeight (m+1) r)/(lowerFail (m+1) r*spread m r) := by
    positivity
  linarith only [this]
theorem near_pos (hm : 2 ≤ m) (hr : 3 ≤ r) : 0 < nearScale m r :=
  mul_pos (lt_of_lt_of_le one_pos (boost_one hm hr)) (far_pos hm hr)
theorem near_form (hm : 2 ≤ m) (hr : 3 ≤ r) :
    (1+1/(m:ℝ))*(m*nearScale m r) = lowerFail (m+1) r*spread m r+
      13/100*(lowWeight m r-lowWeight (m+1) r) := by
  have a := lower_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have b := spread_pos hm hr
  have mp : (0:ℝ) < m := by positivity
  unfold nearScale farScale boost
  field_simp
theorem peak_one (hm : 2 ≤ m) (hr : 3 ≤ r) (lo : eMin (m+1) r ≤ e)
    (hi : e-eMin (m+1) r ≤ 13/100) : peak m r e (nearScale m r) ≤ 1 := by
  have hr' : 2 ≤ r := by omega
  obtain ⟨x0,x1,y0,y1,xy,d0⟩ := small_parts hm hr
  have h0 := near_pos hm hr
  have mp : (0:ℝ) < m := by positivity
  have g0 : 0 < ground m r := by unfold ground; linarith only [x0,xy]
  have drop := drop_nonneg hm hr'
  have w := weight_form (k := m+1) (by omega) hr'
  have b0 := low_pos (by omega : 2 ≤ m+1) hr'
  have a0 := up_nonneg (by omega : 2 ≤ m+1) hr'
  have B0 := low_pos hm hr'
  have A0 := up_nonneg hm hr'
  have form := near_form hm hr
  have mh : 0 < m*nearScale m r := mul_pos mp h0
  have key : meanCost m r e ≤ (1-1/(r:ℝ))*((1+1/(m:ℝ))*(m*nearScale m r)) := by
    rw [form]
    have δ1 : lowWeight m r-lowWeight (m+1) r ≤ lowWeight m r*upWeight (m+1) r := by
      have := mul_nonneg A0 b0.le
      unfold upWeight at this ⊢
      linarith only [this]
    have slope : lowWeight m r*wide m r*((1-1/(r:ℝ))*upWeight (m+1) r)-
        upWeight m r*lowWeight (m+1) r ≤
        (lowWeight m r-lowWeight (m+1) r)*(1-1/(r:ℝ)) := by
      have g1 : 1 ≤ ground m r := by unfold ground; nlinarith only [x0,y1]
      have := mul_le_mul_of_nonneg_left g1
        (mul_nonneg y0.le (mul_nonneg B0.le a0))
      have q := mul_le_mul_of_nonneg_left δ1 y0.le
      unfold ground upWeight wide at *
      linarith only [this,q]
    have e0 : 0 ≤ e-eMin (m+1) r := sub_nonneg.mpr lo
    have R0 : 0 ≤ (lowWeight m r-lowWeight (m+1) r)*(1-1/(r:ℝ)) :=
      mul_nonneg (sub_nonneg.mpr drop) (by linarith only [y1])
    have p := (mul_le_mul_of_nonneg_right slope e0).trans
      (mul_le_mul_of_nonneg_left hi R0)
    unfold meanCost spread
    unfold eMin at p e0
    change _*(e-1/(r:ℝ)*lowerFail (m+1) r) ≤ _ at p
    generalize lowerFail (m+1) r = E at *
    unfold upWeight at p ⊢
    linear_combination p+(1-lowWeight m r+lowWeight m r*wide m r*(1-1/(r:ℝ)))*w
  unfold peak
  rw [div_add_div _ _ g0.ne' (mul_pos g0 mh).ne',div_le_one (by positivity)]
  have id : ground m r*(ground m r-1/(r:ℝ)) = ground m r*((1-1/(r:ℝ))*(1+1/(m:ℝ))) := by
    unfold ground; ring
  have q := mul_le_mul_of_nonneg_left key g0.le
  have := congrArg (· * (m*nearScale m r)) id
  linarith only [q,this]
theorem pit_affine (m r : ℕ) (h : ℝ) : ∃ p q, ∀ e, pit m r e h = p+q*e := by
  refine ⟨pit m r 0 h,pit m r 1 h-pit m r 0 h,fun e => ?_⟩
  unfold pit peak meanCost worstCost
  ring
theorem peak_affine (m r : ℕ) (h : ℝ) : ∃ p q, ∀ e, peak m r e h = p+q*e := by
  refine ⟨peak m r 0 h,peak m r 1 h-peak m r 0 h,fun e => ?_⟩
  unfold peak meanCost
  ring
theorem affine_low {p q : ℝ} (lo : s ≤ e) (hi : e ≤ t) (a : C ≤ p+q*s) (b : C ≤ p+q*t) :
    C ≤ p+q*e := by
  rcases le_total 0 q with z | z
  · linarith only [a,mul_le_mul_of_nonneg_left lo z]
  linarith only [b,mul_le_mul_of_nonpos_left hi z]
theorem pit_low (lo : s ≤ e) (hi : e ≤ t) (a : C ≤ pit m r s h) (b : C ≤ pit m r t h) :
    C ≤ pit m r e h := by
  obtain ⟨p,q,f⟩ := pit_affine m r h
  rw [f] at *
  exact affine_low lo hi a b
theorem peak_high (lo : s ≤ e) (hi : e ≤ t) (a : peak m r s h ≤ C) (b : peak m r t h ≤ C) :
    peak m r e h ≤ C := by
  obtain ⟨p,q,f⟩ := peak_affine m r h
  rw [f] at *
  have := affine_low (C := -C) (p := -p) (q := -q) lo hi (by linarith only [a])
    (by linarith only [b])
  linarith only [this]
theorem mix_gram (hn : r < n) :
    linearGram r (mix m r G H) (mix m r G H) =
      linearGram r (upperTest m r G H) (upperTest m r G H) := by
  have e : linPart r (mix m r G H) = fun X => -linPart r (upperTest m r G H) X := by
    ext X
    have z : ∀ i, coeff r (mix m r G H) i = -coeff r (upperTest m r G H) i := by
      intro i
      have ne : (space r (Fin n)).Nonempty := powersetCard_nonempty.mpr (by simpa using hn.le)
      have q := avg_coord (show r ≤ Fintype.card (Fin n) by simpa using hn.le) i
      unfold coeff mix
      simp only [sub_mul,one_mul,avg_sub]
      erw [q,avg_const ne]
      ring
    unfold linPart lin
    simp only [z,sum_neg_distrib]
  unfold linearGram
  rw [e]
  unfold ip dot
  refine avg_congr fun X _ => ?_
  ring
theorem second_corner (o : Balanced (m+1) r G H) (hm : 24 ≤ m) (hr : 24 ≤ r)
    (pop : n = (m+1)*r-1) (ls : LSStatement m r) (mid : excess r G H ≤ 59/100) (h0 : 0 < h)
    (check : 3/100*(m*h)^2 ≤ lowWeight (m+1) r^2*(1/16)*space₁ m r) :
    1/(r:ℝ)/ground m r+3/100 ≤ moment m r G H h 2 := by
  have lt := (off_size (by omega : 2 ≤ m) (by omega : 2 ≤ r) pop).2.1
  have c := Corner.corner ⟨o,mid⟩ hm hr pop ls
  have v := (line_var (by omega) (by omega) pop).2.1
  have mp : (0:ℝ) < m := by positivity
  rw [moment_eq (by omega) (by omega) pop h0,mix_gram lt,
    scaled_energy (by omega) (by omega) lt]
  refine add_le_add_right ?_ _
  rw [le_div_iff₀ (by positivity)]
  exact check.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c.le (sq_nonneg _)) v.le)
end Erdos1020.FixedLayer.Score
end
end

-- Erdos1020General.FixedLayerScoreReal
section
open Finset
noncomputable section
namespace Erdos1020.FixedLayer.Score.Box
open Slice
variable {m r : ℕ} {ρ : ℕ → ℝ} {v : ℝ} {t s u : T}
theorem real_add (a b : T) : (a+b).real ρ = a.real ρ+b.real ρ := rfl
theorem real_sub (a b : T) : (a-b).real ρ = a.real ρ-b.real ρ := rfl
theorem real_mul (a b : T) : (a*b).real ρ = a.real ρ*b.real ρ := rfl
theorem real_div (a b : T) : (a/b).real ρ = a.real ρ/b.real ρ := rfl
theorem real_max (a b : T) : (T.max a b).real ρ = max (a.real ρ) (b.real ρ) := rfl
theorem real_min (a b : T) : (T.min a b).real ρ = min (a.real ρ) (b.real ρ) := rfl
theorem real_sqrt (a : T) : (T.sqrt a).real ρ = √(a.real ρ) := rfl
theorem real_var (i : ℕ) : (T.var i).real ρ = ρ i := rfl
theorem real_num (n : ℤ) (d : ℕ) : (T.num n d).real ρ = (n:ℝ)/d := rfl
theorem real_zero : (0 : T).real ρ = 0 := by change ((Int.ofNat 0:ℤ):ℝ)/((1:ℕ):ℝ) = 0; simp
theorem real_one : (1 : T).real ρ = 1 := by change ((Int.ofNat 1:ℤ):ℝ)/((1:ℕ):ℝ) = 1; simp
theorem real_two : (2 : T).real ρ = 2 := by
  change ((Int.ofNat 2:ℤ):ℝ)/((1:ℕ):ℝ) = 2; norm_num
theorem real_three : (3 : T).real ρ = 3 := by
  change ((Int.ofNat 3:ℤ):ℝ)/((1:ℕ):ℝ) = 3; norm_num
theorem real_four : (4 : T).real ρ = 4 := by
  change ((Int.ofNat 4:ℤ):ℝ)/((1:ℕ):ℝ) = 4; norm_num
theorem real_six : (6 : T).real ρ = 6 := by
  change ((Int.ofNat 6:ℤ):ℝ)/((1:ℕ):ℝ) = 6; norm_num
theorem ok_one (h : v = t.real ρ) : Step.Ok ρ {eqs := [t]} v :=
  ⟨by simpa using h,by simp,by simp⟩
theorem ok_low (h : v = t.real ρ) (a : s.real ρ ≤ v) :
    Step.Ok ρ {eqs := [t], lows := [s]} v := ⟨by simpa using h,by simpa using a,by simp⟩
theorem ok_mid (h : v = t.real ρ) (a : s.real ρ ≤ v) (b : v ≤ u.real ρ) :
    Step.Ok ρ {eqs := [t], lows := [s], highs := [u]} v :=
  ⟨by simpa using h,by simpa using a,by simpa using b⟩
theorem valid_append : ∀ (a b : List Step) (n : ℕ), Valid ρ n a → Valid ρ (n+a.length) b →
    Valid ρ n (a++b)
  | [], _, _, _, h => h
  | _ :: a, b, n, ⟨u,v⟩, h => ⟨u,valid_append a b (n+1) v
      (by rwa [List.length_cons,← Nat.add_assoc,Nat.add_right_comm] at h)⟩
def need (m r : ℕ) := gapOf m r*(m*nearScale m r)/(lowWeight (m+1) r*
  min (upWeight m r/upWeight (m+1) r) (lowWeight m r*wide m r/lowWeight (m+1) r))
def tiltE (m r : ℕ) := (lowWeight m r-lowWeight (m+1) r-lowWeight m r*upWeight (m+1) r*
  (1/(r:ℝ))*ground m r)/((1-1/(r:ℝ))*lowerFail (m+1) r*spread m r)
def basic (m r : ℕ) (rest : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1/(m:ℝ)
  | 1 => 1/(r:ℝ)
  | 2 => lowerFail (m+1) r
  | 3 => lowerFail m r
  | 4 => lowerFail (m+1) (r-1)
  | 5 => lowerFail m (r-1)
  | 6 => gapOf m r
  | 7 => 1-1/(r:ℝ)
  | 8 => wide m r
  | 9 => ground m r
  | 10 => lowWeight (m+1) r
  | 11 => lowWeight m r
  | 12 => upWeight (m+1) r
  | 13 => upWeight m r
  | 14 => lowWeight m r-lowWeight (m+1) r
  | 15 => (lowWeight m r-lowWeight (m+1) r)*m
  | 16 => spread m r
  | 17 => m*farScale m r
  | 18 => boost m r
  | 19 => second m r
  | 20 => third m r
  | 21 => pay m r
  | 22 => space₁ m r
  | 23 => 1/(r:ℝ)/ground m r
  | 24 => lowWeight m r^2*(1-(1-1/(r:ℝ))*wide m r)*upWeight (m+1) r
  | 25 => tiltE m r
  | 26 => eMin (m+1) r
  | 27 => need m r
  | i+28 => rest i
theorem weight_quot (hm : 2 ≤ m) (hr : 3 ≤ r) : 0 < 1-1/(r:ℝ)*lowerFail m r ∧
    lowWeight m r = (1-1/(r:ℝ))*lowerFail m r/(1-1/(r:ℝ)*lowerFail m r) := by
  have a := lower_lt hm (by omega : 2 ≤ r)
  have b := lower_pos hm (by omega : 2 ≤ r)
  have y1 : 1/(r:ℝ) ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hr)
  have pos : 0 < 1-1/(r:ℝ)*lowerFail m r := by
    have := mul_le_mul_of_nonneg_right y1 b.le
    linarith only [this,a,b]
  exact ⟨pos,(eq_div_iff pos.ne').mpr (weight_form hm (by omega))⟩
theorem drop_bounds (hm : 2 ≤ m) (hr : 3 ≤ r) :
    lowWeight (m+1) r*(1/(m:ℝ))/(2*(1+1/(m:ℝ))) ≤ (lowWeight m r-lowWeight (m+1) r)*m ∧
    (lowWeight m r-lowWeight (m+1) r)*m ≤
      (1-1/(r:ℝ))*lowerFail m r*(1/(m:ℝ))/(2*(1-1/(m:ℝ))*(1-1/(r:ℝ)*lowerFail m r)*
        (1-1/(r:ℝ)*lowerFail (m+1) r)) := by
  have hr' : 2 ≤ r := by omega
  have mp : (2:ℝ) ≤ m := by exact_mod_cast hm
  have rp : (3:ℝ) ≤ r := by exact_mod_cast hr
  have b0 := low_pos (by omega : 2 ≤ m+1) hr'
  have B0 := low_pos hm hr'
  have lo := Weights.ratio_low hm hr'
  have hi := Weights.ratio_high hm hr'
  constructor
  · have t := Weights.gap_identity hm hr'
    have u : 1/(2*(m:ℝ)*(m+1)) ≤ (1+lowWeight m r/((r:ℝ)-1))*
        (Slice.failure m r/Slice.failure (m+1) r-1) := by
      have p : 0 ≤ lowWeight m r/((r:ℝ)-1) := div_nonneg B0.le (by linarith)
      have q : 0 ≤ Slice.failure m r/Slice.failure (m+1) r-1 := le_trans (by positivity) lo
      exact lo.trans (le_mul_of_one_le_left q (by linarith))
    have w := mul_le_mul_of_nonneg_left u (mul_pos b0 (by linarith : (0:ℝ) < m)).le
    refine le_trans (le_of_eq ?_) (w.trans (le_of_eq ?_))
    · field_simp
    · rw [t]; ring
  · obtain ⟨p,e⟩ := weight_quot hm hr
    obtain ⟨p',e'⟩ := weight_quot (by omega : 2 ≤ m+1) hr
    have f0 := failure_pos (by omega : 2 ≤ m+1) hr'
    have E0 := lower_pos (by omega : 2 ≤ m+1) hr'
    have F0 := lower_pos hm hr'
    have R0 : 0 < 1-1/(r:ℝ) := by
      have y1 : 1/(r:ℝ) ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) rp
      linarith only [y1]
    have fe (k : ℕ) (hk : 2 ≤ k) : Slice.failure k r = (1-1/(r:ℝ))*lowerFail k r := by
      have := failure_ratio hk hr'
      unfold eMin at this
      unfold lowerFail
      linear_combination -this
    rw [fe m hm,fe (m+1) (by omega),mul_div_mul_left _ _ R0.ne'] at hi
    have s0 : (0:ℝ) < 2*m*(m-1)-1 := by nlinarith only [mp]
    have big : lowerFail m r*(2*m*(m-1)-1) ≤ lowerFail (m+1) r*(2*m*(m-1)) := by
      rw [sub_le_iff_le_add,div_le_iff₀ E0] at hi
      have := mul_le_mul_of_nonneg_right hi s0.le
      have z : (1/(2*(m:ℝ)*(m-1)-1)+1)*lowerFail (m+1) r*(2*m*(m-1)-1) =
          lowerFail (m+1) r*(2*m*(m-1)) := by field_simp; ring
      linarith only [this,z]
    have m1 : (0:ℝ) < m-1 := by linarith
    have diff : lowerFail m r-lowerFail (m+1) r ≤ lowerFail m r/(2*m*(m-1)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [big]
    have eq : lowWeight m r-lowWeight (m+1) r = (1-1/(r:ℝ))*
        (lowerFail m r-lowerFail (m+1) r)/((1-1/(r:ℝ)*lowerFail m r)*
          (1-1/(r:ℝ)*lowerFail (m+1) r)) := by
      rw [e,e',div_sub_div _ _ p.ne' p'.ne']
      congr 1
      ring
    rw [eq]
    have g := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left diff R0.le) (mul_pos p p').le) (by linarith : (0:ℝ) ≤ m)
    refine le_trans (le_of_eq (mul_comm _ _)) (g.trans (le_of_eq ?_))
    have x1 : (1:ℝ)-1/(m:ℝ) = (m-1)/m := by field_simp
    rw [x1]
    generalize 1-1/(r:ℝ)*lowerFail m r = P at *
    generalize 1-1/(r:ℝ)*lowerFail (m+1) r = P' at *
    field_simp

theorem base_valid (hm : 2 ≤ m) (hr : 3 ≤ r) (rest : ℕ → ℝ) :
    Valid (basic m r rest) 7 P.base := by
  obtain ⟨x0,x1,y0,y1,xy,d0⟩ := small_parts hm hr
  have hr' : 2 ≤ r := by omega
  have mp : (0:ℝ) < m := by positivity
  have E0 := lower_pos (by omega : 2 ≤ m+1) hr'
  have s0 := spread_pos hm hr
  have a0 := up_pos (by omega : 2 ≤ m+1) hr'
  have b0 := low_pos (by omega : 2 ≤ m+1) hr'
  have δ := drop_bounds hm hr
  refine ⟨ok_one ?_,ok_one ?_,ok_one ?_,ok_one ?_,ok_one ?_,ok_one ?_,ok_one ?_,ok_low ?_ ?_,
    ok_mid ?_ ?_ ?_,ok_one ?_,ok_one ?_,ok_one ?_,ok_one ?_,ok_one ?_,ok_one ?_,ok_one ?_,
    ok_one ?_,ok_one ?_,ok_one ?_,ok_one ?_,ok_one ?_,trivial⟩ <;> simp only [real_add,real_sub,real_mul,real_div,real_min,real_var,real_num,real_zero,real_one,real_two,real_three,basic,Int.cast_ofNat,Nat.cast_ofNat]
  · rfl
  · unfold ground; ring
  · exact (weight_quot (by omega) hr).2
  · exact (weight_quot hm hr).2
  · rfl
  · rfl
  · exact sub_nonneg.mpr (drop_nonneg hm hr')
  · field_simp
  · exact δ.1
  · exact δ.2
  · unfold spread upWeight wide; ring
  · unfold farScale; field_simp
  · rfl
  · rfl
  · unfold third; ring
  · unfold pay; ring
  · rfl
  · ring
  · rfl
  · rfl
  · unfold need nearScale; ring
end Erdos1020.FixedLayer.Score.Box
end
end

-- Erdos1020General.FixedLayerScoreCommon
section
open Finset
noncomputable section
namespace Erdos1020.FixedLayer.Score
open Slice Box
variable {n m r : ℕ} {G : Family n} {H : Row n → ℝ} {rest : ℕ → ℝ} {u h : ℝ}

def Pass (m r : ℕ) (rest : ℕ → ℝ) (l : List T) := ∀ t ∈ l, 0 < t.real (basic m r rest)
theorem peak_form (hm : 2 ≤ m) (hr : 3 ≤ r) {f : ℝ} (f0 : 0 < f) (u : ℝ) :
    peak m r (eMin (m+1) r+u) (f*farScale m r) =
      1/(r:ℝ)/ground m r+(1-1/(r:ℝ)/ground m r)*(1+tiltE m r*u)/f := by
  obtain ⟨x0,x1,y0,y1,xy,d0⟩ := small_parts hm hr
  have mp : (0:ℝ) < m := by positivity
  have g0 : 0 < ground m r := by unfold ground; linarith only [x0,xy]
  have E0 := lower_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have s0 := spread_pos hm hr
  have R0 : 0 < 1-1/(r:ℝ) := by linarith only [y1]
  have w := weight_form (k := m+1) (by omega) (by omega : 2 ≤ r)
  have mh : m*(f*farScale m r) = f*(lowerFail (m+1) r*spread m r)/(1+1/(m:ℝ)) := by
    unfold farScale; field_simp
  have cost : meanCost m r (eMin (m+1) r+u) =
      (1-1/(r:ℝ))*(lowerFail (m+1) r*spread m r)*(1+tiltE m r*u) := by
    have t : (1-1/(r:ℝ))*(lowerFail (m+1) r*spread m r)*(1+tiltE m r*u) =
        (1-1/(r:ℝ))*(lowerFail (m+1) r*spread m r)+
          (lowWeight m r-lowWeight (m+1) r-lowWeight m r*upWeight (m+1) r*
            (1/(r:ℝ))*ground m r)*u := by
      have q : tiltE m r*((1-1/(r:ℝ))*lowerFail (m+1) r*spread m r) = _ :=
        div_mul_cancel₀ _ (mul_pos (mul_pos R0 E0) s0).ne'
      linear_combination u*q
    rw [t]
    unfold meanCost
    change _*(_*(1-(1/(r:ℝ)*lowerFail (m+1) r+u)))+_*(_*(_+_*(1/(r:ℝ)*lowerFail (m+1) r+u))) = _
    unfold spread upWeight ground wide
    linear_combination (1-lowWeight m r+lowWeight m r*(1-1/(m:ℝ)*(1/(r:ℝ)))*(1-1/(r:ℝ)))*w
  have id : ground m r-1/(r:ℝ) = (1-1/(r:ℝ))*(1+1/(m:ℝ)) := by unfold ground; ring
  have th : 1-1/(r:ℝ)/ground m r = (1-1/(r:ℝ))*(1+1/(m:ℝ))/ground m r := by
    rw [← id]; field_simp
  have S0 := (mul_pos E0 s0).ne'
  rw [peak,cost,mh,th]
  congr 1
  generalize lowerFail (m+1) r*spread m r = S at *
  have x' : (0:ℝ) < 1+1/(m:ℝ) := by linarith only [x0]
  generalize 1+1/(m:ℝ) = X at *
  field_simp
theorem pit_form (hm : 2 ≤ m) (hr : 3 ≤ r) {f : ℝ} (f0 : 0 < f) (u : ℝ) :
    pit m r (eMin (m+1) r+u) (f*farScale m r) =
      1/(r:ℝ)/ground m r+(1-1/(r:ℝ)/ground m r)*(1+tiltE m r*u)/f-
        (upWeight m r*(1-ground m r*(upWeight (m+1) r*(1-eMin (m+1) r-u)))+
          lowWeight m r*wide m r*(1-1/(r:ℝ)))/(ground m r*(m*farScale m r*f)) := by
  rw [pit,peak_form hm hr f0,worstCost]
  ring
section
variable (hm : 2 ≤ m) (hr : 3 ≤ r) (c : Pass m r rest P.common)
include hm hr c
theorem common_all : third m r < 1 ∧ bulk m r (59/100) < force m r (59/100) ∧
    bulk m r 1 < force m r 1 ∧ 0 < bulk m r 1 ∧
    (lowWeight m r-lowWeight (m+1) r)^2 < bulk m r 0 ∧
    force m r 0-third m r*bulk m r 0 ≤ force m r 1-third m r*bulk m r 1 ∧
    1/(r:ℝ)/ground m r+(1-eMin (m+1) r)*bulk m r (eMin (m+1) r)*space₁ m r/(m*farScale m r)^2 ≤
      7/4-2/5*(1/(m:ℝ))-1/2*(1/(r:ℝ)) := by
  unfold Pass P.common at c
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at c
  obtain ⟨c1,c2,c3,c4,c5,c6,c7,-⟩ := c
  simp only [real_add,real_sub,real_mul,real_div,real_var,real_num,real_one,basic,Int.cast_ofNat,Int.cast_one,Nat.cast_ofNat] at c1 c2 c3 c4 c5 c6 c7
  have a : upWeight (m+1) r = 1-lowWeight (m+1) r := rfl
  refine ⟨by linarith only [c1],?_,?_,?_,?_,?_,?_⟩
  · unfold bulk force; linarith only [c2]
  · unfold bulk force; linarith only [c3]
  · unfold bulk; rw [a] at c4 ⊢; linarith only [c4]
  · unfold bulk; linarith only [c5]
  · have p : 0 ≤ third m r := by
      obtain ⟨x0,x1,y0,y1,xy,d0⟩ := small_parts hm hr
      have := mul_pos x0 y0
      unfold third second
      refine div_nonneg (mul_nonneg (div_nonneg (mul_nonneg x0.le ?_) ?_)
        (mul_nonneg x0.le ?_)) ?_ <;> linarith only [y1,xy,this]
    have k : 0 ≤ lowWeight m r^2*(1-(1-1/(r:ℝ))*wide m r)*upWeight (m+1) r^2 := by
      obtain ⟨x0,x1,y0,y1,xy,d0⟩ := small_parts hm hr
      have d1 : wide m r ≤ 1 := by unfold wide; linarith only [mul_pos x0 y0]
      refine mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ?_)) (sq_nonneg _)
      exact (mul_le_of_le_one_left d0.le (by linarith only [y0])).trans d1
    have q := mul_nonneg p k
    unfold bulk force
    linarith only [c6,q]
  · unfold bulk
    refine le_of_sub_nonneg (c7.le.trans_eq ?_)
    ring
theorem common_range : -1 ≤ pit m r (eMin (m+1) r) (nearScale m r) ∧
    -1 ≤ pit m r (eMin (m+1) r+13/100) (nearScale m r) ∧
    peak m r (eMin (m+1) r+13/100) (farScale m r) ≤ 11/10 ∧
    peak m r (59/100) (farScale m r) ≤ 11/10 ∧
    -(131/100) ≤ pit m r (eMin (m+1) r+13/100) (farScale m r) ∧
    -(131/100) ≤ pit m r (59/100) (farScale m r) := by
  unfold Pass P.common at c
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at c
  obtain ⟨-,-,-,-,-,-,-,c1,c2,c3,c4,c5,c6⟩ := c
  simp only [real_add,real_sub,real_mul,real_div,real_var,real_num,real_zero,real_one,basic,Int.cast_ofNat,Nat.cast_ofNat] at c1 c2 c3 c4 c5 c6
  have b0 := lt_of_lt_of_le (show (0:ℝ) < 1 by norm_num) (boost_one hm hr)
  have p1 := pit_form hm hr b0 0
  have p2 := pit_form hm hr b0 (13/100)
  have p3 := peak_form hm hr (show (0:ℝ) < 1 by norm_num) (13/100)
  have p4 := peak_form hm hr (show (0:ℝ) < 1 by norm_num) (59/100-eMin (m+1) r)
  have p5 := pit_form hm hr (show (0:ℝ) < 1 by norm_num) (13/100)
  have p6 := pit_form hm hr (show (0:ℝ) < 1 by norm_num) (59/100-eMin (m+1) r)
  rw [one_mul] at p3 p4 p5 p6
  rw [add_sub_cancel] at p4 p6
  rw [add_zero] at p1
  change pit m r (eMin (m+1) r) (nearScale m r) = _ at p1
  change pit m r (eMin (m+1) r+13/100) (nearScale m r) = _ at p2
  rw [p1,p2,p3,p4,p5,p6]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · linarith only [c1]
  · linarith only [c2]
  · linarith only [c3]
  · linarith only [c4]
  · linarith only [c5]
  · linarith only [c6]
end
end Erdos1020.FixedLayer.Score
end
end

-- Erdos1020General.FixedLayerScoreParts
section
open Finset
noncomputable section
namespace Erdos1020.FixedLayer.Score
open Slice Box
variable {n m r : ℕ} {G : Family n} {H : Row n → ℝ} {rest : ℕ → ℝ} {h : ℝ}
theorem far_near (hm : 2 ≤ m) (hr : 3 ≤ r) : farScale m r ≤ nearScale m r :=
  le_mul_of_one_le_left (far_pos hm hr).le (boost_one hm hr)
theorem second_least (hm : 2 ≤ m) (hr : 3 ≤ r) (pop : n = (m+1)*r-1) (h0 : 0 < h) :
    1/(r:ℝ)/ground m r ≤ moment m r G H h 2 := by
  rw [moment_eq hm hr pop h0]
  refine le_add_of_nonneg_right (div_nonneg (mul_nonneg ?_ (line_var hm hr pop).2.1.le)
    (sq_nonneg _))
  exact EMC.Spec.nonneg _ _
def Low (m r : ℕ) (rest : ℕ → ℝ) : Prop :=
  m = 2 ∨ Pass m r rest P.wmin ∨ (24 ≤ m ∧ 24 ≤ r ∧ Pass m r rest P.corner)
section
variable (o : Balanced (m+1) r G H) (hm : 2 ≤ m) (hr : 3 ≤ r) (pop : n = (m+1)*r-1)
  (ls : LSStatement m r) (c : Pass m r rest P.common)
include o hm hr pop ls c
theorem small_of : excess r G H < 59/100 := by
  obtain ⟨a,b,d,-⟩ := common_all hm hr c
  exact excess_small o hm hr pop ls a.le b d
theorem low_of (w : Low m r rest) (h0 : 0 < h) (hi : h ≤ nearScale m r) :
    1/(r:ℝ)/ground m r+(if 3 ≤ m then 3/100 else 0) ≤ moment m r G H h 2 := by
  obtain ⟨t1,_,_,_,_,slope,_⟩ := common_all hm hr c
  have e := small_of o hm hr pop ls c
  have mp : (0:ℝ) < m := by positivity
  have mono : (m*h)^2 ≤ (m*nearScale m r)^2 :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hi mp.le) 2
  rcases w with rfl | w | ⟨m24,r24,w⟩
  · rw [ite_eq_right (by decide),add_zero]
    exact second_least hm hr pop h0
  · have goal : 1/(r:ℝ)/ground m r+3/100 ≤ moment m r G H h 2 := by
      unfold Pass P.wmin at w
      simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at w
      obtain ⟨w1,w2⟩ := w
      simp only [real_add,real_sub,real_mul,real_div,real_var,real_num,real_one,basic,Int.cast_ofNat,Nat.cast_ofNat] at w1 w2
      have near : m*farScale m r*boost m r = m*nearScale m r := by unfold nearScale; ring
      rw [near] at w1 w2
      have d0 : 0 < (1-third m r)*(m*nearScale m r*(m*nearScale m r)) := by
        have := mul_pos mp (near_pos hm hr)
        exact mul_pos (sub_pos.mpr t1) (mul_pos this this)
      rw [sub_pos,lt_div_iff₀ d0] at w1 w2
      have up : 3/100*((1-third m r)*(m*h)^2) ≤
          3/100*((1-third m r)*(m*nearScale m r*(m*nearScale m r))) := by
        rw [← pow_two]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left mono
          (sub_nonneg.mpr t1.le)) (by norm_num)
      refine second_lower o hm hr pop ls h0 t1 e.le slope (up.trans (w1.le.trans_eq ?_))
        (up.trans (w2.le.trans_eq ?_)) <;> unfold force bulk <;> ring
    split_ifs with s
    · exact goal
    linarith only [goal]
  rw [ite_eq_left (by omega)]
  refine second_corner o m24 r24 pop ls e.le h0 ?_
  unfold Pass P.corner at w
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at w
  simp only [real_sub,real_mul,real_var,real_num,basic,Int.cast_ofNat,Int.cast_one,Nat.cast_ofNat] at w
  have near : m*farScale m r*boost m r = m*nearScale m r := by unfold nearScale; ring
  rw [near] at w
  linarith only [w,mono]
theorem second_of (w : Low m r rest) (lo : farScale m r ≤ h) (hi : h ≤ nearScale m r) :
    SecondMoment m r G H h := by
  obtain ⟨_,_,_,one,start,_,top⟩ := common_all hm hr c
  have h0 := (far_pos hm hr).trans_le lo
  have mp : (0:ℝ) < m := by positivity
  rw [SecondMoment,(line_var hm hr pop).2.2]
  refine ⟨low_of o hm hr pop ls c w h0 hi,(second_upper o hm hr pop h0 one start).trans ?_⟩
  refine le_trans (add_le_add_right ?_ _) top
  have e1 : eMin (m+1) r ≤ 1 := (o.edge (by omega) (by omega) pop).trans
    (o.nontrivial (by omega) (by omega)).1.le
  have e0 : 0 ≤ eMin (m+1) r := mul_nonneg (by positivity)
    (lower_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)).le
  have b0 : 0 ≤ bulk m r (eMin (m+1) r) := by
    have z := (sq_nonneg _).trans start.le
    have form : bulk m r (eMin (m+1) r) =
        (1-eMin (m+1) r)*bulk m r 0+eMin (m+1) r*bulk m r 1 := by unfold bulk; ring
    rw [form]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr e1) z) (mul_nonneg e0 one.le)
  refine div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (sub_nonneg.mpr e1) b0)
    (line_var hm hr pop).2.1.le) (pow_pos (mul_pos mp (far_pos hm hr)) 2) ?_
  exact pow_le_pow_left₀ (mul_pos mp (far_pos hm hr)).le (mul_le_mul_of_nonneg_left lo mp.le) 2
theorem far_range_of (u : 13/100 ≤ above m r G H) (i : Fin n) :
    -(131/100) ≤ mark m r G H (farScale m r) i ∧ mark m r G H (farScale m r) i ≤ 11/10 := by
  obtain ⟨_,_,p1,p2,q1,q2⟩ := common_range hm hr c
  have e := (small_of o hm hr pop ls c).le
  have s : eMin (m+1) r+13/100 ≤ excess r G H := by unfold above at u; linarith only [u]
  have b := mark_range o hm (by omega) pop (far_pos hm hr) i
  exact ⟨(pit_low s e q1 q2).trans b.1,b.2.trans (peak_high s e p1 p2)⟩
omit ls in
theorem near_range_of (two : m = 2 → Pass m r rest P.two) (u : above m r G H ≤ 13/100)
    (i : Fin n) : (if m = 2 then -(1/2) else -1) ≤ mark m r G H (nearScale m r) i ∧
      mark m r G H (nearScale m r) i ≤ 1 := by
  obtain ⟨p1,p2,-⟩ := common_range hm hr c
  have s := o.edge (by omega) (by omega) pop
  have e : excess r G H ≤ eMin (m+1) r+13/100 := by unfold above at u; linarith only [u]
  have b := mark_range o hm (by omega) pop (near_pos hm hr) i
  refine ⟨le_trans ?_ b.1,b.2.trans (peak_one hm hr s u)⟩
  split_ifs with t
  · have w := two t
    unfold Pass P.two at w
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at w
    obtain ⟨w1,w2⟩ := w
    simp only [real_add,real_sub,real_mul,real_div,real_var,real_num,real_zero,real_one,basic,Int.cast_ofNat,Int.cast_one,Nat.cast_ofNat] at w1 w2
    have b0 := lt_of_lt_of_le (show (0:ℝ) < 1 by norm_num) (boost_one hm hr)
    have p1 := pit_form hm hr b0 0
    have p2 := pit_form hm hr b0 (13/100)
    rw [add_zero] at p1
    change pit m r (eMin (m+1) r) (nearScale m r) = _ at p1
    change pit m r (eMin (m+1) r+13/100) (nearScale m r) = _ at p2
    refine pit_low s e ?_ ?_
    · rw [p1]; linarith only [w1]
    · rw [p2]; linarith only [w2]
  exact pit_low s e p1 p2
end
end Erdos1020.FixedLayer.Score
end
end

-- Erdos1020General.LastShift
section
namespace Erdos1020
open Finset
open scoped FinsetFamily
namespace LastShift
variable {n k r : ℕ} {F : Family n} {i j z a : Fin n} {X : Finset (Fin n)}
def Insertion (F : Family n) (z : Fin n) : Prop :=
  ∀ X ∈ F, z ∈ X → ∀ a, a ∉ X → insert a (X.erase z) ∈ F
def deletion (F : Family n) (z : Fin n) : Family n :=
  F.filter fun X => z ∉ X
def Statement (q k r : ℕ) : Prop :=
  ∀ F : Family (q+1), (∀ X ∈ F, X.card = r) → ¬ F.HasHypergraphMatching k →
    Insertion F (Fin.last q) → ∃ G : Family (q+1),
      IsLeftShifted G ∧ (∀ X ∈ G, X.card = r) ∧ ¬ G.HasHypergraphMatching k ∧
        ∀ t, (Twin.part G t).card = (Twin.part F t).card
private lemma replacement (hi : i ∉ X) (hj : j ∈ X) :
    UV.compress {i} {j} X = insert i (X.erase j) := by
  rw [UV.compress_of_disjoint_of_le (disjoint_singleton_left.mpr hi) (singleton_subset_iff.mpr hj)]
  ext v
  have ne : i ≠ j := by rintro rfl; contradiction
  by_cases e : v = i
  · subst v; simp [ne]
  simp [e,and_comm]
private lemma outside (zi : z ≠ i) (zj : z ≠ j) :
    z ∈ UV.compress {i} {j} X ↔ z ∈ X := by
  unfold UV.compress
  split <;> simp [zi,zj]
private lemma stays (h : i ∈ X ∨ j ∉ X) :
    UV.compress {i} {j} X = X := by
  rw [UV.compress,ite_eq_right]
  exact fun v => h.elim (disjoint_singleton_left.mp v.1)
    (fun no => no (singleton_subset_iff.mp v.2))
private lemma commute (zi : z ≠ i) (zj : z ≠ j) (ai : a ≠ i) (aj : a ≠ j) :
    UV.compress {i} {j} (insert a (X.erase z)) =
       insert a ((UV.compress {i} {j} X).erase z) := by
  by_cases hi : i ∈ X
  · rw [stays (Or.inl (mem_insert_of_mem (mem_erase.mpr ⟨zi.symm,hi⟩))),stays (Or.inl hi)]
  by_cases hj : j ∈ X
  · rw [replacement (by simp [ai.symm,hi]) (mem_insert_of_mem (mem_erase.mpr ⟨zj.symm,hj⟩)),
      replacement hi hj,erase_insert_of_ne aj,erase_insert_of_ne zi.symm,
      erase_right_comm,insert_comm]
  rw [stays (Or.inr (by simp [aj.symm,hj])),stays (Or.inr hj)]
theorem deletion_compress (F : Family n) (zi : z ≠ i) (zj : z ≠ j) :
    deletion (𝓒 {i} {j} F) z = 𝓒 {i} {j} (deletion F z) := by
  ext X
  simp only [deletion,mem_filter,UV.mem_compression,outside zi zj]
  constructor
  · rintro ⟨h,hz⟩
    rcases h with ⟨a,b⟩ | ⟨a,Y,b,e⟩
    · exact .inl ⟨⟨a,hz⟩,b,hz⟩
    · exact .inr ⟨fun h => a h.1,Y,⟨b,by rwa [← outside zi zj,e]⟩,e⟩
  rintro (⟨⟨a,hz⟩,b,_⟩ | ⟨a,Y,⟨b,hz⟩,e⟩)
  · exact ⟨.inl ⟨a,b⟩,hz⟩
  have off : z ∉ X := by rwa [← e,outside zi zj]
  exact ⟨.inr ⟨fun h => a ⟨h,off⟩,Y,b,e⟩,off⟩
theorem insertion_compress (zi : z ≠ i) (zj : z ≠ j) (p : Insertion F z) :
    Insertion (𝓒 {i} {j} F) z := by
  intro X hx hz a off
  rcases UV.mem_compression.mp hx with ⟨h,hc⟩ | ⟨out,Y,hy,rfl⟩
  · refine UV.mem_compression.mpr (.inl ⟨p X h hz a off,?_⟩)
    by_cases ai : a = i
    · subst a
      rw [stays (Or.inl (mem_insert_self _ _))]
      exact p X h hz i off
    by_cases aj : a = j
    · subst a
      by_cases ix : i ∈ X
      · rw [stays (Or.inl (mem_insert_of_mem (mem_erase.mpr ⟨zi.symm,ix⟩)))]
        exact p X h hz j off
      have jx : j ∉ X.erase z := fun g => off (mem_of_mem_erase g)
      rw [replacement (by simp [Ne.symm ai,ix]) (mem_insert_self _ _),erase_insert jx]
      exact p X h hz i ix
    rw [commute zi zj ai aj]
    exact p _ hc ((outside zi zj).mpr hz) _ (by rwa [outside ai aj])
  · have moved : i ∉ Y ∧ j ∈ Y := by
      by_contra! h
      rw [stays (show i ∈ Y ∨ j ∉ Y by tauto)] at out
      exact out hy
    obtain ⟨iy,jy⟩ := moved
    have zy := (outside zi zj).mp hz
    have ai : a ≠ i := by
      rintro rfl
      rw [replacement iy jy] at off
      exact off (mem_insert_self _ _)
    by_cases aj : a = j
    · subst a
      rw [replacement iy jy,erase_insert_of_ne zi.symm,erase_right_comm,insert_comm,
          insert_erase (mem_erase.mpr ⟨zj.symm,jy⟩)]
      have mem := p Y hy zy i iy
      exact UV.mem_compression.mpr (.inl ⟨mem,by rwa [stays (Or.inl (mem_insert_self _ _))]⟩)
    rw [← commute zi zj ai aj]
    exact UV.compress_mem_compression (p _ hy zy a (by rwa [outside ai aj] at off))
open Twin in
theorem deletion_count {q : ℕ} (W : Family (q+1)) :
    (part W false).card = (deletion W (Fin.last q)).card := by
  refine card_bij (fun X _ => liftEdge false X) ?_ ?_ ?_
  · intro X h
    exact mem_filter.mpr ⟨mem_part.mp h,by simp [liftEdge]⟩
  · intro X _ Y _ eq
    exact map_injective Fin.castSuccEmb eq
  · intro X hx
    obtain ⟨inW,off⟩ := mem_filter.mp hx
    let Y := (univ : Finset (Fin q)).filter fun i => i.castSucc ∈ X
    have e : liftEdge false Y = X := by
      ext i
      induction i using Fin.lastCases with
      | last => simp [liftEdge,off]
      | cast i => rw [old]; simp [Y]
    exact ⟨Y,mem_part.mpr (by rwa [e]),e⟩
theorem shift (q k r : ℕ) : Statement q k r := by
  intro F u free ins
  let z := Fin.last q
  let P (W : Family (q+1)) := Insertion W z ∧ (deletion W z).card = (deletion F z).card
  have stable : ∀ W, P W → ∀ i j : Fin (q+1), i < j → ∀ X ∈ W, j ∈ X → i ∉ X →
      insert i (X.erase j) ∉ W → P (𝓒 {i} {j} W) := by
    intro W h i j lt X hx hj hi out
    have zi : z ≠ i := (lt.trans_le (Fin.le_last j)).ne.symm
    have zj : z ≠ j := fun eq => out (eq ▸ h.1 X hx (eq.symm ▸ hj) i hi)
    refine ⟨insertion_compress zi zj h.1,?_⟩
    rw [deletion_compress W zi zj,UV.card_compression,h.2]
  obtain ⟨G,sz,v,safe,sh,_,num⟩ := Twin.shift_free_with P stable F u free ⟨ins,rfl⟩
  have eq : (Twin.part G false).card = (Twin.part F false).card := by
    rw [deletion_count,deletion_count]
    exact num
  refine ⟨G,sh,v,safe,?_⟩
  rintro (_|_)
  · exact eq
  rw [Twin.split_card G,Twin.split_card F] at sz
  omega
end LastShift
end Erdos1020
end

-- Erdos1020General.Selector
section
namespace Erdos1020.Selector
open Finset
variable {ι V : Type*}
def accepts (A B : ι → Finset V → Prop) (x : Finset V) : Prop :=
  (∀ i, A i x) ∨ ∃ i, B i x ∧ A i x
theorem assignment [Finite ι] (A B : ι → Finset V → Prop)
    (inter : ∀ i x y, B i x → B i y → ¬ Disjoint x y)
    (X : ι → Finset V) (free : Pairwise fun i j => Disjoint (X i) (X j))
    (ok : ∀ i, accepts A B (X i)) :
    ∃ σ : Equiv.Perm ι, ∀ i, A (σ i) (X i) := by
  classical
  let R := { i : ι // ¬ ∀ j, A j (X i) }
  have witness : ∀ i : R, ∃ j, B j (X i) ∧ A j (X i) :=
    fun i => (ok i).resolve_left i.property
  choose f hf using witness
  have inj : Function.Injective f := by
    intro i j h
    apply Subtype.ext
    by_contra ne
    apply inter (f j) (X i) (X j) _ (hf j).1 (free ne)
    rw [← h]
    exact (hf i).1
  obtain ⟨σ, ext⟩ := Equiv.Perm.exists_extending_pair
    (fun i : R => i.val) f Subtype.val_injective inj
  refine ⟨σ, fun i => ?_⟩
  by_cases h : ∀ j, A j (X i)
  · exact h _
  · let t : R := ⟨i, h⟩
    change A (σ t.val) (X t.val)
    rw [ext t]
    exact (hf t).2
variable [DecidableEq V]
theorem insertion (G H B : ι → Finset V → Prop) (x : Finset V) (v : V)
    (allows : ∀ i, H i x → G i (insert v x))
    (stays : ∀ i, B i x → B i (insert v x))
    (hx : accepts H B x) : accepts G B (insert v x) := by
  rcases hx with h | ⟨i, hb, ha⟩
  · exact Or.inl fun i => allows i (h i)
  · exact Or.inr ⟨i, stays i hb, allows i ha⟩
variable {k : ℕ}
open scoped Classical in
noncomputable def projection (F U : Finset (Finset V)) (c : Fin k ↪ V)
    (B : Fin k → Finset V → Prop) : Finset (Finset V) :=
  U.filter fun x => (∀ i, c i ∉ x) ∧ accepts (fun i a => insert (c i) a ∈ F) B x
theorem lift_matching (F U : Finset (Finset V)) (c : Fin k ↪ V)
    (B : Fin k → Finset V → Prop)
    (inter : ∀ i x y, B i x → B i y → ¬ Disjoint x y)
    (h : (projection F U c B).HasHypergraphMatching k) :
    F.HasHypergraphMatching k := by
  classical
  obtain ⟨M, sub, card, disj⟩ := h
  let e : Fin k ≃ M := (Fintype.equivFinOfCardEq (by simpa using card)).symm
  let X : Fin k → Finset V := fun i => (e i).val
  have info : ∀ i, (∀ j, c j ∉ X i) ∧
      accepts (fun j a => insert (c j) a ∈ F) B (X i) :=
    fun i => (mem_filter.mp (sub (e i).property)).2
  have free : Pairwise fun i j => Disjoint (X i) (X j) := by
    intro i j ne
    exact disj (e i).property (e j).property fun h => ne (e.injective (Subtype.ext h))
  obtain ⟨σ, good⟩ := assignment (fun j a => insert (c j) a ∈ F) B inter X free
    (fun i => (info i).2)
  let Y : Fin k → Finset V := fun i => insert (c (σ i)) (X i)
  have pair : Pairwise fun i j => Disjoint (Y i) (Y j) := by
    intro i j ne
    refine disjoint_insert_left.mpr ⟨?_, disjoint_insert_right.mpr ⟨(info i).1 _, free ne⟩⟩
    change c (σ i) ∉ insert (c (σ j)) (X j)
    simp only [mem_insert, not_or]
    exact ⟨fun h => ne (σ.injective (c.injective h)), (info j).1 _⟩
  have inj : Function.Injective Y := by
    intro i j h
    by_contra ne
    have mem : c (σ i) ∈ Y i := mem_insert_self _ _
    exact disjoint_left.mp (pair ne) mem (h ▸ mem)
  refine ⟨univ.image Y, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact good i
  · rw [card_image_of_injective _ inj]
    simp
  · intro x hx y hy ne
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    exact pair fun h => ne (congrArg Y h)
theorem projected_free (F U : Finset (Finset V)) (c : Fin k ↪ V) (z : Fin k → V)
    (free : ¬ F.HasHypergraphMatching k) :
    ¬ (projection F U c (fun i a => z i ∈ a)).HasHypergraphMatching k := by
  intro h
  apply free
  apply lift_matching F U c (fun i a => z i ∈ a) _ h
  intro i x y a b d
  exact disjoint_left.mp d a b
end Erdos1020.Selector
end

-- Erdos1020General.SelectorBound
section
namespace Erdos1020
open Finset Twin
namespace LastShift
variable {q k d : ℕ}
theorem chord (hk : 1 ≤ k) (pop : q = k*(d+1)-1) (ls : LSStatement k (d+1))
    (F : Family (q+1)) (u : ∀ X ∈ F, X.card = d+1)
    (free : ¬ F.HasHypergraphMatching k) (ins : Insertion F (Fin.last q)) :
    (part F false).card * star q (k-1) d + (part F true).card * (q-(k-1)).choose (d+1) ≤
      q.choose (d+1) * star q (k-1) d := by
  obtain ⟨G,sh,v,safe,size⟩ := shift q k (d+1) F u free ins
  rw [← size false,← size true]
  have sub := first_link hk sh v safe
  subst q
  exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (card_le_card sub)) _)
    (ls _ (part_shifted sh false) (delete_uniform v))
end LastShift
namespace Selector
variable {q k d : ℕ}
abbrev Roles (q k : ℕ) := Fin k → Finset (Fin (q+1)) → Prop
def CrossDependent (d : ℕ) (A : Roles q k) : Prop :=
  ∀ X : Fin k → Finset (Fin (q+1)), (∀ i, (X i).card = d+1 ∧ A i (X i)) →
    (Pairwise fun i j => Disjoint (X i) (X j)) → False
def Inserts (A : Roles q k) : Prop :=
  ∀ i Y, A i Y → Fin.last q ∈ Y → ∀ a, a ∉ Y → A i (insert a (Y.erase (Fin.last q)))
open scoped Classical in
noncomputable def selected (d : ℕ) (A B : Roles q k) : Family (q+1) :=
  (layer (q+1) (d+1)).filter (accepts A B)
theorem mem_selected {A B : Roles q k} {Y : Finset (Fin (q+1))} :
    Y ∈ selected d A B ↔ Y.card = d+1 ∧ accepts A B Y := by
  classical
  simp [selected]
theorem selected_free {A B : Roles q k} (cross : CrossDependent d A)
    (inter : ∀ i X Y, B i X → B i Y → ¬ Disjoint X Y) :
    ¬ (selected d A B).HasHypergraphMatching k := by
  classical
  rintro ⟨M,sub,num,pair⟩
  let e : Fin k ≃ M := (Fintype.equivFinOfCardEq (by simpa using num)).symm
  let X : Fin k → Finset (Fin (q+1)) := fun i => (e i).val
  have info (i) : (X i).card = d+1 ∧ accepts A B (X i) :=
    mem_selected.mp (sub (e i).property)
  have dis : Pairwise fun i j => Disjoint (X i) (X j) := by
    intro i j ne
    exact pair (e i).property (e j).property (fun h => ne (e.injective (Subtype.ext h)))
  obtain ⟨σ,good⟩ := assignment A B inter X dis (fun i => (info i).2)
  apply cross (fun i => X (σ.symm i))
  · intro i
    exact ⟨(info _).1,by simpa using good (σ.symm i)⟩
  intro i j ne
  exact dis (fun h => ne (σ.symm.injective h))
theorem selected_insertion {A B : Roles q k} (ins : Inserts A) (keep : Inserts B) :
    LastShift.Insertion (selected d A B) (Fin.last q) := by
  intro X hx hz a off
  obtain ⟨num,test⟩ := mem_selected.mp hx
  refine mem_selected.mpr ⟨?_,?_⟩
  · rw [card_insert_of_notMem (fun m => off (mem_of_mem_erase m)),card_erase_add_one hz,num]
  rcases test with all | ⟨i,bi,ai⟩
  · exact .inl (fun i => ins i X (all i) hz a off)
  exact .inr ⟨i,keep i X bi hz a off,ins i X ai hz a off⟩
def site (z : Fin k → Fin q) : Roles q k := fun i X => (z i).castSucc ∈ X
theorem site_inserts (z : Fin k → Fin q) : Inserts (site z) := by
  intro i Y hy _ a _
  exact mem_insert_of_mem (mem_erase.mpr ⟨(Fin.castSucc_lt_last (z i)).ne,hy⟩)
theorem site_chord (hk : 1 ≤ k) (pop : q = k*(d+1)-1) (ls : LSStatement k (d+1))
    {A : Roles q k} (cross : CrossDependent d A) (ins : Inserts A) (z : Fin k → Fin q) :
    (part (selected d A (site z)) false).card * star q (k-1) d +
    (part (selected d A (site z)) true).card * (q-(k-1)).choose (d+1) ≤
      q.choose (d+1) * star q (k-1) d := by
  apply LastShift.chord hk pop ls _ (fun _ m => (mem_selected.mp m).1)
  · apply selected_free cross
    exact fun i X Y hx hy dis => disjoint_left.mp dis hx hy
  exact selected_insertion ins (site_inserts z)
end Selector
end Erdos1020
end

