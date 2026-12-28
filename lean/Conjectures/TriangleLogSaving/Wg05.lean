import Mathlib

noncomputable section
namespace WindowGap
open Finset
open scoped Classical
variable {m n j a d h D N w v r : ℕ} {β t u B C : ℝ} {g : ℕ → ℕ} {z : ℕ → ℝ}


def U (m : ℕ) := (m:ℝ)^(2/3:ℝ)
def root (m : ℕ) := (m:ℝ)^(1/3:ℝ)
def cut (m : ℕ) := ⌈2*U m⌉₊
def J (m : ℕ) := (range m).filter fun j : ℕ => U m ≤ (j:ℝ)
def R (g : ℕ → ℕ) (m : ℕ) :=
  (J m).filter fun j => j < cut m ∨ cut m + g m ≤ j

def response (z : ℕ → ℝ) (h x : ℕ) := ∑ i ∈ Ioc (x-h) x, z i
def energy (z : ℕ → ℝ) (N h : ℕ) := ∑ x ∈ Ico 1 N, (response z h x)^2
def A (z : ℕ → ℝ) (m j : ℕ) :=
  energy z (2^m) (2^(m-j)) / (((2^m:ℕ):ℝ) * ((2^(m-j):ℕ):ℝ))
def test (H : ℕ → Finset ℕ) (z : ℕ → ℝ) (C : ℝ) :=
  ∀ m : ℕ, 16 ≤ m → ∀ u : ℝ, 1 ≤ u →
  (((H m).filter fun j : ℕ => u*m < A z m j).card:ℝ) ≤ C*((m:ℝ)/u^2+Real.sqrt ((m:ℝ)/u))

def hit (a d h x : ℕ) := ((Ioc (x-h) x ∩ Ioc a (a+d)).card : ℝ)
def pulse (a d D : ℕ) (β : ℝ) (i : ℕ) :=
  (if i ∈ Ioc a (a+d) then β else 0) -
  (if i ∈ Ioc (a+D) (a+D+d) then β else 0)

lemma pulse_eval (a d D h x : ℕ) (β : ℝ) :
    response (pulse a d D β) h x = (hit a d h x - hit (a+D) d h x)*β := by
  simp only [response,pulse,sum_sub_distrib,←sum_filter,sum_const,nsmul_eq_mul,
    hit,filter_mem_eq_inter,sub_mul]

lemma hit_bounds (a d h x : ℕ) : 0 ≤ hit a d h x ∧ hit a d h x ≤ d ∧ hit a d h x ≤ h := by
  unfold hit
  refine ⟨by positivity,?_,?_⟩
  · exact_mod_cast (card_le_card inter_subset_right).trans (by rw [Nat.card_Ioc];omega)
  exact_mod_cast (card_le_card inter_subset_left).trans (by rw [Nat.card_Ioc];omega)

lemma hit_miss {x : ℕ} (e : x ≤ a ∨ a+d+h ≤ x) : hit a d h x = 0 := by
  have h0 : Ioc (x-h) x ∩ Ioc a (a+d) = ∅ := by
    ext i
    simp only [mem_inter,mem_Ioc,notMem_empty,iff_false]
    omega
  simp [hit,h0]

lemma hit_full {x : ℕ} (e : a+d ≤ x) (f : x ≤ a+h) : hit a d h x = d := by
  have hh : Ioc a (a+d) ⊆ Ioc (x-h) x := by
    intro i hi
    simp only [mem_Ioc] at hi ⊢
    omega
  simp [hit,inter_eq_right.mpr hh]

end WindowGap
end

noncomputable section
namespace WindowGap
open Finset
open scoped Classical
variable {m n j a d h D N w v r : ℕ} {β t u B C : ℝ} {g : ℕ → ℕ} {z : ℕ → ℝ}


lemma pulse_unit (a d D i : ℕ) (hb : 0 ≤ β) (hu : β ≤ 1) :
    |pulse a d D β i| ≤ 1 := by
  unfold pulse
  rw [abs_le]
  split_ifs <;> constructor <;> linarith

lemma response_zero {x : ℕ} (hb : x ≤ a) (d D h : ℕ) (β : ℝ) :
    response (pulse a d D β) h x = 0 := by
  rw [pulse_eval,hit_miss (.inl hb),hit_miss (.inl (by omega)),sub_self,zero_mul]

lemma prior (ha : N ≤ a) (d D h : ℕ) (β : ℝ) :
    energy (pulse a d D β) N h = 0 := by
  apply sum_eq_zero
  intro x hx
  rw [response_zero (((mem_Ico.mp hx).2.le).trans ha),zero_pow (by decide : 2 ≠ 0)]

lemma envelope (B C : Finset ℕ) (f : ℕ → ℝ) (h0 : 0 ≤ t)
    (hu : ∀ x, (f x)^2 ≤ t) (hz : ∀ x ∉ C, f x=0) :
    (∑ x ∈ B, (f x)^2) ≤ (C.card:ℝ) * t := by
  calc
    _ = ∑ x ∈ B ∩ C, (f x)^2 := by
      refine (sum_subset inter_subset_left ?_).symm
      intro x hx h
      have hn : x ∉ C := fun hh => h (mem_inter.mpr ⟨hx,hh⟩)
      simp [hz x hn]
    _ ≤ ∑ _ ∈ B ∩ C, t := sum_le_sum fun x _ => hu x
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card inter_subset_right)) h0

lemma general_bound (N : ℕ) (β : ℝ) (L : Finset ℕ)
    (hz : ∀ x ∉ L, response (pulse a d D β) h x=0) (hs : L.card ≤ r)
    (hw : d ≤ w ∨ h ≤ w) :
    energy (pulse a d D β) N h ≤ (r:ℝ) * ((w:ℝ)^2 * β^2) := by
  apply le_trans (envelope (t:=(w:ℝ)^2*β^2) _ L _ (by positivity) _ hz)
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (by positivity)
  intro x
  rw [pulse_eval,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  obtain ⟨h1,h2,h3⟩ := hit_bounds a d h x
  obtain ⟨h4,h5,h6⟩ := hit_bounds (a+D) d h x
  apply sq_le_sq.mpr
  rw [abs_of_nonneg (show (0:ℝ) ≤ w by positivity),abs_le]
  rcases hw with h|h
  · have he := Nat.cast_le (α:=ℝ) |>.mpr h
    constructor <;> linarith
  have he := Nat.cast_le (α:=ℝ) |>.mpr h
  constructor <;> linarith

end WindowGap
end

noncomputable section
namespace WindowGap
open Finset
open scoped Classical
variable {m n j a d h D N w v r : ℕ} {β t u B C : ℝ} {g : ℕ → ℕ} {z : ℕ → ℝ}


lemma near (a d D N h : ℕ) (β : ℝ) (hw : d ≤ w ∨ h ≤ w) :
    energy (pulse a d D β) N h ≤ 2*((d:ℝ)+h)*((w:ℝ)^2 * β^2) := by
  have hz : ∀ x ∉ Ioc a (a+d+h) ∪ Ioc (a+D) (a+D+d+h),
      response (pulse a d D β) h x=0 := by
    intro x hx
    simp only [mem_union,mem_Ioc] at hx
    rw [pulse_eval,hit_miss (by omega),hit_miss (by omega),sub_self,zero_mul]
  have hi : (Ioc a (a+d+h) ∪ Ioc (a+D) (a+D+d+h)).card ≤ 2*(d+h) := by
    apply le_trans (card_union_le _ _)
    rw [Nat.card_Ioc,Nat.card_Ioc]
    omega
  exact_mod_cast general_bound N β _ hz hi hw

lemma high (a N h : ℕ) (β : ℝ) (hd : d ≤ D) :
    energy (pulse a d D β) N h ≤ 4*(D:ℝ)*((d:ℝ)^2*β^2) := by
  have hz : ∀ x ∉ Ioc a (a+D+d) ∪ Ioc (a+h) (a+h+D+d),
      response (pulse a d D β) h x=0 := by
    intro x hx
    simp only [mem_union,mem_Ioc] at hx
    by_cases hh : x ≤ a+h ∧ a+D+d ≤ x
    · rw [pulse_eval,hit_full (by omega) hh.1,hit_full hh.2 (by omega),sub_self,zero_mul]
    rw [pulse_eval,hit_miss (by omega),hit_miss (by omega),sub_self,zero_mul]
  have hi : (Ioc a (a+D+d) ∪ Ioc (a+h) (a+h+D+d)).card ≤ 4*D := by
    apply le_trans (card_union_le _ _)
    rw [Nat.card_Ioc,Nat.card_Ioc]
    omega
  exact_mod_cast general_bound N β _ hz hi (Or.inl le_rfl)

lemma low (a d D N h : ℕ) (β : ℝ) :
    energy (pulse a d D β) N h ≤ 4*(d:ℝ)*((h:ℝ)^2*β^2) := by
  rcases le_total h d with h1|h1
  · apply le_trans (near a d D N h β (Or.inr le_rfl))
    exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_le (α:=ℝ) |>.mpr h1])
      (by positivity)
  apply le_trans (near a d D N h β (Or.inl le_rfl))
  have he : (d:ℝ) ≤ h := by exact_mod_cast h1
  have he' : 2*((d:ℝ)+h)*((d:ℝ)^2 * β^2) ≤ 4*h*((d:ℝ)^2*β^2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  apply le_trans he'
  nlinarith [mul_nonneg (sub_nonneg.mpr he)
    (show 0 ≤ (d:ℝ)*h*β^2 by positivity)]

lemma regular (a d D N h : ℕ) (β : ℝ) :
    energy (pulse a d D β) N h ≤ 4*(h:ℝ)*((d:ℝ)^2*β^2) := by
  rcases le_total h d with h1|h1
  · apply le_trans (low a d D N h β)
    have he : (h:ℝ) ≤ d := by exact_mod_cast h1
    nlinarith [mul_nonneg (sub_nonneg.mpr he)
      (show 0 ≤ (d:ℝ)*h*β^2 by positivity)]
  apply le_trans (near a d D N h β (Or.inl le_rfl))
  exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_le (α:=ℝ) |>.mpr h1])
    (by positivity)

end WindowGap
end

noncomputable section
namespace WindowGap
open Finset
open scoped Classical
variable {m n j a d h D N w v r : ℕ} {β t u B C : ℝ} {g : ℕ → ℕ} {z : ℕ → ℝ}


lemma strong (β : ℝ) (hd : 2*d ≤ h) (hD : h ≤ D) (ha : a+D < N) :
    (h:ℝ) / 2 * ((d:ℝ)^2 * β^2) ≤ energy (pulse a d D β) N h := by
  have hf (x) (hx : x ∈ Ioc (a+d) (a+h)) :
      response (pulse a d D β) h x = d * β := by
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hx
    rw [pulse_eval,hit_full hl.le hu,hit_miss (Or.inl (by omega)),sub_zero]
  have hu : Ioc (a+d) (a+h) ⊆ Ico 1 N := by
    intro x hx
    simp only [mem_Ico,mem_Ioc] at hx ⊢
    omega
  unfold energy
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => sq_nonneg _))
  rw [sum_congr rfl (fun x hx => congrArg (fun y : ℝ => y^2) (hf x hx)),
    sum_const,nsmul_eq_mul,mul_pow,Nat.card_Ioc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  exact_mod_cast (show h ≤ (a+h-(a+d))*2 by omega)

lemma root_pos (hm : 0 < m) : 0 < root m := by unfold root;positivity

lemma cube (m : ℕ) : root m ^ 3 = (m:ℝ) := by
  rw [root,←Real.rpow_mul_natCast (by positivity)]
  norm_num

lemma square (m : ℕ) : U m = root m ^ 2 := by
  rw [root,←Real.rpow_mul_natCast (by positivity)]
  norm_num [U]

lemma root_mono (h : m ≤ n) : root m ≤ root n :=
  Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) (by norm_num)
lemma root_large (h : 16 ≤ m) : 1 ≤ root m := by
  unfold root
  exact Real.one_le_rpow (by exact_mod_cast (show 1 ≤ m by omega)) (by norm_num)

lemma cut_mono (h : m ≤ n) : cut m ≤ cut n := by
  unfold cut
  apply Nat.ceil_mono
  rw [square,square]
  have hm : 0 ≤ root m := by unfold root;positivity
  gcongr
  exact root_mono h

end WindowGap
end

noncomputable section
namespace WindowGap
open Finset
open scoped Classical
variable {m n j a d h D N w v r : ℕ} {β t u B C : ℝ} {g : ℕ → ℕ} {z : ℕ → ℝ}


lemma cut_bound (hm : 16 ≤ m) (hn : m ≤ n) : cut n ≤ cut m + 2*(n-m) := by
  unfold cut
  apply Nat.ceil_le.mpr
  have hi := Nat.le_ceil (2 * U m)
  rw [square] at hi
  rw [square,square,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hn]
  have h := root_mono hn
  have hh := root_large hm
  have hd : root m^2 + root m*root n + root n^2 ≥ root m + root n := by
    nlinarith
  linarith [cube m,cube n,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hd)]

lemma root_ceil (hm : 16 ≤ m) : (⌈root m⌉₊:ℝ) ≤ 2*root m := by
  have h := root_large hm
  linarith [Nat.ceil_lt_add_one (show 0 ≤ root m by linarith)]

lemma cut_le (m : ℕ) : (cut m:ℝ) ≤ 2*root m^2+1 := by
  unfold cut
  rw [square]
  exact (Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ 2*root m^2)).le

lemma cut_ge (m : ℕ) : 2*root m^2 ≤ (cut m:ℝ) := by
  rw [←square]
  exact Nat.le_ceil _

lemma exp_large (hr : 64 ≤ r) : 16*(r:ℝ)^4 ≤ 2^r := by
  induction r,hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih =>
    have h : (64:ℝ) ≤ r := by exact_mod_cast hr
    rw [pow_succ (2:ℝ) r,Nat.cast_succ]
    have he : ((r:ℝ)+1)^4 ≤ (11/10*(r:ℝ))^4 := by
      gcongr
      linarith
    linarith [show (0:ℝ) ≤ (r:ℝ)^4 by positivity]

lemma root_exp (hm : 64 ≤ root m) : 16*root m^4 ≤ (2:ℝ)^⌈root m⌉₊ := by
  have hh := Nat.le_ceil (root m)
  refine le_trans ?_ (exp_large (by exact_mod_cast hm.trans hh))
  have h : 0 ≤ root m := by linarith
  gcongr

lemma cut_room (hm : 16 ≤ m) (ht : 64 ≤ root m) (hg : (g m : ℝ) ≤ U m) :
    2*(cut m + g m) + ⌈root m⌉₊ ≤ m := by
  rw [square] at hg
  have hi : 2*((cut m:ℝ) + g m) + ⌈root m⌉₊ ≤ (m:ℝ) := by
    linarith [cube m,cut_le m,root_ceil hm,
      mul_nonneg (show 0 ≤ root m-64 by linarith) (sq_nonneg (root m)),sq_nonneg (root m-1)]
  exact_mod_cast hi

end WindowGap
end

noncomputable section
namespace WindowGap
open Finset
open scoped Classical
variable {m n j a d h D N w v r : ℕ} {β t u B C : ℝ} {g : ℕ → ℕ} {z : ℕ → ℝ}


def ceiling (z : ℕ → ℝ) (C : ℝ) :=
  ∀ m j : ℕ, 16 ≤ m → j ≤ m → A z m j ≤ C*(1+(j:ℝ))^2
def transfer (g : ℕ → ℕ) :=
  ∀ C : ℝ, 1 ≤ C → ∃ B : ℝ, 0 < B ∧ ∀ z : ℕ → ℝ,
    (∀ a : ℕ, 1 ≤ a → |z a| ≤ 1) → ceiling z C → test (R g) z C → test J z B

lemma threshold (hm : 16 ≤ m) (hc : 1 ≤ C)
    (hg : (g m:ℝ) ≤ U m) (hj : j < cut m + g m) (hmj : j ≤ m)
    (hz : ceiling z C) (he : u*m < A z m j) : u ≤ 25*C*root m := by
  have ht := root_large hm
  have hh : (j:ℝ) < (cut m:ℝ)+g m := by exact_mod_cast hj
  rw [square] at hg
  have h1 : 1+(j:ℝ) ≤ 5*root m^2 := by nlinarith [cut_le m]
  have h2 : C*(1+(j:ℝ))^2 ≤ C*(5*root m^2)^2 := by gcongr
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < m by exact_mod_cast (show 0 < m by omega))
  apply le_trans (he.le.trans ((hz _ _ hm hmj).trans h2))
  rw [←cube m]
  exact le_of_eq (by ring)

lemma count_gap (hm : 16 ≤ m) (hc : 1 ≤ C) (hu : 1 ≤ u) (hB : 0 < B)
    (hg : (g m:ℝ) ≤ U m) (hb : (g m:ℝ) ≤ B*root m)
    (hz : ceiling z C) :
    (((J m).filter fun j => u*m < A z m j).card:ℝ) ≤
      (((R g m).filter fun j => u*m < A z m j).card:ℝ) + B*(25*C)^2*((m:ℝ)/u^2) := by
  let D := (J m).filter fun j => u*m < A z m j
  let E := (R g m).filter fun j => u*m < A z m j
  change (D.card:ℝ) ≤ E.card + _
  by_cases hh : D ⊆ E
  · exact le_add_of_le_of_nonneg (Nat.cast_le.mpr (card_le_card hh)) (by positivity)
  have gap (i) (hi : i ∈ D) (hx : i ∉ E) : i ∈ Ico (cut m) (cut m+g m) := by
    obtain ⟨h,h'⟩ := mem_filter.mp hi
    have hk : ¬ (i < cut m ∨ cut m + g m ≤ i) :=
      fun e => hx (mem_filter.mpr ⟨mem_filter.mpr ⟨h,e⟩,h'⟩)
    exact mem_Ico.mpr (by omega)
  have hD : D ⊆ E ∪ Ico (cut m) (cut m+g m) := by
    intro i hi
    exact mem_union.mpr (or_iff_not_imp_left.mpr (gap i hi))
  have hcard := (card_le_card hD).trans (card_union_le _ _)
  rw [Nat.card_Ico,Nat.add_sub_cancel_left] at hcard
  apply le_trans (b:=(E.card:ℝ)+(g m:ℝ)) (by exact_mod_cast hcard)
  apply add_le_add le_rfl
  obtain ⟨i,hi,hx⟩ := not_subset.mp hh
  obtain ⟨h,h'⟩ := mem_filter.mp hi
  have ht := threshold hm hc hg (mem_Ico.mp (gap i hi hx)).2
    (mem_range.mp (mem_filter.mp h).1).le hz h'
  apply le_trans hb
  have hp : 0 ≤ root m := by linarith [root_large hm]
  rw [←mul_div_assoc,le_div_iff₀ (by positivity : (0:ℝ) < u^2)]
  calc
    _ ≤ B*root m*(25*C*root m)^2 := by gcongr
    _ = _ := by rw [←cube m];ring

end WindowGap
end

noncomputable section
namespace WindowGap
open Finset
open scoped Classical
variable {m n j a d h D N w v r : ℕ} {β t u B C : ℝ} {g : ℕ → ℕ} {z : ℕ → ℝ}


def slow (g : ℕ → ℕ) :=
  ∃ D : ℝ, 0 < D ∧ ∀ m : ℕ, 16 ≤ m → (g m:ℝ) ≤ D*root m

theorem forward (hg : ∀ m, 16 ≤ m → (g m:ℝ) ≤ U m) (hb : slow g) : transfer g := by
  obtain ⟨B,hB,hb⟩ := hb
  intro C hc
  refine ⟨C+B*(25*C)^2,by positivity,?_⟩
  intro z _ hz ht m hm u hu
  have hi := count_gap hm hc hu hB (hg m hm) (hb m hm) hz
  have hh := ht m hm u hu
  have hh' : 0 ≤ B*(25*C)^2*Real.sqrt (m/u) := by positivity
  linarith only [hi,hh,hh']

structure Setup (g : ℕ → ℕ) (m w v r a d D : ℕ) (β : ℝ) : Prop where
  base : 16 ≤ m
  big : 64 ≤ root m
  radius : r=⌈root m⌉₊
  left : w=cut m+3*r
  right : v+r=cut m+g m
  width : w < v
  length : v ≤ m
  loc : 2*a=2^m
  small : d=2^(m-v)
  large : D=2^(m-w)
  space : a+D < 2^m
  pos : 0 ≤ β
  bound : β ≤ 1
  norm : (d:ℝ)^2 * β^2 = 4*root m^4 * 2^m

lemma makeSetup (hm : 16 ≤ m) (ht : 64 ≤ root m) (hg : (g m:ℝ) ≤ U m)
    (hw : 4*⌈root m⌉₊ < g m) :
    ∃ w v r a d D β, Setup g m w v r a d D β := by
  let r := ⌈root m⌉₊
  let w := cut m+3*r
  let v := cut m+g m-r
  let a := (2:ℕ)^(m-1)
  let d := (2:ℕ)^(m-v)
  let D := (2:ℕ)^(m-w)
  let β := Real.sqrt (4*root m^4 * 2^m) / d
  have hr : 64 ≤ r := by exact_mod_cast ht.trans (Nat.le_ceil _)
  have h1 := cut_room hm ht hg
  change 2*(cut m+g m)+r ≤ m at h1
  change 4*r < g m at hw
  have h2 : 2*v+r ≤ m := by unfold v;omega
  have h3 : w < v := by unfold w v;omega
  have h4 : 2*a=2^m := by
    rw [show m= (m-1)+1 by omega, pow_succ']
  have hd : 0 < (d:ℝ) := by unfold d;positivity
  have he : 4*root m^4*2^m ≤ (d:ℝ)^2 := by
    calc
      _ ≤ (2:ℝ)^r * 2^m :=
        mul_le_mul_of_nonneg_right (by unfold r;linarith [root_exp ht,show 0 ≤ root m^4 by positivity])
          (by positivity)
      _ ≤ (d:ℝ)^2 := by
        simp only [d,Nat.cast_pow,Nat.cast_ofNat,←pow_add,←pow_mul]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
  refine ⟨w,v,r,a,d,D,β,hm,ht,rfl,rfl,by unfold v;omega,h3,by omega,h4,rfl,rfl,?_,?_,?_,?_⟩
  · have hD : D < a := by
      unfold D a
      have hh : 2 ≤ w := by unfold w;omega
      exact pow_lt_pow_right₀ (by decide) (by omega)
    omega
  · unfold β; positivity
  · exact (div_le_one hd).mpr (Real.sqrt_le_iff.mpr ⟨hd.le,he⟩)
  unfold β
  rw [div_pow,Real.sq_sqrt (by positivity)]
  field_simp

end WindowGap
end

noncomputable section
namespace WindowGap
open Finset
open scoped Classical
variable {m n j a d h D N w v r : ℕ} {β t u B C : ℝ} {g : ℕ → ℕ} {z : ℕ → ℝ}


lemma A_le {k : ℝ} (h : energy z (2^n) (2^(n-j)) ≤ k * ((2:ℝ)^n * 2^(n-j))) :
    A z n j ≤ k := by
  unfold A
  simp only [Nat.cast_pow,Nat.cast_ofNat]
  exact (div_le_iff₀ (by positivity)).mpr h

namespace Setup
variable (s : Setup g m w v r a d D β)
include s

lemma short : d ≤ D := by
  rw [s.small,s.large]
  exact pow_le_pow_right₀ (by decide) (Nat.sub_le_sub_left s.width.le _)

lemma size : 16*root m^4 ≤ (2:ℝ)^r := by rw [s.radius];exact root_exp s.big

lemma vanish (hn : n < m) (j : ℕ) : A (pulse a d D β) n j = 0 := by
  have h : 2^n ≤ a := by
    have he : (2:ℕ)^(n+1) ≤ 2^m := pow_le_pow_right₀ (by decide) hn
    rw [pow_succ',←s.loc] at he
    omega
  rw [A,prior h,zero_div]

lemma size_bound (n j : ℕ) :
    energy (pulse a d D β) (2^n) (2^(n-j)) ≤ 16*root m^4 * (2:ℝ)^m * 2^(n-j) := by
  apply le_trans (regular _ _ _ _ _ _)
  rw [s.norm]
  push_cast
  exact le_of_eq (by ring)

lemma basic (hn : m ≤ n) (j : ℕ) : A (pulse a d D β) n j ≤ 16*root m^4 := by
  apply A_le
  apply le_trans (s.size_bound _ _)
  rw [mul_assoc]
  gcongr
  norm_num

lemma late (hn : m+r ≤ n) (j : ℕ) : A (pulse a d D β) n j ≤ 1 := by
  apply A_le
  apply le_trans (s.size_bound _ _)
  rw [one_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply le_trans (mul_le_mul_of_nonneg_right s.size (by positivity : (0:ℝ) ≤ 2^m))
  rw [←pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

lemma early (hn : m ≤ n) (hj : j < cut n) : A (pulse a d D β) n j ≤ 1 := by
  by_cases ht : m+r ≤ n
  · exact s.late ht _
  apply A_le
  apply le_trans (high _ _ _ β s.short)
  rw [s.norm,s.large,one_mul]
  push_cast
  have hk := cut_bound s.base hn
  have hw := s.left
  have hv := s.width
  have hlen := s.length
  calc
    _ = (2:ℝ)^m * (16*root m^4 * 2^(m-w)) := by ring
    _ ≤ 2^n * ((2:ℝ)^r * 2^(m-w)) :=
      mul_le_mul (pow_le_pow_right₀ (by norm_num) hn)
        (mul_le_mul_of_nonneg_right s.size (by positivity)) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [←pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)

end Setup

end WindowGap
end

noncomputable section
namespace WindowGap
open Finset
open scoped Classical
variable {m n j a d h D N w v r : ℕ} {β t u B C : ℝ} {g : ℕ → ℕ} {z : ℕ → ℝ}


namespace Setup
variable (s : Setup g m w v r a d D β)
include s

lemma tail (hg : Monotone g) (hn : m ≤ n) (hj : cut n + g n ≤ j) (hl : j ≤ n) :
    A (pulse a d D β) n j ≤ 1 := by
  apply A_le
  apply le_trans (low _ _ _ _ _ _)
  rw [one_mul]
  push_cast
  have hd : 0 < (d:ℝ) := by rw [s.small];positivity
  apply le_of_mul_le_mul_left _ hd
  have h1 := cut_mono hn
  have h2 := hg hn
  have h3 := s.right
  have h4 := s.length
  calc
    _ = (4 * ((d:ℝ)^2 * β^2)) * (2:ℝ)^(n-j) * 2^(n-j) := by ring
    _ ≤ _ := by
      rw [s.norm,s.small]
      push_cast
      rw [show 4 * (4 * root m^4 * 2^m) = 16 * root m^4 * 2^m by ring,
        ←mul_assoc ((2:ℝ)^(m-v))]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply le_trans (b:=(2:ℝ)^r * 2^m * 2^(n-j))
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right s.size (by positivity))
          (by positivity)
      rw [←pow_add,←pow_add,←pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

lemma all_bound : ceiling (pulse a d D β) 16 := by
  intro n j _ _
  rcases lt_or_ge n m with hn|hn
  · rw [s.vanish hn]
    positivity
  by_cases hj : j < cut n
  · apply le_trans (s.early hn hj)
    nlinarith [Nat.cast_nonneg (α:=ℝ) j]
  apply le_trans (s.basic hn j)
  have hk : 2*root m^2 ≤ (j:ℝ) := (cut_ge _).trans
    (Nat.cast_le.mpr ((cut_mono hn).trans (by omega)))
  rw [show root m^4 = (root m^2)^2 by ring]
  gcongr
  nlinarith

lemma outside (hg : Monotone g) : test (R g) (pulse a d D β) 16 := by
  intro n hn u hu
  have he : ((R g n).filter fun j => u*n < A (pulse a d D β) n j) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨hR,hA⟩ := mem_filter.mp hj
    obtain ⟨hJ,hc⟩ := mem_filter.mp hR
    have hl := (mem_range.mp (mem_filter.mp hJ).1).le
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hb : 1 ≤ u*n := one_le_mul_of_one_le_of_one_le hu hn'
    have hh := hb.trans_lt hA
    rcases lt_or_ge n m with h|h
    · rw [s.vanish h] at hh
      norm_num at hh
    rcases hc with e|e
    · exact hh.not_ge (s.early h e)
    exact hh.not_ge (s.tail hg h e hl)
  rw [he,card_empty,Nat.cast_zero]
  positivity

end Setup

end WindowGap
end

noncomputable section
namespace WindowGap
open Finset
open scoped Classical
variable {m n j a d h D N w v r : ℕ} {β t u B C : ℝ} {g : ℕ → ℕ} {z : ℕ → ℝ}


namespace Setup
variable (s : Setup g m w v r a d D β)
include s

lemma burst (hj : j ∈ Ico w v) :
    j ∈ (J m).filter fun j => root m * m < A (pulse a d D β) m j := by
  obtain ⟨h1,h2⟩ := mem_Ico.mp hj
  have hv := s.length
  have hw := s.left
  have ht : 0 < root m := by linarith [s.big]
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,?_⟩
  · rw [square]
    have h3 : (cut m:ℝ) ≤ j := by exact_mod_cast (show cut m ≤ j by omega)
    linarith [cut_ge m,sq_nonneg (root m)]
  have hd : 2*d ≤ 2^(m-j) := by
    rw [s.small,←pow_succ']
    exact pow_le_pow_right₀ (by decide) (by omega)
  have hD : 2^(m-j) ≤ D := by
    rw [s.large]
    exact pow_le_pow_right₀ (by decide) (by omega)
  unfold A
  rw [lt_div_iff₀ (by positivity)]
  apply lt_of_lt_of_le _ (strong β hd hD s.space)
  rw [s.norm]
  push_cast
  rw [←cube m]
  have hp : 0 < root m^4 * 2^m * 2^(m-j) := by positivity
  linarith only [hp]

lemma restricted (hb : test J (pulse a d D β) B) :
    (g m:ℝ) ≤ (2*B+8)*root m := by
  have ht := root_large s.base
  have ht' : 0 < root m := by linarith
  have he := hb m s.base (root m) ht
  have hi : Ico w v ⊆ (J m).filter fun j => root m*m < A (pulse a d D β) m j :=
    fun _ hj => s.burst hj
  have hle := le_trans (Nat.cast_le.mpr (card_le_card hi)) he
  rw [Nat.card_Ico,Nat.cast_sub s.width.le] at hle
  have h1 : (m:ℝ)/root m^2 = root m := by rw [←cube m];field_simp
  have h2 : (m:ℝ)/root m = root m^2 := by rw [←cube m];field_simp
  rw [h1,h2,Real.sqrt_sq ht'.le] at hle
  have hl : (w:ℝ) = cut m + 3*(r:ℝ) := by exact_mod_cast s.left
  have hr : (v:ℝ)+r = cut m + (g m:ℝ) := by exact_mod_cast s.right
  have hq : (r:ℝ) ≤ 2*root m := by rw [s.radius];exact root_ceil s.base
  linarith only [hle,hl,hr,hq]

end Setup

theorem converse (hm : Monotone g) (hg : ∀ m, 16 ≤ m → (g m:ℝ) ≤ U m)
    (ht : transfer g) : slow g := by
  obtain ⟨B,hb,hz⟩ := ht 16 (by norm_num)
  refine ⟨2*B+72,by positivity,?_⟩
  intro m hn
  have h := root_large hn
  have hp : 0 < root m := by linarith
  rcases le_or_gt (root m) 64 with he|he
  · apply le_trans (hg m hn)
    rw [square]
    nlinarith
  rcases le_or_gt (g m) (4*⌈root m⌉₊) with hw|hw
  · have hh : (g m:ℝ) ≤ 4*(⌈root m⌉₊:ℝ) := by exact_mod_cast hw
    nlinarith [root_ceil hn]
  obtain ⟨w,v,r,a,d,D,β,s⟩ := makeSetup hn he.le (hg m hn) hw
  have hh := hz (pulse a d D β) (fun i _ => pulse_unit _ _ _ i s.pos s.bound)
    s.all_bound (s.outside hm)
  apply le_trans (s.restricted hh)
  gcongr
  norm_num

end WindowGap
end


theorem Conjectures.TriangleLogSaving.Wg05 : (open scoped Classical in
let U := fun m : ℕ => (m:ℝ)^(2/3:ℝ)
let J := fun m : ℕ => (Finset.range m).filter fun j : ℕ => U m ≤ (j:ℝ)
let A := fun (z : ℕ → ℝ) (m j : ℕ) =>
 let N : ℕ := 2^m
 let h : ℕ := 2^(m-j)
 (∑ x ∈ Finset.Ico 1 N, (∑ a ∈ Finset.Ioc (x-h) x, z a)^2)/((N:ℝ)*h)
let test := fun (H : ℕ → Finset ℕ) (z : ℕ → ℝ) (C : ℝ) =>
 ∀ m : ℕ, 16 ≤ m → ∀ u : ℝ, 1 ≤ u →
  (((H m).filter fun j : ℕ => u*m < A z m j).card:ℝ) ≤ C*((m:ℝ)/u^2+Real.sqrt ((m:ℝ)/u))
∀ g : ℕ → ℕ, Monotone g → (∀ m : ℕ, 16 ≤ m → (g m:ℝ) ≤ U m) →
let R := fun m : ℕ => (J m).filter fun j : ℕ => j < ⌈2*U m⌉₊ ∨ ⌈2*U m⌉₊ + g m ≤ j
((∃ D : ℝ, 0 < D ∧ ∀ m : ℕ, 16 ≤ m → (g m:ℝ) ≤ D*(m:ℝ)^(1/3:ℝ)) ↔
 (∀ C : ℝ, 1 ≤ C → ∃ B : ℝ, 0 < B ∧ ∀ z : ℕ → ℝ,
  (∀ a : ℕ, 1 ≤ a → |z a| ≤ 1) →
  (∀ m j : ℕ, 16 ≤ m → j ≤ m → A z m j ≤ C*(1+(j:ℝ))^2) →
  test R z C → test J z B))) := by
  intro _ _ _ _ g hm hg
  change WindowGap.slow g ↔ WindowGap.transfer g
  exact ⟨WindowGap.forward hg,WindowGap.converse hm hg⟩

