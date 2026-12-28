import Mathlib

open Set Filter Topology MeasureTheory
noncomputable section
namespace Flows
abbrev X (d:ℕ) := Fin d → ℤ
variable {d : ℕ}

noncomputable def rho (x y:X d) := ‖fun i => (x i:ℝ)-(y i:ℝ)‖
open scoped Classical
def cube (x:X d) (n:ℕ) : Finset (X d) :=
  Fintype.piFinset (fun i:Fin d => Finset.Icc (x i-(n:ℤ)) (x i+n))

set_option maxHeartbeats 1200000 in
lemma cardCube (x:X d) (n:ℕ) : (cube x n).card = (2*n+1)^d := by
  unfold cube
  rw [Fintype.card_piFinset]
  have h (i:Fin d) : (Finset.Icc (x i-(n:ℤ)) (x i+n)).card=2*n+1 := by
    rw [Int.card_Icc];omega
  simp only [h,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

set_option maxHeartbeats 1200000 in
lemma self (x:X d) : rho x x=0 := by simp [rho];rfl

set_option maxHeartbeats 1200000 in
lemma flip (x y:X d) : rho x y = rho y x := by
  exact norm_sub_rev (fun i => (x i:ℝ)) (fun i => (y i:ℝ))

set_option maxHeartbeats 1200000 in
lemma tri (x y z:X d) : rho x z ≤ rho x y + rho y z :=
  norm_sub_le_norm_sub_add_norm_sub (fun i => (x i:ℝ)) (fun i => (y i:ℝ)) (fun i => (z i:ℝ))

set_option maxHeartbeats 1200000 in
lemma cover {x y:X d} {n:ℕ} (h:rho y x ≤ (n:ℝ)) : y∈cube x n := by
  apply Fintype.mem_piFinset.mpr
  intro i
  have hi : ‖(y i:ℝ)-x i‖ ≤ (n:ℝ) :=
    (norm_le_pi_norm (fun j => (y j:ℝ)-x j) i).trans h
  rw [Real.norm_eq_abs,abs_le] at hi
  have h1 : -(n:ℤ) ≤ y i - x i := by exact_mod_cast hi.1
  have h2 : y i - x i ≤ (n:ℤ) := by exact_mod_cast hi.2
  rw [Finset.mem_Icc]
  omega

def stepX (x:X d) (i:Fin d) := Function.update x i (x i+1)
set_option maxHeartbeats 1200000 in
lemma unbox {x y:X d} {n:ℕ} (h:y∈cube x n) : rho y x ≤ (n:ℝ) := by
  apply (pi_norm_le_iff_of_nonneg (by positivity : (0:ℝ) ≤ n)).mpr
  intro i
  have ⟨lo,hi⟩ := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp h i)
  rw [Real.norm_eq_abs,abs_le]
  exact_mod_cast (show -(n:ℤ) ≤ y i-x i ∧ y i-x i ≤ n by omega)

set_option maxHeartbeats 1200000 in
lemma oneStep (x:X d) (i:Fin d) : rho (stepX x i) x ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr
  intro j
  by_cases h:j=i
  · subst j;simp [stepX]
  · simp [stepX,h]


abbrev E (d : ℕ) := X d × Fin d
abbrev T (d L : ℕ) := Fin d → ZMod L
abbrev ET (d L : ℕ) := T d L × Fin d
variable {L : ℕ} [NeZero L]

def red (L : ℕ) (x : X d) : T d L := fun j => (x j : ZMod L)
def tip (e : E d) := stepX e.1 e.2
def prev (x : X d) (j : Fin d) := Function.update x j (x j-1)
def nt (e : ET d L) := Function.update e.1 e.2 (e.1 e.2+1)
def pt (x : T d L) (j : Fin d) := Function.update x j (x j-1)
def divX (f : E d → ℝ) (x : X d) := ∑ j,(f (x,j)-f (prev x j,j))
def divT (f : ET d L → ℝ) (x : T d L) := ∑ j,(f (x,j)-f (pt x j,j))
def delta (u v : ZMod L) := ((u.val:ℤ)-(v.val:ℤ)).natAbs
def rhoT (x y : T d L) := ‖fun j => (min (delta (x j) (y j)) (L-delta (x j) (y j)):ℝ)‖
def lift (x : X d) (v : T d L) : X d := fun j => x j + (v j - red L x j).valMinAbs
def liftE (x : X d) (e : ET d L) : E d := (lift x e.1,e.2)
def rr (x : X d) (v : T d L) := 1 + rho (lift x v) x
def rE (x : X d) (e : ET d L) := rr x e.1
def rad (x y : X d) := 1 + rho x y
variable {x y z : X d} {v w : T d L} {A s C₀ C₁ : ℝ}

set_option maxHeartbeats 1200000 in
lemma pos (x y : X d) : 0 ≤ rho x y := norm_nonneg _
set_option maxHeartbeats 1200000 in
lemma radOne (x y : X d) : 1 ≤ rad x y := le_add_of_nonneg_right (pos _ _)
set_option maxHeartbeats 1200000 in
lemma radE (x : X d) (e : ET d L) : 1 ≤ rE x e := radOne _ _
set_option maxHeartbeats 1200000 in
lemma radEp (x : X d) (e : ET d L) : 0 < rE x e := lt_of_lt_of_le zero_lt_one (radE x e)

set_option maxHeartbeats 1200000 in
lemma coord (x y : X d) (j : Fin d) : (↑(x j-y j).natAbs : ℝ) ≤ rho x y := by
  simpa [rho] using (norm_le_pi_norm (fun i => (x i:ℝ)-y i) j)

set_option maxHeartbeats 1200000 in
lemma redLift (x : X d) (v : T d L) : red L (lift x v) = v := by
  funext j
  simp only [red,lift,Int.cast_add,ZMod.coe_valMinAbs]
  abel

set_option maxHeartbeats 1200000 in
lemma unique (h : rho z x < (L:ℝ)/2) (hv : red L z = v) : lift x v = z := by
  subst v
  funext j
  have hc : (z j-x j).natAbs * 2 < L := by
    have h1 := (coord z x j).trans_lt h
    exact_mod_cast (show (↑(z j-x j).natAbs:ℝ)*2 < L by linarith)
  have eq : (red L z j - red L x j).valMinAbs = z j-x j :=
    (ZMod.valMinAbs_spec _ _).mpr ⟨by simp [red],by rw [Set.mem_Ioc];omega⟩
  rw [lift,eq];ring

set_option maxHeartbeats 1200000 in
lemma closeLift (h : rho z x < (L:ℝ)/2) : lift x (red L z) = z := unique h rfl

set_option maxHeartbeats 1200000 in
lemma injLift (x : X d) : Function.Injective (lift (L:=L) x) := by
  intro u v h
  simpa only [redLift] using congrArg (red L) h

set_option maxHeartbeats 1200000 in
lemma injE (x : X d) : Function.Injective (liftE (L:=L) x) := by
  rintro ⟨u,i⟩ ⟨v,j⟩ h
  simp only [liftE, Prod.mk.injEq] at h
  exact Prod.ext (injLift x h.1) h.2

set_option maxHeartbeats 1200000 in
lemma abSmall (z : ℤ) (u : ZMod L) (hu : (z:ZMod L) = u) :
    min u.val (L-u.val) ≤ z.natAbs := by
  by_cases h : z.natAbs * 2 < L
  · rw [← ZMod.valMinAbs_natAbs_eq_min,(ZMod.valMinAbs_spec u z).mpr
      ⟨hu.symm,by rw [Set.mem_Ioc];omega⟩]
  · rw [← ZMod.valMinAbs_natAbs_eq_min]
    have := ZMod.natAbs_valMinAbs_le u
    omega

set_option maxHeartbeats 1200000 in
lemma zDist (a b : ZMod L) (t : ℤ) (h : (t:ZMod L) = a-b) :
    min (delta a b) (L-delta a b) ≤ t.natAbs := by
  rcases le_total b.val a.val with hl|hl
  · have := abSmall t _ h
    rw [ZMod.val_sub hl] at this
    rwa [show delta a b = a.val-b.val by unfold delta;omega]
  · have := abSmall (-t) (b-a) (by rw [Int.cast_neg,h];abel)
    rw [ZMod.val_sub hl,Int.natAbs_neg] at this
    rwa [show delta a b = b.val-a.val by unfold delta;omega]

set_option maxHeartbeats 1200000 in
lemma separate (x y : X d) (e : ET d L) :
    rhoT (red L x) (red L y) ≤ rE x e + rE y e := by
  apply (pi_norm_le_iff_of_nonneg (by have := radEp x e;have := radEp y e; positivity)).mpr
  intro i
  have hδ : delta (red L x i) (red L y i) ≤ L := by
    unfold delta
    have := (red L x i).val_lt
    have := (red L y i).val_lt
    omega
  rw [Real.norm_eq_abs,← Nat.cast_sub hδ,← Nat.cast_min,abs_of_nonneg (Nat.cast_nonneg _)]
  let t := (x i-lift x e.1 i) - (y i-lift y e.1 i)
  have he : (t : ZMod L) = red L x i-red L y i := by
    have h1 := congrFun (redLift x e.1) i
    have h2 := congrFun (redLift y e.1) i
    unfold t
    simp only [Int.cast_sub]
    change red L x i - red L (lift x e.1) i - (red L y i-red L (lift y e.1) i) = _
    rw [h1,h2];abel
  have hu := zDist _ _ _ he
  have ht : t.natAbs ≤ (lift x e.1 i-x i).natAbs + (lift y e.1 i-y i).natAbs := by
    unfold t;omega
  refine (Nat.cast_le.mpr (hu.trans ht)).trans ?_
  rw [Nat.cast_add]
  unfold rE rr
  linarith [coord (lift x e.1) x i,coord (lift y e.1) y i]

variable {ι : Type} {r : ι → ℝ} {M a b t : ℝ}
def growth (r : ι → ℝ) (M a : ℝ) := ∀ U : Finset ι, ∀ t : ℝ, 0 < t →
  (∀ i ∈ U, r i ≤ t) → (U.card : ℝ) ≤ M * t ^ a

def upK (a : ℝ) := 2*(1/2:ℝ)^(1-a)
def dnK (a b : ℝ) := (2:ℝ)^a/(1-(2:ℝ)^(a+b))

set_option maxHeartbeats 1200000 in
lemma upPos (a : ℝ) : 0 < upK a := by unfold upK;positivity

set_option maxHeartbeats 1200000 in
lemma dnPos (h : a+b<0) : 0 < dnK a b := by
  have : (2:ℝ)^(a+b) < 1 := by simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) h
  exact div_pos (by positivity) (by linarith)

set_option maxHeartbeats 1200000 in
lemma upSum (ha : 1 ≤ a) (hp : ∀ i,0 < r i) (hM : 0 ≤ M)
    (hg : growth r M a) (S : Finset ι) (ht : 0 < t) (he : ∀ i ∈ S,r i ≤ t) :
    ∑ i ∈ S, r i ^ (1-a) ≤ M * upK a * t := by
  induction S using Finset.strongInductionOn generalizing t with
  | _ S ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨u,hu,hm⟩ := Finset.exists_max_image S r hS
      have hx := hp u
      let P := fun i => r i ≤ (1/2)*r u
      have hs : S.filter P ⊂ S := Finset.filter_ssubset.mpr ⟨u,hu,by dsimp [P];linarith⟩
      have h1 := ih _ hs (show 0 < (1/2)*r u by positivity) (fun i hi => (Finset.mem_filter.mp hi).2)
      let W := S.filter (fun i => ¬ P i)
      have h2 : ∑ i ∈ W, r i ^ (1-a) ≤ M * (r u)^a * ((1/2)*r u)^(1-a) := by
        have hw := hg W _ hx (fun i hi => hm i (Finset.mem_filter.mp hi).1)
        apply le_trans (Finset.sum_le_card_nsmul _ _ (((1/2)*r u)^(1-a)) (fun i hi =>
          Real.rpow_le_rpow_of_nonpos (by positivity) (not_le.mp (Finset.mem_filter.mp hi).2).le (by linarith)))
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hw (by positivity)
      rw [← Finset.sum_filter_add_sum_filter_not S P]
      refine (add_le_add h1 h2).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (he u hu)
        (mul_nonneg hM (upPos a).le)))
      rw [Real.mul_rpow (by norm_num : (0:ℝ)≤1/2) hx.le]
      have eq : (r u)^a * (r u)^(1-a) = r u := by
        rw [← Real.rpow_add hx,show a+(1-a)=1 by ring,Real.rpow_one]
      unfold upK
      nlinarith only [congrArg (fun z : ℝ => M * (1/2:ℝ)^(1-a)*z) eq]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS,Finset.sum_empty]
      exact mul_nonneg (mul_nonneg hM (upPos a).le) ht.le

set_option maxHeartbeats 1200000 in
lemma dnSum (ha : a+b < 0) (hb : b ≤ 0) (hp : ∀ i,0 < r i) (hM : 0 ≤ M)
    (hg : growth r M a) (S : Finset ι) (ht : 0 < t) (he : ∀ i ∈ S,t ≤ r i) :
    ∑ i ∈ S, r i ^ b ≤ M * dnK a b * t ^ (a+b) := by
  have hd := dnPos ha
  induction S using Finset.strongInductionOn generalizing t with
  | _ S ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨u,hu,hm⟩ := Finset.exists_min_image S r hS
      have hx := hp u
      let P := fun i => 2*r u ≤ r i
      have hs : S.filter P ⊂ S := Finset.filter_ssubset.mpr ⟨u,hu,by dsimp [P];linarith⟩
      have h1 := ih _ hs (show 0 < 2*r u by positivity) (fun i hi => (Finset.mem_filter.mp hi).2)
      let W := S.filter (fun i => ¬ P i)
      have h2 : ∑ i ∈ W, r i ^ b ≤ M * (2*r u)^a * (r u)^b := by
        have hw := hg W (2*r u) (by positivity) (fun i hi => (not_le.mp (Finset.mem_filter.mp hi).2).le)
        apply le_trans (Finset.sum_le_card_nsmul _ _ ((r u)^b) (fun i hi =>
          Real.rpow_le_rpow_of_nonpos hx (hm i (Finset.mem_filter.mp hi).1) hb))
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hw (by positivity)
      rw [← Finset.sum_filter_add_sum_filter_not S P]
      refine (add_le_add h1 h2).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos ht (he u hu) ha.le) (by positivity)))
      have hlt : (2:ℝ)^(a+b)<1 := by
        simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) ha
      have eq : dnK a b * (1-(2:ℝ)^(a+b)) = 2^a := div_mul_cancel₀ _ (by linarith)
      rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hx.le,Real.mul_rpow (by norm_num : (0:ℝ)≤2) hx.le,
        Real.rpow_add hx]
      nlinarith only [congrArg (fun z : ℝ => M * (r u)^a*(r u)^b*z) eq]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS,Finset.sum_empty]
      positivity

def vol (d : ℕ) : ℝ := 3^d * (d+1:ℝ)
def KUp (d : ℕ) := vol d * upK d
def KDn (d : ℕ) := vol d * dnK d (2*(1-(d:ℝ)))
def g (d : ℕ) (r : ℝ) := r^((1:ℝ)-d)
def en (d : ℕ) (s : ℝ) := s^((2:ℝ)-d)
def distE (x y : X d) (e : ET d L) := rad (lift x e.1) y

set_option maxHeartbeats 1200000 in
lemma realHd (hd : 3 ≤ d) : (3:ℝ) ≤ d := by exact_mod_cast hd
set_option maxHeartbeats 1200000 in
lemma volPos (d : ℕ) : 0 < vol d := by unfold vol;positivity
set_option maxHeartbeats 1200000 in
lemma kupPos (d : ℕ) : 0 < KUp d := mul_pos (volPos d) (upPos _)
set_option maxHeartbeats 1200000 in
lemma kdnPos (hd : 3 ≤ d) : 0 < KDn d :=
  mul_pos (volPos d) (dnPos (by linarith [realHd hd]))
set_option maxHeartbeats 1200000 in
lemma gPos (d : ℕ) (hx : 0 < t) : 0 < g d t := by unfold g;positivity
set_option maxHeartbeats 1200000 in
lemma enPos (d : ℕ) (hx : 0 < t) : 0 < en d t := by unfold en;positivity
set_option maxHeartbeats 1200000 in
lemma gMono (hd : 3 ≤ d) {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : g d y ≤ g d x :=
  Real.rpow_le_rpow_of_nonpos hx h (by linarith [realHd hd])
set_option maxHeartbeats 1200000 in
lemma enMono (hd : 3 ≤ d) {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : en d y ≤ en d x :=
  Real.rpow_le_rpow_of_nonpos hx h (by linarith [realHd hd])
set_option maxHeartbeats 1200000 in
lemma enEq (d : ℕ) (ht : 0 < t) : g d t * t = en d t := by
  unfold g en
  rw [← Real.rpow_add_one ht.ne'];ring_nf

set_option maxHeartbeats 1200000 in
lemma coarse (y : X d) (ht : 1 ≤ t) :
    ((cube y ⌊t⌋₊).card : ℝ) ≤ (3:ℝ)^d * t^(d:ℝ) := by
  rw [cardCube,Real.rpow_natCast,← mul_pow]
  push_cast
  exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.floor_le (show 0≤t by linarith)]) _

set_option maxHeartbeats 1200000 in
lemma growX (x : X d) : growth (rad x) (vol d) d := by
  intro U t ht he
  by_cases h : U.Nonempty
  · obtain ⟨y,hy⟩ := h
    have h1 := (radOne x y).trans (he y hy)
    have sub : U ⊆ cube x ⌊t⌋₊ := by
      intro i hi
      apply cover;rw [flip]
      have hu := he i hi
      unfold rad at hu
      linarith [Nat.lt_floor_add_one t]
    refine (Nat.cast_le.mpr (Finset.card_le_card sub)).trans ((coarse x h1).trans ?_)
    unfold vol
    gcongr
    exact le_mul_of_one_le_right (by positivity) (by simp)
  · rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.card_empty,Nat.cast_zero]
    exact mul_nonneg (volPos _).le (by positivity)

set_option maxHeartbeats 1200000 in
lemma distPos (x y : X d) (e : ET d L) : 0 < distE x y e :=
  zero_lt_one.trans_le (radOne _ _)

set_option maxHeartbeats 1200000 in
lemma growE (x y : X d) : growth (distE (L:=L) x y) (vol d) d := by
  intro U t ht he
  by_cases h : U.Nonempty
  · obtain ⟨e,he'⟩ := h
    have h1 := (radOne _ _).trans (show rad (lift x e.1) y ≤ t from he e he')
    let V := cube y ⌊t⌋₊ ×ˢ (Finset.univ : Finset (Fin d))
    have sub : U.image (liftE x) ⊆ V := by
      intro a ha
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
      refine Finset.mem_product.mpr ⟨cover ?_,Finset.mem_univ _⟩
      have hu := he i hi
      unfold distE rad at hu
      change rho (lift x i.1) y ≤ _
      linarith [Nat.lt_floor_add_one t]
    have hw := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ (injE x)] at hw
    unfold V at hw
    rw [Finset.card_product,Finset.card_univ,Fintype.card_fin] at hw
    refine (Nat.cast_le.mpr hw).trans ?_
    rw [Nat.cast_mul,vol,mul_right_comm]
    exact mul_le_mul (coarse y h1) (by linarith) (by positivity) (by positivity)
  · rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.card_empty,Nat.cast_zero]
    exact mul_nonneg (volPos _).le (by positivity)

set_option maxHeartbeats 1200000 in
lemma kup (hd : 3 ≤ d) (hp : ∀ i,0 < r i) (hg : growth r (vol d) d)
    (S : Finset ι) (ht : 0 < t) (he : ∀ i ∈ S,r i ≤ t) :
    ∑ i ∈ S,g d (r i) ≤ KUp d * t :=
  upSum (by linarith [realHd hd] : (1:ℝ) ≤ d) hp (volPos _).le hg S ht he

set_option maxHeartbeats 1200000 in
lemma kdn (hd : 3 ≤ d) (hp : ∀ i,0 < r i) (hg : growth r (vol d) d)
    (S : Finset ι) (ht : 0 < t) (he : ∀ i ∈ S,t ≤ r i) :
    ∑ i ∈ S,g d (r i)^2 ≤ KDn d * en d t := by
  have hs := dnSum (b:=2*(1-(d:ℝ))) (by linarith [realHd hd] : (d:ℝ)+2*(1-(d:ℝ))<0)
    (by linarith [realHd hd]) hp (volPos _).le hg S ht he
  have h (i : ι) : g d (r i)^2 = (r i)^(2*(1-(d:ℝ))) := by
    unfold g
    rw [sq,← Real.rpow_add (hp i),two_mul]
  rw [show (d:ℝ)+2*(1-d) = 2-d by ring] at hs
  simpa only [h,KDn,en] using hs

def md (x : X d) (e : E d) := ‖fun j => ((e.1 j:ℝ)+(tip e j:ℝ))/2-(x j:ℝ)‖
def bump (L : ℕ) (r : ℝ) := max 0 (min 1 (2-10*r/(L:ℝ)))
def cut (L : ℕ) (x : X d) (e : E d) := bump L (md x e)

structure Sc (d L : ℕ) (A s C₀ C₁ : ℝ) : Prop where
  hd : 3 ≤ d
  c0 : 1 ≤ C₀
  c1 : 1 ≤ C₁
  hs : 1 ≤ s
  sa : s ≤ A
  al : 100*(A+1) ≤ (L:ℝ)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {B : Ω → Finset (T d L)}
structure Src (μ : Measure Ω) (B : Ω → Finset (T d L)) (A s C₀ C₁ : ℝ) where
  sc : Sc d L A s C₀ C₁
  x : X d
  q : Ω → X d → ℝ
  K : Ω → X d → E d → ℝ
  Z : Ω → E d → ℝ
  mq : ∀ y, Measurable (fun ω => q ω y)
  mkf : ∀ y e, Measurable (fun ω => K ω y e)
  zsq : ∀ e, Integrable (fun ω => Z ω e^2) μ ∧ (∀ ω,0 ≤ Z ω e) ∧ (∫ ω,Z ω e^2 ∂μ) ≤ C₁
  mass : ∀ ω,(Function.support (q ω)).Finite ∧
    (∀ y,0 ≤ q ω y ∧ q ω y ≤ C₀*s^(-(d:ℝ))) ∧ (∑' y,q ω y) ≤ 1
  good : ∀ ω y, q ω y ≠ 0 → rho y x ≤ A ∧ red L y ∉ B ω ∧
    (∀ z, divX (K ω y) z = if z=y then 1 else 0) ∧
    (∀ e, rho e.1 x ≤ 4*A → |K ω y e| ≤ C₁*g d (rad e.1 y)) ∧
    (∀ e, 4*A < rho e.1 x → |K ω y e| ≤ C₁*Z ω e*g d (rad e.1 x)) ∧
    ∀ e, md x e ≤ (L:ℝ)/4 → red L e.1 ∈ B ω ∨ red L (tip e) ∈ B ω → K ω y e=0

set_option maxHeartbeats 1200000 in
lemma Sc.hA (h : Sc d L A s C₀ C₁) : 1 ≤ A := h.hs.trans h.sa
set_option maxHeartbeats 1200000 in
lemma Sc.spos (h : Sc d L A s C₀ C₁) : 0 < s := zero_lt_one.trans_le h.hs
set_option maxHeartbeats 1200000 in
lemma Sc.apos (h : Sc d L A s C₀ C₁) : 0 < A := zero_lt_one.trans_le h.hA
set_option maxHeartbeats 1200000 in
lemma Sc.lp (h : Sc d L A s C₀ C₁) : 0 < (L:ℝ) := by linarith [h.al,h.hA]
set_option maxHeartbeats 1200000 in
lemma Sc.cpos (h : Sc d L A s C₀ C₁) : 0 < C₁ := zero_lt_one.trans_le h.c1

set_option maxHeartbeats 1200000 in
lemma prevEq (z : X d) (j : Fin d) : stepX (prev z j) j=z := by simp [stepX,prev]
set_option maxHeartbeats 1200000 in
lemma prevNear (z : X d) (j : Fin d) : rho (prev z j) z ≤ 1 := by
  have h := oneStep (prev z j) j
  rw [prevEq, flip] at h
  exact h

set_option maxHeartbeats 1200000 in
lemma mdClose (x : X d) (e : E d) : |md x e - rho e.1 x| ≤ 1 := by
  refine (abs_norm_sub_norm_le (fun j => ((e.1 j:ℝ)+(tip e j:ℝ))/2-(x j:ℝ))
    (fun i => (e.1 i:ℝ)-(x i:ℝ))).trans ?_
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1)).mpr
  intro i
  have hh : ‖(tip e i:ℝ)-e.1 i‖ ≤ 1 :=
    (norm_le_pi_norm (fun j => (tip e j:ℝ)-e.1 j) i).trans (oneStep _ _)
  simp only [Pi.sub_apply,Real.norm_eq_abs,abs_le] at hh ⊢
  constructor <;> linarith

set_option maxHeartbeats 1200000 in
lemma bump01 (L : ℕ) (r : ℝ) : 0 ≤ bump L r ∧ bump L r ≤ 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

set_option maxHeartbeats 1200000 in
lemma bumpOn (hL : 0 < (L:ℝ)) {r : ℝ} (h : 10*r ≤ L) : bump L r=1 := by
  rw [bump,min_eq_left (by have : 10*r/(L:ℝ) ≤ 1 := (div_le_iff₀ hL).mpr (by linarith);linarith),max_eq_right zero_le_one]

set_option maxHeartbeats 1200000 in
lemma bumpOff (hL : 0 < (L:ℝ)) {r : ℝ} (h : bump L r ≠ 0) : 5*r < L := by
  by_contra! hh
  have : 2 ≤ 10*r/(L:ℝ) := (le_div_iff₀ hL).mpr (by linarith)
  exact h (max_eq_left ((min_le_right _ _).trans (by linarith)))

set_option maxHeartbeats 1200000 in
lemma bumpDiff (hL : 0 < (L:ℝ)) {r t : ℝ} (h : |r-t| ≤ 2) :
    |bump L r-bump L t| ≤ 20/(L:ℝ) := by
  have h1 : 10*r/(L:ℝ)-10*t/(L:ℝ) ≤ 20/(L:ℝ) := by
    rw [← sub_div];exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp h).2]) hL.le
  have h2 : 10*t/(L:ℝ)-10*r/(L:ℝ) ≤ 20/(L:ℝ) := by
    rw [← sub_div];exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp h).1]) hL.le
  have : 0 ≤ 20/(L:ℝ) := by positivity
  have h3 {x y c : ℝ} (hc : 0 ≤ c) (he : x-y ≤ c) :
      max 0 (min 1 x) - max 0 (min 1 y) ≤ c := by
    have hy := le_max_right 0 (min 1 y)
    have hz := le_max_left 0 (min 1 y)
    rw [sub_le_iff_le_add,max_le_iff]
    refine ⟨by linarith,?_⟩
    rcases le_total 1 y with h|h
    · rw [min_eq_left h] at hy ⊢;linarith [min_le_left 1 x]
    · rw [min_eq_right h] at hy ⊢;linarith [min_le_right 1 x]
  exact abs_sub_le_iff.mpr ⟨h3 this (by linarith),h3 this (by linarith)⟩

set_option maxHeartbeats 1200000 in
lemma prevStep (z : X d) (j : Fin d) : prev (stepX z j) j = z := by simp [prev,stepX]
set_option maxHeartbeats 1200000 in
lemma redPrev (L : ℕ) (z : X d) (j : Fin d) : red L (prev z j) = pt (red L z) j := by
  ext k;by_cases h:k=j <;> simp [red,prev,pt,h]
set_option maxHeartbeats 1200000 in
lemma redStep (L : ℕ) (e : E d) : red L (tip e) = nt (red L e.1,e.2) := by
  ext k;by_cases h:k=e.2 <;> simp [red,nt,tip,stepX,h]

namespace Src
variable (D : Src μ B A s C₀ C₁)
def nodes (ω : Ω) := (D.mass ω).1.toFinset
def F (ω : Ω) (a : E d) := ∑' y,D.q ω y * D.K ω y a
def J (ω : Ω) (e : ET d L) := ∑' a : E d,
  if red L a.1=e.1 ∧ a.2=e.2 then cut L D.x a * D.F ω a else 0
def lam (ω : Ω) (v : T d L) := ∑' y, if red L y=v then D.q ω y else 0

set_option maxHeartbeats 1200000 in
lemma node {ω : Ω} : y ∈ D.nodes ω ↔ D.q ω y ≠ 0 := (D.mass ω).1.mem_toFinset
set_option maxHeartbeats 1200000 in
lemma weight (ω : Ω) (y : X d) : 0 ≤ D.q ω y := ((D.mass ω).2.1 y).1
set_option maxHeartbeats 1200000 in
lemma massLe (ω : Ω) : ∑ y ∈ D.nodes ω,D.q ω y ≤ 1 := by
  have h := (D.mass ω).2.2
  rwa [tsum_eq_sum (s:=D.nodes ω) (fun y hy => not_ne_iff.mp (mt (D.node.mpr) hy))] at h

set_option maxHeartbeats 1200000 in
lemma Fsum (ω : Ω) (a : E d) : D.F ω a = ∑ y ∈ D.nodes ω,D.q ω y * D.K ω y a :=
  tsum_eq_sum (fun y hy => by rw [not_ne_iff.mp (mt (D.node.mpr) hy),zero_mul])

set_option maxHeartbeats 1200000 in
lemma divF (ω : Ω) (z : X d) : divX (D.F ω) z = D.q ω z := by
  unfold divX
  simp only [D.Fsum,← Finset.sum_sub_distrib,← mul_sub]
  rw [Finset.sum_comm]
  calc
    _ = ∑ y ∈ D.nodes ω, D.q ω y * (if z=y then 1 else 0) := by
      refine Finset.sum_congr rfl (fun y hy => ?_)
      rw [← Finset.mul_sum,← (D.good ω y (D.node.mp hy)).2.2.1 z]
      rfl
    _ = D.q ω z := by
      rw [Finset.sum_eq_single z]
      · simp
      · intro b _ hb;simp [Ne.symm hb]
      · intro hz;simp [not_ne_iff.mp (mt (D.node.mpr) hz)]

set_option maxHeartbeats 1200000 in
lemma lamLift (ω : Ω) (v : T d L) : D.lam ω v = D.q ω (lift D.x v) := by
  unfold lam
  rw [tsum_eq_single (lift D.x v)]
  · simp only [redLift,ite_true]
  intro z hz
  split
  next he =>
    by_contra hh
    exact hz (unique ((D.good ω z hh).1.trans_lt (by linarith [D.sc.hA,D.sc.al])) he).symm
  next => rfl

set_option maxHeartbeats 1200000 in
lemma jLift (ω : Ω) (e : ET d L) :
    D.J ω e = cut L D.x (liftE D.x e) * D.F ω (liftE D.x e) := by
  unfold J
  rw [tsum_eq_single (liftE D.x e)]
  · simp only [liftE,redLift,and_self,ite_true]
  intro a ha
  split
  next h =>
    have hh : cut L D.x a = 0 := by
      by_contra hn
      have hx := bumpOff D.sc.lp hn
      have hc : rho a.1 D.x < (L:ℝ)/2 := by
        linarith [(abs_le.mp (mdClose D.x a)).1,D.sc.hA,D.sc.al]
      exact ha (Prod.ext (unique hc h.1).symm h.2)
    rw [hh,zero_mul]
  next => rfl

set_option maxHeartbeats 1200000 in
lemma jBack (ω : Ω) (v : T d L) (j : Fin d) :
    D.J ω (pt v j,j) = cut L D.x (prev (lift D.x v) j,j) * D.F ω (prev (lift D.x v) j,j) := by
  let z := lift D.x v
  let u := lift D.x (pt v j)
  rw [D.jLift]
  change cut L D.x (u,j) * D.F ω (u,j) = cut L D.x (prev z j,j) * D.F ω (prev z j,j)
  have eq : red L (prev z j) = pt v j := by rw [redPrev,show red L z = v from redLift _ _]
  by_cases hu : u=prev z j
  · rw [hu]
  have hz : cut L D.x (prev z j,j) = 0 := by
    by_contra hn
    have ho := bumpOff D.sc.lp hn
    have hm := (abs_le.mp (mdClose D.x (prev z j,j))).1
    exact hu (unique (by change rho (prev z j,j).1 D.x < _;linarith [D.sc.hA,D.sc.al]) eq)
  have hh : cut L D.x (u,j) = 0 := by
    by_contra hn
    have ho := bumpOff D.sc.lp hn
    have hm := (abs_le.mp (mdClose D.x (u,j))).1
    change -1 ≤ md D.x (u,j) - rho u D.x at hm
    have hu' : red L (stepX u j) = v := by
      have hh : red L u = red L (prev z j) := (redLift _ _).trans eq.symm
      have hh' := redStep L (u,j)
      have hp := redStep L (prev z j,j)
      change red L (stepX u j) = nt (red L u,j) at hh'
      change red L (stepX (prev z j) j) = nt (red L (prev z j),j) at hp
      rw [prevEq,show red L z = v from redLift _ _] at hp
      exact hh'.trans (by rw [hh,← hp])
    have hx : z=stepX u j := unique (by linarith [D.sc.hA,D.sc.al,oneStep u j,tri (stepX u j) u D.x]) hu'
    exact hu (by rw [hx,prevStep])
  rw [hz,hh,zero_mul,zero_mul]

set_option maxHeartbeats 1200000 in
lemma measurableJ (e : ET d L) : Measurable (fun ω => D.J ω e) := by
  simp only [D.jLift,F]
  exact measurable_const.mul (Measurable.tsum (fun i => (D.mq i).mul (D.mkf i _)))

set_option maxHeartbeats 1200000 in
lemma avoids (ω : Ω) (e : ET d L) (h : e.1 ∈ B ω ∨ nt e ∈ B ω) : D.J ω e=0 := by
  rw [D.jLift]
  by_cases hc : cut L D.x (liftE D.x e) = 0
  · rw [hc,zero_mul]
  have ho := bumpOff D.sc.lp hc
  have hx : md D.x (liftE D.x e) ≤ (L:ℝ)/4 := by linarith [D.sc.lp]
  rw [D.Fsum,Finset.sum_eq_zero, mul_zero]
  intro y hy
  rw [(D.good ω y (D.node.mp hy)).2.2.2.2.2 _ hx,mul_zero]
  rw [redStep]
  simpa only [liftE,redLift,Prod.mk.eta] using h

set_option maxHeartbeats 1200000 in
lemma avgAbs (ω : Ω) (a : E d) (f : X d → ℝ) (h : ∀ y ∈ D.nodes ω, |D.K ω y a| ≤ f y) :
    |D.F ω a| ≤ ∑ y ∈ D.nodes ω,D.q ω y * f y := by
  rw [D.Fsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum (fun y hy => ?_)
  rw [abs_mul,abs_of_nonneg (D.weight ω y)]
  exact mul_le_mul_of_nonneg_left (h _ hy) (D.weight _ _)

set_option maxHeartbeats 1200000 in
lemma absJ (ω : Ω) (e : ET d L) : |D.J ω e| ≤ |D.F ω (liftE D.x e)| := by
  rw [D.jLift,abs_mul,cut,abs_of_nonneg (bump01 L _).1]
  exact mul_le_of_le_one_left (abs_nonneg _) (bump01 L _).2

set_option maxHeartbeats 1200000 in
lemma farF (ω : Ω) (a : E d) (hh : 4*A < rho a.1 D.x) :
    |D.F ω a| ≤ C₁*D.Z ω a*g d (rad a.1 D.x) := by
  have hn := (D.zsq a).2.1 ω
  have hp := gPos d (zero_lt_one.trans_le (radOne a.1 D.x))
  have := D.sc.cpos
  refine (D.avgAbs ω a (fun _ => C₁*D.Z ω a*g d (rad a.1 D.x))
    (fun y hy => (D.good ω y (D.node.mp hy)).2.2.2.2.1 a hh)).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left (by positivity) (D.massLe ω)

set_option maxHeartbeats 1200000 in
lemma wei (ω : Ω) (W : Finset (X d)) (hW : W ⊆ D.nodes ω) (f : X d → ℝ) :
    (∑ y ∈ W,D.q ω y * f y)^2 ≤ ∑ y ∈ W,D.q ω y * (f y)^2 := by
  let u := ∑ y ∈ W,D.q ω y * f y
  have m := (Finset.sum_le_sum_of_subset_of_nonneg hW (fun y _ _ => D.weight ω y)).trans (D.massLe ω)
  have h : 0 ≤ ∑ y ∈ W, (D.q ω y * (f y)^2 - 2*u*(D.q ω y * f y) + D.q ω y * u^2) :=
    Finset.sum_nonneg (fun y _ => by nlinarith [mul_nonneg (D.weight ω y) (sq_nonneg (f y-u))])
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul] at h
  change u^2 ≤ _
  change 0 ≤ _ - 2*u*u + _ at h
  nlinarith [mul_le_of_le_one_left (sq_nonneg u) m]

def smooth (d : ℕ) (s t : ℝ) := (if t ≤ s then g d s else g d t)*g d t

set_option maxHeartbeats 1200000 in
lemma smoothPos (d : ℕ) (hs : 0 < s) (ht : 0 < t) : 0 ≤ smooth d s t := by
  unfold smooth
  split <;> exact mul_nonneg (gPos _ (by assumption)).le (gPos _ ht).le

set_option maxHeartbeats 1200000 in
lemma nearF (ω : Ω) (a : E d) (hh : rho a.1 D.x ≤ 4*A) :
    (D.F ω a)^2 ≤ C₁^2 * (2*(C₀*KUp d+1)) *
      ∑ y ∈ D.nodes ω,D.q ω y * smooth d s (rad a.1 y) := by
  let P := fun y => rad a.1 y ≤ s
  let U := (D.nodes ω).filter P
  let V := (D.nodes ω).filter (fun y => ¬ P y)
  let f := fun y => g d (rad a.1 y)
  have fp (y) : 0 < f y := gPos _ (zero_lt_one.trans_le (radOne _ _))
  have hs := D.sc.spos
  have hu := kup D.sc.hd (fun y => zero_lt_one.trans_le (radOne a.1 y)) (growX a.1)
    U hs (fun i hi => (Finset.mem_filter.mp hi).2)
  let p := ∑ y ∈ U,D.q ω y * f y
  let q := ∑ y ∈ V,D.q ω y * f y
  let q2 := ∑ y ∈ V,D.q ω y * (f y)^2
  have hc : 0 ≤ C₀ := zero_le_one.trans D.sc.c0
  have hp : p ≤ C₀*KUp d * g d s := by
    calc
      _ ≤ ∑ y ∈ U,(C₀*s^(-(d:ℝ))) * f y :=
        Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_right ((D.mass ω).2.1 y).2 (fp _).le)
      _ ≤ (C₀*s^(-(d:ℝ))) * (KUp d * s) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hu (by positivity)
      _ = _ := by
        unfold g
        rw [sub_eq_add_neg,Real.rpow_add hs,Real.rpow_one];ring
  have hp0 : 0 ≤ p := Finset.sum_nonneg (fun y _ => mul_nonneg (D.weight ω y) (fp _).le)
  have hq := D.wei ω V (Finset.filter_subset _ _) f
  change q^2 ≤ q2 at hq
  have hw : g d s * p + q2 = ∑ y ∈ D.nodes ω,D.q ω y * smooth d s (rad a.1 y) := by
    rw [← Finset.sum_filter_add_sum_filter_not (D.nodes ω) P]
    unfold p q2
    rw [Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl (fun y hy => ?_)
      rw [smooth,if_pos (show rad a.1 y ≤ s from (Finset.mem_filter.mp hy).2)]
      unfold f;ring
    · refine Finset.sum_congr rfl (fun y hy => ?_)
      rw [smooth,if_neg (show ¬ rad a.1 y ≤ s from (Finset.mem_filter.mp hy).2)]
      unfold f;ring
  have hb : |D.F ω a| ≤ C₁*(p+q) := by
    refine (D.avgAbs ω a (fun y => C₁*f y)
      (fun y hy => (D.good ω y (D.node.mp hy)).2.2.2.1 _ hh)).trans_eq ?_
    unfold p q U V
    rw [Finset.sum_filter_add_sum_filter_not,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun y _ => by ring)
  rw [← hw, mul_assoc]
  have hp2 := mul_le_mul_of_nonneg_right hp hp0
  have hq2 : 0 ≤ q2 := (sq_nonneg q).trans hq
  have ht := mul_nonneg (mul_nonneg hc (kupPos d).le) hq2
  have hk := mul_nonneg (gPos d hs).le hp0
  have hl := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs,mul_pow] at hl
  exact hl.trans (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (p-q)]) (sq_nonneg _))

def kn (d : ℕ) (C₀ C₁ : ℝ) := C₁^2 * (2*(C₀*KUp d+1)) * (KUp d+KDn d)
def energy (d : ℕ) (C₀ C₁ : ℝ) := kn d C₀ C₁ + C₁^3 * KDn d

set_option maxHeartbeats 1200000 in
lemma knPos (hd : 3 ≤ d) (hc : 1 ≤ C₀) (h : 1 ≤ C₁) : 0 < kn d C₀ C₁ := by
  have := kupPos d
  have := kdnPos hd
  have : 0 < C₀ := zero_lt_one.trans_le hc
  have : 0 < C₁ := zero_lt_one.trans_le h
  unfold kn;positivity

set_option maxHeartbeats 1200000 in
lemma energyPos (hd : 3 ≤ d) (hc : 1 ≤ C₀) (h : 1 ≤ C₁) : 0 < energy d C₀ C₁ :=
  (knPos hd hc h).trans_le (le_add_of_nonneg_right (mul_nonneg (pow_nonneg (zero_le_one.trans h) _) (kdnPos hd).le))

set_option maxHeartbeats 1200000 in
lemma smoothSum (hd : 3 ≤ d) (hs : 0 < s) (x y : X d) (S : Finset (ET d L)) :
    ∑ e ∈ S,smooth d s (distE x y e) ≤ (KUp d+KDn d) * en d s := by
  let P := fun e : ET d L => distE x y e ≤ s
  have hu := kup hd (distPos x y) (growE x y) (S.filter P) hs
    (fun i hi => (Finset.mem_filter.mp hi).2)
  have hv := kdn hd (distPos x y) (growE x y) (S.filter (fun e => ¬ P e)) hs
    (fun i hi => (not_le.mp (Finset.mem_filter.mp hi).2).le)
  rw [← Finset.sum_filter_add_sum_filter_not S P,add_mul]
  apply add_le_add
  · calc
      _ = g d s * ∑ e ∈ S.filter P,g d (distE x y e) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun e he => by
          rw [smooth,if_pos (show distE x y e ≤ s from (Finset.mem_filter.mp he).2)])
      _ ≤ g d s * (KUp d*s) := mul_le_mul_of_nonneg_left hu (gPos d hs).le
      _ = _ := by rw [← enEq d hs];ring
  · refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) hv
    intro e he
    rw [smooth,if_neg (show ¬ distE x y e ≤ s from (Finset.mem_filter.mp he).2),sq]

set_option maxHeartbeats 1200000 in
lemma nearTotal (ω : Ω) (S : Finset (ET d L))
    (h : ∀ e ∈ S,rho (lift D.x e.1) D.x ≤ 4*A) :
    ∑ e ∈ S,D.J ω e^2 ≤ kn d C₀ C₁ * en d s := by
  let c := C₁^2 * (2*(C₀*KUp d+1))
  have hp := D.sc.spos
  have hd := D.sc.hd
  have h0 := kupPos d
  have h1 := kdnPos hd
  have h2 := enPos d hp
  have h3 := D.sc.c0
  have h4 : 0 < C₀ := by linarith
  have hc : 0 ≤ c := by unfold c;positivity
  calc
    _ ≤ ∑ e ∈ S,c*∑ y ∈ D.nodes ω, D.q ω y * smooth d s (distE D.x y e) := by
      refine Finset.sum_le_sum (fun e he => ?_)
      have hi := pow_le_pow_left₀ (abs_nonneg _) (D.absJ ω e) 2
      rw [sq_abs,sq_abs] at hi
      exact hi.trans (D.nearF ω _ (h _ he))
    _ ≤ c*((∑ y ∈ D.nodes ω,D.q ω y)*((KUp d+KDn d)*en d s)) := by
      rw [← Finset.mul_sum,Finset.sum_comm,Finset.sum_mul]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun y hy => ?_)) hc
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (smoothSum hd hp D.x y S) (D.weight ω y)
    _ ≤ c*(1*((KUp d+KDn d)*en d s)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (D.massLe ω) (by positivity)) hc
    _ = _ := by rw [one_mul,← mul_assoc];rfl

def amp (e : ET d L) := Real.sqrt (∫ ω,D.J ω e^2 ∂μ)
set_option maxHeartbeats 1200000 in
lemma ampPos (e : ET d L) : 0 ≤ D.amp e := Real.sqrt_nonneg _
set_option maxHeartbeats 1200000 in
lemma ampSq (e : ET d L) : D.amp e^2 = ∫ ω,D.J ω e^2 ∂μ := Real.sq_sqrt (integral_nonneg (fun ω => sq_nonneg _))

set_option maxHeartbeats 1200000 in
lemma farInt (e : ET d L) (h : 4*A < rho (lift D.x e.1) D.x) :
    Integrable (fun ω => D.J ω e^2) μ ∧ D.amp e^2 ≤ C₁^3 * g d (rE D.x e)^2 := by
  let a := liftE D.x e
  let b := C₁^2 * g d (rE D.x e)^2
  have hb : 0 ≤ b := by unfold b;positivity
  have hi := (D.zsq a).1.const_mul b
  have hh (ω : Ω) : D.J ω e^2 ≤ b * D.Z ω a^2 := by
    have hp := pow_le_pow_left₀ (abs_nonneg _) ((D.absJ ω e).trans (D.farF ω a h)) 2
    rw [sq_abs] at hp
    refine hp.trans_eq ?_
    change (C₁ * D.Z ω a * g d (rE D.x e))^2 = _
    unfold b;ring
  have he : Integrable (fun ω => D.J ω e^2) μ :=
    hi.mono' ((D.measurableJ e).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall (fun ω => by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)];exact hh ω))
  refine ⟨he,?_⟩
  rw [D.ampSq]
  refine (integral_mono he hi hh).trans ?_
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (D.zsq a).2.2 hb).trans_eq (by unfold b;ring)

set_option maxHeartbeats 1200000 in
lemma allInt (e : ET d L) : Integrable (fun ω => D.J ω e^2) μ := by
  rcases le_or_gt (rho (lift D.x e.1) D.x) (4*A) with h|h
  · apply (integrable_const (kn d C₀ C₁ * en d s)).mono'
      ((D.measurableJ e).pow_const 2).aestronglyMeasurable
    refine Eventually.of_forall (fun ω => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    simpa using D.nearTotal ω {e} (by simpa using h)
  · exact (D.farInt e h).1

set_option maxHeartbeats 1200000 in
lemma normJ (e : ET d L) : MemLp (fun ω => D.J ω e) 2 μ :=
  (memLp_two_iff_integrable_sq (D.measurableJ e).aestronglyMeasurable).mpr (D.allInt e)

set_option maxHeartbeats 1200000 in
lemma ampTotal (S : Finset (ET d L)) :
    ∑ e ∈ S,D.amp e^2 ≤ energy d C₀ C₁ * en d s := by
  let P := fun e : ET d L => rho (lift D.x e.1) D.x ≤ 4*A
  rw [← Finset.sum_filter_add_sum_filter_not S P,energy,add_mul]
  apply add_le_add
  · simp only [D.ampSq]
    have hi : ∀ e ∈ S.filter P,Integrable (fun ω => D.J ω e^2) μ := fun e _ => D.allInt e
    rw [← integral_finsetSum _ hi]
    refine (integral_mono (integrable_finsetSum _ hi) (integrable_const (kn d C₀ C₁ * en d s))
      (fun ω => D.nearTotal ω _ (fun e he => (Finset.mem_filter.mp he).2))).trans ?_
    simp
  · let W := S.filter (fun e => ¬ P e)
    have hf (e) (h : e ∈ W) : 4*A < rho (lift D.x e.1) D.x := not_le.mp (Finset.mem_filter.mp h).2
    have h1 : ∀ e ∈ W,s ≤ rE D.x e := by
      intro e he
      unfold rE rr
      linarith [hf e he,D.sc.sa,D.sc.hA]
    have hh : growth (rE (L:=L) D.x) (vol d) d := growE D.x D.x
    have hk := kdn D.sc.hd (radEp D.x) hh W D.sc.spos h1
    rw [mul_assoc]
    refine (Finset.sum_le_sum (s:=W) (fun e he => (D.farInt e (hf e he)).2)).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hk (pow_nonneg D.sc.cpos.le _)

set_option maxHeartbeats 1200000 in
lemma energyIntegral :
    Integrable (fun ω => ∑ e,D.J ω e^2) μ ∧
    (∫ ω,∑ e,D.J ω e^2 ∂μ) ≤ energy d C₀ C₁ * en d s := by
  refine ⟨integrable_finsetSum _ (fun e _ => D.allInt e),?_⟩
  rw [integral_finsetSum _ (fun e _ => D.allInt e)]
  simpa only [D.ampSq] using D.ampTotal Finset.univ

def dc (d : ℕ) (C₁ : ℝ) := 20*C₁*(1/20:ℝ)^((1:ℝ)-d)
def db (d L : ℕ) (C₁ : ℝ) := dc d C₁ * (L:ℝ)^(-(d:ℝ))
def dv (d : ℕ) (C₁ : ℝ) := Real.sqrt (4*(d:ℝ)^2 * dc d C₁ ^ 2 * C₁)

def residue (ω : Ω) (v : T d L) := divT (D.J ω) v - D.lam ω v
def err (ω : Ω) (z : X d) (a : E d) :=
  (cut L D.x a - bump L (rho z D.x)) * D.F ω a

set_option maxHeartbeats 1200000 in
lemma errLe (ω : Ω) (z : X d) (a : E d) (h : rho a.1 z ≤ 1) :
    |D.err ω z a| ≤ db d L C₁ * D.Z ω a := by
  have hp := D.sc.lp
  have hc := D.sc.cpos
  have hz := (D.zsq a).2.1 ω
  have hm : |md D.x a - rho z D.x| ≤ 2 := by
    have hh := abs_le.mp (mdClose D.x a)
    have h' := tri z a.1 D.x
    rw [flip z a.1] at h'
    rw [abs_le];constructor <;> linarith [tri a.1 z D.x]
  unfold err cut
  by_cases hs : 10*(rho z D.x+2) ≤ L
  · rw [bumpOn hp (by linarith [(abs_le.mp hm).2]),bumpOn hp (by linarith),sub_self,zero_mul,abs_zero]
    unfold db dc;positivity
  have hb : (L:ℝ)/10-3 < rho a.1 D.x := by
    have h' := tri z a.1 D.x
    rw [flip z a.1] at h'
    linarith
  have hh := D.farF ω a (by linarith [D.sc.al,D.sc.hA])
  have hl := gMono D.sc.hd (by positivity : (0:ℝ)<1/20*(L:ℝ))
    (show 1/20*(L:ℝ) ≤ rad a.1 D.x by unfold rad;linarith [D.sc.al,D.sc.hA])
  rw [abs_mul]
  refine (mul_le_mul (bumpDiff hp hm)
    (hh.trans (mul_le_mul_of_nonneg_left hl (by positivity))) (abs_nonneg _) (by positivity)).trans_eq ?_
  unfold db dc g
  rw [Real.mul_rpow (by norm_num) hp.le,sub_eq_add_neg,Real.rpow_add hp,Real.rpow_one]
  field_simp

set_option maxHeartbeats 1200000 in
lemma residueEq (ω : Ω) (v : T d L) :
    let z := lift D.x v
    D.residue ω v = ∑ j,D.err ω z (z,j) - ∑ j,D.err ω z (prev z j,j) := by
  let z := lift D.x v
  have hb : D.lam ω v = bump L (rho z D.x) * divX (D.F ω) z := by
    rw [D.lamLift,D.divF]
    change D.q ω z = _
    by_cases hz : D.q ω z=0
    · rw [hz,mul_zero]
    rw [bumpOn D.sc.lp (by linarith [(D.good ω z hz).1,D.sc.al,D.sc.hA]),one_mul]
  dsimp only
  unfold residue
  rw [hb,divT,divX,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [D.jLift,D.jBack]
  simp only [liftE,err,z]
  ring

set_option maxHeartbeats 1200000 in
lemma resMeas (v : T d L) : Measurable (fun ω => D.residue ω v) := by
  simp only [residue,D.lamLift,divT]
  exact (Finset.measurable_fun_sum _ (fun j _ => (D.measurableJ _).sub (D.measurableJ _))).sub (D.mq _)

set_option maxHeartbeats 1200000 in
lemma resInt (v : T d L) : Integrable (fun ω => D.residue ω v^2) μ ∧
    (∫ ω,D.residue ω v^2 ∂μ) ≤ 4*(d:ℝ)^2 * db d L C₁ ^ 2 * C₁ := by
  let z := lift D.x v
  let b := db d L C₁
  let W := fun (j : Fin d) (ω : Ω) => D.Z ω (z,j)^2 + D.Z ω (prev z j,j)^2
  have hw (j) : Integrable (W j) μ :=
    (D.zsq _).1.add (D.zsq _).1
  have hl (j) : (∫ ω,W j ω ∂μ) ≤ C₁+C₁ := by
    dsimp only [W]
    rw [integral_add (D.zsq _).1 (D.zsq _).1]
    exact add_le_add (D.zsq _).2.2 (D.zsq _).2.2
  have h (ω) : D.residue ω v^2 ≤ 2*(d:ℝ)*b^2 * ∑ j,W j ω := by
    let u := fun j => D.err ω z (z,j)
    let w := fun j => D.err ω z (prev z j,j)
    have hsq (j) : (u j-w j)^2 ≤ 2*b^2 * W j ω := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (D.errLe ω z (z,j) (by simp [self])) 2
      have h2 := pow_le_pow_left₀ (abs_nonneg _) (D.errLe ω z (prev z j,j) (prevNear z j)) 2
      rw [sq_abs,mul_pow] at h1 h2
      change (u j)^2 ≤ b^2*_ at h1
      change (w j)^2 ≤ b^2*_ at h2
      unfold W
      nlinarith only [h1,h2,sq_nonneg (u j+w j)]
    have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin d => (1:ℝ)) (fun j => u j-w j)
    simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hh
    rw [D.residueEq]
    rw [← Finset.sum_sub_distrib]
    refine (hh.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => hsq j))
      (Nat.cast_nonneg d))).trans_eq ?_
    rw [← Finset.mul_sum];ring
  have hs : Integrable (fun ω => ∑ j,W j ω) μ := integrable_finsetSum _ (fun j _ => hw j)
  have hi := hs.const_mul (2*(d:ℝ)*b^2)
  have hi' : Integrable (fun ω => D.residue ω v ^ 2) μ :=
    hi.mono' ((D.resMeas v).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall (fun ω => by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)];exact h ω))
  refine ⟨hi',(integral_mono hi' hi h).trans ?_⟩
  rw [integral_const_mul, integral_finsetSum _ (fun j _ => hw j)]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => hl j))
    (by positivity : 0 ≤ 2*(d:ℝ)*b^2)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold b;ring

set_option maxHeartbeats 1200000 in
lemma resTotal :
    Real.sqrt (∫ ω,∑ v,D.residue ω v^2 ∂μ) ≤ dv d C₁ * (L:ℝ)^(-(d:ℝ)/2) := by
  have hl := D.sc.lp
  have hc := D.sc.cpos
  rw [integral_finsetSum _ (fun v _ => (D.resInt v).1)]
  refine (Real.sqrt_le_sqrt (Finset.sum_le_sum (s:=Finset.univ) (fun v _ => (D.resInt v).2))).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hcard : Fintype.card (T d L) = L^d := by
    simp [T,Fintype.card_fun,ZMod.card]
  rw [hcard,Nat.cast_pow,db,dv]
  have he : ((L:ℝ)^(-(d:ℝ)/2))^2=(L:ℝ)^(-(d:ℝ)) := by
    rw [sq,← Real.rpow_add hl];ring_nf
  have hr : (L:ℝ)^d * ((L:ℝ)^(-(d:ℝ)))^2 = (L:ℝ)^(-(d:ℝ)) := by
    rw [Real.rpow_neg hl.le,Real.rpow_natCast];field_simp
  rw [← Real.sqrt_sq (by positivity : 0 ≤ (L:ℝ)^(-(d:ℝ)/2)),he,
    ← Real.sqrt_mul (by positivity)]
  congr 1
  calc
    _ = (4*(d:ℝ)^2*dc d C₁^2*C₁) * ((L:ℝ)^d*((L:ℝ)^(-(d:ℝ)))^2) := by ring
    _ = _ := by rw [hr]

end Src

def l2 (μ : Measure Ω) (f : Ω → ℝ) := Real.sqrt (∫ ω,f ω ^2 ∂μ)
set_option maxHeartbeats 1200000 in
lemma l2Sq {f : Ω → ℝ} : l2 μ f ^2 = ∫ ω,f ω^2 ∂μ :=
  Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))

set_option maxHeartbeats 1200000 in
lemma pairBound {f h : Ω → ℝ} (hf : MemLp f 2 μ) (hh : MemLp h 2 μ) :
    (∫ ω,|f ω*h ω| ∂μ) ≤ l2 μ f * l2 μ h := by
  have hp : MemLp (fun ω => |f ω|) (ENNReal.ofReal (2:ℝ)) μ := by simpa only [ENNReal.ofReal_ofNat,Real.norm_eq_abs] using hf.norm
  have hq : MemLp (fun ω => |h ω|) (ENNReal.ofReal (2:ℝ)) μ := by simpa only [ENNReal.ofReal_ofNat,Real.norm_eq_abs] using hh.norm
  have le := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall (fun ω => abs_nonneg (f ω))) (Eventually.of_forall (fun ω => abs_nonneg (h ω))) hp hq
  simpa only [abs_mul,Real.rpow_two,sq_abs,l2,Real.sqrt_eq_rpow] using le

variable {U V : Ω → ι → ℝ}

set_option maxHeartbeats 1200000 in
lemma sumAbsInt (S : Finset ι) (hu : ∀ i,MemLp (fun ω => U ω i) 2 μ)
    (hv : ∀ i,MemLp (fun ω => V ω i) 2 μ) :
    Integrable (fun ω => |∑ i ∈ S,U ω i * V ω i|) μ ∧
    (∫ ω,|∑ i ∈ S,U ω i * V ω i| ∂μ) ≤
      ∑ i ∈ S,l2 μ (fun ω => U ω i) * l2 μ (fun ω => V ω i) := by
  have hi (i) : Integrable (fun ω => U ω i * V ω i) μ := (hu i).integrable_mul (hv i)
  have hm : ∀ i ∈ S,Integrable (fun ω => |U ω i * V ω i|) μ := fun i _ => (hi i).abs
  have hh := (integrable_finsetSum S (fun i _ => hi i)).abs
  refine ⟨hh,(integral_mono hh (integrable_finsetSum S hm)
    (fun ω => Finset.abs_sum_le_sum_abs _ _)).trans ?_⟩
  rw [integral_finsetSum S hm]
  exact Finset.sum_le_sum (fun i _ => pairBound (hu i) (hv i))

set_option maxHeartbeats 1200000 in
lemma sqLp {f : Ω → ℝ} (hf : MemLp f 2 μ) : Integrable (fun ω => f ω^2) μ :=
  (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf

set_option maxHeartbeats 1200000 in
lemma sumCS (S : Finset ι) (hu : ∀ i,MemLp (fun ω => U ω i) 2 μ)
    (hv : ∀ i,MemLp (fun ω => V ω i) 2 μ) :
    (∫ ω,|∑ i ∈ S,U ω i * V ω i| ∂μ) ≤
      Real.sqrt (∫ ω, ∑ i ∈ S,U ω i^2 ∂μ) * Real.sqrt (∫ ω, ∑ i ∈ S,V ω i^2 ∂μ) := by
  refine (sumAbsInt S hu hv).2.trans ((Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans_eq ?_)
  simp only [l2Sq]
  rw [integral_finsetSum _ (fun i _ => sqLp (hu i)),integral_finsetSum _ (fun i _ => sqLp (hv i))]

namespace Src
variable (D H : Src μ B A s C₀ C₁)
def rt (C₁ : ℝ) := Real.sqrt (C₁^3)
def cNear (d : ℕ) (C₀ C₁ : ℝ) := Real.sqrt (vol d * (5:ℝ)^(d:ℝ) * energy d C₀ C₁)
def cb (d : ℕ) (C₀ C₁ : ℝ) := cNear d C₀ C₁ + rt C₁*KUp d
def cHalf (d : ℕ) (C₀ C₁ : ℝ) :=
  cb d C₀ C₁ * (rt C₁*(1/2:ℝ)^((1:ℝ)-d)) + (rt C₁)^2 * KDn d
def pairK (d : ℕ) (C₀ C₁ : ℝ) := 2*cHalf d C₀ C₁

set_option maxHeartbeats 1200000 in
lemma pairKnonneg (hd : 3 ≤ d) (C₀ C₁ : ℝ) : 0 ≤ pairK d C₀ C₁ := by
  have := kupPos d
  have := kdnPos hd
  unfold pairK cHalf cb cNear rt;positivity

set_option maxHeartbeats 1200000 in
lemma farAmp (e : ET d L) (h : 5*A < rE D.x e) :
    D.amp e ≤ rt C₁ * g d (rE D.x e) := by
  have ht : 4*A < rho (lift D.x e.1) D.x := by
    unfold rE rr at h;linarith [D.sc.hA]
  have hh := Real.sqrt_le_sqrt (D.farInt e ht).2
  rw [Real.sqrt_sq (D.ampPos e),Real.sqrt_mul (pow_nonneg D.sc.cpos.le _),
    Real.sqrt_sq (gPos d (radEp _ _)).le] at hh
  exact hh

set_option maxHeartbeats 1200000 in
lemma smallAmp (S : Finset (ET d L)) (h : ∀ e ∈ S, rE D.x e ≤ 5*A) :
    ∑ e ∈ S,D.amp e ≤ cNear d C₀ C₁ * A^((d:ℝ)/2) := by
  have hp := D.sc.apos
  have hh : growth (rE (L:=L) D.x) (vol d) d := growE D.x D.x
  have hv := hh S _ (by positivity) h
  have he := D.ampTotal S
  have hm := enMono D.sc.hd zero_lt_one D.sc.hs
  have hc := energyPos D.sc.hd D.sc.c0 D.sc.c1
  have hs : ∑ e ∈ S,D.amp e^2 ≤ energy d C₀ C₁ :=
    he.trans (mul_le_of_le_one_right hc.le (by simpa only [en,Real.one_rpow] using hm))
  have h1 := Real.sum_mul_le_sqrt_mul_sqrt S (fun _ => (1:ℝ)) D.amp
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at h1
  refine h1.trans ((mul_le_mul (Real.sqrt_le_sqrt hv) (Real.sqrt_le_sqrt hs)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_)
  have hw := volPos d
  rw [← Real.sqrt_mul (by positivity),Real.mul_rpow (by norm_num) hp.le,
    show vol d * ((5:ℝ)^(d:ℝ)*A^(d:ℝ))*energy d C₀ C₁ =
      vol d * (5:ℝ)^(d:ℝ)*energy d C₀ C₁ * A^(d:ℝ) by ring,Real.sqrt_mul (by positivity)]
  unfold cNear
  rw [Real.sqrt_eq_rpow (A^(d:ℝ)),← Real.rpow_mul hp.le];ring_nf

set_option maxHeartbeats 1200000 in
lemma ballAmp (S : Finset (ET d L)) (ht : 0 < t) (h : ∀ e ∈ S,rE D.x e ≤ t) :
    ∑ e ∈ S,D.amp e ≤ cb d C₀ C₁ * (A^((d:ℝ)/2)+t) := by
  let P := fun e : ET d L => rE D.x e ≤ 5*A
  let W := S.filter (fun e => ¬ P e)
  have hh : growth (rE (L:=L) D.x) (vol d) d := growE D.x D.x
  have hu := kup D.sc.hd (radEp D.x) hh W ht (fun i hi => h i (Finset.mem_filter.mp hi).1)
  have hk : ∑ e ∈ W,D.amp e ≤ rt C₁ * (KUp d*t) := by
    refine (Finset.sum_le_sum (s:=W) (fun e he =>
      D.farAmp e (not_le.mp (Finset.mem_filter.mp he).2))).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg _)
  rw [← Finset.sum_filter_add_sum_filter_not S P]
  have hn := D.smallAmp (S.filter P) (fun e he => (Finset.mem_filter.mp he).2)
  refine (add_le_add hn hk).trans ?_
  have ha := D.sc.apos
  have ku := kupPos d
  have ht1 := mul_nonneg (Real.sqrt_nonneg (vol d * (5:ℝ)^(d:ℝ) * energy d C₀ C₁)) ht.le
  have ht2 : 0 ≤ rt C₁ * KUp d * A^((d:ℝ)/2) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) ku.le) (by positivity)
  unfold cb cNear
  nlinarith

def cost (d : ℕ) (A t : ℝ) := en d t + A^((d:ℝ)/2)*g d t
set_option maxHeartbeats 1200000 in
lemma halfAmp (S : Finset (ET d L)) (ht : 12*A < t)
    (hs : ∀ e ∈ S,t ≤ rE D.x e + rE H.x e) (h : ∀ e ∈ S,rE D.x e ≤ rE H.x e) :
    ∑ e ∈ S,D.amp e * H.amp e ≤ cHalf d C₀ C₁ * cost d A t := by
  have ha := D.sc.apos
  have hp : 0 < t := by linarith
  have hd := D.sc.hd
  let P := fun e : ET d L => rE D.x e ≤ t
  let U := S.filter P
  let W := S.filter (fun e => ¬P e)
  have hw (e) (he : e ∈ W) : t ≤ rE D.x e := (not_le.mp (Finset.mem_filter.mp he).2).le
  have hy (e) (he : e ∈ S) : 1/2*t ≤ rE H.x e := by linarith [hs e he,h e he]
  have hy' (e) (he : e ∈ S) := H.farAmp e (by linarith [hy e he])
  have hr : 0 ≤ rt C₁ := Real.sqrt_nonneg _
  have hg := gPos d hp
  have hh : growth (rE (L:=L) D.x) (vol d) d := growE D.x D.x
  have hu := D.ballAmp U hp (fun e he => (Finset.mem_filter.mp he).2)
  have h1 : ∑ e ∈ U,D.amp e * H.amp e ≤
      cb d C₀ C₁ * (rt C₁*(1/2:ℝ)^((1:ℝ)-d))*cost d A t := by
    calc
      _ ≤ ∑ e ∈ U,D.amp e * (rt C₁*g d (1/2*t)) := by
        refine Finset.sum_le_sum (fun e he => mul_le_mul_of_nonneg_left ?_ (D.ampPos _))
        have hv := (Finset.mem_filter.mp he).1
        exact (hy' e hv).trans (mul_le_mul_of_nonneg_left (gMono hd (by positivity) (hy e hv)) hr)
      _ ≤ cb d C₀ C₁ * (A^((d:ℝ)/2)+t)*(rt C₁*g d (1/2*t)) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right hu (mul_nonneg hr (gPos _ (by positivity)).le)
      _ = _ := by
        rw [cost,← enEq d hp]
        unfold g
        rw [Real.mul_rpow (by norm_num : (0:ℝ)≤1/2) hp.le];ring
  have h2 : ∑ e ∈ W,D.amp e * H.amp e ≤ rt C₁^2 * KDn d * cost d A t := by
    calc
      _ ≤ ∑ e ∈ W,rt C₁^2 * g d (rE D.x e)^2 := by
        refine Finset.sum_le_sum (fun e he => ?_)
        have hv := (Finset.mem_filter.mp he).1
        have hm := (hy' e hv).trans (mul_le_mul_of_nonneg_left (gMono hd (radEp _ _) (h e hv)) hr)
        have hj := D.farAmp e (by linarith [hw e he])
        rw [← mul_pow,sq]
        exact mul_le_mul hj hm (H.ampPos _) ((D.ampPos _).trans hj)
      _ ≤ rt C₁^2 * (KDn d*en d t) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (kdn hd (radEp D.x) hh W hp hw) (sq_nonneg _)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity : 0 ≤ A^((d:ℝ)/2)*g d t))
          (mul_nonneg (sq_nonneg _) (kdnPos hd).le)
  rw [← Finset.sum_filter_add_sum_filter_not S P,cHalf,add_mul]
  exact add_le_add h1 h2

set_option maxHeartbeats 1200000 in
lemma crossAmp (ht : 12*A < rhoT (red L D.x) (red L H.x)) :
    ∑ e,D.amp e * H.amp e ≤ pairK d C₀ C₁ * cost d A (rhoT (red L D.x) (red L H.x)) := by
  let P := fun e : ET d L => rE D.x e ≤ rE H.x e
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P,pairK,two_mul,add_mul]
  apply add_le_add
  · exact D.halfAmp H _ ht (fun e _ => separate _ _ e) (fun e he => (Finset.mem_filter.mp he).2)
  · simp_rw [mul_comm (D.amp _) (H.amp _)]
    exact H.halfAmp D _ ht (fun e _ => by rw [add_comm];exact separate _ _ e)
      (fun e he => (not_le.mp (Finset.mem_filter.mp he).2).le)

set_option maxHeartbeats 1200000 in
lemma crossInt (ht : 12*A < rhoT (red L D.x) (red L H.x)) :
    (∫ ω,|∑ e,D.J ω e*H.J ω e| ∂μ) ≤ pairK d C₀ C₁ * cost d A (rhoT (red L D.x) (red L H.x)) :=
  (sumAbsInt Finset.univ D.normJ H.normJ).2.trans (D.crossAmp H ht)

set_option maxHeartbeats 1200000 in
lemma crudeAmp :
    ∑ e,D.amp e * H.amp e ≤ energy d C₀ C₁ := by
  have h1 := (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ D.amp H.amp).trans
    (mul_le_mul (Real.sqrt_le_sqrt (D.ampTotal _)) (Real.sqrt_le_sqrt (H.ampTotal _))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hp := energyPos D.sc.hd D.sc.c0 D.sc.c1
  rw [← sq,Real.sq_sqrt (mul_pos hp (enPos d D.sc.spos)).le] at h1
  exact h1.trans (mul_le_of_le_one_right hp.le
    (by simpa [en] using enMono D.sc.hd zero_lt_one D.sc.hs))

set_option maxHeartbeats 1200000 in
lemma costBound (hd : 3 ≤ d) (ha : 1 ≤ A) (ht : 12*A < t) :
    cost d A t ≤ 4*A*(1+t)^(-1:ℝ) := by
  have h3 := realHd hd
  have hp : 0 < t := by linarith
  have ht' : 1 ≤ t := by linarith
  have hA : 0 < A := by linarith
  have h1 : en d t ≤ t^(-1:ℝ) := Real.rpow_le_rpow_of_exponent_le ht' (by linarith)
  have h2 : A^((d:ℝ)/2)*g d t ≤ A*t^(-1:ℝ) := by
    calc
      _ = A*(A^((d:ℝ)/2-1)*g d t) := by
        rw [← mul_assoc,mul_comm A,← Real.rpow_add_one hA.ne'];ring_nf
      _ ≤ A*(t^((d:ℝ)-2)*g d t) := by
        have hh := Real.rpow_le_rpow hA.le (show A ≤ t by linarith)
          (show 0 ≤ (d:ℝ)/2-1 by linarith)
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (hh.trans (Real.rpow_le_rpow_of_exponent_le ht' (by linarith))) (gPos _ hp).le) hA.le
      _ = _ := by unfold g;rw [← Real.rpow_add hp];ring_nf
  have h3' := h1.trans (le_mul_of_one_le_left (by positivity) ha)
  refine (add_le_add h3' h2).trans ?_
  rw [Real.rpow_neg_one,Real.rpow_neg_one]
  field_simp
  nlinarith

end Src
open Src
def beta : ℝ := 1/100
def pack (d : ℕ) (C₀ C₁ : ℝ) :=
  (13:ℝ)^beta * energy d C₀ C₁ + pairK d C₀ C₁ * 4 * dnK beta (-1)

variable {m : ℕ} (D : Fin m → Src μ B A s C₀ C₁)
def total (ω : Ω) (e : ET d L) := ∑ i,(D i).J ω e
def sep (i j : Fin m) := rhoT (red L (D i).x) (red L (D j).x)
def packing (M : ℝ) := ∀ z : T d L, ∀ r : ℝ,0 ≤ r →
  ((Finset.univ.filter (fun i : Fin m => rhoT (red L (D i).x) z ≤ r)).card:ℝ) ≤ M*(1+r)^beta

set_option maxHeartbeats 1200000 in
lemma growP (h : packing D M) (i : Fin m) :
    growth (fun j => 1 + sep D j i) M beta := by
  intro U t ht hv
  have he (j) : 1 ≤ 1+sep D j i := le_add_of_nonneg_right (norm_nonneg _)
  by_cases hu : U.Nonempty
  · obtain ⟨j,hj⟩ := hu
    have hx := (he j).trans (hv j hj)
    have hb := h (red L (D i).x) (t-1) (by linarith)
    rw [show 1+(t-1)=t by ring] at hb
    refine (Nat.cast_le.mpr (Finset.card_le_card ?_)).trans hb
    intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      change sep D k i ≤ t-1;linarith [hv k hk]⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hu,Finset.card_empty,Nat.cast_zero]
    have hm := h (red L (D i).x) 0 le_rfl
    rw [add_zero,Real.one_rpow,mul_one] at hm
    exact mul_nonneg ((Nat.cast_nonneg _).trans hm) (by positivity)

set_option maxHeartbeats 1200000 in
lemma packOne (hM : 1 ≤ M) (h : packing D M) (i : Fin m) :
    ∑ j, ∑ e, (D j).amp e * (D i).amp e ≤ pack d C₀ C₁ * M * A^beta := by
  have sc := (D i).sc
  let r := fun j => 1+sep D j i
  let P := fun j => sep D j i ≤ 12*A
  let U := Finset.univ.filter P
  let W := Finset.univ.filter (fun j => ¬ P j)
  have h0 := sc.apos
  have hm : 0 < M := by linarith
  have hp (j) : 0 < r j := add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg _)
  have hc := energyPos sc.hd sc.c0 sc.c1
  have hk := pairKnonneg sc.hd C₀ C₁
  have hb : (U.card:ℝ) ≤ M*(13*A)^beta := growP D h i U _ (by positivity)
    (fun j hj => by
      have ht : sep D j i ≤ 12*A := (Finset.mem_filter.mp hj).2
      linarith [sc.hA])
  have h1 : ∑ j ∈ U, ∑ e,(D j).amp e * (D i).amp e ≤
      (13:ℝ)^beta * energy d C₀ C₁ * M * A^beta := by
    refine (Finset.sum_le_card_nsmul _ _ _ (fun j _ => (D j).crudeAmp (D i))).trans ?_
    rw [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hb hc.le).trans_eq (by
      rw [Real.mul_rpow (by norm_num) h0.le];ring)
  have hw (j) (hj : j ∈ W) : 12*A < sep D j i := not_le.mp (Finset.mem_filter.mp hj).2
  have hd := dnSum (show beta+(-1)<0 by unfold beta;norm_num) (by norm_num) hp hm.le
    (growP D h i) W h0 (fun j hj => by unfold r;linarith [hw j hj])
  have h2 : ∑ j ∈ W, ∑ e,(D j).amp e * (D i).amp e ≤
      pairK d C₀ C₁ * 4 * dnK beta (-1) * M * A^beta := by
    calc
      _ ≤ ∑ j ∈ W,pairK d C₀ C₁ * (4*A)*r j ^ (-1:ℝ) := by
        refine Finset.sum_le_sum (fun j hj => ?_)
        rw [mul_assoc (pairK d C₀ C₁)]
        exact ((D j).crossAmp (D i) (hw j hj)).trans
          (mul_le_mul_of_nonneg_left (costBound sc.hd sc.hA (hw j hj)) hk)
      _ ≤ pairK d C₀ C₁ * (4*A)*(M*dnK beta (-1)*A^(beta+(-1))) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hd (by positivity)
      _ = _ := by
        rw [Real.rpow_add h0,Real.rpow_neg_one]
        field_simp
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P,pack,add_mul,add_mul]
  exact add_le_add h1 h2

set_option maxHeartbeats 1200000 in
lemma totalLp (e : ET d L) : MemLp (fun ω => total D ω e) 2 μ :=
  memLp_finsetSum Finset.univ (fun i _ => (D i).normJ e)

set_option maxHeartbeats 1200000 in
lemma packTotal (hM : 1 ≤ M) (h : packing D M) :
    (∫ ω,∑ e,total D ω e^2 ∂μ) ≤ pack d C₀ C₁*M*(m:ℝ)*A^beta := by
  let f := fun (i j : Fin m) (ω : Ω) => |∑ e,(D j).J ω e * (D i).J ω e|
  have hi (i j) : Integrable (f i j) μ :=
    (sumAbsInt Finset.univ (D j).normJ (D i).normJ).1
  have hu (i) : Integrable (fun ω => ∑ j,f i j ω) μ := integrable_finsetSum _ (fun j _ => hi i j)
  have hw : Integrable (fun ω => ∑ i,∑ j,f i j ω) μ := integrable_finsetSum _ (fun i _ => hu i)
  have le (ω : Ω) : ∑ e,total D ω e^2 ≤ ∑ i,∑ j,f i j ω := by
    calc
      _ = ∑ i,∑ j,∑ e,(D j).J ω e * (D i).J ω e := by
        simp only [total,sq,Finset.mul_sum,Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ ≤ _ := Finset.sum_le_sum (fun _ _ => Finset.sum_le_sum (fun _ _ => le_abs_self _))
  refine (integral_mono (integrable_finsetSum _ (fun e _ => sqLp (totalLp D e))) hw le).trans ?_
  rw [integral_finsetSum _ (fun i _ => hu i)]
  have hb (i) : (∫ ω,∑ j,f i j ω ∂μ) ≤ pack d C₀ C₁ * M * A^beta := by
    rw [integral_finsetSum _ (fun j _ => hi i j)]
    exact (Finset.sum_le_sum (fun j _ =>
      (sumAbsInt Finset.univ (D j).normJ (D i).normJ).2)).trans (packOne D hM h i)
  refine (Finset.sum_le_card_nsmul _ _ _ (fun i _ => hb i)).trans_eq ?_
  rw [nsmul_eq_mul,Finset.card_univ,Fintype.card_fin];ring

def grad (B : Ω → Finset (T d L)) (Y : Ω → T d L → ℝ) (ω : Ω) (e : ET d L) :=
  if e.1 ∉ B ω ∧ nt e ∉ B ω then Y ω e.1 - Y ω (nt e) else 0

def dirt (V : Finset (T d L)) (f : T d L → ℝ) :=
  ∑ e : ET d L, if e.1 ∉ V ∧ nt e ∉ V then (f (nt e)-f e.1)^2 else 0

set_option maxHeartbeats 1200000 in
lemma ptNt (v : T d L) (j : Fin d) : pt (nt (v,j)) j=v := by simp [pt,nt]
set_option maxHeartbeats 1200000 in
lemma ntPt (v : T d L) (j : Fin d) : nt (pt v j,j)=v := by simp [pt,nt]
def sh (j : Fin d) : Equiv.Perm (T d L) where
  toFun := fun v => nt (v,j)
  invFun := fun v => pt v j
  left_inv := fun v => ptNt v j
  right_inv := fun v => ntPt v j

set_option maxHeartbeats 1200000 in
lemma parts (f : ET d L → ℝ) (Y : T d L → ℝ) :
    ∑ v,divT f v * Y v = ∑ e,f e * (Y e.1-Y (nt e)) := by
  simp only [divT,Finset.sum_mul,sub_mul,Fintype.sum_prod_type,mul_sub]
  rw [Finset.sum_comm,Finset.sum_comm (f:=fun v j => f (v,j)*Y v-f (v,j)*Y (nt (v,j)))]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib]
  congr 1
  have he := Equiv.sum_comp (sh (L:=L) j) (fun v => f (pt v j,j)*Y v)
  simp only [sh,Equiv.coe_fn_mk,ptNt] at he
  exact he.symm

variable {Y : Ω → T d L → ℝ}

set_option maxHeartbeats 1200000 in
lemma gradSq (B : Ω → Finset (T d L)) (Y : Ω → T d L → ℝ) (ω : Ω) :
    ∑ e,grad B Y ω e^2 = dirt (B ω) (Y ω) := by
  apply Finset.sum_congr rfl
  intro e _
  unfold grad
  split <;> ring

set_option maxHeartbeats 1200000 in
lemma gradLp (hb : ∀ V, MeasurableSet {ω | B ω = V}) (hy : ∀ v,MemLp (fun ω => Y ω v) 2 μ)
    (e : ET d L) : MemLp (fun ω => grad B Y ω e) 2 μ := by
  let P := fun F : Finset (T d L) => e.1 ∉ F ∧ nt e ∉ F
  let S := {ω | P (B ω)}
  have he : S = ⋃ F : Finset (T d L), {ω | B ω = F ∧ P F} := by
    ext ω
    simp [S]
  have hs : MeasurableSet S := by
    rw [he]
    apply MeasurableSet.iUnion
    intro F
    by_cases hf : P F
    · simpa [hf] using hb F
    · simp [hf]
  have hw : (fun ω => grad B Y ω e) = S.indicator (fun ω => Y ω e.1 - Y ω (nt e)) := by
    funext ω
    simp only [Set.indicator,grad,S,P,Set.mem_setOf_eq]
  rw [hw]
  exact MemLp.indicator hs.nullMeasurableSet ((hy e.1).sub (hy (nt e)))

set_option maxHeartbeats 1200000 in
lemma byParts (ω : Ω) (Y : Ω → T d L → ℝ) :
    ∑ v,(∑ i,(D i).lam ω v)*Y ω v =
      ∑ e,total D ω e * grad B Y ω e - ∑ i,∑ v,(D i).residue ω v * Y ω v := by
  have eq (i : Fin m) : ∑ e,(D i).J ω e * grad B Y ω e =
      ∑ v,divT ((D i).J ω) v * Y ω v := by
    rw [parts]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    unfold grad
    split
    · rfl
    next h =>
      rw [(D i).avoids ω e (by tauto),zero_mul,zero_mul]
  simp only [total,Finset.sum_mul]
  rw [Finset.sum_comm,Finset.sum_comm (f:=fun e i => (D i).J ω e * grad B Y ω e),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [eq i,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun v _ => by unfold residue;ring)

set_option maxHeartbeats 1200000 in
lemma dual (hb : ∀ V, MeasurableSet {ω | B ω = V}) (hy : ∀ v,Measurable (fun ω => Y ω v))
    (hi : Integrable (fun ω => ∑ v,Y ω v^2) μ) :
    (∫ ω,|∑ v,(∑ i,(D i).lam ω v)*Y ω v| ∂μ) ≤
    Real.sqrt ((∫ ω,∑ e,total D ω e^2 ∂μ)*(∫ ω,dirt (B ω) (Y ω) ∂μ)) +
      dv d C₁*(m:ℝ)*(L:ℝ)^(-(d:ℝ)/2)*Real.sqrt (∫ ω,∑ v,Y ω v^2 ∂μ) := by
  have hy' (v) : MemLp (fun ω => Y ω v) 2 μ := by
    rw [memLp_two_iff_integrable_sq (hy v).aestronglyMeasurable]
    apply hi.mono' ((hy v).pow_const 2).aestronglyMeasurable
    refine Eventually.of_forall (fun ω => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact Finset.single_le_sum (f:=fun v => Y ω v ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  have he := gradLp hb hy'
  have hr (i) (v) : MemLp (fun ω => (D i).residue ω v) 2 μ :=
    (memLp_two_iff_integrable_sq ((D i).resMeas v).aestronglyMeasurable).mpr ((D i).resInt v).1
  let R := fun (i : Fin m) (ω : Ω) => |∑ v,(D i).residue ω v * Y ω v|
  let F := fun ω => |∑ e,total D ω e * grad B Y ω e|
  have hf : Integrable F μ := (sumAbsInt Finset.univ (totalLp D) he).1
  have hi' (i) : Integrable (R i) μ := (sumAbsInt Finset.univ (hr i) hy').1
  have ht : Integrable (fun ω => ∑ i,R i ω) μ := integrable_finsetSum _ (fun i _ => hi' i)
  have hle (ω) : |∑ v,(∑ i,(D i).lam ω v)*Y ω v| ≤ F ω + ∑ i,R i ω := by
    rw [byParts]
    exact (abs_sub _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
  refine (integral_mono_of_nonneg (Eventually.of_forall (fun ω => abs_nonneg _))
    (hf.add ht) (Eventually.of_forall hle)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hf ht,integral_finsetSum _ (fun i _ => hi' i)]
  apply add_le_add
  · rw [Real.sqrt_mul (integral_nonneg (fun ω => Finset.sum_nonneg (fun _ _ => sq_nonneg _)))]
    simpa only [gradSq] using sumCS Finset.univ (totalLp D) he
  · have ha (i) : (∫ ω,R i ω ∂μ) ≤ dv d C₁*(L:ℝ)^(-(d:ℝ)/2)*Real.sqrt (∫ ω,∑ v,Y ω v^2 ∂μ) :=
      (sumCS Finset.univ (hr i) hy').trans
        (mul_le_mul_of_nonneg_right (D i).resTotal (Real.sqrt_nonneg _))
    refine (Finset.sum_le_card_nsmul _ _ _ (fun i _ => ha i)).trans_eq ?_
    rw [nsmul_eq_mul,Finset.card_univ,Fintype.card_fin];ring
end Flows
open Flows
set_option maxHeartbeats 1200000 in

theorem Conjectures.EdgePublic.TothAdaptiveMultisourceFlowsAndDuality : (by
  classical
  exact (∀ d:ℕ,3 ≤ d → ∀ C₀ C₁:ℝ,1 ≤ C₀ → 1 ≤ C₁ →
 ∃ C A₀:ℝ,0 < C ∧ 1 ≤ A₀ ∧
 ∀ (L m:ℕ) [NeZero L] (A s:ℝ),A₀ ≤ A → 1 ≤ s → s ≤ A → 100*(A+1) ≤ (L:ℝ) →
 let X:=Fin d → ℤ
 let E:=X×Fin d
 let T:=Fin d → ZMod L
 let ET:=T×Fin d
 let ρ:=fun x y:X => ‖fun j => (x j:ℝ)-(y j:ℝ)‖
 let delta:=fun u v:ZMod L => ((u.val:ℤ)-(v.val:ℤ)).natAbs
 let ρT:=fun x y:T => ‖fun j => (min (delta (x j) (y j)) (L-delta (x j) (y j)):ℝ)‖
 let red:=fun x:X => fun j => (x j:ZMod L)
 let edgeTip:=fun e:E => Function.update e.1 e.2 (e.1 e.2+1)
 let prev:=fun (x:X) (j:Fin d) => Function.update x j (x j-1)
 let nt:=fun e:ET => Function.update e.1 e.2 (e.1 e.2+1)
 let pt:=fun (x:T) (j:Fin d) => Function.update x j (x j-1)
 let div:=fun (f:E → ℝ) (x:X) => ∑ j,(f (x,j)-f (prev x j,j))
 let divT:=fun (f:ET → ℝ) (x:T) => ∑ j,(f (x,j)-f (pt x j,j))
 ∀ (Ω:Type) [MeasurableSpace Ω] (μ:MeasureTheory.Measure Ω)
 [MeasureTheory.IsProbabilityMeasure μ] (x:Fin m → X) (B:Ω → Finset T)
 (sourceMass:Ω → Fin m → X → ℝ) (K:Ω → Fin m → X → E → ℝ)
 (Z:Ω → Fin m → E → ℝ),
 (∀ F:Finset T,MeasurableSet {ω | B ω=F}) →
 (∀ i y,Measurable (fun ω => sourceMass ω i y)) →
 (∀ i y e,Measurable (fun ω => K ω i y e)) →
 (∀ i e,MeasureTheory.Integrable (fun ω => Z ω i e^2) μ ∧
   (∀ ω,0 ≤ Z ω i e) ∧ (∫ ω,Z ω i e^2 ∂μ) ≤ C₁) →
 (∀ ω i,(Function.support (sourceMass ω i)).Finite ∧
   (∀ y:X,0 ≤ sourceMass ω i y ∧ sourceMass ω i y ≤ C₀*s^(-(d:ℝ))) ∧ (∑' y:X,sourceMass ω i y) ≤ 1) →
 (∀ ω i y,sourceMass ω i y≠0 → ρ y (x i) ≤ A ∧ red y∉B ω ∧
   (∀ z:X,div (K ω i y) z=if z=y then 1 else 0) ∧
   (∀ e:E,ρ e.1 (x i) ≤ 4*A →
     |K ω i y e| ≤ C₁*(1+ρ e.1 y)^((1:ℝ)-(d:ℝ))) ∧
   (∀ e:E,4*A < ρ e.1 (x i) →
     |K ω i y e| ≤ C₁*Z ω i e*(1+ρ e.1 (x i))^((1:ℝ)-(d:ℝ))) ∧
   ∀ e:E,‖fun j => ((e.1 j:ℝ)+(edgeTip e j:ℝ))/2-(x i j:ℝ)‖ ≤ (L:ℝ)/4 →
     red e.1∈B ω ∨ red (edgeTip e)∈B ω → K ω i y e=0) →
 let cut:=fun (i:Fin m) (e:E) => max 0 (min 1
   (2-10*‖fun j => ((e.1 j:ℝ)+(edgeTip e j:ℝ))/2-(x i j:ℝ)‖/(L:ℝ)))
 let J:=fun (ω:Ω) (i:Fin m) (e:ET) => ∑' a:E,
   if red a.1=e.1 ∧ a.2=e.2 then cut i a*(∑' y:X,sourceMass ω i y*K ω i y a) else 0
 let Λ:=fun (ω:Ω) (i:Fin m) (v:T) => ∑' y:X,if red y=v then sourceMass ω i y else 0
 let total:=fun (ω:Ω) (e:ET) => ∑ i,J ω i e
 let D:=fun (ω:Ω) (Y:T → ℝ) => ∑ e:ET,
   if e.1∉B ω ∧ nt e∉B ω then (Y (nt e)-Y e.1)^2 else 0
 (∀ i:Fin m,
   MeasureTheory.Integrable (fun ω => ∑ e:ET,J ω i e^2) μ ∧
   (∫ ω,∑ e:ET,J ω i e^2 ∂μ) ≤ C*s^((2:ℝ)-(d:ℝ)) ∧
   Real.sqrt (∫ ω,∑ v:T,(divT (J ω i) v-Λ ω i v)^2 ∂μ) ≤ C*(L:ℝ)^(-(d:ℝ)/2)) ∧
 (∀ i j:Fin m,12*A < ρT (red (x i)) (red (x j)) →
   let u:=ρT (red (x i)) (red (x j))
   (∫ ω,|∑ e:ET,J ω i e*J ω j e| ∂μ) ≤ C*(u^((2:ℝ)-(d:ℝ))+A^((d:ℝ)/2)*u^((1:ℝ)-(d:ℝ)))) ∧
 (∀ Y:Ω → T → ℝ,(∀ v:T,Measurable (fun ω => Y ω v)) →
   MeasureTheory.Integrable (fun ω => ∑ v:T,Y ω v^2) μ →
   (∫ ω,|∑ v:T,(∑ i,Λ ω i v)*Y ω v| ∂μ) ≤ Real.sqrt ((∫ ω,∑ e:ET,total ω e^2 ∂μ)*(∫ ω,D ω (Y ω) ∂μ))+
     C*(m:ℝ)*(L:ℝ)^(-(d:ℝ)/2)*Real.sqrt (∫ ω,∑ v:T,Y ω v^2 ∂μ)) ∧
 ∀ M:ℝ,1 ≤ M → Function.Injective (fun i => red (x i)) →
 (∀ z:T,∀ r:ℝ,0 ≤ r →
   ((Finset.univ.filter (fun i:Fin m => ρT (red (x i)) z ≤ r)).card:ℝ) ≤ M*(1+r)^((1:ℝ)/100)) →
 (∫ ω,∑ e:ET,total ω e^2 ∂μ) ≤ C*M*(m:ℝ)*A^((1:ℝ)/100))) := by
  classical
  intro d hd C₀ C₁ h0 h1
  let C := max (max (Src.energy d C₀ C₁) (Src.dv d C₁))
    (max (Src.pairK d C₀ C₁) (pack d C₀ C₁))
  have ce : Src.energy d C₀ C₁ ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have cd : Src.dv d C₁ ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have cp : Src.pairK d C₀ C₁ ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have cm : pack d C₀ C₁ ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨C,1,(Src.energyPos hd h0 h1).trans_le ce,le_rfl,?_⟩
  intro L m _ A s ha hs hsa hl
  let sc : Sc d L A s C₀ C₁ := ⟨hd,h0,h1,hs,hsa,hl⟩
  intro XX EE TT ET' ρ δ ρT red' tip' prev' nt' pt' div' divT'
  intro Ω _ μ _ x B q K Z hb hq hk hz hq' hg
  let D : Fin m → Src μ B A s C₀ C₁ := fun i =>
    ⟨sc,x i,fun ω => q ω i,fun ω => K ω i,fun ω => Z ω i,hq i,hk i,hz i,
      fun ω => hq' ω i,fun ω => hg ω i⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    exact ⟨(D i).energyIntegral.1,(D i).energyIntegral.2.trans
      (mul_le_mul_of_nonneg_right ce (enPos d sc.spos).le),
      (D i).resTotal.trans (mul_le_mul_of_nonneg_right cd (by positivity))⟩
  · intro i j hu
    let t := sep D i j
    have ht : 0 < t := (show 0 < 12*A by linarith).trans hu
    have hcost : 0 ≤ Src.cost d A t := add_nonneg (enPos d ht).le
      (mul_nonneg (by positivity) (gPos d ht).le)
    exact ((D i).crossInt (D j) hu).trans (mul_le_mul_of_nonneg_right cp hcost)
  · intro Y hy hi
    refine (dual D hb hy hi).trans (add_le_add le_rfl ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right cd (Nat.cast_nonneg m)) (by positivity)) (Real.sqrt_nonneg _)
  · intro M hM _ hp
    have : 0 < M := by linarith
    exact (packTotal D hM hp).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right cm this.le) (Nat.cast_nonneg m)) (by positivity))

