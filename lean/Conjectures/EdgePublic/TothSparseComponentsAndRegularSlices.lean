import Mathlib

open Set Filter Topology MeasureTheory
namespace SparseSlice
abbrev X (d:ℕ) := Fin d → ℤ
variable {d : ℕ}

noncomputable def rho (x y:X d) := ‖fun i => (x i:ℝ)-(y i:ℝ)‖
def Reach (B:Finset (X d)) := Relation.ReflTransGen (fun x y => x∈B ∧ y∈B ∧ rho x y ≤ 8)
open scoped Classical
def Sparse (M:ℕ) (F:Finset (X d)) := ∀ z:X d, ∀ r:ℝ, 0 ≤ r →
  ((F.filter (fun w => rho w z ≤ r)).card:ℝ) ≤ (M:ℝ)*(1+r)^((1:ℝ)/100)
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

set_option maxHeartbeats 1200000 in
lemma rev {B:Finset (X d)} {z w:X d} (h:Reach B z w) : Reach B w z := by
  induction h with
  | refl => exact .refl
  | @tail y a h e ih => exact Relation.ReflTransGen.head ⟨e.2.1,e.1,(flip a y).le.trans e.2.2⟩ ih

set_option maxHeartbeats 1200000 in
lemma crossing {B:Finset (X d)} {z w:X d} (h:Reach B z w) {r:ℝ} (hr:0<r) (hw:r ≤ rho w z) :
    ∃ u ∈ B, Reach B z u ∧ r ≤ rho u z ∧ rho u z ≤ r+8 := by
  induction h with
  | refl => rw [self] at hw;linarith
  | @tail y a h e ih =>
    rcases le_total r (rho y z) with hy|hy
    · exact ih hy
    · refine ⟨a,e.2.1,Relation.ReflTransGen.tail h e,hw,?_⟩
      linarith [tri a y z,flip a y,e.2.2]

def radius (b n:ℕ) := 8*b^n

set_option maxHeartbeats 1200000 in
lemma radL {b:ℕ} (hb:100<b) (n:ℕ) : (8:ℝ) ≤ radius b n := by
  exact_mod_cast (show 8 ≤ radius b n from Nat.le_mul_of_pos_right _ (pow_pos (by omega) _))

set_option maxHeartbeats 1200000 in
lemma radiusStep (b n:ℕ) : (radius b (n+1):ℝ) = radius b n*(b:ℝ) := by
  simp [radius,pow_succ,mul_assoc]

set_option maxHeartbeats 1200000 in
lemma monoScale {b M:ℕ} (hb:100<b) (h4:(4:ℝ)<(b:ℝ)^((1:ℝ)/100)) (hm:2 ≤ M)
    (n:ℕ) (r:ℝ) (h:(radius b n:ℝ) ≤ r) :
    ((2^(n+1):ℕ):ℝ) ≤ (M:ℝ)*(1+r)^((1:ℝ)/100) := by
  have hm' : (2:ℝ) ≤ M := by exact_mod_cast hm
  have bp : (0:ℝ) < b := by exact_mod_cast (show (0:ℕ)<b by omega)
  have h1 : (b:ℝ)^n ≤ 1+r := by
    unfold radius at h
    push_cast at h
    linarith [show 0 ≤ (b:ℝ)^n by positivity]
  push_cast
  rw [pow_succ']
  refine mul_le_mul hm' ?_ (by positivity) (by positivity)
  calc
    _ ≤ ((b:ℝ)^((1:ℝ)/100))^n := pow_le_pow_left₀ (by norm_num) (by linarith) n
    _ = ((b:ℝ)^n)^((1:ℝ)/100) := by
      rw [← Real.rpow_mul_natCast bp.le, mul_comm, Real.rpow_natCast_mul bp.le]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) h1 (by norm_num)

def Good (b M n:ℕ) (x:X d) (F:Finset (X d)) :=
  Sparse M F ∧ F.card=2^n ∧ ∀ y∈F,rho y x ≤ radius b n

set_option maxHeartbeats 1200000 in
lemma combine {b M n:ℕ} (hb:100<b) (h4:(4:ℝ)<(b:ℝ)^((1:ℝ)/100)) (hm:2 ≤ M)
    {z u:X d} (lo:4*(radius b n:ℝ) ≤ rho u z) (hi:rho u z ≤ 5*(radius b n:ℝ))
    {F H:Finset (X d)} (hF:Good b M n z F) (hH:Good b M n u H) :
    Good b M (n+1) z (F ∪ H) := by
  obtain ⟨sf,cf,rf⟩ := hF
  obtain ⟨sh,ch,rh⟩ := hH
  have big := radL hb n
  have bp : (100:ℝ) < b := by exact_mod_cast hb
  have dis : Disjoint F H := by
    apply Finset.disjoint_left.mpr
    intro y hy hz
    linarith [rf y hy,rh y hz,tri u y z,flip u y]
  have size : (F ∪ H).card = 2^(n+1) := by
    rw [Finset.card_union_of_disjoint dis,cf,ch,pow_succ];ring
  refine ⟨?_,size,?_⟩
  · intro x r hr
    by_cases small : r < radius b n
    · rw [Finset.filter_union]
      by_cases h : (F.filter (fun y => rho y x ≤ r)).Nonempty
      · obtain ⟨v,hv⟩ := h
        obtain ⟨vf,vx⟩ := Finset.mem_filter.mp hv
        have w : (H.filter (fun y => rho y x ≤ r)) = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro y hy
          obtain ⟨yh,yx⟩ := Finset.mem_filter.mp hy
          linarith [rh y yh,rf v vf,tri u y z,tri y x z,tri x v z,flip u y,flip x v]
        rw [w,Finset.union_empty];exact sf x r hr
      · rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.empty_union];exact sh x r hr
    · apply le_trans _ (monoScale hb h4 hm n r (le_of_not_gt small))
      exact_mod_cast (Finset.card_filter_le (F ∪ H) (fun z => rho z x ≤ r)).trans size.le
  · intro w hw
    rw [radiusStep]
    rcases Finset.mem_union.mp hw with h|h
    · nlinarith [rf w h]
    · nlinarith [rh w h,tri w u z]

noncomputable def merge (S:Finset (X d)) (T:X d → Finset (Finset (X d))) (F:Finset (Finset (X d))) : Finset (Finset (X d)) :=
  S.biUnion fun u => (F ×ˢ T u).image (fun h => h.1 ∪ h.2)

set_option maxHeartbeats 1200000 in
lemma countStep (b d n:ℕ) (hb:100<b) (S:Finset (X d)) (T:X d → Finset (Finset (X d)))
    (F:Finset (Finset (X d)))
    (ct:∀ y,(T y).card*(b^d)^(n+2) ≤ ((b^d)^2)^(2^n))
    (cf:F.card*(b^d)^(n+2) ≤ ((b^d)^2)^(2^n))
    (cs:S.card ≤ (b^d)^(n+1)) :
    (merge S T F).card*(b^d)^(n+1+2)
      ≤ ((b^d)^2)^(2^(n+1)) := by
  unfold merge
  let D := b^d
  let P := (D^2)^(2^n)
  have pd : 0<D := pow_pos (by omega) _
  have w (u) :
      ((F ×ˢ T u).image (fun h => h.1 ∪ h.2)).card * (D^(n+2)*D^(n+2)) ≤ P*P := by
    refine le_trans (Nat.mul_le_mul_right _ Finset.card_image_le) ?_
    rw [Finset.card_product,mul_mul_mul_comm]
    exact Nat.mul_le_mul cf (ct u)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos pd (n+1))
  rw [mul_assoc,show (b^d)^(n+1+2)*D^(n+1)=D^(n+2)*D^(n+2) by
    change D^(n+1+2)*D^(n+1)=_
    rw [← pow_add,← pow_add,show n+1+2+(n+1)=n+2+(n+2) by omega]]
  have sz : ((b^d)^2)^(2^(n+1))=P*P := by rw [pow_succ 2 n, pow_mul _ (2^n) 2, sq]
  rw [sz,mul_comm (P*P)]
  refine le_trans (Nat.mul_le_mul_right _ Finset.card_biUnion_le) ?_
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum (fun u _ => w u)).trans ?_
  rw [Finset.sum_const,smul_eq_mul];exact Nat.mul_le_mul_right (P*P) cs

set_option maxHeartbeats 1200000 in
lemma pack {b M:ℕ} (hb:100<b) (h4:(4:ℝ)<(b:ℝ)^((1:ℝ)/100)) (hm:2 ≤ M) (n:ℕ) (z:X d) :
    ∃ T : Finset (Finset (X d)),
      T.card*(b^d)^(n+2) ≤ ((b^d)^2)^(2^n) ∧
      (∀ F ∈ T, Good b M n z F) ∧
      ∀ (B:Finset (X d)), z ∈ B → ∀ w∈B, Reach B z w → (n=0 ∨ (radius b n:ℝ) ≤ rho w z) →
        ∃ F∈T, F ⊆ B := by
  induction n generalizing z with
  | zero =>
    refine ⟨{{z}},by simp,?_,fun B hz _ _ _ _ => ⟨{z},by simp,Finset.singleton_subset_iff.mpr hz⟩⟩
    intro F hF
    rw [Finset.mem_singleton.mp hF]
    refine ⟨?_,by simp,by simp [self]⟩
    intro x r hr
    have h := Finset.card_filter_le ({z}:Finset (X d)) (fun w => rho w x ≤ r)
    refine le_trans (Nat.cast_le.mpr h) ?_
    rw [Finset.card_singleton,Nat.cast_one]
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast (by omega : 1 ≤ M))
      (Real.one_le_rpow (by linarith) (by norm_num))
  | succ n ih =>
    choose T ct gt inc using ih
    let R := radius b n
    let S := (cube z (5*R)).filter (fun u => 4*(R:ℝ) ≤ rho u z ∧ rho u z ≤ 5*(R:ℝ))
    have sz : S.card ≤ (b^d)^(n+1) := by
      refine (Finset.card_filter_le _ _).trans ?_
      rw [cardCube,← pow_mul,mul_comm d, pow_mul]
      apply Nat.pow_le_pow_left
      unfold R radius
      rw [pow_succ]
      have p : 0 < b^n := pow_pos (by omega) _
      nlinarith
    have cnt := countStep b d n hb S T (T z) ct (ct z) sz
    refine ⟨merge S T (T z),cnt,?_,?_⟩
    · intro F hF
      obtain ⟨u,hu,h⟩ := Finset.mem_biUnion.mp hF
      obtain ⟨⟨A,H⟩,hw,rfl⟩ := Finset.mem_image.mp h
      exact combine hb h4 hm (Finset.mem_filter.mp hu).2.1 (Finset.mem_filter.mp hu).2.2
        (gt _ _ (Finset.mem_product.mp hw).1) (gt _ _ (Finset.mem_product.mp hw).2)
    · intro B hz w hw reach far
      have rp : (8:ℝ) ≤ R := radL hb n
      have bp : (100:ℝ) < b := by exact_mod_cast hb
      have far := far.resolve_left (Nat.succ_ne_zero _)
      rw [radiusStep] at far
      change (R:ℝ)*b ≤ _ at far
      obtain ⟨u,hu,path,lo,hi⟩ := crossing reach (r:=4*(R:ℝ)) (by linarith) (by nlinarith)
      have us : u ∈ S := Finset.mem_filter.mpr ⟨cover (by push_cast;linarith),lo,by linarith⟩
      obtain ⟨A,ha,ia⟩ := inc z B hz u hu path (Or.inr (show (R:ℝ) ≤ rho u z by linarith))
      obtain ⟨H,hh,ih⟩ := inc u B hu z hz (rev path) (Or.inr (show (R:ℝ) ≤ rho z u by rw [flip];linarith))
      exact ⟨A ∪ H,Finset.mem_biUnion.mpr ⟨u,us,Finset.mem_image.mpr
        ⟨(A,H),Finset.mem_product.mpr ⟨ha,hh⟩,rfl⟩⟩, Finset.union_subset ia ih⟩

noncomputable def gam (b:ℕ) := Real.log 2 / Real.log b
noncomputable def rate (b:ℕ) := (((8:ℝ)*b)^gam b)⁻¹
noncomputable def pmax (b d:ℕ) := Real.exp (-1) / (((b^d)^2:ℕ):ℝ)

set_option maxHeartbeats 1200000 in
lemma gamPos {b:ℕ} (hb:100<b) : 0 < gam b :=
  div_pos (Real.log_pos (by norm_num))
    (Real.log_pos (by exact_mod_cast (show 1<b by omega)))

set_option maxHeartbeats 1200000 in
lemma ratePos {b:ℕ} (hb:100<b) : 0 < rate b := by
  have bp : 0 < b := by omega
  unfold rate;positivity

set_option maxHeartbeats 1200000 in
lemma pbound {b:ℕ} (hb:100<b) (d:ℕ) :
    0 < pmax b d ∧ pmax b d < 1 := by
  have bp : 0 < b := by omega
  unfold pmax
  have t : 1 ≤ ((b^d)^2:ℕ) := Nat.succ_le_of_lt (by positivity)
  exact ⟨by positivity,div_lt_one (by positivity) |>.mpr
    ((Real.exp_lt_one_iff.mpr (by norm_num)).trans_le (by exact_mod_cast t))⟩

set_option maxHeartbeats 1200000 in
lemma scale {b:ℕ} (hb:100<b) (h:ℝ) (hh:1 ≤ h) :
    ∃ n:ℕ,(n=0 ∨ (radius b n:ℝ) ≤ h) ∧ rate b*h^gam b ≤ (2:ℝ)^n := by
  have bp : (1:ℝ)<b := by exact_mod_cast (show 1<b by omega)
  have ex : ∃ n:ℕ, h < (radius b (n+1):ℝ) := by
    obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt bp).eventually (eventually_gt_atTop h)).exists
    change h < (b:ℝ)^n at hn
    exact ⟨n,by unfold radius;push_cast;rw [pow_succ];nlinarith⟩
  let n := Nat.find ex
  refine ⟨n,?_,?_⟩
  · by_cases hn:n=0
    · exact Or.inl hn
    have w : ¬h < (radius b (n-1+1):ℝ) := Nat.find_min ex (show n-1 < n by omega)
    rw [Nat.sub_add_cancel (by omega)] at w
    exact Or.inr (le_of_not_gt w)
  · have hle : h < (radius b (n+1):ℝ) := Nat.find_spec ex
    have eq : (b:ℝ)^gam b=2 := by
      rw [Real.rpow_def_of_pos (by linarith)]
      unfold gam
      rw [mul_div_cancel₀ _ (Real.log_pos bp).ne',Real.exp_log (by norm_num)]
    have pos : 0 < (b:ℝ) := by linarith
    unfold rate
    rw [inv_mul_le_iff₀ (by positivity)]
    refine (Real.rpow_le_rpow (by linarith : 0 ≤ h) hle.le (gamPos hb).le).trans_eq ?_
    unfold radius;push_cast
    rw [pow_succ',← mul_assoc,Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast_mul pos.le,mul_comm (n:ℝ),Real.rpow_mul_natCast pos.le,eq]

variable {Ω : Type} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
  (B : Ω → Finset (X d))

def spanEvent (z:X d) (h:ℝ) := {ω | z∈B ω ∧ ∃ w∈B ω,Reach (B ω) z w ∧ h ≤ rho w z}

set_option maxHeartbeats 1200000 in
lemma spans {b M:ℕ} (hb:100<b) (h4:(4:ℝ)<(b:ℝ)^((1:ℝ)/100)) (hm:2 ≤ M)
    {p:ℝ} (hp:0 ≤ p) (hmax:p ≤ pmax b d)
    (hyp:∀ F:Finset (X d),Sparse M F → μ.real {ω | (↑F:Set (X d)) ⊆ (B ω:Set (X d))} ≤ p^F.card)
    (z:X d) (h:ℝ) (hh:1 ≤ h) :
    μ.real (spanEvent B z h) ≤ Real.exp (-rate b*h^gam b) := by
  obtain ⟨n,lo,hi⟩ := scale hb h hh
  obtain ⟨T,ct,gt,inc⟩ := pack hb h4 hm n z
  let event := fun F:Finset (X d) => {ω | (↑F:Set (X d)) ⊆ (B ω:Set (X d))}
  have sub : spanEvent B z h ⊆ ⋃ F∈T,event F := by
    rintro ω ⟨hz,w,hw,path,r⟩
    obtain ⟨F,hf,hb⟩ := inc _ hz w hw path (lo.imp_right (fun e => e.trans r))
    exact Set.mem_iUnion.mpr ⟨F,Set.mem_iUnion.mpr ⟨hf,hb⟩⟩
  have c : (T.card:ℝ) ≤ (((b^d)^2:ℕ):ℝ)^(2^n) := by
    have bp : 0 < b := by omega
    exact_mod_cast le_trans (Nat.le_mul_of_pos_right T.card (by positivity)) ct
  have pm : (((b^d)^2:ℕ):ℝ)*p ≤ Real.exp (-1) := by
    have bp : 0 < b := by omega
    exact (le_div_iff₀' (by positivity)).mp hmax
  refine (measureReal_mono sub (measure_ne_top μ _)).trans ((measureReal_biUnion_finset_le T event).trans ?_)
  calc
    _ ≤ ∑ _F ∈ T,p^(2^n) := by
      refine Finset.sum_le_sum fun F hf => ?_
      rw [← (gt F hf).2.1]
      exact hyp F (gt F hf).1
    _ = (T.card:ℝ)*p^(2^n) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ (((b^d)^2:ℕ):ℝ)^(2^n)*p^(2^n) := mul_le_mul_of_nonneg_right c (by positivity)
    _ ≤ Real.exp (-1)^(2^n) := by rw [← mul_pow];exact pow_le_pow_left₀ (by positivity) pm _
    _ ≤ _ := by rw [← Real.exp_nat_mul,Real.exp_le_exp];push_cast;linarith

def Crowds (B : Ω → Finset (X d)) (m:ℕ) (z:X d) :=
  {ω | 2*d ≤ ((B ω).filter (fun w => rho w z ≤ m)).card}

set_option maxHeartbeats 1200000 in
lemma crowdBound {M m:ℕ} (hm:2*d ≤ M) {p:ℝ} (hp:0 ≤ p)
    (hyp:∀ F:Finset (X d),Sparse M F → μ.real {ω | (↑F:Set (X d)) ⊆ (B ω:Set (X d))} ≤ p^F.card)
    (z:X d) : μ.real (Crowds B m z) ≤ (2:ℝ)^((2*m+1)^d)*p^(2*d) := by
  let F := cube z m
  let T := F.powersetCard (2*d)
  let v := fun Y:Finset (X d) => {ω | (↑Y:Set (X d)) ⊆ (B ω:Set (X d))}
  have sb : Crowds B m z ⊆ ⋃ Y∈T,v Y := by
    intro ω hω
    obtain ⟨Y,sub,card⟩ := Finset.exists_subset_card_eq (show 2*d ≤ ((B ω).filter (fun w => rho w z ≤ m)).card from hω)
    have inc : Y ⊆ F := fun i hi => cover (Finset.mem_filter.mp (sub hi)).2
    have inB : Y ⊆ B ω := fun i hi => (Finset.mem_filter.mp (sub hi)).1
    exact Set.mem_iUnion.mpr ⟨Y, Set.mem_iUnion.mpr ⟨Finset.mem_powersetCard.mpr ⟨inc,card⟩,inB⟩⟩
  have single (Y) (hy:Y∈T) : μ.real (v Y) ≤ p^(2*d) := by
    have card := (Finset.mem_powersetCard.mp hy).2
    rw [← card]
    apply hyp
    intro x r hr
    have le : Y.card ≤ M := card.le.trans hm
    exact (Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans le)).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by linarith) (by norm_num)))
  have sz : T.card ≤ 2^((2*m+1)^d) := by
    have w : T ⊆ F.powerset := fun _ h => Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp h).1
    simpa only [F,Finset.card_powerset,cardCube] using Finset.card_le_card w
  refine (measureReal_mono sb (measure_ne_top μ _)).trans ((measureReal_biUnion_finset_le T v).trans
    ((Finset.sum_le_sum single).trans ?_))
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast sz) (by positivity)

noncomputable def crowdC (d m:ℕ) := (25:ℝ)^d*2^((2*m+1)^d)

def nearEvent (B : Ω → Finset (X d)) (m:ℕ) (x:X d) (A:ℝ) :=
  {ω | ∃ z:X d, rho z x ≤ 11*A ∧ ω ∈ Crowds B m z}

set_option maxHeartbeats 1200000 in
lemma nearBound {M:ℕ} (m:ℕ) (hm:2*d ≤ M) {p:ℝ} (hp:0 ≤ p)
    (hyp:∀ F:Finset (X d),Sparse M F → μ.real {ω | (↑F:Set (X d)) ⊆ (B ω:Set (X d))} ≤ p^F.card)
    (x:X d) (A:ℝ) (ha:1 ≤ A) :
    μ.real (nearEvent B m x A) ≤ crowdC d m*A^d*p^(2*d) := by
  let R := Nat.ceil (11*A)
  have sb : nearEvent B m x A ⊆ ⋃ z∈cube x R,Crowds B m z := by
    rintro ω ⟨z,hz,hw⟩
    exact Set.mem_iUnion.mpr ⟨z,Set.mem_iUnion.mpr ⟨cover (hz.trans (Nat.le_ceil _)),hw⟩⟩
  refine (measureReal_mono sb (measure_ne_top μ _)).trans ((measureReal_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum (fun z _ => crowdBound μ B (m:=m) hm hp hyp z)).trans ?_))
  rw [Finset.sum_const,nsmul_eq_mul,cardCube]
  have bd : (R:ℝ) < 11*A+1 := Nat.ceil_lt_add_one (by linarith)
  push_cast
  calc
    _ ≤ (25*A)^d * ((2:ℝ)^((2*m+1)^d)*p^(2*d)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
    _ = _ := by unfold crowdC;rw [mul_pow];ring

noncomputable def frac (d:ℕ) : ℝ := 1/(100*(d:ℝ))
noncomputable def expo (d b:ℕ) := frac d * gam b
noncomputable def rest (d b n:ℕ) :=
  ((2*(n:ℝ)+3)^d)*Real.exp (-(rate b/2)*((n:ℝ)+1)^expo d b)

set_option maxHeartbeats 1200000 in
lemma expoPos {b:ℕ} (hd:3 ≤ d) (hb:100<b) : 0<expo d b := by
  have p : (0:ℝ) < d := by exact_mod_cast (show 0<d by omega)
  exact mul_pos (show 0 < frac d by unfold frac; positivity) (gamPos hb)

set_option maxHeartbeats 1200000 in
lemma sumRest {b:ℕ} (hd:3 ≤ d) (hb:100<b) : Summable (rest d b) := by
  have hp := expoPos hd hb
  have hq := ratePos hb
  have lim : Tendsto (fun n:ℕ => ((n:ℝ)+1)^expo d b) atTop atTop :=
    (tendsto_rpow_atTop hp).comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  obtain ⟨K,hk⟩ := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    (((d+2:ℕ):ℝ)/expo d b) (rate b/2) (by positivity)).comp lim).bddAbove_range
  have sup (n:ℕ) : ((n:ℝ)+1)^(d+2)*Real.exp (-(rate b/2)*((n:ℝ)+1)^expo d b) ≤ K := by
    have w := hk (Set.mem_range_self n)
    simp only [Function.comp_apply] at w
    rw [← Real.rpow_mul (by positivity),mul_div_cancel₀ _ hp.ne',Real.rpow_natCast] at w
    exact w
  have summ : Summable (fun n:ℕ => 1/((n:ℝ)+1)^2) := by
    simpa using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1<2))
  apply Summable.of_nonneg_of_le (fun n => show 0≤rest d b n from by unfold rest;positivity) _
    (summ.mul_left ((3:ℝ)^d*K))
  intro n
  unfold rest
  simp only [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity : (0:ℝ)<((n:ℝ)+1)^2)]
  have h := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 2*n+3)
    (by linarith [Nat.cast_nonneg (α:=ℝ) n] : 2*(n:ℝ)+3 ≤ 3*(n+1)) d
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)
    (by positivity)) ?_
  rw [mul_pow]
  convert mul_le_mul_of_nonneg_left (sup n) (by positivity : (0:ℝ) ≤ 3^d) using 1
  rw [pow_add];ring

set_option maxHeartbeats 1200000 in
lemma unionBound (S:ℕ → Set Ω) (f:ℕ → ℝ) (fn:∀ n,0 ≤ f n) (fs:Summable f)
    (le:∀ n,μ.real (S n) ≤ f n) : μ.real (⋃ n,S n) ≤ ∑' n,f n := by
  have w : μ (⋃ n,S n) ≤ ENNReal.ofReal (∑' n,f n) := by
    rw [ENNReal.ofReal_tsum_of_nonneg fn fs]
    exact (measure_iUnion_le S).trans (ENNReal.tsum_le_tsum (fun n =>
      (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (fn n)).mpr (le n)))
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
    (tsum_nonneg fn)).mp w

def farEvent (B : Ω → Finset (X d)) (x:X d) (A:ℝ) := {ω | ∃ z∈B ω,10*A < rho z x ∧
   ∃ w∈B ω,Reach (B ω) z w ∧ (1+rho z x)^frac d < rho w z}

set_option maxHeartbeats 1200000 in
lemma farBound {b:ℕ} (hd:3 ≤ d) (hb:100<b)
    (h:∀ z:X d,∀ u:ℝ,1 ≤ u → μ.real (spanEvent B z u) ≤ Real.exp (-rate b*u^gam b))
    (x:X d) (A:ℝ) (ha:1 ≤ A) :
    μ.real (farEvent B x A) ≤ (∑' n, rest d b n)*Real.exp (-(rate b/2)*A^expo d b) := by
  let t := fun n:ℕ => ((n:ℝ)+1)^frac d
  let S := fun n:ℕ => if A ≤ (n:ℝ)+1 then ⋃ z∈cube x (n+1),spanEvent B z (t n) else ∅
  have hp := expoPos hd hb
  have hq := ratePos hb
  have hf : 0 ≤ frac d := by unfold frac;positivity
  have coverS : farEvent B x A ⊆ ⋃ n,S n := by
    rintro ω ⟨z,hz,gt,w,hw,path,far⟩
    let n := Nat.floor (rho z x)
    have rp : 0 ≤ rho z x := norm_nonneg _
    have l : (n:ℝ) ≤ rho z x := Nat.floor_le rp
    have u : rho z x < (n:ℝ)+1 := Nat.lt_floor_add_one _
    have cx : z∈cube x (n+1) := cover (by push_cast;exact u.le)
    refine Set.mem_iUnion.mpr ⟨n,?_⟩
    unfold S
    rw [if_pos (by linarith : A ≤ (n:ℝ)+1)]
    refine Set.mem_iUnion.mpr ⟨z, Set.mem_iUnion.mpr ⟨cx,hz,w,hw,path,?_⟩⟩
    exact (Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ n+1) (by linarith : (n:ℝ)+1 ≤ 1+rho z x)
      hf).trans far.le
  refine (measureReal_mono coverS (measure_ne_top μ _)).trans ?_
  rw [← tsum_mul_right]
  apply unionBound μ S _ (fun n => by unfold rest;positivity) ((sumRest hd hb).mul_right _)
  intro n
  unfold S
  split
  next al =>
    have tn : 1 ≤ t n := Real.one_le_rpow (by simp) hf
    refine (measureReal_biUnion_finset_le _ _).trans
      ((Finset.sum_le_sum (fun z _ => h z (t n) tn)).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul,cardCube]
    have cap := Real.rpow_le_rpow (by linarith : 0≤A) al hp.le
    have e : (t n)^gam b = ((n:ℝ)+1)^expo d b :=
      (Real.rpow_mul (by positivity : (0:ℝ) ≤ n+1) (frac d) (gam b)).symm
    unfold rest
    push_cast
    rw [show 2*((n:ℝ)+1)+1=2*n+3 by ring,e,mul_assoc,← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.exp_le_exp]
    nlinarith
  next =>
    rw [measureReal_empty]
    unfold rest
    positivity

end SparseSlice
open SparseSlice
set_option maxHeartbeats 1200000 in

theorem Conjectures.EdgePublic.TothSparseComponentsAndRegularSlices : (by
  classical
  exact (∀ d:ℕ,3 ≤ d → ∀ Mstar Mmin:ℕ,1 ≤ Mstar → ∃ M b:ℕ,∃ p₀ c C γ ξ:ℝ,
 Mmin ≤ M ∧ 2*d ≤ M ∧ 100 < b ∧ (4:ℝ) < (b:ℝ)^((1:ℝ)/100) ∧
 0 < p₀ ∧ p₀ < 1 ∧ 0 < c ∧ 0 < C ∧ 0 < γ ∧ 0 < ξ ∧
 γ=Real.log 2/Real.log (b:ℝ) ∧
 let X:=Fin d → ℤ
 let ρ:=fun x y:X => ‖fun i => (x i:ℝ)-(y i:ℝ)‖
 let sparse:=fun F:Finset X => ∀ z:X,∀ r:ℝ,0 ≤ r →
   ((F.filter (fun w => ρ w z ≤ r)).card:ℝ) ≤ (M:ℝ)*(1+r)^((1:ℝ)/100)
 let reach:=fun B:Finset X => Relation.ReflTransGen
   (fun u v:X => u∈B ∧ v∈B ∧ ρ u v ≤ 8)
 let reg:=fun (B:Finset X) (x:X) (A:ℝ) => (∀ z:X,ρ z x ≤ 11*A → ((B.filter (fun w => ρ w z ≤ Mstar)).card) < 2*d) ∧
   ∀ z∈B,10*A < ρ z x → ∀ w∈B,reach B z w →
     ρ w z ≤ (1+ρ z x)^((1:ℝ)/(100*d))
 ∀ (Ω:Type) [MeasurableSpace Ω] (μ:MeasureTheory.Measure Ω)
 [MeasureTheory.IsProbabilityMeasure μ] (B:Ω → Finset X) (p:ℝ),
 (∀ F:Finset X,MeasurableSet {ω | B ω=F}) → 0 ≤ p → p ≤ p₀ →
 (∀ F:Finset X,sparse F → (μ {ω | ↑F⊆(B ω:Set X)}).toReal ≤ p^F.card) →
 (∀ z:X,∀ h:ℝ,1 ≤ h →
   (μ {ω | z∈B ω ∧ ∃ w∈B ω,reach (B ω) z w ∧ h ≤ ρ w z}).toReal ≤ C*Real.exp (-c*h^γ)) ∧
 ∀ x:X,∀ A:ℝ,1 ≤ A →
   (μ {ω | ¬reg (B ω) x A}).toReal ≤ C*A^d*p^(2*d)+C*Real.exp (-c*A^ξ))) := by
  classical
  intro d hd m mmin _
  let M := mmin+2*d
  have dm : 2*d ≤ M := by unfold M;omega
  have mm : 2 ≤ M := by omega
  obtain ⟨b,hb⟩ := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/100)).comp
    tendsto_natCast_atTop_atTop |>.eventually (eventually_gt_atTop 4) |>.and
      (eventually_gt_atTop 100)).exists
  have b4 : (4:ℝ)< (b:ℝ)^((1:ℝ)/100) := hb.1
  have bl : 100<b := hb.2
  let C := max 1 (max (crowdC d m) (∑' n,rest d b n))
  have co : 1 ≤ C := le_max_left _ _
  have cn : crowdC d m ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have cf : (∑' n,rest d b n) ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  have cp := ratePos bl
  refine ⟨M,b,pmax b d,rate b/2,C,gam b,expo d b,Nat.le_add_right _ _,dm,bl,b4,
    (pbound bl d).1,(pbound bl d).2,by positivity,by linarith,gamPos bl,expoPos hd bl,rfl,?_⟩
  intro X ρ sparse reach reg Ω _ μ _ B p _ hp hm hyp
  have spanle := spans μ B bl b4 mm hp hm hyp
  constructor
  · intro z h hh
    refine (spanle z h hh).trans ?_
    refine le_trans ?_ (le_mul_of_one_le_left (Real.exp_pos _).le co)
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by linarith) _)
  · intro x A ha
    have pa : 0 < A := by linarith
    have sub : {ω | ¬reg (B ω) x A} ⊆ nearEvent B m x A ∪ farEvent B x A := by
      intro ω hw
      by_contra bad
      apply hw
      constructor
      · intro z hz
        by_contra! fail
        exact bad (Or.inl ⟨z,hz,fail⟩)
      · intro z hz gt w hw path
        by_contra! fail
        exact bad (Or.inr ⟨z,hz,gt,w,hw,path,fail⟩)
    refine (measureReal_mono sub (measure_ne_top μ _)).trans ((measureReal_union_le _ _).trans ?_)
    exact add_le_add ((nearBound μ B m dm hp hyp x A ha).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cn (by positivity)) (by positivity)))
      ((farBound μ B hd bl spanle x A ha).trans (mul_le_mul_of_nonneg_right cf (Real.exp_pos _).le))
