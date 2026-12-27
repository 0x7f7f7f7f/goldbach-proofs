import Conjectures.TriangleLogSaving.Pf06Wide.Part05
import Conjectures.TriangleLogSaving.Pf16.Stepanov
import Conjectures.TriangleLogSaving.Pf06Wide.Part03
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Harmonic.Bounds

namespace GoldbachResearchWide.PF06
open Finset Real
noncomputable section

theorem make_blocks {X H b : ℕ} {P U : Finset ℕ} (hb : 0 < b) (sub : P ⊆ U)
    (bound : ∀ A ⊆ U, A.card ≤ b → H * PF.modP A ≤ X) :
    ∃ s : ℕ, s*b ≤ U.card + b ∧ PF.Blocks X H P s U := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases small : (U \ P).card ≤ b
    · refine ⟨1,by omega,?_⟩
      rw [PF.Blocks]
      exact ⟨U \ P,P,sdiff_disjoint,(sdiff_union_of_subset sub).symm,
        bound _ sdiff_subset small,by rw [PF.Blocks]⟩
    obtain ⟨A,hA,e⟩ := exists_subset_card_eq (le_of_not_ge small)
    have au : A ⊆ U := hA.trans sdiff_subset
    have p' : P ⊆ U \ A := fun p hp => mem_sdiff.mpr ⟨sub hp, fun ha => (mem_sdiff.mp (hA ha)).2 hp⟩
    have ne : A.Nonempty := card_pos.mp (e.symm ▸ hb)
    obtain ⟨s,hs,t⟩ := ih _ (sdiff_ssubset au ne) p'
      (fun M hM => bound _ (hM.trans sdiff_subset))
    have fi := card_sdiff_add_card_eq_card au
    refine ⟨s+1,?_,?_⟩
    · rw [add_mul,one_mul]
      omega
    · rw [PF.Blocks]
      exact ⟨A,U \ A,disjoint_sdiff,(union_sdiff_of_subset au).symm,bound _ au e.le,t⟩

theorem block_fit {X a b k : ℕ} {F V : ℝ} {T : Finset ℕ}
    (h : Schedule (log X) F a b k V) (ht : Tame F T) (hx : 0 < X)
    {P A : Finset ℕ} (p : P ⊆ T) (q : A ⊆ T) (pa : P.card = a) (ab : A.card ≤ b) :
    PF.modP P * PF.modP A ≤ X := by
  have t := mul_le_mul (tame_product_exact (ht.subset p)) (tame_product_exact (ht.subset q))
    (Nat.cast_nonneg _) (Real.exp_pos _).le
  rw [← Real.exp_add,pa,← Nat.cast_mul] at t
  have bc : (A.card : ℝ) ≤ b := by exact_mod_cast ab
  have u : a * (F+log F+5) + A.card * (F+log F+5) ≤ log X := by
    have f := Real.log_nonneg (by linarith [h.high] : 1 ≤ F)
    linarith [h.joint,mul_le_mul_of_nonneg_right bc (by linarith [h.high] : 0 ≤ F+log F+5)]
  have v := t.trans ((Real.exp_le_exp.mpr u).trans (Real.exp_log
    (by positivity : 0 < (X : ℝ))).le)
  exact_mod_cast v

theorem block_data {X a b k : ℕ} {F V : ℝ} {T : Finset ℕ}
    (h : Schedule (log X) F a b k V) (ht : Tame F T) (hx : 0 < X) (hc : 2*a ≤ T.card)
    (limit : T.card ≤ k) :
    ∃ (P : Finset ℕ) (s : ℕ), P ⊆ T ∧ P.card = a ∧
      (∀ p ∈ P, exp (F/2) ≤ (p : ℝ)) ∧ (s-1)*b ≤ k ∧
      PF.Blocks X (PF.modP P) P s T := by
  obtain ⟨P,p,e,large⟩ := large_core h hc
  obtain ⟨s,g,d⟩ := make_blocks h.width p (fun _ t m => block_fit h ht hx p t e m)
  refine ⟨P,s,p,e,large,?_,d⟩
  rw [Nat.sub_mul,one_mul]
  omega

theorem factor_bound {s p : ℕ} {F : ℝ} (hf : 1000 ≤ F) (hs : (s : ℝ) ≤ F)
    (h2 : (2 : ℝ)^s ≤ F) (ht : 16*F ≤ exp (F/8)) (hp : exp (F/2) ≤ (p : ℝ)) :
    2^s < p ∧ (s : ℝ)/p + 14 * (2:ℝ)^s / Real.sqrt p ≤ exp (-(F/8)) := by
  have u : exp (F/8) ≤ exp (F/2) := Real.exp_le_exp.mpr (by linarith)
  have v : (2 : ℝ)^s < (p : ℝ) := by linarith
  have pp : 1 ≤ (p : ℝ) := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans v.le
  have a : exp (F/4) ≤ Real.sqrt p := by
    apply (Real.le_sqrt (Real.exp_pos _).le (by positivity)).mpr
    rw [sq,← Real.exp_add,show F/4+F/4=F/2 by ring]
    exact hp
  have b : Real.sqrt p ≤ p := by nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) p)]
  have c := (Real.exp_pos _).trans_le a
  refine ⟨by exact_mod_cast v,?_⟩
  calc
    _ ≤ (s : ℝ) / Real.sqrt p + 14 * (2 : ℝ)^s / Real.sqrt p := by
      exact add_le_add (div_le_div_of_nonneg_left (Nat.cast_nonneg _) c b) le_rfl
    _ = ((s : ℝ) + 14*2^s)/Real.sqrt p := by rw [add_div]
    _ ≤ exp (F/8) / exp (F/4) :=
      (div_le_div_of_nonneg_right (by linarith) c.le).trans
        (div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) a)
    _ = _ := by rw [← Real.exp_sub]; congr 1; ring

def rootSet (u : RootFamily) : PF.Roots := fun p => {u p}

theorem penalty_bound {X a b k s : ℕ} {F V : ℝ} {P : Finset ℕ}
    (h : Schedule (log X) F a b k V) (e : P.card = a)
    (hp : ∀ p ∈ P, exp (F/2) ≤ (p : ℝ)) (hs : (s-1)*b ≤ k)
    (u : RootFamily) :
    (∏ p ∈ P, PF.penalty (rootSet u) s (1*2^s) p) ≤ exp (-((a:ℝ)*F/8)) := by
  obtain ⟨t,v,_⟩ := h.steps s hs
  have fm (p : ℕ) : PF.penalty (rootSet u) s (1*2^s) p =
      (s : ℝ)/p + 14 * (2:ℝ)^s / Real.sqrt p := by simp [PF.penalty, rootSet]
  refine le_trans (b := ∏ _p ∈ P, exp (-(F/8))) (prod_le_prod₀ ?_ ?_) ?_
  · intro p _
    rw [fm]
    positivity
  · intro p m
    rw [fm]
    exact (factor_bound h.high t v h.tiny (hp p m)).2
  · rw [prod_const,e,← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by linarith [h.lower])

end
end GoldbachResearchWide.PF06

namespace GoldbachResearchWide.PF06
open Finset Real
noncomputable section

theorem envelope_le {X a b k s : ℕ} {F V : ℝ} {P : Finset ℕ} (hx : 0 < X)
    (h : Schedule (log X) F a b k V) (ht : Tame F P) (e : P.card = a)
    (hp : ∀ p ∈ P, exp (F/2) ≤ (p : ℝ)) (hs : (s-1)*b ≤ k) (u : RootFamily) :
    PF.Envelope X (PF.modP P) P s (1*2^s) (rootSet u) ≤
      exp (-V)^(2^s : ℕ) := by
  have x : 0 < (X : ℝ) := by positivity
  have v : exp ((a:ℝ)*F/2) ≤ (PF.modP P : ℝ) := by
    apply le_trans _ (core_product hp)
    rw [e]
    exact Real.exp_le_exp.mpr (by linarith [h.lower])
  have t : (PF.modP P : ℝ) ≤ exp (log X/2) := by
    apply le_trans (tame_product ht h.high)
    rw [e]
    exact Real.exp_le_exp.mpr (by linarith [h.upper,h.big])
  have c : 1 / (PF.modP P : ℝ) ≤ exp (-((a:ℝ)*F/8)) := calc
    _ ≤ 1 / exp ((a:ℝ)*F/2) := one_div_le_one_div_of_le (Real.exp_pos _) v
    _ = exp (-((a:ℝ)*F/2)) := by rw [one_div,Real.exp_neg]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith [h.big,h.lower,h.upper])
  have d : (PF.modP P : ℝ) / X ≤ exp (-((a:ℝ)*F/8)) := calc
    _ ≤ exp (log X/2) / exp (log X) := by
      rw [Real.exp_log x]
      exact div_le_div_of_nonneg_right t x.le
    _ = exp (log X/2 - log X) := (Real.exp_sub _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith [h.big,h.lower,h.upper])
  have g : 3 * exp (-((a:ℝ)*F/8)) ≤ exp (-V)^(2^s : ℕ) := by
    rw [← Real.exp_nat_mul, ← Real.exp_log (by norm_num : (0 : ℝ)<3),← Real.exp_add]
    apply Real.exp_le_exp.mpr
    push_cast
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3),
      (h.steps s hs).2.2, h.lower]
  unfold PF.Envelope
  linarith [penalty_bound h e hp hs u]

theorem field_eq (u : RootFamily) (T : Finset ℕ) (x : ℕ) :
    PF.fieldProd T (rootSet u) x = signal (shifted u) T x := by
  unfold PF.fieldProd signal
  refine prod_congr rfl fun p _ => ?_
  rw [PF.loc,rootSet,prod_singleton]
  rfl

theorem field_period (u : RootFamily) (T : Finset ℕ) :
    Function.Periodic (signal (shifted u) T) (PF.modP T) := by
  intro x
  rw [← field_eq,← field_eq]
  exact prod_congr rfl fun p hp => PF.loc_period _ _ _ _ (dvd_prod_of_mem id hp)

theorem iterated_sum {X a b k l r : ℕ} {F V : ℝ} {T : Finset ℕ}
    (h : Schedule (log X) F a b k V) (ht : Tame F T) (hx : 0 < X) (hc : 2*a ≤ T.card)
    (limit : T.card ≤ k) (u : RootFamily) (hr : r ≤ 2*X) :
    |∑ x ∈ Ico l r, signal (shifted u) T x| ≤ exp (-V) * (48*X) := by
  obtain ⟨P,s,sub,e,m,hs,d⟩ := block_data h ht hx hc limit
  obtain ⟨f,g,_⟩ := h.steps s hs
  have tiny (p : ℕ) (hp : p ∈ P) : 1 * 2^s < p := by
    rw [one_mul]
    exact (factor_bound h.high f g h.tiny (m p hp)).1
  have hp (p : ℕ) (pt : p ∈ T) := And.intro (ht p pt).1 (ht p pt).2.1
  have hh : 1 ≤ PF.modP P := prod_pos fun p pt => (ht p (sub pt)).1.pos
  have localBound := PF.ST.local_of_plus PF.ST.plus_bound
  have t := PF.vd_iterate localBound X (PF.modP P) P hx hh (dvd_refl _) s T d hp l r 1 hr
    (rootSet u) (fun _ _ => by simp [rootSet]) tiny
  have v := t.trans (envelope_le hx h (ht.subset sub) e m hs u)
  have w := le_of_pow_le_pow_left₀ (by positivity) (Real.exp_pos _).le v
  unfold PF.scale at w
  simp_rw [field_eq] at w
  exact (div_le_iff₀ (by positivity : (0 : ℝ)<48 * X)).mp w

def err (X k : ℕ) := exp (-(cost (log (log X)) k)) * (96 * X)

theorem err_eq {X k : ℕ} (hl : 0 < log X) :
    (2 : ℝ)^k * err X k * (log X)^2 = X := by
  have eq : exp (cost (log (log X)) k) = (2 : ℝ)^k * (log X)^2 * 96 := by
    unfold cost
    rw [Real.exp_add,Real.exp_add,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2),
      Real.exp_log (by norm_num : (0:ℝ)<96),
      show 2 * log (log X) = (↑(2 : ℕ) : ℝ) * log (log X) by norm_num,
      Real.exp_nat_mul,Real.exp_log hl]
  unfold err
  rw [Real.exp_neg,eq]
  field_simp

theorem flat_shifted {X a b k : ℕ} {T : Finset ℕ} (h : Room (log X) (log (log X)) a b k)
    (ht : Tame (log (log X)) T) (hx : 0 < X) (limit : T.card ≤ k) (u : RootFamily) :
    Flat (shifted u) T X (err X k) := by
  intro U sub l J hJ
  have hu := ht.subset sub
  rcases le_total U.card (2*a) with sm|lg
  · have pd : 0 < PF.modP U := prod_pos fun p hp => (hu p hp).1.pos
    have h1 := periodic_compare pd (field_period u U)
      (signal_abs (shifted_binary u U) (Subset.refl U)) l J
    have h2 : (PF.modP U : ℝ) ≤ exp (-(cost (log (log X)) k)) * X := calc
      _ ≤ exp (log X/2) := tiny_mask h hu sm
      _ ≤ exp (-(cost (log (log X)) k) + log X) :=
        Real.exp_le_exp.mpr (by linarith [cost_zero h,h.upper,h.big])
      _ = _ := by rw [Real.exp_add,Real.exp_log (by positivity : 0 < (X : ℝ))]
    unfold err
    linarith [Nat.cast_nonneg (α := ℝ) (PF.modP U)]
  · have card := (card_le_card sub).trans limit
    have s := iterated_sum (l := l) h hu hx lg card u hJ
    have t := iterated_sum (l := 0) (r := J) h hu hx lg card u (by omega)
    rw [Nat.Ico_zero_eq_range] at t
    apply (abs_sub _ _).trans
    unfold err
    linarith

theorem expanded_full : ∀ᶠ X : ℕ in Filter.atTop,
    1 ≤ quota X ∧ ∀ k : ℕ, Expanded X k → gap X k = quota X := by
  obtain ⟨D,d,_,bound⟩ := eventually_full_of_flat
  filter_upwards [bound,eventually_size,eventually_quota,room_eventually,expanded_valid]
    with X h hs hq hr hv
  refine ⟨hq.1,?_⟩
  intro k hk
  obtain ⟨a,b,t⟩ := hr k hk
  obtain ⟨ok,m⟩ := hv k hk
  have lp : 0 < log X := by linarith [hs.2.1]
  have xp : 0 < X := by have := hs.1; omega
  exact h k ok (err X k) (by unfold err; positivity) (err_eq lp).le
    (flat_shifted t (m D d) xp (test_size k D))

theorem expanded_lower : ∀ᶠ X : ℕ in Filter.atTop, 1 ≤ quota X ∧ ∀ k : ℕ, Expanded X k →
    ∃ R ∈ (primes X).powersetCard (quota X), ∃ S ∈ (primes X).powersetCard (quota X),
      rawAgree R S k ∧ ∃ z ∈ cuts X, |count R z - count S z| = (quota X : ℝ) := by
  filter_upwards [eventually_quota,expanded_full] with X h t
  refine ⟨h.1,?_⟩
  intro k hk
  obtain ⟨R,hR,S,hS,eq,z,hz,e⟩ := (maximum_spec primeTable (primes X) (cuts X) k
    (m := quota X) (by change quota X ≤ size X; omega) (cuts_ne X)).1
  exact ⟨R,hR,S,hS,(raw_iff _ _ _).mpr eq,z,hz,e.trans (congrArg Nat.cast (t.2 k hk))⟩

end
end GoldbachResearchWide.PF06

namespace GoldbachResearchWide.PF06
open Finset
noncomputable section

theorem prod_sq_bound {n : ℕ} (hn : 1 ≤ n) :
    ∏ p ∈ Icc 2 n, (1 + ((p : ℝ)⁻¹)^2) ≤ 2*n / ((n : ℝ)+1) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [prod_Icc_succ_top (by omega)]
    apply (mul_le_mul_of_nonneg_right ih (by positivity)).trans
    push_cast
    field_simp
    nlinarith

theorem reciprocal_sq_bound {T : Finset ℕ} (ht : ∀ p ∈ T, 2 ≤ p) :
    ∑ U ∈ T.powerset, ((PF.modP U : ℝ)⁻¹)^2 ≤ 2 := by
  let n := T.sup id + 1
  have s : T ⊆ Icc 2 n := fun p h =>
    mem_Icc.mpr ⟨ht _ h,(le_sup (f := id) h).trans (Nat.le_succ _)⟩
  have u := powerset_mono.mpr s
  apply le_trans (sum_le_sum_of_subset_of_nonneg u (fun _ _ _ => sq_nonneg _))
  have t := prod_sq_bound (show 1 ≤ n by unfold n; omega)
  rw [prod_one_add] at t
  simp only [prod_pow,prod_inv_distrib] at t
  simp only [PF.modP,Nat.cast_prod]
  exact t.trans ((div_le_iff₀ (by positivity)).mpr (by linarith))

theorem energy_bound {b : Signs} {T A : Finset ℕ} {w : ℕ → ℝ} {k : ℕ}
    (hb : Binary b T) (hw : ∀ x ∈ A, 0 ≤ w x) (hk : 0 < k) (ht : T.card ≤ k)
    (ht2 : ∀ p ∈ T, 2 ≤ p) (R : ℕ) {B E : ℝ}
    (he : (2:ℝ)^k * E^2 ≤ B^2)
    (low : ∀ U ⊆ T, 2*R*U.card ≤ (R+1)*k →
      |coefficient b A w U| ≤ B / PF.modP U + E) :
    (2 : ℝ)^T.card * (∑ v ∈ T.powerset, (cellMass b T A w v)^2) ≤
      ((R : ℝ)+1) * (6 * B^2) := by
  let f (U : Finset ℕ) := (2 * B^2) * ((PF.modP U : ℝ)⁻¹)^2 + 2 * E^2
  have l (U : Finset ℕ) (hu : U ⊆ T) (hl : 2*R*U.card ≤ (R+1)*k) :
      (coefficient b A w U)^2 ≤ f U := by
    have u := pow_le_pow_left₀ (abs_nonneg _) (low U hu hl) 2
    rw [sq_abs,div_eq_mul_inv] at u
    unfold f
    nlinarith [sq_nonneg (B * (PF.modP U : ℝ)⁻¹ - E)]
  apply le_trans (truncated_energy hb hw hk ht R f (fun _ _ => by unfold f; positivity) l)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have e : (2 : ℝ)^T.card * E^2 ≤ B^2 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ht) (sq_nonneg E)).trans he
  unfold f
  rw [sum_add_distrib,← mul_sum,sum_const,card_powerset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  linarith [mul_le_mul_of_nonneg_left (reciprocal_sq_bound ht2) (sq_nonneg B)]

end
end GoldbachResearchWide.PF06

namespace GoldbachResearchWide.PF06
open Finset
noncomputable section

def slab (X W i : ℕ) := Ico (i*W) (min ((i+2)*W) (2*X))

theorem slab_mem {a x X W : ℕ} (hw : 0 < W) (h : a < x) (t : x ≤ a+W)
    (u : x < 2*X) :
    a/W ∈ range (2*X/W + 1) ∧ x ∈ slab X W (a/W) := by
  have g : a/W ≤ 2*X/W := Nat.div_le_div_right (h.le.trans u.le)
  have v := Nat.div_mul_le_self a W
  have l := Nat.lt_mul_div_succ a hw
  rw [mul_comm W,add_mul,one_mul] at l
  rw [slab,mem_Ico,lt_min_iff,add_mul]
  exact ⟨mem_range.mpr (by omega),by omega⟩

theorem single_cell {b : Signs} {T A B : Finset ℕ} {v : Finset ℕ} {w : ℕ → ℝ}
    (hw : ∀ x ∈ B, 0 ≤ w x) (ha : ∀ x ∈ A, 1 ≤ w x)
    (sub : ∀ x ∈ A, label b T x = v → x ∈ B) :
    (freq (label b T) A v : ℝ) ≤ cellMass b T B w v := by
  let F := A.filter fun x => label b T x = v
  have h : F ⊆ B.filter fun x => label b T x = v := by
    intro x hx
    obtain ⟨a,e⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨sub x a e,e⟩
  calc
    _ = ∑ _x ∈ F, (1:ℝ) := by simp [F,freq]
    _ ≤ ∑ x ∈ F, w x := sum_le_sum fun x hx => ha x (mem_filter.mp hx).1
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg h fun x hx _ => hw x (mem_filter.mp hx).1

theorem covered_by_cells {b : Signs} {T A : Finset ℕ} {w : ℕ → ℝ} {X W : ℕ}
    (hw : ∀ x, 0 ≤ w x) (ha : ∀ x ∈ A, 1 ≤ w x)
    (cover : ∀ x ∈ A, ∃ i ∈ range (2*X/W+1), ∀ y ∈ A, label b T y = label b T x →
      y ∈ slab X W i)
    {B : ℝ}
    (bound : ∀ i ∈ range (2*X/W+1),
      (2 : ℝ)^T.card * (∑ v ∈ T.powerset, (cellMass b T (slab X W i) w v)^2) ≤ B) :
    (A.card : ℝ)^2 ≤ ((2*X/W+1 : ℕ):ℝ) * B := by
  let blockIndex := range (2*X/W+1)
  let f (v : Finset ℕ) := (freq (label b T) A v : ℝ)
  let g (v : Finset ℕ) (i : ℕ) := (cellMass b T (slab X W i) w v)^2
  have p (v : Finset ℕ) : f v ^ 2 ≤ ∑ i ∈ blockIndex, g v i := by
    by_cases h : ∃ x ∈ A, label b T x = v
    · obtain ⟨x,hx,rfl⟩ := h
      obtain ⟨i,hi,s⟩ := cover x hx
      apply le_trans _ (single_le_sum (f := g (label b T x)) (fun _ _ => sq_nonneg _) hi)
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (single_cell (fun y _ => hw y) ha s) 2
    · have empty : A.filter (fun x => label b T x = v) = ∅ :=
        filter_eq_empty_iff.mpr fun y hy e => h ⟨y,hy,e⟩
      have eq : f v = 0 := by simp [f,freq,empty]
      rw [eq,zero_pow (by decide : 2 ≠ 0)]
      exact sum_nonneg fun _ _ => sq_nonneg _
  have ca : (A.card : ℝ) = ∑ v ∈ T.powerset, f v := by
    unfold f freq
    rw [← Nat.cast_sum]
    exact congrArg (Nat.cast (R := ℝ))
      (card_eq_sum_card_fiberwise (f := label b T) (fun x _ => label_mem b T x))
  have c := sum_mul_sq_le_sq_mul_sq T.powerset (fun _ => (1:ℝ)) f
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,card_powerset,
    Nat.cast_pow,Nat.cast_ofNat] at c
  calc
    _ ≤ (2:ℝ)^T.card * ∑ v ∈ T.powerset, f v ^ 2 := by rw [ca]; exact c
    _ ≤ (2:ℝ)^T.card * ∑ v ∈ T.powerset, ∑ i ∈ blockIndex, g v i :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun v _ => p v) (by positivity)
    _ = ∑ i ∈ blockIndex, (2:ℝ)^T.card * ∑ v ∈ T.powerset, g v i := by rw [sum_comm,mul_sum]
    _ ≤ ∑ _i ∈ blockIndex, B := sum_le_sum bound
    _ = _ := by simp [blockIndex]

end
end GoldbachResearchWide.PF06

namespace GoldbachResearchWide.PF06
open Finset
noncomputable section

def Grid (X k : ℕ) (w : ℕ → ℝ) (B : ℝ) :=
  ∀ i ∈ range (2*X/(65*size X)+1),
    (2:ℝ)^(testPrimes k 8).card *
      ∑ v ∈ (testPrimes k 8).powerset,
        (cellMass (shifted 0) (testPrimes k 8) (slab X (65*size X) i) w v)^2 ≤ B

theorem row_lt_twice {q X : ℕ} (hx : 2 ≤ X) (hq : q ∈ primes X) : q < 2*X := by
  obtain ⟨u,p⟩ := mem_filter.mp hq
  obtain ⟨x,y⟩ := mem_Ioc.mp u
  refine lt_of_le_of_ne y fun e => ?_
  have h : 2 ∣ q := by rw [e]; exact dvd_mul_right _ _
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two p).mp h
  omega

theorem grid_size {X : ℕ} (hl : 16 ≤ Real.log X)
    (hn : (X : ℝ) ≤ 8 * size X * Real.log X) (hp : 0 < size X) :
    ((2*X/(65*size X)+1:ℕ):ℝ) ≤ Real.log X := by
  have p : 0 < (size X : ℝ) := by exact_mod_cast hp
  have v : ((2*X/(65*size X):ℕ):ℝ) * (65*(size X:ℝ)) ≤ 2*(X:ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (2*X) (65*size X)
  push_cast
  apply le_of_mul_le_mul_right _ p
  nlinarith

theorem strip_by_grid {X k : ℕ} {w : ℕ → ℝ} {B : ℝ} (hx : 2 ≤ X)
    (ok : Valid X k) (hl : 16 ≤ Real.log X)
    (hn : (X : ℝ) ≤ 8 * size X * Real.log X) (hp : 0 < size X)
    (hw : ∀ x, 0 ≤ w x) (ha : ∀ q ∈ primes X, 1 ≤ w q)
    (hb : 0 ≤ B) (budget : 256 * Real.log X * B ≤ (size X : ℝ)^2)
    (grid : Grid X k w B) (d : Word k → ℕ) :
    2 * (strip (row primeTable k) (primes X) d (65*size X)).card ≤ size X := by
  let W := 65 * size X
  let G := strip (row primeTable k) (primes X) d W
  let f (x : ℕ) := x % 8
  let A (t : ℕ) := G.filter fun x => f x = t
  let g := label (shifted 0) (testPrimes k 8)
  have inc (t x : ℕ) (h : x ∈ A t) : x ∈ primes X := (mem_filter.mp (mem_filter.mp h).1).1
  have cover (t x : ℕ) (h : x ∈ A t) :
      ∃ i ∈ range (2*X/W+1), ∀ y ∈ A t, g y = g x → y ∈ slab X W i := by
    have a := (mem_filter.mp (mem_filter.mp h).1).2
    have p : 0 < W := by unfold W; omega
    have m := slab_mem p a.1 a.2 (row_lt_twice hx (inc t x h))
    refine ⟨_,m.1,?_⟩
    intro y hy e
    have eq : y % 8 = x % 8 := (mem_filter.mp hy).2.trans (mem_filter.mp h).2.symm
    have r := plain_row hx ok (inc t y hy) (inc t x h) eq e
    have b := (mem_filter.mp (mem_filter.mp hy).1).2
    rw [r] at b
    exact (slab_mem p b.1 b.2 (row_lt_twice hx (inc t y hy))).2
  have single (t : ℕ) : 16*(A t).card ≤ size X := by
    have z := covered_by_cells hw (fun q h => ha q (inc t q h)) (cover t) grid
    have v := z.trans (mul_le_mul_of_nonneg_right (grid_size hl hn hp) hb)
    have u : 16 * ((A t).card : ℝ) ≤ size X := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (size X)]
    exact_mod_cast u
  have total : G.card = ∑ t ∈ range 8, (A t).card :=
    card_eq_sum_card_fiberwise (f := f) fun x _ => mem_range.mpr (Nat.mod_lt _ (by decide))
  have a := sum_le_sum (s := range 8) (fun t _ => single t)
  rw [← mul_sum,← total,sum_const,card_range,smul_eq_mul] at a
  change 2 * G.card ≤ size X
  omega

theorem full_of_grid {X k : ℕ} {w : ℕ → ℝ} {B : ℝ} (hx : 2 ≤ X)
    (ok : Valid X k) (hl : 16 ≤ Real.log X)
    (hn : (X : ℝ) ≤ 8 * size X * Real.log X) (hp : 0 < size X) (hm : 2*quota X ≤ size X)
    (hw : ∀ x, 0 ≤ w x) (ha : ∀ q ∈ primes X, 1 ≤ w q)
    (hb : 0 ≤ B) (budget : 256 * Real.log X * B ≤ (size X : ℝ)^2)
    (grid : Grid X k w B) : gap X k = quota X := by
  rw [gap_eq hm]
  exact min_eq_left (matching_of_strip hl hn hp
    (strip_by_grid hx ok hl hn hp hw ha hb budget grid))

end
end GoldbachResearchWide.PF06

namespace GoldbachResearchWide.PF06
open Finset Real
noncomputable section

def sections (P : Finset ℕ) (h : ℕ) := P.powerset.filter fun U => U.card ≤ h

def brun (P : Finset ℕ) (h x : ℕ) : ℝ :=
  ∑ U ∈ sections P h, if PF.modP U ∣ x then (-1:ℝ)^U.card else 0

def brunDensity (P : Finset ℕ) (h : ℕ) : ℝ :=
  ∑ U ∈ sections P h, (-1:ℝ)^U.card / PF.modP U

def harmonicMass (P : Finset ℕ) : ℝ := ∑ p ∈ P, (p:ℝ)⁻¹

theorem mem_sections {P U : Finset ℕ} {h : ℕ} :
    U ∈ sections P h ↔ U ⊆ P ∧ U.card ≤ h := by
  simp [sections]

theorem modP_pos {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime) : 0 < PF.modP P :=
  prod_pos fun p h => (hp p h).pos

theorem modP_inj {P U V : Finset ℕ} (hp : ∀ p ∈ P, p.Prime) (hu : U ⊆ P) (hv : V ⊆ P)
    (e : PF.modP U = PF.modP V) : U = V := by
  have a : (PF.modP U).primeFactors = U := Nat.primeFactors_prod (fun _ h => hp _ (hu h))
  have b : (PF.modP V).primeFactors = V := Nat.primeFactors_prod (fun _ h => hp _ (hv h))
  rw [← a,← b,e]

theorem modP_coprime {P : Finset ℕ} {p : ℕ} (hp : p.Prime) (hs : ∀ q ∈ P, q.Prime)
    (e : p ∉ P) : p.Coprime (PF.modP P) := by
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  have t : p ∈ (PF.modP P).primeFactors := Nat.mem_primeFactors.mpr ⟨hp,h,(modP_pos hs).ne'⟩
  rw [show (PF.modP P).primeFactors = P from Nat.primeFactors_prod hs] at t
  exact e t

theorem brun_clean {P : Finset ℕ} {x : ℕ} (h : ℕ) (hc : ∀ p ∈ P, ¬ p ∣ x) :
    brun P h x = 1 := by
  unfold brun
  rw [sum_eq_single_of_mem ∅ (mem_sections.mpr ⟨empty_subset _,by simp⟩)]
  · simp [PF.modP]
  intro U hu ne
  obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr ne
  have t := hc p ((mem_sections.mp hu).1 hp)
  exact ite_eq_right fun d => t ((dvd_prod_of_mem id hp).trans d)

theorem brun_nonneg {P : Finset ℕ} {h : ℕ} (hp : ∀ p ∈ P, p.Prime) (he : Even h)
    (x : ℕ) : 0 ≤ brun P h x := by
  by_cases a : ∃ p ∈ P, p ∣ x
  · obtain ⟨p,m,d⟩ := a
    let Q := P.erase p
    have u : insert p Q = P := insert_erase m
    have v : p ∉ Q := notMem_erase _ _
    rw [← u,brun,sections,sum_filter,sum_powerset_insert v,← sum_add_distrib]
    refine sum_nonneg fun U hu => ?_
    have s := mem_powerset.mp hu
    have n : p ∉ U := fun e => v (s e)
    have hp' : ∀ q ∈ U, q.Prime := fun q hq => hp q (mem_of_mem_erase (s hq))
    have c := modP_coprime (hp p m) hp' n
    have z : PF.modP (insert p U) ∣ x ↔ PF.modP U ∣ x := by
      rw [show PF.modP (insert p U) = p * PF.modP U by
        unfold PF.modP; rw [prod_insert n]]
      exact ⟨fun t => dvd_of_mul_left_dvd t, fun t => c.mul_dvd_of_dvd_of_dvd d t⟩
    simp only [card_insert_of_notMem n,z]
    rcases lt_trichotomy U.card h with e|e|e
    · by_cases a : PF.modP U ∣ x <;> simp [a,e.le,show U.card+1 ≤ h by omega,pow_succ]
    · simp [e,he.neg_one_pow]
      split <;> norm_num
    · simp [show ¬ U.card ≤ h by omega,show ¬ U.card+1 ≤ h by omega]
  · push Not at a
    rw [brun_clean h a]
    norm_num

theorem weighted_products {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime)
    {c : ℝ} (hc : -1 ≤ c) :
    ∑ U ∈ P.powerset, c^U.card / PF.modP U ≤ exp (c * harmonicMass P) := by
  have e (U : Finset ℕ) : c^U.card / PF.modP U = ∏ p ∈ U, c * (p : ℝ)⁻¹ := by
    rw [prod_mul_distrib,prod_const,prod_inv_distrib,PF.modP,Nat.cast_prod,div_eq_mul_inv]
  simp only [e,← prod_one_add,harmonicMass,mul_sum,Real.exp_sum]
  apply prod_le_prod₀
  · intro p h
    have a : (1:ℝ) ≤ p := by exact_mod_cast (hp p h).pos
    rw [← div_eq_mul_inv,← neg_le_iff_add_nonneg,← neg_div,div_le_iff₀ (by linarith : 0 < (p:ℝ))]
    linarith
  · intro p _
    rw [add_comm]
    exact Real.add_one_le_exp _

theorem brun_density_bound {P : Finset ℕ} {h : ℕ} (hp : ∀ p ∈ P, p.Prime) :
    brunDensity P h ≤ exp (-harmonicMass P) +
      exp (2 * harmonicMass P - h * log 2) := by
  have point (U : Finset ℕ) :
      (if U.card ≤ h then (-1:ℝ)^U.card / PF.modP U else 0) ≤
        (-1:ℝ)^U.card / PF.modP U + ((2:ℝ)^h)⁻¹ * (2^U.card / PF.modP U) := by
    split
    · exact le_add_of_nonneg_right (by positivity)
    rename_i hu
    rw [← mul_div_assoc,← add_div]
    apply div_nonneg _ (Nat.cast_nonneg _)
    have a : (1:ℝ) ≤ ((2:ℝ)^h)⁻¹ * 2^U.card := by
      rw [inv_mul_eq_div,le_div_iff₀ (by positivity),one_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have b : |(-1:ℝ)^U.card| = 1 := by simp
    linarith [(abs_le.mp b.le).1]
  have a := sum_le_sum (s := P.powerset) fun U _ => point U
  rw [← sum_filter,sum_add_distrib,← mul_sum] at a
  have u := weighted_products hp (le_refl (-1:ℝ))
  rw [neg_one_mul] at u
  rw [Real.exp_sub,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2),div_eq_inv_mul]
  exact a.trans (add_le_add u (mul_le_mul_of_nonneg_left
    (weighted_products hp (by norm_num : (-1:ℝ) ≤ 2)) (by positivity)))

theorem brun_small {P : Finset ℕ} {F : ℝ} {h : ℕ} (hp : ∀ p ∈ P, p.Prime)
    (hf : 0 < F) (lo : 3*F/5 ≤ harmonicMass P) (hi : harmonicMass P ≤ F)
    (height : 5*F ≤ h) : brunDensity P h ≤ 2 * exp (-(3*F/5)) := by
  apply le_trans (brun_density_bound hp)
  rw [two_mul (exp _)]
  apply add_le_add (Real.exp_le_exp.mpr (by linarith))
  apply Real.exp_le_exp.mpr
  nlinarith [Real.log_two_gt_d9]

theorem sections_size {P : Finset ℕ} {h Z : ℕ} (hp : ∀ p ∈ P, p.Prime)
    (hz : 1 ≤ Z) (hi : ∀ p ∈ P, p ≤ Z) :
    (sections P h).card ≤ Z^h ∧ ∀ U ∈ sections P h, PF.modP U ≤ Z^h := by
  have u (U : Finset ℕ) (hu : U ∈ sections P h) : PF.modP U ≤ Z^h := calc
    _ ≤ ∏ _p ∈ U, Z := prod_le_prod fun _ ht => hi _ ((mem_sections.mp hu).1 ht)
    _ = Z^U.card := prod_const _
    _ ≤ _ := Nat.pow_le_pow_right hz (mem_sections.mp hu).2
  refine ⟨?_,u⟩
  have b : (sections P h).card ≤ (Icc 1 (Z^h)).card := by
    apply card_le_card_of_injOn PF.modP
    · intro U hu
      exact mem_Icc.mpr ⟨modP_pos (fun _ hm => hp _ ((mem_sections.mp hu).1 hm)),u U hu⟩
    · intro U hu V hv e
      exact modP_inj hp (mem_sections.mp hu).1 (mem_sections.mp hv).1 e
  simpa using b

end
end GoldbachResearchWide.PF06

namespace GoldbachResearchWide.PF06
open Finset Real Filter
noncomputable section

theorem harmonic_to_euler (N : ℕ) :
    (harmonic N : ℝ) ≤ ∏ p ∈ (N+1).primesBelow, (1-(p:ℝ)⁻¹)⁻¹ := by
  let f : ℕ →* ℝ := ⟨⟨fun n => (n : ℝ)⁻¹,by simp⟩, by simp [mul_comm]⟩
  have h {p : ℕ} (hp : p.Prime) : ‖f p‖ < 1 := by
    change ‖(p:ℝ)⁻¹‖ < 1
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have t := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := f) h (N+1)).2
  let A := Icc 1 N
  let g (n : A) : (N+1).smoothNumbers :=
    ⟨n.val,Nat.mem_smoothNumbers_of_lt (mem_Icc.mp n.property).1
      (Nat.lt_succ_of_le (mem_Icc.mp n.property).2)⟩
  have inj : Function.Injective g := fun _ _ e => Subtype.ext (congrArg (fun z : (N+1).smoothNumbers => z.val) e)
  have u := t.summable.sum_le_tsum (A.attach.image g)
    (fun n _ => show 0 ≤ (n.val : ℝ)⁻¹ by positivity)
  change (∑ i ∈ A.attach.image g, f i.val) ≤ ∑' i : (N+1).smoothNumbers, f i.val at u
  rw [t.tsum_eq,sum_image inj.injOn] at u
  have e : (harmonic N : ℝ) = ∑ n ∈ A.attach, (n.val : ℝ)⁻¹ := by
    rw [sum_attach A (fun n => (n : ℝ)⁻¹),harmonic_eq_sum_Icc]
    simp [A]
  rw [e]
  exact u

theorem local_euler_bound {p : ℕ} (hp : 2 ≤ p) :
    (1-(p:ℝ)⁻¹)⁻¹ ≤ (1+(p:ℝ)⁻¹) * (1+((p:ℝ)⁻¹)^2)^2 := by
  let a := (p:ℝ)⁻¹
  have u : 0 ≤ a := by unfold a; positivity
  have b : a ≤ 1/2 := by
    rw [show a = (p:ℝ)⁻¹ from rfl,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp)
  change (1-a)⁻¹ ≤ (1+a) * (1+a^2)^2
  have lo : (1-a)⁻¹ ≤ 1+a+2*a^2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right b (sq_nonneg a)]
  exact lo.trans (by nlinarith [pow_nonneg u 3,pow_nonneg u 4,pow_nonneg u 5])

theorem primes_product_sq {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime) :
    ∏ p ∈ P, (1+((p:ℝ)⁻¹)^2) ≤ 2 := by
  have a := reciprocal_sq_bound (T := P) (fun p h => (hp p h).two_le)
  rw [prod_one_add]
  simp only [prod_pow,prod_inv_distrib]
  simp only [PF.modP,Nat.cast_prod] at a
  exact a

theorem primes_mass {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime) :
    ∏ p ∈ P, (1-(p:ℝ)⁻¹)⁻¹ ≤ 4 * exp (harmonicMass P) := by
  calc
    _ ≤ ∏ p ∈ P, (1+(p:ℝ)⁻¹) * (1+((p:ℝ)⁻¹)^2)^2 := by
      refine prod_le_prod₀ ?_ (fun p h => local_euler_bound (hp p h).two_le)
      intro p h
      exact inv_nonneg.mpr (sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast (hp p h).pos)))
    _ = (∏ p ∈ P, (1+(p:ℝ)⁻¹)) * (∏ p ∈ P, (1+((p:ℝ)⁻¹)^2))^2 := by
      rw [prod_mul_distrib,prod_pow]
    _ ≤ exp (harmonicMass P) * 2^2 := by
      apply mul_le_mul _ (pow_le_pow_left₀ (by positivity) (primes_product_sq hp) 2)
        (sq_nonneg _) (exp_pos _).le
      rw [harmonicMass,exp_sum]
      exact prod_le_prod₀ (fun _ _ => by positivity) fun _ _ => by rw [add_comm]; exact add_one_le_exp _
    _ = _ := by ring

theorem mass_below (N : ℕ) :
    log ((N : ℝ)+1) ≤ 4 * exp (harmonicMass (N+1).primesBelow) := by
  apply le_trans _ ((harmonic_to_euler N).trans (primes_mass fun _ h => (Nat.mem_primesBelow.mp h).2))
  simpa using log_add_one_le_harmonic N

theorem primeCol_eventually : ∀ᶠ j : ℕ in atTop, 32*(j+1) ≤ primeCol j := by
  have t : Tendsto (fun j : ℕ => (primeCol j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  filter_upwards [eventually_ge_atTop 1,
    t.eventually (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ)<1)),
    (Real.tendsto_log_atTop.comp t).eventually (eventually_ge_atTop 256)] with j hj a b
  change 256 ≤ log (primeCol j) at b
  simp only [Nat.floor_natCast] at a
  have u : j ≤ (primeCol j).primeCounting := by
    calc
      _ = (primeCol j).primeCounting' := (Nat.primeCounting'_nth_eq j).symm
      _ ≤ _ := Nat.monotone_primeCounting' (Nat.le_succ _)
  have v := (le_div_iff₀ (by linarith : 0 < log (primeCol j))).mp
    ((Nat.cast_le.mpr u).trans a)
  have h : (1:ℝ) ≤ j := by exact_mod_cast hj
  have r : 32*((j:ℝ)+1) ≤ primeCol j := by
    nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4),
      Nat.cast_nonneg (α := ℝ) (primeCol j)]
  exact_mod_cast r

theorem column_mass : ∃ N : ℕ, ∀ k : ℕ,
    harmonicMass ((range k).image primeCol) ≤ N + (1+log k)/32 := by
  obtain ⟨N,h⟩ := eventually_atTop.1 primeCol_eventually
  refine ⟨N,fun k => ?_⟩
  have one (j : ℕ) :
      (primeCol j : ℝ)⁻¹ ≤ (if j ∈ range N then (1:ℝ) else 0) + ((↑(j+1:ℕ):ℝ)⁻¹)/32 := by
    split
    · apply le_add_of_le_of_nonneg _ (by positivity)
      exact inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ primeCol j from
        (show (primeCol j).Prime from Nat.prime_nth_prime _).pos))
    rename_i a
    have p : 32 * ((↑(j+1:ℕ)):ℝ) ≤ primeCol j := by
      exact_mod_cast h j (le_of_not_gt (by simpa using a))
    rw [zero_add,div_eq_mul_inv,← mul_inv_rev]
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity) p
  have inj : Function.Injective primeCol := Nat.nth_injective Nat.infinite_setOfPred_prime
  rw [harmonicMass,sum_image inj.injOn]
  apply le_trans (sum_le_sum (s := range k) fun j _ => one j)
  rw [sum_add_distrib,← sum_div,sum_boole]
  apply add_le_add
  · apply Nat.cast_le.mpr
    exact (card_le_card (show (range k).filter (· ∈ range N) ⊆ range N from
      fun _ hm => (mem_filter.mp hm).2)).trans (card_range _).le
  · have l := harmonic_le_one_add_log k
    simp only [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at l
    exact div_le_div_of_nonneg_right l (by norm_num)

end
end GoldbachResearchWide.PF06
