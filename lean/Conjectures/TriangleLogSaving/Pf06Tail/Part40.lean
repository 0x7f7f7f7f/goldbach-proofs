import Conjectures.TriangleLogSaving.Pf06Tail.Part14
import Conjectures.TriangleLogSaving.Pf06Tail.Part18
import Conjectures.TriangleLogSaving.Pf06Tail.Part19
import Conjectures.TriangleLogSaving.Pf06Tail.Part22

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {P : Finset ℕ} {h Z : ℕ}

def plusEuler (P : Finset ℕ) := ∏ p ∈ P, (1+(p:ℝ)⁻¹)

theorem plusEuler_lower (hp : ∀ p ∈ P, p.Prime) :
    exp (harmonicMass P) ≤ 4*plusEuler P := by
  have e (p : ℕ) (a : p ∈ P) :
      exp ((p:ℝ)⁻¹) ≤ (1+(p:ℝ)⁻¹)*(1+((p:ℝ)⁻¹)^2)^2 := by
    have i : (p:ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (hp p a).one_lt)
    apply le_trans _ (local_euler_bound (hp p a).two_le)
    rw [← neg_neg (p:ℝ)⁻¹,exp_neg,neg_neg]
    exact (inv_le_inv₀ (exp_pos _) (by linarith)).mpr (by linarith [add_one_le_exp (-(p:ℝ)⁻¹)])
  rw [harmonicMass,exp_sum,mul_comm]
  apply (prod_le_prod₀ (fun _ _ => (exp_pos _).le) e).trans
  rw [prod_mul_distrib,prod_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (pow_le_pow_left₀ (by positivity) (primes_product_sq hp) 2).trans_eq (by norm_num)

theorem euler_head (hp : ∀ p ∈ P, p.Prime) (hz : 1 ≤ Z) (hi : ∀ p ∈ P, p ≤ Z) (h : ℕ) :
    ∑ U ∈ sections P h, (PF.modP U:ℝ)⁻¹ ≤ 1+(h:ℝ)*log Z := by
  have s : (sections P h).image PF.modP ⊆ Icc 1 (Z^h) := by
    intro n v
    obtain ⟨U,i,rfl⟩ := mem_image.mp v
    exact mem_Icc.mpr ⟨modP_pos (fun p a => hp p ((mem_sections.mp i).1 a)),
      (sections_size hp hz hi).2 U i⟩
  have b := harmonic_bound s
  rw [harmonicMass,sum_image (fun _ a _ i => modP_inj hp (mem_sections.mp a).1
    (mem_sections.mp i).1),Nat.cast_pow,log_pow] at b
  exact b

theorem plusEuler_upper (hp : ∀ p ∈ P, p.Prime) (hz : 1 ≤ Z) (hi : ∀ p ∈ P, p ≤ Z) (h : ℕ) :
    plusEuler P ≤ 1+(h:ℝ)*log Z + exp (2*harmonicMass P - h*log 2) := by
  have a (U : Finset ℕ) : (PF.modP U:ℝ)⁻¹ ≤
      (if U.card ≤ h then (PF.modP U:ℝ)⁻¹ else 0) +
        ((2:ℝ)^h)⁻¹ * (2^U.card/PF.modP U) := by
    split
    · exact le_add_of_nonneg_right (by positivity)
    rename_i c
    rw [zero_add,← mul_div_assoc,← one_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [inv_mul_eq_div,one_le_div (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) (not_le.mp c).le
  have b := sum_le_sum (s := P.powerset) fun U _ => a U
  rw [sum_add_distrib,← sum_filter,← mul_sum] at b
  rw [plusEuler,prod_one_add]
  have e (U : Finset ℕ) : (∏ p ∈ U, (p:ℝ)⁻¹) = (PF.modP U:ℝ)⁻¹ := by
    rw [prod_inv_distrib,PF.modP,Nat.cast_prod]
  simp only [e]
  apply b.trans
  rw [exp_sub,exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2),div_eq_inv_mul]
  exact add_le_add (euler_head hp hz hi h) (mul_le_mul_of_nonneg_left
    (weighted_products hp (by norm_num : (-1:ℝ) ≤ 2)) (by positivity))

theorem tame_euler {l f : ℝ} (u : Altitude l f) (t : Tame f P) :
    harmonicMass P ≤ 3*log f := by
  let Z := ⌊exp (f+log f+5)⌋₊
  have p : 1 ≤ Z := Nat.le_floor (by
    rw [Nat.cast_one];exact one_le_exp (by linarith [u.high,u.positive]))
  have g : (0:ℝ) < Z := by exact_mod_cast (show 0 < Z from p)
  have a : log Z ≤ 2*f := ((log_le_iff_le_exp g).mpr
    (Nat.floor_le (exp_pos _).le : (Z:ℝ) ≤ exp (f+log f+5))).trans (by linarith [u.high,u.short])
  have b (i : ℕ) (v : i ∈ P) : i ≤ Z := Nat.le_floor (t i v).2.2
  have j := harmonic_bound (show P ⊆ Icc 1 Z from
    fun i v => mem_Icc.mpr ⟨(t i v).1.pos,b i v⟩)
  have y (i : ℕ) (v : i ∈ P) := (t i v).1
  let h := ⌈10*f⌉₊
  have d : 10*f ≤ (h:ℝ) := Nat.le_ceil _
  have w : (h:ℝ) ≤ 11*f := (Nat.ceil_lt_add_one (by linarith [u.high] : 0 ≤ 10*f)).le.trans
    (by linarith [u.high])
  have s : exp (2*harmonicMass P - h*log 2) ≤ 1 := Real.exp_le_one_iff.mpr (by
    nlinarith [u.high,Real.log_two_gt_d9])
  have r : (h:ℝ)*log Z ≤ 22*f^2 := (mul_le_mul w a (log_nonneg (by exact_mod_cast p))
    (by linarith [u.high])).trans_eq (by ring)
  have i : 4*(1+22*f^2+1) ≤ f^3 := by
    nlinarith [u.high,mul_le_mul_of_nonneg_right u.high (sq_nonneg f)]
  rw [← Real.exp_le_exp,show 3*log f = ((3:ℕ):ℝ)*log f by norm_num,
    exp_nat_mul,exp_log u.fp]
  exact (plusEuler_lower y).trans ((mul_le_mul_of_nonneg_left (plusEuler_upper y p b h)
    (by norm_num : (0:ℝ) ≤ 4)).trans (by linarith only [s,r,i]))

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

def wideLimit (f : ℝ) := ⌊exp (exp (f-3*log f))⌋₊
def wideLevel (f : ℝ) := (wideLimit f)^(cutheight f)
def loss (f : ℝ) := f^7

structure WideAuxiliary (T P : Finset ℕ) (f : ℝ) : Prop where
  prime : ∀ p ∈ P, p.Prime
  size : ∀ p ∈ P, p ≤ wideLimit f
  sep : Disjoint P T
  lower : f-7*log f ≤ harmonicMass P
  upper : harmonicMass P ≤ f

variable {l f g : ℝ} {P T : Finset ℕ} {X : ℕ}

theorem wide_pos (f : ℝ) : 1 ≤ wideLimit f :=
  Nat.le_floor (by simpa using Real.one_le_exp (exp_pos (f-3*log f)).le)

theorem wide_auxiliary (u : Height l f g) (t : Tame f T) :
    ∃ P, WideAuxiliary T P f := by
  let Q := (wideLimit f+1).primesBelow
  have y : exp (f-3*log f) ≤ log ((wideLimit f:ℝ)+1) :=
    (le_log_iff_exp_le (by positivity)).mpr (Nat.lt_floor_add_one _).le
  have h : f-3*log f ≤ log 4 + harmonicMass Q := by
    have e := log_le_log (exp_pos _) (y.trans (mass_below (wideLimit f)))
    rwa [log_exp,log_mul (by norm_num) (exp_pos _).ne',log_exp] at e
  have m : harmonicMass Q ≤ harmonicMass (Q \ T) + harmonicMass T := by
    have s : Q ⊆ Q \ T ∪ T := fun p v => by
      by_cases a : p ∈ T
      · exact mem_union_right _ a
      exact mem_union_left _ (mem_sdiff.mpr ⟨v,a⟩)
    unfold harmonicMass
    rw [← sum_union sdiff_disjoint]
    exact sum_le_sum_of_subset_of_nonneg s fun _ _ _ => by positivity
  have a (p : ℕ) (v : p ∈ Q \ T) := Nat.mem_primesBelow.mp (mem_sdiff.mp v).1
  have q (p : ℕ) (v : p ∈ Q \ T) : p.Prime := (a p v).2
  have c : f-7*log f ≤ harmonicMass (Q \ T) := by
    linarith [tame_euler u.toAltitude t,u.next_log,u.large,
      log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  obtain ⟨P,s,i,j⟩ := select_mass q (by linarith [u.short,u.high]) c
  exact ⟨P,fun p v => q p (s v),fun p v => Nat.le_of_lt_succ (a p (s v)).1,
    disjoint_left.mpr (fun _ v => (mem_sdiff.mp (s v)).2),i,by linarith [u.positive]⟩

theorem WideAuxiliary.density (v : WideAuxiliary T P f) (u : Altitude l f) :
    brunDensity P (cutheight f) ≤ 2 * loss f / l := by
  have s : exp (-(f-7*log f)) = loss f/l := by
    rw [neg_sub,exp_sub,show 7*log f = ((7:ℕ):ℝ)*log f by norm_num,exp_nat_mul,
      exp_log u.fp,show exp f = l by rw [← u.exact_log,exp_log u.lp]]
    rfl
  have c : 6*f ≤ (cutheight f:ℝ) := by
    rw [cutheight]
    push_cast
    linarith only [Nat.le_ceil (3*f)]
  apply le_trans (brun_density_bound v.prime)
  rw [mul_div_assoc,← s,two_mul (exp _)]
  exact add_le_add (exp_le_exp.mpr (by linarith only [v.lower]))
    (exp_le_exp.mpr (by nlinarith [v.upper,u.high,u.positive,Real.log_two_gt_d9]))

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

def wideError (X : ℕ) (f : ℝ) (m : ℕ) := 104 * (wideLevel f:ℝ)^3 * GoldbachResearchTail.PF06.noise X f m

variable {l f g : ℝ} {X k m : ℕ}

theorem wide_lower (u : Altitude l f) : exp (f-3*log f) = l / f^3 := by
  rw [exp_sub,show 3*log f = ((3:ℕ):ℝ)*log f by norm_num,exp_nat_mul,exp_log u.fp,
    show exp f = l by rw [← u.exact_log,exp_log u.lp]]

theorem wide_below (u : Altitude (log X) f) (x : 0 < X) : wideLimit f ≤ X := by
  have b : (wideLimit f:ℝ) ≤ exp (exp (f-3*log f)) := Nat.floor_le (exp_pos _).le
  rw [wide_lower u] at b
  exact_mod_cast b.trans ((exp_le_exp.mpr (div_le_self u.lp.le
    (one_le_pow₀ (by linarith [u.high])))).trans_eq (exp_log (by positivity)))

theorem wide_depth (u : Altitude l f) : log (wideLevel f) * f ≤ l/2000 := by
  have p := u.fp
  have upper : (cutheight f:ℝ) ≤ 7*f := by
    unfold cutheight
    push_cast
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 3*f),u.high]
  have t : log (wideLimit f) ≤ log (exp (exp (f-3*log f))) := by
    exact log_le_log (by exact_mod_cast (show 0 < wideLimit f from wide_pos f))
      (Nat.floor_le (exp_pos _).le)
  rw [log_exp,wide_lower u] at t
  rw [wideLevel,Nat.cast_pow,log_pow]
  have b := mul_le_mul upper t (log_natCast_nonneg _) (by positivity : 0 ≤ 7*f)
  apply (mul_le_mul_of_nonneg_right b p.le).trans
  field_simp
  nlinarith [u.high,u.lp]

theorem wide_budget (u : Height l f g) (h : (k:ℝ)*f*log 2 ≤ 2*l*allowance g) :
    (2:ℝ)^k * (wideLevel f:ℝ)^6 ≤ ((2:ℝ)^stage l f g)^2 := by
  have d : 0 < wideLevel f := pow_pos (wide_pos f) _
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,log_pow]
  push_cast
  apply le_of_mul_le_mul_right _ u.fp
  linarith only [wide_depth u.toAltitude,u.stage_range.2,h,u.lp]

theorem wide_error (u : Altitude (log X) f) (hn : (X:ℝ) ≤ 8 * size X * log X)
    (h : (2:ℝ)^k * (wideLevel f:ℝ)^6 ≤ ((2:ℝ)^m)^2) :
    (2:ℝ)^k * (wideError X f m)^2 ≤ (16*size X/log X)^2 := by
  have lp := u.lp
  have v : (2:ℝ)^m * (104 * GoldbachResearchTail.PF06.noise X f m) ≤ 16 * size X / log X := calc
    _ ≤ 2 * X / (log X)^2 := by
      have a := err_eq (k := m) lp
      rw [err,u.exact_log] at a
      apply (le_div_iff₀ (by positivity)).mpr
      unfold GoldbachResearchTail.PF06.noise
      linarith [Nat.cast_nonneg (α := ℝ) X]
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) lp]
      linarith [mul_le_mul_of_nonneg_right hn lp.le]
  calc
    _ = (2^k * (wideLevel f:ℝ)^6) * (104 * GoldbachResearchTail.PF06.noise X f m)^2 := by unfold wideError; ring
    _ ≤ ((2:ℝ)^m)^2 * (104 * GoldbachResearchTail.PF06.noise X f m)^2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ = ((2:ℝ)^m * (104 * GoldbachResearchTail.PF06.noise X f m))^2 := (mul_pow _ _ _).symm
    _ ≤ _ := pow_le_pow_left₀ (by unfold GoldbachResearchTail.PF06.noise; positivity) v 2

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

theorem wide_interval {X a b m l r : ℕ} {F : ℝ} {T P S : Finset ℕ}
    (h : Room (log X) F a b m) (ht : Tame F T) (hx : 0 < X)
    (limit : T.card ≤ m) (aux : WideAuxiliary S P F) (sub : T ⊆ S)
    (hl : l ≤ r) (hr : r ≤ 2*X) :
    |coefficient (shifted 0) (Ico l r) (brun P (cutheight F)) T -
      (↑(r-l:ℕ):ℝ) * brunDensity P (cutheight F) / PF.modP T| ≤ wideError X F m := by
  let D := wideLevel F
  let A := sections P (cutheight F)
  have z := sections_size (h := cutheight F) aux.prime (wide_pos F) aux.size
  have bound (V : Finset ℕ) (hv : V ∈ A) :
      |(-1:ℝ)^V.card * (∑ x ∈ Ico l r, onMultiples (PF.modP V) (signal (shifted 0) T) x) -
        (-1:ℝ)^V.card * ((↑(r-l:ℕ):ℝ) / PF.modP V / PF.modP T)| ≤
        104 * (D:ℝ)^2 * GoldbachResearchTail.PF06.noise X F m := by
    have vp (p : ℕ) (h : p ∈ V) := aux.prime p ((mem_sections.mp hv).1 h)
    have cp (p : ℕ) (u : p ∈ T) : ¬ p ∣ PF.modP V := by
      have e : p ∉ V := fun t =>
        disjoint_left.mp aux.sep ((mem_sections.mp hv).1 t) (sub u)
      exact ((ht p u).1.coprime_iff_not_dvd.mp (modP_coprime (ht p u).1 vp e))
    rw [← mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    apply (square_interval h ht hx limit (modP_pos vp) cp hl hr).trans
    have vd : PF.modP V ≤ D := z.2 V hv
    have n : 0 ≤ GoldbachResearchTail.PF06.noise X F m := by unfold GoldbachResearchTail.PF06.noise; positivity
    gcongr
  rw [brun_expand,brun_main,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_card_nsmul A _ _ bound).trans
  rw [nsmul_eq_mul]
  have lo : 0 ≤ GoldbachResearchTail.PF06.noise X F m := by unfold GoldbachResearchTail.PF06.noise; positivity
  apply le_trans (mul_le_mul_of_nonneg_right
    (show (A.card:ℝ) ≤ D by exact_mod_cast z.1) (by positivity))
  unfold wideError D
  exact le_of_eq (by ring)

variable {X k J l r : ℕ} {f g : ℝ} {P T : Finset ℕ}

def gridMain (X : ℕ) (f : ℝ) (J : ℕ) := 64*loss f*((size X:ℝ)/J)

theorem grid_size_cost (u : Altitude (log X) f) (q : (X:ℝ) ≤ 8*size X*log X)
    (j : 0 < J) (s : (J:ℝ) ≤ log X) (v : WideAuxiliary T P f)
    (y : (↑(r-l:ℕ):ℝ)*J ≤ 4*X) :
    16*size X/log X ≤ gridMain X f J ∧
      (↑(r-l:ℕ):ℝ)*brunDensity P (cutheight f) ≤ gridMain X f J := by
  have a : 0 < (J:ℝ) := by positivity
  have p := u.lp
  have o : 1 ≤ loss f := one_le_pow₀ (by linarith [u.high])
  have d := v.density u
  rw [gridMain,← mul_div_assoc]
  constructor
  · rw [div_le_div_iff₀ p a]
    linarith only [mul_le_mul_of_nonneg_left s (Nat.cast_nonneg (α := ℝ) (size X)),
      mul_le_mul_of_nonneg_right o (by positivity : 0 ≤ (size X:ℝ)*log X),
      show 0 ≤ (size X:ℝ)*log X by positivity]
  apply (mul_le_mul_of_nonneg_left d (Nat.cast_nonneg _)).trans
  rw [← mul_div_assoc,div_le_div_iff₀ p a]
  have z := mul_le_mul_of_nonneg_right (y.trans (show 4*(X:ℝ) ≤ 32*size X*log X by
    linarith only [q])) (zero_le_one.trans o)
  linarith only [z]

theorem coarse_interval (u : Height (log X) f g) (q : (X:ℝ) ≤ 8*size X*log X)
    (j : 0 < J) (s : (J:ℝ) ≤ log X) (x : 0 < X)
    (t : Tame f T) (v : WideAuxiliary T P f) (a : 0 < k) (b : T.card ≤ k)
    (k' : (k:ℝ)*f*log 2 ≤ 2*log X*allowance g)
    (hl : l ≤ r) (hr : r ≤ 2*X) (y : (↑(r-l:ℕ):ℝ)*J ≤ 4*X) :
    (2:ℝ)^T.card * (∑ U ∈ T.powerset,
      (cellMass (shifted 0) T (Ico l r) (brun P (cutheight f)) U)^2) ≤
        ((⌈g⌉₊:ℝ)+1)*(6*(gridMain X f J)^2) := by
  obtain ⟨e,m⟩ := grid_size_cost u.toAltitude q j s v y
  have w := wide_error u.toAltitude q (wide_budget u k')
  have z := w.trans (pow_le_pow_left₀ (by have := u.lp; positivity) e 2)
  apply energy_bound (w := brun P (cutheight f)) (shifted_binary _ _)
    (fun i _ => brun_nonneg v.prime (even_two_mul _) i) a b (fun _ h => (t _ h).1.two_le) _ z
  intro U h i
  have d := wide_interval u.room (t.subset h) x ((u.limits k').2.1 _ i) v h hl hr
  have non : 0 ≤ brunDensity P (cutheight f) := brun_density_nonneg v.prime (even_two_mul _)
  have c := div_le_div_of_nonneg_right m (Nat.cast_nonneg (α := ℝ) (PF.modP U))
  rw [abs_le] at d ⊢
  constructor <;> linarith [div_nonneg
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) (r-l)) non) (Nat.cast_nonneg (α := ℝ) (PF.modP U))]

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

def UniformGrid (X k : ℕ) (w : ℕ → ℝ) (D : ℝ) : Prop :=
  (∀ x, 0 ≤ w x) ∧ (∀ q ∈ primes X, 1 ≤ w q) ∧
    ∀ J : ℕ, 0 < J → (J:ℝ) ≤ L X → ∀ l r : ℕ, l ≤ r → r ≤ 2*X →
      (↑(r-l:ℕ):ℝ)*J ≤ 4*X →
      (2:ℝ)^(pool k).card * (∑ U ∈ (pool k).powerset,
        (cellMass (shifted 0) (pool k) (Ico l r) w U)^2) ≤
        D * ((size X:ℝ)/J)^2

abbrev WindowControl (X k : ℕ) (w : ℕ → ℝ) := UniformGrid X k w (F X^16)

variable {X k J : ℕ} {w : ℕ → ℝ}

theorem grid_charge {l f g : ℝ} (u : Height l f g) (X J : ℕ) :
    ((⌈g⌉₊:ℝ)+1)*(6*(gridMain X f J)^2) ≤ f^16*((size X:ℝ)/J)^2 := by
  have v : (⌈g⌉₊:ℝ)+1 ≤ f := by linarith [Nat.ceil_lt_add_one u.gp.le,u.high,u.short,u.next_log]
  have z : ((⌈g⌉₊:ℝ)+1)*24576 ≤ f^2 := by nlinarith [u.high]
  unfold gridMain loss
  linarith only [mul_le_mul_of_nonneg_right z (show 0 ≤ f^14*((size X:ℝ)/J)^2 by positivity)]

theorem window_control (u : highAt X) (x : 2 ≤ X) (q : (X:ℝ) ≤ 8*size X*L X)
    (a : 0 < k) (k' : Flexible X k) : Valid X k ∧ ∃ w, WindowControl X k w := by
  obtain ⟨i,t,_⟩ := u.valid (by omega) (u.limits k').1
  obtain ⟨P,v⟩ := wide_auxiliary u t
  have z := wide_below u.toAltitude (show 0 < X by omega)
  refine ⟨i,brun P (cutheight (F X)),brun_nonneg v.prime (even_two_mul _),?_,?_⟩
  · intro b h
    refine (brun_clean _ ?_).ge
    intro p y e
    have w := (Nat.prime_dvd_prime_iff_eq (v.prime p y) (mem_filter.mp h).2).mp e
    have := (v.size p y).trans z
    have := (mem_Ioc.mp (mem_filter.mp h).1).1
    omega
  · intro J j s l r hl hr y
    exact (coarse_interval u q j s (by omega) t v a (test_size _ _) k' hl hr y).trans
      (grid_charge u X J)

variable {D : ℝ}

theorem grid_cover (v : UniformGrid X k w D) (p : 0 < J) (a : J ≤ X) (s : (J:ℝ) ≤ L X)
    (i : ℕ) (u : i ∈ indices X J) :
    (2:ℝ)^(pool k).card * (∑ U ∈ (pool k).powerset,
      (cellMass (shifted 0) (pool k) (slab X (length X J) i) w U)^2) ≤
        D*((size X:ℝ)/J)^2 := by
  let b := length X J
  have d : i*b ≤ 2*X := (Nat.mul_le_mul_right b
    (Nat.le_of_lt_succ (mem_range.mp u))).trans (Nat.div_mul_le_self _ _)
  have q : i*b ≤ min ((i+2)*b) (2*X) := le_min (Nat.mul_le_mul_right _ (by omega)) d
  apply v.2.2 J p s _ _ q (min_le_right _ _)
  have y : (↑(min ((i+2)*b) (2*X)-i*b:ℕ):ℝ) ≤ 2*b := by
    exact_mod_cast (show min ((i+2)*b) (2*X)-i*b ≤ 2*b by rw [add_mul];omega)
  have h : (b:ℝ)*J ≤ 2*X := length_le p a
  linarith only [h,mul_le_mul_of_nonneg_right y (Nat.cast_nonneg (α := ℝ) J)]

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {X k J : ℕ} {w : ℕ → ℝ}

variable {D : ℝ}

theorem window_strip (hx : 2 ≤ X) (ok : Valid X k) (v : UniformGrid X k w D) (hd : 0 ≤ D)
    (p : 0 < J) (a : J ≤ X) (s : (J:ℝ) ≤ L X) (y : 768*D ≤ J)
    (d : Word k → ℕ) :
    2 * (strip (row primeTable k) (primes X) d (length X J)).card ≤ size X := by
  let W := length X J
  let G := strip (row primeTable k) (primes X) d W
  let f (x : ℕ) := x % 8
  let A (t : ℕ) := G.filter fun x => f x = t
  let g := label (shifted 0) (testPrimes k 8)
  have inc (t x : ℕ) (h : x ∈ A t) : x ∈ primes X := (mem_filter.mp (mem_filter.mp h).1).1
  have cover (t x : ℕ) (h : x ∈ A t) :
      ∃ i ∈ range (2*X/W+1), ∀ y ∈ A t, g y = g x → y ∈ slab X W i := by
    have a := (mem_filter.mp (mem_filter.mp h).1).2
    have p : 0 < W := by exact Nat.succ_pos _
    have m := slab_mem p a.1 a.2 (row_lt_twice hx (inc t x h))
    refine ⟨_,m.1,?_⟩
    intro y hy e
    have eq : y % 8 = x % 8 := (mem_filter.mp hy).2.trans (mem_filter.mp h).2.symm
    have r := plain_row hx ok (inc t y hy) (inc t x h) eq e
    have b := (mem_filter.mp (mem_filter.mp hy).1).2
    rw [r] at b
    exact (slab_mem p b.1 b.2 (row_lt_twice hx (inc t y hy))).2
  have single (t : ℕ) : 16*(A t).card ≤ size X := by
    have z := covered_by_cells v.1 (fun q h => v.2.1 q (inc t q h)) (cover t) (grid_cover v p a s)
    have l : ((2*X/W+1:ℕ):ℝ) ≤ 3*J := by
      have b := (lengths p X).1
      rw [indices,card_range] at b
      exact_mod_cast b
    have e : (3:ℝ)*J * (D * ((size X:ℝ)/J)^2) ≤ (size X:ℝ)^2/256 := by
      have i : 0 < (J:ℝ) := by positivity
      rw [div_pow,← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [mul_le_mul_of_nonneg_right y (by positivity : 0 ≤ (J:ℝ)*(size X:ℝ)^2)]
    have b := z.trans ((mul_le_mul_of_nonneg_right l (by positivity)).trans e)
    have u : 16 * ((A t).card : ℝ) ≤ size X := by
      nlinarith only [b,Nat.cast_nonneg (α := ℝ) (size X),Nat.cast_nonneg (α := ℝ) (A t).card]
    exact_mod_cast u
  have total : G.card = ∑ t ∈ range 8, (A t).card :=
    card_eq_sum_card_fiberwise (f := f) fun x _ => mem_range.mpr (Nat.mod_lt _ (by decide))
  have a := sum_le_sum (s := range 8) (fun t _ => single t)
  rw [← mul_sum,← total,sum_const,card_range,smul_eq_mul] at a
  change 2 * G.card ≤ size X
  omega

theorem window_capacity (hx : 2 ≤ X) (ok : Valid X k) (v : UniformGrid X k w D) (hd : 0 ≤ D)
    (p : 0 < J) (a : J ≤ X) (s : (J:ℝ) ≤ L X) (y : 768*D ≤ J) :
    size X ≤ 12*J*capacity X k := by
  have o : primes X ⊆ Ioc X (2*X) := filter_subset _ _
  obtain ⟨d,h⟩ := median_cover (row primeTable k) o
    (show 0 < length X J from Nat.succ_pos _)
  have i := window_strip hx ok v hd p a s y d
  have z := Nat.mul_le_mul_right (capacity X k) (lengths p X).2
  unfold size capacity at *
  linarith only [h,i,z]

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {X k q r : ℕ} {w : ℕ → ℝ} {A : Finset ℕ}

def flipClass (q : ℕ) := decide (q % 4 = 3)

theorem window_labels (a : 2 ≤ X) (b : Valid X k) (u : q ∈ primes X) (v : r ∈ primes X)
    (h : flipClass q = flipClass r) (i : row primeTable k q = row primeTable k r) :
    label (shifted 0) (pool k) q = label (shifted 0) (pool k) r := by
  apply (label_iff (shifted_binary _ _) _ _).mpr
  intro p e
  obtain ⟨pp,d,y⟩ := test_info (dvd_refl _) b e
  have j : jacobiSym (p:ℤ) q = jacobiSym (p:ℤ) r := by
    obtain ⟨n,t,rfl⟩ := mem_image.mp (mem_filter.mp e).1
    have m : primeTable q n = primeTable r n := congrFun i ⟨n,mem_range.mp t⟩
    rcases prime_sign u pp y with c|c <;> rcases prime_sign v pp y with l|l <;>
      norm_num [primeTable,c,l] at m <;> rw [c,l]
  have z := congrArg (Int.cast (R := ℝ)) j
  rw [local_identity a u pp d y,local_identity a v pp d y] at z
  have k' : q % 4 = 3 ↔ r % 4 = 3 := by simpa [flipClass] using h
  have c := jacobiSym.eq_one_or_neg_one (a := -1) (b := p) (by simp)
  have m : (jacobiSym (-1) p:ℝ) * (if r % 4 = 3 then unitFlip p else 1) ≠ 0 := by
    rcases c with l|l <;> simp [l,unitFlip] <;> split_ifs <;> norm_num
  simp only [k'] at z
  exact mul_left_cancel₀ m z

variable {D : ℝ}

theorem same_class_edges (a : 2 ≤ X) (b : Valid X k) (v : UniformGrid X k w D)
    (l : 1 ≤ L X) (s : A ⊆ primes X)
    (c : ∀ q ∈ A, ∀ r ∈ A, flipClass q = flipClass r) :
    (2:ℝ)^(pool k).card * edges (row primeTable k) A A ≤ D*(size X:ℝ)^2 := by
  let g := label (shifted 0) (pool k)
  let W := Ico 0 (2*X)
  have h : edges (row primeTable k) A A ≤ ∑ U ∈ (pool k).powerset, freq g A U ^ 2 := by
    rw [edges_fiber]
    calc
      _ ≤ ∑ q ∈ A, freq g A (g q) := by
        refine sum_le_sum fun q i => card_le_card ?_
        intro r y
        obtain ⟨t,u⟩ := mem_filter.mp y
        exact mem_filter.mpr ⟨t,window_labels a b (s t) (s i) (c r t q i) u⟩
      _ = _ := by
        rw [← sum_fiberwise_of_maps_to (t := (pool k).powerset) (g := g)
          (fun q _ => label_mem _ _ q)]
        refine sum_congr rfl fun U _ => ?_
        rw [sq,← smul_eq_mul]
        change _ = (A.filter fun q => g q = U).card • freq g A U
        rw [← sum_const]
        exact sum_congr rfl fun q i => by rw [(mem_filter.mp i).2]
  have e : (edges (row primeTable k) A A : ℝ) ≤
      ∑ U ∈ (pool k).powerset, (cellMass (shifted 0) (pool k) W w U)^2 := by
    have d := Nat.cast_le (α := ℝ) |>.mpr h
    push_cast at d
    exact d.trans (sum_le_sum fun _ _ => pow_le_pow_left₀ (Nat.cast_nonneg _)
      (single_cell (fun _ _ => v.1 _) (fun _ i => v.2.1 _ (s i))
        (fun _ i _ => mem_Ico.mpr ⟨Nat.zero_le _,row_lt_twice a (s i)⟩)) 2)
  apply (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ (2:ℝ)^(pool k).card)).trans
  have y := v.2.2 1 (by decide) (by simpa) 0 (2*X) (Nat.zero_le _) le_rfl (by rw [Nat.sub_zero];push_cast;linarith)
  simpa [W] using y

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {X k : ℕ} {w : ℕ → ℝ}

theorem class_square {V : Type} [DecidableEq V] [Fintype V] (g : ℕ → V) (P : Finset ℕ) :
    let A := P.filter (fun q => flipClass q)
    let B := P.filter (fun q => ¬flipClass q)
    edges g P P ≤ 2*(edges g A A + edges g B B) := by
  intro A B
  have m (v : V) : freq g A v + freq g B v = freq g P v := by
    unfold A B freq
    rw [filter_comm (p := fun q => flipClass q),filter_comm (p := fun q => ¬flipClass q)]
    exact card_filter_add_card_filter_not _
  unfold edges
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun v _ => ?_
  rw [← m v]
  have h : ((freq g A v:ℤ)+freq g B v)^2 ≤ 2*((freq g A v:ℤ)^2+(freq g B v:ℤ)^2) := by
    nlinarith [sq_nonneg ((freq g A v:ℤ)-freq g B v)]
  simp only [sq] at h
  exact_mod_cast h

variable {D : ℝ}

theorem window_pairs (x : 2 ≤ X) (ok : Valid X k) (v : UniformGrid X k w D) (l : 1 ≤ L X) :
    (2:ℝ)^k * edges (row primeTable k) (primes X) (primes X) ≤
      8*D*(size X:ℝ)^2 := by
  let A := (primes X).filter (fun q => flipClass q)
  let B := (primes X).filter (fun q => ¬flipClass q)
  let g := row primeTable k
  have u : (2:ℝ)^(pool k).card * edges g A A ≤ D*(size X:ℝ)^2 :=
    same_class_edges x ok v l (filter_subset _ _) (fun q h r i =>
      (mem_filter.mp h).2.trans (mem_filter.mp i).2.symm)
  have z : (2:ℝ)^(pool k).card * edges g B B ≤ D*(size X:ℝ)^2 :=
    same_class_edges x ok v l (filter_subset _ _) (fun q h r i =>
      (Bool.eq_false_iff.mpr (mem_filter.mp h).2).trans (Bool.eq_false_iff.mpr (mem_filter.mp i).2).symm)
  have t : (edges g (primes X) (primes X):ℝ) ≤ 2*((edges g A A:ℝ)+edges g B B) := by
    exact_mod_cast class_square g (primes X)
  apply (mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (pool_card k)) t
    (Nat.cast_nonneg _) (by positivity)).trans
  rw [pow_succ]
  linarith only [u,z]

theorem logdom (i : ℕ) : ∀ᶠ X : ℕ in atTop, F X ^ i ≤ L X := by
  have h := (isLittleO_log_rpow_rpow_atTop (i:ℝ) (show (0:ℝ)<1 by norm_num)).bound zero_lt_one
  filter_upwards [good_logs,L_top.eventually h] with X g s
  rw [Real.rpow_natCast,Real.rpow_one,one_mul,Real.norm_of_nonneg g.2.1.le] at s
  exact (Real.le_norm_self _).trans s

theorem window_index (u : highAt X) (h : F X^17 ≤ L X) :
    ∃ J : ℕ, 0 < J ∧ J ≤ X ∧ (J:ℝ) ≤ L X ∧ 768*F X^16 ≤ J ∧ 12*(J:ℝ) ≤ F X^17 := by
  have p : 0 < F X := u.fp
  have w := Nat.le_ceil (768*F X^16)
  have m : 12*(⌈768*F X^16⌉₊:ℝ) ≤ F X^17 := by
    have a : 1 ≤ F X^16 := one_le_pow₀ (by linarith [u.high])
    linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ 768*F X^16),
      mul_le_mul_of_nonneg_right u.high (by positivity : 0 ≤ F X^16),a]
  have b : (⌈768*F X^16⌉₊:ℝ) ≤ L X := by
    linarith only [m,h,Nat.cast_nonneg (α := ℝ) ⌈768*F X^16⌉₊]
  exact ⟨_,Nat.cast_pos.mp ((by positivity : 0 < 768*F X^16).trans_le w),
    Nat.cast_le.mp (b.trans (Real.log_le_self (Nat.cast_nonneg _))),b,w,m⟩

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {X k z : ℕ} {D c : ℝ}

structure Shape (X k : ℕ) (D : ℝ) : Prop where
  positive : 1 ≤ D
  pairs : (2:ℝ)^k * edges (row primeTable k) (primes X) (primes X) ≤ D*(size X:ℝ)^2
  across : (size X:ℝ) ≤ D*capacity X k

theorem prefix_bounds : ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, 0 < k → Flexible X k →
    (2:ℝ)^k * edges (row primeTable k) (primes X) (primes X) ≤
      8*(F X)^16*(size X:ℝ)^2 ∧ (size X:ℝ) ≤ F X^17*capacity X k := by
  filter_upwards [height_eventually,good_logs,eventually_size,logdom 17,size_economy]
    with X u x s h n
  intro k a i
  obtain ⟨ok,w,v⟩ := window_control u x.1 s.2.2.1 a i
  obtain ⟨J,p,b,r,t,y⟩ := window_index u h
  have e : (size X:ℝ) ≤ 12*J*capacity X k := by exact_mod_cast window_capacity x.1 ok v (by positivity) p b r t
  exact ⟨window_pairs x.1 ok v n.1,e.trans (mul_le_mul_of_nonneg_right y (Nat.cast_nonneg _))⟩

theorem flexible_range (h : c < 2/log 2) :
    ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, k*F X ≤ c*L X*triple X → Flexible X k := by
  have g : Tendsto triple atTop atTop := Real.tendsto_log_atTop.comp F_top
  filter_upwards [g.eventually (allowance_eventually h),good_logs] with X u x
  intro k i
  have p := mul_le_mul_of_nonneg_left u x.2.1.le
  have a := mul_le_mul_of_nonneg_right i (show 0 ≤ log 2 by positivity)
  change k*F X*log 2 ≤ 2*L X*allowance (triple X)
  linarith only [p,a]

theorem prefix_shape (h : c < 2/log 2) :
    ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, 0 < k → k*F X ≤ c*L X*triple X → Shape X k (F X^17) := by
  filter_upwards [prefix_bounds,flexible_range h,F_top.eventually (eventually_ge_atTop 8)]
    with X u a g
  intro k i t
  obtain ⟨b,d⟩ := u k i (a k t)
  refine ⟨one_le_pow₀ (by linarith),b.trans ?_,d⟩
  rw [pow_succ (F X) 16,mul_comm 8]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left g
    (by positivity : 0 ≤ F X^16)) (sq_nonneg _)

theorem cross_square (g : ℕ → Word k) (P : Finset ℕ) (z : ℕ) :
    (cap g P z:ℝ)^2 ≤ (2:ℝ)^k * edges g (lo P z) (hi P z) := by
  have i := sum_mul_sq_le_sq_mul_sq (univ : Finset (Word k)) (fun _ => (1:ℝ))
    (fun v => (share g P v z:ℝ))
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,card_univ,
    Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat] at i
  rw [cap,Nat.cast_sum,edges,Nat.cast_sum]
  apply i.trans
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun v _ => ?_) (by positivity)
  rw [sq]
  exact_mod_cast Nat.mul_le_mul (min_le_left (freq g (lo P z) v) (freq g (hi P z) v))
    (min_le_right _ _)

theorem Shape.crossing (h : Shape X k D) :
    ∃ z ∈ cuts X, (size X:ℝ)^2 ≤ D^2*((2:ℝ)^k *
      edges (row primeTable k) (lo (primes X) z) (hi (primes X) z)) := by
  obtain ⟨z,i,e⟩ := exists_mem_eq_sup _ (cuts_ne X) (cap (row primeTable k) (primes X))
  refine ⟨z,i,(pow_le_pow_left₀ (Nat.cast_nonneg _) h.across 2).trans ?_⟩
  rw [mul_pow,capacity,peak,e]
  exact mul_le_mul_of_nonneg_left (cross_square _ _ _) (sq_nonneg _)

end
end GoldbachResearchTail.PF06.Balance
