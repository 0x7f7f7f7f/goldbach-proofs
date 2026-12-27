import Conjectures.TriangleLogSaving.Pf06Wide.Part24
import Conjectures.TriangleLogSaving.Pf06Wide.Part16

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

def CommonCut (X k z h : ℕ) (B : ℝ) :=
  ∀ D : Masks, D ⊆ (range k).powerset → (D.card:ℝ) ≤ B → Reserve X z (2*h) D

variable {X k K h M : ℕ} {B : ℝ}

theorem common_grid (p : 0 < h) (n : size X < K*h) (b : 0 ≤ B)
    (u : ∀ D : Masks, D ⊆ (range k).powerset → (D.card:ℝ) ≤ K*B →
      ∃ z ∈ cuts X, Reserve X z (4*h) D) :
    ∃ z ∈ cuts X, CommonCut X k z h B := by
  let J := (cuts X).image (cutIndex X h)
  have v : J ⊆ range K := by
    intro i a
    obtain ⟨z,_,rfl⟩ := mem_image.mp a
    have d : (lo (primes X) z).card ≤ size X := card_le_card (filter_subset _ _)
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul p).mpr (d.trans_lt n))
  have j : (J.card:ℝ) ≤ K := by exact_mod_cast (card_le_card v).trans_eq (card_range K)
  by_contra! e
  have bad (i : ℕ) : ∃ (z : ℕ) (D : Masks), D ⊆ (range k).powerset ∧ (D.card:ℝ) ≤ B ∧
      (i ∈ J → cutIndex X h z = i ∧ ¬Reserve X z (2*h) D) := by
    by_cases a : i ∈ J
    · obtain ⟨z,o,r⟩ := mem_image.mp a
      have f := e z o
      unfold CommonCut at f
      push Not at f
      obtain ⟨D,s,l,q⟩ := f
      exact ⟨z,D,s,l,fun _ => ⟨r,q⟩⟩
    exact ⟨X,∅,empty_subset _,by simpa using b,fun i => (a i).elim⟩
  choose z D d using bad
  have t : J.biUnion D ⊆ (range k).powerset := biUnion_subset.mpr fun i _ => (d i).1
  have y : ((J.biUnion D).card:ℝ) ≤ K*B := by
    apply (Nat.cast_le.mpr card_biUnion_le).trans
    rw [Nat.cast_sum]
    apply (sum_le_sum (fun i _ => (d i).2.1)).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right j b
  obtain ⟨r,m,a⟩ := u _ t y
  let i := cutIndex X h r
  have g : i ∈ J := mem_image_of_mem _ m
  obtain ⟨w,f⟩ := (d i).2.2 g
  exact f ((a.move p w.symm).fewer (subset_biUnion_of_mem D g))

theorem grid_parameters (a : 0 < M) (v : 8*M ≤ size X) :
    0 < size X/(4*M) ∧ M*(4*(size X/(4*M))) ≤ size X ∧
    size X < (8*M+1)*(size X/(4*M)) := by
  let h := size X/(4*M)
  have p : 0 < 4*M := by positivity
  have i : 1 ≤ h := (Nat.le_div_iff_mul_le p).mpr (by omega)
  have r := Nat.mod_lt (size X) p
  have m : 4*M*h+size X % (4*M) = size X := Nat.div_add_mod _ _
  refine ⟨i,?_,?_⟩
  · change M*(4*h) ≤ _
    rw [← mul_assoc,mul_comm M 4]
    omega
  · change _ < (8*M+1)*h
    have g : 4*M ≤ 4*M*h := Nat.le_mul_of_pos_right _ i
    rw [show (8*M+1)*h = 2*(4*M*h)+h by ring]
    omega

theorem saving_scale {α β C : ℝ} (p : α < β) :
    ∀ᶠ X : ℕ in atTop, C*saving α X ≤ saving β X := by
  filter_upwards [(saving_large (sub_pos.mpr p)).eventually (eventually_ge_atTop C)] with X a
  apply (mul_le_mul_of_nonneg_right a (show 0 ≤ saving α X from (exp_pos _).le)).trans
  rw [saving,saving,saving,← exp_add,sub_mul,sub_add_cancel]

theorem saving_log (a : 0 < L X) (β : ℝ) : saving β X = (L X)^β := by
  rw [saving,rpow_def_of_pos a,mul_comm β];rfl

theorem quota_room (K : ℕ) : ∀ᶠ X : ℕ in atTop, K*quota X ≤ size X := by
  filter_upwards [good_logs,L_top.eventually (eventually_ge_atTop (K:ℝ))] with X a e
  have p := a.2.1
  have u : (quota X:ℝ)*L X ≤ size X := (le_div_iff₀ p).mp (Nat.floor_le (by positivity))
  exact_mod_cast ((mul_le_mul_of_nonneg_right e (Nat.cast_nonneg (α := ℝ) (quota X))).trans
    ((mul_comm _ _).le.trans u))

theorem last_columns (f : 0 < F X) {t : ℝ} (e : t ≤ 2) : cols X t ≤ cols X 2 :=
  Nat.floor_mono (div_le_div_of_nonneg_right (add_le_add_right
    (mul_le_mul_of_nonneg_right e f.le) _) (log_nonneg (by norm_num)))

theorem common_cut {β : ℝ} (a : 0 < β) (b : β < 1/2) :
    ∃ K : ℕ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∃ h : ℕ, 4*quota X ≤ h ∧ 0 < h ∧
      size X ≤ K*h ∧ ∃ z ∈ cuts X, CommonCut X (cols X 2) z h (saving β X) := by
  obtain ⟨γ,d,e⟩ := exists_between b
  obtain ⟨M,p,v⟩ := parity_matching (a.trans d) e
  let K := 8*M+1
  refine ⟨K,by unfold K;omega,?_⟩
  filter_upwards [v,saving_scale (C := (K:ℝ)) d,good_logs,quota_room (4*K),eventually_quota]
    with X y l q u x
  have i : K ≤ size X := by
    have f := (Nat.le_mul_of_pos_right (4*K) x.1).trans u
    omega
  have r : 8*M ≤ size X := by unfold K at i;omega
  let h := size X/(4*M)
  obtain ⟨j,z,n⟩ := grid_parameters p r
  have s : 4*quota X ≤ h := Nat.le_of_mul_le_mul_left
    (show K*(4*quota X) ≤ K*h by rw [mul_left_comm,← mul_assoc];exact u.trans n.le)
    (Nat.succ_pos _)
  refine ⟨h,s,j,n.le,?_⟩
  apply common_grid j n (exp_pos _).le
  intro D k t
  rw [saving_log q.2.1 γ] at l
  obtain ⟨cut,m,f⟩ := y 2 (by norm_num) le_rfl D (fun _ w => mem_powerset.mp (k w)) (t.trans l)
  exact ⟨cut,m,(f _ z).reserve⟩

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {α γ C R : ℝ} {r X k : ℕ} {w : ℕ → ℝ} {H : Masks}

theorem keyed_bessel (hx : 2 ≤ X) (ok : Valid X k) (o : Odd r)
    (a : r*(1-α) < 1) (i : 0 < k) (v : Control X k α γ C w) (p : 0 < C)
    (l : 1 ≤ L X) (n : (X:ℝ) ≤ 8*size X*L X)
    (s : ∀ U ∈ H, U ⊆ range k) {j : Bool × Bool} (j0 : ∀ U ∈ H, key U = j)
    (x : 0 ≤ R) (m : (H.card:ℝ) ≤ R^r) (y : H.card * tiny γ X ≤ 1)
    (f : ℕ → ℝ) : ∑ U ∈ H, actual X f U ^ 2 ≤
      (1+R)*((16*C+2)*size X)*normSq X f := by
  let g (q : ℕ) := f q * twist j q
  let A (U : H) := oddPart U.val
  have inj : Function.Injective A := fun u z e => Subtype.ext
    (key_inj ((j0 _ u.property).trans (j0 _ z.property).symm) e)
  have sub : primes X ⊆ Ico 0 (2*X) :=
    fun _ e => mem_Ico.mpr ⟨Nat.zero_le _,row_lt_twice hx e⟩
  have inc (U : H) : A U ⊆ testPrimes k 8 := odd_sub (s _ U.property)
  have b := zero_lt_one.trans_le l
  have w0 : 0 ≤ base X := by unfold base;positivity
  have h : (Fintype.card H:ℝ) ≤ R^r := by simpa using m
  have t := sparse_bessel o a i x inj inc (test_size _ _) h
    (fun q (_ : q ∈ Ico 0 (2*X)) => v.pos q)
    (mul_nonneg w0 (show 0 ≤ tiny γ X from (exp_pos _).le)) (v.total p l n)
    (fun U z e d => v.small U z e d 0 _ le_rfl) sub v.cover g
  rw [Fintype.card_coe,show (∑ q ∈ primes X, g q ^ 2) = normSq X f from norm_twist hx j f] at t
  have eq : (∑ U ∈ H, actual X f U ^ 2) =
      ∑ U : H, read g (primes X) (A U)^2 := by
    rw [← sum_attach H (fun U => actual X f U ^ 2)]
    exact sum_congr rfl fun U _ => by
      rw [actual_sq hx ok (s _ U.property),j0 _ U.property]
  rw [eq]
  have d : topMass X C + H.card*(base X*tiny γ X) ≤ (16*C+2)*size X := by
    have z : base X ≤ size X := div_le_self (Nat.cast_nonneg _) l
    unfold topMass
    linarith only [mul_le_mul_of_nonneg_left y w0,z]
  exact t.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left d (by positivity))
    (sum_nonneg fun _ _ => sq_nonneg _))

theorem total_bessel (hx : 2 ≤ X) (ok : Valid X k) (o : Odd r)
    (a : r*(1-α) < 1) (i : 0 < k) (v : Control X k α γ C w) (p : 0 < C)
    (l : 1 ≤ L X) (n : (X:ℝ) ≤ 8*size X*L X)
    (s : ∀ U ∈ H, U ⊆ range k)
    (x : 0 ≤ R) (m : (H.card:ℝ) ≤ R^r) (y : H.card * tiny γ X ≤ 1)
    (f : ℕ → ℝ) : ∑ U ∈ H, actual X f U ^ 2 ≤
      4*(16*C+2)*(1+R)*size X*normSq X f := by
  rw [← sum_fiberwise H key]
  have b (j : Bool × Bool) (_ : j ∈ univ) := by
    have u : ((H.filter (key · = j)).card:ℝ) ≤ H.card := by exact_mod_cast card_filter_le _ _
    exact keyed_bessel (H := H.filter (key · = j)) hx ok o a i v p l n
      (fun _ h => s _ (mem_filter.mp h).1) (j := j) (fun _ h => (mem_filter.mp h).2) x
      (u.trans m) ((mul_le_mul_of_nonneg_right u (show 0 ≤ tiny γ X from (exp_pos _).le)).trans y) f
  apply (sum_le_card_nsmul _ _ _ b).trans
  rw [nsmul_eq_mul]
  norm_num
  exact le_of_eq (by ring)

def Sparse (γ B : ℝ) (r X k : ℕ) : Prop :=
  ∀ H : Masks, (∀ U ∈ H, U ⊆ range k) → H.card * tiny γ X ≤ 1 →
    ∀ R : ℝ, 0 ≤ R → (H.card:ℝ) ≤ R^r → ∀ f : ℕ → ℝ,
      ∑ U ∈ H, actual X f U ^ 2 ≤ B*(1+R)*size X*normSq X f

theorem prime_bessel (o : Odd r) (g : 0 < γ) (u : r*γ < 1) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ X : ℕ in atTop, ∀ t : ℝ, 0 ≤ t → t ≤ 2 →
      Sparse γ B r X (cols X t) := by
  have rn : 1 ≤ r := by obtain ⟨j,rfl⟩ := o;omega
  have y : (1:ℝ) ≤ r := by exact_mod_cast rn
  have e : (0:ℝ) < r := zero_lt_one.trans_le y
  obtain ⟨α,a,z⟩ := exists_between (show 1-1/(r:ℝ) < 1-γ by
    linarith only [(lt_div_iff₀ e).mpr (by linarith : γ*r < 1)])
  have d : 0 < α := by linarith only [a,div_le_self zero_le_one y]
  have v : r*(1-α) < 1 := by
    rw [mul_comm,← lt_div_iff₀ e]
    linarith
  obtain ⟨C,c,h⟩ := prime_majorant d g (by linarith)
  refine ⟨4*(16*C+2),by linarith,?_⟩
  filter_upwards [h,eventually_size,good_logs,cols_pos,eventually_valid] with X w n x k j
  intro t b l
  obtain ⟨w,q⟩ := w t b l
  have p : 1 ≤ L X := by change 1 ≤ log X;linarith [n.2.1]
  exact fun H s y R h m f => total_bessel x.1 (j t l) o v (k t b) q c p n.2.2.1 s h m y f

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {γ B C η ε : ℝ} {r X k : ℕ} {f : ℕ → ℝ} {H : Masks}

def Raised (X : ℕ) (f : ℕ → ℝ) (H : Masks) (η : ℝ) : Prop :=
  ∀ U ∈ H, η * size X * normSq X f ≤ actual X f U ^ 2

theorem Fourth.eligible (v : Fourth γ C X k) (c : 1 ≤ C)
    (x : 0 < size X) (w : 0 < normSq X f)
    (s : ∀ U ∈ H, U ⊆ range k) (b : Raised X f H η) (u : 0 < η) (j : η ≤ 1)
    (e : C * tiny γ X ≤ η^2) : H.card * tiny γ X ≤ 1 := by
  have p : 0 < tiny γ X := exp_pos _
  have l : tiny γ X ≤ η := by nlinarith
  have g := v f H s fun U a => le_trans (by
    rw [mul_comm (size X:ℝ)];gcongr) (b U a)
  have d : (∑ _U ∈ H, (η * size X * normSq X f)^2) ≤ C*(size X:ℝ)^2*normSq X f ^ 2 := by
    apply le_trans _ g
    refine sum_le_sum fun U a => ?_
    rw [show 4 = 2*2 from rfl,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (b U a) _
  rw [sum_const,nsmul_eq_mul] at d
  have h : H.card*η^2 ≤ C := by
    apply le_of_mul_le_mul_right _ (show 0 < (size X:ℝ)^2 * normSq X f^2 by positivity)
    linarith only [d]
  apply le_of_mul_le_mul_right _ (show 0 < C by linarith)
  linarith only [h,mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α := ℝ) H.card)]

theorem Sparse.count (v : Sparse γ B r X k) (r0 : 0 < r) (p : 1 ≤ B)
    (x : 0 < size X) (w : 0 < normSq X f) (u : 0 < η)
    (s : ∀ U ∈ H, U ⊆ range k) (b : Raised X f H η) (y : H.card * tiny γ X ≤ 1)
    (e : 0 < ε) (a : 1 ≤ (1-(r:ℝ)⁻¹)*(1+ε)) :
    (H.card:ℝ) ≤ (2*B/η)^(1+ε) := by
  have d : 0 < B := zero_lt_one.trans_le p
  rcases eq_zero_or_pos H.card with z|z
  · rw [z,Nat.cast_zero];positivity
  have j : (1:ℝ) ≤ H.card := by exact_mod_cast z
  let R := (H.card:ℝ)^(r:ℝ)⁻¹
  have l : 1 ≤ R := one_le_rpow j (by positivity)
  have t := v H s y R (zero_le_one.trans l)
    (rpow_inv_natCast_pow (Nat.cast_nonneg _) r0.ne').ge f
  have h := (sum_le_sum b).trans t
  rw [sum_const,nsmul_eq_mul] at h
  have q : (H.card:ℝ) * η ≤ 2*B*R := by
    apply le_of_mul_le_mul_right _ (show 0 < (size X:ℝ)*normSq X f by positivity)
    have m := mul_le_mul_of_nonneg_right (show 1+R ≤ 2*R by linarith)
      (show 0 ≤ B*size X*normSq X f by positivity)
    linarith only [h,m]
  have g : (H.card:ℝ)^(1-(r:ℝ)⁻¹) ≤ 2*B/η := by
    rw [rpow_sub (zero_lt_one.trans_le j),rpow_one]
    exact (div_le_div_iff₀ (zero_lt_one.trans_le l) u).mpr q
  simpa only [rpow_one] using (rpow_le_rpow_of_exponent_le j a).trans (by
    rw [rpow_mul (Nat.cast_nonneg _)]
    exact rpow_le_rpow (by positivity) g (by positivity) :
    (H.card:ℝ)^((1-(r:ℝ)⁻¹)*(1+ε)) ≤ (2*B/η)^(1+ε))

theorem choose_order (e : 0 < ε) :
    ∃ r : ℕ, Odd r ∧ 2 ≤ r ∧ 1 ≤ (1-(r:ℝ)⁻¹)*(1+ε) := by
  obtain ⟨n,h⟩ := exists_nat_gt ((1+ε)/ε)
  let j := 2*n+3
  have a : (1+ε)/ε ≤ j := h.le.trans (by exact_mod_cast (show n ≤ j by unfold j;omega))
  have p : (0:ℝ) < j := by unfold j; positivity
  have b : (j:ℝ)⁻¹*(1+ε) ≤ ε := by
    rw [inv_mul_le_iff₀ p]
    exact (div_le_iff₀ e).mp a
  exact ⟨j,⟨n+1,by unfold j;omega⟩,by unfold j;omega,by linarith⟩

def Estimate (γ C B ε : ℝ) (X k : ℕ) : Prop :=
  ∀ f : ℕ → ℝ, 0 < normSq X f → ∀ H : Masks, (∀ U ∈ H, U ⊆ range k) →
  ∀ η : ℝ, 0 < η → η ≤ 1 → C*tiny γ X ≤ η^2 → Raised X f H η →
    (H.card:ℝ) ≤ (B/η)^(1+ε)

theorem raised_count (e : 0 < ε) :
    ∃ γ C B : ℝ, 0 < γ ∧ 1 ≤ C ∧ 1 ≤ B ∧ ∀ᶠ X : ℕ in atTop,
      ∀ t : ℝ, 0 ≤ t → t ≤ 2 → Estimate γ C B ε X (cols X t) := by
  obtain ⟨r,o,z,a⟩ := choose_order e
  have u : (2:ℝ) ≤ r := by exact_mod_cast z
  have p : (0:ℝ) < r := by linarith
  let γ : ℝ := 1/(2*r)
  have y : 0 < γ := by unfold γ; positivity
  have w : r*γ < 1 := by unfold γ;rw [← mul_div_assoc,div_lt_iff₀ (by positivity)];linarith
  have d : γ < 1/2 := by nlinarith
  obtain ⟨B,b,h⟩ := prime_bessel o y w
  obtain ⟨C,c,v⟩ := fourth_eventually y d
  refine ⟨γ,C,2*B,y,c,by linarith,?_⟩
  filter_upwards [h,v,size_economy] with X j l n
  intro t i f g q H s η x k m r'
  have th := (l t i f).eligible c n.2.1 q s r' x k m
  exact (j t i f).count (by omega) b n.2.1 q x s r' th e a

theorem tiny_power {D : ℝ} (g : 0 < γ) (p : 0 < C) :
    ∀ᶠ X : ℕ in atTop, C*(L X)^D*tiny γ X ≤ 1 := by
  have a := ((saving_large g).const_div_atTop (log C)).add ((decay g).const_mul D)
  rw [mul_zero,add_zero] at a
  filter_upwards [good_logs, a.eventually (gt_mem_nhds (show (0:ℝ)<1/4 by norm_num))] with X h v
  have l := h.2.1
  rw [← mul_div_assoc,← add_div,div_lt_iff₀ (show 0 < saving γ X from exp_pos _)] at v
  rw [tiny,← log_le_log_iff (by positivity) (by norm_num),log_one,
    log_mul (by positivity) (by positivity), log_mul p.ne' (by positivity),log_exp,
    log_rpow l,show log (L X) = F X from rfl]
  linarith

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

def stopped (X k m : ℕ) (R : ℝ) (f : ℕ → ℝ) :=
  (range k).powerset.filter fun U => (m:ℝ)/R ≤ |actual X f U|

def StopBound (X k h m : ℕ) (R D : ℝ) :=
  ∀ f : ℕ → ℝ, (∀ q ∈ primes X, h*|f q| ≤ m) → ((stopped X k m R f).card:ℝ) ≤ D

variable {X k m h : ℕ} {K γ B C η ε R D : ℝ} {f : ℕ → ℝ}

theorem stopped_pos (u : 0 < m) (p : 0 < R) (d : (stopped X k m R f).Nonempty) :
    0 < normSq X f := by
  obtain ⟨U,i⟩ := d
  have v := lt_of_lt_of_le (show (0:ℝ) < m/R by positivity) (mem_filter.mp i).2
  by_contra! h
  have w (q : ℕ) (a : q ∈ primes X) : f q = 0 := by
    have y : f q ^ 2 ≤ 0 := (single_le_sum (fun x (_ : x ∈ primes X) => sq_nonneg (f x)) a).trans h
    exact sq_eq_zero_iff.mp (le_antisymm y (sq_nonneg _))
  have z : actual X f U = 0 := sum_eq_zero fun x a => by rw [w _ a,zero_mul]
  rw [z,abs_zero] at v
  exact lt_irrefl _ v

theorem norm_bound_stops (p : 0 < h) (n : (size X:ℝ) ≤ K*h)
    (v : ∀ q ∈ primes X, h*|f q| ≤ m) :
    (size X:ℝ)*normSq X f ≤ (K*m)^2 := by
  have y : h^2*normSq X f ≤ (size X:ℝ)*(m:ℝ)^2 := by
    rw [normSq,mul_sum,size,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun x a => by
      simpa only [mul_pow,sq_abs] using pow_le_pow_left₀ (by positivity) (v x a) 2
  apply le_of_mul_le_mul_left _ (show 0 < (h:ℝ)^2 by positivity)
  have e := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) n 2)
    (sq_nonneg (m:ℝ))
  linarith only [e,mul_le_mul_of_nonneg_left y (Nat.cast_nonneg (α := ℝ) (size X))]

theorem Estimate.stops (g : Estimate γ C B ε X k) (r : 1 ≤ R) (l : 1 ≤ K)
    (u : 0 < m) (p : 0 < h) (n : (size X:ℝ) ≤ K*h)
    (y : C*tiny γ X ≤ (1/(K*R)^2)^2) (b : 0 < B) :
    StopBound X k h m R ((B*(K*R)^2)^(1+ε)) := by
  intro f v
  have a := zero_lt_one.trans_le r
  have c := zero_lt_one.trans_le l
  by_cases d : (stopped X k m R f).Nonempty
  · have z : 1/(K*R)^2 ≤ (1:ℝ) := div_le_self (by norm_num)
      (one_le_pow₀ (one_le_mul_of_one_le_of_one_le l r))
    rw [show B*(K*R)^2 = B/(1/(K*R)^2) by rw [one_div,div_inv_eq_mul]]
    apply g f (stopped_pos u a d) _ (fun _ i => mem_powerset.mp (mem_filter.mp i).1) _
      (by positivity) z y
    intro U i
    have e := pow_le_pow_left₀ (by positivity) (mem_filter.mp i).2 2
    rw [sq_abs] at e
    apply le_trans _ e
    rw [mul_assoc]
    apply (mul_le_mul_of_nonneg_left (norm_bound_stops p n v) (by positivity :
      0 ≤ 1/(K*R)^2)).trans
    exact le_of_eq (by field_simp)
  rw [not_nonempty_iff_eq_empty.mp d,card_empty,Nat.cast_zero]
  positivity

theorem saving_pow (X : ℕ) (θ r : ℝ) :
    (saving θ X)^r = saving (θ*r) X := by
  rw [saving,saving,← exp_mul];congr 1;ring

theorem saving_sq (X : ℕ) (θ : ℝ) :
    (saving θ X)^2 = saving (2*θ) X := by
  rw [saving,saving,← exp_nat_mul]; push_cast;congr 1;ring

theorem stop_range {θ β : ℝ} (p : 0 < K) (g : 0 < γ) (c : 0 < C)
    (b : 0 < B) (e : 2*θ*(1+ε) < β) :
    ∀ᶠ X : ℕ in atTop, C*tiny γ X ≤ (1/(K*saving θ X)^2)^2 ∧
      (B*(K*saving θ X)^2)^(1+ε) ≤ saving β X/2 := by
  have f := tiny_power (D := 2*(2*θ)) g (show 0 < C*(K^2)^2 by positivity)
  have t := saving_scale (C := 2*(B*K^2)^(1+ε)) e
  filter_upwards [f,t,good_logs] with X v w u
  have y : 0 < saving (2*θ) X := exp_pos _
  rw [← saving_log u.2.1,← saving_sq] at v
  constructor
  · rw [mul_pow,saving_sq,div_pow,one_pow,mul_pow,le_div_iff₀ (by positivity)]
    linarith only [v]
  rw [mul_pow,saving_sq,← mul_assoc,mul_rpow (by positivity) y.le,saving_pow]
  linarith only [w]

theorem stops_eventually {θ β : ℝ} (a : 0 < θ) (e : 2*θ < β) (p : 1 ≤ K) :
    ∀ᶠ X : ℕ in atTop, ∀ h : ℕ, 0 < h → (size X:ℝ) ≤ K*h →
      StopBound X (cols X 2) h (quota X) (saving θ X) (saving β X/2) := by
  have s : 1 < β/(2*θ) := (one_lt_div (by positivity)).mpr e
  obtain ⟨r,u,z⟩ := exists_between s
  have y := sub_pos.mpr u
  obtain ⟨γ,C,B,g,c,b,f⟩ := raised_count y
  have l : 2*θ*(1+(r-1)) < β := by
    linarith only [(lt_div_iff₀ (by positivity : 0 < 2*θ)).mp z]
  have j := zero_lt_one.trans_le b
  filter_upwards [stop_range (zero_lt_one.trans_le p) g (zero_lt_one.trans_le c) j l,f,
    (saving_large a).eventually (eventually_ge_atTop 1),eventually_quota] with X q i d t
  intro h o n w v
  exact ((i 2 (by norm_num) le_rfl).stops d p t.1 o n q.1 j w v).trans q.2

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

def potential (r x : ℝ) := x^4 + 128*r*x^2
def slopeAt (r x : ℝ) := 4*x^3 + 256*r*x
def energy (H : Masks) (r : ℝ) (d : Finset ℕ → ℝ) := ∑ U ∈ H, potential r (d U)

variable {r x a : ℝ} {T : Finset ℕ} {H : Masks} {f : ℕ → Finset ℕ → ℝ}

theorem potential_step (p : 0 ≤ r) (h : |a| ≤ 4) (x : ℝ) :
    potential r (x+a) ≤ potential (r+1) x + slopeAt r x*a + 2048*(r+1) := by
  have b := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at b
  have c := pow_le_pow_left₀ (sq_nonneg _) b 2
  unfold slopeAt potential
  linarith only [sq_nonneg (x*a-a^2),mul_le_mul_of_nonneg_left b (sq_nonneg x),
    mul_le_mul_of_nonneg_left b p,c]

theorem select_slope (h : T.Nonempty) (e : ∀ U ∈ H, ∑ x ∈ T, f x U = 0)
    (b : Finset ℕ → ℝ) : ∃ x ∈ T, (∑ U ∈ H, b U * f x U) ≤ 0 := by
  have t : (∑ x ∈ T, ∑ U ∈ H, b U * f x U) ≤ ∑ _x ∈ T, (0:ℝ) := by
    rw [sum_comm,sum_const_zero]
    simp_rw [← mul_sum]
    exact le_of_eq (sum_eq_zero fun U u => by rw [e U u,mul_zero])
  exact exists_le_of_sum_le h t

theorem energy_step (p : 0 ≤ r) (h : T.Nonempty) (e : ∀ U ∈ H, ∑ x ∈ T, f x U = 0)
    (v : ∀ x ∈ T, ∀ U ∈ H, |f x U| ≤ 4) (d : Finset ℕ → ℝ) :
    ∃ x ∈ T, energy H r (fun U => d U + f x U) ≤ energy H (r+1) d + H.card*(2048*(r+1)) := by
  obtain ⟨x,b,g⟩ := select_slope h e (fun U => slopeAt r (d U))
  refine ⟨x,b,?_⟩
  unfold energy
  apply (sum_le_sum fun U u => potential_step p (v x b U u) (d U)).trans
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul]
  exact add_le_add_left (add_le_of_nonpos_right g) _

theorem energy_controls {d : Finset ℕ → ℝ} {U : Finset ℕ} (u : U ∈ H) :
    |d U|^4 ≤ energy H 0 d := by
  have t (V : Finset ℕ) : potential 0 (d V) = d V ^ 4 := by simp [potential]
  simp only [energy,t]
  rw [show (4:ℕ) = 2*2 from rfl,pow_mul,sq_abs,← pow_mul]
  exact single_le_sum (f := fun V => (d V)^4) (fun _ _ => by positivity) u

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

def responseDiff (x y : ℕ) (U : Finset ℕ) :=
  (walsh (primeTable x) U:ℝ) - walsh (primeTable y) U

def stepWeight (T : Finset ℕ) (f : ℕ → ℕ) (q : ℕ) :=
  (indicator T q - indicator (T.image f) q)/T.card

def noise (X : ℕ) (T : Finset ℕ) (f : ℕ → ℕ) (x : ℕ) (U : Finset ℕ) :=
  responseDiff x (f x) U - actual X (stepWeight T f) U

variable {X k m h : ℕ} {T A B U : Finset ℕ} {f : ℕ → ℕ} {g : ℕ → ℝ} {R : ℝ}

theorem response_bound (x y : ℕ) (U : Finset ℕ) : |responseDiff x y U| ≤ 2 := by
  rw [responseDiff,walsh_parity,walsh_parity]
  split_ifs <;> norm_num

theorem paired_response (T U : Finset ℕ) (f : ℕ → ℕ) (i : Set.InjOn f T) :
    (∑ x ∈ T, responseDiff x (f x) U) = (rawRead T U:ℝ)-rawRead (T.image f) U := by
  rw [raw_eq,raw_eq,reading,reading,sum_image i,Int.cast_sum,Int.cast_sum,← sum_sub_distrib]
  rfl

theorem weight_cost (t : 0 < T.card) (f : ℕ → ℕ) (q : ℕ) :
    T.card*|stepWeight T f q| ≤ 1 := by
  rw [stepWeight,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) T.card),mul_div_cancel₀ _ (by positivity)]
  unfold indicator
  split_ifs <;> norm_num

theorem actual_add (X : ℕ) (a b : ℕ → ℝ) (U : Finset ℕ) :
    actual X (fun q => a q + b q) U = actual X a U + actual X b U := by
  simp only [actual,add_mul,sum_add_distrib]

theorem weight_mean (i : Set.InjOn f T) (a : T ⊆ primes X) (b : T.image f ⊆ primes X)
    (U : Finset ℕ) :
    actual X (stepWeight T f) U = (∑ x ∈ T, responseDiff x (f x) U)/T.card := by
  rw [paired_response _ _ _ i,← actual_indicator a,← actual_indicator b]
  simp only [actual,stepWeight,div_mul_eq_mul_div,sub_mul,← sum_div,sum_sub_distrib]

theorem mean_bound (i : Set.InjOn f T) (a : T ⊆ primes X) (b : T.image f ⊆ primes X)
    (t : 0 < T.card) (U : Finset ℕ) : |actual X (stepWeight T f) U| ≤ 2 := by
  rw [weight_mean i a b,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) T.card),div_le_iff₀ (by positivity)]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun _ _ => response_bound _ _ _

theorem noise_bound (i : Set.InjOn f T) (a : T ⊆ primes X) (b : T.image f ⊆ primes X)
    (t : 0 < T.card) (x : ℕ) (U : Finset ℕ) : |noise X T f x U| ≤ 4 := by
  exact (abs_sub _ _).trans ((add_le_add (response_bound _ _ _) (mean_bound i a b t U)).trans
    (by norm_num))

theorem noise_sum (i : Set.InjOn f T) (a : T ⊆ primes X) (b : T.image f ⊆ primes X)
    (t : 0 < T.card) (U : Finset ℕ) : ∑ x ∈ T, noise X T f x U = 0 := by
  simp only [noise,sum_sub_distrib,sum_const,nsmul_eq_mul]
  rw [weight_mean i a b,mul_div_cancel₀ _ (by positivity),sub_self]

def residual (X : ℕ) (A B : Finset ℕ) (g : ℕ → ℝ) (U : Finset ℕ) :=
  (rawRead A U:ℝ) - rawRead B U - actual X g U

theorem drift_bound (i : Set.InjOn f T) (a : T ⊆ primes X) (b : T.image f ⊆ primes X)
    (t : 0 < T.card) (d : ∀ U ∈ (range k).powerset, |actual X g U| ≤ m/R+2)
    (e : ∀ q ∈ T, SameTests (stopped X k m R g) q (f q)) :
    ∀ U ∈ (range k).powerset, |actual X (fun q => g q + stepWeight T f q) U| ≤ m/R+2 := by
  intro V v
  rw [actual_add]
  by_cases l : (m:ℝ)/R ≤ |actual X g V|
  · have u : actual X (stepWeight T f) V = 0 := by
      rw [weight_mean i a b,sum_eq_zero,zero_div]
      exact fun x j => by rw [responseDiff,e _ j _ (mem_filter.mpr ⟨v,l⟩),sub_self]
    rw [u,add_zero];exact d _ v
  exact (abs_add_le _ _).trans (add_le_add (le_of_not_ge l) (mean_bound i a b t V))

theorem residual_step {x y : ℕ} (u : x ∉ A) (v : y ∉ B) (z : f x = y)
    (T : Finset ℕ) (g : ℕ → ℝ) (X : ℕ) :
    residual X (insert x A) (insert y B) (fun q => g q + stepWeight T f q) =
      fun U => residual X A B g U + noise X T f x U := by
  funext V
  simp only [residual,noise,responseDiff,z,actual_add,raw_eq,reading,sum_insert u,sum_insert v,
    Int.cast_add]
  ring

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

structure Choice (X z i : ℕ) (D : Masks) (A B : Finset ℕ) : Prop where
  left : A ⊆ lo (primes X) z
  right : B ⊆ hi (primes X) z
  ac : A.card = i
  bc : B.card = i
  pairs : ∃ f : ℕ → ℕ, Set.InjOn f A ∧ ∀ x ∈ A, f x ∈ B ∧ SameTests D x (f x)

variable {X z i x y h m k : ℕ} {A B T : Finset ℕ} {D : Masks} {R W : ℝ} {g : ℕ → ℝ}

theorem Choice.empty (X z : ℕ) (D : Masks) : Choice X z 0 D ∅ ∅ :=
  ⟨empty_subset _,empty_subset _,rfl,rfl,id,Function.injective_id.injOn,by simp⟩

theorem Choice.extend (v : Choice X z i D A B)
    (l : x ∈ lo (primes X) z) (r : y ∈ hi (primes X) z) (p : x ∉ A) (q : y ∉ B)
    (t : SameTests D x y) : Choice X z (i+1) D (insert x A) (insert y B) := by
  obtain ⟨f,e,a⟩ := v.pairs
  let F (j : ℕ) := if j = x then y else f j
  have k (j : ℕ) (w : j ∈ A) : F j = f j := ite_eq_right (show j ≠ x from fun h => p (h ▸ w))
  have d : F x = y := by simp [F]
  refine ⟨insert_subset l v.left,insert_subset r v.right,by rw [card_insert_of_notMem p,v.ac],
    by rw [card_insert_of_notMem q,v.bc],F,?_,?_⟩
  · intro c o u b eq
    change c ∈ insert x A at o
    change u ∈ insert x A at b
    rcases mem_insert.mp o with i1|j1 <;> rcases mem_insert.mp b with i2|j2
    · exact i1.trans i2.symm
    · subst c
      exact False.elim (q (((k _ j2).symm.trans (eq.symm.trans d)) ▸ (a _ j2).1))
    · subst u
      exact False.elim (q (((k _ j1).symm.trans (eq.trans d)) ▸ (a _ j1).1))
    · exact e j1 j2 ((k _ j1).symm.trans (eq.trans (k _ j2)))
  intro c j
  rcases mem_insert.mp j with rfl|u
  · rw [d];exact ⟨mem_insert_self _ _,t⟩
  rw [k c u]
  exact ⟨mem_insert_of_mem (a c u).1,(a c u).2⟩

theorem Choice.read (v : Choice X z i D A B) (U : Finset ℕ) (u : U ∈ D) :
    rawRead A U = rawRead B U := by
  obtain ⟨f,e,a⟩ := v.pairs
  have b : A.image f = B := eq_of_subset_of_card_le
    (image_subset_iff.mpr fun _ j => (a _ j).1) (by rw [card_image_of_injOn e,v.ac,v.bc])
  rw [← b,raw_eq,raw_eq,reading,reading,sum_image e]
  exact sum_congr rfl fun x w => (a x w).2 U u

theorem Choice.difference (v : Choice X z i D A B) : |count A z - count B z| = i := by
  have p : lo A z = A := filter_true_of_mem fun _ m => (mem_filter.mp (v.left m)).2
  have q : lo B z = ∅ := filter_eq_empty_iff.mpr fun _ m => (mem_filter.mp (v.right m)).2
  rw [count,count,p,q,v.ac,card_empty,Nat.cast_zero,sub_zero,abs_of_nonneg (by positivity)]

theorem CommonCut.offer (c : CommonCut X k z h W) (r : 4*m ≤ h) (d : D ⊆ (range k).powerset)
    (w : (D.card:ℝ) ≤ W/2) (b : StopBound X k h m R (W/2))
    (v : Choice X z i D A B) (e : i ≤ m) (a : ∀ q ∈ primes X, h*|g q| ≤ i) :
    DistinctPairs (lo (primes X) z \ (A ∪ B)) (hi (primes X) z \ (A ∪ B))
      (SameTests (D ∪ stopped X k m R g)) h := by
  have t := b g (fun q j => (a q j).trans (Nat.cast_le.mpr e))
  have y := (Nat.cast_le (α := ℝ)).mpr (card_union_le D (stopped X k m R g))
  rw [Nat.cast_add] at y
  have s := c (D ∪ stopped X k m R g) (union_subset d (filter_subset _ _))
    (by linarith only [y,t,w])
  have u := card_union_le A B
  rw [v.ac,v.bc] at u
  exact s.fresh _ (by omega)

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

def Progress (X k z h m i : ℕ) (D : Masks) (R : ℝ) :=
  ∃ (A B : Finset ℕ) (g : ℕ → ℝ), Choice X z i D A B ∧
    (∀ q ∈ primes X, h*|g q| ≤ i) ∧
    (∀ U ∈ (range k).powerset, |actual X g U| ≤ m/R+2) ∧
    energy (range k).powerset ((m:ℝ)-i) (residual X A B g) ≤
      i * ((range k).powerset.card:ℝ) * (2048*m)

variable {X k z h m i : ℕ} {D : Masks} {R W : ℝ}

theorem progress_start (X k z h m : ℕ) (D : Masks) (r : 0 < R) : Progress X k z h m 0 D R := by
  refine ⟨∅,∅,fun _ => 0,Choice.empty _ _ _,by simp,?_,?_⟩
  · intro U _
    simp only [actual,zero_mul,sum_const_zero,abs_zero]
    positivity
  · simp [energy,potential,residual,rawRead,actual]

theorem Progress.more (v : Progress X k z h m i D R)
    (c : CommonCut X k z h W) (r : 4*m ≤ h) (l : 0 < h)
    (d : D ⊆ (range k).powerset) (w : (D.card:ℝ) ≤ W/2)
    (b : StopBound X k h m R (W/2)) (e : i < m) :
    Progress X k z h m (i+1) D R := by
  obtain ⟨A,B,g,y,a,j,o⟩ := v
  obtain ⟨T,t,n,f,u,s⟩ := c.offer r d w b y e.le a
  have p : 0 < T.card := n.symm ▸ l
  have t' : T ⊆ primes X := fun _ x => (mem_filter.mp (mem_sdiff.mp (t x)).1).1
  have s' : T.image f ⊆ primes X :=
    image_subset_iff.mpr fun _ x => (mem_filter.mp (mem_sdiff.mp (s _ x).1).1).1
  have m' : (i:ℝ)+1 ≤ m := by exact_mod_cast e
  have rem : 0 ≤ (m:ℝ)-(i+1) := sub_nonneg.mpr m'
  obtain ⟨x,q,step⟩ := energy_step (H := (range k).powerset) (f := noise X T f)
    rem (card_pos.mp p) (fun U _ => noise_sum u t' s' p U)
      (fun x _ U _ => noise_bound u t' s' p x U) (residual X A B g)
  obtain ⟨cx,nx⟩ := mem_sdiff.mp (t q)
  obtain ⟨cy,ny⟩ := mem_sdiff.mp (s x q).1
  have fresh : x ∉ A := fun v => nx (mem_union_left _ v)
  have other : f x ∉ B := fun v => ny (mem_union_right _ v)
  refine ⟨insert x A,insert (f x) B,fun q => g q + stepWeight T f q,
    y.extend cx cy fresh other (fun U v => (s x q).2 U (mem_union_left _ v)),?_,?_,?_⟩
  · intro z hz
    rw [Nat.cast_succ]
    apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (Nat.cast_nonneg h)).trans
    rw [mul_add]
    exact add_le_add (a z hz) (by simpa only [n] using weight_cost p f z)
  · exact drift_bound u t' s' p j (fun z h U v => (s z h).2 U (mem_union_right _ v))
  rw [residual_step fresh other (rfl : f x = f x),Nat.cast_succ]
  rw [show (m:ℝ)-(i+1)+1 = m-i by ring] at step
  apply step.trans
  linarith only [o,mul_nonneg (Nat.cast_nonneg (α := ℝ) i)
    (Nat.cast_nonneg (α := ℝ) (range k).powerset.card)]

theorem progress_end (c : CommonCut X k z h W) (r : 4*m ≤ h) (l : 0 < h)
    (d : D ⊆ (range k).powerset) (w : (D.card:ℝ) ≤ W/2)
    (b : StopBound X k h m R (W/2)) (p : 0 < R) :
    Progress X k z h m m D R := by
  have q (i : ℕ) (t : i ≤ m) : Progress X k z h m i D R := by
    induction i with
    | zero => exact progress_start _ _ _ _ _ _ p
    | succ i ih => exact (ih (by omega)).more c r l d w b t
  exact q m le_rfl

end
end GoldbachResearchWide.PF06.Balance
