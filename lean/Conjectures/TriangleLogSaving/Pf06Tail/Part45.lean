import Conjectures.TriangleLogSaving.Pf06Tail.Part40
import Conjectures.TriangleLogSaving.Pf06Tail.Part44

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {Y a b m d : ℕ} {f V : ℝ} {U T : Finset ℕ}

def splitRoot (d c : ℕ) : RootFamily := fun p => -(c:ZMod p) * ((d:ZMod p)^2)⁻¹

theorem sign_step (t : Tame f U) (e : ∀ p ∈ U, ¬p ∣ d) (c n : ℕ) :
    signAt U (d^2*n+c) = signal (shifted (splitRoot d c)) U n := by
  apply prod_congr rfl
  intro p i
  let : Fact p.Prime := ⟨(t p i).1⟩
  have w : (d:ZMod p) ≠ 0 := fun h => e p i ((ZMod.natCast_eq_zero_iff d p).mp h)
  unfold shifted
  rw [← rootBit_sq w (splitRoot d c p - n)]
  congr 1
  simp only [Pi.zero_apply,zero_sub,splitRoot,Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
  field_simp
  ring

theorem tail_step (T : Finset ℕ) (c n : ℕ) :
    signAt T ((PF.modP T)^2*n+c) = signAt T c := by
  rw [signAt,add_comm,← field_eq,← field_eq]
  apply prod_congr rfl
  intro p i
  apply PF.loc_period
  have t : p ∣ PF.modP T := dvd_prod_of_mem id i
  exact dvd_mul_of_dvd_left (dvd_pow t (by decide : 2 ≠ 0)) _

theorem tail_square {g : ℝ} (t : Tame g T) :
    ∑ c ∈ range (PF.modP T ^ 2), signAt T c = (PF.modP T:ℝ) := by
  rw [sq,signAt,PF.sum_period_mul (field_period _ _),signal_sum t,mul_one]

theorem split_sum {g : ℝ} (t : Tame g T) (u : Tame f U) (h : Disjoint U T) (n : ℕ) :
    let d := PF.modP T
    (∑ x ∈ range (d^2*n), signAt U x * signAt T x) - (↑(d^2*n:ℕ):ℝ)/PF.modP U/d =
      ∑ c ∈ range (d^2), ((∑ y ∈ range n, signal (shifted (splitRoot d c)) U y) -
        (n:ℝ)/PF.modP U) * signAt T c := by
  intro d
  have v : 0 < d := modP_pos fun _ i => (t _ i).1
  have y (p : ℕ) (i : p ∈ U) : ¬p ∣ d :=
    (u p i).1.coprime_iff_not_dvd.mp (modP_coprime (u p i).1 (fun _ j => (t _ j).1)
      (disjoint_left.mp h i))
  simp only [sub_mul,sum_sub_distrib]
  congr 1
  · rw [sum_grid,sum_comm]
    refine sum_congr rfl fun c _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun i _ => by rw [sign_step u y,tail_step]
  · rw [← mul_sum,tail_square t]
    change _ = _ * (d:ℝ)
    push_cast
    have o : 0 < PF.modP U := modP_pos fun _ i => (u _ i).1
    field_simp

theorem split_approx {g : ℝ} (s : Schedule (log Y) f a b m V) (v : 0 < Y)
    (t : Tame g T) (u : Tame f U) (h : Disjoint U T) (i : U.card ≤ m) :
    |∑ x ∈ range Y, signAt U x * signAt T x| ≤
      Y * inverseProduct U * inverseProduct T + 52*(PF.modP T:ℝ)^2*(exp (-V)*Y) := by
  let d := PF.modP T
  let n := Y / d^2
  let A := d^2*n
  let c := (PF.modP U:ℝ)⁻¹ * (d:ℝ)⁻¹
  let H := exp (-V)*(Y:ℝ)
  have dp : 0 < d := modP_pos fun _ j => (t _ j).1
  have up : 0 < PF.modP U := modP_pos fun _ j => (u _ j).1
  have p : |c| ≤ 1 := by
    rw [abs_of_nonneg (by unfold c; positivity)]
    exact (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀
      (by exact_mod_cast up))).trans (inv_le_one_of_one_le₀ (by exact_mod_cast dp))
  have l (x : ℕ) : |signAt U x * signAt T x| ≤ 1 := by rw [abs_mul,sign_norm,sign_norm,one_mul]
  have a : A ≤ Y := Nat.mul_div_le _ _
  have r : (↑(Y-A:ℕ):ℝ) ≤ (d:ℝ)^2 := by
    have z := Nat.mod_add_div Y (d^2)
    have e := Nat.mod_lt Y (by positivity : 0 < d^2)
    exact_mod_cast (show Y-A ≤ d^2 by unfold A n;omega)
  have g' : 1 ≤ H := (one_le_exp (by linarith [s.big] : 0 ≤ log Y/2)).trans (noise_lower s v)
  have k : |(∑ x ∈ range A, signAt U x * signAt T x) - (A:ℝ)*c| ≤ (d:ℝ)^2*(50*H) := by
    rw [show (A:ℝ)*c = (A:ℝ)/PF.modP U/d by unfold c;ring,split_sum t u h]
    apply (abs_sum_le_sum_abs _ _).trans
    have y (x : ℕ) (_ : x ∈ range (d^2)) :
        |((∑ j ∈ range n, signal (shifted (splitRoot d x)) U j) - (n:ℝ)/PF.modP U) *
          signAt T x| ≤ 50*H := by
      rw [abs_mul,sign_norm,mul_one]
      exact prefix_approx s u v i _ ((Nat.div_le_self Y _).trans (by omega))
    exact (sum_le_card_nsmul _ _ _ y).trans_eq (by rw [card_range,nsmul_eq_mul,Nat.cast_pow])
  have e := (trim_prefix p l a).trans (add_le_add k
    (mul_le_mul_of_nonneg_left (r.trans (le_mul_of_one_le_right (sq_nonneg _) g')) (by norm_num)))
  have w : (Y:ℝ)*inverseProduct U*inverseProduct T = Y*c := by
    simp only [inverseProduct,prod_inv_distrib,c,d,PF.modP,Nat.cast_prod,mul_assoc]
  rw [w,abs_le]
  change -((Y:ℝ)*c + 52*(d:ℝ)^2*H) ≤ _ ∧ _ ≤ (Y:ℝ)*c + 52*(d:ℝ)^2*H
  rw [abs_le] at e
  constructor <;> linarith only [e,show 0 ≤ (Y:ℝ)*c by unfold c;positivity]

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {X k q r : ℕ} {C T : Finset ℕ} {w : Pattern}

def gate (C : Finset ℕ) (i : Bool) (x : ℕ) :=
  ∑ U ∈ C.powerset, twistCoeff i U * signAt U x

def signedLayer (T : Finset ℕ) (w : Pattern) (i : Bool) (j x : ℕ) :=
  synthesis (fun u : ↥(T.powersetCard j) => u.val)
    (fun u => (∏ p ∈ u.val, w p) * twistCoeff i u.val) x

theorem gate_nonneg (C : Finset ℕ) (i : Bool) (x : ℕ) : 0 ≤ gate C i x := by
  let f (p : ℕ) := ((jacobiSym (-1) p:ℝ) * (if i then unitFlip p else 1)) * shifted 0 p x
  have a (U : Finset ℕ) : twistCoeff i U * signAt U x = ∏ p ∈ U, f p := by
    rw [twistCoeff,signAt,signal,← prod_mul_distrib]
  have e (p : ℕ) : 0 ≤ 1+f p := by
    have v : |twistCoeff i {p}*signAt {p} x| = 1 := by rw [abs_mul,twistCoeff_abs,sign_norm,one_mul]
    rw [a,prod_singleton] at v
    linarith [(abs_le.mp v.le).1]
  simp only [gate,a,← prod_one_add]
  exact prod_nonneg fun p _ => e p

theorem same_signs (s : row primeTable k q = row primeTable k r)
    (p : ℕ) (h : p ∈ pool k) : corr columns q r p = 1 := by
  obtain ⟨i,m,rfl⟩ := mem_image.mp (mem_filter.mp h).1
  have z : primeTable q i = primeTable r i := congrFun s ⟨i,mem_range.mp m⟩
  simp only [primeTable,decide_eq_decide] at z
  unfold corr columns
  split_ifs <;> first | norm_num1;done | tauto

theorem gate_full (x : 2 ≤ X) (o : Valid X k) (a : q ∈ primes X) (b : r ∈ primes X)
    (s : row primeTable k q = row primeTable k r) :
    gate (pool k) (decide (q*r % 4 = 3)) (q*r) = (2:ℝ)^(pool k).card := by
  have h (U : Finset ℕ) (u : U ∈ (pool k).powerset) :
      twistCoeff (decide (q*r % 4 = 3)) U * signAt U (q*r) = 1 := by
    rw [← corr_prod x o a b (mem_powerset.mp u)]
    exact prod_eq_one fun p i => same_signs s p (mem_powerset.mp u i)
  rw [gate,sum_congr rfl h,sum_const,card_powerset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_one]

theorem signed_product (x : 2 ≤ X) (o : Valid X k) (a : q ∈ primes X) (b : r ∈ primes X)
    (s : T ⊆ pool k) (w : Pattern) (j : ℕ) :
    probeLayer T w j (q,r) = signedLayer T w (decide (q*r % 4 = 3)) j (q*r) := by
  rw [probeLayer,layer,signedLayer,synthesis,← sum_attach (T.powersetCard j)
    (fun U => ∏ p ∈ U, w p*signsOf (q,r) p)]
  refine sum_congr rfl fun i _ => ?_
  rw [prod_mul_distrib,mul_assoc,← corr_prod x o a b ((mem_powersetCard.mp i.property).1.trans s)]
  rfl

theorem signed_norm (h : signedOn T w) {K : ℝ} {j Y : ℕ} (i : Bool)
    (g : BoundedGram (T.powersetCard j) (range Y) (gate C i) K) :
    ∑ x ∈ range Y, gate C i x * (signedLayer T w i j x)^2 ≤ K*(T.card.choose j:ℝ) := by
  let c (u : ↥(T.powersetCard j)) := (∏ p ∈ u.val, w p) * twistCoeff i u.val
  have a (u : ↥(T.powersetCard j)) : c u * c u = 1 := by
    rw [← sq,← sq_abs]
    unfold c
    rw [abs_mul,h.product (mem_powersetCard.mp u.property).1,twistCoeff_abs,one_mul,one_pow]
  have y := g c
  rw [gram_eq] at y
  unfold signedLayer
  simpa only [dotProduct,a,sum_const,card_univ,Fintype.card_coe,card_powersetCard,nsmul_eq_mul,
    mul_one] using y

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {Y a b m j y : ℕ} {f V : ℝ} {T C U : Finset ℕ}

theorem gate_read (i : Bool) (C U : Finset ℕ) (Y : ℕ) :
    |read (gate C i) (range Y) U| ≤
      ∑ H ∈ C.powerset, |∑ x ∈ range Y, signAt H x * signAt U x| := by
  simp only [read,gate,sum_mul,mul_assoc]
  rw [sum_comm]
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun H _ => by rw [← mul_sum,abs_mul,twistCoeff_abs,one_mul]

theorem gate_estimate (s : Schedule (log Y) f a b m V) (x : 0 < Y)
    (t : Tame f C) (k : C.card ≤ m) (h : Disjoint C U)
    (u : PrimePool y U) (p : 1 ≤ y) (o : U.card ≤ 2*j) (i : Bool) :
    |read (gate C i) (range Y) U| ≤
      Y*exp (harmonicMass C)*inverseProduct U +
        (2:ℝ)^C.card*(52*((y:ℝ)^j)^4*(exp (-V)*Y)) := by
  have v : (PF.modP U:ℝ) ≤ ((y:ℝ)^j)^2 := by
    rw [← pow_mul,mul_comm j]
    exact_mod_cast u.norm_le.trans (Nat.pow_le_pow_right p o)
  have q : ∑ H ∈ C.powerset, inverseProduct H ≤ exp (harmonicMass C) := by
    simpa only [← bot_eq_empty,bot_symmDiff] using delta_mass (H := C.powerset) (empty_subset C)
      (fun _ z => mem_powerset.mp z)
  have l : 0 ≤ inverseProduct U := prod_nonneg fun _ _ => by positivity
  apply (gate_read _ _ _ _).trans
  have r (H : Finset ℕ) (e : H ∈ C.powerset) := split_approx s x (u.tame p)
    (t.subset (mem_powerset.mp e)) (h.mono_left (mem_powerset.mp e))
    ((card_le_card (mem_powerset.mp e)).trans k)
  apply (sum_le_sum r).trans
  rw [sum_add_distrib,← sum_mul,← mul_sum,sum_const,nsmul_eq_mul,
    card_powerset,Nat.cast_pow,Nat.cast_ofNat]
  apply add_le_add (by gcongr)
  have z : (PF.modP U:ℝ)^2 ≤ ((y:ℝ)^j)^4 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) v 2).trans_eq (by ring)
  gcongr

theorem gated_gram (s : Schedule (log Y) f a b m V) (x : 0 < Y)
    (t : Tame f C) (k : C.card ≤ m) (h : Disjoint C T) (u : PrimePool y T) (p : 1 ≤ y)
    (e : (2:ℝ)^C.card * 52 * ((y:ℝ)^j)^5 ≤ exp V) (i : Bool) :
    BoundedGram (T.powersetCard j) (range Y) (gate C i)
      (Y * (exp (harmonicMass C) * (3*y)+1)) := by
  apply gram_from_rows
  intro U z
  have a := (mem_powersetCard.mp z).1
  have b (R : Finset ℕ) (v : R ∈ T.powersetCard j) :
      (U ∆ R) ⊆ T ∧ (U ∆ R).card ≤ 2*j := by
    obtain ⟨l,r⟩ := mem_powersetCard.mp v
    have := (mem_powersetCard.mp z).2
    exact ⟨symmDiff_subset_union.trans (union_subset a l),
      (card_le_card symmDiff_subset_union).trans ((card_union_le _ _).trans (by omega))⟩
  apply (sum_le_sum (fun R v => gate_estimate s x t k (h.mono_right (b R v).1)
    (u.mono (b R v).1) p (b R v).2 i)).trans
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_add (Y:ℝ),mul_one,← mul_assoc (Y:ℝ) (exp (harmonicMass C)) (3*y)]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left
      ((delta_mass a (fun _ v => (mem_powersetCard.mp v).1)).trans (u.mass p)) (by positivity)
  · have y' : ((T.powersetCard j).card:ℝ) ≤ (y:ℝ)^j := by exact_mod_cast u.choose_le j
    refine (mul_le_mul_of_nonneg_right y' (by positivity)).trans ?_
    rw [exp_neg]
    field_simp
    linarith only [e]

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

def Preserved (k : ℕ) (E : Edges) :=
  ∀ e ∈ E, row primeTable k e.1 = row primeTable k e.2

variable {X Y k l j : ℕ} {T : Finset ℕ} {E : Edges} {w : Pattern} {K : ℝ}

theorem Preserved.mono {A : Edges} (h : Preserved k E) (s : A ⊆ E) : Preserved k A :=
  fun e i => h e (s i)

theorem gated_pairs (x : 2 ≤ X) (o : Valid X k) (v : Valid X l) (s : T ⊆ pool l)
    (g : ∀ i : Bool, BoundedGram (T.powersetCard j) (range Y) (gate (pool k) i) K)
    (b : 4*X^2 < Y) (h : signedOn T w) (a : E ⊆ links (primes X)) (m : Preserved k E) :
    (2:ℝ)^(pool k).card*(∑ e ∈ E, probeLayer T w j e ^ 2) ≤ 4*K*(T.card.choose j:ℝ) := by
  let f (i : Bool) (z : ℕ) := gate (pool k) i z * signedLayer T w i j z ^ 2
  let G (z : ℕ) := f true z + f false z
  have p (i : Bool) (z : ℕ) : 0 ≤ f i z := mul_nonneg (gate_nonneg _ _ _) (sq_nonneg _)
  have r (z : ℕ) : 0 ≤ G z := add_nonneg (p _ _) (p _ _)
  have y (e : Edge) (i : e ∈ E) :
      (2:ℝ)^(pool k).card * probeLayer T w j e ^ 2 ≤ G (e.1*e.2) := by
    obtain ⟨u,t,_⟩ := mem_links.mp (a i)
    rw [← gate_full x o u t (m e i),signed_product x v u t s]
    cases decide (e.1*e.2 % 4 = 3)
    · exact le_add_of_nonneg_left (p _ _)
    · exact le_add_of_nonneg_right (p _ _)
  have z (i : Bool) : ∑ t ∈ range Y, f i t ≤ K*(T.card.choose j:ℝ) := signed_norm h i (g i)
  rw [mul_sum]
  apply (sum_le_sum y).trans
  have u : E ⊆ (primes X) ×ˢ (primes X) := a.trans (filter_subset _ _)
  apply (sum_le_sum_of_subset_of_nonneg u (fun e _ _ => r (e.1*e.2))).trans
  rw [sum_product]
  apply (products_nonneg b G r).trans
  unfold G
  rw [sum_add_distrib]
  linarith only [z true,z false]

theorem gated_mass (x : 2 ≤ X) (o : Valid X k) (v : Valid X l) (s : T ⊆ pool l)
    (g : ∀ i : Bool, BoundedGram (T.powersetCard j) (range Y) (gate (pool k) i) K)
    (b : 4*X^2 < Y) (h : signedOn T w) (a : E ⊆ links (primes X)) (m : Preserved k E)
    (i : j ≤ T.card) :
    (2:ℝ)^k*(∑ e ∈ E, biasMass T w j e) ≤ 8*K := by
  have p : (0:ℝ) < T.card.choose j := by exact_mod_cast Nat.choose_pos i
  have t := gated_pairs x o v s g b h a m
  apply le_of_mul_le_mul_right _ p
  rw [mul_assoc,sum_mul]
  have r (e : Edge) : biasMass T w j e * T.card.choose j = probeLayer T w j e ^ 2 := by
    rw [biasMass,mul_assoc,← sq,← mul_pow,mul_comm,kraw_to_layer i]
    rfl
  simp_rw [r]
  apply (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (pool_card k))
    (sum_nonneg (s := E) (fun e _ => sq_nonneg (probeLayer T w j e)))).trans
  rw [pow_succ]
  linarith only [t]

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {X Y k j y : ℕ} {c W b : ℝ}

theorem power_over_log (p : 0 < b) (i : ℕ) (C : ℝ) :
    ∀ᶠ X : ℕ in atTop, C*(F X)^i ≤ saving b X := by
  have a := ((isLittleO_log_rpow_rpow_atTop (i:ℝ) p).tendsto_div_nhds_zero.comp L_top).const_mul C
  rw [mul_zero] at a
  filter_upwards [good_logs,a.eventually (gt_mem_nhds zero_lt_one)] with X h s
  simp only [Function.comp_apply,Real.rpow_natCast,← mul_div_assoc] at s
  rw [saving_log h.2.1]
  exact (div_lt_one (Real.rpow_pos_of_pos h.2.1 _)).mp s |>.le

theorem doubled_log (p : 0 < X) : 2*L X ≤ L (8*X^2) := by
  unfold L
  push_cast
  rw [log_mul (by norm_num) (by positivity),log_pow]
  push_cast
  linarith only [log_nonneg (by norm_num : (1:ℝ) ≤ 8)]

theorem double_flexible (h : c < 2/log 2) :
    ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, k*F X ≤ c*L X*triple X → Flexible (8*X^2) (2*k) := by
  obtain ⟨a,g,v⟩ := exists_between (max_lt h (by positivity : (0:ℝ)<2/log 2))
  obtain ⟨r,p⟩ := max_lt_iff.mp g
  have ht : Tendsto triple atTop atTop := Real.tendsto_log_atTop.comp F_top
  have t := (ht.const_mul_atTop (sub_pos.mpr r)).eventually (eventually_ge_atTop 2)
  obtain ⟨N,n⟩ := eventually_atTop.mp (flexible_range v)
  filter_upwards [t,flexible_range h,samples,eventually_ge_atTop N] with X u z m i
  intro k q
  let s := m 2 (by norm_num) le_rfl
  have y := s.high
  have d : 2 ≤ (a-c)*triple X := u
  have l : (k:ℝ) ≤ L X := (y.limits (z k q)).1
  have x : 0 < X := by linarith [s.start]
  have w := y.length_logs s.lengths.2.1 s.lengths.2.2
  have f : F (8*X^2) ≤ F X+2 := w.2.1
  have j : triple X ≤ triple (8*X^2) := w.2.2.1
  have o : 0 < triple X := y.gp
  have a' : a*(2*L X)*triple X ≤ a*L (8*X^2)*triple (8*X^2) := by
    have y' : 0 < L (8*X^2) := s.double.lp
    have := doubled_log x
    have : 0 < L X := y.lp
    gcongr
  apply n (8*X^2) (i.trans (by nlinarith))
  push_cast
  linarith only [mul_le_mul_of_nonneg_right d y.lp.le,
    mul_le_mul_of_nonneg_left f (Nat.cast_nonneg (α := ℝ) k),a',q,l]

theorem step_allowance {n : ℕ} (u : BiasRoom (L X) W n) (s : Samples X k)
    (h : 1000*F X^2 ≤ W) (p : 1 ≤ y) (v : (y:ℝ) ≤ L X^4)
    (i : j ≤ stopLayer (L X) W) :
    5*(j:ℝ)*log y * F (8*X^2) ≤ L (8*X^2) := by
  have f : 0 < F X := s.high.fp
  have z : log y ≤ 4*F X := by
    have d := log_le_log (by positivity : (0:ℝ) < y) v
    rw [log_pow] at d
    push_cast at d
    exact d
  have g := s.high.length_logs s.lengths.2.1 s.lengths.2.2
  have a : F (8*X^2) ≤ 2*F X := by
    have b : F (8*X^2) ≤ F X + 2 := g.2.1
    have r : 2 ≤ F X := by linarith [s.high.high]
    linarith only [r,b]
  calc
    _ ≤ 5*(j:ℝ)*(4*F X)*(2*F X) := by
      have := log_natCast_nonneg y
      have : 0 < F (8*X^2) := s.double.fp
      gcongr
    _ ≤ _ := by
      have l := doubled_log (by linarith [s.start] : 0 < X)
      linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) j),u.layer_le i,l,u.lp]

theorem gate_budget (u : highAt Y) (h : Flexible Y (2*k)) (p : 1 ≤ y)
    (a : 5*(j:ℝ)*log y*F Y ≤ L Y) :
    let m := stage (L Y) (F Y) (triple Y)
    (pool k).card ≤ m ∧ (2:ℝ)^(pool k).card * 52 * ((y:ℝ)^j)^5 ≤ exp (cost (F Y) m) := by
  intro m
  have d : (k:ℝ)*F Y*log 2 ≤ L Y*allowance (triple Y) := by
    change ((↑(2*k:ℕ)):ℝ)*F Y*log 2 ≤ 2*L Y*allowance (triple Y) at h
    push_cast at h
    linarith only [h]
  have e : L Y*(allowance (triple Y)+1) ≤ (m:ℝ)*F Y*log 2 := u.stage_range.2
  have z : 0 < F Y := u.fp
  have q : 0 < log 2 := by linarith [Real.log_two_gt_d9]
  have i := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr
    (show (pool k).card ≤ k from test_size _ _)) (mul_pos z q).le
  constructor
  · apply Nat.cast_le (α := ℝ) |>.mp
    apply le_of_mul_le_mul_right _ (mul_pos z q)
    linarith only [d,e,i,show 0 < L Y from u.lp]
  · rw [← log_le_log_iff (by positivity) (exp_pos _),log_exp,cost,log_mul (by positivity)
      (by positivity),log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow]
    push_cast
    apply le_of_mul_le_mul_right _ z
    linarith only [d,e,i,a,sq_nonneg (F Y),mul_le_mul_of_nonneg_right
      (log_le_log (by norm_num : (0:ℝ)<52) (by norm_num : (52:ℝ) ≤ 96)) z.le]

theorem gated_fee {P : Finset ℕ} (u : Samples X k) (t : Tame (F (8*X^2)) P)
    (r : (y:ℝ) ≤ L X^4) :
    8*((↑(8*X^2:ℕ):ℝ) * (exp (harmonicMass P) * (3*y)+1)) ≤
      (X:ℝ)^2 * L X^8 := by
  have a : 100 ≤ L X := by linarith [u.high.high,u.high.roomy]
  have l : 0 < L (8*X^2) := u.double.lp
  have m : exp (harmonicMass P) ≤ (4*L X)^2 :=
    (tame_mass u.double.toAltitude t).trans (pow_le_pow_left₀ l.le u.lengths.2.2 _)
  have b : (3136:ℝ) ≤ L X^2 := by nlinarith
  have j : 1 ≤ L X^6 := one_le_pow₀ (by linarith)
  push_cast
  calc
    _ ≤ 8*(8*(X:ℝ)^2*((4*L X)^2*(3*L X^4)+1)) := by gcongr
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left j (sq_nonneg (X:ℝ)),
        mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ (X:ℝ)^2 * L X^6)]

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {X k l r j y : ℕ} {T : Finset ℕ} {E : Edges} {w : Pattern} {W D : ℝ}

theorem conditional_layer (s : Samples X l) (q : Flexible X k) (t : Flexible (8*X^2) (2*k))
    (v : Valid X r) (o : T ⊆ pool r) (p : PrimePool y T) (a : 1 ≤ y)
    (z : (y:ℝ) ≤ L X^4) (u : BiasRoom (L X) W T.card) (d : 1000*F X^2 ≤ W)
    (sep : Disjoint (pool k) T) (h : signedOn T w) (b : E ⊆ links (primes X)) (m : Preserved k E)
    (i : j ≤ stopLayer (L X) W) :
    (2:ℝ)^k*(∑ e ∈ E, biasMass T w j e) ≤ (X:ℝ)^2*L X^8 := by
  let Y := 8*X^2
  have x := s.small
  have yp : 0 < Y := by unfold Y;positivity
  have n := s.high
  have g : highAt Y := s.double
  have c : (k:ℝ) ≤ L X := (n.limits q).1
  have valid := (n.valid (by omega) c).1
  have tame : Tame (F Y) (pool k) := (g.valid yp (c.trans s.lengths.2.1)).2.1
  obtain ⟨f,e⟩ := gate_budget g t a (step_allowance u s d a z i)
  have gr := gated_gram g.room yp tame f sep p a e
  exact (gated_mass x valid v o gr (by unfold Y;nlinarith) h b m
    (i.trans u.enough)).trans (gated_fee s tame z)

theorem layer_fee {n : ℕ} (u : BiasRoom (L X) W n) (a : (X:ℝ) ≤ 8*size X*L X) :
    ((stopLayer (L X) W:ℝ)+1)*((X:ℝ)^2*L X^8)/L X^20 ≤ (size X:ℝ)^2/W := by
  have l := u.lp
  have y := u.le
  have p : (stopLayer (L X) W:ℝ)+1 ≤ 2*L X := by linarith [u.high,u.stop_le]
  have m : 128 ≤ L X^8 := by
    have e := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) u.high 8
    linarith
  rw [div_le_div_iff₀ (by positivity) u.wp]
  calc
    _ ≤ 2*L X*((8*size X*L X)^2*L X^8)*L X := by have := u.wp;gcongr
    _ = 128 * ((size X:ℝ)^2 * L X^12) := by ring
    _ ≤ L X^8 * ((size X:ℝ)^2 * L X^12) := mul_le_mul_of_nonneg_right m (by positivity)
    _ = _ := by ring

def pairScale (X k : ℕ) := (size X:ℝ)^2/(2:ℝ)^k

theorem gated_cost (u : BiasRoom (L X) W T.card) (a : (X:ℝ) ≤ 8*size X*L X)
    (h : signedOn T w)
    (b : ∀ j ≤ stopLayer (L X) W, (2:ℝ)^k*(∑ e ∈ E, biasMass T w j e) ≤ (X:ℝ)^2*L X^8) :
    (∑ e ∈ E, biasCost (L X) W (sync T w e)) ≤
      E.card * (72/W) + pairScale X k/W := by
  have c := u.lp
  let J := range (stopLayer (L X) W+1)
  have t : (2:ℝ)^k * (∑ j ∈ J, ∑ e ∈ E, biasMass T w j e) ≤
      ((stopLayer (L X) W:ℝ)+1)*((X:ℝ)^2*L X^8) := by
    rw [mul_sum]
    apply (sum_le_sum (s := J) (fun j i => b j (Nat.le_of_lt_succ (mem_range.mp i)))).trans
    rw [sum_const,nsmul_eq_mul,show J.card = _ from card_range _,Nat.cast_add,Nat.cast_one]
  apply (sum_le_sum fun e (_ : e ∈ E) => u.pointwise h e).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_div,sum_comm]
  apply add_le_add le_rfl
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^k)
  rw [← mul_div_assoc,← mul_div_assoc,pairScale,mul_div_cancel₀ _ (by positivity)]
  exact (div_le_div_of_nonneg_right t (by positivity)).trans (layer_fee u a)

structure Conditioned (X k : ℕ) (T : Finset ℕ) (W B : ℝ) : Prop extends PoolControl X T W B where
  selective : ∀ {w : Pattern} {E : Edges}, signedOn T w → E ⊆ links (primes X) →
    Preserved k E → (∑ e ∈ E, biasCost (L X) W (sync T w e)) ≤
      E.card * (72/W) + pairScale X k/W

theorem conditional_pool {η c : ℝ} (p : 0 < η) (a : η ≤ 1) (h : c < 2/log 2) :
    ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, k*F X ≤ c*L X*triple X →
      ∀ T : Finset ℕ, FullPool η X T → Disjoint (pool k) T →
        Conditioned X k T (saving (columnPower η) X) ((X:ℝ)^(1-columnPower η)) := by
  filter_upwards [full_control p a,flexible_range h,double_flexible h,samples,good_logs,
    power_over_log (columnPower_pos p) 2 1000] with X b g q s y r
  intro k i T v j
  have e := b T v
  obtain ⟨_,l,n,t,u,o,w,d⟩ := v
  have l' := pool_y y.2.2 y.2.1 w a d
  have m := s 2 (by norm_num) le_rfl
  exact ⟨e,fun z h v => gated_cost e.room m.count z (fun _ f =>
    conditional_layer m (g k i) (q k i) t u o w l' e.room r j z h v f)⟩

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

def suffixPool (η : ℝ) (X k : ℕ) :=
  pool (longPrefix η X) \ (range k).image primeCol

variable {X k : ℕ} {η c : ℝ}

theorem prefix_disjoint (η : ℝ) (X k : ℕ) : Disjoint (pool k) (suffixPool η X k) :=
  disjoint_left.mpr fun _ i j => (mem_sdiff.mp j).2 (mem_filter.mp i).1

theorem suffix_mem {p : ℕ} (u : p ∈ suffixPool η X k) :
    ∃ i, k ≤ i ∧ i < longPrefix η X ∧ primeCol i = p := by
  obtain ⟨a,b⟩ := mem_sdiff.mp u
  obtain ⟨i,j,e⟩ := mem_image.mp (mem_filter.mp a).1
  exact ⟨i,le_of_not_gt fun h => b (mem_image.mpr ⟨i,mem_range.mpr h,e⟩),mem_range.mp j,e⟩

theorem suffix_full (p : 0 < η) (a : η ≤ 1) :
    ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, (k:ℝ) ≤ 4*L X → FullPool η X (suffixPool η X k) := by
  filter_upwards [standard_pool p a,F_top.eventually (eventually_ge_atTop 32),
    L_top.eventually (eventually_ge_atTop 10)] with X g z l
  intro k b
  obtain ⟨_,r,y,v,s,h,m,t⟩ := g
  refine ⟨?_,r,y,v,sdiff_subset.trans s,h.mono sdiff_subset,m,t⟩
  let P := pool (longPrefix η X)
  have j : P.card ≤ (suffixPool η X k).card + k := by
    have d : ((range k).image primeCol).card ≤ k := card_image_le.trans_eq (card_range _)
    have e := card_le_card (show P ⊆ suffixPool η X k ∪ (range k).image primeCol from by
      intro q i
      by_cases w : q ∈ (range k).image primeCol
      · exact mem_union_right _ w
      exact mem_union_left _ (mem_sdiff.mpr ⟨i,w⟩))
    exact (e.trans (card_union_le _ _)).trans (Nat.add_le_add_left d _)
  have q : (longPrefix η X:ℝ) ≤ (suffixPool η X k).card+k+1 := by
    exact_mod_cast (pool_card _).trans (Nat.add_le_add_right j _)
  have lower : L X^(2+η) ≤ (longPrefix η X:ℝ) := Nat.le_ceil _
  have v' : L X^2 ≤ L X^(2+η) := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have i : L X^(2+η) ≤ 2*(suffixPool η X k).card := by nlinarith
  change 16*L X^(2+η) ≤ ((suffixPool η X k).card:ℝ) * F X
  linarith only [i,mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α := ℝ) (suffixPool η X k).card)]

theorem suffix_control (p : 0 < η) (a : η ≤ 1) (h : c < 2/log 2) :
    ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, k*F X ≤ c*L X*triple X →
      Conditioned X k (suffixPool η X k) (saving (columnPower η) X) ((X:ℝ)^(1-columnPower η)) := by
  filter_upwards [conditional_pool p a h,suffix_full p a,flexible_range h,height_eventually]
    with X b g y u
  intro k i
  have d : (k:ℝ) ≤ L X := (u.limits (y k i)).1
  exact b k i _ (g k (by linarith [Nat.cast_nonneg (α := ℝ) k])) (prefix_disjoint _ _ _)

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {X k d : ℕ} {T Q : Finset ℕ} {W B M : ℝ} {E : Edges} {w : Pattern}

structure LinkBudget (X k d : ℕ) (W B M : ℝ) : Prop where
  size : pairScale X k ≤ M
  length : (d:ℝ) ≤ 4*L X
  rare : B*((2:ℝ)^d*exp (4*L X/W)) ≤ M/W

theorem Conditioned.short (v : Conditioned X k T W B) (z : pairScale X k ≤ M)
    (a : E ⊆ links (primes X)) (g : Preserved k E) (p : (E.card:ℝ) ≤ M) (h : signedOn T w) :
    (∑ e ∈ E, biasCost (L X) W (sync T w e)) ≤ 73*M/W := by
  have y := v.room.wp
  apply (v.selective h a g).trans
  rw [← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right (by linarith) y.le

theorem Conditioned.row_error (v : Conditioned X k T W B) (m : LinkBudget X k d W B M)
    (s : Pruned X T Q W B) (a : E ⊆ links Q) (g : Preserved k E) (p : (E.card:ℝ) ≤ M)
    (e : Edge) (i : e ∈ E) :
    (∑ l ∈ E, ∑ f : Trial T d, (keptWeight e f-1)*(keptWeight l f-1)) ≤
      trials T d * (E.card * (2*biasCost (L X) W (edgeBias T e)) + 220*M/W) := by
  have h := a.trans (links_mono s.1)
  have r := v.short m.size h g p (signedOn.ones T)
  have t := v.short m.size h g p (show signedOn T (signsOf e) from fun _ _ => signs_sq _ _)
  have x := (v.exceptional h d e).trans m.rare
  apply (sum_le_sum (fun w j => trial_mixed m.length v.room.lp.le v.room.wp
    (s.unit (a i)) (s.unit (a j)))).trans
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (trials_nonneg _ _)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,edgeBias]
  simp only [div_eq_mul_inv] at r t x ⊢
  linarith only [r,t,x]

theorem Conditioned.variance (v : Conditioned X k T W B) (m : LinkBudget X k d W B M)
    (s : Pruned X T Q W B) (a : E ⊆ links Q) (g : Preserved k E) (p : (E.card:ℝ) ≤ M) :
    (∑ f : Trial T d, (directError E f)^2) ≤ trials T d * (366*M^2/W) := by
  have r := v.short m.size (a.trans (links_mono s.1)) g p (signedOn.ones T)
  have b : (∑ f : Trial T d, (directError E f)^2) =
      ∑ e ∈ E, ∑ l ∈ E, ∑ f : Trial T d, (keptWeight e f-1)*(keptWeight l f-1) := by
    simp only [direct_sum,sq,sum_mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [b]
  apply (sum_le_sum (fun e j => v.row_error m s a g p e j)).trans
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (trials_nonneg _ _)
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_const,nsmul_eq_mul]
  have t := mul_le_mul_of_nonneg_right p (div_nonneg ((Nat.cast_nonneg _).trans p) v.room.wp.le)
  unfold edgeBias
  simp only [div_eq_mul_inv] at r t ⊢
  linarith only [mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (α := ℝ) E.card),t]

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {T A B Q : Finset ℕ} {k d q r : ℕ}

def continued (k : ℕ) (f : Trial T d) : Table := fun q i =>
  if i < k then primeTable q i else columnTable f q (i-k)

def front (k : ℕ) (E : Edges) :=
  E.filter fun e => row primeTable k e.2 = row primeTable k e.1

def batch (k : ℕ) (A B : Finset ℕ) := front k (A ×ˢ B)

def selected (k : ℕ) (A : Finset ℕ) (q : ℕ) :=
  A.filter fun r => row primeTable k r = row primeTable k q

theorem continued_eq (k : ℕ) (f : Trial T d) (q r : ℕ) :
    row (continued k f) (k+d) q = row (continued k f) (k+d) r ↔
      row primeTable k q = row primeTable k r ∧ row (columnTable f) d q = row (columnTable f) d r := by
  constructor
  · intro e
    constructor
    · funext i
      have z := congrFun e ⟨i.val,i.isLt.trans_le (Nat.le_add_right _ _)⟩
      simpa only [row,continued,ite_eq_left i.isLt] using z
    · funext i
      have z := congrFun e ⟨k+i.val,Nat.add_lt_add_left i.isLt k⟩
      simpa only [row,continued,ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)),
        Nat.add_sub_cancel_left] using z
  · rintro ⟨a,b⟩
    funext i
    simp only [row,continued]
    by_cases u : i.val < k
    · rw [ite_eq_left u,ite_eq_left u]
      exact congrFun a ⟨i.val,u⟩
    rw [ite_eq_right u,ite_eq_right u]
    exact congrFun b ⟨i.val-k,by omega⟩

theorem front_sub (k : ℕ) (E : Edges) : front k E ⊆ E := filter_subset _ _

theorem front_preserved (k : ℕ) (E : Edges) : Preserved k (front k E) :=
  fun _ i => (mem_filter.mp i).2.symm

theorem batch_card (k : ℕ) (A B : Finset ℕ) :
    (batch k A B).card = edges (row primeTable k) A B := retained_product _ _ _

theorem batch_links (k : ℕ) (a : A ⊆ Q) (b : B ⊆ Q) (z : Disjoint A B) :
    batch k A B ⊆ links Q := by
  intro e i
  obtain ⟨x,y⟩ := mem_product.mp (mem_filter.mp i).1
  exact mem_links.mpr ⟨a x,b y,fun t => disjoint_left.mp z x (t.symm ▸ y)⟩

theorem retained_front (k : ℕ) (f : Trial T d) (E : Edges) :
    retained (row (columnTable f) d) (front k E) =
      retained (row (continued k f) (k+d)) E := by
  simp only [retained,front,filter_filter,continued_eq]

theorem continued_edges (k : ℕ) (f : Trial T d) (A B : Finset ℕ) :
    retained (row (columnTable f) d) (batch k A B) =
      edges (row (continued k f) (k+d)) A B := by
  rw [batch,retained_front,retained_product]

theorem selected_freq (k : ℕ) (f : Trial T d) (A : Finset ℕ) (q : ℕ) :
    freq (row (continued k f) (k+d)) A (row (continued k f) (k+d) q) =
      freq (row (columnTable f) d) (selected k A q) (row (columnTable f) d q) := by
  simp only [freq,selected,filter_filter,continued_eq]

theorem batch_sum (k : ℕ) (A B : Finset ℕ) (g : ℕ → ℕ → ℝ) :
    (∑ e ∈ batch k A B, g e.1 e.2) = ∑ q ∈ A, ∑ r ∈ selected k B q, g q r := by
  simp only [batch,front,selected,sum_filter,sum_product]

end
end GoldbachResearchTail.PF06.Balance
