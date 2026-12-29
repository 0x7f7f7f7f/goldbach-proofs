import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.MidBasis
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- OAI.NumberTheory.RankCircuits.Analytic.Zeta.Point
-- OAI.NumberTheory.RankCircuits.Ramp.Digits
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Ramp
open NSA Growth ScaleSeq Igneous
variable (E : EC.Env)
def bitMass : (fixed ℝ) := 2 * primeLog E
def bitDepth (j : (fixed ℕ)) : (fixed ℝ) :=
  (j+1 : (fixed ℝ)) * bitMass E
def length (p : (fixed ℝ)) : (fixed ℕ) := hnfloor (p / bitMass E)
open ShelfModel
theorem bitMass_pos : 0 < bitMass E := by
  exact mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one (primeLog_size E).1)
private lemma floor42 {j : Stage} {x : fixed ℝ} {a : Sample → ℝ} (h : Rep j x a) :
    Rep j (hnfloor x) (fun i => ⌊a i⌋₊) := by
  unfold hnfloor
  exact rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h)
theorem length_mono {p q : (fixed ℝ)} (h : p ≤ q) : length E p ≤ length E q := by
  obtain ⟨j,_,_,_,a,b,c⟩ := reps3 p q (bitMass E)
  exact (ple (floor42 (pd a c)) (floor42 (pd b c))).mpr
    ((((ple a b).mp h).and ((plt (pz j) c).mp (bitMass_pos E))).mono
      fun _ v => Nat.floor_mono (div_le_div_of_nonneg_right v.1 v.2.le))
theorem length_spec {p : (fixed ℝ)} (h : 0 ≤ p) :
    length E p * bitMass E ≤ p ∧ p < (length E p + 1 : (fixed ℝ)) * bitMass E := by
  obtain ⟨j,P,M,a,b⟩ := pair_rep_hy p (bitMass E)
  have u := (plt (pz j) b).mp (bitMass_pos E)
  have t := phnat (α:=ℝ) (floor42 (pd a b))
  constructor
  · apply (ple (pm t b) a).mpr
    filter_upwards [u,(ple (pz j) a).mp h] with i hi hp
    exact (le_div_iff₀ hi).mp (Nat.floor_le (div_nonneg hp hi.le))
  · apply (plt a (pm (pa t (po j)) b)).mpr
    filter_upwards [u] with i hi
    exact (div_lt_iff₀ hi).mp (Nat.lt_floor_add_one _)
theorem lt_length (j : (fixed ℕ)) (p : (fixed ℝ)) :
    j < length E p ↔ bitDepth E j ≤ p := by
  obtain ⟨l,P,M,a,b⟩ := pair_rep_hy p (bitMass E)
  obtain ⟨r,J,c⟩ := (rep_std l ℕ).exists_rep j
  have u := a.reidx r
  have v := b.reidx r
  have d := (plt (pz r.stage) v).mp (bitMass_pos E)
  refine (plt c (floor42 (pd u v))).trans (Iff.trans ?_
    (ple (pm (pa (phnat (α:=ℝ) c) (po _)) v) u).symm)
  constructor
  · intro h
    filter_upwards [d,h] with i hi g
    have e := (Nat.le_floor_iff' (Nat.succ_ne_zero (J i))).mp g
    rw [Nat.cast_succ] at e
    exact (le_div_iff₀ hi).mp e
  · intro h
    filter_upwards [d,h] with i hi g
    apply Nat.le_floor (n := J i + 1)
    rw [Nat.cast_add,Nat.cast_one]
    exact (le_div_iff₀ hi).mpr g
theorem length_le {n : (fixed ℕ)} {p : (fixed ℝ)} (h : p ≤ n * bitMass E) : length E p ≤ n := by
  obtain ⟨l,_,_,a,b⟩ := pair_rep_hy p (bitMass E)
  obtain ⟨r,J,c⟩ := (rep_std l ℕ).exists_rep n
  have u := a.reidx r
  have v := b.reidx r
  apply (ple (floor42 (pd u v)) c).mpr
  filter_upwards [(plt (pz r.stage) v).mp (bitMass_pos E),
    (ple u (pm (phnat c) v)).mp h] with i hi g
  exact Nat.floor_le_of_le ((div_le_iff₀ hi).mpr g)
def theta (p : (fixed ℝ)) (j : (fixed ℕ)) : (fixed ℝ) :=
  temp (p - bitDepth E j)
def due (p : (fixed ℝ)) (j : (fixed ℕ)) : (fixed ℝ) :=
  gain - theta E p j
theorem theta_bounds (p : (fixed ℝ)) (j : (fixed ℕ)) :
    0 ≤ theta E p j ∧ theta E p j ≤ gain :=
  temp_bounds _
private theorem reads42 {A B : Type} {a : A → ℝ} {b : B → ℝ}
    {u : Prog.Env A} {v : Prog.Env B}
    {e : Prog.Fits A (fun _ => ℝ) a u (fixed ℝ)}
    {d : Prog.Fits B (fun _ => ℝ) b v (fixed ℝ)}
    {j : Stage} {X : Sample → A} {Y : Sample → B}
    (h : Prog.Models j u X) (k : Prog.Models j v Y)
    (t : ∀ᶠ i in base j, a (X i) = b (Y i)) :
    Prog.read A (fun _ => ℝ) a u (fixed ℝ) e = Prog.read B (fun _ => ℝ) b v (fixed ℝ) d :=
  ((rep_read A (fun _ => ℝ) a u (fixed ℝ) e X h).eq_iff
    (rep_read B (fun _ => ℝ) b v (fixed ℝ) d Y k)).mpr t
private theorem mass42 (j : Stage) :
    Rep j (bitMass E) (fun _ => (2:ℝ) * Real.log (E.ℓ:ℝ)) :=
  pm (rep_std j (2:ℝ)) (Lift.rep_map Real.log (rep_std j (E.ℓ:ℝ)))
theorem theta_eq (p : (fixed ℝ)) (j : (fixed ℕ)) :
    theta E p j = gain *
      (Prog.read _ (fun _ => ℝ)
        (fun η => η.1.1.2.avg (fun i => if η.2 < η.1.2 i then 1 else 0))
        (Prog.push _ (fun _ => ℕ) _ (Prog.push _ (fun _ => ℕ → ℕ) _
          (Prog.push Unit (fun _ => Leaf.Tree) _ Prog.empty tree)
          (opack (fun i => length E (p - stamp i)))) j) (fixed ℝ)
        (doneClose _ _ (fun _ => dischargeFixed _ _ _ tree _ (rep_std _ Leaf.Tree)
          (fun _ ht => dischargeFixed _ _ _ (opack (fun i => length E (p - stamp i))) _
            (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _
              (models_push _ _ _ _ _ _ _ models_empty (rep_std _ ℕ)) (rep_std _ ℕ)))
            (fun _ hk => dischargeFixed _ _ _ j _ (rep_std _ ℕ)
              (fun _ hj => doneBase _ _ (Prog.fits _ _ _ _ _ _
                (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
                  (models_push _ _ _ _ _ _ _ models_empty ht) hk) hj) (rep_std _ ℝ)))))))) := by
  have coeff (x : fixed ℝ) : temp x = gain *
      (Prog.read _ (fun _ => ℝ)
        (fun η => η.1.1.2.avg (fun i => if η.1.2 i ≤ η.2 then 1 else 0))
        (Prog.push _ (fun _ => ℝ) _ (Prog.push _ (fun _ => ℕ → ℝ) _
          (Prog.push Unit (fun _ => Leaf.Tree) _ Prog.empty tree)
          stamp) x) (fixed ℝ)
        (doneClose _ _ (fun _ => dischargeFixed _ _ _ tree _ (rep_std _ Leaf.Tree)
          (fun _ ht => dischargeFixed _ _ _ stamp _
            (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _
              (models_push _ _ _ _ _ _ _ models_empty (rep_std _ ℕ)) (rep_std _ ℝ)))
            (fun _ hk => dischargeFixed _ _ _ x _ (rep_std _ ℝ)
              (fun _ hj => doneBase _ _ (Prog.fits _ _ _ _ _ _
                (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
                  (models_push _ _ _ _ _ _ _ models_empty ht) hk) hj) (rep_std _ ℝ)))))))) := temp_eq x
  rw [theta, coeff]
  apply congrArg (gain * ·)
  obtain ⟨l,J,P,hj,hp⟩ := pair_rep_hy j p
  obtain ⟨r,S,hs⟩ := (rep_arr (rep_std l ℕ) (rep_std l ℝ)).exists_rep stamp
  obtain ⟨s,T,ht⟩ := (rep_std r.stage Leaf.Tree).exists_rep tree
  have j' := (hj.reidx r).reidx s
  have p' := (hp.reidx r).reidx s
  have d := hs.reidx s
  have m := mass42 E s.stage
  have v : Rep s.stage (opack (fun i => length E (p - stamp i)))
      (fun k i => ⌊(P (r (s k)) - S (s k) i) / (2 * Real.log (E.ℓ:ℝ))⌋₊) := by
    refine opack_rep _ _ _ _ _ _ (rep_std _ ℕ) (rep_std _ ℕ) ?_
    intro i e I h
    exact floor42 (pd (ps (p'.reidx e)
      (rep_ieval (rep_std _ ℕ) (rep_std _ ℝ) (d.reidx e) h)) (m.reidx e))
  have b := ps p' (pm (pa (phnat (α:=ℝ) j') (po _)) m)
  have mt := models_push Unit (fun _ => Leaf.Tree) (fixed Leaf.Tree) Prog.empty tree (fun _ => ()) T models_empty ht
  refine reads42 (j:=s.stage)
    (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ mt d) b)
    (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ mt v) j') ?_
  filter_upwards [(plt (pz _) m).mp (bitMass_pos E)] with k hk
  apply congrArg (T k).avg
  funext i
  try dsimp only
  have e : J (r (s k)) < ⌊(P (r (s k)) - S (s k) i) / (2 * Real.log (E.ℓ:ℝ))⌋₊ ↔
    S (s k) i ≤ P (r (s k)) - (J (r (s k)) + 1 : ℝ) * (2 * Real.log (E.ℓ:ℝ)) := by
    rw [← Nat.succ_le_iff, Nat.le_floor_iff' (Nat.succ_ne_zero _),
      Nat.cast_succ,le_div_iff₀ hk]
    constructor <;> intro <;> linarith
  exact if_congr e.symm rfl rfl
theorem due_spec (p : (fixed ℝ)) (j : (fixed ℕ)) :
    due E p j = gain - theta E p j := rfl
theorem due_bounds (p : (fixed ℝ)) (j : (fixed ℕ)) :
    0 ≤ due E p j ∧ due E p j ≤ gain :=
  ⟨sub_nonneg.mpr (theta_bounds E p j).2,sub_le_self _ (theta_bounds E p j).1⟩
theorem theta_mono {p q : (fixed ℝ)} (h : p ≤ q) (j : (fixed ℕ)) :
    theta E p j ≤ theta E q j :=
  temp_mono (by nlinarith)
theorem due_mono {p q : (fixed ℝ)} (h : p ≤ q) (j : (fixed ℕ)) :
    due E q j ≤ due E p j := sub_le_sub_left (theta_mono E h j) gain
theorem theta_dark {p : (fixed ℝ)} {j : (fixed ℕ)} (h : p < bitDepth E j) :
    theta E p j = 0 :=
  temp_zero (by nlinarith)
theorem theta_bright {p : (fixed ℝ)} {j : (fixed ℕ)}
    (h : bitDepth E j ≤ p - (Igneous.W + cutoff)) :
    theta E p j = gain :=
  temp_full (by nlinarith)
theorem due_dark {p : (fixed ℝ)} {j : (fixed ℕ)} (h : p < bitDepth E j) :
    due E p j = gain := by rw [due, theta_dark E h, sub_zero]
theorem due_bright {p : (fixed ℝ)} {j : (fixed ℕ)}
    (h : bitDepth E j ≤ p - (Igneous.W + cutoff)) :
    due E p j = 0 := by rw [due, theta_bright E h, sub_self]
def digits (n : (fixed ℕ)) (f : (fixed ℕ) → (fixed ℝ)) : (fixed ℝ) :=
  (Prog.read _ (fun ρ => ℝ) (fun ρ => Finset.sum (Finset.range ρ.1.2) (fun j => (ρ.2 j) * ((↑2 : ℝ) * (Real.log (↑(EC.Base.ℓ (EC.Env.toBase E)) : ℝ))))) (Prog.push _ (fun ρ => ℕ → ℝ) _ (Prog.push Unit (fun ρ => ℕ) _ Prog.empty n) (opack f)) (fixed ℝ) (doneClose _ _ (fun j3 => dischargeFixed _ _ _ (opack f) _ (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (rep_std _ ℕ)) (rep_std _ ℝ))) (fun y4 h5 => dischargeFixed _ _ _ n _ (rep_std _ ℕ) (fun y6 h7 => doneBase _ _ (Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h7) h5) (rep_std _ ℝ)))))))
private theorem digs42 {j : Stage} {n : fixed ℕ} {N : Sample → ℕ}
    {f : fixed ℕ → fixed ℝ} {F : Sample → ℕ → ℝ}
    (h : Rep j n N) (u : Rep j (opack f) F) :
    Rep j (digits E n f) (fun i => ∑ k ∈ Finset.range (N i), F i k * (2 * Real.log (E.ℓ:ℝ))) := by
  unfold digits
  exact rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
    (models_push _ _ _ _ _ _ _ models_empty h) u)
private theorem slice (n a b : ℕ) (m u : ℝ) (f : ℕ → ℝ)
    (m0 : 0 ≤ m) (ab : a ≤ b) (bn : b ≤ n)
    (mid : ∀ j, a ≤ j → j < b → f j ≤ u)
    (out : ∀ j, j < n → j < a ∨ b ≤ j → f j ≤ 0) :
    ∑ j ∈ Finset.range n, f j * m ≤ (b - (a:ℝ)) * m * u := by
  let s := Finset.Ico a b
  have sub : s ⊆ Finset.range n := fun _ h =>
    Finset.mem_range.mpr ((Finset.mem_Ico.mp h).2.trans_le bn)
  calc
    _ ≤ ∑ j ∈ s, f j * m := by
      rw [← neg_le_neg_iff, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum_of_subset_of_nonneg sub (fun j hj h => ?_)
      rw [Finset.mem_range] at hj
      unfold s at h; rw [Finset.mem_Ico] at h
      apply neg_nonneg.mpr
      exact mul_nonpos_of_nonpos_of_nonneg (out _ hj (by omega)) m0
    _ ≤ ∑ _j ∈ s, u * m := Finset.sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_right
        (mid _ (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2) m0
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.cast_sub ab]; ring
private theorem slice' {n a b : (fixed ℕ)} {u : (fixed ℝ)} {f : (fixed ℕ) → (fixed ℝ)}
    (leg : ∀ i, f i = opack f i) (ab : a ≤ b) (bn : b ≤ n)
    (mid : ∀ j, a ≤ j → j < b → f j ≤ u)
    (out : ∀ j, j < n → j < a ∨ b ≤ j → f j ≤ 0) :
    digits E n f ≤ (b - (a:(fixed ℝ))) * bitMass E * u := by
  obtain ⟨j,N,A,B,v,t,w⟩ := reps3 n a b
  obtain ⟨r,U,y⟩ := (rep_std j ℝ).exists_rep u
  obtain ⟨s,F,z⟩ := (rep_arr (rep_std r.stage ℕ) (rep_std _ ℝ)).exists_rep (opack f)
  have hn := (v.reidx r).reidx s
  have ha := (t.reidx r).reidx s
  have hb := (w.reidx r).reidx s
  have hu := y.reidx s
  let nn i := N (r (s i))
  let aa i := A (r (s i))
  let bb i := B (r (s i))
  have e : Tr s.stage (∀ k, a ≤ k → k < b → f k ≤ u)
      (fun i => ∀ k, aa i ≤ k → k < bb i → F i k ≤ U (s i)) := by
    refine tr_all _ _ _ _ (rep_std _ ℕ) ?_
    intro k l d h
    rw [leg k]
    exact tr_arrow _ _ _ _ (ple (ha.reidx l) h) (tr_arrow _ _ _ _
      (plt h (hb.reidx l)) (ple (rep_ieval (rep_std _ ℕ) (rep_std _ ℝ) (z.reidx l) h) (hu.reidx l)))
  have g : Tr s.stage (∀ k, k < n → k < a ∨ b ≤ k → f k ≤ 0)
      (fun i => ∀ k, k < nn i → k < aa i ∨ bb i ≤ k → F i k ≤ 0) := by
    refine tr_all _ _ _ _ (rep_std _ ℕ) ?_
    intro k l d h
    rw [leg k]
    exact tr_arrow _ _ _ _ (plt h (hn.reidx l)) (tr_arrow _ _ _ _
      (tr_or _ _ _ _ (plt h (ha.reidx l)) (ple (hb.reidx l) h))
      (ple (rep_ieval (rep_std _ ℕ) (rep_std _ ℝ) (z.reidx l) h) (pz _)))
  have m := mass42 E s.stage
  apply (ple (digs42 E hn z) (pm (pm (ps (phnat hb) (phnat ha)) m) hu)).mpr
  filter_upwards [(ple (pz _) m).mp (bitMass_pos E).le,(ple ha hb).mp ab,
    (ple hb hn).mp bn,e.mp mid,g.mp out] with i h0 h1 h2 h3 h4
  exact slice (nn i) (aa i) (bb i) _ _ (F i) h0 h1 h2 h3 h4
theorem digits_upper {n : (fixed ℕ)} {f : (fixed ℕ) → (fixed ℝ)} {a b u : (fixed ℝ)}
    (leg : ∀ i, f i = opack f i) (a0 : 0 ≤ a) (ab : a ≤ b) (bn : b ≤ n * bitMass E)
    (p : 0 ≤ u)
    (mid : ∀ j, a < bitDepth E j → bitDepth E j ≤ b → f j ≤ u)
    (out : ∀ j, j < n → bitDepth E j ≤ a ∨ b < bitDepth E j → f j ≤ 0) :
    digits E n f ≤ (b-a+bitMass E)*u := by
  refine (slice' E (u:=u) leg (length_mono E ab) (length_le E bn) ?_ ?_).trans ?_
  · intro j lo hi
    exact mid j (by rwa [← not_le, ← lt_length, not_lt]) ((lt_length ..).mp hi)
  · intro j jn jb
    apply out j jn
    rwa [← not_le, ← lt_length, ← lt_length, not_lt]
  · apply mul_le_mul_of_nonneg_right _ p
    nlinarith [length_spec E a0,length_spec E (a0.trans ab)]
theorem digits_lower {n : (fixed ℕ)} {f : (fixed ℕ) → (fixed ℝ)} {a b u : (fixed ℝ)}
    (leg : ∀ i, f i = opack f i) (a0 : 0 ≤ a) (ab : a ≤ b) (bn : b ≤ n * bitMass E)
    (p : 0 ≤ u)
    (mid : ∀ j, a < bitDepth E j → bitDepth E j ≤ b → u ≤ f j)
    (nn : ∀ j, 0 ≤ f j) :
    (b-a-bitMass E)*u ≤ digits E n f := by
  obtain ⟨j,N,v⟩ := exists_rep_hy n
  obtain ⟨r,F,z⟩ := (rep_arr (rep_std j ℕ) (rep_std _ ℝ)).exists_rep (opack f)
  have zn : Rep r.stage (opack (fun i => -f i)) (fun i k => -F i k) := by
    refine opack_rep _ _ _ _ _ _ (rep_std _ ℕ) (rep_std _ ℝ) ?_
    intro k l d h
    rw [leg k]
    exact pn (rep_ieval (rep_std _ ℕ) (rep_std _ ℝ) (z.reidx l) h)
  have lg (i : fixed ℕ) : -f i = opack (fun k => -f k) i := by
    obtain ⟨s,_,h⟩ := (rep_std r.stage ℕ).exists_rep i
    rw [leg i]
    exact (pn (rep_ieval (rep_std _ ℕ) (rep_std _ ℝ) (z.reidx s) h)).unique
      (rep_ieval (rep_std _ ℕ) (rep_std _ ℝ) (zn.reidx s) h)
  have eq : digits E n (fun j => -f j) = - digits E n f := by
    apply ((digs42 E (v.reidx r) zn).eq_iff (pn (digs42 E (v.reidx r) z))).mpr
    exact Filter.Eventually.of_forall fun i => by simp only [neg_mul,Finset.sum_neg_distrib]
  rw [← neg_le_neg_iff, ← eq, ← mul_neg]
  refine (slice' E (u:= -u) lg (length_mono E ab) (length_le E bn) ?_ ?_).trans ?_
  · intro j lo hi
    exact neg_le_neg (mid j (by rwa [← not_le, ← lt_length, not_lt]) ((lt_length ..).mp hi))
  · exact fun j _ _ => neg_nonpos.mpr (nn j)
  · apply mul_le_mul_of_nonpos_right _ (neg_nonpos.mpr p)
    nlinarith [length_spec E a0,length_spec E (a0.trans ab)]
end OAI.NumberTheory.RankCircuits.Ramp
end
end
-- OAI.NumberTheory.RankCircuits.Analytic.Zeta.Charge
section
noncomputable section
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Zeta
namespace OAI_S2Pin.NumberTheory.RankCircuits.Zeta
open Real MeasureTheory Point Set
open scoped ENNReal
lemma continuous_ep : Continuous ep :=
  OAI.NumberTheory.RankCircuits.Zeta.continuous_ep
variable (K : Type*) [Field K] [NumberField K]
variable {f : ℝ → ℝ≥0∞}
lemma lintegral_haar_shift (hf : Measurable f) (a : ℝ) :
    (∫⁻ t, f (a+t) ∂(haar K)) = ∫⁻ t, f t ∂(haar K) :=
  OAI.NumberTheory.RankCircuits.Zeta.lintegral_haar_shift K hf a
lemma sweep_ge_one (p : Point K) (h : b p ≤ -1) :
    1 ≤ sweep W p :=
  OAI.NumberTheory.RankCircuits.Zeta.sweep_ge_one K p h
lemma haar_patch :
    haar K (Ioo (-2) (-1)) ≤ ep 4 * moment K 2 :=
  OAI.NumberTheory.RankCircuits.Zeta.haar_patch K
lemma haar_eq (h : moment K 2 < ⊤) :
    haar K = ENNReal.ofReal (pole K) • volume :=
  OAI.NumberTheory.RankCircuits.Zeta.haar_eq K h
end OAI_S2Pin.NumberTheory.RankCircuits.Zeta
end
end
-- OAI.NumberTheory.RankCircuits.Ramp.Stroke
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Ramp
open NSA Growth ScaleSeq Igneous ShelfModel Transfer
private theorem pack42 {f : fixed ℕ → fixed ℝ} {l : Stage} (g : Sample → ℕ → ℝ)
    (h : ∀ (i : fixed ℕ) (e : Reidx l) (I : Sample → ℕ), Rep e.stage i I →
      Rep e.stage (f i) (fun k => g (e k) (I k))) :
    ∀ i, f i = opack f i := by
  have w := opack_rep (fixed ℕ) (fixed ℝ) f _ _ g (rep_std l ℕ) (rep_std _ ℝ) h
  intro i
  obtain ⟨e,I,d⟩ := (rep_std l ℕ).exists_rep i
  exact (h i e I d).unique (rep_ieval (rep_std _ ℕ) (rep_std _ ℝ) (w.reidx e) d)
private theorem const42 (a : fixed ℝ) : ∀ i : fixed ℕ, a = opack (fun _ : fixed ℕ => a) i := by
  obtain ⟨l,A,h⟩ := exists_rep_hy a
  exact pack42 (f:=fun _ => a) (l:=l) (fun i _ => A i) fun _ e _ _ => h.reidx e
private theorem pair42 (op : ℝ → ℝ → ℝ) {f g : fixed ℕ → fixed ℝ}
    (h : ∀ i, f i = opack f i) (k : ∀ i, g i = opack g i) :
    ∀ i, Lift.map₂ op (f i) (g i) = opack (fun a => Lift.map₂ op (f a) (g a)) i := by
  obtain ⟨r,F,u⟩ := (rep_arr (rep_std Stage.first ℕ) (rep_std _ ℝ)).exists_rep (opack f)
  obtain ⟨s,G,v⟩ := (rep_arr (rep_std r.stage ℕ) (rep_std _ ℝ)).exists_rep (opack g)
  refine pack42 (f:=fun i => Lift.map₂ op (f i) (g i)) (l:=s.stage)
    (fun a b => op (F (s a) b) (G a b)) ?_
  intro i e I d
  rw [h i,k i]
  exact Lift.rep_map₂ op
    (rep_ieval (rep_std _ ℕ) (rep_std _ ℝ) ((u.reidx s).reidx e) d)
    (rep_ieval (rep_std _ ℕ) (rep_std _ ℝ) (v.reidx e) d)
private theorem sq42 {f : fixed ℕ → fixed ℝ} (h : ∀ i, f i = opack f i) :
    ∀ i, f i ^ 2 = opack (fun j => f j ^ 2) i := by
  simp only [pow_two]
  exact pair42 (· * ·) h h
private theorem theta42 (E : EC.Env) (p : fixed ℝ) :
    ∀ i, theta E p i = opack (theta E p) i := by
  obtain ⟨l,P,u⟩ := exists_rep_hy p
  obtain ⟨s,T,v⟩ := (rep_arr (rep_std l ℝ) (rep_std _ ℝ)).exists_rep temp
  refine pack42 (f:=theta E p) (l:=s.stage)
    (fun a b => T a (P (s a) - (b + 1 : ℝ) * (2 * Real.log (E.ℓ:ℝ)))) ?_
  intro i e I d
  exact rep_ieval (rep_std _ ℝ) (rep_std _ ℝ) (v.reidx e)
    (ps ((u.reidx s).reidx e) (pm (pa (phnat (α:=ℝ) d) (po _)) (mass42 E e.stage)))
private theorem due42 (E : EC.Env) (p : fixed ℝ) :
    ∀ i, due E p i = opack (due E p) i :=
  pair42 (· - ·) (const42 gain) (theta42 E p)
private theorem mono42 (E : EC.Env) (n : fixed ℕ) {f g : fixed ℕ → fixed ℝ}
    (h : ∀ i, f i = opack f i) (k : ∀ i, g i = opack g i) (t : ∀ i, f i ≤ g i) :
    digits E n f ≤ digits E n g := by
  obtain ⟨l,N,d⟩ := exists_rep_hy n
  obtain ⟨r,F,u⟩ := (rep_arr (rep_std l ℕ) (rep_std _ ℝ)).exists_rep (opack f)
  obtain ⟨s,G,v⟩ := (rep_arr (rep_std r.stage ℕ) (rep_std _ ℝ)).exists_rep (opack g)
  have z : Tr s.stage (∀ i, f i ≤ g i) (fun a => ∀ b, F (s a) b ≤ G a b) := by
    refine tr_all _ _ _ _ (rep_std _ ℕ) ?_
    intro i e I w
    rw [h i,k i]
    exact ple (rep_ieval (rep_std _ ℕ) (rep_std _ ℝ) ((u.reidx s).reidx e) w)
      (rep_ieval (rep_std _ ℕ) (rep_std _ ℝ) (v.reidx e) w)
  have m := mass42 E s.stage
  have q := (d.reidx r).reidx s
  apply (ple (digs42 E q (u.reidx s)) (digs42 E q v)).mpr
  filter_upwards [z.mp t,(ple (pz _) m).mp (bitMass_pos E).le] with i hi hp
  exact Finset.sum_le_sum (fun b _ => mul_le_mul_of_nonneg_right (hi b) hp)
variable (E : EC.Env)
def stroke (p q : (fixed ℝ)) (n : (fixed ℕ)) : (fixed ℝ) :=
  digits E n (fun j => (theta E p j - theta E q j)^2)
def lever (p q : (fixed ℝ)) (j : (fixed ℕ)) : (fixed ℝ) :=
  min (due E p j) (due E q j - due E p j)
def draw (p q : (fixed ℝ)) (n : (fixed ℕ)) : (fixed ℝ) :=
  digits E n (fun j => lever E p q j ^ 2)
private theorem lever42 (p q : fixed ℝ) :
    ∀ i, lever E p q i = opack (lever E p q) i :=
  pair42 min (due42 E p) (pair42 (· - ·) (due42 E q) (due42 E p))
theorem lever_bounds {p q : (fixed ℝ)} (h : q ≤ p) (j : (fixed ℕ)) :
    0 ≤ lever E p q j ∧ lever E p q j ≤ due E p j ∧
      due E p j + lever E p q j ≤ due E q j := by
  unfold lever
  exact ⟨le_min (due_bounds E p j).1 (sub_nonneg.mpr (due_mono E h j)),
    min_le_left ..,by linarith [min_le_right (due E p j) (due E q j - due E p j)]⟩
theorem draw_le {p q : (fixed ℝ)} (h : q ≤ p) (n : (fixed ℕ)) :
    draw E p q n ≤ stroke E p q n := by
  have pt (j : (fixed ℕ)) : lever E p q j ^ 2 ≤ (theta E p j - theta E q j)^2 := by
    obtain ⟨u,_,w⟩ := lever_bounds E h j
    unfold due at w
    exact pow_le_pow_left₀ u (by linarith) _
  exact mono42 E n (sq42 (lever42 E p q))
    (sq42 (pair42 (· - ·) (theta42 E p) (theta42 E q))) pt
variable {p q : (fixed ℝ)} {n : (fixed ℕ)}
theorem theta_upper (ord : q ≤ p) (j : (fixed ℕ)) :
    theta E p j - theta E q j ≤ (p-q+mesh)/gain := by
  unfold theta
  exact (temp_upper (by nlinarith)).trans_eq (by ring)
theorem lever_lower (ord : q ≤ p) {j : (fixed ℕ)}
    (a : p - Igneous.W + (p-q) ≤ bitDepth E j)
    (b : bitDepth E j ≤ q - cutoff) :
    (p-q-mesh)/gain ≤ lever E p q j := by
  unfold lever due theta
  refine le_min ?_ ?_
  · have lower := temp_lower (x:=p - bitDepth E j) (by nlinarith) le_rfl
    exact (div_le_div_of_nonneg_right (by linarith) gain_pos.le).trans
      (lower.trans (sub_le_sub (temp_bounds Igneous.W).2 le_rfl))
  · have lower := temp_lower (x:=q-bitDepth E j) (y:=p-bitDepth E j)
      (by nlinarith) (by nlinarith)
    rw [show p-q-mesh = (p-bitDepth E j)-(q-bitDepth E j)-mesh by ring]
    exact lower.trans_eq (by ring)
private theorem high42 : 64 ≤ U := by
  by_contra! h
  apply (Q_large 0).2
  refine ⟨6,?_⟩
  rw [abs_of_pos (Q_pos 0)]
  norm_num
  exact h.le
private theorem unit42 : 1 ≤ U := by linarith only [high42]
private theorem tall42 : U^953 ≤ Igneous.W := pow_le_pow_right₀ unit42 (by decide)
private theorem range42 (E : EC.Env) :
    8 * T + cutoff + bitMass E ≤ U^953 := by
  have v : primeLog E ≤ U := by
    by_contra! h
    apply (Q_large 0).2
    obtain ⟨n,g⟩ := (primeLog_size E).2
    refine ⟨n,?_⟩
    rw [abs_of_pos (Q_pos 0)]
    exact h.le.trans ((le_abs_self _).trans g)
  have u : U ≤ U^952 := by simpa only [pow_one] using
    (pow_le_pow_right₀ unit42 (show 1 ≤ (952:ℕ) by decide))
  have a : T ≤ U^952 := pow_le_pow_right₀ unit42 (by decide)
  have z : 64 * U^952 ≤ U^953 := by
    rw [show U^953 = U * U^952 from pow_succ' _ _]
    exact mul_le_mul_of_nonneg_right high42 (pow_nonneg (Q_pos 0).le _)
  unfold cutoff bitMass
  linarith only [v,u,a,z,pow_nonneg (Q_pos 0).le 952]
private theorem cost42 {u : fixed ℝ} (w : u ≤ 4*T) :
    2*u*mesh + mesh^2 ≤ 1/4 := by
  have ub : U^1947 ≤ Q 800 := by
    by_contra! h
    apply Q_gap (i:=0) (j:=800) (by decide)
    refine ⟨1947,?_⟩
    rw [abs_of_pos (Q_pos 0),abs_of_pos (Q_pos 800),abs_one,mul_one,
      max_eq_right (show 2 ≤ U by linarith only [high42])]
    exact h.le
  have ta : 1 ≤ T := one_le_pow₀ unit42
  have z : 64 * T * mesh ≤ 1 := by
    unfold mesh
    rw [← mul_div_assoc,div_le_iff₀ (Q_pos 800),one_mul]
    refine le_trans ?_ ub
    have hf : 64 * T ≤ U * T := mul_le_mul_of_nonneg_right high42 (zero_le_one.trans ta)
    apply le_trans (mul_le_mul_of_nonneg_right hf (pow_nonneg (Q_pos 0).le 1024))
    change U * U^922 * U^1024 ≤ U^1947
    rw [← pow_succ',← pow_add]
  have h1 := mul_le_mul_of_nonneg_right ta mesh_pos.le
  have h2 := mul_le_mul_of_nonneg_right w mesh_pos.le
  have h3 : mesh ≤ 1 := by linarith only [h1,z]
  linarith only [h1,h2,z,mul_le_mul_of_nonneg_left h3 mesh_pos.le]
private theorem slack42 : U^953 ≤ Igneous.W * (U^65)⁻¹ := by
  rw [← div_eq_mul_inv,le_div_iff₀ (pow_pos (Q_pos 0) 65),← pow_add]
  exact pow_le_pow_right₀ unit42 (by decide)
private theorem inv42 : (U^65)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ unit42)
private theorem widen {u b : (fixed ℝ)} (p : 0 ≤ u) (w : u ≤ 4*T)
    (wide : b ≤ Igneous.W + U^953) :
    b * ((u+mesh)/gain)^2 ≤ u^2 + u^2 / U^65 + 1 := by
  have g : 0 < Igneous.W := gain_sq ▸ pow_pos gain_pos 2
  rw [div_pow,gain_sq]
  have tiny : (u+mesh)^2 ≤ u^2 + 1/4 := by
    rw [add_sq]; linarith only [cost42 w]
  have slack : Igneous.W + U^953 ≤ Igneous.W * (1 + (U^65)⁻¹) := by
    rw [mul_add,mul_one]; exact add_le_add le_rfl slack42
  rw [show b * ((u+mesh)^2 / Igneous.W) = (b/Igneous.W) * (u+mesh)^2 by ring]
  have bb : b/Igneous.W ≤ 1+(U^65)⁻¹ :=
    (div_le_iff₀ g).mpr ((wide.trans slack).trans_eq (mul_comm ..))
  refine (mul_le_mul bb tiny (sq_nonneg _) ?_).trans ?_
  · exact add_nonneg zero_le_one (inv_nonneg.mpr (pow_nonneg (Q_pos 0).le _))
  rw [div_eq_mul_inv (u^2) (U^65)]
  linarith only [inv42]
private theorem narrow {u b : (fixed ℝ)} (p : 0 ≤ u) (w : u ≤ 4*T)
    (wide : Igneous.W - U^953 ≤ b) :
    u^2 - u^2 / U^65 - 1 ≤ b * (max (u-mesh) 0/gain)^2 := by
  have g : 0 < Igneous.W := gain_sq ▸ pow_pos gain_pos 2
  rw [div_pow,gain_sq,show b * (max (u-mesh) 0^2 / Igneous.W) =
    (b/Igneous.W) * max (u-mesh) 0^2 by ring]
  have tiny : u^2 - 1 ≤ max (u-mesh) 0^2 := by
    rcases le_total 0 (u-mesh) with h|h
    · rw [max_eq_left h,sub_sq]; linarith only [cost42 w,sq_nonneg mesh]
    · rw [max_eq_right h]
      linarith only [cost42 w,mul_le_mul_of_nonneg_left (sub_nonpos.mp h) p,sq_nonneg mesh]
  have slack : Igneous.W * (1 - (U^65)⁻¹) ≤ Igneous.W - U^953 := by
    rw [mul_sub,mul_one]; exact sub_le_sub_left slack42 _
  have bb : 1-(U^65)⁻¹ ≤ b/Igneous.W :=
    (le_div_iff₀ g).mpr ((mul_comm _ _).trans_le (slack.trans wide))
  calc
    _ ≤ (1-(U^65)⁻¹) * (u^2 - 1) := by
      rw [div_eq_mul_inv]
      linarith only [inv_nonneg.mpr (pow_nonneg (Q_pos 0).le 65)]
    _ ≤ (1-(U^65)⁻¹) * max (u-mesh) 0^2 :=
      mul_le_mul_of_nonneg_left tiny (sub_nonneg.mpr inv42)
    _ ≤ _ := mul_le_mul_of_nonneg_right bb (sq_nonneg _)
theorem stroke_upper (lo : 3*Igneous.W ≤ p) (hi : p ≤ n * bitMass E)
    (ord : q ≤ p) (w : p-q ≤ 4*T) :
    stroke E p q n ≤ (p-q)^2 + (p-q)^2 / U^65 + 1 := by
  have a := range42 E
  have b := tall42
  have c : 0 < T := pow_pos (Q_pos 0) _
  have d : 0 < cutoff := pow_pos (Q_pos 0) _
  have e := bitMass_pos E
  refine le_trans (digits_upper E (f := fun j => (theta E p j - theta E q j)^2)
    (a := q - (Igneous.W + cutoff)) (u := ((p-q+mesh)/gain)^2)
    (sq42 (pair42 (· - ·) (theta42 E p) (theta42 E q)))
    (by linarith) (by linarith) hi (sq_nonneg _) ?_ ?_) (widen (by linarith) w (by linarith))
  · intro j _ _
    exact pow_le_pow_left₀ (sub_nonneg.mpr (theta_mono E ord j)) (theta_upper E ord j) _
  · intro j _
    rintro (h|h)
    · rw [theta_bright E h,theta_bright E (by nlinarith)]; nlinarith
    · rw [theta_dark E h,theta_dark E (by nlinarith)]; nlinarith
theorem draw_lower (lo : 3*Igneous.W ≤ p) (hi : p ≤ n * bitMass E)
    (ord : q ≤ p) (w : p-q ≤ 4*T) :
    (p-q)^2 - (p-q)^2 / U^65 - 1 ≤ draw E p q n := by
  have a := range42 E
  have b := tall42
  have c : 0 < T := pow_pos (Q_pos 0) _
  have d : 0 < cutoff := pow_pos (Q_pos 0) _
  have e := bitMass_pos E
  refine le_trans (?_) (digits_lower E (f := fun j => lever E p q j ^ 2)
    (a := p - Igneous.W + (p-q)) (b := q - cutoff) (u := (max (p-q-mesh) 0/gain)^2)
    (sq42 (lever42 E p q)) (by linarith) (by linarith) (by linarith)
    (sq_nonneg _) ?_ (by intro;exact sq_nonneg _))
  · exact narrow (by linarith) w (by linarith)
  · intro j a b
    refine pow_le_pow_left₀ (div_nonneg (le_max_right _ _) gain_pos.le) ?_ _
    rcases le_total 0 (p-q-mesh) with h|h
    · rw [max_eq_left h]; exact lever_lower E ord a.le b
    · rw [max_eq_right h,zero_div]; exact (lever_bounds E ord j).1
end OAI.NumberTheory.RankCircuits.Ramp
end
end
-- OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
variable {S K X Y Z : Type} [Field K] {v : AbsoluteValue K ℝ}
lemma trivAV_apply (x : K) : trivAV K x = if x = 0 then 0 else 1 := rfl
lemma trivAV_eq_one {x : K} (hx : x ≠ 0) : trivAV K x = 1 := ite_eq_right hx
lemma trivAV_le_one (x : K) : trivAV K x ≤ 1 := by
  simp only [trivAV_apply]; split <;> simp
lemma trivAV_ultra (K : Type) [Field K] : IsNonarchimedean (trivAV K) := by
  intro x y
  by_cases hx : x = 0
  · simp [hx]
  exact (trivAV_le_one _).trans ((trivAV_eq_one hx).symm.le.trans (le_max_left ..))
namespace FlexPrice
variable (P : FlexPrice S v)
section
variable [Finite X] [Finite Y]
@[simp]
lemma val_zero (L : Layout S X) : P.val L 0 = ⊥ := P.val_eq_bot.mpr rfl
@[simp]
lemma real_zero (L : Layout S X) : P.real L 0 = 0 := by simp [real]
lemma val_eq_real (L : Layout S X) {T : X → K} (hT : T ≠ 0) :
    P.val L T = ↑(P.real L T) := by
  unfold real
  have h : P.val L T ≠ ⊥ := P.val_eq_bot.not.mpr hT
  cases e : P.val L T
  · exact (h e).elim
  · rfl
lemma val_le_real (L : Layout S X) (T) : P.val L T ≤ ↑(P.real L T) := by
  rcases eq_or_ne T 0 with rfl | h
  · simp
  rw [P.val_eq_real L h]
lemma val_le_of_pull_mul {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K}
    {f : Y → X} {g : Y → K}
    (hf : M.Local L f) (hg : M.Pure g) (hi : ∀ y, v (g y) ≤ 1)
    (h : ∀ y, U y = T (f y) * g y) :
    P.val M U ≤ P.val L T := by
  let := Fintype.ofFinite X
  refine P.mono_kernel ((hg.pull (L.local_snd M)).mul
    (Layout.pure_eq (L.local_fst M) (hf.comp (L.local_snd M)))) ?_ ?_
  · intro ⟨x,y⟩
    by_cases hxy : x = f y <;> simp [hxy, hi]
  · intro y
    simp [h]
lemma val_le_of_pull {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K}
    {f : Y → X}
    (hf : M.Local L f)
    (h : ∀ y, U y = T (f y)) : P.val M U ≤ P.val L T :=
  P.val_le_of_pull_mul hf (M.pure_const 1) (by simp) (by simpa)
lemma val_pull_le {L : Layout S X} {M : Layout S Y} (T : X → K)
    {f : Y → X} (hf : M.Local L f) :
    P.val M (T ∘ f) ≤ P.val L T :=
  P.val_le_of_pull hf fun _ => rfl
lemma val_equiv {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K} (e : X ≃ Y)
    (he : L.Local M e) (h : ∀ x, T x = U (e x)) :
    P.val L T = P.val M U :=
  le_antisymm (P.val_le_of_pull he h)
    (P.val_le_of_pull he.symm fun y => by rw [h, e.apply_symm_apply])
lemma val_comap (L : Layout S X) (T) (e : Y ≃ X) :
    P.val (L.comap e) (T ∘ e) = P.val L T :=
  P.val_equiv e (L.local_comap e) (fun _ => rfl)
lemma real_comap (L : Layout S X) (T) (e : Y ≃ X) :
    P.real (L.comap e) (T ∘ e) = P.real L T := by rw [real, val_comap]; rfl
lemma val_le_of_res (P : FlexPrice S (trivAV K)) {L : Layout S X} {M : Layout S Y}
    {T : X → K} {U : Y → K} (h : L.Res T M U) :
    P.val M U ≤ P.val L T := by
  let := Fintype.ofFinite X
  rw [Layout.res_iff] at h
  obtain ⟨_,hf,h⟩ := h
  exact P.mono_kernel hf (fun _ => trivAV_le_one _) h
end
lemma val_le_of_push [Fintype X] [Finite Y] [DecidableEq Y]
    {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K} {f : X → Y}
    (hf : L.Local M f) (h : ∀ y, U y = ∑ x, if f x = y then T x else 0) :
    P.val M U ≤ P.val L T :=
  P.mono_kernel (Layout.pure_eq (hf.comp (L.local_fst M)) (L.local_snd M))
    (by intro; split <;> simp) (by simp [h])
lemma val_contract_le [Finite X] [Fintype Y]
    (L : Layout S X) (M : Layout S Y) (T : X × Y → K) :
    P.val L (fun x => ∑ y, T (x,y)) ≤ P.val (L.prod M) T := by
  let := Fintype.ofFinite X
  refine P.val_le_of_push (L.local_fst M) (fun x => ?_)
  rw [Fintype.sum_prod_type, Finset.sum_comm
    (s := Finset.univ (α := X))]
  simp
lemma val_le_of_pull_contract [Finite X] [Finite Y] [Fintype Z]
    {L : Layout S X} {M : Layout S Y} (N : Layout S Z) {T : X → K} {U : Y → K}
    (f : Y × Z → X) (g : Y × Z → K)
    (hf : (M.prod N).Local L f) (hg : (M.prod N).Pure g) (hi : ∀ i, v (g i) ≤ 1)
    (h : ∀ y, U y = ∑ z, T (f (y,z)) * g (y,z)) :
    P.val M U ≤ P.val L T := by
  rw [funext h]
  exact (P.val_contract_le M N (fun i => T (f i) * g i)).trans
    (P.val_le_of_pull_mul hf hg hi fun _ => rfl)
section
variable [Finite X]
lemma val_one (L : Layout S X) [Nonempty X] :
    P.val L (fun _ => 1) = 0 := by
  let T : X → K := fun _ => 1
  change P.val L T = 0
  have hT : T ≠ 0 := fun h => one_ne_zero (congrFun h (Classical.arbitrary X))
  have h : P.val (L.prod L) (tmul T T) = P.val L T :=
    le_antisymm
      (P.val_le_of_pull (L.local_fst L) fun _ => mul_one _)
      (P.val_le_of_pull (L.local_id.prod L.local_id) fun _ => (mul_one _).symm)
  rw [P.val_tmul, P.val_eq_real L hT, ← WithBot.coe_add, WithBot.coe_eq_coe] at h
  rw [P.val_eq_real L hT, add_eq_left.mp h]
  rfl
lemma val_const (L : Layout S X) (c : K) [Nonempty X] :
    P.val L (fun _ => c) = logBot (v c) := by
  rw [show (fun _ : X => c) = c • fun _ => (1:K) from funext fun _ => (mul_one _).symm,
    P.val_smul, P.val_one, add_zero]
lemma entry_le_val (L : Layout S X) (T : X → K) (x : X) :
    logBot (v (T x)) ≤ P.val L T := by
  have : Nonempty X := ⟨x⟩
  rw [← P.val_const L]
  exact P.val_pull_le T (L.local_const L x)
lemma val_pure_le_zero {L : Layout S X} {T : X → K}
    (hT : L.Pure T) (hi : ∀ x, v (T x) ≤ 1) :
    P.val L T ≤ 0 := by
  rw [← P.val_one (.subsingle S Unit)]
  exact P.val_le_of_pull_mul (L.local_const _ ()) hT hi (by simp)
lemma val_pure {L : Layout S X} {T : X → K} (hT : L.Pure T)
    (x : X) (hx : ∀ y, v (T y) ≤ v (T x)) :
    P.val L T = logBot (v (T x)) := by
  refine le_antisymm ?_ (P.entry_le_val ..)
  have : Nonempty X := ⟨x⟩
  by_cases hz : T x = 0
  · have he : T = 0 := funext fun y =>
      v.eq_zero.mp (le_antisymm (by simpa [hz] using hx y) (v.nonneg _))
    exact (P.val_eq_bot.mpr he).le.trans bot_le
  rw [← P.val_const L]
  refine P.val_le_of_pull_mul L.local_id ((L.pure_const (T x)⁻¹).mul hT) ?_ ?_
  · intro y
    rw [map_mul, map_inv₀]
    exact (inv_mul_le_iff₀ (v.pos hz)).mpr (by simpa using hx y)
  · intro y
    exact (mul_inv_cancel_left₀ hz _).symm
lemma val_delta [DecidableEq X] (L : Layout S X) (x : X) :
    P.val L (fun y => if y = x then 1 else 0) = 0 := by
  refine (P.val_pure (Layout.pure_eq L.local_id (L.local_const L x)) x ?_).trans ?_
  · intro y; by_cases h : y = x <;> simp [h]
  · simp [logBot]
lemma val_atom (a : S) (T : X → K) (x : X)
    (hx : ∀ y, v (T y) ≤ v (T x)) :
    P.val (Layout.atom a X) T = logBot (v (T x)) :=
  P.val_pure (Layout.at_atom a T).pure x hx
lemma val_nonneg (P : FlexPrice S (trivAV K)) (L : Layout S X) {T}
    (hT : T ≠ 0) :
    0 ≤ P.val L T := by
  obtain ⟨x,hx⟩ : ∃ x, T x ≠ 0 := Function.ne_iff.mp hT
  apply le_trans _ (P.entry_le_val L T x)
  simp [trivAV_eq_one hx, logBot]
lemma real_nonneg (P : FlexPrice S (trivAV K)) (L : Layout S X) (T) :
    0 ≤ P.real L T := by
  rcases eq_or_ne T 0 with rfl | h
  · simp
  exact WithBot.coe_le_coe.mp (show ((0 : ℝ) : WithBot ℝ) ≤ _ from
    (P.val_nonneg L h).trans (P.val_le_real L T))
end
lemma val_tpi {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    (L : ∀ i, Layout S (A i)) (T) :
    P.val (Layout.pi L) (tpi T) = ∑ i, P.val (L i) (T i) := by
  rcases isEmpty_or_nonempty I with h | ⟨⟨i⟩⟩
  · rw [Fintype.sum_empty]
    rw [show tpi T = fun _ => 1 from funext (fun x => Fintype.prod_empty _)]
    exact P.val_one _
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i,
    ← val_tpi (fun j : {j // j ≠ i} => L j) (fun j => T j),
    ← P.val_tmul]
  refine P.val_equiv (Equiv.piSplitAt i A)
    (fun _ _ _ h => ⟨h i, fun j => h j⟩)
    (fun x => Fintype.prod_eq_mul_prod_subtype_ne _ _)
termination_by Fintype.card I
decreasing_by exact Fintype.card_subtype_lt (x := i) (· rfl)
lemma val_tpow [Finite X] (L : Layout S X) (T) (n : ℕ) :
    P.val (L.pow n) (tpow T n) = n • P.val L T := by
  simp [Layout.pow, tpow, val_tpi]
end FlexPrice
lemma tmul_ne_zero {T : X → K} {U : Y → K} (hT : T ≠ 0) (hU : U ≠ 0) :
    tmul T U ≠ 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hT
  obtain ⟨y,hy⟩ := Function.ne_iff.mp hU
  exact Function.ne_iff.mpr ⟨(x,y), mul_ne_zero hx hy⟩
lemma tpi_ne_zero {I : Type} [Fintype I] {X : I → Type} {T : ∀ i, X i → K}
    (h : ∀ i, T i ≠ 0) : tpi T ≠ 0 := by
  choose x hx using fun i => Function.ne_iff.mp (h i)
  exact Function.ne_iff.mpr ⟨x, Finset.prod_ne_zero_iff.mpr (fun i _ => hx i)⟩
lemma tpow_ne_zero {T : X → K} (hT : T ≠ 0) (n : ℕ) : tpow T n ≠ 0 :=
  tpi_ne_zero (fun _ => hT)
namespace FlexPrice
variable (P : FlexPrice S v)
lemma real_tmul [Finite X] [Finite Y] (L : Layout S X) (M : Layout S Y)
    {T U} (hT : T ≠ 0) (hU : U ≠ 0) :
    P.real (L.prod M) (tmul T U) = P.real L T + P.real M U := by
  have h := P.val_tmul L M T U
  rwa [P.val_eq_real _ (tmul_ne_zero hT hU), P.val_eq_real _ hT, P.val_eq_real _ hU,
    ← WithBot.coe_add, WithBot.coe_eq_coe] at h
lemma real_tpi {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    (L : ∀ i, Layout S (A i)) {T : ∀ i, A i → K} (hT : ∀ i, T i ≠ 0) :
    P.real (Layout.pi L) (tpi T) = ∑ i, P.real (L i) (T i) := by
  apply WithBot.coe_eq_coe.mp
  rw [← P.val_eq_real _ (tpi_ne_zero hT), P.val_tpi, WithBot.coe_sum]
  exact Finset.sum_congr rfl (fun i _ => P.val_eq_real _ (hT i))
end FlexPrice
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
-- OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Soft
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Function
@[simp] lemma expBot_bot : expBot ⊥ = 0 := rfl
@[simp] lemma expBot_coe (x : ℝ) : expBot x = Real.exp x := rfl
@[simp] lemma expBot_zero : expBot 0 = 1 := Real.exp_zero
lemma expBot_add (x y : WithBot ℝ) : expBot (x + y) = expBot x * expBot y := by
  induction x <;> induction y <;> simp [← WithBot.coe_add, Real.exp_add]
lemma expBot_sum {ι : Type*} (s : Finset ι) (f : ι → WithBot ℝ) :
    expBot (∑ i ∈ s, f i) = ∏ i ∈ s, expBot (f i) := by
  classical
  induction s using Finset.induction_on <;> simp_all [expBot_add]
lemma expBot_strictMono : StrictMono expBot := by
  intro x y
  induction x <;> induction y <;> simp [Real.exp_pos]
lemma expBot_injective : Injective expBot := expBot_strictMono.injective
variable {x y : WithBot ℝ}
@[simp] lemma expBot_le_expBot : expBot x ≤ expBot y ↔ x ≤ y := expBot_strictMono.le_iff_le
@[simp] lemma expBot_lt_expBot : expBot x < expBot y ↔ x < y := expBot_strictMono.lt_iff_lt
@[simp] lemma expBot_eq_expBot : expBot x = expBot y ↔ x = y := expBot_injective.eq_iff
@[simp] lemma expBot_nonneg (x) : 0 ≤ expBot x := expBot_le_expBot.mpr (show ⊥ ≤ x from bot_le)
@[simp] lemma expBot_pos : 0 < expBot x ↔ x ≠ ⊥ := by
  rw [← expBot_bot, expBot_lt_expBot, bot_lt_iff_ne_bot]
@[simp] lemma expBot_eq_zero : expBot x = 0 ↔ x = ⊥ := by rw [← expBot_bot, expBot_eq_expBot]
variable {a b : ℝ}
@[simp] lemma logBot_zero : logBot 0 = ⊥ := by simp [logBot]
lemma logBot_of_ne_zero (ha : a ≠ 0) : logBot a = Real.log a := ite_eq_right ha
@[simp] lemma logBot_eq_bot : logBot a = ⊥ ↔ a = 0 := by simp [logBot]
@[simp] lemma logBot_one : logBot 1 = 0 := by simp [logBot]
@[simp] lemma logBot_exp (a : ℝ) : logBot (Real.exp a) = a := by simp [logBot]
@[simp] lemma logBot_expBot (x) : logBot (expBot x) = x := by induction x <;> simp
lemma expBot_logBot (ha : 0 ≤ a) : expBot (logBot a) = a := by
  rcases ha.eq_or_lt with h | h
  · simp [← h]
  rw [logBot_of_ne_zero h.ne', expBot_coe, Real.exp_log h]
lemma logBot_le_logBot (ha : 0 ≤ a) (hb : 0 ≤ b) : logBot a ≤ logBot b ↔ a ≤ b := by
  rw [← expBot_le_expBot, expBot_logBot ha, expBot_logBot hb]
lemma logBot_mono (ha : 0 ≤ a) (hab : a ≤ b) : logBot a ≤ logBot b :=
  (logBot_le_logBot ha (ha.trans hab)).mpr hab
lemma logBot_mul (a b : ℝ) : logBot (a * b) = logBot a + logBot b := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  simp [logBot, ha, hb, Real.log_mul ha hb]
lemma logBot_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    logBot (∏ i ∈ s, f i) = ∑ i ∈ s, logBot (f i) := by
  classical
  induction s using Finset.induction_on <;> simp_all [logBot_mul]
@[simp] lemma scaleBot_bot (a) : scaleBot a ⊥ = ⊥ := rfl
@[local simp] lemma scaleBot_coe (a b : ℝ) : scaleBot a b = ↑(a * b) := rfl
@[simp] lemma scaleBot_eq_bot : scaleBot a x = ⊥ ↔ x = ⊥ := by
  induction x <;> simp [-WithBot.coe_mul]
@[simp] lemma scaleBot_one (x) : scaleBot 1 x = x := by induction x <;> simp
@[simp] lemma scaleBot_zero (a) : scaleBot a 0 = 0 := by simpa using scaleBot_coe a 0
lemma scaleBot_add (a x y) : scaleBot a (x + y) = scaleBot a x + scaleBot a y := by
  induction x <;> induction y <;> simp [← WithBot.coe_add, -WithBot.coe_mul, mul_add]
lemma scaleBot_scaleBot (a b x) : scaleBot a (scaleBot b x) = scaleBot (a * b) x := by
  induction x <;> simp [-WithBot.coe_mul, mul_assoc]
lemma scaleBot_sum {ι : Type*} (s : Finset ι) (a) (f : ι → WithBot ℝ) :
    scaleBot a (∑ i ∈ s, f i) = ∑ i ∈ s, scaleBot a (f i) := by
  classical
  induction s using Finset.induction_on <;> simp_all [scaleBot_add]
lemma scaleBot_injective (ha : a ≠ 0) : Injective (scaleBot a) :=
  WithBot.map_injective (mul_right_injective₀ ha)
lemma scaleBot_mono (ha : 0 ≤ a) : Monotone (scaleBot a) := by
  intro x y
  induction x <;> induction y <;> simp [-WithBot.coe_mul]
  exact fun h => mul_le_mul_of_nonneg_left h ha
lemma scaleBot_strictMono (ha : 0 < a) : StrictMono (scaleBot a) :=
  (scaleBot_mono ha.le).strictMono_of_injective (scaleBot_injective ha.ne')
lemma scaleBot_le_scaleBot (ha : 0 < a) : scaleBot a x ≤ scaleBot a y ↔ x ≤ y :=
  (scaleBot_strictMono ha).le_iff_le
variable {I J : Type*} [Fintype I] [Fintype J] {w : ℝ}
lemma soft_zero (c : I → WithBot ℝ) : soft 0 c = Finset.univ.sup c := ite_eq_left rfl
lemma expBot_soft (hw : w ≠ 0) (c : I → WithBot ℝ) :
    expBot (scaleBot w⁻¹ (soft w c)) = ∑ i, expBot (scaleBot w⁻¹ (c i)) := by
  rw [soft, ite_eq_right hw, scaleBot_scaleBot, inv_mul_cancel₀ hw, scaleBot_one, expBot_logBot]
  exact Finset.sum_nonneg (fun _ _ => expBot_nonneg _)
@[simp] lemma soft_eq_bot {c : I → WithBot ℝ} : soft w c = ⊥ ↔ ∀ i, c i = ⊥ := by
  by_cases h : w = 0
  · simp [h, soft_zero, Finset.sup_eq_bot_iff]
  rw [soft, ite_eq_right h, scaleBot_eq_bot, logBot_eq_bot,
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => expBot_nonneg _)]
  simp
@[simp] lemma soft_bot (w : ℝ) : soft w (fun _ : I => ⊥) = ⊥ := by simp
@[simp] lemma soft_empty [IsEmpty I] (w : ℝ) (c : I → WithBot ℝ) : soft w c = ⊥ := by simp
lemma soft_equiv (w : ℝ) (e : I ≃ J) (c : J → WithBot ℝ) :
    soft w (fun i => c (e i)) = soft w c := by
  by_cases h : w = 0
  · rw [h, soft_zero, soft_zero]
    simpa [Function.comp_def] using (Finset.sup_map Finset.univ e.toEmbedding c).symm
  apply scaleBot_injective (inv_ne_zero h)
  apply expBot_injective
  rw [expBot_soft h, expBot_soft h]
  exact e.sum_comp (fun i => expBot (scaleBot w⁻¹ (c i)))
lemma soft_add_const (w : ℝ) (c : I → WithBot ℝ) (x : WithBot ℝ) :
    soft w (fun i => c i + x) = soft w c + x := by
  by_cases h : w = 0
  · rw [h, soft_zero, soft_zero]
    exact (Finset.apply_sup_eq_sup_comp (· + x)
      (show Monotone (· + x) from fun _ _ h => add_le_add_left h x).map_sup (by simp)).symm
  apply scaleBot_injective (inv_ne_zero h)
  apply expBot_injective
  rw [expBot_soft h, scaleBot_add, expBot_add, expBot_soft h]
  simp_rw [scaleBot_add, expBot_add, Finset.sum_mul]
lemma soft_const [Nonempty I] (w : ℝ) (x : WithBot ℝ) :
    soft w (fun _ : I => x) = x + ↑(w * Real.log (Fintype.card I)) := by
  by_cases h : w = 0
  · rw [h, soft_zero, Finset.sup_const Finset.univ_nonempty, zero_mul, WithBot.coe_zero, add_zero]
  apply scaleBot_injective (inv_ne_zero h)
  apply expBot_injective
  rw [expBot_soft h, Finset.sum_const, Finset.card_univ, scaleBot_add, expBot_add,
      scaleBot_coe, inv_mul_cancel_left₀ h, expBot_coe, Real.exp_log (by positivity),
      nsmul_eq_mul, mul_comm]
lemma soft_mono (hw : 0 ≤ w) {c d : I → WithBot ℝ} (h : ∀ i, c i ≤ d i) :
    soft w c ≤ soft w d := by
  rcases hw.eq_or_lt with hz | hp
  · rw [← hz, soft_zero, soft_zero]
    exact Finset.sup_mono_fun (fun i _ => h i)
  rw [← scaleBot_le_scaleBot (inv_pos.mpr hp), ← expBot_le_expBot, expBot_soft hp.ne',
      expBot_soft hp.ne']
  exact Finset.sum_le_sum (fun i _ =>
    expBot_le_expBot.mpr (scaleBot_mono (inv_nonneg.mpr hw) (h i)))
lemma le_soft (hw : 0 ≤ w) (c : I → WithBot ℝ) (i : I) : c i ≤ soft w c := by
  rcases hw.eq_or_lt with hz | hp
  · rw [← hz, soft_zero]
    exact Finset.le_sup (Finset.mem_univ i)
  rw [← scaleBot_le_scaleBot (inv_pos.mpr hp), ← expBot_le_expBot, expBot_soft hp.ne']
  exact Finset.single_le_sum (f := fun j => expBot (scaleBot w⁻¹ (c j)))
    (fun j _ => expBot_nonneg _) (Finset.mem_univ i)
lemma soft_le_add_log_card (hw : 0 ≤ w) {c : I → WithBot ℝ} (h : ∀ i, c i ≤ x) :
    soft w c ≤ x + ↑(w * Real.log (Fintype.card I)) := by
  cases isEmpty_or_nonempty I
  · simp
  rw [← soft_const]
  exact soft_mono hw h
variable {K : I → Type*} [∀ i, Fintype (K i)]
lemma soft_sigma (w : ℝ) (c : (Σ i, K i) → WithBot ℝ) :
    soft w c = soft w (fun i => soft w (fun j => c ⟨i, j⟩)) := by
  by_cases h : w = 0
  · simp only [h, soft_zero]
    simpa using Finset.sup_sigma Finset.univ (fun _ => Finset.univ) c
  apply scaleBot_injective (inv_ne_zero h)
  apply expBot_injective
  simp_rw [expBot_soft h]
  exact Fintype.sum_sigma _
lemma soft_fiberwise [DecidableEq J] (w : ℝ) (f : I → J) (c : I → WithBot ℝ) :
    soft w c = soft w (fun j => soft w (fun i : {i // f i = j} => c i)) := by
  rw [← soft_equiv w (Equiv.sigmaFiberEquiv f) c, soft_sigma]
  rfl
lemma sum_soft [DecidableEq I] (w : ℝ) (c : ∀ i : I, K i → WithBot ℝ) :
    ∑ i, soft w (c i) = soft w (fun f : ∀ i, K i => ∑ i, c i (f i)) := by
  by_cases h : w = 0
  ·
    simp only [h, soft_zero]
    apply le_antisymm
    · by_cases hn : ∀ i, Nonempty (K i)
      · choose f _ hf using fun i => Finset.univ.exists_mem_eq_sup Finset.univ_nonempty (c i)
        simp_rw [hf]
        exact Finset.le_sup (f := fun f : ∀ i, K i => ∑ i, c i (f i)) (Finset.mem_univ f)
      · obtain ⟨i, hi⟩ := not_forall.mp hn
        have := not_nonempty_iff.mp hi
        exact le_trans (le_of_eq (WithBot.sum_eq_bot_iff.mpr ⟨i, Finset.mem_univ _, by simp⟩))
          bot_le
    · exact Finset.sup_le fun f _ =>
        Finset.sum_le_sum fun i _ => Finset.le_sup (Finset.mem_univ (f i))
  apply scaleBot_injective (inv_ne_zero h)
  apply expBot_injective
  simp_rw [expBot_soft h, scaleBot_sum, expBot_sum, expBot_soft h]
  exact Fintype.prod_sum _
lemma nsmul_soft (n : ℕ) (w : ℝ) (c : I → WithBot ℝ) :
    n • soft w c = soft w (fun f : Fin n → I => ∑ i, c (f i)) := by
  simpa using sum_soft w (fun _ : Fin n => c)
private noncomputable def expIso : WithBot ℝ ≃o NNReal where
  toFun x := ⟨expBot x, expBot_nonneg x⟩
  invFun a := logBot a
  left_inv x := logBot_expBot x
  right_inv a := NNReal.eq (expBot_logBot a.2)
  map_rel_iff' := expBot_le_expBot
lemma continuous_expBot : Continuous expBot :=
  NNReal.continuous_coe.comp expIso.continuous
lemma continuous_logBot : Continuous logBot := by
  have habs : Continuous (fun x : ℝ => (⟨|x|, abs_nonneg _⟩ : NNReal)) :=
    continuous_id.abs.subtype_mk _
  refine (expIso.symm.continuous.comp habs).congr (fun x => ?_)
  change logBot |x| = logBot x
  simp [logBot]
lemma continuous_scaleBot (ha : 0 < a) : Continuous (scaleBot a) := by
  let e : WithBot ℝ ≃o WithBot ℝ :=
    { toFun := scaleBot a
      invFun := scaleBot a⁻¹
      left_inv := by
        intro x
        rw [scaleBot_scaleBot, inv_mul_cancel₀ ha.ne', scaleBot_one]
      right_inv := by
        intro x
        rw [scaleBot_scaleBot, mul_inv_cancel₀ ha.ne', scaleBot_one]
      map_rel_iff' := scaleBot_le_scaleBot ha }
  exact e.continuous
scoped instance : ContinuousAdd (WithBot ℝ) where
  continuous_add := by
    have h : Continuous (fun p : WithBot ℝ × WithBot ℝ => logBot (expBot p.1 * expBot p.2)) := by
      exact continuous_logBot.comp ((continuous_expBot.comp continuous_fst).mul (continuous_expBot.comp continuous_snd))
    simpa [← expBot_add] using h
lemma continuous_soft (hw : 0 ≤ w) : Continuous (soft (I := I) w) := by
  rcases hw.eq_or_lt with hz | hp
  · subst w
    unfold soft
    simp only [↓reduceIte]
    exact Continuous.finset_sup_apply fun i _ => continuous_apply i
  unfold soft
  simp only [ite_eq_right hp.ne']
  exact (continuous_scaleBot hp).comp (continuous_logBot.comp (continuous_finsetSum _ fun i _ =>
    continuous_expBot.comp ((continuous_scaleBot (inv_pos.mpr hp)).comp (continuous_apply i))))
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
-- OAI.NumberTheory.RankCircuits.Analytic.Zeta.Mellin
section
noncomputable section
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Zeta
namespace OAI_S2Pin.NumberTheory.RankCircuits.Zeta
open Real Set MeasureTheory NumberField Module
open scoped ENNReal
variable (K : Type*) [Field K] [NumberField K]
lemma k_pos : 0 < (k K : ℝ) :=
  OAI.NumberTheory.RankCircuits.Zeta.k_pos K
variable [IsGalois ℚ K]
lemma log_integral {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫ x : ℝ, exp (2*a*x - r*(exp x)^2)) = exp (-a * log r) * Gamma a / 2 :=
  OAI.NumberTheory.RankCircuits.Zeta.log_integral ha hr
lemma moment_mellin {s : ℝ} (hs : 0 < s) :
    moment K s = ENNReal.ofReal (infFactor K s) *
      ∑' I : II K, ep (-s * log (Ideal.absNorm I.val)) :=
  OAI.NumberTheory.RankCircuits.Zeta.moment_mellin K hs
end OAI_S2Pin.NumberTheory.RankCircuits.Zeta
end
end
-- OAI.NumberTheory.RankCircuits.Analytic.Zeta.Xi
section
noncomputable section
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Zeta
namespace OAI_S2Pin.NumberTheory.RankCircuits.Zeta
open Real Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
lemma cut_pos {s : ℝ} (h : 1 < s) :
    cut volume (Ici 0) (1-s) = ENNReal.ofReal (s-1)⁻¹ :=
  OAI.NumberTheory.RankCircuits.Zeta.cut_pos h
variable (K : Type*) [Field K] [NumberField K]
lemma cut_reflect (s : ℝ) :
    cut (haar K + charge K) (Iic 0) s = cut (haar K + charge K) (Ici 0) (1-s) :=
  OAI.NumberTheory.RankCircuits.Zeta.cut_reflect K s
lemma moment_reflect (h : moment K 2 < ⊤) {s} (hs : 1 < s) :
    moment K s = ENNReal.ofReal (pole K) * ENNReal.ofReal (s*(s-1))⁻¹ +
      (cut (charge K) (Ici 0) s + cut (charge K) (Ici 0) (1-s)) :=
  OAI.NumberTheory.RankCircuits.Zeta.moment_reflect K h hs
lemma entire_ray (h : FinMoments K) : Differentiable ℂ (ray K) :=
  OAI.NumberTheory.RankCircuits.Zeta.entire_ray K h
lemma xi_real (h : FinMoments K) {s : ℝ} (hs : 1 < s) :
    xi K s = ↑(s*(s-1) * (moment K s).toReal) :=
  OAI.NumberTheory.RankCircuits.Zeta.xi_real K h hs
end OAI_S2Pin.NumberTheory.RankCircuits.Zeta
end
end
-- OAI.NumberTheory.RankCircuits.MNP
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
namespace Modular
open OAI.NumberTheory.Transcendence.Tensor
def Respects {S : Type} {W : Finset S → ℝ} (P : OAI.NumberTheory.ExtendedRiemannHypothesis.Price W (OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV ℚ)) : Prop :=
  ∀ {X Y : Type} [Finite X] [Finite Y] {L : Layout S X} {t : X → ℚ}
    {M : Layout S Y} {u : Y → ℚ}, Comparison L t M u → P.val L t ≤ P.val M u
open scoped Classical in
def Distances : TableClass :=
  fun S _ d => ∃ (W : Finset S → ℝ) (P : OAI.NumberTheory.ExtendedRiemannHypothesis.Price W (OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV ℚ)),
    Respects P ∧ ∀ x y, d x y = W {x,y}
end Modular
def MNP : Prop := NoPorts Modular.Distances
end OAI.NumberTheory.RankCircuits
end
end
-- OAI.NumberTheory.RankCircuits.QPrice.Defs
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
def ColumnBound {K : Type} [Field K] (v : AbsoluteValue K ℝ) (na : Bool)
    {Y : Type} [Fintype Y] (c : ℝ) (f : Y → K) : Prop :=
  if na then ∀ y, v (f y) ≤ c else ∑ y, v (f y) ≤ c
structure QPrice (S : Type) {K : Type} [Field K] (v : AbsoluteValue K ℝ) (na : Bool) (k : ℝ) where
  val {X : Type} [Finite X] (L : Layout S X) (T : X → K) : WithBot ℝ
  val_eq_bot {X : Type} [Finite X] {L : Layout S X} {T : X → K} :
    val L T = ⊥ ↔ T = 0
  val_tmul {X Y : Type} [Finite X] [Finite Y]
      (L : Layout S X) (M : Layout S Y) (T U) :
    val (L.prod M) (tmul T U) = val L T + val M U
  val_smul {X : Type} [Finite X] (L : Layout S X) (c : K) (T) :
    val L (c • T) = scaleBot k (logBot (v c)) + val L T
  mono_kernel {X Y : Type} [Fintype X] [Fintype Y]
      {L : Layout S X} {M : Layout S Y} {T U}
      {f : X × Y → K} (hf : (L.prod M).Pure f)
      (hi : ∀ x, ColumnBound v na 1 (fun y => f (x,y)))
      (h : ∀ y, U y = ∑ x, T x * f (x,y)) :
    val M U ≤ val L T
  binary (s : Finset S) (hs : s.Nonempty) :
    ∃ c : ℝ, ∀ {X : Type} [Finite X] (L : Layout S X), L.supp ⊆ s →
      ∀ T U, val L (T+U) ≤ max (val L T) (val L U) + ↑c
namespace QPrice
variable {S K : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
  (p : QPrice S v na k)
def real {X : Type} [Finite X] (L : Layout S X) (T : X → K) : ℝ :=
  (p.val L T).unbotD 0
def width (s : Finset S) : ℝ :=
  p.real (Layout.shared (Subtype.val : s → S) Bool) (shared s Bool K) / Real.log 2
open scoped Classical in
def dist (a b : S) := p.width {a,b}
lemma dist_eq [DecidableEq S] (a b : S) : p.dist a b = p.width {a,b} := by
  unfold dist
  congr
  exact Subsingleton.elim ..
end QPrice
end OAI.NumberTheory.RankCircuits
end
end
-- OAI.NumberTheory.RankCircuits.Ramp.Invoice
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Ramp
open NSA Growth ScaleSeq Igneous ShelfModel Transfer
variable (E : EC.Env)
def invoice (p : (fixed ℝ)) (n : (fixed ℕ)) : (fixed ℝ) :=
  digits E n (fun j => due E p j ^ 2)
theorem invoice_nonneg (p : (fixed ℝ)) (n : (fixed ℕ)) : 0 ≤ invoice E p n := by
  obtain ⟨j,N,v⟩ := exists_rep_hy n
  obtain ⟨r,F,z⟩ := (rep_arr (rep_std j ℕ) (rep_std _ ℝ)).exists_rep (opack (due E p))
  have u : Rep r.stage (opack (fun i => due E p i ^ 2)) (fun k i => F k i * F k i) := by
    refine opack_rep _ _ _ _ _ _ (rep_std _ ℕ) (rep_std _ ℝ) ?_
    intro i l I h
    rw [due42 E p i,pow_two]
    have a := rep_ieval (rep_std _ ℕ) (rep_std _ ℝ) (z.reidx l) h
    exact pm a a
  apply (ple (pz _) (digs42 E (v.reidx r) u)).mpr
  filter_upwards [(ple (pz _) (mass42 E r.stage)).mp (bitMass_pos E).le] with i hi
  exact Finset.sum_nonneg fun a _ => mul_nonneg (mul_self_nonneg _) hi
variable {p q : (fixed ℝ)} {n : (fixed ℕ)}
theorem invoice_split {k : (fixed ℕ)} (k0 : length E p ≤ k) (kn : k ≤ n) :
    invoice E p n = invoice E p k + (n - (k:(fixed ℝ)))*(Igneous.W*bitMass E) := by
  have h (j : (fixed ℕ)) (hj : k ≤ j) : due E p j ^ 2 * bitMass E = Igneous.W * bitMass E := by
    rw [due_dark, gain_sq]
    rw [← not_le, ← lt_length]
    exact not_lt.mpr (k0.trans hj)
  let f := fun j => due E p j ^ 2
  have g : ∀ i, f i = opack f i := sq42 (due42 E p)
  obtain ⟨j,N,K,d,t⟩ := pair_rep_hy n k
  obtain ⟨r,V,v⟩ := (rep_std j ℝ).exists_rep Igneous.W
  obtain ⟨s,F,u⟩ := (rep_arr (rep_std r.stage ℕ) (rep_std _ ℝ)).exists_rep (opack f)
  have a := (d.reidx r).reidx s
  have b := (t.reidx r).reidx s
  have c := v.reidx s
  have m := mass42 E s.stage
  have e : Tr s.stage (∀ z, k ≤ z → f z * bitMass E = Igneous.W * bitMass E)
      (fun i => ∀ z, K (r (s i)) ≤ z → F i z * (2 * Real.log (E.ℓ:ℝ)) =
        V (s i) * (2 * Real.log (E.ℓ:ℝ))) := by
    refine tr_all _ _ _ _ (rep_std _ ℕ) ?_
    intro z w Z l
    rw [g z]
    exact tr_arrow _ _ _ _ (ple (b.reidx w) l)
      ((pm (rep_ieval (rep_std _ ℕ) (rep_std _ ℝ) (u.reidx w) l) (m.reidx w)).eq_iff
        ((pm c m).reidx w))
  apply ((digs42 E a u).eq_iff (pa (digs42 E b u)
    (pm (ps (phnat (α:=ℝ) a) (phnat b)) (pm c m)))).mpr
  filter_upwards [e.mp h,(ple b a).mp kn] with i he hi
  rw [← Finset.sum_range_add_sum_Ico _ hi]
  congr 1
  rw [Finset.sum_congr rfl (fun z hz => he z (Finset.mem_Ico.mp hz).1),
    Finset.sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub hi]
theorem invoice_head (lo : 2*Igneous.W ≤ p) :
    invoice E p (length E p) ≤ 3*Igneous.W^2 := by
  have wp : 0 ≤ Igneous.W := pow_nonneg (Q_pos 0).le _
  have ls := length_spec E (p:=p) (by linarith)
  have cb : cutoff + bitMass E ≤ Igneous.W := by
    linarith only [range42 E,tall42,show 0 < T from pow_pos (Q_pos 0) _]
  have ci : 0 ≤ cutoff := pow_nonneg (Q_pos 0).le _
  have b := bitMass_pos E
  have near : p-2*Igneous.W ≤ length E p * bitMass E := by linarith [ls.2]
  refine (digits_upper E (f := fun j => due E p j ^ 2)
    (sq42 (due42 E p)) (by nlinarith) near le_rfl wp ?_ ?_).trans ?_
  · intro j _ _
    nlinarith [due_bounds E p j,gain_sq]
  · intro j hj
    rintro (early|late)
    · rw [due_bright E (by linarith)];simp
    · have u := (lt_length E j p).mp hj
      have v : (j:fixed ℝ)+1 ≤ length E p := by
        obtain ⟨l,J,N,d,e⟩ := pair_rep_hy j (length E p)
        apply (ple (pa (phnat d) (po _)) (phnat e)).mpr
        filter_upwards [(plt d e).mp hj] with i h
        exact_mod_cast (show J i + 1 ≤ N i from h)
      exact False.elim (not_lt.mpr (mul_le_mul_of_nonneg_right v b.le) late)
  · linarith only [mul_le_mul_of_nonneg_right (show bitMass E ≤ Igneous.W by linarith) wp,
      mul_le_mul_of_nonneg_right ls.1 wp]
theorem invoice_estimate (lo : 2*Igneous.W ≤ p) (hi : p ≤ n * bitMass E) :
    |invoice E p n - Igneous.W * (n * bitMass E - p)| ≤ 4*Igneous.W^2 := by
  rw [invoice_split E le_rfl (length_le E hi)]
  have wp : 0 ≤ Igneous.W := pow_nonneg (Q_pos 0).le _
  have h := length_spec E (p:=p) (by linarith)
  have b : bitMass E ≤ Igneous.W := by
    linarith only [range42 E,tall42,show 0 < T from pow_pos (Q_pos 0) _,
      show 0 < cutoff from pow_pos (Q_pos 0) _]
  have e := mul_le_mul_of_nonneg_left h.1 wp
  have g := mul_le_mul_of_nonneg_left h.2.le wp
  have c := mul_le_mul_of_nonneg_left b wp
  apply abs_le.mpr
  constructor <;> linarith only [e,g,c,invoice_head E lo,invoice_nonneg E p (length E p),
    sq_nonneg Igneous.W]
theorem invoice_debit (lo : 3*Igneous.W ≤ p) (hi : p ≤ n * bitMass E)
    (ord : q ≤ p) (w : p-q ≤ 4*noiseCut) :
    invoice E q n ≤ invoice E p n + U^1040 := by
  rw [← sub_le_iff_le_add']
  have eq : invoice E q n - invoice E p n =
      digits E n (fun j => due E q j ^ 2 - due E p j ^ 2) := by
    let f := fun i => due E q i ^ 2
    let g := fun i => due E p i ^ 2
    have l : ∀ i, f i = opack f i := sq42 (due42 E q)
    have k : ∀ i, g i = opack g i := sq42 (due42 E p)
    obtain ⟨j,N,v⟩ := exists_rep_hy n
    obtain ⟨r,F,u⟩ := (rep_arr (rep_std j ℕ) (rep_std _ ℝ)).exists_rep (opack f)
    obtain ⟨s,G,a⟩ := (rep_arr (rep_std r.stage ℕ) (rep_std _ ℝ)).exists_rep (opack g)
    have t : Rep s.stage (opack (fun i => f i - g i))
        (fun x i => F (s x) i - G x i) := by
      refine opack_rep _ _ _ _ _ _ (rep_std _ ℕ) (rep_std _ ℝ) ?_
      intro i z I d
      rw [l i,k i]
      exact ps (rep_ieval (rep_std _ ℕ) (rep_std _ ℝ) ((u.reidx s).reidx z) d)
        (rep_ieval (rep_std _ ℕ) (rep_std _ ℝ) (a.reidx z) d)
    have b := (v.reidx r).reidx s
    apply ((ps (digs42 E b (u.reidx s)) (digs42 E b a)).eq_iff (digs42 E b t)).mpr
    exact Filter.Eventually.of_forall fun i => by simp only [sub_mul,Finset.sum_sub_distrib]
  rw [eq]
  have hg : 0 ≤ Igneous.W := pow_nonneg (Q_pos 0).le _
  have mn : 0 ≤ noiseCut := pow_nonneg (Q_pos 0).le _
  have cm : 0 ≤ cutoff := pow_nonneg (Q_pos 0).le _
  have t : noiseCut ≤ T := pow_le_pow_right₀ unit42 (by decide)
  have d := range42 E
  have b := bitMass_pos E
  have c := tall42
  have r := mesh_pos
  have ma : mesh ≤ noiseCut := by
    have s := cost42 (u:=0) (by linarith)
    have z : 1 ≤ noiseCut := one_le_pow₀ unit42
    nlinarith only [s,z]
  refine (digits_upper E (f := fun j => due E q j ^ 2 - due E p j ^ 2)
    (a := q - (Igneous.W + cutoff)) (u := 2*(p-q+mesh))
    (pair42 (· - ·) (sq42 (due42 E q)) (sq42 (due42 E p)))
    (by linarith) (by linarith) hi (by linarith) ?_ ?_).trans ?_
  · intro j _ _
    rw [sq_sub_sq]
    have h : due E q j - due E p j ≤ (p-q+mesh)/gain := by
      unfold due
      linarith only [theta_upper E ord j]
    have b : 0 ≤ due E q j - due E p j := by nlinarith [due_mono E ord j]
    have s : due E q j + due E p j ≤ 2*gain := by
      linarith only [(due_bounds E p j).2,(due_bounds E q j).2]
    rw [mul_comm]
    refine (mul_le_mul h s (add_nonneg (due_bounds E q j).1 (due_bounds E p j).1)
      (b.trans h)).trans_eq ?_
    have gp := gain_pos
    field_simp <;> ring
  · intro j _
    rintro (early|late)
    · rw [due_bright E early,due_bright E (by nlinarith),sub_self]
    · rw [due_dark E late,due_dark E (by linarith),sub_self]
  · have bound : 20 * Igneous.W * noiseCut ≤ U^1040 := by
      have base : 20 ≤ U := by linarith only [high42]
      apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right base hg) mn)
      change U * U^1024 * U^10 ≤ U^1040
      rw [← pow_succ',← pow_add]
      exact pow_le_pow_right₀ unit42 (by decide)
    rw [show 20 * Igneous.W * noiseCut = 2 * Igneous.W * (10*noiseCut) by ring] at bound
    exact (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)).trans bound
end OAI.NumberTheory.RankCircuits.Ramp
end
end
-- OAI.NumberTheory.RankCircuits.ScoreSector.Defs
section
noncomputable section
open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
variable {S I K X Y : Type}
namespace OAI.NumberTheory.Transcendence.Tensor.Layout
def SameHist (L : Layout S X) (x y : I → X) : Prop :=
  ∀ s, ∃ e : Equiv.Perm I, ∀ i, L.rel s (x i) (y (e i))
def IsScore (L : Layout S X) (w : X → ℝ) : Prop :=
  ∀ ⦃I : Type⦄ [Fintype I] ⦃x y : I → X⦄,
    L.SameHist x y → ∑ i, w (x i) = ∑ i, w (y i)
end OAI.NumberTheory.Transcendence.Tensor.Layout
namespace OAI.NumberTheory.RankCircuits.ScoreSector
structure Trial (L : Layout S X) where
  I : Type
  [fintypeI : Fintype I]
  [nonemptyI : Nonempty I]
  A : Type
  [finiteA : Finite A]
  M : Layout S A
  word : A → I → X
  loc (i : I) : M.Local L (fun a => word a i)
namespace Trial
instance cabLaunchInst1107x1 : (fun {t : Sort _} (_ : t) => t) (@Trial.fintypeI) := @Trial.fintypeI
instance cabLaunchInst1107x2 : (fun {t : Sort _} (_ : t) => t) (@Trial.nonemptyI) := @Trial.nonemptyI
instance cabLaunchInst1107x3 : (fun {t : Sort _} (_ : t) => t) (@Trial.finiteA) := @Trial.finiteA
variable {L : Layout S X} (t : Trial L)
def len : ℕ := Fintype.card t.I
def score (w : X → ℝ) (a : t.A) : ℝ := ∑ i, w (t.word a i)
def read [CommMonoid K] (T : X → K) (a : t.A) : K := ∏ i, T (t.word a i)
def Flat (w : X → ℝ) : Prop := ∀ a b, t.score w a = t.score w b
def Hist : Prop := ∀ a b, L.SameHist (t.word a) (t.word b)
def payoff [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ} (P : Price W v)
    (w : X → ℝ) (T : X → K) (a : t.A) : ℝ :=
  (P.real t.M (t.read T) + t.score w a) / t.len
def map {S' : Type} (f : S → S') : Trial (L.map f) where
  I := t.I
  A := t.A
  M := t.M.map f
  word := t.word
  loc i := (t.loc i).map f
end Trial
end OAI.NumberTheory.RankCircuits.ScoreSector
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open OAI.NumberTheory.RankCircuits.ScoreSector
def sector [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}
    (P : Price W v) (L : Layout S X) (w : X → ℝ) (T : X → K) : EReal :=
  ⨆ (t : Trial L) (_ : t.Flat w) (a : t.A) (_ : t.read T a ≠ 0),
    (t.payoff P w T a : EReal)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end
-- OAI.NumberTheory.Transcendence.Tensor.Flat.Profile
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Flat
open Filter Topology
open scoped Classical
abbrev sh (s : Finset Plane) (I : Type) := Layout.shared (fun x : s => x.val) I
structure Profile where
  ρ {X : Type} (L : Layout Plane X) (T : X → ℂ) : ℝ
  nonneg {X} [Finite X] [Nonempty X] (L : Layout Plane X) (T) : 0 ≤ ρ L T
  zero {X} [Finite X] [Nonempty X] (L : Layout Plane X) : ρ L 0 = 0
  mono {X Y} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {L : Layout Plane X} {M : Layout Plane Y} {T U} :
    L.Res T M U → ρ M U ≤ ρ L T
  prod {I} [Fintype I] {X : I → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    (L : ∀ i, Layout Plane (X i)) (T) :
    ρ (Layout.pi L) (tpi T) = ∏ i, ρ (L i) (T i)
  weak (s : Finset Plane) : ∃ c : ℝ, 0 ≤ c ∧
    ∀ {X} [Finite X] [Nonempty X] (L : Layout Plane X), L.supp ⊆ s →
    ∀ {I} [Fintype I] [Nonempty I] (T : I → X → ℂ), ∃ i,
      ρ L (∑ i, T i) ≤ ρ L (T i) * 2 ^ (c * bits I)
namespace Profile
variable (v : Profile) {s : Finset Plane}
variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
  {L : Layout Plane X} {M : Layout Plane Y} {T : X → ℂ} {U : Y → ℂ}
lemma pull {f : Y → X} (hf : M.Local L f) (h : ∀ y, U y = T (f y)) : v.ρ M U ≤ v.ρ L T := by
  rw [funext h]
  exact v.mono (Layout.res_pull _ hf)
lemma equiv (e : Y ≃ X) (hf : M.Local L e) (h : ∀ y, U y = T (e y)) : v.ρ M U = v.ρ L T :=
  le_antisymm (v.pull hf h) (v.pull hf.symm (fun x => by rw [h, e.apply_symm_apply]))
lemma mul (L : Layout Plane X) (M : Layout Plane Y) (T U) :
    v.ρ (L.prod M) (tmul T U) = v.ρ L T * v.ρ M U := by
  let A (i : Bool) := cond i X Y
  have fa (i) : Finite (A i) := by cases i <;> simp only [A, cond] <;> infer_instance
  have ne (i) : Nonempty (A i) := by cases i <;> simp only [A, cond] <;> infer_instance
  let l (i : Bool) : Layout Plane (A i) := Bool.rec M L i
  let t (i : Bool) : A i → ℂ := Bool.rec U T i
  let e : (∀ i, A i) ≃ X × Y :=
    ⟨fun a => (a true, a false), fun p i => Bool.rec p.2 p.1 i,
      fun _ => funext (by rintro (_|_) <;> rfl), fun _ => rfl⟩
  rw [← v.equiv e (M := Layout.pi l) (U := tpi t), v.prod]
  · rw [Fintype.prod_bool]
  · exact fun _ _ _ h => ⟨h true, h false⟩
  · intro; rw [tpi_apply, Fintype.prod_bool]; rfl
lemma pow (L : Layout Plane X) (T) (n : ℕ) :
    v.ρ (L.pow n) (tpow T n) = v.ρ L T ^ n :=
  (v.prod _ _).trans (by simp)
lemma pure_le (h : M.Pure U) (hne : T ≠ 0) : v.ρ M U ≤ v.ρ L T := by
  obtain ⟨x, hx⟩ : ∃ x, T x ≠ 0 := not_forall.mp (fun h => hne (funext h))
  simpa only [← mul_assoc, mul_inv_cancel₀ hx, one_mul] using
    v.mono (Layout.res_pull_mul T (M.local_const L x) ((M.pure_const (T x)⁻¹).mul h))
lemma one_le (L : Layout Plane X) (h : T ≠ 0) : 1 ≤ v.ρ L T := by
  rw [← pow_zero (v.ρ L T), ← v.pow]
  exact v.pure_le (((L.pow 0).pure_const 1).congr (fun x => by simp)) h
lemma le_one (h : L.Pure T) : v.ρ L T ≤ 1 := by
  rw [← pow_zero (v.ρ L T), ← v.pow]
  apply v.pure_le h
  intro hz
  simpa using congrFun hz (Classical.arbitrary _)
lemma smul_le (L : Layout Plane X) (T) (c : ℂ) : v.ρ L (c • T) ≤ v.ρ L T := by
  rw [show c • T = fun x => T x * c from funext (fun x => mul_comm ..)]
  exact v.mono (Layout.res_mul T (L.pure_const c))
def log (L : Layout Plane X) (T : X → ℂ) := Real.logb 2 (v.ρ L T)
lemma log_nn (L : Layout Plane X) (T : X → ℂ) : 0 ≤ v.log L T := by
  by_cases h : T = 0
  · simp [log, h, v.zero]
  exact Real.logb_nonneg (by norm_num) (v.one_le L h)
lemma rpow_log (L : Layout Plane X) (h : T ≠ 0) : (2:ℝ) ^ v.log L T = v.ρ L T :=
  Real.rpow_logb (by norm_num) (by norm_num) (zero_lt_one.trans_le (v.one_le L h))
def shPrice (s : Finset Plane) (I : Type) := v.log (sh s I) (shared _ _ ℂ)
def overhead (s : Finset Plane) := v.shPrice s Bool
lemma overhead_nn (s : Finset Plane) : 0 ≤ v.overhead s := v.log_nn ..
lemma shared_ne (J I : Type) [Nonempty I] : shared J I ℂ ≠ 0 := fun h => by
  simpa [shared] using congrFun h (fun _ => Classical.arbitrary I)
lemma sh_pow (s : Finset Plane) (I : Type) [Finite I] [Nonempty I] (n : ℕ) :
    v.shPrice s (Fin n → I) = n * v.shPrice s I := by
  unfold shPrice log
  rw [← Real.logb_pow, ← v.pow]
  refine congrArg _ (v.equiv (Equiv.piComm _) (fun _ _ _ h i j t => congrFun (h j t) i) ?_)
  intro y
  simp [shared, Finset.prod_boole, funext_iff]
  exact if_congr ⟨fun h i a b c d => h a b c d i, fun h a b c d i => h i a b c d⟩ rfl rfl
lemma sh_mono (s : Finset Plane) (h : bits X ≤ bits Y) :
    v.shPrice s X ≤ v.shPrice s Y := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [bits_le_iff, rpow_bits, Nat.cast_le] at h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  refine Real.logb_le_logb_of_le (by norm_num)
    (zero_lt_one.trans_le (v.one_le _ (shared_ne _ _)))
    (v.pull (f := fun a i => e (a i)) (fun _ _ _ h i t => congrArg e (h i t)) ?_)
  simp [shared]
lemma sh_eq (s : Finset Plane) (I : Type) [Finite I] [Nonempty I] :
    v.shPrice s I = v.overhead s * bits I := by
  by_contra hx
  have hp := abs_pos.mpr (sub_ne_zero.mpr hx)
  obtain ⟨n, hn⟩ := exists_nat_gt (v.overhead s / |v.shPrice s I - v.overhead s * bits I|)
  rw [div_lt_iff₀ hp, ← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), ← abs_mul] at hn
  let m := ⌊n * bits I⌋₊
  have lo : (m:ℝ) ≤ n * bits I :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (bits_nonneg _))
  have hi : n * bits I ≤ m + 1 := (Nat.lt_floor_add_one _).le
  have h1 : m * v.overhead s ≤ n * v.shPrice s I := by
    rw [overhead, ← v.sh_pow, ← v.sh_pow]
    apply v.sh_mono
    simpa [bits_fun]
  have h2 : n * v.shPrice s I ≤ ↑(m + 1 : ℕ) * v.overhead s := by
    rw [overhead, ← v.sh_pow, ← v.sh_pow]
    apply v.sh_mono
    simpa [bits_fun]
  push_cast at h2
  apply hn.not_ge
  rw [abs_le]
  constructor <;> linarith only [h1, h2, mul_le_mul_of_nonneg_right lo (v.overhead_nn s),
    mul_le_mul_of_nonneg_right hi (v.overhead_nn s)]
lemma sh_eq_exp (s : Finset Plane) (I : Type) [Finite I] [Nonempty I] :
    v.ρ (sh s I) (shared _ _ ℂ) = 2 ^ (v.overhead s * bits I) := by
  rw [← v.sh_eq]
  exact (v.rpow_log _ (shared_ne _ _)).symm
lemma le_of_slow (I : Type) [Finite I] {x y c : ℝ} (hy : 0 ≤ y) (hc : 0 ≤ c)
    (h : ∀ n : ℕ, x ^ n ≤ y ^ n * 2 ^ (c * bits (I → Fin (n + 1)))) : x ≤ y := by
  have lim : Tendsto (fun ε : ℝ => y * (2:ℝ) ^ (c * ε)) (𝓝[>] 0)
      (𝓝 (y * (2:ℝ) ^ (c * (0:ℝ)))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.rpow
      (tendsto_const_nhds.mul nhdsWithin_le_nhds) (.inl (by norm_num)))
  rw [mul_zero, Real.rpow_zero, mul_one] at lim
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨n, hn, he⟩ := ((eventually_gt_atTop 0).and
    (eventually_bits_types I (show 0 < ε from hε))).exists
  refine le_of_pow_le_pow_left₀ hn.ne' (by positivity) ((h n).trans ?_)
  rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), mul_assoc]
  gcongr
  norm_num
variable {I : Type} [Fintype I] {n : ℕ}
abbrev fiber (f : Fin n → I) := {g // wordType g = wordType f}
abbrev word (t : I → X → ℂ) (f : Fin n → I) := tpi (fun j => t (f j))
def weight (s : Finset Plane) (L : Layout Plane X) (t : I → X → ℂ) (f : Fin n → I) :=
  v.ρ (L.pow n) (word t f) * 2 ^ (v.overhead s * bits (fiber f))
omit [Finite X] [Nonempty X] in
lemma pow_words (t : I → X → ℂ) (n : ℕ) :
    tpow (∑ i, t i) n = ∑ f, word t f := by
  funext x
  simp [word, Fintype.prod_sum]
lemma le_of_weight (hL : L.supp ⊆ s) (t : I → X → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ n (f : Fin n → I), v.weight s L t f ≤ B ^ n) :
    v.ρ L (∑ i, t i) ≤ B := by
  obtain ⟨c, hc, weak⟩ := v.weak s
  refine le_of_slow I hB hc fun n => ?_
  rw [← v.pow, pow_words, ← Fintype.sum_fiberwise wordType]
  have hL' := (L.supp_pow n).trans hL
  obtain ⟨a, ha⟩ := weak _ hL' (fun a => ∑ f : {f // wordType f = a}, word t f.val)
  refine ha.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rcases isEmpty_or_nonempty {f // wordType f = a} with he|hne
  · simpa only [Fintype.sum_empty, v.zero] using pow_nonneg hB n
  obtain ⟨⟨f, rfl⟩⟩ := hne
  have : Nonempty (fiber f) := ⟨⟨f, rfl⟩⟩
  refine le_trans ?_ (h n f)
  rw [weight, ← v.sh_eq_exp, ← v.mul]
  apply v.mono
  simpa only [← Finset.sum_apply] using Layout.res_sum_shared s hL' hL'
    (fun g : fiber f => res_of_wordType_eq g.property.symm L t)
lemma sum [Nonempty I] (hL : L.supp ⊆ s) (t : I → X → ℂ) :
    ∃ i, v.ρ L (∑ i, t i) ≤ v.ρ L (t i) * 2 ^ (v.overhead s * bits I) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i => v.ρ L (t i))
    Finset.univ_nonempty
  refine ⟨i, v.le_of_weight hL t (mul_nonneg (v.nonneg ..) (by positivity)) (fun n f => ?_)⟩
  rw [weight, mul_pow]
  refine mul_le_mul ?_ ?_ (by positivity) (pow_nonneg (v.nonneg ..) _)
  · refine (v.prod _ _).trans_le ((Finset.prod_le_prod₀
      (fun _ _ => v.nonneg ..) (fun j _ => hi (f j) (Finset.mem_univ _))).trans_eq ?_)
    simp
  · rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), mul_assoc]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    refine mul_le_mul_of_nonneg_left ?_ (v.overhead_nn s)
    have : Nonempty (fiber f) := ⟨⟨f, rfl⟩⟩
    have h : bits (fiber f) ≤ bits (Fin n → I) := by
      rw [bits_le_iff, rpow_bits, Nat.cast_le]
      exact Fintype.card_subtype_le _
    simpa [bits_fun, mul_comm] using h
def group (L : Layout Plane X) (t : I → X → ℂ) (p : ℝ) (a : I → Fin (n + 1)) : ℝ :=
  ∑ f : {f // wordType f = a}, v.ρ (L.pow n) (word t f) ^ p
lemma group_nn (t : I → X → ℂ) (p : ℝ) (a : I → Fin (n + 1)) : 0 ≤ v.group L t p a :=
  Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (v.nonneg ..) _)
lemma group_eq (t : I → X → ℂ) (f : Fin n → I) (hd : 0 < v.overhead s) :
    v.group L t (v.overhead s)⁻¹ (wordType f) = v.weight s L t f ^ (v.overhead s)⁻¹ := by
  have : Nonempty (fiber f) := ⟨⟨f, rfl⟩⟩
  rw [weight, Real.mul_rpow (v.nonneg ..) (by positivity),
    mul_comm (v.overhead s), Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    Real.rpow_rpow_inv (by positivity) hd.ne', rpow_bits, mul_comm, ← nsmul_eq_mul,
    ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_congr rfl (fun g _ => congrArg (· ^ (v.overhead s)⁻¹)
    (le_antisymm (v.mono (res_of_wordType_eq g.property.symm L t))
      (v.mono (res_of_wordType_eq g.property L t))))
lemma pow_sum (t : I → X → ℂ) (p : ℝ) (n : ℕ) :
    (∑ i, v.ρ L (t i) ^ p) ^ n = ∑ a : I → Fin (n + 1), v.group L t p a := by
  unfold group
  rw [Fintype.sum_fiberwise wordType (fun f => v.ρ (L.pow n) (word t f) ^ p)]
  have h (f : Fin n → I) : ∏ j, v.ρ L (t (f j)) ^ p = v.ρ (L.pow n) (word t f) ^ p :=
    (Real.finsetProd_rpow _ _ (fun _ _ => v.nonneg ..) p).trans
      (congrArg (· ^ p) (v.prod _ _).symm)
  rw [Finset.sum_congr rfl (fun f _ => (h f).symm), ← Fintype.prod_sum (fun (_ : Fin n) i => v.ρ L (t i) ^ p)]
  simp
lemma pow_rpow_comm {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (p : ℝ) :
    (x ^ p) ^ n = (x ^ n) ^ p := by
  rw [← Real.rpow_mul_natCast hx, mul_comm, Real.rpow_natCast_mul hx]
lemma sum_le (hL : L.supp ⊆ s) (t : I → X → ℂ) (hd : 0 < v.overhead s) :
    v.ρ L (∑ i, t i) ^ (v.overhead s)⁻¹ ≤ ∑ i, v.ρ L (t i) ^ (v.overhead s)⁻¹ := by
  have hh : 0 ≤ ∑ i, v.ρ L (t i) ^ (v.overhead s)⁻¹ :=
    Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (v.nonneg ..) _)
  rw [← Real.rpow_le_rpow_iff (Real.rpow_nonneg (v.nonneg ..) _) hh hd,
    Real.rpow_inv_rpow (v.nonneg ..) hd.ne']
  refine v.le_of_weight hL t (by positivity) (fun n f => ?_)
  have hw : 0 ≤ v.weight s L t f := mul_nonneg (v.nonneg ..) (by positivity)
  rw [pow_rpow_comm hh, ← Real.rpow_inv_rpow hw hd.ne', ← v.group_eq _ f hd, v.pow_sum]
  exact Real.rpow_le_rpow (v.group_nn ..) (Finset.single_le_sum
    (fun a _ => v.group_nn (L := L) t (v.overhead s)⁻¹ a) (Finset.mem_univ _)) hd.le
def Block (s : Finset Plane) (L : Layout Plane X) (t : I → X → ℂ) : Prop :=
  ∀ a ∈ s, ∀ i j x y, L.rel a x y → t i x ≠ 0 → t j y ≠ 0 → i = j
omit [Nonempty X] [Finite Y] [Nonempty Y] in
lemma Block.extract {t : I → X → ℂ} (ht : Block s L t) (hs : s.Nonempty)
    (hL : L.supp ⊆ s) (hM : M.supp ⊆ s)
    {J : Type} (e : J → I) (he : Function.Injective e) (h : ∀ j, L.Res (t (e j)) M U) :
    L.Res (∑ i, t i) (M.prod (sh s J)) (tmul U (shared _ _ ℂ)) := by
  let := Fintype.ofFinite X
  simp only [Layout.res_iff] at h ⊢
  choose F hF hU using h
  choose g hg hprod using fun j => (hF j).factor_nonempty s hs
    ((L.supp_prod M).trans (Set.union_subset hL hM))
  let P (a : s) (x : X) (j : J) := ∃ z, L.rel a x z ∧ t (e j) z ≠ 0
  let k (a : s) (p : X × Y × (s → J)) :=
    if P a p.1 (p.2.2 a) then g (p.2.2 a) a (p.1, p.2.1) else 0
  refine ⟨fun p => ∏ a, k a p, Layout.pure_prod (fun a _ => Layout.At.pure (s := a.val) ?_), ?_⟩
  · intro p q r
    dsimp only [k]
    rw [r.2.2 a rfl]
    exact if_congr (exists_congr (fun z => and_congr_left (fun _ =>
      ⟨L.trans (L.symm r.1), L.trans r.1⟩))) (hg _ _ _ _ ⟨r.1, r.2.1⟩) rfl
  rintro ⟨y, f⟩
  let b : s := ⟨hs.choose, hs.choose_spec⟩
  rw [tmul_apply, hU (f b) y, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  have zero (i) (a : s) (hi : i ≠ e (f a)) : t i x * ∏ c, k c (x, y, f) = 0 := by
    refine mul_eq_zero.mpr (or_iff_not_imp_left.mpr fun hx => ?_)
    apply Finset.prod_eq_zero (Finset.mem_univ a)
    refine ite_eq_right ?_
    rintro ⟨z, r, hz⟩
    exact hi (ht _ a.property _ _ _ _ r hx hz)
  rw [Finset.sum_apply, Finset.sum_mul, Finset.sum_eq_single (e (f b))
    (fun i _ hi => zero i b hi) (by simp)]
  unfold shared
  split
  · rename_i hf
    rw [mul_one]
    by_cases hx : t (e (f b)) x = 0
    · simp [hx]
    rw [hprod, Finset.prod_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl)]
    refine congrArg _ (Finset.prod_congr rfl fun a _ => ?_)
    dsimp only [k]
    have heq : f a = f b := hf a b
    rw [ite_eq_left (show P a x (f a) from heq.symm ▸ (show P a x (f b) from ⟨x, L.refl _ _, hx⟩)), heq]
  · rename_i hf
    obtain ⟨a, ha⟩ : ∃ a, f b ≠ f a := not_forall.mp (fun h => hf (fun i j => (h i).symm.trans (h j)))
    rw [mul_zero, zero _ a (he.ne ha)]
lemma weight_le {t : I → X → ℂ} (ht : Block s L t) (hs : s.Nonempty)
    (hL : L.supp ⊆ s) (f : Fin n → I) :
    v.weight s L t f ≤ v.ρ L (∑ i, t i) ^ n := by
  have : Nonempty (fiber f) := ⟨⟨f, rfl⟩⟩
  rw [← v.pow, pow_words, weight, ← v.sh_eq_exp, ← v.mul]
  have hL' := (L.supp_pow n).trans hL
  refine v.mono (Block.extract ?_ hs hL' hL' Subtype.val Subtype.val_injective
    (fun g => res_of_wordType_eq g.property L t))
  intro a ha i j x y r hx hy
  simp only [word, tpi_apply, Ne, Finset.prod_eq_zero_iff, not_exists, Finset.mem_univ,
    true_and] at hx hy
  exact funext (fun k => ht a ha _ _ _ _ (r k) (hx k) (hy k))
lemma direct {t : I → X → ℂ} (ht : Block s L t) (hs : s.Nonempty)
    (hL : L.supp ⊆ s) (hd : 0 < v.overhead s) :
    v.ρ L (∑ i, t i) ^ (v.overhead s)⁻¹ = ∑ i, v.ρ L (t i) ^ (v.overhead s)⁻¹ := by
  have hy : 0 ≤ v.ρ L (∑ i, t i) ^ (v.overhead s)⁻¹ :=
    Real.rpow_nonneg (v.nonneg ..) _
  refine le_antisymm (v.sum_le hL t hd) (le_of_slow I hy zero_le_one (fun n => ?_))
  rw [v.pow_sum, one_mul, rpow_bits, mul_comm, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum (fun a _ => ?_)
  rcases isEmpty_or_nonempty {f // wordType f = a} with he|⟨⟨f, rfl⟩⟩
  · rw [group, Fintype.sum_empty]
    positivity
  rw [v.group_eq _ _ hd, pow_rpow_comm (v.nonneg ..)]
  exact Real.rpow_le_rpow (mul_nonneg (v.nonneg ..) (by positivity)) (v.weight_le ht hs hL f)
    (by positivity)
end Profile
lemma sh_supp (s : Finset Plane) (I : Type) : (sh s I).supp ⊆ s :=
  (Layout.supp_pi _).trans (Set.iUnion_subset fun i =>
    (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr i.property))
section
variable {K : Type} [CommSemiring K] {s t : Finset Plane} {I : Type} [Fintype I]
  {a b : Plane}
def Push {X Y : Type} [Fintype X] [Fintype Y]
    (L : Layout Plane X) (T : X → K) (M : Layout Plane Y) (U : Y → K) : Prop :=
  ∃ f, L.Local M f ∧ ∀ g : Y → K, ∑ x, T x * g (f x) = ∑ y, U y * g y
namespace Push
variable {X Y : Type} [Fintype X] [Fintype Y] {L : Layout Plane X} {M : Layout Plane Y}
  {T : X → K} {U : Y → K}
lemma formula (h : Push L T M U) [DecidableEq Y] :
    ∃ f, L.Local M f ∧ ∀ y, U y = ∑ x, T x * (if f x = y then 1 else 0) := by
  obtain ⟨f, hf, e⟩ := h
  exact ⟨f, hf, fun y => by simpa using (e (fun z => if z = y then 1 else 0)).symm⟩
lemma res (h : Push L T M U) : L.Res T M U := by
  obtain ⟨_, hf, e⟩ := h.formula
  rw [Layout.res_iff]
  exact ⟨_, Layout.pure_eq (hf.comp (L.local_fst M)) (L.local_snd M), e⟩
lemma sh_drop (h : t ⊆ s) (ht : t.Nonempty) :
    Push (sh s I) (shared _ _ K) (sh t I) (shared _ _ K) := by
  have := ht.to_subtype
  have := (ht.mono h).to_subtype
  refine ⟨fun x i => x ⟨_, h i.property⟩, fun _ _ _ r i e => r _ e, fun g => ?_⟩
  rw [Layout.sum_shared_mul (fun x : s → I => g (fun i => x ⟨_, h i.property⟩)), Layout.sum_shared_mul]
lemma wire_mul (g : I × I → K) : ∑ x, wire I K x * g x = ∑ i, g (i, i) := by
  simp [Fintype.sum_prod_type, wire]
lemma sh_wire (ha : a ∈ s) (hb : b ∈ s) :
    Push (sh s I) (shared _ _ K) (Layout.wire a b I) (wire I K) := by
  have : Nonempty (↥s) := ⟨⟨a, ha⟩⟩
  refine ⟨fun x => (x ⟨_, ha⟩, x ⟨_, hb⟩), fun _ _ _ r => ⟨r ⟨_, ha⟩, r ⟨_, hb⟩⟩, fun g => ?_⟩
  rw [Layout.sum_shared_mul (fun x : s → I => g (x ⟨_, ha⟩, x ⟨_, hb⟩)), wire_mul]
lemma wire_sh (a b : Plane) :
    Push (Layout.wire a b I) (wire I K) (sh {a, b} I) (shared _ _ K) := by
  refine ⟨fun x i => if i.val = a then x.1 else x.2, ?_, fun g => ?_⟩
  · intro z x y r i e
    have h : i.val = a ∨ i.val = b := by simpa only [Finset.mem_insert, Finset.mem_singleton] using i.property
    dsimp only
    split
    · exact r.1 (e.trans ‹_›)
    · exact r.2 (e.trans (h.resolve_left ‹_›))
  · have : Nonempty (↥({a, b} : Finset Plane)) := ⟨⟨a, by simp⟩⟩
    rw [wire_mul (fun x => g (fun i => if i.val = a then x.1 else x.2)), Layout.sum_shared_mul]
    simp
end Push
end
namespace Profile
variable (v : Profile) {s t : Finset Plane}
lemma overhead_subsingleton (hs : s.card ≤ 1) : v.overhead s = 0 := by
  have : Subsingleton (↥s) := Fintype.card_le_one_iff_subsingleton.mp (by simpa)
  have hp : (sh s Bool).Pure (shared _ _ ℂ) :=
    ((sh s Bool).pure_const 1).congr (fun x => (ite_eq_left
      (show ∀ i j, x i = x j from fun i j => congrArg x (Subsingleton.elim _ _))).symm)
  unfold overhead shPrice log
  rw [le_antisymm (v.le_one hp) (v.one_le _ (shared_ne _ _)), Real.logb_one]
lemma overhead_mono (h : s ⊆ t) : v.overhead s ≤ v.overhead t := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · rw [v.overhead_subsingleton (by simp)]
    exact v.overhead_nn _
  exact Real.logb_le_logb_of_le (by norm_num)
    (zero_lt_one.trans_le (v.one_le _ (shared_ne _ _))) (v.mono (Push.sh_drop h hs).res)
lemma wire_eq (a b : Plane) (I : Type) [Finite I] [Nonempty I] :
    v.ρ (Layout.wire a b I) (wire I ℂ) = 2 ^ (v.overhead {a, b} * bits I) := by
  let := Fintype.ofFinite I
  rw [← v.sh_eq_exp]
  exact le_antisymm (v.mono (Push.sh_wire (by simp) (by simp)).res) (v.mono (Push.wire_sh _ _).res)
def Good : Prop := ∀ a b, v.overhead {a, b} ≤ dist a b
def Tight : Prop := ∀ a b, v.overhead {a, b} = dist a b
lemma bound_sum {X I : Type} [Finite X] [Nonempty X] {L : Layout Plane X}
    (hL : L.supp ⊆ s) [Fintype I] {T : I → X → ℂ} {p : ℝ} (h : ∀ i, v.ρ L (T i) ≤ 2 ^ p) :
    v.ρ L (∑ i, T i) ≤ 2 ^ (p + v.overhead s * bits I) := by
  rcases isEmpty_or_nonempty I with he|hne
  · rw [Fintype.sum_empty, v.zero]
    positivity
  rw [Real.rpow_add (by norm_num : (0:ℝ)<2)]
  obtain ⟨i, hi⟩ := v.sum hL T
  exact hi.trans (mul_le_mul_of_nonneg_right (h i) (by positivity))
variable {v} {X : Type} [Finite X] [Nonempty X] {L : Layout Plane X} {T : X → ℂ} {p : ℝ}
lemma Tight.good (h : v.Tight) : v.Good := fun a b => (h a b).le
lemma Good.supply (hv : v.Good) (h : Supply L T p) : v.ρ L T ≤ 2 ^ p := by
  obtain ⟨W, hc, hr⟩ := h
  refine (v.mono hr).trans (le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num) hc))
  rw [Wires.layout, Wires.tensor, Wires.cost, v.prod, Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2)]
  refine Finset.prod_le_prod₀ (fun _ _ => v.nonneg ..) fun i _ => ?_
  rw [v.wire_eq]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right (hv _ _) (bits_nonneg _))
lemma le_exp_of_forall {x : ℝ} (h : ∀ ε : ℝ, 0 < ε → x ≤ 2 ^ (p+ε)) : x ≤ 2 ^ p := by
  rcases le_or_gt x 0 with hx|hx
  · exact hx.trans (by positivity)
  simp only [← Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) hx] at h ⊢
  exact le_of_forall_pos_le_add h
lemma Good.tp (hv : v.Good) (h : TP L T p) : v.ρ L T ≤ 2 ^ p := by
  let s := L.finite_supp.toFinset
  have sub : L.supp ⊆ s := by simp [s]
  have hnn := v.overhead_nn s
  refine le_exp_of_forall fun ε hε => ?_
  obtain ⟨n, hn, I, _, U, hc, hU, he⟩ := ((eventually_gt_atTop 0).and
    (h (ε / (1 + v.overhead s)) (by positivity))).exists
  apply le_of_pow_le_pow_left₀ hn.ne' (by positivity)
  rw [← v.pow, he]
  rcases isEmpty_or_nonempty I with he|hne
  · rw [Fintype.sum_empty, v.zero]
    positivity
  refine (v.bound_sum ((L.supp_pow n).trans sub) (fun i => hv.supply (hU i))).trans ?_
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ((add_le_add_right
    (mul_le_mul_of_nonneg_left ((bits_le_iff _ _).mpr hc) hnn) _).trans_eq ?_)
  field_simp
  ring
open SensorTwo
lemma Tight.pos (hv : v.Tight) (hs : 2 ≤ s.card) : 0 < v.overhead s := by
  obtain ⟨a, ha, b, hb, h⟩ := Finset.one_lt_card.mp hs
  have h' : ({a, b} : Finset Plane) ⊆ s := Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
  exact (show 0 < v.overhead {a, b} from (hv _ _).symm ▸ dist_pos.mpr h).trans_le
    (v.overhead_mono h')
lemma directSum (hs : s.Nonempty) (hL : L.supp ⊆ s) (hd : 0 < v.overhead s)
    {I : Type} [Fintype I] [Nonempty I] (t : I → X → ℂ) :
    v.ρ (L.prod (sh s I)) (blockTensor s t) ^ (v.overhead s)⁻¹ =
      ∑ i, v.ρ L (t i) ^ (v.overhead s)⁻¹ := by
  let d (i : I) (z : s → I) := if z = (fun _ => i) then (1:ℂ) else 0
  have he : blockTensor s t = ∑ i, tmul (t i) (d i) := by funext; simp [blockTensor, d]
  have hb : Block s (L.prod (sh s I)) (fun i => tmul (t i) (d i)) := by
    intro a ha i j x y r hx hy
    simp [d] at hx hy
    have hr := r.2 ⟨a, ha⟩ rfl
    rwa [hx.1, hy.1] at hr
  rw [he, v.direct hb hs ((L.supp_prod _).trans
    (Set.union_subset hL (sh_supp _ _))) hd]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp : (sh s I).Pure (d i) :=
    Layout.pure_eq (Layout.local_id _) (Layout.local_const _ _ (fun _ => i))
  have hn : d i ≠ 0 := fun h => by simpa [d] using congrFun h (fun _ => i)
  rw [v.mul, le_antisymm (v.le_one hp) (v.one_le _ hn), mul_one]
def Tight.test (hv : v.Tight) : FlatTest where
  ρ := v.ρ
  nonneg := v.nonneg
  zero := v.zero
  mono := v.mono
  prod := v.prod
  directSum _ hs := ⟨_, hv.pos hs, fun _ hL =>
    directSum (Finset.card_pos.mp (by omega)) hL (hv.pos hs)⟩
  bit a b := by rw [v.wire_eq, hv, bits_bool, mul_one]
omit [Nonempty X] in
lemma block_res {I : Type} [Fintype I] (t : I → X → ℂ) :
    (L.prod (sh s I)).Res (blockTensor s t) L (∑ i, t i) := by
  have eq : ∑ i, t i = fun x => ∑ y, blockTensor s t (x, y) := by
    funext
    unfold blockTensor
    rw [Finset.sum_comm]
    simp
  rw [eq]
  exact Layout.res_contract ..
def ofTest (w : FlatTest) : Profile where
  ρ := w.ρ
  nonneg := w.nonneg
  zero := w.zero
  mono := w.mono
  prod := w.prod
  weak s := by
    obtain ⟨a, b, h⟩ := exists_pair_ne Plane
    let s' := insert a (insert b s)
    obtain ⟨c, hc, he⟩ := w.directSum s' (Finset.one_lt_card.mpr
      ⟨a, by simp [s'], b, by simp [s'], h⟩)
    refine ⟨c, hc.le, ?_⟩
    intro X _ _ L hL I _ _ T
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
      (fun i => w.ρ L (T i)) Finset.univ_nonempty
    refine ⟨i, (w.mono (block_res (s := s') T)).trans ?_⟩
    have sub : L.supp ⊆ s' := fun x hx => Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (hL hx))
    unfold sh
    rw [← Real.rpow_le_rpow_iff (w.nonneg ..) (mul_nonneg (w.nonneg ..) (by positivity))
        (inv_pos.mpr hc), he L sub,
      Real.mul_rpow (w.nonneg ..) (by positivity), mul_comm c,
      Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), Real.rpow_rpow_inv (by positivity) hc.ne',
      rpow_bits, mul_comm, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum (fun j hj => Real.rpow_le_rpow (w.nonneg ..) (hi j hj) (by positivity))
lemma tight_ofTest (w : FlatTest) : (ofTest w).Tight := by
  intro a b
  have h := (ofTest w).wire_eq a b Bool
  rw [bits_bool, mul_one] at h
  exact (Real.strictMono_rpow_of_base_gt_one (by norm_num : (1:ℝ)<2)).injective (h.symm.trans (w.bit ..))
omit [Finite X] [Nonempty X] in
lemma ftp_iff : FTP L T p ↔ ∀ v : Profile, v.Tight → v.ρ L T ≤ 2 ^ p :=
  ⟨fun h _ hv => h hv.test, fun h w => h _ (tight_ofTest w)⟩
end Profile
end OAI.NumberTheory.Transcendence.Tensor.Flat
end
end
-- OAI.NumberTheory.RankCircuits.Analytic.Zeta.Euler
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Zeta
open DirSeries PNT NumberField Real
open scoped ENNReal
variable (K : Type*) [Field K]
def coeff (q : PP) : ℝ :=
  if ffac K q.p ∣ q.k then ffac K q.p * (gfac K q.p : ℝ) else 0
def von (q : PP) := coeff K q * logp q.p
def lc (q : PP) := coeff K q / q.k
def logits := total (fun q ↦ (lc K q : ℂ))
def pitch := total (fun q ↦ (von K q : ℂ))
lemma coeff_nonneg (q : PP) : 0 ≤ coeff K q := by unfold coeff; split <;> positivity
lemma von_nonneg (q : PP) : 0 ≤ von K q := mul_nonneg (coeff_nonneg K q) (logp_pos _).le
lemma lc_nonneg (q : PP) : 0 ≤ lc K q := div_nonneg (coeff_nonneg K q) (by positivity)
lemma coeff_rat (q : PP) : coeff ℚ q = 1 := by simp [coeff, ffac_rat, gfac_rat]
lemma diff_lc :
    DirSeries.diff (fun q ↦ (lc K q : ℂ)) = fun q ↦ (von K q : ℂ) := by
  funext q
  rw [DirSeries.diff, ← Complex.ofReal_mul]
  congr 1
  have := q.k_pos
  unfold von lc PP.y
  field_simp <;> ring
variable [NumberField K] [IsGalois ℚ K] {σ : ℝ}
lemma coeff_le (q : PP) : coeff K q ≤ d K := by
  unfold coeff
  split
  · unfold d
    rw [← factor_count K q.p]
    push_cast
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast efac_pos K q.p)
  exact (d_pos K).le
lemma abs_lc (hs : 1 < σ) : Abs (fun q ↦ (lc K q : ℂ)) σ :=
  abs_of_bound hs _ (d_pos K).le fun q ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (lc_nonneg K q)]
    exact (div_le_self (coeff_nonneg K q)
      (show (1:ℝ) ≤ q.k by exact_mod_cast q.k_pos)).trans (coeff_le K q)
lemma abs_von (hs : 1 < σ) : Abs (fun q ↦ (von K q : ℂ)) σ := by
  obtain ⟨τ,hτ,hτ'⟩ := exists_between hs
  rw [← diff_lc]
  exact OAI_S2Pin.NumberTheory.RankCircuits.DirSeries.Abs.diff (abs_lc K hτ) hτ'
lemma deriv_logits {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt (logits K) (-pitch K s) s := by
  obtain ⟨τ,hτ,hτ'⟩ := exists_between hs
  rw [pitch, ← diff_lc]
  exact OAI_S2Pin.NumberTheory.RankCircuits.DirSeries.Abs.hasDerivAt (abs_lc K hτ) hτ'
lemma sum_real_logits (hs : 1 < σ) :
    HasSum (fun q ↦ lc K q * exp (-σ * q.y)) (logits K σ).re ∧
      ((logits K σ).re : ℂ) = logits K σ := by
  have hσ : 1 < (σ : ℂ).re := hs
  have h : HasSum (fun q ↦ ((lc K q * exp (-σ * q.y) : ℝ) : ℂ)) (logits K σ) := by
    push_cast
    exact (abs_lc K hσ).hasSum
  have hr := Complex.hasSum_re h
  simp only [Complex.ofReal_re] at hr
  exact ⟨hr, (Complex.hasSum_ofReal.mpr hr).unique h⟩
lemma logits_anti {τ : ℝ} (hs : 1 < σ) (hle : σ ≤ τ) :
    (logits K τ).re ≤ (logits K σ).re := by
  refine hasSum_le (fun q ↦ ?_) (sum_real_logits K (hs.trans_le hle)).1 (sum_real_logits K hs).1
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hle) q.y_pos.le)) (lc_nonneg K q)
private def weight (σ : ℝ) (p : Nat.Primes) := exp (-σ * (ffac K p * logp p))
private lemma weight_lt (hs : 1 < σ) (p : Nat.Primes) : weight K σ p < 1 :=
  exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos
    (neg_neg_of_pos (zero_lt_one.trans hs)) (mul_pos (by exact_mod_cast ffac_pos K p) (logp_pos p)))
private lemma atom_logits (hs : 1 < σ) (p : Nat.Primes) :
    HasSum (fun n : ℕ+ ↦ lc K (p,n) * exp (-σ * PP.y (p,n)))
      (gfac K p * -log (1-weight K σ p)) := by
  have hf := ffac_pos K p
  let i (n : ℕ) : ℕ+ := ⟨ffac K p * (n+1), by positivity⟩
  have hi : Function.Injective i := by
    intro n m h
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hf (congrArg Subtype.val h))
  simp only [lc, coeff, PP.y, PP.p, PP.k]
  apply (hi.hasSum_iff (fun x hx ↦ ?_)).mp
  · have hlt : |weight K σ p| < 1 := by
      rw [weight, abs_of_pos (exp_pos _)]
      exact weight_lt K hs p
    refine ((hasSum_pow_div_log_of_abs_lt_one hlt).mul_left _).congr_fun fun n ↦ ?_
    simp only [Function.comp_apply]
    simp [i, weight, ← exp_nat_mul]
    field_simp
  · rw [ite_eq_right, zero_div, zero_mul]
    rintro ⟨(_|n), h⟩
    · simp at h
    · exact hx ⟨n, Subtype.ext h.symm⟩
private lemma pr_logits (hs : 1 < σ) :
    HasSum (fun i : Pr K ↦ -log (1-weight K σ i.1)) (logits K σ).re := by
  have := finite_over K
  have h : HasSum (fun p ↦ ∑' _ : Over K p, -log (1-weight K σ p)) (logits K σ).re := by
    refine (sum_real_logits K hs).1.prod_fiberwise fun p ↦ ?_
    rw [tsum_const, nsmul_eq_mul, Nat.card_coe_set_eq]
    exact atom_logits K hs p
  have hsum : Summable (fun i : Pr K ↦ -log (1-weight K σ i.1)) := by
    refine (summable_sigma_of_nonneg (fun i ↦ ?_)).mpr
      ⟨fun _ ↦ summable_of_hasFiniteSupport (Set.toFinite _), h.summable⟩
    exact neg_nonneg.mpr (log_nonpos (sub_nonneg.mpr (weight_lt K hs i.1).le)
      (sub_le_self _ (exp_pos _).le))
  rw [← h.tsum_eq, ← hsum.tsum_sigma]
  exact hsum.hasSum
local instance cabLaunchInst0345x1 : (fun {t : Sort _} (_ : t) => t) (@iiCancel) := @iiCancel
lemma moment_form (hs : 1 < σ) :
    moment K σ = ENNReal.ofReal (infFactor K σ * exp (logits K σ).re) := by
  have hs' := lt_trans zero_lt_one hs
  rw [OAI_S2Pin.NumberTheory.RankCircuits.Zeta.moment_mellin K hs', ENNReal.ofReal_mul (infFactor_pos K hs').le]
  have nz (i : II K) : (Ideal.absNorm i.val : ℝ) ≠ 0 := by
    rw [Ne, Nat.cast_eq_zero, Ideal.absNorm_eq_zero_iff]
    exact mem_nonZeroDivisors_iff_ne_zero.mp i.property
  let χ : II K →* ℝ≥0∞ := {
    toFun i := ep (-σ * log (Ideal.absNorm i.val))
    map_one' := by simp [ep]
    map_mul' i j := by
      rw [Submonoid.coe_mul, map_mul, Nat.cast_mul, log_mul (nz i) (nz j), mul_add, ep_add]
  }
  congr 1
  apply ((factorization K).euler χ).unique
  have h := (pr_logits K hs).rexp
  unfold HasProd at *
  refine ((ENNReal.continuous_ofReal.tendsto _).comp h).congr' ?_
  filter_upwards with s
  dsimp only [Function.comp_apply]
  rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (exp_pos _).le)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hw : χ ((factorization K).g i) = ENNReal.ofReal (weight K σ i.1) := by
    change ep (-σ * log (Ideal.absNorm i.2.val)) = _
    rw [norm_over K, Nat.cast_pow, log_pow]
    rfl
  have hl := weight_lt K hs i.1
  have hp : 0 ≤ weight K σ i.1 := (exp_pos _).le
  have hg := hasSum_geometric_of_lt_one hp hl
  rw [exp_neg, exp_log (sub_pos.mpr hl), ← hg.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ pow_nonneg hp _) hg.summable]
  simp_rw [hw, ENNReal.ofReal_pow hp]
end OAI.NumberTheory.RankCircuits.Zeta
end
end
-- OAI.NumberTheory.RankCircuits.Ramp.Mask
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Ramp
open NSA Growth ScaleSeq Igneous
open ShelfModel Lift
namespace Log
variable {x y : (fixed ℝ)}
theorem div (p : 0 < x) (q : 0 < y) :
    hlog (x/y) = hlog x - hlog y := by
  obtain ⟨j,X,Y,u,v⟩ := pair_rep_hy x y
  have h := ((plt (pz j) u).mp p).and ((plt (pz j) v).mp q)
  apply ((rep_map Real.log (pd u v)).eq_iff
    (ps (rep_map Real.log u) (rep_map Real.log v))).mpr
  exact h.mono fun _ b => Real.log_div b.1.ne' b.2.ne'
theorem mul (p : 0 < x) (q : 0 < y) :
    hlog (x*y) = hlog x + hlog y := by
  obtain ⟨j,X,Y,u,v⟩ := pair_rep_hy x y
  have h := ((plt (pz j) u).mp p).and ((plt (pz j) v).mp q)
  apply ((rep_map Real.log (pm u v)).eq_iff
    (pa (rep_map Real.log u) (rep_map Real.log v))).mpr
  exact h.mono fun _ b => Real.log_mul b.1.ne' b.2.ne'
theorem pow (x : (fixed ℝ)) (n : (fixed ℕ)) : hlog (x^n) = n*hlog x := by
  obtain ⟨j,X,N,u,v⟩ := pair_rep_hy x n
  apply ((rep_map Real.log (rep_map₂ (fun (a : ℝ) (b : ℕ) => a ^ b) u v)).eq_iff
    (pm (phnat (α:=ℝ) v) (rep_map Real.log u))).mpr
  exact Filter.Eventually.of_forall fun i => Real.log_pow (X i) (N i)
theorem sq (x : (fixed ℝ)) : hlog (x^2) = 2*hlog x := by
  obtain ⟨j,X,u⟩ := exists_rep_hy x
  rw [pow_two,two_mul]
  have z := rep_map Real.log u
  apply ((rep_map Real.log (pm u u)).eq_iff (pa z z)).mpr
  exact Filter.Eventually.of_forall fun i => by
    change Real.log (X i * X i) = Real.log (X i) + Real.log (X i)
    rw [← pow_two,Real.log_pow,Nat.cast_ofNat,two_mul]
theorem le (p : 0 < x) (q : 0 < y) : hlog x ≤ hlog y ↔ x ≤ y := by
  obtain ⟨j,X,Y,u,v⟩ := pair_rep_hy x y
  have h := ((plt (pz j) u).mp p).and ((plt (pz j) v).mp q)
  refine (ple (rep_map Real.log u) (rep_map Real.log v)).trans
    (Iff.trans ?_ (ple u v).symm)
  constructor
  · intro t
    exact (h.and t).mono fun _ b => (Real.log_le_log_iff b.1.1 b.1.2).mp b.2
  · intro t
    exact (h.and t).mono fun _ b => (Real.log_le_log_iff b.1.1 b.1.2).mpr b.2
theorem mono (p : 0 < x) (h : x ≤ y) : hlog x ≤ hlog y :=
  (le p (p.trans_le h)).2 h
theorem exp (x) : hlog (hexp x) = x := by
  obtain ⟨j,X,u⟩ := exists_rep_hy x
  apply ((rep_map Real.log (rep_map Real.exp u)).eq_iff u).mpr
  exact Filter.Eventually.of_forall fun _ => Real.log_exp _
theorem pos (x) : 0 < hexp x := by
  obtain ⟨j,X,u⟩ := exists_rep_hy x
  apply (plt (pz j) (rep_map Real.exp u)).mpr
  exact Filter.Eventually.of_forall fun _ => Real.exp_pos _
theorem inv (x) : hlog x⁻¹ = -hlog x := by
  obtain ⟨j,X,u⟩ := exists_rep_hy x
  apply ((rep_map Real.log (rep_map (fun a : ℝ => a⁻¹) u)).eq_iff
    (pn (rep_map Real.log u))).mpr
  exact Filter.Eventually.of_forall fun _ => Real.log_inv _
end Log
variable (E : EC.Env) (r : Row)
def maskP (t : (fixed ℝ)) : (fixed ℝ) :=
  hlog (visibleRate E r t) - 5*Igneous.W + 3*noiseCut
def trialP (t : (fixed ℝ)) : (fixed ℝ) :=
  hlog (visibleRate E r t) - 5*Igneous.W - noiseCut
def demand (t : (fixed ℝ)) : (fixed ℝ) :=
  invoice E (maskP E r t) (heightN E (rowLevel r))
variable {t : (fixed ℝ)}
theorem visible_pos (t : (fixed ℝ)) : 0 < visibleRate E r t :=
  div_pos (rowRate_pos ..) (pow_pos (zero_lt_one.trans_le (cut_size E _).1) 2)
private theorem depth42 (E : EC.Env) (r : Row) :
    0 < master E * depthRate E (rowLevel r) * boost (rowBit r) :=
  mul_pos (mul_pos (master_pos E) (zero_lt_one.trans_le (depthRate_size E _).1))
    (zero_lt_one.trans_le (boost_size _).1)
private theorem gap42 {u v : fixed ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : ¬ Growth.Grow u v 1) (n : ℕ) : u^n ≤ v := by
  by_contra! g
  apply h
  refine ⟨n,?_⟩
  rw [abs_of_nonneg hu,abs_of_nonneg hv,abs_one,mul_one]
  exact g.le.trans (pow_le_pow_left₀ hu (le_max_right _ _) _)
private theorem factors42 (ht : |t| ≤ clockCap) :
    let b := expJ 6
    0 < b ∧ b^4 ≤ master E ∧ cut E (rowLevel r) ≤ b ∧
    depthRate E (rowLevel r) ≤ b ∧ boost (rowBit r) ≤ b ∧
    hexp t ≤ b ∧ (hexp t)⁻¹ ≤ b := by
  have c := cut_size E (rowLevel r)
  have d := depthRate_size E (rowLevel r)
  have g := boost_size (rowBit r)
  have u := expU_expJ_gap 4095 6
  have e := clock_bound ht
  have a : expU 4095 ≤ expJ 6 := by
    simpa only [pow_one,expU] using gap42 (Log.pos _).le u.1.le u.2 1
  have v : expJ 1 ≤ expJ 6 := by
    simpa only [pow_one] using gap42 (expJ_large 1).1.le u.1.le (expJ_gap 1 6 (by decide)) 1
  have m : cut E (rowLevel r) ≤ expJ 6 := by
    apply le_trans _ v
    simpa only [pow_one] using gap42 (zero_le_one.trans c.1) (expJ_large 1).1.le c.2 1
  have t' := expU_expJ_gap 5120 6
  refine ⟨u.1,gap42 u.1.le (master_pos E).le (master_size E).2.1 4,m,?_,?_,
    e.2.1.trans a,e.2.2.trans a⟩
  · exact le_trans (by nlinarith only [d.1,d.2]) m
  · have hb : boost (rowBit r) ≤ expU 5120 := by
      simpa only [pow_one,expU] using gap42 (zero_le_one.trans g.1) (Log.pos _).le g.2 1
    apply hb.trans
    simpa only [pow_one,expU] using gap42 (Log.pos _).le t'.1.le t'.2 1
theorem price_shift (s t : (fixed ℝ)) :
    hlog (rowPrice E r s) - hlog (rowPrice E r t) = s - t := by
  rw [rowPrice,rowPrice,Log.div (rowRate_pos ..) (pow_pos (master_pos _) 2),
    Log.div (rowRate_pos ..) (pow_pos (master_pos _) 2),rowRate,rowRate]
  rw [Log.mul (depth42 E r) (Log.pos s),Log.mul (depth42 E r) (Log.pos t),Log.exp,Log.exp]
  ring
theorem price_log (t : (fixed ℝ)) :
    hlog (rowPrice E r t) =
      hlog (visibleRate E r t) - heightN E (rowLevel r) * bitMass E := by
  have h : 0 < side E (rowLevel r) := by
    rw [side_eq]
    exact div_pos (master_pos E) (zero_lt_one.trans_le (cut_size E _).1)
  rw [rowPrice_visible,Log.div (visible_pos ..) (pow_pos h 2),Log.sq,
    log_side,bitMass,height_cast]
  ring
theorem maskP_shift (s t : (fixed ℝ)) :
    maskP E r s - maskP E r t = s - t := by
  unfold maskP
  nlinarith [price_shift E r s t,price_log E r s,price_log E r t]
theorem trialP_eq (t : (fixed ℝ)) : trialP E r t = maskP E r t - 4*noiseCut := by
  unfold trialP maskP; ring
theorem trialP_shift (s t : (fixed ℝ)) :
    trialP E r s - trialP E r t = s - t := by
  rw [trialP_eq,trialP_eq,sub_sub_sub_cancel_right,maskP_shift]
theorem visible_log (ht : |t| ≤ clockCap) :
    J^7 ≤ hlog (visibleRate E r t) := by
  rw [← log_expJ 6]
  obtain ⟨hb,hM,hc,_,_,_,hv⟩ := factors42 E r ht
  have cp := zero_lt_one.trans_le (cut_size E (rowLevel r)).1
  have hp := Log.pos t
  refine Log.mono hb ((le_div_iff₀ (pow_pos cp 2)).mpr ?_)
  unfold rowRate
  apply (div_le_iff₀ hp).mp
  rw [div_eq_mul_inv]
  calc
    _ ≤ expJ 6 * (expJ 6)^2 * expJ 6 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ cp.le hc 2) hb.le)
        hv (inv_nonneg.mpr hp.le) (by positivity)
    _ = (expJ 6)^4 := by ring
    _ ≤ master E := hM
    _ ≤ _ := le_trans (le_mul_of_one_le_right (master_pos E).le (depthRate_size E _).1)
      (le_mul_of_one_le_right (mul_nonneg (master_pos E).le
        (zero_le_one.trans (depthRate_size E _).1)) (boost_size _).1)
theorem price_small (ht : |t| ≤ clockCap) :
    hlog (rowPrice E r t) ≤ -J^7 := by
  rw [← log_expJ 6, ← Log.inv]
  obtain ⟨hb,hM,_,hd,hg,hu,_⟩ := factors42 E r ht
  have m := master_pos E
  have d := zero_lt_one.trans_le (depthRate_size E (rowLevel r)).1
  have g := zero_lt_one.trans_le (boost_size (rowBit r)).1
  apply Log.mono (rowPrice_pos ..)
  rw [rowPrice,rowRate,inv_eq_one_div,div_le_div_iff₀ (pow_pos m 2) hb,one_mul]
  calc
    _ ≤ master E * expJ 6 * expJ 6 * expJ 6 * expJ 6 := by
      gcongr <;> exact (Log.pos t).le
    _ = master E * (expJ 6)^4 := by ring
    _ ≤ master E ^ 2 := by rw [pow_two];exact mul_le_mul_of_nonneg_left hM m.le
private theorem noise42 : 0 ≤ noiseCut ∧ 4 * noiseCut ≤ Igneous.W := by
  refine ⟨pow_nonneg (Q_pos 0).le _,?_⟩
  calc
    _ ≤ U * U^10 := mul_le_mul_of_nonneg_right (by linarith only [high42]) (pow_nonneg (Q_pos 0).le _)
    _ ≤ Igneous.W := by rw [← pow_succ'];exact pow_le_pow_right₀ unit42 (by decide)
private theorem width42 : 10 * Igneous.W ≤ J^7 := by
  have g : U^1025 ≤ J := gap42 (Q_pos 0).le (Q_pos 200).le (Q_gap (by decide)) _
  have h : 1 ≤ J := (one_le_pow₀ unit42).trans g
  refine le_trans (mul_le_mul_of_nonneg_right
    (show (10:fixed ℝ) ≤ U by linarith only [high42]) (pow_nonneg (Q_pos 0).le 1024)) ?_
  rw [← pow_succ']
  exact g.trans (by simpa only [pow_one] using pow_le_pow_right₀ h (show 1 ≤ (7:ℕ) by decide))
theorem maskP_bounds (ht : |t| ≤ clockCap) :
    4*Igneous.W ≤ maskP E r t ∧ maskP E r t ≤ heightN E (rowLevel r) * bitMass E := by
  unfold maskP
  constructor <;> linarith only [visible_log E r ht,price_small E r ht,price_log E r t,
    width42,noise42.1,noise42.2]
theorem demand_nonneg (t : (fixed ℝ)) : 0 ≤ demand E r t :=
  invoice_nonneg ..
theorem demand_estimate (ht : |t| ≤ clockCap) :
    |demand E r t - (-Igneous.W * hlog (rowPrice E r t))| ≤ 10*Igneous.W^2 := by
  obtain ⟨lo,hi⟩ := maskP_bounds E r ht
  have h := invoice_estimate E (by linarith only [lo,noise42.1,noise42.2]) hi
  rw [demand,price_log]
  rw [maskP] at h ⊢
  obtain ⟨a,b⟩ := abs_le.mp h
  have z : 0 ≤ Igneous.W := pow_nonneg (Q_pos 0).le _
  exact abs_le.mpr (by constructor <;> linarith only [a,b,mul_le_mul_of_nonneg_left noise42.2 z,mul_nonneg z noise42.1,sq_nonneg Igneous.W])
theorem demand_zero_price (ht : |t| ≤ clockCap) :
    |demand E r t - (-Igneous.W * hlog (rowPrice E r 0))| ≤ 10*Igneous.W^2 + Igneous.W*|t| := by
  have z : 0 ≤ Igneous.W := pow_nonneg (Q_pos 0).le _
  have h := demand_estimate E r ht
  have u := price_shift E r t 0
  rw [sub_zero] at u
  rw [show demand E r t - -Igneous.W * hlog (rowPrice E r 0) =
    (demand E r t - -Igneous.W * hlog (rowPrice E r t)) + -Igneous.W * t by
      linear_combination -Igneous.W * u]
  refine (abs_add_le ..).trans (add_le_add h ?_)
  rw [abs_mul,abs_neg,abs_of_nonneg z]
theorem mask_draw (ht : |t| ≤ clockCap) (u : (fixed ℝ)) (up : 0 ≤ u) (w : u ≤ 4*T) :
    u^2 - u^2 / U^65 - 1 ≤
      draw E (maskP E r t) (maskP E r (t-u)) (heightN E (rowLevel r)) := by
  have hu : maskP E r t - maskP E r (t-u) = u := by rw [maskP_shift]; ring
  obtain ⟨lo,hi⟩ := maskP_bounds E r ht
  simpa only [hu] using
    draw_lower E (q:=maskP E r (t-u)) (by linarith [noise42.1,noise42.2]) hi
      (by linarith) (by linarith)
theorem trialP_bounds (ht : |t| ≤ clockCap) :
    3*Igneous.W ≤ trialP E r t ∧ trialP E r t ≤ heightN E (rowLevel r) * bitMass E := by
  rw [trialP_eq]
  obtain ⟨a,b⟩ := maskP_bounds E r ht
  constructor <;> linarith [noise42.1,noise42.2]
theorem trial_debit (ht : |t| ≤ clockCap) :
    invoice E (trialP E r t) (heightN E (rowLevel r)) ≤ demand E r t + U^1040 := by
  obtain ⟨lo,hi⟩ := maskP_bounds E r ht
  rw [trialP_eq,demand]
  exact invoice_debit E (by linarith [noise42.1,noise42.2]) hi
    (by linarith [noise42.1]) (by linarith)
theorem trial_stroke (ht : |t| ≤ clockCap) (u : (fixed ℝ)) (up : 0 ≤ u) (w : u ≤ 4*T) :
    |stroke E (trialP E r t) (trialP E r (t-u)) (heightN E (rowLevel r))
      - u^2| ≤ u^2 / U^65 + 1 := by
  obtain ⟨lo,hi⟩ := trialP_bounds E r ht
  have hu : trialP E r t - trialP E r (t-u) = u := by rw [trialP_shift]; ring
  have ord : trialP E r (t-u) ≤ trialP E r t := by linarith
  have d := (draw_lower E lo hi ord (by linarith)).trans (draw_le E ord _)
  have s := stroke_upper E lo hi ord (by linarith)
  rw [hu] at s d
  exact abs_le.mpr (by constructor <;> linarith)
end OAI.NumberTheory.RankCircuits.Ramp
end
end
