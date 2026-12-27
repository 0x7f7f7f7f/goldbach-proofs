import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup105LdJoin

section zLdNarrow

/-! Comparison for Laurent weights and for original nonnegative supports. -/
noncomputable section
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment Filter Topology
open scoped Classical
namespace DSWBlock.Phase.Design
open TgfqtLongProof.EvalSum.Action Forms
open DSWBlock.Phase.Count hiding lifted
open Grid hiding powers part
open DSWBlock.Phase.Germ hiding value
open DSWBlock.Cover.Coords
variable [BasePrime] {I A J G : Type} [Fintype I] [Fintype A] [Fintype G]
  {d n q k M : ℕ} {S : Finset I} {r : Radii J I} {j : J} {i : I}
  {a : A → K} {W : A → Index I} {l : A}
variable {w : G → ℕ} {L₀ : Coeff G (FQ d)} {Y : ℝ} {u v : G}
variable {C H h x : ℝ} {v₀ : Var G → ℝ}

variable {B : Bands L₀ q M} {J' : Type}

lemma relax_circle {r : Radii J I} {s : Radii J' I} {h : I}
    (hr : ∀ j', ∃ j, (s j' h).val=(r j h).val ∧ ∀ i, i≠h → (s j' i).val ≤ (r j i).val) :
    Relax r s {h} := by
  intro j'
  obtain ⟨j,he,hb⟩ := hr j'
  refine ⟨j,fun u => prod_le_prod₀ (fun i _ => (zpow_pos (s j' i).2 _).le) (fun i _ => ?_)⟩
  by_cases hi : i=h
  · subst i;rw [he]
  have hu := u.property i (by simpa using hi)
  rw [←Int.toNat_of_nonneg hu,zpow_natCast,zpow_natCast]
  exact pow_le_pow_left₀ (s j' i).2.le (hb _ hi) _

lemma fit_circle {r : Radii J I} {s : Radii J' I} {f : Raw I n}
    (hr : ∀ j', ∃ j, ∀ i, (s j' i).val ≤ (r j i).val) (hf : FitsForm r f) :
    FitsForm s f := by
  intro T j'
  obtain ⟨j,hj⟩ := hr j'
  obtain ⟨C,hC,h⟩ := hf T j
  refine ⟨C,hC,fun u => le_trans ?_ (h u)⟩
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact prod_le_prod₀ (fun i _ => (pow_pos (s j' i).2 _).le)
    (fun i _ => pow_le_pow_left₀ (s j' i).2.le (hj _) _)

lemma fits_wide (D : Buffer B) {f : Raw (Ax k G) n} (hf : FitsForm (profile B k) f) :
    FitsForm (wide D k) f := by
  apply fit_circle _ hf
  rintro (_|b)
  · refine ⟨false,?_⟩
    rintro (_|p)
    · exact D.smaller.le
    exact le_rfl
  exact ⟨b,fun _ => le_rfl⟩

end DSWBlock.Phase.Design

end

end zLdNarrow

section zLdShrink

/-! A common radius just beyond one for all variables other than h. -/
noncomputable section
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment Filter Topology
open scoped Classical
namespace DSWBlock.Phase.Design
open TgfqtLongProof.EvalSum.Action Forms
open DSWBlock.Phase.Count hiding lifted
open Grid hiding powers part
open DSWBlock.Phase.Germ hiding value
open DSWBlock.Cover.Coords
variable [BasePrime] {I A J G : Type} [Fintype I] [Fintype A] [Fintype G]
  {d n q k M : ℕ} {S : Finset I} {r : Radii J I} {j : J} {i : I}
  {a : A → K} {W : A → Index I} {l : A}
variable {w : G → ℕ} {L₀ : Coeff G (FQ d)} {Y : ℝ} {u v : G}
variable {C H h x : ℝ} {v₀ : Var G → ℝ}

structure Cool (B : Bands L₀ q M) where
  y : ℝ
  large : 1<y
  small : ∀ b t, y≤B.v b t
  cost : B.h false * y^M < 1

lemma cooled (B : Bands L₀ q M) : Nonempty (Cool B) := by
  have hc : ∀ᶠ y : ℝ in 𝓝[>] 1, B.h false * y ^ M < 1 :=
    (show Continuous fun y : ℝ => B.h false * y ^ M by fun_prop).continuousWithinAt.eventually
      (gt_mem_nhds (by simpa using B.lower))
  have hs : ∀ᶠ y : ℝ in 𝓝[>] 1, ∀ b i, y ≤ B.v b i := by
    refine eventually_all.mpr fun b => eventually_all.mpr fun i => ?_
    exact mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds ((B.band b).phase.outer i))
  obtain ⟨y,hy,hb,he⟩ := (bigger.and (hs.and hc)).exists
  exact ⟨y,hy,hb,he⟩

variable {B : Bands L₀ q M}

def fixedRadius (G : Type) (k : ℕ) (s : J → ℝ) (hs : ∀ j, 0<s j)
    (y : ℝ) (hy : 1<y) : Radii J (Ax k G)
  | j, none => ⟨s j,hs j⟩
  | _, some _ => ⟨y,zero_lt_one.trans hy⟩

def cold (D : Cool B) (k : ℕ) : Radii Bool (Ax k G) :=
  fixedRadius G k B.h (fun b => (B.band b).low) D.y D.large

def coolOne (D : Cool B) (k : ℕ) (hs : 0<h) : Radii Unit (Ax k G) :=
  fixedRadius G k (fun _ => h) (fun _ => hs) D.y D.large

lemma cold_outer (D : Cool B) (k : ℕ) : Outer (cold D k) := by
  refine full_outer (j:=true) (cold D k true) ?_ (fun _ => rfl)
  rintro (_|p)
  · exact gamma_one.trans ((B.band true).high.trans B.upper)
  exact D.large

end DSWBlock.Phase.Design

end

end zLdShrink

section zLdSpace

/-! The inner-circle gap absorbs the factorial denominator in the principal part. -/
noncomputable section
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment Filter Topology
open scoped Classical
namespace DSWBlock.Phase.Design
open TgfqtLongProof.EvalSum.Action Forms
open DSWBlock.Phase.Count hiding lifted
open Grid hiding powers part
open DSWBlock.Phase.Germ hiding value
open DSWBlock.Cover.Coords
variable [BasePrime] {I A J G : Type} [Fintype I] [Fintype A] [Fintype G]
  {d n q k M : ℕ} {S : Finset I} {r : Radii J I} {j : J} {i : I}
  {a : A → K} {W : A → Index I} {l : A}
variable {w : G → ℕ} {L₀ : Coeff G (FQ d)} {Y : ℝ} {u v : G}
variable {C H h x : ℝ} {v₀ : Var G → ℝ}

variable {B : Bands L₀ q M}

lemma room_ratio {a b : ℝ} (ha : 0<a) (hb : 0<b) {n : ℤ} {m : ℕ} (hn : n=-(m:ℤ)) :
    b^n=(a/b)^m*a^n := by
  rw [hn,zpow_neg,zpow_neg,zpow_natCast,zpow_natCast,div_pow]
  field_simp

lemma room (D : Cool B) (E : Buffer B) (k : ℕ) :
    Room none (coolOne D k E.band.low) (cold D k) := by
  intro j
  have hb := (B.band j).low
  have he : E.z < B.h j := by
    cases j
    · exact E.smaller
    exact (E.smaller.trans B.lower).trans (gamma_one.trans ((B.band true).high.trans B.upper))
  refine ⟨E.z/B.h j,(div_pos E.band.low hb).le,(div_lt_one hb).mpr he,fun u hu => ?_⟩
  have hn : u.val none = -((depth none u + 1:ℕ):ℤ) := by
    unfold depth;omega
  have ha := room_ratio E.band.low hb hn
  simp only [Grid.weights,Fintype.prod_option]
  change (B.h j)^u.val none * (∏ t, D.y ^ u.val (some t)) ≤
      (E.z/B.h j)^(depth none u+1) * (E.z^u.val none * (∏ t, D.y ^ u.val (some t)))
  rw [ha,mul_assoc]

end DSWBlock.Phase.Design

end

end zLdSpace

section zLdCooler

/-! The coupling terms are small enough on both of the contracted disks. -/
noncomputable section
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment Filter Topology
open scoped Classical
namespace DSWBlock.Phase.Design
open TgfqtLongProof.EvalSum.Action Forms
open DSWBlock.Phase.Count hiding lifted
open Grid hiding powers part
open DSWBlock.Phase.Germ hiding value
open DSWBlock.Cover.Coords
variable [BasePrime] {I A J G : Type} [Fintype I] [Fintype A] [Fintype G]
  {d n q k M : ℕ} {S : Finset I} {r : Radii J I} {j : J} {i : I}
  {a : A → K} {W : A → Index I} {l : A}
variable {w : G → ℕ} {L₀ : Coeff G (FQ d)} {Y : ℝ} {u v : G}
variable {C H h x : ℝ} {v₀ : Var G → ℝ}

variable {B : Bands L₀ q M}

lemma cool_terms (D : Cool B) (k : ℕ) (hp : 0<h) (hb : h≤B.h false) :
    Cooler (amplify k L₀) (monoms k q M G) none (coolOne D k hp) := by
  intro a ha
  have hl : h*D.y^M<1 :=
    (mul_le_mul_of_nonneg_right hb (pow_pos (zero_lt_one.trans D.large) M).le).trans_lt D.cost
  let v : Var G → ℝ := fun _ => D.y
  rw [weight_val]
  have he : (fun i => (coolOne D k hp () i).val)=gauges k h v := by
    funext i;cases i <;>rfl
  rw [he]
  have hm := (B.band false).degree.1
  cases a using term_cases with
  | vertex i t => exact (Nat.zero_ne_one ha).elim
  | constant =>
    rw [hub_value,amplify_hub,norm_one,one_mul]
    exact hb.trans_lt B.lower
  | power i b =>
    rw [summit_value,amplify_summit,norm_one,one_mul]
    exact hl
  | pair i b =>
    rw [edge_value,amplify_edge,norm_one,one_mul]
    change h*(D.y*D.y)<1
    rw [←sq]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ D.large.le hm.le) hp.le).trans_lt hl

end DSWBlock.Phase.Design

end

end zLdCooler

section zLdCombine

/-! The weighted Euler operator and its cost on each monomial. -/
noncomputable section
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment Filter Topology
open scoped Classical
namespace DSWBlock.Phase.Design
open TgfqtLongProof.EvalSum.Action Forms
open DSWBlock.Phase.Count hiding lifted
open Grid hiding powers part
open DSWBlock.Phase.Germ hiding value
open DSWBlock.Cover.Coords
variable [BasePrime] {I A J G : Type} [Fintype I] [Fintype A] [Fintype G]
  {d n q k M : ℕ} {S : Finset I} {r : Radii J I} {j : J} {i : I}
  {a : A → K} {W : A → Index I} {l : A}
variable {w : G → ℕ} {L₀ : Coeff G (FQ d)} {Y : ℝ} {u v : G}
variable {C H h x : ℝ} {v₀ : Var G → ℝ}

def combine (M : ℕ) : Ax k G → K
  | none => 1
  | some (_, .inl _) => -(M:K)⁻¹
  | some (_, .inr _) => 0

def tally (c : I → K) (m : Index I) := ∑ i, c i * (m i:K)

lemma tally_coord (c : I → K) (t : I) : tally c (coord t)=c t := by simp [tally,coord]
lemma tally_add (c : I → K) (m n : Index I) : tally c (m+n)=tally c m+tally c n := by
  simp [tally,mul_add,sum_add_distrib]
lemma tally_mul (c : I → K) (m : Index I) (n : ℕ) : tally c (n • m)=n*tally c m := by
  simp [tally,smul_eq_mul,mul_left_comm,mul_sum]

lemma combine_norm (hM : Usable M) (i : Ax k G) : ‖combine M i‖ ≤ 1 := by
  rcases i with _|⟨j,b|u|u⟩ <;>simp [combine,hM.2.1]

lemma charge_formula (r : Radii J I) (S : Finset I) (j : J) (c : I → K) (l : A) :
    charge a W r S c l j =
      γ * (‖tally c (W l)‖ * ‖a l‖ * value (fun i => (r j i).val) (W l)) := by
  rw [charge,weight_val,mix]
  simp only [Grid.factor,←mul_assoc,←sum_mul,norm_mul,tally,γ]
  ring

lemma tally_cost (c : I → K) (hc : ∀ i, ‖c i‖≤1) (m : Index I) : ‖tally c m‖ ≤ 1 := by
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro i _
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (norm_natCast_padicComplex_le_one _ _)).trans (hc i)

end DSWBlock.Phase.Design

end

end zLdCombine

section zLdKill

/-! Killing the pure powers and suppressing the adjacent pair terms. -/
noncomputable section
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment Filter Topology
open scoped Classical
namespace DSWBlock.Phase.Design
open TgfqtLongProof.EvalSum.Action Forms
open DSWBlock.Phase.Count hiding lifted
open Grid hiding powers part
open DSWBlock.Phase.Germ hiding value
open DSWBlock.Cover.Coords
variable [BasePrime] {I A J G : Type} [Fintype I] [Fintype A] [Fintype G]
  {d n q k M : ℕ} {S : Finset I} {r : Radii J I} {j : J} {i : I}
  {a : A → K} {W : A → Index I} {l : A}
variable {w : G → ℕ} {L₀ : Coeff G (FQ d)} {Y : ℝ} {u v : G}
variable {C H h x : ℝ} {v₀ : Var G → ℝ}

def score (h : ℝ) (v : Var G → ℝ) (L₀ : Coeff G (FQ d)) (q M : ℕ) (t : Terms k G) :=
  ‖tally (combine M) (monoms k q M G t)‖ * ‖amplify k L₀ t‖ *
    value (gauges k h v) (monoms k q M G t)

lemma hub_score (L₀ : Coeff G (FQ d)) (q M k : ℕ) :
    score h v₀ L₀ q M (hub k G)=h := by
  rw [score,hub_value,amplify_hub,hub_exact,tally_coord]
  simp [combine]

lemma summit_score (L₀ : Coeff G (FQ d)) (hm : Usable M) (i : Fin (k+1)) (b : Bool) :
    score h v₀ L₀ q M (summit G i b)=0 := by
  rw [score,summit_exact,tally_add,tally_coord,tally_mul,tally_coord]
  have he : (M:K)≠0 := norm_pos_iff.mp (by rw [hm.2.1];exact zero_lt_one)
  simp [combine,cell,base,he]

lemma edge_score (B : Band L₀ q M C h x v₀) (i : Fin k) (b : Bool) :
    score h v₀ L₀ q M (edge G i b)=‖1-(M:K)⁻¹*2‖*(h*(x*x)) := by
  rw [score,edge_value,B.base,amplify_edge,norm_one,mul_one,edge_exact,tally_add,tally_add,
    tally_coord,tally_coord,tally_coord]
  congr 2
  change (1:K)+(-(M:K)⁻¹ + -(M:K)⁻¹)=_
  ring

lemma site_score (B : Band L₀ q M C h x v₀) (i : Fin (k+1)) (a : Label G) :
    score h v₀ L₀ q M (site i a) < C := by
  rw [score,site_term]
  apply lt_of_le_of_lt _ (B.phase.small a)
  apply mul_le_of_le_one_left (value_nonneg (fun t => (zero_lt_one.trans (B.phase.outer t)).le) _)
  exact (mul_le_of_le_one_right (norm_nonneg _) (amplified_small ..)).trans
    (tally_cost _ (combine_norm B.degree) _)

end DSWBlock.Phase.Design

end

end zLdKill

section zLdTop

/-! The logarithmic monomial h is the sole dominant term of the Euler combination. -/
noncomputable section
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment Filter Topology
open scoped Classical
namespace DSWBlock.Phase.Design
open TgfqtLongProof.EvalSum.Action Forms
open DSWBlock.Phase.Count hiding lifted
open Grid hiding powers part
open DSWBlock.Phase.Germ hiding value
open DSWBlock.Cover.Coords
variable [BasePrime] {I A J G : Type} [Fintype I] [Fintype A] [Fintype G]
  {d n q k M : ℕ} {S : Finset I} {r : Radii J I} {j : J} {i : I}
  {a : A → K} {W : A → Index I} {l : A}
variable {w : G → ℕ} {L₀ : Coeff G (FQ d)} {Y : ℝ} {u v : G}
variable {C H h x : ℝ} {v₀ : Var G → ℝ}

lemma outer_gain (B : Band L₀ q M C h x v₀) (hb : C < h) (ht : ‖(pz:K)‖*(x*x)<1)
    (t : Terms k G) (hne : t≠hub k G) : score h v₀ L₀ q M t < h := by
  cases t using term_cases with
  | vertex i a => exact (site_score B i a).trans hb
  | constant => exact (hne rfl).elim
  | power i b => rw [summit_score L₀ B.degree];exact B.low
  | pair i b =>
    rw [edge_score B,mul_left_comm]
    apply mul_lt_of_lt_one_right B.low
    exact (mul_le_mul_of_nonneg_right B.degree.2.2 (mul_self_nonneg x)).trans_lt ht

lemma last_euler {r : Radii J (Ax k G)} (B : Bands L₀ q M)
    (hr : (fun i => (r j i).val)=gauges k (B.h true) (B.v true)) :
    Final (amplify k L₀) (monoms k q M G) r {none} (combine M) (hub k G) j := by
  have he (t : Terms k G) : charge (amplify k L₀) (monoms k q M G) r {none} (combine M) t j =
      γ * score (B.h true) (B.v true) L₀ q M t := by rw [charge_formula,hr];rfl
  refine ⟨combine_norm (B.band true).degree,?_,?_,?_⟩
  · rw [he,hub_score]
    exact (mul_inv_cancel₀ gamma_pos.ne').symm.trans_lt
      (mul_lt_mul_of_pos_left ((B.band true).high.trans B.upper) gamma_pos)
  · intro t ht
    rw [he,he,hub_score]
    exact mul_lt_mul_of_pos_left (outer_gain (B.band true) B.upper B.tiny t ht) gamma_pos
  intro i hi
  rw [hub_exact]
  simp [coord,show i≠none by simpa using hi]

end DSWBlock.Phase.Design

end

end zLdTop

section zLdDescent

/-! Returning the fully acyclic Laurent complex to the original positive support. -/
noncomputable section
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment Filter Topology
open scoped Classical
namespace DSWBlock.Phase.Design
open TgfqtLongProof.EvalSum.Action Forms
open DSWBlock.Phase.Count hiding lifted
open Grid hiding powers part
open DSWBlock.Phase.Germ hiding value
open DSWBlock.Cover.Coords
variable [BasePrime] {I A J G : Type} [Fintype I] [Fintype A] [Fintype G]
  {d n q k M : ℕ} {S : Finset I} {r : Radii J I} {j : J} {i : I}
  {a : A → K} {W : A → Index I} {l : A}
variable {w : G → ℕ} {L₀ : Coeff G (FQ d)} {Y : ℝ} {u v : G}
variable {C H h x : ℝ} {v₀ : Var G → ℝ}

variable {B : Bands L₀ q M}

lemma go_down (D : Cool B) (E : Buffer B) (k : ℕ) :
    Grid.Descent (amplify k L₀) (monoms k q M G) (wide E k) none
      (coolOne D k E.band.low) (coolOne D k (B.band false).low) (cold D k) := by
  refine ⟨log_low k q M G,cool_terms D k _ E.smaller.le,cool_terms D k _ le_rfl,
    relax_circle ?_,room D E k,relax_circle ?_,relax_circle ?_⟩
  · intro _
    refine ⟨none,rfl,?_⟩
    rintro (_|t) ht
    · exact (ht rfl).elim
    exact D.small false _
  · intro b
    refine ⟨some b,rfl,?_⟩
    rintro (_|t) ht
    · exact (ht rfl).elim
    exact D.small b _
  intro _
  exact ⟨false,rfl,by rintro (_|t) _ <;> exact le_rfl⟩

lemma all_log_vanish (B : Bands L₀ q M) (k : ℕ) (e : Order (Ax k G)) :
    Vanishing (amplify k L₀) (monoms k q M G) (profile B k) {none} e (Fintype.card (Ax k G)) := by
  obtain ⟨D⟩ := cooled B
  obtain ⟨E⟩ := spare B
  have hu : Vanishing (amplify k L₀) (monoms k q M G) (wide E k) {none} e (Fintype.card (Ax k G)) :=
    (go_down D E k).vanish (wide_outer E k) (cold_outer D k) (wide_separation E k)
      (last_euler (j:=some true) B rfl)
  intro n hn f hf hb
  exact hu n hn f hf (fits_wide E hb)

end DSWBlock.Phase.Design

end

end zLdDescent

section zLdComplete

/-! Unconditional construction of all logarithmic auxiliary complexes. -/
noncomputable section
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment Filter Topology
open scoped Classical
namespace DSWBlock.Phase.Design
open TgfqtLongProof.EvalSum.Action Forms
open DSWBlock.Phase.Count hiding lifted
open Grid hiding powers part
open DSWBlock.Phase.Germ hiding value
open DSWBlock.Cover.Coords
variable [BasePrime] {I A J G : Type} [Fintype I] [Fintype A] [Fintype G]
  {d n q k M : ℕ} {S : Finset I} {r : Radii J I} {j : J} {i : I}
  {a : A → K} {W : A → Index I} {l : A}
variable {w : G → ℕ} {L₀ : Coeff G (FQ d)} {Y : ℝ} {u v : G}
variable {C H h x : ℝ} {v₀ : Var G → ℝ}

lemma log_odd (k : ℕ) (G : Type) [Fintype G] : Odd (Fintype.card (Ax k G)) := by
  refine ⟨(k+1)*(1+Fintype.card G),?_⟩
  simp [Ax,Var]
  ring

lemma log_data (B : Bands L₀ q M) (k : ℕ) :
    Nonempty (LogData (graft k L₀) (monoms k q M G) none) :=
  ⟨amplify k L₀,Fintype.equivFin _,profile B k,by simp [amplify,teich],log_odd k G,
    B.speed k,all_log_vanish B k _⟩

theorem linked (hd : 0<d) (hq : 3<pz^d) (hs : Cover.Coords.Shape L₀ w) :
    LinkedForm (Cover.Coords.coeff L₀) (powers (pz^d)) := by
  obtain ⟨M,⟨B⟩⟩ := choose_bands hs hd hq
  exact fun k => ⟨M,log_data B k⟩

theorem valid (hd : 0<d) (hq : 3<pz^d) (hs : Cover.Coords.Shape L₀ w)
    {c : ℕ} (ha : Access L₀ c) (hR : Routes L₀) : Valid L₀ (pz^d) c := by
  obtain ⟨Y,hY,hY'⟩ := exists_between gamma_gap
  obtain ⟨x,hx,h⟩ := (bigger.and (admissible hY hY' hs hd hq)).exists
  exact ⟨⟨_,affine_data hY hx h hd ha hR⟩,linked hd hq hs⟩

def AllRoutes := ∀ [BasePrime] (d : ℕ), 0 < d → 3 < pz^d →
  ∀ (G : Type) [Fintype G] (L : Coeff G (FQ d)) (w : G → ℕ), Cover.Coords.Shape L w → Routes L

omit [BasePrime] in
theorem AllRoutes.systems (h : AllRoutes) : Systems := by
  intro p d hd hq G _ L w hs c ha
  exact valid hd hq hs ha (h d hd hq G L w hs)

omit [BasePrime] in
theorem AllRoutes.infinite (h : AllRoutes) : AllInfinite := Systems.infinite (AllRoutes.systems h)

end DSWBlock.Phase.Design

end

end zLdComplete
