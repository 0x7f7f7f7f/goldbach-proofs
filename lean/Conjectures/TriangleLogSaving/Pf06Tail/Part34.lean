import Conjectures.TriangleLogSaving.Pf06Tail.Part33
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticSieveProof
import Conjectures.TriangleLogSaving.Pf06Tail.Part22
import Conjectures.TriangleLogSaving.Pf06Tail.Part31
import Conjectures.TriangleLogSaving.Pf06Tail.Part21

namespace GoldbachResearchTail.PF06
open Real Filter
noncomputable section

theorem square_sieve : SquareSieve := OAI.Ostmann.publishedQuadraticLargeSieve

theorem supersquare_power {η : ℝ} (he : 0 < η) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, SuperSquare η X k →
      (capacity X k : ℝ)*(X : ℝ)^(extraPower η/2) ≤ B * X :=
  power_of_sieve square_sieve he

theorem supersquare_weighted {η : ℝ} (he : 0 < η) (A : ℕ) {ε : ℝ} (hp : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, SuperSquare η X k →
      (capacity X k : ℝ) * (log X)^A < ε * quota X :=
  weighted_of_sieve square_sieve he A hp

theorem supersquare_upper {η : ℝ} (he : 0 < η) {ε : ℝ} (hp : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, 1 ≤ quota X ∧ ∀ k : ℕ, SuperSquare η X k →
      ∀ R ∈ (primes X).powersetCard (quota X), ∀ S ∈ (primes X).powersetCard (quota X),
        rawAgree R S k → ∀ z ∈ cuts X, |count R z - count S z| < ε * quota X := by
  filter_upwards [eventually_quota,supersquare_weighted he 0 hp] with X h u
  refine ⟨h.1,?_⟩
  intro k hk R hR S hS hag z hz
  have a := u k hk
  rw [pow_zero,mul_one] at a
  have v : gap X k ≤ capacity X k := by rw [gap_eq h.2]; exact min_le_right _ _
  exact lt_of_le_of_lt (gap_le hR hS ((raw_iff _ _ _).mp hag) hz)
    (lt_of_le_of_lt (Nat.cast_le.mpr v) a)

end
end GoldbachResearchTail.PF06

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

abbrev Pattern := ℕ → ℝ

def signedOn (T : Finset ℕ) (w : Pattern) := ∀ p ∈ T, (w p)^2 = 1

def links (P : Finset ℕ) : Edges := (P ×ˢ P).filter fun e => e.1 ≠ e.2

def signsOf (e : Edge) : Pattern := corr columns e.1 e.2

def sync (T : Finset ℕ) (w : Pattern) (e : Edge) :=
  (∑ p ∈ T, w p * signsOf e p) / T.card

variable {X Y k j : ℕ} {T U P Q : Finset ℕ} {w : Pattern} {e : Edge}

theorem signs_sq (e : Edge) (p : ℕ) : signsOf e p ^ 2 = 1 :=
  corr_binary (cols_binary {p}) _ _ _ (mem_singleton_self _)

theorem signedOn.ones (T : Finset ℕ) : signedOn T 1 := by simp [signedOn]

theorem signedOn.mul (h : signedOn T w) (e : Edge) :
    signedOn T (fun p => w p*signsOf e p) := fun p i => by
  rw [mul_pow,h p i,signs_sq,one_mul]

theorem mem_links : e ∈ links P ↔ e.1 ∈ P ∧ e.2 ∈ P ∧ e.1 ≠ e.2 := by
  simp [links,and_assoc]

theorem links_mono (a : P ⊆ Q) : links P ⊆ links Q := by
  intro e i
  obtain ⟨s,t,u⟩ := mem_links.mp i
  exact mem_links.mpr ⟨a s,a t,u⟩

theorem links_le (P : Finset ℕ) : (links P).card ≤ P.card^2 :=
  (card_le_card (filter_subset _ _)).trans_eq (by rw [card_product,sq])

theorem sync_abs (h : signedOn T w) (e : Edge) : |sync T w e| ≤ 1 := by
  change |(∑ p ∈ T, w p*signsOf e p) / T.card| ≤ 1
  rw [← kraw_one]
  exact kraw_abs (h.mul e) _

theorem sync_swap (T : Finset ℕ) (w : Pattern) (e : Edge) :
    sync T w e.swap = sync T w e := by
  simp only [sync,signsOf,corr,Prod.fst_swap,Prod.snd_swap]
  exact congrArg (· / (T.card:ℝ)) (sum_congr rfl fun p _ => by ring)

theorem link_modulus (a : 2 ≤ X) (u : e ∈ links (primes X)) :
    modulusOf e ∈ oddSupport (4*X^2) := by
  obtain ⟨l,r,t⟩ := mem_links.mp u
  have f : Separate (primes X) {e} := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · simpa
    · simpa
    · simp
    · simp
    · simpa
  have d := f.modulus a (mem_singleton_self e)
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(show 1 ≤ X^2 by nlinarith).trans d.lower,d.upper⟩,
    d.odd,d.squarefree⟩

theorem link_sum (a : 2 ≤ X) (f : ℕ → ℝ) (p : ∀ x, 0 ≤ f x) :
    (∑ e ∈ links (primes X), f (modulusOf e)) ≤ 2 * ∑ x ∈ oddSupport (4*X^2), f x := by
  let E := links (primes X)
  let g (e : Edge) := (decide (e.1 ≤ e.2),modulusOf e)
  have i : Set.InjOn g (E : Set Edge) := by
    intro e u t v eq
    obtain ⟨l,_,_⟩ := mem_links.mp u
    obtain ⟨r,c,_⟩ := mem_links.mp v
    have w := pair_product_eq (mem_filter.mp l).2 (mem_filter.mp r).2 (mem_filter.mp c).2
      (congrArg Prod.snd eq) (congrArg Prod.fst eq)
    exact Prod.ext w.1 w.2
  have s : E.image g ⊆ (univ : Finset Bool) ×ˢ oddSupport (4*X^2) :=
    image_subset_iff.mpr fun e u => mem_product.mpr ⟨mem_univ _,link_modulus a u⟩
  have t := sum_le_sum_of_subset_of_nonneg (f := fun z : Bool × ℕ => f z.2) s (fun _ _ _ => p _)
  rw [sum_image i] at t
  simpa only [g,E,sum_product,sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat]
    using t

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Robust

variable {X k j i r s a h l J n m : ℕ} {T P Q U : Finset ℕ} {H : Masks}
variable {E : Edges} {e g : Edge} {f w v : Pattern} {p t c z b d C B κ δ η : ℝ}

def debt (T : Finset ℕ) (f : Pattern) := ∑ j ∈ T, (1-f j)

theorem debt_mono (u : U ⊆ T) (q : signedOn T f) : debt U f ≤ debt T f := by
  refine sum_le_sum_of_subset_of_nonneg u fun i h _ => ?_
  nlinarith only [q i h,sq_nonneg (f i-1)]

theorem step (q : signedOn T f) (p : 1/2 ≤ t)
    (h : j+1 ≤ T.card) (v : t*T.card + 2*((j:ℝ)+1) ≤ ∑ i ∈ T, f i) :
    0 ≤ kraw T f j ∧ t * kraw T f j ≤ kraw T f (j+1) := by
  have a : 0 < t := by linarith only [p]
  induction j with
  | zero =>
    have y : 0 < (T.card:ℝ) := by exact_mod_cast h
    rw [kraw_zero,kraw_one,mul_one,le_div_iff₀ y]
    exact ⟨zero_le_one,by push_cast at v;linarith only [v]⟩
  | succ j ih =>
    rw [Nat.cast_succ] at v
    obtain ⟨b,d⟩ := ih (by omega) (by linarith only [v])
    have c := (mul_nonneg a.le b).trans d
    have m : (j:ℝ)+1 < T.card := by exact_mod_cast (show j+1 < T.card from h)
    have e := mul_le_mul_of_nonneg_right p b
    have l := mul_le_mul_of_nonneg_left (show kraw T f j ≤ 2*kraw T f (j+1) by
      linarith only [e,d]) (show 0 ≤ (j:ℝ)+1 by positivity)
    refine ⟨c,le_of_mul_le_mul_left ?_ (sub_pos.mpr m)⟩
    linarith only [kraw_step q h,l,mul_le_mul_of_nonneg_right v c,c,
      mul_nonneg (show 0 ≤ (j:ℝ)+1 by positivity) (mul_nonneg a.le c)]

theorem layer_lower (q : signedOn T f) (p : 1/2 ≤ t)
    (s : r ≤ T.card) (e : debt T f + 2*r ≤ (1-t)*T.card) :
    (T.card.choose r:ℝ) * t^r ≤ layer T f r := by
  rw [← kraw_to_layer s]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  induction r with
  | zero => rw [pow_zero,kraw_zero]
  | succ r ih =>
    rw [Nat.cast_succ] at e
    have g := ih (by omega) (by linarith only [e])
    rw [pow_succ']
    apply (mul_le_mul_of_nonneg_left g (by linarith only [p] : 0 ≤ t)).trans
    apply (step q p s ?_).2
    rw [debt,sum_sub_distrib,sum_const,nsmul_eq_mul] at e
    linarith only [e]

end Robust

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Robust

variable {X k j i r s a h l J n m : ℕ} {T P Q U : Finset ℕ} {H : Masks}
variable {E : Edges} {e g : Edge} {f w v : Pattern} {p t c z b d C B κ δ η : ℝ}

def sumSigns (H : Masks) (f : Pattern) := ∑ U ∈ H, ∏ i ∈ U, f i

theorem merge_sum (s : ∀ U ∈ H, U ⊆ range (Strata.offset a l j)) (f : Pattern) (r : ℕ) :
    sumSigns ((H ×ˢ (shelf a l j).powersetCard r).image merge) f =
    sumSigns H f * layer (shelf a l j) f r := by
  unfold sumSigns layer
  have inj : Set.InjOn merge (H ×ˢ (shelf a l j).powersetCard r : Finset _) := merge_inj s
  rw [sum_image inj,sum_product,sum_mul]
  refine sum_congr rfl fun U m => ?_
  rw [mul_sum]
  refine sum_congr rfl fun V g => ?_
  have d : Disjoint U V := disjoint_left.mpr fun i p q =>
    (mem_range.mp (s U m p)).not_ge (mem_Ico.mp ((mem_powersetCard.mp g).1 q)).1
  exact prod_union d

theorem grids (v : Enough a h l J) (r : ℕ) :
    ∃ H : Masks, (∀ U ∈ H, U ⊆ range (Strata.offset a l J) ∧ atom U ≤ (reach a h J ^ r)^2) ∧
      H.card = ∏ i ∈ range J, (index a i*l).choose r ∧
      ∀ f : Pattern, sumSigns H f = ∏ i ∈ range J, layer (shelf a l i) f r := by
  induction J with
  | zero => exact ⟨{∅},by simp [atom,reach,sumSigns]⟩
  | succ j ih =>
    obtain ⟨P,q,b,u⟩ := ih fun _ i => v _ (Nat.lt_succ_of_lt i)
    let W := (shelf a l j).powersetCard r
    have s := fun U m => (q U m).1
    refine ⟨(P ×ˢ W).image merge,?_,?_,?_⟩
    · intro U c
      obtain ⟨⟨Y,Z⟩,m,rfl⟩ := mem_image.mp c
      obtain ⟨e,n⟩ := mem_product.mp m
      obtain ⟨sy,wy⟩ := q Y e
      obtain ⟨sz,wz⟩ := mem_powersetCard.mp n
      have d : Disjoint Y Z := disjoint_left.mpr fun i hi t =>
        (mem_range.mp (sy hi)).not_ge (mem_Ico.mp (sz t)).1
      have o : atom Z ≤ ((index a j*h)^r)^2 := by
        calc
          _ ≤ ∏ _i ∈ Z, (index a j*h)^2 := prod_le_prod fun i hi =>
            valid_count (v j (Nat.lt_succ_self _)) i (mem_Ico.mp (sz hi)).2
          _ = _ := by rw [prod_const,wz,← pow_mul,← pow_mul,mul_comm 2]
      constructor
      · exact union_subset (sy.trans (range_mono (by rw [offset_next];omega)))
          (fun _ h => mem_range.mpr (mem_Ico.mp (sz h)).2)
      · rw [show merge (Y,Z) = Y ∪ Z from rfl,
          show atom (Y ∪ Z) = atom Y * atom Z from prod_union d,reach_next,mul_pow,mul_pow]
        exact Nat.mul_le_mul wy o
    · have inj : Set.InjOn merge (P ×ˢ W : Finset _) := merge_inj s
      rw [card_image_of_injOn inj,card_product,b,prod_range_succ]
      unfold W
      rw [card_powersetCard,shelf_size]
    intro f
    unfold W
    rw [merge_sum s,u,prod_range_succ]

end Robust

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Robust

variable {X k j i r s a h l J n m : ℕ} {T P Q U : Finset ℕ} {H : Masks}
variable {E : Edges} {e g : Edge} {f w v : Pattern} {p t c z b d C B κ δ η : ℝ}

theorem shelf_sub (d : i < J) :
    shelf a l i ⊆ range (Strata.offset a l J) := by
  have v : Strata.offset a l (i+1) ≤ Strata.offset a l J :=
    sum_le_sum_of_subset_of_nonneg (range_mono d) (fun _ _ _ => Nat.zero_le _)
  exact fun _ m => mem_range.mpr ((mem_Ico.mp m).2.trans_le v)

theorem grid_signal (u : 1/2 ≤ t) (v : t ≤ 1) (e : r ≤ l)
    (q : signedOn (range (Strata.offset a l J)) f)
    (p : debt (range (Strata.offset a l J)) f + 2*r ≤ (1-t)*l)
    (b : H.card = ∏ i ∈ range J, (index a i*l).choose r)
    (s : sumSigns H f = ∏ i ∈ range J, layer (shelf a l i) f r) :
    (H.card:ℝ) * t^(r*J) ≤ sumSigns H f := by
  have z : 0 ≤ t := by linarith only [u]
  have w (i : ℕ) (d : i ∈ range J) :
      ((index a i*l).choose r:ℝ) * t^r ≤ layer (shelf a l i) f r := by
    have h := shelf_sub (a:=a) (l:=l) (mem_range.mp d)
    have m : l ≤ (shelf a l i).card := by
      rw [shelf_size]
      exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    rw [← shelf_size]
    apply layer_lower (fun _ j => q _ (h j)) u (e.trans m)
    exact (add_le_add_left (debt_mono h q) _).trans (p.trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr m) (sub_nonneg.mpr v)))
  have t' := prod_le_prod₀ (fun i h => by positivity) w
  rw [prod_mul_distrib,prod_const,card_range,← pow_mul] at t'
  rw [b,s,Nat.cast_prod]
  exact t'

theorem grid_size (p : 0 < t)
    (s : H.card = ∏ i ∈ range J, (index a i*l).choose r)
    (q : ∀ i < J, ((index a i:ℝ)*h*t)^r ≤ ((index a i*l).choose r:ℝ)) :
    (reach a h J:ℝ)^r * t^(r*J) ≤ (H.card:ℝ) := by
  rw [s,Nat.cast_prod]
  have d := prod_le_prod₀ (s:=range J) (fun _ _ => by positivity)
    (fun i y => q i (mem_range.mp y))
  rw [prod_pow,prod_mul_distrib,prod_const,card_range,mul_pow,← pow_mul,mul_comm J r] at d
  simpa only [reach,Nat.cast_prod,Nat.cast_mul] using d

end Robust

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Robust

variable {X k j i r s a h l J n m : ℕ} {T P Q U : Finset ℕ} {H : Masks}
variable {E : Edges} {e g : Edge} {f w v : Pattern} {p t c z b d C B κ δ η : ℝ}

def channel (e : Edge) (j : ℕ) := signsOf e (primeCol j)
def directed (w : Pattern) (e : Edge) (j : ℕ) := w j * channel e j
def loss (k : ℕ) (w : Pattern) (e : Edge) := debt (range k) (directed w e)

theorem directed_ok (b : signedOn T w) (e : Edge) : signedOn T (directed w e) := by
  intro j h
  rw [directed,channel,mul_pow,b j h,signs_sq,mul_one]

theorem loss_mono (b : signedOn (range k) w) (v : m ≤ k) (e : Edge) :
    loss m w e ≤ loss k w e := debt_mono (range_mono v) (directed_ok b e)

theorem channel_xor (e : Edge) (j : ℕ) :
    channel e j = (sgn (xorRow primeTable e j):ℝ) := by
  simp only [channel,signsOf,corr,columns,xorRow,primeTable,GoldbachResearchTail.PF06.sgn]
  split_ifs <;> simp_all

theorem product_eq (o : Valid X k) (p : e.1 ∈ primes X) (q : e.2 ∈ primes X)
    (s : U ⊆ range k) :
    ∏ i ∈ U, channel e i = jac (modulusOf e) (atom U) := by
  rw [modulusOf,xor_jac o p q (mem_powerset.mpr s),← xor_ext (mem_powerset.mpr s),walsh,
    Int.cast_prod]
  exact prod_congr rfl fun i _ => channel_xor e i

theorem loss_eq (k : ℕ) (x : ℕ → Bool) (e : Edge) :
    loss k (fun j => (GoldbachResearchTail.PF06.sgn (x j):ℝ)) e =
    2*((range k).filter (fun j => xorRow primeTable e j ≠ x j)).card := by
  rw [loss,debt,show 2*((range k).filter (fun j => xorRow primeTable e j ≠ x j)).card =
    ∑ _ ∈ (range k).filter (fun j => xorRow primeTable e j ≠ x j), (2:ℝ) by
      rw [sum_const,nsmul_eq_mul,mul_comm],sum_filter]
  refine sum_congr rfl fun j _ => ?_
  rw [directed,channel_xor]
  cases xorRow primeTable e j <;> cases x j <;> norm_num [GoldbachResearchTail.PF06.sgn]

theorem sum_channel (o : Valid X k) (p : Separate (primes X) E)
    (s : ∀ U ∈ H, U ⊆ range k) (w : Pattern) :
    ∑ e ∈ E, sumSigns H (directed w e) =
      ∑ U ∈ H, (∏ i ∈ U, w i) * (∑ e ∈ E, jac (modulusOf e) (atom U)) := by
  unfold sumSigns
  rw [sum_comm]
  refine sum_congr rfl fun U b => ?_
  rw [mul_sum]
  exact sum_congr rfl fun e d => by
    rw [← product_eq o (p.left e d) (p.right e d) (s U b),← prod_mul_distrib]
    rfl

end Robust

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Robust

variable {X k j i r s a h l J n m : ℕ} {T P Q U : Finset ℕ} {H : Masks}
variable {E : Edges} {e g : Edge} {f w v : Pattern} {p t c z b d C B κ δ η : ℝ}

theorem jacobi_energy (p : Separate (primes X) E) (x : 2 ≤ X)
    (h : ∀ U ∈ H, atom U ≤ X^2) :
    ∑ U ∈ H, (∑ e ∈ E, jac (modulusOf e) (atom U))^2 ≤
      Gaussian.constant * (X:ℝ)^2 * E.card := by
  obtain ⟨s,n⟩ := p.moduli x
  have i : Set.InjOn modulusOf (E : Set Edge) := card_image_iff.mp n
  have y : H.image atom ⊆ Gaussian.basis (X^2) := by
    intro a ha
    obtain ⟨U,c,rfl⟩ := mem_image.mp ha
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨atom_pos _,h U c⟩,atom_squarefree _⟩
  calc
    _ = ∑ a ∈ H.image atom, (∑ d ∈ E.image modulusOf, jac d a)^2 := by
      rw [sum_image atom_inj.injOn]
      exact sum_congr rfl fun U _ => by rw [sum_image i]
    _ ≤ ∑ a ∈ Gaussian.basis (X^2), (∑ d ∈ E.image modulusOf, jac d a)^2 :=
      sum_le_sum_of_subset_of_nonneg y fun _ _ _ => sq_nonneg _
    _ ≤ _ := by
      have r := Gaussian.matched_sieve (by nlinarith) s
      rw [n,Nat.cast_pow] at r
      exact r

theorem detector (p : Separate (primes X) E) (x : 2 ≤ X) (o : Valid X k)
    (u : ∀ U ∈ H, U ⊆ range k ∧ atom U ≤ X^2) (b : signedOn (range k) w)
    (q : 0 ≤ t) (y : ∀ e ∈ E, (H.card:ℝ)*t ≤ sumSigns H (directed w e)) :
    (E.card:ℝ)*H.card*t^2 ≤ Gaussian.constant*(X:ℝ)^2 := by
  have a := sum_le_sum y
  rw [sum_const,nsmul_eq_mul,sum_channel o p (fun U m => (u U m).1)] at a
  have f := (pow_le_pow_left₀ (by positivity) a 2).trans
    (sum_mul_sq_le_sq_mul_sq H (fun U => ∏ i ∈ U, w i)
      (fun U => ∑ e ∈ E, jac (modulusOf e) (atom U)))
  have l : ∑ U ∈ H, (∏ i ∈ U, w i)^2 = (H.card:ℝ) := by
    calc
      _ = ∑ _ ∈ H, (1:ℝ) := by
        refine sum_congr rfl fun U m => ?_
        rw [← prod_pow]
        exact prod_eq_one fun i d => b i ((u U m).1 d)
      _ = _ := by simp
  rw [l] at f
  have s := f.trans (mul_le_mul_of_nonneg_left
    (jacobi_energy p x (fun U m => (u U m).2)) (Nat.cast_nonneg _))
  by_cases j : 0 < E.card*H.card
  · apply le_of_mul_le_mul_left _ (show 0 < (E.card:ℝ)*H.card by exact_mod_cast j)
    linarith only [s]
  have c : (E.card:ℝ)*H.card = 0 := by exact_mod_cast (by omega : E.card*H.card = 0)
  rw [c,zero_mul]
  exact mul_nonneg Gaussian.constant_pos.le (sq_nonneg _)

end Robust

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Robust

variable {X k j i r s a h l J n m : ℕ} {T P Q U : Finset ℕ} {H : Masks}
variable {E : Edges} {e g : Edge} {f w v : Pattern} {p t c z b d C B κ δ η : ℝ}

variable {α β q : ℝ}

theorem spare (v : α < β) : ∃ t : ℝ, 1/2 ≤ t ∧ t < 1 ∧ exp α ≤ exp β*t^2 := by
  obtain ⟨t,h,d⟩ := exists_between (max_lt (show (1:ℝ)/2 < 1 by norm_num)
    (show exp ((α-β)/2) < 1 from exp_lt_one_iff.mpr (by linarith)))
  obtain ⟨a,b⟩ := max_lt_iff.mp h
  refine ⟨t,a.le,d,?_⟩
  have e := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le b.le 2) (exp_pos β).le
  rwa [sq (exp _),← exp_add,← exp_add,show β+((α-β)/2+(α-β)/2)=α by ring] at e

theorem grid_detector (x : 2 ≤ X) (j : 0 < J) (v : Enough a h l J)
    (y : ((a+J)*h)^2 ≤ X) (m' : Strata.offset a l J ≤ k)
    (b : 0 < r) (z : reach a h J ^ r ≤ X) (d : (r.factorial:ℝ) ≤ ((r:ℝ)/exp β)^r)
    (q' : 0 < q) (n : (q*h+1)*r ≤ (l:ℝ))
    (e : 1/2 ≤ t) (u : t ≤ 1) (c : exp α ≤ exp β*t^2)
    (p : Separate (primes X) E) (g : signedOn (range k) w)
    (f : ∀ e ∈ E, loss k w e + 2*r ≤ (1-t)*l) :
    (E.card:ℝ)*((reach a h J:ℝ)^r * (q*exp α)^(r*J)) ≤ Gaussian.constant*(X:ℝ)^2 := by
  obtain ⟨H,H',a',a''⟩ := grids v r
  have r' : r ≤ l := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    linarith only [n,show 0 ≤ q*h*r by positivity]
  have t' : 0 ≤ t := by linarith only [e]
  have o := fun i h => g i (range_mono m' h)
  have k' (e' : Edge) (i : e' ∈ E) :
      (H.card:ℝ) * t^(r*J) ≤ sumSigns H (directed w e') :=
    grid_signal e u r' (directed_ok o e') ((add_le_add_left (loss_mono g m' e') _).trans (f e' i))
      a' (a'' _)
  have l' := detector p x (v.valid j y)
    (fun U h => ⟨(H' U h).1,(H' U h).2.trans (Nat.pow_le_pow_left z _)⟩) o (by positivity) k'
  have i' := grid_size (h:=h) (r:=r) (show 0 < q*exp β by positivity) a'
    (fun i _ => select_lower q' (show 1 ≤ index a i from Nat.succ_pos _) b d n)
  have bound : q*exp α ≤ q*exp β*t^2 := by rw [mul_assoc];exact mul_le_mul_of_nonneg_left c q'.le
  apply le_trans _ l'
  rw [mul_assoc (E.card:ℝ),← pow_mul,mul_comm (r*J) 2,pow_mul t 2 (r*J)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right i' (by positivity))
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) bound _) (by positivity)

end Robust

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Robust

variable {X k j i r s a h l J n m : ℕ} {T P Q U : Finset ℕ} {H : Masks}
variable {E : Edges} {e g : Edge} {f w v : Pattern} {p t c z b d C B κ δ η : ℝ}

def scale (X : ℕ) := (L X)^2/F X

theorem allowance (P : Plan δ κ) (u : t < 1) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ X : ℕ in atTop,
      η*scale X + 2*Strata.order P.a P.J P.d X ≤
        (1-t)*Strata.length P.a P.J P.d P.q X := by
  let x := P.q*P.d/(P.J:ℝ)
  have p : 0 < P.q := P.ratio
  have a := P.many
  have b := P.level
  have v : 0 < x := by unfold x;positivity
  have z : 0 < 1-t := sub_pos.mpr u
  refine ⟨(1-t)*(x/2)/2,by positivity,?_⟩
  have h := ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (height_top P.level))
  filter_upwards [good_logs,h.eventually (eventually_ge_atTop (4/((1-t)*P.q))),
    (length_ratio P.a P.many P.level P.ratio).eventually
      (lt_mem_nhds (show x/2 < x by linarith only [v]))] with X j g e
  let l := Strata.length P.a P.J P.d P.q X
  let r := Strata.order P.a P.J P.d X
  have d : x/2*scale X ≤ l := by
    change x/2 < (l:ℝ)*F X/(L X)^2 at e
    have w := (lt_div_iff₀ (sq_pos_of_pos j.2.1)).mp e
    rw [scale,← mul_div_assoc,div_le_iff₀ j.2.2]
    exact w.le
  have s : 4 ≤ (height P.d X:ℝ)*((1-t)*P.q) :=
    (div_le_iff₀ (by positivity)).mp g
  have i : (P.q*height P.d X+1)*r ≤ (l:ℝ) := Nat.le_ceil _
  have o : 4*(r:ℝ) ≤ (1-t)*l := by
    linarith only [mul_le_mul_of_nonneg_left i z.le,
      mul_le_mul_of_nonneg_right s (Nat.cast_nonneg (α:=ℝ) r),
      mul_nonneg z.le (Nat.cast_nonneg (α:=ℝ) r)]
  change (1-t)*(x/2)/2*scale X + 2*(r:ℝ) ≤ (1-t)*l
  linarith only [o,mul_le_mul_of_nonneg_left d z.le]

end Robust

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Robust

variable {X k j i r s a h l J n m : ℕ} {T P Q U : Finset ℕ} {H : Masks}
variable {E : Edges} {e g : Edge} {f w v : Pattern} {p t c z b d C B κ δ η : ℝ}

def NearBound (X k : ℕ) (D B : ℝ) := ∀ E : Edges, Separate (primes X) E →
    ∀ w : Pattern, signedOn (range k) w → (∀ e ∈ E, loss k w e ≤ D) → (E.card:ℝ) ≤ B

theorem NearBound.mono {D D' : ℝ} (u : NearBound X k D B)
    (p : D' ≤ D) (q : B ≤ C) : NearBound X k D' C :=
  fun E f w s b => (u E f w s fun e h => (b e h).trans p).trans q

theorem rate_plan (P : Plan δ κ) (e : Density δ) (ch : c < log (P.q*exp P.α)) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, Eligible κ X k →
      NearBound X k (η*scale X) (Gaussian.constant*X / exp (c*L X/F X)) := by
  obtain ⟨β,hβ,vβ⟩ := exists_between P.slack
  obtain ⟨t,p,u,w⟩ := spare hβ
  obtain ⟨y,y',s⟩ := allowance P u
  have r := order_top P.a P.many P.level
  refine ⟨y,y',?_⟩
  filter_upwards [good_logs,P.columns,P.enough e,P.within,order_bounds P.a P.many P.level,
    r.eventually (factorial_bound vβ),r.eventually (eventually_gt_atTop 0),
    P.volume ch,s] with X h cols enough within spanBounds fac ro vol d
  intro k hk E f v j a
  have z := grid_detector h.1 P.many enough within (cols k hk) ro spanBounds.1 fac P.ratio
    (Nat.le_ceil _) p u.le w f j (fun g i => (add_le_add_left (a g i) _).trans d)
  have x : 0 < (X:ℝ) := by exact_mod_cast (by linarith only [h.1] : 0 < X)
  rw [le_div_iff₀ (exp_pos _)]
  apply le_of_mul_le_mul_right _ x
  calc
    _ = (E.card:ℝ) * (X * exp (c*L X/F X)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left vol (Nat.cast_nonneg _)
    _ ≤ Gaussian.constant * (X:ℝ)^2 := z
    _ = _ := by ring

theorem rate (p : 0 < κ) (h : c < gainRate κ) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, Eligible κ X k →
      NearBound X k (η*scale X) (Gaussian.constant*X / exp (c*L X/F X)) := by
  obtain ⟨_,u,v,w⟩ := choose_density (below_rate p h) (exp_pos _)
  obtain ⟨P,j⟩ := plan_rate u w
  exact rate_plan P (prime_lower v) j

end Robust

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Robust

variable {X k j i r s a h l J n m : ℕ} {T P Q U : Finset ℕ} {H : Masks}
variable {E : Edges} {e g : Edge} {f w v : Pattern} {p t c z b d C B κ δ η : ℝ}

theorem discard (P : Finset ℕ) (F : Edge → Prop) :
    ∃ Q ⊆ P, (∀ e ∈ links Q, ¬ F e) ∧ ∃ E : Edges, Separate P E ∧
      (∀ e ∈ E, F e) ∧ P.card = Q.card + 2*E.card := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases h : ∀ e ∈ links P, ¬ F e
    · refine ⟨P,Subset.rfl,h,∅,?_,by simp,by simp⟩
      constructor <;> simp
    push Not at h
    obtain ⟨⟨a,b⟩,m,t⟩ := h
    obtain ⟨ha,hb,d⟩ := mem_links.mp m
    have s : ({a,b} : Finset ℕ) ⊆ P := insert_subset ha (singleton_subset_iff.mpr hb)
    obtain ⟨Q,y,u,E,f,v,w⟩ := ih _ (sdiff_ssubset s (by simp))
    have ne : (a,b) ∉ E := fun i => (mem_sdiff.mp (f.left _ i)).2 (by simp)
    have x := card_sdiff_add_card_eq_card s
    rw [w,card_pair d] at x
    refine ⟨Q,y.trans sdiff_subset,u,insert (a,b) E,f.insert_edge ha hb d,?_,?_⟩
    · intro e i
      rcases mem_insert.mp i with rfl|j
      · exact t
      exact v e j
    rw [card_insert_of_notMem ne]
    omega

def Far (Q : Finset ℕ) (k : ℕ) (d : ℝ) :=
  ∀ e ∈ links Q, d < loss k (fun _ => 1) e

theorem NearBound.peel (b : NearBound X k d B) :
    ∃ Q ⊆ primes X, Far Q k d ∧ ((primes X \ Q).card:ℝ) ≤ 2*B := by
  obtain ⟨Q,s,u,E,f,h,n⟩ := discard (primes X) (fun e => loss k (fun _ => 1) e ≤ d)
  have y := b E f _ (by intro _ _;norm_num) h
  refine ⟨Q,s,fun _ i => lt_of_not_ge (u _ i),?_⟩
  rw [card_sdiff_of_subset s,n,Nat.add_sub_cancel_left,Nat.cast_mul,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left y (by norm_num)

theorem loss_swap (k : ℕ) (w : Pattern) (e : Edge) : loss k w e.swap = loss k w e := by
  unfold loss debt
  exact sum_congr rfl fun i _ => by
    simp only [directed,channel,signsOf,corr,Prod.fst_swap,Prod.snd_swap]
    ring

theorem loss_triangle (b : signedOn (range k) w) (x y z : ℕ) :
    loss k (fun _ => 1) (y,z) ≤ loss k w (x,y) + loss k w (x,z) := by
  unfold loss debt
  rw [← sum_add_distrib]
  refine sum_le_sum fun i m => ?_
  let r := primeCol i
  have t (p : ℕ) : columns r p ^ 2 = 1 := by unfold columns;split <;> norm_num
  have a (p : ℕ) : 0 ≤ 1-directed w (x,p) i := by
    have h := directed_ok b (x,p) i m
    nlinarith only [h,sq_nonneg (1-directed w (x,p) i)]
  have h : directed w (x,y) i * directed w (x,z) i = directed (fun _ => 1) (y,z) i := by
    change w i*(columns r x*columns r y)*(w i*(columns r x*columns r z)) =
      1*(columns r y*columns r z)
    rw [show w i*(columns r x*columns r y)*(w i*(columns r x*columns r z)) =
      (w i)^2*(columns r x)^2*(columns r y*columns r z) by ring,b i m,t,one_mul]
  linarith only [h,mul_nonneg (a y) (a z)]

theorem Far.unique {x y z : ℕ} (v : Far Q k d) (s : signedOn (range k) w)
    (m : y ∈ Q) (n : z ∈ Q) (p : loss k w (x,y) ≤ d/2) (q : loss k w (x,z) ≤ d/2) :
    y = z := by
  by_contra h
  have z' := v (y,z) (mem_links.mpr ⟨m,n,h⟩)
  linarith only [z',p,q,loss_triangle s x y z]

end Robust

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Robust

variable {X k j i r s a h l J n m : ℕ} {T P Q U : Finset ℕ} {H : Masks}
variable {E : Edges} {e g : Edge} {f w v : Pattern} {p t c z b d C B κ δ η : ℝ}

def ball (Q : Finset ℕ) (k : ℕ) (w : Pattern) (d : ℝ) :=
  (links Q).filter fun e => loss k w e ≤ d

theorem ball_swap (i : e ∈ ball Q k w d) : e.swap ∈ ball Q k w d := by
  obtain ⟨y,u⟩ := mem_filter.mp i
  obtain ⟨a,b,c⟩ := mem_links.mp y
  exact mem_filter.mpr ⟨mem_links.mpr ⟨b,a,c.symm⟩,(loss_swap k w e).le.trans u⟩

theorem Far.ordered (v : Far Q k d) (b : signedOn (range k) w)
    (p : E ⊆ ball Q k w (d/2)) (h : ∀ e ∈ E, e.1 < e.2) :
    Separate Q E := by
  have l (e : Edge) (i : e ∈ E) := (mem_links.mp (mem_filter.mp (p i)).1).1
  have r (e : Edge) (i : e ∈ E) := (mem_links.mp (mem_filter.mp (p i)).1).2.1
  have t (e : Edge) (i : e ∈ E) := (mem_filter.mp (p i)).2
  have a (e : Edge) (i : e ∈ E) := (mem_filter.mp (ball_swap (p i))).2
  refine ⟨l,r,?_,?_,?_⟩
  · intro e i g j y
    dsimp only at y
    have u : loss k w (g.1,e.2) ≤ d/2 := by rw [← y];exact t e i
    exact Prod.ext y (v.unique b (r e i) (r g j) u (t g j))
  · intro e i g j y
    dsimp only at y
    have u : loss k w (g.2,e.1) ≤ d/2 := by rw [← y];exact a e i
    exact Prod.ext (v.unique b (l e i) (l g j) u (a g j)) y
  intro e i g j y
  have u : loss k w (g.2,e.2) ≤ d/2 := by rw [← y];exact t e i
  have z := v.unique b (r e i) (l g j) u (a g j)
  have t' := h e i
  have s := h g j
  omega

theorem NearBound.arcs (b : NearBound X k d B) (z : 0 ≤ d)
    (v : Far Q k d) (u : Q ⊆ primes X) (a : signedOn (range k) w) :
    ((ball Q k w (d/2)).card:ℝ) ≤ 2*B := by
  let H := ball Q k w (d/2)
  let E := H.filter fun e => e.1 < e.2
  have q : E ⊆ H := filter_subset _ _
  have e := v.ordered a q (fun _ i => (mem_filter.mp i).2)
  have c := b E (e.mono u Subset.rfl) w a
    (fun _ i => (mem_filter.mp (q i)).2.trans (half_le_self z))
  have i : H ⊆ E ∪ E.image Prod.swap := by
    intro g m
    have n := (mem_links.mp (mem_filter.mp m).1).2.2
    rcases lt_or_gt_of_ne n with l|l
    · exact mem_union_left _ (mem_filter.mpr ⟨m,l⟩)
    exact mem_union_right _ (mem_image.mpr ⟨g.swap,mem_filter.mpr ⟨ball_swap m,l⟩,rfl⟩)
  have h : H.card ≤ E.card + E.card :=
    (card_le_card i).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  change (H.card:ℝ) ≤ _
  exact (Nat.cast_le.mpr h).trans (by rw [Nat.cast_add];linarith only [c])

end Robust

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Robust

variable {X k j i r s a h l J n m : ℕ} {T P Q U : Finset ℕ} {H : Masks}
variable {E : Edges} {e g : Edge} {f w v : Pattern} {p t c z b d C B κ δ η : ℝ}

variable {A R S : Finset ℕ} {g₁ g₂ : Table}

def residual (k : ℕ) (g₁ g₂ : Table) (R S : Finset ℕ) :=
  (∑ U ∈ (range k).powerset, ((reading g₁ R U:ℝ) - reading g₂ S U)^2)/(2:ℝ)^k

theorem residual_eq (k : ℕ) (g₁ g₂ : Table) (R S : Finset ℕ) :
    residual k g₁ g₂ R S = ∑ v : Word k,
      ((freq (row g₁ k) R v:ℝ) - freq (row g₂ k) S v)^2 := by
  let H := (range k).powerset
  let r := fun U => reading g₁ R U - reading g₂ S U
  let b := fun v => (freq (row g₁ k) R v:ℤ) - freq (row g₂ k) S v
  have h : ∑ U ∈ H, r U^2 = (2:ℤ)^k * ∑ v, b v ^ 2 := by
    have e (U : Finset ℕ) (i : U ∈ H) :
        r U^2 = ∑ v, b v*(r U * walsh (extend v) U) := by
      rw [sq,show r U * r U = r U*(reading g₁ R U-reading g₂ S U) from rfl,
        reading_by_row g₁ R i,reading_by_row g₂ S i,← sum_sub_distrib,mul_sum]
      refine sum_congr rfl fun v _ => ?_
      unfold b
      ring
    rw [sum_congr rfl e,sum_comm,mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [← mul_sum]
    simp only [r,sub_mul,sum_sub_distrib,H,walsh_inverse,b]
    ring
  rw [residual,div_eq_iff (by positivity),mul_comm]
  have y := congrArg (fun z : ℤ => (z:ℝ)) h
  simpa only [H,r,b,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_sub,Int.cast_natCast,
    Int.cast_ofNat] using y

theorem surplus (u v w : ℕ) (m : u ≤ v) :
    (u:ℝ) ≤ ↑(min u w) + ((v:ℝ)-w)^2 := by
  rcases le_total u w with a|a
  · rw [min_eq_left a]
    exact le_add_of_nonneg_right (sq_nonneg _)
  rw [min_eq_right a]
  rcases a.eq_or_lt with rfl|t
  · exact le_add_of_nonneg_right (sq_nonneg _)
  have y : (w:ℝ)+1 ≤ u := by exact_mod_cast t
  have z : (u:ℝ) ≤ v := Nat.cast_le.mpr m
  nlinarith only [y,z]

theorem cross_match {V : Type} [DecidableEq V] {g r : ℕ → V} {A B : Finset ℕ}
    (eq : ∀ v, freq g A v = freq r B v) :
    ∃ f : ℕ → ℕ, Set.InjOn f A ∧ ∀ a ∈ A, f a ∈ B ∧ g a = r (f a) := by
  let e (v : V) : ↥(A.filter fun a => g a = v) ≃ ↥(B.filter fun b => r b = v) :=
    equivOfCardEq (eq v)
  let f (a : ℕ) := if ha : a ∈ A then
    (e (g a) ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩).val else 0
  have hf (a : ℕ) (ha : a ∈ A) (v : V) (hv : g a = v) :
      f a = (e v ⟨a,mem_filter.mpr ⟨ha,hv⟩⟩).val := by
    subst v
    exact dite_eq_left ha
  have mem (a : ℕ) (ha : a ∈ A) : f a ∈ B ∧ g a = r (f a) := by
    have t := mem_filter.mp (e (g a) ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩).property
    rw [hf a ha _ rfl]
    exact ⟨t.1,t.2.symm⟩
  refine ⟨f,?_,mem⟩
  intro a ha b hb h
  have u := (mem b hb).2.trans ((congrArg r h.symm).trans (mem a ha).2.symm)
  rw [hf a ha _ rfl, hf b hb _ u] at h
  exact congrArg Subtype.val ((e (g a)).injective (Subtype.ext h))

theorem residual_match (k : ℕ) (g₁ g₂ : Table) (R S : Finset ℕ) :
    ∃ A ⊆ R \ S, ((R \ S).card:ℝ) ≤ A.card + residual k g₁ g₂ R S ∧
      ∃ f : ℕ → ℕ, Set.InjOn f A ∧ ∀ x ∈ A, f x ∈ S ∧ row g₁ k x = row g₂ k (f x) := by
  let h := row g₁ k
  let b := row g₂ k
  let c := fun v => min (freq h (R \ S) v) (freq b S v)
  obtain ⟨U,u,p⟩ := select_freq h (R \ S) c fun _ => min_le_left _ _
  obtain ⟨V,v,q⟩ := select_freq b S c fun _ => min_le_right _ _
  obtain ⟨f,i,t⟩ := cross_match (fun w => (p w).trans (q w).symm)
  refine ⟨U,u,?_,f,i,fun x m => ⟨v (t x m).1,(t x m).2⟩⟩
  rw [residual_eq,← sum_freq h (R \ S),← sum_freq h U,Nat.cast_sum,Nat.cast_sum,← sum_add_distrib]
  refine sum_le_sum fun w _ => ?_
  rw [p w]
  exact surplus _ _ _ (freq_mono h sdiff_subset w)

end Robust

end
end GoldbachResearchTail.PF06.Balance
