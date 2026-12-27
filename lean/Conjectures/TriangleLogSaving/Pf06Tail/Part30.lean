import Conjectures.TriangleLogSaving.Pf06Tail.Part29
import Conjectures.TriangleLogSaving.Pf06Tail.Part26
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.CharP.Two
import Conjectures.TriangleLogSaving.Pf06Tail.Part02

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Decision

variable {X k d s i j n l r M J N : ℕ} {P Q T U V A S : Finset ℕ}
variable {H D : Masks} {B C K Z R L₀ a b c t x y γ α β : ℝ} {w : ℕ → ℝ}
variable {f g h u v : Coeff}

open Signal

def edge (X J i : ℕ) := max X (min (2*X) ((i+1)*(2*length X J)-1))

theorem edge_cut (X J i : ℕ) : edge X J i ∈ cuts X := by
  rw [cuts,mem_Icc,edge];omega

theorem edge_correct {x : ℕ} (p : x ∈ primes X) (b : x ∈ piece X J i) :
    x ≤ edge X J i ∧ ∀ s < i, ¬ x ≤ edge X J s := by
  rw [piece_ico,mem_Ico] at b
  have u := mem_Ioc.mp (mem_filter.mp p).1
  unfold edge
  refine ⟨by omega,?_⟩
  intro s t
  have := Nat.mul_le_mul_right (2*length X J) (show s+1 ≤ i from t)
  omega

def clean (P : Finset ℕ) (E : ℕ → Finset ℕ) (J : ℕ) := P \ (range J).biUnion E

theorem clean_size {E : ℕ → Finset ℕ} (h : ∀ i, (E i).card ≤ N) :
    P.card ≤ (clean P E J).card + J*N := by
  let D := (range J).biUnion E
  have b : D.card ≤ J*N := by
    apply card_biUnion_le.trans
    simpa using (sum_le_sum fun i (_ : i ∈ range J) => h i)
  have t : P ⊆ clean P E J ∪ D := by
    intro x m
    by_cases a : x ∈ D
    · exact mem_union_right _ a
    exact mem_union_left _ (mem_sdiff.mpr ⟨m,a⟩)
  exact (card_le_card t).trans ((card_union_le _ _).trans (Nat.add_le_add_left b _))

def Recognize (X J : ℕ) (S P : Finset ℕ) (B : ℝ) :=
  ∃ F : ℕ → Coeff, (∀ i ∈ range J, Budget S (F i) B) ∧
    (∀ i, UnitRange (F i)) ∧ (∀ x, ∑ i ∈ range J, F i x ≤ 1) ∧
    ∀ i ∈ range J, ∀ x ∈ P ∩ piece X J i, 1/2 ≤ F i (point S x)

theorem recognize (u : P ⊆ primes X) (m : (J:ℝ)*(63/64)^j ≤ 1/2)
    (h : ∀ z ∈ cuts X, ∃ E : Finset ℕ, E.card ≤ N ∧ ∃ g, Budget S g B ∧
      Separates S (lo (P \ E) z) (hi (P \ E) z) j g) :
    ∃ Q ⊆ P, P.card ≤ Q.card + J*N ∧ Recognize X J S Q ((1+B)^J) := by
  choose E v F b a using fun i => h (edge X J i) (edge_cut X J i)
  have y := fun i => (a i).1
  refine ⟨clean P E J,sdiff_subset,clean_size v,first F,fun _ d => first_budget b (mem_range.mp d),
    first_unit y,first_sum y J,?_⟩
  intro i d x c
  obtain ⟨o,l⟩ := mem_inter.mp c
  obtain ⟨p,t⟩ := mem_sdiff.mp o
  have q (s : ℕ) (r : s < J) : x ∈ P \ E s :=
    mem_sdiff.mpr ⟨p,fun z => t (mem_biUnion.mpr ⟨s,mem_range.mpr r,z⟩)⟩
  obtain ⟨e,k⟩ := edge_correct (u p) l
  exact first_high y (mem_range.mp d) (by positivity) m
    ((a i).2.1 x (mem_filter.mpr ⟨q i (mem_range.mp d),e⟩))
    (fun s r => (a s).2.2 x (mem_filter.mpr ⟨q s (r.trans (mem_range.mp d)),k s r⟩))

end Decision

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Decision

variable {X k d s i j n l r M J N : ℕ} {P Q T U V A S : Finset ℕ}
variable {H D : Masks} {B C K Z R L₀ a b c t x y γ α β : ℝ} {w : ℕ → ℝ}
variable {f g h u v : Coeff}

open Signal

theorem recognize_count (v : Free.Screen X k (2/3) γ C w) (s : S ⊆ testPrimes k 8)
    (o : P ⊆ primes X) (g : Recognize X J S P B) (j : 0 < J) (l : (J:ℝ) ≤ L X)
    (p : 0 < a) (e : a ≤ 1) (d : 5*tiny γ X ≤ a^2) (r : 0 < t) (u : 4*a*B ≤ t) :
    t * (P.card/2 : ℝ) ≤ massFactor C * (size X / (J:ℝ)) * (1+J*t^2) := by
  let Z := massFactor C * (size X / (J:ℝ))
  have z : 0 < Z := by
    have h := v.pos
    have m := v.size_pos
    unfold Z massFactor
    positivity
  obtain ⟨F,b,y,q,h⟩ := g
  have c (i : ℕ) (m : i ∈ range J) :
      t * ((P ∩ piece X J i).card / 2 : ℝ) ≤ Z*(average S (F i)+t^2) := by
    have w' := v.bound j l i
    rw [piece_ico] at w'
    have i' : P ∩ piece X J i ⊆ Ico (i*(2*length X J)) (min ((i+1)*(2*length X J)) (2*X)) :=
      by rw [← piece_ico];exact inter_subset_right
    refine le_trans ?_ (prime_transfer v.data s (zero_lt_one.trans_le v.first) (min_le_right _ _)
      z w' p e d r (b i m) u (y i) (inter_subset_left.trans o) i')
    apply mul_le_mul_of_nonneg_left _ r.le
    have a' := sum_le_sum (h i m)
    rw [sum_const,nsmul_eq_mul] at a'
    linarith only [a']
  have a' := sum_le_sum c
  rw [← mul_sum,← sum_div,← mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at a'
  exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (piece_mass (inside v.start o) j)
    (by norm_num : (0:ℝ) ≤ 2)) r.le).trans
    (a'.trans (mul_le_mul_of_nonneg_left (add_le_add_left (average_sum q) _) z.le))

theorem recognize_few (v : Free.Screen X k (2/3) γ C w) (s : S ⊆ testPrimes k 8)
    (o : P ⊆ primes X) (g : Recognize X (M^2) S P B)
    (h : 32*massFactor C < M) (l : ((M^2:ℕ):ℝ) ≤ L X)
    (p : 0 < a) (e : a ≤ 1) (d : 5*tiny γ X ≤ a^2) (u : 4*a*B ≤ 1/M) :
    8*P.card < size X := by
  have m : 0 < (M:ℝ) := by
    unfold massFactor at h
    linarith only [h,v.pos]
  have f := recognize_count v s o g (pow_pos (Nat.cast_pos.mp m) 2) l p e d
    (show 0 < (1:ℝ)/M by positivity) u
  rw [Nat.cast_pow,show 1+(M:ℝ)^2*(1/M)^2=2 by field_simp;ring] at f
  field_simp at f
  have y := mul_lt_mul_of_pos_right h (show 0 < (size X:ℝ) from Nat.cast_pos.mpr v.size_pos)
  apply Nat.cast_lt (α:=ℝ) |>.mp
  push_cast
  apply lt_of_mul_lt_mul_left _ m.le
  linarith only [f,y]

end Decision

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Decision

variable {X k d s i j n l r M J N : ℕ} {P Q T U V A S : Finset ℕ}
variable {H D : Masks} {B C K Z R L₀ a b c t x y γ α β : ℝ} {w : ℕ → ℝ}
variable {f g h u v : Coeff}

open Signal

def Allows (S P : Finset ℕ) (z N i : ℕ) (W : ℝ) :=
  ∀ E : Finset ℕ, E.card ≤ N → ∀ D : Masks, D ⊆ S.powerset → (D.card:ℝ) ≤ W →
    ∀ f, Budget S f 1 → Pair S (lo (P \ E) z) (hi (P \ E) z) D f i

theorem fail (S P : Finset ℕ) {z : ℕ} (j : ℕ) (h : ¬ Allows S P z N i B) :
    ∃ E : Finset ℕ, E.card ≤ N ∧ ∃ g, Budget S g (exp B*cost i j) ∧
      Separates S (lo (P \ E) z) (hi (P \ E) z) j g := by
  unfold Allows at h
  push Not at h
  obtain ⟨E,l,D,b,d,f,p,r⟩ := h
  obtain ⟨g,e,t⟩ := partition p b i j r
  have w : (2:ℝ)^D.card ≤ exp B := by
    calc
      _ ≤ (exp 1)^D.card := pow_le_pow_left₀ (by norm_num)
        (by linarith only [add_one_le_exp 1]) _
      _ ≤ _ := by rw [← exp_nat_mul,mul_one];exact exp_le_exp.mpr d
  exact ⟨E,l,g,e.mono (mul_le_mul_of_nonneg_right w (zero_le_one.trans (cost_one i j))),t⟩

theorem exists_cut (v : Free.Screen X k (2/3) γ C w) (s : S ⊆ testPrimes k 8)
    (o : P ⊆ primes X) (y : size X ≤ 4*P.card) (n : 8*M^2*N ≤ size X)
    (h : 32*massFactor C < M) (l : ((M^2:ℕ):ℝ) ≤ L X)
    (p : 0 < a) (e : a ≤ 1) (d : 5*tiny γ X ≤ a^2)
    (q : ((M^2:ℕ):ℝ)*(63/64)^j ≤ 1/2)
    (u : 4*a*(1+exp B*cost i j)^(M^2) ≤ 1/M) :
    ∃ z ∈ cuts X, Allows S P z N i B := by
  by_contra! b
  obtain ⟨Q,r,t,g⟩ := recognize o q (fun z j' => fail S P j (b z j'))
  have f := recognize_few v s (r.trans o) g h l p e d u
  rw [mul_assoc 8] at n
  omega

end Decision

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Decision

variable {X k d s i j n l r M J N : ℕ} {P Q T U V A S : Finset ℕ}
variable {H D : Masks} {B C K Z R L₀ a b c t x y γ α β : ℝ} {w : ℕ → ℝ}
variable {f g h u v : Coeff}

def fee (M j : ℕ) : ℝ := 4*M+((M^2:ℕ):ℝ)*(2+64*4^j)

theorem tiny_room (p : 32 ≤ saving γ X) :
    5*tiny γ X ≤ exp (-(saving γ X)/16)^2 := by
  have q : 5 ≤ exp (saving γ X/8) := by linarith only [p,add_one_le_exp (saving γ X/8)]
  unfold tiny
  apply (mul_le_mul_of_nonneg_right q (exp_pos _).le).trans
  rw [← exp_add,sq,← exp_add]
  apply le_of_eq
  congr 1
  ring

theorem room (m : 0 < M) (p : 1 ≤ a) (d : (2:ℝ)^i ≤ 2*a) (q : 16*fee M j*a ≤ b) :
    4*exp (-b/16)*(1+exp a*cost i j)^(M^2) ≤ 1/M := by
  have u : (1:ℝ) ≤ exp a*cost i j :=
    one_le_mul_of_one_le_of_one_le (one_le_exp_iff.mpr (by linarith only [p])) (cost_one i j)
  have v : 1+exp a*cost i j ≤ exp ((2+64*4^j)*a) := by
    apply le_trans (b:=exp 1*(exp a*cost i j))
    · linarith only [u,mul_le_mul_of_nonneg_right (add_one_le_exp 1)
        (zero_le_one.trans u)]
    rw [cost,← exp_add,← exp_add,exp_le_exp]
    linarith only [p,mul_le_mul_of_nonneg_left d (show 0 ≤ (4:ℝ)^j by positivity)]
  rw [le_div_iff₀ (by positivity)]
  have z : 4*(M:ℝ) ≤ exp (4*M*a) := by
    linarith only [add_one_le_exp (4*M*a),
      mul_le_mul_of_nonneg_left p (Nat.cast_nonneg (α:=ℝ) M)]
  rw [show 4*exp (-b/16)*(1+exp a*cost i j)^(M^2)*M =
      4*M*exp (-b/16)*(1+exp a*cost i j)^(M^2) by ring]
  apply (mul_le_mul (mul_le_mul_of_nonneg_right z (exp_pos _).le)
    (pow_le_pow_left₀ (by linarith only [u]) v (M^2))
    (pow_nonneg (by linarith only [u]) _) (by positivity)).trans
  rw [← exp_nat_mul,← exp_add,← exp_add,exp_le_one_iff]
  unfold fee at q
  linarith only [q]

theorem precision (M : ℕ) (m : 0 < M) :
    ∃ j : ℕ, ((M^2:ℕ):ℝ)*(63/64)^j ≤ 1/2 := by
  obtain ⟨j,h⟩ := exists_pow_lt_of_lt_one
    (show 0 < (1/2:ℝ)/((M^2:ℕ):ℝ) by positivity) (show (63/64:ℝ) < 1 by norm_num)
  exact ⟨j,by rw [mul_comm];exact ((lt_div_iff₀ (by positivity)).mp h).le⟩

end Decision

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Decision

variable {X k d s i j n l r M J N : ℕ} {P Q T U V A S : Finset ℕ}
variable {H D : Masks} {B C K Z R L₀ a b c t x y γ α β : ℝ} {w : ℕ → ℝ}
variable {f g h u v : Coeff}

theorem ready (p : 0 < α) (h : α < 1/3) :
    ∃ K : ℕ, 0 < K ∧ ∀ᶠ X : ℕ in atTop,
    ∃ P ⊆ primes X, Signal.FixedPhase P ∧ ∃ z ∈ cuts X, ∃ i : ℕ,
      saving α X ≤ (2:ℝ)^i ∧ (2:ℝ)^i ≤ 2*saving α X ∧
      Allows (testPrimes (cols X 2) 8) P z (size X/K) i (saving α X) := by
  obtain ⟨β,b,c⟩ := exists_between h
  obtain ⟨C,u,v⟩ := Free.sieve (α:=2/3) (by norm_num) (p.trans b)
    (by linarith only [c])
  obtain ⟨M,q⟩ := exists_nat_gt (32*Signal.massFactor C)
  have m : 0 < M := by
    apply Nat.cast_pos (α:=ℝ) |>.mp
    unfold Signal.massFactor at q
    linarith only [u,q]
  obtain ⟨j,e⟩ := precision M m
  refine ⟨8*M^2,by positivity,?_⟩
  filter_upwards [v,L_top.eventually (eventually_ge_atTop ((M^2:ℕ):ℝ)),
    (saving_large p).eventually (eventually_ge_atTop 1),
    (saving_large (p.trans b)).eventually (eventually_ge_atTop 32),
    saving_scale (C:=16*fee M j) b] with X s l r t d
  obtain ⟨P,o,y,f⟩ := Signal.fix_phase X
  obtain ⟨w,k⟩ := s
  obtain ⟨i,i',a⟩ := exists_nat_pow_near r (show (1:ℝ) < 2 by norm_num)
  have z : (2:ℝ)^(i+1) ≤ 2*saving α X := by rw [pow_succ'];gcongr
  have m' : size X ≤ 4*P.card := by exact_mod_cast y
  obtain ⟨z',cut,g⟩ := exists_cut k (Subset.refl _) o m' (Nat.mul_div_le _ _) q l
    (exp_pos _) (exp_le_one_iff.mpr (by linarith only [t])) (tiny_room t) e (room m r z d)
  exact ⟨P,o,f,z',cut,i+1,a.le,z,g⟩

end Decision

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Decision

variable {X k d s i j n l r M J N : ℕ} {P Q T U V A S : Finset ℕ}
variable {H D : Masks} {B C K Z R L₀ a b c t x y γ α β : ℝ} {w : ℕ → ℝ}
variable {f g h u v : Coeff}

def bitScore (g : Coeff) (k x : ℕ) :=
  ∑ U ∈ (range k).powerset, g U * (walsh (primeTable x) U:ℝ)

def Available (X k z N : ℕ) (R : ℝ) :=
  ∀ E : Finset ℕ, E.card ≤ N → ∀ D : Masks, D ⊆ (range k).powerset → (D.card:ℝ) ≤ R →
  ∀ g : Coeff, ∀ B : ℝ, 0 < B → (∑ U ∈ (range k).powerset, |g U|) ≤ B →
    ∃ x ∈ lo (primes X) z, ∃ y ∈ hi (primes X) z, x ∉ E ∧ y ∉ E ∧ SameTests D x y ∧
      bitScore g k x - bitScore g k y ≤ B/R

theorem score_lift (h : 2 ≤ X) (ok : Valid X k)
    (s : P ⊆ primes X) (p : Signal.FixedPhase P) (g : Coeff) (a : 0 < B)
    (b : (∑ U ∈ (range k).powerset, |g U|) ≤ B) :
    ∃ f, Budget (testPrimes k 8) f 1 ∧
      ∀ x ∈ P, f (point (testPrimes k 8) x) = B⁻¹ * bitScore g k x := by
  rcases P.eq_empty_or_nonempty with u|⟨y,i⟩
  · exact ⟨_,(Budget.const _ 0).mono (by norm_num),by simp [u]⟩
  let c := fun U => g U * (orientation (oddPart U) * twist (key U) y)
  let F := fun U x => c U * ch (oddPart U) x
  have t : Budget (testPrimes k 8) (fun x => ∑ U ∈ (range k).powerset, F U x) B := by
    refine (Budget.sum (b:=fun U => |g U|) ?_).mono b
    intro U j
    have z := Budget.term (odd_sub (mem_powerset.mp j)) (c U)
    simpa only [F,c,abs_mul,orient_abs,twist_abs h (s i),mul_one] using z
  refine ⟨_,(t.scale B⁻¹).mono (by rw [abs_of_pos (by positivity),inv_mul_cancel₀ a.ne']),?_⟩
  intro x m
  rw [bitScore]
  congr 1
  refine sum_congr rfl fun U j => ?_
  have o := mem_powerset.mp j
  unfold F c
  rw [ch_eval (odd_sub o),real_identity h ok (s m) o,
    tag_twist (H:=∅) h (s m) (s i) (common_tag (p x m y i) (by simp)) (key U)]
  ring

theorem available {z : ℕ} (h : 2 ≤ X) (ok : Valid X k) (s : P ⊆ primes X)
    (p : Signal.FixedPhase P) (r : 0 < R) (t : R ≤ 2^i)
    (o : Allows (testPrimes k 8) P z N i R) : Available X k z N R := by
  intro E e D d c g B a b
  obtain ⟨f,u,j⟩ := score_lift h ok s p g a b
  have v : D.image oddPart ⊆ (testPrimes k 8).powerset := by
    intro U m
    obtain ⟨V,n,rfl⟩ := mem_image.mp m
    exact mem_powerset.mpr (odd_sub (mem_powerset.mp (d n)))
  obtain ⟨x,x',y,y',w,l⟩ := o E e _ v ((Nat.cast_le.mpr card_image_le).trans c) f u
  obtain ⟨x₀,x₁⟩ := mem_filter.mp x'
  obtain ⟨y₀,y₁⟩ := mem_filter.mp y'
  obtain ⟨m,n⟩ := mem_sdiff.mp x₀
  obtain ⟨m',n'⟩ := mem_sdiff.mp y₀
  refine ⟨x,mem_filter.mpr ⟨s m,x₁⟩,y,mem_filter.mpr ⟨s m',y₁⟩,n,n',?_,?_⟩
  · have z' := common_tag (H:=D.image oddPart) (p x m y m') (by
      intro U i'
      have t' := code_read i' w
      rwa [ch_eval (mem_powerset.mp (v i')),ch_eval (mem_powerset.mp (v i'))] at t')
    exact fun _ m'' => tag_read h ok (s m) (s m') z' (mem_powerset.mp (d m''))
      (mem_image_of_mem _ m'')
  rw [j x m,j y m',← mul_sub,← div_eq_inv_mul,← mul_div_assoc,div_le_iff₀ a,one_mul] at l
  rw [mul_comm] at l
  exact ((le_div_iff₀ (r.trans_le t)).mpr l).trans (div_le_div_of_nonneg_left a.le r t)

theorem many (p : 0 < α) (h : α < 1/3) :
    ∃ K : ℕ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∃ z ∈ cuts X,
      Available X (cols X 2) z (size X/K) (saving α X) := by
  obtain ⟨K,b,q⟩ := ready p h
  refine ⟨K,b,?_⟩
  filter_upwards [q,good_logs,eventually_valid] with X e x ok
  obtain ⟨P,s,f,z,a,i,r,_,o⟩ := e
  exact ⟨z,a,available x.1 (ok 2 le_rfl) s f (exp_pos _) r o⟩

end Decision

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Decision

variable {X k d s i j n l r M J N : ℕ} {P Q T U V A S : Finset ℕ}
variable {H D : Masks} {B C K Z R L₀ a b c t x y γ α β : ℝ} {w : ℕ → ℝ}
variable {f g h u v : Coeff}

def amp (x : ℝ) := exp x + exp (-x)
def slope (x : ℝ) := exp x - exp (-x)
def total (H : Masks) (f : Coeff) := ∑ U ∈ H, amp (f U)

theorem amp_pos (x : ℝ) : 0 < amp x := add_pos (exp_pos _) (exp_pos _)

theorem slope_bound (H : Masks) (f : Coeff) :
    ∑ U ∈ H, |slope (f U)| ≤ total H f := by
  refine sum_le_sum fun U _ => ?_
  apply (abs_sub _ _).trans
  rw [abs_of_pos (exp_pos _),abs_of_pos (exp_pos _)]
  exact le_rfl

theorem total_pos (p : H.Nonempty) (f : Coeff) : 0 < total H f :=
  sum_pos (fun _ _ => amp_pos _) p

theorem amp_lower (u : U ∈ H) (f : Coeff) : exp |f U| ≤ total H f := by
  have h := single_le_sum (s:=H) (f:=fun V => amp (f V)) (fun V _ => (amp_pos _).le) u
  refine le_trans ?_ h
  unfold amp
  rcases le_total 0 (f U) with a|a
  · rw [abs_of_nonneg a]
    exact le_add_of_nonneg_right (exp_pos _).le
  rw [abs_of_nonpos a]
  exact le_add_of_nonneg_left (exp_pos _).le

theorem amp_step (p : 0 < a) (q : 2*a ≤ 1) (h : |y| ≤ 2) (x : ℝ) :
    amp (x+a*y) ≤ (1+4*a^2)*amp x + a*(slope x*y) := by
  have t : |a*y| ≤ 2*a := by rw [abs_mul,abs_of_pos p,mul_comm];gcongr
  have i (z : ℝ) (b : |z| ≤ 2*a) : exp z ≤ 1+z+4*a^2 := by
    have e := (le_abs_self _).trans (abs_exp_sub_one_sub_id_le (b.trans q))
    have c := pow_le_pow_left₀ (abs_nonneg _) b 2
    rw [sq_abs] at c
    linarith only [e,c]
  have r := mul_le_mul_of_nonneg_left (i _ t) (exp_pos x).le
  have s := mul_le_mul_of_nonneg_left (i (-(a*y)) (by rwa [abs_neg])) (exp_pos (-x)).le
  unfold amp slope
  rw [neg_add,exp_add,exp_add]
  linarith only [r,s]

theorem total_step (p : 0 < a) (q : 2*a ≤ 1) (d : ∀ U ∈ H, |g U| ≤ 2)
    (e : ∀ U ∈ H, h U = f U + a*g U)
    (u : ∑ U ∈ H, slope (f U)*g U ≤ a*total H f) :
    total H h ≤ exp (5*a^2) * total H f := by
  have b (U : Finset ℕ) (j : U ∈ H) :
      amp (h U) ≤ (1+4*a^2)*amp (f U) + a*(slope (f U)*g U) :=
    (congrArg amp (e U j)).le.trans (amp_step p q (d U j) _)
  apply (sum_le_sum b).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have v := mul_le_mul_of_nonneg_right (add_one_le_exp (5*a^2))
    (show 0 ≤ total H f from sum_nonneg fun _ _ => (amp_pos _).le)
  unfold total at u v ⊢
  linarith only [v,mul_le_mul_of_nonneg_left u p.le]

end Decision

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Decision

variable {X k d s i j n l r M J N : ℕ} {P Q T U V A S : Finset ℕ}
variable {H D : Masks} {B C K Z R L₀ a b c t x y γ α β : ℝ} {w : ℕ → ℝ}
variable {f g h u v : Coeff}

variable {z : ℕ}

def scaled (R : ℝ) (P Q : Finset ℕ) (U : Finset ℕ) :=
  R⁻¹ * ((rawRead P U:ℝ)-rawRead Q U)

def Good (X k z n : ℕ) (D : Masks) (R : ℝ) (P Q : Finset ℕ) :=
  Choice X z n D P Q ∧
    total (range k).powerset (scaled R P Q) ≤ exp (5*n*(R⁻¹)^2+(k+1))

theorem begin_good (X k z : ℕ) (D : Masks) (R : ℝ) :
    Good X k z 0 D R ∅ ∅ := by
  refine ⟨Choice.empty _ _ _,?_⟩
  have q : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp 1]
  simp only [total,scaled,sub_self,mul_zero,amp,neg_zero,exp_zero,sum_const,nsmul_eq_mul,
    card_powerset,card_range,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_zero,zero_mul,zero_add]
  rw [exp_add,← mul_one (k:ℝ),exp_nat_mul]
  exact mul_le_mul (pow_le_pow_left₀ (by norm_num) q _) (by linarith only [q])
    (by norm_num) (by positivity)

theorem Good.more (b : Good X k z n D R P Q)
    (v : Available X k z N R) (r : 2 ≤ R) (s : 2*n ≤ N)
    (d : D ⊆ (range k).powerset) (u : (D.card:ℝ) ≤ R) :
    ∃ A T : Finset ℕ, Good X k z (n+1) D R A T ∧ P ⊆ A ∧ Q ⊆ T := by
  have t : 0 < R := by linarith only [r]
  have e : (P ∪ Q).card ≤ N := (card_union_le _ _).trans (by rw [b.1.ac,b.1.bc];omega)
  let f := scaled R P Q
  let H := (range k).powerset
  let g := fun U => slope (f U)
  obtain ⟨x,l,y,w,a,c,h,o⟩ := v (P ∪ Q) e D d u g _ (total_pos (powerset_nonempty _) f)
    (slope_bound H f)
  have i : x ∉ P := fun m => a (mem_union_left _ m)
  have j : y ∉ Q := fun m => c (mem_union_right _ m)
  refine ⟨_,_,⟨b.1.extend l w i j h,?_⟩,subset_insert _ _,subset_insert _ _⟩
  have q : 2*R⁻¹ ≤ 1 := by rw [← div_eq_mul_inv,div_le_iff₀ t,one_mul];exact r
  have p (U : Finset ℕ) (_ : U ∈ H) :
      scaled R (insert x P) (insert y Q) U = f U + R⁻¹ * responseDiff x y U := by
    simp only [f,scaled,raw_eq,reading,sum_insert i,sum_insert j,Int.cast_add,responseDiff]
    ring
  have m : ∑ U ∈ H, slope (f U)*responseDiff x y U ≤ R⁻¹*total H f := by
    rw [← div_eq_inv_mul]
    simp only [responseDiff,mul_sub,sum_sub_distrib]
    exact o
  refine (total_step (inv_pos.mpr t) q (fun U _ => response_bound x y U) p m).trans ?_
  apply (mul_le_mul_of_nonneg_left b.2 (exp_pos _).le).trans
  rw [← exp_add,Nat.cast_succ]
  exact le_of_eq (congrArg exp (by ring))

end Decision

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Decision

variable {X k d s i j n l r M J N : ℕ} {P Q T U V A S : Finset ℕ}
variable {H D : Masks} {B C K Z R L₀ a b c t x y γ α β : ℝ} {w : ℕ → ℝ}
variable {f g h u v : Coeff}

variable {z : ℕ}

theorem Good.precision (b : Good X k z n D R P Q) (r : 0 < R)
    (u : U ∈ (range k).powerset) :
    |(rawRead P U:ℝ)-rawRead Q U| ≤ 5*n/R+(k+1)*R := by
  have t := exp_le_exp.mp ((amp_lower u _).trans b.2)
  rw [scaled,abs_mul,abs_of_pos (inv_pos.mpr r),← div_eq_inv_mul,div_le_iff₀ r] at t
  apply t.trans
  exact le_of_eq (by field_simp)

def Chain (A T : ℕ → Finset ℕ) (n : ℕ) :=
  ∀ i < n, A i ⊆ A (i+1) ∧ T i ⊆ T (i+1)

theorem sequence (v : Available X k z N R) (r : 2 ≤ R) (s : 2*n ≤ N)
    (d : D ⊆ (range k).powerset) (u : (D.card:ℝ) ≤ R) :
    ∃ A T : ℕ → Finset ℕ, Chain A T n ∧ ∀ i ≤ n, Good X k z i D R (A i) (T i) := by
  induction n with
  | zero =>
    exact ⟨fun _ => ∅,fun _ => ∅,fun _ h => by omega,
      fun i h => by rw [show i = 0 by omega];exact begin_good _ _ _ _ _⟩
  | succ n ih =>
    obtain ⟨A,T,c,b⟩ := ih (by omega)
    obtain ⟨U,V,a,p,q⟩ := (b n le_rfl).more v r (by omega) d u
    refine ⟨fun i => if i ≤ n then A i else U,fun i => if i ≤ n then T i else V,?_,?_⟩
    · intro i h
      by_cases t : i < n
      · simpa only [ite_eq_left t.le,ite_eq_left (show i+1 ≤ n from t)] using c i t
      have w : i = n := by omega
      subst i
      simpa using And.intro p q
    intro i h
    by_cases t : i ≤ n
    · simpa only [ite_eq_left t] using b i t
    have w : i = n+1 := by omega
    subst i
    simpa using a

def Path (X k z n : ℕ) (D : Masks) (R : ℝ) :=
  ∃ A T : ℕ → Finset ℕ, Chain A T n ∧ ∀ i ≤ n,
    Choice X z i D (A i) (T i) ∧ ∀ U ∈ (range k).powerset,
      |(rawRead (A i) U:ℝ)-rawRead (T i) U| ≤ 5*i/R+(k+1)*R

theorem path (v : Available X k z N R) (r : 2 ≤ R) (s : 2*n ≤ N)
    (d : D ⊆ (range k).powerset) (u : (D.card:ℝ) ≤ R) : Path X k z n D R := by
  obtain ⟨A,T,c,h⟩ := sequence v r s d u
  exact ⟨A,T,c,fun i t =>
    ⟨(h i t).1,fun _ m => (h i t).precision (by linarith only [r]) m⟩⟩

end Decision

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Decision

variable {X k d s i j n l r M J N : ℕ} {P Q T U V A S : Finset ℕ}
variable {H D : Masks} {B C K Z R L₀ a b c t x y γ α β : ℝ} {w : ℕ → ℝ}
variable {f g h u v : Coeff}

theorem reserve (p : 0 < α) (h : α < 1/3) :
    ∃ K : ℕ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, quota X ≤ size X/K ∧ ∃ z ∈ cuts X,
      ∀ D ⊆ (range (cols X 2)).powerset, (D.card:ℝ) ≤ saving α X →
        Path X (cols X 2) z (size X/K) D (saving α X) := by
  obtain ⟨K,k,b⟩ := many p h
  have t : 0 < 2*K := by positivity
  refine ⟨2*K,t,?_⟩
  filter_upwards [b,(saving_large p).eventually (eventually_ge_atTop 2),
    Balance.quota_room (2*K)] with X s a q
  obtain ⟨z,e,u⟩ := s
  have c : 2*(size X/(2*K)) ≤ size X/K := by
    rw [Nat.le_div_iff_mul_le k,mul_right_comm]
    exact Nat.mul_div_le _ _
  refine ⟨(Nat.le_div_iff_mul_le t).mpr (by rwa [mul_comm]),z,e,?_⟩
  exact fun _ d r => path u a c d r

theorem initial (h : α < 1/2) : ∀ᶠ X : ℕ in atTop,
    ((cols X 2:ℝ)+1)*(saving α X)^2 ≤ 8*(L X)^2 := by
  filter_upwards [eventually_size,good_logs,critical_width] with X q g c
  have t : 2 ≤ L X := q.2.1
  have w : F X ≤ L X := (log_le_sub_one_of_pos g.2.1).trans (by linarith)
  have d : (cols X 2:ℝ)+1 ≤ 8*L X := by
    have u := mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) (cols X 2))
    linarith only [u,c 2 (by norm_num) le_rfl,w,t]
  have s : (saving α X)^2 ≤ L X := by
    rw [saving_sq,saving,← log_le_log_iff (exp_pos _) g.2.1,log_exp]
    exact mul_le_of_le_one_left g.2.2.le (by linarith only [h])
  exact (mul_le_mul d s (sq_nonneg _) (by linarith only [t])).trans_eq (by ring)

theorem shrink (p : 0 < R) (e : 0 < a) (d : 6*a ≤ R)
    (t : ((k:ℝ)+1)*R^2 ≤ n) :
    5*n/R+(k+1)*R ≤ n/a := by
  have l : 5*n/R+(k+1)*R ≤ 6*n/R := by
    field_simp
    linarith only [t]
  apply l.trans
  rw [div_le_div_iff₀ p e]
  linarith only [mul_le_mul_of_nonneg_left d (Nat.cast_nonneg (α:=ℝ) n)]

def UniformPath (X k z n : ℕ) (D : Masks) (α : ℝ) :=
  ∃ A T : ℕ → Finset ℕ, Chain A T n ∧ ∀ i ≤ n,
    Choice X z i D (A i) (T i) ∧ (8*(L X)^2 ≤ i → ∀ U ∈ (range k).powerset,
      |(rawRead (A i) U:ℝ)-rawRead (T i) U| ≤ i/(L X)^α)

theorem uniform (p : 0 < α) (h : α < 1/3) (b : β < 1/3) :
    ∃ K : ℕ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, quota X ≤ size X/K ∧ ∃ z ∈ cuts X,
      ∀ D ⊆ (range (cols X 2)).powerset, (D.card:ℝ) ≤ (L X)^β →
        UniformPath X (cols X 2) z (size X/K) D α := by
  obtain ⟨γ,h',l⟩ := exists_between (max_lt h b)
  obtain ⟨a,y⟩ := max_lt_iff.mp h'
  obtain ⟨K,k,r⟩ := reserve (p.trans a) l
  refine ⟨K,k,?_⟩
  filter_upwards [r,initial (by linarith : γ < 1/2),saving_scale (C:=6) a,
    saving_scale (C:=1) y,good_logs] with X v u c e g
  obtain ⟨t,z,j,d⟩ := v
  rw [one_mul,saving_log g.2.1 β] at e
  refine ⟨t,z,j,?_⟩
  intro D m i
  obtain ⟨A,T,w,q⟩ := d D m (i.trans e)
  refine ⟨A,T,w,fun i f => ⟨(q i f).1,?_⟩⟩
  intro n U r'
  rw [← saving_log g.2.1 α]
  exact ((q i f).2 U r').trans (shrink (exp_pos _) (exp_pos _) c (u.trans n))

end Decision

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {α β θ γ : ℝ} {X k z : ℕ}

theorem adaptive_choice (p : 0 < θ) (e : 2*θ < γ) (b : γ < 1/2) :
    ∀ᶠ X : ℕ in atTop, ∃ z ∈ cuts X, ∀ D : Masks, D ⊆ (range (cols X 2)).powerset →
      (D.card:ℝ) ≤ saving γ X/2 → ∃ A B : Finset ℕ, Choice X z (quota X) D A B ∧
        ∀ U ∈ (range (cols X 2)).powerset, |(rawRead A U:ℝ) - rawRead B U| ≤
          3*(quota X/saving θ X) := by
  obtain ⟨K,h,f⟩ := common_cut (by linarith : 0 < γ) b
  have j := stops_eventually p e (by exact_mod_cast h : 1 ≤ (K:ℝ))
  filter_upwards [f,j,roundable (by linarith : θ ≤ 1)] with X a s w
  obtain ⟨r,y,i,t,z,l,c⟩ := a
  have d := s r i (by exact_mod_cast t)
  exact ⟨z,l,fun _ u v =>
    (progress_end c y i u v d (show 0 < saving θ X from exp_pos _)).accuracy w⟩

theorem approximate_all (p : 0 < α) (a : α < 1/4) (b : β < 1/2) :
    ∀ᶠ X : ℕ in atTop, 1 ≤ quota X ∧ ∃ z ∈ cuts X, ∀ D : Masks,
      D ⊆ (range (cols X 2)).powerset → (D.card:ℝ) ≤ (L X)^β →
        ∃ A B : Finset ℕ, Choice X z (quota X) D A B ∧
          ∀ U ∈ (range (cols X 2)).powerset,
            |(rawRead A U:ℝ) - rawRead B U| ≤ quota X/(L X)^α := by
  obtain ⟨θ,y,t⟩ := exists_between a
  obtain ⟨γ,h,g⟩ := exists_between (max_lt (by linarith : 2*θ < 1/2) b)
  obtain ⟨v,u⟩ := max_lt_iff.mp h
  filter_upwards [adaptive_choice (p.trans y) v g,saving_scale (C := 2) u,
    saving_scale (C := 3) y,good_logs,eventually_quota] with X f o w j l
  obtain ⟨z,i,d⟩ := f
  refine ⟨l.1,z,i,?_⟩
  intro D m n
  rw [← saving_log j.2.1 β] at n
  obtain ⟨A,B,r,q⟩ := d D m (by linarith only [n,o])
  refine ⟨A,B,r,fun U t' => (q U t').trans ?_⟩
  have y1 : 0 < saving θ X := exp_pos _
  have y2 : 0 < saving α X := exp_pos _
  rw [← saving_log j.2.1 α,← mul_div_assoc,div_le_div_iff₀ y1 y2]
  linarith only [mul_le_mul_of_nonneg_right w (Nat.cast_nonneg (α := ℝ) (quota X))]

theorem prefix_subset (f : 0 < F X) {t : ℝ} (e : t ≤ 2) :
    (range (cols X t)).powerset ⊆ (range (cols X 2)).powerset :=
  powerset_mono.mpr (range_mono (last_columns f e))

theorem approximate_gap (p : 0 < α) (a : α < 1/4) (b : β < 1/2) :
    ∀ᶠ X : ℕ in atTop, 1 ≤ quota X ∧ ∃ z ∈ cuts X, ∀ D : Masks,
      D ⊆ (range (cols X 2)).powerset → (D.card:ℝ) ≤ (log X)^β →
        ∃ A ∈ (primes X).powersetCard (quota X), ∃ B ∈ (primes X).powersetCard (quota X),
          |count A z - count B z| = quota X ∧
          (∀ U ∈ D, rawRead A U = rawRead B U) ∧
          (∀ t : ℝ, t ≤ 2 → ∀ U ∈ (range (cols X t)).powerset,
            |(rawRead A U:ℝ) - rawRead B U| ≤ quota X/(log X)^α) := by
  filter_upwards [approximate_all p a b,good_logs] with X v c
  obtain ⟨i,z,e,f⟩ := v
  refine ⟨i,z,e,?_⟩
  intro D u y
  obtain ⟨A,B,h,g⟩ := f D u y
  exact ⟨A,mem_powersetCard.mpr ⟨h.left.trans (filter_subset _ _),h.ac⟩,
    B,mem_powersetCard.mpr ⟨h.right.trans (filter_subset _ _),h.bc⟩,h.difference,h.read,
    fun _ t _ w => g _ (prefix_subset c.2.2 t w)⟩

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Decision

variable {X k d s i j n l r M J N : ℕ} {P Q T U V A S : Finset ℕ}
variable {H D : Masks} {B C K Z R L₀ a b c t x y γ α β : ℝ} {w : ℕ → ℝ}
variable {f g h u v : Coeff}

theorem quota_all (p : 0 < α) (a : α < 1/3) (b : β < 1/3) :
    ∀ᶠ X : ℕ in atTop, 1 ≤ quota X ∧ ∃ z ∈ cuts X, ∀ D : Masks,
      D ⊆ (range (cols X 2)).powerset → (D.card:ℝ) ≤ (L X)^β →
        ∃ A B : Finset ℕ, Choice X z (quota X) D A B ∧
          ∀ U ∈ (range (cols X 2)).powerset,
            |(rawRead A U:ℝ) - rawRead B U| ≤ quota X/(L X)^α := by
  obtain ⟨K,_,q⟩ := uniform p a b
  filter_upwards [q,log_quota,eventually_quota,eventually_size] with X t e y r
  obtain ⟨j,z,i,f⟩ := t
  have l : 8*(L X)^2 ≤ quota X := by
    have w : 1 ≤ L X := by linarith only [show 2 ≤ L X from r.2.1]
    have u := pow_le_pow_right₀ w (show 2 ≤ (8:ℕ) by decide)
    linarith only [u,e,sq_nonneg (L X)]
  refine ⟨y.1,z,i,?_⟩
  intro D m n
  obtain ⟨A,T,_,g⟩ := f D m n
  exact ⟨_,_,(g _ j).1,(g _ j).2 l⟩

theorem quota_gap (p : 0 < α) (a : α < 1/3) (b : β < 1/3) :
    ∀ᶠ X : ℕ in atTop, 1 ≤ quota X ∧ ∃ z ∈ cuts X, ∀ D : Masks,
      D ⊆ (range (cols X 2)).powerset → (D.card:ℝ) ≤ (log X)^β →
        ∃ A ∈ (primes X).powersetCard (quota X), ∃ B ∈ (primes X).powersetCard (quota X),
          |count A z - count B z| = quota X ∧
          (∀ U ∈ D, rawRead A U = rawRead B U) ∧
          (∀ t : ℝ, t ≤ 2 → ∀ U ∈ (range (cols X t)).powerset,
            |(rawRead A U:ℝ) - rawRead B U| ≤ quota X/(log X)^α) := by
  filter_upwards [quota_all p a b,good_logs] with X v c
  obtain ⟨i,z,e,f⟩ := v
  refine ⟨i,z,e,?_⟩
  intro D u y
  obtain ⟨A,B,h,g⟩ := f D u y
  exact ⟨A,mem_powersetCard.mpr ⟨h.left.trans (filter_subset _ _),h.ac⟩,
    B,mem_powersetCard.mpr ⟨h.right.trans (filter_subset _ _),h.bc⟩,h.difference,h.read,
    fun _ t _ w => g _ (prefix_subset c.2.2 t w)⟩

end Decision

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Finset
open scoped Classical
noncomputable section

variable {ι κ R : Type} [Fintype ι] [Fintype κ] [CommRing R]

theorem nil_fiber (e : ι → ℕ) (g : ι → R) (z : ∀ i, g i ^ e i = 0)
    (a : (∑ i, (e i - 1)) < Fintype.card κ) (f : κ → ι) :
    ∏ x, g (f x) = 0 := by
  have h : ∃ i, e i ≤ (univ.filter fun x => f x = i).card := by
    by_contra! y
    have b : Fintype.card κ = ∑ i, (univ.filter fun x => f x = i).card := by
      rw [← card_univ]
      exact card_eq_sum_card_fiberwise (f := f) (fun _ _ => mem_univ _)
    exact a.not_ge (b.le.trans (sum_le_sum fun i _ => Nat.le_sub_one_of_lt (y i)))
  obtain ⟨i,u⟩ := h
  rw [← prod_fiberwise univ f (fun x => g (f x))]
  apply prod_eq_zero (mem_univ i)
  have b := prod_congr (s₁ := univ.filter fun x => f x = i) (f := fun x => g (f x))
    (g := fun _ => g i) rfl fun _ j => congrArg g (mem_filter.mp j).2
  rw [b,prod_const,← Nat.add_sub_of_le u,pow_add,z,zero_mul]

theorem nil_product (e : ι → ℕ) (g : ι → R) (z : ∀ i, g i ^ e i = 0)
    (a : (∑ i, (e i - 1)) < Fintype.card κ) (v : κ → R)
    (h : ∀ x, ∃ b : ι → R, v x = ∑ i, b i * g i) : ∏ x, v x = 0 := by
  choose b c using h
  simp_rw [c]
  rw [prod_univ_sum (fun _ => (univ : Finset ι)) (fun x i => b x i * g i)]
  exact sum_eq_zero fun f _ => by rw [prod_mul_distrib,nil_fiber e g z a f,mul_zero]

theorem prod_decompose (r : ι → R) (n : ι → ℕ) (s : Finset ι) :
    ∃ b : ι → R, (∏ i ∈ s, r i ^ n i) - 1 = ∑ i, b i * (r i - 1) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert i s h ih =>
    obtain ⟨b,t⟩ := ih
    let v := ∑ j ∈ range (n i), r i ^ j
    refine ⟨fun j => r i ^ n i * b j + if j = i then v else 0,?_⟩
    rw [prod_insert h]
    simp only [add_mul,ite_mul,zero_mul,sum_add_distrib,mul_assoc,sum_ite_eq',mem_univ,
      ite_true,← mul_sum,← t,v,geom_sum_mul]
    ring

end
end GoldbachResearchTail.PF06.Balance
