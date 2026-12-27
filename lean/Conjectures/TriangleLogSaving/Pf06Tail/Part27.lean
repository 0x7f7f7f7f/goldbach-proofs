import Conjectures.TriangleLogSaving.Pf06Tail.Part26
import Conjectures.TriangleLogSaving.Pf06Tail.Part19

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Signal
open Matrix

def Short (k : ℕ) (G : Masks) :=
  ∀ U ∈ G, U ⊆ testPrimes k 8 ∧ 8*U.card ≤ k

variable {k X l u : ℕ} {Q : Finset ℕ} {G H : Masks}
  {C Z : ℝ} {w : ℕ → ℝ}

theorem short_one (a : ∀ U ∈ H, U ⊆ testPrimes k 8) : Short k (light H k) := by
  intro U e
  obtain ⟨p,b⟩ := mem_filter.mp e
  exact ⟨a _ p,by omega⟩

theorem short_two (a : ∀ U ∈ H, U ⊆ testPrimes k 8) :
    Short k (differences (light H k) (light H k)) := by
  intro U e
  obtain ⟨⟨V,T⟩,h,rfl⟩ := mem_image.mp e
  obtain ⟨v,t⟩ := mem_product.mp h
  obtain ⟨y,b⟩ := mem_filter.mp v
  obtain ⟨z,c⟩ := mem_filter.mp t
  refine ⟨symmDiff_subset_union.trans (union_subset (a V y) (a T z)),?_⟩
  have j := (card_le_card (show V ∆ T ⊆ V ∪ T from symmDiff_subset_union)).trans
    (card_union_le _ _)
  change 8*(V ∆ T).card ≤ k
  change 16*V.card ≤ k at b
  change 16*T.card ≤ k at c
  omega

theorem Short.distance (a : Short k G) {U V : Finset ℕ} (p : U ∈ G) (q : V ∈ G) :
    ((U ∆ V).card:ℝ) ≤ (1/4:ℝ)*k := by
  have j := (card_le_card (show U ∆ V ⊆ U ∪ V from symmDiff_subset_union)).trans
    (card_union_le _ _)
  have t : 4*(U ∆ V).card ≤ k := by
    have u := (a U p).2
    have v := (a V q).2
    omega
  have m : 4*((U ∆ V).card:ℝ) ≤ k := by exact_mod_cast t
  linarith only [m]

theorem short_gram (c : Control X k (1/4) (1/4) C w)
    (q : 0 < L X) (r : u ≤ 2*X) (g : Short k G)
    (m : ∑ x ∈ Ico l u, w x + base X ≤ Z) (e : G.card*tiny (1/4) X ≤ 1)
    (b : Q ⊆ primes X) (h : Q ⊆ Ico l u) : Controlled Q G Z := by
  let blockIndex := Ico l u
  have p := fun x (_ : x ∈ blockIndex) => c.pos x
  have y := fun x a => c.cover x (b a)
  have z : 0 ≤ base X := by unfold base;positivity
  have v : (Q.card:ℝ) ≤ ∑ x ∈ blockIndex, w x := by
    have t := (sum_le_sum (s := Q) y).trans
      (sum_le_sum_of_subset_of_nonneg h (fun x _ _ => c.pos x))
    simpa using t
  have x : (Q.card:ℝ) ≤ Z := by unfold blockIndex at v;linarith only [z,v,m]
  let J := gram w blockIndex (family G)
  have a (i : ↥G) : |J i i| ≤ ∑ x ∈ blockIndex, w x := by
    simp only [J,gram,Matrix.of_apply,symmDiff_self,bot_eq_empty,read_empty,
      abs_of_nonneg (sum_nonneg p),le_refl]
  have d (i j : ↥G) (ne : i ≠ j) : |J i j| ≤ base X*tiny (1/4) X := by
    exact c.small _ (symmDiff_subset_union.trans
        (union_subset (g _ i.property).1 (g _ j.property).1))
      (nonempty_iff_ne_empty.mpr (fun z => ne (Subtype.ext (symmDiff_eq_empty.mp z))))
      (g.distance i.property j.property) _ _ r
  have m' : (∑ x ∈ blockIndex, w x) + (Fintype.card ↥G:ℝ)*(base X*tiny (1/4) X) ≤ Z := by
    rw [Fintype.card_coe,mul_left_comm]
    exact (add_le_add le_rfl (mul_le_of_le_one_right z e)).trans m
  have bnd (f : ↥G → ℝ) : f ⬝ᵥ J *ᵥ f ≤ Z*(f ⬝ᵥ f) := by
    have t : 0 ≤ tiny (1/4) X := (exp_pos _).le
    apply (small_entries (mul_nonneg z t) a d f).trans
    exact mul_le_mul_of_nonneg_right m' (by
      simp only [dotProduct,← sq]
      exact sum_nonneg fun _ _ => sq_nonneg _)
  intro f nf
  rw [← read_family]
  apply (gram_bessel p h y ((Nat.cast_nonneg _).trans x) bnd _).trans
  have w' (t : ℕ) : f t^2 = 1 := by rw [← sq_abs,nf,one_pow]
  simp only [w',sum_const,nsmul_eq_mul,mul_one]
  rw [sq]
  exact mul_le_mul_of_nonneg_left x ((Nat.cast_nonneg _).trans x)

end Signal

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Signal

def load (s : ℕ) : ℝ := 6*s+1

structure Checks (k s : ℕ) (H : Masks) : Prop where
  sub : ∀ U ∈ H, U ⊆ testPrimes k 8
  degree : Degree H s

structure Eligible (X k : ℕ) (H : Masks) : Prop where
  one : (light H k).card * tiny (1/4) X ≤ 1
  two : (differences (light H k) (light H k)).card * tiny (1/4) X ≤ 1

variable {k X s : ℕ} {H : Masks}

theorem Checks.count (a : Checks k s H) (l : 1 ≤ L X) (y : (k:ℝ) ≤ 6*L X) :
    (H.card:ℝ) ≤ load s * L X := by
  have m := (a.degree.card a.sub).trans (Nat.add_le_add_right
    (Nat.mul_le_mul_right s (test_size k 8)) 1)
  have q : (H.card:ℝ) ≤ k*(s:ℝ)+1 := by exact_mod_cast m
  unfold load
  linarith only [q,l,mul_le_mul_of_nonneg_right y (Nat.cast_nonneg (α := ℝ) s)]

theorem Checks.big (a : Checks k s H) : (heavy H k).card ≤ 16*s :=
  a.degree.large a.sub (test_size _ _)

theorem Checks.eligible (a : Checks k s H) (l : 1 ≤ L X) (y : (k:ℝ) ≤ 6*L X)
    (e : (load s)^2*(L X)^2*tiny (1/4) X ≤ 1) : Eligible X k H := by
  have m : ((light H k).card:ℝ) ≤ load s * L X :=
    (Nat.cast_le.mpr (card_le_card (light_sub _ _))).trans (a.count l y)
  have p : 1 ≤ load s * L X :=
    one_le_mul_of_one_le_of_one_le (by unfold load; simp) l
  have q : 0 ≤ tiny (1/4) X := (exp_pos _).le
  have b : ((differences (light H k) (light H k)).card:ℝ) ≤ ((light H k).card:ℝ)^2 := by
    rw [sq]
    norm_cast
    exact card_image_le.trans_eq (card_product _ _)
  rw [← mul_pow] at e
  exact ⟨(mul_le_mul_of_nonneg_right (m.trans (le_self_pow₀ p (by decide : 2 ≠ 0))) q).trans e,
    (mul_le_mul_of_nonneg_right (b.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) m 2)) q).trans e⟩

theorem eligible_eventually (s : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ H, Checks (cols X 2) s H →
      (H.card:ℝ) ≤ load s * L X ∧ Eligible X (cols X 2) H := by
  have p : 0 < (load s)^2 := by unfold load; positivity
  filter_upwards [column_cap,size_economy,tiny_power (D := 2) (γ := 1/4) (by norm_num) p]
    with X k l y
  intro H a
  rw [Real.rpow_two] at y
  exact ⟨a.count l.1 (k 2 le_rfl),a.eligible l.1 (k 2 le_rfl) y⟩

end Signal

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Signal

def piece (X J i : ℕ) := slab X (length X J) (2*i)

variable {X J : ℕ} {P : Finset ℕ}

theorem piece_ico (X J i : ℕ) :
    piece X J i = Ico (i*(2*length X J)) (min ((i+1)*(2*length X J)) (2*X)) := by
  simp only [piece,slab]
  rw [show 2*i*length X J = i*(2*length X J) by ring,
    show (2*i+2)*length X J = (i+1)*(2*length X J) by ring]

theorem piece_one (X : ℕ) : piece X 1 0 = Ico 0 (2*X) := by
  rw [piece_ico]
  simp [length]

theorem piece_disjoint (X J : ℕ) : Pairwise fun i j => Disjoint (piece X J i) (piece X J j) := by
  have b (i j : ℕ) (p : i < j) : Disjoint (piece X J i) (piece X J j) := by
    rw [piece_ico,piece_ico,disjoint_left]
    intro q u v
    have d := (mem_Ico.mp u).2.trans_le (min_le_left _ _)
    exact d.not_ge ((Nat.mul_le_mul_right _ p).trans (mem_Ico.mp v).1)
  intro i j e
  exact e.lt_or_gt.elim (b i j) (fun h => (b j i h).symm)

theorem piece_cover (s : P ⊆ Ico 0 (2*X)) (p : 0 < J) :
    P ⊆ (range J).biUnion (fun i => P ∩ piece X J i) := by
  let d := 2*length X J
  have f : 0 < d := Nat.mul_pos (by decide) (Nat.succ_pos _)
  have m : 2*X < J*d := by
    rw [show J*d = 2*(J*length X J) by unfold d; ring]
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_mul_div_succ _ p) (by decide)
  intro x hx
  have y := (mem_Ico.mp (s hx)).2
  refine mem_biUnion.mpr ⟨x/d,mem_range.mpr ((Nat.div_lt_iff_lt_mul f).mpr (y.trans m)),
    mem_inter.mpr ⟨hx,?_⟩⟩
  rw [piece_ico]
  exact mem_Ico.mpr ⟨Nat.div_mul_le_self x d,lt_min
    (by rw [mul_comm]; exact Nat.lt_mul_div_succ x f) y⟩

theorem piece_mass (s : P ⊆ Ico 0 (2*X)) (p : 0 < J) :
    (P.card:ℝ) ≤ ∑ i ∈ range J, ((P ∩ piece X J i).card:ℝ) := by
  exact_mod_cast (card_le_card (piece_cover s p)).trans card_biUnion_le

theorem inside (x : 2 ≤ X) (u : P ⊆ primes X) : P ⊆ Ico 0 (2*X) :=
  fun _ e => mem_Ico.mpr ⟨Nat.zero_le _,row_lt_twice x (u e)⟩

end Signal

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Signal
variable {X k s J i : ℕ} {H : Masks} {w : ℕ → ℝ} {C : ℝ} {P Q : Finset ℕ}

def massFactor (C : ℝ) := 32*C+2

structure Major (X k : ℕ) (C : ℝ) (w : ℕ → ℝ) : Prop where
  data : Control X k (1/4) (1/4) C w
  pos : 0 < C
  start : 2 ≤ X
  first : 1 ≤ L X
  count : (X:ℝ) ≤ 8*size X*L X

theorem Major.bound (v : Major X k C w) (p : 0 < J) (l : (J:ℝ) ≤ L X) (i : ℕ) :
    (∑ x ∈ piece X J i, w x) + base X ≤ massFactor C * (size X / (J:ℝ)) := by
  have j : J ≤ X := by
    have m : 0 < (X:ℝ) := Nat.cast_pos.mpr (by have := v.start;omega)
    apply Nat.cast_le (α := ℝ) |>.mp
    exact l.trans ((log_le_sub_one_of_pos m).trans (by linarith))
  have b : base X ≤ (size X:ℝ)/J := div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) l
  apply (add_le_add (v.data.slab_sum v.pos p j l v.count (2*i)) b).trans
  unfold massFactor
  exact le_of_eq (by ring)

theorem Major.rows (v : Major X k C w) (p : 0 < J) (l : (J:ℝ) ≤ L X)
    (q : Q ⊆ primes X) (a : Q ⊆ piece X J i) :
    (Q.card:ℝ) ≤ massFactor C * (size X / (J:ℝ)) := by
  have y := fun x e => v.data.cover x (q e)
  have h := (sum_le_sum (s := Q) y).trans
    (sum_le_sum_of_subset_of_nonneg a (fun x _ _ => v.data.pos x))
  have z : 0 ≤ base X := div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans v.first)
  apply le_trans _ (v.bound p l i)
  apply le_trans _ (le_add_of_nonneg_right z)
  simpa using h

theorem Major.short (v : Major X k C w) (p : 0 < J) (l : (J:ℝ) ≤ L X)
    (q : Q ⊆ primes X) (a : Q ⊆ piece X J i)
    (g : Short k H) (y : H.card*tiny (1/4) X ≤ 1) :
    Controlled Q H (massFactor C * (size X / (J:ℝ))) := by
  apply short_gram v.data (zero_lt_one.trans_le v.first) _ g (v.bound p l i) y q a
  exact min_le_right _ _

theorem Major.local_energy (v : Major X k C w) (p : 0 < J) (l : (J:ℝ) ≤ L X)
    (q : Q ⊆ primes X) (a : Q ⊆ piece X J i)
    (b : Checks k s H) (y : Eligible X k H) :
    ∑ j, (tally Q (family H j))^2 ≤ (1+16*s)*(massFactor C*(size X / (J:ℝ)))^2 := by
  unfold tally
  rw [read_family]
  exact extend (v.short p l q a (short_one b.sub) y.one) b.big (v.rows p l q a)
    _ (by simp)

theorem Major.global_defect (v : Major X k C w) (q : Q ⊆ primes X)
    (b : Checks k s H) (y : Eligible X k H) :
    Correction.defect Q (family H) ≤ factor s*(massFactor C*size X)^2 := by
  have h : Q ⊆ piece X 1 0 := by rw [piece_one];exact inside v.start q
  have l : ((1:ℕ):ℝ) ≤ L X := by simpa using v.first
  have e := defect_le b.degree b.big (v.rows Nat.one_pos l q h)
    (v.short Nat.one_pos l q h (short_one b.sub) y.one)
    (v.short Nat.one_pos l q h (short_two b.sub) y.two)
  simpa only [Nat.cast_one,div_one] using e

theorem major_eventually : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∃ w, Major X (cols X 2) C w := by
  obtain ⟨C,p,e⟩ := prime_majorant (α := 1/4) (γ := 1/4)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨C,p,?_⟩
  filter_upwards [e,eventually_size,size_economy] with X k t o
  obtain ⟨w,h⟩ := k 2 (by norm_num) le_rfl
  exact ⟨w,h,p,by have := t.1; omega,o.1,t.2.2.1⟩

end Signal

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Signal

def rich (P : Finset ℕ) (X : ℕ) :=
  (range (bins X)).filter (fun i => 2*baseSize X ≤ (P ∩ piece X (bins X) i).card)

def unitCost (C : ℝ) := 64*massFactor C

variable {M X r k s : ℕ} {P Q : Finset ℕ} {C : ℝ} {w : ℕ → ℝ}

theorem unitCost_eq (X : ℕ) (C : ℝ) :
    massFactor C * ((size X:ℝ)/bins X) = unitCost C * baseSize X := by
  unfold unitCost baseSize
  rw [div_mul_eq_div_div]
  ring

theorem Major.piece (v : Major X k C w) (a : Horizon M r X) (q : P ⊆ primes X)
    (i : ℕ) : ((P ∩ Signal.piece X (bins X) i).card:ℝ) ≤ unitCost C*baseSize X := by
  rw [← unitCost_eq]
  exact v.rows (by exact_mod_cast a.bins_pos) a.bin_le (inter_subset_left.trans q) inter_subset_right

theorem Major.rich_count (v : Major X k C w) (a : Horizon M r X)
    (q : P ⊆ primes X) (u : (size X:ℝ) ≤ 4*P.card) :
    (bins X:ℝ) ≤ (rich P X).card * unitCost C := by
  have p := v.pos
  have y := a.base_pos
  have z : 0 ≤ unitCost C := by unfold unitCost massFactor; positivity
  let b := baseSize X
  let R (i : ℕ) := ((P ∩ Signal.piece X (bins X) i).card:ℝ)
  have e (i : ℕ) (_ : i ∈ range (bins X)) :
      R i ≤ 2*b + if 2*b ≤ R i then unitCost C*b else 0 := by
    split
    · exact (v.piece a q i).trans (le_add_of_nonneg_left (by unfold b; positivity))
    · next h => rw [add_zero]; exact le_of_not_ge h
  have x := (piece_mass (inside v.start q) (show 0 < bins X by exact_mod_cast a.bins_pos)).trans
    (sum_le_sum e)
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul] at x
  change (P.card:ℝ) ≤ (bins X:ℝ)*(2*baseSize X) + (rich P X).card*(unitCost C*baseSize X) at x
  apply le_of_mul_le_mul_right _ a.base_pos
  linarith only [x,u,a.base_eq,mul_nonneg a.bins_pos.le y.le]

theorem Major.windows_fit (v : Major X k C w) (a : Horizon M r X) (q : P ⊆ primes X)
    (u : (size X:ℝ) ≤ 4*P.card) (y : unitCost C * lanes M * r ≤ letters X) :
    Nonempty (Windows (lanes M) (letters X) r ↪ ↥(rich P X)) := by
  have p := v.pos
  have z : 0 < unitCost C := by unfold unitCost massFactor; positivity
  apply Function.Embedding.nonempty_of_card_le
  simp only [Windows,Slot,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe]
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  apply le_of_mul_le_mul_right _ z
  apply le_trans _ (v.rich_count a q u)
  rw [bins,Nat.cast_pow]
  linarith only [mul_le_mul_of_nonneg_right y (Nat.cast_nonneg (α := ℝ) (letters X))]

theorem windows_eventually (C : ℝ) (M r : ℕ) :
    ∀ᶠ X : ℕ in atTop, unitCost C * lanes M * r ≤ (letters X:ℝ) :=
  (show Tendsto (fun X => (letters X:ℝ)) atTop atTop from
    tendsto_natCast_atTop_atTop.comp letters_top).eventually (eventually_ge_atTop _)

end Signal

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Signal

structure Enough (C : ℝ) (s r : ℕ) : Prop where
  pos : 0 < r
  low : unitCost C ≤ r
  high : (1+16*s)*(unitCost C)^2 ≤ (r:ℝ)^2
  spread : 256*factor s*(massFactor C)^2 < r

theorem enough (C : ℝ) (s : ℕ) : ∃ r, Enough C s r := by
  obtain ⟨r,b⟩ := exists_nat_gt (max (max 1 (unitCost C))
    (max ((1+16*s)*(unitCost C)^2) (256*factor s*(massFactor C)^2)))
  obtain ⟨l,p⟩ := max_lt_iff.mp b
  obtain ⟨y,c⟩ := max_lt_iff.mp l
  obtain ⟨u,z⟩ := max_lt_iff.mp p
  have h : (0:ℝ) < r := by linarith only [y]
  exact ⟨r,by exact_mod_cast h,c.le,u.le.trans (le_self_pow₀ y.le (by decide : 2 ≠ 0)),z⟩

variable {M X r k s : ℕ} {P Q : Finset ℕ} {C : ℝ} {w : ℕ → ℝ} {H : Masks}

theorem Major.supply (v : Major X k C w) (a : Horizon M r X)
    (q : P ⊆ primes X) (u : (size X:ℝ) ≤ 4*P.card)
    (b : Checks k s H) (e : Eligible X k H) (f : Enough C s r)
    (j : Windows (lanes M) (letters X) r ↪ ↥(rich P X)) :
    Supply X r P (fun i => Signal.piece X (bins X) (j i)) (family H) := by
  refine ⟨u,?_,?_,?_,?_,?_⟩
  · intro i l ne
    exact piece_disjoint X (bins X) (show (j i).val ≠ (j l).val from
      fun p => ne (j.injective (Subtype.ext p)))
  · intro i
    exact (mem_filter.mp (j i).property).2
  · intro i
    exact (v.piece a q _).trans (mul_le_mul_of_nonneg_right f.low a.base_pos.le)
  · intro Q t i
    have p : 0 < bins X := by exact_mod_cast a.bins_pos
    have d := v.local_energy p a.bin_le
      ((show Q ∩ Signal.piece X (bins X) (j i) ⊆ Q from inter_subset_left).trans (t.trans q))
      inter_subset_right b e
    apply d.trans
    rw [unitCost_eq,mul_pow,← mul_assoc,mul_pow (r:ℝ)]
    exact mul_le_mul_of_nonneg_right f.high (sq_nonneg _)
  · intro Q t
    have l := v.global_defect (t.trans q) b e
    have y := a.prime
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left l (by norm_num : (0:ℝ) ≤ 256))
    rw [mul_pow,← mul_assoc,← mul_assoc]
    exact mul_lt_mul_of_pos_right f.spread (by positivity)

theorem signed_piece (s : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ P ⊆ primes X, (size X:ℝ) ≤ 4*P.card →
      ∀ H, Checks (cols X 2) s H →
        ∃ (i : ℕ) (f : Vec), Gain P (family H) (piece X (bins X) i) K f ∧
          (quota X:ℝ)/2 ≤ cost P f ∧ cost P f ≤ quota X := by
  obtain ⟨C,_,v⟩ := major_eventually
  obtain ⟨r,p⟩ := enough C s
  obtain ⟨M,l,m⟩ := choose_pace r (load s)
  refine ⟨8*width (lanes M) (rate r),by unfold width rate; positivity,?_⟩
  filter_upwards [v,horizon M r,eligible_eventually s,windows_eventually C M r]
    with X w a hb y
  intro P q u H b
  obtain ⟨g,x⟩ := w
  obtain ⟨d,e⟩ := hb H b
  obtain ⟨j⟩ := x.windows_fit a q u y
  have h : (Fintype.card ↥H:ℝ) ≤ (M:ℝ)/2048*L X := by
    rw [Fintype.card_coe]
    exact d.trans (mul_le_mul_of_nonneg_right m a.positive.le)
  obtain ⟨i,f,k⟩ := exact_supply l a p.pos h (x.supply a q u b e p j)
  exact ⟨j i,f,k⟩

end Signal

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Signal

def trim (H : Masks) := insert ∅ (H.image oddPart)

variable {H : Masks} {X k s : ℕ} {P : Finset ℕ}

theorem Degree.trimmed (d : Degree H s) : Degree (trim H) s := by
  intro p
  have v (V : Finset ℕ) (a : V ∈ hits (trim H) p) :
      ∃ U ∈ H, oddPart U = V ∧ ∃ j ∈ U, primeCol j = p := by
    obtain ⟨t,u⟩ := mem_filter.mp a
    rcases mem_insert.mp t with e|e
    · rw [e] at u
      exact (notMem_empty _ u).elim
    obtain ⟨U,m,rfl⟩ := mem_image.mp e
    exact ⟨U,m,rfl,mem_image.mp (mem_erase.mp u).2⟩
  rcases (hits (trim H) p).eq_empty_or_nonempty with e|⟨W,h⟩
  · simp [e]
  obtain ⟨_,_,_,j,_,q⟩ := v W h
  have a : Function.Injective primeCol := Nat.nth_injective Nat.infinite_setOfPred_prime
  have b : hits (trim H) p ⊆ (hits H j).image oddPart := by
    intro V e
    obtain ⟨U,m,t,i,u,r⟩ := v V e
    have l := a (r.trans q.symm)
    exact mem_image.mpr ⟨U,mem_filter.mpr ⟨m,l ▸ u⟩,t⟩
  exact (card_le_card b).trans (card_image_le.trans (d j))

theorem trimmed_checks (d : Degree H s) (p : H ⊆ (range k).powerset) :
    Checks k s (trim H) := by
  refine ⟨?_,d.trimmed⟩
  intro V hv
  rcases mem_insert.mp hv with rfl|e
  · exact empty_subset _
  obtain ⟨U,m,rfl⟩ := mem_image.mp e
  exact odd_sub (mem_powerset.mp (p m))

def FixedPhase (P : Finset ℕ) := ∀ x ∈ P, ∀ y ∈ P, phase x = phase y

theorem fix_phase (X : ℕ) :
    ∃ P ⊆ primes X, (size X:ℝ) ≤ 4*P.card ∧ FixedPhase P := by
  have a (x : ℕ) (_ : x ∈ primes X) : phase x ∈ (univ : Finset Phase) := mem_univ _
  have b : (univ : Finset Phase).card • (size X/4:ℝ) ≤ ((primes X).card:ℝ) := by
    simp [Phase,size,nsmul_eq_mul]
    linarith
  obtain ⟨i,_,q⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to a univ_nonempty b
  refine ⟨(primes X).filter (fun x => phase x = i),filter_subset _ _,?_,?_⟩
  · linarith only [q]
  · intro x hx y hy
    exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm

theorem phase_read (x : 2 ≤ X) (ok : Valid X k) (u : P ⊆ primes X) (p : FixedPhase P)
    {U : Finset ℕ} (m : U ⊆ range k) {f : Vec} (a : value P (oddPart U) f = 0) :
    ∑ q ∈ P, (f q:ℝ)*(walsh (primeTable q) U:ℝ) = 0 := by
  rcases P.eq_empty_or_nonempty with e|⟨y,h⟩
  · simp [e]
  have l (q : ℕ) (g : q ∈ P) : twist (key U) q = twist (key U) y :=
    tag_twist (H := ∅) x (u g) (u h) (common_tag (p q g y h) (by simp)) _
  calc
    _ = (orientation (oddPart U) * twist (key U) y) * value P (oddPart U) f := by
      rw [value,read,mul_sum]
      refine sum_congr rfl fun q g => ?_
      rw [real_identity x ok (u g) m,l q g]
      ring
    _ = 0 := by rw [a,mul_zero]

end Signal

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Signal

def side (P : Finset ℕ) (f : Vec) (z : ℤ) := P.filter fun x => f x = z

def Represents (P R S : Finset ℕ) (f : Vec) :=
  ∀ v : ℕ → ℝ, (∑ x ∈ P, (f x:ℝ) * v x) = (∑ x ∈ R, v x) - ∑ x ∈ S, v x

variable {P Q R S : Finset ℕ} {f : Vec} {m : ℕ}

theorem Simple.signs (s : Simple P f) : Represents P (side P f 1) (side P f (-1)) f := by
  intro v
  simp only [side,sum_filter,← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  have u : |f x| ≤ 1 := by exact_mod_cast s.bound x
  have t := abs_le.mp u
  rcases (show f x = -1 ∨ f x = 0 ∨ f x = 1 by omega) with b|b|b <;> norm_num [b]

theorem Represents.even (r : Represents P R S f) (e : value P ∅ f = 0) : R.card = S.card := by
  rw [value,read_empty] at e
  have m := r (fun _ => 1)
  simp only [mul_one,sum_const,nsmul_eq_mul,e] at m
  exact_mod_cast (sub_eq_zero.mp m.symm)

theorem Represents.fill (r : Represents P R S f) {T : Finset ℕ}
    (u : Disjoint R T) (v : Disjoint S T) : Represents P (R ∪ T) (S ∪ T) f := by
  intro y
  rw [sum_union u,sum_union v,r y]
  ring

theorem Simple.represent (s : Simple P f) (a : P ⊆ Q) (k : 2*m ≤ Q.card)
    (u : cost P f ≤ m) (e : value P ∅ f = 0) :
    ∃ R ∈ Q.powersetCard m, ∃ S ∈ Q.powersetCard m, Represents P R S f := by
  let A := side P f 1
  let B := side P f (-1)
  have r : Represents P A B f := s.signs
  have b := r.even e
  have z : A ⊆ marks P f := by
    intro x y
    obtain ⟨h,g⟩ := mem_filter.mp y
    exact mem_filter.mpr ⟨h,by rw [g];decide⟩
  have n : A.card ≤ m :=
    (card_le_card z).trans (Nat.cast_le (α := ℝ) |>.mp (s.card.le.trans u))
  have p : A ⊆ Q := (filter_subset _ _).trans a
  have q : B ⊆ Q := (filter_subset _ _).trans a
  have y : m-A.card ≤ (Q \ (A ∪ B)).card := by
    rw [card_sdiff_of_subset (union_subset p q)]
    have l := card_union_le A B
    omega
  obtain ⟨T,h,t⟩ := exists_subset_card_eq y
  have u' : Disjoint A T := disjoint_left.mpr fun _ x w =>
    (mem_sdiff.mp (h w)).2 (mem_union_left _ x)
  have v' : Disjoint B T := disjoint_left.mpr fun _ x w =>
    (mem_sdiff.mp (h w)).2 (mem_union_right _ x)
  have w := h.trans sdiff_subset
  refine ⟨A ∪ T,mem_powersetCard.mpr ⟨union_subset p w,?_⟩,
    B ∪ T,mem_powersetCard.mpr ⟨union_subset q w,?_⟩,r.fill u' v'⟩
  · rw [card_union_of_disjoint u',t]; omega
  · rw [card_union_of_disjoint v',t]; omega

theorem Represents.raw (r : Represents P R S f) {U : Finset ℕ}
    (v : (∑ x ∈ P, (f x:ℝ) * (walsh (primeTable x) U:ℝ)) = 0) :
    rawRead R U = rawRead S U := by
  rw [r (fun x => (walsh (primeTable x) U:ℝ))] at v
  rw [raw_eq,raw_eq,reading,reading]
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_sum,Int.cast_sum]
  exact sub_eq_zero.mp v

end Signal

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Signal

def edge (X y : ℕ) := max X (min (2*X) (y-1))

theorem edge_mem (X y : ℕ) : edge X y ∈ cuts X := by
  simp only [edge,cuts,mem_Icc]
  omega

variable {P R S : Finset ℕ} {f : Vec} {X l u : ℕ}

theorem Represents.before (a : Represents P R S f) (b : P ⊆ primes X) (y : ℕ) :
    ∑ x ∈ P, (if x < y then (f x:ℝ) else 0) =
      count R (edge X y) - count S (edge X y) := by
  let z := edge X y
  have e (T : Finset ℕ) : (∑ x ∈ T, if x ≤ z then (1:ℝ) else 0) = count T z := by
    simp [count,lo]
  rw [← e R,← e S,← a (fun x => if x ≤ z then 1 else 0)]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨m,n⟩ := mem_Ioc.mp (mem_filter.mp (b hx)).1
  have k : x ≤ z ↔ x < y := by unfold z edge; omega
  simp only [k,mul_ite,mul_one,mul_zero]

theorem Represents.interval (a : Represents P R S f) (v : Simple P f)
    (b : P ⊆ primes X) (p : l ≤ u) :
    area (Ico l u) f =
      (count R (edge X u) - count S (edge X u)) -
      (count R (edge X l) - count S (edge X l)) := by
  have e : P ∩ Ico l u = P.filter (fun x => l ≤ x ∧ x < u) := by ext; simp
  rw [v.area_eq,e,sum_filter,← a.before b u,← a.before b l,← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : x < l
  · simp [h,h.trans_le p,h.not_ge]
  · simp [h,le_of_not_gt h]

theorem Represents.cut (a : Represents P R S f) (v : Simple P f) (b : P ⊆ primes X)
    (p : 0 < area (Ico l u) f) :
    ∃ z ∈ cuts X, area (Ico l u) f / 2 ≤ |count R z - count S z| := by
  have h : l ≤ u := by
    by_contra! w
    simp [area,Ico_eq_empty_of_le w.le] at p
  rw [a.interval v b h]
  let d (y : ℕ) := count R (edge X y) - count S (edge X y)
  rcases le_total |d u| |d l| with e|e
  · exact ⟨_,edge_mem X l,by
      change (d u - d l)/2 ≤ |d l|
      linarith only [e,le_abs_self (d u),neg_le_abs (d l)]⟩
  · exact ⟨_,edge_mem X u,by
      change (d u - d l)/2 ≤ |d u|
      linarith only [e,le_abs_self (d u),neg_le_abs (d l)]⟩

end Signal

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

open Signal

theorem degree_gap (s : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
      ∀ H ⊆ (range (cols X 2)).powerset, Signal.Degree H s →
      ∃ R ∈ (primes X).powersetCard (quota X), ∃ S ∈ (primes X).powersetCard (quota X),
        (∀ U ∈ H, rawRead R U = rawRead S U) ∧
        ∃ z ∈ cuts X, c*quota X ≤ |count R z - count S z| := by
  obtain ⟨K,p,v⟩ := signed_piece s
  refine ⟨1/(4*K),by positivity,?_⟩
  filter_upwards [v,eventually_quota,good_logs,eventually_valid] with X a m x t
  intro H h b
  obtain ⟨P,u,q,e⟩ := fix_phase X
  obtain ⟨i,f,y,l,r⟩ := a P u q _ (trimmed_checks b h)
  have z : Signal.value P ∅ f = 0 := y.vanish ⟨∅,mem_insert_self _ _⟩
  obtain ⟨R,g,S,j,n⟩ := y.simple.represent u m.2 r z
  refine ⟨R,g,S,j,?_,?_⟩
  · intro U w
    have d : Signal.value P (oddPart U) f = 0 :=
      y.vanish ⟨oddPart U,mem_insert_of_mem (mem_image_of_mem _ w)⟩
    exact n.raw (phase_read x.1 (t 2 le_rfl) u e (mem_powerset.mp (h w)) d)
  · have d : (1/(4*K))*(quota X:ℝ) ≤ area (piece X (bins X) i) f / 2 := by
      have k := l.trans y.lower
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      linarith only [k]
    have m' : (0:ℝ) < quota X := by exact_mod_cast (show 0 < quota X from m.1)
    have o : 0 < area (piece X (bins X) i) f := by
      linarith only [(by positivity : (0:ℝ) < 1/(4*K)*(quota X:ℝ)),d]
    rw [piece_ico] at d o
    obtain ⟨z,hz,w⟩ := n.cut y.simple u o
    exact ⟨z,hz,d.trans w⟩

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Free
open Signal

variable {X k d s i j l r M J : ℕ} {P Q T U V A : Finset ℕ}
variable {H G D E R S : Masks} {B C K Z : ℝ} {w : ℕ → ℝ}

def parts (H : Masks) (d : ℕ) := H.powerset.filter fun U => U.card ≤ d

def combine (k : ℕ) (H : Masks) :=
  (range k).filter fun i => (Signal.hits H i).card % 2 = 1

def project (k : ℕ) (H : Masks) := oddPart (combine k H)

def Independent (k : ℕ) (H : Masks) :=
  ∀ G ⊆ H, combine k G = ∅ → G = ∅

theorem part_iff : G ∈ parts H d ↔ G ⊆ H ∧ G.card ≤ d := by
  simp only [parts,mem_filter,mem_powerset]

theorem part_mono (u : i ≤ j) : parts H i ⊆ parts H j :=
  fun _ e => part_iff.mpr ⟨(part_iff.mp e).1,(part_iff.mp e).2.trans u⟩

theorem hit_sum (R S : Masks) (i : ℕ) :
    Signal.hits (R ∆ S) i = Signal.hits R i ∆ Signal.hits S i := by
  ext
  simp only [Signal.hits,mem_filter,mem_symmDiff]
  tauto

theorem parity (R S : Masks) :
    (R ∆ S).card + 2*(R ∩ S).card = R.card + S.card := by
  have t := card_union_add_card_inter R S
  have b : R ∆ S = (R ∪ S) \ (R ∩ S) := by
    ext
    rw [Finset.mem_sdiff,Finset.mem_union,Finset.mem_inter,Finset.mem_symmDiff]
    tauto
  have z : (R ∩ S).card ≤ (R ∪ S).card := card_le_card (inter_subset_left.trans subset_union_left)
  rw [b,card_sdiff_of_subset (inter_subset_left.trans subset_union_left)]
  omega

theorem combine_add (k : ℕ) (R S : Masks) :
    combine k (R ∆ S) = combine k R ∆ combine k S := by
  ext i
  simp only [combine,mem_filter,mem_symmDiff,hit_sum]
  have u := congrArg (fun n : ℕ => n % 2) (parity (Signal.hits R i) (Signal.hits S i))
  simp only [Nat.add_mod _ (2*_) 2,Nat.mul_mod_right,Nat.add_zero,Nat.mod_mod] at u
  by_cases h : i ∈ range k
  · simp only [h,true_and]
    rw [u,Nat.add_mod]
    have a := Nat.mod_lt (Signal.hits R i).card (by decide : 0 < 2)
    have b := Nat.mod_lt (Signal.hits S i).card (by decide : 0 < 2)
    omega
  · simp [h]

theorem project_add (k : ℕ) (R S : Masks) :
    project k (R ∆ S) = project k R ∆ project k S := by
  have h : Function.Injective primeCol := Nat.nth_injective Nat.infinite_setOfPred_prime
  unfold project oddPart
  rw [combine_add,Finset.image_symmDiff _ _ h]
  ext
  simp only [mem_symmDiff,mem_erase]
  tauto

theorem combine_single (a : U ⊆ range k) : combine k {U} = U := by
  ext i
  unfold combine
  rw [Finset.mem_filter,Signal.hits,Finset.filter_singleton]
  by_cases h : i ∈ U
  · rw [ite_eq_left h]
    simp [h,a h]
  · rw [ite_eq_right h]
    simp [h]

theorem project_sub (k : ℕ) (G : Masks) : project k G ⊆ testPrimes k 8 :=
  odd_sub (filter_subset _ _)

theorem Independent.inj (p : Independent k H) :
    Set.InjOn (combine k) (↑H.powerset : Set Masks) := by
  intro R a S b u
  have t := p (R ∆ S) (symmDiff_subset_union.trans
    (union_subset (mem_powerset.mp a) (mem_powerset.mp b)))
  exact symmDiff_eq_empty.mp (t (by rw [combine_add,u,symmDiff_self];rfl))

end Free

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Free
open Signal

variable {X k d s i j l r M J : ℕ} {P Q T U V A : Finset ℕ}
variable {H G D E R S : Masks} {B C K Z : ℝ} {w : ℕ → ℝ}

def Few (k : ℕ) (H : Masks) (s : ℕ) :=
  ∀ V, ((parts H 4).filter fun R => project k R = V).card ≤ s

def Distinct (k : ℕ) (H : Masks) :=
  Set.InjOn (combine k) (↑(parts H 4) : Set Masks)

theorem Independent.distinct (u : Independent k H) : Distinct k H :=
  u.inj.mono (fun _ e => (mem_filter.mp e).1)

theorem Independent.length (u : Independent k H) : H.card ≤ k := by
  have h : H.powerset.card ≤ (range k).powerset.card :=
    card_le_card_of_injOn (combine k) (fun _ _ => mem_powerset.mpr (filter_subset _ _)) u.inj
  rw [card_powerset,card_powerset,card_range] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

theorem Distinct.few (u : Distinct k H) : Few k H 2 := by
  intro V
  let g (R : Masks) := (key (combine k R)).1
  rw [show 2 = (univ : Finset Bool).card by simp]
  refine card_le_card_of_injOn g (fun _ _ => mem_univ _) ?_
  intro R i S j eq
  obtain ⟨a,b⟩ := mem_filter.mp i
  obtain ⟨c,e⟩ := mem_filter.mp j
  have v : oddPart (combine k R) = oddPart (combine k S) := b.trans e.symm
  apply u a c
  apply key_inj _ v
  exact Prod.ext eq (by simp [key,v])

theorem Few.cost (u : Few k H s) (f : Coeff) :
    (∑ R ∈ parts H 4, (f (project k R))^2) ≤
    (s:ℝ) * ∑ V ∈ (parts H 4).image (project k), (f V)^2 := by
  have t (R : Masks) (h : R ∈ parts H 4) :
      project k R ∈ (parts H 4).image (project k) := mem_image_of_mem _ h
  rw [← sum_fiberwise_of_maps_to' t (fun V => (f V)^2),mul_sum]
  refine sum_le_sum fun V _ => ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (u V)) (sq_nonneg _)

theorem trim_sub (a : H ⊆ (range k).powerset) :
    trim H ⊆ (parts H 1).image (project k) := by
  intro V e
  rcases mem_insert.mp e with g|g
  · subst V
    refine mem_image.mpr ⟨∅,part_iff.mpr ⟨empty_subset _,by simp⟩,?_⟩
    simp [project,oddPart,combine,Signal.hits]
  obtain ⟨U,p,rfl⟩ := mem_image.mp g
  exact mem_image.mpr ⟨{U},part_iff.mpr ⟨singleton_subset_iff.mpr p,by simp⟩,
    congrArg oddPart (combine_single (mem_powerset.mp (a p)))⟩

end Free

end
end GoldbachResearchTail.PF06.Balance
