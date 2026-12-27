import Mathlib

/-!
# Sharp thresholds for two cyclic summands in a prescribed host

For a subset of a cyclic group, a factorization within it asks for
two subalphabets whose ordered sums represent every residue exactly once.
We use the filtration by reduction modulo successive prime powers.

The host formulation grew out of L-goldbach-gn22-direct-sum-tiles.
Compare A. Fan, S. Fan and R. Shi, arXiv:1511.04837v3, Theorem 4.2,
for the homogeneous tree characterization of cyclic prime-power tiles.
See also D. K. Zhukov, Tilings of p-ary cyclic groups (2013).
For complementary branching positions see Hu, Wang, Wang and Zhu,
arXiv:2611.22849, Lemma 2.3. Compare order shattering in Anstee, Rónyai
and Sali, Shattering News (2002), and the winning shifts of Salo and Törmä.
Here both addends must be selected inside the prescribed host.
The proof and all auxiliary results below are formalized from Mathlib.
-/

open Finset
open scoped Classical

namespace PrimeTiles

abbrev Family := Finset (Finset ℕ)

variable {X Y A B S T : Finset ℕ} {F G : Family} {n d e i j k r x y m p : ℕ}

def moment (p : ℕ) (X : Finset ℕ) (k : ℕ) : ZMod p :=
  ∑ u ∈ X, (u.choose k : ZMod p)

def Leads (p : ℕ) (X : Finset ℕ) (k : ℕ) : Prop :=
  moment p X k ≠ 0 ∧ ∀ j < k, moment p X j = 0

variable [Fact (Nat.Prime p)]

theorem primeP (p : ℕ) [h : Fact (Nat.Prime p)] : p.Prime := h.out

theorem posP (p : ℕ) [Fact (Nat.Prime p)] : 0 < p := (primeP p).pos

theorem choose_congr (e : x ≡ y [MOD p^n]) (hk : k < p^n) :
    (x.choose k : ZMod p) = y.choose k := by
  induction n generalizing x y k with
  | zero => simp [show k=0 by simpa using hk]
  | succ n ih =>
    have e' : x % p=y % p := e.of_dvd (dvd_pow_self _ (by omega))
    rw [pow_succ'] at e
    rw [pow_succ] at hk
    have z : p * (x/p) + x % p ≡ p * (y/p) + x % p [MOD p * p^n] := by
      rw [Nat.div_add_mod, e', Nat.div_add_mod]
      exact e
    have a := Nat.ModEq.mul_left_cancel' (primeP p).ne_zero
      (Nat.ModEq.add_right_cancel' _ z)
    have f (u : ℕ) : (u.choose k : ZMod p) =
        ((u % p).choose (k % p) : ZMod p) * (u/p).choose (k/p) := by
      rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
      exact Choose.choose_modEq_choose_mod_mul_choose_div_nat
    rw [f x, f y, e', ih a ((Nat.div_lt_iff_lt_mul (posP p)).mpr hk)]

theorem moment_range (m k : ℕ) : moment p (range m) k = m.choose (k+1) := by
  induction m with
  | zero => simp [moment, Nat.choose_eq_zero_of_lt]
  | succ m ih =>
    rw [moment, sum_range_succ, ← moment, ih, Nat.choose_succ_succ, Nat.cast_add, add_comm]

/-- The sum map is injective on all ordered pairs. It will be surjective by counting. -/
def UniqueSums (p n : ℕ) (A B : Finset ℕ) : Prop :=
  Set.InjOn (fun z : ℕ × ℕ => (z.1 + z.2) % p^n) (↑(A ×ˢ B))

theorem UniqueSums.covers (h : UniqueSums p n A B) (c : A.card * B.card = p^n) :
    (A ×ˢ B).image (fun z => (z.1 + z.2) % p^n) = range (p^n) := by
  refine eq_of_subset_of_card_le ?_ ?_
  · intro x hx
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (Nat.mod_lt _ (pow_pos (posP p) _))
  · rw [card_image_of_injOn h, card_product, c, card_range]

def conv (p : ℕ) (A B : Finset ℕ) (k : ℕ) : ZMod p :=
  ∑ z ∈ HasAntidiagonal.antidiagonal k, moment p A z.1 * moment p B z.2

theorem UniqueSums.convolution (h : UniqueSums p n A B) (c : A.card * B.card = p^n)
    (hk : k < p^n) : conv p A B k = (p^n : ℕ).choose (k+1) := by
  rw [← moment_range, moment, ← h.covers c, sum_image h]
  calc
    _ = ∑ z ∈ A ×ˢ B, ((z.1+z.2).choose k : ZMod p) := by
      simp only [Nat.add_choose_eq, Nat.cast_sum, Nat.cast_mul]
      rw [sum_comm (s:=A ×ˢ B)]
      unfold conv
      exact sum_congr rfl fun t _ => by rw [moment, moment, sum_mul_sum, sum_product]
    _ = _ := sum_congr rfl (fun z _ => choose_congr (Nat.mod_modEq _ _).symm hk)

theorem Leads.product (h : Leads p A i) (g : Leads p B j) :
    conv p A B (i+j) ≠ 0 := by
  unfold conv
  rw [sum_eq_single_of_mem (i,j) (HasAntidiagonal.mem_antidiagonal.mpr rfl)]
  · exact mul_ne_zero h.1 g.1
  · rintro ⟨r,s⟩ hs hne
    have e : r+s=i+j := HasAntidiagonal.mem_antidiagonal.mp hs
    change moment p A r * moment p B s = 0
    by_cases h' : r < i
    · rw [h.2 _ h', zero_mul]
    · have k : s < j := by
        by_contra! k
        exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
      rw [g.2 _ k, mul_zero]

theorem exists_lead (h : moment p A i ≠ 0) : ∃ r ≤ i, Leads p A r := by
  have a : ∃ j, moment p A j ≠ 0 := ⟨_,h⟩
  exact ⟨Nat.find a, Nat.find_min' a h, Nat.find_spec a, fun j hj => not_ne_iff.mp
    (Nat.find_min a hj)⟩

theorem UniqueSums.lead_pair (h : UniqueSums p n A B) (c : A.card * B.card = p^n) :
    ∃ i j, Leads p A i ∧ Leads p B j ∧ i + j + 1 = p^n := by
  have pp : 0 < p^n := pow_pos (posP p) _
  have a : conv p A B (p^n-1) ≠ 0 := by
    rw [h.convolution c (by omega), Nat.sub_add_cancel (by omega), Nat.choose_self, Nat.cast_one]
    exact one_ne_zero
  obtain ⟨⟨r,s⟩,hrs,hne⟩ := exists_ne_zero_of_sum_ne_zero a
  have e : r+s = p^n-1 := HasAntidiagonal.mem_antidiagonal.mp hrs
  obtain ⟨i,hi,u⟩ := exists_lead (A:=A) (i:=r) (left_ne_zero_of_mul hne)
  obtain ⟨j,hj,v⟩ := exists_lead (A:=B) (i:=s) (right_ne_zero_of_mul hne)
  refine ⟨i,j,u,v,?_⟩
  by_contra hne'
  have q := u.product v
  rw [h.convolution c (by omega)] at q
  exact q ((ZMod.natCast_eq_zero_iff ..).mpr
    ((primeP p).dvd_choose_pow (by omega) hne'))

/-- Projection and the set of residues whose entire fibre is present. -/
def base (m : ℕ) (X : Finset ℕ) := X.image (· % m)
def fibre (m : ℕ) (X : Finset ℕ) (x : ℕ) := X.filter (fun u => u % m = x)
def full (p m : ℕ) (X : Finset ℕ) : Finset ℕ :=
  (base m X).filter (fun x => p ≤ (fibre m X x).card)

theorem base_range (hm : 0 < m) (X : Finset ℕ) : base m X ⊆ range m := by
  intro x hx
  obtain ⟨u,_,rfl⟩ := mem_image.mp hx
  exact mem_range.mpr (Nat.mod_lt _ hm)

theorem full_base (p m : ℕ) (X : Finset ℕ) : full p m X ⊆ base m X :=
  filter_subset _ _

theorem full_mono (p m : ℕ) (h : X ⊆ Y) : full p m X ⊆ full p m Y := by
  intro x hx
  obtain ⟨hx,k⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨image_subset_image h hx,k.trans (card_le_card (filter_subset_filter _ h))⟩

theorem fibre_pos (h : x ∈ base m X) : 0 < (fibre m X x).card := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp h
  exact card_pos.mpr ⟨u,mem_filter.mpr ⟨hu,rfl⟩⟩

theorem fibre_bound {q : ℕ} (hm : 0 < m) (h : X ⊆ range (m*q)) (x : ℕ) :
    (fibre m X x).card ≤ q := by
  suffices (fibre m X x).card ≤ (range q).card by simpa using this
  apply card_le_card_of_injOn (fun i => i/m)
  · intro u hu
    have k := mem_range.mp (h (mem_filter.mp hu).1)
    rw [mul_comm] at k
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hm).mpr k)
  · intro u hu v hv e
    calc u = u % m + m*(u/m) := (Nat.mod_add_div ..).symm
         _ = v % m + m*(v/m) := by rw [(mem_filter.mp hu).2,(mem_filter.mp hv).2,show u/m=v/m from e]
         _ = v := Nat.mod_add_div ..

theorem fibres_count (m : ℕ) (X : Finset ℕ) :
    X.card = ∑ u ∈ base m X, (fibre m X u).card :=
  card_eq_sum_card_fiberwise (f:=(· % m)) (fun _ h => mem_image_of_mem _ h)

theorem moments_fibre (X : Finset ℕ) (hk : k < p^n) :
    moment p X k =
      ∑ x ∈ base (p^n) X, ((fibre (p^n) X x).card : ZMod p) * (x.choose k : ZMod p) := by
  have a : ∀ u ∈ X, u % p^n ∈ base (p^n) X := fun _ h => mem_image_of_mem _ h
  rw [moment,← sum_fiberwise_of_maps_to (g:=(· % p^n)) a]
  refine sum_congr rfl fun x _ => ?_
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun u hu => choose_congr (by
    have e := (mem_filter.mp hu).2
    rw [← e]
    exact (Nat.mod_modEq ..).symm) hk

/-- Triangularity of the Pascal matrix detects top-digit periodicity. -/
theorem periodic_of_vanish (v : ∀ k < p^n, moment p X k = 0) :
    base (p^n) X ⊆ full p (p^n) X := by
  let m := p^n
  let E := (base m X).filter (fun x => ¬ p ∣ (fibre m X x).card)
  have z : ¬ E.Nonempty := by
    intro nz
    let r := E.max' nz
    have rmem : r ∈ E := max'_mem E nz
    obtain ⟨a,b⟩ := mem_filter.mp rmem
    have hr := mem_range.mp (base_range (pow_pos (posP p) _) _ a)
    have w := v r hr
    rw [moments_fibre X hr, sum_eq_single_of_mem r a] at w
    · rw [Nat.choose_self,Nat.cast_one,mul_one,ZMod.natCast_eq_zero_iff] at w
      exact b w
    · intro s hs hne
      by_cases h : p ∣ (fibre m X s).card
      · rw [(ZMod.natCast_eq_zero_iff _ _).mpr h, zero_mul]
      · have hsr : s ≤ r := le_max' E s (mem_filter.mpr ⟨hs,h⟩)
        rw [Nat.choose_eq_zero_of_lt (lt_of_le_of_ne hsr hne), Nat.cast_zero, mul_zero]
  intro x hx
  refine mem_filter.mpr ⟨hx,Nat.le_of_dvd (fibre_pos hx) ?_⟩
  exact by_contradiction fun h => z ⟨x,mem_filter.mpr ⟨hx,h⟩⟩

theorem UniqueSums.period (h : UniqueSums p (n+1) A B) (c : A.card * B.card = p^(n+1)) :
    base (p^n) A ⊆ full p (p^n) A ∨ base (p^n) B ⊆ full p (p^n) B := by
  obtain ⟨i,j,a,b,k⟩ := h.lead_pair c
  rw [pow_succ] at k
  have t : p^n * 2 ≤ p^n * p := Nat.mul_le_mul_left _ (primeP p).two_le
  by_cases r : p^n ≤ i
  · exact .inl (periodic_of_vanish fun u hu => a.2 u (by omega))
  · exact .inr (periodic_of_vanish fun u hu => b.2 u (by omega))

omit [Fact (Nat.Prime p)] in
theorem count_full (hm : 0 < m) (h : X ⊆ range (m*p)) (b : base m X ⊆ full p m X) :
    X.card = (base m X).card * p := by
  rw [fibres_count m X]
  calc
    _ = ∑ _x ∈ base m X, p := sum_congr rfl fun x hx =>
      le_antisymm (fibre_bound hm h x) (mem_filter.mp (b hx)).2
    _ = _ := by simp

theorem choose_base {m : ℕ} (u : B ⊆ base m Y) :
    ∃ V ⊆ Y, base m V = B ∧ V.card = B.card := by
  have w : ∀ x ∈ B, ∃ y ∈ Y, y % m=x := fun _ h => mem_image.mp (u h)
  choose! f hf eq using w
  refine ⟨B.image f,image_subset_iff.mpr hf,?_,?_⟩
  · rw [base,image_image]
    exact (image_congr (g:=id) (fun x hx => eq x hx)).trans image_id
  · apply card_image_of_injOn
    intro x hx y hy e
    exact (eq x hx).symm.trans (by rw [e,eq y hy])

omit [Fact (Nat.Prime p)] in
theorem choose_full (hm : 0 < m) (h : X ⊆ range (m*p)) (u : A ⊆ full p m X) :
    ∃ U ⊆ X, base m U = A ∧ U.card = A.card * p := by
  let U := X.filter fun x => x % m ∈ A
  have b : base m U = A := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hy).2
    · intro hx
      obtain ⟨y,hy,e⟩ := mem_image.mp (full_base p m _ (u hx))
      exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,by rwa [e]⟩,e⟩
  have s : U ⊆ X := filter_subset _ _
  refine ⟨U,s,b,?_⟩
  rw [← b]
  apply count_full hm (s.trans h)
  intro x hx
  have z : x ∈ A := b ▸ hx
  have l : fibre m X x ⊆ fibre m U x := by
    intro y hy
    obtain ⟨hy,e⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hy,by rwa [e]⟩,e⟩
  exact mem_filter.mpr ⟨hx, le_trans (mem_filter.mp (u z)).2 (card_le_card l)⟩

def Pair (p n d e : ℕ) (X Y : Finset ℕ) : Prop :=
  ∃ A B : Finset ℕ, A ⊆ X ∧ B ⊆ Y ∧ A.card = p^d ∧ B.card = p^e ∧ UniqueSums p n A B

omit [Fact (Nat.Prime p)] in
theorem UniqueSums.flip (h : UniqueSums p n A B) : UniqueSums p n B A := by
  rintro ⟨x,y⟩ hx ⟨u,v⟩ hu e
  have eq : (y,x) = (v,u) := h (mem_product.mpr (mem_product.mp hx).symm)
    (mem_product.mpr (mem_product.mp hu).symm) (by
      change (y+x) % p^n=(v+u) % p^n
      rw [add_comm y,add_comm v]
      exact e)
  exact Prod.ext (congrArg Prod.snd eq) (congrArg Prod.fst eq)

omit [Fact (Nat.Prime p)] in
theorem Pair.flip (h : Pair p n d e X Y) : Pair p n e d Y X := by
  obtain ⟨A,B,a,b,k,l,s⟩ := h
  exact ⟨B,A,b,a,l,k,s.flip⟩

theorem Pair.lift (a : X ⊆ range (p^(n+1)))
    (h : Pair p n d e (full p (p^n) X) (base (p^n) Y)) : Pair p (n+1) (d+1) e X Y := by
  obtain ⟨A,B,u,v,l,r,s⟩ := h
  have t := a
  rw [pow_succ] at t
  obtain ⟨U,hu,m,w⟩ := choose_full (pow_pos (posP p) _) t u
  obtain ⟨V,hv,k,z⟩ := choose_base v
  have inj : Set.InjOn (· % p^n) (↑V : Set ℕ) :=
    card_image_iff.mp (show (base (p^n) V).card = V.card by rw [k,z])
  refine ⟨U,V,hu,hv,by rw [w,l,pow_succ],z.trans r,?_⟩
  rw [← m, ← k] at s
  rintro ⟨x,y⟩ hxy ⟨x',y'⟩ hxy' eq
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  obtain ⟨hx',hy'⟩ := mem_product.mp hxy'
  change x+y ≡ x'+y' [MOD p^(n+1)] at eq
  have f := eq.of_dvd (pow_dvd_pow p (Nat.le_succ n))
  have eq' : (x % p^n,y % p^n) = (x' % p^n,y' % p^n) := by
    apply s (mem_product.mpr ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hy⟩)
      (mem_product.mpr ⟨mem_image_of_mem _ hx', mem_image_of_mem _ hy'⟩)
    simpa only [← Nat.add_mod] using (show (x+y) % p^n=(x'+y') % p^n from f)
  have ey : y = y' := inj hy hy' (congrArg Prod.snd eq')
  subst y'
  exact Prod.ext ((Nat.ModEq.add_right_cancel' y eq).eq_of_lt_of_lt
    (mem_range.mp (a (hu hx))) (mem_range.mp (a (hu hx')))) rfl

theorem UniqueSums.reduce (h : UniqueSums p (n+1) A B)
    (c : A.card * B.card = p^(n+1)) (a : A ⊆ range (p^(n+1)))
    (q : base (p^n) A ⊆ full p (p^n) A) :
    A.card = (base (p^n) A).card * p ∧ (base (p^n) B).card = B.card ∧
    UniqueSums p n (base (p^n) A) (base (p^n) B) := by
  let U := base (p^n) A
  let V := base (p^n) B
  let f : ℕ × ℕ → ℕ := fun z => (z.1+z.2) % p^n
  have wide : range (p^n) ⊆ (U ×ˢ V).image f := by
    intro i hi
    have lt := mem_range.mp hi
    have t : i ∈ range (p^(n+1)) :=
      mem_range.mpr (lt.trans_le (Nat.pow_le_pow_right (posP p) (Nat.le_succ _)))
    rw [← h.covers c] at t
    obtain ⟨⟨x,y⟩,hy,e⟩ := mem_image.mp t
    obtain ⟨r,s⟩ := mem_product.mp hy
    refine mem_image.mpr ⟨(x % p^n,y % p^n),
      mem_product.mpr ⟨mem_image_of_mem _ r,mem_image_of_mem _ s⟩,?_⟩
    change (x % p^n + y % p^n) % p^n=i
    change (x+y) % p^(n+1)=i at e
    rw [← Nat.add_mod, ← Nat.mod_mod_of_dvd _ (pow_dvd_pow p (Nat.le_succ n)), e, Nat.mod_eq_of_lt lt]
  rw [pow_succ] at a c
  have ac : A.card = U.card * p := count_full (pow_pos (posP p) _) a q
  rw [ac,mul_right_comm] at c
  have w : U.card * B.card = p^n := Nat.eq_of_mul_eq_mul_right (posP p) c
  have lv : V.card ≤ B.card := card_image_le
  have le : U.card * B.card ≤ ((U ×ˢ V).image f).card := by
    rw [w]; simpa using card_le_card wide
  have good : U.card * B.card ≤ U.card * V.card := by
    simpa only [card_product] using le.trans card_image_le
  have pu : 0 < U.card :=
    Nat.pos_of_ne_zero (by intro z; have := pow_pos (posP p) n; rw [z, zero_mul] at w; omega)
  have vv := le_antisymm lv (Nat.le_of_mul_le_mul_left good pu)
  refine ⟨ac,vv,card_image_iff.mp (le_antisymm card_image_le ?_)⟩
  change (U ×ˢ V).card ≤ ((U ×ˢ V).image f).card
  rw [card_product,vv]
  exact le

theorem UniqueSums.peel (h : UniqueSums p (n+1) A B)
    (a : A ⊆ X) (b : B ⊆ Y) (x : X ⊆ range (p^(n+1))) (l : A.card=p^d) (r : B.card=p^e)
    (c : A.card * B.card = p^(n+1)) (q : base (p^n) A ⊆ full p (p^n) A) :
    ∃ j, d=j+1 ∧ Pair p n j e (full p (p^n) X) (base (p^n) Y) := by
  obtain ⟨a',b',u⟩ := h.reduce c (a.trans x) q
  rw [l] at a'
  cases d with
  | zero =>
    have z : p ∣ 1 := ⟨(base (p^n) A).card,by rw [mul_comm,← a',pow_zero]⟩
    exact False.elim ((primeP p).not_dvd_one z)
  | succ j =>
    rw [pow_succ] at a'
    exact ⟨j,rfl,_,_,q.trans (full_mono _ _ a),image_subset_image b,
      (Nat.eq_of_mul_eq_mul_right (posP p) a').symm,b'.trans r,u⟩

theorem Pair.split (h : Pair p (n+1) d e X Y) (w : d+e=n+1)
    (a : X ⊆ range (p^(n+1))) (b : Y ⊆ range (p^(n+1))) :
    (∃ j, d=j+1 ∧ Pair p n j e (full p (p^n) X) (base (p^n) Y)) ∨
    (∃ j, e=j+1 ∧ Pair p n d j (base (p^n) X) (full p (p^n) Y)) := by
  obtain ⟨A,B,f,g,l,r,s⟩ := h
  have c : A.card * B.card = p^(n+1) := by rw [l,r,←pow_add,w]
  rcases s.period c with q | q
  · exact .inl (s.peel f g a l r c q)
  · obtain ⟨j,t,u⟩ := s.flip.peel g f b r l (by rwa [mul_comm]) q
    exact .inr ⟨j,t,u.flip⟩

structure Closed (n : ℕ) (F : Family) : Prop where
  bound : ∀ ⦃s⦄, s ∈ F → s ⊆ range n
  down : ∀ ⦃s⦄, s ∈ F → ∀ ⦃t⦄, t ⊆ s → t ∈ F

theorem Closed.omit (f : Closed n F) (hs : S ∈ F) : n ∉ S :=
  fun h => (lt_irrefl n) (mem_range.mp (f.bound hs h))

def joinAt (n : ℕ) (F G : Family) : Family := F ∪ G.image (insert n)

theorem join_mem (h : S ∈ joinAt n F G) :
    S ∈ F ∨ ∃ T ∈ G, insert n T = S := by
  simpa only [joinAt, mem_union, mem_image] using h

theorem join_first (n : ℕ) (h : S ∈ F) : S ∈ joinAt n F G :=
  mem_union.mpr (.inl h)

theorem join_last (n : ℕ) (h : S ∈ G) : insert n S ∈ joinAt n F G :=
  mem_union.mpr (.inr (mem_image_of_mem _ h))

theorem Closed.join (f : Closed n F) (g : Closed n G) (s : G ⊆ F) :
    Closed (n+1) (joinAt n F G) := by
  constructor
  · intro t ht
    rw [range_add_one]
    rcases join_mem ht with a | ⟨u,a,rfl⟩
    · exact (f.bound a).trans (subset_insert _ _)
    · exact insert_subset_insert n (g.bound a)
  · intro t ht u hu
    rcases join_mem ht with a | ⟨v,a,rfl⟩
    · exact join_first n (f.down a hu)
    · have sub : u.erase n ⊆ v := by
        intro i hi
        exact (mem_insert.mp (hu (mem_erase.mp hi).2)).resolve_left (mem_erase.mp hi).1
      by_cases e : n ∈ u
      · simpa only [insert_erase e] using join_last (F:=F) n (g.down a sub)
      · rw [erase_eq_of_notMem e] at sub
        exact join_first n (s (g.down a sub))

def profile (p : ℕ) : ℕ → Finset ℕ → Family
  | 0, X => if X.Nonempty then {∅} else ∅
  | n+1, X => joinAt n (profile p n (base (p^n) X)) (profile p n (full p (p^n) X))

theorem profile_mono (p n : ℕ) (h : X ⊆ Y) : profile p n X ⊆ profile p n Y := by
  induction n generalizing X Y with
  | zero =>
    by_cases a : X.Nonempty
    · simp [profile, a, a.mono h]
    · simp [profile, a]
  | succ n ih =>
    rw [profile, profile]
    exact union_subset_union (ih (image_subset_image h)) (image_subset_image (ih (full_mono _ _ h)))

theorem profile_closed (p n : ℕ) (X : Finset ℕ) : Closed n (profile p n X) := by
  induction n generalizing X with
  | zero =>
    simp only [profile]
    split
    · constructor
      · intro s h; simp_all
      · intro s h t e
        rw [mem_singleton.mp h] at e
        exact mem_singleton.mpr (subset_empty.mp e)
    · constructor <;> simp
  | succ n ih =>
    exact (ih _).join (ih _) (profile_mono _ _ (full_base _ _ _))

def Masks (d e : ℕ) (F G : Family) : Prop :=
  ∃ S ∈ F, ∃ T ∈ G, S.card = d ∧ T.card = e ∧ Disjoint S T

theorem Masks.flip (h : Masks d e F G) : Masks e d G F := by
  obtain ⟨S,s,T,t,r,k,v⟩ := h
  exact ⟨T,t,S,s,k,r,v.symm⟩

theorem Masks.next {U V : Family} (f : Closed n F) (g : Closed n G) (h : Masks d e F G) :
    Masks (d+1) e (joinAt n U F) (joinAt n G V) := by
  obtain ⟨S,s,T,t,r,k,v⟩ := h
  exact ⟨_,join_last _ s,_,join_first _ t,by rw [card_insert_of_notMem (f.omit s),r],k,
    disjoint_insert_left.mpr ⟨g.omit t,v⟩⟩

theorem Masks.prev {U V : Family} (f : Closed n F) (g : Closed n G)
    (a : Closed n U) (b : Closed n V)
    (h : Masks d e (joinAt n F U) (joinAt n G V)) (k : d+e=n+1) :
    (∃ j, d=j+1 ∧ Masks j e U G) ∨ (∃ j, e=j+1 ∧ Masks d j F V) := by
  obtain ⟨S,hs,T,ht,r,l,v⟩ := h
  rcases join_mem hs with s | ⟨S,s,rfl⟩ <;> rcases join_mem ht with t | ⟨T,t,rfl⟩
  · have w := card_le_card (union_subset (f.bound s) (g.bound t))
    rw [card_union_of_disjoint v, card_range] at w
    omega
  · rw [card_insert_of_notMem (b.omit t)] at l
    exact .inr ⟨T.card,l.symm,S,s,T,t,r,rfl,(disjoint_insert_right.mp v).2⟩
  · rw [card_insert_of_notMem (a.omit s)] at r
    exact .inl ⟨S.card,r.symm,S,s,T,t,rfl,l,(disjoint_insert_left.mp v).2⟩
  · exact False.elim ((disjoint_insert_left.mp v).1 (mem_insert_self ..))

theorem pair_iff (w : d+e=n) (a : X ⊆ range (p^n)) (b : Y ⊆ range (p^n)) :
    Pair p n d e X Y ↔ Masks d e (profile p n X) (profile p n Y) := by
  induction n generalizing X Y d e with
  | zero =>
    rw [show d=0 by omega, show e=0 by omega, profile, profile]
    constructor
    · rintro ⟨A,B,u,v,r,s,-⟩
      have hX := (card_pos.mp (show 0 < A.card by simp [r])).mono u
      have hY := (card_pos.mp (show 0 < B.card by simp [s])).mono v
      rw [ite_eq_left hX,ite_eq_left hY]
      exact ⟨∅,by simp,∅,by simp,by simp⟩
    · rintro ⟨S,hs,T,ht,-⟩
      split at hs
      · rename_i hX
        split at ht
        · rename_i hY
          obtain ⟨x,hx⟩ := hX
          obtain ⟨y,hy⟩ := hY
          refine ⟨{x},{y},singleton_subset_iff.mpr hx,singleton_subset_iff.mpr hy,by simp,by simp,?_⟩
          intro i hi j hj _
          simpa using (show i = (x,y) from by simpa [Prod.ext_iff] using hi).trans
            (show j = (x,y) from by simpa [Prod.ext_iff] using hj).symm
        · simp at ht
      · simp at hs
  | succ n ih =>
    have base' (Z : Finset ℕ) := base_range (pow_pos (posP p) n) Z
    have full' (Z : Finset ℕ) := (full_base p (p^n) Z).trans (base' Z)
    rw [profile,profile]
    constructor
    · intro h
      rcases h.split w a b with ⟨j,rfl,q⟩ | ⟨j,rfl,q⟩
      · exact ((ih (by omega) (full' X) (base' Y)).mp q).next
          (profile_closed ..) (profile_closed ..)
      · exact (((ih (by omega) (base' X) (full' Y)).mp q).flip.next
          (profile_closed ..) (profile_closed ..)).flip
    · intro h
      rcases h.prev (profile_closed ..) (profile_closed ..) (profile_closed ..) (profile_closed ..)
        w with ⟨j,rfl,q⟩ | ⟨j,rfl,q⟩
      · exact ((ih (by omega) (full' X) (base' Y)).mpr q).lift a
      · exact (((ih (by omega) (base' X) (full' Y)).mpr q).flip.lift b).flip

def weight (p n : ℕ) (F : Family) := ∑ s ∈ F, (p-1)^(n-s.card)

theorem weight_join (p : ℕ) (f : Closed n F) (g : Closed n G) :
    weight p (n+1) (joinAt n F G) = weight p n F * (p-1) + weight p n G := by
  have h : Disjoint F (G.image (insert n)) := by
    apply disjoint_left.mpr
    intro s hs ht
    obtain ⟨t,_,rfl⟩ := mem_image.mp ht
    exact f.omit hs (mem_insert_self ..)
  have inj : Set.InjOn (insert n) (↑G : Set (Finset ℕ)) := by
    intro s hs t ht e
    simpa only [erase_insert (g.omit hs),erase_insert (g.omit ht)] using
      congrArg (fun u : Finset ℕ => u.erase n) e
  unfold weight
  rw [joinAt, sum_union h, sum_image inj, sum_mul]
  congr 1
  · refine sum_congr rfl (fun s hs => ?_)
    have b : s.card ≤ n := by simpa using card_le_card (f.bound hs)
    rw [show n+1-s.card=n-s.card+1 by omega,pow_succ]
  · exact sum_congr rfl fun s hs => by rw [card_insert_of_notMem (g.omit hs),Nat.add_sub_add_right]

theorem count_capacity (p m : ℕ) (X : Finset ℕ) :
    (base m X).card * (p-1) + (full p m X).card =
      ∑ i ∈ base m X, (p-1 + if p ≤ (fibre m X i).card then 1 else 0) := by
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter, sum_const, smul_eq_mul, mul_one]
  rfl

omit [Fact (Nat.Prime p)] in
theorem capacity (hm : 0 < m) (a : X ⊆ range (m*p)) :
    X.card ≤ (base m X).card * (p-1) + (full p m X).card := by
  rw [count_capacity, fibres_count m X]
  refine sum_le_sum (fun i _ => ?_)
  have := fibre_bound hm a i
  split <;> omega

theorem profile_capacity (a : X ⊆ range (p^n)) :
    X.card ≤ weight p n (profile p n X) := by
  induction n generalizing X with
  | zero =>
    have : X.card ≤ 1 := by simpa using card_le_card a
    rw [profile]
    split
    · simpa [weight] using this
    · rename_i h; simp [not_nonempty_iff_eq_empty.mp h]
  | succ n ih =>
    have h := base_range (pow_pos (posP p) n) X
    have g := (full_base p _ _).trans h
    rw [pow_succ] at a
    rw [profile, weight_join _ (profile_closed ..) (profile_closed ..)]
    exact (capacity (pow_pos (posP p) _) a).trans
      (Nat.add_le_add (Nat.mul_le_mul_right _ (ih h)) (ih g))

def height (p : ℕ) (Y : Finset ℕ) (x : ℕ) := if x ∈ Y then p else p-1

def stack (p m : ℕ) (X Y : Finset ℕ) : Finset ℕ :=
  (range (m*p)).filter fun u => u % m ∈ X ∧ u/m < height p Y (u % m)

theorem stack_mono (p m : ℕ) (h : X ⊆ A) (k : Y ⊆ B) :
    stack p m X Y ⊆ stack p m A B := by
  intro x hx
  obtain ⟨r,s,t⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨r,h s,lt_of_lt_of_le t ?_⟩
  unfold height
  split_ifs with a b <;> first | omega | exact False.elim (b (k a))

theorem stack_base (a : X ⊆ range m) (Y : Finset ℕ) :
    base m (stack p m X Y) = X := by
  ext i
  constructor
  · intro hi
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp hu).2.1
  · intro h
    have ip := mem_range.mp (a h)
    have le := Nat.mul_le_mul_left m (posP p)
    have hp := (primeP p).two_le
    refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩, Nat.mod_eq_of_lt ip⟩
    rw [Nat.mod_eq_of_lt ip, Nat.div_eq_of_lt ip]
    exact ⟨h,by unfold height; split <;> omega⟩

omit [Fact (Nat.Prime p)] in
theorem stack_fibre (a : X ⊆ range m) (Y : Finset ℕ) (h : x ∈ X) :
    (fibre m (stack p m X Y) x).card = height p Y x := by
  have u := mem_range.mp (a h)
  have hm : 0 < m := by omega
  let H := height p Y x
  have hp : H ≤ p := by unfold H height; split <;> omega
  have b : fibre m (stack p m X Y) x =
      (range H).image (fun i => x+m*i) := by
    ext v
    constructor
    · intro hv
      obtain ⟨w,e⟩ := mem_filter.mp hv
      have t := (mem_filter.mp w).2.2
      rw [e] at t
      exact mem_image.mpr ⟨v/m,mem_range.mpr t, by rw [← e,Nat.mod_add_div]⟩
    · intro hv
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
      have r : (x + m*i) % m=x := by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt u]
      have t : (x + m*i)/m=i := by
        rw [Nat.add_mul_div_left _ _ hm,Nat.div_eq_of_lt u,zero_add]
      apply mem_filter.mpr
      refine ⟨mem_filter.mpr ⟨?_,?_⟩,r⟩
      · rw [mem_range,mul_comm m p,← Nat.div_lt_iff_lt_mul hm,t]
        exact lt_of_lt_of_le (mem_range.mp hi) hp
      · rw [r,t]
        exact ⟨h,mem_range.mp hi⟩
  rw [b, card_image_of_injective _ (by
    intro i j e
    exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel e)),card_range]

theorem stack_full (a : X ⊆ range m) (b : Y ⊆ X) :
    full p m (stack p m X Y) = Y := by
  rw [full, stack_base a]
  ext x
  rw [mem_filter]
  have hp := posP p
  constructor
  · rintro ⟨h,l⟩
    rw [stack_fibre a Y h,height] at l
    split at l <;> first | assumption | omega
  · intro h
    exact ⟨b h,by rw [stack_fibre a Y (b h),height,ite_eq_left h]⟩

theorem stack_card (a : X ⊆ range m) (b : Y ⊆ X) :
    (stack p m X Y).card = X.card * (p-1) + Y.card := by
  let U := stack p m X Y
  have e := count_capacity p m U
  rw [show base m U=X from stack_base a _, show full p m U=Y from stack_full a b] at e
  rw [e,fibres_count m,stack_base a]
  have hp := posP p
  apply sum_congr rfl
  intro i hi
  change (fibre m (stack p m X Y) i).card = p-1 + if p ≤ (fibre m (stack p m X Y) i).card then 1 else 0
  rw [stack_fibre a Y hi,height]
  split_ifs <;> omega

def low (n : ℕ) (F : Family) : Family := F.filter fun s => n ∉ s
def high (n : ℕ) (F : Family) : Family := (low n F).filter fun s => insert n s ∈ F

def design (p : ℕ) : ℕ → Family → Finset ℕ
  | 0, F => if F.Nonempty then {0} else ∅
  | n+1, F => stack p (p^n) (design p n (low n F)) (design p n (high n F))

theorem design_mono (p n : ℕ) (h : F ⊆ G) : design p n F ⊆ design p n G := by
  induction n generalizing F G with
  | zero =>
    by_cases a : F.Nonempty
    · simp [design,a,a.mono h]
    · simp [design,a]
  | succ n ih =>
    rw [design,design]
    have sub : low n F ⊆ low n G := filter_subset_filter _ h
    refine stack_mono _ _ (ih sub) (ih ?_)
    intro s hs
    exact mem_filter.mpr ⟨sub (mem_filter.mp hs).1,h (mem_filter.mp hs).2⟩

theorem design_range (p n : ℕ) (F : Family) : design p n F ⊆ range (p^n) := by
  cases n with
  | zero => rw [design]; split <;> simp
  | succ n => rw [design,pow_succ]; exact filter_subset _ _

theorem Closed.attain (p : ℕ) [Fact (Nat.Prime p)] (f : Closed n F) :
    profile p n (design p n F) = F ∧ (design p n F).card = weight p n F := by
  induction n generalizing F with
  | zero =>
    by_cases h : F.Nonempty
    · obtain ⟨s,hs⟩ := h
      have e (t) (ht : t ∈ F) : t = ∅ := by
        have hsub := f.bound ht
        simpa using hsub
      have m : F = {∅} := Subset.antisymm (fun t ht => mem_singleton.mpr (e t ht))
        (singleton_subset_iff.mpr ((e s hs) ▸ hs))
      simp [m, design, profile, weight]
    · simp [not_nonempty_iff_eq_empty.mp h, design, profile, weight]
  | succ n ih =>
    let U := low n F
    let V := high n F
    have u : Closed n U := by
      constructor
      · intro s hs x hx
        have h := mem_filter.mp hs
        exact mem_range.mpr (lt_of_le_of_ne (Nat.le_of_lt_succ (mem_range.mp (f.bound h.1 hx)))
          (by rintro rfl; exact h.2 hx))
      · intro s hs t ht
        obtain ⟨h,k⟩ := mem_filter.mp hs
        exact mem_filter.mpr ⟨f.down h ht, fun e => k (ht e)⟩
    have v : Closed n V := by
      constructor
      · exact fun _ hs => u.bound (mem_filter.mp hs).1
      · intro s hs t ht
        obtain ⟨h,k⟩ := mem_filter.mp hs
        exact mem_filter.mpr ⟨u.down h ht, f.down k (insert_subset_insert n ht)⟩
    have decomp : joinAt n U V = F := by
      ext s
      constructor
      · intro h
        rcases join_mem h with h | ⟨t,k,rfl⟩
        · exact (mem_filter.mp h).1
        · exact (mem_filter.mp k).2
      · intro h
        by_cases hn : n ∈ s
        · have a : s.erase n ∈ U :=
            mem_filter.mpr ⟨f.down h (erase_subset _ _), notMem_erase _ _⟩
          have b : s.erase n ∈ V := mem_filter.mpr ⟨a, by rwa [insert_erase hn]⟩
          simpa only [insert_erase hn] using join_last (F:=U) n b
        · exact join_first n (mem_filter.mpr ⟨h,hn⟩)
    have l := design_range p n U
    have r : design p n V ⊆ design p n U := design_mono _ _ (filter_subset _ _)
    obtain ⟨a,b⟩ := ih u
    obtain ⟨c,d⟩ := ih v
    rw [design, profile, stack_base l, stack_full l r, a, c, stack_card l r,b,d]
    exact ⟨decomp, by simpa only [decomp] using (weight_join p u v).symm⟩

/-- A cover by a mask in each of two lower families guarantees a complementary
pair can be selected, provided the masks are large enough. -/
theorem masks_of_cover (f : Closed (d+e) F) (g : Closed (d+e) G)
    (a : S ∈ F) (b : T ∈ G) (u : d ≤ S.card) (v : e ≤ T.card)
    (c : range (d+e) ⊆ S ∪ T) : Masks d e F G := by
  have w : range (d+e) \ T ⊆ S := by
    intro x hx
    obtain ⟨l,r⟩ := mem_sdiff.mp hx
    exact (mem_union.mp (c l)).resolve_right r
  have j : (range (d+e) \ T).card ≤ d := by
    rw [card_sdiff_of_subset (g.bound b),card_range]
    omega
  obtain ⟨U,q,t,k⟩ := exists_subsuperset_card_eq w j u
  have z : range (d+e) \ U ⊆ T := by
    intro x hx
    obtain ⟨l,r⟩ := mem_sdiff.mp hx
    exact by_contradiction fun h => r (q (mem_sdiff.mpr ⟨l,h⟩))
  exact ⟨U,f.down a t,_,g.down b z,k,by
      rw [card_sdiff_of_subset (t.trans (f.bound a)),card_range,k]; omega,
    disjoint_left.mpr fun _ hu ht => (mem_sdiff.mp ht).2 hu⟩

def plain (n : ℕ) (S : Finset ℕ) : Finset (Fin n) :=
  univ.filter (fun x : Fin n => x.val ∈ S)

theorem plain_left (a : S ⊆ range n) : (plain n S).image Fin.val = S := by
  ext x
  simp only [plain, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨y,h,rfl⟩; exact h
  · exact fun h => ⟨⟨x,mem_range.mp (a h)⟩,h,rfl⟩

def layer (F : Family) (j : ℕ) := F.filter (fun s => s.card = j)

theorem layer_bound (f : Closed n F) (j : ℕ) :
    (layer F j).card ≤ n.choose j := by
  have h : layer F j ⊆ powersetCard j (range n) := by
    intro s hs
    obtain ⟨m,l⟩ := mem_filter.mp hs
    exact mem_powersetCard.mpr ⟨f.bound m,l⟩
  simpa only [card_powersetCard,card_range] using card_le_card h

theorem weight_layers (p : ℕ) (f : Closed n F) :
    weight p n F = ∑ j ∈ range (n+1), (layer F j).card * (p-1)^(n-j) := by
  have w : ∀ s ∈ F, s.card ∈ range (n+1) := by
    intro s hs
    exact mem_range.mpr (Nat.lt_succ_iff.mpr (by simpa using card_le_card (f.bound hs)))
  rw [weight, ← sum_fiberwise_of_maps_to (g:=Finset.card) w]
  apply sum_congr rfl
  intro j _
  rw [← smul_eq_mul,← sum_const]
  exact sum_congr rfl fun s hs => by rw [(mem_filter.mp hs).2]

theorem UniqueSums.iff_counts (c : A.card * B.card = p^n) :
    UniqueSums p n A B ↔ ∀ t < p^n,
      ((A ×ˢ B).filter (fun z => (z.1+z.2) % p^n = t)).card = 1 := by
  constructor
  · intro h t ht
    have m := mem_range.mpr ht
    rw [← h.covers c] at m
    obtain ⟨p,hp,e⟩ := mem_image.mp m
    apply card_eq_one_iff_existsUnique.mpr
    refine ⟨p,mem_filter.mpr ⟨hp,e⟩,?_⟩
    intro q hq
    obtain ⟨hq,f⟩ := mem_filter.mp hq
    exact h hq hp (f.trans e.symm)
  · intro u z hp q hq he
    have a := card_eq_one_iff_existsUnique.mp
      (u ((z.1+z.2) % p^n) (Nat.mod_lt _ (pow_pos (posP p) _)))
    exact a.unique (mem_filter.mpr ⟨hp,rfl⟩) (mem_filter.mpr ⟨hq,he.symm⟩)

/-- Two prescribed alphabets, with arbitrary complementary numbers of free bits. -/
def Fits (p d e : ℕ) (X Y : Finset ℕ) : Prop :=
  ∃ A B : Finset ℕ, A ⊆ X ∧ B ⊆ Y ∧ A.card = p^d ∧ B.card = p^e ∧
    ∀ t < p^(d+e), ((A ×ˢ B).filter (fun z => (z.1+z.2) % p^(d+e) = t)).card = 1

theorem fits_pair : Fits p d e X Y ↔ Pair p (d+e) d e X Y := by
  constructor
  · rintro ⟨A,B,h,g,a,b,s⟩
    exact ⟨A,B,h,g,a,b,(UniqueSums.iff_counts (by rw [a,b,pow_add])).mpr s⟩
  · rintro ⟨A,B,h,g,a,b,s⟩
    exact ⟨A,B,h,g,a,b,(UniqueSums.iff_counts (by rw [a,b,pow_add])).mp s⟩

theorem fits_iff (a : X ⊆ range (p^(d+e))) (b : Y ⊆ range (p^(d+e))) :
    Fits p d e X Y ↔ Masks d e (profile p (d+e) X) (profile p (d+e) Y) :=
  fits_pair.trans (pair_iff rfl a b)

def trunk (n k : ℕ) : Family := (range n).powerset.filter (fun s => s.card < k)

theorem trunk_closed (n k : ℕ) : Closed n (trunk n k) := by
  constructor
  · intro s hs
    exact mem_powerset.mp (mem_filter.mp hs).1
  · intro s hs t ht
    obtain ⟨m,u⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨mem_powerset.mpr (ht.trans (mem_powerset.mp m)),
      lt_of_le_of_lt (card_le_card ht) u⟩

theorem weight_trunk (p n k : ℕ) :
    weight p n (trunk n k) = ∑ j ∈ range k, n.choose j * (p-1)^(n-j) := by
  have w : ∀ s ∈ trunk n k, s.card ∈ range k :=
    fun _ h => mem_range.mpr (mem_filter.mp h).2
  rw [weight,← sum_fiberwise_of_maps_to (g:=Finset.card) w]
  refine sum_congr rfl (fun j hj => ?_)
  have t : (trunk n k).filter (fun s => s.card=j) = powersetCard j (range n) := by
    ext s
    simp only [trunk,mem_filter,mem_powerset,mem_powersetCard]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,h.2.symm ▸ mem_range.mp hj⟩,h.2⟩⟩
  rw [t]
  calc
    _ = ∑ _s ∈ powersetCard j (range n), (p-1)^(n-j) :=
      sum_congr rfl fun s hs => by rw [(mem_powersetCard.mp hs).2]
    _ = _ := by rw [sum_const,smul_eq_mul,card_powersetCard,card_range]

theorem weight_all (n : ℕ) :
    weight p n (trunk n (n+1)) = p^n := by
  have hp := posP p
  have e := add_pow 1 (p-1) n
  rw [show 1+(p-1)=p by omega] at e
  rw [weight_trunk,e]
  exact sum_congr rfl fun j _ => by simp [mul_comm]

open Finset.Colex

/-- Trim the greatest elements of a colex block. -/
theorem truncate_block {C : Finset (Finset (Fin n))} (h : IsInitSeg C r) (hk : k ≤ C.card) :
    ∃ D ⊆ C, IsInitSeg D r ∧ D.card = k := by
  by_cases e : k=C.card
  · exact ⟨C,Subset.rfl,h,e.symm⟩
  have ne : C.Nonempty := card_pos.mp (by omega)
  obtain ⟨s,hs,t⟩ := exists_max_image C toColex ne
  have m : (C.erase s).card = C.card-1 := card_erase_of_mem hs
  have a : IsInitSeg (C.erase s) r := by
    refine ⟨fun _ hu => h.1 (mem_erase.mp hu).2,?_⟩
    intro x y hx hy
    have l := (mem_erase.mp hx).2
    refine mem_erase.mpr ⟨?_,h.2 l hy⟩
    rintro rfl
    exact (not_lt_of_ge (t x l)) hy.1
  obtain ⟨D,l,u,v⟩ := truncate_block a (by omega)
  exact ⟨D,l.trans (erase_subset ..),u,v⟩
termination_by C.card

theorem colex_block (hn : 0 < n) (a : k ≤ (n-1).choose r) :
    ∃ (C : Finset (Finset (Fin n))) (W : Finset (Fin n)),
      IsInitSeg C r ∧ C.card=k ∧ W.card=n-1 ∧ ∀ s ∈ C, s ⊆ W := by
  let z : Fin n := ⟨n-1,by omega⟩
  let W := univ.erase z
  have e : W.card = n-1 := by
    rw [show W=univ.erase z from rfl,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  have mw (b : Fin n) : b ∈ W ↔ b < z := by
    simp only [W,mem_erase,mem_univ,and_true,← Fin.val_ne_iff, Fin.lt_def,z]
    omega
  have init : IsInitSeg (powersetCard r W) r := by
    refine ⟨Set.sized_powersetCard _ _,?_⟩
    intro s t hs ht
    apply mem_powersetCard.mpr
    refine ⟨fun i hi => (mw i).mpr ?_,ht.2⟩
    exact Colex.forall_lt_mono ht.1.le
      (fun b hb => (mw b).mp ((mem_powersetCard.mp hs).1 hb)) i hi
  obtain ⟨C,h,j,l⟩ := truncate_block init (k:=k) (by rwa [card_powersetCard,e])
  exact ⟨C,W,j,l,e,fun _ hs => (mem_powersetCard.mp (h hs)).1⟩

theorem density_on_block {α : Type} [DecidableEq α] [Fintype α]
    {C : Finset (Finset α)} {W : Finset α} (sz : Set.Sized (r+1) (↑C : Set (Finset α)))
    (within : ∀ s ∈ C, s ⊆ W) :
    C.card * (r+1) ≤ C.shadow.card * (W.card-r) := by
  refine card_mul_le_card_mul' (fun s t => s ⊆ t) ?_ ?_
  · intro s hs
    rw [← sz hs, ← card_image_of_injOn s.erase_injOn]
    apply card_le_card
    rw [image_subset_iff]
    intro i hi
    exact (mem_bipartiteBelow _).mpr ⟨erase_mem_shadow hs hi,erase_subset _ _⟩
  · intro s hs
    obtain ⟨a,ha,h⟩ := mem_shadow_iff_insert_mem.mp hs
    have sub := (subset_insert a s).trans (within _ h)
    have m : s.card=r := by
      have q := sz h
      rw [card_insert_of_notMem ha] at q
      omega
    have inj : Set.InjOn (fun x => insert x s) (↑(W \ s) : Set α) :=
      (insert_inj_on' s).mono (fun _ hx => mem_compl.mpr (mem_sdiff.mp hx).2)
    rw [← m,←card_sdiff_of_subset sub, ← card_image_of_injOn inj]
    apply card_le_card
    intro t ht
    obtain ⟨ht,u⟩ := (mem_bipartiteAbove _).mp ht
    obtain ⟨b,hb,rfl⟩ := exists_eq_insert_iff.mpr ⟨u,by rw [m,sz ht]⟩
    exact mem_image_of_mem _ (mem_sdiff.mpr ⟨within _ ht (mem_insert_self ..),hb⟩)

theorem kk_density {C : Finset (Finset (Fin n))} (hn : 0 < n)
    (sz : Set.Sized (r+1) (↑C : Set (Finset (Fin n)))) (b : C.card ≤ (n-1).choose (r+1)) :
    C.card * (r+1) ≤ C.shadow.card * (n-1-r) := by
  obtain ⟨D,W,h,t,w,f⟩ := colex_block hn b
  have m := density_on_block h.1 f
  rw [t,w] at m
  exact m.trans (Nat.mul_le_mul_right _ (kruskal_katona sz t.le h))

theorem layer_density (f : Closed n F) (m : k ≤ (layer F (r+1)).card) (b : k ≤ (n-1).choose (r+1))
    (hn : 0 < n) :
    k * (r+1) ≤ (layer F r).card * (n-1-r) := by
  let C := (layer F (r+1)).image (plain n)
  let val : Finset (Fin n) → Finset ℕ := fun s => s.image Fin.val
  have ce : C.card = (layer F (r+1)).card := by
    apply card_image_of_injOn
    intro s hs t ht e
    rw [← plain_left (f.bound (mem_filter.mp hs).1),
      ← plain_left (f.bound (mem_filter.mp ht).1),e]
  have sz : Set.Sized (r+1) (↑C : Set (Finset (Fin n))) := by
    intro s hs
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
    obtain ⟨m,z⟩ := mem_filter.mp ht
    rw [← card_image_of_injective (plain n t) Fin.val_injective, plain_left (f.bound m),z]
  have u : C.shadow.card ≤ (layer F r).card := by
    apply card_le_card_of_injOn val
    · intro s hs
      obtain ⟨a,ha,h⟩ := mem_shadow_iff_insert_mem.mp hs
      have k := sz h
      rw [card_insert_of_notMem ha] at k
      obtain ⟨t,ht,e⟩ := mem_image.mp h
      have v := (mem_filter.mp ht).1
      refine mem_filter.mpr ⟨f.down v ?_,?_⟩
      · rw [← plain_left (f.bound v),e]
        exact image_subset_image (subset_insert ..)
      · rw [show val s = s.image Fin.val from rfl,card_image_of_injective _ Fin.val_injective]
        omega
    · intro s _ t _ e
      exact image_injective Fin.val_injective e
  obtain ⟨D,h,t⟩ := exists_subset_card_eq (m.trans_eq ce.symm)
  have mh : D.shadow ⊆ C.shadow := by
    intro s hs
    obtain ⟨a,ha,h'⟩ := mem_shadow_iff_insert_mem.mp hs
    exact mem_shadow_iff_insert_mem.mpr ⟨a,ha,h h'⟩
  have w := kk_density hn (C:=D) (r:=r) (fun _ hs => sz (h hs)) (t.trans_le b)
  rw [t] at w
  exact w.trans (Nat.mul_le_mul_right _ ((card_le_card mh).trans u))

theorem layer_ratio (f : Closed n F) (b : (layer F i).card ≤ (n-1).choose i)
    (hi : i < n) (u : j ≤ i) :
    (layer F i).card * (n-1).choose j ≤ (layer F j).card * (n-1).choose i := by
  induction u using Nat.decreasingInduction with
  | self => exact le_rfl
  | of_succ j u ih =>
    let a := min (layer F (j+1)).card ((n-1).choose (j+1))
    have l : (layer F i).card * (n-1).choose (j+1) ≤ a * (n-1).choose i := by
      unfold a
      rcases le_total (layer F (j+1)).card ((n-1).choose (j+1)) with e|e
      · rwa [min_eq_left e]
      · rw [min_eq_right e]
        exact (Nat.mul_le_mul_right _ b).trans_eq (mul_comm ..)
    have w := layer_density f (min_le_left _ _) (min_le_right _ _) (show 0 < n by omega) (r:=j)
    apply Nat.le_of_mul_le_mul_right _ (show 0 < n-1-j by omega)
    calc
      _ = (layer F i).card * (n-1).choose (j+1) * (j+1) := by
        rw [mul_assoc,mul_assoc, Nat.choose_succ_right_eq]
      _ ≤ a * (n-1).choose i * (j+1) := Nat.mul_le_mul_right _ l
      _ = a * (j+1) * (n-1).choose i := by ring
      _ ≤ (layer F j).card * (n-1-j) * (n-1).choose i := Nat.mul_le_mul_right _ w
      _ = _ := by ring

theorem high_bound (f : Closed (d+e) F) (u : ¬ Masks d e F F) (le : d ≤ e)
    (hj : e ≤ j) (lt : j < d+e) :
    (layer F j).card ≤ (d+e-1).choose j := by
  let n := d+e
  let c : Finset ℕ → Finset (Fin n) := fun s => (plain n s)ᶜ
  have inj : Set.InjOn c (↑(layer F j)) := by
    intro s hs t ht e
    have eq : plain n s = plain n t := compl_injective e
    rw [← plain_left (f.bound (mem_filter.mp hs).1), ← plain_left (f.bound (mem_filter.mp ht).1),eq]
  have inter : ((↑((layer F j).image c)) : Set (Finset (Fin n))).Intersecting := by
    intro s hs t ht dis
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hs
    obtain ⟨T,hT,rfl⟩ := mem_image.mp ht
    obtain ⟨m,p⟩ := mem_filter.mp hS
    obtain ⟨l,q⟩ := mem_filter.mp hT
    apply u
    refine masks_of_cover f f m l (by omega) (by omega) ?_
    intro x hx
    by_contra bad
    have w := not_or.mp (mt mem_union.mpr bad)
    let a : Fin n := ⟨x,mem_range.mp hx⟩
    have r : a ∈ c S := mem_compl.mpr fun h => w.1 (mem_filter.mp h).2
    have v : a ∈ c T := mem_compl.mpr fun h => w.2 (mem_filter.mp h).2
    exact disjoint_left.mp dis r v
  have sz : Set.Sized (n-j) (↑((layer F j).image c) : Set (Finset (Fin n))) := by
    intro s hs
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hs
    obtain ⟨m,p⟩ := mem_filter.mp hS
    have e : (plain n S).card = S.card := by
      rw [← card_image_of_injective (plain n S) Fin.val_injective, plain_left (f.bound m)]
    rw [show c S = (plain n S)ᶜ from rfl,card_compl,Fintype.card_fin,e,p]
  have b := erdos_ko_rado inter sz (by dsimp [n]; omega)
  rw [card_image_of_injOn inj,show n-j-1=n-1-j by omega,
    Nat.choose_symm (show j ≤ n-1 by dsimp [n]; omega)] at b
  exact b

def canopy (F : Family) (e : ℕ) : Family :=
  F.filter (fun s => ∃ t ∈ layer F e, s ⊆ t)

theorem canopy_closed (f : Closed n F) (e : ℕ) : Closed n (canopy F e) := by
  constructor
  · exact fun _ hs => f.bound (mem_filter.mp hs).1
  · intro s hs t ht
    obtain ⟨m,v,k,l⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨f.down m ht,v,k,ht.trans l⟩

theorem canopy_eq (F : Family) (e : ℕ) : layer (canopy F e) e = layer F e := by
  ext s
  constructor
  · intro h
    obtain ⟨m,l⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨(mem_filter.mp m).1,l⟩
  · intro h
    obtain ⟨m,l⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨m,s,h,Subset.rfl⟩,l⟩

theorem complementary_layers (f : Closed (d+e) F) (u : ¬ Masks d e F F)
    (hj : d ≤ j) (lt : j ≤ e) :
    (layer F j).card + (layer (canopy F e) (d+e-j)).card ≤ (d+e).choose j := by
  let m := d+e
  let c := fun s => range m \ s
  let A := layer F j
  let B := layer (canopy F e) (m-j)
  have inj : Set.InjOn c (↑B : Set (Finset ℕ)) := by
    have eq (s) (hs : s ∈ B) : c (c s) = s := by
      ext x
      simp only [c,mem_sdiff]
      exact ⟨fun h => by_contradiction fun b => h.2 ⟨h.1,b⟩,
        fun b => ⟨(canopy_closed f e).bound (mem_filter.mp hs).1 b,fun t => t.2 b⟩⟩
    intro s h t k w
    exact (eq s h).symm.trans ((congrArg c w).trans (eq t k))
  have dis : Disjoint A (B.image c) := by
    rw [disjoint_left]
    intro s hs hc
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hc
    apply u
    obtain ⟨h,k⟩ := mem_filter.mp hs
    obtain ⟨_,v,hv,sub⟩ := mem_filter.mp (mem_filter.mp ht).1
    obtain ⟨g,l⟩ := mem_filter.mp hv
    refine masks_of_cover f f h g (by omega) l.ge ?_
    intro x hx
    by_cases b : x ∈ t
    · exact mem_union.mpr (.inr (sub b))
    · exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨hx,b⟩))
  have a : A ∪ B.image c ⊆ powersetCard j (range m) := by
    intro s hs
    rcases mem_union.mp hs with h | h
    · exact mem_powersetCard.mpr ⟨f.bound (mem_filter.mp h).1,(mem_filter.mp h).2⟩
    · obtain ⟨t,ht,rfl⟩ := mem_image.mp h
      obtain ⟨h,k⟩ := mem_filter.mp ht
      refine mem_powersetCard.mpr ⟨sdiff_subset,?_⟩
      unfold c m
      rw [card_sdiff_of_subset ((canopy_closed f e).bound h),card_range,k]
      dsimp [m]; omega
  have w := card_le_card a
  rw [card_union_of_disjoint dis,card_image_of_injOn inj,card_powersetCard,card_range] at w
  exact w

/-- The union of the low layers with a Boolean subcube of codimension one. -/
def roof (m d : ℕ) : Family :=
  (range m).powerset.filter fun S => S.card < d ∨ S ⊆ range (m-1)

theorem roof_closed (m d : ℕ) : Closed m (roof m d) := by
  constructor
  · intro s hs
    exact mem_powerset.mp (mem_filter.mp hs).1
  · intro s hs t ht
    obtain ⟨h,a⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨mem_powerset.mpr (ht.trans (mem_powerset.mp h)),
      a.imp (lt_of_le_of_lt (card_le_card ht)) ht.trans⟩

theorem roof_layer (m d j : ℕ) :
    (layer (roof m d) j).card = if j < d then m.choose j else (m-1).choose j := by
  split
  · rename_i h
    have a : layer (roof m d) j = powersetCard j (range m) := by
      ext s
      simp only [layer,roof,mem_filter, mem_powerset, mem_powersetCard]
      exact ⟨fun t => ⟨t.1.1,t.2⟩,fun t => ⟨⟨t.1,.inl (t.2.symm ▸ h)⟩,t.2⟩⟩
    rw [a,card_powersetCard,card_range]
  · rename_i h
    have a : layer (roof m d) j = powersetCard j (range (m-1)) := by
      ext s
      simp only [layer,roof,mem_filter, mem_powerset, mem_powersetCard]
      exact ⟨fun t => ⟨t.1.2.resolve_left (by omega),t.2⟩,
        fun t => ⟨⟨t.1.trans (range_mono (by omega)),.inr t.1⟩,t.2⟩⟩
    rw [a,card_powersetCard,card_range]

theorem roof_bad (hd : 0 < d) (le : d ≤ e) :
    ¬ Masks d e (roof (d+e) d) (roof (d+e) d) := by
  rintro ⟨S,h,T,k,r,s,q⟩
  have sub : S ∪ T ⊆ range (d+e-1) :=
    union_subset ((mem_filter.mp h).2.resolve_left (by omega))
      ((mem_filter.mp k).2.resolve_left (by omega))
  have b := card_le_card sub
  rw [card_union_of_disjoint q,card_range] at b
  omega

theorem trunk_bad (n : ℕ) : ¬ Masks d e (trunk n e) (trunk n e) := by
  rintro ⟨S,_,T,k,_,l,_⟩
  have := (mem_filter.mp k).2
  omega

theorem trunk_layer (m e j : ℕ) :
    (layer (trunk m e) j).card = if j < e then m.choose j else 0 := by
  split
  · rename_i h
    have a : layer (trunk m e) j = powersetCard j (range m) := by
      ext s
      simp only [layer,trunk,mem_filter,mem_powerset,mem_powersetCard]
      exact ⟨fun t => ⟨t.1.1,t.2⟩,fun t => ⟨⟨t.1,t.2.symm ▸ h⟩,t.2⟩⟩
    rw [a,card_powersetCard,card_range]
  · rw [card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro s hs
    obtain ⟨a,k⟩ := mem_filter.mp hs
    have := (mem_filter.mp a).2
    omega

theorem interpolate_mid {x y a b r s t : ℕ} (l : a ≤ b)
    (m : x+y ≤ t) (z : a*s ≤ y*b) (w : r+s=t) :
    x*b ≤ t*(b-a) + r*a := by
  have h := Nat.mul_le_mul_right b m
  rw [add_mul] at h
  calc
    _ ≤ x*b + y*b - a*s := by omega
    _ ≤ t*b - a*s := Nat.sub_le_sub_right h _
    _ = _ := by
      apply Nat.sub_eq_of_eq_add
      rw [← w]
      calc
        _ = (r+s)*((b-a)+a) := by rw [Nat.sub_add_cancel l]
        _ = _ := by ring

theorem interpolate (f : Closed (d+e) F) (u : ¬ Masks d e F F)
    (hd : 0 < d) (le : d ≤ e) (j : ℕ) :
    (layer F j).card * (d+e-1).choose e ≤
      (layer (trunk (d+e) e) j).card * ((d+e-1).choose e - (layer F e).card) +
      (layer (roof (d+e) d) j).card * (layer F e).card := by
  have be := high_bound f u le (le_refl e) (by omega)
  rw [trunk_layer,roof_layer]
  by_cases a : j < d
  · rw [ite_eq_left (by omega),ite_eq_left a,←mul_add,Nat.sub_add_cancel be]
    exact Nat.mul_le_mul_right _ (layer_bound f j)
  rw [ite_eq_right a]
  split
  · rename_i b
    have r : (layer (canopy F e) e).card ≤ (d+e-1).choose e := by rwa [canopy_eq]
    have t := layer_ratio (canopy_closed f e) r (by omega) (show d+e-j ≤ e by omega)
    rw [canopy_eq] at t
    refine interpolate_mid be (complementary_layers f u (by omega) (by omega)) t ?_
    have w := Nat.choose_symm_of_eq_add (show d+e-1=(d+e-j)+(j-1) by omega)
    rw [w,add_comm]
    have s := Nat.choose_succ_succ (d+e-1) (j-1)
    rw [Nat.succ_eq_add_one,Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega),
      Nat.sub_add_cancel (by omega)] at s
    exact s.symm
  · rw [zero_mul,zero_add,mul_comm _ (layer F e).card]
    by_cases l : j < d+e
    · exact layer_ratio f (high_bound f u le (by omega) l) l (by omega)
    · have z : layer F j = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro s hs
        obtain ⟨a,r⟩ := mem_filter.mp hs
        have w : range (d+e) = s :=
          (eq_of_subset_of_card_le (f.bound a) (by rw [card_range]; omega)).symm
        exact u (masks_of_cover f f a a (by omega) (by omega) (w ▸ subset_union_left))
      rw [z,card_empty,zero_mul]
      exact Nat.zero_le _

/-- The layer estimates interpolate between two complete families, with one
common coefficient for all ranks. Therefore the same conclusion holds with
any nonnegative weighting of the ranks. -/
theorem compare_weight (p : ℕ) (f : Closed (d+e) F) (u : ¬ Masks d e F F)
    (hd : 0 < d) (le : d ≤ e) :
    weight p (d+e) F ≤ max (weight p (d+e) (trunk (d+e) e)) (weight p (d+e) (roof (d+e) d)) := by
  let a := (layer F e).card
  let b := (d+e-1).choose e
  let t := weight p (d+e) (trunk (d+e) e)
  let s := weight p (d+e) (roof (d+e) d)
  have l : a ≤ b := high_bound f u le (le_refl e) (by omega)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < b from Nat.choose_pos (by omega))
  calc
    _ ≤ t*(b-a) + s*a := by
      unfold s t
      rw [weight_layers p f,weight_layers p (trunk_closed ..),weight_layers p (roof_closed ..),
        sum_mul,sum_mul,sum_mul,← sum_add_distrib]
      refine sum_le_sum (fun j _ => ?_)
      have w := Nat.mul_le_mul_right ((p-1)^(d+e-j)) (interpolate f u hd le j)
      rw [add_mul] at w
      simpa only [a,b,mul_assoc,mul_left_comm,mul_comm] using w
    _ ≤ max t s*(b-a) + max t s*a := Nat.add_le_add
      (Nat.mul_le_mul_right _ (le_max_left ..)) (Nat.mul_le_mul_right _ (le_max_right ..))
    _ = _ := by rw [← mul_add, Nat.sub_add_cancel l]

theorem split_roof (a : n+1=d+e) :
    roof (d+e) d = joinAt n (trunk n (n+1)) (trunk n (d-1)) := by
  have eq : d+e-1 = n := by omega
  ext s
  rw [roof, mem_filter,mem_powerset,eq,← a,range_add_one]
  constructor
  · rintro ⟨b,h⟩
    by_cases r : n ∈ s
    · have c : s.card < d := h.resolve_right fun e => (lt_irrefl n) (mem_range.mp (e r))
      have hs : s.erase n ⊆ range n := by
        intro i hi
        obtain ⟨k,l⟩ := mem_erase.mp hi
        exact (mem_insert.mp (b l)).resolve_left k
      have sp : 0 < s.card := card_pos.mpr ⟨n,r⟩
      have z : s.erase n ∈ trunk n (d-1) :=
        mem_filter.mpr ⟨mem_powerset.mpr hs,by rw [card_erase_of_mem r]; omega⟩
      simpa only [insert_erase r] using join_last (F:=trunk n (n+1)) n z
    · have g : s ⊆ range n := by
        intro i hi
        exact (mem_insert.mp (b hi)).resolve_left (by rintro rfl; exact r hi)
      exact join_first n (mem_filter.mpr ⟨mem_powerset.mpr g,
        Nat.lt_succ_iff.mpr (by simpa using card_le_card g)⟩)
  · intro h
    rcases join_mem h with h | ⟨t,ht,rfl⟩
    · have hs := (trunk_closed ..).bound h
      exact ⟨hs.trans (subset_insert ..),.inr hs⟩
    · have ht' := (mem_filter.mp ht).2
      exact ⟨insert_subset_insert n ((trunk_closed ..).bound ht),.inl (by
        rw [card_insert_of_notMem ((trunk_closed ..).omit ht)]; omega)⟩

def extremum (p d e : ℕ) :=
  max (∑ j ∈ range e, (d+e).choose j * (p-1)^(d+e-j))
    (p^(d+e-1) * (p-1) + ∑ j ∈ range (d-1), (d+e-1).choose j * (p-1)^(d+e-1-j))

theorem roof_weight (hd : 0 < d) (e : ℕ) :
    weight p (d+e) (roof (d+e) d) =
    p^(d+e-1) * (p-1) + ∑ j ∈ range (d-1), (d+e-1).choose j * (p-1)^(d+e-1-j) := by
  have b := split_roof (n:=d+e-1) (d:=d) (e:=e) (by omega)
  have w := weight_join p (trunk_closed (d+e-1) (d+e-1+1)) (trunk_closed (d+e-1) (d-1))
  rw [← b,weight_all,weight_trunk] at w
  rw [show d+e-1+1=d+e by omega] at w
  exact w

/-- Exact maximum over all prescribed hosts lacking summands of the given sizes. -/
theorem exact_host (p : ℕ) [Fact (Nat.Prime p)] (hd : 0 < d) (le : d ≤ e) :
    (∀ X ⊆ range (p^(d+e)), extremum p d e < X.card → Fits p d e X X) ∧
    ∃ X ⊆ range (p^(d+e)), X.card = extremum p d e ∧ ¬ Fits p d e X X := by
  have b : extremum p d e =
      max (weight p (d+e) (trunk (d+e) e)) (weight p (d+e) (roof (d+e) d)) := by
    rw [extremum,weight_trunk,roof_weight hd]
  constructor
  · intro X hx h
    by_contra bad
    have w := compare_weight p (profile_closed ..) (mt (fits_iff hx hx).mpr bad) hd le
    rw [← b] at w
    exact (not_le.mpr h) ((profile_capacity hx).trans w)
  · have mk {F : Family} (f : Closed (d+e) F) (u : ¬ Masks d e F F) :
        ∃ X ⊆ range (p^(d+e)), X.card = weight p (d+e) F ∧ ¬ Fits p d e X X := by
      have a := design_range p (d+e) F
      obtain ⟨z,v⟩ := f.attain p
      refine ⟨_,a,v,?_⟩
      rwa [fits_iff a a,z]
    rw [b]
    rcases le_total (weight p (d+e) (trunk (d+e) e)) (weight p (d+e) (roof (d+e) d)) with h|h
    · rw [max_eq_right h]
      exact mk (roof_closed ..) (roof_bad hd le)
    · rw [max_eq_left h]
      exact mk (trunk_closed ..) (trunk_bad _)

end PrimeTiles

theorem Conjectures.PaperProblems.PrimePowerTilingThreshold : (by
  classical
  exact ∀ p d e : ℕ, p.Prime → 1 ≤ d → d ≤ e →
    let n := d + e
    let fits (X : Finset ℕ) := ∃ A B : Finset ℕ,
      A ⊆ X ∧ B ⊆ X ∧ A.card = p^d ∧ B.card = p^e ∧
        ∀ t < p^n, ((A ×ˢ B).filter (fun z => (z.1 + z.2) % p^n = t)).card = 1
    IsGreatest {r : ℕ | ∃ X ⊆ Finset.range (p^n), X.card = r ∧ ¬ fits X}
      (max (∑ j ∈ Finset.range e, n.choose j * (p-1)^(n-j))
        (p^(n-1) * (p-1) + ∑ j ∈ Finset.range (d-1), (n-1).choose j * (p-1)^(n-1-j)))) := by
  intro p d e hp hd he
  let : Fact (Nat.Prime p) := ⟨hp⟩
  obtain ⟨upper, lower⟩ := PrimeTiles.exact_host p hd he
  refine ⟨lower, ?_⟩
  rintro r ⟨X, hX, rfl, hbad⟩
  exact le_of_not_gt fun h => hbad (upper X hX h)
