import Conjectures.TriangleLogSaving.Hd01.Weights
import Mathlib.Algebra.BigOperators.Fin
import Conjectures.TriangleLogSaving.Hd01.Admissible
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Conjectures.TriangleLogSaving.Hd01.LabelCounts

-- ArFibre
section
open Finset Real
noncomputable section
namespace HD01.Ar
open FourSieve

def density (a : ℝ) := (a / 2) / (10 * C) / 48

theorem density_pos {a : ℝ} (ha : 0 < a) : 0 < density a := by
  have : 0 < C := zero_lt_one.trans_le one_le_C
  unfold density
  positivity

/-- Choose one fibre using the same sieve weight that appears in the upper bound. -/
theorem pick_fibre {X : Type*} {Y N : ℕ} {a : ℝ} (ha : 0 < a)
    (hN : 0 < N) (S : Finset X) (f : X → ℕ)
    (hf : ∀ x ∈ S, f x ∈ Icc 1 (10*N))
    (hs : (a/2)*(N:ℝ)^2 ≤ (S.card:ℝ)*(log Y)^2) :
    ∃ m ∈ Icc 1 (10*N), (a/2)/(10*C) * W m * (N:ℝ) ≤
      ((S.filter fun x => f x = m).card:ℝ) * (log Y)^2 := by
  let I := Icc 1 (10*N)
  let T := fun m => S.filter fun x => f x = m
  have hI : I.Nonempty := ⟨1,mem_Icc.mpr ⟨le_rfl,show 0 < 10*N by positivity⟩⟩
  have hc : 0 < C := zero_lt_one.trans_le one_le_C
  have hw : ∑ m ∈ I, W m ≤ C * (10*(N:ℝ)) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using sum_W (10*N)
  have he : S.card = ∑ m ∈ I, (T m).card := card_eq_sum_card_fiberwise hf
  by_contra! hn
  apply (lt_irrefl ((a/2)*(N:ℝ)^2))
  calc
    _ ≤ (S.card:ℝ) * (log Y)^2 := hs
    _ = ∑ m ∈ I, ((T m).card:ℝ)*(log Y)^2 := by rw [he,Nat.cast_sum,sum_mul]
    _ < ∑ m ∈ I, (a/2)/(10*C) * W m * (N:ℝ) := sum_lt_sum_of_nonempty hI hn
    _ = (a/2)/(10*C) * (∑ m ∈ I, W m) * (N:ℝ) := by rw [← sum_mul,← mul_sum]
    _ ≤ (a/2)/(10*C) * (C * (10*(N:ℝ))) * (N:ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by positivity)) (by positivity)
    _ = _ := by field_simp

theorem retain_size {Y m n N : ℕ} {a : ℝ}
    (h : (a/2)/(10*C) * W m * (Y:ℝ)^2000 ≤ (N:ℝ) * (log Y)^2)
    (hN : N ≤ n * 48) :
    density a * W m * (Y:ℝ)^2000 ≤ (n:ℝ) * (log Y)^2 := by
  have hn : (N:ℝ) ≤ n*48 := by exact_mod_cast hN
  have hh := h.trans (mul_le_mul_of_nonneg_right hn (sq_nonneg _))
  unfold density
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by norm_num)]
  exact hh.trans_eq (by ring)

theorem forget_weight {Y m n : ℕ} {c : ℝ} (hc : 0 < c)
    (h : c * W m * (Y:ℝ)^2000 ≤ (n:ℝ) * (log Y)^2) :
    c * (Y:ℝ)^2000 ≤ (n:ℝ) * (log Y)^2 :=
  (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc.le (one_le_W m))
    (by positivity : 0 ≤ (Y:ℝ)^2000)).trans h

end HD01.Ar
end
end

-- ArPack
section
open Finset
namespace HD01.Ar

variable {X E : Type*}

/-- A maximal family using disjoint sets of edges. Each member of the full
    family can be assigned to a selected member and two of the four positions. -/
theorem packing (S : Finset X) (f : X → Fin 4 → E)
    (hf : ∀ x ∈ S, ∀ y ∈ S, ∀ i, f x i = f y i → x = y) :
    ∃ T ⊆ S, S.card ≤ T.card * 16 ∧
      ∀ x ∈ T, ∀ y ∈ T, ∀ i j, f x i = f y j → x = y := by
  classical
  let P := fun T : Finset X => ∀ x ∈ T, ∀ y ∈ T, ∀ i j, f x i = f y j → x = y
  have hne : (S.powerset.filter P).Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),fun _ h => (notMem_empty _ h).elim⟩⟩
  obtain ⟨T,ht,hm⟩ := exists_max_image _ card hne
  obtain ⟨hs, hp⟩ := mem_filter.mp ht
  have hsub := mem_powerset.mp hs
  refine ⟨T,hsub,?_,hp⟩
  have cover (x : X) : ∃ v : X × Fin 4 × Fin 4, x ∈ S →
      v.1 ∈ T ∧ f x v.2.1 = f v.1 v.2.2 := by
    by_cases hx : x ∈ S
    · by_cases hx' : x ∈ T
      · exact ⟨(x,0,0),fun _ => ⟨hx',rfl⟩⟩
      by_contra! h
      have ha (y : X) (hy : y ∈ T) (i j : Fin 4) : f x i ≠ f y j :=
        (h (y,i,j)).2 hy
      have hi : P (insert x T) := by
        intro y hy z hz i j he
        rcases mem_insert.mp hy with rfl|hy₁ <;> rcases mem_insert.mp hz with rfl|hz₁
        · rfl
        · exact (ha z hz₁ i j he).elim
        · exact (ha y hy₁ j i he.symm).elim
        · exact hp y hy₁ z hz₁ i j he
      have hh := hm (insert x T) (mem_filter.mpr
        ⟨mem_powerset.mpr (insert_subset hx hsub),hi⟩)
      rw [card_insert_of_notMem hx'] at hh
      omega
    exact ⟨(x,0,0),fun h => (hx h).elim⟩
  choose g hg using cover
  have hinj : Set.InjOn g (↑S : Set X) := by
    intro x hx y hy he
    have he' := (hg x hx).2
    rw [he] at he'
    exact hf x hx y hy _ (he'.trans (hg y hy).2.symm)
  have hcard : S.card ≤ (T ×ˢ (univ : Finset (Fin 4 × Fin 4))).card :=
    card_le_card_of_injOn g (fun x hx => mem_product.mpr ⟨(hg x hx).1,mem_univ _⟩) hinj
  simpa using hcard

private theorem once {b d t i k : ℕ} (ht : d < 2*t)
    (hk : k ≤ 2) (hik : i < k)
    (hi' : ¬ SW.Stable (b+i) d t) (hk' : ¬ SW.Stable (b+k) d t) : False := by
  simp only [SW.Stable, not_forall, not_le] at hi' hk'
  obtain ⟨j,ju,jl⟩ := hi'
  obtain ⟨l,lu,ll⟩ := hk'
  have h1 := Nat.mul_le_mul_right d (show b+i+1 ≤ b+k by omega)
  have h2 := Nat.mul_le_mul_right d (show b+k+1 ≤ b+i+3 by omega)
  have h3 : j < l := by
    by_contra! ge
    have h4 := Nat.mul_le_mul_right t ge
    omega
  have h4 := Nat.mul_le_mul_right t (show j+1 ≤ l by omega)
  rw [Nat.add_mul, Nat.one_mul] at h4
  rw [Nat.add_mul (b+i) 3 d] at h2
  omega

private theorem avoids (b d t : ℕ) (ht : d < 2*t) :
    ∃ a : ℕ, ∀ i : ℕ, i ≤ 2 → i ≠ a → SW.Stable (b+i) d t := by
  by_cases he : ∃ i : ℕ, i ≤ 2 ∧ ¬ SW.Stable (b+i) d t
  · obtain ⟨a,ha,h⟩ := he
    refine ⟨a,fun i hi hia => ?_⟩
    by_contra h'
    rcases lt_or_gt_of_ne hia with hi'|hi'
    · exact once ht ha hi' h' h
    · exact once ht hi hi' h h'
  exact ⟨3,fun i hi _ => by_contra fun h => he ⟨i,hi,h⟩⟩

theorem stable_pair (R d t s : ℕ) (ht : d < 2*t) (hs : d < 2*s) :
    ∃ i : ℕ, i < 3 ∧ SW.Stable (24*R+i) d t ∧ SW.Stable (24*R+i) d s := by
  obtain ⟨a,ha⟩ := avoids (24*R) d t ht
  obtain ⟨c,hc⟩ := avoids (24*R) d s hs
  have hex : ∃ i : ℕ, i ≤ 2 ∧ i ≠ a ∧ i ≠ c := by
    by_contra! h
    have h0 := h 0 (by decide)
    have h1 := h 1 (by decide)
    have h2 := h 2 (by decide)
    omega
  obtain ⟨i,hi,ia,ic⟩ := hex
  exact ⟨i,by omega,ha i hi ia,hc i hi ic⟩

theorem grid_family (S : Finset X) (R d : ℕ) (a b : X → ℕ)
    (hR : 5 ≤ R) (ha : ∀ x, d < 2*a x) (hb : ∀ x, d < 2*b x) :
    ∃ (w : ℕ) (T : Finset X), T ⊆ S ∧ 24*R ≤ w ∧ w+1 ≤ 25*R ∧
      S.card ≤ T.card * 3 ∧ ∀ x ∈ T, SW.Stable w d (a x) ∧ SW.Stable w d (b x) := by
  classical
  choose f hf hs using fun x => stable_pair R d (a x) (b x) (ha x) (hb x)
  let F := fun i => S.filter fun x => f x = i
  obtain ⟨i,hi,hm⟩ := exists_max_image (range 3) (fun i => (F i).card)
    ⟨0,mem_range.mpr (by decide)⟩
  have h := mem_range.mp hi
  refine ⟨24*R+i,F i,filter_subset _ _,by omega,by omega,?_,?_⟩
  · calc
      S.card = ∑ j ∈ range 3, (F j).card :=
        card_eq_sum_card_fiberwise fun x _ => mem_range.mpr (hf x)
      _ ≤ ∑ _j ∈ range 3, (F i).card := sum_le_sum hm
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_id, mul_comm]
  intro x hx
  rw [← (mem_filter.mp hx).2]
  exact hs x

end HD01.Ar
end

-- ArSelect
section
open Finset Real
noncomputable section
namespace HD01.Ar
open FourSieve

variable {X E : Type*} {Y R d : ℕ} {a : ℝ}

theorem ne_of_size {T : Finset X} {m k : ℕ} (ha : 0 < a) (hy : 0 < Y)
    (h : density a * W m * (Y:ℝ)^k ≤ (T.card:ℝ)*(log Y)^2) : T.Nonempty := by
  have hpos : 0 < density a * W m * (Y:ℝ)^k := by
    have hd := density_pos ha
    have hw := zero_lt_one.trans_le (one_le_W m)
    positivity
  by_contra hne
  rw [not_nonempty_iff_eq_empty.mp hne,card_empty,Nat.cast_zero,zero_mul] at h
  exact hpos.not_ge h

theorem select_family (S : Finset X) (mid row col : X → ℕ) (f : X → Fin 4 → E)
    (hY : 0 < Y) (hR : 5 ≤ R) (ha : 0 < a)
    (hm : ∀ x, mid x ∈ Icc 1 (10*Y^2000))
    (hr : ∀ x, d < 2*row x) (hc : ∀ x, d < 2*col x)
    (hf : ∀ x ∈ S, ∀ y ∈ S, mid x = mid y → ∀ i, f x i = f y i → x = y)
    (hs : (a/2)*(Y:ℝ)^4000 ≤ (S.card:ℝ)*(log Y)^2) :
    ∃ (m b : ℕ) (T : Finset X), T ⊆ S ∧ 0 < m ∧ 24*R ≤ b ∧ b+1 ≤ 25*R ∧
      T.Nonempty ∧ (∀ x ∈ T, mid x = m) ∧
      (∀ x ∈ T, SW.Stable b d (row x) ∧ SW.Stable b d (col x)) ∧
      (∀ x ∈ T, ∀ y ∈ T, ∀ i j, f x i = f y j → x = y) ∧
      density a * W m * (Y:ℝ)^2000 ≤ (T.card:ℝ)*(log Y)^2 := by
  classical
  have hs' : (a/2)*((Y^2000:ℕ):ℝ)^2 ≤ (S.card:ℝ)*(log Y)^2 := by
    rw [Nat.cast_pow,← pow_mul]
    exact hs
  obtain ⟨m,hm',hsize⟩ := pick_fibre ha (show 0 < Y^2000 by positivity) S mid
    (fun x _ => hm x) hs'
  rw [Nat.cast_pow] at hsize
  let U := S.filter fun x => mid x = m
  have hU (x : X) (hx : x ∈ U) : x ∈ S ∧ mid x = m := mem_filter.mp hx
  have hinj : ∀ x ∈ U, ∀ y ∈ U, ∀ i, f x i = f y i → x = y :=
    fun x hx y hy => hf x (hU x hx).1 y (hU y hy).1 ((hU x hx).2.trans (hU y hy).2.symm)
  obtain ⟨V,hV,hv,hf'⟩ := packing U f hinj
  obtain ⟨b,T,hT,hlo,hhi,ht,hstable⟩ := grid_family V R d row col hR hr hc
  have hN : U.card ≤ T.card * 48 := by omega
  have hmain := retain_size hsize hN
  have hne : T.Nonempty := ne_of_size ha hY hmain
  exact ⟨m,b,T,fun x hx => (hU x (hV (hT hx))).1,(mem_Icc.mp hm').1,hlo,hhi,hne,
    fun x hx => (hU x (hV (hT hx))).2,hstable,
    fun x hx y hy => hf' x (hT hx) y (hT hy),hmain⟩

theorem upper_card (S : Finset X) (p : X → ℕ × ℕ) (z m : ℕ)
    (hy : 10 ≤ Y) (hi : Set.InjOn p (↑S : Set X))
    (hm : ∀ x ∈ S, 3*(p x).1 + z*(p x).2 = m)
    (hv : ∀ x ∈ S, (p x).2 ∈ Icc 1 (10*Y^2000)) : S.card ≤ Y^2001 := by
  have hinj : Set.InjOn (fun x => (p x).2) (↑S : Set X) := by
    intro x hx y hy he
    change (p x).2 = (p y).2 at he
    have h := (hm x hx).trans (hm y hy).symm
    rw [he] at h
    exact hi hx hy (Prod.ext (Nat.eq_of_mul_eq_mul_left (by decide) (Nat.add_right_cancel h)) he)
  have hcard : S.card ≤ (Icc 1 (10*Y^2000)).card :=
    card_le_card_of_injOn (fun x => (p x).2) (fun x hx => hv x hx) hinj
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hcard
  exact hcard.trans ((Nat.mul_le_mul_right _ hy).trans_eq (by rw [mul_comm,← pow_succ]))

end HD01.Ar
end
end

-- ArFamily
section
open Finset Real
open scoped Classical
noncomputable section
namespace HD01.Ar
open FourSieve

variable {Y Z z d P R H b m : ℕ} {D : Finset ℕ} {c α ε : ℝ}

/-- The cleaning estimate needed on a single value of Y and D. -/
def Cleanable (Y H R : ℕ) (D : Finset ℕ) (a : ℝ) : Prop :=
  ∀ S : Finset (ℕ × ℕ),
    (∀ x ∈ S, 0 < x.1 ∧ x.1 ≤ 2*Y^2000 ∧ 0 < x.2 ∧ x.2 ≤ 2*Y^2000 ∧
      (∃ t ∈ D, t ∣ x.1) ∧ (∃ s ∈ D, s ∣ x.2)) →
    a*(Y:ℝ)^4000 ≤ (S.card:ℝ)*(log Y)^2 →
    ∃ T : Finset (ℕ × ℕ), T ⊆ S ∧
      (a/2)*(Y:ℝ)^4000 ≤ (T.card:ℝ)*(log Y)^2 ∧
      ∀ x ∈ T, Nat.gcd x.1 x.2 ≤ H ∧
        ∀ p : ℕ, p.Prime → R ≤ p → p ≤ 4*R → ¬p ∣ x.1 ∧ ¬p ∣ x.2

theorem clean_cells [Fact P.Prime] (s : Sample Y Z d P z D)
    (hc : Cleanable Y H R D (threshold / Z)) :
    ∃ S : Finset (Cell Y Z z D), Set.InjOn Cell.pt (↑S : Set (Cell Y Z z D)) ∧
      (∀ x ∈ S, x.Clean H R) ∧
      ((threshold / Z)/2)*(Y:ℝ)^4000 ≤ (S.card:ℝ)*(log Y)^2 := by
  obtain ⟨U,hi,hu⟩ := Cell.cells s
  have hU := card_image_of_injOn hi
  rw [← hU] at hu
  obtain ⟨T,ht,hs,hh⟩ := hc (U.image Cell.pt) (fun x hx => by
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    exact y.raw) hu
  obtain ⟨S,hS,rfl⟩ := Finset.subset_image_iff.mp ht
  have hi' := hi.mono (show (↑S : Set (Cell Y Z z D)) ⊆ ↑U from hS)
  rw [card_image_of_injOn hi'] at hs
  exact ⟨S,hi',fun _ hx => hh _ (mem_image_of_mem _ hx),hs⟩

theorem good_family (s : Scale Y Z d P) (hD : Thin Y d D)
    (hH : 1 ≤ H) (hh : H ≤ Y) (hR : 2*Z+10 ≤ R) (hc : 0 < c)
    (hn : (D.card:ℝ) ≤ 4*(d:ℝ)/log Y)
    (hlocal : ∀ t ∈ D, ((Grid.close D (ε*d) t).card:ℝ) ≤ (α^2/2)*(4*(d:ℝ)/log Y))
    (S : Finset (Cell Y Z z D)) (hne : S.Nonempty)
    (hi : Set.InjOn Cell.pt (↑S : Set (Cell Y Z z D))) (hclean : ∀ x ∈ S, x.Clean H R)
    (hm : 0 < m) (hmid : ∀ x ∈ S, x.mid = m) (hb : 24*R ≤ b) (hb' : b+1 ≤ 25*R)
    (hstable : ∀ x ∈ S, SW.Stable b d x.row ∧ SW.Stable b d x.col)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, ∀ i j, edge 1 x i = edge 1 y j → x = y)
    (hs : c * W m * (Y:ℝ)^2000 ≤ (S.card:ℝ)*(log Y)^2) :
    Good Y Z z R d b (3*(z+2)*m) D S (measure Y) α ε c (spread (FP.mainConstant Z H) c) := by
  obtain ⟨x₀,h₀⟩ := hne
  have hn₀ (x) (hx : x ∈ S) : x.n = 3*(z+2)*m := by rw [Cell.n_eq,hmid x hx]
  have hbds : Z*Y^2000 ≤ 3*(z+2)*m ∧ 3*(z+2)*m ≤ 75*Z*Y^2000 := by
    rw [← hn₀ x₀ h₀]
    exact x₀.fr.normal
  have h4 : 4 ∣ 3*(z+2)*m := by
    rw [← hn₀ x₀ h₀]
    exact x₀.fr.parity.2.2.2.2.2.2
  have pop : Population Y Z z H d m D S Cell.pt lab auxiliary c := by
    refine ⟨s.hy,s.hlog,s.z,x₀.fr.zlo,x₀.fr.zhi,hH,hm,hc,s.dpos,hD,hn,hs,hi,?_,
      fun x _ => cell_tracks s x⟩
    exact fun x hx => ⟨x.fr.ub.2.trans (Nat.mul_le_mul_right _ (by decide)),
      (hmid x hx).symm,(hclean x hx).1⟩
  refine ⟨s.ybig,s.hlog,s.dlow,hD,x₀.fr.zlo,x₀.fr.zhi,hbds.1,hbds.2,h4,hb,hb',hn₀,hstable,
    fun x hx => cell_avoid x hR (hclean x hx),?_,forget_weight hc hs,?_,⟨x₀,h₀⟩,?_,
    measure_nonneg s.hlog,pop.total,pop.triple,?_⟩
  · intro ℓ hl x hx y hy i j he
    have he' : edge 1 x i = edge 1 y j := by
      apply stretch_inj hl
      rw [stretch_edge,stretch_edge,he]
    have hxy := hsep x hx y hy i j he'
    subst y
    exact ⟨rfl,self_sep s x hh (hclean x hx) ℓ he⟩
  · exact upper_card S Cell.pt z m (le_trans (by decide) s.ybig) hi hmid
      (fun x _ => mem_Icc.mpr ⟨x.raw.2.2.1,
        x.raw.2.2.2.1.trans (Nat.mul_le_mul_right _ (by decide))⟩)
  · intro i
    exact label_cap S (lab i) (auxiliary i) (fun x => coord z x.pt i) s.hy hD s.dlow s.dup i
      (fun x hx => pop.tracks x hx i)
  · exact fun i hi t ht => pop.nearby i hi α ε t (hlocal t ht)

end HD01.Ar
end
end
