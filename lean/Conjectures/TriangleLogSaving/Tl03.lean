import Mathlib


/- Gauge normalization and a finite gluing argument for labelled triangles. -/
namespace TLocal
noncomputable section
open scoped Classical ComplexConjugate
open Finset
abbrev Lab := ℕ → ℕ → ℕ → ℝ
abbrev Mat := ℕ → ℕ → ℂ
abbrev VSet := Finset ℕ
def col (c : Lab) (i j : ℕ) := c 0 (min i j) (max i j)
def tone (c : Lab) (i j : ℕ) := |col c i j|
lemma sym (c : Lab) (i j : ℕ) : tone c i j = tone c j i := by
  unfold tone col
  rw [min_comm, max_comm]
def tv (Z : Mat) (i j h : ℕ) := (Z i j * Z j h * Z h i).re
structure Good (c : Lab) (S : VSet) (Z : Mat) : Prop where
  rev : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Z j i = conj (Z i j)
  unit : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ‖Z i j‖ = 1
  val : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (Z i j).re = col c i j
  tri : ∀ i ∈ S, ∀ j ∈ S, ∀ h ∈ S, i < j → j < h → tv Z i j h = c i j h
variable {c : Lab} {S T B V : VSet} {Z W : Mat} {i j h a k : ℕ}

lemma Good.sub (g : Good c S Z) (s : T ⊆ S) : Good c T Z where
  rev i hi j hj := g.rev i (s hi) j (s hj)
  unit i hi j hj := g.unit i (s hi) j (s hj)
  val i hi j hj := g.val i (s hi) j (s hj)
  tri i hi j hj t ht := g.tri i (s hi) j (s hj) t (s ht)

def flip (Z : Mat) : Mat := fun i j => conj (Z i j)
lemma Good.fl (g : Good c S Z) : Good c S (flip Z) where
  rev i hi j hj e := by simp only [flip, g.rev i hi j hj e]
  unit i hi j hj e := by simp only [flip, Complex.norm_conj, g.unit i hi j hj e]
  val i hi j hj e := by simp only [flip, Complex.conj_re, g.val i hi j hj e]
  tri i hi j hj t ht d e := by
    rw [← g.tri i hi j hj t ht d e]
    unfold tv flip
    rw [← map_mul, ← map_mul, Complex.conj_re]

lemma unitChoice {z w : ℂ} (u : ‖z‖ = 1) (v : ‖w‖ = 1) (e : z.re = w.re) :
    z = w ∨ z = conj w := by
  have g : Complex.normSq z = Complex.normSq w := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, u, v]
  rw [Complex.normSq_apply, Complex.normSq_apply, e] at g
  have t : z.im^2 = w.im^2 := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp t with b|b
  · exact .inl (Complex.ext e b)
  · exact .inr (Complex.ext e b)

lemma unitReal {z w : ℂ} (u : ‖z‖ = 1) (v : ‖w‖ = 1)
    (e : conj (z*w) = z*w) : |z.re| = |w.re| := by
  have h := congrArg Complex.im e
  simp only [Complex.conj_im, Complex.mul_im] at h
  have h₁ : z.re*z.re + z.im*z.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, u, one_pow]
  have h₂ : w.re*w.re + w.im*w.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, v, one_pow]
  have h₃ : z.re*w.im = -(z.im*w.re) := by linarith
  apply sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _) |>.mp
  rw [sq_abs, sq_abs]
  linear_combination (w.re^2) * h₁ - (z.re^2) * h₂ +
    (z.re*w.im-z.im*w.re) * h₃

lemma oddOne {x y z w : ℂ} (ux : ‖x‖ = 1) (uy : ‖y‖ = 1)
    (uz : ‖z‖ = 1) (uw : ‖w‖ = 1) (ex : x.re = w.re)
    (ne : x ≠ w) (eq : (x*y*z).re = (w*y*z).re) :
    |y.re| = |z.re| := by
  have h := (unitChoice ux uw ex).resolve_left ne
  rw [mul_assoc, mul_assoc w] at eq
  have g := unitChoice (z := x*(y*z)) (w := w*(y*z))
    (by simp [ux, uy, uz]) (by simp [uw, uy, uz]) eq
  have xn : x ≠ 0 := norm_ne_zero_iff.mp (by rw [ux]; norm_num)
  rcases g with g|g
  · have yz : y*z ≠ 0 := norm_ne_zero_iff.mp (by simp [uy, uz])
    exact (ne (mul_right_cancel₀ yz g)).elim
  · rw [map_mul, ← h] at g
    exact unitReal uy uz (mul_left_cancel₀ xn g).symm

lemma cycle (Z : Mat) (i j t : ℕ) : tv Z i j t = tv Z j t i := by
  unfold tv
  congr 1
  ring
lemma Good.swap (g : Good c S Z) (hi : i ∈ S) (hj : j ∈ S) (ht : h ∈ S)
    (d : i ≠ j) (e : j ≠ h) (f : h ≠ i) :
    tv Z i j h = tv Z j i h := by
  unfold tv
  rw [g.rev i hi j hj d, g.rev h ht i hi f, g.rev j hj h ht e]
  rw [← map_mul, ← map_mul, Complex.conj_re, mul_right_comm]
lemma Good.same (g : Good c S Z) (w : Good c S W) (hi : i ∈ S)
    (hj : j ∈ S) (ht : h ∈ S) (d : i ≠ j) (e : j ≠ h) (f : h ≠ i) :
    tv Z i j h = tv W i j h := by
  have sorted : ∀ a ∈ S, ∀ b ∈ S, ∀ t ∈ S, a < b → b < t → tv Z a b t = tv W a b t :=
    fun a ha b hb t hu x y => (g.tri a ha b hb t hu x y).trans (w.tri a ha b hb t hu x y).symm
  have cs (z : Mat) := cycle z i j h
  have cs' (z : Mat) := cycle z j h i
  have ds (z : Mat) := cycle z j i h
  have ds' (z : Mat) := cycle z i h j
  have u := g.swap hi hj ht d e f
  have v := w.swap hi hj ht d e f
  have a₁ := sorted i hi j hj h ht
  have a₂ := sorted j hj h ht i hi
  have a₃ := sorted h ht i hi j hj
  have b₁ := sorted j hj i hi h ht
  have b₂ := sorted i hi h ht j hj
  have b₃ := sorted h ht j hj i hi
  have c₁ := cs Z
  have c₂ := cs W
  have c₃ := cs' Z
  have c₄ := cs' W
  have d₁ := ds Z
  have d₂ := ds W
  have d₃ := ds' Z
  have d₄ := ds' W
  grind only


def Bin (c : Lab) (V : VSet) (i : ℕ) (b : ℝ) :=
  (V.erase i).filter fun j => tone c i j = b
structure Data (c : Lab) (V : VSet) (k : ℕ) : Prop where
  bound : ∀ i ∈ V, ∀ j ∈ V, i ≠ j → tone c i j < 1
  mult : ∀ i ∈ V, ∀ b, (Bin c V i b).card ≤ k
lemma memBin {b : ℝ} (hj : j ∈ V) (e : j ≠ i) (r : tone c i j = b) :
    j ∈ Bin c V i b := mem_filter.mpr ⟨mem_erase.mpr ⟨e,hj⟩,r⟩

lemma Good.choice (g : Good c S Z) (w : Good c S W) (hi : i ∈ S) (hj : j ∈ S)
    (e : i ≠ j) : Z i j = W i j ∨ Z i j = conj (W i j) :=
  unitChoice (g.unit i hi j hj e) (w.unit i hi j hj e)
    ((g.val i hi j hj e).trans (w.val i hi j hj e).symm)

lemma Good.notReal (g : Good c S Z) (hi : i ∈ S) (hj : j ∈ S) (e : i ≠ j)
    (l : tone c i j < 1) : Z i j ≠ conj (Z i j) := by
  intro q
  have h := congrArg Complex.im q
  rw [Complex.conj_im] at h
  have im : (Z i j).im = 0 := by linarith
  have u := g.unit i hi j hj e
  have v := Complex.sq_norm (Z i j)
  rw [u, Complex.normSq_apply, im, g.val i hi j hj e] at v
  have t : |col c i j|^2 = 1 := by rw [sq_abs]; nlinarith
  unfold tone at l
  nlinarith [abs_nonneg (col c i j)]

lemma Good.rigid (g : Good c S Z) (w : Good c S W)
    (hi : i ∈ S) (hj : j ∈ S) (ht : h ∈ S) (d : i ≠ j) (e : j ≠ h) (f : h ≠ i)
    (a : Z i j = W i j) (b : Z i h = W i h) (n : Z j h ≠ W j h) :
    tone c i j = tone c i h := by
  have r := g.same w hj ht hi e f d
  unfold tv at r
  rw [w.rev i hi h ht f.symm, ← b, ← g.rev i hi h ht f.symm, ← a] at r
  have l := oddOne (g.unit j hj h ht e) (g.unit h ht i hi f) (g.unit i hi j hj d)
    (w.unit j hj h ht e) ((g.val j hj h ht e).trans (w.val j hj h ht e).symm) n r
  rw [g.rev i hi h ht f.symm, Complex.conj_re, g.val i hi j hj d, g.val i hi h ht f.symm] at l
  exact l.symm

lemma Data.force (D : Data c V k) (s : S ⊆ V) (g : Good c S Z) (w : Good c S W)
    (hi : i ∈ S) (hj : j ∈ S) (ht : h ∈ S) (d : i ≠ j) (e : j ≠ h) (f : h ≠ i)
    (a : Z i j ≠ W i j) (b : Z i h ≠ W i h) (n : Z j h = W j h) :
    tone c i j = tone c i h := by
  apply g.rigid w.fl hi hj ht d e f
  · exact (g.choice w hi hj d).resolve_left a
  · exact (g.choice w hi ht f.symm).resolve_left b
  · unfold flip
    rw [n]
    exact w.notReal hj ht e (D.bound j (s hj) h (s ht) e)

lemma Data.split (D : Data c V k) (s : S ⊆ V) (g : Good c S Z) (w : Good c S W)
    (hi : i ∈ S) (hj : j ∈ S) (ht : h ∈ S) (d : i ≠ j) (e : j ≠ h) (f : h ≠ i)
    (a : Z i j ≠ W i j) (b : Z i h = W i h) :
    tone c j h = tone c j i ∨ tone c h j = tone c h i := by
  have x : Z j i ≠ W j i := by
    rw [g.rev i hi j hj d, w.rev i hi j hj d]
    exact fun he => a ((starRingEnd ℂ).injective he)
  have y : Z h i = W h i := by rw [g.rev i hi h ht f.symm, w.rev i hi h ht f.symm, b]
  by_cases t : Z j h = W j h
  · have v : Z h j = W h j := by rw [g.rev j hj h ht e, w.rev j hj h ht e, t]
    exact .inr (g.rigid w ht hj hi e.symm d.symm f.symm v y x)
  · exact .inl (D.force s g w hj ht hi e f d t x (by exact y))


def edges (B : VSet) (i : ℕ) (Z W : Mat) := (B.erase i).filter fun j => Z i j ≠ W i j
def sameAt (B : VSet) (i : ℕ) (Z W : Mat) := (B.erase i).filter fun j => Z i j = W i j
lemma hit {t : ℕ} (bt : t ∈ B) (e : t ≠ i) (ne : t ∉ edges B i Z W) :
    Z i t = W i t := by
  by_contra n
  exact ne (mem_filter.mpr ⟨mem_erase.mpr ⟨e,bt⟩,n⟩)
lemma cardUnion {α : Type} (X : Finset α) (F : α → VSet)
    (m : ℕ) (h : ∀ x ∈ X, (F x).card ≤ m) : (X.biUnion F).card ≤ X.card * m := by
  apply card_biUnion_le.trans
  simpa using (Finset.sum_le_sum h)

lemma Data.few (D : Data c V k) (s : S ⊆ V) (g : Good c S Z) (w : Good c S W)
    (b : B ⊆ S) (hi : i ∈ S) (large : k < (edges B i Z W).card) :
    (sameAt B i Z W).card ≤ (k+1)*k := by
  obtain ⟨X,hX,hc⟩ := exists_subset_card_eq (show k+1 ≤ (edges B i Z W).card from large)
  have get {j} (hj : j ∈ X) : j ≠ i ∧ j ∈ S ∧ Z i j ≠ W i j := by
    obtain ⟨r,v⟩ := mem_filter.mp (hX hj)
    exact ⟨(mem_erase.mp r).1,b (mem_erase.mp r).2,v⟩
  let F := fun j => Bin c V j (tone c j i)
  have map : sameAt B i Z W ⊆ X.biUnion F := by
    intro t ht
    obtain ⟨lt,eq⟩ := mem_filter.mp ht
    obtain ⟨ti,tb⟩ := mem_erase.mp lt
    by_contra out
    have sub : X ⊆ Bin c V t (tone c t i) := by
      intro j hj
      obtain ⟨ji,sj,no⟩ := get hj
      have jt : j ≠ t := by rintro rfl; contradiction
      apply memBin (s sj) jt
      apply (D.split s g w hi sj (b tb) ji.symm jt ti no eq).resolve_left
      exact fun e => out (mem_biUnion.mpr ⟨j,hj,memBin (s (b tb)) jt.symm e⟩)
    have := (card_le_card sub).trans (D.mult t (s (b tb)) _)
    omega
  apply (card_le_card map).trans
  rw [← hc]
  exact cardUnion X F k fun j hj => D.mult j (s (get hj).2.1) _

lemma Data.align (D : Data c V k) (sb : B ⊆ V) (r : Good c B W)
    (g : Good c S Z) (b : B ⊆ S) (ha : a ∈ B) :
    ∃ Y, Good c S Y ∧ (edges B a Y W).card ≤ (k+1)*k := by
  by_cases l : (edges B a Z W).card ≤ k
  · exact ⟨Z,g,l.trans (by nlinarith)⟩
  have few := D.few sb (g.sub b) r (Finset.Subset.refl _) ha (by omega)
  refine ⟨flip Z,g.fl, le_trans (card_le_card ?_) few⟩
  intro j hj
  obtain ⟨hj,ne⟩ := mem_filter.mp hj
  refine mem_filter.mpr ⟨hj,?_⟩
  rcases (g.sub b).choice r ha (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm with e|e
  · exact e
  · exact (ne (by simp [flip,e])).elim

structure Base (c : Lab) (V B : VSet) (k a : ℕ) (R : Mat) : Prop where
  sub : B ⊆ V
  has : a ∈ B
  size : B.card = 20*k^2
  ok : Good c B R
  hk : 0 < k
  lab : Data c V k

structure Patch (c : Lab) (V B : VSet) (k a : ℕ) (R : Mat) (S : VSet) (Z : Mat) : Prop where
  sub : B ⊆ S
  inV : S ⊆ V
  ok : Good c S Z
  near : (edges B a Z R).card ≤ (k+1)*k
variable {R : Mat}
lemma Patch.agree (_p : Patch c V B k a R S Z) (_q : Patch c V B k a R T W)
    {t : ℕ} (bt : t ∈ B) (et : t ≠ a)
    (nt : t ∉ edges B a Z R ∪ edges B a W R) : Z a t = W a t := by
  rw [hit bt et (fun h => nt (mem_union_left _ h : t ∈ edges B a Z R ∪ edges B a W R)),
      hit bt et (fun h => nt (mem_union_right _ h : t ∈ edges B a Z R ∪ edges B a W R))]


lemma Base.sparse (b : Base c V B k a R) (p : Patch c V B k a R S Z)
    (q : Patch c V B k a R T W) (hi : i ∈ S) (hi' : i ∈ T) :
    (edges B i Z W).card ≤ k := by
  by_contra! l
  have u := p.ok.sub (inter_subset_left (s₁ := S) (s₂ := T))
  have v := q.ok.sub (inter_subset_right (s₁ := S) (s₂ := T))
  have s : S ∩ T ⊆ V := (inter_subset_left).trans p.inV
  have bs : B ⊆ S ∩ T := fun _ h => mem_inter.mpr ⟨p.sub h,q.sub h⟩
  have it : i ∈ S ∩ T := mem_inter.mpr ⟨hi,hi'⟩
  have at' := bs b.has
  have few := b.lab.few s u v bs it l
  let U := edges B a Z R ∪ edges B a W R ∪ sameAt B i Z W ∪ ({i,a} : VSet)
  have size : U.card + 2*k < B.card := by
    have h₁ := card_union_le (edges B a Z R) (edges B a W R)
    have h₂ := card_union_le (edges B a Z R ∪ edges B a W R) (sameAt B i Z W)
    have h₃ := card_union_le (edges B a Z R ∪ edges B a W R ∪ sameAt B i Z W) ({i,a} : VSet)
    have h₄ : ({i,a} : VSet).card ≤ 2 := by exact card_le_two
    unfold U
    have h₅ : 3*((k+1)*k)+2+2*k < B.card := by
      rw [b.size]
      nlinarith [b.hk]
    have := p.near
    have := q.near
    omega
  have get : ∀ t ∈ B, t ∉ U → t ≠ i ∧ t ≠ a ∧ Z a t = W a t ∧ Z i t ≠ W i t := by
    intro t ht out
    have out' : t ∉ ({i,a} : VSet) := fun h => out (mem_union_right _ h)
    simp only [mem_insert, mem_singleton, not_or] at out'
    refine ⟨out'.1,out'.2,p.agree q ht out'.2 ?_,?_⟩
    · exact fun e => out (mem_union_left _ (mem_union_left _ e))
    · exact fun e => out (mem_union_left _ (mem_union_right _
        (mem_filter.mpr ⟨mem_erase.mpr ⟨out'.1,ht⟩,e⟩)))
  obtain ⟨j,hj,jout⟩ := exists_mem_notMem_of_card_lt_card (show U.card < B.card by omega)
  obtain ⟨ji,ja,aj,ij⟩ := get j hj jout
  let X := Bin c V i (tone c i j)
  let Y := Bin c V a (tone c a j)
  have tlt : (U ∪ X ∪ Y).card < B.card := by
    have le₁ : X.card ≤ k := b.lab.mult i (s it) _
    have le₂ : Y.card ≤ k := b.lab.mult a (s at') _
    have := card_union_le U X
    have := card_union_le (U ∪ X) Y
    omega
  obtain ⟨t,ht,tout⟩ := exists_mem_notMem_of_card_lt_card tlt
  obtain ⟨ti,ta,at₁,it₁⟩ := get t ht (fun m => tout (mem_union_left _ (mem_union_left _ m)))
  have ni : tone c i j ≠ tone c i t := fun e => tout
    (mem_union_left _ (mem_union_right _ (memBin (b.sub ht) ti e.symm)))
  have na : tone c a j ≠ tone c a t := fun e => tout
    (mem_union_right _ (memBin (b.sub ht) ta e.symm))
  have jt : j ≠ t := by rintro rfl; exact ni rfl
  have jt₁ : Z j t = W j t := by
    by_contra n
    exact na (u.rigid v at' (bs hj) (bs ht) ja.symm jt ta aj at₁ n)
  exact ni (b.lab.force s u v it (bs hj) (bs ht) ji.symm jt ti ij it₁ jt₁)

def Gap (c : Lab) (B : VSet) (i j : ℕ) :=
  B.filter fun t => t = i ∨ t = j ∨ tone c t i ≠ tone c t j
def Link (c : Lab) (B : VSet) (k i j : ℕ) := (Gap c B i j).card ≤ 2*k+2
lemma Link.rev (e : Link c B k i j) : Link c B k j i := by
  have t : Gap c B j i = Gap c B i j := by
    ext t
    simp only [Gap,mem_filter]
    grind
  unfold Link
  rw [t]
  exact e

lemma Base.link (b : Base c V B k a R) (p : Patch c V B k a R S Z)
    (q : Patch c V B k a R T W) (hi : i ∈ S) (hi' : i ∈ T)
    (hj : j ∈ S) (hj' : j ∈ T) (ij : i ≠ j) (ne : Z i j ≠ W i j) :
    Link c B k i j := by
  let X := edges B i Z W
  let Y := edges B j Z W
  have sub : Gap c B i j ⊆ X ∪ Y ∪ ({i,j} : VSet) := by
    intro t ht
    obtain ⟨bt,o⟩ := mem_filter.mp ht
    by_contra out
    simp only [mem_union,mem_insert,mem_singleton,not_or] at out
    have ti : t ≠ i := out.2.1
    have tj : t ≠ j := out.2.2
    have eqi := hit bt ti out.1.1
    have eqj := hit bt tj out.1.2
    have u := p.ok.sub (inter_subset_left (s₁ := S) (s₂ := T))
    have v := q.ok.sub (inter_subset_right (s₁ := S) (s₂ := T))
    have it := mem_inter.mpr ⟨hi,hi'⟩
    have jt := mem_inter.mpr ⟨hj,hj'⟩
    have tt := mem_inter.mpr ⟨p.sub bt,q.sub bt⟩
    have i₁ : Z t i = W t i := by rw [u.rev i it t tt ti.symm,v.rev i it t tt ti.symm,eqi]
    have j₁ : Z t j = W t j := by rw [u.rev j jt t tt tj.symm,v.rev j jt t tt tj.symm,eqj]
    exact ((o.resolve_left ti).resolve_left tj) (u.rigid v tt it jt ti ij tj.symm i₁ j₁ ne)
  have i₁ : X.card ≤ k := b.sparse p q hi hi'
  have j₁ : Y.card ≤ k := b.sparse p q hj hj'
  apply (card_le_card sub).trans
  have := card_union_le X Y
  have := card_union_le (X ∪ Y) ({i,j} : VSet)
  have : ({i,j} : VSet).card ≤ 2 := card_le_two
  omega


def Stable (c : Lab) (V B : VSet) (k : ℕ) (X : VSet) : Prop :=
  ∀ j ∈ X, ∀ t ∈ V, Link c B k j t → t ∈ X
def key (c : Lab) (V B : VSet) (k i : ℕ) : Set VSet :=
  {X | Stable c V B k X ∧ i ∈ X}
def block (c : Lab) (V B : VSet) (k : ℕ) (d : Set VSet) :=
  V.filter fun t => key c V B k t = d
lemma Link.keys (e : Link c B k i j) (hi : i ∈ V) (hj : j ∈ V) :
    key c V B k i = key c V B k j := by
  ext X
  exact ⟨fun h => ⟨h.1,h.1 i h.2 j hj e⟩,fun h => ⟨h.1,h.1 j h.2 i hi e.rev⟩⟩

lemma Base.small (b : Base c V B k a R) (hi : i ∈ V) :
    (block c V B k (key c V B k i)).card ≤ k := by
  let ok := fun X : VSet => i ∈ X ∧ X.card ≤ k ∧
    ∃ U : VSet, U.card ≤ X.card * (2*k+2) ∧ ∀ t ∈ B, t ∉ U →
      ∀ j ∈ X, j ≠ t ∧ tone c t j = tone c t i
  let L := V.powerset.filter ok
  have ini : ({i} : VSet) ∈ L := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hi),
      mem_singleton_self i,by rw [card_singleton]; exact b.hk,{i},by simp,?_⟩
    intro t _ out j hj
    simp only [mem_singleton] at hj out
    subst j
    exact ⟨Ne.symm out,rfl⟩
  obtain ⟨X,hX,mx⟩ := L.exists_max_image Finset.card ⟨_,ini⟩
  obtain ⟨x,hix,small,U,hU,g⟩ := mem_filter.mp hX
  have xv := mem_powerset.mp x
  have st : Stable c V B k X := by
    intro j hj h hh l
    by_contra no
    let A := insert h X
    let Y := U ∪ Gap c B j h
    have av : A ⊆ V := insert_subset hh xv
    have n : A.card = X.card + 1 := card_insert_of_notMem no
    have m : Y.card ≤ A.card * (2*k+2) := by
      rw [n,add_mul,one_mul]
      exact (card_union_le _ _).trans (Nat.add_le_add hU l)
    have good : ∀ t ∈ B, t ∉ Y → ∀ f ∈ A, f ≠ t ∧ tone c t f = tone c t i := by
      intro t ht ty f hf
      have tu : t ∉ U := fun h => ty (mem_union_left _ h)
      rcases mem_insert.mp hf with rfl | r
      · have tg : t ∉ Gap c B j f := fun h => ty (mem_union_right _ h)
        have nt : t ≠ f := fun he => tg (mem_filter.mpr ⟨ht,.inr (.inl he)⟩)
        have u : tone c t j = tone c t f := by
          by_contra ne
          exact tg (mem_filter.mpr ⟨ht,.inr (.inr ne)⟩)
        exact ⟨nt.symm,u.symm.trans (g t ht tu j hj).2⟩
      · exact g t ht tu f r
    have yl : Y.card < B.card := by
      apply lt_of_le_of_lt m
      rw [b.size,n]
      nlinarith [b.hk, Nat.mul_le_mul_right (2*k+2) small]
    obtain ⟨t,ht,out⟩ := exists_mem_notMem_of_card_lt_card yl
    have sub : A ⊆ Bin c V t (tone c t i) := by
      intro z hz
      exact memBin (av hz) (good t ht out z hz).1 (good t ht out z hz).2
    have ac := (card_le_card sub).trans (b.lab.mult t (b.sub ht) _)
    have al : A ∈ L := mem_filter.mpr ⟨mem_powerset.mpr av,
      mem_insert_of_mem hix,ac,Y,m,good⟩
    have := mx A al
    omega
  apply le_trans (card_le_card ?_) small
  intro j hj
  have he := (mem_filter.mp hj).2
  have hx : X ∈ key c V B k i := ⟨st,hix⟩
  rw [← he] at hx
  exact hx.2

lemma Base.rigid (b : Base c V B k a R) (p : Patch c V B k a R S Z)
    (q : Patch c V B k a R T W) (hi : i ∈ S) (hi' : i ∈ T)
    (hj : j ∈ S) (hj' : j ∈ T) (n : key c V B k i ≠ key c V B k j) :
    Z i j = W i j := by
  by_contra ne
  have ij : i ≠ j := fun e => n (congrArg _ e)
  exact n ((b.link p q hi hi' hj hj' ij ne).keys (p.inV hi) (p.inV hj))


def Supply (c : Lab) (V B : VSet) (k a : ℕ) (R : Mat) :=
  ∀ X : VSet, X ⊆ V → X.card ≤ 4*k^2 →
    ∃ S Z, X ⊆ S ∧ Patch c V B k a R S Z

def Can (c : Lab) (V B : VSet) (k a : ℕ) (R : Mat) (i j t : ℕ) (z : ℂ) :=
  ∃ S Z, Patch c V B k a R S Z ∧ i ∈ S ∧ j ∈ S ∧ t ∈ S ∧ Z i j = z

lemma Base.pin (b : Base c V B k a R) (sp : Supply c V B k a R) (i j : ℕ) :
    ∃ t ∈ V, ∀ S Z, Patch c V B k a R S Z → i ∈ S → j ∈ S → i ≠ j → t ∈ S →
      ∀ u ∈ V, Can c V B k a R i j u (Z i j) := by
  by_cases e : ∃ S Z, Patch c V B k a R S Z ∧ i ∈ S ∧ j ∈ S ∧ i ≠ j ∧
      ∃ t ∈ V, ¬ Can c V B k a R i j t (Z i j)
  · obtain ⟨S,Z,p,hi,hj,d,t,ht,o⟩ := e
    refine ⟨t,ht,?_⟩
    intro T W q it jt _ tt u hu
    have nz : W i j ≠ Z i j := fun h => o ⟨T,W,q,it,jt,tt,h⟩
    have xy : W i j = conj (Z i j) :=
      (unitChoice (q.ok.unit i it j jt d) (p.ok.unit i hi j hj d)
       ((q.ok.val i it j jt d).trans (p.ok.val i hi j hj d).symm)).resolve_left nz
    have sub : ({i,j,u,t} : VSet) ⊆ V := by
      intro l hl
      simp only [mem_insert,mem_singleton] at hl
      rcases hl with rfl|rfl|rfl|rfl
      · exact p.inV hi
      · exact p.inV hj
      · exact hu
      · exact ht
    have le : ({i,j,u,t} : VSet).card ≤ 4*k^2 := by
      apply le_trans (card_insert_le _ _)
      have : ({u,t} : VSet).card ≤ 2 := card_le_two
      have h := card_insert_le j ({u,t} : VSet)
      nlinarith [b.hk]
    obtain ⟨U,Y,s,r⟩ := sp _ sub le
    have iu : i ∈ U := s (by simp)
    have ju : j ∈ U := s (by simp)
    have uu : u ∈ U := s (by simp)
    refine ⟨U,Y,r,iu,ju,uu,?_⟩
    by_contra nt
    have xz : Y i j = conj (W i j) :=
      (unitChoice (r.ok.unit i iu j ju d) (q.ok.unit i it j jt d)
       ((r.ok.val i iu j ju d).trans (q.ok.val i it j jt d).symm)).resolve_left nt
    /- If a forced value exists elsewhere, it must also be imposed here. -/
    have zz : Y i j = Z i j := by rw [xz,xy,starRingEnd_self_apply]
    exact o ⟨U,Y,r,iu,ju,s (by simp),zz⟩
  · refine ⟨a,b.sub b.has,?_⟩
    intro S Z p hi hj d _ u hu
    exact Classical.byContradiction fun o => e ⟨S,Z,p,hi,hj,d,u,hu,o⟩


lemma Base.select (b : Base c V B k a R) (sp : Supply c V B k a R)
    (X : VSet) (s : X ⊆ V) (l : X.card ≤ k) :
    ∃ S Z, Patch c V B k a R S Z ∧ X ⊆ S ∧
      ∀ i ∈ X, ∀ j ∈ X, i ≠ j → ∀ u ∈ V, Can c V B k a R i j u (Z i j) := by
  choose t ht f using b.pin sp
  let Y := (X ×ˢ X).image fun z => t z.1 z.2
  have sy : X ∪ Y ⊆ V := by
    refine union_subset s ?_
    intro x hx
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    exact ht _ _
  have cy : Y.card ≤ k*k :=
    (card_image_le).trans (by rw [card_product]; exact Nat.mul_le_mul l l)
  have le : (X ∪ Y).card ≤ 4*k^2 := by
    have := card_union_le X Y
    nlinarith [b.hk]
  obtain ⟨S,Z,q,p⟩ := sp _ sy le
  have xs : X ⊆ S := fun _ h => q (mem_union_left _ h)
  refine ⟨S,Z,p,xs,?_⟩
  intro i hi j hj d
  have t₁ : t i j ∈ Y := mem_image.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,rfl⟩
  exact f i j S Z p (xs hi) (xs hj) d (q (mem_union_right _ t₁))

lemma Base.glue (b : Base c V B k a R) (sp : Supply c V B k a R) :
    ∃ Z, Good c V Z := by
  let K := key c V B k
  let X := block c V B k
  have small : ∀ d : Set VSet, (X d).card ≤ k := by
    intro d
    rcases (X d).eq_empty_or_nonempty with e|⟨i,hi⟩
    · simp [e]
    obtain ⟨iv,h⟩ := mem_filter.mp hi
    rw [← h]
    exact b.small iv
  choose L P r q ext using fun d => b.select sp (X d) (filter_subset _ _) (small d)
  have own {i} (hi : i ∈ V) : i ∈ X (K i) := mem_filter.mpr ⟨hi,rfl⟩
  have ins {i} (hi : i ∈ V) : i ∈ L (K i) := q _ (own hi)
  have one : ∀ i j : ℕ, ∃ z : ℂ, i ∈ V → j ∈ V → i ≠ j →
      (∀ t ∈ V, Can c V B k a R i j t z) ∧ (K i = K j → z = P (K i) i j) := by
    intro i j
    by_cases d : i ∈ V ∧ j ∈ V ∧ i ≠ j
    · obtain ⟨hi,hj,ne⟩ := d
      by_cases e : K i = K j
      · refine ⟨P (K i) i j,fun _ _ _ => ⟨?_, fun _ => rfl⟩⟩
        exact ext (K i) i (own hi) j (e.symm ▸ own hj) ne
      obtain ⟨t,ht,pt⟩ := b.pin sp i j
      have le : ({i,j,t} : VSet).card ≤ 4*k^2 := by
        have : ({j,t} : VSet).card ≤ 2 := card_le_two
        have := card_insert_le i ({j,t} : VSet)
        nlinarith [b.hk]
      obtain ⟨U,Y,inc,p⟩ := sp _
        (insert_subset hi (insert_subset hj (singleton_subset_iff.mpr ht))) le
      exact ⟨Y i j,fun _ _ _ => ⟨pt U Y p (inc (by simp)) (inc (by simp)) ne
        (inc (by simp)),fun h => (e h).elim⟩⟩
    · exact ⟨0,fun hi hj ne => (d ⟨hi,hj,ne⟩).elim⟩
  choose Z z using one
  have agree {i j : ℕ} {U : VSet} {Y : Mat} (p : Patch c V B k a R U Y)
      (hi : i ∈ U) (hj : j ∈ U) (e : K i ≠ K j) : Z i j = Y i j := by
    have ne : i ≠ j := fun h => e (congrArg K h)
    obtain ⟨T,W,w,it,jt,_,eq⟩ :=
      (z i j (p.inV hi) (p.inV hj) ne).1 i (p.inV hi)
    exact eq.symm.trans (b.rigid w p it hi jt hj e)
  have ptr {i j} (hi : i ∈ V) (hj : j ∈ V) (e : i ≠ j) :
      ∃ U Y, Patch c V B k a R U Y ∧ i ∈ U ∧ j ∈ U ∧ Z i j = Y i j ∧ Z j i = Y j i := by
    by_cases same : K i = K j
    · refine ⟨L (K i),P (K i),r _,ins hi,?_,(z i j hi hj e).2 same,?_⟩
      · rw [same]; exact ins hj
      · rw [same]; exact (z j i hj hi e.symm).2 same.symm
    obtain ⟨U,Y,p,iu,ju,_,h⟩ := (z i j hi hj e).1 i hi
    exact ⟨U,Y,p,iu,ju,h.symm,agree p ju iu (Ne.symm same)⟩
  have cmp {i j t} {U : VSet} {Y : Mat} (p : Patch c V B k a R U Y)
      (hi : i ∈ U) (hj : j ∈ U) (ht : t ∈ U)
      (d : i ≠ j) (e : j ≠ t) (f : t ≠ i) (xt : K j ≠ K t) (yt : K t ≠ K i) :
      tv Z i j t = tv Y i j t := by
    obtain ⟨T,W,w,it,jt,tt,he⟩ := (z i j (p.inV hi) (p.inV hj) d).1 t (p.inV ht)
    have eq := (w.ok.sub (inter_subset_left (s₁ := T) (s₂ := U))).same
      (p.ok.sub inter_subset_right) (mem_inter.mpr ⟨it,hi⟩)
      (mem_inter.mpr ⟨jt,hj⟩) (mem_inter.mpr ⟨tt,ht⟩) d e f
    rw [← eq]
    unfold tv
    rw [he,agree w jt tt xt,agree w tt it yt]
  refine ⟨Z,?_,?_,?_,?_⟩
  · intro i hi j hj e
    obtain ⟨U,Y,p,iu,ju,x,y⟩ := ptr hi hj e
    rw [x,y]; exact p.ok.rev i iu j ju e
  · intro i hi j hj e
    obtain ⟨U,Y,p,iu,ju,x,_⟩ := ptr hi hj e
    rw [x]; exact p.ok.unit i iu j ju e
  · intro i hi j hj e
    obtain ⟨U,Y,p,iu,ju,x,_⟩ := ptr hi hj e
    rw [x]; exact p.ok.val i iu j ju e
  · intro i hi j hj t ht e f
    have d := e.ne
    have l := f.ne
    have m := (e.trans f).ne'
    by_cases all : K i = K j ∧ K j = K t
    · obtain ⟨x,y⟩ := all
      have ju : j ∈ L (K i) := by rw [x]; exact ins hj
      have tu : t ∈ L (K i) := by rw [x,y]; exact ins ht
      rw [← (r _).ok.tri i (ins hi) j ju t tu e f]
      unfold tv
      rw [(z i j hi hj d).2 x,(z j t hj ht l).2 y,(z t i ht hi m).2 (x.trans y).symm,x,y]
    obtain ⟨U,Y,p,iu,ju,tu,_⟩ := (z i j hi hj d).1 t ht
    rw [← p.ok.tri i iu j ju t tu e f]
    by_cases x : K j = K t
    · have y : K i ≠ K j := fun he => all ⟨he,x⟩
      rw [cycle Z i j t, cycle Y i j t]
      exact cmp p ju tu iu l m d (by rw [← x]; exact Ne.symm y) y
    by_cases y : K t = K i
    · rw [cycle Z i j t, cycle Y i j t, cycle Z j t i, cycle Y j t i]
      exact cmp p tu iu ju m d l (by rw [← y]; exact Ne.symm x) x
    exact cmp p iu ju tu d l m x y


def Realized (c : Lab) (S : VSet) : Prop :=
  ∃ H : Mat, ((∀ i ∈ S, H i i = 0) ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
    H j i = star (H i j) ∧ ‖H i j‖ = 1) ∧
    ∀ i ∈ S, ∀ j ∈ S, ∀ t ∈ S, i < j → j < t → tv H i j t = c i j t

lemma normalize (o : 0 ∉ S) (real : Realized c (insert 0 S)) : ∃ Z, Good c S Z := by
  obtain ⟨H,⟨_,shape⟩,tri⟩ := real
  have z : 0 ∈ insert 0 S := mem_insert_self _ _
  have pos {j} (hj : j ∈ S) : 0 < j := Nat.pos_of_ne_zero (by rintro rfl; contradiction)
  have inc {j} (hj : j ∈ S) : j ∈ insert 0 S := mem_insert_of_mem hj
  let Z : Mat := fun i j => H 0 i * H i j * H j 0
  have rev : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Z j i = conj (Z i j) := by
    intro i hi j hj d
    have u := (shape 0 z i (inc hi) (pos hi).ne).1
    have v := (shape 0 z j (inc hj) (pos hj).ne).1
    have w := (shape i (inc hi) j (inc hj) d).1
    simp only [Complex.star_def] at u v w
    unfold Z
    rw [u,v,w,map_mul,map_mul,starRingEnd_self_apply]
    ring
  have val {i j} (hi : i ∈ S) (hj : j ∈ S) (e : i < j) : (Z i j).re = c 0 i j :=
    tri 0 z i (inc hi) j (inc hj) (pos hi) e
  have canc {i} (hi : i ∈ S) : H i 0 * H 0 i = 1 := by
    obtain ⟨x,y⟩ := shape 0 z i (inc hi) (pos hi).ne
    rw [x, Complex.star_def,Complex.conj_mul',y]
    norm_num
  refine ⟨Z,rev,?_,?_,?_⟩
  · intro i hi j hj e
    have u := (shape 0 z i (inc hi) (pos hi).ne).2
    have v := (shape j (inc hj) 0 z (pos hj).ne').2
    have w := (shape i (inc hi) j (inc hj) e).2
    simp [Z,u,v,w]
  · intro i hi j hj e
    unfold col
    rcases e.lt_or_gt with l|l
    · rw [min_eq_left l.le,max_eq_right l.le]; exact val hi hj l
    · rw [min_eq_right l.le,max_eq_left l.le,rev j hj i hi e.symm,Complex.conj_re]
      exact val hj hi l
  · intro i hi j hj t ht e f
    rw [← tri i (inc hi) j (inc hj) t (inc ht) e f]
    unfold tv Z
    congr 1
    calc
      _ = (H i 0 * H 0 i) * (H j 0 * H 0 j) * (H t 0 * H 0 t) *
          (H i j * H j t * H t i) := by ring
      _ = _ := by rw [canc hi,canc hj,canc ht,one_mul,one_mul,one_mul]

lemma restore (g : Good c (V.erase 0) Z) : Realized c V := by
  let H : Mat := fun i j => if i=j then 0 else if i=0 ∨ j=0 then 1 else Z i j
  have nz {i j} (e : i ≠ j) (a : i ≠ 0) (b : j ≠ 0) : H i j = Z i j := by simp [H,e,a,b]
  have mem {i} (hi : i ∈ V) (n : i ≠ 0) : i ∈ V.erase 0 := mem_erase.mpr ⟨n,hi⟩
  refine ⟨H,⟨fun i _ => by simp [H],?_⟩,?_⟩
  · intro i hi j hj e
    by_cases a : i = 0
    · subst i; simp [H,e,e.symm]
    by_cases b : j = 0
    · subst j; simp [H,a,Ne.symm a]
    rw [nz e a b,nz e.symm b a,Complex.star_def]
    exact ⟨g.rev i (mem hi a) j (mem hj b) e, g.unit i (mem hi a) j (mem hj b) e⟩
  · intro i hi j hj t ht e f
    have b : j ≠ 0 := by omega
    have d : t ≠ 0 := by omega
    unfold tv
    rw [nz f.ne b d]
    by_cases a : i = 0
    · subst i
      have h := g.val j (mem hj b) t (mem ht d) f.ne
      rw [show H 0 j = 1 by simp [H,b,Ne.symm b],show H t 0 = 1 by simp [H,d],
        one_mul,mul_one,h]
      unfold col
      rw [min_eq_left f.le,max_eq_right f.le]
    rw [nz e.ne a b, nz (e.trans f).ne' d a]
    exact g.tri i (mem hi a) j (mem hj b) t (mem ht d) e f


theorem local_global (hk : 1 ≤ k) (v : 0 ∈ V)
    (tr : ∀ i ∈ V, ∀ j ∈ V, ∀ t ∈ V, i < j → j < t → |c i j t| < 1)
    (mult : ∀ i ∈ V.erase 0, ∀ z : ℝ, (Bin c (V.erase 0) i z).card ≤ k)
    (loc : ∀ T : VSet, T ⊆ V → T.card ≤ 25*k^2 → Realized c T) :
    Realized c V := by
  by_cases sm : V.card ≤ 25*k^2
  · exact loc V (Finset.Subset.refl _) sm
  let U := V.erase 0
  have uv : U ⊆ V := erase_subset _ _
  have vu : 20*k^2 ≤ U.card := by
    unfold U
    rw [card_erase_of_mem v]
    omega
  have D : Data c U k := by
    refine ⟨?_,mult⟩
    intro i hi j hj e
    have i₁ := Nat.pos_of_ne_zero (mem_erase.mp hi).1
    have j₁ := Nat.pos_of_ne_zero (mem_erase.mp hj).1
    unfold tone col
    rcases e.lt_or_gt with l|l
    · rw [min_eq_left l.le,max_eq_right l.le]
      exact tr 0 v i (uv hi) j (uv hj) i₁ l
    · rw [min_eq_right l.le,max_eq_left l.le]
      exact tr 0 v j (uv hj) i (uv hi) j₁ l
  have get : ∀ X : VSet, X ⊆ U → X.card ≤ 24*k^2 → ∃ Y, Good c X Y := by
    intro X x h
    have no : 0 ∉ X := fun e => notMem_erase _ _ (x e)
    apply normalize no
    exact loc _ (insert_subset v (x.trans uv)) (by rw [card_insert_of_notMem no]; nlinarith)
  obtain ⟨B,hb,sz⟩ := exists_subset_card_eq vu
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < B.card by rw [sz]; positivity)
  obtain ⟨R,hr⟩ := get B hb (by omega)
  have base : Base c U B k a R := ⟨hb,ha,sz,hr,hk,D⟩
  have sp : Supply c U B k a R := by
    intro X sub l
    have u := union_subset hb sub
    have bound : (B ∪ X).card ≤ 24*k^2 := by
      have := card_union_le B X
      omega
    obtain ⟨Y,g⟩ := get _ u bound
    have b₁ : B ⊆ B ∪ X := subset_union_left
    obtain ⟨Z,z,near⟩ := D.align hb hr g b₁ ha
    exact ⟨_,Z,subset_union_right,b₁,u,z,near⟩
  obtain ⟨Z,g⟩ := base.glue sp
  exact restore g

end
end TLocal


theorem Conjectures.TriangleLogSaving.Tl03 : (open scoped Classical in
let shape := fun (S : Finset ℕ) (H : ℕ → ℕ → ℂ) =>
 (∀ i ∈ S, H i i = 0) ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
  H j i = star (H i j) ∧ ‖H i j‖ = 1
let tri := fun (S : Finset ℕ) (P : ℕ → ℕ → ℕ → Prop) =>
 ∀ i ∈ S, ∀ j ∈ S, ∀ l ∈ S, i < j → j < l → P i j l
let val := fun (H : ℕ → ℕ → ℂ) (i j l : ℕ) => (H i j * H j l * H l i).re
let exactOn := fun (c : ℕ → ℕ → ℕ → ℝ) (S : Finset ℕ) =>
 ∃ H, shape S H ∧ tri S (fun i j l => val H i j l = c i j l)
let localOn := fun (c : ℕ → ℕ → ℕ → ℝ) (V : Finset ℕ) (r : ℕ) =>
 ∀ S : Finset ℕ, S ⊆ V → S.card ≤ r → exactOn c S
let bounded := fun (c : ℕ → ℕ → ℕ → ℝ) (V : Finset ℕ) (k : ℕ) =>
 tri V (fun i j l => |c i j l| < 1) ∧
 ∀ i ∈ V.erase 0, ∀ a : ℝ,
  (((V.erase 0).erase i).filter fun j => |c 0 (min i j) (max i j)| = a).card ≤ k
∃ C : ℕ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ N : ℕ, 1 ≤ N →
 ∀ c, bounded c (Finset.range N) k →
 localOn c (Finset.range N) (C*k^2) → exactOn c (Finset.range N)) := by
  refine ⟨25, by decide, ?_⟩
  intro k hk N hN c h loc
  exact TLocal.local_global (V := Finset.range N) (c := c) hk
    (Finset.mem_range.mpr hN) h.1 h.2 loc
