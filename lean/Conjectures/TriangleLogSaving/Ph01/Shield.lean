import Conjectures.TriangleLogSaving.Ph01.CountBase
import Conjectures.TriangleLogSaving.Pb06.SafetyLeft

/- The same packed determinant calculation as in Pb04 works with a new
   incidence table.  The support test does not use the right hand side
   of the equations.  We specialize its orthogonality hypothesis to zero,
   and establish the actual relations against the table separately.
   The recursion over crossing rows follows Ow05 and F.Nine. -/
namespace F.PH1.Shield
open Finset
open F.Switch.Dual (Line Frame)
open F.Run (pool Mix sum_lin sub_lin)
open F.Switch (side)
open F.Cup.PB06 (normRow)

def digit (t i : ℕ) := (t >>> (171*i)) % 2^171
def sig (t i : ℕ) := if i < 169 then code (idx i) else digit t (i-169)
def row (t i : ℕ) := paint (sig t i)
def entries (t : ℕ) := (range 15).image (digit t)
def line (v : ℕ) (w : ℤ) : Line :=
  ⟨fun i => if i = 184 then 0 else Int.ofNat ((v >>> (43*i)) % 2^43) - 2^42, w⟩

def association (t : ℕ) (u : Line) :=
  (List.range 171).all fun x =>
    (pool.map fun i => if (sig t i).testBit x then -u.f i else u.f i).sum == 0

def data (t : ℕ) (m : Frame) :=
  Switch.Dual.norm m.a && Switch.Dual.norm m.b &&
  Switch.Dual.norm m.c && Switch.Dual.norm m.d &&
  association t m.a && association t m.b && association t m.c && association t m.d

def relation (t : ℕ) (f : ℕ → ℤ) :=
  ∀ z : ℕ → ℝ, ∑ i ∈ range 184, (f i : ℝ) * lin (row t i) z = 0

theorem rel {t : ℕ} {u : Line} (h : association t u = true) : relation t u.f := by
  intro z
  unfold lin
  simp only [Finset.mul_sum]
  rw [sum_comm]
  refine sum_eq_zero ?_
  intro x hx
  let sign := fun i => if (sig t i).testBit x then -u.f i else u.f i
  have hs := beq_iff_eq.mp (List.all_eq_true.mp h x (List.mem_range.mpr (mem_range.mp hx)))
  have ht : ∑ i ∈ range 184, sign i = 0 := by
    rw [← List.toFinset_range,List.sum_toFinset _ List.nodup_range]
    exact hs
  have hcast : ∑ i ∈ range 184, (sign i : ℝ) = 0 := by exact_mod_cast ht
  rw [← zero_mul (z x),← hcast,sum_mul]
  apply sum_congr rfl
  intro i _
  simp only [sign,row,paint,mem_filter,hx,true_and]
  split <;> simp

variable {t : ℕ} {m : Frame}

theorem zeroFrame (h : data t m = true) : Switch.Dual.Valid (fun _ => 0) m := by
  have make (u : Line) (hu : Switch.Dual.norm u = true) :
      Switch.Dual.Ortho (fun _ => 0) u := by
    refine ⟨hu, Finset.sum_eq_zero ?_⟩
    intro i _
    simp [lin]
  simp only [data,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,_⟩,_⟩,_⟩,_⟩ := h
  exact ⟨make _ ha,make _ hb,make _ hc,make _ hd⟩

theorem combine (h : data t m = true) (u : Mix) : relation t (Switch.Dual.val m u) := by
  intro z
  simp only [data,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨_,ha⟩,hb⟩,hc⟩,hd⟩ := h
  have single (i : ℕ) : (Switch.Dual.val m u i : ℝ) * lin (row t i) z =
      (u.p : ℝ) * ((m.a.f i : ℝ) * lin (row t i) z) + (u.q : ℝ) * ((m.b.f i : ℝ) * lin (row t i) z) +
      (u.r : ℝ) * ((m.c.f i : ℝ) * lin (row t i) z) + (u.t : ℝ) * ((m.d.f i : ℝ) * lin (row t i) z) := by
    unfold Switch.Dual.val
    push_cast
    ring
  simp_rw [single]
  simp only [sum_add_distrib,← mul_sum,rel ha z,rel hb z,rel hc z,rel hd z,mul_zero,add_zero]

theorem isolate (h : data t m = true) {s : List ℕ}
    (hs : Switch.Dual.check m 184 s = true) (z : ℕ → ℝ)
    {j : ℕ} (hj : j ∈ range 184) (hj' : j ∉ s)
    (ho : ∀ i ∈ range 184, i ∉ s → i ≠ j → lin (row t i) z = 0) :
    lin (row t j) z = 0 := by
  have mask := Switch.Dual.support (zeroFrame h) hs
  have aux := combine h (Switch.Dual.comb m s) z
  rw [sum_eq_single_of_mem j hj] at aux
  · have missed : j ∉ (184 :: s) :=
      fun e => (List.mem_cons.mp e).elim (ne_of_lt (mem_range.mp hj)) hj'
    have hn : (Switch.Dual.val m (Switch.Dual.comb m s) j : ℝ) ≠ 0 := by
      exact_mod_cast mt (mask j hj).mp missed
    exact (mul_eq_zero.mp aux).resolve_left hn
  intro i hi hn
  by_cases w : i ∈ s
  · rw [(mask i hi).mpr (List.mem_cons.mpr (.inr w)),Int.cast_zero,zero_mul]
  rw [ho i hi w hn,mul_zero]

def below (t : ℕ) (u : List ℕ) (i : ℕ) :=
  u.filter fun j => decide (j < i) && TQuad.adj (sig t i) (sig t j)

def walk (t : ℕ) (m : Frame) : ℕ → List ℕ → List ℕ → Bool
| 0, s, u => Switch.Dual.check m 184 s && u.isEmpty
| n+1, s, u => Switch.Dual.check m 184 s && u.all (fun i => walk t m n (i::s) (below t u i))

def root (t : ℕ) (m : Frame) (i : ℕ) := walk t m 2 [i] (below t pool i)

def noisy (t : ℕ) (z : ℕ → ℝ) (e i : ℕ) : Prop := i ≠ e ∧ lin (row t i) z ≠ 0

def linked (t : ℕ) (z : ℕ → ℝ) (e : ℕ) :=
  ∀ i ∈ range 184, ∀ j ∈ range 184, i ≠ j →
    noisy t z e i → noisy t z e j → TQuad.adj (sig t i) (sig t j) = true

set_option maxHeartbeats 3500000 in
theorem clear (h : data t m = true) (z : ℕ → ℝ) (e : ℕ) (cross : linked t z e)
    (n : ℕ) (s u : List ℕ) (ch : walk t m n s u = true)
    (subset : ∀ i ∈ range 184, i ∉ s → noisy t z e i → i ∈ u) :
    ∀ i ∈ range 184, i ∉ s → lin (row t i) z = 0 := by
  classical
  induction n generalizing s u with
  | zero =>
    rw [walk,Bool.and_eq_true,List.isEmpty_iff] at ch
    intro i hi hn
    by_contra nz
    have emp : ∀ j ∈ range 184, j ∉ s → noisy t z e j → False := by
      intro j hj hf no
      have hu := subset j hj hf no
      simp [ch.2] at hu
    have ie : i = e := by by_contra ne; exact emp i hi hn ⟨ne,nz⟩
    subst i
    exact nz (isolate h ch.1 z hi hn (fun j hj hf ne => by
      by_contra hn'; exact emp j hj hf ⟨ne,hn'⟩))
  | succ n ih =>
    rw [walk,Bool.and_eq_true] at ch
    let C := (range 184).filter fun i => i ∉ s ∧ noisy t z e i
    by_cases hC : C.Nonempty
    · let j := C.max' hC
      have hj := C.max'_mem hC
      obtain ⟨hj',hj'',hnj⟩ := mem_filter.mp hj
      have hu := subset j hj' hj'' hnj
      have res := ih (j::s) (below t u j) (List.all_eq_true.mp ch.2 j hu) (by
        intro k hk kn nz
        simp only [List.mem_cons,not_or] at kn
        have le : k ≤ j := Finset.le_max' C k (mem_filter.mpr ⟨hk,kn.2,nz⟩)
        exact List.mem_filter.mpr ⟨subset k hk kn.2 nz,by
          rw [Bool.and_eq_true]
          exact ⟨decide_eq_true (lt_of_le_of_ne le kn.1),cross j hj' k hk (Ne.symm kn.1) hnj nz⟩⟩)
      exfalso
      exact hnj.2 (isolate h ch.1 z hj' hj'' fun k hk hf ne =>
        res k hk (fun hmem => (List.mem_cons.mp hmem).elim ne hf))
    have emp : ∀ j ∈ range 184, j ∉ s → noisy t z e j → False :=
      fun j hj hf no => hC ⟨j,mem_filter.mpr ⟨hj,hf,no⟩⟩
    intro i hi hn
    by_contra nz
    have ie : i = e := by by_contra ne; exact emp i hi hn ⟨ne,nz⟩
    subst i
    exact nz (isolate h ch.1 z hi hn (fun j hj hf ne => by
      by_contra hn'; exact emp j hj hf ⟨ne,hn'⟩))

def distinctRows (t : ℕ) :=
  pool.all (fun i => (List.range i).all fun j => sig t i % 2^171 != sig t j % 2^171)

theorem distinct_of (h : distinctRows t = true) :
    ∀ i ∈ range 184, ∀ j ∈ range 184, i ≠ j → row t i ≠ row t j := by
  intro i hi j hj hn he
  have go {x y : ℕ} (hx : x ∈ range 184) (hlt : y < x) : row t x ≠ row t y := by
    intro eq
    exact bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp h x
      (List.mem_range.mpr (mem_range.mp hx))) y (List.mem_range.mpr hlt)) (Twin.same eq)
  rcases lt_or_gt_of_ne hn with lt | lt
  · exact go hj lt he.symm
  exact go hi lt he

def anchor (t : ℕ) :=
  (List.range 171).all fun i => sig t i == PBGuard.ouRM PBGuard.tbl0 i

theorem full (h : anchor t = true) (z : ℕ → ℝ)
    (hz : ∀ i ∈ range 184, lin (row t i) z = 0) : ∀ x ∈ D, z x = 0 := by
  apply PBGuard.ouDot_full PBGuard.ouHaveSpan z
  intro i hi
  have eq : row t i = PBGuard.ouRow PBGuard.tbl0 i := by
    unfold row
    rw [beq_iff_eq.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi))]
    rfl
  rw [← eq]
  exact hz _ (mem_range.mpr (by omega))

theorem unionEq {S : Finset ℕ} (h : entries t = S.image side) :
    (range 184).image (row t) = B ∪ F.PH1.add S := by
  have eh : F.PH1.add S = (range 15).image fun i => paint (digit t i) := by
    have a : F.PH1.add S = (S.image side).image paint := by
      rw [image_image]
      unfold F.PH1.add
      exact image_congr fun i _ => (F.Switch.normalized_side i).symm
    rw [a,← h,entries,image_image]
    rfl
  rw [eh,B,← Twin.deck,image_image]
  ext C
  simp only [mem_union,mem_image,mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩
    by_cases hlt : i < 169
    · left
      exact ⟨i,hlt,by rw [row,sig,ite_eq_left hlt] <;> rfl⟩
    right
    exact ⟨i-169,by omega,by rw [row,sig,ite_eq_right hlt]⟩
  · rintro (⟨i,hi,rfl⟩|⟨j,hj,rfl⟩)
    · exact ⟨i,by omega,by rw [row,sig,ite_eq_left hi] <;> rfl⟩
    exact ⟨j+169,by omega,by rw [row,sig,ite_eq_right (by omega),Nat.add_sub_cancel]⟩

private theorem opposite {x y : ℝ} (h : x^2 = y^2) (hne : x-y ≠ 0) : x+y = 0 :=
  (mul_eq_zero.mp (show (x-y) * (x+y) = 0 by nlinarith only [h])).resolve_left hne

set_option maxHeartbeats 3500000 in
theorem protect {S : Finset ℕ} (h : data t m = true) (ha : anchor t = true)
    (hd : distinctRows t = true) (ht : entries t = S.image side) (hw : walk t m 3 [] pool = true) :
    safe pos (B ∪ F.PH1.add S) := by
  rw [← unionEq ht]
  intro C hc f g pf pg he
  obtain ⟨e,heme,rfl⟩ := mem_image.mp hc
  let z := fun x => f x - g x
  have bal (i : ℕ) (hi : i ∈ range 184) (hn : noisy t z e i) :
      lin (row t i) (fun x => f x + g x) = 0 := by
    have hx := he (row t i) (mem_erase.mpr ⟨distinct_of hd i hi e heme hn.1,mem_image_of_mem _ hi⟩)
    have nz : lin (row t i) f - lin (row t i) g ≠ 0 := by rw [← sub_lin]; exact hn.2
    rw [sum_lin]
    exact opposite hx nz
  have cross : linked t z e := fun i hi j hj ne a b =>
    TQuad.adj_ok (fun x hx => add_pos (pf x hx) (pg x hx))
      (bal i hi a) (bal j hj b) (distinct_of hd i hi j hj ne)
  have hz := clear h z e cross 3 [] pool hw fun i hi _ _ => List.mem_range.mpr (mem_range.mp hi)
  have zz : ∀ x ∈ D, z x = 0 := full ha z fun i hi => hz i hi (by simp)
  exact fun x hx => sub_eq_zero.mp (zz x hx)

theorem splitRoots (h0 : Switch.Dual.check m 184 [] = true)
    (h1 : (List.range' 0 40).all (root t m) = true)
    (h2 : (List.range' 40 78).all (root t m) = true)
    (h3 : (List.range' 118 26).all (root t m) = true)
    (h4 : (List.range' 144 21).all (root t m) = true)
    (h5 : (List.range' 165 19).all (root t m) = true) :
    walk t m 3 [] pool = true := by
  rw [walk,Bool.and_eq_true]
  refine ⟨h0,?_⟩
  change pool.all (root t m) = true
  have h : pool = List.range' 0 40 ++ List.range' 40 78 ++ List.range' 118 26 ++
      List.range' 144 21 ++ List.range' 165 19 := by decide +kernel
  rw [h]
  simp only [List.all_append,h1,h2,h3,h4,h5,Bool.and_self]

end F.PH1.Shield
