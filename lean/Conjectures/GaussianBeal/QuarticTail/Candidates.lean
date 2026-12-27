import Conjectures.GaussianBeal.QuarticTail.CandidatesCore

namespace GQTail.Candidates

variable [par : Stage]

private def fourth (n : ℕ) : List G :=
  grid.filter fun t => decide (0 < t.re ∧ 0 ≤ t.im ∧ N t ^ 4 ≤ n)

private def atZero (c b d : G) : List Form :=
  let top := 4*c + 3*(b*d)^2
  let den := 4*b^3
  let e := quot top den
  if top = den*e then [⟨0,b,d,e⟩] else []

private def atA (a m u b : G) : List Form :=
  let td := b^2 - m
  let d := quot td a
  if td = a*d then
    let te := 2*u + b^3 - 3*m*b
    let e := quot te (a^2)
    if te = a^2*e then [⟨a,b,d,e⟩] else []
  else []

private def forms (c : G) : List Form :=
  let n := N c
  ((fourth (4*n)).flatMap fun b =>
    (reps (2*b)).flatMap (atZero c b)) ++
  ((fourth (1024*n)).flatMap fun a =>
    let z := c*a^2
    (ms z).flatMap fun m =>
      if N m ^ 2 ≤ 4*n then
        (roots (m^3+z)).flatMap fun u =>
          (reps a).flatMap (atA a m u)
      else [])

private theorem reg_ne {a : G} (hr : Reg a) : a ≠ 0 := by
  intro he
  have ha : 0 < a.re := hr.1
  rw [he] at ha
  exact (lt_irrefl (0 : ℤ)) ha

private theorem mem_fourth {n : ℕ} {z : G} (h : Reg z) (hz : N z ^ 4 ≤ n)
    (hb : N z ≤ 33) : z ∈ fourth n :=
  List.mem_filter.mpr ⟨mem_grid z (by omega), decide_eq_true ⟨h.1,h.2,hz⟩⟩

private theorem sqrel {f : Form} {u c : G} (hd : Disc f = 4*c) (hu : U2 f = 2*u) :
    u^2 = M f ^ 3 + c * f.a^2 := by
  apply mul_left_cancel₀ (show (4 : G) ≠ 0 by norm_num)
  calc
    4*u^2 = (2*u)^2 := by ring
    _ = (U2 f)^2 := by rw [hu]
    _ = 4*(M f)^3 + f.a^2 * Disc f := by unfold U2 M Disc; ring
    _ = 4*(M f ^ 3 + c * f.a^2) := by rw [hd]; ring

private theorem mem_pos {c : G} {f : Form} {p q : G} (h1 : N c ≤ 1184)
    (hr : Reg f.a) (hb : Rep f.b f.a) (h : Hit c f p q) :
    f ∈ forms c := by
  obtain ⟨u,hu⟩ := h.even
  have ha : N f.a ≤ 33 := by
    by_contra! hn
    have hl := Nat.pow_le_pow_left (show 34 ≤ N f.a from hn) 4
    have he := h.aa
    omega
  have hm : N (M f) ≤ 68 := by
    by_contra! hn
    have hl := Nat.pow_le_pow_left (show 69 ≤ N (M f) from hn) 2
    have he := h.ma
    omega
  have hs := sqrel h.dc hu
  have hd : f.b^2 - M f = f.a*f.d := by unfold M; ring
  have he : 2*u + f.b^3 - 3*M f*f.b = f.a^2*f.e := by
    rw [← hu]
    unfold M U2
    ring
  have hn := reg_ne hr
  apply List.mem_append.mpr
  right
  refine List.mem_flatMap.mpr ⟨f.a,mem_fourth hr h.aa ha,?_⟩
  refine List.mem_flatMap.mpr ⟨M f,mem_ms _ _ u hm hs,?_⟩
  rw [if_pos h.ma]
  refine List.mem_flatMap.mpr ⟨u,mem_roots _ _ hs,?_⟩
  refine List.mem_flatMap.mpr ⟨f.b,mem_reps _ _ ha hb,?_⟩
  unfold atA
  simp only [hd, he, quot_eq hn (rfl : f.a*f.d = f.a*f.d),
    quot_eq (pow_ne_zero 2 hn) (rfl : f.a^2*f.e = f.a^2*f.e), if_pos rfl]
  exact List.mem_singleton.mpr rfl

private theorem mem_zero {c : G} {f : Form} {p q : G} (h1 : N c ≤ 1184)
    (ha : f.a = 0) (hr : Reg f.b) (hd : Rep f.d (2*f.b)) (h : Hit c f p q) :
    f ∈ forms c := by
  have h4 : N f.b ^ 4 ≤ 4*N c := by
    have hm : N (M f) = N f.b * N f.b := by
      rw [M, ha, zero_mul, sub_zero, pow_two, N, Zsqrtd.norm_mul, Int.natAbs_mul] <;> rfl
    have hma := h.ma
    rw [hm] at hma
    convert hma using 1
    ring
  have hb : N f.b ≤ 8 := by
    by_contra! hn
    have hl := Nat.pow_le_pow_left (show 9 ≤ N f.b from hn) 4
    omega
  have ht : N (2*f.b) ≤ 33 := by
    have he : N (2*f.b) = 4 * N f.b := by
      rw [N, Zsqrtd.norm_mul, Int.natAbs_mul, show (2 : G).norm.natAbs = 4 by decide] <;> rfl
    omega
  have he : 4*c + 3*(f.b*f.d)^2 = 4*f.b^3*f.e := by
    rw [← h.dc]
    unfold Disc
    rw [ha]
    ring
  have hn : (4:G)*f.b^3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 (reg_ne hr))
  apply List.mem_append.mpr
  left
  refine List.mem_flatMap.mpr ⟨f.b,mem_fourth hr h4 (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨f.d,mem_reps _ _ ht hd,?_⟩
  unfold atZero
  simp only [he, quot_eq hn (rfl : 4*f.b^3*f.e = 4*f.b^3*f.e), if_pos rfl]
  apply List.mem_singleton.mpr
  exact (show f = ⟨f.a,f.b,f.d,f.e⟩ from rfl).trans (by rw [ha])

private def cp (i : ℕ) : G := ⟨(i / 19 : ℕ), (i % 19 : ℕ)⟩

private def cs : List G :=
  ((List.range 361).map cp).filter fun c => decide (2 ≤ N c ∧ N c ≤ par.cap)

def count : ℕ := cs.length

def chunk (i : ℕ) : List (G × Form) :=
  match cs[i]? with
  | none => []
  | some c => (forms c).map fun f => (c,f)

theorem complete (c : G) (f : Form) (p q : G) (h0 : 2 ≤ N c) (h1 : N c ≤ par.cap) (limit : par.cap ≤ 346)
    (hr : 0 ≤ c.re) (hi : 0 ≤ c.im) (hc : Canon f) (h : Hit c f p q) :
    ∃ i, i < count ∧ (c,f) ∈ chunk i := by
  have h2 : N c ≤ 1184 := by omega
  have hf : f ∈ forms c := by
    rcases hc with ⟨ha,hb⟩ | ⟨ha,hb,hd⟩
    · exact mem_pos h2 ha hb h
    · exact mem_zero h2 ha hb hd h
  have hc' : c ∈ cs := by
    refine List.mem_filter.mpr ⟨?_, decide_eq_true ⟨h0,h1⟩⟩
    have h3 := h1.trans limit
    rw [N, GaussianInt.natAbs_norm_eq] at h3
    have hr' : c.re.natAbs < 19 := by nlinarith
    have hi' : c.im.natAbs < 19 := by nlinarith
    refine List.mem_map.mpr ⟨c.re.toNat*19+c.im.toNat, List.mem_range.mpr (by omega), ?_⟩
    apply Zsqrtd.ext <;> simp only [cp] <;> omega
  obtain ⟨i,hi',he⟩ := List.mem_iff_getElem.mp hc'
  refine ⟨i,hi',?_⟩
  unfold chunk
  rw [List.getElem?_eq_getElem hi', he]
  exact List.mem_map.mpr ⟨f,hf,rfl⟩

end GQTail.Candidates
