import Conjectures.ArxivProblems.FourHomogeneous.Part61

/-! Cubic graph colourings. Original proofs by the Codex team. -/

/- HighMirror -/
section
/-! Two orientations of the same eight-cycle and diameter ear.
All incidences refer to the fixed embedding of the ten core vertices. -/
namespace Chroma.HighMark
open Finset Oct Divide
variable {V : Type} [DecidableEq V] {G : Frame V} {S T B : Finset V} {f g v : ℕ → V}

def turn79 (i : ℕ) : ℕ := [4,3,2,1,0,7,6,5,9,8].getD i 0

structure Mirror (G : Frame V) (S : Finset V) (f : ℕ → V) (T : Finset V) (g : ℕ → V) : Prop where
  left : Region G 79 S f
  right : Region G 79 T g
  core : ∀ i < 10, g i = f (turn79 i)

private theorem turn_bound : ∀ i < 10, turn79 i < 10 ∧ turn79 (turn79 i) = i := by
  decide +kernel

private theorem turn_copy (p : G.Copy (sheet 79).core.rows v) :
    G.Copy (sheet 79).core.rows (v ∘ turn79) := by
  have key : ∀ i < 10, ∀ j ∈ typed (sheet 79).core.rows i,
      turn79 j ∈ typed (sheet 79).core.rows (turn79 i) := by decide +kernel
  have bound : ∀ i ∈ range (sheet 79).core.rows.length,
      turn79 i ∈ range (sheet 79).core.rows.length :=
    fun i hi => mem_range.mpr (turn_bound i (mem_range.mp hi)).1
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact p.verts (mem_image_of_mem _ (bound i hi))
  · intro i hi j hj eq
    have h := congrArg turn79 (p.inj (bound i hi) (bound j hj) eq)
    rw [(turn_bound _ (mem_range.mp hi)).2,(turn_bound _ (mem_range.mp hj)).2] at h
    exact h
  intro i hi x hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  exact p.nb _ (turn_bound _ hi).1 (mem_image_of_mem v (key i hi j hj))

private theorem place79 (z : G.LongStage) (pr : Prior G 79)
    (p : G.Copy (sheet 79).core.rows v) :
    ∃ S f, Region G 79 S f ∧ ∀ i < 10, f i = v i := by
  obtain ⟨S,x,c,h⟩ := place84 z (by decide : 79 < 84) pr p (by omega)
  refine ⟨_,_,⟨z,by decide,pr,c.sub,chart (by decide : 79 < 84) c,?_⟩,?_⟩
  · exact fun a => z.least.bad (c.fill z.cubic (models 79 (by decide)).2 a).paint
  intro i hi
  have H : ∀ j < 10, (sheet 79).chart.getD j (0,0) = (j,0) := by decide +kernel
  change x ((sheet 79).chart.getD i (0,0)) = v i
  rw [H _ hi]
  exact h _ hi

theorem mirror_of_copy (z : G.LongStage) (pr : Prior G 79)
    (p : G.Copy (sheet 79).core.rows v) : ∃ S f T g, Mirror G S f T g := by
  obtain ⟨S,f,a,h⟩ := place79 z pr p
  obtain ⟨T,g,b,j⟩ := place79 z pr (turn_copy p)
  exact ⟨_,_,_,_,a,b,fun i hi => (j i hi).trans (h _ (turn_bound i hi).1).symm⟩

namespace Mirror

theorem swap (m : Mirror G S f T g) : Mirror G T g S f := by
  refine ⟨m.right,m.left,fun i hi => ?_⟩
  rw [m.core _ (turn_bound i hi).1,(turn_bound _ hi).2]

private def spine (f : ℕ → V) := (range 10).image f

private theorem spine_eq (m : Mirror G S f T g) : spine g = spine f := by
  have lift {A B : Finset V} {a b : ℕ → V} (d : Mirror G A a B b) : spine b ⊆ spine a := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rw [d.core _ (mem_range.mp hi)]
    exact mem_image_of_mem _ (mem_range.mpr (turn_bound i (mem_range.mp hi)).1)
  exact Subset.antisymm (lift m) (lift m.swap)

private theorem one_tip (p : Region G 79 S f) (i j : ℕ)
    (h : i < 10 ∧ (typed (row 79) i).card = 3 ∧ typed (row 79) i \ range 10 = {j}) :
    G.nb (f i) \ spine f = {f j} := by
  have hi : i < (row 79).length := lt_trans h.1 (by decide +kernel)
  have wf : WellFormed (row 79) := chartWF p.index
  have h3 : ((G.restrict S).nb (f i)).card = 3 := by
    rw [p.chart.nb _ hi,p.chart.copy.card hi wf,h.2.1]
  rw [← G.restrict_full h3,p.chart.nb _ hi]
  ext x
  rw [mem_sdiff,mem_singleton]
  constructor
  · rintro ⟨hx,hx'⟩
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    have hc : k ∈ typed (row 79) i \ range 10 :=
      mem_sdiff.mpr ⟨hk,fun ha => hx' (mem_image_of_mem _ ha)⟩
    rw [h.2.2,mem_singleton] at hc
    rw [hc]
  rintro rfl
  have hj : j ∈ typed (row 79) i \ range 10 := h.2.2.symm ▸ mem_singleton_self _
  obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
  refine ⟨mem_image_of_mem _ hj,fun hx => ?_⟩
  obtain ⟨k,hk,eq⟩ := mem_image.mp hx
  have le : 10 ≤ (row 79).length := by decide +kernel
  exact hj' (p.chart.inj (range_mono le hk) (wf i hi hj) eq ▸ hk)

private theorem share_tip (m : Mirror G S f T g) (i j k : ℕ)
    (a : i < 10 ∧ (typed (row 79) i).card = 3 ∧ typed (row 79) i \ range 10 = {j})
    (b : turn79 i < 10 ∧ (typed (row 79) (turn79 i)).card = 3 ∧
      typed (row 79) (turn79 i) \ range 10 = {k}) : g j = f k := by
  have h := one_tip m.right i j a
  rw [m.core i a.1,m.spine_eq,one_tip m.left _ k b] at h
  exact (singleton_inj.mp h).symm

theorem ten (m : Mirror G S f T g) : g 10 = f 10 :=
  m.share_tip 2 10 10 (by decide +kernel) (by decide +kernel)

theorem thirteen (m : Mirror G S f T g) : g 13 = f 13 :=
  m.share_tip 6 13 13 (by decide +kernel) (by decide +kernel)

theorem fourteen (m : Mirror G S f T g) : g 14 = f 15 :=
  m.share_tip 8 14 15 (by decide +kernel) (by decide +kernel)

theorem fifteen (m : Mirror G S f T g) : g 15 = f 14 :=
  m.share_tip 9 15 14 (by decide +kernel) (by decide +kernel)

private theorem traded (m : Mirror G S f T g) (i j k : ℕ)
    (a : i < 10 ∧ (typed (row 79) i).card = 3 ∧ typed (row 79) i \ range 10 = {j})
    (b : turn79 i = k ∧ k < 10 ∧ typed (row 79) k ⊆ range 10) :
    G.nb (f k) \ S = {g j} := by
  have h := one_tip m.right i j a
  rw [m.core _ a.1,b.1,m.spine_eq] at h
  rw [← h]
  have le : 10 ≤ (row 79).length := by decide +kernel
  have sub : spine f ⊆ S := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    exact m.left.chart.on_shore (lt_of_lt_of_le (mem_range.mp hu) le)
  ext x
  rw [mem_sdiff,mem_sdiff]
  refine ⟨fun h => ⟨h.1,fun he => h.2 (sub he)⟩,fun h => ⟨h.1,fun he => h.2 ?_⟩⟩
  have hk := lt_of_lt_of_le b.2.1 le
  have e := G.restrict_mem.mpr ⟨m.left.chart.on_shore hk,h.1,he⟩
  rw [m.left.chart.nb k hk] at e
  exact image_mono f b.2.2 e

theorem eleven (m : Mirror G S f T g) : G.nb (f 1) \ S = {g 11} :=
  m.traded 3 11 1 (by decide +kernel) (by decide +kernel)

theorem twelve (m : Mirror G S f T g) : G.nb (f 7) \ S = {g 12} :=
  m.traded 5 12 7 (by decide +kernel) (by decide +kernel)

theorem diff (m : Mirror G S f T g) : T \ S = {g 11,g 12} := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    rw [← G.restrict_verts m.right.sub,m.right.chart.verts] at hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    change i ∈ range 16 at hi
    replace hi := mem_range.mp hi
    by_cases he : i < 10
    · rw [m.core i he] at hn
      exact (hn (m.left.chart.on_shore (lt_trans (turn_bound i he).1 (by decide +kernel)))).elim
    have cases : i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
    · rw [m.ten] at hn
      exact (hn (m.left.chart.on_shore (by decide +kernel))).elim
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_singleton_self _)
    · rw [m.thirteen] at hn
      exact (hn (m.left.chart.on_shore (by decide +kernel))).elim
    · rw [m.fourteen] at hn
      exact (hn (m.left.chart.on_shore (by decide +kernel))).elim
    · rw [m.fifteen] at hn
      exact (hn (m.left.chart.on_shore (by decide +kernel))).elim
  intro x hx
  rw [mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl
  · exact mem_sdiff.mpr ⟨m.right.chart.on_shore (by decide +kernel),
      (mem_sdiff.mp (show g 11 ∈ G.nb (f 1) \ S by rw [m.eleven]; exact mem_singleton_self _)).2⟩
  exact mem_sdiff.mpr ⟨m.right.chart.on_shore (by decide +kernel),
    (mem_sdiff.mp (show g 12 ∈ G.nb (f 7) \ S by rw [m.twelve]; exact mem_singleton_self _)).2⟩

theorem lone (m : Mirror G S f T g) (p : Site G 79 S f B)
    (h : ∃ x, B = {x} ∧ G.nb x = {f 15,f 13,f 10}) :
    Site G 79 T g B ∧ (∃ x, B = {x} ∧ G.nb x = {g 14,g 13,g 10}) ∧
      ¬ (∃ x, B = {x} ∧ G.nb x = {g 15,g 13,g 10}) := by
  obtain ⟨x,rfl,hx⟩ := h
  have nb : G.nb x = {g 14,g 13,g 10} := by rw [m.fourteen,m.thirteen,m.ten,hx]
  have hv := mem_sdiff.mp (p.shore.sub (mem_singleton_self x))
  have hn : x ∉ T := by
    intro ht
    have adj : g 14 ∈ G.nb x := by rw [nb]; exact mem_insert_self _ _
    have he := G.restrict_mem.mpr
      ⟨m.right.chart.on_shore (by decide +kernel : 14 < (row 79).length),G.symm adj,ht⟩
    have e : typed (sheet 79).rows 14 = {8} := by decide +kernel
    rw [m.right.chart.nb 14 (by decide +kernel),e,image_singleton,mem_singleton,
      m.core 8 (by decide)] at he
    exact hv.2 (he.symm ▸ m.left.chart.on_shore (by decide +kernel : turn79 8 < (row 79).length))
  have shore : Part G T {x} := by
    refine ⟨singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hv.1,hn⟩),singleton_nonempty x,?_⟩
    intro y hy z hz _
    rw [mem_singleton] at hy
    rw [hy,nb,mem_insert,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl <;> exact m.right.chart.on_shore (by decide +kernel)
  refine ⟨⟨m.right,p.lower,p.upper,shore,p.fault,p.low,p.high⟩,⟨x,rfl,nb⟩,?_⟩
  rintro ⟨y,eq,hy⟩
  obtain rfl := singleton_inj.mp eq
  have hj : g 14 ∈ G.nb x := by rw [nb]; exact mem_insert_self _ _
  rw [hy,mem_insert,mem_insert,mem_singleton] at hj
  have eq14 {j : ℕ} (hj : j < 16) (h : g 14 = g j) : 14 = j :=
    m.right.chart.inj (mem_range.mpr (by decide +kernel)) (mem_range.mpr hj) h
  rcases hj with h|h|h <;> have := eq14 (by decide) h <;> omega

end Mirror
end Chroma.HighMark
end
