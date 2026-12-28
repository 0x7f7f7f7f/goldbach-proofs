import Conjectures.ArxivProblems.FourHomogeneous.Part07
import Conjectures.ArxivProblems.FourHomogeneous.Part29
import Conjectures.ArxivProblems.FourHomogeneous.Part36
import Conjectures.ArxivProblems.FourHomogeneous.Part38
import Conjectures.ArxivProblems.FourHomogeneous.Part40
import Conjectures.ArxivProblems.FourHomogeneous.Part41
import Conjectures.ArxivProblems.FourHomogeneous.Part43
import Conjectures.ArxivProblems.FourHomogeneous.Part44

/-! Cubic graph colourings. Original proofs by the Codex team. -/

/- FarGate -/
section
namespace Chroma.Ten
open Finset Survey
variable {V : Type} [DecidableEq V]

def Offer (G : Frame V) (P : Core) (v : ℕ → V) : Prop :=
  ∃ i j t w, Extra G P v i j t w ∧ FarArc.Remains P i j t

def Push (G : Frame V) (P : Core) : Prop :=
  ∀ v, G.Copy P.rows v → Offer G P v

def Absent (G : Frame V) (P : Core) : Prop :=
  ∀ v, ¬ G.Copy P.rows v

def Strike (G : Frame V) (d t : ℕ) : Prop :=
  ∀ v, G.Circuit 10 v → ∀ i j, arcGap 10 i j = d → ¬ G.HasEar 10 v i j t

def OuterTri (G : Frame V) (v : ℕ → V) : Prop :=
  ∀ i < 10, ∀ x ∈ G.nb (v i), x ∉ (range 10).image v → G.HasTri x

def Cloud (G : Frame V) (P : Core) (v : ℕ → V) : Prop :=
  P = F10plus → OuterTri G v

end Chroma.Ten
end

/- TenStrikes -/
section
namespace Chroma.Ten
open Finset OS
variable {V : Type} {G : Frame V} {v w : ℕ → V} {i j d t s : ℕ}

namespace Strikes

theorem lower (d5 : d ≤ 5) (pos : 0 < t) (lo : 5 ≤ t+d) (odd : (t+d) % 2 = 1)
    (hb : (d,t) ∉ banList.take s) : minEar s ≤ t := by
  have avoid (r : ℕ) (hr : r ≤ s) : (d,t) ∉ banList.take r := by
    rw [← min_eq_left hr,← List.take_take]
    exact fun hm => hb (List.take_subset _ _ hm)
  unfold minEar
  split
  · exact pos
  split
  · have h := avoid 1 (by omega)
    simp [banList] at h
    omega
  split
  · have h := avoid 3 (by omega)
    simp [banList] at h
    omega
  have h := avoid 5 (by omega)
  simp [banList] at h
  omega

end Strikes

/-- A short ear and a shorter arc give an odd cycle. A triangle here
would touch the original circuit at the first vertex of the ear. -/
theorem slow (hf : G.NoEvenBelow 10) (nt : NoTouch G) (ba : Bans G s) :
    Slow G (minEar s) := by
  rintro v c i j t ⟨w,e⟩
  by_cases big : 4 ≤ t
  · unfold minEar
    split_ifs <;> omega
  obtain ⟨_,_,⟨u,cu,hw,_⟩,_⟩ := e.traces c
  have d5 : arcGap 10 i j ≤ 5 := by unfold arcGap; omega
  have h3 : t + arcGap 10 i j ≠ 3 := by
    intro eq
    obtain ⟨k,hk,he⟩ := hw 0 (Nat.zero_le _)
    rw [eq] at cu hk
    exact nt 10 (by decide) le_rfl v c
      ⟨i,e.left,by rw [← e.first,← he]; exact cu.tri_at hk⟩
  have odd : (t+arcGap 10 i j) % 2 ≠ 0 := fun he => hf _ (by omega) he ⟨u,cu⟩
  have := cu.size
  exact Strikes.lower d5 e.pos (by omega) (by omega) (ba v c i j t ⟨w,e⟩)

namespace Strikes

abbrev Ring (a b : ℕ) : Prop :=
  (a < 10 ∧ b = roll 10 a) ∨ (b < 10 ∧ a = roll 10 b)

theorem ring_edge (c : G.Circuit 10 v) {a b : ℕ} (h : Ring a b) : v b ∈ G.nb (v a) := by
  rcases h with ⟨ha,rfl⟩ | ⟨hb,rfl⟩
  · exact c.edge a ha
  exact G.symm (c.edge b hb)

/-- The internal ear positions get consecutive new labels starting at ten. -/
def pin (d t k : ℕ) := if k = 0 then 0 else if k = t then d else 9+k

abbrev Shape (P : Core) (d t : ℕ) : Prop :=
  P.rows.length = 9+t ∧ ∀ a < P.rows.length, ∀ b ∈ typed P.rows a,
    Ring a b ∨ ∃ k < t, (a = pin d t k ∧ b = pin d t (k+1)) ∨
      (a = pin d t (k+1) ∧ b = pin d t k)

def extend (i : ℕ) (v w : ℕ → V) (a : ℕ) := if a < 10 then v ((a+i) % 10) else w (a-9)

theorem rotate (c : G.Circuit 10 v) (hi : i < 10) :
    G.Circuit 10 (extend i v w) := by
  refine ⟨c.size,?_,?_⟩
  · intro a ha b hb he
    have ha' := mem_range.mp ha
    have hb' := mem_range.mp hb
    simp only [extend,ite_eq_left ha',ite_eq_left hb'] at he
    have h := c.inj (mem_range.mpr (Nat.mod_lt _ (by decide)))
      (mem_range.mpr (Nat.mod_lt _ (by decide))) he
    omega
  intro a ha
  have h : ∀ a < 10, ∀ i < 10, (roll 10 a + i) % 10 = roll 10 ((a+i) % 10) := by decide +kernel
  simp only [extend,ite_eq_left ha,ite_eq_left (roll_lt c.pos a),h a ha i hi]
  exact c.edge _ (Nat.mod_lt _ (by decide))

theorem pinned (e : G.Ear 10 v i j t w) (hd : d < 10) (hj : (d+i) % 10 = j)
    (k : ℕ) (hk : k ≤ t) : extend i v w (pin d t k) = w k := by
  by_cases z : k = 0
  · simpa [extend,pin,z,Nat.mod_eq_of_lt e.left] using e.first.symm
  by_cases l : k = t
  · rw [pin,ite_eq_right z,ite_eq_left l,extend,ite_eq_left hd,hj,l,e.last]
  rw [pin,ite_eq_right z,ite_eq_right l,extend,ite_eq_right (by omega),show 9+k-9 = k by omega]

variable [DecidableEq V] {P : Core}

/-- Attach the ear to the clockwise listing starting at its first vertex. -/
theorem copy_of_ear (sh : Shape P d t) (c : G.Circuit 10 v)
    (e : G.Ear 10 v i j t w) (hd : d < 10) (hj : (d+i) % 10 = j) :
    G.Copy P.rows (extend i v w) := by
  have r := rotate (w := w) c e.left
  have len := sh.1
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    by_cases hm : a < 10
    · exact G.src (r.edge a hm)
    have := mem_range.mp ha
    rw [extend,ite_eq_right hm]
    exact G.src (e.edge _ (by omega))
  · intro a ha b hb eq
    have ua := mem_range.mp ha
    have ub := mem_range.mp hb
    by_cases ha' : a < 10 <;> by_cases hb' : b < 10
    · exact r.inj (mem_range.mpr ha') (mem_range.mpr hb') eq
    · rw [extend,extend,ite_eq_left ha',ite_eq_right hb'] at eq
      exact (e.outside (b-9) (by omega) (by omega) _ (Nat.mod_lt _ (by decide)) eq.symm).elim
    · rw [extend,extend,ite_eq_right ha',ite_eq_left hb'] at eq
      exact (e.outside (a-9) (by omega) (by omega) _ (Nat.mod_lt _ (by decide)) eq).elim
    rw [extend,extend,ite_eq_right ha',ite_eq_right hb'] at eq
    have := e.inj (mem_range.mpr (by omega : a-9 < t+1)) (mem_range.mpr (by omega : b-9 < t+1)) eq
    omega
  intro a ha x hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
  rcases sh.2 a ha b hb with h | ⟨k,hk,h⟩
  · exact ring_edge r h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rw [pinned e hd hj k hk.le,pinned e hd hj (k+1) hk]
  · exact e.edge k hk
  exact G.symm (e.edge k hk)

theorem strike (h : Absent G P) (hd : d < 10) (sh : Shape P d t) : Strike G d t := by
  rintro v c i j gap ⟨w,e⟩
  have sides : (d+i) % 10 = j ∨ (d+j) % 10 = i := by
    have := e.left
    have := e.right
    unfold arcGap Nat.dist at gap
    omega
  rcases sides with eq | eq
  · exact h _ (copy_of_ear sh c e hd eq)
  exact h _ (copy_of_ear sh c e.swap hd eq)

end Strikes

variable [DecidableEq V]

theorem copy10_of_circuit (c : G.Circuit 10 v) : G.Copy F10.rows v := by
  have edges : ∀ a < F10.rows.length, ∀ b ∈ typed F10.rows a, Strikes.Ring a b := by
    decide +kernel
  refine ⟨?_,c.inj,?_⟩
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact G.src (c.edge a (mem_range.mp ha))
  intro a ha x hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
  exact Strikes.ring_edge c (edges a ha b hb)

theorem strike1_of_absent (h : Absent G F1) : Strike G 4 1 :=
  Strikes.strike h (by decide) (by decide +kernel)

theorem strike2_of_absent (h : Absent G F2) : Strike G 3 2 :=
  Strikes.strike h (by decide) (by decide +kernel)

theorem strike3_of_absent (h : Absent G F3) : Strike G 5 2 :=
  Strikes.strike h (by decide) (by decide +kernel)

theorem strike5_of_absent (h : Absent G F5) : Strike G 4 3 :=
  Strikes.strike h (by decide) (by decide +kernel)

theorem strike7_of_absent (h : Absent G F7) : Strike G 2 3 :=
  Strikes.strike h (by decide) (by decide +kernel)

theorem strike8_of_absent (h : Absent G F8) : Strike G 3 4 :=
  Strikes.strike h (by decide) (by decide +kernel)

theorem strike9_of_absent (h : Absent G F9) : Strike G 1 4 :=
  Strikes.strike h (by decide) (by decide +kernel)

end Chroma.Ten
end

/- FarSeven -/
section
namespace Chroma.Ten
open Finset OS
variable {V : Type} [DecidableEq V] {G : Frame V} {v u w : ℕ → V}

namespace SevenGate
variable {m i j t a b q l r : ℕ} {P Q : ℕ → Prop} {f g : ℕ → ℕ}

omit [DecidableEq V] in
/-- Close a path on a pentagon or heptagon along the arc of matching parity.
The only even length still possible is ten. The omitted arc is then an ear
of type (4,1), (3,2), or (5,2) on that ten-cycle. -/
private theorem close_even (hf : G.NoEvenBelow 10) (ba : Bans G 4)
    (C : G.Circuit m v) (hm : m = 5 ∨ m = 7)
    (h : WheelArc m i j l P f) (k : WheelArc m i j r Q g)
    (ends : ∀ s < m, P s → Q s → s = i ∨ s = j)
    (e : G.Ear m v j i t w) (ht : t + m ≤ 12)
    (hs : 3 ≤ l + t) (hlen : l + r = m) (he : (l + t) % 2 = 0) : False := by
  obtain ⟨z,hz,ha,hb,hc,hp,_⟩ := C.arc_split h e
  have D := hz.close hs (hc.trans ha.symm)
  have hr := k.pos
  have ht' : l + t = 10 := by
    by_contra ne
    exact hf _ (by omega) he ⟨z,D⟩
  have ear := C.omitted_ear k (m := l+t) (by omega) (by omega) ha hb
    (by omega) (fun x hx y hy hxy => ends y hy (hp _ hx _ hy hxy))
  rw [ht'] at D ear
  apply ba _ D _ _ _ ear
  have cases : (l = 4 ∧ r = 1) ∨ (l = 6 ∧ r = 1) ∨
      (l = 3 ∧ r = 2) ∨ (l = 5 ∧ r = 2) := by omega
  rcases cases with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> rw [h₁,h₂] <;> decide

omit [DecidableEq V] in
private theorem short_exit (hf : G.NoEvenBelow 10) (ba : Bans G 4)
    (C : G.Circuit m v) (hm : m = 5 ∨ m = 7)
    (e : G.Ear m v i j t w) (lt : i < j) (ht : t + m ≤ 12) : False := by
  have hj := e.right
  have line := WheelArc.line lt hj
  have wrap := WheelArc.wrap lt hj
  obtain ⟨sl,sw⟩ := e.sizes lt
  by_cases he : (j-i+t) % 2 = 0
  · exact close_even hf ba C hm line wrap.rev (by intro s hs h k; omega)
      e.swap ht (by omega) (by omega) he
  exact close_even hf ba C hm wrap line.rev (by intro s hs h k; omega)
    e ht (by omega) (by omega) (by omega)

/-- The two short circuits share all of I and the second circuit also
contains an old vertex omitted by the first. Counting the intersection
bounds the length of an excursion from the first circuit. -/
private theorem collide (hf : G.NoEvenBelow 10) (ba : Bans G 4) (C : G.Circuit 10 v)
    (e : G.HasEar 10 v i j t) (d : G.HasEar 10 v a b q) (I : Finset ℕ) (x : ℕ)
    (hl : 2 * arcGap 10 i j < 10) (hk : 2 * arcGap 10 a b < 10)
    (hm : t + arcGap 10 i j = 5 ∨ t + arcGap 10 i j = 7)
    (hs : 2 ≤ I.card)
    (hc : t + arcGap 10 i j + (q + arcGap 10 a b) ≤ 11 + I.card)
    (hin : ∀ k ∈ I, OnGap 10 i j k ∧ OnGap 10 a b k)
    (hx : OnGap 10 a b x) (hout : ¬ OnGap 10 i j x) : False := by
  obtain ⟨w,e⟩ := e
  obtain ⟨u,d⟩ := d
  obtain ⟨z,A,_,za⟩ := e.gap_circuit C hl
  obtain ⟨y,B,_,yb⟩ := d.gap_circuit C hk
  have sub : I ⊆ range 10 := fun k h => mem_range.mpr (hin k h).1.1
  have shared : I.image v ⊆
      (range (q + arcGap 10 a b)).image y ∩ (range (t + arcGap 10 i j)).image z := by
    intro s h
    obtain ⟨k,hk,rfl⟩ := mem_image.mp h
    obtain ⟨ha,hb⟩ := hin k hk
    exact mem_inter.mpr ⟨(yb _ hb.1).mpr hb,(za _ ha.1).mpr ha⟩
  have size := card_le_card shared
  rw [card_image_of_injOn (C.inj.mono (coe_subset.mpr sub))] at size
  obtain ⟨p,r,s,⟨w,g⟩,le⟩ := A.exit_ear B (hs.trans size)
    (fun h => hout ((za _ hx.1).mp (h ((yb _ hx.1).mpr hx))))
  rcases lt_or_gt_of_ne g.ne with h|h
  · exact short_exit hf ba A hm g h (by omega)
  exact short_exit hf ba A hm g.swap h (by omega)

/-- Append the two internal vertices of a three-step path. -/
private def attach (v w : ℕ → V) (n k : ℕ) : V :=
  if k < n then v k else if k = n then w 1 else w 2

omit [DecidableEq V] in
private theorem attach_inj {n : ℕ} (h : Set.InjOn v (↑(range n) : Set ℕ))
    (out : ∀ k, 0 < k → k < 3 → ∀ x < n, w k ≠ v x) (ne : w 1 ≠ w 2) :
    Set.InjOn (attach v w n) (↑(range (n+2)) : Set ℕ) := by
  intro x hx y hy eq
  have hx' := mem_range.mp hx
  have hy' := mem_range.mp hy
  unfold attach at eq
  split_ifs at eq with h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  · exact h (mem_range.mpr h₁) (mem_range.mpr h₂) eq
  · exact (out 1 (by decide) (by decide) _ h₁ eq.symm).elim
  · exact (out 2 (by decide) (by decide) _ h₁ eq.symm).elim
  · exact (out 1 (by decide) (by decide) _ (by omega) eq).elim
  · omega
  · exact (ne eq).elim
  · exact (out 2 (by decide) (by decide) _ (by omega) eq).elim
  · exact (ne eq.symm).elim
  omega

private def added (n a b : ℕ) (p : ℕ → ℕ → Prop) (i j : ℕ) : Prop :=
  (i < n ∧ j < n ∧ p i j) ∨
    (i = a ∧ j = n) ∨ (i = n ∧ j = n+1) ∨ (i = n+1 ∧ j = b)

private theorem extend {n : ℕ} {s : Table} {p : ℕ → ℕ → Prop}
    (inj : Set.InjOn v (↑(range n) : Set ℕ))
    (orig : ∀ i < n, ∀ j < n, p i j → v j ∈ G.nb (v i))
    (ha : a < n) (hb : b < n) (hw : w 0 = v a) (hw' : w 3 = v b)
    (path : ∀ k < 3, w (k+1) ∈ G.nb (w k))
    (out : ∀ k, 0 < k → k < 3 → ∀ x < n, w k ≠ v x)
    (len : s.length = n+2) (full : ∀ i < s.length, (typed s i).Nonempty)
    (cov : ∀ i < s.length, ∀ j ∈ typed s i, added n a b p i j ∨ added n a b p j i) :
    ∃ u, G.Copy s u ∧ ∀ i < n, u i = v i := by
  let u := attach v w n
  have eq (i : ℕ) (hi : i < n) : u i = v i := ite_eq_left hi
  have eq₁ : u n = w 1 := by simp [u,attach]
  have eq₂ : u (n+1) = w 2 := by simp [u,attach]
  have edges (i j : ℕ) (h : added n a b p i j) : u j ∈ G.nb (u i) := by
    rcases h with ⟨hi,hj,hp⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [eq i hi,eq j hj]
      exact orig i hi j hj hp
    · rw [eq _ ha,eq₁,← hw]
      exact path 0 (by decide)
    · rw [eq₁,eq₂]
      exact path 1 (by decide)
    rw [eq _ hb,eq₂,← hw']
    exact path 2 (by decide)
  have adj (i : ℕ) (hi : i < s.length) (j : ℕ) (hj : j ∈ typed s i) :
      u j ∈ G.nb (u i) :=
    (cov i hi j hj).elim (edges i j) (fun e => G.symm (edges j i e))
  refine ⟨u,⟨?_,?_,?_⟩,eq⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj⟩ := full i (mem_range.mp hi)
    exact G.src (adj i (mem_range.mp hi) j hj)
  · rw [len]
    exact attach_inj inj out (G.ne (path 1 (by decide)))
  intro i hi x hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  exact adj i hi j hj

private theorem rim (c : G.Copy F7.rows v) : G.Circuit 10 v := by
  have adj : ∀ i < 10, roll 10 i ∈ typed F7.rows i := by decide +kernel
  exact ⟨by decide,c.inj.mono (range_mono (by decide)),
    fun i hi => c.nb i (show i < 12 by omega) (mem_image_of_mem v (adj i hi))⟩

private theorem sixth (c : G.Copy F7.rows v) (e : Extra G F7 v 5 7 3 w) :
    ∃ u, G.Copy F6.rows u := by
  obtain ⟨u,copy,_⟩ := extend (n := 12) (p := fun i j => j ∈ typed F7.rows i)
    (s := F6.rows) c.inj (fun i hi _ _ h => c.nb i hi (mem_image_of_mem v h))
    (by decide) (by decide) e.first e.last e.edge e.outside rfl (by decide +kernel)
    (by unfold added; decide +kernel)
  exact ⟨u,copy⟩

private def rot (i : ℕ) := (i+3) % 10

private theorem shift (C : G.Circuit 10 v) (e : G.HasEar 10 v 3 5 3) :
    ∃ u, G.Copy F7.rows u ∧ ∀ i < 10, u i = v (rot i) := by
  obtain ⟨w,e⟩ := e
  have inv : ∀ i < 10, rot i < 10 ∧ (rot i + 7) % 10 = i := by decide +kernel
  have shift_inj : Set.InjOn (fun i => v (rot i)) (↑(range 10) : Set ℕ) := by
    intro i hi j hj eq
    obtain ⟨hi',hi''⟩ := inv i (mem_range.mp hi)
    obtain ⟨hj',hj''⟩ := inv j (mem_range.mp hj)
    have h := C.inj (mem_range.mpr hi') (mem_range.mpr hj') eq
    rw [h,hj''] at hi''
    exact hi''.symm
  refine extend (n := 10) (a := 0) (b := 2) (p := fun i j => j = roll 10 i)
    (s := F7.rows) (w := w) shift_inj ?_ (by decide) (by decide) e.first e.last e.edge
    (fun k hk hk' x hx => e.outside k hk hk' _ (inv x hx).1)
    rfl (by decide +kernel) (by unfold added; decide +kernel)
  rintro i hi j _ rfl
  have step : ∀ i < 10, rot (roll 10 i) = roll 10 (rot i) := by decide +kernel
  rw [step i hi]
  exact C.edge _ (inv i hi).1

private def rev (i : ℕ) := if i < 10 then (12-i) % 10 else 21-i

private theorem mirror (c : G.Copy F7.rows v) :
    G.Copy F7.rows (fun i => v (rev i)) := by
  have inv : ∀ i < 12, rev i < 12 ∧ rev (rev i) = i := by decide +kernel
  have adj : ∀ i < 12, ∀ j ∈ typed F7.rows i, rev j ∈ typed F7.rows (rev i) := by
    decide +kernel
  constructor
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact c.verts (mem_image_of_mem v (mem_range.mpr (inv i (mem_range.mp hi)).1))
  · intro i hi j hj e
    obtain ⟨hi',hi''⟩ := inv i (mem_range.mp hi)
    obtain ⟨hj',hj''⟩ := inv j (mem_range.mp hj)
    have eq := c.inj (mem_range.mpr hi') (mem_range.mpr hj') e
    rw [eq,hj''] at hi''
    exact hi''.symm
  intro i hi x hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  exact c.nb _ (inv i hi).1 (mem_image_of_mem v (adj i hi j hj))

omit [DecidableEq V] in
private theorem transport (e : G.HasEar 10 u i j t) (ht : t ≠ 1)
    (ha : a < 10) (hb : b < 10) (ne : a ≠ b) (eq : u i = v a) (eq' : u j = v b)
    (cover : ∀ k < 10, ∃ x < 10, u x = v k) : G.HasEar 10 v a b t := by
  obtain ⟨w,e⟩ := e
  refine ⟨w,ha,hb,ne,e.pos,e.first.trans eq,e.last.trans eq',e.inj,e.edge,?_,by omega⟩
  intro k hk hk' y hy h
  obtain ⟨x,hx,hxy⟩ := cover y hy
  exact e.outside k hk hk' _ hx (h.trans hxy.symm)

omit [DecidableEq V] in
private theorem ear (e : Extra G F7 v i j t w) (hi : i < 10) (hj : j < 10)
    (ht : t ≠ 1) : G.HasEar 10 v i j t :=
  ⟨w,hi,hj,e.ne,e.pos,e.first,e.last,e.inj,e.edge,
    fun k hk hk' x hx => e.outside k hk hk' x (show x < 12 by omega),by omega⟩

private theorem offer (h6 : Absent G F6) (p : Push G F7) (c : G.Copy F7.rows v) :
    G.HasEar 10 v 4 7 4 ∨ G.HasEar 10 v 7 9 3 := by
  obtain ⟨i,j,t,w,e,r⟩ := p _ c
  rcases r with ⟨bad,_⟩|⟨bad,_⟩|⟨bad,_⟩|⟨_,h⟩
  · exact ((by decide +kernel : F7 ≠ F2) bad).elim
  · exact ((by decide +kernel : F7 ≠ F3) bad).elim
  · exact ((by decide +kernel : F7 ≠ F5) bad).elim
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact .inl (ear e (by decide) (by decide) (by decide))
  · obtain ⟨u,f⟩ := sixth c e
    exact (h6 _ f).elim
  exact .inr (ear e (by decide) (by decide) (by decide))

private theorem mirrored_offer (h6 : Absent G F6) (p : Push G F7)
    (c : G.Copy F7.rows v) : G.HasEar 10 v 5 8 4 ∨ G.HasEar 10 v 3 5 3 := by
  have cover (k : ℕ) (hk : k < 10) : ∃ x < 10, v (rev x) = v k := by
    have inv : ∀ i < 10, rev i < 10 ∧ rev (rev i) = i := by decide +kernel
    exact ⟨rev k,(inv k hk).1,congrArg v (inv k hk).2⟩
  rcases offer h6 p (mirror c) with h|h
  · obtain ⟨w,e⟩ := transport (a := 8) (b := 5) (v := v) h
      (by decide) (by decide) (by decide) (by decide) rfl rfl cover
    exact .inl ⟨_,e.swap⟩
  obtain ⟨w,e⟩ := transport (a := 5) (b := 3) (v := v) h
    (by decide) (by decide) (by decide) (by decide) rfl rfl cover
  exact .inr ⟨_,e.swap⟩

private instance decGap (n i j k : ℕ) : Decidable (OnGap n i j k) := by
  unfold OnGap
  infer_instance

/-- Both reflected offers must be pentagons. Two heptagons have three
common rim vertices. In a mixed pair there are two common rim vertices. -/
private theorem force (hf : G.NoEvenBelow 10) (ba : Bans G 4) (h6 : Absent G F6)
    (p : Push G F7) (c : G.Copy F7.rows v) : G.HasEar 10 v 3 5 3 ∧ G.HasEar 10 v 7 9 3 := by
  have C := rim c
  rcases offer h6 p c with b4|a7
  · rcases mirrored_offer h6 p c with b5|a3
    · exact (collide hf ba C b4 b5 {5,6,7} 8 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide +kernel) (by decide) (by decide)).elim
    exact (collide hf ba C a3 b4 {4,5} 6 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide) (by decide)).elim
  rcases mirrored_offer h6 p c with b5|a3
  · exact (collide hf ba C a7 b5 {7,8} 5 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide) (by decide)).elim
  exact ⟨a3,a7⟩

/-- Shift three positions and use the first forced pentagon once more. -/
private theorem finish (hf : G.NoEvenBelow 10) (ba : Bans G 4) (h6 : Absent G F6)
    (p : Push G F7) (c : G.Copy F7.rows v) : False := by
  have C := rim c
  obtain ⟨a3,a7⟩ := force hf ba h6 p c
  obtain ⟨u,d,lab⟩ := shift C a3
  have cover (k : ℕ) (hk : k < 10) : ∃ x < 10, u x = v k := by
    have inv : ∀ i < 10, (i+7) % 10 < 10 ∧ rot ((i+7) % 10) = i := by decide +kernel
    exact ⟨_,(inv k hk).1,(lab _ (inv k hk).1).trans (congrArg v (inv k hk).2)⟩
  have a6 : G.HasEar 10 v 6 8 3 := transport (force hf ba h6 p d).1 (by decide)
    (by decide) (by decide) (by decide) (lab _ (by decide)) (lab _ (by decide)) cover
  exact collide hf ba C a6 a7 {7,8} 9 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide) (by decide)

end SevenGate

theorem strike7 (_H : G.LongStage) (hf : G.NoEvenBelow 10) (_nt : NoTouch G)
    (ba : Bans G 4) (h6 : Absent G F6) (p : Push G F7) : Absent G F7 := by
  exact fun _ c => SevenGate.finish hf ba h6 p c

end Chroma.Ten
end

/- PairSignal -/
section
namespace Chroma.Survey

def Signal (e : ℕ → ℕ) (f : Columns) : Prop :=
  ∃ i < 2, e i = 0 ∧ e (1-i) = 1 ∧ ∃ j < 2, ∃ m : ℕ,
    ((f i 0 = ⟨m,.tail⟩ ∧ f (1-i) j = ⟨m+7,.mid⟩ ∧ f (1-i) (1-j) = ⟨m+8,.mid⟩) ∨
     (f i 0 = ⟨m+8,.tail⟩ ∧ f (1-i) j = ⟨m,.mid⟩ ∧ f (1-i) (1-j) = ⟨m+1,.mid⟩))

end Chroma.Survey
end

/- PaneTickets -/
section
namespace Chroma.Frame
open Finset Survey
variable {V : Type} [DecidableEq V] {G : Frame V} {S B : Finset V}
  {k m q : ℕ} {v w : ℕ → V} {g : ℕ → ℕ → V}
  {a : V → Name} {K : Name → Prop} {P : Accept}

/-- Each contact has one exit to S, with a second distinct exit for a leaf. -/
theorem EndShore.tickets (h : G.EndShore S B m) (hc : G.Cubic)
    (p : (G.restrict B).Pane k v w) : ∃ g, G.Tickets S B k v w g := by
  have pick (i : ℕ) : ∃ x y, i < k →
      x ∈ G.nb (w i) ∩ S ∧ y ∈ G.nb (w i) ∩ S ∧ (Pane.extra v w i = 1 → x ≠ y) := by
    by_cases hi : i < k
    · obtain ⟨hw,hb⟩ := mem_inter.mp (p.w_mem hi)
      have hd := card_sdiff_add_card_inter (G.nb (w i)) B
      rw [← G.restrict_nb hb,hc _ hw] at hd
      have sub : G.nb (w i) \ B ⊆ G.nb (w i) ∩ S := by
        intro y hy
        obtain ⟨e,h'⟩ := mem_sdiff.mp hy
        exact mem_inter.mpr ⟨e,h.outside _ hb _ e h'⟩
      rcases p.contact i hi with ⟨he,hd'⟩ | ⟨_,_,hd'⟩
      · rw [he] at hd'
        obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (G.nb (w i) \ B).card by omega)
        exact ⟨x,x,fun _ => ⟨sub hx,sub hx,by simp [Pane.extra,he]⟩⟩
      obtain ⟨x,y,hx,hy,ne⟩ := one_lt_card_iff.mp
        (show 1 < (G.nb (w i) \ B).card by omega)
      exact ⟨x,y,fun _ => ⟨sub hx,sub hy,fun _ => ne⟩⟩
    exact ⟨w i,w i,fun hi' => (hi hi').elim⟩
  choose x y hxy using pick
  refine ⟨fun i j => if j = 0 then x i else y i,p,?_,fun i hi => (hxy i hi).2.2⟩
  intro i hi j _
  split
  · exact (hxy i hi).1
  exact (hxy i hi).2.1

private theorem Detailed.pair_zero (d : G.Detailed S B a K P m)
    {u x y : V} (hu : u ∈ B) (hx : x ∈ G.nb u ∩ S) (hy : y ∈ G.nb u ∩ S)
    (ne : x ≠ y) : P (a x) (a y) 0 false := by
  have z : G.Guided B u u 0 false :=
    ⟨fun _ => u,rfl,rfl,fun _ _ => hu,by intros; omega,by intros; omega,by simp⟩
  exact d.2 ⟨u,hu,x,hx,u,hu,y,hy,.inr ne,rfl,rfl,z⟩ (Nat.zero_le _) (fun _ => Nat.zero_le _)

theorem EndShore.single (h : G.EndShore S B m) (hc : G.Cubic)
    (d : G.Detailed S B a K P m) (hb : (G.restrict B).verts.card = 1) :
    ∃ u x y z, u ∈ B ∧ x ∈ G.nb u ∩ S ∧ y ∈ G.nb u ∩ S ∧ z ∈ G.nb u ∩ S ∧
      Single K P (a x) (a y) (a z) := by
  rw [G.restrict_verts (h.sub.trans sdiff_subset)] at hb
  obtain ⟨u,hu⟩ := card_eq_one.mp hb
  have ub : u ∈ B := by rw [hu]; simp
  have sub : G.nb u ⊆ S :=
    fun z hz => h.outside _ ub _ hz (by rw [hu,mem_singleton]; exact (G.ne hz).symm)
  have hd : (G.nb u ∩ S).card = 3 := by
    rw [inter_eq_left.mpr sub,hc u (mem_sdiff.mp (h.sub ub)).1]
  obtain ⟨x,y,z,hxy,hxz,hyz,e⟩ := card_eq_three.mp hd
  have hx : x ∈ G.nb u ∩ S := by rw [e]; simp
  have hy : y ∈ G.nb u ∩ S := by rw [e]; simp
  have hz : z ∈ G.nb u ∩ S := by rw [e]; simp
  exact ⟨u,x,y,z,ub,hx,hy,hz,d.1 _ ub _ hx,d.1 _ ub _ hy,d.1 _ ub _ hz,
    d.pair_zero ub hx hy hxy,d.pair_zero ub hx hz hxz,d.pair_zero ub hy hz hyz⟩

/-- A path starting at a contact visits its supporting vertex immediately
or after one edge, since a leaf has a unique neighbour within B. -/
private theorem Contact.guide {x y z : V} {r : ℕ} {tri : Bool}
    (c : (G.restrict B).Contact x y) (hp : G.TrailIn B y z r) (hr : 0 < r)
    (ht : tri = true → G.InTriangle B x) : G.Guided B y z r tri := by
  obtain ⟨p,h0,he,hm,hi,ha⟩ := hp
  refine ⟨p,h0,he,hm,hi,ha,fun h => ?_⟩
  rcases c with ⟨e,_⟩|⟨e,_,hd⟩
  · exact ⟨0,Nat.zero_le _,by rw [h0,← e]; exact ht h⟩
  have h1 : p 1 ∈ G.nb y := h0 ▸ ha 0 hr
  have hy : y ∈ B := (G.restrict_mem.mp e).2.2
  have eq : p 1 = x := card_le_one_iff.mp hd.le
    (G.restrict_mem.mpr ⟨hy,h1,hm 1 hr⟩) ((G.restrict B).symm e)
  exact ⟨1,hr,by rw [eq]; exact ht h⟩

theorem Tickets.scan (t : G.Tickets S B k v w g) (d : G.Detailed S B a K P m)
    (hk : k ≤ m) (hq : q = 0 ∨ (k ≤ q ∧ q ≤ m ∧ (G.restrict B).Circuit q v)) :
    Scan K P k q (Pane.extra v w) (capture a g) := by
  have wb (i : ℕ) (hi : i < k) := (mem_inter.mp (t.pane.w_mem hi)).2
  have width (i : ℕ) (_ : i < k) : Pane.extra v w i ≤ 1 := by
    unfold Pane.extra
    split <;> decide
  refine ⟨width,fun i hi s hs => d.1 _ (wb i hi) _ (t.hit i hi s hs),?_,?_⟩
  · intro i hi he
    exact d.pair_zero (wb i hi) (t.hit i hi 0 (Nat.zero_le _)) (t.hit i hi 1 he.ge) (t.ne i hi he)
  intro i hi j hj hij s hs u hu
  have start : (q == 3) = true → G.InTriangle B (v i) := by
    intro h
    have eq := beq_iff_eq.mp h
    obtain ⟨hki,_,c⟩ := hq.resolve_left (by omega)
    rw [eq] at c hki
    obtain ⟨x,hx,y,hy,hxy⟩ := c.tri_at (hi.trans_le hki)
    have hb := (G.restrict_mem.mp hx).1
    rw [G.restrict_nb hb] at hx hy
    exact ⟨hb,x,hx,y,hy,G.restrict_sub B _ hxy⟩
  have check {r : ℕ} (p : G.TrailIn B (w i) (w j) r) (hr : 0 < r)
      (bound : r ≤ m + 1) (small : q = 3 → r ≤ 4) :
      P (a (g i s)) (a (g j u)) r (q == 3) := by
    have ne : w i ≠ w j :=
      fun e => hij.ne (t.pane.w_inj (mem_range.mpr hi) (mem_range.mpr hj) e)
    exact d.2 ⟨_,wb i hi,_,t.hit i hi s hs,_,wb j hj,_,t.hit j hj u hu,.inl ne,rfl,rfl,
      (t.pane.contact i hi).guide p hr start⟩ bound (fun e => small (beq_iff_eq.mp e))
  have wi := width i hi
  have wj := width j hj
  have k3 : q = 3 → k ≤ 3 := by rcases hq with h|⟨h,_⟩ <;> omega
  refine ⟨check (t.pane.trail_line hi hj hij) (by omega) (by omega) (by omega),fun h => ?_⟩
  obtain ⟨hki,hqm,c⟩ := hq.resolve_left h
  exact check (t.pane.trail_wrap c hi hj hij (hj.trans_le hki)) (by omega) (by omega) (by omega)

end Chroma.Frame
end

/- SurveyStart -/
section
namespace Chroma
open Finset Survey TriWord

variable {V : Type} [DecidableEq V] {G : Frame V} {n : ℕ}
    {S B : Finset V} {v : ℕ → V} {s : Script} {f : ℕ × ℕ → V} {a : V → Name}

theorem TriWord.Plan.place (p : Plan G n v s) (h : G.LongStage) :
    ∃ S f, Placed G n v s S f :=
  p.placed_of_pieces h fun _ hk => p.piece_at h hk

theorem TriWord.Placed.end_attached (z : Placed G n v s S f) (h : G.LongStage)
    {L k : ℕ} (hf : G.NoEvenBelow L) (hk : k ≤ L - 2) : ∃ B, G.EndShore S B k := by
  have first : (0,0) ∈ cells s := Area.coordinates.mpr
    ⟨by have := z.long;omega,(partAt s 0).head_lt⟩
  have pos : 0 < S.card := by
    rw [z.cover]
    exact card_pos.mpr ⟨_,mem_image_of_mem f first⟩
  exact h.end_shore z.sub pos (fun he => h.least.bad (z.fill h.cubic z.plan.active he).paint) hf hk

private theorem survey_cut {i j : Name} {r : ℕ} {tri : Bool}
    (p : Plan G n v s) (H : G.LongStage) (hf : G.NoEvenBelow 12)
    (u : G.Outlines n v i j r tri) : FixedOne s i j r tri := by
  constructor
  · intro h
    obtain ⟨g,w,e,gu,_⟩ := u false h
    have ha := e.try_path H p hf g gu
    exact ha h
  intro h
  obtain ⟨g,w,e,gu,_⟩ := u true h
  have ha := e.try_path H p hf g gu
  rw [show i.size true + j.height + r =
    i.height + j.height + r + i.kind.grow by
      unfold Name.size
      simp only [ite_true]
      omega] at ha
  exact ha h

theorem TriWord.Placed.fixed (z : Placed G n v s S f) (H : G.LongStage)
    (hn : 11 ≤ n) (hf : G.NoEvenBelow 12) (tags : Tags s f a) (hb : B ⊆ G.verts \ S) :
    G.Detailed S B a (Fixed s) (FixedFit s) 5 := by
  refine ⟨z.test_legal H tags hb,?_⟩
  intro i j r tri p hr _
  unfold FixedFit
  split
  next he => exact z.same_root H hf hn tags hb p he hr
  next he =>
    obtain ⟨u,w⟩ := z.both_outlines H tags hb p he
    exact ⟨survey_cut z.plan H hf u,survey_cut z.plan H hf w⟩

end Chroma
end

/- MiniFit -/
section
namespace Chroma.TriWord.Placed
open Finset Survey Frame.RootLoop
variable {V : Type} [DecidableEq V] {G : Frame V} {n r : ℕ}
    {S B : Finset V} {v : ℕ → V} {s : Script} {f : ℕ × ℕ → V} {a : V → Name}
    {i j : Name} {tri : Bool}

/-- The pentagonal return and the port two positions earlier share row 7. -/
private theorem pent_rows (t : Part) : ∀ b ∈ t.tops, ∀ c ∈ t.tops,
    t.kind b = .pent → (t.routes b).getLastD 0 = (t.routes c).getLastD 0 + 2 →
      b ≠ c ∧ 7 < t.rows.length ∧ 7 ∈ t.inner b ∧ 7 ∈ t.inner c := by
  cases t <;> decide +kernel

private theorem pent_length (z : Placed G n v s S f) (H : G.LongStage)
    (hf : G.NoEvenBelow 10) (tags : Tags s f a) (hb : B ⊆ G.verts \ S)
    (p : G.PortsAt S B a i j r tri) (hp : i.kind = .pent) (he : i.root = j.root + 2) :
    r % 2 = 1 ∨ 6 ≤ r := by
  obtain ⟨k,b,l,c,q,q',rfl,rfl,u,_,w,_,hx,hy,_,path⟩ := z.ports_at H tags hb p
  have hz := q.way_zone true
  rw [Name.site,ite_eq_left rfl,hp,Role.redirect,he,Nat.add_sub_cancel] at hz
  obtain rfl := hz.unique q'.root_zone q.blk q'.blk
  have top := (partAt s k).row_spec
  obtain ⟨ne,lt,eb,ec⟩ := pent_rows _ _ ((top b q.bound).2 q.hole)
    _ ((top c q'.bound).2 q'.hole) hp (Nat.add_left_cancel (he.trans (Nat.add_assoc ..)))
  have h := z.block k q.blk
  have diff : f (k,b) ≠ f (k,c) := fun e => ne (h.inj b q.bound c q'.bound e)
  obtain ⟨g,hg,_⟩ := via_two (of_guided path) hb
    (mem_inter.mpr ⟨hx,z.cell q.blk q.bound⟩) (mem_inter.mpr ⟨hy,z.cell q.blk q'.bound⟩)
    diff (z.cell q.blk lt) ((h.row b q.bound 7 lt).mpr eb) ((h.row c q'.bound 7 lt).mpr ec)
  by_cases hr : 6 ≤ r
  · exact .inr hr
  have : (r+4) % 2 ≠ 0 := fun e => hf _ (by omega) e ⟨g,hg⟩
  omega

private theorem mini_cut (z : Placed G n v s S f) (H : G.LongStage)
    (hf : G.NoEvenBelow 10) (tags : Tags s f a) (hb : B ⊆ G.verts \ S)
    (p : G.PortsAt S B a i j r tri) (u : G.Outlines n v i j r tri) : NearOne s i j r tri := by
  refine ⟨?_,?_,z.pent_length H hf tags hb p⟩
  · intro h
    obtain ⟨g,w,e,gu,_⟩ := u false h
    exact e.try_path_limit H z.plan hf g gu h
  intro h
  obtain ⟨g,w,e,gu,_⟩ := u true h
  have ha := e.try_path_limit H z.plan hf g gu
  rw [show i.size true + j.height + r =
    i.height + j.height + r + i.kind.grow by
      unfold Name.size
      simp only [ite_true]
      omega] at ha
  exact ha h

theorem mini (z : Placed G n v s S f) (H : G.LongStage)
    (hn : 9 ≤ n) (hf : G.NoEvenBelow 10) (reg : Regular s) (tags : Tags s f a)
    (hb : B ⊆ G.verts \ S) : G.Detailed S B a (Fixed s) (NearFit s) 7 := by
  refine ⟨z.test_legal H tags hb,?_⟩
  intro i j r tri p hr ht
  unfold NearFit
  split
  next he => exact z.same_root_near H hf hn reg tags hb p he hr ht
  next he =>
    obtain ⟨u,w⟩ := z.both_outlines H tags hb p he
    exact ⟨z.mini_cut H hf tags hb p u,z.mini_cut H hf tags hb p.swap w⟩

end Chroma.TriWord.Placed
end

/- DuoView -/
section
namespace Chroma.Survey.Mini
open Finset TriWord
variable {V : Type} [DecidableEq V]

def AtRoots (s : Script) (f : ℕ × ℕ → V) (x : ℕ → V) : Prop :=
  ∀ k j, Port s k j → x (tag s k j).root = f (k,j)

def arm (p : Key) (i : ℕ) : ℕ × ℕ := if i = 0 then p.1 else p.2

def ends (p : Key) (i : ℕ) := if (arm p i).1 = (arm p i).2 then i else i+3

def points (p : Key) : Finset ℕ := insert (ends p 0) (insert (ends p 1) (range 3))

structure Panel (G : Frame V) (x : ℕ → V) (p : Key) (u : ℕ → V) : Prop where
  inj : Set.InjOn u (↑(points p) : Set ℕ)
  side : ∀ i < 3, ∀ j < 3, i ≠ j → u j ∈ G.nb (u i)
  branch : ∀ i < 2, (arm p i).1 ≠ (arm p i).2 → u (i+3) ∈ G.nb (u i)
  low : ∀ i < 2, x (arm p i).1 ∈ G.nb (u (ends p i))
  high : ∀ i < 2, x (arm p i).2 ∈ G.nb (u (ends p i))

structure Scene (G : Frame V) (S : Finset V) (x : ℕ → V)
    (p q : Key) (u y : ℕ → V) : Prop where
  one : Panel G x p u
  two : Panel G x q y
  left : Disjoint ((points p).image u) S
  right : Disjoint ((points q).image y) S
  apart : Disjoint ((points p).image u) ((points q).image y)

def Shown (G : Frame V) (s : Script) (S : Finset V) (f : ℕ × ℕ → V) : Prop :=
  ∃ x, AtRoots s f x ∧ ∃ p ∈ residual s, ∃ q ∈ residual s, ∃ u y, Scene G S x p q u y

end Chroma.Survey.Mini
end

/- DuoMap -/
section
namespace Chroma.Survey.Mini.Duo
open TriWord Finset

/-- A block cell, or a point on one of the two disjoint triangular leaves. -/
inductive Node
  | a (k j : ℕ)
  | l (i : ℕ)
  | r (i : ℕ)
  deriving DecidableEq

def live (s : Script) (p q : Key) : Node → Bool
  | .a k j => decide (k < s.length ∧ j < (partAt s k).rows.length)
  | .l i => decide (i ∈ points p)
  | .r i => decide (i ∈ points q)

def socket (p : Key) (i z r : ℕ) : Bool :=
  decide (z = ends p i ∧ (r = (arm p i).1 ∨ r = (arm p i).2))

def plug (s : Script) (p : Key) (k j z : ℕ) : Bool :=
  decide (k < s.length ∧ j < (partAt s k).rows.length ∧ 0 < (partAt s k).room j) &&
    (socket p 0 z (tag s k j).root || socket p 1 z (tag s k j).root)

def side (p : Key) (i j : ℕ) : Bool :=
  decide ((i < 3 ∧ j < 3 ∧ i ≠ j) ∨
    (i < 2 ∧ (arm p i).1 ≠ (arm p i).2 ∧ j = i+3) ∨
    (j < 2 ∧ (arm p j).1 ≠ (arm p j).2 ∧ i = j+3))

def link (s : Script) (p q : Key) : Node → Node → Bool
  | .a k i, .a t j => decide (k < s.length ∧ i < (partAt s k).rows.length ∧
      (t,j) ∈ inside s id k i)
  | .a k i, .l j | .l j, .a k i => plug s p k i j
  | .a k i, .r j | .r j, .a k i => plug s q k i j
  | .l i, .l j => side p i j
  | .r i, .r j => side q i j
  | _, _ => false

variable {V : Type} {G : Frame V} {S : Finset V}
  {s : Script} {p q : Key} {f : ℕ × ℕ → V} {x u y : ℕ → V}

structure Model (G : Frame V) (s : Script) (p q : Key) (F : Node → V) : Prop where
  mem : ∀ a, live s p q a → F a ∈ G.verts
  inj : ∀ a, live s p q a → ∀ b, live s p q b → F a = F b → a = b
  step : ∀ a b, link s p q a b → F b ∈ G.nb (F a)

private theorem cell {k j : ℕ} (h : live s p q (.a k j)) : (k,j) ∈ cells s := by
  obtain ⟨hk,hj⟩ := of_decide_eq_true h
  exact mem_biUnion.mpr ⟨k,mem_range.mpr hk,mem_image_of_mem _ (mem_range.mpr hj)⟩

private theorem leaf (L : Panel G x p u) {i : ℕ} (h : i ∈ points p) : u i ∈ G.verts := by
  simp only [points,mem_insert,mem_range] at h
  rcases h with rfl|rfl|hi
  · exact G.src (L.low 0 (by decide))
  · exact G.src (L.low 1 (by decide))
  by_cases e : i = 0
  · exact G.src (L.side i hi 1 (by decide) (by omega))
  exact G.src (L.side i hi 0 (by decide) e)

private theorem leaf_edge (L : Panel G x p u) {i j : ℕ} (h : side p i j) :
    u j ∈ G.nb (u i) := by
  rcases of_decide_eq_true h with ⟨hi,hj,hn⟩|⟨hi,hn,rfl⟩|⟨hj,hn,rfl⟩
  · exact L.side i hi j hj hn
  · exact L.branch i hi hn
  exact G.symm (L.branch j hj hn)

private theorem port_edge (L : Panel G x p u) (R : AtRoots s f x)
    {k j z : ℕ} (h : plug s p k j z) : f (k,j) ∈ G.nb (u z) := by
  simp only [plug, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hk,hj,hr⟩,hz⟩ := h
  rw [← R k j ⟨hk,hj,hr⟩]
  have ok (i : ℕ) (hi : i < 2) (e : socket p i z (tag s k j).root) :
      x (tag s k j).root ∈ G.nb (u z) := by
    obtain ⟨rfl,e|e⟩ := of_decide_eq_true e
    · rw [e]; exact L.low i hi
    rw [e]; exact L.high i hi
  exact hz.elim (ok 0 (by decide)) (ok 1 (by decide))

variable [DecidableEq V]

private theorem cell_edge (A : Area G s S f) {k i t j : ℕ}
    (h : link s p q (.a k i) (.a t j)) : f (t,j) ∈ G.nb (f (k,i)) := by
  obtain ⟨hk,hi,he⟩ := of_decide_eq_true h
  have e : (inside s id k i).image f = inside s f k i := by
    unfold inside
    split_ifs <;> simp [image_image, Function.comp_def]
  have H := mem_image_of_mem f he
  rw [e,← A.adj k hk i hi] at H
  exact (mem_inter.mp H).1

def readNode (f : ℕ × ℕ → V) (u y : ℕ → V) : Node → V
  | .a k j => f (k,j)
  | .l i => u i
  | .r i => y i

theorem model (A : Area G s S f) (R : AtRoots s f x) (B : Scene G S x p q u y) :
    Model G s p q (readNode f u y) := by
  have insideS {k j : ℕ} (h : live s p q (.a k j)) : f (k,j) ∈ S :=
    A.cover.symm ▸ mem_image_of_mem f (cell h)
  have leftS {i : ℕ} (h : live s p q (.l i)) : u i ∈ (points p).image u :=
    mem_image_of_mem u (of_decide_eq_true h)
  have rightS {i : ℕ} (h : live s p q (.r i)) : y i ∈ (points q).image y :=
    mem_image_of_mem y (of_decide_eq_true h)
  constructor
  · rintro (⟨k,j⟩|i|i) h
    · exact A.sub (insideS h)
    · exact leaf B.one (of_decide_eq_true h)
    exact leaf B.two (of_decide_eq_true h)
  · intro a ha b hb he
    cases a <;> cases b <;> simp only [readNode] at he
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (A.inj (cell ha) (cell hb) he)
      rfl
    · exact (disjoint_left.mp B.left (leftS hb) (he ▸ insideS ha)).elim
    · exact (disjoint_left.mp B.right (rightS hb) (he ▸ insideS ha)).elim
    · exact (disjoint_left.mp B.left (leftS ha) (he.symm ▸ insideS hb)).elim
    · exact congrArg Node.l (B.one.inj (of_decide_eq_true ha) (of_decide_eq_true hb) he)
    · exact (disjoint_left.mp B.apart (leftS ha) (he.symm ▸ rightS hb)).elim
    · exact (disjoint_left.mp B.right (rightS ha) (he.symm ▸ insideS hb)).elim
    · exact (disjoint_left.mp B.apart (leftS hb) (he ▸ rightS ha)).elim
    exact congrArg Node.r (B.two.inj (of_decide_eq_true ha) (of_decide_eq_true hb) he)
  intro a b he
  cases a <;> cases b
  · exact cell_edge A he
  · exact G.symm (port_edge B.one R he)
  · exact G.symm (port_edge B.two R he)
  · exact port_edge B.one R he
  · exact leaf_edge B.one he
  · contradiction
  · exact port_edge B.two R he
  · contradiction
  exact leaf_edge B.two he

end Chroma.Survey.Mini.Duo
end

/- DuoProof -/
section
namespace Chroma.Survey.Mini.Duo
open TriWord Finset OS

def atN (l : List Node) (i : ℕ) := l.getD i (.l 0)

def distinct (s : Script) (p q : Key) (l : List Node) : Bool :=
  decide l.Nodup && l.all (live s p q)

def ring (s : Script) (p q : Key) (l : List Node) (n : ℕ) : Bool :=
  (List.range n).all fun i => link s p q (atN l i) (atN l (roll n i))

def corner (s : Script) (p q : Key) (l : List Node) (i : ℕ) (a : Node) : Bool :=
  link s p q (atN l i) a && link s p q (atN l (roll 9 i)) a

def nine (s : Script) (p q : Key) (l : List Node) : Bool :=
  (List.range Ten.E9.rows.length).all fun i =>
    (Ten.E9.rows[i]?.getD []).all fun j => link s p q (atN l i) (atN l j)

/-- A witness is a short even cycle, a numbering of E9, or a new nine-cycle.
For E9 the original edge 0–1 is the main triangle edge. -/
def accepts (s : Script) (p q : Key) (l : List Node) : Bool :=
  distinct s p q l &&
    ((decide (3 ≤ l.length ∧ l.length < 10 ∧ l.length % 2 = 0) && ring s p q l l.length) ||
      ((decide (s = [.yy,.yy,.apex] ∧ l.length = Ten.E9.rows.length) &&
        (ring s p q l 9 && (corner s p q l 0 (atN l 9) && nine s p q l))) ||
      (decide ((s = [.yy,.tip,.bend] ∨ s = [.bend,.yy,.tip]) ∧ l.length = 9) &&
        (ring s p q l 9 && (corner s p q l 4 (.l 2) && corner s p q l 7 (.r 2))))))

variable {V : Type} {G : Frame V} {s : Script} {p q : Key} {F : Node → V}
    {l : List Node} {v w : ℕ → V} {n : ℕ}

def readList (F : Node → V) (l : List Node) (i : ℕ) := F (atN l i)

private theorem is_live (h : distinct s p q l) {i : ℕ} (hi : i < l.length) :
    live s p q (atN l i) := by
  rw [atN,List.getD_eq_getElem _ _ hi]
  exact List.all_eq_true.mp ((Bool.and_eq_true _ _).mp h).2 _ (List.getElem_mem hi)

private theorem injects (M : Model G s p q F) (h : distinct s p q l) (hn : n ≤ l.length) :
    Set.InjOn (readList F l) (↑(range n) : Set ℕ) := by
  intro i hi j hj e
  have il := lt_of_lt_of_le (mem_range.mp hi) hn
  have jl := lt_of_lt_of_le (mem_range.mp hj) hn
  have pair := M.inj _ (is_live h il) _ (is_live h jl) e
  simp only [atN,List.getD_eq_getElem _ _ il,List.getD_eq_getElem _ _ jl] at pair
  have nd : l.Nodup := of_decide_eq_true ((Bool.and_eq_true _ _).mp h).1
  exact nd.getElem_inj_iff.mp pair

private theorem circuit (M : Model G s p q F) (h : distinct s p q l)
    (hx : 3 ≤ n) (hn : n ≤ l.length) (r : ring s p q l n) :
    G.Circuit n (readList F l) :=
  ⟨hx,injects M h hn,fun i hi =>
    M.step _ _ (List.all_eq_true.mp r i (List.mem_range.mpr hi))⟩

variable [DecidableEq V]

private theorem copy (M : Model G s p q F) (h : distinct s p q l)
    (hl : l.length = Ten.E9.rows.length) (e : nine s p q l) :
    G.Copy Ten.E9.rows (readList F l) := by
  refine ⟨?_,injects M h hl.ge,?_⟩
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact M.mem _ (is_live h (lt_of_lt_of_eq (mem_range.mp hi) hl.symm))
  intro i hi z hz
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
  have r := List.all_eq_true.mp e i (List.mem_range.mpr hi)
  exact M.step _ _ (List.all_eq_true.mp r j (List.mem_toFinset.mp hj))


private theorem turn (M : Model G s p q F) {i : ℕ} {a : Node} (hi : i < 9)
    (h : corner s p q l i a) : i ∈ G.turns 9 (readList F l) :=
  Frame.mem_turns.mpr ⟨hi,F a,M.step _ _ ((Bool.and_eq_true _ _).mp h).1,
    M.step _ _ ((Bool.and_eq_true _ _).mp h).2⟩

private theorem transfer (P : Plan G 9 v s) (d : G.Circuit 9 w)
    (t : Finset ℕ) (ht : t.Nonempty) (bound : (corners s).card = t.card)
    (sub : t ⊆ G.turns 9 w) : G.Near 9 w ∧ G.turns 9 w = t := by
  obtain ⟨i,hi⟩ := ht
  have hit : G.Touches 9 w := ⟨i,(Frame.mem_turns.mp (sub hi)).1,d.turn_left (sub hi)⟩
  have eq : G.turns 9 w = t := by
    apply Eq.symm
    apply eq_of_subset_of_card_le sub
    rw [← bound,P.corners_turns]
    exact P.near.best w d hit
  refine ⟨⟨d,P.near.big,hit,P.near.least,?_⟩,eq⟩
  rw [eq,← bound,P.corners_turns]
  exact P.near.best

def Result (G : Frame V) (n : ℕ) (s : Script) : Prop :=
  n = 9 ∧ ((s = [.yy,.yy,.apex] ∧
      ∃ b, G.Copy Ten.E9.rows b ∧ G.Near 9 b ∧ (G.turns 9 b).card = 1) ∨
    ((s = [.yy,.tip,.bend] ∨ s = [.bend,.yy,.tip]) ∧
      ∃ w, G.Near 9 w ∧ G.turns 9 w = {4,7}))

theorem sound (M : Model G s p q F) (P : Plan G n v s) (he : G.NoEvenBelow 10)
    (h : accepts s p q l) : Result G n s := by
  simp only [accepts,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨hv,⟨⟨hx,hn,heven⟩,r⟩|⟨⟨rfl,hl⟩,r,ht,hc⟩|⟨⟨hs,hl⟩,r,h4,h7⟩⟩
  · exact (he _ hn heven ⟨_,circuit M hv hx le_rfl r⟩).elim
  · have en : n = 9 := P.total.symm
    subst n
    have d := circuit M hv (by decide : 3 ≤ 9) (by rw [hl]; decide) r
    obtain ⟨near,eq⟩ := transfer P d {0} (singleton_nonempty _)
      (by decide) (singleton_subset_iff.mpr (turn M (by decide) ht))
    exact ⟨rfl,.inl ⟨rfl,_,copy M hv hl hc,near,by rw [eq,card_singleton]⟩⟩
  have en : n = 9 := by rw [← P.total]; rcases hs with rfl|rfl <;> rfl
  subst n
  have d := circuit M hv (by decide : 3 ≤ 9) hl.ge r
  have e : (corners s).card = ({4,7} : Finset ℕ).card := by
    rcases hs with rfl|rfl <;> decide
  obtain ⟨near,eq⟩ := transfer P d {4,7} (insert_nonempty ..) e
    (insert_subset (turn M (by decide) h4) (singleton_subset_iff.mpr (turn M (by decide) h7)))
  exact ⟨rfl,.inr ⟨hs,_,near,eq⟩⟩

end Chroma.Survey.Mini.Duo
end

/- DuoBook -/
section
namespace Chroma.Survey.Mini.Duo
open TriWord

/-- In each square, the row and column orders are both residual s. -/
def book : Script → List (List (List Node))
  | [.yy,.yy,.apex] => [
    [[.l 3,.a 0 0,.r 3,.a 0 4],
     [.l 4,.a 1 3,.r 4,.a 1 4],
     [.a 2 2,.a 2 1,.a 2 0,.a 1 2,.a 1 1,.a 1 0,.a 0 2,.a 0 1,.a 0 0,.a 2 3,.r 1,.r 0,.r 2,.l 1,.l 0,.l 2,.l 4,.l 3,.a 1 4,.a 1 3,.a 0 4,.a 0 3],
     [.l 4,.a 1 3,.r 4,.a 1 4],
     [.l 3,.a 0 0,.a 0 1,.a 0 3,.r 3,.a 0 4],
     [.l 3,.a 0 0,.a 0 1,.a 0 3,.r 3,.a 0 4]],
    [[.r 4,.a 1 3,.l 4,.a 1 4],
     [.l 4,.a 1 3,.r 4,.a 1 4],
     [.l 0,.l 1,.l 4,.a 1 4,.r 1,.r 2,.r 0,.a 0 3],
     [.l 4,.a 1 3,.r 4,.a 1 4],
     [.l 4,.a 1 3,.r 4,.a 2 0,.a 1 2,.a 1 4],
     [.l 0,.l 1,.l 4,.a 1 4,.r 1,.r 0,.r 3,.a 0 3]],
    [[.a 2 2,.a 2 1,.a 2 0,.a 1 2,.a 1 1,.a 1 0,.a 0 2,.a 0 1,.a 0 0,.a 2 3,.l 1,.l 0,.l 2,.r 1,.r 0,.r 2,.r 4,.r 3,.a 1 4,.a 1 3,.a 0 4,.a 0 3],
     [.r 0,.r 1,.r 4,.a 1 4,.l 1,.l 2,.l 0,.a 0 3],
     [.l 0,.l 1,.a 1 4,.r 1,.r 0,.a 0 3],
     [.l 0,.l 1,.a 1 4,.r 4,.r 1,.r 0,.r 3,.a 0 3],
     [.a 2 1,.a 2 2,.a 0 0,.a 0 1,.a 0 2,.a 1 0,.a 1 1,.a 1 2,.a 2 0,.a 2 3,.l 0,.l 1,.l 2,.r 0,.r 1,.r 2,.r 3,.r 4,.a 0 3,.a 0 4,.a 1 3,.a 1 4],
     [.l 0,.l 1,.a 1 4,.r 1,.r 2,.r 0,.r 3,.a 0 3]],
    [[.r 4,.a 1 3,.l 4,.a 1 4],
     [.r 4,.a 1 3,.l 4,.a 1 4],
     [.r 0,.r 1,.a 1 4,.l 4,.l 1,.l 0,.l 3,.a 0 3],
     [.l 3,.a 0 3,.r 3,.a 0 4],
     [.l 3,.a 0 3,.r 3,.a 0 4],
     [.l 3,.a 0 3,.r 3,.a 0 4]],
    [[.r 3,.a 0 0,.a 0 1,.a 0 3,.l 3,.a 0 4],
     [.r 4,.a 1 3,.l 4,.a 2 0,.a 1 2,.a 1 4],
     [.a 2 1,.a 2 2,.a 0 0,.a 0 1,.a 0 2,.a 1 0,.a 1 1,.a 1 2,.a 2 0,.a 2 3,.r 0,.r 1,.r 2,.l 0,.l 1,.l 2,.l 3,.l 4,.a 0 3,.a 0 4,.a 1 3,.a 1 4],
     [.r 3,.a 0 3,.l 3,.a 0 4],
     [.l 3,.a 0 3,.r 3,.a 0 4],
     [.l 3,.a 0 3,.r 3,.a 0 4]],
    [[.r 3,.a 0 0,.a 0 1,.a 0 3,.l 3,.a 0 4],
     [.r 0,.r 1,.r 4,.a 1 4,.l 1,.l 0,.l 3,.a 0 3],
     [.r 0,.r 1,.a 1 4,.l 1,.l 2,.l 0,.l 3,.a 0 3],
     [.r 3,.a 0 3,.l 3,.a 0 4],
     [.r 3,.a 0 3,.l 3,.a 0 4],
     [.l 3,.a 0 3,.r 3,.a 0 4]]]
  | [.yy,.tip,.bend] => [
    [[.l 0,.l 1,.a 2 4,.r 1,.r 0,.a 0 3],
     [.l 0,.l 1,.a 2 4,.r 1,.r 2,.r 0,.r 3,.a 0 3],
     [.a 0 4,.a 0 2,.a 0 1,.a 0 3,.l 0,.l 1,.a 2 4,.r 1,.r 0]],
    [[.r 0,.r 1,.a 2 4,.l 1,.l 2,.l 0,.l 3,.a 0 3],
     [.l 3,.a 0 3,.r 3,.a 0 4],
     [.l 0,.l 1,.a 2 4,.r 1,.r 2,.r 0,.a 0 4,.l 3]],
    [[.a 0 3,.a 0 1,.a 0 2,.a 0 4,.l 0,.l 1,.a 2 4,.r 1,.r 0],
     [.r 0,.r 1,.a 2 4,.l 1,.l 2,.l 0,.a 0 4,.r 3],
     [.l 0,.l 1,.a 2 4,.r 1,.r 0,.a 0 4]]]
  | [.yy,.apex,.apex] => [
    [[.l 3,.a 0 3,.r 3,.a 0 4]]]
  | [.five,.bend] => [
    [[.l 4,.a 0 8,.r 4,.a 1 4],
     [.l 0,.l 1,.l 4,.a 1 4,.r 1,.r 0,.r 3,.a 0 5],
     [.l 4,.a 0 8,.a 0 7,.a 0 6,.r 0,.r 2,.r 1,.a 1 4]],
    [[.r 0,.r 1,.r 4,.a 1 4,.l 1,.l 0,.l 3,.a 0 5],
     [.l 3,.a 0 5,.r 3,.a 0 6],
     [.l 0,.l 1,.a 1 4,.r 1,.r 2,.r 0,.a 0 6,.l 3]],
    [[.r 4,.a 0 8,.a 0 7,.a 0 6,.l 0,.l 2,.l 1,.a 1 4],
     [.r 0,.r 1,.a 1 4,.l 1,.l 2,.l 0,.a 0 6,.r 3],
     [.l 0,.l 1,.a 1 4,.r 1,.r 0,.a 0 6]]]
  | [.apex,.yy,.apex] => [
    [[.l 4,.a 1 3,.r 4,.a 1 4]]]
  | [.bend,.yy,.tip] => [
    [[.l 0,.l 1,.a 1 3,.r 1,.r 0,.a 0 4],
     [.l 0,.l 1,.a 1 3,.r 4,.r 1,.r 2,.r 0,.a 0 4],
     [.a 1 4,.a 1 2,.a 1 1,.a 1 3,.l 1,.l 0,.a 0 4,.r 0,.r 1]],
    [[.r 0,.r 1,.a 1 3,.l 4,.l 1,.l 2,.l 0,.a 0 4],
     [.l 4,.a 1 3,.r 4,.a 1 4],
     [.l 0,.l 1,.l 4,.a 1 4,.r 1,.r 2,.r 0,.a 0 4]],
    [[.a 1 3,.a 1 1,.a 1 2,.a 1 4,.l 1,.l 0,.a 0 4,.r 0,.r 1],
     [.r 0,.r 1,.r 4,.a 1 4,.l 1,.l 2,.l 0,.a 0 4],
     [.l 0,.l 1,.a 1 4,.r 1,.r 0,.a 0 4]]]
  | [.yy,.five,.tip] => [
    [[.l 3,.a 0 3,.r 3,.a 0 4],
     [.l 0,.l 1,.a 1 8,.r 1,.r 2,.r 0,.a 0 4,.l 3]],
    [[.r 0,.r 1,.a 1 8,.l 1,.l 2,.l 0,.a 0 4,.r 3],
     [.l 0,.l 1,.a 1 8,.r 1,.r 0,.a 0 4]]]
  | [.yy,.apex,.bend] => [
    [[.l 3,.a 0 3,.r 3,.a 0 4],
     [.l 0,.l 1,.a 2 4,.r 1,.r 2,.r 0,.a 0 4,.l 3]],
    [[.r 0,.r 1,.a 2 4,.l 1,.l 2,.l 0,.a 0 4,.r 3],
     [.l 0,.l 1,.a 2 4,.r 1,.r 0,.a 0 4]]]
  | [.five,.tip,.apex] => [
    [[.l 0,.l 1,.a 1 3,.r 1,.r 0,.a 0 5],
     [.l 0,.l 1,.a 1 3,.r 1,.r 2,.r 0,.r 3,.a 0 5]],
    [[.r 0,.r 1,.a 1 3,.l 1,.l 2,.l 0,.l 3,.a 0 5],
     [.l 3,.a 0 5,.r 3,.a 0 6]]]
  | [.apex,.five,.tip] => [
    [[.l 0,.l 1,.a 2 3,.r 1,.r 0,.a 1 5],
     [.l 0,.l 1,.a 2 3,.r 1,.r 2,.r 0,.r 3,.a 1 5]],
    [[.r 0,.r 1,.a 2 3,.l 1,.l 2,.l 0,.l 3,.a 1 5],
     [.l 3,.a 1 5,.r 3,.a 1 6]]]
  | [.bend,.yy,.apex] => [
    [[.l 4,.a 1 3,.r 4,.a 1 4],
     [.l 0,.l 1,.l 4,.a 1 4,.r 1,.r 2,.r 0,.a 0 4]],
    [[.r 0,.r 1,.r 4,.a 1 4,.l 1,.l 2,.l 0,.a 0 4],
     [.l 0,.l 1,.a 1 4,.r 1,.r 0,.a 0 4]]]
  | _ => []

def ticket (s : Script) (p q : Key) : List Node :=
  let r := residual s
  ((book s).getD (r.idxOf p) []).getD (r.idxOf q) []

def check (s : Script) : Bool :=
  (residual s).all fun p =>
    (residual s).all fun q => accepts s p q (ticket s p q)

theorem checked : rows.all check = true := by decide +kernel

end Chroma.Survey.Mini.Duo
end

/- WideTest -/
section
namespace Chroma.Survey
open Finset TriWord OS
variable {V : Type} [DecidableEq V] {G : Frame V} {n r : ℕ} {v : ℕ → V}
    {s : Script} {b tri : Bool} {x y : Name}

def flag (n : ℕ) (b tri : Bool) (x y : Name) :=
  tri || Notify (wide n b x).kind || Notify (wide n b y).kind

theorem flag_out (h : flag n b tri x y = true) :
    tri = true ∨ x.flame ∨ y.flame := by
  simp only [flag,Bool.or_eq_true] at h
  exact h.elim (fun he => he.elim Or.inl (fun hx => .inr (.inl (wide_notify hx))))
    (fun hy => .inr (.inr (wide_notify hy)))

theorem flag_swap : flag n b tri x y = flag n b tri y x := by
  unfold flag
  cases tri <;> simp [Bool.or_comm]

theorem Family.tip_end (F : Family G n v s b) (p : Plan G n v s) : G.HasTri (v (n-1)) := by
  have h := p.size
  have eq : roll n (n-2) = n-1 := by unfold roll; split <;> omega
  rw [← eq]
  exact p.near.toCircuit.turn_right (F.last p)

theorem wide_base (p : Plan G n v s) (F : Family G n v s b) (hn : limit b ≤ n)
    (hf : G.NoEvenBelow 12) (u : G.Outlines n v x y r tri) (hx : x.root ≠ y.root) :
    BaseOK (limit b) (Nat.dist (wide n b x).root (wide n b y).root)
      ((wide n b x).height + (wide n b y).height + r) (flag n b tri x y) := by
  obtain ⟨hl,w,e,_,he⟩ := u false hx
  rw [wide_height,wide_height]
  have hk := e.long_roll p.near (by have := p.size;omega) hf hl (F.tip_end p) hn
    (hot := flag n b tri x y) (fun h => he (flag_out h))
  simpa only [Name.size,Name.site,wide,ite_false,Bool.false_eq_true,Nat.add_zero] using hk

theorem wide_alt (p : Plan G n v s) (F : Family G n v s b) (hn : limit b ≤ n)
    (hf : G.NoEvenBelow 12) (u : G.Outlines n v x y r tri)
    (hx : Fixed s x) (hy : Fixed s y) (_ne : x.root ≠ y.root) :
    ReturnOK (limit b) (wide n b x) (wide n b y)
      ((wide n b x).height + (wide n b y).height + r) (flag n b tri x y) := by
  have xi := hx.root_lt p
  have yi := hy.root_lt p
  have hsize := p.size
  let m := flag n b tri x y
  intro sh nz
  rw [wide_height,wide_height]
  have cases' : (wide n b x).kind = .pent ∨ (wide n b x).kind = .tip := by
    generalize (wide n b x).kind = c at sh ⊢
    cases c <;> simp [Role.shift] at sh ⊢
  have solve (neq : x.site true ≠ y.root)
      (grow : x.kind.grow = (wide n b x).kind.grow)
      (g : ℕ) (eq : g = Nat.dist (x.site true) y.root ∨
        g = n - Nat.dist (x.site true) y.root)
      (hold : g = Nat.dist (x.site true) y.root ∨ x.site true = n-1 ∨ y.root = n-1 ∨ m = true) :
      BaseOK (limit b) g (x.height + y.height + r + (wide n b x).kind.grow) m := by
    obtain ⟨hl,w,e,_,he⟩ := u true neq
    have hit := e.long_valid p.near (by omega) hf hl (F.tip_end p) hn eq hold (fun h => he (flag_out h))
    rw [show x.size true + y.height + r = x.height+y.height+r+(wide n b x).kind.grow by
      simp only [Name.size,ite_true,grow]; omega] at hit
    exact hit
  rcases cases' with hp|hp
  · obtain ⟨e,beg,fin⟩ := wide_pent F hx hp
    have hs : x.site true = x.root-2 := by simp [Name.site,e,Role.redirect]
    change Nat.dist (roll n x.root) (roll n y.root + (wide n b x).kind.shift) ≠ 0 at nz
    rw [hp] at nz
    have neq : x.site true ≠ y.root := by
      rw [hs]
      simp only [roll,Role.shift,Nat.dist] at nz
      split_ifs at nz <;> omega
    refine solve neq (by rw [e,hp]) _ ?_ ?_ <;>
      rw [hp] <;> simp only [hs,wide,Role.shift,roll,Nat.dist] <;> split_ifs <;> omega
  have hs : x.site true = x.root-1 := by simp [Name.site,(wide_tip hx hp).1,Role.redirect]
  obtain ⟨e,beg⟩ := wide_tip hx hp
  have hm : m = true := by simp [m,flag,hp,Notify]
  refine solve (by rw [hs]; exact wide_tip_clear hx hy hp) (by rw [e,hp]) _ ?_ (.inr (.inr (.inr hm)))
  change Nat.dist (roll n x.root) (roll n y.root + (wide n b x).kind.shift) =
      Nat.dist (x.site true) y.root ∨ _
  have hee : (wide n b x).root = roll n x.root := rfl
  have hey : (wide n b y).root = roll n y.root := rfl
  simp only [hp,hs,Role.shift,hee,hey,roll,Nat.dist]
  split_ifs <;> omega

end Chroma.Survey
end
