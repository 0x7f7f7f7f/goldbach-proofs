import Conjectures.ArxivProblems.FourHomogeneous.Part62
import Conjectures.ArxivProblems.FourHomogeneous.Part78
import Conjectures.ArxivProblems.FourHomogeneous.Part82
import Conjectures.ArxivProblems.FourHomogeneous.Part83

/-! Cubic graph colourings. Original proofs by the Codex team. -/

/- RootEnd -/
section
namespace Chroma.Bare
open Root
variable {V : Type} [DecidableEq V] {G : Frame V} {c y f : ℕ → V}
    {B S : Finset V}

theorem Fault.hot_match (F : Fault G c y S f B) (tri : G.HasTri (f 14)) :
    Mate G c y 1 2 ∧ Mate G c y 4 5 := by
  obtain ⟨a,ha,ae⟩ := F.active_port tri
  have outside : f 13 ∉ B := fun hb => F.fresh_board hb 13 (by decide) rfl
  have P : Piece G B f a B a (f 13) :=
    ⟨fun _ h => h,ha,outside,ae,.inl ⟨rfl,rfl,rfl⟩⟩
  obtain ⟨j,hj,lo,lv,no,_⟩ := P.indexed F tri ha ae
  have eq := Root.sealed hj lo (no rfl)
    ((lv.cut ae).clear F (item_valid j).cut (fun _ h => h))
  subst j
  obtain ⟨g,u⟩ := lv.plot
  have read {i t : ℕ} (lt : i < 15) (edge : (t,i) ∈ (item 30).edges) :
      f i ∈ G.nb (g t) := by
    rw [← u.base i lt]
    exact u.edge _ edge
  exact F.double_mates (u.tail 4 (by decide +kernel))
    (read (by decide) (by decide +kernel)) (read (by decide) (by decide +kernel))
    (u.tail 3 (by decide +kernel))
    (read (by decide) (by decide +kernel)) (read (by decide) (by decide +kernel))

theorem out83 (z : G.LongStage) (pr : Oct.Prior G 83) : False := by
  obtain ⟨_,_,_,_,_,p,t,bad⟩ := need_hot z pr
  exact bad (p.hot_match t)

end Chroma.Bare
end

/- CornerEnd -/
section
namespace Chroma.HighMark
open Oct Divide

variable {V : Type} [DecidableEq V] {G : Frame V}

theorem end_long (tables : ∀ k, 79 ≤ k → k < 83 → SubClosed k ∧ CenterClosed k)
    (z : G.LongStage) : False := by
  classical
  apply Bare.out83 z
  by_contra h
  unfold Prior at h
  push Not at h
  let k := Nat.find h
  obtain ⟨hk,v,c⟩ := Nat.find_spec h
  have pr : Prior G k := fun j hj w e => Nat.find_min h hj ⟨lt_trans hj hk,w,e⟩
  have lo : 79 ≤ k := le_of_not_gt fun lt => prior_79 z k lt v c
  obtain ⟨br,ct⟩ := tables k lo hk
  have sl : ∀ S f, Solved G k S f := fun _ _ => solved_of_closed br ct
  by_cases a : k = 79
  · rw [show Nat.find h = 79 from a] at c
    rw [a] at sl
    exact no79 z (prior_79 z) (fun S f _ => sl S f) v c
  obtain ⟨S,f,p⟩ := of_copy z hk pr c
  have d := linked_out p hk
  by_cases b : k = 82
  · change Region G k S f at p
    rw [b] at sl p
    obtain ⟨_,site,r,ok⟩ := good82 p (sl S f) d
    exact site.ink82_out r ok
  exact voidMid p (by omega) (sl S f) d

end Chroma.HighMark
end
