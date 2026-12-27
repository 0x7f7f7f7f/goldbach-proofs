import Conjectures.TriangleLogSaving.Ph02.Minor
import Conjectures.TriangleLogSaving.Ph02.Graph

namespace PH2
open F Finset PBGuard
open scoped Classical

def possible (t : ℕ) (q : Finset ℕ × Finset (Finset ℕ)) : Prop :=
  q.1 ∈ table t ∧ q.2 ∈ (table t).powersetCard 2 ∧ q.1 ∉ q.2 ∧
  collision ((table t).erase q.1) q.2

def singlePair (t : ℕ) := (ouRow t 71, ({ouRow t 115, ouRow t 146} : Finset (Finset ℕ)))

structure Result (t bad flag : ℕ) : Prop where
  noFour : free (table t)
  unique : inj pos (table t)
  clean : ∀ e < 184, bad.testBit e = false → inj pos ((table t).erase (ouRow t e))
  distinct : ∀ i j : ℕ, i < 184 → j < 184 → ouRow t i = ouRow t j → i = j
  only : ∀ q, possible t q → flag = 1 ∧ q = singlePair t

private theorem signed {t e a b : ℕ}
    (hn : ouRow t e ∉ ({ouRow t a,ouRow t b} : Finset (Finset ℕ)))
    (w v : ℕ → ℝ)
    (hs : same ((table t).erase (ouRow t e)) w v)
    (hf : (((table t).erase (ouRow t e)).filter fun U => lin U w ≠ lin U v) =
      {ouRow t a,ouRow t b})
    (x : ℕ) (hx : ouRow t x ∈ ({ouRow t a,ouRow t b} : Finset (Finset ℕ))) :
    ouLin (ouRow t x) (fun z => w z + v z) = 0 := by
  rw [← hf] at hx
  obtain ⟨inRows,ne⟩ := mem_filter.mp hx
  have h := (sq_eq_sq_iff_eq_or_eq_neg.mp (hs _ inRows)).resolve_left ne
  rw [ouLin_add]
  change lin (ouRow t x) w + lin (ouRow t x) v = 0
  rw [h,neg_add_cancel]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem uniqueEdge {t g u flag : ℕ} {pk : ℕ → ℕ}
    (hG : ouGraphCheck t g = true)
    (hI : ouIndexOK t u = true)
    (hL : ouLowProp pk) (hP : allPairs g (edgeTest pk flag) = true)
    (hK : ∀ r < 4, checks t pk r = true)
    (hFull : inj pos (table t))
    {e a b : ℕ} (he : e < 184) (hab : a < b) (hb : b < 184)
    (hn : ouRow t e ∉ ({ouRow t a,ouRow t b} : Finset (Finset ℕ)))
    (h : collision ((table t).erase (ouRow t e)) {ouRow t a,ouRow t b}) :
    flag = 1 ∧ a = 115 ∧ b = 146 ∧ e = 71 := by
  obtain ⟨w,v,hw,hv,hne,hs,hf⟩ := h
  let m := fun x => w x + v x
  let d := fun x => w x - v x
  have edge : ouEdge g a b := ouBalEdge hG m (fun x hx => add_pos (hw x hx) (hv x hx))
    hab hb (signed hn w v hs hf a (mem_insert_self _ _))
    (signed hn w v hs hf b (mem_insert_of_mem (mem_singleton_self _)))
  have dn : ouLin (ouRow t e) d ≠ 0 := by
    intro eq
    change ouLin (ouRow t e) (fun x => w x - v x) = 0 at eq
    rw [ouLin_sub, sub_eq_zero] at eq
    apply hne
    apply hFull w v hw hv
    intro C hc
    by_cases hC : C = ouRow t e
    · rw [hC]
      exact congrArg (fun z : ℝ => z^2) eq
    exact hs _ (mem_erase.mpr ⟨hC,hc⟩)
  have support (i : ℕ) (hi : i < 184) (ia : i ≠ a) (ib : i ≠ b) (ie : i ≠ e) :
      ouLin (ouRow t i) d = 0 := by
    change ouLin (ouRow t i) (fun x => w x - v x) = 0
    rw [ouLin_sub,sub_eq_zero]
    by_contra hbad
    have hit : ouRow t i ∈ (((table t).erase (ouRow t e)).filter fun U => lin U w ≠ lin U v) :=
      mem_filter.mpr ⟨mem_erase.mpr ⟨funeq hI hi he ie,mem_image_of_mem _ (mem_range.mpr hi)⟩,hbad⟩
    rw [hf,mem_insert,mem_singleton] at hit
    exact hit.elim (funeq hI hi (hab.trans hb) ia) (funeq hI hi hb ib)
  exact edge_sound hL flag a b (allPairs_sound hG _ hP hab hb edge) e he
    (fun ha => hn (mem_insert.mpr (.inl (congrArg (ouRow t) ha))))
    (fun hb' => hn (mem_insert.mpr (.inr (mem_singleton.mpr (congrArg (ouRow t) hb')))))
    (fun i => ouLin (ouRow t i) d) dn support (orthogonal_lines hK d)
where
  funeq {t u i j : ℕ} (hiu : ouIndexOK t u = true) (hi : i < 184) (hj : j < 184) (hn : i ≠ j) :
      ouRow t i ≠ ouRow t j := fun h => hn (ouInj hiu i j hi hj h)

private theorem onlyPair {t g u flag : ℕ} {pk : ℕ → ℕ}
    (hG : ouGraphCheck t g = true)
    (hI : ouIndexOK t u = true)
    (hL : ouLowProp pk) (hP : allPairs g (edgeTest pk flag) = true)
    (hK : ∀ r < 4, checks t pk r = true)
    (hFull : inj pos (table t)) :
    ∀ q, possible t q → flag = 1 ∧ q = singlePair t := by
  rintro ⟨U,V⟩ ⟨hU,hV,hn,hc⟩
  change U ∈ table t at hU
  change V ∈ (table t).powersetCard 2 at hV
  change U ∉ V at hn
  change collision ((table t).erase U) V at hc
  obtain ⟨e,he,rfl⟩ := mem_image.mp hU
  obtain ⟨sub,card⟩ := mem_powersetCard.mp hV
  obtain ⟨A,B,ne,rfl⟩ := card_eq_two.mp card
  obtain ⟨a,ha,rfl⟩ := mem_image.mp (sub (mem_insert_self _ _))
  obtain ⟨b,hb,rfl⟩ := mem_image.mp (sub (mem_insert_of_mem (mem_singleton_self _)))
  have na : a ≠ b := fun eq => ne (congrArg (ouRow t) eq)
  rcases lt_or_gt_of_ne na with ab|ba
  · obtain ⟨p,q,r,s⟩ := uniqueEdge hG hI hL hP hK hFull (mem_range.mp he) ab (mem_range.mp hb) hn hc
    rw [q,r,s]
    exact ⟨p,rfl⟩
  · rw [pair_comm] at hn hc ⊢
    obtain ⟨p,q,r,s⟩ := uniqueEdge hG hI hL hP hK hFull (mem_range.mp he) ba (mem_range.mp ha) hn hc
    rw [q,r,s]
    exact ⟨p,rfl⟩

/- The signed rows of two indistinguishable positive signals belong to
   a triangle. Verify rank outside that triangle and one clear erasure.
   For exact two-row flips, restrict instead to the corresponding edge. -/
theorem verified {t g u mask bad flag : ℕ} {pk : ℕ → ℕ}
    (hG : ouGraphCheck t g = true) (hN : ouNoFour g = true)
    (hI : ouIndexOK t u = true)
    (hL : ouLowProp pk) (hP : allPairs g (edgeTest pk flag) = true)
    (hK : ∀ r < 4, checks t pk r = true)
    (hF : allTriples g (ouFF pk mask) = true)
    (hA : ∀ e : Fin 184, mask.testBit (144*e.val+142) = bad.testBit e.val)
    (hT : ∀ i : Fin 171, ouRM t i.val = ouRM tbl0 i.val)
    (h0 : bad.testBit 0 = false) : Result t bad flag := by
  have clean (e : ℕ) (he : e < 184) (hc : bad.testBit e = false) :
      inj pos ((table t).erase (ouRow t e)) := by
    intro w v hw hv hs x hx
    let m := fun y => w y + v y
    let d := fun y => w y - v y
    obtain ⟨a,b,c,hab,hbc,ltc,htr,hcover⟩ := ouCover hG hN (ouFF pk mask) hF m
      (fun y hy => add_pos (hw y hy) (hv y hy))
    have support (i : ℕ) (hi : i < 184) (ha : i ≠ a) (hb : i ≠ b) (hn : i ≠ c)
        (he' : i ≠ e) : ouLin (ouRow t i) d = 0 := by
      have hne : ouRow t i ≠ ouRow t e := fun h => he' (ouInj hI i e hi he h)
      refine ouDiff _ _ _ (hs (ouRow t i) (mem_erase.mpr ⟨hne,mem_image_of_mem _ (mem_range.mpr hi)⟩)) ?_
      intro h
      exact (hcover i hi h).elim ha (fun z => z.elim hb hn)
    have hz := ouK_sound hL a b c hab hbc ltc mask htr e ((hA ⟨e,he⟩).trans hc)
      (fun i => ouLin (ouRow t i) d) support (orthogonal_lines hK d)
    exact sub_eq_zero.mp (sharedFull t (fun j hj => hT ⟨j,hj⟩) d (fun i hi => hz i (by omega)) x hx)
  have all : inj pos (table t) := by
    intro w v hw hv hs
    exact clean 0 (by decide) h0 w v hw hv (fun C hC => hs C (mem_erase.mp hC).2)
  refine ⟨?_,all,clean,ouInj hI,onlyPair hG hI hL hP hK all⟩
  apply eq_empty_iff_forall_notMem.mpr
  intro M hm
  obtain ⟨hM,hb⟩ := mem_filter.mp hm
  exact ouFree hG hN M hM hb

end PH2
