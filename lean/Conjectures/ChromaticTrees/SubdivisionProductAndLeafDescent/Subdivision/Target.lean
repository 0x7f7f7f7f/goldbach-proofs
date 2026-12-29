import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Subdivision.Tiling

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

noncomputable section
namespace StanleyRed.Subdivision
open RTree
open scoped Classical

def target (b k : ℕ) : Bag := 1 ::ₘ Multiset.replicate k b
def P (b k : ℕ) (d : Multiset Bag) := d.count (target b k)

variable {b k q : ℕ} {x : RTree}

theorem flag_exists {p q : ℕ → Prop} {l : Bag} (h : flag p q l) :
    ∃ i s, l = i ::ₘ s ∧ q i ∧ ¬p i ∧ clean p s := by
  obtain ⟨i,hq,hi⟩ := h
  obtain ⟨hil,hp⟩ := Multiset.mem_filter.mp (hi.symm ▸ (show i ∈ ({i} : Bag) by simp))
  obtain ⟨s,rfl⟩ := Multiset.exists_cons_of_mem hil
  rw [Multiset.filter_cons_of_pos s hp] at hi
  exact ⟨i,s,rfl,hq,hp,clean_iff.mpr ((Multiset.cons_inj_right _).mp hi)⟩

theorem flag_target (hb : 2 ≤ b) {l : Bag} (hl : l.sum = b*k+1) :
    flag (· = b) (· = 1) l ↔ l = target b k := by
  constructor
  · intro h
    obtain ⟨i,s,rfl,hi,_,hs⟩ := flag_exists h
    change i=1 at hi
    subst i
    have he : s = Multiset.replicate s.card b := Multiset.eq_replicate.mpr ⟨rfl,hs⟩
    have hsum := congrArg Multiset.sum he
    rw [Multiset.sum_replicate,smul_eq_mul,mul_comm] at hsum
    rw [Multiset.sum_cons,hsum] at hl
    have hk : s.card = k := Nat.mul_left_cancel (by omega : 0 < b) (by omega)
    exact congrArg (Multiset.cons 1) (he.trans (by rw [hk]))
  rintro rfl
  rw [target,flag_cons]
  exact .inl ⟨by omega,rfl,(Multiset.eq_replicate.mp (rfl :
    Multiset.replicate k b = _)).2⟩

theorem profile_P (hb : 2 ≤ b) (hx : x.order = b*k+1) :
    P b k (profile x) = row b x (fun r => if r=1 then 1 else 0) +
      marked b x (fun r => if r=b then 1 else 0) := by
  rw [P,count_run,row,marked,scan,scan,← run_add]
  apply run_congr
  intro a ha
  have hm : (close a).sum = b*k+1 := by
    rw [close,Multiset.sum_cons,(valid ha).2.2,hx]
  have he : target b k = close a ↔ flag (· = b) (· = 1) (close a) :=
    eq_comm.trans (flag_target hb hm).symm
  simp only [he]
  simp only [close,flag_cons]
  by_cases h : a.1 = b
  · simp [h,cap,show b ≠ 1 by omega]
  by_cases h' : a.1 = 1
  · simp [h',cap,show 1 ≠ b by omega,show 1 ≤ b by omega]
  simp [h,h',cap]

theorem Tiling.exact_P (h : Tiling b x 1 k q) (hb : 2 ≤ b) :
    P b k (profile x) = 1+q := by
  rw [profile_P hb h.size,h.row_eval hb,h.flag_eval hb]
  simp [prev]

theorem tiling_of_positive (hb : 2 ≤ b) (hx : x.order = b*k+1) (hp : 0 < P b k (profile x)) :
    ∃ y q, ReRoot x y ∧ Tiling b y 1 k q := by
  obtain ⟨y,hy,a,ha,hr,he⟩ := repoint (Multiset.count_pos.mp hp)
    (show 1 ∈ target b k by simp [target])
  have he' : a.2 = Multiset.replicate k b := by
    rw [close,target,hr] at he
    exact (Multiset.cons_inj_right _).mp he
  have hc : clean (· = b) a.2 := (Multiset.eq_replicate.mp he').2
  obtain ⟨l,q,ht⟩ := tiled ha hc (by omega)
  rw [hr] at ht
  have hoe : y.order = x.order := profile_order (profile_iff.mpr hy.equal_U.symm)
  rw [ht.size,hx] at hoe
  have e : l = k := Nat.mul_left_cancel (by omega : 0 < b) (by omega)
  exact ⟨y,q,hy,e ▸ ht⟩

end StanleyRed.Subdivision
