import Conjectures.LanglandsBridges.HighestRootCommonFibres.Model

noncomputable section
namespace HRC
open EIC (L Rt Op x)
open ERL (F O inc)

variable {K k : Type} [Field K] [Field k]

theorem word_foldl (l : List (L × K)) (g : Op K) :
    l.foldl (fun h p => x p.1 p.2 * h) g = word l * g := by
  unfold word
  induction l generalizing g with
  | nil => rw [List.foldl_nil, List.foldl_nil, one_mul]
  | cons p l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih, ih (x p.1 p.2 * 1), mul_one, mul_assoc]

theorem word_append (l m : List (L × K)) : word (l ++ m) = word m * word l := by
  rw [word, List.foldl_append, word_foldl]
  rfl

theorem word_singleton (p : L × K) : word [p] = x p.1 p.2 := by
  simp [word]

theorem word_cons (p : L × K) (l : List (L × K)) :
    word (p :: l) = word l * x p.1 p.2 := by
  simpa only [List.singleton_append, word_singleton] using word_append [p] l

theorem Kgrp_word {g : Op (F k)} (hg : g ∈ Kgrp k) :
    ∃ l : List (L × O k), (∀ b ∈ l, Rt b.1) ∧
      word (l.map (fun b => (b.1, inc k b.2))) = g := by
  induction hg using Submonoid.closure_induction with
  | mem h hh =>
    obtain ⟨a, ha, z, ⟨w, rfl⟩, rfl⟩ := hh
    refine ⟨[(a, w)], ?_, ?_⟩
    · intro b hb
      obtain rfl := List.mem_singleton.mp hb
      exact ha
    · rw [List.map_singleton, word_singleton]
  | one => exact ⟨[], by simp, rfl⟩
  | mul g h _ _ hg hh =>
    obtain ⟨l, hl, he⟩ := hg
    obtain ⟨m, hm, hf⟩ := hh
    refine ⟨m ++ l, ?_, ?_⟩
    · intro b hb
      exact (List.mem_append.mp hb).elim (hm b) (hl b)
    · rw [List.map_append, word_append, he, hf]

theorem word_Kgrp (l : List (L × O k)) (hl : ∀ b ∈ l, Rt b.1) :
    word (l.map (fun b => (b.1, inc k b.2))) ∈ Kgrp k := by
  induction l with
  | nil => exact (Kgrp k).one_mem
  | cons p l ih =>
    rw [List.map_cons, word_cons]
    apply (Kgrp k).mul_mem (ih (fun b hb => hl b (List.mem_cons_of_mem _ hb)))
    exact Submonoid.subset_closure ⟨p.1, hl p (List.mem_cons_self ..),
      inc k p.2, ERL.intg_inc _, rfl⟩

end HRC
end
