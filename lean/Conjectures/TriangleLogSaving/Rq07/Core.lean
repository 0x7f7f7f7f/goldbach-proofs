import Conjectures.TriangleLogSaving.Rq10.Data

/- SPDX-License-Identifier: Apache-2.0
   A full choice must keep at least nine of the seventeen additional rows.
   The table contains the primary row number and the support table index. -/
namespace Seven
open RQTenData RQTenRefine

def code : ℕ := 0xc10100cd9305eb96ac56a94a84e992a4448501f3c74e1b3260b962a4c911203c68c16284880e182840608080
def pool : List (ℕ × ℕ) := [(149,52), (109,53), (112,55), (7,56), (116,57), (154,58), (162,59), (157,62), (144,63), (135,64), (117,65), (161,67), (151,68), (168,69), (171,70), (170,71), (126,72)]

def without (i : ℕ) : ℕ :=
  if i = 0 then 0x3554b4b52ccd2cb354ad77ffffbff7ffffdfffff7fdfffdfffffff7fefffffffdffe7ffffeffffefefffffffdfffffdffdfffff7ff7fdffffffff7bffffefffbffffbffffbffff7fffbffffbff7ffbffeffffbfffdfffffdfdffefffefffff7fffffdfeffffeffeffffffffdff7dfffff7fffbfffdffffffdff else
  if i = 1 then 0x3554b4b52ccd2cb354ad77ffffbff7ffffdfffff7fdfffdfffffff7fefffffffdffe7ffffeffffdfefffffffdfffffdffefffff7ff7fdffffffff7bffffefffbffffbffffbffff7fffbffffbff7ffbffeffffbfffdfffffdfdffefffefffff7fffffdfeffffeffeffffffffdff7dfffff7fffbfffdffffffdff else
  if i = 2 then 0x3354b4b54ccb2ab2d2ad77ffffafffffffdfffffefdfffeffffffefffffdffbffff7dfffffbffffbffdffffdffffffdffdfffffdff7fdfffffbfffbffbfffffff7fbffff7fffff7ffdfffffdbfff7fffff7ffdfffdfffffdffbfefffffeffbfffffbffefffbfffffff7ffffefff5fffff7ffeffffffff7ffdff else
  if i = 3 then 0x3352b4b54cab2ab2d2ad77ffffbfff7fffdffffefffff7effffbfffffffdffbffff7dfffffbffffbffdffffdffffffdffbfffbffff7fdfffffbfffbffffff7fff7fbffff7fffdffffdfffffdbffdfffffffbfdfffdfffffdffbfefffffeffbfffffbffefffbfffffff7efffffefdfffff7ffeffffffffbffffe else
  if i = 4 then 0x3352b4b54cab2ab2d2ad77ffffbfff7fffdffffefffff7effffbfffffffdffbffff7dfffffbffffbffdffffdffffffdffdfffbffff7fdfffffbfffbffffff7fff7fbffff7fffbffffdfffffdbffdfffffffbfdfffdfffffdffbfefffffeffbfffffbffefffbfffffff7efffffefdfffff7ffeffffffffbffffe else
  if i = 5 then 0x3352b4b54cab2ab2d2ad77ffffbfff7fffdfffffeffff7effffbfffffffdffbffff7dfffffbffffbffdffffdffffffd7fffffbffff7fdfffffbfffbffffff7fff7fbffff7fffdffffdfffffdbffdfffffffbfdfffdfffffdffbfefffffeffbfffffbffefffbfffffff7efffffefdfffff7ffffffbffffbffdff else
  if i = 6 then 0x3352b4b54cab2ab2d2ad77ffffbfff7fffdffffefffff7effffbfffffffdffbffff7dfffffbffffbffdffffdffffffdffffdfbffff7fdfffffbfffbffffff7fff7fbffff7fffdffffdfffffdbffdfffffffbfdfffdfffffdffbfefffffeffbfffffbffefffbfffffff7efffffefdfffff7ffeffffffffbffdff else
  0

def chosenRows : List (ℕ × ℕ) → ℕ → List (ℕ × ℕ)
  | [], _ => []
  | h :: t, k =>
    if k % 2 = 1 then h :: chosenRows t (k / 2) else chosenRows t (k / 2)

def masksOf (l : List (ℕ × ℕ)) : ℕ := l.foldr (fun p s => rows.get p.2 ||| s) 0

def exitMask (k : ℕ) : ℕ :=
  if k < 3000 then (frame code).goal k
  else if k < 3007 then without (k-3000)
  else
    let l := chosenRows pool (k-4000)
    if 9 ≤ l.length then masksOf l else (frame code).goal 0

def machine : Bank := {frame code with goal := exitMask}

def augment (B : Bank) (xs : List ℕ) : Bank :=
  { B with goal := fun i =>
    if i < 200000 then B.goal i else selectMask (B.goal 0) xs (i - 200000) }

lemma combine {B : Bank} {P : ℕ → Prop} (hc : Consistent B P) {xs}
    (hx : Collection B xs) : Consistent (augment B xs) P := by
  refine ⟨?_,hc.dichotomy⟩
  intro i
  change ¬free P (if i < 200000 then B.goal i else selectMask (B.goal 0) xs (i - 200000))
  split
  · exact hc.goals i
  suffices ∀ k, ¬free P (selectMask (B.goal 0) xs k) from this _
  induction hx with
  | empty => intro; exact hc.goals 0
  | add hm _ ih =>
    intro k
    cases k with
    | zero => exact hm P hc
    | succ k => exact ih k

theorem finish (word : ℕ → ℕ) (B : Bank) (d : ℕ) (tree : Tree) {xs : List ℕ} (hx : Collection B xs)
    (test : check word (augment B xs) tree d = true) : Cleared B d := by
  intro P hc hf
  have he := reject word (combine hc hx) tree hf
  rw [test] at he
  contradiction

end Seven
