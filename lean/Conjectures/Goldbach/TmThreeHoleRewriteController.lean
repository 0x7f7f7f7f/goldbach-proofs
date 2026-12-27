import Mathlib

theorem Conjectures.Goldbach.TmThreeHoleRewriteController : (by
  classical
  exact (
    let Tape := ℤ → Bool
    let Cfg := fun k : ℕ => Fin k × ℤ × Tape
    let Table := fun k : ℕ => Fin k → Bool → Option (Bool × Bool × Fin k)
    let step := fun {k : ℕ} (M : Table k) (z : Cfg k) =>
      let h := z.2.1
      let w := z.2.2
      (M z.1 (w h)).map fun (bit, right, nextState) =>
        (nextState, h + (if right then (1 : ℤ) else -1),
          fun i : ℤ => if i = h then bit else w i)
    let run := fun {k : ℕ} (M : Table k) (z : Cfg k) (t : ℕ) =>
      Nat.rec (motive := fun _ => Option (Cfg k)) (some z)
        (fun _ r => r.bind (step M)) t
    let holes := fun (n a b c : ℤ) (i : ℤ) =>
      decide (0 ≤ i ∧ i ≤ n ∧ i ≠ a ∧ i ≠ b ∧ i ≠ c)
    let block := fun (l r g : ℤ) (i : ℤ) =>
      decide (l ≤ i ∧ i ≤ r ∧ i ≠ g)
    ∃ (M : Table 18) (start finish : Fin 18), start ≠ finish ∧
      ∀ n a b c : ℤ, 2 ≤ a → a < b → b + 3 ≤ c → c < n →
        let z : Cfg 18 := (start, n + 4, holes n a b c)
        let goal : Cfg 18 := if a = 2 ∧ c = b + 3 then
          (finish, -1, block (-1) n (n - 3))
          else (finish, 1, block 1 n b)
        ∃ t : ℕ, 0 < t ∧ run M z t = some goal ∧
          ∀ j : ℕ, j < t → ∀ w : Cfg 18, run M z j = some w → w.1 ≠ finish
  )) := by
  classical
  intro Tape Cfg Table step run holes block
  let M : Table 18 := fun s v =>
    match s.val with
    | 0 => some (v,false,if v then 1 else 0)
    | 1 => some (true,false,if v then 1 else 2)
    | 2 => some (true,false,3)
    | 3 => some (true,false,if v then 4 else 8)
    | 4 => some (v,false,if v then 5 else 9)
    | 5 => some (v,false,if v then 5 else 6)
    | 6 => some (true,false,if v then 6 else 7)
    | 7 => if v then some (true,false,7) else some (false,true,8)
    | 8 => if v then some (false,true,17) else some (true,false,10)
    | 9 => some (true,false,if v then 9 else 10)
    | 10 => some (v,false,if v then 11 else 15)
    | 11 => if v then some (true,false,12) else some (false,true,17)
    | 12 => if v then some (true,false,7) else some (true,true,13)
    | 13 => some (false,true,if v then 13 else 14)
    | 14 => if v then some (false,true,14) else some (false,false,2)
    | 15 => some (true,false,if v then 11 else 15)
    | _ => none
  let R (s : Fin 18) (i : ℤ) (f : Tape) (t : Fin 18) (j : ℤ) (g : Tape) : Prop :=
    ∃ h : ℕ, run M (s,i,f) h = some (t,j,g) ∧
      ∀ k : ℕ, k < h → ∀ w : Cfg 18, run M (s,i,f) k = some w → w.1 ≠ 17
  have addrun {z w : Cfg 18} {m : ℕ} (h : run M z m = some w) (k : ℕ) :
      run M z (m+k) = run M w k := by
    induction k with
    | zero => exact h
    | succ k ih =>
      change (run M z (m+k)).bind (step M) = (run M w k).bind (step M)
      rw [ih]
  have cat {s t u : Fin 18} {i j k : ℤ} {f g v : Tape}
      (h : R s i f t j g) (l : R t j g u k v) : R s i f u k v := by
    obtain ⟨a,ha,ea⟩ := h
    obtain ⟨b,hb,eb⟩ := l
    refine ⟨a+b,(addrun ha b).trans hb,?_⟩
    intro c hc w hw
    by_cases e : c < a
    · exact ea c e w hw
    · apply eb (c-a) (by omega) w
      rw [← addrun ha, Nat.add_sub_of_le (by omega : a ≤ c)]
      exact hw
  have refl (s : Fin 18) (i : ℤ) (f : Tape) : R s i f s i f :=
    ⟨0,rfl,fun k hk => by omega⟩
  have go {s t : Fin 18} {i j : ℤ} {f g : Tape} (x y d : Bool)
      (hs : s ≠ 17) (hm : M s x = some (y,d,t)) (hr : f i = x)
      (hj : i + (if d then (1:ℤ) else -1) = j)
      (hg : ∀ k, (if k=i then y else f k) = g k) : R s i f t j g := by
    refine ⟨1,?_,?_⟩
    · change step M (s,i,f) = _
      dsimp only [step]
      rw [hr,hm]
      change some (t, i + (if d then (1:ℤ) else -1), fun k => if k=i then y else f k) = _
      rw [hj,funext hg]
    · intro k hk w hw
      obtain rfl : k = 0 := by omega
      change some (s,i,f) = some w at hw
      rw [← Option.some.inj hw]
      exact hs
  have keep {s t : Fin 18} {i j : ℤ} {f : Tape} (x d : Bool)
      (hs : s ≠ 17) (hm : M s x = some (x,d,t)) (hr : f i = x)
      (hj : i + (if d then (1:ℤ) else -1) = j) : R s i f t j f := by
    refine go x x d hs hm hr hj ?_
    intro k
    split
    · subst k; exact hr.symm
    · rfl
  have left (s : Fin 18) (F : ℤ → Tape) (i j : ℤ) (le : j ≤ i)
      (h : ∀ k, j < k → k ≤ i → R s k (F k) s (k-1) (F (k-1))) :
      R s i (F i) s j (F j) := by
    generalize eq : (i-j).toNat = m
    induction m generalizing i with
    | zero =>
      obtain rfl : i = j := by omega
      exact refl _ _ _
    | succ m ih =>
      exact cat (h i (by omega) le_rfl)
        (ih (i-1) (by omega) (fun k hk he => h k hk (by omega)) (by omega))
  have right (s : Fin 18) (F : ℤ → Tape) (i j : ℤ) (le : i ≤ j)
      (h : ∀ k, i ≤ k → k < j → R s k (F k) s (k+1) (F (k+1))) :
      R s i (F i) s j (F j) := by
    generalize eq : (j-i).toNat = m
    induction m generalizing i with
    | zero =>
      obtain rfl : i = j := by omega
      exact refl _ _ _
    | succ m ih =>
      exact cat (h i le_rfl (by omega))
        (ih (i+1) (by omega) (fun k hk he => h k (by omega) he) (by omega))
  refine ⟨M,0,17,by decide,?_⟩
  intro n a b c ha hb hc hn z goal
  let A := holes n a b c
  let B : Tape := fun i => decide (0 ≤ i ∧ i ≤ n ∧ i ≠ a ∧ i ≠ b)
  let F := block 0 n b
  have down {s : Fin 18} (V : Tape) (i j : ℤ) (e : j ≤ i)
      (hs : s ≠ 17) (hm : M s true = some (true,false,s))
      (h : ∀ k : ℤ, j < k → k ≤ i → V k = true) : R s i V s j V :=
    left s (fun _ => V) i j e fun k hk he =>
      keep true false hs hm (h k hk he) (by simp; omega)
  have init : R 0 (n+4) A 0 n A := by
    apply left 0 (fun _ => A) _ _ (by omega)
    intro k hk he
    exact keep false false (by decide) rfl (by simp [A,holes]; omega) (by simp; omega)
  have enter : R 0 n A 1 (n-1) A :=
    keep true false (by decide) rfl (by simp [A,holes]; omega) (by simp; omega)
  have sweep : R 1 (n-1) A 1 c A :=
    down A _ _ (by omega) (by decide) rfl (by intro k hk he; simp [A,holes]; omega)
  have fixC : R 1 c A 2 (c-1) B := by
    refine go false true false (by decide) rfl (by simp [A,holes]) (by simp; omega) ?_
    intro k
    split <;> rw [Bool.eq_iff_iff] <;> simp [A,holes,B] <;> omega
  have c1 : R 2 (c-1) B 3 (c-2) B :=
    keep true false (by decide) rfl (by simp [B]; omega) (by simp; omega)
  have c2 : R 3 (c-2) B 4 (c-3) B :=
    keep true false (by decide) rfl (by simp [B]; omega) (by simp; omega)
  have toC := cat init (cat enter (cat sweep (cat fixC (cat c1 c2))))
  have normal (i : ℤ) (hi : -1 ≤ i) (hi' : i < b) :
      R 7 i F 17 1 (block 1 n b) := by
    have walk : R 7 i F 7 (-1) F :=
      down F _ _ hi (by decide) rfl (by intro k hk he; simp [F,block]; omega)
    have turn : R 7 (-1) F 8 0 F :=
      keep false true (by decide) rfl (by simp [F,block]) (by decide)
    refine cat walk (cat turn ?_)
    refine go true false true (by decide) rfl (by simp [F,block]; omega) (by decide) ?_
    intro k
    split <;> rw [Bool.eq_iff_iff] <;> simp [F,block] <;> omega
  have out (p : ℤ) (w : Tape) (eg : goal = (17,p,w))
      (path : R 0 (n+4) A 17 p w) :
      ∃ t : ℕ, 0 < t ∧ run M z t = some goal ∧
        ∀ j : ℕ, j < t → ∀ w : Cfg 18, run M z j = some w → w.1 ≠ 17 := by
    obtain ⟨t,ht,he⟩ := path
    rw [eg]
    refine ⟨t,?_,ht,he⟩
    cases t with
    | zero =>
      change some ((0 : Fin 18),n+4,A) = some (17,p,w) at ht
      have h := congrArg Prod.fst (Option.some.inj ht)
      exact False.elim ((by decide : (0:Fin 18) ≠ 17) h)
    | succ t => omega
  by_cases gap : c = b+3
  · have pivot : R 4 (c-3) B 9 (b-1) B :=
      keep false false (by decide) rfl (by simp [B]; omega) (by simp; omega)
    have back : R 9 (b-1) B 9 a B :=
      down B _ _ (by omega) (by decide) rfl (by intro k hk he; simp [B]; omega)
    have fixA : R 9 a B 10 (a-1) F := by
      refine go false true false (by decide) rfl (by simp [B]) (by simp; omega) ?_
      intro k
      split <;> rw [Bool.eq_iff_iff] <;> simp [B,F,block] <;> omega
    have a1 : R 10 (a-1) F 11 (a-2) F :=
      keep true false (by decide) rfl (by simp [F,block]; omega) (by simp; omega)
    have a2 : R 11 (a-2) F 12 (a-3) F :=
      keep true false (by decide) rfl (by simp [F,block]; omega) (by simp; omega)
    have pre := cat toC (cat pivot (cat back (cat fixA (cat a1 a2))))
    by_cases edge : a = 2
    · let wipe : ℤ → Tape := fun i k => decide (k = -1 ∨ (i ≤ k ∧ k ≤ n ∧ k ≠ b))
      let fill : ℤ → Tape := fun i k => decide (k = -1 ∨ (i < k ∧ k ≤ n ∧ k ≠ n-3))
      have mark : R 12 (a-3) F 13 0 (wipe 0) := by
        refine go false true true (by decide) rfl (by simp [F,block]; omega) (by simp; omega) ?_
        intro k
        split <;> rw [Bool.eq_iff_iff] <;> simp [F,block,wipe] <;> omega
      have clear1 : R 13 0 (wipe 0) 13 b (wipe b) := by
        apply right 13 wipe _ _ (by omega)
        intro k hk he
        refine go true false true (by decide) rfl (by simp [wipe]; omega) rfl ?_
        intro x
        split <;> rw [Bool.eq_iff_iff] <;> simp [wipe] <;> omega
      have skipB : R 13 b (wipe b) 14 (b+1) (wipe (b+1)) := by
        refine go false false true (by decide) rfl (by simp [wipe]; omega) rfl ?_
        intro k
        split <;> rw [Bool.eq_iff_iff] <;> simp [wipe] <;> omega
      have clear2 : R 14 (b+1) (wipe (b+1)) 14 (n+1) (wipe (n+1)) := by
        apply right 14 wipe _ _ (by omega)
        intro k hk he
        refine go true false true (by decide) rfl (by simp [wipe]; omega) rfl ?_
        intro x
        split <;> rw [Bool.eq_iff_iff] <;> simp [wipe] <;> omega
      have rev : R 14 (n+1) (wipe (n+1)) 2 n (fill n) := by
        refine go false false false (by decide) rfl (by simp [wipe]; omega) (by simp) ?_
        intro k
        split <;> rw [Bool.eq_iff_iff] <;> simp [wipe,fill] <;> omega
      have n1 : R 2 n (fill n) 3 (n-1) (fill (n-1)) := by
        refine go false true false (by decide) rfl (by simp [fill]; omega) (by simp; omega) ?_
        intro k
        split <;> rw [Bool.eq_iff_iff] <;> simp [fill] <;> omega
      have n2 : R 3 (n-1) (fill (n-1)) 8 (n-2) (fill (n-2)) := by
        refine go false true false (by decide) rfl (by simp [fill]; omega) (by simp; omega) ?_
        intro k
        split <;> rw [Bool.eq_iff_iff] <;> simp [fill] <;> omega
      have n3 : R 8 (n-2) (fill (n-2)) 10 (n-3) (fill (n-3)) := by
        refine go false true false (by decide) rfl (by simp [fill]; omega) (by simp; omega) ?_
        intro k
        split <;> rw [Bool.eq_iff_iff] <;> simp [fill] <;> omega
      have hole : R 10 (n-3) (fill (n-3)) 15 (n-4) (fill (n-4)) := by
        refine go false false false (by decide) rfl (by simp [fill]; omega) (by simp; omega) ?_
        intro k
        split <;> rw [Bool.eq_iff_iff] <;> simp [fill] <;> omega
      have restore : R 15 (n-4) (fill (n-4)) 15 (-1) (fill (-1)) := by
        apply left 15 fill _ _ (by omega)
        intro k hk he
        refine go false true false (by decide) rfl (by simp [fill]; omega) (by simp; omega) ?_
        intro x
        split <;> rw [Bool.eq_iff_iff] <;> simp [fill] <;> omega
      have last : R 15 (-1) (fill (-1)) 11 (-2) (fill (-1)) :=
        keep true false (by decide) rfl (by simp [fill]) (by decide)
      have endp : R 11 (-2) (fill (-1)) 17 (-1) (block (-1) n (n-3)) := by
        refine go false false true (by decide) rfl (by simp [fill]) (by decide) ?_
        intro k
        split <;> rw [Bool.eq_iff_iff] <;> simp [fill,block] <;> omega
      have toN := cat mark (cat clear1 (cat skipB (cat clear2 rev)))
      have toHole := cat n1 (cat n2 (cat n3 hole))
      exact out _ _ (by simp [goal,edge,gap])
        (cat pre (cat toN (cat toHole (cat restore (cat last endp)))))
    · have fail : R 12 (a-3) F 7 (a-4) F :=
        keep true false (by decide) rfl (by simp [F,block]; omega) (by simp; omega)
      exact out _ _ (by simp [goal,edge]) (cat pre (cat fail (normal _ (by omega) (by omega))))
  · have miss : R 4 (c-3) B 5 (c-4) B :=
      keep true false (by decide) rfl (by simp [B]; omega) (by simp; omega)
    have back : R 5 (c-4) B 5 b B :=
      down B _ _ (by omega) (by decide) rfl (by intro k hk he; simp [B]; omega)
    have crossB : R 5 b B 6 (b-1) B :=
      keep false false (by decide) rfl (by simp [B]) (by simp; omega)
    have findA : R 6 (b-1) B 6 a B :=
      down B _ _ (by omega) (by decide) rfl (by intro k hk he; simp [B]; omega)
    have fixA : R 6 a B 7 (a-1) F := by
      refine go false true false (by decide) rfl (by simp [B]) (by simp; omega) ?_
      intro k
      split <;> rw [Bool.eq_iff_iff] <;> simp [B,F,block] <;> omega
    have pre := cat toC (cat miss (cat back (cat crossB (cat findA fixA))))
    exact out _ _ (by simp [goal,gap]) (cat pre (normal _ (by omega) (by omega)))
