import Conjectures.LanglandsBridges.TenParameterContactChart.RootTable

/-! Evaluate the root action on lists of signed words in the contact variables.
    No polynomial normalisation is required for the transition identities. -/
noncomputable section
namespace TC.Calc

abbrev Mon := List (Fin 57)
abbrev Terms := List (ℤ × Mon)
abbrev State := (Fin 8 → Terms) × (L → Terms)
variable {R : Type} [CommRing R]

def word (m : Mon) : A R := (m.map v).prod
def eval (t : Terms) : A R := (t.map fun z => (z.1 : A R) * word z.2).sum
def mul (c : ℤ) (m : Mon) (t : Terms) : Terms :=
  if c = 0 then [] else t.map fun z => (c * z.1, m ++ z.2)

@[simp] theorem word_nil : word [] = (1 : A R) := rfl
@[simp] theorem word_cons (i : Fin 57) (m : Mon) :
    word (i :: m) = v i * (word m : A R) := by simp [word]
@[simp] theorem word_append (m n : Mon) :
    word (m ++ n) = word m * (word n : A R) := by simp [word]
@[simp] theorem eval_nil : eval [] = (0 : A R) := rfl
@[simp] theorem eval_cons (z : ℤ × Mon) (t : Terms) :
    eval (z :: t) = (z.1 : A R) * word z.2 + eval t := by simp [eval]
@[simp] theorem eval_append (t u : Terms) :
    eval (t ++ u) = eval t + (eval u : A R) := by simp [eval]
@[simp] theorem eval_mul (c : ℤ) (m : Mon) (t : Terms) :
    eval (mul c m t) = (c : A R) * word m * eval t := by
  by_cases zero : c = 0
  · simp [zero,mul]
  induction t with
  | nil => simp [mul,zero]
  | cons z t ih =>
    have h : mul c m (z :: t) = (c * z.1,m ++ z.2) :: mul c m t := by simp [mul,zero]
    rw [h,eval_cons,eval_cons,ih,word_append, Int.cast_mul]
    ring

def eqL (p q : L) : Bool :=
  p 0 == q 0 && p 1 == q 1 && p 2 == q 2 && p 3 == q 3 &&
  p 4 == q 4 && p 5 == q 5 && p 6 == q 6 && p 7 == q 7

theorem eqL_spec (p q : L) : eqL p q = true ↔ p = q := by
  simp only [eqL,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩
    funext i
    fin_cases i <;> assumption
  · rintro rfl
    simp

def charge (α : L) (p : State) (i : Fin 57) : Terms :=
  (List.finRange 8).flatMap fun j =>
    mul (-(fastB α (e j) + fastB (e j) α)) [i] (p.1 j)

def stepT (γ : Fin 57 → L) (p : State) (i : Fin 57) : State :=
  let α := γ i
  ((fun j => p.1 j ++ mul (-α j) [i] (p.2 (-α))),
   (fun b => if fastB b b = 1 then p.2 b ++
     (if eqL b α then mul 1 [i,i] (p.2 (-α)) ++ charge α p i else []) ++
     (if fastB (b - α) (b - α) = 1 then
       mul (if fastB α (b - α) % 2 = 0 then 1 else -1) [i] (p.2 (b - α))
      else []) else []))

def start : State := (fun _ => [], fun t => if eqL t (-θ) then [(1,[])] else [])

def read (p : State) : (Fin 8 → A R) × (L → A R) :=
  (fun i => eval (p.1 i), fun b => eval (p.2 b))

theorem eval_flatMap {D : Type} (l : List D) (f : D → Terms) :
    eval (l.flatMap f) = ((l.map fun i => (eval (f i) : A R))).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.flatMap_cons,eval_append,ih,List.map_cons,List.sum_cons]

theorem eval_charge (α : L) (p : State) (i : Fin 57) :
    (eval (charge α p i) : A R) =
    -v i * ∑ j, ((B α (e j) + B (e j) α : ℤ) : A R) * eval (p.1 j) := by
  rw [charge,eval_flatMap,← List.ofFn_eq_map,List.sum_ofFn,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [eval_mul,word_cons,word_nil,mul_one,B_fast,Int.cast_neg]
  ring

theorem read_step (γ : Fin 57 → L) (p : State) (i : Fin 57) :
    (read (stepT γ p i) : (Fin 8 → A R) × (L → A R)) = step γ (read p) i := by
  apply Prod.ext
  · funext j
    simp only [read,stepT,step,eval_append,eval_mul,word_cons,word_nil,mul_one,Int.cast_neg]
    ring
  · funext b
    dsimp only [read,stepT,step]
    simp only [eqL_spec,B_fast,apply_ite eval,eval_append,eval_mul,eval_nil,eval_charge,
      word_cons,word_nil,mul_one,Int.cast_one]
    split_ifs <;> try simp only [Int.cast_one,Int.cast_neg]
    all_goals ring

def formal (γ : Fin 57 → L) : State :=
  (List.finRange 57).reverse.foldl (stepT γ) start

theorem read_formal (γ : Fin 57 → L) :
    read (formal γ) = (act γ : (Fin 8 → A R) × (L → A R)) := by
  have go (l : List (Fin 57)) (p : State) :
      read (l.foldl (stepT γ) p) =
        (l.foldl (step γ) (read p) : (Fin 8 → A R) × (L → A R)) := by
    induction l generalizing p with
    | nil => rfl
    | cons i l ih => rw [List.foldl_cons,List.foldl_cons,ih,read_step]
  rw [formal,go,act]
  congr 1
  apply Prod.ext
  · funext j
    rfl
  · funext t
    simp [read,start,eqL_spec,apply_ite eval]

end TC.Calc
