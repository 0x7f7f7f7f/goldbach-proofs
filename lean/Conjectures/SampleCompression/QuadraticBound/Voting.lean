import Mathlib.Data.Finset.Card

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

namespace Voting

variable {X : Type} {R : Type}

abbrev Record (X : Type) := X × Bool

def mass (H : List R) (w : R → Nat) : Nat :=
  match H with
  | [] => 0
  | f :: H => w f + mass H w

theorem mass_congr (H : List R) {u v : R → Nat} (eq : ∀ f, u f = v f) :
    mass H u = mass H v := by
  induction H with
  | nil => rfl
  | cons f H ih => simp only [mass, eq, ih]

theorem mass_add (H : List R) (u v : R → Nat) :
    mass H (fun f => u f + v f) = mass H u + mass H v := by
  induction H with
  | nil => rfl
  | cons f H ih =>
    simp only [mass, ih]
    omega

theorem mass_scale (H : List R) (w : R → Nat) (c : Nat) :
    mass H (fun f => w f * c) = mass H w * c := by
  induction H with
  | nil => simp [mass]
  | cons f H ih => simp only [mass, ih, Nat.add_mul]

theorem mass_one (H : List R) : mass H (fun _ => 1) = H.length := by
  induction H with
  | nil => rfl
  | cons f H ih => simp only [mass, ih, List.length_cons, Nat.add_comm 1]

theorem mass_member {H : List R} {f : R} (hf : f ∈ H) (w : R → Nat) :
    w f ≤ mass H w := by
  induction H with
  | nil => simp at hf
  | cons g H ih =>
    simp only [List.mem_cons] at hf
    simp only [mass]
    rcases hf with h | h
    · subst g
      omega
    · have := ih h
      omega

variable (eval : R → X → Bool)

def hit (f : R) (x : Record X) : Nat := if eval f x.1 = x.2 then 1 else 0

def hits (U : List (Record X)) (f : R) : Nat :=
  mass U (hit eval f)

def weight (U : List (Record X)) (f : R) : Nat :=
  2 ^ hits eval U f

def support (H : List R) (w : R → Nat) (x : Record X) : Nat :=
  mass H (fun f => w f * hit eval f x)

theorem weight_step (U : List (Record X)) (f : R) (x : Record X) :
    weight eval (x :: U) f = weight eval U f + weight eval U f * hit eval f x := by
  simp only [weight, hits, mass, hit]
  split
  · simp only [Nat.add_comm 1, Nat.pow_succ, Nat.mul_one]
    omega
  · simp

theorem mass_step (U : List (Record X)) (H : List R) (x : Record X) :
    mass H (weight eval (x :: U)) =
      mass H (weight eval U) + support eval H (weight eval U) x := by
  unfold support
  rw [← mass_add]
  exact mass_congr H fun f => weight_step eval U f x

inductive History (H : List R) (S : List (Record X)) : List (Record X) → Prop
  | start : History H S []
  | step {U : List (Record X)} {x : Record X} :
      History H S U → x ∈ S →
      2 * support eval H (weight eval U) x ≤ mass H (weight eval U) →
      History H S (x :: U)

variable {eval} {H : List R} {S U : List (Record X)}

theorem History.subset (run : History eval H S U) : U ⊆ S := by
  induction run with
  | start => simp
  | step _ hx _ ih =>
    intro x h
    rcases List.mem_cons.mp h with h | h
    · exact h ▸ hx
    · exact ih h

theorem History.potential (run : History eval H S U) :
    2 ^ U.length * mass H (weight eval U) ≤ 3 ^ U.length * H.length := by
  induction run with
  | start =>
    have empty : weight eval [] = fun _ => 1 := by
      funext f
      rfl
    simp [empty, mass_one]
  | @step U x _ _ bad ih =>
    let T := mass H (weight eval U)
    let G := support eval H (weight eval U) x
    have step : 2 * (T + G) ≤ 3 * T := by
      change 2 * G ≤ T at bad
      omega
    rw [List.length_cons, Nat.pow_succ, Nat.pow_succ, mass_step]
    calc
      _ = 2 ^ U.length * (2 * (T + G)) := Nat.mul_assoc _ _ _
      _ ≤ 2 ^ U.length * (3 * T) := Nat.mul_le_mul_left _ step
      _ = 3 * (2 ^ U.length * T) := Nat.mul_left_comm _ _ _
      _ ≤ 3 * (3 ^ U.length * H.length) := Nat.mul_le_mul_left 3 ih
      _ = _ := by rw [← Nat.mul_assoc, Nat.mul_comm 3]

def Weak (eval : R → X → Bool) (H : List R) (S : List (Record X)) (q : R → Nat) : Prop :=
  0 < mass H q ∧ ∀ x ∈ S, 3 * mass H q ≤ 4 * support eval H q x

def Empirical (eval : R → X → Bool) (H : List R) (S : List (Record X)) : Prop :=
  ∀ U : List (Record X), U ⊆ S → ∃ f ∈ H, 3 * U.length ≤ 4 * hits eval U f

variable {q : R → Nat}

private theorem weighted_hits (weak : Weak eval H S q) (sub : U ⊆ S) :
    (3 * U.length) * mass H q ≤
      4 * mass H (fun f => q f * hits eval U f) := by
  induction U with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_mul]
    exact Nat.zero_le _
  | cons x U ih =>
    have hx := weak.2 x (sub List.mem_cons_self)
    have tail := ih (fun _ hu => sub (List.mem_cons_of_mem _ hu))
    have sum :
        mass H (fun f => q f * hits eval (x :: U) f) =
          support eval H q x + mass H (fun f => q f * hits eval U f) := by
      unfold support
      rw [← mass_add]
      exact mass_congr H fun f => Nat.mul_add _ _ _
    rw [sum, List.length_cons, Nat.mul_add, Nat.add_mul, Nat.mul_one]
    omega

private theorem strict_deficit
    (bad : ∀ f ∈ H, 4 * hits eval U f < 3 * U.length) (q : R → Nat) :
    4 * mass H (fun f => q f * hits eval U f) + mass H q ≤
      (3 * U.length) * mass H q := by
  induction H with
  | nil => simp [mass]
  | cons f H ih =>
    have tail := ih (fun _ hf => bad _ (List.mem_cons_of_mem _ hf))
    have row := Nat.mul_le_mul_left (q f) (bad f List.mem_cons_self)
    change q f * (4 * hits eval U f + 1) ≤ q f * (3 * U.length) at row
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm (q f) 4,
      Nat.mul_comm (q f) (3 * U.length)] at row
    simp only [mass, Nat.mul_add]
    omega

theorem Weak.empirical (weak : Weak eval H S q) : Empirical eval H S := by
  intro U sub
  apply Classical.byContradiction
  intro noRow
  have bad : ∀ f ∈ H, 4 * hits eval U f < 3 * U.length := by
    intro f hf
    exact Nat.lt_of_not_le (fun good => noRow ⟨f, hf, good⟩)
  have lo := weighted_hits weak sub
  have hi := strict_deficit bad q
  have pos := weak.1
  omega

theorem History.exact_bound (run : History eval H S U) (ok : Empirical eval H S) :
    128 ^ U.length ≤ 81 ^ U.length * H.length ^ 4 := by
  obtain ⟨f, hf, good⟩ := ok U run.subset
  have lo : 2 ^ (U.length + hits eval U f) ≤ 3 ^ U.length * H.length := by
    rw [Nat.pow_add]
    exact Nat.le_trans
      (Nat.mul_le_mul_left _ (mass_member hf (weight eval U))) run.potential
  calc
    128 ^ U.length = 2 ^ (7 * U.length) := (Nat.pow_mul 2 7 U.length).symm
    _ ≤ 2 ^ ((U.length + hits eval U f) * 4) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    _ = (2 ^ (U.length + hits eval U f)) ^ 4 := Nat.pow_mul _ _ _
    _ ≤ (3 ^ U.length * H.length) ^ 4 := Nat.pow_le_pow_left lo _
    _ = 81 ^ U.length * H.length ^ 4 := by
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm U.length 4, Nat.pow_mul]

theorem History.power_bound (run : History eval H S U) (ok : Empirical eval H S) :
    2 ^ U.length ≤ H.length ^ 8 := by
  have key : 2 ^ U.length * (81 ^ U.length) ^ 2 ≤
      H.length ^ 8 * (81 ^ U.length) ^ 2 := by
    calc
      _ = (2 * 81 ^ 2) ^ U.length := by
        rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm U.length 2, Nat.pow_mul]
      _ ≤ (128 ^ 2) ^ U.length := Nat.pow_le_pow_left (by decide) _
      _ = (128 ^ U.length) ^ 2 := by rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
      _ ≤ (81 ^ U.length * H.length ^ 4) ^ 2 :=
        Nat.pow_le_pow_left (run.exact_bound ok) 2
      _ = _ := by
        rw [Nat.mul_pow, ← Nat.pow_mul H.length, Nat.mul_comm]
  exact Nat.le_of_not_gt fun bad =>
    Nat.not_lt_of_ge key (Nat.mul_lt_mul_of_pos_right bad (Nat.pow_pos (Nat.pow_pos (by decide))))

theorem History.length_bound {k : Nat} (run : History eval H S U)
    (ok : Empirical eval H S) (size : H.length ≤ 2 ^ k) :
    U.length ≤ 8 * k := by
  have cap : 2 ^ U.length ≤ 2 ^ (8 * k) := by
    rw [Nat.mul_comm, Nat.pow_mul]
    exact Nat.le_trans (run.power_bound ok) (Nat.pow_le_pow_left size _)
  exact Nat.le_of_not_gt fun bad => Nat.not_lt_of_ge cap (Nat.pow_lt_pow_right (by decide) bad)

def Won (eval : R → X → Bool) (H : List R) (S U : List (Record X)) : Prop :=
  ∀ x ∈ S, mass H (weight eval U) < 2 * support eval H (weight eval U) x

private theorem extend_history {k : Nat} (ok : Empirical eval H S)
    (size : H.length ≤ 2 ^ k) (fuel : Nat) (run : History eval H S U)
    (space : 8 * k ≤ fuel + U.length) :
    ∃ V, History eval H S V ∧ Won eval H S V := by
  induction fuel generalizing U with
  | zero =>
    refine ⟨U, run, ?_⟩
    intro x hx
    apply Nat.lt_of_not_ge
    intro bad
    have bound := (History.step run hx bad).length_bound ok size
    rw [List.length_cons] at bound
    omega
  | succ n ih =>
    by_cases fail : ∃ x ∈ S,
        2 * support eval H (weight eval U) x ≤ mass H (weight eval U)
    · obtain ⟨x, hx, bad⟩ := fail
      apply ih (History.step run hx bad)
      rw [List.length_cons]
      omega
    · exact ⟨U, run, fun x hx => Nat.lt_of_not_ge fun bad => fail ⟨x, hx, bad⟩⟩

def predict (eval : R → X → Bool) (H : List R) (U : List (Record X)) (x : X) : Bool :=
  decide (mass H (weight eval U) < 2 * support eval H (weight eval U) (x, true))

theorem support_partition (eval : R → X → Bool) (H : List R) (w : R → Nat) (x : X) :
    support eval H w (x, true) + support eval H w (x, false) = mass H w := by
  unfold support
  rw [← mass_add]
  apply mass_congr
  intro f
  cases hx : eval f x <;> simp [hit, hx]

theorem Won.correct (win : Won eval H S U) :
    ∀ x ∈ S, predict eval H U x.1 = x.2 := by
  rintro ⟨x, b⟩ hx
  have strict := win _ hx
  cases b with
  | true => exact decide_eq_true strict
  | false =>
    have split := support_partition eval H (weight eval U) x
    apply decide_eq_false
    dsimp only
    omega

theorem finish {k : Nat} (ok : Empirical eval H S) (size : H.length ≤ 2 ^ k) :
    ∃ U, U ⊆ S ∧ U.length ≤ 8 * k ∧ ∀ x ∈ S, predict eval H U x.1 = x.2 := by
  obtain ⟨U, run, win⟩ := extend_history ok size (8 * k) History.start (by simp)
  exact ⟨U, run.subset, run.length_bound ok size, win.correct⟩

theorem mass_perm {α : Type} {a b : List α} (p : a.Perm b) (w : α → Nat) :
    mass a w = mass b w := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [mass, ih]
  | swap => simp only [mass]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem predict_perm {V : List (Record X)} (eval : R → X → Bool) (H : List R)
    (p : U.Perm V) : predict eval H U = predict eval H V := by
  have same : weight eval U = weight eval V := by
    funext f
    unfold weight hits
    rw [mass_perm p]
  funext x
  simp only [predict, same]

structure Records (X : Type) where
  contains : Record X → Prop
  finite : ∃ T : List (Record X), T.Nodup ∧ ∀ x, x ∈ T ↔ contains x

namespace Records

private theorem distinct_list {α : Type} (L : List α) :
    ∃ T : List α, T.Nodup ∧ ∀ x, x ∈ T ↔ x ∈ L := by
  induction L with
  | nil => exact ⟨[], by simp, fun _ => Iff.rfl⟩
  | cons a L ih =>
    obtain ⟨T, nd, mem⟩ := ih
    by_cases h : a ∈ T
    · refine ⟨T, nd, fun x => ?_⟩
      rw [List.mem_cons]
      refine ⟨fun hx => Or.inr ((mem _).mp hx), ?_⟩
      rintro (rfl | hx)
      · exact h
      · exact (mem _).mpr hx
    · refine ⟨a :: T, List.nodup_cons.mpr ⟨h, nd⟩, fun x => ?_⟩
      simp only [List.mem_cons, mem]

def ofList (L : List (Record X)) : Records X :=
  ⟨fun x => x ∈ L, distinct_list L⟩

theorem ext {A B : Records X} (h : ∀ x, A.contains x ↔ B.contains x) : A = B := by
  cases A
  cases B
  congr
  exact funext fun x => propext (h x)

noncomputable def order (A : Records X) : List (Record X) :=
  Classical.choose A.finite

theorem nodup (A : Records X) : A.order.Nodup :=
  (Classical.choose_spec A.finite).1

theorem mem_order (A : Records X) (x : Record X) : x ∈ A.order ↔ A.contains x :=
  (Classical.choose_spec A.finite).2 x

theorem mem_ofList (L : List (Record X)) (x : Record X) :
    x ∈ (ofList L).order ↔ x ∈ L :=
  mem_order _ _

private theorem length_le_of_subset {α : Type} {T L : List α} (nd : T.Nodup) (sub : T ⊆ L) :
    T.length ≤ L.length := by
  classical
  induction T generalizing L with
  | nil => exact Nat.zero_le _
  | cons a T ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nd
    have ha : a ∈ L := sub List.mem_cons_self
    have tail : T ⊆ L.erase a := by
      intro x hx
      have ne : x ≠ a := by
        intro eq
        exact fresh (eq ▸ hx)
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ hx))
    have bound := ih rest tail
    rw [(List.perm_cons_erase ha).length_eq, List.length_cons, List.length_cons]
    exact Nat.add_le_add_right bound _

theorem order_length (L : List (Record X)) : (ofList L).order.length ≤ L.length :=
  length_le_of_subset (nodup _) (fun x hx => (mem_ofList L x).mp hx)

end Records

structure Message (X : Type) where
  kept : Records X
  bits : List Bool

namespace Code

def unary (n : Nat) : List Bool :=
  List.replicate n true ++ [false]

def readUnary : List Bool → Nat × List Bool
  | [] => (0, [])
  | false :: bs => (0, bs)
  | true :: bs =>
    let z := readUnary bs
    (z.1 + 1, z.2)

theorem readUnary_append (n : Nat) (bs : List Bool) :
    readUnary (unary n ++ bs) = (n, bs) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : unary (n + 1) = true :: unary n := by
      simp [unary, List.replicate_succ]
    rw [h, List.cons_append, readUnary, ih]

variable {α : Type}

def read : List α → List Bool → List α × List α
  | [], _ => ([], [])
  | _ :: _, [] => ([], [])
  | a :: T, flag :: bits =>
    let countRest := readUnary bits
    let tail := read T countRest.2
    (if flag then a :: tail.1 else tail.1,
     List.replicate countRest.1 a ++ tail.2)

variable [BEq α] [LawfulBEq α]

def regroup (T U : List α) : List α :=
  T.flatMap fun a => List.replicate (U.count a) a

private theorem count_regroup (T U : List α) (nd : T.Nodup) (a : α) :
    (regroup T U).count a = if a ∈ T then U.count a else 0 := by
  induction T with
  | nil => simp [regroup]
  | cons b T ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nd
    have step : regroup (b :: T) U = List.replicate (U.count b) b ++ regroup T U := rfl
    rw [step, List.count_append, List.count_replicate, ih rest]
    by_cases h : b = a
    · subst b
      simp [fresh]
    · simp [h, Ne.symm h]

theorem regroup_perm {T U : List α} (nd : T.Nodup) (sub : U ⊆ T) :
    (regroup T U).Perm U := by
  apply List.perm_iff_count.mpr
  intro a
  rw [count_regroup T U nd]
  split
  · rfl
  · next missing =>
    exact (List.count_eq_zero_of_not_mem fun hx => missing (sub hx)).symm

def write (P U : List α) : List α → List Bool
  | [] => []
  | a :: T => (P.contains a) :: (unary (U.count a) ++ write P U T)

omit [LawfulBEq α] in
theorem read_write (P U T : List α) (padding : List Bool) :
    read T (write P U T ++ padding) =
      (T.filter P.contains, regroup T U) := by
  induction T with
  | nil => rfl
  | cons a T ih =>
    rw [write, List.cons_append, List.append_assoc, read, readUnary_append]
    simp only [ih, List.filter_cons, regroup, List.flatMap_cons]

omit [LawfulBEq α] in
theorem write_length (P U T : List α) :
    (write P U T).length = 2 * T.length + (regroup T U).length := by
  induction T with
  | nil => rfl
  | cons a T ih =>
    have step : regroup (a :: T) U = List.replicate (U.count a) a ++ regroup T U := rfl
    rw [write, List.length_cons, List.length_append, ih, step, List.length_append]
    simp only [unary, List.length_append, List.length_replicate, List.length_cons, List.length_nil]
    omega

theorem filter_mem {P T : List α} (sub : P ⊆ T) (a : α) :
    a ∈ T.filter P.contains ↔ a ∈ P := by
  simp only [List.mem_filter, List.contains_iff_mem]
  exact ⟨And.right, fun h => ⟨sub h, h⟩⟩

theorem write_perm {P P' U U' : List α} (same : ∀ a, a ∈ P ↔ a ∈ P')
    (upd : U.Perm U') (T : List α) : write P U T = write P' U' T := by
  induction T with
  | nil => rfl
  | cons a T ih =>
    have h : P.contains a = P'.contains a := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.contains_iff_mem, same]
    rw [write, write, h, upd.count_eq a, ih]

end Code

def domain (P : List (Record X)) (x : X) : Prop := ∃ b, (x, b) ∈ P

def width (p k : Nat) : Nat := 2 * (p + 8 * k) + 8 * k

noncomputable section

open scoped Classical

def pack (P U : List (Record X)) (bits : Nat) : Message X :=
  let A := Records.ofList (P ++ U)
  let raw := Code.write P U A.order
  ⟨A, raw ++ List.replicate (bits - raw.length) false⟩

theorem pack_eq {P P' U U' : List (Record X)} (same : ∀ a, a ∈ P ↔ a ∈ P')
    (upd : U.Perm U') (bits : Nat) : pack P U bits = pack P' U' bits := by
  have kept : Records.ofList (P ++ U) = Records.ofList (P' ++ U') := by
    apply Records.ext
    intro a
    change a ∈ P ++ U ↔ a ∈ P' ++ U'
    simp only [List.mem_append, same, upd.mem_iff]
  unfold pack
  simp only [kept, Code.write_perm same upd]

def decode (eval : R → X → Bool) (menu : (X → Prop) → List R) (msg : Message X) : X → Bool :=
  let parsed := Code.read msg.kept.order msg.bits
  predict eval (menu (domain parsed.1)) parsed.2

private theorem seed_sub (P U : List (Record X)) :
    P ⊆ (Records.ofList (P ++ U)).order :=
  fun _ h => (Records.mem_ofList _ _).mpr (List.mem_append_left _ h)

private theorem updates_sub (P U : List (Record X)) :
    U ⊆ (Records.ofList (P ++ U)).order :=
  fun _ h => (Records.mem_ofList _ _).mpr (List.mem_append_right _ h)

theorem decode_pack (eval : R → X → Bool) (menu : (X → Prop) → List R)
    (P U : List (Record X)) (bits : Nat) :
    decode eval menu (pack P U bits) = predict eval (menu (domain P)) U := by
  let T := (Records.ofList (P ++ U)).order
  have seed : domain (T.filter P.contains) = domain P := by
    funext x
    apply propext
    exact exists_congr fun b => Code.filter_mem (seed_sub P U) (x, b)
  have upd : (Code.regroup T U).Perm U :=
    Code.regroup_perm (Records.nodup _) (updates_sub P U)
  simp only [decode, pack, Code.read_write]
  rw [seed]
  exact predict_perm eval _ upd

theorem payload_length (P U : List (Record X)) :
    let T := (Records.ofList (P ++ U)).order
    (Code.write P U T).length = 2 * T.length + U.length := by
  dsimp only
  rw [Code.write_length, (Code.regroup_perm (Records.nodup _) (updates_sub P U)).length_eq]

def Fits (S : List (Record X)) (p k : Nat) (m : Message X) : Prop :=
  (∀ a, m.kept.contains a → a ∈ S) ∧
  m.kept.order.length ≤ p + 8 * k ∧ m.bits.length = width p k

theorem Fits.total {p k : Nat} {m : Message X} (h : Fits S p k m) :
    m.kept.order.length + m.bits.length ≤ 3 * p + 32 * k := by
  have len := h.2.1
  rw [h.2.2, width]
  omega

theorem pack_fits {P U : List (Record X)} {p k : Nat}
    (seed : P ⊆ S) (updates : U ⊆ S) (hp : P.length ≤ p) (hu : U.length ≤ 8 * k) :
    Fits S p k (pack P U (width p k)) := by
  have size : (Records.ofList (P ++ U)).order.length ≤ p + 8 * k := by
    apply Nat.le_trans (Records.order_length _)
    rw [List.length_append]
    exact Nat.add_le_add hp hu
  refine ⟨?_, size, ?_⟩
  · intro a h
    change a ∈ P ++ U at h
    exact (List.mem_append.mp h).elim (fun ha => seed ha) (fun ha => updates ha)
  · simp only [pack, List.length_append, List.length_replicate, payload_length, width]
    omega

theorem unordered_compression (eval : R → X → Bool) (menu : (X → Prop) → List R)
    {P : List (Record X)} {p k : Nat} (seed : P ⊆ S) (hp : P.length ≤ p)
    (ok : Empirical eval (menu (domain P)) S) (size : (menu (domain P)).length ≤ 2 ^ k) :
    ∃ msg : Message X, Fits S p k msg ∧
      ∀ a ∈ S, decode eval menu msg a.1 = a.2 := by
  obtain ⟨U, updates, hu, correct⟩ := finish ok size
  refine ⟨pack P U (width p k), pack_fits seed updates hp hu, ?_⟩
  rw [decode_pack]
  exact correct

theorem fixed_menu {k : Nat} (ok : Empirical eval H S) (size : H.length ≤ 2 ^ k) :
    ∃ msg : Message X, Fits S 0 k msg ∧
      ∀ a ∈ S, decode eval (fun _ => H) msg a.1 = a.2 :=
  unordered_compression eval (fun _ => H) (P := []) (by simp) (Nat.le_refl _) ok size

theorem Weak.unordered_compression (menu : (X → Prop) → List R)
    {P : List (Record X)} {p k : Nat} (seed : P ⊆ S) (hp : P.length ≤ p)
    (ok : Weak eval (menu (domain P)) S q) (size : (menu (domain P)).length ≤ 2 ^ k) :
    ∃ msg : Message X, Fits S p k msg ∧
      ∀ a ∈ S, decode eval menu msg a.1 = a.2 :=
  Voting.unordered_compression eval menu seed hp ok.empirical size

theorem simultaneous (eval : R → X → Bool) (menu : (X → Prop) → List R)
    (admissible : Records X → Prop) (p k : Nat)
    (seeds : ∀ A : Records X, admissible A →
      ∃ P : List (Record X), P ⊆ A.order ∧ P.length ≤ p ∧
        Empirical eval (menu (domain P)) A.order ∧ (menu (domain P)).length ≤ 2 ^ k) :
    ∃ encode : Records X → Message X, ∀ A : Records X, admissible A →
      Fits A.order p k (encode A) ∧
      ∀ a, A.contains a → decode eval menu (encode A) a.1 = a.2 := by
  have success (A : Records X) (h : admissible A) :
      ∃ msg, Fits A.order p k msg ∧ ∀ a ∈ A.order, decode eval menu msg a.1 = a.2 := by
    obtain ⟨P, sub, hp, ok, size⟩ := seeds A h
    exact unordered_compression eval menu sub hp ok size
  let encode := fun A => if h : admissible A then Classical.choose (success A h)
                           else pack [] [] (width p k)
  refine ⟨encode, fun A h => ?_⟩
  have spec := Classical.choose_spec (success A h)
  simp only [encode, dite_eq_left h]
  exact ⟨spec.1, fun a ha => spec.2 a ((A.mem_order a).mpr ha)⟩

end

end Voting
