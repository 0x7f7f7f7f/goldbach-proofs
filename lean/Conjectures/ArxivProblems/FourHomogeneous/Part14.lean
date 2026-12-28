import Conjectures.ArxivProblems.FourHomogeneous.Part01
import Conjectures.ArxivProblems.FourHomogeneous.Part04
import Conjectures.ArxivProblems.FourHomogeneous.Part05
import Conjectures.ArxivProblems.FourHomogeneous.Part08
import Conjectures.ArxivProblems.FourHomogeneous.Part09
import Conjectures.ArxivProblems.FourHomogeneous.Part12

/-! Cubic graph colourings. Original proofs by the Codex team. -/

/- QuadBatch -/
section
/-! Verify a batch of colourings and their joint coverage. -/
namespace Chroma.QuadSheet

/-- Evaluate a packed natural number once before using it in many tests. -/
def applyNat {α : Type} (f : ℕ → α) : ℕ → α
  | 0 => f 0
  | k+1 => f (k+1)

theorem applyNat_eq {α : Type} (f : ℕ → α) (m : ℕ) : applyNat f m = f m := by
  cases m <;> rfl

def ticket (n t : ℕ) (b : Fin 4 → ℕ) (c : ℕ) : ℕ × Bool :=
  applyNat (fun k => applyNat (fun w => (w,painted n t b k w)) (word t b k)) c

def checks (n x : ℕ) : Bool :=
  let t := number n x
  let b := ports n x
  let qs := (pigments n x).map (ticket n t b)
  qs.all Prod.snd &&
    ((n == 6 && t == 4501379988406207188817) || Border.Quad.check n (qs.map Prod.fst))

theorem checks_sound {n x : ℕ} (h : checks n x = true) :
    colourCheck n x = true ∧
    ((n = 6 ∧ table n (number n x) = f6) ∨
    Border.Quad.check n ((pigments n x).map (word (number n x) (ports n x))) = true) := by
  simp only [checks,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    List.all_map,List.map_map,Function.comp_def,ticket,applyNat_eq] at h
  refine ⟨h.1,h.2.imp_left ?_⟩
  rintro ⟨rfl,he⟩
  rw [he]
  exact ⟨rfl,by decide +kernel⟩

end Chroma.QuadSheet
end

/- QuadPieces -/
section
/-! The positive certificates grouped by the order of the shore. -/
namespace Chroma.QuadSheet

theorem cert6 : allRows checks 6 = true := by decide +kernel
theorem cert8 : allRows checks 8 = true := by decide +kernel
theorem cert10 : allRows checks 10 = true := by decide +kernel

def chunk12x0 : List (List ℕ) := [b12x0, b12x1, b12x2, b12x3, b12x4, b12x5, b12x6]

theorem certPart0 : chunk12x0.all (fun xs => xs.all (checks 12)) = true := by
  decide +kernel

def chunk12x1 : List (List ℕ) := [b12x7, b12x8, b12x9, b12x10, b12x11, b12x12, b12x13]

theorem certPart1 : chunk12x1.all (fun xs => xs.all (checks 12)) = true := by
  decide +kernel

def chunk12x2 : List (List ℕ) := [b12x14, b12x15, b12x16, b12x17, b12x18, b12x19, b12x20]

theorem certPart2 : chunk12x2.all (fun xs => xs.all (checks 12)) = true := by
  decide +kernel

def chunk12x3 : List (List ℕ) := [b12x21, b12x22, b12x23, b12x24, b12x25, b12x26, b12x27]

theorem certPart3 : chunk12x3.all (fun xs => xs.all (checks 12)) = true := by
  decide +kernel

def chunk12x4 : List (List ℕ) := [b12x28, b12x29, b12x30, b12x31, b12x32, b12x33, b12x34]

theorem certPart4 : chunk12x4.all (fun xs => xs.all (checks 12)) = true := by
  decide +kernel

def chunk12x5 : List (List ℕ) := [b12x35, b12x36, b12x37, b12x38, b12x39, b12x40, b12x41]

theorem certPart5 : chunk12x5.all (fun xs => xs.all (checks 12)) = true := by
  decide +kernel

def chunk12x6 : List (List ℕ) := [b12x42, b12x43, b12x44, b12x45, b12x46, b12x47, b12x48]

theorem certPart6 : chunk12x6.all (fun xs => xs.all (checks 12)) = true := by
  decide +kernel

def chunk12x7 : List (List ℕ) := [b12x49, b12x50, b12x51, b12x52, b12x53, b12x54, b12x55]

theorem certPart7 : chunk12x7.all (fun xs => xs.all (checks 12)) = true := by
  decide +kernel

end Chroma.QuadSheet
end

/- QuadFinish -/
section
namespace Chroma.QuadSheet

theorem append_all {α : Type} {p : α → Bool} {as bs : List α}
    (ha : as.all p = true) (hb : bs.all p = true) :
    (as ++ bs).all p = true := by rw [List.all_append,ha,hb]; rfl

variable {V : Type} [DecidableEq V] {G : Frame V} {f : ℕ → V}
    {n x c : ℕ}

theorem offer_of_checks (r : Ready n (number n x) (ports n x)) (hv : checks n x = true)
    (h : G.Models (table n (number n x)) f) (hc : c ∈ pigments n x) :
    G.Offers (f ∘ ports n x) (Border.Quad.read (word (number n x) (ports n x) c)) :=
  r.offer h (List.all_eq_true.mp (checks_sound hv).1 c hc)

theorem covers_or_six (r : Ready n (number n x) (ports n x)) (hv : checks n x = true)
    (h : G.Models (table n (number n x)) f) :
    (n = 6 ∧ table n (number n x) = f6) ∨
    G.Covers (f ∘ ports n x) (Border.Quad.goal n) := by
  refine (checks_sound hv).2.imp_right fun hb =>
    Border.Quad.check_sound (r.double h) (r.full h) ?_ hb
  intro w hw
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hw
  exact offer_of_checks r hv h hc

theorem cover_given (r : Ready n (number n x) (ports n x)) (hv : checks n x = true)
    (hn : n ≠ 6) (h : G.Models (table n (number n x)) f) :
    G.Covers (f ∘ ports n x) (Border.Quad.goal n) :=
  (covers_or_six r hv h).resolve_left (fun e => hn e.1)

theorem cover_of_checks (r : Ready n (number n x) (ports n x)) (hv : checks n x = true)
    (h : G.Models (table n (number n x)) f) :
    (n = 6 ∧ G.Has f6) ∨
    ∃ a : Fin 4 → V, Function.Injective a ∧ (∀ i, a i ∈ G.verts) ∧
      (∀ i, (G.nb (a i)).card = 2) ∧ G.Covers a (Border.Quad.goal n) := by
  rcases covers_or_six r hv h with ⟨hn,he⟩ | hb
  · exact .inl ⟨hn,f,he ▸ h⟩
  obtain ⟨hi,hm⟩ := r.named h
  exact .inr ⟨f ∘ ports n x,hi,hm,r.double h,hb⟩

end Chroma.QuadSheet
end

/- QuadBundles -/
section
/-! Pack a bit for each combination of response, small shore and
permutation of the four ports. Filter the responses one port at a time.
Unions are over the offered large-shore colourings. -/
namespace Chroma.QuadSheet.Join
open Border.ThreeCut

def pack (d : ℕ) (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => (f x &&& ((1 <<< d) - 1)) ||| (pack d f xs <<< d)

private theorem pack_at {d a : ℕ} (ha : a < d) (f : ℕ → ℕ) (xs : List ℕ) (k : ℕ) :
    (pack d f xs).testBit (a+d*k) = true ↔
      ∃ x, xs[k]? = some x ∧ (f x).testBit a = true := by
  induction xs generalizing k with
  | nil => simp [pack]
  | cons x xs ih =>
    rw [pack,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Nat.one_shiftLeft,
      Nat.testBit_two_pow_sub_one,Nat.testBit_shiftLeft,Bool.and_eq_true,
      Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
    cases k with
    | zero => simp [ha,not_le.mpr ha]
    | succ k =>
      rw [Nat.mul_succ,← Nat.add_assoc]
      have he : d ≤ a+d*k+d := Nat.le_add_left _ _
      simp only [he,not_lt.mpr he,and_false,false_or,true_and,Nat.add_sub_cancel,ih,
        List.getElem?_cons_succ]

private theorem pack_get {d a k x : ℕ} {xs : List ℕ} (ha : a < d) (f : ℕ → ℕ)
    (hx : xs[k]? = some x) :
    (pack d f xs).testBit (a+d*k) = true ↔ (f x).testBit a = true := by
  simp only [pack_at ha,hx,Option.some.injEq,exists_eq_left']

private theorem pack_range {d a j : ℕ} (ha : a < d) (hj : j < 7) (f : ℕ → ℕ) :
    (pack d f (List.range 7)).testBit (a+d*j) = true ↔ (f j).testBit a = true :=
  pack_get ha f (by simp [hj])

def inverseCodes : List ℕ := [228,216,120,180,156,108,225,177,210,147,114,99,
  201,141,198,135,78,75,57,45,54,39,30,27]

/-- Each source occupies a field of 64 bits. -/
def cell (i : Fin 4) (x j : ℕ) : ℕ :=
  let t := source j
  pack 1 (fun w => (t.accept i x w).toNat) t.answers

def panel (i : Fin 4) (x : ℕ) : ℕ := pack 64 (cell i x) (List.range 7)

def lookupPanel (x : ℕ) : ℕ → ℕ
  | 0 => panel 0 x
  | 1 => panel 1 x
  | 2 => panel 2 x
  | _ => panel 3 x

private theorem lookupPanel_eq (x r i : ℕ) :
    lookupPanel x (bitPair r i) = panel (pickHue r i) x := by
  have eq (u : Fin 4) : lookupPanel x u.val = panel u x := by fin_cases u <;> rfl
  exact eq (pickHue r i)

def column (i x : ℕ) : ℕ :=
  pack 448 (fun r => lookupPanel x (bitPair r i)) inverseCodes

def lookup (i : ℕ) : ℕ → ℕ
  | 0 => column i 0
  | x+1 => column i (x+1)

def joint (q : ℕ) : ℕ :=
  let f := fun i : Fin 4 => lookup i.val (value (Border.Quad.read q i))
  f 0 &&& f 1 &&& f 2 &&& f 3

def spread (x : ℕ) : ℕ → ℕ
  | 0 => x
  | n+1 =>
    let y := spread x n
    y ||| (y >>> (2^n))

def served (n x : ℕ) : ℕ :=
  applyNat (fun u => spread u 6) (unionBits (applyNat joint)
    ((pigments n x).map (applyNat (word (number n x) (ports n x)))))

private theorem erase_applyNat {α : Type} (f : ℕ → α) : applyNat f = f :=
  funext (applyNat_eq f)

def required (n : ℕ) : ℕ :=
  pack 448 (fun _ => pack 64 (fun j =>
    (j != 0 && (n == 12 || (n == 10 && 3 ≤ j))).toNat) (List.range 7)) inverseCodes

def check (n x : ℕ) : Bool :=
  applyNat (fun m => (m &&& required n == required n) &&
    (pairEx n x 1 || m.testBit 0) &&
    (pairEx n x 2 || m.testBit 448) &&
    (pairEx n x 3 || m.testBit 896)) (served n x)

private theorem seek {x i k : ℕ} (h : (spread x k).testBit i = true) :
    ∃ j < 2^k, x.testBit (j+i) = true := by
  induction k generalizing i with
  | zero => exact ⟨0, by decide, by simpa [spread] using h⟩
  | succ k ih =>
    rw [spread] at h
    simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight] at h
    rw [pow_succ]
    rcases h with h | h
    · obtain ⟨j,hj,ht⟩ := ih h
      exact ⟨j,by omega,ht⟩
    · obtain ⟨j,hj,ht⟩ := ih h
      exact ⟨j + 2^k,by omega,by convert ht using 2; omega⟩

private theorem cell_bit (i : Fin 4) (x j k : ℕ) :
    (cell i x j).testBit k = true ↔
      ∃ w, (source j).answers[k]? = some w ∧ (source j).accept i x w = true := by
  have h (u : Bool) : u.toNat.testBit 0 = true ↔ u = true := by cases u <;> decide
  simpa only [cell,one_mul,zero_add,h] using
    pack_at (a := 0) (d := 1) (by decide)
      (fun w => ((source j).accept i x w).toNat) (source j).answers k

theorem joint_ok {a j k r q : ℕ} (ha : a < 64) (hj : j < 7)
    (hr : inverseCodes[k]? = some r)
    (σ : Equiv.Perm (Fin 4)) (he : ∀ i, pickHue r (σ i).val = i)
    (ht : (joint q).testBit (a + 64*j + 448*k) = true) :
    ∃ c, Attached (source j).s (source j).b ((Border.Quad.read q).reindex σ) c := by
  have hlook (i x : ℕ) : lookup i x = column i x := by cases x <;> rfl
  have hall (i : Fin 4) :
      (column i.val (value (Border.Quad.read q i))).testBit (a + 64*j + 448*k) = true := by
    simp only [joint,hlook,Nat.testBit_and,Bool.and_eq_true] at ht
    fin_cases i
    · exact ht.1.1.1
    · exact ht.1.1.2
    · exact ht.1.2
    · exact ht.2
  have hone (i : Fin 4) : ∃ w, (source j).answers[a]? = some w ∧
      (source j).accept i (value (Border.Quad.read q (σ i))) w = true := by
    have h := hall (σ i)
    rw [column,pack_get (show a + 64*j < 448 by omega) _ hr,lookupPanel_eq,he,panel,
      pack_range ha hj,cell_bit] at h
    exact h
  obtain ⟨w,hw,_⟩ := hone 0
  refine ⟨_,Source.attached (valid ⟨j,hj⟩) (List.mem_of_getElem? hw) ?_⟩
  intro i
  obtain ⟨v,hv,hf⟩ := hone i
  rw [hw,Option.some.injEq] at hv
  subst v
  exact hf

theorem demanded {n x j k r : ℕ} (hc : check n x = true) (hj : j < 7)
    (hr : inverseCodes[k]? = some r)
    (hd : j ≠ 0 ∧ (n = 12 ∨ n = 10 ∧ 3 ≤ j)) :
    (served n x).testBit (64*j + 448*k) = true := by
  simp only [check,applyNat_eq,Bool.and_eq_true,beq_iff_eq] at hc
  have hh : (required n).testBit (0 + 64*j + 448*k) = true := by
    rw [required,pack_get (show 0 + 64*j < 448 by omega) _ hr,
      pack_range (by decide : 0 < 64) hj]
    have h : (j != 0 && (n == 12 || (n == 10 && 3 ≤ j))) = true := by
      simpa only [Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq,decide_eq_true_eq] using hd
    rw [h]
    rfl
  rw [zero_add,← hc.1.1.1,Nat.testBit_and,Bool.and_eq_true] at hh
  exact hh.1

theorem serve_ok {n x j k r : ℕ} (hj : j < 7) (hr : inverseCodes[k]? = some r)
    (σ : Equiv.Perm (Fin 4)) (he : ∀ i, pickHue r (σ i).val = i)
    (ht : (served n x).testBit (64*j + 448*k) = true) :
    ∃ u ∈ pigments n x, ∃ c, Attached (source j).s (source j).b
      ((Border.Quad.read (word (number n x) (ports n x) u)).reindex σ) c := by
  simp only [served,erase_applyNat] at ht
  obtain ⟨a,ha,hm⟩ := seek ht
  rw [← Nat.add_assoc,unionBits_iff] at hm
  obtain ⟨q,hq,h⟩ := hm
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hq
  exact ⟨u,hu,joint_ok ha hj hr σ he h⟩

end Chroma.QuadSheet.Join
end

/- QuadCert -/
section
/-! The 1,005 positive certificates. The second six-vertex table is
identified by its complete list of neighbours in checks_sound. -/
namespace Chroma.QuadSheet

private theorem by_chunks {n : ℕ} (p : ℕ → ℕ → Bool) {bs : List (List ℕ)}
    (h : blocks n = bs) (hq : bs.all (fun xs => xs.all (p n)) = true) : allRows p n = true := by
  unfold allRows
  rw [h]
  exact hq

private theorem chunks12 : blocks 12 =
  (((chunk12x0 ++ chunk12x1) ++ (chunk12x2 ++ chunk12x3)) ++ ((chunk12x4 ++ chunk12x5) ++ (chunk12x6 ++ chunk12x7))) := rfl

private theorem cert12 : allRows checks 12 = true :=
  by_chunks checks chunks12
    (append_all (append_all (append_all certPart0 certPart1) (append_all certPart2 certPart3)) (append_all (append_all certPart4 certPart5) (append_all certPart6 certPart7)))

variable {V : Type} [DecidableEq V] {G : Frame V} {f : ℕ → V}
    {n t x c : ℕ} {xs : List ℕ}

theorem verified (hs : xs ∈ blocks n) (hx : x ∈ xs) : checks n x = true :=
  on_block cert6 cert8 cert10 cert12 hs hx

theorem offer (hs : xs ∈ blocks n) (hx : x ∈ xs) (h : G.Models (table n (number n x)) f)
    (hc : c ∈ pigments n x) :
    G.Offers (f ∘ ports n x) (Border.Quad.read (word (number n x) (ports n x) c)) :=
  offer_of_checks (ready hs hx) (verified hs hx) h hc

theorem cover (ht : t ∈ sheets n) (h : G.Has (table n t)) :
    (n = 6 ∧ G.Has f6) ∨
    ∃ a : Fin 4 → V, Function.Injective a ∧ (∀ i, a i ∈ G.verts) ∧
      (∀ i, (G.nb (a i)).card = 2) ∧ G.Covers a (Border.Quad.goal n) := by
  obtain ⟨xs,hs,ht'⟩ := List.mem_flatMap.mp ht
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht'
  obtain ⟨f,hf⟩ := h
  exact cover_of_checks (ready hs hx) (verified hs hx) hf

end Chroma.QuadSheet
end

/- QuadPetData -/
section
/-! GP(7,2), with the two edges of an induced matching removed.
The nine rows store the four endpoints and colour witnesses in the
same format as the small shores. -/
namespace Chroma.QuadPet
open Finset QuadSheet

def rows : List (Finset ℕ × ℕ) := [
  ({0,1,3,4},7855952565112367348756936434054663787382496021811978035063773255949060698419202877136136773433952994098293526555724435933672449026505509235936703601647824758),
  ({0,1,3,10},13312784398064337400876727554182185097096319604708951661672457239153333207747125085525809669511158679321568445450517036659382766452992594421271504142293885940072460150),
  ({0,1,4,11},3573614860336602446585669056385127627203233715633050481907893340621008207232141724612841226483813814190914230980150457345358618573316740941573293980410271977381103956403957622),
  ({0,1,9,11},42427163001777362302944657065675201928972187746435582241125470887394383964077622491123724908898543053318227733512324769669853874044676480893183421781093396342),
  ({0,1,10,12},43097608225695385021570710097632300121493293181544149463037325913569506930290835465971117388625747971811317540298667449327834795484703337725563978244091817846),
  ({0,3,7,10},45662076408364886785337728196296992627892308597342139559750107296568736238329836586403076330084589981208160452393397237375725723193904652279870853386806103905),
  ({0,7,8,10},19828625110969002133320693649097998512991875580573840080317030793690059128154944453256133448073849653032771058544867809982272909867913393232467795539547787105),
  ({0,7,8,13},5123263056447365080780197437356538332866246330492371875360981707694981896299665549521692101274635506302633378146453010402454330623820378226688564973176754017),
  ({7,8,9,10},46606366686154766746848025765603427046624575773136132771010306526626634375058514835554330789528046304789529523411892302829372918859177656758648833889)]

def turn (r i : ℕ) : ℕ := 7*(i/7) + (if r < 7 then i + r else 14 + r - i) % 7

theorem turn_ok : ∀ r < 14, (range 14).image (turn r) = range 14 ∧
    ∀ i < 14, (typed petersenSeven i).image (turn r) = typed petersenSeven (turn r i) :=
  by decide +kernel

theorem drop_ok : ∀ z ∈ rows, z.1 ⊆ range 14 ∧
    z.1 = univ.image (ports 14 z.2) ∧
    ∀ i < 14, typed (table 14 (number 14 z.2)) i =
      if i ∈ z.1 then typed petersenSeven i \ z.1 else typed petersenSeven i :=
  by decide +kernel

theorem shape_ok : rows.all (fun z => structureCheck 14 z.2) = true := by decide +kernel

theorem checks_ok : rows.all (fun z => checks 14 z.2) = true := by decide +kernel

/-- Compare masks first to speed the search. The sets are also compared directly. -/
def key (T : Finset ℕ) : ℕ := ∑ i ∈ T, (1 <<< i)

def pairs (i j k l : ℕ) : Bool := decide (
    ((i ≠ k ∧ i ≠ l) ∧ (j ≠ k ∧ j ≠ l)) ∧
    ((k ∉ typed petersenSeven i ∧ l ∉ typed petersenSeven i) ∧
     (k ∉ typed petersenSeven j ∧ l ∉ typed petersenSeven j)) →
    ∃ z ∈ rows, ∃ r : Fin 14, key {i,j,k,l} = key (z.1.image (turn r)) ∧
      ({i,j,k,l} : Finset ℕ) = z.1.image (turn r))

theorem pattern : ∀ i < 14, ∀ j ∈ typed petersenSeven i,
    ∀ k < 14, ∀ l ∈ typed petersenSeven k, pairs i j k l = true := by decide +kernel

end Chroma.QuadPet
end

/- QuadPet -/
section
/-! Transport the nine GP(7,2) certificates through the numbering of the
completed shore. An independent set of four ports loses precisely the
edges having both endpoints among the ports. -/
namespace Chroma.QuadPet
open Finset QuadSheet
variable {V : Type} [DecidableEq V] {A H J : Frame V} {b : Fin 4 → V} {f : ℕ → V}

private theorem turned (m : J.Models petersenSeven f) (r : Fin 14) :
    J.Models petersenSeven (f ∘ turn r) := by
  obtain ⟨he,hn⟩ := turn_ok r r.isLt
  have hi : Set.InjOn (turn r) (↑(range 14) : Set ℕ) := card_image_iff.mp (by rw [he])
  have hs {i : ℕ} (h : i ∈ range 14) : turn r i ∈ range 14 := he ▸ mem_image_of_mem _ h
  refine ⟨?_,fun _ hu _ hv e => hi hu hv (m.inj (hs hu) (hs hv) e),?_⟩
  · rw [m.verts,← image_image,show petersenSeven.length = 14 by rfl,he]
  · intro i h
    rw [Function.comp_apply,m.nb _ (mem_range.mp (hs (mem_range.mpr h))),← image_image,hn i h]

private theorem drop_ports (e : A.Adds H (b 0) (b 1)) (d : H.Adds J (b 2) (b 3))
    (hn : ∀ i j, b j ∉ A.nb (b i)) (x : V) :
    A.nb x = if x ∈ univ.image b then J.nb x \ univ.image b else J.nb x := by
  have hm (i : Fin 4) : b i ∈ univ.image b := mem_image_of_mem _ (mem_univ i)
  split
  · rename_i hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    ext y
    rw [mem_sdiff,d.nb,e.nb]
    constructor
    · intro hy
      refine ⟨.inl (.inl hy),?_⟩
      rintro h
      obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact hn i j hy
    · rintro ⟨((hy | ⟨_,rfl⟩ | ⟨_,rfl⟩) | ⟨_,rfl⟩ | ⟨_,rfl⟩),ht⟩
      · exact hy
      · exact (ht (hm 1)).elim
      · exact (ht (hm 0)).elim
      · exact (ht (hm 3)).elim
      · exact (ht (hm 2)).elim
  · rename_i hx
    have hi (i : Fin 4) : x ≠ b i := fun ht => hx (ht.symm ▸ hm i)
    rw [d.other (hi 2) (hi 3),e.other (hi 0) (hi 1)]

private theorem dropped (e : A.Adds H (b 0) (b 1)) (d : H.Adds J (b 2) (b 3))
    (hn : ∀ i j, b j ∉ A.nb (b i)) (m : J.Models petersenSeven f)
    {z : Finset ℕ × ℕ} (hz : z ∈ rows) (he : z.1.image f = univ.image b) :
    A.Models (table 14 (number 14 z.2)) f := by
  obtain ⟨hs,_,ht⟩ := drop_ok z hz
  have hw : WellFormed petersenSeven := by unfold WellFormed; decide +kernel
  have hm {i : ℕ} (hi : i ∈ range 14) : f i ∈ z.1.image f ↔ i ∈ z.1 := by
    refine ⟨?_,mem_image_of_mem f⟩
    intro h
    obtain ⟨j,hj,hf⟩ := mem_image.mp h
    exact m.inj (hs hj) hi hf ▸ hj
  constructor
  · rw [← e.verts,← d.verts,m.verts,length]
    rfl
  · rw [length]
    exact m.inj
  · intro i hi
    rw [length] at hi
    rw [drop_ports e d hn,m.nb i hi,← he,ht i hi]
    simp only [hm (mem_range.mpr hi)]
    split
    · ext x
      constructor
      · intro hx
        obtain ⟨hy,hu⟩ := mem_sdiff.mp hx
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
        exact mem_image_of_mem f (mem_sdiff.mpr ⟨hj,(hm (hw _ hi hj)).not.mp hu⟩)
      · intro hx
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
        obtain ⟨hj,hu⟩ := mem_sdiff.mp hj
        exact mem_sdiff.mpr ⟨mem_image_of_mem f hj,(hm (hw _ hi hj)).not.mpr hu⟩
    · rfl

private theorem transfer (e : A.Adds H (b 0) (b 1)) (d : H.Adds J (b 2) (b 3))
    (hn : ∀ i j, b j ∉ A.nb (b i)) (hi : Function.Injective b)
    (m : J.Models petersenSeven f)
    {z : Finset ℕ × ℕ} (hz : z ∈ rows) (he : z.1.image f = univ.image b) :
    A.Covers b (fun _ => True) := by
  have hp : A.Covers (f ∘ ports 14 z.2) (fun _ => True) :=
    cover_given (shape_sound (List.all_eq_true.mp shape_ok z hz))
      (List.all_eq_true.mp checks_ok z hz) (by decide : 14 ≠ 6) (dropped e d hn m hz he)
  rw [(drop_ok z hz).2.1,image_image] at he
  have match_port (i : Fin 4) : ∃ j, (f ∘ ports 14 z.2) j = b i := by
    have hm : b i ∈ univ.image (f ∘ ports 14 z.2) := he.symm ▸ mem_image_of_mem b (mem_univ i)
    obtain ⟨j,_,hj⟩ := mem_image.mp hm
    exact ⟨j,hj⟩
  choose t ht using match_port
  have inj : Function.Injective t := fun i j h =>
    hi ((ht i).symm.trans ((congrArg (f ∘ ports 14 z.2) h).trans (ht j)))
  let σ := Equiv.ofBijective t (Finite.injective_iff_bijective.mp inj)
  rw [show b = (f ∘ ports 14 z.2) ∘ σ from funext fun i => (ht i).symm]
  exact hp.reindex σ fun _ h => h

theorem covered (e : A.Adds H (b 0) (b 1)) (d : H.Adds J (b 2) (b 3))
    (hn : ∀ i j, b j ∉ A.nb (b i)) (hi : Function.Injective b)
    (h : J.Has petersenSeven) : A.Covers b (fun _ => True) := by
  obtain ⟨f,m⟩ := h
  have labels (i : Fin 4) : ∃ j, j ∈ range 14 ∧ f j = b i := by
    have hu : b i ∈ J.verts := by
      rw [d.verts]
      fin_cases i
      · exact e.verts.symm ▸ e.hx
      · exact e.verts.symm ▸ e.hy
      · exact d.hx
      · exact d.hy
    rw [m.verts] at hu
    exact mem_image.mp hu
  choose g hg ht using labels
  have inj : Function.Injective g := fun i j he =>
    hi ((ht i).symm.trans ((congrArg f he).trans (ht j)))
  have adj (i j : Fin 4) : g j ∈ typed petersenSeven (g i) ↔ b j ∈ J.nb (b i) := by
    rw [← ht i,← ht j,m.nb _ (mem_range.mp (hg i))]
    refine ⟨mem_image_of_mem f,?_⟩
    intro hy
    obtain ⟨k,hk,he⟩ := mem_image.mp hy
    have hw : WellFormed petersenSeven := by unfold WellFormed; decide +kernel
    exact m.inj (hw _ (mem_range.mp (hg i)) hk) (hg j) he ▸ hk
  have non (i j : Fin 4) (hd : i ≠ 2 ∧ i ≠ 3) (he : j ≠ 0 ∧ j ≠ 1) :
      g j ∉ typed petersenSeven (g i) := by
    rw [adj,d.other (hi.ne hd.1) (hi.ne hd.2),e.nb]
    rintro (ha | ⟨_,ha⟩ | ⟨_,ha⟩)
    · exact hn _ _ ha
    · exact hi.ne he.2 ha
    · exact hi.ne he.1 ha
  have hm := pattern (g 0) (mem_range.mp (hg _)) _ ((adj 0 1).mpr (d.sub _ e.edge))
    (g 2) (mem_range.mp (hg _)) _ ((adj 2 3).mpr d.edge)
  rw [pairs,decide_eq_true_eq] at hm
  obtain ⟨z,hz,r,_,hr⟩ := hm
    ⟨⟨⟨inj.ne (by decide),inj.ne (by decide)⟩,⟨inj.ne (by decide),inj.ne (by decide)⟩⟩,
      ⟨⟨non 0 2 (by decide) (by decide),non 0 3 (by decide) (by decide)⟩,
       ⟨non 1 2 (by decide) (by decide),non 1 3 (by decide) (by decide)⟩⟩⟩
  apply transfer e d hn hi (turned m r) hz
  rw [← image_image,← hr,show (univ : Finset (Fin 4)) = {0,1,2,3} by decide]
  simp only [image_insert,image_singleton,ht]

end Chroma.QuadPet
end

/- QuadOrders -/
section
namespace Chroma.QuadSheet.Join

theorem order (σ : Equiv.Perm (Fin 4)) :
    ∃ k r : ℕ, inverseCodes[k]? = some r ∧ ∀ i, pickHue r (σ i).val = i := by
  have h : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ∃ r ∈ inverseCodes, pickHue r a.val = 0 ∧ pickHue r b.val = 1 ∧
        pickHue r c.val = 2 ∧ pickHue r d.val = 3 := by decide +kernel
  obtain ⟨r,hr,h0,h1,h2,h3⟩ := h (σ 0) (σ 1) (σ 2) (σ 3)
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hr
  refine ⟨k,r,hk,?_⟩
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem order_pair {n x : ℕ} (hc : check n x = true)
    (σ : Equiv.Perm (Fin 4)) (h0 : σ 0 = 0) (hlt : σ 2 < σ 3)
    (hn : ¬pairEx n x (σ 1).val = true) :
    ∃ k r : ℕ, inverseCodes[k]? = some r ∧ (∀ i, pickHue r (σ i).val = i) ∧
      (served n x).testBit (64*0 + 448*k) = true := by
  have h : ∀ a b c : Fin 4, a ≠ 0 → b ≠ 0 → c ≠ 0 → a ≠ b → a ≠ c → b < c →
      ∃ r ∈ inverseCodes, inverseCodes[a.val-1]? = some r ∧ pickHue r 0 = 0 ∧
        pickHue r a.val = 1 ∧ pickHue r b.val = 2 ∧ pickHue r c.val = 3 := by decide +kernel
  have ne (i : Fin 4) (hi : i ≠ 0) : σ i ≠ 0 :=
    fun e => hi (σ.injective (e.trans h0.symm))
  obtain ⟨r,_,hr,ha,hb,hc',hd⟩ := h (σ 1) (σ 2) (σ 3)
    (ne _ (by decide)) (ne _ (by decide)) (ne _ (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) hlt
  refine ⟨(σ 1).val - 1,r,hr,?_,?_⟩
  · intro i
    fin_cases i
    · change pickHue r (σ 0).val = 0
      rw [h0]
      exact ha
    · exact hb
    · exact hc'
    · exact hd
  · have he : (σ 1).val ≠ 0 := fun e => ne 1 (by decide) (Fin.ext e)
    simp only [check,applyNat_eq,Bool.and_eq_true,Bool.or_eq_true] at hc
    rcases (show (σ 1).val = 1 ∨ (σ 1).val = 2 ∨ (σ 1).val = 3 by omega) with e|e|e
    · rw [e] at hn ⊢
      exact hc.1.1.2.resolve_left hn
    · rw [e] at hn ⊢
      exact hc.1.2.resolve_left hn
    · rw [e] at hn ⊢
      exact hc.2.resolve_left hn

end Chroma.QuadSheet.Join
end

/- IScale -/
section
/-! Each new block of admissible pairs repeats the same lower bits.
Multiply by the number with one bit at each selected block start.
This allows sharing the small collection of such factors. -/
namespace Chroma.Mix.Tile.Scale
open Border.ThreeCut PortAtlas

def factor (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, c => (bif c.testBit 0 then 1 else 0) + (factor m n (c >>> 1) <<< m)

def fast (m x n c : ℕ) :=
  bif n == 1 then (bif c.testBit 0 then x % (1 <<< m) else 0)
  else bitsetAt (fun f => factor m n f) c * (x % (1 <<< m))

private theorem glue {m x : ℕ} (hx : x < 2^m) (y : ℕ) :
    x + (y <<< m) = x ||| (y <<< m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or,Nat.testBit_shiftLeft,Nat.shiftLeft_eq]
  by_cases hi : i < m
  · have hl : ((x + y * 2^m) % 2^m).testBit i = x.testBit i := by
      rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hx]
    rw [Nat.testBit_mod_two_pow] at hl
    simpa [hi,not_le.mpr hi] using hl
  have hu := Nat.le_of_not_gt hi
  have he : ((x + y * 2^m) >>> m).testBit (i-m) = y.testBit (i-m) := by
    rw [Nat.shiftRight_eq_div_pow,Nat.add_mul_div_right _ _ (Nat.two_pow_pos m),
      Nat.div_eq_of_lt hx,Nat.zero_add]
  rw [Nat.testBit_shiftRight,Nat.add_sub_of_le hu] at he
  rw [Nat.testBit_eq_false_of_lt (hx.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hu)),he]
  simp [hu]

private theorem factor_eq (m x n c : ℕ) :
    factor m n c * (x % (1 <<< m)) = extendBits m x n c := by
  induction n generalizing c with
  | zero => simp [factor,extendBits]
  | succ n ih =>
    have eq (a b : ℕ) : (a <<< m) * b = (a*b) <<< m := by
      rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq]
      ac_rfl
    rw [factor,add_mul,eq,ih,extendBits,Nat.one_shiftLeft,Nat.and_two_pow_sub_one_eq_mod]
    cases c.testBit 0
    · simp
    rw [Bool.cond_true,Bool.cond_true,one_mul]
    exact glue (Nat.mod_lt _ (Nat.two_pow_pos _)) _

theorem fast_eq (m x n c : ℕ) : fast m x n c = extendBits m x n c := by
  by_cases h : n = 1
  · subst n
    simp [fast,extendBits,Nat.one_shiftLeft,Nat.and_two_pow_sub_one_eq_mod]
  simp [fast,h,bitsetAt_eq,factor_eq]

variable {n : ℕ}

def lay (q : Border n) : Stage → Row n → ℕ
  | _, [] => 1
  | t, g::P => fast (size t.next P) (lay q t.next P) t.width (cell q g >>> t.start)

theorem lay_eq (q : Border n) (t : Stage) (P : Row n) : lay q t P = grid q t P := by
  induction P generalizing t with
  | nil => rfl
  | cons g P ih => rw [lay,grid,fast_eq,ih]

def row (t : Stage) (P : Row n) (w : ℕ) :=
  bitsetAt (fun u => unionBits (fun k => lay (fun i => recolored k u i.val) t P) palette) w

theorem row_eq (t : Stage) (P : Row n) : row t P = hits t P := by
  funext w
  simp only [row,bitsetAt_eq,lay_eq,hits]

def checks (t : Stage) (P : Row n) (ws : List ℕ) :=
  unionBits (row t P) ws == (1 <<< size t P) - 1

def test (B : Book) (P : Row n) (z : ℕ) :=
  checks .fix P ((List.range (z % 256)).map fun i => B.state (Book.pick z i))

def direct (B : Book) (i j : Fin n) :=
  checks .fixTwo (singles i j) ((List.range B.ordinary).map B.state)

def batch (B : Book) : List (Row n) → List ℕ → Bool
  | [], _ => true
  | _::_, [] => false
  | P::Ps, z::zs => test B P z && batch B Ps zs

theorem of_direct {B : Book} {i j : Fin n} (h : direct B i j = true) : B.direct i j = true := by
  simpa only [Book.direct,covers,direct,checks,row_eq] using h

theorem of_batch {B : Book} {Ps : List (Row n)} {zs : List ℕ} (h : batch B Ps zs = true) :
    B.Rows Ps := by
  induction Ps generalizing zs with
  | nil => exact fun _ h => (List.not_mem_nil h).elim
  | cons P Ps ih =>
    cases zs with
    | nil => contradiction
    | cons z zs =>
      rw [batch,Bool.and_eq_true] at h
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · refine ⟨z,?_⟩
        simpa only [Book.test,covers,test,checks,row_eq] using h.1
      exact ih h.2 _ hp

end Chroma.Mix.Tile.Scale
end
