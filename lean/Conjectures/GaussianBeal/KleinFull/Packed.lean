import Conjectures.GaussianBeal.KleinFull.Fast
import Conjectures.GaussianBeal.KleinFull.Narrow
import Conjectures.GaussianBeal.KleinFull.Reject
import Conjectures.GaussianBeal.KleinFull.Split
import Conjectures.GaussianBeal.KleinFull.Tiny

namespace GKlein.Cub.Packed

open GKlein.Cub.Rapid

private def strip (p : G) : ℕ → G → G
  | 0,x => x
  | n+1,x => if dvs p (e x) then strip p n (quot x p) else x

private def goodPart (c : G) : G :=
  let v := if dvs (dy^6) (e c) then strip dy 19 c else c
  let v := if dvs (rt^2) (e c) then strip rt 9 v else v
  let v := if dvs (lf^2) (e c) then strip lf 9 v else v
  strip 3 6 v

private def bits (k n : ℕ) : ℕ × ℕ := (n % 2^k,n >>> k)

private def pos (w n : ℕ) : G × ℕ :=
  let (x,n) := bits w n
  let (y,n) := bits w n
  (⟨x,y⟩,n)

private def signed (w n : ℕ) : G × ℕ :=
  let (x,n) := bits (w+1) n
  let (y,n) := bits (w+1) n
  (⟨(x:ℤ)-↑(2^w:ℕ),(y:ℤ)-↑(2^w:ℕ)⟩,n)

private def shortKey (n : ℕ) : G × ℕ :=
  let (t,n) := bits 3 n
  if t < 4 then (⟨-((t/2:ℕ):ℤ),-((t % 2:ℕ):ℤ)⟩,n)
  else if t = 4 then signed 1 n else signed 4 n

private def seek (a b : ℕ) : ℕ → ℕ → ℕ
  | 0,t => t
  | n+1,t =>
    let v := t+2^n
    seek a b n (if 2*v^3 < a+v*b then v else t)

private def guess (c : G) (f : Form) : ℕ :=
  let l := sqrtFast (fastN c*64^2)
  seek (64^3*size (u2 f)+4*l*64^2*fastN f.a) (6*64^2*size (m f)) 13 0

private def matrix (g : G) (full : Bool) (n : ℕ) : Mat × ℕ :=
  let (k,n) := bits 4 n
  let (w,n) := if k = 15 then bits 5 n else (k,n)
  let (a,n) := if full then signed w n else pos w n
  let (b,n) := signed w n
  let (z,n) := signed w n
  if a = 0 then (⟨a,b,quot (-(g^2)) b,z⟩,n)
  else (⟨a,b,z,quot (g^2+b*z) a⟩,n)

private def place (n : ℕ) : Split.Place × ℕ :=
  if n % 2 = 0 then (.ram,n >>> 1)
  else if n % 4 = 1 then (.right,n >>> 2)
  else if n % 8 = 3 then (.left,n >>> 3)
  else (.triple,n >>> 3)

private def jump (n : ℕ) : ℕ × ℕ :=
  if n % 2 = 0 then (0,n >>> 1)
  else if n % 4 = 1 then (1,n >>> 2)
  else if n % 8 = 3 then (2,n >>> 3)
  else bits 5 (n >>> 3)

private structure Job where
  A : Cell
  prev : G
  carry : G

private def child (p d : G) (A : Cell) : Job :=
  ⟨A,p,if A.prev=0 then d*p^3 else d*p⟩

private inductive Step where
  | fast (a b : G) (j : ℕ)
  | split (k : Split.Place) (d : G)
  | grid (B : Mat) (i j : ℕ)
  | narrow (B : Mat)
  | dead (d : G)
  | third

private def decode (g : G) (a : Job) (n : ℕ) : Step × ℕ :=
  if n % 2 = 0 then
    let (w,n) := bits 4 (n >>> 1)
    let (k,j,n) := if w=15 then
      let (k,n) := bits 5 n
      (k,bits 96 n)
    else (w,0,n)
    let (r,n) := pos k n
    let (s,n) := signed k n
    (.fast r s j,n)
  else if n % 4 = 1 then
    let (k,n) := place (n >>> 2)
    let (j,n) := jump n
    (.split k ((if a.prev=k.pr then a.carry else 1)*k.pr^j),n)
  else if n % 8 = 3 then
    let (b,n) := matrix g false (n >>> 3)
    let k := if n % 2 = 0 then 2 else 7
    let (i,n) := bits k (n >>> 1)
    let (j,n) := bits k n
    (.grid b i j,n)
  else if n % 16 = 7 then
    let n := n >>> 4
    let (d,n) := if n % 2=0 then (dy,n >>> 1)
      else pos (if n % 4 = 1 then 5 else 10) (n >>> 2)
    (.dead d,n)
  else if n % 32 = 15 then (.third,n >>> 5)
  else
    let (B,n) := matrix g true (n >>> 5)
    (.narrow B,n)

private structure Result where
  jobs : List Job
  ok : Bool
  rest : ℕ

private def perform (accept : G → G → Bool) (c : G) (f : Form) (g : G)
    (A : Cell) (s : Step) (n : ℕ) : Result :=
  match s with
  | .fast a b j =>
    ⟨[],cop g A.L.det && fast c f g A.L a b j,n⟩
  | .split k d =>
    ⟨(children c f A k d).map (child k.pr d),ready c f A k d,n⟩
  | .grid B i j =>
    ⟨[],cop g A.L.det && valid g f A.L B &&
       grid_check accept c f (compose A.L B) i j,n⟩
  | .narrow B =>
    let v := Narrow.run accept c f (compose A.L B) n
    ⟨[],cop g A.L.det && valid g f A.L B && v.1,v.2⟩
  | .dead d => ⟨[],dead f g d,n⟩
  | .third => ⟨[],third c f A.L,n⟩

private def member (p q : G) (xs : List Job) := ∃ a ∈ xs, a.A.contains p q

private theorem step_sound {accept : G → G → Bool} {c x p q g : G} {f : Form}
    (h : Data c x f p q) (hg : Matched c x g) {A : Cell} (ha : A.contains p q)
    (s : Step) (n : ℕ) (hok : (perform accept c f g A s n).ok=true) :
    accept c x=true ∨ member p q (perform accept c f g A s n).jobs := by
  cases s with
  | fast a b j =>
    simp only [perform,fast_eq,Bool.and_eq_true] at hok
    exact (Fast.sound h hg (Cell.mem ha) (cop_ok hok.1) a b j hok.2).elim
  | split k d =>
    simp only [perform,ready_eq,children_eq] at hok ⊢
    obtain ⟨B,hB,he⟩ := Split.cover h ha hok
    exact Or.inr ⟨child k.pr d B,List.mem_map_of_mem hB,he⟩
  | grid B i j =>
    simp only [perform,valid_eq,compose_eq,grid_check_eq,Bool.and_eq_true] at hok
    exact Or.inl (Grid.sound h (Grid.member h hg (Cell.mem ha) (cop_ok hok.1.1) hok.1.2) hok.2)
  | narrow B =>
    simp only [perform,valid_eq,compose_eq,Bool.and_eq_true] at hok
    exact Or.inl (Narrow.sound h (Grid.member h hg (Cell.mem ha) (cop_ok hok.1.1) hok.1.2) hok.2)
  | dead d =>
    simp only [perform,dead_eq] at hok
    exact (Reject.dead_false h hg (d:=d) hok).elim
  | third =>
    simp only [perform,third_eq] at hok
    exact (Reject.third_false h (Cell.mem ha) hok).elim

private def advance (accept : G → G → Bool) (c : G) (f : Form) (g : G)
    (j : Job) (n : ℕ) : Result :=
  let s := decode g j n
  perform accept c f g j.A s.1 s.2

private def run (accept : G → G → Bool) (c : G) (f : Form) (g : G) :
    ℕ → List Job → ℕ → Bool × ℕ
  | 0,_,_ => (false,0)
  | _+1,[],n => (true,n)
  | k+1,a::as,n =>
    let v := advance accept c f g a n
    if v.ok then run accept c f g k (v.jobs++as) v.rest else (false,0)

private theorem run_sound {accept : G → G → Bool} {c x p q g : G} {f : Form}
    (h : Data c x f p q) (hg : Matched c x g) {jobs : List Job} (ha : member p q jobs)
    (k n : ℕ) (hok : (run accept c f g k jobs n).1=true) : accept c x=true := by
  induction k generalizing jobs n with
  | zero => simp [run] at hok
  | succ k ih =>
    cases jobs with
    | nil => simp [member] at ha
    | cons j js =>
      let s := decode g j n
      let v := advance accept c f g j n
      rw [run] at hok
      change (if v.ok then run accept c f g k (v.jobs++js) v.rest else (false,0)).1=true at hok
      split at hok
      · rename_i hv
        by_cases happ : accept c x=true
        · exact happ
        refine ih (jobs:=v.jobs++js) ?_ _ hok
        obtain ⟨a,he,hh⟩ := ha
        rcases List.mem_cons.mp he with rfl|he
        · have hr : accept c x=true ∨ member p q v.jobs := step_sound h hg hh s.1 s.2 hv
          rcases hr with ht|⟨b,hb,hb'⟩
          · exact (happ ht).elim
          · exact ⟨b,List.mem_append_left _ hb,hb'⟩
        · exact ⟨a,List.mem_append_right _ he,hh⟩
      · contradiction

private def flat (accept : G → G → Bool) (c : G) (f : Form) (g : G) (n : ℕ) : Bool × ℕ :=
  if n % 2 = 0 then
    let (w,n) := bits 4 (n >>> 1)
    let (k,j,n) := if w=15 then
      let (k,n) := bits 5 n
      (k,bits 96 n)
    else (w,0,n)
    let (r,n) := pos k n
    let (s,n) := signed k n
    (Rapid.straight c f g r s j,n)
  else run accept c f g 384 [⟨Cell.start,0,1⟩] n

private theorem flat_sound {accept : G → G → Bool} {c x p q g : G} {f : Form}
    (h : Data c x f p q) (hg : Matched c x g) (n : ℕ)
    (hok : (flat accept c f g n).1=true) : accept c x=true := by
  unfold flat at hok
  split at hok
  · simp only [Rapid.straight_eq] at hok
    have hd : IsCoprime g Mat.id.det := by
      rw [show Mat.id.det = 1 by decide]
      exact isCoprime_one_right
    exact (Fast.sound h hg (Cell.mem (Cell.mem_start p q)) hd _ _ _ hok).elim
  · exact run_sound h hg (jobs:=[⟨Cell.start,0,1⟩])
      ⟨⟨Cell.start,0,1⟩,List.mem_singleton_self _,Cell.mem_start p q⟩ _ _ hok

private def clear (c : G) : Bool :=
  let n := fastN c
  Nat.gcd n 9 == 1 && !(n % 64 == 0) && !(n % 25 == 0)

private lemma clear_ok {c : G} (h : clear c = true) : Usable c c := by
  simp only [clear,fastN_eq,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,
    Ne,beq_iff_eq,← Nat.dvd_iff_mod_eq_zero] at h
  have exclude (z : G) (hz : ¬ N z ∣ N c) : ¬ z ∣ c := by
    rintro ⟨u,rfl⟩
    exact hz ⟨N u,Metric.nm _ _⟩
  exact ⟨dvd_refl _,norm_cop (by rw [show N (3:G)=9 by decide];exact h.1.1),
    Or.inr (exclude _ (by rw [show N (dy^6)=64 by decide];exact h.1.2)),
    Or.inr (exclude _ (by rw [show N (rt^2)=25 by decide];exact h.2)),
    Or.inr (exclude _ (by rw [show N (lf^2)=25 by decide];exact h.2))⟩

private def choosePart (c : G) : G × Bool :=
  if clear c then (c,true) else
   let g := goodPart c
   (g,Rapid.usable c g)

private lemma choosePart_ok {c : G} (h : (choosePart c).2=true) :
    Usable c (choosePart c).1 := by
  unfold choosePart at h ⊢
  split
  · exact clear_ok (by assumption)
  · rename_i he
    rw [ite_eq_right he] at h
    change Rapid.usable c (goodPart c) = true at h
    rw [usable_eq] at h
    exact usable_ok h

private def base (accept : G → G → Bool) (c : G) (f : Form) (n : ℕ) : Bool × ℕ :=
  if n % 2 = 1 then
    let w := choosePart c
    if w.2 then flat accept c f w.1 (n >>> 1) else (false,0)
  else if n % 4=0 then (tiny c f 0 0,n >>> 2)
  else
    let (r,n) := shortKey (n >>> 2)
    (tiny c f r (guess c f),n)

private theorem base_sound {accept : G → G → Bool} {c x p q : G} {f : Form}
    (h : Data c x f p q) (n : ℕ) (hok : (base accept c f n).1=true) :
    accept c x=true := by
  unfold base at hok
  split at hok
  · dsimp only at hok
    split at hok
    · rename_i hg
      have hu := choosePart_ok hg
      exact flat_sound h ⟨hu.1,hu.2.1,h.clean _ hu⟩ _ hok
    · contradiction
  split at hok
  · simp only [tiny_eq] at hok
    exact (Tiny.sound c x f p q h.toHit 0 0 hok).elim
  · simp only [tiny_eq] at hok
    exact (Tiny.sound c x f p q h.toHit (shortKey (n >>> 2)).1 (guess c f) hok).elim

/- A simultaneous zero at a bad prime forces content in the two
   representing coordinates. In the complementary case the entire
   prime power can be used in the primitive line modulus. -/
private lemma norm_prime {z : G} (hz : (N z).Prime) : Prime z := by
  apply Irreducible.prime
  refine ⟨fun h => hz.ne_one (Zsqrtd.norm_eq_one_iff.mpr h),?_⟩
  intro u v h
  rw [h,Metric.nm] at hz
  have he := (Nat.dvd_prime hz).mp (dvd_mul_right (N u) (N v))
  rcases he with h1|h2
  · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp h1)
  · have h0 : 0 < N u := by rw [h2]; exact hz.pos
    have h1 : N v=1 := Nat.eq_of_mul_eq_mul_left h0 (by rw [←h2,mul_one])
    exact Or.inr (Zsqrtd.norm_eq_one_iff.mp h1)

private def choice (c l : G) (n r m : ℕ) : List (G × G) :=
  if dvs (l^n) (e c) then [(1,l^m),(l^r,1)] else [(1,1)]

private def inside (x p q : G) (t : G × G) : Prop :=
  t.1 ∣ p ∧ t.1 ∣ q ∧ IsCoprime x t.2

private lemma choose {c x p q : G} {f : Form} (h : Data c x f p q) (l : G)
    (n r m : ℕ) (hl : Prime l) (hs : 3*r ≤ n*2)
    (ht : l^n ∣ c → l ∣ x → l^(2*r) ∣ x) :
    ∃ t ∈ choice c l n r m, inside x p q t ∧ t.1 ∣ l^r := by
  unfold choice
  split
  · rename_i hn
    rw [dvs_eq,divides_iff] at hn
    by_cases hx : l ∣ x
    · have h1 := pow_dvd_pow_of_dvd hn 2
      rw [←pow_mul] at h1
      obtain ⟨hp,hq⟩ := h.content l r hl ((pow_dvd_pow l hs).trans h1) (ht hn hx)
      exact ⟨(l^r,1),by simp,⟨hp,hq,isCoprime_one_right⟩,dvd_refl _⟩
    · exact ⟨(1,l^m),by simp,⟨one_dvd _,one_dvd _,
        (hl.coprime_iff_not_dvd.mpr hx).symm.pow_right⟩,one_dvd _⟩
  · exact ⟨(1,1),by simp,⟨one_dvd _,one_dvd _,isCoprime_one_right⟩,one_dvd _⟩

private def combine (a b : G × G) : G × G := (a.1*b.1,a.2*b.2)

private lemma joint {x p q d f' : G} {a b : G × G}
    (ha : inside x p q a) (hb : inside x p q b) (ad : a.1 ∣ d) (bd : b.1 ∣ f')
    (hc : IsCoprime d f') : inside x p q (combine a b) := by
  have hh := (hc.of_isCoprime_of_dvd_left ad).of_isCoprime_of_dvd_right bd
  exact ⟨hh.mul_dvd ha.1 hb.1,hh.mul_dvd ha.2.1 hb.2.1,ha.2.2.mul_right hb.2.2⟩

private def modes (c : G) : List (G × G) :=
  (choice c dy 6 4 18).flatMap fun a =>
    (choice c rt 2 1 8).flatMap fun b =>
      (choice c lf 2 1 8).map fun d => combine a (combine b d)

private lemma modes_cover {c x p q : G} {f : Form} (h : Data c x f p q) :
    ∃ t ∈ modes c, inside x p q t := by
  have hd : Prime dy := norm_prime (by decide)
  have hr : Prime rt := norm_prime (by decide)
  have hl : Prime lf := norm_prime (by decide)
  obtain ⟨a,ha,ia,da⟩ := choose h dy 6 4 18 hd (by decide)
    (fun hc hx => (pow_dvd_pow dy (show 2*4≤10 by decide)).trans
      (h.high ((dvd_pow_self dy (by decide : 6 ≠ 0)).trans hc) hx))
  obtain ⟨b,hb,ib,db⟩ := choose h rt 2 1 8 hr (by decide)
    (fun hc hx => h.low _ hr ((dvd_pow_self rt (by decide : 2 ≠ 0)).trans hc) hx)
  obtain ⟨d,he,ie,de⟩ := choose h lf 2 1 8 hl (by decide)
    (fun hc hx => h.low _ hl ((dvd_pow_self lf (by decide : 2 ≠ 0)).trans hc) hx)
  have hcop : IsCoprime rt lf :=
    hr.coprime_iff_not_dvd.mpr (fun hh => (by decide : divides rt lf ≠ true) (divides_iff.mpr hh))
  refine ⟨combine a (combine b d),List.mem_flatMap.mpr ⟨a,ha,
    List.mem_flatMap.mpr ⟨b,hb,List.mem_map.mpr ⟨d,he,rfl⟩⟩⟩,?_⟩
  exact joint ia (joint ib ie db de hcop.pow) da (mul_dvd_mul db de) (norm_cop (by decide))

private def origin (d : G) : Cell := ⟨⟨d,0,0,d⟩,0⟩

private def lanes (accept : G → G → Bool) (c : G) (f : Form) (g₀ : G) :
    List (G × G) → ℕ → Bool × ℕ
  | [],n => (true,n)
  | t::ts,n =>
    let r := pos 10 n
    let g := r.1
    let ok := dvs g (e c) && cop g 3 && dvs g (mul (e g₀) (e t.2))
    let v := run accept c f g 384 [⟨origin t.1,0,1⟩] r.2
    if ok && v.1 then lanes accept c f g₀ ts v.2 else (false,0)

private lemma lanes_sound {accept : G → G → Bool} {c x p q g₀ : G} {f : Form}
    (h : Data c x f p q) (h₀ : IsCoprime x g₀) (ts : List (G × G))
    (ha : ∃ t ∈ ts, inside x p q t) (n : ℕ)
    (hok : (lanes accept c f g₀ ts n).1=true) : accept c x=true := by
  induction ts generalizing n with
  | nil => simp at ha
  | cons b bs ih =>
    rw [lanes] at hok
    split at hok
    · rename_i go
      obtain ⟨t,ht,hv⟩ := ha
      rcases List.mem_cons.mp ht with h1|h2
      · subst t
        simp only [Bool.and_eq_true,dvs_eq,divides_iff] at go
        obtain ⟨⟨⟨hg,h3⟩,he⟩,hr⟩ := go
        have hgx := (h₀.mul_right hv.2.2).of_isCoprime_of_dvd_right he
        have hc : (origin b.1).contains p q := by
          obtain ⟨⟨u,hu⟩,⟨v,hv⟩,_⟩ := hv
          exact ⟨u,v,by simpa [origin,Mat.x] using hu,by simpa [origin,Mat.y] using hv,Or.inl rfl⟩
        exact run_sound h ⟨hg,cop_ok h3,hgx⟩ (jobs:=[⟨origin b.1,0,1⟩])
          ⟨⟨origin b.1,0,1⟩,List.mem_singleton_self _,hc⟩ _ _ hr
      · exact ih ⟨t,h2,hv⟩ _ hok
    · contradiction

private def fork (accept : G → G → Bool) (c : G) (f : Form) (n : ℕ) : Bool × ℕ :=
  let g₀ := goodPart c
  if Rapid.usable c g₀ then lanes accept c f g₀ (modes c) n else (false,0)

private lemma fork_sound {accept : G → G → Bool} {c x p q : G} {f : Form}
    (h : Data c x f p q) (n : ℕ) (hok : (fork accept c f n).1=true) :
    accept c x=true := by
  unfold fork at hok
  dsimp only at hok
  split at hok
  · rename_i hg
    rw [usable_eq] at hg
    exact lanes_sound h (h.clean _ (usable_ok hg)) _ (modes_cover h) _ hok
  · contradiction

private def third (c : G) (f : Form) : Bool :=
  dvs 3 (e c) && !dvs 81 (e c) && (!dvs 3 (e f.a) || !dvs 3 (e f.e))

private theorem third_false {c x p q : G} {f : Form}
    (h : Data c x f p q) (ht : third c f = true) : False := by
  simp only [third,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff,Ne,
    dvs_eq,divides_iff] at ht
  obtain ⟨⟨hc,h9⟩,hd⟩ := ht
  have hx : ¬(3:G) ∣ x := fun hv => h9 (by
    change (81:G) ∣ c
    rw [show (81:G)=3^4 by norm_num]
    exact h.extra3 hc hv)
  rcases hd with ha|he
  · exact ha (by simpa [V,e] using Reject.every h hc hx 1 0)
  · exact he (by simpa [V,e] using Reject.every h hc hx 0 1)

private def one (accept : G → G → Bool) (c : G) (f : Form) (n : ℕ) : Bool × ℕ :=
  if n % 2=0 then base accept c f (n >>> 1)
  else if n % 4=1 then (third c f,n >>> 2)
  else fork accept c f (n >>> 2)

private theorem one_sound {accept : G → G → Bool} {c x p q : G} {f : Form}
    (h : Data c x f p q) (n : ℕ) (hok : (one accept c f n).1=true) :
    accept c x=true := by
  unfold one at hok
  split at hok
  · exact base_sound h _ hok
  split at hok
  · exact (third_false h hok).elim
  · exact fork_sound h _ hok

def check (accept : G → G → Bool) : List (G × Form) → ℕ → Bool
  | [],_ => true
  | (c,f)::cs,n =>
    let t := one accept c f n
    t.1 && check accept cs t.2

theorem sound {accept : G → G → Bool} {c x p q : G} {f : Form} (h : Data c x f p q)
    (cs : List (G × Form)) (hm : (c,f) ∈ cs) (n : ℕ) (ht : check accept cs n = true) :
    accept c x=true := by
  induction cs generalizing n with
  | nil => simp at hm
  | cons a cs ih =>
    rcases a with ⟨a,b⟩
    simp only [check, Bool.and_eq_true] at ht
    rcases List.mem_cons.mp hm with he | htail
    · have hfst := congrArg Prod.fst he
      have hsnd := congrArg Prod.snd he
      change c = a at hfst
      change f = b at hsnd
      subst a
      subst b
      exact one_sound h _ ht.1
    · exact ih htail _ ht.2

end GKlein.Cub.Packed
