import Conjectures.GaussianBeal.QuarticTail.Dispatch
import Conjectures.GaussianBeal.QuarticTail.Bridge
import Conjectures.GaussianBeal.QuarticTail.Normalize

namespace GQTail.Rows

def cfg11 : Stage := ⟨0, 346⟩
def cfg14 : Stage := ⟨3, 103⟩
def cfg15 : Stage := ⟨4, 76⟩
def cfg18 : Stage := ⟨7, 37⟩
def cfg20 : Stage := ⟨9, 26⟩
def cfg21 : Stage := ⟨10, 22⟩
def cfg23 : Stage := ⟨12, 17⟩
def cfg26 : Stage := ⟨15, 12⟩
def cfg29 : Stage := ⟨18, 9⟩
def cfg30 : Stage := ⟨19, 9⟩
def cfg33 : Stage := ⟨22, 7⟩
def cfg35 : Stage := ⟨24, 6⟩
def cfg36 : Stage := ⟨25, 6⟩
def cfg39 : Stage := ⟨28, 5⟩
def cfg41 : Stage := ⟨30, 5⟩
def cfg44 : Stage := ⟨33, 4⟩
def cfg48 : Stage := ⟨37, 3⟩
def cfg50 : Stage := ⟨39, 3⟩
def cfg51 : Stage := ⟨40, 3⟩
def cfg53 : Stage := ⟨42, 3⟩
def cfg54 : Stage := ⟨43, 3⟩
def cfg56 : Stage := ⟨45, 3⟩
def cfg63 : Stage := ⟨52, 2⟩
def cfg65 : Stage := ⟨54, 2⟩
def cfg68 : Stage := ⟨57, 2⟩
def cfg69 : Stage := ⟨58, 2⟩
def cfg74 : Stage := ⟨63, 2⟩
def cfg75 : Stage := ⟨64, 2⟩
def cfg78 : Stage := ⟨67, 2⟩
def cfg81 : Stage := ⟨70, 2⟩
def cfg83 : Stage := ⟨72, 2⟩
def cfg86 : Stage := ⟨75, 2⟩
def cfg89 : Stage := ⟨78, 2⟩
def cfg90 : Stage := ⟨79, 2⟩
def cfg95 : Stage := ⟨84, 2⟩
def cfg96 : Stage := ⟨85, 2⟩

def Span (d : Stage) (a b : ℕ) : Prop :=
  letI : Stage := d
  ∀ i : ℕ, a ≤ i → i < b → Dispatch.Shut i

def check (d : Stage) (i : ℕ) (xs : List Dispatch.Token) : Bool :=
  letI : Stage := d
  Dispatch.check i xs

def total (d : Stage) : ℕ :=
  letI : Stage := d
  Candidates.count

theorem single (d : Stage) (i : ℕ) (xs : List Dispatch.Token) (h : check d i xs = true) :
    Span d i (i+1) := by
  letI : Stage := d
  intro j hl hu
  have he : j = i := by omega
  subst j
  exact Dispatch.sound i xs h

theorem join (d : Stage) (a b e : ℕ) (u : Span d a b) (v : Span d b e) : Span d a e := by
  intro i hl hu
  rcases Nat.lt_or_ge i b with h | h
  · exact u i hl h
  · exact v i h hu

def Target (r : ℕ) : Prop :=
  ∀ a b c : G, 2 ≤ N a → 2 ≤ N b → 2 ≤ N c → IsCoprime a c →
    N b ^ 4 < 2 ^ 202 → N c ^ r < 2 ^ 194 → a^3 + b^4 ≠ c^r

theorem finish (d : Stage) (n : ℕ) (lim : d.cap ≤ 346)
    (bound : (2:ℕ)^194 ≤ (d.cap+1)^((d.offset+11)*2+1))
    (cnt : total d = n) (ok : Span d 0 n) : Target ((d.offset+11)*2+1) := by
  letI : Stage := d
  intro a b c ha hb hc ac hB hC he
  obtain ⟨x,y,z,h,hr,hi⟩ := initial a b c ha hb hc ac hB hC he
  obtain ⟨f,p,q,hf⟩ := bridge x y z h
  obtain ⟨g,u,v,hg,hit⟩ := normalize z f p q h.hc hf
  have hz : N z ≤ d.cap := by
    by_contra! hu
    exact h.bound.not_ge (bound.trans (Nat.pow_le_pow_left hu expR))
  obtain ⟨i,hl,hm⟩ := Candidates.complete z g u v h.hc hz lim hr hi hg hit
  change total d = n at cnt
  change i < total d at hl
  rw [cnt] at hl
  exact ok i (Nat.zero_le i) hl z g u v hm hit

end GQTail.Rows
