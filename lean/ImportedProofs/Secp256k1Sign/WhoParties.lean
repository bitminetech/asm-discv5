import ImportedProofs.Secp256k1Sign.WhoConsumed

namespace Discv5.OnWhoareyou

open Arm64 (Memory)
open Crypto.Baseline (Address Region)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open SendMessage (Within Changes)

inductive Party where
  | initiator | recipient

namespace Party

def edge : Party → Edge
  | .initiator => .copyLocal
  | .recipient => .copyRemote

def dst (i : Input) : Party → Region
  | .initiator => localArea i
  | .recipient => remoteArea i

def src (i : Input) (j : Nat) : Party → Address
  | .initiator => i.layout.sourceId.base
  | .recipient => request i j

variable {i k : Input} {j : Nat} {m n t : Memory} {d : Party}

theorem width (i : Input) (d : Party) : (d.dst i).bytes = 32 := by cases d <;> rfl

theorem room (h : Loan i j) (d : Party) : Within (d.dst i) i.layout.scratch ∧
    Within (⟨d.src i j,32⟩ : Region) i.layout.stateArea := by
  cases d
  · exact ⟨h.first,h.src⟩
  · exact ⟨h.second,h.remote⟩

theorem same (h : SearchPublic i k) (d : Party) (j : Nat) :
    d.dst i = d.dst k ∧ d.src i j = d.src k j := by
  cases d
  · change Region.mk (i.layout.scratch.base + 11016) 32 =
      Region.mk (k.layout.scratch.base + 11016) 32 ∧ i.layout.state + 72 = k.layout.state + 72
    rw [h.context,h.state]
    exact ⟨rfl,rfl⟩
  · change Region.mk (i.layout.scratch.base + 11048) 32 =
      Region.mk (k.layout.scratch.base + 11048) 32 ∧
      i.layout.state + BitVec.ofNat 64 (233136+152*j) = k.layout.state + BitVec.ofNat 64 (233136+152*j)
    rw [h.context,h.state]
    exact ⟨rfl,rfl⟩

theorem direct (a : Loan i j) (d : Party)
    (move : Copied id m.read8 n.read8 (d.dst i).base (d.src i j) 32) :
    Move i m n (d.dst i) (d.src i j) := by
  rw [← width i d] at move
  exact move.direct (d.room a).1.1

/-- Account for stack pushes and backing-memory views when entering a copy. -/
theorem enter (a : Loan i j) (d : Party) (move : Move i n t (d.dst i) (d.src i j))
    (keep : ∀ p, held i p → n.read8 p = m.read8 p) : Move i m t (d.dst i) (d.src i j) := by
  have src := (d.room a).2
  refine ⟨?_,fun p hit away => (move.rest p hit away).trans (keep p hit)⟩
  intro b hb
  rw [move.bytes b hb]
  rw [width] at hb
  exact keep _ (.inl (src.2 _ (caller_region_contains_offset _ src.1 b hb)))

end Party
end Discv5.OnWhoareyou
