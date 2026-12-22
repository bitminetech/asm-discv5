import ImportedProofs.Secp256k1Sign.WhoPublic
import ImportedProofs.Discv5SendMessage.RandomArea

namespace Discv5.OnWhoareyou

open Crypto.Baseline (Address Region)
open Discv5.SendMessage (Generator Changes Word draw)
open Arm64 (Memory)

/-- The three draws use different widths, destinations and counter values.
The last two are reached only after successful signing. -/
inductive Sample where
  | key | iv | suffix
  deriving DecidableEq

namespace Sample

def edge : Sample → Edge
  | .key => .drawKey
  | .iv => .drawIV
  | .suffix => .drawTail

def offset : Sample → Nat
  | .key => 13096
  | .iv => 1200
  | .suffix => 1220

def size : Sample → Nat
  | .key => 32
  | .iv => 16
  | .suffix => 8

def before (d : Sample) (i : Input) :=
  match d with
  | .key => i.send.start
  | .iv => afterKey i
  | .suffix => afterIV i

def next (d : Sample) (i : Input) :=
  Random.Reference.finalCounter (d.before i) d.size

def region (d : Sample) (i : Input) : Region :=
  SendMessage.Layout.atOffset i.layout.scratch d.offset d.size

def writes (d : Sample) (i : Input) (stack : Region) (q : Address) :=
  stack.Contains q ∨ i.layout.cursor.Contains q ∨ (d.region i).Contains q

structure Effect (d : Sample) (i : Input) (held : Address → Prop) (stack : Region)
    (m n : Memory) : Prop where
  cursor : n.read64 i.layout.cursor.base = d.next i
  bytes : PacketEncode.Bytes n (d.region i).base (draw i.send (d.before i) d.size).toList
  frame : Changes held m n (d.writes i stack)

theorem advance (d : Sample) (i : Input) : d.next i = d.before i + 1 := by
  exact SendMessage.one_draw _ (by cases d <;> decide) (by cases d <;> decide)

theorem bounds (d : Sample) : d.offset + d.size ≤ 65536 ∧ 0 < d.size ∧ d.size ≤ 32 := by
  cases d <;> decide

theorem region_eq {i j : Input} (pub : SearchPublic i j) (d : Sample) :
    d.region i = d.region j := by
  rw [region,region,SendMessage.Layout.atOffset,SendMessage.Layout.atOffset,pub.context]

variable {i : Input} {m n : Memory} {held : Address → Prop} {stack : Region} {d : Sample}

theorem Effect.resume (e : d.Effect i held stack m n)
    (g : Generator m i.layout i.send (d.before i))
    (seed : ∀ k : Fin 32, let p := i.layout.seed.base + BitVec.ofNat 64 k.val
      held p ∧ ¬d.writes i stack p) : Generator n i.layout i.send (d.next i) := by
  refine ⟨fun k => ?_,e.cursor⟩
  exact (e.frame _ (seed k).1 (seed k).2).trans (g.seed k)

theorem Effect.ephemeral_bytes (e : Sample.key.Effect i held stack m n) :
    PacketEncode.Bytes n (i.layout.scratch.base + 13096) (ephemeral i).toList ∧
    n.read64 i.layout.cursor.base = afterKey i := ⟨e.bytes,e.cursor⟩

theorem Effect.iv_bytes (e : Sample.iv.Effect i held stack m n) :
    PacketEncode.Bytes n (i.layout.scratch.base + 1200) (draw i.send (afterKey i) 16).toList ∧
    n.read64 i.layout.cursor.base = afterIV i := ⟨e.bytes,e.cursor⟩

theorem Effect.suffix_bytes (e : Sample.suffix.Effect i held stack m n) :
    PacketEncode.Bytes n (i.layout.scratch.base + 1220) (draw i.send (afterIV i) 8).toList ∧
    n.read64 i.layout.cursor.base = afterNonce i := ⟨e.bytes,e.cursor⟩

end Sample
end Discv5.OnWhoareyou
