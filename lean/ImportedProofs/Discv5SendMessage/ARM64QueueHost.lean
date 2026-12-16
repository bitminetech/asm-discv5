import ImportedProofs.Discv5SendMessage.ARM64QueueArea

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : State} {j : Nat} {code : Address → Prop}

open Discv5.SendPacket.ARM64

variable {base : Address} {prior : State}

structure QueueHost (l : Layout) (code : Address → Prop) (s : State) : Prop where
  callerImage : SendPacket.ARM64.ImageLoaded s.pc s.mem
  actionImage : Discv5.Action.ARM64.ImageLoaded (actionPC s.pc) s.mem
  zeroImage : Discv5.Zero.ARM64.ImageLoaded (Discv5.Action.ARM64.childBase (actionPC s.pc)) s.mem
  copyImage : Discv5.Copy.ARM64.ImageLoaded (copyPC s.pc) s.mem
  codeValid : ∀ r ∈ imageRegions s, r.Valid
  codeBelow : 6512 ≤ s.pc.toNat
  stackRead : ∀ i < 96, s.mem.canRead ((SendPacket.ARM64.stack s).base + BitVec.ofNat 64 i) 1 = true
  stackWrite : s.mem.canWrite (SendPacket.ARM64.stack s).base 96 = true
  actionStackRead : ∀ i < 96, s.mem.canRead ((actionStack s).base + BitVec.ofNat 64 i) 1 = true
  actionStackWrite : s.mem.canWrite (actionStack s).base 96 = true
  endpointRead : s.mem.canRead (SendPacket.ARM64.endpoint s).base 32 = true
  lengthRead : s.mem.canRead (lengthField s) 8 = true
  inputRead : s.mem.canRead (input s).base (packetLength s) = true
  scratchRead : s.mem.canRead (Discv5.Action.ARM64.scratchField s) 8 = true
  countRead : s.mem.canRead (Discv5.Action.ARM64.countField s) 8 = true
  capacityRead : s.mem.canRead (Discv5.Action.ARM64.buffer s) 8 = true
  bufferWrite : s.mem.canWrite (Discv5.Action.ARM64.buffer s) l.actions.bytes = true
  continuationAligned : (SendPacket.ARM64.continuation s).toNat % 4 = 0
  continuationExec : s.mem.canExec (SendPacket.ARM64.continuation s) 4 = true
  continuationOutside : ∀ r ∈ imageRegions s, ¬r.Contains (SendPacket.ARM64.continuation s)
  text : ∀ r ∈ imageRegions s, ∀ q, r.Contains q → code q
  resume : ∀ j < 4, code (SendPacket.ARM64.continuation s + BitVec.ofNat 64 j)


theorem queue_apart (v : l.Valid i) (a : l.isa = .arm64) (sep : CodeSeparate l code)
    (ptr : s.sp = l.childSP)
    (shape : QueueShape s l) (host : QueueHost l code s) :
    (∀ r ∈ Action.ARM64.loan s :: readRegions s,
      r.Disjoint (SendPacket.ARM64.stack s) ∧ r.Disjoint (actionStack s)) ∧
    (∀ r ∈ readRegions s, r.Disjoint (Action.ARM64.loan s)) := by
  have sub := queue_stack v a ptr
  have stack (q) (h : LocalWrite s q) := (Layout.frame_stack v).2 q (sub q h).1
  have act (q) (h : (Action.ARM64.loan s).Contains q) : l.actions.Contains q := by
    rw [shape.buffer] at h
    exact h
  have safe (r : Region) (member : r ∈ readRegions s) (q : Address) (h : r.Contains q) :
      ¬ LocalWrite s q ∧ ¬ l.actions.Contains q := by
    have data (u : inputByte l q) : ¬ LocalWrite s q ∧ ¬l.actions.Contains q :=
      ⟨fun w => u.stack v (stack q w),u.actions v⟩
    unfold readRegions at member
    simp only [List.mem_cons] at member
    rcases member with rfl|rfl|rfl|rfl|image
    · exact data (shape.header q h)
    · exact data (shape.payload q h)
    · exact data (shape.target q h)
    · exact data (shape.slot q h)
    · have text := sep q (host.text r image q h)
      exact ⟨fun w => text (.inl (stack q w)),fun b => text (.inr (.inr (.inr b)))⟩
  constructor
  · intro r member
    have avoid (q) (h : r.Contains q) : ¬ LocalWrite s q := by
      rcases List.mem_cons.mp member with eq|inside
      · subst r
        exact fun w => v.stackActions q ⟨stack q w,act q h⟩
      · exact (safe _ inside q h).1
    exact ⟨fun q h w => avoid q h (.inl w),fun q h w => avoid q h (.inr w)⟩
  · exact fun r member q h w => (safe r member q h).2 (act q w)

end Discv5.SendMessage.ARM64
