import ImportedProofs.Secp256k1Sign.WhoDerive
import ImportedProofs.Discv5SendMessage.Bounds

namespace Discv5.OnWhoareyou

open Arm64 (Memory)
open Crypto.Baseline (Address Region)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open SendMessage (Within offset_aligned offset_within offsets_apart disjoint_flip Changes)
open SendMessage.Layout (atOffset)

set_option maxHeartbeats 850000
set_option maxRecDepth 24000

variable {i : Input} {j : Nat} {m n t : Memory}

def localArea (i : Input) : Region := atOffset i.layout.scratch 11016 32
def remoteArea (i : Input) : Region := atOffset i.layout.scratch 11048 32
def remoteSource (i : Input) (j : Nat) : Region := ⟨request i j,32⟩
def held (i : Input) (p : Address) := i.layout.stateArea.Contains p ∨ i.layout.scratch.Contains p

theorem remote_offset (i : Input) (j : Nat) :
    remoteArea i = ⟨(keyBuffers i j).ids + 32,32⟩ := by
  change Region.mk (i.layout.scratch.base + 11048) 32 =
    Region.mk (i.layout.scratch.base + 11016 + 32) 32
  rw [BitVec.add_assoc]
  rfl

structure Loan (i : Input) (j : Nat) : Prop where
  src : Within i.layout.sourceId i.layout.stateArea
  remote : Within (remoteSource i j) i.layout.stateArea
  first : Within (localArea i) i.layout.scratch
  second : Within (remoteArea i) i.layout.scratch
  apart : (localArea i).Disjoint (remoteArea i)
  scalar : Within (keyBuffers i j).privateKey i.layout.scratch
  peer : Within (keyBuffers i j).publicKey i.layout.stateArea
  salt : Within (keyBuffers i j).salt i.layout.scratch
  ids : Within (keyBuffers i j).parties i.layout.scratch
  keys : Within (keyBuffers i j).output i.layout.scratch

theorem loan (v : i.layout.Valid i.send) (w : waiting i = some j) : Loan i j := by
  have bound := waiting_bound w
  have state : i.layout.stateArea.bytes = 245392 := rfl
  have room := v.room
  have slot := offset_within (off := 233136 + 152*j) (n := 152) v.state.1 (by omega) (by decide)
  refine ⟨offset_within (off := 72) (n := 32) v.state.1 (by omega) (by decide),
    offset_within (off := 233136 + 152*j) (n := 32) v.state.1 (by omega) (by decide),
    offset_within (off := 11016) (n := 32) v.scratch.1 (by omega) (by decide),
    offset_within (off := 11048) (n := 32) v.scratch.1 (by omega) (by decide),
    offsets_apart (off := 11016) (n := 32) (other := 11048) (size := 32) v.scratch.1
      (by decide) (by omega) (by decide) (by decide),
    offset_within (off := 13096) (n := 32) v.scratch.1 (by omega) (by decide),
    (offset_within (off := 32) (n := 33) slot.1 (by change 32 + 33 ≤ 152; decide) (by decide)).trans slot,
    offset_within (off := 688) (n := 63) v.scratch.1 (by omega) (by decide),
    offset_within (off := 11016) (n := 64) v.scratch.1 (by omega) (by decide),
    offset_within (off := 13064) (n := 32) v.scratch.1 (by omega) (by decide)⟩

theorem buffers_valid (v : i.layout.Valid i.send) (w : waiting i = some j)
    {stack : Region} (sub : Within stack i.layout.stack) :
    (keyBuffers i j).Valid stack := by
  have h := loan v w
  have bound := waiting_bound w
  have state : i.layout.stateArea.bytes = 245392 := rfl
  have room := v.room
  have slot := offset_aligned (off := 233136 + 152*j) (n := 152) v.state (by omega)
    (by decide) (by omega)
  refine ⟨h.scalar.1,h.peer.1,h.salt.1,h.ids.1,h.keys.1,
    ⟨(offset_aligned (off := 13096) (n := 32) v.scratch (by omega) (by decide) (by decide)).2,
     (offset_aligned (off := 32) (n := 33) slot (by change 32 + 33 ≤ 152; decide) (by decide) (by decide)).2,
     (offset_aligned (off := 688) (n := 63) v.scratch (by omega) (by decide) (by decide)).2,
     (offset_aligned (off := 11016) (n := 64) v.scratch (by omega) (by decide) (by decide)).2,
     (offset_aligned (off := 13064) (n := 32) v.scratch (by omega) (by decide) (by decide)).2⟩,
    ?_,sub.left (h.keys.right v.stackScratch)⟩
  intro p write read
  rcases write with onStack|output
  · have away := sub.left v.stackScratch
    rcases read with a|b|c|d
    · exact away p ⟨onStack,h.scalar.2 p a⟩
    · exact sub.left v.stackState p ⟨onStack,h.peer.2 p b⟩
    · exact away p ⟨onStack,h.salt.2 p c⟩
    · exact away p ⟨onStack,h.ids.2 p d⟩
  · rcases read with a|b|c|d
    · exact offsets_apart (off := 13064) (n := 32) (other := 13096) (size := 32)
        v.scratch.1 (by decide) (by omega) (by decide) (by decide) p ⟨output,a⟩
    · exact v.stateScratch p ⟨h.peer.2 p b,h.keys.2 p output⟩
    · exact offsets_apart (off := 688) (n := 63) (other := 13064) (size := 32)
        v.scratch.1 (by decide) (by omega) (by decide) (by decide) p ⟨c,output⟩
    · exact offsets_apart (off := 11016) (n := 64) (other := 13064) (size := 32)
        v.scratch.1 (by decide) (by omega) (by decide) (by decide) p ⟨d,output⟩

end Discv5.OnWhoareyou
