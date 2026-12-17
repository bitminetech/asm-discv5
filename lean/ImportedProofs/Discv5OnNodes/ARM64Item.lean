import ImportedProofs.Discv5OnPong.Index
import Requirements.Discv5ItemUIntARM64
import ImportedProofs.Discv5OnNodes.ARM64Field

namespace Discv5.ItemUInt.ARM64
open Discv5.Baseline
open Arm64

/-- Resolved code image, continuation and platform access permissions. -/
structure NodesMapping (s : State) (image : Address → Prop) : Prop where
  text : ∀ q, (code s).Contains q → image q
  loaded : ImageLoaded s.pc s.mem
  codeExtent : (code s).Valid
  kindReadable : item s ≠ 0#64 → s.mem.canRead (item s) 8 = true
  lengthReadable : item s ≠ 0#64 → kind s = 1#64 → s.mem.canRead (item s + 16#64) 8 = true
  offsetReadable : parsedBytes s → s.mem.canRead (item s + 8#64) 8 = true
  inputReadable : parsedBytes s → ∀ i < (dataRegion s).size,
    s.mem.canRead (payloadAddress s + BitVec.ofNat 64 i) 1 = true
  linkOutside : ¬(code s).Contains (link s)
  linkAligned : (link s).toNat % 4 = 0
  linkExecutable : s.mem.canExec (link s) 4 = true

end Discv5.ItemUInt.ARM64

namespace Discv5.OnNodes.ARM64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open SendMessage (Layout Word)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {source : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}

variable {d : Query} {r : Word}

structure ItemArgs (l : Layout) (d : Query) (r : Word) (s : State) : Prop extends AtChild l s where
  work : ItemUInt.ARM64.scratch s = l.scratch.base
  field : ItemUInt.ARM64.item s = OnPong.field l d r
  incoming : Decoded s.mem l d

namespace ItemArgs
variable (h : ItemArgs l d r s)
include h

theorem kind : ItemUInt.ARM64.kind s = s.mem.read64 (OnPong.field l d r) := by
  rw [ItemUInt.ARM64.kind,h.field]

theorem size : ItemUInt.ARM64.length s = width s.mem (OnPong.field l d r) := by
  rw [ItemUInt.ARM64.length,h.field]
  rfl

theorem offset : ItemUInt.ARM64.payloadOffset s = OnPong.start s.mem (OnPong.field l d r) := by
  rw [ItemUInt.ARM64.payloadOffset,h.field]
  rfl

theorem payload : ItemUInt.ARM64.payload s = OnPong.payload l s.mem (OnPong.field l d r) := by
  rw [ItemUInt.ARM64.payload,ItemUInt.ARM64.payloadAddress,h.work,h.size,h.offset]
  rfl

theorem decoded (v : l.Valid source) : ItemUInt.ARM64.ethlibResult s = number d r := by
  rw [ItemUInt.ARM64.ethlibResult,h.field,h.kind,h.size,h.payload]
  exact h.incoming.scalar r v

theorem enter (o : Start l i source code initial)
    (m : ItemUInt.ARM64.NodesMapping s code) :
    ItemUInt.ARM64.Entry s := by
  have v := o.before.valid
  refine ⟨h.live,m.loaded,m.codeExtent,?_,m.kindReadable,m.lengthReadable,m.offsetReadable,?_,
    m.inputReadable,(by rw [h.sp]; exact o.envelope.aligned v),m.linkOutside,m.linkAligned,m.linkExecutable⟩
  · rw [ItemUInt.ARM64.itemRegion,h.field]
    exact h.incoming.readable v
  · rw [ItemUInt.ARM64.parsedBytes,h.field,h.kind,h.size,h.work,h.offset]
    exact fun z pos => h.incoming.span v z.1 z.2.1 z.2.2 pos

theorem status (vld : l.Valid source) {xs} (checked : Equal ItemUInt.ARM64.requirements)
    (entry : ItemUInt.ARM64.Entry s)
    (run : ItemUInt.ARM64.Completed s t xs) :
    t.readReg64 .x1 = (if (number d r).isSome then 1#64 else 0#64) ∧
    ∀ v, number d r = some v → t.readReg64 .x0 = v := by
  have result := (checked.reference s t xs entry run)
  rw [ItemUInt.ARM64.ethlibStatus,h.decoded vld] at result
  refine ⟨result.2,?_⟩
  intro v ok
  have word := result.1
  rw [ItemUInt.ARM64.ethlibValue,h.decoded vld,ok] at word
  have accepted := (h.decoded vld).trans ok
  unfold ItemUInt.ARM64.ethlibResult at accepted
  have present : ItemUInt.ARM64.item s ≠ 0#64 := by
    intro bad
    rw [if_pos bad] at accepted
    contradiction
  rw [if_neg present] at accepted
  rw [if_neg] at word
  · exact word
  rintro (none | bad)
  · exact present none
  · simp [ItemUInt.ethlibReference,bad] at accepted

end ItemArgs
end Discv5.OnNodes.ARM64
