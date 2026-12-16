import Requirements.Discv5ItemUIntARM64
import ImportedProofs.Discv5OnPing.ARM64Field

namespace Discv5.ItemUInt.ARM64
open Discv5.Baseline
open Arm64

/-- Resolved code image, continuation and platform access permissions. -/
structure PingMapping (s : State) (image : Address → Prop) : Prop where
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

namespace Discv5.OnPing.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : State}

variable {d : Table}

structure ItemArgs (l : Layout) (d : Table) (s : State) : Prop extends AtChild l s where
  work : ItemUInt.ARM64.scratch s = l.scratch.base
  field : ItemUInt.ARM64.item s = d.field l
  incoming : Table.Incoming s.mem l d

namespace ItemArgs
variable (h : ItemArgs l d s)
include h

theorem kind : ItemUInt.ARM64.kind s = Table.kind s.mem l d := by
  rw [ItemUInt.ARM64.kind,h.field]
  rfl

theorem size : ItemUInt.ARM64.length s = Table.size s.mem l d := by
  rw [ItemUInt.ARM64.length,h.field]
  rfl

theorem offset : ItemUInt.ARM64.payloadOffset s = Table.start s.mem l d := by
  rw [ItemUInt.ARM64.payloadOffset,h.field]
  rfl

theorem payload : ItemUInt.ARM64.payload s = Table.payload s.mem l d := by
  rw [ItemUInt.ARM64.payload,ItemUInt.ARM64.payloadAddress,h.work,h.size,h.offset]
  rfl

theorem decoded : ItemUInt.ARM64.ethlibResult s = Table.scalar s.mem l d := by
  rw [ItemUInt.ARM64.ethlibResult,h.field,h.kind,h.size,h.payload]
  rfl

theorem enter (g : Space l i r code)
    (m : ItemUInt.ARM64.PingMapping s code) :
    ItemUInt.ARM64.Entry s := by
  have v := g.inner.valid
  refine ⟨h.live,m.loaded,m.codeExtent,?_,m.kindReadable,m.lengthReadable,m.offsetReadable,?_,
    m.inputReadable,h.align g,m.linkOutside,m.linkAligned,m.linkExecutable⟩
  · rw [ItemUInt.ARM64.itemRegion,h.field]
    exact fun hit => (h.incoming.toDecoded.field_in v hit).1
  · rw [ItemUInt.ARM64.parsedBytes,h.field,h.kind,h.size,h.work,h.offset]
    exact fun z => h.incoming.no_wrap v z.1 z.2.1 z.2.2

theorem status {xs} (checked : Equal ItemUInt.ARM64.requirements)
    (entry : ItemUInt.ARM64.Entry s)
    (run : ItemUInt.ARM64.Completed s t xs) :
    t.readReg64 .x1 = Table.status s.mem l d := by
  have result := (checked.reference s t xs entry run).2
  rw [ItemUInt.ARM64.ethlibStatus,h.decoded] at result
  exact result

end ItemArgs
end Discv5.OnPing.ARM64
