import Requirements.Discv5ItemUIntX86_64
import ImportedProofs.Discv5OnPing.X86_64Field

namespace Discv5.ItemUInt.X86_64
open Discv5.Baseline
open X86

/-- Resolved code image, continuation and platform access permissions. -/
structure PingMapping (a : Authority) (s : Cpu) (image : Address → Prop) : Prop where
  text : ∀ q, (code s).Contains q → image q
  loaded : ImageLoaded s.rip s.mem
  codeExtent : (code s).Valid
  codeCanonical : ∀ i < 73, canonical (s.rip + BitVec.ofNat 64 i) = true
  codeExecutable : ∀ addr, (code s).Contains addr → a.executable addr
  kindReadable : item s ≠ 0#64 → ∀ j < 8, a.readable (item s + BitVec.ofNat 64 j)
  lengthReadable : item s ≠ 0#64 → kind s = 1#64 → ∀ j < 8, a.readable (item s + 16#64 + BitVec.ofNat 64 j)
  offsetReadable : parsedBytes s → ∀ j < 8, a.readable (item s + 8#64 + BitVec.ofNat 64 j)
  dataReadable : parsedBytes s → ∀ i < (dataRegion s).size, a.readable (payloadAddress s + BitVec.ofNat 64 i)
  stackReadable : ∀ addr, (returnSlot s).Contains addr → a.readable addr
  stackCanonical : canonical (s.regs.rsp + 8#64) = true
  returnOutside : ¬ (code s).Contains (continuation s)
  returnCanonical : canonical (continuation s) = true
  returnExecutable : a.executable (continuation s)

end Discv5.ItemUInt.X86_64

namespace Discv5.OnPing.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}

variable {d : Table}

def itemAuthority (a : MsgFinish.X86_64.Authority) : ItemUInt.X86_64.Authority :=
  ⟨a.readable,a.executable⟩

structure ItemArgs (l : Layout) (d : Table) (s : Cpu) : Prop extends AtChild l s where
  work : ItemUInt.X86_64.scratch s = l.scratch.base
  field : ItemUInt.X86_64.item s = d.field l
  incoming : Table.Incoming (byteView s.mem) l d

namespace ItemArgs
variable (h : ItemArgs l d s)
include h

theorem kind : ItemUInt.X86_64.kind s = Table.kind (byteView s.mem) l d := by
  rw [ItemUInt.X86_64.kind,h.field]
  exact byteView_read64 s.mem (d.field l)

theorem size : ItemUInt.X86_64.length s = Table.size (byteView s.mem) l d := by
  rw [ItemUInt.X86_64.length,h.field]
  exact byteView_read64 s.mem (d.field l + 16#64)

theorem offset : ItemUInt.X86_64.payloadOffset s = Table.start (byteView s.mem) l d := by
  rw [ItemUInt.X86_64.payloadOffset,h.field]
  exact byteView_read64 s.mem (d.field l + 8#64)

theorem payload : ItemUInt.X86_64.payload s = Table.payload (byteView s.mem) l d := by
  rw [ItemUInt.X86_64.payload,ItemUInt.X86_64.payloadAddress,h.work,h.size,h.offset,Reply.X86_64.bytes_view]
  rfl

theorem decoded : ItemUInt.X86_64.ethlibResult s = Table.scalar (byteView s.mem) l d := by
  rw [ItemUInt.X86_64.ethlibResult,h.field,h.kind,h.size,h.payload]
  rfl

theorem enter (g : Space l i r code)
    (m : ItemUInt.X86_64.PingMapping (itemAuthority auth) s code) :
    ItemUInt.X86_64.Entry (itemAuthority auth) s := by
  have v := g.inner.valid
  refine ⟨h.live,m.loaded,m.codeExtent,m.codeCanonical,m.codeExecutable,?_,m.kindReadable,
    m.lengthReadable,m.offsetReadable,?_,m.dataReadable,h.slot g,h.align g,m.stackReadable,
    m.stackCanonical,m.returnOutside,m.returnCanonical,m.returnExecutable⟩
  · rw [ItemUInt.X86_64.descriptor,h.field]
    exact fun hit => (h.incoming.toDecoded.field_in v hit).1
  · rw [ItemUInt.X86_64.parsedBytes,h.field,h.kind,h.size,h.work,h.offset]
    exact fun z => h.incoming.no_wrap v z.1 z.2.1 z.2.2

theorem status {xs} (checked : Equal ItemUInt.X86_64.requirements)
    (entry : ItemUInt.X86_64.Entry (itemAuthority auth) s)
    (run : ItemUInt.X86_64.Completed s t xs) :
    t.regs.rdx = Table.status (byteView s.mem) l d := by
  have result := (checked.reference (itemAuthority auth) s t xs entry run).2
  rw [h.decoded] at result
  exact result

end ItemArgs
end Discv5.OnPing.X86_64
