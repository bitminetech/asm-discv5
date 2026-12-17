import Requirements.Discv5ItemUIntX86_64
import ImportedProofs.Discv5OnFindNode.X86_64Field

namespace Discv5.ItemUInt.X86_64
open Discv5.Baseline
open X86

/-- Resolved code image, continuation and platform access permissions. -/
structure FindMapping (a : Authority) (s : Cpu) (image : Address → Prop) : Prop where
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

namespace Discv5.OnFindNode.X86_64
open SendMessage (Layout Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {source : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}

variable {z : EthLib.Serialization.Rlp.Item}

def itemAuthority (a : MsgFinish.X86_64.Authority) : ItemUInt.X86_64.Authority :=
  ⟨a.readable,a.executable⟩

structure ItemArgs (l : Layout) (q : Address) (z : EthLib.Serialization.Rlp.Item) (s : Cpu) : Prop extends AtChild l s where
  work : ItemUInt.X86_64.scratch s = l.scratch.base
  field : ItemUInt.X86_64.item s = q
  incoming : Describes l (byteView s.mem) q z
  nonzero : q ≠ 0#64
  small : (describe z).payload.length ≤ 1280
  valid : (Crypto.Baseline.Region.mk q 24).Valid

namespace ItemArgs
variable (h : ItemArgs l q z s)
include h

theorem kind : ItemUInt.X86_64.kind s = (byteView s.mem).read64 q := by
  rw [ItemUInt.X86_64.kind,h.field]
  exact byteView_read64 s.mem (q)

theorem size : ItemUInt.X86_64.length s = width (byteView s.mem) q := by
  rw [ItemUInt.X86_64.length,h.field]
  exact byteView_read64 s.mem (q + 16#64)

theorem offset : ItemUInt.X86_64.payloadOffset s = start (byteView s.mem) q := by
  rw [ItemUInt.X86_64.payloadOffset,h.field]
  exact byteView_read64 s.mem (q + 8#64)

theorem payload : ItemUInt.X86_64.payload s = OnFindNode.payload l (byteView s.mem) q := by
  rw [ItemUInt.X86_64.payload,ItemUInt.X86_64.payloadAddress,h.work,h.size,h.offset,Reply.X86_64.bytes_view]
  rfl

theorem decoded : ItemUInt.X86_64.ethlibResult s = scalar z := by
  rw [ItemUInt.X86_64.ethlibResult,h.field,h.kind,h.size,h.payload]
  exact h.incoming.result h.small h.nonzero

theorem enter (o : Start l i source code initial)
    (m : ItemUInt.X86_64.FindMapping (itemAuthority auth) s code) :
    ItemUInt.X86_64.Entry (itemAuthority auth) s := by
  have v := o.before.valid
  refine ⟨h.live,m.loaded,m.codeExtent,m.codeCanonical,m.codeExecutable,?_,m.kindReadable,
    m.lengthReadable,m.offsetReadable,?_,m.dataReadable,(show (Crypto.Baseline.Region.mk s.regs.rsp 8).Valid by rw [h.sp]; exact (o.envelope.link_inside o.arch).1),(show s.regs.rsp.toNat % 16 = 8 by rw [h.sp]; exact o.envelope.x86_align v o.arch),m.stackReadable,
    m.stackCanonical,m.returnOutside,m.returnCanonical,m.returnExecutable⟩
  · rw [ItemUInt.X86_64.descriptor,h.field]
    exact fun _ => h.valid
  · rw [ItemUInt.X86_64.parsedBytes,h.field,h.kind,h.size,h.work,h.offset]
    exact fun z pos => h.incoming.no_wrap v ⟨z.2.1,z.2.2,pos⟩

theorem status {xs} (checked : Equal ItemUInt.X86_64.requirements)
    (entry : ItemUInt.X86_64.Entry (itemAuthority auth) s)
    (run : ItemUInt.X86_64.Completed s t xs) :
    t.regs.rdx = (if (scalar z).isSome then 1#64 else 0#64) ∧
    ∀ v, scalar z = some v → t.regs.rax = v := by
  have result := (checked.reference (itemAuthority auth) s t xs entry run)
  rw [h.decoded] at result
  refine ⟨result.2,?_⟩
  intro v ok
  have word := result.1
  rw [ok] at word
  exact word

end ItemArgs
end Discv5.OnFindNode.X86_64
