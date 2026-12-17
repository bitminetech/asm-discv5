import Requirements.Discv5ItemUIntARM64
import ImportedProofs.Discv5OnFindNode.ARM64Field

namespace Discv5.ItemUInt.ARM64
open Discv5.Baseline
open Arm64

/-- Resolved code image, continuation and platform access permissions. -/
structure FindMapping (s : State) (image : Address → Prop) : Prop where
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

namespace Discv5.OnFindNode.ARM64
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

variable {z : EthLib.Serialization.Rlp.Item}

structure ItemArgs (l : Layout) (q : Address) (z : EthLib.Serialization.Rlp.Item) (s : State) : Prop extends AtChild l s where
  work : ItemUInt.ARM64.scratch s = l.scratch.base
  field : ItemUInt.ARM64.item s = q
  incoming : Describes l s.mem q z
  nonzero : q ≠ 0#64
  small : (describe z).payload.length ≤ 1280
  valid : (Crypto.Baseline.Region.mk q 24).Valid

namespace ItemArgs
variable (h : ItemArgs l q z s)
include h

theorem kind : ItemUInt.ARM64.kind s = s.mem.read64 q := by
  rw [ItemUInt.ARM64.kind,h.field]

theorem size : ItemUInt.ARM64.length s = width s.mem q := by
  rw [ItemUInt.ARM64.length,h.field]
  rfl

theorem offset : ItemUInt.ARM64.payloadOffset s = start s.mem q := by
  rw [ItemUInt.ARM64.payloadOffset,h.field]
  rfl

theorem payload : ItemUInt.ARM64.payload s = OnFindNode.payload l s.mem q := by
  rw [ItemUInt.ARM64.payload,ItemUInt.ARM64.payloadAddress,h.work,h.size,h.offset]
  rfl

theorem decoded : ItemUInt.ARM64.ethlibResult s = scalar z := by
  rw [ItemUInt.ARM64.ethlibResult,h.field,h.kind,h.size,h.payload]
  exact h.incoming.result h.small h.nonzero

theorem enter (o : Start l i source code initial)
    (m : ItemUInt.ARM64.FindMapping s code) :
    ItemUInt.ARM64.Entry s := by
  have v := o.before.valid
  refine ⟨h.live,m.loaded,m.codeExtent,?_,m.kindReadable,m.lengthReadable,m.offsetReadable,?_,
    m.inputReadable,(by rw [h.sp]; exact o.envelope.aligned v),m.linkOutside,m.linkAligned,m.linkExecutable⟩
  · rw [ItemUInt.ARM64.itemRegion,h.field]
    exact fun _ => h.valid
  · rw [ItemUInt.ARM64.parsedBytes,h.field,h.kind,h.size,h.work,h.offset]
    exact fun z pos => h.incoming.no_wrap v ⟨z.2.1,z.2.2,pos⟩

theorem status {xs} (checked : Equal ItemUInt.ARM64.requirements)
    (entry : ItemUInt.ARM64.Entry s)
    (run : ItemUInt.ARM64.Completed s t xs) :
    t.readReg64 .x1 = (if (scalar z).isSome then 1#64 else 0#64) ∧
    ∀ v, scalar z = some v → t.readReg64 .x0 = v := by
  have result := (checked.reference s t xs entry run)
  rw [ItemUInt.ARM64.ethlibStatus,h.decoded] at result
  refine ⟨result.2,?_⟩
  intro v ok
  have word := result.1
  rw [ItemUInt.ARM64.ethlibValue,h.decoded,ok] at word
  have accepted := h.decoded.trans ok
  unfold ItemUInt.ARM64.ethlibResult at accepted
  rw [if_neg (fun e => h.nonzero (h.field.symm.trans e) : ItemUInt.ARM64.item s ≠ 0#64)] at accepted
  rw [if_neg] at word
  · exact word
  rintro (none | bad)
  · exact h.nonzero (h.field.symm.trans none)
  · simp [ItemUInt.ethlibReference,bad] at accepted

end ItemArgs
end Discv5.OnFindNode.ARM64
