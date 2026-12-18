import ImportedProofs.Discv5HandleMessage.ARM64Foundation

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}


open Discv5.Bucket.ARM64 (stack)
open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

open PacketEncode.ARM64 (fixedRegs)
open Discv5.Bucket.ARM64 (pushed)
variable {code : Word → Prop} {t : State}

open OnPong.ARM64 (CopyMapping)
variable {q : Word} {id : ByteArray}

theorem Origin.codeFree (h : Origin l code d initial plaintext offset) (slot : WordSlot l q) :
    CodeFree initial q := by
  intro k hk hit
  exact h.free _ (h.image _ hit) (slot.inside.2 _
    (Crypto.ARM64.Imported.caller_region_contains_offset _ slot.inside.1 k hk))

def payloadCall (base : Address) (l : Layout) (s : State)
    (body : ByteArray) (offset : Nat) (tag : UInt8) :=
  moveCall base 28 (fillState base (encodedArea l).base (BitVec.ofNat 64 body.size) (beginState base (body.size+1) offset tag s))

theorem Station.payloadSpace (here : Station l code initial s) (h : Origin l code d initial plaintext offset)
    (mapping : CopyMapping (payloadCall initial.pc l s body offset tag) code) :
    CopySpace l code (payloadCall initial.pc l s body offset tag) := by
  have sp : (payloadCall initial.pc l s body offset tag).sp = s.sp := by rfl
  exact ⟨h.free,by rw [sp,here.stack]; exact h.aligned,mapping⟩

def identifierCall (base : Address) (l : Layout) (s : State)
    (q : Word) (id : ByteArray) :=
  moveCall base 62 (addressState base (OnPong.start s.mem q) (blankState base l.scratch.base (BitVec.ofNat 64 id.size) s))

theorem Station.identifierSpace (here : Station l code initial s) (h : Origin l code d initial plaintext offset)
    (mapping : CopyMapping (identifierCall initial.pc l s q id) code) :
    CopySpace l code (identifierCall initial.pc l s q id) := by
  have sp : (identifierCall initial.pc l s q id).sp = s.sp := by rfl
  exact ⟨h.free,by rw [sp,here.stack]; exact h.aligned,mapping⟩

end Discv5.HandleMessage.ARM64
