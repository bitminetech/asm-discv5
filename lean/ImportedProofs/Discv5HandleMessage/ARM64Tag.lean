import ImportedProofs.Discv5HandleMessage.ARM64Head

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 6000000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}

def tagTrace (base : Address) (l : Layout) (offset : Nat) :=
  payloadOffsetTrace base (l.plaintext.base + 8#64) ++ payloadBaseTrace base ++
    messageTagTrace base (inputStart l offset) ++ bodyTrace base

def tagState (base : Address) (offset : Nat) (tag : UInt8) (s : State) :=
  let u := payloadOffsetState base (BitVec.ofNat 64 offset) s
  let t := payloadBaseState base u
  let v := messageTagState base tag.toBitVec t
  bodyState base v

theorem tag_run (entry : SaveEntry initial) (cur : Cursor initial 13 s)
    (ptr : s.readReg64 (.gpr 19) = l.plaintext.base)
    (h : Incoming l s.mem plaintext offset)
    (split : plaintext.data.toList = tag :: body.data.toList)
    (read : s.mem.canRead (l.plaintext.base + 8#64) 8 = true)
    (byte : s.mem.canRead (inputStart l offset) 1 = true) :
    Replay initial.pc (continuation initial) s (tagTrace initial.pc l offset)
      (tagState initial.pc offset tag s) ∧
    Cursor initial 19 (tagState initial.pc offset tag s) := by
  have off := h.header.2
  have first := (h.unpack split).1
  obtain ⟨a,u⟩ := payloadOffset_run entry cur (congrArg (· + 8#64) ptr) off read
  obtain ⟨b,t⟩ := payloadBase_run entry u
  have loc : s.readReg64 (.gpr 19) + BitVec.ofNat 64 offset + 0#64 =
      inputStart l offset := by rw [ptr,BitVec.add_zero]; rfl
  obtain ⟨c,v⟩ := messageTag_run entry t loc first byte
  obtain ⟨d,y⟩ := body_run entry v
  exact ⟨((a.append b).append c).append d,y⟩

end Discv5.HandleMessage.ARM64
