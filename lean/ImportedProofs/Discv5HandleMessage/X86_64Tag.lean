import ImportedProofs.Discv5HandleMessage.X86_64Head

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 6000000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}

def tagTrace (base : Address) (l : Layout) (offset : Nat) :=
  payloadBaseTrace base (l.plaintext.base + 8#64) ++
    messageTagTrace base (inputStart l offset) ++ bodyTrace base

def tagState (base : Address) (offset : Nat) (tag : UInt8) (s : Cpu) :=
  let t := payloadBaseState base (BitVec.ofNat 64 offset) s
  let v := messageTagState base tag.toBitVec t
  bodyState base v

theorem tag_run (entry : SaveEntry initial) (cur : Cursor initial 12 s)
    (ptr : s.regs.rbx = l.plaintext.base)
    (h : Incoming l (byteView s.mem) plaintext offset)
    (split : plaintext.data.toList = tag :: body.data.toList) :
    Replay initial.rip (continuation initial) s (tagTrace initial.rip l offset)
      (tagState initial.rip offset tag s) ∧
    Cursor initial 16 (tagState initial.rip offset tag s) := by
  have off := h.header.2
  have first := (h.unpack split).1
  rw [← byteView_read64] at off
  obtain ⟨a,u⟩ := payloadBase_run entry cur (congrArg (· + 8#64) ptr) off
  have loc : s.regs.rbx + BitVec.ofNat 64 offset + 0#64 =
      inputStart l offset := by rw [ptr,BitVec.add_zero]; rfl
  obtain ⟨c,v⟩ := messageTag_run entry u loc first
  obtain ⟨d,y⟩ := body_run entry v
  exact ⟨(a.append c).append d,y⟩

end Discv5.HandleMessage.X86_64
