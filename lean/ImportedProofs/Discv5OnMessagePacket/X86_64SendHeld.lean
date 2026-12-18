import ImportedProofs.Discv5OnMessagePacket.X86_64SendRun
import ImportedProofs.Discv5OnMessagePacket.SendKeep

namespace Discv5.SendWhoareyou.X86_64

open X86 Crypto.Baseline Crypto.X86_64 Crypto.AES128CTR.X86_64
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Poly1305.X86_64 (Readable Writable)

open OnMessagePacket (Recorded QueueData QueueBounds stack_slice challenge_slot workArea work_area
  queue_shape field_alignment)
open OnMessagePacket.X86_64 (Arguments reply_args reply_loan)
open SendMessage (Layout disjoint_flip)

set_option maxRecDepth 32000
set_option maxHeartbeats 2200000

open OnMessagePacket (Posted ReplyResult replyBody replyCount enqueue enqueue_eq record_shape)

open OnMessagePacket (callSP retained_outside Retained SendKeep send_keep reply_fits)

theorem send_held {s t : Cpu}
    {l : Layout} {i : OnMessagePacket.Input} {j : Nat} {d : SendMessage.Input}
    (valid : l.Valid d) (ptr : s.regs.rsp = callSP l)
    (args : Arguments l.scratch.base (OnMessagePacket.challengeSlot l j).base s .send)
    (data : QueueData l i (byteView s.mem)) (bounds : QueueBounds l i)
    {program : Program}
    (frame : ∀ q, ¬(program.scope s i.capacity).exclusive q → t.mem.read q = s.mem.read q) :
    SendKeep l (byteView s.mem) (byteView t.mem) := by
  obtain ⟨work,_⟩ := reply_args (.inr rfl) args
  have addr : Action.X86_64.buffer s = l.actions.base := by
    rw [Action.X86_64.buffer,Action.X86_64.scratchField,work,Crypto.X86_64.byteView_read64]
    exact data.address
  have queue : SendNative.queueRegion s i.capacity = l.actions := by
    rw [SendNative.queueRegion,addr,queue_shape bounds]
  have ctx : SendMessage.Within (scratchRegion s) l.scratch := by
    rw [scratchRegion,work]
    exact work_area valid
  apply send_keep valid
  intro q keep workOut queueOut
  have below : ¬(privateStack s).Contains q :=
    retained_outside valid (depth := 1488) (by decide) ptr keep
  have free : ¬(scratchRegion s).Contains q := fun hit => workOut (ctx.2 _ hit)
  apply frame q
  rintro (st|workHit|out)
  · exact below st
  · exact free workHit
  · rw [queue] at out
    exact queueOut out

end Discv5.SendWhoareyou.X86_64
