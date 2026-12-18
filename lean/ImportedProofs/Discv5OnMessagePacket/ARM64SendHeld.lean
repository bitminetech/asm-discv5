import ImportedProofs.Discv5OnMessagePacket.ARM64SendRun
import ImportedProofs.Discv5OnMessagePacket.SendKeep

namespace Discv5.SendWhoareyou.ARM64

open Arm64
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (InstructionObservation runDecoded codeLoaded_iff loaded_fetch_of_fetch fetchMem_some_canExec)
open Crypto.AES128CTR.ARM64 (CtrRoutine CtrLiteralsLoaded CtrCodeLoaded literalProgram)
open Crypto.Poly1305.ARM64 (Replay)
open Discv5.Copy.ARM64 (Within)
open Discv5.Reseed.ARM64 (codeLoaded_through_cells)

open OnMessagePacket (Recorded QueueData QueueBounds stack_slice challenge_slot workArea work_area
  queue_shape field_alignment)
open OnMessagePacket.ARM64 (Arguments reply_args reply_loan)
open SendMessage (Layout disjoint_flip)

set_option maxRecDepth 32000
set_option maxHeartbeats 2200000

open OnMessagePacket (Posted ReplyResult replyBody replyCount enqueue enqueue_eq record_shape)

open OnMessagePacket (callSP retained_outside Retained SendKeep send_keep reply_fits)

theorem send_held {s t : State}
    {l : Layout} {i : OnMessagePacket.Input} {c : Challenge} {j : Nat} {d : SendMessage.Input}
    (valid : l.Valid d) (ptr : s.sp = callSP l)
    (args : Arguments l.scratch.base (OnMessagePacket.challengeSlot l j).base s .send)
    (data : QueueData l i s.mem) (bounds : QueueBounds l i)
    (cap : Action.ARM64.capacity s = i.capacity) (used : Action.ARM64.used s = i.used)
    (frame : disclosureFrame s t c) :
    SendKeep l s.mem t.mem := by
  obtain ⟨work,_⟩ := reply_args (.inr rfl) args
  have addr : Action.ARM64.buffer s = l.actions.base := by
    rw [Action.ARM64.buffer,Action.ARM64.scratchField,work]
    exact data.address
  have body : actionRecord s = ⟨(replyBody l i).base,120⟩ := by
    rw [actionRecord,Action.ARM64.output,addr,used]; rfl
  have count : actionCount s = ⟨(replyCount l).base,8⟩ := by
    rw [actionCount,Action.ARM64.countField,addr]; rfl
  have ctx : SendMessage.Within (scratch s) l.scratch := by
    rw [scratch,work]
    exact work_area valid
  apply send_keep valid
  intro q keep workOut queueOut
  have below : ¬(stack s).Contains q :=
    retained_outside valid (depth := 1520) (by decide) ptr keep
  have free : ¬(scratch s).Contains q := fun hit => workOut (ctx.2 _ hit)
  apply Crypto.ARM64.Imported.read8_of_cell
  apply frame q ⟨below,free⟩
  intro r hit
  rw [cap,used,enqueue_eq] at hit
  obtain ⟨bodyIn,countIn,_⟩ := reply_fits valid bounds hit
  rw [body,count]
  exact ⟨fun h => queueOut (bodyIn.2 q h),fun h => queueOut (countIn.2 q h)⟩

end Discv5.SendWhoareyou.ARM64
