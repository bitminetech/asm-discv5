import ImportedProofs.Discv5OnMessagePacket.ARM64SendEntry
import ImportedProofs.Discv5OnMessagePacket.Posted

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

theorem reply_result {s t : State}
    {l : Layout} {i : OnMessagePacket.Input} {c : Challenge} {j : Nat} {d : SendMessage.Input}
    (valid : l.Valid d)
    (args : Arguments l.scratch.base (OnMessagePacket.challengeSlot l j).base s .send)
    (data : QueueData l i s.mem)
    (cap : Action.ARM64.capacity s = i.capacity) (used : Action.ARM64.used s = i.used)
    (stackIn : SendMessage.Within (stack s) l.stack)
    (result : Result s t c) :
    ReplyResult l i c s.mem t.mem := by
  obtain ⟨work,_⟩ := reply_args (.inr rfl) args
  have addr : Action.ARM64.buffer s = l.actions.base := by
    rw [Action.ARM64.buffer,Action.ARM64.scratchField,work]
    exact data.address
  have body : actionRecord s = ⟨(replyBody l i).base,120⟩ := by
    rw [actionRecord,Action.ARM64.output,addr,used]; rfl
  have count : actionCount s = ⟨(replyCount l).base,8⟩ := by
    rw [actionCount,Action.ARM64.countField,addr]; rfl
  have outside : ∀ q, l.actions.Contains q → OutsideLocals s q := by
    intro q h
    have st : SendMessage.Within (stack s) l.stack := stackIn
    have ctx : SendMessage.Within (scratch s) l.scratch := by
      rw [scratch,work]; exact work_area valid
    exact ⟨fun x => valid.stackActions q ⟨st.2 _ x,h⟩,
      fun x => valid.scratchActions q ⟨ctx.2 _ x,h⟩⟩
  unfold Result at result
  rw [cap,used,enqueue_eq] at result
  unfold ReplyResult
  cases hit : enqueue i c with
  | none =>
    rw [hit] at result
    refine ⟨valid.actions.1,fun q h => ?_⟩
    simp only [Memory.read8,result q (outside q h)]
  | some r =>
    rw [hit] at result
    obtain ⟨⟨num,head,ep,len,payload,zero⟩,other⟩ := result
    rw [body] at head ep len payload zero
    rw [count] at num
    rw [body,count] at other
    rw [(record_shape hit).2.2.2.1] at zero
    refine ⟨⟨num,head,ep,len,payload,zero⟩,?_⟩
    intro q h b a
    simp only [Memory.read8,other q (outside q h) b a]

end Discv5.SendWhoareyou.ARM64
