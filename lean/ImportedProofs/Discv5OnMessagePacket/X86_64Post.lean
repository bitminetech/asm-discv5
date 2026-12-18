import ImportedProofs.Discv5OnMessagePacket.X86_64SendEntry
import ImportedProofs.Discv5OnMessagePacket.Posted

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

theorem reply_result {s t : Cpu}
    {l : Layout} {i : OnMessagePacket.Input} {c : Challenge} {j : Nat} {d : SendMessage.Input}
    (valid : l.Valid d)
    (args : Arguments l.scratch.base (OnMessagePacket.challengeSlot l j).base s .send)
    (data : QueueData l i (byteView s.mem)) (bounds : QueueBounds l i)
    (cap : Action.X86_64.capacity s = i.capacity) (used : Action.X86_64.used s = i.used)
    (result : publication s t c) :
    ReplyResult l i c (byteView s.mem) (byteView t.mem) := by
  obtain ⟨work,_⟩ := reply_args (.inr rfl) args
  have addr : Action.X86_64.buffer s = l.actions.base := by
    rw [Action.X86_64.buffer,Action.X86_64.scratchField,work,Crypto.X86_64.byteView_read64]
    exact data.address
  have queue : SendNative.queueRegion s i.capacity = l.actions := by
    rw [SendNative.queueRegion,addr,queue_shape bounds]
  unfold publication at result
  rw [cap,used,enqueue_eq,queue] at result
  unfold ReplyResult
  cases hit : enqueue i c with
  | none =>
    rw [hit] at result
    exact ⟨valid.actions.1,result⟩
  | some r =>
    rw [hit] at result
    obtain ⟨num,head,ep,len,payload,zero,other⟩ := result
    have offset := (record_shape hit).1
    rw [offset] at head ep len payload zero other
    rw [byteView_read64] at num len
    exact ⟨⟨num,head,ep,len,payload,zero⟩,other⟩

end Discv5.SendWhoareyou.X86_64
