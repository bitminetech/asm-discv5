import ImportedProofs.Discv5OnMessagePacket.RISCV64SendEntry
import ImportedProofs.Discv5OnMessagePacket.Posted
import ImportedProofs.Discv5PacketEncode.RISCV64Span

namespace Discv5.SendWhoareyou.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Keccak256 (byteLength)
open Crypto.ChaCha20 (atByte)
open Discv5.Reseed.RISCV64
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.SendPacket.RISCV64 (Transcript TextLoan)
open Crypto.AES128CTR.RISCV64 (wrapperSuccessEvents)
open Discv5.Baseline (Region)

open OnMessagePacket (Recorded QueueData QueueBounds stack_slice challenge_slot workArea work_area
  queue_shape field_alignment)
open OnMessagePacket.RISCV64 (Arguments reply_args reply_loan)
open SendMessage (Layout disjoint_flip)

set_option maxRecDepth 32000
set_option maxHeartbeats 2200000

open OnMessagePacket (Posted ReplyResult replyBody replyCount enqueue enqueue_eq record_shape)
open PacketEncode.RISCV64 (ramView view_word)

theorem reply_result {s : CPU} {m t : RegisterMachine} {g : Program}
    {l : Layout} {i : OnMessagePacket.Input} {c : Challenge} {j : Nat} {d : SendMessage.Input}
    (valid : l.Valid d)
    (args : Arguments l.scratch.base (OnMessagePacket.challengeSlot l j).base m .send)
    (data : QueueData l i s.mem) (bounds : QueueBounds l i)
    (native : VirtualState g.layout m s)
    (used : queueUsed s = i.used)
    (result : QueueResult g.place s i.capacity c t) :
    ReplyResult l i c s.mem (ramView g.place t) := by
  obtain ⟨work,_⟩ := reply_args (.inr rfl) args native
  change s.reg 10#5 = l.scratch.base at work
  have addr : queuePointer s = l.actions.base := by
    rw [queuePointer,work]
    exact data.address
  have queue : ∀ q, l.actions.Contains q → (queueRegion s i.capacity).Contains q := by
    rw [queueRegion,addr,← bounds.size]
    exact fun _ h => h
  have body : (queueRecord s).base = (replyBody l i).base := by
    rw [queueRecord,addr,used]; rfl
  have count : (queueCount s).base = (replyCount l).base := by rw [queueCount,addr]; rfl
  unfold QueueResult at result
  rw [used,enqueue_eq] at result
  unfold ReplyResult
  cases hit : enqueue i c with
  | none =>
    rw [hit] at result
    exact ⟨valid.actions.1,fun q h => result q (queue q h)⟩
  | some r =>
    rw [hit] at result
    obtain ⟨⟨num,head,ep,len,payload,zero⟩,other⟩ := result
    rw [count,← view_word] at num
    rw [body,← view_word] at len
    rw [body] at head ep payload zero
    refine ⟨⟨num,head,?_,len,?_,zero⟩,?_⟩
    · intro k
      rw [BitVec.ofNat_add,← BitVec.add_assoc]
      exact ep k
    · intro k hk
      rw [BitVec.ofNat_add,← BitVec.add_assoc]
      exact payload k hk
    · intro q h b a
      apply other q (queue q h)
      · rw [queueRecord,addr,used]; exact b
      · rw [queueCount,addr]; exact a

end Discv5.SendWhoareyou.RISCV64
