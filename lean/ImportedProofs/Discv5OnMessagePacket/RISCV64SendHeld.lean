import ImportedProofs.Discv5OnMessagePacket.RISCV64SendRun
import ImportedProofs.Discv5OnMessagePacket.SendKeep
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

open OnMessagePacket (callSP retained_outside Retained SendKeep send_keep reply_fits)

theorem send_held {s : CPU} {m t : RegisterMachine} {g : Program}
    {l : Layout} {i : OnMessagePacket.Input} {j : Nat} {d : SendMessage.Input}
    (valid : l.Valid d) (ptr : (s.reg 2) = callSP l)
    (args : Arguments l.scratch.base (OnMessagePacket.challengeSlot l j).base m .send)
    (data : QueueData l i s.mem) (bounds : QueueBounds l i)
    (native : VirtualState g.layout m s)
    (unique : ∀ q, Retained l q → ∀ b, Writable s i.capacity b →
      g.layout.backing b = g.place.physical q → q = b)
    (frame : RAMFrame (writablePhysical g.layout s i.capacity) m t) :
    SendKeep l (ramView g.place m) (ramView g.place t) := by
  obtain ⟨work,_⟩ := reply_args (.inr rfl) args native
  change s.reg 10#5 = l.scratch.base at work
  have addr : queuePointer s = l.actions.base := by
    rw [queuePointer,work]
    exact data.address
  have ctx : ∀ q, (scratch s).Contains q → l.scratch.Contains q := by
    rw [scratch,work]
    exact (work_area valid).2
  apply send_keep valid
  intro q keep workOut queueOut
  have below : ¬(privateStack s).Contains q :=
    retained_outside valid (depth := 1600) (by decide) ptr keep
  have free : ¬(scratch s).Contains q := fun hit => workOut (ctx _ hit)
  have out : ¬Writable s i.capacity q := by
    rintro (workHit|st|queue)
    · exact free workHit
    · exact below st
    · rw [queueRegion,addr,← bounds.size] at queue
      exact queueOut queue
  have safe : ¬writablePhysical g.layout s i.capacity (g.place.physical q) := by
    rintro ⟨a,h,eq⟩
    exact out ((unique q keep a h eq).symm ▸ h)
  exact congrArg (fun z => Option.getD z 0) (frame _ safe)

end Discv5.SendWhoareyou.RISCV64
