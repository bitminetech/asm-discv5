import ImportedProofs.Discv5OnMessagePacket.RISCV64Post
import Equal.Discv5SendWhoareyouRISCV64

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

open OnMessagePacket (ReplyResult)
open PacketEncode.RISCV64 (ramView)

theorem packet_send {g : Program} {s : CPU} {m : RegisterMachine}
    {l : Layout} {i : OnMessagePacket.Input} {c : Challenge} {j : Nat} {d : SendMessage.Input}
    (valid : l.Valid d) (arch : l.isa = .riscv64) (hj : j < 32)
    (args : Arguments l.scratch.base (OnMessagePacket.challengeSlot l j).base m .send)
    (data : QueueData l i s.mem) (bounds : QueueBounds l i)
    (record : Recorded s.mem.read8 (OnMessagePacket.challengeSlot l j).base c)
    (native : VirtualState g.layout m s) (pc : s.pc = g.base)
    (ptr : (s.reg 2) = l.sp - 112#64) (aligned : (s.reg 2).toNat % 16 = 0)
    (host : PacketHost l g s m i.capacity) :
    Entry g s m i.capacity c ∧
    ∃ t es, Execution (serial g) s i.capacity c m t es ∧ es.length ≤ stepBound ∧
      Restored m t ∧ SystemRegistersAgree m t ∧ Safe g s i.capacity es ∧
      RAMFrame (writablePhysical g.layout s i.capacity) m t ∧
      RAMFrame g.place.ordinary m t ∧
      ReplyResult l i c s.mem (ramView g.place t) := by
  obtain ⟨entry,_,used⟩ := packet_entry valid arch hj args data bounds record native pc ptr aligned host
  obtain ⟨t,es,run,limit,_⟩ :=
    RISCV64.discv5_send_whoareyou.equal.termination g s m i.capacity c (serial g) entry
  have result := RISCV64.discv5_send_whoareyou.equal.reference.2.2.2
    g s m i.capacity c (serial g) t es entry run
  obtain ⟨abi,sys⟩ := RISCV64.discv5_send_whoareyou.equal.abi
    g s m i.capacity c (serial g) t es entry run
  have frame := RISCV64.discv5_send_whoareyou.equal.memorySafety.2 g s m i.capacity c t es entry run
  obtain ⟨safe,_,ram⟩ := RISCV64.discv5_send_whoareyou.equal.memorySafety.1
    g s m i.capacity c (serial g) t es entry run
  exact ⟨entry,t,es,run,limit,abi,sys,safe,frame,ram,
    reply_result valid args data bounds native used result⟩

end Discv5.SendWhoareyou.RISCV64
