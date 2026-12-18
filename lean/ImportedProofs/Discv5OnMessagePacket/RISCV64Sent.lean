import ImportedProofs.Discv5OnMessagePacket.RISCV64Post
import Equal.Discv5SendWhoareyouRISCV64

import ImportedProofs.Discv5OnMessagePacket.RISCV64SendRun
import ImportedProofs.Discv5OnMessagePacket.RISCV64SendHeld
import ImportedProofs.Discv5OnMessagePacket.RISCV64Scans
import ImportedProofs.Discv5OnMessagePacket.RISCV64Children
import ImportedProofs.Discv5OnMessagePacket.RISCV64Projection
import ImportedProofs.Discv5OnMessagePacket.Ingress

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

open OnMessagePacket (SendKeep Retained)
open OnMessagePacket.RISCV64 (AtChild Resume send_back Projection childPC targetChild)
open PacketEncode.RISCV64 (fixedRegs)

theorem Execution.fixed {g : Program} {s : CPU} {m n : RegisterMachine} {actual : Nat}
    {c : Challenge} {plan : Schedule g} {tr : Observation}
    (run : Execution plan s actual c m n tr) (entry : Entry g s m actual c) :
    fixedRegs n = fixedRegs m := by
  obtain ⟨_,_,other,_,_,_,_,fixed,_⟩ := execute_platform entry.native plan
  obtain ⟨rfl,rfl⟩ := run.unique other
  have gp : (n.regs.get? .x3).map id = (m.regs.get? .x3).map id := fixed _ (.inl rfl)
  have tp : (n.regs.get? .x4).map id = (m.regs.get? .x4).map id := fixed _ (.inr rfl)
  exact Prod.ext (by simpa using gp) (by simpa using tp)

theorem packet_sent {base : BitVec 64} {g : Program} {s : CPU} {m : RegisterMachine}
    {l : Layout} {i : OnMessagePacket.Input} {c : Challenge} {j : Nat} {d : SendMessage.Input}
    (valid : l.Valid d) (arch : l.isa = .riscv64) (hj : j < 32)
    (call : AtChild base l (OnMessagePacket.challengeSlot l j).base .send m)
    (data : QueueData l i (ramView g.place m)) (bounds : QueueBounds l i)
    (record : Recorded (ramView g.place m).read8 (OnMessagePacket.challengeSlot l j).base c)
    (target : childPC base (targetChild .send) = g.base)
    (proj : Projection g.place l g.layout m s)
    (unique : ∀ q, Retained l q → ∀ b, Writable s i.capacity b →
      g.layout.backing b = g.place.physical q → q = b)
    (host : PacketHost l g s m i.capacity) :
    Entry g s m i.capacity c ∧
    ∃ t es, Execution (serial g) s i.capacity c m t es ∧ es.length ≤ stepBound ∧
      Restored m t ∧ SystemRegistersAgree m t ∧ Safe g s i.capacity es ∧
      RAMFrame (writablePhysical g.layout s i.capacity) m t ∧
      RAMFrame g.place.ordinary m t ∧
      ReplyResult l i c (ramView g.place m) (ramView g.place t) ∧
      Resume base l (OnMessagePacket.challengeSlot l j).base .send t ∧
      SendKeep l (ramView g.place m) (ramView g.place t) ∧ fixedRegs t = fixedRegs m := by
  obtain ⟨pc,sp,_⟩ := proj.regs call
  have ptr : s.reg 2 = l.sp - 112#64 := by
    rw [sp]
    simp [OnMessagePacket.callSP,OnMessagePacket.saveDepth,Layout.linkBytes,PacketEncode.Frame.linkSize,arch]
  have queue := proj.input.actions valid
  have view := data.preserved valid (proj.input.scratch valid) queue
  have slot := record.transfer ((proj.input.state valid).inside (challenge_slot valid hj).1)
  obtain ⟨entry,t,es,run,limit,abi,sys,safe,frame,ram,result⟩ :=
    packet_send valid arch hj call.args.2.1 view bounds slot proj.native (pc.trans target)
      ptr (by rw [sp]; exact call.aligned) host
  exact ⟨entry,t,es,run,limit,abi,sys,safe,frame,ram,result.initial queue,
    (send_back abi).resume arch call,send_held (g := g) valid sp call.args.2.1 view bounds
      proj.native unique frame,run.fixed entry⟩

end Discv5.SendWhoareyou.RISCV64
