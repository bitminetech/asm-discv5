import ImportedProofs.Discv5OnMessagePacket.X86_64Post
import Equal.Discv5SendWhoareyouX86_64

import ImportedProofs.Discv5OnMessagePacket.X86_64SendRun
import ImportedProofs.Discv5OnMessagePacket.X86_64SendHeld
import ImportedProofs.Discv5OnMessagePacket.X86_64Scans
import ImportedProofs.Discv5OnMessagePacket.X86_64Children
import ImportedProofs.Discv5OnMessagePacket.X86_64SendFixed
import ImportedProofs.Discv5OnMessagePacket.Ingress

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

open OnMessagePacket (ReplyResult)


open OnMessagePacket (SendKeep Retained)
open OnMessagePacket.X86_64 (AtChild Resume send_back childPC targetChild)
open PacketEncode.X86_64 (fixedRegs)

theorem packet_sent {base : BitVec 64} {program : Program} {a : Authority} {s : Cpu}
    {l : Layout} {i : OnMessagePacket.Input} {c : Challenge} {j : Nat} {d : SendMessage.Input}
    (valid : l.Valid d) (arch : l.isa = .x86_64) (hj : j < 32)
    (call : AtChild base l (OnMessagePacket.challengeSlot l j).base .send s)
    (data : QueueData l i (byteView s.mem)) (bounds : QueueBounds l i)
    (record : Recorded (byteView s.mem).read8 (OnMessagePacket.challengeSlot l j).base c)
    (target : childPC base (targetChild .send) = program.base)
    (links : LinkedTexts program)
    (host : PacketHost l program a s i.capacity) :
    Entry program a i.capacity s c ∧
    ∃ t es, Serial program i.capacity s t es ∧ es.length ≤ bound ∧ Returned s t ∧
      (∀ e ∈ es, CallAccess (program.scope s i.capacity) e.accesses) ∧
      (∀ q, ¬(program.scope s i.capacity).exclusive q → t.mem.read q = s.mem.read q) ∧
      ReplyResult l i c (byteView s.mem) (byteView t.mem) ∧
      Resume base l (OnMessagePacket.challengeSlot l j).base .send t ∧
      SendKeep l (byteView s.mem) (byteView t.mem) ∧ fixedRegs t = fixedRegs s := by
  obtain ⟨entry,t,es,run,limit,abi,safe,frame,result⟩ :=
    packet_send valid arch hj call.args.2.1 data bounds record (call.pc.trans target) call.live call.forward (call.ptr arch)
      (by rw [call.sp]; exact call.aligned) links host
  exact ⟨entry,t,es,run,limit,abi,safe,frame,result,
    (send_back abi).resume arch call,send_held (t := t) (program := program) valid call.sp
      call.args.2.1 data bounds frame,run.1.fixed⟩

end Discv5.SendWhoareyou.X86_64
