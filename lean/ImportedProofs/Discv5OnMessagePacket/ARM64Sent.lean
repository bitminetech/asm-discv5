import ImportedProofs.Discv5OnMessagePacket.ARM64Post
import Equal.Discv5SendWhoareyouARM64

import ImportedProofs.Discv5OnMessagePacket.ARM64SendRun
import ImportedProofs.Discv5OnMessagePacket.ARM64SendHeld
import ImportedProofs.Discv5OnMessagePacket.ARM64Scans
import ImportedProofs.Discv5OnMessagePacket.ARM64Children
import ImportedProofs.Discv5OnMessagePacket.Ingress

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

open OnMessagePacket (ReplyResult)
open Crypto.Baseline Crypto.ARM64.Imported Crypto.AES128CTR.ARM64

open OnMessagePacket (SendKeep Retained)
open OnMessagePacket.ARM64 (AtChild Resume send_back childPC targetChild)
open PacketEncode.ARM64 (fixedRegs)

theorem packet_sent {base : BitVec 64} {s : State} {copy ctr send : Address} {calls : CallWords}
    {l : Layout} {i : OnMessagePacket.Input} {c : Challenge} {j : Nat} {d : SendMessage.Input}
    (valid : l.Valid d) (arch : l.isa = .arm64) (hj : j < 32)
    (call : AtChild base l (OnMessagePacket.challengeSlot l j).base .send s)
    (data : QueueData l i s.mem) (bounds : QueueBounds l i)
    (record : Recorded s.mem.read8 (OnMessagePacket.challengeSlot l j).base c)
    (host : PacketHost l s copy ctr send calls) :
    Entry s copy ctr send calls c i.capacity ∧
    ∃ t es, Serial s t copy ctr send calls es ∧ es.length ≤ stepBound ∧
      SavedABI s t ∧ RegisterFrame platformReserved s t ∧
      (∀ q, t.mem.perm q = s.mem.perm q) ∧
      (∀ (env : BorrowEnvironment (scope s copy ctr send calls) (fun _ => True)) out events,
        Interleaved (LinkedImages s copy ctr send calls) env 0 s events out →
        ∀ event ∈ events, CallAccess (scope s copy ctr send calls) (observedAccessEvent event)) ∧
      disclosureFrame s t c ∧ ReplyResult l i c s.mem t.mem ∧
      Resume base l (OnMessagePacket.challengeSlot l j).base .send t ∧
      SendKeep l s.mem t.mem ∧ fixedRegs t = fixedRegs s := by
  obtain ⟨_,cap,used⟩ := packet_entry valid arch hj call.args.2.1 data bounds record call.live (call.ptr arch)
      (by rw [call.sp]; exact call.aligned) host
  obtain ⟨entry,t,es,run,limit,abi,regs,perm,safe,frame,result⟩ :=
    packet_send valid arch hj call.args.2.1 data bounds record call.live (call.ptr arch)
      (by rw [call.sp]; exact call.aligned) host
  exact ⟨entry,t,es,run,limit,abi,regs,perm,safe,frame,result,
    (send_back abi).resume arch call,send_held valid call.sp call.args.2.1 data bounds cap used frame,
    Prod.ext regs.vectors (Prod.ext regs.fpsr (Prod.ext regs.threadPointer (regs.regs 18 rfl)))⟩

end Discv5.SendWhoareyou.ARM64
