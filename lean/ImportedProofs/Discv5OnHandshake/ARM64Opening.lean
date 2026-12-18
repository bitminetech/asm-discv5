import ImportedProofs.Discv5OnHandshake.ARM64Back
import ImportedProofs.Discv5OnMessagePacket.ARM64OpenHeld
import ImportedProofs.Discv5PacketEncode.ARM64Platform

namespace Discv5.MessageDecrypt.ARM64
open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.Baseline (CallAccess)
open SendMessage (Layout)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Discv5.OnHandshake (readKey packetList Decoded Encrypted Outcome attempt outcome)

open OnMessagePacket (Retained OpenKeep)
open OnHandshake.ARM64 (AtChild Resume childPC targetChild sitePC resumeSite decrypt_back)
open PacketEncode.ARM64 (fixedRegs)

set_option maxRecDepth 38000
set_option maxHeartbeats 2500000

theorem handshake_open {parent : BitVec 64} (copy gcm : BitVec 64) (calls : CallWords) (s : State)
    {l : Layout} {i : OnHandshake.Input} {d : SendMessage.Input} {k : SessionKeys} {off : Nat} {q : OnHandshake.Pointers}
    (call : AtChild parent l q .openMessage s)
    (valid : l.Valid d) (arch : l.isa = .arm64)
    (work : q.work = l.scratch.base) (decoded : Decoded i)
    (data : Encrypted l i off k s.mem)
    (returnOk : (sitePC parent (resumeSite .openMessage)).toNat % 4 = 0)
    (host : HandshakeOpenHost (childPC parent (targetChild .openMessage)) copy gcm calls s l) :
    Entry (childPC parent (targetChild .openMessage)) copy gcm calls s (packetList i off) i.header (readKey k) 1304 ∧
    ∃ out events,
      LinkedExecution (imageAt (childPC parent (targetChild .openMessage)) copy gcm calls) s events out ∧
      events.length ≤ openBudget i.packet i.header ∧
      ScheduledResult s out 1304 (sealed i.packet i.header).size (attempt i k) ∧
      (∀ e ∈ events, CallAccess (parentScope (childPC parent (targetChild .openMessage)) copy gcm s 1304 1304)
        (observedAccessEvent e)) ∧
      Outcome l i k (out.readReg64 .x0) out.mem ∧
      Resume parent l q .openMessage out ∧
      OpenKeep l s.mem out.mem ∧ fixedRegs out = fixedRegs s := by
  obtain ⟨entry,out,events,run,limit,result,safe,frame,answer⟩ :=
    decrypt_handshake _ copy gcm calls s valid arch work decoded data call.pc
      call.live (call.ptr arch) (by rw [call.sp]; exact call.aligned)
      (by rw [call.link]; exact returnOk) call.args.2 host
  refine ⟨entry,out,events,run,limit,result,safe,answer,(decrypt_back result.abi).resume arch call,
    open_held valid call.sp frame,?_⟩
  have fx := result.platform
  exact Prod.ext fx.vectors (Prod.ext fx.fpsr (Prod.ext fx.threadPointer (fx.regs 18 rfl)))

end Discv5.MessageDecrypt.ARM64
