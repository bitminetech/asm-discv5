import Equal.Discv5MessageDecryptARM64
import ImportedProofs.Discv5OnMessagePacket.Handoff
import ImportedProofs.Discv5OnMessagePacket.ARM64OpenEntry
import ImportedProofs.Secp256k1Decompress.ARM64.Frame

import ImportedProofs.Discv5OnMessagePacket.ARM64OpenHeld
import ImportedProofs.Discv5OnMessagePacket.ARM64Children
import ImportedProofs.Discv5OnMessagePacket.ARM64Scans

namespace Discv5.MessageDecrypt.ARM64
open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.Baseline (CallAccess)
open SendMessage (Layout)
open Discv5.OnMessagePacket (packetList Decoded Encrypted Outcome attempt outcome)

open OnMessagePacket (Retained OpenKeep)
open OnMessagePacket.ARM64 (AtChild Resume childPC targetChild sitePC resumeSite decrypt_back)
open PacketEncode.ARM64 (fixedRegs)

set_option maxRecDepth 38000
set_option maxHeartbeats 2500000

theorem packet_open {parent : BitVec 64} (copy gcm : BitVec 64) (calls : CallWords) (s : State)
    {l : Layout} {i : OnMessagePacket.Input} {d : SendMessage.Input} {k off : Nat}
    (call : AtChild parent l (OnMessagePacket.located l i) .decrypt s)
    (valid : l.Valid d) (arch : l.isa = .arm64)
    (hit : OnMessagePacket.session i = some k) (decoded : Decoded i)
    (data : Encrypted l i off s.mem)
    (returnOk : (sitePC parent (resumeSite .decrypt)).toNat % 4 = 0)
    (host : OpenHost (childPC parent (targetChild .decrypt)) copy gcm calls s l k) :
    Entry (childPC parent (targetChild .decrypt)) copy gcm calls s (packetList i off) i.header (i.readKey k) 1304 ∧
    ∃ out events,
      LinkedExecution (imageAt (childPC parent (targetChild .decrypt)) copy gcm calls) s events out ∧
      events.length ≤ openBudget i.packet i.header ∧
      ScheduledResult s out 1304 (sealed i.packet i.header).size (attempt i k) ∧
      (∀ e ∈ events, CallAccess (parentScope (childPC parent (targetChild .decrypt)) copy gcm s 1304 1304)
        (observedAccessEvent e)) ∧
      Outcome l i k (out.readReg64 .x0) out.mem ∧
      Resume parent l (OnMessagePacket.located l i) .decrypt out ∧
      OpenKeep l s.mem out.mem ∧ fixedRegs out = fixedRegs s := by
  obtain ⟨entry,out,events,run,limit,result,safe,frame,answer⟩ :=
    decrypt_packet _ copy gcm calls s valid arch hit decoded data call.pc
      call.live (call.ptr arch) (by rw [call.sp]; exact call.aligned)
      (by rw [call.link]; exact returnOk) call.args.2.1 host
  refine ⟨entry,out,events,run,limit,result,safe,answer,(decrypt_back result.abi).resume arch call,
    open_held valid call.sp frame,?_⟩
  have fx := result.platform
  exact Prod.ext fx.vectors (Prod.ext fx.fpsr (Prod.ext fx.threadPointer (fx.regs 18 rfl)))

end Discv5.MessageDecrypt.ARM64
