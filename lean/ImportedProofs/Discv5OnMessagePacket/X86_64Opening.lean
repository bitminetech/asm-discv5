import Equal.Discv5MessageDecryptX86_64
import ImportedProofs.Discv5OnMessagePacket.Handoff
import ImportedProofs.Discv5OnMessagePacket.X86_64OpenEntry

import ImportedProofs.Discv5OnMessagePacket.X86_64OpenHeld
import ImportedProofs.Discv5OnMessagePacket.X86_64Children
import ImportedProofs.Discv5OnMessagePacket.X86_64Scans

namespace Discv5.MessageDecrypt.X86_64
open X86 Crypto.Baseline Crypto.X86_64
open Crypto.X86_64.Linked (LinkedReplay)
open SendMessage (Layout)
open Discv5.OnMessagePacket (packetList Decoded Encrypted Outcome attempt outcome)

open OnMessagePacket (Retained OpenKeep)
open OnMessagePacket.X86_64 (AtChild Resume childPC targetChild sitePC resumeSite decrypt_back)
open PacketEncode.X86_64 (fixedRegs)

set_option maxRecDepth 38000
set_option maxHeartbeats 2500000

theorem packet_open {parent : BitVec 64} (copy gcm : Val) (copyWord gcmWord : UInt32) (authority : Authority) (s : Cpu)
    {l : Layout} {i : OnMessagePacket.Input} {d : SendMessage.Input} {k off : Nat}
    (call : AtChild parent l (OnMessagePacket.located l i) .decrypt s)
    (valid : l.Valid d) (arch : l.isa = .x86_64)
    (hit : OnMessagePacket.session i = some k) (decoded : Decoded i)
    (data : Encrypted l i off (byteView s.mem))
    (returnOk : canonical (sitePC parent (resumeSite .decrypt)) = true)
    (host : OpenHost (childPC parent (targetChild .decrypt)) copy gcm copyWord gcmWord authority s l k (packetList i off)) :
    Entry (childPC parent (targetChild .decrypt)) copy gcm copyWord gcmWord authority s (packetList i off) i.header (i.readKey k) 1304 ∧
    ∃ out events,
      LinkedReplay (fullFamily (childPC parent (targetChild .decrypt)) copy gcm copyWord gcmWord) authority s events out ∧
      events.length ≤ openBudget i.packet i.header ∧
      NativeResult s out 1304 (sealed i.packet i.header).size (attempt i k) ∧
      (∀ e ∈ events, CallAccess (parentScope (childPC parent (targetChild .decrypt)) copy gcm s (packetList i off) 1304)
        (ReportedAccess e.1 e.2.1 e.2.2)) ∧
      Outcome l i k out.regs.rax (byteView out.mem) ∧
      Resume parent l (OnMessagePacket.located l i) .decrypt out ∧
      OpenKeep l (byteView s.mem) (byteView out.mem) ∧ fixedRegs out = fixedRegs s := by
  obtain ⟨entry,out,events,run,limit,result,safe,frame,answer⟩ :=
    decrypt_packet _ copy gcm copyWord gcmWord authority s valid arch hit decoded data call.pc
      call.live call.forward (call.ptr arch) (by rw [call.sp]; exact call.aligned)
      (by change canonical (Discv5.NodeAdd.X86_64.continuation s) = true; rw [call.link]; exact returnOk) call.args.2.1 host
  refine ⟨entry,out,events,run,limit,result,safe,answer,(decrypt_back result.abi).resume arch call,
    open_held valid call.sp frame,?_⟩
  exact result.platform

end Discv5.MessageDecrypt.X86_64
