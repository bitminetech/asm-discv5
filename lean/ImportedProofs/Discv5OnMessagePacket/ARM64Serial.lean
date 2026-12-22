import Equal.Discv5MessageDecryptARM64
import ImportedProofs.Discv5OnMessagePacket.Handoff
import ImportedProofs.Discv5OnMessagePacket.ARM64OpenEntry
import ImportedProofs.Discv5ENRDecode.ARM64CryptoObservedReplay

namespace Discv5.MessageDecrypt.ARM64
open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.Baseline (CallAccess)
open SendMessage (Layout)
open Discv5.OnMessagePacket (packetList Decoded Encrypted Outcome attempt outcome)

set_option maxRecDepth 38000
set_option maxHeartbeats 3500000

theorem decrypt_packet (base copy gcm : BitVec 64) (calls : CallWords) (s : State)
    {l : Layout} {i : OnMessagePacket.Input} {d : SendMessage.Input} {k off : Nat}
    (valid : l.Valid d) (arch : l.isa = .arm64)
    (hit : OnMessagePacket.session i = some k) (decoded : Decoded i)
    (data : Encrypted l i off s.mem)
    (pc : s.pc = base)
    (live : s.status = .Running)
    (sp : s.sp = l.sp - 96#64)
    (aligned : s.sp.toNat % 16 = 0)
    (returnOk : (s.readReg64 .lr).toNat % 4 = 0)
    (args : OnMessagePacket.ARM64.Arguments l.scratch.base (OnMessagePacket.located l i) s .decrypt)
    (host : OpenHost base copy gcm calls s l k) :
    Entry base copy gcm calls s (packetList i off) i.header (i.readKey k) 1304 ∧
    ∃ out events,
      LinkedExecution (imageAt base copy gcm calls) s events out ∧
      events.length ≤ openBudget i.packet i.header ∧
      ScheduledResult s out 1304 (sealed i.packet i.header).size (attempt i k) ∧
      (∀ e ∈ events, CallAccess (parentScope base copy gcm s 1304 1304)
        (observedAccessEvent e)) ∧
      (∀ q, ¬(wrapperStack s).Contains q → ¬l.plaintext.Contains q →
        out.mem.cells q = s.mem.cells q) ∧
      Outcome l i k (out.readReg64 .x0) out.mem := by
  obtain ⟨head,key,source,dest⟩ := OnMessagePacket.ARM64.decrypt_args hit args
  change s.readReg64 .x3 = _ at dest
  have entry := packet_open_entry base copy gcm calls s
    valid arch hit decoded data pc live sp aligned returnOk head key source dest host
  obtain ⟨out,events,scheduled,limit,result,grants,_⟩ := entry.native_scheduled (idle _) 0
  have run := LinkedSchedule.idle_execution scheduled result.abi.running
  refine ⟨entry,out,events,run,limit,result,grants,?_,outcome valid hit decoded result.status ?_⟩
  · intro q outside notMsg
    apply Discv5.ENRDecode.ARM64.cryptoUnwritten run q
    intro e he wrote
    have exclusive := (grants e he).2.1 q wrote
    revert exclusive
    rintro (stack | msg)
    · exact outside stack
    · apply notMsg
      change (messageBuffer s 1304).Contains q at msg
      rw [messageBuffer,dest] at msg
      exact msg
  · intro bytes eq
    have encoded := (result.output bytes eq).2.2
    rw [messageBuffer,dest] at encoded
    exact encoded

end Discv5.MessageDecrypt.ARM64
