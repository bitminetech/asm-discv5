import Equal.Discv5MessageDecryptARM64
import ImportedProofs.Discv5OnHandshake.Handoff
import ImportedProofs.Discv5OnHandshake.ARM64OpenEntry
import ImportedProofs.Discv5ENRDecode.ARM64CryptoObservedReplay

namespace Discv5.MessageDecrypt.ARM64
open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.Baseline (CallAccess)
open SendMessage (Layout)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Discv5.OnHandshake (readKey packetList Decoded Encrypted Outcome attempt outcome)

set_option maxRecDepth 38000
set_option maxHeartbeats 3500000

theorem decrypt_handshake (base copy gcm : BitVec 64) (calls : CallWords) (s : State)
    {l : Layout} {i : OnHandshake.Input} {d : SendMessage.Input} {k : SessionKeys} {off : Nat} {q : OnHandshake.Pointers}
    (valid : l.Valid d) (arch : l.isa = .arm64)
    (work : q.work = l.scratch.base) (decoded : Decoded i)
    (data : Encrypted l i off k s.mem)
    (pc : s.pc = base)
    (live : s.status = .Running)
    (sp : s.sp = l.sp - 96#64)
    (aligned : s.sp.toNat % 16 = 0)
    (returnOk : (s.readReg64 .lr).toNat % 4 = 0)
    (args : OnHandshake.ARM64.Arguments q s .openMessage)
    (host : HandshakeOpenHost base copy gcm calls s l) :
    Entry base copy gcm calls s (packetList i off) i.header (readKey k) 1304 ∧
    ∃ out events,
      LinkedExecution (imageAt base copy gcm calls) s events out ∧
      events.length ≤ openBudget i.packet i.header ∧
      ScheduledResult s out 1304 (sealed i.packet i.header).size (attempt i k) ∧
      (∀ e ∈ events, CallAccess (parentScope base copy gcm s 1304 1304)
        (observedAccessEvent e)) ∧
      (∀ q, ¬(wrapperStack s).Contains q → ¬l.plaintext.Contains q →
        out.mem.cells q = s.mem.cells q) ∧
      Outcome l i k (out.readReg64 .x0) out.mem := by
  obtain ⟨head,key,source,dest⟩ := OnHandshake.ARM64.decrypt_args work args
  change s.readReg64 .x3 = _ at dest
  have entry := handshake_open_entry base copy gcm calls s
    valid arch decoded data pc live sp aligned returnOk head key source dest host
  obtain ⟨out,events,scheduled,limit,result,grants,_⟩ := entry.native_scheduled (idle _) 0
  have run := LinkedSchedule.idle_execution scheduled result.abi.running
  refine ⟨entry,out,events,run,limit,result,grants,?_,outcome valid decoded result.status ?_⟩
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
