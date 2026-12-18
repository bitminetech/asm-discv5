import Equal.Discv5MessageDecryptX86_64
import ImportedProofs.Discv5OnHandshake.Handoff
import ImportedProofs.Discv5OnHandshake.X86_64OpenEntry

namespace Discv5.MessageDecrypt.X86_64
open X86 Crypto.Baseline Crypto.X86_64
open Crypto.X86_64.Linked (LinkedReplay)
open SendMessage (Layout)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Discv5.OnHandshake (readKey packetList Decoded Encrypted Outcome attempt outcome)

set_option maxRecDepth 38000
set_option maxHeartbeats 3500000

theorem decrypt_handshake (base copy gcm : Val) (copyWord gcmWord : UInt32) (authority : Authority) (s : Cpu)
    {l : Layout} {i : OnHandshake.Input} {d : SendMessage.Input} {k : SessionKeys} {off : Nat} {q : OnHandshake.Pointers}
    (valid : l.Valid d) (arch : l.isa = .x86_64)
    (work : q.work = l.scratch.base) (decoded : Decoded i)
    (data : Encrypted l i off k (byteView s.mem))
    (pc : s.rip = base)
    (live : s.ms = none) (df : s.flags.df = false)
    (sp : s.regs.rsp = l.sp - 64#64)
    (aligned : s.regs.rsp.toNat % 16 = 8)
    (returnOk : canonical (s.mem.readSize .q s.regs.rsp) = true)
    (args : OnHandshake.X86_64.Arguments q s .openMessage)
    (host : HandshakeOpenHost base copy gcm copyWord gcmWord authority s l (packetList i off)) :
    Entry base copy gcm copyWord gcmWord authority s (packetList i off) i.header (readKey k) 1304 ∧
    ∃ out events,
      LinkedReplay (fullFamily base copy gcm copyWord gcmWord) authority s events out ∧
      events.length ≤ openBudget i.packet i.header ∧
      NativeResult s out 1304 (sealed i.packet i.header).size (attempt i k) ∧
      (∀ e ∈ events, CallAccess (parentScope base copy gcm s (packetList i off) 1304)
        (ReportedAccess e.1 e.2.1 e.2.2)) ∧
      (∀ q, ¬(wrapperStack s).Contains q → ¬l.plaintext.Contains q →
        out.mem.read q = s.mem.read q) ∧
      Outcome l i k out.regs.rax (byteView out.mem) := by
  obtain ⟨head,key,source,dest⟩ := OnHandshake.X86_64.decrypt_args work args
  have entry := handshake_open_entry base copy gcm copyWord gcmWord authority s
    valid arch decoded data pc live df sp aligned returnOk head key source dest host
  obtain ⟨events,out,run,result,limit⟩ := native_serial entry
  refine ⟨entry,out,events,run,limit,result,native_access entry run,?_,
    outcome valid decoded result.status ?_⟩
  · intro q outside notMsg
    apply result.outside q outside
    rwa [messageBuffer,dest]
  · intro bytes eq
    have encoded := (result.output bytes eq).2.2
    rw [messageBuffer,dest] at encoded
    exact encoded

end Discv5.MessageDecrypt.X86_64
