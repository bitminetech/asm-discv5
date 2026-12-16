import ImportedProofs.Discv5PacketEncode.Guarantees
import Proofs.Discv5PacketEncodeX86_64Verdict

namespace Discv5.PacketEncode.X86_64

open X86

set_option maxRecDepth 36000
set_option maxHeartbeats 3000000

theorem preflight_contract {l : Layout} {i : Input} (valid : l.Valid i)
    {base : Val} {p : Children} {calls : CallWords} {s : Cpu}
    (rel : Relocations base p calls) (start : Cursor base calls 14 s)
    (flag : s.regs.r15 = i.flag.toBitVec)
    (data : Preflight base s l.recordCount (BitVec.ofNat 64 i.message.size) (BitVec.ofNat 64 l.packet.bytes)) :
    let message := BitVec.ofNat 64 i.message.size
    let capacity := BitVec.ofNat 64 l.packet.bytes
    let t := preflightState base s l.recordCount message capacity
    let result := l.statusChoice i
    Path base s (preflightTrace base s l.recordCount message capacity) t ∧
    Cursor base calls (result.select 146 147 41) t ∧
    result.guarantees (t.rip = sitePC base 146)
      (t.regs.rax = 1#64) (WriteReady t) ∧
    l.Correct i result := by
  obtain ⟨path,next⟩ := preflight_path rel start data
  have verdict := preflight_verdict base s l.recordCount (BitVec.ofNat 64 i.message.size)
    (BitVec.ofNat 64 l.packet.bytes) data next.pc
  refine ⟨path,?_,?_,valid.check⟩
  · rw [Layout.site_correct,← flag]
    exact next
  · rw [Layout.guarantees_correct,← flag]
    exact verdict

end Discv5.PacketEncode.X86_64
