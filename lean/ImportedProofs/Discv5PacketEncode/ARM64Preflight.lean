import ImportedProofs.Discv5PacketEncode.Guarantees
import Proofs.Discv5PacketEncodeARM64Verdict

namespace Discv5.PacketEncode.ARM64

open Arm64

set_option maxRecDepth 36000
set_option maxHeartbeats 3000000

theorem preflight_contract {l : Layout} {i : Input} (valid : l.Valid i)
    {base : Addr} {p : Children} {calls : CallWords} {s : State}
    (rel : Relocations base p calls) (start : Cursor base calls 16 s)
    (flag : s.readReg64 (.gpr 24) = i.flag.toBitVec)
    (data : Preflight s l.recordCount (BitVec.ofNat 64 i.message.size) (BitVec.ofNat 64 l.packet.bytes)) :
    let message := BitVec.ofNat 64 i.message.size
    let capacity := BitVec.ofNat 64 l.packet.bytes
    let t := preflightState base s l.recordCount message capacity
    let result := l.statusChoice i
    Path base calls s (preflightTrace base s l.recordCount message capacity) t ∧
    Cursor base calls (result.select 148 148 43) t ∧
    result.guarantees (t.readReg64 .x0 = 6#64)
      (t.readReg64 .x0 = 1#64) (WriteReady t) ∧
    l.Correct i result := by
  obtain ⟨path,next⟩ := preflight_path rel start data
  have verdict := preflight_verdict base s l.recordCount (BitVec.ofNat 64 i.message.size)
    (BitVec.ofNat 64 l.packet.bytes) data
  refine ⟨path,?_,?_,valid.check⟩
  · rw [Layout.site_correct,← flag]
    exact next
  · rw [Layout.guarantees_correct,← flag]
    exact verdict

end Discv5.PacketEncode.ARM64
