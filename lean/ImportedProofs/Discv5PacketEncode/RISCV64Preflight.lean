import ImportedProofs.Discv5PacketEncode.Guarantees
import Proofs.Discv5PacketEncodeRISCV64Verdict

namespace Discv5.PacketEncode.RISCV64

open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.Baseline (Address)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)

set_option maxRecDepth 36000
set_option maxHeartbeats 3000000

theorem preflight_contract {l : Layout} {i : Input} (valid : l.Valid i)
    {linked : LinkedImage} {base stop : Address} {p : Placement} {s : Machine}
    (region : RouteReady linked p s base stop)
    (pc : s.regs.get? .PC = some (sitePC linked base 23))
    (data : Preflight p s l.head l.message.base l.packet.base i.flag.toBitVec l.recordCount
      (BitVec.ofNat 64 i.message.size) (BitVec.ofNat 64 l.packet.bytes)) :
    let message := BitVec.ofNat 64 i.message.size
    let capacity := BitVec.ofNat 64 l.packet.bytes
    let t := preflightState linked base s i.flag.toBitVec l.recordCount message capacity
    let result := l.statusChoice i
    BodyReplay linked base stop s (preflightTrace linked base s i.flag.toBitVec l.recordCount message capacity) t ∧
    t.regs.get? .PC = some (sitePC linked base (result.select 158 159 48)) ∧ Routing s t ∧
    result.guarantees (t.regs.get? .PC = some (sitePC linked base 158))
      (t.regs.get? .x10 = some 1#64) (WriteReady t) ∧
    l.Correct i result := by
  obtain ⟨path,next,prior⟩ := preflight_path region pc data
  have verdict := preflight_verdict linked base s i.flag.toBitVec l.recordCount (BitVec.ofNat 64 i.message.size)
    (BitVec.ofNat 64 l.packet.bytes) next
  refine ⟨path,?_,prior,?_,valid.check⟩
  · rw [Layout.site_correct]
    exact next
  · rw [Layout.guarantees_correct]
    exact verdict

end Discv5.PacketEncode.RISCV64
