import Proofs.Discv5IPFitsX86_64Prologue

namespace Discv5.IPFits.X86_64

open X86 Discv5.Baseline

set_option maxRecDepth 4000
open Discv5.Bucket.X86_64 (offset_in)

theorem lan_valid {g : Grants} {s : Cpu} (entry : Entry g s) : (lanCode s).Valid := by
  change (s.rip - 272#64).toNat + 180 ≤ 2^64
  rw [BitVec.toNat_sub_of_le entry.codeBelow]
  change s.rip.toNat - 272 + 180 ≤ 2^64
  have := s.rip.isLt
  omega

theorem prefix_valid {g : Grants} {s : Cpu} (entry : Entry g s) : (prefixCode s).Valid := by
  have enough := entry.codeBelow
  change (s.rip - 80#64).toNat + 70 ≤ 2^64
  rw [BitVec.toNat_sub_of_le (show 80 ≤ s.rip.toNat by omega)]
  change s.rip.toNat - 80 + 70 ≤ 2^64
  have := s.rip.isLt
  omega

theorem lan_outside_caller {g : Grants} {s : Cpu} (entry : Entry g s) :
    (lanCode s).Disjoint (callerCode s) := by
  have enough := entry.codeBelow
  intro a inside outside
  change (s.rip - 272#64).toNat ≤ a.toNat ∧ a.toNat < (s.rip - 272#64).toNat + 180 at inside
  rw [BitVec.toNat_sub_of_le entry.codeBelow] at inside
  change s.rip.toNat - 272 ≤ a.toNat ∧ a.toNat < s.rip.toNat - 272 + 180 at inside
  change s.rip.toNat ≤ a.toNat ∧ a.toNat < s.rip.toNat + 312 at outside
  omega

theorem prefix_outside_caller {g : Grants} {s : Cpu} (entry : Entry g s) :
    (prefixCode s).Disjoint (callerCode s) := by
  intro a inside outside
  have enough := entry.codeBelow
  change (s.rip - 80#64).toNat ≤ a.toNat ∧ a.toNat < (s.rip - 80#64).toNat + 70 at inside
  rw [BitVec.toNat_sub_of_le (show 80 ≤ s.rip.toNat by omega)] at inside
  change s.rip.toNat - 80 ≤ a.toNat ∧ a.toNat < s.rip.toNat - 80 + 70 at inside
  change s.rip.toNat ≤ a.toNat ∧ a.toNat < s.rip.toNat + 312 at outside
  omega

theorem prefix_outside_lan {g : Grants} {s : Cpu} (entry : Entry g s) :
    (prefixCode s).Disjoint (lanCode s) := by
  intro a inside outside
  have enough := entry.codeBelow
  change (s.rip - 80#64).toNat ≤ a.toNat ∧ a.toNat < (s.rip - 80#64).toNat + 70 at inside
  rw [BitVec.toNat_sub_of_le (show 80 ≤ s.rip.toNat by omega)] at inside
  change (s.rip - 272#64).toNat ≤ a.toNat ∧ a.toNat < (s.rip - 272#64).toNat + 180 at outside
  rw [BitVec.toNat_sub_of_le entry.codeBelow] at outside
  change s.rip.toNat - 80 ≤ a.toNat ∧ a.toNat < s.rip.toNat - 80 + 70 at inside
  change s.rip.toNat - 272 ≤ a.toNat ∧ a.toNat < s.rip.toNat - 272 + 180 at outside
  omega

end Discv5.IPFits.X86_64
