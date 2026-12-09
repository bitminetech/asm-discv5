import Proofs.Discv5IPFitsRISCV64Policy
import Proofs.Discv5IPFitsRISCV64LAN

namespace Discv5.IPFits.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement jump_link put_replace)

def enterLAN (s : Machine) (base : Address) : Machine :=
  advanceData s (lanTarget base) .x1 (sitePC base 36)

theorem invoke_candidate_lan {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 35 s) :
    BodyReplay base (returnPC initial) s [callerEvent base 35] (enterLAN s base) ∧
      Frame p initial (enterLAN s base) ∧
      (enterLAN s base).regs.get? .PC = some (lanTarget base) ∧
      (enterLAN s base).regs.get? .x1 = some (sitePC base 36) ∧
      (enterLAN s base).regs.get? .x2 = some (stack initial).base ∧
      SpillsIntact p initial (enterLAN s base) := by
  let ready := put s .nextPC (sitePC base 36)
  have pc : ready.regs.get? .PC = some (sitePC base 35) := prepared_read _ (by decide) cursor.pc
  have next : ready.regs.get? .nextPC = some (sitePC base 36) := read_put _ _ _
  have target : sitePC base 35 + (-330 : BitVec 21).signExtend 64 = lanTarget base := by
    simp only [sitePC, lanTarget, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have targetNat : (lanTarget base).toNat = base.toNat - 240 := BitVec.toNat_sub_of_le entry.codeBelow
  have aligned : Sail.BitVec.access (sitePC base 35 + (-330 : BitVec 21).signExtend 64) 0 = 0#1 := by
    rw [target]
    apply halfword_aligned_of_toNat
    rw [targetNat]
    have h := entry.alignment
    omega
  have frame := cursor.frame.put .nextPC (sitePC base 36) rfl
  have native := jump_link (-330) (sitePC base 35) (sitePC base 36) pc next aligned
    (entry.platform.profile ready frame.stable).1
  have effect : (executeScalar (siteAt 35).scalar).run (put s .nextPC (fallPC base 35)) =
      .ok (.Retire_Success ()) (put (put s .nextPC (lanTarget base)) .x1 (sitePC base 36)) := by
    rw [fall_eq base 35 36 rfl]
    rw [target] at native
    simpa only [ready, put_replace] using native
  have nextRead : (put (put s .nextPC (lanTarget base)) .x1 (sitePC base 36)).regs.get? .nextPC =
      some (lanTarget base) := (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have replay := retire_at entry cursor.frame (site_mem 35) cursor.pc effect nextRead
  refine ⟨?_, advance_data_frame cursor.frame _ .x1 _ rfl, read_put _ _ _, ?_, ?_, cursor.spills⟩
  · simpa [enterLAN, advanceData, callerEvent, sitePC, observed] using replay
  · exact written_value _ _ (by decide)
  · exact written_read _ _ (by decide) (by decide) (by decide) cursor.stackReg

end Discv5.IPFits.RISCV64
