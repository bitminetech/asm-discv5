import Proofs.Discv5EntrySetRISCV64Decision
import Proofs.Discv5EntrySetRISCV64Return

namespace Discv5.EntrySet.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

/-- A nonmatching entry at capacity returns failure and preserves the table. -/
theorem full_path {p : Placement} {initial s : Machine} {base : Address} {index : Nat}
    (entry : Entry p initial base) (exit : ScanExit p initial base index false s)
    (full : count p initial = capacity) :
    ∃ trace t, Replay base (link initial) s trace t ∧ Frame p initial t ∧
      t.regs.get? .PC = some (link initial) ∧ t.regs.get? .x10 = some 1 ∧
      t.regs.get? .x2 = initial.regs.get? .x2 ∧ (∀ i < 13, savedGpr t i = savedGpr initial i) ∧
      (∀ a, (table initial).Contains a → (view p t).byteAt a = (view p initial).byteAt a) := by
  obtain ⟨beforeTrace,u,run,c,memory,preserved⟩ := full_decision entry exit full
  obtain ⟨ret,cr⟩ := c.addAt (j := (77 : SiteIndex)) entry .x10 .zero 0 1 rfl rfl rfl
  let ready := writeAdvance base 76 u .x10 1 (sitePC base 77)
  have atPC : ready.regs.get? .PC = some (base + 224#64) := by simpa [sitePC,siteAt,sites] using cr.pc
  have intact : SpillIntact p initial ready := by
    intro a _
    exact congrArg (fun mem => mem[(p.physical a).toNat]?) memory
  obtain ⟨tail,t,finish,frame,pc,result,sp,saved,mem,tailLength⟩ :=
    exit_entry_set_count entry cr.frame atPC cr.stack intact
  refine ⟨_,t,(run.append ret).append finish,frame,pc,?_,sp,saved,?_⟩
  · simpa [ready,prepared,writeAdvance,Gpr.write,read_put_other,read_put] using result
  · intro a inside
    have readable : Readable initial a := ⟨table initial,by simp [readRegions],inside⟩
    have away : ¬(stack initial).Contains a := by
      intro hit
      exact entry.stackApart (table initial) (by simp) a hit inside
    have old := preserved a readable away
    change (t.mem[(p.physical a).toNat]?).getD 0 = _
    rw [mem]
    exact old


/-- Complete rejection execution from entry, with ABI restoration and rollback. -/
theorem full_from_entry {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (full : count p s = capacity)
    (missing : (scan (input p s).key (oldEntries p s)).2 = false) :
    ∃ trace t, Completed base s t trace ∧ Frame p s t ∧
      t.regs.get? .x10 = some 1 ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧
      (∀ i < 13, savedGpr t i = savedGpr s i) ∧
      (∀ a, (table s).Contains a → (view p t).byteAt a = (view p s).byteAt a) := by
  obtain ⟨first,u,run,scanExit⟩ := scan_from_entry entry
  rw [missing] at scanExit
  obtain ⟨last,t,finish,frame,pc,result,sp,saved,unchanged⟩ := full_path entry scanExit full
  exact ⟨_,t,⟨run.append finish,pc⟩,frame,result,sp,saved,unchanged⟩

end Discv5.EntrySet.RISCV64
