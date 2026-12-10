import Proofs.Discv5ShellCloseARM64MacOSTailMemory

namespace Discv5.ShellClose.ARM64.MacOS

open Arm64 Discv5.Baseline
open Discv5.ShellClose.Linux (Socket DescriptorTable closed)
open Discv5.ShellClose.MacOS (Completion)
open Discv5.ShellNow.ARM64.System (sitePC site_succ saved saveMem)
open Discv5.Bucket.ARM64 (offset_in read64_write64 write64_outside)
open Discv5.ShellSockaddr.ARM64 (Within)

set_option maxRecDepth 7000
set_option maxHeartbeats 2500000

def markSentinel (s u : State) : State :=
  (u.writeReg64 (.gpr 9) closed).setPC (sitePC s.pc 11)

def writeSentinel (s u : State) : State :=
  (u.setMem (u.mem.write64 (context s) closed)).setPC (sitePC s.pc 12)

def clearStatus (s u : State) : State :=
  (u.writeReg64 .x0 0).setPC (sitePC s.pc 13)

structure Restoring (s u : State) : Prop where
  writes : Writes (tailRegions s) s.mem u.mem
  saved : SavedArea s u
  sp : u.sp = saveBase s
  running : u.status = .Running

theorem returnedSlot {loader : Loader} {owned : Option Socket} {table : DescriptorTable} {s : State}
    (entry : Entry loader owned table s) (regs : Registers) (c : Completion) :
    Restoring s (closeReturn regs c (atClose loader regs s)) := by
  refine ⟨return_writes _ _ _ _, return_saved entry _ _, return_state_sp _ _ _ _, ?_⟩
  cases mode : loader.binding <;> simp only [atClose, mode] <;> exact entry.running

theorem sentinelSlot {loader : Loader} {owned : Option Socket} {table : DescriptorTable} {s : State}
    (entry : Entry loader owned table s) : Restoring s (selected s) := by
  refine ⟨tailWrite (savedWrites s 4 (by decide)) (by simp [tailRegions]), ?_, rfl, entry.running⟩
  intro i hi
  change (saved s 4).mem.cells _ = _
  rw [saveBase_mem]

private theorem writeSentinel_saved {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s u : State} (entry : Entry loader owned table s) (rest : Restoring s u) :
    SavedArea s (writeSentinel s (markSentinel s u)) := by
  intro i hi
  change (u.mem.write64 (context s) closed).cells _ = _
  rw [write64_outside]
  · exact rest.saved i hi
  · rintro ⟨j, fit, eq⟩
    apply entry.contextFrameApart _ _ (savedByte_inFrame entry i hi)
    rw [eq]
    exact offset_in entry.contextValid (by change j < 64; omega)

theorem writeSentinel_restoring {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s u : State} (entry : Entry loader owned table s) (rest : Restoring s u) :
    Restoring s (writeSentinel s (markSentinel s u)) :=
  ⟨rest.writes.trans (tailWrite (write64_writes _ _ _) (by simp [tailRegions])),
    writeSentinel_saved entry rest, rest.sp, rest.running⟩

theorem clearStatus_restoring {s u : State} (rest : Restoring s u) : Restoring s (clearStatus s u) :=
  ⟨rest.writes, rest.saved, rest.sp, rest.running⟩

def storeTrace (s u : State) : List Observation :=
  [observe u instructions[10]!, observe (markSentinel s u) instructions[11]!]

theorem storeClosed {loader : Loader} {owned : Option Socket} {table : DescriptorTable} {s : State}
    {regs : Registers} {c : Completion} (entry : Entry loader owned table s) :
    let u := closeReturn regs c (atClose loader regs s)
    Prefix s.pc (continuation s) loader regs c u (storeTrace s u) (writeSentinel s (markSentinel s u)) := by
  let u := closeReturn regs c (atClose loader regs s)
  have rest : Restoring s u := returnedSlot entry regs c
  have pc : u.pc = sitePC s.pc 10 := return_state_pc entry
  have setNine : (program s.pc).evalInst instructions[10]! u = markSentinel s u := by
    change (u.writeReg64 (.gpr 9) closed).setPC (u.pc + 4#64) = _
    rw [pc, site_succ]
    rfl
  have marked : Writes (tailRegions s) s.mem (markSentinel s u).mem := rest.writes
  have armed := executeTail (regs := regs) (c := c) (u := u) entry rest.writes ⟨10,by decide⟩ pc rest.running setNine
  have addr : (markSentinel s u).readReg64 (.gpr 19) + 0#64 = context s := by
    rw [BitVec.add_zero]
    change u.readReg64 (.gpr 19) = _
    exact return_context loader regs c s
  have canWrite : (markSentinel s u).mem.canWrite ((markSentinel s u).readReg64 (.gpr 19) + 0#64) 8 = true := by
    rw [addr]
    exact (permissions_unchanged marked.2.1 _ _ _).trans entry.socketWrite
  have effect := Discv5.Action.ARM64.store_gpr s.pc (markSentinel s u) 9 19 0 canWrite
  have closeSlot : (program s.pc).evalInst instructions[11]! (markSentinel s u) =
      writeSentinel s (markSentinel s u) := by
    have store : (program s.pc).evalInst instructions[11]! (markSentinel s u) = _ := effect
    rw [store]
    change ((markSentinel s u).setMem ((markSentinel s u).mem.write64
      ((markSentinel s u).readReg64 (.gpr 19) + 0#64) ((markSentinel s u).readReg64 (.gpr 9)))).advancePC = _
    rw [addr]
    change ((markSentinel s u).setMem ((markSentinel s u).mem.write64 (context s) closed)).setPC
      (sitePC s.pc 11 + 4#64) = _
    rw [site_succ]
    rfl
  have stored := executeTail (regs := regs) (c := c) (u := markSentinel s u) entry marked ⟨11,by decide⟩ rfl rest.running closeSlot
  exact armed.append stored

theorem zeroStatus {loader : Loader} {owned : Option Socket} {table : DescriptorTable} {s u : State}
    {regs : Registers} {c : Completion} (entry : Entry loader owned table s)
    (rest : Restoring s u) (pc : u.pc = sitePC s.pc 12) :
    Prefix s.pc (continuation s) loader regs c u [observe u instructions[12]!] (clearStatus s u) := by
  apply executeTail entry rest.writes ⟨12,by decide⟩ pc rest.running
  change (u.writeReg64 .x0 0).setPC (u.pc + 4#64) = _
  rw [pc, site_succ]
  rfl

end Discv5.ShellClose.ARM64.MacOS
