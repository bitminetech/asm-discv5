import Proofs.Discv5ShellCloseARM64LinuxReplay

namespace Discv5.ShellClose.ARM64.Linux

open Arm64 Discv5.Baseline Discv5.ShellClose.Linux
open Discv5.ShellSockaddr.ARM64 (Within)
open Discv5.Model.Closer.ARM64 (add_exact)

def found (s : State) : Address := s.mem.read64 (context s)
def saved (s : State) : State := (s.writeReg64 (.gpr 9) (context s)).setPC (sitePC s.pc 1)
def loaded (s : State) : State := ((saved s).writeReg64 .x0 (found s)).setPC (sitePC s.pc 2)
def checked (s : State) : State :=
  ((loaded s).setPState (AddWithCarry64 (found s) 1 false).2).setPC (sitePC s.pc 3)
def branched (s : State) (site : Nat) : State := (checked s).setPC (sitePC s.pc site)
def sentinel (s : State) : State :=
  ((branched s 4).writeReg64 (.gpr 10) closed).setPC (sitePC s.pc 5)
def marked (s : State) : State :=
  ((sentinel s).setMem (s.mem.write64 (context s) closed)).setPC (sitePC s.pc 6)
def prepared (s : State) : State :=
  ((marked s).writeReg64 (.gpr 8) 57).setPC (sitePC s.pc 7)
def called (c : Completion) (s : State) : State :=
  ((prepared s).writeReg64 .x0 c.status).setPC (sitePC s.pc 8)
def arrival (c : Completion) (s : State) : State :=
  if found s = closed then branched s 8 else called c s
def zeroed (c : Completion) (s : State) : State :=
  ((arrival c s).writeReg64 .x0 0).setPC (sitePC s.pc 9)
def terminal (c : Completion) (s : State) : State := (zeroed c s).setPC (continuation s)

def quiet (s : State) (site : Nat) : Observation := ⟨sitePC s.pc site, instructions[site]!, none, none, none⟩
def readSocket (s : State) : Observation := ⟨sitePC s.pc 1, instructions[1]!, some (context s, 8), none, none⟩
def markSocket (s : State) : Observation := ⟨sitePC s.pc 5, instructions[5]!, none, some (context s, 8), none⟩
def syscall (s : State) : Observation := ⟨sitePC s.pc 7, instructions[7]!, none, none, some ⟨57, found s⟩⟩

def trace (s : State) : List Observation :=
  [quiet s 0, readSocket s, quiet s 2, quiet s 3] ++
  (if found s = closed then [] else [quiet s 4, markSocket s, quiet s 6, syscall s]) ++
  [quiet s 8, quiet s 9]

theorem site_advance (base : Address) (i : Nat) : sitePC base i + 4#64 = sitePC base (i + 1) := by
  unfold sitePC
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]

private theorem capacity (s : State) : Frame (context s) s.mem s.mem :=
  ⟨fun _ _ => rfl, fun _ => rfl⟩

private theorem z_flag (v : Address) : (AddWithCarry64 v 1 false).2.z = (v == closed) := by
  change ((AddWithCarry64 v 1 false).1 == 0#64) = (v == closed)
  change ((evalAddSub .W64 .ADD v 1).1 == 0#64) = (v == closed)
  rw [add_exact]
  by_cases test : v = closed
  · rw [test]
    decide
  · have nonzero : v + 1#64 ≠ 0#64 := by
      intro zero
      apply test
      change v = 18446744073709551615#64
      bv_decide
    change (v + 1#64 == 0#64) = (v == closed)
    rw [beq_eq_false_iff_ne.mpr nonzero, beq_eq_false_iff_ne.mpr test]

private theorem cmp_step (base : Address) (s : State) :
    (program base c).evalInst instructions[2]! s =
      (s.setPState (AddWithCarry64 (s.readReg64 .x0) 1 false).2).advancePC := rfl

private theorem trap_step (c : Completion) (s : State) :
    (program s.pc c).evalInst instructions[7]! (prepared s) = called c s := by
  change evalSvc (closeBoundary c) (prepared s) = _
  unfold evalSvc closeBoundary
  have code : (prepared s).readReg64 (.gpr 8) = 57#64 := rfl
  rw [if_pos code]
  have same : (⟨fun a => if ((marked s).mem.perm a).frozen then (marked s).mem.cells a
      else (marked s).mem.cells a⟩ : Memory) = (marked s).mem := by
    cases eqn : (marked s).mem with
    | mk cells => congr; funext a; simp
  change {(((prepared s).writeReg64 .x0 c.status).advancePC) with
    mem := ⟨fun a => if ((marked s).mem.perm a).frozen then (marked s).mem.cells a
      else (marked s).mem.cells a⟩,
    tpidrEl0 := (prepared s).tpidrEl0, symtab := (prepared s).symtab} = called c s
  rw [same]
  change ((prepared s).writeReg64 .x0 c.status).setPC (sitePC s.pc 7 + 4#64) = _
  rw [site_advance]
  rfl

theorem execute (c : Completion) {owned : Option Socket} {table : DescriptorTable} {s : State}
    (entry : Entry owned table s) : Returned s.pc (continuation s) c s (trace s) (terminal c s) := by
  have p0 : s.pc = sitePC s.pc 0 := by simp [sitePC]
  have first := retire c entry ⟨0, by decide⟩ p0 entry.running (capacity s)
    (show (program s.pc c).evalInst instructions[0]! s = saved s from
      Discv5.Action.ARM64.move_gpr s.pc s (.gpr 9) .x0)
  have permission : (saved s).mem.canRead ((saved s).readReg64 (.gpr 9) + 0#64) 8 = true := by
    change s.mem.canRead (context s + 0#64) 8 = true
    simpa only [BitVec.add_zero] using entry.socketRead
  have read := retire c entry ⟨1, by decide⟩ (show (saved s).pc = sitePC s.pc 1 from rfl)
    entry.running (capacity s) (show (program s.pc c).evalInst instructions[1]! (saved s) = loaded s from by
      have action : (program s.pc c).evalInst instructions[1]! (saved s) =
          ((saved s).writeReg64 .x0 ((saved s).mem.read64 ((saved s).readReg64 (.gpr 9) + 0#64))).advancePC :=
        Discv5.Action.ARM64.load_gpr s.pc _ 0 9 0 permission
      rw [action]
      have address : (saved s).readReg64 (.gpr 9) + 0#64 = context s := BitVec.add_zero _
      rw [address]
      change ((saved s).writeReg64 .x0 (found s)).setPC (sitePC s.pc 1 + 4#64) = _
      rw [site_advance]
      rfl)
  have compare := retire c entry ⟨2, by decide⟩ (show (loaded s).pc = sitePC s.pc 2 from rfl)
    entry.running (capacity s) (show (program s.pc c).evalInst instructions[2]! (loaded s) = checked s from by
      rw [cmp_step]
      change ((loaded s).setPState (AddWithCarry64 (found s) 1 false).2).setPC (sitePC s.pc 2 + 4#64) = _
      rw [site_advance]
      rfl)
  have jump : (program s.pc c).evalInst instructions[3]! (checked s) =
      branched s (if found s = closed then 8 else 4) := by
    change (if (AddWithCarry64 (found s) 1 false).2.z then
      (checked s).setPC ((checked s).pc + 20#64) else (checked s).advancePC) = _
    rw [z_flag]
    by_cases test : found s = closed
    · simp only [test, beq_self_eq_true, if_true]
      change (checked s).setPC (sitePC s.pc 3 + 20#64) = _
      have pc : sitePC s.pc 3 + 20#64 = sitePC s.pc 8 := BitVec.add_assoc _ _ _
      rw [pc]
      rfl
    · simp only [test, if_false, beq_eq_false_iff_ne.mpr test, Bool.false_eq_true]
      change (checked s).setPC (sitePC s.pc 3 + 4#64) = _
      rw [site_advance]
      rfl
  have branch := retire c entry ⟨3, by decide⟩ (show (checked s).pc = sitePC s.pc 3 from rfl)
    entry.running (capacity s) jump
  change Prefix s.pc (continuation s) c s [⟨s.pc, instructions[0]!, none, none, none⟩] (saved s) at first
  rw [show (⟨s.pc,instructions[0]!,none,none,none⟩ : Observation) = quiet s 0 from
    congrArg (fun pc => (⟨pc, instructions[0]!, none, none, none⟩ : Observation)) p0] at first
  change Prefix s.pc (continuation s) c (saved s)
    [⟨sitePC s.pc 1, instructions[1]!, some (context s + 0#64, 8), none, none⟩] (loaded s) at read
  rw [BitVec.add_zero] at read
  change Prefix s.pc (continuation s) c (loaded s) [quiet s 2] (checked s) at compare
  change Prefix s.pc (continuation s) c (checked s) [quiet s 3] _ at branch
  have middle : Prefix s.pc (continuation s) c (checked s)
      ([quiet s 3] ++ (if found s = closed then [] else [quiet s 4, markSocket s, quiet s 6, syscall s]))
      (arrival c s) := by
    by_cases test : found s = closed
    · simpa only [test, arrival, if_true, List.append_nil] using branch
    · rw [if_neg test, arrival, if_neg test]
      rw [if_neg test] at branch
      have make := retire c entry ⟨4, by decide⟩ (show (branched s 4).pc = sitePC s.pc 4 from rfl)
        entry.running (capacity s) (show (program s.pc c).evalInst instructions[4]! (branched s 4) = sentinel s from by
          change ((branched s 4).writeReg64 (.gpr 10) closed).setPC (sitePC s.pc 4 + 4#64) = _
          rw [site_advance]
          rfl)
      have writeGrant : (sentinel s).mem.canWrite ((sentinel s).readReg64 (.gpr 9) + 0#64) 8 = true := by
        change s.mem.canWrite (context s + 0#64) 8 = true
        simpa only [BitVec.add_zero] using entry.socketWrite
      have store := retire c entry ⟨5, by decide⟩ (show (sentinel s).pc = sitePC s.pc 5 from rfl)
        entry.running (capacity s) (show (program s.pc c).evalInst instructions[5]! (sentinel s) = marked s from by
          have action : (program s.pc c).evalInst instructions[5]! (sentinel s) =
              ((sentinel s).setMem ((sentinel s).mem.write64 ((sentinel s).readReg64 (.gpr 9) + 0#64)
                ((sentinel s).readReg64 (.gpr 10)))).advancePC :=
            Discv5.Action.ARM64.store_gpr s.pc _ 10 9 0 writeGrant
          rw [action]
          have address : (sentinel s).readReg64 (.gpr 9) + 0#64 = context s := BitVec.add_zero _
          rw [address]
          change ((sentinel s).setMem (s.mem.write64 (context s) closed)).setPC (sitePC s.pc 5 + 4#64) = _
          rw [site_advance]
          rfl)
      have frame := frame_write (context s) closed s.mem
      have number := retire c entry ⟨6, by decide⟩ (show (marked s).pc = sitePC s.pc 6 from rfl)
        entry.running frame (show (program s.pc c).evalInst instructions[6]! (marked s) = prepared s from by
          change ((marked s).writeReg64 (.gpr 8) 57).setPC (sitePC s.pc 6 + 4#64) = _
          rw [site_advance]
          rfl)
      have close := retire c entry ⟨7, by decide⟩ (show (prepared s).pc = sitePC s.pc 7 from rfl)
        entry.running frame (trap_step c s)
      change Prefix s.pc (continuation s) c (branched s 4) [quiet s 4] (sentinel s) at make
      change Prefix s.pc (continuation s) c (sentinel s)
        [⟨sitePC s.pc 5, instructions[5]!, none, some (context s + 0#64, 8), none⟩] (marked s) at store
      rw [BitVec.add_zero] at store
      change Prefix s.pc (continuation s) c (marked s) [quiet s 6] (prepared s) at number
      change Prefix s.pc (continuation s) c (prepared s) [syscall s] (called c s) at close
      exact branch.append (make.append (store.append (number.append close)))
  have arrived : (arrival c s).pc = sitePC s.pc 8 := by
    by_cases test : found s = closed <;> simp only [arrival, test, if_true, if_false] <;> rfl
  have running : (arrival c s).status = .Running := by
    by_cases test : found s = closed <;> simp only [arrival, test, if_true, if_false] <;> exact entry.running
  have frame : Frame (context s) s.mem (arrival c s).mem := by
    by_cases test : found s = closed
    · rw [arrival, if_pos test]
      exact capacity s
    · rw [arrival, if_neg test]
      exact frame_write (context s) closed s.mem
  have zero := retire c entry ⟨8, by decide⟩ arrived running frame
    (show (program s.pc c).evalInst instructions[8]! (arrival c s) = zeroed c s from by
      change ((arrival c s).writeReg64 .x0 0).setPC ((arrival c s).pc + 4#64) = _
      rw [arrived, site_advance]
      rfl)
  have lr : (zeroed c s).readReg64 .lr = continuation s := by
    by_cases test : found s = closed <;> simp only [zeroed, arrival, test, if_true, if_false] <;> rfl
  have leave := retire c entry ⟨9, by decide⟩ (show (zeroed c s).pc = sitePC s.pc 9 from rfl)
    running frame (show (program s.pc c).evalInst instructions[9]! (zeroed c s) = terminal c s from by
      change (zeroed c s).setPC ((zeroed c s).readReg64 .lr) = _
      rw [lr]
      rfl)
  change Prefix s.pc (continuation s) c (arrival c s) [⟨(arrival c s).pc,instructions[8]!,none,none,none⟩] (zeroed c s) at zero
  rw [arrived] at zero
  change Prefix s.pc (continuation s) c (zeroed c s) [quiet s 9] (terminal c s) at leave
  have full := first.append (read.append (compare.append (middle.append (zero.append leave))))
  simpa only [trace, List.cons_append, List.nil_append, List.append_assoc] using full.returned (show (terminal c s).pc = continuation s from rfl)

end Discv5.ShellClose.ARM64.Linux
