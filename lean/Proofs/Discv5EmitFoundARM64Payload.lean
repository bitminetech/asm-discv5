import Proofs.Discv5EmitFoundARM64Reserve

namespace Discv5.EmitFound.ARM64

open Arm64 Discv5.Baseline
open Discv5.Action.ARM64 (sitePC site_advance add_gpr load_gpr)
open Discv5.Bucket.ARM64 (Access offset_in)
open Discv5.Model.NodeCount.ARM64 (writeAt eval_constant eval_move eval_add)
open Discv5.ENREndpoint.ARM64 (canRead_same read64_same)

set_option maxRecDepth 5000
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

def saveOutput (s v : State) : State := writeAt v.advancePC 21 (v.readReg64 .x0) (sitePC s.pc 17)
def lengthStore (s v : State) : State :=
  ((saveOutput s v).setMem (v.mem.write64 (v.readReg64 .x0 + 48#64) (v.readReg64 (.gpr 20)))).setPC (sitePC s.pc 18)

def idDestination (s v : State) : State := writeAt (lengthStore s v) 0 (v.readReg64 .x0 + 16#64) (sitePC s.pc 19)
def idDisplacement (s v : State) : State := writeAt (idDestination s v) 1 2264 (sitePC s.pc 20)
def idSource (s v : State) : State :=
  writeAt (idDisplacement s v) 1 (v.readReg64 (.gpr 28) + 2264#64) (sitePC s.pc 21)
def idArgs (s v : State) : State := writeAt (idSource s v) 2 32 (sitePC s.pc 22)
def idEntry (s v : State) : State := writeAt (idArgs s v) 30 (idResume s.pc) (copyPC s.pc)

def recordDestination (s v : State) : State :=
  writeAt v 0 (v.readReg64 (.gpr 21) + 56#64) (sitePC s.pc 24)
def recordOffset (s v : State) : State :=
  writeAt (recordDestination s v) 9 (cachedOffset s) (sitePC s.pc 25)
def recordSource (s v : State) : State :=
  writeAt (recordOffset s v) 1 (v.readReg64 (.gpr 19) + cachedOffset s) (sitePC s.pc 26)
def recordArgs (s v : State) : State :=
  writeAt (recordSource s v) 2 (v.readReg64 (.gpr 20)) (sitePC s.pc 27)
def copyEntryState (s v : State) : State := writeAt (recordArgs s v) 30 (copyResume s.pc) (copyPC s.pc)

def rejectState (s v : State) : State := v.setPC (copyResume s.pc)
def storeEvent (s v : State) : Access := ⟨sitePC s.pc 17, none, some (v.readReg64 .x0 + 48#64, 8)⟩
def payloadTrace (s v : State) : List Access :=
  [plain s 15, plain s 16, storeEvent s v, plain s 18, plain s 19, plain s 20, plain s 21, plain s 22]
def recordTrace (s : State) : List Access :=
  [plain s 23, ⟨sitePC s.pc 24, some (offsetField s, 8), none⟩, plain s 25, plain s 26, plain s 27]

private theorem eval_cbz (base : Address) (s : State) :
    (program base).evalInst instructions[15]! s =
      if s.readReg64 .x0 = 0#64 then s.setPC (s.pc + 52#64) else s.advancePC := by
  change (if s.readReg64 .x0 == 0#64 then s.setPC (s.pc + 52#64) else s.advancePC) = _
  by_cases zero : s.readReg64 .x0 = 0#64 <;> simp [zero]

theorem reject_branch {actual : Nat} {s v : State} (entry : Entry actual s)
    (loaded : ImageLoaded s.pc v.mem) (live : v.status = .Running) (at15 : v.pc = actionResume s.pc)
    (empty : v.readReg64 .x0 = 0#64) :
    Replay s.pc (continuation s) v [plain s 15] (rejectState s v) := by
  have branch : sitePC s.pc 15 + 52#64 = copyResume s.pc := by
    unfold copyResume sitePC
    rw [BitVec.add_assoc]
    rfl
  have eval := eval_cbz s.pc v
  rw [if_pos empty, at15, actionResume, branch] at eval
  have step := retire_body entry 15 loaded live at15 eval
  change Replay s.pc (continuation s) v [⟨v.pc, none, none⟩] (rejectState s v) at step
  rw [at15] at step
  exact step

theorem payload {actual : Nat} {s v : State} (entry : Entry actual s)
    (loaded : ImageLoaded s.pc v.mem) (afterStore : ImageLoaded s.pc (lengthStore s v).mem)
    (live : v.status = .Running) (at15 : v.pc = actionResume s.pc)
    (granted : v.mem.canWrite (v.readReg64 .x0 + 48#64) 8 = true) (nonzero : v.readReg64 .x0 ≠ 0#64) :
    Replay s.pc (continuation s) v (payloadTrace s v) (idEntry s v) := by
  have eval := eval_cbz s.pc v
  rw [if_neg nonzero] at eval
  have branch := retire_body entry 15 loaded live at15 eval
  have at16 : v.advancePC.pc = sitePC s.pc 16 := by change v.pc + 4#64 = _; rw [at15, actionResume, site_advance]
  have saved := write_site (s := v.advancePC) entry 16 loaded live at16 21 (v.readReg64 .x0)
    (eval_move _ 21 0 (by decide)) rfl
  have store : (program s.pc).evalInst instructions[17]! (saveOutput s v) = lengthStore s v := by
    change (if !v.mem.canWrite (v.readReg64 .x0 + 48#64) 8 then _ else _) = _
    rw [granted]
    change ((saveOutput s v).setMem (v.mem.write64 (v.readReg64 .x0 + 48#64) (v.readReg64 (.gpr 20)))).setPC
      (sitePC s.pc 17 + 4#64) = _
    rw [site_advance]
    rfl
  have written := retire_body (current := saveOutput s v) entry 17 loaded live rfl store
  have x0 := write_site (s := lengthStore s v) entry 18 afterStore live rfl 0 (v.readReg64 .x0 + 16#64)
    (eval_add _ 0 21 16 (by decide)) rfl
  have disp := write_site (s := idDestination s v) entry 19 afterStore live rfl 1 2264
    (eval_constant _ 1 2264 (by decide)) rfl
  have x1 := write_site (s := idDisplacement s v) entry 20 afterStore live rfl 1
    (v.readReg64 (.gpr 28) + 2264#64) (add_gpr s.pc _ .x1 (.gpr 28) .x1) rfl
  have x2 := write_site (s := idSource s v) entry 21 afterStore live rfl 2 32
    (eval_constant _ 2 32 (by decide)) rfl
  have jump : (program s.pc).evalInst instructions[22]! (idArgs s v) = idEntry s v := by
    change writeAt (idArgs s v) 30 (sitePC s.pc 22 + 4#64) (sitePC s.pc 22 + (-10584#64)) = _
    rw [site_advance, id_target]
    rfl
  have last := retire_body (current := idArgs s v) entry 22 afterStore live rfl jump
  change Replay s.pc (continuation s) v [⟨v.pc, none, none⟩] v.advancePC at branch
  rw [at15] at branch
  exact branch.append (saved.append (written.append (x0.append (disp.append (x1.append (x2.append last))))))

theorem record_setup {actual : Nat} {s v : State} (entry : Entry actual s) (boundary : Boundary s v.mem)
    (live : v.status = .Running) (pc : v.pc = idResume s.pc)
    (source : v.readReg64 (.gpr 19) = byteList s) :
    Replay s.pc (continuation s) v (recordTrace s) (copyEntryState s v) := by
  have image := boundary.callerImage entry
  have x0 := write_site (s := v) entry 23 image live pc 0 (v.readReg64 (.gpr 21) + 56#64)
    (eval_add _ 0 21 56 (by decide)) rfl
  have bytes (j : Nat) (fits : j < 8) :
      (recordDestination s v).mem.cells (offsetField s + BitVec.ofNat 64 j) =
        s.mem.cells (offsetField s + BitVec.ofNat 64 j) :=
    boundary.inputCells entry (r := headerLoan s) (by simp [readRegions])
      (offset_in (header_valid entry) (by change j < 16; omega))
  have address : (recordDestination s v).readReg64 (.gpr 19) + 8 = offsetField s := congrArg (· + 8) source
  have readable : (recordDestination s v).mem.canRead (offsetField s) 8 = true :=
    (canRead_same _ _ bytes).trans entry.offsetRead
  have read : (program s.pc).evalInst instructions[24]! (recordDestination s v) = recordOffset s v := by
    change (Discv5.Action.ARM64.program s.pc).evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 8))
      (recordDestination s v) = _
    rw [load_gpr _ _ _ _ _ (address.symm ▸ readable), address, read64_same _ bytes]
    change writeAt (recordDestination s v) 9 (cachedOffset s) (sitePC s.pc 24 + 4#64) = _
    rw [site_advance]
    rfl
  have loaded := retire_body (current := recordDestination s v) entry 24 image live rfl read
  have x1 := write_site (s := recordOffset s v) entry 25 image live rfl 1
    (v.readReg64 (.gpr 19) + cachedOffset s) (add_gpr s.pc _ .x1 (.gpr 19) (.gpr 9)) rfl
  have x2 := write_site (s := recordSource s v) entry 26 image live rfl 2
    (v.readReg64 (.gpr 20)) (eval_move _ 2 20 (by decide)) rfl
  have jump : (program s.pc).evalInst instructions[27]! (recordArgs s v) = copyEntryState s v := by
    change writeAt (recordArgs s v) 30 (sitePC s.pc 27 + 4#64) (sitePC s.pc 27 + (-10604#64)) = _
    rw [site_advance, copy_target]
    rfl
  have last := retire_body (current := recordArgs s v) entry 27 image live rfl jump
  change Replay s.pc (continuation s) (recordDestination s v)
    [⟨sitePC s.pc 24, some ((recordDestination s v).readReg64 (.gpr 19) + 8,8), none⟩] (recordOffset s v) at loaded
  rw [address] at loaded
  exact x0.append (loaded.append (x1.append (x2.append last)))

end Discv5.EmitFound.ARM64
