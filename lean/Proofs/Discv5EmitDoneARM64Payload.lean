import Proofs.Discv5EmitDoneARM64Prepare

namespace Discv5.EmitDone.ARM64

open Arm64 Discv5.Baseline
open Discv5.Action.ARM64 (sitePC site_advance)
open Discv5.Bucket.ARM64 (Access)
open Discv5.Model.NodeCount.ARM64 (writeAt eval_constant eval_move eval_add)

set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

def storeWord (v : State) : State :=
  (v.setMem (v.mem.write64 (v.readReg64 .x0 + 48#64) (v.readReg64 (.gpr 20)))).advancePC

def foundStore (v : State) : State := storeWord v.advancePC

def copyArguments (s v : State) : State :=
  let a := writeAt (foundStore v) 0 (v.readReg64 .x0 + 16#64) (sitePC s.pc 16)
  let b := writeAt a 1 (v.readReg64 (.gpr 19)) (sitePC s.pc 17)
  writeAt b 2 32 (sitePC s.pc 18)

def copyEntryState (s v : State) : State :=
  writeAt (copyArguments s v) 30 (copyResume s.pc) (copyPC s.pc)

def rejectState (s v : State) : State := v.setPC (copyResume s.pc)

def storeEvent (s v : State) : Access := ⟨sitePC s.pc 14, none, some (v.readReg64 .x0 + 48#64, 8)⟩

def payloadTrace (s v : State) : List Access :=
  [plain s 13, storeEvent s v, plain s 15, plain s 16, plain s 17, plain s 18]

private theorem eval_cbz (base : Address) (s : State) :
    (program base).evalInst instructions[13]! s =
      if s.readReg64 .x0 = 0#64 then s.setPC (s.pc + 24#64) else s.advancePC := by
  change (if s.readReg64 .x0 == 0#64 then s.setPC (s.pc + 24#64) else s.advancePC) = _
  by_cases zero : s.readReg64 .x0 = 0#64 <;> simp [zero]

theorem reject_branch {actual : Nat} {s v : State} (entry : Entry actual s)
    (loaded : ImageLoaded s.pc v.mem) (live : v.status = .Running) (at13 : v.pc = actionResume s.pc)
    (empty : v.readReg64 .x0 = 0#64) :
    Replay s.pc (continuation s) v [plain s 13] (rejectState s v) := by
  have branch : sitePC s.pc 13 + 24#64 = copyResume s.pc := by
    unfold copyResume sitePC
    rw [BitVec.add_assoc]
    rfl
  have eval := eval_cbz s.pc v
  rw [if_pos empty, at13, actionResume, branch] at eval
  have step := retire_body entry 13 loaded live at13 eval
  change Replay s.pc (continuation s) v [⟨v.pc, none, none⟩] (rejectState s v) at step
  rw [at13] at step
  exact step

private theorem store_word (base : Address) (s : State)
    (write : s.mem.canWrite (s.readReg64 .x0 + 48#64) 8 = true) :
    (program base).evalInst instructions[14]! s = storeWord s := by
  change (if !(s.mem.canWrite (s.readReg64 .x0 + 48#64) 8) then _ else _) = _
  rw [write]
  rfl

theorem payload {actual : Nat} {s v : State} (entry : Entry actual s)
    (loaded : ImageLoaded s.pc v.mem) (afterStore : ImageLoaded s.pc (foundStore v).mem)
    (live : v.status = .Running) (at13 : v.pc = actionResume s.pc)
    (granted : v.mem.canWrite (v.readReg64 .x0 + 48#64) 8 = true) (someSpace : v.readReg64 .x0 ≠ 0#64) :
    Replay s.pc (continuation s) v (payloadTrace s v) (copyEntryState s v) := by
  let w := v.advancePC
  have eval := eval_cbz s.pc v
  rw [if_neg someSpace] at eval
  have q := retire_body entry 13 loaded live at13 eval
  have at14 : w.pc = sitePC s.pc 14 := by change v.pc + 4#64 = _; rw [at13, actionResume, site_advance]
  have at15 : (foundStore v).pc = sitePC s.pc 15 := by
    change (v.pc + 4#64) + 4#64 = sitePC s.pc 15
    rw [at13, actionResume, site_advance, site_advance]
  let a := writeAt (foundStore v) 0 (v.readReg64 .x0 + 16#64) (sitePC s.pc 16)
  let b := writeAt a 1 (v.readReg64 (.gpr 19)) (sitePC s.pc 17)
  have add := write_site entry 15 afterStore live at15 0 (v.readReg64 .x0 + 16#64)
    (eval_add (foundStore v) 0 0 16 (by decide)) rfl
  have mov := write_site (s := a) entry 16 afterStore live rfl 1 (v.readReg64 (.gpr 19))
    (eval_move a 1 19 (by decide)) rfl
  have count := write_site (s := b) entry 17 afterStore live rfl 2 32 (eval_constant b 2 32 (by decide)) rfl
  have stored := retire_body (current := w) entry 14 loaded live at14 (store_word s.pc w granted)
  have bl (u : State) :
      (program s.pc).evalInst (.bl (-10712#64)) u = writeAt u 30 (u.pc + 4#64) (u.pc + (-10712#64)) := rfl
  have jump : (program s.pc).evalInst instructions[18]! (copyArguments s v) = copyEntryState s v := by
    rw [show instructions[18]! = .bl (-10712#64) from rfl, bl]
    rw [show (copyArguments s v).pc = sitePC s.pc 18 from rfl, site_advance, copy_target]
    rfl
  have last := retire_body (current := copyArguments s v) entry 18 afterStore live rfl jump
  change Replay s.pc (continuation s) v [⟨v.pc, none, none⟩] w at q
  rw [at13] at q
  change Replay s.pc (continuation s) w [⟨w.pc, none, some (v.readReg64 .x0 + 48#64, 8)⟩]
    (foundStore v) at stored
  rw [at14] at stored
  exact q.append (stored.append (add.append (mov.append (count.append last))))

end Discv5.EmitDone.ARM64
