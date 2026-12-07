import Proofs.Discv5EmitRecordARM64Prepare

namespace Discv5.EmitRecord.ARM64

open Arm64 Discv5.Baseline
open Discv5.Action.ARM64 (sitePC site_advance)
open Discv5.Bucket.ARM64 (Access)
open Discv5.Model.NodeCount.ARM64 (writeAt eval_constant eval_move eval_add)

set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

def storeWord (v : State) : State :=
  (v.setMem (v.mem.write64 (v.readReg64 .x0 + 16#64) (v.readReg64 (.gpr 20)))).advancePC

def lengthStore (v : State) : State := storeWord v.advancePC

def copyArguments (s v : State) : State :=
  let a := writeAt (lengthStore v) 0 (v.readReg64 .x0 + 24#64) (sitePC s.pc 17)
  let b := writeAt a 1 (v.readReg64 (.gpr 19) + 192#64) (sitePC s.pc 18)
  writeAt b 2 (v.readReg64 (.gpr 20)) (sitePC s.pc 19)

def copyEntryState (s v : State) : State :=
  writeAt (copyArguments s v) 30 (copyResume s.pc) (copyPC s.pc)

def rejectState (s v : State) : State := v.setPC (copyResume s.pc)

def storeEvent (s v : State) : Access := ⟨sitePC s.pc 15, none, some (v.readReg64 .x0 + 16#64, 8)⟩

def payloadTrace (s v : State) : List Access :=
  [plain s 14, storeEvent s v, plain s 16, plain s 17, plain s 18, plain s 19]

private theorem eval_cbz (base : Address) (s : State) :
    (program base).evalInst instructions[14]! s =
      if s.readReg64 .x0 = 0#64 then s.setPC (s.pc + 24#64) else s.advancePC := by
  change (if s.readReg64 .x0 == 0#64 then s.setPC (s.pc + 24#64) else s.advancePC) = _
  by_cases zero : s.readReg64 .x0 = 0#64 <;> simp [zero]

theorem reject_branch {actual : Nat} {s v : State} (entry : Entry actual s)
    (loaded : ImageLoaded s.pc v.mem) (live : v.status = .Running) (at14 : v.pc = actionResume s.pc)
    (empty : v.readReg64 .x0 = 0#64) :
    Replay s.pc (continuation s) v [plain s 14] (rejectState s v) := by
  have branch : sitePC s.pc 14 + 24#64 = copyResume s.pc := by
    unfold copyResume sitePC
    rw [BitVec.add_assoc]
    rfl
  have eval := eval_cbz s.pc v
  rw [if_pos empty, at14, actionResume, branch] at eval
  have step := retire_body entry 14 loaded live at14 eval
  change Replay s.pc (continuation s) v [⟨v.pc, none, none⟩] (rejectState s v) at step
  rw [at14] at step
  exact step

private theorem store_word (base : Address) (s : State)
    (write : s.mem.canWrite (s.readReg64 .x0 + 16#64) 8 = true) :
    (program base).evalInst instructions[15]! s = storeWord s := by
  change (if !(s.mem.canWrite (s.readReg64 .x0 + 16#64) 8) then _ else _) = _
  rw [write]
  rfl

theorem payload {actual : Nat} {s v : State} (entry : Entry actual s)
    (loaded : ImageLoaded s.pc v.mem) (afterStore : ImageLoaded s.pc (lengthStore v).mem)
    (live : v.status = .Running) (at14 : v.pc = actionResume s.pc)
    (granted : v.mem.canWrite (v.readReg64 .x0 + 16#64) 8 = true) (someSpace : v.readReg64 .x0 ≠ 0#64) :
    Replay s.pc (continuation s) v (payloadTrace s v) (copyEntryState s v) := by
  let w := v.advancePC
  have eval := eval_cbz s.pc v
  rw [if_neg someSpace] at eval
  have q := retire_body entry 14 loaded live at14 eval
  have at15 : w.pc = sitePC s.pc 15 := by change v.pc + 4#64 = _; rw [at14, actionResume, site_advance]
  have at16 : (lengthStore v).pc = sitePC s.pc 16 := by
    change (v.pc + 4#64) + 4#64 = sitePC s.pc 16
    rw [at14, actionResume, site_advance, site_advance]
  let a := writeAt (lengthStore v) 0 (v.readReg64 .x0 + 24#64) (sitePC s.pc 17)
  let b := writeAt a 1 (v.readReg64 (.gpr 19) + 192#64) (sitePC s.pc 18)
  have add := write_site entry 16 afterStore live at16 0 (v.readReg64 .x0 + 24#64)
    (eval_add (lengthStore v) 0 0 24 (by decide)) rfl
  have mov := write_site (s := a) entry 17 afterStore live rfl 1 (v.readReg64 (.gpr 19) + 192#64)
    (eval_add a 1 19 192 (by decide)) rfl
  have count := write_site (s := b) entry 18 afterStore live rfl 2 (v.readReg64 (.gpr 20)) (eval_move b 2 20 (by decide)) rfl
  have stored := retire_body (current := w) entry 15 loaded live at15 (store_word s.pc w granted)
  have bl (u : State) :
      (program s.pc).evalInst (.bl (-10460#64)) u = writeAt u 30 (u.pc + 4#64) (u.pc + (-10460#64)) := rfl
  have jump : (program s.pc).evalInst instructions[19]! (copyArguments s v) = copyEntryState s v := by
    rw [show instructions[19]! = .bl (-10460#64) from rfl, bl]
    rw [show (copyArguments s v).pc = sitePC s.pc 19 from rfl, site_advance, copy_target]
    rfl
  have last := retire_body (current := copyArguments s v) entry 19 afterStore live rfl jump
  change Replay s.pc (continuation s) v [⟨v.pc, none, none⟩] w at q
  rw [at14] at q
  change Replay s.pc (continuation s) w [⟨w.pc, none, some (v.readReg64 .x0 + 16#64, 8)⟩]
    (lengthStore v) at stored
  rw [at15] at stored
  exact q.append (stored.append (add.append (mov.append (count.append last))))

end Discv5.EmitRecord.ARM64
