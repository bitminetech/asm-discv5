import Proofs.Discv5EmitDoneARM64Stack
import Proofs.Discv5NodeCountARM64Step
import Proofs.Discv5ActionARM64Scalar

namespace Discv5.EmitDone.ARM64

open Arm64 Discv5.Baseline
open Discv5.Action.ARM64 (sitePC site_advance)
open Discv5.Bucket.ARM64 (Access pushed setupTrace)
open Discv5.Model.NodeCount.ARM64 (writeAt eval_constant eval_move eval_add)

set_option maxRecDepth 5000
set_option maxHeartbeats 420000

def plain (s : State) (i : Nat) : Access := ⟨sitePC s.pc i, none, none⟩

theorem write_site {actual : Nat} {initial s : State} (entry : Entry actual initial) (i : Site)
    (loaded : ImageLoaded initial.pc s.mem) (live : s.status = .Running) (pc : s.pc = sitePC initial.pc i)
    (r : BitVec 5) (v : Address)
    (step : (program initial.pc).evalInst instructions[i.val]! s = writeAt s r v (s.pc + 4#64))
    (event : observe s instructions[i.val]! = ⟨s.pc, none, none⟩) :
    Replay initial.pc (continuation initial) s [plain initial i]
      (writeAt s r v (sitePC initial.pc (i.val + 1))) := by
  have next := retire_body entry i loaded live pc step
  rw [event, pc, site_advance] at next
  exact next

def beforeAction (s : State) : State :=
  let w := pushed s 6
  let a := writeAt w 28 (s.readReg64 .x0) (sitePC s.pc 8)
  let b := writeAt a 19 (input s).base (sitePC s.pc 9)
  let c := writeAt b 20 (found s) (sitePC s.pc 10)
  let d := writeAt c 1 kind (sitePC s.pc 11)
  writeAt d 2 (BitVec.ofNat 64 length) (sitePC s.pc 12)

def actionEntryState (s : State) : State :=
  writeAt (beforeAction s) 30 (actionResume s.pc) (actionPC s.pc)

def enterTrace (s : State) : List Access := setupTrace s ++ [7,8,9,10,11,12].map (plain s)

theorem prepare {actual : Nat} {s : State} (entry : Entry actual s) :
    Replay s.pc (continuation s) s (enterTrace s) (actionEntryState s) := by
  let w := pushed s 6
  let a := writeAt w 28 (s.readReg64 .x0) (sitePC s.pc 8)
  let b := writeAt a 19 (input s).base (sitePC s.pc 9)
  let c := writeAt b 20 (found s) (sitePC s.pc 10)
  let d := writeAt c 1 kind (sitePC s.pc 11)
  have image : ImageLoaded s.pc w.mem := by
    simp only [w, pushed, State.setMem, State.writeReg64, State.setPC]
    change ImageLoaded s.pc (s.mem.writeBytes (stack s).base (Discv5.Bucket.ARM64.savedBytes s 6))
    exact caller_image_after_pushes entry (bytes := Discv5.Bucket.ARM64.savedBytes s 6)
      (by rw [Discv5.Bucket.ARM64.saved_length]; decide)
  have h7 := write_site (s := w) entry 7 image entry.running rfl 28 (s.readReg64 .x0) (eval_move w 28 0 (by decide)) rfl
  have h8 := write_site (s := a) entry 8 image entry.running rfl 19 (input s).base (eval_move a 19 1 (by decide)) rfl
  have h9 := write_site (s := b) entry 9 image entry.running rfl 20 (found s) (eval_move b 20 2 (by decide)) rfl
  have h10 := write_site (s := c) entry 10 image entry.running rfl 1 kind (eval_constant c 1 3 (by decide)) rfl
  have h11 := write_site (s := d) entry 11 image entry.running rfl 2 (BitVec.ofNat 64 length) (eval_constant d 2 56 (by decide)) rfl
  have bl (v : State) :
      (program s.pc).evalInst (.bl (-4320#64)) v = writeAt v 30 (v.pc + 4#64) (v.pc + (-4320#64)) := rfl
  have branch : (program s.pc).evalInst instructions[12]! (beforeAction s) = actionEntryState s := by
    rw [show instructions[12]! = .bl (-4320#64) from rfl, bl]
    rw [show (beforeAction s).pc = sitePC s.pc 12 from rfl]
    rw [site_advance, action_target]
    rfl
  have h12 := retire_body (current := beforeAction s) entry 12 image entry.running rfl branch
  exact (setup entry).append (h7.append (h8.append (h9.append (h10.append (h11.append h12)))))

end Discv5.EmitDone.ARM64
