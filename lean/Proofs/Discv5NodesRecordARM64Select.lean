import Proofs.Discv5NodesRecordARM64Prelude

namespace Discv5.NodesRecord.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation)
open Discv5.Action.ARM64 (move_gpr add_gpr)

set_option maxRecDepth 47000
set_option maxHeartbeats 3800000

def statusTarget (status : Address) : Site := if status = 0#64 then 50 else 112

def selectTrace (base : Address) := [mark base 49]

def selectedStatus (base : Address) (s : State) :=
  s.setPC (sitePC base (statusTarget (s.readReg64 .x0)))

theorem select_run {initial s : State} (entry : SaveEntry initial) (cursor : Cursor initial 49 s) :
    Replay initial.pc (continuation initial) s (selectTrace initial.pc) (selectedStatus initial.pc s) ∧
    Cursor initial (statusTarget (s.readReg64 .x0)) (selectedStatus initial.pc s) := by
  have effect : (program initial.pc).evalInst instructions[(49 : Site).val]! s = selectedStatus initial.pc s := by
    change (if (s.readReg64 .x0 == 0#64) != true then s.setPC (s.pc + 252#64) else s.advancePC) = _
    unfold selectedStatus statusTarget
    by_cases ok : s.readReg64 .x0 = 0#64
    · rw [if_neg (by simp [ok]),if_pos ok]
      change s.setPC (s.pc+4#64) = _
      rw [cursor.pc,site_edge _ 49 50 _ rfl]
    · rw [if_pos (by simp [ok]),if_neg ok,cursor.pc,site_edge _ 49 112 _ rfl]
  have path := retire_at entry 49 cursor.image cursor.live cursor.pc effect
  have obs : observe s instructions[(49 : Site).val]! = mark initial.pc 49 :=
    congrArg (fun p => (⟨p,none,none⟩ : Access)) cursor.pc
  rw [obs] at path
  exact ⟨path,rfl,cursor.live,cursor.image⟩

def endpointTrace (base : Address) := [mark base 50,mark base 51,mark base 52,mark base 53,mark base 54]

def sendEndpoint (l : Layout) (base : Address) (s : State) :=
  let a := (s.writeReg64 .x0 2264).writeReg64 .x0 l.output.base
  let b := (a.writeReg64 .x1 13240).writeReg64 .x1 (l.workspace.base+13240#64)
  (b.writeReg64 .lr (sitePC base 55)).setPC (childPC base .endpoint)

theorem send_endpoint {initial s : State} {l : Layout} (entry : SaveEntry initial)
    (cursor : Cursor initial 50 s) (work : s.readReg64 (.gpr 28) = l.workspace.base) :
    Replay initial.pc (continuation initial) s (endpointTrace initial.pc) (sendEndpoint l initial.pc s) := by
  obtain ⟨r50,c51⟩ := cursor.reg (j := 51) entry 0 2264 rfl rfl rfl
  obtain ⟨r51,c52⟩ := c51.reg (j := 52) entry 0 l.output.base (by
    exact (add_gpr initial.pc _ .x0 (.gpr 28) .x0).trans
      (congrArg (fun value => (State.writeReg64 _ .x0 (value+2264#64)).advancePC) work)) rfl rfl
  obtain ⟨r52,c53⟩ := c52.reg (j := 53) entry 1 13240 rfl rfl rfl
  obtain ⟨r53,c54⟩ := c53.reg (j := 54) entry 1 (l.workspace.base+13240#64) (by
    exact (add_gpr initial.pc _ .x1 (.gpr 28) .x1).trans
      (congrArg (fun value => (State.writeReg64 _ .x1 (value+13240#64)).advancePC) work)) rfl rfl
  have r54 := c54.call (j := 55) entry .endpoint (-8552) rfl rfl rfl
  have full := r50.append (r51.append (r52.append (r53.append r54)))
  simp only [sendEndpoint,update,State.setPC,State.writeReg64] at full ⊢
  exact full

end Discv5.NodesRecord.ARM64
