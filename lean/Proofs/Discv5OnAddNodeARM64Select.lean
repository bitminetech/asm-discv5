import Proofs.Discv5OnAddNodeARM64Prelude

namespace Discv5.OnAddNode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation)
open Discv5.Action.ARM64 (move_gpr add_gpr)

set_option maxRecDepth 11000
set_option maxHeartbeats 1200000

def statusTarget (status : Address) : Site := if status = 0#64 then 32 else 37

def selectTrace (base : Address) := [mark base 31]

def tested (base : Address) (s : State) :=
  s.setPC (sitePC base (statusTarget (s.readReg64 .x0)))

theorem select_run {initial s : State} (entry : SaveEntry initial) (cursor : Cursor initial 31 s) :
    Replay initial.pc (continuation initial) s (selectTrace initial.pc) (tested initial.pc s) ∧
    Cursor initial (statusTarget (s.readReg64 .x0)) (tested initial.pc s) := by
  have effect : (program initial.pc).evalInst instructions[(31 : Site).val]! s = tested initial.pc s := by
    change (if (s.readReg64 .x0 == 0#64) != true then s.setPC (s.pc + 24#64) else s.advancePC) = _
    unfold tested statusTarget
    by_cases ok : s.readReg64 .x0 = 0#64
    · rw [if_neg (by simp [ok]),if_pos ok]
      change s.setPC (s.pc+4#64) = _
      rw [cursor.pc,site_edge _ 31 32 _ rfl]
    · rw [if_pos (by simp [ok]),if_neg ok,cursor.pc,site_edge _ 31 37 _ rfl]
  have path := retire_at entry 31 cursor.image cursor.live cursor.pc effect
  have obs : observe s instructions[(31 : Site).val]! = mark initial.pc 31 :=
    congrArg (fun p => (⟨p,none,none⟩ : Access)) cursor.pc
  rw [obs] at path
  exact ⟨path,rfl,cursor.live,cursor.image⟩

def nodeTrace (base : Address) := [mark base 32,mark base 33,mark base 34,mark base 35,mark base 36]

def sendNode (l : Layout) (base : Address) (s : State) :=
  let a := (s.writeReg64 .x0 l.workspace.base).writeReg64 .x1 2264
  let b := (a.writeReg64 .x1 l.output.base).writeReg64 .x2 l.record.base
  (b.writeReg64 .lr (sitePC base 37)).setPC (childPC base .addNode)

theorem send_node {initial s : State} {l : Layout} (entry : SaveEntry initial)
    (cursor : Cursor initial 32 s) (work : s.readReg64 (.gpr 28) = l.workspace.base)
    (record : s.readReg64 (.gpr 21) = l.record.base) :
    Replay initial.pc (continuation initial) s (nodeTrace initial.pc) (sendNode l initial.pc s) := by
  obtain ⟨r32,c33⟩ := cursor.reg (j := 33) entry 0 l.workspace.base (by
    exact (move_gpr initial.pc _ .x0 (.gpr 28)).trans
      (congrArg (fun value => (State.writeReg64 _ .x0 value).advancePC) work)) rfl rfl
  obtain ⟨r33,c34⟩ := c33.reg (j := 34) entry 1 2264 rfl rfl rfl
  obtain ⟨r34,c35⟩ := c34.reg (j := 35) entry 1 l.output.base (by
    exact (add_gpr initial.pc _ .x1 (.gpr 28) .x1).trans
      (congrArg (fun value => (State.writeReg64 _ .x1 (value+2264#64)).advancePC) work)) rfl rfl
  obtain ⟨r35,c36⟩ := c35.reg (j := 36) entry 2 l.record.base (by
    exact (move_gpr initial.pc _ .x2 (.gpr 21)).trans
      (congrArg (fun value => (State.writeReg64 _ .x2 value).advancePC) record)) rfl rfl
  have r36 := c36.call (j := 37) entry .addNode (-9056) rfl rfl rfl
  have full := r32.append (r33.append (r34.append (r35.append r36)))
  simp only [sendNode,update,State.setPC,State.writeReg64] at full ⊢
  exact full

end Discv5.OnAddNode.ARM64
