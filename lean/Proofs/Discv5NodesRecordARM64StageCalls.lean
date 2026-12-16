import Proofs.Discv5NodesRecordARM64SelfLoan

namespace Discv5.NodesRecord.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr add_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def identifierTrace (base : Address) := [mark base 80,mark base 81,mark base 82,mark base 83,mark base 84,mark base 85,mark base 86]

def sendIdentifier (l : Layout) (base : Address) (s : State) :=
  let t81 := update s 22 13168#64 (sitePC base 81)
  let t82 := update t81 22 l.view.base (sitePC base 82)
  let t83 := update t82 0 l.view.base (sitePC base 83)
  let t84 := update t83 1 2264#64 (sitePC base 84)
  let t85 := update t84 1 l.output.base (sitePC base 85)
  let t86 := update t85 2 32#64 (sitePC base 86)
  (t86.writeReg64 .lr (sitePC base 87)).setPC (childPC base .copy)

theorem send_identifier {initial s : State} {l : Layout} (entry : SaveEntry initial)
    (cursor : Cursor initial 80 s)
    (work : s.readReg64 (.gpr 28) = l.workspace.base) :
    Replay initial.pc (continuation initial) s (identifierTrace initial.pc) (sendIdentifier l initial.pc s) := by
  let t81 := update s 22 13168#64 (sitePC initial.pc 81)
  let t82 := update t81 22 l.view.base (sitePC initial.pc 82)
  let t83 := update t82 0 l.view.base (sitePC initial.pc 83)
  let t84 := update t83 1 2264#64 (sitePC initial.pc 84)
  let t85 := update t84 1 l.output.base (sitePC initial.pc 85)
  obtain ⟨r80,c81⟩ := cursor.reg (j := 81) entry 22 13168#64 rfl rfl rfl
  obtain ⟨r81,c82⟩ := c81.reg (j := 82) entry 22 l.view.base
    ((add_gpr initial.pc t81 (.gpr 22) (.gpr 28) (.gpr 22)).trans
      (congrArg (fun x => (t81.writeReg64 (.gpr 22) (x+13168#64)).advancePC) work)) rfl rfl
  obtain ⟨r82,c83⟩ := c82.reg (j := 83) entry 0 l.view.base
    (move_gpr initial.pc t82 .x0 (.gpr 22)) rfl rfl
  obtain ⟨r83,c84⟩ := c83.reg (j := 84) entry 1 2264#64 rfl rfl rfl
  obtain ⟨r84,c85⟩ := c84.reg (j := 85) entry 1 l.output.base
    ((add_gpr initial.pc t84 .x1 (.gpr 28) .x1).trans
      (congrArg (fun x => (t84.writeReg64 .x1 (x+2264#64)).advancePC) work)) rfl rfl
  obtain ⟨r85,c86⟩ := c85.reg (j := 86) entry 2 32#64 rfl rfl rfl
  have r86 := c86.call (j := 87) entry .copy (-15336) rfl rfl rfl
  exact r80.append (r81.append (r82.append (r83.append (r84.append (r85.append r86)))))

def keyTrace (base : Address) := [mark base 87,mark base 88,mark base 89,mark base 90,mark base 91]

def sendKey (l : Layout) (base : Address) (s : State) :=
  let t88 := update s 0 (l.view.base+32#64) (sitePC base 88)
  let t89 := update t88 1 2296#64 (sitePC base 89)
  let t90 := update t89 1 (l.workspace.base+2296#64) (sitePC base 90)
  let t91 := update t90 2 33#64 (sitePC base 91)
  (t91.writeReg64 .lr (sitePC base 92)).setPC (childPC base .copy)

theorem send_key {initial s : State} {l : Layout} (entry : SaveEntry initial)
    (cursor : Cursor initial 87 s)
    (work : s.readReg64 (.gpr 28) = l.workspace.base)
    (buffer : s.readReg64 (.gpr 22) = l.view.base) :
    Replay initial.pc (continuation initial) s (keyTrace initial.pc) (sendKey l initial.pc s) := by
  let t88 := update s 0 (l.view.base+32#64) (sitePC initial.pc 88)
  let t89 := update t88 1 2296#64 (sitePC initial.pc 89)
  let t90 := update t89 1 (l.workspace.base+2296#64) (sitePC initial.pc 90)
  obtain ⟨r87,c88⟩ := cursor.reg (j := 88) entry 0 (l.view.base+32#64)
    ((add_imm initial.pc s .x0 (.gpr 22) 32).trans
      (congrArg (fun x => (s.writeReg64 .x0 (x+32#64)).advancePC) buffer)) rfl rfl
  obtain ⟨r88,c89⟩ := c88.reg (j := 89) entry 1 2296#64 rfl rfl rfl
  obtain ⟨r89,c90⟩ := c89.reg (j := 90) entry 1 (l.workspace.base+2296#64)
    ((add_gpr initial.pc t89 .x1 (.gpr 28) .x1).trans
      (congrArg (fun x => (t89.writeReg64 .x1 (x+2296#64)).advancePC) work)) rfl rfl
  obtain ⟨r90,c91⟩ := c90.reg (j := 91) entry 2 33#64 rfl rfl rfl
  have r91 := c91.call (j := 92) entry .copy (-15356) rfl rfl rfl
  exact r87.append (r88.append (r89.append (r90.append r91)))

end Discv5.NodesRecord.ARM64
