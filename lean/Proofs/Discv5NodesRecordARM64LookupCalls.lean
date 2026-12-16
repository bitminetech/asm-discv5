import Proofs.Discv5NodesRecordARM64SelfLoan

namespace Discv5.NodesRecord.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr add_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def findTrace (base : Address) := [mark base 93,mark base 94,mark base 95]

def sendFind (l : Layout) (base : Address) (s : State) :=
  let t94 := update s 0 l.lookup (sitePC base 94)
  let t95 := update t94 1 l.view.base (sitePC base 95)
  (t95.writeReg64 .lr (sitePC base 96)).setPC (childPC base .find)

theorem send_find {initial s : State} {l : Layout} (entry : SaveEntry initial)
    (cursor : Cursor initial 93 s)
    (row : s.readReg64 (.gpr 21) = l.lookup)
    (buffer : s.readReg64 (.gpr 22) = l.view.base) :
    Replay initial.pc (continuation initial) s (findTrace initial.pc) (sendFind l initial.pc s) := by
  let t94 := update s 0 l.lookup (sitePC initial.pc 94)
  obtain ⟨r93,c94⟩ := cursor.reg (j := 94) entry 0 l.lookup
    ((move_gpr initial.pc s .x0 (.gpr 21)).trans
      (congrArg (fun x => (s.writeReg64 .x0 x).advancePC) row)) rfl rfl
  obtain ⟨r94,c95⟩ := c94.reg (j := 95) entry 1 l.view.base
    ((move_gpr initial.pc t94 .x1 (.gpr 22)).trans
      (congrArg (fun x => (t94.writeReg64 .x1 x).advancePC) buffer)) rfl rfl
  have r95 := c95.call (j := 96) entry .find (-3820) rfl rfl rfl
  exact r93.append (r94.append r95)

def emitTrace (base : Address) := [mark base 97,mark base 98]

def sendEmit (l : Layout) (base : Address) (s : State) :=
  let t98 := update s 0 l.workspace.base (sitePC base 98)
  (t98.writeReg64 .lr (sitePC base 99)).setPC (childPC base .emit)

theorem send_emit {initial s : State} {l : Layout} (entry : SaveEntry initial)
    (cursor : Cursor initial 97 s)
    (work : s.readReg64 (.gpr 28) = l.workspace.base) :
    Replay initial.pc (continuation initial) s (emitTrace initial.pc) (sendEmit l initial.pc s) := by
  obtain ⟨r97,c98⟩ := cursor.reg (j := 98) entry 0 l.workspace.base
    ((move_gpr initial.pc s .x0 (.gpr 28)).trans
      (congrArg (fun x => (s.writeReg64 .x0 x).advancePC) work)) rfl rfl
  have r98 := c98.call (j := 99) entry .emit (-4888) rfl rfl rfl
  exact r97.append r98

def insertTrace (base : Address) := [mark base 102,mark base 103,mark base 104,mark base 105]

def sendInsert (l : Layout) (base : Address) (s : State) :=
  let t103 := update s 0 l.workspace.base (sitePC base 103)
  let t104 := update t103 1 l.lookup (sitePC base 104)
  let t105 := update t104 2 l.view.base (sitePC base 105)
  (t105.writeReg64 .lr (sitePC base 106)).setPC (childPC base .insert)

theorem send_insert {initial s : State} {l : Layout} (entry : SaveEntry initial)
    (cursor : Cursor initial 102 s)
    (work : s.readReg64 (.gpr 28) = l.workspace.base)
    (row : s.readReg64 (.gpr 21) = l.lookup)
    (buffer : s.readReg64 (.gpr 22) = l.view.base) :
    Replay initial.pc (continuation initial) s (insertTrace initial.pc) (sendInsert l initial.pc s) := by
  let t103 := update s 0 l.workspace.base (sitePC initial.pc 103)
  let t104 := update t103 1 l.lookup (sitePC initial.pc 104)
  obtain ⟨r102,c103⟩ := cursor.reg (j := 103) entry 0 l.workspace.base
    ((move_gpr initial.pc s .x0 (.gpr 28)).trans
      (congrArg (fun x => (s.writeReg64 .x0 x).advancePC) work)) rfl rfl
  obtain ⟨r103,c104⟩ := c103.reg (j := 104) entry 1 l.lookup
    ((move_gpr initial.pc t103 .x1 (.gpr 21)).trans
      (congrArg (fun x => (t103.writeReg64 .x1 x).advancePC) row)) rfl rfl
  obtain ⟨r104,c105⟩ := c104.reg (j := 105) entry 2 l.view.base
    ((move_gpr initial.pc t104 .x2 (.gpr 22)).trans
      (congrArg (fun x => (t104.writeReg64 .x2 x).advancePC) buffer)) rfl rfl
  have r105 := c105.call (j := 106) entry .insert (-3636) rfl rfl rfl
  exact r102.append (r103.append (r104.append r105))

def addTrace (base : Address) := [mark base 106,mark base 107,mark base 108,mark base 109,mark base 110,mark base 111]

def sendAdd (l : Layout) (base : Address) (s : State) :=
  let t107 := update s 0 l.workspace.base (sitePC base 107)
  let t108 := update t107 1 2264#64 (sitePC base 108)
  let t109 := update t108 1 l.output.base (sitePC base 109)
  let t110 := update t109 2 10688#64 (sitePC base 110)
  let t111 := update t110 2 l.record.base (sitePC base 111)
  (t111.writeReg64 .lr (sitePC base 112)).setPC (childPC base .addNode)

theorem send_add {initial s : State} {l : Layout} (entry : SaveEntry initial)
    (cursor : Cursor initial 106 s)
    (work : s.readReg64 (.gpr 28) = l.workspace.base) :
    Replay initial.pc (continuation initial) s (addTrace initial.pc) (sendAdd l initial.pc s) := by
  let t107 := update s 0 l.workspace.base (sitePC initial.pc 107)
  let t108 := update t107 1 2264#64 (sitePC initial.pc 108)
  let t109 := update t108 1 l.output.base (sitePC initial.pc 109)
  let t110 := update t109 2 10688#64 (sitePC initial.pc 110)
  obtain ⟨r106,c107⟩ := cursor.reg (j := 107) entry 0 l.workspace.base
    ((move_gpr initial.pc s .x0 (.gpr 28)).trans
      (congrArg (fun x => (s.writeReg64 .x0 x).advancePC) work)) rfl rfl
  obtain ⟨r107,c108⟩ := c107.reg (j := 108) entry 1 2264#64 rfl rfl rfl
  obtain ⟨r108,c109⟩ := c108.reg (j := 109) entry 1 l.output.base
    ((add_gpr initial.pc t108 .x1 (.gpr 28) .x1).trans
      (congrArg (fun x => (t108.writeReg64 .x1 (x+2264#64)).advancePC) work)) rfl rfl
  obtain ⟨r109,c110⟩ := c109.reg (j := 110) entry 2 10688#64 rfl rfl rfl
  obtain ⟨r110,c111⟩ := c110.reg (j := 111) entry 2 l.record.base
    ((add_gpr initial.pc t110 .x2 (.gpr 28) .x2).trans
      (congrArg (fun x => (t110.writeReg64 .x2 (x+10688#64)).advancePC) work)) rfl rfl
  have r111 := c111.call (j := 112) entry .addNode (-6668) rfl rfl rfl
  exact r106.append (r107.append (r108.append (r109.append (r110.append r111))))

end Discv5.NodesRecord.ARM64
