import Proofs.Discv5NodesRecordARM64Gate

namespace Discv5.NodesRecord.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation)
open Discv5.Action.ARM64 (add_gpr load_gpr)
open Discv5.Model.Closer.ARM64 (compareFlags)

set_option maxRecDepth 30000
set_option maxHeartbeats 2500000

def portTarget (port : Address) : Site := if 1024 < port.toNat then 61 else 112

def portTrace (base work : Address) : List Access :=
  [mark base 56,mark base 57,⟨sitePC base 58,some (work+13240#64,8),none⟩,mark base 59,mark base 60]

def portState (s : State) (base work port : Address) :=
  let a := update s 9 13240 (sitePC base 57)
  let b := update a 9 (work+13240#64) (sitePC base 58)
  let c := update b 9 port (sitePC base 59)
  (c.setPState (compareFlags port 1024#64)).setPC (sitePC base (portTarget port))

theorem port_run {initial s : State} {work port : Address} (entry : SaveEntry initial)
    (cursor : Cursor initial 56 s) (workspace : s.readReg64 (.gpr 28) = work)
    (grant : s.mem.canRead (work+13240#64) 8 = true)
    (data : s.mem.read64 (work+13240#64) = port) :
    Replay initial.pc (continuation initial) s (portTrace initial.pc work) (portState s initial.pc work port) ∧
    Cursor initial (portTarget port) (portState s initial.pc work port) := by
  let a := update s 9 13240 (sitePC initial.pc 57)
  let b := update a 9 (work+13240#64) (sitePC initial.pc 58)
  let c := update b 9 port (sitePC initial.pc 59)
  let d := (c.setPState (compareFlags port 1024#64)).setPC (sitePC initial.pc 60)
  obtain ⟨r56,c57⟩ := cursor.reg (j := 57) entry 9 13240 rfl rfl rfl
  obtain ⟨r57,c58⟩ := c57.reg (j := 58) entry 9 (work+13240#64)
    ((add_gpr initial.pc a (.gpr 9) (.gpr 28) (.gpr 9)).trans
      (congrArg (fun x => (a.writeReg64 (.gpr 9) (x+13240#64)).advancePC) workspace)) rfl rfl
  have read : b.mem.canRead (b.readReg64 (.gpr 9)+0#64) 8 = true := by rw [BitVec.add_zero]; exact grant
  have word : b.mem.read64 (b.readReg64 (.gpr 9)+0#64) = port := by rw [BitVec.add_zero]; exact data
  have load : (program initial.pc).evalInst instructions[58]! b = c := by
    change (Discv5.Action.ARM64.program initial.pc).evalInst
      (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 9) 0#64)) b = _
    rw [load_gpr _ _ _ _ _ read,word]
    change (b.writeReg64 _ _).setPC (b.pc+4#64) = _
    rw [show b.pc = sitePC initial.pc 58 from rfl,site_edge _ 58 59 _ rfl]
    rfl
  have obs : observe b instructions[58]! = ⟨sitePC initial.pc 58,some (work+13240#64,8),none⟩ := by
    change (⟨b.pc,some (b.readReg64 (.gpr 9)+0#64,8),none⟩ : Access) = _
    rw [BitVec.add_zero]
    rfl
  have r58 := retire_at (current := b) entry 58 c58.image c58.live c58.pc load
  change Replay _ _ b [observe b instructions[58]!] c at r58
  rw [obs] at r58
  have cmp : (program initial.pc).evalInst instructions[59]! c = d := by
    change (c.setPState (compareFlags port 1024#64)).setPC (c.pc+4#64) = _
    rw [show c.pc = sitePC initial.pc 59 from rfl,site_edge _ 59 60 _ rfl]
  have r59 := retire_at (current := c) entry 59 cursor.image cursor.live rfl cmp
  have branch : (program initial.pc).evalInst instructions[60]! d = portState s initial.pc work port := by
    change (if !(ConditionHolds .HI (compareFlags port 1024#64)) then d.setPC (d.pc+208#64)
      else d.setPC (d.pc+4#64)) = d.setPC (sitePC initial.pc (portTarget port))
    rw [ChallengeFind.ARM64.compare_hi,show d.pc = sitePC initial.pc 60 from rfl]
    change (if !decide (1024 < port.toNat) then _ else _) = _
    by_cases high : 1024 < port.toNat
    · rw [if_neg (by simp [high]),portTarget,if_pos high,site_edge _ 60 61 _ rfl]
    · rw [if_pos (by simp [high]),portTarget,if_neg high,site_edge _ 60 112 _ rfl]
  have r60 := retire_at (current := d) entry 60 cursor.image cursor.live rfl branch
  exact ⟨r56.append (r57.append (r58.append (r59.append r60))),rfl,cursor.live,cursor.image⟩

end Discv5.NodesRecord.ARM64
