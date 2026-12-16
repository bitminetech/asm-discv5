import Proofs.Discv5NodesRecordARM64Fill

namespace Discv5.NodesRecord.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (load_gpr add_gpr sub_gpr move_gpr)

set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

def handoffTrace (base item : Address) : List Access :=
  [⟨sitePC base 33,some (item+8#64,8),none⟩, mark base 34, mark base 35,
    mark base 36, mark base 37, mark base 38, mark base 39, mark base 40]

def handoff (s : State) (base work record offset width size : Address) :=
  let a := update s 1 offset (sitePC base 34)
  let b := update a 17 9408 (sitePC base 35)
  let c := update b 1 (offset+9408#64) (sitePC base 36)
  let d := update c 1 (offset+9408#64+work) (sitePC base 37)
  let e := update d 1 (offset+9408#64+work-width) (sitePC base 38)
  let f := update e 0 (record+24#64) (sitePC base 39)
  let g := update f 2 size (sitePC base 40)
  (g.writeReg64 .lr (sitePC base 41)).setPC (childPC base .copy)

theorem handoff_run {s initial : State} (entry : SaveEntry initial) (start : Cursor initial 33 s)
    {item work record offset width size : Address}
    (arg : s.readReg64 (.gpr 19) = item) (workspace : s.readReg64 (.gpr 28) = work)
    (recBase : s.readReg64 (.gpr 22) = record) (len : s.readReg64 (.gpr 24) = size)
    (pre : s.readReg64 (.gpr 23) = width)
    (grant : s.mem.canRead (item+8#64) 8 = true)
    (data : s.mem.read64 (item+8#64) = offset) :
    Replay initial.pc (continuation initial) s (handoffTrace initial.pc item)
      (handoff s initial.pc work record offset width size) := by
  let a := update s 1 offset (sitePC initial.pc 34)
  let b := update a 17 9408 (sitePC initial.pc 35)
  let c := update b 1 (offset+9408#64) (sitePC initial.pc 36)
  let d := update c 1 (offset+9408#64+work) (sitePC initial.pc 37)
  let e := update d 1 (offset+9408#64+work-width) (sitePC initial.pc 38)
  let f := update e 0 (record+24#64) (sitePC initial.pc 39)
  have load : (program initial.pc).evalInst instructions[33]! s = a := by
    change (Discv5.Action.ARM64.program initial.pc).evalInst
      (.ldr .W64 .X64 false .x1 (.Offset (.gpr 19) 8#64)) s = _
    rw [load_gpr _ _ _ _ _ (by rw [arg]; exact grant),arg,data]
    change (s.writeReg64 _ _).setPC (s.pc+4#64) = _
    rw [start.pc,site_edge _ 33 34 _ rfl]
    rfl
  have obs : observe s instructions[33]! = ⟨sitePC initial.pc 33,some (item+8#64,8),none⟩ := by
    change (⟨s.pc,some (s.readReg64 (.gpr 19)+8#64,8),none⟩ : Access) = _
    rw [arg,start.pc]
  have r33 := retire_at entry 33 start.image start.live start.pc load
  change Replay _ _ s [observe s instructions[33]!] a at r33
  rw [obs] at r33
  have c34 : Cursor initial 34 a := ⟨rfl,start.live,start.image⟩
  obtain ⟨r34,c35⟩ := c34.reg (j := 35) entry 17 9408 rfl rfl rfl
  obtain ⟨r35,c36⟩ := c35.reg (j := 36) entry 1 (offset+9408#64)
    (add_gpr initial.pc b .x1 .x1 (.gpr 17)) rfl rfl
  obtain ⟨r36,c37⟩ := c36.reg (j := 37) entry 1 (offset+9408#64+work)
    ((add_gpr initial.pc c .x1 .x1 (.gpr 28)).trans
      (congrArg (fun x => (c.writeReg64 .x1 (offset+9408#64+x)).advancePC) workspace)) rfl rfl
  obtain ⟨r37,c38⟩ := c37.reg (j := 38) entry 1 (offset+9408#64+work-width)
    ((sub_gpr initial.pc d .x1 .x1 (.gpr 23)).trans
      (congrArg (fun x => (d.writeReg64 .x1 (offset+9408#64+work-x)).advancePC) pre)) rfl rfl
  obtain ⟨r38,c39⟩ := c38.reg (j := 39) entry 0 (record+24#64)
    ((add_imm initial.pc e .x0 (.gpr 22) 24).trans
      (congrArg (fun x => (e.writeReg64 .x0 (x+24#64)).advancePC) recBase)) rfl rfl
  obtain ⟨r39,c40⟩ := c39.reg (j := 40) entry 2 size
    ((move_gpr initial.pc f .x2 (.gpr 24)).trans
      (congrArg (fun x => (f.writeReg64 .x2 x).advancePC) len)) rfl rfl
  have r40 := c40.call (j := 41) entry .copy (-15152) rfl rfl rfl
  have path := r33.append (r34.append (r35.append (r36.append (r37.append (r38.append (r39.append r40))))))
  exact path

end Discv5.NodesRecord.ARM64
