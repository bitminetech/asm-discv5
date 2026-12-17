import Proofs.Discv5LookupAdvanceARM64Active

namespace Discv5.LookupAdvance.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

private theorem keep {s : State} {base : Address} {i : Site} (before after : Address)
    (part : BitVec 16) (shift : Nat)
    (code : instructions[i.val]! = .moveWide .W64 .MOVK (.gpr 10) part shift)
    (atReg : s.readReg64 (.gpr 10) = before)
    (value : (before &&& (~~~(0xffff#64 <<< shift))) ||| (part.zeroExtend 64 <<< shift) = after) :
    (program base).evalInst instructions[i.val]! s = (s.writeReg64 (.gpr 10) after).advancePC := by
  rw [code]
  change (s.writeReg64 (.gpr 10) ((s.readReg64 (.gpr 10) &&& (~~~(0xffff#64 <<< shift))) |||
    (part.zeroExtend 64 <<< shift))).advancePC = _
  rw [atReg,value]

def table (base root : Address) (s : State) :=
  let t := update s 9 root (sitePC base 12)
  let u := update t 10 41392 (sitePC base 13)
  let v := update u 10 238000 (sitePC base 14)
  let w := update v 10 238000 (sitePC base 15)
  let x := update w 10 238000 (sitePC base 16)
  let y := update x 9 (root+238000) (sitePC base 17)
  y

def tableTrace (base work : Address) : List Access :=
  [⟨sitePC base 11,some (work+8#64,8),none⟩,mark base 12,mark base 13,mark base 14,mark base 15,mark base 16]

theorem table_run {initial s : State} {work root : Address}
    (entry : SaveEntry initial) (cur : Cursor initial 11 s)
    (arg : s.readReg64 (.gpr 28#5) = work)
    (grant : s.mem.canRead (work+8#64) 8 = true) (word : s.mem.read64 (work+8#64) = root) :
    Replay initial.pc (continuation initial) s (tableTrace initial.pc work) (table initial.pc root s) ∧
      Cursor initial 17 (table initial.pc root s) := by
  let t := update s 9 root (sitePC initial.pc 12)
  let u := update t 10 41392 (sitePC initial.pc 13)
  let v := update u 10 238000 (sitePC initial.pc 14)
  let w := update v 10 238000 (sitePC initial.pc 15)
  let x := update w 10 238000 (sitePC initial.pc 16)
  let y := update x 9 (root+238000) (sitePC initial.pc 17)
  let mode := AddrMode.Offset (.gpr 28) 8
  have addr : (evalAddrMode s mode).1 = work+8#64 := by
    simp [mode,evalAddrMode,arg]
  have load : (program initial.pc).evalInst instructions[11]! s = t := by
    change execInstWithSvc noSyscalls (.ldr .W64 .X64 false (.gpr 9) mode) s = _
    simp [execInstWithSvc,mode,evalAddrMode,checkAddrSPAligned,AddrMode.baseReg,
      checkRegSPAligned,MemWidth.bytes,Memory.readSized,State.writeReg,arg,grant,word]
    change update s 9 root (s.pc+4#64) = _
    rw [cur.pc,site_edge _ 11 12 4#64 rfl]
  have a := retire_at (current := s) entry 11 cur.image cur.live cur.pc load
  change Replay _ _ _ [⟨s.pc,some ((evalAddrMode s mode).1,8),none⟩] _ at a
  rw [cur.pc,addr] at a
  have ct : Cursor initial 12 t := ⟨rfl,cur.live,cur.image⟩
  obtain ⟨b,cu⟩ := ct.reg (j := 13) entry 10 41392 rfl rfl rfl
  obtain ⟨c,cv⟩ := cu.reg (j := 14) entry 10 238000
    (keep (i := 13) 41392 238000 3 16 rfl rfl rfl) rfl rfl
  obtain ⟨d,cw⟩ := cv.reg (j := 15) entry 10 238000
    (keep (i := 14) 238000 238000 0 32 rfl rfl rfl) rfl rfl
  obtain ⟨e,cx⟩ := cw.reg (j := 16) entry 10 238000
    (keep (i := 15) 238000 238000 0 48 rfl rfl rfl) rfl rfl
  obtain ⟨f,cy⟩ := cx.reg (j := 17) entry 9 (root+238000)
    (Discv5.Action.ARM64.add_gpr initial.pc x (.gpr 9) (.gpr 9) (.gpr 10)) rfl rfl
  exact ⟨a.append (b.append (c.append (d.append (e.append f)))),cy⟩

end Discv5.LookupAdvance.ARM64
