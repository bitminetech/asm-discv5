import Proofs.Discv5RequestEndARM64Active

namespace Discv5.RequestEnd.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

private theorem keep {s : State} {base : Address} {i : Site} (before after : Address)
    (part : BitVec 16) (shift : Nat)
    (code : instructions[i.val]! = .moveWide .W64 .MOVK (.gpr 11) part shift)
    (atReg : s.readReg64 (.gpr 11) = before)
    (value : (before &&& (~~~(0xffff#64 <<< shift))) ||| (part.zeroExtend 64 <<< shift) = after) :
    (program base).evalInst instructions[i.val]! s = (s.writeReg64 (.gpr 11) after).advancePC := by
  rw [code]
  change (s.writeReg64 (.gpr 11) ((s.readReg64 (.gpr 11) &&& (~~~(0xffff#64 <<< shift))) |||
    (part.zeroExtend 64 <<< shift))).advancePC = _
  rw [atReg,value]

def table (base root : Address) (s : State) :=
  let t := update s 10 root (sitePC base 44)
  let u := update t 11 41392 (sitePC base 45)
  let v := update u 11 238000 (sitePC base 46)
  let w := update v 11 238000 (sitePC base 47)
  let x := update w 11 238000 (sitePC base 48)
  let y := update x 10 (root+238000) (sitePC base 49)
  y

def tableTrace (base work : Address) : List Access :=
  [⟨sitePC base 43,some (work+8#64,8),none⟩,mark base 44,mark base 45,mark base 46,mark base 47,mark base 48]

theorem table_run {initial s : State} {work root : Address}
    (entry : SaveEntry initial) (cur : Cursor initial 43 s)
    (arg : s.readReg64 (.gpr 28#5) = work)
    (grant : s.mem.canRead (work+8#64) 8 = true) (word : s.mem.read64 (work+8#64) = root) :
    Replay initial.pc (continuation initial) s (tableTrace initial.pc work) (table initial.pc root s) ∧
      Cursor initial 49 (table initial.pc root s) := by
  let t := update s 10 root (sitePC initial.pc 44)
  let u := update t 11 41392 (sitePC initial.pc 45)
  let v := update u 11 238000 (sitePC initial.pc 46)
  let w := update v 11 238000 (sitePC initial.pc 47)
  let x := update w 11 238000 (sitePC initial.pc 48)
  let y := update x 10 (root+238000) (sitePC initial.pc 49)
  let mode := AddrMode.Offset (.gpr 28) 8
  have addr : (evalAddrMode s mode).1 = work+8#64 := by
    simp [mode,evalAddrMode,arg]
  have load : (program initial.pc).evalInst instructions[43]! s = t := by
    change execInstWithSvc noSyscalls (.ldr .W64 .X64 false (.gpr 10) mode) s = _
    simp [execInstWithSvc,mode,evalAddrMode,checkAddrSPAligned,AddrMode.baseReg,
      checkRegSPAligned,MemWidth.bytes,Memory.readSized,State.writeReg,arg,grant,word]
    change update s 10 root (s.pc+4#64) = _
    rw [cur.pc,site_edge _ 43 44 4#64 rfl]
  have a := retire_at (current := s) entry 43 cur.image cur.live cur.pc load
  change Replay _ _ _ [⟨s.pc,some ((evalAddrMode s mode).1,8),none⟩] _ at a
  rw [cur.pc,addr] at a
  have ct : Cursor initial 44 t := ⟨rfl,cur.live,cur.image⟩
  obtain ⟨b,cu⟩ := ct.reg (j := 45) entry 11 41392 rfl rfl rfl
  obtain ⟨c,cv⟩ := cu.reg (j := 46) entry 11 238000
    (keep (i := 45) 41392 238000 3 16 rfl rfl rfl) rfl rfl
  obtain ⟨d,cw⟩ := cv.reg (j := 47) entry 11 238000
    (keep (i := 46) 238000 238000 0 32 rfl rfl rfl) rfl rfl
  obtain ⟨e,cx⟩ := cw.reg (j := 48) entry 11 238000
    (keep (i := 47) 238000 238000 0 48 rfl rfl rfl) rfl rfl
  obtain ⟨f,cy⟩ := cx.reg (j := 49) entry 10 (root+238000)
    (Discv5.Action.ARM64.add_gpr initial.pc x (.gpr 10) (.gpr 10) (.gpr 11)) rfl rfl
  exact ⟨a.append (b.append (c.append (d.append (e.append f)))),cy⟩

end Discv5.RequestEnd.ARM64
