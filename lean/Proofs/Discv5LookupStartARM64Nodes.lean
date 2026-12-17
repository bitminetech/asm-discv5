import Proofs.Discv5LookupStartARM64Activate

namespace Discv5.LookupStart.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def nodes (base root : Address) (s : State) :=
  let t := update s 9 root (sitePC base 36)
  let y := update t 22 (root+2096) (sitePC base 37)
  let z := update y 23 442 (sitePC base 38)
  z

def nodesTrace (base work : Address) : List Access :=
  [⟨sitePC base 35,some (work+8#64,8),none⟩,mark base 36,mark base 37]

theorem nodes_run {initial s : State} {work root : Address}
    (entry : SaveEntry initial) (cur : Cursor initial 35 s)
    (arg : s.readReg64 (.gpr 28#5) = work)
    (grant : s.mem.canRead (work+8#64) 8 = true) (word : s.mem.read64 (work+8#64) = root) :
    Replay initial.pc (continuation initial) s (nodesTrace initial.pc work) (nodes initial.pc root s) ∧
      Cursor initial 38 (nodes initial.pc root s) := by
  let t := update s 9 root (sitePC initial.pc 36)
  let u := update t 10 41392 (sitePC initial.pc 11)
  let v := update u 10 238000 (sitePC initial.pc 12)
  let w := update v 10 238000 (sitePC initial.pc 13)
  let x := update w 10 238000 (sitePC initial.pc 14)
  let y := update x 20 (root+238000) (sitePC initial.pc 15)
  let z := update y 21 4 (sitePC initial.pc 38)
  let mode := AddrMode.Offset (.gpr 28) 8
  have addr : (evalAddrMode s mode).1 = work+8#64 := by
    simp [mode,evalAddrMode,arg]
  have load : (program initial.pc).evalInst instructions[35]! s = t := by
    change execInstWithSvc noSyscalls (.ldr .W64 .X64 false (.gpr 9) mode) s = _
    simp [execInstWithSvc,mode,evalAddrMode,checkAddrSPAligned,AddrMode.baseReg,
      checkRegSPAligned,MemWidth.bytes,Memory.readSized,State.writeReg,arg,grant,word]
    change update s 9 root (s.pc+4#64) = _
    rw [cur.pc,site_edge _ 35 36 4#64 rfl]
  have a := retire_at (current := s) entry 35 cur.image cur.live cur.pc load
  change Replay _ _ _ [⟨s.pc,some ((evalAddrMode s mode).1,8),none⟩] _ at a
  rw [cur.pc,addr] at a
  have ct : Cursor initial 36 t := ⟨rfl,cur.live,cur.image⟩
  obtain ⟨b,cu⟩ := ct.reg (j := 37) entry 22 (root+2096)
    (add_imm initial.pc t (.gpr 22) (.gpr 9) 2096) rfl rfl
  obtain ⟨c,cv⟩ := cu.reg (j := 38) entry 23 442 rfl rfl rfl
  exact ⟨a.append (b.append c),cv⟩

end Discv5.LookupStart.ARM64
