import Proofs.Discv5NodesSendARM64Advance

namespace Discv5.NodesSend.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def cell (work lo : Address) := work + 13408#64 + (lo <<< 3)
def readTrace (base work lo : Address) : List Access :=
  [mark base 21,mark base 22,⟨sitePC base 23,some (cell work lo,8),none⟩]

def picked (base work value : Address) (s : State) :=
  let t := update s 9 13408 (sitePC base 22)
  let u := update t 9 (work + 13408) (sitePC base 23)
  update u 1 value (sitePC base 24)

theorem read_run {initial s : State} {work lo value : Address}
    (entry : SaveEntry initial) (cur : Cursor initial 21 s)
    (arg : s.readReg64 (.gpr 28) = work) (idx : s.readReg64 (.gpr 19) = lo)
    (grant : s.mem.canRead (cell work lo) 8 = true)
    (word : s.mem.read64 (cell work lo) = value) :
    Replay initial.pc (continuation initial) s (readTrace initial.pc work lo) (picked initial.pc work value s) ∧
      Cursor initial 24 (picked initial.pc work value s) := by
  let t := update s 9 13408 (sitePC initial.pc 22)
  let u := update t 9 (work + 13408) (sitePC initial.pc 23)
  obtain ⟨a,ct⟩ := cur.reg (j := 22) entry 9 13408 rfl rfl rfl
  have add : (program initial.pc).evalInst instructions[22]! t =
      (t.writeReg64 (.gpr 9) (work+13408)).advancePC := by
    rw [← arg]
    exact Discv5.Action.ARM64.add_gpr initial.pc t (.gpr 9) (.gpr 28) (.gpr 9)
  obtain ⟨b,cu⟩ := ct.reg (j := 23) entry 9 (work+13408) add rfl rfl
  change Cursor initial 23 u at cu
  have ptr : u.readReg64 (.gpr 9#5) = work + 13408#64 := by
    rfl
  have ind : u.readReg64 (.gpr 19#5) = lo := by
    simpa [u,t,update,State.setPC,State.readReg64,State.writeReg64] using idx
  let mode := AddrMode.RegOffset (.gpr 9) (.gpr 19) .UXTX 3
  have addr : (evalAddrMode u mode).1 = cell work lo := by
    simp [mode,evalAddrMode,extendVal]
    rw [ptr,ind]
    rfl
  have load : (program initial.pc).evalInst instructions[23]! u = picked initial.pc work value s := by
    change execInstWithSvc noSyscalls (.ldr .W64 .X64 false (.gpr 1) mode) u =
      update u 1 value (sitePC initial.pc 24)
    have rd : u.mem.canRead (cell work lo) 8 = true := grant
    have data : u.mem.read64 (cell work lo) = value := word
    simp [execInstWithSvc,mode,evalAddrMode,extendVal,
      checkAddrSPAligned,AddrMode.baseReg,checkRegSPAligned,MemWidth.bytes,Memory.readSized,
      State.writeReg]
    rw [ptr,ind]
    unfold cell at rd data
    rw [rd,data,if_neg (by decide)]
    change update u 1 value (u.pc+4#64) = _
    rw [cu.pc,site_edge _ 23 24 4#64 rfl]
    rfl
  have c := retire_at (current := u) entry 23 cu.image cu.live cu.pc load
  change Replay _ _ _ [⟨u.pc,some ((evalAddrMode u mode).1,8),none⟩] _ at c
  rw [cu.pc,addr] at c
  exact ⟨a.append (b.append c),rfl,cur.live,cur.image⟩

end Discv5.NodesSend.ARM64
