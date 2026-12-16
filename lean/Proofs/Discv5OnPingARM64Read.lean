import Proofs.Discv5OnPingARM64Calls

namespace Discv5.OnPing.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.Action.ARM64 (load_gpr)

theorem Cursor.readAt {initial s : State} {i j : Site} (entry : SaveEntry initial)
    (cur : Cursor initial i s) (dst src : BitVec 5) (off origin value : Address)
    (op : instructions[i.val]! = .ldr .W64 .X64 false (.gpr dst) (.Offset (.gpr src) off))
    (edge : BitVec.ofNat 64 (4*i.val)+4#64 = BitVec.ofNat 64 (4*j.val))
    (arg : s.readReg64 (.gpr src) = origin) (grant : s.mem.canRead (origin+off) 8 = true)
    (word : s.mem.read64 (origin+off) = value) :
    let t := update s dst value (sitePC initial.pc j)
    Replay initial.pc (continuation initial) s [⟨sitePC initial.pc i,some (origin+off,8),none⟩] t ∧
    Cursor initial j t := by
  have readable : s.mem.canRead (s.readReg64 (.gpr src)+off) 8 = true := by rw [arg]; exact grant
  have effect : (program initial.pc).evalInst instructions[i.val]! s = update s dst value (sitePC initial.pc j) := by
    rw [op]
    change (Discv5.Action.ARM64.program initial.pc).evalInst
      (.ldr .W64 .X64 false (.gpr dst) (.Offset (.gpr src) off)) s = _
    rw [load_gpr _ _ _ _ _ readable,arg,word]
    change update s dst value (s.pc+4#64) = _
    rw [cur.pc,site_edge _ i j _ edge]
  have path := retire_at entry i cur.image cur.live cur.pc effect
  rw [op] at path
  change Replay _ _ _ [⟨s.pc,some (s.readReg64 (.gpr src)+off,8),none⟩] _ at path
  rw [cur.pc,arg] at path
  exact ⟨path,rfl,cur.live,cur.image⟩

end Discv5.OnPing.ARM64
