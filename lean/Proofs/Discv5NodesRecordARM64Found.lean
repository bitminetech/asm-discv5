import Proofs.Discv5NodesRecordARM64LookupCalls

namespace Discv5.NodesRecord.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (load_gpr)

set_option maxRecDepth 47000
set_option maxHeartbeats 3800000


def countTrace (l : Layout) (base : Address) : List Access :=
  [⟨sitePC base 99,some (l.found.base,8),none⟩,mark base 100,
   ⟨sitePC base 101,none,some (l.found.base,8)⟩]

def counted (l : Layout) (base n : Address) (s : State) :=
  let a := update s 9 n (sitePC base 100)
  let b := update a 9 (n+1#64) (sitePC base 101)
  putWord b (sitePC base 102) l.found.base (n+1#64)

theorem count_run {initial s : State} {l : Layout} {n : Address} (entry : SaveEntry initial)
    (cursor : Cursor initial 99 s) (lookup : s.readReg64 (.gpr 21) = l.lookup)
    (grant : s.mem.canRead l.found.base 8 = true)
    (data : s.mem.read64 l.found.base = n)
    (write : s.mem.canWrite l.found.base 8 = true)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains (l.found.base + BitVec.ofNat 64 z)) :
    Replay initial.pc (continuation initial) s (countTrace l initial.pc) (counted l initial.pc n s) ∧
    Cursor initial 102 (counted l initial.pc n s) := by
  let a := update s 9 n (sitePC initial.pc 100)
  have addr : s.readReg64 (.gpr 21)+40#64 = l.found.base := by rw [lookup]; rfl
  have load : (program initial.pc).evalInst instructions[99]! s = a := by
    change (Discv5.Action.ARM64.program initial.pc).evalInst
      (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 21) 40#64)) s = _
    rw [load_gpr _ _ _ _ _ (by rw [addr]; exact grant),addr,data]
    change (s.writeReg64 _ _).setPC (s.pc+4#64) = _
    rw [cursor.pc,site_edge _ 99 100 _ rfl]
    rfl
  have obs : observe s instructions[99]! = ⟨sitePC initial.pc 99,some (l.found.base,8),none⟩ := by
    change (⟨s.pc,some (s.readReg64 (.gpr 21)+40#64,8),none⟩ : Access) = _
    rw [addr,cursor.pc]
  have r99 := retire_at entry 99 cursor.image cursor.live cursor.pc load
  change Replay _ _ s [observe s instructions[99]!] a at r99
  rw [obs] at r99
  have c100 : Cursor initial 100 a := ⟨rfl,cursor.live,cursor.image⟩
  obtain ⟨r100,c101⟩ := c100.reg (j := 101) entry 9 (n+1#64)
    (add_imm initial.pc a (.gpr 9) (.gpr 9) 1) rfl rfl
  obtain ⟨r101,c102⟩ := c101.store (j := 102) entry 9 21 40 l.found.base (n+1#64)
    addr rfl rfl rfl write sep
  exact ⟨r99.append (r100.append r101),c102⟩

end Discv5.NodesRecord.ARM64
