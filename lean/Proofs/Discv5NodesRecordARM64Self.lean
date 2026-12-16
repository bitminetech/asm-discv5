import Proofs.Discv5NodesRecordARM64Requested

namespace Discv5.NodesRecord.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (load_gpr add_gpr)

set_option maxRecDepth 47000
set_option maxHeartbeats 3800000

def selfTarget (status : Address) : Site := if status = 0#64 then 80 else 112

def selfTrace (base : Address) := [mark base 79]

def selfStatus (base : Address) (s : State) :=
  s.setPC (sitePC base (selfTarget (s.readReg64 .x0)))

theorem self_branch {initial s : State} (entry : SaveEntry initial) (cursor : Cursor initial 79 s) :
    Replay initial.pc (continuation initial) s (selfTrace initial.pc) (selfStatus initial.pc s) ∧
    Cursor initial (selfTarget (s.readReg64 .x0)) (selfStatus initial.pc s) := by
  have effect : (program initial.pc).evalInst instructions[(79 : Site).val]! s = selfStatus initial.pc s := by
    change (if (s.readReg64 .x0 == 0#64) != true then s.setPC (s.pc + 132#64) else s.advancePC) = _
    unfold selfStatus selfTarget
    by_cases ok : s.readReg64 .x0 = 0#64
    · rw [if_neg (by simp [ok]),if_pos ok]
      change s.setPC (s.pc+4#64) = _
      rw [cursor.pc,site_edge _ 79 80 _ rfl]
    · rw [if_pos (by simp [ok]),if_neg ok,cursor.pc,site_edge _ 79 112 _ rfl]
  have path := retire_at entry 79 cursor.image cursor.live cursor.pc effect
  have obs : observe s instructions[(79 : Site).val]! = mark initial.pc 79 :=
    congrArg (fun p => (⟨p,none,none⟩ : Access)) cursor.pc
  rw [obs] at path
  exact ⟨path,rfl,cursor.live,cursor.image⟩

def equalTrace (l : Layout) (base : Address) : List Access :=
  [⟨sitePC base 73,some (l.workspace.base+8#64,8),none⟩,mark base 74,mark base 75,
    mark base 76,mark base 77,mark base 78]

def sendEqual (l : Layout) (base : Address) (s : State) :=
  let a := update s 9 l.state (sitePC base 74)
  let b := update a 0 (l.state+72#64) (sitePC base 75)
  let c := update b 1 2264 (sitePC base 76)
  let d := update c 1 l.output.base (sitePC base 77)
  let e := update d 2 32 (sitePC base 78)
  (e.writeReg64 .lr (sitePC base 79)).setPC (childPC base .equal)

theorem send_equal {initial s : State} {l : Layout} (entry : SaveEntry initial)
    (cursor : Cursor initial 73 s) (work : s.readReg64 (.gpr 28) = l.workspace.base)
    (grant : s.mem.canRead (l.workspace.base+8#64) 8 = true)
    (data : s.mem.read64 (l.workspace.base+8#64) = l.state) :
    Replay initial.pc (continuation initial) s (equalTrace l initial.pc) (sendEqual l initial.pc s) := by
  let a := update s 9 l.state (sitePC initial.pc 74)
  let b := update a 0 (l.state+72#64) (sitePC initial.pc 75)
  let c := update b 1 2264 (sitePC initial.pc 76)
  have load : (program initial.pc).evalInst instructions[73]! s = a := by
    change (Discv5.Action.ARM64.program initial.pc).evalInst
      (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 28) 8#64)) s = _
    rw [load_gpr _ _ _ _ _ (by rw [work]; exact grant),work,data]
    change (s.writeReg64 _ _).setPC (s.pc+4#64) = _
    rw [cursor.pc,site_edge _ 73 74 _ rfl]
    rfl
  have obs : observe s instructions[73]! = ⟨sitePC initial.pc 73,some (l.workspace.base+8#64,8),none⟩ := by
    change (⟨s.pc,some (s.readReg64 (.gpr 28)+8#64,8),none⟩ : Access) = _
    rw [work,cursor.pc]
  have r73 := retire_at entry 73 cursor.image cursor.live cursor.pc load
  change Replay _ _ s [observe s instructions[73]!] a at r73
  rw [obs] at r73
  have c74 : Cursor initial 74 a := ⟨rfl,cursor.live,cursor.image⟩
  obtain ⟨r74,c75⟩ := c74.reg (j := 75) entry 0 (l.state+72#64)
    (add_imm initial.pc a .x0 (.gpr 9) 72) rfl rfl
  obtain ⟨r75,c76⟩ := c75.reg (j := 76) entry 1 2264 rfl rfl rfl
  obtain ⟨r76,c77⟩ := c76.reg (j := 77) entry 1 l.output.base
    ((add_gpr initial.pc c .x1 (.gpr 28) .x1).trans
      (congrArg (fun x => (c.writeReg64 .x1 (x+2264#64)).advancePC) work)) rfl rfl
  obtain ⟨r77,c78⟩ := c77.reg (j := 78) entry 2 32 rfl rfl rfl
  have r78 := c78.call (j := 79) entry .equal (-15208) rfl rfl rfl
  exact r73.append (r74.append (r75.append (r76.append (r77.append r78))))

end Discv5.NodesRecord.ARM64
