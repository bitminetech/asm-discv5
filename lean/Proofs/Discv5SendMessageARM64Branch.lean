import Proofs.Discv5SendMessageARM64Status

namespace Discv5.SendMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation)
open Discv5.Action.ARM64 (move_gpr add_gpr)

set_option maxRecDepth 11000
set_option maxHeartbeats 1200000

def sessionTarget (status : Address) : Site := if status ≠ 0#64 then 29 else 47

def sessionBranchTrace (base : Address) := [mark base 28]

def sessionBranch (base : Address) (s : State) :=
  s.setPC (sitePC base (sessionTarget (s.readReg64 (.gpr 21#5))))

theorem session_branch {initial s : State} (entry : SaveEntry initial) (cursor : Cursor initial 28 s) :
    Replay initial.pc (continuation initial) s (sessionBranchTrace initial.pc) (sessionBranch initial.pc s) ∧
    Cursor initial (sessionTarget (s.readReg64 (.gpr 21#5))) (sessionBranch initial.pc s) := by
  have effect : (program initial.pc).evalInst instructions[(28 : Site).val]! s = sessionBranch initial.pc s := by
    change (if (s.readReg64 (.gpr 21#5) == 0#64) then s.setPC (s.pc + 76#64) else s.advancePC) = _
    unfold sessionBranch sessionTarget
    by_cases ok : s.readReg64 (.gpr 21#5) ≠ 0#64
    · rw [if_neg (by simp [ok]),if_pos ok]
      change s.setPC (s.pc+4#64) = _
      rw [cursor.pc,site_edge _ 28 29 _ rfl]
    · rw [if_pos (by simp [(show s.readReg64 (.gpr 21#5) = 0#64 from Classical.byContradiction ok)]),if_neg ok,cursor.pc,site_edge _ 28 47 _ rfl]
  have path := retire_at entry 28 cursor.image cursor.live cursor.pc effect
  have obs : observe s instructions[(28 : Site).val]! = mark initial.pc 28 :=
    congrArg (fun p => (⟨p,none,none⟩ : Access)) cursor.pc
  rw [obs] at path
  exact ⟨path,rfl,cursor.live,cursor.image⟩

def saveSlot (base : Address) (s : State) := update s 21 (s.readReg64 .x0) (sitePC base 28)

theorem save_slot {initial s : State} (entry : SaveEntry initial) (cursor : Cursor initial 27 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 27] (saveSlot initial.pc s) ∧
    Cursor initial 28 (saveSlot initial.pc s) :=
  cursor.reg (j := 28) entry 21 (s.readReg64 .x0) (move_gpr initial.pc s (.gpr 21#5) .x0) rfl rfl

end Discv5.SendMessage.ARM64
