import Proofs.Discv5SendMessageARM64FinalCalls

namespace Discv5.SendMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (load_gpr add_gpr)

set_option maxRecDepth 47000
set_option maxHeartbeats 3800000

def statusTarget (status : Address) : Site := if status = 0#64 then 82 else 85

def statusTrace (base : Address) := [mark base 81]

def statusBranch (base : Address) (s : State) :=
  s.setPC (sitePC base (statusTarget (s.readReg64 .x0)))

theorem status_branch {initial s : State} (entry : SaveEntry initial) (cursor : Cursor initial 81 s) :
    Replay initial.pc (continuation initial) s (statusTrace initial.pc) (statusBranch initial.pc s) ∧
    Cursor initial (statusTarget (s.readReg64 .x0)) (statusBranch initial.pc s) := by
  have effect : (program initial.pc).evalInst instructions[(81 : Site).val]! s = statusBranch initial.pc s := by
    change (if (s.readReg64 .x0 == 0#64) != true then s.setPC (s.pc + 16#64) else s.advancePC) = _
    unfold statusBranch statusTarget
    by_cases ok : s.readReg64 .x0 = 0#64
    · rw [if_neg (by simp [ok]),if_pos ok]
      change s.setPC (s.pc+4#64) = _
      rw [cursor.pc,site_edge _ 81 82 _ rfl]
    · rw [if_pos (by simp [ok]),if_neg ok,cursor.pc,site_edge _ 81 85 _ rfl]
  have path := retire_at entry 81 cursor.image cursor.live cursor.pc effect
  have obs : observe s instructions[(81 : Site).val]! = mark initial.pc 81 :=
    congrArg (fun p => (⟨p,none,none⟩ : Access)) cursor.pc
  rw [obs] at path
  exact ⟨path,rfl,cursor.live,cursor.image⟩

def returnPtr (base : Address) (s : State) :=
  update s 0 (s.readReg64 (.gpr 22) + 16) (sitePC base 86)

theorem nonce_pointer {initial s : State} (entry : SaveEntry initial) (cursor : Cursor initial 85 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 85] (returnPtr initial.pc s) ∧
    Cursor initial 86 (returnPtr initial.pc s) :=
  cursor.reg (j := 86) entry 0 (s.readReg64 (.gpr 22)+16)
    (add_imm initial.pc s .x0 (.gpr 22) 16) rfl rfl

end Discv5.SendMessage.ARM64
