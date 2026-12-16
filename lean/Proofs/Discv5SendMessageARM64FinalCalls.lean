import Proofs.Discv5SendMessageARM64Flag

namespace Discv5.SendMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr add_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def keyTrace (base : Address) := [mark base 51,mark base 52,mark base 53,mark base 54,mark base 55]

def sendKey (base : Address) (s : State) :=
  let t52 := update s 0 (s.readReg64 (.gpr 23)) (sitePC base 52)
  let t53 := update t52 1 13064 (sitePC base 53)
  let t54 := update t53 1 (s.readReg64 (.gpr 28)+13064) (sitePC base 54)
  let t55 := update t54 2 16 (sitePC base 55)
  (t55.writeReg64 .lr (sitePC base 56)).setPC (childPC base .random)

theorem send_key {initial s : State} (entry : SaveEntry initial) (c51 : Cursor initial 51 s) :
    Replay initial.pc (continuation initial) s (keyTrace initial.pc) (sendKey initial.pc s) := by
  let t52 := update s 0 (s.readReg64 (.gpr 23)) (sitePC initial.pc 52)
  let t53 := update t52 1 13064 (sitePC initial.pc 53)
  obtain ⟨r51,c52⟩ := c51.reg (j := 52) entry 0 (s.readReg64 (.gpr 23))
    (move_gpr initial.pc s .x0 (.gpr 23)) rfl rfl
  obtain ⟨r52,c53⟩ := c52.reg (j := 53) entry 1 13064 rfl rfl rfl
  obtain ⟨r53,c54⟩ := c53.reg (j := 54) entry 1 (s.readReg64 (.gpr 28)+13064)
    (add_gpr initial.pc t53 .x1 (.gpr 28) .x1) rfl rfl
  obtain ⟨r54,c55⟩ := c54.reg (j := 55) entry 2 16 rfl rfl rfl
  have r55 := c55.call (j := 56) entry .random (-9004) rfl rfl rfl
  exact r51.append (r52.append (r53.append (r54.append r55)))

def encodeTrace (base : Address) := [mark base 78,mark base 79,mark base 80]

def sendEncode (base : Address) (s : State) :=
  let t79 := update s 0 (s.readReg64 (.gpr 22)) (sitePC base 79)
  let t80 := update t79 1 (s.readReg64 (.gpr 19)) (sitePC base 80)
  (t80.writeReg64 .lr (sitePC base 81)).setPC (childPC base .encode)

theorem send_encode {initial s : State} (entry : SaveEntry initial) (c78 : Cursor initial 78 s) :
    Replay initial.pc (continuation initial) s (encodeTrace initial.pc) (sendEncode initial.pc s) := by
  let t79 := update s 0 (s.readReg64 (.gpr 22)) (sitePC initial.pc 79)
  obtain ⟨r78,c79⟩ := c78.reg (j := 79) entry 0 (s.readReg64 (.gpr 22))
    (move_gpr initial.pc s .x0 (.gpr 22)) rfl rfl
  obtain ⟨r79,c80⟩ := c79.reg (j := 80) entry 1 (s.readReg64 (.gpr 19))
    (move_gpr initial.pc t79 .x1 (.gpr 19)) rfl rfl
  have r80 := c80.call (j := 81) entry .encode (-6176) rfl rfl rfl
  exact r78.append (r79.append (r80))

end Discv5.SendMessage.ARM64
