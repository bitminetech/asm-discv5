import Proofs.Discv5SendMessageARM64Flag

namespace Discv5.SendMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def probeTrace (base : Address) := [mark base 64,mark base 65,mark base 66,mark base 67]

def sendProbe (base : Address) (s : State) :=
  let t65 := update s 0 (s.readReg64 (.gpr 23)) (sitePC base 65)
  let t66 := update t65 1 (s.readReg64 (.gpr 24)+24) (sitePC base 66)
  let t67 := update t66 2 4 (sitePC base 67)
  (t67.writeReg64 .lr (sitePC base 68)).setPC (childPC base .random)

theorem send_probe {initial s : State} (entry : SaveEntry initial) (c64 : Cursor initial 64 s) :
    Replay initial.pc (continuation initial) s (probeTrace initial.pc) (sendProbe initial.pc s) := by
  let t65 := update s 0 (s.readReg64 (.gpr 23)) (sitePC initial.pc 65)
  let t66 := update t65 1 (s.readReg64 (.gpr 24)+24) (sitePC initial.pc 66)
  obtain ⟨r64,c65⟩ := c64.reg (j := 65) entry 0 (s.readReg64 (.gpr 23))
    (move_gpr initial.pc s .x0 (.gpr 23)) rfl rfl
  obtain ⟨r65,c66⟩ := c65.reg (j := 66) entry 1 (s.readReg64 (.gpr 24)+24)
    (add_imm initial.pc t65 .x1 (.gpr 24) 24) rfl rfl
  obtain ⟨r66,c67⟩ := c66.reg (j := 67) entry 2 4
    rfl rfl rfl
  have r67 := c67.call (j := 68) entry .random (-9052) rfl rfl rfl
  exact r64.append (r65.append (r66.append (r67)))

def sendTrace (base : Address) := [mark base 82,mark base 83,mark base 84]

def sendSend (base : Address) (s : State) :=
  let t83 := update s 0 (s.readReg64 (.gpr 28)) (sitePC base 83)
  let t84 := update t83 1 (s.readReg64 (.gpr 20)) (sitePC base 84)
  (t84.writeReg64 .lr (sitePC base 85)).setPC (childPC base .send)

theorem send_send {initial s : State} (entry : SaveEntry initial) (c82 : Cursor initial 82 s) :
    Replay initial.pc (continuation initial) s (sendTrace initial.pc) (sendSend initial.pc s) := by
  let t83 := update s 0 (s.readReg64 (.gpr 28)) (sitePC initial.pc 83)
  obtain ⟨r82,c83⟩ := c82.reg (j := 83) entry 0 (s.readReg64 (.gpr 28))
    (move_gpr initial.pc s .x0 (.gpr 28)) rfl rfl
  obtain ⟨r83,c84⟩ := c83.reg (j := 84) entry 1 (s.readReg64 (.gpr 20))
    (move_gpr initial.pc t83 .x1 (.gpr 20)) rfl rfl
  have r84 := c84.call (j := 85) entry .send (-3328) rfl rfl rfl
  exact r82.append (r83.append (r84))

end Discv5.SendMessage.ARM64
