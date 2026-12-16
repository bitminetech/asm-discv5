import Proofs.Discv5SendMessageARM64Flag

namespace Discv5.SendMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def countTrace (base : Address) := [mark base 35,mark base 36,mark base 37,mark base 38]

def sendCount (base : Address) (s : State) :=
  let t36 := update s 0 (s.readReg64 (.gpr 22)+16) (sitePC base 36)
  let t37 := update t36 1 (s.readReg64 (.gpr 9)) (sitePC base 37)
  let t38 := update t37 2 4 (sitePC base 38)
  (t38.writeReg64 .lr (sitePC base 39)).setPC (childPC base .storeBE)

theorem send_count {initial s : State} (entry : SaveEntry initial) (c35 : Cursor initial 35 s) :
    Replay initial.pc (continuation initial) s (countTrace initial.pc) (sendCount initial.pc s) := by
  let t36 := update s 0 (s.readReg64 (.gpr 22)+16) (sitePC initial.pc 36)
  let t37 := update t36 1 (s.readReg64 (.gpr 9)) (sitePC initial.pc 37)
  obtain ⟨r35,c36⟩ := c35.reg (j := 36) entry 0 (s.readReg64 (.gpr 22)+16)
    (add_imm initial.pc s .x0 (.gpr 22) 16) rfl rfl
  obtain ⟨r36,c37⟩ := c36.reg (j := 37) entry 1 (s.readReg64 (.gpr 9))
    (move_gpr initial.pc t36 .x1 (.gpr 9)) rfl rfl
  obtain ⟨r37,c38⟩ := c37.reg (j := 38) entry 2 4
    rfl rfl rfl
  have r38 := c38.call (j := 39) entry .storeBE (-9416) rfl rfl rfl
  exact r35.append (r36.append (r37.append (r38)))

def suffixTrace (base : Address) := [mark base 39,mark base 40,mark base 41,mark base 42]

def sendSuffix (base : Address) (s : State) :=
  let t40 := update s 0 (s.readReg64 (.gpr 23)) (sitePC base 40)
  let t41 := update t40 1 (s.readReg64 (.gpr 22)+20) (sitePC base 41)
  let t42 := update t41 2 8 (sitePC base 42)
  (t42.writeReg64 .lr (sitePC base 43)).setPC (childPC base .random)

theorem send_suffix {initial s : State} (entry : SaveEntry initial) (c39 : Cursor initial 39 s) :
    Replay initial.pc (continuation initial) s (suffixTrace initial.pc) (sendSuffix initial.pc s) := by
  let t40 := update s 0 (s.readReg64 (.gpr 23)) (sitePC initial.pc 40)
  let t41 := update t40 1 (s.readReg64 (.gpr 22)+20) (sitePC initial.pc 41)
  obtain ⟨r39,c40⟩ := c39.reg (j := 40) entry 0 (s.readReg64 (.gpr 23))
    (move_gpr initial.pc s .x0 (.gpr 23)) rfl rfl
  obtain ⟨r40,c41⟩ := c40.reg (j := 41) entry 1 (s.readReg64 (.gpr 22)+20)
    (add_imm initial.pc t40 .x1 (.gpr 22) 20) rfl rfl
  obtain ⟨r41,c42⟩ := c41.reg (j := 42) entry 2 8
    rfl rfl rfl
  have r42 := c42.call (j := 43) entry .random (-8952) rfl rfl rfl
  exact r39.append (r40.append (r41.append (r42)))

def nonceTrace (base : Address) := [mark base 47,mark base 48,mark base 49,mark base 50]

def sendNonce (base : Address) (s : State) :=
  let t48 := update s 0 (s.readReg64 (.gpr 23)) (sitePC base 48)
  let t49 := update t48 1 (s.readReg64 (.gpr 22)+16) (sitePC base 49)
  let t50 := update t49 2 12 (sitePC base 50)
  (t50.writeReg64 .lr (sitePC base 51)).setPC (childPC base .random)

theorem send_nonce {initial s : State} (entry : SaveEntry initial) (c47 : Cursor initial 47 s) :
    Replay initial.pc (continuation initial) s (nonceTrace initial.pc) (sendNonce initial.pc s) := by
  let t48 := update s 0 (s.readReg64 (.gpr 23)) (sitePC initial.pc 48)
  let t49 := update t48 1 (s.readReg64 (.gpr 22)+16) (sitePC initial.pc 49)
  obtain ⟨r47,c48⟩ := c47.reg (j := 48) entry 0 (s.readReg64 (.gpr 23))
    (move_gpr initial.pc s .x0 (.gpr 23)) rfl rfl
  obtain ⟨r48,c49⟩ := c48.reg (j := 49) entry 1 (s.readReg64 (.gpr 22)+16)
    (add_imm initial.pc t48 .x1 (.gpr 22) 16) rfl rfl
  obtain ⟨r49,c50⟩ := c49.reg (j := 50) entry 2 12
    rfl rfl rfl
  have r50 := c50.call (j := 51) entry .random (-8984) rfl rfl rfl
  exact r47.append (r48.append (r49.append (r50)))

end Discv5.SendMessage.ARM64
