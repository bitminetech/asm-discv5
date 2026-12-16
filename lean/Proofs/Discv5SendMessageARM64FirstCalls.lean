import Proofs.Discv5SendMessageARM64Flag

namespace Discv5.SendMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def ivTrace (base : Address) := [mark base 15,mark base 16,mark base 17,mark base 18]

def sendIv (base : Address) (s : State) :=
  let t16 := update s 0 (s.readReg64 (.gpr 23)) (sitePC base 16)
  let t17 := update t16 1 (s.readReg64 (.gpr 22)+0) (sitePC base 17)
  let t18 := update t17 2 16 (sitePC base 18)
  (t18.writeReg64 .lr (sitePC base 19)).setPC (childPC base .random)

theorem send_iv {initial s : State} (entry : SaveEntry initial) (c15 : Cursor initial 15 s) :
    Replay initial.pc (continuation initial) s (ivTrace initial.pc) (sendIv initial.pc s) := by
  let t16 := update s 0 (s.readReg64 (.gpr 23)) (sitePC initial.pc 16)
  let t17 := update t16 1 (s.readReg64 (.gpr 22)+0) (sitePC initial.pc 17)
  obtain ⟨r15,c16⟩ := c15.reg (j := 16) entry 0 (s.readReg64 (.gpr 23))
    (move_gpr initial.pc s .x0 (.gpr 23)) rfl rfl
  obtain ⟨r16,c17⟩ := c16.reg (j := 17) entry 1 (s.readReg64 (.gpr 22)+0)
    (add_imm initial.pc t16 .x1 (.gpr 22) 0) rfl rfl
  obtain ⟨r17,c18⟩ := c17.reg (j := 18) entry 2 16
    rfl rfl rfl
  have r18 := c18.call (j := 19) entry .random (-8856) rfl rfl rfl
  exact r15.append (r16.append (r17.append (r18)))

def sourceTrace (base : Address) := [mark base 19,mark base 20,mark base 21,mark base 22]

def sendSource (base : Address) (s : State) :=
  let t20 := update s 0 (s.readReg64 (.gpr 22)+40) (sitePC base 20)
  let t21 := update t20 1 (s.readReg64 (.gpr 23)+72) (sitePC base 21)
  let t22 := update t21 2 32 (sitePC base 22)
  (t22.writeReg64 .lr (sitePC base 23)).setPC (childPC base .copy)

theorem send_source {initial s : State} (entry : SaveEntry initial) (c19 : Cursor initial 19 s) :
    Replay initial.pc (continuation initial) s (sourceTrace initial.pc) (sendSource initial.pc s) := by
  let t20 := update s 0 (s.readReg64 (.gpr 22)+40) (sitePC initial.pc 20)
  let t21 := update t20 1 (s.readReg64 (.gpr 23)+72) (sitePC initial.pc 21)
  obtain ⟨r19,c20⟩ := c19.reg (j := 20) entry 0 (s.readReg64 (.gpr 22)+40)
    (add_imm initial.pc s .x0 (.gpr 22) 40) rfl rfl
  obtain ⟨r20,c21⟩ := c20.reg (j := 21) entry 1 (s.readReg64 (.gpr 23)+72)
    (add_imm initial.pc t20 .x1 (.gpr 23) 72) rfl rfl
  obtain ⟨r21,c22⟩ := c21.reg (j := 22) entry 2 32
    rfl rfl rfl
  have r22 := c22.call (j := 23) entry .copy (-9592) rfl rfl rfl
  exact r19.append (r20.append (r21.append (r22)))

def findTrace (base : Address) := [mark base 23,mark base 24,mark base 25,mark base 26]

def sendFind (base : Address) (s : State) :=
  let t24 := update s 0 (s.readReg64 (.gpr 28)) (sitePC base 24)
  let t25 := update t24 1 (s.readReg64 (.gpr 19)) (sitePC base 25)
  let t26 := update t25 2 (s.readReg64 (.gpr 20)) (sitePC base 26)
  (t26.writeReg64 .lr (sitePC base 27)).setPC (childPC base .find)

theorem send_find {initial s : State} (entry : SaveEntry initial) (c23 : Cursor initial 23 s) :
    Replay initial.pc (continuation initial) s (findTrace initial.pc) (sendFind initial.pc s) := by
  let t24 := update s 0 (s.readReg64 (.gpr 28)) (sitePC initial.pc 24)
  let t25 := update t24 1 (s.readReg64 (.gpr 19)) (sitePC initial.pc 25)
  obtain ⟨r23,c24⟩ := c23.reg (j := 24) entry 0 (s.readReg64 (.gpr 28))
    (move_gpr initial.pc s .x0 (.gpr 28)) rfl rfl
  obtain ⟨r24,c25⟩ := c24.reg (j := 25) entry 1 (s.readReg64 (.gpr 19))
    (move_gpr initial.pc t24 .x1 (.gpr 19)) rfl rfl
  obtain ⟨r25,c26⟩ := c25.reg (j := 26) entry 2 (s.readReg64 (.gpr 20))
    (move_gpr initial.pc t25 .x2 (.gpr 20)) rfl rfl
  have r26 := c26.call (j := 27) entry .find (-2824) rfl rfl rfl
  exact r23.append (r24.append (r25.append (r26)))

end Discv5.SendMessage.ARM64
