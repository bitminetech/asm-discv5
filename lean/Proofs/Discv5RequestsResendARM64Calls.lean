import Proofs.Discv5RequestsResendARM64Jumps

namespace Discv5.RequestsResend.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

variable {initial s : State}

def nodeCall (base : Address) (s : State) :=
  let t := update s 0 (s.readReg64 (.gpr 20)) (sitePC base 22)
  let u := update t 1 (t.readReg64 (.gpr 19)) (sitePC base 23)
  let v := update u 2 32 (sitePC base 24)
  (v.writeReg64 .lr (sitePC base 25)).setPC (childPC base .equalBytes)

def nodeEvents (base : Address) : List Access :=
  [mark base 21,mark base 22,mark base 23,mark base 24]

theorem node_call (entry : SaveEntry initial) (cur : Cursor initial 21 s) :
    Replay initial.pc (continuation initial) s (nodeEvents initial.pc) (nodeCall initial.pc s) := by
  let t := update s 0 (s.readReg64 (.gpr 20)) (sitePC initial.pc 22)
  let u := update t 1 (t.readReg64 (.gpr 19)) (sitePC initial.pc 23)
  obtain ⟨r0,c1⟩ := cur.reg (j := 22) entry 0 (s.readReg64 (.gpr 20))
    (move_gpr initial.pc s (.gpr 0) (.gpr 20)) rfl rfl
  obtain ⟨r1,c2⟩ := c1.reg (j := 23) entry 1 (t.readReg64 (.gpr 19))
    (move_gpr initial.pc t (.gpr 1) (.gpr 19)) rfl rfl
  obtain ⟨r2,c3⟩ := c2.reg (j := 24) entry 2 32
    rfl rfl rfl
  have jump := node_jump entry c3
  exact r0.append (r1.append (r2.append jump))

def endpointCall (base : Address) (s : State) :=
  let t := update s 0 (s.readReg64 (.gpr 20)+72) (sitePC base 27)
  let u := update t 1 (t.readReg64 (.gpr 19)+72) (sitePC base 28)
  let v := update u 2 32 (sitePC base 29)
  (v.writeReg64 .lr (sitePC base 30)).setPC (childPC base .equalBytes)

def endpointEvents (base : Address) : List Access :=
  [mark base 26,mark base 27,mark base 28,mark base 29]

theorem endpoint_call (entry : SaveEntry initial) (cur : Cursor initial 26 s) :
    Replay initial.pc (continuation initial) s (endpointEvents initial.pc) (endpointCall initial.pc s) := by
  let t := update s 0 (s.readReg64 (.gpr 20)+72) (sitePC initial.pc 27)
  let u := update t 1 (t.readReg64 (.gpr 19)+72) (sitePC initial.pc 28)
  obtain ⟨r0,c1⟩ := cur.reg (j := 27) entry 0 (s.readReg64 (.gpr 20)+72)
    (add_imm initial.pc s (.gpr 0) (.gpr 20) 72) rfl rfl
  obtain ⟨r1,c2⟩ := c1.reg (j := 28) entry 1 (t.readReg64 (.gpr 19)+72)
    (add_imm initial.pc t (.gpr 1) (.gpr 19) 72) rfl rfl
  obtain ⟨r2,c3⟩ := c2.reg (j := 29) entry 2 32
    rfl rfl rfl
  have jump := endpoint_jump entry c3
  exact r0.append (r1.append (r2.append jump))

def messageCall (base : Address) (s : State) :=
  let t := update s 0 (s.readReg64 (.gpr 28)) (sitePC base 32)
  let u := update t 1 (t.readReg64 (.gpr 20)) (sitePC base 33)
  (u.writeReg64 .lr (sitePC base 34)).setPC (childPC base .message)

def messageEvents (base : Address) : List Access :=
  [mark base 31,mark base 32,mark base 33]

theorem message_call (entry : SaveEntry initial) (cur : Cursor initial 31 s) :
    Replay initial.pc (continuation initial) s (messageEvents initial.pc) (messageCall initial.pc s) := by
  let t := update s 0 (s.readReg64 (.gpr 28)) (sitePC initial.pc 32)
  obtain ⟨r0,c1⟩ := cur.reg (j := 32) entry 0 (s.readReg64 (.gpr 28))
    (move_gpr initial.pc s (.gpr 0) (.gpr 28)) rfl rfl
  obtain ⟨r1,c2⟩ := c1.reg (j := 33) entry 1 (t.readReg64 (.gpr 20))
    (move_gpr initial.pc t (.gpr 1) (.gpr 20)) rfl rfl
  have jump := message_jump entry c2
  exact r0.append (r1.append jump)

def sendCall (base : Address) (s : State) :=
  let t := update s 0 (s.readReg64 (.gpr 28)) (sitePC base 35)
  let u := update t 1 (t.readReg64 (.gpr 20)) (sitePC base 36)
  let v := update u 2 (u.readReg64 (.gpr 20)+72) (sitePC base 37)
  (v.writeReg64 .lr (sitePC base 38)).setPC (childPC base .send)

def sendEvents (base : Address) : List Access :=
  [mark base 34,mark base 35,mark base 36,mark base 37]

theorem send_call (entry : SaveEntry initial) (cur : Cursor initial 34 s) :
    Replay initial.pc (continuation initial) s (sendEvents initial.pc) (sendCall initial.pc s) := by
  let t := update s 0 (s.readReg64 (.gpr 28)) (sitePC initial.pc 35)
  let u := update t 1 (t.readReg64 (.gpr 20)) (sitePC initial.pc 36)
  obtain ⟨r0,c1⟩ := cur.reg (j := 35) entry 0 (s.readReg64 (.gpr 28))
    (move_gpr initial.pc s (.gpr 0) (.gpr 28)) rfl rfl
  obtain ⟨r1,c2⟩ := c1.reg (j := 36) entry 1 (t.readReg64 (.gpr 20))
    (move_gpr initial.pc t (.gpr 1) (.gpr 20)) rfl rfl
  obtain ⟨r2,c3⟩ := c2.reg (j := 37) entry 2 (u.readReg64 (.gpr 20)+72)
    (add_imm initial.pc u (.gpr 2) (.gpr 20) 72) rfl rfl
  have jump := send_jump entry c3
  exact r0.append (r1.append (r2.append jump))

def nonceCall (base : Address) (s : State) :=
  let t := update s 1 (s.readReg64 (.gpr 0)) (sitePC base 39)
  let u := update t 0 (t.readReg64 (.gpr 20)+112) (sitePC base 40)
  let v := update u 2 12 (sitePC base 41)
  (v.writeReg64 .lr (sitePC base 42)).setPC (childPC base .copy)

def nonceEvents (base : Address) : List Access :=
  [mark base 38,mark base 39,mark base 40,mark base 41]

theorem nonce_call (entry : SaveEntry initial) (cur : Cursor initial 38 s) :
    Replay initial.pc (continuation initial) s (nonceEvents initial.pc) (nonceCall initial.pc s) := by
  let t := update s 1 (s.readReg64 (.gpr 0)) (sitePC initial.pc 39)
  let u := update t 0 (t.readReg64 (.gpr 20)+112) (sitePC initial.pc 40)
  obtain ⟨r0,c1⟩ := cur.reg (j := 39) entry 1 (s.readReg64 (.gpr 0))
    (move_gpr initial.pc s (.gpr 1) (.gpr 0)) rfl rfl
  obtain ⟨r1,c2⟩ := c1.reg (j := 40) entry 0 (t.readReg64 (.gpr 20)+112)
    (add_imm initial.pc t (.gpr 0) (.gpr 20) 112) rfl rfl
  obtain ⟨r2,c3⟩ := c2.reg (j := 41) entry 2 12
    rfl rfl rfl
  have jump := nonce_jump entry c3
  exact r0.append (r1.append (r2.append jump))

end Discv5.RequestsResend.ARM64
