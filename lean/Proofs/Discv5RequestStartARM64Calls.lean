import Proofs.Discv5RequestStartARM64Jumps

namespace Discv5.RequestStart.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

variable {initial s : State}

def clearCall (base : Address) (s : State) :=
  let t := update s 0 (s.readReg64 (.gpr 23)) (sitePC base 27)
  let u := update t 1 152 (sitePC base 28)
  (u.writeReg64 .lr (sitePC base 29)).setPC (childPC base .zero)

def clearEvents (base : Address) : List Access :=
  [mark base 26,mark base 27,mark base 28]

theorem clear_call (entry : SaveEntry initial) (cur : Cursor initial 26 s) :
    Replay initial.pc (continuation initial) s (clearEvents initial.pc) (clearCall initial.pc s) := by
  let t := update s 0 (s.readReg64 (.gpr 23)) (sitePC initial.pc 27)
  obtain ⟨r0,c1⟩ := cur.reg (j := 27) entry 0 (s.readReg64 (.gpr 23))
    (move_gpr initial.pc s (.gpr 0) (.gpr 23)) rfl rfl
  obtain ⟨r1,c2⟩ := c1.reg (j := 28) entry 1 152
    rfl rfl rfl
  have jump := clear_jump entry c2
  exact r0.append (r1.append jump)

def nodeCall (base : Address) (s : State) :=
  let t := update s 0 (s.readReg64 (.gpr 23)) (sitePC base 30)
  let u := update t 1 (t.readReg64 (.gpr 19)) (sitePC base 31)
  let v := update u 2 104 (sitePC base 32)
  (v.writeReg64 .lr (sitePC base 33)).setPC (childPC base .copy)

def nodeEvents (base : Address) : List Access :=
  [mark base 29,mark base 30,mark base 31,mark base 32]

theorem node_call (entry : SaveEntry initial) (cur : Cursor initial 29 s) :
    Replay initial.pc (continuation initial) s (nodeEvents initial.pc) (nodeCall initial.pc s) := by
  let t := update s 0 (s.readReg64 (.gpr 23)) (sitePC initial.pc 30)
  let u := update t 1 (t.readReg64 (.gpr 19)) (sitePC initial.pc 31)
  obtain ⟨r0,c1⟩ := cur.reg (j := 30) entry 0 (s.readReg64 (.gpr 23))
    (move_gpr initial.pc s (.gpr 0) (.gpr 23)) rfl rfl
  obtain ⟨r1,c2⟩ := c1.reg (j := 31) entry 1 (t.readReg64 (.gpr 19))
    (move_gpr initial.pc t (.gpr 1) (.gpr 19)) rfl rfl
  obtain ⟨r2,c3⟩ := c2.reg (j := 32) entry 2 104
    rfl rfl rfl
  have jump := node_jump entry c3
  exact r0.append (r1.append (r2.append jump))

def messageCall (base : Address) (s : State) :=
  let t := update s 0 (s.readReg64 (.gpr 28)) (sitePC base 53)
  let u := update t 1 (t.readReg64 (.gpr 23)) (sitePC base 54)
  (u.writeReg64 .lr (sitePC base 55)).setPC (childPC base .message)

def messageEvents (base : Address) : List Access :=
  [mark base 52,mark base 53,mark base 54]

theorem message_call (entry : SaveEntry initial) (cur : Cursor initial 52 s) :
    Replay initial.pc (continuation initial) s (messageEvents initial.pc) (messageCall initial.pc s) := by
  let t := update s 0 (s.readReg64 (.gpr 28)) (sitePC initial.pc 53)
  obtain ⟨r0,c1⟩ := cur.reg (j := 53) entry 0 (s.readReg64 (.gpr 28))
    (move_gpr initial.pc s (.gpr 0) (.gpr 28)) rfl rfl
  obtain ⟨r1,c2⟩ := c1.reg (j := 54) entry 1 (t.readReg64 (.gpr 23))
    (move_gpr initial.pc t (.gpr 1) (.gpr 23)) rfl rfl
  have jump := message_jump entry c2
  exact r0.append (r1.append jump)

def sendCall (base : Address) (s : State) :=
  let t := update s 0 (s.readReg64 (.gpr 28)) (sitePC base 56)
  let u := update t 1 (t.readReg64 (.gpr 23)) (sitePC base 57)
  let v := update u 2 (u.readReg64 (.gpr 23)+72) (sitePC base 58)
  (v.writeReg64 .lr (sitePC base 59)).setPC (childPC base .send)

def sendEvents (base : Address) : List Access :=
  [mark base 55,mark base 56,mark base 57,mark base 58]

theorem send_call (entry : SaveEntry initial) (cur : Cursor initial 55 s) :
    Replay initial.pc (continuation initial) s (sendEvents initial.pc) (sendCall initial.pc s) := by
  let t := update s 0 (s.readReg64 (.gpr 28)) (sitePC initial.pc 56)
  let u := update t 1 (t.readReg64 (.gpr 23)) (sitePC initial.pc 57)
  obtain ⟨r0,c1⟩ := cur.reg (j := 56) entry 0 (s.readReg64 (.gpr 28))
    (move_gpr initial.pc s (.gpr 0) (.gpr 28)) rfl rfl
  obtain ⟨r1,c2⟩ := c1.reg (j := 57) entry 1 (t.readReg64 (.gpr 23))
    (move_gpr initial.pc t (.gpr 1) (.gpr 23)) rfl rfl
  obtain ⟨r2,c3⟩ := c2.reg (j := 58) entry 2 (u.readReg64 (.gpr 23)+72)
    (add_imm initial.pc u (.gpr 2) (.gpr 23) 72) rfl rfl
  have jump := send_jump entry c3
  exact r0.append (r1.append (r2.append jump))

def nonceCall (base : Address) (s : State) :=
  let t := update s 1 (s.readReg64 (.gpr 0)) (sitePC base 60)
  let u := update t 0 (t.readReg64 (.gpr 23)+112) (sitePC base 61)
  let v := update u 2 12 (sitePC base 62)
  (v.writeReg64 .lr (sitePC base 63)).setPC (childPC base .copy)

def nonceEvents (base : Address) : List Access :=
  [mark base 59,mark base 60,mark base 61,mark base 62]

theorem nonce_call (entry : SaveEntry initial) (cur : Cursor initial 59 s) :
    Replay initial.pc (continuation initial) s (nonceEvents initial.pc) (nonceCall initial.pc s) := by
  let t := update s 1 (s.readReg64 (.gpr 0)) (sitePC initial.pc 60)
  let u := update t 0 (t.readReg64 (.gpr 23)+112) (sitePC initial.pc 61)
  obtain ⟨r0,c1⟩ := cur.reg (j := 60) entry 1 (s.readReg64 (.gpr 0))
    (move_gpr initial.pc s (.gpr 1) (.gpr 0)) rfl rfl
  obtain ⟨r1,c2⟩ := c1.reg (j := 61) entry 0 (t.readReg64 (.gpr 23)+112)
    (add_imm initial.pc t (.gpr 0) (.gpr 23) 112) rfl rfl
  obtain ⟨r2,c3⟩ := c2.reg (j := 62) entry 2 12
    rfl rfl rfl
  have jump := nonce_jump entry c3
  exact r0.append (r1.append (r2.append jump))

end Discv5.RequestStart.ARM64
