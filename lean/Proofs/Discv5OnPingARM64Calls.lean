import Proofs.Discv5OnPingARM64Prepare

namespace Discv5.OnPing.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

variable {initial s : State}

def fieldCall (base : Address) (s : State) :=
  let t := update s 28 (s.readReg64 (.gpr 0)) (sitePC base 8)
  let u := update t 1 1 (sitePC base 9)
  (u.writeReg64 .lr (sitePC base 10)).setPC (childPC base .field)

def fieldEvents (base : Address) : List Access :=
  [mark base 7,mark base 8,mark base 9]

theorem field_call (entry : SaveEntry initial) (cur : Cursor initial 7 s) :
    Replay initial.pc (continuation initial) s (fieldEvents initial.pc) (fieldCall initial.pc s) := by
  obtain ⟨r0,c1⟩ := cur.reg (j := 8) entry 28 (s.readReg64 (.gpr 0))
    (move_gpr initial.pc s (.gpr 28) (.gpr 0)) rfl rfl
  obtain ⟨r1,c2⟩ := c1.reg (j := 9) entry 1 1
    rfl rfl rfl
  have jump := c2.call (j := 10) entry .field (-740) rfl rfl rfl
  exact r0.append (r1.append jump)

def uintCall (base : Address) (s : State) :=
  let t := update s 1 (s.readReg64 (.gpr 0)) (sitePC base 11)
  let u := update t 0 (t.readReg64 (.gpr 28)) (sitePC base 12)
  (u.writeReg64 .lr (sitePC base 13)).setPC (childPC base .uint)

def uintEvents (base : Address) : List Access :=
  [mark base 10,mark base 11,mark base 12]

theorem uint_call (entry : SaveEntry initial) (cur : Cursor initial 10 s) :
    Replay initial.pc (continuation initial) s (uintEvents initial.pc) (uintCall initial.pc s) := by
  let t := update s 1 (s.readReg64 (.gpr 0)) (sitePC initial.pc 11)
  obtain ⟨r0,c1⟩ := cur.reg (j := 11) entry 1 (s.readReg64 (.gpr 0))
    (move_gpr initial.pc s (.gpr 1) (.gpr 0)) rfl rfl
  obtain ⟨r1,c2⟩ := c1.reg (j := 12) entry 0 (t.readReg64 (.gpr 28))
    (move_gpr initial.pc t (.gpr 0) (.gpr 28)) rfl rfl
  have jump := c2.call (j := 13) entry .uint (-672) rfl rfl rfl
  exact r0.append (r1.append jump)

def identifierCall (base : Address) (s : State) :=
  let t := update s 20 (s.readReg64 (.gpr 28)+32) (sitePC base 15)
  let u := update t 0 (t.readReg64 (.gpr 28)) (sitePC base 16)
  (u.writeReg64 .lr (sitePC base 17)).setPC (childPC base .identifier)

def identifierEvents (base : Address) : List Access :=
  [mark base 14,mark base 15,mark base 16]

theorem identifier_call (entry : SaveEntry initial) (cur : Cursor initial 14 s) :
    Replay initial.pc (continuation initial) s (identifierEvents initial.pc) (identifierCall initial.pc s) := by
  let t := update s 20 (s.readReg64 (.gpr 28)+32) (sitePC initial.pc 15)
  obtain ⟨r0,c1⟩ := cur.reg (j := 15) entry 20 (s.readReg64 (.gpr 28)+32)
    (add_imm initial.pc s (.gpr 20) (.gpr 28) 32) rfl rfl
  obtain ⟨r1,c2⟩ := c1.reg (j := 16) entry 0 (t.readReg64 (.gpr 28))
    (move_gpr initial.pc t (.gpr 0) (.gpr 28)) rfl rfl
  have jump := c2.call (j := 17) entry .identifier (-144) rfl rfl rfl
  exact r0.append (r1.append jump)

def replyCall (base : Address) (s : State) :=
  let t := update s 2 (s.readReg64 (.gpr 0)) (sitePC base 30)
  let u := update t 0 (t.readReg64 (.gpr 28)) (sitePC base 31)
  let v := update u 1 2 (sitePC base 32)
  (v.writeReg64 .lr (sitePC base 33)).setPC (childPC base .reply)

def replyEvents (base : Address) : List Access :=
  [mark base 29,mark base 30,mark base 31,mark base 32]

theorem reply_call (entry : SaveEntry initial) (cur : Cursor initial 29 s) :
    Replay initial.pc (continuation initial) s (replyEvents initial.pc) (replyCall initial.pc s) := by
  let t := update s 2 (s.readReg64 (.gpr 0)) (sitePC initial.pc 30)
  let u := update t 0 (t.readReg64 (.gpr 28)) (sitePC initial.pc 31)
  obtain ⟨r0,c1⟩ := cur.reg (j := 30) entry 2 (s.readReg64 (.gpr 0))
    (move_gpr initial.pc s (.gpr 2) (.gpr 0)) rfl rfl
  obtain ⟨r1,c2⟩ := c1.reg (j := 31) entry 0 (t.readReg64 (.gpr 28))
    (move_gpr initial.pc t (.gpr 0) (.gpr 28)) rfl rfl
  obtain ⟨r2,c3⟩ := c2.reg (j := 32) entry 1 2
    rfl rfl rfl
  have jump := c3.call (j := 33) entry .reply (-288) rfl rfl rfl
  exact r0.append (r1.append (r2.append jump))

end Discv5.OnPing.ARM64
