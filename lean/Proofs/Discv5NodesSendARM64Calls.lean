import Proofs.Discv5NodesSendARM64Prepare

namespace Discv5.NodesSend.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

variable {initial s : State}

def identifierCall (base : Address) (s : State) :=
  let t := update s 28 (s.readReg64 (.gpr 0)) (sitePC base 8)
  let u := update t 19 (t.readReg64 (.gpr 1)) (sitePC base 9)
  let v := update u 20 (u.readReg64 (.gpr 2)) (sitePC base 10)
  let w := update v 21 (v.readReg64 (.gpr 3)) (sitePC base 11)
  let z := update w 22 (w.readReg64 (.gpr 4)) (sitePC base 12)
  (z.writeReg64 .lr (sitePC base 13)).setPC (childPC base .identifier)

def identifierEvents (base : Address) : List Access :=
  [mark base 7,mark base 8,mark base 9,mark base 10,mark base 11,mark base 12]

theorem identifier_call (entry : SaveEntry initial) (cur : Cursor initial 7 s) :
    Replay initial.pc (continuation initial) s (identifierEvents initial.pc) (identifierCall initial.pc s) := by
  let t := update s 28 (s.readReg64 (.gpr 0)) (sitePC initial.pc 8)
  let u := update t 19 (t.readReg64 (.gpr 1)) (sitePC initial.pc 9)
  let v := update u 20 (u.readReg64 (.gpr 2)) (sitePC initial.pc 10)
  let w := update v 21 (v.readReg64 (.gpr 3)) (sitePC initial.pc 11)
  obtain ⟨r0,c1⟩ := cur.reg (j := 8) entry 28 (s.readReg64 (.gpr 0))
    (move_gpr initial.pc s (.gpr 28) (.gpr 0)) rfl rfl
  obtain ⟨r1,c2⟩ := c1.reg (j := 9) entry 19 (t.readReg64 (.gpr 1))
    (move_gpr initial.pc t (.gpr 19) (.gpr 1)) rfl rfl
  obtain ⟨r2,c3⟩ := c2.reg (j := 10) entry 20 (u.readReg64 (.gpr 2))
    (move_gpr initial.pc u (.gpr 20) (.gpr 2)) rfl rfl
  obtain ⟨r3,c4⟩ := c3.reg (j := 11) entry 21 (v.readReg64 (.gpr 3))
    (move_gpr initial.pc v (.gpr 21) (.gpr 3)) rfl rfl
  obtain ⟨r4,c5⟩ := c4.reg (j := 12) entry 22 (w.readReg64 (.gpr 4))
    (move_gpr initial.pc w (.gpr 22) (.gpr 4)) rfl rfl
  have jump := c5.call (j := 13) entry .identifier (-816) rfl rfl rfl
  exact r0.append (r1.append (r2.append (r3.append (r4.append jump))))

def scalarCall (base : Address) (s : State) :=
  let t := update s 1 (s.readReg64 (.gpr 21)) (sitePC base 14)
  (t.writeReg64 .lr (sitePC base 15)).setPC (childPC base .scalar)

def scalarEvents (base : Address) : List Access :=
  [mark base 13,mark base 14]

theorem scalar_call (entry : SaveEntry initial) (cur : Cursor initial 13 s) :
    Replay initial.pc (continuation initial) s (scalarEvents initial.pc) (scalarCall initial.pc s) := by
  obtain ⟨r0,c1⟩ := cur.reg (j := 14) entry 1 (s.readReg64 (.gpr 21))
    (move_gpr initial.pc s (.gpr 1) (.gpr 21)) rfl rfl
  have jump := c1.call (j := 15) entry .scalar (-13768) rfl rfl rfl
  exact r0.append jump

def headerCall (base : Address) (s : State) :=
  let t := update s 1 (s.readReg64 (.gpr 22)) (sitePC base 16)
  let u := update t 2 192 (sitePC base 17)
  (u.writeReg64 .lr (sitePC base 18)).setPC (childPC base .header)

def headerEvents (base : Address) : List Access :=
  [mark base 15,mark base 16,mark base 17]

theorem header_call (entry : SaveEntry initial) (cur : Cursor initial 15 s) :
    Replay initial.pc (continuation initial) s (headerEvents initial.pc) (headerCall initial.pc s) := by
  let t := update s 1 (s.readReg64 (.gpr 22)) (sitePC initial.pc 16)
  obtain ⟨r0,c1⟩ := cur.reg (j := 16) entry 1 (s.readReg64 (.gpr 22))
    (move_gpr initial.pc s (.gpr 1) (.gpr 22)) rfl rfl
  obtain ⟨r1,c2⟩ := c1.reg (j := 17) entry 2 192
    rfl rfl rfl
  have jump := c2.call (j := 18) entry .header (-13988) rfl rfl rfl
  exact r0.append (r1.append jump)

def recordCall (base : Address) (s : State) :=
  let t := update s 0 (s.readReg64 (.gpr 28)) (sitePC base 25)
  (t.writeReg64 .lr (sitePC base 26)).setPC (childPC base .record)

def recordEvents (base : Address) : List Access :=
  [mark base 24,mark base 25]

theorem record_call (entry : SaveEntry initial) (cur : Cursor initial 24 s) :
    Replay initial.pc (continuation initial) s (recordEvents initial.pc) (recordCall initial.pc s) := by
  obtain ⟨r0,c1⟩ := cur.reg (j := 25) entry 0 (s.readReg64 (.gpr 28))
    (move_gpr initial.pc s (.gpr 0) (.gpr 28)) rfl rfl
  have jump := c1.call (j := 26) entry .record (-132) rfl rfl rfl
  exact r0.append jump

def copyCall (base : Address) (s : State) :=
  let t := update s 2 (s.readReg64 (.gpr 1)) (sitePC base 27)
  let u := update t 1 (t.readReg64 (.gpr 0)) (sitePC base 28)
  let v := update u 0 (u.readReg64 (.gpr 23)) (sitePC base 29)
  (v.writeReg64 .lr (sitePC base 30)).setPC (childPC base .copy)

def copyEvents (base : Address) : List Access :=
  [mark base 26,mark base 27,mark base 28,mark base 29]

theorem copy_call (entry : SaveEntry initial) (cur : Cursor initial 26 s) :
    Replay initial.pc (continuation initial) s (copyEvents initial.pc) (copyCall initial.pc s) := by
  let t := update s 2 (s.readReg64 (.gpr 1)) (sitePC initial.pc 27)
  let u := update t 1 (t.readReg64 (.gpr 0)) (sitePC initial.pc 28)
  obtain ⟨r0,c1⟩ := cur.reg (j := 27) entry 2 (s.readReg64 (.gpr 1))
    (move_gpr initial.pc s (.gpr 2) (.gpr 1)) rfl rfl
  obtain ⟨r1,c2⟩ := c1.reg (j := 28) entry 1 (t.readReg64 (.gpr 0))
    (move_gpr initial.pc t (.gpr 1) (.gpr 0)) rfl rfl
  obtain ⟨r2,c3⟩ := c2.reg (j := 29) entry 0 (u.readReg64 (.gpr 23))
    (move_gpr initial.pc u (.gpr 0) (.gpr 23)) rfl rfl
  have jump := c3.call (j := 30) entry .copy (-14308) rfl rfl rfl
  exact r0.append (r1.append (r2.append jump))

def replyCall (base : Address) (s : State) :=
  let t := update s 0 (s.readReg64 (.gpr 28)) (sitePC base 34)
  let u := update t 1 4 (sitePC base 35)
  let v := update u 2 (u.readReg64 (.gpr 23)) (sitePC base 36)
  (v.writeReg64 .lr (sitePC base 37)).setPC (childPC base .reply)

def replyEvents (base : Address) : List Access :=
  [mark base 33,mark base 34,mark base 35,mark base 36]

theorem reply_call (entry : SaveEntry initial) (cur : Cursor initial 33 s) :
    Replay initial.pc (continuation initial) s (replyEvents initial.pc) (replyCall initial.pc s) := by
  let t := update s 0 (s.readReg64 (.gpr 28)) (sitePC initial.pc 34)
  let u := update t 1 4 (sitePC initial.pc 35)
  obtain ⟨r0,c1⟩ := cur.reg (j := 34) entry 0 (s.readReg64 (.gpr 28))
    (move_gpr initial.pc s (.gpr 0) (.gpr 28)) rfl rfl
  obtain ⟨r1,c2⟩ := c1.reg (j := 35) entry 1 4
    rfl rfl rfl
  obtain ⟨r2,c3⟩ := c2.reg (j := 36) entry 2 (u.readReg64 (.gpr 23))
    (move_gpr initial.pc u (.gpr 2) (.gpr 23)) rfl rfl
  have jump := c3.call (j := 37) entry .reply (-992) rfl rfl rfl
  exact r0.append (r1.append (r2.append jump))

end Discv5.NodesSend.ARM64
