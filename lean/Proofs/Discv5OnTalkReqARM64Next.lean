import Proofs.Discv5OnTalkReqARM64Calls

namespace Discv5.OnTalkReq.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

variable {initial s : State}

def prepared (base : Address) (s : State) := update s 9 128 (sitePC base 10)

def appended (base : Address) (s : State) :=
  let t := prepared base s
  let addr := s.readReg64 .x0
  update (t.setMem (s.mem.write8 addr 128)) 0 (addr+1) (sitePC base 11)

def storeEvents (base addr : Address) : List Access :=
  [mark base 9,⟨sitePC base 10,none,some (addr,1)⟩]

theorem append_empty (entry : SaveEntry initial) (cur : Cursor initial 9 s)
    (writable : s.mem.canWrite (s.readReg64 .x0) 1 = true) :
    Replay initial.pc (continuation initial) s (storeEvents initial.pc (s.readReg64 .x0))
      (appended initial.pc s) := by
  let t := prepared initial.pc s
  obtain ⟨p,c⟩ := cur.reg (j := 10) entry 9 128 rfl rfl rfl
  have st : (program initial.pc).evalInst instructions[10]! t =
      update (t.setMem (t.mem.write8 (t.readReg64 .x0) ((t.readReg64 (.gpr 9)).truncate 8)))
        0 (t.readReg64 .x0+1) (t.pc+4) := by
    have w : t.mem.canWrite (t.regs.read 0#5) 1 = true := writable
    change (program initial.pc).evalInst (.str .B8 (.gpr 9) (.PostIndex .x0 1)) t = _
    simp [Program.evalInst, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, w, Memory.writeSized, State.readReg64, update, State.advancePC]
    rfl
  have effect : (program initial.pc).evalInst instructions[10]! t = appended initial.pc s := by
    have addr : t.pc = sitePC initial.pc 10 := rfl
    rw [st,addr,site_edge _ 10 11 4 rfl]
    rfl
  have last := retire_at entry 10 c.image c.live c.pc effect
  exact p.append last

def replyCall (base : Address) (s : State) :=
  let a := update s 2 (s.readReg64 .x0) (sitePC base 12)
  let b := update a 0 (s.readReg64 (.gpr 28)) (sitePC base 13)
  let c := update b 1 6 (sitePC base 14)
  (c.writeReg64 .lr (sitePC base 15)).setPC (childPC base .reply)

def replyEvents (base : Address) := [mark base 11,mark base 12,mark base 13,mark base 14]

theorem reply_call (entry : SaveEntry initial) (cur : Cursor initial 11 s) :
    Replay initial.pc (continuation initial) s (replyEvents initial.pc) (replyCall initial.pc s) := by
  let a := update s 2 (s.readReg64 .x0) (sitePC initial.pc 12)
  obtain ⟨p,c⟩ := cur.reg (j := 12) entry 2 (s.readReg64 .x0)
    (move_gpr initial.pc s .x2 .x0) rfl rfl
  obtain ⟨q,d⟩ := c.reg (j := 13) entry 0 (s.readReg64 (.gpr 28))
    (move_gpr initial.pc a .x0 (.gpr 28)) rfl rfl
  obtain ⟨r,e⟩ := d.reg (j := 14) entry 1 6 rfl rfl rfl
  exact p.append (q.append (r.append (e.call (j := 15) entry .reply (-376) rfl rfl rfl)))

end Discv5.OnTalkReq.ARM64
