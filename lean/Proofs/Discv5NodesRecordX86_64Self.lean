import Proofs.Discv5NodesRecordX86_64Requested

import Proofs.Discv5ChallengeFindX86_64Data

namespace Discv5.NodesRecord.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)
open Discv5.ChallengeFind.X86_64 (testRax)

set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

def selfTarget (status : Address) : Site := if status = 0#64 then 69 else 96

def selfTrace (base : Address) := [event base 67,event base 68]

def selfStatus (base : Address) (s : Cpu) :=
  testRax s (sitePC base (selfTarget s.regs.rax))

theorem self_branch {initial s : Cpu} (entry : SaveEntry initial) (cursor : Cursor initial 67 s)
    (canonicalExit : canonical (sitePC initial.rip 96) = true) :
    Replay initial.rip (continuation initial) s (selfTrace initial.rip) (selfStatus initial.rip s) ∧
    Cursor initial (selfTarget s.regs.rax) (selfStatus initial.rip s) := by
  let t := testRax s (sitePC initial.rip 68)
  have effect : step (instructionAt 67) s = t := by
    change step ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩ s = _
    rw [step_test_reg_reg .q .rax .rax cursor.live,cursor.pc,site_add _ 67 68 3#64 rfl]
    simp [t,testRax,Cpu.getReg,Regs.get]
  have r67 := cursor.instruction entry effect (show observe s (instructionAt 67) = event initial.rip 67 from
    congrArg (fun p => (⟨p,3,none,none⟩ : Access)) cursor.pc)
  have c68 : Cursor initial 68 t := ⟨rfl,cursor.live,cursor.image⟩
  have flag : t.flags.zf = (s.regs.rax == 0#64) := by
    simp [t,testRax,Flags.logic,Flags.fromResult,Value.isZero]
  have jump : step (instructionAt 68) t = selfStatus initial.rip s := by
    have ok (_ : Cc.ne.eval t.flags = true) : canonical (t.rip + BitVec.ofNat 64 2 + 118) = true := by
      rw [c68.pc,BitVec.add_assoc,site_add _ 68 96 _ rfl]
      exact canonicalExit
    change step ⟨.jcc .ne 118,2⟩ t = t.setRip (sitePC initial.rip (selfTarget s.regs.rax))
    rw [step_jcc .ne 118 c68.live ok]
    have high : Cc.ne.eval t.flags = !(s.regs.rax == 0#64) := congrArg Bool.not flag
    rw [high,selfTarget]
    by_cases h : s.regs.rax = 0#64
    · rw [if_neg (by simp [h]),if_pos h,c68.pc,site_add _ 68 69 _ rfl]
      rfl
    · rw [if_pos (by simp [h]),if_neg h,c68.pc,BitVec.add_assoc,site_add _ 68 96 _ rfl]
      rfl
  have r68 := c68.instruction entry jump (show observe t (instructionAt 68) = event initial.rip 68 from rfl)
  exact ⟨r67.append r68,rfl,cursor.live,cursor.image⟩

def selfPointer (s : Cpu) (base ptr : Address) :=
  {s with regs := {s.regs with rdi := ptr+72#64},flags := Flags.add .q ptr 72 s.flags,rip := sitePC base 64}

theorem self_pointer (s : Cpu) (base : Address) (live : s.ms = none) (pc : s.rip = sitePC base 63) :
    step (instructionAt 63) s = selfPointer s base s.regs.rdi := by
  change step ⟨.bin .add .q (.reg .rdi) (.imm 72),4⟩ s = _
  have edge := site_add base 63 64 4#64 rfl
  simp [step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.locked,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
    Regs.get,Regs.set,Value.trunc_q,Value.writeView_q,Flags.addResult,selfPointer,pc,edge]

theorem Cursor.countAt {initial s : Cpu} {i j : Site} (entry : SaveEntry initial)
    (start : Cursor initial i s) (n : Address)
    (op : instructionAt i = ⟨.mov .d (.reg .rdx) (.imm n),5⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + 5#64 = BitVec.ofNat 64 offsets[j.val]!)
    (small : Value.writeView .d s.regs.rdx (Value.trunc .d n) = n) :
    let t := movePC s .rdx n (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧ Cursor initial j t := by
  intro t
  have eff : step (instructionAt i) s = t := by
    rw [op,step_mov_reg_imm .d .rdx n start.live,start.pc,site_add _ i j _ next]
    change movePC s .rdx (Value.writeView .d s.regs.rdx (Value.trunc .d n)) _ = _
    rw [small]
  have obs : observe s (instructionAt i) = event initial.rip i := by
    unfold event
    rw [op]
    exact congrArg (fun p => (⟨p,5,none,none⟩ : Access)) start.pc
  exact ⟨start.instruction entry eff obs,rfl,start.live,start.image⟩

def equalTrace (l : Layout) (base : Address) : List Access :=
  [⟨sitePC base 62,4,some (l.workspace.base+8#64,8),none⟩,event base 63,event base 64,
    event base 65,⟨sitePC base 66,5,none,some (l.childSP,8)⟩]

def sendEqual (l : Layout) (base : Address) (s : Cpu) :=
  let a := movePC s .rdi l.state (sitePC base 63)
  let b := selfPointer a base l.state
  let c := movePC b .rsi l.output.base (sitePC base 65)
  let d := movePC c .rdx 32 (sitePC base 66)
  (d.push .q (sitePC base 67)).setRip (childPC base .equal)

theorem send_equal {initial s : Cpu} {l : Layout} (entry : SaveEntry initial)
    (cursor : Cursor initial 62 s) (work : s.regs.r15 = l.workspace.base)
    (data : s.mem.readSize .q (l.workspace.base+8#64) = l.state)
    (sp : s.regs.rsp = l.saved.base) (target : l.target = .x86_64)
    (valid : canonical (childPC initial.rip .equal) = true) :
    Replay initial.rip (continuation initial) s (equalTrace l initial.rip)
      (sendEqual l initial.rip s) := by
  let a := movePC s .rdi l.state (sitePC initial.rip 63)
  let b := selfPointer a initial.rip l.state
  have load := cursor.loadAt (j := 63) entry .rdi (relative .r15 8) 4 rfl rfl rfl
  dsimp only at load
  have read : (relative .r15 8).addr s (s.rip + BitVec.ofNat 64 4) = l.workspace.base+8#64 := by
    simp [relative,Ea.addr,Ea.offset,Regs.get,work]
  rw [read,data] at load
  obtain ⟨r62,c63⟩ := load
  change Cursor initial 63 a at c63
  have r63 := c63.instruction entry (show step (instructionAt 63) a = b from self_pointer a _ c63.live c63.pc)
    (show observe a (instructionAt 63) = event initial.rip 63 from rfl)
  have c64 : Cursor initial 64 b := ⟨rfl,cursor.live,cursor.image⟩
  have lea := c64.leaAt (j := 65) entry .rsi .r15 2264 7 rfl rfl
  dsimp only at lea
  rw [show b.regs.get .r15 + 2264 = l.output.base by
    change s.regs.r15 + 2264#64 = _
    rw [work]; rfl] at lea
  obtain ⟨r64,c65⟩ := lea
  obtain ⟨r65,c66⟩ := c65.countAt (j := 66) entry 32 rfl rfl rfl
  have r66 := c66.call (j := 67) entry .equal (-14242) rfl rfl rfl valid
  have full := r62.append (r63.append (r64.append (r65.append r66)))
  have link : s.regs.rsp-8#64 = l.childSP := by
    have eq := Layout.savedSP l
    rw [target] at eq
    rw [sp]
    exact eq
  simp only [b,a,selfPointer,movePC,Regs.set] at full
  rw [link] at full
  exact full

end Discv5.NodesRecord.X86_64
