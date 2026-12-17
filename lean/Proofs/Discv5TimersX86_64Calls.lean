import Proofs.Discv5TimersX86_64Jumps

namespace Discv5.Timers.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

theorem Cursor.literal {initial t : Cpu} {i j : Site} (entry : SaveEntry initial)
    (cur : Cursor initial i t) (dst : GPR) (v : Address)
    (op : instructionAt i = ⟨.mov .d (.reg dst) (.imm v),5⟩)
    (edge : BitVec.ofNat 64 offsets[i.val]! + 5#64 = BitVec.ofNat 64 offsets[j.val]!) :
    let u := movePC t dst (Value.writeView .d (t.regs.get dst) (Value.trunc .d v)) (sitePC initial.rip j)
    Replay initial.rip (continuation initial) t [event initial.rip i] u ∧ Cursor initial j u := by
  refine ⟨cur.instruction entry ?_ ?_,rfl,cur.live,cur.image⟩
  · rw [op,step_mov_reg_imm .d dst v cur.live,cur.pc,site_add _ i j 5#64 edge]
    rfl
  · unfold event
    rw [op]
    exact congrArg (fun a => (⟨a,5,none,none⟩ : Access)) cur.pc

open Discv5.ChallengeFind.X86_64 (relative)

private theorem relative_offset (s : Cpu) (r : GPR) (delta pc : Address) :
    (relative r delta).offset s pc = s.regs.get r + delta := by
  simp [Ea.offset, relative]

theorem Cursor.leaAt {initial s : Cpu} {i j : Site} (entry : SaveEntry initial)
    (start : Cursor initial i s) (dst src : GPR) (delta : Address) (len : Nat)
    (op : instructionAt i = ⟨.lea .q dst (relative src delta), len⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    let t := movePC s dst (s.regs.get src + delta) (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧ Cursor initial j t := by
  refine ⟨start.instruction entry ?_ ?_,rfl,start.live,start.image⟩
  · rw [op,step_lea .q dst _ start.live rfl,relative_offset,start.pc,site_add _ i j _ next]
    simp [movePC,Value.writeView_q]
  · unfold event
    rw [op]
    exact congrArg (fun p => (⟨p,len,none,none⟩ : Access)) start.pc

variable {initial s : Cpu}

open Discv5.ChallengeFind.X86_64 (zeroRegister)

theorem Cursor.zeroAt {initial s : Cpu} {i j : Site} (entry : SaveEntry initial)
    (start : Cursor initial i s) (r : GPR) (len : Nat)
    (op : instructionAt i = ⟨.bin .xor .d (.reg r) (.reg r), len⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    let t := zeroRegister s r (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧ Cursor initial j t := by
  dsimp only
  refine ⟨start.instruction entry ?_ ?_,rfl,start.live,start.image⟩
  · rw [op, step_xor_reg_reg .d r r start.live, start.pc, site_add _ i j _ next]
    simp [zeroRegister, Value.trunc, Value.writeView, Cpu.getReg]
  · unfold event
    rw [op]
    exact congrArg (fun p => (⟨p, len, none, none⟩ : Access)) start.pc

def request_endCall (base : Address) (s : Cpu) :=
  let t := movePC s .rdi (s.regs.r15) (sitePC base 20)
  let u := movePC t .rsi (t.regs.rbp) (sitePC base 21)
  (u.push .q (sitePC base 22)).setRip (childPC base .request_end)

def request_endEvents (base sp : Address) : List Access :=
  [event base 19,event base 20,⟨sitePC base 21,5,none,some (sp-8,8)⟩]

theorem request_end_call (entry : SaveEntry initial) (cur : Cursor initial 19 s)
    (valid : canonical (childPC initial.rip .request_end) = true) :
    Replay initial.rip (continuation initial) s (request_endEvents initial.rip s.regs.rsp) (request_endCall initial.rip s) := by
  obtain ⟨r0,c1⟩ := cur.moveAt (j := 20) entry .rdi .r15 3 rfl rfl
  obtain ⟨r1,c2⟩ := c1.moveAt (j := 21) entry .rsi .rbp 3 rfl rfl
  have jump := request_end_jump entry c2 valid
  exact r0.append (r1.append (jump))

def request_startCall (base : Address) (s : Cpu) :=
  let t := movePC s .rdi (s.regs.r15) (sitePC base 50)
  let u := movePC t .rsi (t.regs.r14) (sitePC base 51)
  let v := movePC u .rdx 513 (sitePC base 52)
  let w := zeroRegister v .rcx (sitePC base 53)
  let y := zeroRegister w .r8 (sitePC base 54)
  (y.push .q (sitePC base 55)).setRip (childPC base .request_start)

def request_startEvents (base sp : Address) : List Access :=
  [event base 49,event base 50,event base 51,event base 52,event base 53,⟨sitePC base 54,5,none,some (sp-8,8)⟩]

theorem request_start_call (entry : SaveEntry initial) (cur : Cursor initial 49 s)
    (valid : canonical (childPC initial.rip .request_start) = true) :
    Replay initial.rip (continuation initial) s (request_startEvents initial.rip s.regs.rsp) (request_startCall initial.rip s) := by
  obtain ⟨r0,c1⟩ := cur.moveAt (j := 50) entry .rdi .r15 3 rfl rfl
  obtain ⟨r1,c2⟩ := c1.moveAt (j := 51) entry .rsi .r14 3 rfl rfl
  obtain ⟨r2,c3⟩ := c2.literal (j := 52) entry .rdx 513 rfl rfl
  obtain ⟨r3,c4⟩ := c3.zeroAt (j := 53) entry .rcx 2 rfl rfl
  obtain ⟨r4,c5⟩ := c4.zeroAt (j := 54) entry .r8 3 rfl rfl
  have jump := request_start_jump entry c5 valid
  exact r0.append (r1.append (r2.append (r3.append (r4.append (jump)))))

def lookup_startCall (base : Address) (s : Cpu) :=
  let t := movePC s .rdi (s.regs.r15) (sitePC base 69)
  let u := movePC t .rsi (t.regs.rbx + 72#64) (sitePC base 70)
  (u.push .q (sitePC base 71)).setRip (childPC base .lookup_start)

def lookup_startEvents (base sp : Address) : List Access :=
  [event base 68,event base 69,⟨sitePC base 70,5,none,some (sp-8,8)⟩]

theorem lookup_start_call (entry : SaveEntry initial) (cur : Cursor initial 68 s)
    (valid : canonical (childPC initial.rip .lookup_start) = true) :
    Replay initial.rip (continuation initial) s (lookup_startEvents initial.rip s.regs.rsp) (lookup_startCall initial.rip s) := by
  obtain ⟨r0,c1⟩ := cur.moveAt (j := 69) entry .rdi .r15 3 rfl rfl
  obtain ⟨r1,c2⟩ := c1.leaAt (j := 70) entry .rsi .rbx 72 4 rfl rfl
  have jump := lookup_start_jump entry c2 valid
  exact r0.append (r1.append (jump))

def lookup_advanceCall (base : Address) (s : Cpu) :=
  let t := movePC s .rdi (s.regs.r15) (sitePC base 74)
  let u := movePC t .rsi (t.regs.rbp) (sitePC base 75)
  (u.push .q (sitePC base 76)).setRip (childPC base .lookup_advance)

def lookup_advanceEvents (base sp : Address) : List Access :=
  [event base 73,event base 74,⟨sitePC base 75,5,none,some (sp-8,8)⟩]

theorem lookup_advance_call (entry : SaveEntry initial) (cur : Cursor initial 73 s)
    (valid : canonical (childPC initial.rip .lookup_advance) = true) :
    Replay initial.rip (continuation initial) s (lookup_advanceEvents initial.rip s.regs.rsp) (lookup_advanceCall initial.rip s) := by
  obtain ⟨r0,c1⟩ := cur.moveAt (j := 74) entry .rdi .r15 3 rfl rfl
  obtain ⟨r1,c2⟩ := c1.moveAt (j := 75) entry .rsi .rbp 3 rfl rfl
  have jump := lookup_advance_jump entry c2 valid
  exact r0.append (r1.append (jump))

end Discv5.Timers.X86_64
