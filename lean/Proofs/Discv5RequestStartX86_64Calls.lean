import Proofs.Discv5RequestStartX86_64Jumps

namespace Discv5.RequestStart.X86_64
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

def clearCall (base : Address) (s : Cpu) :=
  let t := movePC s .rdi (s.regs.r14) (sitePC base 23)
  let u := movePC t .rsi 152 (sitePC base 24)
  (u.push .q (sitePC base 25)).setRip (childPC base .zero)

def clearEvents (base sp : Address) : List Access :=
  [event base 22,event base 23,⟨sitePC base 24,5,none,some (sp-8,8)⟩]

theorem clear_call (entry : SaveEntry initial) (cur : Cursor initial 22 s)
    (valid : canonical (childPC initial.rip .zero) = true) :
    Replay initial.rip (continuation initial) s (clearEvents initial.rip s.regs.rsp) (clearCall initial.rip s) := by
  obtain ⟨r0,c1⟩ := cur.moveAt (j := 23) entry .rdi .r14 3 rfl rfl
  obtain ⟨r1,c2⟩ := c1.literal (j := 24) entry .rsi 152 rfl rfl
  have jump := clear_jump entry c2 valid
  exact r0.append (r1.append jump)

def nodeCall (base : Address) (s : Cpu) :=
  let t := movePC s .rdi (s.regs.r14) (sitePC base 26)
  let u := movePC t .rsi (t.regs.rbx) (sitePC base 27)
  let v := movePC u .rdx 104 (sitePC base 28)
  (v.push .q (sitePC base 29)).setRip (childPC base .copy)

def nodeEvents (base sp : Address) : List Access :=
  [event base 25,event base 26,event base 27,⟨sitePC base 28,5,none,some (sp-8,8)⟩]

theorem node_call (entry : SaveEntry initial) (cur : Cursor initial 25 s)
    (valid : canonical (childPC initial.rip .copy) = true) :
    Replay initial.rip (continuation initial) s (nodeEvents initial.rip s.regs.rsp) (nodeCall initial.rip s) := by
  obtain ⟨r0,c1⟩ := cur.moveAt (j := 26) entry .rdi .r14 3 rfl rfl
  obtain ⟨r1,c2⟩ := c1.moveAt (j := 27) entry .rsi .rbx 3 rfl rfl
  obtain ⟨r2,c3⟩ := c2.literal (j := 28) entry .rdx 104 rfl rfl
  have jump := node_jump entry c3 valid
  exact r0.append (r1.append (r2.append jump))

def messageCall (base : Address) (s : Cpu) :=
  let t := movePC s .rdi (s.regs.r15) (sitePC base 50)
  let u := movePC t .rsi (t.regs.r14) (sitePC base 51)
  (u.push .q (sitePC base 52)).setRip (childPC base .message)

def messageEvents (base sp : Address) : List Access :=
  [event base 49,event base 50,⟨sitePC base 51,5,none,some (sp-8,8)⟩]

theorem message_call (entry : SaveEntry initial) (cur : Cursor initial 49 s)
    (valid : canonical (childPC initial.rip .message) = true) :
    Replay initial.rip (continuation initial) s (messageEvents initial.rip s.regs.rsp) (messageCall initial.rip s) := by
  obtain ⟨r0,c1⟩ := cur.moveAt (j := 50) entry .rdi .r15 3 rfl rfl
  obtain ⟨r1,c2⟩ := c1.moveAt (j := 51) entry .rsi .r14 3 rfl rfl
  have jump := message_jump entry c2 valid
  exact r0.append (r1.append jump)

def sendCall (base : Address) (s : Cpu) :=
  let t := movePC s .rdi (s.regs.r15) (sitePC base 53)
  let u := movePC t .rsi (t.regs.r14) (sitePC base 54)
  let v := movePC u .rdx (u.regs.r14+72) (sitePC base 55)
  (v.push .q (sitePC base 56)).setRip (childPC base .send)

def sendEvents (base sp : Address) : List Access :=
  [event base 52,event base 53,event base 54,⟨sitePC base 55,5,none,some (sp-8,8)⟩]

theorem send_call (entry : SaveEntry initial) (cur : Cursor initial 52 s)
    (valid : canonical (childPC initial.rip .send) = true) :
    Replay initial.rip (continuation initial) s (sendEvents initial.rip s.regs.rsp) (sendCall initial.rip s) := by
  obtain ⟨r0,c1⟩ := cur.moveAt (j := 53) entry .rdi .r15 3 rfl rfl
  obtain ⟨r1,c2⟩ := c1.moveAt (j := 54) entry .rsi .r14 3 rfl rfl
  obtain ⟨r2,c3⟩ := c2.leaAt (j := 55) entry .rdx .r14 72 4 rfl rfl
  have jump := send_jump entry c3 valid
  exact r0.append (r1.append (r2.append jump))

def nonceCall (base : Address) (s : Cpu) :=
  let t := movePC s .rdi (s.regs.r14+112) (sitePC base 57)
  let u := movePC t .rsi (t.regs.rax) (sitePC base 58)
  let v := movePC u .rdx 12 (sitePC base 59)
  (v.push .q (sitePC base 60)).setRip (childPC base .copy)

def nonceEvents (base sp : Address) : List Access :=
  [event base 56,event base 57,event base 58,⟨sitePC base 59,5,none,some (sp-8,8)⟩]

theorem nonce_call (entry : SaveEntry initial) (cur : Cursor initial 56 s)
    (valid : canonical (childPC initial.rip .copy) = true) :
    Replay initial.rip (continuation initial) s (nonceEvents initial.rip s.regs.rsp) (nonceCall initial.rip s) := by
  obtain ⟨r0,c1⟩ := cur.leaAt (j := 57) entry .rdi .r14 112 4 rfl rfl
  obtain ⟨r1,c2⟩ := c1.moveAt (j := 58) entry .rsi .rax 3 rfl rfl
  obtain ⟨r2,c3⟩ := c2.literal (j := 59) entry .rdx 12 rfl rfl
  have jump := nonce_jump entry c3 valid
  exact r0.append (r1.append (r2.append jump))

end Discv5.RequestStart.X86_64
