import Proofs.Discv5RequestsResendX86_64Jumps

namespace Discv5.RequestsResend.X86_64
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

def nodeCall (base : Address) (s : Cpu) :=
  let t := movePC s .rdi (s.regs.rbp) (sitePC base 17)
  let u := movePC t .rsi (t.regs.rbx) (sitePC base 18)
  let v := movePC u .rdx 32 (sitePC base 19)
  (v.push .q (sitePC base 20)).setRip (childPC base .equalBytes)

def nodeEvents (base sp : Address) : List Access :=
  [event base 16,event base 17,event base 18,⟨sitePC base 19,5,none,some (sp-8,8)⟩]

theorem node_call (entry : SaveEntry initial) (cur : Cursor initial 16 s)
    (valid : canonical (childPC initial.rip .equalBytes) = true) :
    Replay initial.rip (continuation initial) s (nodeEvents initial.rip s.regs.rsp) (nodeCall initial.rip s) := by
  obtain ⟨r0,c1⟩ := cur.moveAt (j := 17) entry .rdi .rbp 3 rfl rfl
  obtain ⟨r1,c2⟩ := c1.moveAt (j := 18) entry .rsi .rbx 3 rfl rfl
  obtain ⟨r2,c3⟩ := c2.literal (j := 19) entry .rdx 32 rfl rfl
  have jump := node_jump entry c3 valid
  exact r0.append (r1.append (r2.append jump))

def endpointCall (base : Address) (s : Cpu) :=
  let t := movePC s .rdi (s.regs.rbp+72) (sitePC base 23)
  let u := movePC t .rsi (t.regs.rbx+72) (sitePC base 24)
  let v := movePC u .rdx 32 (sitePC base 25)
  (v.push .q (sitePC base 26)).setRip (childPC base .equalBytes)

def endpointEvents (base sp : Address) : List Access :=
  [event base 22,event base 23,event base 24,⟨sitePC base 25,5,none,some (sp-8,8)⟩]

theorem endpoint_call (entry : SaveEntry initial) (cur : Cursor initial 22 s)
    (valid : canonical (childPC initial.rip .equalBytes) = true) :
    Replay initial.rip (continuation initial) s (endpointEvents initial.rip s.regs.rsp) (endpointCall initial.rip s) := by
  obtain ⟨r0,c1⟩ := cur.leaAt (j := 23) entry .rdi .rbp 72 4 rfl rfl
  obtain ⟨r1,c2⟩ := c1.leaAt (j := 24) entry .rsi .rbx 72 4 rfl rfl
  obtain ⟨r2,c3⟩ := c2.literal (j := 25) entry .rdx 32 rfl rfl
  have jump := endpoint_jump entry c3 valid
  exact r0.append (r1.append (r2.append jump))

def messageCall (base : Address) (s : Cpu) :=
  let t := movePC s .rdi (s.regs.r15) (sitePC base 29)
  let u := movePC t .rsi (t.regs.rbp) (sitePC base 30)
  (u.push .q (sitePC base 31)).setRip (childPC base .message)

def messageEvents (base sp : Address) : List Access :=
  [event base 28,event base 29,⟨sitePC base 30,5,none,some (sp-8,8)⟩]

theorem message_call (entry : SaveEntry initial) (cur : Cursor initial 28 s)
    (valid : canonical (childPC initial.rip .message) = true) :
    Replay initial.rip (continuation initial) s (messageEvents initial.rip s.regs.rsp) (messageCall initial.rip s) := by
  obtain ⟨r0,c1⟩ := cur.moveAt (j := 29) entry .rdi .r15 3 rfl rfl
  obtain ⟨r1,c2⟩ := c1.moveAt (j := 30) entry .rsi .rbp 3 rfl rfl
  have jump := message_jump entry c2 valid
  exact r0.append (r1.append jump)

def sendCall (base : Address) (s : Cpu) :=
  let t := movePC s .rdi (s.regs.r15) (sitePC base 32)
  let u := movePC t .rsi (t.regs.rbp) (sitePC base 33)
  let v := movePC u .rdx (u.regs.rbp+72) (sitePC base 34)
  (v.push .q (sitePC base 35)).setRip (childPC base .send)

def sendEvents (base sp : Address) : List Access :=
  [event base 31,event base 32,event base 33,⟨sitePC base 34,5,none,some (sp-8,8)⟩]

theorem send_call (entry : SaveEntry initial) (cur : Cursor initial 31 s)
    (valid : canonical (childPC initial.rip .send) = true) :
    Replay initial.rip (continuation initial) s (sendEvents initial.rip s.regs.rsp) (sendCall initial.rip s) := by
  obtain ⟨r0,c1⟩ := cur.moveAt (j := 32) entry .rdi .r15 3 rfl rfl
  obtain ⟨r1,c2⟩ := c1.moveAt (j := 33) entry .rsi .rbp 3 rfl rfl
  obtain ⟨r2,c3⟩ := c2.leaAt (j := 34) entry .rdx .rbp 72 4 rfl rfl
  have jump := send_jump entry c3 valid
  exact r0.append (r1.append (r2.append jump))

def nonceCall (base : Address) (s : Cpu) :=
  let t := movePC s .rdi (s.regs.rbp+112) (sitePC base 36)
  let u := movePC t .rsi (t.regs.rax) (sitePC base 37)
  let v := movePC u .rdx 12 (sitePC base 38)
  (v.push .q (sitePC base 39)).setRip (childPC base .copy)

def nonceEvents (base sp : Address) : List Access :=
  [event base 35,event base 36,event base 37,⟨sitePC base 38,5,none,some (sp-8,8)⟩]

theorem nonce_call (entry : SaveEntry initial) (cur : Cursor initial 35 s)
    (valid : canonical (childPC initial.rip .copy) = true) :
    Replay initial.rip (continuation initial) s (nonceEvents initial.rip s.regs.rsp) (nonceCall initial.rip s) := by
  obtain ⟨r0,c1⟩ := cur.leaAt (j := 36) entry .rdi .rbp 112 4 rfl rfl
  obtain ⟨r1,c2⟩ := c1.moveAt (j := 37) entry .rsi .rax 3 rfl rfl
  obtain ⟨r2,c3⟩ := c2.literal (j := 38) entry .rdx 12 rfl rfl
  have jump := nonce_jump entry c3 valid
  exact r0.append (r1.append (r2.append jump))

end Discv5.RequestsResend.X86_64
