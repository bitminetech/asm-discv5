import Proofs.Discv5OnNodesX86_64Jumps

namespace Discv5.OnNodes.X86_64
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

def msg_fieldCall (base : Address) (s : Cpu) :=
  let t := movePC s .rsi 1 (sitePC base 11)
  (t.push .q (sitePC base 12)).setRip (childPC base .msg_field)

def msg_fieldEvents (base sp : Address) : List Access :=
  [event base 10,⟨sitePC base 11,5,none,some (sp-8,8)⟩]

theorem msg_field_call (entry : SaveEntry initial) (cur : Cursor initial 10 s)
    (valid : canonical (childPC initial.rip .msg_field) = true) :
    Replay initial.rip (continuation initial) s (msg_fieldEvents initial.rip s.regs.rsp) (msg_fieldCall initial.rip s) := by
  obtain ⟨r0,c1⟩ := cur.literal (j := 11) entry .rsi 1 rfl rfl
  have jump := msg_field_jump entry c1 valid
  exact r0.append (jump)

def item_uintCall (base : Address) (s : Cpu) :=
  let t := movePC s .rdi (s.regs.r15) (sitePC base 13)
  let u := movePC t .rsi (t.regs.rax) (sitePC base 14)
  (u.push .q (sitePC base 15)).setRip (childPC base .item_uint)

def item_uintEvents (base sp : Address) : List Access :=
  [event base 12,event base 13,⟨sitePC base 14,5,none,some (sp-8,8)⟩]

theorem item_uint_call (entry : SaveEntry initial) (cur : Cursor initial 12 s)
    (valid : canonical (childPC initial.rip .item_uint) = true) :
    Replay initial.rip (continuation initial) s (item_uintEvents initial.rip s.regs.rsp) (item_uintCall initial.rip s) := by
  obtain ⟨r0,c1⟩ := cur.moveAt (j := 13) entry .rdi .r15 3 rfl rfl
  obtain ⟨r1,c2⟩ := c1.moveAt (j := 14) entry .rsi .rax 3 rfl rfl
  have jump := item_uint_jump entry c2 valid
  exact r0.append (r1.append (jump))

def msg_field_2Call (base : Address) (s : Cpu) :=
  let t := movePC s .rdi (s.regs.r15) (sitePC base 19)
  let u := movePC t .rsi 2 (sitePC base 20)
  (u.push .q (sitePC base 21)).setRip (childPC base .msg_field)

def msg_field_2Events (base sp : Address) : List Access :=
  [event base 18,event base 19,⟨sitePC base 20,5,none,some (sp-8,8)⟩]

theorem msg_field_2_call (entry : SaveEntry initial) (cur : Cursor initial 18 s)
    (valid : canonical (childPC initial.rip .msg_field) = true) :
    Replay initial.rip (continuation initial) s (msg_field_2Events initial.rip s.regs.rsp) (msg_field_2Call initial.rip s) := by
  obtain ⟨r0,c1⟩ := cur.moveAt (j := 19) entry .rdi .r15 3 rfl rfl
  obtain ⟨r1,c2⟩ := c1.literal (j := 20) entry .rsi 2 rfl rfl
  have jump := msg_field_jump_2 entry c2 valid
  exact r0.append (r1.append (jump))

def load_beCall (base : Address) (s : Cpu) :=
  let t := movePC s .rdi (s.regs.r15 + 64#64) (sitePC base 27)
  let u := movePC t .rsi 8 (sitePC base 28)
  (u.push .q (sitePC base 29)).setRip (childPC base .load_be)

def load_beEvents (base sp : Address) : List Access :=
  [event base 26,event base 27,⟨sitePC base 28,5,none,some (sp-8,8)⟩]

theorem load_be_call (entry : SaveEntry initial) (cur : Cursor initial 26 s)
    (valid : canonical (childPC initial.rip .load_be) = true) :
    Replay initial.rip (continuation initial) s (load_beEvents initial.rip s.regs.rsp) (load_beCall initial.rip s) := by
  obtain ⟨r0,c1⟩ := cur.leaAt (j := 27) entry .rdi .r15 64 4 rfl rfl
  obtain ⟨r1,c2⟩ := c1.literal (j := 28) entry .rsi 8 rfl rfl
  have jump := load_be_jump entry c2 valid
  exact r0.append (r1.append (jump))

def request_matchCall (base : Address) (s : Cpu) :=
  let t := movePC s .rdx (s.regs.rax) (sitePC base 30)
  let u := movePC t .rdi (t.regs.r15) (sitePC base 31)
  let v := movePC u .rsi (u.regs.r15 + 176#64) (sitePC base 32)
  let w := movePC v .rcx 3 (sitePC base 33)
  (w.push .q (sitePC base 34)).setRip (childPC base .request_match)

def request_matchEvents (base sp : Address) : List Access :=
  [event base 29,event base 30,event base 31,event base 32,⟨sitePC base 33,5,none,some (sp-8,8)⟩]

theorem request_match_call (entry : SaveEntry initial) (cur : Cursor initial 29 s)
    (valid : canonical (childPC initial.rip .request_match) = true) :
    Replay initial.rip (continuation initial) s (request_matchEvents initial.rip s.regs.rsp) (request_matchCall initial.rip s) := by
  obtain ⟨r0,c1⟩ := cur.moveAt (j := 30) entry .rdx .rax 3 rfl rfl
  obtain ⟨r1,c2⟩ := c1.moveAt (j := 31) entry .rdi .r15 3 rfl rfl
  obtain ⟨r2,c3⟩ := c2.leaAt (j := 32) entry .rsi .r15 176 7 rfl rfl
  obtain ⟨r3,c4⟩ := c3.literal (j := 33) entry .rcx 3 rfl rfl
  have jump := request_match_jump entry c4 valid
  exact r0.append (r1.append (r2.append (r3.append (jump))))

def nodes_recordCall (base : Address) (s : Cpu) :=
  let t := movePC s .rdi (s.regs.r15) (sitePC base 62)
  let u := movePC t .rdx (t.regs.rbx) (sitePC base 63)
  let v := movePC u .rcx (u.regs.r14) (sitePC base 64)
  let cleared1 := zeroRegister v .rax (sitePC base 65)
  let cleared2 := zeroRegister cleared1 .r8 (sitePC base 66)
  let cleared3 := zeroRegister cleared2 .r9 (sitePC base 67)
  let cleared4 := zeroRegister cleared3 .r10 (sitePC base 68)
  let cleared5 := zeroRegister cleared4 .r11 (sitePC base 69)
  (cleared5.push .q (sitePC base 70)).setRip (childPC base .nodes_record)

def nodes_recordEvents (base sp : Address) : List Access :=
  [event base 61,event base 62,event base 63,event base 64,event base 65,event base 66,event base 67,event base 68,⟨sitePC base 69,5,none,some (sp-8,8)⟩]

theorem nodes_record_call (entry : SaveEntry initial) (cur : Cursor initial 61 s)
    (valid : canonical (childPC initial.rip .nodes_record) = true) :
    Replay initial.rip (continuation initial) s (nodes_recordEvents initial.rip s.regs.rsp) (nodes_recordCall initial.rip s) := by
  obtain ⟨r0,c1⟩ := cur.moveAt (j := 62) entry .rdi .r15 3 rfl rfl
  obtain ⟨r1,c2⟩ := c1.moveAt (j := 63) entry .rdx .rbx 3 rfl rfl
  obtain ⟨r2,c3⟩ := c2.moveAt (j := 64) entry .rcx .r14 3 rfl rfl
  obtain ⟨r3,c4⟩ := c3.zeroAt (j := 65) entry .rax 2 rfl rfl
  obtain ⟨r4,c5⟩ := c4.zeroAt (j := 66) entry .r8 3 rfl rfl
  obtain ⟨r5,c6⟩ := c5.zeroAt (j := 67) entry .r9 3 rfl rfl
  obtain ⟨r6,c7⟩ := c6.zeroAt (j := 68) entry .r10 3 rfl rfl
  obtain ⟨r7,c8⟩ := c7.zeroAt (j := 69) entry .r11 3 rfl rfl
  have jump := nodes_record_jump entry c8 valid
  exact r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7.append (jump))))))))

def request_endCall (base : Address) (s : Cpu) :=
  let t := movePC s .rdi (s.regs.r15) (sitePC base 88)
  let u := movePC t .rsi (t.regs.rbx) (sitePC base 89)
  let v := movePC u .rdx 1 (sitePC base 90)
  (v.push .q (sitePC base 91)).setRip (childPC base .request_end)

def request_endEvents (base sp : Address) : List Access :=
  [event base 87,event base 88,event base 89,⟨sitePC base 90,5,none,some (sp-8,8)⟩]

theorem request_end_call (entry : SaveEntry initial) (cur : Cursor initial 87 s)
    (valid : canonical (childPC initial.rip .request_end) = true) :
    Replay initial.rip (continuation initial) s (request_endEvents initial.rip s.regs.rsp) (request_endCall initial.rip s) := by
  obtain ⟨r0,c1⟩ := cur.moveAt (j := 88) entry .rdi .r15 3 rfl rfl
  obtain ⟨r1,c2⟩ := c1.moveAt (j := 89) entry .rsi .rbx 3 rfl rfl
  obtain ⟨r2,c3⟩ := c2.literal (j := 90) entry .rdx 1 rfl rfl
  have jump := request_end_jump entry c3 valid
  exact r0.append (r1.append (r2.append (jump)))

end Discv5.OnNodes.X86_64
