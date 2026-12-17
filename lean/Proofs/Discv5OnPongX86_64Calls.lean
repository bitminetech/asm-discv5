import Proofs.Discv5OnPongX86_64Jumps

namespace Discv5.OnPong.X86_64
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

def load_beCall (base : Address) (s : Cpu) :=
  let t := movePC s .rdi (s.regs.r15 + 64#64) (sitePC base 19)
  let u := movePC t .rsi 8 (sitePC base 20)
  (u.push .q (sitePC base 21)).setRip (childPC base .load_be)

def load_beEvents (base sp : Address) : List Access :=
  [event base 18,event base 19,⟨sitePC base 20,5,none,some (sp-8,8)⟩]

theorem load_be_call (entry : SaveEntry initial) (cur : Cursor initial 18 s)
    (valid : canonical (childPC initial.rip .load_be) = true) :
    Replay initial.rip (continuation initial) s (load_beEvents initial.rip s.regs.rsp) (load_beCall initial.rip s) := by
  obtain ⟨r0,c1⟩ := cur.leaAt (j := 19) entry .rdi .r15 64 4 rfl rfl
  obtain ⟨r1,c2⟩ := c1.literal (j := 20) entry .rsi 8 rfl rfl
  have jump := load_be_jump entry c2 valid
  exact r0.append (r1.append (jump))

def request_matchCall (base : Address) (s : Cpu) :=
  let t := movePC s .rdx (s.regs.rax) (sitePC base 22)
  let u := movePC t .rdi (t.regs.r15) (sitePC base 23)
  let v := movePC u .rsi (u.regs.r15 + 176#64) (sitePC base 24)
  let w := movePC v .rcx 1 (sitePC base 25)
  (w.push .q (sitePC base 26)).setRip (childPC base .request_match)

def request_matchEvents (base sp : Address) : List Access :=
  [event base 21,event base 22,event base 23,event base 24,⟨sitePC base 25,5,none,some (sp-8,8)⟩]

theorem request_match_call (entry : SaveEntry initial) (cur : Cursor initial 21 s)
    (valid : canonical (childPC initial.rip .request_match) = true) :
    Replay initial.rip (continuation initial) s (request_matchEvents initial.rip s.regs.rsp) (request_matchCall initial.rip s) := by
  obtain ⟨r0,c1⟩ := cur.moveAt (j := 22) entry .rdx .rax 3 rfl rfl
  obtain ⟨r1,c2⟩ := c1.moveAt (j := 23) entry .rdi .r15 3 rfl rfl
  obtain ⟨r2,c3⟩ := c2.leaAt (j := 24) entry .rsi .r15 176 7 rfl rfl
  obtain ⟨r3,c4⟩ := c3.literal (j := 25) entry .rcx 1 rfl rfl
  have jump := request_match_jump entry c4 valid
  exact r0.append (r1.append (r2.append (r3.append (jump))))

def msg_field_4Call (base : Address) (s : Cpu) :=
  let t := movePC s .rdi (s.regs.r15) (sitePC base 30)
  let u := movePC t .rsi 2 (sitePC base 31)
  (u.push .q (sitePC base 32)).setRip (childPC base .msg_field)

def msg_field_4Events (base sp : Address) : List Access :=
  [event base 29,event base 30,⟨sitePC base 31,5,none,some (sp-8,8)⟩]

theorem msg_field_4_call (entry : SaveEntry initial) (cur : Cursor initial 29 s)
    (valid : canonical (childPC initial.rip .msg_field) = true) :
    Replay initial.rip (continuation initial) s (msg_field_4Events initial.rip s.regs.rsp) (msg_field_4Call initial.rip s) := by
  obtain ⟨r0,c1⟩ := cur.moveAt (j := 30) entry .rdi .r15 3 rfl rfl
  obtain ⟨r1,c2⟩ := c1.literal (j := 31) entry .rsi 2 rfl rfl
  have jump := msg_field_jump_4 entry c2 valid
  exact r0.append (r1.append (jump))

def msg_field_5Call (base : Address) (s : Cpu) :=
  let t := movePC s .rdi (s.regs.r15) (sitePC base 43)
  let u := movePC t .rsi 3 (sitePC base 44)
  (u.push .q (sitePC base 45)).setRip (childPC base .msg_field)

def msg_field_5Events (base sp : Address) : List Access :=
  [event base 42,event base 43,⟨sitePC base 44,5,none,some (sp-8,8)⟩]

theorem msg_field_5_call (entry : SaveEntry initial) (cur : Cursor initial 42 s)
    (valid : canonical (childPC initial.rip .msg_field) = true) :
    Replay initial.rip (continuation initial) s (msg_field_5Events initial.rip s.regs.rsp) (msg_field_5Call initial.rip s) := by
  obtain ⟨r0,c1⟩ := cur.moveAt (j := 43) entry .rdi .r15 3 rfl rfl
  obtain ⟨r1,c2⟩ := c1.literal (j := 44) entry .rsi 3 rfl rfl
  have jump := msg_field_jump_5 entry c2 valid
  exact r0.append (r1.append (jump))

def item_uint_6Call (base : Address) (s : Cpu) :=
  let t := movePC s .rdi (s.regs.r15) (sitePC base 46)
  let u := movePC t .rsi (t.regs.rax) (sitePC base 47)
  (u.push .q (sitePC base 48)).setRip (childPC base .item_uint)

def item_uint_6Events (base sp : Address) : List Access :=
  [event base 45,event base 46,⟨sitePC base 47,5,none,some (sp-8,8)⟩]

theorem item_uint_6_call (entry : SaveEntry initial) (cur : Cursor initial 45 s)
    (valid : canonical (childPC initial.rip .item_uint) = true) :
    Replay initial.rip (continuation initial) s (item_uint_6Events initial.rip s.regs.rsp) (item_uint_6Call initial.rip s) := by
  obtain ⟨r0,c1⟩ := cur.moveAt (j := 46) entry .rdi .r15 3 rfl rfl
  obtain ⟨r1,c2⟩ := c1.moveAt (j := 47) entry .rsi .rax 3 rfl rfl
  have jump := item_uint_jump_6 entry c2 valid
  exact r0.append (r1.append (jump))

def actionCall (base : Address) (s : Cpu) :=
  let t := movePC s .rdi (s.regs.r15) (sitePC base 54)
  let u := movePC t .rsi 4 (sitePC base 55)
  let v := movePC u .rdx 80 (sitePC base 56)
  (v.push .q (sitePC base 57)).setRip (childPC base .action)

def actionEvents (base sp : Address) : List Access :=
  [event base 53,event base 54,event base 55,⟨sitePC base 56,5,none,some (sp-8,8)⟩]

theorem action_call (entry : SaveEntry initial) (cur : Cursor initial 53 s)
    (valid : canonical (childPC initial.rip .action) = true) :
    Replay initial.rip (continuation initial) s (actionEvents initial.rip s.regs.rsp) (actionCall initial.rip s) := by
  obtain ⟨r0,c1⟩ := cur.moveAt (j := 54) entry .rdi .r15 3 rfl rfl
  obtain ⟨r1,c2⟩ := c1.literal (j := 55) entry .rsi 4 rfl rfl
  obtain ⟨r2,c3⟩ := c2.literal (j := 56) entry .rdx 80 rfl rfl
  have jump := action_jump entry c3 valid
  exact r0.append (r1.append (r2.append (jump)))

def copyCall (base : Address) (s : Cpu) :=
  let t := movePC s .rdx (s.regs.r14) (sitePC base 71)
  (t.push .q (sitePC base 72)).setRip (childPC base .copy)

def copyEvents (base sp : Address) : List Access :=
  [event base 70,⟨sitePC base 71,5,none,some (sp-8,8)⟩]

theorem copy_call (entry : SaveEntry initial) (cur : Cursor initial 70 s)
    (valid : canonical (childPC initial.rip .copy) = true) :
    Replay initial.rip (continuation initial) s (copyEvents initial.rip s.regs.rsp) (copyCall initial.rip s) := by
  obtain ⟨r0,c1⟩ := cur.moveAt (j := 71) entry .rdx .r14 3 rfl rfl
  have jump := copy_jump entry c1 valid
  exact r0.append (jump)

def copy_9Call (base : Address) (s : Cpu) :=
  let t := movePC s .rdi (s.regs.r12 + 48#64) (sitePC base 73)
  let u := movePC t .rsi (t.regs.r15 + 176#64) (sitePC base 74)
  let v := movePC u .rdx 32 (sitePC base 75)
  (v.push .q (sitePC base 76)).setRip (childPC base .copy)

def copy_9Events (base sp : Address) : List Access :=
  [event base 72,event base 73,event base 74,⟨sitePC base 75,5,none,some (sp-8,8)⟩]

theorem copy_9_call (entry : SaveEntry initial) (cur : Cursor initial 72 s)
    (valid : canonical (childPC initial.rip .copy) = true) :
    Replay initial.rip (continuation initial) s (copy_9Events initial.rip s.regs.rsp) (copy_9Call initial.rip s) := by
  obtain ⟨r0,c1⟩ := cur.leaAt (j := 73) entry .rdi .r12 48 5 rfl rfl
  obtain ⟨r1,c2⟩ := c1.leaAt (j := 74) entry .rsi .r15 176 7 rfl rfl
  obtain ⟨r2,c3⟩ := c2.literal (j := 75) entry .rdx 32 rfl rfl
  have jump := copy_jump_9 entry c3 valid
  exact r0.append (r1.append (r2.append (jump)))

def request_endCall (base : Address) (s : Cpu) :=
  let t := movePC s .rdi (s.regs.r15) (sitePC base 77)
  let u := movePC t .rsi (t.regs.rbx) (sitePC base 78)
  let v := movePC u .rdx 1 (sitePC base 79)
  (v.push .q (sitePC base 80)).setRip (childPC base .request_end)

def request_endEvents (base sp : Address) : List Access :=
  [event base 76,event base 77,event base 78,⟨sitePC base 79,5,none,some (sp-8,8)⟩]

theorem request_end_call (entry : SaveEntry initial) (cur : Cursor initial 76 s)
    (valid : canonical (childPC initial.rip .request_end) = true) :
    Replay initial.rip (continuation initial) s (request_endEvents initial.rip s.regs.rsp) (request_endCall initial.rip s) := by
  obtain ⟨r0,c1⟩ := cur.moveAt (j := 77) entry .rdi .r15 3 rfl rfl
  obtain ⟨r1,c2⟩ := c1.moveAt (j := 78) entry .rsi .rbx 3 rfl rfl
  obtain ⟨r2,c3⟩ := c2.literal (j := 79) entry .rdx 1 rfl rfl
  have jump := request_end_jump entry c3 valid
  exact r0.append (r1.append (r2.append (jump)))

def node_findCall (base : Address) (s : Cpu) :=
  let t := movePC s .rdi (s.regs.r15) (sitePC base 81)
  let u := movePC t .rsi (t.regs.rbx) (sitePC base 82)
  (u.push .q (sitePC base 83)).setRip (childPC base .node_find)

def node_findEvents (base sp : Address) : List Access :=
  [event base 80,event base 81,⟨sitePC base 82,5,none,some (sp-8,8)⟩]

theorem node_find_call (entry : SaveEntry initial) (cur : Cursor initial 80 s)
    (valid : canonical (childPC initial.rip .node_find) = true) :
    Replay initial.rip (continuation initial) s (node_findEvents initial.rip s.regs.rsp) (node_findCall initial.rip s) := by
  obtain ⟨r0,c1⟩ := cur.moveAt (j := 81) entry .rdi .r15 3 rfl rfl
  obtain ⟨r1,c2⟩ := c1.moveAt (j := 82) entry .rsi .rbx 3 rfl rfl
  have jump := node_find_jump entry c2 valid
  exact r0.append (r1.append (jump))

def request_startCall (base : Address) (s : Cpu) :=
  let t := movePC s .rdi (s.regs.r15) (sitePC base 89)
  let u := movePC t .rsi (t.regs.r12) (sitePC base 90)
  let v := movePC u .rdx 771 (sitePC base 91)
  let w := movePC v .rcx 1 (sitePC base 92)
  let y := zeroRegister w .r8 (sitePC base 93)
  (y.push .q (sitePC base 94)).setRip (childPC base .request_start)

def request_startEvents (base sp : Address) : List Access :=
  [event base 88,event base 89,event base 90,event base 91,event base 92,⟨sitePC base 93,5,none,some (sp-8,8)⟩]

theorem request_start_call (entry : SaveEntry initial) (cur : Cursor initial 88 s)
    (valid : canonical (childPC initial.rip .request_start) = true) :
    Replay initial.rip (continuation initial) s (request_startEvents initial.rip s.regs.rsp) (request_startCall initial.rip s) := by
  obtain ⟨r0,c1⟩ := cur.moveAt (j := 89) entry .rdi .r15 3 rfl rfl
  obtain ⟨r1,c2⟩ := c1.moveAt (j := 90) entry .rsi .r12 3 rfl rfl
  obtain ⟨r2,c3⟩ := c2.literal (j := 91) entry .rdx 771 rfl rfl
  obtain ⟨r3,c4⟩ := c3.literal (j := 92) entry .rcx 1 rfl rfl
  obtain ⟨r4,c5⟩ := c4.zeroAt (j := 93) entry .r8 3 rfl rfl
  have jump := request_start_jump entry c5 valid
  exact r0.append (r1.append (r2.append (r3.append (r4.append (jump)))))

end Discv5.OnPong.X86_64
