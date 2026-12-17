import Proofs.Discv5OnFindNodeX86_64Jumps

namespace Discv5.OnFindNode.X86_64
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
  let t := movePC s .r15 (s.regs.rdi) (sitePC base 8)
  let u := movePC t .rsi 1 (sitePC base 9)
  (u.push .q (sitePC base 10)).setRip (childPC base .msg_field)

def msg_fieldEvents (base sp : Address) : List Access :=
  [event base 7,event base 8,⟨sitePC base 9,5,none,some (sp-8,8)⟩]

theorem msg_field_call (entry : SaveEntry initial) (cur : Cursor initial 7 s)
    (valid : canonical (childPC initial.rip .msg_field) = true) :
    Replay initial.rip (continuation initial) s (msg_fieldEvents initial.rip s.regs.rsp) (msg_fieldCall initial.rip s) := by
  obtain ⟨r0,c1⟩ := cur.moveAt (j := 8) entry .r15 .rdi 3 rfl rfl
  obtain ⟨r1,c2⟩ := c1.literal (j := 9) entry .rsi 1 rfl rfl
  have jump := msg_field_jump entry c2 valid
  exact r0.append (r1.append (jump))

def item_uintCall (base : Address) (s : Cpu) :=
  let t := movePC s .rdi (s.regs.r15) (sitePC base 30)
  (t.push .q (sitePC base 31)).setRip (childPC base .item_uint)

def item_uintEvents (base sp : Address) : List Access :=
  [event base 29,⟨sitePC base 30,5,none,some (sp-8,8)⟩]

theorem item_uint_call (entry : SaveEntry initial) (cur : Cursor initial 29 s)
    (valid : canonical (childPC initial.rip .item_uint) = true) :
    Replay initial.rip (continuation initial) s (item_uintEvents initial.rip s.regs.rsp) (item_uintCall initial.rip s) := by
  obtain ⟨r0,c1⟩ := cur.moveAt (j := 30) entry .rdi .r15 3 rfl rfl
  have jump := item_uint_jump entry c1 valid
  exact r0.append (jump)

def log_distanceCall (base : Address) (s : Cpu) :=
  let t := movePC s .rsi (s.regs.rbx) (sitePC base 73)
  (t.push .q (sitePC base 74)).setRip (childPC base .log_distance)

def log_distanceEvents (base sp : Address) : List Access :=
  [event base 72,⟨sitePC base 73,5,none,some (sp-8,8)⟩]

theorem log_distance_call (entry : SaveEntry initial) (cur : Cursor initial 72 s)
    (valid : canonical (childPC initial.rip .log_distance) = true) :
    Replay initial.rip (continuation initial) s (log_distanceEvents initial.rip s.regs.rsp) (log_distanceCall initial.rip s) := by
  obtain ⟨r0,c1⟩ := cur.moveAt (j := 73) entry .rsi .rbx 3 rfl rfl
  have jump := log_distance_jump entry c1 valid
  exact r0.append (jump)

def nodes_packCall (base : Address) (s : Cpu) :=
  let t := movePC s .rdi (s.regs.r15) (sitePC base 83)
  let u := movePC t .rsi (t.regs.r13) (sitePC base 84)
  let v := zeroRegister u .rdx (sitePC base 85)
  let w := zeroRegister v .rcx (sitePC base 86)
  (w.push .q (sitePC base 87)).setRip (childPC base .nodes_pack)

def nodes_packEvents (base sp : Address) : List Access :=
  [event base 82,event base 83,event base 84,event base 85,⟨sitePC base 86,5,none,some (sp-8,8)⟩]

theorem nodes_pack_call (entry : SaveEntry initial) (cur : Cursor initial 82 s)
    (valid : canonical (childPC initial.rip .nodes_pack) = true) :
    Replay initial.rip (continuation initial) s (nodes_packEvents initial.rip s.regs.rsp) (nodes_packCall initial.rip s) := by
  obtain ⟨r0,c1⟩ := cur.moveAt (j := 83) entry .rdi .r15 3 rfl rfl
  obtain ⟨r1,c2⟩ := c1.moveAt (j := 84) entry .rsi .r13 3 rfl rfl
  obtain ⟨r2,c3⟩ := c2.zeroAt (j := 85) entry .rdx 2 rfl rfl
  obtain ⟨r3,c4⟩ := c3.zeroAt (j := 86) entry .rcx 2 rfl rfl
  have jump := nodes_pack_jump entry c4 valid
  exact r0.append (r1.append (r2.append (r3.append (jump))))

def nodes_pack_4Call (base : Address) (s : Cpu) :=
  let t := movePC s .rcx (s.regs.rax) (sitePC base 88)
  let u := movePC t .rdi (t.regs.r15) (sitePC base 89)
  let v := movePC u .rsi (u.regs.r13) (sitePC base 90)
  let w := movePC v .rdx 1 (sitePC base 91)
  (w.push .q (sitePC base 92)).setRip (childPC base .nodes_pack)

def nodes_pack_4Events (base sp : Address) : List Access :=
  [event base 87,event base 88,event base 89,event base 90,⟨sitePC base 91,5,none,some (sp-8,8)⟩]

theorem nodes_pack_4_call (entry : SaveEntry initial) (cur : Cursor initial 87 s)
    (valid : canonical (childPC initial.rip .nodes_pack) = true) :
    Replay initial.rip (continuation initial) s (nodes_pack_4Events initial.rip s.regs.rsp) (nodes_pack_4Call initial.rip s) := by
  obtain ⟨r0,c1⟩ := cur.moveAt (j := 88) entry .rcx .rax 3 rfl rfl
  obtain ⟨r1,c2⟩ := c1.moveAt (j := 89) entry .rdi .r15 3 rfl rfl
  obtain ⟨r2,c3⟩ := c2.moveAt (j := 90) entry .rsi .r13 3 rfl rfl
  obtain ⟨r3,c4⟩ := c3.literal (j := 91) entry .rdx 1 rfl rfl
  have jump := nodes_pack_jump_4 entry c4 valid
  exact r0.append (r1.append (r2.append (r3.append (jump))))

end Discv5.OnFindNode.X86_64
