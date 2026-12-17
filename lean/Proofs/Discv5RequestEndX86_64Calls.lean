import Proofs.Discv5RequestEndX86_64Jumps

namespace Discv5.RequestEnd.X86_64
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

def node_findCall (base : Address) (s : Cpu) :=
  let t := movePC s .rdi (s.regs.r15) (sitePC base 15)
  let u := movePC t .rsi (t.regs.rbx) (sitePC base 16)
  (u.push .q (sitePC base 17)).setRip (childPC base .node_find)

def node_findEvents (base sp : Address) : List Access :=
  [event base 14,event base 15,⟨sitePC base 16,5,none,some (sp-8,8)⟩]

theorem node_find_call (entry : SaveEntry initial) (cur : Cursor initial 14 s)
    (valid : canonical (childPC initial.rip .node_find) = true) :
    Replay initial.rip (continuation initial) s (node_findEvents initial.rip s.regs.rsp) (node_findCall initial.rip s) := by
  obtain ⟨r0,c1⟩ := cur.moveAt (j := 15) entry .rdi .r15 3 rfl rfl
  obtain ⟨r1,c2⟩ := c1.moveAt (j := 16) entry .rsi .rbx 3 rfl rfl
  have jump := node_find_jump entry c2 valid
  exact r0.append (r1.append (jump))

def node_removeCall (base : Address) (s : Cpu) :=
  let t := movePC s .rdi (s.regs.r15) (sitePC base 36)
  let u := movePC t .rsi (t.regs.r13) (sitePC base 37)
  (u.push .q (sitePC base 38)).setRip (childPC base .node_remove)

def node_removeEvents (base sp : Address) : List Access :=
  [event base 35,event base 36,⟨sitePC base 37,5,none,some (sp-8,8)⟩]

theorem node_remove_call (entry : SaveEntry initial) (cur : Cursor initial 35 s)
    (valid : canonical (childPC initial.rip .node_remove) = true) :
    Replay initial.rip (continuation initial) s (node_removeEvents initial.rip s.regs.rsp) (node_removeCall initial.rip s) := by
  obtain ⟨r0,c1⟩ := cur.moveAt (j := 36) entry .rdi .r15 3 rfl rfl
  obtain ⟨r1,c2⟩ := c1.moveAt (j := 37) entry .rsi .r13 3 rfl rfl
  have jump := node_remove_jump entry c2 valid
  exact r0.append (r1.append (jump))

def candidate_findCall (base : Address) (s : Cpu) :=
  let t := movePC s .rdi (s.regs.r13) (sitePC base 48)
  let u := movePC t .rsi (t.regs.rbx) (sitePC base 49)
  (u.push .q (sitePC base 50)).setRip (childPC base .candidate_find)

def candidate_findEvents (base sp : Address) : List Access :=
  [event base 47,event base 48,⟨sitePC base 49,5,none,some (sp-8,8)⟩]

theorem candidate_find_call (entry : SaveEntry initial) (cur : Cursor initial 47 s)
    (valid : canonical (childPC initial.rip .candidate_find) = true) :
    Replay initial.rip (continuation initial) s (candidate_findEvents initial.rip s.regs.rsp) (candidate_findCall initial.rip s) := by
  obtain ⟨r0,c1⟩ := cur.moveAt (j := 48) entry .rdi .r13 3 rfl rfl
  obtain ⟨r1,c2⟩ := c1.moveAt (j := 49) entry .rsi .rbx 3 rfl rfl
  have jump := candidate_find_jump entry c2 valid
  exact r0.append (r1.append (jump))

def lookup_advanceCall (base : Address) (s : Cpu) :=
  let t := movePC s .rdi (s.regs.r15) (sitePC base 58)
  let u := movePC t .rsi (t.regs.r13) (sitePC base 59)
  (u.push .q (sitePC base 60)).setRip (childPC base .lookup_advance)

def lookup_advanceEvents (base sp : Address) : List Access :=
  [event base 57,event base 58,⟨sitePC base 59,5,none,some (sp-8,8)⟩]

theorem lookup_advance_call (entry : SaveEntry initial) (cur : Cursor initial 57 s)
    (valid : canonical (childPC initial.rip .lookup_advance) = true) :
    Replay initial.rip (continuation initial) s (lookup_advanceEvents initial.rip s.regs.rsp) (lookup_advanceCall initial.rip s) := by
  obtain ⟨r0,c1⟩ := cur.moveAt (j := 58) entry .rdi .r15 3 rfl rfl
  obtain ⟨r1,c2⟩ := c1.moveAt (j := 59) entry .rsi .r13 3 rfl rfl
  have jump := lookup_advance_jump entry c2 valid
  exact r0.append (r1.append (jump))

end Discv5.RequestEnd.X86_64
