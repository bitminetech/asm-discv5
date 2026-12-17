import Proofs.Discv5LookupStartX86_64Jumps

namespace Discv5.LookupStart.X86_64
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

def emit_doneCall (base : Address) (s : Cpu) :=
  let t := movePC s .rdi (s.regs.r15) (sitePC base 18)
  let u := movePC t .rsi (t.regs.rbx) (sitePC base 19)
  let v := zeroRegister u .rdx (sitePC base 20)
  (v.push .q (sitePC base 21)).setRip (childPC base .emit_done)

def emit_doneEvents (base sp : Address) : List Access :=
  [event base 17,event base 18,event base 19,⟨sitePC base 20,5,none,some (sp-8,8)⟩]

theorem emit_done_call (entry : SaveEntry initial) (cur : Cursor initial 17 s)
    (valid : canonical (childPC initial.rip .emit_done) = true) :
    Replay initial.rip (continuation initial) s (emit_doneEvents initial.rip s.regs.rsp) (emit_doneCall initial.rip s) := by
  obtain ⟨r0,c1⟩ := cur.moveAt (j := 18) entry .rdi .r15 3 rfl rfl
  obtain ⟨r1,c2⟩ := c1.moveAt (j := 19) entry .rsi .rbx 3 rfl rfl
  obtain ⟨r2,c3⟩ := c2.zeroAt (j := 20) entry .rdx 2 rfl rfl
  have jump := emit_done_jump entry c3 valid
  exact r0.append (r1.append (r2.append (jump)))

def zeroCall (base : Address) (s : Cpu) :=
  let t := movePC s .rdi (s.regs.rbp) (sitePC base 23)
  let u := movePC t .rsi 1848 (sitePC base 24)
  (u.push .q (sitePC base 25)).setRip (childPC base .zero)

def zeroEvents (base sp : Address) : List Access :=
  [event base 22,event base 23,⟨sitePC base 24,5,none,some (sp-8,8)⟩]

theorem zero_call (entry : SaveEntry initial) (cur : Cursor initial 22 s)
    (valid : canonical (childPC initial.rip .zero) = true) :
    Replay initial.rip (continuation initial) s (zeroEvents initial.rip s.regs.rsp) (zeroCall initial.rip s) := by
  obtain ⟨r0,c1⟩ := cur.moveAt (j := 23) entry .rdi .rbp 3 rfl rfl
  obtain ⟨r1,c2⟩ := c1.literal (j := 24) entry .rsi 1848 rfl rfl
  have jump := zero_jump entry c2 valid
  exact r0.append (r1.append (jump))

def copyCall (base : Address) (s : Cpu) :=
  let t := movePC s .rdi (s.regs.rbp) (sitePC base 26)
  let u := movePC t .rsi (t.regs.rbx) (sitePC base 27)
  let v := movePC u .rdx 32 (sitePC base 28)
  (v.push .q (sitePC base 29)).setRip (childPC base .copy)

def copyEvents (base sp : Address) : List Access :=
  [event base 25,event base 26,event base 27,⟨sitePC base 28,5,none,some (sp-8,8)⟩]

theorem copy_call (entry : SaveEntry initial) (cur : Cursor initial 25 s)
    (valid : canonical (childPC initial.rip .copy) = true) :
    Replay initial.rip (continuation initial) s (copyEvents initial.rip s.regs.rsp) (copyCall initial.rip s) := by
  obtain ⟨r0,c1⟩ := cur.moveAt (j := 26) entry .rdi .rbp 3 rfl rfl
  obtain ⟨r1,c2⟩ := c1.moveAt (j := 27) entry .rsi .rbx 3 rfl rfl
  obtain ⟨r2,c3⟩ := c2.literal (j := 28) entry .rdx 32 rfl rfl
  have jump := copy_jump entry c3 valid
  exact r0.append (r1.append (r2.append (jump)))

def candidate_insertCall (base : Address) (s : Cpu) :=
  let t := movePC s .rdi (s.regs.r15) (sitePC base 36)
  let u := movePC t .rsi (t.regs.rbp) (sitePC base 37)
  let v := movePC u .rdx (u.regs.r13) (sitePC base 38)
  (v.push .q (sitePC base 39)).setRip (childPC base .candidate_insert)

def candidate_insertEvents (base sp : Address) : List Access :=
  [event base 35,event base 36,event base 37,⟨sitePC base 38,5,none,some (sp-8,8)⟩]

theorem candidate_insert_call (entry : SaveEntry initial) (cur : Cursor initial 35 s)
    (valid : canonical (childPC initial.rip .candidate_insert) = true) :
    Replay initial.rip (continuation initial) s (candidate_insertEvents initial.rip s.regs.rsp) (candidate_insertCall initial.rip s) := by
  obtain ⟨r0,c1⟩ := cur.moveAt (j := 36) entry .rdi .r15 3 rfl rfl
  obtain ⟨r1,c2⟩ := c1.moveAt (j := 37) entry .rsi .rbp 3 rfl rfl
  obtain ⟨r2,c3⟩ := c2.moveAt (j := 38) entry .rdx .r13 3 rfl rfl
  have jump := candidate_insert_jump entry c3 valid
  exact r0.append (r1.append (r2.append (jump)))

def lookup_advanceCall (base : Address) (s : Cpu) :=
  let t := movePC s .rdi (s.regs.r15) (sitePC base 43)
  let u := movePC t .rsi (t.regs.rbp) (sitePC base 44)
  (u.push .q (sitePC base 45)).setRip (childPC base .lookup_advance)

def lookup_advanceEvents (base sp : Address) : List Access :=
  [event base 42,event base 43,⟨sitePC base 44,5,none,some (sp-8,8)⟩]

theorem lookup_advance_call (entry : SaveEntry initial) (cur : Cursor initial 42 s)
    (valid : canonical (childPC initial.rip .lookup_advance) = true) :
    Replay initial.rip (continuation initial) s (lookup_advanceEvents initial.rip s.regs.rsp) (lookup_advanceCall initial.rip s) := by
  obtain ⟨r0,c1⟩ := cur.moveAt (j := 43) entry .rdi .r15 3 rfl rfl
  obtain ⟨r1,c2⟩ := c1.moveAt (j := 44) entry .rsi .rbp 3 rfl rfl
  have jump := lookup_advance_jump entry c2 valid
  exact r0.append (r1.append (jump))

end Discv5.LookupStart.X86_64
