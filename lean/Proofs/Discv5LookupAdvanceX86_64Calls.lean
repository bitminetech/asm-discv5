import Proofs.Discv5LookupAdvanceX86_64Jumps

namespace Discv5.LookupAdvance.X86_64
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

def lookup_distancesCall (base : Address) (s : Cpu) :=
  let t := movePC s .rdi (s.regs.rbx) (sitePC base 41)
  let u := movePC t .rsi (t.regs.r13) (sitePC base 42)
  (u.push .q (sitePC base 43)).setRip (childPC base .lookup_distances)

def lookup_distancesEvents (base sp : Address) : List Access :=
  [event base 40,event base 41,⟨sitePC base 42,5,none,some (sp-8,8)⟩]

theorem lookup_distances_call (entry : SaveEntry initial) (cur : Cursor initial 40 s)
    (valid : canonical (childPC initial.rip .lookup_distances) = true) :
    Replay initial.rip (continuation initial) s (lookup_distancesEvents initial.rip s.regs.rsp) (lookup_distancesCall initial.rip s) := by
  obtain ⟨r0,c1⟩ := cur.moveAt (j := 41) entry .rdi .rbx 3 rfl rfl
  obtain ⟨r1,c2⟩ := c1.moveAt (j := 42) entry .rsi .r13 3 rfl rfl
  have jump := lookup_distances_jump entry c2 valid
  exact r0.append (r1.append (jump))

def request_startCall (base : Address) (s : Cpu) :=
  let t := movePC s .rdi (s.regs.r15) (sitePC base 49)
  let u := movePC t .rsi (t.regs.r13) (sitePC base 50)
  (u.push .q (sitePC base 51)).setRip (childPC base .request_start)

def request_startEvents (base sp : Address) : List Access :=
  [event base 48,event base 49,⟨sitePC base 50,5,none,some (sp-8,8)⟩]

theorem request_start_call (entry : SaveEntry initial) (cur : Cursor initial 48 s)
    (valid : canonical (childPC initial.rip .request_start) = true) :
    Replay initial.rip (continuation initial) s (request_startEvents initial.rip s.regs.rsp) (request_startCall initial.rip s) := by
  obtain ⟨r0,c1⟩ := cur.moveAt (j := 49) entry .rdi .r15 3 rfl rfl
  obtain ⟨r1,c2⟩ := c1.moveAt (j := 50) entry .rsi .r13 3 rfl rfl
  have jump := request_start_jump entry c2 valid
  exact r0.append (r1.append (jump))

end Discv5.LookupAdvance.X86_64
