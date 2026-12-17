import Proofs.Discv5OnNodesX86_64Gates

namespace Discv5.OnNodes.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000


theorem Cursor.jumpAt {initial s : Cpu} {i j : Site} (entry : SaveEntry initial)
    (start : Cursor initial i s) (len : Nat) (disp : Address) (op : instructionAt i = ⟨.jmp (.rel disp), len⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + (BitVec.ofNat 64 len + disp) = BitVec.ofNat 64 offsets[j.val]!)
    (valid : canonical (sitePC initial.rip j) = true) :
    let t := s.setRip (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧ Cursor initial j t := by
  have effect : step (instructionAt i) s = s.setRip (sitePC initial.rip j) := by
    have eq : s.rip + BitVec.ofNat 64 len + disp = sitePC initial.rip j := by
      rw [start.pc, BitVec.add_assoc, site_add _ i j _ next]
    rw [op,step_jmp_rel disp start.live (by rw [eq]; exact valid),eq]
    rfl
  have observation : observe s (instructionAt i) = event initial.rip i := by
    unfold event
    rw [op]
    exact congrArg (fun p => (⟨p,len,none,none⟩ : Access)) start.pc
  exact ⟨start.instruction entry effect observation,rfl,start.live,start.image⟩

open Discv5.ChallengeFind.X86_64 (increment)

theorem Cursor.incAt {initial s : Cpu} {i j : Site} (entry : SaveEntry initial)
    (start : Cursor initial i s) (r : GPR) (len : Nat) (op : instructionAt i = ⟨.un .inc .q (.reg r), len⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    let t := increment s r (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧ Cursor initial j t := by
  refine ⟨start.instruction entry ?_ ?_,rfl,start.live,start.image⟩
  · rw [op, step_inc_reg .q r start.live, start.pc, site_add _ i j _ next]
    simp [increment, Cpu.getReg, Flags.addResult, Value.writeView_q]
  · unfold event
    rw [op]
    exact congrArg (fun p => (⟨p, len, none, none⟩ : Access)) start.pc


open Discv5.ChallengeFind.X86_64 (relative)

def shifted (s : Cpu) (dst : GPR) (k : ShiftKind) (val pc : Address) :=
  {s with
    regs := s.regs.set dst val
    flags := Flags.shiftFlags k .q (s.regs.get dst) val 5
      (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor+1))
      (s.oracle.bits (s.oracle.cursor+2)) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor+3}
    rip := pc}

def subtractRegister (s : Cpu) (dst : GPR) (v pc : Address) :=
  {s with
    regs := s.regs.set dst (s.regs.get dst - v)
    flags := Flags.sub .q (s.regs.get dst) v s.flags
    rip := pc}

theorem add_memory (s : Cpu) (r : GPR) (ea : Ea) (len : Nat) (live : Live s) (plain : ea.lock = false) :
    step ⟨.bin .add .q (.reg r) (.mem ea),len⟩ s =
      addRegister s r (s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len)))
        (s.rip + BitVec.ofNat 64 len) := by
  simp [step,stopped_of_live live,plain,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.getReg,
    Value.trunc_q,Flags.addResult,Cpu.writeOperand,Cpu.setReg,Value.writeView_q,Cpu.setFlags,Cpu.setRip,addRegister]
  exact ⟨rfl,rfl⟩

variable {initial s : Cpu} {i j : Site}

theorem Cursor.addWord (entry : SaveEntry initial)
    (cur : Cursor initial i s) (dst src : GPR) (len : Nat)
    (op : instructionAt i = ⟨.bin .add .q (.reg dst) (.reg src),len⟩)
    (edge : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    let t := addRegister s dst (s.regs.get src) (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧
      Cursor initial j t := by
  refine ⟨cur.instruction entry ?_ ?_,rfl,cur.live,cur.image⟩
  · rw [op,step_add_reg_reg .q dst src cur.live,cur.pc,site_add _ i j _ edge]
    simp [addRegister,Cpu.getReg,Value.writeView_q,Flags.addResult]
  · unfold event
    rw [op]
    exact congrArg (fun p => (⟨p,len,none,none⟩ : Access)) cur.pc

theorem Cursor.subWord (entry : SaveEntry initial)
    (cur : Cursor initial i s) (dst src : GPR) (len : Nat)
    (op : instructionAt i = ⟨.bin .sub .q (.reg dst) (.reg src),len⟩)
    (edge : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    let t := subtractRegister s dst (s.regs.get src) (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧
      Cursor initial j t := by
  refine ⟨cur.instruction entry ?_ ?_,rfl,cur.live,cur.image⟩
  · rw [op,step_sub_reg_reg .q dst src cur.live,cur.pc,site_add _ i j _ edge]
    simp [subtractRegister,Cpu.getReg,Value.writeView_q,Flags.subResult]
  · unfold event
    rw [op]
    exact congrArg (fun p => (⟨p,len,none,none⟩ : Access)) cur.pc

theorem Cursor.shrWord (entry : SaveEntry initial)
    (cur : Cursor initial i s) (dst : GPR) (len : Nat)
    (op : instructionAt i = ⟨.shift .shr .q (.reg dst) (.imm8 5),len⟩)
    (edge : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    let t := shifted s dst .shr (s.regs.get dst >>> 5) (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧
      Cursor initial j t := by
  refine ⟨cur.instruction entry ?_ ?_,rfl,cur.live,cur.image⟩
  · rw [op,step_shift_reg_nonzero .shr .q dst 5 cur.live (by decide),cur.pc,site_add _ i j _ edge]
    simp [shifted,Cpu.getReg,Value.writeView_q] <;> exact ⟨rfl,rfl⟩
  · unfold event
    rw [op]
    exact congrArg (fun p => (⟨p,len,none,none⟩ : Access)) cur.pc

theorem Cursor.shlWord (entry : SaveEntry initial)
    (cur : Cursor initial i s) (dst : GPR) (len : Nat)
    (op : instructionAt i = ⟨.shift .shl .q (.reg dst) (.imm8 5),len⟩)
    (edge : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    let t := shifted s dst .shl (s.regs.get dst <<< 5) (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧
      Cursor initial j t := by
  refine ⟨cur.instruction entry ?_ ?_,rfl,cur.live,cur.image⟩
  · rw [op,step_shift_reg_nonzero .shl .q dst 5 cur.live (by decide),cur.pc,site_add _ i j _ edge]
    simp [shifted,Cpu.getReg,Value.writeView_q] <;> exact ⟨rfl,rfl⟩
  · unfold event
    rw [op]
    exact congrArg (fun p => (⟨p,len,none,none⟩ : Access)) cur.pc

theorem Cursor.readWord (entry : SaveEntry initial)
    (cur : Cursor initial i s) (dst src : GPR) (amount : Address) (len : Nat)
    (op : instructionAt i = ⟨.bin .add .q (.reg dst) (.mem (relative src amount)),len⟩)
    (edge : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    let t := addRegister s dst (s.mem.readSize .q (s.regs.get src + amount)) (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [readEvent initial.rip i (s.regs.get src + amount) 8] t ∧
      Cursor initial j t := by
  refine ⟨cur.instruction entry ?_ ?_,rfl,cur.live,cur.image⟩
  · rw [op,add_memory _ _ _ _ cur.live rfl,relative_addr,cur.pc,site_add _ i j _ edge]
  · unfold readEvent
    rw [op]
    simp only [observe,Discv5.NodeAdd.X86_64.observe,relative_addr,cur.pc,Size.bytes]

end Discv5.OnNodes.X86_64
