import Proofs.Discv5HandleMessageX86_64Word

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.ChallengeFind.X86_64 (relative)
open Discv5.Bucket.X86_64 (offset_in writeN_outside)

private theorem octet_read (m : Mem) (a : Val) :
    m.readSize .b a = (m.read a).zeroExtend 64 := by
  simp [Mem.readSize, Mem.readN, Size.bytes, BitVec.zeroExtend]

private theorem octet_write (v : BitVec 8) (old : Val) :
    Value.writeView .d old (Value.zext .b (v.zeroExtend 64)) = v.zeroExtend 64 := by
  have range := v.isLt
  apply BitVec.eq_of_toNat_eq
  change (v.setWidth 64 &&& 255#64 &&& 4294967295#64).toNat = (v.setWidth 64).toNat
  simp only [BitVec.toNat_and,BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (show v.toNat < 2^64 by omega)]
  change (v.toNat &&& (2^8-1)) &&& (2^32-1) = v.toNat
  rw [Nat.and_two_pow_sub_one_of_lt_two_pow range,
    Nat.and_two_pow_sub_one_of_lt_two_pow (show v.toNat < 2^32 by omega)]

theorem Cursor.load8 {initial s : Cpu} {i j : Site} (entry : SaveEntry initial)
    (start : Cursor initial i s) (dst src : GPR) (delta : Address) (len : Nat)
    (op : instructionAt i = ⟨.movx .zero .d .b dst (.mem (relative src delta)), len⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) (fixed : i.val ≠ 26 := by decide) :
    let addr := s.regs.get src + delta
    let t := movePC s dst ((s.mem.read addr).zeroExtend 64) (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [readEvent initial.rip i addr 1] t ∧ Cursor initial j t := by
  dsimp only
  refine ⟨start.instruction entry ?_ ?_ fixed,rfl,start.live,start.image⟩
  · rw [op, step_movx_memsrc .zero .d .b dst _ start.live rfl, relative_addr,
        start.pc, site_add _ i j _ next]
    rw [Cpu.readMem,octet_read,octet_write]; rfl
  · unfold readEvent
    rw [op]
    simp only [observe, Discv5.NodeAdd.X86_64.observe, relative_addr, start.pc]

private theorem lea_offset (s : Cpu) (r : GPR) (delta pc : Address) :
    (relative r delta).offset s pc = s.regs.get r + delta := by
  simp [Ea.offset, relative]

theorem Cursor.leaAt {initial s : Cpu} {i j : Site} (entry : SaveEntry initial)
    (start : Cursor initial i s) (dst src : GPR) (delta : Address) (len : Nat)
    (op : instructionAt i = ⟨.lea .q dst (relative src delta), len⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) (fixed : i.val ≠ 26 := by decide) :
    let t := movePC s dst (s.regs.get src + delta) (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧ Cursor initial j t := by
  refine ⟨start.instruction entry ?_ ?_ fixed,rfl,start.live,start.image⟩
  · rw [op,step_lea .q dst _ start.live rfl,lea_offset,start.pc,site_add _ i j _ next]
    simp [movePC,Value.writeView_q]
  · unfold event
    rw [op]
    exact congrArg (fun p => (⟨p,len,none,none⟩ : Access)) start.pc

variable {initial s : Cpu}

open Discv5.ChallengeFind.X86_64 (zeroRegister)

theorem Cursor.zeroAt {initial s : Cpu} {i j : Site} (entry : SaveEntry initial)
    (start : Cursor initial i s) (r : GPR) (len : Nat)
    (op : instructionAt i = ⟨.bin .xor .d (.reg r) (.reg r), len⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) (fixed : i.val ≠ 26 := by decide) :
    let t := zeroRegister s r (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧ Cursor initial j t := by
  dsimp only
  refine ⟨start.instruction entry ?_ ?_ fixed,rfl,start.live,start.image⟩
  · rw [op, step_xor_reg_reg .d r r start.live, start.pc, site_add _ i j _ next]
    simp [zeroRegister, Value.trunc, Value.writeView, Cpu.getReg]
  · unfold event
    rw [op]
    exact congrArg (fun p => (⟨p, len, none, none⟩ : Access)) start.pc

theorem Cursor.selectAt {initial s : Cpu} {i yes no : Site} (entry : SaveEntry initial)
    (cur : Cursor initial i s) (width : Nat) (cc : Cc) (disp : Address) (take : Bool)
    (op : instructionAt i = ⟨.jcc cc disp, width⟩) (test : cc.eval s.flags = take)
    (dst : BitVec.ofNat 64 offsets[i.val]! + (BitVec.ofNat 64 width + disp) = BitVec.ofNat 64 offsets[yes.val]!)
    (fall : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 width = BitVec.ofNat 64 offsets[no.val]!)
    (valid : canonical (sitePC initial.rip yes) = true) (fixed : i.val ≠ 26 := by decide) :
    let t := s.setRip (sitePC initial.rip (if take then yes else no))
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧
      Cursor initial (if take then yes else no) t := by
  refine ⟨cur.instruction entry ?_ ?_ fixed,rfl,cur.live,cur.image⟩
  · have allowed (_ : cc.eval s.flags = true) : canonical (s.rip + BitVec.ofNat 64 width + disp) = true := by
      rw [cur.pc,BitVec.add_assoc,site_add _ i yes _ dst]
      exact valid
    rw [op,step_jcc cc disp cur.live allowed,test]
    cases take
    · change s.setRip (s.rip + BitVec.ofNat 64 width) = _
      rw [cur.pc,site_add _ i no _ fall]
      rfl
    · change s.setRip (s.rip + BitVec.ofNat 64 width + disp) = _
      rw [cur.pc,BitVec.add_assoc,site_add _ i yes _ dst]
      rfl
  · unfold event
    rw [op]
    exact congrArg (fun pc => (⟨pc,width,none,none⟩ : Access)) cur.pc

def testRax (s : Cpu) (pc : Address) : Cpu :=
  {s with
    flags := Flags.logic .q s.regs.rax (s.oracle.bits s.oracle.cursor) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor + 1}
    rip := pc}

theorem Cursor.testAt {initial s : Cpu} {i j : Site} (entry : SaveEntry initial)
    (start : Cursor initial i s) (op : instructionAt i = ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + 3#64 = BitVec.ofNat 64 offsets[j.val]!) (fixed : i.val ≠ 26 := by decide) :
    let t := testRax s (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧
    Cursor initial j t ∧ t.flags.zf = (s.regs.rax == 0#64) := by
  have effect : step (instructionAt i) s = testRax s (sitePC initial.rip j) := by
    rw [op, step_test_reg_reg .q .rax .rax start.live, start.pc, site_add _ i j 3#64 next]
    simp [testRax, Cpu.getReg, Regs.get]
  have obs : observe s (instructionAt i) = event initial.rip i := by
    unfold event
    rw [op]
    exact congrArg (fun p => (⟨p, 3, none, none⟩ : Access)) start.pc
  exact ⟨start.instruction entry effect obs fixed, ⟨rfl, start.live, start.image⟩,
    by simp [testRax, Flags.logic, Flags.fromResult, Value.isZero]⟩

theorem Cursor.jumpAt {initial s : Cpu} {i j : Site} (entry : SaveEntry initial)
    (start : Cursor initial i s) (len : Nat) (disp : Address) (op : instructionAt i = ⟨.jmp (.rel disp), len⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + (BitVec.ofNat 64 len + disp) = BitVec.ofNat 64 offsets[j.val]!)
    (valid : canonical (sitePC initial.rip j) = true) (fixed : i.val ≠ 26 := by decide) :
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
  exact ⟨start.instruction entry effect observation fixed,rfl,start.live,start.image⟩

theorem add_memory (s : Cpu) (r : GPR) (ea : Ea) (len : Nat) (live : Live s) (plain : ea.lock = false) :
    step ⟨.bin .add .q (.reg r) (.mem ea),len⟩ s =
      addRegister s r (s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len)))
        (s.rip + BitVec.ofNat 64 len) := by
  simp [step,stopped_of_live live,plain,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.getReg,
    Value.trunc_q,Flags.addResult,Cpu.writeOperand,Cpu.setReg,Value.writeView_q,Cpu.setFlags,Cpu.setRip,addRegister]
  exact ⟨rfl,rfl⟩

variable {initial s : Cpu} {i j : Site}

theorem Cursor.readWord (entry : SaveEntry initial)
    (cur : Cursor initial i s) (dst src : GPR) (amount : Address) (len : Nat)
    (op : instructionAt i = ⟨.bin .add .q (.reg dst) (.mem (relative src amount)),len⟩)
    (edge : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) (fixed : i.val ≠ 26 := by decide) :
    let t := addRegister s dst (s.mem.readSize .q (s.regs.get src + amount)) (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [readEvent initial.rip i (s.regs.get src + amount) 8] t ∧
      Cursor initial j t := by
  refine ⟨cur.instruction entry ?_ ?_ fixed,rfl,cur.live,cur.image⟩
  · rw [op,add_memory _ _ _ _ cur.live rfl,relative_addr,cur.pc,site_add _ i j _ edge]
  · unfold readEvent
    rw [op]
    simp only [observe,Discv5.NodeAdd.X86_64.observe,relative_addr,cur.pc,Size.bytes]

end Discv5.HandleMessage.X86_64
