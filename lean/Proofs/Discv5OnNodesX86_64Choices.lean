import Proofs.Discv5OnNodesX86_64Checks
namespace Discv5.OnNodes.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def raised (v : BitVec 8) : Address := v.zeroExtend 64 + 1

theorem raised_nat (v : BitVec 8) : (raised v).toNat = v.toNat + 1 := by
  have := v.isLt
  rw [raised,BitVec.toNat_add,BitVec.zeroExtend,BitVec.toNat_setWidth]
  change (v.toNat % 2^64 + 1) % 2^64 = _
  omega

theorem raised_byte (v : BitVec 8) :
    (raised v).truncate 8 = BitVec.ofNat 8 (v.toNat+1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.truncate,BitVec.toNat_setWidth,raised_nat,BitVec.toNat_ofNat]

def increment (base : Address) (v : BitVec 8) (s : Cpu) : Cpu :=
  {s with
    regs := s.regs.set .rcx (raised v)
    flags := Flags.inc .d (Value.trunc .d (v.zeroExtend 64)) s.flags
    rip := sitePC base 79}

private theorem increment_value : ∀ v : BitVec 8,
    Value.writeView .d (v.zeroExtend 64) (Flags.addResult .d (Value.trunc .d (v.zeroExtend 64)) 1) =
      raised v := by
  decide +kernel

theorem increment_run {initial s : Cpu} {v : BitVec 8} (entry : SaveEntry initial)
    (cur : Cursor initial 78 s) (arg : s.regs.rcx = v.zeroExtend 64) :
    Replay initial.rip (continuation initial) s [event initial.rip 78] (increment initial.rip v s) ∧
      Cursor initial 79 (increment initial.rip v s) := by
  have op : instructionAt 78 = ⟨.un .inc .d (.reg .rcx),2⟩ := rfl
  have effect : step (instructionAt 78) s = increment initial.rip v s := by
    rw [op,step_inc_reg .d .rcx cur.live,cur.pc,site_add _ 78 79 _ rfl]
    simp only [increment,Cpu.getReg,Regs.get,arg,Bool.false_eq_true,if_false,increment_value]
  have obs : observe s (instructionAt 78) = event initial.rip 78 := by
    unfold event
    rw [op]
    exact congrArg (fun p => (⟨p,2,none,none⟩ : Access)) cur.pc
  exact ⟨cur.instruction entry effect obs,rfl,cur.live,cur.image⟩

open Discv5.ChallengeFind.X86_64 (relative)

def knownTotalNext (v : BitVec 8) : Site := if !(v == 0#8) then 77 else 69
def testedTotal (base : Address) (v : BitVec 8) (s : Cpu) : Cpu :=
  {s with
    flags := Flags.logic .d (Value.trunc .d (v.zeroExtend 64)) (s.oracle.bits s.oracle.cursor) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor + 1}
    rip := sitePC base (knownTotalNext v)}

theorem knownTotal_run {initial s : Cpu} {v : BitVec 8} (entry : SaveEntry initial)
    (cur : Cursor initial 67 s) (arg : s.regs.rax = v.zeroExtend 64)
    (valid : canonical (sitePC initial.rip 77) = true) :
    Replay initial.rip (continuation initial) s [event initial.rip 67,event initial.rip 68]
      (testedTotal initial.rip v s) ∧ Cursor initial (knownTotalNext v) (testedTotal initial.rip v s) := by
  let t := (testedTotal initial.rip v s).setRip (sitePC initial.rip 68)
  have op : instructionAt 67 = ⟨.bin .test .d (.reg .rax) (.reg .rax),2⟩ := rfl
  have effect : step (instructionAt 67) s = t := by
    rw [op,step_test_reg_reg .d .rax .rax cur.live,cur.pc,site_add _ 67 68 _ rfl]
    simp [t,testedTotal,Cpu.setRip,Cpu.getReg,Regs.get,arg]
  have obs : observe s (instructionAt 67) = event initial.rip 67 := by
    rw [op]
    exact congrArg (fun p => (⟨p,2,none,none⟩ : Access)) cur.pc
  have ct : Cursor initial 68 t := ⟨rfl,cur.live,cur.image⟩
  have z : t.flags.zf = (v == 0#8) := by
    exact (by decide +kernel : ∀ v : BitVec 8,
      ((((v.setWidth 64 &&& 4294967295#64) &&& 4294967295#64) == 0#64) = (v == 0#8))) v
  have path := ct.selectAt (yes := 77) (no := 69) entry 2 .ne 34 _ rfl (congrArg Bool.not z) rfl rfl valid
  exact ⟨(cur.instruction entry effect obs).append path.1,path.2⟩

def needMoreNext (a b : Address) : Site := if decide (a.toNat < b.toNat) then 87 else 82

def needMoreState (base a b : Address) (s : Cpu) :=
  {s with
    flags := Flags.sub .d (Value.trunc .d a) (Value.trunc .d b) s.flags
    rip := sitePC base (needMoreNext a b)}

private theorem small (v : Address) (h : v.toNat < 2^32) : Value.trunc .d v = v := by
  have part := Discv5.IPLAN.X86_64.low32 v
  apply BitVec.eq_of_toNat_eq
  rw [part,BitVec.zeroExtend,BitVec.truncate,BitVec.toNat_setWidth,BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt v.isLt]

theorem needMore_run {initial s : Cpu} {a b : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 80 s) (left : s.regs.rcx = a) (right : s.regs.rax = b)
    (a32 : a.toNat < 2^32) (b32 : b.toNat < 2^32)
    (valid : canonical (sitePC initial.rip 87) = true) :
    Replay initial.rip (continuation initial) s [event initial.rip 80,event initial.rip 81]
      (needMoreState initial.rip a b s) ∧ Cursor initial (needMoreNext a b) (needMoreState initial.rip a b s) := by
  let t := (needMoreState initial.rip a b s).setRip (sitePC initial.rip 81)
  have op : instructionAt 80 = ⟨.bin .cmp .d (.reg .rcx) (.reg .rax),2⟩ := rfl
  have effect : step (instructionAt 80) s = t := by
    rw [op,step_cmp_reg_reg .d .rcx .rax cur.live,cur.pc,site_add _ 80 81 _ rfl]
    simp [t,needMoreState,Cpu.setRip,Cpu.getReg,Regs.get,left,right]
  have obs : observe s (instructionAt 80) = event initial.rip 80 :=
    congrArg (fun p => (⟨p,2,none,none⟩ : Access)) cur.pc
  have ct : Cursor initial 81 t := ⟨rfl,cur.live,cur.image⟩
  have test : Cc.b.eval t.flags = decide (a.toNat < b.toNat) := by
    change (Flags.sub .d (Value.trunc .d a) (Value.trunc .d b) s.flags).cf = _
    simp [Flags.sub,Flags.subCF,Value.uval,small a a32,small b b32]
  have path := ct.selectAt (yes := 87) (no := 82) entry 2 .b 18 _ rfl test rfl rfl valid
  exact ⟨(cur.instruction entry effect obs).append path.1,path.2⟩

def retainBefore (base flag : Address) (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q flag 0 s.flags, rip := sitePC base 45}

def retainState (base flag : Address) (s : Cpu) :=
  movePC (retainBefore base flag s) .r14
    (if !(flag == 0#64) then s.regs.rax else s.regs.r14) (sitePC base 46)

theorem retain_run {initial s : Cpu} {q flag : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 44 s) (pos : s.regs.rax = q) (data : s.mem.readSize .q (q+32) = flag) :
    Replay initial.rip (continuation initial) s [readEvent initial.rip 44 (q+32) 8,event initial.rip 45]
      (retainState initial.rip flag s) ∧ Cursor initial 46 (retainState initial.rip flag s) := by
  let w := retainBefore initial.rip flag s
  have code : instructionAt 44 = ⟨.bin .cmp .q (.mem (relative .rax 32)) (.imm 0),5⟩ := rfl
  have addr : s.regs.get .rax = q := pos
  have cmp : step (instructionAt 44) s = w := by
    rw [code,step_cmp_mem_imm .q _ 0 cur.live rfl,relative_addr,addr,data,cur.pc,site_add _ 44 45 _ rfl]
    rfl
  have read : observe s (instructionAt 44) = readEvent initial.rip 44 (q+32) 8 := by
    unfold readEvent
    rw [code]
    simp only [observe,Discv5.NodeAdd.X86_64.observe,relative_addr,addr,cur.pc,Size.bytes]
  have first := cur.instruction entry cmp read
  have cw : Cursor initial 45 w := ⟨rfl,cur.live,cur.image⟩
  have pick : (!w.flags.zf) = (!(flag == 0#64)) := congrArg Bool.not (sub_zf flag 0 s.flags)
  have op : instructionAt 45 = ⟨.cmov .ne .q .r14 (.reg .rax),4⟩ := rfl
  have effect : step (instructionAt 45) w = retainState initial.rip flag s := by
    rw [op]
    simp only [step,Cpu.stopped,cw.live,Op.lockIllegal,Op.anyLocked,Op.lockable,
      Operand.locked,Bool.false_and,Bool.not_false,reduceCtorEq,↓reduceIte]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Cc.eval, Cpu.readOperand,
      Cpu.getReg, Regs.get, Value.trunc_q]
    rw [pick,cw.pc,site_add _ 45 46 _ rfl]
    simp [Cpu.setReg,Value.writeView,Cpu.setRip,movePC,retainState,w,retainBefore]
  have obs : observe w (instructionAt 45) = event initial.rip 45 := by
    rw [op]
    exact congrArg (fun p => (⟨p,4,none,none⟩ : Access)) cw.pc
  exact ⟨first.append (cw.instruction entry effect obs),rfl,cur.live,cur.image⟩

def capBefore (base a b : Address) (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q a b s.flags, rip := sitePC base 72}

def capState (base a b : Address) (s : Cpu) :=
  movePC (capBefore base a b s) .rax
    (if decide (b.toNat ≤ a.toNat) then s.regs.rcx else s.regs.rax) (sitePC base 73)

theorem cap_run {initial s : Cpu} {a b : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 71 s) (left : s.regs.rax = a) (right : s.regs.rcx = b) :
    Replay initial.rip (continuation initial) s [event initial.rip 71,event initial.rip 72]
      (capState initial.rip a b s) ∧ Cursor initial 73 (capState initial.rip a b s) := by
  let w := capBefore initial.rip a b s
  have code : instructionAt 71 = ⟨.bin .cmp .q (.reg .rax) (.reg .rcx),3⟩ := rfl
  have cmp : step (instructionAt 71) s = w := by
    rw [code,step_cmp_reg_reg .q .rax .rcx cur.live,cur.pc,site_add _ 71 72 _ rfl]
    simp [w,capBefore,Cpu.getReg,Regs.get,left,right,Value.trunc_q]
  have tested : observe s (instructionAt 71) = event initial.rip 71 :=
    congrArg (fun p => (⟨p,3,none,none⟩ : Access)) cur.pc
  have first := cur.instruction entry cmp tested
  have cw : Cursor initial 72 w := ⟨rfl,cur.live,cur.image⟩
  have pick : (!w.flags.cf) = decide (b.toNat ≤ a.toNat) := by
    change (!(Flags.sub .q a b s.flags).cf) = _
    simp [Flags.sub,Flags.subCF,Value.uval,Value.trunc_q]
    by_cases h : a.toNat < b.toNat
    · simp [h,Nat.not_le_of_gt h]
    · simp [h,Nat.le_of_not_gt h]
  have op : instructionAt 72 = ⟨.cmov .ae .q .rax (.reg .rcx),4⟩ := rfl
  have effect : step (instructionAt 72) w = capState initial.rip a b s := by
    rw [op]
    simp only [step,Cpu.stopped,cw.live,Op.lockIllegal,Op.anyLocked,Op.lockable,
      Operand.locked,Bool.false_and,Bool.not_false,reduceCtorEq,↓reduceIte]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Cc.eval, Cpu.readOperand,
      Cpu.getReg, Regs.get, Value.trunc_q]
    rw [pick,cw.pc,site_add _ 72 73 _ rfl]
    simp [Cpu.setReg,Value.writeView,Cpu.setRip,movePC,capState,w,capBefore]
  have obs : observe w (instructionAt 72) = event initial.rip 72 := by
    rw [op]
    exact congrArg (fun p => (⟨p,4,none,none⟩ : Access)) cw.pc
  exact ⟨first.append (cw.instruction entry effect obs),rfl,cur.live,cur.image⟩

def floorOneBefore (base : Address) (s : Cpu) : Cpu :=
  testRax s (sitePC base 75)

def floorOneState (base a : Address) (s : Cpu) :=
  movePC (floorOneBefore base s) .rax
    (if (a == 0#64) then s.regs.rcx else s.regs.rax) (sitePC base 76)

theorem floorOne_run {initial s : Cpu} {a : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 74 s) (arg : s.regs.rax = a) :
    Replay initial.rip (continuation initial) s [event initial.rip 74,event initial.rip 75]
      (floorOneState initial.rip a s) ∧ Cursor initial 76 (floorOneState initial.rip a s) := by
  let w := floorOneBefore initial.rip s
  obtain ⟨first,ct,z⟩ := cur.testAt (j := 75) entry rfl rfl
  have cw : Cursor initial 75 w := ct
  have pick : w.flags.zf = (a == 0#64) := by rw [← arg]; exact z
  have op : instructionAt 75 = ⟨.cmov .e .q .rax (.reg .rcx),4⟩ := rfl
  have effect : step (instructionAt 75) w = floorOneState initial.rip a s := by
    rw [op]
    simp only [step,Cpu.stopped,cw.live,Op.lockIllegal,Op.anyLocked,Op.lockable,
      Operand.locked,Bool.false_and,Bool.not_false,reduceCtorEq,↓reduceIte]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Cc.eval, Cpu.readOperand,
      Cpu.getReg, Regs.get, Value.trunc_q]
    rw [pick,cw.pc,site_add _ 75 76 _ rfl]
    simp [Cpu.setReg,Value.writeView,Cpu.setRip,movePC,floorOneState,w,floorOneBefore,testRax]
  have obs : observe w (instructionAt 75) = event initial.rip 75 := by
    rw [op]
    exact congrArg (fun p => (⟨p,4,none,none⟩ : Access)) cw.pc
  exact ⟨first.append (cw.instruction entry effect obs),rfl,cur.live,cur.image⟩

end Discv5.OnNodes.X86_64
