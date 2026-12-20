import ImportedProofs.Secp256k1Sign.RecordBranchRISCV64

namespace Discv5.RecordBuild.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort

set_option maxRecDepth 40000
set_option maxHeartbeats 2200000

structure Stable (s t : CPU) : Prop where
  stack : t.reg 2 = s.reg 2
  stateReg : t.reg 9 = s.reg 9
  cursor : t.reg 10 = s.reg 10
  memory : t.mem = s.mem

private theorem std_step (i : Instruction) (s : CPU) : (ordinary i).step s = i.step s := rfl

private theorem scale_step (s : CPU) : scale.step s =
    (s.advance 4).put 5 (BitVec.ofNat 64 ((s.reg 19).toNat * (s.reg 5).toNat)) := rfl

variable {l : LinkLayout} {s : CPU} {state : Addr} {x : Input} {sk : Vector UInt8 32} {i : Nat}

theorem index_effect (loader : CallerCode l s) (pc : s.pc = linkedAddress l + 0x28) :
    let t := execute begins s
    LogicalLocalPath l (linkedAddress l) s (slice l 18 1) t ∧
      Stable s t ∧ t.pc = linkedAddress l + 0x2a ∧ t.reg 19 = 0 := by
  refine ⟨follow_slice loader (loop_decode l).1 ⟨pc,.inl rfl,trivial⟩,
    ?_,?_,?_⟩
  · constructor <;> simp (config := {decide := true}) [execute,begins,starter,std_step,Instruction.step]
  · change s.pc + 2 = _
    rw [pc,BitVec.add_assoc];rfl
  simp (config := {decide := true}) [execute,begins,starter,std_step,Instruction.step,CPU.reg,CPU.put,CPU.advance]

theorem gate_effect (loader : CallerCode l s) (pc : s.pc = linkedAddress l + 0x2a)
    (table : StateInput s.mem state x sk) (ptr : s.reg 9#5 = state)
    (index : s.reg 19#5 = BitVec.ofNat 64 i) (bound : i ≤ x.entries.length)
    (read : (Access.read (state + 496) .double).permitted s.mem = true) :
    let t := execute gate s
    LogicalLocalPath l (linkedAddress l) s (slice l 19 2) t ∧ Stable s t ∧
      t.reg 19 = s.reg 19 ∧ t.pc = linkedAddress l + (if i = x.entries.length then 0x5e else 0x32) := by
  have data : AccessReady s loadCount := by
    refine .inr ⟨[.read (s.reg 9#5 + 496) .double],rfl,?_⟩
    simpa only [ptr,List.mem_singleton,forall_eq] using read
  have addr : (loadCount.step s).pc = linkedAddress l + 0x2e := by
    change s.pc + 4 = _
    rw [pc,BitVec.add_assoc];rfl
  have small : x.entries.length ≤ 16 := table.valid.1
  have cmp : Branch.taken .geu ((loadCount.step s).reg 19) ((loadCount.step s).reg 5) =
      decide (i = x.entries.length) := by
    have count : (s.mem.read64 (state + 496#64)).toNat = x.entries.length := table.count
    simp (config := {decide := true}) [loadCount,std_step,Instruction.step,Width.load,
      Branch.taken,BitVec.ult,index,ptr,count]
    apply Bool.eq_iff_iff.mpr
    change (decide (i % 18446744073709551616 < x.entries.length) = true) ↔ _
    rw [decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not]
    omega
  refine ⟨follow_slice loader (loop_decode l).2.1 ⟨pc,data,addr,.inl rfl,trivial⟩,?_⟩
  let u := loadCount.step s
  change let t := if Branch.taken .geu (u.reg 19) (u.reg 5) then
      {u with pc := u.pc + 48} else u.advance 4
    Stable s t ∧ t.reg 19 = s.reg 19 ∧ t.pc = _
  have kept : Stable s u ∧ u.reg 19 = s.reg 19 := by
    constructor
    · constructor <;> simp (config := {decide := true}) [u,loadCount,std_step,Instruction.step]
    · simp (config := {decide := true}) [u,loadCount,std_step,Instruction.step]
  rw [cmp]
  by_cases last : i = x.entries.length
  · simp only [decide_eq_true last,if_true,if_pos last]
    refine ⟨⟨kept.1.stack,kept.1.stateReg,kept.1.cursor,kept.1.memory⟩,kept.2,?_⟩
    change u.pc + 48 = _
    rw [addr,BitVec.add_assoc];rfl
  · simp only [decide_eq_false last,Bool.false_eq_true,if_false,if_neg last]
    refine ⟨⟨kept.1.stack,kept.1.stateReg,kept.1.cursor,kept.1.memory⟩,kept.2,?_⟩
    change u.pc + 4 = _
    rw [addr,BitVec.add_assoc];rfl

theorem locate_effect (loader : CallerCode l s) (pc : s.pc = linkedAddress l + 0x32)
    (ptr : s.reg 9#5 = state) (index : s.reg 19#5 = BitVec.ofNat 64 i) (small : i < 16) :
    let t := execute locate s
    LogicalLocalPath l (linkedAddress l) s (slice l 21 4) t ∧ Stable s t ∧
      t.reg 19 = s.reg 19 ∧ t.pc = linkedAddress l + 0x42 ∧ t.reg 20 = location state i := by
  have ready : Follows (linkedAddress l) locate s := by
    refine ⟨pc,.inl rfl,?_,.inl rfl,?_,.inl rfl,?_,.inl rfl,trivial⟩
    · change s.pc + 4 = _
      rw [pc,BitVec.add_assoc];rfl
    · change s.pc + 4 + 4 = _
      simp [pc,BitVec.add_assoc]
    · change s.pc + 4 + 4 + 4 = _
      simp [pc,BitVec.add_assoc]
  refine ⟨follow_slice loader (loop_decode l).2.2.1 ready,?_,?_,?_,?_⟩
  · constructor <;> simp (config := {decide := true})
      [execute,locate,stride,tableAddress,current,scale_step,std_step,Instruction.step]
  · simp (config := {decide := true})
      [execute,locate,stride,tableAddress,current,scale_step,std_step,Instruction.step]
  · change s.pc + 4 + 4 + 4 + 4 = _
    simp [pc,BitVec.add_assoc]
  · have zero : s.reg 0#5 = 0 := rfl
    simp (config := {decide := true})
      [execute,locate,stride,tableAddress,current,scale_step,std_step,Instruction.step,zero,ptr,index]
    simp [location,slot,EntrySet.entriesOffset,EntrySet.slotSize,BitVec.ofNat_add,BitVec.add_assoc]
    rw [Nat.mod_eq_of_lt (by omega : i < 18446744073709551616),Nat.mul_comm i]

theorem advance_effect (loader : CallerCode l s) (pc : s.pc = linkedAddress l + 0x5a)
    (index : s.reg 19#5 = BitVec.ofNat 64 i) :
    let t := execute advance s
    LogicalLocalPath l (linkedAddress l) s (slice l 31 2) t ∧ Stable s t ∧
      t.pc = linkedAddress l + 0x2a ∧ t.reg 19 = BitVec.ofNat 64 (i+1) := by
  have ready : Follows (linkedAddress l) advance s := by
    refine ⟨pc,.inl rfl,?_,.inl rfl,trivial⟩
    change s.pc + 2 = _
    rw [pc,BitVec.add_assoc];rfl
  refine ⟨follow_slice loader (loop_decode l).2.2.2 ready,?_,?_,?_⟩
  · constructor <;> simp (config := {decide := true}) [execute,advance,increment,back,
      std_step, Instruction.step, CPU.reg,CPU.put,CPU.advance]
  · change s.pc + 2 + (-50) = _
    rw [pc];bv_omega
  · have val : s.regs[19] = BitVec.ofNat 64 i := by simpa [CPU.reg] using index
    simp (config := {decide := true}) [execute,advance,increment,back,
      std_step, Instruction.step, CPU.reg,CPU.put,CPU.advance,val,BitVec.ofNat_add]

end Discv5.RecordBuild.RISCV64
