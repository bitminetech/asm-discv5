import ImportedProofs.Secp256k1Sign.RecordBranchX86_64

namespace Discv5.RecordBuild.X86_64
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView byteView_read64)

set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

structure Stable (s t : Cpu) : Prop where
  live : t.ms = none
  stack : t.regs.rsp = s.regs.rsp
  stateReg : t.regs.rbx = s.regs.rbx
  cursor : t.regs.rax = s.regs.rax
  direction : t.flags.df = s.flags.df
  memory : t.mem = s.mem

variable {s : Cpu} {base state : Val} {x : Input} {sk : Vector UInt8 32} {i : Nat}

theorem index_effect (live : s.ms = none) :
    let t := step initIndex s
    Stable s t ∧ t.rip = s.rip + 3 ∧ t.regs.r12 = 0 := by
  rw [initIndex,step_xor_reg_reg .d .r12 .r12 live]
  refine ⟨⟨live,rfl,rfl,rfl,rfl,rfl⟩,rfl,?_⟩
  simp [Regs.set,Value.writeView,Value.trunc,Cpu.getReg]

def tested (s : Cpu) : Cpu :=
  { s with
    flags := Flags.sub .q s.regs.r12 (s.mem.readSize .q (s.regs.rbx + 496)) s.flags
    rip := s.rip + 7}

theorem compare_effect (live : s.ms = none) :
    step compareCount s = tested s := by
  have mask (x : Val) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  simp [compareCount,step,Cpu.stopped,live,Cpu.readOperand,Cpu.getReg,Value.trunc,Size.mask,mask,
    Ea.addr,Ea.offset,Regs.get,tested,Cpu.setFlags,Cpu.setRip,Cpu.readMem,wellFormed2,
    Operand.locked,Operand.isMem]

theorem gate_effect (live : s.ms = none) (pc : s.rip = base + 35)
    (target : canonical (base + 95) = true)
    (table : StateInput (byteView s.mem) state x sk) (ptr : s.regs.rbx = state)
    (index : s.regs.r12 = BitVec.ofNat 64 i) (bound : i ≤ x.entries.length) :
    let t := execute gate s
    Stable s t ∧ t.regs.r12 = s.regs.r12 ∧
      t.rip = base + (if i = x.entries.length then 95 else 44) := by
  have count : ((byteView s.mem).read64 (state + 496#64)).toNat = x.entries.length := table.count
  have small : x.entries.length ≤ 16 := table.valid.1
  have cmp : Cc.ae.eval (tested s).flags = decide (i = x.entries.length) := by
    have mask (x : Val) : x &&& 0xffffffffffffffff#64 = x := BitVec.and_allOnes
    change (!(Flags.sub .q s.regs.r12 (s.mem.readSize .q (s.regs.rbx + 496)) s.flags).cf) = _
    apply Bool.eq_iff_iff.mpr
    simp [Flags.sub,Flags.subCF,Value.uval,Value.trunc,Size.mask,mask,index,BitVec.toNat_ofNat,
      ptr,byteView_read64,count]
    omega
  have dest : (tested s).rip + 2#64 + 51 = base + 95 := by
    simp [tested,pc,BitVec.add_assoc]
  simp only [gate,execute,List.foldl_cons,List.foldl_nil]
  rw [compare_effect live,step_jcc .ae 51 (by exact live) (fun _ => dest.symm ▸ target),cmp]
  by_cases last : i = x.entries.length
  · rw [decide_eq_true last]
    exact ⟨⟨live,rfl,rfl,rfl,rfl,rfl⟩,rfl,by rw [if_pos last];exact dest⟩
  · rw [decide_eq_false last]
    refine ⟨⟨live,rfl,rfl,rfl,rfl,rfl⟩,rfl,?_⟩
    change s.rip + 7 + 2 = _
    simp [pc,last,BitVec.add_assoc]

theorem advance_effect (live : s.ms = none) (pc : s.rip = base + 90)
    (target : canonical (base + 35) = true) (index : s.regs.r12 = BitVec.ofNat 64 i) :
    let t := execute advance s
    Stable s t ∧ t.rip = base + 35 ∧ t.regs.r12 = BitVec.ofNat 64 (i+1) := by
  have dest : s.rip + 3#64 + 2#64 + (-60) = base + 35 := by
    rw [pc];bv_omega
  simp only [advance,execute,List.foldl_cons,List.foldl_nil]
  rw [step_inc_reg .q .r12 live,step_jmp_rel (-60) (by exact live) (by exact dest.symm ▸ target)]
  refine ⟨⟨live,rfl,rfl,rfl,rfl,rfl⟩,dest,?_⟩
  simp [Regs.set,Regs.get,Flags.addResult,Cpu.getReg,Value.writeView_q,Value.trunc,Size.mask,
    index,BitVec.ofNat_add,show ∀ x : Val, x &&& 0xffffffffffffffff#64 = x from fun _ => BitVec.and_allOnes]

theorem locate_effect (live : s.ms = none) (pc : s.rip = base + 44)
    (ptr : s.regs.rbx = state) (index : s.regs.r12 = BitVec.ofNat 64 i) (small : i < 16) :
    let t := execute locate s
    Stable s t ∧ t.rip = base + 56 ∧ t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = location state i := by
  simp only [locate,execute,List.foldl_cons,List.foldl_nil]
  rw [step_imulr .q .rcx (.reg .r12) (some 96) live (by decide) rfl,
    step_lea .q .r13 _ (by exact live) rfl]
  refine ⟨⟨live,rfl,rfl,rfl,rfl,rfl⟩,?_,rfl,?_⟩
  · change s.rip + 4 + 8 = _
    simp [pc,BitVec.add_assoc]
  · simp only [Cpu.readOperand,Cpu.getReg,Regs.get,Value.trunc,
      show Size.mask .q = BitVec.allOnes 64 from rfl,Bool.false_eq_true,if_false,
      BitVec.and_allOnes,Value.writeView_q,Ea.offset,Regs.set,ptr,index]
    simp [Scale.toVal,show (96 : Val) = 96#64 from rfl,product i small,location,slot,
      EntrySet.slotSize,EntrySet.entriesOffset,BitVec.ofNat_add,BitVec.add_assoc,BitVec.add_comm]

end Discv5.RecordBuild.X86_64
