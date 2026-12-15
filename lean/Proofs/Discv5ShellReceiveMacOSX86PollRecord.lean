import Proofs.Discv5ShellReceiveMacOSX86PollSetup

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress spillRegister continuation)
open Discv5.ShellReceive.X86_64.Linux (popInstruction popState)
open Discv5.Action.X86_64 (Access)

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

open Discv5.Bucket.X86_64 (readN_bit writeN_outside)

theorem read_dword_same {m n : Mem} {p : Val}
    (same : ∀ i < 4, n.read (p + BitVec.ofNat 64 i) = m.read (p + BitVec.ofNat 64 i)) :
    n.readSize .d p = m.readSize .d p := by
  change n.readN p 4 = m.readN p 4
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases small : i < 32
  · have split : 8 * (i/8) + i%8 = i := by omega
    rw [← split, readN_bit _ _ 4 _ _ (by omega) (by omega) (by omega),
      readN_bit _ _ 4 _ _ (by omega) (by omega) (by omega), same _ (by omega)]
  · rw [Discv5.ShellEndpoint.X86_64.readN_high _ _ _ _ (by omega),
      Discv5.ShellEndpoint.X86_64.readN_high _ _ _ _ (by omega)]

def lowDword (x : Val) : Val := (x.truncate 32).zeroExtend 64

theorem read_dword (m : Mem) (p : Val) : m.readSize .d p = lowDword (m.readSize .q p) := by
  change m.readN p 4 = ((m.readN p 8).setWidth 32).setWidth 64
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
  by_cases small : i < 32
  · simp only [small, hi, decide_true, Bool.true_and]
    have split : 8 * (i/8) + i%8 = i := by omega
    rw [← split, readN_bit _ _ 4 _ _ (by omega) (by omega) (by omega),
      readN_bit _ _ 8 _ _ (by omega) (by omega) (by omega)]
  · rw [Discv5.ShellEndpoint.X86_64.readN_high _ _ _ _ (by omega)]
    simp [small]

theorem mask_low (v : Val) : Value.trunc .d (lowDword v) = lowDword v := by
  change (v.setWidth 32).setWidth 64 &&& 0xffffffff#64 = (v.setWidth 32).setWidth 64
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
  by_cases h : i < 32
  · have mask : (0xffffffff#64).getLsbD i = true := by
      have all : ∀ j : Fin 32, (0xffffffff#64).getLsbD j.val = true := by decide +kernel
      exact all ⟨i,h⟩
    rw [mask, Bool.and_true]
  · simp [h]

def socketWord (s : Cpu) : Val := lowDword (s.mem.readSize .q s.regs.rdi)

def SingleRecord (s : Cpu) (sp : Val) (m : Mem) : Prop :=
  m.readSize .d (sp + 152) = socketWord s ∧ m.readSize .d (sp + 156) = 1

theorem poll_record {s u : Cpu} {exports : String → Val} (initial : Context s exports u) :
    SingleRecord s u.regs.rsp (singlePollCall u).mem := by
  have fd : Value.trunc .d (pollLoaded u).regs.rax = socketWord s := by
    change Value.trunc .d (Value.trunc .d (u.mem.readSize .d u.regs.rbx)) = _
    rw [read_dword, initial.descriptor, mask_low, mask_low]
    rfl
  let p := u.regs.rsp
  let m := u.mem.writeSize .d (p + 152) (socketWord s)
  have stored : (singlePollCall u).mem = m.writeSize .d (p + 156) 1 := by
    change (u.mem.writeSize .d (p + 152) (Value.trunc .d (pollLoaded u).regs.rax)).writeSize
        .d (p + 156) 1 = _
    rw [fd]
  rw [stored]
  have first : m.readSize .d (p+152) = socketWord s :=
    read_errno u.mem ⟨0, p+152⟩ (UInt32.ofBitVec ((s.mem.readSize .q s.regs.rdi).truncate 32))
  refine ⟨Eq.trans (read_dword_same ?_) first, read_errno m ⟨0,p+156⟩ 1⟩
  intro i hi
  apply writeN_outside m _ _ 1 4
  intro j hj same
  change p + 152 + BitVec.ofNat 64 i = p + 156 + BitVec.ofNat 64 j at same
  rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_right_inj] at same
  have vals := congrArg BitVec.toNat same
  simp [BitVec.toNat_add] at vals
  omega

end Discv5.ShellReceive.MacOS.X86_64
