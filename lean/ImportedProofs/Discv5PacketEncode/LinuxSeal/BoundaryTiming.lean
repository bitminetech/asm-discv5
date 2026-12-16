import ImportedProofs.Discv5PacketEncode.LinuxSeal.BoundaryReplay
import Proofs.Poly1305.RISCV64BlocksTrace
import Proofs.AES128CTR.RISCV64RegisterFrame

/- Adapted from asm-crypto 0e78dcddb1b557574bd8c871eae3ee90ba2c0b91,
   Proofs/AES128GCMAE/RISCVBoundaryTiming.lean, for the PacketEncode Linux user-mode proof. -/
namespace Discv5.PacketSeal.RISCV64

open Crypto.AES128GCMAE.RISCV64 hiding Invocation Environment SamePublic Result

open Crypto.RISCV64 (Addr CPU Reg Access BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort (Machine StateAgrees SystemRegistersAgree)
open Crypto.AES128CTR.RISCV64 (Op observations observations_append run_core run_keeps_register)
open Crypto.Poly1305.RISCV64 (PublicFlow flow_fragment scalar)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.Reference (gcmRequired gcmAE)

private theorem observations_core (ops : List Crypto.Poly1305.RISCV64.Op) (s : CPU) :
    observations (ops.map Op.core) s = Crypto.Poly1305.RISCV64.observations ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih =>
    change op.accesses s :: observations (rest.map Op.core) (op.step s) =
      op.accesses s :: Crypto.Poly1305.RISCV64.observations rest (op.step s)
    rw [ih]

private theorem stack_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    PublicFlow [2#5] s t :=
  ⟨pc, fun r use => by
    have this : r = 2#5 := by simpa using use
    rwa [this]⟩

private def readCore : List Crypto.Poly1305.RISCV64.Op :=
  [scalar (.add 9 0 10) 2, scalar (.add 18 0 11) 2, scalar (.add 19 0 12) 2, scalar (.add 20 0 13) 2,
   scalar (.add 21 0 14) 2, scalar (.addi 10 0 1) 2, scalar (.load .double 22 19 16) 4,
   scalar (.load .double 5 21 0) 4, scalar (.addi 6 0 40) 4]

private theorem entered_reg (s : CPU) (r : Reg) (other : r ≠ 2#5) :
    (wrapperEnter s).reg r = s.reg r := by
  obtain ⟨regs, _, _⟩ := wrapper_enter_effect s
  unfold CPU.reg
  rw [show (wrapperEnter s).regs = _ from regs]
  change (s.put 2#5 (wrapperStack s)).reg r = s.reg r
  rw [Crypto.RISCV64.reg_put, if_neg other]
  split
  · rename_i zero
    rw [zero, Crypto.RISCV64.reg_zero]
  · rfl

set_option maxRecDepth 11000 in
theorem guard_public {base : Addr} (a b : Invocation base) (same : SamePublic a b) :
    guardEvents a.cpu = guardEvents b.cpu := by
  have sp := same.registers 2#5 (by decide)
  have atEnter := a.pc.trans b.pc.symm
  have enter := (flow_fragment (ops := wrapperEnterCode) (after := []) (by decide +kernel) (stack_public atEnter sp)).1
  have readFlow : PublicFlow [0#5, 12#5, 14#5] (wrapperEnter a.cpu) (wrapperEnter b.cpu) := by
    obtain ⟨_, _, posA⟩ := wrapper_enter_effect a.cpu
    obtain ⟨_, _, posB⟩ := wrapper_enter_effect b.cpu
    refine ⟨by exact posA.trans ((congrArg (· + 56#64) atEnter).trans posB.symm), ?_⟩
    intro r use
    simp only [List.mem_cons, List.not_mem_nil, or_false] at use
    have different : r ≠ 2#5 := by rcases use with rfl | rfl | rfl <;> decide
    rw [entered_reg _ _ different, entered_reg _ _ different]
    rcases use with rfl | rfl | rfl
    · exact rfl
    · exact same.registers _ (by decide)
    · exact same.registers _ (by decide)
  have read := (flow_fragment (ops := readCore) (after := []) (by decide +kernel) readFlow).1
  have posA := (wrapper_read_effect base a.cpu a.pc (wrapper_header_read a)).2.2.2
  have posB := (wrapper_read_effect base b.cpu b.pc (wrapper_header_read b)).2.2.2
  have capacity : observations [checkCapacity] (wrapperRead a.cpu) = observations [checkCapacity] (wrapperRead b.cpu) := by
    change [[Access.fetch (wrapperRead a.cpu).pc 4]] = [[Access.fetch (wrapperRead b.cpu).pc 4]]
    rw [posA, posB]
  have latter : observations finalGuard (postCapacity a.cpu) = observations finalGuard (postCapacity b.cpu) := by
    change [[Access.fetch (postCapacity a.cpu).pc 4], [Access.fetch ((postCapacity a.cpu).pc + 4#64) 4]] =
      [[Access.fetch (postCapacity b.cpu).pc 4], [Access.fetch ((postCapacity b.cpu).pc + 4#64) 4]]
    rw [capacity_position a, capacity_position b, same.capacity]
  unfold guardEvents entryCode
  simp only [observations_append, run_core,
    observations_core, enter, capacity, latter, same.capacity]
  rw [show wrapperReadCode = readCore.map Op.core from rfl, observations_core, observations_core]
  have direct : Crypto.Poly1305.RISCV64.observations readCore (Crypto.Poly1305.RISCV64.execute wrapperEnterCode a.cpu) =
      Crypto.Poly1305.RISCV64.observations readCore (Crypto.Poly1305.RISCV64.execute wrapperEnterCode b.cpu) := read
  rw [direct]

set_option maxRecDepth 11000 in
theorem return_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    observations returnCode s = observations returnCode t := by
  let front := wrapperLeaveCode.dropLast
  let last := scalar .ret 2
  have code : wrapperLeaveCode = front ++ [last] := by decide +kernel
  have trace := flow_fragment (ops := front) (after := []) (by decide +kernel) (stack_public pc sp)
  have ret (u : CPU) : Crypto.Poly1305.RISCV64.observations [last] u = [[Access.fetch u.pc 2]] := rfl
  rw [returnCode, observations_core, observations_core, code, Crypto.Poly1305.RISCV64.observations_append,
    Crypto.Poly1305.RISCV64.observations_append, trace.1, ret, ret, trace.2.pc]

end Discv5.PacketSeal.RISCV64
