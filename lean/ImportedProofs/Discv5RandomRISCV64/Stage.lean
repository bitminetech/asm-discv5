import ImportedProofs.Discv5RandomRISCV64.Message
import ImportedProofs.Discv5RandomRISCV64.VirtualCall
import ImportedProofs.Discv5ReseedRISCV64.ObservedSHA

namespace Discv5.Random.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (keyOps reg_key)

set_option maxRecDepth 1000000
set_option maxHeartbeats 9000000

set_option linter.unusedSimpArgs false in
theorem sha_arguments_preserve (s : CPU) (r : Reg)
    (nz : r ≠ 0) (notIn : r ≠ 10) (notOut : r ≠ 11) :
    (run shaArgumentOps s).reg r = s.reg r := by
  change r ≠ 0#5 at nz
  change r ≠ 10#5 at notIn
  change r ≠ 11#5 at notOut
  simp (config := {decide := true}) [shaArgumentOps,run,Instruction.step,reg_put,reg_advance,
    if_neg nz,if_neg notIn,if_neg notOut]

theorem staged_preserves (linked : LinkedImage) (s : CPU) (r : Reg) (nz : r ≠ 0)
    (notScratch : r ≠ 5) (notIn : r ≠ 10) (notOut : r ≠ 11) :
    (staged linked s).reg r = s.reg r := by
  unfold staged
  rw [prepare_instructions,Discv5.Reseed.RISCV64.run_append,
    sha_arguments_preserve _ r nz notIn notOut,
    Discv5.Reseed.RISCV64.run_append,counter_registers _ r nz notScratch,
    Discv5.Reseed.RISCV64.run_append,reg_key _ r nz notScratch]
  exact header_registers s r nz notScratch

theorem staged_arguments (linked : LinkedImage) (s : CPU) :
    (staged linked s).reg 10 = s.reg 2 + 112#64 ∧
    (staged linked s).reg 11 = s.reg 2 + 176#64 := by
  unfold staged
  rw [prepare_instructions,Discv5.Reseed.RISCV64.run_append]
  let before := run (headerOps ++ keyOps ++ counterOps) s
  have sp : before.reg 2 = s.reg 2 := by
    unfold before
    rw [Discv5.Reseed.RISCV64.run_append,counter_registers _ 2 (by decide) (by decide),
      Discv5.Reseed.RISCV64.run_append,reg_key _ 2 (by decide) (by decide)]
    exact header_registers s 2 (by decide) (by decide)
  have args := sha_arguments before
  exact ⟨args.1.trans (congrArg (· + 112#64) sp),args.2.1.trans (congrArg (· + 176#64) sp)⟩

theorem native_prepare {linked : LinkedImage} {base : Addr} {s : CPU}
    (accesses : ∀ a ∈ prepareAccesses s, a.permitted s.mem = true)
    (fit : base.toNat + 156 ≤ 2^64) (alignment : base.toNat % 4 = 0)
    (pc : s.pc = base + 38#64) (loaded : WrapperLoaded linked base s.mem)
    (executable : s.mem.canExec base 156 = true) :
    LogicalLocalPath linked base s (prepareBlock linked) (staged linked s) ∧
      (staged linked s).pc = base + 94#64 := by
  have linear := (linear_spans linked).2.1
  have permitted : ∀ a ∈ Discv5.Reseed.RISCV64.dataTrace
      ((prepareBlock linked).filterMap projectedInstruction) s, a.permitted s.mem = true := by
    rw [prepare_accesses]
    exact accesses
  exact (LinearMemory.of_trace linear loaded executable permitted).replay linear
    (fun site h => List.mem_of_mem_drop (List.mem_of_mem_take h)) fit alignment pc

/-- The 64-byte ByteList and 32-byte digest occupy adjacent regions of the
caller's frame. The SHA-256 callee uses its own 480-byte frame below it. -/
structure SHAAdmission (base : Addr) (s : CPU) : Prop where
  messageAligned : (s.reg 10).toNat % 8 = 0
  digestAligned : (s.reg 11).toNat % 8 = 0
  stackAligned : (s.reg 2).toNat % 16 = 0
  stackAvailable : 480 ≤ (s.reg 2).toNat
  returnAligned : (s.reg 1).toNat % 2 = 0
  inputValid : (callerInput s 64).Valid
  outputValid : (callerOutput s).Valid
  stackValid : (callerStack s).Valid
  imageValid : (callerImage base).Valid
  outputInput : (callerOutput s).Disjoint (callerInput s 64)
  outputStack : (callerOutput s).Disjoint (callerStack s)
  outputImage : (callerOutput s).Disjoint (callerImage base)
  stackInput : (callerStack s).Disjoint (callerInput s 64)
  stackImage : (callerStack s).Disjoint (callerImage base)
  inputRead : ∀ p, (callerInput s 64).Contains p → s.mem.canRead p 1 = true
  stackRead : ∀ p, (callerStack s).Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, (callerStack s).Contains p → s.mem.canWrite p 1 = true
  outputWrite : ∀ p, (callerOutput s).Contains p → s.mem.canWrite p 1 = true
  pc : s.pc = base
  loaded : ImageLoaded base s.mem
  imageAligned : base.toNat % 8 = 0
  imageRead : s.mem.canRead base Crypto.RISCV64.image.size = true
  textExecute : s.mem.canExec base codeEnd = true
  imageReadOnly : ImageReadOnly base s.mem
  fetchTail : s.mem.canExec (base + BitVec.ofNat 64 codeEnd) 2 = true

attribute [local irreducible] staged

set_option maxHeartbeats 600000

def shaEntered (linked : LinkedImage) (s : CPU) : CPU := enteredState linked .sha (staged linked s)

theorem sha_input (linked : LinkedImage) (s : CPU) :
    (shaEntered linked s).reg 10 = s.reg 2 + 112#64 := by
  change ((staged linked s).put 1 (resumePC linked .sha)).reg 10 = _
  exact (reg_put _ _ _ _).trans (staged_arguments linked s).1

theorem sha_output (linked : LinkedImage) (s : CPU) :
    (shaEntered linked s).reg 11 = s.reg 2 + 176#64 := by
  change ((staged linked s).put 1 (resumePC linked .sha)).reg 11 = _
  exact (reg_put _ _ _ _).trans (staged_arguments linked s).2

theorem sha_admitted (linked : LinkedImage) (s : CPU) (apart : scratchApart s)
    (admit : SHAAdmission (shaAddress linked) (shaEntered linked s)) :
    CallerEntry (shaAddress linked) (shaEntered linked s) (message s) 64 := by
  refine { admit with
    layout := message_layout s
    size64 := by show 64 < 2^64; decide
    accessible := by show 64 ≤ 64; decide
    length := by rw [message_size]; decide
    sizeValue := ?_
    offsetValue := ?_
    countValue := ?_
    bytes := ?_ }
  · rw [sha_input]
    exact payload_slot linked s apart 112 (by decide +kernel)
  · rw [sha_input,BitVec.add_assoc]
    exact payload_slot linked s apart 120 (by decide +kernel)
  · rw [sha_input,BitVec.add_assoc,message_size]
    exact payload_slot linked s apart 128 (by decide +kernel)
  · intro i
    rw [sha_input,BitVec.add_assoc]
    have bound : i.val < 40 := by simpa only [message_size] using i.isLt
    change (staged linked s).mem.read8 (s.reg 2 + (BitVec.ofNat 64 112 +
      BitVec.ofNat 64 (24 + i.val))) = _
    rw [← BitVec.ofNat_add,← Nat.add_assoc]
    exact staged_message linked s apart ⟨i.val,bound⟩

end Discv5.Random.RISCV64
