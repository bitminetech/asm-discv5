import ImportedProofs.Secp256k1Verify.X86_64.ScalarGrants
import Proofs.Poly1305.X86BlocksAccess

namespace Discv5.Imported.Secp256k1Verify.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (DataGrants DataPermitted dataEvents data_grants_of_events
  localAccesses move_effect loadWord load_word_effect)
open Crypto.P256.PointLoad.X86_64 (compareModulus compareWord copy_input copyInput)
open Crypto.P256.ModAdd.X86_64 (step_sub_operand step_sbb_operand)

set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

def boundReads (p : Val) : List DataAccess :=
  [0, 8, 16, 24].map fun off => ⟨false, p + off, 8⟩

set_option linter.unusedSimpArgs false in
theorem order_reads (s : Cpu) (live : s.ms = none) :
    dataEvents compareModulus s = some (boundReads (s.regs.get .r15)) := by
  simp (config := {decide := true}) [compareModulus, compareWord, dataEvents, localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    copy_input, copyInput, step_sub_operand, step_sbb_operand, Cpu.setRip, Cpu.setReg, Cpu.setFlags,
    Cpu.getReg, fromReg, Ea.addr, Ea.offset, live, Regs.get_set_same, Regs.get_set_ne, boundReads]

private theorem bound_load_access (s : Cpu) (off : Val) (width : Nat) :
    localAccesses s (loadWord .rax .rdx off width) = some [⟨false, s.regs.get .rdx + off, 8⟩] := by
  simp [localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, loadWord, fromReg, Ea.addr, Ea.offset]

private theorem compare_access (s : Cpu) (carried : Bool) (r : GPR) :
    localAccesses s ⟨.bin (if carried then .sbb else .sub) .q (.reg .rax) (.reg r), 3⟩ = some [] := by
  cases carried <;> rfl

set_option linter.unusedSimpArgs false in
theorem half_order_reads (s : Cpu) (live : s.ms = none) :
    dataEvents compareSBound s = some (boundReads (s.regs.get .rdx)) := by
  simp (config := {decide := true, failIfUnchanged := false}) only
    [compareSBound, compareSWord, List.cons_append, List.nil_append, dataEvents,
     bound_load_access, compare_access, Option.bind_some, Option.map_some, load_word_effect,
     Bool.false_eq_true, Bool.true_eq, if_false, if_true, step_sub_operand, step_sbb_operand,
     Cpu.setRip, Cpu.setReg, Cpu.setFlags, Cpu.getReg, live, Regs.get_set_same, Regs.get_set_ne,
     List.map_cons, List.map_nil, boundReads]
  rfl

theorem order_data {a : Authority} {s : Cpu} (live : s.ms = none)
    (allowed : ∀ d ∈ boundReads (s.regs.get .r15), DataPermitted a d) :
    DataGrants a compareModulus s := data_grants_of_events (order_reads s live) allowed

theorem half_order_data {a : Authority} {s : Cpu} (live : s.ms = none)
    (allowed : ∀ d ∈ boundReads (s.regs.get .rdx), DataPermitted a d) :
    DataGrants a compareSBound s := data_grants_of_events (half_order_reads s live) allowed

end Discv5.Imported.Secp256k1Verify.X86_64
