import ImportedProofs.Discv5MessageDecrypt.RISCV64.OpenRestore
import Proofs.AES128GCMAD.RISCVCompletion

namespace Discv5.MessageDecrypt.RISCV64.Open

open Crypto.AES128GCMAD.RISCV64 (callStack workingRegion outputBuffer returnCode)
open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.AES128CTR.RISCV64 (CtrXorSchedule runDecoded observations executeCtrXor ctrXorEvents encrypt4Budget)
open Crypto.AES128GCMAE.RISCV64 (wrapperPC wrapperStack wrapperSavedMemory wrapperOutputCapacity wrapperReturn WrapperReturnResult)
open Crypto.HMACSHA256 (EncodedByteList regionSlice_subset regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Reference (ByteList aes128Expand gcmAD_accept gcmAD_wrongTag)

structure Completion {base : Addr} (call : Invocation base) (out : CPU) : Prop where
  returned : out.pc = call.cpu.reg 1#5
  stack : out.reg 2#5 = call.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = call.cpu.reg (frameSlot i.val).register
  status : out.reg 10#5 = BitVec.ofNat 64 call.reference.1
  output : ∀ value : ByteList, call.reference.2 = some value →
    value.WellFormed ∧ value.size ≤ call.outputExtent ∧ EncodedByteList out.mem (outputBuffer call.cpu call.outputExtent).base value
  frame : ∀ p, ¬(callStack call.cpu).Contains p → ¬call.written.Contains p → out.mem.cells p = call.cpu.mem.cells p

private theorem untouched_frame {base : Addr} (call : Invocation base) (p : Addr) (outside : ¬(callStack call.cpu).Contains p) :
    (wrapperSavedMemory call.cpu).cells p = call.cpu.mem.cells p :=
  writeWords_outside _ _ _ _ _ (outside_saved call p outside)

private theorem outside_working {base : Addr} (call : Invocation base) (p : Addr)
    (outside : ¬(callStack call.cpu).Contains p) : ¬(workingRegion call.cpu).Contains p := by
  intro inside
  exact outside ((stack_slot call 0 1488 (by decide)).2 p inside)

theorem complete_rejection {base : Addr} (call : Invocation base) {s : CPU} {events : List (List Access)} {status : Nat}
    (path : OpenSerial base call.cpu events s) (pc : s.pc = wrapperPC base 0x278) (stack : s.reg 2#5 = wrapperStack call.cpu)
    (word : s.reg 10#5 = BitVec.ofNat 64 status) (rejected : call.reference = (status, none))
    (preserved : ∀ p, ¬(workingRegion call.cpu).Contains p → s.mem.cells p = (wrapperSavedMemory call.cpu).cells p) :
    OpenSerial base call.cpu (events ++ observations returnCode s) (wrapperReturn s) ∧ Completion call (wrapperReturn s) := by
  obtain ⟨back, result⟩ := restore_native call path pc stack (fun i j => preserved _ (saved_byte_location call i j).2)
  refine ⟨path.append back, ⟨result.link, result.stack, result.registers, ?_, ?_, ?_⟩⟩
  · rw [rejected, result.status, word]
  · intro value encoded
    rw [rejected] at encoded
    cases encoded
  · intro p outside _
    rw [result.memory]
    exact (preserved p (outside_working call p outside)).trans (untouched_frame call p outside)

end Discv5.MessageDecrypt.RISCV64.Open
