import ImportedProofs.Discv5PacketEncode.LinuxSeal.PublicBody
import ImportedProofs.Discv5PacketEncode.LinuxSeal.Budget

/- Adapted from asm-crypto 0e78dcddb1b557574bd8c871eae3ee90ba2c0b91,
   Proofs/AES128GCMAE/RISCVAcceptedResult.lean, for the PacketEncode Linux user-mode proof. -/
namespace Discv5.PacketSeal.RISCV64

open Crypto.AES128GCMAE.RISCV64 hiding Invocation Environment SamePublic Result

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg Access BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort (Machine)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.Reference (gcmRequired gcmAE_accept)

private theorem wrapper_memory_result {base : Addr} (call : Invocation base) {s : CPU}
    (body : AcceptedBody call s) (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat)
    (p : Addr) (offStack : ¬(callStack call.cpu).Contains p) (offOutput : ¬call.written.Contains p) :
    (writeOutput call s).cells p = call.cpu.mem.cells p := by
  have offWork : ¬(workingRegion call.cpu).Contains p :=
    fun hit => offStack ((stack_slot call 0 1488 (by decide)).2 p hit)
  have offCipher : ¬(ciphertextPayload call).Contains p := fun hit =>
    offOutput (written_contains call room 24 call.plaintext.bytes.size (by decide) (by omega) p hit)
  exact (write_output_frame call s room p offOutput).trans
    ((body.frame p offWork offCipher).trans (writeWords_outside _ _ _ _ p (outside_saved call p offStack)))

set_option maxRecDepth 16000 in
theorem accepted_native {base : Addr} (call : Invocation base)
    (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat) :
    ∃ (events : List (List Access)) (out : CPU),
      NativePath call call.cpu events out ∧ Result call out ∧ events.length ≤ budget call ∧
      (∀ group ∈ events, ∀ access ∈ group, CallAccess call.scope (memoryEvent access)) ∧
      AcceptedTrace call events := by
  obtain ⟨prior, s, entered, body, trace⟩ := accepted_body call room
  obtain ⟨events, native, returned, wrote, shape⟩ := accepted_return call entered body room
  let out := wrapperReturn (outputReady s)
  have memory : out.mem = writeOutput call s := returned.memory.trans wrote.memory
  have ref := gcmAE_accept call.key call.iv call.plaintext call.associated (wrapperOutputCapacity call.cpu).toNat room
  have success : call.reference = (0, some (sealedValue call)) := ref.1
  have layout : (sealedValue call).WellFormed := ref.2
  refine ⟨events, out, native, ⟨returned.link, returned.stack, returned.registers, native.keeps_platform,
    ?_, ?_, ?_⟩, ?_, native.borrowed_accesses, ⟨s, prior, trace, body, wrote, shape⟩⟩
  · rw [success]
    exact returned.status.trans wrote.status
  · intro value valueEq
    rw [success] at valueEq
    cases Option.some.inj valueEq
    have fits : (sealedValue call).size ≤ call.outputExtent := call.capacity
    have encoded := sealed_encoding call body.state (accepted_capacity call body room) room
    rw [← memory] at encoded
    exact ⟨layout, fits, encoded⟩
  · intro p _ offStack offWritten
    rw [memory]
    exact wrapper_memory_result call body room p offStack offWritten
  · rw [shape, List.length_append, List.length_append, writeback_events_length, return_events_length]
    have bound := trace.bounded
    exact le_trans (by omega) (Nat.le_max_right _ _)

end Discv5.PacketSeal.RISCV64
