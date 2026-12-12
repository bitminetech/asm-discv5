import ImportedProofs.Discv5MessageDecrypt.RISCV64.ParentLocalGrants

namespace Discv5.MessageDecrypt.RISCV64
open Crypto.RISCV64
open Crypto.Reference (AES128Key ByteList)
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Copy.RISCV64 (publicTrace trace_fetchSpans trace_reads trace_writes)
open Crypto.AES128GCMAD.RISCV64 (callScope)

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

theorem copy_trace_borrows {linked : LinkedImage} {s t g : CPU} {packet : ByteList}
    {header : Header} {key : AES128Key} {capacity : Nat}
    (entry : ParentEntry linked s packet header key capacity) (gate : ParentGate linked s t g packet header)
    (enough : 17 ≤ (sealed packet.bytes header).size) :
    let args := copyPreparation linked g
    BoundedAccess (parentScope linked s packet capacity)
      ((publicTrace (destination linked .copy) (sealed packet.bytes header).size
        (args.reg 10#5) (args.reg 11#5)).flatMap copyObservation) := by
  let b := destination linked .copy
  let args := copyPreparation linked g
  let trace := publicTrace b (sealed packet.bytes header).size (args.reg 10#5) (args.reg 11#5)
  let prepared := copy_prepare_ready entry gate enough
  have aligned : b.toNat % 4 = 0 := by cases linked <;> decide +kernel
  have fit : b.toNat + 20 ≤ 2^64 := by cases linked <;> decide +kernel
  have srcOffset : s.mem.read64 (s.reg 12#5 + 8#64) = BitVec.ofNat 64 packet.offset := entry.packetEncoding.offset
  have srcAAD : s.mem.read64 (s.reg 10#5 + 544#64) = BitVec.ofNat 64 header.associated.size := by
    simpa only [BitVec.add_assoc, show (528#64 + 16#64) = 544#64 from rfl] using entry.aadEncoding.count
  change BoundedAccess _ (trace.flatMap copyObservation)
  intro a has
  obtain ⟨site, visited, observed⟩ := List.mem_flatMap.mp has
  simp only [copyObservation, List.mem_append] at observed
  rcases observed with (fetched | read) | written
  · obtain ⟨⟨addr, len⟩, inside, rfl⟩ := List.mem_map.mp fetched
    have cover := trace_fetchSpans visited aligned fit inside
    exact borrow_fetch (fun i hi => .inl (.inr (.inr (.inr (.inr (.inl (cover i hi)))))))
  · obtain ⟨addr, one, rfl⟩ := List.mem_map.mp read
    have existsByte : addr ∈ trace.filterMap Discv5.Copy.RISCV64.Access.read :=
      List.mem_filterMap.mpr ⟨site, visited, Option.mem_toList.mp one⟩
    dsimp only [trace] at existsByte
    rw [trace_reads] at existsByte
    obtain ⟨i, active, rfl⟩ := List.mem_map.mp existsByte
    have iFit := List.mem_range.mp active
    obtain ⟨_, _, decoded⟩ := entry.matched
    have rel := decoded.sealed_size.1
    have fit : packet.offset + (header.associated.size + i) < packet.size := by
      have := entry.packetLayout.2.2.2
      have := decoded.associated_bounds.2.2
      omega
    apply borrow_read
    intro j hj
    have zero : j = 0 := by change j < 1 at hj; omega
    rw [zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, prepared.source, srcOffset, srcAAD]
    refine .inl (.inr (.inr (.inl ?_)))
    simpa only [packetBuffer, BitVec.ofNat_add, BitVec.add_assoc]
      using caller_region_contains_offset _ entry.packetAccess.valid _ fit
  · obtain ⟨addr, one, rfl⟩ := List.mem_map.mp written
    have existsByte : addr ∈ trace.filterMap Discv5.Copy.RISCV64.Access.write :=
      List.mem_filterMap.mpr ⟨site, visited, Option.mem_toList.mp one⟩
    dsimp only [trace] at existsByte
    rw [trace_writes] at existsByte
    obtain ⟨i, active, rfl⟩ := List.mem_map.mp existsByte
    have iFit := List.mem_range.mp active
    obtain ⟨_, _, decoded⟩ := entry.matched
    have max := decoded.sealed_size.2
    apply borrow_write
    intro j hj
    have zero : j = 0 := by change j < 1 at hj; omega
    rw [zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, prepared.destination,
      BitVec.add_assoc, ← show BitVec.ofNat 64 24 = 24#64 from rfl, ← BitVec.ofNat_add]
    exact .inl (sealed_span entry _ (by omega))

theorem open_access_lift {linked : LinkedImage} {s cpu : CPU} {packet : ByteList} {header : Header}
    {key : AES128Key} {capacity : Nat} (entry : ParentEntry linked s packet header key capacity)
    (regs : OpenRegisters linked s cpu) {call : Open.Invocation (gcmBase linked)} (exactCPU : call.cpu = borrowedOpenCPU linked cpu capacity)
    (input : call.inputExtent = 1304) (aad : call.aadExtent = 536) (output : call.outputExtent = capacity)
    {a : Access} (loan : CallAccess call.scope (memoryEvent a)) :
    CallAccess (parentScope linked s packet capacity) (memoryEvent a) := by
  have h : call.scope = gcmLoan linked cpu capacity := by
    rw [Open.Invocation.scope, exactCPU, input, aad, output]
    rfl
  rw [h] at loan
  obtain ⟨protects, owns, _, _⟩ := child_scope_geometry entry regs
  exact ⟨fun p seen => protects p (loan.1 p seen),
    fun p seen => owns p (loan.2.1 p seen), loan.2.2.1, loan.2.2.2⟩

#print axioms copy_trace_borrows
#print axioms open_access_lift
end Discv5.MessageDecrypt.RISCV64
