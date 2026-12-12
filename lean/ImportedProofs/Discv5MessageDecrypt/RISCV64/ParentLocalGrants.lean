import ImportedProofs.Discv5MessageDecrypt.RISCV64.ParentAccess

namespace Discv5.MessageDecrypt.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Reference (AES128Key ByteList)
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice_inside)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.LogDistance.RISCV64 (Site Encoding)

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

theorem save_span {linked : LinkedImage} {s : CPU} {packet : ByteList}
    {header : Header} {key : AES128Key} {capacity : Nat}
    (entry : ParentEntry linked s packet header key capacity) (i : Nat) (fit : i < 104) :
    (wrapperStack s).Contains (privateStack s + BitVec.ofNat 64 i) := by
  rw [← (stack_geometry s).1]
  exact save_inside_stack entry _ (caller_region_contains_offset _ (save_buffer_valid entry) _ fit)

theorem sealed_span {linked : LinkedImage} {s : CPU} {packet : ByteList}
    {header : Header} {key : AES128Key} {capacity : Nat}
    (entry : ParentEntry linked s packet header key capacity) (i : Nat) (fit : i < 1304) :
    (wrapperStack s).Contains ((sealedBuffer s).base + BitVec.ofNat 64 i) :=
  sealed_inside_stack entry _ (caller_region_contains_offset _ (sealed_buffer_valid entry) _ fit)

theorem setup_data_borrows {linked : LinkedImage} {s : CPU} {packet : ByteList}
    {header : Header} {key : AES128Key} {capacity : Nat}
    (entry : ParentEntry linked s packet header key capacity) :
    BoundedAccess (parentScope linked s packet capacity) ((wrapperObservations s (prologue linked)).filter isData) := by
  rw [data_of_observations _ _ (prologue_scalar linked), setup_observations, setupTrace]
  apply borrow_append
  · intro a h
    obtain ⟨i, hit, rfl⟩ := List.mem_map.mp h
    have fit := List.mem_range.mp hit
    apply borrow_write
    intro j jsmall
    refine .inl ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact save_span entry _ (by change j < 8 at jsmall; omega)
  · intro a h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · apply borrow_read
      intro i small
      refine .inl (.inl ?_)
      have fit : 544 + i < 1064 := by change i < 8 at small; omega
      simpa only [headerBuffer, headerCountAddress, BitVec.add_assoc, BitVec.ofNat_add]
        using caller_region_contains_offset _ entry.headerAccess.valid (544 + i) fit
    · apply borrow_read
      intro i small
      refine .inl (.inr (.inr (.inl ?_)))
      have fit : 16 + i < packet.size := by
        have := entry.packetLayout.1
        have := entry.packetLayout.2.2.1
        change i < 8 at small
        omega
      simpa only [packetBuffer, packetCountAddress, BitVec.add_assoc, BitVec.ofNat_add]
        using caller_region_contains_offset _ entry.packetAccess.valid (16 + i) fit

theorem copy_prep_data_borrows {linked : LinkedImage} {s t g : CPU} {packet : ByteList}
    {header : Header} {key : AES128Key} {capacity : Nat}
    (entry : ParentEntry linked s packet header key capacity) (gate : ParentGate linked s t g packet header) :
    BoundedAccess (parentScope linked s packet capacity) ((wrapperObservations g (beforeCopy linked)).filter isData) := by
  rw [data_of_observations _ _ (before_copy_scalar linked), copy_prepare_observations, gate.sp, gate.packet]
  have write (offset j : Nat) (fit : offset + j < 1304) :
      (parentScope linked s packet capacity).exclusive
        (privateStack s + 112#64 + BitVec.ofNat 64 offset + BitVec.ofNat 64 j) := by
    rw [← (stack_geometry s).2.1, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact .inl (sealed_span entry _ fit)
  intro a hit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl
  · apply borrow_write
    intro j fit
    simpa only [BitVec.add_assoc, show (112#64 + 16#64) = 128#64 from rfl] using
      write 16 j (by change j < 8 at fit; omega)
  · simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      borrow_write (fun j fit => write 0 j (by change j < 8 at fit; omega))
  · apply borrow_write
    intro j fit
    simpa only [BitVec.add_assoc, show (112#64 + 8#64) = 120#64 from rfl] using
      write 8 j (by change j < 8 at fit; omega)
  · apply borrow_read
    intro i small
    refine .inl (.inr (.inr (.inl ?_)))
    have fit : 8 + i < packet.size := by
      have := entry.packetLayout.1
      have := entry.packetLayout.2.2.1
      change i < 8 at small
      omega
    simpa only [packetBuffer, BitVec.add_assoc, BitVec.ofNat_add]
      using caller_region_contains_offset _ entry.packetAccess.valid (8 + i) fit

theorem restore_data_borrows {linked : LinkedImage} {s cpu : CPU} {packet : ByteList}
    {header : Header} {key : AES128Key} {capacity : Nat}
    (entry : ParentEntry linked s packet header key capacity) (sp : cpu.reg 2#5 = privateStack s) :
    BoundedAccess (parentScope linked s packet capacity) ((wrapperObservations cpu (restore linked)).filter isData) := by
  rw [data_of_observations _ _ (restore_scalar linked), restoration_trace, sp]
  intro a h
  obtain ⟨i, hit, rfl⟩ := List.mem_map.mp h
  have fit := List.mem_range.mp hit
  apply borrow_read
  intro j jsmall
  apply Or.inr
  apply Or.inl
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact save_span entry _ (by change j < 8 at jsmall; omega)

theorem guard_members {linked : LinkedImage} {s : CPU} {site : Site}
    (seen : site ∈ guardSites linked s) : site ∈ sites linked := by
  unfold guardSites at seen
  dsimp only at seen
  split at seen
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
    rw [seen]; exact (guardFirst_checked _).member
  · have subtract : subtractSite ∈ sites linked := by simp only [sites, List.mem_cons]; tauto
    split at seen <;> simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at seen
    · rcases seen with rfl | rfl | rfl | rfl
      exact (guardFirst_checked _).member
      exact subtract
      exact (guardMin_checked _).member
      exact (guardShort_checked _).member
    · rcases seen with rfl | rfl | rfl | rfl | rfl | rfl
      exact (guardFirst_checked _).member
      exact subtract
      exact (guardMin_checked _).member
      exact (guardShort_checked _).member
      exact (guardMax_checked _).member
      exact (guardLong_checked _).member

theorem status_members {linked : LinkedImage} {s : CPU} {site : Site}
    (seen : site ∈ statusSites linked s) : site ∈ sites linked := by
  unfold statusSites at seen
  simp only [List.mem_cons] at seen
  rcases seen with rfl | rfl | final
  · exact (testCode_checked _).member
  · exact (testStatus_checked _).member
  · split at final
    · simp at final
      exact final ▸ (rejectStatus_checked _).member
    · exact False.elim (List.not_mem_nil final)

#print axioms setup_data_borrows
#print axioms copy_prep_data_borrows
#print axioms guard_members
end Discv5.MessageDecrypt.RISCV64
