import ImportedProofs.Discv5SendWhoareyouARM64.LocalAccess

namespace Discv5.SendWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.Baseline
open Crypto.HMACSHA256.ARM64 (decodedEvents frameEnterEvents frameReturnEvents restoreCode)
open Crypto.Poly1305.ARM64 (Replay)
open Discv5.Copy.ARM64 (Within)

set_option maxRecDepth 8192

private def frameBytes (write : Bool) (base : Address) : List DataAccess :=
  (List.range 12).map fun i => ⟨write, base + BitVec.ofNat 64 (8 * i), 8⟩

private theorem stores_frame (pc sp : Address) :
    (frameEnterEvents pc sp 96#64).flatMap (·.accesses) = frameBytes true (sp - 96#64) := by
  let b := sp - 96#64
  change [⟨true, b, 8⟩, ⟨true, b + 8#64, 8⟩, ⟨true, b + 16#64, 8⟩,
    ⟨true, b + 16#64 + 8#64, 8⟩, ⟨true, b + 32#64, 8⟩, ⟨true, b + 32#64 + 8#64, 8⟩,
    ⟨true, b + 48#64, 8⟩, ⟨true, b + 48#64 + 8#64, 8⟩,
    ⟨true, b + 64#64, 8⟩, ⟨true, b + 64#64 + 8#64, 8⟩,
    ⟨true, b + 80#64, 8⟩, ⟨true, b + 80#64 + 8#64, 8⟩] = frameBytes true b
  rw [show frameBytes true b =
    [⟨true, b + 0#64, 8⟩, ⟨true, b + 8#64, 8⟩, ⟨true, b + 16#64, 8⟩, ⟨true, b + 24#64, 8⟩,
     ⟨true, b + 32#64, 8⟩, ⟨true, b + 40#64, 8⟩, ⟨true, b + 48#64, 8⟩, ⟨true, b + 56#64, 8⟩,
     ⟨true, b + 64#64, 8⟩, ⟨true, b + 72#64, 8⟩, ⟨true, b + 80#64, 8⟩, ⟨true, b + 88#64, 8⟩] from rfl]
  simp only [BitVec.add_zero, BitVec.add_assoc]
  rfl

private theorem frame_member {write : Bool} {base : Address} {a : DataAccess}
    (present : a ∈ frameBytes write base) :
    ∃ i < 12, a = ⟨write, base + BitVec.ofNat 64 (8 * i), 8⟩ := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp present
  exact ⟨i, List.mem_range.mp hi, rfl⟩

private theorem frame_data {scope : BorrowScope} {base : Address} {a : DataAccess} {write : Bool}
    (present : a ∈ frameBytes write base)
    (loan : ∀ p, Within base 96 p → if write then scope.exclusive p else scope.protected p) :
    OwnsData scope a := by
  obtain ⟨i, hi, rfl⟩ := frame_member present
  intro j hj
  have p : Within base 96 (base + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j) := by
    refine ⟨8 * i + j, by change j < 8 at hj; omega, ?_⟩
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  exact loan _ p

private theorem scratch_data {scope : BorrowScope} {base : Address} {a : DataAccess}
    (present : a ∈ byteListStores base) (loan : ∀ p, Within base 24 p → scope.exclusive p) :
    OwnsData scope a := by
  simp only [byteListStores, List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl
  · intro j h
    apply loan
    refine ⟨16 + j, by change j < 8 at h; omega, ?_⟩
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  · intro j h
    exact loan _ ⟨j, by change j < 8 at h; omega, rfl⟩
  · intro j h
    apply loan
    refine ⟨8 + j, by change j < 8 at h; omega, ?_⟩
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]

theorem prologue_accesses {s : State} {copy ctr send : Address} {calls : CallWords}
    {challenge : Challenge} {trace : List InstructionObservation} {scope : BorrowScope}
    (entry : PrefixEntry s copy ctr send calls challenge)
    (ran : Replay (program calls s.pc) s Fragment.prepareHeader.operations trace (headerPrepared s))
    (exec : ∀ p, Within (program calls s.pc).base (program calls s.pc).code.length p → scope.shared p)
    (stackOwned : ∀ p, (stack s).Contains p → scope.exclusive p)
    (scratchOwned : ∀ p, (scratch s).Contains p → scope.exclusive p) :
    ∀ e ∈ trace, CallAccess scope (observedAccessEvent e) := by
  have spAligned : s.spAligned = true := by
    apply beq_iff_eq.mpr
    apply BitVec.eq_of_toNat_eq
    change s.sp.toNat &&& 15 = 0
    rw [show 15 = 2^4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    exact entry.stackLoan.aligned
  apply access_from_data ran _ exec
  rw [replay_observations ran, header_accesses s spAligned (frame_aligned s entry.stackLoan)
    (save_grants s entry.stackLoan) (fun i h => scratch_writes s entry.scratchLoan i 8 (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)), stores_frame]
  intro a present
  simp only [List.mem_append] at present
  rcases present with (frame | input) | output
  · exact frame_data frame (fun p h => stackOwned _ (frame_inside s entry.stackLoan p h))
  · exact scratch_data input (fun p h => scratchOwned _ (scratch_span s entry.scratchLoan (offset := 11016) (by decide) p h))
  · apply scratch_data output
    intro p h
    apply scratchOwned
    apply scratch_span s entry.scratchLoan (offset := 11096) (width := 24) (by decide) p
    unfold maskOutput maskInput at h
    rwa [BitVec.add_assoc] at h

theorem packet_setup_accesses {s before : State} {calls : CallWords}
    {challenge : Challenge} {trace : List InstructionObservation} {scope : BorrowScope}
    (loan : ScratchLoan s) (prepared : MaskExit s before challenge)
    (ran : Replay (program calls s.pc) before Fragment.prepareIV.operations trace (ivPrepared before))
    (exec : ∀ p, Within (program calls s.pc).base (program calls s.pc).code.length p → scope.shared p)
    (scratchOwned : ∀ p, (scratch s).Contains p → scope.exclusive p) :
    ∀ e ∈ trace, CallAccess scope (observedAccessEvent e) := by
  have writes (i : Fin 3) :
      before.mem.canWrite (packetList (before.readReg64 .x28) + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [prepared.writable, prepared.scratchPtr, packetList, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact scratch_writes s loan (6776 + 8 * i.val) 8 (by have := i.isLt; omega)
  apply access_from_data ran _ exec
  rw [replay_observations ran, iv_accesses before writes, prepared.scratchPtr]
  intro a present
  exact scratch_data present (fun p h => scratchOwned _ (scratch_span s loan (offset := 6776) (by decide) p h))

private theorem in_restored_frames (pc sp link : Address) (a : DataAccess)
    (has : a ∈ (frameReturnEvents pc sp 96#64 link).flatMap (·.accesses)) : a ∈ frameBytes false sp := by
  change a ∈ [⟨false, sp + 80#64, 8⟩, ⟨false, sp + 80#64 + 8#64, 8⟩, ⟨false, sp + 64#64, 8⟩,
    ⟨false, sp + 64#64 + 8#64, 8⟩, ⟨false, sp + 48#64, 8⟩, ⟨false, sp + 48#64 + 8#64, 8⟩,
    ⟨false, sp + 32#64, 8⟩, ⟨false, sp + 32#64 + 8#64, 8⟩, ⟨false, sp + 16#64, 8⟩,
    ⟨false, sp + 16#64 + 8#64, 8⟩, ⟨false, sp, 8⟩, ⟨false, sp + 8#64, 8⟩] at has
  simp only [List.mem_cons, List.not_mem_nil, or_false, BitVec.add_assoc] at has
  change a ∈ [⟨false, sp + 0#64, 8⟩, ⟨false, sp + 8#64, 8⟩, ⟨false, sp + 16#64, 8⟩,
    ⟨false, sp + 24#64, 8⟩, ⟨false, sp + 32#64, 8⟩, ⟨false, sp + 40#64, 8⟩, ⟨false, sp + 48#64, 8⟩,
    ⟨false, sp + 56#64, 8⟩, ⟨false, sp + 64#64, 8⟩, ⟨false, sp + 72#64, 8⟩, ⟨false, sp + 80#64, 8⟩,
    ⟨false, sp + 88#64, 8⟩]
  simp only [List.mem_cons, List.not_mem_nil, or_false, BitVec.add_zero]
  tauto

theorem epilogue_accesses {s queued out : State} {calls : CallWords} {scope : BorrowScope}
    {restore ret : List InstructionObservation} (loan : StackLoan s) (ready : RestoreReady s queued)
    (restored : Replay (program calls s.pc) queued Fragment.restore.operations restore
      (Discv5.Reseed.ARM64.restoreState queued 96#64))
    (returned : Replay (program calls s.pc) (Discv5.Reseed.ARM64.restoreState queued 96#64) [.ret .lr] ret out)
    (exec : ∀ p, Within (program calls s.pc).base (program calls s.pc).code.length p → scope.shared p)
    (stackOwned : ∀ p, (stack s).Contains p → scope.exclusive p) :
    ∀ e ∈ restore ++ ret, CallAccess scope (observedAccessEvent e) := by
  have ran := restored.append returned
  apply access_from_data ran _ exec
  rw [replay_observations ran, show Fragment.restore.operations ++ [Instr.ret Reg.lr] = restoreCode 96#64 by
    decide +kernel, Crypto.HMACSHA256.ARM64.restore_code_events queued 96#64 ready.aligned ready.read]
  intro a has
  apply frame_data (in_restored_frames _ _ _ _ has)
  intro p h
  change scope.protected p
  rw [ready.stack] at h
  exact .inr (stackOwned _ (frame_inside _ loan _ h))

end Discv5.SendWhoareyou.ARM64
