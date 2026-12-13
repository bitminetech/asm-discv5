import Proofs.Discv5IDVerifyARM64Frame

namespace Discv5.IDVerify.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion_valid)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append restoreCode saveCode)
open Crypto.Keccak256.ARM64 (trace)
open Crypto.P256.ModPow.ARM64 (address)
open Crypto.Poly1305.ARM64 (run_append)

set_option maxRecDepth 12000

def DataIn (region : Region) (event : InstructionObservation) : Prop :=
  ∀ access ∈ event.accesses, ∀ i < access.bytes, region.Contains (access.address + BitVec.ofNat 64 i)

theorem DataIn.subset {r q : Region} {e : InstructionObservation} (data : DataIn r e)
    (inside : ∀ p, r.Contains p → q.Contains p) : DataIn q e :=
  fun access present i byte => inside _ (data access present i byte)

private theorem noData {region : Region} {event : InstructionObservation} (empty : event.accesses = []) :
    DataIn region event := by simp [DataIn, empty]

private theorem free_accesses (op : Instr) (s : State) (free : memoryFreeInstruction op = true) :
    dataAccesses op s = [] := by
  cases op <;> first | rfl | contradiction

theorem free_decoded {region : Region} (ops : List Instr) (s : State)
    (safe : ops.all memoryFreeInstruction = true) :
    ∀ event ∈ decodedEvents ops s, DataIn region event := by
  induction ops generalizing s with
  | nil => simp [decodedEvents]
  | cons op rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at safe
    intro event present
    rw [decodedEvents] at present
    rcases List.mem_cons.mp present with rfl | present
    · exact noData (free_accesses op s safe.1)
    · exact ih _ safe.2 _ present

theorem call_data {r : Region} (s : State) (delta : BitVec 64) :
    DataIn r (instructionObservation (.bl delta) s) := noData rfl

private theorem decoded_trace (ops : List Instr) (s : State) :
    decodedEvents ops s = trace ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih => simp only [decodedEvents, trace, ih]

private theorem dataPair {r : Region} (valid : r.Valid) {off : Nat} (fits : off + 16 ≤ r.bytes)
    {write : Bool} {event : InstructionObservation}
    (accesses : event.accesses = Discv5.Hash.ARM64.pairAccess write (r.base + BitVec.ofNat 64 off)) :
    DataIn r event := by
  intro item present i byte
  simp only [accesses, Discv5.Hash.ARM64.pairAccess, List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl
  · change i < 8 at byte
    change r.Contains ((r.base + BitVec.ofNat 64 off) + BitVec.ofNat 64 i)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset r valid _ (by omega)
  · change i < 8 at byte
    change r.Contains ((r.base + BitVec.ofNat 64 off + 8#64) + BitVec.ofNat 64 i)
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact caller_region_contains_offset r valid _ (by omega)

theorem entry_data {layout : LinkLayout} {s : State} (entry : CallerEntry layout s) :
    ∀ event ∈ decodedEvents entryCode s, DataIn (saved s) event := by
  have valid := stackRegion_valid s.sp 96 (Nat.le_trans (by decide) entry.stackSize)
  have observed := Discv5.Hash.ARM64.observed_save s 96 entry.saveAccess.aligned
    entry.saveAccess.frameAligned entry.saveAccess.saved
  intro event found
  rw [entryCode, decodedEvents_append, decoded_trace (saveCode 96), observed] at found
  rcases List.mem_append.mp found with spills | prep
  · simp only [Discv5.Hash.ARM64.saveTrace, List.mem_cons, List.not_mem_nil, or_false] at spills
    rcases spills with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · apply dataPair (off := 0) (write := true) valid (by change 0 + 16 ≤ 96; decide)
      change Discv5.Hash.ARM64.pairAccess true (s.sp - 96#64) =
        Discv5.Hash.ARM64.pairAccess _ ((saved s).base + 0#64)
      rw [BitVec.add_zero]
      rfl
    · exact noData rfl
    · exact dataPair (off := 16) (write := true) valid (by change 16 + 16 ≤ 96; decide) rfl
    · exact dataPair (off := 32) (write := true) valid (by change 32 + 16 ≤ 96; decide) rfl
    · exact dataPair (off := 48) (write := true) valid (by change 48 + 16 ≤ 96; decide) rfl
    · exact dataPair (off := 64) (write := true) valid (by change 64 + 16 ≤ 96; decide) rfl
    · exact dataPair (off := 80) (write := true) valid (by change 80 + 16 ≤ 96; decide) rfl
  · exact free_decoded prepare _ (by decide +kernel) _ prep

private def restoreView (s : State) : State := s.writeReg64 .sp (s.sp - 144#64)

private theorem restoreView_top (s : State) : (restoreView s).sp + 336#64 = s.sp + 192#64 := by
  have same (sp : BitVec 64) : sp - 144#64 + 336#64 = sp + 192#64 := by bv_decide
  exact same s.sp

private theorem restoreView_step (s : State) :
    execInstWithSvc noSyscalls (.addSubImm .W64 .ADD .sp .sp 336 false) (restoreView s) = popped s := by
  have same := restoreView_top s
  change s.sp - 144#64 + 336#64 = s.sp + 192#64 at same
  simp [restoreView, popped, execInstWithSvc, execAddSubImm, evalAddSub, addWithCarry64_add,
    State.readReg, State.writeReg, State.readReg64, State.writeReg64, State.advancePC, same]

set_option maxHeartbeats 2000000 in
theorem exit_data {s : State} (access : ExitAccess s) (region : Region)
    (valid : region.Valid) (span : region.bytes = 96)
    (base : region.base = s.sp + 192#64) :
    ∀ event ∈ decodedEvents leave s, DataIn region event := by
  let v := restoreView s
  have aligned : ({v with sp := v.sp + 336#64} : State).spAligned = true := by
    change (v.sp + 336#64 &&& 15#64 == 0#64) = true
    rw [restoreView_top s]
    exact beq_iff_eq.mpr access.aligned
  have readable : ∀ i < 12, v.mem.canRead (v.sp + BitVec.ofNat 64 (336 + 8 * i)) 8 = true := by
    intro i hi
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, restoreView_top s]
    exact access.readable ⟨i, hi⟩
  have observed := Discv5.Hash.ARM64.observed_epilogue v aligned readable
  have normal : decodedEvents Discv5.Hash.ARM64.epilogue v =
      instructionObservation (.addSubImm .W64 .ADD .sp .sp 336 false) v ::
      decodedEvents (restoreCode 96) (popped s) := by
    rw [show Discv5.Hash.ARM64.epilogue =
      (.addSubImm .W64 .ADD .sp .sp 336 false) :: restoreCode 96 from rfl, decodedEvents, restoreView_step s]
  intro event present
  rw [show leave = address .sp .sp 192 :: restoreCode 96 from rfl, decodedEvents] at present
  rcases List.mem_cons.mp present with rfl | later
  · exact noData rfl
  · have poppedIs : execInstWithSvc noSyscalls (address .sp .sp 192) s = popped s := pop_effect s
    rw [poppedIs] at later
    have found : event ∈ trace Discv5.Hash.ARM64.epilogue v := by
      rw [← decoded_trace, normal]
      exact List.mem_cons_of_mem _ later
    rw [observed] at found
    simp only [Discv5.Hash.ARM64.returnTrace, List.mem_cons, List.not_mem_nil, or_false] at found
    have restoreBase : v.sp + 336#64 = region.base := (restoreView_top s).trans base.symm
    rcases found with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try exact noData rfl
    · exact dataPair valid (off := 80) (by rw [span]) (by simp only [restoreBase]; rfl)
    · exact dataPair valid (off := 64) (by rw [span]; decide) (by simp only [restoreBase]; rfl)
    · exact dataPair valid (off := 48) (by rw [span]; decide) (by simp only [restoreBase]; rfl)
    · exact dataPair valid (off := 32) (by rw [span]; decide) (by simp only [restoreBase]; rfl)
    · exact dataPair valid (off := 16) (by rw [span]; decide) (by simp only [restoreBase]; rfl)
    · exact dataPair valid (off := 0) (by rw [span]; decide) (by simp only [BitVec.add_zero, restoreBase]; rfl)

/-- The restore trace depends on stack and code placement and the saved return address. -/
theorem exit_observations {s : State} (access : ExitAccess s) :
    decodedEvents leave s = instructionObservation (address .sp .sp 192) s ::
      (Discv5.Hash.ARM64.returnTrace s.pc (s.sp - 144#64)
        (s.mem.read64 (s.sp + 192#64 + 8#64))).drop 1 := by
  let v := restoreView s
  have aligned : ({v with sp := v.sp + 336#64} : State).spAligned = true := by
    change (v.sp + 336#64 &&& 15#64 == 0#64) = true
    rw [restoreView_top s]
    exact beq_iff_eq.mpr access.aligned
  have readable : ∀ i < 12, v.mem.canRead (v.sp + BitVec.ofNat 64 (336 + 8 * i)) 8 = true := by
    intro i hi
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, restoreView_top s]
    exact access.readable ⟨i, hi⟩
  have observed := Discv5.Hash.ARM64.observed_epilogue v aligned readable
  have normal : decodedEvents Discv5.Hash.ARM64.epilogue v =
      instructionObservation (.addSubImm .W64 .ADD .sp .sp 336 false) v ::
      decodedEvents (restoreCode 96) (popped s) := by
    rw [show Discv5.Hash.ARM64.epilogue =
      (.addSubImm .W64 .ADD .sp .sp 336 false) :: restoreCode 96 from rfl, decodedEvents, restoreView_step s]
  have returnReg : (Discv5.Hash.ARM64.reload v).pc = s.mem.read64 (s.sp + 192#64 + 8#64) := by
    unfold Discv5.Hash.ARM64.reload
    change s.mem.read64 (v.sp + 336#64 + 8#64) = _
    rw [restoreView_top s]
  rw [← decoded_trace, normal, returnReg] at observed
  have sameTail := congrArg (fun xs : List InstructionObservation => xs.drop 1) observed
  change decodedEvents (restoreCode 96) (popped s) = _ at sameTail
  rw [show leave = address .sp .sp 192 :: restoreCode 96 from rfl, decodedEvents, show execInstWithSvc noSyscalls (address .sp .sp 192) s = popped s from pop_effect s, sameTail]
  rfl

theorem CallerEntry.entryNative {layout : LinkLayout} {s : State} (entry : CallerEntry layout s) :
    BoundedTrace (program s.pc layout) s (runDecoded entryCode s) 17 (callScope layout s) := by
  have opened := open_frame s entry.saveAccess
  exact fragment_bound (entry_decoded layout) (by simp) entry.wrapper (opened.live.trans entry.running)
    (fun _ h => .inl (.inl h))
    (fun e h item present j hj => .inl (saved_inside entry _ (entry_data entry e h item present j hj)))

end Discv5.IDVerify.ARM64
