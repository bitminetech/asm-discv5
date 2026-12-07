import Proofs.Discv5WakeupARM64ActionBoundary
import Proofs.Discv5WakeupARM64Restore

namespace Discv5.Wakeup.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (pushed savedBytes saved_length)
open Discv5.Copy.ARM64 (writeBytes_allPerm)

def Span (r : Region) (p : Address) (width : Nat) : Prop :=
  ∀ i < width, r.Contains (p + BitVec.ofNat 64 i)

def Away (r : Region) (p : Address) (width : Nat) : Prop :=
  ∀ i < width, ¬ r.Contains (p + BitVec.ofNat 64 i)

def InputOutside (r : Region) (address : Address) : Nat → Prop
  | 0 => True
  | n + 1 => Away r (address + 124) 1 ∧ Away r (address + 128) 8 ∧ InputOutside r (address + 152) n

structure ReadLoans (s : State) : Prop where
  stateReadable : s.mem.canRead (scratchStateField (s.readReg64 .x0)) 8 = true
  pingReadable : s.mem.canRead (pingAddress (statePointer s)) 8 = true
  refreshReadable : s.mem.canRead (refreshAddress (statePointer s)) 8 = true
  requestReadable : ScanReadable s.mem (statePointer s + requestOffset) 32
  stateOutside : Away (stack s) (scratchStateField (s.readReg64 .x0)) 8
  pingOutside : Away (stack s) (pingAddress (statePointer s)) 8
  refreshOutside : Away (stack s) (refreshAddress (statePointer s)) 8
  requestsOutside : InputOutside (stack s) (statePointer s + requestOffset) 32

theorem read64_congr {old new : Memory} {a : Address}
    (same : ∀ i < 8, new.cells (a + BitVec.ofNat 64 i) = old.cells (a + BitVec.ofNat 64 i)) :
    new.read64 a = old.read64 a := by
  have byte (i : Nat) (fits : i < 8) : new.read8 (a + BitVec.ofNat 64 i) = old.read8 (a + BitVec.ofNat 64 i) := by
    unfold Memory.read8
    rw [same i fits]
  unfold Memory.read64
  rw [byte 0 (by decide), byte 1 (by decide), byte 2 (by decide), byte 3 (by decide), byte 4 (by decide),
    byte 5 (by decide), byte 6 (by decide), byte 7 (by decide)]

theorem pushed_memory (s : State) : (pushed s 6).mem = spilled s := by
  simp only [pushed, spilled, State.setMem, State.writeReg64, State.setPC, stack]

theorem spilled_cells {s : State} (entry : FrameEntry s) {a : Address} (apart : ¬ (stack s).Contains a) :
    (pushed s 6).mem.cells a = s.mem.cells a := by
  rw [pushed_memory]
  exact stack_prefix_outside entry (bytes := savedBytes s 6) (by rw [saved_length]; decide) apart

theorem spilled_read64 {s : State} (entry : FrameEntry s) {a : Address} (apart : Away (stack s) a 8) :
    (pushed s 6).mem.read64 a = s.mem.read64 a :=
  read64_congr (fun i hi => spilled_cells entry (apart i hi))

theorem spilled_read_permission (s : State) (address : Address) (width : Nat)
    (readable : s.mem.canRead address width = true) : (pushed s 6).mem.canRead address width = true := by
  rw [pushed_memory]
  apply Discv5.Bucket.ARM64.write_bytes_preserves_read
  exact readable

theorem readable_congr {old new : Memory} {address : Address} {width : Nat}
    (same : ∀ i < width, new.cells (address + BitVec.ofNat 64 i) = old.cells (address + BitVec.ofNat 64 i))
    (grant : old.canRead address width = true) :
    new.canRead address width = true := by
  apply Discv5.Bucket.ARM64.read_from_byte_grants
  intro i fit
  have oldByte : old.canRead (address + BitVec.ofNat 64 i) 1 = true := by
    have lemma := Discv5.Copy.ARM64.canRead_split old address i (width-i)
    rw [show i + (width-i) = width by omega, grant] at lemma
    have tail := (Bool.and_eq_true_iff.mp lemma.symm).2
    have tailSplit := Discv5.Copy.ARM64.canRead_split old (address + BitVec.ofNat 64 i) 1 (width-i-1)
    rw [show 1 + (width-i-1) = width-i by omega, tail] at tailSplit
    exact (Bool.and_eq_true_iff.mp tailSplit.symm).1
  unfold Memory.canRead
  simp only [Memory.allPerm, Memory.allNoLazyFree, Memory.perm, Memory.isLazyFree, same i fit]
  exact oldByte

theorem spilled_slot {s : State} (entry : FrameEntry s) {address : Address}
    (state : Away (stack s) (address+124) 1) (deadline : Away (stack s) (address+128) 8) :
    requestAt (pushed s 6).mem address = requestAt s.mem address := by
  have distinct := state 0 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at distinct
  have same := spilled_cells entry distinct
  have flags : (pushed s 6).mem.read8 (address+124) = s.mem.read8 (address+124) := by
    unfold Memory.read8
    rw [same]
  unfold requestAt
  rw [flags, spilled_read64 entry deadline]

theorem spilled_slots {s : State} (entry : FrameEntry s) (n : Nat) (a : Address)
    (apart : InputOutside (stack s) a n) (readable : ScanReadable s.mem a n) :
    ScanReadable (pushed s 6).mem a n ∧ requestsAt (pushed s 6).mem a n = requestsAt s.mem a n := by
  induction n generalizing a with
  | zero => exact ⟨True.intro,rfl⟩
  | succ n ih =>
    have one := spilled_slot entry apart.1 apart.2.1
    obtain ⟨scope, snapshot⟩ := ih (a+152) apart.2.2 readable.2.2
    constructor
    · unfold ScanReadable
      rw [one]
      exact ⟨spilled_read_permission s _ _ readable.1,
        fun h => spilled_read_permission s _ _ (readable.2.1 h), scope⟩
    · simp only [requestsAt, one, snapshot]

theorem read_projection {s : State} (entry : FrameEntry s) (loans : ReadLoans s) :
    ReadProjection s ∧ statePointer (pushed s 6) = statePointer s ∧ pingTime (pushed s 6) = pingTime s ∧
      refreshTime (pushed s 6) = refreshTime s ∧ requests (pushed s 6) = requests s := by
  have same : statePointer (pushed s 6) = statePointer s := spilled_read64 entry loans.stateOutside
  have p : pingTime (pushed s 6) = pingTime s := by
    unfold pingTime
    rw [same]
    exact spilled_read64 entry loans.pingOutside
  have r : refreshTime (pushed s 6) = refreshTime s := by
    unfold refreshTime
    rw [same]
    exact spilled_read64 entry loans.refreshOutside
  obtain ⟨scope, req⟩ := spilled_slots entry 32 _ loans.requestsOutside loans.requestReadable
  refine ⟨⟨?_, ?_, ?_, ?_⟩, same, p, r, ?_⟩
  · exact spilled_read_permission s _ _ loans.stateReadable
  · rw [same]
    exact spilled_read_permission s _ _ loans.pingReadable
  · rw [same]
    exact spilled_read_permission s _ _ loans.refreshReadable
  · rw [same]
    exact scope
  · unfold requests
    rw [same]
    exact req

end Discv5.Wakeup.ARM64
