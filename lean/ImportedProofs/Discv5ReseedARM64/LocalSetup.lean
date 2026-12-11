import ImportedProofs.Discv5ReseedARM64.Entry

namespace Discv5.Reseed.ARM64
open Arm64 Crypto.Baseline Crypto.ARM64.Imported

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def allocateCode : List Instr :=
  [.addSubImm .W64 .SUB .sp .sp 96#12 false, .logicalShift .W64 .ORR .x19 .xzr .x0 .LSL 0]

def argumentCode : List Instr :=
  [.addSubImm .W64 .ADD .x0 .sp 0#12 false, .addSubImm .W64 .ADD .x1 .x19 112#12 false]

def allocation (branch : BitVec 32) : List (BitVec 32) := ((words branch).toList.drop 7).take 2
def arguments (branch : BitVec 32) : List (BitVec 32) := ((words branch).toList.drop 23).take 2

theorem allocation_decode (branch : BitVec 32) : (allocation branch).mapM decode = some allocateCode := rfl
theorem arguments_decode (branch : BitVec 32) : (arguments branch).mapM decode = some argumentCode := rfl

def beforeBody (s : State) : State :=
  let saved := enteredState s 96
  ((saved.writeReg64 .sp (privateSP s)).advancePC.writeReg64 .x19 (s.readReg64 .x0)).advancePC

def setArguments (t : State) : State :=
  ((t.writeReg64 .x0 t.sp).advancePC.writeReg64 .x1 (t.readReg64 .x19 + 112#64)).advancePC

theorem run_allocate (branch : BitVec 32) (s : State) :
    runWords (allocation branch) (enteredState s 96) = some (beforeBody s) := by
  rw [runWords_decode, allocation_decode]
  simp (config := { decide := true }) [allocateCode, runDecoded, execInstWithSvc,
    execAddSubImm, execLogicalShift, evalAddSub, State.readReg, State.writeReg,
    evalLogical, shiftVal, shift64, enteredState, beforeBody, privateSP,
    localStackBytes, BitVec.sub_eq_add_neg]
  have sub : (AddWithCarry64 (s.sp + 18446744073709551520#64) 18446744073709551519#64 true).1 =
      s.sp + 18446744073709551424#64 := by
    change (AddWithCarry64 (s.sp + (-96#64)) (~~~ (96#64)) true).1 = s.sp + (-192#64)
    rw [addWithCarry64_sub, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  rw [sub]

theorem run_arguments (branch : BitVec 32) (t : State) :
    runWords (arguments branch) t = some (setArguments t) := by
  rw [runWords_decode, arguments_decode]
  simp (config := { decide := true }) [argumentCode, runDecoded, execInstWithSvc,
    execAddSubImm, evalAddSub, State.readReg, State.writeReg, addWithCarry64_add, setArguments,
    Reg.x0, Reg.x19]

theorem beforeBody_sp (s : State) : (beforeBody s).sp = privateSP s := rfl

theorem beforeBody_mem (s : State) : (beforeBody s).mem = frameMem s 96 := rfl

theorem beforeBody_key (s : State) : (beforeBody s).readReg64 .x19 = s.readReg64 .x0 := by
  simp (config := { decide := true }) [beforeBody, Reg.x19]

theorem beforeBody_entropy (s : State) : (beforeBody s).readReg64 .x1 = entropyAddress s := by
  simp (config := { decide := true }) [beforeBody, enteredState, entropyAddress, Reg.x19, Reg.x29, Reg.x1]

theorem frame_valid {base target : Word} {branch : BitVec 32} {s : State}
    (entry : Entry base target branch s) {n len : Nat} (nSmall : n ≤ 608) (lenSmall : len ≤ n) :
    (Region.mk (s.sp - BitVec.ofNat 64 n) len).Valid := by
  have reserve := entry.stackReserve
  have cap := s.sp.isLt
  change (s.sp - BitVec.ofNat 64 n).toNat + len ≤ 2 ^ 64
  rw [stack_address s n (by omega)]
  omega

theorem read_subregion {base target : Word} {branch : BitVec 32} {s : State}
    (entry : Entry base target branch s) {n len off width : Nat}
    (start : n ≤ 608) (fit : len ≤ n) (inside : off + width ≤ len) :
    s.mem.canRead (s.sp - BitVec.ofNat 64 n + BitVec.ofNat 64 off) width = true :=
  caller_region_read _ _ (frame_valid entry start fit)
    (fun addr point => entry.stackRead addr (local_stack_in entry n len start fit addr point)) off width inside

theorem write_subregion {base target : Word} {branch : BitVec 32} {s : State}
    (entry : Entry base target branch s) {n len off width : Nat}
    (start : n ≤ 608) (fit : len ≤ n) (inside : off + width ≤ len) :
    s.mem.canWrite (s.sp - BitVec.ofNat 64 n + BitVec.ofNat 64 off) width = true :=
  caller_region_write _ _ (frame_valid entry start fit)
    (fun addr point => entry.stackWrite addr (local_stack_in entry n len start fit addr point)) off width inside

theorem sp_mask_of_mod (s : State) (aligned : s.sp.toNat % 16 = 0) :
    s.sp &&& 15#64 = 0#64 := by
  apply BitVec.toNat_inj.mp
  change s.sp.toNat &&& 15 = 0
  rw [show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  exact aligned

theorem aligned_stack_delta {base target : Word} {branch : BitVec 32} {s : State}
    (entry : Entry base target branch s) (n : Nat) (small : n ≤ 608) (multiple : n % 16 = 0) :
    (s.sp - BitVec.ofNat 64 n) &&& 15#64 = 0#64 := by
  apply sp_mask_of_mod (s.writeReg64 .sp (s.sp - BitVec.ofNat 64 n))
  change (s.sp - BitVec.ofNat 64 n).toNat % 16 = 0
  have reserve := entry.stackReserve
  have alignment := entry.spAligned
  rw [stack_address s n (by omega)]
  omega

theorem save_runs {base target : Word} {branch : BitVec 32} {s : State}
    (entry : Entry base target branch s) :
    runWords (savePrefix branch) s = some (enteredState s 96#64) := by
  have mask := sp_mask_of_mod s entry.spAligned
  apply save_prefix_run
  · exact beq_iff_eq.mpr mask
  · exact aligned_stack_delta entry 96 (by decide) (by decide)
  · intro i
    exact write_subregion entry (len := 96) (by decide) (by decide) (by have := i.isLt; omega)

theorem before_body_frame {base target : Word} {branch : BitVec 32} {s : State}
    (entry : Entry base target branch s) (addr : Word) (outside : ¬ (stackRegion s).Contains addr) :
    (beforeBody s).mem.cells addr = s.mem.cells addr := by
  have valid : (saveRegion s).Valid := frame_valid entry (by decide) (by decide)
  have outsideSaved : ¬ (saveRegion s).Contains addr := by
    intro inside
    exact outside (local_stack_in entry 96 96 (by decide) (by decide) addr inside)
  have gap := caller_outside_delta (saveRegion s) valid addr outsideSaved
  exact writeWords_outside _ _ _ _ _ gap

theorem before_body_source_root (s : State) (slot : Nat) :
    sourceWordAddress (beforeBody s) slot =
      if slot < 7 then keyAddress s + BitVec.ofNat 64 (8 * (slot - 3))
      else entropyAddress s + BitVec.ofNat 64 (8 * (slot - 7)) := by
  unfold sourceWordAddress
  rw [beforeBody_key, beforeBody_entropy]
  simp only [keyAddress, keyOffset, BitVec.ofNat_add, BitVec.add_assoc]

theorem payload_access {base target : Word} {branch : BitVec 32} {s : State}
    (entry : Entry base target branch s) : PayloadAccess (beforeBody s) := by
  have aligned : (beforeBody s).spAligned = true := by
    apply beq_iff_eq.mpr
    change (s.sp - 192#64) &&& 15#64 = 0#64
    exact aligned_stack_delta entry 192 (by decide) (by decide)
  refine ⟨aligned, ?_, ?_, ?_⟩
  · intro slot
    rw [beforeBody_sp, beforeBody_mem]
    unfold frameMem
    rw [writeWords_canWrite]
    exact write_subregion entry (len := 88) (by decide) (by decide) (by have := slot.isLt; omega)
  · intro slot min max
    rw [before_body_source_root]
    rw [beforeBody_mem]
    unfold frameMem
    apply writeWords_canRead
    split
    · exact caller_region_read _ (keyRegion s) (key_region_valid entry) entry.keyRead _ _ (by
        change 8 * (slot - 3) + 8 ≤ 32
        omega)
    · exact caller_region_read _ (entropyRegion s) entry.entropyValid entry.entropyRead _ _ (by
        change 8 * (slot - 7) + 8 ≤ 32
        omega)
  · intro slot min max k
    have scratchValid : (scratchRegion s).Valid := frame_valid entry (by decide) (by decide)
    change (scratchRegion s).bytes ≤ (sourceWordAddress (beforeBody s) slot + BitVec.ofNat 64 k.val - (scratchRegion s).base).toNat
    apply caller_outside_delta _ scratchValid
    intro inside
    have owned := local_stack_in entry 192 88 (by decide) (by decide) _ inside
    rw [before_body_source_root] at owned
    split at owned
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add] at owned
      have hit := caller_region_contains_offset (keyRegion s) (key_region_valid entry) (8 * (slot - 3) + k.val) (by change _ < 32; have := k.isLt; omega)
      exact entry.stackState _ ⟨owned, key_inside_state entry _ hit⟩
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add] at owned
      have hit := caller_region_contains_offset (entropyRegion s) entry.entropyValid (8 * (slot - 7) + k.val) (by change _ < 32; have := k.isLt; omega)
      exact entry.stackEntropy _ ⟨owned, hit⟩

end Discv5.Reseed.ARM64
