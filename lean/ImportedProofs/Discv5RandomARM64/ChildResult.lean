import ImportedProofs.Discv5RandomARM64.Child

namespace Discv5.Random.ARM64
open Arm64 Crypto.ARM64.Imported Crypto.Baseline
open Discv5.ARM64.SHA256 (LinkedCall caller_from_view)
open Discv5.Reseed.ARM64 (Word linkState)

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem sha_outside {s after : State} {target : Word} {fpcr : BitVec 32}
    {events : List InstructionObservation}
    (key : KeyAccess s) (a : ChildAuthority s target)
    (called : LinkedCall target (linkState (prepared s) target) (message s) 64 fpcr after events)
    (p : Word) (outside : ¬ (scratch s).Contains p) :
    after.mem.cells p = (prepared s).mem.cells p := by
  obtain ⟨sp, _, out, _, _, _⟩ := child_setup s target key
  obtain ⟨stackNat, digestNat, _⟩ := local_geometry s target a
  have fitStack : (shaStack s).Valid := by
    change (s.sp - 416#64).toNat + 416 ≤ 2^64
    rw [stackNat]
    have := s.sp.isLt
    omega
  have fitDigest : (digest s).Valid := by
    change (s.sp + 64#64).toNat + 32 ≤ 2^64
    rw [digestNat]
    have := a.room
    omega
  apply called.frame
  · rw [entryStack,sp]
    exact caller_outside_delta (shaStack s) fitStack p (fun h => outside (childStack_in_scratch h))
  · rw [out]
    exact caller_outside_delta (digest s) fitDigest p (fun h => outside (digest_in_scratch s target a h))

theorem sha_preserves_cell {s after : State} {target : Word} {fpcr : BitVec 32}
    {events : List InstructionObservation}
    (key : KeyAccess s) (counter : CounterAccess s) (a : ChildAuthority s target)
    (called : LinkedCall target (linkState (prepared s) target) (message s) 64 fpcr after events)
    (p : Word) (outside : ¬ (scratch s).Contains p) (notCounter : ¬ (counterRegion s).Contains p) :
    after.mem.cells p = s.mem.cells p := by
  rw [sha_outside key a called p outside]
  exact prepared_outside s key counter p
    (caller_outside_delta (stashed s) (stash_valid s target a) p
      (fun h => outside (stash_in_scratch s target a h)))
    (caller_outside_delta (counterRegion s) a.validCounter p notCounter)

theorem sha_counter_byte {s after : State} {target : Word} {fpcr : BitVec 32}
    {events : List InstructionObservation}
    (key : KeyAccess s) (counter : CounterAccess s) (a : ChildAuthority s target)
    (called : LinkedCall target (linkState (prepared s) target) (message s) 64 fpcr after events)
    (k : Fin 8) :
    after.mem.read8 (counterAddress s + BitVec.ofNat 64 k.val) =
      (s.mem.read64 (counterAddress s) + 1#64).extractLsb' (8 * k.val) 8 := by
  have inside := caller_region_contains_offset (counterRegion s) a.validCounter k.val k.isLt
  have unchanged := sha_outside key a called (counterAddress s + BitVec.ofNat 64 k.val) (fun h => a.separateCounter _ ⟨h,inside⟩)
  rw [show after.mem.read8 (counterAddress s + BitVec.ofNat 64 k.val) =
      (prepared s).mem.read8 (counterAddress s + BitVec.ofNat 64 k.val) from by
        unfold Memory.read8
        rw [unchanged]]
  exact prepared_counter_byte s key counter k

structure SHARegisters (s t : State) : Prop where
  stack : t.sp = s.sp
  root : t.readReg64 .x19 = s.readReg64 .x19
  destination : t.readReg64 .x20 = s.readReg64 .x20
  remaining : t.readReg64 .x21 = s.readReg64 .x21

theorem sha_registers {s after : State} {target : Word} {fpcr : BitVec 32}
    {events : List InstructionObservation} (key : KeyAccess s)
    (called : LinkedCall target (linkState (prepared s) target) (message s) 64 fpcr after events) :
    SHARegisters s after := by
  have before := prepared_registers s key
  have abi := called.abi
  refine ⟨abi.stack.trans before.sp, ?_, ?_, ?_⟩
  · have x := (abi.x18_to_x30 (19 : Fin 31) (by decide))
    exact x.trans (by simpa (config := {decide := true}) [linkState,Reg.x30,Reg.x19] using before.root)
  · have x := (abi.x18_to_x30 (20 : Fin 31) (by decide))
    exact x.trans (by simpa (config := {decide := true}) [linkState,Reg.x30,Reg.x20] using before.destination)
  · have x := (abi.x18_to_x30 (21 : Fin 31) (by decide))
    exact x.trans (by simpa (config := {decide := true}) [linkState,Reg.x30,Reg.x21] using before.remaining)

end Discv5.Random.ARM64
