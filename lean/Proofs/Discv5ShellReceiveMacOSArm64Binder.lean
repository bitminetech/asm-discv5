import Proofs.Discv5ShellReceiveMacOSArm64Lazy

namespace Discv5.ShellReceive.MacOS.ARM64
open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports
open Discv5.Bucket.ARM64 (savePair read64_write64 read64_write64_disjoint)

structure BinderEntry (slide binder : Address) (i : Image (BitVec 32)) (s : State) : Prop where
  executing : s.pc = binder
  index : s.mem.read64 s.sp = (BitVec.ofNat 32 i.bindIndex).zeroExtend 64
  cookie : s.mem.read64 (s.sp + 8) = armCookie + slide

def binderReturn (slide api : Address) (i : Image (BitVec 32)) (s : State) : State :=
  let resolved := s.setMem (s.mem.write64 (i.pointerSlot + slide) api)
  (resolved.writeReg64 .sp (s.sp + 16)).setPC api

theorem binder_resolves (slide api : Address) (i : Image (BitVec 32)) (s : State) :
    (binderReturn slide api i s).mem.read64 (i.pointerSlot + slide) = api :=
  read64_write64 _ _ _

theorem binder_registers (slide api : Address) (i : Image (BitVec 32)) (s : State) :
    let t := binderReturn slide api i s
    t.pc = api ∧ t.sp = s.sp + 16 ∧
      ∀ reg : BitVec 5, t.readReg64 (.gpr reg) = s.readReg64 (.gpr reg) := by
  exact ⟨rfl, rfl, fun _ => rfl⟩

theorem binder_preserves_word (slide api address : Address) (i : Image (BitVec 32)) (s : State)
    (separate : ∀ j < 8, ¬Discv5.Zero.ARM64.Within (i.pointerSlot + slide) 8
      (address + BitVec.ofNat 64 j)) :
    (binderReturn slide api i s).mem.read64 address = s.mem.read64 address :=
  read64_write64_disjoint _ _ _ _ separate

private theorem parcel_disjoint (address : Address) (j : Nat) (bound : j < 8) :
    ¬Discv5.Zero.ARM64.Within (address + 8) 8 (address + BitVec.ofNat 64 j) := by
  rintro ⟨k, inside, equal⟩
  have relative : BitVec.ofNat 64 j = 8 + BitVec.ofNat 64 k := by
    rw [BitVec.add_assoc] at equal
    have drop := congrArg (fun value => value - address) equal
    simpa only [BitVec.add_comm address, BitVec.add_sub_cancel] using drop
  have values := congrArg BitVec.toNat relative
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at values
  change j % 2^64 = (8 + k % 2^64) % 2^64 at values
  rw [Nat.mod_eq_of_lt (show j < 2^64 by omega),
    Nat.mod_eq_of_lt (show k < 2^64 by omega),
    Nat.mod_eq_of_lt (show 8 + k < 2^64 by omega)] at values
  omega

theorem common_binder_entry (base slide binder : Address) (i : Image (BitVec 32)) (s : State)
    (pc : s.pc = armCommon + slide) (slideAligned : slide &&& 0xfff#64 = 0)
    (index : s.readReg64 (.gpr 16) = (BitVec.ofNat 32 i.bindIndex).zeroExtend 64)
    (aligned : s.spAligned = true)
    (stackLeft : s.mem.canWrite (s.sp - 16) 8 = true)
    (stackRight : s.mem.canWrite (s.sp - 16 + 8) 8 = true)
    (readable : (binderParcel s).mem.canRead (commonPointer s) 8 = true)
    (pointer : (binderParcel s).mem.read64 (commonPointer s) = binder) :
    BinderEntry slide binder i
      (commonPath.foldl (fun u ins => (Discv5.Bucket.ARM64.program base).evalInst ins u) s) := by
  rw [common_execution base s binder aligned stackLeft stackRight readable pointer]
  let parcel := s.sp - 16
  have cookie := (common_slides s slide pc slideAligned).1
  refine ⟨rfl, ?_, ?_⟩
  · change ((s.mem.write64 parcel (s.readReg64 (.gpr 16))).write64 (parcel + 8)
      (commonCookie s)).read64 parcel = _
    rw [read64_write64_disjoint _ _ _ _ (parcel_disjoint parcel), read64_write64, index]
  · change ((s.mem.write64 parcel (s.readReg64 (.gpr 16))).write64 (parcel + 8)
      (commonCookie s)).read64 (parcel + 8) = _
    rw [read64_write64, cookie]

end Discv5.ShellReceive.MacOS.ARM64
