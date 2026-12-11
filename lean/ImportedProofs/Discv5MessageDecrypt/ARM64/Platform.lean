import ImportedProofs.Discv5MessageDecrypt.ARM64.Stages
import ImportedProofs.Discv5MessageDecrypt.ARM64.Schedule
import Equal.Discv5CopyARM64

namespace Discv5.MessageDecrypt.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.AES128CTR.ARM64 (RegisterFrame platformReserved decoded_register_frame)

set_option maxRecDepth 12000

theorem platform_transfer {a b a' b' : State} (old : CPUProjection a = CPUProjection a')
    (next : CPUProjection b = CPUProjection b') (frame : RegisterFrame platformReserved a b) :
    RegisterFrame platformReserved a' b' := by
  have regEq (k : Reg) : b'.readReg64 k = b.readReg64 k :=
    (projection_read64 b' k).symm.trans ((congrArg (fun s : State => s.readReg64 k) next).symm.trans
      (projection_read64 b k))
  have regOld (k : Reg) : a.readReg64 k = a'.readReg64 k :=
    (projection_read64 a k).symm.trans ((congrArg (fun s : State => s.readReg64 k) old).trans
      (projection_read64 a' k))
  have vOld := congrArg State.vregs old
  have vNext := congrArg State.vregs next
  have fOld := congrArg State.fpsr old
  have fNext := congrArg State.fpsr next
  have tOld := congrArg State.tpidrEl0 old
  have tNext := congrArg State.tpidrEl0 next
  exact ⟨fun r h => (regEq _).trans ((frame.regs r h).trans (regOld _)),
    vNext.symm.trans (frame.vectors.trans vOld), fNext.symm.trans (frame.fpsr.trans fOld),
    tNext.symm.trans (frame.threadPointer.trans tOld)⟩

theorem platform_setup (s : State) : RegisterFrame platformReserved s (runDecoded setupInstructions s) :=
  decoded_register_frame platformReserved setupInstructions s (by decide +kernel)

theorem platform_guard (s : State) : RegisterFrame platformReserved s (executeGuard s) := by
  have frame := guard_keeps_registers s
  refine ⟨?_, frame.vectors, frame.fpsr, frame.threadPointer⟩
  intro r reserved
  have exactReg : r.toNat = 18 := of_decide_eq_true reserved
  exact frame.regs r (by rw [exactReg]; decide)

theorem platform_copy (s : State) : RegisterFrame platformReserved s (runDecoded copyArguments s) :=
  decoded_register_frame platformReserved copyArguments s (by decide +kernel)

theorem platform_gcm (s : State) : RegisterFrame platformReserved s (runDecoded gcmArguments s) :=
  decoded_register_frame platformReserved gcmArguments s (by decide +kernel)

theorem platform_called (s : State) (target : BitVec 64) : RegisterFrame platformReserved s (called s target) := by
  refine ⟨?_, rfl, rfl, rfl⟩
  intro r reserved
  have exactReg : r.toNat = 18 := of_decide_eq_true reserved
  have reg : r = 18#5 := BitVec.eq_of_toNat_eq exactReg
  subst r
  rfl

theorem platform_copy_return {s t : State} (kept : Discv5.Copy.ARM64.kept t = Discv5.Copy.ARM64.kept s) :
    RegisterFrame platformReserved s t := by
  have v := congrArg State.vregs kept
  have f := congrArg State.fpsr kept
  have tp := congrArg State.tpidrEl0 kept
  refine ⟨?_, v, f, tp⟩
  intro r reserved
  have exactReg : r.toNat = 18 := of_decide_eq_true reserved
  have reg : r = 18#5 := BitVec.eq_of_toNat_eq exactReg
  subst r
  have same := congrArg (fun q : State => q.readReg64 .x18) kept
  simpa [Discv5.Copy.ARM64.kept, State.readReg64, Reg.x18] using same

theorem platform_remap (s : State) : RegisterFrame platformReserved s (executeRemap s) := by
  rw [remap_effect]
  split
  all_goals
    refine ⟨?_, rfl, rfl, rfl⟩
    intro r reserved
    have exactReg : r.toNat = 18 := of_decide_eq_true reserved
    have reg : r = 18#5 := BitVec.eq_of_toNat_eq exactReg
    subst r
    rfl

theorem platform_leave (s : State) : RegisterFrame platformReserved s (runDecoded leaveInstructions s) :=
  decoded_register_frame platformReserved leaveInstructions s (by decide +kernel)

end Discv5.MessageDecrypt.ARM64
