import Proofs.Discv5SessionPutARM64InputStable
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

theorem original_readback (s : State)
    (keyApart : ∀ j < 2, ∀ k < 8, ∀ off ∈ [72,80],
      ¬Discv5.Zero.ARM64.Within (s.readReg64 (.gpr 23)+BitVec.ofNat 64 off) 8
        (s.readReg64 (.gpr 22)+BitVec.ofNat 64 (8*j)+BitVec.ofNat 64 k))
    (clockApart : ∀ k < 8, ∀ off ∈ [72,80,88,96,104],
      ¬Discv5.Zero.ARM64.Within (s.readReg64 (.gpr 23)+BitVec.ofNat 64 off) 8
        (s.readReg64 (.gpr 28)+24#64+BitVec.ofNat 64 k)) :
    (finalWriteMem s).read64 (s.readReg64 (.gpr 23)+72#64) = s.mem.read64 (s.readReg64 (.gpr 21)) ∧
    (finalWriteMem s).read64 (s.readReg64 (.gpr 23)+80#64) = s.mem.read64 (s.readReg64 (.gpr 21)+8#64) ∧
    (finalWriteMem s).read64 (s.readReg64 (.gpr 23)+88#64) = s.mem.read64 (s.readReg64 (.gpr 22)) ∧
    (finalWriteMem s).read64 (s.readReg64 (.gpr 23)+96#64) = s.mem.read64 (s.readReg64 (.gpr 22)+8#64) ∧
    (finalWriteMem s).read64 (s.readReg64 (.gpr 23)+64#64) = saturatedMarker (s.mem.read64 (s.readReg64 (.gpr 28)+24#64)) ∧
    (finalWriteMem s).read64 (s.readReg64 (.gpr 23)+104#64) = 0#64 := by
  obtain ⟨k0,k1,k2,k3⟩ := key_readback s
  obtain ⟨marker,counter⟩ := scalar_readback s
  have stable := second_key_source_stable s keyApart
  have x0 : (firstKeyMem s).read64 (s.readReg64 (.gpr 22)) = s.mem.read64 (s.readReg64 (.gpr 22)) := by
    simpa using stable 0 (by decide)
  have x1 : (firstKeyMem s).read64 (s.readReg64 (.gpr 22)+8#64) = s.mem.read64 (s.readReg64 (.gpr 22)+8#64) := by
    simpa using stable 1 (by decide)
  exact ⟨k0,k1,k2.trans x0,k3.trans x1,marker.trans (congrArg saturatedMarker (clock_source_stable s clockApart)),counter⟩
end Discv5.SessionPut.ARM64
