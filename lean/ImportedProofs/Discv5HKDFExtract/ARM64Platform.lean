import ImportedProofs.Discv5HKDFExtract.ARM64
import Proofs.HMACSHA256.ARM64Reserved

namespace Discv5.Imported.HKDFExtract.ARM64

open Crypto.HKDFSHA256.ARM64


theorem wrapper_preserves_platform_register (s : Arm64.State) (i : Arm64.Instr)
    (member : i ∈ extractEntryCode ++ extractReturnCode) :
    (Arm64.execInstWithSvc Arm64.noSyscalls i s).readReg64 .x18 = s.readReg64 .x18 := by
  simp only [extractEntryCode, extractReturnCode, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [Arm64.execInstWithSvc, Arm64.execStp, Arm64.execLdp, Arm64.execAddSubImm,
      Arm64.evalAddrMode, Arm64.evalAddSub, Arm64.State.readReg64, Arm64.State.writeReg64,
      Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.advancePC, Arm64.State.setPC,
      Arm64.State.setMem, Arm64.State.setStatus,
      Arm64.RegFile.read, Arm64.RegFile.write]
  all_goals repeat first | rfl | split

end Discv5.Imported.HKDFExtract.ARM64
