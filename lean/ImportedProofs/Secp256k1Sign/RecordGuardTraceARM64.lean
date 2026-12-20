import ImportedProofs.Secp256k1Sign.RecordGuardARM64

namespace Discv5.RecordBuild.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

set_option maxRecDepth 40000
set_option maxHeartbeats 2300000

theorem payload_events (s : State) :
    decodedEvents payloadGuard s =
      [observation (s.pc) (s.pc + 4) s.sp s.sp,
       observation (s.pc + 4) (s.pc + 4 + 4) s.sp s.sp,
       observation (s.pc + 4 + 4) (s.pc + 4 + 4 + 4) s.sp s.sp,
       observation (s.pc + 4 + 4 + 4) (s.pc + 4 + 4 + 4 + 4) s.sp s.sp,
       observation (s.pc + 4 + 4 + 4 + 4) (runDecoded payloadGuard s).pc s.sp (runDecoded payloadGuard s).sp] := by
  rfl

theorem record_events (s : State) :
    decodedEvents recordGuard s =
      [observation (s.pc) (s.pc + 4) s.sp s.sp,
       observation (s.pc + 4) (s.pc + 4 + 4) s.sp s.sp,
       observation (s.pc + 4 + 4) (s.pc + 4 + 4 + 4) s.sp s.sp,
       observation (s.pc + 4 + 4 + 4) (s.pc + 4 + 4 + 4 + 4) s.sp s.sp,
       observation (s.pc + 4 + 4 + 4 + 4) (s.pc + 4 + 4 + 4 + 4 + 4) s.sp s.sp,
       observation (s.pc + 4 + 4 + 4 + 4 + 4) (runDecoded recordGuard s).pc s.sp (runDecoded recordGuard s).sp] := by
  rfl

end Discv5.RecordBuild.ARM64
