import ImportedProofs.Secp256k1PublicKey.ARM64.DispatchTrace
import ImportedProofs.Secp256k1PublicKey.ARM64.Prepare
import ImportedProofs.Secp256k1PublicKey.ARM64.Output

namespace Discv5.Imported.Secp256k1PublicKey.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Secp256k1PointAdd.ARM64 (publicWalk)

private def coordinateLedger : List (List (BitVec 5)) :=
  [13, 17, 20] :: List.replicate 4 [13, 14, 17, 20] ++ [[17, 20]]

private def prepareLedger : List (List (BitVec 5)) :=
  [[15, 20], [15, 20], [20], [17, 20]] ++ coordinateLedger ++ coordinateLedger ++
    [[17, 20]] ++ coordinateLedger ++ [[0, 20], [0, 1, 20], [0, 1, 2, 20]]

private def publishLedger : List (List (BitVec 5)) :=
  List.replicate 4 [20] ++ List.replicate 3 [15, 20] ++ List.replicate 7 [15] ++ [[]]

set_option maxRecDepth 18000 in
private theorem prepare_checked : publicWalk [20] prepareMul prepareLedger = true := by decide +kernel

private theorem affine_checked : publicWalk [20] prepareAffine [[0, 20], [0, 1, 20]] = true := by decide +kernel

set_option maxRecDepth 18000 in
private theorem publish_checked : publicWalk [20] publish publishLedger = true := by decide +kernel

theorem prepare_trace_public {base : BitVec 64} {s t : State}
    (same : PublicRegisters [20] s t) (pc : s.pc = base + 0x74#64)
    (loadS : (program base).CodeLoaded s.mem) (loadT : (program base).CodeLoaded t.mem)
    (liveS : (runDecoded prepareMul s).status = .Running) (liveT : (runDecoded prepareMul t).status = .Running) :
    decodedEvents prepareMul s = decodedEvents prepareMul t ∧
      PublicRegisters [0, 1, 2, 20] (runDecoded prepareMul s) (runDecoded prepareMul t) :=
  public_fragment argument_code.1 prepare_checked same pc loadS loadT liveS liveT

theorem affine_args_trace_public {base : BitVec 64} {s t : State}
    (same : PublicRegisters [20] s t) (pc : s.pc = base + 0xe0#64)
    (loadS : (program base).CodeLoaded s.mem) (loadT : (program base).CodeLoaded t.mem)
    (liveS : (runDecoded prepareAffine s).status = .Running) (liveT : (runDecoded prepareAffine t).status = .Running) :
    decodedEvents prepareAffine s = decodedEvents prepareAffine t ∧
      PublicRegisters [0, 1, 20] (runDecoded prepareAffine s) (runDecoded prepareAffine t) :=
  public_fragment argument_code.2 affine_checked same pc loadS loadT liveS liveT

theorem publication_trace_public {base : BitVec 64} {s t : State}
    (same : PublicRegisters [20] s t) (pc : s.pc = base + 0xec#64)
    (loadS : (program base).CodeLoaded s.mem) (loadT : (program base).CodeLoaded t.mem)
    (liveS : (runDecoded publish s).status = .Running) (liveT : (runDecoded publish t).status = .Running) :
    decodedEvents publish s = decodedEvents publish t ∧
      PublicRegisters [] (runDecoded publish s) (runDecoded publish t) :=
  public_fragment publish_code.1 publish_checked same pc loadS loadT liveS liveT

end Discv5.Imported.Secp256k1PublicKey.ARM64
