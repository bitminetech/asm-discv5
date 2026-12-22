import ImportedProofs.Secp256k1Sign.WhoLateRISCV64
import ImportedProofs.Secp256k1Sign.WhoAttachRISCV64
import ImportedProofs.Secp256k1Sign.WhoBeginRISCV64
import ImportedProofs.Secp256k1Sign.RecordTraceRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary wrapperObservations scalarTrace scalar_observations)

set_option maxRecDepth 70000
set_option maxHeartbeats 11000000

inductive Segment where
  | findRequest
  | found
  | pending
  | drawKey
  | publicKey
  | key
  | copyLocal
  | copyRemote
  | derive
  | derived
  | sign
  | signed
  | copyPoint
  | install
  | drawIV
  | copyId
  | storeCounter
  | drawTail
  | attach
  | copyRecord
  | message
  | encode
  | encoded
  | send
  | copyNonce
  | resend
  | exit

def Segment.part : Segment → Block
  | .findRequest => .args .findRequest
  | .found => .test .found
  | .pending => .test .pending
  | .drawKey => .args .drawKey
  | .publicKey => .args .publicKey
  | .key => .test .key
  | .copyLocal => .args .copyLocal
  | .copyRemote => .args .copyRemote
  | .derive => .args .derive
  | .derived => .test .derived
  | .sign => .args .sign
  | .signed => .test .signed
  | .copyPoint => .args .copyPoint
  | .install => .args .install
  | .drawIV => .args .drawIV
  | .copyId => .args .copyId
  | .storeCounter => .args .storeCounter
  | .drawTail => .args .drawTail
  | .attach => .test .attach
  | .copyRecord => .args .copyRecord
  | .message => .args .message
  | .encode => .args .encode
  | .encoded => .test .encoded
  | .send => .args .send
  | .copyNonce => .args .copyNonce
  | .resend => .args .resend
  | .exit => .exit

def Segment.ops : Segment → List Instruction
  | .findRequest => prepare
  | .found => [foundTest]
  | .pending => pendingTest
  | .drawKey => drawArgs .key
  | .publicKey => publicArgs
  | .key => [keyTest]
  | .copyLocal => copyLocalArgs
  | .copyRemote => copyRemoteArgs
  | .derive => deriveArgs
  | .derived => [derivedTest]
  | .sign => signArgs
  | .signed => [signedTest]
  | .copyPoint => copyPointArgs
  | .install => installArgs
  | .drawIV => drawArgs .iv
  | .copyId => copyIdArgs
  | .storeCounter => storeCounterArgs
  | .drawTail => drawArgs .suffix
  | .attach => attachArgs ++ [sequenceTest]
  | .copyRecord => copyRecordArgs
  | .message => messageArgs
  | .encode => encodeArgs
  | .encoded => [encodedTest]
  | .send => sendArgs
  | .copyNonce => copyNonceArgs
  | .resend => resendArgs
  | .exit => RecordChange.RISCV64.exitOps

theorem Segment.scalar (b : Segment) (l : LinkLayout) :
    (block l b.part).map (fun site => aesInstruction (site.encoding.width, site.instr)) =
      b.ops.map (some ∘ ordinary) ∧
    (block l b.part).map (·.encoding.width) = b.ops.map (·.bytes) := by
  cases b <;> cases l <;> exact ⟨rfl,rfl⟩

theorem Segment.observed (b : Segment) (l : LinkLayout) (s : CPU) :
    wrapperObservations s (block l b.part) = scalarTrace s b.ops :=
  scalar_observations s (b.scalar l).1 (b.scalar l).2

end Discv5.OnWhoareyou.RISCV64
