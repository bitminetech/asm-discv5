import ImportedProofs.Secp256k1Sign.DatagramRestoreRISCV64
import ImportedProofs.Secp256k1Sign.RecordTraceRISCV64

namespace Discv5.OnDatagram.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary wrapperObservations scalarTrace scalar_observations)

set_option maxRecDepth 70000
set_option maxHeartbeats 11000000

inductive Segment where
  | entry
  | family
  | clear
  | packet
  | decode
  | status
  | message
  | afterMessage
  | challenge
  | afterChallenge
  | exit

def Segment.part : Segment → Block
  | .entry => .entry
  | .family => .family
  | .clear => .clear
  | .packet => .packet
  | .decode => .decode
  | .status => .status
  | .message => .message
  | .afterMessage => .afterMessage
  | .challenge => .challenge
  | .afterChallenge => .afterChallenge
  | .exit => .exit

def Segment.ops : Segment → List Instruction
  | .entry => prepare
  | .family => familyTest
  | .clear => OnDatagram.RISCV64.clear
  | .packet => packetArgs
  | .decode => decodeArgs
  | .status => [statusTest]
  | .message => resetArgs
  | .afterMessage => [skipMessage]
  | .challenge => testChallenge
  | .afterChallenge => [skipChallenge]
  | .exit => RecordChange.RISCV64.exitOps

theorem Segment.scalar (b : Segment) (l : LinkLayout) :
    (block l b.part).map (fun site => aesInstruction (site.encoding.width, site.instr)) =
      b.ops.map (some ∘ ordinary) ∧
    (block l b.part).map (·.encoding.width) = b.ops.map (·.bytes) := by
  cases b <;> cases l <;> exact ⟨rfl,rfl⟩

theorem Segment.observed (b : Segment) (l : LinkLayout) (s : CPU) :
    wrapperObservations s (block l b.part) = scalarTrace s b.ops :=
  scalar_observations s (b.scalar l).1 (b.scalar l).2

end Discv5.OnDatagram.RISCV64
