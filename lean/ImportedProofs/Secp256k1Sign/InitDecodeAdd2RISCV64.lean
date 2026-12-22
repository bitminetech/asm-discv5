import Proofs.Secp256k1Decompress.RISCVLinked
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Init.RISCV64.Expand

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)
open Crypto.Secp256k1.Decompress.RISCV64

set_option maxRecDepth 1000000
set_option maxHeartbeats 100000000
set_option linter.unusedSimpArgs false

private abbrev chunks := (imagesAt 0).bytes (.lift (.field .add))
private abbrev decoder := (imagesAt 0).decoder (.lift (.field .add))

theorem userAdd2 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (lo : 64 ≤ i) (hi : i < 66) :
    ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  have member : i ∈ [64, 65] := by
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  simp only [List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | ⟨⟩
  · have native : chunks[64]! = #[1, 69] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x4501#16) in m under profile as callerInstruction
      agrees (decoder #[1, 69])
  · have native : chunks[65]! = #[130, 128] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x8082#16) in m under profile as callerInstruction
      agrees (decoder #[130, 128])
  · contradiction

end Discv5.Init.RISCV64.Expand
