import ImportedProofs.Secp256k1Sign.LinuxLinked

namespace Discv5.IDSign.RISCV64.Linux
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (Op callerInstruction)

structure Body (chunks : List (Array UInt8)) (decode : Array UInt8 → Option Op) : Prop where
  packed : ∀ chunk ∈ chunks, ChunkPacked chunk
  valid : ∀ chunk ∈ chunks, (decode chunk).any allowedOp = true
  decoded : ∀ m, UserDecodeProfile m → ∀ i < chunks.length,
    ChunkImageDecodeAt callerInstruction decode chunks m i

theorem assemble {I : Type} {images : Crypto.RISCV64.Linked.Images I}
    (rows : ∀ r, Body (images.bytes r) (images.decoder r)) : Checked images where
  packed r := (rows r).packed
  valid r := (rows r).valid
  decode r := (rows r).decoded

macro "curve_site16 " name:ident chunks:ident decoder:ident idx:num word:term:max : command =>
  `(private theorem $name (m : RegisterMachine) (profile : UserDecodeProfile m) :
        ChunkImageDecodeAt callerInstruction $decoder $chunks m $idx := by
      unfold ChunkImageDecodeAt
      dsimp only
      reseed_sail_decode16 $word in m under profile as callerInstruction
        agrees ($decoder $chunks[$idx]!))

macro "curve_site32 " name:ident chunks:ident decoder:ident idx:num word:term:max : command =>
  `(private theorem $name (m : RegisterMachine) (profile : UserDecodeProfile m) :
        ChunkImageDecodeAt callerInstruction $decoder $chunks m $idx := by
      unfold ChunkImageDecodeAt
      dsimp only
      reseed_sail_decode32 $word in m under profile as callerInstruction
        agrees ($decoder $chunks[$idx]!))

end Discv5.IDSign.RISCV64.Linux
