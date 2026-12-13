import ImportedProofs.Secp256k1LiftX.RISCV64.Linked
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1LiftX.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000
set_option linter.unusedSimpArgs false

private abbrev chunks := (images 0).bytes .lift
private abbrev decoder := (images 0).decoder .lift
private abbrev Certificate := ChunkImageDecodeAt callerInstruction decoder chunks

private theorem decode160 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 160 := by
  have native : chunks[160]! = #[239, 0, 128, 118] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x768000ef#32) in m under profile as callerInstruction
    agrees (decoder #[239, 0, 128, 118])

private theorem decode161 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 161 := by
  have native : chunks[161]! = #[136, 16] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x1088#16) in m under profile as callerInstruction
    agrees (decoder #[136, 16])

private theorem decode162 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 162 := by
  have native : chunks[162]! = #[140, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x008c#16) in m under profile as callerInstruction
    agrees (decoder #[140, 0])

private theorem decode163 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 163 := by
  have native : chunks[163]! = #[144, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x0090#16) in m under profile as callerInstruction
    agrees (decoder #[144, 0])

private theorem decode164 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 164 := by
  have native : chunks[164]! = #[238, 134] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x86ee#16) in m under profile as callerInstruction
    agrees (decoder #[238, 134])

private theorem decode165 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 165 := by
  have native : chunks[165]! = #[239, 0, 208, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x02d000ef#32) in m under profile as callerInstruction
    agrees (decoder #[239, 0, 208, 2])

private theorem decode166 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 166 := by
  have native : chunks[166]! = #[6, 119] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7706#16) in m under profile as callerInstruction
    agrees (decoder #[6, 119])

private theorem decode167 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 167 := by
  have native : chunks[167]! = #[166, 119] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x77a6#16) in m under profile as callerInstruction
    agrees (decoder #[166, 119])

private theorem decode168 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 168 := by
  have native : chunks[168]! = #[70, 120] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7846#16) in m under profile as callerInstruction
    agrees (decoder #[70, 120])

private theorem decode169 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 169 := by
  have native : chunks[169]! = #[230, 120] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x78e6#16) in m under profile as callerInstruction
    agrees (decoder #[230, 120])

private theorem decode170 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 170 := by
  have native : chunks[170]! = #[130, 114] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7282#16) in m under profile as callerInstruction
    agrees (decoder #[130, 114])

private theorem decode171 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 171 := by
  have native : chunks[171]! = #[51, 71, 87, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x00574733#32) in m under profile as callerInstruction
    agrees (decoder #[51, 71, 87, 0])

private theorem decode172 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 172 := by
  have native : chunks[172]! = #[162, 114] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x72a2#16) in m under profile as callerInstruction
    agrees (decoder #[162, 114])

private theorem decode173 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 173 := by
  have native : chunks[173]! = #[179, 199, 87, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x0057c7b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 199, 87, 0])

private theorem decode174 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 174 := by
  have native : chunks[174]! = #[194, 114] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x72c2#16) in m under profile as callerInstruction
    agrees (decoder #[194, 114])

private theorem decode175 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 175 := by
  have native : chunks[175]! = #[51, 72, 88, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x00584833#32) in m under profile as callerInstruction
    agrees (decoder #[51, 72, 88, 0])

private theorem decode176 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 176 := by
  have native : chunks[176]! = #[226, 114] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x72e2#16) in m under profile as callerInstruction
    agrees (decoder #[226, 114])

private theorem decode177 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 177 := by
  have native : chunks[177]! = #[179, 200, 88, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x0058c8b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 200, 88, 0])

private theorem decode178 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 178 := by
  have native : chunks[178]! = #[93, 143] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x8f5d#16) in m under profile as callerInstruction
    agrees (decoder #[93, 143])

private theorem decode179 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 179 := by
  have native : chunks[179]! = #[51, 104, 24, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x01186833#32) in m under profile as callerInstruction
    agrees (decoder #[51, 104, 24, 1])

def Lift08Indexes : List Nat := [160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179]

theorem Lift08Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Lift08Indexes) : Certificate m i := by
  simp only [Lift08Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact decode160 m profile
  · exact decode161 m profile
  · exact decode162 m profile
  · exact decode163 m profile
  · exact decode164 m profile
  · exact decode165 m profile
  · exact decode166 m profile
  · exact decode167 m profile
  · exact decode168 m profile
  · exact decode169 m profile
  · exact decode170 m profile
  · exact decode171 m profile
  · exact decode172 m profile
  · exact decode173 m profile
  · exact decode174 m profile
  · exact decode175 m profile
  · exact decode176 m profile
  · exact decode177 m profile
  · exact decode178 m profile
  · exact decode179 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1LiftX.RISCV64
