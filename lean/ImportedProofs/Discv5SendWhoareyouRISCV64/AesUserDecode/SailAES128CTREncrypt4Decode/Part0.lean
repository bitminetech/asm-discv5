import Models.RISCV64SailDecodeAES
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.SendWhoareyou.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000
set_option linter.unusedSimpArgs false

private theorem agreeCons {P : Nat → Prop} {start : Nat} {starts : List Nat}
    (h : P start) (hs : ∀ off ∈ starts, P off) :
    ∀ off ∈ start :: starts, P off := by
  intro off hoff
  rcases List.mem_cons.mp hoff with rfl | hmem
  · exact h
  · exact hs off hmem

private theorem agrees_0 (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0x0 := by
  reseed_sail_decode16 (0x7159#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0x0)

private theorem agrees_1 (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0x1 := by
  reseed_sail_decode16 (0xe006#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0x1)

private theorem agrees_2 (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0x2 := by
  reseed_sail_decode16 (0xe422#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0x2)

private theorem agrees_3 (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0x3 := by
  reseed_sail_decode16 (0xe826#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0x3)

private theorem agrees_4 (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0x4 := by
  reseed_sail_decode16 (0xec4a#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0x4)

private theorem agrees_5 (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0x5 := by
  reseed_sail_decode16 (0xf04e#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0x5)

private theorem agrees_6 (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0x6 := by
  reseed_sail_decode16 (0xf452#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0x6)

private theorem agrees_7 (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0x7 := by
  reseed_sail_decode16 (0xf856#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0x7)

private theorem agrees_8 (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0x8 := by
  reseed_sail_decode16 (0xfc5a#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0x8)

private theorem agrees_9 (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0x9 := by
  reseed_sail_decode16 (0xe0de#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0x9)

private theorem agrees_a (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0xa := by
  reseed_sail_decode16 (0xe4e2#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0xa)

private theorem agrees_b (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0xb := by
  reseed_sail_decode16 (0xe8e6#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0xb)

private theorem agrees_c (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0xc := by
  reseed_sail_decode16 (0xecea#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0xc)

private theorem agrees_d (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0xd := by
  reseed_sail_decode16 (0xf0ee#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0xd)

private theorem agrees_e (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0xe := by
  reseed_sail_decode16 (0x84aa#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0xe)

private theorem agrees_f (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0xf := by
  reseed_sail_decode16 (0x892e#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0xf)

private theorem agrees_10 (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0x10 := by
  reseed_sail_decode16 (0x854a#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0x10)

private theorem agrees_11 (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0x11 := by
  reseed_sail_decode32 (0x1597#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0x11)

private theorem agrees_12 (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0x12 := by
  reseed_sail_decode32 (0xf5658593#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0x12)

private theorem agrees_13 (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0x13 := by
  reseed_sail_decode32 (0x86000ef#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0x13)

private theorem agrees_14 (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0x14 := by
  reseed_sail_decode16 (0x4281#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0x14)

private theorem agrees_15 (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0x15 := by
  reseed_sail_decode32 (0x590333#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0x15)

private theorem agrees_16 (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0x16 := by
  reseed_sail_decode32 (0x33383#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0x16)

private theorem agrees_17 (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0x17 := by
  reseed_sail_decode32 (0x548e33#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0x17)

private theorem agrees_18 (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0x18 := by
  reseed_sail_decode32 (0xe3e83#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0x18)

private theorem agrees_19 (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0x19 := by
  reseed_sail_decode32 (0x1d3c3b3#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0x19)

private theorem agrees_1a (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0x1a := by
  reseed_sail_decode32 (0x733023#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0x1a)

private theorem agrees_1b (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0x1b := by
  reseed_sail_decode16 (0x2a1#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0x1b)

private theorem agrees_1c (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0x1c := by
  reseed_sail_decode32 (0x4000f13#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0x1c)

private theorem agrees_1d (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0x1d := by
  reseed_sail_decode32 (0xffe2e1e3#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0x1d)

private theorem agrees_1e (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0x1e := by
  reseed_sail_decode16 (0x4985#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0x1e)

private theorem agrees_1f (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0x1f := by
  reseed_sail_decode16 (0x854a#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0x1f)

private theorem agrees_20 (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0x20 := by
  reseed_sail_decode32 (0x4da000ef#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0x20)

private theorem agrees_21 (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0x21 := by
  reseed_sail_decode16 (0x854a#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0x21)

private theorem agrees_22 (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0x22 := by
  reseed_sail_decode32 (0x699593#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0x22)

private theorem agrees_23 (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0x23 := by
  reseed_sail_decode16 (0x95a6#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0x23)

private theorem agrees_24 (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0x24 := by
  reseed_sail_decode32 (0xff698613#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0x24)

private theorem agrees_25 (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0x25 := by
  reseed_sail_decode32 (0xc03633#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0x25)

private theorem agrees_26 (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0x26 := by
  reseed_sail_decode16 (0x60e#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0x26)

private theorem agrees_27 (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0x27 := by
  reseed_sail_decode32 (0x1297#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0x27)

private theorem agrees_28 (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0x28 := by
  reseed_sail_decode32 (0xf0c28293#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0x28)

private theorem agrees_29 (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0x29 := by
  reseed_sail_decode16 (0x9616#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0x29)

private theorem agrees_2a (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0x2a := by
  reseed_sail_decode32 (0x1db000ef#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0x2a)

private theorem agrees_2b (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0x2b := by
  reseed_sail_decode16 (0x985#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0x2b)

private theorem agrees_2c (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0x2c := by
  reseed_sail_decode16 (0x42a9#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0x2c)

private theorem agrees_2d (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0x2d := by
  reseed_sail_decode32 (0xfd32fbe3#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0x2d)

private theorem agrees_2e (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0x2e := by
  reseed_sail_decode16 (0x854a#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0x2e)

private theorem agrees_2f (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0x2f := by
  reseed_sail_decode32 (0x1597#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0x2f)

private theorem agrees_30 (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0x30 := by
  reseed_sail_decode32 (0xefc58593#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0x30)

private theorem agrees_31 (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0x31 := by
  reseed_sail_decode32 (0x24000ef#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0x31)

private theorem agrees_32 (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0x32 := by
  reseed_sail_decode16 (0x6082#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0x32)

private theorem agrees_33 (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0x33 := by
  reseed_sail_decode16 (0x6422#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0x33)

private theorem agrees_34 (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0x34 := by
  reseed_sail_decode16 (0x64c2#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0x34)

private theorem agrees_35 (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0x35 := by
  reseed_sail_decode16 (0x6962#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0x35)

private theorem agrees_36 (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0x36 := by
  reseed_sail_decode16 (0x7982#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0x36)

private theorem agrees_37 (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0x37 := by
  reseed_sail_decode16 (0x7a22#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0x37)

private theorem agrees_38 (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0x38 := by
  reseed_sail_decode16 (0x7ac2#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0x38)

private theorem agrees_39 (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0x39 := by
  reseed_sail_decode16 (0x7b62#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0x39)

private theorem agrees_3a (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0x3a := by
  reseed_sail_decode16 (0x6b86#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0x3a)

private theorem agrees_3b (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0x3b := by
  reseed_sail_decode16 (0x6c26#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0x3b)

private theorem agrees_3c (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0x3c := by
  reseed_sail_decode16 (0x6cc6#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0x3c)

private theorem agrees_3d (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0x3d := by
  reseed_sail_decode16 (0x6d66#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0x3d)

private theorem agrees_3e (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0x3e := by
  reseed_sail_decode16 (0x7d86#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0x3e)

private theorem agrees_3f (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0x3f := by
  reseed_sail_decode16 (0x6165#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0x3f)

private theorem agrees_40 (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s 0x40 := by
  reseed_sail_decode16 (0x8082#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions[idx]!) 0x40)

def aes128ctrencrypt4DecodeStarts0 : List Nat := [0x0, 0x1, 0x2, 0x3, 0x4, 0x5, 0x6, 0x7, 0x8, 0x9, 0xa, 0xb, 0xc, 0xd, 0xe, 0xf, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x18, 0x19, 0x1a, 0x1b, 0x1c, 0x1d, 0x1e, 0x1f, 0x20, 0x21, 0x22, 0x23, 0x24, 0x25, 0x26, 0x27, 0x28, 0x29, 0x2a, 0x2b, 0x2c, 0x2d, 0x2e, 0x2f, 0x30, 0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x38, 0x39, 0x3a, 0x3b, 0x3c, 0x3d, 0x3e, 0x3f, 0x40]

theorem aes128ctrencrypt4DecodePart0 (s : RegisterMachine) (profile : UserDecodeProfile s)
    (off : Nat) (h : off ∈ aes128ctrencrypt4DecodeStarts0) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_0 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_1 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_2 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_3 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_4 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_5 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_6 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_7 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_8 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_9 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_a s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_b s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_c s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_d s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_e s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_f s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_10 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_11 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_12 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_13 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_14 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_15 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_16 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_17 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_18 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_19 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_1a s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_1b s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_1c s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_1d s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_1e s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_1f s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_20 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_21 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_22 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_23 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_24 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_25 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_26 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_27 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_28 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_29 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_2a s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_2b s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_2c s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_2d s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_2e s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_2f s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_30 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_31 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_32 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_33 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_34 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_35 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_36 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_37 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_38 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_39 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_3a s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_3b s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_3c s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_3d s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_3e s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_3f s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s) (agrees_40 s profile) (
      (by simp))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) off h

end Discv5.SendWhoareyou.RISCV64
