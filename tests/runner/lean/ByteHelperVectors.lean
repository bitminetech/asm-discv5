import Reference.Discv5ByteEqual
import Reference.Discv5Closer
import Reference.Discv5LogDistance
import Reference.Discv5LoadBE
import Reference.Discv5StoreBE
import Reference.Discv5Zero

private def prefixes : List Nat :=
  [0, 0x81, 0x8102, 0x810203, 0x81020304, 0x8102030405,
    0x810203040506, 0x81020304050607, 0x81020304050607ff]

private def bytes : List UInt8 := [0x81, 2, 3, 4, 5, 6, 7, 0xff]

#guard prefixes.zipIdx.all fun (expected, n) =>
  Discv5.LoadBE.reference (bytes.take n) == expected
#guard Discv5.LoadBE.reference [0, 0, 1] == 1
#guard Discv5.LoadBE.reference [255, 255, 255, 255, 255, 255, 255, 255] == 0xffffffffffffffff

#guard (List.range 9).all fun n =>
  Discv5.StoreBE.encode 0x81020304050607ff n == (bytes.drop (8 - n)).map UInt8.toBitVec
#guard Discv5.StoreBE.encode 1 8 == [0, 0, 0, 0, 0, 0, 0, 1]
#guard Discv5.StoreBE.encode 0xffffffffffffffff 8 == List.replicate 8 0xff

private def compareBytes (left right : List (BitVec 8)) (n : Nat) : BitVec 64 :=
  Discv5.Reference.byteEqual (fun i => left[i]?.getD 0) (fun i => right[i]?.getD 0) n

#guard compareBytes [] [] 0 == 1
#guard compareBytes [0, 0x80, 0xff] [0, 0x80, 0xff] 3 == 1
#guard compareBytes [0x80, 1, 2] [0, 1, 2] 3 == 0
#guard compareBytes [0, 1, 2] [0, 0x81, 2] 3 == 0
#guard compareBytes [0, 1, 2] [0, 1, 0x82] 3 == 0
#guard compareBytes [0, 1, 2] [0, 1, 0x82] 2 == 1

private def previousByte : Discv5.Zero.Memory := fun _ => 0x81

#guard Discv5.Zero.reference previousByte 16 0 16 == 0x81
#guard Discv5.Zero.reference previousByte 16 2 15 == 0x81
#guard Discv5.Zero.reference previousByte 16 2 16 == 0
#guard Discv5.Zero.reference previousByte 16 2 17 == 0
#guard Discv5.Zero.reference previousByte 16 2 18 == 0x81
#guard Discv5.Zero.returnPointer 16 2 == 18

-- Every bit position in the 32-byte network-order ID.
#guard Discv5.LogDistance.reference 0 0 == 0
#guard (List.range 256).all fun bit =>
  Discv5.LogDistance.reference 0 (BitVec.ofNat 256 (2 ^ bit)) == bit + 1

-- Omit equal distances, including equal nonzero candidates.
#guard Discv5.Reference.Closer.compare 0x09 0x0a 0x08 == 1
#guard Discv5.Reference.Closer.compare 0x0a 0x09 0x08 == 0
#guard Discv5.Reference.Closer.compare 0x09 0x09 0x08 == 0
