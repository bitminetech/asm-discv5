import Models.Discv5ByteEqualImage
import Models.Discv5LoadBEImage
import Models.Discv5StoreBEImage

private def printImage (symbol : String) (isa : String) (data : List UInt8) : IO Unit :=
  IO.println s!"{isa} {symbol} {String.intercalate " " (data.map toString)}"

private def printImages (symbol : String) (arm64 : List (BitVec 32))
    (x86_64 riscv64 : List UInt8) : IO Unit := do
  printImage symbol "arm64" <| arm64.flatMap fun word =>
    (List.range 4).map fun i => UInt8.ofNat (word.toNat >>> (i * 8))
  printImage symbol "x86_64" x86_64
  printImage symbol "riscv64" riscv64

def main : IO Unit := do
  printImages "discv5_equal" Discv5.Model.ByteEqual.Image.arm64Words
    Discv5.Model.ByteEqual.Image.x86_64Bytes Discv5.Model.ByteEqual.Image.riscv64Bytes
  printImages "discv5_load_be" Discv5.LoadBE.Image.arm64Words
    (Discv5.LoadBE.Image.x86_64Bytes.map fun b => UInt8.ofNat b.toNat)
    (Discv5.LoadBE.Image.riscv64Bytes.map fun b => UInt8.ofNat b.toNat)
  printImages "discv5_store_be" Discv5.StoreBE.Image.arm64
    Discv5.StoreBE.Image.x86_64.toList Discv5.StoreBE.Image.riscv64.toList
