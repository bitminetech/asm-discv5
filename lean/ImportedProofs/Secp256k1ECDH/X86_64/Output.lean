import ImportedProofs.Secp256k1ECDH.X86_64.Publish
import ImportedProofs.Secp256k1PublicKey.ARM64.Output

namespace Discv5.Imported.Secp256k1ECDH.X86_64

open Secp256k1PublicKey (encodeCoordinates)
open X86
open Crypto.X86_64 (byteView byteView_read64 byteView_write byteView_write64)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Discv5.Imported.Secp256k1PublicKey.ARM64 (compressedAt compressed_written reverseWords)

private theorem tag_byte_view (m : Mem) (a v : Val) :
    byteView (m.writeSize .b a v) = (byteView m).write8 a (v.setWidth 8) := by
  simp [Mem.writeSize, Size.bytes, Mem.writeN, byteView_write]

set_option maxRecDepth 12000 in
set_option linter.unusedSimpArgs false in
theorem published_bytes (s : Cpu)
    (keepsX : readLimbs (taggedMemory s) (s.regs.get .rsp + 224#64) =
      readLimbs s.mem (s.regs.get .rsp + 224#64)) :
    compressedAt (byteView (publishedMemory s)) (s.regs.get .r12) =
      encodeCoordinates (readLimbs s.mem (s.regs.get .rsp + 224#64)).value
        (readLimbs s.mem (s.regs.get .rsp + 256#64)).value := by
  have words (m : Mem) (p : Val) :
      readLimbs m p = Crypto.P256.ModAdd.ARM64.readLimbs (byteView m) p := by
    simp only [readLimbs, Crypto.P256.ModAdd.ARM64.readLimbs, byteView_read64]
  rw [words, words] at keepsX
  rw [words, words]
  let out := s.regs.get .r12
  let x := Crypto.P256.ModAdd.ARM64.readLimbs (byteView s.mem) (s.regs.get .rsp + 224#64)
  let y := Crypto.P256.ModAdd.ARM64.readLimbs (byteView s.mem) (s.regs.get .rsp + 256#64)
  let xt := Crypto.P256.ModAdd.ARM64.readLimbs (byteView (taggedMemory s)) (s.regs.get .rsp + 224#64)
  have tagged : byteView (taggedMemory s) =
      (byteView s.mem).write8 out (((y.low &&& 1#64) ||| 2#64).setWidth 8) := by
    simp only [taggedMemory, tag_byte_view, tagValue, byteView_read64, out, y]
    rfl
  have formed : byteView (publishedMemory s) =
      Crypto.P256.ModAdd.ARM64.writeLimbs (byteView (taggedMemory s)) (out + 1#64) (reverseWords xt) := by
    simp only [publishedMemory, reversedLimb, byteView_write64, byteView_read64,
      Crypto.P256.ModAdd.ARM64.writeLimbs, Crypto.HMACSHA256.ARM64.writeWords, Crypto.P256.ModAdd.ARM64.wordAt,
      reverseWords, Crypto.P256.ModAdd.ARM64.readLimbs, xt, out, BitVec.add_assoc, BitVec.reduceAdd]
    rfl
  rw [formed, show xt = x from keepsX, tagged]
  exact compressed_written (byteView s.mem) out x y

end Discv5.Imported.Secp256k1ECDH.X86_64
