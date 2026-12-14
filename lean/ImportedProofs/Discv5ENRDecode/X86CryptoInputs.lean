import ImportedProofs.Discv5ENRDecode.X86CryptoReplay
import ImportedProofs.Discv5ENRDecode.X86VerifyCall

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)


open Crypto.X86_64 (Event)
open Discv5.Copy.X86_64 (readBytes)
open Crypto.Kzg.FrFromDigest (digest_words_value digestAt digestValue)
open Discv5.Imported.Secp256k1Decompress.X86_64 (inputTag inputX)

variable {base : Val} {layout : LinkLayout} {a b child : Authority} {s t u v w z : Cpu}
  {key : ByteArray} {one two : List Event}

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

private theorem point_arguments (t : Cpu) :
    let bytes := (readBytes t.mem (t.regs.get .rdi) 33).map UInt8.ofBitVec
    inputTag t = (bytes.headD 0).toNat ∧ inputX t = EthLib.Base.ByteOrder.ofBE bytes.tail := by
  dsimp only
  rw [readBytes, List.map_cons, List.headD_cons, List.tail_cons, copied_octets]
  rw [inputX, digest_words_value]
  simp only [digestValue, digestAt, Vector.toList_mk]
  exact ⟨rfl, rfl⟩

theorem PointCall.public_inputs (l : PointCall base layout a child s t u key one)
    (r : PointCall base layout b child v w z key two) (regs : s.regs = v.regs) :
    Discv5.Imported.Secp256k1Decompress.X86_64.SamePublic (enterPoint base layout t) (enterPoint base layout w) := by
  have first := point_arguments (enterPoint base layout t)
  have last := point_arguments (enterPoint base layout w)
  dsimp only at first last
  rw [l.boundary.input, ← publishedKey, l.keyBytes] at first
  rw [r.boundary.input, ← publishedKey, r.keyBytes] at last
  exact ⟨l.boundary.start.trans r.boundary.start.symm,
    l.boundary.sp.trans ((by rw [callSlot, callSlot, regs] : callSlot s = callSlot v).trans r.boundary.sp.symm),
    l.boundary.input.trans ((by rw [compressedPtr, compressedPtr, outputBase, outputBase, regs] :
      compressedPtr s = compressedPtr v).trans r.boundary.input.symm),
    l.boundary.output.trans ((by rw [pointPtr, pointPtr, regs] : pointPtr s = pointPtr v).trans r.boundary.output.symm),
    l.boundary.ret.trans r.boundary.ret.symm, first.1.trans last.1.symm, first.2.trans last.2.symm⟩

open Discv5.Imported.Secp256k1Verify.X86_64 (nativeInput)

private theorem verifier_public_arguments {x y : Cpu} {p back : Val}
    (l : VerifyBoundary p back s x) (r : VerifyBoundary p back v y) (regs : s.regs = v.regs)
    (args : nativeInput x = nativeInput y) :
    Discv5.Imported.Secp256k1Verify.X86_64.SamePublic x y := by
  rw [nativeInput, nativeInput, Discv5.Imported.Secp256k1Verify.Input.mk.injEq] at args
  exact ⟨l.ip.trans r.ip.symm, by simp only [l.sp, r.sp, callSlot, regs],
    by simp only [l.key, r.key, compressedPtr, outputBase, regs],
    by simp only [l.digest, r.digest, digestPtr, workPtr, regs],
    by simp only [l.signature, r.signature, signaturePtr, regs],
    by simp only [l.output, r.output, verdictPtr, workPtr, regs],
    l.ret.trans r.ret.symm, args.1, args.2.1, args.2.2.1, args.2.2.2.1, args.2.2.2.2⟩

theorem VerifyStep.public_inputs (l : VerifyStep base layout a child s t u one)
    (r : VerifyStep base layout b child v w z two) (regs : s.regs = v.regs)
    (args : nativeInput (verifyChild base layout t) = nativeInput (verifyChild base layout w)) :
    Discv5.Imported.Secp256k1Verify.X86_64.SamePublic (verifyChild base layout t) (verifyChild base layout w) :=
  verifier_public_arguments l.boundary r.boundary regs args

end Discv5.ENRDecode.X86_64
