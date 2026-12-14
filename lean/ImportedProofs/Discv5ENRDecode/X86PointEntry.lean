import ImportedProofs.Discv5ENRDecode.X86PointImage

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

open Crypto.Baseline (Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.P256.ModPow.X86_64 (Readable Writable read_limbs_of_agreement read_word_of_agreement)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.P256.ModPow (encodeMont)
open Discv5.Imported.Secp256k1LiftX (prime sqrtExponent)
open Rlp.Reference (Record)

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000



variable {p : Val} {extent : Nat}

abbrev PointRead := Crypto.P256.ModPow.X86_64.Readable
def pointInput (s : Cpu) : Region := ⟨compressedPtr s, 33⟩
def pointOutput (s : Cpu) : Region := ⟨pointPtr s, 64⟩
def pointLink (s : Cpu) : Region := ⟨callSlot s, 8⟩
def pointStack (s : Cpu) := stackRegion (callSlot s) 656
def pointScope (p : Val) (s : Cpu) : BorrowScope where
  shared q := (pointInput s).Contains q ∨ (pointRegion p).Contains q ∨ (pointLink s).Contains q
  exclusive q := (pointStack s).Contains q ∨ (pointOutput s).Contains q

structure PointPlacement (p : Val) (s : Cpu) (a : Authority) : Prop where
  code : PointAuthority p a
  input : PointRead (pointInput s) a
  output : Writable (pointOutput s) a
  read : PointRead (pointStack s) a
  write : Writable (pointStack s) a
  link : PointRead (pointLink s) a
  room : 656 ≤ (callSlot s).toNat
  separate : ∀ q, (pointScope p s).exclusive q → ¬(pointScope p s).shared q
  distinct : (pointStack s).Disjoint (pointOutput s)
  rights : ScopedAuthority (pointScope p s) a

structure PointBoundary (p back : Val) (s t : Cpu) : Prop where
  start : t.rip = p
  input : t.regs.get .rdi = compressedPtr s
  output : t.regs.get .rsi = pointPtr s
  sp : t.regs.get .rsp = callSlot s
  ret : returnPC t = back
  live : t.ms = none

variable {back : Val}

theorem PointBoundary.scope (b : PointBoundary p back s t) : Discv5.Imported.Secp256k1Decompress.X86_64.scope t = pointScope p s := by
  unfold Discv5.Imported.Secp256k1Decompress.X86_64.scope Discv5.Imported.Secp256k1Decompress.X86_64.input Discv5.Imported.Secp256k1Decompress.X86_64.output Discv5.Imported.Secp256k1Decompress.X86_64.stack Discv5.Imported.Secp256k1Decompress.X86_64.link Discv5.Imported.Secp256k1Decompress.X86_64.linked
  rw [b.start, b.input, b.output, b.sp]; rfl

theorem PointBoundary.entry (b : PointBoundary p back s t) (place : PointPlacement p s a)
    (img : PointImage p t) (aligned : (callSlot s).toNat % 16 = 8)
    (target : canonical back = true) (external : ¬(pointRegion p).Contains back) :
    Discv5.Imported.Secp256k1Decompress.X86_64.Entry t a := by
  have input : Discv5.Imported.Secp256k1Decompress.X86_64.input t = pointInput s := by rw [Discv5.Imported.Secp256k1Decompress.X86_64.input, b.input]; rfl
  have output : Discv5.Imported.Secp256k1Decompress.X86_64.output t = pointOutput s := by rw [Discv5.Imported.Secp256k1Decompress.X86_64.output, b.output]; rfl
  have link : Discv5.Imported.Secp256k1Decompress.X86_64.link t = pointLink s := by rw [Discv5.Imported.Secp256k1Decompress.X86_64.link, b.sp]; rfl
  have stack : Discv5.Imported.Secp256k1Decompress.X86_64.stack t = pointStack s := by rw [Discv5.Imported.Secp256k1Decompress.X86_64.stack, b.sp]; rfl
  have code : Discv5.Imported.Secp256k1Decompress.X86_64.linked t = pointRegion p := by rw [Discv5.Imported.Secp256k1Decompress.X86_64.linked, b.start]; rfl
  constructor
  · exact b.live
  · rw [b.start]; exact img.code
  · rw [b.start]; exact place.code.execute
  · rw [code]; exact place.code.read
  · rw [input]; exact place.input
  · rw [output]; exact place.output
  · rw [stack]; exact place.read
  · rw [stack]; exact place.write
  · rw [link]; exact place.link
  · rw [b.sp]; exact place.room
  · rw [b.sp]; exact aligned
  · rw [stack, input]; exact fun q hit => place.separate q (.inl hit.1) (.inl hit.2)
  · rw [stack, output]; exact place.distinct
  · rw [stack, code]; exact fun q hit => place.separate q (.inl hit.1) (.inr (.inl hit.2))
  · rw [output, input]; exact fun q hit => place.separate q (.inr hit.1) (.inl hit.2)
  · rw [output, code]; exact fun q hit => place.separate q (.inr hit.1) (.inr (.inl hit.2))
  · rw [output, link]; exact fun q hit => place.separate q (.inr hit.1) (.inr (.inr hit.2))
  · rw [b.ret]; exact target
  · rw [code, b.ret]; exact external
  · rw [Discv5.Imported.Secp256k1Decompress.X86_64.globalField, b.start]; exact img.modulus
  · rw [Discv5.Imported.Secp256k1Decompress.X86_64.globalField, b.start, BitVec.add_assoc]; exact img.inverse
  · rw [Discv5.Imported.Secp256k1Decompress.X86_64.globalField, b.start, BitVec.add_assoc]; exact img.one
  · rw [Discv5.Imported.Secp256k1Decompress.X86_64.globalField, b.start, BitVec.add_assoc]; exact img.r2
  · rw [b.start]; exact img.seven
  · rw [b.start]; exact img.squareExponent
  · rw [b.start]; exact img.inverseExponent

end Discv5.ENRDecode.X86_64
