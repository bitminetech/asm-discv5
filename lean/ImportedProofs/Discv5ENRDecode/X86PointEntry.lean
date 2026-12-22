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
def pointStack (s : Cpu) := stackRegion (callSlot s) 688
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
  inputAligned : (compressedPtr s).toNat % 8 = 0
  outputAligned : (pointPtr s).toNat % 8 = 0
  room : 688 ≤ (callSlot s).toNat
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

open Crypto.Secp256k1
open Crypto.Secp256k1.Decompress.X86_64 (Invocation inputBuffer outputBuffer stackBuffer returnBuffer
  modulusTable sevenTable exponentTable affineModulusTable affineExponentTable liftBase affineBase)
open Crypto.ARM64.Imported (caller_region_contains_offset)

theorem PointBoundary.scope (b : PointBoundary p back s t) :
    Expand.scope t = pointScope p s := by
  unfold Expand.scope inputBuffer outputBuffer stackBuffer returnBuffer Expand.linked
  rw [b.start,b.input,b.output,b.sp]
  rfl

theorem PointAuthority.at_offset (code : PointAuthority p a) (i : Nat) (fits : i < 0x2498) :
    canonical (p + BitVec.ofNat 64 i) = true :=
  (code.read.read _ (caller_region_contains_offset _ code.read.extent _ fits)).1

theorem PointAuthority.slice (code : PointAuthority p a) (i n : Nat) (fits : i + n ≤ 0x2498) :
    let r := regionSlice (pointRegion p) i n
    ModPow.X86_64.Readable r a ∧ ∀ q, r.Contains q → (pointRegion p).Contains q := by
  have within := regionSlice_inside _ i n code.read.extent fits
  exact ⟨⟨regionSlice_valid _ i n code.read.extent fits, fun q hit => code.read.read q (within q hit)⟩,within⟩

set_option maxHeartbeats 550000 in
set_option maxRecDepth 26000 in
set_option linter.unusedSimpArgs false in
theorem PointBoundary.entry (b : PointBoundary p back s t) (place : PointPlacement p s a)
    (img : PointImage p t) (aligned : (callSlot s).toNat % 16 = 8)
    (target : canonical back = true) (external : ¬(pointRegion p).Contains back) :
    Expand.Entry t a := by
  have src : inputBuffer t = pointInput s := by rw [inputBuffer,b.input]; rfl
  have dst : outputBuffer t = pointOutput s := by rw [outputBuffer,b.output]; rfl
  have stk : stackBuffer t = pointStack s := by rw [stackBuffer,b.sp]; rfl
  have ret : returnBuffer t = pointLink s := by rw [returnBuffer,b.sp]; rfl
  have mod := place.code.slice 0x2308 104 (by decide)
  have sev := place.code.slice 0x2438 32 (by decide)
  have exp := place.code.slice 0x2478 32 (by decide)
  have inv := place.code.slice 0x2458 32 (by decide)
  have power := place.code.slice 7504 (Crypto.Keccak256.byteLength Crypto.Secp256k1.ModPow.X86_64.instructions) (by decide +kernel)
  have mul := place.code.slice 7776 (Crypto.Keccak256.byteLength Crypto.Ed25519.ScalarMulImage.X86_64.instructions) (by decide +kernel)
  have outside : ¬(Expand.linked t).Contains (returnPC t) := by
    rw [Expand.linked,b.start,b.ret]
    exact external
  refine ⟨?_,by rw [Expand.linked,b.start]; exact place.code.read.extent,outside⟩
  rw [b.start]
  refine ⟨b.start,b.live,by rw [b.sp]; exact place.room,by rw [b.sp]; exact aligned,
    show canonical (returnPC t) = true from b.ret.symm ▸ target,
    place.code.at_offset 4016 (by decide),place.code.at_offset 7344 (by decide),
    place.code.at_offset 34 (by decide),place.code.at_offset 56 (by decide),?_,?_,?_,
    by rw [src]; exact place.inputAligned,by rw [dst]; exact place.outputAligned,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,img.code,place.code.execute,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp only [src,dst,stk,ret,modulusTable,sevenTable,exponentTable,
    affineModulusTable,affineExponentTable,LiftX.X86_64.modulusTable,
    LiftX.X86_64.sevenTable,LiftX.X86_64.exponentTable,PointAffine.X86_64.modulusTable,
    PointAffine.X86_64.exponentTable,LiftX.X86_64.powerBase,PointAffine.X86_64.powerBase,
    ModPow.X86_64.childCodeRegion,ModPow.X86_64.codeRegion,Crypto.Ed25519.ScalarMul.X86_64.codeRegion,
    liftBase,affineBase,BitVec.add_assoc]
  · exact place.code.at_offset 7504 (by decide)
  · intro i
    have bound : ∀ j, 4016 + LiftX.X86_64.linkOffset j < 0x2498 := by decide +kernel
    rw [← BitVec.ofNat_add]
    exact place.code.at_offset (4016 + LiftX.X86_64.linkOffset i) (bound i)
  · intro i
    have bound : ∀ j, 4016 + LiftX.X86_64.targetOffset j < 0x2498 := by decide +kernel
    rw [← BitVec.ofNat_add]
    exact place.code.at_offset (4016 + LiftX.X86_64.targetOffset i) (bound i)
  · exact ⟨place.input.extent,place.input.read⟩
  · exact ⟨place.output.extent,place.output.write⟩
  · exact ⟨place.read.extent,place.read.read⟩
  · exact ⟨place.write.extent,place.write.write⟩
  · exact ⟨place.link.extent,place.link.read⟩
  · exact mod.1
  · exact exp.1
  · exact sev.1
  · exact fun q h => place.separate q (.inl h.1) (.inr (.inl (sev.2 q h.2)))
  · exact fun q h => place.separate q (.inr h.1) (.inr (.inl (sev.2 q h.2)))
  · exact fun q h => place.separate q (.inl h.1) (.inl h.2)
  · exact place.distinct
  · exact fun q h => place.separate q (.inl h.1) (.inr (.inl (mod.2 q h.2)))
  · exact fun q h => place.separate q (.inl h.1) (.inr (.inl (exp.2 q h.2)))
  · exact fun q h => place.separate q (.inl h.1) (.inr (.inr h.2))
  · exact fun q h => place.separate q (.inr h.1) (.inr (.inr h.2))
  · exact fun q h => place.separate q (.inr h.1) (.inr (.inl (mod.2 q h.2)))
  · exact fun q h => place.separate q (.inr h.1) (.inr (.inl (exp.2 q h.2)))
  · exact fun q h => place.separate q (.inr h.1) (.inl h.2)
  · exact power.1.extent
  · exact mul.1.extent
  · exact img.modulus
  · exact img.inverse
  · exact img.one
  · exact img.r2
  · exact img.seven
  · exact img.squareExponent
  · exact place.code.at_offset 7504 (by decide)
  · exact place.code.at_offset (7344 + 79) (by decide)
  · exact mod.1
  · exact inv.1
  · exact fun q h => place.separate q (.inl h.1) (.inr (.inl (mod.2 q h.2)))
  · exact fun q h => place.separate q (.inl h.1) (.inr (.inl (inv.2 q h.2)))
  · exact fun q h => place.separate q (.inr h.1) (.inr (.inl (mod.2 q h.2)))
  · exact fun q h => place.separate q (.inr h.1) (.inr (.inl (inv.2 q h.2)))
  · exact power.1.extent
  · exact mul.1.extent
  · exact img.modulus
  · exact img.inverse
  · exact img.one
  · exact img.inverseExponent

end Discv5.ENRDecode.X86_64
