import ImportedProofs.Discv5ENRDecode.X86PointSetup
import ImportedProofs.Secp256k1Decompress.X86_64.Baseline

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

variable {fuel : Nat} {script : List ScanEvent}

theorem ScanPath.keeps_unwritable (path : ScanPath base layout a t u fuel script)
    (p : Val) (readonly : ¬a.writable p) : u.mem.read p = t.mem.read p := by
  induction path with
  | idle => rfl
  | relax _ _ ih => exact ih
  | parent run => exact run.1.keeps_unwritable p readonly
  | load _ run =>
    rw [run.memory]
    exact run.call.keeps_unwritable p readonly
  | copy run =>
    apply Eq.trans (run.memory p _) (run.call.keeps_unwritable p readonly)
    rw [← run.area]
    exact fun hit => readonly (run.entry.destinationGrant _ hit)
  | trans _ _ ih ih' => exact ih'.trans ih

def pointBase (base : Val) (layout : LinkLayout) := base + BitVec.ofInt 64 (decompressOffset layout)
def pointRegion (ptr : Val) : Region := ⟨ptr, 0x2498⟩
abbrev pointFamily := Discv5.Imported.Secp256k1Decompress.X86_64.family

structure PointImage (ptr : Val) (t : Cpu) : Prop where
  code : ∀ r, loaded ((pointFamily ptr).bytes r) ((pointFamily ptr).address r) t
  modulus : (readLimbs t.mem (ptr + 0x2308#64)).value = prime
  inverse : (t.mem.readSize .q (ptr + 0x2328#64)).toNat = 0xd838091dd2253531
  one : (readLimbs t.mem (ptr + 0x2330#64)).value = encodeMont prime 1
  r2 : (readLimbs t.mem (ptr + 0x2350#64)).value = 0x1000007a2000e90a1
  seven : (readLimbs t.mem (ptr + 0x2438#64)).value = encodeMont prime 7
  squareExponent : (readLimbs t.mem (ptr + 0x2478#64)).value = sqrtExponent
  inverseExponent : (readLimbs t.mem (ptr + 0x2458#64)).value = Discv5.Imported.Secp256k1PointAffine.inverseExponent

structure PointAuthority (ptr : Val) (a : Authority) : Prop where
  execute : ∀ r, Crypto.X86_64.Linked.CodeAuthority ((pointFamily ptr).bytes r) ((pointFamily ptr).address r) a
  read : Crypto.P256.ModPow.X86_64.Readable (pointRegion ptr) a
  fixed : ∀ p, (pointRegion ptr).Contains p → ¬a.writable p

theorem PointImage.after (img : PointImage p t) (rights : PointAuthority p a)
    (path : ScanPath base layout a t u fuel script) : PointImage p u := by
  have fit := rights.read.extent
  have same (q : Val) (inside : (pointRegion p).Contains q) :=
    path.keeps_unwritable q (rights.fixed q inside)
  have limbs (j : Nat) (inside : j + 32 ≤ 0x2498) :
      readLimbs u.mem (p + BitVec.ofNat 64 j) = readLimbs t.mem (p + BitVec.ofNat 64 j) := by
    apply read_limbs_of_agreement t.mem u.mem (regionSlice (pointRegion p) j 32)
      (regionSlice_valid _ _ _ fit inside) (by change 32 ≤ 32; decide)
    exact fun q hit => same q (regionSlice_inside _ _ _ fit inside q hit)
  have word := read_word_of_agreement t.mem u.mem (pointRegion p) fit same 0x2328 (by decide : 0x2328 + 8 ≤ 0x2498)
  exact ⟨fun r => path.keeps_code (rights.execute r) (img.code r),
    (congrArg _ (limbs 0x2308 (by decide))).trans img.modulus, (congrArg BitVec.toNat word).trans img.inverse,
    (congrArg _ (limbs 0x2330 (by decide))).trans img.one,
    (congrArg _ (limbs 0x2350 (by decide))).trans img.r2,
    (congrArg _ (limbs 0x2438 (by decide))).trans img.seven,
    (congrArg _ (limbs 0x2478 (by decide))).trans img.squareExponent,
    (congrArg _ (limbs 0x2458 (by decide))).trans img.inverseExponent⟩

end Discv5.ENRDecode.X86_64
