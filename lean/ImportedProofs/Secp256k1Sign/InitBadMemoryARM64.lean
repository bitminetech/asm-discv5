import Equal.Discv5InitARM64
import ImportedProofs.Secp256k1Sign.InitWitness

namespace Discv5.Init.ARM64.Example

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Crypto.Secp256k1.PublicKey.ARM64 (Image imagesAt)
open RecordBuild.Change (window)

set_option maxRecDepth 56000
set_option maxHeartbeats 4200000

def args : Frame := ⟨2097152,917504,131072,393216⟩

def plan : LeafPlan args := ⟨.linuxNode,⟨by decide,by decide⟩,by decide⟩

def config := invalidExample 0

theorem invalid : config.scalar = none := by
  apply scalar_none.mpr
  unfold Imported.Secp256k1PublicKey.validScalar
  decide +kernel

def keyBase : Address := 2121024

/-- Little-endian words of the public-key constant region at offset
    0x1b50 in the Linux node. Their values are checked by the entry proof. -/
def table : List Address :=
  [0xfffffffefffffc2f, 0xffffffffffffffff,
   0xffffffffffffffff, 0xffffffffffffffff,
   0xd838091dd2253531, 0x00000001000003d1,
   0x0000000000000000, 0x0000000000000000,
   0x0000000000000000, 0x000007a2000e90a1,
   0x0000000000000001, 0x0000000000000000,
   0x0000000000000000, 0xbfd25e8cd0364141,
   0xbaaedce6af48a03b, 0xfffffffffffffffe,
   0xffffffffffffffff, 0x4b0dff665588b13f,
   0x402da1732fc9bebf, 0x4551231950b75fc4,
   0x0000000000000001, 0x0000000000000000,
   0x896cf21467d7d140, 0x741496c20e7cf878,
   0xe697f5e45bcd07c6, 0x9d671cd581c69bc5,
   0xd7362e5a487e2097, 0x231e295329bc66db,
   0x979f48c033fd129c, 0x9981e643e9089f48,
   0xb15ea6d2d3dbabe2, 0x8dfc5d5d1f1dc64d,
   0x70b6b59aac19c136, 0xcf3f851fd4a582d6,
   0x0000001500005025, 0x0000000000000000,
   0x0000000000000000, 0x0000000000000000,
   0x0000000700001ab7, 0x0000000000000000,
   0x0000000000000000, 0x0000000000000000,
   0xfffffffefffffc2d, 0xffffffffffffffff,
   0xffffffffffffffff, 0xffffffffffffffff]

def literal (k : Nat) := Action.littleByte table[k/8]! (k%8)

def segment (r : Image) (i : Nat) := (imagesAt keyBase r).code[i]!

def contents (j : Nat) : BitVec 8 :=
  if 2128016 ≤ j then literal (j-2128016) else
  if 2127920 ≤ j then segment (.multiply (.add (.field .sub))) (j-2127920) else
  if 2127824 ≤ j then segment (.multiply (.add (.field .add))) (j-2127824) else
  if 2126928 ≤ j then segment (.affine (.leaf .multiply)) (j-2126928) else
  if 2126672 ≤ j then segment (.affine (.leaf .exponentiate)) (j-2126672) else
  if 2126528 ≤ j then segment (.affine .wrapper) (j-2126528) else
  if 2125936 ≤ j then segment (.multiply (.double .parent)) (j-2125936) else
  if 2124976 ≤ j then segment (.multiply (.add .parent)) (j-2124976) else
  if 2124608 ≤ j then segment (.multiply .main) (j-2124608) else
  if 2121024 ≤ j then segment (.main) (j-2121024) else
  if 2097152 ≤ j then (bytes .linuxNode)[j-2097152]!.toBitVec else
  if 2093408 ≤ j then labels[j-2093408]!.toBitVec else
  if 2091200 ≤ j then (Discv5.Zero.ARM64.program 2091200).code[j-2091200]! else
  if 131072 ≤ j then config.byte (j-131072) else 0

def ram : Memory :=
  ⟨fun q => some (some (if 1048576 ≤ q.toNat then Perm.rx else
    ⟨true,true,false,false,true⟩),contents q.toNat)⟩

def cpu : State :=
  ((({pc := 2097152, sp := 919760, mem := ram} : State).writeReg64 .x0 131072).writeReg64
    .x1 393216).writeReg64 .lr 3145728

theorem placed : frame cpu = args := rfl

theorem location {b i : Nat} (fit : b + i < 2^64) :
    (BitVec.ofNat 64 b + BitVec.ofNat 64 i).toNat = b + i := by
  rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]

end Discv5.Init.ARM64.Example
