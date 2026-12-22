import Equal.Discv5InitRISCV64
import ImportedProofs.Secp256k1Sign.InitWitness
import ImportedProofs.Secp256k1Sign.WhoUserBoundaryRISCV64

namespace Discv5.Init.RISCV64.Example

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.UserRAM
open Discv5.Reseed.RISCV64 (VirtualState PeerPlatform)
open Crypto.Secp256k1.PublicKey.RISCV64 (Image imagesAt codeRegion)
open RecordBuild.Change (window)

set_option maxRecDepth 58000
set_option maxHeartbeats 5200000

def args : Frame := ⟨2097152,917504,131072,393216⟩

def config := invalidExample 0

theorem invalid : config.scalar = none := by
  apply scalar_none.mpr
  unfold Imported.Secp256k1PublicKey.validScalar
  decide +kernel

def keyBase : Addr := 2120944

/-- Little-endian words of the public-key constant region at offset
    0x2d28 in the Linux node. Their values are checked by the entry proof. -/
def table : List Addr :=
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

def segment (r : Image) (i : Nat) :=
  (((imagesAt keyBase).bytes r).flatMap Array.toList)[i]!.toBitVec

def contents (j : Nat) : BitVec 8 :=
  if 2132504 ≤ j then literal (j-2132504) else
  if 2132304 ≤ j then segment (.multiply (.add (.field .sub))) (j-2132304) else
  if 2132064 ≤ j then segment (.multiply (.add (.field .add))) (j-2132064) else
  if 2130896 ≤ j then segment (.multiply (.add (.field .mul))) (j-2130896) else
  if 2130672 ≤ j then segment (.affine (.leaf .power)) (j-2130672) else
  if 2130544 ≤ j then segment (.affine .wrapper) (j-2130544) else
  if 2130096 ≤ j then segment (.multiply (.double .parent)) (j-2130096) else
  if 2129376 ≤ j then segment (.multiply (.add .parent)) (j-2129376) else
  if 2129024 ≤ j then segment (.multiply .main) (j-2129024) else
  if 2120944 ≤ j then segment (.main) (j-2120944) else
  if 2097152 ≤ j then (bytes .linuxNode)[j-2097152]!.toBitVec else
  if 2093872 ≤ j then labels[j-2093872]!.toBitVec else
  if 2091968 ≤ j then Discv5.Zero.RISCV64.image[j-2091968]! else
  if 131072 ≤ j ∧ j < 131224 then config.byte (j-131072) else 0

def regs : Vector Addr 32 :=
  ((((Vector.replicate 32 0).set 1 3145728).set 2 919776).set 10 131072).set 11 393216

def cpu := Discv5.RISCV64.UserRAM.start 2097152 regs (fun q => contents q.toNat)
def entered := machine cpu total

theorem initial : VirtualState flat entered cpu := virtualState cpu

theorem cpu_byte (q : Addr) (lo : q.toNat < total) : cpu.mem.read8 q = contents q.toNat := by
  simp [cpu,Discv5.RISCV64.UserRAM.start,memory,Arm64.Memory.read8,lo]

theorem text (q : Addr) (range : executable q) : (cpu.mem.perm q).x = true := by
  simp only [cpu,Discv5.RISCV64.UserRAM.start,memory,Arm64.Memory.perm,if_pos (show q.toNat < total from range.2)]
  exact decide_eq_true range.1

theorem placed : frame cpu = args := rfl

theorem location {b i : Nat} (fit : b + i < 2^64) :
    (BitVec.ofNat 64 b + BitVec.ofNat 64 i).toNat = b + i := by
  rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]


end Discv5.Init.RISCV64.Example
