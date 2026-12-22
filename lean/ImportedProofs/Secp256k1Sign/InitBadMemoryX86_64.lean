import ImportedProofs.Secp256k1Sign.InitLaunchX86_64
import ImportedProofs.Secp256k1Sign.InitWitness

namespace Discv5.Init.X86_64.Example

open X86
open Crypto.X86_64 (byteView)
open Discv5.Baseline (Address)
open Crypto.Secp256k1.PublicKey.X86_64 (Image family)
open Crypto.Keccak256 (byteLength)
open RecordBuild.Change (window)

set_option maxRecDepth 64000
set_option maxHeartbeats 5000000

def args : Frame := ⟨2097152,917504,131072,393216⟩

def config := invalidExample 0

theorem invalid : config.scalar = none := by
  apply scalar_none.mpr
  unfold Imported.Secp256k1PublicKey.validScalar
  decide +kernel

def keyBase : Address := 2121728

/-- Little-endian words of the public-key constant region at offset
    0x24a8 in the Linux node. Their values are checked by the entry proof. -/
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

abbrev Routine := Crypto.Secp256k1.PublicKey.X86_64.Image

def segment (r : Routine) (i : Nat) :=
  (((family keyBase).bytes r).flatMap Array.toList)[i]!.toBitVec

def contents (j : Nat) : BitVec 8 :=
  if 2131112 ≤ j then literal (j-2131112) else
  if 2131008 ≤ j then segment (.multiply (.add (.field .sub))) (j-2131008) else
  if 2130896 ≤ j then segment (.multiply (.add (.field .add))) (j-2130896) else
  if 2129920 ≤ j then segment (.multiply (.add (.field .mul))) (j-2129920) else
  if 2129648 ≤ j then segment (.affine (.leaf .power)) (j-2129648) else
  if 2129488 ≤ j then segment (.affine .parent) (j-2129488) else
  if 2128672 ≤ j then segment (.multiply (.double .parent)) (j-2128672) else
  if 2127264 ≤ j then segment (.multiply (.add .parent)) (j-2127264) else
  if 2126752 ≤ j then segment (.multiply .main) (j-2126752) else
  if 2121728 ≤ j then segment (.main) (j-2121728) else
  if 2097152 ≤ j then (bytes .linuxNode)[j-2097152]!.toBitVec else
  if 2093200 ≤ j then labels[j-2093200]!.toBitVec else
  if 2091072 ≤ j then Discv5.Zero.X86_64.image[j-2091072]!.toBitVec else
  if j = 919722 then 48 else
  if 131072 ≤ j ∧ j < 131224 then config.byte (j-131072) else 0

def blockAt (base : Address) (n : Nat) : List Address :=
  (List.range n).map (fun j => base + BitVec.ofNat 64 j)

def locations : List Address :=
  blockAt 131072 152 ++ blockAt 919720 8 ++ blockAt 2091072 40408

def ram : Mem := ⟨locations.map fun q => (q,contents q.toNat)⟩

def cpu : Cpu :=
  {rip := 2097152,regs := {rsp := 919720,rdi := 131072,rsi := 393216},mem := ram}

theorem placed : frame cpu = args := rfl

theorem location {b i : Nat} (fit : b + i < 2^64) :
    (BitVec.ofNat 64 b + BitVec.ofNat 64 i).toNat = b + i := by
  rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]

theorem stored (q : Address) (h : q ∈ locations ∨ contents q.toNat = 0) :
    ram.read q = contents q.toNat := by
  unfold Mem.read ram
  split
  · rename_i p hp
    have same := List.find?_some hp
    have addr : p.1 = q := eq_of_beq same
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hp)
    change x = q at addr
    rw [addr]
  · rename_i hn
    rcases h with h | h
    · exact False.elim ((List.find?_eq_none.mp hn (q,contents q.toNat)
        (List.mem_map.mpr ⟨q,h,rfl⟩)) (by simp))
    · exact h.symm

theorem inside {b : Address} {j n : Nat} (hj : j < n) :
    b + BitVec.ofNat 64 j ∈ blockAt b n :=
  List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩


theorem high {b i : Nat} (lo : 2091072 ≤ b) (hi : b + i < 2131480) :
    ram.read (BitVec.ofNat 64 b + BitVec.ofNat 64 i) = contents (b + i) := by
  rw [stored,location (by omega)]
  left
  unfold locations
  apply List.mem_append_right
  have eq : BitVec.ofNat 64 b + BitVec.ofNat 64 i =
      2091072#64 + BitVec.ofNat 64 (b + i-2091072) := by
    apply BitVec.eq_of_toNat_eq
    rw [location (by omega),location (by omega)]
    omega
  rw [eq]
  exact inside (by omega)

end Discv5.Init.X86_64.Example
