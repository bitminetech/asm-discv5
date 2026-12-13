import ImportedProofs.Secp256k1PointAffine.RISCV64.EntryGrants
import ImportedProofs.Secp256k1PointAffine.RISCV64.View
import ImportedProofs.Secp256k1PointAffine.Arithmetic

namespace Discv5.Imported.Secp256k1PointAffine.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Loaded)
open Crypto.Baseline (Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion stackRegion_slice regionSlice regionSlice_inside)
open Crypto.P256.ModPow.RISCV64 (Readable Writable)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.Keccak256 (byteLength)

def callStack (s : CPU) : Region := stackRegion (s.reg 2) 384
def callOutput (s : CPU) : Region := ⟨s.reg 10, 64⟩
def callInput (s : CPU) : Region := ⟨s.reg 11, 96⟩
def callImage (s : CPU) : Region := ⟨s.pc, 0x918⟩
def fieldRecord (s : CPU) : Region := regionSlice (callImage s) modulusOffset 72
def exponentRecord (s : CPU) : Region := regionSlice (callImage s) exponentOffset 32

def codeRegion (base : Addr) (r : Image) : Region :=
  ⟨(familyAt base).address r, byteLength ((familyAt base).bytes r) + 2⟩

def scope (s : CPU) : BorrowScope where
  shared p := (callInput s).Contains p ∨ (callImage s).Contains p
  exclusive p := (callStack s).Contains p ∨ (callOutput s).Contains p

structure WrapperEntry (s : CPU) : Prop where
  image : Loaded (familyAt s.pc) s.mem
  imageValid : (callImage s).Valid
  codeExecutable : ∀ r, s.mem.canExec (codeRegion s.pc r).base (codeRegion s.pc r).bytes = true
  codeAligned : s.pc.toNat % 2 = 0
  stackRead : Readable s.mem (callStack s)
  stackWrite : Writable s.mem (callStack s)
  outputRead : Readable s.mem (callOutput s)
  outputWrite : Writable s.mem (callOutput s)
  input : Readable s.mem (callInput s)
  field : Readable s.mem (fieldRecord s)
  exponent : Readable s.mem (exponentRecord s)
  stackSize : 384 ≤ (s.reg 2).toNat
  stackAlignment : (s.reg 2).toNat % 16 = 0
  returnAligned : (s.reg 1).toNat % 2 = 0
  stackPoint : (callStack s).Disjoint (callInput s)
  stackOutput : (callStack s).Disjoint (callOutput s)
  stackCode : (callStack s).Disjoint (callImage s)
  outputPoint : (callOutput s).Disjoint (callInput s)
  outputCode : (callOutput s).Disjoint (callImage s)
  fieldValue : (readLimbs s.mem (fieldRecord s).base).value = prime
  n0Value : (s.mem.read64 ((fieldRecord s).base + 32#64)).toNat = 0xd838091dd2253531
  montOne : (readLimbs s.mem ((fieldRecord s).base + 40#64)).value = 0x1000003d1
  exponentValue : (readLimbs s.mem (exponentRecord s).base).value = inverseExponent
  xReduced : (readLimbs s.mem (callInput s).base).value < prime
  yReduced : (readLimbs s.mem ((callInput s).base + 32#64)).value < prime
  zReduced : (readLimbs s.mem ((callInput s).base + 64#64)).value < prime

theorem WrapperEntry.exec {s : CPU} (c : WrapperEntry s) : CodeGrants instructions s.pc s := by
  refine ⟨c.codeAligned, (allPerm_true_iff _ (·.x) _ _).mpr ?_⟩
  intro i hi
  have grant := (allPerm_true_iff _ (·.x) _ _).mp (c.codeExecutable .wrapper)
  have fits : i < (codeRegion s.pc .wrapper).bytes := by
    change i < byteLength instructions + 2
    omega
  exact grant i fits

private theorem entry_area {s : CPU} : s.reg 2 - 176#64 = (callStack s).base + 208#64 := by
  have equal := stackRegion_slice (s.reg 2) 384 208 176 (by decide)
  exact (congrArg Region.base equal).symm

theorem WrapperEntry.data {s : CPU} (c : WrapperEntry s) :
    Crypto.X25519.Invert.RISCV64.DataGrants entry s := by
  apply entry_grants
  · intro i
    rw [entry_area, BitVec.add_assoc, ← show BitVec.ofNat 64 208 = 208#64 from rfl, ← BitVec.ofNat_add]
    exact c.stackWrite.window (208 + (64 + 8 * i.val)) (by omega) (by change _ ≤ 384; have := i.isLt; omega)
  · intro i
    rw [entry_area, BitVec.add_assoc, ← show BitVec.ofNat 64 208 = 208#64 from rfl, ← BitVec.ofNat_add]
    exact c.stackWrite.window (208 + (32 + 8 * i.val)) (by omega) (by change _ ≤ 384; have := i.isLt; omega)

end Discv5.Imported.Secp256k1PointAffine.RISCV64
