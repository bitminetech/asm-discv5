import ImportedProofs.Discv5ENRDecode.RISCV64.ExpandBounds
import ImportedProofs.Secp256k1PointAffine.RISCV64.View

namespace Discv5.ENRDecode.RISCV64.Expand
open Crypto.RISCV64 (CPU Addr Reg Access Memory)
open Crypto.RISCV64.Linked (Loaded Replay)
open Crypto.Baseline (Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_valid regionSlice_inside)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.P256.ModPow.RISCV64 (Readable Writable)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (allPerm_true_iff caller_region_contains_offset caller_outside_delta)
set_option maxHeartbeats 5500000
set_option maxRecDepth 35000

open Discv5.Imported.Secp256k1PointAffine.RISCV64
  (scopedView view_octets view_scoped view_rights view_loaded view_readable view_writable view_executable
    view_perm view_lazy scopedPerm)

def stack (s : CPU) : Region := stackRegion (s.reg 2) 816
def linked (s : CPU) : Region := ⟨s.pc, 0x2b58⟩
def source (s : CPU) : Region := ⟨s.reg 10, 33⟩

def destination (s : CPU) : Region := ⟨s.reg 11, 64⟩

structure Entry (s : CPU) : Prop where
  loaded : Loaded (images s.pc) s.mem
  executable : ∀ r, CodeGrants ((images s.pc).bytes r) ((images s.pc).address r) s
  room : 816 ≤ (s.reg 2).toNat
  aligned : (s.reg 2).toNat % 16 = 0
  stackRead : Readable s.mem (stack s)
  stackWrite : Writable s.mem (stack s)
  inputValid : (source s).Valid
  inputRead : ∀ p, (source s).Contains p → s.mem.canRead p 1 = true
  imageRead : Readable s.mem (linked s)
  stackImage : (stack s).Disjoint (linked s)
  outputImage : (destination s).Disjoint (linked s)
  outLink : ¬ (linked s).Contains (s.reg 1)
  linkEven : (s.reg 1).toNat % 2 = 0
  outputWrite : Writable s.mem (destination s)
  stackInput : (stack s).Disjoint (source s)
  stackOutput : (stack s).Disjoint (destination s)
  outputInput : (destination s).Disjoint (source s)
  keyAligned : (s.reg 10).toNat % 8 = 0

def scope (s : CPU) : BorrowScope where
  shared p := (linked s).Contains p ∨ (source s).Contains p
  exclusive p := (stack s).Contains p ∨ (destination s).Contains p

noncomputable def borrowedView (s : CPU) : CPU := scopedView (scope s) s

open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Secp256k1.PointAdd (prime)
open Crypto.Secp256k1.Decompress.RISCV64 (Image)
structure LiftTable (s : CPU) : Prop where
  modulus : (readLimbs s.mem (s.pc + 0x29c8#64)).value = prime
  inverse : (s.mem.read64 (s.pc + 0x29e8#64)).toNat = 0xd838091dd2253531
  r2 : (readLimbs s.mem (s.pc + 0x2a10#64)).value = 0x1000007a2000e90a1
  seven : (readLimbs s.mem (s.pc + 0x2af8#64)).value = 0x700001ab7
  one : (readLimbs s.mem (s.pc + 0x29f0#64)).value = 0x1000003d1
  exponent : (readLimbs s.mem (s.pc + 0x2b38#64)).value = Crypto.Secp256k1.LiftX.exponent

structure CallableEntry (s : CPU) : Prop where
  geometry : Entry s
  fetch : ∀ r, s.mem.canExec (fetchRegion s.pc r).base (fetchRegion s.pc r).bytes = true
  constants : LiftTable s
  inverseExponent : (readLimbs s.mem (s.pc + 0x2b18#64)).value = Crypto.Secp256k1.PointAffine.exponent

theorem Entry.code_within {s : CPU} (h : Entry s) (r : Image) (i : Nat)
    (fits : i < (fetchRegion s.pc r).bytes) :
    (linked s).Contains ((images s.pc).address r + BitVec.ofNat 64 i) :=
  Expand.code_within h.imageRead.extent r i fits

theorem CallableEntry.in_view {s : CPU} (c : CallableEntry s) : CallableEntry (borrowedView s) := by
  classical
  have h := c.geometry
  have f (r : Image) : (borrowedView s).mem.canExec (fetchRegion s.pc r).base (fetchRegion s.pc r).bytes = true := by
    apply view_executable (c.fetch r)
    intro i hi
    exact .inl (.inl (h.code_within r i hi))
  have execute r : Crypto.Poly1305.RISCV64.CodeGrants ((images s.pc).bytes r)
      ((images s.pc).address r) (borrowedView s) := by
    refine ⟨(h.executable r).align, ?_⟩
    apply (allPerm_true_iff _ _ _ _).mpr
    intro i hi
    exact (allPerm_true_iff _ _ _ _).mp (f r) i (by
      change i < byteLength ((images s.pc).bytes r) + 2
      omega)
  have read (p : Addr) (held : (scope s).protected p) (grant : s.mem.canRead p 1 = true) : (borrowedView s).mem.canRead p 1 = true := by
    change (scopedView (scope s) s).mem.canRead p 1 = true
    simp [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
      view_perm, view_lazy, scopedPerm, held]
    simpa [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree, Arm64.Perm.r] using grant
  refine ⟨⟨view_loaded h.loaded, execute, h.room, h.aligned,
    view_readable h.stackRead (fun _ hit => .inr (.inl hit)), view_writable h.stackWrite (fun _ hit => .inl hit),
    h.inputValid, (fun p hit => read p (.inl (.inr hit)) (h.inputRead p hit)),

    view_readable h.imageRead (fun _ hit => .inl (.inl hit)), h.stackImage, h.outputImage,
    h.outLink, h.linkEven, view_writable h.outputWrite (fun _ hit => .inr hit), h.stackInput, h.stackOutput,
    h.outputInput, h.keyAligned⟩, f, ⟨c.constants.modulus, c.constants.inverse, c.constants.r2,
      c.constants.seven, c.constants.one, c.constants.exponent⟩, c.inverseExponent⟩

end Discv5.ENRDecode.RISCV64.Expand
