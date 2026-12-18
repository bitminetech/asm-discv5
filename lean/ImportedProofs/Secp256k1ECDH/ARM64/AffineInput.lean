import ImportedProofs.Secp256k1ECDH.ARM64.AffineStack

namespace Discv5.Imported.Secp256k1ECDH.ARM64

open Arm64 (State)
open Crypto.ARM64.Linked (Word)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Secp256k1PointAffine.ARM64 (callInput)
open Secp256k1PointDouble (prime montgomeryPoint)
open Secp256k1PointMul (Accumulates)
open Secp256k1PointMul.ARM64 (ValueAt)
open Secp256k1LiftX (ProjectivePoint)
open Discv5.DeriveKeys (encodedPeer)

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000

structure AffineInput (s u t : State) (p : ProjectivePoint) : Prop where
  frame : StackFrame s t
  saved : ∀ q, (spilled s).Contains q → t.mem.cells q = u.mem.cells q
  x : (readLimbs t.mem (callInput t).base).value < prime
  y : (readLimbs t.mem ((callInput t).base + 32#64)).value < prime
  z : (readLimbs t.mem ((callInput t).base + 64#64)).value < prime
  computed : Accumulates (encodedPeer p) (scalarWords s).value
    (montgomeryPoint (readLimbs t.mem (callInput t).base).value
      (readLimbs t.mem ((callInput t).base + 32#64)).value
      (readLimbs t.mem ((callInput t).base + 64#64)).value)

theorem affine_input {s u v t : State} {p} (h : Entry s) (result : Product s u v p)
    (call : AffineCall s.pc v t) : AffineInput s u t p := by
  have slots := affine_stack h result call
  have loc : callInput t = productSlot s := slots.input
  have same (off : Nat) (_fit : off + 32 ≤ 96) :
      (readLimbs t.mem ((callInput t).base + BitVec.ofNat 64 off)).value =
      ValueAt v.mem ((productSlot s).base + BitVec.ofNat 64 off) := by
    rw [call.memory, loc]
    rfl
  have frame : StackFrame s t := by
    intro q apart
    rw [call.memory]
    exact result.frame q apart
  have keep (q : Word) (hit : (spilled s).Contains q) : t.mem.cells q = u.mem.cells q := by
    rw [call.memory]
    exact result.saved q hit
  have sx := same 0 (by decide)
  simp only [BitVec.add_zero] at sx
  have sy := same 32 (by decide)
  have sz := same 64 (by decide)
  refine ⟨frame, keep, ?_, ?_, ?_, ?_⟩
  · rw [sx]; exact result.reduced.x
  · rw [sy]; exact result.reduced.y
  · rw [sz]; exact result.reduced.z
  · rw [sx, sy, sz]; exact result.computed

end Discv5.Imported.Secp256k1ECDH.ARM64
