import ImportedProofs.Secp256k1ECDH.ARM64.AffineReturn

namespace Discv5.Imported.Secp256k1ECDH.ARM64

open Arm64 (State)
open Crypto.ARM64.Linked (Word)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Secp256k1PointAffine.ARM64 (callOutput)
open Secp256k1PublicKey (validScalar encodeCoordinates)
open Discv5.DeriveKeys (Input ECDH child_arithmetic)

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
attribute [local irreducible] Secp256k1PointAffine.affine

def publicationBytes (t : State) :=
  encodeCoordinates (readLimbs t.mem (t.sp + 224#64)).value
    (readLimbs t.mem (t.sp + 256#64)).value

structure ReadyToPublish (s u t : State) (i : Input) : Prop where
  pc : t.pc = s.pc + 0xb0#64
  sp : t.sp = s.sp - 384#64
  dest : t.readReg64 .x20 = s.readReg64 .x2
  live : t.status = .Running
  frame : StackFrame s t
  saved : ∀ q, (spilled s).Contains q → t.mem.cells q = u.mem.cells q
  secret : ECDH i 0 (some ⟨(publicationBytes t).toArray⟩)

theorem ready_to_publish {s u v w t : State} {p} {i : Input}
    (h : Entry s) (result : Product s u v p) (call : AffineCall s.pc v w)
    (returned : AffineReturned w t) (lift : i.lift = some p)
    (key : (scalarWords s).value = i.scalar) (valid : validScalar i.scalar) :
    ReadyToPublish s u t i := by
  have slots := affine_stack h result call
  have data := affine_input h result call
  have mul := data.computed
  rw [key] at mul
  have answer := (child_arithmetic lift valid mul).2
  have actual := returned.coordinates
  have sp : t.sp = v.sp := by
    rw [returned.sp, call.stack]
  have dst : (callOutput w).base = t.sp + 224#64 := by
    rw [sp]
    exact call.output
  rw [dst, BitVec.add_assoc, show 224#64 + 32#64 = 256#64 from rfl] at actual
  refine ⟨returned.pc.trans slots.continuation, sp.trans result.sp,
    returned.dest.trans (call.dest.trans result.dest), returned.live, ?_, ?_, ?_⟩
  · intro q apart
    exact (returned.frame q (fun hit => apart (h.substack slots.scratch (by decide) q hit))
      (fun hit => apart (h.substack slots.output (by decide) q hit))).trans (data.frame q apart)
  · intro q saved
    have area : spilled s = regionSlice (stack s) 1216 96 := spilled_slice s
    exact (returned.frame q
      (fun hit => h.separate slots.scratch area (by decide) (by decide) q ⟨hit, saved⟩)
      (fun hit => h.separate slots.output area (by decide) (by decide) q ⟨hit, saved⟩)).trans
      (data.saved q saved)
  · unfold publicationBytes
    rw [← actual] at answer
    exact answer

end Discv5.Imported.Secp256k1ECDH.ARM64
