import ImportedProofs.Secp256k1ECDH.X86_64.AffineReturn

namespace Discv5.Imported.Secp256k1ECDH.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Secp256k1PointAffine.X86_64 (callOutput)
open Secp256k1PublicKey (validScalar encodeCoordinates)
open Discv5.DeriveKeys (Input ECDH child_arithmetic)

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
attribute [local irreducible] Secp256k1PointAffine.affine

def publicationBytes (t : Cpu) :=
  encodeCoordinates (readLimbs t.mem (t.regs.get .rsp + 224#64)).value
    (readLimbs t.mem (t.regs.get .rsp + 256#64)).value

structure ReadyToPublish (s u t : Cpu) (i : Input) : Prop where
  pc : t.rip = s.rip + 0xd2#64
  sp : t.regs.get .rsp = s.regs.get .rsp - 344#64
  dest : t.regs.get .r12 = s.regs.get .rdx
  live : t.ms = none
  frame : StackFrame s t
  saved : ∀ q, (saveRegion s).Contains q → t.mem.read q = u.mem.read q
  secret : ECDH i 0 (some ⟨(publicationBytes t).toArray⟩)

theorem ready_to_publish {s u v w t : Cpu} {a : Authority} {p} {i : Input}
    (h : Entry s a) (result : Product s u v p) (call : AffineCall s.rip v w)
    (returned : AffineReturned w t) (lift : i.lift = some p)
    (key : (scalarWords s).value = i.scalar) (valid : validScalar i.scalar) :
    ReadyToPublish s u t i := by
  have slots := affine_stack h result call
  have data := affine_input h result call
  have mul := data.computed
  rw [key] at mul
  have answer := (child_arithmetic lift valid mul).2
  have actual := returned.coordinates
  have sp : t.regs.get .rsp = v.regs.get .rsp := by
    rw [returned.sp, call.stack, BitVec.sub_add_cancel]
  have dst : (callOutput w).base = t.regs.get .rsp + 224#64 := by
    rw [sp]
    exact call.output
  rw [dst, BitVec.add_assoc, show 224#64 + 32#64 = 256#64 from rfl] at actual
  refine ⟨returned.pc.trans slots.continuation, sp.trans result.sp,
    returned.dest.trans (call.dest.trans result.dest), returned.live, ?_, ?_, ?_⟩
  · intro q apart
    exact (returned.frame q (fun hit => apart (h.substack slots.scratch (by decide) q hit))
      (fun hit => apart (h.substack slots.output (by decide) q hit))).trans (data.frame q apart)
  · intro q saved
    have area : saveRegion s = regionSlice (stack s) 1216 48 := rfl
    exact (returned.frame q
      (fun hit => h.separate slots.scratch area (by decide) (by decide) q ⟨hit, saved⟩)
      (fun hit => h.separate slots.output area (by decide) (by decide) q ⟨hit, saved⟩)).trans
      (data.saved q saved)
  · unfold publicationBytes
    rw [← actual] at answer
    exact answer

end Discv5.Imported.Secp256k1ECDH.X86_64
