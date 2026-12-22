import Proofs.Discv5IDVerifyRISCV64SupplierEntry
import Proofs.Discv5IDVerifySupplierPublic
import ImportedProofs.Secp256k1PointAffine.RISCV64.Transport
import ImportedProofs.Secp256k1PointAffine.RISCV64.PowerEffect

namespace Discv5.IDVerify.Supplier.RISCV64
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

open Crypto.Secp256k1.Verify (ClearRange Space Within work slotAt)
open Crypto.Secp256k1.Verify.RISCV64 (frame Initial framed framed_outside Launch liftStart localSP liftBase
  pointed_effect keyBuffer resultBuffer signatureBuffer messageBuffer)
open Crypto.Secp256k1
open Crypto.Secp256k1.LiftX.RISCV64 (stackBuffer outputBuffer inputBuffer modulusTable sevenTable exponentTable)
open Crypto.HMACSHA256 (regionSlices_disjoint)
attribute [local irreducible] liftStart framed

open Crypto.Secp256k1.Verify.RISCV64 (primePool Grants request ScalarContext Invocation)
open Crypto.Secp256k1.Sign (SourceTable order digest_kept)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.Secp256k1.Verify (NativeWindow OrderAt)
open Crypto.Secp256k1.Verify.RISCV64 (ImagesLoaded PointContext)

open Crypto.RISCV64 (BorrowAgreement memoryEvent)
open Crypto.Secp256k1.Verify.RISCV64 (VerifyPath VerifyResult Published expected PublicCall stepBound)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.ARM64.Imported (read8_of_cell address_reconstruct)
open Crypto.Baseline (CallAccess)
open Discv5.Imported.Secp256k1PointAffine.RISCV64
  (view_octets view_scoped view_rights replay_transport replay_frame write_event)
attribute [local irreducible] expected Verify.reference reference

def CurveConstants (s : CPU) : Prop :=
  ∀ n : Memory, (∀ p, (linked s).Contains p → n.read8 p = s.mem.read8 p) → Tables s.pc n

abbrev acceptedBound := stepBound

def value (s : CPU) := Supplier.result (expected s)

def Bytes (s : CPU) (i : Input) : Prop := Reads s.mem (s.reg 10) (s.reg 11) (s.reg 12) i

theorem Bytes.value_eq {s : CPU} {i : Input} (h : Bytes s i) : value s = reference i := by
  rw [value,expected]
  exact Reads.result_eq h

structure NativeResult (s out : CPU) : Prop where
  pc : out.pc = s.reg 1
  sp : out.reg 2 = s.reg 2
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  status : out.reg 10 = BitVec.ofNat 64 (value s).status
  frame : ∀ p, (scope s).protected p → ¬ (stack s).Contains p → ¬ (destination s).Contains p →
    out.mem.read8 p = s.mem.read8 p
  result : match value s with
    | .invalidKey => ∀ p, (destination s).Contains p → out.mem.read8 p = s.mem.read8 p
    | .checked valid => out.mem.read64 (s.reg 13) = if valid then 1#64 else 0#64

structure UserResult (s t : CPU) : Prop where
  result : NativeResult s t
  gp : t.reg 3 = s.reg 3
  tp : t.reg 4 = s.reg 4

structure SamePublic (s t : CPU) : Prop where
  pc : s.pc = t.pc
  call : PublicCall s t

variable {s t : CPU} {events : List (List Access)}

theorem CallableEntry.invocation (c : CallableEntry s) (d : CurveConstants s) :
    Invocation s.pc s :=
  c.enter (d _ (fun p hit => read8_of_cell _ (c.geometry.image_saved p hit)))

theorem CurveConstants.in_view (d : CurveConstants s) : CurveConstants (borrowedView s) :=
  fun n h => d n (fun p hit => (h p hit).trans ((view_octets (scope s) s).memory p))

theorem SamePublic.in_view (h : SamePublic s t) : SamePublic (borrowedView s) (borrowedView t) :=
  ⟨h.pc,h.call.stack,h.call.input,h.call.output,h.call.link,h.call.key,h.call.hash,
    h.call.first,h.call.second,h.call.digest,h.call.sig⟩

theorem CallableEntry.publish (c : CallableEntry s) (d : CurveConstants s)
    (path : VerifyPath s.pc s events t) : Published s.pc s t :=
  (c.invocation d).publish_result path.result (path.system_frame (images_loaded c.geometry.loaded)).2
    (BorrowAgreement.refl _ _)

theorem SamePublic.serial (h : SamePublic s t) (a : CallableEntry s) (b : CallableEntry t)
    (x : CurveConstants s) (y : CurveConstants t) :
    ∃ events u v, Replay (images s.pc) s events u ∧ Replay (images t.pc) t events v ∧
      u.pc = s.reg 1 ∧ v.pc = t.reg 1 := by
  have right := b.invocation y
  rw [← h.pc] at right
  obtain ⟨u,v,tr,p,q⟩ := (a.invocation x).paired right h.call
  rw [h.pc] at q
  exact ⟨tr,u,v,verifyPath p,verifyPath q,(a.publish x p).pc,(b.publish y q).pc⟩

end Discv5.IDVerify.Supplier.RISCV64
