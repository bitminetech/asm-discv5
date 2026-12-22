import ImportedProofs.Discv5OnHandshake.RISCV64VerifyLoans
import ImportedProofs.Discv5OnHandshake.VerifyResult

namespace Discv5.IDVerify.RISCV64
open OnHandshake (Pointers Source VerifyAreas VerifyData staticKey staticRegion verdict
  keyBuffers decodedHeader identity verify_areas VerifyRead)
open OnHandshake.RISCV64 (AtChild Resume Back)
open SendMessage (Layout Within)
open OnMessagePacket (challengeSlot callSP childArea local_slice Retained retained_outside)
open PacketEncode.RISCV64 (fixedRegs ramView view_word)
open AES128GHASH.RV64 (octets)
open Crypto.Baseline (Region)
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Bucket.RISCV64 (Placement)
set_option maxRecDepth 25000
set_option maxHeartbeats 2200000

variable {base : OnHandshake.Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {i : OnHandshake.Input} {j : Nat} {src : Source} {s : CPU} {k : LinkLayout} {t : Machine} {p : Placement}

open Crypto.HMACSHA256 (stackRegion)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open SendMessage (offset_within offsets_apart disjoint_flip)
open SendMessage.Layout (atOffset)
open OnMessagePacket (packet_stack)

open Crypto.P256.ModPow.RISCV64 (Readable Writable)
open Discv5.IDVerify.Supplier.RISCV64 (fetchRegion images)

structure VerifyMapping (l : Layout) (linked : LinkLayout) (initial : CPU) : Prop where
  image : Readable initial.mem (verifierRegion (linkedAddress linked + Edge.verify.targetOffset linked))
  fetch : ∀ r,
    let base := linkedAddress linked + Edge.verify.targetOffset linked
    initial.mem.canExec (fetchRegion base r).base (fetchRegion base r).bytes = true
  fetchAligned : ∀ r, ((images (linkedAddress linked + Edge.verify.targetOffset linked)).address r).toNat % 2 = 0
  returnExternal : ¬(verifierRegion (linkedAddress linked + Edge.verify.targetOffset linked)).Contains
    (linkedAddress linked + 0x74#64)
  returnEven : (linkedAddress linked + 0x74#64).toNat % 2 = 0
  apart : ∀ p, (verifierRegion (linkedAddress linked + Edge.verify.targetOffset linked)).Contains p →
    ¬l.stack.Contains p ∧ ¬l.scratch.Contains p
  read : ∀ a, OnMessagePacket.PacketData l a ∨ l.stack.Contains a → initial.mem.canRead a 1 = true
  write : ∀ a, l.scratch.Contains a ∨ l.stack.Contains a → initial.mem.canWrite a 1 = true

theorem place_verifier (v : l.Valid d) (h : SourceLoan l j src s) (space : VerifyStack l s)
    (host : VerifyMapping l k s) :
    VerifierPlacement k s := by
  obtain ⟨two,apart⟩ := h.verifier_apart v space host.apart
  have key : (callerKey s).Valid := by rw [h.args.regions.1]; exact h.area.key.1
  have align := space.aligned
  have nestedAlign : (nested s).base.toNat % 8 = 0 := by
    change (frameSP s - 1936#64).toNat % 8 = 0
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact space.room)]
    change ((frameSP s).toNat - 1936) % 8 = 0
    omega
  have nestedIn := space.child.trans space.full
  have out : (s.reg 14).toNat % 8 = 0 := by rw [h.args.out]; exact h.area.resultAligned
  refine ⟨space.room,space.aligned,⟨space.child.1,nestedAlign,fun a x => host.read a (.inr (nestedIn.2 _ x))⟩,
    ⟨space.child.1,nestedAlign,fun a x => host.write a (.inr (nestedIn.2 _ x))⟩,key,by rw [h.args.key]; exact h.area.keyAligned,?_,
    space.digest.1,fun a x => host.read a (.inr (space.full.2 a (space.digest.2 a x))),h.sig.1,
    fun a x => host.read a (.inl (.inl (h.area.header.2 a (h.sig.2 a x)))),
    ⟨h.outRange.1,out,fun a x => host.write a (.inl (h.outRange.2 _ x))⟩,
    host.image,host.fetch,host.fetchAligned,apart,two,host.returnExternal,host.returnEven⟩
  intro a hit
  apply host.read
  left
  apply h.area.key.2
  rw [← h.args.regions.1]
  exact hit

end Discv5.IDVerify.RISCV64
