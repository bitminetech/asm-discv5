import ImportedProofs.Discv5OnHandshake.X86_64VerifyLoans
import ImportedProofs.Discv5OnHandshake.VerifyResult

namespace Discv5.IDVerify.X86_64
open OnHandshake (Pointers Source VerifyAreas VerifyData staticKey staticRegion verdict
  keyBuffers decodedHeader identity verify_areas VerifyRead)
open OnHandshake.X86_64 (AtChild Resume Back)
open SendMessage (Layout Within)
open OnMessagePacket (challengeSlot callSP childArea local_slice Retained retained_outside)
open PacketEncode.X86_64 (fixedRegs)
open AES128GHASH.RV64 (octets)
open Crypto.Baseline (Region)
open X86
open Crypto.X86_64 (byteView)
set_option maxRecDepth 25000
set_option maxHeartbeats 2200000

variable {base : OnHandshake.Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {i : OnHandshake.Input} {j : Nat} {src : Source} {s : Cpu} {k : LinkLayout}

open Crypto.HMACSHA256 (stackRegion)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open SendMessage (offset_within offsets_apart disjoint_flip)
open SendMessage.Layout (atOffset)
open OnMessagePacket (packet_stack)

open Crypto.Baseline (Authority BorrowScope)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
variable {outer : BorrowScope} {authority : Authority} {addr : Val}

structure VerifyMapping (l : Layout) (outer : BorrowScope) (authority : Authority) (base : Val)
    (layout : LinkLayout) (initial : Cpu) : Prop where
  image : VerifierImageSeparation outer base layout initial
  imageAligned : (base + BitVec.ofInt 64 (verifyOffset layout)).toNat % 8 = 0
  linkCanonical : canonical (base + 0x99#64) = true
  linkExternal : ¬(verifierRegion (base + BitVec.ofInt 64 (verifyOffset layout))).Contains (base + 0x99#64)
  canonicalData : ∀ p, (verifyBorrow base layout initial).protected p → canonical p = true
  reads : ∀ p, (verifyBorrow base layout initial).protected p → authority.readable p
  writes : ∀ p, (verifyBorrow base layout initial).exclusive p → authority.writable p
  code : ∀ p, (verifierRegion (base + BitVec.ofInt 64 (verifyOffset layout))).Contains p → authority.executable p
  wx : ∀ p, authority.executable p → ¬authority.writable p
  rights : ScopedAuthority (verifyBorrow base layout initial) authority
  held : ∀ p, (verifyBorrow base layout initial).protected p → outer.protected p
  owned : ∀ p, (verifyBorrow base layout initial).exclusive p → outer.exclusive p
  apart : ∀ p, (verifierRegion (base + BitVec.ofInt 64 (verifyOffset layout))).Contains p →
    ¬l.stack.Contains p ∧ ¬l.scratch.Contains p

theorem place_verifier (v : l.Valid d) (h : SourceLoan l j src s) (space : VerifyStack l s)
    (host : VerifyMapping l outer authority addr k s) :
    VerifierPlacement outer authority addr k s := by
  obtain ⟨two,apart⟩ := h.verifier_apart v space host.apart
  have key : (callerKey s).Valid := by rw [h.args.regions.1]; exact h.area.key.1
  exact ⟨host.image,space.child.1,key,space.digest.1,h.sig.1,h.outRange.1,space.link.1,
    space.room,space.aligned,
    by rw [h.args.key]; exact h.area.keyAligned,by rw [h.args.out]; exact h.area.resultAligned,
    host.imageAligned,apart,two,host.linkCanonical,host.linkExternal,
    host.canonicalData,host.reads,host.writes,host.code,host.wx,host.rights,host.held,host.owned⟩

end Discv5.IDVerify.X86_64
