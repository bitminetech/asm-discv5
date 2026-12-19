import ImportedProofs.Discv5OnHandshake.RISCV64VerifyOutside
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

open Discv5.Reseed.RISCV64 (TranslatedMemory PeerWrite PeerPlatform VirtualState SamePermission)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Hash.RISCV64 (RawDigestLoans wrapperFrame wrapperStack)
open Discv5.Imported.Secp256k1Verify.RISCV64 (destination)

open Discv5.Copy.RISCV64 (codeRegion CodeLoaded LinuxBoundary)

def widen (r : Baseline.Region) : Region := ⟨r.base,r.size⟩

structure PartGrants (l : Layout) (layout : TranslatedMemory) (ordinary : Addr → Prop)
    (p : Copy.RISCV64.Placement) (entered : RegisterMachine) (linked : LinkLayout)
    (initial : CPU) (copy : CopyEdge) (backing : Addr) : Prop where
  loaded : CodeLoaded p (copy.address linked (linkedAddress linked)) entered
  linux : ∀ native, SystemRegistersAgree entered native → RAMFrame ordinary entered native →
    LinuxBoundary p native (codeRegion (copy.address linked (linkedAddress linked)))
      (copy.sourceRegion initial) (copy.payloadRegion initial)
  linkExec : p.executable (linkedAddress linked + copy.resume)
  backingSpan : layout.StoreSpan (copy.payloadAddress initial) backing copy.size
  fetchObserved : ∀ a, (codeRegion (copy.address linked (linkedAddress linked))).Contains a → layout.observed a
  valid : (codeRegion (copy.address linked (linkedAddress linked))).Valid
  apart : ∀ a, (codeRegion (copy.address linked (linkedAddress linked))).Contains a → ¬l.stack.Contains a

structure CopyMapping (l : Layout) (layout : TranslatedMemory) (ordinary : Addr → Prop) (p : Copy.RISCV64.Placement)
    (entered : RegisterMachine) (linked : LinkLayout) (initial : CPU) : Prop where
  platform : PeerPlatform layout ordinary entered initial
  view : VirtualState layout entered initial
  pc : initial.pc = linkedAddress linked
  mapping : ∀ a, p.physical a = layout.backing a
  ordinaryRAM : ∀ a, ordinary a → p.ordinary a
  wrapper : CallerCode layout linked initial
  fetch : ∀ j < (image linked).length, (initial.mem.perm (linkedAddress linked + BitVec.ofNat 64 j)).x = true
  stack : ∀ j < 13, (Access.write (frameSP initial + BitVec.ofNat 64 (j * 8)) .double).permitted initial.mem = true
  label : (labelBytes initial).Valid
  labelApart : (labelBytes initial).Disjoint l.stack
  visible : ∀ a, (labelBytes initial).Contains a ∨ Retained l a ∨ l.stack.Contains a → layout.observed a
  parts : ∀ copy, ∃ backing, PartGrants l layout ordinary p entered linked initial copy backing

variable {w : TranslatedMemory} {ord : Addr → Prop} {place : Copy.RISCV64.Placement}

theorem SourceLoan.copySource (v : l.Valid d) (h : SourceLoan l j src s)
    (m : CopyMapping l w ord place t k s) (part : CopyEdge) :
    (widen (part.sourceRegion s)).Valid ∧ (widen (part.sourceRegion s)).Disjoint l.stack := by
  cases part with
  | domain => exact ⟨m.label,m.labelApart⟩
  | challenge =>
    change (Region.mk (s.reg 11) 63).Valid ∧ (Region.mk (s.reg 11) 63).Disjoint _
    rw [h.args.challenge]
    exact ⟨h.area.challenge.1,h.area.challenge.left (disjoint_flip v.stackState)⟩
  | ephemeral =>
    have sub := h.ephemeral.trans h.area.header
    exact ⟨sub.1,sub.left (disjoint_flip v.stackScratch)⟩
  | destination =>
    change (Region.mk (s.reg 13) 32).Valid ∧ (Region.mk (s.reg 13) 32).Disjoint _
    rw [h.args.dest]
    exact ⟨h.area.destination.1,h.area.destination.left (disjoint_flip v.stackState)⟩

theorem copy_loader (v : l.Valid d) (h : SourceLoan l j src s) (space : VerifyStack l s)
    (m : CopyMapping l w ord place t k s) : CopiesLoader w ord place t k s := by
  refine ⟨m.platform,m.view,m.pc,m.mapping,m.ordinaryRAM,m.wrapper,m.fetch,m.stack,?_⟩
  intro part
  obtain ⟨back,g⟩ := m.parts part
  have region := h.copySource v m part
  have sub : Within (widen (part.payloadRegion s)) (payloadPart s) := by
    change Within (atOffset (payloadPart s) part.payloadOffset part.size) _
    exact offset_within space.payload.1
      (by change part.payloadOffset + part.size ≤ 155; cases part <;> decide)
      (by cases part <;> decide)
  have dst := (sub.trans space.payload).trans space.full
  have off (i : Fin Discv5.Copy.RISCV64.imageBytes.length) :
      ¬(spill s).Contains (part.address k (linkedAddress k) + BitVec.ofNat 64 i.val) :=
    fun x => g.apart _ (caller_region_contains_offset (widen (codeRegion (part.address k (linkedAddress k))))
      g.valid i.val i.isLt) (space.full.2 _ x)
  refine ⟨back,g.loaded,fun i => space.off_saved (off i),fun i => space.off_payload (off i),
    g.linux,region.1,sub.1,fun a x y => region.2 a ⟨x,dst.2 _ y⟩,
    fun a x y => g.apart _ x (dst.2 _ y),space.aligned,g.linkExec,g.backingSpan,g.fetchObserved,?_⟩
  intro a hit
  apply m.visible
  cases part with
  | domain => exact .inl hit
  | challenge =>
    apply Or.inr; apply Or.inl; apply Or.inl; apply Or.inr; apply Or.inr
    apply h.area.challenge.2
    change (Region.mk (s.reg 11) 63).Contains a at hit
    rw [h.args.challenge] at hit
    exact hit
  | ephemeral => exact .inr (.inl (.inl (.inl (h.area.header.2 _ (h.ephemeral.2 _ hit)))))
  | destination =>
    apply Or.inr; apply Or.inl; apply Or.inl; apply Or.inr; apply Or.inr
    apply h.area.destination.2
    change (Region.mk (s.reg 13) 32).Contains a at hit
    rw [h.args.dest] at hit
    exact hit

end Discv5.IDVerify.RISCV64
