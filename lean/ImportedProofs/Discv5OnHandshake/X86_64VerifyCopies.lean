import ImportedProofs.Discv5OnHandshake.X86_64VerifyOutside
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

open Crypto.Baseline (Authority Region BorrowScope)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority savedBase)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants)
open Crypto.X86_64 (Environment savedReg Event platformState)
open Crypto.X86_64.Linked (Family LinkedSchedule)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.P256.ModPow.X86_64 (read_word_of_agreement)
open AES128GHASH.RV64 (octets)
open Discv5.Hash.X86_64 (allEvents)
open Discv5.Copy.X86_64 (ImageLoaded)

structure PartGrants (base : Val) (authority : Authority) (outer : BorrowScope)
    (initial : Cpu) (part : Piece) : Prop where
  codeValid : (linkedCopyCode base).Valid
  returnCanonical : canonical (part.next base) = true
  returnOutside : ¬(linkedCopyCode base).Contains (part.next base)
  returnExec : authority.executable (part.next base)
  fetch : ∀ a, (linkedCopyCode base).Contains a → authority.executable a
  inputRead : ∀ a, (part.sourceRegion initial).Contains a → authority.readable a
  stackRead : ∀ a, (copyLinkSlot initial).Contains a → authority.readable a
  payloadWrite : ∀ a, (part.payloadRegion initial).Contains a → authority.writable a
  held : ∀ a,
    (linkedCopyCode base).Contains a ∨ (part.sourceRegion initial).Contains a ∨
      (copyLinkSlot initial).Contains a ∨ (part.payloadRegion initial).Contains a → outer.protected a

structure CopyMapping (l : Layout) (outer : BorrowScope) (base : Val) (layout : LinkLayout)
    (authority : Authority) (initial : Cpu) : Prop where
  code : CodeAuthority (chunks layout) base authority
  rights : ScopedAuthority outer authority
  wrapper : loaded (chunks layout) base initial
  copy : ImageLoaded (base - 0x13b0#64) initial.mem
  setup : DataGrants authority entry initial
  target : canonical (base - 0x13b0#64) = true
  link : ∀ j < 8, let a := (copyLinkSlot initial).base + BitVec.ofNat 64 j
    canonical a = true ∧ authority.writable a
  label : (labelBytes initial).Valid
  labelApart : (labelBytes initial).Disjoint l.stack
  text : ∀ i < Crypto.Keccak256.byteLength (chunks layout),
    let a := base + BitVec.ofNat 64 i
    outer.protected a ∧ ¬l.stack.Contains a
  helper : ∀ a, (linkedCopyCode base).Contains a → outer.protected a ∧ ¬l.stack.Contains a
  parts : ∀ part, PartGrants base authority outer initial part

variable {outer : BorrowScope} {auth : Authority} {addr : Val}

theorem SourceLoan.copySource (v : l.Valid d) (h : SourceLoan l j src s)
    (m : CopyMapping l outer addr k auth s) (part : Piece) :
    (widen (part.sourceRegion s)).Valid ∧ (widen (part.sourceRegion s)).Disjoint l.stack := by
  cases part with
  | domain => exact ⟨m.label,m.labelApart⟩
  | challenge =>
    change (Region.mk (s.regs.get .rsi) 63).Valid ∧ (Region.mk (s.regs.get .rsi) 63).Disjoint _
    rw [h.args.challenge]
    exact ⟨h.area.challenge.1,h.area.challenge.left (disjoint_flip v.stackState)⟩
  | ephemeral =>
    have sub := h.ephemeral.trans h.area.header
    exact ⟨sub.1,sub.left (disjoint_flip v.stackScratch)⟩
  | destination =>
    change (Region.mk (s.regs.get .rcx) 32).Valid ∧ (Region.mk (s.regs.get .rcx) 32).Disjoint _
    rw [h.args.dest]
    exact ⟨h.area.destination.1,h.area.destination.left (disjoint_flip v.stackState)⟩

theorem copy_loader (v : l.Valid d) (h : SourceLoan l j src s) (space : VerifyStack l s)
    (call : AtChild base l q .verify s) (m : CopyMapping l outer s.rip k auth s) :
    CopiesLoader outer s.rip k auth s := by
  have link := space.link.trans space.full
  have copy (i : Nat) (hi : i < Discv5.Copy.Image.x86_64.length) :=
    m.helper _ (caller_region_contains_offset (widen (linkedCopyCode s.rip))
      (m.parts .domain).codeValid i hi)
  refine ⟨rfl,call.live,call.forward,by rw [call.sp]; exact call.aligned,m.code,m.rights,m.wrapper,m.copy,
    ?_,?_,?_,m.setup,m.target,m.link,?_⟩
  · intro i hi
    exact ⟨(m.text i hi).1,space.off_copy (fun x => (m.text i hi).2 (space.full.2 _ x))⟩
  · intro i hi
    exact ⟨(copy i hi).1,space.off_copy (fun x => (copy i hi).2 (space.full.2 _ x))⟩
  · intro part
    have g := m.parts part
    have region := h.copySource v m part
    have sub := space.payload_piece part
    have dst := (sub.trans space.payload).trans space.full
    refine ⟨g.codeValid,region.1,sub.1,link.1,
      fun a x y => region.2 a ⟨x,dst.2 _ y⟩,
      fun a x y => (m.helper a x).2 (dst.2 _ y),
      fun a x y => space.payloadApart a ⟨x,sub.2 _ y⟩,g.returnCanonical,g.returnOutside,
      g.returnExec,g.fetch,g.inputRead,g.stackRead,g.payloadWrite,g.held,?_⟩
    intro i hi j hj eq
    apply (copy i hi).2
    change l.stack.Contains (s.rip - 0x13b0#64 + BitVec.ofNat 64 i)
    rw [eq]
    exact link.2 _ (caller_region_contains_offset _ link.1 j hj)
  · intro part i hi j hj eq
    have region := h.copySource v m part
    apply region.2 _ ⟨caller_region_contains_offset _ region.1 i hi,?_⟩
    change l.stack.Contains (part.sourceAddress s + BitVec.ofNat 64 i)
    rw [eq]
    exact link.2 _ (caller_region_contains_offset _ link.1 j hj)

end Discv5.IDVerify.X86_64
