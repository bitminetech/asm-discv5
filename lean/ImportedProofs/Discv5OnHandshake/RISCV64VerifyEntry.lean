import ImportedProofs.Discv5OnHandshake.RISCV64VerifyCopies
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

structure DigestMapping (layout : TranslatedMemory) (ordinary : Addr → Prop) (p : Copy.RISCV64.Placement)
    (entered : RegisterMachine) (linked : LinkLayout) (initial : CPU) : Prop where
  domainLoaded : octets initial.mem (initial.pc - 512) 27 = "discovery v5 identity proof".toUTF8.data.toList
  loader : HashImageLoan layout linked initial
  copyImage : HashCopyImage layout ordinary p linked entered initial

structure SignatureHost (l : Layout) (p : Placement) (k : LinkLayout) (t : Machine) (s : CPU) where
  memory : TranslatedMemory
  ordinary : Addr → Prop
  place : Copy.RISCV64.Placement
  mapping : ∀ a, Retained l a → memory.backing a = p.physical a
  copies : CopyMapping l memory ordinary place t k s
  digest : DigestMapping memory ordinary place t k s
  sha : HashSHAImage memory k s
  verifier : VerifyMapping l k s
  wrapper : ∀ i < (image k).length, let a := linkedAddress k + BitVec.ofNat 64 i
    ¬l.stack.Contains a ∧ ¬l.scratch.Contains a
  separation : VerifierImageSeparation memory k s
  resident : VerifierResident (linkedAddress k + Edge.verify.targetOffset k) s.mem
  readSaved : ∀ i < 13, (Access.read (frameSP s + BitVec.ofNat 64 (i * 8)) .double).permitted s.mem = true
  returnEven : s.reg 1 &&& ~~~(1#64) = s.reg 1
  continuationApart : ¬memory.observed (s.reg 1)

theorem signature_hash (v : l.Valid d) (h : SourceLoan l j src s) (st : VerifyStack l s)
    (host : SignatureHost l p k t s) : HashCaller host.memory host.ordinary host.place t k s := by
  have m := host.copies
  have off (a : Addr) (x : preimageInputs s a) : ¬(spill s).Contains a := by
    intro hit
    rcases h.preimage m.label x with y|y
    · exact m.labelApart a ⟨y,st.full.2 _ hit⟩
    · exact packet_stack v (h.area.read y) (st.full.2 _ hit)
  refine ⟨host.digest.domainLoaded,?_,?_,fun a x => st.off_saved (off a x),
    fun a x => st.off_payload (off a x),host.digest.loader,host.digest.copyImage⟩
  · intro b hb
    exact m.visible _ (.inr (.inr (st.full.2 _ (st.payload.2 _
      (caller_region_contains_offset _ st.payload.1 b hb)))))
  · intro a x
    rcases h.preimage m.label x with y|y
    · exact m.visible a (.inl y)
    · exact m.visible a (.inr (.inl (.inl (h.area.read y))))

theorem signature_verifier (v : l.Valid d) (h : SourceLoan l j src s) (st : VerifyStack l s)
    (host : SignatureHost l p k t s) : VerifyCaller host.memory k s := by
  have m := host.copies
  have off (a : Addr) (x : verifierInputs s a) : ¬(spill s).Contains a :=
    fun hit => packet_stack v (h.area.read (h.source x)) (st.full.2 _ hit)
  have out (a : Addr) (x : (output s).Contains a) : ¬(spill s).Contains a :=
    fun hit => v.stackScratch _ ⟨st.full.2 _ hit,h.outRange.2 _ x⟩
  have saved (b : Nat) (hb : b < 104) := st.saved.2 _ (caller_region_contains_offset _ st.saved.1 b hb)
  refine ⟨fun b hb => st.off_hash (fun x => (host.wrapper b hb).1 (st.full.2 _ x)),
    fun a x => m.visible a (.inr (.inl (.inl (h.area.read (h.source x))))),
    fun a x => st.off_saved (off a x),fun a x => st.off_payload (off a x),
    fun a x => st.off_hash (off a x),fun a x => m.visible _ (.inr (.inr (st.full.2 _ (st.child.2 _ x)))),
    ⟨st.room,st.top⟩,fun b hb => m.visible _ (.inr (.inr (st.full.2 _ (saved b hb)))),
    host.returnEven,fun b hb x => out _ x (saved b hb),place_verifier v h st host.verifier,
    host.separation,host.resident,?_,host.readSaved,
    fun a x => m.visible a (.inr (.inl (.inl (.inl (h.outRange.2 _ x))))),
    fun a x => st.off_payload (out a x),fun a x => st.off_hash (out a x)⟩
  intro b hb
  exact ⟨fun x => (host.wrapper b hb).1 (st.full.2 _ (st.child.2 _ x)),
    fun x => (host.wrapper b hb).2 (h.outRange.2 _ x)⟩

theorem SignatureHost.stack (host : SignatureHost l p k t s) (call : AtChild base l q .verify t) :
    s.reg 2 = callSP l := by
  have r : (t.regs.get? .x2).map id = some (s.reg 2) := host.copies.view.regs.gprs 2
  rw [call.sp] at r
  exact (Option.some.inj r).symm

def signatureInvocation (v : l.Valid d) (call : AtChild base l q .verify t)
    (a : SignatureArgs l j src s) (area : VerifyAreas l j src)
    (host : SignatureHost l p k t s) : Invocation k := by
  have st := verify_stack v (host.stack call) call.aligned
  have h := signature_loan a area
  exact ⟨host.memory,host.ordinary,host.place,t,s,copy_loader v h st host.copies,
    signature_hash v h st host,host.sha,signature_verifier v h st host,host.continuationApart⟩

end Discv5.IDVerify.RISCV64
