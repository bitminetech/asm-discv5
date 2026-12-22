import ImportedProofs.Discv5OnHandshake.X86_64RecordBuffers
import ImportedProofs.Discv5OnHandshake.X86_64VerifyCopies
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

open Crypto.Poly1305.X86_64 (DataPermitted)

structure SignatureHost (l : Layout) (k : LinkLayout) (s : Cpu) where
  outer : BorrowScope
  caller : Authority
  hashAuthority : Authority
  verifyAuthority : Authority
  copies : CopyMapping l outer s.rip k caller s
  verifier : VerifyMapping l outer verifyAuthority s.rip k s
  hashLoader : DigestLoader outer hashAuthority (hashAddress k s.rip) (linkedSHA k s.rip)
    (linkedKeccak k s.rip) (s.rip + 0x82#64) (shaRelocation k) (keccakRelocation k) s
  resident : VerifierResident (s.rip + BitVec.ofInt 64 (verifyOffset k)) s verifyAuthority s.mem
  continuationApart : ContinuationApart s.rip (linkedSHA k s.rip) k (Verify.returnPC s)
  visible : ∀ a, Retained l a ∨ l.stack.Contains a ∨ (labelBytes s).Contains a → outer.protected a
  owned : ∀ a, outer.exclusive a → (spill s).Contains a ∨ (verdict l).Contains a
  text : ∀ i < Crypto.Keccak256.byteLength (chunks k), let p := s.rip + BitVec.ofNat 64 i
    ¬l.scratch.Contains p ∧ ¬(hashBorrow (hashAddress k s.rip) (linkedSHA k s.rip)
      (linkedKeccak k s.rip) s).exclusive p
  domainLoaded : octets (byteView s.mem) (s.rip - 0x2a8#64) 27 =
    "discovery v5 identity proof".toUTF8.data.toList
  digestTarget : canonical (hashAddress k s.rip) = true
  target : canonical (s.rip + BitVec.ofInt 64 (verifyOffset k)) = true
  tail : canonical (s.rip + 0xa3#64) = true
  returns : canonical (Verify.returnPC s) = true
  savedRead : ∀ j, j + 8 ≤ 56 → DataPermitted caller ⟨false, savedBase s + BitVec.ofNat 64 j, 8⟩

theorem signature_hash (v : l.Valid d) (h : SourceLoan l j src s) (st : VerifyStack l s)
    (host : SignatureHost l k s) : HashCaller host.outer s.rip k host.caller
      (linkedSHA k s.rip) (linkedKeccak k s.rip) s := by
  have m := host.copies
  have source (a : Val) (x : preimageAddress s a ∨
      (∃ b < Crypto.Keccak256.byteLength (chunks k), a = s.rip + BitVec.ofNat 64 b)) :
      host.outer.protected a ∧ ¬l.stack.Contains a := by
    rcases x with hit|⟨b,hb,rfl⟩
    · rcases h.preimage m.label hit with y|y
      · exact ⟨host.visible _ (.inr (.inr y)),fun z => m.labelApart _ ⟨y,z⟩⟩
      · exact ⟨host.visible _ (.inl (.inl (h.area.read y))),packet_stack v (h.area.read y)⟩
    · exact m.text b hb
  refine ⟨host.domainLoaded,?_,fun a x => (source a x).1,
    fun a x => st.off_saved (fun z => (source a x).2 (st.full.2 _ z)),
    fun a x => st.off_payload (fun z => (source a x).2 (st.full.2 _ z)),
    ?_,fun b hb => (host.text b hb).2,m.link,host.digestTarget⟩
  · intro b hb
    exact host.visible _ (.inr (.inl (st.full.2 _ (st.payload.2 _
      (caller_region_contains_offset _ st.payload.1 b hb)))))
  · intro a x b hb
    rw [BitVec.sub_sub]
    exact st.off_link (fun z => (source a x).2 (st.full.2 _ z)) b hb

theorem saved_private (v : l.Valid d) (h : SourceLoan l j src s) (st : VerifyStack l s)
    (call : AtChild base l q .verify s) (b : Nat) (hb : b < 56) :
    let a := savedBase s + BitVec.ofNat 64 b
    l.stack.Contains a ∧ outsideDigestWrites s a ∧ outsideVerifierWrites s a := by
  have ret := (OnHandshake.X86_64.record_link v).1
  rw [← call.sp] at ret
  have room : 2064 ≤ s.regs.rsp.toNat := (local_slice (depth := 2064) v (by decide) call.sp).1
  have top : s.regs.rsp.toNat + 8 ≤ 2^64 := ret.1
  let a := savedBase s + BitVec.ofNat 64 b
  have atByte : a.toNat = s.regs.rsp.toNat - 48 + b := by
    change (s.regs.rsp - 48#64 + BitVec.ofNat 64 b).toNat = _
    rw [BitVec.toNat_add,BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 48 ≤ _; omega),
      BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show b < 2^64 by omega)]
    change (s.regs.rsp.toNat - 48 + b) % 2^64 = _
    exact Nat.mod_eq_of_lt (by omega)
  have inside : l.stack.Contains a := by
    by_cases before : b < 48
    · exact st.full.2 _ (st.saved.2 _ (caller_region_contains_offset _ st.saved.1 b before))
    · apply ret.2
      change s.regs.rsp.toNat ≤ a.toNat ∧ a.toNat < s.regs.rsp.toNat + 8
      omega
  have below : (s.regs.rsp - 256#64).toNat = s.regs.rsp.toNat - 256 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 256 ≤ _; omega)]
    rfl
  have digest : (s.regs.rsp - 248#64 + 160#64).toNat = s.regs.rsp.toNat - 88 := by
    rw [show s.regs.rsp - 248#64 + 160#64 = s.regs.rsp - 88#64 by bv_omega,
      BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 88 ≤ _; omega)]
    rfl
  refine ⟨inside,⟨?_,?_⟩,?_,fun x => v.stackScratch _ ⟨inside,h.outRange.2 _ x⟩⟩
  · intro x
    have hi : a.toNat < (s.regs.rsp - 256#64 - 904#64).toNat + 904 := x.2
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 904 ≤ _; omega)] at hi
    change a.toNat < (s.regs.rsp - 256#64).toNat - 904 + 904 at hi
    omega
  · intro x
    have hi : a.toNat < (s.regs.rsp - 248#64 + 160#64).toNat + 32 := x.2
    omega
  · intro x
    have hi : a.toNat < (s.regs.rsp - 256#64 - 1808#64).toNat + 1808 := x.2
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1808 ≤ _; omega)] at hi
    change a.toNat < (s.regs.rsp - 256#64).toNat - 1808 + 1808 at hi
    omega

theorem signature_verifier (v : l.Valid d) (h : SourceLoan l j src s) (st : VerifyStack l s)
    (call : AtChild base l q .verify s) (host : SignatureHost l k s) :
    VerifierCaller host.outer s.rip k host.caller s := by
  have m := host.copies
  have off (a : Val) (x : verifierAddress s a) : ¬(spill s).Contains a :=
    fun hit => packet_stack v (h.area.read (h.source x)) (st.full.2 _ hit)
  have saved := saved_private v h st call
  refine ⟨m.code,m.rights,fun b hb => (m.text b hb).1,
    fun a x => host.visible _ (.inl (.inl (h.area.read (h.source x)))),
    fun a x => ⟨st.off_copy (off a x),st.off_hash (off a x)⟩,
    fun a x => st.off_payload (off a x),
    fun b hb => host.visible _ (.inr (.inl (saved b hb).1)),fun b hb => (saved b hb).2,
    ?_,m.link,host.target,host.tail,host.returns,host.savedRead⟩
  intro b hb
  have away : ¬(spill s).Contains (s.rip + BitVec.ofNat 64 b) :=
    fun x => (m.text b hb).2 (st.full.2 _ x)
  exact ⟨⟨fun x => away (st.child.2 _ x),fun x => (host.text b hb).1 (h.outRange.2 _ x)⟩,
    st.off_link away⟩

def signatureInvocation (v : l.Valid d) (call : AtChild base l q .verify s)
    (a : SignatureArgs l j src s) (area : VerifyAreas l j src)
    (host : SignatureHost l k s) : Invocation k s.rip := by
  have st := verify_stack v call.sp call.aligned
  have h := signature_loan a area
  exact ⟨host.outer,s,⟨host.caller,host.hashAuthority,host.verifyAuthority,
    copy_loader v h st call host.copies,signature_hash v h st host,host.hashLoader,
    signature_verifier v h st call host,place_verifier v h st host.verifier,
    host.resident,result_placement v h st⟩,host.continuationApart⟩

end Discv5.IDVerify.X86_64
