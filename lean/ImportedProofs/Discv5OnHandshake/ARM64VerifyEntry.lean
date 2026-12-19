import ImportedProofs.Discv5OnHandshake.ARM64VerifyArgs
import ImportedProofs.Discv5OnHandshake.VerifyResult
import ImportedProofs.Discv5OnAddNode.ARM64Serial

namespace Discv5.IDVerify.ARM64
open OnHandshake (Pointers Source VerifyAreas VerifyData staticKey staticRegion verdict
  keyBuffers decodedHeader identity verify_areas VerifyRead)
open OnHandshake.ARM64 (AtChild Resume Back)
open SendMessage (Layout Within)
open OnMessagePacket (challengeSlot callSP childArea local_slice Retained retained_outside)
open PacketEncode.ARM64 (fixedRegs)
open AES128GHASH.RV64 (octets)
open Crypto.Baseline (Region)
open Arm64
set_option maxRecDepth 25000
set_option maxHeartbeats 2200000

variable {base : OnHandshake.Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {i : OnHandshake.Input} {j : Nat} {src : Source} {s : State} {k : LinkLayout}

open Crypto.ARM64.Imported
open Crypto.AES128GCMAE.ARM64 (Readable Writable)
open Crypto.HMACSHA256 (regionSlice_inside)
open OnMessagePacket (packet_stack PacketData)

structure VerifierHost (layout : LinkLayout) (s : State) : Prop where
  code : ∀ r, (Verifier.images (verifyAddress s.pc layout) r).CodeLoaded s.mem
  footprint : ∀ r i, i < (Verifier.images (verifyAddress s.pc layout) r).code.length →
    (verifyImage layout s).Contains ((Verifier.images (verifyAddress s.pc layout) r).base + BitVec.ofNat 64 i)
  aligned : (verifyAddress s.pc layout).toNat % 8 = 0
  grant : Readable s.mem (verifyImage layout s)
  table : VerifyTable s.mem (verifyAddress s.pc layout)
  separate : (stack s).Disjoint (verifyImage layout s)
  outputCode : (output s).Disjoint (verifyImage layout s)
  outputWrapper : (output s).Disjoint (wrapperCode s)
  continuationOutside : ¬ (verifyImage layout s).Contains (s.pc + 0x94#64)

structure SignatureHost (l : Layout) (k : LinkLayout) (s : State) : Prop where
  wrapper : (image k s.pc).CodeLoaded s.mem
  copy : Discv5.Copy.ARM64.ImageLoaded (copyAddress s.pc) s.mem
  copyValid : (copyCode s).Valid
  stackGrant : ∀ a, l.stack.Contains a → s.mem.canRead a 1 = true ∧ s.mem.canWrite a 1 = true
  read : ∀ a, PacketData l a → s.mem.canRead a 1 = true
  work : ∀ a, l.scratch.Contains a → s.mem.canWrite a 1 = true
  domainGrant : Readable s.mem (domain s)
  domainBytes : octets s.mem (domain s).base 27 = "discovery v5 identity proof".toUTF8.data.toList
  domainSeparate : l.stack.Disjoint (domain s)
  copySeparate : l.stack.Disjoint (copyCode s)
  codeSeparate : l.stack.Disjoint (wrapperCode s)
  digest : DigestLinked k s
  verifier : VerifierHost k s
  text : ∀ a, (callScope k s).shared a → ¬(callerKey s).Contains a →
    ¬(callerChallenge s).Contains a → ¬(callerHeader s).Contains a →
    ¬(callerDestination s).Contains a → ¬l.scratch.Contains a
  ret : ¬(callScope k s).protected (s.readReg64 .lr)

theorem signature_entry (v : l.Valid d) (call : AtChild base l q .verify s)
    (a : SignatureArgs l j src s) (area : VerifyAreas l j src) (host : SignatureHost l k s) :
    CallerEntry k s := by
  obtain ⟨size,sub⟩ := local_slice (depth := 2144) v (by decide) call.sp
  have st : Within (stack s) l.stack := sub
  have key := a.regions.1
  have ch := a.regions.2.1
  have hdr := a.regions.2.2.1
  have dst := a.regions.2.2.2.1
  have out := a.regions.2.2.2.2
  have off (r : Region) (data : OnHandshake.HeldBytes l r) : (stack s).Disjoint r :=
    fun p h => packet_stack v (data.2 p h.2) (st.2 p h.1)
  have grant (r : Region) (data : OnHandshake.HeldBytes l r) : Readable s.mem r :=
    ⟨data.1,fun p h => host.read p (data.2 p h)⟩
  refine ⟨call.live,size,by rw [call.sp]; exact call.aligned,host.wrapper,host.copy,
    ⟨⟨st.1,fun a h => (host.stackGrant a (st.2 _ h)).1⟩,fun a h => (host.stackGrant a (st.2 _ h)).2⟩,
    ?_,?_,?_,?_,?_,host.domainGrant,host.domainBytes,host.copyValid,?_,?_,?_,?_,?_,
    st.left host.domainSeparate,st.left host.copySeparate,st.left host.codeSeparate⟩
  · rw [key]; exact grant _ area.key
  · rw [ch]; exact grant _ ⟨area.challenge.1,fun _ h => .inr (.inr (area.challenge.2 _ h))⟩
  · rw [hdr]; exact grant _ (.scratch area.header)
  · rw [dst]; exact grant _ ⟨area.destination.1,fun _ h => .inr (.inr (area.destination.2 _ h))⟩
  · rw [out]
    exact ⟨grant _ (.scratch area.result),fun a h => host.work a (area.result.2 _ h)⟩
  · rw [key]; exact off _ area.key
  · rw [ch]; exact st.left (area.challenge.right v.stackState)
  · rw [hdr]; exact st.left (area.header.right v.stackScratch)
  · rw [dst]; exact st.left (area.destination.right v.stackState)
  · rw [out]; exact st.left (area.result.right v.stackScratch)

def signatureInvocation (v : l.Valid d) (call : AtChild base l q .verify s)
    (a : SignatureArgs l j src s) (area : VerifyAreas l j src) (host : SignatureHost l k s) :
    Invocation k := by
  have ver := host.verifier
  have key := a.regions.1
  have ch := a.regions.2.1
  have hdr := a.regions.2.2.1
  have dst := a.regions.2.2.2.1
  have out := a.regions.2.2.2.2
  refine ⟨s,signature_entry v call a area host,host.digest,
    ⟨ver.code,ver.footprint,ver.aligned,ver.grant,ver.table,ver.separate,ver.outputCode,?_,?_,
      ver.outputWrapper,ver.continuationOutside⟩,?_,?_,host.ret⟩
  · rw [out,key]; exact area.resultKey
  · rw [out,callerSignature,hdr]
    exact fun p h => area.resultHeader p ⟨h.1,regionSlice_inside _ 96 64 area.header.1
      (by change 96+64 ≤ 1064; decide) p h.2⟩
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl
    · rw [a.key]; exact area.keyAligned
    · rw [a.challenge]; exact area.challengeAligned
    · rw [a.header]; exact area.headerAligned
    · rw [a.dest]; exact area.destinationAligned
    · rw [a.out]; exact area.resultAligned
  · intro p write share
    rw [out] at write
    have deny := area.apart v write
    refine host.text p share ?_ ?_ ?_ ?_ (area.result.2 _ write)
    · rw [key]; exact fun h => deny (.inl h)
    · rw [ch]; exact fun h => deny (.inr (.inl h))
    · rw [hdr]; exact fun h => deny (.inr (.inr (.inl h)))
    · rw [dst]; exact fun h => deny (.inr (.inr (.inr h)))

end Discv5.IDVerify.ARM64
