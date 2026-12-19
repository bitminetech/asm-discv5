import ImportedProofs.Discv5OnHandshake.X86_64VerifyStack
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

def sigBytes (s : Cpu) : Region := ⟨s.regs.get .rdx + 96#64,64⟩
def ephemeralBytes (s : Cpu) : Region := ⟨s.regs.get .rdx + 160#64,33⟩
def labelBytes (s : Cpu) : Region := ⟨s.rip - 0x2a8#64,27⟩

structure SourceLoan (l : Layout) (j : Nat) (src : Source) (s : Cpu) : Prop where
  args : SignatureArgs l j src s
  area : VerifyAreas l j src
  sig : Within (sigBytes s) (decodedHeader l)
  ephemeral : Within (ephemeralBytes s) (decodedHeader l)

theorem signature_loan (a : SignatureArgs l j src s) (area : VerifyAreas l j src) :
    SourceLoan l j src s := by
  refine ⟨a,area,?_,?_⟩
  · rw [sigBytes,a.header]
    exact offset_within (off := 96) (n := 64) area.header.1 (by change 96+64 ≤ 1064; decide) (by decide)
  · rw [ephemeralBytes,a.header]
    exact offset_within (off := 160) (n := 33) area.header.1 (by change 160+33 ≤ 1064; decide) (by decide)

variable {z : OnHandshake.Word}

theorem SourceLoan.source (h : SourceLoan l j src s)
    (hit : verifierAddress s z) : VerifyRead l j src z := by
  rcases hit with ⟨u,hu,rfl⟩|⟨u,hu,rfl⟩
  · rw [h.args.key]
    exact .inl (caller_region_contains_offset _ h.area.key.1 u hu)
  · exact .inr (.inr (.inl (h.sig.2 _ (caller_region_contains_offset _ h.sig.1 u hu))))

theorem SourceLoan.preimage (h : SourceLoan l j src s) (valid : (labelBytes s).Valid)
    (hit : preimageAddress s z) :
    (labelBytes s).Contains z ∨ VerifyRead l j src z := by
  rcases hit with ⟨u,hu,rfl⟩|⟨u,hu,rfl⟩|⟨u,hu,rfl⟩|⟨u,hu,rfl⟩
  · exact .inl (caller_region_contains_offset _ valid u hu)
  · rw [h.args.challenge]
    exact .inr (.inr (.inl (caller_region_contains_offset _ h.area.challenge.1 u hu)))
  · exact .inr (.inr (.inr (.inl (h.ephemeral.2 _ (caller_region_contains_offset _ h.ephemeral.1 u hu)))))
  · rw [h.args.dest]
    exact .inr (.inr (.inr (.inr (caller_region_contains_offset _ h.area.destination.1 u hu))))

theorem SourceLoan.outRange (h : SourceLoan l j src s) : Within (output s) l.scratch := by
  rw [h.args.regions.2.2.2.2]
  exact h.area.result

theorem SourceLoan.verifier_apart {addr : Val} (v : l.Valid d)
    (h : SourceLoan l j src s) (space : VerifyStack l s)
    (code : ∀ p, (verifierRegion (addr + BitVec.ofInt 64 (verifyOffset k))).Contains p →
      ¬l.stack.Contains p ∧ ¬l.scratch.Contains p) :
    (nested s).Disjoint (output s) ∧
    ∀ p, (verifyBorrow addr k s).exclusive p → ¬(verifyBorrow addr k s).shared p := by
  have child := space.child.trans space.full
  refine ⟨child.left (h.outRange.right v.stackScratch),?_⟩
  intro p w r
  have data (z : VerifyRead l j src p) : False := by
    rcases w with st|out
    · exact packet_stack v (h.area.read z) (child.2 p st)
    · exact h.area.apart v (show (verdict l).Contains p by rw [← h.args.regions.2.2.2.2]; exact out) z
  rcases r with key|dig|sig|img|link
  · apply data
    left
    rw [← h.args.regions.1]
    exact key
  · rcases w with st|out
    · exact space.distinct p ⟨st,dig⟩
    · exact v.stackScratch p ⟨space.full.2 _ (space.digest.2 _ dig),h.outRange.2 _ out⟩
  · exact data (.inr (.inr (.inl (h.sig.2 _ sig))))
  · rcases w with st|out
    · exact (code _ img).1 (child.2 p st)
    · exact (code _ img).2 (h.outRange.2 p out)
  · rcases w with st|out
    · exact space.linkApart p ⟨st,link⟩
    · exact v.stackScratch p ⟨space.full.2 _ (space.link.2 _ link),h.outRange.2 _ out⟩

end Discv5.IDVerify.X86_64
