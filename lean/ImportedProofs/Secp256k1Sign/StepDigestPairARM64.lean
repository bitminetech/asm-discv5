import ImportedProofs.Secp256k1Sign.StepCommitLogARM64
import ImportedProofs.Secp256k1Sign.StepSeedPublicARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Zero.ARM64 (Within)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : State}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.HMACSHA256.ARM64 (decodedEvents)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}


abbrev SeedTrace := List InstructionObservation

def clockEnd (s : State) := runDecoded (clockTest ++ clockStores) s

/-- The SHA call in both installed reseed wrappers has the same relocation. -/
def SameHashCode (l : LinkLayout) (base : Word) (s t : State) :=
  ∀ sha word other encoding,
    Discv5.Reseed.ARM64.Entry (destination l base .reseed) sha word (seedEntry l base (clockEnd s)) →
    Discv5.Reseed.ARM64.Entry (destination l base .reseed) other encoding (seedEntry l base (clockEnd t)) →
    sha = other ∧ word = encoding

def DigestRun (l : LinkLayout) (base : Word) (s z : State) (i : Input) (tr : SeedTrace) :=
  ∃ sha word,
    Discv5.Reseed.ARM64.Entry (destination l base .reseed) sha word (seedEntry l base (clockEnd s)) ∧
    Reseeding.Return (destination l base .reseed) sha word (seedEntry l base (clockEnd s)) z i tr

variable {z y x : State} {j : Input} {tr tr' : SeedTrace}

theorem Seeded.digest_run (r : Seeded P l base s (clockEnd s) z i es) :
    ∃ tr, DigestRun l base s z i tr := by
  obtain ⟨_,sha,word,tr,entry,run⟩ := r.path
  exact ⟨tr,sha,word,entry,run⟩

theorem DigestRun.same (a : DigestRun l base s z i tr) (d : DigestRun l base t y j tr')
    (left : BeforeReseed base s (clockEnd s) (now s))
    (right : BeforeReseed base t (clockEnd t) (now t))
    (root : (s.readReg64 .x19) = (t.readReg64 .x19)) (sample : (s.readReg64 .x20) = (t.readReg64 .x20))
    (stack : s.sp = t.sp) (code : SameHashCode l base s t) :
    tr = tr' := by
  have pub := left.public (l := l) right root sample stack
  obtain ⟨_,_,first,one⟩ := a
  obtain ⟨_,_,second,two⟩ := d
  obtain ⟨rfl,rfl⟩ := code _ _ _ _ first second
  exact _root_.ARM64.discv5_reseed.equal.publicTrace _ _ _ _ _ _ _ _ _ first second pub one.ran two.ran

end Discv5.Step.ARM64
