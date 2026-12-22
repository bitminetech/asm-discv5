import ImportedProofs.Secp256k1Sign.StepCommitLogX86_64
import ImportedProofs.Secp256k1Sign.StepSeedPublicX86_64

namespace Discv5.Step.X86_64

open X86
open Zero.ARM64 (Within)
open Crypto.X86_64 (byteView byteView_read byteView_read64)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : Cpu}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word} {A : Crypto.Baseline.Authority}


abbrev SeedTrace := Reseeding.Trace

def clockEnd (s : Cpu) := execute (clockTest ++ clockStores) s

/-- The SHA call in both installed reseed wrappers has the same relocation. -/
def SameHashCode (l : LinkLayout) (base : Word) (s t : Cpu) :=
  ∀ sha word auth other encoding rights,
    Discv5.Reseed.X86_64.Entry (destination l base .reseed) sha word (seedEntry l base (clockEnd s)) auth →
    Discv5.Reseed.X86_64.Entry (destination l base .reseed) other encoding (seedEntry l base (clockEnd t)) rights →
    sha = other ∧ word = encoding

def DigestRun (l : LinkLayout) (base : Word) (s z : Cpu) (i : Input) (tr : SeedTrace) :=
  ∃ sha word auth,
    Discv5.Reseed.X86_64.Entry (destination l base .reseed) sha word (seedEntry l base (clockEnd s)) auth ∧
    Reseeding.Return (destination l base .reseed) sha word (seedEntry l base (clockEnd s)) z auth i tr

variable {z y x : Cpu} {j : Input} {tr tr' : SeedTrace}

theorem Seeded.digest_run (r : Seeded P l A base s (clockEnd s) z i es) :
    ∃ tr, DigestRun l base s z i tr := by
  obtain ⟨_,_,sha,word,auth,tr,entry,run⟩ := r.path
  exact ⟨tr,sha,word,auth,entry,run⟩

theorem DigestRun.same (a : DigestRun l base s z i tr) (d : DigestRun l base t y j tr')
    (left : BeforeReseed base s (clockEnd s) (now s))
    (right : BeforeReseed base t (clockEnd t) (now t))
    (root : s.regs.rbx = t.regs.rbx) (sample : s.regs.rbp = t.regs.rbp)
    (stack : s.regs.rsp = t.regs.rsp) (code : SameHashCode l base s t) :
    tr = tr' := by
  have pub := left.public (l := l) right root sample stack
  obtain ⟨_,_,_,first,one⟩ := a
  obtain ⟨_,_,_,second,two⟩ := d
  obtain ⟨rfl,rfl⟩ := code _ _ _ _ _ _ first second
  obtain ⟨p,q,r,w,_⟩ := _root_.X86_64.discv5_reseed.equal.publicTrace
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ first second pub one.ran two.ran
  cases tr; cases tr'; congr

end Discv5.Step.X86_64
