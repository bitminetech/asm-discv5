import ImportedProofs.Secp256k1Sign.StepCommitLogRISCV64
import ImportedProofs.Secp256k1Sign.StepSeedPublicRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Zero.ARM64 (Within)
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : CPU}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Discv5.LogDistance.RISCV64 (Site)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}

open Discv5.Reseed.RISCV64

abbrev SeedTrace := ReseedObservation

def clockEnd (s : CPU) := execute (clockOps s) s

def DigestRun (l : LinkLayout) (base : Word) (s z : CPU) (i : Input) (tr : SeedTrace) :=
  ∃ layout ord p m peer n plan final,
    VirtualState layout m (clockEnd s) ∧
    PeerLocalPath layout ord m [peer] [(callSite l .reseed).instr] n ∧
    VirtualState layout n (seedEntry l base (clockEnd s)) ∧ NativeEffects (applyPeer m peer) n ∧
    Reseeding.Return layout ord p (reseedImage l) (destination l base .reseed) (seedEntry l base (clockEnd s)) n i plan tr z final

variable {z y x : CPU} {j : Input} {tr tr' : SeedTrace}

theorem Seeded.digest_run (r : Seeded P l base s (clockEnd s) z i es) :
    ∃ tr, DigestRun l base s z i tr := by
  obtain ⟨layout,ord,p,m,peer,n,plan,tr,final,view,_,jump,mapped,effects,run⟩ := r.path
  exact ⟨tr,layout,ord,p,m,peer,n,plan,final,view,jump,mapped,effects,run⟩

theorem DigestRun.same (a : DigestRun l base s z i tr) (d : DigestRun l base t y j tr')
    (left : BeforeReseed base s (clockEnd s) (now s))
    (right : BeforeReseed base t (clockEnd t) (now t))
    (root : (s.reg 9) = (t.reg 9)) (sample : (s.reg 18) = (t.reg 18))
    (stack : s.reg 2 = t.reg 2) :
    tr = tr' := by
  have pub := left.public (l := l) right root sample stack
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,one⟩ := a
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,two⟩ := d
  exact one.shape.public two.shape pub

end Discv5.Step.RISCV64
