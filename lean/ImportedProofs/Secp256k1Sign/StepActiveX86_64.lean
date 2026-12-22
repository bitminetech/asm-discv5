import ImportedProofs.Secp256k1Sign.StepContinueX86_64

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

variable {c : Command}

theorem HandlerFrame.loaded (h : HandlerFrame P base c s t n)
    (text : RecordBuild.Change.covers P base (Discv5.Step.X86_64.bytes l).length)
    (code : Installed l A.executable base s) :
    Installed l A.executable base t := by
  exact ⟨code.fit,fun j hj => (h.kept _ (text j hj)).trans (code.loaded j hj),code.executable⟩

end Discv5.Step.X86_64
