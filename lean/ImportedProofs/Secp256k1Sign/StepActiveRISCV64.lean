import ImportedProofs.Secp256k1Sign.StepContinueRISCV64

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

variable {c : Command}

def Active (l : LinkLayout) (base : Word) (t : CPU) :=
  ∀ j < (bytes l).length, (t.mem.perm (base + BitVec.ofNat 64 j)).x = true

theorem HandlerFrame.loaded (h : HandlerFrame P base c s t n)
    (text : RecordBuild.Change.covers P base (Discv5.Step.RISCV64.bytes l).length)
    (code : Installed l base s) (rights : Active l base t) :
    Installed l base t := by
  exact code.active rights fun j hj => h.kept _ (text j hj)

end Discv5.Step.RISCV64
