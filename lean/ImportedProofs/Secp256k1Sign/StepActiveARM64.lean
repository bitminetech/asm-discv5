import ImportedProofs.Secp256k1Sign.StepContinueARM64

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

variable {c : Command}

/-- Environment permissions, independent of instruction contents. -/
def Active (l : LinkLayout) (base : Word) (s t : State) :=
  ∀ i < (image l base).code.length, let q := (image l base).base + BitVec.ofNat 64 i
    t.mem.perm q = s.mem.perm q ∧ t.mem.isLazyFree q = s.mem.isLazyFree q

theorem HandlerFrame.loaded (h : HandlerFrame P base c s t n)
    (text : Protects P l base)
    (code : (image l base).CodeLoaded s.mem) (rights : Active l base s t) :
    (image l base).CodeLoaded t.mem := by
  obtain ⟨align,fit,bytes⟩ := codeLoaded_iff.mp code
  refine codeLoaded_iff.mpr ⟨align,fit,?_⟩
  intro i hi
  obtain ⟨perm,lazyFree⟩ := rights i hi
  simpa only [perm,lazyFree,h.kept _ (text i hi)] using bytes i hi

end Discv5.Step.ARM64
