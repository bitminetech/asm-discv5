import ImportedProofs.Secp256k1Sign.StepTailFetchARM64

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

variable {wake : Bool} {v : State}

structure TailFrame (P : Word → Prop) (base : Word) (wake : Bool) (s t : State) : Prop where
  pc : t.pc = base + BitVec.ofNat 64 (afterTail wake)
  stack : t.sp = s.sp
  scratch : t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22)
  live : t.status = .Running
  kept : Stable P s t

theorem TailFrame.loaded (h : TailFrame P base wake s t)
    (text : Protects P l base)
    (code : (image l base).CodeLoaded s.mem) (rights : Active l base s t) :
    (image l base).CodeLoaded t.mem := by
  obtain ⟨align,fit,bytes⟩ := codeLoaded_iff.mp code
  refine codeLoaded_iff.mpr ⟨align,fit,?_⟩
  intro i hi
  obtain ⟨perm,lazyFree⟩ := rights i hi
  simpa only [perm,lazyFree,h.kept _ (text i hi)] using bytes i hi

theorem TailArgument.returned (h : TailArgument l base wake s v)
    (pc : t.pc = v.readReg64 .lr) (sp : t.sp = v.sp)
    (work : t.readReg64 (.gpr 22) = v.readReg64 (.gpr 22)) (live : t.status = .Running)
    (keep : Stable P v t) : TailFrame P base wake s t := by
  refine ⟨pc.trans h.link,sp.trans h.stack,work.trans h.scratch,live,?_⟩
  intro q hq
  rw [keep q hq,h.memory]

end Discv5.Step.ARM64
