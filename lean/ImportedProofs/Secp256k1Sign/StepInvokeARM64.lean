import ImportedProofs.Secp256k1Sign.StepResumeARM64
import ImportedProofs.Secp256k1Sign.StepArguments

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Zero.ARM64 (Within)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : State}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.HMACSHA256.ARM64 (decodedEvents)
open RecordBuild.Change (window)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {buf : OnDatagram.Buffers} {b : Stream} {p n : Nat} {c : Command}
  {node : NodeId} {e : Event}

def invoke (l : LinkLayout) (base : Word) (c : Command) (s : State) :=
  (s.writeReg64 .lr (s.pc+4)).setPC (base + BitVec.ofInt 64 (targetOffset l (commandEdge c)))

structure Entered (l : LinkLayout) (base : Word) (buf : OnDatagram.Buffers)
    (c : Command) (size : Nat) (s : State) : Prop where
  pc : s.pc = base + BitVec.ofInt 64 (targetOffset l (commandEdge c))
  link : s.readReg64 .lr = base + BitVec.ofNat 64 (afterHandler c)
  work : s.readReg64 .x0 = buf.scratch
  data : Arguments s.mem.read8 s.mem.read64 buf (s.readReg64 .x1) size c

theorem Routed.enter (l : LinkLayout) (h : Routed base s t)
    (src : DispatchData t.mem.read8 node b p n e es buf.event (limit t) (position t)
      t.pc (t.readReg64 .x1) base site 560)
    (selected : dispatch node b e = some c)
    (work : s.readReg64 (.gpr 22) = buf.scratch)
    (id : e.kind = 1 → ∀ k : Fin 32, window (invoke l base c t).mem.read8 (buf.state+72) k.val = node[k].toBitVec) :
    t.pc = base + BitVec.ofNat 64 (site (commandEdge c)) ∧
    Entered l base buf c e.size (invoke l base c t) := by
  let u := invoke l base c t
  have same (j : Nat) (hj : j < n) :
      window u.mem.read8 buf.event j = window t.mem.read8 buf.event j := by
    rfl
  have next (j : Nat) (hj : j < n-e.size) :
      window u.mem.read8 (position t) j = window t.mem.read8 (position t) j := by
    rw [src.position]
    unfold window
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact same _ (by omega)
  have data : DispatchData u.mem.read8 node b p n e es buf.event (limit t) (position t)
      t.pc (t.readReg64 .x1) base site 560 :=
    ⟨src.current.transport same,src.remaining.transport next,src.position,src.progress,src.target,src.argument⟩
  obtain ⟨pc,args⟩ := data.call selected (word_view _ _ _) id
  refine ⟨pc,rfl,?_,?_,?_⟩
  · change t.pc + 4 = _
    rw [pc,BitVec.add_assoc,afterHandler,BitVec.ofNat_add]
    rfl
  · exact h.arg.trans work
  · exact args

end Discv5.Step.ARM64
