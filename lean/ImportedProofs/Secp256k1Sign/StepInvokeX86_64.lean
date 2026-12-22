import ImportedProofs.Secp256k1Sign.StepResumeX86_64
import ImportedProofs.Secp256k1Sign.StepArguments

namespace Discv5.Step.X86_64

open X86
open Zero.ARM64 (Within)
open Crypto.X86_64 (byteView byteView_read byteView_read64)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : Cpu}

variable {i : Input} {es : List Event} {P : Word → Prop}


open RecordBuild.Change (window)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {buf : OnDatagram.Buffers} {b : Stream} {p n : Nat} {c : Command}
  {node : NodeId} {e : Event}

def invoke (l : LinkLayout) (base : Word) (c : Command) (s : Cpu) :=
  enter l (commandEdge c) base s

structure Entered (l : LinkLayout) (base : Word) (buf : OnDatagram.Buffers)
    (c : Command) (size : Nat) (s : Cpu) : Prop where
  pc : s.rip = base + BitVec.ofInt 64 (targetOffset l (commandEdge c))
  link : s.mem.readSize .q s.regs.rsp = base + BitVec.ofNat 64 (afterHandler c)
  work : s.regs.rdi = buf.scratch
  data : Arguments s.mem.read (s.mem.readSize .q) buf (s.regs.rsi) size c

theorem Routed.enter (l : LinkLayout) (h : Routed base s t)
    (src : DispatchData t.mem.read node b p n e es buf.event (limit t) (position t)
      t.rip (t.regs.rsi) base site 610)
    (selected : dispatch node b e = some c)
    (work : s.regs.r13 = buf.scratch)
    (apart : ∀ j < n, ∀ k < 8, buf.event + BitVec.ofNat 64 j ≠ t.regs.rsp-8 + BitVec.ofNat 64 k)
    (id : e.kind = 1 → ∀ k : Fin 32, window (invoke l base c t).mem.read (buf.state+72) k.val = node[k].toBitVec) :
    t.rip = base + BitVec.ofNat 64 (site (commandEdge c)) ∧
    Entered l base buf c e.size (invoke l base c t) := by
  let u := invoke l base c t
  have same (j : Nat) (hj : j < n) :
      window u.mem.read buf.event j = window t.mem.read buf.event j := by
    exact Discv5.Bucket.X86_64.writeN_outside t.mem (t.regs.rsp-8) _
      (base + BitVec.ofNat 64 (afterHandler c)) 8 (apart j hj)
  have next (j : Nat) (hj : j < n-e.size) :
      window u.mem.read (position t) j = window t.mem.read (position t) j := by
    rw [src.position]
    unfold window
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact same _ (by omega)
  have data : DispatchData u.mem.read node b p n e es buf.event (limit t) (position t)
      t.rip (t.regs.rsi) base site 610 :=
    ⟨src.current.transport same,src.remaining.transport next,src.position,src.progress,src.target,src.argument⟩
  obtain ⟨pc,args⟩ := data.call selected (qword_view _ _ _) id
  refine ⟨pc,rfl,?_,?_,?_⟩
  · exact Discv5.Bucket.X86_64.read_write_word t.mem (t.regs.rsp-8) (base + BitVec.ofNat 64 (afterHandler c))
  · exact h.arg.trans work
  · exact args

end Discv5.Step.X86_64
