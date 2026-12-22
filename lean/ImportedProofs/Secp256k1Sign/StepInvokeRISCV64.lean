import ImportedProofs.Secp256k1Sign.StepResumeRISCV64
import ImportedProofs.Secp256k1Sign.StepArguments

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Zero.ARM64 (Within)
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : CPU}

variable {i : Input} {es : List Event} {P : Word → Prop}

open LeanRV64D
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open RecordBuild.Change (window)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {buf : OnDatagram.Buffers} {b : Stream} {p n : Nat} {c : Command}
  {node : NodeId} {e : Event}

def invoke (l : LinkLayout) (base : Word) (c : Command) (s : CPU) :=
  entryState l (commandEdge c) base s

structure Entered (l : LinkLayout) (base : Word) (buf : OnDatagram.Buffers)
    (c : Command) (size : Nat) (s : CPU) : Prop where
  pc : s.pc = base + relative l (commandEdge c)
  link : s.reg 1 = base + BitVec.ofNat 64 (afterHandler c)
  work : s.reg 10 = buf.scratch
  data : Arguments s.mem.read8 s.mem.read64 buf (s.reg 11) size c

theorem Routed.enter (l : LinkLayout) (h : Routed base s t)
    (src : DispatchData t.mem.read8 node b p n e es buf.event (t.reg 23) (t.reg 22)
      t.pc (t.reg 11) base site 444)
    (selected : dispatch node b e = some c)
    (work : s.reg 20 = buf.scratch)
    (id : e.kind = 1 → ∀ k : Fin 32, window (invoke l base c t).mem.read8 (buf.state+72) k.val = node[k].toBitVec) :
    t.pc = base + BitVec.ofNat 64 (site (commandEdge c)) ∧
    Entered l base buf c e.size (invoke l base c t) := by
  let u := invoke l base c t
  have same (j : Nat) (hj : j < n) :
      window u.mem.read8 buf.event j = window t.mem.read8 buf.event j := by
    have eq : u.mem = t.mem := by simp [u,invoke,entryState,CPU.put]
    rw [eq]
  have next (j : Nat) (hj : j < n-e.size) :
      window u.mem.read8 (t.reg 22) j = window t.mem.read8 (t.reg 22) j := by
    rw [src.position]
    unfold window
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact same _ (by omega)
  have data : DispatchData u.mem.read8 node b p n e es buf.event (t.reg 23) (t.reg 22)
      t.pc (t.reg 11) base site 444 :=
    ⟨src.current.transport same,src.remaining.transport next,src.position,src.progress,src.target,src.argument⟩
  obtain ⟨pc,args⟩ := data.call selected (word_view _ _ _) id
  refine ⟨pc,rfl,?_,?_,?_⟩
  · simp (config := {decide := true}) [invoke,entryState,CPU.put,CPU.advance,CPU.reg,pc,
      afterHandler,BitVec.ofNat_add,BitVec.add_assoc]
  · have reg : (invoke l base c t).reg 10 = t.reg 10 := by simp [invoke,entryState,CPU.reg,CPU.put]
    exact reg.trans (h.arg.trans work)
  · have reg : (invoke l base c t).reg 11 = t.reg 11 := by simp [invoke,entryState,CPU.reg,CPU.put]
    rw [reg]
    exact args

end Discv5.Step.RISCV64
