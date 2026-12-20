import ImportedProofs.Secp256k1Sign.CallRISCV64
import ImportedProofs.Discv5ReseedRISCV64.CopySchedule
import Equal.Discv5CopyRISCV64

namespace Discv5.IDSign.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerWrite CopyPeerAuthority ScheduledCopyPath
  applyHistory)
open Discv5.Copy.RISCV64 (Placement Entry Call count pointer outputBacking Kept)

inductive CopyEdge where
  | domain | challenge | ephemeral | destination

def CopyEdge.edge : CopyEdge → Edge
  | .domain => .domain
  | .challenge => .challenge
  | .ephemeral => .ephemeral
  | .destination => .destination

def CopyEdge.size : CopyEdge → Nat
  | .domain => 27
  | .challenge => 63
  | .ephemeral => 33
  | .destination => 32

def CopyEdge.resume : CopyEdge → Addr
  | .domain => 0x32
  | .challenge => 0x3c
  | .ephemeral => 0x46
  | .destination => 0x50

def CopyEdge.address (copy : CopyEdge) (linked : LinkLayout) (base : Addr) : Addr :=
  base + copy.edge.targetOffset linked

theorem CopyEdge.resume_value (copy : CopyEdge) (linked : LinkLayout) (base : Addr) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 (copy.edge.site linked).offset) :
    (copy.edge.entryState linked base s).reg 1 = base + copy.resume := by
  cases copy <;> simp [CopyEdge.edge, CopyEdge.resume, Edge.site, Edge.entryState, CPU.put, CPU.reg,
    CPU.advance, pc, BitVec.add_assoc] <;> rfl

theorem CopyEdge.completed (copy : CopyEdge) {linked : LinkLayout} {base : Addr} {parent : CPU}
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {p : Placement} {m : RegisterMachine}
    (entry : Entry p (copy.address linked base) m)
    (pc : parent.pc = base + BitVec.ofNat 64 (copy.edge.site linked).offset)
    (count : (Discv5.Copy.RISCV64.output m).size = copy.size)
    (link : Discv5.Copy.RISCV64.link m = (copy.edge.entryState linked base parent).reg 1)
    (peers : List (Option (PeerWrite layout ordinary)))
    (permits : ∀ peer : PeerWrite layout ordinary, CopyPeerAuthority p (copy.address linked base) m peer)
    (ticks : peers.length = 7 * copy.size + 2) :
    ∃ out events,
      Call (copy.address linked base) m out events ∧
      ScheduledCopyPath layout ordinary (copy.address linked base) m peers events (applyHistory peers.reverse out) ∧
      (applyHistory peers.reverse out).regs.get? .PC = some (base + copy.resume) ∧
      (applyHistory peers.reverse out).regs.get? .x2 = m.regs.get? .x2 ∧
      (applyHistory peers.reverse out).regs.get? .x10 = some (pointer m + Discv5.Copy.RISCV64.count m) ∧
      Kept m out ∧
      (∀ address, ¬ outputBacking p m address → out.mem[address]? = m.mem[address]?) ∧
      Discv5.Copy.RISCV64.inputBytes p out copy.size (pointer m) =
        Discv5.Copy.reference (Discv5.Copy.RISCV64.disclosed p m) := by
  let equal := _root_.RISCV64.discv5_copy.equal
  obtain ⟨⟨out, events, ran, length⟩, _⟩ := equal.termination p (copy.address linked base) m entry
  obtain ⟨kept, stack, returned⟩ := equal.abi p (copy.address linked base) m out events entry ran
  obtain ⟨reference, cursor⟩ := equal.reference p (copy.address linked base) m out events entry ran
  have frame := (equal.memorySafety p (copy.address linked base) m out events entry ran).2.2.2.1
  rw [count] at reference length
  have scheduled := Discv5.Reseed.RISCV64.scheduledCopy entry ran permits peers (ticks.trans length.symm)
  have regs := Discv5.Reseed.RISCV64.applyHistory_regs peers.reverse out
  refine ⟨out, events, ran, scheduled, ?_, ?_, ?_, kept, frame, reference⟩
  · rw [regs, returned, link, copy.resume_value linked base parent pc]
  · rw [regs, stack]
  · rw [regs, cursor]

end Discv5.IDSign.RISCV64
