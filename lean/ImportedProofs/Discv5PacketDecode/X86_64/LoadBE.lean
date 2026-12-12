import ImportedProofs.Discv5PacketDecode.X86_64.Calls
import Equal.Discv5LoadBEX86_64

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (Readable)

def loadBEGrants (a : Authority) : Discv5.LoadBE.X86_64.Authority :=
  ⟨Readable a, a.executable⟩

structure SequenceLoan (p : Program) (initial child : Cpu) (size : Nat) : Prop where
  pc : child.rip = p.loadBE
  live : child.ms = none
  forward : child.flags.df = false
  images : Images p child
  count : child.regs.rsi = 8#64
  sourceValid : (Discv5.LoadBE.X86_64.borrowed child 8).Valid
  stackValid : (Discv5.LoadBE.X86_64.returnWord child).Valid
  sourceHeld : ∀ address, (Discv5.LoadBE.X86_64.borrowed child 8).Contains address →
    (p.scope initial size).protected address
  stackHeld : ∀ address, (Discv5.LoadBE.X86_64.returnWord child).Contains address →
    (p.scope initial size).exclusive address
  aligned : child.regs.rsp.toNat % 16 = 8
  returnStackCanonical : canonical (child.regs.rsp + 8#64) = true
  exitTarget : canonical (p.loadBE + 25#64) = true
  loopTarget : canonical (p.loadBE + 2#64) = true
  returnCanonical : canonical (Discv5.LoadBE.X86_64.continuation child) = true
  returnInCaller : p.code.Contains (Discv5.LoadBE.X86_64.continuation child)

theorem Entry.loadBE_entry {p : Program} {a : Authority} {initial child : Cpu} {packet : ByteList}
    {node : EthLibPacket.Networking.Discv5.NodeId} (entry : Entry p a initial packet node)
    (loan : SequenceLoan p initial child packet.size) :
    Discv5.LoadBE.X86_64.Entry (loadBEGrants a) child 8 := by
  have inLoad (address : Val) (h : (Discv5.LoadBE.X86_64.code child).Contains address) :
      p.loadBECode.Contains address := by
    simpa only [Discv5.LoadBE.X86_64.code, Program.loadBECode, loan.pc,
      Discv5.Baseline.Region.Contains, Region.Contains] using h
  refine ⟨loan.live, Nat.le_refl 8, loan.count, ?_, ?_, loan.sourceValid, loan.stackValid, loan.aligned,
    loan.forward, loan.returnStackCanonical, ?_, ?_, loan.returnCanonical, ?_, ?_, ?_, ?_, ?_⟩
  · rw [loan.pc]
    exact loan.images.loadBE
  · simpa only [Discv5.LoadBE.X86_64.code, Program.loadBECode, loan.pc, Discv5.Baseline.Region.Valid,
      Region.Valid] using entry.loadBEPlaced
  · rw [loan.pc]
    exact loan.exitTarget
  · rw [loan.pc]
    exact loan.loopTarget
  · intro address h
    exact entry.code _ (.inr (.inr (.inl (inLoad _ h))))
  · intro address h
    exact entry.read _ (loan.sourceHeld _ h)
  · intro address h
    exact entry.read _ (.inr (loan.stackHeld _ h))
  · intro h
    exact entry.callerLoadBEApart _ ⟨loan.returnInCaller, inLoad _ h⟩
  · exact entry.code _ (.inl loan.returnInCaller)

theorem Entry.loadBE_returns {p : Program} {a : Authority} {initial child : Cpu} {packet : ByteList}
    {node : EthLibPacket.Networking.Discv5.NodeId} (entry : Entry p a initial packet node)
    (loan : SequenceLoan p initial child packet.size) :
    ∃ out events, Discv5.LoadBE.X86_64.Completed child out events ∧
      events.length = 68 ∧ out.ms = none ∧
      out.regs.rsp = child.regs.rsp + 8#64 ∧ out.rip = Discv5.LoadBE.X86_64.continuation child ∧
      Discv5.LoadBE.X86_64.Returns child out ∧
      out.regs.rax.toNat = Discv5.LoadBE.reference (Discv5.LoadBE.X86_64.payload child 8) ∧
      (∀ event ∈ events, Discv5.LoadBE.X86_64.Granted (loadBEGrants a) child 8 event) ∧
      out.mem = child.mem := by
  have ready := entry.loadBE_entry loan
  have verified := _root_.X86_64.discv5_load_be.equal
  obtain ⟨out, events, ran, budget, _, _⟩ := verified.termination _ _ _ ready
  obtain ⟨pc, sp, live, save⟩ := verified.abi _ _ _ _ _ ready ran
  obtain ⟨bytes, _⟩ := verified.reference _ _ _ _ _ ready ran
  obtain ⟨access, frame⟩ := verified.memorySafety _ _ _ _ _ ready ran
  exact ⟨out, events, ran, budget, live, sp, pc, save, bytes, access, frame⟩

end Discv5.PacketDecode.X86_64
