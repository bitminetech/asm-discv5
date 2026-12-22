import ImportedProofs.Discv5PacketDecode.X86_64.Calls
import Equal.Discv5CopyX86_64

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (Readable Writable)
open Crypto.X86_64 (read64_write64)

def copyGrants (a : Authority) : Discv5.Copy.X86_64.Grants :=
  ⟨a.executable, Readable a, Writable a⟩

theorem call_return_slot (s : Cpu) (target : Val) :
    Discv5.Copy.X86_64.continuation (CallState s target) = s.rip + 5#64 :=
  read64_write64 _ _ _

theorem call_operand_registers (s : Cpu) (target : Val) :
    (CallState s target).regs.rdi = s.regs.rdi ∧
    (CallState s target).regs.rsi = s.regs.rsi ∧
    (CallState s target).regs.rdx = s.regs.rdx ∧
    (CallState s target).regs.rsp = s.regs.rsp - 8#64 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The exact Copy callee's regions embedded into the packet decoder's loan.
A destination in the caller's frame must also be disjoint from the return
slot, since both are exclusive regions of that loan. -/
structure CopyLoan (p : Program) (initial child : Cpu) (size : Nat) : Prop where
  pc : child.rip = p.copy
  live : child.ms = none
  forward : child.flags.df = false
  images : Images p child
  sourceValid : (Discv5.Copy.X86_64.source child).Valid
  destinationValid : (Discv5.Copy.X86_64.destination child).Valid
  stackValid : (Discv5.Copy.X86_64.stack child).Valid
  sourceHeld : ∀ address, (Discv5.Copy.X86_64.source child).Contains address →
    (p.scope initial size).protected address
  destinationHeld : ∀ address, (Discv5.Copy.X86_64.destination child).Contains address →
    (p.scope initial size).exclusive address
  stackHeld : ∀ address, (Discv5.Copy.X86_64.stack child).Contains address →
    (p.scope initial size).exclusive address
  separate : (Discv5.Copy.X86_64.source child).Disjoint (Discv5.Copy.X86_64.destination child)
  separateStack : (Discv5.Copy.X86_64.stack child).Disjoint (Discv5.Copy.X86_64.destination child)
  aligned : child.regs.rsp.toNat % 16 = 8
  canonicalReturn : canonical (Discv5.Copy.X86_64.continuation child) = true
  returnInCaller : p.code.Contains (Discv5.Copy.X86_64.continuation child)

theorem Entry.copy_entry {p : Program} {a : Authority} {initial child : Cpu} {packet : ByteList}
    {node : EthLibPacket.Networking.Discv5.NodeId} (entry : Entry p a initial packet node)
    (loan : CopyLoan p initial child packet.size) :
    Discv5.Copy.X86_64.Entry (copyGrants a) child := by
  have inCopy (address : Val) (h : (Discv5.Copy.X86_64.code child).Contains address) :
      p.copyCode.Contains address := by
    simpa only [Discv5.Copy.X86_64.code, Program.copyCode, loan.pc, Discv5.Baseline.Region.Contains,
      Region.Contains] using h
  refine ⟨?_, loan.live, loan.forward, ?_, loan.sourceValid, loan.destinationValid, loan.stackValid,
    loan.separate, ?_, loan.separateStack, loan.aligned, loan.canonicalReturn, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [loan.pc]
    exact loan.images.copy
  · simpa only [Discv5.Copy.X86_64.code, Program.copyCode, loan.pc, Discv5.Baseline.Region.Valid,
      Region.Valid] using entry.copyPlaced
  · intro address ix dx
    have shared : (p.scope initial packet.size).shared address := by
      change _ ∨ _ ∨ _ ∨ _ ∨ _ ∨ p.executable address ∨ _
      exact .inr (.inr (.inr (.inr (.inr (.inl (.inr (.inl (inCopy address ix))))))))
    exact entry.apart _ shared (loan.destinationHeld _ dx)
  · intro h
    exact entry.callerCopyApart _ ⟨loan.returnInCaller, inCopy _ h⟩
  · exact entry.code _ (.inl loan.returnInCaller)
  · intro address h
    exact entry.code _ (.inr (.inl (inCopy _ h)))
  · intro address h
    exact entry.read _ (loan.sourceHeld _ h)
  · intro address h
    exact entry.read _ (.inr (loan.stackHeld _ h))
  · intro address h
    exact entry.write _ (loan.destinationHeld _ h)

theorem Entry.copy_returns {p : Program} {a : Authority} {initial child : Cpu} {packet : ByteList}
    {node : EthLibPacket.Networking.Discv5.NodeId} (entry : Entry p a initial packet node)
    (loan : CopyLoan p initial child packet.size) :
    ∃ out events, Discv5.Copy.X86_64.Completed child out events ∧
      events.length = child.regs.rdx.toNat + 4 ∧ out.ms = none ∧
      out.regs.rsp = child.regs.rsp + 8#64 ∧ out.rip = Discv5.Copy.X86_64.continuation child ∧
      Discv5.Copy.X86_64.kept out = Discv5.Copy.X86_64.kept child ∧
      out.regs.rax = child.regs.rdi + child.regs.rdx ∧
      Discv5.Copy.X86_64.readBytes out.mem child.regs.rdi child.regs.rdx.toNat =
        Discv5.Copy.X86_64.readBytes child.mem child.regs.rsi child.regs.rdx.toNat ∧
      (∀ event ∈ events, Discv5.Copy.X86_64.Granted (copyGrants a) child event) ∧
      ∀ address, ¬(Discv5.Copy.X86_64.destination child).Contains address →
        out.mem.read address = child.mem.read address := by
  have ready := entry.copy_entry loan
  have verified := _root_.X86_64.discv5_copy.equal
  obtain ⟨out, events, ran, live, budget⟩ := (verified.termination _ _ ready).1
  obtain ⟨save, sp, pc⟩ := verified.abi _ _ _ _ ready ran
  obtain ⟨bytes, result⟩ := verified.reference _ _ _ _ ready ran
  obtain ⟨access, frame⟩ := verified.memorySafety _ _ _ _ ready ran
  exact ⟨out, events, ran, budget, live, sp, pc, save, result, bytes, access, frame⟩

private theorem copy_contains_offset (r : Discv5.Baseline.Region) (valid : r.Valid)
    (i : Nat) (bound : i < r.size) : r.Contains (r.base + BitVec.ofNat 64 i) := by
  change r.base.toNat + r.size ≤ 2 ^ 64 at valid
  simp only [Discv5.Baseline.Region.Contains, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : r.base.toNat + i < 2 ^ 64)]
  omega

theorem copy_events_of_completed {g : Discv5.Copy.X86_64.Grants} {s out : Cpu}
    {events : List Discv5.Copy.X86_64.Observation} (entry : Discv5.Copy.X86_64.Entry g s)
    (completed : Discv5.Copy.X86_64.Completed s out events) :
    events = Discv5.Copy.X86_64.callTrace s.rip s.regs.rdi s.regs.rsi s.regs.rsp s.regs.rdx.toNat := by
  open Discv5.Copy.X86_64 in
  have witness := replay s entry.live entry.dfClear entry.loaded entry.canonicalReturn
    (fun off member hit => by
      have sites : ∀ o ∈ Discv5.Copy.X86_64.offsets, o < Discv5.Copy.Image.x86_64.length := by decide +kernel
      change continuation s = (code s).base + BitVec.ofNat 64 off at hit
      exact entry.externalReturn (hit ▸ copy_contains_offset
        (code s) entry.codeValid off (sites off member)))
    (fun i hi j hj same => entry.separateCode _ (copy_contains_offset (code s) entry.codeValid j hj)
      (same.symm ▸ copy_contains_offset (destination s) entry.destinationValid i hi))
    (fun i hi j hj same => entry.separateStack _ (copy_contains_offset (stack s) entry.stackValid j hj)
      (same.symm ▸ copy_contains_offset (destination s) entry.destinationValid i hi))
    (fun i hi j hj same => entry.separate _ (copy_contains_offset (source s) entry.sourceValid j hj)
      (same.symm ▸ copy_contains_offset (destination s) entry.destinationValid i hi))
  exact (completed.1.unique witness completed.2 rfl).2

end Discv5.PacketDecode.X86_64
