import ImportedProofs.Discv5PacketDecode.X86_64.Calls

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline Crypto.AES128CTR.X86_64
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Poly1305.X86_64 (callerStack)

structure CtrPointers (initial child : Cpu) : Prop where
  stack : child.regs.get .rsp = initial.regs.get .rsp - 1120#64
  key : child.regs.get .rdi = (nodeIdRegion initial).base
  counter : child.regs.get .rsi = (headerRegion initial).base
  input : child.regs.get .rdx = initial.regs.get .rsp - 1112#64
  output : child.regs.get .rcx = initial.regs.get .rsp - 1112#64 + 520#64

theorem CtrPointers.allocation {initial child : Cpu} (placed : CtrPointers initial child) :
    wrapperAllocation child = regionSlice (stackRegion initial) 0 1432 := by
  simp only [wrapperAllocation, wrapperStack, callerStack, regionSlice, stackRegion, placed.stack,
    BitVec.sub_sub, BitVec.add_zero]
  rfl

theorem CtrPointers.frame {initial child : Cpu} (placed : CtrPointers initial child) :
    wrapperFrameRegion child = regionSlice (stackRegion initial) 664 768 := by
  simp only [wrapperFrameRegion, wrapperStack, callerStack, regionSlice, stackRegion, placed.stack,
    BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem CtrPointers.inputRegion {initial child : Cpu} (placed : CtrPointers initial child) :
    wrapperInputRegion child 520 = regionSlice (stackRegion initial) 1432 520 := by
  simp only [wrapperInputRegion, regionSlice, stackRegion, placed.input,
    BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem CtrPointers.outputRegion {initial child : Cpu} (placed : CtrPointers initial child) :
    wrapperOutputRegion child 520 = regionSlice (stackRegion initial) 1952 520 := by
  simp only [wrapperOutputRegion, regionSlice, stackRegion, placed.output,
    BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem CtrPointers.keyRegion {initial child : Cpu} (placed : CtrPointers initial child) :
    expandKeyRegion child = regionSlice (nodeIdRegion initial) 0 16 := by
  simp [expandKeyRegion, regionSlice, placed.key]

theorem CtrPointers.counterRegion {initial child : Cpu} (placed : CtrPointers initial child) :
    ctrCounterRegion child = regionSlice (headerRegion initial) 0 16 := by
  simp [ctrCounterRegion, regionSlice, placed.counter]

theorem Entry.stack_valid {p : Program} {a : Authority} {s : Cpu} {packet : ByteList}
    {node : EthLibPacket.Networking.Discv5.NodeId} (entry : Entry p a s packet node) :
    (stackRegion s).Valid := by
  change (s.regs.rsp - 2544#64).toNat + 2544 ≤ 2^64
  rw [BitVec.toNat_sub_of_le (by exact entry.stackLow)]
  change s.regs.rsp.toNat - 2544 + 2544 ≤ 2^64
  have top := entry.stackHigh
  omega

def ctrAuthority (base : Val) (child : Cpu) (a : Authority) : Authority where
  readable address := a.readable address ∧ (wrapperScope base child 520 520).protected address
  writable address := a.writable address ∧ (wrapperScope base child 520 520).exclusive address
  executable address := a.executable address ∧ codeBytes base address

theorem ctr_authority_scoped (base : Val) (child : Cpu) (authority : Authority) :
    ScopedAuthority (wrapperScope base child 520 520) (ctrAuthority base child authority) :=
  ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => .inl (.inr (.inr (.inr (.inl h.2))))⟩

theorem ctr_code_authority {base : Val} {s : Cpu} {a : Authority}
    (original : CtrCodeAuthority base a) : CtrCodeAuthority base (ctrAuthority base s a) := by
  intro routine
  refine ⟨?_, ?_⟩
  · intro byte inside
    obtain ⟨canonicalAddress, executable⟩ := (original routine).code byte inside
    exact ⟨canonicalAddress, executable, ⟨routine, byte, inside, rfl⟩⟩
  · intro p execute write
    exact (original routine).separate p execute.1 write.1

end Discv5.PacketDecode.X86_64
