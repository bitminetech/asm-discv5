import Proofs.Keccak256.ARM64Equal
import ImportedProofs.Discv5HashARM64.Reference

namespace Discv5.Hash.ARM64

open Crypto.ARM64.Imported (memoryBytes32)
open Crypto.Keccak256.ARM64 (Invocation MemoryEntry Result)

abbrev Address := BitVec 64

def rawInput (m : Arm64.Memory) (address : Address) (size : Nat) : ByteArray :=
  ⟨(Vector.ofFn (n := size) fun i => UInt8.ofBitVec (m.read8 (address + BitVec.ofNat 64 i.val))).toArray⟩

@[simp] theorem rawInput_size (memory : Arm64.Memory) (address : Address) (size : Nat) :
    (rawInput memory address size).size = size := by
  simp [rawInput, ByteArray.size]

def selector (s : Arm64.State) : Address := s.readReg64 .x3

def input (s : Arm64.State) : ByteArray :=
  rawInput s.mem (s.readReg64 .x0) (s.readReg64 .x1).toNat

def digestAddress (s : Arm64.State) : Address := s.readReg64 .x2

def message (s : Arm64.State) : Crypto.Reference.ByteList := stackInput (input s)

structure KeccakCall (base : Address) (initial : Arm64.State) where
  cpu : Arm64.State
  fpcr : BitVec 32
  loaded : (Crypto.Keccak256.ARM64.program base).CodeLoaded cpu.mem
  prepared : MemoryEntry base cpu (message initial) 328 (Crypto.Keccak256.machineAuthority cpu.mem)
  output : cpu.readReg64 .x1 = digestAddress initial

def KeccakCall.invocation {base : Address} {initial : Arm64.State}
    (call : KeccakCall base initial) : Invocation base :=
  ⟨call.cpu, call.fpcr, message initial, 328, call.prepared, call.loaded⟩

theorem KeccakCall.digest {base : Address} {initial : Arm64.State}
    (call : KeccakCall base initial) (selected : selector initial ≠ 0)
    {out : Arm64.State} (result : Result call.invocation out) :
    out.readReg64 .x0 = 0 ∧
      memoryBytes32 out.mem (digestAddress initial) =
        (reference (selector initial) (input initial)).2.map UInt8.toBitVec := by
  have status := result.status
  have digest := result.digest
  change memoryBytes32 out.mem (call.cpu.readReg64 .x1) = _ at digest
  rw [call.output] at digest
  simp only [reference, if_neg selected]
  exact ⟨status, digest⟩

theorem KeccakCall.run {base : Address} {initial : Arm64.State}
    (call : KeccakCall base initial) (selected : selector initial ≠ 0)
    (environment : call.invocation.Schedule) :
    ∃ out events, call.invocation.Execution environment events out ∧
      events.length ≤ call.invocation.bound ∧
      (Result call.invocation out.cpu ∧ out.fpcr = call.fpcr) ∧
      (∀ event ∈ events, Crypto.Baseline.CallAccess call.invocation.memory.scope
        (Crypto.ARM64.Imported.observedAccessEvent event)) ∧
      out.cpu.readReg64 .x0 = 0 ∧
      memoryBytes32 out.cpu.mem (digestAddress initial) =
        (reference (selector initial) (input initial)).2.map UInt8.toBitVec := by
  obtain ⟨out, events, execution, bounded, result, access⟩ :=
    Crypto.Keccak256.ARM64.keccak256.equal.referenceAndSafety call.invocation environment
  exact ⟨out, events, execution, bounded, result, fun event present =>
    access event present _ (List.mem_singleton.mpr rfl), call.digest selected result.1⟩

end Discv5.Hash.ARM64
