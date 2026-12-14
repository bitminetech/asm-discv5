import ImportedProofs.Discv5ENRDecode.RISCV64.Descriptor

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


open Crypto.Reference (ByteList)

variable {linked : LinkedImage} {s t initial : CPU} {input : ByteList} {size : Nat}

def afterLength (linked : LinkedImage) (s : CPU) (n : Nat) :=
  let a := Block.at60.out linked s
  if n = 0 then a else Block.at68.out linked a

def lengthEvents (linked : LinkedImage) (s : CPU) (n : Nat) :=
  let first := Block.at60.trace linked s
  if n = 0 then first else first ++ Block.at68.trace linked (Block.at60.out linked s)

def lengthTicks (n : Nat) := if n = 0 then 2 else 4

structure LengthPath (linked : LinkedImage) (s : CPU) (n : Nat) (t : CPU) : Prop where
  path : LocalRun linked s (lengthTicks n) (lengthEvents linked s n) t
  image : Resident linked t
  pc : t.pc = if 0 < n ∧ n ≤ 300 then linkedAddress linked + 76#64 else linkedAddress linked + 1004#64
  sp : t.reg 2 = s.reg 2
  record : t.reg 9 = s.reg 9
  scratch : t.reg 18 = s.reg 18
  output : t.reg 19 = s.reg 19
  memory : t.mem = s.mem

theorem length_path (h : Resident linked s) (pc : s.pc = linkedAddress linked + 60#64)
    (read : (Access.read (s.reg 9 + 16#64) .double).permitted s.mem = true)
    {n : Nat} (count : (lengthWord s).toNat = n) :
    LengthPath linked s n (afterLength linked s n) := by
  have a := length_load h pc read
  obtain ⟨next, word, sp, record, scratch, output, mem⟩ := length_load_shape linked s
  rw [count, pc] at next
  by_cases empty : n = 0
  · rw [empty] at next ⊢
    refine ⟨a.run, a.loaded, ?_, sp, record, scratch, output, mem⟩
    simpa [afterLength, BitVec.add_assoc] using next
  rw [if_neg empty, BitVec.add_assoc] at next
  have b := length_limit a.loaded next
  obtain ⟨dest, sp', record', scratch', output', mem'⟩ := length_limit_shape linked (Block.at60.out linked s)
  rw [word, count, next] at dest
  simp only [afterLength, if_neg empty]
  refine ⟨?_, b.loaded, ?_, sp'.trans sp, record'.trans record, scratch'.trans scratch,
    output'.trans output, mem'.trans mem⟩
  · rw [lengthTicks, if_neg empty, lengthEvents, if_neg empty]
    exact a.run.thenRun b.run
  · rw [dest]
    split <;> split <;> first | omega | rw [BitVec.add_assoc]; rfl

theorem length_start (b : Buffers initial input size) (call : AtZero linked initial s)
    (apart : (imageRegion linked).Disjoint (outputBuffer initial)) :
    LengthPath linked (cleared s) input.bytes.size (afterLength linked (cleared s) input.bytes.size) :=
  length_path (zero_resident call apart) call.link
    (descriptor_grant b call 16 (by decide) (by decide)) (length_value b call)

theorem length_trace (linked : LinkedImage) (n : Nat) (pc : s.pc = t.pc) (ptr : s.reg 9 = t.reg 9)
    (count : lengthWord s = lengthWord t) :
    lengthEvents linked s n = lengthEvents linked t n := by
  have same : (Block.at60.out linked s).pc = (Block.at60.out linked t).pc := by
    rw [(length_load_shape linked s).1, (length_load_shape linked t).1, count, pc]
  rw [lengthEvents, lengthEvents, length_load_trace linked pc ptr, length_limit_trace linked same]

theorem ExitFrame.keep (f : ExitFrame initial s) (sp : t.reg 2 = s.reg 2) (mem : t.mem = s.mem) :
    ExitFrame initial t := ⟨sp.trans f.stack, mem.symm ▸ f.values, mem.symm ▸ f.reads⟩

end Discv5.ENRDecode.RISCV64
