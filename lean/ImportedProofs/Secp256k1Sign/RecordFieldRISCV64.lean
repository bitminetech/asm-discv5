import ImportedProofs.Secp256k1Sign.RecordBytesRISCV64
import ImportedProofs.Secp256k1Sign.RecordTable
import Proofs.Discv5RLPBytesEthLib

namespace Discv5.RecordBuild.RISCV64
open LeanRV64D
open Discv5.Copy.RISCV64 (Placement outputMemory)
open Discv5.RLPBytes.RISCV64

set_option maxRecDepth 24000
set_option maxHeartbeats 1500000

variable {p : Placement} {base : BitVec 64} {s t : Machine} {xs0 : List UInt8}

structure EncodedField (p : Placement) (base : BitVec 64) (xs0 : List UInt8) (s t : Machine) (trace : List Access) : Prop where
  run : Completed p base s t trace
  bound : trace.length ≤ 79 + 7 * (inputValue s).toNat
  memory : t.mem = (outputMemory p s (pointer s) (field xs0)).mem
  cursor : t.regs.get? .x10 = some (pointer s + BitVec.ofNat 64 (field xs0).length)
  restored : t.regs.get? .PC = some (link s) ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧ t.regs.get? .x1 = s.regs.get? .x1 ∧ Kept s t
  safe : ∀ ev ∈ trace, Granted p base s ev
  frame : ∀ physical, ¬ OutputBacking p s physical → t.mem[physical]? = s.mem[physical]?

theorem encode_field (grant : Entry p s base)
    (input : dataBytes p s = xs0.map UInt8.toBitVec) (fits : xs0.length < 2^64) :
    ∃ u trace, EncodedField p base xs0 s u trace := by
  obtain ⟨u, trace, run, bound, _⟩ := _root_.RISCV64.discv5_rlp_bytes.equal.termination p s base grant
  obtain ⟨wire,equal,mem,cursor⟩ := _root_.RISCV64.discv5_rlp_bytes.equal.reference p s base u trace grant run
  rw [input, RLPBytes.ethlib_equivalent _ (by simpa using fits)] at equal
  cases equal
  have access := _root_.RISCV64.discv5_rlp_bytes.equal.memorySafety p s base u trace grant run
  exact ⟨u, trace, run, bound, mem, cursor, _root_.RISCV64.discv5_rlp_bytes.equal.abi p s base u trace grant run,
    access.1, access.2.1⟩

theorem field_trace {u v : Machine} {xs ys : List Access}
    (one : Entry p s base) (two : Entry p t base) (same : SamePublic p s t)
    (left : EncodedField p base xs0 s u xs)
    (right : EncodedField p base xs0 t v ys) : xs = ys :=
  _root_.RISCV64.discv5_rlp_bytes.equal.publicTrace p base s t u v xs ys one two same left.run right.run

end Discv5.RecordBuild.RISCV64
