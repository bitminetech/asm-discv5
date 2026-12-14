import ImportedProofs.Discv5ENRDecode.RISCV64.Wire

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
open Rlp.Reference (Record recordAt WellFormed)

variable {s u v : CPU} {linked : LinkedImage} {rows : Array Record} {size : Nat} {input : ByteList}

def seqLen (rows : Array Record) := (recordAt rows 2).length
def seqFirst (input : ByteList) (rows : Array Record) := input.bytes.data[(recordAt rows 2).offset]!

structure SequenceArgs (s u : CPU) (input : ByteList) (rows : Array Record) : Prop where
  pointer : u.reg 6#5 = seqPointer s input rows
  count : u.reg 7#5 = BitVec.ofNat 64 (seqLen rows)

theorem Reading.seq_empty (r : Reading linked s input rows u)
    (pc : u.pc = linkedAddress linked + 202#64) (hi : 2 < rows.size)
    (args : SequenceArgs s u input rows) :
    let v := Block.at202.out linked u
    Executed linked u .at202 v ∧ Reading linked s input rows v ∧ v.mem = u.mem ∧
    SequenceArgs s v input rows ∧
    v.pc = (if seqLen rows = 0 then linkedAddress linked + 214#64
      else linkedAddress linked + 206#64) := by
  have run := ready202 r.image pc
  obtain ⟨next, mem⟩ := values202 linked u
  refine ⟨run, r.next run (r.cursor.at202 linked) mem, mem,
    ⟨(kept202 linked u 6).trans args.pointer, (kept202 linked u 7).trans args.count⟩, next.trans ?_⟩
  have bound : seqLen rows < 2^64 := r.data.length_fits hi
  rw [args.count, pc]
  simp only [Branch.taken, beq_iff_eq, ← nat_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound,
    BitVec.add_assoc]
  rfl

theorem byte_zero (m : Memory) (a : Addr) (v : UInt8) (h : m.read8 a = v.toBitVec) :
    Branch.taken .eq (Width.load .byte m a) 0#64 = true ↔ v = 0 := by
  simp only [Branch.taken, beq_iff_eq, Width.load, h]
  constructor
  · intro eq
    have n := congrArg BitVec.toNat eq
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_toNat_eq
    simpa using n
  · intro eq
    rw [eq]
    rfl

theorem Reading.seq_head (r : Reading linked s input rows u)
    (pc : u.pc = linkedAddress linked + 206#64) (hi : 2 < rows.size)
    (kind : (recordAt rows 2).kind = .bytes) (nonempty : seqLen rows ≠ 0)
    (wf : WellFormed rows input.bytes) (w : Wire s u input) (args : SequenceArgs s u input rows) :
    let v := Block.at206.out linked u
    Executed linked u .at206 v ∧ Reading linked s input rows v ∧ v.mem = u.mem ∧
    SequenceArgs s v input rows ∧
    v.pc = (if seqFirst input rows = 0 then linkedAddress linked + 1004#64
      else linkedAddress linked + 214#64) := by
  have bound := sequence_range wf hi kind
  have inside : (recordAt rows 2).offset < input.bytes.size := by unfold seqLen at nonempty; omega
  have pointer := args.pointer.trans (sequence_address s input rows)
  have run := ready206 r.image pc (by
    rw [pointer]
    simp [Access.permitted, Width.bytes, w.read _ inside]
    omega)
  obtain ⟨next, mem, _⟩ := values206 linked u
  refine ⟨run, r.next run (r.cursor.at206 linked) mem, mem,
    ⟨(kept206 linked u 6 (by decide)).trans args.pointer, (kept206 linked u 7 (by decide)).trans args.count⟩,
    next.trans ?_⟩
  rw [pointer, pc]
  simp only [byte_zero _ _ _ (w.bytes _ inside), BitVec.add_assoc, seqFirst]
  rfl

end Discv5.ENRDecode.RISCV64
