import ImportedProofs.Discv5ENRDecode.RISCV64.ParseResult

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
open Rlp.Layout (ItemsAt)
open Rlp.Reference (Record WellFormed)
open Discv5.RLPDecode (Invocation)

variable {layout : TranslatedMemory} {ram : Addr → Prop} {m out : RegisterMachine}
  {s t u : CPU} {linked : LinkedImage} {size : Nat} {input : ByteList}
  {ok : 0 < input.bytes.size ∧ input.bytes.size ≤ 300}
  {peers : List (Option (PeerWrite layout ram))}

def KeepsReads (s u : CPU) : Prop :=
  ∀ a, s.mem.canRead a 1 = true → u.mem.canRead a 1 = true

theorem KeepsReads.store {a x : Addr} (h : KeepsReads s t) (mem : u.mem = t.mem.write64 a x) :
    KeepsReads s u := by
  intro p hp
  rw [mem]
  exact Crypto.ARM64.Imported.canRead_write64 _ _ _ _ _ (h p hp)

private theorem clear_reads (u : CPU) (a : Addr) (before : u.mem.canRead a 1 = true) :
    (clearMemory u).canRead a 1 = true := by
  by_cases hit : (zeroRegion u).Contains a
  · have same : (clearMemory u).cells a = (u.mem.write8 a 0).cells a := if_pos hit
    rw [(cells_permit _ _ same).1]
    exact Crypto.ARM64.Imported.canRead_write8 _ _ _ _ _ before
  · rw [(cells_permit _ _ (clear_outside _ hit)).1]
    exact before

theorem ParseRun.keepsReads (run : ParseRun layout ram linked s input ok m t peers out u)
    (args : ParserArgs linked s input t) (call : AtZero linked s (zeroStart linked s)) :
    KeepsReads s u := by
  intro a ha
  rw [run.edits, args.memory]
  apply edits_read
  apply Crypto.ARM64.Imported.canRead_write64
  have before : (zeroStart linked s).mem.canRead a 1 = true := by
    rw [call.memory]
    exact Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ _ _ _ ha
  exact clear_reads (zeroStart linked s) a before

structure Parsed (linked : LinkedImage) (s : CPU) (input : ByteList) (size : Nat) (u : CPU) : Prop where
  buffers : Buffers s input size
  enough : 10240 ≤ size
  admitted : 0 < input.bytes.size ∧ input.bytes.size ≤ 300
  image : Resident linked u
  pc : u.pc = linkedAddress linked + 102#64
  frame : ExitFrame s u
  record : u.reg 9 = s.reg 10
  scratch : u.reg 18 = s.reg 11
  output : u.reg 19 = s.reg 12
  payload : u.reg 20 = s.reg 10 + BitVec.ofNat 64 input.offset
  table : Readable u.mem (tableRegion s)
  result : (parseRequest s input admitted).resultAt u.mem.read8 (u.reg 10).toNat
  permissions : KeepsReads s u
  kept : ∀ a, ¬(scratchBuffer s size).Contains a → u.mem.cells a = (cleared (zeroStart linked s)).mem.cells a

theorem ParseRun.parsed (run : ParseRun layout ram linked s input ok m t peers out u)
    (args : ParserArgs linked s input t) (b : Buffers s input size) (enough : 10240 ≤ size)
    (call : AtZero linked s (zeroStart linked s)) (entryImage : Resident linked s)
    (image : Resident linked t) (view : VirtualState layout out u)
    (observed : ∀ a, (tableRegion s).Contains a → layout.observed a) :
    Parsed linked s input size u :=
  ⟨b, enough, ok, run.resident image b enough entryImage, run.pc, run.exit_frame args b enough call,
    (run.kept 9 (by decide)).trans args.record, (run.kept 18 (by decide)).trans args.scratch,
    (run.kept 19 (by decide)).trans args.output, (run.kept 20 (by decide)).trans args.bytes,
    run.table_read args b enough call, run.semantic view observed, run.keepsReads args call,
    fun _ => run.intact args b enough⟩

theorem parser_branch (p : Parsed linked s input size u) :
    Executed linked u .at102 (Block.at102.out linked u) := by
  apply execute_block _ p.image
  simp [Enabled, Block.code, scalar_aligned, scalar_data, Op.accesses, p.pc]

theorem parser_branch_shape (linked : LinkedImage) (u : CPU) :
    let a := Block.at102.out linked u
    a.pc = (if (u.reg 10).toNat = 0 then u.pc + 4#64 else u.pc + 902#64) ∧
    (∀ r, a.reg r = u.reg r) ∧ a.mem = u.mem := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_pc, branch_reg, branch_mem]
  simp [Branch.taken, nat_zero]
  rfl

theorem parser_branch_trace (linked : LinkedImage) (pc : t.pc = u.pc) :
    Block.at102.trace linked t = Block.at102.trace linked u := by
  simp [Block.trace, Block.code, codeEvents, scalar_data, Op.accesses, pc]

theorem Parsed.rejected (p : Parsed linked s input size u) {failure : Rlp.Reference.Status}
    (error : Discv5.RLPDecode.reference .enr input.bytes = .error failure) :
    let a := Block.at102.out linked u
    let t := invalidResult linked a
    LocalRun linked u 17 (Block.at102.trace linked u ++ invalidEvents linked a) t ∧
      ABIReturn s (invalidState linked a) t ∧ t.reg 10 = outcomeStatus (reference size input.bytes) ∧
      t.mem = u.mem := by
  have bad := Portable.malformedRecordReference p.enough p.admitted error
  have result := p.result
  simp only [Invocation.resultAt, parseRequest, error] at result
  obtain ⟨next, regs, mem⟩ := parser_branch_shape linked u
  rw [if_neg result.2.1, p.pc, BitVec.add_assoc] at next
  have branch := parser_branch p
  obtain ⟨run, abi, code, same⟩ := invalid_return branch.loaded next
    (p.frame.keep (regs 2) mem) p.buffers.even
  rw [bad]
  exact ⟨branch.run.thenRun run, abi, code, same.trans mem⟩

theorem Parsed.accepted (p : Parsed linked s input size u) {rows : Array Record}
    (decoded : Discv5.RLPDecode.reference .enr input.bytes = .ok rows) :
    (Block.at102.out linked u).pc = linkedAddress linked + 106#64 ∧
    ItemsAt u.mem.read8 (tableRegion s) 24 rows ∧ WellFormed rows input.bytes := by
  have result := p.result
  simp only [Invocation.resultAt, parseRequest, decoded] at result
  obtain ⟨next, _⟩ := parser_branch_shape linked u
  rw [if_pos result.1, p.pc, BitVec.add_assoc] at next
  exact ⟨next, result.2.1, result.2.2.1⟩

end Discv5.ENRDecode.RISCV64
