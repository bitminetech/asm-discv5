import ImportedProofs.Discv5ENRDecode.RISCV64.ParseSetup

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
open Crypto.ARM64.Imported (caller_region_write caller_region_contains_offset)

variable {initial s t : CPU} {linked : LinkedImage} {input : ByteList} {size : Nat}

theorem table_access (b : Buffers initial input size) (call : AtZero linked initial s)
    (enough : 10240 ≤ size) :
    (Access.write (tablePtr (cleared s)) .double).permitted (cleared s).mem = true := by
  unfold tablePtr
  rw [cleared_reg s 18 (by decide) (by decide), call.scratch]
  simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
  constructor
  · have a := b.arguments 11 (by simp)
    rw [BitVec.toNat_add]
    change ((initial.reg 11).toNat + 480) % 2^64 % 8 = 0
    omega
  · apply caller_region_write _ (scratchBuffer initial size) b.scratch.valid _ 480 8
    · change 480 + 8 ≤ size
      omega
    · intro a hit
      have eq := zero_scratch call b hit
      simpa only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.perm, eq]
        using b.scratch.writes a hit

theorem parse_grant (b : Buffers initial input size) (call : AtZero linked initial s)
    (enough : 10240 ≤ size) (admitted : 0 < input.bytes.size ∧ input.bytes.size ≤ 300)
    (path : LengthPath linked (cleared s) input.bytes.size t) :
    AtParser linked t (parserStart linked t) := by
  apply reach_parser path.image (path.pc.trans (if_pos admitted))
  · rw [path.record, path.memory]
    exact descriptor_grant b call 8 (by decide) (by decide)
  · rw [tablePtr, path.scratch, path.memory]
    exact table_access b call enough

structure ParserArgs (linked : LinkedImage) (initial : CPU) (input : ByteList) (a : CPU) : Prop where
  pc : a.pc = parserAddress linked
  link : a.reg 1 = linkedAddress linked + 102#64
  stack : a.reg 2 = frameBase initial
  inputReg : a.reg 10 = initial.reg 10
  table : a.reg 11 = initial.reg 11 + 480#64
  bytes : a.reg 20 = initial.reg 10 + BitVec.ofNat 64 input.offset
  record : a.reg 9 = initial.reg 10
  scratch : a.reg 18 = initial.reg 11
  output : a.reg 19 = initial.reg 12
  memory : a.mem = (cleared (zeroStart linked initial)).mem.write64 (initial.reg 11 + 480#64) 9624#64

theorem parse_args (b : Buffers initial input size)
    (call : AtZero linked initial (zeroStart linked initial))
    (path : LengthPath linked (cleared (zeroStart linked initial)) input.bytes.size t)
    (parser : AtParser linked t s) : ParserArgs linked initial input s := by
  have r := path.record.trans ((cleared_reg _ 9 (by decide) (by decide)).trans call.record)
  have a := path.scratch.trans ((cleared_reg _ 18 (by decide) (by decide)).trans call.scratch)
  have p := path.output.trans ((cleared_reg _ 19 (by decide) (by decide)).trans call.output)
  refine ⟨parser.pc, parser.link, parser.sp.trans (path.sp.trans (zero_frame call b).stack),
    parser.input.trans r, ?_, ?_, parser.record.trans r, parser.scratch.trans a,
    parser.output.trans p, ?_⟩
  · rw [parser.table, tablePtr, a]
  · rw [parser.payload, inputOffset, path.memory, path.record, offset_value b call,
      cleared_reg _ 9 (by decide) (by decide), call.record, BitVec.add_comm]
  · rw [parser.memory, withTable, tablePtr, a, path.memory]

end Discv5.ENRDecode.RISCV64
