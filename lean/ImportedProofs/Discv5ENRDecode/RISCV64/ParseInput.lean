import ImportedProofs.Discv5ENRDecode.RISCV64.ParseImage

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


open Crypto.Baseline (Region)
open Crypto.Reference (ByteList)
open Crypto.ARM64.Imported (canRead_write64)
open Rlp.RISCV64 (Routine OperandGrants)

variable {linked : LinkedImage} {s t : CPU} {input : ByteList} {size : Nat}

theorem cells_permit (m n : Memory) {a : Addr} (eq : m.cells a = n.cells a) :
    m.canRead a 1 = n.canRead a 1 ∧ m.canWrite a 1 = n.canWrite a 1 := by
  simp [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.isLazyFree, Arm64.Memory.perm, eq]

theorem parser_loans (args : ParserArgs linked s input t) (b : Buffers s input size)
    (call : AtZero linked s (zeroStart linked s)) (enough : 10240 ≤ size)
    (ok : 0 < input.bytes.size ∧ input.bytes.size ≤ 300) :
    OperandGrants (parseRequest s input ok).call (parsePlace linked s) (parseAuth linked s input) t := by
  constructor
  · intro a _ live
    rw [args.memory]
    apply canRead_write64
    rcases live with hit | hit
    · rw [(cells_permit _ _ (zero_input call b hit)).1]
      exact b.record.reads a hit
    · have inside := b.table_inside enough _ hit
      rw [(cells_permit _ _ (zero_scratch call b inside)).1]
      exact b.scratch.reads a inside
  · intro a _ live
    have inside := b.table_inside enough a live
    rw [args.memory, write64_preserves_write, (cells_permit _ _ (zero_scratch call b inside)).2]
    exact b.scratch.writes a inside

theorem executable_byte {m : Memory} (region : Region) (exec : m.canExec region.base region.bytes = true)
    (a : Addr) (inside : region.Contains a) : (m.perm a).x = true := by
  obtain ⟨lo, hi⟩ := inside
  have index : (a - region.base).toNat < region.bytes := by
    rw [BitVec.toNat_sub_of_le lo]
    omega
  have allowed := (Crypto.ARM64.Imported.allPerm_true_iff m (·.x) _ _).mp exec _ index
  rw [Crypto.ARM64.Imported.address_reconstruct] at allowed
  exact allowed

theorem parser_admission (args : ParserArgs linked s input t) (b : Buffers s input size)
    (call : AtZero linked s (zeroStart linked s)) (enough : 10240 ≤ size)
    (ok : 0 < input.bytes.size ∧ input.bytes.size ≤ 300)
    (image : Rlp.RISCV64.LinkedImage (parserAddress linked) s) :
    Discv5.RLPDecode.RISCV64User.Input (parseRequest s input ok) (parsePlace linked s)
      (parseAuth linked s input) t := by
  obtain ⟨_, _, even, aligned⟩ := parse_geometry linked
  have apart : (parseCode linked).Disjoint (scratchBuffer s size) := by
    intro a h
    apply write_excludes_exec s.mem (b.scratch.writes _ h.2)
    have hit := h.1
    rw [← decode_region] at hit
    exact executable_byte (rlpText linked .decode) (image.executable .decode) a hit
  refine ⟨parser_input args b enough call, parser_sized args b enough, parse_placement b enough apart ok,
    rfl, rfl, args.stack, ?_, args.inputReg, args.table, args.link, even, ?_, aligned,
    parser_image args b call enough image, decode_extent linked, parser_loans args b call enough ok⟩
  · exact (congrArg (fun a : Addr => a.toNat % 16) args.stack).trans b.frame_aligned
  · change t.pc = parserAddress linked + 0#64
    rw [BitVec.add_zero, args.pc]

end Discv5.ENRDecode.RISCV64
