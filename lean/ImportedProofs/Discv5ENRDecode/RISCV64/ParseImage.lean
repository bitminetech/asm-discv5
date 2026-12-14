import ImportedProofs.Discv5ENRDecode.RISCV64.ParsePlacement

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
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (read8_of_cell canExec_cells_eq caller_region_contains_offset)
open Rlp.RISCV64 (Routine)

variable {linked : LinkedImage} {s t : CPU} {input : ByteList} {size : Nat}

def rlpText (linked : LinkedImage) (r : Routine) : Region :=
  ⟨r.address (parserAddress linked), byteLength r.instructions + 2⟩

theorem rlp_geometry (linked : LinkedImage) (r : Routine) : (rlpText linked r).Valid := by
  unfold Region.Valid
  cases linked <;> cases r <;> decide +kernel

theorem decode_region (linked : LinkedImage) : rlpText linked .decode = parseCode linked := by
  unfold rlpText parseCode Routine.address Routine.offset Rlp.RISCV64.decodeOffset
  rw [BitVec.add_zero]
  rfl

theorem decode_extent (linked : LinkedImage) (j : Nat)
    (fit : j < byteLength Routine.decode.instructions + 2) :
    (parseCode linked).Contains (Routine.decode.address (parserAddress linked) + BitVec.ofNat 64 j) := by
  rw [← decode_region]
  exact caller_region_contains_offset _ (rlp_geometry linked .decode) j fit

theorem write_excludes_exec (m : Memory) {a : Addr} (write : m.canWrite a 1 = true)
    (exec : (m.perm a).x = true) : False := by
  simp [Arm64.Memory.canWrite, Arm64.Memory.allPerm, exec] at write

theorem parser_text_kept (args : ParserArgs linked s input t) (b : Buffers s input size)
    (call : AtZero linked s (zeroStart linked s)) (enough : 10240 ≤ size)
    {a : Addr} (exec : (s.mem.perm a).x = true) : t.mem.cells a = s.mem.cells a := by
  have stack : ¬(stackBuffer s).Contains a :=
    fun hit => write_excludes_exec s.mem (b.stack.writes _ hit) exec
  have scratch : ¬(scratchBuffer s size).Contains a :=
    fun hit => write_excludes_exec s.mem (b.scratch.writes _ hit) exec
  have output : ¬(outputBuffer s).Contains a :=
    fun hit => write_excludes_exec s.mem (b.output.writes _ hit) exec
  rw [parser_outside args b enough (fun hit => scratch (b.table_inside enough _ hit)),
    zero_outside call output, b.saved_outside stack]

theorem parser_image (args : ParserArgs linked s input t) (b : Buffers s input size)
    (call : AtZero linked s (zeroStart linked s)) (enough : 10240 ≤ size)
    (image : Rlp.RISCV64.LinkedImage (parserAddress linked) s) :
    Rlp.RISCV64.LinkedImage (parserAddress linked) t := by
  have cells (r : Routine) (j : Nat) (fit : j < byteLength r.instructions + 2) :=
    parser_text_kept args b call enough
      ((Crypto.ARM64.Imported.allPerm_true_iff s.mem (·.x) _ _).mp (image.executable r) j fit)
  constructor
  · intro r j fit
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ (cells r j (by omega)))).trans (image.loaded r j fit)
  · intro r
    exact (canExec_cells_eq s.mem _ (r.address (parserAddress linked)) _
      (fun j fit => (cells r j fit).symm)).symm.trans (image.executable r)

end Discv5.ENRDecode.RISCV64
