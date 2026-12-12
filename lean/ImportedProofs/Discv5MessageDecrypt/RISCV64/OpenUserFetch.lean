import ImportedProofs.Discv5MessageDecrypt.RISCV64.OpenUserDecode
import ImportedProofs.Discv5ReseedRISCV64.UserSHAPath

namespace Discv5.MessageDecrypt.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Keccak256 (DecodedBytes)
open Crypto.AES128GCMAD.RISCV64 (Code instructions)
open Crypto.AES128CTR.RISCV64 (decodeChunk validAES)
open Discv5.Reseed.RISCV64
open Discv5.SendWhoareyou.RISCV64 (aesProjected)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 1000000
set_option maxHeartbeats 18000000

private theorem open_chunks_packed :
    ∀ chunk ∈ instructions, ChunkPacked chunk := by
  have packed : instructions.all (fun c =>
      @decide (ChunkPacked c) (by unfold ChunkPacked; infer_instance)) = true := by decide +kernel
  intro chunk member
  exact @of_decide_eq_true (ChunkPacked chunk) (by unfold ChunkPacked; infer_instance)
    (List.all_eq_true.mp packed chunk member)

private theorem open_op_valid {off : Nat} {op : Crypto.AES128CTR.RISCV64.Op}
    (site : DecodedBytes decodeChunk Crypto.AES128CTR.RISCV64.Op.width instructions 0 off op) :
    validAES op = true := by
  have valid : instructions.all (fun chunk => (decodeChunk chunk).any validAES) = true := by decide +kernel
  have member : site.bytes ∈ instructions := (congrArg (site.bytes ∈ ·) site.partition).mpr
    (List.mem_append_right _ List.mem_cons_self)
  simpa [site.decoded] using List.all_eq_true.mp valid site.bytes member

theorem open_fetched_in_user_mode {layout : TranslatedMemory} {base : Addr} {s : CPU}
    {m : RegisterMachine} {off : Nat} {op : Crypto.AES128CTR.RISCV64.Op}
    (view : VirtualState layout m s) (profile : UserDecodeProfile m)
    (nextProfile : UserDecodeProfile (setNextPC m (s.advance op.width).pc))
    (fetchAuthority : FetchAuthority layout m s)
    (data : VirtualData layout (setNextPC m (s.advance op.width).pc) s)
    (code : Code base s) (pc : s.pc = base + BitVec.ofNat 64 off)
    (site : DecodedBytes decodeChunk Crypto.AES128CTR.RISCV64.Op.width instructions 0 off op)
    (even : s.pc.toNat % 2 = 0) (executable : s.mem.canExec s.pc 4 = true)
    (allowed : (op.accesses s).all (Access.permitted s.mem) = true) :
    ∃ ast out, stepScalar.run m = .ok (some ast) out ∧ aesInstruction (op.width, ast) = some op ∧
      VirtualState layout out (op.step s) ∧ SystemRegistersAgree m out ∧
      RAMFrame layout.owned m out ∧ NativeEffects m out := by
  have member : site.bytes ∈ instructions := (congrArg (site.bytes ∈ ·) site.partition).mpr
    (List.mem_append_right _ List.mem_cons_self)
  have certificate := openUserDecoder m profile _ (DecodedBytes.live_chunk site code).1
  obtain ⟨ast, decode, projected⟩ := certified_packed_chunk_fetched site code pc
    (open_chunks_packed _ member) certificate
  have compressed := run_currentlyEnabled_zca m profile.misa
  have actualFetch := fetchVirtual layout m s view compressed fetchAuthority (halfwordAddress s.pc even) executable
  obtain ⟨out, step, next, system, frame, effects⟩ :=
    aesProjected view even (open_op_valid site) nextProfile data (List.all_eq_true.mp allowed) projected
  exact ⟨ast, out, stepScalar_of_fetch actualFetch decode compressed step, projected, next, system, frame, effects⟩

#print axioms open_fetched_in_user_mode
end Discv5.MessageDecrypt.RISCV64
