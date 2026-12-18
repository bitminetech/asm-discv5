import ImportedProofs.Secp256k1ECDH.RISCV64.UserDecode
import ImportedProofs.Secp256k1PublicKey.RISCV64.UserProjected
import ImportedProofs.Secp256k1PointMul.RISCV64.UserStep

namespace Discv5.Imported.Secp256k1ECDH.RISCV64

open Secp256k1PublicKey.RISCV64 (Op decodeChunk callerInstruction wrapper_projected_user)

open LeanRV64D
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort
open Crypto.Keccak256 (CodeLoaded DecodedBytes)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 50000 in
private theorem wrapper_packed : instructions.all (fun chunk =>
    @decide (ChunkPacked chunk) (by unfold ChunkPacked; infer_instance)) = true := by
  decide +kernel

set_option maxRecDepth 50000 in
private theorem wrapper_valid : instructions.all (fun chunk => (decodeChunk chunk).any Op.valid) = true := by
  decide +kernel

set_option maxRecDepth 60000 in
theorem wrapper_user_step {base : Addr} {s : CPU} {op : Op} {off : Nat}
    {layout : TranslatedMemory} {m : RegisterMachine}
    (site : DecodedBytes decodeChunk Op.width instructions 0 off op)
    (loaded : CodeLoaded (fun a => UInt8.ofBitVec (s.mem.read8 a)) base instructions)
    (pc : s.pc = base + BitVec.ofNat 64 off)
    (view : VirtualState layout m s) (profile : UserDecodeProfile m)
    (nextProfile : UserDecodeProfile (setNextPC m (s.advance op.width).pc))
    (fetch : FetchAuthority layout m s)
    (data : VirtualData layout (setNextPC m (s.advance op.width).pc) s)
    (even : s.pc.toNat % 2 = 0) (executable : s.mem.canExec s.pc 4 = true)
    (allowed : (op.accesses s).all (Access.permitted s.mem) = true) :
    ∃ ast out, stepScalar.run m = .ok (some ast) out ∧ callerInstruction (op.width, ast) = some op ∧
      VirtualState layout out (op.step s) ∧ SystemRegistersAgree m out ∧ RAMFrame layout.owned m out ∧
      NativeEffects m out := by
  have member : site.bytes ∈ instructions := (congrArg (site.bytes ∈ ·) site.partition).mpr
    (List.mem_append_right _ List.mem_cons_self)
  have packed : ChunkPacked site.bytes := by
    have packed := List.all_eq_true.mp wrapper_packed site.bytes member
    exact @of_decide_eq_true (ChunkPacked site.bytes) (by unfold ChunkPacked; infer_instance) packed
  have valid : op.valid = true := by
    have good := List.all_eq_true.mp wrapper_valid site.bytes member
    simpa only [site.decoded, Option.any_some] using good
  have certificate := wrapper_user_decode m profile _ (DecodedBytes.live_chunk site loaded).1
  obtain ⟨ast, decoded, projected⟩ := certified_packed_chunk_fetched site loaded pc packed certificate
  have compressed := run_currentlyEnabled_zca m profile.misa
  have fetchRun := fetchVirtual layout m s view compressed fetch (halfwordAddress s.pc even) executable
  obtain ⟨out, step, next, system, frame, effects⟩ :=
    wrapper_projected_user view even valid nextProfile data (List.all_eq_true.mp allowed) projected
  exact ⟨ast, out, stepScalar_of_fetch fetchRun decoded compressed step, projected, next, system, frame, effects⟩

end Discv5.Imported.Secp256k1ECDH.RISCV64
