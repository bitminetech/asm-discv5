import ImportedProofs.Secp256k1Decompress.RISCV64.UserDecode
import ImportedProofs.Secp256k1PointAffine.RISCV64.UserStep

namespace Discv5.Imported.Secp256k1Decompress.RISCV64

open LeanRV64D
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Images Loaded)
open Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (address_reconstruct)
open Crypto.X25519.Invert.RISCV64 (Op callerInstruction valid)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Secp256k1PointAffine.RISCV64 (affine_projected_user)

def wrapperImage (base : Addr) : Images Unit :=
  ⟨fun _ => instructions, fun _ => base, fun _ => decodeChunk⟩

set_option maxRecDepth 60000
set_option maxHeartbeats 20000000

private theorem packed_image :
    instructions.all (fun chunk =>
      @decide (ChunkPacked chunk) (by unfold ChunkPacked; infer_instance)) = true := by
  decide +kernel

private theorem valid_image :
    instructions.all (fun chunk => (decodeChunk chunk).any valid) = true := by
  decide +kernel

theorem wrapper_chunk_packed (chunk : Array UInt8) (member : chunk ∈ instructions) :
    ChunkPacked chunk :=
  @of_decide_eq_true (ChunkPacked chunk) (by unfold ChunkPacked; infer_instance)
    (List.all_eq_true.mp packed_image _ member)

/-- Fetch, decode and retire a decompression wrapper instruction in the pinned Sail User model. -/
theorem wrapper_user_step {base : Addr} {s : CPU} {op : Op}
    {layout : TranslatedMemory} {m : RegisterMachine}
    (loaded : Loaded (wrapperImage base) s.mem)
    (view : VirtualState layout m s) (profile : UserDecodeProfile m)
    (nextProfile : UserDecodeProfile (setNextPC m (s.advance op.width).pc))
    (fetch : FetchAuthority layout m s)
    (data : VirtualData layout (setNextPC m (s.advance op.width).pc) s)
    (fetched : (wrapperImage base).fetch () s = some op)
    (even : s.pc.toNat % 2 = 0) (executable : s.mem.canExec s.pc 4 = true)
    (allowed : (op.accesses s).all (Access.permitted s.mem) = true) :
    ∃ ast out, stepScalar.run m = .ok (some ast) out ∧ callerInstruction (op.width, ast) = some op ∧
      VirtualState layout out (op.step s) ∧ SystemRegistersAgree m out ∧ RAMFrame layout.owned m out ∧
      NativeEffects m out := by
  let image := wrapperImage base
  let off := (s.pc - image.address ()).toNat
  have atPC : s.pc = image.address () + BitVec.ofNat 64 off := (address_reconstruct _ _).symm
  have d : ∃ localOp, image.decode () off = some localOp := by
    unfold Images.fetch at fetched
    obtain ⟨found, h, _⟩ := Option.bind_eq_some_iff.mp fetched
    exact ⟨found, h⟩
  obtain ⟨localOp, h⟩ := d
  have same : localOp = op := Option.some.inj ((image.fetch_loaded loaded atPC
    (s.pc - image.address ()).isLt h).symm.trans fetched)
  subst localOp
  obtain ⟨site⟩ := image.decoded_bytes h
  have member : site.bytes ∈ image.bytes () := (congrArg (site.bytes ∈ ·) site.partition).mpr
    (List.mem_append_right _ List.mem_cons_self)
  have code := loaded.bytes ()
  have certificate := wrapper_user_decode m profile _ (DecodedBytes.live_chunk site code).1
  have packed := wrapper_chunk_packed _ member
  have decodedOp : decodeChunk site.bytes = some op := site.decoded
  have legal : valid op = true := by
    have checked := List.all_eq_true.mp valid_image site.bytes member
    simpa only [decodedOp, Option.any_some] using checked
  obtain ⟨ast, decoded, projected⟩ := certified_packed_chunk_fetched site code atPC packed certificate
  have compressed := run_currentlyEnabled_zca m profile.misa
  have fetchRun := fetchVirtual layout m s view compressed fetch (halfwordAddress s.pc even) executable
  obtain ⟨out, step, next, system, frame, effects⟩ := affine_projected_user view even legal nextProfile data
    (List.all_eq_true.mp allowed) projected
  exact ⟨ast, out, stepScalar_of_fetch fetchRun decoded compressed step, projected, next, system, frame, effects⟩

end Discv5.Imported.Secp256k1Decompress.RISCV64
