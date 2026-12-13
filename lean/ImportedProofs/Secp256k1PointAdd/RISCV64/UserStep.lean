import Proofs.Baseline
import ImportedProofs.Secp256k1PointAdd.RISCV64.Replay
import ImportedProofs.Secp256k1PointAffine.RISCV64.UserProjected
import ImportedProofs.Discv5ReseedRISCV64.UserSHAPath
import Models.RISCV64RAMFrame

namespace Discv5.Imported.Secp256k1PointAdd.RISCV64

open Secp256k1PointDouble (Point FieldElement prime montgomeryPoint montgomeryDecode
  prime_positive prime_le_radix residue_reduced b3_reduced b3_decodes montgomery_residue Valid)

open LeanRV64D
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Images Loaded)
open Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (address_reconstruct)
open Crypto.X25519.Invert.RISCV64 (Op callerInstruction valid)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)

structure UserCertificates (images : Images Image) : Prop where
  packed : ∀ r chunk, chunk ∈ images.bytes r → ChunkPacked chunk
  valid : ∀ r chunk op, chunk ∈ images.bytes r → images.decoder r chunk = some op → valid op = true
  decoder : ∀ r m, UserDecodeProfile m → ∀ i < (images.bytes r).length,
    ChunkImageDecodeAt callerInstruction (images.decoder r) (images.bytes r) m i

set_option maxRecDepth 60000 in
theorem user_double_step {base : Addr} {r : Image} {s : CPU} {op : Op}
    {layout : TranslatedMemory} {m : RegisterMachine}
    (cert : UserCertificates (familyAt base)) (loaded : Loaded (familyAt base) s.mem)
    (view : VirtualState layout m s) (profile : UserDecodeProfile m)
    (nextProfile : UserDecodeProfile (setNextPC m (s.advance op.width).pc))
    (fetch : FetchAuthority layout m s)
    (data : VirtualData layout (setNextPC m (s.advance op.width).pc) s)
    (fetched : (familyAt base).fetch r s = some op)
    (even : s.pc.toNat % 2 = 0) (executable : s.mem.canExec s.pc 4 = true)
    (allowed : (op.accesses s).all (Access.permitted s.mem) = true) :
    ∃ ast out, stepScalar.run m = .ok (some ast) out ∧ callerInstruction (op.width, ast) = some op ∧
      VirtualState layout out (op.step s) ∧ SystemRegistersAgree m out ∧ RAMFrame layout.owned m out ∧
      NativeEffects m out := by
  let images := familyAt base
  let off := (s.pc - images.address r).toNat
  have atPC : s.pc = images.address r + BitVec.ofNat 64 off := (address_reconstruct _ _).symm
  have d : ∃ localOp, images.decode r off = some localOp := by
    unfold Images.fetch at fetched
    obtain ⟨found, h, _⟩ := Option.bind_eq_some_iff.mp fetched
    exact ⟨found, h⟩
  obtain ⟨localOp, h⟩ := d
  have same : localOp = op := Option.some.inj ((images.fetch_loaded loaded atPC
    (s.pc - images.address r).isLt h).symm.trans fetched)
  subst localOp
  obtain ⟨site⟩ := images.decoded_bytes h
  have member : site.bytes ∈ images.bytes r := (congrArg (site.bytes ∈ ·) site.partition).mpr
    (List.mem_append_right _ List.mem_cons_self)
  have code := loaded.bytes r
  have certificate := cert.decoder r m profile _ (DecodedBytes.live_chunk site code).1
  obtain ⟨ast, decoded, projected⟩ := certified_packed_chunk_fetched site code atPC
    (cert.packed r _ member) certificate
  have compressed := run_currentlyEnabled_zca m profile.misa
  have fetchRun := fetchVirtual layout m s view compressed fetch (halfwordAddress s.pc even) executable
  obtain ⟨out, step, next, system, frame, effects⟩ :=
    Secp256k1PointAffine.RISCV64.affine_projected_user view even (cert.valid r _ _ member site.decoded) nextProfile data
      (List.all_eq_true.mp allowed) projected
  exact ⟨ast, out, stepScalar_of_fetch fetchRun decoded compressed step, projected, next, system, frame, effects⟩

end Discv5.Imported.Secp256k1PointAdd.RISCV64
