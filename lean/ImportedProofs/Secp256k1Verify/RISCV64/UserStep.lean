import ImportedProofs.Secp256k1Verify.RISCV64.UserDecode
import ImportedProofs.Secp256k1PointAffine.RISCV64.UserStep

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.RISCV64.Linked (Images Loaded)
open Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (address_reconstruct)
open Crypto.X25519.Invert.RISCV64 (Op callerInstruction sail_shift_right)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.SendWhoareyou.RISCV64 (aesProjected userRegisters)

def wrapperImage (base : Addr) : Images Unit :=
  ⟨fun _ => instructions, fun _ => base, fun _ => decodeChunk⟩

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private theorem packed_image :
    instructions.all (fun chunk =>
      @decide (ChunkPacked chunk) (by unfold ChunkPacked; infer_instance)) = true := by
  decide +kernel

private def verifierValid : Op → Bool
  | .core op => Crypto.AES128CTR.RISCV64.validAES op
  | .shiftRight .. => true

private theorem user_shift_right {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    (view : VirtualState layout m s) (dst src count : Reg) :
    VirtualRetires layout m 4 (.RTYPE (.Regidx count, .Regidx src, .Regidx dst, .SRL))
      ((Op.shiftRight dst src count).step s) :=
  userRegisters view rfl
    (retireGprEffects m s view.regs 4 _ dst _
      (sail_shift_right (setNextPC m (s.advance 4).pc) s (view.regs.next _) dst src count))

private theorem projected_user {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    (view : VirtualState layout m s) {ast : LeanRV64D.instruction} {op : Op}
    (even : s.pc.toNat % 2 = 0) (legal : verifierValid op = true)
    (profile : UserDecodeProfile (setNextPC m (s.advance op.width).pc))
    (data : VirtualData layout (setNextPC m (s.advance op.width).pc) s)
    (permissions : ∀ a ∈ op.accesses s, a.permitted s.mem = true)
    (projected : callerInstruction (op.width, ast) = some op) :
    VirtualRetires layout m op.width ast (op.step s) := by
  generalize w : op.width = bytes at profile data projected ⊢
  unfold callerInstruction at projected
  simp only at projected
  split at projected
  next count src dst =>
    obtain rfl := Option.some.inj projected
    cases count; cases src; cases dst
    subst bytes
    exact user_shift_right view _ _ _
  next =>
    cases h : aesInstruction (bytes, ast) with
    | none => simp [h] at projected
    | some inner =>
      have same : Op.core inner = op := by simpa [h] using projected
      subst op
      subst bytes
      exact aesProjected view even legal profile data permissions h

private theorem valid_image :
    instructions.all (fun chunk => (decodeChunk chunk).any verifierValid) = true := by
  have part0 : ((instructions.drop 0).take 24).all
      (fun chunk => (decodeChunk chunk).any verifierValid) = true := by decide +kernel
  have part1 : ((instructions.drop 24).take 24).all
      (fun chunk => (decodeChunk chunk).any verifierValid) = true := by decide +kernel
  have part2 : ((instructions.drop 48).take 24).all
      (fun chunk => (decodeChunk chunk).any verifierValid) = true := by decide +kernel
  have part3 : ((instructions.drop 72).take 24).all
      (fun chunk => (decodeChunk chunk).any verifierValid) = true := by decide +kernel
  have part4 : ((instructions.drop 96).take 24).all
      (fun chunk => (decodeChunk chunk).any verifierValid) = true := by decide +kernel
  have part5 : ((instructions.drop 120).take 24).all
      (fun chunk => (decodeChunk chunk).any verifierValid) = true := by decide +kernel
  have part6 : ((instructions.drop 144).take 24).all
      (fun chunk => (decodeChunk chunk).any verifierValid) = true := by decide +kernel
  have part7 : ((instructions.drop 168).take 24).all
      (fun chunk => (decodeChunk chunk).any verifierValid) = true := by decide +kernel
  have part8 : ((instructions.drop 192).take 24).all
      (fun chunk => (decodeChunk chunk).any verifierValid) = true := by decide +kernel
  have part9 : ((instructions.drop 216).take 24).all
      (fun chunk => (decodeChunk chunk).any verifierValid) = true := by decide +kernel
  have part10 : ((instructions.drop 240).take 24).all
      (fun chunk => (decodeChunk chunk).any verifierValid) = true := by decide +kernel
  have part11 : ((instructions.drop 264).take 24).all
      (fun chunk => (decodeChunk chunk).any verifierValid) = true := by decide +kernel
  have part12 : ((instructions.drop 288).take 24).all
      (fun chunk => (decodeChunk chunk).any verifierValid) = true := by decide +kernel
  have part13 : ((instructions.drop 312).take 24).all
      (fun chunk => (decodeChunk chunk).any verifierValid) = true := by decide +kernel
  have part14 : ((instructions.drop 336).take 24).all
      (fun chunk => (decodeChunk chunk).any verifierValid) = true := by decide +kernel
  have part15 : ((instructions.drop 360).take 24).all
      (fun chunk => (decodeChunk chunk).any verifierValid) = true := by decide +kernel
  have part16 : ((instructions.drop 384).take 24).all
      (fun chunk => (decodeChunk chunk).any verifierValid) = true := by decide +kernel
  have part17 : ((instructions.drop 408).take 24).all
      (fun chunk => (decodeChunk chunk).any verifierValid) = true := by decide +kernel
  have part18 : ((instructions.drop 432).take 24).all
      (fun chunk => (decodeChunk chunk).any verifierValid) = true := by decide +kernel
  have part19 : ((instructions.drop 456).take 24).all
      (fun chunk => (decodeChunk chunk).any verifierValid) = true := by decide +kernel
  have part20 : ((instructions.drop 480).take 24).all
      (fun chunk => (decodeChunk chunk).any verifierValid) = true := by decide +kernel
  have part21 : ((instructions.drop 504).take 24).all
      (fun chunk => (decodeChunk chunk).any verifierValid) = true := by decide +kernel
  have part22 : ((instructions.drop 528).take 24).all
      (fun chunk => (decodeChunk chunk).any verifierValid) = true := by decide +kernel
  have partition : instructions =
    ((instructions.drop 0).take 24) ++
    ((instructions.drop 24).take 24) ++
    ((instructions.drop 48).take 24) ++
    ((instructions.drop 72).take 24) ++
    ((instructions.drop 96).take 24) ++
    ((instructions.drop 120).take 24) ++
    ((instructions.drop 144).take 24) ++
    ((instructions.drop 168).take 24) ++
    ((instructions.drop 192).take 24) ++
    ((instructions.drop 216).take 24) ++
    ((instructions.drop 240).take 24) ++
    ((instructions.drop 264).take 24) ++
    ((instructions.drop 288).take 24) ++
    ((instructions.drop 312).take 24) ++
    ((instructions.drop 336).take 24) ++
    ((instructions.drop 360).take 24) ++
    ((instructions.drop 384).take 24) ++
    ((instructions.drop 408).take 24) ++
    ((instructions.drop 432).take 24) ++
    ((instructions.drop 456).take 24) ++
    ((instructions.drop 480).take 24) ++
    ((instructions.drop 504).take 24) ++
    ((instructions.drop 528).take 24) := by decide +kernel
  rw [partition]
  simp only [List.all_append, part0, part1, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, part17, part18, part19, part20, part21, part22, Bool.and_self]

theorem wrapper_chunk_packed (chunk : Array UInt8) (member : chunk ∈ instructions) :
    ChunkPacked chunk :=
  @of_decide_eq_true (ChunkPacked chunk) (by unfold ChunkPacked; infer_instance)
    (List.all_eq_true.mp packed_image _ member)

/-- Fetch, decode and retire a verifier wrapper instruction in the pinned Sail User model. -/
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
  have legal : verifierValid op = true := by
    have checked := List.all_eq_true.mp valid_image site.bytes member
    simpa only [decodedOp, Option.any_some] using checked
  obtain ⟨ast, decoded, projected⟩ := certified_packed_chunk_fetched site code atPC packed certificate
  have compressed := run_currentlyEnabled_zca m profile.misa
  have fetchRun := fetchVirtual layout m s view compressed fetch (halfwordAddress s.pc even) executable
  obtain ⟨out, step, next, system, frame, effects⟩ := projected_user view even legal nextProfile data
    (List.all_eq_true.mp allowed) projected
  exact ⟨ast, out, stepScalar_of_fetch fetchRun decoded compressed step, projected, next, system, frame, effects⟩

end Discv5.Imported.Secp256k1Verify.RISCV64
