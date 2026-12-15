import ImportedProofs.Discv5HashRISCV64.KeccakUserDecode
import ImportedProofs.Discv5HashRISCV64.KeccakVirtualStep
import ImportedProofs.Discv5ReseedRISCV64.UserSHAPath
import Proofs.Keccak256.RISCV64SailExecution

namespace Discv5.Hash.RISCV64

open LeanRV64D
open Crypto Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Keccak256 (DecodedBytes decodedBytes instructionAt)
open Crypto.Keccak256.RISCV64 (instructions decodeChunk loaded)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Crypto.ARM64.Imported (address_reconstruct)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private theorem checkedOperands :
    instructions.all (fun chunk => (decodeChunk chunk).any validVirtualOp) = true := by decide +kernel

theorem siteOfDecoded {off : Nat} {op : Crypto.Keccak256.RISCV64.Op} (d : Crypto.Keccak256.RISCV64.decodeAt off = some op) :
    Nonempty (DecodedBytes decodeChunk Crypto.Keccak256.RISCV64.Op.width instructions 0 off op) := by
  unfold Crypto.Keccak256.RISCV64.decodeAt instructionAt at d
  obtain ⟨sites, sequence, picked⟩ := Option.bind_eq_some_iff.mp d
  obtain ⟨entry, found, result⟩ := Option.bind_eq_some_iff.mp picked
  have atOffset : entry.1 = off := by simpa using List.find?_some found
  have value : entry.2 = op := Option.some.inj result
  have same : entry = (off, op) := Prod.ext atOffset value
  exact decodedBytes sequence (same ▸ List.mem_of_find?_eq_some found)

theorem virtual_valid {off : Nat} {op : Crypto.Keccak256.RISCV64.Op}
    (decoded : Crypto.Keccak256.RISCV64.decodeAt off = some op) : validVirtualOp op = true := by
  obtain ⟨site⟩ := siteOfDecoded decoded
  have member : site.bytes ∈ instructions := (congrArg (site.bytes ∈ ·) site.partition).mpr
    (List.mem_append_right _ List.mem_cons_self)
  have checked := List.all_eq_true.mp checkedOperands site.bytes member
  simpa only [site.decoded, Option.any_some] using checked

theorem virtualKeccakFetched {layout : TranslatedMemory} {base : Addr} {s : CPU}
    {op : Crypto.Keccak256.RISCV64.Op} {m : RegisterMachine}
    (view : VirtualState layout m s) (profile : UserDecodeProfile m)
    (nextProfile : UserDecodeProfile (setNextPC m (s.advance op.width).pc))
    (fetchAuthority : FetchAuthority layout m s)
    (data : VirtualData layout (setNextPC m (s.advance op.width).pc) s)
    (image : loaded base s) (decoded : Crypto.Keccak256.RISCV64.decodeAt (s.pc - base).toNat = some op)
    (even : s.pc.toNat % 2 = 0) (executable : s.mem.canExec s.pc 4 = true)
    (allowed : (op.observations s).all (Access.permitted s.mem) = true) :
    ∃ ast out, stepScalar.run m = .ok (some ast) out ∧ keccakInstruction (op.width, ast) = some op ∧
      VirtualState layout out (op.step s) ∧ SystemRegistersAgree m out ∧ RAMFrame layout.owned m out ∧ NativeEffects m out := by
  obtain ⟨site⟩ := siteOfDecoded decoded
  have member : site.bytes ∈ instructions := (congrArg (site.bytes ∈ ·) site.partition).mpr
    (List.mem_append_right _ List.mem_cons_self)
  have valid := virtual_valid decoded
  have atPC : s.pc = base + BitVec.ofNat 64 (s.pc - base).toNat := (address_reconstruct base s.pc).symm
  have idxBound := (Crypto.RISCV64.SailPort.DecodedBytes.live_chunk site image).1
  have certHere := keccak256instructionsDecodeAtStarts m profile _ (by
    rw [← Option.some.inj keccak256instructionsDecodeStartsComplete]
    exact List.mem_range.mpr idxBound)
  obtain ⟨ast, dec, projection⟩ := certified_packed_chunk_fetched site image atPC
    (Crypto.Keccak256.RISCV64.keccak_chunks_packed _ member) certHere
  have compressed := run_currentlyEnabled_zca m profile.misa
  have fetch := fetchVirtual layout m s view compressed fetchAuthority (halfwordAddress s.pc even) executable
  obtain ⟨out, retired, state, stable, framed⟩ := virtualKeccakProjected view projection valid even nextProfile data
    (fun a observed _ => List.all_eq_true.mp allowed a observed)
  exact ⟨ast, out, stepScalar_of_fetch fetch dec compressed retired, projection, state, stable, framed⟩

end Discv5.Hash.RISCV64
