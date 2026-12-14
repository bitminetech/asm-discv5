import ImportedProofs.Discv5SendWhoareyouRISCV64.CallerDecode
import ImportedProofs.Discv5SendWhoareyouRISCV64.UserProjected
import ImportedProofs.Discv5ReseedRISCV64.UserSHAPath

namespace Discv5.SendWhoareyou.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.AES128CTR.RISCV64 (decodeChunk validAES)
open Crypto.Keccak256 (DecodedBytes decodeSequence decodedBytes instructionAt CodeLoaded byteLength)
open Crypto.ARM64.Imported (address_reconstruct allPerm_true_iff)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

inductive Binary where
  | runner | node

def Binary.chunks : Binary → List (Array UInt8)
  | .runner => runnerChunks
  | .node => nodeChunks

def Binary.decode (binary : Binary) (offset : Nat) : Option Crypto.AES128CTR.RISCV64.Op :=
  instructionAt (decodeSequence decodeChunk Crypto.AES128CTR.RISCV64.Op.width
    (byteLength binary.chunks) 0 binary.chunks) offset

def Binary.loaded (binary : Binary) (base : Addr) (s : CPU) : Prop :=
  CodeLoaded (fun p => UInt8.ofBitVec (s.mem.read8 p)) base binary.chunks

private theorem Binary.packed (binary : Binary) (bytes : Array UInt8) (member : bytes ∈ binary.chunks) :
    ChunkPacked bytes := by
  let packed (bytes : Array UInt8) :=
    bytes.size == (if ((bytes[1]!.toBitVec).append bytes[0]!.toBitVec).setWidth 2 = 3#2 then 4 else 2)
  have checked : binary.chunks.all packed = true := by
    cases binary <;> decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp checked _ member)

private theorem Binary.valid (binary : Binary) {bytes : Array UInt8} {op : Crypto.AES128CTR.RISCV64.Op}
    (member : bytes ∈ binary.chunks) (decoded : decodeChunk bytes = some op) : validAES op = true := by
  have checked : binary.chunks.all (fun bytes => (decodeChunk bytes).any validAES) = true := by
    cases binary
    · exact runner_decodes
    · exact node_decodes
  simpa only [decoded, Option.any_some] using List.all_eq_true.mp checked _ member

private theorem Binary.decodedSite {binary : Binary} {off : Nat} {op : Crypto.AES128CTR.RISCV64.Op}
    (decoded : binary.decode off = some op) :
    Nonempty (DecodedBytes decodeChunk Crypto.AES128CTR.RISCV64.Op.width binary.chunks 0 off op) := by
  unfold Binary.decode instructionAt at decoded
  obtain ⟨sites, scanned, lookup⟩ := Option.bind_eq_some_iff.mp decoded
  obtain ⟨entry, picked, exactOp⟩ := Option.bind_eq_some_iff.mp lookup
  have site : entry = (off, op) :=
    Prod.ext (by simpa using List.find?_some picked) (Option.some.inj exactOp)
  have present := List.mem_of_find?_eq_some picked
  rw [site] at present
  exact decodedBytes scanned present

theorem Binary.decode_extent {binary : Binary} {off : Nat} {op : Crypto.AES128CTR.RISCV64.Op}
    (decoded : binary.decode off = some op) : off + op.width ≤ byteLength binary.chunks := by
  obtain ⟨site⟩ := binary.decodedSite decoded
  have total := congrArg byteLength site.partition
  have start : off = byteLength site.before := by simpa using site.address
  rw [start, ← site.size]
  simp only [byteLength, List.flatMap_append, List.flatMap_cons, List.length_append, Array.length_toList] at total ⊢
  omega

theorem Binary.fetch_permission {binary : Binary} {base pc : Addr} {s : CPU}
    (code : s.mem.canExec base (byteLength binary.chunks + 2) = true)
    {op : Crypto.AES128CTR.RISCV64.Op} (decoded : binary.decode (pc - base).toNat = some op) :
    s.mem.canExec pc 4 = true := by
  have extent := binary.decode_extent decoded
  obtain ⟨site⟩ := binary.decodedSite decoded
  have member : site.bytes ∈ binary.chunks := (congrArg (site.bytes ∈ ·) site.partition).mpr
    (List.mem_append_right _ List.mem_cons_self)
  have positive : 2 ≤ op.width := by
    rw [← site.size, binary.packed _ member]
    split <;> decide
  let off := (pc - base).toNat
  have atPC : pc = base + BitVec.ofNat 64 off := (address_reconstruct _ _).symm
  apply (allPerm_true_iff _ _ _ _).mpr
  intro i hi
  rw [atPC, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (allPerm_true_iff _ _ _ _).mp code _ (by dsimp only [off] at *; omega)

private theorem Binary.userDecode (binary : Binary) (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (inside : i < binary.chunks.length) :
    ChunkImageDecodeAt aesInstruction decodeChunk binary.chunks m i := by
  cases binary
  · exact runner_user m profile i inside
  · exact node_user m profile i inside

/-- A linked WHOAREYOU instruction, including a relaxed direct call, retires
using the real Sail User fetch and the linked runner or node bytes. -/
theorem Binary.retire {binary : Binary} {layout : TranslatedMemory} {base : Addr} {s : CPU}
    {m : RegisterMachine} {op : Crypto.AES128CTR.RISCV64.Op}
    (view : VirtualState layout m s) (profile : UserDecodeProfile m)
    (nextProfile : UserDecodeProfile (setNextPC m (s.advance op.width).pc))
    (fetchAuthority : FetchAuthority layout m s)
    (data : VirtualData layout (setNextPC m (s.advance op.width).pc) s)
    (code : binary.loaded base s)
    (decoded : binary.decode (s.pc - base).toNat = some op)
    (even : s.pc.toNat % 2 = 0) (executable : s.mem.canExec s.pc 4 = true)
    (allowed : ∀ a ∈ op.accesses s, a.permitted s.mem = true) :
    ∃ ast out, stepScalar.run m = .ok (some ast) out ∧ Fetched m op.width ast ∧
      aesInstruction (op.width, ast) = some op ∧
      VirtualState layout out (op.step s) ∧ SystemRegistersAgree m out ∧ RAMFrame layout.owned m out ∧ NativeEffects m out := by
  obtain ⟨site⟩ := binary.decodedSite decoded
  have member : site.bytes ∈ binary.chunks := (congrArg (site.bytes ∈ ·) site.partition).mpr
    (List.mem_append_right _ List.mem_cons_self)
  have valid := binary.valid member site.decoded
  have atPC : s.pc = base + BitVec.ofNat 64 (s.pc - base).toNat :=
    (address_reconstruct base s.pc).symm
  have idxBound := (DecodedBytes.live_chunk site code).1
  have cert := binary.userDecode m profile _ idxBound
  obtain ⟨ast, parses, projection⟩ :=
    certified_packed_chunk_fetched site code atPC (binary.packed _ member) cert
  have compressed := run_currentlyEnabled_zca m profile.misa
  have fetch := fetchVirtual layout m s view compressed fetchAuthority (halfwordAddress s.pc even) executable
  obtain ⟨out, retired, state, stable, framed, effects⟩ :=
    aesProjected view even valid nextProfile data allowed projection
  exact ⟨ast, out, stepScalar_of_fetch fetch parses compressed retired,
    ⟨_, fetch, parses⟩, projection, state, stable, framed, effects⟩

end Discv5.SendWhoareyou.RISCV64
