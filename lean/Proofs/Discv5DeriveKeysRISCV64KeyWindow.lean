import Proofs.Discv5DeriveKeysRISCV64KeySlice

namespace Discv5.Imported.Secp256k1ECDH.RISCV64

open LeanRV64D
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort
open Crypto.RISCV64.Linked (Images Loaded Replay)
open Crypto.X25519.Invert.RISCV64 (Op)
open Crypto.Keccak256 (byteLength DecodedBytes CodeLoaded)
open Crypto.ARM64.Imported (address_reconstruct allPerm_true_iff)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxHeartbeats 4500000
set_option maxRecDepth 40000

variable {base : Addr} {s t u v : CPU} {op : Op} {off : Nat} {bytes : List (Array UInt8)}

open private wrapper_packed from ImportedProofs.Secp256k1ECDH.RISCV64.UserStep

private theorem wrapper_chunk_packed (chunk : Array UInt8) (h : chunk ∈ instructions) :
    ChunkPacked chunk := by
  have ok := List.all_eq_true.mp wrapper_packed chunk h
  exact @of_decide_eq_true (ChunkPacked chunk) (by unfold ChunkPacked; infer_instance) ok

private theorem size_even (chunk : Array UInt8) (present : chunk ∈ instructions) :
    chunk.size % 2 = 0 := by
  have packed := wrapper_chunk_packed chunk present
  unfold ChunkPacked at packed
  rw [packed]
  split <;> decide

private theorem bytes_even {chunks : List (Array UInt8)}
    (inside : ∀ chunk ∈ chunks, chunk ∈ instructions) : byteLength chunks % 2 = 0 := by
  induction chunks with
  | nil => rfl
  | cons c rest ih =>
    have even := size_even c (inside c List.mem_cons_self)
    have tail := ih (fun chunk hit => inside chunk (List.mem_cons_of_mem _ hit))
    simp only [byteLength, List.flatMap_cons, List.length_append, Array.length_toList] at tail ⊢
    omega

theorem whole_window {op : Secp256k1PublicKey.RISCV64.Op}
    (site : DecodedBytes Secp256k1PublicKey.RISCV64.decodeChunk
      Secp256k1PublicKey.RISCV64.Op.width instructions 0 off op)
    (pc : s.pc = base + BitVec.ofNat 64 off) (aligned : base.toNat % 2 = 0)
    (executable : s.mem.canExec base (byteLength instructions + 2) = true) :
    s.pc.toNat % 2 = 0 ∧ s.mem.canExec s.pc 4 = true := by
  have before : off = byteLength site.before := by
    simpa only [Nat.zero_add] using site.address
  have partition : instructions = site.before ++ site.bytes :: site.after := site.partition
  have even : off % 2 = 0 := before ▸ bytes_even (fun c hit =>
    partition.symm ▸ List.mem_append_left _ hit)
  have member : site.bytes ∈ instructions := (congrArg (site.bytes ∈ ·) partition).mpr
    (List.mem_append_right _ List.mem_cons_self)
  have packed := wrapper_chunk_packed _ member
  have two : 2 ≤ site.bytes.size := by
    unfold ChunkPacked at packed
    rw [packed]
    split <;> decide
  have length := congrArg byteLength partition
  simp only [byteLength, List.flatMap_append, List.flatMap_cons, List.length_append, Array.length_toList] at length
  have fits : off + 2 ≤ byteLength instructions := by unfold byteLength at before ⊢; omega
  rw [pc]
  constructor
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · apply (allPerm_true_iff _ _ _ _).mpr
    intro j size
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (allPerm_true_iff _ _ _ _).mp executable (off + j) (by omega)

abbrev KeyOp := Secp256k1PublicKey.RISCV64.Op

structure CanRun (s : CPU) (op : KeyOp) : Prop where
  even : s.pc.toNat % 2 = 0
  executable : s.mem.canExec s.pc 4 = true
  run : ∀ {layout : TranslatedMemory} {m : RegisterMachine},
    VirtualState layout m s → UserDecodeProfile m →
    UserDecodeProfile (setNextPC m (s.advance op.width).pc) →
    FetchAuthority layout m s → VirtualData layout (setNextPC m (s.advance op.width).pc) s →
    (op.accesses s).all (Access.permitted s.mem) = true →
    ∃ ast out, stepScalar.run m = .ok (some ast) out ∧
      Secp256k1PublicKey.RISCV64.callerInstruction (op.width, ast) = some op ∧
      VirtualState layout out (op.step s) ∧ SystemRegistersAgree m out ∧ RAMFrame layout.owned m out ∧
      NativeEffects m out

theorem Section.canRun (slice : Section off bytes)
    (loaded : Loaded (part (base + BitVec.ofNat 64 off) bytes) s.mem)
    (fetch : (part (base + BitVec.ofNat 64 off) bytes).fetch () s = some op)
    (text : Text base instructions s)
    (padded : s.mem.canExec base (byteLength instructions + 2) = true) : CanRun s (.core op) := by
  obtain ⟨_, ⟨site⟩, pc⟩ := slice.site loaded fetch
  obtain ⟨even, exec⟩ := whole_window site pc text.executable.align padded
  refine ⟨even, exec, ?_⟩
  intro layout m view profile next authority data allowed
  exact wrapper_user_step site (text.loaded.bytes ()) pc view profile next authority data even exec allowed

theorem TagFetch.canRun (h : TagFetch base s) : CanRun s orTag :=
  ⟨h.even, h.exec, fun view profile next fetch data _ => h.native view profile next fetch data⟩

end Discv5.Imported.Secp256k1ECDH.RISCV64
