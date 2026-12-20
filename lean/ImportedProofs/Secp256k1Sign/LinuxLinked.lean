import ImportedProofs.Secp256k1PointAffine.RISCV64.UserStep

namespace Discv5.IDSign.RISCV64.Linux

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.RISCV64.Linked (Images Loaded)
open Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (address_reconstruct)
open Crypto.X25519.Invert.RISCV64 (Op callerInstruction sail_shift_right)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.SendWhoareyou.RISCV64 (aesProjected userRegisters)

open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (allPerm_true_iff)

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def allowedOp : Op → Bool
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
    (even : s.pc.toNat % 2 = 0) (legal : allowedOp op = true)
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

variable {I : Type} {images : Images I}

/-- Decode at every instruction boundary under the Linux extension profile.
    The two extra bytes are the end of the final four-byte fetch. -/
structure Checked (images : Images I) : Prop where
  packed : ∀ r chunk, chunk ∈ images.bytes r → ChunkPacked chunk
  valid : ∀ r chunk, chunk ∈ images.bytes r → ((images.decoder r) chunk).any allowedOp = true
  decode : ∀ r m, UserDecodeProfile m → ∀ i < (images.bytes r).length,
    ChunkImageDecodeAt callerInstruction (images.decoder r) (images.bytes r) m i

private theorem size_even {r : I} (cert : Checked images) (chunk : Array UInt8) (present : chunk ∈ images.bytes r) :
    chunk.size % 2 = 0 := by
  have packed := cert.packed r chunk present
  unfold ChunkPacked at packed
  rw [packed]
  split <;> decide

private theorem bytes_even {r : I} (cert : Checked images) {chunks : List (Array UInt8)}
    (inside : ∀ chunk ∈ chunks, chunk ∈ images.bytes r) : byteLength chunks % 2 = 0 := by
  induction chunks with
  | nil => rfl
  | cons c rest ih =>
    have even := size_even cert c (inside c List.mem_cons_self)
    have tail := ih (fun chunk hit => inside chunk (List.mem_cons_of_mem _ hit))
    simp only [byteLength, List.flatMap_cons, List.length_append, Array.length_toList] at tail ⊢
    omega

theorem Checked.window (cert : Checked images) {r : I} {s : CPU} {op : Op}
    (fetched : images.fetch r s = some op)
    (aligned : (images.address r).toNat % 2 = 0)
    (executable : s.mem.canExec (images.address r) (byteLength (images.bytes r) + 2) = true) :
    s.pc.toNat % 2 = 0 ∧ s.mem.canExec s.pc 4 = true := by
  let off := (s.pc - images.address r).toNat
  have pc : s.pc = images.address r + BitVec.ofNat 64 off := (address_reconstruct _ _).symm
  unfold Images.fetch at fetched
  obtain ⟨localOp, d, _⟩ := Option.bind_eq_some_iff.mp fetched
  obtain ⟨site⟩ := images.decoded_bytes d
  have before : off = byteLength site.before := by
    simpa only [Nat.zero_add] using site.address
  have partition : images.bytes r = site.before ++ site.bytes :: site.after := site.partition
  have even : off % 2 = 0 := before ▸ bytes_even (r := r) cert (fun c hit =>
    partition.symm ▸ List.mem_append_left _ hit)
  have member : site.bytes ∈ images.bytes r := (congrArg (site.bytes ∈ ·) partition).mpr
    (List.mem_append_right _ List.mem_cons_self)
  have packed := cert.packed r _ member
  have two : 2 ≤ site.bytes.size := by
    unfold ChunkPacked at packed
    rw [packed]
    split <;> decide
  have limit : off + localOp.width ≤ byteLength (images.bytes r) := images.decode_extent d
  have fits : off + 2 ≤ byteLength (images.bytes r) := Nat.le_trans (Nat.add_le_add_left (site.size ▸ two) _) limit
  rw [pc]
  constructor
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · apply (allPerm_true_iff _ _ _ _).mpr
    intro j size
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (allPerm_true_iff _ _ _ _).mp executable (off + j) (by omega)

/-- Fetch, decode and retire a linked instruction in the pinned Sail User model. -/
theorem Checked.step (cert : Checked images) {r : I} {s : CPU} {op : Op}
    {layout : TranslatedMemory} {m : RegisterMachine}
    (loaded : Loaded images s.mem)
    (view : VirtualState layout m s) (profile : UserDecodeProfile m)
    (nextProfile : UserDecodeProfile (setNextPC m (s.advance op.width).pc))
    (fetch : FetchAuthority layout m s)
    (data : VirtualData layout (setNextPC m (s.advance op.width).pc) s)
    (fetched : images.fetch r s = some op)
    (even : s.pc.toNat % 2 = 0) (executable : s.mem.canExec s.pc 4 = true)
    (allowed : (op.accesses s).all (Access.permitted s.mem) = true) :
    ∃ ast out, stepScalar.run m = .ok (some ast) out ∧ callerInstruction (op.width, ast) = some op ∧
      VirtualState layout out (op.step s) ∧ SystemRegistersAgree m out ∧ RAMFrame layout.owned m out ∧
      NativeEffects m out := by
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
  have certificate := cert.decode r m profile _ (DecodedBytes.live_chunk site code).1
  have packed := cert.packed r _ member
  have decodedOp : images.decoder r site.bytes = some op := site.decoded
  have legal : allowedOp op = true := by
    have checked := cert.valid r site.bytes member
    simpa only [decodedOp, Option.any_some] using checked
  obtain ⟨ast, decoded, projected⟩ := certified_packed_chunk_fetched site code atPC packed certificate
  have compressed := run_currentlyEnabled_zca m profile.misa
  have fetchRun := fetchVirtual layout m s view compressed fetch (halfwordAddress s.pc even) executable
  obtain ⟨out, step, next, system, frame, effects⟩ := projected_user view even legal nextProfile data
    (List.all_eq_true.mp allowed) projected
  exact ⟨ast, out, stepScalar_of_fetch fetchRun decoded compressed step, projected, next, system, frame, effects⟩

end Discv5.IDSign.RISCV64.Linux
