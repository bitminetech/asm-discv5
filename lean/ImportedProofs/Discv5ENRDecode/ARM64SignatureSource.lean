import ImportedProofs.Discv5ENRDecode.ARM64ContentHashMapping

namespace Discv5.ENRDecode.ARM64

open Arm64 Image
open Crypto.Baseline (Region)
open Rlp.Reference (Record recordAt)
open Discv5.Zero.ARM64 (Within)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- The saved signature row pointer is initialized by the prefix parser.
    Subsequent stores of key lengths occupy only the preceding eight bytes. -/
theorem ParserContinuation.signatureReadable {base target encoded table out stack off wire r s}
    (loan : PairLoan base target encoded table out stack)
    (cont : ParserContinuation base target encoded table out stack off wire r s)
    (auth : s.pc = base + 0x3c8)
    (perm : ∀ i < 8, (s.mem.perm (s.sp + 104#64 + BitVec.ofNat 64 i)).r = true) :
    s.mem.canRead (s.sp + 104#64) 8 = true := by
  have excludes : base + 0x3c8 ≠ base + 0x494 := fun same =>
    (by decide : 0x3c8#64 ≠ 0x494#64) ((BitVec.add_right_inj base).mp same)
  cases cont with
  | malformed _ _ pc => exact (excludes (auth.symm.trans pc)).elim
  | «prefix» _ _ _ pc => exact (excludes (auth.symm.trans pc)).elim
  | pairs rows start n _ _ _ _ _ _ _ _ _ startMem scan =>
    have exit := scan.exit loan
    rw [exit.sp] at perm ⊢
    let written := r.mem.write64 (stack + 104#64) (table.base + 56#64)
    have cells (i : Nat) (hi : i < 8) :
        s.mem.cells (stack + 104#64 + BitVec.ofNat 64 i) =
        written.cells (stack + 104#64 + BitVec.ofNat 64 i) := by
      have inside : Within (stack + 96#64) 16 (stack + 104#64 + BitVec.ofNat 64 i) := by
        refine ⟨8 + i, by omega, ?_⟩
        rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_assoc stack 96#64 8#64]
        rfl
      have outside := loan.stackApart _ inside
      have away : ¬ Within (stack + 96#64) 8 (stack + 104#64 + BitVec.ofNat 64 i) := by
        rintro ⟨j, hj, eq⟩
        rw [BitVec.add_assoc, BitVec.add_assoc] at eq
        have same := (BitVec.add_right_inj stack).mp eq
        have numeric := congrArg BitVec.toNat same
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at numeric
        omega
      rw [exit.untouched _ outside away, startMem]
      exact writeWord_outside _ _ _ (fun j hj eq => outside
        (sliceInRegion loan.outValid (off := 72) (n := 8)
          (Nat.le_trans (by decide) loan.outFit) ⟨j, hj, eq⟩))
    rw [Discv5.ENREndpoint.ARM64.canRead_same _ 8 cells]
    apply writtenWord_readable
    intro i hi
    have access := perm i hi
    have same : s.mem.perm (stack + 104#64 + BitVec.ofNat 64 i) =
        written.perm (stack + 104#64 + BitVec.ofNat 64 i) := by
      simp only [Memory.perm, cells i hi]
    rw [same] at access
    unfold written at access
    rw [Discv5.Bucket.ARM64.write64_bytes,
      Discv5.Copy.ARM64.writeBytes_perm] at access
    exact access

structure SignatureSource (encoded table : Region) (off : Nat) (wire : ByteArray)
    (rows : Array Record) (s : State) : Prop where
  memory : AuthenticationTable encoded table off wire rows s.mem
  wireRead : ∀ a, encoded.Contains a → s.mem.canRead a 1 = true
  wireReg : s.readReg64 .x22 = encoded.base + BitVec.ofNat 64 off
  tableReg : s.readReg64 .x23 = table.base + 24
  slot : s.mem.canRead (s.sp + 104#64) 8 = true
  row : s.mem.read64 (s.sp + 104#64) = table.base + 56#64
  parsed : Discv5.RLPDecode.reference .enr wire = .ok rows
  shape : acceptedPrefix wire rows
  range : wire.size ≤ 300

theorem SignatureSource.transport {base target encoded table out stack off wire rows s t}
    (src : SignatureSource encoded table off wire rows s)
    (loan : PairLoan base target encoded table out stack)
    (isolation : AuthenticationIsolation encoded table out s)
    (outReg : s.readReg64 .x21 = out.base) (regs : AuthenticationRegisters s t)
    (keep : ∀ a, ¬ AuthenticationWrites s a → t.mem.cells a = s.mem.cells a) :
    SignatureSource encoded table off wire rows t := by
  have saved := fun a h => keep a (isolation.savedProtected loan outReg h)
  refine ⟨src.memory.transport (fun a h => keep a (isolation.inputProtected loan outReg h)), ?_,
    regs.wire.trans src.wireReg, regs.table.trans src.tableReg, ?_,
    authenticationSignatureRow regs saved src.row, src.parsed, src.shape, src.range⟩
  · intro a inside
    refine Eq.trans (Discv5.ENREndpoint.ARM64.canRead_same a 1 ?_) (src.wireRead a inside)
    ·
      intro i hi
      have zero : i = 0 := by omega
      subst i
      simpa using keep a (isolation.inputProtected loan outReg (.inl inside))
  · rw [regs.sp]
    refine Eq.trans (Discv5.ENREndpoint.ARM64.canRead_same _ 8 ?_) src.slot
    intro i hi
    apply saved
    exact ⟨104 + i, by omega, by rw [BitVec.ofNat_add, ← BitVec.add_assoc]⟩

end Discv5.ENRDecode.ARM64
