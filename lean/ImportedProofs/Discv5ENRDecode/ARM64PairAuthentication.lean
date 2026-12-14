import ImportedProofs.Discv5ENRDecode.ARM64PairExit
import ImportedProofs.Discv5ENRDecode.ARM64ParsedPrefix

namespace Discv5.ENRDecode.ARM64

open Arm64 Image
open Discv5.Zero.ARM64 (Within)

structure PairAuthentication (base : BitVec 64) (target : Callee → BitVec 64)
    (encoded table out : Crypto.Baseline.Region) (stack : BitVec 64) (off : Nat) (wire : ByteArray)
    (rows : Array Rlp.Reference.Record) (returned t : State) (n : Nat) : Prop where
  code : t.readReg64 .x0 = 4
  running : t.status = .Running
  pc : t.pc = base + 0x3c8
  sp : t.sp = stack
  inReg : t.readReg64 .x19 = returned.readReg64 .x19
  scratch : t.readReg64 .x20 = returned.readReg64 .x20
  outReg : t.readReg64 .x21 = out.base
  wireReg : t.readReg64 .x22 = encoded.base + BitVec.ofNat 64 off
  tableReg : t.readReg64 .x23 = table.base + 24
  pairCount : (t.readReg64 .x27).toNat = n
  signatureRow : t.mem.read64 (t.sp + 104#64) = table.base + 56#64
  memory : PairMemory base target encoded table out stack off wire rows t.mem

theorem PairScanResult.authentication {base target encoded table out stack off wire rows r start t n}
    (loan : PairLoan base target encoded table out stack)
    (scan : PairScanResult base (PairInvariant base target encoded table out stack off wire rows) start n t)
    (pc : t.pc = base + 0x3c8)
    (input : start.readReg64 .x19 = r.readReg64 .x19)
    (scratch : start.readReg64 .x20 = r.readReg64 .x20)
    (count : start.readReg64 .x27 = 0)
    (mem : start.mem = (r.mem.write64 (stack + 104#64) (table.base + 56#64)).write64
      (out.base + 72#64) (BitVec.ofNat 64 (tableSequenceNumber wire rows))) :
    PairAuthentication base target encoded table out stack off wire rows r t n := by
  have startInv := scan.initialInvariant
  have exit := scan.exit loan
  have nPairs := scan.authCount pc
  rw [count] at nPairs
  change (t.readReg64 .x27).toNat = 0 + n at nPairs
  rw [Nat.zero_add] at nPairs
  have preserved : ∀ reg : BitVec 5, 19 ≤ reg.toNat → reg.toNat ≤ 24 →
      t.readReg64 (.gpr reg) = start.readReg64 (.gpr reg) := by
    rcases exit.branches with rejection | success
    · have equal : base + 0x3c8#64 = base + 0x494#64 := pc.symm.trans rejection
      have shift : (base + 0x3c8#64) - base = (base + 0x494#64) - base := congrArg (· - base) equal
      rw [BitVec.add_comm base 0x3c8#64, BitVec.add_sub_cancel, BitVec.add_comm base 0x494#64,
        BitVec.add_sub_cancel] at shift
      exact ((by decide : (0x3c8 : BitVec 64) ≠ 0x494) shift).elim
    · exact success.2
  refine ⟨exit.status, exit.live, pc, exit.sp, (preserved 19#5 (by decide) (by decide)).trans input,
    (preserved 20#5 (by decide) (by decide)).trans scratch,
    (preserved 21#5 (by decide) (by decide)).trans startInv.output,
    (preserved 22#5 (by decide) (by decide)).trans startInv.atWire,
    (preserved 23#5 (by decide) (by decide)).trans startInv.atTable, nPairs, ?_, exit.memory⟩
  rw [exit.signatureRow loan, mem]
  rw [Discv5.Bucket.ARM64.read64_write64_disjoint, Discv5.Bucket.ARM64.read64_write64]
  intro i hi hit
  have inStack : Within (stack + 96#64) 16 (stack + 104#64 + BitVec.ofNat 64 i) := by
    refine ⟨8 + i, by omega, ?_⟩
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_assoc stack 96#64 8#64]
    rfl
  exact loan.stackApart _ inStack
    (sliceInRegion loan.outValid (off := 72) (n := 8) (Nat.le_trans (by decide) loan.outFit) hit)

end Discv5.ENRDecode.ARM64
