import ImportedProofs.Discv5ENRDecode.ARM64Admission
import ImportedProofs.Discv5ENRDecode.ARM64PrepareRLP

namespace Discv5.ENRDecode.ARM64
open Arm64 Image
open Discv5.Zero.ARM64 (fill Within ImageLoaded Away fill_allPerm)
open Discv5.Bucket.ARM64 (write_bytes_preserves_read)

set_option maxRecDepth 8192

/-- From the saved frame, ENR enters the actual RLP decoder for a count
in 1–300, passing the original ByteList and the scratch table descriptor. -/
theorem enterRLP {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    {zeroImm rlpImm : BitVec 26}
    (pc : s.pc = base + 0x1c) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (scratch : s.mem.canRead (s.readReg64 .x1) 8 = true)
    (enough : 10240 ≤ (s.mem.read64 (s.readReg64 .x1)).toNat)
    (count : s.mem.canRead (s.readReg64 .x0 + 16) 8 = true)
    (valid : let n := (s.mem.read64 (s.readReg64 .x0 + 16)).toNat; 0 < n ∧ n ≤ 300)
    (offset : s.mem.canRead (s.readReg64 .x0 + 8) 8 = true)
    (descriptor : s.mem.canWrite (s.readReg64 .x1 + 480) 8 = true)
    (outWrite : s.mem.canWrite (s.readReg64 .x2) 3208 = true)
    (zeroImage : ImageLoaded (target .zero) s.mem)
    (zeroReturn : ZeroLink base target)
    (validOut : (s.readReg64 .x2).toNat + 3208 ≤ 2 ^ 64)
    (stackAligned : s.sp.toNat % 16 = 0)
    (zeroApart : Away (target .zero) (s.readReg64 .x2) 3208)
    (imageApart : ∀ i < (program base target).code.length,
      ¬ Within (s.readReg64 .x2) 3208 (base + BitVec.ofNat 64 i))
    (countApart : ∀ i < 8, ¬ Within (s.readReg64 .x2) 3208
      (s.readReg64 .x0 + 16 + BitVec.ofNat 64 i))
    (offsetApart : ∀ i < 8, ¬ Within (s.readReg64 .x2) 3208
      (s.readReg64 .x0 + 8 + BitVec.ofNat 64 i))
    (tableApart : ∀ i < (program base target).code.length, ∀ j < 8,
      base + BitVec.ofNat 64 i ≠ s.readReg64 .x1 + 480 + BitVec.ofNat 64 j)
    (zeroDisp : target .zero - (base + 0x44) = zeroImm.signExtend 64 <<< 2)
    (rlpDisp : target .rlpDecode - (base + 0x74) = rlpImm.signExtend 64 <<< 2) :
    ∃ out, Steps (program base target) s out ∧
      out.mem = (fill s.mem (s.readReg64 .x2) 3208).write64 (s.readReg64 .x1 + 480) 9624 ∧
      out.sp = s.sp ∧ out.status = .Running ∧ out.pc = target .rlpDecode ∧
      out.readReg64 .lr = base + 0x78 ∧
      out.readReg64 .x0 = s.readReg64 .x0 ∧ out.readReg64 .x1 = s.readReg64 .x1 + 480 ∧
      out.readReg64 .x22 = s.readReg64 .x0 + s.mem.read64 (s.readReg64 .x0 + 8) ∧
      out.readReg64 .x19 = s.readReg64 .x0 ∧ out.readReg64 .x20 = s.readReg64 .x1 ∧
      out.readReg64 .x21 = s.readReg64 .x2 := by
  obtain ⟨a, sa, memory, asp, run, _, arg0, arg1, arg2, apc⟩ :=
    admitRecord pc live loaded scratch enough count outWrite zeroImage zeroReturn validOut stackAligned zeroApart
      imageApart countApart zeroDisp
  rw [if_neg (show ¬ (_ = 0 ∨ 300 < _) from fun h =>
    h.elim (Nat.ne_of_gt valid.1) (Nat.not_lt.mpr valid.2))] at apc
  have grantRead : a.mem.canRead (a.readReg64 .x19 + 8) 8 = true := by
    rw [memory, arg0]
    exact write_bytes_preserves_read _ _ _ _ _ offset
  have grantWrite : a.mem.canWrite (a.readReg64 .x20 + 480) 8 = true := by
    rw [memory, arg1, Memory.canWrite, fill_allPerm]
    exact descriptor
  have apart : ∀ i < (program base target).code.length, ∀ j < 8,
      base + BitVec.ofNat 64 i ≠ a.readReg64 .x20 + 480 + BitVec.ofNat 64 j := by
    rwa [arg1]
  have aLoaded := memory.symm ▸ fillCode loaded imageApart
  obtain ⟨out, next, outMem, osp, orun, opc, lr, x0, x1, x22, x19, x20, x21⟩ :=
    prepareRLP apc run aLoaded grantRead grantWrite apart rlpDisp
  refine ⟨out, appendSteps sa next, ?_, osp.trans asp, orun, opc, lr, x0.trans arg0,
    ?_, ?_, x19.trans arg0, x20.trans arg1, x21.trans arg2⟩
  · rw [outMem, memory, arg1]
  · rw [x1, arg1]
  · rw [x22, arg0, memory, fillReadWord (m := s.mem) offsetApart]

end Discv5.ENRDecode.ARM64
