import ImportedProofs.Discv5ENRDecode.ARM64ContentEntry

namespace Discv5.ENRDecode.ARM64
open Arm64 Image

set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

theorem copySignature {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    {imm : BitVec 26} (pc : s.pc = base + 0x400) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (disp : target .copy - (base + 0x414) = imm.signExtend 64 <<< 2)
    (aligned : s.spAligned = true)
    (slot : s.mem.canRead (s.sp + 104#64) 8 = true)
    (signatureRead : s.mem.canRead ((s.mem.read64 (s.sp + 104#64)) + 8#64) 8 = true)
    (resources : Discv5.Copy.ARM64.Cursor (target .copy)
      ((signatureCopyEntry base target s).readReg64 .lr) (signatureCopyEntry base target s) 64) :
    let source := s.readReg64 .x22 + s.mem.read64 ((s.mem.read64 (s.sp + 104#64)) + 8#64)
    let dest := s.readReg64 .x20 + 8
    ∃ out, Steps (program base target) s out ∧ out.pc = base + 0x418 ∧
      out.status = .Running ∧ out.sp = s.sp ∧
      out.mem = s.mem.writeBytes dest (Discv5.Copy.ARM64.readBytes s.mem source 64) ∧
      (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 24 →
        out.readReg64 (.gpr r) = s.readReg64 (.gpr r)) := by
  let e := signatureCopyEntry base target s
  have atEntry : e.pc = target .copy := rfl
  have path := signatureCopyEntry_steps pc live loaded disp aligned slot signatureRead
  obtain ⟨out, _, ran, _, ret, kept, memory, _⟩ :=
    copyRunsInCaller (base := base) (target := target) (s := e) atEntry resources
  have next : e.readReg64 .lr = base + 0x418 := by simp [e, signatureCopyEntry, Reg.lr]
  have sp := congrArg State.sp kept
  refine ⟨out, appendSteps path ran, ret.trans next,
    (Discv5.Copy.ARM64.kept_status kept).trans live, sp, ?_, ?_⟩
  · simpa [e, signatureCopyEntry, Reg.x0, Reg.x1, Reg.x2, Reg.lr] using memory
  · intro r ge le
    have n0 : r ≠ 0#5 := fun h => by rw [h] at ge; contradiction
    have n1 : r ≠ 1#5 := fun h => by rw [h] at ge; contradiction
    have n2 : r ≠ 2#5 := fun h => by rw [h] at ge; contradiction
    have n3 : r ≠ 3#5 := fun h => by rw [h] at ge; contradiction
    have n9 : r ≠ 9#5 := fun h => by rw [h] at ge; contradiction
    have n12 : r ≠ 12#5 := fun h => by rw [h] at ge; contradiction
    have n30 : r ≠ 30#5 := fun h => by rw [h] at le; contradiction
    have eq := congrArg (fun u : State => u.readReg64 (.gpr r)) kept
    simpa [Discv5.Copy.ARM64.kept, e, signatureCopyEntry, State.setPC,
      State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write,
      n0, n1, n2, n3, n9, n12, n30] using eq

end Discv5.ENRDecode.ARM64
