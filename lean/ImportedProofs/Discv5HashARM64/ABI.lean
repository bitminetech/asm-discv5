import ImportedProofs.Discv5HashARM64.Finish

namespace Discv5.Hash.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (savedRegister)

theorem digest_child_abi_fields {base target sha keccak : Address} {calls : CallWords}
    {s copied : State} {events : List Discv5.Copy.ARM64.Observation}
    (entry : RawCopyEntry base target calls s)
    (done : Discv5.Copy.ARM64.Completed (copyState s target) copied events) :
    let child := digestChild s copied sha keccak
    child.readReg64 .x18 = s.readReg64 .x18 ∧ child.vregs = s.vregs ∧
      child.fpsr = s.fpsr ∧ child.tpidrEl0 = s.tpidrEl0 := by
  have kept := (_root_.ARM64.discv5_copy.equal.abi _ _ _ (copy_entry entry) done).2
  have x18 := congrArg (fun cpu : State => cpu.readReg64 .x18) kept
  have vregs := congrArg State.vregs kept
  have fpsr := congrArg State.fpsr kept
  have tls := congrArg State.tpidrEl0 kept
  change copied.vregs = (copyState s target).vregs at vregs
  change copied.fpsr = (copyState s target).fpsr at fpsr
  change copied.tpidrEl0 = (copyState s target).tpidrEl0 at tls
  change (digestChild s copied sha keccak).readReg64 .x18 = _ ∧ copied.vregs = s.vregs ∧
    copied.fpsr = s.fpsr ∧ copied.tpidrEl0 = s.tpidrEl0
  refine ⟨?_, vregs, fpsr, tls⟩
  have reg : copied.readReg64 .x18 = (copyState s target).readReg64 .x18 := by
    simpa (config := {decide := true}) only
      [Discv5.Copy.ARM64.kept, State.readReg64, RegFile.read, Reg.x18] using x18
  exact reg

set_option maxHeartbeats 3500000 in
theorem reload_abi {base target sha keccak : Address} {calls : CallWords}
    {s copied after restored : State} {events : List Discv5.Copy.ARM64.Observation}
    (entry : RawCopyEntry base target calls s)
    (done : Discv5.Copy.ARM64.Completed (copyState s target) copied events)
    (childABI : ModeledCPUABI (digestChild s copied sha keccak) after)
    (mem : restored.mem = after.mem) (sp : restored.sp = after.sp)
    (reg : restored.readReg64 .x18 = after.readReg64 .x18)
    (vec : restored.vregs = after.vregs) (fpsr : restored.fpsr = after.fpsr)
    (tls : restored.tpidrEl0 = after.tpidrEl0)
    (stack : (reload restored).sp = s.sp)
    (words : ∀ i < 12, after.mem.read64 (after.sp + BitVec.ofNat 64 (336 + 8*i)) =
      s.readReg64 (savedRegister i)) :
    ModeledCPUABI s (reload restored) := by
  have ⟨child18, vectors, status, thread⟩ := digest_child_abi_fields (sha := sha) (keccak := keccak) entry done
  have retained := childABI.x18_to_x30 ⟨18, by decide⟩ (by decide)
  change after.readReg64 .x18 = (digestChild s copied sha keccak).readReg64 .x18 at retained
  have x18 : restored.readReg64 .x18 = s.readReg64 .x18 := reg.trans (retained.trans child18)
  refine ⟨?_, stack, vec.trans (childABI.vectors.trans vectors), fpsr.trans (childABI.fpsr.trans status),
    tls.trans (childABI.threadPointer.trans thread)⟩
  have saved (i : Nat) (hi : i < 12) :
      restored.mem.read64 (restored.sp + 336#64 + BitVec.ofNat 64 (8*i)) =
        s.readReg64 (savedRegister i) := by
    rw [mem, sp, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact words i hi
  funext i
  obtain ⟨i, bound⟩ := i
  interval_cases i
  · exact x18
  · exact saved 2 (by decide)
  · exact saved 3 (by decide)
  · exact saved 4 (by decide)
  · exact saved 5 (by decide)
  · exact saved 6 (by decide)
  · exact saved 7 (by decide)
  · exact saved 8 (by decide)
  · exact saved 9 (by decide)
  · exact saved 10 (by decide)
  · exact saved 11 (by decide)
  · change restored.mem.read64 (restored.sp + 336#64 + 0#64) = s.readReg64 .x29
    exact saved 0 (by decide)
  · exact saved 1 (by decide)

end Discv5.Hash.ARM64
