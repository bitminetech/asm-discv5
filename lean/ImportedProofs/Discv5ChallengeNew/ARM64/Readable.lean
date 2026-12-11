import ImportedProofs.Discv5ChallengeNew.ARM64.Loans

namespace Discv5.ChallengeNew.ARM64

open Arm64 Crypto.ARM64.Imported

def ReadsKept (before after : Memory) : Prop :=
  ∀ p n, before.canRead p n = true → after.canRead p n = true

theorem ReadsKept.refl (m : Memory) : ReadsKept m m :=
  fun _ _ h => h

theorem ReadsKept.trans {a b c : Memory} (ab : ReadsKept a b) (bc : ReadsKept b c) :
    ReadsKept a c :=
  fun p n h => bc p n (ab p n h)

theorem ReadsKept.writeByte (m : Memory) (p : Word) (b : BitVec 8) :
    ReadsKept m (m.write8 p b) :=
  fun x n => canRead_write8 m p b x n

theorem ReadsKept.writeWord (m : Memory) (p : Word) (b : Word) :
    ReadsKept m (m.write64 p b) :=
  fun x n => canRead_write64 m p b x n

theorem ReadsKept.writeBytes (m : Memory) (p : Word) (bytes : List (BitVec 8)) :
    ReadsKept m (m.writeBytes p bytes) := by
  induction bytes generalizing m p with
  | nil => exact .refl _
  | cons b rest ih => exact (ReadsKept.writeByte _ _ _).trans (ih _ _)

theorem ReadsKept.writeSized (m : Memory) (p : Word) (value : Word) (width : MemWidth) :
    ReadsKept m (m.writeSized width p value) := by
  cases width
  · exact .writeByte _ _ _
  · unfold Memory.writeSized Memory.write16
    exact (ReadsKept.writeByte _ _ _).trans (ReadsKept.writeByte _ _ _)
  · exact fun x n => canRead_write32 _ _ _ x n
  · exact .writeWord _ _ _

set_option maxRecDepth 12000 in
theorem ReadsKept.permitted (op : Instr) (h : permittedInstruction op = true) (s : State) :
    ReadsKept s.mem (execInstWithSvc noSyscalls op s).mem := by
  cases op <;> simp only [permittedInstruction, Bool.false_eq_true] at h
  all_goals simp only [execInstWithSvc, execStr, execStp, execLdr, execLdp,
    execAddSubImm, execLogicalImm, execMoveWide, execBitfield, execLogicalShift,
    execAddSubShift, execAddSubExt, execDataProc1]
  all_goals repeat' split
  all_goals simp only [State.setStatus, State.setMem, State.advancePC, State.setPC,
    State.writeReg64, State.writeReg]
  all_goals first
    | exact .refl _
    | exact .writeSized _ _ _ _
    | exact (ReadsKept.writeSized _ _ _ _).trans (ReadsKept.writeSized _ _ _ _)

theorem random_keeps_reads {p : Program} {v t : State} {events}
    (run : Random.ARM64.Trace p v events t) : ReadsKept v.mem t.mem := by
  induction run with
  | nil => exact .refl _
  | @step s _ op _ admitted _ _ _ ih =>
    apply ReadsKept.trans _ ih
    rcases admitted with (h | ⟨delta, rfl⟩) | rfl
    · exact .permitted _ h _
    · exact .refl _
    · exact .refl _

end Discv5.ChallengeNew.ARM64
