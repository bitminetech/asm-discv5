import Equal.Discv5ENRDecodeARM64

namespace Discv5.ENRDecode.ARM64.Architectural
open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked

set_option maxRecDepth 20000
set_option maxHeartbeats 2600000

/-- Slot 31 in the model's raw function has no architectural GPR.
    An instruction selecting the zero register reads zero. SP is a
    separate field and is preserved here. -/
def clean (s : State) : State :=
  {s with regs := ⟨fun i => s.readReg64 (.gpr i)⟩}

theorem read64 (s : State) (r : Reg) : (clean s).readReg64 r = s.readReg64 r := by
  cases r <;> simp [clean, State.readReg64, RegFile.read]
  grind

theorem read32 (s : State) (r : Reg) : (clean s).readReg32 r = s.readReg32 r := by
  simp only [State.readReg32,read64]

theorem read (s : State) (w : Width) (r : Reg) : (clean s).readReg w r = s.readReg w r := by
  cases w <;> simp only [State.readReg,read64,read32]

theorem address (s : State) (a : AddrMode) :
    evalAddrMode (clean s) a = evalAddrMode s a := by
  cases a <;> simp only [evalAddrMode,read64]

theorem alignment (s : State) (a : AddrMode) :
    checkAddrSPAligned (clean s) a = checkAddrSPAligned s a := by
  unfold checkAddrSPAligned checkRegSPAligned
  cases a.baseReg <;> rfl

theorem write64 (s : State) (r : Reg) (v : BitVec 64) :
    clean (s.writeReg64 r v) = (clean s).writeReg64 r v := by
  cases r with
  | sp | xzr => rfl
  | gpr i =>
    by_cases eq : i = 31#5
    · subst i; rfl
    simp only [clean,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,
      beq_iff_eq,if_neg eq]
    congr 2
    funext j
    by_cases h : j = i
    · subst j; simp [eq]
    simp [h]

theorem write (s : State) (w : Width) (r : Reg) (v : BitVec 64) :
    clean (s.writeReg w r v) = (clean s).writeReg w r v := by
  exact write64 _ _ _

theorem mem (s : State) : (clean s).mem = s.mem := rfl
theorem pc (s : State) : (clean s).pc = s.pc := rfl
theorem flags (s : State) : (clean s).pstate = s.pstate := rfl
theorem setMem (s : State) (m : Memory) : clean (s.setMem m) = (clean s).setMem m := rfl
theorem setPC (s : State) (p : BitVec 64) : clean (s.setPC p) = (clean s).setPC p := rfl
theorem advance (s : State) : clean s.advancePC = (clean s).advancePC := rfl
theorem setFlags (s : State) (f : PState) : clean (s.setPState f) = (clean s).setPState f := rfl
theorem setStatus (s : State) (status : ExecStatus) :
    clean (s.setStatus status) = (clean s).setStatus status := rfl

end Discv5.ENRDecode.ARM64.Architectural
