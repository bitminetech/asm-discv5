import ImportedProofs.Secp256k1Sign.StepClassifyARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

def nextCode : List Instr :=
  [.ldr .W64 .X64 false .x10 (.Offset (.gpr 24) 0),
   .addSubShift .W64 .ADD (.gpr 24) (.gpr 24) .x10 .LSL 0,
   .addSubImm .W64 .ADD (.gpr 26) (.gpr 26) 1 false,.b (-368)]

theorem next_decoded (l : LinkLayout) : ((instructions l).drop 111).take 4 = nextCode := rfl

structure Advanced (s t : State) (base : Word) : Prop where
  pc : t.pc = base+88
  cursor : position t = position s + sizeWord s
  stop : limit t = limit s
  counter : eventCount t = eventCount s + 1
  stack : t.sp = s.sp
  live : t.status = s.status
  args : ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat < 24 →
    t.readReg64 (.gpr r) = s.readReg64 (.gpr r)
  memory : t.mem = s.mem

theorem next_effect (s : State) (base : Word) (pc : s.pc = base+444)
    (read : s.mem.canRead (position s) 8 = true) :
    Advanced s (runDecoded nextCode s) base := by
  have ldr : runDecoded [.ldr .W64 .X64 false .x10 (.Offset (.gpr 24) 0)] s =
      (s.writeReg64 .x10 (sizeWord s)).advancePC := by
    simpa [Reg.x10,sizeWord,position] using read_word s 10 24 0 (by decide) (by simpa [position] using read)
  have inc (u : State) :
      runDecoded [.addSubImm .W64 .ADD (.gpr 26) (.gpr 26) 1 false] u =
        (u.writeReg64 (.gpr 26) (eventCount u+1)).advancePC := by
    simp [runDecoded,execInstWithSvc,execAddSubImm,evalAddSub,State.readReg,State.writeReg,
      addWithCarry64_add,eventCount]
  have back (u : State) : runDecoded [.b (-368)] u = u.setPC (u.pc + (-368)) := rfl
  unfold nextCode
  rw [run_cons,ldr,run_cons,plus,run_cons,inc,back]
  constructor
  case args =>
    intro r lo hi
    have h10 : r ≠ 10#5 := by bv_omega
    have h24 : r ≠ 24#5 := by bv_omega
    have h26 : r ≠ 26#5 := by bv_omega
    simp [State.setPC,State.advancePC,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,
      h10,h24,h26]
  all_goals simp (config := {decide := true}) [State.setPC,State.advancePC,State.readReg64,
    State.writeReg64,RegFile.read,RegFile.write,position,limit,eventCount,pc,BitVec.add_assoc]

end Discv5.Step.ARM64
