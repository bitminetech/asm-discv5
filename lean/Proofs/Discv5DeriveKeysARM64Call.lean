import Proofs.Discv5DeriveKeysARM64Replay
import Proofs.P256ModPow.ARMSystemFrame

namespace Discv5.DeriveKeys.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (decodeAt)

inductive Call where
  | ecdh | salt | extract | label | ids | expand

def Call.offset : Call → Nat
  | .ecdh => 0x58
  | .salt => 0x8c
  | .extract => 0xc0
  | .label => 0xe8
  | .ids => 0xf4
  | .expand => 0x134

def Call.destinationOffset (layout : LinkLayout) : Call → Int
  | .ecdh => ecdhOffset layout
  | .extract => extractOffset layout
  | .expand => expandOffset layout
  | .salt | .label | .ids => copyOffset

def Call.target (layout : LinkLayout) (base : BitVec 64) (call : Call) :=
  base + BitVec.ofInt 64 (call.destinationOffset layout)

def Call.instruction (layout : LinkLayout) (call : Call) : Instr :=
  .bl (call.target layout 0 - BitVec.ofNat 64 call.offset)

def Call.child (layout : LinkLayout) (base : BitVec 64) (call : Call) (s : State) : State :=
  (s.writeReg64 .lr (s.pc + 4)).setPC (call.target layout base)

set_option maxHeartbeats 1600000 in
theorem call_decoded (layout : LinkLayout) (call : Call) :
    decodeAt (image layout) call.offset = some (call.instruction layout) := by
  cases layout <;> cases call <;> decide +kernel

theorem call_effect (layout : LinkLayout) (call : Call) (base : BitVec 64) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 call.offset) :
    runDecoded [call.instruction layout] s = call.child layout base s := by
  have target : s.pc + (call.target layout (0#64) - BitVec.ofNat 64 call.offset) =
      call.target layout base := by
    rw [pc]
    simp only [Call.target, BitVec.zero_add]
    bv_omega
  simp only [Call.instruction, Call.child, runDecoded, Arm64.execInstWithSvc]
  exact congrArg ((s.writeReg64 .lr (s.pc + 4)).setPC) target

theorem call_trace {base : BitVec 64} {layout : LinkLayout} {s : State}
    (call : Call) (pc : s.pc = base + BitVec.ofNat 64 call.offset)
    (loaded : (image layout base).CodeLoaded s.mem) (live : s.status = .Running) :
    FetchedTrace (program base layout) s [instructionObservation (call.instruction layout) s]
      (call.child layout base s) := by
  rw [← call_effect layout call base s pc]
  exact single_trace (call_decoded layout call) (by cases call <;> decide +kernel) pc loaded live (.call _)

open Crypto.P256.ModPow.ARM64 (SystemFrame)

theorem call_platform (layout : LinkLayout) (base : BitVec 64) (call : Call) (s : State) :
    SystemFrame s (Call.child layout base call s) := by
  refine ⟨?_, rfl, rfl, rfl⟩
  intro reg keep
  have eq : reg = 18#5 := BitVec.eq_of_toNat_eq (beq_iff_eq.mp keep)
  subst reg
  rfl

end Discv5.DeriveKeys.ARM64
