import ImportedProofs.Secp256k1Sign.StepFirstRoundARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Zero.ARM64 (Within)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : State}

variable {i : Input} {es : List Event} {P : Word → Prop}


open Crypto.HMACSHA256.ARM64 (decodedEvents)

def afterHandler (c : Command) := site (commandEdge c) + 4
def backCode (c : Command) : List Instr :=
  [.b (560 - BitVec.ofNat 64 (afterHandler c))]

theorem back_fragment (l : LinkLayout) (c : Command)
    (pc : s.pc = base + BitVec.ofNat 64 (afterHandler c)) :
    Fragment l base s (backCode c) := by
  apply Fragment.atIndex l (afterHandler c / 4)
  · cases c <;> simp only [backCode,afterHandler,commandEdge,site] <;> rfl
  · cases c <;> simp only [backCode,afterHandler,commandEdge,site] <;> decide +kernel
  · cases c <;> simp only [afterHandler,commandEdge,site] at pc ⊢ <;> exact pc

theorem back_effect (c : Command) (pc : s.pc = base + BitVec.ofNat 64 (afterHandler c)) :
    runDecoded (backCode c) s = s.setPC (base+560) := by
  simp only [backCode,runDecoded,execInstWithSvc]
  congr 1
  rw [pc,BitVec.add_assoc]
  congr 1
  bv_omega

theorem back_fetch (c : Command) (pc : s.pc = base + BitVec.ofNat 64 (afterHandler c))
    (code : (image l base).CodeLoaded s.mem) (live : s.status = .Running) :
    Run l base s (decodedEvents (backCode c) s) (s.setPC (base+560)) := by
  rw [← back_effect c pc]
  exact (back_fragment l c pc).run code (by rw [back_effect c pc];exact live)

end Discv5.Step.ARM64
