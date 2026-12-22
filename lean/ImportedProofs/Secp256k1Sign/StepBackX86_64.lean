import ImportedProofs.Secp256k1Sign.StepFirstRoundX86_64

namespace Discv5.Step.X86_64

open X86
open Zero.ARM64 (Within)
open Crypto.X86_64 (byteView byteView_read byteView_read64)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : Cpu}

variable {i : Input} {es : List Event} {P : Word → Prop}


open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)

def afterHandler (c : Command) := site (commandEdge c) + 5
def backDelta (c : Command) : Word := 610 - BitVec.ofNat 64 (afterHandler c + 2)
def backCode (c : Command) : List Instr := [⟨.jmp (.rel (backDelta c)),2⟩]

theorem back_fragment (l : LinkLayout) (c : Command)
    (pc : s.rip = base + BitVec.ofNat 64 (afterHandler c)) :
    Fragment l base s (backCode c) := by
  apply Fragment.atOffset (afterHandler c) _ _ _ pc
  · cases c <;> first
      | exact (dispatch_decoded l).slice 7 _ _ rfl
      | exact (dispatch_decoded l).slice 10 _ _ rfl
      | exact (dispatch_decoded l).slice 14 _ _ rfl
      | exact (dispatch_decoded l).slice 17 _ _ rfl
  · cases c <;> simp only [backCode,backDelta,afterHandler,commandEdge,site] <;> decide +kernel

theorem back_effect (c : Command) (pc : s.rip = base + BitVec.ofNat 64 (afterHandler c))
    (live : s.ms = none) (target : canonical (base+610) = true) :
    execute (backCode c) s = s.setRip (base+610) := by
  have addr : s.rip + BitVec.ofNat 64 2 + backDelta c = base+610 := by
    rw [pc,BitVec.add_assoc,BitVec.add_assoc]
    rw [backDelta,BitVec.ofNat_add]
    bv_omega
  change step ⟨.jmp (.rel (backDelta c)),2⟩ s = _
  rw [step_jmp_rel _ live (addr.symm ▸ target),addr]
  rfl

end Discv5.Step.X86_64
