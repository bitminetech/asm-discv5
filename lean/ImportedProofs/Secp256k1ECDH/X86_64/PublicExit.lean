import ImportedProofs.Secp256k1ECDH.X86_64.PublicValidation

namespace Discv5.Imported.Secp256k1ECDH.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute returnInstr)
open Crypto.Kzg.FrMul.X86_64 (observe restore_observe)
open Crypto.HMACSHA256.X86_64 (returnSlots popInstruction release_step)
open Crypto.X25519.Mul.X86_64 (publicEvents)

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

theorem leave_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    publicEvents leave s = publicEvents leave t := by
  have pops (slots : List (GPR × Nat)) (u : Cpu) :
      publicEvents (slots.map popInstruction ++ [returnInstr]) u =
      observe (slots.map popInstruction ++ [returnInstr]) u := by
    induction slots generalizing u with
    | nil => rfl
    | cons slot tail ih =>
      simp only [List.map_cons, List.cons_append, publicEvents, observe, ih]
      rfl
  change (s.rip, ⟨.bin .add .q (.reg .rsp) (.imm 296), 7⟩, []) ::
      publicEvents (returnSlots.map popInstruction ++ [returnInstr])
        (step ⟨.bin .add .q (.reg .rsp) (.imm 296), 7⟩ s) =
    (t.rip, ⟨.bin .add .q (.reg .rsp) (.imm 296), 7⟩, []) ::
      publicEvents (returnSlots.map popInstruction ++ [returnInstr])
        (step ⟨.bin .add .q (.reg .rsp) (.imm 296), 7⟩ t)
  rw [pc, release_step _ _ _ liveS, release_step _ _ _ liveT, pops, pops]
  exact congrArg (List.cons _) (restore_observe returnSlots liveS liveT
    (congrArg (· + BitVec.ofNat 64 7) pc)
    (by change (s.regs.set .rsp (s.regs.get .rsp + 296#64)).get .rsp =
        (t.regs.set .rsp (t.regs.get .rsp + 296#64)).get .rsp
        rw [Regs.get_set_same, Regs.get_set_same, sp]) (by decide +kernel))

theorem finish_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (dst : s.regs.get .r12 = t.regs.get .r12) (ls : s.ms = none) (lt : t.ms = none) :
    publicEvents publish s = publicEvents publish t ∧
      publicEvents leave (execute publish s) = publicEvents leave (execute publish t) := by
  have l := publish_effect s ls
  have r := publish_effect t lt
  exact ⟨publish_public pc sp dst ls lt,
    leave_public (by rw [l.pc, r.pc, pc]) (by rw [l.stack, r.stack, sp]) l.live r.live⟩

end Discv5.Imported.Secp256k1ECDH.X86_64
