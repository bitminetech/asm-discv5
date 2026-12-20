import ImportedProofs.Secp256k1Sign.RecordRestoreX86_64
import ImportedProofs.Secp256k1Sign.PublicWrapperX86_64

namespace Discv5.RecordBuild.X86_64
open X86
open Crypto.ChaCha20.X86_64 (returnInstr)
open Crypto.Kzg.FrMul.X86_64 (restore_observe observe)
open Crypto.HMACSHA256.X86_64 (returnSlots popInstruction release_step)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.Kzg.FrFromBytes.X86_64 (wrapperShape)
open Discv5.IDSign.X86_64 (parent_events)
set_option maxRecDepth 27000
set_option maxHeartbeats 4000000

theorem exit_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    parentTrace leave s = parentTrace leave t := by
  have form : leave.all (fun i => (wrapperShape i.op).isSome) = true := by decide +kernel
  rw [parent_events form, parent_events form]
  have pops (slots : List (GPR × Nat)) (u : Cpu) :
      publicEvents (slots.map popInstruction ++ [returnInstr]) u =
      observe (slots.map popInstruction ++ [returnInstr]) u := by
    induction slots generalizing u with
    | nil => rfl
    | cons slot tail ih =>
      simp only [List.map_cons, List.cons_append, publicEvents, observe, ih]
      rfl
  change (s.rip, ⟨.bin .add .q (.reg .rsp) (.imm 2120), 7⟩, []) ::
      publicEvents (returnSlots.map popInstruction ++ [returnInstr])
        (step ⟨.bin .add .q (.reg .rsp) (.imm 2120), 7⟩ s) =
    (t.rip, ⟨.bin .add .q (.reg .rsp) (.imm 2120), 7⟩, []) ::
      publicEvents (returnSlots.map popInstruction ++ [returnInstr])
        (step ⟨.bin .add .q (.reg .rsp) (.imm 2120), 7⟩ t)
  rw [pc, release_step _ _ _ liveS, release_step _ _ _ liveT, pops, pops]
  exact congrArg (List.cons _) (restore_observe returnSlots liveS liveT
    (congrArg (· + BitVec.ofNat 64 7) pc)
    (by change (s.regs.set .rsp (s.regs.get .rsp + 2120#64)).get .rsp =
        (t.regs.set .rsp (t.regs.get .rsp + 2120#64)).get .rsp
        rw [Regs.get_set_same, Regs.get_set_same, sp]) (by decide +kernel))

end Discv5.RecordBuild.X86_64
