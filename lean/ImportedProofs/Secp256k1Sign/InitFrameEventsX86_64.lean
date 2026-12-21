import ImportedProofs.Secp256k1Sign.InitEventsX86_64

namespace Discv5.Init.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller entered_caller_state caller_enter_execution move move_effect)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Crypto.X86_64 (Event)
open Crypto.ARM64.Imported (DataAccess)
open Discv5.RecordBuild.X86_64 (parent_append)

set_option maxRecDepth 42000
set_option maxHeartbeats 5000000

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
  change (s.rip, ⟨.bin .add .q (.reg .rsp) (.imm 2168), 7⟩, []) ::
      publicEvents (returnSlots.map popInstruction ++ [returnInstr])
        (step ⟨.bin .add .q (.reg .rsp) (.imm 2168), 7⟩ s) =
    (t.rip, ⟨.bin .add .q (.reg .rsp) (.imm 2168), 7⟩, []) ::
      publicEvents (returnSlots.map popInstruction ++ [returnInstr])
        (step ⟨.bin .add .q (.reg .rsp) (.imm 2168), 7⟩ t)
  rw [pc, release_step _ _ _ liveS, release_step _ _ _ liveT, pops, pops]
  exact congrArg (List.cons _) (restore_observe returnSlots liveS liveT
    (congrArg (· + BitVec.ofNat 64 7) pc)
    (by change (s.regs.set .rsp (s.regs.get .rsp + 2168#64)).get .rsp =
        (t.regs.set .rsp (t.regs.get .rsp + 2168#64)).get .rsp
        rw [Regs.get_set_same, Regs.get_set_same, sp]) (by decide +kernel))

open Crypto.HMACSHA256.X86_64 (saveSlots)
open Crypto.Kzg.FrMul.X86_64 (observe pushInstruction push_observe)
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller entered_caller_state caller_enter_execution move move_effect)
open Crypto.X25519.Mul.X86_64 (publicEvents publicEvents_append)
open Crypto.Kzg.FrFromBytes.X86_64 (wrapperShape)
open Discv5.IDSign.X86_64 (parent_events)
open Crypto.ChaCha20.X86_64 (fromReg)

theorem reserve_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (ls : s.ms = none) (lt : t.ms = none) :
    publicEvents (callerEnter 2168 7) s = publicEvents (callerEnter 2168 7) t := by
  have pushes (slots : List (GPR × Nat)) (u : Cpu) :
      publicEvents (slots.map pushInstruction) u = observe (slots.map pushInstruction) u := by
    induction slots generalizing u with
    | nil => rfl
    | cons slot tail ih =>
      simp only [List.map_cons, publicEvents, observe, ih]
      rfl
  have afterPC (u : Cpu) (live : u.ms = none) :
      (execute (saveSlots.map pushInstruction) u).rip = u.rip + 10#64 := by
    change (X86.run (saveSlots.map (fun (r, n) => ⟨.push .q (.reg r), n⟩)) u).rip = _
    rw [Crypto.HMACSHA256.X86_64.run_save_registers saveSlots u live]
    simp [saveSlots, Crypto.HMACSHA256.X86_64.saveRegister, BitVec.add_assoc]
  change publicEvents (saveSlots.map pushInstruction ++ [⟨.bin .sub .q (.reg .rsp) (.imm 2168), 7⟩]) s =
    publicEvents (saveSlots.map pushInstruction ++ [⟨.bin .sub .q (.reg .rsp) (.imm 2168), 7⟩]) t
  rw [publicEvents_append, publicEvents_append, pushes, pushes, push_observe saveSlots ls lt pc sp]
  change _ ++ [((execute (saveSlots.map pushInstruction) s).rip, (⟨.bin .sub .q (.reg .rsp) (.imm 2168), 7⟩ : Instr), [])] =
    _ ++ [((execute (saveSlots.map pushInstruction) t).rip, (⟨.bin .sub .q (.reg .rsp) (.imm 2168), 7⟩ : Instr), [])]
  rw [afterPC s ls, afterPC t lt, pc]

theorem arguments_events (s : Cpu) (live : s.ms = none) :
    parentTrace arguments s = linear s.rip arguments [] := by
  rw [arguments,parentTrace,move_effect _ .rbx .rdi live,
    parentTrace,move_effect _ .r12 .rsi (by exact live),
    parentTrace,step_lea .q .rbp _ (by exact live) rfl,
    parentTrace,move_effect _ .rdi .rbp (by exact live)]
  rfl

theorem prepare_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace prepare s = parentTrace prepare t := by
  have form : (callerEnter 2168 7).all (fun i => (wrapperShape i.op).isSome) = true := by decide +kernel
  rw [prepare_shape,parent_append,parent_append,parent_events form,parent_events form,reserve_public pc sp ls lt,
    caller_enter_execution _ _ _ ls,caller_enter_execution _ _ _ lt]
  rw [arguments_events _ (by exact ls),arguments_events _ (by exact lt)]
  rw [(entered_caller_state s 2168 7).2.1,(entered_caller_state t 2168 7).2.1,pc]

end Discv5.Init.X86_64
