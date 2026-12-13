import ImportedProofs.Secp256k1PointAffine.X86_64.Exit

namespace Discv5.Imported.Secp256k1PointAffine.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute returnInstr)
open Crypto.Poly1305.X86_64 (localAccesses execute_append callerEnter enteredCaller entered_caller_state
  callerStack caller_enter_execution)
open Crypto.P256.ModPow.X86_64 (checkForm linear)
open Crypto.Kzg.FrMul.X86_64 (observe pushInstruction push_observe restore_observe)
open Crypto.HMACSHA256.X86_64 (saveSlots returnSlots popInstruction releaseFrame release_step)
open Crypto.X25519.Mul.X86_64 (publicEvents publicEvents_append)
open Crypto.Ed25519.ScalarReduce.X86_64 (write_one_public write_one_effect)

private abbrev oneStores := Crypto.Ed25519.ScalarReduce.X86_64.writeOne

structure PublicInputs (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  stack : s.regs.get .rsp = t.regs.get .rsp
  xy : s.regs.get .rdi = t.regs.get .rdi
  point : s.regs.get .rsi = t.regs.get .rsi
  link : s.mem.readSize .q (s.regs.get .rsp) = t.mem.readSize .q (t.regs.get .rsp)

private theorem pushes_observed (slots : List (GPR × Nat)) (s : Cpu) :
    publicEvents (slots.map pushInstruction) s = observe (slots.map pushInstruction) s := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot tail ih =>
    change (s.rip, pushInstruction slot, (localAccesses s (pushInstruction slot)).getD []) ::
        publicEvents (tail.map pushInstruction) (step (pushInstruction slot) s) =
      (s.rip, pushInstruction slot, (Crypto.Kzg.FrMul.X86_64.dataAccesses s (pushInstruction slot)).getD []) ::
        observe (tail.map pushInstruction) (step (pushInstruction slot) s)
    rw [ih]
    rfl

private theorem pops_observed (slots : List (GPR × Nat)) (s : Cpu) :
    publicEvents (slots.map popInstruction ++ [returnInstr]) s =
      observe (slots.map popInstruction ++ [returnInstr]) s := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot tail ih =>
    change (s.rip, popInstruction slot, (localAccesses s (popInstruction slot)).getD []) ::
        publicEvents (tail.map popInstruction ++ [returnInstr]) (step (popInstruction slot) s) =
      (s.rip, popInstruction slot, (Crypto.Kzg.FrMul.X86_64.dataAccesses s (popInstruction slot)).getD []) ::
        observe (tail.map popInstruction ++ [returnInstr]) (step (popInstruction slot) s)
    rw [ih]
    rfl

private theorem ones_observed (s : Cpu) : publicEvents oneStores s = observe oneStores s := rfl

private theorem capture_plain :
    ∀ i ∈ capture, checkForm i = true ∧ linear i = true ∧ ∀ u, localAccesses u i = some [] := by
  intro i member
  simp only [capture, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl <;> exact ⟨rfl, rfl, fun _ => rfl⟩

private theorem arguments_plain :
    ∀ i ∈ arguments, checkForm i = true ∧ linear i = true ∧ ∀ u, localAccesses u i = some [] := by
  intro i member
  simp only [arguments, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, fun _ => rfl⟩

private theorem reserve_public {s t : Cpu} (pc : s.rip = t.rip)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (liveS : s.ms = none) (liveT : t.ms = none) :
    publicEvents (callerEnter 72 4) s = publicEvents (callerEnter 72 4) t := by
  rw [reserve_shape, publicEvents_append, publicEvents_append, pushes_observed, pushes_observed,
    push_observe saveSlots liveS liveT pc sp]
  have afterPC (u : Cpu) (live : u.ms = none) :
      (execute (saveSlots.map pushInstruction) u).rip = u.rip + 10#64 := by
    change (X86.run (saveSlots.map (fun (r, n) => ⟨.push .q (.reg r), n⟩)) u).rip = _
    rw [Crypto.HMACSHA256.X86_64.run_save_registers saveSlots u live]
    simp [saveSlots, Crypto.HMACSHA256.X86_64.saveRegister, BitVec.add_assoc]
  change _ ++ [((execute (saveSlots.map pushInstruction) s).rip, (⟨.bin .sub .q (.reg .rsp) (.imm 72), 4⟩ : Instr), [])] =
    _ ++ [((execute (saveSlots.map pushInstruction) t).rip, (⟨.bin .sub .q (.reg .rsp) (.imm 72), 4⟩ : Instr), [])]
  rw [afterPC s liveS, afterPC t liveT, pc]

theorem entry_public {s t : Cpu} (same : PublicInputs s t) (liveS : s.ms = none) (liveT : t.ms = none) :
    publicEvents entry s = publicEvents entry t := by
  let framedS := enteredCaller s 72 4
  let framedT := enteredCaller t 72 4
  let capturedS := execute capture framedS
  let capturedT := execute capture framedT
  let writtenS := execute oneStores capturedS
  let writtenT := execute oneStores capturedT
  have es := entered_caller_state s 72 4
  have et := entered_caller_state t 72 4
  have fS : framedS.ms = none := es.1.trans liveS
  have fT : framedT.ms = none := et.1.trans liveT
  have fsPC : framedS.rip = framedT.rip := es.2.1.trans ((congrArg (· + (10#64 + BitVec.ofNat 64 4)) same.pc).trans et.2.1.symm)
  have fsStack : framedS.regs.get .rsp = framedT.regs.get .rsp := by
    change (enteredCaller s 72 4).regs.get .rsp = (enteredCaller t 72 4).regs.get .rsp
    rw [es.2.2.1, et.2.2.1, Regs.get_set_same, Regs.get_set_same, callerStack, callerStack, same.stack]
  have cs := capture_effect framedS fS
  have ct := capture_effect framedT fT
  have cPC : capturedS.rip = capturedT.rip := cs.pc.trans ((congrArg (· + 13#64) fsPC).trans ct.pc.symm)
  have cSP : capturedS.regs.get .rsp = capturedT.regs.get .rsp := cs.stack.trans (fsStack.trans ct.stack.symm)
  have storeS := write_one_effect capturedS cs.live
  have storeT := write_one_effect capturedT ct.live
  have wS : writtenS.ms = none := (congrArg Cpu.ms storeS).trans cs.live
  have wT : writtenT.ms = none := (congrArg Cpu.ms storeT).trans ct.live
  have wPC : writtenS.rip = writtenT.rip := by
    change (execute oneStores capturedS).rip = (execute oneStores capturedT).rip
    rw [storeS, storeT]
    exact congrArg (· + 36#64) cPC
  have aS := pointers_effect writtenS wS
  have aT := pointers_effect writtenT wT
  have capEvents := plain_public fsPC cs.live ct.live capture_plain
  have storeEvents : publicEvents oneStores capturedS = publicEvents oneStores capturedT := by
    rw [ones_observed, ones_observed]
    exact write_one_public cPC cSP cs.live ct.live
  have argEvents := plain_public wPC aS.live aT.live arguments_plain
  have split (u : Cpu) (live : u.ms = none) : publicEvents entry u =
      ((publicEvents (callerEnter 72 4) u ++ publicEvents capture (enteredCaller u 72 4)) ++
        publicEvents oneStores (execute capture (enteredCaller u 72 4))) ++
        publicEvents arguments (execute oneStores (execute capture (enteredCaller u 72 4))) := by
    rw [entry_split, publicEvents_append, publicEvents_append, publicEvents_append,
      execute_append, execute_append, execute_append, caller_enter_execution _ _ _ live]
  rw [split _ liveS, split _ liveT, reserve_public same.pc same.stack liveS liveT]
  exact congrArg₂ List.append
    (congrArg₂ List.append (congrArg (List.append _) capEvents) storeEvents) argEvents

theorem leave_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (liveS : s.ms = none) (liveT : t.ms = none) : publicEvents leave s = publicEvents leave t := by
  change (s.rip, ⟨.bin .add .q (.reg .rsp) (.imm 72), 4⟩, []) ::
      publicEvents (returnSlots.map popInstruction ++ [returnInstr])
        (step ⟨.bin .add .q (.reg .rsp) (.imm 72), 4⟩ s) =
    (t.rip, ⟨.bin .add .q (.reg .rsp) (.imm 72), 4⟩, []) ::
      publicEvents (returnSlots.map popInstruction ++ [returnInstr])
        (step ⟨.bin .add .q (.reg .rsp) (.imm 72), 4⟩ t)
  rw [pc, release_step _ _ _ liveS, release_step _ _ _ liveT, pops_observed, pops_observed]
  exact congrArg (List.cons _) (restore_observe returnSlots liveS liveT (congrArg (· + BitVec.ofNat 64 4) pc)
    (by change (s.regs.set .rsp (s.regs.get .rsp + 72#64)).get .rsp = (t.regs.set .rsp (t.regs.get .rsp + 72#64)).get .rsp
        rw [Regs.get_set_same, Regs.get_set_same, sp]) (by decide +kernel))

end Discv5.Imported.Secp256k1PointAffine.X86_64
