import ImportedProofs.Secp256k1LiftX.X86_64.LocalPublic
import ImportedProofs.Secp256k1LiftX.X86_64.Radicand
import ImportedProofs.Secp256k1PointAffine.X86_64.EntryPublic

namespace Discv5.Imported.Secp256k1LiftX.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute returnInstr)
open Crypto.Poly1305.X86_64 (localAccesses execute_append callerEnter enteredCaller entered_caller_state
  caller_enter_execution dataEvents)
open Crypto.P256.ModPow.X86_64 (checkForm linear)
open Crypto.Kzg.FrMul.X86_64 (observe pushInstruction push_observe restore_observe)
open Crypto.HMACSHA256.X86_64 (saveSlots returnSlots popInstruction releaseFrame release_step)
open Crypto.X25519.Mul.X86_64 (publicEvents publicEvents_append)
open Crypto.P256.PointLoad.X86_64 (parentTrace coordinate_observations inputReads modulusReads)
open Crypto.Baseline (Authority)
open Discv5.Imported.Secp256k1PointAffine.X86_64 (plain_public)

structure PublicInputs (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  stack : s.regs.get .rsp = t.regs.get .rsp
  output : s.regs.get .rdi = t.regs.get .rdi
  input : s.regs.get .rsi = t.regs.get .rsi
  link : returnPC s = returnPC t
  tag : tagByte s = tagByte t
  x : coordinate s = coordinate t

private theorem arguments_plain :
    ∀ i ∈ arguments, checkForm i = true ∧ linear i = true ∧ ∀ u, localAccesses u i = some [] := by
  intro i member
  simp only [arguments, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, fun _ => rfl⟩

theorem enter_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    parentTrace enterCode s = parentTrace enterCode t := by
  rw [parent_publicEvents wrapper_checks.1, parent_publicEvents wrapper_checks.1]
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
  have reserve : publicEvents (callerEnter 200#64 7) s = publicEvents (callerEnter 200#64 7) t := by
    change publicEvents (saveSlots.map pushInstruction ++ [⟨.bin .sub .q (.reg .rsp) (.imm 200), 7⟩]) s =
      publicEvents (saveSlots.map pushInstruction ++ [⟨.bin .sub .q (.reg .rsp) (.imm 200), 7⟩]) t
    rw [publicEvents_append, publicEvents_append, pushes, pushes, push_observe saveSlots liveS liveT pc sp]
    change _ ++ [((execute (saveSlots.map pushInstruction) s).rip, (⟨.bin .sub .q (.reg .rsp) (.imm 200), 7⟩ : Instr), [])] =
      _ ++ [((execute (saveSlots.map pushInstruction) t).rip, (⟨.bin .sub .q (.reg .rsp) (.imm 200), 7⟩ : Instr), [])]
    rw [afterPC s liveS, afterPC t liveT, pc]
  unfold enterCode
  rw [publicEvents_append, publicEvents_append, reserve]
  congr 1
  have argsS : (execute arguments (execute (callerEnter 200#64 7) s)).ms = none := by
    rw [← execute_append]
    exact (enter_effect s liveS).live
  have argsT : (execute arguments (execute (callerEnter 200#64 7) t)).ms = none := by
    rw [← execute_append]
    exact (enter_effect t liveT).live
  apply plain_public _ argsS argsT arguments_plain
  rw [caller_enter_execution _ _ _ liveS, caller_enter_execution _ _ _ liveT]
  rw [(entered_caller_state s 200#64 7).2.1, (entered_caller_state t 200#64 7).2.1, pc]

theorem leave_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    parentTrace leaveCode s = parentTrace leaveCode t := by
  rw [parent_publicEvents wrapper_checks.2.2.2.2.2.2.2.2.2,
    parent_publicEvents wrapper_checks.2.2.2.2.2.2.2.2.2]
  have pops (slots : List (GPR × Nat)) (u : Cpu) :
      publicEvents (slots.map popInstruction ++ [returnInstr]) u =
      observe (slots.map popInstruction ++ [returnInstr]) u := by
    induction slots generalizing u with
    | nil => rfl
    | cons slot tail ih =>
      simp only [List.map_cons, List.cons_append, publicEvents, observe, ih]
      rfl
  change (s.rip, ⟨.bin .add .q (.reg .rsp) (.imm 200), 7⟩, []) ::
      publicEvents (returnSlots.map popInstruction ++ [returnInstr])
        (step ⟨.bin .add .q (.reg .rsp) (.imm 200), 7⟩ s) =
    (t.rip, ⟨.bin .add .q (.reg .rsp) (.imm 200), 7⟩, []) ::
      publicEvents (returnSlots.map popInstruction ++ [returnInstr])
        (step ⟨.bin .add .q (.reg .rsp) (.imm 200), 7⟩ t)
  rw [pc, release_step _ _ _ liveS, release_step _ _ _ liveT, pops, pops]
  exact congrArg (List.cons _) (restore_observe returnSlots liveS liveT
    (congrArg (· + BitVec.ofNat 64 7) pc)
    (by change (s.regs.set .rsp (s.regs.get .rsp + 200#64)).get .rsp =
        (t.regs.set .rsp (t.regs.get .rsp + 200#64)).get .rsp
        rw [Regs.get_set_same, Regs.get_set_same, sp]) (by decide +kernel))

set_option maxRecDepth 19000 in
theorem PublicInputs.tag_trace {s t : Cpu} {a b : Authority} (same : PublicInputs s t)
    (h : Invocation s a) (k : Invocation t b) : tagTrace s = tagTrace t := by
  obtain ⟨_, _, taggedS, _⟩ := h.run_tag
  obtain ⟨_, _, taggedT, _⟩ := k.run_tag
  have enteredS := enter_effect s h.live
  have enteredT := enter_effect t k.live
  have next : (execute enterCode s).rip = (execute enterCode t).rip := by
    rw [enteredS.pc, enteredT.pc, same.pc]
  have bytes : dataEvents tagCode (execute enterCode s) = dataEvents tagCode (execute enterCode t) := by
    have address : (execute enterCode s).regs.get .rbp = (execute enterCode t).regs.get .rbp := by
      rw [enteredS.input, enteredT.input, same.input]
    change some ([⟨false, ({ base := some .rbp } : Ea).addr (execute enterCode s)
        ((execute enterCode s).rip + 5#64), 1⟩] : List Crypto.ARM64.Imported.DataAccess) =
      some [⟨false, ({ base := some .rbp } : Ea).addr (execute enterCode t)
        ((execute enterCode t).rip + 5#64), 1⟩]
    simp [Ea.addr, Ea.offset, address]
  unfold tagTrace
  rw [enter_public same.pc same.stack h.live k.live,
    parent_public wrapper_checks.2.1 next taggedS.live taggedT.live bytes]

theorem PublicInputs.coordinate_trace {s t : Cpu} {a b : Authority} (same : PublicInputs s t)
    (h : Invocation s a) (k : Invocation t b) (tag : recognizedTag (tagByte s)) :
    coordinateTrace s = coordinateTrace t := by
  obtain ⟨pcS, _, ctxS, _⟩ := h.run_tag
  obtain ⟨pcT, _, ctxT, _⟩ := k.run_tag
  have pc : (tagged s).rip = (tagged t).rip := by rw [pcS, pcT, same.pc, same.tag]
  have tagT := same.tag ▸ tag
  obtain ⟨_, _, _, checkedS, _⟩ := h.run_coordinate tag
  obtain ⟨_, _, _, checkedT, _⟩ := k.run_coordinate tagT
  have bytes : dataEvents coordinateCode (tagged s) = dataEvents coordinateCode (tagged t) := by
    rw [coordinateCode, coordinate_observations _ _ _ ctxS.live, coordinate_observations _ _ _ ctxT.live]
    rw [ctxS.input, ctxT.input, ctxS.table, ctxT.table, same.input]
    have table : (constantsRegion s).base = (constantsRegion t).base := by
      change s.rip + 0x1358#64 = t.rip + 0x1358#64
      rw [same.pc]
    rw [table]
  unfold coordinateTrace
  rw [same.tag_trace h k, parent_public wrapper_checks.2.2.1 pc checkedS.live checkedT.live bytes]

theorem PublicInputs.initial_trace {s t : Cpu} {a b : Authority} (same : PublicInputs s t)
    (h : Invocation s a) (k : Invocation t b) (tag : recognizedTag (tagByte s))
    (reduced : (coordinate s).value < prime) :
    initialTrace s = initialTrace t := by
  have tagT := same.tag ▸ tag
  obtain ⟨pcS, _, _, ctxS, _⟩ := h.run_coordinate tag
  obtain ⟨pcT, _, _, ctxT, _⟩ := k.run_coordinate tagT
  have pc : (checked s).rip = (checked t).rip := by rw [pcS, pcT, same.pc, same.x]
  have bytes : dataEvents storeInput (checked s) = dataEvents storeInput (checked t) := by
    rw [store_events _ ctxS.live, store_events _ ctxT.live, ctxS.stack, ctxT.stack, same.stack]
  obtain ⟨_, initS, _, _⟩ := h.initialize tag reduced
  obtain ⟨_, initT, _, _⟩ := k.initialize tagT (same.x ▸ reduced)
  unfold initialTrace
  rw [same.coordinate_trace h k tag, parent_public wrapper_checks.2.2.2.1 pc initS.live initT.live bytes]

end Discv5.Imported.Secp256k1LiftX.X86_64
