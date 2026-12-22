import Proofs.Discv5IDVerifyX86PublicStages

namespace Discv5.IDVerify.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (saveSlots)
open Crypto.Kzg.FrMul.X86_64 (observe pushInstruction push_observe)
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller entered_caller_state caller_enter_execution
  execute_append localAccesses)
open Crypto.P256.ModPow.X86_64 (checkForm linear)
open Crypto.P256.PointLoad.X86_64 (parentTrace local_observations scalar_access)
open Crypto.X25519.Mul.X86_64 (publicEvents publicEvents_append)
open Crypto.ChaCha20.X86_64 (returnInstr)
open Crypto.Kzg.FrMul.X86_64 (restore_observe)
open Crypto.HMACSHA256.X86_64 (returnSlots popInstruction release_step)
open Crypto.Poly1305.X86_64 (execute_live_before)
open Crypto.P256.ModPow.X86_64 (next_pc)

open Crypto.Kzg.FrFromBytes.X86_64 (wrapperShape wrapper_form)

private theorem parent_events {ops : List Instr}
    (supported : ops.all (fun i => (wrapperShape i.op).isSome) = true) (s : Cpu) :
    parentTrace ops s = publicEvents ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons i rest ih =>
    obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp supported
    simp only [parentTrace, publicEvents, local_observations (wrapper_form head) s,
      scalar_access head, ih tail]


private theorem plain_public {ops : List Instr} {s t : Cpu} (pc : s.rip = t.rip)
    (left : (execute ops s).ms = none) (right : (execute ops t).ms = none)
    (plain : ∀ i ∈ ops, checkForm i = true ∧ linear i = true ∧ ∀ u, localAccesses u i = some []) :
    publicEvents ops s = publicEvents ops t := by
  induction ops generalizing s t with
  | nil => rfl
  | cons op trailing ih =>
    obtain ⟨shape, linearStep, noData⟩ := plain op List.mem_cons_self
    have leftLive := execute_live_before (op :: trailing) s left
    have rightLive := execute_live_before (op :: trailing) t right
    change (execute trailing (step op s)).ms = none at left
    change (execute trailing (step op t)).ms = none at right
    have nextS := next_pc shape leftLive (execute_live_before trailing (step op s) left) linearStep
    have nextT := next_pc shape rightLive (execute_live_before trailing (step op t) right) linearStep
    have next := nextS.trans ((congrArg (· + BitVec.ofNat 64 op.len) pc).trans nextT.symm)
    simp only [publicEvents, noData, Option.getD_some, pc,
      ih next left right (fun i member => plain i (List.mem_cons_of_mem _ member))]

private theorem leave_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    parentTrace leave s = parentTrace leave t := by
  rw [parent_events (ops := leave) (by decide +kernel),
    parent_events (ops := leave) (by decide +kernel)]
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

private theorem entry_arguments_plain :
    ∀ i ∈ arguments, checkForm i = true ∧ linear i = true ∧ ∀ u, localAccesses u i = some [] := by
  simp only [arguments, List.mem_cons, List.not_mem_nil, or_false]
  rintro i (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    exact ⟨rfl, rfl, fun _ => rfl⟩

private theorem reserve_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (ls : s.ms = none) (lt : t.ms = none) :
    publicEvents (callerEnter 200#64 7) s = publicEvents (callerEnter 200#64 7) t := by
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
  change publicEvents (saveSlots.map pushInstruction ++ [⟨.bin .sub .q (.reg .rsp) (.imm 200), 7⟩]) s =
    publicEvents (saveSlots.map pushInstruction ++ [⟨.bin .sub .q (.reg .rsp) (.imm 200), 7⟩]) t
  rw [publicEvents_append, publicEvents_append, pushes, pushes, push_observe saveSlots ls lt pc sp]
  change _ ++ [((execute (saveSlots.map pushInstruction) s).rip, (⟨.bin .sub .q (.reg .rsp) (.imm 200), 7⟩ : Instr), [])] =
    _ ++ [((execute (saveSlots.map pushInstruction) t).rip, (⟨.bin .sub .q (.reg .rsp) (.imm 200), 7⟩ : Instr), [])]
  rw [afterPC s ls, afterPC t lt, pc]

theorem entry_trace_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (ls : s.ms = none) (lt : t.ms = none) : parentTrace entry s = parentTrace entry t := by
  have form : entry.all (fun i => (wrapperShape i.op).isSome) = true := by decide +kernel
  rw [parent_events form, parent_events form, entry, publicEvents_append, publicEvents_append,
    show publicEvents (callerEnter 200 7) s = _ from reserve_public pc sp ls lt]
  congr 1
  apply plain_public _ _ _ entry_arguments_plain
  · rw [caller_enter_execution _ _ _ ls, caller_enter_execution _ _ _ lt]
    exact (entered_caller_state s 200 7).2.1.trans
      ((congrArg (· + 17#64) pc).trans (entered_caller_state t 200 7).2.1.symm)
  · rw [← execute_append]; exact (entry_effect s ls).live
  · rw [← execute_append]; exact (entry_effect t lt).live

theorem copy_setup_trace_public (part : PayloadPart) {s t : Cpu} (pc : s.rip = t.rip)
    (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace (copySetup part) s = parentTrace (copySetup part) t := by
  have form : (copySetup part).all (fun i => (wrapperShape i.op).isSome) = true := by cases part <;> decide +kernel
  rw [parent_events form, parent_events form]
  apply plain_public pc (copy_setup_effect part s ls).live (copy_setup_effect part t lt).live
  cases part <;> simp only [copySetup, List.mem_cons, List.not_mem_nil, or_false] <;>
    (rintro i (rfl | rfl | rfl); all_goals exact ⟨rfl, rfl, fun _ => rfl⟩)

theorem digest_setup_trace_public {s t : Cpu} (pc : s.rip = t.rip)
    (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace digestSetup s = parentTrace digestSetup t := by
  have form : digestSetup.all (fun i => (wrapperShape i.op).isSome) = true := by decide +kernel
  rw [parent_events form, parent_events form]
  apply plain_public pc (digest_setup_effect s ls).live (digest_setup_effect t lt).live
  simp only [digestSetup, List.mem_cons, List.not_mem_nil, or_false]
  rintro i (rfl | rfl | rfl | rfl) <;> exact ⟨rfl, rfl, fun _ => rfl⟩

theorem verify_setup_trace_public {s t : Cpu} (pc : s.rip = t.rip)
    (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace verifySetup s = parentTrace verifySetup t := by
  have form : verifySetup.all (fun i => (wrapperShape i.op).isSome) = true := by decide +kernel
  rw [parent_events form, parent_events form]
  apply plain_public pc (verify_setup_effect s ls).live (verify_setup_effect t lt).live
  simp only [verifySetup, List.mem_cons, List.not_mem_nil, or_false]
  rintro i (rfl | rfl | rfl | rfl) <;> exact ⟨rfl, rfl, fun _ => rfl⟩

private theorem status_trace_public {s t : Cpu} (pc : s.rip = t.rip)
    (ls : s.ms = none) (lt : t.ms = none) (result : s.regs.get .rax = t.regs.get .rax) :
    statusTrace s = statusTrace t := by
  have testPC : (step testStatus s).rip = (step testStatus t).rip := by
    rw [test_effect s ls, test_effect t lt]
    exact congrArg (· + 3#64) pc
  have branchTrace : parentTrace statusBranch s = parentTrace statusBranch t := by
    change [(s.rip, testStatus, []), ((step testStatus s).rip, skipInvalid, [])] =
      [(t.rip, testStatus, []), ((step testStatus t).rip, skipInvalid, [])]
    rw [pc, testPC]
  simp only [statusTrace, branchTrace]
  by_cases zero : s.regs.get .rax = 0
  · simp [zero, ← result]
  · simp only [if_neg zero, if_neg (result ▸ zero), List.append_cancel_left_eq]
    have fallthrough (u : Cpu) (live : u.ms = none) (nz : u.regs.get .rax ≠ 0#64) :
        (execute statusBranch u).rip = u.rip + 5#64 := by
      simp only [statusBranch, execute, List.foldl_cons, List.foldl_nil, test_effect u live]
      simp [skipInvalid, step, Cpu.stopped, live, afterTest, Cc.eval, Flags.logic,
        Flags.fromResult, Value.isZero, Value.trunc_q, nz, Cpu.setRip, BitVec.add_assoc]
    change [((execute statusBranch s).rip, invalidStatus, [])] =
      [((execute statusBranch t).rip, invalidStatus, [])]
    rw [fallthrough s ls zero, fallthrough t lt (result ▸ zero), pc]

theorem return_trace_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (ls : s.ms = none) (lt : t.ms = none) (result : s.regs.get .rax = t.regs.get .rax)
    (target : canonical (s.rip + 10#64) = true) : returnTrace s = returnTrace t := by
  rw [returnTrace, returnTrace, status_trace_public pc ls lt result]
  congr 1
  have routeS := status_effect s ls target
  have routeT := status_effect t lt (pc ▸ target)
  have samePC : (statusRoute s).rip = (statusRoute t).rip := by rw [routeS, routeT]; exact congrArg (· + 10#64) pc
  have sameSP : (statusRoute s).regs.get .rsp = (statusRoute t).regs.get .rsp := by
    rw [routeS, routeT]
    simpa only [Regs.get_set_ne _ .rax .rsp _ (by decide)] using sp
  have liveS : (statusRoute s).ms = none := by rw [routeS]; exact ls
  have liveT : (statusRoute t).ms = none := by rw [routeT]; exact lt
  exact leave_public samePC sameSP liveS liveT

end Discv5.IDVerify.X86_64
