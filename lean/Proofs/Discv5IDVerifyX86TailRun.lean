import Proofs.Discv5IDVerifyX86Reference

namespace Discv5.IDVerify.X86_64

open X86
open Crypto.Baseline (Authority BorrowScope KeepsBorrowed)
open Crypto.ChaCha20.X86_64 (execute returnInstr)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority savedBase savedOffset returnSlots popInstruction
  releaseFrame release_step)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants DataPermitted)
open Crypto.Kzg.FrMul.X86_64 (restore_grants)
open Crypto.X86_64 (Environment savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)

def statusTrace (s : Cpu) :=
  parentTrace statusBranch s ++
    if s.regs.get .rax = 0 then [] else parentTrace statusFallback (execute statusBranch s)

private theorem status_fallthrough (s : Cpu) (live : s.ms = none) (nonzero : s.regs.get .rax ≠ 0#64) :
    execute statusBranch s = {afterTest s with rip := s.rip + 5#64} := by
  simp only [statusBranch, execute, List.foldl_cons, List.foldl_nil]
  rw [test_effect s live]
  simp [skipInvalid, step, Cpu.stopped, live, afterTest, Cc.eval, Flags.logic,
    Flags.fromResult, Value.isZero, Value.trunc_q, nonzero, Cpu.setRip, BitVec.add_assoc]

theorem status_replay {base : Val} {layout : LinkLayout} {s : Cpu} {authority : Authority}
    (pc : s.rip = base + 0x99#64) (live : s.ms = none) (target : canonical (s.rip + 10#64) = true)
    (image : loaded (chunks layout) base s) (code : CodeAuthority (chunks layout) base authority)
    (branchData : DataGrants authority statusBranch s)
    (fallbackData : s.regs.get .rax ≠ 0#64 → DataGrants authority statusFallback (execute statusBranch s)) :
    LinkedReplay (family base layout) authority s (statusTrace s) (statusRoute s) := by
  have routed := status_effect s live target
  by_cases zero : s.regs.get .rax = (0 : Val)
  · have branch : statusRoute s = execute statusBranch s := by
      simp only [statusRoute, if_pos zero, statusBranch, execute, List.foldl_cons, List.foldl_nil]
    have branchLive : (execute statusBranch s).ms = none := by rw [← branch, routed]; exact live
    rw [branch]
    simpa only [statusTrace, if_pos zero, List.append_nil] using
      status_branch_replay pc image code branchData branchLive
  · have fall := status_fallthrough s live zero
    have branchLive : (execute statusBranch s).ms = none := by rw [fall]; exact live
    have branch := status_branch_replay pc image code branchData branchLive
    have fallbackPC : (execute statusBranch s).rip = base + 0x9e#64 := by
      rw [fall]
      change s.rip + 5#64 = _
      rw [pc, BitVec.add_assoc]
      rfl
    have fallback : statusRoute s = execute statusFallback (execute statusBranch s) := by
      simp only [statusRoute, if_neg zero, statusBranch, statusFallback, execute,
        List.foldl_cons, List.foldl_nil]
    have fallbackLive : (execute statusFallback (execute statusBranch s)).ms = none := by
      rw [← fallback, routed]
      exact live
    have fallbackImage := branch.keeps_code ⟨code.code, code.separate⟩ image
    rw [fallback]
    simpa only [statusTrace, if_neg zero] using
      branch.append (status_fallback_replay fallbackPC fallbackImage code (fallbackData zero) fallbackLive)

private theorem restore_data {a : Authority} (slots : List (GPR × Nat)) (s : Cpu)
    (grants : Crypto.Kzg.FrMul.X86_64.DataGrants a (slots.map popInstruction ++ [returnInstr]) s) :
    DataGrants a (slots.map popInstruction ++ [returnInstr]) s := by
  induction slots generalizing s with
  | nil => exact grants
  | cons item rest ih => exact ⟨grants.1, ih _ grants.2⟩

theorem tail_grants_from_entry {initial s : Cpu} {a : Authority}
    (live : s.ms = none) (target : canonical (s.rip + 10#64) = true)
    (stack : s.regs.get .rsp = initial.regs.get .rsp - 248#64)
    (slots : ∀ j, j + 8 ≤ 56 → DataPermitted a ⟨false, savedBase initial + BitVec.ofNat 64 j, 8⟩) :
    DataGrants a statusBranch s ∧
      (s.regs.get .rax ≠ 0#64 → DataGrants a statusFallback (execute statusBranch s)) ∧
      DataGrants a leave (statusRoute s) := by
  refine ⟨⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩,
    fun _ => ⟨⟨[], rfl, by simp⟩, trivial⟩, ?_⟩
  let routed := statusRoute s
  have routedLive : routed.ms = none := by
    rw [show routed = statusRoute s from rfl, status_effect _ live target]
    exact live
  have routedSP : routed.regs.get .rsp = s.regs.get .rsp := by
    rw [show routed = statusRoute s from rfl, status_effect _ live target]
    exact Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.rsp)
  change DataGrants a
    (⟨.bin .add .q (.reg .rsp) (.imm 200#64), 7⟩ :: (returnSlots.map popInstruction ++ [returnInstr])) routed
  refine ⟨⟨[], rfl, by simp⟩, ?_⟩
  rw [release_step _ _ _ routedLive]
  apply restore_data
  refine restore_grants returnSlots (savedBase initial) 0 (releaseFrame routed 200 7)
    routedLive ?_ (by decide +kernel) (by decide) ?_
  · change (routed.regs.set .rsp (routed.regs.get .rsp + 200#64)).get .rsp = _
    rw [Regs.get_set_same, routedSP, stack, savedBase]
    bv_omega
  · intro j _ _ extent
    exact slots j extent

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
theorem scheduled_tail {base : Val} {layout : LinkLayout} {initial s : Cpu} {authority : Authority}
    {outer : BorrowScope}
    (pc : s.rip = base + 0x99#64) (live : s.ms = none)
    (target : canonical (s.rip + 10#64) = true) (returnTarget : canonical (returnPC initial) = true)
    (image : loaded (chunks layout) base s) (code : CodeAuthority (chunks layout) base authority)
    (rights : ScopedAuthority outer authority)
    (imageHeld : ∀ i < Crypto.Keccak256.byteLength (chunks layout), outer.protected (base + BitVec.ofNat 64 i))
    (branchData : DataGrants authority statusBranch s)
    (fallbackData : s.regs.get .rax ≠ 0#64 → DataGrants authority statusFallback (execute statusBranch s))
    (leaveData : DataGrants authority leave (statusRoute s))
    (stack : s.regs.get .rsp = initial.regs.get .rsp - 248#64)
    (link : s.mem.readSize .q (initial.regs.get .rsp) = returnPC initial)
    (saved : ∀ i : Fin 6, s.mem.readSize .q (savedBase initial + BitVec.ofNat 64 (savedOffset i)) =
      initial.regs.get (savedReg i))
    (env : Environment outer) (tick : Nat) (actual : Mem)
    (agree : KeepsBorrowed outer s.mem.read actual.read) :
    let routed := statusRoute s
    let final := execute leave routed
    ∃ m : Mem,
      LinkedSchedule (family base layout) authority env tick {s with mem := actual}
        (statusTrace s ++ parentTrace leave routed) {final with mem := m} ∧
      ({final with mem := m} : Cpu).rip = returnPC initial ∧
      ({final with mem := m} : Cpu).regs.get .rsp = initial.regs.get .rsp + 8#64 ∧
      (∀ i : Fin 6, ({final with mem := m} : Cpu).regs.get (savedReg i) = initial.regs.get (savedReg i)) ∧
      ({final with mem := m} : Cpu).regs.get .rax = routed.regs.get .rax ∧
      ({final with mem := m} : Cpu).ms = none ∧
      KeepsBorrowed outer s.mem.read m.read := by
  let routed := statusRoute s
  have tested := status_replay pc live target image code branchData fallbackData
  have effect := status_effect s live target
  have readyLive : routed.ms = none := by rw [show routed = statusRoute s from rfl, effect]; exact live
  have readyPC : routed.rip = base + 0xa3#64 := by
    rw [show routed = statusRoute s from rfl, effect]
    change s.rip + 10#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have readySP : routed.regs.get .rsp = s.regs.get .rsp := by
    rw [show routed = statusRoute s from rfl, effect]
    exact Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.rsp)
  have readyMemory : routed.mem = s.mem := by rw [show routed = statusRoute s from rfl, effect]; rfl
  have abi := leave_effect initial routed readyLive returnTarget (readySP.trans stack)
    (readyMemory ▸ link) (readyMemory ▸ saved)
  have exited := leave_replay readyPC (tested.keeps_code ⟨code.code, code.separate⟩ image) code leaveData abi.live
  obtain ⟨m, now, kept⟩ :=
    (tested.append exited).scheduled env rights (fun _ i fit => imageHeld i fit) tick actual agree
  rcases abi with ⟨finalPC, finalSP, registers, status, memory, finalLive⟩
  exact ⟨m, now, finalPC, finalSP, registers, status, finalLive,
    fun p held => (kept p held).trans (congrArg (fun mem => mem.read p) (memory.trans readyMemory))⟩

open Crypto.P256.ModPow.X86_64 (read_word_of_agreement)
open Discv5.Imported.Secp256k1Verify.X86_64 (NativeResult nativeInput output)

theorem scheduled_tail_reference {outer : BorrowScope} {input : Input} {child returned : Cpu} {actual : Mem}
    (same : Discv5.Imported.Secp256k1Verify.reference (nativeInput child) =
      Discv5.IDVerify.reference input)
    (result : NativeResult child returned)
    (target : canonical (returned.rip + 10#64) = true)
    (valid : (output child).Valid)
    (held : ∀ p, (output child).Contains p → outer.protected p)
    (retains : KeepsBorrowed outer returned.mem.read actual.read) :
    (statusRoute returned).regs.get .rax = BitVec.ofNat 64 (status (Discv5.IDVerify.reference input)) ∧
    match Discv5.IDVerify.reference input with
    | .invalidKey => ∀ p, (output child).Contains p → actual.read p = child.mem.read p
    | .checked valid => actual.readSize .q (child.regs.get .rcx) = if valid then 1#64 else 0#64 := by
  obtain ⟨_, status, answer⟩ := returned_reference same result target
  have unchanged : (statusRoute returned).mem = returned.mem := by
    rw [status_effect returned result.live target]
    rfl
  rw [unchanged] at answer
  refine ⟨status, ?_⟩
  cases evaluated : Discv5.IDVerify.reference input with
  | invalidKey =>
    rw [evaluated] at answer
    exact fun p inside => (retains p (held p inside)).trans (answer p inside)
  | checked value =>
    rw [evaluated] at answer
    have word := read_word_of_agreement returned.mem actual (output child) valid
      (fun p inside => retains p (held p inside)) 0 (by change 0 + 8 ≤ 8; decide)
    exact (by simpa only [output, BitVec.add_zero] using word : _ = _).trans answer

end Discv5.IDVerify.X86_64
