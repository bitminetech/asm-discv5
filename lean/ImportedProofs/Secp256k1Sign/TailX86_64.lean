import ImportedProofs.Secp256k1Sign.BoundaryX86_64

namespace Discv5.IDSign.X86_64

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
open Discv5.IDVerify.X86_64.CallerABI (returnPC Returned leave leave_effect)


set_option maxHeartbeats 5000000
set_option maxRecDepth 31000

def statusBranch : List Instr := [checkStatus, skipInvalid]

def statusFallback : List Instr := [invalid]

theorem status_branch_supported (layout : LinkLayout) :
    checkPath layout 0x8e statusBranch = true := by
  cases layout <;> decide +kernel

theorem status_fallback_supported (layout : LinkLayout) :
    checkPath layout 0x94 statusFallback = true := by
  cases layout <;> decide +kernel

theorem status_branch_replay {base : Val} {layout : LinkLayout} {s : Cpu} {a : Authority}
    (pc : s.rip = base + 0x8e#64)
    (image : loaded (chunks layout) base s) (code : CodeAuthority (chunks layout) base a)
    (grants : DataGrants a statusBranch s) (live : (execute statusBranch s).ms = none) :
    LinkedReplay (family base layout) a s (parentTrace statusBranch s) (execute statusBranch s) :=
  path_replay (status_branch_supported layout) pc image code grants live

theorem status_fallback_replay {base : Val} {layout : LinkLayout} {s : Cpu} {a : Authority}
    (pc : s.rip = base + 0x94#64)
    (image : loaded (chunks layout) base s) (code : CodeAuthority (chunks layout) base a)
    (grants : DataGrants a statusFallback s) (live : (execute statusFallback s).ms = none) :
    LinkedReplay (family base layout) a s (parentTrace statusFallback s) (execute statusFallback s) :=
  path_replay (status_fallback_supported layout) pc image code grants live


theorem leave_checked (layout : LinkLayout) : checkPath layout 0x99 leave = true := by
  cases layout <;> decide +kernel

theorem leave_replay {base : Val} {layout : LinkLayout} {s : Cpu} {a : Authority}
    (pc : s.rip = base + 0x99#64)
    (image : loaded (chunks layout) base s) (code : CodeAuthority (chunks layout) base a)
    (grants : DataGrants a leave s) (live : (execute leave s).ms = none) :
    LinkedReplay (family base layout) a s (parentTrace leave s) (execute leave s) :=
  path_replay (leave_checked layout) pc image code grants live


def statusTrace (s : Cpu) :=
  parentTrace statusBranch s ++
    if s.regs.get .rax = 4#64 then parentTrace statusFallback (execute statusBranch s) else []

private theorem status_fallthrough (s : Cpu) (live : s.ms = none) (bad : s.regs.get .rax = 4#64) :
    execute statusBranch s = {s with rip := s.rip + 6#64, flags := Flags.sub .q (s.regs.get .rax) 4 s.flags} := by
  simp only [statusBranch, execute, List.foldl_cons, List.foldl_nil]
  let t := {s with rip := s.rip + 4#64, flags := Flags.sub .q (s.regs.get .rax) 4 s.flags}
  have cmp : step checkStatus s = t := by
    rw [checkStatus,step_cmp_reg_imm .q .rax 4 live]
    simp [t,Cpu.getReg,Value.trunc_q]
  have z : t.flags.zf = true := by
    change (Value.trunc .q (Value.trunc .q (s.regs.get .rax - 4#64)) == 0#64) = true
    rw [bad]
    decide
  rw [cmp]
  simp [skipInvalid,step,Cpu.stopped,show t.ms = none from live,Cc.eval,z,Cpu.setRip]
  simp [t,BitVec.add_assoc,live]

theorem status_replay {base : Val} {layout : LinkLayout} {s : Cpu} {authority : Authority}
    (pc : s.rip = base + 0x8e#64) (live : s.ms = none) (target : canonical (s.rip + 11#64) = true)
    (image : loaded (chunks layout) base s) (code : CodeAuthority (chunks layout) base authority)
    (branchData : DataGrants authority statusBranch s)
    (fallbackData : s.regs.get .rax = 4#64 → DataGrants authority statusFallback (execute statusBranch s)) :
    LinkedReplay (family base layout) authority s (statusTrace s) (translate s) := by
  have routed := status_effect s live target
  by_cases skip : s.regs.get .rax ≠ 4#64
  · have branch : translate s = execute statusBranch s := by
      simp only [translate, if_neg skip, statusBranch, execute, List.foldl_cons, List.foldl_nil]
    have branchLive : (execute statusBranch s).ms = none := by rw [← branch, routed]; exact live
    rw [branch]
    simpa only [statusTrace, if_neg skip, List.append_nil] using
      status_branch_replay pc image code branchData branchLive
  · have bad := not_not.mp skip
    have fall := status_fallthrough s live bad
    have branchLive : (execute statusBranch s).ms = none := by rw [fall]; exact live
    have branch := status_branch_replay pc image code branchData branchLive
    have fallbackPC : (execute statusBranch s).rip = base + 0x94#64 := by
      rw [fall]
      change s.rip + 6#64 = _
      rw [pc, BitVec.add_assoc]
      rfl
    have fallback : translate s = execute statusFallback (execute statusBranch s) := by
      simp only [translate, if_pos bad, statusBranch, statusFallback, execute,
        List.foldl_cons, List.foldl_nil]
    have fallbackLive : (execute statusFallback (execute statusBranch s)).ms = none := by
      rw [← fallback, routed]
      exact live
    have fallbackImage := branch.keeps_code ⟨code.code, code.separate⟩ image
    rw [fallback]
    simpa only [statusTrace, if_pos bad] using
      branch.append (status_fallback_replay fallbackPC fallbackImage code (fallbackData bad) fallbackLive)

private theorem restore_data {a : Authority} (slots : List (GPR × Nat)) (s : Cpu)
    (grants : Crypto.Kzg.FrMul.X86_64.DataGrants a (slots.map popInstruction ++ [returnInstr]) s) :
    DataGrants a (slots.map popInstruction ++ [returnInstr]) s := by
  induction slots generalizing s with
  | nil => exact grants
  | cons item rest ih => exact ⟨grants.1, ih _ grants.2⟩

theorem tail_grants_from_entry {initial s : Cpu} {a : Authority}
    (live : s.ms = none) (target : canonical (s.rip + 11#64) = true)
    (stack : s.regs.get .rsp = initial.regs.get .rsp - 248#64)
    (slots : ∀ j, j + 8 ≤ 56 → DataPermitted a ⟨false, savedBase initial + BitVec.ofNat 64 j, 8⟩) :
    DataGrants a statusBranch s ∧
      (s.regs.get .rax = 4#64 → DataGrants a statusFallback (execute statusBranch s)) ∧
      DataGrants a leave (translate s) := by
  refine ⟨⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩,
    fun _ => ⟨⟨[], rfl, by simp⟩, trivial⟩, ?_⟩
  let routed := translate s
  have routedLive : routed.ms = none := by
    rw [show routed = translate s from rfl, status_effect _ live target]
    exact live
  have routedSP : routed.regs.get .rsp = s.regs.get .rsp := by
    rw [show routed = translate s from rfl, status_effect _ live target]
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
    (pc : s.rip = base + 0x8e#64) (live : s.ms = none)
    (target : canonical (s.rip + 11#64) = true) (returnTarget : canonical (returnPC initial) = true)
    (image : loaded (chunks layout) base s) (code : CodeAuthority (chunks layout) base authority)
    (rights : ScopedAuthority outer authority)
    (imageHeld : ∀ i < Crypto.Keccak256.byteLength (chunks layout), outer.protected (base + BitVec.ofNat 64 i))
    (branchData : DataGrants authority statusBranch s)
    (fallbackData : s.regs.get .rax = 4#64 → DataGrants authority statusFallback (execute statusBranch s))
    (leaveData : DataGrants authority leave (translate s))
    (stack : s.regs.get .rsp = initial.regs.get .rsp - 248#64)
    (link : s.mem.readSize .q (initial.regs.get .rsp) = returnPC initial)
    (saved : ∀ i : Fin 6, s.mem.readSize .q (savedBase initial + BitVec.ofNat 64 (savedOffset i)) =
      initial.regs.get (savedReg i))
    (env : Environment outer) (tick : Nat) (actual : Mem)
    (agree : KeepsBorrowed outer s.mem.read actual.read) :
    let routed := translate s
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
  let routed := translate s
  have tested := status_replay pc live target image code branchData fallbackData
  have effect := status_effect s live target
  have readyLive : routed.ms = none := by rw [show routed = translate s from rfl, effect]; exact live
  have readyPC : routed.rip = base + 0x99#64 := by
    rw [show routed = translate s from rfl, effect]
    change s.rip + 11#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have readySP : routed.regs.get .rsp = s.regs.get .rsp := by
    rw [show routed = translate s from rfl, effect]
    exact Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.rsp)
  have readyMemory : routed.mem = s.mem := by rw [show routed = translate s from rfl, effect]
  have abi := leave_effect initial routed readyLive returnTarget (readySP.trans stack)
    (readyMemory ▸ link) (readyMemory ▸ saved)
  have exited := leave_replay readyPC (tested.keeps_code ⟨code.code, code.separate⟩ image) code leaveData abi.live
  obtain ⟨m, now, kept⟩ :=
    (tested.append exited).scheduled env rights (fun _ i fit => imageHeld i fit) tick actual agree
  rcases abi with ⟨finalPC, finalSP, registers, status, memory, finalLive⟩
  exact ⟨m, now, finalPC, finalSP, registers, status, finalLive,
    fun p held => (kept p held).trans (congrArg (fun mem => mem.read p) (memory.trans readyMemory))⟩

end Discv5.IDSign.X86_64
