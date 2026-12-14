import ImportedProofs.Discv5PacketDecode.RISCV64.Associated

namespace Discv5.PacketDecode.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

def dispatchTarget (flag count : BitVec 64) : Nat :=
  if flag = 0#64 then if count = 32#64 then 364 else 540
  else if flag = 1#64 then if count = 24#64 then 392 else 540
  else if flag = 2#64 then 426 else 540

def dispatchSteps (flag : BitVec 64) : List (Nat × Instruction) :=
  [(352, ⟨.branch .ne 23 0 28, 4⟩)] ++
  if flag = 0#64 then
    [(356, ⟨.addi 17 0 32, 4⟩), (360, ⟨.branch .ne 24 17 180, 4⟩)]
  else [(380, ⟨.addi 17 0 1, 2⟩), (382, ⟨.branch .ne 23 17 38, 4⟩)] ++
    if flag = 1#64 then
      [(386, ⟨.addi 17 0 24, 2⟩), (388, ⟨.branch .ne 24 17 152, 4⟩)]
    else [(420, ⟨.addi 17 0 2, 2⟩), (422, ⟨.branch .ne 23 17 118, 4⟩)]

def dispatchAll : List (Nat × Instruction) :=
  dispatchSteps 0#64 ++ (dispatchSteps 1#64).drop 1 ++ (dispatchSteps 2#64).drop 3

theorem dispatch_member (flag : BitVec 64) : ∀ step ∈ dispatchSteps flag, step ∈ dispatchAll := by
  intro step h
  by_cases zero : flag = 0#64
  · exact List.mem_append_left _ (List.mem_append_left _ (by simpa [dispatchSteps, zero] using h))
  · by_cases who : flag = 1#64
    · simp [dispatchAll, dispatchSteps, who] at h ⊢
      tauto
    · simp [dispatchAll, dispatchSteps, zero, who] at h ⊢
      tauto

def dispatchFollows : CPU → List (Nat × Instruction) → Prop
  | _, [] => True
  | s, (offset, instruction) :: rest => s.pc = BitVec.ofNat 64 offset ∧ dispatchFollows (instruction.step s) rest

def virtualStart (s : CPU) : CPU := {s with pc := 352#64}

private theorem rawReg (s : CPU) (pc : Addr) (mem : Memory) (r : Reg) :
    ({s with pc := pc, mem := mem}).reg r = s.reg r := rfl

private theorem zeroReg (s : CPU) : s.reg 0#5 = 0#64 := rfl

attribute [local simp] dispatchFollows dispatchSteps dispatchTarget virtualStart run Instruction.step
  Branch.taken reg_put reg_advance pc_put pc_advance memory_put memory_advance CPU.advance rawReg zeroReg

theorem dispatch_plan (s : CPU) :
    dispatchFollows (virtualStart s) (dispatchSteps (s.reg 23#5)) ∧
    (run ((dispatchSteps (s.reg 23#5)).map Prod.snd) (virtualStart s)).pc =
      BitVec.ofNat 64 (dispatchTarget (s.reg 23#5) (s.reg 24#5)) ∧
    (run ((dispatchSteps (s.reg 23#5)).map Prod.snd) (virtualStart s)).mem = s.mem ∧
    ∀ r, r ≠ 17#5 →
      (run ((dispatchSteps (s.reg 23#5)).map Prod.snd) (virtualStart s)).reg r = s.reg r := by
  by_cases zero : s.reg 23#5 = 0#64
  · by_cases correct : s.reg 24#5 = 32#64
    all_goals
      simp_all (config := {decide := true})
  · by_cases who : s.reg 23#5 = 1#64
    · by_cases correct : s.reg 24#5 = 24#64
      all_goals
        simp_all (config := {decide := true})
    · by_cases hs : s.reg 23#5 = 2#64
      all_goals
        simp_all (config := {decide := true})

def shiftDispatch (base : Addr) (s : CPU) : CPU := {s with pc := base + s.pc}

theorem dispatch_code (linked : LinkedImage) {item : Nat × Instruction} (present : item ∈ dispatchAll) :
    ∃ site, siteAt linked item.1 = some site ∧ scalarOp site.instr = some item.2.op ∧
      site.encoding.width = item.2.bytes ∧ validOperands item.2.op = true ∧
      (∀ s, item.2.op.accesses s = []) ∧
      (∀ s, (item.2.step s).mem = s.mem) ∧
      ∀ (s : CPU) (base : Addr), item.2.step (shiftDispatch base s) = shiftDispatch base (item.2.step s) := by
  simp (config := {decide := true}) [dispatchAll, dispatchSteps] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨sites5[9], by cases linked <;> rfl, rfl, rfl, by decide +kernel, fun _ => rfl, ?_, ?_⟩
    · intro s
      simp
      all_goals split <;> rfl
    · intro s base
      simp [shiftDispatch, BitVec.add_assoc]
      all_goals first | rfl | split <;> rfl
  · refine ⟨sites5[10], by cases linked <;> rfl, rfl, rfl, by decide +kernel, fun _ => rfl, ?_, ?_⟩
    · intro s
      simp
    · intro s base
      simp [shiftDispatch, BitVec.add_assoc]
      rfl
  · refine ⟨sites5[11], by cases linked <;> rfl, rfl, rfl, by decide +kernel, fun _ => rfl, ?_, ?_⟩
    · intro s
      simp
      all_goals split <;> rfl
    · intro s base
      simp [shiftDispatch, BitVec.add_assoc]
      all_goals first | rfl | split <;> rfl
  · refine ⟨sites5[17], by cases linked <;> rfl, rfl, rfl, by decide +kernel, fun _ => rfl, ?_, ?_⟩
    · intro s
      simp
    · intro s base
      simp [shiftDispatch, BitVec.add_assoc]
      rfl
  · refine ⟨sites5[18], by cases linked <;> rfl, rfl, rfl, by decide +kernel, fun _ => rfl, ?_, ?_⟩
    · intro s
      simp
      all_goals split <;> rfl
    · intro s base
      simp [shiftDispatch, BitVec.add_assoc]
      all_goals first | rfl | split <;> rfl
  · refine ⟨sites5[19], by cases linked <;> rfl, rfl, rfl, by decide +kernel, fun _ => rfl, ?_, ?_⟩
    · intro s
      simp
    · intro s base
      simp [shiftDispatch, BitVec.add_assoc]
      rfl
  · refine ⟨sites6[0], by cases linked <;> rfl, rfl, rfl, by decide +kernel, fun _ => rfl, ?_, ?_⟩
    · intro s
      simp
      all_goals split <;> rfl
    · intro s base
      simp [shiftDispatch, BitVec.add_assoc]
      all_goals first | rfl | split <;> rfl
  · refine ⟨sites6[10], by cases linked <;> rfl, rfl, rfl, by decide +kernel, fun _ => rfl, ?_, ?_⟩
    · intro s
      simp
    · intro s base
      simp [shiftDispatch, BitVec.add_assoc]
      rfl
  · refine ⟨sites6[11], by cases linked <;> rfl, rfl, rfl, by decide +kernel, fun _ => rfl, ?_, ?_⟩
    · intro s
      simp
      all_goals split <;> rfl
    · intro s base
      simp [shiftDispatch, BitVec.add_assoc]
      all_goals first | rfl | split <;> rfl

def dispatchSites (linked : LinkedImage) (plan : List (Nat × Instruction)) :=
  plan.filterMap fun p => siteAt linked p.1

theorem dispatch_replay {linked : LinkedImage} {s : CPU} {plan : List (Nat × Instruction)}
    (addresses : dispatchFollows s plan) (known : ∀ step ∈ plan, step ∈ dispatchAll)
    (loaded : WrapperLoaded linked (linkedAddress linked) s.mem)
    (exec : s.mem.canExec (linkedAddress linked) fetchExtent = true) :
    LogicalLocalPath linked (linkedAddress linked) (shiftDispatch (linkedAddress linked) s)
      (dispatchSites linked plan) (shiftDispatch (linkedAddress linked) (run (plan.map Prod.snd) s)) := by
  induction plan generalizing s with
  | nil => exact .nil _
  | cons item rest ih =>
    have first := dispatch_code linked (known item List.mem_cons_self)
    obtain ⟨site, location, op, width, valid, empty, memory, shift⟩ := first
    have pc : (shiftDispatch (linkedAddress linked) s).pc = linkedAddress linked + BitVec.ofNat 64 item.1 :=
      congrArg (linkedAddress linked + ·) addresses.1
    have stepOut : ((⟨item.2.op, site.encoding.width⟩ : Instruction).step (shiftDispatch (linkedAddress linked) s)) =
        shiftDispatch (linkedAddress linked) (item.2.step s) := by
      rw [width]
      exact shift _ _
    have path := local_step location op valid pc loaded exec (by rw [empty]; simp)
    rw [stepOut] at path
    have replay := ih addresses.2 (fun step h => known step (List.mem_cons_of_mem _ h))
      ((memory s).symm ▸ loaded) ((memory s).symm ▸ exec)
    unfold dispatchSites
    rw [List.filterMap_cons, location]
    exact path.append replay

theorem auth_dispatch_executed {linked : LinkedImage} {s : CPU}
    (pc : s.pc = linkedAddress linked + 352#64)
    (loaded : WrapperLoaded linked (linkedAddress linked) s.mem)
    (exec : s.mem.canExec (linkedAddress linked) fetchExtent = true) :
    ∃ out, LogicalLocalPath linked (linkedAddress linked) s (dispatchSites linked (dispatchSteps (s.reg 23#5))) out ∧
      out.pc = linkedAddress linked + BitVec.ofNat 64 (dispatchTarget (s.reg 23#5) (s.reg 24#5)) ∧
      out.mem = s.mem ∧ ∀ r, r ≠ 17#5 → out.reg r = s.reg r := by
  have plan := dispatch_plan s
  have replay := dispatch_replay plan.1 (dispatch_member _) loaded exec
  have start : shiftDispatch (linkedAddress linked) (virtualStart s) = s := by
    cases s
    simp [shiftDispatch] at pc ⊢
    exact pc.symm
  rw [start] at replay
  refine ⟨_, replay, ?_, plan.2.2.1, plan.2.2.2⟩
  exact congrArg (linkedAddress linked + ·) plan.2.1

end Discv5.PacketDecode.RISCV64
