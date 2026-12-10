import Proofs.Discv5NodeAddARM64PCTrace

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4000

private theorem zero_sp_compare (base : Address) (s : State) :
    ((program base).evalInst Discv5.Zero.ARM64.compare s).sp = s.sp := by
  rfl

private theorem zero_sp_storeWord (base : Address) (s : State) :
    ((program base).evalInst Discv5.Zero.ARM64.storeWord s).sp = s.sp := by
  simp only [Program.evalInst,execInstWithSvc,execStr,Discv5.Zero.ARM64.storeWord,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode]
  by_cases writable : s.mem.canWrite (s.readReg64 .x0) 8 = true <;>
    simp [writable,State.setStatus,State.setMem,State.writeReg64,State.advancePC]

private theorem zero_sp_branchToBytes (base : Address) (s : State) :
    ((program base).evalInst Discv5.Zero.ARM64.branchToBytes s).sp = s.sp := by
  change (if ConditionHolds .CC s.pstate then s.setPC (s.pc + 16) else s.advancePC).sp = s.sp
  split <;> rfl

private theorem zero_sp_subEight (base : Address) (s : State) :
    ((program base).evalInst Discv5.Zero.ARM64.subEight s).sp = s.sp := by
  rfl

private theorem zero_sp_wordBack (base : Address) (s : State) :
    ((program base).evalInst Discv5.Zero.ARM64.wordBack s).sp = s.sp := by
  change ((Discv5.Zero.ARM64.program base).evalInst Discv5.Zero.ARM64.wordBack s).sp = s.sp
  rw [Discv5.Zero.ARM64.wordBack_effect]
  rfl

private theorem zero_sp_branchToRet (base : Address) (s : State) :
    ((program base).evalInst Discv5.Zero.ARM64.branchToRet s).sp = s.sp := by
  change ((Discv5.Zero.ARM64.program base).evalInst Discv5.Zero.ARM64.branchToRet s).sp = s.sp
  rw [Discv5.Zero.ARM64.branchByte_effect]
  split <;> rfl

private theorem zero_sp_subOne (base : Address) (s : State) :
    ((program base).evalInst Discv5.Zero.ARM64.subOne s).sp = s.sp := by
  rfl

private theorem zero_sp_byteBack (base : Address) (s : State) :
    ((program base).evalInst Discv5.Zero.ARM64.byteBack s).sp = s.sp := by
  change ((Discv5.Zero.ARM64.program base).evalInst Discv5.Zero.ARM64.byteBack s).sp = s.sp
  rw [Discv5.Zero.ARM64.byteBack_effect]
  rfl

private theorem zero_sp_ret (base : Address) (s : State) :
    ((program base).evalInst Discv5.Zero.ARM64.ret s).sp = s.sp := by
  rfl

private theorem zero_sp_storeByte (base : Address) (s : State) :
    ((program base).evalInst Discv5.Zero.ARM64.storeByte s).sp = s.sp := by
  simp only [Program.evalInst,execInstWithSvc,execStr,Discv5.Zero.ARM64.storeByte,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode]
  by_cases writable : s.mem.canWrite (s.readReg64 .x0) 1 = true <;>
    simp [writable,State.setStatus,State.setMem,State.writeReg64,State.advancePC]

theorem zero_instruction_sp (base : Address) (s : State) (i : Instr)
    (valid : i ∈ Discv5.Zero.ARM64.instructions) : ((program base).evalInst i s).sp = s.sp := by
  simp [Discv5.Zero.ARM64.instructions] at valid
  rcases valid with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 <;> subst i
  · exact zero_sp_compare base s
  · exact zero_sp_branchToBytes base s
  · exact zero_sp_storeWord base s
  · exact zero_sp_subEight base s
  · exact zero_sp_wordBack base s
  · exact zero_sp_branchToRet base s
  · exact zero_sp_storeByte base s
  · exact zero_sp_subOne base s
  · exact zero_sp_byteBack base s
  · exact zero_sp_ret base s

theorem zero_replay_sp {base stop : Address} {s t : State}
    {events : List Discv5.Zero.ARM64.Observation}
    (run : Discv5.Zero.ARM64.Replay base stop s events t)
    (image : ∀ event ∈ events, event.instruction ∈ Discv5.Zero.ARM64.instructions) : t.sp = s.sp := by
  induction run with
  | done => rfl
  | @next current final i trace live inside fetched tail ih =>
    have valid : i ∈ Discv5.Zero.ARM64.instructions := by
      have h := image (Discv5.Zero.ARM64.observe current i) (by simp)
      simp only [Discv5.Zero.ARM64.observe] at h
      repeat' split at h <;> simp_all
    have stable := zero_instruction_sp base current i valid
    have equal : (Discv5.Zero.ARM64.program base).evalInst i current = (program base).evalInst i current := by
      rw [zero_instruction_handler base base i valid]
    have rest := ih (fun event member => image event (by simp [member]))
    rw [equal] at rest
    exact rest.trans stable

inductive SPStableRetires (base stop : Address) : Nat → State → State → Prop where
  | done (s : State) : SPStableRetires base stop 0 s s
  | next {n : Nat} {s t : State} (i : Instr) (live : s.status = .Running)
      (away : s.pc ≠ stop) (fetch : (program base).fetchMem s.mem s.pc = some i)
      (stable : ((program base).evalInst i s).sp = s.sp)
      (tail : SPStableRetires base stop n ((program base).evalInst i s) t) :
      SPStableRetires base stop (n+1) s t

theorem SPStableRetires.prefix_sp {base stop : Address} {s u t : State} {n total : Nat}
    (whole : SPStableRetires base stop total s t)
    (segment : RetiresUntil (program base) (fun st => st.pc = stop) n s u)
    (bound : n ≤ total) : u.sp = s.sp := by
  induction whole generalizing n u with
  | done =>
    have : n = 0 := by omega
    subst n
    cases segment
    rfl
  | @next k current final i live away fetch stable rest ih =>
    cases segment with
    | done => rfl
    | @next j current next u inside step more =>
      cases step_unique base (.exec live fetch) step
      have fit : j ≤ k := by omega
      exact (ih more fit).trans stable

theorem zero_stable_retires {base child stop outer : Address} {s t : State}
    {events : List Discv5.Zero.ARM64.Observation}
    (run : Discv5.Zero.ARM64.Replay child stop s events t)
    (image : ∀ event ∈ events, event.instruction ∈ Discv5.Zero.ARM64.instructions)
    (away : ∀ event ∈ events, event.pc ≠ outer) :
    SPStableRetires base outer events.length s t := by
  induction run with
  | done => exact .done _
  | @next current final i trace live inside fetched tail ih =>
    have valid : i ∈ Discv5.Zero.ARM64.instructions := by
      have h := image (Discv5.Zero.ARM64.observe current i) (by simp)
      simp only [Discv5.Zero.ARM64.observe] at h
      repeat' split at h <;> simp_all
    have noStop : current.pc ≠ outer := by
      have h := away (Discv5.Zero.ARM64.observe current i) (by simp)
      simp only [Discv5.Zero.ARM64.observe] at h
      repeat' split at h <;> simp_all
    have fetch : (program base).fetchMem current.mem current.pc = some i := by
      simpa [program, Discv5.Zero.ARM64.program, Program.fetchMem, Program.externAt?,
        Program.hookAtOff?, Program.ofWords] using fetched
    have rest := ih (fun event member => image event (by simp [member]))
      (fun event member => away event (by simp [member]))
    rw [zero_instruction_handler base child i valid] at rest
    exact .next i live noStop fetch (zero_instruction_sp base current i valid) rest

private theorem copy_sp_compare (base : Address) (s : State) :
    ((program base).evalInst Discv5.Copy.ARM64.compare s).sp = s.sp := by
  rfl

private theorem copy_sp_branchToBytes (base : Address) (s : State) :
    ((program base).evalInst Discv5.Copy.ARM64.branchToBytes s).sp = s.sp := by
  change (if ConditionHolds .CC s.pstate then s.setPC (s.pc + 20) else s.advancePC).sp = s.sp
  split <;> rfl

private theorem copy_sp_loadWord (base : Address) (s : State) :
    ((program base).evalInst Discv5.Copy.ARM64.loadWord s).sp = s.sp := by
  simp only [Program.evalInst,execInstWithSvc,execLdr,Discv5.Copy.ARM64.loadWord,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode]
  by_cases granted : s.mem.canRead (s.readReg64 .x1) 8 = true <;>
    simp [granted,State.setStatus,State.setMem,State.writeReg64,State.writeReg,State.advancePC]

private theorem copy_sp_storeWord (base : Address) (s : State) :
    ((program base).evalInst Discv5.Copy.ARM64.storeWord s).sp = s.sp := by
  simp only [Program.evalInst,execInstWithSvc,execStr,Discv5.Copy.ARM64.storeWord,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode]
  by_cases granted : s.mem.canWrite (s.readReg64 .x0) 8 = true <;>
    simp [granted,State.setStatus,State.setMem,State.writeReg64,State.writeReg,State.advancePC]

private theorem copy_sp_subEight (base : Address) (s : State) :
    ((program base).evalInst Discv5.Copy.ARM64.subEight s).sp = s.sp := by
  rfl

private theorem copy_sp_wordBack (base : Address) (s : State) :
    ((program base).evalInst Discv5.Copy.ARM64.wordBack s).sp = s.sp := by
  change ((Discv5.Copy.ARM64.program base).evalInst Discv5.Copy.ARM64.wordBack s).sp = s.sp
  rw [Discv5.Copy.ARM64.wordBack_effect]
  rfl

private theorem copy_sp_branchToRet (base : Address) (s : State) :
    ((program base).evalInst Discv5.Copy.ARM64.branchToRet s).sp = s.sp := by
  change ((Discv5.Copy.ARM64.program base).evalInst Discv5.Copy.ARM64.branchToRet s).sp = s.sp
  rw [Discv5.Copy.ARM64.branchByte_effect]
  split <;> rfl

private theorem copy_sp_loadByte (base : Address) (s : State) :
    ((program base).evalInst Discv5.Copy.ARM64.loadByte s).sp = s.sp := by
  simp only [Program.evalInst,execInstWithSvc,execLdr,Discv5.Copy.ARM64.loadByte,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode]
  by_cases granted : s.mem.canRead (s.readReg64 .x1) 1 = true <;>
    simp [granted,State.setStatus,State.setMem,State.writeReg64,State.writeReg,State.advancePC]

private theorem copy_sp_storeByte (base : Address) (s : State) :
    ((program base).evalInst Discv5.Copy.ARM64.storeByte s).sp = s.sp := by
  simp only [Program.evalInst,execInstWithSvc,execStr,Discv5.Copy.ARM64.storeByte,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode]
  by_cases granted : s.mem.canWrite (s.readReg64 .x0) 1 = true <;>
    simp [granted,State.setStatus,State.setMem,State.writeReg64,State.writeReg,State.advancePC]

private theorem copy_sp_subOne (base : Address) (s : State) :
    ((program base).evalInst Discv5.Copy.ARM64.subOne s).sp = s.sp := by
  rfl

private theorem copy_sp_byteBack (base : Address) (s : State) :
    ((program base).evalInst Discv5.Copy.ARM64.byteBack s).sp = s.sp := by
  change ((Discv5.Copy.ARM64.program base).evalInst Discv5.Copy.ARM64.byteBack s).sp = s.sp
  rw [Discv5.Copy.ARM64.byteBack_effect]
  rfl

private theorem copy_sp_ret (base : Address) (s : State) :
    ((program base).evalInst Discv5.Copy.ARM64.ret s).sp = s.sp := by
  rfl

theorem copy_instruction_sp (base : Address) (s : State) (i : Instr)
    (valid : i ∈ Discv5.Copy.ARM64.instructions) : ((program base).evalInst i s).sp = s.sp := by
  simp [Discv5.Copy.ARM64.instructions] at valid
  rcases valid with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 <;> subst i
  · exact copy_sp_compare base s
  · exact copy_sp_branchToBytes base s
  · exact copy_sp_loadWord base s
  · exact copy_sp_storeWord base s
  · exact copy_sp_subEight base s
  · exact copy_sp_wordBack base s
  · exact copy_sp_branchToRet base s
  · exact copy_sp_loadByte base s
  · exact copy_sp_storeByte base s
  · exact copy_sp_subOne base s
  · exact copy_sp_byteBack base s
  · exact copy_sp_ret base s

theorem copy_stable_retires {base child stop outer : Address} {s t : State}
    {events : List Discv5.Copy.ARM64.Observation}
    (run : Discv5.Copy.ARM64.Replay child stop s events t)
    (image : ∀ event ∈ events, event.instruction ∈ Discv5.Copy.ARM64.instructions)
    (away : ∀ event ∈ events, event.pc ≠ outer) :
    SPStableRetires base outer events.length s t := by
  induction run with
  | done => exact .done _
  | @next current final i trace live inside fetched tail ih =>
    have valid : i ∈ Discv5.Copy.ARM64.instructions := by
      have h := image (Discv5.Copy.ARM64.observe current i) (by simp)
      simp only [Discv5.Copy.ARM64.observe] at h
      repeat' split at h <;> simp_all
    have noStop : current.pc ≠ outer := by
      have h := away (Discv5.Copy.ARM64.observe current i) (by simp)
      simp only [Discv5.Copy.ARM64.observe] at h
      repeat' split at h <;> simp_all
    have fetch : (program base).fetchMem current.mem current.pc = some i := by
      simpa [program, Discv5.Copy.ARM64.program, Program.fetchMem, Program.externAt?,
        Program.hookAtOff?, Program.ofWords] using fetched
    have rest := ih (fun event member => image event (by simp [member]))
      (fun event member => away event (by simp [member]))
    rw [copy_instruction_handler base child i valid] at rest
    exact .next i live noStop fetch (copy_instruction_sp base current i valid) rest

private theorem unconditional_branch_sp (base : Address) (s : State) (off : BitVec 64) :
    ((program base).evalInst (.b off) s).sp = s.sp := rfl

private theorem equal_sp_site0 (base : Address) (s : State) :
    ((program base).evalInst Discv5.Model.ByteEqual.ARM64.instructions[0]! s).sp = s.sp := by
  rfl

private theorem equal_sp_site1 (base : Address) (s : State) :
    ((program base).evalInst Discv5.Model.ByteEqual.ARM64.instructions[1]! s).sp = s.sp := by
  by_cases test : s.readReg64 (.gpr (2#5)) = 0#64 <;>
    simp [Discv5.Model.ByteEqual.ARM64.instructions,Discv5.Model.ByteEqual.ARM64.guard,
      Program.evalInst,execInstWithSvc,State.setPC,State.advancePC,State.readReg,test]

private theorem equal_sp_site2 (base : Address) (s : State) :
    ((program base).evalInst Discv5.Model.ByteEqual.ARM64.instructions[2]! s).sp = s.sp := by
  simp only [Discv5.Model.ByteEqual.ARM64.instructions,Discv5.Model.ByteEqual.ARM64.body,
    List.getElem!_cons_zero,List.getElem!_cons_succ,Program.evalInst,execInstWithSvc,execLdr,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode]
  by_cases granted : s.mem.canRead (s.readReg64 .x0) 1 = true <;>
    simp [granted,State.setStatus,State.writeReg64,State.writeReg,State.advancePC]

private theorem equal_sp_site3 (base : Address) (s : State) :
    ((program base).evalInst Discv5.Model.ByteEqual.ARM64.instructions[3]! s).sp = s.sp := by
  simp only [Discv5.Model.ByteEqual.ARM64.instructions,Discv5.Model.ByteEqual.ARM64.body,
    List.getElem!_cons_zero,List.getElem!_cons_succ,Program.evalInst,execInstWithSvc,execLdr,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode]
  by_cases granted : s.mem.canRead (s.readReg64 .x1) 1 = true <;>
    simp [granted,State.setStatus,State.writeReg64,State.writeReg,State.advancePC]

private theorem equal_sp_site4 (base : Address) (s : State) :
    ((program base).evalInst Discv5.Model.ByteEqual.ARM64.instructions[4]! s).sp = s.sp := by
  rfl

private theorem equal_sp_site5 (base : Address) (s : State) :
    ((program base).evalInst Discv5.Model.ByteEqual.ARM64.instructions[5]! s).sp = s.sp := by
  rfl

private theorem equal_sp_site6 (base : Address) (s : State) :
    ((program base).evalInst Discv5.Model.ByteEqual.ARM64.instructions[6]! s).sp = s.sp := by
  rfl

private theorem equal_sp_site7 (base : Address) (s : State) :
    ((program base).evalInst Discv5.Model.ByteEqual.ARM64.instructions[7]! s).sp = s.sp := by
  exact unconditional_branch_sp base s _

private theorem equal_sp_site8 (base : Address) (s : State) :
    ((program base).evalInst Discv5.Model.ByteEqual.ARM64.instructions[8]! s).sp = s.sp := by
  rfl

private theorem equal_sp_site9 (base : Address) (s : State) :
    ((program base).evalInst Discv5.Model.ByteEqual.ARM64.instructions[9]! s).sp = s.sp := by
  rfl

private theorem equal_sp_site10 (base : Address) (s : State) :
    ((program base).evalInst Discv5.Model.ByteEqual.ARM64.instructions[10]! s).sp = s.sp := by
  rfl

theorem equal_instruction_sp (base : Address) (s : State) (site : Fin 11) :
    ((program base).evalInst Discv5.Model.ByteEqual.ARM64.instructions[site.val]! s).sp = s.sp := by
  obtain ⟨i,bound⟩ := site
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
  rcases choices with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 <;> subst i
  · exact equal_sp_site0 base s
  · exact equal_sp_site1 base s
  · exact equal_sp_site2 base s
  · exact equal_sp_site3 base s
  · exact equal_sp_site4 base s
  · exact equal_sp_site5 base s
  · exact equal_sp_site6 base s
  · exact equal_sp_site7 base s
  · exact equal_sp_site8 base s
  · exact equal_sp_site9 base s
  · exact equal_sp_site10 base s

theorem equal_stable_retires {base child outer : Address} {s t : State}
    {events : List Discv5.Model.ByteEqual.ARM64.Observation}
    (run : Discv5.Model.ByteEqual.ARM64.Replay child s events t)
    (away : ∀ event ∈ events, event.1 ≠ outer) :
    SPStableRetires base outer events.length s t := by
  induction run with
  | done => exact .done _
  | @next current final tail site here live fetched rest ih =>
    have fetch : (program base).fetchMem current.mem current.pc = some Discv5.Model.ByteEqual.ARM64.instructions[site.val]! := by
      simpa [program, Discv5.Model.ByteEqual.ARM64.program, Program.fetchMem, Program.externAt?,
        Program.hookAtOff?, Program.ofWords] using fetched
    have noStop : current.pc ≠ outer := away (Discv5.Model.ByteEqual.ARM64.observe Discv5.Model.ByteEqual.ARM64.instructions[site.val]! current) (by simp)
    have remaining := ih (fun event member => away event (by simp [member]))
    rw [equal_handler base child site] at remaining
    exact .next _ live noStop fetch (equal_instruction_sp base current site) remaining

private theorem conditional_branch_sp (base : Address) (s : State) (cond : CondCode) (off : BitVec 64) :
    ((program base).evalInst (.bCond cond off) s).sp = s.sp := by
  change (if ConditionHolds cond s.pstate then s.setPC (s.pc + off) else s.advancePC).sp = s.sp
  split <;> rfl

private theorem compare_branch_sp (base : Address) (s : State) (w : Width) (nonzero : Bool) (rt : Reg) (off : BitVec 64) :
    ((program base).evalInst (.cbz w nonzero rt off) s).sp = s.sp := by
  change (if (if nonzero then (s.readReg w rt == 0#64) != true else s.readReg w rt == 0#64) then s.setPC (s.pc + off) else s.advancePC).sp = s.sp
  split <;> split <;> rfl

private theorem count_sp_site0 (base : Address) (s : State) :
    ((program base).evalInst Discv5.Model.NodeCount.ARM64.instructions[0]! s).sp = s.sp := by
  simp only [Discv5.Model.NodeCount.ARM64.instructions,List.getElem!_cons_zero,List.getElem!_cons_succ,
    Program.evalInst,execInstWithSvc,execLdr,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode]
  by_cases granted : s.mem.canRead (s.readReg64 (.gpr (0#5)) + 8#64) 8 = true <;>
    simp [granted,State.setStatus,State.writeReg64,State.writeReg,State.advancePC]

private theorem count_sp_site1 (base : Address) (s : State) :
    ((program base).evalInst Discv5.Model.NodeCount.ARM64.instructions[1]! s).sp = s.sp := by
  rfl

private theorem count_sp_site2 (base : Address) (s : State) :
    ((program base).evalInst Discv5.Model.NodeCount.ARM64.instructions[2]! s).sp = s.sp := by
  rfl

private theorem count_sp_site3 (base : Address) (s : State) :
    ((program base).evalInst Discv5.Model.NodeCount.ARM64.instructions[3]! s).sp = s.sp := by
  rfl

private theorem count_sp_site4 (base : Address) (s : State) :
    ((program base).evalInst Discv5.Model.NodeCount.ARM64.instructions[4]! s).sp = s.sp := by
  rfl

private theorem count_sp_site5 (base : Address) (s : State) :
    ((program base).evalInst Discv5.Model.NodeCount.ARM64.instructions[5]! s).sp = s.sp := by
  rfl

private theorem count_sp_site6 (base : Address) (s : State) :
    ((program base).evalInst Discv5.Model.NodeCount.ARM64.instructions[6]! s).sp = s.sp := by
  simp only [Discv5.Model.NodeCount.ARM64.instructions,List.getElem!_cons_zero,List.getElem!_cons_succ,
    Program.evalInst,execInstWithSvc,execLdr,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode]
  by_cases granted : s.mem.canRead (s.readReg64 (.gpr (10#5)) + 104#64) 1 = true <;>
    simp [granted,State.setStatus,State.writeReg64,State.writeReg,State.advancePC]

private theorem count_sp_site7 (base : Address) (s : State) :
    ((program base).evalInst Discv5.Model.NodeCount.ARM64.instructions[7]! s).sp = s.sp := by
  exact compare_branch_sp base s _ _ _ _

private theorem count_sp_site8 (base : Address) (s : State) :
    ((program base).evalInst Discv5.Model.NodeCount.ARM64.instructions[8]! s).sp = s.sp := by
  exact compare_branch_sp base s _ _ _ _

private theorem count_sp_site9 (base : Address) (s : State) :
    ((program base).evalInst Discv5.Model.NodeCount.ARM64.instructions[9]! s).sp = s.sp := by
  rfl

private theorem count_sp_site10 (base : Address) (s : State) :
    ((program base).evalInst Discv5.Model.NodeCount.ARM64.instructions[10]! s).sp = s.sp := by
  rfl

private theorem count_sp_site11 (base : Address) (s : State) :
    ((program base).evalInst Discv5.Model.NodeCount.ARM64.instructions[11]! s).sp = s.sp := by
  rfl

private theorem count_sp_site12 (base : Address) (s : State) :
    ((program base).evalInst Discv5.Model.NodeCount.ARM64.instructions[12]! s).sp = s.sp := by
  exact conditional_branch_sp base s _ _

private theorem count_sp_site13 (base : Address) (s : State) :
    ((program base).evalInst Discv5.Model.NodeCount.ARM64.instructions[13]! s).sp = s.sp := by
  simp only [Discv5.Model.NodeCount.ARM64.instructions,List.getElem!_cons_zero,List.getElem!_cons_succ,
    Program.evalInst,execInstWithSvc,execLdr,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode]
  by_cases granted : s.mem.canRead (s.readReg64 (.gpr (10#5)) + 105#64) 1 = true <;>
    simp [granted,State.setStatus,State.writeReg64,State.writeReg,State.advancePC]

private theorem count_sp_site14 (base : Address) (s : State) :
    ((program base).evalInst Discv5.Model.NodeCount.ARM64.instructions[14]! s).sp = s.sp := by
  rfl

private theorem count_sp_site15 (base : Address) (s : State) :
    ((program base).evalInst Discv5.Model.NodeCount.ARM64.instructions[15]! s).sp = s.sp := by
  exact conditional_branch_sp base s _ _

private theorem count_sp_site16 (base : Address) (s : State) :
    ((program base).evalInst Discv5.Model.NodeCount.ARM64.instructions[16]! s).sp = s.sp := by
  rfl

private theorem count_sp_site17 (base : Address) (s : State) :
    ((program base).evalInst Discv5.Model.NodeCount.ARM64.instructions[17]! s).sp = s.sp := by
  exact compare_branch_sp base s _ _ _ _

private theorem count_sp_site18 (base : Address) (s : State) :
    ((program base).evalInst Discv5.Model.NodeCount.ARM64.instructions[18]! s).sp = s.sp := by
  simp only [Discv5.Model.NodeCount.ARM64.instructions,List.getElem!_cons_zero,List.getElem!_cons_succ,
    Program.evalInst,execInstWithSvc,execLdr,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode]
  by_cases granted : s.mem.canRead (s.readReg64 (.gpr (10#5)) + 120#64) 8 = true <;>
    simp [granted,State.setStatus,State.writeReg64,State.writeReg,State.advancePC]

private theorem count_sp_site19 (base : Address) (s : State) :
    ((program base).evalInst Discv5.Model.NodeCount.ARM64.instructions[19]! s).sp = s.sp := by
  simp only [Discv5.Model.NodeCount.ARM64.instructions,List.getElem!_cons_zero,List.getElem!_cons_succ,
    Program.evalInst,execInstWithSvc,execLdr,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode]
  by_cases granted : s.mem.canRead (s.readReg64 (.gpr (13#5)) + 120#64) 8 = true <;>
    simp [granted,State.setStatus,State.writeReg64,State.writeReg,State.advancePC]

private theorem count_sp_site20 (base : Address) (s : State) :
    ((program base).evalInst Discv5.Model.NodeCount.ARM64.instructions[20]! s).sp = s.sp := by
  rfl

private theorem count_sp_site21 (base : Address) (s : State) :
    ((program base).evalInst Discv5.Model.NodeCount.ARM64.instructions[21]! s).sp = s.sp := by
  exact conditional_branch_sp base s _ _

private theorem count_sp_site22 (base : Address) (s : State) :
    ((program base).evalInst Discv5.Model.NodeCount.ARM64.instructions[22]! s).sp = s.sp := by
  rfl

private theorem count_sp_site23 (base : Address) (s : State) :
    ((program base).evalInst Discv5.Model.NodeCount.ARM64.instructions[23]! s).sp = s.sp := by
  rfl

private theorem count_sp_site24 (base : Address) (s : State) :
    ((program base).evalInst Discv5.Model.NodeCount.ARM64.instructions[24]! s).sp = s.sp := by
  rfl

private theorem count_sp_site25 (base : Address) (s : State) :
    ((program base).evalInst Discv5.Model.NodeCount.ARM64.instructions[25]! s).sp = s.sp := by
  exact conditional_branch_sp base s _ _

private theorem count_sp_site26 (base : Address) (s : State) :
    ((program base).evalInst Discv5.Model.NodeCount.ARM64.instructions[26]! s).sp = s.sp := by
  rfl

private theorem count_sp_site27 (base : Address) (s : State) :
    ((program base).evalInst Discv5.Model.NodeCount.ARM64.instructions[27]! s).sp = s.sp := by
  rfl

private theorem count_sp_site28 (base : Address) (s : State) :
    ((program base).evalInst Discv5.Model.NodeCount.ARM64.instructions[28]! s).sp = s.sp := by
  rfl

theorem count_instruction_sp (base : Address) (s : State) (site : Fin 29) :
    ((program base).evalInst Discv5.Model.NodeCount.ARM64.instructions[site.val]! s).sp = s.sp := by
  obtain ⟨i,bound⟩ := site
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 := by omega
  rcases choices with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22 | h23 | h24 | h25 | h26 | h27 | h28 <;> subst i
  · exact count_sp_site0 base s
  · exact count_sp_site1 base s
  · exact count_sp_site2 base s
  · exact count_sp_site3 base s
  · exact count_sp_site4 base s
  · exact count_sp_site5 base s
  · exact count_sp_site6 base s
  · exact count_sp_site7 base s
  · exact count_sp_site8 base s
  · exact count_sp_site9 base s
  · exact count_sp_site10 base s
  · exact count_sp_site11 base s
  · exact count_sp_site12 base s
  · exact count_sp_site13 base s
  · exact count_sp_site14 base s
  · exact count_sp_site15 base s
  · exact count_sp_site16 base s
  · exact count_sp_site17 base s
  · exact count_sp_site18 base s
  · exact count_sp_site19 base s
  · exact count_sp_site20 base s
  · exact count_sp_site21 base s
  · exact count_sp_site22 base s
  · exact count_sp_site23 base s
  · exact count_sp_site24 base s
  · exact count_sp_site25 base s
  · exact count_sp_site26 base s
  · exact count_sp_site27 base s
  · exact count_sp_site28 base s

theorem count_stable_retires {base child outer : Address} {s t : State}
    {events : List Discv5.Model.NodeCount.ARM64.Observation}
    (run : Discv5.Model.NodeCount.ARM64.Replay child s events t)
    (away : ∀ event ∈ events, event.1 ≠ outer) :
    SPStableRetires base outer events.length s t := by
  induction run with
  | done => exact .done _
  | @next current final tail site here live fetched rest ih =>
    have fetch : (program base).fetchMem current.mem current.pc = some Discv5.Model.NodeCount.ARM64.instructions[site.val]! := by
      simpa [program, Discv5.Model.NodeCount.ARM64.program, Program.fetchMem, Program.externAt?,
        Program.hookAtOff?, Program.ofWords] using fetched
    have noStop : current.pc ≠ outer := away (Discv5.Model.NodeCount.ARM64.observe Discv5.Model.NodeCount.ARM64.instructions[site.val]! current) (by simp)
    have remaining := ih (fun event member => away event (by simp [member]))
    rw [count_handler base child site] at remaining
    exact .next _ live noStop fetch (count_instruction_sp base current site) remaining

private theorem testbit_branch_sp (base : Address) (s : State) (w : Width) (nonzero : Bool) (rt : Reg) (bit : Nat) (off : BitVec 64) :
    ((program base).evalInst (.tbz w nonzero rt bit off) s).sp = s.sp := by
  change (if (s.readReg64 rt).getLsbD bit == nonzero then s.setPC (s.pc + off) else s.advancePC).sp = s.sp
  split <;> rfl

private theorem endpoint_sp_site0 (base : Address) (s : State) :
    ((program base).evalInst Discv5.ENREndpoint.ARM64.instructions[0]! s).sp = s.sp := by
  simp only [Discv5.ENREndpoint.ARM64.instructions,List.getElem!_cons_zero,List.getElem!_cons_succ,
    Program.evalInst,execInstWithSvc,execStp,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode]
  by_cases left : s.mem.canWrite (s.readReg64 (.gpr (1#5))) 8 = true <;> by_cases right : s.mem.canWrite ((s.readReg64 (.gpr (1#5))) + 8#64) 8 = true <;>
    simp [left,right,State.setStatus,State.setMem,State.writeReg64,State.writeReg,State.advancePC]

private theorem endpoint_sp_site1 (base : Address) (s : State) :
    ((program base).evalInst Discv5.ENREndpoint.ARM64.instructions[1]! s).sp = s.sp := by
  simp only [Discv5.ENREndpoint.ARM64.instructions,List.getElem!_cons_zero,List.getElem!_cons_succ,
    Program.evalInst,execInstWithSvc,execStp,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode]
  by_cases left : s.mem.canWrite (s.readReg64 (.gpr (1#5)) + 16#64) 8 = true <;> by_cases right : s.mem.canWrite ((s.readReg64 (.gpr (1#5)) + 16#64) + 8#64) 8 = true <;>
    simp [left,right,State.setStatus,State.setMem,State.writeReg64,State.writeReg,State.advancePC]

private theorem endpoint_sp_site2 (base : Address) (s : State) :
    ((program base).evalInst Discv5.ENREndpoint.ARM64.instructions[2]! s).sp = s.sp := by
  simp only [Discv5.ENREndpoint.ARM64.instructions,List.getElem!_cons_zero,List.getElem!_cons_succ,
    Program.evalInst,execInstWithSvc,execLdr,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode]
  by_cases left : s.mem.canRead (s.readReg64 (.gpr (0#5)) + 120#64) 8 = true <;>
    simp [left,State.setStatus,State.setMem,State.writeReg64,State.writeReg,State.advancePC]

private theorem endpoint_sp_site3 (base : Address) (s : State) :
    ((program base).evalInst Discv5.ENREndpoint.ARM64.instructions[3]! s).sp = s.sp := by
  rfl

private theorem endpoint_sp_site4 (base : Address) (s : State) :
    ((program base).evalInst Discv5.ENREndpoint.ARM64.instructions[4]! s).sp = s.sp := by
  rfl

private theorem endpoint_sp_site5 (base : Address) (s : State) :
    ((program base).evalInst Discv5.ENREndpoint.ARM64.instructions[5]! s).sp = s.sp := by
  exact conditional_branch_sp base s _ _

private theorem endpoint_sp_site6 (base : Address) (s : State) :
    ((program base).evalInst Discv5.ENREndpoint.ARM64.instructions[6]! s).sp = s.sp := by
  simp only [Discv5.ENREndpoint.ARM64.instructions,List.getElem!_cons_zero,List.getElem!_cons_succ,
    Program.evalInst,execInstWithSvc,execLdr,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode]
  by_cases left : s.mem.canRead (s.readReg64 (.gpr (0#5)) + 88#64) 8 = true <;>
    simp [left,State.setStatus,State.setMem,State.writeReg64,State.writeReg,State.advancePC]

private theorem endpoint_sp_site7 (base : Address) (s : State) :
    ((program base).evalInst Discv5.ENREndpoint.ARM64.instructions[7]! s).sp = s.sp := by
  exact compare_branch_sp base s _ _ _ _

private theorem endpoint_sp_site8 (base : Address) (s : State) :
    ((program base).evalInst Discv5.ENREndpoint.ARM64.instructions[8]! s).sp = s.sp := by
  simp only [Discv5.ENREndpoint.ARM64.instructions,List.getElem!_cons_zero,List.getElem!_cons_succ,
    Program.evalInst,execInstWithSvc,execStr,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode]
  by_cases left : s.mem.canWrite (s.readReg64 (.gpr (1#5))) 8 = true <;>
    simp [left,State.setStatus,State.setMem,State.writeReg64,State.writeReg,State.advancePC]

private theorem endpoint_sp_site9 (base : Address) (s : State) :
    ((program base).evalInst Discv5.ENREndpoint.ARM64.instructions[9]! s).sp = s.sp := by
  rfl

private theorem endpoint_sp_site10 (base : Address) (s : State) :
    ((program base).evalInst Discv5.ENREndpoint.ARM64.instructions[10]! s).sp = s.sp := by
  simp only [Discv5.ENREndpoint.ARM64.instructions,List.getElem!_cons_zero,List.getElem!_cons_succ,
    Program.evalInst,execInstWithSvc,execStr,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode]
  by_cases left : s.mem.canWrite (s.readReg64 (.gpr (1#5)) + 8#64) 8 = true <;>
    simp [left,State.setStatus,State.setMem,State.writeReg64,State.writeReg,State.advancePC]

private theorem endpoint_sp_site11 (base : Address) (s : State) :
    ((program base).evalInst Discv5.ENREndpoint.ARM64.instructions[11]! s).sp = s.sp := by
  simp only [Discv5.ENREndpoint.ARM64.instructions,List.getElem!_cons_zero,List.getElem!_cons_succ,
    Program.evalInst,execInstWithSvc,execLdr,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode]
  by_cases left : s.mem.canRead (s.readReg64 (.gpr (0#5)) + 80#64) 4 = true <;>
    simp [left,State.setStatus,State.setMem,State.writeReg64,State.writeReg,State.advancePC]

private theorem endpoint_sp_site12 (base : Address) (s : State) :
    ((program base).evalInst Discv5.ENREndpoint.ARM64.instructions[12]! s).sp = s.sp := by
  simp only [Discv5.ENREndpoint.ARM64.instructions,List.getElem!_cons_zero,List.getElem!_cons_succ,
    Program.evalInst,execInstWithSvc,execStr,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode]
  by_cases left : s.mem.canWrite (s.readReg64 (.gpr (1#5)) + 16#64) 4 = true <;>
    simp [left,State.setStatus,State.setMem,State.writeReg64,State.writeReg,State.advancePC]

private theorem endpoint_sp_site13 (base : Address) (s : State) :
    ((program base).evalInst Discv5.ENREndpoint.ARM64.instructions[13]! s).sp = s.sp := by
  rfl

private theorem endpoint_sp_site14 (base : Address) (s : State) :
    ((program base).evalInst Discv5.ENREndpoint.ARM64.instructions[14]! s).sp = s.sp := by
  rfl

private theorem endpoint_sp_site15 (base : Address) (s : State) :
    ((program base).evalInst Discv5.ENREndpoint.ARM64.instructions[15]! s).sp = s.sp := by
  exact testbit_branch_sp base s _ _ _ _ _

private theorem endpoint_sp_site16 (base : Address) (s : State) :
    ((program base).evalInst Discv5.ENREndpoint.ARM64.instructions[16]! s).sp = s.sp := by
  exact testbit_branch_sp base s _ _ _ _ _

private theorem endpoint_sp_site17 (base : Address) (s : State) :
    ((program base).evalInst Discv5.ENREndpoint.ARM64.instructions[17]! s).sp = s.sp := by
  exact testbit_branch_sp base s _ _ _ _ _

private theorem endpoint_sp_site18 (base : Address) (s : State) :
    ((program base).evalInst Discv5.ENREndpoint.ARM64.instructions[18]! s).sp = s.sp := by
  simp only [Discv5.ENREndpoint.ARM64.instructions,List.getElem!_cons_zero,List.getElem!_cons_succ,
    Program.evalInst,execInstWithSvc,execLdr,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode]
  by_cases left : s.mem.canRead (s.readReg64 (.gpr (0#5)) + 88#64) 8 = true <;>
    simp [left,State.setStatus,State.setMem,State.writeReg64,State.writeReg,State.advancePC]

private theorem endpoint_sp_site19 (base : Address) (s : State) :
    ((program base).evalInst Discv5.ENREndpoint.ARM64.instructions[19]! s).sp = s.sp := by
  rfl

private theorem endpoint_sp_site20 (base : Address) (s : State) :
    ((program base).evalInst Discv5.ENREndpoint.ARM64.instructions[20]! s).sp = s.sp := by
  simp only [Discv5.ENREndpoint.ARM64.instructions,List.getElem!_cons_zero,List.getElem!_cons_succ,
    Program.evalInst,execInstWithSvc,execLdr,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode]
  by_cases left : s.mem.canRead (s.readReg64 (.gpr (0#5)) + 112#64) 8 = true <;>
    simp [left,State.setStatus,State.setMem,State.writeReg64,State.writeReg,State.advancePC]

private theorem endpoint_sp_site21 (base : Address) (s : State) :
    ((program base).evalInst Discv5.ENREndpoint.ARM64.instructions[21]! s).sp = s.sp := by
  exact compare_branch_sp base s _ _ _ _

private theorem endpoint_sp_site22 (base : Address) (s : State) :
    ((program base).evalInst Discv5.ENREndpoint.ARM64.instructions[22]! s).sp = s.sp := by
  simp only [Discv5.ENREndpoint.ARM64.instructions,List.getElem!_cons_zero,List.getElem!_cons_succ,
    Program.evalInst,execInstWithSvc,execStr,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode]
  by_cases left : s.mem.canWrite (s.readReg64 (.gpr (1#5))) 8 = true <;>
    simp [left,State.setStatus,State.setMem,State.writeReg64,State.writeReg,State.advancePC]

private theorem endpoint_sp_site23 (base : Address) (s : State) :
    ((program base).evalInst Discv5.ENREndpoint.ARM64.instructions[23]! s).sp = s.sp := by
  rfl

private theorem endpoint_sp_site24 (base : Address) (s : State) :
    ((program base).evalInst Discv5.ENREndpoint.ARM64.instructions[24]! s).sp = s.sp := by
  simp only [Discv5.ENREndpoint.ARM64.instructions,List.getElem!_cons_zero,List.getElem!_cons_succ,
    Program.evalInst,execInstWithSvc,execStr,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode]
  by_cases left : s.mem.canWrite (s.readReg64 (.gpr (1#5)) + 8#64) 8 = true <;>
    simp [left,State.setStatus,State.setMem,State.writeReg64,State.writeReg,State.advancePC]

private theorem endpoint_sp_site25 (base : Address) (s : State) :
    ((program base).evalInst Discv5.ENREndpoint.ARM64.instructions[25]! s).sp = s.sp := by
  simp only [Discv5.ENREndpoint.ARM64.instructions,List.getElem!_cons_zero,List.getElem!_cons_succ,
    Program.evalInst,execInstWithSvc,execLdp,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode]
  by_cases left : s.mem.canRead (s.readReg64 (.gpr (0#5)) + 96#64) 8 = true <;> by_cases right : s.mem.canRead ((s.readReg64 (.gpr (0#5)) + 96#64) + 8#64) 8 = true <;>
    simp [left,right,State.setStatus,State.setMem,State.writeReg64,State.writeReg,State.advancePC]

private theorem endpoint_sp_site26 (base : Address) (s : State) :
    ((program base).evalInst Discv5.ENREndpoint.ARM64.instructions[26]! s).sp = s.sp := by
  simp only [Discv5.ENREndpoint.ARM64.instructions,List.getElem!_cons_zero,List.getElem!_cons_succ,
    Program.evalInst,execInstWithSvc,execStp,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode]
  by_cases left : s.mem.canWrite (s.readReg64 (.gpr (1#5)) + 16#64) 8 = true <;> by_cases right : s.mem.canWrite ((s.readReg64 (.gpr (1#5)) + 16#64) + 8#64) 8 = true <;>
    simp [left,right,State.setStatus,State.setMem,State.writeReg64,State.writeReg,State.advancePC]

private theorem endpoint_sp_site27 (base : Address) (s : State) :
    ((program base).evalInst Discv5.ENREndpoint.ARM64.instructions[27]! s).sp = s.sp := by
  rfl

private theorem endpoint_sp_site28 (base : Address) (s : State) :
    ((program base).evalInst Discv5.ENREndpoint.ARM64.instructions[28]! s).sp = s.sp := by
  rfl

private theorem endpoint_sp_site29 (base : Address) (s : State) :
    ((program base).evalInst Discv5.ENREndpoint.ARM64.instructions[29]! s).sp = s.sp := by
  rfl

private theorem endpoint_sp_site30 (base : Address) (s : State) :
    ((program base).evalInst Discv5.ENREndpoint.ARM64.instructions[30]! s).sp = s.sp := by
  rfl

theorem endpoint_instruction_sp (base : Address) (s : State) (i : Instr)
    (valid : i ∈ Discv5.ENREndpoint.ARM64.instructions) : ((program base).evalInst i s).sp = s.sp := by
  simp [Discv5.ENREndpoint.ARM64.instructions] at valid
  rcases valid with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22 | h23 | h24 | h25 | h26 | h27 | h28 | h29 | h30 <;> subst i
  · exact endpoint_sp_site0 base s
  · exact endpoint_sp_site1 base s
  · exact endpoint_sp_site2 base s
  · exact endpoint_sp_site3 base s
  · exact endpoint_sp_site4 base s
  · exact endpoint_sp_site5 base s
  · exact endpoint_sp_site6 base s
  · exact endpoint_sp_site7 base s
  · exact endpoint_sp_site8 base s
  · exact endpoint_sp_site9 base s
  · exact endpoint_sp_site10 base s
  · exact endpoint_sp_site11 base s
  · exact endpoint_sp_site12 base s
  · exact endpoint_sp_site13 base s
  · exact endpoint_sp_site14 base s
  · exact endpoint_sp_site15 base s
  · exact endpoint_sp_site16 base s
  · exact endpoint_sp_site17 base s
  · exact endpoint_sp_site18 base s
  · exact endpoint_sp_site19 base s
  · exact endpoint_sp_site20 base s
  · exact endpoint_sp_site21 base s
  · exact endpoint_sp_site22 base s
  · exact endpoint_sp_site23 base s
  · exact endpoint_sp_site24 base s
  · exact endpoint_sp_site25 base s
  · exact endpoint_sp_site26 base s
  · exact endpoint_sp_site27 base s
  · exact endpoint_sp_site28 base s
  · exact endpoint_sp_site29 base s
  · exact endpoint_sp_site30 base s

theorem endpoint_stable_retires {base child stop outer : Address} {s t : State}
    {events : List Discv5.ENREndpoint.ARM64.Observation}
    (run : Discv5.ENREndpoint.ARM64.Replay child stop s events t)
    (image : ∀ event ∈ events, event.instruction ∈ Discv5.ENREndpoint.ARM64.instructions)
    (away : ∀ event ∈ events, event.pc ≠ outer) :
    SPStableRetires base outer events.length s t := by
  induction run with
  | done => exact .done _
  | @next current final i trace live inside fetched tail ih =>
    have valid : i ∈ Discv5.ENREndpoint.ARM64.instructions := by
      have h := image (Discv5.ENREndpoint.ARM64.observe current i) (by simp)
      simp only [Discv5.ENREndpoint.ARM64.observe] at h
      repeat' split at h <;> simp_all
    have noStop : current.pc ≠ outer := by
      have h := away (Discv5.ENREndpoint.ARM64.observe current i) (by simp)
      simp only [Discv5.ENREndpoint.ARM64.observe] at h
      repeat' split at h <;> simp_all
    have fetch : (program base).fetchMem current.mem current.pc = some i := by
      simpa [program, Discv5.ENREndpoint.ARM64.program, Program.fetchMem, Program.externAt?,
        Program.hookAtOff?, Program.ofWords] using fetched
    have rest := ih (fun event member => image event (by simp [member]))
      (fun event member => away event (by simp [member]))
    rw [endpoint_instruction_handler base child i valid] at rest
    exact .next i live noStop fetch (endpoint_instruction_sp base current i valid) rest

/-- At every native retirement boundary inside a non-frame-allocating linked
child, the child's incoming SP is unchanged. -/
theorem leaf_child_prefix_sp {base outer : Address} {s u t : State} {kind : Child}
    {events : List (Observation kind)} {n : Nat} (children : CheckedChildren)
    (ready : ChildEntry s kind) (completed : ChildCompleted s t kind events)
    (away : ∀ event ∈ events, childEventPC kind event ≠ outer)
    (leaf : kind ≠ .find ∧ kind ≠ .fits ∧ kind ≠ .bucket)
    (segment : RetiresUntil (program base) (fun st => st.pc = outer) n s u)
    (bound : n ≤ events.length) : u.sp = s.sp := by
  cases kind with
  | endpoint => exact (endpoint_stable_retires completed.1 ((children.endpoint.effects s t events ready completed).2) away).prefix_sp segment bound
  | equal => exact (equal_stable_retires completed.1 away).prefix_sp segment bound
  | count => exact (count_stable_retires completed.1 away).prefix_sp segment bound
  | zero => exact (zero_stable_retires completed.1 ((children.zero.effects s t events ready completed).2) away).prefix_sp segment bound
  | copy => exact (copy_stable_retires completed.1 ((children.copy.effects s t events ready completed).2) away).prefix_sp segment bound
  | find => exact (leaf.1 rfl).elim
  | fits => exact (leaf.2.1 rfl).elim
  | bucket => exact (leaf.2.2 rfl).elim

/-- A nested child's frame admits precisely the incoming SP and its 96-byte
spill-frame base. -/
def NestedSP (anchor : Address) (s : State) : Prop := s.sp = anchor ∨ s.sp = anchor - 96#64

inductive NestedRetires (base stop anchor : Address) : Nat → State → State → Prop where
  | done (s : State) (within : NestedSP anchor s) : NestedRetires base stop anchor 0 s s
  | next {n : Nat} {s t : State} (i : Instr) (live : s.status = .Running)
      (away : s.pc ≠ stop) (fetch : (program base).fetchMem s.mem s.pc = some i)
      (within : NestedSP anchor s)
      (tail : NestedRetires base stop anchor n ((program base).evalInst i s) t) :
      NestedRetires base stop anchor (n+1) s t

theorem NestedRetires.append {base stop anchor : Address} {n m : Nat} {s u t : State}
    (head : NestedRetires base stop anchor n s u) (tail : NestedRetires base stop anchor m u t) :
    NestedRetires base stop anchor (n+m) s t := by
  induction head with
  | done => simpa using tail
  | next i live away fetch within _ ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using NestedRetires.next i live away fetch within (ih tail)

theorem NestedRetires.prefix_sp {base stop anchor : Address} {s u t : State} {n total : Nat}
    (whole : NestedRetires base stop anchor total s t)
    (segment : RetiresUntil (program base) (fun st => st.pc = stop) n s u)
    (bound : n ≤ total) : NestedSP anchor u := by
  induction whole generalizing n u with
  | done state within =>
    have : n = 0 := by omega
    subst n
    cases segment
    exact within
  | @next k current final i live away fetch within rest ih =>
    cases segment with
    | done => exact within
    | @next j current next u inside step more =>
      cases step_unique base (.exec live fetch) step
      exact ih more (by omega)

theorem BucketClassified.singleton_nested {base child stop outer anchor : Address} {s t : State} {event : Access}
    (run : BucketClassified child stop s [event] t) (before : NestedSP anchor s)
    (after : NestedSP anchor t) (away : event.pc ≠ outer) :
    NestedRetires base outer anchor 1 s t := by
  cases run with
  | @next current final i trace live inside fetched valid tail =>
    cases tail with
    | done =>
      have fetch : (program base).fetchMem s.mem s.pc = some i := by
        simpa [program,Discv5.Bucket.ARM64.program,Program.fetchMem,Program.externAt?,
          Program.hookAtOff?,Program.ofWords] using fetched
      have noStop : s.pc ≠ outer := by
        have h := away
        simp only [Discv5.Bucket.ARM64.observe] at h
        repeat' split at h <;> simp_all
      exact .next _ live noStop fetch before (.done _ after)

theorem bucket_save_trace_length (s : State) (n : Nat) : (Discv5.Bucket.ARM64.saveTrace s n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Discv5.Bucket.ARM64.saveTrace,ih]

theorem bucket_saves_nested {base outer : Address} {s : State}
    (entry : Discv5.Bucket.ARM64.Entry s) (n : Nat) (fit : n ≤ 5)
    (away : ∀ event ∈ Discv5.Bucket.ARM64.saveTrace s n, event.pc ≠ outer) :
    NestedRetires base outer s.sp n (Discv5.Bucket.ARM64.pushed s 1) (Discv5.Bucket.ARM64.pushed s (n+1)) := by
  induction n with
  | zero => exact .done _ (Or.inr rfl)
  | succ n ih =>
    have previous := ih (by omega) (fun event member => away event (by simp [Discv5.Bucket.ARM64.saveTrace,member]))
    have loaded := Discv5.Bucket.ARM64.caller_image_after_pushes entry
      (bytes := Discv5.Bucket.ARM64.savedBytes s (n+1)) (by rw [Discv5.Bucket.ARM64.saved_length]; omega)
    have step := bucket_single_classified (Discv5.Bucket.ARM64.save_next entry (n+1) (by omega) (by omega))
      ⟨n+2,by omega⟩ loaded rfl
    have noStop : (s.pc + BitVec.ofNat 64 (4 * (n+2))) ≠ outer := by
      have grant := away ⟨s.pc + BitVec.ofNat 64 (4 * (n+2)), none,
        some ((Discv5.Bucket.ARM64.stack s).base + BitVec.ofNat 64 (16 * (n+1)),16)⟩ (by simp [Discv5.Bucket.ARM64.saveTrace])
      exact grant
    have one := step.singleton_nested (base:=base) (outer:=outer) (anchor:=s.sp) (Or.inr rfl) (Or.inr rfl) noStop
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using previous.append one

theorem bucket_setup_nested {base outer : Address} {s : State}
    (entry : Discv5.Bucket.ARM64.Entry s)
    (away : ∀ event ∈ Discv5.Bucket.ARM64.setupTrace s, event.pc ≠ outer) :
    NestedRetires base outer s.sp 7 s (Discv5.Bucket.ARM64.pushed s 6) := by
  have first := bucket_single_classified (Discv5.Bucket.ARM64.initial_pair entry) 0 entry.callerImage (by simp)
  have loaded := Discv5.Bucket.ARM64.caller_image_after_pushes entry
    (bytes := Discv5.Bucket.ARM64.savedBytes s 1) (by simp [Discv5.Bucket.ARM64.saved_length])
  have second := bucket_single_classified (Discv5.Bucket.ARM64.assign_fp entry) 1 loaded rfl
  have noFirst : s.pc ≠ outer := away ⟨s.pc,none,some ((Discv5.Bucket.ARM64.stack s).base,16)⟩ (by simp [Discv5.Bucket.ARM64.setupTrace])
  have noSecond : s.pc + 4#64 ≠ outer := away ⟨s.pc + 4#64,none,none⟩ (by simp [Discv5.Bucket.ARM64.setupTrace])
  have a := first.singleton_nested (base:=base) (outer:=outer) (anchor:=s.sp) (Or.inl rfl) (Or.inr rfl) noFirst
  have b := second.singleton_nested (base:=base) (outer:=outer) (anchor:=s.sp) (Or.inr rfl) (Or.inr rfl) noSecond
  have c := bucket_saves_nested (base:=base) (outer:=outer) entry 5 (by decide)
    (fun event member => away event (by simp [Discv5.Bucket.ARM64.setupTrace,member]))
  exact a.append (b.append c)

theorem log_stable_retires {base child outer : Address} {s t : State}
    {events : List Discv5.LogDistance.ARM64.Access}
    (run : Discv5.LogDistance.ARM64.Retires child s events t)
    (away : ∀ event ∈ events, event.1 ≠ outer) :
    SPStableRetires base outer events.length s t := by
  induction run with
  | done => exact .done _
  | @next current next final trace i live fetched member step preserves tail ih =>
    have fetch : (program base).fetchMem current.mem current.pc = some i := by
      simpa [program,Discv5.LogDistance.ARM64.program,Program.fetchMem,Program.externAt?,
        Program.hookAtOff?,Program.ofWords] using fetched
    have noStop : current.pc ≠ outer := away (Discv5.LogDistance.ARM64.observe i current) (by simp)
    have same := Discv5.LogDistance.ARM64.Preserves.stack preserves
    have compatible : (Discv5.LogDistance.ARM64.program child).evalInst i current = (program base).evalInst i current := rfl
    rw [compatible] at step
    subst next
    exact .next i live noStop fetch same (ih (fun event member => away event (by simp [member])))

theorem SPStableRetires.nested {base stop anchor : Address} {s t : State} {n : Nat}
    (run : SPStableRetires base stop n s t) (within : NestedSP anchor s) :
    NestedRetires base stop anchor n s t := by
  induction run with
  | done => exact .done _ within
  | next i live away fetch stable tail ih =>
    exact .next i live away fetch within (ih (by simpa [NestedSP,stable] using within))

theorem bucket_invoke_nested {base outer : Address} {s : State}
    (entry : Discv5.Bucket.ARM64.Entry s) (a : s.pc+28#64 ≠ outer) (b : s.pc+32#64 ≠ outer) :
    NestedRetires base outer s.sp 2 (Discv5.Bucket.ARM64.pushed s 6) (Discv5.Bucket.ARM64.entered s) := by
  let p := Discv5.Bucket.ARM64.pushed s 6
  let q := Discv5.Bucket.ARM64.prepared s
  let v := Discv5.Bucket.ARM64.entered s
  have loaded := Discv5.Bucket.ARM64.caller_image_after_pushes entry
    (bytes := Discv5.Bucket.ARM64.savedBytes s 6) (by rw [Discv5.Bucket.ARM64.saved_length]; decide)
  have prepare : (Discv5.Bucket.ARM64.program s.pc).evalInst Discv5.Bucket.ARM64.instructions[7]! p = q := by
    change (Discv5.Bucket.ARM64.program s.pc).evalInst (.addSubImm .W64 .ADD .x0 .x0 72 false) p = q
    rw [Discv5.Bucket.ARM64.add_imm]
    rfl
  have jump : (Discv5.Bucket.ARM64.program s.pc).evalInst Discv5.Bucket.ARM64.instructions[8]! q = v := by
    change ((q.writeReg64 .lr (q.pc + 4)).setPC (q.pc + (-7712#64))) = v
    have pc : q.pc = s.pc + 32 := by
      change s.pc + 28 + 4 = _
      rw [BitVec.add_assoc]
      rfl
    rw [pc]
    rw [Discv5.Bucket.ARM64.call_target s.pc]
    change ((q.writeReg64 .lr (s.pc + 32 + 4)).setPC (Discv5.Bucket.ARM64.target s.pc)) = v
    rw [Discv5.Bucket.ARM64.call_resume]
    rfl
  have first := Discv5.Bucket.ARM64.retire_at (current:=p) entry 7 loaded entry.running rfl prepare
  have pc : q.pc = s.pc + 32 := by
    change s.pc + 28 + 4 = _
    rw [BitVec.add_assoc]
    rfl
  have second := Discv5.Bucket.ARM64.retire_at (current:=q) entry 8 loaded entry.running pc jump
  have firstClass := bucket_single_classified first 7 loaded rfl
  have secondClass := bucket_single_classified second 8 loaded pc
  have firstAway : (Discv5.Bucket.ARM64.observe p Discv5.Bucket.ARM64.instructions[7]!).pc ≠ outer := a
  have secondAway : (Discv5.Bucket.ARM64.observe q Discv5.Bucket.ARM64.instructions[8]!).pc ≠ outer := by
    simpa [Discv5.Bucket.ARM64.observe,pc] using b
  exact (firstClass.singleton_nested (base:=base) (anchor:=s.sp) (Or.inr rfl) (Or.inr rfl) firstAway).append
    (secondClass.singleton_nested (base:=base) (anchor:=s.sp) (Or.inr rfl) (Or.inr rfl) secondAway)

theorem bucket_adjust_nested {base outer : Address} {s c : State}
    (entry : Discv5.Bucket.ARM64.Entry s) (post : Discv5.Bucket.ARM64.AfterCall s c)
    (a : s.pc+36 ≠ outer) (b : s.pc+40 ≠ outer) :
    NestedRetires base outer s.sp 2 c (Discv5.Bucket.ARM64.selected c) := by
  let p := Discv5.Bucket.ARM64.lowered c
  let q := Discv5.Bucket.ARM64.selected c
  have image := Discv5.Bucket.ARM64.caller_image_after_pushes entry
    (bytes := Discv5.Bucket.ARM64.savedBytes s 6) (by rw [Discv5.Bucket.ARM64.saved_length]; decide)
  have loaded : Discv5.Bucket.ARM64.ImageLoaded s.pc c.mem := post.memory.symm ▸ image
  have pc : c.pc = s.pc + 36 := post.returned
  have ppc : p.pc = s.pc + 40 := by
    change c.pc + 4 = _
    rw [pc,BitVec.add_assoc]
    rfl
  have subtract : (Discv5.Bucket.ARM64.program s.pc).evalInst Discv5.Bucket.ARM64.instructions[9]! c = p := Discv5.Bucket.ARM64.subtract_240 s.pc c
  have select : (Discv5.Bucket.ARM64.program s.pc).evalInst Discv5.Bucket.ARM64.instructions[10]! p = q := Discv5.Bucket.ARM64.select_bucket s.pc c
  have first := Discv5.Bucket.ARM64.retire_at (current:=c) entry 9 loaded post.running pc subtract
  have second := Discv5.Bucket.ARM64.retire_at (current:=p) entry 10 loaded post.running ppc select
  have f := bucket_single_classified first 9 loaded pc
  have g := bucket_single_classified second 10 loaded ppc
  have insideC : NestedSP s.sp c := Or.inr post.stackPointer
  have insideP : NestedSP s.sp p := by simpa [p,Discv5.Bucket.ARM64.lowered,NestedSP] using insideC
  have insideQ : NestedSP s.sp q := by simpa [q,Discv5.Bucket.ARM64.selected,Discv5.Bucket.ARM64.lowered,NestedSP] using insideC
  have af : (Discv5.Bucket.ARM64.observe c Discv5.Bucket.ARM64.instructions[9]!).pc ≠ outer := by
    simpa [Discv5.Bucket.ARM64.observe,pc] using a
  have ag : (Discv5.Bucket.ARM64.observe p Discv5.Bucket.ARM64.instructions[10]!).pc ≠ outer := by
    simpa [Discv5.Bucket.ARM64.observe,ppc] using b
  exact (f.singleton_nested (base:=base) insideC insideP af).append
    (g.singleton_nested (base:=base) insideP insideQ ag)

theorem bucket_restore_pairs_nested {base outer : Address} {s c : State}
    (entry : Discv5.Bucket.ARM64.Entry s) (post : Discv5.Bucket.ARM64.AfterCall s c)
    (n : Nat) (fit : n ≤ 5) (away : ∀ j<n, s.pc + BitVec.ofNat 64 (44+4*j) ≠ outer) :
    NestedRetires base outer s.sp n
      (Discv5.Bucket.ARM64.resetPairPC s.pc (Discv5.Bucket.ARM64.selected c) 0)
      (Discv5.Bucket.ARM64.resetPairPC s.pc (Discv5.Bucket.ARM64.selected c) n) := by
  induction n with
  | zero => exact .done _ (Or.inr post.stackPointer)
  | succ n ih =>
    have previous := ih (by omega) (fun j hj => away j (by omega))
    have step := Discv5.Bucket.ARM64.classified_restore_next entry post n (by omega)
    have one := step.singleton_nested (base:=base) (outer:=outer) (anchor:=s.sp)
      (Or.inr post.stackPointer) (Or.inr post.stackPointer) (away n (by omega))
    simpa [Nat.add_comm] using previous.append one

theorem NestedRetires.toRetires {base stop anchor : Address} {s t : State} {n : Nat}
    (run : NestedRetires base stop anchor n s t) :
    RetiresUntil (program base) (fun st => st.pc = stop) n s t := by
  induction run with
  | done => exact .done _
  | next i live away fetched _ _ ih => exact .next away (.exec live fetched) ih

theorem retires_same_length {base stop : Address} {s u t : State} {n : Nat}
    (a : RetiresUntil (program base) (fun st => st.pc = stop) n s u)
    (b : RetiresUntil (program base) (fun st => st.pc = stop) n s t) : u = t := by
  induction a generalizing t with
  | done => cases b; rfl
  | @next n current next finish away step tail ih =>
    cases b with
    | @next _ _ other _ _ step' rest =>
      have eq := step_unique base step step'
      cases eq
      exact ih rest

theorem find_classified_retires {base child stop outer : Address} {s t : State}
    {events : List Discv5.NodeFind.ARM64.Access}
    (run : NodeFindClassified child stop s events t)
    (away : ∀ event ∈ events, event.pc ≠ outer) :
    RetiresUntil (program base) (fun st => st.pc = outer) events.length s t := by
  induction run with
  | done => exact .done _
  | @next current final i trace live inside fetched valid tail ih =>
    have noStop : current.pc ≠ outer := by
      have h := away (Discv5.NodeFind.ARM64.observe current i) (by simp)
      simp only [Discv5.NodeFind.ARM64.observe,Discv5.Bucket.ARM64.observe] at h
      repeat' split at h <;> simp_all
    have fetch : (program base).fetchMem current.mem current.pc = some i := by
      simpa [program,Discv5.NodeFind.ARM64.program,Program.fetchMem,Program.externAt?,
        Program.hookAtOff?,Program.ofWords] using fetched
    have equal : (Discv5.NodeFind.ARM64.program child).evalInst i current = (program base).evalInst i current := rfl
    rw [equal] at tail ih
    exact .next noStop (.exec live fetch) (ih (fun event member => away event (by simp [member])))

theorem NodeFindClassified.singleton_nested {base child stop outer anchor : Address} {s t : State} {event : Access}
    (run : NodeFindClassified child stop s [event] t) (before : NestedSP anchor s)
    (after : NestedSP anchor t) (away : event.pc ≠ outer) :
    NestedRetires base outer anchor 1 s t := by
  cases run with
  | @next current final i trace live inside fetched valid tail =>
    cases tail with
    | done =>
      have fetch : (program base).fetchMem s.mem s.pc = some i := by
        simpa [program,Discv5.NodeFind.ARM64.program,Program.fetchMem,Program.externAt?,
          Program.hookAtOff?,Program.ofWords] using fetched
      have noStop : s.pc ≠ outer := by
        have h := away
        simp only [Discv5.NodeFind.ARM64.observe,Discv5.Bucket.ARM64.observe] at h
        repeat' split at h <;> simp_all
      exact .next _ live noStop fetch before (.done _ after)

theorem NodeFindClassified.suffix_aux {base stop : Address} {s u t : State}
    {left right events : List Discv5.NodeFind.ARM64.Access}
    (head : NodeFindClassified base stop s left u)
    (whole : NodeFindClassified base stop s events t) (eq : events = left ++ right) :
    NodeFindClassified base stop u right t := by
  induction head generalizing t events with
  | done =>
    simp only [List.nil_append] at eq
    subst events
    exact whole
  | @next current middle i trace live inside fetched valid rest ih =>
    cases whole with
    | done => simp at eq
    | @next _ _ j trace' _ _ fetched' _ tail =>
      have same : i = j := Option.some.inj (fetched.symm.trans fetched')
      subst j
      have tails : trace' = trace ++ right := (List.cons.inj eq).2
      exact ih tail tails

theorem NodeFindClassified.suffix {base stop : Address} {s u t : State}
    {left right : List Discv5.NodeFind.ARM64.Access}
    (head : NodeFindClassified base stop s left u)
    (whole : NodeFindClassified base stop s (left ++ right) t) :
    NodeFindClassified base stop u right t :=
  head.suffix_aux whole rfl

theorem find_restore_nested {base outer : Address} {initial first : State}
    (entry : Discv5.NodeFind.ARM64.Entry initial)
    (cursor : Discv5.NodeFind.ARM64.Cursor initial 25 first) (n : Nat) (fit : n ≤ 5)
    (away : ∀ event ∈ Discv5.NodeFind.ARM64.restoreTrace initial n, event.pc ≠ outer) :
    NestedRetires base outer initial.sp n first
      (Discv5.NodeFind.ARM64.restoreBody initial first n) := by
  induction n with
  | zero => exact .done _ (Or.inr cursor.sp)
  | succ n ih =>
    have previous := ih (by omega) (fun event member => away event (by simp [Discv5.NodeFind.ARM64.restoreTrace,member]))
    have old := Discv5.NodeFind.ARM64.classified_popBody entry cursor n (by omega)
    have new := Discv5.NodeFind.ARM64.classified_popBody entry cursor (n+1) (by omega)
    have one := old.1.suffix new.1
    have insideA : NestedSP initial.sp (Discv5.NodeFind.ARM64.restoreBody initial first n) := Or.inr old.2.sp
    have insideB : NestedSP initial.sp (Discv5.NodeFind.ARM64.restoreBody initial first (n+1)) := Or.inr new.2.sp
    have noStop := away (Discv5.NodeFind.ARM64.restoreEvent initial n) (by simp [Discv5.NodeFind.ARM64.restoreTrace])
    have last := one.singleton_nested (base:=base) (outer:=outer) insideA insideB noStop
    simpa [Nat.add_comm] using previous.append last

theorem find_saves_nested {base outer : Address} {s : State}
    (entry : Discv5.NodeFind.ARM64.Entry s) (n : Nat) (fit : n ≤ 5)
    (away : ∀ event ∈ Discv5.Bucket.ARM64.saveTrace s n, event.pc ≠ outer) :
    NestedRetires base outer s.sp n (Discv5.Bucket.ARM64.pushed s 1) (Discv5.Bucket.ARM64.pushed s (n+1)) := by
  induction n with
  | zero => exact .done _ (Or.inr rfl)
  | succ n ih =>
    have previous := ih (by omega) (fun event member => away event (by simp [Discv5.Bucket.ARM64.saveTrace,member]))
    have loaded := Discv5.NodeFind.ARM64.caller_image_after_pushes entry
      (bytes := Discv5.Bucket.ARM64.savedBytes s (n+1)) (by rw [Discv5.Bucket.ARM64.saved_length]; omega)
    have step := find_single_classified (Discv5.NodeFind.ARM64.save_next entry (n+1) (by omega) (by omega))
      ⟨n+2,by omega⟩ loaded rfl
    have noStop : (s.pc + BitVec.ofNat 64 (4 * (n+2))) ≠ outer := by
      have grant := away ⟨s.pc + BitVec.ofNat 64 (4 * (n+2)), none,
        some ((Discv5.Bucket.ARM64.stack s).base + BitVec.ofNat 64 (16 * (n+1)),16)⟩ (by simp [Discv5.Bucket.ARM64.saveTrace])
      exact grant
    have one := step.singleton_nested (base:=base) (outer:=outer) (anchor:=s.sp) (Or.inr rfl) (Or.inr rfl) noStop
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using previous.append one

theorem find_setup_nested {base outer : Address} {s : State}
    (entry : Discv5.NodeFind.ARM64.Entry s)
    (away : ∀ event ∈ Discv5.Bucket.ARM64.setupTrace s, event.pc ≠ outer) :
    NestedRetires base outer s.sp 7 s (Discv5.Bucket.ARM64.pushed s 6) := by
  have first := find_single_classified (Discv5.NodeFind.ARM64.initial_pair entry) 0 entry.callerImage (by simp)
  have loaded := find_first_pushed_image entry
  have second := find_single_classified (Discv5.NodeFind.ARM64.assign_fp entry) 1 loaded rfl
  have noFirst : s.pc ≠ outer := away ⟨s.pc,none,some ((Discv5.Bucket.ARM64.stack s).base,16)⟩ (by simp [Discv5.Bucket.ARM64.setupTrace])
  have noSecond : s.pc + 4#64 ≠ outer := away ⟨s.pc + 4#64,none,none⟩ (by simp [Discv5.Bucket.ARM64.setupTrace])
  have a := first.singleton_nested (base:=base) (outer:=outer) (anchor:=s.sp) (Or.inl rfl) (Or.inr rfl) noFirst
  have b := second.singleton_nested (base:=base) (outer:=outer) (anchor:=s.sp) (Or.inr rfl) (Or.inr rfl) noSecond
  have c := find_saves_nested (base:=base) (outer:=outer) entry 5 (by decide)
    (fun event member => away event (by simp [Discv5.Bucket.ARM64.setupTrace,member]))
  exact a.append (b.append c)

end Discv5.NodeAdd.ARM64


namespace Discv5.NodeFind.ARM64
open Arm64 Discv5.Baseline Discv5.NodeAdd.ARM64
set_option maxRecDepth 5000
set_option linter.unusedSimpArgs false
open Discv5.Bucket.ARM64 (saveOrder savedBytes saved_length slot slot_second saved_pair loadPair load_offset load_last sp_aligned)

private theorem stack_topPair {initial s : State} (entry : Entry initial) (cursor : Cursor initial 30 s) :
    Replay initial.pc (returnPC initial) s [⟨sitePC initial.pc 30, some ((stack initial).base, 16), none⟩]
      (returnReady initial s) := by
  have aligned : s.spAligned = true := sp_aligned (by rw [cursor.sp]; exact stack_aligned entry)
  have left : s.mem.canRead s.sp 8 = true := by
    rw [cursor.mem, cursor.sp]
    have grant := saved_readable entry 6 (k := 0) (by decide)
    change (spilled initial).canRead ((stack initial).base + 0#64) 8 = true at grant
    simpa only [BitVec.add_zero] using grant
  have right : s.mem.canRead (s.sp + 8) 8 = true := by
    rw [cursor.mem, cursor.sp]
    exact saved_readable entry 6 (k := 1) (by decide)
  have effect : (program initial.pc).evalInst instructions[30]! s = returnReady initial s := by
    change (program initial.pc).evalInst (.ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 96)) s = _
    rw [eval_shared, load_last _ _ aligned left right]
    unfold loadPair
    have restoreSP : s.sp + 96#64 = initial.sp := by
      rw [cursor.sp]
      exact BitVec.sub_add_cancel _ _
    have pair := saved_pair initial 6 (by decide) (k := 0) (by decide)
    have a : (spilled initial).read64 (stack initial).base = initial.readReg64 (.gpr 29) := by
      have x := pair.1
      change (spilled initial).read64 ((stack initial).base + 0#64) = _ at x
      simpa only [BitVec.add_zero] using x
    have b : (spilled initial).read64 ((stack initial).base + 8#64) = returnPC initial := pair.2
    change (((s.writeReg64 .sp (s.sp + 96#64)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)).writeReg64 .lr
      (s.mem.read64 (s.sp + 8#64))).advancePC = _
    rw [restoreSP, cursor.mem, cursor.sp, a, b]
    change _ = _
    have pc := site_add initial.pc 30 31 4#64 rfl
    unfold returnReady
    exact congrArg (fun x : Address => (((s.writeReg64 .sp initial.sp).writeReg64 (.gpr 29)
      (initial.readReg64 (.gpr 29))).writeReg64 .lr (returnPC initial)).setPC x) (cursor.pc.symm ▸ pc)
  have obs : observe s instructions[30]! = ⟨sitePC initial.pc 30, some ((stack initial).base, 16), none⟩ := by
    change (⟨s.pc, some (s.sp, 16), none⟩ : Access) = _
    rw [cursor.pc, cursor.sp]
  exact cursor.instruction entry effect obs


open Discv5.Model.NodeCount.ARM64 (writeAt write_same write_other)
open Discv5.Bucket.ARM64 (pushed setupTrace)

theorem prepare_nested {base outer : Address} {s : State} (entry : Entry s)
    (away : ∀ event ∈ prepareTrace s, event.pc ≠ outer) :
    ∃ t, NestedRetires base outer s.sp (prepareTrace s).length s t ∧ LoopState s t 12 0 slotCount := by
  let first := Discv5.Bucket.ARM64.pushed s 6
  have firstCursor : Cursor s 7 first := by
    have stackBase : (Discv5.Bucket.ARM64.stack s).base = (stack s).base := rfl
    have memory : first.mem = s.mem.writeBytes (Discv5.Bucket.ARM64.stack s).base
        (Discv5.Bucket.ARM64.savedBytes s 6) := rfl
    have sp : first.sp = (Discv5.Bucket.ARM64.stack s).base := rfl
    have pc : first.pc = sitePC s.pc 7 := rfl
    rw [stackBase] at memory sp
    have running : first.status = .Running := by
      change s.status = .Running
      exact entry.running
    have stored : first.mem = spilled s := by
      unfold spilled
      exact memory
    refine ⟨pc, running, stored, sp, ?_⟩
    refine ⟨?_, ?_⟩
    · unfold first Discv5.Bucket.ARM64.pushed ambient
      rfl
    · intro r keep
      have avoid (h : r = 29#5) : False := by
        subst r
        contradiction
      by_cases zr : r = 31#5
      · subst r
        rfl
      · have neqZero : (r == 31#5) = false := beq_eq_false_iff_ne.mpr zr
        simp only [first, Discv5.Bucket.ARM64.pushed, State.readReg64, State.setPC, State.setMem, State.writeReg64,
          RegFile.read, RegFile.write, neqZero, Bool.false_eq_true, if_false]
        simp
        intro bad
        exact (avoid bad).elim
  let t8 := writeAt first 28 (first.readReg64 .x0) (sitePC s.pc 8)
  let t9 := writeAt t8 19 (t8.readReg64 .x1) (sitePC s.pc 9)
  have move8 := firstCursor.moveAt (j := 8) entry 28 0 (by decide) (by decide) rfl rfl
  have c8 : Cursor s 8 t8 := move8.2
  have move9 := c8.moveAt (j := 9) entry 19 1 (by decide) (by decide) rfl rfl
  have c9 : Cursor s 9 t9 := move9.2
  have contextAddress : t9.readReg64 (.gpr 28) + 8#64 = context s := by
    unfold t9
    rw [write_other _ _ _ _ _ (by decide)]
    unfold t8
    rw [write_same _ _ _ _ (by decide)]
    rfl
  have readable : t9.mem.canRead (context s) 8 = true := by
    rw [c9.mem]
    exact (context_spill entry).1
  let t10 := writeAt t9 9 (t9.mem.read64 (context s)) (sitePC s.pc 10)
  have load := c9.loadWordAt (j := 10) entry 9 28 8 (context s) (by decide) (by decide) contextAddress readable rfl rfl
  have c10 : Cursor s 10 t10 := load.2
  have stateWord : t10.readReg64 (.gpr 9) = s.mem.read64 (context s) := by
    unfold t10
    rw [write_same _ _ _ _ (by decide), c9.mem]
    exact (context_spill entry).2
  let t11 := writeAt t10 20 (t10.readReg64 (.gpr 9) + 2096#64) (sitePC s.pc 11)
  have addition := c10.addAt (j := 11) entry 20 9 2096 (by decide) (by decide) rfl rfl
  let t12 := writeAt t11 21 442 (sitePC s.pc 12)
  have remaining := addition.2.constantAt (j := 12) entry 21 442 (by decide) (by decide) rfl rfl
  have setupAway : ∀ event ∈ setupTrace s, event.pc ≠ outer := by
    intro event member
    exact away event (by simp [prepareTrace,member])
  have setup := find_setup_nested (base:=base) (outer:=outer) entry setupAway
  have a7 := away (event s.pc 7) (by simp [prepareTrace])
  have a8 := away (event s.pc 8) (by simp [prepareTrace])
  have a9 := away ⟨sitePC s.pc 9,some (context s,8),none⟩ (by simp [prepareTrace])
  have a10 := away (event s.pc 10) (by simp [prepareTrace])
  have a11 := away (event s.pc 11) (by simp [prepareTrace])
  have r7 := (cursor_classify entry firstCursor move8.1).singleton_nested
    (base:=base) (outer:=outer) (anchor:=s.sp) (Or.inr firstCursor.sp) (Or.inr c8.sp) a7
  have r8 := (cursor_classify entry c8 move9.1).singleton_nested
    (base:=base) (outer:=outer) (anchor:=s.sp) (Or.inr c8.sp) (Or.inr c9.sp) a8
  have r9 := (cursor_classify entry c9 load.1).singleton_nested
    (base:=base) (outer:=outer) (anchor:=s.sp) (Or.inr c9.sp) (Or.inr c10.sp) a9
  have r10 := (cursor_classify entry c10 addition.1).singleton_nested
    (base:=base) (outer:=outer) (anchor:=s.sp) (Or.inr c10.sp) (Or.inr addition.2.sp) a10
  have r11 := (cursor_classify entry addition.2 remaining.1).singleton_nested
    (base:=base) (outer:=outer) (anchor:=s.sp) (Or.inr addition.2.sp) (Or.inr remaining.2.sp) a11
  have combined := setup.append (r7.append (r8.append (r9.append (r10.append r11))))
  refine ⟨t12, ?_, remaining.2, rfl, ?_, rfl⟩
  · simpa [prepareTrace,setupTrace,Discv5.Bucket.ARM64.saveTrace] using combined
  · change t11.readReg64 (.gpr 20) = table s + 0#64
    rw [write_same _ _ _ _ (by decide), stateWord, BitVec.add_zero]
    rfl

private theorem sub_exact (a b : Address) :
    (AddWithCarry64 a (~~~b) true).1 = a - b := by
  change (1#65 + ((~~~b).zeroExtend 65 + a.zeroExtend 65)).truncate 64 = a - b
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.truncate, BitVec.zeroExtend,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_not]
  have aBound := a.isLt
  have bBound := b.isLt
  omega

private def decrementState (base : Address) (s : State) : State :=
  let counter := s.readReg64 (.gpr 21)
  (writeAt s 21 (counter - 1#64) (sitePC base 23)).setPState (AddWithCarry64 counter (~~~1#64) true).2

private theorem decrementAt {initial s : State} (entry : Entry initial) (cursor : Cursor initial 22 s) :
    Replay initial.pc (returnPC initial) s [event initial.pc 22] (decrementState initial.pc s) ∧
      Cursor initial 23 (decrementState initial.pc s) := by
  have effect : (program initial.pc).evalInst instructions[22]! s = decrementState initial.pc s := by
    change ((s.writeReg64 (.gpr 21) (AddWithCarry64 (s.readReg64 (.gpr 21)) (~~~1#64) true).1).setPState
      (AddWithCarry64 (s.readReg64 (.gpr 21)) (~~~1#64) true).2).advancePC = _
    rw [sub_exact]
    change ((s.writeReg64 (.gpr 21) (s.readReg64 (.gpr 21) - 1#64)).setPState _).setPC (s.pc + 4#64) = _
    rw [cursor.pc, site_add _ 22 23 4#64 rfl]
    rfl
  have observe_pc : observe s instructions[22]! = event initial.pc 22 :=
    congrArg (fun pc => (⟨pc, none, none⟩ : Access)) cursor.pc
  have writeFrame := core_write s 21 (s.readReg64 (.gpr 21) - 1#64) (sitePC initial.pc 23) (by decide)
  refine ⟨cursor.instruction entry effect observe_pc, rfl, cursor.live, cursor.mem, cursor.sp,
    cursor.frame.trans ?_⟩
  exact ⟨writeFrame.ambient, writeFrame.registers⟩

private theorem shift_slot (base : Address) (index : Nat) :
    slotAddress base index + 448#64 = slotAddress base (index + 1) := by
  unfold slotAddress slotSize
  rw [BitVec.add_assoc, show 448#64 = BitVec.ofNat 64 448 from rfl, ← BitVec.ofNat_add,
    Nat.add_mul]

private theorem decrement_value (remaining : Nat) :
    BitVec.ofNat 64 (remaining + 1) - 1#64 = BitVec.ofNat 64 remaining := by
  rw [BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

theorem advance_nested {base outer : Address} {initial s : State} (entry : Entry initial) {index remaining : Nat}
    (bound : index + (remaining + 1) ≤ slotCount) (ready : LoopState initial s 21 index (remaining + 1))
    (away : ∀ e ∈ [event initial.pc 21, event initial.pc 22, event initial.pc 23], e.pc ≠ outer) :
    ∃ t, NestedRetires base outer initial.sp 3 s t ∧
      LoopState initial t (if remaining = 0 then 24 else 12) (index + 1) remaining := by
  obtain ⟨h21, c22⟩ := ready.cursor.addAt (j := 22) entry 20 20 448 (by decide) (by decide) rfl rfl
  obtain ⟨h22, c23⟩ := decrementAt entry c22
  have h21 := cursor_classify entry ready.cursor h21
  have h22 := cursor_classify entry c22 h22
  have a21 := away (event initial.pc 21) (by simp)
  have a22 := away (event initial.pc 22) (by simp)
  have a23 := away (event initial.pc 23) (by simp)
  have r21 := h21.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
    (Or.inr ready.cursor.sp) (Or.inr c22.sp) a21
  have r22 := h22.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
    (Or.inr c22.sp) (Or.inr c23.sp) a22
  let added := writeAt s 20 (s.readReg64 (.gpr 20) + 448#64) (sitePC initial.pc 22)
  let dropped := decrementState initial.pc added
  have stored : dropped.readReg64 (.gpr 21) = BitVec.ofNat 64 remaining := by
    change (writeAt added 21 (added.readReg64 (.gpr 21) - 1#64) (sitePC initial.pc 23)).readReg64 (.gpr 21) = _
    rw [write_same _ _ _ _ (by decide)]
    change s.readReg64 (.gpr 21) - 1#64 = _
    rw [ready.count, decrement_value]
  have moved : dropped.readReg64 (.gpr 20) = slotAddress (table initial) (index + 1) := by
    change s.readReg64 (.gpr 20) + 448#64 = _
    rw [ready.slot, shift_slot]
  have zeroFlag : dropped.pstate.z = (BitVec.ofNat 64 (remaining + 1) == 1#64) := by
    change (AddWithCarry64 (s.readReg64 (.gpr 21)) (~~~1#64) true).2.z = _
    rw [Discv5.IPLAN.ARM64.cmp64_eq, ready.count]
  by_cases last : remaining = 0
  · have branch : (!dropped.pstate.z) = false := by rw [zeroFlag, last]; rfl
    obtain ⟨h23, c24⟩ := c23.neAt (j := 24) entry (-44#64) false rfl branch rfl
    have h23 := cursor_classify entry c23 h23
    have r23 := h23.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
      (Or.inr c23.sp) (Or.inr c24.sp) a23
    exact ⟨_, r21.append (r22.append r23), by
      rw [if_pos last]
      exact ⟨c24, ready.needle, moved, stored⟩⟩
  · have diff (eq : BitVec.ofNat 64 (remaining + 1) = 1#64) : False := by
      have h := congrArg BitVec.toNat eq
      have small : remaining + 1 < 2^64 := by unfold slotCount at bound; omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at h
      change remaining + 1 = 1 at h
      exact last (by omega)
    have branch : (!dropped.pstate.z) = true := by
      rw [zeroFlag, beq_eq_false_iff_ne.mpr diff]
      rfl
    obtain ⟨h23, c12⟩ := c23.neAt (j := 12) entry (-44#64) true rfl branch rfl
    have h23 := cursor_classify entry c23 h23
    have r23 := h23.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
      (Or.inr c23.sp) (Or.inr c12.sp) a23
    exact ⟨_, r21.append (r22.append r23), by
      rw [if_neg last]
      exact ⟨c12, ready.needle, moved, stored⟩⟩


private theorem equal_frame {s t : State} (kept : Discv5.Model.ByteEqual.ARM64.Preserves s t) :
    CoreFrame s t := by
  have ambientEq := congrArg ARM64.ambient kept.ambientEq
  refine ⟨ambientEq, ?_⟩
  intro i preserved
  have allowed (r : BitVec 5) (h : clobbered r = true) : i ≠ r := by
    intro same
    subst i
    rw [h] at preserved
    contradiction
  by_cases zero : i = 31#5
  · subst i
    rfl
  · simpa only [State.readReg64, show (i == 31#5) = false from beq_eq_false_iff_ne.mpr zero,
      Bool.false_eq_true, if_false] using kept.registers i
      (allowed 0 rfl) (allowed 1 rfl) (allowed 2 rfl) (allowed 3 rfl) (allowed 4 rfl) (allowed 5 rfl)

private theorem equal_read {s t : State} (kept : Discv5.Model.ByteEqual.ARM64.Preserves s t)
    (i : BitVec 5) (lo : 5 < i.toNat) (valid : i ≠ 31#5) :
    t.readReg64 (.gpr i) = s.readReg64 (.gpr i) := by
  have neq (j : BitVec 5) (small : j.toNat ≤ 5) : i ≠ j := by
    intro eq
    rw [eq] at lo
    omega
  simpa only [State.readReg64, show (i == 31#5) = false from beq_eq_false_iff_ne.mpr valid,
    Bool.false_eq_true, if_false] using kept.registers i
    (neq 0 (by decide)) (neq 1 (by decide)) (neq 2 (by decide))
    (neq 3 (by decide)) (neq 4 (by decide)) (neq 5 (by decide))

private theorem slot_identifier_valid {initial : State} (entry : Entry initial) {index : Nat}
    (listed : index < slotCount) : (Region.mk (slotAddress (table initial) index + 0#64) 32).Valid := by
  have extent := table_valid entry
  change (table initial).toNat + slotCount * slotSize ≤ 2^64 at extent
  unfold slotCount at extent listed
  unfold slotSize at extent
  have inside : index * 448 < 2^64 := by omega
  have slotNat : (slotAddress (table initial) index).toNat = (table initial).toNat + index * 448 := by
    unfold slotAddress slotSize
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt inside, Nat.mod_eq_of_lt (by omega)]
  change (slotAddress (table initial) index + 0#64).toNat + 32 ≤ 2^64
  rw [BitVec.toNat_add, slotNat]
  change ((table initial).toNat + index * 448 + 0) % 2^64 + 32 ≤ 2^64
  rw [Nat.mod_eq_of_lt (by omega)]
  omega


theorem compare_nested {base outer : Address} {initial s : State} (callee : CheckedCompare) (entry : Entry initial) (cursor : Cursor initial 17 s)
    (index : Nat) (listed : index < slotCount)
    (active : occupied initial.mem (slotAddress (table initial) index) = true)
    (left : s.readReg64 .x0 = slotAddress (table initial) index + 0#64)
    (right : s.readReg64 .x1 = needle initial)
    (length : s.readReg64 .x2 = 32#64)
    (away : ∀ e ∈ (⟨sitePC initial.pc 17, none, none⟩ ::
        compareEvents initial.pc (slotAddress (table initial) index + 0#64) (needle initial)), e.pc ≠ outer) :
    ∃ t, NestedRetires base outer initial.sp
      (1 + (compareEvents initial.pc (slotAddress (table initial) index + 0#64) (needle initial)).length) s t ∧
      Cursor initial 18 t ∧
      t.readReg64 .x0 = Discv5.Reference.byteEqual (slotData initial index).identifier (request initial) 32 ∧
      ∀ i : BitVec 5, 5 < i.toNat → i ≠ 30#5 → t.readReg64 (.gpr i) = s.readReg64 (.gpr i) := by
  let entered := writeAt s 30 (resume initial.pc) (target initial.pc)
  have branch : (program initial.pc).evalInst instructions[17]! s = entered := by
    change ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-7876#64))) = _
    rw [cursor.pc, branch_target, branch_resume]
    rfl
  have head := cursor.instruction entry branch
    (show observe s instructions[17]! = ⟨sitePC initial.pc 17, none, none⟩ from
      congrArg (fun p => (⟨p, none, none⟩ : Access)) cursor.pc)
  have eleft : entered.regs.read 0#5 = slotAddress (table initial) index + 0#64 :=
    (write_other s 30 0 _ _ (by decide)).trans left
  have eright : entered.regs.read 1#5 = needle initial :=
    (write_other s 30 1 _ _ (by decide)).trans right
  have esize : entered.regs.read 2#5 = 32#64 :=
    (write_other s 30 2 _ _ (by decide)).trans length
  have emem : entered.mem = spilled initial := cursor.mem
  have image : Discv5.Model.ByteEqual.ARM64.ImageLoaded entered.pc entered.mem := by
    change Discv5.Model.ByteEqual.ARM64.ImageLoaded (target initial.pc) entered.mem
    rw [emem]
    exact callee_image_after_pushes entry (by rw [saved_length]; decide)
  have aRead : Discv5.Model.ByteEqual.ARM64.readable entered.mem (entered.regs.read 0#5)
      (entered.regs.read 2#5).toNat := by
    rw [esize, eleft, emem]
    exact fun i hi => (identifier_spill entry listed active i hi).1
  have bRead : Discv5.Model.ByteEqual.ARM64.readable entered.mem (entered.regs.read 1#5)
      (entered.regs.read 2#5).toNat := by
    rw [esize, eright, emem]
    exact fun i hi => (needle_spill entry i hi).1
  have savedLink : entered.regs.read 30#5 = resume initial.pc := write_same s 30 _ _ (by decide)
  have returnSite : resume initial.pc = sitePC initial.pc 18 := rfl
  have callerImage : ImageLoaded initial.pc entered.mem := by
    rw [emem]
    exact caller_image_after_pushes entry (by rw [saved_length]; decide)
  have outside (i : Fin 11) : entered.regs.read 30#5 ≠ entered.pc + BitVec.ofNat 64 (4 * i.val) := by
    intro eq
    have caller : (callerCode initial).Contains (resume initial.pc) :=
      Discv5.Bucket.ARM64.offset_in entry.callerValid (by decide : 72 < 128)
    have calleePC : (calleeCode initial).Contains (entered.pc + BitVec.ofNat 64 (4 * i.val)) :=
      Discv5.Bucket.ARM64.offset_in entry.calleeValid (by change 4 * i.val < 44; have := i.isLt; omega)
    exact entry.separateCode _ calleePC ((savedLink.symm.trans eq) ▸ caller)
  have checkedEntry : Discv5.Requirements.ByteEqual.ARM64.Entry entered := by
    refine ⟨image, entry.calleeValid, cursor.live, ?_, ?_, aRead, bRead, ?_, ?_, ?_, outside⟩
    · unfold Discv5.Requirements.ByteEqual.ARM64.leftExtent Discv5.Requirements.ByteEqual.ARM64.left
        Discv5.Requirements.ByteEqual.ARM64.count
      rw [eleft, esize]
      exact slot_identifier_valid entry listed
    · unfold Discv5.Requirements.ByteEqual.ARM64.rightExtent Discv5.Requirements.ByteEqual.ARM64.right
        Discv5.Requirements.ByteEqual.ARM64.count
      rw [eright, esize]
      exact entry.needleValid
    · change s.sp.toNat % 16 = 0
      rw [cursor.sp]
      exact stack_aligned entry
    · unfold Discv5.Requirements.ByteEqual.ARM64.returnPC
      rw [savedLink, returnSite]
      exact (callerImage 18).1
    · unfold Discv5.Requirements.ByteEqual.ARM64.returnPC
      rw [savedLink, returnSite]
      exact (callerImage 18).2.1
  obtain ⟨exec, _, returned, _⟩ :=
    Discv5.Model.ByteEqual.ARM64.replay entered image cursor.live aRead bRead
  let t := Discv5.Model.ByteEqual.ARM64.executeCall entered
  have checkedCompletion : Discv5.Requirements.ByteEqual.ARM64.Completed entered t
      (Discv5.Model.ByteEqual.ARM64.callTrace entered.pc (entered.regs.read 0#5)
        (entered.regs.read 1#5) (entered.regs.read 2#5).toNat) :=
    ⟨exec, returned⟩
  have value := callee.reference entered t _ checkedEntry checkedCompletion
  change t.regs.read 0#5 = Discv5.Requirements.ByteEqual.ARM64.referenceResult entered at value
  unfold Discv5.Requirements.ByteEqual.ARM64.referenceResult Discv5.Requirements.ByteEqual.ARM64.left
    Discv5.Requirements.ByteEqual.ARM64.right Discv5.Requirements.ByteEqual.ARM64.count at value
  obtain ⟨returnVerified, kept, _⟩ := callee.abi entered t _ checkedEntry checkedCompletion
  refine ⟨t, ?_, ?_, ?_, ?_⟩
  · have a17 : sitePC initial.pc 17 ≠ outer := away ⟨sitePC initial.pc 17, none, none⟩ (by simp)
    have headRun := (cursor_classify entry cursor head).singleton_nested
      (base:=base) (outer:=outer) (anchor:=initial.sp) (Or.inr cursor.sp) (Or.inr cursor.sp) a17
    have calleeAway : ∀ e ∈ Discv5.Model.ByteEqual.ARM64.callTrace entered.pc
        (entered.regs.read 0#5) (entered.regs.read 1#5) (entered.regs.read 2#5).toNat, e.1 ≠ outer := by
      intro e member
      have image : (⟨e.1, e.2.map (fun a => (a, 1)), none⟩ : Access) ∈
          compareEvents initial.pc (slotAddress (table initial) index + 0#64) (needle initial) := by
        unfold compareEvents
        apply List.mem_map.mpr
        refine ⟨e, ?_, rfl⟩
        simpa [eleft, eright, esize] using member
      exact away ⟨e.1, e.2.map (fun a => (a, 1)), none⟩ (List.mem_cons_of_mem _ image)
    have native := (equal_stable_retires (base:=base) exec calleeAway).nested
      (anchor:=initial.sp) (Or.inr cursor.sp)
    have count : (Discv5.Model.ByteEqual.ARM64.callTrace entered.pc
        (entered.regs.read 0#5) (entered.regs.read 1#5) (entered.regs.read 2#5).toNat).length =
        (compareEvents initial.pc (slotAddress (table initial) index + 0#64) (needle initial)).length := by
      simp [compareEvents, eleft, eright, esize, show entered.pc = target initial.pc from rfl]
    rw [count] at native
    exact headRun.append native
  · change t.pc = entered.regs.read 30#5 at returnVerified
    rw [savedLink] at returnVerified
    exact ⟨returnVerified, kept.status.trans cursor.live, kept.memory.trans emem, kept.stack.trans cursor.sp,
      cursor.frame.trans ((core_write s 30 _ _ (by decide)).trans (equal_frame kept))⟩
  · rw [eleft, eright, esize, emem] at value
    refine value.trans ?_
    unfold Discv5.Reference.byteEqual
    congr 1
    simp only [List.all_eq_true, List.mem_range, show (32#64).toNat = 32 from rfl, beq_iff_eq]
    apply propext
    apply forall_congr'
    intro i
    apply imp_congr_right
    intro hi
    have a := (identifier_spill entry listed active i hi).2
    have b := (needle_spill entry i hi).2
    rw [show (spilled initial).read8 (slotAddress (table initial) index + 0#64 + BitVec.ofNat 64 i) =
      (slotData initial index).identifier i from a]
    rw [show (spilled initial).read8 (needle initial + BitVec.ofNat 64 i) = request initial i from b]
  · intro i lo valid
    by_cases zr : i = 31#5
    · subst i
      rfl
    · exact (equal_read kept i lo zr).trans (write_other s 30 i _ _ valid)


private theorem match_active (s : State) (i : Nat)
    (active : occupied s.mem (slotAddress (table s) i) = true) :
    qualifies (request s) (slotData s i) =
      (Discv5.Reference.byteEqual (slotData s i).identifier (request s) 32 == 1#64) := by
  change (occupied s.mem (slotAddress (table s) i) &&
      (Discv5.Reference.byteEqual (slotData s i).identifier (request s) 32 == 1#64)) = _
  rw [active]
  rfl

private theorem equal_or_zero (a b : Nat → BitVec 8) (n : Nat) :
    (Discv5.Reference.byteEqual a b n == 0#64) = !(Discv5.Reference.byteEqual a b n == 1#64) := by
  unfold Discv5.Reference.byteEqual
  split <;> rfl

theorem probe_nested {base outer : Address} {initial first : State} (callee : CheckedCompare) (entry : Entry initial) {index count : Nat}
    (listed : index < slotCount) (ready : LoopState initial first 12 index count)
    (away : ∀ e ∈ (probeTrace initial index ++
        if qualifies (request initial) (slotData initial index) then [event initial.pc 19, event initial.pc 20] else []), e.pc ≠ outer) :
    ∃ t, NestedRetires base outer initial.sp
      (probeTrace initial index ++
        if qualifies (request initial) (slotData initial index) then [event initial.pc 19, event initial.pc 20] else []).length first t ∧
      (if qualifies (request initial) (slotData initial index) then
        Cursor initial 25 t ∧ t.readReg64 .x0 = slotAddress (table initial) index
       else LoopState initial t 21 index count) := by
  let p := slotAddress (table initial) index
  let marker := initial.mem.read8 (p + 104#64)
  have readable : first.mem.canRead (p + 104#64) 1 = true := by
    rw [ready.cursor.mem]
    exact (marker_spill entry listed).1
  have address : first.readReg64 (.gpr 20) + 104#64 = p + 104#64 := by rw [ready.slot]
  obtain ⟨h12, c13⟩ := ready.cursor.loadByteAt (j := 13) entry 9 20 104 (p + 104#64)
    (by decide) (by decide) address readable rfl rfl
  have h12 := cursor_classify entry ready.cursor h12
  have a12 := away ⟨sitePC initial.pc 12, some (p + 104#64,1), none⟩ (by simp [probeTrace,p])
  have r12 := h12.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
    (Or.inr ready.cursor.sp) (Or.inr c13.sp) a12
  let tested := writeAt first 9 ((first.mem.read8 (p + 104#64)).zeroExtend 64) (sitePC initial.pc 13)
  have markerTest : tested.readReg .W32 (.gpr 9) = marker.zeroExtend 64 := by
    have reg := write_same first 9 ((first.mem.read8 (p + 104#64)).zeroExtend 64) (sitePC initial.pc 13) (by decide)
    change ((tested.readReg64 (.gpr 9)).truncate 32).zeroExtend 64 = _
    have same : (spilled initial).read8 (p + 104#64) = marker := (marker_spill entry listed).2
    rw [reg, ready.cursor.mem, same]
    simp [marker]
  by_cases free : marker = 0#8
  · have test : (tested.readReg .W32 (.gpr 9) == 0#64) = true := by rw [markerTest, free]; rfl
    obtain ⟨h13, c21⟩ := c13.cbzAt (j := 21) entry .W32 9 32 true rfl test rfl
    have h13 := cursor_classify entry c13 h13
    have a13 := away (event initial.pc 13) (by simp [probeTrace,p])
    have r13 := h13.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
      (Or.inr c13.sp) (Or.inr c21.sp) a13
    have inactive : occupied initial.mem p = false := by
      change (marker != 0#8) = false
      simp [free]
    have reject : qualifies (request initial) (slotData initial index) = false := by
      change (occupied initial.mem p && _) = false
      rw [inactive]
      rfl
    refine ⟨tested.setPC (sitePC initial.pc 21), ?_, ?_⟩
    · have path := r12.append r13
      simpa [probeTrace, p, inactive, reject, event] using path
    · rw [reject]
      exact ⟨c21, ready.needle, ready.slot, ready.count⟩
  · have test : (tested.readReg .W32 (.gpr 9) == 0#64) = false := by
      rw [markerTest]
      apply beq_eq_false_iff_ne.mpr
      intro hz
      exact free (by simpa using congrArg (BitVec.setWidth 8) hz)
    obtain ⟨h13, c14⟩ := c13.cbzAt (j := 14) entry .W32 9 32 false rfl test rfl
    have h13 := cursor_classify entry c13 h13
    have a13 := away (event initial.pc 13) (by simp [probeTrace,p])
    have r13 := h13.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
      (Or.inr c13.sp) (Or.inr c14.sp) a13
    have active : occupied initial.mem p = true := by
      change (marker != 0#8) = true
      simp [free]
    obtain ⟨h14, c15⟩ := c14.moveAt (j := 15) entry 0 20 (by decide) (by decide) rfl rfl
    have h14 := cursor_classify entry c14 h14
    have a14 := away (event initial.pc 14) (by simp [probeTrace,p,active])
    have r14 := h14.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
      (Or.inr c14.sp) (Or.inr c15.sp) a14
    obtain ⟨h15, c16⟩ := c15.moveAt (j := 16) entry 1 19 (by decide) (by decide) rfl rfl
    have h15 := cursor_classify entry c15 h15
    have a15 := away (event initial.pc 15) (by simp [probeTrace,p,active])
    have r15 := h15.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
      (Or.inr c15.sp) (Or.inr c16.sp) a15
    obtain ⟨h16, c17⟩ := c16.constantAt (j := 17) entry 2 32 (by decide) (by decide) rfl rfl
    have h16 := cursor_classify entry c16 h16
    have a16 := away (event initial.pc 16) (by simp [probeTrace,p,active])
    have r16 := h16.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
      (Or.inr c16.sp) (Or.inr c17.sp) a16
    have compareAway : ∀ e ∈ (⟨sitePC initial.pc 17,none,none⟩ ::
        compareEvents initial.pc (slotAddress (table initial) index + 0#64) (needle initial)), e.pc ≠ outer := by
      intro e member
      apply away e
      apply List.mem_append_left
      simp only [List.mem_cons] at member
      rcases member with same | member
      · subst e
        simp [probeTrace,p,active,event]
      · simp only [BitVec.add_zero] at member
        simp [probeTrace,p,active,member]
    obtain ⟨u, callee, c18, result, same⟩ :=
      compare_nested (base:=base) callee entry c17 index listed active
        (by change first.readReg64 (.gpr 20) = p + 0#64; rw [BitVec.add_zero]; exact ready.slot) ready.needle rfl compareAway
    have identifier : u.readReg64 (.gpr 19) = needle initial :=
      (same 19 (by decide) (by decide)).trans ready.needle
    have slot : u.readReg64 (.gpr 20) = p :=
      (same 20 (by decide) (by decide)).trans ready.slot
    have remains : u.readReg64 (.gpr 21) = BitVec.ofNat 64 count :=
      (same 21 (by decide) (by decide)).trans ready.count
    have probeResult : (u.readReg .W64 .x0 == 0#64) =
        !(qualifies (request initial) (slotData initial index)) := by
      change (u.readReg64 .x0 == 0#64) = _
      rw [result, match_active initial index active, equal_or_zero]
    have prefixRun := (((r12.append r13).append r14).append r15).append (r16.append callee)
    cases q : qualifies (request initial) (slotData initial index)
    · obtain ⟨h18, c21⟩ := c18.cbzAt (j := 21) entry .W64 0 12 true rfl
        (probeResult.trans (congrArg Bool.not q)) rfl
      have h18 := cursor_classify entry c18 h18
      have a18 := away (event initial.pc 18) (by simp [probeTrace,p,active])
      have r18 := h18.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
        (Or.inr c18.sp) (Or.inr c21.sp) a18
      refine ⟨u.setPC (sitePC initial.pc 21), ?_, ?_⟩
      · simpa [probeTrace, p, active, q, event, List.append_assoc] using prefixRun.append r18
      · simp only [Bool.false_eq_true, if_false]
        exact ⟨c21, identifier, slot, remains⟩
    · obtain ⟨h18, c19⟩ := c18.cbzAt (j := 19) entry .W64 0 12 false rfl
        (probeResult.trans (congrArg Bool.not q)) rfl
      have h18 := cursor_classify entry c18 h18
      have a18 := away (event initial.pc 18) (by simp [probeTrace,p,active])
      have r18 := h18.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
        (Or.inr c18.sp) (Or.inr c19.sp) a18
      obtain ⟨h19, c20⟩ := c19.moveAt (j := 20) entry 0 20 (by decide) (by decide) rfl rfl
      have h19 := cursor_classify entry c19 h19
      have a19 := away (event initial.pc 19) (by simp [probeTrace,p,active,q])
      have r19 := h19.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
        (Or.inr c19.sp) (Or.inr c20.sp) a19
      obtain ⟨h20, c25⟩ := c20.jumpAt (j := 25) entry 20 rfl rfl
      have h20 := cursor_classify entry c20 h20
      have a20 := away (event initial.pc 20) (by simp [probeTrace,p,active,q])
      have r20 := h20.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
        (Or.inr c20.sp) (Or.inr c25.sp) a20
      let selected := writeAt (u.setPC (sitePC initial.pc 19)) 0
        ((u.setPC (sitePC initial.pc 19)).readReg64 (.gpr 20)) (sitePC initial.pc 20)
      refine ⟨selected.setPC (sitePC initial.pc 25), ?_, ?_⟩
      · simpa [probeTrace, p, active, q, event, List.append_assoc] using
          prefixRun.append ((r18.append r19).append r20)
      · simp only [if_pos rfl]
        have selectedEq : (u.setPC (sitePC initial.pc 19)).readReg64 (.gpr 20) = p := slot
        refine ⟨?_, ?_⟩
        · exact c25
        · change selected.readReg64 .x0 = p
          exact (write_same (u.setPC (sitePC initial.pc 19)) 0 _ _ (by decide)).trans selectedEq


theorem scan_nested {base outer : Address} {initial : State} (callee : CheckedCompare) (entry : Entry initial) :
    ∀ remaining index s, index + (remaining + 1) ≤ slotCount →
    LoopState initial s 12 index (remaining + 1) →
    (∀ e ∈ scanTrace initial index (remaining + 1), e.pc ≠ outer) →
    ∃ t, NestedRetires base outer initial.sp (scanTrace initial index (remaining + 1)).length s t ∧
      Cursor initial 25 t ∧
      t.readReg64 .x0 = addressResult initial (search (slotData initial) (request initial) index (remaining + 1)) := by
  intro remaining
  induction remaining with
  | zero =>
    intro index s bound ready away
    have probeAway : ∀ e ∈ (probeTrace initial index ++
        if qualifies (request initial) (slotData initial index) then [event initial.pc 19,event initial.pc 20] else []), e.pc ≠ outer := by
      intro e member
      apply away e
      cases q : qualifies (request initial) (slotData initial index) <;> simp [scanTrace,q] at member ⊢
      all_goals first | exact member | exact Or.inl member
    obtain ⟨mid, first, result⟩ := probe_nested (base:=base) callee entry (show index < slotCount by omega) ready probeAway
    cases q : qualifies (request initial) (slotData initial index)
    · simp only [q, if_pos rfl, Bool.false_eq_true, if_false] at result
      have advanceAway : ∀ e ∈ [event initial.pc 21,event initial.pc 22,event initial.pc 23], e.pc ≠ outer := by
        intro e member
        apply away e
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with h | h | h <;> subst e <;> simp [scanTrace,q]
      obtain ⟨after, advance, next⟩ := advance_nested (base:=base) entry bound result advanceAway
      obtain ⟨last, exit⟩ := next.cursor.constantAt (j := 25) entry 0 0 (by decide) (by decide) rfl rfl
      have last := cursor_classify entry next.cursor last
      have lastAway : (event initial.pc 24).pc ≠ outer := away (event initial.pc 24) (by simp [scanTrace,q])
      have lastRun := last.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
        (Or.inr next.cursor.sp) (Or.inr exit.sp) lastAway
      refine ⟨_, ?_, exit, ?_⟩
      · have path := first.append (advance.append lastRun)
        simpa [scanTrace,q,List.length_append,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using path
      · simp [search,q,addressResult,writeAt]
        rfl
    · simp only [q, if_pos rfl, Bool.false_eq_true, if_false] at result
      refine ⟨mid, ?_, result.1, ?_⟩
      · simpa [scanTrace,q] using first
      · simpa [search,q,addressResult] using result.2
  | succ remaining ih =>
    intro index s bound ready away
    have probeAway : ∀ e ∈ (probeTrace initial index ++
        if qualifies (request initial) (slotData initial index) then [event initial.pc 19,event initial.pc 20] else []), e.pc ≠ outer := by
      intro e member
      apply away e
      cases q : qualifies (request initial) (slotData initial index) <;> simp [scanTrace,q] at member ⊢
      all_goals first | exact member | exact Or.inl member
    obtain ⟨mid, first, result⟩ := probe_nested (base:=base) callee entry (show index < slotCount by omega) ready probeAway
    cases q : qualifies (request initial) (slotData initial index)
    · simp only [q, if_pos rfl, Bool.false_eq_true, if_false] at result
      have advanceAway : ∀ e ∈ [event initial.pc 21,event initial.pc 22,event initial.pc 23], e.pc ≠ outer := by
        intro e member
        apply away e
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with h | h | h <;> subst e <;> simp [scanTrace,q]
      obtain ⟨after, advance, next⟩ := advance_nested (base:=base) entry bound result advanceAway
      have nextReady : LoopState initial after 12 (index + 1) (remaining + 1) := by
        simpa only [show ¬remaining + 1 = 0 by omega, if_false] using next
      have restAway : ∀ e ∈ scanTrace initial (index+1) (remaining+1), e.pc ≠ outer := by
        intro e member
        apply away e
        change e ∈ probeTrace initial index ++
          (if qualifies (request initial) (slotData initial index) then [event initial.pc 19,event initial.pc 20]
           else [event initial.pc 21,event initial.pc 22,event initial.pc 23] ++ scanTrace initial (index+1) (remaining+1))
        rw [q]
        exact List.mem_append_right _ (List.mem_append_right _ member)
      obtain ⟨t, last, exit, value⟩ := ih (index + 1) after (by omega) nextReady restAway
      refine ⟨t, ?_, exit, ?_⟩
      · have path := first.append (advance.append last)
        have count : (probeTrace initial index ++
            if qualifies (request initial) (slotData initial index) then [event initial.pc 19,event initial.pc 20] else []).length +
              (3 + (scanTrace initial (index+1) (remaining+1)).length) =
            (scanTrace initial index (remaining+1+1)).length := by
          change _ = (probeTrace initial index ++
            (if qualifies (request initial) (slotData initial index) then [event initial.pc 19,event initial.pc 20]
             else [event initial.pc 21,event initial.pc 22,event initial.pc 23] ++ scanTrace initial (index+1) (remaining+1))).length
          simp only [q,Bool.false_eq_true,if_false,List.append_nil,List.length_append,List.length_cons,List.length_nil]
        rw [← count]
        exact path
      · simpa [search,q] using value
    · simp only [q, if_pos rfl, Bool.false_eq_true, if_false] at result
      refine ⟨mid, ?_, result.1, ?_⟩
      · simpa [scanTrace,q] using first
      · simpa [search,q,addressResult] using result.2

theorem finish_nested {base outer : Address} {initial first : State} (entry : Entry initial)
    (cursor : Cursor initial 25 first)
    (away : ∀ event ∈ finishTrace initial, event.pc ≠ outer) :
    NestedRetires base outer initial.sp (finishTrace initial).length first
      ((returnReady initial (restoreBody initial first 5)).setPC (returnPC initial)) := by
  have restoreAway : ∀ event ∈ restoreTrace initial 5, event.pc ≠ outer := by
    intro event member
    exact away event (by simp [finishTrace,member])
  have restore := find_restore_nested (base:=base) (outer:=outer) entry cursor 5 (by decide) restoreAway
  have c30 := (classified_popBody entry cursor 5 (by decide)).2
  let mid := restoreBody initial first 5
  let prepared := returnReady initial mid
  have top := cursor_classify entry c30 (stack_topPair entry c30)
  have loaded : ImageLoaded initial.pc prepared.mem := by
    have memory : prepared.mem = spilled initial := c30.mem
    rw [memory]
    exact caller_image_after_pushes entry (by rw [saved_length]; decide)
  have lastStep : (program initial.pc).evalInst instructions[31]! prepared = prepared.setPC (returnPC initial) := by
    change prepared.setPC (prepared.readReg64 .lr) = _
    rfl
  have last := retire_at entry 31 loaded cursor.live rfl lastStep
  have final := find_single_classified last 31 loaded rfl
  have topAway : (sitePC initial.pc 30) ≠ outer :=
    away ⟨sitePC initial.pc 30,some ((stack initial).base,16),none⟩ (by simp [finishTrace])
  have finalAway : (sitePC initial.pc 31) ≠ outer :=
    away ⟨sitePC initial.pc 31,none,none⟩ (by simp [finishTrace])
  have topRun := top.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
    (Or.inr c30.sp) (Or.inl rfl) topAway
  have finalRun := final.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
    (Or.inl rfl) (Or.inl rfl) finalAway
  have complete := restore.append (topRun.append finalRun)
  simpa [finishTrace,restoreTrace] using complete

theorem completed_nested_retires {base outer : Address} {s t : State} {events : List Access}
    (entry : Entry s) (completed : Completed s t events)
    (away : ∀ event ∈ events, event.pc ≠ outer) :
    NestedRetires base outer s.sp events.length s t := by
  obtain ⟨v, verifiedRun⟩ := verified _root_.ARM64.discv5_equal.equal entry
  obtain ⟨stateEq,traceEq⟩ := completed.1.unique verifiedRun.completed.1 completed.2.1 verifiedRun.completed.2.1
  subst t
  subst events
  have prepAway : ∀ e ∈ prepareTrace s, e.pc ≠ outer := by
    intro e member
    exact away e (by simp [fullTrace,member])
  have scanAway : ∀ e ∈ scanTrace s 0 slotCount, e.pc ≠ outer := by
    intro e member
    exact away e (by simp [fullTrace,member])
  have finishAway : ∀ e ∈ finishTrace s, e.pc ≠ outer := by
    intro e member
    exact away e (by simp [fullTrace,member])
  obtain ⟨start,prep,ready⟩ := prepare_nested (base:=base) entry prepAway
  have readyCount : LoopState s start 12 0 (441+1) := ready
  obtain ⟨before,scan,exit,value⟩ := scan_nested (base:=base) _root_.ARM64.discv5_equal.equal entry 441 0 start (by decide) readyCount scanAway
  have finish := finish_nested (base:=base) entry exit finishAway
  have constructed := (prep.append scan).append finish
  have run : NestedRetires base outer s.sp (fullTrace s).length s
      ((returnReady s (restoreBody s before 5)).setPC (returnPC s)) := by
    simpa [fullTrace,List.length_append] using constructed
  have actual := find_classified_retires (base:=base) (classified_completed entry verifiedRun.completed) away
  have same := retires_same_length run.toRetires actual
  rw [← same]
  exact run

end Discv5.NodeFind.ARM64

namespace Discv5.Bucket.ARM64
open Arm64 Discv5.Baseline Discv5.NodeAdd.ARM64

set_option maxHeartbeats 500000 in
theorem restore_return_nested {base outer : Address} {s c : State} (entry : Entry s) (post : AfterCall s c)
    (awayA : s.pc + 64 ≠ outer) (awayB : s.pc + 68 ≠ outer) :
    NestedRetires base outer s.sp 2 (resetPairPC s.pc (selected c) 5) (finished s c) := by
  let u := resetPairPC s.pc (selected c) 5
  have mem : u.mem = s.mem.writeBytes (stack s).base (savedBytes s 6) := post.memory
  have spine : u.sp = (stack s).base := post.stackPointer
  have aligned : u.spAligned = true := sp_aligned (by rw [spine]; exact stack_aligned entry)
  have image := caller_image_after_pushes entry (bytes := savedBytes s 6) (by rw [saved_length]; decide)
  have loaded : ImageLoaded s.pc u.mem := mem.symm ▸ image
  have slot0 : slot (stack s).base 0 = (stack s).base := BitVec.add_zero _
  have slot1 : slot (stack s).base 1 = (stack s).base + 8#64 := rfl
  have left : u.mem.canRead u.sp 8 = true := by
    have grant := saved_readable entry 6 (k := 0) (by decide)
    rw [slot0] at grant
    rw [mem, spine]
    exact grant
  have right : u.mem.canRead (u.sp + 8) 8 = true := by
    have grant := saved_readable entry 6 (k := 1) (by decide)
    rw [slot1] at grant
    rw [mem, spine]
    exact grant
  have restore : (program s.pc).evalInst instructions[16]! u = restored s c := by
    change (program s.pc).evalInst (.ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 96)) u = _
    rw [load_last _ _ aligned left right]
    unfold loadPair
    obtain ⟨fp, lr⟩ := saved_pair s 6 (by decide) (k := 0) (by decide)
    change (s.mem.writeBytes (stack s).base (savedBytes s 6)).read64 (slot (stack s).base 0) =
      s.readReg64 (.gpr 29) at fp
    change (s.mem.writeBytes (stack s).base (savedBytes s 6)).read64 (slot (stack s).base 1) =
      s.readReg64 .lr at lr
    rw [slot0] at fp
    rw [slot1] at lr
    change ((((u.writeReg64 .sp (u.sp + 96#64)).writeReg64 (.gpr 29) (u.mem.read64 u.sp)).writeReg64
      .lr (u.mem.read64 (u.sp + 8#64))).advancePC) = _
    rw [mem, spine, fp, lr]
    have popped : (stack s).base + 96#64 = s.sp := by
      change s.sp - 96#64 + 96#64 = s.sp
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, show -96#64 + 96#64 = 0#64 by decide, BitVec.add_zero]
    rw [popped]
    have pc : (s.pc + 64#64) + 4#64 = s.pc + 68#64 := by rw [BitVec.add_assoc]; rfl
    simp only [u, resetPairPC, restored, State.advancePC, State.setPC, State.writeReg64, pc]
    rfl
  have restoredImage : ImageLoaded s.pc (restored s c).mem := post.memory.symm ▸ image
  have branch : (program s.pc).evalInst instructions[17]! (restored s c) = finished s c := by
    change (restored s c).setPC ((restored s c).readReg64 .lr) = _
    rfl
  have first := retire_at (current := u) entry 16 loaded post.running rfl restore
  have second := retire_at (current := restored s c) entry 17 restoredImage post.running rfl branch
  change Replay s.pc (continuation s) u [⟨s.pc + 64, some (u.sp, 16), none⟩] (restored s c) at first
  rw [spine] at first
  have firstClass := bucket_single_classified first 16 loaded rfl
  have secondClass := bucket_single_classified second 17 restoredImage rfl
  exact (firstClass.singleton_nested (base:=base) (outer:=outer) (anchor:=s.sp)
    (Or.inr post.stackPointer) (Or.inl rfl) awayA).append
    (secondClass.singleton_nested (base:=base) (outer:=outer) (anchor:=s.sp)
      (Or.inl rfl) (Or.inl rfl) awayB)


end Discv5.Bucket.ARM64

namespace Discv5.Bucket.ARM64
open Arm64 Discv5.Baseline Discv5.NodeAdd.ARM64

theorem completed_nested_retires {base outer : Address} {s t : State} {events : List Access}
    (entry : Entry s) (completed : Completed s t events)
    (away : ∀ event ∈ events, event.pc ≠ outer) :
    NestedRetires base outer s.sp events.length s t := by
  let proof := _root_.ARM64.discv5_log_distance.equal
  obtain ⟨c,log,run,_,witness⟩ := completed_witness proof entry
  obtain ⟨same,traceEq⟩ := completed.1.unique witness.1 completed.2 witness.2
  subst t
  subst events
  have post := after_call proof entry run
  have setupAway : ∀ event ∈ setupTrace s, event.pc ≠ outer := by
    intro event member
    exact away event (by simp [callTrace,headTrace,member])
  have pc28 : s.pc+28 ≠ outer := away ⟨s.pc+28,none,none⟩ (by simp [callTrace,headTrace])
  have pc32 : s.pc+32 ≠ outer := away ⟨s.pc+32,none,none⟩ (by simp [callTrace,headTrace])
  have pc36 : s.pc+36 ≠ outer := away ⟨s.pc+36,none,none⟩ (by simp [callTrace,tailTrace])
  have pc40 : s.pc+40 ≠ outer := away ⟨s.pc+40,none,none⟩ (by simp [callTrace,tailTrace])
  have pc64 : s.pc+64 ≠ outer := away ⟨s.pc+64,some ((stack s).base,16),none⟩ (by simp [callTrace,tailTrace,returnTrace])
  have pc68 : s.pc+68 ≠ outer := away ⟨s.pc+68,none,none⟩ (by simp [callTrace,tailTrace,returnTrace])
  have logAway : ∀ event ∈ log, event.1 ≠ outer := by
    intro event member
    have present : logAccess event ∈ log.map logAccess := List.mem_map.mpr ⟨event,member,rfl⟩
    have h := away (logAccess event) (by simp [callTrace,present])
    exact h
  have restoreAway : ∀ j<5, s.pc + BitVec.ofNat 64 (44+4*j) ≠ outer := by
    intro j fit
    have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
    rcases choices with rfl | rfl | rfl | rfl | rfl <;>
      apply away (restorationEvent s _) <;>
      simp [callTrace,tailTrace,restorationTrace,restorationEvent]
  have start : selected c = resetPairPC s.pc (selected c) 0 := by
    have pc : (selected c).pc = s.pc + 44 := by
      change c.pc + 4 + 4 = s.pc + 44
      rw [post.returned]
      change s.pc + 36 + 4 + 4 = s.pc + 44
      rw [BitVec.add_assoc,BitVec.add_assoc]
      rfl
    unfold resetPairPC
    change selected c = (selected c).setPC (s.pc + 44)
    rw [← pc]
    cases selected c <;> rfl
  have setup := bucket_setup_nested (base:=base) entry setupAway
  have invoke := bucket_invoke_nested (base:=base) entry pc28 pc32
  have middle := (log_stable_retires (base:=base) run.1 logAway).nested (anchor:=s.sp) (Or.inr rfl)
  have adjust := bucket_adjust_nested (base:=base) entry post pc36 pc40
  have restore := bucket_restore_pairs_nested (base:=base) entry post 5 (by decide) restoreAway
  rw [← start] at restore
  have finish := restore_return_nested (base:=base) entry post pc64 pc68
  have all := setup.append (invoke.append (middle.append (adjust.append (restore.append finish))))
  rw [callTrace_length]
  have count : 7 + (2 + (log.length + (2 + (5 + 2)))) = 18 + log.length := by omega
  rw [← count]
  exact all

end Discv5.Bucket.ARM64
