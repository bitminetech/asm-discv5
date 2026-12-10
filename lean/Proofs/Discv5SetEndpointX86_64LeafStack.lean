import Proofs.Discv5SetEndpointX86_64Extras

namespace Discv5.SetEndpoint.X86_64
open X86
set_option maxRecDepth 7000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

theorem copy_step_rsp {base : Val} {s : Cpu} {i : Instr}
    (live : s.ms = none) (clear : s.flags.df = false)
    (fetched : Discv5.Copy.X86_64.fetch base s = some i) :
    (step i s).regs.rsp = s.regs.rsp ∨ (i = Discv5.Copy.X86_64.ret ∧ (step i s).regs.rsp = s.regs.rsp + 8#64) := by
  dsimp only [Discv5.Copy.X86_64.fetch] at fetched
  split at fetched
  · have member := Discv5.Copy.X86_64.decode_member fetched
    simp only [Discv5.Copy.X86_64.instructions,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · simp [Discv5.Copy.X86_64.loadCounter,Discv5.Copy.X86_64.ret,step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Regs.set,Cpu.writeOperand,Cpu.readOperand,wellFormed2,Operand.isMem,Cpu.halt]
    · by_cases zero : s.regs.rcx = 0
      · rw [Discv5.Copy.X86_64.iterationExit _ live zero]
        simp [Discv5.Copy.X86_64.copyBytes,Discv5.Copy.X86_64.ret]
      · rw [Discv5.Copy.X86_64.iteration _ live clear zero]
        simp [Discv5.Copy.X86_64.copyBytes,Discv5.Copy.X86_64.ret]
    · simp [Discv5.Copy.X86_64.setResult,Discv5.Copy.X86_64.ret,step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Regs.set,Cpu.writeOperand,Cpu.readOperand,wellFormed2,Operand.isMem,Cpu.halt]
    · simp [Discv5.Copy.X86_64.ret,step,Cpu.stopped,live,Cpu.popValue,Cpu.setRipChecked,Cpu.setReg,Regs.set,Cpu.halt,Regs.get]
      split <;> simp [Cpu.halt,Regs.get]
  · contradiction

theorem copy_retires_no_ret {base stop : Val} {s t : Cpu}
    {events : List Discv5.Copy.X86_64.Observation}
    (run : Discv5.Copy.X86_64.Retires base stop s events t) (clear : s.flags.df = false)
    (noReturn : ∀ event ∈ events, event.width ≠ 1) : t.regs.rsp = s.regs.rsp := by
  induction run with
  | done => rfl
  | @next state final instr tail live away fetched rest ih =>
    have stepFact := copy_step_rsp live clear fetched
    have noHead := noReturn (Discv5.Copy.X86_64.observe state instr) (by simp)
    have nextClear := (Discv5.Copy.X86_64.Retires.next live away fetched (.done _)).forward clear
    have after := ih nextClear (by intro e h; exact noReturn e (by simp [h]))
    rcases stepFact with unchanged | ⟨isRet,changed⟩
    · exact after.trans unchanged
    · subst instr
      simp [Discv5.Copy.X86_64.observe,Discv5.Copy.X86_64.ret] at noHead

theorem store_step_rsp {s : Cpu} {i : Instr} (live : s.ms = none)
    (member : i ∈ Discv5.StoreBE.X86_64.instructions) :
    (step i s).regs.rsp = s.regs.rsp ∨ (i.op = .ret ∧ (step i s).regs.rsp = s.regs.rsp + 8#64) := by
  simp only [Discv5.StoreBE.X86_64.instructions,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setRipChecked,Cpu.setReg,Cpu.halt,
    Cpu.writeOperand,Cpu.readOperand,Cpu.writeMem,Cpu.readMem,Regs.set,Regs.get,wellFormed2,Operand.isMem,
    Cpu.setFlags,Flags.fromResult,Flags.logic,Flags.sub]
  all_goals repeat first | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem store_ret_width {s : Cpu} {i : Instr}
    (member : i ∈ Discv5.StoreBE.X86_64.instructions) (ret : i.op = .ret) :
    (Discv5.StoreBE.X86_64.observe s i).width = 1 := by
  simp only [Discv5.StoreBE.X86_64.instructions,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all [Discv5.StoreBE.X86_64.observe]

theorem store_observed_member {s : Cpu} {i : Instr}
    (leaf : (Discv5.StoreBE.X86_64.observe s i).leaf = true) :
    i ∈ Discv5.StoreBE.X86_64.instructions := by
  unfold Discv5.StoreBE.X86_64.observe at leaf
  split at leaf <;> simp only [List.any_eq_true, decide_eq_true_eq] at leaf <;>
    obtain ⟨x,member,rfl⟩ := leaf <;> exact member

theorem store_retires_no_ret {base : Val} {s t : Cpu}
    {events : List Discv5.StoreBE.X86_64.Observation}
    (run : Discv5.StoreBE.X86_64.Retires base events s t)
    (leaf : ∀ event ∈ events, event.leaf = true)
    (noReturn : ∀ event ∈ events, event.width ≠ 1) : t.regs.rsp = s.regs.rsp := by
  induction run with
  | stop => rfl
  | @next state final instr tail live fetched rest ih =>
    have headLeaf := leaf (Discv5.StoreBE.X86_64.observe state instr) (by simp)
    have member := store_observed_member headLeaf
    have headNoRet := noReturn (Discv5.StoreBE.X86_64.observe state instr) (by simp)
    have after := ih (by intro e h; exact leaf e (by simp [h]))
      (by intro e h; exact noReturn e (by simp [h]))
    rcases store_step_rsp live member with unchanged | ⟨isRet,changed⟩
    · exact after.trans unchanged
    · exact (headNoRet (store_ret_width member isRet)).elim

theorem store_retires_at_most_one_ret {base : Val} {s t : Cpu}
    {events : List Discv5.StoreBE.X86_64.Observation}
    (run : Discv5.StoreBE.X86_64.Retires base events s t)
    (leaf : ∀ event ∈ events, event.leaf = true)
    (count : (events.filter (fun e => e.width == 1)).length ≤ 1) :
    t.regs.rsp = s.regs.rsp ∨ t.regs.rsp = s.regs.rsp + 8#64 := by
  induction run with
  | stop => exact Or.inl rfl
  | @next state final instr tail live fetched rest ih =>
    have headLeaf := leaf (Discv5.StoreBE.X86_64.observe state instr) (by simp)
    have member := store_observed_member headLeaf
    have tailLeaf : ∀ e ∈ tail, e.leaf = true := by intro e h; exact leaf e (by simp [h])
    by_cases head : (Discv5.StoreBE.X86_64.observe state instr).width = 1
    · have empty : (tail.filter (fun e => e.width == 1)).length = 0 := by
        have emptyList : tail.filter (fun e => e.width == 1) = [] := by simpa [head] using count
        simp [emptyList]
      have noTail : ∀ e ∈ tail, e.width ≠ 1 := by
        intro e h eq
        have m : e ∈ tail.filter (fun e => e.width == 1) := by simp [h,eq]
        have pos := List.length_pos_of_mem m
        omega
      have after := store_retires_no_ret rest tailLeaf noTail
      rcases store_step_rsp live member with unchanged | ⟨_,changed⟩
      · exact Or.inl (after.trans unchanged)
      · exact Or.inr (after.trans changed)
    · have tailCount : (tail.filter (fun e => e.width == 1)).length ≤ 1 := by simpa [head] using count
      have unchanged : (step instr state).regs.rsp = state.regs.rsp := by
        rcases store_step_rsp live member with unchanged | ⟨ret,changed⟩
        · exact unchanged
        · exact (head (store_ret_width member ret)).elim
      rcases ih tailLeaf tailCount with a | b
      · exact Or.inl (a.trans unchanged)
      · exact Or.inr (b.trans (congrArg (fun x => x + 8#64) unchanged))

theorem store_retires_return_count {base : Val} {s t : Cpu}
    {events : List Discv5.StoreBE.X86_64.Observation}
    (run : Discv5.StoreBE.X86_64.Retires base events s t)
    (leaf : ∀ event ∈ events, event.leaf = true) :
    (events.filter (fun e => e.width == 1)).length = (events.filterMap (fun e => e.read)).length := by
  induction run with
  | stop => rfl
  | @next state final instr tail live fetched rest ih =>
    have member := store_observed_member (leaf (Discv5.StoreBE.X86_64.observe state instr) (by simp))
    have after := ih (by intro e h; exact leaf e (by simp [h]))
    simp only [Discv5.StoreBE.X86_64.instructions,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Discv5.StoreBE.X86_64.observe,after]

theorem store_completed_prefix_rsp {base : Val} {s t mid : Cpu}
    {events before after : List Discv5.StoreBE.X86_64.Observation}
    (entry : Discv5.StoreBE.X86_64.Entry base s) (done : Discv5.StoreBE.X86_64.Call base s t events)
    (segment : Discv5.StoreBE.X86_64.Retires base before s mid) (splitTrace : events = before ++ after) :
    mid.regs.rsp = s.regs.rsp ∨ mid.regs.rsp = s.regs.rsp + 8#64 := by
  have safe := _root_.X86_64.discv5_store_be.equal.memorySafety base s t events entry done
  have leaves : ∀ e ∈ before, e.leaf = true := by
    intro e h
    exact (safe.1 e (by rw [splitTrace]; simp [h])).1
  have count := store_retires_return_count segment leaves
  have reads : (before.filterMap (fun e => e.read)).length ≤ 1 := by
    change (before.filterMap Discv5.StoreBE.X86_64.Observation.read).length ≤ 1
    have n := congrArg List.length safe.2.1
    rw [splitTrace,List.filterMap_append,List.length_append] at n
    simp only [List.length_cons,List.length_nil] at n
    omega
  exact store_retires_at_most_one_ret segment leaves (by omega)

theorem copy_retires_at_most_one_ret {base stop : Val} {s t : Cpu}
    {events : List Discv5.Copy.X86_64.Observation}
    (run : Discv5.Copy.X86_64.Retires base stop s events t) (clear : s.flags.df = false)
    (count : (events.filter (fun e => e.width == 1)).length ≤ 1) :
    t.regs.rsp = s.regs.rsp ∨ t.regs.rsp = s.regs.rsp + 8#64 := by
  induction run with
  | done => exact Or.inl rfl
  | @next state final instr tail live away fetched rest ih =>
    have nextClear := (Discv5.Copy.X86_64.Retires.next live away fetched (.done _)).forward clear
    by_cases head : (Discv5.Copy.X86_64.observe state instr).width = 1
    · have emptyList : tail.filter (fun e => e.width == 1) = [] := by simpa [head] using count
      have noTail : ∀ e ∈ tail, e.width ≠ 1 := by
        intro e h eq
        have m : e ∈ tail.filter (fun e => e.width == 1) := by simp [h,eq]
        rw [emptyList] at m
        simp at m
      have after := copy_retires_no_ret rest nextClear noTail
      rcases copy_step_rsp live clear fetched with unchanged | ⟨_,changed⟩
      · exact Or.inl (after.trans unchanged)
      · exact Or.inr (after.trans changed)
    · have tailCount : (tail.filter (fun e => e.width == 1)).length ≤ 1 := by simpa [head] using count
      have unchanged : (step instr state).regs.rsp = state.regs.rsp := by
        rcases copy_step_rsp live clear fetched with unchanged | ⟨ret,changed⟩
        · exact unchanged
        · subst instr
          simp [Discv5.Copy.X86_64.observe,Discv5.Copy.X86_64.ret] at head
      rcases ih nextClear tailCount with a | b
      · exact Or.inl (a.trans unchanged)
      · exact Or.inr (b.trans (congrArg (fun x => x + 8#64) unchanged))

theorem copy_call_trace_single_return (base dst src stack : Val) (n : Nat) :
    ((Discv5.Copy.X86_64.callTrace base dst src stack n).filter (fun e => e.width == 1)).length = 1 := by
  simp [Discv5.Copy.X86_64.callTrace,Discv5.Copy.X86_64.copyTrace, List.filter_map]

theorem copy_completed_trace {g : Discv5.Copy.X86_64.Grants} {s t : Cpu}
    {events : List Discv5.Copy.X86_64.Observation}
    (entry : Discv5.Copy.X86_64.Entry g s) (done : Discv5.Copy.X86_64.Completed s t events) :
    events = Discv5.Copy.X86_64.callTrace s.rip s.regs.rdi s.regs.rsi s.regs.rsp s.regs.rdx.toNat := by
  let code := Discv5.Copy.X86_64.code s
  let dst := Discv5.Copy.X86_64.destination s
  let src := Discv5.Copy.X86_64.source s
  let stack := Discv5.Copy.X86_64.stack s
  have sites : ∀ offset ∈ Discv5.Copy.X86_64.offsets, offset < Discv5.Copy.Image.x86_64.length := by decide
  have witness := Discv5.Copy.X86_64.replay s entry.live entry.dfClear entry.loaded entry.canonicalReturn
    (by
      intro offset member equal
      have hit := Discv5.Bucket.X86_64.offset_in entry.codeValid (sites offset member)
      change Discv5.Copy.X86_64.continuation s = (Discv5.Copy.X86_64.code s).base + BitVec.ofNat 64 offset at equal
      exact entry.externalReturn (equal ▸ hit))
    (by
      intro i hi j hj equal
      have codeHit := Discv5.Bucket.X86_64.offset_in entry.codeValid hj
      have dstHit := Discv5.Bucket.X86_64.offset_in entry.destinationValid hi
      exact entry.separateCode _ codeHit (equal.symm ▸ dstHit))
    (by
      intro i hi j hj equal
      have stackHit := Discv5.Bucket.X86_64.offset_in entry.stackValid hj
      have dstHit := Discv5.Bucket.X86_64.offset_in entry.destinationValid hi
      exact entry.separateStack _ stackHit (equal.symm ▸ dstHit))
    (by
      intro i hi j hj equal
      have srcHit := Discv5.Bucket.X86_64.offset_in entry.sourceValid hj
      have dstHit := Discv5.Bucket.X86_64.offset_in entry.destinationValid hi
      exact entry.separate _ srcHit (equal.symm ▸ dstHit))
  exact (done.1.unique witness done.2 rfl).2

theorem copy_completed_prefix_rsp {g : Discv5.Copy.X86_64.Grants} {s t mid : Cpu}
    {events before after : List Discv5.Copy.X86_64.Observation}
    (entry : Discv5.Copy.X86_64.Entry g s) (done : Discv5.Copy.X86_64.Completed s t events)
    (segment : Discv5.Copy.X86_64.Retires s.rip (Discv5.Copy.X86_64.continuation s) s before mid)
    (splitTrace : events = before ++ after) :
    mid.regs.rsp = s.regs.rsp ∨ mid.regs.rsp = s.regs.rsp + 8#64 := by
  have count := copy_call_trace_single_return s.rip s.regs.rdi s.regs.rsi s.regs.rsp s.regs.rdx.toNat
  rw [← copy_completed_trace entry done,splitTrace,List.filter_append,List.length_append] at count
  have fit : (before.filter (fun e => e.width == 1)).length ≤ 1 := by omega
  exact copy_retires_at_most_one_ret segment entry.dfClear fit

end Discv5.SetEndpoint.X86_64
