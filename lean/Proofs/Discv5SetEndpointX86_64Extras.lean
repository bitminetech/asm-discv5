import Proofs.Discv5SetEndpointX86_64Concurrency

namespace Discv5.EntrySet.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 7000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

private theorem xmm_ite (p : Prop) [Decidable p] (a b : Cpu) :
    (if p then a else b).xmm = if p then a.xmm else b.xmm := by split <;> rfl
private theorem mxcsr_ite (p : Prop) [Decidable p] (a b : Cpu) :
    (if p then a else b).mxcsr = if p then a.mxcsr else b.mxcsr := by split <;> rfl
private theorem mmx_ite (p : Prop) [Decidable p] (a b : Cpu) :
    (if p then a else b).mmx = if p then a.mmx else b.mmx := by split <;> rfl

theorem endpoint_step_vectors (s : Cpu) (i : Instr) (allowed : endpointOrdinary i.op = true) :
    (step i s).xmm = s.xmm ∧ (step i s).mxcsr = s.mxcsr ∧ (step i s).mmx = s.mmx := by
  cases i with
  | mk op len =>
    cases op <;> simp only [endpointOrdinary,Bool.false_eq_true] at allowed
    all_goals repeat first | cases ‹Operand›
    all_goals simp [step,Cpu.stopped,Cpu.halt,Cpu.setRip,Cpu.setReg,Cpu.writeMem,
      Cpu.writeMem128,Cpu.writeOperand,Cpu.readOperand,Cpu.push,Cpu.popValue,
      Cpu.setRipChecked,Cpu.undefBits,Cpu.undefBit,Cpu.setFlags,stringIter,stepVex]
    all_goals simp only [xmm_ite,mxcsr_ite,mmx_ite]
    all_goals try cases ‹Operand›
    all_goals try cases ‹Operand›
    all_goals try cases ‹BinKind›
    all_goals try cases ‹UnKind›
    all_goals try cases ‹JmpTarget›
    all_goals simp_all [Cpu.setReg,Cpu.writeMem,Cpu.writeOperand,Cpu.halt,Cpu.setRip,
      Cpu.undefBit,Cpu.setFlags,Cpu.setRipChecked,xmm_ite,mxcsr_ite,mmx_ite,Flags.add,Flags.sub,
      Flags.logic,Flags.fromResult,Flags.adc,Flags.sbb,Flags.inc,Flags.dec,Flags.neg,Flags.mulFlags,Oracle.draw]


def vectors (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

theorem ordinary_vectors (s : Cpu) (i : Instr) (allowed : endpointOrdinary i.op = true) :
    vectors (step i s) = vectors s := by
  obtain ⟨a,b,c⟩ := endpoint_step_vectors s i allowed
  simp [vectors,a,b,c]

theorem copy_step_vectors {base : Address} {s : Cpu} {i : Instr}
    (live : s.ms = none) (clear : s.flags.df = false)
    (fetched : Discv5.Copy.X86_64.fetch base s = some i) : vectors (step i s) = vectors s := by
  dsimp only [Discv5.Copy.X86_64.fetch] at fetched
  split at fetched
  · have member := Discv5.Copy.X86_64.decode_member fetched
    simp only [Discv5.Copy.X86_64.instructions,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact ordinary_vectors s _ (by decide)
    · by_cases zero : s.regs.rcx = 0
      · rw [Discv5.Copy.X86_64.iterationExit _ live zero]; rfl
      · rw [Discv5.Copy.X86_64.iteration _ live clear zero]; rfl
    · exact ordinary_vectors s _ (by decide)
    · exact ordinary_vectors s _ (by decide)
  · contradiction

theorem copy_vectors {base stop : Address} {s t : Cpu} {events : List Discv5.Copy.X86_64.Observation}
    (run : Discv5.Copy.X86_64.Retires base stop s events t) (clear : s.flags.df = false) :
    vectors t = vectors s := by
  induction run with
  | done => rfl
  | @next state final instr tail live away fetched rest ih =>
    have same := copy_step_vectors live clear fetched
    have nextClear := (Discv5.Copy.X86_64.Retires.next live away fetched (.done _)).forward clear
    exact (ih nextClear).trans same

theorem endpoint_replay_vectors {base stop : Address} {s t : Cpu} {events : List Event}
    (run : Replay base stop s events t) (clear : s.flags.df = false) : vectors t = vectors s := by
  induction run with
  | done => rfl
  | @next state final tail i live away pc fetched rest ih =>
    have same := ordinary_vectors state (instructionAt i) (own_ordinary i)
    have nextClear := ((endpoint_step_ambient state _ (own_ordinary i)).2.2.1).trans clear
    exact (ih nextClear).trans same
  | @copy state mid final tail copied i site pc link native rest ih =>
    have same := copy_vectors native.1 clear
    have nextClear := native.1.forward clear
    exact (ih nextClear).trans same

end Discv5.EntrySet.X86_64

namespace Discv5.SetEndpoint.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 7000
set_option maxHeartbeats 3000000

theorem replay_vectors {g : Grants} {base stop : Address} {s t : Cpu} {events : List Event}
    (run : Replay g base stop s events t) (clear : s.flags.df = false) :
    Discv5.EntrySet.X86_64.vectors t = Discv5.EntrySet.X86_64.vectors s := by
  induction run with
  | done => rfl
  | @next state final tail i live away pc fetched rest ih =>
    have same := Discv5.EntrySet.X86_64.ordinary_vectors state _ (wrapper_ordinary i)
    have nextClear := ((Discv5.EntrySet.X86_64.endpoint_step_ambient state _ (wrapper_ordinary i)).2.2.1).trans clear
    exact (ih nextClear).trans same
  | @entrySet state mid final tail child i site pc link ready native rest ih =>
    have same := Discv5.EntrySet.X86_64.endpoint_replay_vectors native.1 clear
    have nextClear := Discv5.EntrySet.X86_64.endpoint_replay_clear native.1 clear
    exact (ih nextClear).trans same
  | @storeBE state mid final tail child pc link ready native rest ih =>
    have preserved := (_root_.X86_64.discv5_store_be.equal.abi (storeBETarget base) state mid child ready native).2.1
    have same := congrArg (fun x => (x.2.2.1, x.2.2.2.1, x.2.2.2.2.1)) preserved
    have df := congrArg (fun x => x.2.2.2.2.2.1) preserved
    exact (ih (df.trans clear)).trans same

theorem replay_ambient {g : Grants} {base stop : Address} {s t : Cpu} {events : List Event}
    (run : Replay g base stop s events t) (clear : s.flags.df = false) :
    Discv5.EntrySet.X86_64.ambient t = Discv5.EntrySet.X86_64.ambient s := by
  induction run with
  | done => rfl
  | @next state final tail i live away pc fetched rest ih =>
    have facts := Discv5.EntrySet.X86_64.endpoint_step_ambient state _ (wrapper_ordinary i)
    have same : Discv5.EntrySet.X86_64.ambient (step (instructionAt i) state) = Discv5.EntrySet.X86_64.ambient state := by
      simp [Discv5.EntrySet.X86_64.ambient,facts.1,facts.2.1,facts.2.2.1,facts.2.2.2]
    exact (ih (facts.2.2.1.trans clear)).trans same
  | @entrySet state mid final tail child i site pc link ready native rest ih =>
    have same := Discv5.EntrySet.X86_64.endpoint_replay_ambient native.1 clear
    have nextClear := Discv5.EntrySet.X86_64.endpoint_replay_clear native.1 clear
    exact (ih nextClear).trans same
  | @storeBE state mid final tail child pc link ready native rest ih =>
    have preserved := (_root_.X86_64.discv5_store_be.equal.abi (storeBETarget base) state mid child ready native).2.1
    have same := congrArg (fun x => (x.1, x.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2)) preserved
    have df := congrArg (fun x => x.2.2.2.2.2.1) preserved
    exact (ih (df.trans clear)).trans same

theorem completed_extras {g : Grants} {s t : Cpu} {events : List Event}
    (entry : Entry g s) (done : Completed g s t events) :
    Discv5.StoreBE.X86_64.keptExtras t = Discv5.StoreBE.X86_64.keptExtras s := by
  have a := replay_ambient done.1 entry.directionClear
  have v := replay_vectors done.1 entry.directionClear
  cases s <;> cases t
  simp_all [Discv5.StoreBE.X86_64.keptExtras,Discv5.EntrySet.X86_64.ambient,Discv5.EntrySet.X86_64.vectors]

end Discv5.SetEndpoint.X86_64
