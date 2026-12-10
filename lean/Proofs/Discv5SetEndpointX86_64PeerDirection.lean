import Proofs.Discv5SetEndpointX86_64Grant

namespace Discv5.EntrySet.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 7000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def endpointOrdinary : Op → Bool
  | .push .. | .pop .. | .bin .. | .un .. | .mov .. | .movx .. | .lea .. |
    .imulr .. | .cmov .. | .jcc .. | .jmp .. | .call .. | .ret => true
  | _ => false

theorem own_ordinary : ∀ i : Site, endpointOrdinary (instructionAt i).op = true := by decide +kernel

private theorem fs_ite (p : Prop) [Decidable p] (a b : Cpu) :
    (if p then a else b).fsBase = if p then a.fsBase else b.fsBase := by split <;> rfl
private theorem gs_ite (p : Prop) [Decidable p] (a b : Cpu) :
    (if p then a else b).gsBase = if p then a.gsBase else b.gsBase := by split <;> rfl

private theorem df_ite (p : Prop) [Decidable p] (a b : Cpu) :
    (if p then a else b).flags.df = if p then a.flags.df else b.flags.df := by split <;> rfl
private theorem oracle_ite (p : Prop) [Decidable p] (a b : Cpu) :
    (if p then a else b).oracle.bits = if p then a.oracle.bits else b.oracle.bits := by split <;> rfl

theorem endpoint_step_ambient (s : Cpu) (i : Instr) (allowed : endpointOrdinary i.op = true) :
    (step i s).fsBase = s.fsBase ∧ (step i s).gsBase = s.gsBase ∧
    (step i s).flags.df = s.flags.df ∧ (step i s).oracle.bits = s.oracle.bits := by
  cases i with
  | mk op len =>
    cases op <;> simp only [endpointOrdinary,Bool.false_eq_true] at allowed
    all_goals repeat first | cases ‹Operand›
    all_goals simp [step,Cpu.stopped,Cpu.halt,Cpu.setRip,Cpu.setReg,Cpu.writeMem,
      Cpu.writeMem128,Cpu.writeOperand,Cpu.readOperand,Cpu.push,Cpu.popValue,
      Cpu.setRipChecked,Cpu.undefBits,Cpu.undefBit,Cpu.setFlags,stringIter,stepVex]
    all_goals simp only [fs_ite,gs_ite,df_ite,oracle_ite]
    all_goals try cases ‹Operand›
    all_goals try cases ‹Operand›
    all_goals try cases ‹BinKind›
    all_goals try cases ‹UnKind›
    all_goals try cases ‹JmpTarget›
    all_goals simp_all [Cpu.setReg,Cpu.writeMem,Cpu.writeOperand,Cpu.halt,Cpu.setRip,
      Cpu.undefBit,Cpu.setFlags,Cpu.setRipChecked,fs_ite,gs_ite,df_ite,oracle_ite,Flags.add,Flags.sub,
      Flags.logic,Flags.fromResult,Flags.adc,Flags.sbb,Flags.inc,Flags.dec,Flags.neg,Flags.mulFlags,Oracle.draw]

def ambient (s : Cpu) := (s.fsBase, s.gsBase, s.flags.df, s.oracle.bits)

private theorem ordinary_ambient (s : Cpu) (i : Instr) (allowed : endpointOrdinary i.op = true) :
    ambient (step i s) = ambient s := by
  obtain ⟨a,b,c,d⟩ := endpoint_step_ambient s i allowed
  simp [ambient,a,b,c,d]

private theorem copy_step_ambient {base : Address} {s : Cpu} {i : Instr}
    (live : s.ms = none) (clear : s.flags.df = false)
    (fetched : Discv5.Copy.X86_64.fetch base s = some i) :
    ambient (step i s) = ambient s := by
  dsimp only [Discv5.Copy.X86_64.fetch] at fetched
  split at fetched
  · have member := Discv5.Copy.X86_64.decode_member fetched
    simp only [Discv5.Copy.X86_64.instructions,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact ordinary_ambient s _ (by decide)
    · by_cases zero : s.regs.rcx = 0
      · rw [Discv5.Copy.X86_64.iterationExit _ live zero]; rfl
      · rw [Discv5.Copy.X86_64.iteration _ live clear zero]; rfl
    · exact ordinary_ambient s _ (by decide)
    · exact ordinary_ambient s _ (by decide)
  · contradiction

private theorem copy_ambient {base stop : Address} {s t : Cpu} {events : List Discv5.Copy.X86_64.Observation}
    (run : Discv5.Copy.X86_64.Retires base stop s events t) (clear : s.flags.df = false) :
    ambient t = ambient s := by
  induction run with
  | done => rfl
  | @next state final instr tail live away fetched rest ih =>
    have same := copy_step_ambient live clear fetched
    have nextClear : (step instr state).flags.df = false := by
      have eq := congrArg (fun x => x.2.2.1) same
      exact eq.trans clear
    exact (ih nextClear).trans same

theorem endpoint_replay_ambient {base stop : Address} {s t : Cpu} {events : List Event}
    (run : Replay base stop s events t) (clear : s.flags.df = false) :
    ambient t = ambient s := by
  induction run with
  | done => rfl
  | @next state final tail i live away pc fetched rest ih =>
    have same := ordinary_ambient state (instructionAt i) (own_ordinary i)
    have nextClear : (step (instructionAt i) state).flags.df = false := by
      have eq := congrArg (fun x => x.2.2.1) same
      exact eq.trans clear
    exact (ih nextClear).trans same
  | @copy state mid final tail copied i site pc link native rest ih =>
    have same := copy_ambient native.1 clear
    have nextClear : mid.flags.df = false := by
      have eq := congrArg (fun x => x.2.2.1) same
      exact eq.trans clear
    exact (ih nextClear).trans same

theorem endpoint_replay_clear {base stop : Address} {s t : Cpu} {events : List Event}
    (run : Replay base stop s events t) (clear : s.flags.df = false) : t.flags.df = false := by
  have equal := congrArg (fun x => x.2.2.1) (endpoint_replay_ambient run clear)
  exact equal.trans clear

end Discv5.EntrySet.X86_64

namespace Discv5.SetEndpoint.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 7000
set_option maxHeartbeats 3000000

theorem wrapper_ordinary : ∀ i : Site,
    Discv5.EntrySet.X86_64.endpointOrdinary (instructionAt i).op = true := by decide +kernel

theorem replay_direction {g : Grants} {base stop : Address} {s t : Cpu} {events : List Event}
    (run : Replay g base stop s events t) (clear : s.flags.df = false) : t.flags.df = false := by
  induction run with
  | done => exact clear
  | @next state final tail i live away pc fetched rest ih =>
    have eq := (Discv5.EntrySet.X86_64.endpoint_step_ambient state (instructionAt i) (wrapper_ordinary i)).2.2.1
    exact ih (eq.trans clear)
  | @entrySet state mid final tail child i site pc link ready native rest ih =>
    exact ih (Discv5.EntrySet.X86_64.endpoint_replay_clear native.1 clear)
  | @storeBE state mid final tail child pc link ready native rest ih =>
    have preserved := (_root_.X86_64.discv5_store_be.equal.abi (storeBETarget base) state mid child ready native).2.1
    have df := congrArg (fun x => x.2.2.2.2.2.1) preserved
    exact ih (df.trans clear)

end Discv5.SetEndpoint.X86_64
