import ImportedProofs.Discv5HashX86_64.Serial

namespace Discv5.Hash.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Environment Event ReportedAccess DataByte ObservedByte ReadsAgree
  MemoryEffect dataAccesses ScalarLeaf scalar_memory_effect dataAccesses_replace)
open Discv5.Copy.X86_64 (copyBytes iteration iterationExit)

set_option maxRecDepth 32768
set_option maxHeartbeats 1000000
attribute [local irreducible] decode

def accesses (i : Instr) (s : Cpu) : Option (List DataAccess) :=
  match i.op with
  | .call (.rel _) => some [⟨true, s.regs.get .rsp - 8#64, 8⟩]
  | .repstrop .rep .movs .b => if s.regs.rcx = 0 then some []
      else some [⟨false, s.regs.rsi, 1⟩, ⟨true, s.regs.rdi, 1⟩]
  | _ => dataAccesses i s

inductive LocallySupported (i : Instr) : Prop where
  | scalar : ScalarLeaf i → LocallySupported i
  | call : (∃ delta, i.op = .call (.rel delta)) → LocallySupported i
  | copy : i = copyBytes → LocallySupported i

theorem accesses_agree (i : Instr) (s : Cpu) (m : Mem) :
    accesses i {s with mem := m} = accesses i s := by
  cases i with
  | mk op len => cases op <;> rfl

theorem fetch_agree {base : Val} {s : Cpu} {memory : Mem} {i : Instr}
    (fetched : fetch base s = some i)
    (reads : ∀ j < extent, memory.read (base + BitVec.ofNat 64 j) =
      s.mem.read (base + BitVec.ofNat 64 j)) :
    fetch base {s with mem := memory} = some i := by
  have image : readImage base memory = readImage base s.mem := by
    unfold readImage
    apply congrArg List.toArray
    apply List.map_congr_left
    intro j inside
    rw [reads j (List.mem_range.mp inside)]
  have imageShape (m : Mem) :
      ((List.range extent).toArray.map fun j => UInt8.ofBitVec (m.read (base + BitVec.ofNat 64 j))) =
        readImage base m := by
    exact List.map_toArray
  have computed : ((List.range extent).toArray.map fun j =>
      UInt8.ofBitVec (memory.read (base + BitVec.ofNat 64 j))) =
      ((List.range extent).toArray.map fun j =>
      UInt8.ofBitVec (s.mem.read (base + BitVec.ofNat 64 j))) :=
    (imageShape memory).trans (image.trans (imageShape s.mem).symm)
  have same : fetch base {s with mem := memory} = fetch base s := by
    unfold fetch
    dsimp only
    rw [computed]
  exact same.trans fetched

private theorem call_effect {i : Instr} {s : Cpu} {m : Mem} {access : List DataAccess}
    (call : ∃ delta, i.op = .call (.rel delta)) (live : s.ms = none)
    (reported : accesses i s = some access) :
    ∃ effect : MemoryEffect,
      (∀ p, effect.touches p → ObservedByte access true p) ∧
      (X86.step i s).mem = effect.apply s.mem ∧
      X86.step i {s with mem := m} = {X86.step i s with mem := effect.apply m} := by
  obtain ⟨op, len⟩ := i
  obtain ⟨delta, rfl⟩ := call
  change some [⟨true, s.regs.get .rsp - 8#64, 8⟩] = some access at reported
  obtain rfl := Option.some.inj reported
  let target := s.rip + BitVec.ofNat 64 len + delta
  cases good : canonical target
  · refine ⟨.none, fun _ h => False.elim h, ?_, ?_⟩ <;>
      simp [X86.step, Cpu.stopped, live, target, good, Cpu.halt, MemoryEffect.apply]
  · let write : MemoryEffect := .write .q (s.regs.get .rsp - 8#64) (s.rip + BitVec.ofNat 64 len)
    refine ⟨write, (fun p ⟨j,hj,whereAt⟩ => ⟨_, List.mem_cons_self, rfl,j,hj,whereAt⟩), ?_, ?_⟩ <;>
      simp [X86.step, Cpu.stopped, live, target, good, Cpu.push, Cpu.writeMem, Cpu.setReg,
        Cpu.setRip, Size.bytes, Value.writeView, write, MemoryEffect.apply]

private theorem copy_effect {s : Cpu} {m : Mem} {access : List DataAccess}
    (live : s.ms = none) (df : s.flags.df = false)
    (reported : accesses copyBytes s = some access) (same : ReadsAgree access s.mem m) :
    ∃ effect : MemoryEffect,
      (∀ p, effect.touches p → ObservedByte access true p) ∧
      (X86.step copyBytes s).mem = effect.apply s.mem ∧
      X86.step copyBytes {s with mem := m} = {X86.step copyBytes s with mem := effect.apply m} := by
  by_cases zero : s.regs.rcx = 0
  · refine ⟨.none, fun _ h => False.elim h, ?_, ?_⟩
    · simp only [iterationExit s live zero, MemoryEffect.apply]
    · rw [iterationExit s live zero, iterationExit (s := {s with mem := m}) live zero]
      rfl
  · have report : some [⟨false, s.regs.rsi, 1⟩, ⟨true, s.regs.rdi, 1⟩] = some access := by
      simpa only [accesses, copyBytes, if_neg zero] using reported
    obtain rfl := Option.some.inj report
    have source : m.read s.regs.rsi = s.mem.read s.regs.rsi := by
      apply same
      exact ⟨_, List.mem_cons_self, rfl, 0, (show 0 < 1 by decide), by simp⟩
    let write : MemoryEffect := .write .b s.regs.rdi ((s.mem.read s.regs.rsi).zeroExtend 64)
    refine ⟨write, (fun p ⟨j,hj,whereAt⟩ =>
      ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl, j, hj, whereAt⟩), ?_, ?_⟩
    · rw [iteration s live df zero]
      simp [write, MemoryEffect.apply, Mem.writeSize, Size.bytes, Mem.writeN, BitVec.zeroExtend]
    · rw [iteration s live df zero, iteration (s := {s with mem := m}) live df zero]
      simp [source, write, MemoryEffect.apply, Mem.writeSize, Size.bytes, Mem.writeN, BitVec.zeroExtend]

private theorem ordinary_access {i : Instr} (supported : ScalarLeaf i) (s : Cpu) :
    accesses i s = dataAccesses i s := by
  obtain ⟨shape, truth⟩ := supported
  obtain ⟨op, len⟩ := i
  change op = shape.op at truth
  subst op
  cases shape <;> rfl

theorem wrapper_effect {i : Instr} {s : Cpu} {m : Mem} {access : List DataAccess}
    (supported : LocallySupported i) (live : s.ms = none) (df : s.flags.df = false)
    (reported : accesses i s = some access) (same : ReadsAgree access s.mem m) :
    ∃ effect : MemoryEffect,
      (∀ p, effect.touches p → ObservedByte access true p) ∧
      (X86.step i s).mem = effect.apply s.mem ∧
      X86.step i {s with mem := m} = {X86.step i s with mem := effect.apply m} := by
  cases supported with
  | scalar supported =>
    exact scalar_memory_effect i s m access supported ((ordinary_access supported s).symm.trans reported) same
  | call supported => exact call_effect supported live reported
  | copy supported => subst i; exact copy_effect live df reported same

inductive LocalPath (base : Val) : Cpu → List Event → Cpu → Prop where
  | done (s : Cpu) : LocalPath base s [] s
  | step {s out : Cpu} {i : Instr} {data : List DataAccess} {events : List Event} :
      s.ms = none → s.flags.df = false → LocallySupported i →
      fetch base s = some i → accesses i s = some data →
      LocalPath base (X86.step i s) events out → LocalPath base s ((s.rip,i,data) :: events) out

inductive LocalSchedule (base : Val) {scope : BorrowScope} (env : Environment scope) :
    Nat → Cpu → List Event → Cpu → Prop where
  | done (tick : Nat) (s : Cpu) : LocalSchedule base env tick s [] s
  | step {tick : Nat} {s next out : Cpu} {i : Instr} {data : List DataAccess} {events : List Event} :
      fetch base {s with mem := env.memory tick s} = some i →
      X86.step i {s with mem := env.memory tick s} = next →
      accesses i {s with mem := env.memory tick s} = some data →
      (∀ p, ¬ObservedByte data true p → next.mem.read p = (env.memory tick s).read p) →
      ¬DataRace (ReportedAccess s.rip i data) (env.event tick s) →
      LocalSchedule base env (tick+1) next events out →
      LocalSchedule base env tick s ((s.rip,i,data) :: events) out

theorem LocalPath.schedule {base : Val} {s out : Cpu} {events : List Event}
    (path : LocalPath base s events out) {scope : BorrowScope} (env : Environment scope)
    (image : ∀ j < extent, scope.protected (base + BitVec.ofNat 64 j))
    (owned : ∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2))
    (tick : Nat) (initial : Mem) (same : KeepsBorrowed scope s.mem.read initial.read) :
    ∃ final, LocalSchedule base env tick {s with mem := initial} events {out with mem := final} ∧
      KeepsBorrowed scope out.mem.read final.read := by
  induction path generalizing tick initial with
  | done => exact ⟨initial, .done _ _, same⟩
  | @step s out i data events live df supported fetched observed _ ih =>
    let actual := {s with mem := initial}
    let peer := env.memory tick actual
    have cells : KeepsBorrowed scope s.mem.read peer.read := same.trans (env.keeps tick actual)
    have granted := owned _ List.mem_cons_self
    have atInstr := fetch_agree fetched (fun j inside => cells _ (image j inside))
    obtain ⟨effect, writes, after, steps⟩ := wrapper_effect supported live df observed
      (fun p read => cells _ (granted.1 p (.inr read)))
    have agreement : KeepsBorrowed scope (X86.step i s).mem.read (effect.apply peer).read := by
      rw [after]
      exact effect.keeps cells
    obtain ⟨final, rest, kept⟩ :=
      ih (fun e member => owned e (List.mem_cons_of_mem _ member)) (tick+1) _ agreement
    exact ⟨final, .step atInstr steps ((accesses_agree i s peer).trans observed)
      (fun p external => effect.frame peer p (fun inside => external (writes p inside)))
      (borrow_accesses_race_free _ _ _ granted (env.permitted tick actual)) rest, kept⟩

end Discv5.Hash.X86_64
