import Models.Discv5ResultRecordARM64
import Proofs.Discv5CloserARM64

namespace Discv5.Model.ResultRecord.ARM64

open Arm64 Discv5.Baseline

theorem decode_image : Image.arm64Words.map decode = instructions.map some := by
  decide +kernel

theorem fetch_at {base : Address} {memory : Memory} (loaded : ImageLoaded base memory)
    (site : Fin 8) :
    (program base).fetchMem memory (sitePC base site) = some instructions[site.val]! := by
  obtain ⟨aligned, executable, contents⟩ := loaded site
  have instructionBound : site.val < instructions.length := site.isLt
  have imageBound : site.val < Image.arm64Words.length := site.isLt
  have decoded := congrArg (fun sequence : List (Option Instr) => sequence[site.val]?) decode_image
  simp only [List.getElem?_map, List.getElem?_eq_getElem imageBound,
    List.getElem?_eq_getElem instructionBound, Option.map_some] at decoded
  have codeWord : decode Image.arm64Words[site.val]! = some instructions[site.val]! := by
    simpa [getElem!_pos, imageBound, instructionBound] using Option.some.inj decoded
  have noHook : (program base).externAt? (sitePC base site) = none := rfl
  simp only [Program.fetchMem, noHook, Option.isSome_none, Bool.false_eq_true, ite_false,
    aligned, ne_self_iff_false, executable, Bool.not_true, contents, codeWord]

theorem Replay.trans {base : Address} {a b c : State} {first second : List Observation}
    (head : Replay base a first b) (tail : Replay base b second c) :
    Replay base a (first ++ second) c := by
  induction head with
  | done => exact tail
  | next site here live fetch _ ih => exact .next site here live fetch (ih tail)

theorem Preserves.refl (s : State) : Preserves s s :=
  ⟨rfl, fun _ _ => rfl⟩

theorem Preserves.trans {a b c : State} (first : Preserves a b) (tail : Preserves b c) :
    Preserves a c :=
  ⟨tail.ambientEq.trans first.ambientEq, fun i allowed =>
    (tail.registers i allowed).trans (first.registers i allowed)⟩

theorem Preserves.memory {a b : State} (frame : Preserves a b) : b.mem = a.mem := by
  have h := congrArg State.mem frame.ambientEq
  exact h

theorem Preserves.live {a b : State} (frame : Preserves a b) : b.status = a.status := by
  have h := congrArg State.status frame.ambientEq
  exact h

def writeAt (s : State) (reg : BitVec 5) (value pc : Address) : State :=
  (s.writeReg64 (.gpr reg) value).setPC pc

theorem preserves_write (s : State) (reg : BitVec 5) (value pc : Address)
    (scratch : clobbered reg) : Preserves s (writeAt s reg value pc) := by
  refine ⟨rfl, ?_⟩
  intro i kept
  have distinct : i ≠ reg := fun same => kept (same.symm ▸ scratch)
  have integerReg : reg ≠ 31#5 := by
    intro invalid
    subst reg
    simp [clobbered] at scratch
  simp [writeAt, State.setPC, State.writeReg64, RegFile.read, RegFile.write, integerReg, distinct]

theorem preserves_pc (s : State) (pc : Address) : Preserves s (s.setPC pc) :=
  ⟨rfl, fun _ _ => rfl⟩

theorem preserves_flags (s : State) (flags : PState) (pc : Address) :
    Preserves s ((s.setPState flags).setPC pc) :=
  ⟨rfl, fun _ _ => rfl⟩

theorem replay_at {base : Address} {s t : State} (site : Fin 8)
    (loaded : ImageLoaded base s.mem) (live : s.status = .Running)
    (here : s.pc = sitePC base site)
    (effect : (program base).evalInst instructions[site.val]! s = t) :
    Replay base s [observe instructions[site.val]! s] t := by
  have run := Replay.next site here live (here.symm ▸ fetch_at loaded site) (Replay.done _)
  exact effect ▸ run

end Discv5.Model.ResultRecord.ARM64
