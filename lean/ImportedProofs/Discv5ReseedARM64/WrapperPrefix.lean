import ImportedProofs.Discv5ReseedARM64.ChildEntry
import ImportedProofs.Discv5ReseedARM64.WrapperFetch

namespace Discv5.Reseed.ARM64
open Arm64 Crypto.ARM64.Imported

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def prefixWords (branch : BitVec 32) : List (BitVec 32) := (words branch).toList.take 25

theorem prefix_pieces (branch : BitVec 32) :
    prefixWords branch = savePrefix branch ++ allocation branch ++ header branch ++ payload branch ++ arguments branch := rfl

theorem prefix_independent (branch : BitVec 32) : prefixWords branch = prefixWords 0#32 := rfl

theorem prefix_sequential (branch : BitVec 32) : SequentialWords (prefixWords branch) := by
  rw [prefix_independent]
  apply sequentialWords_of_all
  decide +kernel

theorem prefix_identity (branch : BitVec 32) (i : Nat) (inside : i < (prefixWords branch).length) :
    (prefixWords branch)[i] = (words branch)[0 + i]! := by
  have index : i < (words branch).size := by
    have bound : (prefixWords branch).length = 25 := rfl
    rw [bound] at inside
    change i < 34
    omega
  simp only [prefixWords, List.getElem_take, Array.getElem_toList, Nat.zero_add]
  rw [getElem!_pos (words branch) i index]

theorem prefix_runs {base target : Word} {branch : BitVec 32} {s : State}
    (entry : Entry base target branch s) : runWords (prefixWords branch) s = some (atCall s) := by
  have access := payload_access entry
  rw [prefix_pieces]
  simp only [runWords_append, save_runs entry, Option.bind_some]
  have allocated : runWords (allocation branch) (enteredState s 96#64) = some (beforeBody s) := run_allocate branch s
  rw [allocated, Option.bind_some]
  have atZero := access.write ⟨0, by decide⟩
  change (beforeBody s).mem.canWrite ((beforeBody s).sp + 0#64) 8 = true at atZero
  rw [BitVec.add_zero] at atZero
  have heads := run_header (beforeBody s) branch access.aligned atZero
    (access.write ⟨1, by decide⟩) (access.write ⟨2, by decide⟩)
  rw [heads, Option.bind_some, run_payload, Option.bind_some, run_arguments]
  rfl

theorem prefix_steps {base target : Word} {branch : BitVec 32} {s : State}
    (entry : Entry base target branch s) : Steps (wrapper base branch) s (atCall s) := by
  obtain ⟨_, _, _, _, _, run⟩ := child_registers entry
  have running : (atCall s).status = .Running := run
  exact (wrapper_sequential base branch (prefixWords branch) s (atCall s) 0
    (prefix_sequential branch) (by change 25 ≤ 34; decide) (prefix_identity branch)
    (by simpa using entry.pc) entry.code (prefix_runs entry) running).1

theorem bl_steps {base target : Word} {branch : BitVec 32} {s : State}
    (entry : Entry base target branch s) : Step (wrapper base branch) (atCall s) (childState s target) := by
  let t := atCall s
  obtain ⟨_, _, _, _, _, hRun⟩ := child_registers entry
  have running : t.status = .Running := hRun
  have loaded : (wrapper base branch).CodeLoaded t.mem :=
    runWords_codeLoaded (prefixWords branch) s t (prefix_sequential branch).permitted entry.code (prefix_runs entry)
  have fetched : (wrapper base branch).fetch t.pc = some (.bl (target - (base + 100#64))) := by
    rw [call_pc entry]
    exact (wrapper_fetch base branch ⟨25, by decide⟩).trans entry.relocated.direct
  have step : Step (wrapper base branch) t ((wrapper base branch).evalInst (.bl (target - (base + 100#64))) t) :=
    .exec running (loaded_fetch_of_fetch loaded fetched)
  obtain ⟨inst, decoded, faithful⟩ := branch_step base target branch t (call_pc entry) entry.relocated
  have same : inst = .bl (target - (base + 100#64)) :=
    Option.some.inj (decoded.symm.trans entry.relocated.direct)
  subst inst
  change execInstWithSvc noSyscalls (.bl (target - (base + 100#64))) t = childState s target at faithful
  rw [← faithful]
  exact step

end Discv5.Reseed.ARM64
