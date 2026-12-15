import Proofs.Discv5ShellReceiveMacOSArm64Stub
import Proofs.Discv5ShellReceiveMacOSArm64Segment

namespace Discv5.ShellReceive.MacOS.ARM64
open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSockaddr.ARM64 (observe Observation)

def importSites (i : Image (BitVec 32)) : List (Address × BitVec 32) :=
  let sites (link : Address) (words : List (BitVec 32)) : List (Address × BitVec 32) :=
    words.zipIdx.map fun (word, index) => (link + BitVec.ofNat 64 (4 * index), word)
  sites i.trampoline i.trampolineCode ++
    (if i.eager then [] else sites i.helper (i.helperCode.take 2) ++ sites armCommon armCommonCode)

def importCodeValid (i : Image (BitVec 32)) : Bool :=
  (importSites i).all (fun (_, raw) => (decode raw).isSome)

set_option maxRecDepth 5000 in
private theorem import_code_check : armImages.all importCodeValid = true := by decide +kernel

theorem import_decodes {i : Image (BitVec 32)} (image : i ∈ armImages)
    {address : Address} {word : BitVec 32} (site : (address, word) ∈ importSites i) :
    ∃ ins, decode word = some ins := by
  have found := List.all_eq_true.mp (List.all_eq_true.mp import_code_check i image) _ site
  cases outcome : decode word with
  | none => simp [outcome] at found
  | some ins => exact ⟨ins, rfl⟩

/-- The lazy helper reads the 32-bit bind index as PC-relative data. -/
def importObserve (ins : Instr) (s : State) : Observation :=
  match ins with
  | .ldrLit .W32 false _ offset => ⟨s.pc,some (s.pc + offset,4),none⟩
  | _ => observe ins s

theorem ordinary_observation {ins : Instr} (supported : supportedKind ins = true) (s : State) :
    importObserve ins s = observe ins s := by
  cases ins <;> first | rfl | contradiction

/-- The local dyld stub and helper observe precisely the linked instruction
words; the helper literal occupies a data word and is read by LDR. -/
inductive ImportedExec (base slide : Address) (i : Image (BitVec 32)) :
    State → List Observation → State → Prop where
  | done (s : State) : ImportedExec base slide i s [] s
  | step {s t : State} {trace : List Observation} {address : Address} {word : BitVec 32}
      {ins : Instr} (site : (address, word) ∈ importSites i)
      (live : s.status = .Running) (pc : s.pc = address + slide)
      (dec : decode word = some ins)
      (loaded : (linkedProgram base).fetchMem s.mem s.pc = some ins)
      (rest : ImportedExec base slide i ((linkedProgram base).evalInst ins s) trace t) :
      ImportedExec base slide i s (importObserve ins s :: trace) t

theorem import_retire {base slide : Address} {i : Image (BitVec 32)}
    {s t : State} {trace : List Observation} {address : Address} {word : BitVec 32} {ins : Instr}
    (site : (address, word) ∈ importSites i)
    (live : s.status = .Running) (pc : s.pc = address + slide)
    (dec : decode word = some ins)
    (aligned : s.pc.toNat % 4 = 0) (execute : s.mem.canExec s.pc 4 = true)
    (contents : s.mem.read32 s.pc = word)
    (rest : ImportedExec base slide i ((linkedProgram base).evalInst ins s) trace t) :
    ImportedExec base slide i s (importObserve ins s :: trace) t := by
  have external : (linkedProgram base).externAt? s.pc = none := rfl
  have fetched : (linkedProgram base).fetchMem s.mem s.pc = some ins := by
    simp only [Program.fetchMem, external, Option.isSome_none, Bool.false_eq_true, if_false,
      aligned, execute, Bool.not_true, contents, ne_self_iff_false, dec]
  exact .step site live pc dec fetched rest

end Discv5.ShellReceive.MacOS.ARM64
