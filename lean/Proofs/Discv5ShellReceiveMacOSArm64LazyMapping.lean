import Proofs.Discv5ShellReceiveMacOSArm64Binder
import Proofs.Discv5ShellReceiveMacOSArm64Trampoline

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSockaddr.ARM64 (observe Observation)
open Discv5.Bucket.ARM64 (savePair)

set_option maxRecDepth 8000
set_option maxHeartbeats 2400000

namespace Binding

variable {base slide binder : Address} {i : Image (BitVec 32)} {s t u : State} {m : Memory}

structure Mapping (slide : Address) (i : Image (BitVec 32)) (m : Memory) : Prop where
  image : i ∈ armImages
  lazySlot : i.eager = false
  executable : ∀ address word, (address,word) ∈ importSites i →
    let pc := address + slide
    pc.toNat % 4 = 0 ∧ m.canExec pc 4 = true ∧ m.read32 pc = word

theorem Mapping.helper (a : Mapping slide i m) (j : Fin 2) :
    (i.helper + BitVec.ofNat 64 (4*j.val),i.helperCode[j.val]!) ∈ importSites i ∧
      decode i.helperCode[j.val]! = some (helperPath i)[j.val]! := by
  have all : armImages.all (fun i => decide (i.eager = false → ∀ j : Fin 2,
      (i.helper + BitVec.ofNat 64 (4*j.val),i.helperCode[j.val]!) ∈ importSites i ∧
        decode i.helperCode[j.val]! = some (helperPath i)[j.val]!)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all i a.image) a.lazySlot j

theorem Mapping.common (a : Mapping slide i m) (j : Fin 6) :
    (armCommon + BitVec.ofNat 64 (4*j.val),armCommonCode[j.val]!) ∈ importSites i ∧
      decode armCommonCode[j.val]! = some commonPath[j.val]! := by
  have all : armImages.all (fun i => decide (i.eager = false → ∀ j : Fin 6,
      (armCommon + BitVec.ofNat 64 (4*j.val),armCommonCode[j.val]!) ∈ importSites i)) = true := by
    decide +kernel
  have decoded : ∀ n : Fin 6, decode armCommonCode[n.val]! = some commonPath[n.val]! := by
    decide +kernel
  exact ⟨of_decide_eq_true (List.all_eq_true.mp all i a.image) a.lazySlot j,decoded j⟩

theorem retire_cons {address : Address} {word : BitVec 32} {ins : Instr} {o : Observation} {tr : List Observation}
    (a : Mapping slide i s.mem) (site : (address,word) ∈ importSites i)
    (dec : decode word = some ins) (live : s.status = .Running) (pc : s.pc = address + slide)
    (effect : (linkedProgram base).evalInst ins s = u)
    (access : importObserve ins s = o)
    (tail : ImportedExec base slide i u tr t) : ImportedExec base slide i s (o :: tr) t := by
  obtain ⟨align,exec,raw⟩ := a.executable address word site
  rw [← access]
  refine import_retire site live pc dec (pc.symm ▸ align) (pc.symm ▸ exec) (pc.symm ▸ raw) ?_
  rw [effect]
  exact tail

theorem concat {first last : List Observation}
    (left : ImportedExec base slide i s first u) (right : ImportedExec base slide i u last t) :
    ImportedExec base slide i s (first ++ last) t := by
  induction left with
  | done => exact right
  | step site live pc dec loaded _ ih => exact .step site live pc dec loaded (ih right)

end Binding

end Discv5.ShellReceive.MacOS.ARM64
