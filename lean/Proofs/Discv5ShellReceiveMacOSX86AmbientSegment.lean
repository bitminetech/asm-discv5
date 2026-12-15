import Proofs.Discv5ShellReceiveMacOSX86Ambient
import Proofs.Discv5ShellReceiveMacOSX86FirstUse

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress continuation read_word_unchanged writeN_outside)
open Discv5.Action.X86_64 (Access)
open Discv5.ShellReceive.MacOS.Imports (Image intelImages)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)
open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns validError)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

set_option linter.unusedSimpArgs false

variable {s u v w : Cpu} {exports : String → Val} {process : ProcessView}
  {base stop : Val} {tr : List Access}

theorem instruction_ambient (i : Slot) (s : Cpu) (live : s.ms = none) :
    Ambient s (step (instruction i) s) := by
  have member : linkedSites[i.val]! ∈ linkedSites := by
    have inside : i.val < linkedSites.length := by rw [byte_geometry.2.1]; exact i.isLt
    rw [getElem!_pos linkedSites _ inside]
    exact List.getElem_mem inside
  have covered : peerCoverage (instruction i) = true :=
    List.all_eq_true.mp linked_peer_coverage _ member
  unfold peerCoverage at covered
  by_cases store : instruction i = bitsetAccess .bts
  · rw [store]
    exact (ambient_bits s live).1
  by_cases test : instruction i = bitsetAccess .bt
  · rw [test]
    exact (ambient_bits s live).2
  have recognized : (localForm? (instruction i).op).isSome = true := by
    simpa [store, test] using covered
  obtain ⟨⟨form⟩, _⟩ := Option.isSome_iff_exists.mp recognized
  exact ambient_local s (instruction i) form live

theorem Segment.ambient (h : Segment base stop s tr u) : Ambient s u := by
  induction h with
  | done => exact .refl _
  | ordinary slot live _ _ _ retired _ ih =>
    subst_vars
    exact (instruction_ambient slot _ live).trans ih

theorem import_form {i : Image UInt8} {pc : Val} {bytes : List UInt8} {ins : Instr}
    (image : i ∈ intelImages) (site : (pc,bytes,ins) ∈ importCode i) : LocalForm ins.op := by
  have all : intelImages.all (fun k => (importCode k).all
      (fun entry => (localForm? entry.2.2.op).isSome)) = true := by decide +kernel
  have yes := List.all_eq_true.mp (List.all_eq_true.mp all i image) _ site
  obtain ⟨⟨form⟩,_⟩ := Option.isSome_iff_exists.mp yes
  exact form

theorem ImportedExec.ambient {i : Image UInt8} (h : ImportedExec base i s tr u)
    (image : i ∈ intelImages) : Ambient s u := by
  induction h with
  | done => exact .refl _
  | step site live _ _ _ _ ih =>
    exact (ambient_local _ _ (import_form image site) live).trans ih

theorem Binding.Resolve.ambient {i : Image UInt8} {binder api : Val}
    (h : Binding.Resolve base binder api i s tr u) (image : i ∈ intelImages) : Ambient s u := by
  obtain ⟨w,run,_,_,rfl⟩ := h
  exact (run.ambient image).trans ⟨rfl,rfl,rfl,rfl⟩

end Discv5.ShellReceive.MacOS.X86_64
