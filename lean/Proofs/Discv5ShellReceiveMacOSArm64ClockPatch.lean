import Proofs.Discv5ShellReceiveMacOSArm64ClockCut

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline

set_option maxRecDepth 8192

namespace Clock
open Discv5.ShellNow.ARM64.System

variable {s : State} {a api : Address}

theorem patch_loaded {p : Address} {ws : List (BitVec 32)} (h : Loaded ws p s.mem)
    (free : Apart a p (4*ws.length)) (b : BitVec 8) : Loaded ws p (patch s a b).mem := by
  intro i
  obtain ⟨aligned,exec,word⟩ := h i
  have safe : Apart a (sitePC p i.val) 4 := by
    intro j hj
    rw [sitePC,BitVec.add_assoc,← BitVec.ofNat_add]
    exact free _ (by have := i.isLt; omega)
  obtain ⟨perm,raw⟩ := patch_image_word (s := s) b safe
  exact ⟨aligned,perm.trans exec,raw.trans word⟩

theorem patch_entry (e : Entry .macos api s) (safe : Elsewhere s a) (b : BitVec 8) :
    Entry .macos api (patch s a b) := by
  refine ⟨patch_loaded e.main safe.code b,patch_loaded e.imported safe.stub b,e.running,
    e.mainValid,e.importValid,e.slotValid,?_,?_,?_,e.apiAligned,e.apiOutside,e.lower,e.stackAligned,
    ?_,?_,e.stackApart,?_,e.continuationAligned,e.continuationOutside⟩
  · exact (patch_readable s.mem a _ b 8 safe.pointer).trans e.readSlot
  · exact (patch_read64 _ _ _ b safe.pointer).trans e.address
  · exact (patch_allPerm _ _ _ b _ _).trans e.apiExecutable
  · exact (patch_readable s.mem a _ b 64 safe.scratch).trans e.stackRead
  · exact (patch_allPerm _ _ _ b _ _).trans e.stackWrite
  · exact (patch_allPerm _ _ _ b _ _).trans e.continuationExec

end Clock

end Discv5.ShellReceive.MacOS.ARM64
