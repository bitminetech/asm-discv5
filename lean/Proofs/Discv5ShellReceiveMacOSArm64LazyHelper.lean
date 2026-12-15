import Proofs.Discv5ShellReceiveMacOSArm64LazyMapping
import Proofs.Discv5ENREndpointARM64Memory

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSockaddr.ARM64 (observe Observation)
open Discv5.Bucket.ARM64 (savePair)

set_option maxRecDepth 8000
set_option maxHeartbeats 2400000

namespace Binding

variable {base slide binder : Address} {i : Image (BitVec 32)} {s t u : State} {m : Memory}

open Discv5.Zero.ARM64 (Within)

def Separate (slide : Address) (i : Image (BitVec 32)) (p : Address) :=
  ∀ a word, (a,word) ∈ importSites i → ∀ j < 4, ¬Within p 8 (a+slide+BitVec.ofNat 64 j)

theorem Mapping.write (a : Mapping slide i m) {p : Address} (sep : Separate slide i p)
    (value : Address) : Mapping slide i (m.write64 p value) := by
  refine ⟨a.image,a.lazySlot,?_⟩
  intro address word site
  obtain ⟨align,permission,raw⟩ := a.executable address word site
  refine ⟨align,?_,Eq.trans (Discv5.ENREndpoint.ARM64.read32_same _ ?_) raw⟩
  · rw [Discv5.Bucket.ARM64.write64_bytes]
    unfold Memory.canExec
    rw [Discv5.Copy.ARM64.writeBytes_allPerm]
    exact permission
  · exact fun j hj => Discv5.Bucket.ARM64.write64_outside _ _ _ _ (sep address word site j hj)

def beforeCommon (i : Image (BitVec 32)) (slide : Address) (s : State) :=
  (s.writeReg64 (.gpr 16) ((BitVec.ofNat 32 i.bindIndex).zeroExtend 64)).setPC (armCommon+slide)

theorem helper_steps (base : Address) (a : Mapping slide i s.mem) (live : s.status = .Running)
    (pc : s.pc = i.helper + slide) (readable : s.mem.canRead (s.pc+8#64) 4 = true)
    (value : s.mem.read32 (s.pc+8) = BitVec.ofNat 32 i.bindIndex) :
    ImportedExec base slide i s
      [⟨s.pc,some (s.pc+8,4),none⟩,⟨s.pc+4,none,none⟩] (beforeCommon i slide s) := by
  let loaded := (s.writeReg64 (.gpr 16) ((BitVec.ofNat 32 i.bindIndex).zeroExtend 64)).advancePC
  let p := linkedProgram base
  have effect : p.evalInst (.ldrLit .W32 false (.gpr 16) 8) s = loaded := by
    change (if !(s.mem.canRead (s.pc + 8#64) 4) then _ else _) = _
    rw [readable]
    simp only [Bool.not_true,Bool.false_eq_true,if_false,Memory.readSized]
    rw [value]
    simp [loaded,State.writeReg]
  have branch : p.evalInst (.b (armCommon - (i.helper + 4))) loaded = beforeCommon i slide s := by
    have run := helper_execution p i s slide pc readable value
    simp only [helperPath,List.foldl_cons,List.foldl_nil,effect] at run
    exact run
  obtain ⟨f,d⟩ := a.helper 0
  obtain ⟨g,e⟩ := a.helper 1
  refine retire_cons a f d live ?_ effect rfl ?_
  · change s.pc = i.helper + 0#64 + slide
    rw [BitVec.add_zero,pc]
  refine retire_cons (s := loaded) a g e live ?_ branch rfl (.done _)
  change s.pc + 4#64 = i.helper + 4#64 + slide
  rw [pc]
  ac_rfl

end Binding

end Discv5.ShellReceive.MacOS.ARM64
