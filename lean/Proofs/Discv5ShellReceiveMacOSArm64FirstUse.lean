import Proofs.Discv5ShellReceiveMacOSArm64BinderReady

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSockaddr.ARM64 (observe Observation)
open Discv5.Bucket.ARM64 (savePair)

set_option maxRecDepth 8000
set_option maxHeartbeats 2400000

namespace Binding

variable {base slide binder : Address} {i : Image (BitVec 32)} {s t u : State} {m : Memory}

structure FirstUse (slide binder : Address) (i : Image (BitVec 32)) (s : State) : Prop where
  mapping : Mapping slide i s.mem
  aligned : slide &&& 0xfff#64 = 0
  live : s.status = .Running
  pc : s.pc = i.trampoline + slide
  pointer : s.mem.canRead (i.pointerSlot + slide) 8 = true ∧
    s.mem.read64 (i.pointerSlot + slide) = i.helper + slide
  writable : s.mem.canWrite (i.pointerSlot + slide) 8 = true
  literal : s.mem.canRead (i.helper + slide + 8#64) 4 = true ∧
    s.mem.read32 (i.helper + slide + 8) = i.helperCode[2]!
  area : Area slide binder i s

def helperState (slide : Address) (i : Image (BitVec 32)) (s : State) :=
  (s.writeReg64 (.gpr 16) (i.helper+slide)).setPC (i.helper+slide)

def beforeBinder (slide binder : Address) (i : Image (BitVec 32)) (s : State) :=
  binderState binder (beforeCommon i slide (helperState slide i s))

def Resolve (base slide binder api : Address) (i : Image (BitVec 32))
    (s : State) (tr : List Observation) (t : State) :=
  ∃ w, ImportedExec base slide i s tr w ∧ w.status = .Running ∧ BinderEntry slide binder i w ∧
    w.mem.canWrite (i.pointerSlot+slide) 8 = true ∧ t = binderReturn slide api i w

theorem Mapping.stub (a : Mapping slide i m) (n : Fin 3) :
    let pc := i.trampoline + BitVec.ofNat 64 (4*n.val) + slide
    pc.toNat % 4 = 0 ∧ m.canExec pc 4 = true ∧ m.read32 pc = i.trampolineCode[n.val]! := by
  have all : armImages.all (fun i => decide (∀ j : Fin 3,
      (i.trampoline + BitVec.ofNat 64 (4*j.val),i.trampolineCode[j.val]!) ∈ importSites i)) = true := by
    decide +kernel
  exact a.executable _ _ (of_decide_eq_true (List.all_eq_true.mp all i a.image) n)

def firstTrace (slide sp : Address) (i : Image (BitVec 32)) : List Observation :=
  let pc := i.helper + slide
  trampolineTrace slide i ++ [⟨pc,some (pc+8,4),none⟩,⟨pc+4,none,none⟩] ++ commonTrace slide sp

theorem first_use (base api : Address) (h : FirstUse slide binder i s) :
    let w := beforeBinder slide binder i s
    Resolve base slide binder api i s (firstTrace slide s.sp i) (binderReturn slide api i w) ∧
      (firstTrace slide s.sp i).length = 11 ∧
      (binderReturn slide api i w).mem.read64 (i.pointerSlot + slide) = api := by
  have front : ImportedExec base slide i s (trampolineTrace slide i) (helperState slide i s) :=
    trampoline_exact h.mapping.stub h.pointer h.mapping.image h.live h.aligned h.pc
  have values : armImages.all (fun i => decide (i.eager = false →
      i.helperCode[2]! = BitVec.ofNat 32 i.bindIndex)) = true := by decide +kernel
  have literal := h.literal.2.trans
    (of_decide_eq_true (List.all_eq_true.mp values i h.mapping.image) h.mapping.lazySlot)
  let v := helperState slide i s
  let w := beforeCommon i slide v
  have mid := helper_steps (s := v) base h.mapping h.live rfl h.literal.1 literal
  have area : Area slide binder i w :=
    ⟨h.area.aligned,h.area.left,h.area.right,h.area.codeLeft,h.area.codeRight,h.area.readable,
      h.area.pointer,h.area.disjointLeft,h.area.disjointRight⟩
  have index : w.readReg64 (.gpr 16) = (BitVec.ofNat 32 i.bindIndex).zeroExtend 64 := by
    simp [w,beforeCommon,State.readReg64,State.writeReg64,State.setPC,RegFile.read,RegFile.write]
  obtain ⟨tail,entry,live⟩ :=
    common_steps (s := w) base h.mapping h.live rfl h.aligned area index
  have run := concat (concat front mid) tail
  refine ⟨⟨_,run,live,entry,?_,rfl⟩,rfl,binder_resolves _ _ _ _⟩
  let prep := w.writeReg64 (.gpr 17) (commonCookie w)
  change ((w.mem.write64 (w.sp-16) (prep.readReg64 (.gpr 16))).write64
    (w.sp-16+8) (prep.readReg64 (.gpr 17))).canWrite _ 8 = true
  rw [Discv5.Bucket.ARM64.write64_bytes,Discv5.Bucket.ARM64.write64_bytes]
  unfold Memory.canWrite
  rw [Discv5.Copy.ARM64.writeBytes_allPerm,Discv5.Copy.ARM64.writeBytes_allPerm]
  exact h.writable

end Binding

end Discv5.ShellReceive.MacOS.ARM64
