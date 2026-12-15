import Proofs.Discv5ShellReceiveMacOSArm64BinderBranch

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
open Discv5.Bucket.ARM64 (write64_bytes read64_write64_disjoint write_bytes_preserves_read)

structure Area (slide binder : Address) (i : Image (BitVec 32)) (s : State) : Prop where
  aligned : s.spAligned = true
  left : s.mem.canWrite (s.sp-16) 8 = true
  right : s.mem.canWrite (s.sp-16+8) 8 = true
  codeLeft : Separate slide i (s.sp-16)
  codeRight : Separate slide i (s.sp-16+8)
  readable : s.mem.canRead (armBinderSlot+slide) 8 = true
  pointer : s.mem.read64 (armBinderSlot+slide) = binder
  disjointLeft : ∀ j < 8, ¬Within (s.sp-16) 8 (armBinderSlot+slide+BitVec.ofNat 64 j)
  disjointRight : ∀ j < 8, ¬Within (s.sp-16+8) 8 (armBinderSlot+slide+BitVec.ofNat 64 j)

theorem Area.pointer_after (a : Area slide binder i s) (pc : s.pc = armCommon + slide)
    (aligned : slide &&& 0xfff#64 = 0) :
    (binderParcel s).mem.canRead (commonPointer s) 8 = true ∧
      (binderParcel s).mem.read64 (commonPointer s) = binder := by
  rw [(common_slides s slide pc aligned).2]
  let prep := s.writeReg64 (.gpr 17) (commonCookie s)
  let p := s.sp-16
  let m := (s.mem.write64 p (prep.readReg64 (.gpr 16))).write64 (p+8) (prep.readReg64 (.gpr 17))
  change m.canRead _ _ = _ ∧ m.read64 _ = _
  unfold m
  constructor
  · rw [write64_bytes,write64_bytes]
    exact write_bytes_preserves_read _ _ _ _ _ (write_bytes_preserves_read _ _ _ _ _ a.readable)
  · rw [read64_write64_disjoint _ _ _ _ a.disjointRight,
      read64_write64_disjoint _ _ _ _ a.disjointLeft]
    exact a.pointer

def binderState (binder : Address) (s : State) :=
  ((binderParcel s).writeReg64 (.gpr 16) binder).setPC binder

def commonTrace (slide sp : Address) : List Observation :=
  let pc := armCommon + slide
  [⟨pc,none,none⟩, ⟨pc+4,none,none⟩, ⟨pc+4+4,none,some (sp-16,16)⟩,
   ⟨pc+12,none,none⟩, ⟨pc+12+4,some (armBinderSlot+slide,8),none⟩, ⟨pc+12+4+4,none,none⟩]

theorem common_steps (base : Address) (a : Mapping slide i s.mem)
    (live : s.status = .Running) (pc : s.pc = armCommon + slide)
    (aligned : slide &&& 0xfff#64 = 0) (area : Area slide binder i s)
    (index : s.readReg64 (.gpr 16) = (BitVec.ofNat 32 i.bindIndex).zeroExtend 64) :
    ImportedExec base slide i s (commonTrace slide s.sp) (binderState binder s) ∧ BinderEntry slide binder i (binderState binder s) ∧
      (binderState binder s).status = .Running := by
  obtain ⟨readable,pointer⟩ := area.pointer_after pc aligned
  have entry := common_binder_entry base slide binder i s pc aligned index area.aligned area.left
    area.right readable pointer
  rw [common_execution base s binder area.aligned area.left area.right readable pointer] at entry
  have front := common_preparation base a live pc area.aligned area.left area.right
  let v := (binderParcel s).setPC (s.pc+12)
  have next : v.pc = armCommon + 12#64 + slide := by
    change s.pc + 12 = _
    rw [pc]
    change armCommon + slide + 12#64 = _
    ac_rfl
  have code : Mapping slide i v.mem := a.parcel area.codeLeft area.codeRight
  have tail := common_branch (s := v) base code live next readable pointer
  refine ⟨?_,entry,live⟩
  have slot : page v.pc + 0x5000 + 0x38 = armBinderSlot + slide :=
    (common_slides s slide pc aligned).2
  have trace := concat front tail
  rw [slot, show v.pc = s.pc + 12 by rfl, pc] at trace
  exact trace

end Binding

end Discv5.ShellReceive.MacOS.ARM64
