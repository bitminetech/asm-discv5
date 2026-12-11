import Proofs.Discv5NodeAddRISCV64RootPeer
import Proofs.Discv5NodeAddRISCV64Copy
import Proofs.Discv5NodeAddRISCV64EqualPrepare

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.SetEndpoint.RISCV64 (decodeGPR)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

inductive CopyPhase where
  | identifier | key | endpoint
  deriving DecidableEq

private def destinationSite : CopyPhase → SiteIndex
  | .identifier => ⟨89,by decide⟩
  | .key => ⟨93,by decide⟩
  | .endpoint => ⟨97,by decide⟩

private def sourceSite : CopyPhase → SiteIndex
  | .identifier => ⟨90,by decide⟩
  | .key => ⟨94,by decide⟩
  | .endpoint => ⟨98,by decide⟩

private def lengthSite : CopyPhase → SiteIndex
  | .identifier => ⟨91,by decide⟩
  | .key => ⟨95,by decide⟩
  | .endpoint => ⟨99,by decide⟩

private def callSite : CopyPhase → SiteIndex
  | .identifier => ⟨92,by decide⟩
  | .key => ⟨96,by decide⟩
  | .endpoint => ⟨100,by decide⟩

def CopyPhase.start : CopyPhase → Nat
  | .identifier => 248
  | .key => 260
  | .endpoint => 276

def CopyPhase.callOffset : CopyPhase → Nat
  | .identifier => 256
  | .key => 272
  | .endpoint => 286

def CopyPhase.offset : CopyPhase → Address
  | .identifier => 0
  | .key => 32
  | .endpoint => 72

def CopyPhase.source (phase : CopyPhase) (s : Machine) : Address :=
  match phase with
  | .identifier => enrBase s
  | .key => enrBase s + 32#64
  | .endpoint => (endpointBuffer s).base

def CopyPhase.length : CopyPhase → BitVec 12
  | .identifier | .endpoint => 32
  | .key => 33

private def displacement (phase : CopyPhase) : BitVec 21 :=
  match phase with
  | .identifier => -7920
  | .key => -7936
  | .endpoint => -7950

private theorem arguments {p : Placement} {s t : Machine} {base : Address} {phase : CopyPhase}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t)
    (pc : t.regs.get? .PC = some (sitePC base (destinationSite phase)))
    (slot : Address) (slotReg : t.regs.get? .x19 = some slot) :
    NativeStep base t (observed t (sitePC base (destinationSite phase)) (siteAt (destinationSite phase)))
      (registerStep base (destinationSite phase) t (.Regidx 10) (slot + phase.offset)) := by
  cases phase
  · change NativeStep _ _ _ (registerStep _ _ _ _ (slot + 0#64))
    rw [BitVec.add_zero]
    exact
      move_register entry frame (destinationSite .identifier) pc (.Regidx 19) (.Regidx 10) slot rfl slotReg
  · exact add_register_immediate entry frame (destinationSite .key) pc (.Regidx 19) (.Regidx 10) 32 slot rfl slotReg
  · exact add_register_immediate entry frame (destinationSite .endpoint) pc (.Regidx 19) (.Regidx 10) 72 slot rfl slotReg

private theorem address_arg {p : Placement} {s t : Machine} {base : Address} {phase : CopyPhase}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t)
    (pc : t.regs.get? .PC = some (sitePC base (sourceSite phase)))
    (enrReg : t.regs.get? .x9 = some (enrBase s)) (sp : t.regs.get? .x2 = some (localStack s).base) :
    NativeStep base t (observed t (sitePC base (sourceSite phase)) (siteAt (sourceSite phase)))
      (registerStep base (sourceSite phase) t (.Regidx 11) (phase.source s)) := by
  cases phase
  · exact move_register entry frame (sourceSite .identifier) pc (.Regidx 9) (.Regidx 11) _ rfl enrReg
  · exact add_register_immediate entry frame (sourceSite .key) pc (.Regidx 9) (.Regidx 11) 32 _ rfl enrReg
  · exact add_register_immediate entry frame (sourceSite .endpoint) pc (.Regidx 2) (.Regidx 11) 112 _ rfl sp

theorem following (base : Address) (a b : SiteIndex)
    (adjacent : (siteAt a).offset + (siteAt a).encoding.width = (siteAt b).offset) :
    fallPC base a = sitePC base b := by
  unfold fallPC sitePC
  rw [BitVec.add_assoc, ← BitVec.ofNat_add,adjacent]

def copyPrepareTrace (base : Address) (phase : CopyPhase) : List Discv5.Bucket.RISCV64.Access :=
  [destinationSite phase,sourceSite phase,lengthSite phase,callSite phase].map (quietEvent base)

theorem copy_prepared {p : Placement} {s t : Machine} {base slot : Address} {phase : CopyPhase}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t)
    (pc : t.regs.get? .PC = some (base + BitVec.ofNat 64 phase.start))
    (slotReg : t.regs.get? .x19 = some slot) (enrReg : t.regs.get? .x9 = some (enrBase s))
    (sp : t.regs.get? .x2 = some (localStack s).base) :
    ∃ u trace, (SafeReplay p s base t trace u ∧ PeerReplay p s base t trace u) ∧ trace.length = 4 ∧ Frame p s u ∧
      u.regs.get? .PC = some (childPC base .copy) ∧ u.regs.get? .x1 = some (resumePC base phase.callOffset) ∧
      u.regs.get? .x10 = some (slot + phase.offset) ∧ u.regs.get? .x11 = some (phase.source s) ∧
      u.regs.get? .x12 = some (phase.length.signExtend 64) ∧ u.mem = t.mem ∧
      (∀ r, r = .x2 ∨ r = .x9 ∨ r = .x18 ∨ r = .x19 → u.regs.get? r = t.regs.get? r) ∧
      trace = copyPrepareTrace base phase := by
  let a := registerStep base (destinationSite phase) t (.Regidx 10) (slot + phase.offset)
  let b := registerStep base (sourceSite phase) a (.Regidx 11) (phase.source s)
  let d := registerStep base (lengthSite phase) b (.Regidx 12) (phase.length.signExtend 64)
  have fa : Frame p s a := register_frame frame _ _ (by decide)
  have fb : Frame p s b := register_frame fa _ _ (by decide)
  have fd : Frame p s d := register_frame fb _ _ (by decide)
  have pa : a.regs.get? .PC = some (sitePC base (sourceSite phase)) :=
    (register_pc _ _ _ _ _).trans (congrArg some (following base _ _ (by cases phase <;> decide)))
  have pb : b.regs.get? .PC = some (sitePC base (lengthSite phase)) :=
    (register_pc _ _ _ _ _).trans (congrArg some (following base _ _ (by cases phase <;> decide)))
  have pd : d.regs.get? .PC = some (sitePC base (callSite phase)) :=
    (register_pc _ _ _ _ _).trans (congrArg some (following base _ _ (by cases phase <;> decide)))
  have start : t.regs.get? .PC = some (sitePC base (destinationSite phase)) := by
    cases phase <;> exact pc
  have first := arguments entry frame start slot slotReg
  have a9 : a.regs.get? .x9 = some (enrBase s) :=
    (register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans enrReg
  have a2 : a.regs.get? .x2 = some (localStack s).base :=
    (register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans sp
  have second := address_arg entry fa pa a9 a2
  have third := add_register_immediate entry fb (lengthSite phase) pb (.Regidx 0) (.Regidx 12) phase.length 0
    (by cases phase <;> rfl) rfl
  change NativeStep base b _ (registerStep base (lengthSite phase) b (.Regidx 12) (0#64 + phase.length.signExtend 64)) at third
  rw [BitVec.zero_add] at third
  obtain ⟨call, post, loc, link, mem⟩ := invoke entry fd (callSite phase) pd .copy (displacement phase)
    (by cases phase <;> rfl) (by cases phase <;> rfl) (by cases phase <;> rfl)
  let u := entered base .copy (siteAt (callSite phase)).offset d
  have linked : (siteAt (callSite phase)).offset = phase.callOffset := by cases phase <;> rfl
  have returned : u.regs.get? .x1 = some (resumePC base phase.callOffset) := link.trans (congrArg (fun offset => some (resumePC base offset)) linked)
  have b2 : b.regs.get? .x2 = some (localStack s).base :=
    (register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans a2
  have d2 : d.regs.get? .x2 = some (localStack s).base :=
    (register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans b2
  have u2 : u.regs.get? .x2 = some (localStack s).base := by
    unfold u entered
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
      read_put_other _ _ _ _ (by decide)]
    exact d2
  have safe := SafeReplay.callerLocal entry (destinationSite phase) frame sp start
    (by cases phase <;> rfl) (by cases phase <;> rfl) first
    (SafeReplay.callerLocal entry (sourceSite phase) fa a2 pa
      (by cases phase <;> rfl) (by cases phase <;> rfl) second
      (SafeReplay.callerLocal entry (lengthSite phase) fb b2 pb
        (by cases phase <;> rfl) (by cases phase <;> rfl) third
        (SafeReplay.callerLocal entry (callSite phase) fd d2 pd
          (by cases phase <;> rfl) (by cases phase <;> rfl) call
          (.done ⟨stack_at_depth entry (n := 144) (by decide) u2,post⟩))))
  have peer := PeerReplay.callerLocal entry (destinationSite phase) frame start
    (by cases phase <;> rfl) (by cases phase <;> rfl) first
    (PeerReplay.callerLocal entry (sourceSite phase) fa pa
      (by cases phase <;> rfl) (by cases phase <;> rfl) second
      (PeerReplay.callerLocal entry (lengthSite phase) fb pb
        (by cases phase <;> rfl) (by cases phase <;> rfl) third
        (PeerReplay.callerLocal entry (callSite phase) fd pd
          (by cases phase <;> rfl) (by cases phase <;> rfl) call (.done _))))
  refine ⟨u,_,⟨safe,peer⟩,rfl,post,loc,returned,?_,?_,?_,?_,?_,?_⟩
  · unfold u entered d b a
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
      register_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [registerStep,read_put_other _ _ _ _ (by decide)]
    exact read_put _ _ _
  · unfold u entered d b
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
      register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [registerStep,read_put_other _ _ _ _ (by decide)]
    exact read_put _ _ _
  · unfold u entered d
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    rw [registerStep,read_put_other _ _ _ _ (by decide)]
    exact read_put _ _ _
  · exact mem.trans ((register_memory _ _ _ _ _).trans
      ((register_memory _ _ _ _ _).trans (register_memory _ _ _ _ _)))
  · intro r preserved
    rcases preserved with rfl | rfl | rfl | rfl <;>
      unfold u entered d b a <;>
      rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
        register_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
        register_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
        register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]

  · cases phase <;> rfl

end Discv5.NodeAdd.RISCV64
