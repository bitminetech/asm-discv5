import ImportedProofs.Secp256k1Sign.RecordChangeRoundARM64

namespace Discv5.RecordChange.ARM64

open Discv5.EntrySet.ARM64
open Discv5.RecordBuild (StateInput Input stateAt)
open Discv5.RecordBuild.Change
open Discv5.Baseline (Address)
open Arm64

set_option maxHeartbeats 4000000
set_option maxRecDepth 38000
attribute [local irreducible] toEntry toEndpoint


open Discv5.RecordBuild.ARM64 (statePtr)

def Progress (base : Address) (endpoint : Bool) (q s : State) (x : Input) (req : Request)
    (sk : Vector UInt8 32) (before saved : StateBytes) : Prop :=
    let t := afterSetter endpoint s
    let u := signingCall t
    t.sp = q.sp ∧ t.mem = s.mem ∧ Pointers q t ∧ t.status = .Running ∧
    ((full x req.writes = false ∧ t.pc = base + 120 ∧
        t.mem.canRead (t.readReg64 .x20 + 104) 8 = true ∧
        t.mem.canWrite (t.readReg64 .x20 + 104) 8 = true ∧
        Dock base t u ∧
        BuildStart x req sk before saved u.mem (statePtr u)) ∨
     (full x req.writes = true ∧ t.pc = base + 168 ∧
        Rejection x req sk before saved (window t.mem.read8 (t.readReg64 .x20))))

variable {s t u v : State} {x : Input} {req : Request} {sk other : Vector UInt8 32}
    {live keep : Address → Prop} {e : EntrySet.Entry}

def WritableSeq (m : Memory) (a : Address) :=
  m.canRead (a + 104) 8 = true ∧ m.canWrite (a + 104) 8 = true

private theorem span_access {m n : Memory} {a : Address} {k : Nat}
    (frame : ∀ i < k, n.cells (a + BitVec.ofNat 64 i) = m.cells (a + BitVec.ofNat 64 i)) :
    n.canRead a k = m.canRead a k ∧ n.canWrite a k = m.canWrite a k := by
  have hold (p : Option Arm64.Perm → Bool) :
      n.allPerm p a k = m.allPerm p a k ∧ n.allNoLazyFree a k = m.allNoLazyFree a k := by
    induction k generalizing a with
    | zero => exact ⟨rfl,rfl⟩
    | succ k ih =>
      have here : n.cells a = m.cells a := by simpa using frame 0 (by omega)
      have tail := ih (a := a+1#64) (fun i hi => by
        simpa only [BitVec.add_assoc,BitVec.ofNat_add,BitVec.add_comm 1#64] using frame (i+1) (by omega))
      simp only [Memory.allPerm,Memory.allNoLazyFree,Memory.perm,Memory.isLazyFree,here,tail.1,tail.2,and_self]
  simp only [Memory.canRead,Memory.canWrite,(hold (·.r)).1,(hold (·.r)).2,
    (hold (fun p => p.w && !p.x)).1,and_self]

theorem WritableSeq.kept {m n : Memory} {a : Address}
    (access : WritableSeq m a)
    (frame : ∀ i < 8, n.cells (a + 104 + BitVec.ofNat 64 i) = m.cells (a + 104 + BitVec.ofNat 64 i)) :
    WritableSeq n a := by
  rw [WritableSeq,(span_access frame).1,(span_access frame).2]
  exact access

theorem EntryRound.launch {snapshot tr}
    (loan : EntryLoan s x e sk live)
    (r : EntryRound s t v x e sk snapshot tr)
    (access : WritableSeq s.mem (rootPtr s)) :
    Progress s.pc false t v x (.entry e) sk
      (stateAt s.mem (rootPtr s)) (window t.mem.read8 (tmpPtr s)) := by
  have resident := (loan.start r.save).2
  have prior : WritableSeq t.mem (rootPtr s) :=
    ⟨resident.canRead access.1,resident.canWrite access.2⟩
  have tag : kind t ≠ 4#64 := by
    have evt := r.start.event
    cases evt with
    | entry tag => rw [kind,tag];decide
    | endpoint _ impossible => cases impossible
  have read := resident.canRead loan.read
  rw [← r.start.regs.2.2.2.1] at read
  have key := resident.canRead loan.key
  rw [← r.start.regs.2.2.2.1] at key
  have value := resident.canRead loan.value
  rw [← r.start.regs.2.2.2.1] at value
  obtain ⟨_,_,arg,_,_,_,_,_,_,mem⟩ := enter_entry t s.pc r.start.pc tag read key value
  have pointer : stateAddress (toEntry t) = t.readReg64 .x20 := arg
  have ready : WritableSeq (toEntry t).mem (stateAddress (toEntry t)) := by
    rw [mem,pointer,r.start.regs.2.2.2.2.1];exact prior
  have grant : WritableSeq v.mem (v.readReg64 .x20) := by
    rw [r.returned.pointers.root,← pointer]
    apply ready.kept
    intro j hj
    have frame := (_root_.ARM64.discv5_entry_set.equal.reference _ _ _ r.entered.entry r.run).2.2.2.2
    simpa only [BitVec.ofNat_add,← BitVec.add_assoc] using
      frame _ (r.entered.apart (104+j) (by omega))
        (off_table r.entered.fits (104+j) (by omega) (by omega))
  exact r.returned.advance grant.1 grant.2 r.decision (fun _ _ => rfl)

theorem EndpointRound.launch {snapshot tr}
    (loan : EndpointLoan s x req sk live)
    (r : EndpointRound s t v x req sk snapshot tr)
    (access : WritableSeq s.mem (rootPtr s)) :
    Progress s.pc true t v x req sk
      (stateAt s.mem (rootPtr s)) (window t.mem.read8 (tmpPtr s)) := by
  have resident := (loan.start r.save).2
  have prior : WritableSeq t.mem (rootPtr s) :=
    ⟨resident.canRead access.1,resident.canWrite access.2⟩
  have tag : kind t = 4#64 := by
    have evt := r.start.event
    cases evt with
    | entry => have contra := loan.endpoint; contradiction
    | endpoint tag => exact tag
  have read := resident.canRead loan.read
  rw [← r.start.regs.2.2.2.1] at read
  obtain ⟨_,_,arg,_,_,_,mem⟩ := enter_endpoint t s.pc r.start.pc tag read
  have pointer : stateAddress (toEndpoint t) = t.readReg64 .x20 := arg
  have ready : WritableSeq (toEndpoint t).mem (stateAddress (toEndpoint t)) := by
    rw [mem,pointer,r.start.regs.2.2.2.2.1];exact prior
  have grant : WritableSeq v.mem (v.readReg64 .x20) := by
    rw [r.returned.pointers.root,← pointer]
    apply ready.kept
    intro j hj
    have frame := (_root_.ARM64.discv5_set_endpoint.equal.reference _ _ _ r.entered.entry r.run).1.2.2.2.outside
    simpa only [BitVec.ofNat_add,← BitVec.add_assoc] using
      frame _ (r.entered.apart (104+j) (by omega))
        (off_table r.entered.fits (104+j) (by omega) (by omega))
  exact r.returned.advance grant.1 grant.2 r.decision (fun _ _ => rfl)

end Discv5.RecordChange.ARM64
