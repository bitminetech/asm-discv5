import ImportedProofs.Discv5HashRISCV64.Effects

namespace Discv5.Hash.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site)
set_option maxHeartbeats 3000000
set_option maxRecDepth 1000000

structure SameHashPublic (s t : CPU) : Prop where
  source : s.reg 10 = t.reg 10
  count : s.reg 11 = t.reg 11
  output : s.reg 12 = t.reg 12
  select : (s.reg 13 = 0) ↔ (t.reg 13 = 0)
  stack : s.reg 2 = t.reg 2
  continuation : s.reg 1 = t.reg 1

theorem SameHashPublic.frame {s t : CPU} (h : SameHashPublic s t) : wrapperFrame s = wrapperFrame t := by
  unfold wrapperFrame
  rw [h.stack]

theorem SameHashPublic.size {s t : CPU} (h : SameHashPublic s t) :
    (hashMessage s).bytes.size = (hashMessage t).bytes.size := by rw [message_size,message_size,h.count]

theorem SameHashPublic.kind {s t : CPU} (h : SameHashPublic s t) :
    digestKind (s.reg 13) = digestKind (t.reg 13) := by
  by_cases sha : s.reg 13 = 0
  · exact (if_pos sha).trans (if_pos (h.select.mp sha)).symm
  · exact (if_neg sha).trans (if_neg (fun right => sha (h.select.mpr right))).symm

theorem public_child_registers {linked : LinkedImage} {s t a b : CPU}
    (same : SameHashPublic s t) (left : DigestReady linked s a) (right : DigestReady linked t b) :
    a.reg 1 = b.reg 1 ∧ a.reg 2 = b.reg 2 ∧ a.reg 10 = b.reg 10 ∧ a.reg 11 = b.reg 11 ∧ a.pc = b.pc := by
  exact ⟨by rw [left.link,right.link,same.kind], by rw [left.stack,right.stack,same.frame],
    by rw [left.input,right.input,same.frame], by rw [left.output,right.output,same.output],
    by rw [left.pc,right.pc,same.kind]⟩

theorem sha_public {linked : LinkedImage} {s t a b : CPU}
    (same : SameHashPublic s t) (left : DigestReady linked s a) (right : DigestReady linked t b)
    (aEntry : CallerEntry (destination linked .sha) a (hashMessage s) 328)
    (bEntry : CallerEntry (destination linked .sha) b (hashMessage t) 328) :
    publicSHAObserve a (hashMessage s).bytes.size = publicSHAObserve b (hashMessage t).bytes.size := by
  obtain ⟨link,stack,input,output,pos⟩ := public_child_registers same left right
  have regs : PublicAgreement (publicRegs entryPublicRegs) a b := by
    refine ⟨pos,?_⟩
    intro r found
    have choices : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 10 ∨ r = 11 := by
      simpa [publicRegs,entryPublicRegs] using found
    rcases choices with rfl | rfl | rfl | rfl | rfl
    · simp [CPU.reg]
    · exact link
    · exact stack
    · exact input
    · exact output
  have payload : inputPayload a = inputPayload b := by
    unfold inputPayload
    rw [aEntry.offsetValue,bEntry.offsetValue,input]
    rfl
  unfold publicSHAObserve
  exact congrArg (fun e => e.flatMap nativeObservation)
    (caller_public_trace _ _ _ _ _ _ _ aEntry bEntry ⟨regs,same.size,payload⟩)

theorem keccak_public {linked : LinkedImage} {s t a b : CPU}
    {left right : KeccakVirtualCall (destination linked .keccak)}
    (same : SameHashPublic s t) (readyA : DigestReady linked s a) (readyB : DigestReady linked t b)
    (cpuA : left.cpu = a) (cpuB : right.cpu = b)
    (messageA : left.message = hashMessage s) (messageB : right.message = hashMessage t) :
    Crypto.Keccak256.RISCV64.observations left.code left.view =
      Crypto.Keccak256.RISCV64.observations right.code right.view := by
  obtain ⟨link,sp,input,output,_⟩ := public_child_registers same readyA readyB
  apply keccak_public_view
  constructor
  · exact (congrArg (fun s : CPU => s.reg 2#5) cpuA).trans (sp.trans (congrArg (fun s : CPU => s.reg 2#5) cpuB).symm)
  · exact (congrArg (fun s : CPU => s.reg 10#5) cpuA).trans (input.trans (congrArg (fun s : CPU => s.reg 10#5) cpuB).symm)
  · exact (congrArg (fun s : CPU => s.reg 11#5) cpuA).trans (output.trans (congrArg (fun s : CPU => s.reg 11#5) cpuB).symm)
  · exact (congrArg (fun s : CPU => s.reg 1#5) cpuA).trans (link.trans (congrArg (fun s : CPU => s.reg 1#5) cpuB).symm)
  · rw [messageA,messageB]
    rfl
  · rw [messageA,messageB]
    exact same.size

end Discv5.Hash.RISCV64

namespace Discv5.Hash.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
set_option maxHeartbeats 1400000

theorem DigestTrace.public_events {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {linked : LinkedImage} {s t a b u v : CPU} {footA footB : ChildFootprint}
    {schedule : HashSchedule layout ordinary linked s} {other : HashSchedule layout ordinary linked t}
    {m n first second : RegisterMachine} {events moreEvents}
    (same : SameHashPublic s t) (l : DigestReady linked s a) (r : DigestReady linked t b)
    (left : DigestTrace layout ordinary linked s schedule a footA m u events first)
    (right : DigestTrace layout ordinary linked t other b footB n v moreEvents second) :
    events = moreEvents := by
  cases left with
  | sha selected entry _ _ =>
    cases right with
    | sha _ otherEntry _ _ => exact sha_public same l r entry otherEntry
    | keccak _ rejected _ _ _ _ _ => exact False.elim (rejected (same.select.mp selected))
  | keccak k rejected message _ _ event _ =>
    cases right with
    | sha selected _ _ _ => exact False.elim (rejected (same.select.mpr selected))
    | keccak other _ otherMessage _ _ otherEvent _ =>
      rw [event,otherEvent]
      exact congrArg (fun trace => trace.flatMap nativeObservation)
        (keccak_public same l r rfl rfl message otherMessage)

def hashObservations (linked : LinkedImage) (s : CPU) (child : List Access) : List Access :=
  let branch := digestKind (s.reg 13)
  entryObservation linked s ++ linkObservation linked .copy ++
    (Discv5.Copy.RISCV64.publicTrace (destination linked .copy) (s.reg 11).toNat
      (wrapperFrame s + 136#64) (s.reg 10)).flatMap nativeCopyObservation ++
    argsObservation linked ++ selectorObservation linked ++ linkObservation linked branch ++
    child ++ resumeObservation linked branch ++ restoreObservation linked s ++ retObservation linked

theorem hash_observations_public {linked : LinkedImage} {s t : CPU} {a b : List Access}
    (same : SameHashPublic s t) (child : a = b) :
    hashObservations linked s a = hashObservations linked t b := by
  have prologue : prefixWrites s = prefixWrites t := by simp only [prefixWrites,same.frame]
  have restore : restoreObservation linked s = restoreObservation linked t := by
    simp only [restoreObservation,same.frame]
  simp only [hashObservations,entryObservation,prologue,same.source,same.count,same.frame,same.kind,child,restore]

end Discv5.Hash.RISCV64
