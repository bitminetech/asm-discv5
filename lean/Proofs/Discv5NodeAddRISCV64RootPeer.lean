import Proofs.Discv5NodeAddRISCV64RootScalar
import Proofs.Discv5NodeAddRISCV64PeerReplay

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline
open Discv5.LogDistance.RISCV64 (Machine Encoding)
open Discv5.Bucket.RISCV64 (Placement Access)

theorem NativeStep.source_pc {s t : Machine} {base : Address} {event : Access}
    (step : NativeStep base s event t) : s.regs.get? .PC = some event.pc := by
  cases step with
  | caller site member pc fetched decoded retired =>
    exact pc
  | endpoint actual =>
    cases actual with
    | next site member pc _ _ _ _ => exact pc
  | sameId actual =>
    cases actual with
    | next site member pc _ _ _ _ => exact pc
  | find actual _ =>
    cases actual with
    | caller site member pc _ _ _ _ => exact pc
    | callee site member pc _ _ _ _ => exact pc
  | fits call actual =>
    cases actual with
    | next site member pc _ _ _ _ => exact pc
  | lan actual =>
    cases actual with
    | next site member pc _ _ _ _ => exact pc
  | «prefix» actual =>
    cases actual with
    | next site member pc _ _ _ _ => exact pc
  | bucket actual =>
    cases actual with
    | next site member pc _ _ _ _ => exact pc
  | distance actual =>
    cases actual with
    | next site member pc _ _ _ _ => exact pc
  | count actual =>
    cases actual with
    | next site member pc _ _ _ _ => exact pc
  | zero actual =>
    cases actual with
    | next site member pc _ _ _ _ => exact pc
  | copy actual =>
    cases actual with
    | next site member pc _ _ _ _ => exact pc

theorem root_peer_step {p : Placement} {initial s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} {event : Access} (entry : Entry p initial base enr)
    (frame : Frame p initial s) (i : SiteIndex) (atPC : s.regs.get? .PC = some (sitePC base i))
    (grant : EventGranted p initial base event) (aligned : WordEventAligned event)
    (step : NativeStep base s event t) :
    ∀ peer byte, PeerOutside p initial base peer → NativeStep base (patch s peer byte) event (patch t peer byte) := by
  have fetched := actual_fetch entry frame i atPC
  have profile := entry.platform.profile s frame.1.1
  have decode := decoded s profile.1 profile.2 (listed i)
  obtain ⟨encoding,instr,rawFetch,rawDecode,rawRetire⟩ := step.retired.actual
  have enc := (EStateM.Result.ok.inj (fetched.symm.trans rawFetch)).1
  have encEq : (siteAt i).encoding = encoding := by
    cases left : (siteAt i).encoding <;> cases encoding <;> simp_all [Encoding.fetchResult]
  subst encoding
  have instrEq := (EStateM.Result.ok.inj (decode.symm.trans rawDecode)).1
  subst instr
  rw [← caller_native_retire (listed i)] at rawRetire
  have canonical := NativeStep.caller (siteAt i) (listed i) atPC fetched decode rawRetire
  have eq := step.event_deterministic canonical
  subst event
  exact (root_scalar_retirement entry i frame atPC grant aligned rawRetire).2.2

theorem SafeReplay.peer_of_root {p : Placement} {initial s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} {trace : List Access} (entry : Entry p initial base enr)
    (safe : SafeReplay p initial base s trace t)
    (root : ∀ e ∈ trace, (∃ i, e.pc = sitePC base i) ∧ WordEventAligned e) :
    PeerReplay p initial base s trace t := by
  induction safe with
  | done => exact .done _
  | next valid grant running step rest ih =>
    obtain ⟨⟨i,loc⟩,aligned⟩ := root _ List.mem_cons_self
    exact .next step (root_peer_step entry valid.2 i (loc ▸ step.source_pc) grant aligned step)
      (ih (fun e found => root e (List.mem_cons_of_mem _ found)))

theorem word_event_pure {event : Access} (read : event.read = none) (write : event.write = none) :
    WordEventAligned event := by
  constructor
  · simp [read]
  · simp [write]

theorem caller_word_read_grant {p : Placement} {s t : Machine} {base address : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (i : SiteIndex)
    (read : (observed t (sitePC base i) (siteAt i)).read = some (address,8))
    (write : (observed t (sitePC base i) (siteAt i)).write = none)
    (loans : SpanOf (Readable p s) address 8) (aligned : address.toNat % 8 = 0) :
    EventGranted p s base (observed t (sitePC base i) (siteAt i)) ∧
      WordEventAligned (observed t (sitePC base i) (siteAt i)) := by
  refine ⟨granted_caller entry i ?_ (by simp [write]),?_,by simp [write]⟩
  · intro a w same
    rw [read] at same
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj same)
    exact loans
  · intro a same
    rw [read] at same
    cases same
    exact aligned

theorem caller_word_write_grant {p : Placement} {s t : Machine} {base address : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (i : SiteIndex)
    (read : (observed t (sitePC base i) (siteAt i)).read = none)
    (write : (observed t (sitePC base i) (siteAt i)).write = some (address,8))
    (loans : SpanOf (Writable p s) address 8) (aligned : address.toNat % 8 = 0) :
    EventGranted p s base (observed t (sitePC base i) (siteAt i)) ∧
      WordEventAligned (observed t (sitePC base i) (siteAt i)) := by
  refine ⟨granted_caller entry i (by simp [read]) ?_,by simp [read],?_⟩
  · intro a w same
    rw [write] at same
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj same)
    exact loans
  · intro a same
    rw [write] at same
    cases same
    exact aligned

theorem caller_byte_write_grant {p : Placement} {s t : Machine} {base address : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (i : SiteIndex)
    (read : (observed t (sitePC base i) (siteAt i)).read = none)
    (write : (observed t (sitePC base i) (siteAt i)).write = some (address,1))
    (loan : Writable p s address) :
    EventGranted p s base (observed t (sitePC base i) (siteAt i)) ∧
      WordEventAligned (observed t (sitePC base i) (siteAt i)) := by
  refine ⟨granted_caller entry i (by simp [read]) ?_,by simp [read],by simp [write]⟩
  intro a w same k inside
  rw [write] at same
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj same)
  obtain rfl : k = 0 := by omega
  simpa using loan

theorem root_event_pc (s : Machine) (base : Address) (i : SiteIndex) :
    (observed s (sitePC base i) (siteAt i)).pc = sitePC base i := rfl

theorem PeerReplay.callerLocal {p : Placement} {initial s t u : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p initial base enr)
    (i : SiteIndex) (frame : Frame p initial s) (pc : s.regs.get? .PC = some (sitePC base i))
    (read : (observed s (sitePC base i) (siteAt i)).read = none)
    (write : (observed s (sitePC base i) (siteAt i)).write = none)
    (step : NativeStep base s (observed s (sitePC base i) (siteAt i)) t)
    {tail : List Access} (rest : PeerReplay p initial base t tail u) :
    PeerReplay p initial base s (observed s (sitePC base i) (siteAt i) :: tail) u :=
  .next step (root_peer_step entry frame i pc
    (granted_caller entry i (by simp [read]) (by simp [write])) (word_event_pure read write) step) rest

end Discv5.NodeAdd.RISCV64
