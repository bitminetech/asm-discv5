import Proofs.Discv5NodeAddRISCV64NativeEvent
import Proofs.Discv5NodeAddRISCV64Prologue
import Models.Discv5NodeAddRISCV64Contract

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement Access)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

def SafeAt (p : Placement) (initial current : Machine) : Prop :=
  stackSafe initial current ∧ Frame p initial current

inductive SafeReplay (p : Placement) (initial : Machine) (base : Address) :
    Machine → List Access → Machine → Prop where
  | done {s} (valid : SafeAt p initial s) : SafeReplay p initial base s [] s
  | next {s t u e tail} (valid : SafeAt p initial s) (grant : EventGranted p initial base e)
      (running : s.regs.get? .PC ≠ some (continuation initial)) (step : NativeStep base s e t)
      (rest : SafeReplay p initial base t tail u) : SafeReplay p initial base s (e :: tail) u

theorem SafeReplay.valid {p : Placement} {initial s t : Machine} {base : Address} {trace : List Access}
    (run : SafeReplay p initial base s trace t) : SafeAt p initial s := by
  cases run <;> assumption

theorem SafeReplay.replay {p : Placement} {initial s t : Machine} {base : Address} {trace : List Access}
    (run : SafeReplay p initial base s trace t) : Replay base (continuation initial) s trace t := by
  induction run with
  | done => exact .done _
  | next _ _ running step _ ih => exact .next running step ih

theorem SafeReplay.singleton {p : Placement} {initial s t : Machine} {base : Address} {event : Access}
    (left : SafeAt p initial s) (right : SafeAt p initial t)
    (grant : EventGranted p initial base event)
    (replay : Replay base (continuation initial) s [event] t) :
    SafeReplay p initial base s [event] t := by
  cases replay with
  | next running step rest =>
    cases rest
    exact .next left grant running step (.done right)

theorem SafeReplay.append {p : Placement} {initial s t u : Machine} {base : Address} {head tail : List Access}
    (left : SafeReplay p initial base s head t) (right : SafeReplay p initial base t tail u) :
    SafeReplay p initial base s (head ++ tail) u := by
  induction left with
  | done => exact right
  | next safe grant running step _ ih => exact .next safe grant running step (ih right)

theorem SafeReplay.prefixSafety {p : Placement} {original s t u : Machine} {base : Address}
    {whole part : List Access} (safe : SafeReplay p original base s whole t)
    (done : t.regs.get? .PC = some (continuation original))
    (replay : Replay base (continuation original) s part u) :
    SafeAt p original u ∧ (∀ e ∈ part, EventGranted p original base e) ∧
    (u.regs.get? .PC ≠ some (continuation original) → ∃ e v, NativeStep base u e v ∧ EventGranted p original base e) := by
  induction safe generalizing u part with
  | done valid =>
    cases replay with
    | done => exact ⟨valid,fun _ bad => (List.not_mem_nil bad).elim,fun continuing => (continuing done).elim⟩
    | next running => exact (running done).elim
  | next valid granted running actual rest ih =>
    cases replay with
    | done => exact ⟨valid,fun _ bad => (List.not_mem_nil bad).elim,fun _ => ⟨_,_,actual,granted⟩⟩
    | next _ observed tail =>
      have event := actual.event_deterministic observed
      have state := actual.retired.deterministic observed.retired
      cases event
      cases state
      obtain ⟨next,grants,progress⟩ := ih done tail
      exact ⟨next,fun e membership => by
        rcases List.mem_cons.mp membership with equal | remaining
        · exact equal.symm ▸ granted
        · exact grants e remaining,progress⟩

theorem stack_at_depth {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr)
    {n : Nat} (depth : n ≤ 256) (sp : t.regs.get? .x2 = some (stackPointer s - BitVec.ofNat 64 n)) :
    stackSafe s t := by
  have enough := entry.stackBelow
  have h : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  refine ⟨_,sp,?_⟩
  have below : BitVec.ofNat 64 n ≤ stackPointer s := by
    change (BitVec.ofNat 64 n).toNat ≤ (stackPointer s).toNat
    rw [h]
    omega
  rw [stack_nat entry,BitVec.toNat_sub_of_le below,h]
  omega

theorem granted_caller {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (i : SiteIndex)
    (reads : ∀ address width, (observed t (sitePC base i) (siteAt i)).read = some (address,width) →
      SpanOf (Readable p s) address width)
    (writes : ∀ address width, (observed t (sitePC base i) (siteAt i)).write = some (address,width) →
      SpanOf (Writable p s) address width) :
    EventGranted p s base (observed t (sitePC base i) (siteAt i)) := by
  refine ⟨?_,?_,?_⟩
  · intro a w e k hk
    have fetch := caller_granules_granted entry i e k hk
    exact ⟨fetch.1, fetch.2.1⟩
  · intro a w e k hk
    have data := reads a w e k hk
    exact ⟨data,(entry.platform.readGrant _ data).1⟩
  · intro a w e k hk
    have data := writes a w e k hk
    exact ⟨data,(entry.platform.writeGrant _ data).1⟩

theorem SafeReplay.callerData {p : Placement} {s t u final : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (i : SiteIndex)
    (frame : Frame p s t) (stack : t.regs.get? .x2 = some (localStack s).base)
    (atPC : t.regs.get? .PC = some (sitePC base i))
    (reads : ∀ a w, (observed t (sitePC base i) (siteAt i)).read = some (a,w) → SpanOf (Readable p s) a w)
    (writes : ∀ a w, (observed t (sitePC base i) (siteAt i)).write = some (a,w) → SpanOf (Writable p s) a w)
    (step : NativeStep base t (observed t (sitePC base i) (siteAt i)) u)
    {tail : List Access} (rest : SafeReplay p s base u tail final) :
    SafeReplay p s base t (observed t (sitePC base i) (siteAt i) :: tail) final :=
  .next ⟨stack_at_depth entry (n := 144) (by decide) stack,frame⟩
    (granted_caller entry i reads writes) (caller_running entry i atPC) step rest

theorem SafeReplay.callerLocal {p : Placement} {s t u final : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (i : SiteIndex)
    (frame : Frame p s t) (stack : t.regs.get? .x2 = some (localStack s).base)
    (atPC : t.regs.get? .PC = some (sitePC base i))
    (reads : (observed t (sitePC base i) (siteAt i)).read = none)
    (writes : (observed t (sitePC base i) (siteAt i)).write = none)
    (step : NativeStep base t (observed t (sitePC base i) (siteAt i)) u)
    {tail : List Access} (rest : SafeReplay p s base u tail final) :
    SafeReplay p s base t (observed t (sitePC base i) (siteAt i) :: tail) final :=
  .next ⟨stack_at_depth entry (n := 144) (by decide) stack,frame⟩ (granted_caller entry i
    (fun _ _ bad => by rw [reads] at bad; cases bad)
    (fun _ _ bad => by rw [writes] at bad; cases bad)) (caller_running entry i atPC) step rest

end Discv5.NodeAdd.RISCV64
