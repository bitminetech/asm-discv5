import Proofs.Discv5NodeAddRISCV64Native

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Access)

set_option maxRecDepth 50000
set_option maxHeartbeats 8000000

private structure SiteEvent where
  displacement : Address
  observe : Address → Machine → Access

private theorem shift_offset (base d : Address) (offset : Nat) :
    base - d + BitVec.ofNat 64 offset = base + (BitVec.ofNat 64 offset - d) := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (-d), ← BitVec.sub_eq_add_neg]

private theorem find_target (base : Address) :
    Discv5.NodeFind.RISCV64.target (childPC base .find) = childPC base .equal := by
  unfold Discv5.NodeFind.RISCV64.target childPC childOffset
  rw [BitVec.sub_sub]
  rfl

private def callerEvent (site : Discv5.LogDistance.RISCV64.Site) : SiteEvent :=
  ⟨BitVec.ofNat 64 site.offset - 0#64, fun base s =>
    observed s (base + BitVec.ofNat 64 site.offset) site⟩

private def endpointEvent (site : Discv5.LoadBE.RISCV64.Site) : SiteEvent :=
  ⟨BitVec.ofNat 64 site.offset - 1840#64, fun base s =>
    endpointAccess (Discv5.ENREndpoint.RISCV64.observe (childPC base .endpoint) site s)⟩

private def equalEvent (site : Discv5.LoadBE.RISCV64.Site) : SiteEvent :=
  ⟨BitVec.ofNat 64 site.offset - 7616#64, fun base s =>
    findAccess (Discv5.NodeFind.RISCV64.childAccess (Discv5.Model.ByteEqual.RISCV64.observe (childPC base .equal) site s))⟩

private def findEvent (site : Discv5.LogDistance.RISCV64.Site) : SiteEvent :=
  ⟨BitVec.ofNat 64 site.offset - 784#64, fun base s =>
    findAccess (Discv5.NodeFind.RISCV64.observed s (childPC base .find + BitVec.ofNat 64 site.offset) site)⟩

private def fitsEvent (site : Discv5.LogDistance.RISCV64.Site) : SiteEvent :=
  ⟨BitVec.ofNat 64 site.offset - 320#64, fun base s =>
    Discv5.IPFits.RISCV64.observed s (childPC base .fits + BitVec.ofNat 64 site.offset) site⟩

private def lanEvent (site : Discv5.LoadBE.RISCV64.Site) : SiteEvent :=
  ⟨BitVec.ofNat 64 site.offset - 560#64, fun base s =>
    lanAccess (Discv5.IPLAN.RISCV64.observe (lanCode base).base site s)⟩

private def prefixEvent (site : Discv5.LoadBE.RISCV64.Site) : SiteEvent :=
  ⟨BitVec.ofNat 64 site.offset - 384#64, fun base s =>
    prefixAccess (Discv5.Model.PrefixEqual.RISCV64.observe (prefixCode base).base site s)⟩

private def bucketEvent (site : Discv5.LogDistance.RISCV64.Site) : SiteEvent :=
  ⟨BitVec.ofNat 64 site.offset - 880#64, fun base s =>
    Discv5.Bucket.RISCV64.observed s (childPC base .bucket + BitVec.ofNat 64 site.offset) site⟩

private def distanceEvent (site : Discv5.LogDistance.RISCV64.Site) : SiteEvent :=
  ⟨BitVec.ofNat 64 site.offset - 7568#64, fun base s =>
    distanceAccess (Discv5.LogDistance.RISCV64.observe ((logCode base).base + BitVec.ofNat 64 site.offset) site (Discv5.LogDistance.RISCV64.loadAddress site s))⟩

private def countEvent (site : Discv5.LoadBE.RISCV64.Site) : SiteEvent :=
  ⟨BitVec.ofNat 64 site.offset - 656#64, fun base s =>
    countAccess (Discv5.Model.NodeCount.RISCV64.observe (childPC base .count) site s)⟩

private def zeroEvent (site : Discv5.LoadBE.RISCV64.Site) : SiteEvent :=
  ⟨BitVec.ofNat 64 site.offset - 7632#64, fun base s =>
    zeroAccess (Discv5.Zero.RISCV64.observe (childPC base .zero) (Discv5.StoreBE.RISCV64.pointer s) site)⟩

private def copyEvent (site : Discv5.LoadBE.RISCV64.Site) : SiteEvent :=
  ⟨BitVec.ofNat 64 site.offset - 7664#64, fun base s =>
    copyAccess (Discv5.Copy.RISCV64.observe (childPC base .copy + BitVec.ofNat 64 site.offset) site (Discv5.Copy.RISCV64.pointer s) (Discv5.Copy.RISCV64.sourcePointer s))⟩

private def eventSites : List SiteEvent :=
  (sites.map callerEvent) ++
    (Discv5.ENREndpoint.RISCV64.sites.map endpointEvent) ++
    (Discv5.Model.ByteEqual.RISCV64.sites.map equalEvent) ++
    (Discv5.NodeFind.RISCV64.sites.map findEvent) ++
    (Discv5.IPFits.RISCV64.sites.map fitsEvent) ++
    (Discv5.IPLAN.RISCV64.sites.map lanEvent) ++
    (Discv5.Model.PrefixEqual.RISCV64.sites.map prefixEvent) ++
    (Discv5.Bucket.RISCV64.sites.map bucketEvent) ++
    (Discv5.LogDistance.RISCV64.sites.map distanceEvent) ++
    (Discv5.Model.NodeCount.RISCV64.sites.map countEvent) ++
    (Discv5.Zero.RISCV64.sites.map zeroEvent) ++
    (Discv5.Copy.RISCV64.sites.map copyEvent)

private theorem unique_site_displacements : (eventSites.map (·.displacement)).Nodup := by decide +kernel

private theorem same_event_site {a b : SiteEvent} (aMem : a ∈ eventSites) (bMem : b ∈ eventSites)
    (same : a.displacement = b.displacement) : a = b := by
  have pair := List.pairwise_map.mp unique_site_displacements
  obtain ⟨i, hi, atI⟩ := List.mem_iff_getElem.mp aMem
  obtain ⟨j, hj, atJ⟩ := List.mem_iff_getElem.mp bMem
  have distinct := List.pairwise_iff_getElem.mp pair
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · have different := distinct i j hi hj lt
    rw [atI, atJ] at different
    exact (different same).elim
  · subst j
    exact atI.symm.trans atJ
  · have different := distinct j i hj hi gt
    rw [atI, atJ] at different
    exact (different same.symm).elim

private theorem retired_event {s t : Machine} {base : Address} {event : Access}
    (step : NativeStep base s event t) : ∃ key ∈ eventSites,
      s.regs.get? .PC = some (base + key.displacement) ∧ event = key.observe base s := by
  cases step with
  | caller site member pc _ _ _ =>
    refine ⟨callerEvent site,?_,?_,rfl⟩
    · have loan := List.mem_map_of_mem (f := callerEvent) member
      simp [eventSites,loan]
    · simpa only [callerEvent,BitVec.sub_zero] using pc
  | endpoint actual =>
    cases actual with
    | next site member pc _ _ _ _ rest =>
      cases rest
      refine ⟨endpointEvent site,?_,?_,rfl⟩
      · have loan := List.mem_map_of_mem (f := endpointEvent) member
        simp [eventSites,loan]
      · change s.regs.get? .PC = some (base - 1840#64 + BitVec.ofNat 64 site.offset) at pc
        rw [shift_offset] at pc
        exact pc
  | sameId actual =>
    cases actual with
    | next site member pc _ _ _ rest =>
      cases rest
      refine ⟨equalEvent site,?_,?_,rfl⟩
      · have loan := List.mem_map_of_mem (f := equalEvent) member
        simp [eventSites,loan]
      · change s.regs.get? .PC = some (base - 7616#64 + BitVec.ofNat 64 site.offset) at pc
        rw [shift_offset] at pc
        exact pc
  | find actual _ =>
    cases actual with
    | caller site member pc _ _ _ _ rest =>
      cases rest
      refine ⟨findEvent site,?_,?_,rfl⟩
      · have loan := List.mem_map_of_mem (f := findEvent) member
        simp [eventSites,loan]
      · change s.regs.get? .PC = some (base - 784#64 + BitVec.ofNat 64 site.offset) at pc
        rw [shift_offset] at pc
        exact pc
    | callee site member pc _ _ _ _ rest =>
      cases rest
      rw [find_target] at pc ⊢
      refine ⟨equalEvent site,?_,?_,rfl⟩
      · have loan := List.mem_map_of_mem (f := equalEvent) member
        simp [eventSites,loan]
      · change s.regs.get? .PC = some (base - 7616#64 + BitVec.ofNat 64 site.offset) at pc
        rw [shift_offset] at pc
        exact pc
  | fits _ actual =>
    cases actual with
    | next site member pc _ _ _ _ rest =>
      cases rest
      refine ⟨fitsEvent site,?_,?_,rfl⟩
      · have loan := List.mem_map_of_mem (f := fitsEvent) member
        simp [eventSites,loan]
      · change s.regs.get? .PC = some (base - 320#64 + BitVec.ofNat 64 site.offset) at pc
        rw [shift_offset] at pc
        exact pc
  | lan actual =>
    cases actual with
    | next site member pc _ _ _ _ rest =>
      cases rest
      refine ⟨lanEvent site,?_,?_,rfl⟩
      · have loan := List.mem_map_of_mem (f := lanEvent) member
        simp [eventSites,loan]
      · have linked : (lanCode base).base = base - 560#64 := by
          unfold lanCode Discv5.IPFits.RISCV64.lanCode Discv5.IPFits.RISCV64.lanTarget childPC childOffset
          rw [BitVec.sub_sub]
          rfl
        rw [linked,shift_offset] at pc
        exact pc
  | «prefix» actual =>
    cases actual with
    | next site member pc _ _ _ rest =>
      cases rest
      refine ⟨prefixEvent site,?_,?_,rfl⟩
      · have loan := List.mem_map_of_mem (f := prefixEvent) member
        simp [eventSites,loan]
      · have linked : (prefixCode base).base = base - 384#64 := by
          unfold prefixCode Discv5.IPFits.RISCV64.prefixCode Discv5.IPFits.RISCV64.prefixTarget childPC childOffset
          rw [BitVec.sub_sub]
          rfl
        rw [linked,shift_offset] at pc
        exact pc
  | bucket actual =>
    cases actual with
    | next site member pc _ _ _ _ rest =>
      cases rest
      refine ⟨bucketEvent site,?_,?_,rfl⟩
      · have loan := List.mem_map_of_mem (f := bucketEvent) member
        simp [eventSites,loan]
      · change s.regs.get? .PC = some (base - 880#64 + BitVec.ofNat 64 site.offset) at pc
        rw [shift_offset] at pc
        exact pc
  | distance actual =>
    cases actual with
    | next site member pc _ _ _ _ rest =>
      cases rest
      refine ⟨distanceEvent site,?_,?_,rfl⟩
      · have loan := List.mem_map_of_mem (f := distanceEvent) member
        simp [eventSites,loan]
      · have linked : (logCode base).base = base - 7568#64 := by
          unfold logCode Discv5.Bucket.RISCV64.calleeCode Discv5.Bucket.RISCV64.target childPC childOffset
          rw [BitVec.sub_sub]
          rfl
        rw [linked,shift_offset] at pc
        exact pc
  | count actual =>
    cases actual with
    | next site member pc _ _ _ rest =>
      cases rest
      refine ⟨countEvent site,?_,?_,rfl⟩
      · have loan := List.mem_map_of_mem (f := countEvent) member
        simp [eventSites,loan]
      · change s.regs.get? .PC = some (base - 656#64 + BitVec.ofNat 64 site.offset) at pc
        rw [shift_offset] at pc
        exact pc
  | zero actual =>
    cases actual with
    | next site member pc _ _ _ _ _ rest =>
      cases rest
      refine ⟨zeroEvent site,?_,?_,rfl⟩
      · have loan := List.mem_map_of_mem (f := zeroEvent) member
        simp [eventSites,loan]
      · change s.regs.get? .PC = some (base - 7632#64 + BitVec.ofNat 64 site.offset) at pc
        rw [shift_offset] at pc
        exact pc
  | copy actual =>
    cases actual with
    | next site member pc _ _ _ _ rest =>
      cases rest
      refine ⟨copyEvent site,?_,?_,rfl⟩
      · have loan := List.mem_map_of_mem (f := copyEvent) member
        simp [eventSites,loan]
      · change s.regs.get? .PC = some (base - 7664#64 + BitVec.ofNat 64 site.offset) at pc
        rw [shift_offset] at pc
        exact pc

theorem NativeStep.event_deterministic {s t u : Machine} {base : Address} {a b : Access}
    (left : NativeStep base s a t) (right : NativeStep base s b u) : a = b := by
  obtain ⟨x,xMem,xPC,rfl⟩ := retired_event left
  obtain ⟨y,yMem,yPC,rfl⟩ := retired_event right
  have address := Option.some.inj (xPC.symm.trans yPC)
  have eq := same_event_site xMem yMem ((BitVec.add_right_inj base).mp address)
  cases eq
  rfl

theorem Replay.completion_suffix {base stop : Address} {s t u : Machine} {full pre : List Access}
    (run : Replay base stop s full t) (initial : Replay base stop s pre u)
    (finished : t.regs.get? .PC = some stop) :
    ∃ tail, Replay base stop u tail t ∧ full = pre ++ tail := by
  induction run generalizing pre u with
  | done =>
    cases initial with
    | done => exact ⟨[],.done _,rfl⟩
    | next running _ _ => exact (running finished).elim
  | next running step rest ih =>
    cases initial with
    | done => exact ⟨_,.next running step rest,rfl⟩
    | next _ other tail =>
      have sameEvent := step.event_deterministic other
      have sameState := step.retired.deterministic other.retired
      cases sameEvent
      cases sameState
      obtain ⟨later,remaining,events⟩ := ih tail finished
      exact ⟨later,remaining,congrArg (_ :: ·) events⟩

theorem Replay.completed_trace_eq {base stop : Address} {s t u : Machine} {a b : List Access}
    (first : Replay base stop s a t) (second : Replay base stop s b u)
    (finished : t.regs.get? .PC = some stop) (returned : u.regs.get? .PC = some stop) : a = b := by
  obtain ⟨tail, rest, split⟩ := first.completion_suffix second finished
  cases rest with
  | done => simpa only [List.append_nil] using split
  | next running _ _ => exact (running returned).elim

end Discv5.NodeAdd.RISCV64
