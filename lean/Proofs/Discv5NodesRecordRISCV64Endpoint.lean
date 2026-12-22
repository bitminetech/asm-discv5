import Proofs.Discv5NodesRecordRISCV64Select
import Proofs.Discv5ENREndpointRISCV64Contract
import Proofs.Discv5NodesRecordEndpoint
import Proofs.Discv5NodeAddRISCV64EndpointLease

namespace Discv5.NodesRecord.RISCV64

open LeanRV64D Discv5.Baseline
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.NodeAdd.RISCV64 (endpointPlacement endpoint_kept)
open Discv5.ENREndpoint.RISCV64 (destination readEndpoint Owned)
open Discv5.OnAddNode (Published fields)
open Discv5.OnAddNode.RISCV64 (atBase field_view)

variable {l : Layout} {s : Machine} {p : Placement} {base : Address}

theorem endpoint_entry (v : l.Valid) (target : l.target = .riscv64)
    (pc : s.regs.get? .PC = some (childPC base .endpoint))
    (sp : s.regs.get? .x2 = some l.childSP)
    (ret : s.regs.get? .x1 = some (sitePC base 68))
    (src : s.regs.get? .x10 = some l.output.base) (dst : s.regs.get? .x11 = some l.endpointBuffer.base)
    (full : ∃ rf, ENREndpoint.RISCV64.agrees s rf)
    (image : ∀ i < ENREndpoint.RISCV64.imageBytes.length,
      (view p s).byteAt (childPC base .endpoint + BitVec.ofNat 64 i) = ENREndpoint.RISCV64.imageBytes[i]!)
    (valid : (ENREndpoint.RISCV64.code (childPC base .endpoint)).Valid)
    (aligned : (childPC base .endpoint).toNat % 4 = 0)
    (exec : p.executable (sitePC base 68))
    (outside : ¬(ENREndpoint.RISCV64.code (childPC base .endpoint)).Contains (sitePC base 68))
    (even : Sail.BitVec.access (sitePC base 68) 0 = 0#1)
    (ram : ENREndpoint.RISCV64.LinuxBoundary (endpointPlacement p s) (childPC base .endpoint)
      l.output.base l.endpointBuffer.base s) :
    ENREndpoint.RISCV64.Entry (endpointPlacement p s) s := by
  have pcEq : ENREndpoint.RISCV64.pc s = childPC base .endpoint := by
    simp [ENREndpoint.RISCV64.pc,pc]
  have srcEq : ENREndpoint.RISCV64.source s = l.output.base := by
    simp [ENREndpoint.RISCV64.source,src]
  have dstEq : ENREndpoint.RISCV64.destination s = l.endpointBuffer.base := by simp [ENREndpoint.RISCV64.destination,dst]
  have retEq : ENREndpoint.RISCV64.link s = sitePC base 68 := by
    simp [ENREndpoint.RISCV64.link,ret]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,⟨l.childSP,sp,?_⟩,?_,full,?_,?_,?_⟩
  · rw [pcEq,srcEq,dstEq]; exact ram
  · rw [pcEq]; exact image
  · rw [pcEq]; exact valid
  · rw [pcEq]; exact aligned
  · rw [srcEq]; exact Layout.endpoint_source v
  · rw [dstEq]; exact (Layout.endpoint_output v).1
  · rw [srcEq]; exact (Layout.aligned v).1
  · rw [dstEq]; exact Layout.endpoint_alignment v
  · rw [Layout.child_alignment v,target]; rfl
  · rw [pcEq]; exact pc
  · rw [retEq]; exact even
  · rw [pcEq,retEq]; exact outside
  · rw [retEq]; exact exec

open Discv5.ENREndpoint.RISCV64 in
private theorem stores_present (place : ENREndpoint.RISCV64.Placement) (u : Machine)
    (es : List Footprint) (a : Address) (h : u.mem[a.toNat]?.isSome) :
    (writeEvents place u es).mem[a.toNat]?.isSome := by
  induction es generalizing u with
  | nil => exact h
  | cons e es ih =>
    apply ih (storeEffect place u e.write)
    cases e.write with
    | none => exact h
    | some w => exact writeRAM_present u (place.backing w.virtual) w.width w.bytes a h

theorem endpoint_run (proof : Equal ENREndpoint.RISCV64.requirements) {r : ENRDecode.CheckedRecord}
    (src : ENREndpoint.RISCV64.source s = l.output.base) (dst : ENREndpoint.RISCV64.destination s = l.endpointBuffer.base)
    (published : Published (atBase (view p s) l.output.base) r)
    (normal : ∀ a, l.endpointBuffer.Contains a → p.ordinary (p.physical a))
    (entry : ENREndpoint.RISCV64.Entry (endpointPlacement p s) s) :
    let ep := ENREndpoint.reference (fields r)
    ∃ t events, ENREndpoint.RISCV64.Completed s t events ∧ events.length ≤ 32 ∧
      ENREndpoint.RISCV64.Kept s t ∧ Live p s t ∧
      t.regs.get? .x10 = some ep.1 ∧ readEndpoint (endpointPlacement p s) t l.endpointBuffer.base = ep.2 ∧
      ∀ a, ¬Owned (endpointPlacement p s) l.endpointBuffer.base a → t.mem[a.toNat]? = s.mem[a.toNat]? := by
  intro ep
  have term := proof.termination
  have ref := proof.reference
  have abi := proof.abi
  have safe := proof.memorySafety
  simp only [ENREndpoint.RISCV64.requirements] at term ref abi safe
  obtain ⟨t,events,done,bound,_⟩ := term _ s entry
  have kept := (abi _ s t events entry done).1
  have frame := (safe _ s t events entry done).2
  have result := (ref _ s t events entry done).1
  have same : (endpointPlacement p s).mapping = view p s := rfl
  rw [src,dst,same,field_view published] at result
  rw [dst] at frame
  refine ⟨t,events,done,bound,kept,⟨endpoint_kept (p := p) (s := s) ⟨.refl _,.same rfl⟩ kept,?_⟩,result.1,result.2,frame⟩
  constructor
  · intro physical metadata
    apply frame
    rintro ⟨a,hit,alias⟩
    exact metadata (alias ▸ normal a hit)
  · intro a h
    rw [(ENREndpoint.RISCV64.exact_completed entry done).1.memory]
    exact stores_present _ _ _ _ h

end Discv5.NodesRecord.RISCV64
