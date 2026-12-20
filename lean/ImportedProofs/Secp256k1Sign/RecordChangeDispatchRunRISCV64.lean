import ImportedProofs.Secp256k1Sign.RecordChangePermitRISCV64

namespace Discv5.RecordChange.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState SamePermission copy_preserved_cell)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.RecordBuild (Input)
open Discv5.RecordBuild.Change

set_option maxRecDepth 38000
set_option maxHeartbeats 4400000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {r : Runtime layout ordinary}
    {p : Placement} {c : Copy.RISCV64.Placement} {m n k : RegisterMachine} {s t : CPU}
    {x : Input} {req : Request} {sk : Vector UInt8 32} {live : Addr → Prop}

open Discv5.EntrySet.RISCV64 (stateAddress)
attribute [local irreducible] applyArgs

def SetterSteps (r : Runtime layout ordinary) (tick : Nat) (m : RegisterMachine) (t : CPU)
    (b : Segment) (edge : Call) (k : RegisterMachine) :=
  ∃ u v, r.localRun tick m t .select u ∧
    r.localRun (tick + Segment.select.code.length) u (applyArgs selectEvent t) b v ∧
    r.callRun (tick + Segment.select.code.length + b.code.length) v edge k

structure EntryBoundary (r : Runtime layout ordinary) (p : Placement) (k : RegisterMachine) : Prop where
  platform : EntrySet.RISCV64.Boundary p k (r.initial.pc + relative .entry)
  separate : ∀ i < 2096, i < 496 ∨ 2040 ≤ i →
    ¬EntrySet.RISCV64.OwnsWrite p k (p.physical (stateAddress k + BitVec.ofNat 64 i))

theorem Running.entry_native {e : EntrySet.Entry} (h : Running r m t)
    (tick : Nat) (start : AfterSave r.initial t x (.entry e) sk)
    (access : EventAccess r false) (physical : ∀ q, p.physical q = layout.backing q)
    (visible : ∀ q, live q → layout.observed q)
    (grant : ∀ k, Running r k (toEntry r.initial.pc t) → EntryBoundary r p k) :
    ∃ k, SetterSteps r tick m t .entry .entry k ∧ Running r k (toEntry r.initial.pc t) ∧
      EntryTransit layout p r.initial t m k live := by
  have tag : kind t ≠ 4#64 := by
    have evt := start.event
    cases evt with
    | entry tag => rw [kind,tag];decide
    | endpoint _ impossible => cases impossible
  obtain ⟨u,selected,after⟩ := h.select_native tick start access
  obtain ⟨ip,mem,_,ev,_⟩ := dispatch_effect t r.initial.pc start.pc
  rw [if_neg tag] at ip
  have permit : SafeOperands (applyArgs selectEvent t) .entry := by
    intro a seen
    simp only [Segment.operands,List.mem_cons,List.not_mem_nil,or_false] at seen
    rw [start.regs.2.2.1] at ev
    rcases seen with rfl|rfl
    · rw [ev]
      exact after.read _ (access.2 rfl).1.1 (access.2 rfl).1.2
    · rw [ev]
      exact after.read _ (access.2 rfl).2.1 (access.2 rfl).2.2
  obtain ⟨v,args,ready⟩ := after.block (tick + Segment.select.code.length) .entry ip permit
  have address : (applyArgs entryArgs (applyArgs selectEvent t)).pc =
      r.initial.pc + BitVec.ofNat 64 (site .entry) := by
    rw [(entry_args _).1,ip,BitVec.add_assoc]
    rfl
  obtain ⟨k,call,run⟩ := ready.call (tick + Segment.select.code.length + Segment.entry.code.length)
    .entry address
  have actual : Running r k (toEntry r.initial.pc t) := run
  have bound := grant k actual
  have memory := (enter_entry t r.initial.pc start.pc tag).2.2.2.2.2.2.2.2
  exact ⟨k,⟨u,v,selected,args,call⟩,actual,h.mapped,
    mapped_frame h.mapped actual.mapped memory physical visible,actual.mapped,bound.platform,bound.separate⟩

structure EndpointBoundary (r : Runtime layout ordinary) (p : Placement) (k : RegisterMachine) : Prop where
  platform : SetEndpoint.RISCV64.Boundary p k (r.initial.pc + relative .endpoint)
  separate : ∀ i < 2096, i < 496 ∨ 2040 ≤ i →
    ¬SetEndpoint.RISCV64.OwnsPhysical p k (p.physical (stateAddress k + BitVec.ofNat 64 i))

theorem Running.endpoint_native (h : Running r m t)
    (tick : Nat) (start : AfterSave r.initial t x req sk)
    (isEndpoint : req.endpoint = true)
    (access : EventAccess r true) (physical : ∀ q, p.physical q = layout.backing q)
    (visible : ∀ q, live q → layout.observed q)
    (grant : ∀ k, Running r k (toEndpoint r.initial.pc t) → EndpointBoundary r p k) :
    ∃ k, SetterSteps r tick m t .endpoint .endpoint k ∧ Running r k (toEndpoint r.initial.pc t) ∧
      EndpointTransit layout p r.initial t m k live := by
  have tag : kind t = 4#64 := by
    have evt := start.event
    cases evt with
    | entry => contradiction
    | endpoint tag => exact tag
  obtain ⟨u,selected,after⟩ := h.select_native tick start access
  obtain ⟨ip,mem,_,ev,_⟩ := dispatch_effect t r.initial.pc start.pc
  rw [if_pos tag] at ip
  have permit : SafeOperands (applyArgs selectEvent t) .endpoint := by
    intro a seen
    simp [Segment.operands] at seen
  obtain ⟨v,args,ready⟩ := after.block (tick + Segment.select.code.length) .endpoint ip permit
  have address : (applyArgs endpointArgs (applyArgs selectEvent t)).pc =
      r.initial.pc + BitVec.ofNat 64 (site .endpoint) := by
    rw [(endpoint_args _).1,ip,BitVec.add_assoc]
    rfl
  obtain ⟨k,call,run⟩ := ready.call (tick + Segment.select.code.length + Segment.endpoint.code.length)
    .endpoint address
  have actual : Running r k (toEndpoint r.initial.pc t) := run
  have bound := grant k actual
  have memory := (enter_endpoint t r.initial.pc start.pc tag).2.2.2.2.2
  exact ⟨k,⟨u,v,selected,args,call⟩,actual,h.mapped,
    mapped_frame h.mapped actual.mapped memory physical visible,actual.mapped,bound.platform,bound.separate⟩

end Discv5.RecordChange.RISCV64
