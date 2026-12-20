import ImportedProofs.Secp256k1Sign.RecordCryptoEventsRISCV64

namespace Discv5.RecordBuild.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Baseline (Region)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)
open Discv5.Copy.RISCV64 (Placement codeRegion)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 42000
set_option maxHeartbeats 3000000

variable {layout : TranslatedMemory} {p : Placement} {l : LinkLayout} {state work : Addr}
    {initial s t : CPU} {entered m u : RegisterMachine} {x : Input} {kind : Envelope}
    {tick : Nat} {plan : Policy layout p}


open Crypto.Baseline (BorrowScope Authority)
open Discv5.Hash.RISCV64 (wrappedAddress wrapperFrame keccak_hash_within)
open Discv5.IDSign.RISCV64 (Nested hashImage)
open Discv5.Reseed.RISCV64 (nativeObservation nativeCopyObservation)
variable {sk : Vector UInt8 32} {scope : BorrowScope} {authority : Authority}
  {schedule : MemorySchedule scope.protected} {c : Nested (linkedAddress l + relative l .sign)}
attribute [local irreducible] reference signature wire

def storeAccess (events : List Copy.RISCV64.Access) : Option StoreTrace → List Access
  | none => []
  | some (entry,zero) => entry ++ events.flatMap nativeCopyObservation ++ zero

theorem StoreSeen.covered {sig events storage}
    (h : StoreSeen layout p l state work x sig plan tick s m t u events storage)
    (visible : Visible layout p) :
    Covered layout (wrapperObservations s (slice l 69 5) ++ storeAccess events storage) := by
  cases h with
  | reject _ guard =>
    rw [storeAccess,List.append_nil]
    exact guard.within
  | release _ guard setup _ _ _ copy _ _ zero _ _ _ _ =>
    exact Covered.join guard.within (Covered.join (Covered.join setup.covered
      (copy.covered visible)) zero.within)

def productionAccess (xs : List RLPHeader.RISCV64.Access) (ys : List RLPBytes.RISCV64.Access)
    (body : List Copy.RISCV64.Access) (sites : SiteTrace) :=
  sites.1 ++ xs.flatMap headerAccess ++ sites.2.1 ++ ys.flatMap fieldAccess ++
    sites.2.2.1 ++ body.flatMap nativeCopyObservation

theorem ProductionSeen.covered {mem sig v f xs ys events sites}
    (h : ProductionSeen layout p l state work x sk mem sig initial entered plan tick s m v f xs ys events sites)
    (visible : Visible layout p) :
    Covered layout (productionAccess xs ys events sites) ∧ sites.2.2.2 = wrapperObservations v (slice l 69 5) := by
  cases h with
  | run setup header toSig encoded toBody copy _ _ _ _ _ _ =>
    exact ⟨Covered.join (Covered.join (Covered.join (Covered.join (Covered.join
      setup.covered (header.done.covered visible)) toSig.covered) (encoded.called.done.covered visible))
      toBody.covered) (copy.transfer.covered visible),rfl⟩

def closingAccess : Option TailEvents → Option (SiteTrace × Option StoreTrace) → List Access
  | some e, some (sites,storage) =>
      productionAccess e.header e.signatureBytes e.body sites ++ (sites.2.2.2 ++ storeAccess e.publish storage)
  | _, _ => []

theorem Closing.covered {mem tail obs}
    (h : Closing layout p l state work x sk mem initial entered plan tick s m t u tail obs)
    (visible : Visible layout p) : Covered layout (closingAccess tail obs) := by
  cases h with
  | failed => simp [closingAccess,Covered]
  | built _ run pub =>
    obtain ⟨built,guard⟩ := run.covered visible
    have finish := pub.covered visible
    rw [← guard] at finish
    exact built.join finish

theorem closing_public {a b : Option TailEvents}
    (equal : a.map TailEvents.observe = b.map TailEvents.observe)
    (obs : Option (SiteTrace × Option StoreTrace)) : closingAccess a obs = closingAccess b obs := by
  cases a <;> cases b <;> simp only [Option.map_none,Option.map_some,Option.some.injEq] at equal <;>
    try contradiction
  · rfl
  case some.some a b =>
    simp only [TailEvents.observe, Prod.mk.injEq] at equal
    obtain ⟨header,sig,body,_,store⟩ := equal
    have fields : a.signatureBytes.flatMap fieldAccess = b.signatureBytes.flatMap fieldAccess := by
      have eq := congrArg (List.flatMap (fun e => nativeCopyObservation ⟨e.1,e.2.1,e.2.2.1,e.2.2.2⟩)) sig
      simp only [List.flatMap_map] at eq
      exact eq
    cases obs with
    | none => rfl
    | some pair =>
      obtain ⟨_,_⟩ := pair
      simp only [closingAccess,productionAccess,header,fields,body,store]

end Discv5.RecordBuild.RISCV64
