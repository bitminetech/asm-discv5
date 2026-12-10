import Models.Discv5SetEndpointRISCV64Reference
import Models.Discv5SetEndpointRISCV64Replay

namespace Discv5.SetEndpoint.RISCV64
open Discv5.Baseline
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement)

/-- Public control-flow, address, and mapping inputs. Endpoint payload bytes
and existing table values are deliberately absent. -/
structure SamePublic (p q : Placement) (s t : Machine) : Prop where
  link : link s = link t
  stack : stackPointer s = stackPointer t
  state : stateAddress s = stateAddress t
  endpoint : endpointAddress s = endpointAddress t
  family : family p s = family q t
  port : port p s = port q t
  keys : (Discv5.EntrySet.RISCV64.oldEntries p s).map Discv5.EntrySet.Entry.key =
    (Discv5.EntrySet.RISCV64.oldEntries q t).map Discv5.EntrySet.Entry.key
  storeLayout : storePlacement p = storePlacement q

def publicCost (charge : Event → Nat) (trace : List Event) : Nat := (trace.map charge).sum

end Discv5.SetEndpoint.RISCV64
