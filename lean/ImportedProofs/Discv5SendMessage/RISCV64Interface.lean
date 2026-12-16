import ImportedProofs.Discv5SendMessage.RISCV64Protection

namespace Discv5.SendMessage.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {p : Placement} {s : Machine} {j : Nat} {code : Address → Prop}
open Discv5.Bucket.RISCV64 (stack pushState OrdinaryWordWrite Access)

open Crypto.Baseline (BorrowScope CallAccess DataRace borrow_accesses_race_free)

variable {c : Context p l i code} {initial t : Machine}

abbrev Peer (p : Placement) (loan : BorrowScope) :=
  Reseed.RISCV64.PeerWrite (PacketEncode.RISCV64.translation p loan.protected loan.exclusive) p.ordinary

def delegate {outer inner : BorrowScope} (loan : PacketEncode.Delegation outer inner)
    (e : Peer p outer) : Peer p inner where
  physical := e.physical
  byte := e.byte
  writable := e.writable
  apart q h := e.apart q (loan.read q h)
  outsideOwned h := e.outsideOwned (loan.write _ h)

/-- The caller supplies mappings, sizes and the scheduling environment for
    the entire invocation, including delegated cryptographic operations. -/
structure Interface (c : Context p l i code) (initial : Machine) : Prop where
  call : Invocation c initial
  scratch : (ramView p initial).read64 l.scratch.base = BitVec.ofNat 64 l.scratch.bytes
  offset : (ramView p initial).read64 (l.actions.base+8) = 24
  rights : Rights l (callerCode c.base).Contains p.readable p.writable p.executable
  ordinary : ∀ a, (scope l code).protected a → p.ordinary (p.physical a)
  schedule : ∃ outer : Nat → Option (Peer p (scope l code)),
    ∀ n, c.peer n = (outer n).map (delegate (encoder_delegation call.origin.v code 0))

def Accessible (_c : Context p l i code) (_initial : Machine) (es : List Event) :=
  ∀ e, Wrapper es e → Fetches e p.executable ∧
    Covers p.readable e.read ∧
    Covers p.writable e.write

theorem accessible {es} (g : Interface c initial) (run : Execution c initial es t) :
    Accessible c initial es :=
  wrapper_permissions g.call run g.rights

theorem encoder_access (g : Interface c initial) {e}
    (inside : CallAccess (PacketEncode.packetScope (l.encoder (selected i) 0) l.frame (encoderLoan l code)) e) :
    CallAccess (scope l code) e :=
  (encoder_delegation g.call.origin.v code 0).access inside

theorem no_alias (g : Interface c initial) {n e} (step : c.peer n = some e) :
    ∀ a, (scope l code).protected a → p.physical a ≠ e.physical := by
  obtain ⟨peer,h⟩ := g.schedule
  rw [h n] at step
  obtain ⟨x,_,rfl⟩ := Option.map_eq_some_iff.mp step
  exact x.apart

end Discv5.SendMessage.RISCV64
