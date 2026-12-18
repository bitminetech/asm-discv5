import Proofs.Discv5ShellOpenRISCV64LinuxTraceSafe

namespace Discv5.ShellOpen.RISCV64.Linux

open Discv5.ShellOpen.Linux
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellReceive.RISCV64.Linux (Placement memoryView inRegions readGPR accesses operands
  RAM complete storePartial endpointPlacement EndpointObservation executeScalar prepare retire GPR Registers update agrees)
open Discv5.ShellReceive.RISCV64.Linux (Local StoreWidth ordinaryInstruction ArithmeticReady
  agreesNext agreesPC agreesWrite)

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine Site granulesAt)
open Discv5.ShellNow.LinuxRISCV64 (pc sp link)
open Discv5.ENREndpoint.RISCV64 (writeRAM)


def Apart (place : Placement) (a p : Address) (n : Nat) : Prop :=
  ∀ i < n, place.backing (p + BitVec.ofNat 64 i) ≠ a

def Away (place : Placement) (a : Address) (op : Option (Address × Nat)) : Prop :=
  op.elim True (fun (p, n) => Apart place a p n)

def CallAway (place : Placement) (a : Address) : Call → Prop
  | .socket .. | .close .. => True
  | .setOption _ _ _ _ p _ _ => Apart place a p 4
  | .bind _ _ p n _ => Apart place a p n.toNat
  | .name _ _ p len _ => Apart place a p 128 ∧ Apart place a len 4

def FetchAway (place : Placement) (a : Address) (groups : List (Address × Nat)) : Prop :=
  ∀ g ∈ groups, Apart place a g.1 g.2

def RaceFree (place : Placement) (a : Address) : Observation → Prop
  | .user _ fetch read write _ =>
    FetchAway place a fetch ∧ Away place a read ∧ Away place a write
  | .sockaddr event =>
    FetchAway place a event.fetches ∧ Away place a event.read ∧ Away place a event.write
  | .endpoint event =>
    FetchAway place a event.fetches ∧ Away place a event.read ∧ Away place a event.write
  | .trap _ fetch call => FetchAway place a fetch ∧ CallAway place a call

variable {place : Placement} {initial : Machine} {a p : Address} {n : Nat}

theorem readApart (peer : Peer place initial a) (loan : readLoan place initial p n) :
    Apart place a p n := fun i h => peerReadAway peer (loan i h).1

theorem writeApart (peer : Peer place initial a) (loan : writeLoan place initial p n) :
    Apart place a p n := fun i h eq => peer.2.1 ⟨_, (loan i h).1, eq⟩

theorem callApart (peer : Peer place initial a) {call : Call} (loan : CallLoan place initial call) :
    CallAway place a call := by
  cases call with
  | socket | close => trivial
  | setOption | bind => exact readApart peer loan
  | name => exact ⟨writeApart peer loan.1, writeApart peer loan.2.2⟩

theorem fetchApart (peer : Peer place initial a) {groups} (loan : FetchLoan place initial groups) :
    FetchAway place a groups := by
  intro group member i hi
  obtain ⟨region, code, inside⟩ := (loan group member i hi).1
  exact peer.2.2 _ ⟨region, by simp [stableRegions, code], inside⟩

theorem eventApart (peer : Peer place initial a) {event} (grant : TraceGrant place initial event) :
    RaceFree place a event := by
  have reads {op} (loan : ReadAccess place initial op) : Away place a op := by
    cases op with
    | none => trivial
    | some pair => obtain ⟨p, n⟩ := pair; exact readApart peer loan
  have writes {op} (loan : WriteAccess place initial op) : Away place a op := by
    cases op with
    | none => trivial
    | some pair => obtain ⟨p, n⟩ := pair; exact writeApart peer loan
  cases event with
  | trap => exact ⟨fetchApart peer grant.1, callApart peer grant.2⟩
  | user | sockaddr | endpoint =>
    exact ⟨fetchApart peer grant.1, reads grant.2.1, writes grant.2.2⟩


end Discv5.ShellOpen.RISCV64.Linux
