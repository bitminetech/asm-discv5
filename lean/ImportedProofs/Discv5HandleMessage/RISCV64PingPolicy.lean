import ImportedProofs.Discv5HandleMessage.RISCV64PingRunService
import ImportedProofs.Discv5HandleMessage.RISCV64Policy

noncomputable section
namespace Discv5.OnPing.RISCV64
open SendMessage (Layout Input Word)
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
open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)
open SendMessage (Covers Every)

set_option maxRecDepth 38000
set_option maxHeartbeats 1900000

open HandleMessage.RISCV64 (Service Policy)

def dispatchPolicy (p : Placement) (_base : Address) (l : Layout) (i k : Input)
    (r r' : Request) (d : Table) (code : Address → Prop) (initial other : Machine)
    (c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code)))
    (c' : SendMessage.RISCV64.Context p l k (Reply.loan l (loan l code))) :
    Policy Trace where
  common := r' = r ∧ Comparable d c c' initial other
  aligned := fun e f => e = f
  released := fun e _ v w =>
    match e.answer with
      | none => Reply.Stable l (ramView p initial) (ramView p v) ∧ Reply.Stable l (ramView p other) (ramView p w)
      | some _ => SendMessage.Disclosure l i k (ramView p v) (ramView p w)
  timed := fun e f => ∀ cost : Trace → Nat, cost e = cost f

theorem policy_checked (p : Placement) (base : Address) (l : Layout) (i k : Input)
    (r r' : Request) (d : Table) (code : Address → Prop) (initial other : Machine)
    (c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code)))
    (c' : SendMessage.RISCV64.Context p l k (Reply.loan l (loan l code))) :
    (dispatchPolicy p base l i k r r' d code initial other c c').Checked
      (dispatchService p base l i r d code initial c)
      (dispatchService p base l k r' d code other c') := by
  intro left right shared e f v w a b
  obtain ⟨eq,same⟩ := shared
  subst r'
  have proof := HandleMessage.RISCV64.links.ping
  exact ⟨proof.publicTrace p base l i k r d code c c' initial other left right same e f v w a b,
    proof.disclosure p base l i k r d code c c' initial other left right same e f v w a b,
    proof.timing p base l i k r d code c c' initial other left right same e f v w a b⟩

end Discv5.OnPing.RISCV64
