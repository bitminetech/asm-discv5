import ImportedProofs.Discv5LookupStart.RISCV64Stream
noncomputable section

namespace Discv5.LookupStart.RISCV64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.RISCV64
open SendMessage (Layout)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

def InScan (p : Placement) (l : Layout) (i : Input) (book : Directory) (d : SendMessage.Input) (code : Address → Prop) (initial : Machine) (k : Fin 4) (n : Nat) (s : Machine) :=
  Scanned l i book d (reserve l code) k n (ramView p s) ∧
  Mutation l (lookupArea l k) (ramView p initial) (ramView p s)

def Inv (p : Placement) (base : Address) (l : Layout) (i : Input) (book : Directory) (d : SendMessage.Input) (code : Address → Prop) (initial : Machine) : Phase → Machine → Prop
  | .entry, s => s = initial
  | .search n, s =>
    Search p base l code initial n (sitePC base (lookupPC n)) s ∧
    Before l i book d code (source initial) (ramView p s) ∧
    LookupAdvance.Unchanged l (ramView p initial) (ramView p s)
  | .occupied j, s =>
    Search p base l code initial j.val (sitePC base 23) s ∧
    Before l i book d code (source initial) (ramView p s) ∧
    LookupAdvance.Unchanged l (ramView p initial) (ramView p s)
  | .finish, s => Pinned p base l code initial (sitePC base 30) s ∧ Outcome l i book d code (ramView p initial) (ramView p s) (reference i)
  | .found k, s =>
    Selected p base l code initial k (sitePC base 31) s ∧ vacant i = some k ∧
    Before l i book d code (source initial) (ramView p s) ∧
    LookupAdvance.Unchanged l (ramView p initial) (ramView p s)
  | .cleared k, s =>
    Selected p base l code initial k (sitePC base 34) s ∧
    Prepared l i book d code k (source initial) (ramView p s) ∧
    Mutation l (lookupArea l k) (ramView p initial) (ramView p s)
  | .copied k, s =>
    Selected p base l code initial k (sitePC base 38) s ∧
    Prepared l i book d code k (lookupArea l k).base (ramView p s) ∧
    Mutation l (lookupArea l k) (ramView p initial) (ramView p s)
  | .scan k n, s =>
    Scan p base l code initial k n (sitePC base (nodesPC n)) s ∧ InScan p l i book d code initial k n s
  | .insert k n, s => Scan p base l code initial k n (sitePC base 48) s ∧ InScan p l i book d code initial k n s
  | .next k n, s => Scan p base l code initial k n (sitePC base 52) s ∧ InScan p l i book d code initial k (n+1) s
  | .leave, s => Pinned p base l code initial (sitePC base 58) s ∧ Outcome l i book d code (ramView p initial) (ramView p s) (reference i)
  | .done, s => Returned initial s ∧ Outcome l i book d code (ramView p initial) (ramView p s) (reference i) ∧
    ∀ q, code q → (ramView p s).read8 q = (ramView p initial).read8 q

end Discv5.LookupStart.RISCV64
