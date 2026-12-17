import ImportedProofs.Discv5LookupStart.ARM64Stream
namespace Discv5.LookupStart.ARM64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.ARM64
open SendMessage (Layout)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

def InScan (l : Layout) (i : Input) (book : Directory) (d : SendMessage.Input) (code : Address → Prop) (initial : State) (k : Fin 4) (n : Nat) (s : State) :=
  Scanned l i book d (reserve l code) k n s.mem ∧
  Mutation l (lookupArea l k) initial.mem s.mem

def Inv (l : Layout) (i : Input) (book : Directory) (d : SendMessage.Input) (code : Address → Prop) (initial : State) : Phase → State → Prop
  | .entry, s => s = initial
  | .search n, s =>
    Search l code initial n (sitePC initial.pc (lookupPC n)) s ∧
    Before l i book d code (source initial) s.mem ∧
    LookupAdvance.Unchanged l initial.mem s.mem
  | .occupied j, s =>
    Search l code initial j.val (sitePC initial.pc 18) s ∧
    Before l i book d code (source initial) s.mem ∧
    LookupAdvance.Unchanged l initial.mem s.mem
  | .finish, s => Pinned l code initial (sitePC initial.pc 25) s ∧ Outcome l i book d code initial.mem s.mem (reference i)
  | .found k, s =>
    Selected l code initial k (sitePC initial.pc 26) s ∧ vacant i = some k ∧
    Before l i book d code (source initial) s.mem ∧
    LookupAdvance.Unchanged l initial.mem s.mem
  | .cleared k, s =>
    Selected l code initial k (sitePC initial.pc 29) s ∧
    Prepared l i book d code k (source initial) s.mem ∧
    Mutation l (lookupArea l k) initial.mem s.mem
  | .copied k, s =>
    Selected l code initial k (sitePC initial.pc 33) s ∧
    Prepared l i book d code k (lookupArea l k).base s.mem ∧
    Mutation l (lookupArea l k) initial.mem s.mem
  | .scan k n, s =>
    Scan l code initial k n (sitePC initial.pc (nodesPC n)) s ∧ InScan l i book d code initial k n s
  | .insert k n, s => Scan l code initial k n (sitePC initial.pc 41) s ∧ InScan l i book d code initial k n s
  | .next k n, s => Scan l code initial k n (sitePC initial.pc 45) s ∧ InScan l i book d code initial k (n+1) s
  | .leave, s => Pinned l code initial (sitePC initial.pc 51) s ∧ Outcome l i book d code initial.mem s.mem (reference i)
  | .done, s => Returned initial s ∧ Outcome l i book d code initial.mem s.mem (reference i) ∧
    ∀ q, code q → s.mem.read8 q = initial.mem.read8 q

end Discv5.LookupStart.ARM64
