import ImportedProofs.Discv5LookupStart.X86_64Stream
namespace Discv5.LookupStart.X86_64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.X86_64
open SendMessage (Layout)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

def InScan (l : Layout) (i : Input) (book : Directory) (d : SendMessage.Input) (code : Address → Prop) (initial : Cpu) (k : Fin 4) (n : Nat) (s : Cpu) :=
  Scanned l i book d (reserve l code) k n (byteView s.mem) ∧
  Mutation l (lookupArea l k) (byteView initial.mem) (byteView s.mem)

def Inv (l : Layout) (i : Input) (book : Directory) (d : SendMessage.Input) (code : Address → Prop) (initial : Cpu) : Phase → Cpu → Prop
  | .entry, s => s = initial
  | .search n, s =>
    Search l code initial n (sitePC initial.rip (lookupPC n)) s ∧
    Before l i book d code (source initial) (byteView s.mem) ∧
    LookupAdvance.Unchanged l (byteView initial.mem) (byteView s.mem)
  | .occupied j, s =>
    Search l code initial j.val (sitePC initial.rip 14) s ∧
    Before l i book d code (source initial) (byteView s.mem) ∧
    LookupAdvance.Unchanged l (byteView initial.mem) (byteView s.mem)
  | .finish, s => Pinned l code initial (sitePC initial.rip 21) s ∧ Outcome l i book d code (byteView initial.mem) (byteView s.mem) (reference i)
  | .found k, s =>
    Selected l code initial k (sitePC initial.rip 22) s ∧ vacant i = some k ∧
    Before l i book d code (source initial) (byteView s.mem) ∧
    LookupAdvance.Unchanged l (byteView initial.mem) (byteView s.mem)
  | .cleared k, s =>
    Selected l code initial k (sitePC initial.rip 25) s ∧
    Prepared l i book d code k (source initial) (byteView s.mem) ∧
    Mutation l (lookupArea l k) (byteView initial.mem) (byteView s.mem)
  | .copied k, s =>
    Selected l code initial k (sitePC initial.rip 29) s ∧
    Prepared l i book d code k (lookupArea l k).base (byteView s.mem) ∧
    Mutation l (lookupArea l k) (byteView initial.mem) (byteView s.mem)
  | .scan k n, s =>
    Scan l code initial k n (sitePC initial.rip (nodesPC n)) s ∧ InScan l i book d code initial k n s
  | .insert k n, s => Scan l code initial k n (sitePC initial.rip 35) s ∧ InScan l i book d code initial k n s
  | .next k n, s => Scan l code initial k n (sitePC initial.rip 39) s ∧ InScan l i book d code initial k (n+1) s
  | .leave, s => Pinned l code initial (sitePC initial.rip 45) s ∧ Outcome l i book d code (byteView initial.mem) (byteView s.mem) (reference i)
  | .done, s => Returned initial s ∧ Outcome l i book d code (byteView initial.mem) (byteView s.mem) (reference i) ∧
    ∀ q, code q → (byteView s.mem).read8 q = (byteView initial.mem).read8 q

end Discv5.LookupStart.X86_64
