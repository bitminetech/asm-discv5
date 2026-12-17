import ImportedProofs.Discv5OnNodes.Progress
import ImportedProofs.Discv5OnNodes.Origin
import ImportedProofs.Discv5OnNodes.Counter
import ImportedProofs.Discv5OnNodes.Closing

namespace Discv5.OnNodes
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords recordAddress EncodedTail)
open SendMessage (Word Layout)
open OnPong (Query describe shape first field number origin location counts Decoded SameId Agrees Matches)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000


open Arm64 (Memory)
open OnAddNode (Reader)
open LookupAdvance (Unchanged)
open OnPong (reserve borrow)

def response (i : Input) := receipt (chosen i) (reported i) i.now

def Scanned (l : Layout) (i : Input) (d : SendMessage.Input) (code : Word → Prop)
    (m : Memory) (r : Reader) (n : Memory) (cursor : Nat := stop i.query) :=
  ∃ amount, Loop l i (withUsed d amount) code r n ∧ Appended l d.used amount m n ∧ Trail l i m n cursor r amount

/-- The limit is stored only on the first reply. A later reply uses the
    original total, even if this packet reports a different one. -/
def Limited (l : Layout) (i : Input) (d : SendMessage.Input) (code : Word → Prop)
    (m : Memory) (r : Reader) (n : Memory) :=
  (∃ amount, Pending l i (withUsed d amount) code r n ∧ Appended l d.used amount m n) ∧
  n.read8 (requestPtr l i + 137) = (chosen i).seen ∧
  n.read8 (requestPtr l i + 138) = (response i).total ∧
  ∃ u a, Scanned l i d code m a u ∧
    (if (chosen i).total = 0 then
      Store l (reserve l code) u n (requestPtr l i + 138) 1 (num (limit (chosen i) (reported i)))
    else n = u)

def Counted (l : Layout) (i : Input) (d : SendMessage.Input) (code : Word → Prop)
    (m : Memory) (r : Reader) (n : Memory) :=
  (∃ amount, Pending l i (withUsed d amount) code r n ∧ Appended l d.used amount m n) ∧
  n.read8 (requestPtr l i + 137) = (response i).seen ∧
  n.read8 (requestPtr l i + 138) = (response i).total ∧
  ∃ u a, Limited l i d code m a u ∧
    Store l (reserve l code) u n (requestPtr l i + 137) 1 (num ((chosen i).seen.toNat + 1))

inductive Result (l : Layout) (i : Input) (d : SendMessage.Input) (code : Word → Prop)
    (m : Memory) : Memory → Prop where
  | rejected {n} (bad : accept i = none) (same : Unchanged l m n) : Result l i d code m n
  | extended {n r t} (data : Counted l i d code m r n)
      (more : (response i).extend = some (i.now + 1000))
      (store : Store l (reserve l code) n t (requestPtr l i + 128) 8 (i.now + 1000))
      (deadline : t.read64 (requestPtr l i + 128) = i.now + 1000)
      (queue : Appended l d.used (queued l d n).used m t) : Result l i d code m t
  | ended {n r u t} (data : Counted l i d code m r n)
      (done : (response i).extend = none)
      (setup : Unchanged l n u)
      (post : RequestEnd.Outcome l (directory l (closing l i d r n) d n)
        (queued l d n) (borrow l code) u t (RequestEnd.reference (closing l i d r n))) :
      Result l i d code m t

end Discv5.OnNodes
