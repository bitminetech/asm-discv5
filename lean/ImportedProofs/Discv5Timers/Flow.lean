import Proofs.Discv5TimersSelection
import ImportedProofs.Discv5RequestDispatch.Chain

namespace Discv5.Timers

open RequestDispatch

inductive Op where
  | enter
  | check (j : Nat)
  | retire (j : Nat)
  | nextRequest (j : Nat)
  | checkPing
  | armPing
  | scan (j : Nat)
  | testPeer
  | ping (j : Nat)
  | allocation (j : Nat)
  | pending (j : Nat)
  | checkRefresh
  | armRefresh
  | start
  | lookups
  | advance (j : Nat)
  | nextLookup (j : Nat)
  | leave
  deriving DecidableEq

def Op.action (i : Input) : Op → Option Action
  | .retire j => some (.retire j (i.request j).answered)
  | .armPing => some (.nextPing (i.now + 1000))
  | .ping j => some (.ping j)
  | .pending j => some (.pending j (i.now + 30000))
  | .armRefresh => some (.nextRefresh (i.now + 1800000))
  | .start => some .refresh
  | .advance j => some (.advance j)
  | _ => none

def requestPoint (j : Nat) : Op := if j < 32 then .check j else .checkPing
def peerPoint (j : Nat) : Op := if j < NodeFind.slotCount then .scan j else .testPeer
def lookupPoint (j : Nat) : Op := if j < 4 then .advance j else .leave

/-- A phase names the next operation. Only the epilogue has no successor. -/
inductive Edge (i : Input) (allocated : Bool) : Option Op → Op → Option Op → Prop where
  | enter : Edge i allocated (some .enter) .enter (some (.check 0))
  | skip (j) (bound : j < 32) (keep : ¬ (i.request j).expired i.now) :
      Edge i allocated (some (.check j)) (.check j) (some (.nextRequest j))
  | expired (j) (bound : j < 32) (due : (i.request j).expired i.now) :
      Edge i allocated (some (.check j)) (.check j) (some (.retire j))
  | retire (j) (bound : j < 32) (due : (i.request j).expired i.now) :
      Edge i allocated (some (.retire j)) (.retire j) (some (.nextRequest j))
  | nextRequest (j) (bound : j < 32) :
      Edge i allocated (some (.nextRequest j)) (.nextRequest j) (some (requestPoint (j+1)))
  | later (wait : ¬ pingDue i) :
      Edge i allocated (some .checkPing) .checkPing (some .checkRefresh)
  | due (now : pingDue i) :
      Edge i allocated (some .checkPing) .checkPing (some .armPing)
  | armPing : Edge i allocated (some .armPing) .armPing (some (.scan 0))
  | scan (j) (bound : j < NodeFind.slotCount) :
      Edge i allocated (some (.scan j)) (.scan j) (some (peerPoint (j+1)))
  | absent (empty : oldest i NodeFind.slotCount = none) :
      Edge i allocated (some .testPeer) .testPeer (some .checkRefresh)
  | found (j) (hit : oldest i NodeFind.slotCount = some j) :
      Edge i allocated (some .testPeer) .testPeer (some (.ping j))
  | ping (j) (hit : oldest i NodeFind.slotCount = some j) :
      Edge i allocated (some (.ping j)) (.ping j) (some (.allocation j))
  | busy (j) (full : allocated = false) :
      Edge i allocated (some (.allocation j)) (.allocation j) (some .checkRefresh)
  | ok (j) (free : allocated = true) :
      Edge i allocated (some (.allocation j)) (.allocation j) (some (.pending j))
  | pending (j) (free : allocated = true) :
      Edge i allocated (some (.pending j)) (.pending j) (some .checkRefresh)
  | waitRefresh (wait : ¬ refreshDue i) :
      Edge i allocated (some .checkRefresh) .checkRefresh (some .lookups)
  | refresh (now : refreshDue i) :
      Edge i allocated (some .checkRefresh) .checkRefresh (some .armRefresh)
  | armRefresh : Edge i allocated (some .armRefresh) .armRefresh (some .start)
  | start : Edge i allocated (some .start) .start (some .lookups)
  | lookups : Edge i allocated (some .lookups) .lookups (some (.advance 0))
  | advance (j) (bound : j < 4) :
      Edge i allocated (some (.advance j)) (.advance j) (some (.nextLookup j))
  | nextLookup (j) (bound : j < 4) :
      Edge i allocated (some (.nextLookup j)) (.nextLookup j) (some (lookupPoint (j+1)))
  | leave : Edge i allocated (some .leave) .leave none

def inspect (i : Input) (j : Nat) : List Op :=
  if (i.request j).expired i.now then [.check j,.retire j,.nextRequest j]
  else [.check j,.nextRequest j]

def checkPeer (i : Input) (allocated : Bool) : List Op :=
  match oldest i NodeFind.slotCount with
  | none => [.testPeer]
  | some j => [.testPeer,.ping j,.allocation j] ++ if allocated then [.pending j] else []

def peers (i : Input) (allocated : Bool) : List Op :=
  if pingDue i then
    [.checkPing,.armPing] ++ (List.range NodeFind.slotCount).map Op.scan ++ checkPeer i allocated
  else [.checkPing]

def replenish (i : Input) : List Op :=
  if refreshDue i then [.checkRefresh,.armRefresh,.start] else [.checkRefresh]

def progress (j : Nat) : List Op := [.advance j,.nextLookup j]

def route (i : Input) (allocated : Bool) : List Op :=
  [.enter] ++ (List.range 32).flatMap (inspect i) ++ peers i allocated ++
    replenish i ++ [.lookups] ++ (List.range 4).flatMap progress ++ [.leave]

end Discv5.Timers
