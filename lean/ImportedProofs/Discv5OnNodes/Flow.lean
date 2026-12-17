import ImportedProofs.Discv5OnNodes.Spans

namespace Discv5.OnNodes
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords recordAddress EncodedTail)
open SendMessage (Word Layout)
open OnPong (Query describe shape first field number origin location counts Decoded SameId Agrees Matches)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

def reported (i : Input) := (number i.query 1).getD 0
def indexOf (i : Input) := (matched i).getD 0
def chosen (i : Input) := i.detail (indexOf i)
def selected (i : Input) := selectLookup (chosen i) i.active

inductive Local where
  | enter
  | idSize
  | totalTest
  | saveCount
  | present
  | kind
  | saveRoot
  | matchTest
  | select
  | activate
  | prepare
  | inspect
  | advance (j : Nat)
  | again
  | known
  | setLimit
  | increase
  | afterEnd
  | extend
  | leave

inductive Op where
  | body (part : Local)
  | totalField
  | totalItem
  | recordsField
  | loadId
  | identify
  | visit (j : Nat) (x : Item)
  | retire

inductive Phase where
  | entry
  | idSize
  | totalField
  | totalItem
  | totalTest
  | saveCount
  | recordsField
  | present
  | kind
  | saveRoot
  | loadId
  | identify
  | matchTest
  | select
  | activate
  | prepare
  | inspect (j : Nat)
  | advance (j : Nat) (x : Item)
  | visit (j : Nat) (x : Item)
  | again (j : Nat)
  | known
  | setLimit
  | increase
  | retire
  | afterEnd
  | extend
  | leave
  | returned

inductive Edge (i : Input) : Phase → Op → Phase → Prop where
  | enter : Edge i .entry (.body .enter) .idSize
  | idSize (ok : i.id.length = 8) : Edge i .idSize (.body .idSize) .totalField
  | badId (bad : ¬ (i.id.length = 8)) : Edge i .idSize (.body .idSize) .leave
  | totalField : Edge i .totalField .totalField .totalItem
  | totalItem : Edge i .totalItem .totalItem .totalTest
  | totalTest (ok : number i.query 1 ≠ none) : Edge i .totalTest (.body .totalTest) .saveCount
  | invalidTotal (bad : ¬ (number i.query 1 ≠ none)) : Edge i .totalTest (.body .totalTest) .leave
  | saveCount : Edge i .saveCount (.body .saveCount) .recordsField
  | recordsField : Edge i .recordsField .recordsField .present
  | present (ok : i.query.children[2]? ≠ none) : Edge i .present (.body .present) .kind
  | missing (bad : ¬ (i.query.children[2]? ≠ none)) : Edge i .present (.body .present) .leave
  | kind (ok : entries i.query ≠ none) : Edge i .kind (.body .kind) .saveRoot
  | notList (bad : ¬ (entries i.query ≠ none)) : Edge i .kind (.body .kind) .leave
  | saveRoot : Edge i .saveRoot (.body .saveRoot) .loadId
  | loadId : Edge i .loadId .loadId .identify
  | identify : Edge i .identify .identify .matchTest
  | matchTest (ok : matched i ≠ none) : Edge i .matchTest (.body .matchTest) .select
  | noRequest (bad : ¬ (matched i ≠ none)) : Edge i .matchTest (.body .matchTest) .leave
  | select (ok : (chosen i).purpose = 1) : Edge i .select (.body .select) .activate
  | notLookup (bad : ¬ ((chosen i).purpose = 1)) : Edge i .select (.body .select) .prepare
  | activate : Edge i .activate (.body .activate) .prepare
  | prepare : Edge i .prepare (.body .prepare) (.inspect (start i.query))
  | inspect (j : Nat) (x : Item) (hit : Child i.query j x) :
      Edge i (.inspect j) (.body .inspect) (.advance j x)
  | finished : Edge i (.inspect (stop i.query)) (.body .inspect) .known
  | advance (j : Nat) (x : Item) (hit : Child i.query j x) :
      Edge i (.advance j x) (.body (.advance j)) (.visit j x)
  | visit (j : Nat) (x : Item) (hit : Child i.query j x) :
      Edge i (.visit j x) (.visit j x) (.again (j + subtreeRecords x))
  | again (j : Nat) : Edge i (.again j) (.body .again) (.inspect j)
  | known (ok : (chosen i).total = 0) : Edge i .known (.body .known) .setLimit
  | hasTotal (bad : ¬ ((chosen i).total = 0)) : Edge i .known (.body .known) .increase
  | setLimit : Edge i .setLimit (.body .setLimit) .increase
  | increase (ok : (chosen i).seen.toNat + 1 < limit (chosen i) (reported i)) : Edge i .increase (.body .increase) .extend
  | complete (bad : ¬ ((chosen i).seen.toNat + 1 < limit (chosen i) (reported i))) : Edge i .increase (.body .increase) .retire
  | retire : Edge i .retire .retire .afterEnd
  | afterEnd : Edge i .afterEnd (.body .afterEnd) .leave
  | extend : Edge i .extend (.body .extend) .leave
  | leave : Edge i .leave (.body .leave) .returned

end Discv5.OnNodes
