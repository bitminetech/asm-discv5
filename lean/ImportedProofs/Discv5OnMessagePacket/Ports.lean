import ImportedProofs.Discv5OnMessagePacket.Choice

namespace Discv5.OnMessagePacket

/-- Distinguish both calls of ChallengeFind. The second one may allocate. -/
inductive Port where
  | session | decrypt | dispatch | probe | allocate | create | send
  deriving DecidableEq, Repr

/-- The scratch buffer contains the caller context, decoded header,
    inbound packet and plaintext at fixed, pairwise distinct offsets. -/
def Port.arguments (work slot : Word) : Port → List Word
  | .session => [work,work+176,work+32]
  | .decrypt => [work+136,slot+88,work+8080,work+5472]
  | .dispatch => [work]
  | .probe => [work,work+176,work+32,0]
  | .allocate => [work,work+176,work+32,1]
  | .create | .send => [work,slot]

def Port.retainsSlot : Port → Bool
  | .decrypt | .create | .send => true
  | _ => false

def itinerary (i : Input) : List Port :=
  [.session] ++ (if (session i).isSome then [.decrypt] else []) ++
  match reference i with
  | .authenticated .. => [.dispatch]
  | .reuse .. => [.probe,.send]
  | .create .. => [.probe,.allocate,.create,.send]

theorem itinerary_bound (i : Input) : (itinerary i).length ≤ 6 := by
  unfold itinerary
  split <;> split <;> decide

theorem itinerary_once (i : Input) : (itinerary i).Nodup := by
  unfold itinerary
  split <;> split <;> decide

end Discv5.OnMessagePacket
