import Reference.Discv5HandleMessage

namespace Discv5.HandleMessage
open EthLib.Networking.Discv5 (Message MAX_REQUEST_ID_SIZE)
open EthLib.Serialization.Rlp (Item decode)

theorem handler_type (m : Message) : handler m.type = target m := by
  cases m <;> rfl

theorem common_fields (m : Message) :
    m.fields = .bytes m.requestId :: m.fields.tail := by
  cases m <;> rfl

theorem valid_envelope {m : Message} (valid : m.valid = true) :
    classify m.type (.list m.fields) = .identified m.requestId m.fields.tail (target m) := by
  have bound : m.requestId.size ≤ MAX_REQUEST_ID_SIZE := by
    simpa using (Bool.and_eq_true_iff.mp valid).1
  conv => lhs; rw [common_fields]
  rw [classify,if_pos bound,handler_type]

theorem dispatch_iff {tag : UInt8} {body : ByteArray} {h : Handler} :
    (inspect tag body).dispatch = some h ↔
    handler tag = some h ∧ ∃ id rest, decode body = .ok (.list (.bytes id :: rest)) ∧
      id.size ≤ MAX_REQUEST_ID_SIZE := by
  unfold inspect
  cases d : decode body with
  | error => simp [Decision.dispatch]
  | ok item =>
    cases item with
    | bytes => simp [classify,Decision.dispatch]
    | list xs =>
      cases xs with
      | nil => simp [classify,Decision.dispatch]
      | cons x xs =>
        cases x with
        | list => simp [classify,Decision.dispatch]
        | bytes id =>
          by_cases bound : id.size ≤ MAX_REQUEST_ID_SIZE <;>
            simp [classify,Decision.dispatch,bound]

theorem short {xs : List UInt8} (h : xs.length < 2) : reference xs = .short := by
  match xs with
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => simp at h; omega

end Discv5.HandleMessage
