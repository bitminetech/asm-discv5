import Reference.Discv5StepValidation
import Reference.Discv5SetEndpoint

namespace Discv5.Step

open EthLibPacket.Networking.Discv5 (NodeId)

/-- Event commands retain the exact bytes the selected child may inspect.
    A shell notification consumes its extent without calling a handler. -/
inductive Command where
  | datagram (input : OnDatagram.Input)
  | addNode (wire : ByteArray)
  | lookup (target : Vector UInt8 32)
  | ipv4 (ip : Vector UInt8 4) (port : UInt16)
  | ipv6 (ip : Vector UInt8 16) (port : UInt16)
  | entry (item : EntrySet.Entry)

def fieldBytes (b : Stream) (p n : Nat) :=
  (List.range n).map fun i => UInt8.ofBitVec (b (p+i))

def entry (b : Stream) (p : Nat) : EntrySet.Entry :=
  ⟨fieldBytes b (p+24) (word b (p+16)).toNat,fieldBytes b (p+48) (word b (p+40)).toNat⟩

def dispatch (node : NodeId) (b : Stream) (e : Event) : Option Command :=
  let p := e.start
  match e.kind with
  | 1 => some (.datagram (datagram b p node))
  | 2 => some (.addNode ⟨(bytes b (p+24) (word b (p+16)).toNat).toArray⟩)
  | 3 => some (.lookup (bytes b (p+16) 32))
  | 4 =>
    let port := UInt16.ofNat (word b (p+16)).toNat
    if word b (p+24) = 4 then some (.ipv4 (bytes b (p+32) 4) port)
    else some (.ipv6 (bytes b (p+32) 16) port)
  | 5 => some (.entry (entry b p))
  | _ => none

def Command.writes : Command → Option (List EntrySet.Entry)
  | .ipv4 ip port => some (SetEndpoint.ipv4Entries ip port)
  | .ipv6 ip port => some (SetEndpoint.ipv6Entries ip port)
  | .entry item => some [item]
  | _ => none

def commands (node : NodeId) (b : Stream) (events : List Event) :=
  events.filterMap (dispatch node b)

theorem entry_valid {b : Stream} {p size : Nat} (h : body b p size 5 = true) :
    (entry b p).Valid ∧ (OwnedKey.ownedKeys.contains ((entry b p).key.map UInt8.toBitVec)) = false ∧
    48 + (entry b p).value.length ≤ size := by
  simp only [body,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  have length : (entry b p).key.length = (word b (p+16)).toNat := by simp [entry,fieldBytes]
  have value : (entry b p).value.length = (word b (p+40)).toNat := by simp [entry,fieldBytes]
  refine ⟨?_,?_,by omega⟩
  · unfold EntrySet.Entry.Valid EntrySet.keyCapacity EntrySet.valueCapacity
    omega
  · apply Bool.eq_false_iff.mpr
    intro owned
    have hit := List.contains_iff_mem.mp owned
    have one := (OwnedKey.reference_one_iff (key b p) (word b (p+16)).toNat).mpr (by
      refine ⟨_,hit,by rw [List.length_map,length],?_⟩
      intro i hi
      rw [getElem!_pos _ _ (by rw [List.length_map,length]; exact hi)]
      simp [entry,fieldBytes,key])
    rw [h.2] at one
    contradiction

theorem dispatch_shell (node : NodeId) (b : Stream) (e : Event) (shell : 6 ≤ e.kind) :
    dispatch node b e = none := by
  unfold dispatch
  dsimp only
  split <;> first | rfl | omega

end Discv5.Step
