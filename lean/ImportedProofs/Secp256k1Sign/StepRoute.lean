import Models.Discv5StepImage
import ImportedProofs.Secp256k1Sign.StepItems
import Reference.Discv5StepCommit

namespace Discv5.Step

open EthLibPacket.Networking.Discv5 (NodeId)
open RecordBuild.Change (ReadByte)

/-- The second pass merges the two record changes and skips shell notifications. -/
inductive Route where
  | packet | peer | query | record | skip
  deriving DecidableEq, Repr

def route (k : Word) : Route :=
  if k = 1 then .packet else if k = 2 then .peer else if k = 3 then .query
  else if 5 < k then .skip else .record

def Route.callee : Route → Option Edge
  | .packet => some .datagram
  | .peer => some .addNode
  | .query => some .lookup
  | .record => some .change
  | .skip => none

def Route.argument (r : Route) (p : Word) := if r = .query then p+16 else p

def commandEdge : Command → Edge
  | .datagram _ => .datagram
  | .addNode _ => .addNode
  | .lookup _ => .lookup
  | .ipv4 .. | .ipv6 .. | .entry _ => .change

variable {m : ReadByte} {load : Word → Word} {a stop k : Word}
  {b : Stream} {p n : Nat} {es : List Event} {e : Event}

theorem route_cases (k : Word) :
    match route k with
    | .packet => k = 1
    | .peer => k ≠ 1 ∧ k = 2
    | .query => k ≠ 1 ∧ k ≠ 2 ∧ k = 3
    | .record => k ≠ 1 ∧ k ≠ 2 ∧ k ≠ 3 ∧ ¬5 < k
    | .skip => k ≠ 1 ∧ k ≠ 2 ∧ k ≠ 3 ∧ 5 < k := by
  unfold route
  split_ifs <;> simp_all

theorem Cursor.routes (h : Cursor m a stop b p n (e :: es)) (node : NodeId)
    (kind : k.toNat = e.kind) :
    (route k).callee = (dispatch node b e).map commandEdge ∧
    ((route k).argument a = if e.kind = 3 then a+16 else a) ∧
    (route k = .record ↔ e.kind = 4 ∨ e.kind = 5) := by
  have good := h.head.2.2.2.2.1
  have value : k = BitVec.ofNat 64 e.kind := by rw [← kind,BitVec.ofNat_toNat]; rfl
  rw [value]
  have legal : e.kind = 1 ∨ e.kind = 2 ∨ e.kind = 3 ∨ e.kind = 4 ∨ e.kind = 5 ∨
      e.kind = 6 ∨ e.kind = 7 ∨ e.kind = 8 := by
    unfold body at good
    split at good <;> first | contradiction | omega
  rcases legal with h|h|h|h|h|h|h|h <;>
    simp (config := {decide := true}) [Route.argument,Route.callee,route,dispatch,h,commandEdge]
  split <;> exact ⟨_,rfl,rfl⟩

theorem Cursor.issued (h : Cursor m a stop b p n (e :: es)) (view : WordView m load a n)
    (node : NodeId) :
    Cursor m (a+load a) stop b (p+e.size) (n-e.size) es ∧
    (route (load (a+8))).callee = (dispatch node b e).map commandEdge ∧
    (route (load (a+8))).argument a = (if e.kind = 3 then a+16 else a) ∧
    (route (load (a+8)) = .record ↔ e.kind = 4 ∨ e.kind = 5) := by
  obtain ⟨len,kind,_⟩ := h.header view
  refine ⟨?_,h.routes node kind⟩
  have next := h.advance.2.2
  rw [← len,BitVec.ofNat_toNat] at next
  rw [len] at next
  exact next

end Discv5.Step
