import ImportedProofs.Secp256k1Sign.StepSelectRoute

namespace Discv5.Step

open EthLibPacket.Networking.Discv5 (NodeId)
open RecordBuild.Change (ReadByte window)

variable {m m' : ReadByte} {load : Word → Word} {a stop next pc arg base : Word}
  {b : Stream} {p n : Nat} {es : List Event} {e : Event}

theorem Cursor.transport (h : Cursor m a stop b p n es)
    (keep : ∀ j < n, window m' a j = window m a j) : Cursor m' a stop b p n es :=
  ⟨h.position,h.aligned,fun j hj => (keep j hj).trans (h.bytes j hj),h.checked⟩

structure DispatchData (m : ReadByte) (node : NodeId) (b : Stream)
    (p n : Nat) (e : Event) (es : List Event) (a stop next pc arg base : Word)
    (site : Edge → Nat) (loop : Nat) : Prop where
  current : Cursor m a stop b p n (e :: es)
  remaining : Cursor m next stop b (p+e.size) (n-e.size) es
  position : next = a + BitVec.ofNat 64 e.size
  progress : a < next
  target : pc = base + BitVec.ofNat 64
    (((dispatch node b e).map (fun cmd => site (commandEdge cmd))).getD loop)
  argument : arg = (if e.kind = 3 then a+16 else a)

theorem Cursor.dispatch_data (h : Cursor m a stop b p n (e :: es))
    (view : WordView m load a n) (node : NodeId)
    (site : Edge → Nat) (loop : Nat)
    (keep : ∀ j < n, window m' a j = window m a j)
    (advance : next = a + load a)
    (jump : pc = base + BitVec.ofNat 64
      (match (route (load (a+8))).callee with | some edge => site edge | none => loop))
    (item : arg = (route (load (a+8))).argument a) :
    DispatchData m' node b p n e es a stop next pc arg base site loop := by
  obtain ⟨len,kind,_⟩ := h.header view
  obtain ⟨callee,argument,_⟩ := h.routes node kind
  have cur := h.transport keep
  have step : next = a + BitVec.ofNat 64 e.size := by
    rw [advance,← len,BitVec.ofNat_toNat]
    rfl
  refine ⟨cur,step.symm ▸ cur.advance.2.2,step,step.symm ▸ cur.advance.1,?_,item.trans argument⟩
  rw [jump,callee]
  cases dispatch node b e <;> rfl

end Discv5.Step
