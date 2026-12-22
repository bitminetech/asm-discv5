import ImportedProofs.Secp256k1Sign.WhoAcceptedRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState SamePermission)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.RecordChange.RISCV64 (projection)
open Discv5.RecordBuild.RISCV64 (wrapperObservations)

set_option maxRecDepth 54000
set_option maxHeartbeats 4400000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {r : Runtime layout ordinary}
    {p : Placement} {m n z : RegisterMachine} {s t : CPU} {i k : Input}
    {xs : List RequestFind.RISCV64.Access}


structure PlainArgs (b : Segment) (e : Edge) : Prop where
  args : b.part = .args e
  safe : ∀ s, b.operands s = []
  same : ∀ s t, b.SameInputs s t
  position : ∀ s : CPU, ∀ base : Addr, s.pc = base + BitVec.ofNat 64 (offset b.part) →
    (applyArgs b.ops s).pc = base + BitVec.ofNat 64 (callOffset e)
  memory : ∀ s, (applyArgs b.ops s).mem = s.mem

def invoke (r : Runtime layout ordinary) (b : Segment) (e : Edge) (s : CPU) :=
  entryState r.link e r.initial.pc (applyArgs b.ops s)

structure Invoked (r : Runtime layout ordinary) (tick : Nat) (b : Segment) (e : Edge)
    (s : CPU) (m n : RegisterMachine) : Prop where
  args : b.part = .args e
  site : s.pc = r.initial.pc + BitVec.ofNat 64 (offset b.part)
  path : ∃ z, r.localRun tick m s b z ∧ r.callRun (tick + b.ops.length) z e n
  running : Running r n (invoke r b e s)

theorem Running.invoke {b : Segment} {e : Edge} (h : Running r m s) (tick : Nat)
    (op : PlainArgs b e) (pc : s.pc = r.initial.pc + BitVec.ofNat 64 (offset b.part)) :
    ∃ n, Invoked r tick b e s m n := by
  obtain ⟨z,path,start⟩ := h.block tick b pc (by rw [op.safe]; simp)
  obtain ⟨n,call,live⟩ := start.call (tick + b.ops.length) e (op.position s _ pc)
  exact ⟨n,op.args,pc,⟨z,path,call⟩,live⟩

def invokeEvents (r : Runtime layout ordinary) (e : Edge) (s : CPU) :=
  [wrapperObservations s (block r.link (.args e)),fetches r.link e r.initial.pc]

theorem PlainArgs.events {b : Segment} {e : Edge} {other : TranslatedMemory} {memory}
    {d : Runtime other memory} (op : PlainArgs b e) (common : Common r d)
    (pc : s.pc = t.pc) : invokeEvents r e s = invokeEvents d e t := by
  have eq := Segment.public b d.link pc (op.same s t)
  rw [op.args] at eq
  rw [invokeEvents,invokeEvents,common.link,common.pc,eq]

theorem plain_copy_local : PlainArgs .copyLocal .copyLocal := by
  refine ⟨rfl,fun _ => rfl,fun _ _ => trivial,?_,fun s => (prepare_copy_local s).2.1⟩
  intro s base ip
  exact (prepare_copy_local s).1.trans (by rw [ip,BitVec.add_assoc];rfl)

theorem plain_copy_remote : PlainArgs .copyRemote .copyRemote := by
  refine ⟨rfl,fun _ => rfl,fun _ _ => trivial,?_,fun s => (prepare_copy_remote s).2.1⟩
  intro s base ip
  exact (prepare_copy_remote s).1.trans (by rw [ip,BitVec.add_assoc];rfl)

theorem plain_derive : PlainArgs .derive .derive := by
  refine ⟨rfl,fun _ => rfl,fun _ _ => trivial,?_,fun s => (prepare_derive s).2.1⟩
  intro s base ip
  exact (prepare_derive s).1.trans (by rw [ip,BitVec.add_assoc];rfl)

theorem plain_sign : PlainArgs .sign .sign := by
  refine ⟨rfl,fun _ => rfl,fun _ _ => trivial,?_,fun s => (prepare_sign s).2.1⟩
  intro s base ip
  exact (prepare_sign s).1.trans (by rw [ip,BitVec.add_assoc];rfl)

theorem plain_copy_point : PlainArgs .copyPoint .copyPoint := by
  refine ⟨rfl,fun _ => rfl,fun _ _ => trivial,?_,fun s => (prepare_copy_point s).2.1⟩
  intro s base ip
  exact (prepare_copy_point s).1.trans (by rw [ip,BitVec.add_assoc];rfl)

theorem plain_install : PlainArgs .install .install := by
  refine ⟨rfl,fun _ => rfl,fun _ _ => trivial,?_,fun s => (prepare_install s).2.1⟩
  intro s base ip
  exact (prepare_install s).1.trans (by rw [ip,BitVec.add_assoc];rfl)

theorem plain_copy_id : PlainArgs .copyId .copyId := by
  refine ⟨rfl,fun _ => rfl,fun _ _ => trivial,?_,fun s => (prepare_copy_id s).2.1⟩
  intro s base ip
  exact (prepare_copy_id s).1.trans (by rw [ip,BitVec.add_assoc];rfl)

theorem plain_store_counter : PlainArgs .storeCounter .storeCounter := by
  refine ⟨rfl,fun _ => rfl,fun _ _ => trivial,?_,fun s => (prepare_store_counter s).2.1⟩
  intro s base ip
  exact (prepare_store_counter s).1.trans (by rw [ip,BitVec.add_assoc];rfl)

theorem plain_draw_tail : PlainArgs .drawTail .drawTail := by
  refine ⟨rfl,fun _ => rfl,fun _ _ => trivial,?_,fun s => (draw_suffix s).2.1⟩
  intro s base ip
  exact (draw_suffix s).1.trans (by rw [ip,BitVec.add_assoc];rfl)

theorem plain_message : PlainArgs .message .message := by
  refine ⟨rfl,fun _ => rfl,fun _ _ => trivial,?_,fun s => (prepare_message s).2.1⟩
  intro s base ip
  exact (prepare_message s).1.trans (by rw [ip,BitVec.add_assoc];rfl)

theorem plain_send : PlainArgs .send .send := by
  refine ⟨rfl,fun _ => rfl,fun _ _ => trivial,?_,fun s => (prepare_send s).2.1⟩
  intro s base ip
  exact (prepare_send s).1.trans (by rw [ip,BitVec.add_assoc];rfl)

theorem plain_copy_nonce : PlainArgs .copyNonce .copyNonce := by
  refine ⟨rfl,fun _ => rfl,fun _ _ => trivial,?_,fun s => (prepare_copy_nonce s).2.1⟩
  intro s base ip
  exact (prepare_copy_nonce s).1.trans (by rw [ip,BitVec.add_assoc];rfl)

end Discv5.OnWhoareyou.RISCV64
