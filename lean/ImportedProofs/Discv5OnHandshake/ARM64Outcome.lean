import ImportedProofs.Discv5OnHandshake.Pending
import ImportedProofs.Discv5OnHandshake.ARM64Ends

namespace Discv5.OnHandshake.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (Intact resumeSP PacketData)

open OnMessagePacket (marker challengeSlot)

open RequestDispatch (Chain)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Crypto.ARM64.Imported (InstructionObservation)

open Crypto.Baseline (CallAccess)
open Crypto.ARM64.Imported (observedAccessEvent)

variable {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : State} {i : Input} {c : Driver l code d b initial}


open PacketEncode (SameBytes)

variable {j : Nat} {src : Source} {k : SessionKeys}

/-- A fresh record can affect the routing table only through the checked
    node-add result. The cached path dispatches without this update. -/
def Routed (l : Layout) (i : Input) (j : Nat) (src : Source)
    (k : SessionKeys) (initial u : State) : Prop :=
  match src with
  | .cached _ => Prepared l i j k initial.mem u.mem
  | .supplied row => ∃ (s t : State) (q : Pointers) (r : ENRDecode.CheckedRecord)
      (size : r.publicKey.size = 33),
      row = OnAddNode.routed i.record r size ∧ ENRDecode.reference 10240 i.record = .checked r ∧
      AtChild initial.pc l q .add s ∧ q.work = l.scratch.base ∧
      OnAddNode.TableSame (NodeAdd.ARM64.view s) i.table ∧
      EmbeddedAt l i s.mem ∧ OnAddNode.Published (field s.mem (publication l).base) r ∧
      Prepared l i j k initial.mem s.mem ∧
      OnAddNode.ARM64.NodeResult s t r.record (NodeAdd.reference i.table row) ∧
      AddFrame l s.mem t.mem ∧ Intact l t.mem u.mem

theorem Routed.advance (x : Routed l i j src k initial s)
    (step : Intact l s.mem t.mem) :
    Routed l i j src k initial t := by
  cases src with
  | cached _ => exact Prepared.advance x step
  | supplied _ =>
    obtain ⟨a,z,q,r,size,id,good,call,work,tab,raw,checked,pre,res,frame,same⟩ := x
    exact ⟨a,z,q,r,size,id,good,call,work,tab,raw,checked,pre,res,frame,same.trans step⟩

/-- The caller supplies the table interpretation and the request and
    directory invariants of its state, closed under the specified updates.
    Scratch outside the decoded prefix and private stack bytes are arbitrary. -/
structure Boundary (c : Driver l code d b initial) (i : Input) : Prop where
  valid : l.Valid d
  arch : l.isa = .arm64
  reply : l.origin = .reply
  decoded : Nonempty (Decoded i)
  ingress : Ingress l d i c.offset initial.mem
  ipv4 : i.table.policy.ipv4Prefix.toNat ≤ 32
  ipv6 : i.table.policy.ipv6Prefix.toNat ≤ 128
  table : ∀ s q, AtChild initial.pc l q .add s → q.work = l.scratch.base →
    SameBytes initial.mem s.mem (routingInput l) →
    SameBytes initial.mem s.mem (packetPrefix l) →
    OnAddNode.TableSame (NodeAdd.ARM64.view s) i.table
  directory : ∀ j src k s, Accepted i j src k (plaintext i k) →
    Routed l i j src k initial s → DirectoryAt l d i k s.mem b
  host : Host c i

def Result (c : Driver l code d b initial) (i : Input) (t : State) : Prop :=
  OnPing.ARM64.Returned initial t ∧
  match reference i with
  | .accepted j src k clear =>
    clear = plaintext i k ∧ ∃ start final events,
      Routed l i j src k initial start ∧
      Delivery l d i k start.mem ∧
      HandleMessage.ARM64.Boundary (c.handler i k start) clear 24 ∧
      HandleMessage.ARM64.Execution (c.handler i k start) clear 24 events final ∧
      HandleMessage.ARM64.Result (c.handler i k start) (HandleMessage.messageBody clear)
        (HandleMessage.reference clear.data.toList) final ∧
      HandleMessage.ARM64.Settlement (c.handler i k start) clear 24 events final ∧
      t.mem = final.mem
  | _ => Pending l i initial.mem t.mem

theorem reject {q : Pointers} (env : Boundary c i)
    (x : Progress c i (plan l initial).exit s)
    (pos : Positioned initial l q (resumeSite .dispatch) s)
    (pending : Pending l i initial.mem s.mem)
    (bad : ∀ j src k clear, reference i ≠ .accepted j src k clear) :
    Done c i (plan l initial).exit s (Result c i) := by
  obtain ⟨t,path,same,abi⟩ := exit_segment env.valid env.arch env.host x pos
  refine Block.complete path ⟨abi,?_⟩
  rw [same]
  cases branch : reference i with
  | accepted j src k clear => exact (bad j src k clear branch).elim
  | _ => exact pending

end Discv5.OnHandshake.ARM64
