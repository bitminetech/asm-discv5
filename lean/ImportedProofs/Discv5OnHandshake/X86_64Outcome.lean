import ImportedProofs.Discv5OnHandshake.Pending
import ImportedProofs.Discv5OnHandshake.X86_64Ends

namespace Discv5.OnHandshake.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (Intact resumeSP PacketData)

open OnMessagePacket (marker challengeSlot)

open RequestDispatch (Chain)
open EthLibIdentity.Networking.Discv5 (SessionKeys)


open Crypto.X86_64 (byteView ReportedAccess)
open Crypto.Baseline (CallAccess)

variable {auth : MsgFinish.X86_64.Authority} {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : Cpu} {i : Input} {c : Driver auth l code d b initial}


open PacketEncode (SameBytes)

variable {j : Nat} {src : Source} {k : SessionKeys}

/-- A fresh record can affect the routing table only through the checked
    node-add result. The cached path dispatches without this update. -/
def Routed (l : Layout) (i : Input) (j : Nat) (src : Source)
    (k : SessionKeys) (initial u : Cpu) : Prop :=
  match src with
  | .cached _ => Prepared l i j k (byteView initial.mem) (byteView u.mem)
  | .supplied row => ∃ (s t : Cpu) (q : Pointers) (r : ENRDecode.CheckedRecord)
      (size : r.publicKey.size = 33),
      row = OnAddNode.routed i.record r size ∧ ENRDecode.reference 10240 i.record = .checked r ∧
      AtChild initial.rip l q .add s ∧ q.work = l.scratch.base ∧
      OnAddNode.TableSame (NodeAdd.X86_64.view s) i.table ∧
      EmbeddedAt l i (byteView s.mem) ∧ OnAddNode.Published (field (byteView s.mem) (publication l).base) r ∧
      Prepared l i j k (byteView initial.mem) (byteView s.mem) ∧
      OnAddNode.X86_64.NodeResult s t r.record (NodeAdd.reference i.table row) ∧
      AddFrame l (byteView s.mem) (byteView t.mem) ∧ Intact l (byteView t.mem) (byteView u.mem)

theorem Routed.advance (x : Routed l i j src k initial s)
    (step : Intact l (byteView s.mem) (byteView t.mem)) :
    Routed l i j src k initial t := by
  cases src with
  | cached _ => exact Prepared.advance x step
  | supplied _ =>
    obtain ⟨a,z,q,r,size,id,good,call,work,tab,raw,checked,pre,res,frame,same⟩ := x
    exact ⟨a,z,q,r,size,id,good,call,work,tab,raw,checked,pre,res,frame,same.trans step⟩

/-- The caller supplies the table interpretation and the request and
    directory invariants of its state, closed under the specified updates.
    Scratch outside the decoded prefix and private stack bytes are arbitrary. -/
structure Boundary (c : Driver auth l code d b initial) (i : Input) : Prop where
  valid : l.Valid d
  arch : l.isa = .x86_64
  reply : l.origin = .reply
  decoded : Nonempty (Decoded i)
  ingress : Ingress l d i c.offset (byteView initial.mem)
  ipv4 : i.table.policy.ipv4Prefix.toNat ≤ 32
  ipv6 : i.table.policy.ipv6Prefix.toNat ≤ 128
  table : ∀ s q, AtChild initial.rip l q .add s → q.work = l.scratch.base →
    SameBytes (byteView initial.mem) (byteView s.mem) (routingInput l) →
    SameBytes (byteView initial.mem) (byteView s.mem) (packetPrefix l) →
    OnAddNode.TableSame (NodeAdd.X86_64.view s) i.table
  directory : ∀ j src k s, Accepted i j src k (plaintext i k) →
    Routed l i j src k initial s → DirectoryAt l d i k (byteView s.mem) b
  host : Host c i

def Result (c : Driver auth l code d b initial) (i : Input) (t : Cpu) : Prop :=
  OnPing.X86_64.Returned initial t ∧
  match reference i with
  | .accepted j src k clear =>
    clear = plaintext i k ∧ ∃ start final events,
      Routed l i j src k initial start ∧
      Delivery l d i k (byteView start.mem) ∧
      HandleMessage.X86_64.Boundary (c.handler i k start) clear 24 ∧
      HandleMessage.X86_64.Execution (c.handler i k start) clear 24 events final ∧
      HandleMessage.X86_64.Result (c.handler i k start) (HandleMessage.messageBody clear)
        (HandleMessage.reference clear.data.toList) final ∧
      HandleMessage.X86_64.Settlement (c.handler i k start) clear 24 events final ∧
      t.mem = final.mem
  | _ => Pending l i (byteView initial.mem) (byteView t.mem)

theorem reject {q : Pointers} (env : Boundary c i)
    (x : Progress c i (plan l initial).exit s)
    (pos : Positioned initial l q (resumeSite .dispatch) s)
    (pending : Pending l i (byteView initial.mem) (byteView s.mem))
    (bad : ∀ j src k clear, reference i ≠ .accepted j src k clear) :
    Done c i (plan l initial).exit s (Result c i) := by
  obtain ⟨t,path,same,abi⟩ := exit_segment env.valid env.arch env.host x pos
  refine Block.complete path ⟨abi,?_⟩
  rw [same]
  cases branch : reference i with
  | accepted j src k clear => exact (bad j src k clear branch).elim
  | _ => exact pending

end Discv5.OnHandshake.X86_64
