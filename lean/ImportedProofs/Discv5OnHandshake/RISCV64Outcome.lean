import ImportedProofs.Discv5OnHandshake.Pending
import ImportedProofs.Discv5OnHandshake.RISCV64Ends

namespace Discv5.OnHandshake.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (Intact resumeSP PacketData)

open OnMessagePacket (marker challengeSlot)

open RequestDispatch (Chain)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (TranslatedMemory)
open Crypto.RISCV64 (CPU)

open PacketEncode.RISCV64 (ramView)
open OnMessagePacket.RISCV64 (Projection)

variable {p : Placement} {linked : LinkedImage} {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : Machine} {i : Input} {c : Driver p linked l code d b initial}


open PacketEncode (SameBytes)

variable {j : Nat} {src : Source} {k : SessionKeys}

/-- A fresh record can affect the routing table only through the checked
    node-add result. The cached path dispatches without this update. -/
def Routed (p : Placement) (linked : LinkedImage) (l : Layout) (i : Input) (j : Nat) (src : Source)
    (k : SessionKeys) (initial u : Machine) : Prop :=
  match src with
  | .cached _ => Prepared l i j k (ramView p initial) (ramView p u)
  | .supplied row => ∃ (s t : Machine) (q : Pointers) (r : ENRDecode.CheckedRecord)
      (size : r.publicKey.size = 33),
      row = OnAddNode.routed i.record r size ∧ ENRDecode.reference 10240 i.record = .checked r ∧
      AtChild (MessageDecrypt.RISCV64.handshakeAddress linked) l q .add s ∧ q.work = l.scratch.base ∧
      OnAddNode.TableSame (NodeAdd.RISCV64.tableView p s) i.table ∧
      EmbeddedAt l i (ramView p s) ∧ OnAddNode.Published (field (ramView p s) (publication l).base) r ∧
      Prepared l i j k (ramView p initial) (ramView p s) ∧
      OnAddNode.RISCV64.NodeResult p s t r.record (NodeAdd.reference i.table row) ∧
      AddFrame l (ramView p s) (ramView p t) ∧ Intact l (ramView p t) (ramView p u)

theorem Routed.advance (x : Routed p linked l i j src k initial s)
    (step : Intact l (ramView p s) (ramView p t)) :
    Routed p linked l i j src k initial t := by
  cases src with
  | cached _ => exact Prepared.advance x step
  | supplied _ =>
    obtain ⟨a,z,q,r,size,id,good,call,work,tab,raw,checked,pre,res,frame,same⟩ := x
    exact ⟨a,z,q,r,size,id,good,call,work,tab,raw,checked,pre,res,frame,same.trans step⟩

/-- The caller supplies the table interpretation and the request and
    directory invariants of its state, closed under the specified updates.
    Scratch outside the decoded prefix and private stack bytes are arbitrary. -/
structure Boundary (c : Driver p linked l code d b initial) (i : Input) : Prop where
  valid : l.Valid d
  arch : l.isa = .riscv64
  reply : l.origin = .reply
  decoded : Nonempty (Decoded i)
  ingress : Ingress l d i c.offset (ramView p initial)
  ipv4 : i.table.policy.ipv4Prefix.toNat ≤ 32
  ipv6 : i.table.policy.ipv6Prefix.toNat ≤ 128
  table : ∀ s q, AtChild (MessageDecrypt.RISCV64.handshakeAddress linked) l q .add s → q.work = l.scratch.base →
    SameBytes (ramView p initial) (ramView p s) (routingInput l) →
    SameBytes (ramView p initial) (ramView p s) (packetPrefix l) →
    OnAddNode.TableSame (NodeAdd.RISCV64.tableView p s) i.table
  directory : ∀ j src k s, Accepted i j src k (plaintext i k) →
    Routed p linked l i j src k initial s → DirectoryAt l d i k (ramView p s) b
  host : Host c i

def Result (c : Driver p linked l code d b initial) (i : Input) (t : Machine) : Prop :=
  OnPing.RISCV64.Returned initial t ∧
  match reference i with
  | .accepted j src k clear =>
    clear = plaintext i k ∧ ∃ start final events,
      Routed p linked l i j src k initial start ∧
      Delivery l d i k (ramView p start) ∧
      HandleMessage.RISCV64.Boundary (c.handler i k start) clear 24 ∧
      HandleMessage.RISCV64.Execution (c.handler i k start) clear 24 events final ∧
      HandleMessage.RISCV64.Result (c.handler i k start) (HandleMessage.messageBody clear)
        (HandleMessage.reference clear.data.toList) final ∧
      HandleMessage.RISCV64.Settlement (c.handler i k start) clear 24 events final ∧
      t.mem = final.mem
  | _ => Pending l i (ramView p initial) (ramView p t)

theorem reject {q : Pointers} (env : Boundary c i)
    (x : Progress c i (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).exit s)
    (pos : Positioned (MessageDecrypt.RISCV64.handshakeAddress linked) l q (resumeSite .dispatch) s)
    (pending : Pending l i (ramView p initial) (ramView p s))
    (bad : ∀ j src k clear, reference i ≠ .accepted j src k clear) :
    Done c i (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).exit s (Result c i) := by
  obtain ⟨t,path,same,abi⟩ := exit_segment env.valid env.arch env.host x pos
  refine Block.complete path ⟨abi,?_⟩
  have eq : ramView p t = ramView p s := by
    simp only [ramView,view,same]
  rw [eq]
  cases branch : reference i with
  | accepted j src k clear => exact (bad j src k clear branch).elim
  | _ => exact pending

end Discv5.OnHandshake.RISCV64
