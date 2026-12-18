import ImportedProofs.Discv5OnHandshake.ARM64PutStack
import ImportedProofs.Discv5SendMessage.ARM64Search

namespace Discv5.OnHandshake.ARM64
open SendMessage (Layout Within)
open OnMessagePacket (local_slice callSP childArea)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open SessionPut.ExpectedARM64
open Arm64 (State)
open Bucket.ARM64 (stack)
open DeriveKeys.ARM64 (ofWithin)

set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {base : Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {i : Input} {k : SessionKeys} {s t : State}

open SessionFind.ARM64 (context contextLoan needle needleLoan endpoint endpointLoan table tableLoan)
open SendMessage.ARM64 (FindHost)

structure LookupData (l : Layout) (t : State) : Prop where
  work : t.readReg64 .x0 = l.scratch.base
  id : needle t = l.scratch.base + 176
  ep : endpoint t = l.scratch.base + 32
  state : t.mem.read64 (context t) = l.state

theorem lookup_data (entry : Word)
    (args : PutArgs l s) (data : Cache l i s.mem) :
    LookupData l (findEntryProxy entry s) := by
  refine ⟨?_,?_,?_,?_⟩
  · exact args.work
  · exact args.id
  · exact args.ep
  · change s.mem.read64 (s.readReg64 .x0+8) = _
    rw [args.work]
    exact data.state

theorem LookupData.table_eq (h : LookupData l t) : table t = l.sessionArea.base := by
  rw [table,h.state]
  rfl

theorem LookupData.regions (h : LookupData l t) (v : l.Valid d) :
    (∀ a, (contextLoan t).Contains a → l.scratch.Contains a) ∧
    (∀ a, (needleLoan t).Contains a → l.scratch.Contains a) ∧
    (∀ a, (endpointLoan t).Contains a → l.scratch.Contains a) ∧
    (∀ a, (tableLoan t).Contains a → l.stateArea.Contains a) := by
  have area := put_areas v
  rw [contextLoan,context,h.work,needleLoan,h.id,endpointLoan,h.ep,tableLoan,h.table_eq]
  exact ⟨area.context.2,area.id.2,area.endpoint.2,area.table.2⟩

theorem LookupData.bounds (h : LookupData l t) (v : l.Valid d) :
    (t.readReg64 .x0).toNat + 16 ≤ 2^64 ∧
    (needleLoan t).Valid ∧ (endpointLoan t).Valid ∧
    (t.mem.read64 (context t)).toNat +
      SessionFind.sessionsOffset + SessionFind.slotCount * SessionFind.slotSize ≤ 2^64 := by
  have area := put_areas v
  rw [h.work,needleLoan,h.id,endpointLoan,h.ep,h.state]
  have room := area.room
  exact ⟨by omega,area.id.1,area.endpoint.1,area.tableBound⟩

end Discv5.OnHandshake.ARM64
