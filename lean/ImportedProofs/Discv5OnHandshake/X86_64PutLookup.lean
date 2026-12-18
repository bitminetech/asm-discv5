import ImportedProofs.Discv5OnHandshake.X86_64PutStack
import ImportedProofs.Discv5SendMessage.X86_64Search

namespace Discv5.OnHandshake.X86_64
open SendMessage (Layout Within)
open OnMessagePacket (local_slice callSP childArea)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open SessionPut.ExpectedX86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open SessionPut.X86_64 (find_input_registers private_stack_spill find_stack_private wholeStack find_input_word)

set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {base : Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {i : Input} {k : SessionKeys} {s t : Cpu}

open SessionFind.X86_64 (context contextLoan needle needleLoan endpoint endpointLoan table tableLoan)
open SendMessage.X86_64 (FindHost)

structure LookupData (l : Layout) (t : Cpu) : Prop where
  work : t.regs.rdi = l.scratch.base
  id : needle t = l.scratch.base + 176
  ep : endpoint t = l.scratch.base + 32
  state : t.mem.readSize .q (context t) = l.state

theorem lookup_data (v : l.Valid d) (st : PutStack l s)
    (args : PutArgs l s) (data : Cache l i (byteView s.mem)) :
    LookupData l (findInput s) := by
  have same : findInput s = SessionPut.X86_64.findInput s := rfl
  rw [same]
  refine ⟨args.work,args.id,args.ep,?_⟩
  change (SessionPut.X86_64.findInput s).mem.readSize .q (s.regs.rdi+8) = _
  rw [args.work,find_input_word,byteView_read64]
  · exact data.state
  · intro j hj
    exact st.spill _ (fun bad => v.stackScratch _ ⟨bad,put_inside (put_areas v).context j hj⟩)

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
    (t.regs.rdi).toNat + 16 ≤ 2^64 ∧
    (needleLoan t).Valid ∧ (endpointLoan t).Valid ∧
    (t.mem.readSize .q (context t)).toNat +
      SessionFind.sessionsOffset + SessionFind.slotCount * SessionFind.slotSize ≤ 2^64 := by
  have area := put_areas v
  rw [h.work,needleLoan,h.id,endpointLoan,h.ep,h.state]
  have room := area.room
  exact ⟨by omega,area.id.1,area.endpoint.1,area.tableBound⟩

end Discv5.OnHandshake.X86_64
