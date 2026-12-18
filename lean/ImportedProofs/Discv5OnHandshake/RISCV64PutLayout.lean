import ImportedProofs.Discv5OnHandshake.PutAreas
import ImportedProofs.Discv5OnHandshake.RISCV64PutRun

namespace Discv5.OnHandshake.RISCV64
open SendMessage (Layout)
open SessionPut.RISCV64
open SessionFind.RISCV64 (statePointer context)
open LogDistance.RISCV64 (Machine link)
open Bucket.RISCV64 (Placement view savedGpr)
open PacketEncode.RISCV64 (ramView view_word)
open OnMessagePacket (local_slice callSP)
open EthLibIdentity.Networking.Discv5 (SessionKeys)

set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {base : Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {i : Input} {k : SessionKeys} {s t : Machine} {p : Placement}

structure PutLayout (p : Placement) (s : Machine) (l : Layout) : Prop where
  sp : stackPointer s = callSP l
  work : scratch s = l.scratch.base
  id : needle s = l.scratch.base+176
  ep : endpoint s = l.scratch.base+32
  write : writeKey s = l.scratch.base+13080
  read : SessionPut.RISCV64.readKey s = l.scratch.base+13064
  state : statePointer p s = l.state
  tab : table p s = l.sessionArea.base

theorem put_layout (call : AtChild base l q .put s) (args : PutArgs l s)
    (data : Cache l i (ramView p s)) : PutLayout p s l := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,put_table args data⟩
  · simp only [stackPointer,SessionFind.RISCV64.stackPointer,call.sp,Option.getD_some]
  · simp only [scratch,SessionFind.RISCV64.scratch,args.work,Option.getD_some]
  · simp only [needle,SessionFind.RISCV64.needle,args.id,Option.getD_some]
  · simp only [endpoint,SessionFind.RISCV64.endpoint,args.ep,Option.getD_some]
  · simp only [writeKey,args.write,Option.getD_some]
  · simp only [SessionPut.RISCV64.readKey,args.read,Option.getD_some]
  · unfold statePointer context
    simp only [SessionFind.RISCV64.scratch,args.work,Option.getD_some]
    rw [← view_word]
    exact data.state

theorem PutLayout.stack_in (layout : PutLayout p s l) (v : l.Valid d)
    {a : Word} (h : (SessionPut.RISCV64.stack s).Contains a) : l.stack.Contains a :=
  (put_stack v layout.sp 224 (by decide)).2 _ h

theorem PutLayout.inputs (layout : PutLayout p s l) (v : l.Valid d) (a : Word)
    (h : SessionFind.RISCV64.InputData p s a ∨ (clockLoan s).Contains a ∨
      (writeKeyLoan s).Contains a ∨ (readKeyLoan s).Contains a) :
    l.scratch.Contains a ∨ l.stateArea.Contains a := by
  have area := put_areas v
  rcases h with (ctx|tab|id|ep)|clockAt|write|read
  · change (Baseline.Region.mk (scratch s + 8) 8).Contains a at ctx
    rw [layout.work] at ctx
    exact .inl (area.context.2 a ctx)
  · change (Baseline.Region.mk (table p s) (256*112)).Contains a at tab
    rw [layout.tab] at tab
    exact .inr (area.table.2 a tab)
  · change (Baseline.Region.mk (needle s) 32).Contains a at id
    rw [layout.id] at id
    exact .inl (area.id.2 a id)
  · change (Baseline.Region.mk (endpoint s) 32).Contains a at ep
    rw [layout.ep] at ep
    exact .inl (area.endpoint.2 a ep)
  · rw [clockLoan,clock,layout.work] at clockAt
    exact .inl (area.clock.2 a clockAt)
  · rw [writeKeyLoan,layout.write] at write
    exact .inl (area.write.2 a write)
  · rw [readKeyLoan,layout.read] at read
    exact .inl (area.read.2 a read)

end Discv5.OnHandshake.RISCV64
