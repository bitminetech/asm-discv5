import ImportedProofs.Discv5OnHandshake.RISCV64PutFrame
import ImportedProofs.Discv5PacketEncode.RISCV64Platform

namespace Discv5.OnHandshake.RISCV64
open SendMessage (Layout tableSlot slot_address)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open SessionFind.RISCV64 (table slotData slotAddress context request endpointBytes needle endpoint scratch statePointer)
open LogDistance.RISCV64 (Machine)
open Bucket.RISCV64 (Placement view)
open PacketEncode.RISCV64 (ramView view_word)
open SessionPut.RISCV64 (readKey writeKey clockValue clock)

set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {base : Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {i : Input} {k : SessionKeys} {s t : Machine} {p : Placement}

open SessionPut.RISCV64 (Entry Completed)
open PacketEncode.RISCV64 (fixedRegs)

theorem put_run (v : l.Valid d) (arch : l.isa = .riscv64)
    (call : AtChild base l q .put s) (work : q.work = l.scratch.base)
    (data : Cache l i (ramView p s)) (keys : KeyBytes l i k (ramView p s))
    (mapping : PutMapping p l)
    (entry : Entry p s (childPC base (targetChild .put))) :
    ∃ t xs, Completed (childPC base (targetChild .put)) s t xs ∧ xs.length ≤ 155945 ∧
      Resume base l q .put t ∧ fixedRegs t = fixedRegs s ∧
      t.regs.get? .x10 = some (chosenSlot l i).base ∧
      Installed l i k (ramView p s) (ramView p t) := by
  have args := put_args call work
  have root := _root_.RISCV64.discv5_session_put.equal
  obtain ⟨t,xs,done,limit,_⟩ := root.termination _ _ _ entry
  have effect := root.reference _ _ _ _ _ entry done
  have frame := root.memorySafety _ _ _ _ _ entry done
  obtain ⟨rest,saved⟩ := put_frame (t := t) v call args data mapping frame.2.1
  obtain ⟨pc,sp,regs,kept⟩ := root.abi _ _ _ _ _ entry done
  have link : some (LogDistance.RISCV64.link s) = s.regs.get? .x1 := by
    simp only [LogDistance.RISCV64.link,call.link,Option.getD_some]
  have back : Back s t := ⟨pc.trans link,sp,regs 11 (by decide),regs 4 (by decide),
    regs 2 (by decide),regs 3 (by decide),regs 6 (by decide),regs 5 (by decide)⟩
  refine ⟨t,xs,done,limit,back.resume arch call,?_,effect.1.trans (congrArg some (put_selected args data)),
    put_bytes args data keys effect.2.1,rest,saved⟩
  exact Prod.ext (kept.registers .x3 (by decide)) (kept.registers .x4 (by decide))

end Discv5.OnHandshake.RISCV64
