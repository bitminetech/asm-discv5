import ImportedProofs.Discv5OnHandshake.RISCV64PutEntry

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

theorem install (v : l.Valid d) (arch : l.isa = .riscv64)
    (call : AtChild base l q .put s) (work : q.work = l.scratch.base)
    (data : Cache l i (ramView p s)) (keys : KeyBytes l i k (ramView p s))
    (host : PutHost p s l (childPC base (targetChild .put)) (sitePC base (resumeSite .put))) :
    Entry p s (childPC base (targetChild .put)) ∧
    ∃ t xs, Completed (childPC base (targetChild .put)) s t xs ∧ xs.length ≤ 155945 ∧
      Resume base l q .put t ∧ fixedRegs t = fixedRegs s ∧
      t.regs.get? .x10 = some (chosenSlot l i).base ∧
      Installed l i k (ramView p s) (ramView p t) := by
  have entry := put_entry v call work data host
  exact ⟨entry,put_run v arch call work data keys (host.ram.mapping v) entry⟩

end Discv5.OnHandshake.RISCV64
