import ImportedProofs.Discv5OnHandshake.CachePublic
import ImportedProofs.Discv5OnHandshake.RISCV64Install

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

open SessionPut.RISCV64 (Entry PublicEq Completed)

theorem put_scan (args : PutArgs l s) (data : Cache l i (ramView p s)) :
    ScanPublic (request p s) (endpointBytes p s) (slotData p s) i := by
  have id : request p s = field (ramView p s) (l.scratch.base+176) := by
    funext j
    unfold request needle
    rw [args.id]
    rfl
  have ep : endpointBytes p s = field (ramView p s) (l.scratch.base+32) := by
    funext j
    unfold endpointBytes endpoint
    rw [args.ep]
    rfl
  rw [id,ep,funext (put_slots args data)]
  exact ⟨data.sender,data.endpoint,data.slots⟩

theorem put_pair {q' : Pointers} {u v : Machine} {i' : Input}
    {p' : Placement} {xs ys : List SessionPut.RISCV64.Access}
    (call : AtChild base l q .put s) (other : AtChild base l q' .put u)
    (work : q.work = l.scratch.base) (work' : q'.work = l.scratch.base)
    (data : Cache l i (ramView p s)) (data' : Cache l i' (ramView p' u))
    (pub : CachePublic i i') (entry : Entry p s (childPC base (targetChild .put)))
    (entry' : Entry p' u (childPC base (targetChild .put)))
    (run : Completed (childPC base (targetChild .put)) s t xs)
    (run' : Completed (childPC base (targetChild .put)) u v ys) : xs = ys := by
  have args := put_args call work
  have args' := put_args other work'
  obtain ⟨sender,endpoint,markers,ids,eps⟩ :=
    (put_scan args data).compare (put_scan args' data') pub
  have h := put_layout call args data
  have g := put_layout other args' data'
  have link : LogDistance.RISCV64.link s = LogDistance.RISCV64.link u := by
    simp only [LogDistance.RISCV64.link,call.link,other.link]
  have publicArgs : PublicEq p p' s u :=
    ⟨h.sp.trans g.sp.symm,link,h.work.trans g.work.symm,h.id.trans g.id.symm,h.ep.trans g.ep.symm,
      h.write.trans g.write.symm,h.read.trans g.read.symm,h.tab.trans g.tab.symm,
      sender,endpoint,markers,ids,eps⟩
  exact (_root_.RISCV64.discv5_session_put.equal.publicTrace _ _ _ _ _ _ _ _ _
    entry entry' publicArgs run run').1

end Discv5.OnHandshake.RISCV64
