import ImportedProofs.Discv5OnHandshake.CachePublic
import ImportedProofs.Discv5OnHandshake.X86_64Install

namespace Discv5.OnHandshake.X86_64
open SendMessage (Layout tableSlot slot_address)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open SessionFind.X86_64 (table slotData slotAddress context request endpointBytes needle endpoint)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open DeriveKeys.X86_64 (copy_octets)
open AES128GHASH.RV64 (octets)

set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {base : Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {i : Input} {k : SessionKeys} {s t : Cpu}

open SessionPut.ExpectedX86_64 (EntryPolicy PublicInputs Completed)

theorem put_scan (args : PutArgs l s) (data : Cache l i (byteView s.mem)) :
    ScanPublic (request s) (endpointBytes s) (slotData s) i := by
  have id : request s = field (byteView s.mem) (l.scratch.base+176) := by
    funext j
    unfold request needle
    rw [args.id]
    rfl
  have ep : endpointBytes s = field (byteView s.mem) (l.scratch.base+32) := by
    funext j
    unfold endpointBytes endpoint
    rw [args.ep]
    rfl
  rw [id,ep,funext (put_slots args data)]
  exact ⟨data.sender,data.endpoint,data.slots⟩

theorem put_pair {q' : Pointers} {u v : Cpu} {i' : Input}
    {a b : SessionFind.X86_64.Authority} {xs ys : List SessionPut.X86_64.Access}
    (call : AtChild base l q .put s) (other : AtChild base l q' .put u)
    (work : q.work = l.scratch.base) (work' : q'.work = l.scratch.base)
    (data : Cache l i (byteView s.mem)) (data' : Cache l i' (byteView u.mem))
    (pub : CachePublic i i') (entry : EntryPolicy a (putGrants a) (putGrants a) (sitePC base (resumeSite .put)) s)
    (entry' : EntryPolicy b (putGrants b) (putGrants b) (sitePC base (resumeSite .put)) u)
    (run : Completed (sitePC base (resumeSite .put)) s t xs)
    (run' : Completed (sitePC base (resumeSite .put)) u v ys) : xs = ys := by
  have args := put_args call work
  have args' := put_args other work'
  obtain ⟨sender,endpoint,markers,ids,eps⟩ :=
    (put_scan args data).compare (put_scan args' data') pub
  have publicArgs : PublicInputs s u :=
    ⟨call.pc.trans other.pc.symm,call.sp.trans other.sp.symm,call.link.trans other.link.symm,
      args.work.trans args'.work.symm,args.id.trans args'.id.symm,args.ep.trans args'.ep.symm,
      args.write.trans args'.write.symm,args.read.trans args'.read.symm,
      (put_table args data).trans (put_table args' data').symm,sender,endpoint,markers,ids,eps⟩
  exact (_root_.X86_64.discv5_session_put.equal.disclosure _ _ _ _ _ _ _ _ _ _ _ _ _ _
    entry entry' publicArgs run run').1

end Discv5.OnHandshake.X86_64
