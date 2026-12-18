import ImportedProofs.Discv5OnHandshake.ARM64PutScan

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

variable {text : Word → Prop}

theorem put_entry (v : l.Valid d) (call : AtChild base l q .put s)
    (work : q.work = l.scratch.base) (data : Cache l i s.mem)
    (host : PutHost l (childPC base (targetChild .put)) (sitePC base (resumeSite .put)) s text) :
    EntryPolicy (childPC base (targetChild .put)) (sitePC base (resumeSite .put)) s := by
  have args := put_args call work
  have area := put_areas v
  have st := put_stack_bounds v call (childPC base (targetChild .put))
  have slot := put_windows v args data
  have writes := put_writes host st area args slot
  have find := put_find v call args data host.find (fun a h => (host.separate a h).1)
  obtain ⟨f,g⟩ := put_copy_frames v host args st slot
  obtain ⟨c1,c2,r1,r2⟩ := put_links (childPC base (targetChild .put))
  unfold putPC at c1 c2 r1 r2
  refine ⟨host.image,call.live,?_,fun j _ => host.stops j,host.stops _,host.findStop,
    ?_,?_,st.lower,st.aligned,writes.codeStack,fun j hj => (host.spill st j hj).2,find,
    ?_,?_,writes,put_find_safe st host,?_,?_,?_,?_,put_abi v st slot,put_inputs v st args slot,
    put_write_safe v host st args slot,put_apart v st args data,call.link⟩
  · rw [call.pc,SessionPut.ARM64.sitePC]
    exact (BitVec.add_zero _).symm
  · rw [c1]
    exact host.copyOutside
  · rw [c2]
    exact host.copyOutside
  · rw [c1,r1,args.id]
    exact copy_access v host st call.live (j := 39) (by decide) area.id slot.first
  · rw [c2,r2,args.ep]
    exact copy_access v host st call.live (j := 43) (by decide) area.endpoint slot.second
  · rw [c1,r1]
    exact f
  · rw [c2,r2]
    exact g
  · rw [args.ep]
    exact fun j hj bad => v.stateScratch _ ⟨window_hit slot.first bad,put_inside area.endpoint j hj⟩
  · exact fun j b hb bad => (host.separate _ (host.own j b hb)).2 (window_hit slot.first bad)

end Discv5.OnHandshake.ARM64
