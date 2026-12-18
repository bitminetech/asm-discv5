import ImportedProofs.Discv5OnHandshake.ARM64PutLookup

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

open SessionFind.ARM64 (context slotAddress table)
open SendMessage.ARM64 (FindHost)

theorem put_find {code : Word → Prop} {entry : Word}
    (v : l.Valid d) (call : AtChild base l q .put s)
    (args : PutArgs l s) (data : Cache l i s.mem)
    (host : FindHost l code (findEntryProxy entry s))
    (sep : ∀ a, code a → ¬l.stack.Contains a) :
    SessionFind.ARM64.Entry (findEntryProxy entry s) := by
  have st := put_stack_bounds v call entry
  have layout := lookup_data entry args data
  obtain ⟨ctx,id,ep,tab⟩ := layout.regions v
  obtain ⟨room,nv,ev,bound⟩ := layout.bounds v
  have slot (k : Nat) : slotAddress (table (findEntryProxy entry s)) k = (l.slot k).base := by
    rw [slotAddress,layout.table_eq]
    exact SendMessage.slot_address l k
  have source (k : Nat) (hk : k < 256) (j : Nat) (hj : j < 112) :=
    host.read _ (.inr (.inl (put_inside
      ((Layout.slot_inside v hk).trans (Layout.session_inside v)) j hj)))
  have area := put_areas v
  refine ⟨call.live,host.callerImage,host.calleeImage,host.callerValid,host.calleeValid,
    host.calleeBelow,host.separateCode,st.findLower,st.localAligned,host.stackRead,host.stackWrite,
    room,ev,nv,bound,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,host.returnOutside,
    host.returnAligned,host.returnExecutable⟩
  · rw [layout.table_eq]
    exact SendMessage.slot_nonzero (j := 0) v (by decide)
  · rw [context,layout.work]
    exact host.contextGrant
  · rw [layout.id]
    exact fun j hj => host.read _ (.inr (.inr (.inl (put_inside area.id j hj))))
  · rw [layout.ep]
    exact fun j hj => host.read _ (.inr (.inr (.inl (put_inside area.endpoint j hj))))
  · intro k hk
    rw [slot]
    exact host.marker k hk
  · intro k hk _ j hj
    rw [slot,BitVec.add_zero]
    exact source k hk j (by omega)
  · intro k hk _ j hj
    rw [slot,BitVec.add_assoc,← BitVec.ofNat_add]
    exact source k hk (32+j) (by omega)
  · exact fun a h bad => sep a (host.image a (.inl h)) (st.nested a bad)
  · exact fun a h bad => sep a (host.image a (.inr h)) (st.nested a bad)
  · exact fun a h bad => v.stackScratch a ⟨st.nested a bad,ctx a h⟩
  · exact fun a h bad => v.stackScratch a ⟨st.nested a bad,id a h⟩
  · exact fun a h bad => v.stackScratch a ⟨st.nested a bad,ep a h⟩
  · exact fun a h bad => v.stackState a ⟨st.nested a bad,tab a h⟩

end Discv5.OnHandshake.ARM64
