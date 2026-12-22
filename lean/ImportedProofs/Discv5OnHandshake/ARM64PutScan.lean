import ImportedProofs.Discv5OnHandshake.ARM64PutWrites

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

open SessionFind.ARM64 (slotAddress table)
variable {text : Word → Prop} {entry ret : Word}

theorem put_windows (v : l.Valid d) (args : PutArgs l s) (data : Cache l i s.mem) :
    SlotWindows l (selectedAtEntry s) := by
  have eq := put_selected args data
  unfold selectedAddress slotAddress SessionFind.slotSize at eq
  rw [Nat.mul_comm] at eq
  exact slot_windows v eq

theorem put_find_safe (st : PutStack l entry s) (host : PutHost l entry ret s text) :
    FindSafety entry s := by
  constructor
  · intro i j hj
    apply (st.outside (host.separate _ (host.find.image _ (.inl ?_))).1).1
    rw [SessionFind.ARM64.sitePC,BitVec.add_assoc,← BitVec.ofNat_add]
    exact Bucket.ARM64.offset_in host.find.callerValid (by change 4 * i.val+j < 168; omega)
  · intro i hi j hj
    apply (st.outside (host.separate _ (host.find.image _ (.inr ?_))).1).1
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    change i < 11 at hi
    exact Bucket.ARM64.offset_in host.find.calleeValid (by change 4 * i+j < 44; omega)
  · exact fun i j hj => (st.outside (host.separate _ (host.own i j hj)).1).2

theorem put_apart (v : l.Valid d) (st : PutStack l entry s) (args : PutArgs l s)
    (data : Cache l i s.mem) (a : Word)
    (h : (∃ j < 8, a = s.readReg64 .x0+8#64+BitVec.ofNat 64 j) ∨
      (∃ k < 256, ∃ j < 8, a = slotAddress (table s) k + 64#64 + BitVec.ofNat 64 j) ∨
      (∃ k < 256, ∃ j < 32, a = slotAddress (table s) k + 0#64 + BitVec.ofNat 64 j) ∨
      (∃ k < 256, ∃ j < 32, a = slotAddress (table s) k + 32#64 + BitVec.ofNat 64 j) ∨
      (∃ j < 32, a = s.readReg64 .x1+BitVec.ofNat 64 j) ∨
      (∃ j < 32, a = s.readReg64 .x2+BitVec.ofNat 64 j)) :
    ¬Zero.ARM64.Within (Bucket.ARM64.stack s).base 96 a := by
  have area := put_areas v
  have sc (b) (hit : l.scratch.Contains b) :=
    (st.outside (fun bad => v.stackScratch b ⟨bad,hit⟩)).1
  have state (b) (hit : l.stateArea.Contains b) :=
    (st.outside (fun bad => v.stackState b ⟨bad,hit⟩)).1
  have sub (k : Nat) (hk : k < 256) := (Layout.slot_inside v hk).trans area.table
  simp only [slotAddress,put_table args data,SendMessage.slot_address,args.work,args.id,args.ep] at h
  rcases h with ⟨j,hj,rfl⟩|⟨k,hk,j,hj,rfl⟩|⟨k,hk,j,hj,rfl⟩|⟨k,hk,j,hj,rfl⟩|
    ⟨j,hj,rfl⟩|⟨j,hj,rfl⟩
  · exact sc _ (put_inside area.context j hj)
  · exact state _ (put_inside_add (sub k hk) 64 j (by change 64+j < 112; omega))
  · exact state _ (put_inside_add (sub k hk) 0 j (by change 0+j < 112; omega))
  · exact state _ (put_inside_add (sub k hk) 32 j (by change 32+j < 112; omega))
  · exact sc _ (put_inside area.id j hj)
  · exact sc _ (put_inside area.endpoint j hj)

end Discv5.OnHandshake.ARM64
