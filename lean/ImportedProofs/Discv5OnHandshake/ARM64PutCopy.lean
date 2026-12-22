import ImportedProofs.Discv5OnHandshake.ARM64PutHost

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

open SessionPut.ARM64 (copyTarget)
variable {text : Word → Prop} {entry ret src dst : Word}

theorem copy_access (v : l.Valid d) (host : PutHost l entry ret s text)
    (st : PutStack l entry s) (live : s.status = .Running)
    {j : SessionPut.ARM64.Site} (hj : j ∈ [39,43])
    (input : Within ⟨src,32⟩ l.scratch) (output : Within ⟨dst,32⟩ l.stateArea) :
    CopyAccess s (copyTarget entry) (putPC entry j) (Bucket.ARM64.stack s).base dst src := by
  refine ⟨host.copy,live,host.copyReturn j hj,?_,?_,?_,?_,host.copyValid,input.1,output.1,
    st.localAligned,(host.image j).1,(host.image j).2.1⟩
  · simpa only [BitVec.add_zero] using
      host.write_at (off := 0) (width := 32) output (by decide)
  · simpa only [BitVec.add_zero] using
      host.read_at (off := 0) (width := 32) input (by decide)
  · exact fun a h bad => (host.separate a (host.copies a h)).2 (window_hit output bad)
  · exact fun a h bad => v.stateScratch _ ⟨window_hit output bad,window_hit input h⟩

theorem copy_frame (host : PutHost l entry ret s text)
    (j : SessionPut.ARM64.Site) {keep : Word → Prop}
    (input : ∀ b < 32, keep (src + BitVec.ofNat 64 b))
    (output : ∀ b < 32, keep (dst + BitVec.ofNat 64 b))
    (code : ∀ a, text a → keep a) :
    CopyFramePolicy (copyTarget entry) (putPC entry j) dst src keep := by
  refine ⟨input,output,fun b h => code _ (host.own j b h),?_⟩
  intro i b hb
  exact code _ (host.copies _ ⟨4 * i.val+b,by omega,by rw [BitVec.ofNat_add,BitVec.add_assoc]⟩)

theorem put_copy_frames (v : l.Valid d) (host : PutHost l entry ret s text)
    (args : PutArgs l s) (st : PutStack l entry s) (slot : SlotWindows l (selectedAtEntry s)) :
    CopyFramePolicy (copyTarget entry) (putPC entry 39) (selectedAtEntry s) (s.readReg64 .x1)
      (OutsideStack entry s) ∧
    CopyFramePolicy (copyTarget entry) (putPC entry 43) (selectedAtEntry s+32#64) (s.readReg64 .x2)
      (fun a => ¬Zero.ARM64.Within (Bucket.ARM64.stack s).base 96 a ∧
        ¬(SessionFind.ARM64.stack (findEntryProxy entry s)).Contains a ∧
        ¬Copy.ARM64.Within (selectedAtEntry s) 32 a) := by
  rw [args.id,args.ep]
  have area := put_areas v
  have sc (a) (h : l.scratch.Contains a) := st.outside (fun bad => v.stackScratch a ⟨bad,h⟩)
  have state (a) (h : l.stateArea.Contains a) := st.outside (fun bad => v.stackState a ⟨bad,h⟩)
  have code (a) (h : text a) := st.outside (host.separate a h).1
  refine ⟨copy_frame host 39 (fun b h => sc _ (put_inside area.id b h))
    (fun b h => state _ (put_inside slot.first b h)) code,?_⟩
  apply copy_frame host 43
  · intro b h
    have hit := put_inside area.endpoint b h
    exact ⟨(sc _ hit).1,(sc _ hit).2,fun bad => v.stateScratch _ ⟨window_hit slot.first bad,hit⟩⟩
  · intro b h
    have hit := state _ (put_inside slot.second b h)
    exact ⟨hit.1,hit.2,fun bad => slot.apart _ ⟨ofWithin _ slot.first.1 bad,
      Crypto.ARM64.Imported.caller_region_contains_offset _ slot.second.1 b h⟩⟩
  · intro a h
    exact ⟨(code a h).1,(code a h).2,fun bad => (host.separate a h).2 (window_hit slot.first bad)⟩

end Discv5.OnHandshake.ARM64
