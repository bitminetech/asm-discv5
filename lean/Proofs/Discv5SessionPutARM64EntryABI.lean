import Proofs.Discv5SessionPutARM64PrologueSaved
import Proofs.Discv5SessionPutARM64FindFrameSP
import Proofs.Discv5SessionPutARM64CopiesSlotFrameSP
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

theorem entry_through_return_abi {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (0 : Site))
    (stops : ∀ i : Site, i.val ≤ 41 → sitePC base i ≠ stop)
    (lower : 96 ≤ s.sp.toNat) (aligned : s.sp.toNat % 16 = 0)
    (separate : ∀ (i : Site) (j : Nat), j < 4 →
      ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 (sitePC base i + BitVec.ofNat 64 j))
    (writable : ∀ k < 12, s.mem.canWrite ((Discv5.Bucket.ARM64.stack s).base + BitVec.ofNat 64 (8*k)) 8 = true) :
    ∃ v initial, Replay base stop s initial v ∧ v.pc = sitePC base (15 : Site) ∧
      let linked := (v.writeReg64 .lr (v.pc + 4#64)).setPC (v.pc + (-236#64))
      Discv5.SessionFind.ARM64.Entry linked →
      (∀ (i : Site) (j : Nat), j < 4 → ¬(Discv5.SessionFind.ARM64.stack linked).Contains (sitePC base i + BitVec.ofNat 64 j)) →
      ¬Discv5.SessionFind.ARM64.CodeRegion linked stop →
      (∀ j < 12, ∀ k < 8, ¬(Discv5.SessionFind.ARM64.stack linked).Contains (v.sp+BitVec.ofNat 64 (8*j)+BitVec.ofNat 64 k)) →
      ∃ t trace, Replay base stop s trace t ∧ t.pc = sitePC base (38 : Site) ∧
        let first := (t.writeReg64 .lr (t.pc + 4#64)).setPC (t.pc + (-7112#64))
        Discv5.Copy.ARM64.Entry first → ¬Discv5.Copy.ARM64.Within first.pc 48 stop →
        (∀ (i : Site) (j : Nat), j < 4 → ¬Discv5.Copy.ARM64.Within
          (Discv5.Copy.ARM64.destination first) (Discv5.Copy.ARM64.size first) (sitePC base i + BitVec.ofNat 64 j)) →
        (∀ j < 12, ∀ k < 8, ¬Discv5.Copy.ARM64.Within (t.readReg64 (.gpr 23)) 64 (t.sp+BitVec.ofNat 64 (8*j)+BitVec.ofNat 64 k)) →
        ∃ u mid, Replay base stop s mid u ∧ u.pc = sitePC base (42 : Site) ∧
          let second := (u.writeReg64 .lr (u.pc + 4#64)).setPC (u.pc + (-7128#64))
          Discv5.Copy.ARM64.Entry second → ¬Discv5.Copy.ARM64.Within second.pc 48 stop → u.pc ≠ stop →
          ∃ w tail, Replay base stop s tail w ∧ w.pc = sitePC base (43 : Site) ∧
            (WriteReady base stop w →
              (∀ j < 12, ∀ k < 8, ∀ off ∈ [64,72,80,88,96,104], ¬Discv5.Zero.ARM64.Within
                (w.readReg64 (.gpr 23)+BitVec.ofNat 64 off) 8 (w.sp+BitVec.ofNat 64 (8*j)+BitVec.ofNat 64 k)) →
              ∃ z full, Replay base stop s full z ∧ z.pc = s.readReg64 .lr ∧ z.sp = s.sp ∧
                z.readReg64 (.gpr 29) = s.readReg64 (.gpr 29) ∧
                ∀ r : BitVec 5, (r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 24 ∨
                  r = 25 ∨ r = 26 ∨ r = 27 ∨ r = 28) → z.readReg64 (.gpr r) = s.readReg64 (.gpr r)) := by
  obtain ⟨initial,v,run,vpc,mem,vsp,status,v28,_,_,_,_,v0,_,_,words⟩ :=
    entry_to_find_call loaded running pc (fun i hi => stops i (by omega)) lower aligned separate writable
  have vSaved : SavedOriginal v s := prologue_saved_original vsp words
  refine ⟨v,initial,run,vpc,?_⟩
  dsimp only
  intro entry findSeparate findStop childApart
  let linked := (v.writeReg64 .lr (v.pc + 4#64)).setPC (v.pc + (-236#64))
  have image : ImageLoaded base v.mem := mem ▸ prologue_image_after 6 (by decide) loaded separate
  have live : v.status = .Running := status.trans running
  have context : linked.readReg64 (.gpr 28)+8#64 = Discv5.SessionFind.ARM64.context linked := by
    simp [linked,Discv5.SessionFind.ARM64.context,State.setPC,State.writeReg64,State.readReg64,
      RegFile.read,RegFile.write] at v28 v0 ⊢
    rw [v28,v0]
  obtain ⟨events,t,find,tpc,dst,len,_,timage,tlive,slot,_,frame,_,tsp⟩ := find_replay_frame_sp image live vpc
    (vpc ▸ stops 15 (by decide)) entry context findSeparate (fun i _ hi => stops i (by omega))
    (fun i _ hi => stops i (by omega)) findStop
  have tSaved : SavedOriginal t s := saved_original_transfer vSaved tsp (fun j hj k hk => frame _ (childApart j hj k hk))
  refine ⟨t,_,Replay.append run find,tpc,?_⟩
  intro first firstStop firstSeparate slotApart
  obtain ⟨u,mid,copies,upc,next⟩ := both_copies_slot_frame_sp timage tlive tpc (tpc ▸ stops 38 (by decide))
    first firstStop (dst.trans slot.symm) len firstSeparate (fun i _ hi => stops i (by omega))
  refine ⟨u,_,Replay.append (Replay.append run find) copies,upc,?_⟩
  intro second secondStop secondOutside
  obtain ⟨w,tail,writeStart,wpc,wlive,_,frame2,_,wsp⟩ := next second secondStop secondOutside
  have wSaved : SavedOriginal w s := saved_original_transfer tSaved wsp (fun j hj k hk => frame2 _ (slotApart j hj k hk))
  refine ⟨w,_,Replay.append (Replay.append run find) writeStart,wpc,?_⟩
  intro ready writeApart
  obtain ⟨z,full,ret,zpc,zsp,fp,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28⟩ := write_through_return_abi ready wlive wpc wSaved writeApart
  refine ⟨z,_,Replay.append (Replay.append (Replay.append run find) writeStart) ret,zpc,zsp,fp,?_⟩
  intro r hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
end Discv5.SessionPut.ARM64
