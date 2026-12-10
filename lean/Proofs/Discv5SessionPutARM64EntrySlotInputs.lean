import Proofs.Discv5SessionPutARM64SlotReferenceInputs
import Proofs.Discv5SessionPutARM64FindInputRegs
import Proofs.Discv5SessionPutARM64PrologueSaved
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

theorem entry_slot_reference_inputs {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (0 : Site))
    (stops : ∀ i : Site, i.val ≤ 41 → sitePC base i ≠ stop)
    (lower : 96 ≤ s.sp.toNat) (aligned : s.sp.toNat % 16 = 0)
    (separate : ∀ (i : Site) (j : Nat), j < 4 →
      ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 (sitePC base i + BitVec.ofNat 64 j))
    (writable : ∀ k < 12, s.mem.canWrite ((Discv5.Bucket.ARM64.stack s).base + BitVec.ofNat 64 (8*k)) 8 = true) :
    ∃ v initial, Replay base stop s initial v ∧ v.pc = sitePC base (15 : Site) ∧
      v.mem = s.mem.writeBytes (Discv5.Bucket.ARM64.stack s).base (Discv5.Bucket.ARM64.savedBytes s 6) ∧ v.sp = (Discv5.Bucket.ARM64.stack s).base ∧ v.status = s.status ∧
      v.readReg64 .x0 = s.readReg64 .x0 ∧ v.readReg64 .x1 = s.readReg64 .x1 ∧ v.readReg64 .x2 = s.readReg64 .x2 ∧
      let linked := (v.writeReg64 .lr (v.pc + 4#64)).setPC (v.pc + (-236#64))
      Discv5.SessionFind.ARM64.Entry linked →
      (∀ (i : Site) (j : Nat), j < 4 → ¬(Discv5.SessionFind.ARM64.stack linked).Contains (sitePC base i + BitVec.ofNat 64 j)) →
      ¬Discv5.SessionFind.ARM64.CodeRegion linked stop →
      ∃ t trace, Replay base stop s trace t ∧ t.pc = sitePC base (38 : Site) ∧
        t.readReg64 (.gpr 23) = scanSlot (Discv5.SessionFind.ARM64.table linked)
          (selected (Discv5.SessionFind.ARM64.slotData linked) (Discv5.SessionFind.ARM64.request linked) (Discv5.SessionFind.ARM64.endpointBytes linked)) ∧
        t.readReg64 .x0 = t.readReg64 (.gpr 23) ∧ t.readReg64 .x2 = 32#64 ∧ t.sp = v.sp ∧ t.status = .Running ∧
        t.readReg64 .x1 = s.readReg64 .x1 ∧ t.readReg64 (.gpr 20) = s.readReg64 .x2 ∧
        (∀ a, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 a →
          ¬(Discv5.SessionFind.ARM64.stack linked).Contains a → t.mem.cells a = s.mem.cells a) ∧
        let first := (t.writeReg64 .lr (t.pc + 4#64)).setPC (t.pc + (-7112#64))
        Discv5.Copy.ARM64.Entry first → ¬Discv5.Copy.ARM64.Within first.pc 48 stop →
        (∀ i < 32, ¬Discv5.Copy.ARM64.Within (t.readReg64 (.gpr 23)) 32 (t.readReg64 (.gpr 20)+BitVec.ofNat 64 i)) →
        (∀ (i : Site) (j : Nat), j < 4 → ¬Discv5.Copy.ARM64.Within (Discv5.Copy.ARM64.destination first) (Discv5.Copy.ARM64.size first) (sitePC base i + BitVec.ofNat 64 j)) →
        ∃ u mid, Replay base stop s mid u ∧ u.pc = sitePC base (42 : Site) ∧
          u.readReg64 .x0 = t.readReg64 (.gpr 23)+32#64 ∧ u.readReg64 .x1 = t.readReg64 (.gpr 20) ∧ u.readReg64 .x2 = 32#64 ∧ u.sp = t.sp ∧ u.status = .Running ∧
          (∀ a, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 a →
            ¬(Discv5.SessionFind.ARM64.stack linked).Contains a → ¬Discv5.Copy.ARM64.Within (t.readReg64 (.gpr 23)) 32 a → u.mem.cells a = s.mem.cells a) ∧
          let second := (u.writeReg64 .lr (u.pc + 4#64)).setPC (u.pc + (-7128#64))
          Discv5.Copy.ARM64.Entry second → ¬Discv5.Copy.ARM64.Within second.pc 48 stop → u.pc ≠ stop →
          ∃ w tail, Replay base stop s tail w ∧ w.pc = sitePC base (43 : Site) ∧
            w.readReg64 (.gpr 23) = t.readReg64 (.gpr 23) ∧ w.sp = t.sp ∧
            w.readReg64 (.gpr 21) = s.readReg64 .x3 ∧ w.readReg64 (.gpr 22) = s.readReg64 .x4 ∧ w.readReg64 (.gpr 28) = s.readReg64 .x0 ∧
            (∀ a, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 a →
              ¬(Discv5.SessionFind.ARM64.stack linked).Contains a →
              ¬Discv5.Copy.ARM64.Within (t.readReg64 (.gpr 23)) 64 a → w.mem.cells a = s.mem.cells a) ∧
            (∀ a, ¬(Discv5.SessionFind.ARM64.stack linked).Contains a → ¬Discv5.Copy.ARM64.Within (t.readReg64 (.gpr 23)) 64 a → w.mem.cells a = v.mem.cells a) ∧
            (∀ a, w.mem.perm a = s.mem.perm a) ∧
            ((∀ j < 12, ∀ k < 8, ¬(Discv5.SessionFind.ARM64.stack linked).Contains (v.sp+BitVec.ofNat 64 (8*j)+BitVec.ofNat 64 k)) →
             (∀ j < 12, ∀ k < 8, ¬Discv5.Copy.ARM64.Within (t.readReg64 (.gpr 23)) 64 (t.sp+BitVec.ofNat 64 (8*j)+BitVec.ofNat 64 k)) → SavedOriginal w s) ∧
            (WriteReady base stop w →
             (∀ j < 2, ∀ k < 8, ∀ off ∈ [72,80], ¬Discv5.Zero.ARM64.Within (w.readReg64 (.gpr 23)+BitVec.ofNat 64 off) 8 (w.readReg64 (.gpr 22)+BitVec.ofNat 64 (8*j)+BitVec.ofNat 64 k)) →
             (∀ k < 8, ∀ off ∈ [72,80,88,96,104], ¬Discv5.Zero.ARM64.Within (w.readReg64 (.gpr 23)+BitVec.ofNat 64 off) 8 (w.readReg64 (.gpr 28)+24#64+BitVec.ofNat 64 k)) →
             ∃ z full, Replay base stop s full z ∧ ReturnRaw w z ∧ z.mem = finalWriteMem w ∧
               z.readReg64 .x0 = scanSlot (Discv5.SessionFind.ARM64.table linked)
                 (selected (Discv5.SessionFind.ARM64.slotData linked) (Discv5.SessionFind.ARM64.request linked) (Discv5.SessionFind.ARM64.endpointBytes linked)) ∧
               Discv5.Copy.ARM64.readBytes z.mem (t.readReg64 (.gpr 23)) 112 =
                (List.range 112).map (Discv5.SessionPut.payloadByte (Discv5.SessionPut.inserted
                  (fun i => t.mem.read8 (t.readReg64 .x1+BitVec.ofNat 64 i))
                  (fun i => t.mem.read8 (t.readReg64 (.gpr 20)+BitVec.ofNat 64 i))
                  (fun i => w.mem.read8 (w.readReg64 (.gpr 21)+BitVec.ofNat 64 i))
                  (fun i => w.mem.read8 (w.readReg64 (.gpr 22)+BitVec.ofNat 64 i))
                  (w.mem.read64 (w.readReg64 (.gpr 28)+24#64))))) := by
  obtain ⟨initial,v,run,vpc,mem,vsp,status,v28,v19,v20,v21,v22,v0,v1,v2,words⟩ :=
    entry_to_find_call loaded running pc (fun i hi => stops i (by omega)) lower aligned separate writable
  have vSaved : SavedOriginal v s := prologue_saved_original vsp words
  refine ⟨v,initial,run,vpc,mem,vsp,status,v0,v1,v2,?_⟩
  dsimp only
  intro entry findSeparate findStop
  let linked := (v.writeReg64 .lr (v.pc + 4#64)).setPC (v.pc + (-236#64))
  have image : ImageLoaded base v.mem := mem ▸ prologue_image_after 6 (by decide) loaded separate
  have live : v.status = .Running := status.trans running
  have context : linked.readReg64 (.gpr 28)+8#64 = Discv5.SessionFind.ARM64.context linked := by
    simp [linked,Discv5.SessionFind.ARM64.context,State.setPC,State.writeReg64,State.readReg64,
      RegFile.read,RegFile.write] at v28 v0 ⊢
    rw [v28,v0]
  obtain ⟨events,t,find,tpc,dst,len,tid,timage,tlive,slot,tep,frame,tperm,tsp,tregs⟩ := find_replay_input_regs image live vpc
    (vpc ▸ stops 15 (by decide)) entry context findSeparate (fun i _ hi => stops i (by omega))
    (fun i _ hi => stops i (by omega)) findStop
  have idReg : t.readReg64 .x1 = s.readReg64 .x1 := by
    simpa [linked,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using tid.trans v19
  have epReg : t.readReg64 (.gpr 20) = s.readReg64 .x2 := by
    simpa [linked,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using tep.trans v20
  refine ⟨t,_,Replay.append run find,tpc,slot,dst.trans slot.symm,len,tsp,tlive,idReg,epReg,?_,?_⟩
  · intro a outer child
    rw [frame a child,mem]
    apply Discv5.Copy.ARM64.writeBytes_outside
    simpa [Discv5.Bucket.ARM64.saved_length] using outer
  intro first firstStop sourceApart firstSeparate
  obtain ⟨u,mid,copies,upc,ux0,ux1,ux2,usp,ulive,midFrame,next⟩ := slot_reference_inputs_through_return timage tlive tpc (tpc ▸ stops 38 (by decide))
    first firstStop (dst.trans slot.symm) len sourceApart firstSeparate (fun i _ hi => stops i (by omega))
  refine ⟨u,_,Replay.append (Replay.append run find) copies,upc,ux0,ux1,ux2,usp,ulive,?_,?_⟩
  · intro a outer child apart
    rw [midFrame a apart,frame a child,mem]
    apply Discv5.Copy.ARM64.writeBytes_outside
    simpa [Discv5.Bucket.ARM64.saved_length] using outer
  intro second secondStop outside
  obtain ⟨w,tail,writing,wpc,wslot,frame2,perms,wsp,wregs,finish⟩ := next second secondStop outside
  refine ⟨w,_,Replay.append (Replay.append run find) writing,wpc,wslot,wsp,
    (wregs 21 (by simp)).trans ((tregs 21 (by simp)).trans v21),
    (wregs 22 (by simp)).trans ((tregs 22 (by simp)).trans v22),
    (wregs 28 (by simp)).trans ((tregs 28 (by simp)).trans v28),?_,?_,?_,?_,?_⟩
  · intro a outer child apart
    rw [frame2 a apart,frame a child,mem]
    apply Discv5.Copy.ARM64.writeBytes_outside
    simpa [Discv5.Bucket.ARM64.saved_length] using outer
  · intro a child apart; rw [frame2 a apart,frame a child]
  · intro a; rw [perms a,tperm a,mem,Discv5.Copy.ARM64.writeBytes_perm]
  · intro childApart slotApart
    have tSaved : SavedOriginal t s := saved_original_transfer vSaved tsp (fun j hj k hk => frame _ (childApart j hj k hk))
    exact saved_original_transfer tSaved wsp (fun j hj k hk => frame2 _ (slotApart j hj k hk))
  intro ready keyApart clockApart
  obtain ⟨z,full,ret,raw,zmem,zx0,bytes⟩ := finish ready keyApart clockApart
  exact ⟨z,_,Replay.append (Replay.append run find) ret,raw,zmem,zx0.trans slot,bytes⟩
end Discv5.SessionPut.ARM64
