import Proofs.Discv5SessionPutARM64WriteSafety
import Proofs.Discv5SessionPutARM64FindSafety
import Proofs.Discv5SessionPutARM64CopyFramePolicy
import Proofs.Discv5SessionPutARM64InputSafety
import Proofs.Discv5SessionPutARM64ABISafety
import Proofs.Discv5SessionPutARM64ReferenceInputs
import Proofs.Discv5SessionPutARM64SelectionInputs
import Proofs.Discv5SessionPutARM64ResultFrame
import Proofs.Discv5SessionPutARM64Prefix
import Proofs.Discv5SessionPutARM64CopyEntryTransfer
import Proofs.Discv5SessionPutARM64WriteReadyTransfer
import Proofs.Discv5SessionPutARM64FindEntryTransfer
import Proofs.Discv5SessionPutARM64FindView
import Proofs.Discv5SessionPutARM64EntryCanonicalCalls
import Proofs.Discv5SessionPutARM64WriteView
import Proofs.Discv5SessionPutARM64CopyView
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

set_option maxRecDepth 16384 in
theorem entry_execution_from_abi_policy {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (0 : Site))
    (stops : ∀ i : Site, i.val ≤ 41 → sitePC base i ≠ stop)
    (stop42 : sitePC base (42 : Site) ≠ stop)
    (findStopOriginal : ¬Discv5.SessionFind.ARM64.CodeRegion (findEntryProxy base s) stop)
    (copyStop : ¬Discv5.Copy.ARM64.Within (sitePC base (38 : Site)+(-7112#64)) 48 stop)
    (copyStop2 : ¬Discv5.Copy.ARM64.Within (sitePC base (42 : Site)+(-7128#64)) 48 stop)
    (lower : 96 ≤ s.sp.toNat) (aligned : s.sp.toNat % 16 = 0)
    (separate : ∀ (i : Site) (j : Nat), j < 4 →
      ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 (sitePC base i + BitVec.ofNat 64 j))
    (writable : ∀ k < 12, s.mem.canWrite ((Discv5.Bucket.ARM64.stack s).base + BitVec.ofNat 64 (8*k)) 8 = true)
    (findEntry : Discv5.SessionFind.ARM64.Entry (findEntryProxy base s))
    (firstEntry : Discv5.Copy.ARM64.Entry (firstCopyProxy base s))
    (secondEntry : Discv5.Copy.ARM64.Entry (secondCopyProxy base s))
    (writeEntry : WriteReady base stop (writeEntryProxy s (selectedAtEntry s)))
    (findSafety : FindSafety base s)
    (firstFramePolicy : CopyFramePolicy (sitePC base (38 : Site)+(-7112#64)) (sitePC base (38 : Site)+4#64) (selectedAtEntry s) (s.readReg64 .x1)
      (fun a => ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 a ∧ ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base s)).Contains a))
    (secondFramePolicy : CopyFramePolicy (sitePC base (42 : Site)+(-7128#64)) (sitePC base (42 : Site)+4#64) (selectedAtEntry s+32#64) (s.readReg64 .x2)
      (fun a => ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 a ∧ ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base s)).Contains a ∧ ¬Discv5.Copy.ARM64.Within (selectedAtEntry s) 32 a))
    (sourceApartOriginal : ∀ i < 32, ¬Discv5.Copy.ARM64.Within (selectedAtEntry s) 32 (s.readReg64 .x2+BitVec.ofNat 64 i))
    (putApartOriginal : ∀ (i : Site) (j : Nat), j < 4 → ¬Discv5.Copy.ARM64.Within (selectedAtEntry s) 32 (sitePC base i + BitVec.ofNat 64 j))
    (abiSafety : ABISafety base s)
    (inputSafety : InputSafety base s)
    (writeSafety : WriteSafety base s (selectedAtEntry s) (fun a => ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base s)).Contains a ∧ ¬Discv5.Copy.ARM64.Within (selectedAtEntry s) 64 a))
    (apart : ∀ a, (∃ i < 8, a = s.readReg64 .x0+8#64+BitVec.ofNat 64 i) ∨
      (∃ k < 256, ∃ i < 8, a = Discv5.SessionFind.ARM64.slotAddress (Discv5.SessionFind.ARM64.table s) k + 64#64 + BitVec.ofNat 64 i) ∨
      (∃ k < 256, ∃ i < 32, a = Discv5.SessionFind.ARM64.slotAddress (Discv5.SessionFind.ARM64.table s) k + 0#64 + BitVec.ofNat 64 i) ∨
      (∃ k < 256, ∃ i < 32, a = Discv5.SessionFind.ARM64.slotAddress (Discv5.SessionFind.ARM64.table s) k + 32#64 + BitVec.ofNat 64 i) ∨
      (∃ i < 32, a = s.readReg64 .x1+BitVec.ofNat 64 i) ∨
      (∃ i < 32, a = s.readReg64 .x2+BitVec.ofNat 64 i) →
      ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 a) :
    ∃ v initial, Replay base stop s initial v ∧ v.pc = sitePC base (15 : Site) ∧
      v.mem = s.mem.writeBytes (Discv5.Bucket.ARM64.stack s).base (Discv5.Bucket.ARM64.savedBytes s 6) ∧ v.sp = (Discv5.Bucket.ARM64.stack s).base ∧ v.status = s.status ∧
      v.readReg64 .x0 = s.readReg64 .x0 ∧ v.readReg64 .x1 = s.readReg64 .x1 ∧ v.readReg64 .x2 = s.readReg64 .x2 ∧
      let linked := (v.writeReg64 .lr (v.pc + 4#64)).setPC (v.pc + (-236#64))
      ∃ t trace, Replay base stop s trace t ∧ t.pc = sitePC base (38 : Site) ∧
        t.readReg64 (.gpr 23) = scanSlot (Discv5.SessionFind.ARM64.table s)
          (selected (Discv5.SessionFind.ARM64.slotData s) (Discv5.SessionFind.ARM64.request s) (Discv5.SessionFind.ARM64.endpointBytes s)) ∧
        t.readReg64 .x0 = t.readReg64 (.gpr 23) ∧ t.readReg64 .x2 = 32#64 ∧ t.sp = v.sp ∧ t.status = .Running ∧
        t.readReg64 .x1 = s.readReg64 .x1 ∧ t.readReg64 (.gpr 20) = s.readReg64 .x2 ∧
        (∀ a, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 a →
          ¬(Discv5.SessionFind.ARM64.stack linked).Contains a → t.mem.cells a = s.mem.cells a) ∧
        ∃ u mid, Replay base stop s mid u ∧ u.pc = sitePC base (42 : Site) ∧
          u.readReg64 .x0 = t.readReg64 (.gpr 23)+32#64 ∧ u.readReg64 .x1 = t.readReg64 (.gpr 20) ∧ u.readReg64 .x2 = 32#64 ∧ u.sp = t.sp ∧ u.status = .Running ∧
          (∀ a, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 a →
            ¬(Discv5.SessionFind.ARM64.stack linked).Contains a → ¬Discv5.Copy.ARM64.Within (t.readReg64 (.gpr 23)) 32 a → u.mem.cells a = s.mem.cells a) ∧
          ∃ w tail, Replay base stop s tail w ∧ w.pc = sitePC base (43 : Site) ∧
            w.readReg64 (.gpr 23) = t.readReg64 (.gpr 23) ∧ w.sp = t.sp ∧
            w.readReg64 (.gpr 21) = s.readReg64 .x3 ∧ w.readReg64 (.gpr 22) = s.readReg64 .x4 ∧ w.readReg64 (.gpr 28) = s.readReg64 .x0 ∧
            (∀ a, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 a →
              ¬(Discv5.SessionFind.ARM64.stack linked).Contains a →
              ¬Discv5.Copy.ARM64.Within (t.readReg64 (.gpr 23)) 64 a → w.mem.cells a = s.mem.cells a) ∧
            (∀ a, ¬(Discv5.SessionFind.ARM64.stack linked).Contains a → ¬Discv5.Copy.ARM64.Within (t.readReg64 (.gpr 23)) 64 a → w.mem.cells a = v.mem.cells a) ∧
            (∀ a, w.mem.perm a = s.mem.perm a) ∧
            SavedOriginal w s ∧
            ∃ z full, Replay base stop s full z ∧ ReturnRaw w z ∧
               (z.pc = s.readReg64 .lr ∧ z.sp = s.sp ∧ z.readReg64 (.gpr 29) = s.readReg64 (.gpr 29) ∧
                   ∀ r : BitVec 5, (r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27 ∨ r = 28) → z.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧
               (z.pc = stop → ∀ u xs, Replay base stop s xs u → xs.length ≤ full.length) ∧
               (s.readReg64 .lr = stop →
                ∀ u xs, Replay base stop s xs u → xs.length ≤ full.length) ∧
               (∀ u xs, Replay base stop s xs u → xs.length < full.length → ∃ i, u.status = .Running ∧ u.pc ≠ stop ∧ (program base).fetchMem u.mem u.pc = some i) ∧
               z.mem = finalWriteMem w ∧ (∀ a, z.mem.perm a = s.mem.perm a) ∧
               (∀ a, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 a →
                 ¬(Discv5.SessionFind.ARM64.stack linked).Contains a →
                 ¬Discv5.Zero.ARM64.Within (t.readReg64 (.gpr 23)) 112 a → z.mem.cells a = s.mem.cells a) ∧
               z.readReg64 .x0 = scanSlot (Discv5.SessionFind.ARM64.table s)
                 (selected (Discv5.SessionFind.ARM64.slotData s) (Discv5.SessionFind.ARM64.request s) (Discv5.SessionFind.ARM64.endpointBytes s)) ∧
               Discv5.Copy.ARM64.readBytes z.mem (t.readReg64 (.gpr 23)) 112 =
                (List.range 112).map (Discv5.SessionPut.payloadByte (Discv5.SessionPut.inserted
                  (fun i => s.mem.read8 (s.readReg64 .x1+BitVec.ofNat 64 i))
                  (fun i => s.mem.read8 (s.readReg64 .x2+BitVec.ofNat 64 i))
                  (fun i => s.mem.read8 (s.readReg64 .x3+BitVec.ofNat 64 i))
                  (fun i => s.mem.read8 (s.readReg64 .x4+BitVec.ofNat 64 i))
                  (s.mem.read64 (s.readReg64 .x0+24#64)))) := by
  obtain ⟨v,initial,pro,vpc,mem,vsp,status,v0,v1,v2,next⟩ :=
    entry_calls_from_original loaded running pc stops lower aligned separate writable findEntry firstEntry secondEntry apart
  refine ⟨v,initial,pro,vpc,mem,vsp,status,v0,v1,v2,?_⟩
  dsimp only
  have callerApart : ∀ (i : Discv5.SessionFind.ARM64.Site) j, j < 4 → ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 (Discv5.SessionFind.ARM64.sitePC ((v.writeReg64 .lr (v.pc+4#64)).setPC (v.pc+(-236#64))).pc i+BitVec.ofNat 64 j) := by
    simpa [findEntryProxy,State.setPC,State.writeReg64,vpc] using findSafety.caller
  have calleeApart : ∀ i, i < Discv5.Model.ByteEqual.Image.arm64Words.length → ∀ j < 4, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 (Discv5.SessionFind.ARM64.target ((v.writeReg64 .lr (v.pc+4#64)).setPC (v.pc+(-236#64))).pc+BitVec.ofNat 64 (4*i)+BitVec.ofNat 64 j) := by
    simpa [findEntryProxy,State.setPC,State.writeReg64,vpc] using findSafety.callee
  have findSeparate : ∀ (i : Site) (j : Nat), j < 4 → ¬(Discv5.SessionFind.ARM64.stack ((v.writeReg64 .lr (v.pc+4#64)).setPC (v.pc+(-236#64)))).Contains (sitePC base i+BitVec.ofNat 64 j) := by
    simpa [Discv5.SessionFind.ARM64.stack,findEntryProxy,State.setPC,State.writeReg64,vsp] using findSafety.put
  have findStop : ¬Discv5.SessionFind.ARM64.CodeRegion ((v.writeReg64 .lr (v.pc+4#64)).setPC (v.pc+(-236#64))) stop := by
    simpa [Discv5.SessionFind.ARM64.CodeRegion,Discv5.SessionFind.ARM64.callerCode,Discv5.SessionFind.ARM64.calleeCode,findEntryProxy,State.setPC,State.writeReg64,vpc] using findStopOriginal
  obtain ⟨t,trace,find,tpc,chosen,tx0,tx2,tsp,tlive,idreg,epreg,firstFrame,more⟩ := next callerApart calleeApart findSeparate findStop
  refine ⟨t,trace,find,tpc,chosen,tx0,tx2,tsp,tlive,idreg,epreg,firstFrame,?_⟩
  let linked := (v.writeReg64 .lr (v.pc+4#64)).setPC (v.pc+(-236#64))
  let first := (t.writeReg64 .lr (t.pc+4#64)).setPC (t.pc+(-7112#64))
  have f0 : first.readReg64 .x0 = selectedAtEntry s := by
    simpa [first,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,selectedAtEntry] using tx0.trans chosen
  have f1 : first.readReg64 .x1 = s.readReg64 .x1 := by
    simpa [first,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using idreg
  have frame1 : CopyFramePolicy first.pc (Discv5.Copy.ARM64.continuation first) (first.readReg64 .x0) (first.readReg64 .x1)
    (fun a => ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 a ∧ ¬(Discv5.SessionFind.ARM64.stack linked).Contains a) := by
    rw [f0,f1]
    simpa [first,linked,Discv5.Copy.ARM64.continuation,Discv5.SessionFind.ARM64.stack,findEntryProxy,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,tpc,vsp] using firstFramePolicy
  have frame1s := copy_frame_of_policy first first.pc (Discv5.Copy.ARM64.continuation first) (first.readReg64 .x0) (first.readReg64 .x1) _ frame1 rfl rfl rfl rfl (by simpa [first,Discv5.Copy.ARM64.size,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using congrArg BitVec.toNat tx2)
  obtain ⟨sourceFree,destFree,retFree,codeFree⟩ := frame1s
  have sourceApart : ∀ i < 32, ¬Discv5.Copy.ARM64.Within (t.readReg64 (.gpr 23)) 32 (t.readReg64 (.gpr 20)+BitVec.ofNat 64 i) := by
    rw [chosen,epreg]
    exact sourceApartOriginal
  have firstSeparate : ∀ (i : Site) (j : Nat), j < 4 → ¬Discv5.Copy.ARM64.Within (Discv5.Copy.ARM64.destination first) (Discv5.Copy.ARM64.size first) (sitePC base i+BitVec.ofNat 64 j) := by
    have fsize : Discv5.Copy.ARM64.size first = 32 := by simpa [first,Discv5.Copy.ARM64.size,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using congrArg BitVec.toNat tx2
    simpa only [Discv5.Copy.ARM64.destination,f0,fsize] using putApartOriginal
  have firstStop : ¬Discv5.Copy.ARM64.Within ((t.writeReg64 .lr (t.pc+4#64)).setPC (t.pc+(-7112#64))).pc 48 stop := by
    simpa [State.setPC,State.writeReg64,tpc] using copyStop
  obtain ⟨u,mid,copies,upc,ux0,ux1,ux2,usp,ulive,midFrame,after⟩ := more firstStop sourceFree destFree retFree codeFree sourceApart firstSeparate
  refine ⟨u,mid,copies,upc,ux0,ux1,ux2,usp,ulive,midFrame,?_⟩
  let second := (u.writeReg64 .lr (u.pc+4#64)).setPC (u.pc+(-7128#64))
  rw [chosen] at ux0
  rw [epreg] at ux1
  have g0 : second.readReg64 .x0 = selectedAtEntry s+32#64 := by
    simpa [second,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,chosen,selectedAtEntry] using ux0
  have g1 : second.readReg64 .x1 = s.readReg64 .x2 := by
    simpa [second,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,epreg] using ux1
  have frame2 : CopyFramePolicy second.pc (Discv5.Copy.ARM64.continuation second) (second.readReg64 .x0) (second.readReg64 .x1)
    (fun a => ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 a ∧ ¬(Discv5.SessionFind.ARM64.stack linked).Contains a ∧ ¬Discv5.Copy.ARM64.Within (t.readReg64 (.gpr 23)) 32 a) := by
    rw [g0,g1,chosen]
    simpa [second,linked,Discv5.Copy.ARM64.continuation,Discv5.SessionFind.ARM64.stack,findEntryProxy,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,upc,vsp,selectedAtEntry] using secondFramePolicy
  have frame2s := copy_frame_of_policy second second.pc (Discv5.Copy.ARM64.continuation second) (second.readReg64 .x0) (second.readReg64 .x1) _ frame2 rfl rfl rfl rfl (by simpa [second,Discv5.Copy.ARM64.size,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using congrArg BitVec.toNat ux2)
  obtain ⟨sourceFree2,destFree2,retFree2,codeFree2⟩ := frame2s
  have secondStop : ¬Discv5.Copy.ARM64.Within ((u.writeReg64 .lr (u.pc+4#64)).setPC (u.pc+(-7128#64))).pc 48 stop := by
    simpa [State.setPC,State.writeReg64,upc] using copyStop2
  have outside : u.pc ≠ stop := by simpa [upc] using stop42
  obtain ⟨w,tail,writing,wpc,wslot,wsp,wreg,rreg,creg,lastFrame,frameV,wperm,wSaved,finish⟩ := after secondStop outside sourceFree2 destFree2 retFree2 codeFree2
  have abi1 : ∀ j < 12, ∀ k < 8, ¬(Discv5.SessionFind.ARM64.stack linked).Contains (v.sp+BitVec.ofNat 64 (8*j)+BitVec.ofNat 64 k) := by
    simpa [linked,Discv5.SessionFind.ARM64.stack,findEntryProxy,State.setPC,State.writeReg64,vsp] using abiSafety.lookup
  have abi2 : ∀ j < 12, ∀ k < 8, ¬Discv5.Copy.ARM64.Within (t.readReg64 (.gpr 23)) 64 (t.sp+BitVec.ofNat 64 (8*j)+BitVec.ofNat 64 k) := by
    rw [chosen,tsp,vsp]
    exact abiSafety.copies
  have abi3 : ∀ j < 12, ∀ k < 8, ∀ off ∈ [64,72,80,88,96,104], ¬Discv5.Zero.ARM64.Within (w.readReg64 (.gpr 23)+BitVec.ofNat 64 off) 8 (w.sp+BitVec.ofNat 64 (8*j)+BitVec.ofNat 64 k) := by
    rw [wslot,chosen,wsp,tsp,vsp]
    exact abiSafety.stores
  refine ⟨w,tail,writing,wpc,wslot,wsp,wreg,rreg,creg,lastFrame,frameV,wperm,wSaved abi1 abi2,?_⟩
  have idApart : ∀ i < 32, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 (s.readReg64 .x1+BitVec.ofNat 64 i) ∧ ¬(Discv5.SessionFind.ARM64.stack linked).Contains (s.readReg64 .x1+BitVec.ofNat 64 i) := by
    simpa [linked,Discv5.SessionFind.ARM64.stack,findEntryProxy,State.setPC,State.writeReg64,vsp] using inputSafety.id
  have epApart : ∀ i < 32, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 (s.readReg64 .x2+BitVec.ofNat 64 i) ∧ ¬(Discv5.SessionFind.ARM64.stack linked).Contains (s.readReg64 .x2+BitVec.ofNat 64 i) := by
    simpa [linked,Discv5.SessionFind.ARM64.stack,findEntryProxy,State.setPC,State.writeReg64,vsp] using inputSafety.endpoint
  have wApart : ∀ i < 16, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 (s.readReg64 .x3+BitVec.ofNat 64 i) ∧ ¬(Discv5.SessionFind.ARM64.stack linked).Contains (s.readReg64 .x3+BitVec.ofNat 64 i) ∧ ¬Discv5.Copy.ARM64.Within (t.readReg64 (.gpr 23)) 64 (s.readReg64 .x3+BitVec.ofNat 64 i) := by
    rw [chosen]
    simpa [linked,Discv5.SessionFind.ARM64.stack,findEntryProxy,State.setPC,State.writeReg64,vsp,selectedAtEntry] using inputSafety.writeKey
  have rApart : ∀ i < 16, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 (s.readReg64 .x4+BitVec.ofNat 64 i) ∧ ¬(Discv5.SessionFind.ARM64.stack linked).Contains (s.readReg64 .x4+BitVec.ofNat 64 i) ∧ ¬Discv5.Copy.ARM64.Within (t.readReg64 (.gpr 23)) 64 (s.readReg64 .x4+BitVec.ofNat 64 i) := by
    rw [chosen]
    simpa [linked,Discv5.SessionFind.ARM64.stack,findEntryProxy,State.setPC,State.writeReg64,vsp,selectedAtEntry] using inputSafety.readKey
  have clockApart : ∀ i < 8, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 (s.readReg64 .x0+24#64+BitVec.ofNat 64 i) ∧ ¬(Discv5.SessionFind.ARM64.stack linked).Contains (s.readReg64 .x0+24#64+BitVec.ofNat 64 i) ∧ ¬Discv5.Copy.ARM64.Within (t.readReg64 (.gpr 23)) 64 (s.readReg64 .x0+24#64+BitVec.ofNat 64 i) := by
    rw [chosen]
    simpa [linked,Discv5.SessionFind.ARM64.stack,findEntryProxy,State.setPC,State.writeReg64,vsp,selectedAtEntry] using inputSafety.clock
  have keyApart : ∀ j < 2, ∀ k < 8, ∀ off ∈ [72,80], ¬Discv5.Zero.ARM64.Within (w.readReg64 (.gpr 23)+BitVec.ofNat 64 off) 8 (w.readReg64 (.gpr 22)+BitVec.ofNat 64 (8*j)+BitVec.ofNat 64 k) := by
    rw [wslot,chosen,rreg]
    exact inputSafety.keyWrites
  have clockWriteApart : ∀ k < 8, ∀ off ∈ [72,80,88,96,104], ¬Discv5.Zero.ARM64.Within (w.readReg64 (.gpr 23)+BitVec.ofNat 64 off) 8 (w.readReg64 (.gpr 28)+24#64+BitVec.ofNat 64 k) := by
    rw [wslot,chosen,creg]
    exact inputSafety.clockWrites
  have readyOriginal := write_proxy_from_entry s v w (selectedAtEntry s) writeEntry mem (wsp.trans (tsp.trans vsp)) wreg rreg (wslot.trans chosen) creg
  have safety : WriteSafety base s (selectedAtEntry s) (fun a => ¬(Discv5.SessionFind.ARM64.stack linked).Contains a ∧ ¬Discv5.Copy.ARM64.Within (t.readReg64 (.gpr 23)) 64 a) := by
    rw [chosen]
    simpa [linked,Discv5.SessionFind.ARM64.stack,findEntryProxy,State.setPC,State.writeReg64,vsp,selectedAtEntry] using writeSafety
  have safe := write_frame_safe_of_original s w (selectedAtEntry s) _ safety (wsp.trans (tsp.trans vsp)) wreg rreg (wslot.trans chosen) creg
  obtain ⟨z,full,run,raw,abi,bound,stopBound,progress,finalMem,perms,frame,ret,payload⟩ := finish idApart epApart wApart rApart clockApart readyOriginal safe keyApart clockWriteApart
  exact ⟨z,full,run,raw,abi abi1 abi2 abi3,bound,fun h => stopBound h abi1 abi2 abi3,progress,finalMem,perms,frame,ret,payload⟩
end Discv5.SessionPut.ARM64
