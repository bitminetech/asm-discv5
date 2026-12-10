import Proofs.Discv5SessionPutARM64EntryFinalPolicy
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

set_option maxRecDepth 16384 in
theorem entry_execution_result {base stop : Address} {s : State}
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
    (firstAccess : CopyAccess s (sitePC base (38 : Site)+(-7112#64)) (sitePC base (38 : Site)+4#64) (Discv5.Bucket.ARM64.stack s).base (selectedAtEntry s) (s.readReg64 .x1))
    (secondAccess : CopyAccess s (sitePC base (42 : Site)+(-7128#64)) (sitePC base (42 : Site)+4#64) (Discv5.Bucket.ARM64.stack s).base (selectedAtEntry s+32#64) (s.readReg64 .x2))
    (writeAccess : WriteAccess base stop s (selectedAtEntry s))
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
    ∃ z full, Replay base stop s full z ∧
      z.pc = s.readReg64 .lr ∧ z.sp = s.sp ∧ z.readReg64 (.gpr 29) = s.readReg64 (.gpr 29) ∧
      (∀ r : BitVec 5, (r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27 ∨ r = 28) → z.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧
      (s.readReg64 .lr = stop → ∀ u xs, Replay base stop s xs u → xs.length ≤ full.length) ∧
      (∀ u xs, Replay base stop s xs u → xs.length < full.length → ∃ i, u.status = .Running ∧ u.pc ≠ stop ∧ (program base).fetchMem u.mem u.pc = some i) ∧
      (∀ a, z.mem.perm a = s.mem.perm a) ∧
      (∀ a, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 a →
        ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base s)).Contains a →
        ¬Discv5.Zero.ARM64.Within (selectedAtEntry s) 112 a → z.mem.cells a = s.mem.cells a) ∧
      z.readReg64 .x0 = selectedAtEntry s ∧
      Discv5.Copy.ARM64.readBytes z.mem (selectedAtEntry s) 112 =
        (List.range 112).map (Discv5.SessionPut.payloadByte (Discv5.SessionPut.inserted
          (fun i => s.mem.read8 (s.readReg64 .x1+BitVec.ofNat 64 i))
          (fun i => s.mem.read8 (s.readReg64 .x2+BitVec.ofNat 64 i))
          (fun i => s.mem.read8 (s.readReg64 .x3+BitVec.ofNat 64 i))
          (fun i => s.mem.read8 (s.readReg64 .x4+BitVec.ofNat 64 i))
          (s.mem.read64 (s.readReg64 .x0+24#64)))) := by
  obtain ⟨v,initial,pro,vpc,mem,vsp,status,v0,v1,v2,t,trace,find,tpc,chosen,tx0,tx2,tsp,tlive,idreg,epreg,firstFrame,u,mid,copies,upc,ux0,ux1,ux2,usp,ulive,midFrame,w,tail,writing,wpc,wslot,wsp,wreg,rreg,creg,lastFrame,frameV,wperm,saved,z,full,run,raw,abi,bound,stopBound,progress,finalMem,perms,frame,ret,payload⟩ :=
    entry_execution_from_entry_policy loaded running pc stops stop42 findStopOriginal copyStop copyStop2 lower aligned separate writable findEntry firstAccess secondAccess writeAccess findSafety firstFramePolicy secondFramePolicy sourceApartOriginal putApartOriginal abiSafety inputSafety writeSafety apart
  refine ⟨z,full,run,abi.1,abi.2.1,abi.2.2.1,abi.2.2.2,stopBound,progress,perms,?_,?_,?_⟩
  · intro a outer lookup slot
    apply frame a outer
    · simpa [Discv5.SessionFind.ARM64.stack,findEntryProxy,State.setPC,State.writeReg64,vsp] using lookup
    · simpa only [chosen,selectedAtEntry] using slot
  · exact ret
  · simpa only [chosen,selectedAtEntry] using payload
end Discv5.SessionPut.ARM64
