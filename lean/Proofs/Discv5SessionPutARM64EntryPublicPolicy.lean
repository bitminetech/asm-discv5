import Proofs.Discv5SessionPutARM64EntryPublicPrefixes
import Proofs.Discv5SessionPutARM64FindSafety
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline Discv5.SessionFind.ARM64
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem entry_public_all_prefixes_policy {base stop : Address} {a b : State}
    (la : ImageLoaded base a.mem) (lb : ImageLoaded base b.mem)
    (ra : a.status = .Running) (rb : b.status = .Running)
    (pa : a.pc = sitePC base (0 : Site)) (pb : b.pc = sitePC base (0 : Site))
    (stops : ∀ i : Site, i.val ≤ 14 → sitePC base i ≠ stop)
    (lowerA : 96 ≤ a.sp.toNat) (lowerB : 96 ≤ b.sp.toNat)
    (alignedA : a.sp.toNat % 16 = 0) (alignedB : b.sp.toNat % 16 = 0)
    (separateA : ∀ (i : Site) (j : Nat), j < 4 →
      ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack a).base 96 (sitePC base i + BitVec.ofNat 64 j))
    (separateB : ∀ (i : Site) (j : Nat), j < 4 →
      ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack b).base 96 (sitePC base i + BitVec.ofNat 64 j))
    (writableA : ∀ k < 12, a.mem.canWrite ((Discv5.Bucket.ARM64.stack a).base + BitVec.ofNat 64 (8*k)) 8 = true)
    (writableB : ∀ k < 12, b.mem.canWrite ((Discv5.Bucket.ARM64.stack b).base + BitVec.ofNat 64 (8*k)) 8 = true)
    (apartA : PublicInputsOutside a) (apartB : PublicInputsOutside b)
    (entryA : Discv5.SessionFind.ARM64.Entry (findEntryProxy base a))
    (entryB : Discv5.SessionFind.ARM64.Entry (findEntryProxy base b))
    (safetyA : FindSafety base a) (safetyB : FindSafety base b)
    (originalStopA : ¬Discv5.SessionFind.ARM64.CodeRegion (findEntryProxy base a) stop)
    (originalStopB : ¬Discv5.SessionFind.ARM64.CodeRegion (findEntryProxy base b) stop)
    (outside : sitePC base (15 : Site) ≠ stop)
    (selectStops : ∀ i : Site, 16 ≤ i.val → i.val ≤ 37 → sitePC base i ≠ stop)
    (firstA : Discv5.Copy.ARM64.Entry (firstCopyProxy base a)) (firstB : Discv5.Copy.ARM64.Entry (firstCopyProxy base b))
    (framePolicyA : CopyFramePolicy (sitePC base (38 : Site)+(-7112#64)) (sitePC base (38 : Site)+4#64) (selectedAtEntry a) (a.readReg64 .x1)
      (fun x => ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack a).base 96 x ∧ ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base a)).Contains x))
    (framePolicyB : CopyFramePolicy (sitePC base (38 : Site)+(-7112#64)) (sitePC base (38 : Site)+4#64) (selectedAtEntry b) (b.readReg64 .x1)
      (fun x => ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack b).base 96 x ∧ ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base b)).Contains x))
    (pub : EntryPublicEq base a b)
    (copyOutside : sitePC base (38 : Site) ≠ stop)
    (copyStop : ¬Discv5.Copy.ARM64.Within (sitePC base (38 : Site)+(-7112#64)) 48 stop)
    (putApartA : ∀ (i : Site) (j : Nat), j < 4 → ¬Discv5.Copy.ARM64.Within (selectedAtEntry a) 32 (sitePC base i+BitVec.ofNat 64 j))
    (putApartB : ∀ (i : Site) (j : Nat), j < 4 → ¬Discv5.Copy.ARM64.Within (selectedAtEntry b) 32 (sitePC base i+BitVec.ofNat 64 j))
    (setupStops : ∀ i : Site, 39 ≤ i.val → i.val ≤ 41 → sitePC base i ≠ stop)
    (secondA : Discv5.Copy.ARM64.Entry (secondCopyProxy base a)) (secondB : Discv5.Copy.ARM64.Entry (secondCopyProxy base b))
    (secondPolicyA : CopyFramePolicy (sitePC base (42 : Site)+(-7128#64)) (sitePC base (42 : Site)+4#64) (selectedAtEntry a+32#64) (a.readReg64 .x2)
      (fun x => ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack a).base 96 x ∧ ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base a)).Contains x ∧ ¬Discv5.Copy.ARM64.Within (selectedAtEntry a) 32 x))
    (secondPolicyB : CopyFramePolicy (sitePC base (42 : Site)+(-7128#64)) (sitePC base (42 : Site)+4#64) (selectedAtEntry b+32#64) (b.readReg64 .x2)
      (fun x => ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack b).base 96 x ∧ ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base b)).Contains x ∧ ¬Discv5.Copy.ARM64.Within (selectedAtEntry b) 32 x))
    (outside2 : sitePC base (42 : Site) ≠ stop)
    (copyStop2 : ¬Discv5.Copy.ARM64.Within (sitePC base (42 : Site)+(-7128#64)) 48 stop)
    (writeA : WriteReady base stop (writeEntryProxy a (selectedAtEntry a)))
    (writeB : WriteReady base stop (writeEntryProxy b (selectedAtEntry b)))
    (writeSafeA : WriteSafety base a (selectedAtEntry a) (fun x => ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base a)).Contains x ∧ ¬Discv5.Copy.ARM64.Within (selectedAtEntry a) 64 x))
    (writeSafeB : WriteSafety base b (selectedAtEntry b) (fun x => ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base b)).Contains x ∧ ¬Discv5.Copy.ARM64.Within (selectedAtEntry b) 64 x))
    (abiA : ABISafety base a) (abiB : ABISafety base b)
    (retA : a.readReg64 .lr = stop) (retB : b.readReg64 .lr = stop) :
    ∃ full za zb, Replay base stop a full za ∧ Replay base stop b full zb ∧
      za.pc = stop ∧ zb.pc = stop ∧ za.readReg64 .x0 = zb.readReg64 .x0 ∧
      (∀ ua ub xs ys, Replay base stop a xs ua → Replay base stop b ys ub → xs.length = ys.length → xs = ys) ∧
      (∀ ua xs, Replay base stop a xs ua → xs.length < full.length → ∃ i, ua.status = .Running ∧ ua.pc ≠ stop ∧ (program base).fetchMem ua.mem ua.pc = some i) ∧
      (∀ ub ys, Replay base stop b ys ub → ys.length < full.length → ∃ i, ub.status = .Running ∧ ub.pc ≠ stop ∧ (program base).fetchMem ub.mem ub.pc = some i) ∧
      (∀ ua xs, Replay base stop a xs ua → xs.length ≤ full.length) ∧
      (∀ ub ys, Replay base stop b ys ub → ys.length ≤ full.length) := by
  apply entry_public_all_prefixes la lb ra rb pa pb stops lowerA lowerB alignedA alignedB separateA separateB writableA writableB apartA apartB entryA entryB ?_ ?_ ?_ ?_ outside ?_ ?_ ?_ ?_ selectStops firstA firstB framePolicyA framePolicyB pub copyOutside ?_ ?_ putApartA putApartB setupStops secondA secondB secondPolicyA secondPolicyB outside2 ?_ ?_ writeA writeB writeSafeA writeSafeB abiA abiB retA retB
  · intro v vpc; simpa [linkedFind,findEntryProxy,State.setPC,State.writeReg64,vpc] using safetyA.caller
  · intro v vpc; simpa [linkedFind,findEntryProxy,State.setPC,State.writeReg64,vpc] using safetyB.caller
  · intro v vpc; simpa [linkedFind,findEntryProxy,State.setPC,State.writeReg64,vpc] using safetyA.callee
  · intro v vpc; simpa [linkedFind,findEntryProxy,State.setPC,State.writeReg64,vpc] using safetyB.callee
  · intro v vpc; simpa [linkedFind,Discv5.SessionFind.ARM64.CodeRegion,Discv5.SessionFind.ARM64.callerCode,Discv5.SessionFind.ARM64.calleeCode,findEntryProxy,State.setPC,State.writeReg64,vpc] using originalStopA
  · intro v vpc; simpa [linkedFind,Discv5.SessionFind.ARM64.CodeRegion,Discv5.SessionFind.ARM64.callerCode,Discv5.SessionFind.ARM64.calleeCode,findEntryProxy,State.setPC,State.writeReg64,vpc] using originalStopB
  · intro v _ vsp; simpa [linkedFind,Discv5.SessionFind.ARM64.stack,findEntryProxy,State.setPC,State.writeReg64,vsp] using safetyA.put
  · intro v _ vsp; simpa [linkedFind,Discv5.SessionFind.ARM64.stack,findEntryProxy,State.setPC,State.writeReg64,vsp] using safetyB.put
  · intro v vpc; simpa [State.setPC,State.writeReg64,vpc] using copyStop
  · intro v vpc; simpa [State.setPC,State.writeReg64,vpc] using copyStop
  · intro v vpc; simpa [State.setPC,State.writeReg64,vpc] using copyStop2
  · intro v vpc; simpa [State.setPC,State.writeReg64,vpc] using copyStop2
end Discv5.SessionPut.ARM64
