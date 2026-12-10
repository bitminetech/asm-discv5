import Proofs.Discv5SessionPutARM64ReferenceInputs
import Proofs.Discv5SessionPutARM64SelectionInputs
import Proofs.Discv5SessionPutARM64ResultFrame
import Proofs.Discv5SessionPutARM64Prefix
import Proofs.Discv5SessionPutARM64CopyEntryTransfer
import Proofs.Discv5SessionPutARM64WriteReadyTransfer
import Proofs.Discv5SessionPutARM64FindEntryTransfer
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

theorem entry_all_proxies {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (0 : Site))
    (stops : ∀ i : Site, i.val ≤ 41 → sitePC base i ≠ stop)
    (lower : 96 ≤ s.sp.toNat) (aligned : s.sp.toNat % 16 = 0)
    (separate : ∀ (i : Site) (j : Nat), j < 4 →
      ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 (sitePC base i + BitVec.ofNat 64 j))
    (writable : ∀ k < 12, s.mem.canWrite ((Discv5.Bucket.ARM64.stack s).base + BitVec.ofNat 64 (8*k)) 8 = true)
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
      Discv5.SessionFind.ARM64.Entry (linked.setMem s.mem) →
      (∀ (i : Discv5.SessionFind.ARM64.Site) j, j < 4 → ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 (Discv5.SessionFind.ARM64.sitePC linked.pc i+BitVec.ofNat 64 j)) →
      (∀ i, i < Discv5.Model.ByteEqual.Image.arm64Words.length → ∀ j < 4, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 (Discv5.SessionFind.ARM64.target linked.pc+BitVec.ofNat 64 (4*i)+BitVec.ofNat 64 j)) →
      (∀ (i : Site) (j : Nat), j < 4 → ¬(Discv5.SessionFind.ARM64.stack linked).Contains (sitePC base i + BitVec.ofNat 64 j)) →
      ¬Discv5.SessionFind.ARM64.CodeRegion linked stop →
      ∃ t trace, Replay base stop s trace t ∧ t.pc = sitePC base (38 : Site) ∧
        t.readReg64 (.gpr 23) = scanSlot (Discv5.SessionFind.ARM64.table s)
          (selected (Discv5.SessionFind.ARM64.slotData s) (Discv5.SessionFind.ARM64.request s) (Discv5.SessionFind.ARM64.endpointBytes s)) ∧
        t.readReg64 .x0 = t.readReg64 (.gpr 23) ∧ t.readReg64 .x2 = 32#64 ∧ t.sp = v.sp ∧ t.status = .Running ∧
        t.readReg64 .x1 = s.readReg64 .x1 ∧ t.readReg64 (.gpr 20) = s.readReg64 .x2 ∧
        (∀ a, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 a →
          ¬(Discv5.SessionFind.ARM64.stack linked).Contains a → t.mem.cells a = s.mem.cells a) ∧
        let first := (t.writeReg64 .lr (t.pc + 4#64)).setPC (t.pc + (-7112#64))
        Discv5.Copy.ARM64.Entry (first.setMem s.mem) → ¬Discv5.Copy.ARM64.Within first.pc 48 stop →
        (∀ i < Discv5.Copy.ARM64.size first, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 (first.readReg64 .x1+BitVec.ofNat 64 i) ∧ ¬(Discv5.SessionFind.ARM64.stack linked).Contains (first.readReg64 .x1+BitVec.ofNat 64 i)) →
        (∀ i < Discv5.Copy.ARM64.size first, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 (first.readReg64 .x0+BitVec.ofNat 64 i) ∧ ¬(Discv5.SessionFind.ARM64.stack linked).Contains (first.readReg64 .x0+BitVec.ofNat 64 i)) →
        (∀ i < 4, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 (Discv5.Copy.ARM64.continuation first+BitVec.ofNat 64 i) ∧ ¬(Discv5.SessionFind.ARM64.stack linked).Contains (Discv5.Copy.ARM64.continuation first+BitVec.ofNat 64 i)) →
        (∀ (i : Fin 12) j, j < 4 → ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 (first.pc+BitVec.ofNat 64 (4*i.val)+BitVec.ofNat 64 j) ∧ ¬(Discv5.SessionFind.ARM64.stack linked).Contains (first.pc+BitVec.ofNat 64 (4*i.val)+BitVec.ofNat 64 j)) →
        (∀ i < 32, ¬Discv5.Copy.ARM64.Within (t.readReg64 (.gpr 23)) 32 (t.readReg64 (.gpr 20)+BitVec.ofNat 64 i)) →
        (∀ (i : Site) (j : Nat), j < 4 → ¬Discv5.Copy.ARM64.Within (Discv5.Copy.ARM64.destination first) (Discv5.Copy.ARM64.size first) (sitePC base i + BitVec.ofNat 64 j)) →
        ∃ u mid, Replay base stop s mid u ∧ u.pc = sitePC base (42 : Site) ∧
          u.readReg64 .x0 = t.readReg64 (.gpr 23)+32#64 ∧ u.readReg64 .x1 = t.readReg64 (.gpr 20) ∧ u.readReg64 .x2 = 32#64 ∧ u.sp = t.sp ∧ u.status = .Running ∧
          (∀ a, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 a →
            ¬(Discv5.SessionFind.ARM64.stack linked).Contains a → ¬Discv5.Copy.ARM64.Within (t.readReg64 (.gpr 23)) 32 a → u.mem.cells a = s.mem.cells a) ∧
          let second := (u.writeReg64 .lr (u.pc + 4#64)).setPC (u.pc + (-7128#64))
          Discv5.Copy.ARM64.Entry (second.setMem s.mem) → ¬Discv5.Copy.ARM64.Within second.pc 48 stop → u.pc ≠ stop →
          (∀ i < Discv5.Copy.ARM64.size second, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 (second.readReg64 .x1+BitVec.ofNat 64 i) ∧ ¬(Discv5.SessionFind.ARM64.stack linked).Contains (second.readReg64 .x1+BitVec.ofNat 64 i) ∧ ¬Discv5.Copy.ARM64.Within (t.readReg64 (.gpr 23)) 32 (second.readReg64 .x1+BitVec.ofNat 64 i)) →
          (∀ i < Discv5.Copy.ARM64.size second, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 (second.readReg64 .x0+BitVec.ofNat 64 i) ∧ ¬(Discv5.SessionFind.ARM64.stack linked).Contains (second.readReg64 .x0+BitVec.ofNat 64 i) ∧ ¬Discv5.Copy.ARM64.Within (t.readReg64 (.gpr 23)) 32 (second.readReg64 .x0+BitVec.ofNat 64 i)) →
          (∀ i < 4, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 (Discv5.Copy.ARM64.continuation second+BitVec.ofNat 64 i) ∧ ¬(Discv5.SessionFind.ARM64.stack linked).Contains (Discv5.Copy.ARM64.continuation second+BitVec.ofNat 64 i) ∧ ¬Discv5.Copy.ARM64.Within (t.readReg64 (.gpr 23)) 32 (Discv5.Copy.ARM64.continuation second+BitVec.ofNat 64 i)) →
          (∀ (i : Fin 12) j, j < 4 → ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 (second.pc+BitVec.ofNat 64 (4*i.val)+BitVec.ofNat 64 j) ∧ ¬(Discv5.SessionFind.ARM64.stack linked).Contains (second.pc+BitVec.ofNat 64 (4*i.val)+BitVec.ofNat 64 j) ∧ ¬Discv5.Copy.ARM64.Within (t.readReg64 (.gpr 23)) 32 (second.pc+BitVec.ofNat 64 (4*i.val)+BitVec.ofNat 64 j)) →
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
            ((∀ i < 32, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 (s.readReg64 .x1+BitVec.ofNat 64 i) ∧ ¬(Discv5.SessionFind.ARM64.stack linked).Contains (s.readReg64 .x1+BitVec.ofNat 64 i)) →
            (∀ i < 32, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 (s.readReg64 .x2+BitVec.ofNat 64 i) ∧ ¬(Discv5.SessionFind.ARM64.stack linked).Contains (s.readReg64 .x2+BitVec.ofNat 64 i)) →
            (∀ i < 16, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 (s.readReg64 .x3+BitVec.ofNat 64 i) ∧ ¬(Discv5.SessionFind.ARM64.stack linked).Contains (s.readReg64 .x3+BitVec.ofNat 64 i) ∧ ¬Discv5.Copy.ARM64.Within (t.readReg64 (.gpr 23)) 64 (s.readReg64 .x3+BitVec.ofNat 64 i)) →
            (∀ i < 16, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 (s.readReg64 .x4+BitVec.ofNat 64 i) ∧ ¬(Discv5.SessionFind.ARM64.stack linked).Contains (s.readReg64 .x4+BitVec.ofNat 64 i) ∧ ¬Discv5.Copy.ARM64.Within (t.readReg64 (.gpr 23)) 64 (s.readReg64 .x4+BitVec.ofNat 64 i)) →
            (∀ i < 8, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 (s.readReg64 .x0+24#64+BitVec.ofNat 64 i) ∧ ¬(Discv5.SessionFind.ARM64.stack linked).Contains (s.readReg64 .x0+24#64+BitVec.ofNat 64 i) ∧ ¬Discv5.Copy.ARM64.Within (t.readReg64 (.gpr 23)) 64 (s.readReg64 .x0+24#64+BitVec.ofNat 64 i)) →
            (WriteReady base stop (w.setMem v.mem) →
             WriteFrameSafe base w (fun a => ¬(Discv5.SessionFind.ARM64.stack linked).Contains a ∧ ¬Discv5.Copy.ARM64.Within (t.readReg64 (.gpr 23)) 64 a) →
             (∀ j < 2, ∀ k < 8, ∀ off ∈ [72,80], ¬Discv5.Zero.ARM64.Within (w.readReg64 (.gpr 23)+BitVec.ofNat 64 off) 8 (w.readReg64 (.gpr 22)+BitVec.ofNat 64 (8*j)+BitVec.ofNat 64 k)) →
             (∀ k < 8, ∀ off ∈ [72,80,88,96,104], ¬Discv5.Zero.ARM64.Within (w.readReg64 (.gpr 23)+BitVec.ofNat 64 off) 8 (w.readReg64 (.gpr 28)+24#64+BitVec.ofNat 64 k)) →
             ∃ z full, Replay base stop s full z ∧ ReturnRaw w z ∧
               ((∀ j < 12, ∀ k < 8, ¬(Discv5.SessionFind.ARM64.stack linked).Contains (v.sp+BitVec.ofNat 64 (8*j)+BitVec.ofNat 64 k)) →
                (∀ j < 12, ∀ k < 8, ¬Discv5.Copy.ARM64.Within (t.readReg64 (.gpr 23)) 64 (t.sp+BitVec.ofNat 64 (8*j)+BitVec.ofNat 64 k)) → (∀ j < 12, ∀ k < 8, ∀ off ∈ [64,72,80,88,96,104], ¬Discv5.Zero.ARM64.Within (w.readReg64 (.gpr 23)+BitVec.ofNat 64 off) 8 (w.sp+BitVec.ofNat 64 (8*j)+BitVec.ofNat 64 k)) →
                 z.pc = s.readReg64 .lr ∧ z.sp = s.sp ∧ z.readReg64 (.gpr 29) = s.readReg64 (.gpr 29) ∧
                   ∀ r : BitVec 5, (r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27 ∨ r = 28) → z.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧
               (z.pc = stop → ∀ u xs, Replay base stop s xs u → xs.length ≤ full.length) ∧
               (s.readReg64 .lr = stop →
                (∀ j < 12, ∀ k < 8, ¬(Discv5.SessionFind.ARM64.stack linked).Contains (v.sp+BitVec.ofNat 64 (8*j)+BitVec.ofNat 64 k)) →
                (∀ j < 12, ∀ k < 8, ¬Discv5.Copy.ARM64.Within (t.readReg64 (.gpr 23)) 64 (t.sp+BitVec.ofNat 64 (8*j)+BitVec.ofNat 64 k)) →
                (∀ j < 12, ∀ k < 8, ∀ off ∈ [64,72,80,88,96,104], ¬Discv5.Zero.ARM64.Within (w.readReg64 (.gpr 23)+BitVec.ofNat 64 off) 8 (w.sp+BitVec.ofNat 64 (8*j)+BitVec.ofNat 64 k)) →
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
                  (s.mem.read64 (s.readReg64 .x0+24#64)))))) := by
  obtain ⟨v,initial,pro,vpc,mem,vsp,status,v0,v1,v2,next⟩ := entry_slot_reference_inputs loaded running pc stops lower aligned separate writable
  have sel := selection_from_prologue s v mem v0 v1 v2 apart
  have tab := table_from_prologue s v mem v0 (fun i hi => apart _ (Or.inl ⟨i,hi,rfl⟩))
  dsimp only at sel tab next
  rw [tab,sel] at next
  refine ⟨v,initial,pro,vpc,mem,vsp,status,v0,v1,v2,?_⟩
  dsimp only
  intro entryOriginal callerApart calleeApart findSeparate findStop
  let linked := (v.writeReg64 .lr (v.pc+4#64)).setPC (v.pc+(-236#64))
  have reads : ∀ a n, s.mem.canRead a n = true → linked.mem.canRead a n = true := by
    intro a n h
    change v.mem.canRead a n = true
    rw [mem]
    exact Discv5.Bucket.ARM64.write_bytes_preserves_read s.mem _ a _ n h
  have writes : ∀ a n, linked.mem.canWrite a n = s.mem.canWrite a n := by
    intro a n; change v.mem.canWrite a n = _; rw [mem]; exact Discv5.Copy.ARM64.writeBytes_allPerm _ _ _ _ _ _
  have execs : ∀ a n, linked.mem.canExec a n = s.mem.canExec a n := by
    intro a n; change v.mem.canExec a n = _; rw [mem]; exact Discv5.Copy.ARM64.writeBytes_allPerm _ _ _ _ _ _
  have context : Discv5.SessionFind.ARM64.context linked = s.readReg64 .x0+8#64 := by
    change v.readReg64 .x0+8#64 = _; rw [v0]
  have frame : ∀ a, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 a → linked.mem.cells a = s.mem.cells a := by
    intro a h; change v.mem.cells a = _; rw [mem]; apply Discv5.Copy.ARM64.writeBytes_outside
    simpa [Discv5.Bucket.ARM64.saved_length] using h
  have ctxWords : linked.mem.read64 (Discv5.SessionFind.ARM64.context linked) = s.mem.read64 (Discv5.SessionFind.ARM64.context linked) := by
    apply read64_cells_same
    intro i hi; rw [context]; exact frame _ (apart _ (Or.inl ⟨i,hi,rfl⟩))
  have markers : ∀ i < Discv5.SessionFind.slotCount, linked.mem.read64 (Discv5.SessionFind.ARM64.slotAddress (Discv5.SessionFind.ARM64.table linked) i + 64#64) = s.mem.read64 (Discv5.SessionFind.ARM64.slotAddress (Discv5.SessionFind.ARM64.table linked) i + 64#64) := by
    intro i hi; apply read64_cells_same
    intro j hj; rw [tab]; exact frame _ (apart _ (Or.inr (Or.inl ⟨i,hi,j,hj,rfl⟩)))
  have caller : Discv5.SessionFind.ARM64.ImageLoaded linked.pc linked.mem := by
    intro i
    obtain ⟨alignment,exec,word⟩ := entryOriginal.callerImage i
    have same : ∀ j < 4, linked.mem.cells (Discv5.SessionFind.ARM64.sitePC linked.pc i+BitVec.ofNat 64 j) = s.mem.cells (Discv5.SessionFind.ARM64.sitePC linked.pc i+BitVec.ofNat 64 j) := fun j hj => frame _ (callerApart i j hj)
    refine ⟨alignment,?_,?_⟩
    · simpa only [State.setMem,Memory.canExec,Discv5.ENREndpoint.ARM64.allPerm_same _ _ _ same] using exec
    · simpa only [State.setMem,Discv5.ENREndpoint.ARM64.read32_same _ same] using word
  have callee : Discv5.Model.ByteEqual.ARM64.ImageLoaded (Discv5.SessionFind.ARM64.target linked.pc) linked.mem := by
    intro i hi
    obtain ⟨alignment,exec,word⟩ := entryOriginal.calleeImage i hi
    have same : ∀ j < 4, linked.mem.cells (Discv5.SessionFind.ARM64.target linked.pc+BitVec.ofNat 64 (4*i)+BitVec.ofNat 64 j) = s.mem.cells (Discv5.SessionFind.ARM64.target linked.pc+BitVec.ofNat 64 (4*i)+BitVec.ofNat 64 j) := fun j hj => frame _ (calleeApart i hi j hj)
    refine ⟨alignment,?_,?_⟩
    · simpa only [State.setMem,Memory.canExec,Discv5.ENREndpoint.ARM64.allPerm_same _ _ _ same] using exec
    · simpa only [State.setMem,Discv5.ENREndpoint.ARM64.read32_same _ same] using word
  have entry : Discv5.SessionFind.ARM64.Entry linked := by
    exact find_entry_transfer s linked entryOriginal caller callee reads writes execs ctxWords markers
  obtain ⟨t,trace,find,tpc,selected,tx0,tx2,tsp,tlive,idreg,epreg,firstFrame,more⟩ := next entry findSeparate findStop
  refine ⟨t,trace,find,tpc,selected,tx0,tx2,tsp,tlive,idreg,epreg,firstFrame,?_⟩
  intro firstOriginal firstStop sourceFree destFree retFree codeFree sourceApart firstSeparate
  let first := (t.writeReg64 .lr (t.pc + 4#64)).setPC (t.pc + (-7112#64))
  have frameCopy : ∀ a, (¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 a ∧ ¬(Discv5.SessionFind.ARM64.stack ((v.writeReg64 .lr (v.pc+4#64)).setPC (v.pc+(-236#64)))).Contains a) → first.mem.cells a = s.mem.cells a := by
    intro a h; simpa [first,State.setPC,State.writeReg64] using firstFrame a h.1 h.2
  have first : Discv5.Copy.ARM64.Entry first := copy_entry_from_frame s first _ firstOriginal frameCopy sourceFree destFree retFree codeFree
  obtain ⟨u,mid,copies,upc,ux0,ux1,ux2,usp,ulive,midFrame,after⟩ := more first firstStop sourceApart firstSeparate
  refine ⟨u,mid,copies,upc,ux0,ux1,ux2,usp,ulive,midFrame,?_⟩
  intro secondOriginal secondStop outside sourceFree2 destFree2 retFree2 codeFree2
  let second := (u.writeReg64 .lr (u.pc + 4#64)).setPC (u.pc + (-7128#64))
  have frameCopy2 : ∀ a, (¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 a ∧ ¬(Discv5.SessionFind.ARM64.stack ((v.writeReg64 .lr (v.pc+4#64)).setPC (v.pc+(-236#64)))).Contains a ∧ ¬Discv5.Copy.ARM64.Within (t.readReg64 (.gpr 23)) 32 a) → second.mem.cells a = s.mem.cells a := by
    intro a h; simpa [second,State.setPC,State.writeReg64] using midFrame a h.1 h.2.1 h.2.2
  have second : Discv5.Copy.ARM64.Entry second := copy_entry_from_frame s second _ secondOriginal frameCopy2 sourceFree2 destFree2 retFree2 codeFree2
  obtain ⟨w,tail,writing,wpc,wslot,wsp,wreg,rreg,creg,lastFrame,frameV,wperm,wSaved,finish⟩ := after second secondStop outside
  refine ⟨w,tail,writing,wpc,wslot,wsp,wreg,rreg,creg,lastFrame,frameV,wperm,wSaved,?_⟩
  intro idApart epApart wApart rApart clockApart readyOriginal safe keyApart clockWriteApart
  have ready : WriteReady base stop w := write_ready_from_safe v w _ readyOriginal (fun a h => frameV a h.1 h.2) safe
  obtain ⟨z,full,run,raw,zmem,ret,bytes⟩ := finish ready keyApart clockWriteApart
  refine ⟨z,full,run,raw,(fun childApart slotApart apart => return_raw_abi w s z raw (wSaved childApart slotApart) apart),(fun atStop _ _ shortRun => replay_bounded_by_stop shortRun run atStop),(fun stopEq childApart slotApart apart _ _ shortRun => replay_bounded_by_stop shortRun run ((return_raw_abi w s z raw (wSaved childApart slotApart) apart).1.trans stopEq)),(fun _ _ shortRun shorter => replay_shorter_progress shortRun run shorter),zmem,(fun a => by rw [zmem,final_write_permissions,wperm]),result_frame s t w z _ wslot lastFrame zmem,ret,?_⟩
  rw [bytes]
  exact reference_inputs_from_frames s t w _ _ _ idreg epreg wreg rreg creg firstFrame lastFrame idApart epApart wApart rApart clockApart
end Discv5.SessionPut.ARM64
