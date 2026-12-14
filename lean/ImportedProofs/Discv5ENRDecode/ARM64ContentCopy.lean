import ImportedProofs.Discv5ENRDecode.ARM64ContentEntry

namespace Discv5.ENRDecode.ARM64
open Arm64 Image
open Discv5.RLPHeader.ARM64 (continuation length tag output)
open Discv5.RLPHeader (ethlibReference)
open Discv5.Zero.ARM64 (Within)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

def contentHeaderBytes (entry : State) : List (BitVec 8) :=
  ethlibReference (length entry) (tag entry)

def contentAfterHeader (entry : State) : Memory :=
  entry.mem.writeBytes (output entry).base (contentHeaderBytes entry)

def contentCopyDestination (entry : State) : BitVec 64 :=
  (output entry).base + BitVec.ofNat 64 (contentHeaderBytes entry).length

def contentCopySource (entry : State) : BitVec 64 :=
  entry.readReg64 .x22 + entry.readReg64 .x25

def contentCopyLength (entry : State) : Nat := (entry.readReg64 .x26).toNat

/-- Copy permissions refer to the original value span and the scratch bytes
following the newly generated header. The two helper images are unchanged. -/
structure ContentCopyRegion (base : BitVec 64) (target : Callee → BitVec 64) (entry : State) : Prop where
  callerImage : (program base target).CodeLoaded (contentAfterHeader entry)
  copyImage : Discv5.Copy.ARM64.ImageLoaded (target .copy) (contentAfterHeader entry)
  returnOutside : ¬ Within (target .copy) 48 (base + 0x450)
  readable : (contentAfterHeader entry).canRead (contentCopySource entry) (contentCopyLength entry) = true
  writable : (contentAfterHeader entry).canWrite (contentCopyDestination entry) (contentCopyLength entry) = true
  codeApart : ∀ p, Within (target .copy) 48 p →
    ¬ Within (contentCopyDestination entry) (contentCopyLength entry) p
  buffersApart : ∀ p, Within (contentCopySource entry) (contentCopyLength entry) p →
    ¬ Within (contentCopyDestination entry) (contentCopyLength entry) p
  headerApart : ∀ p, Within (contentCopySource entry) (contentCopyLength entry) p →
    ¬ Within (output entry).base (contentHeaderBytes entry).length p

def rebuiltContent (entry : State) : List (BitVec 8) :=
  contentHeaderBytes entry ++ Discv5.Copy.ARM64.readBytes
    entry.mem (contentCopySource entry) (contentCopyLength entry)

/-- The linked header writer and copy join the canonical header to the
exact suffix of the input. The native return register gives the end of the
new content and is the cursor used by the subsequent Keccak call. -/
theorem rebuildContent {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    {headerImm copyImm : BitVec 26} (pc : s.pc = base + 0x418) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (headerDisp : target .rlpHeader - (base + 0x440) = headerImm.signExtend 64 <<< 2)
    (copyDisp : target .copy - (base + 0x44c) = copyImm.signExtend 64 <<< 2)
    (aligned : s.spAligned = true)
    (slot : s.mem.canRead (s.sp + 104#64) 8 = true)
    (signatureRead : s.mem.canRead ((s.mem.read64 (s.sp + 104#64)) + 8#64) 8 = true)
    (rootOffsetRead : s.mem.canRead (s.readReg64 .x23 + 8#64) 8 = true)
    (rootLengthRead : s.mem.canRead (s.readReg64 .x23 + 16#64) 8 = true)
    (header : Discv5.RLPHeader.ARM64.Entry (contentHeaderEntry base target s))
    (regions : ContentCopyRegion base target (contentHeaderEntry base target s)) :
    let entry := contentHeaderEntry base target s
    ∃ t, Steps (program base target) s t ∧ t.pc = base + 0x450 ∧ t.status = .Running ∧
      t.sp = s.sp ∧
      t.mem = s.mem.writeBytes (output entry).base (rebuiltContent entry) ∧
      t.readReg64 .x0 = (output entry).base + BitVec.ofNat 64 (rebuiltContent entry).length ∧
      (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 24 →
        t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) := by
  let e := contentHeaderEntry base target s
  have main : Steps (program base target) s e :=
    contentHeaderEntry_steps pc live loaded headerDisp aligned slot signatureRead rootOffsetRead rootLengthRead
  obtain ⟨a, _, ea, _, _, apc, asp, alive, akept, amem, acursor⟩ :=
    headerRunsInCaller (base := base) (target := target) (s := e) rfl header
  have eLR : continuation e = base + 0x444 := by
    simp [e, contentHeaderEntry, continuation, Reg.lr]
  have aPC := apc.trans eLR
  have aMem : a.mem = contentAfterHeader e := amem
  have cursor : a.readReg64 .x0 = contentCopyDestination e := acursor
  have keepAfterHeader (r : BitVec 5) (valid : 7 ≤ r.toNat) :
      a.readReg64 (.gpr r) = e.readReg64 (.gpr r) := by
    simp only [State.readReg64, akept.registers r (Or.inr valid)]
  let b := contentCopyEntry base target a
  have ab : Steps (program base target) a b :=
    contentCopyEntry_steps aPC alive (aMem.symm ▸ regions.callerImage) copyDisp
  have bPC : b.pc = target .copy := rfl
  have bLR : b.readReg64 .lr = base + 0x450 := by simp [b, contentCopyEntry, Reg.lr]
  have b0 : b.readReg64 .x0 = contentCopyDestination e := by
    exact (show b.readReg64 .x0 = a.readReg64 .x0 by simp [b, contentCopyEntry, Reg.x0, Reg.x1, Reg.x2, Reg.lr]).trans cursor
  have b1 : b.readReg64 .x1 = contentCopySource e := by
    simp only [b, contentCopyEntry, State.readReg64, State.setPC,
      State.writeReg64, RegFile.read, RegFile.write]
    change a.readReg64 .x22 + a.readReg64 .x25 = _
    rw [show a.readReg64 .x22 = e.readReg64 .x22 from keepAfterHeader 22#5 (by decide),
      show a.readReg64 .x25 = e.readReg64 .x25 from keepAfterHeader 25#5 (by decide)]
    rfl
  have b2 : (b.readReg64 .x2).toNat = contentCopyLength e := by
    have eq : b.readReg64 .x2 = a.readReg64 .x26 := by simp [b, contentCopyEntry, Reg.x2, Reg.lr]
    rw [eq, show a.readReg64 .x26 = e.readReg64 .x26 from keepAfterHeader 26#5 (by decide)]
    rfl
  have bm : b.mem = contentAfterHeader e := aMem
  have copy : Discv5.Copy.ARM64.Cursor (target .copy) (b.readReg64 .lr) b (contentCopyLength e) := by
    refine ⟨⟨bm.symm ▸ regions.copyImage, alive, bLR.symm ▸ regions.returnOutside⟩, b2, ?_, ?_, ?_, ?_⟩
    · rw [bm, b0]; exact regions.writable
    · rw [bm, b1]; exact regions.readable
    · intro p inside
      exact b0.symm ▸ regions.codeApart p inside
    · intro p inside
      exact b0.symm ▸ regions.buffersApart p (b1 ▸ inside)
  obtain ⟨t, _, bt, _, tpc, kept, tm, t0⟩ :=
    copyRunsInCaller (base := base) (target := target) (s := b) bPC copy
  have tLive := (Discv5.Copy.ARM64.kept_status kept).trans alive
  have keptSP : (Discv5.Copy.ARM64.kept t).sp = (Discv5.Copy.ARM64.kept b).sp := congrArg State.sp kept
  have tsp : t.sp = s.sp := keptSP.trans asp
  refine ⟨t, appendSteps (appendSteps (appendSteps main ea) ab) bt, tpc.trans bLR, tLive, tsp, ?_, ?_, ?_⟩
  · have source : Discv5.Copy.ARM64.readBytes (contentAfterHeader e) (contentCopySource e) (contentCopyLength e) =
        Discv5.Copy.ARM64.readBytes e.mem (contentCopySource e) (contentCopyLength e) :=
      Discv5.Copy.ARM64.readBytes_outside _ _ _ _ _ regions.headerApart
    rw [tm, bm, b0, b1, source]
    exact (Discv5.Copy.ARM64.writeBytes_append e.mem (output e).base _ _).symm
  · rw [t0, b0]
    change (output e).base + BitVec.ofNat 64 (contentHeaderBytes e).length +
      BitVec.ofNat 64 (contentCopyLength e) = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    simp only [rebuiltContent, List.length_append, Discv5.Copy.ARM64.readBytes_length]
    rfl
  · intro r ge le
    have bound : r.toNat < 32 := r.isLt
    have n0 : r ≠ 0#5 := fun h => by rw [h] at ge; contradiction
    have n1 : r ≠ 1#5 := fun h => by rw [h] at ge; contradiction
    have n2 : r ≠ 2#5 := fun h => by rw [h] at ge; contradiction
    have n3 : r ≠ 3#5 := fun h => by rw [h] at ge; contradiction
    have n30 : r ≠ 30#5 := fun h => by rw [h] at le; contradiction
    have eq := congrArg (fun u : State => u.readReg64 (.gpr r)) kept
    have tb : t.readReg64 (.gpr r) = b.readReg64 (.gpr r) := by
      simpa [Discv5.Copy.ARM64.kept, State.readReg64, RegFile.read, n0, n1, n2, n3] using eq
    have ba : b.readReg64 (.gpr r) = a.readReg64 (.gpr r) := by
      simp [b, contentCopyEntry, State.setPC, State.advancePC, State.readReg64, State.writeReg64,
        RegFile.read, RegFile.write, n1, n2, n30]
    have saved : e.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
      have n9 : r ≠ 9#5 := fun h => by rw [h] at ge; contradiction
      have n10 : r ≠ 10#5 := fun h => by rw [h] at ge; contradiction
      have n12 : r ≠ 12#5 := fun h => by rw [h] at ge; contradiction
      have n25 : r ≠ 25#5 := fun h => by rw [h] at le; contradiction
      have n26 : r ≠ 26#5 := fun h => by rw [h] at le; contradiction
      simp [e, contentHeaderEntry, State.setPC, State.advancePC, State.readReg64, State.writeReg64,
        RegFile.read, RegFile.write, n0, n1, n2, n9, n10, n12, n25, n26, n30]
    exact tb.trans (ba.trans ((keepAfterHeader r (by omega)).trans saved))

end Discv5.ENRDecode.ARM64
