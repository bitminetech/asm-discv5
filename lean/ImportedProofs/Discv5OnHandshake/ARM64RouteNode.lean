import ImportedProofs.Discv5OnHandshake.RouteLoans
import ImportedProofs.Discv5OnHandshake.ARM64RouteAdmission
import Models.Discv5NodeAddARM64Boundary
import Proofs.Discv5OnAddNodeARM64Copy

namespace Discv5.OnAddNode.Handshake.ARM64
open Discv5.OnAddNode.ARM64 (atBase)
open Discv5.Baseline
open Arm64
open Discv5.OnAddNode.ARM64 (subgrant)
open Discv5.NodeAdd.ARM64

private theorem slice {outer r : Region} (h : Inside r outer) (empty : r.size ≠ 0) :
    ∃ i, outer.base + BitVec.ofNat 64 i = r.base ∧ i + r.size ≤ outer.size := by
  have fromBase := h.2 r.base ⟨Nat.le_refl _, by omega⟩
  have last := window_base h.1 (off := r.size-1) (by omega)
  have stop := h.2 (r.base + BitVec.ofNat 64 (r.size-1)) ⟨by omega, by omega⟩
  let i := r.base.toNat - outer.base.toNat
  have start : outer.base + BitVec.ofNat 64 i = r.base := by
    apply BitVec.eq_of_toNat_eq
    have fit := r.base.isLt
    unfold Region.Contains at fromBase
    unfold i
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  unfold Region.Contains at fromBase stop
  have room : i + r.size ≤ outer.size := by unfold i; omega
  exact ⟨i, start, room⟩

private theorem restrict_read {m : Memory} {outer r : Region} (h : Inside r outer)
    (grant : m.canRead outer.base outer.size = true) : m.canRead r.base r.size = true := by
  by_cases empty : r.size = 0
  · rw [empty]; rfl
  obtain ⟨i,start,room⟩ := slice h empty
  rw [← start]
  exact ENREndpoint.ARM64.canRead_slice _ _ _ _ _ room grant

private theorem restrict_write {m : Memory} {outer r : Region} (h : Inside r outer)
    (grant : m.canWrite outer.base outer.size = true) : m.canWrite r.base r.size = true := by
  by_cases empty : r.size = 0
  · rw [empty]; rfl
  obtain ⟨i,start,room⟩ := slice h empty
  rw [← start]
  exact subgrant grant room

/-- Native machine and loader facts at the branch to Node Add. The
authenticated record, region bounds and separation are derived below. -/
structure NodeSite (l : Layout) (s : State) : Prop where
  scratchAt : scratchBase s = l.workspace.base
  outputAt : enrBase s = l.output.base
  recordAt : recordBase s = l.record.base
  spAt : s.sp = l.childSP
  stateAt : stateBase s = l.state
  running : s.status = .Running
  ownImage : ImageLoaded s.pc s.mem
  enrImage : Discv5.ENREndpoint.ARM64.ImageLoaded (childPC s.pc .endpoint) s.mem
  equalImage : Discv5.Model.ByteEqual.ARM64.ImageLoaded (childPC s.pc .equal) s.mem
  findImage : Discv5.NodeFind.ARM64.ImageLoaded (childPC s.pc .find) s.mem
  fitsImage : Discv5.IPFits.ARM64.ImageLoaded (childPC s.pc .fits) s.mem
  bucketImage : Discv5.Bucket.ARM64.ImageLoaded (childPC s.pc .bucket) s.mem
  countImage : Discv5.Model.NodeCount.ARM64.ImageLoaded (childPC s.pc .count) s.mem
  zeroImage : Discv5.Zero.ARM64.ImageLoaded (childPC s.pc .zero) s.mem
  copyImage : Discv5.Copy.ARM64.ImageLoaded (childPC s.pc .copy) s.mem
  logImage : Discv5.LogDistance.ARM64.ImageLoaded (logCode s).base s.mem
  lanImage : Discv5.IPLAN.ARM64.ImageLoaded (lanCode s).base s.mem
  prefixImage : Discv5.Model.PrefixEqual.ARM64.ImageLoaded (prefixCode s).base s.mem
  below : 8768 ≤ s.pc.toNat
  prefix4 : (view s).policy.ipv4Prefix.toNat≤32
  prefix6 : (view s).policy.ipv6Prefix.toNat≤128
  textValid : ∀ r ∈ codeRegions s, r.Valid
  returnAligned : (continuation s).toNat%4 = 0
  returnExec : s.mem.canExec (continuation s) 4 = true
  returnOutside : ∀ r ∈ codeRegions s, ¬r.Contains (continuation s)
  readStack : s.mem.canRead l.stack.base l.stack.size = true
  writeStack : s.mem.canWrite l.stack.base l.stack.size = true
  readState : s.mem.canRead l.stateRegion.base l.stateRegion.size = true
  writeState : s.mem.canWrite l.stateRegion.base l.stateRegion.size = true
  readWorkspace : s.mem.canRead l.workspace.base l.workspace.size = true
  textStack : ∀ t ∈ codeRegions s, l.stack.Disjoint t
  textState : ∀ t ∈ codeRegions s, l.stateRegion.Disjoint t
  linkBytes : ∀ i < 4, ¬l.stack.Contains (continuation s + BitVec.ofNat 64 i) ∧
    ¬l.stateRegion.Contains (continuation s + BitVec.ofNat 64 i)

theorem node_entry {l : Layout} {s : State}
    {r : ENRDecode.CheckedRecord} {dec : Decompress} {ver : Verify}
    (v : l.Valid) (target : l.target = .arm64) (site : NodeSite l s)
    (law : PointLaw dec) (ok : selected dec ver l.wire = some r)
    (raw : RecordAt (atBase s.mem (recordBase s)) l.wire)
    (out : Published (atBase s.mem (enrBase s)) r) :
    Discv5.NodeAdd.ARM64.Entry s r.record := by
  have admission := node_input law ok raw out
  have small := admission.bound.2
  obtain ⟨cap, off, len, bytes⟩ := record_at raw small
  have offset : recordOffset s = 24#64 := off
  have scratchAt := site.scratchAt
  have outputAt := site.outputAt
  have recordAt := site.recordAt
  have spAt := site.spAt
  have stackEq : stack s = l.nodeStack := by
    rw [stack, spAt, Layout.nodeStack, target]; rfl
  have payloadEq : recordPayload s = l.recordData := by
    rw [recordPayload, payloadBase, offset, recordAt, len, Layout.node_data_base]
    rfl
  have tableAt : tableBase s = l.table.base := by
    change stateBase s + 2096#64 = _
    rw [site.stateAt]; rfl
  have reads : readRegions s ⊆ l.nodeReads := by
    rw [readRegions, stackEq, scratch, scratchAt, enrInput, outputAt, recordHeader, recordAt,
      payloadEq, stateHeader, site.stateAt, tableLoan, tableAt]
    exact Layout.reads_without_link l
  have writes : writeRegions s = l.nodeWrites := by
    rw [writeRegions, stackEq, tableLoan, tableAt, refreshLoan, site.stateAt]; rfl
  have inputs : [scratch s,enrInput s,recordHeader s,recordPayload s,stack s] ⊆
      l.nodeInputs := by
    rw [scratch, scratchAt, enrInput, outputAt, recordHeader, recordAt, payloadEq, stackEq]
    exact Layout.inputs_without_link l
  have outputs : [tableLoan s,refreshLoan s] = l.nodeOutputs := by
    rw [tableLoan, tableAt, refreshLoan, site.stateAt]; rfl
  have room := Layout.node_room v
  have align := Layout.child_alignment v
  rw [target] at room align
  exact {
    running := site.running
    ownImage := site.ownImage
    enrImage := site.enrImage
    equalImage := site.equalImage
    findImage := site.findImage
    fitsImage := site.fitsImage
    bucketImage := site.bucketImage
    countImage := site.countImage
    zeroImage := site.zeroImage
    copyImage := site.copyImage
    logImage := site.logImage
    lanImage := site.lanImage
    prefixImage := site.prefixImage
    below := site.below
    scratchAlign := by rw [scratchAt]; exact v.workspaceAligned
    enrAlign := by rw [outputAt]; exact (Layout.aligned v).1
    sourceAlign := by rw [recordAt]; exact (Layout.aligned v).2.1
    tableAlign := by rw [site.stateAt]; exact v.stateAligned
    tableExtent := by rw [site.stateAt]; exact Layout.state_room v
    stackLower := by rw [spAt]; exact room
    stackAlign := by rw [spAt]; exact align
    bufferExtent := by rw [recordAt,cap]; exact (Layout.record_inside v).1
    payloadOffset := by rw [offset]; decide
    payloadFit := by
      rw [offset,len,cap]
      change 24 + l.wire.size ≤ 324
      omega
    recordBound := by rw [len]; exact admission.bound
    provenance := admission.identity
    decoded := by
      rw [bytes, Array.toArray_toList]
      exact admission.decoded
    sequence := admission.sequence
    endpointFields := ⟨_, _, _, _, admission.routing⟩
    prefix4 := site.prefix4
    prefix6 := site.prefix6
    readValid := fun _ h => Layout.node_read_valid v small (reads h)
    writeValid := by rw [writes]; exact fun _ h => Layout.node_write_valid v h
    textValid := site.textValid
    readGrant := by
      intro r h
      rcases Layout.read_inside v small (reads h) with hi | hi | hi
      · exact restrict_read hi site.readStack
      · exact restrict_read hi site.readWorkspace
      · exact restrict_read hi site.readState
    writeGrant := by
      rw [writes]
      intro r h
      rcases Layout.write_inside v h with hi | hi
      · exact restrict_write hi site.writeStack
      · exact restrict_write hi site.writeState
    payloadSeparate := by rw [stackEq, payloadEq]; exact Layout.node_payload_apart v small
    stackSeparate := by
      rw [stackEq]
      intro r h ne
      rcases List.mem_append.mp h with h | h
      · exact Layout.node_read_apart v small (reads h) ne
      · exact Layout.node_stack_text v (site.textStack r h)
    portableSeparate := by
      rw [outputs]
      intro o ho r h
      rcases List.mem_append.mp h with h | h
      · exact Layout.node_output_apart v small ho (inputs h)
      · exact Layout.node_output_text v ho (site.textState r h)
    returnAligned := site.returnAligned
    returnExec := site.returnExec
    returnOutside := site.returnOutside
    returnPreserved := by
      rw [writes]
      intro r h i hi
      exact Layout.node_preserved v h (site.linkBytes i hi).1 (site.linkBytes i hi).2 }

end Discv5.OnAddNode.Handshake.ARM64
