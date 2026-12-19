import ImportedProofs.Discv5OnHandshake.RouteLoans
import ImportedProofs.Discv5OnHandshake.X86_64RouteAdmission
import Models.Discv5NodeAddX86_64Boundary

namespace Discv5.OnAddNode.Handshake.X86_64
open Discv5.OnAddNode.X86_64 (atBase)
open Discv5.Baseline
open X86
open Discv5.NodeAdd.X86_64

/-- Native machine and loader facts at the branch to Node Add. The
authenticated record, region bounds and separation are derived below. -/
structure NodeSite (l : Layout) (g : Grants) (s : Cpu) : Prop where
  scratchAt : scratchBase s = l.workspace.base
  outputAt : enrBase s = l.output.base
  recordAt : recordBase s = l.record.base
  spAt : s.regs.rsp = l.childSP
  stateAt : stateBase s = l.state
  running : s.ms = none
  directionClear : s.flags.df = false
  ownImage : ImageLoaded s.rip s.mem
  endpointImage : Discv5.ENREndpoint.X86_64.ImageLoaded (childPC s.rip .endpoint) s.mem
  equalImage : Discv5.Model.ByteEqual.X86_64.ImageLoaded (childPC s.rip .equal) s.mem
  findImage : Discv5.NodeFind.X86_64.ImageLoaded (childPC s.rip .find) s.mem
  fitsImage : Discv5.IPFits.X86_64.ImageLoaded (childPC s.rip .fits) s.mem
  bucketImage : Discv5.Bucket.X86_64.ImageLoaded (childPC s.rip .bucket) s.mem
  countImage : Discv5.Model.NodeCount.X86_64.ImageLoaded (childPC s.rip .count) s.mem
  zeroImage : Discv5.Zero.X86_64.ImageLoaded (childPC s.rip .zero) s.mem
  copyImage : Discv5.Copy.X86_64.ImageLoaded (childPC s.rip .copy) s.mem
  logImage : Discv5.LogDistance.X86_64.ImageLoaded (logCode s).base s.mem
  lanImage : Discv5.IPLAN.X86_64.ImageLoaded (lanCode s).base s.mem
  prefixImage : Discv5.Model.PrefixEqual.X86_64.ImageLoaded (prefixCode s).base s.mem
  codeBelow : 8544 ≤ s.rip.toNat
  prefix4 : (view s).policy.ipv4Prefix.toNat ≤ 32
  prefix6 : (view s).policy.ipv6Prefix.toNat ≤ 128
  codeValid : ∀ r ∈ codeRegions s, r.Valid
  codeGrant : ∀ r ∈ codeRegions s, Executable g r
  returnCanonical : canonical (continuation s) = true
  returnExecutable : g.exec (continuation s)
  returnOutside : ∀ r ∈ codeRegions s, ¬r.Contains (continuation s)
  readStack : Readable g l.stack
  writeStack : Writable g l.stack
  readState : Readable g l.stateRegion
  writeState : Writable g l.stateRegion
  readWorkspace : Readable g l.workspace
  textStack : ∀ t ∈ codeRegions s, l.stack.Disjoint t
  textState : ∀ t ∈ codeRegions s, l.stateRegion.Disjoint t
  linkBytes : ∀ i < 1, ¬l.stack.Contains (continuation s + BitVec.ofNat 64 i) ∧
    ¬l.stateRegion.Contains (continuation s + BitVec.ofNat 64 i)

theorem node_entry {l : Layout} {g : Grants} {s : Cpu}
    {r : ENRDecode.CheckedRecord} {dec : Decompress} {ver : Verify}
    (v : l.Valid) (target : l.target = .x86_64) (site : NodeSite l g s)
    (law : PointLaw dec) (ok : selected dec ver l.wire = some r)
    (raw : RecordAt (atBase s.mem (recordBase s)) l.wire)
    (out : Published (atBase s.mem (enrBase s)) r) :
    Discv5.NodeAdd.X86_64.Entry g s r.record := by
  have admission := node_input law ok raw out
  have small := admission.bound.2
  obtain ⟨cap, off, len, bytes⟩ := record_at raw small
  have offset : s.mem.readSize .q (recordBase s+8#64) = 24#64 := off
  have scratchAt := site.scratchAt
  have outputAt := site.outputAt
  have recordAt := site.recordAt
  have spAt := site.spAt
  have stackEq : stack s = l.nodeStack := by
    rw [stack, spAt, Layout.nodeStack, target]; rfl
  have slotEq : returnSlot s = l.link := by rw [returnSlot, spAt, Layout.link, target]; rfl
  have payloadEq : recordPayload s = l.recordData := by
    rw [recordPayload, payloadBase, offset, recordAt, len, Layout.node_data_base]
    rfl
  have tableAt : tableBase s = l.table.base := by
    change stateBase s + 2096#64 = _
    rw [site.stateAt]; rfl
  have reads : readRegions s ⊆ l.nodeReads := by
    rw [readRegions, stackEq, slotEq, scratch, scratchAt, enrInput, outputAt, recordHeader, recordAt,
      payloadEq, stateHeader, site.stateAt, tableLoan, tableAt]
    exact List.Subset.refl _
  have writes : writeRegions s = l.nodeWrites := by
    rw [writeRegions, stackEq, tableLoan, tableAt, refreshLoan, site.stateAt]; rfl
  have inputs : [scratch s,enrInput s,recordHeader s,recordPayload s,stack s,returnSlot s] ⊆
      l.nodeInputs := by
    rw [scratch, scratchAt, enrInput, outputAt, recordHeader, recordAt, payloadEq, stackEq, slotEq]
    exact List.Subset.refl _
  have outputs : [tableLoan s,refreshLoan s] = l.nodeOutputs := by
    rw [tableLoan, tableAt, refreshLoan, site.stateAt]; rfl
  have room := Layout.node_room v
  have align := Layout.child_alignment v
  rw [target] at room align
  exact {
    running := site.running
    directionClear := site.directionClear
    ownImage := site.ownImage
    endpointImage := site.endpointImage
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
    codeBelow := site.codeBelow
    stackLower := by rw [spAt]; exact room
    stackAlign := by rw [spAt]; exact align
    scratchAlign := by rw [scratchAt]; exact v.workspaceAligned
    enrAlign := by rw [outputAt]; exact (Layout.aligned v).1
    recordAlign := by rw [recordAt]; exact (Layout.aligned v).2.1
    stateAlign := by rw [site.stateAt]; exact v.stateAligned
    stateExtent := by rw [site.stateAt]; exact Layout.state_room v
    bufferExtent := by rw [recordAt,cap]; exact (Layout.record_inside v).1
    payloadOffset := by rw [offset]; decide
    payloadFit := by
      rw [offset,len,cap]
      change 24 + l.wire.size ≤ 324
      omega
    recordBound := by rw [len]; exact admission.bound
    provenance := admission.identity
    endpointFields := ⟨_, _, _, _, admission.routing⟩
    sequence := admission.sequence
    prefix4 := site.prefix4
    prefix6 := site.prefix6
    readValid := fun _ h => Layout.node_read_valid v small (reads h)
    writeValid := by rw [writes]; exact fun _ h => Layout.node_write_valid v h
    codeValid := site.codeValid
    readGrant := by
      intro r h
      rcases Layout.read_inside v small (reads h) with hi | hi | hi
      · exact fun a hit => site.readStack a (hi.2 a hit)
      · exact fun a hit => site.readWorkspace a (hi.2 a hit)
      · exact fun a hit => site.readState a (hi.2 a hit)
    writeGrant := by
      rw [writes]
      intro r h
      rcases Layout.write_inside v h with hi | hi
      · exact fun a hit => site.writeStack a (hi.2 a hit)
      · exact fun a hit => site.writeState a (hi.2 a hit)
    codeGrant := site.codeGrant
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
    returnCanonical := site.returnCanonical
    returnExecutable := site.returnExecutable
    returnOutside := site.returnOutside
    returnPreserved := by
      rw [writes]
      intro r h i hi
      exact Layout.node_preserved v h (site.linkBytes i hi).1 (site.linkBytes i hi).2 }

end Discv5.OnAddNode.Handshake.X86_64
