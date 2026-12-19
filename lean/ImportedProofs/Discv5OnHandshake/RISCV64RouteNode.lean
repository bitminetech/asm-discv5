import ImportedProofs.Discv5OnHandshake.RouteLoans
import ImportedProofs.Discv5OnHandshake.RISCV64RouteAdmission
import Models.Discv5NodeAddRISCV64Platform

noncomputable section

namespace Discv5.OnAddNode.Handshake.RISCV64
open Discv5.OnAddNode.RISCV64 (atBase)
open Discv5.Baseline
open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.NodeAdd.RISCV64

/-- Native machine and loader facts at the branch to Node Add. The
authenticated record, region bounds and separation are derived below. -/
structure NodeSite (l : Layout) (p : Placement) (s : Machine) (base : Address) : Prop where
  x10 : s.regs.get? .x10 = some l.workspace.base
  x11 : s.regs.get? .x11 = some l.output.base
  x12 : s.regs.get? .x12 = some l.record.base
  x2 : s.regs.get? .x2 = some l.childSP
  stateAt : stateBase p s = l.state
  pc : s.regs.get? .PC = some base
  callerLoaded : Loaded p s base linkedBytes
  childLoaded : ∀ child, Loaded p s (childPC base child) (childBytes child)
  logLoaded : Discv5.LogDistance.RISCV64.LoadedImage (view p s) (logCode base).base
  lanLoaded : Loaded p s (lanCode base).base Discv5.IPLAN.RISCV64.imageBytes
  prefixLoaded : Loaded p s (prefixCode base).base Discv5.Model.PrefixEqual.RISCV64.linkedBytes
  textValid : ∀ r ∈ codeRegions base, r.Valid
  codeBelow : 7664 ≤ base.toNat
  alignment : base.toNat % 4 = 0
  prefix4 : (tableView p s).policy.ipv4Prefix.toNat ≤ 32
  prefix6 : (tableView p s).policy.ipv6Prefix.toNat ≤ 128
  saved : ∀ i < 13, ∃ value, savedGpr s i = some value
  linkReg : s.regs.get? .x1 = some (continuation s)
  linkAligned : (continuation s).toNat % 2 = 0
  linkExecutable : p.executable (continuation s)
  linkOutside : ¬Text base (continuation s)
  platform : Boundary p s base
  textStack : ∀ t ∈ codeRegions base, l.stack.Disjoint t
  textState : ∀ t ∈ codeRegions base, l.stateRegion.Disjoint t
  linkBytes : ∀ i < 4, ¬l.stack.Contains (continuation s + BitVec.ofNat 64 i) ∧
    ¬l.stateRegion.Contains (continuation s + BitVec.ofNat 64 i)

theorem node_entry {l : Layout} {p : Placement} {s : Machine} {base : Address}
    {r : ENRDecode.CheckedRecord} {dec : Decompress} {ver : Verify}
    (v : l.Valid) (target : l.target = .riscv64) (site : NodeSite l p s base)
    (law : PointLaw dec) (ok : selected dec ver l.wire = some r)
    (raw : RecordAt (atBase (view p s) (recordBase s)) l.wire)
    (out : Published (atBase (view p s) (enrBase s)) r) :
    Discv5.NodeAdd.RISCV64.Entry p s base r.record := by
  have admission := node_input law ok raw out
  have small := admission.bound.2
  obtain ⟨cap, off, len, bytes⟩ := record_at raw small
  have offset : payloadOffset p s = 24#64 := off
  have scratchAt : scratchBase s = l.workspace.base := by simp [scratchBase,site.x10]
  have outputAt : enrBase s = l.output.base := by simp [enrBase,site.x11]
  have recordAt : recordBase s = l.record.base := by simp [recordBase,site.x12]
  have spAt : stackPointer s = l.childSP := by simp [stackPointer,site.x2]
  have stackEq : stack s = l.nodeStack := by
    rw [stack, spAt, Layout.nodeStack, target]; rfl
  have payloadEq : recordPayload p s = l.recordData := by
    rw [recordPayload, payloadBase, offset, recordAt, len, Layout.node_data_base]
    rfl
  have tableAt : tableBase p s = l.table.base := by
    change stateBase p s + 2096#64 = _
    rw [site.stateAt]; rfl
  have reads : readRegions p s ⊆ l.nodeReads := by
    rw [readRegions, stackEq, scratch, scratchAt, enrInput, outputAt, recordHeader, recordAt,
      payloadEq, stateHeader, site.stateAt, tableLoan, tableAt]
    exact Layout.reads_without_link l
  have writes : writeRegions p s = l.nodeWrites := by
    rw [writeRegions, stackEq, tableLoan, tableAt, refreshLoan, site.stateAt]; rfl
  have inputs : [scratch s,enrInput s,recordHeader s,recordPayload p s,stack s] ⊆
      l.nodeInputs := by
    rw [scratch, scratchAt, enrInput, outputAt, recordHeader, recordAt, payloadEq, stackEq]
    exact Layout.inputs_without_link l
  have outputs : [tableLoan p s,refreshLoan p s] = l.nodeOutputs := by
    rw [tableLoan, tableAt, refreshLoan, site.stateAt]; rfl
  have room := Layout.node_room v
  have align := Layout.child_alignment v
  rw [target] at room align
  exact {
    pc := site.pc
    callerLoaded := site.callerLoaded
    childLoaded := site.childLoaded
    logLoaded := site.logLoaded
    lanLoaded := site.lanLoaded
    prefixLoaded := site.prefixLoaded
    textValid := site.textValid
    codeBelow := site.codeBelow
    alignment := site.alignment
    scratchReg := by rw [scratchAt]; exact site.x10
    enrReg := by rw [outputAt]; exact site.x11
    recordReg := by rw [recordAt]; exact site.x12
    stackReg := by rw [spAt]; exact site.x2
    stackBelow := by rw [spAt]; exact room
    stackAligned := by rw [spAt]; exact align
    scratchAligned := by rw [scratchAt]; exact v.workspaceAligned
    enrAligned := by rw [outputAt]; exact (Layout.aligned v).1
    recordAligned := by rw [recordAt]; exact (Layout.aligned v).2.1
    stateAligned := by rw [site.stateAt]; exact v.stateAligned
    stateExtent := by rw [site.stateAt]; exact Layout.state_room v
    bufferExtent := by rw [recordAt,cap]; exact (Layout.record_inside v).1
    payloadAfterHeader := by rw [offset]; decide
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
    stackApart := by
      rw [stackEq]
      intro r h
      rcases List.mem_append.mp h with h | h
      · rw [scratch, scratchAt, enrInput, outputAt, recordHeader, recordAt,
          payloadEq, stateHeader, site.stateAt, tableLoan, tableAt] at h
        exact Layout.node_tail_apart v small (List.mem_cons.mpr (.inr h))
      · exact Layout.node_stack_text v (site.textStack r h)
    outputApart := by
      rw [outputs]
      intro o ho r h
      rcases List.mem_append.mp h with h | h
      · exact Layout.node_output_apart v small ho (inputs h)
      · exact Layout.node_output_text v ho (site.textState r h)
    saved := site.saved
    linkReg := site.linkReg
    linkAligned := site.linkAligned
    linkExecutable := site.linkExecutable
    linkOutside := site.linkOutside
    linkPreserved := by
      rintro i hi ⟨r, hr, hit⟩
      rw [writes] at hr
      exact Layout.node_preserved v hr (site.linkBytes i hi).1 (site.linkBytes i hi).2 hit
    platform := site.platform }

end Discv5.OnAddNode.Handshake.RISCV64
