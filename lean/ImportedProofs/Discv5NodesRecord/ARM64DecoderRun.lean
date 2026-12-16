import ImportedProofs.Discv5NodesRecord.ARM64Invocation
import ImportedProofs.Discv5OnAddNode.ARM64Serial

namespace Discv5.NodesRecord.ARM64
open Discv5.OnAddNode (RecordAt extent apart opposite word_at window_base Target observeBytes observe_succ word64)
open Discv5.OnAddNode (Decoded decoder_decision)
open Discv5.OnAddNode.ARM64 (atBase)
open Discv5.OnAddNode.ARM64 (load64)
open Discv5.OnAddNode.ARM64 (serial retained kept_machine)
open Arm64 Discv5.Baseline Crypto.ARM64.Imported
open Discv5.ENRDecode.ARM64 (Invocation ScheduledResult ScalarTrace)
open Discv5.Hash.ARM64 (stationary)

set_option maxRecDepth 14000
set_option maxHeartbeats 1800000

structure DecodeResume {l : Layout} (desc : Descriptor l) (s t : State) : Prop where
  pc : t.pc = sitePC s.pc 49
  live : t.status = .Running
  sp : t.sp = l.childSP
  work : t.readReg64 (.gpr 28) = l.workspace.base
  record : t.readReg64 (.gpr 22) = l.record.base
  request : t.readReg64 (.gpr 20) = l.request.base
  lookup : t.readReg64 (.gpr 21) = l.lookup
  x18 : t.readReg64 (.gpr 18) = s.readReg64 (.gpr 18)
  platform : NodeFind.ARM64.keptMachine t = NodeFind.ARM64.keptMachine s
  bytes : RecordAt (recordView l t.mem.read8) desc.wire
  result : Decoded desc.wire (t.readReg64 .x0) (atBase t.mem l.output.base)
  frame : ∀ a, ¬l.record.Contains a → ¬l.decoder.Contains a → ¬l.output.Contains a →
    ¬l.childStack.Contains a → t.mem.cells a = (spilled s).cells a
  perm : ∀ a, t.mem.perm a = s.mem.perm a
  eager : ∀ a, s.mem.isLazyFree a = false → t.mem.isLazyFree a = false

variable {l : Layout} {desc : Descriptor l} {s u : State} {images : Binding}

theorem decoder_run (site : DecodeSite desc s u) (v : l.Valid) (h : HeaderEntry l s)
    (small : desc.wire.size ≤ 300) (loan : DecodeLoad l s (deployment l s images)) :
    let d := deployment l s images
    ∃ (c : Invocation d) (t : State) (trace : List InstructionObservation),
      c.cpu = u ∧ c.off = 24 ∧ c.wire = desc.wire ∧ c.Scheduled (stationary d.scope) 0 trace t ∧
      ScheduledResult d.base d.target d.scratch d.out desc.wire (stationary d.scope) 0 u trace t ∧
      DecodeResume desc s t := by
  intro d
  obtain ⟨c,rfl,input,off⟩ := decoder_invocation site v h small loan
  obtain ⟨t,trace,path,status,done,actual⟩ := serial c
  obtain ⟨global,perm,keep⟩ := retained path.1
  have frame (a : Address) (sc : ¬l.decoder.Contains a) (o : ¬l.output.Contains a)
      (st : ¬l.childStack.Contains a) : t.mem.cells a = c.cpu.mem.cells a := by
    apply keep
    rintro (hit|⟨_,hit|hit⟩)
    · exact st hit
    · exact sc hit
    · exact o hit
  have abi := done.returned
  have work : t.readReg64 (.gpr 28) = c.cpu.readReg64 (.gpr 28) := (abi.registers 5 (by decide)).2
  have record : t.readReg64 (.gpr 22) = c.cpu.readReg64 (.gpr 22) := (abi.registers 2 (by decide)).2
  have request : t.readReg64 (.gpr 20) = c.cpu.readReg64 (.gpr 20) := (abi.registers 1 (by decide)).2
  have lookup : t.readReg64 (.gpr 21) = c.cpu.readReg64 (.gpr 21) := (abi.registers 2 (by decide)).1
  have x18 : t.readReg64 (.gpr 18) = c.cpu.readReg64 (.gpr 18) := done.platform.1 18 rfl
  have platform := kept_machine global done.platform (abi.running.trans site.live.symm)
  have regions := decoder_regions v
  refine ⟨c,t,trace,rfl,off,input,path,?_,abi.pc.trans site.ret,abi.running,abi.stack.trans site.sp,
    work.trans site.work,record.trans site.record,request.trans site.request,lookup.trans site.lookup,
    x18.trans site.x18,platform.trans site.platform,?_,
    decoder_result (desc := desc) small input status,fun a r sc o st => (frame a sc o st).trans (site.frame a r sc),
    fun a => (perm a).trans (site.perm a),fun a init => actual.initialized a (.inl (site.eager a init))⟩
  · exact input ▸ done
  · apply record_preserved site.bytes v small
    intro a r
    have eq := frame a (fun sc => regions.recordScratch a ⟨r,sc⟩)
      (fun o => regions.recordOutput a ⟨r,o⟩) (fun k => regions.recordStack a ⟨r,k⟩)
    rw [Memory.read8,Memory.read8,eq]

end Discv5.NodesRecord.ARM64
