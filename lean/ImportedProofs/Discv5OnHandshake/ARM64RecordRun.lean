import ImportedProofs.Discv5OnHandshake.ARM64RecordResult
import ImportedProofs.Discv5OnAddNode.ARM64DecoderRun

namespace Discv5.OnHandshake.ARM64
open Arm64 Discv5.Baseline Crypto.ARM64.Imported
open Discv5.ENRDecode.ARM64 (Invocation ScheduledResult ScalarTrace)
open Discv5.Hash.ARM64 (stationary)

open SendMessage (Layout)
open OnMessagePacket (childArea callSP retained_outside Retained)
open PacketEncode.ARM64 (fixedRegs)
open OnAddNode.ARM64 (serial kept_machine retained Binding)
set_option maxRecDepth 26000
set_option maxHeartbeats 3100000

variable {base : Word} {l : Layout} {msg : SendMessage.Input} {q : Pointers}
  {i : Input} {u : State} {images : Binding}

theorem record_run (site : AtChild base l q .decode u) (v : l.Valid msg)
    (work : q.work = l.scratch.base) (dec : Decoded i)
    (rawAt : EmbeddedAt l i u.mem)
    (header : u.mem.read64 (arena l).base = 10240)
    (arch : l.isa = .arm64)
    (loan : RecordHost l base (deployment l base images) u) :
    let d := deployment l base images
    ∃ (c : Invocation d) (t : State) (trace : List InstructionObservation),
      c.cpu = u ∧ c.off = 24 ∧ c.wire = i.record ∧ c.Scheduled (stationary d.scope) 0 trace t ∧
      ScheduledResult d.base d.target d.scratch d.out i.record (stationary d.scope) 0 u trace t ∧
      Resume base l q .decode t ∧ fixedRegs t = fixedRegs u ∧
      RecordResult l i (t.readReg64 .x0) t.mem ∧ RecordFrame l u.mem t.mem ∧
      (∀ a, t.mem.perm a = u.mem.perm a) ∧
      (∀ a, u.mem.isLazyFree a = false → t.mem.isLazyFree a = false) := by
  intro d
  obtain ⟨c,rfl,input,off⟩ := record_invocation site v work dec rawAt header loan
  obtain ⟨t,trace,path,status,done,actual⟩ := serial c
  obtain ⟨global,perm,keep⟩ := retained path.1
  have ret := done.returned
  have abi : Back c.cpu t :=
    ⟨ret.pc,ret.stack,ret.running,(ret.registers 5 (by decide)).2,
      (ret.registers 2 (by decide)).1,(ret.registers 1 (by decide)).1,
      (ret.registers 1 (by decide)).2,(ret.registers 3 (by decide)).1,
      (ret.registers 2 (by decide)).2⟩
  have platform := kept_machine global done.platform (ret.running.trans site.live.symm)
  refine ⟨c,t,trace,rfl,off,input,path,?_,abi.resume arch site,
    PacketEncode.ARM64.platform_of_kept platform (done.platform.1 18 rfl),
    record_result dec.record_size.2 input status,?_,perm,
    fun a ready => actual.initialized a (.inl ready)⟩
  · exact input ▸ done
  · intro a h sc out
    apply read8_of_cell
    apply keep
    rintro (hit|⟨_,hit|hit⟩)
    · exact retained_outside (depth := 1968) v (by decide) rfl h hit
    · exact sc hit
    · exact out hit

end Discv5.OnHandshake.ARM64
