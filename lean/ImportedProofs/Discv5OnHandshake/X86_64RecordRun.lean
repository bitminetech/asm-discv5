import ImportedProofs.Discv5OnHandshake.X86_64RecordResult
import ImportedProofs.Discv5OnAddNode.X86_64DecoderRun
import Equal.Discv5ENRDecodeX86_64

namespace Discv5.OnHandshake.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (spills)
open Crypto.X86_64 (platformState)
open Discv5.ENRDecode.X86_64 (LinkLayout Invocation SerialResult Observation)

open SendMessage (Layout)
open OnMessagePacket (childArea callSP retained_outside Retained)
open PacketEncode.X86_64 (fixedRegs)
open Crypto.X86_64 (byteView)
set_option maxRecDepth 26000
set_option maxHeartbeats 3100000

variable {base : Word} {l : Layout} {msg : SendMessage.Input} {q : Pointers}
  {i : Input} {u : Cpu} {mode : LinkLayout}

theorem record_run (site : AtChild base l q .decode u) (v : l.Valid msg)
    (work : q.work = l.scratch.base) (dec : Decoded i)
    (rawAt : EmbeddedAt l i (byteView u.mem))
    (header : (byteView u.mem).read64 (arena l).base = 10240)
    (arch : l.isa = .x86_64)
    (loan : RecordHost l base (deployment l base mode) u) :
    ∃ (c : Invocation (deployment l base mode)) (t : Cpu) (trace : List Observation),
      c.cpu = u ∧ c.off = 24 ∧ c.wire = i.record ∧
      (c.caller = loan.caller ∧ c.point = loan.point ∧ c.verify = loan.verify) ∧ c.Completed trace t ∧
      SerialResult (deployment l base mode).scope u t i.record trace ∧
      Resume base l q .decode t ∧ fixedRegs t = fixedRegs u ∧
      RecordResult l i t.regs.rax (byteView t.mem) ∧ RecordFrame l (byteView u.mem) (byteView t.mem) := by
  obtain ⟨c,rfl,input,off,authorities⟩ := record_invocation site v work dec rawAt header loan
  obtain ⟨trace,t,path,_,done⟩ := c.complete
  have status := c.publish done.finished
  obtain ⟨_,ret⟩ := done.finished.returned
  have abi : Back c.cpu t := ⟨path.atReturn,ret.stack,ret.live,ret.registers 5,ret.registers 2,
    ret.registers 0,ret.registers 1,ret.registers 4,ret.registers 3⟩
  refine ⟨c,t,trace,rfl,off,input,authorities,path,by rw [← input]; exact done,
    abi.resume arch site,done.platform,record_result dec.record_size.2 input status,?_⟩
  intro a h sc out
  apply done.preserved
  rintro (hit|hit|hit)
  · exact sc hit
  · exact out hit
  · exact retained_outside (depth := 1920) v (by decide) rfl h hit

end Discv5.OnHandshake.X86_64
