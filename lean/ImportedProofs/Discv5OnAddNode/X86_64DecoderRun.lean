import ImportedProofs.Discv5OnAddNode.X86_64Invocation
import Equal.Discv5ENRDecodeX86_64

namespace Discv5.OnAddNode.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (spills)
open Crypto.X86_64 (platformState)
open Discv5.ENRDecode.X86_64 (LinkLayout Invocation SerialResult Observation)

set_option maxRecDepth 14000
set_option maxHeartbeats 1800000

structure DecodeResume (l : Layout) (s t : Cpu) : Prop where
  pc : t.rip = sitePC s.rip 25
  live : t.ms = none
  sp : t.regs.rsp = l.saved.base
  work : t.regs.r15 = l.workspace.base
  record : t.regs.r12 = l.record.base
  platform : platformState t = platformState s
  bytes : RecordAt (recordView l t.mem.read) l.wire
  result : Decoded l.wire t.regs.rax (atBase t.mem l.output.base)
  frame : ∀ a, ¬l.record.Contains a → ¬l.link.Contains a → ¬l.decoder.Contains a →
    ¬l.output.Contains a → ¬l.decoderStack.Contains a → t.mem.read a = (spills s 6).read a

theorem platform_of_node {s t : Cpu}
    (h : NodeAdd.X86_64.platformState t = NodeAdd.X86_64.platformState s) :
    platformState t = platformState s :=
  congrArg (fun z => (z.1,z.2.1,z.2.2.2.2.1,z.2.2.2.2.2.2,z.2.2.2.2.2.1,z.2.2.1)) h

variable {l : Layout} {s u : Cpu} {mode : LinkLayout}

theorem decoder_resume {c : Invocation (deployment l s mode)} {trace : List Observation} {t : Cpu}
    (site : DecodeSite l s c.cpu) (v : l.Valid) (h : HeaderEntry l s)
    (small : l.wire.size ≤ 300) (input : c.wire = l.wire) (path : c.Completed trace t)
    (done : SerialResult (deployment l s mode).scope c.cpu t c.wire trace) : DecodeResume l s t := by
  have status := c.publish done.finished
  obtain ⟨_,ret⟩ := done.finished.returned
  have frame (a : Address) (sc : ¬l.decoder.Contains a) (o : ¬l.output.Contains a)
      (st : ¬l.decoderStack.Contains a) : t.mem.read a = c.cpu.mem.read a := by
    apply done.preserved
    rintro (hit|hit|hit)
    · exact sc hit
    · exact o hit
    · rw [stack_shape h.target] at hit
      exact st hit
  have work : t.regs.r15 = c.cpu.regs.r15 := ret.registers 5
  have record : t.regs.r12 = c.cpu.regs.r12 := ret.registers 2
  have regions := decoder_regions v
  refine ⟨path.atReturn.trans site.ret,ret.live,?_,work.trans site.work,record.trans site.record,
    done.platform.trans (platform_of_node site.platform),?_,decoder_result small input status,
    fun a r k d o st => (frame a d o st).trans (site.frame a r k d)⟩
  · have eq := Layout.savedSP l
    rw [h.target] at eq
    have sp : t.regs.rsp = c.cpu.regs.rsp + 8#64 := ret.stack
    rw [sp,site.sp,← eq]
    exact BitVec.sub_add_cancel _ _
  · exact site.bytes.preserve v small (fun a r => frame a (fun d => regions.recordScratch a ⟨r,d⟩)
      (fun o => regions.recordOutput a ⟨r,o⟩) (fun k => regions.recordStack a ⟨r,k⟩))

theorem decoder_run (site : DecodeSite l s u) (v : l.Valid) (h : HeaderEntry l s)
    (small : l.wire.size ≤ 300) (loan : DecodeLoad l s (deployment l s mode)) :
    ∃ (c : Invocation (deployment l s mode)) (t : Cpu) (trace : List Observation),
      c.cpu = u ∧ c.off = 24 ∧ c.wire = l.wire ∧
      (c.caller = loan.caller ∧ c.point = loan.point ∧ c.verify = loan.verify) ∧ c.Completed trace t ∧
      SerialResult (deployment l s mode).scope u t l.wire trace ∧ DecodeResume l s t := by
  obtain ⟨c,rfl,input,off,authorities⟩ := decoder_invocation site v h small loan
  obtain ⟨trace,t,path,_,done⟩ := c.complete
  exact ⟨c,t,trace,rfl,off,input,authorities,path,by rw [← input]; exact done,
    decoder_resume site v h small input path done⟩

end Discv5.OnAddNode.X86_64
