import ImportedProofs.Discv5NodesRecord.X86_64DistanceTrace

namespace Discv5.NodesRecord.X86_64
open Discv5.Baseline
open X86
open Discv5.NodeAdd.X86_64 (Access continuation Grants Readable Writable Executable Nonvolatile)
open Crypto.X86_64 (platformState)
open Discv5.ENRDecode.X86_64 (LinkLayout Invocation SerialResult Observation instructionBudget)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.X86_64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)

variable {l : Layout} {d : Descriptor l} {s : Cpu} {mode : LinkLayout} {u t : Cpu} {r : ENRDecode.CheckedRecord} {q : Request}


open Discv5.Bucket.X86_64 (read_write_word)
variable {v y z : Cpu} {w : WriteLoad d s} {w' : WriteLoad d t}

private theorem identifier_public (l : Layout) {s t : Cpu} {u v : Cpu} (pc : s.rip = t.rip)
    (sp : u.regs.rsp = v.regs.rsp) :
    Copy.X86_64.PublicEq (sendIdentifier l s.rip u) (sendIdentifier l t.rip v) := by
  rw [pc]
  refine ⟨rfl,rfl,rfl,rfl,congrArg (fun sp => sp-8#64) sp,?_⟩
  exact (read_write_word u.mem (u.regs.rsp-8#64) (sitePC t.rip 74)).trans
    (read_write_word v.mem (v.regs.rsp-8#64) _).symm

private theorem key_public (l : Layout) {s t : Cpu} {u v : Cpu} (pc : s.rip = t.rip)
    (sp : u.regs.rsp = v.regs.rsp) :
    Copy.X86_64.PublicEq (sendKey l s.rip u) (sendKey l t.rip v) := by
  rw [pc]
  refine ⟨rfl,rfl,rfl,rfl,congrArg (fun sp => sp-8#64) sp,?_⟩
  exact (read_write_word u.mem (u.regs.rsp-8#64) (sitePC t.rip 78)).trans
    (read_write_word v.mem (v.regs.rsp-8#64) _).symm

theorem ForwardRun.stage_trace {ha hb : ForwardHistory} (pc : s.rip = t.rip)
    (sp : u.regs.rsp = v.regs.rsp)
    (a : ForwardRun r w u ha y) (b : ForwardRun r w' v hb z) :
    ha.id = hb.id ∧ ha.key = hb.key := by
  obtain ⟨ea,ma,_,da,_,ka,_,_,sa,_⟩ := a
  obtain ⟨eb,mb,_,db,_,kb,_,_,sb,_⟩ := b
  have pair := X86_64.discv5_copy.equal.publicTrace
  have abi := X86_64.discv5_copy.equal.abi
  simp only [Copy.X86_64.requirements] at pair abi
  have first := identifier_public l pc sp
  have stack : ma.regs.rsp = mb.regs.rsp := by
    rw [(abi _ _ _ _ ea da).2.1,(abi _ _ _ _ eb db).2.1,first.sp]
  exact ⟨(pair _ _ _ _ _ _ _ _ ea eb first da db).1,
    (pair _ _ _ _ _ _ _ _ ka kb (key_public l pc stack) sa sb).1⟩

end Discv5.NodesRecord.X86_64
