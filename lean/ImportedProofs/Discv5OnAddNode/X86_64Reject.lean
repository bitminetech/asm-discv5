import ImportedProofs.Discv5OnAddNode.X86_64DecoderRun
import Proofs.Discv5OnAddNodeX86_64Return

namespace Discv5.OnAddNode.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (continuation Nonvolatile)
open Crypto.X86_64 (platformState)
open Discv5.ENRDecode (decompressKey verifySignature)

set_option maxRecDepth 13000
set_option maxHeartbeats 1600000

variable {l : Layout} {s u : Cpu}

theorem DecodeResume.retained (post : DecodeResume l s u) (v : l.Valid) : Retained l s u :=
  ⟨fun a h => post.frame a (h.record v) h.link (h.scratch v) (h.output v) h.decoder⟩

theorem DecodeResume.outer (post : DecodeResume l s u) (v : l.Valid) (h : HeaderEntry l s)
    (a : Address) (work : ¬l.workspace.Contains a) (st : ¬l.stack.Contains a) : u.mem.read a = s.mem.read a := by
  have k : ¬(stack s).Contains a := by
    rw [saved_region h]
    exact fun x => st ((Layout.stack_partition v).1.2 a x)
  exact (post.frame a (fun r => work ((Layout.record_inside v).2 a r))
    (fun x => st ((Layout.stack_partition v).2.1.2 a x)) (fun d => work ((Layout.decoder_inside v).2 a d))
    (fun o => work ((Layout.output_inside v).2 a o))
    (fun x => st ((Layout.stack_partition v).2.2.1.2 a x))).trans (spills_outside h.save 6 (by decide) k)

theorem DecodeResume.branch (post : DecodeResume l s u) (v : l.Valid) (h : HeaderEntry l s)
    (loan : ReturnLoad l s) :
    Replay s.rip (continuation s) u (selectTrace s.rip) (tested s.rip u) ∧
      Cursor s (statusTarget u.regs.rax) (tested s.rip u) :=
  select_run h.save ⟨post.pc,post.live,(post.retained v).image h loan⟩ h.canonicalExit

theorem reject (post : DecodeResume l s u) (v : l.Valid) (h : HeaderEntry l s)
    (loan : ReturnLoad l s) (bad : u.regs.rax ≠ 0#64) :
    (∀ table, reference decompressKey verifySignature table l.wire = .omit) ∧
    ∃ t, Replay s.rip (continuation s) u (selectTrace s.rip ++ finishTrace s) t ∧
      t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧ t.ms = none ∧ t.mem = u.mem ∧
      Nonvolatile s t ∧ platformState t = platformState s ∧
      (∀ a, ¬l.workspace.Contains a → ¬l.stack.Contains a → t.mem.read a = s.mem.read a) := by
  obtain ⟨path,cursor⟩ := post.branch v h loan
  rw [statusTarget,if_neg bad] at cursor
  have keep : Retained l s (tested s.rip u) := ⟨(post.retained v).cells⟩
  obtain ⟨t,last,pc,sp,live,mem,_,regs,machine⟩ :=
    resume_exit v h loan keep cursor.pc cursor.live post.sp
  have platform : platformState (tested s.rip u) = platformState u := rfl
  have eq : t.mem = u.mem := mem
  exact ⟨post.result.omit bad,t,path.append last,pc,sp,live,eq,regs,
    (platform_of_node machine).trans (platform.trans post.platform),by rw [eq]; exact post.outer v h⟩

end Discv5.OnAddNode.X86_64
