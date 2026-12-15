import ImportedProofs.Discv5OnAddNode.ARM64DecoderRun
import Proofs.Discv5OnAddNodeARM64Return

namespace Discv5.OnAddNode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (continuation stack)
open Discv5.ENRDecode (decompressKey verifySignature)

set_option maxRecDepth 13000
set_option maxHeartbeats 1600000

variable {l : Layout} {s u : State}

theorem DecodeResume.retained (post : DecodeResume l s u) (v : l.Valid) : Retained l s u :=
  ⟨fun a h => post.frame a (h.record v) (h.scratch v) (h.output v) h.decoder,post.perm⟩

theorem DecodeResume.outer (post : DecodeResume l s u) (v : l.Valid) (h : HeaderEntry l s)
    (a : Address) (work : ¬l.workspace.Contains a) (st : ¬l.stack.Contains a) : u.mem.cells a = s.mem.cells a := by
  have k : ¬(stack s).Contains a := by
    rw [saved_region h]
    exact fun x => st ((Layout.stack_partition v).1.2 a x)
  exact (post.frame a (fun r => work ((Layout.record_inside v).2 a r))
    (fun d => work ((Layout.decoder_inside v).2 a d)) (fun o => work ((Layout.output_inside v).2 a o))
    (fun x => st ((Layout.stack_partition v).2.2.1.2 a x))).trans (spilled_cells h.save k)

theorem DecodeResume.branch (post : DecodeResume l s u) (v : l.Valid) (h : HeaderEntry l s)
    (loan : ReturnLoad l s) :
    Replay s.pc (continuation s) u (selectTrace s.pc) (tested s.pc u) ∧
      Cursor s (statusTarget (u.readReg64 .x0)) (tested s.pc u) :=
  select_run h.save ⟨post.pc,post.live,(post.retained v).image h loan⟩

theorem reject (post : DecodeResume l s u) (v : l.Valid) (h : HeaderEntry l s)
    (loan : ReturnLoad l s) (bad : u.readReg64 .x0 ≠ 0#64) :
    (∀ table, reference decompressKey verifySignature table l.wire = .omit) ∧
    ∃ t, Replay s.pc (continuation s) u (selectTrace s.pc ++ finishTrace s) t ∧
      t.pc = continuation s ∧ t.sp = s.sp ∧ t.status = .Running ∧ t.mem = u.mem ∧
      (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 30 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧
      t.readReg64 (.gpr 18) = s.readReg64 (.gpr 18) ∧
      NodeFind.ARM64.keptMachine t = NodeFind.ARM64.keptMachine s ∧
      (∀ a, ¬l.workspace.Contains a → ¬l.stack.Contains a → t.mem.cells a = s.mem.cells a) ∧
      (∀ a, t.mem.perm a = s.mem.perm a) := by
  obtain ⟨path,cursor⟩ := post.branch v h loan
  rw [statusTarget,if_neg bad] at cursor
  have keep : Retained l s (tested s.pc u) := ⟨(post.retained v).cells,post.perm⟩
  obtain ⟨t,last,pc,sp,live,mem,_,regs,x18,machine⟩ :=
    resume_exit v h loan keep cursor.pc cursor.live post.sp
  have platform : NodeFind.ARM64.keptMachine (tested s.pc u) = NodeFind.ARM64.keptMachine u := rfl
  have eq : t.mem = u.mem := mem
  exact ⟨post.result.omit bad,t,path.append last,pc,sp,live,eq,regs,x18.trans post.x18,
    machine.trans (platform.trans post.platform),by rw [eq]; exact post.outer v h,by rw [eq]; exact post.perm⟩

end Discv5.OnAddNode.ARM64
