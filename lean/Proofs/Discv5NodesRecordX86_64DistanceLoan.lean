import Proofs.Discv5NodesRecordDistanceLoan
import Proofs.Discv5NodesRecordX86_64Distance
import Requirements.Discv5LogDistanceX86_64

namespace Discv5.NodesRecord.X86_64
open X86 Discv5.Baseline
open Discv5.LogDistance.X86_64 (leftBuffer rightBuffer stackSlot code continuation Authority protectedState readNodeId)
open Discv5.OnAddNode (Published)
open Discv5.OnAddNode.X86_64 (atBase)

variable {s : Cpu} {l : Layout} {g : Authority}

theorem distance_entry (v : l.Valid) (target : l.target = .x86_64)
    (live : s.ms = none) (sp : s.regs.rsp = l.childSP) (df : s.flags.df = false)
    (left : s.regs.rdi = l.request.base) (right : s.regs.rsi = l.output.base)
    (loaded : LogDistance.X86_64.ImageLoaded s.rip s.mem) (valid : (code s).Valid)
    (retSP : canonical (s.regs.rsp+8#64) = true)
    (loop : canonical (s.rip+7#64) = true) (hit : canonical (s.rip+40#64) = true)
    (ret : canonical (continuation s) = true)
    (exec : ∀ a, (code s).Contains a → g.executable a)
    (req : ∀ a, l.request.Contains a → g.readable a)
    (decoded : ∀ a, l.output.Contains a → g.readable a)
    (link : ∀ a, l.link.Contains a → g.readable a)
    (outside : ¬(code s).Contains (continuation s)) (resume : g.executable (continuation s)) :
    LogDistance.X86_64.Entry g s := by
  have a : leftBuffer s = ⟨l.request.base,32⟩ := congrArg (fun x => Region.mk x 32) left
  have b : rightBuffer s = ⟨l.output.base,32⟩ := congrArg (fun x => Region.mk x 32) right
  have c : stackSlot s = l.link := by rw [stackSlot,sp,Layout.link,target]; rfl
  refine ⟨live,loaded,valid,?_,?_,?_,?_,df,retSP,loop,hit,ret,exec,?_,?_,?_,outside,resume⟩
  · rw [a]; exact (Layout.responder_span v).1
  · rw [b]; exact (Layout.decoded_span v).1
  · rw [c]; exact (Layout.stack_partition v).2.1.1
  · rw [sp,Layout.child_alignment v,target]; rfl
  · rw [a]; exact fun x h => req x ((Layout.responder_span v).2 x h)
  · rw [b]; exact fun x h => decoded x ((Layout.decoded_span v).2 x h)
  · rw [c]; exact link

theorem distance_run (proof : Equal LogDistance.X86_64.requirements)
    {q : Request} {r : ENRDecode.CheckedRecord} (v : l.Valid)
    (left : s.regs.rdi = l.request.base) (right : s.regs.rsi = l.output.base)
    (responder : readNodeId s.mem l.request.base = q.responder)
    (req : RequestAt l s.mem.read q) (published : Published (atBase s.mem l.output.base) r)
    (entry : LogDistance.X86_64.Entry g s) :
    ∃ t trace, LogDistance.X86_64.Completed s t trace ∧ trace.length ≤ 40 ∧
      t.regs.rsp = s.regs.rsp + 8 ∧ t.ms = none ∧ protectedState s = protectedState t ∧ t.mem = s.mem ∧
      DistanceScan l t.mem.read q r t.regs.rax := by
  have term := proof.termination
  have ref := proof.reference
  have abi := proof.abi
  have safe := proof.memorySafety
  simp only [LogDistance.X86_64.requirements] at term ref abi safe
  obtain ⟨t,tr,done,bound,_⟩ := term g s entry
  have result := ref g s t tr entry done
  have id : readNodeId s.mem l.output.base = decodedId r :=
    published.node_id (fun _ hi => NodeAdd.X86_64.node_id_at _ _ hi)
  rw [left,right,responder,id] at result
  have mem := (safe g s t tr entry done).2
  obtain ⟨_,sp,live,keep⟩ := abi g s t tr entry done
  refine ⟨t,tr,done,bound,sp,live,keep,mem,?_⟩
  rw [mem]
  exact distance_scan v req result

end Discv5.NodesRecord.X86_64
