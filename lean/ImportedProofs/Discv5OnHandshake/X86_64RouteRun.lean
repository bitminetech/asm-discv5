import Models.Discv5OnAddNodeX86_64Result
import ImportedProofs.Discv5OnHandshake.X86_64RouteNode
import Requirements.Discv5NodeAddX86_64

namespace Discv5.OnAddNode.Handshake.X86_64
open Discv5.OnAddNode.X86_64 (atBase NodeResult decoded)
open Discv5.Baseline Discv5.NodeAdd
open X86
open Discv5.NodeAdd.X86_64

theorem node_run (checked : Equal Discv5.NodeAdd.X86_64.requirements)
    {l : Layout} {g : Grants} {s : Cpu} {r : ENRDecode.CheckedRecord}
    {dec : Decompress} {ver : Verify} (v : l.Valid) (target : l.target = .x86_64)
    (site : NodeSite l g s) (law : PointLaw dec)
    (ok : selected dec ver l.wire = some r)
    (raw : RecordAt (atBase s.mem (recordBase s)) l.wire)
    (out : Published (atBase s.mem (enrBase s)) r) :
    ∃ t events, Completed s t events ∧ events.length ≤ Target.x86_64.nodeSteps ∧
    t.regs.rsp = s.regs.rsp + 8#64 ∧ Nonvolatile s t ∧
    platformState t = platformState s ∧ t.ms = none ∧
    (∀ a, (∀ reg ∈ writeRegions s, ¬reg.Contains a) → t.mem.read a = s.mem.read a) ∧
    NodeResult s t r.record (OnAddNode.reference dec ver (view s) l.wire) := by
  have entry := node_entry v target site law ok raw out
  obtain ⟨size,expected,_⟩ := route_reference ok (view s)
  have bytes := (record_at raw (valid_length ok).2).2.2.2
  have same := decoded out size bytes
  rw [← same] at expected
  have term := checked.termination
  have abi := checked.abi
  have safety := checked.memorySafety
  have result := checked.reference
  simp only [Discv5.NodeAdd.X86_64.requirements] at term abi safety result
  obtain ⟨t,events,done,bound,_⟩ := term g s r.record entry
  obtain ⟨_,sp,regs,platform,live⟩ := abi g s t r.record events entry done
  have frame := (safety g s t r.record events entry done.1).2.2.1
  refine ⟨t, events, done, bound, sp, regs, platform, live, frame, ?_⟩
  rw [expected]
  exact result g s t r.record events entry done

end Discv5.OnAddNode.Handshake.X86_64
