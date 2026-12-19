import Models.Discv5OnAddNodeARM64Result
import ImportedProofs.Discv5OnHandshake.ARM64RouteNode
import Requirements.Discv5NodeAddARM64
import Proofs.Discv5NodeAddARM64Native

namespace Discv5.OnAddNode.Handshake.ARM64
open Discv5.OnAddNode.ARM64 (atBase NodeResult decoded)
open Discv5.Baseline Discv5.NodeAdd
open Arm64
open Discv5.NodeAdd.ARM64

theorem node_run (checked : Equal Discv5.NodeAdd.ARM64.requirements) (children : CheckedChildren)
    {l : Layout} {s : State} {r : ENRDecode.CheckedRecord}
    {dec : Decompress} {ver : Verify} (v : l.Valid) (target : l.target = .arm64)
    (site : NodeSite l s) (law : PointLaw dec)
    (ok : selected dec ver l.wire = some r)
    (raw : RecordAt (atBase s.mem (recordBase s)) l.wire)
    (out : Published (atBase s.mem (enrBase s)) r) :
    ∃ t events, Completed s t events ∧ events.length ≤ Target.arm64.nodeSteps ∧
    t.sp = s.sp ∧ t.status = .Running ∧
    Discv5.NodeFind.ARM64.keptMachine t = Discv5.NodeFind.ARM64.keptMachine s ∧
    t.readReg64 (.gpr 18) = s.readReg64 (.gpr 18) ∧
    (∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat ≤ 30 → t.readReg64 (.gpr k) = s.readReg64 (.gpr k)) ∧
    (∀ a, ¬(stack s).Contains a → ¬(tableLoan s).Contains a →
      ¬(refreshLoan s).Contains a → t.mem.cells a = s.mem.cells a) ∧
    (∀ a, t.mem.perm a = s.mem.perm a) ∧
    NodeResult s t r.record (OnAddNode.reference dec ver (view s) l.wire) := by
  have entry := node_entry v target site law ok raw out
  obtain ⟨size,expected,_⟩ := route_reference ok (view s)
  have bytes := (record_at raw (valid_length ok).2).2.2.2
  have same := decoded out size bytes
  rw [← same] at expected
  have term := checked.termination
  have abi := checked.abi
  have safety := checked.effects
  have result := checked.reference
  simp only [Discv5.NodeAdd.ARM64.requirements] at term abi safety result
  obtain ⟨t,events,exec⟩ := execute entry children
  have done := exec.completed
  have retired := completed_native_retires entry children done
  have native := RetiresUntil.native retired
  obtain ⟨_,_,finish,ret,bound,_⟩ := term s r.record entry
  have steps := Nat.le_trans (retires_prefix_bound finish ret retired) bound
  obtain ⟨sp,kept,x18,regs⟩ := abi s t r.record entry native done.2.1
  obtain ⟨frame,perm⟩ := safety.2 s t r.record entry native done.2.1
  refine ⟨t, events, done, steps, sp, done.2.2, kept, x18, regs, frame, perm, ?_⟩
  rw [expected]
  exact result s t r.record entry native done.2.1

end Discv5.OnAddNode.Handshake.ARM64
