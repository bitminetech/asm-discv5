import Proofs.Discv5NodesRecordX86_64RoutingLoad
import ImportedProofs.Discv5NodesRecord.X86_64Routed

namespace Discv5.NodesRecord.X86_64
open Discv5.Baseline
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.OnAddNode.X86_64 (atBase)
open X86
open Discv5.NodeAdd.X86_64 (continuation Nonvolatile)

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {l : Layout} {d : Descriptor l} {s u : Cpu}

open Discv5.OnAddNode (RecordAt Published selected)
open Discv5.Bucket.X86_64 (offset_in writeN_outside read_write_word)

open Discv5.OnAddNode.X86_64 (reader)

variable {r : ENRDecode.CheckedRecord}

open Discv5.OnAddNode.X86_64 (NodeSite NodeResult)
open Discv5.NodeAdd.X86_64 (Completed Grants)

variable {code : Region} {g : Grants}

set_option maxHeartbeats 3000000 in
theorem Buffered.route (resume : Buffered d s u r 92) (v : l.Valid)
    (h : HeaderEntry l s) (loan : ReturnLoad l s)
    (text : l.ProtectedText code)
    (frame : ∀ a, l.context.Contains a ∨ l.stateRegion.Contains a →
      ¬LookupWrite l a → (reader u).byte a = (reader s).byte a)
    (ptr : (reader s).word (l.workspace.base+8#64) = l.state)
    (load : RoutingLoad l d.wire code g s) :
    let b := (sendAdd l s.rip u)
    Replay s.rip (continuation s) u (addTrace l s.rip) b ∧ DataSame l (reader b) (reader u) ∧
    let q := l.routing d.wire code
    NodeAdd.X86_64.Entry g b r.record ∧
    ∃ z events t, Completed b z events ∧ events.length ≤ OnAddNode.Target.x86_64.nodeSteps ∧
      NodeResult b z r.record (NodeAdd.reference ((reader s).table l.workspace.base) (OnAddNode.routed d.wire r (accepted_key resume.ok))) ∧
      Replay s.rip (continuation s) z (finishTrace s) t ∧ Restored s t ∧ t.mem = z.mem ∧
      Retained d s z ∧
      (∀ a, ¬q.nodeStack.Contains a → ¬q.table.Contains a → ¬q.timer.Contains a →
        z.mem.read a = b.mem.read a) := by
  intro b
  have cursor : Cursor s 92 u := ⟨resume.pc,resume.live,resume.retained.image h loan⟩
  have path := send_add h.save cursor resume.work resume.sp h.target load.valid
  have link : u.regs.rsp-8#64 = l.childSP := by
    have eq := Layout.savedSP l
    rw [h.target] at eq
    rw [resume.sp]
    exact eq
  have machine : b.regs.rsp = l.childSP ∧ b.regs.r15 = u.regs.r15 ∧ b.regs.rbp = u.regs.rbp ∧
      b.regs.r12 = u.regs.r12 ∧ b.regs.r13 = u.regs.r13 ∧
      Crypto.X86_64.platformState b = Crypto.X86_64.platformState u ∧ b.regs.rdi = l.workspace.base ∧
      b.regs.rsi = l.output.base ∧ b.regs.rdx = l.record.base := by
    simp only [b,sendAdd,Cpu.setRip,Cpu.push,Cpu.writeMem,Cpu.setReg,Regs.set,
      Crypto.X86_64.platformState,true_and]
    exact ⟨link,trivial⟩
  obtain ⟨sp0,w0,q0,r0,b0,ambient0,scratch,rowAt,bufferAt⟩ := machine
  have pushed : Linked l u b (sitePC s.rip 96) := by
    exact congrArg (fun addr => u.mem.writeSize .q addr (sitePC s.rip 96)) link
  have pcIn : b.rip = childPC s.rip .addNode := rfl
  have liveIn : b.ms = none := resume.live
  generalize hc : sendAdd l s.rip u = child at path
  change b = child at hc
  rw [hc] at sp0 w0 q0 r0 b0 ambient0 scratch rowAt bufferAt pushed pcIn liveIn ⊢
  have kept : Retained d s child := ⟨fun a out =>
    (pushed.outside v h.target a out.link).trans (resume.retained.cells a out)⟩
  have prior : DataSame l (reader child) (reader u) :=
    fun a hit => pushed.outside v h.target a (hit.link v)
  obtain ⟨state,savedTable⟩ := table_preserved (m := reader child) (n := reader s) v
    (fun a hit away => (prior a (hit.elim (fun w => .inl ((Layout.context_inside v).2 a w))
      (fun st => .inr (.inl st)))).trans (frame a hit away)) ptr
  have df : child.flags.df = s.flags.df := congrArg (fun z => z.2.2.2.2.2) (ambient0.trans resume.platform)
  have site := routing_access load v h kept liveIn df pcIn scratch rowAt bufferAt sp0
    (pushed.return_pc sp0) state savedTable
  exact ⟨path,prior,route_exit v h loan text site resume.ok
    (prior.resident v resume.ok resume.resident) savedTable kept (pushed.return_pc sp0)
    (ambient0.trans resume.platform)⟩

end Discv5.NodesRecord.X86_64
