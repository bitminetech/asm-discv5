import Proofs.Discv5ENRTextDecodeX86_64Grants
import Proofs.Discv5ENRTextDecodeX86_64Public

namespace Discv5.ENRTextDecode.X86_64

open X86 Discv5.Baseline

private theorem complete_call {s : Cpu} (entry : Entry s) :
    ∃ t, Completed s t (fullTrace s) ∧ t.mem = returnedMemory s ∧
      t.regs.rax = (result s).status ∧ ExitABI s t := by
  obtain ⟨t,run,mem,status,abi⟩ := full_call entry
  exact ⟨t,first_return entry run abi.pc,mem,status,abi⟩

private theorem call_facts {s t : Cpu} {events : List Access} (entry : Entry s)
    (done : Completed s t events) : events = fullTrace s ∧ t.mem = returnedMemory s ∧
      t.regs.rax = (result s).status ∧ ExitABI s t := by
  obtain ⟨u,run,memory,status,abi⟩ := complete_call entry
  obtain ⟨eq,trace⟩ := done.unique run
  exact ⟨trace,eq.symm ▸ memory,eq.symm ▸ status,eq.symm ▸ abi⟩

private theorem grants {s t : Cpu} {events : List Access} (entry : Entry s)
    (done : Completed s t events) : ∀ e ∈ events, Granted s e := by
  have same := (call_facts entry done).1
  exact granted_trace entry done.1 (same.symm ▸ full_data entry) entry.loaded

private theorem public_trace {a b af bf : Cpu} {ta tb : List Access}
    (ea : Entry a) (eb : Entry b) (same : SamePublic a b) (ra : Completed a af ta) (rb : Completed b bf tb) :
    ta.map publicAccess = tb.map publicAccess := by
  rw [(call_facts ea ra).1,(call_facts eb rb).1]
  exact public_full_trace same

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem leaf : ∀ i ∈ instructions, LeafInstruction i := by decide +kernel

theorem verified : EqualStatement where
  reference := by
    intro s t events entry done
    obtain ⟨_,mem,status,_⟩ := call_facts entry done
    exact ⟨status,mem⟩
  abi := by
    intro s t events entry done
    obtain ⟨_,_,_,abi⟩ := call_facts entry done
    exact ⟨abi.pc,abi.stack,abi.rbx,abi.rbp,abi.r12,abi.r13,abi.r14,abi.r15,abi.environment⟩
  memorySafety := by
    intro s t events entry done
    exact ⟨grants entry done,memory_frame done.1 ((call_facts entry done).1.symm ▸ full_data entry)⟩
  termination := by
    intro s entry
    obtain ⟨t,run,_,_,_⟩ := complete_call entry
    exact ⟨t,fullTrace s,run,full_length s,fun _ _ done => (done.unique run).1⟩
  concurrency := by
    intro s t events writes entry done peers e hit
    obtain ⟨code,read,write⟩ := grants entry done e hit
    constructor
    · intro j hj w hw same
      exact (peers w hw).1 (same ▸ code j hj)
    constructor
    · intro a n reading j hj w hw same
      rcases read a n reading with input | output | stack
      · exact (peers w hw).2.1 (same ▸ input j hj)
      · exact (peers w hw).2.2.1 (same ▸ output j hj)
      · exact (peers w hw).2.2.2 (same ▸ stack j hj)
    · intro a n value writing j hj w hw same
      rcases write a n value writing with output | stack
      · exact (peers w hw).2.2.1 (same ▸ output j hj)
      · exact (peers w hw).2.2.2 (same ▸ stackFrame_inside s (stack j hj))
  publicTrace := by
    intro _ _ _ _ _ _ ea eb same ra rb
    exact public_trace ea eb same ra rb
  disclosure := by
    intro a b af bf ta tb ea eb same ra rb
    have resultEq : result a = result b := by
      obtain ⟨_,_,_,_,_,_,_,size,bytes⟩ := same
      unfold result
      rw [bytes,size]
    exact ⟨public_trace ea eb same ra rb,ra.2.1.trans (same.2.2.1.trans rb.2.1.symm),
      (call_facts ea ra).2.2.1.trans (congrArg Result.status resultEq |>.trans (call_facts eb rb).2.2.1.symm),resultEq⟩
  timing := by
    intro cost a b af bf ta tb ea eb same ra rb
    have h := congrArg (fun events => (events.map cost).sum) (public_trace ea eb same ra rb)
    simpa only [traceCost,List.map_map,Function.comp_def] using h
  effects := ⟨leaf,fun _ _ _ run => run.frame⟩

end Discv5.ENRTextDecode.X86_64

theorem X86_64.discv5_enr_text_decode.equal : Discv5.ENRTextDecode.X86_64.EqualStatement :=
  Discv5.ENRTextDecode.X86_64.verified
