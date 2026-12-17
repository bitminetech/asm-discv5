import ImportedProofs.Discv5LookupAdvance.ARM64Nesting
namespace Discv5.LookupAdvance.ARM64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.ARM64
open SendMessage (Layout)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

structure DoneMapping (actual : Nat) (s : State) (code : Address → Prop) : Prop where
  callerImage : EmitDone.ARM64.ImageLoaded s.pc s.mem
  actionImage : Discv5.Action.ARM64.ImageLoaded (EmitDone.ARM64.actionPC s.pc) s.mem
  zeroImage : Discv5.Zero.ARM64.ImageLoaded (Discv5.Action.ARM64.childBase (EmitDone.ARM64.actionPC s.pc)) s.mem
  copyImage : Discv5.Copy.ARM64.ImageLoaded (EmitDone.ARM64.copyPC s.pc) s.mem
  codeValid : ∀ r ∈ EmitDone.ARM64.imageRegions s, r.Valid
  codeBelow : 10640 ≤ s.pc.toNat
  stackRead : ∀ i < 96, s.mem.canRead ((EmitDone.ARM64.stack s).base + BitVec.ofNat 64 i) 1 = true
  stackWrite : s.mem.canWrite (EmitDone.ARM64.stack s).base 96 = true
  actionStackRead : ∀ i < 96, s.mem.canRead ((EmitDone.ARM64.actionStack s).base + BitVec.ofNat 64 i) 1 = true
  actionStackWrite : s.mem.canWrite (EmitDone.ARM64.actionStack s).base 96 = true
  inputRead : s.mem.canRead (EmitDone.ARM64.input s).base 32 = true
  scratchRead : s.mem.canRead (Discv5.Action.ARM64.scratchField s) 8 = true
  countRead : s.mem.canRead (Discv5.Action.ARM64.countField s) 8 = true
  capacityRead : s.mem.canRead (Discv5.Action.ARM64.buffer s) 8 = true
  bufferWrite : s.mem.canWrite (Discv5.Action.ARM64.buffer s) actual = true
  continuationAligned : (continuation s).toNat % 4 = 0
  continuationExec : s.mem.canExec (continuation s) 4 = true
  continuationOutside : ∀ r ∈ EmitDone.ARM64.imageRegions s, ¬r.Contains (continuation s)
  text : ∀ r ∈ EmitDone.ARM64.imageRegions s, ∀ q, r.Contains q → code q
  resume : ∀ k < 4, code (continuation s+BitVec.ofNat 64 k)

variable {u : State}

theorem emit_separate (o : Start l i peers d code initial)
    (call : Handoff l code s u (childPC initial.pc .emit_done) (sitePC initial.pc 71)) (facts : QueueData l i u)
    (ready : ReadyDone l i d code u.mem)
    (map : DoneMapping i.capacity u code) :
    ∀ r ∈ EmitDone.ARM64.readRegions u, ∀ q, r.Contains q →
      ¬ EmitDone.ARM64.LocalWrite u q ∧ ¬ (Action.ARM64.loan u).Contains q := by
  intro r hr q hit
  rw [(facts.areas ready).1]
  simp only [EmitDone.ARM64.readRegions,List.mem_cons] at hr
  have lift : Outside l q → ¬ EmitDone.ARM64.LocalWrite u q ∧ ¬ (native l.actions).Contains q :=
    fun h => ⟨fun st => h.1 (call.nested o st),h.2⟩
  rcases hr with rfl|rfl|codeHit
  · rw [facts.targetArea] at hit
    exact lift (target_outside o.space i.lookup hit)
  · rw [facts.fieldArea] at hit
    exact lift (context_outside o.space hit)
  · exact lift (text_outside o.space (.inl (map.text r codeHit q hit)))

end Discv5.LookupAdvance.ARM64
