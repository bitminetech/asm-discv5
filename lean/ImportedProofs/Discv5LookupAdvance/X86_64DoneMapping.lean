import ImportedProofs.Discv5LookupAdvance.X86_64Nesting
namespace Discv5.LookupAdvance.X86_64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.X86_64
open SendMessage (Layout)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

structure DoneMapping (grants : EmitDone.X86_64.Grants) (s : Cpu) (code : Address → Prop) : Prop where
  image : EmitDone.X86_64.ImageLoaded s.rip s.mem
  actionImage : Discv5.Action.X86_64.ImageLoaded (EmitDone.X86_64.actionPC s.rip) s.mem
  zeroImage : Discv5.Zero.X86_64.ImageLoaded (EmitDone.X86_64.zeroPC s.rip) s.mem
  copyImage : Discv5.Copy.X86_64.ImageLoaded (EmitDone.X86_64.copyPC s.rip) s.mem
  codeValid : ∀ r ∈ EmitDone.X86_64.imageRegions s, r.Valid
  codeBelow : 10320 ≤ s.rip.toNat
  resumedSPCanonical : canonical (s.regs.rsp + 8#64) = true
  returnCanonical : canonical (continuation s) = true
  returnExec : grants.executable (continuation s)
  returnApart : ∀ r ∈ EmitDone.X86_64.imageRegions s, ¬r.Contains (continuation s)
  codeGrant : ∀ r ∈ EmitDone.X86_64.imageRegions s, ∀ a, r.Contains a → grants.executable a ∧ canonical a = true
  stackGrant : ∀ a, (EmitDone.X86_64.stack s).Contains a ∨ (EmitDone.X86_64.actionStack s).Contains a →
    grants.readable a ∧ grants.writable a ∧ canonical a = true
  readGrant : ∀ r ∈ [EmitDone.X86_64.input s, EmitDone.X86_64.returnSlot s, Discv5.Action.X86_64.scratchLoan s], ∀ a,
    r.Contains a → grants.readable a ∧ canonical a = true
  actionGrant : ∀ a, (Discv5.Action.X86_64.loan s).Contains a →
    grants.readable a ∧ grants.writable a ∧ canonical a = true
  text : ∀ r ∈ EmitDone.X86_64.imageRegions s, ∀ q, r.Contains q → code q
  resume : code (continuation s)

variable {u : Cpu} {auth : EmitDone.X86_64.Grants}

theorem emit_separate (o : Start l i peers d code initial)
    (call : Handoff l code s u (childPC initial.rip .emit_done) (sitePC initial.rip 67)) (facts : QueueData l i u)
    (ready : ReadyDone l i d code (byteView u.mem))
    (map : DoneMapping auth u code) :
    ∀ r ∈ EmitDone.X86_64.readRegions u, ∀ q, r.Contains q →
      ¬ EmitDone.X86_64.LocalWrite u q ∧ ¬ (Action.X86_64.loan u).Contains q := by
  intro r hr q hit
  rw [(facts.areas ready).1]
  simp only [EmitDone.X86_64.readRegions,List.mem_cons] at hr
  have lift : Outside l q → ¬ EmitDone.X86_64.LocalWrite u q ∧ ¬ (native l.actions).Contains q :=
    fun h => ⟨fun st => h.1 (call.nested o st),h.2⟩
  rcases hr with rfl|rfl|rfl|codeHit
  · rw [facts.targetArea] at hit
    exact lift (target_outside o.space i.lookup hit)
  · exact call.link_outside o hit
  · rw [facts.fieldArea] at hit
    exact lift (context_outside o.space hit)
  · exact lift (text_outside o.space (.inl (map.text r codeHit q hit)))

end Discv5.LookupAdvance.X86_64
