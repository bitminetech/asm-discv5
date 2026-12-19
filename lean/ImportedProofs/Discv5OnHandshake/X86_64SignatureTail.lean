import ImportedProofs.Discv5OnHandshake.X86_64SignatureBody

namespace Discv5.IDVerify.X86_64
open X86
open Crypto.Baseline (Authority BorrowScope)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (Family LinkedSchedule)
open Discv5.Copy.X86_64 (Observation)
open MessageDecrypt.X86_64 (noPeer)
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000

variable {a b : Authority} {o p : BorrowScope} {base stop : Val} {s t u : Cpu}
  {m n i j : Nat} {layout : LinkLayout} {part : Piece} {xs ys : List InstructionObservation}

theorem CopyObserves.next_eq
    (left : CopyObserves (noPeer o) base layout a part m i s t xs)
    (right : CopyObserves (noPeer p) base layout b part m j s u ys) :
    t = u ∧ xs = ys ∧ i = j := by
  obtain ⟨rfl,rfl⟩ := left.idle_pair right
  obtain ⟨_,_,_,_,_,li,_⟩ := left
  obtain ⟨_,_,_,_,_,ri,_⟩ := right
  exact ⟨rfl,rfl,li.trans ri.symm⟩

theorem VerifyStage.idle_trace {auth : Authority} {initial : Cpu}
    (stage : VerifyStage (noPeer o) base layout a auth m initial s t) :
    ∃ xs, ∀ (p : BorrowScope) b g n u ys,
      VerifyObserves (noPeer p) base layout b g n s u ys → t = u ∧ xs = ys := by
  obtain ⟨entry,rights,_,_,_,held,_⟩ := stage.context
  obtain ⟨prepared,entered,returned,events,prep,call,agree,body,_,_,_,tail,_⟩ := stage.run
  refine ⟨linkedTrace (verifierSetupTrace layout s ++ events ++ returnTrace returned),?_⟩
  intro scope caller callee tick out obs report
  obtain ⟨actual,ready,back,es,setup,branch,path,finish,rfl,_⟩ := report
  have eq : prepared = ready := congrArg Cpu.mem (idle_linked prep setup)
  subst ready
  have mem : entered = actual := congrArg Cpu.mem (idle_linked call branch)
  subst actual
  have known := verifier_code_from_agreement entry held agree
  obtain ⟨rfl,rfl⟩ := linked_verifier_idle (base := base) (layout := layout)
    rfl entry rights known body path (resume_inside tail) (resume_inside finish)
  exact ⟨idle_linked tail finish,rfl⟩

end Discv5.IDVerify.X86_64
