import ImportedProofs.Discv5OnHandshake.X86_64KeyUnique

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

theorem idle_linked {I : Type} {f : Family I} {es : List Event}
    (left : LinkedSchedule f a (noPeer o) m s es t)
    (right : LinkedSchedule f b (noPeer p) n s es u) : t = u := by
  induction left generalizing n u with
  | nil => cases right; rfl
  | step _ _ _ _ _ _ ih =>
    cases right with
    | step _ _ _ _ _ tail => exact ih tail

theorem idle_copy {es fs : List Observation}
    (left : CopySchedule (noPeer o) base stop m s es t)
    (right : CopySchedule (noPeer p) base stop n s fs u)
    (len : es.length = fs.length) : t = u ∧ es = fs := by
  induction left generalizing n u fs with
  | done => cases right <;> first | exact ⟨rfl,rfl⟩ | cases len
  | next _ _ fetched _ ih =>
    cases right with
    | done => cases len
    | next _ _ other tail =>
      cases Option.some.inj (fetched.symm.trans other)
      obtain ⟨rfl,rfl⟩ := ih tail (Nat.succ.inj len)
      exact ⟨rfl,rfl⟩

theorem CopyObserves.idle_pair
    (left : CopyObserves (noPeer o) base layout a part m i s t xs)
    (right : CopyObserves (noPeer p) base layout b part n j s u ys) :
    t = u ∧ xs = ys := by
  obtain ⟨x,es,prep,run,rfl,_,count,_⟩ := left
  obtain ⟨y,fs,prep',run',rfl,_,count',_⟩ := right
  have eq : x = y := congrArg Cpu.mem (idle_linked prep prep')
  subst y
  have len := count.trans count'.symm
  simp only [List.length_append,copyTrace,List.length_map,Nat.add_left_cancel_iff] at len
  obtain ⟨rfl,rfl⟩ := idle_copy run run' len
  exact ⟨rfl,rfl⟩

theorem HashObserves.idle_pair {sha keccak : Val} {sw kw : UInt32}
    (left : HashObserves (noPeer o) base layout a sha keccak sw kw m i s t xs)
    (right : HashObserves (noPeer p) base layout b sha keccak sw kw m j s u ys) :
    t = u ∧ xs = ys := by
  obtain ⟨x,es,_,_,prep,run,_,rfl,_⟩ := left
  obtain ⟨y,fs,_,_,prep',run',_,rfl,_⟩ := right
  have eq : x = y := congrArg Cpu.mem (idle_linked prep prep')
  subst y
  obtain ⟨rfl,rfl⟩ := run.unique run'
  exact ⟨rfl,rfl⟩

end Discv5.IDVerify.X86_64
