import Equal.Discv5RequestFindARM64
import ImportedProofs.Secp256k1Sign.WhoFind
import ImportedProofs.Secp256k1Sign.WhoSequenceARM64

namespace Discv5.OnWhoareyou.ARM64.Lookup

open Arm64
open Discv5.Baseline (Address)
open Discv5.RequestFind (requestsOffset)
open RequestFind.ARM64

set_option maxRecDepth 42000
set_option maxHeartbeats 2500000

structure EntryLoan (_p : Unit) (base sp back : Address) (i : Input) (s : State) : Prop where
  entry : RequestFind.ARM64.Entry s
  pc : s.pc = base
  stack : s.sp = sp
  back : returnPC s = back
  scratch : context s = i.layout.scratch.base + 8
  nonce : needle s = i.layout.scratch.base + 152
  table : RequestFind.ARM64.table s = i.layout.state + BitVec.ofNat 64 requestsOffset
  reads : SearchView i (slotData s) (RequestFind.ARM64.request s)

variable {p q : Unit} {i j : Input} {base sp back : Address}
  {s t u v : State} {xs ys : List RequestFind.ARM64.Access}

theorem EntryLoan.result (h : EntryLoan p base sp back i s) : resultAddress s = pointer i := by
  have addr : slotAddress (RequestFind.ARM64.table s) = OnWhoareyou.request i := by
    funext k
    rw [h.table]
    exact slot_offset i k
  rw [resultAddress,h.reads.find_eq,addr]
  rfl

theorem EntryLoan.shared (a : EntryLoan p base sp back i s) (b : EntryLoan q base sp back j u)
    (pub : SearchPublic i j) : PublicEq s u := by
  refine ⟨a.pc.trans b.pc.symm,?_,a.back.trans b.back.symm,?_,?_,?_,?_,?_⟩
  · simp [RequestFind.ARM64.stack,a.stack,b.stack]
  · rw [a.scratch,b.scratch,pub.context]
  · rw [a.nonce,b.nonce,pub.context]
  · rw [a.table,b.table,pub.state]
  · intro k hk
    change ((slotData s k).marker != 0#8) = ((slotData u k).marker != 0#8)
    rw [a.reads.marker k hk,b.reads.marker k hk,pub.occupied k hk]
  · rw [a.reads.find_eq,b.reads.find_eq,pub.hit]

structure Ran (p : Unit) (base sp back : Address) (i : Input)
    (s t : State) (xs : List RequestFind.ARM64.Access) : Prop where
  loan : EntryLoan p base sp back i s
  completed : Completed s t xs
  bound : xs.length ≤ 3192

theorem EntryLoan.run (h : EntryLoan p base sp back i s) :
    ∃ t xs, Ran p base sp back i s t xs := by
  obtain ⟨t,xs,completed,bound,_⟩ := _root_.ARM64.discv5_request_find.equal.termination s h.entry
  exact ⟨t,xs,h,completed,bound⟩

theorem Ran.result (h : Ran p base sp back i s t xs) : t.readReg64 .x0 = pointer i := by
  rw [← h.loan.result]
  exact _root_.ARM64.discv5_request_find.equal.reference s t xs h.loan.entry h.completed

theorem Ran.safe (h : Ran p base sp back i s t xs) :
    (∀ e ∈ xs, Granted s e) ∧
    (∀ a, ¬(stack s).Contains a → t.mem.cells a = s.mem.cells a) ∧
    ∀ a, t.mem.perm a = s.mem.perm a :=
  _root_.ARM64.discv5_request_find.equal.memorySafety s t xs h.loan.entry h.completed

theorem Ran.abi (h : Ran p base sp back i s t xs) :
    t.pc = returnPC s ∧ t.sp = s.sp ∧ keptMachine t = keptMachine s ∧
      ∀ r, preservedRegister r = true → t.readReg64 (.gpr r) = s.readReg64 (.gpr r) :=
  _root_.ARM64.discv5_request_find.equal.abi s t xs h.loan.entry h.completed

theorem Ran.same_trace (a : Ran p base sp back i s t xs) (b : Ran q base sp back j u v ys)
    (pub : SearchPublic i j) : xs = ys :=
  (_root_.ARM64.discv5_request_find.equal.publicTrace s u t v xs ys
    a.loan.entry b.loan.entry (a.loan.shared b.loan pub) a.completed b.completed).1

theorem EntryLoan.pair (a : EntryLoan p base sp back i s) (b : EntryLoan q base sp back j u)
    (pub : SearchPublic i j) :
    ∃ t v xs, Ran p base sp back i s t xs ∧ Ran q base sp back j u v xs := by
  obtain ⟨t,xs,left⟩ := a.run
  obtain ⟨v,ys,right⟩ := b.run
  exact ⟨t,v,xs,left,left.same_trace right pub ▸ right⟩

end Discv5.OnWhoareyou.ARM64.Lookup
