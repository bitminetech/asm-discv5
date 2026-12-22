import Equal.Discv5RequestFindRISCV64
import ImportedProofs.Secp256k1Sign.WhoFind
import ImportedProofs.Secp256k1Sign.WhoSequenceRISCV64

namespace Discv5.OnWhoareyou.RISCV64.Lookup

open LeanRV64D
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.Baseline (Address)
open Discv5.RequestFind (requestsOffset)
open RequestFind.RISCV64

set_option maxRecDepth 42000
set_option maxHeartbeats 2500000

structure EntryLoan (p : Placement) (base sp back : Address) (i : Input) (s : Machine) : Prop where
  entry : RequestFind.RISCV64.Entry p s base
  stack : stackPointer s = sp
  back : link s = back
  scratch : context s = i.layout.scratch.base + 8
  nonce : needle s = i.layout.scratch.base + 152
  table : RequestFind.RISCV64.table p s = i.layout.state + BitVec.ofNat 64 requestsOffset
  reads : SearchView i (slotData p s) (RequestFind.RISCV64.request p s)

variable {p q : Placement} {i j : Input} {base sp back : Address}
  {s t u v : Machine} {xs ys : List RequestFind.RISCV64.Access}

theorem EntryLoan.result (h : EntryLoan p base sp back i s) : resultAddress p s = pointer i := by
  have addr : slotAddress (RequestFind.RISCV64.table p s) = OnWhoareyou.request i := by
    funext k
    rw [h.table]
    exact slot_offset i k
  rw [resultAddress,h.reads.find_eq,addr]
  rfl

theorem EntryLoan.shared (a : EntryLoan p base sp back i s) (b : EntryLoan q base sp back j u)
    (pub : SearchPublic i j) : PublicEq p q s u := by
  refine ⟨?_,a.back.trans b.back.symm,?_,?_,?_,?_,?_⟩
  · exact a.stack.trans b.stack.symm
  · rw [a.scratch,b.scratch,pub.context]
  · rw [a.nonce,b.nonce,pub.context]
  · rw [a.table,b.table,pub.state]
  · intro k hk
    rw [a.reads.marker k hk,b.reads.marker k hk,pub.occupied k hk]
  · rw [a.reads.find_eq,b.reads.find_eq,pub.hit]

structure Ran (p : Placement) (base sp back : Address) (i : Input)
    (s t : Machine) (xs : List RequestFind.RISCV64.Access) : Prop where
  loan : EntryLoan p base sp back i s
  completed : Completed base s t xs
  bound : xs.length ≤ 3941

theorem EntryLoan.run (h : EntryLoan p base sp back i s) :
    ∃ t xs, Ran p base sp back i s t xs := by
  obtain ⟨t,xs,completed,bound,_⟩ := _root_.RISCV64.discv5_request_find.equal.termination p s base h.entry
  exact ⟨t,xs,h,completed,bound⟩

theorem Ran.result (h : Ran p base sp back i s t xs) : t.regs.get? .x10 = some (pointer i) := by
  rw [← h.loan.result]
  exact _root_.RISCV64.discv5_request_find.equal.reference p s t base xs h.loan.entry h.completed

theorem Ran.safe (h : Ran p base sp back i s t xs) :
    (∀ e ∈ xs, Granted p s base e) ∧
    ∀ a, ¬OwnedPhysical p s a → t.mem[a.toNat]? = s.mem[a.toNat]? :=
  _root_.RISCV64.discv5_request_find.equal.memorySafety p s t base xs h.loan.entry h.completed

theorem Ran.abi (h : Ran p base sp back i s t xs) :
    ABI s t :=
  _root_.RISCV64.discv5_request_find.equal.abi p s t base xs h.loan.entry h.completed

theorem Ran.same_trace (a : Ran p base sp back i s t xs) (b : Ran q base sp back j u v ys)
    (pub : SearchPublic i j) : xs = ys :=
  (_root_.RISCV64.discv5_request_find.equal.publicTrace p q s u t v base xs ys
    a.loan.entry b.loan.entry (a.loan.shared b.loan pub) a.completed b.completed).1

theorem EntryLoan.pair (a : EntryLoan p base sp back i s) (b : EntryLoan q base sp back j u)
    (pub : SearchPublic i j) :
    ∃ t v xs, Ran p base sp back i s t xs ∧ Ran q base sp back j u v xs := by
  obtain ⟨t,xs,left⟩ := a.run
  obtain ⟨v,ys,right⟩ := b.run
  exact ⟨t,v,xs,left,left.same_trace right pub ▸ right⟩

end Discv5.OnWhoareyou.RISCV64.Lookup
