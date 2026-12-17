import ImportedProofs.Discv5LookupStart.X86_64Inspect
namespace Discv5.LookupStart.X86_64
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

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

def lookupPC (n : Nat) : Site := if n = 4 then 17 else 12

theorem lookupPC_next (bound : n < 4) :
    loopTarget (BitVec.ofNat 64 (4-n)) = lookupPC (n+1) := by
  have cmp : (BitVec.ofNat 64 (4-n)) = 1#64 ↔ n+1 = 4 := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    change 4-n = 1 ↔ _
    omega
  simp only [lookupPC,loopTarget,cmp]

theorem advance_next (o : Start l i book d code initial) (bound : n < 4)
    (h : Search l code initial n (sitePC initial.rip 14) s)
    (guard : Guard initial s) :
    let t := advanced initial.rip (BitVec.ofNat 64 (4-n)) s
    Replay initial.rip (continuation initial) s (advanceTrace initial.rip) t ∧
      Search l code initial (n+1) (sitePC initial.rip (lookupPC (n+1))) t ∧
      (byteView t.mem) = (byteView s.mem) := by
  have path := (advance_run o.entry (h.toPinned.cursor o guard) h.count (o.valid 12)).1
  have move := travel_advanced s initial.rip (BitVec.ofNat 64 (4-n))
  have pins := move.pins h.toPinned (u := sitePC initial.rip (loopTarget (BitVec.ofNat 64 (4-n)))) rfl
  rw [lookupPC_next bound] at pins
  have ptr : (pointer l n)+1848 = pointer l (n+1) := by
    unfold pointer
    rw [Nat.mul_add,Nat.mul_one,← Nat.add_assoc,BitVec.ofNat_add (n := 64) (_+_) 1848,← BitVec.add_assoc]
    rfl
  have dec : (BitVec.ofNat 64 (4-n))-1#64 = BitVec.ofNat 64 (4-(n+1)) := by
    have num : 4-n = 4-(n+1)+1 := by omega
    rw [num,BitVec.ofNat_add,BitVec.add_sub_cancel]
  refine ⟨path,⟨pins,?_,?_⟩,move.data⟩
  · exact (congrArg (· + 1848) h.loc).trans ptr
  · exact (congrArg (· - 1#64) h.count).trans dec

def nodesPC (n : Nat) : Site := if n = 442 then 42 else 33

theorem nodesPC_next (bound : n < 442) :
    memberTarget (BitVec.ofNat 64 (442-n)) = nodesPC (n+1) := by
  have cmp : (BitVec.ofNat 64 (442-n)) = 1#64 ↔ n+1 = 442 := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    change 442-n = 1 ↔ _
    omega
  simp only [nodesPC,memberTarget,cmp]

theorem step_next (o : Start l i book d code initial) (bound : n < 442)
    (h : Scan l code initial k n (sitePC initial.rip 39) s)
    (guard : Guard initial s) :
    let t := stepped initial.rip (BitVec.ofNat 64 (442-n)) s
    Replay initial.rip (continuation initial) s (stepTrace initial.rip) t ∧
      Scan l code initial k (n+1) (sitePC initial.rip (nodesPC (n+1))) t ∧
      (byteView t.mem) = (byteView s.mem) := by
  have path := (step_run o.entry (h.toPinned.cursor o guard) h.count (o.valid 33)).1
  obtain ⟨move,loc⟩ := travel_stepped s initial.rip (BitVec.ofNat 64 (442-n))
  have pins := move.pins h.toPinned (u := sitePC initial.rip (memberTarget (BitVec.ofNat 64 (442-n)))) rfl
  rw [nodesPC_next bound] at pins
  have ptr : (memberArea l n).base+448 = (memberArea l (n+1)).base := by
    change l.state + BitVec.ofNat 64 (2096+448*n) + 448 = l.state + BitVec.ofNat 64 (2096+448*(n+1))
    rw [Nat.mul_add,Nat.mul_one,← Nat.add_assoc,BitVec.ofNat_add (n := 64) (_+_) 448,← BitVec.add_assoc]
    rfl
  have dec : (BitVec.ofNat 64 (442-n))-1#64 = BitVec.ofNat 64 (442-(n+1)) := by
    have num : 442-n = 442-(n+1)+1 := by omega
    rw [num,BitVec.ofNat_add,BitVec.add_sub_cancel]
  refine ⟨path,⟨⟨pins,loc.trans h.loc⟩,?_,?_⟩,move.data⟩
  · exact (congrArg (· + 448) h.node).trans ptr
  · exact (congrArg (· - 1#64) h.count).trans dec

end Discv5.LookupStart.X86_64
