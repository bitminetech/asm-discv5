import ImportedProofs.Discv5RequestEnd.ARM64Good
namespace Discv5.RequestEnd.ARM64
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

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

def counted (base : Address) (v : BitVec 8) (s : State) :=
  increment base v (failureState base v s)

def countTrace (base q : Address) :=
  failureTrace base q ++ [mark base 26]

theorem count_run {v : BitVec 8} (o : Start l i book d code initial)
    (h : Located l code initial q (sitePC initial.pc 25) s)
    (byte : s.mem.read8 (q+107) = v)
    (guard : Guard initial s)
    (grant : s.mem.canRead (q+107) 1 = true) :
    let t := (counted initial.pc v s)
    Replay initial.pc (continuation initial) s (countTrace initial.pc q) t ∧
      Located l code initial q (sitePC initial.pc 27) t ∧
      t.readReg64 (.gpr 9) = (raised v) ∧ t.mem = s.mem := by
  let t := (counted initial.pc v s)
  obtain ⟨head,cu⟩ := failure_run (v := v) o.entry (h.toPinned.cursor o guard) h.loc grant byte
  obtain ⟨tail,ct⟩ := increment_run (v := v) o.entry cu rfl
  have step : Travel s t := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨head.append tail,⟨step.pins h.toPinned ct.pc,h.loc⟩,rfl,step.data⟩

theorem read_clock (o : Start l i book d code initial)
    (h : Located l code initial q (sitePC initial.pc 28) s)
    (value : s.mem.read64 (l.scratch.base+24) = i.now)
    (guard : Guard initial s)
    (grant : s.mem.canRead (l.scratch.base+24) 8 = true) :
    let t := (clockState initial.pc i.now s)
    Replay initial.pc (continuation initial) s (clockTrace initial.pc l.scratch.base) t ∧
      Located l code initial q (sitePC initial.pc 29) t ∧
      t.readReg64 (.gpr 10) = i.now ∧
      t.readReg64 (.gpr 9) = s.readReg64 (.gpr 9) ∧ t.mem = s.mem := by
  let t := (clockState initial.pc i.now s)
  obtain ⟨path,ct⟩ := clock_run o.entry (h.toPinned.cursor o guard) h.work grant value
  have step : Travel s t := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨path,⟨step.pins h.toPinned ct.pc,h.loc⟩,rfl,rfl,step.data⟩

end Discv5.RequestEnd.ARM64
