import ImportedProofs.Discv5RequestEnd.X86_64Good
namespace Discv5.RequestEnd.X86_64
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

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

def counted (base : Address) (v : BitVec 8) (s : Cpu) :=
  increment base v (failureState base v s)

def countTrace (base q : Address) :=
  failureTrace base q ++ [event base 27]

theorem count_run {v : BitVec 8} (o : Start l i book d code initial)
    (h : Located l code initial q (sitePC initial.rip 26) s)
    (byte : (byteView s.mem).read8 (q+107) = v)
    (guard : Guard initial s) :
    let t := (counted initial.rip v s)
    Replay initial.rip (continuation initial) s (countTrace initial.rip q) t ∧
      Located l code initial q (sitePC initial.rip 28) t ∧
      t.regs.rax = (raised v) ∧ (byteView t.mem) = (byteView s.mem) := by
  let t := (counted initial.rip v s)
  obtain ⟨head,cu⟩ := failure_run (v := v) o.entry (h.toPinned.cursor o guard) h.loc byte
  obtain ⟨tail,ct⟩ := increment_run (v := v) o.entry cu rfl
  have step : Travel s t := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨head.append tail,⟨step.pins h.toPinned ct.pc,h.loc⟩,rfl,step.data⟩

theorem read_clock (o : Start l i book d code initial)
    (h : Located l code initial q (sitePC initial.rip 29) s)
    (value : (byteView s.mem).read64 (l.scratch.base+24) = i.now)
    (guard : Guard initial s) :
    let t := (clockState initial.rip i.now s)
    Replay initial.rip (continuation initial) s (clockTrace initial.rip l.scratch.base) t ∧
      Located l code initial q (sitePC initial.rip 30) t ∧
      t.regs.rcx = i.now ∧
      t.regs.rax = s.regs.rax ∧ (byteView t.mem) = (byteView s.mem) := by
  let t := (clockState initial.rip i.now s)
  have word : s.mem.readSize .q (l.scratch.base+24) = i.now := by
    rw [byteView_read64]
    exact value
  obtain ⟨path,ct⟩ := clock_run o.entry (h.toPinned.cursor o guard) h.work word
  have step : Travel s t := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨path,⟨step.pins h.toPinned ct.pc,h.loc⟩,rfl,rfl,step.data⟩

end Discv5.RequestEnd.X86_64
