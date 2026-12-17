import ImportedProofs.Discv5RequestEnd.X86_64Respond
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

variable {v : Address}

theorem Start.node_cell (o : Start l i book d code initial) {off size : Nat}
    (base : i.nodes = l.state+2096) (small : n < NodeFind.slotCount)
    (limit : off+size ≤ 448) (positive : 0 < size) :
    SendMessage.Within (⟨peerBase i n+BitVec.ofNat 64 off,size⟩ : Crypto.Baseline.Region) l.stateArea := by
  rw [← field_base base n off size]
  exact field_inside o.space.valid small limit positive

theorem write_finishCheck (o : Start l i book d code initial)
    (h : Located l code initial q (sitePC initial.rip 20) s)
    (cell : SendMessage.Within (⟨(q+108),1⟩ : Crypto.Baseline.Region) l.stateArea)
    (guard : Guard initial s) :
    let t := (finishCheckState initial.rip q s)
    Replay initial.rip (continuation initial) s (finishCheckTrace initial.rip q) t ∧
      Located l code initial q (sitePC initial.rip 21) t ∧
      RequestDispatch.Store l (reserve l code) (byteView s.mem) (byteView t.mem) (q+108) 1 0 := by
  let t := (finishCheckState initial.rip q s)
  obtain ⟨path,ct⟩ := finishCheck_run o.entry (h.toPinned.cursor o guard) h.loc
    (o.outside_one cell)
  have write : RequestDispatch.Store l (reserve l code) (byteView s.mem) (byteView t.mem) (q+108) 1 0 :=
    RequestDispatch.X86_64.store1 s.mem (q+108) 0
  have pins := h.toPinned.edit o cell write ct.pc rfl rfl rfl
  exact ⟨path,⟨pins,h.loc⟩,write⟩

theorem write_setLive (o : Start l i book d code initial)
    (h : Located l code initial q (sitePC initial.rip 23) s)
    (cell : SendMessage.Within (⟨(q+106),1⟩ : Crypto.Baseline.Region) l.stateArea)
    (guard : Guard initial s) :
    let t := (setLiveState initial.rip q s)
    Replay initial.rip (continuation initial) s (setLiveTrace initial.rip q) t ∧
      Located l code initial q (sitePC initial.rip 24) t ∧
      RequestDispatch.Store l (reserve l code) (byteView s.mem) (byteView t.mem) (q+106) 1 1 := by
  let t := (setLiveState initial.rip q s)
  obtain ⟨path,ct⟩ := setLive_run o.entry (h.toPinned.cursor o guard) h.loc
    (o.outside_one cell)
  have write : RequestDispatch.Store l (reserve l code) (byteView s.mem) (byteView t.mem) (q+106) 1 1 :=
    RequestDispatch.X86_64.store1 s.mem (q+106) 1
  have pins := h.toPinned.edit o cell write ct.pc rfl rfl rfl
  exact ⟨path,⟨pins,h.loc⟩,write⟩

theorem write_resetCount (o : Start l i book d code initial)
    (h : Located l code initial q (sitePC initial.rip 24) s)
    (cell : SendMessage.Within (⟨(q+107),1⟩ : Crypto.Baseline.Region) l.stateArea)
    (guard : Guard initial s) :
    let t := (resetCountState initial.rip q s)
    Replay initial.rip (continuation initial) s (resetCountTrace initial.rip q) t ∧
      Located l code initial q (sitePC initial.rip 25) t ∧
      RequestDispatch.Store l (reserve l code) (byteView s.mem) (byteView t.mem) (q+107) 1 0 := by
  let t := (resetCountState initial.rip q s)
  obtain ⟨path,ct⟩ := resetCount_run o.entry (h.toPinned.cursor o guard) h.loc
    (o.outside_one cell)
  have write : RequestDispatch.Store l (reserve l code) (byteView s.mem) (byteView t.mem) (q+107) 1 0 :=
    RequestDispatch.X86_64.store1 s.mem (q+107) 0
  have pins := h.toPinned.edit o cell write ct.pc rfl rfl rfl
  exact ⟨path,⟨pins,h.loc⟩,write⟩

theorem write_setCount (o : Start l i book d code initial)
    (h : Located l code initial q (sitePC initial.rip 28) s)
    (cell : SendMessage.Within (⟨(q+107),1⟩ : Crypto.Baseline.Region) l.stateArea)
    (guard : Guard initial s)
    (input : s.regs.rax = v) :
    let t := (setCountState initial.rip q v s)
    Replay initial.rip (continuation initial) s (setCountTrace initial.rip q) t ∧
      Located l code initial q (sitePC initial.rip 29) t ∧
      t.regs.rax = s.regs.rax ∧
      RequestDispatch.Store l (reserve l code) (byteView s.mem) (byteView t.mem) (q+107) 1 v := by
  let t := (setCountState initial.rip q v s)
  obtain ⟨path,ct⟩ := setCount_run o.entry (h.toPinned.cursor o guard) h.loc input
    (o.outside_one cell)
  have write : RequestDispatch.Store l (reserve l code) (byteView s.mem) (byteView t.mem) (q+107) 1 v :=
    RequestDispatch.X86_64.store1 s.mem (q+107) v
  have pins := h.toPinned.edit o cell write ct.pc rfl rfl rfl
  exact ⟨path,⟨pins,h.loc⟩,rfl,write⟩

theorem write_timestamp (o : Start l i book d code initial)
    (h : Located l code initial q (sitePC initial.rip 30) s)
    (cell : SendMessage.Within (⟨(q+128),8⟩ : Crypto.Baseline.Region) l.stateArea)
    (guard : Guard initial s)
    (input : s.regs.rcx = v) :
    let t := (timestampState initial.rip q v s)
    Replay initial.rip (continuation initial) s (timestampTrace initial.rip q) t ∧
      Located l code initial q (sitePC initial.rip 31) t ∧
      t.regs.rax = s.regs.rax ∧
      RequestDispatch.Store l (reserve l code) (byteView s.mem) (byteView t.mem) (q+128) 8 v := by
  let t := (timestampState initial.rip q v s)
  obtain ⟨path,ct⟩ := timestamp_run o.entry (h.toPinned.cursor o guard) h.loc input
    (o.outside cell)
  have write : RequestDispatch.Store l (reserve l code) (byteView s.mem) (byteView t.mem) (q+128) 8 v :=
    RequestDispatch.X86_64.store8 s.mem (q+128) v
  have pins := h.toPinned.edit o cell write ct.pc rfl rfl rfl
  exact ⟨path,⟨pins,h.loc⟩,rfl,write⟩

end Discv5.RequestEnd.X86_64
