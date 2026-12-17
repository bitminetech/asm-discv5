import ImportedProofs.Discv5RequestEnd.ARM64Respond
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

variable {v : Address}

theorem Start.node_cell (o : Start l i book d code initial) {off size : Nat}
    (base : i.nodes = l.state+2096) (small : n < NodeFind.slotCount)
    (limit : off+size ≤ 448) (positive : 0 < size) :
    SendMessage.Within (⟨peerBase i n+BitVec.ofNat 64 off,size⟩ : Crypto.Baseline.Region) l.stateArea := by
  rw [← field_base base n off size]
  exact field_inside o.space.valid small limit positive

theorem write_finishCheck (o : Start l i book d code initial)
    (h : Located l code initial q (sitePC initial.pc 19) s)
    (cell : SendMessage.Within (⟨(q+108),1⟩ : Crypto.Baseline.Region) l.stateArea)
    (guard : Guard initial s)
    (grant : s.mem.canWrite (q+108) 1 = true) :
    let t := (finishCheckState initial.pc q s)
    Replay initial.pc (continuation initial) s (finishCheckTrace initial.pc q) t ∧
      Located l code initial q (sitePC initial.pc 20) t ∧
      RequestDispatch.Store l (reserve l code) s.mem t.mem (q+108) 1 0 := by
  let t := (finishCheckState initial.pc q s)
  obtain ⟨path,ct⟩ := finishCheck_run o.entry (h.toPinned.cursor o guard) h.loc
    grant (o.outside_one cell)
  have write : RequestDispatch.Store l (reserve l code) s.mem t.mem (q+108) 1 0 :=
    RequestDispatch.ARM64.store1 s.mem (q+108) 0
  have pins := h.toPinned.edit o cell write ct.pc rfl rfl rfl rfl
  exact ⟨path,⟨pins,h.loc⟩,write⟩

theorem write_setLive (o : Start l i book d code initial)
    (h : Located l code initial q (sitePC initial.pc 22) s)
    (cell : SendMessage.Within (⟨(q+106),1⟩ : Crypto.Baseline.Region) l.stateArea)
    (guard : Guard initial s)
    (input : s.readReg64 (.gpr 9) = 1)
    (grant : s.mem.canWrite (q+106) 1 = true) :
    let t := (setLiveState initial.pc q s)
    Replay initial.pc (continuation initial) s (setLiveTrace initial.pc q) t ∧
      Located l code initial q (sitePC initial.pc 23) t ∧
      RequestDispatch.Store l (reserve l code) s.mem t.mem (q+106) 1 1 := by
  let t := (setLiveState initial.pc q s)
  obtain ⟨path,ct⟩ := setLive_run o.entry (h.toPinned.cursor o guard) h.loc input
    grant (o.outside_one cell)
  have write : RequestDispatch.Store l (reserve l code) s.mem t.mem (q+106) 1 1 :=
    RequestDispatch.ARM64.store1 s.mem (q+106) 1
  have pins := h.toPinned.edit o cell write ct.pc rfl rfl rfl rfl
  exact ⟨path,⟨pins,h.loc⟩,write⟩

theorem write_resetCount (o : Start l i book d code initial)
    (h : Located l code initial q (sitePC initial.pc 23) s)
    (cell : SendMessage.Within (⟨(q+107),1⟩ : Crypto.Baseline.Region) l.stateArea)
    (guard : Guard initial s)
    (grant : s.mem.canWrite (q+107) 1 = true) :
    let t := (resetCountState initial.pc q s)
    Replay initial.pc (continuation initial) s (resetCountTrace initial.pc q) t ∧
      Located l code initial q (sitePC initial.pc 24) t ∧
      RequestDispatch.Store l (reserve l code) s.mem t.mem (q+107) 1 0 := by
  let t := (resetCountState initial.pc q s)
  obtain ⟨path,ct⟩ := resetCount_run o.entry (h.toPinned.cursor o guard) h.loc
    grant (o.outside_one cell)
  have write : RequestDispatch.Store l (reserve l code) s.mem t.mem (q+107) 1 0 :=
    RequestDispatch.ARM64.store1 s.mem (q+107) 0
  have pins := h.toPinned.edit o cell write ct.pc rfl rfl rfl rfl
  exact ⟨path,⟨pins,h.loc⟩,write⟩

theorem write_setCount (o : Start l i book d code initial)
    (h : Located l code initial q (sitePC initial.pc 27) s)
    (cell : SendMessage.Within (⟨(q+107),1⟩ : Crypto.Baseline.Region) l.stateArea)
    (guard : Guard initial s)
    (input : s.readReg64 (.gpr 9) = v)
    (grant : s.mem.canWrite (q+107) 1 = true) :
    let t := (setCountState initial.pc q v s)
    Replay initial.pc (continuation initial) s (setCountTrace initial.pc q) t ∧
      Located l code initial q (sitePC initial.pc 28) t ∧
      t.readReg64 (.gpr 9) = s.readReg64 (.gpr 9) ∧
      RequestDispatch.Store l (reserve l code) s.mem t.mem (q+107) 1 v := by
  let t := (setCountState initial.pc q v s)
  obtain ⟨path,ct⟩ := setCount_run o.entry (h.toPinned.cursor o guard) h.loc input
    grant (o.outside_one cell)
  have write : RequestDispatch.Store l (reserve l code) s.mem t.mem (q+107) 1 v :=
    RequestDispatch.ARM64.store1 s.mem (q+107) v
  have pins := h.toPinned.edit o cell write ct.pc rfl rfl rfl rfl
  exact ⟨path,⟨pins,h.loc⟩,rfl,write⟩

theorem write_timestamp (o : Start l i book d code initial)
    (h : Located l code initial q (sitePC initial.pc 29) s)
    (cell : SendMessage.Within (⟨(q+128),8⟩ : Crypto.Baseline.Region) l.stateArea)
    (guard : Guard initial s)
    (input : s.readReg64 (.gpr 10) = v)
    (grant : s.mem.canWrite (q+128) 8 = true) :
    let t := (timestampState initial.pc q v s)
    Replay initial.pc (continuation initial) s (timestampTrace initial.pc q) t ∧
      Located l code initial q (sitePC initial.pc 30) t ∧
      t.readReg64 (.gpr 9) = s.readReg64 (.gpr 9) ∧
      RequestDispatch.Store l (reserve l code) s.mem t.mem (q+128) 8 v := by
  let t := (timestampState initial.pc q v s)
  obtain ⟨path,ct⟩ := timestamp_run o.entry (h.toPinned.cursor o guard) h.loc input
    grant (o.outside cell)
  have write : RequestDispatch.Store l (reserve l code) s.mem t.mem (q+128) 8 v :=
    RequestDispatch.ARM64.store8 s.mem (q+128) v
  have pins := h.toPinned.edit o cell write ct.pc rfl rfl rfl rfl
  exact ⟨path,⟨pins,h.loc⟩,rfl,write⟩

end Discv5.RequestEnd.ARM64
