import ImportedProofs.Discv5RequestEnd.ARM64Answer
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

open Crypto.Baseline (Region)
open SendMessage (Within)
variable {addr : Address} {width : Nat}

theorem Pinned.edit (h : Pinned l code initial q s) (o : Start l i book d code initial)
    (area : Within (⟨addr,width⟩ : Crypto.Baseline.Region) l.stateArea)
    {v : Address}
    (w : RequestDispatch.Store l (reserve l code) s.mem t.mem addr width v)
    {next : Address} (pc : t.pc = next)
    (regs : t.regs = s.regs) (sp : t.sp = s.sp) (live : t.status = s.status)
    (fixed : fixedRegs t = fixedRegs s) :
    Pinned l code initial next t := by
  have same := (w.edit area.1).text o.space area
  refine ⟨pc,sp.trans h.sp,?_,fixed.trans h.fixed,live.trans h.live,
    fun q hit => (same q (.inl (.inl hit))).trans (h.frame q hit),?_,?_⟩
  all_goals
    simp only [State.readReg64,regs]
    first | exact h.work | exact h.target | exact h.status

theorem Start.outside (o : Start l i book d code initial)
    (area : Within (⟨addr,width⟩ : Crypto.Baseline.Region) l.stateArea) :
    ∀ z < width, ¬(callerCode initial).Contains (addr+BitVec.ofNat 64 z) := by
  intro z small hit
  exact (o.space.text _ (.inl (.inl (o.image _ hit)))).2
    (.inr (.inl (area.2 _ (mem_byte area.1 small))))

theorem Start.outside_one (o : Start l i book d code initial)
    (area : Within (⟨addr,1⟩ : Crypto.Baseline.Region) l.stateArea) :
    ¬(callerCode initial).Contains addr := by
  have h := o.outside area 0 (by decide)
  rw [BitVec.add_zero] at h
  exact h

end Discv5.RequestEnd.ARM64
