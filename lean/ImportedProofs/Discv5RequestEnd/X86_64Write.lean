import ImportedProofs.Discv5RequestEnd.X86_64Answer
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

open Crypto.Baseline (Region)
open SendMessage (Within)
variable {addr : Address} {width : Nat}

theorem Pinned.edit (h : Pinned l code initial q s) (o : Start l i book d code initial)
    (area : Within (⟨addr,width⟩ : Crypto.Baseline.Region) l.stateArea)
    {v : Address}
    (w : RequestDispatch.Store l (reserve l code) (byteView s.mem) (byteView t.mem) addr width v)
    {next : Address} (pc : t.rip = next)
    (regs : t.regs = s.regs) (live : t.ms = s.ms)
    (fixed : fixedRegs t = fixedRegs s) :
    Pinned l code initial next t := by
  have same := (w.edit area.1).text o.space area
  exact ⟨pc,by rw [regs]; exact h.sp,by rw [regs]; exact h.work,fixed.trans h.fixed,live.trans h.live,
    fun q hit => (same q (.inl (.inl hit))).trans (h.frame q hit),
    by rw [regs]; exact h.target,by rw [regs]; exact h.status⟩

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

end Discv5.RequestEnd.X86_64
