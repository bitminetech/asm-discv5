import ImportedProofs.Discv5RequestEnd.ARM64Test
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

def offsetState (base : Address) (k : Fin 4) (s : State) :=
  scaled base k (indexState base (BitVec.ofNat 8 k.val) s)

def offsetTrace (base q : Address) :=
  indexTrace base q ++ [mark base 41,mark base 42]

private theorem widen : ∀ k : Fin 4, (BitVec.ofNat 8 k.val).zeroExtend 64 = BitVec.ofNat 64 k.val := by
  decide +kernel

theorem read_offset (o : Start l i book d code initial)
    (h : Pinned l code initial (sitePC initial.pc 40) s)
    (byte : s.mem.read8 (i.request+127) = BitVec.ofNat 8 k.val)
    (guard : Guard initial s)
    (grant : s.mem.canRead (i.request+127) 1 = true) :
    let t := offsetState initial.pc k s
    Replay initial.pc (continuation initial) s (offsetTrace initial.pc i.request) t ∧
      Pinned l code initial (sitePC initial.pc 43) t ∧
      t.readReg64 (.gpr 9) = (slotOffset k) ∧ t.mem = s.mem := by
  let u := indexState initial.pc (BitVec.ofNat 8 k.val) s
  let t := offsetState initial.pc k s
  obtain ⟨head,cu⟩ := index_run (v := BitVec.ofNat 8 k.val) o.entry (h.cursor o guard)
    (h.target.trans o.req) grant byte
  have wide : u.readReg64 (.gpr 9) = BitVec.ofNat 64 k.val := widen k
  obtain ⟨tail,ct⟩ := scale_run (j := k) o.entry cu wide
  have step : Travel s t := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨head.append tail,step.pins h ct.pc,rfl,step.data⟩

end Discv5.RequestEnd.ARM64
