import ImportedProofs.Discv5RequestEnd.X86_64Test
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

def offsetState (base : Address) (k : Fin 4) (s : Cpu) :=
  scaled base k (indexState base (BitVec.ofNat 8 k.val) s)

def offsetTrace (base q : Address) :=
  indexTrace base q ++ [event base 42]

private theorem widen : ∀ k : Fin 4, (BitVec.ofNat 8 k.val).zeroExtend 64 = BitVec.ofNat 64 k.val := by
  decide +kernel

theorem read_offset (o : Start l i book d code initial)
    (h : Pinned l code initial (sitePC initial.rip 41) s)
    (byte : (byteView s.mem).read8 (i.request+127) = BitVec.ofNat 8 k.val)
    (guard : Guard initial s) :
    let t := offsetState initial.rip k s
    Replay initial.rip (continuation initial) s (offsetTrace initial.rip i.request) t ∧
      Pinned l code initial (sitePC initial.rip 43) t ∧
      t.regs.rax = (slotOffset k) ∧ (byteView t.mem) = (byteView s.mem) := by
  let u := indexState initial.rip (BitVec.ofNat 8 k.val) s
  let t := offsetState initial.rip k s
  obtain ⟨head,cu⟩ := index_run (v := BitVec.ofNat 8 k.val) o.entry (h.cursor o guard)
    (h.target.trans o.req) byte
  have wide : u.regs.rax = BitVec.ofNat 64 k.val := widen k
  obtain ⟨tail,ct⟩ := scale_run (j := k) o.entry cu wide
  have step : Travel s t := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨head.append tail,step.pins h ct.pc,rfl,step.data⟩

end Discv5.RequestEnd.X86_64
