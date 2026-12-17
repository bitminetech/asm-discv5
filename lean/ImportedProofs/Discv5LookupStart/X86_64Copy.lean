import ImportedProofs.Discv5LookupStart.X86_64Slice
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

variable {u : Cpu}

theorem copy_transfer (o : Start l i book d code initial) (k : Fin 4) :
    Transfer l (lookupArea l k).base (source initial) 32 := by
  have sub := lookup_inside o.space.valid k
  have part : SendMessage.Within ⟨(lookupArea l k).base,32⟩ (lookupArea l k) := by
    have h := SendMessage.offset_within (off := 0) (n := 32) sub.1
      (by change 0+32 ≤ 1848; decide) (by decide)
    simpa only [SendMessage.Layout.atOffset,BitVec.add_zero] using h
  exact ⟨part.trans sub,o.input.valid,fun q b => o.input.apart k q ⟨b.1,part.2 q b.2⟩⟩

theorem copy_slice (o : Start l i book d code initial)
    (parent : Selected l code initial k (sitePC initial.rip 25) s)
    (call : Handoff l code s u (childPC initial.rip .copy) (sitePC initial.rip 29))
    (arg : CopyArgs l k initial u) : Slice l (lookupArea l k).base (source initial) 32 u := by
  have align := (call.bounds o).2.1
  refine ⟨align,call.link o,call.live,call.direction o parent.toPinned,arg.first,arg.second,?_⟩
  rw [arg.third]
  rfl

theorem copy_entry (o : Start l i book d code initial)
    (sl : Slice l (lookupArea l k).base (source initial) 32 u) (map : CopyMapping auth u (reserve l code)) :
    Copy.X86_64.Entry (copyAuthority auth) u := sl.enter (copy_transfer o k) o.space map

theorem copy_effect {xs} (_o : Start l i book d code initial)
    (sl : Slice l (lookupArea l k).base (source initial) 32 u)
    (en : Copy.X86_64.Entry (copyAuthority auth) u) (run : Copy.X86_64.Completed u t xs) :
    Copied l (reserve l code) (lookupArea l k).base (source initial) 32 (byteView u.mem) (byteView t.mem) :=
  sl.effect en run

end Discv5.LookupStart.X86_64
